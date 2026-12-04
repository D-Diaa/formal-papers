/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.EllipticPDE.HopfStrongMinimum
import PaperLib.Analysis.PDE.LayerPotential.ExteriorPotential
import PaperLib.Analysis.PDE.LayerPotential.HeatPotentialLimits
import PaperLib.Analysis.PDE.LayerPotential.HeatRegularization
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Strict Negative Definiteness and Variational Positivity for 3D Single-Layer Potentials

Strict $L^2(\partial\Omega)$ negative definiteness and variational maximum-principle positivity
and boundary-charge monotonicity for the three-dimensional Laplace single-layer operator
`LayerPotential.singleLayerOp` on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^3$.

## Main definitions

None (all results operate directly on `LayerPotential.singleLayerOp` and
`LayerPotential.singleLayerPotential3D`).

## Main results

* `PaperLib.LayerPotential.singleLayerOp_inner_neg_of_isBoundedLipschitzDomain`: strict
  negative definiteness $\langle \varphi, \mathcal{S}_\Omega \varphi \rangle_{L^2(\partial\Omega)}
  < 0$ for every nonzero $\varphi \in L^2(\partial\Omega)$ on any bounded Lipschitz domain
  $\Omega \subseteq \mathbb{R}^3$.
* `PaperLib.LayerPotential.singleLayerPotential3D_nonneg_of_singleLayerOp_nonneg`: nonnegativity of
  the ambient potential $\mathcal{S}_\Omega[\psi]$ on $\mathbb{R}^3 \setminus \partial\Omega$
  whenever $\mathcal{S}_\Omega \psi \ge 0$ almost everywhere on $\partial\Omega$.
* `PaperLib.LayerPotential.integral_frontier_neg_le_zero_of_singleLayerOp_nonneg`: variational
  normal-flux sign inequality $-\int_A \psi \, d\sigma_\Omega \le 0$ on any separated boundary
  component $A \subseteq \partial\Omega$ where $\mathcal{S}_\Omega \psi = 0$ almost everywhere
  while $\mathcal{S}_\Omega \psi \ge 0$ almost everywhere on $\partial\Omega$.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Lemma 2.24.
* G. Pólya and G. Szegő, *Isoperimetric Inequalities in Mathematical Physics*,
  Annals of Mathematics Studies 27, Princeton Univ. Press, 1951, Ch. II.
* R. A. Diaz and W. J. Herrera, *Journal of Electrostatics* 69(6) (2011), 587–595.
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

private lemma ae_of_forall_frontier {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ x ∈ frontier Ω, P x) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, P x := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Eventually.of_forall h

private lemma isCompact_frontier_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsCompact (frontier Ω) :=
  isCompact_of_isClosed_isBounded isClosed_frontier
    ((MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)

/-! ### 1. Strict Negative Definiteness of `LayerPotential.singleLayerOp` -/

/-- **Strict negative definiteness of the three-dimensional single-layer operator** on any
bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^3$: for every nonzero
$\varphi \in L^2(\partial\Omega)$,
$\langle \varphi, \mathcal{S}_\Omega \varphi \rangle_{L^2(\partial\Omega)} < 0$. -/
theorem singleLayerOp_inner_neg_of_isBoundedLipschitzDomain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {φ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)} (hφ : φ ≠ 0) :
    ⟪φ, LayerPotential.singleLayerOp hΩ φ⟫_ℝ < 0 := by
  have hle := LayerPotential.singleLayerOp_inner_nonpos hΩ φ
  refine lt_of_le_of_ne hle fun heq ↦ hφ ?_
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hK : IsCompact (frontier Ω) := isCompact_frontier_of_isBoundedLipschitzDomain hΩ
  have hzero_cc (v : EuclideanSpace ℝ (Fin 3) → ℝ) (hv_smooth : ContDiff ℝ ∞ v)
      (hv_supp : HasCompactSupport v) :
      ∫ x, φ x * v x ∂σ = 0 := by
    have hbd := LayerPotential.sq_integral_mul_le_neg_inner_singleLayerOp_mul_grad
      hΩ φ hv_smooth hv_supp
    rw [heq, neg_zero, zero_mul] at hbd
    exact sq_eq_zero_iff.mp (le_antisymm hbd (sq_nonneg _))
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, _⟩ :=
    hK.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hχ_one' : ∀ x ∈ frontier Ω, χ x = 1 := fun x hx ↦ interior_subset (hχ_one hx)
  have hzero_bcf (g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 3)) ℝ) :
      ⟪φ, BoundedContinuousFunction.toLp 2 σ ℝ g⟫_ℝ = 0 := by
    have hinner_eq : ⟪φ, BoundedContinuousFunction.toLp 2 σ ℝ g⟫_ℝ = ∫ x, φ x * g x ∂σ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) g] with
        x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner_eq]
    have hφ_int : Integrable (fun x ↦ |φ x|) σ := ((Lp.memLp φ).integrable one_le_two).abs
    have hφ_abs_int : Integrable (fun x ↦ φ x * g x) σ := by
      have hg_lp : MemLp (BoundedContinuousFunction.toLp 2 σ ℝ g) 2 σ := Lp.memLp _
      have hmul : Integrable (fun x ↦ φ x * (BoundedContinuousFunction.toLp 2 σ ℝ g) x) σ :=
        (Lp.memLp φ).integrable_mul hg_lp
      refine hmul.congr ?_
      filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := σ) (𝕜 := ℝ) g] with
        x hx
      rw [hx]
    let M₁ : ℝ := ∫ x, |φ x| ∂σ
    have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ abs_nonneg _
    have hle_eps : ∀ ε > 0, |∫ x, φ x * g x ∂σ| ≤ ε := fun ε hε ↦ by
      obtain ⟨R, _, hK_sub⟩ :
          ∃ R : ℝ, 0 < R ∧ frontier Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
        exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
      have huc : UniformContinuousOn g (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1)) :=
        (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous g.continuous.continuousOn
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc
        (ε / (M₁ + 1)) (div_pos hε (by positivity))
      let δ : ℝ := min (δ₀ / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
      have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
      let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
        ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
      have hb_int : Integrable b volume :=
        b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      have hb_int_pos : 0 < ∫ z : EuclideanSpace ℝ (Fin 3), b z ∂volume := by
        refine (integral_pos_iff_support_of_nonneg (fun _ ↦ b.nonneg) hb_int).mpr ?_
        rw [b.support_eq]
        exact Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ_pos⟩
      let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ (∫ w, b w ∂volume)⁻¹ * b z
      have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul b.contDiff
      have hρ_supp : HasCompactSupport ρ := b.hasCompactSupport.comp_left (mul_zero _)
      have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ mul_nonneg (inv_nonneg.mpr hb_int_pos.le) b.nonneg
      have hρ_int : Integrable ρ volume := hb_int.const_mul _
      have hρ_mass : ∫ z, ρ z ∂volume = 1 := by
        simp only [ρ, integral_const_mul, inv_mul_cancel₀ hb_int_pos.ne']
      have hρ_ball : ∀ z, ρ z ≠ 0 → ‖z‖ < δ := fun z hz ↦ by
        have hbz : b z ≠ 0 := fun h0 ↦ hz (by simp [ρ, h0])
        have hmem : z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b.rOut :=
          b.support_eq ▸ Function.mem_support.mpr hbz
        simpa [b, dist_zero_right] using mem_ball.mp hmem
      let g_sm : EuclideanSpace ℝ (Fin 3) → ℝ :=
        MeasureTheory.convolution ρ g (ContinuousLinearMap.mul ℝ ℝ) volume
      have hg_sm_cd : ContDiff ℝ ∞ g_sm :=
        hρ_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ_cd
          g.continuous.locallyIntegrable
      let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ χ x * g_sm x
      have hv_cd : ContDiff ℝ ∞ v := hχ_cd.mul hg_sm_cd
      have hv_supp : HasCompactSupport v := hχ_supp.mul_right
      have hv_zero := hzero_cc v hv_cd hv_supp
      have hdiff_pt (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ frontier Ω) :
          |g x - v x| ≤ ε / (M₁ + 1) := by
        rw [show v x = g_sm x by simp [v, hχ_one' x hx]]
        have hi1 : Integrable (fun z ↦ ρ z * g x) volume := hρ_int.mul_const _
        have hi2 : Integrable (fun z ↦ ρ z * g (x - z)) volume := by
          refine (hρ_int.mul_const ‖g‖).mono'
            ((hρ_cd.continuous.mul (g.continuous.comp (continuous_const.sub continuous_id)))
              |>.aestronglyMeasurable)
            (Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
          exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm (x - z)) (hρ_nn z)
        have hsub_eq : g x - g_sm x = ∫ z, ρ z * (g x - g (x - z)) ∂volume := by
          have h1 : g x = ∫ z, ρ z * g x ∂volume := by
            rw [integral_mul_const, hρ_mass, one_mul]
          have h2 : g_sm x = ∫ z, ρ z * g (x - z) ∂volume := by
            simp [g_sm, MeasureTheory.convolution_def]
          conv_lhs => rw [h1, h2]
          rw [← integral_sub hi1 hi2]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only; ring
        rw [hsub_eq, ← Real.norm_eq_abs]
        have hbd_int : Integrable (fun z ↦ ρ z * (ε / (M₁ + 1))) volume := hρ_int.mul_const _
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono ((hi1.sub hi2).norm.congr (Eventually.of_forall fun z ↦ by
          dsimp only; rw [Pi.sub_apply, ← mul_sub])) hbd_int fun z ↦ ?_).trans ?_
        · dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
          by_cases hz0 : ρ z = 0
          · simp [hz0]
          · refine mul_le_mul_of_nonneg_left ?_ (hρ_nn z)
            have hzδ : ‖z‖ < δ := hρ_ball z hz0
            have hx_cb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) :=
              closedBall_subset_closedBall (by linarith) (hK_sub hx)
            have hxz_cb : x - z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) := by
              rw [mem_closedBall, dist_zero_right]
              have hx_le : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hK_sub hx
              exact (norm_sub_le x z).trans (by
                linarith [show δ ≤ 1 / 2 from min_le_right _ _])
            have hdist : dist x (x - z) < δ₀ := by
              rw [dist_eq_norm, sub_sub_cancel]; exact hzδ.trans hδ_lt_δ₀
            exact (hδ₀ x hx_cb (x - z) hxz_cb hdist).le
        · rw [integral_mul_const, hρ_mass, one_mul]
      have hv_int : Integrable (fun x ↦ φ x * v x) σ := by
        obtain ⟨Cv, hCv⟩ := hv_supp.isCompact.exists_bound_of_continuousOn
          hv_cd.continuous.continuousOn
        let Cv' := max Cv 0
        refine (hφ_int.mul_const Cv').mono'
          ((Lp.aestronglyMeasurable φ).mul hv_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        by_cases hx : x ∈ tsupport v
        · exact (show |v x| ≤ Cv by simpa [Real.norm_eq_abs] using hCv x hx).trans
            (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
          exact le_max_right _ _
      have hsub_int : ∫ x, φ x * g x ∂σ = ∫ x, φ x * (g x - v x) ∂σ := by
        rw [← sub_zero (∫ x, φ x * g x ∂σ), ← hv_zero, ← integral_sub hφ_abs_int hv_int]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; ring
      rw [hsub_int]
      have hbound_int : Integrable (fun x ↦ |φ x| * (ε / (M₁ + 1))) σ := hφ_int.mul_const _
      calc |∫ x, φ x * (g x - v x) ∂σ|
          ≤ ∫ x, |φ x * (g x - v x)| ∂σ := abs_integral_le_integral_abs
        _ ≤ ∫ x, |φ x| * (ε / (M₁ + 1)) ∂σ := by
            refine integral_mono_ae ((hφ_abs_int.sub hv_int).abs.congr
              (Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.sub_apply, ← mul_sub]))
              hbound_int ?_
            filter_upwards [ae_of_forall_frontier hdiff_pt] with x hx
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
        _ = M₁ * (ε / (M₁ + 1)) := by rw [integral_mul_const]
        _ = (M₁ / (M₁ + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    by_contra hne
    have hpos : 0 < |∫ x, φ x * g x ∂σ| / 2 := half_pos (abs_pos.mpr hne)
    linarith [hle_eps _ hpos]
  have hinner_self : ⟪φ, φ⟫_ℝ = 0 := by
    have hd := BoundedContinuousFunction.toLp_denseRange ℝ σ (p := 2) ℝ (by norm_num)
    have hclosed : IsClosed {y : Lp ℝ 2 σ | ⟪φ, y⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : Set.range (BoundedContinuousFunction.toLp 2 σ ℝ) ⊆
        {y : Lp ℝ 2 σ | ⟪φ, y⟫_ℝ = 0} := by
      rintro _ ⟨g, rfl⟩
      exact hzero_bcf g
    exact (hclosed.closure_subset_iff.mpr hsub) (hd.closure_range ▸ Set.mem_univ φ)
  exact inner_self_eq_zero.mp hinner_self

/-! ### 2. Cutoff Helpers for Stampacchia Truncation and Boundary Sign Testing -/

private lemma expNegInvGlue_nonneg (t : ℝ) : 0 ≤ expNegInvGlue t := by
  by_cases ht : t ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · exact (expNegInvGlue.pos_of_pos (lt_of_not_ge ht)).le

private lemma expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  by_cases ht : t ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · have hpos : 0 < t := lt_of_not_ge ht
    change (if t ≤ 0 then (0 : ℝ) else Real.exp (-t⁻¹)) ≤ 1
    simp only [not_le.mpr hpos, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hpos.le))

private lemma deriv_expNegInvGlue_bounds (t : ℝ) :
    0 ≤ deriv expNegInvGlue t ∧ deriv expNegInvGlue t ≤ 4 := by
  by_cases ht : t < 0
  · have heq : expNegInvGlue =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hu)
    rw [heq.deriv_eq, deriv_const']
    norm_num
  · by_cases ht0 : t = 0
    · subst ht0
      have hcont : Continuous (deriv expNegInvGlue) :=
        (expNegInvGlue.contDiff (n := 1)).continuous_deriv (by simp)
      have hlim_neg : Tendsto (fun n : ℕ ↦ deriv expNegInvGlue (-(1 / ((n : ℝ) + 1))))
          atTop (𝓝 (deriv expNegInvGlue 0)) := by
        have harg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
        exact hcont.continuousAt.tendsto.comp harg
      have h0 : (fun n : ℕ ↦ deriv expNegInvGlue (-(1 / ((n : ℝ) + 1)))) = fun _ ↦ 0 := by
        ext n
        have hlt : -(1 / ((n : ℝ) + 1)) < 0 :=
          neg_lt_zero.mpr (one_div_pos.mpr (Nat.cast_add_one_pos n))
        have heq : expNegInvGlue =ᶠ[nhds (-(1 / ((n : ℝ) + 1)))] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
          exact expNegInvGlue.zero_of_nonpos (le_of_lt hu)
        rw [heq.deriv_eq, deriv_const']
      rw [h0] at hlim_neg
      have hder0 : deriv expNegInvGlue 0 = 0 := tendsto_nhds_unique hlim_neg tendsto_const_nhds
      rw [hder0]
      norm_num
    · have hpos : 0 < t := lt_of_le_of_ne (not_lt.mp ht) (Ne.symm ht0)
      have heq : expNegInvGlue =ᶠ[nhds t] fun u ↦ Real.exp (-u⁻¹) := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with u hu
        change (if u ≤ 0 then (0 : ℝ) else Real.exp (-u⁻¹)) = Real.exp (-u⁻¹)
        simp only [not_le.mpr hu, ↓reduceIte]
      have hderiv : HasDerivAt (fun u : ℝ ↦ Real.exp (-u⁻¹))
          ((t ^ 2)⁻¹ * Real.exp (-t⁻¹)) t := by
        have hd := ((hasDerivAt_inv hpos.ne').neg).exp
        refine hd.congr_deriv ?_
        simp [mul_comm]
      rw [heq.deriv_eq, hderiv.deriv]
      refine ⟨by positivity, ?_⟩
      let u : ℝ := t⁻¹
      have hu_pos : 0 < u := inv_pos.mpr hpos
      have hexp_half : (u / 2) ^ 2 ≤ Real.exp u := by
        have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
        have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2) h1 2
        simpa [sq, ← Real.exp_add, add_halves u] using h2
      have hmul : (t ^ 2)⁻¹ * Real.exp (-t⁻¹) = 4 * ((u / 2) ^ 2 * (Real.exp u)⁻¹) := by
        dsimp [u]; rw [Real.exp_neg]; ring
      rw [hmul]
      calc 4 * ((u / 2) ^ 2 * (Real.exp u)⁻¹)
          ≤ 4 * (Real.exp u * (Real.exp u)⁻¹) := by gcongr
        _ = 4 := by rw [mul_inv_cancel₀ (Real.exp_pos u).ne', mul_one]

/-- **Exterior variational positivity**: if `0 ≤ᵐ[σ] singleLayerOp hΩ ψ` on `∂Ω`, then
`0 ≤ singleLayerPotential3D Ω ψ x` everywhere on `(frontier Ω)ᶜ`. -/
theorem singleLayerPotential3D_nonneg_of_singleLayerOp_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hS_nn : 0 ≤ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω] LayerPotential.singleLayerOp hΩ ψ) :
    ∀ x ∈ (frontier Ω)ᶜ, 0 ≤ LayerPotential.singleLayerPotential3D Ω ψ x := by
  intro x₀ hx₀
  by_contra hlt
  have hU_neg : LayerPotential.singleLayerPotential3D Ω ψ x₀ < 0 := not_le.mp hlt
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let U : EuclideanSpace ℝ (Fin 3) → ℝ := LayerPotential.singleLayerPotential3D Ω ψ
  let ε : ℝ := (-U x₀) / 2
  have hε_pos : 0 < ε := half_pos (neg_pos.mpr hU_neg)
  let ψ_abs : Lp ℝ 2 σ := (Lp.memLp ψ).abs.toLp (fun y ↦ |ψ y|)
  have h_tend_cob := tendsto_singleLayerPotential3D_cobounded hΩ ψ_abs
  rw [Metric.tendsto_nhds, Metric.cobounded_eq_cocompact] at h_tend_cob
  obtain ⟨K₀, hK₀_comp, hK₀⟩ := Filter.mem_cocompact.mp (h_tend_cob ε hε_pos)
  obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  have hK_fr : IsCompact (frontier Ω) := isCompact_frontier_of_isBoundedLipschitzDomain hΩ
  obtain ⟨R_fr, hR_fr⟩ := hK_fr.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  let R : ℝ := max (max R₀ R_fr) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have h_out : ∀ x : EuclideanSpace ℝ (Fin 3), R < ‖x‖ →
      x ∉ frontier Ω ∧ |LayerPotential.singleLayerPotential3D Ω ψ_abs x| < ε := by
    intro x hx
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · have hle := mem_closedBall.mp (hR_fr hmem)
      rw [dist_zero_right] at hle
      linarith [le_trans (le_max_right R₀ R_fr) (le_max_left (max R₀ R_fr) 0)]
    · have hxK : x ∈ K₀ᶜ := fun hmem ↦ by
        have hle := mem_closedBall.mp (hR₀ hmem)
        rw [dist_zero_right] at hle
        linarith [le_trans (le_max_left R₀ R_fr) (le_max_left (max R₀ R_fr) 0)]
      simpa [Real.dist_eq, sub_zero] using hK₀ hxK
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let w : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ heatPotential Ω ψ (t n) (T n) x
  have ht_pos (n : ℕ) : 0 < t n := one_div_pos.mpr (Nat.cast_add_one_pos n)
  have htT (n : ℕ) : t n ≤ T n := by
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact ((one_div_le_one_div_of_le (by positivity) hge).trans_eq (div_one (1 : ℝ))).trans hge
  let v : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ expNegInvGlue (w n x - ε)
  have hv_cd (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    expNegInvGlue.contDiff.comp
      ((contDiff_heatPotential hΩ ψ (ht_pos n) (htT n)).sub contDiff_const)
  have hv_tsupp (n : ℕ) : tsupport (v n) ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) (R + 1) := by
    refine (closure_minimal (fun x hx ↦ ?_)
      (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := R))).trans ?_
    · by_contra hnot
      rw [mem_closedBall, dist_zero_right, not_le] at hnot
      obtain ⟨hx_fr, hx_abs⟩ := h_out x hnot
      have hw_le :=
        heatPotential_abs_le_neg_singleLayerPotential3D_abs hΩ ψ (T := T n) (ht_pos n) hx_fr
      have hU_eq : LayerPotential.singleLayerPotential3D Ω ψ_abs x =
          LayerPotential.singleLayerPotential3D Ω (fun y ↦ |ψ y|) x := by
        rw [LayerPotential.singleLayerPotential3D_def, LayerPotential.singleLayerPotential3D_def]
        refine integral_congr_ae ?_
        have hψ_abs_ae : (ψ_abs : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[σ] fun y ↦ |ψ y| :=
          (Lp.memLp ψ).abs.coeFn_toLp
        filter_upwards [hψ_abs_ae] with y hy
        rw [hy]
      rw [← hU_eq] at hw_le
      have hneg_lt : w n x - ε < 0 := by
        have h1 : w n x ≤ |w n x| := le_abs_self _
        have h2 : -LayerPotential.singleLayerPotential3D Ω ψ_abs x ≤
            |LayerPotential.singleLayerPotential3D Ω ψ_abs x| := neg_le_abs _
        linarith
      exact hx (expNegInvGlue.zero_of_nonpos hneg_lt.le)
    · exact closedBall_subset_ball (by linarith)
  have hv_supp (n : ℕ) : HasCompactSupport (v n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
      ((subset_tsupport (v n)).trans ((hv_tsupp n).trans ball_subset_closedBall))
  obtain ⟨G, hG, hG_ibp, hG_ae⟩ := exists_limit_gradient_heatPotential hΩ ψ
  let gLp : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := fun n ↦
    (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).toLp (gradient (w n))
  have hgv_mem (n : ℕ) : MemLp (gradient (v n)) 2 volume := by
    have hgc : Continuous (gradient (v n)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        ((hv_cd n).continuous_fderiv (by simp))
    have hgs : HasCompactSupport (gradient (v n)) :=
      ((hv_supp n).fderiv ℝ).comp_left (map_zero _)
    exact hgc.memLp_of_hasCompactSupport hgs
  let gvLp : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := fun n ↦
    (hgv_mem n).toLp (gradient (v n))
  have hgrad_v (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      gradient (v n) x = deriv expNegInvGlue (w n x - ε) • gradient (w n) x := by
    have hfd_w : HasFDerivAt (fun z ↦ w n z - ε) (fderiv ℝ (w n) x) x :=
      (((contDiff_heatPotential hΩ ψ (ht_pos n) (htT n)).differentiable
        (by simp) x).hasFDerivAt.sub (hasFDerivAt_const ε x)).congr_fderiv (sub_zero _)
    have hd_g : HasDerivAt expNegInvGlue (deriv expNegInvGlue (w n x - ε)) (w n x - ε) :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hfd_v : HasFDerivAt (v n) (deriv expNegInvGlue (w n x - ε) • fderiv ℝ (w n) x) x := by
      simpa [v, Function.comp_def] using hd_g.comp_hasFDerivAt x hfd_w
    rw [gradient, hfd_v.fderiv, map_smul]
    rfl
  have hnorm_gv_le (n : ℕ) : ‖gvLp n‖ ≤ 4 * ‖gLp n‖ := by
    have hsq : ‖gvLp n‖ ^ 2 ≤ (4 * ‖gLp n‖) ^ 2 := by
      have h1 : ‖gvLp n‖ ^ 2 = ∫ x, ‖gradient (v n) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hgv_mem n).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have h2 : ‖gLp n‖ ^ 2 = ∫ x, ‖gradient (w n) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp]
          with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have hpt (x : EuclideanSpace ℝ (Fin 3)) :
          ‖gradient (v n) x‖ ^ 2 ≤ 16 * ‖gradient (w n) x‖ ^ 2 := by
        rw [hgrad_v n x, norm_smul, Real.norm_eq_abs, mul_pow]
        have hder := deriv_expNegInvGlue_bounds (w n x - ε)
        rw [abs_of_nonneg hder.1]
        have hsq_d : (deriv expNegInvGlue (w n x - ε)) ^ 2 ≤ 16 := by nlinarith [hder.1, hder.2]
        exact mul_le_mul_of_nonneg_right hsq_d (sq_nonneg _)
      have hint_w : Integrable (fun x ↦ ‖gradient (w n) x‖ ^ 2) :=
        (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).norm.integrable_sq
      have hmono : ∫ x, ‖gradient (v n) x‖ ^ 2 ≤ 16 * ∫ x, ‖gradient (w n) x‖ ^ 2 := by
        rw [← integral_const_mul]
        exact integral_mono (hgv_mem n).norm.integrable_sq (hint_w.const_mul 16) hpt
      rw [h1, mul_pow, h2]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hbd_g : ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ n : ℕ, ‖gLp n‖ ≤ C_g := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG) 1 zero_lt_one
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun n ↦ ‖gLp n‖)
    have hS_ne : S.Nonempty :=
      ⟨‖gLp 0‖, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
    let C_g : ℝ := max (S.max' hS_ne) (‖G‖ + 1)
    refine ⟨C_g, le_trans (norm_nonneg _) (le_trans (Finset.le_max' S ‖gLp 0‖
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)))) (le_max_left _ _)),
      fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
        (le_max_left _ _)
    · have hge : N ≤ n := by omega
      have hd := hN n hge
      rw [dist_eq_norm] at hd
      have htri : ‖gLp n‖ ≤ ‖gLp n - G‖ + ‖G‖ := by
        simpa [sub_add_cancel] using norm_add_le (gLp n - G) G
      exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C_g, hC_g_nn, hC_g⟩ := hbd_g
  have hL_tend : Tendsto (fun n : ℕ ↦ ⟪gLp n, gvLp n⟫_ℝ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ⟪G, gvLp n⟫_ℝ) atTop (𝓝 0) := by
      have heq_ibp (n : ℕ) : ⟪G, gvLp n⟫_ℝ = ∫ y, v n y * ψ y ∂σ := by
        rw [L2.inner_def]
        have hcongr : (fun x ↦ ⟪G x, gvLp n x⟫_ℝ) =ᵐ[volume]
            fun x ↦ ⟪G x, gradient (v n) x⟫_ℝ := by
          filter_upwards [(hgv_mem n).coeFn_toLp] with x hx
          rw [hx]
        rw [integral_congr_ae hcongr]
        exact hG_ibp (v n) ((hv_cd n).of_le (by simp)) (hv_supp n)
      simp_rw [heq_ibp]
      obtain ⟨_, _, _, h_ae_tend⟩ := tendsto_heatPotential_ae_surface hΩ ψ
      rw [← integral_zero (EuclideanSpace ℝ (Fin 3)) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ |ψ y|)
        (fun n ↦ (((hv_cd n).continuous.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)))
        ((Lp.memLp ψ).integrable one_le_two).abs ?_ ?_
      · intro n
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (expNegInvGlue_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (expNegInvGlue_le_one _)
      · filter_upwards [h_ae_tend, hS_nn] with y hy_tend hy_nn
        have hy_nn' : (0 : ℝ) ≤ LayerPotential.singleLayerOp hΩ ψ y := hy_nn
        have hlim : Tendsto (fun n : ℕ ↦ v n y) atTop
            (𝓝 (expNegInvGlue (-(LayerPotential.singleLayerOp hΩ ψ y) - ε))) :=
          ((expNegInvGlue.contDiff (n := 0)).continuous.continuousAt.tendsto).comp
            (hy_tend.sub_const ε)
        have h0 : expNegInvGlue (-(LayerPotential.singleLayerOp hΩ ψ y) - ε) = 0 :=
          expNegInvGlue.zero_of_nonpos (by linarith)
        rw [h0] at hlim
        simpa using hlim.mul_const (ψ y)
    have h2 : Tendsto (fun n : ℕ ↦ ⟪gLp n - G, gvLp n⟫_ℝ) atTop (𝓝 0) := by
      have hbd2 (n : ℕ) : ‖⟪gLp n - G, gvLp n⟫_ℝ‖ ≤ (4 * C_g) * ‖gLp n - G‖ := by
        rw [Real.norm_eq_abs]
        calc |⟪gLp n - G, gvLp n⟫_ℝ|
            ≤ ‖gLp n - G‖ * ‖gvLp n‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖gLp n - G‖ * (4 * ‖gLp n‖) := mul_le_mul_of_nonneg_left (hnorm_gv_le n)
              (norm_nonneg _)
          _ ≤ ‖gLp n - G‖ * (4 * C_g) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC_g n) zero_le_four) (norm_nonneg _)
          _ = (4 * C_g) * ‖gLp n - G‖ := by ring
      have hlim2 : Tendsto (fun n : ℕ ↦ (4 * C_g) * ‖gLp n - G‖) atTop (𝓝 0) := by
        have hnorm0 : Tendsto (fun n : ℕ ↦ ‖gLp n - G‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hG
        simpa using hnorm0.const_mul (4 * C_g)
      exact squeeze_zero_norm hbd2 hlim2
    have hsum : (fun n : ℕ ↦ ⟪gLp n, gvLp n⟫_ℝ) =
        fun n ↦ ⟪G, gvLp n⟫_ℝ + ⟪gLp n - G, gvLp n⟫_ℝ := by
      ext n; rw [inner_sub_left]; ring
    rw [hsum]
    simpa using h1.add h2
  have hgrad_v_sq_tend :
      Tendsto (fun n : ℕ ↦ ∫ x, ‖gradient (v n) x‖ ^ 2) atTop (𝓝 0) := by
    have hbd (n : ℕ) : ∫ x, ‖gradient (v n) x‖ ^ 2 ≤ 4 * ⟪gLp n, gvLp n⟫_ℝ := by
      have hrhs : ⟪gLp n, gvLp n⟫_ℝ = ∫ x, ⟪gradient (w n) x, gradient (v n) x⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp,
          (hgv_mem n).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      rw [hrhs, ← integral_const_mul]
      have hint_gw_gv : Integrable (fun x ↦ ⟪gradient (w n) x, gradient (v n) x⟫_ℝ) := by
        have hm_w := memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)
        refine (hm_w.norm.integrable_mul (hgv_mem n).norm).mono'
          (hm_w.aestronglyMeasurable.inner (hgv_mem n).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact abs_real_inner_le_norm _ _
      refine integral_mono (hgv_mem n).norm.integrable_sq (hint_gw_gv.const_mul 4) fun x ↦ ?_
      have hpt_grad : ⟪gradient (w n) x, gradient (v n) x⟫_ℝ =
          deriv expNegInvGlue (w n x - ε) * ‖gradient (w n) x‖ ^ 2 := by
        rw [hgrad_v n x, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hpt_grad, hgrad_v n x, norm_smul, Real.norm_eq_abs, mul_pow]
      have hder := deriv_expNegInvGlue_bounds (w n x - ε)
      rw [abs_of_nonneg hder.1, sq (deriv expNegInvGlue (w n x - ε))]
      calc deriv expNegInvGlue (w n x - ε) * deriv expNegInvGlue (w n x - ε) *
            ‖gradient (w n) x‖ ^ 2
          ≤ 4 * deriv expNegInvGlue (w n x - ε) * ‖gradient (w n) x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hder.2 hder.1) (sq_nonneg _)
        _ = 4 * (deriv expNegInvGlue (w n x - ε) * ‖gradient (w n) x‖ ^ 2) := by ring
    have hnn (n : ℕ) : 0 ≤ ∫ x, ‖gradient (v n) x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact squeeze_zero hnn hbd (by simpa using hL_tend.const_mul 4)
  have hv_sq_tend : Tendsto (fun n : ℕ ↦ ∫ x, (v n x) ^ 2) atTop (𝓝 0) := by
    have hbd (n : ℕ) :
        ∫ x, (v n x) ^ 2 ≤ (4 * (R + 1) ^ 2) * ∫ x, ‖gradient (v n) x‖ ^ 2 :=
      integral_sq_le_grad_sq_of_tsupport_subset_ball (hv_cd n) (hv_supp n) (by positivity)
        (hv_tsupp n)
    have hnn (n : ℕ) : 0 ≤ ∫ x, (v n x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact squeeze_zero hnn hbd (by simpa using hgrad_v_sq_tend.const_mul (4 * (R + 1) ^ 2))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl x₀ hx₀
  have hv_ball_tend : Tendsto (fun n : ℕ ↦ ∫ x in ball x₀ r, (v n x) ^ 2) atTop (𝓝 0) := by
    have hbd (n : ℕ) : ∫ x in ball x₀ r, (v n x) ^ 2 ≤ ∫ x, (v n x) ^ 2 := by
      have hv_sq_int : Integrable (fun x ↦ (v n x) ^ 2) :=
        ((hv_cd n).continuous.pow 2).integrable_of_hasCompactSupport
          ((hv_supp n).comp_left (zero_pow two_ne_zero))
      exact setIntegral_le_integral hv_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hnn (n : ℕ) : 0 ≤ ∫ x in ball x₀ r, (v n x) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    exact squeeze_zero hnn hbd hv_sq_tend
  have ⟨hU_cd, _⟩ := contDiffOn_two_singleLayerPotential3D hΩ ψ
  let f_lim : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (expNegInvGlue (-U x - ε)) ^ 2
  have hv_ball_lim :
      Tendsto (fun n : ℕ ↦ ∫ x in ball x₀ r, (v n x) ^ 2) atTop
        (𝓝 (∫ x in ball x₀ r, f_lim x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((hv_cd n).continuous.pow 2).aestronglyMeasurable.restrict)
      (integrableOn_const (C := (1 : ℝ)) (hs := MeasureTheory.measure_ball_lt_top.ne)) ?_ ?_
    · intro n
      rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun x _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb0 := expNegInvGlue_nonneg (w n x - ε)
      have hb1 := expNegInvGlue_le_one (w n x - ε)
      nlinarith
    · rw [ae_restrict_iff' measurableSet_ball]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hx_compl : x ∉ frontier Ω := hr_sub hx
      have htend_x := tendsto_heatPotential_compl_frontier hΩ ψ hx_compl
      have hlim_v : Tendsto (fun n : ℕ ↦ v n x) atTop (𝓝 (expNegInvGlue (-U x - ε))) :=
        ((expNegInvGlue.contDiff (n := 0)).continuous.continuousAt.tendsto).comp
          (htend_x.sub_const ε)
      exact hlim_v.pow 2
  have hf_zero : ∫ x in ball x₀ r, f_lim x = 0 := tendsto_nhds_unique hv_ball_lim hv_ball_tend
  have hf_cont : ContinuousOn f_lim (ball x₀ r) := by
    have hU_cont : ContinuousOn U (ball x₀ r) := (hU_cd.continuousOn).mono hr_sub
    exact ((expNegInvGlue.contDiff (n := 0)).continuous.comp_continuousOn
      (hU_cont.neg.sub continuousOn_const)).pow 2
  have hf_int : IntegrableOn f_lim (ball x₀ r) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := MeasureTheory.measure_ball_lt_top.ne)).mono'
      (hf_cont.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun x _ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb0 := expNegInvGlue_nonneg (-U x - ε)
    have hb1 := expNegInvGlue_le_one (-U x - ε)
    nlinarith
  have hf_pos : 0 < f_lim x₀ := by
    dsimp only [f_lim]
    have hneg_pos : 0 < -U x₀ - ε := by dsimp [ε, U]; linarith
    exact sq_pos_of_pos (expNegInvGlue.pos_of_pos hneg_pos)
  have hpos : 0 < ∫ x in ball x₀ r, f_lim x := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf_cont x₀ (mem_ball_self hr_pos)
      (f_lim x₀ / 2) (half_pos hf_pos)
    let δ' : ℝ := min r δ
    have hδ'_pos : 0 < δ' := lt_min hr_pos hδ_pos
    have hsub : ball x₀ δ' ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hge_half : ∀ x ∈ ball x₀ δ', f_lim x₀ / 2 ≤ f_lim x := fun x hx ↦ by
      have hx_dist : dist x x₀ < δ := (mem_ball.mp hx).trans_le (min_le_right _ _)
      have hfd := hδ x (hsub hx) hx_dist
      rw [Real.dist_eq] at hfd
      linarith [abs_sub_lt_iff.mp hfd]
    have hvol_pos : 0 < volume.real (ball x₀ δ') :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hδ'_pos).ne'
        MeasureTheory.measure_ball_lt_top.ne
    have hmono := setIntegral_mono_on
      (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
      (hf_int.mono_set hsub) measurableSet_ball hge_half
    have hset_mono := setIntegral_mono_set hf_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hsub hx)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact lt_of_lt_of_le (mul_pos (half_pos hf_pos) hvol_pos) (hmono.trans hset_mono)
  linarith

/-- **Boundary normal-flux sign inequality**: if `0 ≤ᵐ[σ] singleLayerOp hΩ ψ` on `∂Ω`, and
`η ∈ C²_c(ℝ³)` is nonnegative with `tsupport (gradient η)` disjoint from `frontier Ω` and
`singleLayerOp hΩ ψ = 0` `σ`-a.e. on `tsupport η`, then `-∫ y, η y * ψ y ∂σ ≤ 0`. -/
theorem integral_frontier_neg_le_zero_of_singleLayerOp_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    (hS_nn : 0 ≤ᵐ[TauCeti.PDE.euclideanSurfaceMeasure Ω] LayerPotential.singleLayerOp hΩ ψ)
    {η : EuclideanSpace ℝ (Fin 3) → ℝ} (hη_cd : ContDiff ℝ 2 η)
    (hη_supp : HasCompactSupport η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_grad : Disjoint (tsupport (gradient η)) (frontier Ω))
    (hη_zero : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω,
      x ∈ tsupport η → LayerPotential.singleLayerOp hΩ ψ x = 0) :
    -(∫ y, η y * ψ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω) ≤ 0 := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let U := LayerPotential.singleLayerPotential3D Ω ψ
  have hU_nn : ∀ x ∈ (frontier Ω)ᶜ, 0 ≤ U x :=
    singleLayerPotential3D_nonneg_of_singleLayerOp_nonneg hΩ ψ hS_nn
  have hZ_open : IsOpen {x ∈ (frontier Ω)ᶜ | U x = 0} :=
    isOpen_zero_locus_of_singleLayerPotential3D_nonneg hΩ ψ hU_nn
  let K : Set (EuclideanSpace ℝ (Fin 3)) := tsupport (gradient η)
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ (frontier Ω)ᶜ | U x = 0}
  have hgrad_supp : HasCompactSupport (gradient η) :=
    (hη_supp.fderiv ℝ).comp_left (map_zero _)
  have hK_comp : IsCompact K := hgrad_supp.isCompact
  have hK_sub : K ⊆ (frontier Ω)ᶜ := hη_grad.subset_compl_right
  have ⟨hU_cd, _⟩ := contDiffOn_two_singleLayerPotential3D hΩ ψ
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, U x = 0 ∨ 2 * δ ≤ U x := by
    by_cases hne : (K \ Z).Nonempty
    · have hKZ_comp : IsCompact (K \ Z) := hK_comp.diff hZ_open
      have hKZ_sub : K \ Z ⊆ (frontier Ω)ᶜ := Set.sdiff_subset.trans hK_sub
      obtain ⟨xₘ, hxₘ_mem, hxₘ_min⟩ :=
        hKZ_comp.exists_isMinOn hne ((hU_cd.continuousOn).mono hKZ_sub)
      have hxₘ_pos : 0 < U xₘ :=
        lt_of_le_of_ne (hU_nn xₘ (hKZ_sub hxₘ_mem)) fun h0 ↦ hxₘ_mem.2 ⟨hKZ_sub hxₘ_mem, h0.symm⟩
      refine ⟨U xₘ / 2, half_pos hxₘ_pos, fun x hxK ↦ ?_⟩
      by_cases hxZ : x ∈ Z
      · exact Or.inl hxZ.2
      · have hmin : U xₘ ≤ U x := hxₘ_min ⟨hxK, hxZ⟩
        exact Or.inr (by linarith)
    · refine ⟨1, one_pos, fun x hxK ↦ Or.inl ?_⟩
      by_contra hnot
      exact hne ⟨x, hxK, fun hxZ ↦ hnot hxZ.2⟩
  obtain ⟨δ, hδ_pos, hK_dich⟩ := hδ
  let g : ℝ → ℝ := fun u ↦ Real.smoothTransition (1 - u / δ)
  have hg_cd : ContDiff ℝ ∞ g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const δ))
  have hg_nonneg (u : ℝ) : 0 ≤ g u := Real.smoothTransition.nonneg _
  have hg_le_one (u : ℝ) : g u ≤ 1 := Real.smoothTransition.le_one _
  have hg_anti : Antitone g := fun a b hab ↦
    Real.smoothTransition.monotone (by linarith [div_le_div_of_nonneg_right hab hδ_pos.le])
  have hg_deriv_nonpos (u : ℝ) : deriv g u ≤ 0 := hg_anti.deriv_nonpos
  have hg_zero_of_ge {u : ℝ} (hu : δ ≤ u) : g u = 0 := by
    have h1 : 1 ≤ u / δ := (one_le_div hδ_pos).mpr hu
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hg_zero : g 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨M_η, hM_η⟩ := hη_supp.exists_bound_of_continuous hη_cd.continuous
  have hM_η_nn : 0 ≤ M_η := (norm_nonneg _).trans (hM_η 0)
  have hg_deriv_bd : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ u : ℝ, |deriv g u| ≤ M_g := by
    have hcont : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    let M_st : ℝ := max M₀ 0
    have hM_st : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M_st := fun s ↦ by
      by_cases hs0 : s < 0
      · have heq : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hs0] with r hr
          exact Real.smoothTransition.zero_of_nonpos hr.le
        rw [heq.deriv_eq, deriv_const', abs_zero]; exact le_max_right _ _
      · by_cases hs1 : 1 < s
        · have heq : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hs1] with r hr
            exact Real.smoothTransition.one_of_one_le hr.le
          rw [heq.deriv_eq, deriv_const', abs_zero]; exact le_max_right _ _
        · exact (Real.norm_eq_abs _ ▸ hM₀ s ⟨not_lt.mp hs0, not_lt.mp hs1⟩).trans (le_max_left _ _)
    refine ⟨M_st / δ, div_nonneg (le_max_right _ _) hδ_pos.le, fun u ↦ ?_⟩
    have harg : HasDerivAt (fun r : ℝ ↦ 1 - r / δ) (-(1 / δ)) u := by
      have := ((hasDerivAt_id u).div_const δ).const_sub 1
      refine this.congr_deriv ?_; ring
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (1 - u / δ)) (1 - u / δ) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have hcomp : HasDerivAt g (deriv Real.smoothTransition (1 - u / δ) * (-(1 / δ))) u := by
      simpa [g, Function.comp_def] using hst.comp u harg
    rw [hcomp.deriv, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / δ), mul_one_div]
    exact div_le_div_of_nonneg_right (hM_st _) hδ_pos.le
  obtain ⟨M_g, hM_g_nn, hM_g⟩ := hg_deriv_bd
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let w : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ heatPotential Ω ψ (t n) (T n) x
  have ht_pos (n : ℕ) : 0 < t n := one_div_pos.mpr (Nat.cast_add_one_pos n)
  have htT (n : ℕ) : t n ≤ T n := by
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact ((one_div_le_one_div_of_le (by positivity) hge).trans_eq (div_one (1 : ℝ))).trans hge
  let v : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦ η x * g (-w n x)
  have hv_cd (n : ℕ) : ContDiff ℝ 2 (v n) :=
    hη_cd.mul ((hg_cd.comp ((contDiff_heatPotential hΩ ψ (ht_pos n) (htT n)).neg)).of_le (by simp))
  have hv_supp (n : ℕ) : HasCompactSupport (v n) := hη_supp.mul_right
  obtain ⟨G, hG, hG_ibp, hG_ae⟩ := exists_limit_gradient_heatPotential hΩ ψ
  let gLp : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := fun n ↦
    (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).toLp (gradient (w n))
  have hgrad_η_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hη_cd.continuous_fderiv (by simp))
  have hgη_mem : MemLp (gradient η) 2 volume :=
    hgrad_η_cont.memLp_of_hasCompactSupport hgrad_supp
  let gηLp : Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := hgη_mem.toLp (gradient η)
  have hgv_mem (n : ℕ) : MemLp (gradient (v n)) 2 volume := by
    have hgc : Continuous (gradient (v n)) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        ((hv_cd n).continuous_fderiv (by simp))
    have hgs : HasCompactSupport (gradient (v n)) :=
      ((hv_supp n).fderiv ℝ).comp_left (map_zero _)
    exact hgc.memLp_of_hasCompactSupport hgs
  let gvLp : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := fun n ↦
    (hgv_mem n).toLp (gradient (v n))
  have hgrad_v (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
      gradient (v n) x = g (-w n x) • gradient η x +
        (-η x * deriv g (-w n x)) • gradient (w n) x := by
    have hfd_η : HasFDerivAt η (fderiv ℝ η x) x :=
      (hη_cd.differentiable (by simp) x).hasFDerivAt
    have hfd_negw : HasFDerivAt (fun z ↦ -w n z) (-(fderiv ℝ (w n) x)) x :=
      ((contDiff_heatPotential hΩ ψ (ht_pos n) (htT n)).differentiable
        (by simp) x).hasFDerivAt.neg
    have hd_g : HasDerivAt g (deriv g (-w n x)) (-w n x) :=
      ((hg_cd.differentiable (by simp) (-w n x))).hasDerivAt
    have hfd_comp : HasFDerivAt (fun z ↦ g (-w n z))
        (deriv g (-w n x) • (-(fderiv ℝ (w n) x))) x := by
      simpa [Function.comp_def] using hd_g.comp_hasFDerivAt x hfd_negw
    have hfd_v : HasFDerivAt (v n)
        (η x • (deriv g (-w n x) • (-(fderiv ℝ (w n) x))) + g (-w n x) • fderiv ℝ η x) x :=
      hfd_η.mul hfd_comp
    rw [gradient, hfd_v.fderiv, map_add, map_smul, map_smul, map_neg, add_comm]
    simp only [gradient, map_smul, smul_neg, smul_smul, neg_mul, neg_smul]
  have hbd_g : ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ n : ℕ, ‖gLp n‖ ≤ C_g := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hG) 1 zero_lt_one
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun n ↦ ‖gLp n‖)
    have hS_ne : S.Nonempty :=
      ⟨‖gLp 0‖, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
    let C_g : ℝ := max (S.max' hS_ne) (‖G‖ + 1)
    refine ⟨C_g, le_trans (norm_nonneg _) (le_trans (Finset.le_max' S ‖gLp 0‖
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N)))) (le_max_left _ _)),
      fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)))
        (le_max_left _ _)
    · have hd := hN n (by omega)
      rw [dist_eq_norm] at hd
      have htri : ‖gLp n‖ ≤ ‖gLp n - G‖ + ‖G‖ := by
        simpa [sub_add_cancel] using norm_add_le (gLp n - G) G
      exact le_trans (by linarith) (le_max_right _ _)
  obtain ⟨C_g, hC_g_nn, hC_g⟩ := hbd_g
  have hbd_gv : ∃ C_gv : ℝ, 0 ≤ C_gv ∧ ∀ n : ℕ, ‖gvLp n‖ ≤ C_gv := by
    let C_gv : ℝ := Real.sqrt (2 * ‖gηLp‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * C_g ^ 2)
    refine ⟨C_gv, Real.sqrt_nonneg _, fun n ↦ ?_⟩
    have hsq : ‖gvLp n‖ ^ 2 ≤ C_gv ^ 2 := by
      have h1 : ‖gvLp n‖ ^ 2 = ∫ x, ‖gradient (v n) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hgv_mem n).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have h2 : ‖gηLp‖ ^ 2 = ∫ x, ‖gradient η x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgη_mem.coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have h3 : ‖gLp n‖ ^ 2 = ∫ x, ‖gradient (w n) x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp]
          with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      have hpt_sq (x : EuclideanSpace ℝ (Fin 3)) :
          ‖gradient (v n) x‖ ^ 2 ≤
            2 * ‖gradient η x‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * ‖gradient (w n) x‖ ^ 2 := by
        have htri : ‖gradient (v n) x‖ ≤ ‖gradient η x‖ + (M_η * M_g) * ‖gradient (w n) x‖ := by
          rw [hgrad_v n x]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)]
            exact mul_le_of_le_one_left (norm_nonneg _) (hg_le_one _)
          · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hη_nn x)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_η x)) (hM_g _)
                (abs_nonneg _) hM_η_nn)
              (norm_nonneg _)
        have hsq1 : ‖gradient (v n) x‖ ^ 2 ≤
            (‖gradient η x‖ + (M_η * M_g) * ‖gradient (w n) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖gradient η x‖ - (M_η * M_g) * ‖gradient (w n) x‖)]
      have hint_w : Integrable (fun x ↦ ‖gradient (w n) x‖ ^ 2) :=
        (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).norm.integrable_sq
      have hint_rhs : Integrable (fun x ↦
          2 * ‖gradient η x‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * ‖gradient (w n) x‖ ^ 2) :=
        (hgη_mem.norm.integrable_sq.const_mul 2).add (hint_w.const_mul _)
      have hmono : ∫ x, ‖gradient (v n) x‖ ^ 2 ≤
          2 * (∫ x, ‖gradient η x‖ ^ 2) +
            2 * (M_η * M_g) ^ 2 * (∫ x, ‖gradient (w n) x‖ ^ 2) := by
        refine (integral_mono (hgv_mem n).norm.integrable_sq hint_rhs hpt_sq).trans_eq ?_
        rw [integral_add (hgη_mem.norm.integrable_sq.const_mul 2) (hint_w.const_mul _),
          integral_const_mul, integral_const_mul]
      have hC_g_sq : ‖gLp n‖ ^ 2 ≤ C_g ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC_g n) 2
      have hC_gv_sq : C_gv ^ 2 = 2 * ‖gηLp‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * C_g ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [h1, hC_gv_sq]
      calc ∫ x, ‖gradient (v n) x‖ ^ 2
          ≤ 2 * ‖gηLp‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * ‖gLp n‖ ^ 2 := by
              rw [h2, h3]; exact hmono
        _ ≤ 2 * ‖gηLp‖ ^ 2 + 2 * (M_η * M_g) ^ 2 * C_g ^ 2 := by gcongr
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) hsq
  obtain ⟨C_gv, hC_gv_nn, hC_gv⟩ := hbd_gv
  have hLHS_tend :
      Tendsto (fun n : ℕ ↦ ⟪gLp n, gvLp n⟫_ℝ) atTop (𝓝 (∫ y, η y * ψ y ∂σ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ⟪G, gvLp n⟫_ℝ) atTop (𝓝 (∫ y, η y * ψ y ∂σ)) := by
      have heq_ibp (n : ℕ) : ⟪G, gvLp n⟫_ℝ = ∫ y, v n y * ψ y ∂σ := by
        rw [L2.inner_def]
        have hcongr : (fun x ↦ ⟪G x, gvLp n x⟫_ℝ) =ᵐ[volume]
            fun x ↦ ⟪G x, gradient (v n) x⟫_ℝ := by
          filter_upwards [(hgv_mem n).coeFn_toLp] with x hx
          rw [hx]
        rw [integral_congr_ae hcongr]
        exact hG_ibp (v n) (hv_cd n) (hv_supp n)
      simp_rw [heq_ibp]
      obtain ⟨_, _, _, h_ae_tend⟩ := tendsto_heatPotential_ae_surface hΩ ψ
      refine tendsto_integral_of_dominated_convergence (fun y ↦ M_η * |ψ y|)
        (fun n ↦ (((hv_cd n).continuous.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)))
        (((Lp.memLp ψ).integrable one_le_two).abs.const_mul M_η) ?_ ?_
      · intro n
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hη_nn y),
          abs_of_nonneg (hg_nonneg _), mul_assoc]
        exact mul_le_mul ((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM_η y))
          (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _))
          (mul_nonneg (hg_nonneg _) (abs_nonneg _)) hM_η_nn
      · filter_upwards [h_ae_tend, hη_zero] with y hy_tend hy_zero
        by_cases hy_supp : y ∈ tsupport η
        · have hy_S0 : LayerPotential.singleLayerOp hΩ ψ y = 0 := hy_zero hy_supp
          have hlim_neg : Tendsto (fun n : ℕ ↦ -w n y) atTop (𝓝 0) := by
            simpa [hy_S0, w, t, T] using hy_tend.neg
          have hlim_g : Tendsto (fun n : ℕ ↦ g (-w n y)) atTop (𝓝 (1 : ℝ)) := by
            simpa [Function.comp_def, hg_zero] using
              ((hg_cd.continuous.continuousAt.tendsto).comp hlim_neg)
          simpa [v] using (hlim_g.const_mul (η y)).mul_const (ψ y)
        · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
          simp [v, hη0]
    have h2 : Tendsto (fun n : ℕ ↦ ⟪gLp n - G, gvLp n⟫_ℝ) atTop (𝓝 0) := by
      have hbd2 (n : ℕ) : ‖⟪gLp n - G, gvLp n⟫_ℝ‖ ≤ C_gv * ‖gLp n - G‖ := by
        rw [Real.norm_eq_abs]
        calc |⟪gLp n - G, gvLp n⟫_ℝ|
            ≤ ‖gLp n - G‖ * ‖gvLp n‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖gLp n - G‖ * C_gv := mul_le_mul_of_nonneg_left (hC_gv n) (norm_nonneg _)
          _ = C_gv * ‖gLp n - G‖ := by ring
      have hlim2 : Tendsto (fun n : ℕ ↦ C_gv * ‖gLp n - G‖) atTop (𝓝 0) := by
        have hnorm0 : Tendsto (fun n : ℕ ↦ ‖gLp n - G‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hG
        simpa using hnorm0.const_mul C_gv
      exact squeeze_zero_norm hbd2 hlim2
    have hsum : (fun n : ℕ ↦ ⟪gLp n, gvLp n⟫_ℝ) =
        fun n ↦ ⟪G, gvLp n⟫_ℝ + ⟪gLp n - G, gvLp n⟫_ℝ := by
      ext n; rw [inner_sub_left]; ring
    rw [hsum]
    simpa using h1.add h2
  have hgrad_part_tend :
      Tendsto (fun n : ℕ ↦ ∫ x, g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ)
        atTop (𝓝 0) := by
    let err : ℕ → ℝ := fun n ↦ ∫ x, g (-w n x) * ⟪gradient (w n) x - G x, gradient η x⟫_ℝ
    let main : ℕ → ℝ := fun n ↦ ∫ x, g (-w n x) * ⟪G x, gradient η x⟫_ℝ
    have hint_part (n : ℕ) :
        Integrable (fun x ↦ g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ) := by
      have hm_w := memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)
      refine (hm_w.norm.integrable_mul hgη_mem.norm).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact ((hg_cd.continuous.comp
          ((contDiff_heatPotential hΩ ψ (ht_pos n)
            (htT n)).continuous.neg)).aestronglyMeasurable).mul
          (hm_w.aestronglyMeasurable.inner hgrad_η_cont.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _)).trans
          (abs_real_inner_le_norm _ _)
    have hint_G (n : ℕ) :
        Integrable (fun x ↦ g (-w n x) * ⟪G x, gradient η x⟫_ℝ) := by
      refine ((Lp.memLp G).norm.integrable_mul hgη_mem.norm).mono' ?_
        (Eventually.of_forall fun x ↦ ?_)
      · exact ((hg_cd.continuous.comp
          ((contDiff_heatPotential hΩ ψ (ht_pos n)
            (htT n)).continuous.neg)).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable G).inner hgrad_η_cont.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _)).trans
          (abs_real_inner_le_norm _ _)
    have hint_err (n : ℕ) :
        Integrable (fun x ↦ g (-w n x) * ⟪gradient (w n) x - G x, gradient η x⟫_ℝ) := by
      have hcongr : (fun x ↦ g (-w n x) * ⟪gradient (w n) x - G x, gradient η x⟫_ℝ) =
          fun x ↦ g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ -
            g (-w n x) * ⟪G x, gradient η x⟫_ℝ := by
        ext x; rw [inner_sub_left]; ring
      rw [hcongr]
      exact (hint_part n).sub (hint_G n)
    have hsplit (n : ℕ) :
        (∫ x, g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ) = main n + err n := by
      dsimp only [main, err]
      rw [← integral_add (hint_G n) (hint_err n)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← mul_add, ← inner_add_left, add_sub_cancel]
    have herr_tend : Tendsto err atTop (𝓝 0) := by
      have hbd (n : ℕ) : ‖err n‖ ≤ ‖gηLp‖ * ‖gLp n - G‖ := by
        dsimp only [err]
        rw [Real.norm_eq_abs]
        calc |∫ x, g (-w n x) * ⟪gradient (w n) x - G x, gradient η x⟫_ℝ|
            ≤ ∫ x, ‖g (-w n x) * ⟪gradient (w n) x - G x, gradient η x⟫_ℝ‖ := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖gLp n x - G x‖ * ‖gηLp x‖ := by
                have hcongr_rhs : (fun x ↦ ‖gLp n x - G x‖ * ‖gηLp x‖) =ᵐ[volume]
                    fun x ↦ ‖gradient (w n) x - G x‖ * ‖gradient η x‖ := by
                  filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp,
                    hgη_mem.coeFn_toLp] with x hx1 hx2
                  rw [hx1, hx2]
                rw [integral_congr_ae hcongr_rhs]
                refine integral_mono (hint_err n).norm
                  (((memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).sub
                    (Lp.memLp G)).norm.integrable_mul hgη_mem.norm) fun x ↦ ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
                exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _)).trans
                  (abs_real_inner_le_norm _ _)
          _ = ∫ x, ‖(gLp n - G) x‖ * ‖gηLp x‖ := by
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub (gLp n) G] with x hx
                rw [hx, Pi.sub_apply]
          _ ≤ ‖gLp n - G‖ * ‖gηLp‖ := by
                have hmem1 : MemLp (fun x ↦ ‖(gLp n - G) x‖) 2 volume :=
                  (Lp.memLp (gLp n - G)).norm
                have hmem2 : MemLp (fun x ↦ ‖gηLp x‖) 2 volume := (Lp.memLp gηLp).norm
                let u1 : Lp ℝ 2 volume := hmem1.toLp (fun x ↦ ‖(gLp n - G) x‖)
                let u2 : Lp ℝ 2 volume := hmem2.toLp (fun x ↦ ‖gηLp x‖)
                have hu1 : ‖u1‖ = ‖gLp n - G‖ := by
                  rw [Lp.norm_def, Lp.norm_def]
                  congr 1
                  exact (eLpNorm_congr_ae hmem1.coeFn_toLp).trans
                    (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
                have hu2 : ‖u2‖ = ‖gηLp‖ := by
                  rw [Lp.norm_def, Lp.norm_def]
                  congr 1
                  exact (eLpNorm_congr_ae hmem2.coeFn_toLp).trans
                    (eLpNorm_norm _ (Lp.aestronglyMeasurable _))
                calc ∫ x, ‖(gLp n - G) x‖ * ‖gηLp x‖
                    = ⟪u1, u2⟫_ℝ := by
                        rw [L2.inner_def]
                        refine integral_congr_ae ?_
                        filter_upwards [hmem1.coeFn_toLp, hmem2.coeFn_toLp] with x hx1 hx2
                        rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
                  _ ≤ ‖u1‖ * ‖u2‖ := real_inner_le_norm u1 u2
                  _ = ‖gLp n - G‖ * ‖gηLp‖ := by rw [hu1, hu2]
          _ = ‖gηLp‖ * ‖gLp n - G‖ := by ring
      have hlim : Tendsto (fun n : ℕ ↦ ‖gηLp‖ * ‖gLp n - G‖) atTop (𝓝 0) := by
        have hnorm0 : Tendsto (fun n : ℕ ↦ ‖gLp n - G‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hG
        simpa using hnorm0.const_mul ‖gηLp‖
      exact squeeze_zero_norm hbd hlim
    have hmain_tend : Tendsto main atTop (𝓝 0) := by
      have hint_dom : Integrable (fun x ↦ ‖G x‖ * ‖gradient η x‖) :=
        (Lp.memLp G).norm.integrable_mul hgη_mem.norm
      dsimp only [main]
      rw [← integral_zero (EuclideanSpace ℝ (Fin 3)) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖G x‖ * ‖gradient η x‖)
        (fun n ↦ (hint_G n).aestronglyMeasurable) hint_dom ?_ ?_
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _)).trans
          (abs_real_inner_le_norm _ _)
      · have hG_compl : ∀ᵐ x ∂volume, x ∈ (frontier Ω)ᶜ →
            G x = -gradient U x := by
          rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.isOpen_compl.measurableSet] at hG_ae
          exact hG_ae
        filter_upwards [hG_compl] with x hxG
        by_cases hxK : x ∈ K
        · have hx_compl : x ∈ (frontier Ω)ᶜ := hK_sub hxK
          rw [hxG hx_compl]
          rcases hK_dich x hxK with hU0 | hU_ge
          · have hxZ : x ∈ Z := ⟨hx_compl, hU0⟩
            have hnhds : Z ∈ nhds x := hZ_open.mem_nhds hxZ
            have heq0 : U =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
              filter_upwards [hnhds] with z hz
              exact hz.2
            have hgrad0 : gradient U x = 0 := by
              simp only [gradient, heq0.fderiv_eq]
              rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]
              simp
            simp [hgrad0]
          · have hlim_neg : Tendsto (fun n : ℕ ↦ -w n x) atTop (𝓝 (U x)) := by
              simpa [U, w, t, T] using (tendsto_heatPotential_compl_frontier hΩ ψ hx_compl).neg
            have hEv : ∀ᶠ n in atTop, δ ≤ -w n x := by
              have hball : Set.Ioi δ ∈ nhds (U x) :=
                isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith [hδ_pos, hU_ge]))
              filter_upwards [hlim_neg.eventually hball] with n hn
              exact le_of_lt hn
            obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
            exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
              simp [hg_zero_of_ge (hN n hn)]
        · have hgrad0 : gradient η x = 0 := image_eq_zero_of_notMem_tsupport hxK
          simp [hgrad0]
    simp_rw [hsplit]
    simpa using hmain_tend.add herr_tend
  have hle_step (n : ℕ) :
      (∫ x, g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ) ≤ ⟪gLp n, gvLp n⟫_ℝ := by
    have hrhs : ⟪gLp n, gvLp n⟫_ℝ = ∫ x, ⟪gradient (w n) x, gradient (v n) x⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp,
        (hgv_mem n).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [hrhs]
    have hint_lhs : Integrable (fun x ↦ g (-w n x) * ⟪gradient (w n) x, gradient η x⟫_ℝ) := by
      have hm_w := memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)
      refine (hm_w.norm.integrable_mul hgη_mem.norm).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact ((hg_cd.continuous.comp
          ((contDiff_heatPotential hΩ ψ (ht_pos n)
            (htT n)).continuous.neg)).aestronglyMeasurable).mul
          (hm_w.aestronglyMeasurable.inner hgrad_η_cont.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg_le_one _)).trans
          (abs_real_inner_le_norm _ _)
    have hint_rhs : Integrable (fun x ↦ ⟪gradient (w n) x, gradient (v n) x⟫_ℝ) := by
      have hm_w := memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)
      refine (hm_w.norm.integrable_mul (hgv_mem n).norm).mono'
        (hm_w.aestronglyMeasurable.inner (hgv_mem n).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    rw [hgrad_v n x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hnonneg : 0 ≤ (-η x * deriv g (-w n x)) * ‖gradient (w n) x‖ ^ 2 :=
      mul_nonneg (by nlinarith [hη_nn x, hg_deriv_nonpos (-w n x)]) (sq_nonneg _)
    linarith
  have hnonneg_int : 0 ≤ ∫ y, η y * ψ y ∂σ :=
    le_of_tendsto_of_tendsto hgrad_part_tend hLHS_tend (Eventually.of_forall hle_step)
  linarith

end PaperLib.LayerPotential

end
