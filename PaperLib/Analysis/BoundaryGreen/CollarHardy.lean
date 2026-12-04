module

public import PaperLib.Analysis.BoundaryGreen.CollarBarrier
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import PaperLib.Analysis.Sobolev.Hardy.Radial
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary-Distance `L²` Hardy Inequality on `W^{1,2}_0(Ω)`

This module proves the boundary-distance `L²` Hardy inequality on `W^{1,2}_0(Ω)` for every bounded
`C²` domain `Ω ⊆ ℝ^N` (`EuclideanSpace ℝ (Fin N)`, `1 ≤ N`), together with the failure of
`IntegrableOn (fun x ↦ (1 / Metric.boundaryDist Ω x) ^ 2) Ω volume` without zero boundary trace:

* `TauCeti.PDE.IsC2Domain.exists_boundary_hardy_w1p0`: there exists `C_H > 0` such that
  `∫ x in Ω, (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2 ≤`
  `C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2` for every
  `u ∈ TauCeti.w1p0Submodule volume Omega 2`.
* `TauCeti.PDE.IsC2Domain.not_integrableOn_inv_boundaryDist_sq`: failure of
  `1 / (Metric.boundaryDist Ω x) ^ 2 ∈ L¹(Ω)` for constant functions.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open PaperLib.PDE
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

section BoundaryHardy

private def coordBoxHardy {N : ℕ} (hN : 1 ≤ N) (a R : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | y ⟨0, hN⟩ ∈ Set.Ioo 0 a ∧ ∀ j : Fin N, j ≠ ⟨0, hN⟩ → y j ∈ Set.Ioo (-R) R}

private lemma measurableSet_coordBoxHardy {N : ℕ} (hN : 1 ≤ N) (a R : ℝ) :
    MeasurableSet (coordBoxHardy hN a R) := by
  have heq : coordBoxHardy hN a R =
      (fun y : EuclideanSpace ℝ (Fin N) ↦ y ⟨0, hN⟩) ⁻¹' Set.Ioo 0 a ∩
        ⋂ (j : Fin N) (_ : j ≠ ⟨0, hN⟩),
          (fun y : EuclideanSpace ℝ (Fin N) ↦ y j) ⁻¹' Set.Ioo (-R) R := by
    ext y; simp [coordBoxHardy]
  rw [heq]
  refine (measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).measurable).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).measurable

private lemma exists_chart_det_lower_bound {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : C2AlphaChart hN Ω 0) :
    ∃ c_J > 0, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) c.ρ,
      c_J ≤ |(fderiv ℝ c.Ψ y).det| := by
  have hcont : ContinuousOn (fun y ↦ |(fderiv ℝ c.Ψ y).det|) (Metric.closedBall 0 c.ρ) := by
    have hfd : ContinuousOn (fderiv ℝ c.Ψ) (Metric.ball 0 (2 * c.ρ)) :=
      c.hΨ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball one_le_two
    exact ContinuousLinearMap.continuous_det.abs.comp_continuousOn
      (hfd.mono (Metric.closedBall_subset_ball (by linarith [c.hρ])))
  obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) c.ρ).exists_isMinOn
      (Metric.nonempty_closedBall.mpr c.hρ.le) hcont
  have hdet_pos : 0 < |(fderiv ℝ c.Ψ y_min).det| := by
    have hy2 : y_min ∈ Metric.ball 0 (2 * c.ρ) :=
      Metric.closedBall_subset_ball (by linarith [c.hρ]) hy_min_mem
    have hΨd := ((c.hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy2)).differentiableAt
      two_ne_zero).hasFDerivAt
    have hΦd := ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds (c.hΨ_maps hy2))).differentiableAt
      two_ne_zero).hasFDerivAt
    have hev : id =ᶠ[𝓝 y_min] c.Φ ∘ c.Ψ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy2) fun z hz ↦ (c.hRight hz).symm
    have hcomp : (fderiv ℝ c.Φ (c.Ψ y_min)).comp (fderiv ℝ c.Ψ y_min) =
        ContinuousLinearMap.id ℝ _ :=
      ((hΦd.comp y_min hΨd).congr_of_eventuallyEq hev).unique (hasFDerivAt_id y_min)
    have hcomp_lin : ((fderiv ℝ c.Φ (c.Ψ y_min)).toLinearMap.comp
        (fderiv ℝ c.Ψ y_min).toLinearMap) = LinearMap.id := by
      rw [← ContinuousLinearMap.toLinearMap_comp, hcomp]; rfl
    have hmul : (fderiv ℝ c.Φ (c.Ψ y_min)).det * (fderiv ℝ c.Ψ y_min).det = 1 := by
      change LinearMap.det (fderiv ℝ c.Φ (c.Ψ y_min)).toLinearMap *
        LinearMap.det (fderiv ℝ c.Ψ y_min).toLinearMap = 1
      rw [← LinearMap.det_comp, hcomp_lin, LinearMap.det_id]
    exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hmul)
  exact ⟨|(fderiv ℝ c.Ψ y_min).det|, hdet_pos, fun y hy ↦ hy_min hy⟩

private lemma laplacian_eq_trace_fderiv_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ f) x : E →ₗ[ℝ] E) = Δ f x := by
  let b := stdOrthonormalBasis ℝ E
  let toDualSymm : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgrad_eq : (∇ f) = toDualSymm ∘ fderiv ℝ f := by ext y; simp [toDualSymm, gradient]
  have hfderiv_grad : fderiv ℝ (∇ f) x = toDualSymm.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hgrad_eq]
    exact (toDualSymm.hasFDerivAt.comp x hf'.hasFDerivAt).fderiv
  rw [LinearMap.trace_eq_sum_inner _ b,
    congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfderiv_grad]
  change ⟪b i, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x (b i))⟫_ℝ = _
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, iteratedFDeriv_two_apply]
  rfl

private lemma mul_le_half_sq_add {u v ε : ℝ} (hε : 0 < ε) :
    u * v ≤ (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 := by
  have hsq : 0 ≤ (ε * u - v) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : (ε / 2) * u ^ 2 + (1 / (2 * ε)) * v ^ 2 - u * v = (ε * u - v) ^ 2 / (2 * ε) := by
    field_simp [hε.ne']; ring
  linarith only [hsq, hid]

private lemma exists_collar_cutoff {N : ℕ} {hN : 1 ≤ N}
    {Ω W : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hW : IsOpen W)
    (hclW : closure (Metric.boundaryStrip Ω δ₀) ⊆ W) :
    ∃ (χ : EuclideanSpace ℝ (Fin N) → ℝ) (M_χ : ℝ),
      0 ≤ M_χ ∧
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ W ∩ Metric.boundaryDist Ω ⁻¹' Set.Iio (δ₀ / 2) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖∇ χ x‖ ≤ M_χ) ∧
      ∀ x ∈ Metric.boundaryStrip Ω (δ₀ / 4), χ x = 1 := by
  let K_strip : Set (EuclideanSpace ℝ (Fin N)) := closure (Metric.boundaryStrip Ω (δ₀ / 4))
  let U_strip : Set (EuclideanSpace ℝ (Fin N)) :=
    W ∩ Metric.boundaryDist Ω ⁻¹' Set.Iio (δ₀ / 2)
  have hK_cpt : IsCompact K_strip :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_minimal ((Metric.boundaryStrip_subset Ω (δ₀ / 4)).trans subset_closure)
        isClosed_closure)
  have hU_open : IsOpen U_strip :=
    hW.inter (isOpen_Iio.preimage (Metric.continuous_boundaryDist Ω))
  have hKU : K_strip ⊆ U_strip := fun x hx ↦ by
    refine ⟨hclW (closure_mono (Metric.boundaryStrip_mono_right Ω (by linarith)) hx), ?_⟩
    have hle : Metric.boundaryDist Ω x ≤ δ₀ / 4 := by
      have hsub : Metric.boundaryStrip Ω (δ₀ / 4) ⊆ {y | Metric.boundaryDist Ω y ≤ δ₀ / 4} :=
        fun y hy ↦ (Metric.mem_boundaryStrip_iff.mp hy).2.le
      exact closure_minimal hsub
        (isClosed_le (Metric.continuous_boundaryDist Ω) continuous_const) hx
    rw [Set.mem_preimage, Set.mem_Iio]
    linarith
  obtain ⟨χ, M_χ, hχ_cd, hχ_rng, hχ_one, hχ_cpt, hχ_tsupp, _, _, hχ_grad⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds hU_open hKU
  refine ⟨χ, max M_χ 0, le_max_right _ _, hχ_cd, hχ_cpt, hχ_tsupp,
    fun x ↦ hχ_rng (Set.mem_range_self x),
    fun x ↦ (hχ_grad x).trans (le_max_left _ _),
    fun x hx ↦ ?_⟩
  have hx_int : x ∈ interior (χ ⁻¹' {1}) := hχ_one (subset_closure hx)
  exact interior_subset hx_int

private lemma divergence_collar_hardy_field_eq {N : ℕ}
    {Ω W : Set (EuclideanSpace ℝ (Fin N))} {ρ_tilde χ : EuclideanSpace ℝ (Fin N) → ℝ}
    {δ₀ : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} (hOmega : (Omega : Set _) = Ω)
    [DecidablePred (· ∈ Ω)] [DecidablePred (· ∈ Metric.boundaryStrip Ω (δ₀ / 2))]
    (hW : IsOpen W) (hρ_cd : ContDiffOn ℝ 2 ρ_tilde W)
    (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_tsupp : tsupport χ ⊆ W ∩ Metric.boundaryDist Ω ⁻¹' Set.Iio (δ₀ / 2))
    (hρ_pos_strip : ∀ x ∈ Metric.boundaryStrip Ω δ₀, 0 < ρ_tilde x)
    (φ : 𝓓(Omega, ℝ)) :
    let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
      if x ∈ Ω then (χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x)) • ∇ ρ_tilde x else 0
    ContDiff ℝ 1 F ∧ HasCompactSupport F ∧
    ∀ x ∈ Ω,
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ F x : _ →ₗ[ℝ] _) =
        if x ∈ Metric.boundaryStrip Ω (δ₀ / 2) then
          χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) * Δ ρ_tilde x +
            ⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) +
            2 * χ x * ((φ : _ → ℝ) x / ρ_tilde x) * ⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ -
            χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2
        else 0 := by
  classical
  intro F
  have htsupp_φ : tsupport (φ : _ → ℝ) ⊆ Ω := hOmega ▸ φ.tsupport_subset
  have htsupp_F : tsupport F ⊆ tsupport (φ : _ → ℝ) := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
    by_contra hnot
    have hφ0 : (φ : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    dsimp only [F]
    split_ifs <;> simp [hφ0]
  have hF_cpt : HasCompactSupport F :=
    φ.hasCompactSupport.mono' (fun x hx ↦ htsupp_F (subset_tsupport F hx))
  have hF_cd : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxφ : x ∈ tsupport (φ : _ → ℝ)
    · by_cases hxχ : x ∈ tsupport χ
      · have hxU := hχ_tsupp hxχ
        have hxΩ : x ∈ Ω := htsupp_φ hxφ
        have hx_strip : x ∈ Metric.boundaryStrip Ω δ₀ := by
          refine Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, ?_⟩
          have hlt : Metric.boundaryDist Ω x < δ₀ / 2 := hxU.2
          have hpos : 0 < δ₀ / 2 := lt_of_le_of_lt (Metric.boundaryDist_nonneg Ω x) hlt
          linarith
        have hstrip_open : IsOpen (Metric.boundaryStrip Ω δ₀) :=
          (hOmega ▸ Omega.isOpen).boundaryStrip δ₀
        have hev : F =ᶠ[𝓝 x] fun y ↦ (χ y * ((φ : _ → ℝ) y ^ 2 / ρ_tilde y)) • ∇ ρ_tilde y := by
          filter_upwards [hstrip_open.mem_nhds hx_strip] with y hy
          dsimp only [F]
          exact ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Metric.boundaryStrip_subset Ω δ₀ hy))
        have hρ_at : ContDiffAt ℝ 2 ρ_tilde x := hρ_cd.contDiffAt (hW.mem_nhds hxU.1)
        have hgrad_at : ContDiffAt ℝ 1 (∇ ρ_tilde) x := by
          have hgrad_eq : (∇ ρ_tilde) =
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm ∘ fderiv ℝ ρ_tilde :=
            funext fun y ↦ rfl
          rw [hgrad_eq]
          exact ((InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin N))).symm.contDiff.contDiffAt.comp
            x (hρ_at.fderiv_right le_rfl))
        have hnum_at : ContDiffAt ℝ 1 (fun y ↦ χ y * ((φ : _ → ℝ) y ^ 2 / ρ_tilde y)) x :=
          ((hχ_cd.of_le (by simp)).contDiffAt).mul
            (((φ.contDiff.of_le (by simp)).contDiffAt.pow 2).div
              (hρ_at.of_le one_le_two) (hρ_pos_strip x hx_strip).ne')
        exact (hnum_at.smul hgrad_at).congr_of_eventuallyEq hev
      · have hev : F =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxχ] with y hy
          have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
          dsimp only [F]
          split_ifs <;> simp [hχ0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds hxφ] with y hy
        have hφ0 : (φ : _ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [F]
        split_ifs <;> simp [hφ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hF_cd, hF_cpt, fun x hxΩ ↦ ?_⟩
  by_cases hx_s : x ∈ Metric.boundaryStrip Ω (δ₀ / 2)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx_s)]
    have hx_lt : Metric.boundaryDist Ω x < δ₀ / 2 := (Metric.mem_boundaryStrip_iff.mp hx_s).2
    have hδ₀_pos : 0 < δ₀ := by linarith [Metric.boundaryDist_nonneg Ω x]
    have hx_s0 : x ∈ Metric.boundaryStrip Ω δ₀ :=
      Metric.boundaryStrip_mono_right Ω (by linarith) hx_s
    have hρ_pos : 0 < ρ_tilde x := hρ_pos_strip x hx_s0
    have hstrip_open : IsOpen (Metric.boundaryStrip Ω δ₀) :=
      (hOmega ▸ Omega.isOpen).boundaryStrip δ₀
    have hev : F =ᶠ[𝓝 x] fun y ↦ (χ y * ((φ : _ → ℝ) y ^ 2 / ρ_tilde y)) • ∇ ρ_tilde y := by
      filter_upwards [hstrip_open.mem_nhds hx_s0] with y hy
      dsimp only [F]
      exact ite_eq_left_iff.mpr fun hnot ↦
        False.elim (hnot (Metric.boundaryStrip_subset Ω δ₀ hy))
    rw [hev.fderiv_eq]
    by_cases hxχ : x ∈ tsupport χ
    · have hxW : x ∈ W := (hχ_tsupp hxχ).1
      have hρ_at : ContDiffAt ℝ 2 ρ_tilde x := hρ_cd.contDiffAt (hW.mem_nhds hxW)
      have hρ_diff : DifferentiableAt ℝ ρ_tilde x :=
        (hρ_at.of_le one_le_two).differentiableAt one_ne_zero
      have hχ_diff : DifferentiableAt ℝ χ x := (hχ_cd.differentiable (by simp)) x
      have hφ_diff : DifferentiableAt ℝ (φ : _ → ℝ) x := (φ.contDiff.differentiable (by simp)) x
      have hgrad_diff : DifferentiableAt ℝ (∇ ρ_tilde) x := by
        have hgrad_eq : (∇ ρ_tilde) =
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm ∘ fderiv ℝ ρ_tilde :=
          funext fun y ↦ rfl
        rw [hgrad_eq]
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.differentiableAt).comp
          x ((hρ_at.fderiv_right le_rfl).differentiableAt one_ne_zero)
      let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ χ y * ((φ : _ → ℝ) y ^ 2 / ρ_tilde y)
      have hdg : HasFDerivAt g
          (((φ : _ → ℝ) x ^ 2 / ρ_tilde x) • fderiv ℝ χ x +
            (2 * χ x * ((φ : _ → ℝ) x / ρ_tilde x)) • fderiv ℝ (φ : _ → ℝ) x -
            (χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2)) • fderiv ℝ ρ_tilde x) x := by
        have hd_div : HasFDerivAt (fun y ↦ (φ : _ → ℝ) y ^ 2 / ρ_tilde y)
            ((2 * ((φ : _ → ℝ) x / ρ_tilde x)) • fderiv ℝ (φ : _ → ℝ) x -
              ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) • fderiv ℝ ρ_tilde x) x := by
          have hd_mul : HasFDerivAt (fun y ↦ (φ : _ → ℝ) y ^ 2 * (ρ_tilde y)⁻¹)
              ((2 * ((φ : _ → ℝ) x / ρ_tilde x)) • fderiv ℝ (φ : _ → ℝ) x -
                ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) • fderiv ℝ ρ_tilde x) x := by
            refine ((hφ_diff.hasFDerivAt.pow 2).mul
              ((hasFDerivAt_inv hρ_pos.ne').comp x hρ_diff.hasFDerivAt)).congr_fderiv ?_
            ext v
            simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
              Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, nsmul_eq_mul,
              Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, smul_eq_mul]
            field_simp [hρ_pos.ne']
            ring
          simpa only [div_eq_mul_inv] using hd_mul
        refine (hχ_diff.hasFDerivAt.mul hd_div).congr_fderiv ?_
        ext v
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [TauCeti.trace_fderiv_smul hdg.differentiableAt hgrad_diff,
        laplacian_eq_trace_fderiv_gradient hρ_at]
      rw [hdg.fderiv]
      simp only [g, sub_apply, add_apply, smul_apply, smul_eq_mul]
      have hinner_χ : fderiv ℝ χ x (∇ ρ_tilde x) = ⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      have hinner_φ : fderiv ℝ (φ : _ → ℝ) x (∇ ρ_tilde x) =
          ⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ := by
        simp [gradient, InnerProductSpace.toDual_symm_apply]
      have hinner_ρ : fderiv ℝ ρ_tilde x (∇ ρ_tilde x) = ‖∇ ρ_tilde x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, gradient]
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin N))).symm
      rw [hinner_χ, hinner_φ, hinner_ρ]
      ring
    · have hχ_ev : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxχ
      have hχ0 : χ x = 0 := hχ_ev.eq_of_nhds
      have hgχ0 : ∇ χ x = 0 := by rw [gradient, hχ_ev.fderiv_eq]; simp
      have hF_ev : (fun y ↦ (χ y * ((φ : _ → ℝ) y ^ 2 / ρ_tilde y)) • ∇ ρ_tilde y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hχ_ev] with y hy; simp [hy]
      rw [hF_ev.fderiv_eq]
      simp [hχ0, hgχ0]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx_s hmem)]
    have hx_not_χ : x ∉ tsupport χ := fun hxχ ↦
      hx_s (Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, (hχ_tsupp hxχ).2⟩)
    have hF_ev : F =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx_not_χ] with y hy
      have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      dsimp only [F]; split_ifs <;> simp [hχ0]
    rw [hF_ev.fderiv_eq]
    simp

private lemma exists_boundary_hardy_test_of_opens {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (hOmega : (Omega : Set _) = Ω) :
    ∃ C_H > 0, ∀ φ : 𝓓(Omega, ℝ),
      IntegrableOn (fun x ↦ ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2) Ω volume ∧
      ∫ x in Ω, ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 ≤
        C_H * ∫ x in Ω, ‖∇ (φ : _ → ℝ) x‖ ^ 2 := by
  classical
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW, _, hclW, hρ_cd, _,
    hc₁, hc₁₂, hc₃, hc₃₄, hM₀, hstrip⟩ := hΩ.exists_collarDefiningFunction
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hc₄ : 0 < c₄ := hc₃.trans_le hc₃₄
  obtain ⟨χ, M_χ, hM_χ, hχ_cd, _, hχ_tsupp, hχ_rng, hχ_grad, hχ_one⟩ :=
    exists_collar_cutoff hΩ hδ₀ hW hclW
  obtain ⟨R_ball, hΩ_ball⟩ := hΩ.isBounded.subset_ball 0
  let α_lhs : ℝ := c₃ ^ 2 / c₂ ^ 2
  have hα_lhs_pos : 0 < α_lhs := by positivity
  let B₁ : ℝ := (M₀ + M_χ * c₄) / c₁
  have hB₁_nn : 0 ≤ B₁ := by positivity
  let ε₁ : ℝ := α_lhs / (2 * (B₁ + 1))
  let ε₂ : ℝ := α_lhs / 2
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  let C_L2 : ℝ := B₁ / (2 * ε₁) + α_lhs * (16 / δ₀ ^ 2)
  let C_grad : ℝ := 2 * c₄ ^ 2 / (c₁ ^ 2 * ε₂)
  let C_H : ℝ := (C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2) + 1
  have hC_L2_nn : 0 ≤ C_L2 := by positivity
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC_H_pos : 0 < C_H := by
    have hq_nn : 0 ≤ (C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2) := by positivity
    have hCH_def : C_H = (C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2) + 1 := rfl
    linarith only [hq_nn, hCH_def]
  have hρ_pos_strip : ∀ x ∈ Metric.boundaryStrip Ω δ₀, 0 < ρ_tilde x := fun x hx ↦
    lt_of_lt_of_le (mul_pos hc₁ (Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty
      (Metric.mem_boundaryStrip_iff.mp hx).1)) (hstrip x hx).1
  refine ⟨C_H, hC_H_pos, ?_⟩
  · intro φ
    have htsupp_φ : tsupport (φ : _ → ℝ) ⊆ Ω := hOmega ▸ φ.tsupport_subset
    have hint_φ_hardy : IntegrableOn (fun x ↦ ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2)
        Ω volume := by
      let K_φ : Set (EuclideanSpace ℝ (Fin N)) := tsupport (φ : _ → ℝ)
      have hK_cpt : IsCompact K_φ := φ.hasCompactSupport.isCompact
      have hdist_cont : ContinuousOn (Metric.boundaryDist Ω) K_φ :=
        (Metric.continuous_boundaryDist Ω).continuousOn
      obtain ⟨r_min, hr_pos, hr_le⟩ :
          ∃ r_min > 0, ∀ x ∈ K_φ, r_min ≤ Metric.boundaryDist Ω x := by
        by_cases hKne : K_φ.Nonempty
        · obtain ⟨x_m, hx_m, hmin⟩ := hK_cpt.exists_isMinOn hKne hdist_cont
          exact ⟨Metric.boundaryDist Ω x_m,
            Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty (htsupp_φ hx_m),
            fun x hx ↦ hmin hx⟩
        · rw [not_nonempty_iff_eq_empty] at hKne
          exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (by rw [hKne] at hx; exact hx)⟩
      have hcont_φ : Continuous (fun x ↦ ((φ : _ → ℝ) x) ^ 2) := (φ.contDiff.continuous).pow 2
      obtain ⟨M_φ, hM_φ⟩ := hK_cpt.exists_bound_of_continuousOn hcont_φ.continuousOn
      have hmeas : AEStronglyMeasurable (fun x ↦ ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2)
          (volume.restrict Ω) :=
        ((φ.contDiff.continuous.measurable.div
          (Metric.continuous_boundaryDist Ω).measurable).pow_const 2).aestronglyMeasurable
      refine IntegrableOn.of_bound hΩ.isBounded.measure_lt_top hmeas
        ((max M_φ 0) / r_min ^ 2) ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hxK : x ∈ K_φ
      · have hnum : ((φ : _ → ℝ) x) ^ 2 ≤ max M_φ 0 := by
          have h := hM_φ x hxK
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
          exact h.trans (le_max_left _ _)
        have hden : r_min ^ 2 ≤ Metric.boundaryDist Ω x ^ 2 :=
          sq_le_sq' (by linarith [hr_le x hxK]) (hr_le x hxK)
        rw [div_pow]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      · have hφ0 : (φ : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hxK
        simp only [hφ0, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    refine ⟨hint_φ_hardy, ?_⟩
    obtain ⟨hF_cd, hF_cpt, hdiv_eq⟩ := divergence_collar_hardy_field_eq (Omega := Omega) (δ₀ := δ₀)
      hOmega hW hρ_cd hχ_cd hχ_tsupp hρ_pos_strip φ
    let F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
      if x ∈ Ω then (χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x)) • ∇ ρ_tilde x else 0
    have hdiv_zero : ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ F x : _ →ₗ[ℝ] _) ∂volume = 0 :=
      TauCeti.integral_trace_fderiv_eq_zero (mu := volume) hF_cd hF_cpt
    have hdiv_Ω : ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ F x : _ →ₗ[ℝ] _) ∂volume = 0 := by
      rw [← hdiv_zero]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_
      have hxK : x ∉ tsupport (φ : _ → ℝ) := fun hxK ↦ hxΩ (htsupp_φ hxK)
      have hF_ev : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds hxK] with y hy
        have hφ0 : (φ : _ → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp only [F]; split_ifs <;> simp [hφ0]
      rw [hF_ev.fderiv_eq]; simp
    have hdiv_int : IntegrableOn (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (fderiv ℝ F x : _ →ₗ[ℝ] _)) Ω volume := by
      let trCLM : (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun A ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (A : _ →ₗ[ℝ] _)
            map_add' := fun A B ↦ by simp
            map_smul' := fun c A ↦ by simp }
      have htr_cont : Continuous (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
          (fderiv ℝ F x : _ →ₗ[ℝ] _)) :=
        trCLM.continuous.comp (hF_cd.continuous_fderiv one_ne_zero)
      exact htr_cont.continuousOn.integrableOn_compact hΩ.isCompact_closure |>.mono_set
        subset_closure
    let T_lhs : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ Metric.boundaryStrip Ω (δ₀ / 2) then
        χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2
      else 0
    let T_rhs : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if x ∈ Metric.boundaryStrip Ω (δ₀ / 2) then
        χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) * Δ ρ_tilde x +
          ⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) +
          2 * χ x * ((φ : _ → ℝ) x / ρ_tilde x) * ⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ
      else 0
    have hT_lhs_int : IntegrableOn T_lhs Ω volume := by
      have hdom : ∀ x ∈ Ω,
          ‖T_lhs x‖ ≤ (c₄ ^ 2 / c₁ ^ 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 := by
        intro x hxΩ
        dsimp only [T_lhs]
        split_ifs with hxs
        · have hxs0 : x ∈ Metric.boundaryStrip Ω δ₀ :=
            Metric.boundaryStrip_mono_right Ω (by linarith) hxs
          have hd_pos : 0 < Metric.boundaryDist Ω x :=
            Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
          obtain ⟨hρ_lo, _, _, hg_hi, _⟩ := hstrip x hxs0
          have hρ_pos : 0 < ρ_tilde x := hρ_pos_strip x hxs0
          have hc₁d_nn : 0 ≤ c₁ * Metric.boundaryDist Ω x := mul_nonneg hc₁.le hd_pos.le
          have hterm_nn : 0 ≤ χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2 :=
            mul_nonneg (mul_nonneg (hχ_rng x).1 (div_nonneg (sq_nonneg _) (sq_nonneg _)))
              (sq_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hterm_nn]
          have hden : (c₁ * Metric.boundaryDist Ω x) ^ 2 ≤ ρ_tilde x ^ 2 :=
            sq_le_sq' (by linarith only [hc₁d_nn, hρ_lo]) hρ_lo
          have hg_sq : ‖∇ ρ_tilde x‖ ^ 2 ≤ c₄ ^ 2 := sq_le_sq' (by linarith) hg_hi
          calc χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2
              ≤ 1 * ((φ : _ → ℝ) x ^ 2 / (c₁ * Metric.boundaryDist Ω x) ^ 2) * c₄ ^ 2 := by
                gcongr
                exact (hχ_rng x).2
            _ = (c₄ ^ 2 / c₁ ^ 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 := by
                field_simp [hc₁.ne', hd_pos.ne']
        · simp only [norm_zero]; positivity
      have hmeas_lhs : AEStronglyMeasurable T_lhs (volume.restrict Ω) := by
        let s₂ := Metric.boundaryStrip Ω (δ₀ / 2)
        have hs₂_meas : MeasurableSet s₂ :=
          Metric.measurableSet_boundaryStrip hΩ.isOpen.measurableSet _
        have hs₂_sub_W : s₂ ⊆ W :=
          (Metric.boundaryStrip_mono_right Ω (half_le_self hδ₀.le)).trans
            (subset_closure.trans hclW)
        have hρ_cont_s₂ : ContinuousOn ρ_tilde s₂ := hρ_cd.continuousOn.mono hs₂_sub_W
        have hgρ_cont_s₂ : ContinuousOn (∇ ρ_tilde) s₂ :=
          (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
            ((hρ_cd.continuousOn_fderiv_of_isOpen hW one_le_two).mono hs₂_sub_W)
        have h_in_meas : AEStronglyMeasurable
            (fun x ↦ χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2)
            ((volume.restrict Ω).restrict s₂) := by
          have hcont_in : ContinuousOn
              (fun x ↦ χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2) s₂ := by
            refine ((hχ_cd.continuous.continuousOn.mul
              ((φ.contDiff.continuous.pow 2).continuousOn.div (hρ_cont_s₂.pow 2)
                fun x hx ↦ pow_ne_zero 2 (hρ_pos_strip x
                  (Metric.boundaryStrip_mono_right Ω (half_le_self hδ₀.le) hx)).ne')).mul
              (hgρ_cont_s₂.norm.pow 2))
          exact hcont_in.aestronglyMeasurable hs₂_meas
        have h_piece : T_lhs = s₂.piecewise
            (fun x ↦ χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2) 0 := by
          ext x; simp [T_lhs, s₂, Set.piecewise]
        rw [h_piece]
        exact AEStronglyMeasurable.piecewise hs₂_meas.nullMeasurableSet h_in_meas
          aestronglyMeasurable_const
      exact (hint_φ_hardy.const_mul (c₄ ^ 2 / c₁ ^ 2)).mono' hmeas_lhs
        ((ae_restrict_mem hΩ.isOpen.measurableSet).mono hdom)
    have hT_rhs_eq : ∀ x ∈ Ω, T_rhs x =
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ F x : _ →ₗ[ℝ] _) + T_lhs x := by
      intro x hxΩ
      dsimp only [T_rhs, T_lhs]
      rw [hdiv_eq x hxΩ]
      split_ifs <;> ring
    have hT_rhs_int : IntegrableOn T_rhs Ω volume :=
      (hdiv_int.add hT_lhs_int).congr_fun
        (fun x hxΩ ↦ (hT_rhs_eq x hxΩ).symm) hΩ.isOpen.measurableSet
    have hbal : ∫ x in Ω, T_lhs x = ∫ x in Ω, T_rhs x := by
      have hsum : ∫ x in Ω, T_rhs x =
          (∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (fderiv ℝ F x : _ →ₗ[ℝ] _)) +
            ∫ x in Ω, T_lhs x := by
        rw [← integral_add hdiv_int hT_lhs_int]
        exact setIntegral_congr_fun hΩ.isOpen.measurableSet hT_rhs_eq
      rw [hsum, hdiv_Ω, zero_add]
    let A : ℝ := ∫ x in Ω, ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2
    let L : ℝ := ∫ x in Ω, ((φ : _ → ℝ) x) ^ 2
    let G : ℝ := ∫ x in Ω, ‖∇ (φ : _ → ℝ) x‖ ^ 2
    have hA_nn : 0 ≤ A := setIntegral_nonneg hΩ.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
    have hL_int : IntegrableOn (fun x ↦ ((φ : _ → ℝ) x) ^ 2) Ω volume :=
      ((φ.contDiff.continuous.pow 2).continuousOn.integrableOn_compact
        hΩ.isCompact_closure).mono_set subset_closure
    have hG_int : IntegrableOn (fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2) Ω volume := by
      have hg_cont : Continuous (fun x ↦ ‖∇ (φ : _ → ℝ) x‖ ^ 2) :=
        (((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (φ.contDiff.continuous_fderiv (by simp))).norm).pow 2
      exact (hg_cont.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    have hL_le_G : L ≤ (2 * R_ball) ^ 2 * G := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball (p := 2)
        (Omega := Omega) (hOmega.symm ▸ hΩ_ball) (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
      have hval_sq :
          ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)‖ ^ 2 = L := by
        dsimp only [L]
        rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
        have hcongr :
            ∫ x in ↑Omega,
              (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x) ^ 2 =
              ∫ x in ↑Omega, ((φ : _ → ℝ) x) ^ 2 :=
          integral_congr_ae ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
            fun x hx ↦ by dsimp only; rw [hx])
        rw [hcongr]
        congr 1
        exact congrArg volume.restrict hOmega
      have hgrad_sq :
          ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)‖ ^ 2 = G := by
        dsimp only [G]
        rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
          TauCeti.W1p.gradient_ofTestFunctionₗ]
        have hcongr :
            ∫ x in ↑Omega, ‖TauCeti.gradientTestFunctionLp 2 φ x‖ ^ 2 =
              ∫ x in ↑Omega, ‖∇ (φ : _ → ℝ) x‖ ^ 2 :=
          integral_congr_ae ((TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ).mono
            fun x hx ↦ by dsimp only; rw [hx])
        rw [hcongr]
        congr 1
        exact congrArg volume.restrict hOmega
      have hnonneg_v :
          0 ≤ ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)‖ :=
        norm_nonneg _
      have hsq := sq_le_sq' (by linarith only [hnonneg_v, hp]) hp
      rw [hval_sq, mul_pow, hgrad_sq] at hsq
      exact hsq
    let RHS_dom : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      (B₁ * (ε₁ / 2) + ε₂ / 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
        (B₁ / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2 +
        C_grad * ‖∇ (φ : _ → ℝ) x‖ ^ 2
    have hRHS_dom_int : IntegrableOn RHS_dom Ω volume :=
      ((hint_φ_hardy.const_mul _).add (hL_int.const_mul _)).add (hG_int.const_mul _)
    have hRHS_pt : ∀ x ∈ Ω, T_rhs x ≤ RHS_dom x := by
      intro x hxΩ
      dsimp only [T_rhs, RHS_dom, C_grad]
      split_ifs with hxs
      · have hxs0 : x ∈ Metric.boundaryStrip Ω δ₀ :=
          Metric.boundaryStrip_mono_right Ω (by linarith) hxs
        have hd_pos : 0 < Metric.boundaryDist Ω x :=
          Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
        obtain ⟨hρ_lo, _, _, hg_hi, hΔ_hi⟩ := hstrip x hxs0
        have hρ_pos : 0 < ρ_tilde x := hρ_pos_strip x hxs0
        have hinv_le : (ρ_tilde x)⁻¹ ≤ (c₁ * Metric.boundaryDist Ω x)⁻¹ :=
          inv_anti₀ (mul_pos hc₁ hd_pos) hρ_lo
        have ht12 : χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) * Δ ρ_tilde x +
            ⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) ≤
            B₁ * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
          have habs1 : |χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) * Δ ρ_tilde x| ≤
              (M₀ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hχ_rng x).1,
              abs_of_nonneg (div_nonneg (sq_nonneg _) hρ_pos.le)]
            calc χ x * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x) * |Δ ρ_tilde x|
                ≤ 1 * ((φ : _ → ℝ) x ^ 2 * (c₁ * Metric.boundaryDist Ω x)⁻¹) * M₀ := by
                  rw [div_eq_mul_inv]
                  gcongr
                  exact (hχ_rng x).2
              _ = (M₀ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
                  rw [mul_inv]; ring
          have habs2 : |⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x)| ≤
              (M_χ * c₄ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hρ_pos.le)]
            calc |⟪∇ χ x, ∇ ρ_tilde x⟫_ℝ| * ((φ : _ → ℝ) x ^ 2 / ρ_tilde x)
                ≤ (‖∇ χ x‖ * ‖∇ ρ_tilde x‖) *
                    ((φ : _ → ℝ) x ^ 2 * (c₁ * Metric.boundaryDist Ω x)⁻¹) := by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul (abs_real_inner_le_norm _ _)
                    (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _))
                    (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hρ_pos.le))
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              _ ≤ (M_χ * c₄) * ((φ : _ → ℝ) x ^ 2 * (c₁ * Metric.boundaryDist Ω x)⁻¹) := by
                  gcongr
                  exact hχ_grad x
              _ = (M_χ * c₄ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
                  rw [mul_inv]; ring
          have hsum_abs := (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add habs1 habs2))
          have hB1_eq : (M₀ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) +
              (M_χ * c₄ / c₁) * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) =
              B₁ * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) := by
            dsimp only [B₁]; ring
          exact hsum_abs.trans_eq hB1_eq
        have hamgm1 : ((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x ≤
            (ε₁ / 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
              (1 / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2 := by
          have hprod : ((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x =
              (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) * |(φ : _ → ℝ) x| := by
            rw [div_mul_eq_mul_div, ← sq, sq_abs]
          rw [hprod, div_pow]
          have h1 := mul_le_half_sq_add
            (u := |(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) (v := |(φ : _ → ℝ) x|) hε₁_pos
          rw [div_pow, sq_abs] at h1
          exact h1
        have ht3 : 2 * χ x * ((φ : _ → ℝ) x / ρ_tilde x) * ⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ ≤
            (2 * c₄ / c₁) * (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) * ‖∇ (φ : _ → ℝ) x‖ := by
          have habs3 :
              |2 * χ x * ((φ : _ → ℝ) x / ρ_tilde x) * ⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ| ≤
              (2 * c₄ / c₁) * (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) * ‖∇ (φ : _ → ℝ) x‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (hχ_rng x).1,
              abs_div, abs_of_pos hρ_pos]
            calc 2 * χ x * (|(φ : _ → ℝ) x| / ρ_tilde x) * |⟪∇ (φ : _ → ℝ) x, ∇ ρ_tilde x⟫_ℝ|
                ≤ 2 * 1 * (|(φ : _ → ℝ) x| * (c₁ * Metric.boundaryDist Ω x)⁻¹) *
                    (‖∇ (φ : _ → ℝ) x‖ * ‖∇ ρ_tilde x‖) := by
                  rw [div_eq_mul_inv]
                  exact mul_le_mul
                    (mul_le_mul (mul_le_mul_of_nonneg_left (hχ_rng x).2 zero_le_two)
                      (mul_le_mul_of_nonneg_left hinv_le (abs_nonneg _))
                      (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hρ_pos.le))
                      (by positivity : (0 : ℝ) ≤ 2 * 1))
                    (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
              _ ≤ 2 * 1 * (|(φ : _ → ℝ) x| * (c₁ * Metric.boundaryDist Ω x)⁻¹) *
                    (‖∇ (φ : _ → ℝ) x‖ * c₄) := by
                  gcongr
              _ = (2 * c₄ / c₁) * (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) *
                    ‖∇ (φ : _ → ℝ) x‖ := by
                  rw [mul_inv]; ring
          exact (le_abs_self _).trans habs3
        have hamgm2 :
            (2 * c₄ / c₁) * (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) * ‖∇ (φ : _ → ℝ) x‖ ≤
            (ε₂ / 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
              (2 * c₄ ^ 2 / (c₁ ^ 2 * ε₂)) * ‖∇ (φ : _ → ℝ) x‖ ^ 2 := by
          have h1 := mul_le_half_sq_add
            (u := |(φ : _ → ℝ) x| / Metric.boundaryDist Ω x)
            (v := (2 * c₄ / c₁) * ‖∇ (φ : _ → ℝ) x‖) hε₂_pos
          rw [div_pow, sq_abs] at h1
          have h2 :
              (2 * c₄ / c₁) * (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) *
                ‖∇ (φ : _ → ℝ) x‖ =
              (|(φ : _ → ℝ) x| / Metric.boundaryDist Ω x) *
                ((2 * c₄ / c₁) * ‖∇ (φ : _ → ℝ) x‖) := by ring
          have h3 : (1 / (2 * ε₂)) * ((2 * c₄ / c₁) * ‖∇ (φ : _ → ℝ) x‖) ^ 2 =
              (2 * c₄ ^ 2 / (c₁ ^ 2 * ε₂)) * ‖∇ (φ : _ → ℝ) x‖ ^ 2 := by
            field_simp [hc₁.ne', hε₂_pos.ne']
          rw [h2, ← h3, div_pow]
          exact h1
        have hstep1 : B₁ * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x) ≤
            (B₁ * (ε₁ / 2)) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
              (B₁ / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2 := by
          calc B₁ * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x)
              ≤ B₁ * ((ε₁ / 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
                  (1 / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2) :=
                mul_le_mul_of_nonneg_left hamgm1 hB₁_nn
            _ = (B₁ * (ε₁ / 2)) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
                  (B₁ / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2 := by ring
        linarith only [ht12, hstep1, ht3, hamgm2]
      · positivity
    have hLHS_bd : α_lhs * A ≤ (∫ x in Ω, T_lhs x) + α_lhs * (16 / δ₀ ^ 2) * L := by
      have hLHS_pt : ∀ x ∈ Ω,
          α_lhs * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 -
            (if x ∈ Metric.boundaryStrip Ω (δ₀ / 4) then 0 else
              α_lhs * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2) ≤ T_lhs x := by
        intro x hxΩ
        by_cases hx4 : x ∈ Metric.boundaryStrip Ω (δ₀ / 4)
        · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx4), sub_zero]
          have hxs2 : x ∈ Metric.boundaryStrip Ω (δ₀ / 2) :=
            Metric.boundaryStrip_mono_right Ω (by linarith) hx4
          have hxs0 : x ∈ Metric.boundaryStrip Ω δ₀ :=
            Metric.boundaryStrip_mono_right Ω (by linarith) hx4
          have hd_pos : 0 < Metric.boundaryDist Ω x :=
            Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
          obtain ⟨_, hρ_hi, hg_lo, _, _⟩ := hstrip x hxs0
          have hρ_pos : 0 < ρ_tilde x := hρ_pos_strip x hxs0
          have hden : ρ_tilde x ^ 2 ≤ (c₂ * Metric.boundaryDist Ω x) ^ 2 :=
            sq_le_sq' (by linarith) hρ_hi
          have hg_sq : c₃ ^ 2 ≤ ‖∇ ρ_tilde x‖ ^ 2 := sq_le_sq' (by linarith) hg_lo
          dsimp only [T_lhs]
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hxs2), hχ_one x hx4, one_mul]
          calc α_lhs * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2
              = ((φ : _ → ℝ) x ^ 2 / (c₂ * Metric.boundaryDist Ω x) ^ 2) * c₃ ^ 2 := by
                dsimp only [α_lhs]; field_simp [hc₂.ne', hd_pos.ne']
            _ ≤ ((φ : _ → ℝ) x ^ 2 / ρ_tilde x ^ 2) * ‖∇ ρ_tilde x‖ ^ 2 := by
                gcongr
        · rw [ite_eq_right_iff.mpr fun hmem ↦ False.elim (hx4 hmem), sub_self]
          dsimp only [T_lhs]
          split_ifs
          · exact mul_nonneg (mul_nonneg (hχ_rng x).1 (by positivity)) (sq_nonneg _)
          · exact le_rfl
      let R_int : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
        if x ∈ Metric.boundaryStrip Ω (δ₀ / 4) then 0 else
          α_lhs * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2
      have hR_int_meas : MeasurableSet (Metric.boundaryStrip Ω (δ₀ / 4)) :=
        Metric.measurableSet_boundaryStrip hΩ.isOpen.measurableSet _
      have hR_int_int : IntegrableOn R_int Ω volume := by
        refine (hint_φ_hardy.const_mul α_lhs).mono'
          ((measurable_const.ite hR_int_meas
            (((φ.contDiff.continuous.measurable.div
              (Metric.continuous_boundaryDist Ω).measurable).pow_const 2).const_mul
              α_lhs)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x _
        dsimp only [R_int]
        split_ifs
        · rw [norm_zero]
          exact mul_nonneg hα_lhs_pos.le (sq_nonneg _)
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα_lhs_pos.le (sq_nonneg _))]
      have hR_int_le : ∫ x in Ω, R_int x ≤ α_lhs * (16 / δ₀ ^ 2) * L := by
        have hpt : ∀ x ∈ Ω, R_int x ≤ α_lhs * (16 / δ₀ ^ 2) * ((φ : _ → ℝ) x) ^ 2 := by
          intro x hxΩ
          dsimp only [R_int]
          split_ifs with hx4
          · positivity
          · have hd_ge : δ₀ / 4 ≤ Metric.boundaryDist Ω x :=
              Metric.le_boundaryDist_of_mem_sdiff_boundaryStrip ⟨hxΩ, hx4⟩
            have hd_sq : (δ₀ / 4) ^ 2 ≤ Metric.boundaryDist Ω x ^ 2 :=
              sq_le_sq' (by linarith) hd_ge
            rw [div_pow]
            calc α_lhs * (((φ : _ → ℝ) x) ^ 2 / Metric.boundaryDist Ω x ^ 2)
                ≤ α_lhs * (((φ : _ → ℝ) x) ^ 2 / (δ₀ / 4) ^ 2) := by gcongr
              _ = α_lhs * (16 / δ₀ ^ 2) * ((φ : _ → ℝ) x) ^ 2 := by
                  field_simp [hδ₀.ne']; ring
        exact (setIntegral_mono_on hR_int_int
          (hL_int.const_mul _) hΩ.isOpen.measurableSet hpt).trans_eq (integral_const_mul _ _)
      have hLHS_int := setIntegral_mono_on ((hint_φ_hardy.const_mul α_lhs).sub hR_int_int)
        hT_lhs_int hΩ.isOpen.measurableSet hLHS_pt
      simp only [Pi.sub_apply] at hLHS_int
      rw [integral_sub (hint_φ_hardy.const_mul α_lhs) hR_int_int, integral_const_mul] at hLHS_int
      change α_lhs * A - ∫ x in Ω, R_int x ≤ ∫ x in Ω, T_lhs x at hLHS_int
      change ∫ x in Ω, R_int x ≤ α_lhs * (16 / δ₀ ^ 2) * L at hR_int_le
      linarith only [hLHS_int, hR_int_le]
    have hRHS_bd : ∫ x in Ω, T_rhs x ≤
        (B₁ * (ε₁ / 2) + ε₂ / 2) * A + (B₁ / (2 * ε₁)) * L + C_grad * G := by
      have h1 := setIntegral_mono_on hT_rhs_int hRHS_dom_int hΩ.isOpen.measurableSet hRHS_pt
      have h12_int : IntegrableOn
          (fun x ↦ (B₁ * (ε₁ / 2) + ε₂ / 2) * ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 +
            (B₁ / (2 * ε₁)) * ((φ : _ → ℝ) x) ^ 2) Ω volume :=
        (hint_φ_hardy.const_mul _).add (hL_int.const_mul _)
      have h2 : ∫ x in Ω, RHS_dom x =
          (B₁ * (ε₁ / 2) + ε₂ / 2) * A + (B₁ / (2 * ε₁)) * L + C_grad * G := by
        dsimp only [RHS_dom, A, L, G]
        rw [integral_add h12_int (hG_int.const_mul _),
          integral_add (hint_φ_hardy.const_mul _) (hL_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      linarith only [h1, h2]
    have heps_sum : B₁ * (ε₁ / 2) + ε₂ / 2 ≤ α_lhs / 2 := by
      have h1 : B₁ * (ε₁ / 2) ≤ α_lhs / 4 := by
        dsimp only [ε₁]
        have hpos : 0 < 2 * (B₁ + 1) := by positivity
        rw [show B₁ * (α_lhs / (2 * (B₁ + 1)) / 2) = (B₁ / (B₁ + 1)) * (α_lhs / 4) by
          field_simp; ring]
        have hfrac : B₁ / (B₁ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith [hα_lhs_pos]
      dsimp only [ε₂]
      linarith only [h1]
    have hA_comb : (α_lhs / 2) * A ≤ (C_L2 * (2 * R_ball) ^ 2 + C_grad) * G := by
      have hCL : C_L2 * L = (B₁ / (2 * ε₁)) * L + α_lhs * (16 / δ₀ ^ 2) * L := by
        dsimp only [C_L2]; ring
      have h1 : α_lhs * A ≤ (B₁ * (ε₁ / 2) + ε₂ / 2) * A + C_L2 * L + C_grad * G := by
        linarith only [hLHS_bd, hRHS_bd, hbal, hCL]
      have h2 : (B₁ * (ε₁ / 2) + ε₂ / 2) * A ≤ (α_lhs / 2) * A :=
        mul_le_mul_of_nonneg_right heps_sum hA_nn
      have h3 : C_L2 * L ≤ C_L2 * ((2 * R_ball) ^ 2 * G) :=
        mul_le_mul_of_nonneg_left hL_le_G hC_L2_nn
      linarith only [h1, h2, h3]
    have hG_nn : 0 ≤ G := setIntegral_nonneg hΩ.isOpen.measurableSet fun _ _ ↦ sq_nonneg _
    have hA_final : A ≤ ((C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2)) * G := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hA_comb]
    calc A ≤ ((C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2)) * G := hA_final
      _ ≤ C_H * G := by
          have hCH_eq : C_H * G = ((C_L2 * (2 * R_ball) ^ 2 + C_grad) / (α_lhs / 2)) * G + G := by
            dsimp only [C_H]; ring
          linarith only [hA_final, hG_nn, hCH_eq]

private lemma lp2_integrable_mul_norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := by
  have h1 := ((Lp.memLp f).integrable_mul (Lp.memLp g)).norm
  exact h1.congr (ae_of_all _ fun x ↦ by simp [Pi.mul_apply, norm_mul])

private lemma lp2_integral_norm_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : Lp ℝ 2 μ) : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hf_int2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hg_int2 : Integrable (fun x ↦ ‖g x‖ ^ 2) μ :=
    (Lp.memLp g).integrable_norm_pow two_ne_zero
  have hfg_int : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := lp2_integrable_mul_norm μ f g
  by_cases hfn : ‖f‖ = 0
  · have hf0 : f = 0 := norm_eq_zero.mp hfn
    have hae0 : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hf0, hx]
      simp
    rw [integral_congr_ae hae0, integral_zero, hfn, zero_mul]
  by_cases hgn : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hgn
    have hae0 : (fun x ↦ ‖f x‖ * ‖g x‖) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hg0, hx]
      simp
    rw [integral_congr_ae hae0, integral_zero, hgn, mul_zero]
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hfn)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hgn)
  have hpt : ∀ x, 2 * ‖f‖ * ‖g‖ * (‖f x‖ * ‖g x‖) ≤
      ‖g‖ ^ 2 * ‖f x‖ ^ 2 + ‖f‖ ^ 2 * ‖g x‖ ^ 2 := fun x ↦ by
    have h := two_mul_le_add_sq (‖g‖ * ‖f x‖) (‖f‖ * ‖g x‖)
    linarith only [h, show 2 * (‖g‖ * ‖f x‖) * (‖f‖ * ‖g x‖) =
      2 * ‖f‖ * ‖g‖ * (‖f x‖ * ‖g x‖) by ring,
      show (‖g‖ * ‖f x‖) ^ 2 + (‖f‖ * ‖g x‖) ^ 2 =
      ‖g‖ ^ 2 * ‖f x‖ ^ 2 + ‖f‖ ^ 2 * ‖g x‖ ^ 2 by ring]
  have hint_le : 2 * ‖f‖ * ‖g‖ * (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤
      ‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
    calc 2 * ‖f‖ * ‖g‖ * (∫ x, ‖f x‖ * ‖g x‖ ∂μ)
        = ∫ x, 2 * ‖f‖ * ‖g‖ * (‖f x‖ * ‖g x‖) ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, (‖g‖ ^ 2 * ‖f x‖ ^ 2 + ‖f‖ ^ 2 * ‖g x‖ ^ 2) ∂μ :=
          integral_mono (hfg_int.const_mul _) ((hf_int2.const_mul _).add (hg_int2.const_mul _)) hpt
      _ = ‖g‖ ^ 2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + ‖f‖ ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
          rw [integral_add (hf_int2.const_mul _) (hg_int2.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
          rw [MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f,
            MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g]
  have hden_pos : 0 < 2 * ‖f‖ * ‖g‖ := by positivity
  have hdiv : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖f‖ ^ 2 * ‖g‖ ^ 2) / (2 * ‖f‖ * ‖g‖) :=
    (le_div_iff₀' hden_pos).mpr hint_le
  have hsimp_rhs : (‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖f‖ ^ 2 * ‖g‖ ^ 2) / (2 * ‖f‖ * ‖g‖) = ‖f‖ * ‖g‖ := by
    field_simp [hf_pos.ne', hg_pos.ne']
    ring
  exact hdiv.trans_eq hsimp_rhs

private lemma lp2_regularized_div_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ρ : α → ℝ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_meas : Measurable ρ)
    {ε : ℝ} (hε : 0 < ε) (f : Lp ℝ 2 μ) :
    Integrable (fun x ↦ (f x / (ρ x + ε)) ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (f x / (ρ x + ε)) ^ 2) μ := by
    have hmul : AEStronglyMeasurable (fun x ↦ f x * (ρ x + ε)⁻¹) μ :=
      (Lp.aestronglyMeasurable f).mul (hρ_meas.add measurable_const).inv.aestronglyMeasurable
    have heq : (fun x ↦ (f x / (ρ x + ε)) ^ 2) =
        fun x ↦ (f x * (ρ x + ε)⁻¹) * (f x * (ρ x + ε)⁻¹) :=
      funext fun x ↦ by rw [div_eq_mul_inv, sq]
    rw [heq]
    exact hmul.mul hmul
  have hf_int2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  refine (hf_int2.const_mul (ε⁻¹ ^ 2)).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv, mul_comm,
    Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hρ_nn x]))
    (inv_anti₀ hε (by linarith [hρ_nn x])) 2

private lemma lp2_regularized_div_continuous {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ρ : α → ℝ) (hρ_nn : ∀ x, 0 ≤ ρ x) (hρ_meas : Measurable ρ)
    {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun f : Lp ℝ 2 μ ↦ ∫ x, (f x / (ρ x + ε)) ^ 2 ∂μ) := by
  rw [Metric.continuous_iff]
  intro v δ hδ
  let M_v : ℝ := ε⁻¹ ^ 2 * (2 * ‖v‖ + 1) + 1
  have hMv_pos : 0 < M_v := by positivity
  refine ⟨min 1 (δ / M_v), lt_min zero_lt_one (div_pos hδ hMv_pos), fun w hw ↦ ?_⟩
  have hvw_lt1 : ‖w - v‖ < 1 := (dist_eq_norm w v ▸ hw).trans_le (min_le_left _ _)
  have hvw_ltδ : ‖w - v‖ < δ / M_v := (dist_eq_norm w v ▸ hw).trans_le (min_le_right _ _)
  have hw_sum : ‖w‖ + ‖v‖ ≤ 2 * ‖v‖ + 1 := by
    have htri : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by simpa using norm_add_le (w - v) v
    linarith only [htri, hvw_lt1]
  have hint_w := lp2_regularized_div_integrable μ ρ hρ_nn hρ_meas hε w
  have hint_v := lp2_regularized_div_integrable μ ρ hρ_nn hρ_meas hε v
  have hdiff_eq : (∫ x, (w x / (ρ x + ε)) ^ 2 ∂μ) - (∫ x, (v x / (ρ x + ε)) ^ 2 ∂μ) =
      ∫ x, ((w x - v x) * (w x + v x)) / (ρ x + ε) ^ 2 ∂μ := by
    rw [← integral_sub hint_w hint_v]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [div_pow, div_pow]
    simp only [div_eq_mul_inv]
    ring
  have hcs : ∫ x, ‖w x - v x‖ * ‖w x + v x‖ ∂μ ≤ ‖w - v‖ * ‖w + v‖ := by
    have hae : ∫ x, ‖w x - v x‖ * ‖w x + v x‖ ∂μ = ∫ x, ‖(w - v) x‖ * ‖(w + v) x‖ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub w v, Lp.coeFn_add w v] with x hsub hadd
      rw [hsub, hadd, Pi.sub_apply, Pi.add_apply]
    rw [hae]
    exact lp2_integral_norm_mul_le μ (w - v) (w + v)
  have hint_abs : Integrable (fun x ↦ ε⁻¹ ^ 2 * (‖w x - v x‖ * ‖w x + v x‖)) μ := by
    have h1 := (lp2_integrable_mul_norm μ (w - v) (w + v)).const_mul (ε⁻¹ ^ 2)
    refine h1.congr ?_
    filter_upwards [Lp.coeFn_sub w v, Lp.coeFn_add w v] with x hsub hadd
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply]
  have habs_le : |(∫ x, (w x / (ρ x + ε)) ^ 2 ∂μ) - (∫ x, (v x / (ρ x + ε)) ^ 2 ∂μ)| ≤
      ε⁻¹ ^ 2 * ‖w - v‖ * (‖w‖ + ‖v‖) := by
    rw [hdiff_eq]
    calc |∫ x, ((w x - v x) * (w x + v x)) / (ρ x + ε) ^ 2 ∂μ|
        ≤ ∫ x, |((w x - v x) * (w x + v x)) / (ρ x + ε) ^ 2| ∂μ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ ((w x - v x) * (w x + v x)) / (ρ x + ε) ^ 2)
      _ ≤ ∫ x, ε⁻¹ ^ 2 * (‖w x - v x‖ * ‖w x + v x‖) ∂μ := by
          refine integral_mono_ae ((hint_w.sub hint_v).congr
            (ae_of_all _ fun x ↦ ?_)).norm hint_abs (ae_of_all _ fun x ↦ ?_)
          · dsimp only [Pi.sub_apply]
            rw [div_pow, div_pow]
            simp only [div_eq_mul_inv]
            ring
          · dsimp only
            have hden_pos : 0 < ρ x + ε := add_pos_of_nonneg_of_pos (hρ_nn x) hε
            rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hden_pos),
              div_eq_mul_inv, mul_comm, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            rw [← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le)
              (inv_anti₀ hε (by linarith [hρ_nn x])) 2
      _ = ε⁻¹ ^ 2 * ∫ x, ‖w x - v x‖ * ‖w x + v x‖ ∂μ := integral_const_mul _ _
      _ ≤ ε⁻¹ ^ 2 * (‖w - v‖ * ‖w + v‖) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ ε⁻¹ ^ 2 * (‖w - v‖ * (‖w‖ + ‖v‖)) := by
          gcongr
          exact norm_add_le w v
      _ = ε⁻¹ ^ 2 * ‖w - v‖ * (‖w‖ + ‖v‖) := by ring
  rw [Real.dist_eq]
  calc |(∫ x, (w x / (ρ x + ε)) ^ 2 ∂μ) - (∫ x, (v x / (ρ x + ε)) ^ 2 ∂μ)|
      ≤ (ε⁻¹ ^ 2 * (‖w‖ + ‖v‖)) * ‖w - v‖ := by linarith only [habs_le]
    _ ≤ M_v * ‖w - v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : ε⁻¹ ^ 2 * (‖w‖ + ‖v‖) ≤ ε⁻¹ ^ 2 * (2 * ‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left hw_sum (sq_nonneg _)
          dsimp only [M_v]; linarith only [h1]
    _ < M_v * (δ / M_v) := mul_lt_mul_of_pos_left hvw_ltδ hMv_pos
    _ = δ := mul_div_cancel₀ δ hMv_pos.ne'

private lemma exists_boundary_hardy_w1p0_of_opens {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (hOmega : (Omega : Set _) = Ω) :
    ∃ C_H > 0, ∀ u ∈ TauCeti.w1p0Submodule volume Omega 2,
      IntegrableOn (fun x ↦ (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2) Ω volume ∧
      ∫ x in Ω, (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2 ≤
        C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  obtain ⟨C_H, hC_H_pos, htest⟩ := exists_boundary_hardy_test_of_opens hΩ hOmega
  refine ⟨C_H, hC_H_pos, fun u hu ↦ ?_⟩
  have hreg_bd : ∀ k : ℕ,
      ∫ x in Ω, (TauCeti.W1p.value u x / (Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹)) ^ 2 ≤
        C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
    intro k
    let ε_k : ℝ := ((k : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε_k := inv_pos.mpr (by positivity)
    let L_k : TauCeti.W1p volume Omega 2 → ℝ := fun v ↦
      ∫ x in ↑Omega, (TauCeti.W1p.value v x / (Metric.boundaryDist Ω x + ε_k)) ^ 2
    let G_op := TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)
    let S_k : Set (TauCeti.W1p volume Omega 2) := {v | L_k v ≤ C_H * ‖G_op v‖ ^ 2}
    have hLk_eq : L_k =
        (fun f : Lp ℝ 2 (volume.restrict ↑Omega) ↦
          ∫ x in ↑Omega, (f x / (Metric.boundaryDist Ω x + ε_k)) ^ 2) ∘
          TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2) :=
      funext fun v ↦ by simp only [L_k, Function.comp_apply, TauCeti.W1p.valueL_apply]
    have hLk_cont : Continuous L_k := by
      rw [hLk_eq]
      exact (lp2_regularized_div_continuous (volume.restrict ↑Omega) (Metric.boundaryDist Ω)
        (Metric.boundaryDist_nonneg Ω) (Metric.continuous_boundaryDist Ω).measurable hε_pos).comp
        (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous
    have hS_closed : IsClosed S_k :=
      isClosed_le hLk_cont ((G_op.continuous.norm.pow 2).const_mul C_H)
    have hGop_norm : ∀ v : TauCeti.W1p volume Omega 2,
        ‖G_op v‖ ^ 2 = ∫ x in Ω, ‖TauCeti.W1p.gradient v x‖ ^ 2 := by
      intro v
      rw [← hOmega, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      simp only [G_op, TauCeti.W1p.gradientL_apply]
    have hu_mem : u ∈ S_k := by
      refine TauCeti.w1p0Submodule_subset_of_isClosed (s := S_k) hS_closed (fun φ ↦ ?_) hu
      change L_k (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) ≤
        C_H * ‖G_op (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ)‖ ^ 2
      rw [hGop_norm]
      have hval_ae :
          TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =ᵐ[volume.restrict Ω]
            (φ : _ → ℝ) := by
        rw [← hOmega]; exact TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ
      have hgrad_ae :
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =ᵐ[volume.restrict Ω]
            ∇ (φ : _ → ℝ) := by
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, ← hOmega]
        exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
      have h1 :
          L_k (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) ≤
            ∫ x in Ω, ((φ : _ → ℝ) x / Metric.boundaryDist Ω x) ^ 2 := by
        have hLk_phi :
            L_k (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) =
              ∫ x in Ω, ((φ : _ → ℝ) x / (Metric.boundaryDist Ω x + ε_k)) ^ 2 := by
          dsimp only [L_k]
          have hcongr :
              ∫ x in ↑Omega, (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x /
                (Metric.boundaryDist Ω x + ε_k)) ^ 2 =
                ∫ x in ↑Omega, ((φ : _ → ℝ) x / (Metric.boundaryDist Ω x + ε_k)) ^ 2 :=
            integral_congr_ae
              ((TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
                fun x hx ↦ by dsimp only; rw [hx])
          rw [hcongr]
          congr 1
          exact congrArg volume.restrict hOmega
        rw [hLk_phi]
        refine integral_mono_ae ?_ (htest φ).1 ?_
        · refine (htest φ).1.mono' (((φ.contDiff.continuous.div
              ((Metric.continuous_boundaryDist Ω).add continuous_const)
              fun x ↦ (add_pos_of_nonneg_of_pos (Metric.boundaryDist_nonneg Ω x)
                hε_pos).ne').pow 2).measurable.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_pow]
          have hd_pos := Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd_pos)
            (sq_le_sq' (by linarith) (by linarith))
        · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
          rw [div_pow, div_pow]
          have hd_pos := Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd_pos)
            (sq_le_sq' (by linarith) (by linarith))
      have h2 :
          ∫ x in Ω, ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x‖ ^ 2 =
            ∫ x in Ω, ‖∇ (φ : _ → ℝ) x‖ ^ 2 :=
        integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [h2]
      exact h1.trans (htest φ).2
    have hmem' := hu_mem
    change L_k u ≤ C_H * ‖G_op u‖ ^ 2 at hmem'
    have hLk_u : L_k u =
        ∫ x in Ω, (TauCeti.W1p.value u x / (Metric.boundaryDist Ω x + ε_k)) ^ 2 := by
      dsimp only [L_k]; congr 1; exact congrArg volume.restrict hOmega
    rw [← hLk_u]
    rwa [hGop_norm u] at hmem'
  let f_lim : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2
  have hf_meas : AEStronglyMeasurable f_lim (volume.restrict Ω) := by
    have heq : f_lim = fun x ↦
        (TauCeti.W1p.value u x * (Metric.boundaryDist Ω x)⁻¹) ^ 2 := by
      ext x; dsimp only [f_lim]; rw [div_eq_mul_inv]
    rw [heq]
    have hu_meas : AEStronglyMeasurable (TauCeti.W1p.value u) (volume.restrict Ω) := by
      rw [← hOmega]; exact Lp.aestronglyMeasurable (TauCeti.W1p.value u)
    exact (hu_meas.mul
      (Metric.continuous_boundaryDist Ω).measurable.inv.aestronglyMeasurable).pow 2
  let g_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((TauCeti.W1p.value u x / (Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹)) ^ 2)
  have hg_meas : ∀ k : ℕ, Measurable (g_seq k) := fun k ↦
    (((MeasureTheory.Lp.stronglyMeasurable (TauCeti.W1p.value u)).measurable.div
      ((Metric.continuous_boundaryDist Ω).add continuous_const).measurable).pow_const
        2).ennreal_ofReal
  have hg_tendsto : ∀ x ∈ Ω,
      Tendsto (fun k : ℕ ↦ g_seq k x) atTop (𝓝 (ENNReal.ofReal (f_lim x))) := by
    intro x hxΩ
    have hd_pos : 0 < Metric.boundaryDist Ω x :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty hxΩ
    have hε_tendsto : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden_tendsto : Tendsto (fun k : ℕ ↦ Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹)
        atTop (𝓝 (Metric.boundaryDist Ω x)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hval_tendsto : Tendsto
        (fun k : ℕ ↦ (TauCeti.W1p.value u x / (Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹)) ^ 2)
        atTop (𝓝 (f_lim x)) :=
      (tendsto_const_nhds.div hden_tendsto hd_pos.ne').pow 2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hval_tendsto
  have hRHS_nn : 0 ≤ C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
    mul_nonneg hC_H_pos.le (setIntegral_nonneg hΩ.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
  have hfatou : (∫⁻ x in Ω, ENNReal.ofReal (f_lim x) ∂volume) ≤
      ENNReal.ofReal (C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2) := by
    have hliminf_eq : (∫⁻ x in Ω, ENNReal.ofReal (f_lim x) ∂volume) =
        ∫⁻ x in Ω, liminf (fun k ↦ g_seq k x) atTop ∂volume :=
      setLIntegral_congr_fun hΩ.isOpen.measurableSet fun x hxΩ ↦ (hg_tendsto x hxΩ).liminf_eq.symm
    rw [hliminf_eq]
    refine (MeasureTheory.lintegral_liminf_le hg_meas).trans
      (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨k, hk⟩ := hb.exists
    refine hk.trans ?_
    have hint_uk : IntegrableOn
        (fun x ↦ (TauCeti.W1p.value u x / (Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹)) ^ 2)
        Ω volume := by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      have hu_int2 : IntegrableOn (fun x ↦ ‖TauCeti.W1p.value u x‖ ^ 2) Ω volume := by
        rw [← hOmega]; exact (Lp.memLp (TauCeti.W1p.value u)).integrable_norm_pow two_ne_zero
      refine (hu_int2.const_mul ((((k : ℝ) + 1)⁻¹)⁻¹ ^ 2)).mono'
        ((ENNReal.measurable_toReal.comp (hg_meas k)).aestronglyMeasurable.congr
          (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (sq_nonneg _))) ?_
      filter_upwards with x
      have hden_pos : 0 < Metric.boundaryDist Ω x + ((k : ℝ) + 1)⁻¹ :=
        add_pos_of_nonneg_of_pos (Metric.boundaryDist_nonneg Ω x) hk_pos
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_eq_mul_inv, mul_comm,
        Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le)
        (inv_anti₀ hk_pos (by linarith [Metric.boundaryDist_nonneg Ω x])) 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_uk (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hreg_bd k)
  have hint_flim : IntegrableOn f_lim Ω volume := by
    refine ⟨hf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_flim, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq (ENNReal.toReal_ofReal hRHS_nn)

/-- **Boundary-distance `L²` Hardy inequality on `W^{1,2}_0(Ω)`**: on every bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), letting `Omega : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ.isOpen⟩`,
there exists `C_H > 0` such that every `u ∈ TauCeti.w1p0Submodule volume Omega 2` satisfies
`IntegrableOn (fun x ↦ (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2) Ω volume` and
`∫ x in Ω, (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2 ≤`
`C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2`. -/
theorem IsC2Domain.exists_boundary_hardy_w1p0 {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    let Omega : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ.isOpen⟩
    ∃ C_H > 0, ∀ u ∈ TauCeti.w1p0Submodule volume Omega 2,
      IntegrableOn (fun x ↦ (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2) Ω volume ∧
      ∫ x in Ω, (TauCeti.W1p.value u x / Metric.boundaryDist Ω x) ^ 2 ≤
        C_H * ∫ x in Ω, ‖TauCeti.W1p.gradient u x‖ ^ 2 :=
  exists_boundary_hardy_w1p0_of_opens hΩ rfl

/-- **Failure of the Hardy inequality without zero boundary trace**: on every bounded `C²` domain
`Ω ⊆ ℝ^N` (`1 ≤ N`), the constant function `1` fails `1 / δ_Ω ∈ L²(Ω)`. -/
theorem IsC2Domain.not_integrableOn_inv_boundaryDist_sq {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ¬ IntegrableOn (fun x ↦ ((1 : ℝ) / Metric.boundaryDist Ω x) ^ 2) Ω volume := by
  intro hint
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨x₀, hx₀⟩ := hΩ.frontier_nonempty
  obtain ⟨c, -⟩ := exists_c2AlphaChart hΩ.isC2AlphaDomain_zero hx₀
  obtain ⟨c_J, hc_J_pos, hc_J_bd⟩ := exists_chart_det_lower_bound c
  let R : ℝ := c.ρ / (2 * (N : ℝ))
  have hR_pos : 0 < R := div_pos c.hρ (by positivity)
  let Q : Set (EuclideanSpace ℝ (Fin N)) := coordBoxHardy hN R R
  have hQ_ball : Q ⊆ Metric.ball 0 c.ρ := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hcoord : ∀ j : Fin N, |y j| ≤ R := fun j ↦ by
      by_cases hj : j = ⟨0, hN⟩
      · subst hj; exact (abs_lt.mpr ⟨by linarith [hy.1.1], hy.1.2⟩).le
      · exact (abs_lt.mpr (hy.2 j hj)).le
    have hsum_eq : y = ∑ j : Fin N, y j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    calc ‖y‖ = ‖∑ j : Fin N, y j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hsum_eq]
      _ ≤ ∑ j : Fin N, ‖y j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin N, R := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
          exact hcoord j
      _ = (N : ℝ) * R := by simp
      _ = c.ρ / 2 := by dsimp only [R]; field_simp [hN_pos.ne']
      _ < c.ρ := half_lt_self c.hρ
  have hQ_ball2 : Q ⊆ Metric.ball 0 (2 * c.ρ) :=
    hQ_ball.trans (Metric.ball_subset_ball (by linarith [c.hρ]))
  have hΨQ_sub : c.Ψ '' Q ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact (c.mem_Ω_iff_pos (hQ_ball2 hy)).mpr hy.1.1
  have hint_Q_im : IntegrableOn (fun x ↦ ((1 : ℝ) / Metric.boundaryDist Ω x) ^ 2)
      (c.Ψ '' Q) volume := hint.mono_set hΨQ_sub
  have hint_Q_jac := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_coordBoxHardy hN R R)
    (fun y hy ↦ ((c.hΨ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
      (hQ_ball2 hy))).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (c.hRight.injOn.mono hQ_ball2)
    (fun x ↦ ((1 : ℝ) / Metric.boundaryDist Ω x) ^ 2)).mp hint_Q_im
  have hint_y0 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ (y ⟨0, hN⟩) ^ (-2 : ℝ))
      Q volume := by
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin N) ↦ (y ⟨0, hN⟩) ^ (-2 : ℝ))
        (volume.restrict Q) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).measurable.pow_const
        (-2)).aestronglyMeasurable
    refine (hint_Q_jac.const_mul (c.M ^ 2 / c_J)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem (measurableSet_coordBoxHardy hN R R)] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1.1.le _)]
    let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    let y' : EuclideanSpace ℝ (Fin N) := y - (y ⟨0, hN⟩) • e₀
    have hy'_norm : ‖y'‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hj : j = ⟨0, hN⟩
      · subst hj
        have hy'0 : y' ⟨0, hN⟩ = 0 := by simp [y', e₀]
        rw [hy'0, Real.norm_eq_abs, sq_abs]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sq_nonneg]
      · simp [y', e₀, hj]
    have hy'_ball2 : y' ∈ Metric.ball 0 (2 * c.ρ) := by
      have hQ2 := hQ_ball2 hy
      rw [Metric.mem_ball, dist_zero_right] at hQ2 ⊢
      exact hy'_norm.trans_lt hQ2
    have hy'0 : y' ⟨0, hN⟩ = 0 := by simp [y', e₀]
    have hΨy'_notΩ : c.Ψ y' ∉ Ω := by
      rw [c.mem_Ω_iff_pos hy'_ball2, hy'0]
      exact lt_irrefl 0
    have hd_pos : 0 < Metric.boundaryDist Ω (c.Ψ y) :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen hΩ.compl_nonempty (hΨQ_sub ⟨y, hy, rfl⟩)
    have hd_le : Metric.boundaryDist Ω (c.Ψ y) ≤ c.M * y ⟨0, hN⟩ := by
      have hlip := c.hΨ_lip.dist_le_mul y (hQ_ball2 hy) y' hy'_ball2
      rw [Real.coe_toNNReal c.M (by linarith [c.hM])] at hlip
      have hdist_yy' : dist y y' = y ⟨0, hN⟩ := by
        rw [dist_eq_norm, show y - y' = (y ⟨0, hN⟩) • e₀ by simp [y'],
          norm_smul, Real.norm_of_nonneg hy.1.1.le, PiLp.norm_single, norm_one, mul_one]
      calc Metric.boundaryDist Ω (c.Ψ y)
          ≤ dist (c.Ψ y) (c.Ψ y') := Metric.boundaryDist_le_dist_of_notMem hΨy'_notΩ
        _ ≤ c.M * dist y y' := hlip
        _ = c.M * y ⟨0, hN⟩ := by rw [hdist_yy']
    have hdet_ge : c_J ≤ |(fderiv ℝ c.Ψ y).det| :=
      hc_J_bd y (Metric.ball_subset_closedBall (hQ_ball hy))
    have hpow_eq : (y ⟨0, hN⟩) ^ (-2 : ℝ) = ((1 : ℝ) / y ⟨0, hN⟩) ^ 2 := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hy.1.1.le]
      norm_num
    rw [hpow_eq]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have hsq_le :
        ((1 : ℝ) / (c.M * y ⟨0, hN⟩)) ^ 2 ≤ ((1 : ℝ) / Metric.boundaryDist Ω (c.Ψ y)) ^ 2 := by
      rw [div_pow, div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hd_pos)
        (sq_le_sq' (by linarith) hd_le)
    have hM_pos : 0 < c.M := by linarith [c.hM]
    calc ((1 : ℝ) / y ⟨0, hN⟩) ^ 2
        = (c.M ^ 2 / c_J) * (c_J * ((1 : ℝ) / (c.M * y ⟨0, hN⟩)) ^ 2) := by
          field_simp [hc_J_pos.ne', hM_pos.ne', hy.1.1.ne']
      _ ≤ (c.M ^ 2 / c_J) *
            (|(fderiv ℝ c.Ψ y).det| * ((1 : ℝ) / Metric.boundaryDist Ω (c.Ψ y)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdet_ge hsq_le (sq_nonneg _) (abs_nonneg _))
            (by positivity)
  let e_split : (Fin N → ℝ) ≃ ℝ × ({j : Fin N // j ≠ ⟨0, hN⟩} → ℝ) :=
    Equiv.piSplitAt ⟨0, hN⟩ (fun _ : Fin N ↦ ℝ)
  have hmp_all : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) ↦ e_split (WithLp.ofLp y))
      volume (volume.prod volume) :=
    (TauCeti.measurePreserving_piSplitAt (fun _ : Fin N ↦ volume) ⟨0, hN⟩).comp
      (PiLp.volume_preserving_ofLp (Fin N))
  let B_rest : Set ({j : Fin N // j ≠ ⟨0, hN⟩} → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-R) R
  have hB_rest_meas : MeasurableSet B_rest :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_rest_vol : volume B_rest = ENNReal.ofReal ((2 * R) ^ (N - 1)) := by
    have hcard : Fintype.card {j : Fin N // j ≠ ⟨0, hN⟩} = N - 1 := by
      simp [Fintype.card_subtype_compl]
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, hcard,
      Real.volume_Ioo, ← ENNReal.ofReal_pow (by linarith [hR_pos])]
    congr 2; ring
  have hpre_Q : (fun y : EuclideanSpace ℝ (Fin N) ↦ e_split (WithLp.ofLp y)) ⁻¹'
      (Set.Ioo 0 R ×ˢ B_rest) = Q := by
    ext y
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Q, coordBoxHardy, Set.mem_ofPred_eq, B_rest, e_split, Equiv.piSplitAt_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩⟩
  have hlint_Q_lt : (∫⁻ y in Q, ENNReal.ofReal ((y ⟨0, hN⟩) ^ (-2 : ℝ)) ∂volume) < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal
      (ae_restrict_mem (measurableSet_coordBoxHardy hN R R) |>.mono fun y hy ↦
        Real.rpow_nonneg hy.1.1.le _)]
    exact hint_y0.2
  have hlint_prod :
      (∫⁻ p in Set.Ioo 0 R ×ˢ B_rest, ENNReal.ofReal (p.1 ^ (-2 : ℝ)) ∂volume.prod volume) =
      (∫⁻ y in Q, ENNReal.ofReal ((y ⟨0, hN⟩) ^ (-2 : ℝ)) ∂volume) := by
    rw [← hpre_Q, ← hmp_all.setLIntegral_comp_preimage (measurableSet_Ioo.prod hB_rest_meas)
      ((measurable_fst.pow_const (-2)).ennreal_ofReal)]
    rfl
  rw [MeasureTheory.setLIntegral_prod
    (fun p : ℝ × ({j : Fin N // j ≠ ⟨0, hN⟩} → ℝ) ↦ ENNReal.ofReal (p.1 ^ (-2 : ℝ)))
    ((measurable_fst.pow_const (-2)).ennreal_ofReal.aemeasurable)] at hlint_prod
  simp only [lintegral_const, Measure.restrict_apply_univ, hB_rest_vol] at hlint_prod
  have hmeas_1d : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ (-2 : ℝ))) :=
    (measurable_id.pow_const (-2)).ennreal_ofReal
  rw [lintegral_mul_const _ hmeas_1d] at hlint_prod
  have hvol_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 * R) ^ (N - 1)) :=
    ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _)
  have h1d_lt : (∫⁻ t in Set.Ioo 0 R, ENNReal.ofReal (t ^ (-2 : ℝ)) ∂volume) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hvol_pos.ne'] at hlint_prod
    exact hlint_Q_lt.ne hlint_prod.symm
  have hint_1d : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioo 0 R) volume := by
    refine ⟨(measurable_id.pow_const (-2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦
      Real.rpow_nonneg ht.1.le _)]
    exact h1d_lt
  have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff hR_pos).mp hint_1d
  norm_num at hiff

end BoundaryHardy

end TauCeti.PDE
