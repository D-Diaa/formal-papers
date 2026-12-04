module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Sobolev
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Scale-Invariant Gauged Harnack Inequality and Volume-Packing Ball Chains

This module establishes a quantitative interior ball Harnack inequality with dimension-only constant
`C_H(d) > 1` for nonnegative `C²` solutions of `|Δ w| ≤ L_f w` on balls satisfying the scale
condition `L_f * (16 √d r)² ≤ d`, together with a loop-pruned volume-packing Harnack chain estimate
across arbitrary bounded preconnected open sets `W ⊆ ℝᵈ`.

## Main declarations

* `TauCeti.PDE.exists_ball_harnack_of_abs_laplacian_le`: Wronskian-gauged ball Harnack inequality
  with a scale-invariant constant depending only on the dimension `d`.
* `TauCeti.PDE.exists_short_ball_chain`: loop-pruned volume-packed ball chain across any bounded
  preconnected open set `W ⊆ ℝᵈ`.
* `TauCeti.PDE.exists_volume_packing_harnack_chain`: Harnack chain estimate across any preconnected
  bounded open set `W` of diameter at most `D_diam` via pairwise disjoint half-radius ball packing.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti.PDE

section GaugedEnergyIdentity

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤
      Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right h1 hpos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

private lemma dotProduct_ofLp_eq_inner {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪v, u⟫_ℝ := by
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

private lemma laplacian_eq_sum_one_fderiv_fderiv {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = Δ v x := by
  have h1 : ∀ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun i ↦ by
    simp [Matrix.one_apply]
  simp_rw [h1]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma laplacian_exp_mul_norm_sub_sq {d : ℕ} (σ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z ↦ Real.exp (σ * ‖z - x₀‖ ^ 2)) x =
      (4 * σ ^ 2 * ‖x - x₀‖ ^ 2 + 2 * σ * (d : ℝ)) * Real.exp (σ * ‖x - x₀‖ ^ 2) := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (σ * ‖z - x₀‖ ^ 2)) =
      fun z ↦ Real.exp (-(-σ) * ‖z - x₀‖ ^ 2) := by
    ext z
    ring_nf
  rw [← laplacian_eq_sum_one_fderiv_fderiv, hfn]
  have h := TauCeti.PDE.sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq
    (1 : Matrix (Fin d) (Fin d) ℝ) (-σ) x₀ x 0
  simp only [map_zero, add_zero, inner_zero_right, mul_zero, sub_zero,
    Matrix.trace_one, Fintype.card_fin] at h
  have hquad :
      (1 : Matrix (Fin d) (Fin d) ℝ).toQuadraticForm' (x.ofLp - x₀.ofLp) = ‖x - x₀‖ ^ 2 := by
    rw [← WithLp.ofLp_sub, Matrix.toQuadraticForm'_apply, Matrix.one_mulVec,
      dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
  rw [h, hquad]
  ring_nf

private lemma laplacian_one_sub_mul_norm_sub_sq {d : ℕ} (σ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - σ * ‖z - x₀‖ ^ 2) x =
      -(2 * σ * (d : ℝ)) := by
  have hshift : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (y + (-x₀)) := by
    ext y
    simp [sub_eq_add_neg]
  have hlap_sq : Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2) x = 2 * (d : ℝ) := by
    have htr := congrFun (TauCeti.laplacian_comp_add_right
      (f := fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (-x₀)) x
    rw [hshift, htr]
    simp [TauCeti.laplacian_norm_sq]
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ (1 : ℝ)
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y - x₀‖ ^ 2
  have hcd_const : ContDiffAt ℝ 2 f₀ x := contDiffAt_const
  have hcd_base : ContDiffAt ℝ 2 f₁ x :=
    ((contDiff_norm_sq ℝ : ContDiff ℝ (⊤ : ℕ∞) _).comp
      (contDiff_id.sub contDiff_const)).contDiffAt.of_le (by simp)
  have hcd_smul : ContDiffAt ℝ 2 ((-σ) • f₁) x := hcd_base.const_smul (-σ)
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - σ * ‖z - x₀‖ ^ 2) =
      f₀ + (-σ) • f₁ := by
    ext z
    simp [f₀, f₁, sub_eq_add_neg]
  rw [hfn, hcd_const.laplacian_add hcd_smul, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add, InnerProductSpace.laplacian_smul (-σ) hcd_base, hlap_sq, smul_eq_mul]
  ring

private lemma gradient_mul_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun z ↦ f z * g z) x = f x • ∇ g x + g x • ∇ f x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left]
  change (fderiv ℝ (f * g) x) v = ⟪f x • ∇ g x + g x • ∇ f x, v⟫_ℝ
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]

private lemma wronskian_gradient_eq {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {w φ : EuclideanSpace ℝ (Fin d) → ℝ} (hw : DifferentiableOn ℝ w U) (hφ : Differentiable ℝ φ)
    (hφ_pos : ∀ x ∈ U, 0 < φ x) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    (φ x ^ 2) • ∇ (fun z ↦ (φ z)⁻¹ * w z) x = φ x • ∇ w x - w x • ∇ φ x := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (φ z)⁻¹ * w z
  have hφx_ne : φ x ≠ 0 := (hφ_pos x hx).ne'
  have hdw : DifferentiableAt ℝ w x := (hw x hx).differentiableAt (hU.mem_nhds hx)
  have hdinv : DifferentiableAt ℝ (fun z ↦ (φ z)⁻¹) x := (hφ x).inv hφx_ne
  have hdg : DifferentiableAt ℝ g x := hdinv.mul hdw
  have hmul_nhds : (fun z ↦ φ z * g z) =ᶠ[𝓝 x] w := by
    filter_upwards [hU.mem_nhds hx] with z hz
    dsimp only [g]
    rw [← mul_assoc, mul_inv_cancel₀ (hφ_pos z hz).ne', one_mul]
  have hgrad_w : ∇ w x = φ x • ∇ g x + g x • ∇ φ x := by
    have heq : ∇ (fun z ↦ φ z * g z) x = ∇ w x := by
      simp only [gradient, hmul_nhds.fderiv_eq]
    rw [← heq, gradient_mul_eq (hφ x) hdg]
  have hsmul : φ x • ∇ w x = (φ x ^ 2) • ∇ g x + w x • ∇ φ x := by
    have hφg : φ x * g x = w x := by
      dsimp only [g]
      rw [← mul_assoc, mul_inv_cancel₀ hφx_ne, one_mul]
    rw [hgrad_w, smul_add, smul_smul, ← sq, smul_smul, hφg]
  exact eq_sub_of_add_eq hsmul.symm

private lemma uniformlyEllipticOn_scalar_one {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hlo : ∀ x ∈ s, lam ≤ φ x ^ 2) (hhi : ∀ x ∈ s, φ x ^ 2 ≤ Lam) :
    UniformlyEllipticOn s (fun x ↦ (φ x ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) lam Lam := by
  refine uniformlyEllipticOn_iff.mpr ⟨hlam, hle, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_ofLp_eq_inner, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hlo x hx) (sq_nonneg _)
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_ofLp_eq_inner, abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
    calc φ x ^ 2 * |⟪ξ, η⟫_ℝ| ≤ Lam * (‖ξ‖ * ‖η‖) :=
          mul_le_mul (hhi x hx) (abs_real_inner_le_norm ξ η) (abs_nonneg _) (hlam.le.trans hle)
      _ = Lam * ‖η‖ * ‖ξ‖ := by ring

/-- Wronskian Green identity on a ball `B = ball x₀ R` compactly contained in `U`: for `g = φ⁻¹ w`
with `φ > 0` smooth on `U` and `w ∈ C²(U)`, pairing `g` in `energyFormH1 (φ² • 1) 0 0` against any
`v ∈ H¹₀(B)` equals `∫_B (-φ Δw + w Δφ) v`. -/
private lemma energyFormH1_gauged_eq_setIntegral {d : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hcb : closedBall x₀ R ⊆ U)
    {w φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hφ : ContDiff ℝ 2 φ)
    {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hφ_pos : ∀ x ∈ U, 0 < φ x)
    (hlo : ∀ x ∈ ball x₀ R, lam ≤ φ x ^ 2)
    (hhi : ∀ x ∈ ball x₀ R, φ x ^ 2 ≤ Lam) :
    let Omega : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ R, isOpen_ball⟩
    ∃ U_g : W1p mu Omega 2,
      W1p.value U_g =ᵐ[mu.restrict Omega] (fun x ↦ (φ x)⁻¹ * w x) ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 (fun x ↦ (φ x ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          U_g (v : W1p mu Omega 2) =
          ∫ x in Omega, (-φ x * Δ w x + w x * Δ φ x) *
            W1p.value (v : W1p mu Omega 2) x ∂mu := by
  intro Omega
  have hO_meas : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin d))) := isOpen_ball.measurableSet
  have hB_sub_cb : (Omega : Set (EuclideanSpace ℝ (Fin d))) ⊆ closedBall x₀ R :=
    ball_subset_closedBall
  have hB_sub_U : (Omega : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := hB_sub_cb.trans hcb
  have hK : IsCompact (closedBall x₀ R) := isCompact_closedBall x₀ R
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (φ x)⁻¹ * w x
  have hg_cd : ContDiffOn ℝ 2 g U :=
    ((hφ.contDiffOn.inv fun x hx ↦ (hφ_pos x hx).ne').mul hw)
  obtain ⟨U_g, hUg_v, hUg_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (p := 2) hU (hg_cd.of_le one_le_two) hK hB_sub_cb hcb
  obtain ⟨U_w, hUw_v, hUw_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (p := 2) hU (hw.of_le one_le_two) hK hB_sub_cb hcb
  obtain ⟨U_φ, hUφ_v, hUφ_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := mu) (p := 2) hU ((hφ.of_le one_le_two).contDiffOn) hK hB_sub_cb hcb
  let a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x ↦ (φ x ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hEll : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d))) a lam Lam :=
    uniformlyEllipticOn_scalar_one hlam hle hlo hhi
  have ha_meas : AEStronglyMeasurable a (mu.restrict Omega) :=
    ((hφ.continuous.pow 2).aestronglyMeasurable).smul aestronglyMeasurable_const
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ))
      ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_bounds (mu := mu) (b := 0) (c := 0) (beta := 0) (gamma := 0)
      hEll.upper_nonneg ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _x hx eta xi ↦ hEll.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -φ x * Δ w x + w x * Δ φ x
  have hF_cont : ContinuousOn F U :=
    ((hφ.continuous.neg.continuousOn).mul (hw.continuousOn_laplacian hU)).add
      (hw.continuousOn.mul (hφ.continuous_laplacian.continuousOn))
  have hF_lp : MemLp F 2 (mu.restrict Omega) :=
    (hF_cont.mono hcb).memLp_restrict_of_subset_isCompact hK hO_meas hB_sub_cb 2
  have hΔw_lp : MemLp (Δ w) 2 (mu.restrict Omega) :=
    ((hw.continuousOn_laplacian hU).mono hcb).memLp_restrict_of_subset_isCompact
      hK hO_meas hB_sub_cb 2
  have hΔφ_lp : MemLp (Δ φ) 2 (mu.restrict Omega) :=
    (hφ.continuous_laplacian.continuousOn.mono hcb).memLp_restrict_of_subset_isCompact
      hK hO_meas hB_sub_cb 2
  refine ⟨U_g, hUg_v, fun v ↦ ?_⟩
  have hmain := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
    (hF_lp.toLp F) U_g).2 (fun ψ ↦ ?_) v
  · refine hmain.trans (integral_congr_ae ?_)
    filter_upwards [hF_lp.coeFn_toLp] with x hx
    rw [hx]
  · let Kψ : Set (EuclideanSpace ℝ (Fin d)) := tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    have hKψ : IsCompact Kψ := ψ.hasCompactSupport
    have hKψ_O : Kψ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) := ψ.tsupport_subset
    let φψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x * ψ x
    let wψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ w x * ψ x
    have hφψ_cd : ContDiffOn ℝ 1 φψ U :=
      (hφ.of_le one_le_two).contDiffOn.mul ((ψ.contDiff.of_le (by simp)).contDiffOn)
    have hwψ_cd : ContDiffOn ℝ 1 wψ U :=
      (hw.of_le one_le_two).mul ((ψ.contDiff.of_le (by simp)).contDiffOn)
    obtain ⟨V_φψ, hVφψ_v, hVφψ_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := mu) (p := 2) hU hφψ_cd hK hB_sub_cb hcb
    obtain ⟨V_wψ, hVwψ_v, hVwψ_g⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := mu) (p := 2) hU hwψ_cd hK hB_sub_cb hcb
    have hVφψ_0 : V_φψ ∈ w1p0Submodule mu Omega 2 := by
      refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hKψ hKψ_O ?_
      filter_upwards [hVφψ_v] with x hx hxK
      rw [hx]
      dsimp only [φψ]
      rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]
    have hVwψ_0 : V_wψ ∈ w1p0Submodule mu Omega 2 := by
      refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hKψ hKψ_O ?_
      filter_upwards [hVwψ_v] with x hx hxK
      rw [hx]
      dsimp only [wψ]
      rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]
    have hgreen_w := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (hw.mono hB_sub_U) hUw_v hΔw_lp ⟨V_φψ, hVφψ_0⟩
    have hgreen_φ := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
      (hφ.contDiffOn) hUφ_v hΔφ_lp ⟨V_wψ, hVwψ_0⟩
    change energyFormH1 a 0 0 U_g (W1p.ofTestFunctionₗ mu Omega 2 ψ) = _
    rw [energyFormH1_zero_zero_eq_setIntegral] at hgreen_w hgreen_φ ⊢
    have hlhs : ∫ x in Omega,
        matrixBilinearForm (a x) (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 ψ) x)
          (W1p.gradient U_g x) ∂mu =
        ∫ x in Omega,
          (matrixBilinearForm 1 (W1p.gradient V_φψ x) (W1p.gradient U_w x) -
            matrixBilinearForm 1 (W1p.gradient V_wψ x) (W1p.gradient U_φ x)) ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 ψ, hUg_g, hUw_g,
        hUφ_g, hVφψ_g, hVwψ_g, ae_restrict_mem hO_meas]
        with x hψg hgg hwg hφg hvφg hvwg hxO
      have hxU : x ∈ U := hB_sub_U hxO
      have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable two_ne_zero) x
      have hdw : DifferentiableAt ℝ w x :=
        ((hw.contDiffAt (hU.mem_nhds hxU)).differentiableAt two_ne_zero)
      have hdψ : DifferentiableAt ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
        (ψ.contDiff.differentiable (by simp)) x
      have hwron := wronskian_gradient_eq hU (hw.differentiableOn two_ne_zero)
        (hφ.differentiable two_ne_zero) hφ_pos hxU
      have hg_φψ : ∇ φψ x = φ x • ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x +
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • ∇ φ x := gradient_mul_eq hdφ hdψ
      have hg_wψ : ∇ wψ x = w x • ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x +
          (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x • ∇ w x := gradient_mul_eq hdw hdψ
      rw [W1p.gradient_ofTestFunctionₗ, hψg, hgg, hwg, hφg, hvφg, hvwg]
      have hbil_a : matrixBilinearForm (a x) (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (∇ g x) =
          ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (φ x ^ 2) • ∇ g x⟫_ℝ := by
        dsimp only [a]
        rw [matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, dotProduct_ofLp_eq_inner,
          real_inner_comm (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) (∇ g x),
          ← real_inner_smul_right]
      dsimp only [g] at hbil_a ⊢
      rw [hbil_a, hwron, matrixBilinearForm_one_apply, matrixBilinearForm_one_apply,
        dotProduct_ofLp_eq_inner, dotProduct_ofLp_eq_inner,
        hg_φψ, hg_wψ, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (∇ w x) (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x),
        real_inner_comm (∇ φ x) (∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x),
        real_inner_comm (∇ w x) (∇ φ x)]
      ring
    have h1 := uniformlyEllipticOn_const_one_one (n := Fin d)
      (Omega : Set (EuclideanSpace ℝ (Fin d)))
    have hint1 : Integrable (fun x ↦
        matrixBilinearForm (1 : Matrix (Fin d) (Fin d) ℝ)
          (W1p.gradient V_φψ x) (W1p.gradient U_w x)) (mu.restrict Omega) := by
      simpa [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply] using
        h1.integrable_energyIntegrand_jetField (mu := mu) (b := 0) (c := 0) (beta := 0)
          (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
          aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) U_w V_φψ
    have hint2 : Integrable (fun x ↦
        matrixBilinearForm (1 : Matrix (Fin d) (Fin d) ℝ)
          (W1p.gradient V_wψ x) (W1p.gradient U_φ x)) (mu.restrict Omega) := by
      simpa [energyIntegrand_apply, driftForm_apply, massForm_apply, jetField_apply] using
        h1.integrable_energyIntegrand_jetField (mu := mu) (b := 0) (c := 0) (beta := 0)
          (gamma := 0) aestronglyMeasurable_const aestronglyMeasurable_const
          aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) U_φ V_wψ
    have hint_rhs1 : Integrable (fun x ↦ -Δ w x * W1p.value V_φψ x)
        (mu.restrict Omega) := hΔw_lp.neg.integrable_mul (Lp.memLp (W1p.value V_φψ))
    have hint_rhs2 : Integrable (fun x ↦ -Δ φ x * W1p.value V_wψ x)
        (mu.restrict Omega) := hΔφ_lp.neg.integrable_mul (Lp.memLp (W1p.value V_wψ))
    rw [hlhs, integral_sub hint1 hint2, hgreen_w, hgreen_φ, ← integral_sub hint_rhs1 hint_rhs2]
    refine integral_congr_ae ?_
    filter_upwards [hVφψ_v, hVwψ_v, hF_lp.coeFn_toLp] with x hv1 hv2 hFx
    rw [hv1, hv2, hFx]
    dsimp only [φψ, wψ, F]
    ring

end GaugedEnergyIdentity

section BallHarnackAndChain

private lemma exists_ball_harnack_haar (d : ℕ) [NeZero d]
    (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure] :
    ∃ C_H : ℝ, 1 < C_H ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin d))} {L_f : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
        {w : EuclideanSpace ℝ (Fin d) → ℝ},
        IsOpen U → 0 ≤ L_f → 0 < r →
        L_f * (16 * √(d : ℝ) * r) ^ 2 ≤ (d : ℝ) →
        ball x₀ (17 * √(d : ℝ) * r) ⊆ U →
        ContDiffOn ℝ 2 w U →
        (∀ x ∈ U, 0 ≤ w x) →
        (∀ x ∈ U, |Δ w x| ≤ L_f * w x) →
        ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, w y ≤ C_H * w x := by
  have hd_pos : 0 < d := NeZero.pos d
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  obtain ⟨C₁, hC₁, hweak⟩ := exists_ae_setAverage_rpow_rpow_inv_le_mul_value
    (ι := Fin d) (mu := mu) (lam := 1) (Lam := 4) one_pos (by linarith)
  obtain ⟨D, hD, hbdd⟩ := exists_ae_value_le_add_mul_rpow_mul_setIntegral_rpow
    (ι := Fin d) (mu := mu) (lam := 1 / 4) (Lam := 1) one_pos one_le_two
  set V_d : ℝ := mu.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hVd : 0 < V_d := measureReal_ball_pos mu 0 one_pos
  set C_H : ℝ := max 2 (4 * D * V_d * C₁)
  have hCH_gt1 : 1 < C_H := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hCH_ge : 4 * D * V_d * C₁ ≤ C_H := le_max_right _ _
  refine ⟨C_H, hCH_gt1, ?_⟩
  intro U L_f x₀ r w hU hLf hr hscale hball17 hw hw_nn hw_pde
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hsqrt : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hd_pos)
  set R : ℝ := 16 * √(d : ℝ) * r
  have hR_pos : 0 < R := by positivity
  have hR_lt17 : R < 17 * √(d : ℝ) * r := by
    dsimp only [R]
    nlinarith
  have hcb_U : closedBall x₀ R ⊆ U :=
    (closedBall_subset_ball hR_lt17).trans hball17
  let Omega : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball x₀ R, isOpen_ball⟩
  have hO_meas : MeasurableSet (Omega : Set (EuclideanSpace ℝ (Fin d))) := isOpen_ball.measurableSet
  set σ : ℝ := L_f / (2 * (d : ℝ))
  have hσ_nn : 0 ≤ σ := by positivity
  have hσR_le : σ * R ^ 2 ≤ 1 / 2 := by
    dsimp only [σ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  let φ_p : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.exp (σ * ‖z - x₀‖ ^ 2)
  have hφp_cd : ContDiff ℝ 2 φ_p :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul ((contDiff_norm_sq ℝ : ContDiff ℝ (⊤ : ℕ∞) _).comp
        (contDiff_id.sub contDiff_const)))).of_le (by simp)
  have hφp_pos : ∀ z ∈ U, 0 < φ_p z := fun z _ ↦ Real.exp_pos _
  have hφp_lo : ∀ z ∈ ball x₀ R, (1 : ℝ) ≤ φ_p z := fun z _ ↦
    Real.one_le_exp (mul_nonneg hσ_nn (sq_nonneg _))
  have hφp_hi : ∀ z ∈ ball x₀ R, φ_p z ≤ 2 := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have hsq : ‖z - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    have hexp : Real.exp (σ * ‖z - x₀‖ ^ 2) ≤ Real.exp (1 / 2 : ℝ) :=
      Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsq hσ_nn).trans hσR_le)
    exact hexp.trans exp_half_le_two
  have hφp_sq_lo : ∀ z ∈ ball x₀ R, (1 : ℝ) ≤ φ_p z ^ 2 := fun z hz ↦ by
    nlinarith [hφp_lo z hz]
  have hφp_sq_hi : ∀ z ∈ ball x₀ R, φ_p z ^ 2 ≤ 4 := fun z hz ↦ by
    nlinarith [hφp_lo z hz, hφp_hi z hz]
  obtain ⟨U_gp, hUgp_v, hUgp_eq⟩ :=
    energyFormH1_gauged_eq_setIntegral (mu := mu) hU hcb_U hw hφp_cd
      one_pos (by norm_num) hφp_pos hφp_sq_lo hφp_sq_hi
  have hEll_p : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ_p z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1 4 :=
    uniformlyEllipticOn_scalar_one one_pos (by norm_num) hφp_sq_lo hφp_sq_hi
  have ha_p : AEStronglyMeasurable
      (fun z ↦ (φ_p z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (mu.restrict Omega) :=
    ((hφp_cd.continuous.pow 2).aestronglyMeasurable).smul aestronglyMeasurable_const
  have hUgp_nn : ∀ᵐ z ∂mu.restrict Omega, 0 ≤ W1p.value U_gp z := by
    filter_upwards [hUgp_v, ae_restrict_mem hO_meas] with z hz hzO
    rw [hz]
    exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
      (hw_nn z (hcb_U (ball_subset_closedBall hzO)))
  have hUgp_super : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ z ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) z) →
        0 ≤ energyFormH1 (fun z ↦ (φ_p z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          U_gp (v : W1p mu Omega 2) := fun v hv ↦ by
    rw [hUgp_eq v]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hv, ae_restrict_mem hO_meas] with z hvz hzO
    rw [Pi.zero_apply]
    have hzU : z ∈ U := hcb_U (ball_subset_closedBall hzO)
    have hΔφp : L_f * φ_p z ≤ Δ φ_p z := by
      dsimp only [φ_p]
      rw [laplacian_exp_mul_norm_sub_sq]
      have h2σd : 2 * σ * (d : ℝ) = L_f := by
        dsimp only [σ]
        field_simp [hd_real.ne']
      rw [h2σd]
      have hnn : 0 ≤ 4 * σ ^ 2 * ‖z - x₀‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hΔw_le : Δ w z ≤ L_f * w z := (abs_le.mp (hw_pde z hzU)).2
    have hF_nn : 0 ≤ -φ_p z * Δ w z + w z * Δ φ_p z := by
      have h1 : φ_p z * Δ w z ≤ φ_p z * (L_f * w z) :=
        mul_le_mul_of_nonneg_left hΔw_le (Real.exp_pos _).le
      have h2 : w z * (L_f * φ_p z) ≤ w z * Δ φ_p z :=
        mul_le_mul_of_nonneg_left hΔφp (hw_nn z hzU)
      linarith
    exact mul_nonneg hF_nn hvz
  let U_m : Set (EuclideanSpace ℝ (Fin d)) :=
    U ∩ {z | σ * ‖z - x₀‖ ^ 2 < 3 / 4}
  have hUm_open : IsOpen U_m :=
    hU.inter (isOpen_lt (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
      continuous_const)
  have hcb_Um : closedBall x₀ R ⊆ U_m := fun z hz ↦ by
    refine ⟨hcb_U hz, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsq : ‖z - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    exact (mul_le_mul_of_nonneg_left hsq hσ_nn).trans_lt (hσR_le.trans_lt (by norm_num))
  let φ_m : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (1 : ℝ) - σ * ‖z - x₀‖ ^ 2
  have hφm_cd : ContDiff ℝ 2 φ_m :=
    (contDiff_const.sub (contDiff_const.mul
      ((contDiff_norm_sq ℝ : ContDiff ℝ (⊤ : ℕ∞) _).comp
        (contDiff_id.sub contDiff_const)))).of_le (by simp)
  have hφm_pos : ∀ z ∈ U_m, 0 < φ_m z := fun z hz ↦ by
    have hz2 : σ * ‖z - x₀‖ ^ 2 < 3 / 4 := hz.2
    dsimp only [φ_m]
    linarith
  have hφm_lo : ∀ z ∈ ball x₀ R, (1 / 2 : ℝ) ≤ φ_m z := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have hsq : ‖z - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
    dsimp only [φ_m]
    linarith [(mul_le_mul_of_nonneg_left hsq hσ_nn).trans hσR_le]
  have hφm_hi : ∀ z ∈ ball x₀ R, φ_m z ≤ 1 := fun z _ ↦ by
    dsimp only [φ_m]
    nlinarith [sq_nonneg ‖z - x₀‖]
  have hφm_sq_lo : ∀ z ∈ ball x₀ R, (1 / 4 : ℝ) ≤ φ_m z ^ 2 := fun z hz ↦ by
    nlinarith [hφm_lo z hz]
  have hφm_sq_hi : ∀ z ∈ ball x₀ R, φ_m z ^ 2 ≤ 1 := fun z hz ↦ by
    nlinarith [hφm_lo z hz, hφm_hi z hz]
  obtain ⟨U_gm, hUgm_v, hUgm_eq⟩ :=
    energyFormH1_gauged_eq_setIntegral (mu := mu) hUm_open hcb_Um
      (hw.mono inter_subset_left) hφm_cd (by norm_num) (by norm_num) hφm_pos hφm_sq_lo hφm_sq_hi
  have hEll_m : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (φ_m z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (1 / 4) 1 :=
    uniformlyEllipticOn_scalar_one (by norm_num) (by norm_num) hφm_sq_lo hφm_sq_hi
  have ha_m : AEStronglyMeasurable
      (fun z ↦ (φ_m z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) (mu.restrict Omega) :=
    ((hφm_cd.continuous.pow 2).aestronglyMeasurable).smul aestronglyMeasurable_const
  have hUgm_sub : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ z ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) z) →
        energyFormH1 (fun z ↦ (φ_m z ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
          U_gm (v : W1p mu Omega 2) ≤ 0 := fun v hv ↦ by
    rw [hUgm_eq v]
    have hneg : 0 ≤ ∫ z in Omega, -((-φ_m z * Δ w z + w z * Δ φ_m z) *
        W1p.value (v : W1p mu Omega 2) z) ∂mu := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hv, ae_restrict_mem hO_meas] with z hvz hzO
      rw [Pi.zero_apply]
      have hzU : z ∈ U := hcb_U (ball_subset_closedBall hzO)
      have hΔφm : Δ φ_m z ≤ -L_f * φ_m z := by
        dsimp only [φ_m]
        rw [laplacian_one_sub_mul_norm_sub_sq]
        have h2σd : 2 * σ * (d : ℝ) = L_f := by
          dsimp only [σ]
          field_simp [hd_real.ne']
        rw [h2σd]
        nlinarith [hφm_hi z hzO]
      have hΔw_ge : -L_f * w z ≤ Δ w z := by
        linarith [(abs_le.mp (hw_pde z hzU)).1]
      have hF_np : -φ_m z * Δ w z + w z * Δ φ_m z ≤ 0 := by
        have h1 : φ_m z * (-L_f * w z) ≤ φ_m z * Δ w z :=
          mul_le_mul_of_nonneg_left hΔw_ge (by linarith [hφm_lo z hzO])
        have h2 : w z * Δ φ_m z ≤ w z * (-L_f * φ_m z) :=
          mul_le_mul_of_nonneg_left hΔφm (hw_nn z hzU)
        linarith
      have hmul : 0 ≤ -((-φ_m z * Δ w z + w z * Δ φ_m z) *
          W1p.value (v : W1p mu Omega 2) z) := by
        nlinarith [hF_np, hvz]
      exact hmul
    rw [integral_neg] at hneg
    linarith
  have h2r_lt_R : 2 * r < R := by
    dsimp only [R]
    nlinarith
  have h2r_le_R : 2 * r ≤ R := h2r_lt_R.le
  have h2r_sub : ball x₀ (2 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
    ball_subset_ball h2r_le_R
  have h8_sub : ball x₀ (8 * √(Fintype.card (Fin d)) * (2 * r)) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Fintype.card_fin]
    have h8eq : 8 * √(d : ℝ) * (2 * r) ≤ R := by
      dsimp only [R]
      linarith
    exact ball_subset_ball h8eq
  obtain ⟨hint_gp, hw_ae⟩ := hweak hEll_p ha_p hUgp_super hUgp_nn h8_sub
  have hb_ae := hbdd (k := 0) hEll_m ha_m hUgm_sub h2r_sub
  rw [mul_div_cancel_left₀ r two_ne_zero] at hb_ae
  have hr_sub_2r : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hr_sub_O : ball x₀ r ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
    hr_sub_2r.trans h2r_sub
  have hvol : mu.real (ball x₀ (2 * r)) = (2 * r) ^ d * V_d := by
    rw [Measure.addHaar_real_ball_of_pos mu x₀ (by positivity), finrank_euclideanSpace,
      Fintype.card_fin]
  have hw_cont_2r : ContinuousOn w (ball x₀ (2 * r)) :=
    hw.continuousOn.mono (h2r_sub.trans (ball_subset_closedBall.trans hcb_U))
  have hint_w : IntegrableOn w (ball x₀ (2 * r)) mu := by
    have hcb2 : closedBall x₀ (2 * r) ⊆ U :=
      (closedBall_subset_ball h2r_lt_R).trans (ball_subset_closedBall.trans hcb_U)
    exact (hw.continuousOn.mono hcb2).integrableOn_compact (isCompact_closedBall x₀ (2 * r))
      |>.mono_set ball_subset_closedBall
  have hint_gp1 : IntegrableOn (fun z ↦ W1p.value U_gp z) (ball x₀ (2 * r)) mu := by
    simpa only [Real.rpow_one] using hint_gp
  have hint_gm : IntegrableOn (fun z ↦ max (W1p.value U_gm z - 0) 0)
      (ball x₀ (2 * r)) mu := by
    have hcb2 : closedBall x₀ (2 * r) ⊆ U_m :=
      (closedBall_subset_ball h2r_lt_R).trans (ball_subset_closedBall.trans hcb_Um)
    have hgm_cont : ContinuousOn (fun z ↦ (φ_m z)⁻¹ * w z) (closedBall x₀ (2 * r)) :=
      ((hφm_cd.continuous.continuousOn.inv₀ fun z hz ↦ (hφm_pos z (hcb2 hz)).ne').mul
        (hw.continuousOn.mono (hcb2.trans inter_subset_left)))
    have hgm_int : IntegrableOn (fun z ↦ (φ_m z)⁻¹ * w z) (ball x₀ (2 * r)) mu :=
      (hgm_cont.integrableOn_compact (isCompact_closedBall x₀ (2 * r))).mono_set
        ball_subset_closedBall
    refine hgm_int.congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h2r_sub hUgm_v,
      ae_restrict_mem measurableSet_ball] with z hz hz2
    have hnn : 0 ≤ (φ_m z)⁻¹ * w z :=
      mul_nonneg (inv_nonneg.mpr (by linarith [hφm_lo z (h2r_sub hz2)]))
        (hw_nn z (hcb_U (ball_subset_closedBall (h2r_sub hz2))))
    rw [hz, sub_zero, max_eq_left hnn]
  have hint_w_half : ∫ z in ball x₀ (2 * r), (1 / 2 : ℝ) * w z ∂mu ≤
      ∫ z in ball x₀ (2 * r), W1p.value U_gp z ∂mu := by
    refine setIntegral_mono_ae_restrict (hint_w.const_mul _) hint_gp1 ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h2r_sub hUgp_v,
      ae_restrict_mem measurableSet_ball] with z hz hz2
    rw [hz]
    have hhi : φ_p z ≤ 2 := hφp_hi z (h2r_sub hz2)
    have hlo_inv : (1 / 2 : ℝ) ≤ (φ_p z)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos _) hhi
    exact mul_le_mul_of_nonneg_right hlo_inv
      (hw_nn z (hcb_U (ball_subset_closedBall (h2r_sub hz2))))
  have hint_gm_le : ∫ z in ball x₀ (2 * r), max (W1p.value U_gm z - 0) 0 ∂mu ≤
      ∫ z in ball x₀ (2 * r), 2 * w z ∂mu := by
    refine setIntegral_mono_ae_restrict hint_gm (hint_w.const_mul 2) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h2r_sub hUgm_v,
      ae_restrict_mem measurableSet_ball] with z hz hz2
    have hlo : (1 / 2 : ℝ) ≤ φ_m z := hφm_lo z (h2r_sub hz2)
    have hhi_inv : (φ_m z)⁻¹ ≤ 2 := by
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo
      norm_num at h1
      exact h1
    have hwz : 0 ≤ w z := hw_nn z (hcb_U (ball_subset_closedBall (h2r_sub hz2)))
    have hnn : 0 ≤ (φ_m z)⁻¹ * w z := mul_nonneg (inv_nonneg.mpr (by linarith)) hwz
    rw [hz, sub_zero, max_eq_left hnn]
    exact mul_le_mul_of_nonneg_right hhi_inv hwz
  have hae_pair : ∀ᵐ x' ∂mu.restrict (ball x₀ r),
      ∀ᵐ y' ∂mu.restrict (ball x₀ r), w y' ≤ C_H * w x' := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hr_sub_2r hw_ae,
      ae_restrict_of_ae_restrict_of_subset hr_sub_O hUgp_v,
      ae_restrict_mem measurableSet_ball] with x' hx' hx'_val hx'_mem
    filter_upwards [hb_ae, ae_restrict_of_ae_restrict_of_subset hr_sub_O hUgm_v,
      ae_restrict_mem measurableSet_ball] with y' hy' hy'_val hy'_mem
    simp only [Real.rpow_one, inv_one] at hx' hy'
    rw [Fintype.card_fin, zero_add] at hy'
    rw [setAverage_eq, smul_eq_mul, hvol, inv_mul_le_iff₀ (by positivity)] at hx'
    have hx'_gp_le : W1p.value U_gp x' ≤ w x' := by
      rw [hx'_val]
      have hinv_le : (φ_p x')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hφp_lo x' (hr_sub_O hx'_mem))
      exact mul_le_of_le_one_left
        (hw_nn x' (hcb_U (ball_subset_closedBall (hr_sub_O hx'_mem)))) hinv_le
    have hy'_gm_ge : w y' ≤ W1p.value U_gm y' := by
      rw [hy'_val]
      have hone_le : 1 ≤ (φ_m y')⁻¹ :=
        one_le_inv₀ (by linarith [hφm_lo y' (hr_sub_O hy'_mem)]) |>.mpr
          (hφm_hi y' (hr_sub_O hy'_mem))
      exact le_mul_of_one_le_left
        (hw_nn y' (hcb_U (ball_subset_closedBall (hr_sub_O hy'_mem)))) hone_le
    have hI_w : ∫ z in ball x₀ (2 * r), w z ∂mu ≤
        2 * ((2 * r) ^ d * V_d * (C₁ * w x')) := by
      have h1 := hint_w_half.trans hx'
      rw [integral_const_mul] at h1
      have h2 : C₁ * W1p.value U_gp x' ≤ C₁ * w x' :=
        mul_le_mul_of_nonneg_left hx'_gp_le hC₁.le
      have h3 : (2 * r) ^ d * V_d * (C₁ * W1p.value U_gp x') ≤
          (2 * r) ^ d * V_d * (C₁ * w x') :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hy_chain : w y' ≤ 4 * D * V_d * C₁ * w x' := by
      have hgm_int_bound : ∫ z in ball x₀ (2 * r),
          max (W1p.value U_gm z - 0) 0 ∂mu ≤
          4 * ((2 * r) ^ d * V_d * (C₁ * w x')) := by
        have h1 := hint_gm_le
        rw [integral_const_mul] at h1
        linarith
      calc w y' ≤ W1p.value U_gm y' := hy'_gm_ge
        _ ≤ D * (2 * r) ^ (-(d : ℝ) / 1) *
            ∫ z in ball x₀ (2 * r), max (W1p.value U_gm z - 0) 0 ∂mu := hy'
        _ ≤ D * (2 * r) ^ (-(d : ℝ) / 1) *
            (4 * ((2 * r) ^ d * V_d * (C₁ * w x'))) := by gcongr
        _ = 4 * D * V_d * C₁ * w x' := by
            rw [div_one, Real.rpow_neg (by positivity), Real.rpow_natCast]
            field_simp
    exact hy_chain.trans (mul_le_mul_of_nonneg_right hCH_ge
      (hw_nn x' (hcb_U (ball_subset_closedBall (hr_sub_O hx'_mem)))))
  intro x hx y hy
  by_contra hnot
  have hgt : C_H * w x < w y := lt_of_not_ge hnot
  set η : ℝ := (w y - C_H * w x) / (2 * (C_H + 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hgt) (by positivity)
  have hwx_c : ContinuousWithinAt w (ball x₀ r) x :=
    (hw_cont_2r x (hr_sub_2r hx)).mono hr_sub_2r
  have hwy_c : ContinuousWithinAt w (ball x₀ r) y :=
    (hw_cont_2r y (hr_sub_2r hy)).mono hr_sub_2r
  obtain ⟨δx, hδx, hUx⟩ :=
    Metric.nhdsWithin_basis_ball.mem_iff.mp (hwx_c (Iio_mem_nhds (by linarith : w x < w x + η)))
  obtain ⟨δy, hδy, hUy⟩ :=
    Metric.nhdsWithin_basis_ball.mem_iff.mp (hwy_c (Ioi_mem_nhds (by linarith : w y - η < w y)))
  have hUx_pos : mu (ball x₀ r ∩ ball x δx) ≠ 0 :=
    ((isOpen_ball.inter isOpen_ball).measure_pos mu ⟨x, hx, mem_ball_self hδx⟩).ne'
  have hUy_pos : mu (ball x₀ r ∩ ball y δy) ≠ 0 :=
    ((isOpen_ball.inter isOpen_ball).measure_pos mu ⟨y, hy, mem_ball_self hδy⟩).ne'
  have hex_x : ∃ x' ∈ ball x₀ r ∩ ball x δx,
      ∀ᵐ y' ∂mu.restrict (ball x₀ r), w y' ≤ C_H * w x' := by
    by_contra hall
    have hsub : ball x₀ r ∩ ball x δx ⊆
        {x' | ¬ (x' ∈ ball x₀ r → ∀ᵐ y' ∂mu.restrict (ball x₀ r), w y' ≤ C_H * w x')} :=
      fun x' hx' himp ↦ hall ⟨x', hx', himp hx'.1⟩
    have hzero : mu {x' | ¬ (x' ∈ ball x₀ r →
        ∀ᵐ y' ∂mu.restrict (ball x₀ r), w y' ≤ C_H * w x')} = 0 := by
      rwa [ae_restrict_iff' measurableSet_ball, ae_iff] at hae_pair
    exact hUx_pos (measure_mono_null hsub hzero)
  obtain ⟨x', hx', hy_ae⟩ := hex_x
  have hex_y : ∃ y' ∈ ball x₀ r ∩ ball y δy, w y' ≤ C_H * w x' := by
    by_contra hall
    have hsub : ball x₀ r ∩ ball y δy ⊆
        {y' | ¬ (y' ∈ ball x₀ r → w y' ≤ C_H * w x')} :=
      fun y' hy' himp ↦ hall ⟨y', hy', himp hy'.1⟩
    have hzero : mu {y' | ¬ (y' ∈ ball x₀ r → w y' ≤ C_H * w x')} = 0 := by
      rwa [ae_restrict_iff' measurableSet_ball, ae_iff] at hy_ae
    exact hUy_pos (measure_mono_null hsub hzero)
  obtain ⟨y', hy', hle'⟩ := hex_y
  have hwx' : w x' < w x + η := hUx ⟨hx'.2, hx'.1⟩
  have hwy' : w y - η < w y' := hUy ⟨hy'.2, hy'.1⟩
  have hCHx' : C_H * w x' ≤ C_H * (w x + η) :=
    mul_le_mul_of_nonneg_left hwx'.le (zero_lt_one.trans hCH_gt1).le
  have hη_eq : (C_H + 1) * η = (w y - C_H * w x) / 2 := by
    dsimp only [η]
    field_simp
  linarith

/-- **Scale-invariant Wronskian-gauged ball Harnack inequality.** For every dimension `d ≥ 1`, there
exists `C_H > 1` (depending only on `d`) such that for every open set `U ⊆ ℝᵈ`, `L_f ≥ 0`, `x₀`,
and `r > 0` satisfying `L_f * (16 * √d * r) ^ 2 ≤ d` and `ball x₀ (17 * √d * r) ⊆ U`, every
nonnegative `C²` function `w` on `U` with `|Δ w| ≤ L_f * w` satisfies `w y ≤ C_H * w x` for all
`x, y ∈ ball x₀ r`. -/
theorem exists_ball_harnack_of_abs_laplacian_le (d : ℕ) [NeZero d] :
    ∃ C_H : ℝ, 1 < C_H ∧
      ∀ {U : Set (EuclideanSpace ℝ (Fin d))} {L_f : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
        {w : EuclideanSpace ℝ (Fin d) → ℝ},
        IsOpen U → 0 ≤ L_f → 0 < r →
        L_f * (16 * √(d : ℝ) * r) ^ 2 ≤ (d : ℝ) →
        ball x₀ (17 * √(d : ℝ) * r) ⊆ U →
        ContDiffOn ℝ 2 w U →
        (∀ x ∈ U, 0 ≤ w x) →
        (∀ x ∈ U, |Δ w x| ≤ L_f * w x) →
        ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, w y ≤ C_H * w x :=
  exists_ball_harnack_haar d volume

private def appendCenter {E : Type*} {k : ℕ} (p : Fin (k + 1) → E) (z : E)
    (i : Fin (k + 2)) : E :=
  if hi : i.1 ≤ k then p ⟨i.1, Nat.lt_succ_of_le hi⟩ else z

private lemma appendCenter_of_le {E : Type*} {k : ℕ} (p : Fin (k + 1) → E) (z : E)
    {i : Fin (k + 2)} (hi : i.1 ≤ k) :
    appendCenter p z i = p ⟨i.1, Nat.lt_succ_of_le hi⟩ := by
  dsimp only [appendCenter]
  exact dite_eq_left_of_eq_true (eq_true hi)

private lemma appendCenter_of_not_le {E : Type*} {k : ℕ} (p : Fin (k + 1) → E) (z : E)
    {i : Fin (k + 2)} (hi : ¬ i.1 ≤ k) :
    appendCenter p z i = z := by
  dsimp only [appendCenter]
  exact dite_eq_right_of_eq_false (eq_false hi)

private def spliceChain {E : Type*} {k k' : ℕ} (p : Fin (k + 1) → E) (idx s : ℕ)
    (hbound : k' + s ≤ k) (m : Fin (k' + 1)) : E :=
  if _hm : m.1 ≤ idx then
    p ⟨m.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ m.isLt)
      (Nat.le_trans (Nat.le_add_right k' s) hbound))⟩
  else
    p ⟨m.1 + s, Nat.lt_succ_of_le (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_of_lt_succ m.isLt) s) hbound)⟩

private lemma spliceChain_of_le {E : Type*} {k k' : ℕ} (p : Fin (k + 1) → E) (idx s : ℕ)
    (hbound : k' + s ≤ k) {m : Fin (k' + 1)} (hm : m.1 ≤ idx) :
    spliceChain p idx s hbound m = p ⟨m.1, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.le_of_lt_succ m.isLt)
        (Nat.le_trans (Nat.le_add_right k' s) hbound))⟩ := by
  dsimp only [spliceChain]
  exact dite_eq_left_of_eq_true (eq_true hm)

private lemma spliceChain_of_not_le {E : Type*} {k k' : ℕ} (p : Fin (k + 1) → E) (idx s : ℕ)
    (hbound : k' + s ≤ k) {m : Fin (k' + 1)} (hm : ¬ m.1 ≤ idx) :
    spliceChain p idx s hbound m = p ⟨m.1 + s, Nat.lt_succ_of_le
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ m.isLt) s) hbound)⟩ := by
  dsimp only [spliceChain]
  exact dite_eq_right_of_eq_false (eq_false hm)

private lemma exists_ball_chain_of_isPreconnected {E : Type*} [PseudoMetricSpace E]
    {W : Set E} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    {r : ℝ} (hr : 0 < r) {x₀ y : E} (hx₀ : x₀ ∈ W) (hy : y ∈ W) :
    ∃ k : ℕ, ∃ p : Fin (k + 1) → E,
      (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ y ∈ ball (p (Fin.last k)) r ∧
      ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r := by
  let S : Set E := {z ∈ W | ∃ k : ℕ, ∃ p : Fin (k + 1) → E,
    (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ z ∈ ball (p (Fin.last k)) r ∧
    ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r}
  let T : Set E := W \ S
  have hU_open : IsOpen {z : E | ∃ k : ℕ, ∃ p : Fin (k + 1) → E,
      (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ z ∈ ball (p (Fin.last k)) r ∧
      ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r} := by
    refine isOpen_iff_mem_nhds.mpr fun z ⟨k, p, hpW, hp0, hz_ball, hp_step⟩ ↦ ?_
    filter_upwards [isOpen_ball.mem_nhds hz_ball] with z' hz'
    exact ⟨k, p, hpW, hp0, hz', hp_step⟩
  have hS_open : IsOpen S := hW_open.inter hU_open
  have hT_open : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun z ⟨hzW, hz_not⟩ ↦ ?_
    filter_upwards [hW_open.mem_nhds hzW, isOpen_ball.mem_nhds (mem_ball_self hr)]
      with z' hz'W hz'_ball
    refine ⟨hz'W, fun ⟨_, k, p, hpW, hp0, hz'_last, hp_step⟩ ↦
      hz_not ⟨hzW, k + 1, appendCenter p z', ?_, ?_, ?_, ?_⟩⟩
    · intro i
      by_cases hi : i.1 ≤ k
      · rw [appendCenter_of_le p z' hi]
        exact hpW _
      · rw [appendCenter_of_not_le p z' hi]
        exact hz'W
    · rw [appendCenter_of_le p z' (Nat.zero_le k)]
      exact hp0
    · have hnot : ¬ (Fin.last (k + 1)).1 ≤ k := by
        simp only [Fin.val_last]
        omega
      rw [appendCenter_of_not_le p z' hnot, mem_ball, dist_comm]
      exact mem_ball.mp hz'_ball
    · intro i
      have hi_lt : i.1 < k + 1 := i.isLt
      by_cases hi : i.1 < k
      · have h1 : i.castSucc.1 ≤ k := by
          simp only [Fin.val_castSucc]
          omega
        have h2 : i.succ.1 ≤ k := by
          simp only [Fin.val_succ]
          omega
        rw [appendCenter_of_le p z' h1, appendCenter_of_le p z' h2]
        exact hp_step ⟨i.1, hi⟩
      · have hik : i.1 = k := by omega
        have h1 : i.castSucc.1 ≤ k := by
          simp only [Fin.val_castSucc]
          omega
        have h2 : ¬ i.succ.1 ≤ k := by
          simp only [Fin.val_succ]
          omega
        rw [appendCenter_of_le p z' h1, appendCenter_of_not_le p z' h2]
        have hlast_eq : (⟨i.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = Fin.last k := by
          ext
          simp only [Fin.val_castSucc, Fin.val_last]
          exact hik
        rw [hlast_eq, dist_comm]
        exact mem_ball.mp hz'_last
  have hx₀S : x₀ ∈ S := ⟨hx₀, 0, fun _ ↦ x₀, fun _ ↦ hx₀, rfl, mem_ball_self hr,
    fun i ↦ Fin.elim0 i⟩
  have hcov : W ⊆ S ∪ T := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · exact Or.inr ⟨hz, hzS⟩
  by_contra hy_not
  have hyT : y ∈ T := ⟨hy, fun hS ↦ hy_not hS.2⟩
  obtain ⟨z, _, hzS, hzT⟩ := hW_conn S T hS_open hT_open hcov ⟨x₀, hx₀, hx₀S⟩ ⟨y, hy, hyT⟩
  exact hzT.2 hzS

private lemma exists_short_ball_chain_haar {d : ℕ}
    (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
    {W : Set (EuclideanSpace ℝ (Fin d))} {D_diam r : ℝ}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W) (hW_bdd : Bornology.IsBounded W)
    (hdiam : Metric.diam W ≤ D_diam) (hD : 0 < D_diam) (hr : 0 < r)
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ W) (hy : y ∈ W) :
    ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      k + 1 ≤ 2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d ∧
      (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ y ∈ ball (p (Fin.last k)) r ∧
      ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r := by
  classical
  have hex := exists_ball_chain_of_isPreconnected hW_open hW_conn hr hx₀ hy
  have hmin_ex : ∃ k : ℕ,
      (∃ p : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
        (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ y ∈ ball (p (Fin.last k)) r ∧
        ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r) ∧
      ∀ m < k, ¬ ∃ p' : Fin (m + 1) → EuclideanSpace ℝ (Fin d),
        (∀ i, p' i ∈ W) ∧ p' 0 = x₀ ∧ y ∈ ball (p' (Fin.last m)) r ∧
        ∀ i : Fin m, dist (p' i.castSucc) (p' i.succ) < r :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩
  obtain ⟨k, ⟨p, hpW, hp0, hy_last, hp_step⟩, hk_min⟩ := hmin_ex
  have hsep : ∀ i j : Fin (k + 1), i.1 + 2 ≤ j.1 → r ≤ dist (p i) (p j) := by
    intro i j hij
    by_contra hlt
    push Not at hlt
    have hj_le : j.1 ≤ k := Nat.le_of_lt_succ j.isLt
    let s : ℕ := j.1 - i.1 - 1
    let k' : ℕ := k - s
    have hs_pos : 0 < s := by omega
    have hk'_lt : k' < k := by omega
    have hks : k' + s ≤ k := by omega
    refine hk_min k' hk'_lt ⟨spliceChain p i.1 s hks, ?_, ?_, ?_, ?_⟩
    · intro m
      by_cases hm : m.1 ≤ i.1
      · rw [spliceChain_of_le p i.1 s hks hm]
        exact hpW _
      · rw [spliceChain_of_not_le p i.1 s hks hm]
        exact hpW _
    · rw [spliceChain_of_le p i.1 s hks (Nat.zero_le i.1)]
      exact hp0
    · have hnot : ¬ (Fin.last k').1 ≤ i.1 := by
        simp only [Fin.val_last]
        omega
      rw [spliceChain_of_not_le p i.1 s hks hnot]
      have hlast_idx : (⟨(Fin.last k').1 + s, Nat.lt_succ_of_le
          (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ (Fin.last k').isLt) s) hks)⟩ :
          Fin (k + 1)) = Fin.last k := by
        ext
        simp only [Fin.val_last]
        omega
      rw [hlast_idx]
      exact hy_last
    · intro m
      have hm_lt : m.1 < k' := m.isLt
      by_cases h1 : m.1 < i.1
      · have h1a : m.castSucc.1 ≤ i.1 := by
          simp only [Fin.val_castSucc]
          omega
        have h1b : m.succ.1 ≤ i.1 := by
          simp only [Fin.val_succ]
          omega
        rw [spliceChain_of_le p i.1 s hks h1a, spliceChain_of_le p i.1 s hks h1b]
        exact hp_step ⟨m.1, by omega⟩
      · by_cases h2 : m.1 = i.1
        · have h2a : m.castSucc.1 ≤ i.1 := by
            simp only [Fin.val_castSucc]
            omega
          have h2b : ¬ m.succ.1 ≤ i.1 := by
            simp only [Fin.val_succ]
            omega
          rw [spliceChain_of_le p i.1 s hks h2a, spliceChain_of_not_le p i.1 s hks h2b]
          have hi_eq : (⟨m.castSucc.1, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.le_of_lt_succ m.castSucc.isLt)
                (Nat.le_trans (Nat.le_add_right k' s) hks))⟩ : Fin (k + 1)) = i := by
            ext
            simp only [Fin.val_castSucc]
            exact h2
          have hj_eq : (⟨m.succ.1 + s, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ m.succ.isLt) s) hks)⟩ :
              Fin (k + 1)) = j := by
            ext
            simp only [Fin.val_succ]
            omega
          rw [hi_eq, hj_eq]
          exact hlt
        · have h3a : ¬ m.castSucc.1 ≤ i.1 := by
            simp only [Fin.val_castSucc]
            omega
          have h3b : ¬ m.succ.1 ≤ i.1 := by
            simp only [Fin.val_succ]
            omega
          rw [spliceChain_of_not_le p i.1 s hks h3a, spliceChain_of_not_le p i.1 s hks h3b]
          have hm_s_lt : m.1 + s < k := by omega
          have hm1_eq : (⟨m.castSucc.1 + s, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ m.castSucc.isLt) s) hks)⟩ :
              Fin (k + 1)) = (⟨m.1 + s, hm_s_lt⟩ : Fin k).castSucc := by
            ext
            simp only [Fin.val_castSucc]
          have hm2_eq : (⟨m.succ.1 + s, Nat.lt_succ_of_le
              (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ m.succ.isLt) s) hks)⟩ :
              Fin (k + 1)) = (⟨m.1 + s, hm_s_lt⟩ : Fin k).succ := by
            ext
            simp only [Fin.val_succ]
            omega
          rw [hm1_eq, hm2_eq]
          exact hp_step ⟨m.1 + s, hm_s_lt⟩
  set M : ℕ := k / 2 + 1
  let q : Fin M → EuclideanSpace ℝ (Fin d) := fun a ↦ p ⟨2 * a.1, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun a : Fin M ↦ ball (q a) (r / 2)) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
    have hr_le : r ≤ dist (q a) (q b) := by
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact hsep ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ (by
          dsimp only
          omega)
      · exact absurd (Fin.ext heq) hab
      · rw [dist_comm]
        exact hsep ⟨2 * b.1, by omega⟩ ⟨2 * a.1, by omega⟩ (by
          dsimp only
          omega)
    rw [mem_ball] at hza hzb
    have htri : dist (q a) (q b) ≤ dist (q a) z + dist z (q b) := dist_triangle (q a) z (q b)
    rw [dist_comm z (q a)] at hza
    linarith
  have hsub_big : (⋃ a ∈ (Finset.univ : Finset (Fin M)), ball (q a) (r / 2)) ⊆
      ball x₀ (D_diam + r / 2) := by
    intro z hz
    obtain ⟨a, _, hza⟩ := mem_iUnion₂.mp hz
    rw [mem_ball] at hza ⊢
    have hqaW : q a ∈ W := hpW _
    have hd_qa : dist (q a) x₀ ≤ D_diam :=
      (Metric.dist_le_diam_of_mem hW_bdd hqaW hx₀).trans hdiam
    linarith [dist_triangle z (q a) x₀]
  set V_d : ℝ := mu.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hVd : 0 < V_d := measureReal_ball_pos mu 0 one_pos
  have hvol_small : ∀ a : Fin M, mu.real (ball (q a) (r / 2)) = (r / 2) ^ d * V_d :=
    fun a ↦ by
      rw [Measure.addHaar_real_ball_of_pos mu (q a) (half_pos hr), finrank_euclideanSpace,
        Fintype.card_fin]
  have hvol_big : mu.real (ball x₀ (D_diam + r / 2)) = (D_diam + r / 2) ^ d * V_d := by
    rw [Measure.addHaar_real_ball_of_pos mu x₀ (by positivity), finrank_euclideanSpace,
      Fintype.card_fin]
  have hsum_vol : (M : ℝ) * ((r / 2) ^ d * V_d) ≤ (D_diam + r / 2) ^ d * V_d := by
    have h1 : mu.real (⋃ a ∈ (Finset.univ : Finset (Fin M)), ball (q a) (r / 2)) =
        ∑ a ∈ (Finset.univ : Finset (Fin M)), mu.real (ball (q a) (r / 2)) :=
      measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball
    have h2 : mu.real (⋃ a ∈ (Finset.univ : Finset (Fin M)), ball (q a) (r / 2)) ≤
        mu.real (ball x₀ (D_diam + r / 2)) :=
      measureReal_mono hsub_big measure_ball_lt_top.ne
    rw [h1, hvol_big] at h2
    simpa [hvol_small, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h2
  have hM_le : M ≤ ⌈(2 * D_diam + r) / r⌉₊ ^ d := by
    have hpos_den : 0 < (r / 2) ^ d * V_d := by positivity
    have hreal : (M : ℝ) ≤ ((D_diam + r / 2) / (r / 2)) ^ d := by
      rw [div_pow]
      have hdiv : (M : ℝ) ≤ ((D_diam + r / 2) ^ d * V_d) / ((r / 2) ^ d * V_d) :=
        (le_div_iff₀ hpos_den).mpr hsum_vol
      refine hdiv.trans_eq ?_
      field_simp [hVd.ne']
    have hquot : (D_diam + r / 2) / (r / 2) = (2 * D_diam + r) / r := by
      field_simp [hr.ne']
    rw [hquot] at hreal
    have hceil : (2 * D_diam + r) / r ≤ (⌈(2 * D_diam + r) / r⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : ((2 * D_diam + r) / r) ^ d ≤ ((⌈(2 * D_diam + r) / r⌉₊ ^ d : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) hceil d
    exact Nat.cast_le.mp (hreal.trans hpow)
  have hk_bound : k + 1 ≤ 2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d := by
    have hkM : k + 1 ≤ 2 * M := by omega
    exact hkM.trans (Nat.mul_le_mul_left 2 hM_le)
  exact ⟨k, p, hk_bound, hpW, hp0, hy_last, hp_step⟩

/-- **Loop-pruned volume-packed ball chain across a bounded preconnected open set.** -/
theorem exists_short_ball_chain {d : ℕ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {D_diam r : ℝ}
    (hW_open : IsOpen W) (hW_conn : IsPreconnected W) (hW_bdd : Bornology.IsBounded W)
    (hdiam : Metric.diam W ≤ D_diam) (hD : 0 < D_diam) (hr : 0 < r)
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ W) (hy : y ∈ W) :
    ∃ (k : ℕ) (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      k + 1 ≤ 2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d ∧
      (∀ i, p i ∈ W) ∧ p 0 = x₀ ∧ y ∈ ball (p (Fin.last k)) r ∧
      ∀ i : Fin k, dist (p i.castSucc) (p i.succ) < r :=
  exists_short_ball_chain_haar volume hW_open hW_conn hW_bdd hdiam hD hr hx₀ hy

private lemma exists_volume_packing_harnack_chain_haar (d : ℕ) [NeZero d]
    (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure] :
    ∃ C_H : ℝ, 1 < C_H ∧
      ∀ {U W : Set (EuclideanSpace ℝ (Fin d))} {L_f D_diam r : ℝ}
        {w : EuclideanSpace ℝ (Fin d) → ℝ},
        IsOpen U → IsOpen W → IsPreconnected W → Bornology.IsBounded W →
        Metric.diam W ≤ D_diam → 0 < D_diam → 0 ≤ L_f → 0 < r →
        L_f * (16 * √(d : ℝ) * r) ^ 2 ≤ (d : ℝ) →
        (∀ z ∈ W, ball z (17 * √(d : ℝ) * r) ⊆ U) →
        ContDiffOn ℝ 2 w U →
        (∀ z ∈ U, 0 ≤ w z) →
        (∀ z ∈ U, |Δ w z| ≤ L_f * w z) →
        ∀ x ∈ W, ∀ y ∈ W,
          w y ≤ C_H ^ (2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d) * w x := by
  obtain ⟨C_H, hCH_gt1, hball⟩ := exists_ball_harnack_haar d mu
  refine ⟨C_H, hCH_gt1, ?_⟩
  intro U W L_f D_diam r w hU hW_open hW_conn hW_bdd hdiam hD hLf hr hscale hW_balls hw hw_nn
    hw_pde x₀ hx₀ y hy
  have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have hx₀U : x₀ ∈ U := hW_balls x₀ hx₀ (mem_ball_self (by positivity))
  obtain ⟨k, p, hk_bound, hpW, hp0, hy_last, hp_step⟩ :=
    exists_short_ball_chain_haar mu hW_open hW_conn hW_bdd hdiam hD hr hx₀ hy
  have hchain : ∀ (m : ℕ) (c : Fin (m + 1) → EuclideanSpace ℝ (Fin d)),
      (∀ i, c i ∈ W) → (∀ i : Fin m, dist (c i.castSucc) (c i.succ) < r) →
      ∀ z ∈ ball (c (Fin.last m)) r, w z ≤ C_H ^ (m + 1) * w (c 0) := by
    intro m
    induction m with
    | zero =>
      intro c hcW _ z hz
      rw [pow_one]
      exact hball hU hLf hr hscale (hW_balls (c 0) (hcW 0)) hw hw_nn hw_pde
        (c 0) (mem_ball_self hr) z hz
    | succ m ih =>
      intro c hcW hc_step z hz
      let c' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ c i.castSucc
      have hc'W : ∀ i, c' i ∈ W := fun i ↦ hcW i.castSucc
      have hc'_step : ∀ i : Fin m, dist (c' i.castSucc) (c' i.succ) < r :=
        fun i ↦ hc_step i.castSucc
      have hmid_mem : c (Fin.last (m + 1)) ∈ ball (c' (Fin.last m)) r := by
        rw [mem_ball, dist_comm]
        exact hc_step (Fin.last m)
      have h1 : w (c (Fin.last (m + 1))) ≤ C_H ^ (m + 1) * w (c' 0) :=
        ih c' hc'W hc'_step (c (Fin.last (m + 1))) hmid_mem
      have h2 : w z ≤ C_H * w (c (Fin.last (m + 1))) :=
        hball hU hLf hr hscale (hW_balls _ (hcW (Fin.last (m + 1)))) hw hw_nn hw_pde
          (c (Fin.last (m + 1))) (mem_ball_self hr) z hz
      calc w z ≤ C_H * w (c (Fin.last (m + 1))) := h2
        _ ≤ C_H * (C_H ^ (m + 1) * w (c' 0)) := mul_le_mul_of_nonneg_left h1 hCH_pos.le
        _ = C_H ^ (m + 1 + 1) * w (c 0) := by
            dsimp only [c']
            rw [Fin.castSucc_zero, pow_succ']
            ring
  have hwy : w y ≤ C_H ^ (k + 1) * w x₀ := by
    rw [← hp0]
    exact hchain k p hpW hp_step y hy_last
  exact hwy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCH_gt1.le hk_bound)
    (hw_nn x₀ hx₀U))

/-- **Loop-pruned volume-packing Harnack chain inequality.** For every dimension `d ≥ 1`, there
exists `C_H > 1` (depending only on `d`) such that on any bounded preconnected open set `W ⊆ ℝᵈ`
with `Metric.diam W ≤ D_diam` (`0 < D_diam`) whose enlarged balls `ball z (17 * √d * r)` (`r > 0`,
`L_f * (16 * √d * r) ^ 2 ≤ d`) lie inside an open set `U`, every nonnegative `C²` function `w` on
`U` solving `|Δ w| ≤ L_f * w` satisfies `w y ≤ C_H ^ (2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d) * w x` for
all `x, y ∈ W`. -/
theorem exists_volume_packing_harnack_chain (d : ℕ) [NeZero d] :
    ∃ C_H : ℝ, 1 < C_H ∧
      ∀ {U W : Set (EuclideanSpace ℝ (Fin d))} {L_f D_diam r : ℝ}
        {w : EuclideanSpace ℝ (Fin d) → ℝ},
        IsOpen U → IsOpen W → IsPreconnected W → Bornology.IsBounded W →
        Metric.diam W ≤ D_diam → 0 < D_diam → 0 ≤ L_f → 0 < r →
        L_f * (16 * √(d : ℝ) * r) ^ 2 ≤ (d : ℝ) →
        (∀ z ∈ W, ball z (17 * √(d : ℝ) * r) ⊆ U) →
        ContDiffOn ℝ 2 w U →
        (∀ z ∈ U, 0 ≤ w z) →
        (∀ z ∈ U, |Δ w z| ≤ L_f * w z) →
        ∀ x ∈ W, ∀ y ∈ W,
          w y ≤ C_H ^ (2 * ⌈(2 * D_diam + r) / r⌉₊ ^ d) * w x :=
  exists_volume_packing_harnack_chain_haar d volume

end BallHarnackAndChain

end TauCeti.PDE
