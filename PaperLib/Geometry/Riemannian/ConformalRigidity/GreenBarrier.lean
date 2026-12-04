/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.Riemannian.BusemannFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Ricci-Nonnegative Geodesic Distance Barriers and Exterior Green Lower Bound

This module develops cut-locus-free geodesic distance barriers under nonnegative Ricci curvature
and the exterior Green lower barrier on complete noncompact manifolds:

1. **Cut-locus-free radial and perpendicular geodesic distance upper barriers and geodesic-ball
   cutoff maximum inequalities**: along any minimizing unit-speed geodesic from `p` to `q ≠ p` in
   dimension `n ≥ 2`, extending the radial velocity to an orthonormal basis `b` of `T_q M` and
   forming exponential variations along parallel-transported normal fields produces `C²` upper
   barrier curves `G_i` with `∑_i G_i''(0) ≤ (n - 1) / d(p, q)`. At a positive interior maximum of
   `(R² - d(p, ·)²)² F` on `closedBall p R`, this yields simultaneous gradient and Laplace–Beltrami
   bounds for nonnegative `C²` functions `F`.
2. **Exterior `r^{2 - n}` Green lower barrier**: on any complete noncompact `n`-manifold (`n ≥ 3`)
   with `Ric ≥ 0`, every strictly positive `C²` strictly superharmonic function `u` (`Δ u < 0`)
   tending to `0` along `cocompact M` satisfies `u(x) ≥ C · d(o, x)^{2 - n}` outside `B(o, 1)`.
3. **Concrete Euclidean witness**: verification on the Talenti bubble on
   `EuclideanSpace ℝ (Fin n)` (`n ≥ 3`).

## Main declarations

- `TauCeti.Manifold.exists_orthonormalBasis_dist_upper_curves_of_ricciNonneg`:
  orthonormal frame at `q ≠ p` with smooth radial/perpendicular distance upper barrier curves whose
  second derivatives at `0` sum to at most `(n - 1) / dist p q`.
- `TauCeti.Manifold.cutoff_ball_max_mgradient_and_laplaceBeltrami_le`:
  simultaneous gradient and Laplace–Beltrami upper bounds at a positive maximizer of
  `(R² - dist p · ^ 2)² * F` on `closedBall p R`.
- `TauCeti.Manifold.exists_rpow_two_sub_finrank_le_of_laplaceBeltrami_neg`:
  exterior `dist o x ^ (2 - n)` lower bound for strictly positive `C²` functions with `Δ u < 0`
  vanishing at infinity in dimension `n ≥ 3`.
- `TauCeti.Manifold.exists_rpow_two_sub_finrank_le_talenti_euclideanSpace`:
  concrete Euclidean positive witness (`3 ≤ n`) on the Talenti bubble.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module Set
  Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

namespace TauCeti.Manifold

/-! ### 1. Radial and Perpendicular Geodesic Distance Barriers and Cutoff Ball Inequalities -/

section CutoffBarrierCalculus

private theorem one_dim_cutoff_prod_first_and_second_deriv {U G : ℝ → ℝ}
    {u₁ u₂ r₀ g₁ g₂ R : ℝ} (hs₀ : 0 < R ^ 2 - r₀ ^ 2)
    (hU₁ : HasDerivAt U u₁ 0) (hU₂ : HasDerivAt (deriv U) u₂ 0)
    (hG₀ : G 0 = r₀) (hG₁ : HasDerivAt G g₁ 0) (hG₂ : HasDerivAt (deriv G) g₂ 0)
    (hU_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ U s)
    (hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s)
    (hmax : ∀ᶠ s in 𝓝 (0 : ℝ), (R ^ 2 - G s ^ 2) ^ 2 * U s ≤ (R ^ 2 - r₀ ^ 2) ^ 2 * U 0) :
    (R ^ 2 - r₀ ^ 2) * u₁ = 4 * r₀ * g₁ * U 0 ∧
      (R ^ 2 - r₀ ^ 2) ^ 2 * u₂ ≤
        (24 * r₀ ^ 2 * g₁ ^ 2 + 4 * (R ^ 2 - r₀ ^ 2) * (g₁ ^ 2 + r₀ * g₂)) * U 0 := by
  let s₀ := R ^ 2 - r₀ ^ 2
  let V : ℝ → ℝ := fun s ↦ (R ^ 2 - G s ^ 2) ^ 2
  let K : ℝ → ℝ := fun s ↦ s₀ ^ 2 * U 0 - V s * U s
  have hV₀ : V 0 = s₀ ^ 2 := by simp [V, hG₀, s₀]
  have hK_min : IsLocalMin K 0 := by
    filter_upwards [hmax] with s hs
    simp only [K, V, hV₀, sub_self] at hs ⊢
    linarith
  have hG_sq₀ : HasDerivAt (fun s ↦ R ^ 2 - G s ^ 2) (-2 * r₀ * g₁) 0 :=
    ((hasDerivAt_const (0 : ℝ) (R ^ 2)).fun_sub (hG₁.fun_pow 2)).congr_deriv (by rw [hG₀]; ring)
  have hV₁ : HasDerivAt V (-4 * s₀ * r₀ * g₁) 0 := by
    have h := hG_sq₀.fun_pow 2
    refine h.congr_deriv ?_
    simp only [hG₀, s₀]
    ring
  have hVU₁ : HasDerivAt (fun s ↦ V s * U s) (-4 * s₀ * r₀ * g₁ * U 0 + s₀ ^ 2 * u₁) 0 := by
    simpa only [hV₀] using hV₁.fun_mul hU₁
  have hK₁ : HasDerivAt K (-(-4 * s₀ * r₀ * g₁ * U 0 + s₀ ^ 2 * u₁)) 0 := by
    simpa only [zero_sub] using (hasDerivAt_const (0 : ℝ) (s₀ ^ 2 * U 0)).fun_sub hVU₁
  have hK_d0 : deriv K 0 = 0 := hK_min.deriv_eq_zero
  rw [hK₁.deriv] at hK_d0
  have hfirst : s₀ * u₁ = 4 * r₀ * g₁ * U 0 := by
    have hmul : s₀ * (s₀ * u₁ - 4 * r₀ * g₁ * U 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs₀.ne')
  refine ⟨hfirst, ?_⟩
  have hdK_ev : deriv K =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ 4 * (R ^ 2 - G s ^ 2) * G s * deriv G s * U s - V s * deriv U s := by
    filter_upwards [hU_diff, hG_diff] with s hsU hsG
    have hdG2 : HasDerivAt (fun t ↦ R ^ 2 - G t ^ 2) (-(2 * G s * deriv G s)) s := by
      simpa only [zero_sub, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
        (hasDerivAt_const s (R ^ 2)).fun_sub (hsG.hasDerivAt.fun_pow 2)
    have hdV : HasDerivAt V (2 * (R ^ 2 - G s ^ 2) * -(2 * G s * deriv G s)) s := by
      simpa only [V, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using hdG2.fun_pow 2
    have hdK := ((hasDerivAt_const s (s₀ ^ 2 * U 0)).fun_sub (hdV.fun_mul hsU.hasDerivAt)).deriv
    dsimp only [K]
    linarith
  have hfac₁ : HasDerivAt (fun s ↦ 4 * (R ^ 2 - G s ^ 2) * G s)
      (4 * (-2 * r₀ * g₁) * r₀ + 4 * s₀ * g₁) 0 := by
    simpa only [hG₀, s₀] using (hG_sq₀.const_mul 4).fun_mul hG₁
  have hterm₁ : HasDerivAt (fun s ↦ 4 * (R ^ 2 - G s ^ 2) * G s * deriv G s * U s)
      (((4 * (-2 * r₀ * g₁) * r₀ + 4 * s₀ * g₁) * g₁ + 4 * s₀ * r₀ * g₂) * U 0 +
        4 * s₀ * r₀ * g₁ * u₁) 0 := by
    have h12 : HasDerivAt (fun s ↦ 4 * (R ^ 2 - G s ^ 2) * G s * deriv G s)
        ((4 * (-2 * r₀ * g₁) * r₀ + 4 * s₀ * g₁) * g₁ + 4 * s₀ * r₀ * g₂) 0 :=
      (hfac₁.fun_mul hG₂).congr_deriv (by rw [hG₁.deriv, hG₀])
    exact (h12.fun_mul hU₁).congr_deriv (by rw [hG₀, hG₁.deriv])
  have hterm₂ : HasDerivAt (fun s ↦ V s * deriv U s)
      ((-4 * s₀ * r₀ * g₁) * u₁ + s₀ ^ 2 * u₂) 0 :=
    (hV₁.fun_mul hU₂).congr_deriv (by rw [hU₁.deriv, hV₀])
  have hd2_rhs := hterm₁.fun_sub hterm₂
  have hd2K : deriv (deriv K) 0 =
      (((4 * (-2 * r₀ * g₁) * r₀ + 4 * s₀ * g₁) * g₁ + 4 * s₀ * r₀ * g₂) * U 0 +
        4 * s₀ * r₀ * g₁ * u₁) - ((-4 * s₀ * r₀ * g₁) * u₁ + s₀ ^ 2 * u₂) :=
    (hd2_rhs.congr_of_eventuallyEq hdK_ev).deriv
  have hK_cont : ContinuousAt K 0 := hK₁.continuousAt
  have hnn : 0 ≤ deriv (deriv K) 0 := TauCeti.deriv_deriv_nonneg_of_isLocalMin hK_cont hK_min
  have hsub_u1 : 8 * r₀ * g₁ * (s₀ * u₁) = 32 * r₀ ^ 2 * g₁ ^ 2 * U 0 := by
    rw [hfirst]; ring
  dsimp only [s₀] at hd2K hsub_u1 ⊢
  linarith

private theorem one_dim_rpow_sub_localMax_second_deriv {U G : ℝ → ℝ}
    {C α u₁ u₂ r₀ g₁ g₂ : ℝ} (hr₀ : 0 < r₀)
    (hU₁ : HasDerivAt U u₁ 0) (hU₂ : HasDerivAt (deriv U) u₂ 0)
    (hG₀ : G 0 = r₀) (hG₁ : HasDerivAt G g₁ 0) (hG₂ : HasDerivAt (deriv G) g₂ 0)
    (hU_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ U s)
    (hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s)
    (hG_pos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < G s)
    (hmax : ∀ᶠ s in 𝓝 (0 : ℝ), C * G s ^ α - U s ≤ C * r₀ ^ α - U 0) :
    C * α * (α - 1) * r₀ ^ (α - 2) * g₁ ^ 2 + C * α * r₀ ^ (α - 1) * g₂ ≤ u₂ := by
  let K : ℝ → ℝ := fun s ↦ (C * r₀ ^ α - U 0) - (C * G s ^ α - U s)
  have hK_min : IsLocalMin K 0 := by
    filter_upwards [hmax] with s hs
    simp only [K, hG₀, sub_self] at hs ⊢
    linarith
  have hK_cont : ContinuousAt K 0 := by
    have hGrpow : ContinuousAt (fun s ↦ G s ^ α) 0 :=
      hG₁.continuousAt.rpow continuousAt_const (Or.inl (by rw [hG₀]; exact hr₀.ne'))
    have := hU₁.continuousAt
    fun_prop
  have hdK_ev : deriv K =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ deriv U s - C * α * G s ^ (α - 1) * deriv G s := by
    filter_upwards [hU_diff, hG_diff, hG_pos] with s hsU hsG hspos
    have hdGr : HasDerivAt (fun t ↦ C * G t ^ α) (C * (deriv G s * α * G s ^ (α - 1))) s :=
      (hsG.hasDerivAt.rpow_const (p := α) (Or.inl hspos.ne')).const_mul C
    have hdK := ((hasDerivAt_const s (C * r₀ ^ α - U 0)).fun_sub
      (hdGr.fun_sub hsU.hasDerivAt)).deriv
    dsimp only [K]
    linarith
  have hd_pow : HasDerivAt (fun s ↦ C * α * G s ^ (α - 1))
      (C * α * (r₀ ^ (α - 2) * (α - 1) * g₁)) 0 := by
    have h1 := (hG₁.rpow_const (p := α - 1) (Or.inl (by rw [hG₀]; exact hr₀.ne'))).const_mul
      (C * α)
    exact h1.congr_deriv (by rw [hG₀, show α - 1 - 1 = α - 2 by ring]; ring)
  have hd_prod : HasDerivAt (fun s ↦ C * α * G s ^ (α - 1) * deriv G s)
      (C * α * (α - 1) * r₀ ^ (α - 2) * g₁ ^ 2 + C * α * r₀ ^ (α - 1) * g₂) 0 :=
    (hd_pow.fun_mul hG₂).congr_deriv (by rw [hG₁.deriv, hG₀]; ring)
  have hd2K : deriv (deriv K) 0 =
      u₂ - (C * α * (α - 1) * r₀ ^ (α - 2) * g₁ ^ 2 + C * α * r₀ ^ (α - 1) * g₂) :=
    ((hU₂.fun_sub hd_prod).congr_of_eventuallyEq hdK_ev).deriv
  have hnn : 0 ≤ deriv (deriv K) 0 := TauCeti.deriv_deriv_nonneg_of_isLocalMin hK_cont hK_min
  linarith

end CutoffBarrierCalculus

section BarrierManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

local notation "∇" => leviCivitaConnection I M

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem isGeodesicCurve_exp_smul_of_eq_univ
    {q : M} (hdom : expDomain I M q = univ) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  rw [show (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w from
    funext fun s ↦ riemannianExp_smul q w s, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem exists_parallelFrame_along_geodesic
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {q : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = q)
    (b : OrthonormalBasis ι ℝ (TangentSpace I q)) :
    ∃ W : ι → ∀ t, TangentSpace I (σ t),
      (∀ i, W i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W i t))) ∧
      (∀ i t, ∇.alongCurve σ (W i) t = 0) ∧
      (∀ i j t, ⟪W i t, W j t⟫_ℝ = if i = j then 1 else 0) := by
  have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hex : ∀ i, ∃ Wi : ∀ t, TangentSpace I (σ t),
      Wi 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Wi t)) ∧
      (∀ t : ℝ, ∇.alongCurve σ Wi t = 0) := fun i ↦ by
    obtain ⟨Wi, h0, hsm, hpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨Wi, h0, hsm, hpar⟩
  let W : ι → ∀ t, TangentSpace I (σ t) := fun i ↦ (hex i).choose
  have hW0 : ∀ i, W i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) :=
    fun i ↦ (hex i).choose_spec.1
  have hW_sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W i t)) :=
    fun i ↦ (hex i).choose_spec.2.1
  have hW_par : ∀ i t, ∇.alongCurve σ (W i) t = 0 := fun i ↦ (hex i).choose_spec.2.2
  refine ⟨W, hW0, hW_sm, hW_par, fun i j t ↦ ?_⟩
  have hconst :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_sm s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (W i)
        ((hW_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (W j)
        ((hW_sm j s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hW_par i s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hW_par j s)
      (mem_univ t) (mem_univ 0)
  rw [hconst, hW0 i, hW0 j]
  have hcast : ∀ (q' : M) (hq' : q' = q) (x y : TangentSpace I q),
      ⟪(hq'.symm ▸ x : TangentSpace I q'), (hq'.symm ▸ y : TangentSpace I q')⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro q' hq' x y; subst hq'; rfl
  rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem sum_inner_curvatureTensor_eq_ricciTensor_fin {n : ℕ} (hn : 2 ≤ n)
    {x : M} {e : Fin n → TangentSpace I x}
    (he : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0)
    (hcard : n = Module.finrank ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i : Fin n, ⟪∇.curvatureTensor x (e i) v v, e i⟫_ℝ = ∇.ricciTensor x v v := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b0 := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent
    (by rw [Fintype.card_fin, hcard])
  have hb0 : ∀ i, b0 i = e i := fun i ↦ by
    simp only [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
  let bt : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) :=
    b0.toOrthonormalBasis (by rwa [show (⇑b0 : Fin n → TangentSpace I x) = e from funext hb0])
  rw [∇.ricciTensor_eq_sum_inner x bt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Basis.coe_toOrthonormalBasis, hb0, real_inner_comm]

private theorem perp_variation_dist_upper_curve
    {p q : M} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {σ : ℝ → M} (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = q) (hσr : σ r₀ = p)
    (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1)
    {w : TangentSpace I q} {W : ∀ t : ℝ, TangentSpace I (σ t)}
    (hW0 : W 0 = (hσ0.symm ▸ w : TangentSpace I (σ 0)))
    (hW_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)))
    (hW_par : ∀ t : ℝ, ∇.alongCurve σ W t = 0)
    (hW_norm : ∀ t : ℝ, ‖W t‖ = 1)
    (hW0_orth : ⟪W 0, curveVelocity I σ 0⟫_ℝ = 0) :
    let V : ∀ t, TangentSpace I (σ t) := fun t ↦ (1 - t / r₀) • W t
    let G : ℝ → ℝ := fun s ↦ r₀ / 2 + energy I (exponentialVariation I σ V s) 0 r₀
    G 0 = r₀ ∧ HasDerivAt G 0 0 ∧
      HasDerivAt (deriv G) (geodesicIndexForm I σ V V 0 r₀) 0 ∧
      geodesicIndexForm I σ V V 0 r₀ =
        (∫ t in (0 : ℝ)..r₀,
          ((1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
            ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t)
              (curveVelocity I σ t), W t⟫_ℝ)) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s) ∧
      (∀ s : ℝ, dist p (riemannianExp I M q (s • w)) ≤ G s) := by
  dsimp only
  let χ : ℝ → ℝ := fun t ↦ 1 - t / r₀
  let V : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • W t
  have hV_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (V t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const r₀))).smul_totalSpace
      hW_sm
  let F : ℝ → ℝ → M := exponentialVariation I σ V
  let G : ℝ → ℝ := fun s ↦ r₀ / 2 + energy I (F s) 0 r₀
  have hF_c2 : ∀ t ∈ uIcc (0 : ℝ) r₀,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t _ ↦ contMDiffAt_exponentialVariation_zero σ V ((hV_sm t).of_le (by simp))
  have hG0 : G 0 = r₀ := by
    dsimp only [G, F]
    rw [exponentialVariation_zero, energy_def]
    simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have hG1 : HasDerivAt G 0 0 := by
    have hdE := TauCeti.Manifold.hasDerivAt_energy hF_c2
    have hF0 : F 0 = σ := exponentialVariation_zero σ V
    have hVr : variationField I F r₀ = 0 := by
      dsimp only [F, V, χ]
      rw [variationField_exponentialVariation, div_self hr₀.ne', sub_self, zero_smul]
      rfl
    have hV0 : ⟪variationField I F 0, curveVelocity I (F 0) 0⟫_ℝ = 0 := by
      have hgen : ∀ (γ₀ : ℝ → M) (hγ₀ : γ₀ = σ) (v₀ : TangentSpace I (γ₀ 0)),
          HEq v₀ (W 0) → ⟪v₀, curveVelocity I γ₀ 0⟫_ℝ = ⟪W 0, curveVelocity I σ 0⟫_ℝ := by
        intro γ₀ hγ₀ v₀ hv₀; subst hγ₀; cases eq_of_heq hv₀; rfl
      have hv0 : variationField I F 0 = W 0 := by
        dsimp only [F, V, χ]
        rw [variationField_exponentialVariation, zero_div, sub_zero, one_smul]
      rw [hgen (F 0) hF0 (variationField I F 0) (heq_of_eq hv0), hW0_orth]
    have hint0 : (∫ t in (0 : ℝ)..r₀, ⟪variationField I F t, ∇.acceleration (F 0) t⟫_ℝ) = 0 := by
      simp_rw [show ∀ t, ⟪variationField I F t, ∇.acceleration (F 0) t⟫_ℝ = 0 from fun t ↦ by
        rw [show ∇.acceleration (F 0) t = 0 from by
          rw [hF0]; exact (isGeodesicCurve_iff.mp hσ_geo).2 t, inner_zero_right]]
      exact intervalIntegral.integral_zero
    have hdE0 : HasDerivAt (fun s ↦ energy I (F s) 0 r₀) 0 0 :=
      hdE.congr_deriv (by rw [hVr, inner_zero_left, hV0, hint0]; ring)
    simpa only [add_zero] using (hasDerivAt_const (0 : ℝ) (r₀ / 2)).fun_add hdE0
  have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 r₀) := by
    rw [uIoo_of_le hr₀.le]
    exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have hG2 : HasDerivAt (deriv G) (geodesicIndexForm I σ V V 0 r₀) 0 :=
    (hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
      (fun t _ ↦ (hV_sm t).of_le (by simp))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [G, F]; rw [deriv_const_add])
  have hidx_eq : geodesicIndexForm I σ V V 0 r₀ =
      ∫ t in (0 : ℝ)..r₀,
        ((1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
          ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t) (curveVelocity I σ t), W t⟫_ℝ) := by
    rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
      (hV_sm.of_le (by simp)).contMDiffOn (hV_sm.of_le (by simp)).contMDiffOn]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hχ_d : HasDerivAt χ (-(1 / r₀)) t := by
      simpa only [zero_sub] using
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const r₀)
    have hW_coord := differentiableAt_sectionCoord σ W ((hW_sm t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtV : ∇.alongCurve σ V t = (-(1 / r₀)) • W t := by
      simpa only [alongCurveWithin_univ, derivWithin_univ, hχ_d.deriv, hW_par t, smul_zero,
        add_zero] using alongCurveWithin_smul ∇ σ W χ univ
        hχ_d.differentiableAt.differentiableWithinAt hW_coord.differentiableWithinAt (t := t)
    rw [hDtV, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hW_norm t]
    dsimp only [V, χ]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  have hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s :=
    (eventually_differentiableAt_energy hF_c2).mono fun _ hs ↦
      (differentiableAt_const (r₀ / 2)).add hs
  refine ⟨hG0, hG1, hG2, hidx_eq, hG_diff, fun s ↦ ?_⟩
  have hFs_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (F s) := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = univ := by
        ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (expDomain_eq_univ_of_completeSpace (I := I) z.proj) ▸ mem_univ z.2
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact contMDiffOn_univ.mp <|
      (hexp_all.comp ((contMDiff_const (c := s)).smul_totalSpace hV_sm)).contMDiffOn.congr
        fun t _ ↦ by dsimp only [F, Function.comp_apply]; exact exponentialVariation_apply σ V s t
  have hFs_0 : F s 0 = riemannianExp I M q (s • w) := by
    dsimp only [F, V, χ]
    rw [exponentialVariation_apply, zero_div, sub_zero, one_smul, hW0]
    have hcast : ∀ (q' : M) (hq' : q' = q) (u : TangentSpace I q),
        riemannianExp I M q' (s • (hq'.symm ▸ u : TangentSpace I q')) =
          riemannianExp I M q (s • u) := fun q' hq' u ↦ by subst hq'; rfl
    exact hcast (σ 0) hσ0 w
  have hFs_r : F s r₀ = p := by
    dsimp only [F, V, χ]
    rw [exponentialVariation_apply, div_self hr₀.ne', sub_self, zero_smul, smul_zero,
      riemannianExp_zero, hσr]
  have hvel_int : IntervalIntegrable (fun t ↦ ‖curveVelocity I (F s) t‖ ^ 2) volume 0 r₀ := by
    let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (F s t) (curveVelocity I (F s) t)) (Icc 0 r₀) :=
      ((((hFs_sm.of_le (m := (⊤ : ℕ∞) + 1) (by simp)).contMDiffOn
        (s := univ)).contMDiffOn_curveVelocityLiftWithin le_rfl isOpen_univ.uniqueMDiffOn).mono
        (subset_univ _)).congr fun t _ ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    exact ((continuousOn_inner_sectionAlong hvel_on.continuousOn hvel_on.continuousOn).congr
      fun t _ ↦ (real_inner_self_eq_norm_sq _).symm).intervalIntegrable_of_Icc hr₀.le
  have hdist_le : dist p (riemannianExp I M q (s • w)) ≤ √(2 * r₀ * energy I (F s) 0 r₀) := by
    rw [dist_comm]
    have hed : edist (riemannianExp I M q (s • w)) p ≤
        ENNReal.ofReal √(2 * (r₀ - 0) * energy I (F s) 0 r₀) :=
      calc edist (riemannianExp I M q (s • w)) p = edist (F s 0) (F s r₀) := by rw [hFs_0, hFs_r]
        _ ≤ pathELength I (F s) 0 r₀ :=
            IsRiemannianManifold.edist_le_pathELength (hFs_sm.of_le (by simp)).contMDiffOn hr₀.le
        _ ≤ ENNReal.ofReal √(2 * (r₀ - 0) * energy I (F s) 0 r₀) :=
            pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hr₀.le hvel_int
    rw [sub_zero, edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
  have hE_nn : 0 ≤ energy I (F s) 0 r₀ := energy_nonneg _ hr₀.le
  have hsq : √(2 * r₀ * energy I (F s) 0 r₀) ^ 2 ≤ (r₀ / 2 + energy I (F s) 0 r₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (r₀ / 2 - energy I (F s) 0 r₀)]
  exact hdist_le.trans (by nlinarith [Real.sqrt_nonneg (2 * r₀ * energy I (F s) 0 r₀)])

/-- **Dimension-general `Ric ≥ 0` radial and perpendicular geodesic distance upper barriers**:
on a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`, for any pair
of distinct points `p ≠ q` (`r₀ := dist p q > 0`), there exist an orthonormal basis `b` of `T_q M`,
upper barrier functions `G : Fin n → ℝ → ℝ`, and first/second derivative values `g₁ g₂ : Fin n → ℝ`
at `0` such that the radial direction `i₀ = ⟨0, _⟩` has `g₁ i₀ = 1` and `g₂ i₀ = 0`, every
perpendicular direction `i ≠ i₀` has `g₁ i = 0`, `∑ i, g₂ i ≤ (n - 1) / r₀`, and each `G i` is
differentiable near `0` with `G i 0 = r₀` and `0 < G i s`, `dist p (exp_q (s • b i)) ≤ G i s`
near `0`. -/
theorem exists_orthonormalBasis_dist_upper_curves_of_ricciNonneg {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {p q : M} (hpq : p ≠ q) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let r₀ : ℝ := dist p q
    ∃ (b : OrthonormalBasis (Fin n) ℝ (TangentSpace I q)) (G : Fin n → ℝ → ℝ)
      (g₁ g₂ : Fin n → ℝ),
      g₁ i₀ = 1 ∧ g₂ i₀ = 0 ∧ (∀ i : Fin n, i ≠ i₀ → g₁ i = 0) ∧
        ∑ i : Fin n, g₂ i ≤ ((n : ℝ) - 1) / r₀ ∧
        ∀ i : Fin n,
          G i 0 = r₀ ∧ HasDerivAt (G i) (g₁ i) 0 ∧ HasDerivAt (deriv (G i)) (g₂ i) 0 ∧
            (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (G i) s) ∧
            (∀ᶠ s in 𝓝 (0 : ℝ),
              0 < G i s ∧ dist p (riemannianExp I M q (s • b i)) ≤ G i s) := by
  dsimp only
  let i₀ : Fin n := ⟨0, by omega⟩
  let r₀ : ℝ := dist p q
  have hr₀ : 0 < r₀ := dist_pos.mpr hpq
  have hfint : Module.finrank ℝ (TangentSpace I q) = n := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  have hexp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hexp_p q
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.trans_ne hr₀.ne')
  let u_dir : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u_dir‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u_dir)
  have hγ_max : γ = maximalGeodesic I M p u_dir := funext fun t ↦ riemannianExp_smul p u_dir t
  have hJ : geodesicInterval I M p u_dir = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_p, preimage_univ]
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul_of_eq_univ hexp_p u_dir
  have hγ0 : γ 0 = p := by simp [γ]
  have hγr : γ r₀ = q := by
    dsimp only [γ, r₀]
    rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed (t : ℝ) : ‖curveVelocity I γ t‖ = 1 := by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u_dir)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← hγ_max, hu_norm] at h1
  let v_rad : TangentSpace I q := hγr ▸ curveVelocity I γ r₀
  have hv_rad_norm : ‖v_rad‖ = 1 := by
    have hcast : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q'),
        ‖(hq' ▸ v : TangentSpace I q)‖ = ‖v‖ := fun q' hq' v ↦ by subst hq'; rfl
    rw [hcast (γ r₀) hγr (curveVelocity I γ r₀), hγ_speed r₀]
  let f₀ : Fin n → TangentSpace I q := fun i ↦ if i = i₀ then v_rad else 0
  have horth_0 : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict f₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [f₀, hv_rad_norm]
  obtain ⟨b, hb_ext⟩ := horth_0.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, hfint])
  have hb0 : b i₀ = v_rad := by
    simpa [f₀] using hb_ext i₀ (mem_singleton i₀)
  let σ : ℝ → M := γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + r₀
  have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) r₀
  have hσ0 : σ 0 = q := by dsimp only [σ, Function.comp_apply]; rw [mul_zero, zero_add, hγr]
  have hσr : σ r₀ = p := by
    dsimp only [σ, Function.comp_apply]; rw [show (-1 : ℝ) * r₀ + r₀ = 0 by ring, hγ0]
  have hσ_vel (t : ℝ) : curveVelocity I σ t = -curveVelocity I γ ((-1 : ℝ) * t + r₀) := by
    have haff : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s + r₀) (-1 : ℝ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).add_const r₀
    simpa only [neg_one_smul] using
      curveVelocity_comp haff ((hγ_geo.contMDiff_infty _).mdifferentiableAt (by simp))
  have hσ_speed (t : ℝ) : ‖curveVelocity I σ t‖ = 1 := by rw [hσ_vel, norm_neg, hγ_speed]
  obtain ⟨W, hW0, hW_sm, hW_par, hW_inner⟩ := exists_parallelFrame_along_geodesic hσ_geo hσ0 b
  have hW_norm (i : Fin n) (t : ℝ) : ‖W i t‖ = 1 := by
    have h1 := hW_inner i i t
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (W i t)]
  have hW0_eq_neg_vel (t : ℝ) : W i₀ t = -curveVelocity I σ t := by
    have hneg_vel_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (σ s) (-curveVelocity I σ s)) := by
      have hv : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
          (fun s ↦ TotalSpace.mk' E (σ s) (curveVelocity I σ s)) univ :=
        ((isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty).congr
          fun s _ ↦ by rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
      exact (contMDiffOn_univ.mp (((contMDiff_const (c := (-1 : ℝ))).smul_totalSpace
        (contMDiffOn_univ.mp hv)).contMDiffOn.congr fun s _ ↦ by
        simp))
    have hneg_vel_par (s : ℝ) : ∇.alongCurve σ (fun u ↦ -curveVelocity I σ u) s = 0 := by
      have hsm_s := ((isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
        s (mem_univ s)).contMDiffAt Filter.univ_mem
      have hcoord := differentiableAt_sectionCoord σ (curveVelocity I σ)
        ((hsm_s.mdifferentiableAt (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by
            rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
      have h1 := alongCurveWithin_smul ∇ σ (curveVelocity I σ) (fun _ ↦ (-1 : ℝ)) univ
        (differentiableWithinAt_const (-1 : ℝ)) hcoord.differentiableWithinAt (t := s)
      rw [alongCurveWithin_univ, derivWithin_univ, deriv_const, zero_smul, zero_add,
        alongCurveWithin_univ, ← acceleration_def, (isGeodesicCurve_iff.mp hσ_geo).2 s,
        smul_zero] at h1
      simpa only [neg_one_smul] using h1
    have h0_eq : W i₀ 0 = -curveVelocity I σ 0 := by
      rw [hW0 i₀, hb0, hσ_vel 0, neg_neg]
      dsimp only [v_rad]
      have harg : (-1 : ℝ) * 0 + r₀ = r₀ := by ring
      refine eq_of_heq ?_
      have hcast_heq : ∀ (x y : M) (h : x = y) (v : TangentSpace I x),
          HEq (h ▸ v : TangentSpace I y) v := by
        intro x y h v; subst h; exact HEq.rfl
      have hcast_heq' : ∀ (x y : M) (h : y = x) (v : TangentSpace I x),
          HEq (h.symm ▸ v : TangentSpace I y) v := by
        intro x y h v; subst h; exact HEq.rfl
      have h1 : HEq (hσ0.symm ▸ v_rad : TangentSpace I (σ 0)) v_rad :=
        hcast_heq' q (σ 0) hσ0 v_rad
      have h2 : HEq v_rad (curveVelocity I γ r₀) :=
        hcast_heq (γ r₀) q hγr (curveVelocity I γ r₀)
      have h3 : HEq (curveVelocity I γ r₀) (curveVelocity I γ ((-1 : ℝ) * 0 + r₀)) := by
        rw [harg]
      exact (h1.trans h2).trans h3
    have hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
    exact (isMetricCompatible_leviCivitaConnection I).eq_of_alongCurve_eq_zero isPreconnected_univ
      (fun s _ ↦ ((hσ_sm s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ differentiableAt_sectionCoord σ (W i₀)
        ((hW_sm i₀ s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
      (fun s _ ↦ differentiableAt_sectionCoord σ (fun u ↦ -curveVelocity I σ u)
        ((hneg_vel_sm s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _))
      (fun s _ ↦ hW_par i₀ s) (fun s _ ↦ hneg_vel_par s) (mem_univ 0) (mem_univ t) h0_eq
  let V : Fin n → ∀ t, TangentSpace I (σ t) := fun i t ↦ (1 - t / r₀) • W i t
  let G : Fin n → ℝ → ℝ := fun i s ↦
    if i = i₀ then r₀ + s else r₀ / 2 + energy I (exponentialVariation I σ (V i) s) 0 r₀
  let g₁ : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else 0
  let g₂ : Fin n → ℝ := fun i ↦ if i = i₀ then 0 else geodesicIndexForm I σ (V i) (V i) 0 r₀
  have hperp_spec : ∀ i : Fin n, i ≠ i₀ →
      G i 0 = r₀ ∧ HasDerivAt (G i) 0 0 ∧ HasDerivAt (deriv (G i)) (g₂ i) 0 ∧
        g₂ i = (∫ t in (0 : ℝ)..r₀,
          ((1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
            ⟪∇.curvatureTensor (σ t) (W i t) (curveVelocity I σ t)
              (curveVelocity I σ t), W i t⟫_ℝ)) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (G i) s) ∧
        (∀ s : ℝ, dist p (riemannianExp I M q (s • b i)) ≤ G i s) := fun i hi ↦ by
    have hWi_orth : ⟪W i 0, curveVelocity I σ 0⟫_ℝ = 0 := by
      have h := hW_inner i i₀ 0
      rw [ite_eq_right hi, hW0_eq_neg_vel 0, inner_neg_right, neg_eq_zero] at h
      exact h
    have h := perp_variation_dist_upper_curve hr₀ hσ_geo hσ0 hσr hσ_speed
      (hW0 i) (hW_sm i) (hW_par i) (hW_norm i) hWi_orth
    have hGi_eq : G i = fun s ↦ r₀ / 2 + energy I (exponentialVariation I σ (V i) s) 0 r₀ :=
      funext fun s ↦ ite_eq_right hi
    have hg₂_eq : g₂ i = geodesicIndexForm I σ (V i) (V i) 0 r₀ := ite_eq_right hi
    rw [hGi_eq, hg₂_eq]
    exact h
  have hsum_g₂ : ∑ i : Fin n, g₂ i ≤ ((n : ℝ) - 1) / r₀ := by
    let term : Fin n → ℝ → ℝ := fun i t ↦
      (1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
        ⟪∇.curvatureTensor (σ t) (W i t) (curveVelocity I σ t) (curveVelocity I σ t), W i t⟫_ℝ
    have hint_each : ∀ i : Fin n, IntervalIntegrable (term i) volume 0 r₀ := fun i ↦ by
      have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
          (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) (Icc 0 r₀) :=
        (((isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty.of_le
          (by simp)).mono (subset_univ _)).congr fun t _ ↦ by
          rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
      have hW_on := ((hW_sm i).of_le (m := (⊤ : ℕ∞)) (by simp)).contMDiffOn (s := Icc 0 r₀)
      have hc := continuousOn_inner_sectionAlong
        (contMDiffOn_curvatureTensor_sectionAlong ∇ hW_on hvel_on hvel_on).continuousOn
        hW_on.continuousOn
      exact (continuousOn_const.sub ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t / r₀) ^ 2)
        (Icc 0 r₀)).mul hc)).intervalIntegrable_of_Icc hr₀.le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), show g₂ i₀ = 0 from ite_eq_left rfl,
      zero_add]
    have hrew : ∑ i ∈ Finset.univ.erase i₀, g₂ i =
        ∑ i ∈ Finset.univ.erase i₀, ∫ t in (0 : ℝ)..r₀, term i t :=
      Finset.sum_congr rfl fun i hi ↦ (hperp_spec i (Finset.ne_of_mem_erase hi)).2.2.2.1
    rw [hrew, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i]
    have hint_sum : IntervalIntegrable
        (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, term i t) volume 0 r₀ := by
      have hfn : (fun t : ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, term i t) =
          ∑ i ∈ Finset.univ.erase i₀, term i :=
        funext fun t ↦ (Finset.sum_apply t (Finset.univ.erase i₀) term).symm
      rw [hfn]
      exact IntervalIntegrable.sum _ fun i _ ↦ hint_each i
    have hpt : ∀ t ∈ Icc (0 : ℝ) r₀,
        ∑ i ∈ Finset.univ.erase i₀, term i t ≤ ((n : ℝ) - 1) * (1 / r₀) ^ 2 := fun t _ ↦ by
      have hcard_er : ((Finset.univ.erase i₀ : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      have h0_curv : ⟪∇.curvatureTensor (σ t) (W i₀ t) (curveVelocity I σ t)
          (curveVelocity I σ t), W i₀ t⟫_ℝ = 0 := by
        rw [hW0_eq_neg_vel t, map_neg, LinearMap.neg_apply, ∇.curvatureTensor_self]
        simp
      have hsum_curv : ∑ i ∈ Finset.univ.erase i₀,
          ⟪∇.curvatureTensor (σ t) (W i t) (curveVelocity I σ t) (curveVelocity I σ t), W i t⟫_ℝ =
          ∇.ricciTensor (σ t) (curveVelocity I σ t) (curveVelocity I σ t) := by
        have hall := sum_inner_curvatureTensor_eq_ricciTensor_fin hn
          (fun i j ↦ hW_inner i j t) (by rw [TauCeti.finrank_tangentSpace, hdim])
          (curveVelocity I σ t)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), h0_curv, zero_add] at hall
        exact hall
      dsimp only [term]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_er, ← Finset.mul_sum,
        hsum_curv]
      have hnn := mul_nonneg (sq_nonneg (1 - t / r₀)) (hRic (σ t) (curveVelocity I σ t))
      linarith
    calc ∫ t in (0 : ℝ)..r₀, ∑ i ∈ Finset.univ.erase i₀, term i t
        ≤ ∫ _ in (0 : ℝ)..r₀, ((n : ℝ) - 1) * (1 / r₀) ^ 2 :=
          intervalIntegral.integral_mono_on hr₀.le hint_sum intervalIntegrable_const hpt
      _ = ((n : ℝ) - 1) / r₀ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          field_simp [hr₀.ne']
  refine ⟨b, G, g₁, g₂, ite_eq_left rfl, ite_eq_left rfl, fun i hi ↦ ite_eq_right hi, hsum_g₂,
    fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi
    have hGi : G i₀ = fun s ↦ r₀ + s := funext fun s ↦ ite_eq_left rfl
    have hg₁i : g₁ i₀ = 1 := ite_eq_left rfl
    have hg₂i : g₂ i₀ = 0 := ite_eq_left rfl
    rw [hGi, hg₁i, hg₂i]
    have hd1 : HasDerivAt (fun s : ℝ ↦ r₀ + s) 1 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) r₀).fun_add (hasDerivAt_id' 0)
    have hd2 : HasDerivAt (deriv fun s : ℝ ↦ r₀ + s) 0 0 := by
      rw [show deriv (fun s : ℝ ↦ r₀ + s) = fun _ ↦ (1 : ℝ) from funext fun s ↦
        ((hasDerivAt_const s r₀).fun_add (hasDerivAt_id' s)).deriv.trans (zero_add 1)]
      exact hasDerivAt_const 0 1
    have hrad_exp (s : ℝ) : riemannianExp I M q (s • b i₀) = γ (r₀ + s) := by
      rw [hb0]
      dsimp only [v_rad]
      have hflow := maximalGeodesic_add (I := I) (M := M) (p := p) (v := u_dir) (t := r₀)
        (s := s) (hJ ▸ mem_univ r₀) (hJ ▸ mem_univ (r₀ + s))
      rw [hJ, curveVelocityWithin_univ, ← hγ_max] at hflow
      have hcast : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q'),
          riemannianExp I M q (s • (hq' ▸ v : TangentSpace I q)) = maximalGeodesic I M q' v s :=
        fun q' hq' v ↦ by subst hq'; exact riemannianExp_smul q' v s
      rw [hcast (γ r₀) hγr (curveVelocity I γ r₀), ← hflow]
    have hpos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < r₀ + s :=
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ r₀ + s) 0).eventually
        (lt_mem_nhds (show (0 : ℝ) < r₀ + 0 by linarith))
    refine ⟨add_zero r₀, hd1, hd2,
      Eventually.of_forall fun _ ↦ (differentiableAt_const r₀).add differentiableAt_id, ?_⟩
    filter_upwards [hpos_ev] with s hs_pos
    refine ⟨hs_pos, ?_⟩
    rw [hrad_exp s]
    simpa only [γ, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hs_pos.le] using
      dist_riemannianExp_le p ((r₀ + s) • u_dir)
  · obtain ⟨h0, h1, h2, -, hdiff, hdist⟩ := hperp_spec i hi
    have hg₁i : g₁ i = 0 := ite_eq_right hi
    rw [hg₁i]
    have hpos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < G i s :=
      h1.continuousAt.eventually (lt_mem_nhds (by rw [h0]; exact hr₀))
    exact ⟨h0, h1, h2, hdiff, hpos_ev.mono fun s hs ↦ ⟨hs, hdist s⟩⟩

private theorem hasDerivAt_comp_exp_zero {F : M → ℝ} {q : M} (hF : ContMDiff I 𝓘(ℝ) 2 F)
    (w : TangentSpace I q) :
    let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
    HasDerivAt (F ∘ η) ⟪mgradient I F q, w⟫_ℝ 0 ∧
      HasDerivAt (deriv (F ∘ η)) (hessian I F q w w) 0 ∧
      Differentiable ℝ (F ∘ η) := by
  dsimp only
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η :=
    isGeodesicCurve_exp_smul_of_eq_univ (expDomain_eq_univ_of_completeSpace (I := I) q) w
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I q) = w := by
    have hcast : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q') (w' : TangentSpace I q),
        HEq u' w' → (hq' ▸ u' : TangentSpace I q) = w' :=
      fun q' hq' u' w' h ↦ by subst hq'; exact eq_of_heq h
    exact hcast (η 0) hη0 (curveVelocity I η 0) w
      (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w))
  have hdiff : Differentiable ℝ (F ∘ η) :=
    (contMDiff_iff_contDiff.mp (hF.comp (hη_geo.contMDiff_infty.of_le (by simp)))).differentiable
      (by decide)
  have hU₂ := hasDerivAt_deriv_comp_geodesic_eq_hessian (hF q) hη_geo hη0
  rw [hη_vel0] at hU₂
  have hU₁ : HasDerivAt (F ∘ η) ⟪mgradient I F q, w⟫_ℝ 0 := by
    have h := hasDerivAt_comp_curve ((hF (η 0)).mdifferentiableAt two_ne_zero)
      (hasMFDerivAt_curveVelocity ((hη_geo.contMDiff_infty 0).mdifferentiableAt (by simp)))
    have heq : mvfderiv I F (η 0) (curveVelocity I η 0) = ⟪mgradient I F q, w⟫_ℝ := by
      rw [← hη_vel0]
      have hcast : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q'),
          mvfderiv I F q' u' = ⟪mgradient I F q, (hq' ▸ u' : TangentSpace I q)⟫_ℝ := by
        intro q' hq' u'; subst hq'; exact (inner_mgradient u').symm
      exact hcast (η 0) hη0 (curveVelocity I η 0)
    rwa [heq] at h
  exact ⟨hU₁, hU₂, hdiff⟩

private theorem cutoff_dir_first_and_hessian_bound
    {p q : M} {R : ℝ} {F : M → ℝ} (hF_sm : ContMDiff I 𝓘(ℝ) 2 F)
    (hF_nn : ∀ x ∈ closedBall p R, 0 ≤ F x) (hr_lt : dist p q < R)
    (hq_max : IsMaxOn (fun x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 * F x) (closedBall p R) q)
    (w : TangentSpace I q) {G : ℝ → ℝ} {g₁ g₂ : ℝ}
    (hG₀ : G 0 = dist p q) (hG₁ : HasDerivAt G g₁ 0) (hG₂ : HasDerivAt (deriv G) g₂ 0)
    (hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s)
    (hG_dist : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M q (s • w)) ^ 2 ≤ G s ^ 2) :
    let r₀ := dist p q
    let s₀ := R ^ 2 - r₀ ^ 2
    s₀ * ⟪mgradient I F q, w⟫_ℝ = 4 * r₀ * g₁ * F q ∧
      s₀ ^ 2 * hessian I F q w w ≤
        (24 * r₀ ^ 2 * g₁ ^ 2 + 4 * s₀ * (g₁ ^ 2 + r₀ * g₂)) * F q := by
  dsimp only
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η :=
    isGeodesicCurve_exp_smul_of_eq_univ (expDomain_eq_univ_of_completeSpace (I := I) q) w
  have hη0 : η 0 = q := by simp [η]
  obtain ⟨hU₁, hU₂, hdiff⟩ := hasDerivAt_comp_exp_zero hF_sm w
  have hs₀ : 0 < R ^ 2 - dist p q ^ 2 := by nlinarith [@dist_nonneg _ _ p q]
  have hη_ball : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ closedBall p R :=
    Filter.Eventually.mono (hη_geo.contMDiff_infty.continuous.continuousAt.preimage_mem_nhds
      (by rw [hη0]; exact isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_comm] using hr_lt)))
      fun _ hs ↦ ball_subset_closedBall hs
  have hG_lt : ∀ᶠ s in 𝓝 (0 : ℝ), G s ^ 2 ≤ R ^ 2 :=
    ((hG₁.continuousAt.pow 2).eventually
      (gt_mem_nhds (show G 0 ^ 2 < R ^ 2 by rw [hG₀]; nlinarith [@dist_nonneg _ _ p q]))).mono
      fun _ hs ↦ hs.le
  have hmax : ∀ᶠ s in 𝓝 (0 : ℝ),
      (R ^ 2 - G s ^ 2) ^ 2 * (F ∘ η) s ≤ (R ^ 2 - dist p q ^ 2) ^ 2 * (F ∘ η) 0 := by
    filter_upwards [hη_ball, hG_lt, hG_dist] with s hs_ball hs_lt hs_dist
    have hle_max : (R ^ 2 - dist p (η s) ^ 2) ^ 2 * F (η s) ≤
        (R ^ 2 - dist p q ^ 2) ^ 2 * F q := hq_max hs_ball
    have hsq_le : (R ^ 2 - G s ^ 2) ^ 2 ≤ (R ^ 2 - dist p (η s) ^ 2) ^ 2 := by nlinarith
    have hFs_nn : 0 ≤ F (η s) := hF_nn (η s) hs_ball
    simpa only [Function.comp_apply, hη0] using
      (mul_le_mul_of_nonneg_right hsq_le hFs_nn).trans hle_max
  simpa only [Function.comp_apply, hη0, zero_smul, riemannianExp_zero] using
    one_dim_cutoff_prod_first_and_second_deriv hs₀ hU₁ hU₂ hG₀ hG₁ hG₂
      (Eventually.of_forall hdiff) hG_diff hmax

/-- **Geodesic-ball cutoff gradient and Laplace–Beltrami maximum inequality**:
on a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ 0`, let `p : M`,
`0 < R`, and `F : M → ℝ` be `C²` and nonnegative on `closedBall p R`. If `q ∈ closedBall p R`
maximizes `x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 * F x` on `closedBall p R` with strictly positive value
`0 < (R ^ 2 - dist p q ^ 2) ^ 2 * F q`, then for `r₀ := dist p q` and `s₀ := R ^ 2 - r₀ ^ 2`:
`‖mgradient I F q‖ ≤ 4 * r₀ * F q / s₀` and
`s₀ ^ 2 * laplaceBeltrami I F q ≤ (24 * r₀ ^ 2 + 4 * n * s₀) * F q`. -/
theorem cutoff_ball_max_mgradient_and_laplaceBeltrami_le {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {p : M} {R : ℝ} (hR : 0 < R) {F : M → ℝ} (hF_sm : ContMDiff I 𝓘(ℝ) 2 F)
    (hF_nn : ∀ x ∈ Metric.closedBall p R, 0 ≤ F x)
    {q : M} (hq_mem : q ∈ Metric.closedBall p R)
    (hq_max : IsMaxOn (fun x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 * F x) (Metric.closedBall p R) q)
    (hq_pos : 0 < (R ^ 2 - dist p q ^ 2) ^ 2 * F q) :
    let r₀ := dist p q
    let s₀ := R ^ 2 - r₀ ^ 2
    ‖mgradient I F q‖ ≤ 4 * r₀ * F q / s₀ ∧
      s₀ ^ 2 * laplaceBeltrami I F q ≤ (24 * r₀ ^ 2 + 4 * (n : ℝ) * s₀) * F q := by
  dsimp only
  let r₀ := dist p q
  let s₀ := R ^ 2 - r₀ ^ 2
  have hr₀_le : r₀ ≤ R := by simpa only [r₀, mem_closedBall, dist_comm] using hq_mem
  have hs₀_nn : 0 ≤ s₀ := by dsimp only [s₀]; nlinarith [@dist_nonneg _ _ p q]
  have hFq_nn : 0 ≤ F q := hF_nn q hq_mem
  have hFq_pos : 0 < F q := by
    by_contra hle
    have h0 : F q = 0 := le_antisymm (not_lt.mp hle) hFq_nn
    rw [h0, mul_zero] at hq_pos
    exact lt_irrefl 0 hq_pos
  have hs₀_pos : 0 < s₀ := by
    by_contra hle
    have h0 : s₀ = 0 := le_antisymm (not_lt.mp hle) hs₀_nn
    change 0 < s₀ ^ 2 * F q at hq_pos
    rw [h0, zero_pow two_ne_zero, zero_mul] at hq_pos
    exact lt_irrefl 0 hq_pos
  have hr_lt : dist p q < R := by
    by_contra hge
    have heq : r₀ = R := le_antisymm hr₀_le (not_lt.mp hge)
    dsimp only [s₀] at hs₀_pos
    rw [heq, sub_self] at hs₀_pos
    exact lt_irrefl 0 hs₀_pos
  have hfint : Module.finrank ℝ (TangentSpace I q) = n := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  by_cases hpq : p = q
  · have hr₀0 : r₀ = 0 := by dsimp only [r₀]; rw [hpq, dist_self]
    let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I q) :=
      (stdOrthonormalBasis ℝ (TangentSpace I q)).reindex (finCongr hfint)
    have hb_each : ∀ i : Fin n,
        ⟪mgradient I F q, b i⟫_ℝ = 0 ∧ s₀ ^ 2 * hessian I F q (b i) (b i) ≤ 4 * s₀ * F q :=
      fun i ↦ by
        have hd2 : HasDerivAt (deriv (fun s : ℝ ↦ s)) 0 0 := by
          rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id]
          exact hasDerivAt_const 0 1
        have hdist : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M q (s • b i)) ^ 2 ≤ s ^ 2 :=
          Eventually.of_forall fun s ↦ by
            have hd : dist p (riemannianExp I M q (s • b i)) ≤ |s| := by
              rw [hpq]
              simpa only [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs] using
                dist_riemannianExp_le q (s • b i)
            nlinarith [@dist_nonneg _ _ p (riemannianExp I M q (s • b i)), sq_abs s]
        obtain ⟨h1, h2⟩ := cutoff_dir_first_and_hessian_bound hF_sm hF_nn hr_lt hq_max (b i)
          hr₀0.symm (hasDerivAt_id' 0) hd2 (Eventually.of_forall fun _ ↦ differentiableAt_id) hdist
        change s₀ * ⟪mgradient I F q, b i⟫_ℝ = 4 * r₀ * 1 * F q at h1
        change s₀ ^ 2 * hessian I F q (b i) (b i) ≤
          (24 * r₀ ^ 2 * 1 ^ 2 + 4 * s₀ * (1 ^ 2 + r₀ * 0)) * F q at h2
        rw [hr₀0] at h1 h2
        refine ⟨?_, by linarith⟩
        have hz : s₀ * ⟪mgradient I F q, b i⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hz).resolve_left hs₀_pos.ne'
    have hgrad_sq : ‖mgradient I F q‖ ^ 2 = 0 := by
      rw [← b.sum_sq_inner_right (mgradient I F q)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_comm, (hb_each i).1, zero_pow two_ne_zero]
    have hgrad0 : ‖mgradient I F q‖ = 0 := sq_eq_zero_iff.mp hgrad_sq
    refine ⟨by rw [hgrad0]; positivity, ?_⟩
    rw [laplaceBeltrami_eq_sum_hessian I F q b, Finset.mul_sum]
    calc ∑ i : Fin n, s₀ ^ 2 * hessian I F q (b i) (b i)
        ≤ ∑ _ : Fin n, 4 * s₀ * F q := Finset.sum_le_sum fun i _ ↦ (hb_each i).2
      _ = (24 * r₀ ^ 2 + 4 * (n : ℝ) * s₀) * F q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr₀0]
          ring
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hr₀_pos : 0 < r₀ := dist_pos.mpr hpq
    obtain ⟨b, G, g₁, g₂, hg₁0, hg₂0, hg₁_ne, hsum_g₂, hG_all⟩ :=
      exists_orthonormalBasis_dist_upper_curves_of_ricciNonneg hdim hn hRic hpq
    have hdir : ∀ i : Fin n,
        s₀ * ⟪mgradient I F q, b i⟫_ℝ = 4 * r₀ * g₁ i * F q ∧
          s₀ ^ 2 * hessian I F q (b i) (b i) ≤
            (24 * r₀ ^ 2 * g₁ i ^ 2 + 4 * s₀ * (g₁ i ^ 2 + r₀ * g₂ i)) * F q := fun i ↦ by
      obtain ⟨hGi0, hGi1, hGi2, hGi_diff, hGi_ev⟩ := hG_all i
      exact cutoff_dir_first_and_hessian_bound hF_sm hF_nn hr_lt hq_max (b i) hGi0 hGi1 hGi2
        hGi_diff (hGi_ev.mono fun s hs ↦ by
          nlinarith [hs.1, hs.2, @dist_nonneg _ _ p (riemannianExp I M q (s • b i))])
    have hsum_g₁_sq : ∑ i : Fin n, g₁ i ^ 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hg₁0, one_pow,
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hg₁_ne i (Finset.ne_of_mem_erase hi), zero_pow two_ne_zero],
        add_zero]
    have hgrad_le : ‖mgradient I F q‖ ≤ 4 * r₀ * F q / s₀ := by
      have hsq : (s₀ * ‖mgradient I F q‖) ^ 2 = (4 * r₀ * F q) ^ 2 := by
        rw [mul_pow, ← b.sum_sq_inner_right (mgradient I F q), Finset.mul_sum]
        calc ∑ i : Fin n, s₀ ^ 2 * ⟪b i, mgradient I F q⟫_ℝ ^ 2
            = ∑ i : Fin n, (4 * r₀ * F q) ^ 2 * g₁ i ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by
                have h1 := (hdir i).1
                calc s₀ ^ 2 * ⟪b i, mgradient I F q⟫_ℝ ^ 2
                    = (s₀ * ⟪mgradient I F q, b i⟫_ℝ) ^ 2 := by rw [real_inner_comm]; ring
                  _ = (4 * r₀ * g₁ i * F q) ^ 2 := by rw [h1]
                  _ = (4 * r₀ * F q) ^ 2 * g₁ i ^ 2 := by ring
          _ = (4 * r₀ * F q) ^ 2 := by rw [← Finset.mul_sum, hsum_g₁_sq, mul_one]
      have heq : s₀ * ‖mgradient I F q‖ = 4 * r₀ * F q :=
        (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      rw [le_div_iff₀ hs₀_pos]
      linarith
    refine ⟨hgrad_le, ?_⟩
    rw [laplaceBeltrami_eq_sum_hessian I F q b, Finset.mul_sum]
    have hsum_hess : ∑ i : Fin n, s₀ ^ 2 * hessian I F q (b i) (b i) ≤
        (24 * r₀ ^ 2 * (∑ i : Fin n, g₁ i ^ 2) +
          4 * s₀ * ((∑ i : Fin n, g₁ i ^ 2) + r₀ * ∑ i : Fin n, g₂ i)) * F q := by
      calc ∑ i : Fin n, s₀ ^ 2 * hessian I F q (b i) (b i)
          ≤ ∑ i : Fin n, (24 * r₀ ^ 2 * g₁ i ^ 2 + 4 * s₀ * (g₁ i ^ 2 + r₀ * g₂ i)) * F q :=
            Finset.sum_le_sum fun i _ ↦ (hdir i).2
        _ = (24 * r₀ ^ 2 * (∑ i : Fin n, g₁ i ^ 2) +
              4 * s₀ * ((∑ i : Fin n, g₁ i ^ 2) + r₀ * ∑ i : Fin n, g₂ i)) * F q := by
            simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_g₁_sq] at hsum_hess
    have hrg₂ : r₀ * ∑ i : Fin n, g₂ i ≤ (n : ℝ) - 1 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_g₂ hr₀_pos.le
      rwa [mul_div_cancel₀ _ hr₀_pos.ne'] at h1
    nlinarith [hs₀_pos, hFq_pos]

/-! ### 2. Exterior `r^{2 - n}` Green Lower Barrier -/

/-- **Exterior `r^{2 - n}` Green lower barrier under `Ric ≥ 0`**:
on a complete noncompact boundaryless smooth Riemannian `n`-manifold (`3 ≤ n`) with `Ric ≥ 0`,
let `u : M → ℝ` be `C²`, strictly positive (`0 < u x`), strictly superharmonic
(`laplaceBeltrami I u x < 0`), and tend to `0` along `cocompact M`. Then for every basepoint
`o : M`, there exists `C > 0` such that `C * dist o x ^ (2 - n) ≤ u x` for all
`x ∉ Metric.ball o 1`. -/
theorem exists_rpow_two_sub_finrank_le_of_laplaceBeltrami_neg [NoncompactSpace M] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 3 ≤ n)
    (hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu_sm : ContMDiff I 𝓘(ℝ) 2 u) (hu_pos : ∀ x : M, 0 < u x)
    (hu_super : ∀ x : M, laplaceBeltrami I u x < 0)
    (hu_zero : Tendsto u (cocompact M) (𝓝 0)) (o : M) :
    ∃ C > 0, ∀ x : M, x ∉ Metric.ball o 1 → C * dist o x ^ (2 - (n : ℝ)) ≤ u x := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  obtain ⟨x_min, _, hmin_ball⟩ := (isCompact_closedBall o 1).exists_isMinOn
    ⟨o, mem_closedBall_self zero_le_one⟩ hu_sm.continuous.continuousOn
  let C : ℝ := u x_min
  have hC_pos : 0 < C := hu_pos x_min
  refine ⟨C, hC_pos, fun x hx_not_ball ↦ ?_⟩
  have hx_ge1 : 1 ≤ dist o x := by
    simpa only [mem_ball, dist_comm, not_lt] using hx_not_ball
  rcases hx_ge1.eq_or_lt with hx_eq1 | hx_gt1
  · have hx_cb : x ∈ closedBall o 1 := by
      rw [mem_closedBall, dist_comm, ← hx_eq1]
    rw [← hx_eq1, Real.one_rpow, mul_one]
    exact hmin_ball hx_cb
  by_contra! hlt
  let α : ℝ := 2 - (n : ℝ)
  have hα_neg : α < 0 := by
    dsimp only [α]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let Φ : M → ℝ := fun z ↦ C * dist o z ^ α - u z
  let ε : ℝ := Φ x / 2
  have hΦx_pos : 0 < Φ x := sub_pos.mpr hlt
  have hε_pos : 0 < ε := half_pos hΦx_pos
  have hΦ_tend : Tendsto Φ (cocompact M) (𝓝 0) := by
    have hdist_top : Tendsto (fun z : M ↦ dist o z) (cocompact M) atTop :=
      tendsto_dist_left_cocompact_atTop o
    have hrpow_zero : Tendsto (fun z : M ↦ C * dist o z ^ α) (cocompact M) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ (-(-α))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (neg_pos.mpr hα_neg)
      rw [neg_neg] at h1
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_const_nhds (x := C)).mul (h1.comp hdist_top)
    simpa only [Φ, sub_zero] using hrpow_zero.sub hu_zero
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp (hΦ_tend.eventually (gt_mem_nhds hε_pos))
  obtain ⟨R₀, hK_ball⟩ := hK_comp.isBounded.subset_ball o
  let B_rad : ℝ := max R₀ (dist o x + 1)
  have hnot_univ : closedBall o B_rad ≠ univ := fun huniv ↦
    NoncompactSpace.noncompact_univ (huniv ▸ isCompact_closedBall o B_rad)
  obtain ⟨y_far, hy_far⟩ := nonempty_compl.mpr hnot_univ
  let R : ℝ := dist o y_far
  have hR_gt_B : B_rad < R := by
    simpa only [R, mem_compl_iff, mem_closedBall, dist_comm, not_le] using hy_far
  have hx_lt_R : dist o x < R := by
    have : dist o x + 1 ≤ B_rad := le_max_right _ _
    linarith
  have hR₀_lt_R : R₀ < R := lt_of_le_of_lt (le_max_left _ _) hR_gt_B
  let A : Set M := closedBall o R \ ball o 1
  have hA_comp : IsCompact A := (isCompact_closedBall o R).diff isOpen_ball
  have hx_mem_A : x ∈ A := ⟨by rw [mem_closedBall, dist_comm]; exact hx_lt_R.le, hx_not_ball⟩
  have hΦ_cont_A : ContinuousOn Φ A := by
    refine ((continuousOn_const.mul ?_).sub hu_sm.continuous.continuousOn)
    refine ContinuousOn.rpow (continuous_const.dist continuous_id).continuousOn continuousOn_const
      fun z hz ↦ Or.inl ?_
    have hz1 : 1 ≤ dist o z := by simpa only [mem_ball, dist_comm, not_lt] using hz.2
    linarith
  obtain ⟨q, hq_A, hq_max⟩ := hA_comp.exists_isMaxOn ⟨x, hx_mem_A⟩ hΦ_cont_A
  have hΦq_ge : Φ x ≤ Φ q := hq_max hx_mem_A
  have hq_ge1 : 1 ≤ dist o q := by simpa only [mem_ball, dist_comm, not_lt] using hq_A.2
  have hq_leR : dist o q ≤ R := by simpa only [mem_closedBall, dist_comm] using hq_A.1
  have hq_gt1 : 1 < dist o q := by
    rcases hq_ge1.eq_or_lt with hq1 | hgt
    · have hq_cb : q ∈ closedBall o 1 := by rw [mem_closedBall, dist_comm, ← hq1]
      have hmin_q : C ≤ u q := hmin_ball hq_cb
      have hΦq_nonpos : Φ q ≤ 0 := by
        dsimp only [Φ]
        rw [← hq1, Real.one_rpow, mul_one]
        linarith
      linarith
    · exact hgt
  have hq_ltR : dist o q < R := by
    rcases hq_leR.eq_or_lt with hqR | hltR
    · have hq_not_K : q ∉ K := fun hqK ↦ by
        have hlt_R₀ : dist o q < R₀ := by simpa only [mem_ball, dist_comm] using hK_ball hqK
        linarith
      have hΦq_lt : Φ q < ε := hK_sub hq_not_K
      dsimp only [ε] at hΦq_lt
      linarith
    · exact hltR
  have hA_nhds : A ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds
      ⟨by rwa [mem_ball, dist_comm], by rw [mem_closedBall, dist_comm]; exact not_le.mpr hq_gt1⟩)
    (fun z hz ↦ ⟨ball_subset_closedBall hz.1, fun hzb ↦ hz.2 (ball_subset_closedBall hzb)⟩)
  have hq_locmax : IsLocalMax Φ q := hq_max.isLocalMax hA_nhds
  let r₀ : ℝ := dist o q
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hq_gt1
  have hoq : o ≠ q := dist_pos.mp hr₀_pos
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨b, G, g₁, g₂, hg₁0, _, hg₁_ne, hsum_g₂, hG_all⟩ :=
    exists_orthonormalBasis_dist_upper_curves_of_ricciNonneg hdim (by omega) hRic hoq
  have hdir : ∀ i : Fin n,
      C * α * (α - 1) * r₀ ^ (α - 2) * g₁ i ^ 2 + C * α * r₀ ^ (α - 1) * g₂ i ≤
        hessian I u q (b i) (b i) := fun i ↦ by
    obtain ⟨hGi0, hGi1, hGi2, hGi_diff, hGi_ev⟩ := hG_all i
    let η : ℝ → M := fun s ↦ riemannianExp I M q (s • b i)
    have hη_geo : IsGeodesicCurve I η :=
      isGeodesicCurve_exp_smul_of_eq_univ (expDomain_eq_univ_of_completeSpace (I := I) q) (b i)
    have hη0 : η 0 = q := by simp [η]
    obtain ⟨hU₁, hU₂, hdiff⟩ := hasDerivAt_comp_exp_zero hu_sm (b i)
    have hη_pos_dist : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < dist o (η s) :=
      ((continuous_const.dist hη_geo.contMDiff_infty.continuous).continuousAt).eventually
        (lt_mem_nhds (by dsimp only; rw [hη0]; exact hr₀_pos))
    have hη_loc : ∀ᶠ s in 𝓝 (0 : ℝ), Φ (η s) ≤ Φ q :=
      hη_geo.contMDiff_infty.continuous.continuousAt.eventually (by rwa [hη0])
    have hmax_s : ∀ᶠ s in 𝓝 (0 : ℝ), C * G i s ^ α - (u ∘ η) s ≤ C * r₀ ^ α - (u ∘ η) 0 := by
      filter_upwards [hGi_ev, hη_pos_dist, hη_loc] with s ⟨hGs_pos, hGs_le⟩ hd_pos hΦ_le
      have hrpow_le : G i s ^ α ≤ dist o (η s) ^ α :=
        Real.rpow_le_rpow_of_nonpos hd_pos hGs_le hα_neg.le
      have hC_le : C * G i s ^ α ≤ C * dist o (η s) ^ α :=
        mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      dsimp only [Function.comp_apply, Φ] at hΦ_le ⊢
      rw [hη0]
      linarith
    exact one_dim_rpow_sub_localMax_second_deriv hr₀_pos hU₁ hU₂ hGi0 hGi1 hGi2
      (Eventually.of_forall hdiff) hGi_diff (hGi_ev.mono fun _ h ↦ h.1) hmax_s
  have hsum_g₁_sq : ∑ i : Fin n, g₁ i ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hg₁0, one_pow,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hg₁_ne i (Finset.ne_of_mem_erase hi), zero_pow two_ne_zero],
      add_zero]
  have hsum_hess :
      ∑ i : Fin n, (C * α * (α - 1) * r₀ ^ (α - 2) * g₁ i ^ 2 + C * α * r₀ ^ (α - 1) * g₂ i) ≤
        ∑ i : Fin n, hessian I u q (b i) (b i) :=
    Finset.sum_le_sum fun i _ ↦ hdir i
  rw [← laplaceBeltrami_eq_sum_hessian I u q b, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hsum_g₁_sq, mul_one] at hsum_hess
  have hcoef_neg : C * α * r₀ ^ (α - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC_pos.le hα_neg.le)
      (Real.rpow_nonneg hr₀_pos.le _)
  have hg₂_mul : C * α * r₀ ^ (α - 1) * (((n : ℝ) - 1) / r₀) ≤
      C * α * r₀ ^ (α - 1) * ∑ i : Fin n, g₂ i :=
    mul_le_mul_of_nonpos_left hsum_g₂ hcoef_neg
  have hcancel : C * α * (α - 1) * r₀ ^ (α - 2) +
      C * α * r₀ ^ (α - 1) * (((n : ℝ) - 1) / r₀) = 0 := by
    have hrpow_split : r₀ ^ (α - 1) = r₀ ^ (α - 2) * r₀ := by
      rw [← Real.rpow_add_one hr₀_pos.ne']
      congr 1; ring
    rw [hrpow_split]
    have hmul : C * α * (r₀ ^ (α - 2) * r₀) * (((n : ℝ) - 1) / r₀) =
        C * α * r₀ ^ (α - 2) * ((n : ℝ) - 1) := by
      field_simp [hr₀_pos.ne']
    rw [hmul]
    dsimp only [α]
    ring
  have hlap_nn : 0 ≤ laplaceBeltrami I u q := by linarith
  exact (hu_super q).not_ge hlap_nn

end BarrierManifold

/-! ### 3. Concrete Euclidean Talenti Witness -/

section ComparisonWitness

/-- **Concrete Euclidean positive witness for the exterior `r^{2 - n}` Green barrier**:
for `3 ≤ n`, the smooth positive Talenti bubble `u(x) = (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) - 2) / 2)` on
`EuclideanSpace ℝ (Fin n)` satisfies `laplaceBeltrami 𝓘(ℝ, _) u x < 0` everywhere and tends to `0`
along `cocompact`, hence satisfies the conclusion of
`exists_rpow_two_sub_finrank_le_of_laplaceBeltrami_neg` at `o = 0`. -/
theorem exists_rpow_two_sub_finrank_le_talenti_euclideanSpace {n : ℕ} (hn : 3 ≤ n) :
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-((n : ℝ) - 2) / 2)
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
      C * dist (0 : EuclideanSpace ℝ (Fin n)) x ^ (2 - (n : ℝ)) ≤ u x := by
  let E := EuclideanSpace ℝ (Fin n)
  let p : ℝ := -((n : ℝ) - 2) / 2
  let u : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ p
  have hRic : ∀ (x : E) (v : TangentSpace 𝓘(ℝ, E) x),
      0 ≤ (leviCivitaConnection 𝓘(ℝ, E) E).ricciTensor x v v := fun x v ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space]
    simp
  have hu_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u := by
    have hbase : ContDiff ℝ 2 (fun x : E ↦ 1 + ‖x‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ (E := E) (n := 2))
    have hcomp : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun x ↦ by
      change ContDiffAt ℝ 2 ((fun t : ℝ ↦ t ^ p) ∘ fun y : E ↦ 1 + ‖y‖ ^ 2) x
      exact (Real.contDiffAt_rpow_const_of_ne (x := 1 + ‖x‖ ^ 2) (p := p) (n := (2 : ℕ))
        (by positivity)).comp x hbase.contDiffAt
    exact hcomp.contMDiff
  have hu_pos : ∀ x : E, 0 < u x := fun x ↦ Real.rpow_pos_of_pos (by positivity) _
  have hu_zero : Tendsto u (cocompact E) (𝓝 0) := by
    have hnorm : Tendsto (fun x : E ↦ ‖x‖) (cocompact E) atTop := by
      have hdist := tendsto_dist_left_cocompact_atTop (0 : E)
      exact hdist.congr fun x ↦ by simp
    have h1 : Tendsto (fun x : E ↦ 1 + ‖x‖ ^ 2) (cocompact E) atTop :=
      tendsto_const_nhds.add_atTop ((tendsto_pow_atTop two_ne_zero).comp hnorm)
    have h2 : Tendsto (fun r : ℝ ↦ r ^ p) atTop (𝓝 0) := by
      have hexp : 0 < ((n : ℝ) - 2) / 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      simpa only [p, neg_div] using tendsto_rpow_neg_atTop hexp
    exact h2.comp h1
  have hu_super : ∀ x : E, laplaceBeltrami 𝓘(ℝ, E) u x < 0 := by
    intro x
    let g : E → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
    have hg_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 g :=
      (contDiff_const.add (contDiff_norm_sq ℝ (E := E) (n := 2))).contMDiff
    let h : ℝ → ℝ := fun t ↦ t ^ p
    have hh_c2 : ContDiffOn ℝ 2 h (Ioi (0 : ℝ)) := fun t ht ↦
      (Real.contDiffAt_rpow_const_of_ne (x := t) (p := p) (n := (2 : ℕ))
        (mem_Ioi.mp ht).ne').contDiffWithinAt
    have hcomp := laplaceBeltrami_comp 𝓘(ℝ, E) isOpen_Ioi hh_c2 hg_sm
      (fun y ↦ mem_Ioi.mpr (by positivity)) x
    have hgx_pos : 0 < g x := by positivity
    have hd1 : deriv h (g x) = p * (g x) ^ (p - 1) := by
      have h1 := Real.hasDerivAt_rpow_const (x := g x) (p := p) (Or.inl hgx_pos.ne')
      simpa only [h, mul_comm] using h1.deriv
    have hd2_ev : deriv h =ᶠ[𝓝 (g x)] fun t ↦ p * t ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgx_pos] with t ht
      have h1 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl (mem_Ioi.mp ht).ne')
      simpa only [h, mul_comm] using h1.deriv
    have hd2 : deriv (deriv h) (g x) = p * (p - 1) * (g x) ^ (p - 2) := by
      have h1 := (Real.hasDerivAt_rpow_const (x := g x) (p := p - 1)
        (Or.inl hgx_pos.ne')).const_mul p
      rw [hd2_ev.deriv_eq, h1.deriv]
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    have hlap_g : laplaceBeltrami 𝓘(ℝ, E) g x = 2 * (n : ℝ) := by
      have hadd := laplaceBeltrami_add 𝓘(ℝ, E) (contMDiff_const (c := (1 : ℝ)))
        (contDiff_norm_sq ℝ (E := E) (n := 2)).contMDiff x
      rw [laplaceBeltrami_const, zero_add, laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
        at hadd
      exact hadd
    have hgrad_g : ‖mgradient 𝓘(ℝ, E) g x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hgr : mgradient 𝓘(ℝ, E) g x = (2 : ℕ) • x := by
        have h1 := mgradient_add (I := 𝓘(ℝ, E))
          ((contMDiff_const (n := 1) (c := (1 : ℝ))).mdifferentiable one_ne_zero)
          ((contDiff_norm_sq ℝ (E := E) (n := 2)).contMDiff.mdifferentiable two_ne_zero)
        have h2 := congrFun h1 x
        change mgradient 𝓘(ℝ, E) g x =
          mgradient 𝓘(ℝ, E) (fun _ : E ↦ (1 : ℝ)) x +
            mgradient 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x at h2
        rw [h2, mgradient_const, Pi.zero_apply, zero_add]
        exact mgradient_norm_sq_model_space x
      have hnrm : ‖mgradient 𝓘(ℝ, E) g x‖ = ‖NormedSpace.fromTangentSpace x
          (mgradient 𝓘(ℝ, E) g x)‖ := norm_tangentSpace_vectorSpace
      rw [hnrm, hgr]
      change ‖(2 : ℕ) • x‖ ^ 2 = 4 * ‖x‖ ^ 2
      rw [show (2 : ℕ) • x = (2 : ℝ) • x by rw [two_smul, two_smul], norm_smul,
        Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    change laplaceBeltrami 𝓘(ℝ, E) (h ∘ g) x < 0
    rw [hcomp, hd1, hd2, hlap_g, hgrad_g]
    have hsplit : g x ^ (p - 1) = g x ^ (p - 2) * g x := by
      rw [← Real.rpow_add_one hgx_pos.ne']
      congr 1; ring
    rw [hsplit]
    have hpow_pos : 0 < g x ^ (p - 2) := Real.rpow_pos_of_pos hgx_pos _
    have hcalc : p * (g x ^ (p - 2) * g x) * (2 * (n : ℝ)) +
        p * (p - 1) * g x ^ (p - 2) * (4 * ‖x‖ ^ 2) =
        -((n : ℝ) * ((n : ℝ) - 2)) * g x ^ (p - 2) := by
      dsimp only [g, p]
      ring
    rw [hcalc]
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum_pos : 0 < (n : ℝ) * ((n : ℝ) - 2) := by nlinarith
    have hneg_pos : 0 < (n : ℝ) * ((n : ℝ) - 2) * g x ^ (p - 2) := mul_pos hnum_pos hpow_pos
    linarith
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  have _ : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  exact exists_rpow_two_sub_finrank_le_of_laplaceBeltrami_neg (I := 𝓘(ℝ, E))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) hn hRic hu_sm hu_pos hu_super hu_zero 0

end ComparisonWitness

end TauCeti.Manifold
