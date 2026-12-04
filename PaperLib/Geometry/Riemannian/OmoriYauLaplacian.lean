/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.OmoriYauBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Omori–Yau Laplace–Beltrami Maximum Principle under Ricci Curvature Bounds

This module establishes the cut-locus-free Omori–Yau maximum principle for the Laplace–Beltrami
operator `Δ = div ∘ grad` on complete boundaryless Riemannian manifolds under radial and uniform
Ricci curvature lower bounds, together with concrete positive and non-completeness sharpness
witnesses under standard Lean axioms.

## Main declarations

* `RiemannianGeometry.exists_omoriYau_laplaceBeltrami_point_of_radialRicci_ge`:
  pointwise Omori–Yau Laplace–Beltrami principle under radial Ricci decay `Ric(γ', γ') ≥ -B² G`.
* `RiemannianGeometry.exists_omoriYau_laplaceBeltrami_point_of_ricci_ge`:
  pointwise Omori–Yau Laplace–Beltrami principle under uniform Ricci lower bound `Ric ≥ -K g`.
* `RiemannianGeometry.exists_omoriYau_laplaceBeltrami_point_of_ricci_nonneg`:
  specialization to nonnegative Ricci curvature.
* `RiemannianGeometry.exists_omoriYau_laplaceBeltrami_sequence_of_ricci_ge`:
  sequence form under a uniform Ricci lower bound.
* `RiemannianGeometry.exists_omoriYau_laplaceBeltrami_sequence_euclideanSpace_two`:
  positive witness on `EuclideanSpace ℝ (Fin 2)` for `u(x) = -(1 + ‖x‖²)⁻¹`.
* `RiemannianGeometry.not_exists_omoriYau_laplaceBeltrami_point_Ioo`:
  sharpness witness on `(0, 1) ⊂ ℝ` showing completeness cannot be omitted even when `Ric = 0`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

namespace RiemannianGeometry

/-! ### 1. Pointwise Laplace–Beltrami chain rule and PRS transform bounds -/

section PointwiseLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise chain rule for the Laplace–Beltrami operator requiring only `C²` regularity at the
target point `q`. -/
private theorem laplaceBeltrami_comp_at {h : ℝ → ℝ} {f : M → ℝ} {q : M}
    (hh : ContDiffAt ℝ 2 h (f q)) (hf : ContMDiffAt I 𝓘(ℝ) 2 f q) :
    laplaceBeltrami I (h ∘ f) q =
      deriv h (f q) * laplaceBeltrami I f q +
        deriv (deriv h) (f q) * ‖mgradient I f q‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  rw [laplaceBeltrami_eq_sum_hessian I (h ∘ f) q b, laplaceBeltrami_eq_sum_hessian I f q b]
  have hsum : ∀ i, hessian I (h ∘ f) q (b i) (b i) =
      deriv h (f q) * hessian I f q (b i) (b i) +
        deriv (deriv h) (f q) *
          (inner ℝ (mgradient I f q) (b i) * inner ℝ (b i) (mgradient I f q)) := fun i ↦ by
    rw [hessian_comp hh hf (b i) (b i), ← inner_mgradient (I := I) (f := f) (b i),
      real_inner_comm (mgradient I f q) (b i)]
    ring
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner,
    real_inner_self_eq_norm_sq]

private theorem contDiffAt_prsExpTransform {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G)
    {t : ℝ} (ht : 0 < t) :
    let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
    ContDiffAt ℝ 2 Φ t ∧
      deriv Φ t = Φ t / Real.sqrt (G t) ∧
      deriv (deriv Φ) t =
        Φ t * (1 / G t - deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by
  intro Φ
  let F : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹
  let g : ℝ → ℝ := fun s ↦ (Real.sqrt (G s))⁻¹
  have hg_c1 : ContDiffOn ℝ 1 g (Ioi 0) :=
    (((hG.1.mono Ioi_subset_Ici_self).of_le (by simp)).sqrt
      fun s hs ↦ (hG.pos hs.le).ne').inv
      fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs.le)).ne'
  have hg_cont : ContinuousOn g (Ici 0) :=
    hG.1.continuousOn.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs)).ne'
  have hF_deriv : ∀ r > 0, HasDerivAt F (g r) r := fun r hr ↦ by
    have hcont_at : ContinuousAt g r := hg_cont.continuousAt (Ici_mem_nhds hr)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (by rw [uIcc_of_le hr.le]; exact fun y hy ↦ hy.1)).intervalIntegrable)
      ((hg_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
      hcont_at
  have hF_c2 : ContDiffOn ℝ 2 F (Ioi 0) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun r hr ↦ (hF_deriv r hr).differentiableAt.differentiableWithinAt, by simp,
      hg_c1.congr fun r hr ↦ (hF_deriv r hr).deriv⟩
  have hΦ_c2 : ContDiffOn ℝ 2 Φ (Ioi 0) :=
    Real.contDiff_exp.contDiffOn.comp hF_c2 (mapsTo_univ _ _)
  have hΦ_deriv : ∀ r > 0, HasDerivAt Φ (Φ r * g r) r := fun r hr ↦
    ((Real.hasDerivAt_exp (F r)).comp r (hF_deriv r hr)).congr_deriv (by simp [Φ, F])
  have hΦ_d1 : deriv Φ t = Φ t / Real.sqrt (G t) := by
    rw [(hΦ_deriv t ht).deriv]; simp only [g, div_eq_mul_inv]
  have hΦ_d1_ev : deriv Φ =ᶠ[𝓝 t] fun r ↦ Φ r * g r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr; exact (hΦ_deriv r hr).deriv
  have hG_at : DifferentiableAt ℝ G t :=
    ((hG.1.mono Ioi_subset_Ici_self).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds ht)
  have hGt_pos : 0 < G t := hG.pos ht.le
  have hsqrt_pos : 0 < Real.sqrt (G t) := Real.sqrt_pos.mpr hGt_pos
  have hg_deriv : HasDerivAt g (-(deriv G t / (2 * (Real.sqrt (G t)) ^ 3))) t := by
    have hsq : HasDerivAt (fun r ↦ Real.sqrt (G r)) (deriv G t / (2 * Real.sqrt (G t))) t :=
      ((Real.hasDerivAt_sqrt hGt_pos.ne').comp t hG_at.hasDerivAt).congr_deriv (by ring)
    exact (hsq.inv hsqrt_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
  have hΦ_d2 : deriv (deriv Φ) t =
      Φ t * (1 / G t - deriv G t / (2 * (Real.sqrt (G t)) ^ 3)) := by
    rw [hΦ_d1_ev.deriv_eq, ((hΦ_deriv t ht).fun_mul hg_deriv).deriv]
    have hinv_sq : (Real.sqrt (G t))⁻¹ * (Real.sqrt (G t))⁻¹ = 1 / G t := by
      rw [← mul_inv, ← sq, Real.sq_sqrt hGt_pos.le, one_div]
    dsimp only [g]
    rw [mul_assoc, hinv_sq]; ring
  exact ⟨hΦ_c2.contDiffAt (isOpen_Ioi.mem_nhds ht), hΦ_d1, hΦ_d2⟩

/-- Pointwise gradient and Laplace–Beltrami ratio bounds for `Φ ∘ g`. -/
private theorem prsExpTransform_comp_grad_laplace_le {G : ℝ → ℝ}
    (hG : IsPRSComparisonFunction G) {g : M → ℝ} {q : M}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hgq : 0 < g q)
    {a b : ℝ} (ha : ‖mgradient I g q‖ ≤ a) (hb : laplaceBeltrami I g q ≤ b) :
    let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
    ContMDiffAt I 𝓘(ℝ) 2 (Φ ∘ g) q ∧
      ‖mgradient I (Φ ∘ g) q‖ / (Φ ∘ g) q ≤ a / Real.sqrt (G (g q)) ∧
      laplaceBeltrami I (Φ ∘ g) q / (Φ ∘ g) q ≤
        b / Real.sqrt (G (g q)) + a ^ 2 / G (g q) := by
  intro Φ
  obtain ⟨hΦ_c2, hΦ_d1, hΦ_d2⟩ := contDiffAt_prsExpTransform hG hgq
  have hΦq_pos : 0 < Φ (g q) := Real.exp_pos _
  have hG_pos : 0 < G (g q) := hG.pos hgq.le
  have hsqG_pos : 0 < Real.sqrt (G (g q)) := Real.sqrt_pos.mpr hG_pos
  have ha_nn : 0 ≤ a := (norm_nonneg _).trans ha
  refine ⟨hΦ_c2.contMDiffAt.comp q hg, ?_, ?_⟩
  · have hgr := mgradient_comp_deriv (hΦ_c2.differentiableAt two_ne_zero)
      (hg.mdifferentiableAt two_ne_zero)
    rw [hgr, hΦ_d1, norm_smul, Real.norm_of_nonneg (div_nonneg hΦq_pos.le hsqG_pos.le)]
    have heq : Φ (g q) / Real.sqrt (G (g q)) * ‖mgradient I g q‖ / Φ (g q) =
        ‖mgradient I g q‖ / Real.sqrt (G (g q)) := by field_simp [hΦq_pos.ne']
    rw [Function.comp_apply, heq]
    exact div_le_div_of_nonneg_right ha hsqG_pos.le
  · rw [laplaceBeltrami_comp_at hΦ_c2 hg, hΦ_d1, hΦ_d2, Function.comp_apply]
    have hderiv_nn : 0 ≤ deriv G (g q) := hG.2.2.1 (g q) hgq.le
    have hcoef_le :
        1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3) ≤ 1 / G (g q) :=
      sub_le_self _ (by positivity)
    have hnorm_sq : ‖mgradient I g q‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hdiv :
        (Φ (g q) / Real.sqrt (G (g q)) * laplaceBeltrami I g q +
          Φ (g q) * (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
            ‖mgradient I g q‖ ^ 2) / Φ (g q) =
        laplaceBeltrami I g q / Real.sqrt (G (g q)) +
          (1 / G (g q) - deriv G (g q) / (2 * (Real.sqrt (G (g q))) ^ 3)) *
            ‖mgradient I g q‖ ^ 2 := by field_simp [hΦq_pos.ne']
    rw [hdiv]
    have hterm1 := div_le_div_of_nonneg_right hb hsqG_pos.le
    have hterm2 := mul_le_mul hcoef_le hnorm_sq (sq_nonneg _) (by positivity)
    have hterm3 : (1 / G (g q)) * a ^ 2 = a ^ 2 / G (g q) := by ring
    linarith

end PointwiseLaplacian

/-! ### 2. Local upper-barrier engine for the Laplace–Beltrami operator -/

section LocalUpperBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Abstract barrier-to-point Omori–Yau Laplace–Beltrami engine using local `C²` upper support
barriers. -/
private theorem exists_omoriYau_laplaceBeltrami_point_of_local_upperBarrier [Nonempty M]
    {K₁ : Set M} (hK₁ : IsCompact K₁) {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_one : ∀ x, 1 ≤ φ x) (hφ_lim : Tendsto φ (cocompact M) atTop)
    {M₁ M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbar : ∀ q ∉ K₁, ∃ φg : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 φg q ∧ φg q = φ q ∧
      (∀ᶠ x in 𝓝 q, φ x ≤ φg x) ∧
      ‖mgradient I φg q‖ / φg q ≤ M₁ ∧
      laplaceBeltrami I φg q / φg q ≤ M₂)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧ laplaceBeltrami I u x < ε := by
  set ustar : ℝ := sSup (range u)
  have hLUB : IsLUB (range u) ustar := isLUB_csSup (range_nonempty u) hubdd
  have hle_star : ∀ x, u x ≤ ustar := fun x ↦ hLUB.1 ⟨x, rfl⟩
  by_cases hglob : ∃ x : M, IsMaxOn u univ x ∧ u x = ustar
  · obtain ⟨x, hxmax, hux⟩ := hglob
    have hloc := hxmax.isLocalMax univ_mem
    have hgrad0 : mgradient I u x = 0 := (mgradient_eq_zero_iff (I := I)).mpr
      (mem_criticalPoints.mp (hloc.mem_criticalPoints (I := I)))
    have hlap0 : laplaceBeltrami I u x ≤ 0 := laplaceBeltrami_nonpos_of_isLocalMax (hu x) hloc
    exact ⟨x, by linarith, by simpa [hgrad0] using hε, hlap0.trans_lt hε⟩
  · push Not at hglob
    have hgap : ∃ δ > 0, ∀ x ∈ K₁, u x ≤ ustar - δ := by
      rcases K₁.eq_empty_or_nonempty with hEmp | hNe
      · exact ⟨1, one_pos, fun x hx ↦ absurd (hEmp ▸ hx) (notMem_empty x)⟩
      · obtain ⟨y₀, -, hy₀_max⟩ := hK₁.exists_isMaxOn hNe hu.continuous.continuousOn
        have hlt : u y₀ < ustar := lt_of_le_of_ne (hle_star y₀) fun heq ↦
          hglob y₀ (fun z _ ↦ heq ▸ hle_star z) heq
        exact ⟨ustar - u y₀, sub_pos.mpr hlt,
          fun x hx ↦ by linarith [isMaxOn_iff.mp hy₀_max x hx]⟩
    obtain ⟨δ, hδ_pos, hK₁_gap⟩ := hgap
    have hnot_ub : ¬ (ustar - δ / 2) ∈ upperBounds (range u) := fun h ↦
      (hLUB.2 h).not_gt (by linarith)
    simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hnot_ub
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hnot_ub
    have hmax_ex : ∀ k : ℕ, 1 ≤ k → ∃ xk : M,
        IsMaxOn (fun x ↦ (u x - u x₀ + 1) / (φ x) ^ (1 / (k : ℝ))) univ xk ∧
          0 < (u xk - u x₀ + 1) / (φ xk) ^ (1 / (k : ℝ)) :=
      fun k hk ↦ exists_isMaxOn_div_rpow_of_tendsto_cocompact hu.continuous hφ_cont hLUB
        (fun x ↦ zero_lt_one.trans_le (hφ_one x)) hφ_lim x₀ hk
    let xSeq : ℕ → M := fun k ↦ if hk : 1 ≤ k then (hmax_ex k hk).choose else x₀
    have hxSeq_max : ∀ k : ℕ, 1 ≤ k →
        IsMaxOn (fun x ↦ (u x - u x₀ + 1) / (φ x) ^ (1 / (k : ℝ))) univ (xSeq k) :=
      fun k hk ↦ by simpa only [xSeq, hk, ↓reduceDIte] using (hmax_ex k hk).choose_spec.1
    have hxSeq_pos : ∀ k : ℕ, 1 ≤ k →
        0 < (u (xSeq k) - u x₀ + 1) / (φ (xSeq k)) ^ (1 / (k : ℝ)) := fun k hk ↦ by
      simpa only [xSeq, hk, ↓reduceDIte] using (hmax_ex k hk).choose_spec.2
    have hlim_u := tendsto_comp_of_isMaxOn_div_rpow hLUB hφ_one x₀ hxSeq_max
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_u) (min ε (δ / 2))
      (lt_min hε (half_pos hδ_pos))
    set S : ℝ := (ustar - u x₀ + 1) * max M₁ M₂
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (S / ε)
    set k : ℕ := max (max N₁ N₂) 1
    have hk1 : 1 ≤ k := le_max_right _ 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hS_div_k : S / (k : ℝ) < ε := by
      have hk_gt : S / ε < (k : ℝ) :=
        hN₂.trans_le (Nat.cast_le.mpr ((le_max_right N₁ N₂).trans (le_max_left _ 1)))
      rw [div_lt_iff₀ hk_pos]; linarith [(div_lt_iff₀ hε).mp hk_gt]
    set q : M := xSeq k
    have hq_dist := hN₁ k ((le_max_left N₁ N₂).trans (le_max_left _ 1))
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_star q))] at hq_dist
    have hq_eps : ustar - ε < u q := by linarith [min_le_left ε (δ / 2)]
    have hq_not_K₁ : q ∉ K₁ := fun hmem ↦ by linarith [hK₁_gap q hmem, min_le_right ε (δ / 2)]
    obtain ⟨φg, hφg_c2, hφg_q, hφg_ge, hgrad_φg, hlap_φg⟩ := hbar q hq_not_K₁
    have hφq_pos : 0 < φ q := zero_lt_one.trans_le (hφ_one q)
    have hφgq_pos : 0 < φg q := hφg_q ▸ hφq_pos
    have huq_c_pos : 0 < u q - (u x₀ - 1) := by
      have hden : 0 < (φ q) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hφq_pos _
      linarith [(div_pos_iff_of_pos_right hden).mp (hxSeq_pos k hk1)]
    have hloc_max : IsLocalMax (fun y ↦ (u y - (u x₀ - 1)) / (φg y) ^ (1 / (k : ℝ))) q := by
      filter_upwards [hφg_ge] with y hy
      have hpow_le : (φ y) ^ (1 / (k : ℝ)) ≤ (φg y) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (zero_le_one.trans (hφ_one y)) hy (by positivity)
      have hden_φ : 0 < (φ y) ^ (1 / (k : ℝ)) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (hφ_one y)) _
      have hden_φg : 0 < (φg y) ^ (1 / (k : ℝ)) := hden_φ.trans_le hpow_le
      have h2 : (u y - u x₀ + 1) / (φ y) ^ (1 / (k : ℝ)) ≤
          (u q - u x₀ + 1) / (φ q) ^ (1 / (k : ℝ)) := hxSeq_max k hk1 (mem_univ y)
      by_cases hnum : 0 ≤ u y - (u x₀ - 1)
      · have h1 := div_le_div_of_nonneg_left hnum hden_φ hpow_le
        rw [show u y - (u x₀ - 1) = u y - u x₀ + 1 by ring] at h1 ⊢
        rw [hφg_q, show u q - (u x₀ - 1) = u q - u x₀ + 1 by ring]; exact h1.trans h2
      · push Not at hnum
        exact ((div_neg_of_neg_of_pos hnum hden_φg).trans
          (div_pos huq_c_pos (Real.rpow_pos_of_pos hφgq_pos _))).le
    have hcoeff_le : u q - (u x₀ - 1) ≤ ustar - u x₀ + 1 := by linarith [hle_star q]
    have hgrad_eq := mgradient_eq_of_isLocalMax_div_rpow (hu q) hφg_c2 huq_c_pos hφgq_pos hloc_max
    have hgrad_lt : ‖mgradient I u q‖ < ε := by
      rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hrew : (1 / (k : ℝ) * (u q - (u x₀ - 1)) / φg q) * ‖mgradient I φg q‖ =
          (u q - (u x₀ - 1)) * (‖mgradient I φg q‖ / φg q) / (k : ℝ) := by ring
      rw [hrew]
      have hle_S : (u q - (u x₀ - 1)) * (‖mgradient I φg q‖ / φg q) ≤ S :=
        mul_le_mul hcoeff_le (hgrad_φg.trans (le_max_left M₁ M₂)) (by positivity)
          (by linarith [hle_star x₀])
      exact (div_le_div_of_nonneg_right hle_S hk_pos.le).trans_lt hS_div_k
    have ha_le : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk1
    let b := stdOrthonormalBasis ℝ (TangentSpace I q)
    have hlap_lt : laplaceBeltrami I u q < ε := by
      rw [laplaceBeltrami_eq_sum_hessian I u q b]
      have hsum_le : ∑ i, hessian I u q (b i) (b i) ≤
          ∑ i, (1 / (k : ℝ) * (u q - (u x₀ - 1)) / φg q) * hessian I φg q (b i) (b i) :=
        Finset.sum_le_sum fun i _ ↦ hessian_le_mul_hessian_of_isLocalMax_div_rpow
          (hu q) hφg_c2 (by positivity) ha_le huq_c_pos hφgq_pos hloc_max (b i)
      rw [← Finset.mul_sum, ← laplaceBeltrami_eq_sum_hessian I φg q b] at hsum_le
      have hrew : (1 / (k : ℝ) * (u q - (u x₀ - 1)) / φg q) * laplaceBeltrami I φg q =
          ((u q - (u x₀ - 1)) / (k : ℝ)) * (laplaceBeltrami I φg q / φg q) := by ring
      rw [hrew] at hsum_le
      have h2 := mul_le_mul_of_nonneg_left hlap_φg
        (show 0 ≤ (u q - (u x₀ - 1)) / (k : ℝ) by positivity)
      have h3 : ((u q - (u x₀ - 1)) / (k : ℝ)) * M₂ ≤ S / (k : ℝ) := by
        have hle_S : (u q - (u x₀ - 1)) * M₂ ≤ S :=
          mul_le_mul hcoeff_le (le_max_right M₁ M₂) hM₂ (by linarith [hle_star x₀])
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hle_S hk_pos.le
      exact (hsum_le.trans (h2.trans h3)).trans_lt hS_div_k
    exact ⟨q, hq_eps, hgrad_lt, hlap_lt⟩

end LocalUpperBarrier

/-! ### 3. Calabi distance upper barrier and Laplacian bound under radial Ricci curvature -/

section CalabiRicciBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem isGeodesicCurve_exp_smul [CompleteSpace M] (q : M) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace q, preimage_univ]
  have heq : (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w :=
    funext fun s ↦ riemannianExp_smul q w s
  rw [heq, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

/-- Any `C²` upper support function `g` at `q` with `g q = dist p q` and `dist p x ≤ g x` near `q`
has `‖mgradient I g q‖ ≤ 1` on a complete Riemannian manifold. -/
private theorem norm_mgradient_le_one_of_dist_le [CompleteSpace M] {p q : M} {g : M → ℝ}
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hg_q : g q = dist p q)
    (hge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x) :
    ‖mgradient I g q‖ ≤ 1 := by
  by_cases h0 : mgradient I g q = 0
  · simp [h0]
  set w : TangentSpace I q := -(‖mgradient I g q‖⁻¹ • mgradient I g q)
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_exp_smul q w
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : curveVelocity I η 0 = (hη0.symm ▸ w : TangentSpace I (η 0)) := by
    have h1 : curveVelocity I η 0 = w :=
      curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w
    have hcast0 : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q') (w' : TangentSpace I q),
        HEq v w' → v = (hq'.symm ▸ w' : TangentSpace I q') := by
      intro q' hq' v w' hheq; subst hq'; exact eq_of_heq hheq
    exact hcast0 (η 0) hη0 (curveVelocity I η 0) w (heq_of_eq h1)
  have hderiv : HasDerivAt (g ∘ η) (-(‖mgradient I g q‖)) 0 := by
    have hη_md : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 :=
      (hη_geo.contMDiff_infty 0).mdifferentiableAt (by simp)
    have hgf : MDifferentiableAt I 𝓘(ℝ) g (η 0) := by
      simpa only [hη0] using hg.mdifferentiableAt two_ne_zero
    have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hgf.hasMFDerivAt.comp 0 hη_md.hasMFDerivAt)
    have hcomp : HasDerivAt (g ∘ η) (mvfderiv I g (η 0) (curveVelocity I η 0)) 0 := by
      refine hasDerivAt_iff_hasFDerivAt.mpr
        (hm.congr_fderiv (ContinuousLinearMap.ext fun (x : ℝ) ↦ ?_))
      have h1 : (mfderiv 𝓘(ℝ, ℝ) I η (0 : ℝ)) x = x • curveVelocity I η 0 := by
        have hx1 : (x : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
            x • (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) := by change x = x * 1; ring
        (conv_lhs => rw [hx1]); rw [map_smul, curveVelocity_apply]
        rfl
      change (mfderiv I 𝓘(ℝ) g (η 0)) ((mfderiv 𝓘(ℝ, ℝ) I η (0 : ℝ)) x) =
        x • mvfderiv I g (η 0) (curveVelocity I η 0)
      rw [h1, map_smul]; rfl
    refine hcomp.congr_deriv ?_
    have hcast : ∀ (q' : M) (hq' : q' = q),
        mvfderiv I g q' (hq'.symm ▸ w : TangentSpace I q') = mvfderiv I g q w := by
      intro q' hq'; subst hq'; rfl
    rw [hη_vel0, hcast (η 0) hη0, ← inner_mgradient]
    simp only [w, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_ne : ‖mgradient I g q‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    field_simp [hnorm_ne]
  have hslope_ge : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(1 : ℝ) ≤ (g (η s) - g (η 0)) / s := by
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (η s) ≤ g (η s) := by
      have hge' : {x | dist p x ≤ g x} ∈ 𝓝 (η 0) := by rwa [hη0]
      exact hη_geo.contMDiff_infty.continuous.continuousAt.preimage_mem_nhds hge'
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs hs_pos
    have hdist_η : dist q (η s) ≤ s := by
      simpa only [η, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (le_of_lt hs_pos)] using
        dist_riemannianExp_le q (s • w)
    have htri : dist p q - s ≤ dist p (η s) := by
      have htri0 := dist_triangle p (η s) q
      rw [dist_comm (η s) q] at htri0
      linarith
    rw [le_div_iff₀ hs_pos, hη0, hg_q]; linarith
  have hlim : Tendsto (fun s : ℝ ↦ (g (η s) - g (η 0)) / s) (𝓝[>] 0)
      (𝓝 (-(‖mgradient I g q‖))) := by
    have hsub_compl : Ioi (0 : ℝ) ⊆ (univ : Set ℝ) \ {(0 : ℝ)} := fun s hs ↦
      ⟨mem_univ s, fun h0s ↦ ne_of_gt hs (mem_singleton_iff.mp h0s)⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 hsub_compl)
    exact h1.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul])
  linarith [ge_of_tendsto hlim hslope_ge]

/-- Smooth energy upper barrier along a unit-speed geodesic `σ` starting at `q` for all tangent
directions `v : TangentSpace I q`, using linear-cutoff parallel-transported exponential
variations on `[0, δ]`. -/
private theorem exists_smooth_segment_energy_barrier [CompleteSpace M]
    {σ : ℝ → M} {q : M} (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = q)
    (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : M → ℝ) (P : TangentSpace I q → ∀ t, TangentSpace I (σ t)),
      ContMDiffAt I 𝓘(ℝ) ∞ g q ∧ g q = c ∧
      (∀ᶠ x in 𝓝 q, c - δ + dist x (σ δ) ≤ g x) ∧
      (∀ u w t, inner ℝ (P u t) (P w t) = inner ℝ u w) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (P v t))) ∧
      (∀ v : TangentSpace I q, hessian I g q v v =
        ∫ t in (0 : ℝ)..δ,
          ((1 / δ) ^ 2 * ‖v‖ ^ 2 - (1 - t / δ) ^ 2 *
            inner ℝ ((leviCivitaConnection I M).curvatureTensor (σ t) (P v t)
              (curveVelocity I σ t) (curveVelocity I σ t)) (P v t))) := by
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : Fin (Module.finrank ℝ (TangentSpace I q)) → ∀ t, TangentSpace I (σ t) :=
    fun i ↦ (hpar_ex i).choose
  have hEf0 : ∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) :=
    fun i ↦ (hpar_ex i).choose_spec.1
  have hEf_sm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) := fun i ↦ (hpar_ex i).choose_spec.2.1
  have hEf_par : ∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0 :=
    fun i ↦ (hpar_ex i).choose_spec.2.2
  have hEf_inner : ∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0 := by
    intro i j t
    have hconst :=
      (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
        (s := univ) isPreconnected_univ
        (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
        (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
          ((hEf_sm i s).mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
        (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
          ((hEf_sm j s).mdifferentiableAt (by simp))
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
        (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i s)
        (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par j s)
        (mem_univ t) (mem_univ 0)
    rw [hconst, hEf0 i, hEf0 j]
    have hcast : ∀ (q' : M) (hq' : q' = q) (x y : TangentSpace I q),
        inner ℝ (hq'.symm ▸ x : TangentSpace I q') (hq'.symm ▸ y : TangentSpace I q') =
          inner ℝ x y := by intro q' hq' x y; subst hq'; rfl
    rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]
  let P : TangentSpace I q → ∀ t, TangentSpace I (σ t) :=
    fun v t ↦ ∑ i, inner ℝ (b i) v • Eframe i t
  have hP0 : ∀ v, P v 0 = (hσ0.symm ▸ v : TangentSpace I (σ 0)) := fun v ↦ by
    dsimp only [P]; simp_rw [hEf0]
    have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
        (∑ i, inner ℝ (b i) w • (hq'.symm ▸ b i : TangentSpace I q')) =
          (hq'.symm ▸ w : TangentSpace I q') := by intro q' hq' w; subst hq'; exact b.sum_repr' w
    exact hcast (σ 0) hσ0 v
  have hP_smul : ∀ (s : ℝ) (v : TangentSpace I q) (t : ℝ), P (s • v) t = s • P v t :=
    fun s v t ↦ by simp only [P, inner_smul_right, Finset.smul_sum, mul_smul]
  have hP_inner : ∀ u w t, inner ℝ (P u t) (P w t) = inner ℝ u w := fun u w t ↦ by
    simp only [P, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hEf_inner,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← b.sum_inner_mul_inner u w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm u (b i)]; ring
  have hP_norm : ∀ v t, ‖P v t‖ = ‖v‖ := fun v t ↦ by
    have : ‖P v t‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hP_inner]
    nlinarith [norm_nonneg (P v t), norm_nonneg v]
  have hP_sm : ∀ v, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (σ t) (P v t)) := fun v ↦
    ContMDiff.sum_sectionAlong Finset.univ (fun i t ↦ inner ℝ (b i) v • Eframe i t)
      hσ_smooth fun i _ ↦ contMDiff_const.smul_totalSpace (hEf_sm i)
  have hP_par : ∀ v t, alongCurve (leviCivitaConnection I M) σ (P v) t = 0 := fun v t ↦ by
    have hEf_coord : ∀ i, DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (Eframe i) (σ t)) t :=
      fun i ↦ differentiableAt_sectionCoord σ (Eframe i)
        ((hEf_sm i t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hterm_coord : ∀ i, DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) σ (fun r ↦ inner ℝ (b i) v • Eframe i r) (σ t)) t := fun i ↦
      differentiableAt_sectionCoord σ _
        ((contMDiff_const.smul_totalSpace (hEf_sm i) t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hsum := alongCurveWithin_sum (leviCivitaConnection I M) σ Finset.univ
      (fun i r ↦ inner ℝ (b i) v • Eframe i r) (s := univ) (t := t)
      fun i _ ↦ (hterm_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ] at hsum
    change alongCurve (leviCivitaConnection I M) σ
      (fun r ↦ ∑ i, inner ℝ (b i) v • Eframe i r) t = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul := alongCurveWithin_smul (leviCivitaConnection I M) σ (Eframe i)
      (fun _ ↦ inner ℝ (b i) v) univ (t := t)
      (differentiableWithinAt_const (inner ℝ (b i) v)) (hEf_coord i).differentiableWithinAt
    rw [alongCurveWithin_univ, alongCurveWithin_univ, derivWithin_univ, deriv_const, zero_smul,
      zero_add, hEf_par i t, smul_zero] at hsmul
    simpa only [alongCurveWithin_univ] using hsmul
  let χ : ℝ → ℝ := fun t ↦ 1 - t / δ
  let V : TangentSpace I q → ∀ t, TangentSpace I (σ t) := fun v t ↦ χ t • P v t
  let F : TangentSpace I q × ℝ → M := fun z ↦ riemannianExp I M (σ z.2) (V z.1 z.2)
  have hV_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
      (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (V z.1 z.2)) := by
    have hχ_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) 𝓘(ℝ) ∞
        (fun z : TangentSpace I q × ℝ ↦ χ z.2) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_snd.div_const δ))
    have hP_sm' : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I.tangent ∞
        (fun z : TangentSpace I q × ℝ ↦ TotalSpace.mk' E (σ z.2) (P z.1 z.2)) := by
      refine ContMDiff.sum_sectionAlong Finset.univ
        (fun i (z : TangentSpace I q × ℝ) ↦ inner ℝ (b i) z.1 • Eframe i z.2)
        (hσ_smooth.comp contDiff_snd.contMDiff) fun i _ ↦ ?_
      exact (contMDiff_iff_contDiff.mpr (contDiff_const.inner ℝ contDiff_fst)).smul_totalSpace
        ((hEf_sm i).comp contDiff_snd.contMDiff)
    exact hχ_sm.smul_totalSpace hP_sm'
  have hF_sm : ContMDiff (𝓘(ℝ, TangentSpace I q × ℝ)) I ∞ F := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = univ := by
        ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact expDomain_eq_univ_of_completeSpace (I := I) z.proj ▸ mem_univ z.2
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact hexp_all.comp hV_sm
  let G : TangentSpace I q × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
      (mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F z (0, (1 : ℝ)))
  have hG_sm : ContDiff ℝ ∞ G := by
    simpa only [contDiffOn_univ] using
      hF_sm.contMDiffOn.contDiffOn_inner_mfderiv (m := (∞ : ℕ∞ω)) (by simp) isOpen_univ
        ((0 : TangentSpace I q), (1 : ℝ)) ((0 : TangentSpace I q), (1 : ℝ))
  have hG_eq : ∀ (v : TangentSpace I q) (t : ℝ),
      G (v, t) = ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2 := fun v t ↦ by
    rw [← real_inner_self_eq_norm_sq]
    have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, t) :=
      (hF_sm (v, t)).mdifferentiableAt (by simp)
    have hpath := hasMFDerivAt_iff_hasFDerivAt.mpr
      ((hasFDerivAt_const (𝕜 := ℝ) v t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    have hcomp := (hmd.hasMFDerivAt.comp t hpath).mfderiv
    have hvel : curveVelocity I (fun s ↦ F (v, s)) t =
        mfderiv 𝓘(ℝ, TangentSpace I q × ℝ) I F (v, t) (0, 1) := by
      rw [curveVelocity_apply]
      exact (congrFun (congrArg DFunLike.coe hcomp) (1 : ℝ)).trans rfl
    rw [hvel]
  let Efun : TangentSpace I q → ℝ := fun v ↦ c - δ / 2 + energy I (fun t ↦ F (v, t)) 0 δ
  have hEfun_sm : ContDiff ℝ ∞ Efun := by
    let μ : Measure (Icc (0 : ℝ) δ) := Measure.comap Subtype.val volume
    have hmeas_emb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) δ → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective (fun _ hs ↦
        hmeas_emb.measurableSet_image.mpr hs) _ MeasurableSet.univ, image_univ,
        Subtype.range_coe_subtype]
      exact measure_Icc_lt_top⟩
    have hint_sm : ContDiff ℝ ∞ (fun v ↦ ∫ t in (0 : ℝ)..δ, G (v, t)) := by
      have hsm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
        (g := fun _ : Icc (0 : ℝ) δ ↦ (1 : ℝ)) (ι := Subtype.val) (W := univ) (U := univ)
        (n := (⊤ : ℕ∞)) (integrable_const 1) continuous_subtype_val isOpen_univ hG_sm.contDiffOn
        (fun _ _ _ ↦ mem_univ _)
      exact contDiffOn_univ.mp <| hsm.congr fun v _ ↦ by
        rw [intervalIntegral.integral_of_le hδ.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_subtype_comap measurableSet_Icc (fun t ↦ G (v, t))]
        simp only [μ, one_smul]
    exact contDiffOn_univ.mp <| (contDiff_const.add (hint_sm.div_const 2)).contDiffOn.congr
      fun v _ ↦ by
        dsimp only [Efun]; rw [energy_def]; congr 2
        exact intervalIntegral.integral_congr fun t _ ↦ (hG_eq v t).symm
  obtain ⟨R, hR_pos, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) q
  let U : Set (TangentSpace I q) := ball 0 R
  let g : M → ℝ := fun x ↦ Efun (riemannianLog I M q U x)
  have hq_img : q ∈ riemannianExp I M q '' U := ⟨0, mem_ball_self hR_pos, riemannianExp_zero q⟩
  have hg_sm : ContMDiffAt I 𝓘(ℝ) ∞ g q :=
    hEfun_sm.contMDiff.contMDiffAt.comp q
      (hU.contMDiffOn_riemannianLog.contMDiffAt (hU.isOpen_image.mem_nhds hq_img))
  have hF_zero : (fun t ↦ F (0, t)) = σ := funext fun t ↦ by
    dsimp only [F, V, P]
    simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, smul_zero, riemannianExp_zero]
  have hg_q : g q = c := by
    dsimp only [g, Efun]; rw [hU.riemannianLog_self, hF_zero, energy_def]
    simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have hg_ge : ∀ᶠ x in 𝓝 q, c - δ + dist x (σ δ) ≤ g x := by
    filter_upwards [hU.isOpen_image.mem_nhds hq_img] with x hx
    set v := riemannianLog I M q U x
    have hv_exp : riemannianExp I M q v = x := riemannianExp_riemannianLog hx
    have hcv_0 : F (v, 0) = x := by
      dsimp only [F, V, χ]; rw [zero_div, sub_zero, one_smul, hP0 v]
      have hcast : ∀ (q' : M) (hq' : q' = q) (w : TangentSpace I q),
          riemannianExp I M q' (hq'.symm ▸ w : TangentSpace I q') = riemannianExp I M q w :=
        fun q' hq' w ↦ by subst hq'; rfl
      rw [hcast (σ 0) hσ0 v, hv_exp]
    have hcv_δ : F (v, δ) = σ δ := by
      dsimp only [F, V, χ]; rw [div_self hδ.ne', sub_self, zero_smul, riemannianExp_zero]
    have hcv_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t ↦ F (v, t)) (Icc 0 δ) :=
      ((hF_sm.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp)).contMDiffOn
    have hG_int : IntervalIntegrable
        (fun t : ℝ ↦ ‖curveVelocity I (fun s ↦ F (v, s)) t‖ ^ 2) volume 0 δ :=
      ((hG_sm.continuous.comp (continuous_const.prodMk continuous_id)).congr
        fun t ↦ hG_eq v t).intervalIntegrable 0 δ
    have hdist_le : dist x (σ δ) ≤ √(2 * δ * energy I (fun t ↦ F (v, t)) 0 δ) := by
      have hed : edist x (σ δ) ≤
          ENNReal.ofReal √(2 * (δ - 0) * energy I (fun t ↦ F (v, t)) 0 δ) :=
        calc edist x (σ δ)
            = edist (F (v, 0)) (F (v, δ)) := by rw [hcv_0, hcv_δ]
          _ ≤ pathELength I (fun t ↦ F (v, t)) 0 δ :=
              IsRiemannianManifold.edist_le_pathELength hcv_c1 hδ.le
          _ ≤ ENNReal.ofReal √(2 * (δ - 0) * energy I (fun t ↦ F (v, t)) 0 δ) :=
              pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hδ.le hG_int
      rw [sub_zero, edist_dist] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
    have hE_nn : 0 ≤ energy I (fun t ↦ F (v, t)) 0 δ := energy_nonneg _ hδ.le
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * δ * energy I (fun t ↦ F (v, t)) 0 δ by positivity)
    have hamgm : √(2 * δ * energy I (fun t ↦ F (v, t)) 0 δ) ≤
        δ / 2 + energy I (fun t ↦ F (v, t)) 0 δ := by
      nlinarith [Real.sqrt_nonneg (2 * δ * energy I (fun t ↦ F (v, t)) 0 δ),
        sq_nonneg (δ / 2 - energy I (fun t ↦ F (v, t)) 0 δ)]
    dsimp only [g, Efun]; linarith
  refine ⟨g, P, hg_sm, hg_q, hg_ge, hP_inner, hP_sm, fun v ↦ ?_⟩
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • v)
  have hη_geo : IsGeodesicCurve I η := isGeodesicCurve_exp_smul q v
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I q) = v := by
    have h1 := curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q v
    have hcast0 : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q') (w' : TangentSpace I q),
        HEq u' w' → (hq' ▸ u' : TangentSpace I q) = w' :=
      fun q' hq' _ _ h ↦ by subst hq'; exact eq_of_heq h
    exact hcast0 (η 0) hη0 (curveVelocity I η 0) v (heq_of_eq h1)
  have h1 := hasDerivAt_deriv_comp_geodesic_eq_hessian (hg_sm.of_le (by simp)) hη_geo hη0
  rw [hη_vel0] at h1
  let Vv : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • P v t
  have hVv_eq : ∀ s t, F (s • v, t) = exponentialVariation I σ Vv s t := fun s t ↦ by
    dsimp only [F, V, Vv]; rw [hP_smul, smul_comm, exponentialVariation_apply]
  have hgη_ev : g ∘ η =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ c - δ / 2 + energy I (exponentialVariation I σ Vv s) 0 δ := by
    have hball_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), s • v ∈ U :=
      ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
        (by simpa [U] using isOpen_ball.mem_nhds (mem_ball_self hR_pos))
    filter_upwards [hball_nhds] with s hs
    dsimp only [Function.comp_apply, g, η, Efun]
    rw [hU.riemannianLog_riemannianExp hs]; congr 1
    exact energy_congr fun t _ ↦ hVv_eq s t
  have hVv_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Vv t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const δ))).smul_totalSpace
      (hP_sm v)
  have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 δ) := by
    rw [uIoo_of_le hδ.le]
    exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
  have h2 := hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
    (fun t _ ↦ (hVv_sm t).of_le (by simp))
  have hderiv_ev : deriv (g ∘ η) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun s ↦ energy I (exponentialVariation I σ Vv s) 0 δ) := by
    filter_upwards [hgη_ev.eventuallyEq_nhds] with s hs
    rw [hs.deriv_eq, deriv_const_add]
  have hhess_idx : hessian I g q v v = geodesicIndexForm I σ Vv Vv 0 δ :=
    h1.unique (h2.congr_of_eventuallyEq hderiv_ev)
  rw [hhess_idx, geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hVv_sm.of_le (by simp)).contMDiffOn (hVv_sm.of_le (by simp)).contMDiffOn]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hχ_deriv : HasDerivAt χ (-(1 / δ)) t := by
    simpa only [zero_sub] using
      (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const δ)
  have hP_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) σ (P v) (σ t)) t :=
    differentiableAt_sectionCoord σ (P v) ((hP_sm v t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
  have hDtVv : alongCurve (leviCivitaConnection I M) σ Vv t = (-(1 / δ)) • P v t := by
    simpa only [alongCurveWithin_univ, derivWithin_univ, hχ_deriv.deriv, hP_par v t, smul_zero,
      add_zero] using
      alongCurveWithin_smul (leviCivitaConnection I M) σ (P v) χ univ
        hχ_deriv.differentiableAt.differentiableWithinAt hP_coord.differentiableWithinAt
  rw [hDtVv, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hP_norm]
  dsimp only [Vv, χ]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Calabi-type smooth upper support function `g` for `x ↦ dist p x` at `q ≠ p` along a
minimizing unit-speed geodesic `γ` from `p` to `q` (`γ L = q`), with radial Ricci curvature
bounded below by `-κ` on `[L - δ, L]`: `‖grad g q‖ ≤ 1` and
`Δ g q ≤ dim(M) / δ + δ * κ / 3`. -/
private theorem exists_smooth_dist_upperBarrier [CompleteSpace M] (p q : M)
    {L δ κ : ℝ} (hL : dist p q = L) (hδ_pos : 0 < δ) (hδ_le : δ ≤ L)
    (hcurv : ∀ (γ : ℝ → M), IsGeodesicCurve I γ → γ 0 = p →
      (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) →
      (∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t) → γ L = q →
      ∀ t ∈ Icc (L - δ) L,
        -κ ≤ (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
          (curveVelocity I γ t)) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 2 g q ∧ g q = L ∧
      (∀ᶠ x in 𝓝 q, dist p x ≤ g x) ∧
      ‖mgradient I g q‖ ≤ 1 ∧
      laplaceBeltrami I g q ≤ (Module.finrank ℝ E : ℝ) / δ + δ * κ / 3 := by
  have hL_pos : 0 < L := hδ_pos.trans_le hδ_le
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (I := I) (expDomain_eq_univ_of_completeSpace p) q
  rw [hL] at hv₀_norm
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
  set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul p u
  have hγ0 : γ 0 = p := by simp [γ]
  have hγL : γ L = q := by
    dsimp only [γ]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
    have hJ : geodesicInterval I M p u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace p,
        preimage_univ]
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
  have hγ_min : ∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t := fun t ht ↦ by
    have hmin : dist p (riemannianExp I M p (L • u)) = ‖L • u‖ := by
      rw [show riemannianExp I M p (L • u) = q from hγL, hL, norm_smul, hu_norm, mul_one,
        Real.norm_of_nonneg hL_pos.le]
    simpa only [zero_smul, riemannianExp_zero, zero_sub, abs_neg, abs_of_nonneg ht.1, hu_norm,
      mul_one] using dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin
        (left_mem_Icc.mpr hL_pos.le) ht
  let σ : ℝ → M := γ ∘ fun s : ℝ ↦ (-1 : ℝ) * s + L
  have hσ_eq : ∀ s : ℝ, σ s = γ (L - s) := fun s ↦ by
    dsimp only [σ, Function.comp_apply]; congr 1; ring
  have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) L
  have hσ0 : σ 0 = q := by rw [hσ_eq, sub_zero, hγL]
  have hσ_vel : ∀ s : ℝ, curveVelocity I σ s = -curveVelocity I γ ((-1 : ℝ) * s + L) := fun s ↦ by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ ((-1 : ℝ) * s + L) :=
      (hγ_geo.contMDiff_infty ((-1 : ℝ) * s + L)).mdifferentiableAt (by simp)
    have haff : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) * t + L) (-1 : ℝ) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-1 : ℝ)).add_const L
    simpa only [neg_one_smul] using curveVelocity_comp haff hmd
  have hσ_speed : ∀ s : ℝ, ‖curveVelocity I σ s‖ = 1 := fun s ↦ by
    rw [hσ_vel, norm_neg, hγ_speed]
  obtain ⟨g, P, hg_sm, hg_q, hg_ge_seg, hP_inner, hP_sm, hhess_eq⟩ :=
    exists_smooth_segment_energy_barrier hσ_geo hσ0 hσ_speed L hδ_pos
  have hg_ge : ∀ᶠ x in 𝓝 q, dist p x ≤ g x := by
    filter_upwards [hg_ge_seg] with x hx
    have hdist_pσ : dist p (σ δ) = L - δ := by
      rw [hσ_eq]; exact hγ_min (L - δ) ⟨by linarith, by linarith⟩
    have htri : dist p x ≤ dist p (σ δ) + dist x (σ δ) := by
      rw [dist_comm x (σ δ)]; exact dist_triangle p (σ δ) x
    linarith
  have hgrad_le : ‖mgradient I g q‖ ≤ 1 :=
    norm_mgradient_le_one_of_dist_le (hg_sm.of_le (by simp)) (hg_q.trans hL.symm) hg_ge
  refine ⟨g, hg_sm.of_le (by simp), hg_q, hg_ge, hgrad_le, ?_⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I q)
  let cov := leviCivitaConnection I M
  let fi : Fin (Module.finrank ℝ (TangentSpace I q)) → ℝ → ℝ := fun i s ↦
    (1 / δ) ^ 2 * ‖b i‖ ^ 2 - (1 - s / δ) ^ 2 *
      inner ℝ (cov.curvatureTensor (σ s) (P (b i) s) (curveVelocity I σ s)
        (curveVelocity I σ s)) (P (b i) s)
  have hint_fi : ∀ i, IntervalIntegrable (fi i) volume 0 δ := fun i ↦ by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (curveVelocity I σ s)) (Icc 0 δ) := by
      have hv := (isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      refine ((hv.of_le (by simp)).mono (subset_univ _)).congr fun s _ ↦ ?_
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hP_sm_i : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun s ↦ TotalSpace.mk' E (σ s) (P (b i) s)) (Icc 0 δ) :=
      ((hP_sm (b i)).of_le (by simp)).contMDiffOn
    have hcurv_cont : ContinuousOn (fun s ↦
        inner ℝ (cov.curvatureTensor (σ s) (P (b i) s) (curveVelocity I σ s)
          (curveVelocity I σ s)) (P (b i) s)) (Icc 0 δ) :=
      continuousOn_inner_sectionAlong
        (contMDiffOn_curvatureTensor_sectionAlong cov hP_sm_i hvel_sm hvel_sm).continuousOn
        hP_sm_i.continuousOn
    have hχ2 : ContinuousOn (fun s : ℝ ↦ (1 - s / δ) ^ 2) (Icc 0 δ) := by fun_prop
    exact (continuousOn_const.sub (hχ2.mul hcurv_cont)).intervalIntegrable_of_Icc hδ_pos.le
  have hsum_eq : laplaceBeltrami I g q = ∫ s in (0 : ℝ)..δ, ∑ i, fi i s := by
    rw [laplaceBeltrami_eq_sum_hessian I g q b]
    simp_rw [hhess_eq]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦ hint_fi i).symm
  have hsum_id : ∀ s : ℝ, (∑ i, fi i s) =
      (Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 -
        (1 - s / δ) ^ 2 *
          cov.ricciTensor (σ s) (curveVelocity I σ s) (curveVelocity I σ s) := fun s ↦ by
    have hricci_eq : ∑ i, inner ℝ (cov.curvatureTensor (σ s) (P (b i) s)
        (curveVelocity I σ s) (curveVelocity I σ s)) (P (b i) s) =
        cov.ricciTensor (σ s) (curveVelocity I σ s) (curveVelocity I σ s) := by
      by_cases hdim : Module.finrank ℝ (TangentSpace I q) = 0
      · have hm0 : Module.finrank ℝ E ≤ 1 := by
          have : Module.finrank ℝ E = 0 := by simpa [finrank_tangentSpace] using hdim
          omega
        rw [show cov.ricciTensor (σ s) (curveVelocity I σ s) (curveVelocity I σ s) = 0 from by
          rw [cov.ricciTensor_eq_zero_of_finrank_le_one (σ s) hm0]; rfl]
        exact Finset.sum_eq_zero fun i _ ↦
          absurd (Nat.lt_of_lt_of_eq i.isLt hdim) (Nat.not_lt_zero _)
      · have _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I q))) :=
          ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
        have he_orth : Orthonormal ℝ (fun i ↦ P (b i) s) := by
          rw [orthonormal_iff_ite]; intro i j
          rw [hP_inner, orthonormal_iff_ite.mp b.orthonormal i j]
        have hspan : ⊤ ≤ Submodule.span ℝ (range (fun i ↦ P (b i) s)) := by
          rw [he_orth.linearIndependent.span_eq_top_of_card_eq_finrank
            (by rw [Fintype.card_fin, finrank_tangentSpace, finrank_tangentSpace])]
        let b_s : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I q))) ℝ
            (TangentSpace I (σ s)) := OrthonormalBasis.mk he_orth hspan
        rw [cov.ricciTensor_eq_sum_inner (σ s) b_s (curveVelocity I σ s) (curveVelocity I σ s)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [congrFun (OrthonormalBasis.coe_mk he_orth hspan) i, real_inner_comm]
    have hnorm_bi : ∀ i, ‖b i‖ ^ 2 = 1 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, orthonormal_iff_ite.mp b.orthonormal i i]; simp
    simp only [fi, Finset.sum_sub_distrib, hnorm_bi, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, finrank_tangentSpace, nsmul_eq_mul, ← Finset.mul_sum, hricci_eq]
  have hupper : ∀ s ∈ Icc (0 : ℝ) δ,
      (∑ i, fi i s) ≤ (Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ :=
    fun s hs ↦ by
      rw [hsum_id s]
      set t := (-1 : ℝ) * s + L
      have hricci_eq : cov.ricciTensor (σ s) (curveVelocity I σ s) (curveVelocity I σ s) =
          cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
        rw [hσ_vel s]
        change cov.ricciTensor (γ t) (-curveVelocity I γ t) (-curveVelocity I γ t) =
          cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
        simp only [map_neg, LinearMap.neg_apply, neg_neg]
      have hricci_ge :
          -κ ≤ cov.ricciTensor (σ s) (curveVelocity I σ s) (curveVelocity I σ s) :=
        hricci_eq ▸
          hcurv γ hγ_geo hγ0 hγ_speed hγ_min hγL t ⟨by linarith [hs.2], by linarith [hs.1]⟩
      nlinarith [mul_le_mul_of_nonneg_left hricci_ge (sq_nonneg (1 - s / δ))]
  have hint_sum : IntervalIntegrable (fun s : ℝ ↦ ∑ i, fi i s) volume 0 δ := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_fi i
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ (Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) volume 0 δ :=
    (by fun_prop : Continuous (fun s : ℝ ↦
      (Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ)).intervalIntegrable 0 δ
  calc laplaceBeltrami I g q
      = ∫ s in (0 : ℝ)..δ, ∑ i, fi i s := hsum_eq
    _ ≤ ∫ s in (0 : ℝ)..δ, ((Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) :=
        intervalIntegral.integral_mono_on hδ_pos.le hint_sum hint_rhs hupper
    _ = (Module.finrank ℝ E : ℝ) / δ + δ * κ / 3 := by
        let Fint : ℝ → ℝ := fun s ↦
          (Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 * s - δ / 3 * (1 - s / δ) ^ 3 * κ
        have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) δ,
            HasDerivAt Fint
              ((Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2 + (1 - s / δ) ^ 2 * κ) s := fun s _ ↦ by
          have h1 := ((hasDerivAt_id' s).const_mul ((Module.finrank ℝ E : ℝ) * (1 / δ) ^ 2))
          have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / δ) (-(1 / δ)) s := by
            simpa only [zero_sub] using
              (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).div_const δ)
          have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t / δ) ^ 3)
              (3 * (1 - s / δ) ^ 2 * (-(1 / δ))) s := by
            simpa only [Nat.add_one_sub_one, Nat.cast_ofNat] using h2.fun_pow 3
          refine (h1.fun_sub ((h3.const_mul (δ / 3)).mul_const κ)).congr_deriv ?_
          simp only [one_div, inv_pow]; field_simp [hδ_pos.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_rhs]
        dsimp only [Fint]
        simp only [one_div, inv_pow, zero_div, sub_zero, one_pow, mul_zero,
          div_self hδ_pos.ne', sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul]
        field_simp [hδ_pos.ne']; ring

end CalabiRicciBarrier

/-! ### 4. Omori–Yau Laplace–Beltrami maximum principle under Ricci bounds -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Omori–Yau Laplace–Beltrami maximum principle under radial Ricci curvature decay.**
On a complete boundaryless `C^∞` Riemannian manifold `M`, suppose `G` is a PRS comparison function
and there exist `p : M`, `B > 0`, and `R₀ ≥ 0` such that along every unit-speed minimizing geodesic
`γ` from `p`, the radial Ricci curvature satisfies `-B² G(t) ≤ Ric(γ'(t), γ'(t))` for `t ≥ R₀`.
Then for every bounded-above `C²` function `u : M → ℝ` and every `ε > 0`, there exists `x : M`
with `sup u - ε < u x`, `‖grad u x‖ < ε`, and `Δ u x < ε`. -/
theorem exists_omoriYau_laplaceBeltrami_point_of_radialRicci_ge [CompleteSpace M]
    (p : M) {G : ℝ → ℝ} (hG : IsPRSComparisonFunction G) {B R₀ : ℝ} (hB : 0 < B) (hR₀ : 0 ≤ R₀)
    (hricci : ∀ (γ : ℝ → M) (L : ℝ), IsGeodesicCurve I γ → γ 0 = p →
      (∀ t : ℝ, ‖curveVelocity I γ t‖ = 1) →
      (∀ t ∈ Icc (0 : ℝ) L, dist p (γ t) = t) →
      ∀ t ∈ Icc R₀ L,
        -(B ^ 2) * G t ≤
          (leviCivitaConnection I M).ricciTensor (γ t) (curveVelocity I γ t)
            (curveVelocity I γ t))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧ laplaceBeltrami I u x < ε := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  have _ : Nonempty M := ⟨p⟩
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (Real.sqrt (G s))⁻¹)
  let φ : M → ℝ := fun x ↦ Φ (dist p x)
  have hφ_cont : Continuous φ :=
    (continuousOn_prsExpTransform hG).comp_continuous (continuous_const.dist continuous_id)
      fun x ↦ mem_Ici.mpr dist_nonneg
  have hφ_one : ∀ x, 1 ≤ φ x := fun x ↦ Real.one_le_exp
    (intervalIntegral.integral_nonneg dist_nonneg fun s _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hφ_lim : Tendsto φ (cocompact M) atTop :=
    (Real.tendsto_exp_atTop.comp hG.2.2.2.1).comp (tendsto_dist_left_cocompact_atTop p)
  set K₁ : Set M := closedBall p (R₀ + 1)
  have hK₁ : IsCompact K₁ := isCompact_closedBall p (R₀ + 1)
  have hG0_pos : 0 < G 0 := hG.2.1
  have hsqG0_pos : 0 < Real.sqrt (G 0) := Real.sqrt_pos.mpr hG0_pos
  let m : ℝ := Module.finrank ℝ E
  set M₁ : ℝ := 1 / Real.sqrt (G 0)
  set M₂ : ℝ := m / Real.sqrt (G 0) + (m + 1 / 3) * B + 1 / G 0
  refine exists_omoriYau_laplaceBeltrami_point_of_local_upperBarrier
    (M₁ := M₁) (M₂ := M₂) hK₁ hφ_cont hφ_one hφ_lim (by positivity)
    (fun q hq ↦ ?_) hu hubdd hε
  set L : ℝ := dist p q
  have hL_gt : R₀ + 1 < L := by
    simpa only [K₁, mem_closedBall, dist_comm, not_le] using hq
  have hL_pos : 0 < L := by linarith
  have hGL_pos : 0 < G L := hG.pos hL_pos.le
  have hsqGL_pos : 0 < Real.sqrt (G L) := Real.sqrt_pos.mpr hGL_pos
  set δ : ℝ := min 1 (1 / (B * Real.sqrt (G L)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  set κ : ℝ := B ^ 2 * G L
  obtain ⟨g, hg_c2, hg_q, hg_ge, hg_grad, hg_lap⟩ :=
    exists_smooth_dist_upperBarrier (I := I) p q (L := L) (δ := δ) (κ := κ) rfl hδ_pos
      (by linarith) fun γ hγ hγ0 hγ_sp hγ_min _ t ht ↦ by
        have hGt_le : G t ≤ G L :=
          hG.monotoneOn (mem_Ici.mpr (by linarith [ht.1])) hL_pos.le ht.2
        have h1 := hricci γ L hγ hγ0 hγ_sp hγ_min t ⟨by linarith [ht.1], ht.2⟩
        calc -κ = -(B ^ 2) * G L := by dsimp only [κ]; ring
          _ ≤ -(B ^ 2) * G t := by nlinarith [sq_nonneg B]
          _ ≤ _ := h1
  have hΦ_mono : MonotoneOn Φ (Ici 0) := fun a ha b hb hab ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hint : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ (Real.sqrt (G s))⁻¹) volume 0 r := fun r hr ↦
      ((hG.1.continuousOn.sqrt.inv₀ fun s hs ↦ (Real.sqrt_pos.mpr (hG.pos hs)).ne').mono
        (by rw [uIcc_of_le hr]; exact fun y hy ↦ hy.1)).intervalIntegrable
    have hint_ab : IntervalIntegrable (fun s ↦ (Real.sqrt (G s))⁻¹) volume a b :=
      (hint b hb).mono_set (by
        rw [uIcc_of_le hb, uIcc_of_le hab]; exact fun y hy ↦ ⟨ha.trans hy.1, hy.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint a ha) hint_ab
    have hnn : 0 ≤ ∫ s in a..b, (Real.sqrt (G s))⁻¹ :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
    linarith
  obtain ⟨hφg_c2, hgrad_b, hlap_b⟩ := prsExpTransform_comp_grad_laplace_le hG hg_c2
    (hg_q.symm ▸ hL_pos) hg_grad hg_lap
  refine ⟨Φ ∘ g, hφg_c2, by simp [φ, hg_q, L], ?_, ?_, ?_⟩
  · filter_upwards [hg_ge] with x hx
    exact hΦ_mono dist_nonneg (dist_nonneg.trans hx) hx
  · rw [hg_q] at hgrad_b
    exact hgrad_b.trans (div_le_div_of_nonneg_left zero_le_one hsqG0_pos
      (Real.sqrt_le_sqrt (hG.zero_le hL_pos.le)))
  · rw [hg_q] at hlap_b
    have h1_div_δ : 1 / δ ≤ 1 + B * Real.sqrt (G L) := by
      dsimp only [δ]
      rcases min_cases (1 : ℝ) (1 / (B * Real.sqrt (G L))) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, div_one]; linarith [mul_pos hB hsqGL_pos]
      · rw [h, one_div_one_div]; linarith
    have hδ_mul_κ : δ * κ ≤ B * Real.sqrt (G L) := by
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (1 / (B * Real.sqrt (G L))))
        (show 0 ≤ κ by positivity)
      have hsq : (Real.sqrt (G L)) ^ 2 = G L := Real.sq_sqrt hGL_pos.le
      have heq : 1 / (B * Real.sqrt (G L)) * κ = B * Real.sqrt (G L) := by
        dsimp only [κ]; field_simp [hB.ne', hsqGL_pos.ne']; nlinarith [hsq]
      linarith
    have hm_nn : 0 ≤ m := Nat.cast_nonneg _
    have hterm1 : (m / δ + δ * κ / 3) / Real.sqrt (G L) ≤
        m / Real.sqrt (G 0) + (m + 1 / 3) * B := by
      have hm_div : m / δ ≤ m * (1 + B * Real.sqrt (G L)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1_div_δ hm_nn
      have hdiv := div_le_div_of_nonneg_right
        (show m / δ + δ * κ / 3 ≤ m + (m + 1 / 3) * (B * Real.sqrt (G L)) by linarith)
        hsqGL_pos.le
      have hsimp : (m + (m + 1 / 3) * (B * Real.sqrt (G L))) / Real.sqrt (G L) =
          m / Real.sqrt (G L) + (m + 1 / 3) * B := by field_simp [hsqGL_pos.ne']
      have hinv_le : m / Real.sqrt (G L) ≤ m / Real.sqrt (G 0) :=
        div_le_div_of_nonneg_left hm_nn hsqG0_pos (Real.sqrt_le_sqrt (hG.zero_le hL_pos.le))
      linarith
    have hterm2 : (1 : ℝ) ^ 2 / G L ≤ 1 / G 0 := by
      simpa only [one_pow] using
        div_le_div_of_nonneg_left zero_le_one hG0_pos (hG.zero_le hL_pos.le)
    dsimp only [M₂]; linarith

/-- **Omori–Yau Laplace–Beltrami maximum principle under a uniform Ricci lower bound.**
On a nonempty complete boundaryless `C^∞` Riemannian manifold `M` satisfying `Ric(v, v) ≥ -K ‖v‖²`
for some `K : ℝ`, every bounded-above `C²` function `u : M → ℝ` admits for each `ε > 0` a point
`x` with `sup u - ε < u x`, `‖grad u x‖ < ε`, and `Δ u x < ε`. -/
theorem exists_omoriYau_laplaceBeltrami_point_of_ricci_ge [CompleteSpace M] [Nonempty M]
    {K : ℝ}
    (hricci : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧ laplaceBeltrami I u x < ε := by
  obtain ⟨p⟩ := ‹Nonempty M›
  set B : ℝ := Real.sqrt (max K 1)
  have hmax_pos : 0 < max K 1 := zero_lt_one.trans_le (le_max_right K 1)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hmax_pos
  have hG := isPRSComparisonFunction_iteratedLogPRSKernel 0
  refine exists_omoriYau_laplaceBeltrami_point_of_radialRicci_ge p hG hB_pos le_rfl
    (fun γ L _ _ hγ_sp _ t ht ↦ ?_) hu hubdd hε
  have hG_ge : 1 ≤ Real.iteratedLogPRSKernel 0 t :=
    (Real.one_le_iteratedLogPRSKernel_zero 0).trans (hG.zero_le ht.1)
  have hB_sq : B ^ 2 = max K 1 := Real.sq_sqrt hmax_pos.le
  have hK_le : K ≤ B ^ 2 * Real.iteratedLogPRSKernel 0 t := by
    rw [hB_sq]; exact (le_max_left K 1).trans (le_mul_of_one_le_right hmax_pos.le hG_ge)
  have hricci_t := hricci (γ t) (curveVelocity I γ t)
  rw [hγ_sp t, one_pow, mul_one] at hricci_t
  linarith

/-- **Omori–Yau Laplace–Beltrami maximum principle under nonnegative Ricci curvature.** -/
theorem exists_omoriYau_laplaceBeltrami_point_of_ricci_nonneg [CompleteSpace M] [Nonempty M]
    (hricci : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : M,
      sSup (range u) - ε < u x ∧ ‖mgradient I u x‖ < ε ∧ laplaceBeltrami I u x < ε :=
  exists_omoriYau_laplaceBeltrami_point_of_ricci_ge (K := 0)
    (fun x v ↦ by simpa only [neg_zero, zero_mul] using hricci x v) hu hubdd hε

/-- **Sequence form of the Omori–Yau Laplace–Beltrami maximum principle under a uniform Ricci lower
bound.** -/
theorem exists_omoriYau_laplaceBeltrami_sequence_of_ricci_ge [CompleteSpace M] [Nonempty M]
    {K : ℝ}
    (hricci : ∀ (x : M) (v : TangentSpace I x),
      -K * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hubdd : BddAbove (range u)) :
    ∃ xSeq : ℕ → M, ∀ k : ℕ, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u (xSeq k) ∧
        ‖mgradient I u (xSeq k)‖ < 1 / (k : ℝ) ∧
        laplaceBeltrami I u (xSeq k) < 1 / (k : ℝ) := by
  have hex : ∀ k : ℕ, ∃ x : M, 1 ≤ k →
      sSup (range u) - 1 / (k : ℝ) < u x ∧ ‖mgradient I u x‖ < 1 / (k : ℝ) ∧
        laplaceBeltrami I u x < 1 / (k : ℝ) := fun k ↦
    if hk : 1 ≤ k then
      let ⟨x, hx⟩ := exists_omoriYau_laplaceBeltrami_point_of_ricci_ge hricci hu hubdd
        (ε := 1 / (k : ℝ)) (by positivity)
      ⟨x, fun _ ↦ hx⟩
    else ⟨Classical.arbitrary M, fun h ↦ absurd h hk⟩
  exact ⟨fun k ↦ (hex k).choose, fun k hk ↦ (hex k).choose_spec hk⟩

end MainTheorems

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

/-- **Positive witness on `ℝ²`.** On flat `EuclideanSpace ℝ (Fin 2)` (non-compact, complete,
`Ric = 0`), the concrete non-constant bounded-above smooth function `u(x) = -(1 + ‖x‖²)⁻¹`
satisfies the Omori–Yau Laplace–Beltrami sequence conclusion. -/
theorem exists_omoriYau_laplaceBeltrami_sequence_euclideanSpace_two :
    let F := EuclideanSpace ℝ (Fin 2)
    let u : F → ℝ := fun x ↦ -(1 + ‖x‖ ^ 2)⁻¹
    ¬ CompactSpace F ∧
      (∀ (x : F) (v : TangentSpace 𝓘(ℝ, F) x),
        (leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x v v = 0) ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 u ∧
      BddAbove (range u) ∧
      u 0 < u (EuclideanSpace.single 0 1) ∧
      ∃ xSeq : ℕ → F, ∀ k : ℕ, 1 ≤ k →
        sSup (range u) - 1 / (k : ℝ) < u (xSeq k) ∧
          ‖mgradient 𝓘(ℝ, F) u (xSeq k)‖ < 1 / (k : ℝ) ∧
          laplaceBeltrami 𝓘(ℝ, F) u (xSeq k) < 1 / (k : ℝ) := by
  let F := EuclideanSpace ℝ (Fin 2)
  let u : F → ℝ := fun x ↦ -(1 + ‖x‖ ^ 2)⁻¹
  have hnoncomp : ¬ CompactSpace F := not_compactSpace_iff.mpr inferInstance
  have hricci0 : ∀ (x : F) (v : TangentSpace 𝓘(ℝ, F) x),
      (leviCivitaConnection 𝓘(ℝ, F) F).ricciTensor x v v = 0 := fun x v ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space]; rfl
  have hu_sm : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) 2 u :=
    ((contDiff_const.add (contDiff_norm_sq ℝ (E := F) (n := 2))).inv
      fun x ↦ by positivity).neg.contMDiff
  have hu_bdd : BddAbove (range u) := ⟨0, by
    rintro _ ⟨x, rfl⟩; exact neg_nonpos.mpr (inv_nonneg.mpr (by positivity))⟩
  have hu_nonconst : u 0 < u (EuclideanSpace.single 0 1) := by
    have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : F)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have h0 : u 0 = -1 := by simp [u]
    have h1 : u (EuclideanSpace.single 0 (1 : ℝ)) = -(1 / 2 : ℝ) := by
      dsimp only [u]; rw [hn]; norm_num
    linarith
  have hseq := exists_omoriYau_laplaceBeltrami_sequence_of_ricci_ge (I := 𝓘(ℝ, F)) (M := F)
    (K := 0) (fun x v ↦ by rw [hricci0 x v]; simp) hu_sm hu_bdd
  exact ⟨hnoncomp, hricci0, hu_sm, hu_bdd, hu_nonconst, hseq⟩

/-- **Sharpness witness on the incomplete interval `(0, 1)`.** Equipped with the restricted
Euclidean Riemannian metric on `⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ` (whose induced Riemannian
distance coincides with the ambient Euclidean metric), `Ric = 0` everywhere, the coordinate
function `u(x) = x` is smooth and bounded above by `1`, yet `‖grad u‖ = 1` everywhere so no
point satisfies the Omori–Yau gradient bound for `ε = 1 / 2` (witnessing incompleteness). -/
theorem not_exists_omoriYau_laplaceBeltrami_point_Ioo :
    let U : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let _ : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      instRiemannianBundleOpen U
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
        (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
      instIsContMDiffRiemannianBundleOpen U
    let u : U → ℝ := fun x ↦ x.1
    Nonempty U ∧ IsRiemannianManifold 𝓘(ℝ, ℝ) U ∧ ¬ CompleteSpace U ∧
      (∀ (x : U) (v : TangentSpace 𝓘(ℝ, ℝ) x),
        (leviCivitaConnection 𝓘(ℝ, ℝ) U).ricciTensor x v v = 0) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 u ∧
      BddAbove (range u) ∧
      (∀ x : U, ‖mgradient 𝓘(ℝ, ℝ) u x‖ = 1) ∧
      ¬ ∃ x : U,
        sSup (range u) - (1 / 2 : ℝ) < u x ∧
          ‖mgradient 𝓘(ℝ, ℝ) u x‖ < (1 / 2 : ℝ) ∧
          laplaceBeltrami 𝓘(ℝ, ℝ) u x < (1 / 2 : ℝ) := by
  let U : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let _ : RiemannianBundle (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instRiemannianBundleOpen U
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
      (fun x : U ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    instIsContMDiffRiemannianBundleOpen U
  let u : U → ℝ := fun x ↦ x.1
  have hne : Nonempty U := ⟨⟨(1 / 2 : ℝ), mem_Ioo.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hriem : IsRiemannianManifold 𝓘(ℝ, ℝ) U :=
    U.isRiemannianManifold_of_convex (convex_Ioo (0 : ℝ) 1)
  have hricci0 : ∀ (x : U) (v : TangentSpace 𝓘(ℝ, ℝ) x),
      (leviCivitaConnection 𝓘(ℝ, ℝ) U).ricciTensor x v v = 0 := fun x _ ↦ by
    rw [CovariantDerivative.ricciTensor_eq_zero_of_finrank_le_one _ x (by simp)]; rfl
  have hu_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 u := contMDiff_subtype_val (U := U)
  have hu_bdd : BddAbove (range u) := ⟨1, by rintro _ ⟨x, rfl⟩; exact x.2.2.le⟩
  have hgrad_norm : ∀ x : U, ‖mgradient 𝓘(ℝ, ℝ) u x‖ = 1 := fun x ↦ by
    set g := mgradient 𝓘(ℝ, ℝ) u x
    let e₁ : TangentSpace 𝓘(ℝ, ℝ) x := (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm (1 : ℝ)
    have h1 : tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x e₁ =
        (1 : TangentSpace 𝓘(ℝ, ℝ) (x : ℝ)) :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).apply_symm_apply (1 : ℝ)
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_tangentSpace_open U x e₁, h1, norm_tangentSpace_vectorSpace]
      change |(1 : ℝ)| = 1; norm_num
    have hinner1 : inner ℝ g e₁ = 1 := by
      rw [inner_mgradient]
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x e₁ = (1 : ℝ)
      rw [mfderiv_subtype_val]; exact h1
    have hge1 : 1 ≤ ‖g‖ := by
      have hcs := abs_real_inner_le_norm g e₁
      rwa [hinner1, abs_one, he₁_norm, mul_one] at hcs
    have hle1 : ‖g‖ ≤ 1 := by
      have hsq : ‖g‖ ^ 2 = inner ℝ g g := (real_inner_self_eq_norm_sq g).symm
      rw [inner_mgradient] at hsq
      change ‖g‖ ^ 2 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) x g at hsq
      rw [mfderiv_subtype_val] at hsq
      let gx : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) (x : ℝ)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x g)
      have hnorm_eq : ‖g‖ = |gx| :=
        (norm_tangentSpace_open U x g).trans (norm_tangentSpace_vectorSpace)
      nlinarith [show ‖g‖ ^ 2 = gx from hsq, le_abs_self gx]
    exact le_antisymm hle1 hge1
  have hnot_ex : ¬ ∃ x : U,
      sSup (range u) - (1 / 2 : ℝ) < u x ∧
        ‖mgradient 𝓘(ℝ, ℝ) u x‖ < (1 / 2 : ℝ) ∧
        laplaceBeltrami 𝓘(ℝ, ℝ) u x < (1 / 2 : ℝ) := by
    rintro ⟨x, -, hx_grad, -⟩; rw [hgrad_norm x] at hx_grad; norm_num at hx_grad
  have hnot_comp : ¬ CompleteSpace U := fun hcomp ↦ by
    let _ := hcomp; let _ := hriem
    obtain ⟨x, hx⟩ := exists_omoriYau_laplaceBeltrami_point_of_ricci_ge
      (I := 𝓘(ℝ, ℝ)) (M := U) (K := 0) (fun x v ↦ by rw [hricci0 x v]; simp)
      hu_sm hu_bdd (ε := 1 / 2) (by norm_num)
    exact hnot_ex ⟨x, hx⟩
  exact ⟨hne, hriem, hnot_comp, hricci0, hu_sm, hu_bdd, hgrad_norm, hnot_ex⟩

end Witnesses

end RiemannianGeometry
