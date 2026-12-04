/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowComparison
public import TauCeti.Geometry.Manifold.Riemannian.Circle

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Geometry.GeometricFlow.GeodesicVariation
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Ricci Flow Distance Distortion and Backward Heat Uniqueness

This module provides canonical results for Ricci-flow distance distortion and backward heat
uniqueness, together with corollaries and witnesses/sharpness counterexamples under standard Lean
axioms:

1. **Analytical prerequisites**:
   - `IsBackwardHeatSolutionOn.eq_of_eq_terminal`: uniqueness of backward heat solutions on
     `(0, t̂]` via the parabolic maximum principle.
   - `metricDist_le_exp_mul_of_ricci_le`: backward distance comparison under an upper Ricci bound
     `Ric_{g(τ)} ≤ K g(τ)` along Ricci flow.
   - `tendsto_metricDist_nhdsGT_zero_of_smoothRicciFlow`: right-continuity `d_{g(s)} → d_{g(0)}`
     as `s → 0⁺` for a Ricci flow smooth on `[0, T]` (`0 < T`).
2. **Perelman–Kleiner–Lott lower distance distortion**:
   - `ricciFlow_lower_distance_distortion` (Perelman 2002, Lemma 8.3(b); Kleiner–Lott 2008,
     Lemma 27.8): uniform lower distance distortion `d_s - C'(√t - √s) ≤ d_t` under `|Rm| < A / t`.
3. **Distance, diameter, and ball volume consequences**:
   - `ricciFlow_twoSided_distance_distortion`: two-sided distance distortion combining
     `ricciFlow_lower_distance_distortion` with `metricDist_le_exp_mul`.
   - `ricciFlow_lower_distance_distortion_Icc`: extension of lower distance distortion down to
     `s = 0` when the flow is smooth on `(0, T]` and `[0, T]`.
   - `exists_uniform_metricDist_le_of_rmBound`: uniform diameter bound on `(0, T]`.
   - `exists_ball_volume_lower_bounds_of_rmBound`: uniform geodesic ball volume lower bounds
     `Vol(B(x, 1)) ≥ v₀` and `Vol(B(x, √t)) > A' t^{n/2}`.
4. **Witness & sharpness counterexample**:
   - `circle_static_ricciFlow_distance_and_heat_witness`: static flat Ricci flow and constant
     backward heat solution on `Circle`.
   - `circle_shrinking_nonRicciFlow_distance_sharpness`: exponentially expanding non-Ricci-flow
     metric family `e^{2t} g_{S¹}` on `Circle` with `Rm ≡ 0` and `Ric ≡ 0 ≥ 0` that fails the
     Ricci flow PDE and violates upper distance distortion `d_t ≤ d_s`.

## Main declarations

All public declarations live in
`namespace PaperLib.Geometry.GeometricFlowsMinMax.RicciHeatKernel`:

* Analytical prerequisites:
  `IsBackwardHeatSolutionOn.eq_of_eq_terminal`, `metricDist_le_exp_mul_of_ricci_le`,
  `tendsto_metricDist_nhdsGT_zero_of_smoothRicciFlow`
* Lower distance distortion:
  `ricciFlow_lower_distance_distortion`
* Distance, diameter, and ball volume consequences:
  `ricciFlow_twoSided_distance_distortion`, `ricciFlow_lower_distance_distortion_Icc`,
  `exists_uniform_metricDist_le_of_rmBound`, `exists_ball_volume_lower_bounds_of_rmBound`
* Sharpness counterexample:
  `circle_shrinking_nonRicciFlow_distance_sharpness`

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Geom. Topol. 12(5) (2008), 2587–2855,
  DOI: 10.2140/gt.2008.12.2587.
* G. Perelman, *The entropy formula for the Ricci flow and its geometric applications*,
  arXiv:math/0211159 (2002).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  Riemannian.Tensor Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.GeometricFlowsMinMax.RicciHeatKernel

/-! ### 1. Structural Prerequisites under Standard Lean Axioms -/

section Prerequisites

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Uniqueness of backward heat solutions on `(0, t̂]`**:
two smooth backward heat solutions on `(0, t̂]` with the same terminal data at `t̂` coincide
everywhere on `(0, t̂] × M`. -/
theorem IsBackwardHeatSolutionOn.eq_of_eq_terminal [I.Boundaryless] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {F₁ F₂ : ℝ → M → ℝ} {t_hat : ℝ}
    (hF₁ : IsBackwardHeatSolutionOn g F₁ (Ioc 0 t_hat))
    (hF₂ : IsBackwardHeatSolutionOn g F₂ (Ioc 0 t_hat))
    (hterm : ∀ y : M, F₁ t_hat y = F₂ t_hat y)
    {s : ℝ} (hs : s ∈ Ioc 0 t_hat) (x : M) :
    F₁ s x = F₂ s x := by
  have hsub_diff : IsBackwardHeatSolutionOn g (fun τ y ↦ F₁ τ y - F₂ τ y) (Ioc 0 t_hat) :=
    hF₁.sub hF₂
  have hbound := hsub_diff.abs_le_sSup hs.2 ((Icc_subset_Ioc_iff hs.2).mpr ⟨hs.1, le_rfl⟩) x
  have hrange : (Set.range fun y : M ↦ |F₁ t_hat y - F₂ t_hat y|) = {0} := by
    ext r
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩; simp [hterm y]
    · rintro rfl; exact ⟨x, by simp [hterm x]⟩
  rw [hrange, csSup_singleton] at hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-- **Backward distance comparison under an upper Ricci bound along Ricci flow**:
if `∂_t g = -2 Ric` and `Ric_{g(τ)} ≤ K g(τ)` on `[s, t]`, then
`d_{g(s)}(x, y) ≤ exp(K (t - s)) d_{g(t)}(x, y)`. -/
theorem metricDist_le_exp_mul_of_ricci_le [T2Space M] [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hg : IsSmoothRicciFlowOn g U)
    {s t K : ℝ} (hst : s ≤ t) (hsub : Icc s t ⊆ U)
    (hric : ∀ τ ∈ Icc s t, ∀ (x : M) (v : TangentSpace I x),
      metricRicciCLM (g τ) x v v ≤ K * (g τ).inner x v v)
    (x y : M) :
    metricDist I (g s) x y ≤ Real.exp (K * (t - s)) * metricDist I (g t) x y := by
  have hinner_le : ∀ (z : M) (v : TangentSpace I z),
      (g s).inner z v v ≤ Real.exp (2 * K * (t - s)) * (g t).inner z v v := by
    intro z v
    let φ : ℝ → ℝ := fun τ ↦ Real.exp (2 * K * (τ - s)) * (g τ).inner z v v
    have hderiv : ∀ τ ∈ Icc s t, HasDerivAt φ
        (Real.exp (2 * K * (τ - s)) *
          (2 * K * (g τ).inner z v v - 2 * metricRicciCLM (g τ) z v v)) τ := fun τ hτ ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * K * (r - s)))
          (Real.exp (2 * K * (τ - s)) * (2 * K)) τ :=
        (((hasDerivAt_id' τ).sub_const s).const_mul (2 * K)).exp.congr_deriv (by ring)
      have hg_deriv : HasDerivAt (fun r ↦ (g r).inner z v v)
          (-2 * metricRicciCLM (g τ) z v v) τ := by
        let _ : T2Space (WithMetric (g τ)) := (WithMetric.homeomorph (g τ)).symm.t2Space
        refine (hg.flow τ (hsub hτ) z v v).congr_deriv ?_
        rw [metricRicciCLM_eq_toNondegenerateMetric,
          ricciTensor_toNondegenerateMetric_eq_withMetric]
      exact (hexp.mul hg_deriv).congr_deriv (by ring)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
      (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le
        (by linarith [hric τ (interior_subset hτ) z v]))
    have hle := hmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
    dsimp only [φ] at hle
    rwa [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
  have hed_le :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
       Manifold.riemannianEDist I x y) ≤
      ENNReal.ofReal (Real.exp (K * (t - s))) *
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
         Manifold.riemannianEDist I x y) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hexp_pos : 0 < Real.exp (K * (t - s)) := Real.exp_pos _
    have hexp_ne : ENNReal.ofReal (Real.exp (K * (t - s))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hexp_pos).ne'
    have hdiv_lt : Manifold.riemannianEDist I x y <
        c / ENNReal.ofReal (Real.exp (K * (t - s))) := by
      rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hexp_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    obtain ⟨γ, hγ0, hγ1, hγ, hlen_t⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdiv_lt
    have hlen_s :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
         Manifold.pathELength I γ 0 1) ≤
        ENNReal.ofReal (Real.exp (K * (t - s))) * Manifold.pathELength I γ 0 1 := by
      have h1 : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
            ⟨(g s).toRiemannianMetric⟩
          Manifold.pathELength I γ 0 1) =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt ((g s).inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
          ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
      have h2 : Manifold.pathELength I γ 0 1 =
          ∫⁻ τ in Ioo (0 : ℝ) 1,
            ENNReal.ofReal (Real.sqrt ((g t).inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
        rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
        refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
        rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
          ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
      rw [h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun τ _ ↦ ?_
      rw [← ENNReal.ofReal_mul hexp_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsqrt_le := Real.sqrt_le_sqrt (hinner_le (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))
      rw [Real.sqrt_mul (Real.exp_pos _).le] at hsqrt_le
      have hexp_sqrt : Real.sqrt (Real.exp (2 * K * (t - s))) = Real.exp (K * (t - s)) := by
        rw [show 2 * K * (t - s) = ((2 : ℕ) : ℝ) * (K * (t - s)) by push_cast; ring,
          Real.exp_nat_mul, Real.sqrt_sq hexp_pos.le]
      rwa [hexp_sqrt] at hsqrt_le
    have hds_le : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
          ⟨(g s).toRiemannianMetric⟩
        Manifold.riemannianEDist I x y) ≤ c := by
      have hpath : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
            ⟨(g s).toRiemannianMetric⟩
          Manifold.riemannianEDist I x y) ≤
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
           Manifold.pathELength I γ 0 1) := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g s).toRiemannianMetric⟩
        exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
      have hmul_lt :
          ENNReal.ofReal (Real.exp (K * (t - s))) * Manifold.pathELength I γ 0 1 < c := by
        have hlt' := (ENNReal.lt_div_iff_mul_lt
          (Or.inl hexp_ne) (Or.inl ENNReal.ofReal_ne_top)).mp hlen_t
        rwa [mul_comm] at hlt'
      exact (hpath.trans hlen_s).trans hmul_lt.le
    exact (hds_le.trans_lt hc2).false
  rw [metricDist_def, metricDist_def]
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    Bundle.instIsContinuousRiemannianBundle (g t).toContinuousRiemannianMetric
  have hne_t : Manifold.riemannianEDist I x y ≠ ⊤ := TauCeti.Manifold.riemannianEDist_ne_top I x y
  have hmul_ne : ENNReal.ofReal (Real.exp (K * (t - s))) * Manifold.riemannianEDist I x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_t
  have htoReal := ENNReal.toReal_mono hmul_ne hed_le
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal

private lemma abs_metricRicciCLM_le_sqrt_ricciNormSq [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (z : M) (v : TangentSpace I z) :
    |metricRicciCLM g z v v| ≤ Real.sqrt (metricRicciNormSq g z) * g.inner z v v := by
  let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I z)
  have hnorm_sq : g.inner z v v = ∑ i, ⟪b i, v⟫_ℝ ^ 2 := by
    change inner ℝ v v = _; rw [real_inner_self_eq_norm_sq, ← b.sum_sq_inner_left v]
    simp_rw [real_inner_comm]
  have hric_norm : metricRicciNormSq g z = ∑ i, ∑ j, (metricRicciCLM g z (b i) (b j)) ^ 2 := by
    rw [metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) z,
      bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) z, sq]
  have hv : v = ∑ i, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have heval : metricRicciCLM g z v v =
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) × Fin (Module.finrank ℝ (TangentSpace I z)),
        (⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ) * metricRicciCLM g z (b p.1) (b p.2) := by
    conv_lhs => rw [hv]
    rw [map_sum, Fintype.sum_prod_type]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun p : Fin (Module.finrank ℝ (TangentSpace I z)) ×
        Fin (Module.finrank ℝ (TangentSpace I z)) ↦ ⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ)
    (g := fun p ↦ metricRicciCLM g z (b p.1) (b p.2))
  have hsum_v :
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) × Fin (Module.finrank ℝ (TangentSpace I z)),
        (⟪b p.1, v⟫_ℝ * ⟪b p.2, v⟫_ℝ) ^ 2 = (g.inner z v v) ^ 2 := by
    rw [Fintype.sum_prod_type, hnorm_sq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_r :
      ∑ p : Fin (Module.finrank ℝ (TangentSpace I z)) × Fin (Module.finrank ℝ (TangentSpace I z)),
        (metricRicciCLM g z (b p.1) (b p.2)) ^ 2 = metricRicciNormSq g z := by
    rw [Fintype.sum_prod_type, hric_norm]
  rw [← heval, hsum_v, hsum_r] at hcs
  have hric_nn : 0 ≤ metricRicciNormSq g z := by
    rw [hric_norm]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hinner_nn : 0 ≤ g.inner z v v := real_inner_self_nonneg (x := v)
  have hsq : |metricRicciCLM g z v v| ^ 2 ≤
      (Real.sqrt (metricRicciNormSq g z) * g.inner z v v) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hric_nn, mul_comm]; exact hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hinner_nn)] at hsqrt

/-- **Right-continuity of intrinsic distance at `t = 0`** for a smooth Ricci flow on a compact
connected manifold over `[0, T]` (`0 < T`). -/
theorem tendsto_metricDist_nhdsGT_zero_of_smoothRicciFlow
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T : ℝ} (hT : 0 < T) (hg : IsSmoothRicciFlowOn g (Icc 0 T)) (x y : M) :
    Tendsto (fun s ↦ metricDist I (g s) x y) (𝓝[>] 0) (𝓝 (metricDist I (g 0) x y)) := by
  let φ : ℝ → ℝ := fun τ ↦ T * Real.sin τ ^ 2
  have hφ_mem : ∀ τ : ℝ, φ τ ∈ Icc 0 T := fun τ ↦
    ⟨mul_nonneg hT.le (sq_nonneg _), by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.sin_sq_le_one τ) hT.le⟩
  have hmap_sm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : ℝ × M ↦ (φ q.1, q.2)) :=
    ((contDiff_const.mul (Real.contDiff_sin.pow 2)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  have hgφ_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
        q.2 ((g (φ q.1)).inner q.2))
      (Set.univ ×ˢ Set.univ) :=
    hg.smooth.comp hmap_sm.contMDiffOn fun q _ ↦ ⟨hφ_mem q.1, mem_univ q.2⟩
  have hricφ_cont : Continuous (fun q : ℝ × M ↦ metricRicciNormSq (g (φ q.1)) q.2) := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact (contMDiffOn_metricRicciNormSq_family (g := fun τ ↦ g (φ τ))
      isOpen_univ hgφ_sm).continuousOn
  let ψ : ℝ → ℝ := fun t ↦ Real.arcsin (Real.sqrt (t / T))
  have hψ_cont : Continuous ψ :=
    Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_id.div_const T))
  have hcont_ric : ContinuousOn (fun q : ℝ × M ↦ metricRicciNormSq (g q.1) q.2)
      (Icc 0 T ×ˢ Set.univ) := by
    refine (hricφ_cont.comp
      ((hψ_cont.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr fun q hq ↦ ?_
    have h01 : q.1 / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hq.1.1 hT.le, (div_le_one hT).mpr hq.1.2⟩
    have hsq01 : Real.sqrt (q.1 / T) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg (q.1 / T)], Real.sqrt_le_one.mpr h01.2⟩
    dsimp only [Function.comp_apply, φ, ψ]
    rw [Real.sin_arcsin hsq01.1 hsq01.2, Real.sq_sqrt h01.1, mul_div_cancel₀ _ hT.ne']
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn hcont_ric).bddAbove
  set K : ℝ := Real.sqrt (max B 0)
  have hric_abs : ∀ τ ∈ Icc 0 T, ∀ (z : M) (v : TangentSpace I z),
      |metricRicciCLM (g τ) z v v| ≤ K * (g τ).inner z v v := fun τ hτ z v ↦ by
    have hle_B : metricRicciNormSq (g τ) z ≤ max B 0 :=
      (hB ⟨(τ, z), ⟨hτ, mem_univ z⟩, rfl⟩).trans (le_max_left _ _)
    have hinner_nn : 0 ≤ (g τ).inner z v v := by
      let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨(g τ).toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := v)
    exact (abs_metricRicciCLM_le_sqrt_ricciNormSq (g τ) z v).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_B) hinner_nn)
  have hlower : ∀ s ∈ Ioo 0 T,
      Real.exp (-K * s) * metricDist I (g 0) x y ≤ metricDist I (g s) x y := fun s hs ↦ by
    have h1 := metricDist_le_exp_mul_of_ricci_le hg hs.1.le (Icc_subset_Icc_right hs.2.le)
      (fun τ hτ z v ↦ (le_abs_self _).trans (hric_abs τ ⟨hτ.1, hτ.2.trans hs.2.le⟩ z v)) x y
    rw [sub_zero] at h1
    calc Real.exp (-K * s) * metricDist I (g 0) x y
        ≤ Real.exp (-K * s) * (Real.exp (K * s) * metricDist I (g s) x y) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = metricDist I (g s) x y := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  have hupper : ∀ s ∈ Ioo 0 T,
      metricDist I (g s) x y ≤ Real.exp (K * s) * metricDist I (g 0) x y := fun s hs ↦ by
    have h1 := metricDist_le_exp_mul (κ := -K) hg hs.1.le (Icc_subset_Icc_right hs.2.le)
      (fun τ hτ z v ↦ by
        have h := (abs_le.mp (hric_abs τ ⟨hτ.1, hτ.2.trans hs.2.le⟩ z v)).1
        linarith) x y
    simpa [show -K * (0 - s) = K * s by ring] using h1
  have hlim_lo : Tendsto (fun s ↦ Real.exp (-K * s) * metricDist I (g 0) x y)
      (𝓝[>] 0) (𝓝 (metricDist I (g 0) x y)) := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-K * s) * metricDist I (g 0) x y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun s ↦ Real.exp (K * s) * metricDist I (g 0) x y)
      (𝓝[>] 0) (𝓝 (metricDist I (g 0) x y)) := by
    have hc : Continuous (fun s : ℝ ↦ Real.exp (K * s) * metricDist I (g 0) x y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT) hlower)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT) hupper)

end Prerequisites

/-! ### 2. Perelman–Kleiner–Lott Lower Distance Distortion -/

section LowerDistanceDistortion

universe u v w

open PaperLib.Geometry.GeometricFlow.GeodesicVariation

private lemma contMDiff_unitTangentSection :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent 1
      (fun u : ℝ ↦ (⟨u, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) := by
  intro u
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa using contMDiffAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (c := (1 : ℝ))

private lemma metricDist_continuousOn_Icc_of_rmBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} {T A s t : ℝ} (hA : 0 < A) (hs : 0 < s) (htT : t ≤ T)
    (hsub : Ioc 0 T ⊆ U) (hg : IsSmoothRicciFlowOn g U)
    (hrm : ∀ τ ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g τ) x < A / τ) (x y : M) :
    ContinuousOn (fun τ ↦ metricDist I (g τ) x y) (Icc s t) := by
  set K₀ : ℝ := Real.sqrt (Module.finrank ℝ E) * (A / s)
  have hric_bd : ∀ τ ∈ Icc s t, ∀ (z : M) (v : TangentSpace I z),
      |metricRicciCLM (g τ) z v v| ≤ K₀ * (g τ).inner z v v := fun τ hτ z v ↦ by
    have hτ_mem : τ ∈ Ioc 0 T := ⟨hs.trans_le hτ.1, hτ.2.trans htT⟩
    have hrm_le : metricRmNorm (g τ) z ≤ A / s :=
      (hrm τ hτ_mem z).le.trans (div_le_div_of_nonneg_left hA.le hs hτ.1)
    have hinner_nn : 0 ≤ (g τ).inner z v v := by
      let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨(g τ).toRiemannianMetric⟩
      exact real_inner_self_nonneg (x := v)
    exact (abs_metricRicciCLM_le_sqrt_finrank_mul_metricRmNorm (g τ) z v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrm_le (Real.sqrt_nonneg _)) hinner_nn)
  intro τ₀ hτ₀
  have hsub_st : Icc s t ⊆ U := fun τ hτ ↦ hsub ⟨hs.trans_le hτ.1, hτ.2.trans htT⟩
  have hlo : ∀ τ ∈ Icc s t,
      Real.exp (-K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y ≤ metricDist I (g τ) x y := fun τ hτ ↦ by
    rcases le_total τ₀ τ with hle | hle
    · have h1 := metricDist_le_exp_mul_of_ricci_le hg hle
        ((Icc_subset_Icc hτ₀.1 hτ.2).trans hsub_st)
        (fun r hr z v ↦ (le_abs_self _).trans (hric_bd r ⟨hτ₀.1.trans hr.1, hr.2.trans hτ.2⟩ z v))
        x y
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      calc Real.exp (-K₀ * (τ - τ₀)) * metricDist I (g τ₀) x y
          ≤ Real.exp (-K₀ * (τ - τ₀)) * (Real.exp (K₀ * (τ - τ₀)) * metricDist I (g τ) x y) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = metricDist I (g τ) x y := by
            rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    · have h1 := metricDist_le_exp_mul (κ := -K₀) hg hle
        ((Icc_subset_Icc hτ.1 hτ₀.2).trans hsub_st)
        (fun r hr z v ↦ by
          have habs := (abs_le.mp (hric_bd r ⟨hτ.1.trans hr.1, hr.2.trans hτ₀.2⟩ z v)).1; linarith)
        x y
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      calc Real.exp (-K₀ * -(τ - τ₀)) * metricDist I (g τ₀) x y
          ≤ Real.exp (-K₀ * -(τ - τ₀)) *
              (Real.exp (-K₀ * (τ - τ₀)) * metricDist I (g τ) x y) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = metricDist I (g τ) x y := by
            rw [← mul_assoc, ← Real.exp_add, show -K₀ * -(τ - τ₀) + -K₀ * (τ - τ₀) = 0 by ring,
              Real.exp_zero, one_mul]
  have hhi : ∀ τ ∈ Icc s t,
      metricDist I (g τ) x y ≤ Real.exp (K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y := fun τ hτ ↦ by
    rcases le_total τ₀ τ with hle | hle
    · have h1 := metricDist_le_exp_mul (κ := -K₀) hg hle
        ((Icc_subset_Icc hτ₀.1 hτ.2).trans hsub_st)
        (fun r hr z v ↦ by
          have habs := (abs_le.mp (hric_bd r ⟨hτ₀.1.trans hr.1, hr.2.trans hτ.2⟩ z v)).1; linarith)
        x y
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      simpa [show -K₀ * (τ₀ - τ) = K₀ * (τ - τ₀) by ring] using h1
    · have h1 := metricDist_le_exp_mul_of_ricci_le hg hle
        ((Icc_subset_Icc hτ.1 hτ₀.2).trans hsub_st)
        (fun r hr z v ↦ (le_abs_self _).trans (hric_bd r ⟨hτ.1.trans hr.1, hr.2.trans hτ₀.2⟩ z v))
        x y
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      simpa [show K₀ * -(τ - τ₀) = K₀ * (τ₀ - τ) by ring] using h1
  have hlim_lo : Tendsto (fun τ ↦ Real.exp (-K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y)
      (𝓝[Icc s t] τ₀) (𝓝 (metricDist I (g τ₀) x y)) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.exp (-K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y) := by
      fun_prop
    simpa using (hc.continuousAt (x := τ₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim_hi : Tendsto (fun τ ↦ Real.exp (K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y)
      (𝓝[Icc s t] τ₀) (𝓝 (metricDist I (g τ₀) x y)) := by
    have hc : Continuous (fun τ : ℝ ↦ Real.exp (K₀ * |τ - τ₀|) * metricDist I (g τ₀) x y) := by
      fun_prop
    simpa using (hc.continuousAt (x := τ₀)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (Filter.eventually_of_mem self_mem_nhdsWithin hlo)
    (Filter.eventually_of_mem self_mem_nhdsWithin hhi)

private lemma barrier_le_of_continuousOn_Icc {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : ContinuousOn f (Icc s t))
    (hloc : ∀ τ₀ ∈ Ioc s t, ∀ᶠ τ in 𝓝[<] τ₀, f τ < f τ₀) : f s ≤ f t := by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {τ ∈ Icc s t | f τ ≤ f t}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddBelow S := ⟨s, fun _ hτ ↦ hτ.1.1⟩
  let τ₀ : ℝ := sInf S
  have hτ₀_mem : τ₀ ∈ S := hS_closed.csInf_mem ⟨t, ⟨⟨hst, le_rfl⟩, le_rfl⟩⟩ hS_bdd
  have hτ₀_gt : s < τ₀ := lt_of_le_of_ne hτ₀_mem.1.1 fun heq ↦ by
    have hfs_le : f s ≤ f t := heq ▸ hτ₀_mem.2; linarith
  obtain ⟨τ, hτ_lt, hτ_Ico⟩ :=
    ((hloc τ₀ ⟨hτ₀_gt, hτ₀_mem.1.2⟩).and (Ico_mem_nhdsLT hτ₀_gt)).exists
  have hle : τ₀ ≤ τ := csInf_le hS_bdd
    ⟨⟨hτ_Ico.1, hτ_Ico.2.le.trans hτ₀_mem.1.2⟩, hτ_lt.le.trans hτ₀_mem.2⟩
  linarith [hτ_Ico.2]

private lemma continuous_ricciCLM_along_geodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : M} (v : TangentSpace I p) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let γ := maximalGeodesic I M p v
    Continuous (fun u ↦ metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let γ := maximalGeodesic I M p v
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v
  have hγ_sm : ContMDiff 𝓘(ℝ) I 2 γ :=
    fun t ↦ hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt univ_mem
  have hvel_sm : ContMDiff 𝓘(ℝ) I.tangent 1
      (fun u ↦ TotalSpace.mk' E (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) :=
    (hγ_sm.contMDiff_tangentMap (m := 1) (by norm_num)).comp contMDiff_unitTangentSection
  have hric_sm : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun u ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (γ u) (ricciTensorCLM I M (γ u))) :=
    ((contMDiff_ricciTensorCLM I M).of_le (by norm_num)).comp (hγ_sm.of_le (by norm_num))
  have htot : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
      (fun u ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ u)
        (ricciTensorCLM I M (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1))) :=
    (hric_sm.clm_bundle_apply (F₂ := E →L[ℝ] ℝ) (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
      hvel_sm).clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hvel_sm
  have htot' : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
      (fun u ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ u)
        (metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u))) := by
    refine htot.congr fun u ↦ ?_
    congr 1
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) (γ u),
      curveVelocity_apply (I := I) (γ := γ) (t := u)]
    rfl
  rw [continuous_iff_continuousAt]
  intro u₀
  have h1 := htot' u₀
  rw [contMDiffAt_totalSpace_iff] at h1
  simpa using h1.2.continuousAt

private lemma ricci_integral_along_minimizing_geodesic_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {A τ₀ : ℝ} (hA : 0 < A) (hτ₀ : 0 < τ₀)
    (hrm : ∀ x : M, metricRmNorm g x < A / τ₀)
    {p : M} (v : TangentSpace I p) (hv : v ≠ 0)
    (hmin :
      let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g
      ‖v‖ₑ = riemannianEDist I p (riemannianExp I M p v)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g
    let γ := maximalGeodesic I M p v
    let C₁ : ℝ := 2 * ((Module.finrank ℝ E : ℝ) - 1) * smoothTransitionDerivBound ^ 2 +
      2 * Real.sqrt (Module.finrank ℝ E) * A
    (1 / ‖v‖) * ∫ u in (0 : ℝ)..1,
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
      C₁ / Real.sqrt τ₀ := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let γ := maximalGeodesic I M p v
  let L : ℝ := ‖v‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hv
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hspeed (u : ℝ) : g.inner (γ u) (curveVelocity I γ u) (curveVelocity I γ u) = L ^ 2 := by
    change inner ℝ (curveVelocity I γ u) (curveVelocity I γ u) = ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq,
      show ‖curveVelocity I γ u‖ = ‖v‖ from by
        have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (M := M) (p := p) (v := v)
          (t := u) (by rw [hgeo_int]; trivial)
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
  let K_ric : ℝ := Real.sqrt (Module.finrank ℝ E) * (A / τ₀)
  have hK_nn : 0 ≤ K_ric := by positivity
  have hric_pt (u : ℝ) :
      |metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)| ≤ K_ric * L ^ 2 := by
    have h1 := abs_metricRicciCLM_le_sqrt_finrank_mul_metricRmNorm g (γ u) (curveVelocity I γ u)
    rw [hspeed u] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrm (γ u)).le (Real.sqrt_nonneg _)) (sq_nonneg L))
  have hric_eq (u : ℝ) :
      metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) =
      (leviCivitaConnection I M).ricciTensor (γ u) (curveVelocity I γ u)
        (curveVelocity I γ u) := by
    rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) (γ u), ricciTensorCLM_apply]
  have hcont_ric : Continuous (fun u ↦
      metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) :=
    continuous_ricciCLM_along_geodesic g v
  have hint_ric : IntervalIntegrable (fun u ↦
      metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) volume 0 1 :=
    hcont_ric.intervalIntegrable 0 1
  have hsqrt_pos : 0 < Real.sqrt τ₀ := Real.sqrt_pos.mpr hτ₀
  have hdim_sub : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    linarith
  have hM₀_nn : 0 ≤ smoothTransitionDerivBound := smoothTransitionDerivBound_nonneg
  by_cases hL_le : L ≤ 2 * Real.sqrt τ₀
  · have hint_le : ∫ u in (0 : ℝ)..1,
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤ K_ric * L ^ 2 := by
      have h := intervalIntegral.integral_mono_on zero_le_one hint_ric intervalIntegrable_const
        fun u _ ↦ (le_abs_self _).trans (hric_pt u)
      simpa [sub_zero, smul_eq_mul] using h
    have h1 : (1 / L) * ∫ u in (0 : ℝ)..1,
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
        (2 * Real.sqrt (Module.finrank ℝ E) * A) / Real.sqrt τ₀ := by
      have hdiv_sq : Real.sqrt τ₀ / τ₀ = 1 / Real.sqrt τ₀ := by
        rw [div_eq_div_iff hτ₀.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hτ₀.le]
      calc (1 / L) * ∫ u in (0 : ℝ)..1,
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)
          ≤ (1 / L) * (K_ric * L ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hL_pos.le)
        _ = L * K_ric := by field_simp [hL_pos.ne']
        _ ≤ (2 * Real.sqrt τ₀) * K_ric := mul_le_mul_of_nonneg_right hL_le hK_nn
        _ = (2 * Real.sqrt (Module.finrank ℝ E) * A) * (Real.sqrt τ₀ / τ₀) := by
            dsimp only [K_ric]; field_simp [hτ₀.ne']
        _ = (2 * Real.sqrt (Module.finrank ℝ E) * A) / Real.sqrt τ₀ := by
            rw [hdiv_sq]; ring
    refine h1.trans (div_le_div_of_nonneg_right ?_ hsqrt_pos.le)
    nlinarith [sq_nonneg smoothTransitionDerivBound]
  · push Not at hL_le
    set α : ℝ := Real.sqrt τ₀ / L
    have hα0 : 0 < α := div_pos hsqrt_pos hL_pos
    have hα1 : α < 1 / 2 := (div_lt_iff₀ hL_pos).mpr (by linarith)
    have hmain := ricciTensor_integral_cutoff_le_of_minimizing hdim hv hmin hα0 hα1
    have hmain' : ∫ u in (0 : ℝ)..1, smoothCutoff α u ^ 2 *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
        ((Module.finrank ℝ E : ℝ) - 1) * (2 * smoothTransitionDerivBound ^ 2 / α) := by
      refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans_le hmain
      rw [hric_eq u]
    have hcont_cut : Continuous (fun u ↦ smoothCutoff α u ^ 2 *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) :=
      (((contDiff_smoothCutoff α).continuous.pow 2).mul hcont_ric)
    have hcont_rem : Continuous (fun u ↦ (1 - smoothCutoff α u ^ 2) *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) :=
      ((continuous_const.sub ((contDiff_smoothCutoff α).continuous.pow 2)).mul hcont_ric)
    have hsplit_fun : (fun u ↦ metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) =
        fun u ↦ smoothCutoff α u ^ 2 *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) +
          (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) := by
      ext u; ring
    have hint_cut : IntervalIntegrable (fun u ↦ smoothCutoff α u ^ 2 *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) volume 0 1 :=
      hcont_cut.intervalIntegrable 0 1
    have hint_rem : IntervalIntegrable (fun u ↦ (1 - smoothCutoff α u ^ 2) *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) volume 0 1 :=
      hcont_rem.intervalIntegrable 0 1
    have hrem_bd : ∫ u in (0 : ℝ)..1, (1 - smoothCutoff α u ^ 2) *
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
        2 * α * (K_ric * L ^ 2) := by
      have hα_le : α ≤ 1 - α := by linarith
      have h1α_le : 1 - α ≤ 1 := by linarith
      have hr1 := hcont_rem.intervalIntegrable (μ := volume) 0 α
      have hr2 := hcont_rem.intervalIntegrable (μ := volume) α (1 - α)
      have hr3 := hcont_rem.intervalIntegrable (μ := volume) (1 - α) 1
      have hsplit : ∫ u in (0 : ℝ)..1, (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) =
          (∫ u in (0 : ℝ)..α, (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) +
          (∫ u in α..(1 - α), (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) +
          (∫ u in (1 - α)..1, (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hr1.trans hr2) hr3,
          ← intervalIntegral.integral_add_adjacent_intervals hr1 hr2]
      have hpt_rem : ∀ u : ℝ, (1 - smoothCutoff α u ^ 2) *
          metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤ K_ric * L ^ 2 := by
        intro u; obtain ⟨hc0, hc1⟩ := smoothCutoff_mem_Icc α u
        have hsq0 : 0 ≤ 1 - smoothCutoff α u ^ 2 := by nlinarith
        have hsq1 : 1 - smoothCutoff α u ^ 2 ≤ 1 := by nlinarith
        have hric_le : metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
            K_ric * L ^ 2 := (le_abs_self _).trans (hric_pt u)
        exact (mul_le_mul_of_nonneg_left hric_le hsq0).trans
          ((mul_le_mul_of_nonneg_right hsq1 (mul_nonneg hK_nn (sq_nonneg L))).trans (one_mul _).le)
      have hI1 : ∫ u in (0 : ℝ)..α, (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
          α * (K_ric * L ^ 2) := by
        simpa [sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
          intervalIntegral.integral_mono_on hα0.le hr1 intervalIntegrable_const fun u _ ↦ hpt_rem u
      have hI2 : ∫ u in α..(1 - α), (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) = 0 := by
        have hz : ∀ u ∈ uIoc α (1 - α), (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) = 0 := fun u hu ↦ by
          rw [uIoc_of_le hα_le] at hu; rw [smoothCutoff_eq_one_of_mem hα0 hu.1.le hu.2]; simp
        rw [intervalIntegral.integral_congr_ae (ae_of_all _ hz), intervalIntegral.integral_zero]
      have hI3 : ∫ u in (1 - α)..1, (1 - smoothCutoff α u ^ 2) *
            metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
          α * (K_ric * L ^ 2) := by
        simpa [show 1 - (1 - α) = α by ring, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
          intervalIntegral.integral_mono_on h1α_le hr3 intervalIntegrable_const fun u _ ↦ hpt_rem u
      rw [hsplit, hI2, add_zero]; linarith
    have hsum_le : ∫ u in (0 : ℝ)..1,
        metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u) ≤
        ((Module.finrank ℝ E : ℝ) - 1) * (2 * smoothTransitionDerivBound ^ 2 / α) +
          2 * α * (K_ric * L ^ 2) := by
      rw [hsplit_fun, intervalIntegral.integral_add hint_cut hint_rem]
      exact add_le_add hmain' hrem_bd
    have hdiv_sq : Real.sqrt τ₀ / τ₀ = 1 / Real.sqrt τ₀ := by
      rw [div_eq_div_iff hτ₀.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hτ₀.le]
    calc (1 / L) * ∫ u in (0 : ℝ)..1,
          metricRicciCLM g (γ u) (curveVelocity I γ u) (curveVelocity I γ u)
        ≤ (1 / L) * (((Module.finrank ℝ E : ℝ) - 1) * (2 * smoothTransitionDerivBound ^ 2 / α) +
            2 * α * (K_ric * L ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hL_pos.le)
      _ = 2 * ((Module.finrank ℝ E : ℝ) - 1) * smoothTransitionDerivBound ^ 2 / Real.sqrt τ₀ +
            2 * Real.sqrt (Module.finrank ℝ E) * A * (Real.sqrt τ₀ / τ₀) := by
          dsimp only [α, K_ric]; field_simp [hL_pos.ne', hsqrt_pos.ne', hτ₀.ne']
      _ = (2 * ((Module.finrank ℝ E : ℝ) - 1) * smoothTransitionDerivBound ^ 2 +
            2 * Real.sqrt (Module.finrank ℝ E) * A) / Real.sqrt τ₀ := by
          rw [hdiv_sq]; ring

private lemma contDiffOn_inner_along_geodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hg : IsSmoothRicciFlowOn g U)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : M} (v : TangentSpace I p) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle g₀
    let γ := maximalGeodesic I M p v
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦
      (g q.1).inner (γ q.2) (mfderiv 𝓘(ℝ, ℝ) I γ q.2 1) (mfderiv 𝓘(ℝ, ℝ) I γ q.2 1))
      (U ×ˢ Set.univ) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let γ := maximalGeodesic I M p v
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v
  have hγ_sm : ContMDiff 𝓘(ℝ) I 2 γ :=
    fun t ↦ hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt univ_mem
  have hg_1 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ) := hg.smooth.of_le (by norm_num)
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 (Prod.fst : ℝ × ℝ → ℝ) :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff
  have h1 := hg_1.comp
    ((hfst.contMDiffOn (s := U ×ˢ Set.univ)).prodMk
      ((hγ_sm.of_le (by norm_num)).comp hsnd).contMDiffOn)
    (fun (q : ℝ × ℝ) hq ↦ ⟨hq.1, mem_univ _⟩)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun q : ℝ × ℝ ↦ TotalSpace.mk' E (γ q.2) (mfderiv 𝓘(ℝ, ℝ) I γ q.2 1)) :=
    (hγ_sm.contMDiff_tangentMap (m := 1) (by norm_num)).comp
      (contMDiff_unitTangentSection.comp hsnd)
  have h4 := (h1.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) h2.contMDiffOn).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) h2.contMDiffOn
  rw [← contMDiffOn_iff_contDiffOn]
  intro q hq
  have h4q := h4 q hq
  rw [contMDiffWithinAt_totalSpace_iff] at h4q
  simpa using h4q.2

private lemma hasDerivAt_pathLength_maximalGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ U) {p : M} (v : TangentSpace I p) (hv : v ≠ 0) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ₀).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContMDiffRiemannianBundle (g τ₀)
    let γ := maximalGeodesic I M p v
    let F : ℝ → ℝ → ℝ := fun τ u ↦
      Real.sqrt ((g τ).inner (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1))
    (∀ τ : ℝ, metricDist I (g τ) (γ 0) (γ 1) ≤ ∫ u in (0 : ℝ)..1, F τ u) ∧
    (HasDerivAt (fun τ ↦ ∫ u in (0 : ℝ)..1, F τ u)
      (-(1 / ‖v‖) * ∫ u in (0 : ℝ)..1,
        metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) τ₀) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g τ₀).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle (g τ₀)
  let γ := maximalGeodesic I M p v
  let q : ℝ × ℝ → ℝ := fun z ↦
    (g z.1).inner (γ z.2) (mfderiv 𝓘(ℝ, ℝ) I γ z.2 1) (mfderiv 𝓘(ℝ, ℝ) I γ z.2 1)
  let F : ℝ → ℝ → ℝ := fun τ u ↦ Real.sqrt (q (τ, u))
  have hq_cd : ContDiffOn ℝ 1 q (U ×ˢ Set.univ) := contDiffOn_inner_along_geodesic hg (g τ₀) v
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace (I := I) p v
  have hγ_sm : ContMDiff 𝓘(ℝ) I 2 γ :=
    fun t ↦ hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt univ_mem
  have hdist_le : ∀ τ : ℝ, metricDist I (g τ) (γ 0) (γ 1) ≤ ∫ u in (0 : ℝ)..1, F τ u := by
    intro τ
    have hcont_u : Continuous (fun u ↦ F τ u) := by
      have hτ_sm : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
          (fun u : ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
            (γ u) ((g τ).inner (γ u))) :=
        ((g τ).contMDiff.of_le (by norm_num)).comp (hγ_sm.of_le (by norm_num))
      have hvel : ContMDiff 𝓘(ℝ) I.tangent 1
          (fun u ↦ TotalSpace.mk' E (γ u) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) :=
        (hγ_sm.contMDiff_tangentMap (m := 1) (by norm_num)).comp contMDiff_unitTangentSection
      have hcomp : ContMDiff 𝓘(ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
          (fun u ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (γ u) (q (τ, u))) :=
        (hτ_sm.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
          (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) hvel).clm_bundle_apply
          (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hvel
      have hcont_q : Continuous (fun u ↦ q (τ, u)) := by
        rw [continuous_iff_continuousAt]; intro u
        have hu := hcomp u; rw [contMDiffAt_totalSpace_iff] at hu; simpa using hu.2.continuousAt
      exact hcont_q.sqrt
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContinuousRiemannianBundle (g τ).toContinuousRiemannianMetric
    have hpath : Manifold.riemannianEDist I (γ 0) (γ 1) ≤ Manifold.pathELength I γ 0 1 :=
      Manifold.riemannianEDist_le_pathELength (hγ_sm.of_le (by norm_num)).contMDiffOn
        rfl rfl zero_le_one
    have hplen : Manifold.pathELength I γ 0 1 =
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (F τ u) := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
        ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
    have hIoo_eq : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (F τ u) =
        ENNReal.ofReal (∫ u in (0 : ℝ)..1, F τ u) := by
      have hint : IntegrableOn (fun u ↦ F τ u) (Ioo 0 1) volume :=
        (hcont_u.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
        intervalIntegral.integral_of_le zero_le_one, ← integral_Ioc_eq_integral_Ioo]
    rw [hplen, hIoo_eq] at hpath
    rw [metricDist_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _) hpath
  have hL_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hgeo_int : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace p, preimage_univ]
  have hq0 (u : ℝ) : q (τ₀, u) = ‖v‖ ^ 2 := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (M := M) (p := p) (v := v)
      (t := u) (by rw [hgeo_int]; trivial)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
    have hmv : mfderiv 𝓘(ℝ, ℝ) I γ u 1 = curveVelocity I γ u :=
      (curveVelocity_apply (I := I) (γ := γ) (t := u)).symm
    dsimp only [q]; rw [hmv]
    change inner ℝ (curveVelocity I γ u) (curveVelocity I γ u) = ‖v‖ ^ 2
    rw [real_inner_self_eq_norm_sq, hsq]
  have hopen : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  have hcont_q : ContinuousOn q (U ×ˢ Set.univ) := hq_cd.continuousOn
  have hpos_all : ∃ δ > 0, Metric.closedBall τ₀ δ ⊆ U ∧
      ∀ τ ∈ Metric.closedBall τ₀ δ, ∀ u ∈ Icc (0 : ℝ) 1, ‖v‖ ^ 2 / 2 ≤ q (τ, u) := by
    have hopen_pos : IsOpen ((U ×ˢ Set.univ) ∩ q ⁻¹' Ioi (‖v‖ ^ 2 / 2)) :=
      hq_cd.continuousOn.isOpen_inter_preimage hopen isOpen_Ioi
    have hsub_open : ({τ₀} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆
        (U ×ˢ Set.univ) ∩ q ⁻¹' Ioi (‖v‖ ^ 2 / 2) := by
      rintro ⟨τ, u⟩ ⟨rfl, _⟩
      exact ⟨⟨hτ₀, mem_univ _⟩, by
        rw [Set.mem_preimage, Set.mem_Ioi, hq0 u]; exact half_lt_self (sq_pos_of_pos hL_pos)⟩
    obtain ⟨W₁, W₂, hW₁_open, _, hτ₀W₁, hIccW₂, hprod⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen_pos hsub_open
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hW₁_open τ₀ (hτ₀W₁ rfl)
    refine ⟨δ / 2, half_pos hδ_pos, fun τ hτ ↦ ?_, fun τ hτ u hu ↦ ?_⟩
    · exact (hprod (mk_mem_prod (hδ (Metric.mem_ball.mpr (lt_of_le_of_lt hτ (half_lt_self hδ_pos))))
        (hIccW₂ (left_mem_Icc.mpr zero_le_one)))).1.1
    · exact (hprod (mk_mem_prod (hδ (Metric.mem_ball.mpr (lt_of_le_of_lt hτ (half_lt_self hδ_pos))))
        (hIccW₂ hu))).2.le
  obtain ⟨δ, hδ_pos, hδ_sub, hδ_pos_q⟩ := hpos_all
  let q_deriv : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ q z (1, 0)
  have hq_deriv_cont : ContinuousOn q_deriv (U ×ˢ Set.univ) := by
    have hfd := (hq_cd.fderivWithin hopen.uniqueDiffOn (m := 0) (by norm_num)).continuousOn
    refine ((continuous_id.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ))))).comp_continuousOn
      hfd).congr fun z hz ↦ ?_
    dsimp only [Function.comp_apply, id_eq, q_deriv]
    rw [fderivWithin_eq_fderiv (hopen.uniqueDiffWithinAt hz)
      ((hq_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero)]
  have hq_hasDeriv : ∀ z ∈ U ×ˢ (Set.univ : Set ℝ),
      HasDerivAt (fun r ↦ q (r, z.2)) (q_deriv z) z.1 := fun ⟨τ, u⟩ hz ↦ by
    have hf := ((hq_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := hf.comp (f := fun r : ℝ ↦ (r, u)) τ
      ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const u τ))
    convert hcomp.hasDerivAt using 1
    · rfl
    · simp [q_deriv]
  have hcomp_deriv : IsCompact (Metric.closedBall τ₀ δ ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall τ₀ δ).prod isCompact_Icc
  obtain ⟨B, hB⟩ := (hcomp_deriv.image_of_continuousOn
    (hq_deriv_cont.mono (prod_mono hδ_sub (subset_univ _))).abs).bddAbove
  let bound : ℝ → ℝ := fun _ ↦ max B 0 / (2 * Real.sqrt (‖v‖ ^ 2 / 2))
  let F' : ℝ → ℝ → ℝ := fun τ u ↦ q_deriv (τ, u) / (2 * Real.sqrt (q (τ, u)))
  have hF_meas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [Metric.ball_mem_nhds τ₀ hδ_pos] with τ hτ
    have hcF : ContinuousOn (F τ) (Icc 0 1) :=
      (hcont_q.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u _ ↦ ⟨hδ_sub (Metric.ball_subset_closedBall hτ), mem_univ u⟩).sqrt
    rw [uIoc_of_le zero_le_one]
    exact (hcF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F τ₀) volume 0 1 := by
    have hcF : ContinuousOn (F τ₀) (Icc 0 1) :=
      ContinuousOn.congr (f := fun _ ↦ ‖v‖) continuousOn_const fun u _ ↦ by
        dsimp only [F]; rw [hq0 u, Real.sqrt_sq hL_pos.le]
    exact hcF.intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (uIoc 0 1)) := by
    have hcq : ContinuousOn (fun u ↦ q (τ₀, u)) (Icc 0 1) :=
      hcont_q.comp (continuous_const.prodMk continuous_id).continuousOn fun u _ ↦ ⟨hτ₀, mem_univ u⟩
    have hcd : ContinuousOn (fun u ↦ q_deriv (τ₀, u)) (Icc 0 1) :=
      hq_deriv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun u _ ↦ ⟨hτ₀, mem_univ u⟩
    have hcF' : ContinuousOn (F' τ₀) (Icc 0 1) :=
      hcd.div (continuousOn_const.mul hcq.sqrt) fun u _ ↦ by
        rw [hq0 u, Real.sqrt_sq hL_pos.le]; positivity
    rw [uIoc_of_le zero_le_one]
    exact (hcF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂volume, u ∈ uIoc 0 1 → ∀ τ ∈ Metric.ball τ₀ δ, ‖F' τ u‖ ≤ bound u := by
    refine ae_of_all _ fun u hu τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hτ_cb : τ ∈ Metric.closedBall τ₀ δ := Metric.ball_subset_closedBall hτ
    have hq_pos : ‖v‖ ^ 2 / 2 ≤ q (τ, u) := hδ_pos_q τ hτ_cb u (Ioc_subset_Icc_self hu)
    have hq_lt : 0 < q (τ, u) := lt_of_lt_of_le (div_pos (sq_pos_of_pos hL_pos) two_pos) hq_pos
    have hsqrt_le : Real.sqrt (‖v‖ ^ 2 / 2) ≤ Real.sqrt (q (τ, u)) := Real.sqrt_le_sqrt hq_pos
    have hsqrt_pos : 0 < Real.sqrt (‖v‖ ^ 2 / 2) := Real.sqrt_pos.mpr (by positivity)
    have hpos_den : 0 < 2 * Real.sqrt (q (τ, u)) := mul_pos two_pos (Real.sqrt_pos.mpr hq_lt)
    have hder_le : |q_deriv (τ, u)| ≤ max B 0 :=
      (hB ⟨(τ, u), ⟨hτ_cb, Ioc_subset_Icc_self hu⟩, rfl⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs]; dsimp only [F', bound]; rw [abs_div, abs_of_pos hpos_den]
    exact div_le_div₀ (le_max_right B 0) hder_le (by positivity) (by linarith)
  have h_diff : ∀ᵐ u ∂volume, u ∈ uIoc 0 1 → ∀ τ ∈ Metric.ball τ₀ δ,
      HasDerivAt (fun r ↦ F r u) (F' τ u) τ := by
    refine ae_of_all _ fun u hu τ hτ ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hτ_cb : τ ∈ Metric.closedBall τ₀ δ := Metric.ball_subset_closedBall hτ
    have hq_pos : 0 < q (τ, u) :=
      lt_of_lt_of_le (div_pos (sq_pos_of_pos hL_pos) two_pos)
        (hδ_pos_q τ hτ_cb u (Ioc_subset_Icc_self hu))
    exact (hq_hasDeriv (τ, u) ⟨hδ_sub hτ_cb, mem_univ u⟩).sqrt hq_pos.ne'
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds τ₀ hδ_pos) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2
  refine ⟨hdist_le, hderiv_int.congr_deriv ?_⟩
  have hpt_der : ∀ u : ℝ, F' τ₀ u =
      -(1 / ‖v‖) * metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u) := by
    intro u
    have hqd := hq_hasDeriv (τ₀, u) ⟨hτ₀, mem_univ u⟩
    have hflow : HasDerivAt (fun r ↦ q (r, u))
        (-2 * metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) τ₀ := by
      let _ : T2Space (WithMetric (g τ₀)) := (WithMetric.homeomorph (g τ₀)).symm.t2Space
      have hmv : mfderiv 𝓘(ℝ, ℝ) I γ u 1 = curveVelocity I γ u :=
        (curveVelocity_apply (I := I) (γ := γ) (t := u)).symm
      have hfun : (fun r ↦ q (r, u)) =
          fun r ↦ (g r).inner (γ u) (curveVelocity I γ u) (curveVelocity I γ u) := by
        ext r; dsimp only [q]; rw [hmv]
      rw [hfun]
      refine (hg.flow τ₀ hτ₀ (γ u) (curveVelocity I γ u) (curveVelocity I γ u)).congr_deriv ?_
      rw [metricRicciCLM_eq_toNondegenerateMetric, ricciTensor_toNondegenerateMetric_eq_withMetric]
    have heq := hqd.unique hflow
    dsimp only [F']; rw [heq, hq0 u, Real.sqrt_sq hL_pos.le]; field_simp [hL_pos.ne']
  simp_rw [hpt_der, intervalIntegral.integral_const_mul]; rfl

/-- **Perelman–Kleiner–Lott Lower Distance Distortion under Type-I Curvature Bounds**
(G. Perelman 2002, *The entropy formula for the Ricci flow and its geometric applications*,
Lemma 8.3(b); B. Kleiner & J. Lott 2008, *Notes on Perelman's papers*,
Geom. Topol. 12(5), 2587–2855, Lemma 27.8):
for every dimension `n : ℕ` and curvature constant `A > 0`, there exists a uniform constant
`C' = C'(n, A) ≥ 0` such that along any smooth Ricci flow `(M^n, g(t))_{t ∈ (0, T]}` on a compact
connected boundaryless smooth `n`-manifold satisfying `|Rm_{g(t)}| < A / t` on `(0, T]`, one has
`d_{g(s)}(x, y) - C' (√t - √s) ≤ d_{g(t)}(x, y)` for all `0 < s ≤ t ≤ T` and `x, y ∈ M`. -/
theorem ricciFlow_lower_distance_distortion (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
        [PreconnectedSpace M] [IsManifold I ∞ M],
        Module.finrank ℝ E = n →
        ∀ {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
          {U : Set ℝ} {T : ℝ},
          IsOpen U → 0 < T → Ioc 0 T ⊆ U → IsSmoothRicciFlowOn g U →
          (∀ t ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g t) x < A / t) →
          ∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ T → ∀ x y : M,
            metricDist I (g s) x y - C' * (Real.sqrt t - Real.sqrt s) ≤
              metricDist I (g t) x y := by
  let C₁ : ℝ := 2 * (n : ℝ) * smoothTransitionDerivBound ^ 2 + 2 * Real.sqrt n * A
  let C' : ℝ := 2 * C₁
  have hC'_nn : 0 ≤ C' := by positivity
  refine ⟨C', hC'_nn, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g U T hU hT hsub hg hrm s t hs hst htT x y
  by_cases hdim_le : Module.finrank ℝ E ≤ 1
  · have hric_le : ∀ τ ∈ Icc s t, ∀ (z : M) (v : TangentSpace I z),
        metricRicciCLM (g τ) z v v ≤ 0 * (g τ).inner z v v := fun τ _ z v ↦ by
      rw [zero_mul, metricRicciCLM_eq_zero_of_finrank_le_one hdim_le]
    have hle := metricDist_le_exp_mul_of_ricci_le hg hst
      (fun τ hτ ↦ hsub ⟨hs.trans_le hτ.1, hτ.2.trans htT⟩) hric_le x y
    rw [zero_mul, Real.exp_zero, one_mul] at hle
    have hdiff_nn : 0 ≤ C' * (Real.sqrt t - Real.sqrt s) :=
      mul_nonneg hC'_nn (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
    linarith
  · push Not at hdim_le
    have hdim2 : 2 ≤ Module.finrank ℝ E := hdim_le
    by_cases hxy : x = y
    · subst hxy
      simp only [metricDist_self, zero_sub]
      have hdiff_nn : 0 ≤ C' * (Real.sqrt t - Real.sqrt s) :=
        mul_nonneg hC'_nn (sub_nonneg.mpr (Real.sqrt_le_sqrt hst))
      linarith
    · have hcont_dist := metricDist_continuousOn_Icc_of_rmBound hA hs htT hsub hg hrm x y
      have heps : ∀ ε : ℝ, 0 < ε →
          metricDist I (g s) x y + C' * Real.sqrt s + ε * s ≤
            metricDist I (g t) x y + C' * Real.sqrt t + ε * t := by
        intro ε hε
        let f : ℝ → ℝ := fun τ ↦ metricDist I (g τ) x y + C' * Real.sqrt τ + ε * τ
        have hf_cont : ContinuousOn f (Icc s t) :=
          (hcont_dist.add (continuousOn_const.mul Real.continuous_sqrt.continuousOn)).add
            (continuousOn_const.mul continuousOn_id)
        have hloc : ∀ τ₀ ∈ Ioc s t, ∀ᶠ τ in 𝓝[<] τ₀, f τ < f τ₀ := by
          intro τ₀ hτ₀
          have hτ₀_pos : 0 < τ₀ := hs.trans hτ₀.1
          have hτ₀_mem : τ₀ ∈ Ioc 0 T := ⟨hτ₀_pos, hτ₀.2.trans htT⟩
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g τ₀).toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
            Bundle.instIsContMDiffRiemannianBundle (g τ₀)
          obtain ⟨v, hvq, hvn⟩ :=
            exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := I) x y
          have hv : v ≠ 0 := by intro hv0; apply hxy; rw [← hvq, hv0, riemannianExp_zero]
          let γ := maximalGeodesic I M x v
          have hγ0 : γ 0 = x := maximalGeodesic_zero (I := I) (M := M) x v
          have hγ1 : γ 1 = y := by dsimp only [γ]; rw [← riemannianExp_def, hvq]
          obtain ⟨hdist_le, hderiv_len⟩ :=
            hasDerivAt_pathLength_maximalGeodesic hU hg (hsub hτ₀_mem) v hv
          have hric_int := ricci_integral_along_minimizing_geodesic_le hdim2 (g τ₀) hA hτ₀_pos
            (hrm τ₀ hτ₀_mem) v hv (by dsimp only; rw [hvq]; exact hvn)
          have hC₁_le : 2 * ((Module.finrank ℝ E : ℝ) - 1) * smoothTransitionDerivBound ^ 2 +
              2 * Real.sqrt (Module.finrank ℝ E) * A ≤ C₁ := by
            dsimp only [C₁]; rw [← hdim]; nlinarith [sq_nonneg smoothTransitionDerivBound]
          have hsqrt_pos : 0 < Real.sqrt τ₀ := Real.sqrt_pos.mpr hτ₀_pos
          have hderiv_ric : -(C₁ / Real.sqrt τ₀) ≤ -(1 / ‖v‖) * ∫ u in (0 : ℝ)..1,
              metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u) := by
            have h1 := hric_int.trans (div_le_div_of_nonneg_right hC₁_le hsqrt_pos.le); linarith
          have hderiv_sqrt : HasDerivAt (fun τ ↦ C' * Real.sqrt τ)
              (C' * (1 / (2 * Real.sqrt τ₀))) τ₀ := (Real.hasDerivAt_sqrt hτ₀_pos.ne').const_mul C'
          have hderiv_eps : HasDerivAt (fun τ ↦ ε * τ) ε τ₀ := by
            simpa using (hasDerivAt_id' τ₀).const_mul ε
          let h : ℝ → ℝ := fun τ ↦
            (∫ u in (0 : ℝ)..1, Real.sqrt ((g τ).inner (γ u)
              (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1))) + C' * Real.sqrt τ + ε * τ
          have hderiv_h : HasDerivAt h
              (-(1 / ‖v‖) * (∫ u in (0 : ℝ)..1,
                metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) +
                C' * (1 / (2 * Real.sqrt τ₀)) + ε) τ₀ := by
            convert ((hderiv_len.add hderiv_sqrt).add hderiv_eps).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl) using 1
          have hd_pos : 0 <
              -(1 / ‖v‖) * (∫ u in (0 : ℝ)..1,
                metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) +
                C' * (1 / (2 * Real.sqrt τ₀)) + ε := by
            have hC_eq : C' * (1 / (2 * Real.sqrt τ₀)) = C₁ / Real.sqrt τ₀ := by
              dsimp only [C']; field_simp [hsqrt_pos.ne']
            rw [hC_eq]
            linarith [hderiv_ric, hε]
          have hlt_h : ∀ᶠ τ in 𝓝[<] τ₀, h τ < h τ₀ := by
            have htend : Tendsto (fun τ ↦ (τ - τ₀)⁻¹ * (h τ - h τ₀)) (𝓝[<] τ₀)
                (𝓝 (-(1 / ‖v‖) * (∫ u in (0 : ℝ)..1,
                  metricRicciCLM (g τ₀) (γ u) (curveVelocity I γ u) (curveVelocity I γ u)) +
                  C' * (1 / (2 * Real.sqrt τ₀)) + ε)) := by
              have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv_h).mono_left (nhdsLT_le_nhdsNE τ₀)
              exact hs.congr (fun τ ↦ by rw [slope_def_module, smul_eq_mul])
            filter_upwards [htend.eventually (lt_mem_nhds hd_pos), self_mem_nhdsWithin] with
              τ hτ_sl hτ_lt
            have hneg : τ - τ₀ < 0 := sub_neg.mpr hτ_lt
            have hmul_neg : (τ - τ₀) * ((τ - τ₀)⁻¹ * (h τ - h τ₀)) < 0 :=
              mul_neg_of_neg_of_pos hneg hτ_sl
            rw [← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul] at hmul_neg; linarith
          have h_eq0 : f τ₀ = h τ₀ := by
            have hdist0 : metricDist I (g τ₀) x y = ‖v‖ := by
              rw [metricDist_def]
              have hvn' : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
                  ⟨(g τ₀).toRiemannianMetric⟩; riemannianEDist I x y) = ENNReal.ofReal ‖v‖ := by
                simpa [ofReal_norm] using hvn.symm
              exact (congrArg ENNReal.toReal hvn').trans (ENNReal.toReal_ofReal (norm_nonneg v))
            have hint0 : ∫ u in (0 : ℝ)..1, Real.sqrt ((g τ₀).inner (γ u)
                (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) = ‖v‖ := by
              have hpt : ∀ u : ℝ, Real.sqrt ((g τ₀).inner (γ u)
                  (mfderiv 𝓘(ℝ, ℝ) I γ u 1) (mfderiv 𝓘(ℝ, ℝ) I γ u 1)) = ‖v‖ := fun u ↦ by
                have hgeo_int : geodesicInterval I M x v = univ := by
                  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace x,
                    preimage_univ]
                have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (M := M) (p := x)
                  (v := v) (t := u) (by rw [hgeo_int]; trivial)
                rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
                have hmv : mfderiv 𝓘(ℝ, ℝ) I γ u 1 = curveVelocity I γ u :=
                  (curveVelocity_apply (I := I) (γ := γ) (t := u)).symm
                rw [hmv]
                change Real.sqrt (inner ℝ (curveVelocity I γ u) (curveVelocity I γ u)) = ‖v‖
                rw [real_inner_self_eq_norm_sq, hsq, Real.sqrt_sq (norm_nonneg v)]
              simp [hpt]
            dsimp only [f, h]; rw [hdist0, hint0]
          filter_upwards [hlt_h] with τ hτ
          have hle_τ : f τ ≤ h τ := by
            dsimp only [f, h]; have hd : metricDist I (g τ) (γ 0) (γ 1) ≤ _ := hdist_le τ
            rw [hγ0, hγ1] at hd; linarith
          linarith [hle_τ, hτ, h_eq0]
        exact barrier_le_of_continuousOn_Icc hst hf_cont hloc
      by_contra hlt
      push Not at hlt
      let δ₀ := metricDist I (g s) x y - C' * (Real.sqrt t - Real.sqrt s) - metricDist I (g t) x y
      have hδ₀_pos : 0 < δ₀ := by linarith
      let ε := δ₀ / (2 * (t - s + 1))
      have hε_pos : 0 < ε := by positivity
      have hbad := heps ε hε_pos
      have hmul : ε * (t - s) ≤ δ₀ / 2 := by
        dsimp only [ε]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith

end LowerDistanceDistortion

/-! ### 3. Distance, Diameter, and Ball Volume Consequences -/

section Consequences

universe u v w

/-- **Two-sided distance distortion along Ricci flow**:
combines `ricciFlow_lower_distance_distortion` with `metricDist_le_exp_mul` to yield
`d_{g(s)}(x, y) - C'(n, A) (√t - √s) ≤ d_{g(t)}(x, y) ≤ exp(κ (s - t)) d_{g(s)}(x, y)`. -/
theorem ricciFlow_twoSided_distance_distortion (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
        [PreconnectedSpace M] [IsManifold I ∞ M],
        Module.finrank ℝ E = n →
        ∀ {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
          {U : Set ℝ} {T κ : ℝ},
          IsOpen U → 0 < T → Ioc 0 T ⊆ U → IsSmoothRicciFlowOn g U →
          (∀ t ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g t) x < A / t) →
          (∀ τ ∈ Ioc 0 T, ∀ (x : M) (v : TangentSpace I x),
            κ * (g τ).inner x v v ≤ metricRicciCLM (g τ) x v v) →
          ∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ T → ∀ x y : M,
            metricDist I (g s) x y - C' * (Real.sqrt t - Real.sqrt s) ≤ metricDist I (g t) x y ∧
              metricDist I (g t) x y ≤ Real.exp (κ * (s - t)) * metricDist I (g s) x y := by
  obtain ⟨C', hC', hlow⟩ := ricciFlow_lower_distance_distortion.{u, v, w} n hA
  refine ⟨C', hC', fun {E _ _ _ H _ I _ M _ _ _ _ _ _} hdim {g U T κ}
      hU hT hsub hg hrm hric {s t} hs hst htT x y ↦ ⟨?_, ?_⟩⟩
  · exact hlow hdim hU hT hsub hg hrm hs hst htT x y
  · exact metricDist_le_exp_mul hg hst ((Icc_subset_Ioc_iff hst).mpr ⟨hs, htT⟩ |>.trans hsub)
      (fun τ hτ ↦ hric τ ⟨hs.trans_le hτ.1, hτ.2.trans htT⟩) x y

/-- **Lower distance distortion down to `s = 0`** for a smooth Ricci flow on `(0, T]` and
`[0, T]` with `|Rm_{g(t)}| < A / t` on `(0, T]`. -/
theorem ricciFlow_lower_distance_distortion_Icc (n : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
        [PreconnectedSpace M] [IsManifold I ∞ M],
        Module.finrank ℝ E = n →
        ∀ {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
          {U : Set ℝ} {T : ℝ},
          IsOpen U → 0 < T → Ioc 0 T ⊆ U → IsSmoothRicciFlowOn g U →
          IsSmoothRicciFlowOn g (Icc 0 T) →
          (∀ t ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g t) x < A / t) →
          ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → ∀ x y : M,
            metricDist I (g s) x y - C' * (Real.sqrt t - Real.sqrt s) ≤
              metricDist I (g t) x y := by
  obtain ⟨C', hC', hlow⟩ := ricciFlow_lower_distance_distortion.{u, v, w} n hA
  refine ⟨C', hC', fun {E _ _ _ H _ I _ M _ _ _ _ _ _} hdim {g U T} hU hT hsub hg hg_Icc hrm
      {s t} hs hst htT x y ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · rcases hst.eq_or_lt with rfl | ht_pos
    · simp
    · have hlim_d := tendsto_metricDist_nhdsGT_zero_of_smoothRicciFlow hT hg_Icc x y
      have hlim_rhs : Tendsto (fun r ↦ metricDist I (g r) x y - C' * (Real.sqrt t - Real.sqrt r))
          (𝓝[>] 0) (𝓝 (metricDist I (g 0) x y - C' * (Real.sqrt t - Real.sqrt 0))) := by
        have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact hlim_d.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hsqrt))
      refine le_of_tendsto hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT ht_pos] with r hr
      exact hlow hdim hU hT hsub hg hrm hr.1 hr.2.le htT x y
  · exact hlow hdim hU hT hsub hg hrm hs_pos hst htT x y

section FixedManifoldCorollaries

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Uniform diameter bound along a Type-I Ricci flow**:
if `|Rm_{g(t)}| < A / t` on `(0, T]`, then `d_{g(t)}(x, y)` is uniformly bounded above on
`(0, T] × M × M`. -/
theorem exists_uniform_metricDist_le_of_rmBound
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {T A : ℝ} (hT : 0 < T) (hA : 0 < A) (hsub : Ioc 0 T ⊆ U)
    (hrm : ∀ t ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g t) x < A / t) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ t ∈ Ioc 0 T, ∀ x y : M, metricDist I (g t) x y ≤ D₀ := by
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    obtain ⟨C', hC', hlow⟩ :=
      ricciFlow_lower_distance_distortion.{u, v, w} (Module.finrank ℝ E) hA
    have hbdd := metricDist_bddAbove I (g T)
    set D_T : ℝ := sSup (Set.range (uncurry (metricDist I (g T))))
    have hD_T_nn : 0 ≤ D_T :=
      (metricDist_nonneg I (g T) x₀ x₀).trans (le_csSup hbdd ⟨(x₀, x₀), rfl⟩)
    refine ⟨D_T + C' * Real.sqrt T, by positivity, fun t ht x y ↦ ?_⟩
    have h1 := hlow rfl hU hT hsub hg hrm ht.1 ht.2 le_rfl x y
    have h2 : metricDist I (g T) x y ≤ D_T := le_csSup hbdd ⟨(x, y), rfl⟩
    have h3 : C' * (Real.sqrt T - Real.sqrt t) ≤ C' * Real.sqrt T :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg t)) hC'
    linarith
  · exact ⟨0, le_rfl, fun _ _ x _ ↦ False.elim (hM ⟨x⟩)⟩

/-- **Uniform geodesic ball volume lower bounds under `|Rm| < A / t` and `Ric ≥ κ g`**:
combines `exists_uniform_metricDist_le_of_rmBound` with `exists_ball_volume_lower_bounds_of_diam`
to give `Vol_{g(t)}(B_{g(t)}(x, 1)) ≥ v₀` and `Vol_{g(t)}(B_{g(t)}(x, √t)) > A' t^{n/2}` for all
`(x, t) ∈ M × (0, T]`. -/
theorem exists_ball_volume_lower_bounds_of_rmBound
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {T A κ : ℝ} (hT : 0 < T) (hA : 0 < A) (hsub : Ioc 0 T ⊆ U)
    (hrm : ∀ t ∈ Ioc 0 T, ∀ x : M, metricRmNorm (g t) x < A / t)
    (hric : ∀ τ ∈ Ioc 0 T, ∀ (x : M) (v : TangentSpace I x),
      κ * (g τ).inner x v v ≤ metricRicciCLM (g τ) x v v) :
    ∃ v₀ A' : ℝ, 0 < v₀ ∧ 0 < A' ∧ ∀ t ∈ Ioc 0 T, ∀ x : M,
      v₀ ≤ (metricRiemannianVolume I M (g t)).real (metricDistBall I (g t) x 1) ∧
      A' * t ^ ((Module.finrank ℝ E : ℝ) / 2) <
        (metricRiemannianVolume I M (g t)).real (metricDistBall I (g t) x (Real.sqrt t)) := by
  obtain ⟨D₀, _, hD₀⟩ := exists_uniform_metricDist_le_of_rmBound hU hg hT hA hsub hrm
  exact exists_ball_volume_lower_bounds_of_diam hdim hU hg hT hsub hric hD₀

end FixedManifoldCorollaries

end Consequences

/-! ### 4. Unmarked standard Lean axioms Witness and Sharpness Counterexample on `Circle` -/

section CircleWitnessAndSharpness

local instance instFinrankComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

private lemma circle_curvatureTensor_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [T2Space M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x)) (x : M) :
    ∀ u w z : TangentSpace (𝓡 1) x,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 1) y) := ⟨g.toRiemannianMetric⟩
      (leviCivitaConnection (𝓡 1) M).curvatureTensor x u w z = 0 := by
  intro u w z
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 1) y) := ⟨g.toRiemannianMetric⟩
  let b' := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) x)).reindex
    (finCongr (by rw [finrank_tangentSpace, finrank_euclideanSpace_fin]))
  have hu : u = ⟪b' 0, u⟫_ℝ • b' 0 := by simpa [Fin.sum_univ_one] using (b'.sum_repr' u).symm
  have hw : w = ⟪b' 0, w⟫_ℝ • b' 0 := by simpa [Fin.sum_univ_one] using (b'.sum_repr' w).symm
  dsimp only
  rw [hu, hw, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    curvatureTensor_self]
  simp

private lemma circle_metricRmNorm_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [T2Space M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x)) (x : M) :
    metricRmNorm g x = 0 := by
  rw [metricRmNorm_def, metricRmNormSq_def]
  have hsq :
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 1) y) := ⟨g.toRiemannianMetric⟩
       LinearMap.BilinForm.quadHilbertSchmidtNormSq
         ((leviCivitaConnection (𝓡 1) M).riemannCurvatureTensor x)) = 0 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 1) y) := ⟨g.toRiemannianMetric⟩
    have hR : (leviCivitaConnection (𝓡 1) M).riemannCurvatureTensor x = 0 := by
      ext u w z v
      rw [CovariantDerivative.riemannCurvatureTensor_apply,
        circle_curvatureTensor_eq_zero g x u w z, inner_zero_left]
      rfl
    dsimp only
    rw [hR, LinearMap.BilinForm.quadHilbertSchmidtNormSq_def,
      LinearMap.BilinForm.quadHilbertSchmidtInner_eq_sum 0 0
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 1) x))]
    simp
  rw [hsq, Real.sqrt_zero]

private lemma circle_metricRicciCLM_eq_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [T2Space M] [IsManifold (𝓡 1) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : M ↦ TangentSpace (𝓡 1) x)) (x : M) (v w : TangentSpace (𝓡 1) x) :
    metricRicciCLM g x v w = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 1) y) := ⟨g.toRiemannianMetric⟩
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply,
    (leviCivitaConnection (𝓡 1) M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
      (by ext u a b; exact circle_curvatureTensor_eq_zero g x u a b)]
  rfl

private lemma metricDist_rescale_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x y : M) :
    metricDist I (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) x y =
      Real.sqrt c * metricDist I g x y := by
  set g' := g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hpath_eq : ∀ γ : ℝ → M,
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
       Manifold.pathELength I γ 0 1) =
      ENNReal.ofReal (Real.sqrt c) *
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
         Manifold.pathELength I γ 0 1) := fun γ ↦ by
    have h1 : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
        Manifold.pathELength I γ 0 1) =
        ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (g'.inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
        ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
    have h2 : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
        Manifold.pathELength I γ 0 1) =
        ∫⁻ τ in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (g.inner (γ τ) (mfderiv 𝓘(ℝ, ℝ) I γ τ 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ τ 1))) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [← eNorm_norm, Real.eNorm_eq_ofReal_abs, abs_norm,
        ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]; rfl
    rw [h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [← ENNReal.ofReal_mul hsqrt_pos.le, ← Real.sqrt_mul hc.le]
    simp only [g', ContMDiffRiemannianMetric.rescale_inner]
  have hed_eq :
      (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
       Manifold.riemannianEDist I x y) =
      ENNReal.ofReal (Real.sqrt c) *
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
         Manifold.riemannianEDist I x y) := by
    have hle1 :
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
         Manifold.riemannianEDist I x y) ≤
        ENNReal.ofReal (Real.sqrt c) *
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
           Manifold.riemannianEDist I x y) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      by_contra hlt; push Not at hlt
      obtain ⟨d, hd1, hd2⟩ := exists_between hlt
      have hne : ENNReal.ofReal (Real.sqrt c) ≠ 0 := (ENNReal.ofReal_pos.mpr hsqrt_pos).ne'
      have hdiv : Manifold.riemannianEDist I x y < d / ENNReal.ofReal (Real.sqrt c) := by
        rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hdiv
      have hpath : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
            ⟨g'.toRiemannianMetric⟩
          Manifold.riemannianEDist I x y) ≤
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
           Manifold.pathELength I γ 0 1) := by
        let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
        exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
      rw [hpath_eq γ] at hpath
      have hmul : ENNReal.ofReal (Real.sqrt c) * Manifold.pathELength I γ 0 1 < d := by
        have h' := (ENNReal.lt_div_iff_mul_lt (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mp hlen
        rwa [mul_comm] at h'
      exact ((hpath.trans hmul.le).trans_lt hd2).false
    have hle2 :
        ENNReal.ofReal (Real.sqrt c) *
          (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
           Manifold.riemannianEDist I x y) ≤
        (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
         Manifold.riemannianEDist I x y) := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g'.toRiemannianMetric⟩
      refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
      rw [hpath_eq γ]
      gcongr
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength hγ hγ0 hγ1 zero_le_one
    exact le_antisymm hle1 hle2
  rw [metricDist_def, metricDist_def]
  have hto := congrArg ENNReal.toReal hed_eq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hsqrt_pos.le] at hto
  exact hto

/-- **Under standard Lean axioms, static Ricci flow and backward heat witness on `Circle`**:
on `S¹`, the stationary metric family `g(t) ≡ g_{S¹}` solves Ricci flow on any open set `U`,
satisfies `|Rm_{g(t)}| = 0 < A / t` and `Ric_{g(t)} = 0 ≥ 0`, preserves distances with `C' = 0`,
and admits the constant backward heat solution `F(t, x) = c` with terminal value `c`. -/
private theorem circle_static_ricciFlow_distance_and_heat_witness
    {U : Set ℝ} {T A : ℝ} (hA : 0 < A) (c : ℝ) :
    let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    let g : ℝ → ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) := fun _ ↦ gS1
    IsSmoothRicciFlowOn g U ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Circle, metricRmNorm (g t) x = 0 ∧ metricRmNorm (g t) x < A / t) ∧
    (∀ t ∈ Ioc 0 T, ∀ (x : Circle) (v : TangentSpace (𝓡 1) x),
      0 * (g t).inner x v v ≤ metricRicciCLM (g t) x v v) ∧
    (∀ {s t : ℝ}, 0 < s → s ≤ t → t ≤ T → ∀ x y : Circle,
      metricDist (𝓡 1) (g s) x y - 0 * (Real.sqrt t - Real.sqrt s) ≤
        metricDist (𝓡 1) (g t) x y) ∧
    (IsBackwardHeatSolutionOn g (fun _ _ ↦ c) U ∧ ∀ t_hat : ℝ, ∀ y : Circle,
      (fun _ _ ↦ c) t_hat y = c) := by
  let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
  let g : ℝ → ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) := fun _ ↦ gS1
  have hrf : IsSmoothRicciFlowOn g U := {
    smooth := (gS1.contMDiff.comp contMDiff_snd).contMDiffOn
    flow := fun t _ x v w ↦ by
      let _ : T2Space (WithMetric gS1) := (WithMetric.homeomorph gS1).symm.t2Space
      have hric : (leviCivitaConnection (𝓡 1) (WithMetric gS1)).ricciTensor
          (WithMetric.toWithMetric gS1 x)
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric gS1) x v)
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric gS1) x w) = 0 := by
        rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
          ← metricRicciCLM_eq_toNondegenerateMetric]
        exact circle_metricRicciCLM_eq_zero gS1 x v w
      simpa only [g, hric, mul_zero] using hasDerivAt_const t (gS1.inner x v w)
  }
  refine ⟨hrf, fun t ht x ↦ ?_, fun t _ x v ↦ ?_, fun _ _ _ x y ↦ by simp,
    IsBackwardHeatSolutionOn.const g c U, fun _ _ ↦ rfl⟩
  · have hrm := circle_metricRmNorm_eq_zero gS1 x
    exact ⟨hrm, hrm.symm ▸ div_pos hA ht.1⟩
  · rw [zero_mul, circle_metricRicciCLM_eq_zero gS1 x v v]

/-- **Under standard Lean axioms, non-Ricci-flow sharpness counterexample on `Circle`**:
the smooth exponentially expanding metric family `g(t) = e^{2t} g_{S¹}` on `Circle` satisfies
`Rm_{g(t)} ≡ 0` and `Ric_{g(t)} ≡ 0 ≥ 0` at every `t : ℝ`, yet fails the Ricci flow PDE on any set
`U` containing `s` and violates upper distance distortion `d_{g(t)} ≤ e^{0 (s - t)} d_{g(s)}` at
antipodal points `(1, -1) ∈ Circle × Circle` whenever `s < t`. -/
theorem circle_shrinking_nonRicciFlow_distance_sharpness
    {U : Set ℝ} {s t : ℝ} (hsU : s ∈ U) (hst : s < t) :
    let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    let g : ℝ → ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      fun τ ↦ gS1.rescale (fun _ ↦ Real.exp (2 * τ)) contMDiff_const (fun _ ↦ Real.exp_pos _)
    (∀ τ : ℝ, ∀ x : Circle, metricRmNorm (g τ) x = 0) ∧
    (∀ τ : ℝ, ∀ (x : Circle) (v : TangentSpace (𝓡 1) x),
      0 * (g τ).inner x v v ≤ metricRicciCLM (g τ) x v v) ∧
    ¬ IsSmoothRicciFlowOn g U ∧
    ¬ (metricDist (𝓡 1) (g t) 1 (-1) ≤
        Real.exp (0 * (s - t)) * metricDist (𝓡 1) (g s) 1 (-1)) := by
  let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
  let g : ℝ → ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    fun τ ↦ gS1.rescale (fun _ ↦ Real.exp (2 * τ)) contMDiff_const (fun _ ↦ Real.exp_pos _)
  have hnot_rf : ¬ IsSmoothRicciFlowOn g U := by
    intro hrf
    have hnt : Nontrivial (TangentSpace (𝓡 1) (1 : Circle)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by
        rw [finrank_tangentSpace, finrank_euclideanSpace_fin]; omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace (𝓡 1) (1 : Circle))
    have hinner_pos : 0 < gS1.inner (1 : Circle) v v := by
      let _ : RiemannianBundle (fun y : Circle ↦ TangentSpace (𝓡 1) y) := ⟨gS1.toRiemannianMetric⟩
      exact real_inner_self_pos.mpr hv
    have hderiv_actual : HasDerivAt (fun τ ↦ (g τ).inner (1 : Circle) v v)
        (2 * Real.exp (2 * s) * gS1.inner (1 : Circle) v v) s := by
      have hfun : (fun τ ↦ (g τ).inner (1 : Circle) v v) =
          fun τ ↦ Real.exp (2 * τ) * gS1.inner (1 : Circle) v v :=
        funext fun τ ↦ ContMDiffRiemannianMetric.rescale_inner gS1 _ _ _ _ _ _
      rw [hfun]
      have hexp : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (Real.exp (2 * s) * 2) s :=
        ((hasDerivAt_id' s).const_mul 2).exp.congr_deriv (by ring)
      exact (hexp.mul_const (gS1.inner (1 : Circle) v v)).congr_deriv (by ring)
    have hderiv_rf : HasDerivAt (fun τ ↦ (g τ).inner (1 : Circle) v v) 0 s := by
      let _ : T2Space (WithMetric (g s)) := (WithMetric.homeomorph (g s)).symm.t2Space
      have hric : (leviCivitaConnection (𝓡 1) (WithMetric (g s))).ricciTensor
          (WithMetric.toWithMetric (g s) (1 : Circle))
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric (g s)) (1 : Circle) v)
          (mfderiv (𝓡 1) (𝓡 1) (WithMetric.toWithMetric (g s)) (1 : Circle) v) = 0 := by
        rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
          ← metricRicciCLM_eq_toNondegenerateMetric]
        exact circle_metricRicciCLM_eq_zero (g s) (1 : Circle) v v
      simpa only [hric, mul_zero] using hrf.flow s hsU (1 : Circle) v v
    have heq := hderiv_actual.unique hderiv_rf
    have hpos : 0 < 2 * Real.exp (2 * s) * gS1.inner (1 : Circle) v v := by
      positivity
    linarith
  have hd0_pos : 0 < metricDist (𝓡 1) gS1 1 (-1) := by
    have hne : (1 : Circle) ≠ -1 := fun h ↦ by
      have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h
      norm_num at hc
    refine lt_of_le_of_ne (metricDist_nonneg (𝓡 1) gS1 1 (-1)) fun h0 ↦ hne ?_
    rw [metricDist_eq_wmDist] at h0
    exact eq_of_wmDist_eq_zero gS1 h0.symm
  have hsqrt_exp (τ : ℝ) : Real.sqrt (Real.exp (2 * τ)) = Real.exp τ := by
    rw [show 2 * τ = ((2 : ℕ) : ℝ) * τ by push_cast; ring,
      Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos τ).le]
  have hds : metricDist (𝓡 1) (g s) 1 (-1) = Real.exp s * metricDist (𝓡 1) gS1 1 (-1) := by
    rw [metricDist_rescale_const (𝓡 1) gS1 (Real.exp_pos (2 * s)), hsqrt_exp]
  have hdt : metricDist (𝓡 1) (g t) 1 (-1) = Real.exp t * metricDist (𝓡 1) gS1 1 (-1) := by
    rw [metricDist_rescale_const (𝓡 1) gS1 (Real.exp_pos (2 * t)), hsqrt_exp]
  refine ⟨fun τ x ↦ circle_metricRmNorm_eq_zero (g τ) x,
    fun τ x v ↦ by rw [zero_mul, circle_metricRicciCLM_eq_zero (g τ) x v v], hnot_rf, ?_⟩
  rw [zero_mul, Real.exp_zero, one_mul, hds, hdt, not_le]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hst) hd0_pos

end CircleWitnessAndSharpness

end PaperLib.Geometry.GeometricFlowsMinMax.RicciHeatKernel

end
