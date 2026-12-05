/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannC1Alpha
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCubic
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceSchauder
public import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.CoordinateBridge
public import PaperLib.Analysis.NonlinearPotentialPDE.WeightedPHarmonic.LocalSobolev
public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.Riemannian.HessianStructuralInequality

import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Regularity of Weak Weighted `p`-Harmonic Functions and Log-Transform PDE

On an arbitrary smooth boundaryless Riemannian manifold $(M, g)$ with smooth potential
$h : M \to \mathbb{R}$, this module upgrades any weak weighted $p$-harmonic function $w$
(`IsWeakWeightedPHarmonic I h p Ω w`, $1 < p$) on an open subset $\Omega \subseteq M$ to a
continuous $C^{1,\alpha}$ representative $w_0$ that is $C^3$ off its critical set
$\{\nabla w_0 = 0\}$ and solves the classical weighted $p$-harmonic PDE pointwise there:

1. **Local $C^{1,\alpha}$ and $C^3$-off-critical regularity**
   (`exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic`): pulls back
   `IsWeakWeightedPHarmonic` to Euclidean coordinate balls via `CoordinateBridge`, applies
   `NeumannC1Alpha` interior Moser--Campanato decay, glues local $C^1$ representatives via
   `Measure.eqOn_open_of_ae_eq`, and invokes `PLaplaceSchauder` + `PLaplaceCubic` away from
   $\{\nabla w_0 = 0\}$ to obtain `ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω`,
   `ContMDiffOn I 𝓘(ℝ) 3 w₀ {x ∈ Ω | mgradient I w₀ x ≠ 0}`, and
   $\Delta_h w_0 + (p - 2)\,\Delta_\infty w_0 / \lVert \nabla w_0 \rVert^2 = 0$.
2. **Continuous representatives**
   (`contMDiffOn_one_and_three_of_continuous_isWeakWeightedPHarmonic`): when $w$ is already
   continuous on $\Omega$, $w$ itself satisfies the $C^1$, $C^3$-off-critical, and classical PDE
   conclusions.
3. **Logarithmic transform regularity and PDE**
   (`contMDiffOn_one_and_three_log_transform_of_classic`,
   `contMDiffOn_one_and_three_log_transform_of_continuous`): for positive $w_0 > 0$,
   $u = -(p - 1)\log w_0$ is $C^1$ on $\Omega$, $C^3$ off $\{\nabla u = 0\}$, and satisfies
   $\Delta_h u + (p - 2)\,\Delta_\infty u / \lVert \nabla u \rVert^2 = \lVert \nabla u \rVert^2$.
4. **Non-vacuity witness** (`isWeakWeightedPHarmonic_linear_ball`): explicit noncritical affine
   solution $w(z) = z_0 + 2$ on the unit ball in $\mathbb{R}^2$.

## Main declarations

* `TauCeti.Manifold.weightedLaplacian_comp_of_contDiffAt`,
  `TauCeti.Manifold.infinityLaplacian_comp_of_contDiffAt`
* `TauCeti.Manifold.exists_chart_weakMetricPLaplace_of_isWeakWeightedPHarmonic`,
  `TauCeti.Manifold.chart_ball_radii`,
  `TauCeti.Manifold.chart_weight_and_metric_bounds`
* `TauCeti.Manifold.exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic`
* `TauCeti.Manifold.contMDiffOn_one_and_three_of_continuous_isWeakWeightedPHarmonic`
* `TauCeti.Manifold.contMDiffOn_one_and_three_log_transform_of_classic`,
  `TauCeti.Manifold.contMDiffOn_one_and_three_log_transform_of_continuous`
* `TauCeti.Manifold.isWeakWeightedPHarmonic_linear_ball`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal

namespace TauCeti.Manifold

section CompRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma sum_inner_sq_eq_norm_sq_wph {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, inner ℝ v (b i) ^ 2 = ‖v‖ ^ 2 := by
  calc
    ∑ i, inner ℝ v (b i) ^ 2
        = ∑ i, inner ℝ v (inner ℝ (b i) v • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [real_inner_smul_right, real_inner_comm (b i) v, sq]
    _ = inner ℝ v (∑ i, inner ℝ (b i) v • b i) := (inner_sum _ _ _).symm
    _ = inner ℝ v v := by rw [b.sum_repr' v]
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- Pointwise chain rule for the weighted Laplacian: if `φ` is `C²` near `u x` and `u` is `C²` at
`x`, then `Δ_h(φ ∘ u)(x) = φ'(u x) Δ_h u(x) + φ''(u x) ‖∇ u(x)‖²`. -/
theorem weightedLaplacian_comp_of_contDiffAt {h : M → ℝ} {φ : ℝ → ℝ} {u : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    weightedLaplacian I h (φ ∘ u) x =
      deriv φ (u x) * weightedLaplacian I h u x +
        deriv (deriv φ) (u x) * ‖mgradient I u x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hΔ : laplaceBeltrami I (φ ∘ u) x =
      deriv φ (u x) * laplaceBeltrami I u x +
        deriv (deriv φ) (u x) * ‖mgradient I u x‖ ^ 2 := by
    rw [laplaceBeltrami_eq_sum_hessian I (φ ∘ u) x b, laplaceBeltrami_eq_sum_hessian I u x b]
    simp_rw [hessian_comp hφ hu, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc,
      ← Finset.mul_sum, ← inner_mgradient, ← sq, sum_inner_sq_eq_norm_sq_wph]
  have hmg : mgradient I (φ ∘ u) x = deriv φ (u x) • mgradient I u x :=
    mgradient_comp_deriv (hφ.differentiableAt (by norm_num)) (hu.mdifferentiableAt (by norm_num))
  rw [weightedLaplacian_def, weightedLaplacian_def, hΔ, hmg, real_inner_smul_right]
  ring

/-- Pointwise chain rule for the `∞`-Laplacian: if `φ` is `C²` near `u x` and `u` is `C²` at `x`,
then `Δ_∞(φ ∘ u)(x) = (φ'(u x))² * (φ'(u x) Δ_∞ u(x) + φ''(u x) ‖∇ u(x)‖⁴)`. -/
theorem infinityLaplacian_comp_of_contDiffAt {φ : ℝ → ℝ} {u : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (u x)) (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    infinityLaplacian I (φ ∘ u) x =
      deriv φ (u x) ^ 2 *
        (deriv φ (u x) * infinityLaplacian I u x +
          deriv (deriv φ) (u x) * ‖mgradient I u x‖ ^ 4) := by
  have hmg : mgradient I (φ ∘ u) x = deriv φ (u x) • mgradient I u x :=
    mgradient_comp_deriv (hφ.differentiableAt (by norm_num)) (hu.mdifferentiableAt (by norm_num))
  have hm : mvfderiv I u x (mgradient I u x) = ‖mgradient I u x‖ ^ 2 := by
    rw [← inner_mgradient, real_inner_self_eq_norm_sq]
  rw [infinityLaplacian_def, infinityLaplacian_def, hmg, hessian_smul_left, hessian_smul_right,
    hessian_comp hφ hu, hm]
  ring

end CompRules

section ChartRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instManifoldOne_wph_reg : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_wph_reg : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_wph_reg : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldENat_wph_reg : IsManifold I (⊤ : ℕ∞) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemOne_wph_reg :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemZero_wph_reg :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma mgradient_congr_of_eventuallyEq_wph {f₁ f₂ : M → ℝ} {x : M}
    (hf : f₁ =ᶠ[𝓝 x] f₂) : mgradient I f₁ x = mgradient I f₂ x := by
  rw [mgradient_def, mgradient_def, hf.mvfderiv_eq]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma memLp_rpow_of_integrableOn {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {B : Set (EuclideanSpace ℝ (Fin (d + 1)))} {p : ℝ} (hp0 : 0 < p)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hsm : AEStronglyMeasurable f (volume.restrict B))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) B volume) :
    MemLp f (ENNReal.ofReal p) (volume.restrict B) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne0 ENNReal.ofReal_ne_top hsm]
  simp only [ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ z in B, ‖f z‖ₑ ^ p = ENNReal.ofReal (∫ z in B, ‖f z‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    exact lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlint]; exact ENNReal.ofReal_lt_top

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma holderOnWith_fderiv_of_contDiffOn {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {r₀ R₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → F} (hf : ContDiffOn ℝ 2 f (ball z₀ R₀)) :
    ∃ K : ℝ≥0, HolderOnWith K (Real.toNNReal α) (fderiv ℝ f) (ball z₀ r₀) := by
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball z₀ R₀) :=
    (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mp
      (hf : ContDiffOn ℝ ((1 : ℕ) + 1) f (ball z₀ R₀)) |>.2.2
  obtain ⟨L, hL, -, hLip⟩ := exists_lip_of_contDiffOn_one_closedBall hr₀ hr₀R₀ hfd_cd
  exact exists_holderOnWith_of_lip_ball hr₀ hL hLip (Real.toNNReal_le_iff_le_coe.mpr hα1)

/-- Pullback of a weak weighted $p$-harmonic function $w$ to a coordinate ball $B_R(z_0)$ gives a
Sobolev representative $u_W \in W^{1,p}(B_R(z_0))$ solving the divergence-form metric $p$-Laplace
equation with smooth density weight $\rho_h$. -/
theorem exists_chart_weakMetricPLaplace_of_isWeakWeightedPHarmonic {d : ℕ}
    (hdim : Module.finrank ℝ E = d + 1) {h : M → ℝ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set M} (hΩ : IsOpen Ω) {w : M → ℝ}
    (hw : IsWeakWeightedPHarmonic I h p Ω w) (α : M) {z₀ : EuclideanSpace ℝ (Fin (d + 1))}
    {R : ℝ} (hKt : closedBall z₀ R ⊆ chartTarget I hdim α)
    (hKΩ : chartFromEuc I hdim α '' closedBall z₀ R ⊆ Ω) :
    let B : Opens (EuclideanSpace ℝ (Fin (d + 1))) := ⟨ball z₀ R, isOpen_ball⟩
    let ρh : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦
      chartDensityCoord I hdim α z * Real.exp (-h (chartFromEuc I hdim α z))
    ∃ uW : TauCeti.W1p volume B (ENNReal.ofReal p),
      TauCeti.W1p.value uW =ᵐ[volume.restrict (ball z₀ R)] (fun z ↦ w (chartFromEuc I hdim α z)) ∧
      ∀ ψ : 𝓓(B, ℝ),
        ∫ z in ball z₀ R,
            ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (chartMetricOpCoord I hdim α z)
                (TauCeti.W1p.gradient uW z),
              ∇ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ = 0 := by
  intro B ρh
  let μ := TauCeti.riemannianVolume I M
  obtain ⟨g, hg_loc, hweak_w⟩ := (isWeakWeightedPHarmonic_def I h p Ω w).mp hw
  have hBt : (B : Set _) ⊆ chartTarget I hdim α := ball_subset_closedBall.trans hKt
  obtain ⟨hUo, hUch, -, himg, hfrom⟩ := chartU_props hdim α isOpen_ball hBt
  let U := (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' (B : Set _)
  have hU_eq : U = (extChartAt I α).source ∩ chartToEuc I hdim α ⁻¹' ball z₀ R := rfl
  have hU_Ω : U ⊆ Ω := by
    rw [hU_eq, ← hfrom]; exact (image_mono ball_subset_closedBall).trans hKΩ
  let K_M : Set M := chartFromEuc I hdim α '' closedBall z₀ R
  have hKMc : IsCompact K_M := (isCompact_closedBall z₀ R).image_of_continuousOn
    ((contMDiffOn_chartFromEuc hdim α).continuousOn.mono hKt)
  have hKM_src : K_M ⊆ (extChartAt I α).source := by
    rintro _ ⟨z, hz, rfl⟩
    rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hKt hz)
  have hKM_ch : K_M ⊆ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρb, hGb⟩ :=
    exists_uniformBounds_chartMetricCoord (I := I) hdim α (isCompact_closedBall z₀ R) hKt
  let C_cov : ℝ := (Real.sqrt m_G)⁻¹
  have hCcov_pos : 0 < C_cov := inv_pos.mpr (Real.sqrt_pos.mpr hmG)
  have hcov_le : ∀ z ∈ closedBall z₀ R, ∀ v : TangentSpace I (chartFromEuc I hdim α z),
      ‖chartCovecCoord I hdim α (chartFromEuc I hdim α z) v‖ ≤ C_cov * ‖v‖ := fun z hz v ↦ by
    have hxs : chartFromEuc I hdim α z ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hKt hz)
    have h1 := (hGb z hz (chartCovecCoord I hdim α (chartFromEuc I hdim α z) v)).1
    have h2 := inner_eq_chartMetricOpCoord hdim α hxs v v
    rw [chartToEuc_chartFromEuc hdim (hKt hz)] at h2
    rw [← h2, real_inner_self_eq_norm_sq] at h1
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul hmG.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hmG)).mpr hsq
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 1 ≤ p := hp.le
  rw [hasLocalWeakMGradientLp_def] at hg_loc
  have huM_p : IntegrableOn (fun x ↦ |w x| ^ p) K_M μ := (hg_loc.2.2.1 K_M hKΩ hKMc).1
  have hgM_p : IntegrableOn (fun x ↦ ‖g x‖ ^ p) K_M μ := (hg_loc.2.2.1 K_M hKΩ hKMc).2
  have huM_1 : IntegrableOn w K_M μ :=
    ((integrableOn_const (C := (1 : ℝ)) hKMc.measure_lt_top.ne).add huM_p).mono'
      (hg_loc.1.mono_measure (Measure.restrict_mono hKΩ le_rfl))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact norm_le_one_add_rpow hp1 (abs_nonneg _))
  have hfr_bd : ∃ C_fr : ℝ, 0 ≤ C_fr ∧ ∀ i : Fin (d + 1), ∀ x ∈ K_M,
      ‖chartLocalFrame (I := I) α ((finCongr hdim).symm i) x‖ ≤ C_fr := by
    have hfr_cont : ∀ i : Fin (d + 1),
        ContinuousOn (fun x ↦ ‖chartLocalFrame (I := I) α ((finCongr hdim).symm i) x‖) K_M :=
      fun i ↦ by
        have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
          (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) ((finCongr hdim).symm i)
        rw [TangentBundle.trivializationAt_baseSet] at h1
        simpa only [chartLocalFrame_def, Function.comp_def] using
          (TauCeti.continuous_norm_bundle E
            (fun x : M ↦ TangentSpace I x)).comp_continuousOn (h1.continuousOn.mono hKM_ch)
    have hCi : ∀ i : Fin (d + 1), ∃ Ci ≥ 0, ∀ x ∈ K_M,
        ‖chartLocalFrame (I := I) α ((finCongr hdim).symm i) x‖ ≤ Ci := fun i ↦ by
      obtain ⟨M₀, hM₀⟩ := hKMc.exists_bound_of_continuousOn (hfr_cont i)
      exact ⟨max M₀ (0 : ℝ), le_max_right M₀ 0, fun x hx ↦ by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
          (hM₀ x hx).trans (le_max_left M₀ 0)⟩
    choose Ci hCi_nn hCi using hCi
    exact ⟨Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ Ci,
      (hCi_nn 0).trans (Finset.le_sup' Ci (Finset.mem_univ 0)),
      fun i x hx ↦ (hCi i x hx).trans (Finset.le_sup' Ci (Finset.mem_univ i))⟩
  obtain ⟨C_fr, hCfr_nn, hCfr⟩ := hfr_bd
  obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ := exists_compact_cutoff_of_compact_subset_open (I := I)
    ((isOpen_extChartAt_source α).inter hΩ) hKMc (subset_inter hKM_src hKΩ)
  have hgM_props : ∀ i : Fin (d + 1),
      IntegrableOn (fun x ↦
        inner ℝ (g x) (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)) K_M μ ∧
      IntegrableOn (fun x ↦
        ‖inner ℝ (g x) (chartLocalFrame (I := I) α ((finCongr hdim).symm i) x)‖ ^ p) K_M μ :=
    fun i ↦ by
      let eᵢ := chartLocalFrame (I := I) α ((finCongr hdim).symm i)
      let χe : (x : M) → TangentSpace I x :=
        fun x ↦ if x ∈ (extChartAt I α).source then χ x • eᵢ x else 0
      have he_cont : ContMDiffOn I I.tangent ∞ (T% eᵢ) (extChartAt I α).source := by
        have h1 := (trivializationAt E (TangentSpace I) α).contMDiffOn_localFrame_baseSet
          (I := I) (n := (∞ : ℕ∞ω)) (Module.finBasis ℝ E) ((finCongr hdim).symm i)
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] at h1
        simpa only [eᵢ, chartLocalFrame_def] using h1
      have hχe_ts : tsupport (α := E) χe ⊆ tsupport χ := closure_minimal (fun x hx ↦ by
        by_contra hnot; apply hx; change χe x = 0; dsimp only [χe]
        split_ifs with hxs
        · rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
        · rfl) (isClosed_tsupport χ)
      have hχe_cd : ContMDiff I I.tangent ∞ (T% χe) := fun x ↦ by
        by_cases hxs : x ∈ (extChartAt I α).source
        · refine (((hχcd.contMDiffOn (s := (extChartAt I α).source)).smul_section
              he_cont).contMDiffAt
                ((isOpen_extChartAt_source α).mem_nhds hxs)).congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with y hy
          exact congrArg (TotalSpace.mk' E y) (ite_eq_left hy)
        · have hnot : x ∉ tsupport χ := fun h ↦ hxs (hχsupp h).1
          refine (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with y hy
          have h0 : χe y = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hy (hχe_ts h)
          simp only [h0]; rfl
      have hsm_Ω := (hg_loc.2.2.2 χe hχe_cd
        (hχc.of_isClosed_subset (isClosed_tsupport (α := E) χe) hχe_ts)
        (hχe_ts.trans (hχsupp.trans inter_subset_right))).1
      have hsm_K : AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (eᵢ x)) (μ.restrict K_M) :=
        (hsm_Ω.mono_measure (Measure.restrict_mono hKΩ le_rfl)).congr
          ((ae_restrict_mem hKMc.measurableSet).mono fun x hx ↦ by
            have h1 : χe x = eᵢ x := by
              dsimp only [χe]; rw [ite_eq_left (hKM_src hx), hχone x hx, one_smul]
            exact congrArg (inner ℝ (g x)) h1)
      have h_p : IntegrableOn (fun x ↦ ‖inner ℝ (g x) (eᵢ x)‖ ^ p) K_M μ :=
        ((hgM_p).mul_const (C_fr ^ p)).mono'
          ((Real.continuous_rpow_const (q := p) hp0.le).comp_aestronglyMeasurable hsm_K.norm)
          ((ae_restrict_mem hKMc.measurableSet).mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
            calc |inner ℝ (g x) (eᵢ x)| ^ p
                ≤ (‖g x‖ * ‖eᵢ x‖) ^ p :=
                  Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm _ _) hp0.le
              _ ≤ (‖g x‖ * C_fr) ^ p :=
                  Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_left (hCfr i x hx) (norm_nonneg _)) hp0.le
              _ = ‖g x‖ ^ p * C_fr ^ p := Real.mul_rpow (norm_nonneg _) hCfr_nn)
      have h_1 : IntegrableOn (fun x ↦ inner ℝ (g x) (eᵢ x)) K_M μ :=
        ((integrableOn_const (C := (1 : ℝ)) hKMc.measure_lt_top.ne).add h_p).mono' hsm_K
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact norm_le_one_add_rpow hp1 (abs_nonneg _))
      exact ⟨h_1, h_p⟩
  let uE : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦ w (chartFromEuc I hdim α z)
  let gE : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) := fun z ↦
    chartCovecCoord I hdim α (chartFromEuc I hdim α z) (g (chartFromEuc I hdim α z))
  have huE_int : IntegrableOn uE B volume :=
    integrableOn_chartFromEuc hdim α isOpen_ball (isCompact_closedBall z₀ R)
      ball_subset_closedBall hKt huM_1
  have hgE_int : ∀ i : Fin (d + 1), IntegrableOn (fun z ↦ gE z i) (ball z₀ R) volume := fun i ↦ by
    simpa only [gE, chartCovecCoord_apply] using
      integrableOn_chartFromEuc hdim α isOpen_ball (isCompact_closedBall z₀ R)
        ball_subset_closedBall hKt (hgM_props i).1
  have hgE_sm : AEStronglyMeasurable gE (volume.restrict (B : Set _)) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        (hgE_int i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hgE_p : IntegrableOn (fun z ↦ ‖gE z‖ ^ p) B volume := by
    have hdom : IntegrableOn (fun z ↦ C_cov ^ p * ‖g (chartFromEuc I hdim α z)‖ ^ p) B volume :=
      (integrableOn_chartFromEuc hdim α isOpen_ball (isCompact_closedBall z₀ R)
        ball_subset_closedBall hKt hgM_p).const_mul (C_cov ^ p)
    refine hdom.mono'
      ((Real.continuous_rpow_const (q := p) hp0.le).comp_aestronglyMeasurable hgE_sm.norm)
      ((ae_restrict_mem B.isOpen.measurableSet).mono fun z hz ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.mul_rpow hCcov_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hcov_le z (ball_subset_closedBall hz) _) hp0.le
  have huE_lp : MemLp uE (ENNReal.ofReal p) (volume.restrict (B : Set _)) :=
    memLp_rpow_of_integrableOn hp0 huE_int.aestronglyMeasurable
      (integrableOn_chartFromEuc hdim α isOpen_ball (isCompact_closedBall z₀ R)
        ball_subset_closedBall hKt huM_p)
  have hgE_lp : MemLp gE (ENNReal.ofReal p) (volume.restrict (B : Set _)) :=
    memLp_rpow_of_integrableOn hp0 hgE_sm hgE_p
  have hibp : ∀ i (φ : 𝓓(B, ℝ)),
      ∫ z, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE z =
        -∫ z, (φ : _ → ℝ) z * gE z i := fun i φ ↦ by
    obtain ⟨hKc_φ, hKU, hts, hXφ_cd, hdiv⟩ :=
      chartBallTestField_spec hdim α isOpen_ball hBt i φ
    let X_φ := chartBallTestField I hdim α B isOpen_ball i φ
    have hXφ_c : HasCompactSupport (β := E) X_φ := HasCompactSupport.of_support_subset_isCompact
      hKc_φ ((subset_tsupport (α := E) X_φ).trans hts)
    have hXφ_U : tsupport (α := E) X_φ ⊆ U := hts.trans hKU
    have hM_ibp := (hg_loc.2.2.2 X_φ hXφ_cd hXφ_c (hXφ_U.trans hU_Ω)).2
    have hzero_U : ∀ {F : M → ℝ}, (∀ x ∉ U, F x = 0) →
        ∫ x in Ω, F x ∂μ = ∫ x in U, F x ∂μ := fun {F} hFoff ↦ by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hFoff x fun h ↦ hx (hU_Ω h),
        setIntegral_eq_integral_of_forall_compl_eq_zero hFoff]
    have hL_eq : ∫ x in Ω, w x * divergence I X_φ x ∂μ =
        ∫ z, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE z := by
      rw [hzero_U (fun x hx ↦ by
          rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hXφ_U h), mul_zero]),
        hU_eq, setIntegral_chartToEuc hdim α hUch hUo.measurableSet, himg]
      have hcongr : ∫ z in ball z₀ R, chartDensityCoord I hdim α z •
            (w (chartFromEuc I hdim α z) * divergence I X_φ (chartFromEuc I hdim α z)) =
          ∫ z in ball z₀ R, lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) * uE z :=
        setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
          have hdiv_z : chartDensityCoord I hdim α z *
              divergence I X_φ (chartFromEuc I hdim α z) =
              lineDeriv ℝ (φ : _ → ℝ) z (EuclideanSpace.single i 1) := hdiv z hz
          rw [smul_eq_mul]; dsimp only [uE]; rw [mul_left_comm, hdiv_z, mul_comm]
      rw [hcongr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z₀ R) fun z hz ↦ by
        have hev : (φ : _ → ℝ) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport (φ : _ → ℝ)).isOpen_compl.mem_nhds
            (fun h ↦ hz (φ.tsupport_subset h))] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [hev.lineDeriv_eq]; simp
    have hR_eq : ∫ x in Ω, inner ℝ (g x) (X_φ x) ∂μ = ∫ z, (φ : _ → ℝ) z * gE z i := by
      rw [hzero_U (fun x hx ↦ by
          have hX0 : X_φ x = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hXφ_U h)
          simp [hX0]),
        hU_eq, setIntegral_chartToEuc hdim α hUch hUo.measurableSet, himg]
      have hcongr : ∫ z in ball z₀ R, chartDensityCoord I hdim α z •
            inner ℝ (g (chartFromEuc I hdim α z)) (X_φ (chartFromEuc I hdim α z)) =
          ∫ z in ball z₀ R, (φ : _ → ℝ) z * gE z i :=
        setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
          let x := chartFromEuc I hdim α z
          have hxs : x ∈ (extChartAt I α).source := by
            rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hBt hz)
          have hX_val : X_φ x = ((φ : _ → ℝ) z / chartDensityCoord I hdim α z) •
              chartLocalFrame (I := I) α ((finCongr hdim).symm i) x := by
            change chartBallTestField I hdim α (ball z₀ R) isOpen_ball i φ x = _
            rw [chartBallTestField_apply_of_mem hdim α isOpen_ball i φ hxs,
              chartToEuc_chartFromEuc hdim (hBt hz), chartDensityCoord_def]
          rw [smul_eq_mul, hX_val, real_inner_smul_right, ← mul_assoc,
            mul_div_cancel₀ _ (chartDensityCoord_pos hdim α (hBt hz)).ne']
          exact congrArg ((φ : _ → ℝ) z * ·) (chartCovecCoord_apply hdim α x (g x) i).symm
      rw [hcongr]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball z₀ R) fun z hz ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (φ.tsupport_subset h)), zero_mul]
    rw [← hL_eq, ← hR_eq, hM_ibp]
  have hweak := hasWeakFDerivOn_of_coord_ibp_euc huE_int (fun i ↦ hgE_int i) hibp
  let uW : TauCeti.W1p volume B (ENNReal.ofReal p) :=
    TauCeti.W1p.mk (huE_lp.toLp _) (hgE_lp.toLp _)
      ((hweak.congr_ae huE_lp.coeFn_toLp.symm).congr_ae_deriv
        (hgE_lp.coeFn_toLp.mono fun _ h ↦ congrArg (innerSL ℝ) h.symm))
  have huW_val : TauCeti.W1p.value uW =ᵐ[volume.restrict (ball z₀ R)] uE := by
    rw [TauCeti.W1p.value_mk]; exact huE_lp.coeFn_toLp
  have huW_grad : TauCeti.W1p.gradient uW =ᵐ[volume.restrict (ball z₀ R)] gE := by
    rw [TauCeti.W1p.gradient_mk]; exact hgE_lp.coeFn_toLp
  refine ⟨uW, huW_val, fun ψ ↦ ?_⟩
  let ψE : E → ℝ := (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) ∘ chartModelEquiv hdim
  have hψE_cd : ContDiff ℝ (∞ : ℕ∞ω) ψE :=
    (ψ.contDiff.comp (chartModelEquiv hdim).contDiff).of_le (by simp)
  have hψE_c : HasCompactSupport ψE :=
    ψ.hasCompactSupport.comp_homeomorph (chartModelEquiv hdim).toHomeomorph
  have hψE_ts_eq : tsupport ψE = (chartModelEquiv hdim) ⁻¹' tsupport (ψ : _ → ℝ) := by
    simp only [tsupport, show Function.support ψE = (chartModelEquiv hdim) ⁻¹'
      Function.support (ψ : _ → ℝ) from rfl]
    exact ((chartModelEquiv hdim).toHomeomorph.preimage_closure _).symm
  have hψE_ts : tsupport ψE ⊆ (extChartAt I α).target := by
    rw [hψE_ts_eq]
    intro y hy
    have hmem := hBt (ψ.tsupport_subset hy)
    rw [chartTarget_def, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at hmem
    exact hmem
  obtain ⟨φ, hφ_cd, hφ_c, hφ_supp, hφ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := (∞ : ℕ∞ω)) (c := α)
      hψE_cd hψE_c hψE_ts
  have hφ_cd' : ContMDiff I 𝓘(ℝ) ∞ φ := hφ_cd.of_le (by simp)
  have hφ_U : tsupport φ ⊆ U := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hφ_supp hx
    have hyt : y ∈ (extChartAt I α).target := hψE_ts hy
    have hxs : (extChartAt I α).symm y ∈ (extChartAt I α).source := (extChartAt I α).map_target hyt
    rw [hψE_ts_eq] at hy
    refine ⟨hxs, ?_⟩
    rw [mem_preimage, chartToEuc_def, Function.comp_apply, (extChartAt I α).right_inv hyt]
    exact ψ.tsupport_subset hy
  have hweak_M := hweak_w φ hφ_cd' hφ_c (hφ_U.trans hU_Ω)
  have hM_eq_U : ∫ x in Ω, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (mgradient I φ x) * Real.exp (-h x)
        ∂μ =
      ∫ x in U, inner ℝ (TauCeti.PDE.pLaplaceVec p (g x)) (mgradient I φ x) * Real.exp (-h x)
        ∂μ := by
    have hzero : ∀ x ∉ U, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (mgradient I φ x) * Real.exp (-h x) =
        0 := fun x hx ↦ by
      have hmg0 : mgradient I φ x = 0 := mgradient_eq_zero_iff.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hφ_U h)).mvfderiv_eq.trans mvfderiv_zero)
      simp [hmg0]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hzero x fun h ↦ hx (hU_Ω h),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) hzero]
    refine setIntegral_congr_fun hUo.measurableSet fun x _ ↦ ?_
    rw [TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left]
  rw [hM_eq_U, hU_eq, setIntegral_chartToEuc hdim α hUch hUo.measurableSet, himg] at hweak_M
  have hgrad_φ : ∀ z ∈ ball z₀ R,
      chartCovecCoord I hdim α (chartFromEuc I hdim α z)
        (mgradient I φ (chartFromEuc I hdim α z)) = ∇ (ψ : _ → ℝ) z := fun z hz ↦ by
    have hxs : chartFromEuc I hdim α z ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hBt hz)
    have hright : chartToEuc I hdim α (chartFromEuc I hdim α z) = z :=
      chartToEuc_chartFromEuc hdim (hBt hz)
    have hdiff : DifferentiableAt ℝ (ψ : _ → ℝ) (chartToEuc I hdim α (chartFromEuc I hdim α z)) :=
      by rw [hright]; exact (ψ.contDiff.differentiable (by simp) z)
    have hev_φ : φ =ᶠ[𝓝 (chartFromEuc I hdim α z)] (ψ : _ → ℝ) ∘ chartToEuc I hdim α := by
      filter_upwards [(isOpen_extChartAt_source α).mem_nhds hxs] with x hx
      have hev := hφ_eq (extChartAt I α x) ((extChartAt I α).map_source hx)
      rw [(extChartAt I α).left_inv hx] at hev
      simpa only [Function.comp_apply, chartToEuc_def, ψE] using hev
    have hcg := chartCovecCoord_mgradient_eq_gradient hdim α hxs hdiff hev_φ
    rwa [hright] at hcg
  have hcongr_int : ∫ z in ball z₀ R,
        ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (chartMetricOpCoord I hdim α z)
            (TauCeti.W1p.gradient uW z),
          ∇ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ =
      ∫ z in ball z₀ R, chartDensityCoord I hdim α z •
        (inner ℝ (TauCeti.PDE.pLaplaceVec p (g (chartFromEuc I hdim α z)))
            (mgradient I φ (chartFromEuc I hdim α z)) *
          Real.exp (-h (chartFromEuc I hdim α z))) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp huW_grad] with z hzG hzB
    have hxs : chartFromEuc I hdim α z ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact chartFromEuc_mem_chart_source hdim (hBt hzB)
    have h2 := inner_pLaplaceVec_eq_metricPLaplaceVecCoord hdim α hxs p
      (g (chartFromEuc I hdim α z)) (mgradient I φ (chartFromEuc I hdim α z))
    rw [chartToEuc_chartFromEuc hdim (hBt hzB)] at h2
    rw [hzG hzB, real_inner_smul_left, ← hgrad_φ z hzB, ← h2, smul_eq_mul]
    dsimp only [ρh, gE]; ring
  rw [hcongr_int, hweak_M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Choice of concentric coordinate ball radii `0 < R < R₀` around `chartToEuc I hdim c c`
mapping inside both the chart target and `Ω`. -/
theorem chart_ball_radii {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {Ω : Set M} (hΩ : IsOpen Ω) {c : M} (hc : c ∈ Ω) :
    ∃ R R₀ : ℝ, 0 < R ∧ R < R₀ ∧
      closedBall (chartToEuc I hdim c c) R ⊆ chartTarget I hdim c ∧
      chartFromEuc I hdim c '' closedBall (chartToEuc I hdim c c) R ⊆ Ω ∧
      ball (chartToEuc I hdim c c) R₀ ⊆ chartTarget I hdim c ∧
      chartFromEuc I hdim c '' ball (chartToEuc I hdim c c) R₀ ⊆ Ω := by
  let z₀ := chartToEuc I hdim c c
  have hcc : c ∈ (chartAt H c).source := mem_chart_source H c
  have hz₀_t : z₀ ∈ chartTarget I hdim c := chartToEuc_mem_chartTarget hdim hcc
  have hcont : ContinuousAt (chartFromEuc I hdim c) z₀ :=
    (contMDiffOn_chartFromEuc hdim c).continuousOn.continuousAt
      ((isOpen_chartTarget hdim c).mem_nhds hz₀_t)
  have hmem_pre : chartFromEuc I hdim c z₀ ∈ Ω := by
    rw [chartFromEuc_chartToEuc hdim hcc]; exact hc
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((isOpen_chartTarget hdim c).mem_nhds hz₀_t) (hcont.preimage_mem_nhds (hΩ.mem_nhds hmem_pre))
  let R₀ : ℝ := s / 2
  let R : ℝ := R₀ / 2
  have hR₀ : 0 < R₀ := half_pos hs_pos
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hR₀_sub : closedBall z₀ R₀ ⊆ chartTarget I hdim c ∩ chartFromEuc I hdim c ⁻¹' Ω :=
    (closedBall_subset_ball (half_lt_self hs_pos)).trans hs_sub
  exact ⟨R, R₀, half_pos hR₀, hR_lt,
    ((closedBall_subset_closedBall hR_lt.le).trans hR₀_sub).trans inter_subset_left,
    image_subset_iff.mpr (((closedBall_subset_closedBall hR_lt.le).trans hR₀_sub).trans
      inter_subset_right),
    (ball_subset_closedBall.trans hR₀_sub).trans inter_subset_left,
    image_subset_iff.mpr ((ball_subset_closedBall.trans hR₀_sub).trans inter_subset_right)⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Smoothness (`C³` on `ball z₀ R₀`), uniform positivity, Lipschitz, and ellipticity bounds on
`ball z₀ R` for the coordinate weighted density `ρh` and inverse metric operator `G`. -/
theorem chart_weight_and_metric_bounds {d : ℕ} (hdim : Module.finrank ℝ E = d + 1)
    {h : M → ℝ} {Ω : Set M} (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) (c : M)
    {z₀ : EuclideanSpace ℝ (Fin (d + 1))} {R R₀ : ℝ} (hR : 0 < R) (hR_lt : R < R₀)
    (hcb_R : closedBall z₀ R ⊆ chartTarget I hdim c)
    (hK_Ω : chartFromEuc I hdim c '' closedBall z₀ R ⊆ Ω)
    (hball_R₀ : ball z₀ R₀ ⊆ chartTarget I hdim c)
    (hball_Ω : chartFromEuc I hdim c '' ball z₀ R₀ ⊆ Ω) :
    let ρh : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦
      chartDensityCoord I hdim c z * Real.exp (-h (chartFromEuc I hdim c z))
    let G := chartMetricOpCoord I hdim c
    ContDiffOn ℝ 3 ρh (ball z₀ R₀) ∧ ContDiffOn ℝ 3 G (ball z₀ R₀) ∧
    ∃ m_ρh M_ρh L_ρ m_G M_G L_G : ℝ,
      0 < m_ρh ∧ m_ρh ≤ M_ρh ∧ 0 ≤ L_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧ 0 ≤ L_G ∧
      (∀ z ∈ ball z₀ R, m_ρh ≤ ρh z ∧ ρh z ≤ M_ρh) ∧
      (∀ z₁ ∈ ball z₀ R, ∀ z₂ ∈ ball z₀ R, |ρh z₁ - ρh z₂| ≤ L_ρ * ‖z₁ - z₂‖) ∧
      (∀ z ∈ ball z₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G z ξ, ξ⟫_ℝ ∧ ⟪G z ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧
      (∀ z₁ ∈ ball z₀ R, ∀ z₂ ∈ ball z₀ R, ‖G z₁ - G z₂‖ ≤ L_G * ‖z₁ - z₂‖) := by
  intro ρh G
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_chartMetricCoord (I := I) hdim c (isCompact_closedBall z₀ R) hcb_R
  have hh_comp3 : ContDiffOn ℝ 3 (fun z ↦ Real.exp (-h (chartFromEuc I hdim c z))) (ball z₀ R₀) :=
    Real.contDiff_exp.contDiffOn.comp (contMDiffOn_iff_contDiffOn.mp <|
      (hh.neg.comp (((contMDiffOn_chartFromEuc hdim c).of_le (by simp)).mono hball_R₀)
        fun z hz ↦ hball_Ω ⟨z, hz, rfl⟩)) (fun _ _ ↦ Set.mem_univ _)
  have hρh_cd3 : ContDiffOn ℝ 3 ρh (ball z₀ R₀) :=
    (((contDiffOn_chartDensityCoord hdim c).of_le (by simp)).mono hball_R₀).mul hh_comp3
  have hG_cd3 : ContDiffOn ℝ 3 G (ball z₀ R₀) :=
    ((contDiffOn_chartMetricOpCoord hdim c).of_le (by simp)).mono hball_R₀
  have hne : (closedBall z₀ R).Nonempty := ⟨z₀, mem_closedBall_self hR.le⟩
  have hcont_e : ContinuousOn (fun z ↦ Real.exp (-h (chartFromEuc I hdim c z)))
      (closedBall z₀ R) :=
    Real.continuous_exp.continuousOn.comp
      ((hh.continuousOn.neg.comp ((contMDiffOn_chartFromEuc hdim c).continuousOn.mono hcb_R)
        fun z hz ↦ hK_Ω ⟨z, hz, rfl⟩)) (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨z₁, -, hmin⟩ := (isCompact_closedBall z₀ R).exists_isMinOn hne hcont_e
  obtain ⟨z₂, hz₂, hmax⟩ := (isCompact_closedBall z₀ R).exists_isMaxOn hne hcont_e
  let m_e := Real.exp (-h (chartFromEuc I hdim c z₁))
  let M_e := Real.exp (-h (chartFromEuc I hdim c z₂))
  have hme : 0 < m_e := Real.exp_pos _
  obtain ⟨L_ρ, hLρ, -, hρ_l⟩ :=
    exists_lip_of_contDiffOn_one_closedBall hR hR_lt (hρh_cd3.of_le (by norm_num))
  obtain ⟨L_G, hLG, -, hG_l⟩ :=
    exists_lip_of_contDiffOn_one_closedBall hR hR_lt (hG_cd3.of_le (by norm_num))
  refine ⟨hρh_cd3, hG_cd3, m_ρ * m_e, M_ρ * M_e, L_ρ, m_G, M_G, L_G,
    mul_pos hmρ hme, mul_le_mul hMρ (hmin hz₂) hme.le (hmρ.le.trans hMρ), hLρ, hmG, hMG, hLG,
    fun z hz ↦ ⟨mul_le_mul (hρ_b z (ball_subset_closedBall hz)).1
        (hmin (ball_subset_closedBall hz)) hme.le
        (chartDensityCoord_pos (I := I) hdim c (hcb_R (ball_subset_closedBall hz))).le,
      mul_le_mul (hρ_b z (ball_subset_closedBall hz)).2 (hmax (ball_subset_closedBall hz))
        (Real.exp_pos _).le (hmρ.le.trans hMρ)⟩,
    fun z₁ hz₁ z₂ hz₂ ↦ by simpa only [Real.norm_eq_abs] using hρ_l z₁ hz₁ z₂ hz₂,
    fun z hz ↦ hG_e z (ball_subset_closedBall hz), hG_l⟩

private lemma local_c1alpha_of_isWeakWeightedPHarmonic {d : ℕ}
    (hdim : Module.finrank ℝ E = d + 1) {h : M → ℝ} {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ}
    (hw : IsWeakWeightedPHarmonic I h p Ω w) {c : M} (hc : c ∈ Ω) :
    ∃ U : Set M, ∃ vLoc : M → ℝ, IsOpen U ∧ c ∈ U ∧ U ⊆ Ω ∧
      ContMDiffOn I 𝓘(ℝ) 1 vLoc U ∧
      vLoc =ᵐ[(TauCeti.riemannianVolume I M).restrict U] w := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  let z₀ := chartToEuc I hdim c c
  obtain ⟨R, R₀, hR, hR_lt, hcb_R, hK_Ω, hball_R₀, hball_Ω⟩ := chart_ball_radii (I := I) hdim hΩ hc
  obtain ⟨-, -, m_ρh, M_ρh, L_ρ, m_G, M_G, L_G, hmρh, hMρh, hLρ, hmG, hMG, hLG,
    hρb, hρl, hGe, hGl⟩ :=
    chart_weight_and_metric_bounds (I := I) hdim hh c hR hR_lt hcb_R hK_Ω hball_R₀ hball_Ω
  obtain ⟨uW, huW_val, huW_sol⟩ :=
    exists_chart_weakMetricPLaplace_of_isWeakWeightedPHarmonic hdim hp hΩ hw c hcb_R hK_Ω
  have huW_sol' : ∀ ψ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ),
      ∫ z in ball z₀ R,
          ⟪(chartDensityCoord I hdim c z * Real.exp (-h (chartFromEuc I hdim c z))) •
            TauCeti.PDE.metricPLaplaceVec p (chartMetricOpCoord I hdim c z)
              (TauCeti.W1p.gradient uW z),
            ∇ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ =
        ∫ z in ball z₀ R,
          (0 * (chartDensityCoord I hdim c z * Real.exp (-h (chartFromEuc I hdim c z))) *
            signedPower p (TauCeti.W1p.value uW z)) * ψ z := by
    intro ψ; simpa only [zero_mul, integral_zero] using huW_sol ψ
  obtain ⟨-, vE, -, -, -, hvE_cd, hvE_ae, -, -⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen hp hR hmρh hMρh hLρ hmG hMG hLG
      (aesm_of_lip_ball hLρ hρl) (aesm_of_lip_ball hLG hGl) hρb hρl
      (fun z hz ↦ chartMetricOpCoord_isSymmetric (I := I) hdim c
        (hcb_R (ball_subset_closedBall hz)))
      hGe hGl huW_sol'
  let U : Set M := (extChartAt I c).source ∩ chartToEuc I hdim c ⁻¹' ball z₀ (R / 4)
  let vLoc : M → ℝ := vE ∘ chartToEuc I hdim c
  have hBt4 : ball z₀ (R / 4) ⊆ chartTarget I hdim c :=
    (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_R)
  obtain ⟨hU_open, hU_ch, -, -, hfrom4⟩ := chartU_props hdim c isOpen_ball hBt4
  have hcU : c ∈ U := ⟨by rw [extChartAt_source (I := I)]; exact mem_chart_source H c,
    mem_ball_self (by positivity)⟩
  have hU_Ω : U ⊆ Ω := by
    dsimp only [U]; rw [← hfrom4]
    exact (image_mono ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)).trans hK_Ω
  have hvLoc_cd : ContMDiffOn I 𝓘(ℝ) 1 vLoc U :=
    (hvE_cd.contMDiffOn).comp ((contMDiffOn_chartToEuc hdim c).of_le (by simp) |>.mono hU_ch)
      (fun _ hx ↦ hx.2)
  have hv_ae_ball : (fun z ↦ vE z) =ᵐ[volume.restrict (ball z₀ (R / 4))]
      fun z ↦ w (chartFromEuc I hdim c z) :=
    hvE_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huW_val)
  have hvLoc_ae : vLoc =ᵐ[(TauCeti.riemannianVolume I M).restrict U] w := by
    refine (ae_chartFromEuc_iff hdim c isOpen_ball hBt4).mp ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, hv_ae_ball] with z hzB hzEq
    change vE (chartToEuc I hdim c (chartFromEuc I hdim c z)) = w (chartFromEuc I hdim c z)
    rw [chartToEuc_chartFromEuc hdim (hBt4 hzB), hzEq]
  exact ⟨U, vLoc, hU_open, hcU, hU_Ω, hvLoc_cd, hvLoc_ae⟩

private lemma c3_and_pde_off_critical_of_c1 {d : ℕ}
    (hdim : Module.finrank ℝ E = d + 1) {h : M → ℝ} {p : ℝ} (hp : 1 < p)
    {Ω : Set M} (hΩ : IsOpen Ω) (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w₀ : M → ℝ}
    (hw₀_cd : ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω)
    (hw₀_weak : IsWeakWeightedPHarmonic I h p Ω w₀) {x : M} (hx : x ∈ Ω)
    (hgx : mgradient I w₀ x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 3 w₀ x ∧
      weightedLaplacian I h w₀ x +
        (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2 = 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
  let z₀ := chartToEuc I hdim x x
  let ρh : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦
    chartDensityCoord I hdim x z * Real.exp (-h (chartFromEuc I hdim x z))
  let G := chartMetricOpCoord I hdim x
  have hxx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxs : x ∈ (extChartAt I x).source := by rwa [extChartAt_source (I := I)]
  have hz₀_t : z₀ ∈ chartTarget I hdim x := chartToEuc_mem_chartTarget hdim hxx
  obtain ⟨R, R₀, hR, hR_lt, hcb_R, hK_Ω, hball_R₀, hball_Ω⟩ :=
    chart_ball_radii (I := I) hdim hΩ hx
  obtain ⟨hρh_cd3, hG_cd3, m_ρh, M_ρh, L_ρ, m_G, M_G, L_G, hmρh, hMρh, hLρ, hmG, hMG, hLG,
    hρb_R, hρl_R, hG_e, hGl_R⟩ :=
    chart_weight_and_metric_bounds (I := I) hdim hh x hR hR_lt hcb_R hK_Ω hball_R₀ hball_Ω
  obtain ⟨uW, huW_val, huW_sol⟩ :=
    exists_chart_weakMetricPLaplace_of_isWeakWeightedPHarmonic hdim hp hΩ hw₀_weak x hcb_R hK_Ω
  have huW_sol' : ∀ ψ : 𝓓(⟨ball z₀ R, isOpen_ball⟩, ℝ),
      ∫ z in ball z₀ R,
          ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (G z) (TauCeti.W1p.gradient uW z),
            ∇ (ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ =
        ∫ z in ball z₀ R, (0 * ρh z * signedPower p (TauCeti.W1p.value uW z)) * ψ z := by
    intro ψ; simpa only [zero_mul, integral_zero] using huW_sol ψ
  obtain ⟨α, vE, Kg, hα0, hα1, hvE_cd, hvE_ae, hgvE_ae, hgvE_h⟩ :=
    exists_c1alpha_of_weakMetricPLaplace_eigen hp hR hmρh hMρh hLρ hmG hMG hLG
      (aesm_of_lip_ball hLρ hρl_R) (aesm_of_lip_ball hLG hGl_R) hρb_R hρl_R
      (fun z hz ↦ chartMetricOpCoord_isSymmetric (I := I) hdim x
        (hcb_R (ball_subset_closedBall hz))) hG_e hGl_R huW_sol'
  let vM : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := w₀ ∘ chartFromEuc I hdim x
  have hvM_cd : ContDiffOn ℝ 1 vM (ball z₀ (R / 4)) :=
    contMDiffOn_iff_contDiffOn.mp <| hw₀_cd.comp
      (((contMDiffOn_chartFromEuc hdim x).of_le (by simp)).mono
        ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_R)))
      (fun z hz ↦ hK_Ω ⟨z, ball_subset_closedBall (ball_subset_ball (by linarith) hz), rfl⟩)
  have hvM_ae : vE =ᵐ[volume.restrict (ball z₀ (R / 4))] vM :=
    hvE_ae.symm.trans
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) huW_val)
  have hvE_eq_vM : EqOn vE vM (ball z₀ (R / 4)) :=
    Measure.eqOn_open_of_ae_eq hvM_ae isOpen_ball hvE_cd.continuousOn hvM_cd.continuousOn
  have hw₀_eq_vE : w₀ =ᶠ[𝓝 x] vE ∘ chartToEuc I hdim x := by
    have hU4_open : IsOpen ((extChartAt I x).source ∩ chartToEuc I hdim x ⁻¹' ball z₀ (R / 4)) :=
      (chartU_props hdim x isOpen_ball
        ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hcb_R))).1
    refine Filter.mem_of_superset (hU4_open.mem_nhds ⟨hxs, mem_ball_self (by positivity)⟩)
      fun y hy ↦ ?_
    have hy_ch : y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]; exact hy.1
    have heq_y := (hvE_eq_vM hy.2).symm
    change w₀ (chartFromEuc I hdim x (chartToEuc I hdim x y)) = vE (chartToEuc I hdim x y) at heq_y
    rwa [chartFromEuc_chartToEuc hdim hy_ch] at heq_y
  have hgrad_z₀ : ∇ vE z₀ ≠ 0 := by
    have hcov := chartCovecCoord_mgradient_eq_gradient hdim x hxs
      ((hvE_cd.differentiableOn one_ne_zero z₀ (mem_ball_self (by positivity))).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))) hw₀_eq_vE
    change _ = ∇ vE z₀ at hcov
    intro h0
    rw [h0] at hcov
    have h2 := inner_eq_chartMetricOpCoord hdim x hxs (mgradient I w₀ x) (mgradient I w₀ x)
    rw [hcov, map_zero, inner_zero_left, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
      at h2
    exact hgx h2
  have hgvE_cont : ContinuousOn (∇ vE) (ball z₀ (R / 4)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.continuous.comp_continuousOn
      (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let c₀ := ‖∇ vE z₀‖ / 2
  have hc₀ : 0 < c₀ := half_pos (norm_pos_iff.mpr hgrad_z₀)
  have hnhds_g : ball z₀ (R / 4) ∩ (fun z ↦ ‖∇ vE z‖) ⁻¹' Ioi c₀ ∈ 𝓝 z₀ :=
    Filter.inter_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
      ((hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl |>
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn).continuousAt
          (isOpen_ball.mem_nhds (mem_ball_self (by positivity))) |>.norm.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr hgrad_z₀))))
  obtain ⟨r₀', hr₀'_pos, hr₀'_sub⟩ := Metric.mem_nhds_iff.mp hnhds_g
  let r₀ := min r₀' (R / 8)
  have hr₀_pos : 0 < r₀ := lt_min hr₀'_pos (by positivity)
  have hr₀_sub : ball z₀ r₀ ⊆ ball z₀ (R / 4) ∩ (fun z ↦ ‖∇ vE z‖) ⁻¹' Ioi c₀ :=
    (ball_subset_ball (min_le_left _ _)).trans hr₀'_sub
  have hr₀_R4 : ball z₀ r₀ ⊆ ball z₀ (R / 4) := hr₀_sub.trans inter_subset_left
  have hr₀_R : ball z₀ r₀ ⊆ ball z₀ R := hr₀_R4.trans (ball_subset_ball (by linarith))
  have hr₀_lt_R4 : r₀ < R / 4 := (min_le_right _ _).trans_lt (by linarith)
  have hr₀_R₀ : r₀ < R₀ := lt_of_lt_of_le hr₀_lt_R4 (by linarith [hR, hR_lt])
  let r₂ := r₀ / 2
  have hr₂ : 0 < r₂ := half_pos hr₀_pos
  have hr₂₀ : r₂ < r₀ := half_lt_self hr₀_pos
  have hr₂_R : ball z₀ r₂ ⊆ ball z₀ R := (ball_subset_ball hr₂₀.le).trans hr₀_R
  have hr₀_sub_R : ball z₀ r₀ ⊆ ball z₀ R := hr₀_R4.trans (ball_subset_ball (by linarith))
  have hr₀_sub_R₀ : ball z₀ r₀ ⊆ ball z₀ R₀ := hr₀_sub_R.trans (ball_subset_ball hR_lt.le)
  obtain ⟨K_dρ, hK_dρ⟩ :=
    holderOnWith_fderiv_of_contDiffOn hr₀_pos hr₀_R₀ hα1.le (hρh_cd3.of_le (by norm_num))
  obtain ⟨K_dG, hK_dG⟩ :=
    holderOnWith_fderiv_of_contDiffOn hr₀_pos hr₀_R₀ hα1.le (hG_cd3.of_le (by norm_num))
  obtain ⟨L_ρ₀, hLρ₀, hρ₀_db, -⟩ :=
    exists_lip_of_contDiffOn_one_closedBall hr₀_pos hr₀_R₀ (hρh_cd3.of_le (by norm_num))
  obtain ⟨L_G₀, hLG₀, hG₀_db, -⟩ :=
    exists_lip_of_contDiffOn_one_closedBall hr₀_pos hr₀_R₀ (hG_cd3.of_le (by norm_num))
  obtain ⟨M_v₀, hMv₀⟩ := (isCompact_closedBall z₀ r₀).exists_bound_of_continuousOn
    (hgvE_cont.mono (closedBall_subset_ball hr₀_lt_R4))
  let M_v := max c₀ M_v₀
  have hgv_b₀ : ∀ z ∈ ball z₀ r₀, c₀ ≤ ‖∇ vE z‖ ∧ ‖∇ vE z‖ ≤ M_v := fun z hz ↦
    ⟨le_of_lt (hr₀_sub hz).2, (hMv₀ z (ball_subset_closedBall hz)).trans (le_max_right c₀ M_v₀)⟩
  have hr₀_le_R : r₀ ≤ R := le_trans hr₀_lt_R4.le (by linarith)
  have hr₂_le_R : r₂ ≤ R := le_trans hr₂₀.le hr₀_le_R
  have hv_sol_r₀ : ∀ φ : 𝓓(⟨ball z₀ r₀, isOpen_ball⟩, ℝ),
      ∫ z in ball z₀ r₀, ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (G z) (∇ vE z),
        ∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ = ∫ z in ball z₀ r₀, (0 : ℝ) * φ z := by
    intro φ
    simpa only [zero_mul] using weakMetricPLaplace_of_W1p_ae_eq (lam := 0) hr₀_le_R huW_sol'
      (ae_restrict_of_ae_restrict_of_subset hr₀_R4 hvE_ae)
      (ae_restrict_of_ae_restrict_of_subset hr₀_R4 hgvE_ae) φ
  have hα_nn0 : (0 : ℝ≥0) < Real.toNNReal α := Real.toNNReal_pos.mpr hα0
  have hα_nn1 : Real.toNNReal α < 1 := Real.toNNReal_lt_one.mpr hα1
  obtain ⟨hvE_c2, ⟨K_H, hK_H⟩, hdiv_eq⟩ :=
    TauCeti.PDE.contDiffOn_two_and_div_eq_of_weakMetricPLaplace hp hr₂ hr₂₀ hα_nn0 hα_nn1
      hmρh hMρh hLρ₀ hmG hMG hLG₀ hc₀ (le_max_left c₀ M_v₀) le_rfl
      ((hρh_cd3.of_le (by norm_num)).mono hr₀_sub_R₀)
      ((hG_cd3.of_le (by norm_num)).mono hr₀_sub_R₀)
      (fun z hz ↦ hρb_R z (hr₀_sub_R hz))
      (fun z hz ↦ chartMetricOpCoord_isSymmetric (I := I) hdim x
        (hcb_R (ball_subset_closedBall (hr₀_sub_R hz))))
      (fun z hz ↦ hG_e z (hr₀_sub_R hz))
      hρ₀_db hG₀_db hK_dρ hK_dG
      (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp : HolderOnWith 0 α.toNNReal (fun _ ↦ (0 : ℝ)) _)
      (hvE_cd.mono hr₀_R4) hgv_b₀ (hgvE_h.mono hr₀_R4) hv_sol_r₀
  have hv_sol_r₂ : ∀ φ : 𝓓(⟨ball z₀ r₂, isOpen_ball⟩, ℝ),
      ∫ z in ball z₀ r₂, ⟪ρh z • TauCeti.PDE.metricPLaplaceVec p (G z) (∇ vE z),
        ∇ (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) z⟫_ℝ = ∫ z in ball z₀ r₂, (0 : ℝ) * φ z := by
    intro φ
    simpa only [zero_mul] using weakMetricPLaplace_of_W1p_ae_eq (lam := 0) hr₂_le_R huW_sol'
      (ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball hr₂₀.le).trans hr₀_R4) hvE_ae)
      (ae_restrict_of_ae_restrict_of_subset ((ball_subset_ball hr₂₀.le).trans hr₀_R4) hgvE_ae) φ
  have hvE_c3 : ContDiffAt ℝ 3 vE z₀ :=
    TauCeti.PDE.contDiffAt_three_of_weakMetricPLaplace hp hr₂ hα_nn0 hα_nn1 hmρh hMρh
      hmG hMG hc₀ (le_max_left c₀ M_v₀)
      (hρh_cd3.mono (hr₂_R.trans (ball_subset_ball hR_lt.le)))
      (hG_cd3.mono (hr₂_R.trans (ball_subset_ball hR_lt.le)))
      (fun z hz ↦ hρb_R z (hr₂_R hz))
      (fun z hz ↦ chartMetricOpCoord_isSymmetric (I := I) hdim x
        (hcb_R (ball_subset_closedBall (hr₂_R hz))))
      (fun z hz ↦ hG_e z (hr₂_R hz))
      (contDiffOn_const : ContDiffOn ℝ 1 (fun _ ↦ (0 : ℝ)) _)
      (fun _ _ _ _ ↦ by simp : HolderOnWith 0 α.toNNReal
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) ↦ (0 : ℝ))) (ball z₀ r₂))
      hvE_c2 (fun z hz ↦ hgv_b₀ z (ball_subset_ball hr₂₀.le hz)) hK_H hv_sol_r₂
  have hw₀_c3 : ContMDiffAt I 𝓘(ℝ) 3 w₀ x := by
    have hto : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 3 (chartToEuc I hdim x) x :=
      ((contMDiffOn_chartToEuc hdim x).of_le (by simp)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds hxx)
    exact (hvE_c3.contMDiffAt.comp x hto).congr_of_eventuallyEq hw₀_eq_vE
  have hw₀_c2 : ContMDiffAt I 𝓘(ℝ) 2 w₀ x := hw₀_c3.of_le (by norm_num)
  have hdiv_z₀ : ∑ i : Fin (d + 1),
      fderiv ℝ (fun y ↦ ⟪ρh y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
        EuclideanSpace.single i (1 : ℝ)⟫_ℝ) z₀ (EuclideanSpace.single i (1 : ℝ)) = 0 := by
    simpa using hdiv_eq z₀ (mem_ball_self hr₂)
  let X : (y : M) → TangentSpace I y := fun y ↦ TauCeti.PDE.pLaplaceVec p (mgradient I w₀ y)
  let Y : (y : M) → TangentSpace I y := fun y ↦ Real.exp (-h y) • X y
  have hmg_cd : ContMDiffAt I I.tangent 1 (T% (mgradient I w₀)) x :=
    contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hw₀_c2)
  have hmg_md : MDifferentiableAt I I.tangent (T% (mgradient I w₀)) x :=
    hmg_cd.mdifferentiableAt one_ne_zero
  have hs_pos : 0 < inner ℝ (mgradient I w₀ x) (mgradient I w₀ x) := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hgx)
  have hpow_cd : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦
      (inner ℝ (mgradient I w₀ y) (mgradient I w₀ y)) ^ ((p - 2) / 2)) x :=
    (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2)
      (Or.inl hs_pos.ne')).contMDiffAt.comp x
      (ContMDiffAt.inner_bundle (IB := I) (n := 1) (F := E)
        (E := fun y : M ↦ TangentSpace I y) hmg_cd hmg_cd)
  have hX_md : MDifferentiableAt I I.tangent (T% X) x := by
    have hX_eq : (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) =
        fun y ↦ TotalSpace.mk' E y
          ((inner ℝ (mgradient I w₀ y) (mgradient I w₀ y)) ^ ((p - 2) / 2) • mgradient I w₀ y) := by
      funext y; refine congrArg (TotalSpace.mk' E y) ?_
      have hsq : inner ℝ (mgradient I w₀ y) (mgradient I w₀ y) = ‖mgradient I w₀ y‖ ^ (2 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, Real.rpow_two]
      simp only [X, TauCeti.PDE.pLaplaceVec_def, hsq, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; congr 1; ring
    rw [hX_eq]; exact (hpow_cd.smul_section hmg_cd).mdifferentiableAt one_ne_zero
  have hh_md : MDifferentiableAt I 𝓘(ℝ) h x :=
    (hh.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hexp_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.exp (-h y)) x :=
    ((Real.contDiff_exp.contDiffAt (x := -h x)).contMDiffAt.comp x
      (hh.contMDiffAt (hΩ.mem_nhds hx)).neg).mdifferentiableAt (by norm_num)
  have hY_md : MDifferentiableAt I I.tangent (T% Y) x := hexp_md.smul_section hX_md
  let T_triv := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  have hxb : x ∈ T_triv.baseSet := by
    simpa only [T_triv, TangentBundle.trivializationAt_baseSet] using hxx
  have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := I) x x :=
    TauCeti.chartVolumeDensity_pos (I := I) x hxb
  let F : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun z ↦ ρh z • TauCeti.PDE.metricPLaplaceVec p (G z) (∇ vE z)
  have hF_diff : DifferentiableAt ℝ F z₀ := by
    have hρcd1 : ContDiffAt ℝ 1 ρh z₀ :=
      (hρh_cd3.of_le (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self (hr₀_pos.trans hr₀_R₀)))
    have hGcd1 : ContDiffAt ℝ 1 G z₀ :=
      (hG_cd3.of_le (by norm_num)).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self (hr₀_pos.trans hr₀_R₀)))
    have hgv_cd1 : ContDiffAt ℝ 1 (∇ vE) z₀ :=
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp
        z₀ (hvE_c2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr₂)) |>.fderiv_right
          (m := 1) (by norm_num))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hq_pos : 0 < ⟪G z₀ (∇ vE z₀), ∇ vE z₀⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hmG (sq_pos_of_pos (norm_pos_iff.mpr hgrad_z₀)))
        (hG_e z₀ (mem_ball_self hR) _).1
    have hpowd : ContDiffAt ℝ 1
        (fun z ↦ ⟪G z (∇ vE z), ∇ vE z⟫_ℝ ^ ((p - 2) / 2)) z₀ :=
      ContDiffAt.comp z₀
        (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2) (Or.inl hq_pos.ne'))
        ((hGcd1.clm_apply hgv_cd1).inner ℝ hgv_cd1)
    have hvec : ContDiffAt ℝ 1 (fun z ↦ TauCeti.PDE.metricPLaplaceVec p (G z) (∇ vE z)) z₀ :=
      (hpowd.smul (hGcd1.clm_apply hgv_cd1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ TauCeti.PDE.metricPLaplaceVec_def p _ _)
    exact (hρcd1.smul hvec).differentiableAt one_ne_zero
  have hev_F : ∀ᶠ y in 𝓝 x, ∀ k : Fin (d + 1),
      TauCeti.chartVolumeDensity (I := I) x y *
        T_triv.localFrameCoeff I b ((finCongr hdim).symm k) y (Y y) =
      (F (chartToEuc I hdim x y)) k := by
    have hvE_diff_ev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ vE z :=
      (hvE_cd.differentiableOn one_ne_zero).eventually_differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hto_cont : ContinuousAt (chartToEuc I hdim x) x :=
      (contMDiffOn_chartToEuc hdim x).continuousOn.continuousAt
        ((chartAt H x).open_source.mem_nhds hxx)
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hxs,
      hto_cont.eventually hvE_diff_ev, hw₀_eq_vE.eventually_nhds] with y hys hyd hyeq k
    have hy_ch : y ∈ (chartAt H x).source := by rwa [extChartAt_source (I := I)] at hys
    have hyb : y ∈ T_triv.baseSet := by
      simpa only [T_triv, TangentBundle.trivializationAt_baseSet] using hy_ch
    have hcov := chartCovecCoord_mgradient_eq_gradient hdim x hys hyd hyeq
    have hfrom_to : chartFromEuc I hdim x (chartToEuc I hdim x y) = y :=
      chartFromEuc_chartToEuc hdim hy_ch
    have hY_coeff : T_triv.localFrameCoeff I b ((finCongr hdim).symm k) y (Y y) =
        Real.exp (-h y) * TauCeti.PDE.metricPLaplaceVec p (G (chartToEuc I hdim x y))
          (∇ vE (chartToEuc I hdim x y)) k := by
      let σ : Fin (d + 1) ≃ Fin (Module.finrank ℝ E) := (finCongr hdim).symm
      have hcov_Y : ∀ j : Fin (d + 1),
          inner ℝ (Y y) (chartLocalFrame (I := I) x (σ j) y) =
            ∑ l : Fin (d + 1), T_triv.localFrameCoeff I b (σ l) y (Y y) *
              chartGramMatrix (I := I) x y (σ l) (σ j) := fun j ↦ by
        have hYexp := T_triv.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := Y) hyb
        conv_lhs => rw [hYexp, sum_inner]
        rw [← Equiv.sum_comp σ fun l ↦
          inner ℝ (T_triv.localFrameCoeff I b l y (Y y) •
            T_triv.localFrame b l y) (chartLocalFrame (I := I) x (σ j) y)]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [real_inner_smul_left, chartGramMatrix_apply, chartLocalFrame_def]
      have hY_inner : ∀ j : Fin (d + 1),
          inner ℝ (Y y) (chartLocalFrame (I := I) x (σ j) y) =
            Real.exp (-h y) * (‖mgradient I w₀ y‖ ^ (p - 2) *
              (chartCovecCoord I hdim x y (mgradient I w₀ y) j)) := fun j ↦ by
        dsimp only [Y, X]
        rw [real_inner_smul_left, TauCeti.PDE.pLaplaceVec_def, real_inner_smul_left,
          ← chartCovecCoord_apply hdim x y (mgradient I w₀ y) j]
      have hnorm_m : ‖mgradient I w₀ y‖ ^ (p - 2) =
          ⟪G (chartToEuc I hdim x y) (∇ vE (chartToEuc I hdim x y)),
            ∇ vE (chartToEuc I hdim x y)⟫_ℝ ^ ((p - 2) / 2) := by
        rw [← hcov, ← inner_eq_chartMetricOpCoord hdim x hys, real_inner_self_eq_norm_sq,
          ← Real.rpow_natCast ‖mgradient I w₀ y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      have hG_inv_cov : ∀ l : Fin (d + 1),
          TauCeti.PDE.metricPLaplaceVec p (G (chartToEuc I hdim x y))
            (∇ vE (chartToEuc I hdim x y)) l =
            ‖mgradient I w₀ y‖ ^ (p - 2) *
              ∑ j : Fin (d + 1), chartInvGramMatrix (I := I) x y (σ l) (σ j) *
                chartCovecCoord I hdim x y (mgradient I w₀ y) j := fun l ↦ by
        rw [TauCeti.PDE.metricPLaplaceVec_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          hnorm_m, ← hcov, chartMetricOpCoord_apply]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chartMetricInv_apply, hfrom_to]
      rw [hG_inv_cov]
      have hsum_inv : ∑ j : Fin (d + 1), chartInvGramMatrix (I := I) x y (σ k) (σ j) *
          inner ℝ (Y y) (chartLocalFrame (I := I) x (σ j) y) =
          T_triv.localFrameCoeff I b (σ k) y (Y y) := by
        simp_rw [hcov_Y, Finset.mul_sum]; rw [Finset.sum_comm]
        have hmul : ∀ l : Fin (d + 1), ∑ j : Fin (d + 1),
            chartInvGramMatrix (I := I) x y (σ k) (σ j) *
              (T_triv.localFrameCoeff I b (σ l) y (Y y) *
                chartGramMatrix (I := I) x y (σ l) (σ j)) =
            T_triv.localFrameCoeff I b (σ l) y (Y y) * (if σ k = σ l then 1 else 0) := fun l ↦ by
          have hGr := congrFun (congrFun
            (chartInvGramMatrix_mul_chartGramMatrix (I := I) x hyb) (σ k)) (σ l)
          simp only [Matrix.mul_apply, Matrix.one_apply] at hGr
          calc ∑ j : Fin (d + 1), chartInvGramMatrix (I := I) x y (σ k) (σ j) *
                (T_triv.localFrameCoeff I b (σ l) y (Y y) *
                  chartGramMatrix (I := I) x y (σ l) (σ j))
              = T_triv.localFrameCoeff I b (σ l) y (Y y) *
                  ∑ j : Fin (d + 1), chartInvGramMatrix (I := I) x y (σ k) (σ j) *
                    chartGramMatrix (I := I) x y (σ j) (σ l) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by
                    rw [chartGramMatrix_apply, chartGramMatrix_apply, real_inner_comm]; ring
            _ = T_triv.localFrameCoeff I b (σ l) y (Y y) *
                  ∑ m : Fin (Module.finrank ℝ E),
                    chartInvGramMatrix (I := I) x y (σ k) m *
                      chartGramMatrix (I := I) x y m (σ l) := by
                  congr 1; exact Equiv.sum_comp σ fun m ↦
                    chartInvGramMatrix (I := I) x y (σ k) m * chartGramMatrix (I := I) x y m (σ l)
            _ = T_triv.localFrameCoeff I b (σ l) y (Y y) * (if σ k = σ l then 1 else 0) := by
                  rw [hGr]
        simp_rw [hmul, σ.injective.eq_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      rw [← hsum_inv]; simp_rw [hY_inner]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hY_coeff]; dsimp only [F, ρh]
    rw [chartDensityCoord_def, hfrom_to, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hsum_b : ∑ k : Fin (Module.finrank ℝ E),
      mvfderiv I (fun y ↦ TauCeti.chartVolumeDensity (I := I) x y *
        T_triv.localFrameCoeff I b k y (Y y)) x (chartLocalFrame (I := I) x k x) =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (d + 1))) (fderiv ℝ F z₀).toLinearMap := by
    let σ : Fin (d + 1) ≃ Fin (Module.finrank ℝ E) := (finCongr hdim).symm
    let ob := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
    rw [← Equiv.sum_comp σ, LinearMap.trace_eq_matrix_trace ℝ ob.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let projk : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ :=
      (ob.toBasis.coord k).toContinuousLinearMap
    have hk_ev : (fun y ↦ TauCeti.chartVolumeDensity (I := I) x y *
        T_triv.localFrameCoeff I b (σ k) y (Y y)) =ᶠ[𝓝 x] (projk ∘ F) ∘ chartToEuc I hdim x :=
      hev_F.mono fun y hy ↦ by
        change _ = (ob.toBasis.coord k) (F (chartToEuc I hdim x y))
        rw [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr]
        exact hy k
    have hcomp_eq : (projk ∘ F) ∘ chartToEuc I hdim x ∘ chartFromEuc I hdim x =ᶠ[𝓝 z₀]
        projk ∘ F := by
      filter_upwards [(isOpen_chartTarget hdim x).mem_nhds hz₀_t] with z hz
      simp only [Function.comp_apply, chartToEuc_chartFromEuc hdim hz]
    have hmd_f : MDifferentiableAt I 𝓘(ℝ) ((projk ∘ F) ∘ chartToEuc I hdim x) x := by
      have hto_d : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
          (chartToEuc I hdim x) x :=
        ((contMDiffOn_chartToEuc hdim x).contMDiffAt
          ((chartAt H x).open_source.mem_nhds hxx)).mdifferentiableAt (by simp)
      exact (projk.differentiableAt.comp z₀ hF_diff).mdifferentiableAt.comp x hto_d
    rw [hk_ev.mvfderiv_eq, mvfderiv_chartLocalFrame_chartFromEuc hdim x hxx hmd_f k]
    change fderiv ℝ ((projk ∘ F) ∘ chartToEuc I hdim x ∘ chartFromEuc I hdim x)
        (chartToEuc I hdim x x) (EuclideanSpace.single k 1) = _
    rw [hcomp_eq.fderiv_eq, (projk.hasFDerivAt.comp z₀ hF_diff.hasFDerivAt).fderiv]
    simp [projk, ob, LinearMap.toMatrix_apply]
  have htrace_std : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin (d + 1)))
      (fderiv ℝ F z₀).toLinearMap =
      ∑ i : Fin (d + 1), fderiv ℝ (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) z₀
        (EuclideanSpace.single i 1) := by
    let ob := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ ob.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd_i : fderiv ℝ (fun y ↦ ⟪F y, EuclideanSpace.single i 1⟫_ℝ) z₀ =
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (fderiv ℝ F z₀) := by
      rw [show (fun y ↦ ⟪F y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ F from
        funext fun y ↦ (real_inner_comm (F y) _).symm]
      exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp z₀
        hF_diff.hasFDerivAt).fderiv
    rw [hfd_i, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
    simp [ob, LinearMap.toMatrix_apply, EuclideanSpace.inner_single_right]
  have hdivY0 : divergence I Y x = 0 := by
    refine mul_left_cancel₀ hρ_pos.ne' ?_
    rw [TauCeti.chartVolumeDensity_mul_divergence (I := I) x hxb hY_md,
      hsum_b, htrace_std, mul_zero]
    exact hdiv_z₀
  have hwdivX0 : weightedDivergence I h X x = 0 := by
    have h_exp : divergence I Y x = Real.exp (-h x) * weightedDivergence I h X x :=
      divergence_exp_neg_smul hh_md hX_md
    rw [hdivY0] at h_exp
    exact mul_left_cancel₀ (Real.exp_pos (-h x)).ne' (by simpa using h_exp.symm)
  have hX_expand : weightedDivergence I h X x =
      ‖mgradient I w₀ x‖ ^ (p - 2) * (weightedLaplacian I h w₀ x +
        (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2) := by
    let g₀ := mgradient I w₀
    let s₀ : M → ℝ := fun y ↦ inner ℝ (g₀ y) (g₀ y)
    let f₀ : M → ℝ := fun y ↦ s₀ y ^ ((p - 2) / 2)
    have hs₀_cd : ContMDiffAt I 𝓘(ℝ) 1 s₀ x :=
      ContMDiffAt.inner_bundle (IB := I) (n := 1) (F := E)
        (E := fun y : M ↦ TangentSpace I y) hmg_cd hmg_cd
    have hs₀_md : MDifferentiableAt I 𝓘(ℝ) s₀ x := hs₀_cd.mdifferentiableAt one_ne_zero
    have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
        (((p - 2) / 2) * s₀ x ^ ((p - 2) / 2 - 1)) (s₀ x) := by
      simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := s₀ x) (p := (p - 2) / 2)
        (Or.inl hs_pos.ne')
    have hf₀_md : MDifferentiableAt I 𝓘(ℝ) f₀ x :=
      hpow_d.differentiableAt.mdifferentiableAt.comp x hs₀_md
    have h_eq : X = f₀ • g₀ := by
      funext y
      have hsq : s₀ y = ‖g₀ y‖ ^ (2 : ℝ) := by
        dsimp only [s₀]; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
      change TauCeti.PDE.pLaplaceVec p (g₀ y) = f₀ y • g₀ y; dsimp only [f₀]
      rw [TauCeti.PDE.pLaplaceVec_def, hsq, ← Real.rpow_mul (norm_nonneg (g₀ y))]
      congr 1; congr 1; ring
    rw [h_eq, weightedDivergence_smul_function h f₀ g₀ x hf₀_md hmg_md,
      ← weightedLaplacian_eq_weightedDivergence_mgradient]
    have hds : mvfderiv I s₀ x (g₀ x) = 2 * infinityLaplacian I w₀ x := by
      have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
        (M := M)).isMetricCompatible.mvfderiv_inner_eq (extend E (g₀ x)) hmg_md hmg_md
      simp only [extend_apply_self] at hmc
      change mvfderiv I (fun y ↦ inner ℝ (g₀ y) (g₀ y)) x (g₀ x) = _
      rw [hmc, real_inner_comm (g₀ x), ← two_mul, infinityLaplacian_def, hessian_def,
        real_inner_comm]
    have hdf : mvfderiv I f₀ x (g₀ x) =
        ((p - 2) / 2) * s₀ x ^ ((p - 2) / 2 - 1) * mvfderiv I s₀ x (g₀ x) := by
      have hcomp := mvfderiv_comp_apply_of_differentiableAt hpow_d.differentiableAt hs₀_md (g₀ x)
      rw [hpow_d.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_comm] at hcomp
      exact hcomp
    have hnorm_pos : 0 < ‖g₀ x‖ := norm_pos_iff.mpr hgx
    have hsx : s₀ x = ‖g₀ x‖ ^ (2 : ℝ) := by
      dsimp only [s₀]; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
    have hpow1 : f₀ x = ‖g₀ x‖ ^ (p - 2) := by
      dsimp only [f₀]; rw [hsx, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    have hpow2 : s₀ x ^ ((p - 2) / 2 - 1) = ‖g₀ x‖ ^ (p - 2) / ‖g₀ x‖ ^ 2 := by
      rw [hsx, ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_natCast ‖g₀ x‖ 2,
        ← Real.rpow_sub hnorm_pos]
      congr 1; ring
    rw [hdf, hds, hpow1, hpow2]
    have hne2 : ‖g₀ x‖ ^ 2 ≠ 0 := (sq_pos_of_pos hnorm_pos).ne'
    field_simp [hne2]; ring
  rw [hwdivX0] at hX_expand
  have hrpow_pos : 0 < ‖mgradient I w₀ x‖ ^ (p - 2) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hgx) _
  exact ⟨hw₀_c3, mul_left_cancel₀ hrpow_pos.ne' (by simpa using hX_expand.symm)⟩

/-- **Interior $C^{1,\alpha}$ and off-critical $C^3$ regularity for weak weighted $p$-harmonic
functions**: every weak weighted $p$-harmonic function $w$ (`1 < p`) on an open set
$\Omega \subseteq M$ with smooth potential $h \in C^3(\Omega)$ admits a $C^1(\Omega)$
representative $w_0$ equal to $w$ a.e. on $\Omega$, which is $C^3$ on the noncritical set
$\{x \in \Omega \mid \nabla w_0(x) \ne 0\}$ and satisfies
$\Delta_h w_0 + (p - 2)\,\Delta_\infty w_0 / \lVert\nabla w_0\rVert^2 = 0$ pointwise there. -/
theorem exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ} (hw : IsWeakWeightedPHarmonic I h p Ω w) :
    ∃ w₀ : M → ℝ,
      w =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] w₀ ∧
      ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 w₀ {x ∈ Ω | mgradient I w₀ x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I w₀ x ≠ 0},
        weightedLaplacian I h w₀ x +
          (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2 = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hdim_pos
  · have hsubE : Subsingleton E := (Module.finrank_eq_zero_iff_of_free ℝ E).mp hdim0
    have hgrad0 : ∀ (f : M → ℝ) (y : M), mgradient I f y = 0 := fun f y ↦ by
      have e := (trivializationAt E (TangentSpace I) y).linearEquivAt ℝ y
        (by simp [TangentBundle.trivializationAt_baseSet, mem_chart_source])
      exact e.injective (Subsingleton.elim _ _)
    have hw_cd : ContMDiffOn I 𝓘(ℝ) 1 w Ω := fun x _ ↦ by
      have hsrc : (chartAt H x).source = {x} := by
        ext y; constructor
        · intro hy
          exact (chartAt H x).injOn hy (mem_chart_source H x)
            (I.injective (Subsingleton.elim (I (chartAt H x y)) (I (chartAt H x x))))
        · intro hy; rw [mem_singleton_iff.mp hy]; exact mem_chart_source H x
      have hsing : ({x} : Set M) ∈ 𝓝 x := hsrc ▸ (chartAt H x).open_source.mem_nhds
        (mem_chart_source H x)
      have hev : w =ᶠ[𝓝 x] fun _ ↦ w x :=
        Filter.mem_of_superset hsing fun y (hy : y = x) ↦ by subst hy; rfl
      exact ((contMDiffAt_const (c := w x)).congr_of_eventuallyEq hev).contMDiffWithinAt
    refine ⟨w, EventuallyEq.rfl, hw_cd, ?_, ?_⟩ <;>
      exact fun x hx ↦ absurd (hgrad0 w x) hx.2
  obtain ⟨d, hdim⟩ : ∃ d : ℕ, Module.finrank ℝ E = d + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  let μ := TauCeti.riemannianVolume I M
  let _ : LindelofSpace M := inferInstance
  have hpt : ∀ c : M, ∃ (U : Set M) (vLoc : M → ℝ),
      IsOpen U ∧ (c ∈ Ω → c ∈ U ∧ U ⊆ Ω ∧ ContMDiffOn I 𝓘(ℝ) 1 vLoc U ∧
        vLoc =ᵐ[μ.restrict U] w) := fun c ↦ by
    by_cases hc : c ∈ Ω
    · obtain ⟨U, vLoc, hUo, hcU, hUΩ, hvcd, hvae⟩ :=
        local_c1alpha_of_isWeakWeightedPHarmonic hdim hp hΩ hh hw hc
      exact ⟨U, vLoc, hUo, fun _ ↦ ⟨hcU, hUΩ, hvcd, hvae⟩⟩
    · exact ⟨∅, 0, isOpen_empty, fun h ↦ (hc h).elim⟩
  choose U vLoc hU_open hU_spec using hpt
  let w₀ : M → ℝ := fun x ↦ if x ∈ Ω then vLoc x x else 0
  have hglue : ∀ c₁ ∈ Ω, ∀ c₂ ∈ Ω, EqOn (vLoc c₁) (vLoc c₂) (U c₁ ∩ U c₂) := fun c₁ hc₁ c₂ hc₂ ↦ by
    have hae : vLoc c₁ =ᵐ[μ.restrict (U c₁ ∩ U c₂)] vLoc c₂ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hU_spec c₁ hc₁).2.2.2,
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hU_spec c₂ hc₂).2.2.2] with x h1 h2
      exact h1.trans h2.symm
    exact Measure.eqOn_open_of_ae_eq hae ((hU_open c₁).inter (hU_open c₂))
      ((hU_spec c₁ hc₁).2.2.1.continuousOn.mono inter_subset_left)
      ((hU_spec c₂ hc₂).2.2.1.continuousOn.mono inter_subset_right)
  have hw₀_eq_loc : ∀ c ∈ Ω, EqOn w₀ (vLoc c) (U c) := fun c hc x hxU ↦ by
    have hxΩ : x ∈ Ω := (hU_spec c hc).2.1 hxU
    simp only [w₀, hxΩ, ↓reduceIte]
    exact hglue x hxΩ c hc ⟨(hU_spec x hxΩ).1, hxU⟩
  have hw₀_c1 : ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω := fun c hc ↦ by
    have hcU : c ∈ U c := (hU_spec c hc).1
    exact (((hU_spec c hc).2.2.1.contMDiffAt
      ((hU_open c).mem_nhds hcU)).congr_of_eventuallyEq
      (Filter.mem_of_superset ((hU_open c).mem_nhds hcU) (hw₀_eq_loc c hc))).contMDiffWithinAt
  obtain ⟨t, htc, htΩ, hcov⟩ := countable_open_cover_of_sigmaCompact I
    (fun c _ ↦ hU_open c) (fun c hc ↦ (hU_spec c hc).1)
  have hw_ae : w =ᵐ[μ.restrict Ω] w₀ := by
    have hnull : ∀ c ∈ t, μ (U c ∩ {x | w₀ x ≠ w x}) = 0 := fun c hc ↦ by
      have hae : ∀ᵐ x ∂μ.restrict (U c), w₀ x = w x := by
        filter_upwards [ae_restrict_mem (hU_open c).measurableSet,
          (hU_spec c (htΩ hc)).2.2.2] with x hx hvw
        rw [hw₀_eq_loc c (htΩ hc) hx, hvw]
      rw [ae_iff, Measure.restrict_apply' (hU_open c).measurableSet] at hae
      rwa [inter_comm] at hae
    refine EventuallyEq.symm ?_
    change ∀ᵐ x ∂μ.restrict Ω, w₀ x = w x
    rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
    refine measure_mono_null (fun x hx ↦ ?_) ((measure_biUnion_null_iff htc).mpr hnull)
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx.2)
    exact Set.mem_biUnion hct ⟨hxc, hx.1⟩
  have hw₀_weak : IsWeakWeightedPHarmonic I h p Ω w₀ := hw.congr_ae I hw_ae.symm
  have hpt_off : ∀ x ∈ {x ∈ Ω | mgradient I w₀ x ≠ 0},
      ContMDiffAt I 𝓘(ℝ) 3 w₀ x ∧
        weightedLaplacian I h w₀ x +
          (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2 = 0 := fun x hx ↦
    c3_and_pde_off_critical_of_c1 hdim hp hΩ hh hw₀_c1 hw₀_weak hx.1 hx.2
  exact ⟨w₀, hw_ae, hw₀_c1, fun x hx ↦ (hpt_off x hx).1.contMDiffWithinAt,
    fun x hx ↦ (hpt_off x hx).2⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma isOpen_noncritical_of_contMDiffOn_one
    {Ω : Set M} (hΩ : IsOpen Ω) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f Ω) :
    IsOpen {y ∈ Ω | mgradient I f y ≠ 0} := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hg_cont : ContinuousOn (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) Ω :=
    fun y hy ↦ (contMDiffAt_mgradient (I := I) (n := 0)
      (by simpa using hf.contMDiffAt (hΩ.mem_nhds hy))).continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn (fun y ↦ ‖mgradient I f y‖) Ω :=
    (TauCeti.continuous_norm_bundle E (fun y : M ↦ TangentSpace I y)).comp_continuousOn hg_cont
  have heq : {y ∈ Ω | mgradient I f y ≠ 0} = Ω ∩ (fun y ↦ ‖mgradient I f y‖) ⁻¹' {0}ᶜ := by
    ext y; simp
  rw [heq]
  exact hnorm_cont.isOpen_inter_preimage hΩ isOpen_compl_singleton

/-- **Regularity for continuous weak weighted $p$-harmonic functions**: if $w$ is already
continuous on $\Omega$, then $w$ itself is $C^1$ on $\Omega$, $C^3$ on
$\{x \in \Omega \mid \nabla w(x) \ne 0\}$, and solves the classical weighted $p$-harmonic PDE
pointwise there. -/
theorem contMDiffOn_one_and_three_of_continuous_isWeakWeightedPHarmonic
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ} (hwc : ContinuousOn w Ω)
    (hw : IsWeakWeightedPHarmonic I h p Ω w) :
    ContMDiffOn I 𝓘(ℝ) 1 w Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 w {x ∈ Ω | mgradient I w x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I w x ≠ 0},
        weightedLaplacian I h w x +
          (p - 2) * infinityLaplacian I w x / ‖mgradient I w x‖ ^ 2 = 0 := by
  let _ : LindelofSpace M := inferInstance
  obtain ⟨w₀, hw_ae, hw₀_c1, hw₀_c3, hw₀_pde⟩ :=
    exists_c1_and_c3_off_critical_of_isWeakWeightedPHarmonic hp hΩ hh hw
  have heqOn : EqOn w w₀ Ω :=
    Measure.eqOn_open_of_ae_eq hw_ae hΩ hwc hw₀_c1.continuousOn
  have hev : ∀ x ∈ Ω, w =ᶠ[𝓝 x] w₀ := fun x hx ↦ Filter.mem_of_superset (hΩ.mem_nhds hx) heqOn
  have hmg : ∀ x ∈ Ω, mgradient I w x = mgradient I w₀ x := fun x hx ↦
    mgradient_congr_of_eventuallyEq_wph (hev x hx)
  have hopen_crit : IsOpen {y ∈ Ω | mgradient I w₀ y ≠ 0} :=
    isOpen_noncritical_of_contMDiffOn_one hΩ hw₀_c1
  have hw_c1 : ContMDiffOn I 𝓘(ℝ) 1 w Ω := fun x hx ↦
    ((hw₀_c1.contMDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq (hev x hx)).contMDiffWithinAt
  have hw_c3 : ContMDiffOn I 𝓘(ℝ) 3 w {x ∈ Ω | mgradient I w x ≠ 0} := fun x hx ↦ by
    have hx₀ : x ∈ {y ∈ Ω | mgradient I w₀ y ≠ 0} := ⟨hx.1, by simpa [hmg x hx.1] using hx.2⟩
    exact ((hw₀_c3.contMDiffAt (hopen_crit.mem_nhds hx₀)).congr_of_eventuallyEq
      (hev x hx.1)).contMDiffWithinAt
  refine ⟨hw_c1, hw_c3, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ {y ∈ Ω | mgradient I w₀ y ≠ 0} := ⟨hx.1, by simpa [hmg x hx.1] using hx.2⟩
  have hopen_crit_w : IsOpen {y ∈ Ω | mgradient I w y ≠ 0} :=
    isOpen_noncritical_of_contMDiffOn_one hΩ hw_c1
  have hw_at2 : ContMDiffAt I 𝓘(ℝ) 2 w x :=
    (hw_c3.contMDiffAt (hopen_crit_w.mem_nhds hx)).of_le (by norm_num)
  have hw₀_at2 : ContMDiffAt I 𝓘(ℝ) 2 w₀ x :=
    (hw₀_c3.contMDiffAt (hopen_crit.mem_nhds hx₀)).of_le (by norm_num)
  have hgrad_w : ContMDiffAt I I.tangent 1 (T% (mgradient I w)) x :=
    contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hw_at2)
  have hgrad_w₀ : ContMDiffAt I I.tangent 1 (T% (mgradient I w₀)) x :=
    contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hw₀_at2)
  have hcov : CovariantDerivative.leviCivitaConnection I M (mgradient I w) x =
      CovariantDerivative.leviCivitaConnection I M (mgradient I w₀) x :=
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
      |>.congr_of_eventuallyEq (hgrad_w.mdifferentiableAt one_ne_zero)
      (hgrad_w₀.mdifferentiableAt one_ne_zero) Filter.univ_mem
      (Filter.mem_of_superset (hΩ.mem_nhds hx.1) fun y hy ↦ hmg y hy)
  have hdiv_eq : divergence I (mgradient I w) x = divergence I (mgradient I w₀) x := by
    rw [divergence_def, divergence_def, hcov]
  have hΔ_eq : weightedLaplacian I h w x = weightedLaplacian I h w₀ x := by
    rw [weightedLaplacian_def, weightedLaplacian_def, laplaceBeltrami_def, laplaceBeltrami_def,
      hdiv_eq, hmg x hx.1]
  have hinf_eq : infinityLaplacian I w x = infinityLaplacian I w₀ x := by
    rw [infinityLaplacian_def, infinityLaplacian_def, hessian_def, hessian_def, hcov, hmg x hx.1]
  rw [hΔ_eq, hinf_eq, hmg x hx.1]
  exact hw₀_pde x hx₀

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Logarithmic transform regularity and PDE from a weak weighted $p$-harmonic function**:
if $w_0 > 0$ on $\Omega$ satisfies $w_0 \in C^1(\Omega)$, $w_0 \in C^3(\{\nabla w_0 \ne 0\})$, and
$\Delta_h w_0 + (p - 2)\,\Delta_\infty w_0 / \lVert\nabla w_0\rVert^2 = 0$, then
$u := -(p - 1)\log w_0$ satisfies $u \in C^1(\Omega)$,
$u \in C^3(\{x \in \Omega \mid \nabla u(x) \ne 0\})$, and
$\Delta_h u + (p - 2)\,\Delta_\infty u / \lVert\nabla u\rVert^2 = \lVert\nabla u\rVert^2$
pointwise off $\{\nabla u = 0\}$. -/
theorem contMDiffOn_one_and_three_log_transform_of_classic
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    {w₀ : M → ℝ} (hw₀_pos : ∀ x ∈ Ω, 0 < w₀ x)
    (hw₀_c1 : ContMDiffOn I 𝓘(ℝ) 1 w₀ Ω)
    (hw₀_c3 : ContMDiffOn I 𝓘(ℝ) 3 w₀ {x ∈ Ω | mgradient I w₀ x ≠ 0})
    (hw₀_pde : ∀ x ∈ {x ∈ Ω | mgradient I w₀ x ≠ 0},
      weightedLaplacian I h w₀ x +
        (p - 2) * infinityLaplacian I w₀ x / ‖mgradient I w₀ x‖ ^ 2 = 0) :
    let u : M → ℝ := fun x ↦ -(p - 1) * Real.log (w₀ x)
    ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 u {x ∈ Ω | mgradient I u x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I u x ≠ 0},
        weightedLaplacian I h u x +
          (p - 2) * infinityLaplacian I u x / ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 := by
  intro u
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  let φ : ℝ → ℝ := fun t ↦ -(p - 1) * Real.log t
  have hu_eq : u = φ ∘ w₀ := rfl
  have hφ_cd3 : ∀ {t : ℝ}, 0 < t → ContDiffAt ℝ 3 φ t := fun ht ↦
    contDiffAt_const.mul (Real.contDiffAt_log.2 ht.ne')
  have hφ_cd2 : ∀ {t : ℝ}, 0 < t → ContDiffAt ℝ 2 φ t := fun ht ↦
    (hφ_cd3 ht).of_le (by norm_num)
  have hφ_d1 : ∀ {t : ℝ}, 0 < t → deriv φ t = -(p - 1) / t := fun {t} ht ↦ by
    have hd : HasDerivAt φ (-(p - 1) * t⁻¹) t :=
      (Real.hasDerivAt_log ht.ne').const_mul (-(p - 1))
    rw [hd.deriv, div_eq_mul_inv]
  have hφ_d2 : ∀ {t : ℝ}, 0 < t → deriv (deriv φ) t = (p - 1) / t ^ 2 := fun {t} ht ↦ by
    have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ -(p - 1) / s :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hφ_d1 hs
    have hd2 : HasDerivAt (fun s : ℝ ↦ -(p - 1) / s) (-(p - 1) * -(t ^ 2)⁻¹) t := by
      simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul (-(p - 1))
    rw [hev.deriv_eq, hd2.deriv]; ring
  have hu_c1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω := fun x hx ↦
    (((hφ_cd3 (hw₀_pos x hx)).of_le (by simp)).contMDiffAt.comp x
      (hw₀_c1.contMDiffAt (hΩ.mem_nhds hx))).contMDiffWithinAt
  have hmg_u : ∀ x ∈ Ω, mgradient I u x = (-(p - 1) / w₀ x) • mgradient I w₀ x := fun x hx ↦ by
    have hmd : MDifferentiableAt I 𝓘(ℝ) w₀ x :=
      (hw₀_c1.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hcd1 : DifferentiableAt ℝ φ (w₀ x) :=
      (hφ_cd2 (hw₀_pos x hx)).differentiableAt (by norm_num)
    rw [hu_eq, mgradient_comp_deriv hcd1 hmd, hφ_d1 (hw₀_pos x hx)]
  have hcrit_eq : ∀ x ∈ Ω, (mgradient I u x ≠ 0 ↔ mgradient I w₀ x ≠ 0) := fun x hx ↦ by
    rw [hmg_u x hx, smul_ne_zero_iff]
    have hne : -(p - 1) / w₀ x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hp1_ne) (hw₀_pos x hx).ne'
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩
  have hopen_crit_w₀ : IsOpen {y ∈ Ω | mgradient I w₀ y ≠ 0} :=
    isOpen_noncritical_of_contMDiffOn_one hΩ hw₀_c1
  have hu_c3 : ContMDiffOn I 𝓘(ℝ) 3 u {x ∈ Ω | mgradient I u x ≠ 0} := fun x hx ↦ by
    have hx₀ : x ∈ {y ∈ Ω | mgradient I w₀ y ≠ 0} := ⟨hx.1, (hcrit_eq x hx.1).mp hx.2⟩
    exact ((hφ_cd3 (hw₀_pos x hx.1)).contMDiffAt.comp x
      (hw₀_c3.contMDiffAt (hopen_crit_w₀.mem_nhds hx₀))).contMDiffWithinAt
  refine ⟨hu_c1, hu_c3, fun x hx ↦ ?_⟩
  have hx₀ : x ∈ {y ∈ Ω | mgradient I w₀ y ≠ 0} := ⟨hx.1, (hcrit_eq x hx.1).mp hx.2⟩
  have hw₀_c2 : ContMDiffAt I 𝓘(ℝ) 2 w₀ x :=
    (hw₀_c3.contMDiffAt (hopen_crit_w₀.mem_nhds hx₀)).of_le (by norm_num)
  have hΔ := weightedLaplacian_comp_of_contDiffAt (h := h) (hφ_cd2 (hw₀_pos x hx.1)) hw₀_c2
  have hinf := infinityLaplacian_comp_of_contDiffAt (hφ_cd2 (hw₀_pos x hx.1)) hw₀_c2
  have hnorm_u : ‖mgradient I u x‖ ^ 2 = (p - 1) ^ 2 / w₀ x ^ 2 * ‖mgradient I w₀ x‖ ^ 2 := by
    rw [hmg_u x hx.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, neg_sq]
  have hw_pos : w₀ x ≠ 0 := (hw₀_pos x hx.1).ne'
  have hnw : ‖mgradient I w₀ x‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀.2
  have hpde := hw₀_pde x hx₀
  change weightedLaplacian I h (φ ∘ w₀) x +
      (p - 2) * infinityLaplacian I (φ ∘ w₀) x / ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 2
  rw [hΔ, hinf, hφ_d1 (hw₀_pos x hx.1), hφ_d2 (hw₀_pos x hx.1), hnorm_u,
    show ‖mgradient I w₀ x‖ ^ 4 = (‖mgradient I w₀ x‖ ^ 2) ^ 2 by ring]
  have hpde_inf : (p - 2) * infinityLaplacian I w₀ x =
      -weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2 := by
    have h2 : ‖mgradient I w₀ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnw
    have heq : weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2 +
        (p - 2) * infinityLaplacian I w₀ x = 0 := by
      rw [show weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2 +
            (p - 2) * infinityLaplacian I w₀ x =
          (weightedLaplacian I h w₀ x + (p - 2) * infinityLaplacian I w₀ x /
            ‖mgradient I w₀ x‖ ^ 2) * ‖mgradient I w₀ x‖ ^ 2 by field_simp [h2], hpde, zero_mul]
    linarith
  field_simp [hw_pos, hnw, hp1_ne]
  have hpde_inf' : (p - 2) * w₀ x * infinityLaplacian I w₀ x =
      -(w₀ x * weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2) := by
    calc (p - 2) * w₀ x * infinityLaplacian I w₀ x
        = w₀ x * ((p - 2) * infinityLaplacian I w₀ x) := by ring
      _ = w₀ x * (-weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2) := by rw [hpde_inf]
      _ = -(w₀ x * weightedLaplacian I h w₀ x * ‖mgradient I w₀ x‖ ^ 2) := by ring
  linarith [hpde_inf']

/-- **Logarithmic transform regularity and PDE for a continuous positive weak weighted
$p$-harmonic function**: if $w > 0$ is continuous and weak weighted $p$-harmonic on $\Omega$, then
$u := -(p - 1)\log w$ is $C^1(\Omega)$, $C^3$ off $\{\nabla u = 0\}$, and satisfies
$\Delta_h u + (p - 2)\,\Delta_\infty u / \lVert\nabla u\rVert^2 = \lVert\nabla u\rVert^2$. -/
theorem contMDiffOn_one_and_three_log_transform_of_continuous
    {h : M → ℝ} {p : ℝ} (hp : 1 < p) {Ω : Set M} (hΩ : IsOpen Ω)
    (hh : ContMDiffOn I 𝓘(ℝ) 3 h Ω) {w : M → ℝ} (hwc : ContinuousOn w Ω)
    (hwpos : ∀ x ∈ Ω, 0 < w x) (hw : IsWeakWeightedPHarmonic I h p Ω w) :
    let u : M → ℝ := fun x ↦ -(p - 1) * Real.log (w x)
    ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧
      ContMDiffOn I 𝓘(ℝ) 3 u {x ∈ Ω | mgradient I u x ≠ 0} ∧
      ∀ x ∈ {x ∈ Ω | mgradient I u x ≠ 0},
        weightedLaplacian I h u x +
          (p - 2) * infinityLaplacian I u x / ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 := by
  obtain ⟨hw_c1, hw_c3, hw_pde⟩ :=
    contMDiffOn_one_and_three_of_continuous_isWeakWeightedPHarmonic hp hΩ hh hwc hw
  exact contMDiffOn_one_and_three_log_transform_of_classic hp hΩ hwpos hw_c1 hw_c3 hw_pde

end ChartRegularity

section NonVacuityWitness

/-- Explicit noncritical weak weighted `p`-harmonic witness on the Euclidean unit ball in
`ℝ²`: `w(z) = z 0 + 2` with `h = 0` satisfies `IsWeakWeightedPHarmonic` on `ball 0 1`,
`0 < w z` on `ball 0 1`, and `mgradient w z ≠ 0`. -/
theorem isWeakWeightedPHarmonic_linear_ball {p : ℝ} (hp : 1 < p) :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let _ : RiemannianBundle (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      ⟨(riemannianMetricVectorSpace E2).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) ∞ E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    let w : E2 → ℝ := fun z ↦ z 0 + 2
    let Ω : Set E2 := ball (0 : E2) 1
    IsWeakWeightedPHarmonic 𝓘(ℝ, E2) 0 p Ω w ∧
      (∀ z ∈ Ω, 0 < w z) ∧
      (∀ z ∈ Ω, mgradient 𝓘(ℝ, E2) w z ≠ 0) := by
  intro E2 _ _ w Ω
  let _ : IsManifold 𝓘(ℝ, E2) 1 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold 𝓘(ℝ, E2) 2 E2 := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E2) 1 E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContinuousRiemannianBundle E2 (fun x : E2 ↦ TangentSpace 𝓘(ℝ, E2) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E2)) (n := (∞ : ℕ∞ω))
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  have hw_lin : w = fun z ↦ ⟪z, e0⟫_ℝ + 2 := funext fun z ↦ by
    dsimp only [w, e0]; rw [EuclideanSpace.inner_single_right]; simp
  have hw_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ w := by
    have h1 : (fun z : E2 ↦ ⟪z, e0⟫_ℝ + 2) =
        fun z ↦ (innerSL ℝ e0).comp (ContinuousLinearMap.id ℝ E2) z + 2 := by
      funext z; simp [real_inner_comm]
    rw [hw_lin, h1]
    exact (((innerSL ℝ e0).comp (ContinuousLinearMap.id ℝ E2)).contDiff.add
      contDiff_const).contMDiff
  have hgrad : ∀ z : E2, mgradient 𝓘(ℝ, E2) w z = e0 := fun z ↦ by
    have h1 : mgradient 𝓘(ℝ, E2) w z = gradient w z := mgradient_eq_gradient_of_eq rfl w z
    have hfd : HasFDerivAt w (innerSL ℝ e0) z := by
      rw [hw_lin]
      have h0 : HasFDerivAt (fun x : E2 ↦ ⟪x, e0⟫_ℝ) (innerSL ℝ e0) z := by
        have hlin := (innerSL ℝ e0).hasFDerivAt (x := z)
        have heq : (innerSL ℝ e0 : E2 → ℝ) = fun x : E2 ↦ ⟪x, e0⟫_ℝ :=
          funext fun x ↦ by simp [real_inner_comm]
        rwa [heq] at hlin
      exact h0.add_const (2 : ℝ)
    have hg : gradient w z = e0 := by
      rw [gradient, hfd.fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e0
    rw [h1, hg]
  have hweak : IsWeakWeightedPHarmonic 𝓘(ℝ, E2) 0 p Ω w := by
    rw [isWeakWeightedPHarmonic_def]
    refine ⟨mgradient 𝓘(ℝ, E2) w,
      HasLocalWeakMGradientLp.of_contMDiffOn_one (I := 𝓘(ℝ, E2)) (zero_lt_one.trans hp).le
        isOpen_ball (hw_cd.of_le (by simp)).contMDiffOn,
      fun φ hφ hφc hφsub ↦ ?_⟩
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, one_pow]
        dsimp only [e0]; rw [EuclideanSpace.inner_single_right]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    let X : (z : E2) → TangentSpace 𝓘(ℝ, E2) z := fun _ ↦ (e0 : E2)
    have hX_cd : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).tangent) 1 (T% X) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have hint_ibp := TauCeti.Manifold.integral_mul_divergence
      (I := 𝓘(ℝ, E2)) (f := φ) (X := X) (hφ.of_le (by simp)) hφc hX_cd
    have hdivX : ∀ z : E2, divergence 𝓘(ℝ, E2) X z = 0 := fun z ↦ by
      have htr := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
        (F := E2) (V := X) (x := z) (differentiableAt_const e0)
      have hfd : fderiv ℝ (fun _ : E2 ↦ (e0 : E2)) z = 0 := fderiv_const_apply e0
      change divergence 𝓘(ℝ, E2) X z = 0
      rw [htr, hfd, ContinuousLinearMap.toLinearMap_zero, map_zero]
    have hcut : ∫ z in Ω, ‖mgradient 𝓘(ℝ, E2) w z‖ ^ (p - 2) *
          inner ℝ (mgradient 𝓘(ℝ, E2) w z) (mgradient 𝓘(ℝ, E2) φ z) * Real.exp (-(0 : E2 → ℝ) z)
          ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 =
        ∫ z, mvfderiv 𝓘(ℝ, E2) φ z (X z) ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        have hmg0 : mgradient 𝓘(ℝ, E2) φ z = 0 := mgradient_eq_zero_iff.mpr
          ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hφsub h)).mvfderiv_eq.trans
            mvfderiv_zero)
        simp [hmg0]]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hgrad_z : mgradient 𝓘(ℝ, E2) w z = (e0 : TangentSpace 𝓘(ℝ, E2) z) := hgrad z
      have hnorm_z : ‖mgradient 𝓘(ℝ, E2) w z‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
          hgrad_z]
        change ⟪e0, e0⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
      change ‖mgradient 𝓘(ℝ, E2) w z‖ ^ (p - 2) *
          inner ℝ (mgradient 𝓘(ℝ, E2) w z) (mgradient 𝓘(ℝ, E2) φ z) * Real.exp (-(0 : E2 → ℝ) z) =
        mvfderiv 𝓘(ℝ, E2) φ z (X z)
      rw [← inner_mgradient, hnorm_z, Real.one_rpow, one_mul, hgrad_z, Pi.zero_apply, neg_zero,
        Real.exp_zero, mul_one, real_inner_comm]
    rw [hcut]; simp only [hdivX, mul_zero, integral_zero] at hint_ibp; linarith [hint_ibp]
  refine ⟨hweak, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · have hle : |z 0| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z 0
    linarith [(abs_le.mp (hle.trans (mem_ball_zero_iff.mp hz).le)).1]
  · rw [hgrad z]
    intro h0
    have h00 : e0 0 = (0 : E2) 0 := congrArg (fun v : E2 ↦ v 0) h0
    simp [e0] at h00

end NonVacuityWitness

end TauCeti.Manifold

end
