module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Optimization.TrustRegion.ConvergenceRate
import PaperLib.Optimization.TrustRegion.PolyhedralFace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stationarity, Lower Semicontinuity, Non-Degeneracy, and Second-Order Optimality

First- and second-order stationarity theory for constrained optimization in Hilbert and
finite-dimensional Euclidean spaces, built on `Optimization.metricProj`, `Optimization.normalCone`,
`Optimization.bouligandTangentCone`, `Optimization.projectedGradient`, `Optimization.gradHessian`,
`Optimization.quadraticModel`, and Ostrowski's theorem
(`Optimization.tendsto_of_isolated_mapClusterPt_normed_properSpace`):

1. **Projection residuals**: uniform continuity of `x ↦ ‖metricProj Ω (x - α • g x) - x‖` under
   `UniformContinuousOn g Ω`, plus zero equivalence.
2. **Closed graph & lower semicontinuity**: filter-general closedness of `normalCone`, interior
   triviality `normalCone Ω x = {0}`, and an infinite-dimensional variational proof of lower
   semicontinuity and `liminf` bounds for `‖projectedGradient‖`, giving limit-point stationarity.
3. **Non-degeneracy & orthogonal complement**: `IsNonDegenerateCriticalPoint`,
   `normalConeOrthogonal`, `PiLp 2` product splitting, and tangent-orthogonality under
   non-degeneracy.
4. **Coercivity, SSOC, quadratic growth & isolation**: `SatisfiesSecondOrderGrowthOn`,
   infinite-dimensional operator-norm stability of subspace coercivity, finite-dimensional sharp
   quadratic growth (`c < κ / 2`) under SSOC (`gradHessian` and `ContDiffAt ℝ 2` forms), local
   uniqueness of critical points via `HasFDerivAt`, and Ostrowski full-sequence convergence.
5. **Witnesses** on `EuclideanSpace ℝ (Fin 2)` and `ℝ`: interior quadratic on
   `symUnitBox = [-1, 1]²`, boundary-edge non-degeneracy on `unitBox = [0, 1]²`, concave failure
   of SSOC and quadratic growth on `[-1, 1]`, and degenerate critical point on `[0, 1]` with
   quadratic growth.

## Main declarations

- **Residuals**: `uniformContinuousOn_norm_metricProj_sub_smul_self`,
  `uniformContinuousOn_norm_metricProj_sub_self`, `norm_metricProj_sub_eq_zero_iff`.
- **Closed graph & LSC**: `mem_normalCone_of_tendsto`, `mem_normalCone_of_tendsto_of_isClosed`,
  `normalCone_eq_singleton_zero_of_mem_interior`, `norm_projectedGradient_le_of_eventually_le`,
  `eventually_lt_norm_projectedGradient`, `norm_projectedGradient_le_liminf`,
  `lowerSemicontinuousWithinAt_norm_projectedGradient`,
  `lowerSemicontinuousOn_norm_projectedGradient`, `projectedGradient_eq_zero_of_tendsto_zero`,
  `neg_mem_normalCone_of_tendsto_projectedGradient_zero`,
  `metricProj_sub_eq_of_tendsto_projectedGradient_zero`,
  `projectedGradient_eq_zero_of_tendsto_zero_of_isClosed`.
- **Non-degeneracy**: `IsNonDegenerateCriticalPoint`, `normalConeOrthogonal`,
  `bouligandTangentCone_subset_polarCone_normalCone`,
  `normalConeOrthogonal_subset_bouligandTangentCone`,
  `mem_normalConeOrthogonal_of_mem_polarCone`,
  `mem_normalConeOrthogonal_of_mem_bouligandTangentCone`,
  `inner_eq_zero_of_mem_bouligandTangentCone`, `sub_mem_normalConeOrthogonal_of_inner_le_zero`.
- **Products**: `isNonDegenerateCriticalPoint_productSet_iff`,
  `mem_normalConeOrthogonal_productSet_iff`.
- **SSOC & isolation**: `SatisfiesSecondOrderGrowthOn`, `inner_coercive_of_opNorm_sub_le`,
  `eventually_inner_coercive_of_continuousWithinAt`, `eventually_inner_coercive_of_continuousAt`,
  `exists_radius_secondOrderGrowth_of_ssoc`, `satisfiesSecondOrderGrowthOn_of_ssoc`,
  `satisfiesSecondOrderGrowthOn_of_contDiffAt_ssoc`,
  `exists_closedBall_unique_criticalPoint_of_hasFDerivAt`,
  `exists_closedBall_unique_criticalPoint_of_ssoc`, `exists_ball_unique_criticalPoint_of_ssoc`,
  `tendsto_of_mapClusterPt_ssoc`.
- **Witnesses**: `symUnitBox`, `halfNormSq_symUnitBox_ssoc_witness`,
  `unitBox_edge_nonDegenerate_witness`, `negHalfSq_fails_ssoc_and_growth_witness`,
  `halfSq_unitInterval_degenerate_witness`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Uniform continuity and zero characterization of projection residual -/

section UniformContinuity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma abs_norm_metricProj_sub_le (Ω : Set H) (α : ℝ) (x y u v : H) :
    |‖metricProj Ω (x - α • u) - x‖ - ‖metricProj Ω (y - α • v) - y‖| ≤
      2 * ‖x - y‖ + |α| * ‖u - v‖ := by
  have hlip : ‖metricProj Ω (x - α • u) - metricProj Ω (y - α • v)‖ ≤
      ‖(x - α • u) - (y - α • v)‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_one_metricProj Ω).dist_le_mul (x - α • u) (y - α • v)
  have hsub : ‖(x - α • u) - (y - α • v)‖ ≤ ‖x - y‖ + |α| * ‖u - v‖ := by
    rw [show (x - α • u) - (y - α • v) = (x - y) - α • (u - v) by rw [smul_sub]; abel]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  calc |‖metricProj Ω (x - α • u) - x‖ - ‖metricProj Ω (y - α • v) - y‖|
      ≤ ‖(metricProj Ω (x - α • u) - x) - (metricProj Ω (y - α • v) - y)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖(metricProj Ω (x - α • u) - metricProj Ω (y - α • v)) - (x - y)‖ := by abel_nf
    _ ≤ ‖metricProj Ω (x - α • u) - metricProj Ω (y - α • v)‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x - y‖ + |α| * ‖u - v‖ := by linarith

/-- If `g : H → H` is uniformly continuous on `Ω`, then the scaled projection residual
`x ↦ ‖metricProj Ω (x - α • g x) - x‖` is uniformly continuous on `Ω` for any `α : ℝ`. Because
`metricProj Ω` is unconditionally `1`-Lipschitz, no assumptions on `Ω` are required. -/
theorem uniformContinuousOn_norm_metricProj_sub_smul_self {Ω : Set H} {g : H → H}
    (hg : UniformContinuousOn g Ω) (α : ℝ) :
    UniformContinuousOn (fun x ↦ ‖metricProj Ω (x - α • g x) - x‖) Ω := by
  rw [Metric.uniformContinuousOn_iff] at hg ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hg (ε / (2 * (|α| + 1))) (by positivity)
  refine ⟨min δ (ε / 4), lt_min hδ_pos (by positivity), fun x hx y hy hxy ↦ ?_⟩
  have hxy_n : ‖x - y‖ < ε / 4 := by
    rw [← dist_eq_norm]; exact hxy.trans_le (min_le_right _ _)
  have hg_n : ‖g x - g y‖ < ε / (2 * (|α| + 1)) := by
    rw [← dist_eq_norm]; exact hδ x hx y hy (hxy.trans_le (min_le_left _ _))
  have hα_bd : |α| * ‖g x - g y‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hg_n.le (abs_nonneg α)).trans <| by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith [abs_nonneg α]
  rw [Real.dist_eq]; linarith [abs_norm_metricProj_sub_le Ω α x y (g x) (g y)]

/-- If `g : H → H` is uniformly continuous on `Ω`, then `x ↦ ‖metricProj Ω (x - g x) - x‖` is
uniformly continuous on `Ω`. -/
theorem uniformContinuousOn_norm_metricProj_sub_self {Ω : Set H} {g : H → H}
    (hg : UniformContinuousOn g Ω) :
    UniformContinuousOn (fun x ↦ ‖metricProj Ω (x - g x) - x‖) Ω := by
  simpa only [one_smul] using uniformContinuousOn_norm_metricProj_sub_smul_self hg 1

/-- The projection residual norm vanishes iff `x` is fixed by `metricProj Ω (· - g)`. -/
theorem norm_metricProj_sub_eq_zero_iff (Ω : Set H) (x g : H) :
    ‖metricProj Ω (x - g) - x‖ = 0 ↔ metricProj Ω (x - g) = x := by rw [norm_eq_zero, sub_eq_zero]
end UniformContinuity

/-! ### Closed graph of normal cone and lower semicontinuity of projected gradient -/

section NormalConeClosedGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Closed graph of `normalCone`**: if `x k → xStar ∈ Ω` and `v k → vStar` along a nontrivial
filter `l` with `v k ∈ normalCone Ω (x k)` eventually, then `vStar ∈ normalCone Ω xStar`. -/
theorem mem_normalCone_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : Set H}
    {x v : ι → H} {xStar vStar : H} (hxStar : xStar ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hv : Tendsto v l (𝓝 vStar))
    (hmem : ∀ᶠ k in l, v k ∈ normalCone Ω (x k)) : vStar ∈ normalCone Ω xStar :=
  ⟨hxStar, fun y hy ↦
    le_of_tendsto (hv.inner (tendsto_const_nhds.sub hx)) (hmem.mono fun _ hk ↦ hk.2 y hy)⟩

/-- Closed graph of `normalCone` for a closed set `Ω`, deducing `xStar ∈ Ω` automatically. -/
theorem mem_normalCone_of_tendsto_of_isClosed {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : Set H}
    (hclosed : IsClosed Ω) {x v : ι → H} {xStar vStar : H}
    (hx : Tendsto x l (𝓝 xStar)) (hv : Tendsto v l (𝓝 vStar))
    (hmem : ∀ᶠ k in l, v k ∈ normalCone Ω (x k)) : vStar ∈ normalCone Ω xStar :=
  mem_normalCone_of_tendsto (hclosed.mem_of_tendsto hx (hmem.mono fun _ hk ↦ hk.1)) hx hv hmem

/-- At an interior point `x ∈ interior Ω`, the normal cone reduces to `{0}`. -/
theorem normalCone_eq_singleton_zero_of_mem_interior {Ω : Set H} {x : H} (hx : x ∈ interior Ω) :
    normalCone Ω x = {0} := by
  ext v; simp only [mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ zero_mem_normalCone (interior_subset hx)⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  by_contra hv0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / (2 * ‖v‖); have ht_pos : 0 < t := by positivity
  have hball : x + t • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hnv.ne']
    linarith
  have hle := hv.2 (x + t • v) (hr hball)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
  linarith [mul_pos ht_pos (sq_pos_of_pos hnv)]
end NormalConeClosedGraph

section ProjectedGradientLSC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Infinite-dimensional upper-bound transfer for `‖projectedGradient‖`: along any nontrivial
filter `l`, if `x k ∈ Ω`, `x k → xStar ∈ Ω`, `g k → gStar`, and
`‖projectedGradient Ω (g k) (x k)‖ ≤ c` eventually, then `‖projectedGradient Ω gStar xStar‖ ≤ c`.
Proved via the Moreau normal-cone residual and closure of `radialCone` in any Hilbert space. -/
theorem norm_projectedGradient_le_of_eventually_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H} {c : ℝ}
    (hxStar : xStar ∈ Ω) (hx_mem : ∀ᶠ k in l, x k ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hle : ∀ᶠ k in l, ‖projectedGradient Ω (g k) (x k)‖ ≤ c) :
    ‖projectedGradient Ω gStar xStar‖ ≤ c := by
  have hc_nonneg : 0 ≤ c := let ⟨_, hk⟩ := hle.exists; (norm_nonneg _).trans hk
  have hΩ : ∀ y ∈ Ω, ⟪-gStar, y - xStar⟫_ℝ ≤ c * ‖y - xStar‖ := fun y hy ↦ by
    refine le_of_tendsto_of_tendsto (hg.neg.inner (tendsto_const_nhds.sub hx))
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hx).norm) ?_
    filter_upwards [hx_mem, hle] with k hxk hk_le
    set p := projectedGradient Ω (g k) (x k)
    have hn : ⟪-g k - p, y - x k⟫_ℝ ≤ 0 :=
      (neg_sub_projectedGradient_mem_normalCone hconv hxk (g k)).2 y hy
    rw [inner_sub_left] at hn
    calc ⟪-g k, y - x k⟫_ℝ ≤ ⟪p, y - x k⟫_ℝ := by linarith
      _ ≤ ‖p‖ * ‖y - x k‖ := real_inner_le_norm p (y - x k)
      _ ≤ c * ‖y - x k‖ := mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
  have hrad : radialCone Ω xStar ⊆ {d : H | ⟪-gStar, d⟫_ℝ ≤ c * ‖d‖} := by
    rintro d ⟨_, t, ht, y, hy, rfl⟩
    change ⟪-gStar, t • (y - xStar)⟫_ℝ ≤ c * ‖t • (y - xStar)‖
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht]
    calc t * ⟪-gStar, y - xStar⟫_ℝ ≤ t * (c * ‖y - xStar‖) :=
          mul_le_mul_of_nonneg_left (hΩ y hy) ht
      _ = c * (t * ‖y - xStar‖) := by ring
  have hcl : IsClosed {d : H | ⟪-gStar, d⟫_ℝ ≤ c * ‖d‖} :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  have htan : bouligandTangentCone Ω xStar ⊆ {d : H | ⟪-gStar, d⟫_ℝ ≤ c * ‖d‖} := by
    rw [bouligandTangentCone_eq_closure_radialCone hconv hxStar]; exact closure_minimal hrad hcl
  set d := projectedGradient Ω gStar xStar
  have hd_ineq : ‖d‖ ^ 2 ≤ c * ‖d‖ := by
    rw [norm_projectedGradient_sq_eq_inner hconv hxStar gStar]
    exact htan (projectedGradient_mem hconv hxStar gStar)
  rcases eq_or_lt_of_le (norm_nonneg d) with h0 | hpos
  · rwa [← h0]
  · nlinarith

/-- Lower semicontinuity inequality for `‖projectedGradient‖` along any filter `l` (possibly `⊥`):
for `c < ‖projectedGradient Ω gStar xStar‖`, eventually `c < ‖projectedGradient Ω (g k) (x k)‖`. -/
theorem eventually_lt_norm_projectedGradient {ι : Type*} {l : Filter ι}
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H} {c : ℝ}
    (hxStar : xStar ∈ Ω) (hx_mem : ∀ᶠ k in l, x k ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hc : c < ‖projectedGradient Ω gStar xStar‖) :
    ∀ᶠ k in l, c < ‖projectedGradient Ω (g k) (x k)‖ := by
  by_contra hnot
  let s : Set ι := {k | ‖projectedGradient Ω (g k) (x k)‖ ≤ c}
  have hne : (l ⊓ 𝓟 s).NeBot := Filter.frequently_iff_neBot.mp
    ((Filter.not_eventually.mp hnot).mono fun _ hk ↦ not_lt.mp hk)
  have hbound := norm_projectedGradient_le_of_eventually_le (l := l ⊓ 𝓟 s) hconv hxStar
    (hx_mem.filter_mono inf_le_left) (hx.mono_left inf_le_left) (hg.mono_left inf_le_left)
    (Filter.mem_inf_of_right (Filter.mem_principal_self s))
  linarith

/-- `Filter.liminf` lower semicontinuity of `‖projectedGradient‖` in any real Hilbert space. -/
theorem norm_projectedGradient_le_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H}
    (hxStar : xStar ∈ Ω) (hx_mem : ∀ᶠ k in l, x k ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar)) :
    ‖projectedGradient Ω gStar xStar‖ ≤
      Filter.liminf (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) l := by
  have hg_bdd : ∀ᶠ k in l, ‖g k‖ ≤ ‖gStar‖ + 1 :=
    ((Metric.tendsto_nhds.mp hg) 1 one_pos).mono fun k hk ↦ by
      rw [dist_eq_norm] at hk; linarith [norm_sub_norm_le (g k) gStar]
  have hbdd_le : l.IsBoundedUnder (· ≤ ·) (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) := by
    refine ⟨‖gStar‖ + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hx_mem, hg_bdd] with k hxk hgk
    exact (norm_projectedGradient_le_norm hconv hxk (g k)).trans hgk
  refine le_of_forall_lt fun c hc ↦ ?_
  let m : ℝ := (c + ‖projectedGradient Ω gStar xStar‖) / 2
  have hcm : c < m := by dsimp [m]; linarith
  have hm : m < ‖projectedGradient Ω gStar xStar‖ := by dsimp [m]; linarith
  exact hcm.trans_le (Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge
    ((eventually_lt_norm_projectedGradient hconv hxStar hx_mem hx hg hm).mono fun _ h ↦ h.le))

/-- `x ↦ ‖projectedGradient Ω (g x) x‖` is lower semicontinuous within convex `Ω` at `xStar ∈ Ω`. -/
theorem lowerSemicontinuousWithinAt_norm_projectedGradient {Ω : Set H} (hconv : Convex ℝ Ω)
    {g : H → H} {xStar : H} (hxStar : xStar ∈ Ω) (hg : ContinuousWithinAt g Ω xStar) :
    LowerSemicontinuousWithinAt (fun x ↦ ‖projectedGradient Ω (g x) x‖) Ω xStar :=
  fun _ hc ↦ eventually_lt_norm_projectedGradient hconv hxStar self_mem_nhdsWithin
    (tendsto_id.mono_left nhdsWithin_le_nhds) hg hc

/-- `x ↦ ‖projectedGradient Ω (g x) x‖` is lower semicontinuous on convex `Ω`. -/
theorem lowerSemicontinuousOn_norm_projectedGradient {Ω : Set H} (hconv : Convex ℝ Ω)
    {g : H → H} (hg : ContinuousOn g Ω) :
    LowerSemicontinuousOn (fun x ↦ ‖projectedGradient Ω (g x) x‖) Ω :=
  fun _ hx ↦ lowerSemicontinuousWithinAt_norm_projectedGradient hconv hx (hg _ hx)

/-- If `x k → xStar ∈ Ω`, `g k → gStar`, and `‖projectedGradient Ω (g k) (x k)‖ → 0` along a
nontrivial filter `l`, then `projectedGradient Ω gStar xStar = 0`. -/
theorem projectedGradient_eq_zero_of_tendsto_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H}
    (hxStar : xStar ∈ Ω) (hx_mem : ∀ᶠ k in l, x k ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) l (𝓝 0)) :
    projectedGradient Ω gStar xStar = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  exact norm_projectedGradient_le_of_eventually_le hconv hxStar hx_mem hx hg
    (((Metric.tendsto_nhds.mp hpg) ε hε).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hk; exact hk.le)

/-- Normal-cone stationarity at a limit point where `‖projectedGradient Ω (g k) (x k)‖ → 0`. -/
theorem neg_mem_normalCone_of_tendsto_projectedGradient_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H}
    (hxStar : xStar ∈ Ω) (hx_mem : ∀ᶠ k in l, x k ∈ Ω)
    (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) l (𝓝 0)) :
    -gStar ∈ normalCone Ω xStar :=
  (projectedGradient_eq_zero_iff hconv hxStar gStar).mp
    (projectedGradient_eq_zero_of_tendsto_zero hconv hxStar hx_mem hx hg hpg)

/-- Fixed-point stationarity at a limit point of a closed convex set where projected gradients
vanish. -/
theorem metricProj_sub_eq_of_tendsto_projectedGradient_zero {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H}
    (hx_mem : ∀ᶠ k in l, x k ∈ Ω) (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) l (𝓝 0)) :
    metricProj Ω (xStar - gStar) = xStar := by
  have hxStar : xStar ∈ Ω := hclosed.mem_of_tendsto hx hx_mem
  exact ((criticality_tfae hclosed hconv hxStar gStar).out 1 4).mpr
    (projectedGradient_eq_zero_of_tendsto_zero hconv hxStar hx_mem hx hg hpg)

/-- Combined limit-point stationarity for a closed convex set `Ω`. -/
theorem projectedGradient_eq_zero_of_tendsto_zero_of_isClosed {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) {x g : ι → H} {xStar gStar : H}
    (hx_mem : ∀ᶠ k in l, x k ∈ Ω) (hx : Tendsto x l (𝓝 xStar)) (hg : Tendsto g l (𝓝 gStar))
    (hpg : Tendsto (fun k ↦ ‖projectedGradient Ω (g k) (x k)‖) l (𝓝 0)) :
    xStar ∈ Ω ∧ projectedGradient Ω gStar xStar = 0 ∧
      -gStar ∈ normalCone Ω xStar ∧ metricProj Ω (xStar - gStar) = xStar := by
  have hxStar : xStar ∈ Ω := hclosed.mem_of_tendsto hx hx_mem
  have hzero := projectedGradient_eq_zero_of_tendsto_zero hconv hxStar hx_mem hx hg hpg
  have htfae := criticality_tfae hclosed hconv hxStar gStar
  exact ⟨hxStar, hzero, (htfae.out 3 4).mpr hzero, (htfae.out 1 4).mpr hzero⟩
end ProjectedGradientLSC

/-! ### Non-degenerate critical points and normal-cone orthogonal complement -/

section NonDegenerate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `xStar` is a **non-degenerate critical point** for `(Ω, g)` if `xStar ∈ Ω` and `-g`
lies in the relative (intrinsic) interior of `normalCone Ω xStar`. -/
def IsNonDegenerateCriticalPoint (Ω : Set H) (g xStar : H) : Prop :=
  xStar ∈ Ω ∧ -g ∈ intrinsicInterior ℝ (normalCone Ω xStar)

/-- Definitional unfolding of `Optimization.IsNonDegenerateCriticalPoint`. -/
theorem isNonDegenerateCriticalPoint_def (Ω : Set H) (g xStar : H) :
    IsNonDegenerateCriticalPoint Ω g xStar =
      (xStar ∈ Ω ∧ -g ∈ intrinsicInterior ℝ (normalCone Ω xStar)) := rfl

/-- Simplification characterization of `Optimization.IsNonDegenerateCriticalPoint`. -/
@[simp, grind =] theorem isNonDegenerateCriticalPoint_iff {Ω : Set H} {g xStar : H} :
    IsNonDegenerateCriticalPoint Ω g xStar ↔
      xStar ∈ Ω ∧ -g ∈ intrinsicInterior ℝ (normalCone Ω xStar) := Iff.rfl

/-- A non-degenerate critical point lies in `Ω`. -/
theorem IsNonDegenerateCriticalPoint.mem {Ω : Set H} {g xStar : H}
    (h : IsNonDegenerateCriticalPoint Ω g xStar) : xStar ∈ Ω := h.1

/-- A non-degenerate critical point satisfies `-g ∈ normalCone Ω xStar`. -/
theorem IsNonDegenerateCriticalPoint.neg_mem_normalCone {Ω : Set H} {g xStar : H}
    (h : IsNonDegenerateCriticalPoint Ω g xStar) : -g ∈ normalCone Ω xStar :=
  intrinsicInterior_subset h.2

/-- First-order variational inequality at a non-degenerate critical point. -/
theorem IsNonDegenerateCriticalPoint.inner_nonneg {Ω : Set H} {g xStar : H}
    (h : IsNonDegenerateCriticalPoint Ω g xStar) {y : H} (hy : y ∈ Ω) : 0 ≤ ⟪g, y - xStar⟫_ℝ := by
  have hle := h.neg_mem_normalCone.2 y hy; rwa [inner_neg_left, neg_nonpos] at hle

/-- Topological interior membership `-g ∈ interior (normalCone Ω xStar)` implies non-degeneracy. -/
theorem isNonDegenerateCriticalPoint_of_neg_mem_interior {Ω : Set H} {g xStar : H}
    (hx : xStar ∈ Ω) (hg : -g ∈ interior (normalCone Ω xStar)) :
    IsNonDegenerateCriticalPoint Ω g xStar := ⟨hx, interior_subset_intrinsicInterior hg⟩

/-- At an interior point `xStar ∈ interior Ω`, non-degenerate criticality holds iff `g = 0`. -/
theorem isNonDegenerateCriticalPoint_iff_eq_zero_of_mem_interior {Ω : Set H} {g xStar : H}
    (hx : xStar ∈ interior Ω) : IsNonDegenerateCriticalPoint Ω g xStar ↔ g = 0 := by
  rw [isNonDegenerateCriticalPoint_iff, normalCone_eq_singleton_zero_of_mem_interior hx,
    intrinsicInterior_singleton, mem_singleton_iff, neg_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨interior_subset hx, h⟩⟩

/-- Orthogonal complement of the linear span of `normalCone Ω x`: the critical subspace
`N_Ω(x)ᗮ = {v | ∀ w ∈ normalCone Ω x, ⟪w, v⟫_ℝ = 0}`. -/
noncomputable def normalConeOrthogonal (Ω : Set H) (x : H) : Submodule ℝ H :=
  (Submodule.span ℝ (normalCone Ω x))ᗮ

/-- Definitional unfolding of `Optimization.normalConeOrthogonal`. -/
theorem normalConeOrthogonal_def (Ω : Set H) (x : H) :
    normalConeOrthogonal Ω x = (Submodule.span ℝ (normalCone Ω x))ᗮ := rfl

/-- Membership characterization for `Optimization.normalConeOrthogonal`. -/
@[simp, grind =] theorem mem_normalConeOrthogonal_iff {Ω : Set H} {x v : H} :
    v ∈ normalConeOrthogonal Ω x ↔ ∀ w ∈ normalCone Ω x, ⟪w, v⟫_ℝ = 0 := by
  rw [normalConeOrthogonal_def, Submodule.mem_orthogonal]
  refine ⟨fun h w hw ↦ h w (Submodule.subset_span hw), fun h u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero => simp
  | add w₁ w₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
  | smul c w _ ih => rw [real_inner_smul_left, ih, mul_zero]

/-- Outside `Ω`, `normalCone Ω x = ∅`, so `normalConeOrthogonal Ω x = ⊤`. -/
theorem normalConeOrthogonal_of_notMem {Ω : Set H} {x : H} (hx : x ∉ Ω) :
    normalConeOrthogonal Ω x = ⊤ := by ext v; simp [normalCone_of_notMem hx]

/-- At an interior point `x ∈ interior Ω`, `normalConeOrthogonal Ω x = ⊤`. -/
theorem normalConeOrthogonal_eq_top_of_mem_interior {Ω : Set H} {x : H} (hx : x ∈ interior Ω) :
    normalConeOrthogonal Ω x = ⊤ := by
  ext v; simp [normalCone_eq_singleton_zero_of_mem_interior hx]

/-- Without convexity or completeness, `bouligandTangentCone Ω x ⊆ polarCone (normalCone Ω x)`. -/
theorem bouligandTangentCone_subset_polarCone_normalCone {Ω : Set H} {x : H} (hx : x ∈ Ω) :
    bouligandTangentCone Ω x ⊆ polarCone (normalCone Ω x) := fun _ hd ↦ by
  have hcl := bouligandTangentCone_subset_closure_radialCone hx hd
  rw [← polarCone_radialCone_eq_normalCone hx, ← polarCone_closure (radialCone Ω x)]
  exact subset_polarCone_polarCone (closure (radialCone Ω x)) hcl

/-- **Key geometric lemma of non-degeneracy** (polar-cone form): if `xStar` is a non-degenerate
critical point for `(Ω, g)`, `d ∈ polarCone (normalCone Ω xStar)`, and `⟪g, d⟫_ℝ ≤ 0`, then
`d ∈ normalConeOrthogonal Ω xStar`. -/
theorem mem_normalConeOrthogonal_of_mem_polarCone {Ω : Set H} {g xStar d : H}
    (hnd : IsNonDegenerateCriticalPoint Ω g xStar)
    (hd : d ∈ polarCone (normalCone Ω xStar)) (hg : ⟪g, d⟫_ℝ ≤ 0) :
    d ∈ normalConeOrthogonal Ω xStar := by
  have hneg := hnd.neg_mem_normalCone
  have hg_ge : 0 ≤ ⟪g, d⟫_ℝ := by
    have hle := hd (-g) hneg; rwa [real_inner_comm, inner_neg_left, neg_nonpos] at hle
  have hg_eq : ⟪-g, d⟫_ℝ = 0 := by rw [inner_neg_left]; linarith
  have hspan_eq : affineSpan ℝ (normalCone Ω xStar) =
      (Submodule.span ℝ (normalCone Ω xStar)).toAffineSubspace :=
    affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (zero_mem_normalCone hnd.1))
  rw [mem_normalConeOrthogonal_iff]; intro w hw
  have hw_le : ⟪w, d⟫_ℝ ≤ 0 := by rw [real_inner_comm]; exact hd w hw
  have hmem_aff : ∀ t : ℝ, -g - t • w ∈ affineSpan ℝ (normalCone Ω xStar) := fun t ↦ by
    rw [hspan_eq]
    exact Submodule.sub_mem _ (Submodule.subset_span hneg)
      (Submodule.smul_mem _ t (Submodule.subset_span hw))
  obtain ⟨y₀, hy₀_int, hy₀_eq⟩ := mem_intrinsicInterior.mp hnd.2
  let φ : ℝ → affineSpan ℝ (normalCone Ω xStar) := fun t ↦ ⟨-g - t • w, hmem_aff t⟩
  have hφ_cont : Continuous φ :=
    (continuous_const.sub (continuous_id.smul continuous_const)).subtype_mk _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hφ_cont.continuousAt.preimage_mem_nhds
    (by rwa [show φ 0 = y₀ from Subtype.ext (by simp [φ, hy₀_eq]), ← mem_interior_iff_mem_nhds]))
  have hpert_le : ⟪-g - (δ / 2) • w, d⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact hd _ (hδ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hδ_pos)]; linarith))
  rw [inner_sub_left, hg_eq, zero_sub, real_inner_smul_left] at hpert_le
  have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
  exact le_antisymm hw_le (by nlinarith)

/-- At a non-degenerate critical point, any Bouligand tangent direction with `⟪g, d⟫_ℝ ≤ 0`
satisfies `⟪g, d⟫_ℝ = 0`. -/
theorem inner_eq_zero_of_mem_bouligandTangentCone {Ω : Set H} {g xStar d : H}
    (hnd : IsNonDegenerateCriticalPoint Ω g xStar)
    (hd : d ∈ bouligandTangentCone Ω xStar) (hg : ⟪g, d⟫_ℝ ≤ 0) : ⟪g, d⟫_ℝ = 0 := by
  have hle := bouligandTangentCone_subset_polarCone_normalCone hnd.1 hd (-g) hnd.neg_mem_normalCone
  rw [real_inner_comm, inner_neg_left, neg_nonpos] at hle; exact le_antisymm hg hle

/-- **Key geometric lemma of non-degeneracy** (Bouligand tangent cone form): if `xStar` is a
non-degenerate critical point for `(Ω, g)`, `d ∈ bouligandTangentCone Ω xStar`, and `⟪g, d⟫_ℝ ≤ 0`,
then `d ∈ normalConeOrthogonal Ω xStar`. -/
theorem mem_normalConeOrthogonal_of_mem_bouligandTangentCone {Ω : Set H} {g xStar d : H}
    (hnd : IsNonDegenerateCriticalPoint Ω g xStar)
    (hd : d ∈ bouligandTangentCone Ω xStar) (hg : ⟪g, d⟫_ℝ ≤ 0) :
    d ∈ normalConeOrthogonal Ω xStar :=
  mem_normalConeOrthogonal_of_mem_polarCone hnd
    (bouligandTangentCone_subset_polarCone_normalCone hnd.1 hd) hg

/-- Any feasible displacement `y - xStar` (`y ∈ Ω`) with `⟪g, y - xStar⟫_ℝ ≤ 0` at a non-degenerate
critical point lies in `normalConeOrthogonal Ω xStar`. -/
theorem sub_mem_normalConeOrthogonal_of_inner_le_zero {Ω : Set H} {g xStar y : H}
    (hnd : IsNonDegenerateCriticalPoint Ω g xStar) (hy : y ∈ Ω)
    (hg : ⟪g, y - xStar⟫_ℝ ≤ 0) : y - xStar ∈ normalConeOrthogonal Ω xStar :=
  mem_normalConeOrthogonal_of_mem_polarCone hnd
    (fun _ hw ↦ by rw [real_inner_comm]; exact hw.2 y hy) hg
end NonDegenerate

section NonDegenerateComplete
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- At a non-degenerate critical point of convex `Ω`, `projectedGradient Ω g xStar = 0`. -/
theorem IsNonDegenerateCriticalPoint.projectedGradient_eq_zero {Ω : Set H} (hconv : Convex ℝ Ω)
    {g xStar : H} (h : IsNonDegenerateCriticalPoint Ω g xStar) :
    projectedGradient Ω g xStar = 0 :=
  (projectedGradient_eq_zero_iff hconv h.1 g).mpr h.neg_mem_normalCone

/-- At a non-degenerate critical point of closed convex `Ω`, `metricProj Ω (xStar - g) = xStar`. -/
theorem IsNonDegenerateCriticalPoint.metricProj_sub_eq {Ω : Set H} (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {g xStar : H} (h : IsNonDegenerateCriticalPoint Ω g xStar) :
    metricProj Ω (xStar - g) = xStar :=
  ((criticality_tfae hclosed hconv h.1 g).out 1 3).mpr h.neg_mem_normalCone

/-- For convex `Ω` and `x ∈ Ω` in a Hilbert space, `normalConeOrthogonal Ω x` is contained in
`bouligandTangentCone Ω x`. -/
theorem normalConeOrthogonal_subset_bouligandTangentCone {Ω : Set H} (hconv : Convex ℝ Ω)
    {x : H} (hx : x ∈ Ω) : (normalConeOrthogonal Ω x : Set H) ⊆ bouligandTangentCone Ω x := by
  intro v hv
  rw [← polarCone_normalCone_eq_bouligandTangentCone hconv hx, mem_polarCone_iff]
  exact fun w hw ↦ by rw [real_inner_comm, mem_normalConeOrthogonal_iff.mp hv w hw]
end NonDegenerateComplete

/-! ### `PiLp 2` product decompositions for non-degeneracy -/

section ProductNonDegenerate
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]

/-- On a finite `PiLp 2` product, non-degenerate criticality splits coordinatewise. -/
theorem isNonDegenerateCriticalPoint_productSet_iff {Ω : ∀ k : ι, Set (E k)}
    {g xStar : PiLp 2 E} :
    IsNonDegenerateCriticalPoint (productSet Ω) g xStar ↔
      ∀ k, IsNonDegenerateCriticalPoint (Ω k) (g k) (xStar k) := by
  rw [isNonDegenerateCriticalPoint_iff, mem_productSet_iff, normalCone_productSet,
    intrinsicInterior_productSet, mem_productSet_iff]
  simp only [isNonDegenerateCriticalPoint_iff, PiLp.neg_apply, forall_and]

/-- On a finite `PiLp 2` product at `x ∈ productSet Ω`, `normalConeOrthogonal` splits
coordinatewise. -/
theorem mem_normalConeOrthogonal_productSet_iff {Ω : ∀ k : ι, Set (E k)}
    {x v : PiLp 2 E} (hx : x ∈ productSet Ω) :
    v ∈ normalConeOrthogonal (productSet Ω) x ↔ ∀ k, v k ∈ normalConeOrthogonal (Ω k) (x k) := by
  classical
  simp only [mem_normalConeOrthogonal_iff, normalCone_productSet, mem_productSet_iff]
  refine ⟨fun hv k wk hwk ↦ ?_, fun hv w hw ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_eq_zero fun k _ ↦ hv k (w k) (hw k)⟩
  let w : PiLp 2 E := WithLp.toLp 2 (Pi.single k wk)
  have hw : ∀ j, w j ∈ normalCone (Ω j) (x j) := fun j ↦ by
    change Pi.single k wk j ∈ normalCone (Ω j) (x j); by_cases hj : j = k
    · subst hj; simpa using hwk
    · simp [Pi.single_eq_of_ne hj, zero_mem_normalCone (hx j)]
  have heq := hv w hw; rw [PiLp.inner_apply] at heq
  have hsum : ∑ j : ι, ⟪w.ofLp j, v.ofLp j⟫_ℝ = ⟪wk, v k⟫_ℝ :=
    (Finset.sum_eq_single k (fun j _ hj ↦ by simp [w, Pi.single_eq_of_ne hj]) (by simp)).trans
      (by simp [w])
  rwa [hsum] at heq
end ProductNonDegenerate

/-! ### Coercivity stability, SSOC, second-order growth, and isolated critical points -/

section SecondOrderGrowthDef
variable {H : Type*} [NormedAddCommGroup H]

/-- Second-order (quadratic) growth condition for `L : H → ℝ` on `Ω` at `xStar`: there exist
`r > 0` and `c > 0` such that `L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y` for every `y ∈ Ω` with
`‖y - xStar‖ ≤ r`. -/
def SatisfiesSecondOrderGrowthOn (Ω : Set H) (L : H → ℝ) (xStar : H) : Prop :=
  ∃ r > 0, ∃ c > 0, ∀ y ∈ Ω, ‖y - xStar‖ ≤ r → L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y

/-- Definitional unfolding of `Optimization.SatisfiesSecondOrderGrowthOn`. -/
theorem satisfiesSecondOrderGrowthOn_def (Ω : Set H) (L : H → ℝ) (xStar : H) :
    SatisfiesSecondOrderGrowthOn Ω L xStar =
      (∃ r > 0, ∃ c > 0, ∀ y ∈ Ω, ‖y - xStar‖ ≤ r → L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y) := rfl

/-- Simplification characterization of `Optimization.SatisfiesSecondOrderGrowthOn`. -/
@[simp, grind =] theorem satisfiesSecondOrderGrowthOn_iff {Ω : Set H} {L : H → ℝ} {xStar : H} :
    SatisfiesSecondOrderGrowthOn Ω L xStar ↔
      ∃ r > 0, ∃ c > 0, ∀ y ∈ Ω, ‖y - xStar‖ ≤ r → L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y := Iff.rfl

/-- Second-order growth implies `xStar` is a strict local minimizer of `L` on `Ω`. -/
theorem SatisfiesSecondOrderGrowthOn.exists_strict_local_min {Ω : Set H} {L : H → ℝ} {xStar : H}
    (h : SatisfiesSecondOrderGrowthOn Ω L xStar) :
    ∃ r > 0, ∀ y ∈ Ω, ‖y - xStar‖ ≤ r → y ≠ xStar → L xStar < L y := by
  obtain ⟨r, hr, c, hc, hgrow⟩ := h
  exact ⟨r, hr, fun y hy hyr hne ↦ by
    linarith [hgrow y hy hyr, mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]⟩
end SecondOrderGrowthDef

section CoercivityStability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise operator-norm stability of subspace coercivity in any real inner product space. -/
theorem inner_coercive_of_opNorm_sub_le {V : Submodule ℝ H} {B₀ B : H →L[ℝ] H} {κ κ' : ℝ}
    (hcoerc : ∀ v ∈ V, κ * ‖v‖ ^ 2 ≤ ⟪v, B₀ v⟫_ℝ) (hnorm : ‖B - B₀‖ ≤ κ - κ') :
    ∀ v ∈ V, κ' * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ := fun v hv ↦ by
  have hsplit : ⟪v, B v⟫_ℝ = ⟪v, B₀ v⟫_ℝ + ⟪v, (B - B₀) v⟫_ℝ := by
    rw [sub_apply, inner_sub_right]; ring
  have hpert : |⟪v, (B - B₀) v⟫_ℝ| ≤ (κ - κ') * ‖v‖ ^ 2 :=
    calc |⟪v, (B - B₀) v⟫_ℝ|
        ≤ ‖v‖ * ‖(B - B₀) v‖ := abs_real_inner_le_norm v ((B - B₀) v)
      _ ≤ ‖v‖ * (‖B - B₀‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (B - B₀) v) (norm_nonneg v)
      _ = ‖B - B₀‖ * ‖v‖ ^ 2 := by ring
      _ ≤ (κ - κ') * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
  linarith [hcoerc v hv, neg_le_of_abs_le hpert]

/-- Local stability of subspace coercivity along `𝓝[Ω] xStar` for any operator family continuous
within `Ω` at `xStar` (valid in infinite-dimensional real inner product spaces). -/
theorem eventually_inner_coercive_of_continuousWithinAt {Ω : Set H} {V : Submodule ℝ H}
    {A : H → (H →L[ℝ] H)} {xStar : H} {κ κ' : ℝ}
    (hA : ContinuousWithinAt A Ω xStar) (hκ' : κ' < κ)
    (hcoerc : ∀ v ∈ V, κ * ‖v‖ ^ 2 ≤ ⟪v, A xStar v⟫_ℝ) :
    ∀ᶠ x in 𝓝[Ω] xStar, ∀ v ∈ V, κ' * ‖v‖ ^ 2 ≤ ⟪v, A x v⟫_ℝ :=
  ((Metric.tendsto_nhds.mp hA) (κ - κ') (sub_pos.mpr hκ')).mono fun x hx ↦
    inner_coercive_of_opNorm_sub_le hcoerc (by simpa only [dist_eq_norm] using hx.le)

/-- Local stability of subspace coercivity on `𝓝 xStar` for any operator family continuous at
`xStar` (valid in infinite-dimensional real inner product spaces). -/
theorem eventually_inner_coercive_of_continuousAt {V : Submodule ℝ H}
    {A : H → (H →L[ℝ] H)} {xStar : H} {κ κ' : ℝ}
    (hA : ContinuousAt A xStar) (hκ' : κ' < κ)
    (hcoerc : ∀ v ∈ V, κ * ‖v‖ ^ 2 ≤ ⟪v, A xStar v⟫_ℝ) :
    ∀ᶠ x in 𝓝 xStar, ∀ v ∈ V, κ' * ‖v‖ ^ 2 ≤ ⟪v, A x v⟫_ℝ := by
  have h := eventually_inner_coercive_of_continuousWithinAt (Ω := Set.univ)
    hA.continuousWithinAt hκ' hcoerc
  rwa [nhdsWithin_univ] at h
end CoercivityStability

section FiniteDimSSOC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma exists_tangent_dir_of_rad {Ω : Set H} {xStar : H} {y : ℕ → H}
    (hy_mem : ∀ n, y n ∈ Ω) (hy_ne : ∀ n, y n ≠ xStar)
    (hy_rad : ∀ n, ‖y n - xStar‖ ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto y atTop (𝓝 xStar) ∧
      ∃ (φ : ℕ → ℕ) (d : H), StrictMono φ ∧ ‖d‖ = 1 ∧ d ∈ bouligandTangentCone Ω xStar ∧
        Tendsto (fun k ↦ ‖y (φ k) - xStar‖⁻¹ • (y (φ k) - xStar)) atTop (𝓝 d) := by
  have hy_lim : Tendsto y atTop (𝓝 xStar) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hy_rad tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_mem : ∀ n, ‖y n - xStar‖⁻¹ • (y n - xStar) ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
    have hpos : 0 < ‖y n - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne n))
    simp [norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨d, hd_sph, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq hu_mem
  have hd_tan : d ∈ bouligandTangentCone Ω xStar := by
    rw [mem_bouligandTangentCone_iff_exists_seq]
    let c : ℕ → ℝ≥0 := fun k ↦ ⟨‖y (φ k) - xStar‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
    exact ⟨c, fun k ↦ y (φ k) - xStar,
      by simpa using (hy_lim.comp hφ_mono.tendsto_atTop).sub_const xStar,
      Eventually.of_forall fun k ↦ by simpa [add_sub_cancel] using hy_mem (φ k), hφ_lim⟩
  exact ⟨hy_lim, φ, d, hφ_mono, by simpa [Metric.mem_sphere] using hd_sph, hd_tan, hφ_lim⟩

/-- **Sharp quantitative second-order growth under SSOC**: in a finite-dimensional real inner
product space, if `xStar` is a non-degenerate critical point of `L` on `Ω` where `L` and `∇ L`
are differentiable near `xStar`, `gradHessian L` is continuous at `xStar`, and `gradHessian L xStar`
is `κ`-coercive on `normalConeOrthogonal Ω xStar`, then for every `c < κ / 2` there exists `r > 0`
such that `L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y` for all `y ∈ Ω` with `‖y - xStar‖ ≤ r`. No
convexity assumption on `Ω` is needed. -/
theorem exists_radius_secondOrderGrowth_of_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H} {κ c : ℝ}
    (hL_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ L z)
    (hgrad_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ (gradient L) z)
    (hH_cont : ContinuousAt (gradHessian L) xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∀ v ∈ normalConeOrthogonal Ω xStar, κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ)
    (hc : c < κ / 2) :
    ∃ r > 0, ∀ y ∈ Ω, ‖y - xStar‖ ≤ r → L xStar + c * ‖y - xStar‖ ^ 2 ≤ L y := by
  by_contra hnot; push Not at hnot
  choose y hy_mem hy_rad hy_lt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hy_ne : ∀ n, y n ≠ xStar := fun n h ↦ by
    have hlt := hy_lt n; rw [h, sub_self, norm_zero] at hlt; norm_num at hlt
  obtain ⟨hy_lim, φ, d, hφ_mono, hd_norm, hd_tan, hd_lim⟩ :=
    exists_tangent_dir_of_rad hy_mem hy_ne hy_rad
  let p : ℕ → H := fun k ↦ y (φ k) - xStar
  let t : ℕ → ℝ := fun k ↦ ‖p k‖
  let dk : ℕ → H := fun k ↦ (t k)⁻¹ • p k
  let osc : ℕ → ℝ := fun k ↦ segmentOscillation (gradHessian L) xStar (p k)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
  have hp_lim : Tendsto p atTop (𝓝 0) := by
    simpa [p] using (hy_lim.comp hφ_mono.tendsto_atTop).sub_const xStar
  have ht_lim : Tendsto t atTop (𝓝 0) := by simpa [t] using hp_lim.norm
  have hosc_lim : Tendsto osc atTop (𝓝 0) :=
    tendsto_segmentOscillation_zero hH_cont tendsto_const_nhds hp_lim
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hL_diff.and (hgrad_diff.and (by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hH_cont) 1 one_pos)))
  have hp_smul : ∀ k, p k = t k • dk k := fun k ↦ by
    dsimp [dk]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul]
  have hlow : ∀ᶠ k in atTop,
      t k * ⟪∇ L xStar, dk k⟫_ℝ +
        (1 / 2 : ℝ) * (t k) ^ 2 * (⟪dk k, gradHessian L xStar (dk k)⟫_ℝ - osc k) <
      c * (t k) ^ 2 := by
    refine ((Metric.tendsto_nhds.mp hp_lim) δ hδ_pos).mono fun k hk ↦ ?_
    rw [dist_zero_right] at hk
    have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, xStar + τ • p k ∈ Metric.ball xStar δ := fun τ hτ ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.1]
      nlinarith [hτ.2, norm_nonneg (p k)]
    have hbdd : BddAbove ((fun τ : ℝ ↦
        ‖gradHessian L (xStar + τ • p k) - gradHessian L xStar‖) '' Set.Icc 0 1) :=
      ⟨1, by rintro _ ⟨τ, hτ, rfl⟩; exact (hδ (hseg τ hτ)).2.2.le⟩
    have hrem := abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove hbdd
      (fun τ hτ ↦ (hδ (hseg τ hτ)).1)
      (fun τ hτ ↦ hasFDerivAt_gradHessian (hδ (hseg τ hτ)).2.1)
    rw [quadraticModel_add, add_sub_cancel] at hrem
    have hlin : ⟪∇ L xStar, p k⟫_ℝ = t k * ⟪∇ L xStar, dk k⟫_ℝ := by
      conv_lhs => rw [hp_smul k]; rw [real_inner_smul_right]
    have hquad : ⟪p k, gradHessian L xStar (p k)⟫_ℝ =
        (t k) ^ 2 * ⟪dk k, gradHessian L xStar (dk k)⟫_ℝ := by
      conv_lhs => rw [hp_smul k]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hlt_k : L (y (φ k)) < L xStar + c * (t k) ^ 2 := hy_lt (φ k)
    have habs := (abs_le.mp hrem).1; rw [hlin, hquad] at habs; linarith
  have hq_lim : Tendsto (fun k ↦ ⟪dk k, gradHessian L xStar (dk k)⟫_ℝ - osc k) atTop
      (𝓝 ⟪d, gradHessian L xStar d⟫_ℝ) := by
    have h1 : Tendsto (fun k ↦ ⟪dk k, gradHessian L xStar (dk k)⟫_ℝ) atTop
        (𝓝 ⟪d, gradHessian L xStar d⟫_ℝ) :=
      hd_lim.inner (((gradHessian L xStar).continuous.tendsto d).comp hd_lim)
    simpa only [sub_zero] using h1.sub hosc_lim
  have hgd_le : ⟪∇ L xStar, d⟫_ℝ ≤ 0 := by
    have ht0 : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k *
        (⟪dk k, gradHessian L xStar (dk k)⟫_ℝ - osc k)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht_lim).mul hq_lim
    have hlhs : Tendsto (fun k ↦ ⟪∇ L xStar, dk k⟫_ℝ +
        (1 / 2 : ℝ) * t k * (⟪dk k, gradHessian L xStar (dk k)⟫_ℝ - osc k)) atTop
        (𝓝 ⟪∇ L xStar, d⟫_ℝ) := by
      simpa only [add_zero] using (tendsto_const_nhds.inner hd_lim).add ht0
    have hrhs : Tendsto (fun k ↦ c * t k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul ht_lim
    exact le_of_tendsto_of_tendsto hlhs hrhs (hlow.mono fun k hk ↦ by have := ht_pos k; nlinarith)
  have hd_orth := mem_normalConeOrthogonal_of_mem_bouligandTangentCone hnd hd_tan hgd_le
  have h2_le : (1 / 2 : ℝ) * ⟪d, gradHessian L xStar d⟫_ℝ ≤ c := by
    refine le_of_tendsto (tendsto_const_nhds.mul hq_lim) (hlow.mono fun k hk ↦ ?_)
    have hnn : 0 ≤ t k * ⟪∇ L xStar, dk k⟫_ℝ := by
      have h0 : 0 ≤ ⟪∇ L xStar, p k⟫_ℝ := hnd.inner_nonneg (hy_mem (φ k))
      rwa [hp_smul k, real_inner_smul_right] at h0
    have := sq_pos_of_pos (ht_pos k); nlinarith
  have hcoerc := hssoc d hd_orth; rw [hd_norm, one_pow, mul_one] at hcoerc; linarith

/-- **Second-order growth under SSOC** (pointwise `gradHessian` regularity). -/
theorem satisfiesSecondOrderGrowthOn_of_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H}
    (hL_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ L z)
    (hgrad_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ (gradient L) z)
    (hH_cont : ContinuousAt (gradHessian L) xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ) :
    SatisfiesSecondOrderGrowthOn Ω L xStar := by
  obtain ⟨κ, hκ, hcoerc⟩ := hssoc
  obtain ⟨r, hr, hgrow⟩ := exists_radius_secondOrderGrowth_of_ssoc hL_diff hgrad_diff hH_cont
    hnd hcoerc (c := κ / 4) (by linarith)
  exact ⟨r, hr, κ / 4, by linarith, hgrow⟩

/-- `ContDiffAt ℝ 2` specialization of `satisfiesSecondOrderGrowthOn_of_ssoc`. -/
theorem satisfiesSecondOrderGrowthOn_of_contDiffAt_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H}
    (hL : ContDiffAt ℝ 2 L xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ) :
    SatisfiesSecondOrderGrowthOn Ω L xStar := by
  have hL_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ L z :=
    (hL.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  let e : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
  have hg1 : ContDiffAt ℝ 1 (gradient L) xStar :=
    e.contDiff.contDiffAt.comp xStar (hL.fderiv_right (m := 1) (by norm_num))
  have hgrad_diff : ∀ᶠ z in 𝓝 xStar, DifferentiableAt ℝ (gradient L) z :=
    (hg1.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hH_cont : ContinuousAt (gradHessian L) xStar := by
    have hfd_cont : ContinuousAt (fderiv ℝ (gradient L)) xStar :=
      (hg1.fderiv_right (m := 0) (by norm_num)).continuousAt
    rwa [show gradHessian L = fderiv ℝ (gradient L) from funext fun z ↦ gradHessian_def L z]
  exact satisfiesSecondOrderGrowthOn_of_ssoc hL_diff hgrad_diff hH_cont hnd hssoc

/-- **General isolation of critical points**: if `g : H → H` has Fréchet derivative `A` at a
non-degenerate critical point `xStar` on `Ω` and `A` is strictly coercive on
`normalConeOrthogonal Ω xStar`, then `xStar` is the unique critical point (`-g y ∈ normalCone Ω y`)
in `Ω ∩ Metric.closedBall xStar r` for some `r > 0`. Neither symmetry of `A` nor convexity of `Ω`
is required. -/
theorem exists_closedBall_unique_criticalPoint_of_hasFDerivAt {Ω : Set H} {g : H → H}
    {A : H →L[ℝ] H} {xStar : H} (hg : HasFDerivAt g A xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (g xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar, κ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ) :
    ∃ r > 0, ∀ y ∈ Ω ∩ Metric.closedBall xStar r, -g y ∈ normalCone Ω y → y = xStar := by
  obtain ⟨κ, hκ, hcoerc⟩ := hssoc
  by_contra hnot; push Not at hnot
  choose y hy_pair hy_crit hy_ne using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hy_mem : ∀ n, y n ∈ Ω := fun n ↦ (hy_pair n).1
  have hy_rad : ∀ n, ‖y n - xStar‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (hy_pair n).2
  obtain ⟨hy_lim, φ, d, hφ_mono, hd_norm, hd_tan, hd_lim⟩ :=
    exists_tangent_dir_of_rad hy_mem hy_ne hy_rad
  let p : ℕ → H := fun k ↦ y (φ k) - xStar
  let t : ℕ → ℝ := fun k ↦ ‖p k‖
  let dk : ℕ → H := fun k ↦ (t k)⁻¹ • p k
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
  have hyφ_lim : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 xStar) := hy_lim.comp hφ_mono.tendsto_atTop
  have hcrit_le : ∀ k, ⟪g (y (φ k)), p k⟫_ℝ ≤ 0 := fun k ↦ by
    have hle := (hy_crit (φ k)).2 xStar hnd.1
    rw [show xStar - y (φ k) = -p k by dsimp [p]; abel, inner_neg_left, inner_neg_right,
      neg_neg] at hle
    exact hle
  have hgd_le : ⟪g xStar, d⟫_ℝ ≤ 0 :=
    le_of_tendsto ((hg.continuousAt.tendsto.comp hyφ_lim).inner hd_lim)
      (Eventually.of_forall fun k ↦ by
        rw [real_inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht_pos k).le) (hcrit_le k))
  have hd_orth := mem_normalConeOrthogonal_of_mem_bouligandTangentCone hnd hd_tan hgd_le
  have hdiff_le : ∀ k, ⟪g (y (φ k)) - g xStar, p k⟫_ℝ ≤ 0 := fun k ↦ by
    rw [inner_sub_left]; linarith [hcrit_le k, hnd.inner_nonneg (hy_mem (φ k))]
  have hrem_zero : Tendsto (fun k ↦ (t k)⁻¹ • (g (y (φ k)) - g xStar - A (p k))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    refine (hyφ_lim.eventually (hg.isLittleO.bound (half_pos hε))).mono fun k hk ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos k).le)]
    have hinv : (t k)⁻¹ * ‖g (y (φ k)) - g xStar - A (p k)‖ ≤ ε / 2 :=
      calc (t k)⁻¹ * ‖g (y (φ k)) - g xStar - A (p k)‖
          ≤ (t k)⁻¹ * (ε / 2 * t k) := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (ht_pos k).le)
        _ = ε / 2 := by field_simp [(ht_pos k).ne']
    linarith
  have hquot_lim : Tendsto (fun k ↦ (t k)⁻¹ • (g (y (φ k)) - g xStar)) atTop (𝓝 (A d)) := by
    have hsplit : ∀ k, (t k)⁻¹ • (g (y (φ k)) - g xStar) =
        A (dk k) + (t k)⁻¹ • (g (y (φ k)) - g xStar - A (p k)) := fun k ↦ by
      rw [show A (dk k) = (t k)⁻¹ • A (p k) from map_smul A (t k)⁻¹ (p k), ← smul_add,
        add_sub_cancel]
    have hA_lim : Tendsto (fun k ↦ A (dk k)) atTop (𝓝 (A d)) :=
      (A.continuous.tendsto d).comp hd_lim
    simp_rw [hsplit]; simpa only [add_zero] using hA_lim.add hrem_zero
  have hAd_le : ⟪A d, d⟫_ℝ ≤ 0 :=
    le_of_tendsto (hquot_lim.inner hd_lim) (Eventually.of_forall fun k ↦ by
      have heq : ⟪(t k)⁻¹ • (g (y (φ k)) - g xStar), dk k⟫_ℝ =
          ((t k)⁻¹ * (t k)⁻¹) * ⟪g (y (φ k)) - g xStar, p k⟫_ℝ := by
        dsimp [dk]; rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (inv_nonneg.mpr (ht_pos k).le)
        (inv_nonneg.mpr (ht_pos k).le)) (hdiff_le k))
  rw [real_inner_comm] at hAd_le
  have hcoerc_d := hcoerc d hd_orth; rw [hd_norm, one_pow, mul_one] at hcoerc_d; linarith

/-- **Local uniqueness of critical points under SSOC (closed ball)**. -/
theorem exists_closedBall_unique_criticalPoint_of_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H}
    (hgrad_diff : DifferentiableAt ℝ (gradient L) xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ) :
    ∃ r > 0, ∀ y ∈ Ω ∩ Metric.closedBall xStar r, -∇ L y ∈ normalCone Ω y → y = xStar :=
  exists_closedBall_unique_criticalPoint_of_hasFDerivAt (hasFDerivAt_gradHessian hgrad_diff)
    hnd hssoc

/-- **Local uniqueness of critical points under SSOC (open ball)**. -/
theorem exists_ball_unique_criticalPoint_of_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H}
    (hgrad_diff : DifferentiableAt ℝ (gradient L) xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ) :
    ∃ r > 0, ∀ y ∈ Ω ∩ Metric.ball xStar r, -∇ L y ∈ normalCone Ω y → y = xStar := by
  obtain ⟨r, hr, huniq⟩ := exists_closedBall_unique_criticalPoint_of_ssoc hgrad_diff hnd hssoc
  exact ⟨r, hr, fun y hy hcrit ↦ huniq y ⟨hy.1, Metric.ball_subset_closedBall hy.2⟩ hcrit⟩

/-- **Full-sequence convergence under SSOC via Ostrowski's theorem**: if `Ω` is closed and convex,
`∇ L` is continuous on `Ω` and differentiable at a non-degenerate SSOC critical point `xStar`,
and a feasible sequence `x : ℕ → H` has `xStar` as a cluster point, vanishing steps
`‖x (k + 1) - x k‖ → 0`, and vanishing projected gradients
`‖projectedGradient Ω (∇ L (x k)) (x k)‖ → 0`, then `x` converges to `xStar`. -/
theorem tendsto_of_mapClusterPt_ssoc {Ω : Set H} {L : H → ℝ} {xStar : H} {x : ℕ → H}
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (hgrad_cont : ContinuousOn (gradient L) Ω)
    (hgrad_diff : DifferentiableAt ℝ (gradient L) xStar)
    (hnd : IsNonDegenerateCriticalPoint Ω (∇ L xStar) xStar)
    (hssoc : ∃ κ > 0, ∀ v ∈ normalConeOrthogonal Ω xStar,
      κ * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L xStar v⟫_ℝ)
    (hx_mem : ∀ᶠ k in atTop, x k ∈ Ω) (hcluster : MapClusterPt xStar atTop x)
    (hstep : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0))
    (hpg : Tendsto (fun k ↦ ‖projectedGradient Ω (∇ L (x k)) (x k)‖) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨r, hr, huniq⟩ := exists_closedBall_unique_criticalPoint_of_ssoc hgrad_diff hnd hssoc
  refine tendsto_of_isolated_mapClusterPt_normed_properSpace hr hcluster hstep
    fun y hy_ball hyc ↦ ?_
  let l : Filter ℕ := atTop ⊓ Filter.comap x (𝓝 y)
  have hl_ne : l.NeBot := (Filter.map_neBot_iff x).mp (by
    change (Filter.map x (atTop ⊓ Filter.comap x (𝓝 y))).NeBot
    rw [inf_comm, Filter.push_pull']; exact hyc)
  have hl_x : Tendsto x l (𝓝 y) := Filter.tendsto_comap.mono_left inf_le_right
  have hl_mem : ∀ᶠ k in l, x k ∈ Ω := hx_mem.filter_mono inf_le_left
  have hy_mem : y ∈ Ω := hclosed.mem_of_tendsto hl_x hl_mem
  have hl_g : Tendsto (fun k ↦ ∇ L (x k)) l (𝓝 (∇ L y)) := (hgrad_cont y hy_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hl_x hl_mem)
  exact huniq y ⟨hy_mem, hy_ball⟩ (neg_mem_normalCone_of_tendsto_projectedGradient_zero hconv
    hy_mem hl_mem hl_x hl_g (hpg.mono_left inf_le_left))
end FiniteDimSSOC

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- The symmetric closed box `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def symUnitBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  productSet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `Optimization.symUnitBox`. -/
theorem symUnitBox_def :
    symUnitBox = productSet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := rfl

/-- Membership characterization for `Optimization.symUnitBox`. -/
@[simp, grind =] theorem mem_symUnitBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ symUnitBox ↔ ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1 := Iff.rfl

private lemma normalCone_Icc_zero_one_at_zero :
    normalCone (Set.Icc (0 : ℝ) 1) 0 = Set.Iic (0 : ℝ) := by
  ext v
  simp only [mem_normalCone_iff, Set.mem_Icc, le_refl, zero_le_one, and_self, true_and,
    Set.mem_Iic, sub_zero, RCLike.inner_apply, conj_trivial]
  exact ⟨fun h ↦ by simpa using h 1 ⟨zero_le_one, le_rfl⟩,
    fun hv y hy ↦ mul_nonpos_of_nonneg_of_nonpos hy.1 hv⟩

private lemma intrinsicInterior_Iic_zero :
    intrinsicInterior ℝ (Set.Iic (0 : ℝ)) = Set.Iio (0 : ℝ) := by
  have haff : affineSpan ℝ (Set.Iic (0 : ℝ)) = ⊤ := by
    rw [affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ _ (le_refl (0 : ℝ)))]
    ext x; simp only [AffineSubspace.mem_top, iff_true]
    change x ∈ Submodule.span ℝ (Set.Iic (0 : ℝ))
    rw [show x = (-x) • (-1 : ℝ) by ring]
    exact Submodule.smul_mem _ (-x) (Submodule.subset_span (by norm_num : (-1 : ℝ) ≤ 0))
  ext v; rw [interior_Iic.symm, mem_intrinsicInterior]
  refine ⟨fun ⟨⟨_, _⟩, hy, hvy⟩ ↦ ?_, fun hv ↦ mem_intrinsicInterior.mp
    (interior_subset_intrinsicInterior hv)⟩
  subst hvy; rw [mem_interior_iff_mem_nhds, nhds_induced] at hy
  rw [mem_interior_iff_mem_nhds]; obtain ⟨s, hs, hsub⟩ := hy
  exact mem_of_superset hs fun z hz ↦ hsub (show (⟨z, haff.symm ▸ AffineSubspace.mem_top ℝ ℝ z⟩ :
    affineSpan ℝ (Set.Iic (0 : ℝ))) ∈ Subtype.val ⁻¹' s from hz)

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: `L w = (1 / 2) * ‖w‖ ^ 2` on `symUnitBox`
(`[-1, 1]²`) at `0` is a non-degenerate interior critical point with `normalConeOrthogonal = ⊤`,
satisfies SSOC with `κ = 1`, satisfies `SatisfiesSecondOrderGrowthOn`, and is the unique critical
point in a ball around `0`. -/
theorem halfNormSq_symUnitBox_ssoc_witness :
    let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
    IsNonDegenerateCriticalPoint symUnitBox (∇ L 0) 0 ∧
      normalConeOrthogonal symUnitBox 0 = ⊤ ∧
      (∀ v ∈ normalConeOrthogonal symUnitBox 0, (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L 0 v⟫_ℝ) ∧
      SatisfiesSecondOrderGrowthOn symUnitBox L 0 ∧
      ∃ r > 0, ∀ y ∈ symUnitBox ∩ Metric.ball 0 r, -∇ L y ∈ normalCone symUnitBox y → y = 0 := by
  intro L
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior symUnitBox := by
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos)
      fun x hx i ↦ ?_
    have hi : |x i| < 1 :=
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2.le⟩
  have hnd : IsNonDegenerateCriticalPoint symUnitBox (∇ L 0) 0 := by
    rw [isNonDegenerateCriticalPoint_iff_eq_zero_of_mem_interior h0_int,
      (gradHessian_half_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).1]
  have hssoc : ∀ v ∈ normalConeOrthogonal symUnitBox 0,
      (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, gradHessian L 0 v⟫_ℝ := fun v _ ↦ by
    rw [(gradHessian_half_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).2,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  have hL_diff : ∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ L z := fun z ↦
    ((hasFDerivAt_id z).norm_sq.const_mul (1 / 2 : ℝ)).differentiableAt
  have hgrad_diff : ∀ z : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ (gradient L) z := fun z ↦ by
    rw [show gradient L = id from funext fun w ↦ (gradHessian_half_norm_sq w).1]
    exact differentiableAt_id
  have hH_cont : ContinuousAt (gradHessian L) 0 := by
    rw [show gradHessian L = fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from
      funext fun w ↦ (gradHessian_half_norm_sq w).2]
    exact continuousAt_const
  exact ⟨hnd, normalConeOrthogonal_eq_top_of_mem_interior h0_int, hssoc,
    satisfiesSecondOrderGrowthOn_of_ssoc (Eventually.of_forall hL_diff)
      (Eventually.of_forall hgrad_diff) hH_cont hnd ⟨1, one_pos, hssoc⟩,
    exists_ball_unique_criticalPoint_of_ssoc (hgrad_diff 0) hnd ⟨1, one_pos, hssoc⟩⟩

/-- Positive boundary-edge witness on `unitBox = [0, 1]²`: at `xStar = (0, 1 / 2)` with
`g = (1, 0)`, `IsNonDegenerateCriticalPoint unitBox g xStar` holds via product splitting, while
`normalConeOrthogonal unitBox xStar` is a nontrivial proper subspace (`(0, 1)` belongs to it and
`(1, 0)` does not). -/
theorem unitBox_edge_nonDegenerate_witness :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 2]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
    IsNonDegenerateCriticalPoint unitBox g xStar ∧
      e1 ∈ normalConeOrthogonal unitBox xStar ∧ e0 ∉ normalConeOrthogonal unitBox xStar := by
  intro xStar g e0 e1
  have h0_nd : IsNonDegenerateCriticalPoint (Set.Icc (0 : ℝ) 1) (1 : ℝ) 0 := by
    rw [isNonDegenerateCriticalPoint_iff, normalCone_Icc_zero_one_at_zero,
      intrinsicInterior_Iic_zero]
    exact ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hhalf_int : (1 / 2 : ℝ) ∈ interior (Set.Icc (0 : ℝ) 1) := by
    rw [interior_Icc]; constructor <;> norm_num
  have hnd : IsNonDegenerateCriticalPoint unitBox g xStar := by
    rw [unitBox_def, isNonDegenerateCriticalPoint_productSet_iff]
    intro k; fin_cases k
    · simpa [g, xStar] using h0_nd
    · simpa [g, xStar] using
        (isNonDegenerateCriticalPoint_iff_eq_zero_of_mem_interior hhalf_int).mpr rfl
  have hx_mem : xStar ∈ productSet (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := fun k ↦ by
    fin_cases k <;> norm_num [xStar]
  have he1 : e1 ∈ normalConeOrthogonal unitBox xStar := by
    rw [unitBox_def, mem_normalConeOrthogonal_productSet_iff hx_mem]
    intro k; fin_cases k
    · simp [e1, xStar]
    · change (1 : ℝ) ∈ normalConeOrthogonal (Set.Icc (0 : ℝ) 1) (1 / 2)
      rw [normalConeOrthogonal_eq_top_of_mem_interior hhalf_int]; trivial
  have he0 : e0 ∉ normalConeOrthogonal unitBox xStar := by
    rw [unitBox_def, mem_normalConeOrthogonal_productSet_iff hx_mem]; intro h
    have hneg1 : (-1 : ℝ) ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 := by
      rw [normalCone_Icc_zero_one_at_zero]; norm_num
    have hzero := mem_normalConeOrthogonal_iff.mp (h 0) (-1) hneg1
    norm_num [e0, RCLike.inner_apply] at hzero
  exact ⟨hnd, he1, he0⟩

/-- Negative SSOC and quadratic-growth witness on `ℝ`: `L t = -(1 / 2) * t ^ 2` on `[-1, 1]` at
`0` is a non-degenerate critical point, yet fails SSOC for every `κ > 0` and fails
`SatisfiesSecondOrderGrowthOn`. -/
theorem negHalfSq_fails_ssoc_and_growth_witness :
    let L : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * t ^ 2
    IsNonDegenerateCriticalPoint (Set.Icc (-1 : ℝ) 1) (∇ L 0) 0 ∧
      (∀ κ > 0, ∃ v ∈ normalConeOrthogonal (Set.Icc (-1 : ℝ) 1) 0,
        ⟪v, gradHessian L 0 v⟫_ℝ < κ * ‖v‖ ^ 2) ∧
      ¬ SatisfiesSecondOrderGrowthOn (Set.Icc (-1 : ℝ) 1) L 0 := by
  intro L
  have hgrad : ∀ t : ℝ, ∇ L t = -t := fun t ↦
    ((by convert (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)) using 1; ring :
      HasDerivAt L (-t) t).hasGradientAt').gradient
  have hhess0 : gradHessian L 0 = -ContinuousLinearMap.id ℝ ℝ :=
    gradHessian_eq_of_hasFDerivAt (by
      rw [show gradient L = fun t : ℝ ↦ -t from funext hgrad]; exact (hasFDerivAt_id (0 : ℝ)).neg)
  have h0_int : (0 : ℝ) ∈ interior (Set.Icc (-1 : ℝ) 1) := by rw [interior_Icc]; norm_num
  have hnd : IsNonDegenerateCriticalPoint (Set.Icc (-1 : ℝ) 1) (∇ L 0) 0 := by
    rw [isNonDegenerateCriticalPoint_iff_eq_zero_of_mem_interior h0_int, hgrad 0, neg_zero]
  have hfail_ssoc : ∀ κ > 0, ∃ v ∈ normalConeOrthogonal (Set.Icc (-1 : ℝ) 1) 0,
      ⟪v, gradHessian L 0 v⟫_ℝ < κ * ‖v‖ ^ 2 := fun κ hκ ↦
    ⟨1, by rw [normalConeOrthogonal_eq_top_of_mem_interior h0_int]; trivial,
      by rw [hhess0]; simp; linarith⟩
  have hfail_growth : ¬ SatisfiesSecondOrderGrowthOn (Set.Icc (-1 : ℝ) 1) L 0 := by
    rintro ⟨r, hr, c, hc, hgrow⟩
    let y : ℝ := min r 1; have hy_pos : 0 < y := lt_min hr one_pos
    have hle := hgrow y ⟨by linarith, min_le_right r 1⟩
      (by rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos]; exact min_le_left r 1)
    simp only [L, sub_zero, zero_pow two_ne_zero, mul_zero, zero_add, Real.norm_eq_abs,
      sq_abs] at hle
    nlinarith [sq_pos_of_pos hy_pos]
  exact ⟨hnd, hfail_ssoc, hfail_growth⟩

/-- Degeneracy witness on `ℝ`: `L t = (1 / 2) * t ^ 2` on `[0, 1]` at `0` is a critical point
(`-∇ L 0 ∈ normalCone [0, 1] 0`) that is **degenerate** (`0 ∉ intrinsicInterior (Iic 0)`), yet
still satisfies `SatisfiesSecondOrderGrowthOn`. -/
theorem halfSq_unitInterval_degenerate_witness :
    let L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2;
    (-∇ L 0) ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 ∧
      ¬ IsNonDegenerateCriticalPoint (Set.Icc (0 : ℝ) 1) (∇ L 0) 0 ∧
      SatisfiesSecondOrderGrowthOn (Set.Icc (0 : ℝ) 1) L 0 := by
  intro L
  have hgrad0 : ∇ L 0 = 0 := by
    simpa [L, Real.norm_eq_abs, sq_abs] using (gradHessian_half_norm_sq (0 : ℝ)).1
  have hcrit : -∇ L 0 ∈ normalCone (Set.Icc (0 : ℝ) 1) 0 := by
    rw [hgrad0, neg_zero]; exact zero_mem_normalCone ⟨le_rfl, zero_le_one⟩
  have hdeg : ¬ IsNonDegenerateCriticalPoint (Set.Icc (0 : ℝ) 1) (∇ L 0) 0 := by
    rw [isNonDegenerateCriticalPoint_iff, hgrad0, neg_zero, normalCone_Icc_zero_one_at_zero,
      intrinsicInterior_Iic_zero]
    simp
  exact ⟨hcrit, hdeg, ⟨1, one_pos, 1 / 2, by norm_num, fun y _ _ ↦ by
    simp only [L, sub_zero, zero_pow two_ne_zero, mul_zero, zero_add, Real.norm_eq_abs,
      sq_abs, le_refl]⟩⟩
end Witnesses
end Optimization
