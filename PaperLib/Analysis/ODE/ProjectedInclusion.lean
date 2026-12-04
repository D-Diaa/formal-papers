module

public import PaperLib.Analysis.ODE.KushnerClarkInclusion
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Projected Conservative-Field Differential Inclusions and Stochastic Hybrid Iterations

Projected conservative-field differential inclusions and convergence of projected stochastic hybrid
iterations with Kushner–Clark tail-window noise and filtered martingale-difference perturbations
on finite-dimensional Hilbert spaces:

1. **Projected conservative-field differential inclusions** (`ODE.projectedConservativeInclusion`,
   `ODE.projectedCriticalSet`, `ODE.isMarchaudMap_projectedConservativeInclusion`,
   `ODE.isClosed_projectedCriticalSet`, `ODE.nonempty_projectedCriticalSet_of_compact`,
   `ODE.isDiffInclusionLyapunovOn_projectedConservativeInclusion`): metric-projection regularization
   of $(F(\theta) + N_\Theta(\theta)) \cap \overline{B}(0, 2M)$ onto a closed convex domain
   $\Theta$, Marchaud regularity, closedness and compactness-attained nonemptiness of projected
   critical points, and Lyapunov descent along viable trajectories.
2. **Projected stochastic hybrid iterations** (`ODE.projected_stochastic_step_decomposition`,
   `ODE.tendsto_infDist_zero_projectedCriticalSet_of_stochastic`,
   `ODE.ae_tendsto_infDist_zero_projectedCriticalSet_of_martingale`): normal-cone decomposition of
   metric-projection steps, deterministic Kushner–Clark convergence to `ODE.projectedCriticalSet`,
   and almost-sure convergence for filtered $L^2$-bounded martingale-difference perturbations.
3. **Non-vacuity and sharpness witnesses** (`ODE.projectedCriticalSet_closedBall_singleton`,
   `ODE.exists_projected_stochastic_not_tendsto_of_not_isKushnerClarkNoise`,
   `ODE.exists_martingale_ae_tendsto_and_null_not_tendsto`): explicit planar Euclidean unit-disk
   witnesses and measure-zero / deterministic-bias sharpness counterexamples.

## Main declarations

- `ODE.projectedConservativeInclusion`, `ODE.projectedCriticalSet`,
  `ODE.isMarchaudMap_projectedConservativeInclusion`, `ODE.isClosed_projectedCriticalSet`,
  `ODE.nonempty_projectedCriticalSet_of_compact`,
  `ODE.isDiffInclusionLyapunovOn_projectedConservativeInclusion`: projected conservative-field
  Marchaud inclusion, critical set, and Lyapunov structure.
- `ODE.projected_stochastic_step_decomposition`,
  `ODE.tendsto_infDist_zero_projectedCriticalSet_of_stochastic`,
  `ODE.ae_tendsto_infDist_zero_projectedCriticalSet_of_martingale`: projected stochastic hybrid
  iteration decomposition and deterministic / almost-sure convergence.
- `ODE.projectedCriticalSet_closedBall_singleton`,
  `ODE.exists_projected_stochastic_not_tendsto_of_not_isKushnerClarkNoise`,
  `ODE.exists_martingale_ae_tendsto_and_null_not_tendsto`: planar unit-disk non-vacuity and
  sharpness counterexamples.
-/

public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## Projected Conservative-Field Differential Inclusions -/

section ProjectedInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projected conservative-field inclusion map
`H_Θ(θ) = (F(π_Θ(θ)) + N_Θ(π_Θ(θ))) ∩ closedBall 0 (2 * M)`, extending `(F(θ) + N_Θ(θ)) ∩
closedBall 0 (2 * M)` globally via `Metric.nearestPointProj Θ`. -/
@[expose]
noncomputable def projectedConservativeInclusion (F : H → Set H) (Θ : Set H) (M : ℝ)
    (θ : H) : Set H :=
  (F (Metric.nearestPointProj Θ θ) +
    VariationalAnalysis.convexNormalCone Θ (Metric.nearestPointProj Θ θ)) ∩
    Metric.closedBall 0 (2 * M)

/-- Definitional unfolding of `ODE.projectedConservativeInclusion`. -/
theorem projectedConservativeInclusion_def (F : H → Set H) (Θ : Set H) (M : ℝ) (θ : H) :
    projectedConservativeInclusion F Θ M θ =
      (F (Metric.nearestPointProj Θ θ) +
        VariationalAnalysis.convexNormalCone Θ (Metric.nearestPointProj Θ θ)) ∩
        Metric.closedBall 0 (2 * M) :=
  rfl

/-- On points `θ ∈ Θ`, `ODE.projectedConservativeInclusion` coincides with
`(F θ + VariationalAnalysis.convexNormalCone Θ θ) ∩ Metric.closedBall 0 (2 * M)`. -/
theorem projectedConservativeInclusion_of_mem (F : H → Set H) {Θ : Set H} (M : ℝ)
    {θ : H} (hθ : θ ∈ Θ) :
    projectedConservativeInclusion F Θ M θ =
      (F θ + VariationalAnalysis.convexNormalCone Θ θ) ∩ Metric.closedBall 0 (2 * M) := by
  rw [projectedConservativeInclusion_def, Metric.nearestPointProj_of_mem hθ]

/-- Projected critical set `{θ ∈ Θ | 0 ∈ F θ + VariationalAnalysis.convexNormalCone Θ θ}` of a
set-valued field `F` on a constraint set `Θ`. -/
@[expose]
def projectedCriticalSet (F : H → Set H) (Θ : Set H) : Set H :=
  {θ ∈ Θ | (0 : H) ∈ F θ + VariationalAnalysis.convexNormalCone Θ θ}

/-- Definitional unfolding of `ODE.projectedCriticalSet`. -/
theorem projectedCriticalSet_def (F : H → Set H) (Θ : Set H) :
    projectedCriticalSet F Θ =
      {θ ∈ Θ | (0 : H) ∈ F θ + VariationalAnalysis.convexNormalCone Θ θ} :=
  rfl

/-- Membership characterization for `ODE.projectedCriticalSet`. -/
@[simp, grind =]
theorem mem_projectedCriticalSet_iff {F : H → Set H} {Θ : Set H} {θ : H} :
    θ ∈ projectedCriticalSet F Θ ↔
      θ ∈ Θ ∧ (0 : H) ∈ F θ + VariationalAnalysis.convexNormalCone Θ θ :=
  Iff.rfl

variable [FiniteDimensional ℝ H]

/-- If `Θ` is nonempty, closed, and convex in a finite-dimensional Hilbert space `H`, `F` is a
Marchaud map bounded by `M ≥ 0` on `Θ`, then `ODE.projectedConservativeInclusion F Θ M` is a
Marchaud map on `H`. -/
theorem isMarchaudMap_projectedConservativeInclusion {F : H → Set H} (hF : IsMarchaudMap F)
    {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    {M : ℝ} (hM : 0 ≤ M) (hFM : ∀ θ ∈ Θ, ∀ d ∈ F θ, ‖d‖ ≤ M) :
    IsMarchaudMap (projectedConservativeInclusion F Θ M) := by
  have hunp : ∀ θ : H, θ ∈ Metric.unpSet Θ := fun θ ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hΘ_ne hΘ_closed hΘ_conv]; trivial
  have hproj_mem : ∀ θ : H, Metric.nearestPointProj Θ θ ∈ Θ := fun θ ↦
    Metric.nearestPointProj_mem_of_mem_unpSet (hunp θ)
  have hproj_cont : Continuous (Metric.nearestPointProj Θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      Metric.continuousAt_nearestPointProj hΘ_ne hΘ_closed (hunp θ)
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_, ?_, fun θ ↦ ?_⟩
  · obtain ⟨d, hd⟩ := hF.nonempty (Metric.nearestPointProj Θ θ)
    refine ⟨d, ?_, ?_⟩
    · simpa only [add_zero] using
        Set.add_mem_add hd (VariationalAnalysis.zero_mem_convexNormalCone (hproj_mem θ))
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hFM _ (hproj_mem θ) d hd).trans (by linarith)
  · exact ((hF.convex _).add (VariationalAnalysis.convex_convexNormalCone Θ _)).inter
      (convex_closedBall 0 (2 * M))
  · rw [hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro p ⟨θ, v⟩ hp hlim
    have hθ_lim : Tendsto (fun n ↦ (p n).1) atTop (𝓝 θ) := continuous_fst.tendsto _ |>.comp hlim
    have hv_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 v) := continuous_snd.tendsto _ |>.comp hlim
    let x : ℕ → H := fun n ↦ Metric.nearestPointProj Θ (p n).1
    have hx_lim : Tendsto x atTop (𝓝 (Metric.nearestPointProj Θ θ)) :=
      hproj_cont.continuousAt.tendsto.comp hθ_lim
    have hmem_n : ∀ n, (p n).2 ∈
        (F (x n) + VariationalAnalysis.convexNormalCone Θ (x n)) ∩
          Metric.closedBall 0 (2 * M) := fun n ↦ hp n
    choose d hd w hw hdw using fun n ↦ Set.mem_add.mp (hmem_n n).1
    have hw_ball : ∀ n, w n ∈ Metric.closedBall (0 : H) (3 * M) := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hvn : ‖(p n).2‖ ≤ 2 * M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hmem_n n).2
      have hdn : ‖d n‖ ≤ M := hFM (x n) (hproj_mem _) (d n) (hd n)
      have hwn : w n = (p n).2 - d n := eq_sub_of_add_eq' (hdw n)
      rw [hwn]; linarith [norm_sub_le (p n).2 (d n)]
    obtain ⟨w₀, _, φ, hφ_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : H) (3 * M)).tendsto_subseq hw_ball
    have hd_lim : Tendsto (fun n ↦ d (φ n)) atTop (𝓝 (v - w₀)) := by
      have heq : (fun n ↦ d (φ n)) = fun n ↦ (p (φ n)).2 - w (φ n) := funext fun n ↦
        eq_sub_of_add_eq (hdw (φ n))
      rw [heq]; exact (hv_lim.comp hφ_mono.tendsto_atTop).sub hw_lim
    have hd₀ : v - w₀ ∈ F (Metric.nearestPointProj Θ θ) :=
      hF.hasClosedGraph.mem_of_tendsto (hx_lim.comp hφ_mono.tendsto_atTop) hd_lim
        fun n ↦ hd (φ n)
    have hw₀ : w₀ ∈ VariationalAnalysis.convexNormalCone Θ (Metric.nearestPointProj Θ θ) :=
      VariationalAnalysis.convexNormalCone_closed_graph hΘ_closed
        (hx_lim.comp hφ_mono.tendsto_atTop) hw_lim (Eventually.of_forall fun n ↦ hw (φ n))
    have hv_ball : v ∈ Metric.closedBall (0 : H) (2 * M) :=
      isClosed_closedBall.mem_of_tendsto hv_lim (Eventually.of_forall fun n ↦ (hmem_n n).2)
    refine ⟨?_, hv_ball⟩
    rw [show v = (v - w₀) + w₀ by abel]
    exact Set.add_mem_add hd₀ hw₀
  · refine ⟨Set.univ, Filter.univ_mem, 2 * M, fun _ _ v hv ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv.2

/-- If `Θ` is closed and `F` is a Marchaud map on a finite-dimensional Hilbert space `H`, then
`ODE.projectedCriticalSet F Θ` is closed. -/
theorem isClosed_projectedCriticalSet {F : H → Set H} {Θ : Set H}
    (hΘ_closed : IsClosed Θ) (hF : IsMarchaudMap F) :
    IsClosed (projectedCriticalSet F Θ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro θs θ hmem hlim
  have hθ : θ ∈ Θ := hΘ_closed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hmem n).1)
  choose d hd w hw hdw using fun n ↦ Set.mem_add.mp (hmem n).2
  have hweq : ∀ n, w n = -d n := fun n ↦ eq_neg_of_add_eq_zero_right (hdw n)
  obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded θ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hU)
  have hd_ball : ∀ n, d (N + n) ∈ Metric.closedBall (0 : H) M := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hM (θs (N + n)) (hN (N + n) (Nat.le_add_right N n)) (d (N + n)) (hd (N + n))
  obtain ⟨d₀, _, φ, hφ_mono, hd_lim⟩ :=
    (isCompact_closedBall (0 : H) M).tendsto_subseq hd_ball
  have hθ_shift : Tendsto (fun n ↦ θs (N + φ n)) atTop (𝓝 θ) := by
    have h2 : Tendsto (fun n ↦ φ n + N) atTop atTop :=
      (tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop
    have hshift : Tendsto (fun n ↦ N + φ n) atTop atTop := by
      simpa only [Nat.add_comm] using h2
    exact hlim.comp hshift
  have hd₀ : d₀ ∈ F θ :=
    hF.hasClosedGraph.mem_of_tendsto hθ_shift hd_lim fun n ↦ hd (N + φ n)
  have hw_lim : Tendsto (fun n ↦ w (N + φ n)) atTop (𝓝 (-d₀)) := by
    simp_rw [hweq]; exact hd_lim.neg
  have hw₀ : -d₀ ∈ VariationalAnalysis.convexNormalCone Θ θ :=
    VariationalAnalysis.convexNormalCone_closed_graph hΘ_closed hθ_shift hw_lim
      (Eventually.of_forall fun n ↦ hw (N + φ n))
  refine ⟨hθ, ?_⟩
  rw [show (0 : H) = d₀ + (-d₀) by abel]
  exact Set.add_mem_add hd₀ hw₀

/-- **Existence of projected critical points on compact convex sets**: if `Θ` is nonempty, compact,
and convex in a finite-dimensional Hilbert space `H`, and `F` is a Marchaud conservative field for a
continuous function `Ψ`, then `ODE.projectedCriticalSet F Θ` is nonempty (attained at any global
minimizer of `Ψ` on `Θ`). -/
theorem nonempty_projectedCriticalSet_of_compact {F : H → Set H} (hF : IsMarchaudMap F)
    {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    {Ψ : H → ℝ} (hΨ_cons : IsConservativeField Ψ F) (hΨ_cont : Continuous Ψ) :
    (projectedCriticalSet F Θ).Nonempty := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := hΘ_comp.exists_isMinOn hΘ_ne hΨ_cont.continuousOn
  refine ⟨θ₀, hθ₀, ?_⟩
  by_contra hnotMem
  set N : Set H := VariationalAnalysis.convexNormalCone Θ θ₀
  set C : Set H := F θ₀ + N
  have hC_conv : Convex ℝ C :=
    (hF.convex θ₀).add (VariationalAnalysis.convex_convexNormalCone Θ θ₀)
  have hC_closed : IsClosed C := by
    rw [← isSeqClosed_iff_isClosed]
    intro zs z hzs hzlim
    choose d hd w hw hdw using fun n ↦ Set.mem_add.mp (hzs n)
    obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded θ₀
    have hd_ball : ∀ n, d n ∈ Metric.closedBall (0 : H) M := fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hM θ₀ (mem_of_mem_nhds hU) (d n) (hd n)
    obtain ⟨d₀, _, φ, hφ_mono, hd_lim⟩ :=
      (isCompact_closedBall (0 : H) M).tendsto_subseq hd_ball
    have hd₀ : d₀ ∈ F θ₀ := (hF.isClosed_apply θ₀).mem_of_tendsto hd_lim
      (Eventually.of_forall fun n ↦ hd (φ n))
    have hw_lim : Tendsto (fun n ↦ w (φ n)) atTop (𝓝 (z - d₀)) := by
      have heq : (fun n ↦ w (φ n)) = fun n ↦ zs (φ n) - d (φ n) := funext fun n ↦
        eq_sub_of_add_eq' (hdw (φ n))
      rw [heq]; exact (hzlim.comp hφ_mono.tendsto_atTop).sub hd_lim
    have hw₀ : z - d₀ ∈ N :=
      (VariationalAnalysis.isClosed_convexNormalCone Θ θ₀).mem_of_tendsto hw_lim
        (Eventually.of_forall fun n ↦ hw (φ n))
    rw [show z = d₀ + (z - d₀) by abel]
    exact Set.add_mem_add hd₀ hw₀
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hC_conv hC_closed hnotMem
  let v : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ x : H, L x = ⟪x, v⟫_ℝ := fun x ↦ by
    dsimp only [v]
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      LinearIsometryEquiv.apply_symm_apply]
  have hu_neg : u < 0 := by simpa [map_zero] using hu_lt
  have hv_inner_C : ∀ d ∈ F θ₀, ∀ w ∈ N, ⟪d + w, v⟫_ℝ < u := fun d hd w hw ↦ by
    rw [← hL_eq]; exact hL_lt (d + w) (Set.add_mem_add hd hw)
  obtain ⟨d₀, hd₀⟩ := hF.nonempty θ₀
  have hv_polar : ∀ w ∈ N, ⟪w, v⟫_ℝ ≤ 0 := fun w hw ↦ by
    by_contra hpos; push Not at hpos
    obtain ⟨c, hc⟩ := exists_nat_gt (-⟪d₀, v⟫_ℝ / ⟪w, v⟫_ℝ)
    have hmul : -⟪d₀, v⟫_ℝ < (c : ℝ) * ⟪w, v⟫_ℝ := (div_lt_iff₀ hpos).mp hc
    have hmem : (c : ℝ) • w ∈ N :=
      VariationalAnalysis.smul_mem_convexNormalCone (Nat.cast_nonneg c) hw
    have hlt := hv_inner_C d₀ hd₀ ((c : ℝ) • w) hmem
    rw [inner_add_left, real_inner_smul_left] at hlt
    linarith
  let K_cone : Set H := {x : H | ∃ c : ℝ, 0 ≤ c ∧ ∃ y ∈ Θ, x = c • (y - θ₀)}
  let K_tan : Set H := closure K_cone
  have hK_cone_conv : Convex ℝ K_cone := by
    rintro x₁ ⟨c₁, hc₁, y₁, hy₁, rfl⟩ x₂ ⟨c₂, hc₂, y₂, hy₂, rfl⟩ a b ha hb hab
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hc₁) (mul_nonneg hb hc₂)) with h0 | hpos
    · refine ⟨0, le_rfl, θ₀, hθ₀, ?_⟩
      have h1 : a * c₁ = 0 := by nlinarith [mul_nonneg ha hc₁, mul_nonneg hb hc₂]
      have h2 : b * c₂ = 0 := by nlinarith [mul_nonneg ha hc₁, mul_nonneg hb hc₂]
      simp [smul_smul, h1, h2]
    · set c := a * c₁ + b * c₂
      have hc_ne : c ≠ 0 := hpos.ne'
      refine ⟨c, hpos.le, ((a * c₁) / c) • y₁ + ((b * c₂) / c) • y₂,
        hΘ_conv hy₁ hy₂ (div_nonneg (mul_nonneg ha hc₁) hpos.le)
          (div_nonneg (mul_nonneg hb hc₂) hpos.le) (by
            rw [← add_div]; exact div_self hc_ne), ?_⟩
      have hθ_eq : θ₀ = ((a * c₁) / c) • θ₀ + ((b * c₂) / c) • θ₀ := by
        rw [← add_smul, ← add_div, div_self hc_ne, one_smul]
      calc a • (c₁ • (y₁ - θ₀)) + b • (c₂ • (y₂ - θ₀))
          = (a * c₁) • (y₁ - θ₀) + (b * c₂) • (y₂ - θ₀) := by rw [smul_smul, smul_smul]
        _ = (c * ((a * c₁) / c)) • (y₁ - θ₀) + (c * ((b * c₂) / c)) • (y₂ - θ₀) := by
            rw [mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne]
        _ = c • (((a * c₁) / c) • (y₁ - θ₀) + ((b * c₂) / c) • (y₂ - θ₀)) := by
            rw [← smul_smul, ← smul_smul, ← smul_add]
        _ = c • (((a * c₁) / c) • y₁ + ((b * c₂) / c) • y₂ - θ₀) := by
            congr 1
            conv_rhs => rw [hθ_eq]
            simp only [smul_sub]
            abel
  have hK_tan_ne : K_tan.Nonempty :=
    ⟨0, subset_closure ⟨0, le_rfl, θ₀, hθ₀, by simp⟩⟩
  have hK_tan_conv : Convex ℝ K_tan := hK_cone_conv.closure
  let p : H := Metric.nearestPointProj K_tan v
  have hp_mem : p ∈ K_tan := by
    have hunp : v ∈ Metric.unpSet K_tan := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hK_tan_ne isClosed_closure hK_tan_conv]; trivial
    exact Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hp_cone : ∀ {x : H}, x ∈ K_tan → ∀ {r : ℝ}, 0 ≤ r → r • x ∈ K_tan := by
    intro x hx r hr
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simpa using subset_closure (s := K_cone) ⟨0, le_rfl, θ₀, hθ₀, by simp⟩
    · have hcont : Continuous (fun z : H ↦ r • z) := continuous_const.smul continuous_id
      have himg : (fun z : H ↦ r • z) '' K_cone ⊆ K_cone := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := hz
        obtain ⟨c, hc, y, hy, rfl⟩ := hw
        exact ⟨r * c, mul_nonneg hr_pos.le hc, y, hy, by dsimp only; rw [smul_smul]⟩
      dsimp only [K_tan] at hx ⊢
      exact (image_closure_subset_closure_image hcont).trans (closure_mono himg)
        (Set.mem_image_of_mem _ hx)
  have hvp_N : v - p ∈ N := by
    have hnorm := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hK_tan_ne isClosed_closure hK_tan_conv v
    refine ⟨hθ₀, fun y hy ↦ ?_⟩
    have hy_tan : y - θ₀ ∈ K_tan := subset_closure ⟨1, zero_le_one, y, hy, by simp⟩
    have hsum_tan : p + (y - θ₀) ∈ K_tan := by
      have hmid := hK_tan_conv hp_mem hy_tan (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have h2 := hp_cone hmid (by norm_num : (0 : ℝ) ≤ 2)
      rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        one_smul, one_smul] at h2
    simpa [p, add_sub_cancel_left] using hnorm.2 (p + (y - θ₀)) hsum_tan
  have hv_tan : v ∈ K_tan := by
    have hnorm := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hK_tan_ne isClosed_closure hK_tan_conv v
    have h0_le : 0 ≤ ⟪v - p, p⟫_ℝ := by
      have h1 := hnorm.2 0 (subset_closure ⟨0, le_rfl, θ₀, hθ₀, by simp⟩)
      rw [zero_sub, inner_neg_right] at h1; linarith
    have hp_le : ⟪v - p, p⟫_ℝ ≤ 0 := by
      have h1 := hnorm.2 ((2 : ℝ) • p) (hp_cone hp_mem (by norm_num))
      rw [two_smul, add_sub_cancel_left] at h1; exact h1
    have hpp : ⟪v - p, p⟫_ℝ = 0 := le_antisymm hp_le h0_le
    have hvv : ⟪v - p, v⟫_ℝ ≤ 0 := hv_polar (v - p) hvp_N
    have hnorm_sq : ‖v - p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right, hpp, sub_zero]; exact hvv
    have hvp_eq : v - p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v - p)])
    rwa [sub_eq_zero.mp hvp_eq]
  obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded θ₀
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hv_ball : v ∈ closure K_cone := hv_tan
  rw [Metric.mem_closure_iff] at hv_ball
  obtain ⟨z, hz_cone, hvz⟩ :=
    hv_ball ((-u) / (4 * (max M 0 + 1))) (div_pos (neg_pos.mpr hu_neg) (by positivity))
  obtain ⟨c, hc_nn, y, hyΘ, rfl⟩ := hz_cone
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
    · rw [zero_smul, dist_zero_right] at hvz
      have hd0_norm : ‖d₀‖ ≤ max M 0 :=
        (hM θ₀ (mem_of_mem_nhds hU) d₀ hd₀).trans (le_max_left _ _)
      have hdv_lt : ⟪d₀, v⟫_ℝ < u := by
        simpa using hv_inner_C d₀ hd₀ 0 (VariationalAnalysis.zero_mem_convexNormalCone hθ₀)
      have hcs : -⟪d₀, v⟫_ℝ ≤ ‖d₀‖ * ‖v‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm (-d₀) v).trans_eq (by rw [norm_neg])
      have h1 : -u < (max M 0 + 1) * ‖v‖ := by
        have : ‖d₀‖ * ‖v‖ ≤ (max M 0 + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
        linarith
      have hpos_m : (0 : ℝ) < max M 0 + 1 := by positivity
      have h2 : (-u) / (max M 0 + 1) < ‖v‖ := (div_lt_iff₀' hpos_m).mpr h1
      have h3 : (-u) / (4 * (max M 0 + 1)) ≤ (-u) / (max M 0 + 1) :=
        div_le_div_of_nonneg_left (by linarith) hpos_m (by linarith)
      linarith
    · exact hc_pos
  set z : H := c • (y - θ₀)
  have hdz_lt : ∀ d ∈ F θ₀, ⟪d, z⟫_ℝ ≤ (3 / 4) * u := fun d hd ↦ by
    have hdv_lt : ⟪d, v⟫_ℝ < u := by
      simpa using hv_inner_C d hd 0 (VariationalAnalysis.zero_mem_convexNormalCone hθ₀)
    have hd_norm : ‖d‖ ≤ max M 0 := (hM θ₀ (mem_of_mem_nhds hU) d hd).trans (le_max_left _ _)
    have hdiff : ⟪d, z - v⟫_ℝ < (-u) / 4 := by
      have hcs := real_inner_le_norm d (z - v)
      rw [← dist_eq_norm, dist_comm] at hcs
      have hpos_m : (0 : ℝ) < max M 0 + 1 := by positivity
      calc ⟪d, z - v⟫_ℝ ≤ ‖d‖ * dist v z := hcs
        _ ≤ (max M 0 + 1) * dist v z :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (max M 0 + 1) * ((-u) / (4 * (max M 0 + 1))) :=
            mul_lt_mul_of_pos_left hvz hpos_m
        _ = (-u) / 4 := by field_simp [hpos_m.ne']
    have hsplit : ⟪d, z⟫_ℝ = ⟪d, v⟫_ℝ + ⟪d, z - v⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
    linarith
  have hε₂ : 0 < (-u) / (4 * (‖z‖ + 1)) := div_pos (neg_pos.mpr hu_neg) (by positivity)
  obtain ⟨δ, hδ_pos, hsub_thick⟩ := hF.exists_delta_subset_thickening θ₀ hε₂
  have hdx_lt : ∀ x : H, dist x θ₀ < δ → ∀ d ∈ F x, ⟪d, z⟫_ℝ ≤ u / 2 := fun x hx d hd ↦ by
    obtain ⟨d₁, hd₁, hdd₁⟩ := Metric.mem_thickening_iff.mp (hsub_thick x hx hd)
    have h1 := hdz_lt d₁ hd₁
    have hpos_z : (0 : ℝ) < ‖z‖ + 1 := by positivity
    have h2 : ⟪d - d₁, z⟫_ℝ < (-u) / 4 := by
      have hcs := real_inner_le_norm (d - d₁) z
      rw [← dist_eq_norm] at hcs
      calc ⟪d - d₁, z⟫_ℝ ≤ dist d d₁ * ‖z‖ := hcs
        _ ≤ dist d d₁ * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ < ((-u) / (4 * (‖z‖ + 1))) * (‖z‖ + 1) := mul_lt_mul_of_pos_right hdd₁ hpos_z
        _ = (-u) / 4 := by field_simp [hpos_z.ne']
    have hsplit : ⟪d, z⟫_ℝ = ⟪d₁, z⟫_ℝ + ⟪d - d₁, z⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
    linarith
  let T : ℝ := min 1 ((δ / 2) / (‖y - θ₀‖ + 1))
  have hT_pos : 0 < T := lt_min zero_lt_one (by positivity)
  have hT_le1 : T ≤ 1 := min_le_left _ _
  let γ : ℝ → H := fun t ↦ θ₀ + t • (y - θ₀)
  have hγ_rep : ∀ t ∈ Set.Icc 0 T, γ t = γ 0 + ∫ _ in (0 : ℝ)..t, (y - θ₀) := fun t _ ↦ by
    dsimp only [γ]; rw [zero_smul, add_zero, intervalIntegral.integral_const, sub_zero]
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hΨ_cons T hT_pos γ (fun _ ↦ y - θ₀)
    ⟨‖y - θ₀‖, Eventually.of_forall fun _ ↦ le_rfl⟩ intervalIntegrable_const hγ_rep
  have hg_bound : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), g s ≤ c⁻¹ * (u / 2) := by
    filter_upwards [hg_ae, ae_restrict_mem measurableSet_Icc] with s hs hsmem
    obtain ⟨ds, hds⟩ := hF.nonempty (γ s)
    have hdist_s : dist (γ s) θ₀ < δ := by
      dsimp only [γ]; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsmem.1]
      have hpos_y : (0 : ℝ) < ‖y - θ₀‖ + 1 := by positivity
      calc s * ‖y - θ₀‖ ≤ T * (‖y - θ₀‖ + 1) :=
            mul_le_mul hsmem.2 (by linarith) (norm_nonneg _) hT_pos.le
        _ ≤ ((δ / 2) / (‖y - θ₀‖ + 1)) * (‖y - θ₀‖ + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos_y.le
        _ = δ / 2 := by field_simp [hpos_y.ne']
        _ < δ := half_lt_self hδ_pos
    have hds_z := hdx_lt (γ s) hdist_s ds hds
    have hy_eq : y - θ₀ = c⁻¹ • z := by dsimp only [z]; rw [inv_smul_smul₀ hc_pos.ne']
    rw [hs ds hds, hy_eq, inner_smul_right]
    exact mul_le_mul_of_nonneg_left hds_z (inv_nonneg.mpr hc_pos.le)
  have hint_le : ∫ s in (0 : ℝ)..T, g s ≤ T * (c⁻¹ * (u / 2)) := by
    rw [intervalIntegral.integral_of_le hT_pos.le]
    have hg_Ioc : IntegrableOn g (Set.Ioc 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le).mp hg_int
    have hconst_Ioc : IntegrableOn (fun _ : ℝ ↦ c⁻¹ * (u / 2)) (Set.Ioc 0 T) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle_Ioc : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), g s ≤ c⁻¹ * (u / 2) :=
      ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hg_bound
    have hint := MeasureTheory.integral_mono_ae hg_Ioc hconst_Ioc hle_Ioc
    simpa [MeasureTheory.integral_const, Real.volume_real_Ioc_of_le hT_pos.le, smul_eq_mul] using
      hint
  have hΨ_T : Ψ (γ T) < Ψ θ₀ := by
    have h1 := hg_rep T ⟨hT_pos.le, le_rfl⟩
    have hγ0 : γ 0 = θ₀ := by simp [γ]
    rw [hγ0] at h1
    have hneg : T * (c⁻¹ * (u / 2)) < 0 :=
      mul_neg_of_pos_of_neg hT_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hc_pos) (by linarith))
    linarith
  have hγT_mem : γ T ∈ Θ := by
    dsimp only [γ]
    have hcomb : θ₀ + T • (y - θ₀) = (1 - T) • θ₀ + T • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hΘ_conv hθ₀ hyΘ (sub_nonneg.mpr hT_le1) hT_pos.le (sub_add_cancel 1 T)
  exact not_lt_of_ge (hmin hγT_mem) hΨ_T

omit [FiniteDimensional ℝ H] in
private lemma inner_eq_zero_of_mem_normalCone_of_hasDerivAt_Icc {S : Set H} {γ : ℝ → H} {v n : H}
    {T t : ℝ} (ht0 : 0 < t) (htT : t < T) (hS : ∀ s ∈ Set.Icc (0 : ℝ) T, γ s ∈ S)
    (hγ : HasDerivAt γ v t) (hn : ∀ y ∈ S, ⟪n, y - γ t⟫_ℝ ≤ 0) : ⟪n, v⟫_ℝ = 0 := by
  have hright : Tendsto (fun h : ℝ ↦ h⁻¹ • (γ (t + h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
    have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
          have hc : ContinuousAt (fun h : ℝ ↦ t + h) 0 :=
            ((continuous_const (X := ℝ) (y := t)).add continuous_id).continuousAt
          simpa using hc.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_gt (by linarith)
    exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, add_sub_cancel_left]
  have hleft : Tendsto (fun h : ℝ ↦ (-h)⁻¹ • (γ (t - h) - γ t)) (𝓝[>] 0) (𝓝 v) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hγ
    have h2 : Tendsto (fun h : ℝ ↦ t - h) (𝓝[>] 0) (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun h : ℝ ↦ t - h) (𝓝 0) (𝓝 t) := by
          have hc : ContinuousAt (fun h : ℝ ↦ t - h) 0 :=
            ((continuous_const (X := ℝ) (y := t)).sub continuous_id).continuousAt
          simpa using hc.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · exact eventually_of_mem self_mem_nhdsWithin fun h (hh : 0 < h) ↦ ne_of_lt (by linarith)
    exact (h1.comp h2).congr fun h ↦ by simp [slope, vsub_eq_sub, sub_sub_cancel_left]
  have hle : ⟪n, v⟫_ℝ ≤ 0 := by
    refine le_of_tendsto ((Continuous.inner (continuous_const (y := n)) continuous_id).continuousAt
      |>.tendsto.comp hright) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr htT)] with h ⟨hh0, hhT⟩
    dsimp only [Function.comp_apply, id_eq]; rw [inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh0.le)
      (hn _ (hS _ ⟨by linarith, by linarith⟩))
  have hge : 0 ≤ ⟪n, v⟫_ℝ := by
    refine ge_of_tendsto ((Continuous.inner (continuous_const (y := n)) continuous_id).continuousAt
      |>.tendsto.comp hleft) ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with h ⟨hh0, hht⟩
    dsimp only [Function.comp_apply, id_eq]; rw [inner_smul_right, inv_neg]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hh0.le))
      (hn _ (hS _ ⟨by linarith, by linarith [htT.le]⟩))
  exact le_antisymm hle hge

/-- **Lyapunov property of projected conservative-field inclusions**: for a Marchaud conservative
field `F` of a continuous function `Ψ` on a finite-dimensional Hilbert space `H` and a closed set
`Θ`, `Ψ` is a domain-restricted Lyapunov function for `ODE.projectedConservativeInclusion F Θ M`
on `Θ` relative to `ODE.projectedCriticalSet F Θ`. -/
theorem isDiffInclusionLyapunovOn_projectedConservativeInclusion
    {F : H → Set H} (hF : IsMarchaudMap F) {Θ : Set H} (hΘ_closed : IsClosed Θ)
    {Ψ : H → ℝ} (hΨ_cons : IsConservativeField Ψ F) (hΨ_cont : Continuous Ψ) (M : ℝ) :
    IsDiffInclusionLyapunovOn (projectedConservativeInclusion F Θ M) Θ
      (projectedCriticalSet F Θ) Ψ := by
  have hdescent : ∀ T > 0, ∀ γ : ℝ → H,
      IsDiffInclusionSolOn (projectedConservativeInclusion F Θ M) T γ →
      (∀ t ∈ Set.Icc 0 T, γ t ∈ Θ) →
      Ψ (γ T) ≤ Ψ (γ 0) ∧ (Ψ (γ T) = Ψ (γ 0) → γ 0 ∈ projectedCriticalSet F Θ) := by
    intro T hT γ ⟨v, hv_int, hrep, hae⟩ hΘ
    have hv_bdd : ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ C := by
      refine ⟨max 0 (2 * M), ?_⟩
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
      rw [projectedConservativeInclusion_of_mem F M (hΘ t htmem)] at ht
      have hnorm : ‖-v t‖ ≤ 2 * M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ht.2
      rw [norm_neg] at hnorm
      exact hnorm.trans (le_max_right _ _)
    obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hΨ_cons T hT γ v hv_bdd hv_int hrep
    have hae_deriv := IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), t ∈ Set.Ioo (0 : ℝ) T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [h0, hT'] with t ht0 htT htmem
      exact ⟨htmem.1.lt_of_ne (Ne.symm ht0), htmem.2.lt_of_ne htT⟩
    have hg_eq_neg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), g t = -‖v t‖ ^ 2 := by
      filter_upwards [hae, hg_ae, hae_deriv, hae_Ioo, ae_restrict_mem measurableSet_Icc]
        with t ht_incl ht_cons ht_deriv ht_Ioo ht_Icc
      rw [projectedConservativeInclusion_of_mem F M (hΘ t ht_Icc)] at ht_incl
      obtain ⟨d, hd, w, hw, hdw⟩ := Set.mem_add.mp ht_incl.1
      have hw_orth : ⟪w, v t⟫_ℝ = 0 :=
        inner_eq_zero_of_mem_normalCone_of_hasDerivAt_Icc ht_Ioo.1 ht_Ioo.2 hΘ ht_deriv hw.2
      have hd_eq : d = -v t - w := eq_sub_of_add_eq hdw
      rw [ht_cons d hd, hd_eq, inner_sub_left, inner_neg_left, hw_orth, sub_zero,
        real_inner_self_eq_norm_sq]
    have hg_nonpos : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), g t ≤ 0 :=
      hg_eq_neg.mono fun t ht ↦ by rw [ht]; exact neg_nonpos.mpr (sq_nonneg _)
    have hint_nonpos : ∫ s in (0 : ℝ)..T, g s ≤ 0 := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact MeasureTheory.integral_nonpos_of_ae
        (ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hg_nonpos)
    refine ⟨by linarith [hg_rep T ⟨hT.le, le_rfl⟩], fun heq ↦ ?_⟩
    have hint0 : ∫ s in (0 : ℝ)..T, g s = 0 := by linarith [hg_rep T ⟨hT.le, le_rfl⟩]
    have hneg_g_ae0 : (fun s ↦ -g s) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 := by
      refine (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp ?_
      · exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
          (hg_nonpos.mono fun _ h ↦ neg_nonneg.mpr h)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hg_int).neg
      · rw [MeasureTheory.integral_neg, ← intervalIntegral.integral_of_le hT.le, hint0, neg_zero]
    have hv_ae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) T)), v t = 0 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hg_eq_neg
      filter_upwards [h1, hneg_g_ae0] with t ht1 ht2
      dsimp only [Pi.zero_apply] at ht2
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hγ_const : ∀ t ∈ Set.Icc (0 : ℝ) T, γ t = γ 0 := fun t ht ↦ by
      rw [hrep t ht]
      have hv_t0 : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), v s = 0 :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hv_ae0
      have hint_v : ∫ s in (0 : ℝ)..t, v s = 0 := by
        rw [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_eq_zero_of_ae hv_t0]
      rw [hint_v, add_zero]
    have hae_Ioc := ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae
    have hne_bot : (ae (volume.restrict (Set.Ioc (0 : ℝ) T))).NeBot :=
      MeasureTheory.ae_neBot.mpr (by
        intro h
        have h0 : volume (Set.Ioc (0 : ℝ) T) = 0 := by
          have h1 : (volume.restrict (Set.Ioc (0 : ℝ) T)) Set.univ = 0 := by rw [h]; rfl
          rwa [Measure.restrict_apply_univ] at h1
        rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h0
        exact not_le_of_gt hT (by linarith))
    obtain ⟨t, ht_Ioc, hv_t0, ht_incl⟩ :=
      @Eventually.exists _ _ _ hne_bot
        (ae_restrict_mem measurableSet_Ioc |>.and (hv_ae0.and hae_Ioc))
    have hγ0_mem : γ 0 ∈ Θ := hΘ 0 ⟨le_rfl, hT.le⟩
    rw [hγ_const t (Set.Ioc_subset_Icc_self ht_Ioc), hv_t0, neg_zero,
      projectedConservativeInclusion_of_mem F M hγ0_mem] at ht_incl
    exact ⟨hγ0_mem, ht_incl.1⟩
  refine ⟨isClosed_projectedCriticalSet hΘ_closed hF, hΨ_cont.continuousOn,
    fun T hT γ hγ hΘ hnotA ↦ ?_, fun T hT γ hγ hΘ _ ↦ (hdescent T hT γ hγ hΘ).1⟩
  obtain ⟨hle, heq⟩ := hdescent T hT γ hγ hΘ
  exact lt_of_le_of_ne hle fun h ↦ hnotA (heq h)

end ProjectedInclusion

/-! ## Convergence of Projected Stochastic Hybrid Iterations -/

section ProjectedStochastic

private lemma tendsto_of_dist_tendsto_zero' {E : Type*} [PseudoMetricSpace E] {a b : ℕ → E} {L : E}
    (hb : Tendsto b atTop (𝓝 L)) (hdiff : Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hb hdiff ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hdiff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
  linarith [dist_triangle (a n) (b n) L, hN₁ n ((le_max_left _ _).trans hn)]

private lemma isKushnerClarkNoise_add {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {η : ℕ → ℝ} {ζ₁ ζ₂ : ℕ → E}
    (h₁ : IsKushnerClarkNoise η ζ₁) (h₂ : IsKushnerClarkNoise η ζ₂) :
    IsKushnerClarkNoise η (fun k ↦ ζ₁ k + ζ₂ k) := by
  rw [isKushnerClarkNoise_iff]
  intro T hT ε hε
  obtain ⟨N₁, hN₁⟩ := (isKushnerClarkNoise_iff.mp h₁) T hT (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := (isKushnerClarkNoise_iff.mp h₂) T hT (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn m hnm hmT ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Ico n m, η k • (ζ₁ k + ζ₂ k) =
      (∑ k ∈ Finset.Ico n m, η k • ζ₁ k) + ∑ k ∈ Finset.Ico n m, η k • ζ₂ k := by
    simp_rw [smul_add, Finset.sum_add_distrib]
  rw [hsum]
  linarith [norm_add_le (∑ k ∈ Finset.Ico n m, η k • ζ₁ k) (∑ k ∈ Finset.Ico n m, η k • ζ₂ k),
    hN₁ n ((le_max_left _ _).trans hn) m hnm hmT,
    hN₂ n ((le_max_right _ _).trans hn) m hnm hmT]

private lemma isKushnerClarkNoise_of_summable_mul_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {η : ℕ → ℝ} {b : ℕ → E}
    (hη_pos : ∀ k, 0 < η k) (hb : Summable (fun k ↦ η k * ‖b k‖)) :
    IsKushnerClarkNoise η b := by
  have hsum : Summable (fun k ↦ η k • b k) :=
    hb.of_norm_bounded fun k ↦ by rw [norm_smul, Real.norm_of_nonneg (hη_pos k).le]
  exact isKushnerClarkNoise_of_tendsto hsum.hasSum.tendsto_sum_nat

/-- **Normal-cone step decomposition for metric-projection updates**: for a nonempty closed
convex set `Θ` in a Hilbert space `H`, `θ ∈ Θ`, `0 < α`, and `u : H`, setting
`θ' := Metric.nearestPointProj Θ (θ - α • u)` and `w := α⁻¹ • ((θ - α • u) - θ')` yields
`θ' ∈ Θ`, `θ' = θ - α • (u + w)`, `w ∈ VariationalAnalysis.convexNormalCone Θ θ'`, and
`‖w‖ ≤ ‖u‖`. -/
theorem projected_stochastic_step_decomposition {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Θ : Set H}
    (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    {θ : H} (hθ : θ ∈ Θ) {α : ℝ} (hα : 0 < α) (u : H) :
    let θ' : H := Metric.nearestPointProj Θ (θ - α • u)
    let w : H := α⁻¹ • ((θ - α • u) - θ')
    θ' ∈ Θ ∧ θ' = θ - α • (u + w) ∧
      w ∈ VariationalAnalysis.convexNormalCone Θ θ' ∧ ‖w‖ ≤ ‖u‖ := by
  intro θ' w
  have hunp : θ - α • u ∈ Metric.unpSet Θ := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hΘ_ne hΘ_closed hΘ_conv]; trivial
  have hθ' : θ' ∈ Θ := Metric.nearestPointProj_mem_of_mem_unpSet hunp
  have hstep : θ' = θ - α • (u + w) := by
    dsimp only [w]; rw [smul_add, smul_inv_smul₀ hα.ne']; abel
  have hw : w ∈ VariationalAnalysis.convexNormalCone Θ θ' :=
    VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hα.le)
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hΘ_ne hΘ_closed hΘ_conv (θ - α • u))
  have hdist : dist (θ - α • u) θ' ≤ dist (θ - α • u) θ :=
    (Metric.mem_metricProjSet_iff.mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp)).2 θ hθ
  rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hα.le] at hdist
  have hwnorm : ‖w‖ ≤ ‖u‖ := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
    calc α⁻¹ * ‖(θ - α • u) - θ'‖ ≤ α⁻¹ * (α * ‖u‖) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hα.le)
      _ = ‖u‖ := by field_simp [hα.ne']
  exact ⟨hθ', hstep, hw, hwnorm⟩

/-- **Deterministic convergence of projected stochastic hybrid iterations**: for a nonempty compact
convex set `Θ` in a finite-dimensional Hilbert space `H`, a Marchaud conservative field `F` of a
continuous function `Ψ` with `(Ψ '' ODE.projectedCriticalSet F Θ).Finite`, projected updates
`θ (k + 1) = Metric.nearestPointProj Θ (θ k - α k • (v k + ζ k + b k))` with `θ 0 ∈ Θ`,
`v k ∈ F (θ k)`, `0 < α k`, `¬ Summable α`, `α k → 0`, `ProbabilityTheory.IsKushnerClarkNoise α ζ`,
`Summable (fun k ↦ α k * ‖b k‖)`, and uniformly bounded `v k + ζ k + b k`, the distance
`Metric.infDist (θ k) (ODE.projectedCriticalSet F Θ)` converges to `0`. -/
theorem tendsto_infDist_zero_projectedCriticalSet_of_stochastic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {F : H → Set H} (hF : IsMarchaudMap F)
    {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    {Ψ : H → ℝ} (hΨ_cons : IsConservativeField Ψ F) (hΨ_cont : Continuous Ψ)
    (hfin : (Ψ '' projectedCriticalSet F Θ).Finite)
    {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_div : ¬ Summable α)
    (hα_zero : Tendsto α atTop (𝓝 0))
    {θ v ζ b : ℕ → H} (hθ0 : θ 0 ∈ Θ)
    (hrec : ∀ k, θ (k + 1) = Metric.nearestPointProj Θ (θ k - α k • (v k + ζ k + b k)))
    (hv : ∀ k, v k ∈ F (θ k)) (hζ : IsKushnerClarkNoise α ζ)
    (hb : Summable (fun k ↦ α k * ‖b k‖))
    (hbdd : ∃ B : ℝ, ∀ k, ‖v k + ζ k + b k‖ ≤ B) :
    Tendsto (fun k ↦ Metric.infDist (θ k) (projectedCriticalSet F Θ)) atTop (𝓝 0) := by
  classical
  have hθ_mem : ∀ k, θ k ∈ Θ := fun k ↦ by
    induction k with
    | zero => exact hθ0
    | succ k ih =>
      rw [hrec k]
      exact (projected_stochastic_step_decomposition hΘ_ne hΘ_comp.isClosed hΘ_conv ih
        (hα_pos k) _).1
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨M_F, hM_F0, hM_F⟩ := hF.isLocallyBounded.exists_bound_on_isCompact hΘ_comp
  let M : ℝ := max M_F (max B 0)
  have hM_nn : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hFM : ∀ x ∈ Θ, ∀ d ∈ F x, ‖d‖ ≤ M := fun x hx d hd ↦
    (hM_F x hx d hd).trans (le_max_left _ _)
  let w : ℕ → H := fun k ↦ (α k)⁻¹ • ((θ k - α k • (v k + ζ k + b k)) - θ (k + 1))
  have hdecomp : ∀ k, θ (k + 1) = θ k - α k • ((v k + w k) + (ζ k + b k)) ∧
      w k ∈ VariationalAnalysis.convexNormalCone Θ (θ (k + 1)) ∧ ‖w k‖ ≤ M := fun k ↦ by
    have hd := projected_stochastic_step_decomposition hΘ_ne hΘ_comp.isClosed hΘ_conv
      (hθ_mem k) (hα_pos k) (v k + ζ k + b k)
    rw [← hrec k] at hd
    have h21 : θ (k + 1) = θ k - α k • ((v k + ζ k + b k) + w k) := hd.2.1
    refine ⟨?_, hd.2.2.1,
      hd.2.2.2.trans ((hB k).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
    rw [h21]; simp only [smul_add]; abel
  let H_Θ : H → Set H := projectedConservativeInclusion F Θ M
  have hH_marchaud : IsMarchaudMap H_Θ :=
    isMarchaudMap_projectedConservativeInclusion hF hΘ_ne hΘ_comp.isClosed hΘ_conv hM_nn hFM
  have hAne : (projectedCriticalSet F Θ).Nonempty :=
    nonempty_projectedCriticalSet_of_compact hF hΘ_ne hΘ_comp hΘ_conv hΨ_cons hΨ_cont
  have hΨ_lyap : IsDiffInclusionLyapunovOn H_Θ Θ (projectedCriticalSet F Θ) Ψ :=
    isDiffInclusionLyapunovOn_projectedConservativeInclusion hF hΘ_comp.isClosed hΨ_cons hΨ_cont M
  have hfin' : (Ψ '' (projectedCriticalSet F Θ ∩ Θ)).Finite :=
    hfin.subset (Set.image_mono Set.inter_subset_left)
  have hζb : IsKushnerClarkNoise α (fun k ↦ ζ k + b k) :=
    isKushnerClarkNoise_add hζ (isKushnerClarkNoise_of_summable_mul_norm hα_pos hb)
  have henlarge_ev : ∀ ε > (0 : ℝ),
      ∀ᶠ k in atTop, v k + w k ∈ setValuedEnlargement H_Θ ε (θ k) := by
    intro ε hε
    by_contra hno; rw [Filter.not_eventually] at hno
    obtain ⟨φ, hφ_mono, hbad⟩ := Filter.extraction_of_frequently_atTop hno
    obtain ⟨x_lim, hx_lim_mem, ψ, hψ_mono, hx_lim⟩ :=
      hΘ_comp.tendsto_subseq (fun m ↦ hθ_mem (φ m))
    let k_sub : ℕ → ℕ := φ ∘ ψ
    have hk_sub_mono : StrictMono k_sub := hφ_mono.comp hψ_mono
    have hy_lim : Tendsto (fun m ↦ θ (k_sub m + 1)) atTop (𝓝 x_lim) := by
      refine tendsto_of_dist_tendsto_zero' hx_lim ?_
      have h0 : Tendsto (fun m ↦ α (k_sub m) * (2 * M)) atTop (𝓝 0) := by
        simpa using (hα_zero.comp hk_sub_mono.tendsto_atTop).mul_const (2 * M)
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) h0
      dsimp only [k_sub, Function.comp_apply]
      rw [dist_eq_norm, (hdecomp (φ (ψ m))).1, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hα_pos _).le]
      have hnorm_sum : ‖(v (φ (ψ m)) + w (φ (ψ m))) + (ζ (φ (ψ m)) + b (φ (ψ m)))‖ ≤ 2 * M := by
        have heq : (v (φ (ψ m)) + w (φ (ψ m))) + (ζ (φ (ψ m)) + b (φ (ψ m))) =
            (v (φ (ψ m)) + ζ (φ (ψ m)) + b (φ (ψ m))) + w (φ (ψ m)) := by abel
        rw [heq]
        have h1 : ‖v (φ (ψ m)) + ζ (φ (ψ m)) + b (φ (ψ m))‖ ≤ M :=
          (hB _).trans ((le_max_left _ _).trans (le_max_right _ _))
        linarith [norm_add_le (v (φ (ψ m)) + ζ (φ (ψ m)) + b (φ (ψ m))) (w (φ (ψ m))),
          (hdecomp (φ (ψ m))).2.2]
      exact mul_le_mul_of_nonneg_left hnorm_sum (hα_pos _).le
    have hv_ball : ∀ m, v (k_sub m) ∈ Metric.closedBall (0 : H) M := fun m ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hFM (θ (k_sub m)) (hθ_mem _) (v (k_sub m)) (hv _)
    have hw_ball : ∀ m, w (k_sub m) ∈ Metric.closedBall (0 : H) M := fun m ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hdecomp (k_sub m)).2.2
    obtain ⟨v_lim, _, χ₁, hχ₁_mono, hv_lim⟩ :=
      (isCompact_closedBall (0 : H) M).tendsto_subseq hv_ball
    obtain ⟨w_lim, _, χ₂, hχ₂_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : H) M).tendsto_subseq (fun m ↦ hw_ball (χ₁ m))
    let idx : ℕ → ℕ := fun m ↦ k_sub (χ₁ (χ₂ m))
    have hx_lim' : Tendsto (fun m ↦ θ (idx m)) atTop (𝓝 x_lim) :=
      hx_lim.comp (hχ₁_mono.comp hχ₂_mono).tendsto_atTop
    have hy_lim' : Tendsto (fun m ↦ θ (idx m + 1)) atTop (𝓝 x_lim) :=
      hy_lim.comp (hχ₁_mono.comp hχ₂_mono).tendsto_atTop
    have hv_lim' : Tendsto (fun m ↦ v (idx m)) atTop (𝓝 v_lim) :=
      hv_lim.comp hχ₂_mono.tendsto_atTop
    have hv_mem : v_lim ∈ F x_lim :=
      hF.hasClosedGraph.mem_of_tendsto hx_lim' hv_lim' fun m ↦ hv (idx m)
    have hw_mem : w_lim ∈ VariationalAnalysis.convexNormalCone Θ x_lim :=
      VariationalAnalysis.convexNormalCone_closed_graph hΘ_comp.isClosed hy_lim' hw_lim
        (Eventually.of_forall fun m ↦ (hdecomp (idx m)).2.1)
    have hvw_mem : v_lim + w_lim ∈ H_Θ x_lim := by
      dsimp only [H_Θ]
      rw [projectedConservativeInclusion_of_mem F M hx_lim_mem]
      refine ⟨Set.add_mem_add hv_mem hw_mem, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hv_norm : ‖v_lim‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          isClosed_closedBall.mem_of_tendsto hv_lim' (Eventually.of_forall fun m ↦ hv_ball _)
      have hw_norm : ‖w_lim‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          isClosed_closedBall.mem_of_tendsto hw_lim (Eventually.of_forall fun m ↦ hw_ball _)
      linarith [norm_add_le v_lim w_lim]
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hx_lim' ε hε
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp (hv_lim'.add hw_lim) ε hε
    let m := max M₁ M₂
    have h1 : dist x_lim (θ (idx m)) ≤ ε := by
      rw [dist_comm]; exact (hM₁ m (le_max_left _ _)).le
    have h2 : dist (v (idx m) + w (idx m)) (v_lim + w_lim) ≤ ε :=
      (hM₂ m (le_max_right _ _)).le
    exact hbad (ψ (χ₁ (χ₂ m))) ⟨x_lim, h1, v_lim + w_lim, hvw_mem, h2⟩
  have hN_ex : ∀ m : ℕ, ∃ N : ℕ, ∀ k ≥ N,
      v k + w k ∈ setValuedEnlargement H_Θ (1 / ((m : ℝ) + 1)) (θ k) :=
    fun m ↦ eventually_atTop.mp (henlarge_ev (1 / ((m : ℝ) + 1)) (by positivity))
  choose N_seq hN_seq using hN_ex
  let N_mono : ℕ → ℕ := Nat.rec (N_seq 0) fun m prev ↦ max (prev + 1) (N_seq (m + 1))
  have hN_mono_strict : StrictMono N_mono :=
    strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_mono_ge : ∀ m, N_seq m ≤ N_mono m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hlevel_ex : ∀ k, N_mono 0 ≤ k → ∃ m : ℕ, N_mono m ≤ k ∧ k < N_mono (m + 1) := by
    intro k hk
    have hex : ∃ m : ℕ, k < N_mono m :=
      (hN_mono_strict.tendsto_atTop.eventually_gt_atTop k).exists
    set m₁ := @Nat.find (fun n ↦ k < N_mono n) (fun n ↦ Nat.decLt k (N_mono n)) hex
    have hm₁_gt : k < N_mono m₁ :=
      @Nat.find_spec (fun n ↦ k < N_mono n) (fun n ↦ Nat.decLt k (N_mono n)) hex
    have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by
      have : k < N_mono 0 := h0 ▸ hm₁_gt; omega
    refine ⟨m₁ - 1, ?_, ?_⟩
    · exact not_lt.mp
        (@Nat.find_min (fun n ↦ k < N_mono n) (fun n ↦ Nat.decLt k (N_mono n)) hex (m₁ - 1)
          (Nat.sub_lt hm₁_pos zero_lt_one))
    · rwa [Nat.sub_add_cancel hm₁_pos]
  let δ : ℕ → ℝ := fun k ↦
    @dite ℝ (N_mono 0 ≤ k) (Nat.decLe _ _)
      (fun hk ↦ 1 / (((hlevel_ex k hk).choose : ℝ) + 1))
      (fun _ ↦ dist (θ 0) (θ k) + 4 * M)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N_mono m₀, fun k hk ↦ ?_⟩
    have hk0 : N_mono 0 ≤ k := (hN_mono_strict.monotone (Nat.zero_le m₀)).trans hk
    dsimp only [δ]
    split_ifs
    set m := (hlevel_ex k hk0).choose
    have hm_lt : k < N_mono (m + 1) := (hlevel_ex k hk0).choose_spec.2
    have hm₀_le : m₀ ≤ m := Nat.lt_succ_iff.mp (hN_mono_strict.lt_iff_lt.mp (hk.trans_lt hm_lt))
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₀_le 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact h1.trans_lt hm₀
  have hd_enlarge : ∀ k, v k + w k ∈ setValuedEnlargement H_Θ (δ k) (θ k) := fun k ↦ by
    dsimp only [δ]; split_ifs with hk
    · exact hN_seq _ k ((hN_mono_ge _).trans (hlevel_ex k hk).choose_spec.1)
    · obtain ⟨d₀, hd₀⟩ := hH_marchaud.nonempty (θ 0)
      have hd₀_norm : ‖d₀‖ ≤ 2 * M := by
        have hmem := hd₀
        dsimp only [H_Θ] at hmem
        rw [projectedConservativeInclusion_of_mem F M hθ0] at hmem
        simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2
      have hvw_norm : ‖v k + w k‖ ≤ 2 * M := by
        have hv_norm : ‖v k‖ ≤ M := hFM (θ k) (hθ_mem k) (v k) (hv k)
        linarith [norm_add_le (v k) (w k), (hdecomp k).2.2]
      refine ⟨θ 0, by linarith [dist_nonneg (x := θ 0) (y := θ k)], d₀, hd₀, ?_⟩
      rw [dist_eq_norm]
      linarith [norm_sub_le (v k + w k) d₀, dist_nonneg (x := θ 0) (y := θ k)]
  exact tendsto_infDist_zero_of_kushnerClark_inclusion hH_marchaud hΘ_comp Subset.rfl hΨ_lyap
    hAne hfin' hθ_mem hα_pos hα_zero hα_div (fun k ↦ (hdecomp k).1) hd_enlarge hδ_zero hζb

/-- **Almost-sure convergence of projected stochastic hybrid iterations with martingale-difference
noise**: for a nonempty compact convex set `Θ` in a finite-dimensional Hilbert space `H`, a
Marchaud conservative field `F` of continuous `Ψ` with `(Ψ '' ODE.projectedCriticalSet F Θ).Finite`,
a positive Robbins–Monro step-size sequence `α`, and a filtered $L^2$-bounded
martingale-difference noise sequence `ζ`, almost every trajectory of
`θ (k + 1) = Metric.nearestPointProj Θ (θ k - α k • (v k + ζ k + b k))` converges in distance
to `ODE.projectedCriticalSet F Θ`. -/
theorem ae_tendsto_infDist_zero_projectedCriticalSet_of_martingale
    {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : H → Set H} (hF : IsMarchaudMap F)
    {Θ : Set H} (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    {Ψ : H → ℝ} (hΨ_cons : IsConservativeField Ψ F) (hΨ_cont : Continuous Ψ)
    (hfin : (Ψ '' projectedCriticalSet F Θ).Finite)
    {α : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (hα_rm : IsRobbinsMonroStepSize α)
    {θ v ζ b : ℕ → Ω → H} (hθ0 : ∀ ω, θ 0 ω ∈ Θ)
    (hrec : ∀ k ω, θ (k + 1) ω = Metric.nearestPointProj Θ (θ k ω - α k • (v k ω + ζ k ω + b k ω)))
    (hv : ∀ k ω, v k ω ∈ F (θ k ω))
    (hζ_md : IsMartingaleDifference ζ ℱ μ) (hζ_L2 : ∀ k, MemLp (ζ k) 2 μ)
    (hζ_bdd : ∃ C : ℝ, ∀ k, ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ ≤ C)
    (hb : ∀ᵐ ω ∂μ, Summable (fun k ↦ α k * ‖b k ω‖))
    (hbdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ k, ‖v k ω + ζ k ω + b k ω‖ ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Metric.infDist (θ k ω) (projectedCriticalSet F Θ)) atTop (𝓝 0) := by
  filter_upwards [ae_isKushnerClarkNoise_of_bdd_second_moment hζ_md hζ_L2 hα_rm hζ_bdd,
    hb, hbdd] with ω hω_kc hω_b hω_bdd
  exact tendsto_infDist_zero_projectedCriticalSet_of_stochastic hF hΘ_ne hΘ_comp hΘ_conv
    hΨ_cons hΨ_cont hfin hα_pos hα_rm.not_summable hα_rm.tendsto_zero (hθ0 ω)
    (fun k ↦ hrec k ω) (fun k ↦ hv k ω) hω_kc hω_b hω_bdd

end ProjectedStochastic

/-! ## Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_planarUnitBasisVec :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)‖ = 1 := by
  have hsq :
      ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0))]

/-- **Planar unit-disk projected critical set and Lyapunov witness**: on `EuclideanSpace ℝ (Fin 2)`
with `Θ = Metric.closedBall 0 1` and constant field `F _ = {v₀}` (`‖v₀‖ = 1`), the projected
critical set equals `{-v₀}`, `Ψ(θ) = ⟪v₀, θ⟫_ℝ` is a domain-restricted Lyapunov function for
`ODE.projectedConservativeInclusion F Θ 1`, and the projected harmonic iteration from `0`
converges in distance to `{-v₀}`. -/
theorem projectedCriticalSet_closedBall_singleton :
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {v₀}
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ⟪v₀, θ⟫_ℝ
    projectedCriticalSet F Θ = {-v₀} ∧
      IsDiffInclusionLyapunovOn (projectedConservativeInclusion F Θ 1) Θ
        (projectedCriticalSet F Θ) Ψ ∧
      (∀ θ : ℕ → EuclideanSpace ℝ (Fin 2), θ 0 = 0 →
        (∀ k, θ (k + 1) =
          Metric.nearestPointProj Θ (θ k - (1 / ((k : ℝ) + 1)) • v₀)) →
        Tendsto (fun k ↦ Metric.infDist (θ k) (projectedCriticalSet F Θ)) atTop (𝓝 0)) := by
  intro v₀ Θ F Ψ
  have hv₀_norm : ‖v₀‖ = 1 := norm_planarUnitBasisVec
  have hcrit : projectedCriticalSet F Θ = {-v₀} := by
    ext θ
    simp only [mem_projectedCriticalSet_iff, Set.mem_add, Set.mem_singleton_iff,
      VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hθ_mem, d, rfl, w, ⟨_, hw⟩, hdw⟩
      have hθ_le : ‖θ‖ ≤ 1 := by simpa [Θ] using hθ_mem
      have hw_eq : w = -v₀ := eq_neg_of_add_eq_zero_right hdw
      subst hw_eq
      have hy : -v₀ ∈ Θ := by simp [Θ, hv₀_norm]
      have h1 := hw (-v₀) hy
      rw [inner_neg_left, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
        hv₀_norm, one_pow] at h1
      have hcs : -⟪v₀, θ⟫_ℝ ≤ ‖v₀‖ * ‖θ‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm (-v₀) θ).trans_eq (by rw [norm_neg])
      have hinner_eq : ⟪v₀, θ⟫_ℝ = -1 := by rw [hv₀_norm, one_mul] at hcs; linarith
      have hsq : ‖θ - (-v₀)‖ ^ 2 ≤ 0 := by
        rw [sub_neg_eq_add, norm_add_sq_real, real_inner_comm, hinner_eq, hv₀_norm]
        nlinarith [sq_nonneg ‖θ‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (θ - (-v₀))]))
    · rintro rfl
      refine ⟨by simp [Θ, hv₀_norm], v₀, rfl, -v₀, ⟨by simp [Θ, hv₀_norm], fun y hy ↦ ?_⟩,
        add_neg_cancel v₀⟩
      have hy_le : ‖y‖ ≤ 1 := by simpa [Θ] using hy
      rw [inner_neg_left, sub_neg_eq_add, inner_add_right, real_inner_self_eq_norm_sq, hv₀_norm,
        one_pow]
      have hcs : -⟪v₀, y⟫_ℝ ≤ ‖v₀‖ * ‖y‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm (-v₀) y).trans_eq (by rw [norm_neg])
      rw [hv₀_norm, one_mul] at hcs; linarith
  have hF : IsMarchaudMap F := isMarchaudMap_singleton_of_continuous continuous_const
  have hΨ_grad : ∀ θ, HasGradientAt Ψ v₀ θ := fun θ ↦
    hasGradientAt_iff_hasFDerivAt.mpr
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v₀).hasFDerivAt
  have hΨ_cons : IsConservativeField Ψ F :=
    isConservativeField_of_hasGradientAt hΨ_grad continuous_const
  have hΨ_cont : Continuous Ψ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v₀).continuous
  have hlyap : IsDiffInclusionLyapunovOn (projectedConservativeInclusion F Θ 1) Θ
      (projectedCriticalSet F Θ) Ψ :=
    isDiffInclusionLyapunovOn_projectedConservativeInclusion
      hF isClosed_closedBall hΨ_cons hΨ_cont 1
  refine ⟨hcrit, hlyap, fun θ hθ0 hrec ↦ ?_⟩
  have hfin : (Ψ '' projectedCriticalSet F Θ).Finite := by rw [hcrit]; simp
  have hα_rm := isRobbinsMonroStepSize_one_div_succ
  have hα_pos : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) := fun k ↦ by positivity
  refine tendsto_infDist_zero_projectedCriticalSet_of_stochastic (ζ := 0) (b := 0)
    hF ⟨0, by simp⟩
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hΨ_cons hΨ_cont hfin
    hα_pos hα_rm.not_summable hα_rm.tendsto_zero (by simp [hθ0])
    (fun k ↦ by simpa using hrec k) (fun _ ↦ rfl)
    (isKushnerClarkNoise_iff.mpr fun _ _ ε hε ↦ ⟨0, fun _ _ _ _ _ ↦ by simpa using hε⟩)
    (by simp) ⟨1, fun k ↦ by simp [hv₀_norm]⟩

/-- **Deterministic bias sharpness counterexample**: dropping
`ProbabilityTheory.IsKushnerClarkNoise` invalidates
`ODE.tendsto_infDist_zero_projectedCriticalSet_of_stochastic`. On
`EuclideanSpace ℝ (Fin 2)` with `Θ = Metric.closedBall 0 1`, `F _ = {v₀}`, `α k = 1 / (k + 1)`,
and constant perturbation `ζ k = -v₀` (which fails `IsKushnerClarkNoise α ζ`), the projected
iteration starting at `0` remains fixed at `0` at distance `1` from
`projectedCriticalSet F Θ = {-v₀}`. -/
theorem exists_projected_stochastic_not_tendsto_of_not_isKushnerClarkNoise :
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {v₀}
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ζ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -v₀
    let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    θ 0 ∈ Θ ∧
      (∀ k, θ (k + 1) = Metric.nearestPointProj Θ (θ k - α k • (v₀ + ζ k + 0))) ∧
      (∀ k, v₀ ∈ F (θ k)) ∧
      (∀ k, ‖v₀ + ζ k + (0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1) ∧
      ¬ IsKushnerClarkNoise α ζ ∧
      ¬ Tendsto (fun k ↦ Metric.infDist (θ k) (projectedCriticalSet F Θ)) atTop (𝓝 0) := by
  intro v₀ Θ F α ζ θ
  have hv₀_norm : ‖v₀‖ = 1 := norm_planarUnitBasisVec
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; exact one_ne_zero)
  have hcrit : projectedCriticalSet F Θ = {-v₀} :=
    projectedCriticalSet_closedBall_singleton.1
  refine ⟨by simp [θ, Θ], fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ by simp [ζ], ?_, ?_⟩
  · have hzero : v₀ + ζ k + (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [ζ]
    rw [hzero, smul_zero, sub_zero]
    exact (Metric.nearestPointProj_of_mem (by simp [θ, Θ])).symm
  · exact not_isKushnerClarkNoise_const isRobbinsMonroStepSize_one_div_succ.nonneg
      isRobbinsMonroStepSize_one_div_succ.not_summable
      isRobbinsMonroStepSize_one_div_succ.tendsto_zero (neg_ne_zero.mpr hv₀_ne)
  · rw [hcrit]
    have hconst : (fun k ↦ Metric.infDist (θ k) ({-v₀} : Set (EuclideanSpace ℝ (Fin 2)))) =
        fun _ ↦ 1 := funext fun _ ↦ by
      simp [θ, Metric.infDist_singleton, norm_neg, hv₀_norm]
    rw [hconst]
    exact tendsto_const_nhds_iff.not.mpr one_ne_zero

/-- **Measure-zero realization sharpness witness**: on `(ℝ, borel ℝ, Measure.dirac (1 : ℝ))` with
trivial filtration `⊤`, the perturbation `ζ k ω = if ω = 0 then -v₀ else 0` is an `L^2`-bounded
martingale difference whose projected trajectory converges almost surely (`ω = 1`), yet fails to
converge on the `μ`-measure-zero point `ω = 0`. -/
theorem exists_martingale_ae_tendsto_and_null_not_tendsto :
    let mΩ : MeasurableSpace ℝ := borel ℝ
    let _ : MeasurableSpace ℝ := mΩ
    let μ : Measure ℝ := Measure.dirac 1
    let ℱ : Filtration ℕ mΩ := ⊤
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {v₀}
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ζ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ if ω = 0 then -v₀ else 0
    ∃ θ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ ω, θ 0 ω ∈ Θ) ∧
      (∀ k ω, θ (k + 1) ω = Metric.nearestPointProj Θ (θ k ω - α k • (v₀ + ζ k ω + 0))) ∧
      IsMartingaleDifference ζ ℱ μ ∧
      (∀ k, MemLp (ζ k) 2 μ) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ Metric.infDist (θ k ω) (projectedCriticalSet F Θ)) atTop (𝓝 0)) ∧
      μ ({0} : Set ℝ) = 0 ∧
      ¬ Tendsto (fun k ↦ Metric.infDist (θ k 0) (projectedCriticalSet F Θ)) atTop (𝓝 0) := by
  intro mΩ _ μ ℱ v₀ Θ F α ζ
  let _ : BorelSpace ℝ := ⟨rfl⟩
  classical
  have hv₀_norm : ‖v₀‖ = 1 := norm_planarUnitBasisVec
  let θ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    Nat.rec (0 : EuclideanSpace ℝ (Fin 2))
      (fun j prev ↦ Metric.nearestPointProj Θ (prev - α j • (v₀ + ζ j ω + 0))) k
  have hζ_meas : ∀ k, StronglyMeasurable (ζ k) := fun k ↦
    StronglyMeasurable.ite (measurableSet_singleton (0 : ℝ))
      stronglyMeasurable_const stronglyMeasurable_const
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₀_norm]; exact one_ne_zero)
  have hζ_ae0 : ∀ k, ζ k =ᵐ[μ] (0 : ℝ → EuclideanSpace ℝ (Fin 2)) := fun k ↦ by
    have hset : {ω : ℝ | ζ k ω = 0} = ({0} : Set ℝ)ᶜ := by
      ext ω
      simp only [ζ, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
      split_ifs with h0
      · simp [h0, neg_ne_zero.mpr hv₀_ne]
      · simp [h0]
    have hm : MeasurableSet {ω : ℝ | ζ k ω = 0} :=
      hset ▸ (measurableSet_singleton (0 : ℝ)).compl
    dsimp only [μ]
    change ∀ᵐ ω ∂Measure.dirac 1, ζ k ω = 0
    rw [ae_dirac_iff hm]
    simp [ζ]
  have hζ_md : IsMartingaleDifference ζ ℱ μ :=
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ hζ_meas k, fun k ↦ (integrable_zero ℝ _ μ).congr (hζ_ae0 k).symm, fun k ↦
        (condExp_congr_ae (m := ℱ k) (hζ_ae0 k)).trans (EventuallyEq.of_eq condExp_zero)⟩
  have hζ_L2 : ∀ k, MemLp (ζ k) 2 μ := fun k ↦
    (MemLp.zero (p := 2) (μ := μ)).ae_eq (hζ_ae0 k).symm
  have hζ_bdd : ∃ C : ℝ, ∀ k, ∫ ω, ‖ζ k ω‖ ^ 2 ∂μ ≤ C := ⟨0, fun k ↦ by
    have hzero : (fun ω ↦ ‖ζ k ω‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (hζ_ae0 k).mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hzero, integral_zero]⟩
  have hΨ_grad : ∀ x, HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v₀, z⟫_ℝ) v₀ x :=
    fun x ↦ hasGradientAt_iff_hasFDerivAt.mpr
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v₀).hasFDerivAt
  have hΨ_cons := isConservativeField_of_hasGradientAt hΨ_grad continuous_const
  have hΨ_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v₀, z⟫_ℝ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v₀).continuous
  have hcrit := projectedCriticalSet_closedBall_singleton.1
  have hfin : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪v₀, z⟫_ℝ) ''
      projectedCriticalSet F Θ).Finite := by
    rw [hcrit]; simp
  have hae := ae_tendsto_infDist_zero_projectedCriticalSet_of_martingale
    (θ := θ) (v := fun _ _ ↦ v₀) (ζ := ζ) (b := 0)
    (isMarchaudMap_singleton_of_continuous continuous_const) ⟨0, by simp⟩
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    hΨ_cons hΨ_cont hfin (fun k ↦ by positivity)
    isRobbinsMonroStepSize_one_div_succ (fun _ ↦ by simp [θ, Θ]) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hζ_md hζ_L2 hζ_bdd
    (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun ω ↦ ⟨1, fun k ↦ by
      by_cases h0 : ω = 0
      · simp [ζ, h0]
      · simp [ζ, h0, hv₀_norm]⟩)
  have hθ0_eq : ∀ k, θ k 0 = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [θ, ih]
      have hzero : v₀ + ζ k (0 : ℝ) + (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [ζ]
      rw [hzero, smul_zero, sub_zero]
      exact Metric.nearestPointProj_of_mem (by simp [Θ])
  refine ⟨θ, fun _ ↦ by simp [θ, Θ], fun _ _ ↦ rfl, hζ_md, hζ_L2, hae, ?_, ?_⟩
  · rw [Measure.dirac_apply' (1 : ℝ) (measurableSet_singleton (0 : ℝ))]
    simp [Set.indicator_of_notMem]
  · rw [hcrit]
    have hconst : (fun k ↦ Metric.infDist (θ k 0) ({-v₀} : Set (EuclideanSpace ℝ (Fin 2)))) =
        fun _ ↦ 1 := funext fun k ↦ by
      simp [hθ0_eq k, Metric.infDist_singleton, norm_neg, hv₀_norm]
    rw [hconst]
    exact tendsto_const_nhds_iff.not.mpr one_ne_zero

end Witnesses

end ODE
