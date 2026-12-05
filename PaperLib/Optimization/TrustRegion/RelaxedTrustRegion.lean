module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.TrustRegion.Stationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Relaxed Trust-Region Methods with Adaptive Reduced Models

Convergence and finite-termination theory for relaxed, error-aware adaptive reduced-order
trust-region optimization in real Hilbert and finite-dimensional Euclidean spaces:

1. **A posteriori surrogate error bounds and finite-cutoff relaxations**: `IsErrorBoundedOn`
   (`|f μ - f_rom μ| ≤ Δ μ` on `P`) and `IsFiniteCutoffRelaxation` (`ε k ≥ 0` everywhere and
   `ε k = 0` beyond a finite iteration index `K`), with algebraic and limit properties.
2. **Projected-gradient ray decrease and Approximate Generalized Cauchy (AGC) decrease**:
   `projectedGradientStep`, quadratic descent upper bound for `L`-Lipschitz gradients on convex
   sets (`sub_le_inner_add_half_mul_norm_sq_of_hasGradientAt`), projected-gradient ray decrease
   (`sub_projectedGradientStep_le_of_lipschitzOn`), and generalized Cauchy decrease via
   Calamai–Moré ray monotonicity and antitonicity (`exists_agcPoint_cauchyDecrease`,
   `exists_agcPoint_cauchyDecrease_scaled`, `exists_agcPoint_cauchyDecrease_univ`), plus a
   boundary counterexample showing why tangent-cone norm bounds fail without step scaling.
3. **Relaxed adaptive trust-region finite termination and cluster-point criticality**:
   `exists_fomCritical_of_relaxedAdaptiveTR` and
   `exists_fomCritical_projectedStep_of_relaxedAdaptiveTR` (finite termination at an approximate
   FOM critical point under nested finite-dimensional subspaces, finite-cutoff relaxation,
   stabilized model continuity, AGC decrease, relaxed outer decrease, and trust-region radius
   safeguard), `exists_fomCritical_projectedStep_of_lipschitz_agc` (deriving AGC decrease from
   Lipschitz surrogate gradients), and `exists_clusterPt_fomCritical_of_relaxedAdaptiveTR` /
   `exists_clusterPt_fomCritical_projectedStep_of_relaxedAdaptiveTR` (exact FOM criticality of
   cluster points on compact convex domains).
4. **`EuclideanSpace ℝ (Fin 2)` witnesses**: `boxOneFour` (`[1, 4]²`) and
   `exists_relaxedAdaptiveTR_witness_fin2`, exhibiting finite termination with subspace enrichment
   and non-monotone relaxation, and stalling when FOM enrichment is omitted.

## Main declarations

- `Optimization.IsErrorBoundedOn`, `Optimization.isErrorBoundedOn_def`,
  `Optimization.isErrorBoundedOn_iff`, `Optimization.IsErrorBoundedOn.sub_le`,
  `Optimization.IsErrorBoundedOn.le_add`, `Optimization.IsErrorBoundedOn.sub_le_self`,
  `Optimization.IsErrorBoundedOn.nonneg`, `Optimization.IsErrorBoundedOn.eq_of_zero`.
- `Optimization.IsFiniteCutoffRelaxation`, `Optimization.isFiniteCutoffRelaxation_def`,
  `Optimization.isFiniteCutoffRelaxation_iff`, `Optimization.IsFiniteCutoffRelaxation.nonneg`,
  `Optimization.IsFiniteCutoffRelaxation.eventually_eq_zero`,
  `Optimization.IsFiniteCutoffRelaxation.tendsto_zero`.
- `Optimization.projectedGradientStep`, `Optimization.projectedGradientStep_def`,
  `Optimization.projectedGradientStep_apply`, `Optimization.mem_projectedGradientStep`,
  `Optimization.projectedGradient_eq_neg_of_sub_mem`,
  `Optimization.sub_le_inner_add_half_mul_norm_sq_of_hasGradientAt`,
  `Optimization.sub_projectedGradientStep_le_of_lipschitzOn`,
  `Optimization.exists_agcPoint_cauchyDecrease`,
  `Optimization.exists_agcPoint_cauchyDecrease_scaled`,
  `Optimization.exists_agcPoint_cauchyDecrease_univ`,
  `Optimization.exists_projectedGradient_cauchyDecrease_counterexample`.
- `Optimization.exists_fomCritical_of_relaxedAdaptiveTR`,
  `Optimization.exists_fomCritical_projectedStep_of_relaxedAdaptiveTR`,
  `Optimization.exists_fomCritical_projectedStep_of_lipschitz_agc`,
  `Optimization.exists_clusterPt_fomCritical_of_relaxedAdaptiveTR`,
  `Optimization.exists_clusterPt_fomCritical_of_relaxedAdaptiveTR_family`,
  `Optimization.exists_clusterPt_fomCritical_projectedStep_of_relaxedAdaptiveTR`.
- `Optimization.boxOneFour`, `Optimization.boxOneFour_def`, `Optimization.mem_boxOneFour_iff`,
  `Optimization.exists_relaxedAdaptiveTR_witness_fin2`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Optimization

/-! ### A posteriori error bounds and finite-cutoff relaxation sequences -/

section ErrorBoundsAndRelaxation

/-- A posteriori surrogate error bound on `P`: `|f μ - f_rom μ| ≤ Δ μ` for every `μ ∈ P`. -/
def IsErrorBoundedOn {E : Type*} (f f_rom Δ : E → ℝ) (P : Set E) : Prop :=
  ∀ μ ∈ P, |f μ - f_rom μ| ≤ Δ μ

/-- Definitional unfolding of `Optimization.IsErrorBoundedOn`. -/
theorem isErrorBoundedOn_def {E : Type*} (f f_rom Δ : E → ℝ) (P : Set E) :
    IsErrorBoundedOn f f_rom Δ P = ∀ μ ∈ P, |f μ - f_rom μ| ≤ Δ μ := rfl

/-- Membership characterization for `Optimization.IsErrorBoundedOn`. -/
@[simp, grind =]
theorem isErrorBoundedOn_iff {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E} :
    IsErrorBoundedOn f f_rom Δ P ↔ ∀ μ ∈ P, |f μ - f_rom μ| ≤ Δ μ := Iff.rfl

/-- Upper difference bound `f μ - f_rom μ ≤ Δ μ` from `IsErrorBoundedOn`. -/
theorem IsErrorBoundedOn.sub_le {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E}
    (h : IsErrorBoundedOn f f_rom Δ P) {μ : E} (hμ : μ ∈ P) : f μ - f_rom μ ≤ Δ μ :=
  (le_abs_self _).trans (h μ hμ)

/-- Upper value bound `f μ ≤ f_rom μ + Δ μ` from `IsErrorBoundedOn`. -/
theorem IsErrorBoundedOn.le_add {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E}
    (h : IsErrorBoundedOn f f_rom Δ P) {μ : E} (hμ : μ ∈ P) : f μ ≤ f_rom μ + Δ μ :=
  sub_le_iff_le_add'.mp (h.sub_le hμ)

/-- Lower value bound `f_rom μ - Δ μ ≤ f μ` from `IsErrorBoundedOn`. -/
theorem IsErrorBoundedOn.sub_le_self {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E}
    (h : IsErrorBoundedOn f f_rom Δ P) {μ : E} (hμ : μ ∈ P) : f_rom μ - Δ μ ≤ f μ := by
  have habs := abs_sub_le_iff.mp (h μ hμ); linarith

/-- Nonnegativity of the error estimator `0 ≤ Δ μ` on `P` under `IsErrorBoundedOn`. -/
theorem IsErrorBoundedOn.nonneg {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E}
    (h : IsErrorBoundedOn f f_rom Δ P) {μ : E} (hμ : μ ∈ P) : 0 ≤ Δ μ :=
  (abs_nonneg _).trans (h μ hμ)

/-- Exactness when the error bound vanishes: `Δ μ = 0` implies `f μ = f_rom μ`. -/
theorem IsErrorBoundedOn.eq_of_zero {E : Type*} {f f_rom Δ : E → ℝ} {P : Set E}
    (h : IsErrorBoundedOn f f_rom Δ P) {μ : E} (hμ : μ ∈ P) (hΔ : Δ μ = 0) : f μ = f_rom μ := by
  have h0 := h μ hμ; rw [hΔ] at h0; exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Finite-cutoff nonnegative relaxation sequence: `ε k ≥ 0` for all `k` and `ε k = 0` for all
`k` beyond a finite cutoff index `K`. -/
def IsFiniteCutoffRelaxation (ε : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 ≤ ε k) ∧ ∃ K : ℕ, ∀ k : ℕ, K < k → ε k = 0

/-- Definitional unfolding of `Optimization.IsFiniteCutoffRelaxation`. -/
theorem isFiniteCutoffRelaxation_def (ε : ℕ → ℝ) :
    IsFiniteCutoffRelaxation ε = ((∀ k : ℕ, 0 ≤ ε k) ∧ ∃ K : ℕ, ∀ k : ℕ, K < k → ε k = 0) :=
  rfl

/-- Characterization of `Optimization.IsFiniteCutoffRelaxation`. -/
@[simp, grind =]
theorem isFiniteCutoffRelaxation_iff {ε : ℕ → ℝ} :
    IsFiniteCutoffRelaxation ε ↔ (∀ k : ℕ, 0 ≤ ε k) ∧ ∃ K : ℕ, ∀ k : ℕ, K < k → ε k = 0 :=
  Iff.rfl

/-- Pointwise nonnegativity of a finite-cutoff relaxation sequence. -/
theorem IsFiniteCutoffRelaxation.nonneg {ε : ℕ → ℝ} (h : IsFiniteCutoffRelaxation ε) (k : ℕ) :
    0 ≤ ε k := h.1 k

/-- Eventual vanishing along `Filter.atTop` for a finite-cutoff relaxation sequence. -/
theorem IsFiniteCutoffRelaxation.eventually_eq_zero {ε : ℕ → ℝ}
    (h : IsFiniteCutoffRelaxation ε) : ∀ᶠ k in atTop, ε k = 0 := by
  obtain ⟨K, hK⟩ := h.2; exact eventually_atTop.mpr ⟨K + 1, fun k hk ↦ hK k hk⟩

/-- Convergence to `0` along `Filter.atTop` for a finite-cutoff relaxation sequence. -/
theorem IsFiniteCutoffRelaxation.tendsto_zero {ε : ℕ → ℝ}
    (h : IsFiniteCutoffRelaxation ε) : Tendsto ε atTop (𝓝 0) :=
  tendsto_const_nhds.congr' (h.eventually_eq_zero.mono fun _ hk ↦ hk.symm)

end ErrorBoundsAndRelaxation

/-! ### Projected-gradient ray decrease and Approximate Generalized Cauchy decrease -/

section ProjectedGradientRay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected-gradient step along `-g` from `μ` with step size `α`:
`metricProj P (μ - α • g)`. -/
noncomputable def projectedGradientStep (P : Set E) (g μ : E) (α : ℝ) : E :=
  metricProj P (μ - α • g)

/-- Definitional unfolding of `Optimization.projectedGradientStep`. -/
theorem projectedGradientStep_def (P : Set E) (g μ : E) (α : ℝ) :
    projectedGradientStep P g μ α = metricProj P (μ - α • g) := rfl

/-- Simplification rule for `Optimization.projectedGradientStep`. -/
@[simp, grind =]
theorem projectedGradientStep_apply (P : Set E) (g μ : E) (α : ℝ) :
    projectedGradientStep P g μ α = metricProj P (μ - α • g) := rfl

/-- A projected-gradient step onto a nonempty closed convex set `P` belongs to `P`. -/
theorem mem_projectedGradientStep {P : Set E} (hne : P.Nonempty) (hclosed : IsClosed P)
    (hconv : Convex ℝ P) (g μ : E) (α : ℝ) : projectedGradientStep P g μ α ∈ P :=
  metricProj_mem hne hclosed hconv (μ - α • g)

/-- Whenever `P` is convex, `x ∈ P`, and `x - g ∈ P`, the negative gradient `-g` belongs to
`bouligandTangentCone P x`, so `projectedGradient P g x = -g`. -/
theorem projectedGradient_eq_neg_of_sub_mem {P : Set E} (hconv : Convex ℝ P) {x g : E}
    (hx : x ∈ P) (hxg : x - g ∈ P) :
    projectedGradient P g x = -g := by
  rw [projectedGradient_def]
  apply metricProj_eq_self
  exact radialCone_subset_bouligandTangentCone hconv hx
    (by simpa [sub_eq_add_neg] using sub_mem_radialCone hx hxg)

/-- Quadratic descent upper bound for differentiable functions with `L`-Lipschitz gradient on a
convex set `P`: `f y - f x ≤ ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem sub_le_inner_add_half_mul_norm_sq_of_hasGradientAt {P : Set E} (hconv : Convex ℝ P)
    {f : E → ℝ} {g : E → E} {L : ℝ≥0} (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hg : LipschitzOnWith L g P) {x y : E} (hx : x ∈ P) (hy : y ∈ P) :
    f y - f x ≤ ⟪g x, y - x⟫_ℝ + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let d : E := y - x
  let φ : ℝ → ℝ := fun τ ↦ f (x + τ • d) - f x - τ * ⟪g x, d⟫_ℝ
  let φ' : ℝ → ℝ := fun τ ↦ ⟪g (x + τ • d) - g x, d⟫_ℝ
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • d ∈ P := fun τ hτ ↦ by
    have heq : x + τ • d = (1 - τ) • x + τ • y := by
      dsimp only [d]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact hconv hx hy (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hφ_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const d).const_add x
    have hf_d : HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g (x + τ • d), d⟫_ℝ τ := by
      have hfd := (hf (x + τ • d) (hseg τ hτ)).hasFDerivAt.comp_hasDerivAt τ hline
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    have hlin : HasDerivAt (fun t : ℝ ↦ t * ⟪g x, d⟫_ℝ) ⟪g x, d⟫_ℝ τ := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id τ).mul_const ⟪g x, d⟫_ℝ
    refine ((hf_d.sub_const (f x)).sub hlin).congr_deriv ?_
    dsimp only [φ']; rw [inner_sub_left]
  let B : ℝ → ℝ := fun τ ↦ ((L : ℝ) / 2) * ‖d‖ ^ 2 * τ ^ 2
  let B' : ℝ → ℝ := fun τ ↦ (L : ℝ) * ‖d‖ ^ 2 * τ
  have hB : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    convert hsq.const_mul (((L : ℝ) / 2) * ‖d‖ ^ 2) using 1
    simp only [B']; ring
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖φ' τ‖ ≤ B' τ := by
    intro τ hτ
    have hτ_cc : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hcs : ‖φ' τ‖ ≤ ‖g (x + τ • d) - g x‖ * ‖d‖ := by
      simpa only [φ', Real.norm_eq_abs] using abs_real_inner_le_norm (g (x + τ • d) - g x) d
    have hlip : ‖g (x + τ • d) - g x‖ ≤ (L : ℝ) * (τ * ‖d‖) := by
      have hd := hg.dist_le_mul (x + τ • d) (hseg τ hτ_cc) x hx
      rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ_cc.1] at hd
    calc ‖φ' τ‖ ≤ ‖g (x + τ • d) - g x‖ * ‖d‖ := hcs
      _ ≤ ((L : ℝ) * (τ * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg d)
      _ = B' τ := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ hτ ↦ (hφ_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hφ_deriv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [φ, B]) hB hbound (right_mem_Icc.mpr zero_le_one)
  have hle : φ 1 ≤ B 1 := (le_abs_self (φ 1)).trans (by simpa [Real.norm_eq_abs] using hres)
  simp only [φ, B, one_smul, one_mul, one_pow, mul_one, d, add_sub_cancel] at hle
  linarith

/-- Sufficient decrease along a projected-gradient step of size `0 < α ≤ 1 / L` for a function
with `L`-Lipschitz gradient on a closed convex set `P`:
`f (projectedGradientStep P (g μ) μ α) - f μ ≤
-(1 / (2 * α)) * ‖projectedGradientStep P (g μ) μ α - μ‖ ^ 2`. -/
theorem sub_projectedGradientStep_le_of_lipschitzOn {P : Set E} (hclosed : IsClosed P)
    (hconv : Convex ℝ P) {f : E → ℝ} {g : E → E} {μ : E} {L : ℝ≥0} {α : ℝ}
    (hμ : μ ∈ P) (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzOnWith L g P)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (L : ℝ)) :
    f (projectedGradientStep P (g μ) μ α) - f μ ≤
      -(1 / (2 * α)) * ‖projectedGradientStep P (g μ) μ α - μ‖ ^ 2 := by
  set p := projectedGradientStep P (g μ) μ α
  have hp : p ∈ P := mem_projectedGradientStep ⟨μ, hμ⟩ hclosed hconv (g μ) μ α
  have hquad := sub_le_inner_add_half_mul_norm_sq_of_hasGradientAt hconv hf hg hμ hp
  have hdesc : ⟪g μ, p - μ⟫_ℝ ≤ -(1 / α) * ‖p - μ‖ ^ 2 :=
    inner_neg_smul_metricProj_le hclosed hconv hμ (g μ) hα_pos
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hL_le : (L : ℝ) ≤ 1 / α := (le_div_iff₀ hα_pos).mpr <| by
    have h1 := (le_div_iff₀ hL_real).mp hα_le
    rwa [mul_comm] at h1
  have hcoeff : -(1 / α) + (L : ℝ) / 2 ≤ -(1 / (2 * α)) := by
    have hdiv : (L : ℝ) / 2 ≤ 1 / (2 * α) := by
      calc (L : ℝ) / 2 ≤ (1 / α) / 2 := div_le_div_of_nonneg_right hL_le two_pos.le
        _ = 1 / (2 * α) := by ring
    have hsum : -(1 / α) + 1 / (2 * α) = -(1 / (2 * α)) := by
      field_simp [hα_pos.ne']; ring
    linarith
  calc f p - f μ
      ≤ ⟪g μ, p - μ⟫_ℝ + ((L : ℝ) / 2) * ‖p - μ‖ ^ 2 := hquad
    _ ≤ -(1 / α) * ‖p - μ‖ ^ 2 + ((L : ℝ) / 2) * ‖p - μ‖ ^ 2 := by gcongr
    _ = (-(1 / α) + (L : ℝ) / 2) * ‖p - μ‖ ^ 2 := by ring
    _ ≤ -(1 / (2 * α)) * ‖p - μ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

private lemma exists_ray_step_norm_eq {P : Set E} {g : E → E} {μ : E} {δ : ℝ}
    (hμ : μ ∈ P) (hδ_pos : 0 < δ) {t₀ : ℝ} (ht₀_pos : 0 < t₀)
    (hδ_lt : δ < ‖projectedGradientStep P (g μ) μ t₀ - μ‖) :
    ∃ α ∈ Icc (0 : ℝ) t₀, 0 < α ∧ ‖projectedGradientStep P (g μ) μ α - μ‖ = δ := by
  let φ : ℝ → ℝ := fun t ↦ ‖projectedGradientStep P (g μ) μ t - μ‖
  have hφ_cont : Continuous φ :=
    ((continuous_metricProj P).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).sub continuous_const |>.norm
  have hφ0 : φ 0 = 0 := by simp [φ, metricProj_eq_self hμ]
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc ht₀_pos.le hφ_cont.continuousOn
    ⟨hφ0.le.trans hδ_pos.le, hδ_lt.le⟩
  have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 fun h ↦ by
    have h0 : φ α = 0 := by rw [← h, hφ0]
    linarith
  exact ⟨α, hα_mem, hα_pos, hα_eq⟩

private lemma ray_cauchy_quad_lower {P : Set E} (hclosed : IsClosed P) (hconv : Convex ℝ P)
    {f : E → ℝ} {g : E → E} {μ : E} {L : ℝ≥0} {α t₀ : ℝ}
    (hμ : μ ∈ P) (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzOnWith L g P)
    (hα_pos : 0 < α) (hα_L : α ≤ 1 / (L : ℝ)) (hα_t₀ : α ≤ t₀) :
    (α / (2 * t₀ ^ 2)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖ ^ 2 ≤
      f μ - f (projectedGradientStep P (g μ) μ α) := by
  have ht₀_pos : 0 < t₀ := hα_pos.trans_le hα_t₀
  have hdec := sub_projectedGradientStep_le_of_lipschitzOn
    hclosed hconv hμ hf hL_pos hg hα_pos hα_L
  have hanti := norm_metricProj_sub_smul_div_antitone hclosed hconv hμ (g μ) hα_pos hα_t₀
  change ‖projectedGradientStep P (g μ) μ t₀ - μ‖ / t₀ ≤
    ‖projectedGradientStep P (g μ) μ α - μ‖ / α at hanti
  rw [div_le_div_iff₀ ht₀_pos hα_pos] at hanti
  have hsq : (α * ‖projectedGradientStep P (g μ) μ t₀ - μ‖) ^ 2 ≤
      (t₀ * ‖projectedGradientStep P (g μ) μ α - μ‖) ^ 2 := by
    rw [mul_comm α, mul_comm t₀]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hα_pos.le) hanti 2
  have hquad : (α / (2 * t₀ ^ 2)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖ ^ 2 ≤
      (1 / (2 * α)) * ‖projectedGradientStep P (g μ) μ α - μ‖ ^ 2 := by
    have h1 : (α / (2 * t₀ ^ 2)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖ ^ 2 =
        (1 / (2 * α * t₀ ^ 2)) * (α * ‖projectedGradientStep P (g μ) μ t₀ - μ‖) ^ 2 := by
      field_simp [hα_pos.ne', ht₀_pos.ne']
    have h2 : (1 / (2 * α)) * ‖projectedGradientStep P (g μ) μ α - μ‖ ^ 2 =
        (1 / (2 * α * t₀ ^ 2)) * (t₀ * ‖projectedGradientStep P (g μ) μ α - μ‖) ^ 2 := by
      field_simp [hα_pos.ne', ht₀_pos.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

private lemma ray_cauchy_linear_lower {P : Set E} (hclosed : IsClosed P) (hconv : Convex ℝ P)
    {f : E → ℝ} {g : E → E} {μ : E} {L : ℝ≥0} {α t₀ δ : ℝ}
    (hμ : μ ∈ P) (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzOnWith L g P)
    (hα_pos : 0 < α) (hα_L : α ≤ 1 / (L : ℝ)) (hα_t₀ : α ≤ t₀)
    (hnorm : ‖projectedGradientStep P (g μ) μ α - μ‖ = δ) (hδ : 0 < δ) :
    (δ / (2 * t₀)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖ ≤
      f μ - f (projectedGradientStep P (g μ) μ α) := by
  have hdec := sub_projectedGradientStep_le_of_lipschitzOn
    hclosed hconv hμ hf hL_pos hg hα_pos hα_L
  have hanti := norm_metricProj_sub_smul_div_antitone hclosed hconv hμ (g μ) hα_pos hα_t₀
  change ‖projectedGradientStep P (g μ) μ t₀ - μ‖ / t₀ ≤
    ‖projectedGradientStep P (g μ) μ α - μ‖ / α at hanti
  rw [hnorm] at hanti hdec
  have hlin : (δ / (2 * t₀)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖ ≤
      (1 / (2 * α)) * δ ^ 2 := by
    calc (δ / (2 * t₀)) * ‖projectedGradientStep P (g μ) μ t₀ - μ‖
        = (δ / 2) * (‖projectedGradientStep P (g μ) μ t₀ - μ‖ / t₀) := by ring
      _ ≤ (δ / 2) * (δ / α) := mul_le_mul_of_nonneg_left hanti (by positivity)
      _ = (1 / (2 * α)) * δ ^ 2 := by ring
  linarith

/-- **Approximate Generalized Cauchy (AGC) decrease** on a closed convex set `P` in a real
Hilbert space: for `μ ∈ P`, `g` `L`-Lipschitz on `P` (`0 < L`), and trust-region radius `δ > 0`,
there exists `μ_agc ∈ P` with `‖μ_agc - μ‖ ≤ δ` achieving the Conn–Gould–Toint generalized
Cauchy decrease bound in terms of the unit-step projected-gradient residual
`r₁ := projectedGradientStep P (g μ) μ 1 - μ`:
`f μ - f μ_agc ≥ (1 / 2) * min (‖r₁‖ ^ 2 / max L 1) (δ * ‖r₁‖)`. -/
theorem exists_agcPoint_cauchyDecrease {P : Set E} (hclosed : IsClosed P)
    (hconv : Convex ℝ P) {f : E → ℝ} {g : E → E} {μ : E} {L : ℝ≥0} {δ : ℝ}
    (hμ : μ ∈ P) (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzOnWith L g P) (hδ : 0 < δ) :
    ∃ μ_agc ∈ P, ‖μ_agc - μ‖ ≤ δ ∧
      f μ - f μ_agc ≥ (1 / 2) *
        min (‖projectedGradientStep P (g μ) μ 1 - μ‖ ^ 2 / max (L : ℝ) 1)
          (δ * ‖projectedGradientStep P (g μ) μ 1 - μ‖) := by
  set r₁ := projectedGradientStep P (g μ) μ 1 - μ
  set χ := ‖r₁‖
  rcases eq_or_lt_of_le (norm_nonneg r₁) with hχ0 | _
  · refine ⟨μ, hμ, by simp [hδ.le], ?_⟩; rw [show χ = 0 from hχ0.symm]; simp
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  rcases le_or_gt χ δ with hχ_le | hδ_lt
  · set α := min (1 : ℝ) (1 / (L : ℝ))
    have hα_pos : 0 < α := lt_min one_pos (one_div_pos.mpr hL_real)
    have hα_one : α ≤ 1 := min_le_left _ _
    set μ_agc := projectedGradientStep P (g μ) μ α
    have hquad := ray_cauchy_quad_lower hclosed hconv hμ hf hL_pos hg hα_pos
      (min_le_right _ _) hα_one
    have hα_eq : α = 1 / max (L : ℝ) 1 := by
      dsimp only [α]
      rcases le_total (L : ℝ) 1 with hL1 | h1L
      · rw [max_eq_right hL1, div_one, min_eq_left ((one_le_div hL_real).mpr hL1)]
      · rw [max_eq_left h1L, min_eq_right (div_le_one_of_le₀ h1L hL_real.le)]
    have hlb : (1 / 2) * (χ ^ 2 / max (L : ℝ) 1) ≤ (α / (2 * (1 : ℝ) ^ 2)) * χ ^ 2 := by
      rw [hα_eq]; ring_nf; rfl
    have hmin_le : (1 / 2 : ℝ) * min (χ ^ 2 / max (L : ℝ) 1) (δ * χ) ≤
        (1 / 2) * (χ ^ 2 / max (L : ℝ) 1) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    exact ⟨μ_agc, mem_projectedGradientStep ⟨μ, hμ⟩ hclosed hconv (g μ) μ α,
      (norm_metricProj_sub_smul_mono hclosed hconv hμ (g μ) hα_pos hα_one).trans hχ_le, by linarith⟩
  · obtain ⟨α_δ, hα_δ_mem, hα_δ_pos, hα_δ_eq⟩ :=
      exists_ray_step_norm_eq hμ hδ one_pos hδ_lt
    set α := min α_δ (1 / (L : ℝ))
    have hα_pos : 0 < α := lt_min hα_δ_pos (one_div_pos.mpr hL_real)
    have hα_le_δ : α ≤ α_δ := min_le_left _ _
    have hα_one : α ≤ 1 := hα_le_δ.trans hα_δ_mem.2
    set μ_agc := projectedGradientStep P (g μ) μ α
    have hmem : μ_agc ∈ P := mem_projectedGradientStep ⟨μ, hμ⟩ hclosed hconv (g μ) μ α
    have hball : ‖μ_agc - μ‖ ≤ δ :=
      (norm_metricProj_sub_smul_mono hclosed hconv hμ (g μ) hα_pos hα_le_δ).trans hα_δ_eq.le
    rcases le_total α_δ (1 / (L : ℝ)) with hδL | hLδ
    · have hnorm_eq : ‖μ_agc - μ‖ = δ := by
        dsimp only [μ_agc, α]; rw [min_eq_left hδL]; exact hα_δ_eq
      have hlin := ray_cauchy_linear_lower hclosed hconv hμ hf hL_pos hg hα_pos
        (min_le_right _ _) hα_one hnorm_eq hδ
      have hmin_le : (1 / 2 : ℝ) * min (χ ^ 2 / max (L : ℝ) 1) (δ * χ) ≤
          (δ / (2 * (1 : ℝ))) * χ := by
        have h1 : min (χ ^ 2 / max (L : ℝ) 1) (δ * χ) ≤ δ * χ := min_le_right _ _
        linarith
      exact ⟨μ_agc, hmem, hball, by linarith⟩
    · have hα_eq : α = 1 / (L : ℝ) := min_eq_right hLδ
      have hquad := ray_cauchy_quad_lower hclosed hconv hμ hf hL_pos hg hα_pos
        (min_le_right _ _) hα_one
      have hdiv_M : χ ^ 2 / max (L : ℝ) 1 ≤ χ ^ 2 / (L : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg χ) hL_real (le_max_left (L : ℝ) 1)
      have hlb : (1 / 2) * (χ ^ 2 / max (L : ℝ) 1) ≤ (α / (2 * (1 : ℝ) ^ 2)) * χ ^ 2 := by
        rw [hα_eq]
        calc (1 / 2) * (χ ^ 2 / max (L : ℝ) 1)
            ≤ (1 / 2) * (χ ^ 2 / (L : ℝ)) := mul_le_mul_of_nonneg_left hdiv_M (by norm_num)
          _ = ((1 / (L : ℝ)) / (2 * (1 : ℝ) ^ 2)) * χ ^ 2 := by ring
      have hmin_le : (1 / 2 : ℝ) * min (χ ^ 2 / max (L : ℝ) 1) (δ * χ) ≤
          (1 / 2) * (χ ^ 2 / max (L : ℝ) 1) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      exact ⟨μ_agc, hmem, hball, by linarith⟩

/-- Scaled-step Approximate Generalized Cauchy (AGC) decrease in terms of Nesterov's `1 / L`
gradient-mapping residual `r_L := projectedGradientStep P (g μ) μ (1 / L) - μ`:
`f μ - f μ_agc ≥ (L / 2) * min (‖r_L‖ ^ 2) (δ * ‖r_L‖)` for all `L > 0` without `max L 1`. -/
theorem exists_agcPoint_cauchyDecrease_scaled {P : Set E} (hclosed : IsClosed P)
    (hconv : Convex ℝ P) {f : E → ℝ} {g : E → E} {μ : E} {L : ℝ≥0} {δ : ℝ}
    (hμ : μ ∈ P) (hf : ∀ x ∈ P, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzOnWith L g P) (hδ : 0 < δ) :
    ∃ μ_agc ∈ P, ‖μ_agc - μ‖ ≤ δ ∧
      f μ - f μ_agc ≥ ((L : ℝ) / 2) *
        min (‖projectedGradientStep P (g μ) μ (1 / (L : ℝ)) - μ‖ ^ 2)
          (δ * ‖projectedGradientStep P (g μ) μ (1 / (L : ℝ)) - μ‖) := by
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  set t₀ : ℝ := 1 / (L : ℝ)
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr hL_real
  set rL := projectedGradientStep P (g μ) μ t₀ - μ
  set χ := ‖rL‖
  rcases eq_or_lt_of_le (norm_nonneg rL) with hχ0 | _
  · refine ⟨μ, hμ, by simp [hδ.le], ?_⟩
    rw [show χ = 0 from hχ0.symm]; simp
  rcases le_or_gt χ δ with hχ_le | hδ_lt
  · have hquad := ray_cauchy_quad_lower hclosed hconv hμ hf hL_pos hg ht₀_pos le_rfl le_rfl
    have heq : ((L : ℝ) / 2) * χ ^ 2 = (t₀ / (2 * t₀ ^ 2)) * χ ^ 2 := by
      dsimp only [t₀]; field_simp [hL_real.ne']
    have hmin_le : ((L : ℝ) / 2) * min (χ ^ 2) (δ * χ) ≤ ((L : ℝ) / 2) * χ ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    exact ⟨projectedGradientStep P (g μ) μ t₀,
      mem_projectedGradientStep ⟨μ, hμ⟩ hclosed hconv (g μ) μ t₀, hχ_le, by linarith⟩
  · obtain ⟨α, hα_mem, hα_pos, hα_eq⟩ := exists_ray_step_norm_eq hμ hδ ht₀_pos hδ_lt
    have hlin := ray_cauchy_linear_lower hclosed hconv hμ hf hL_pos hg
      hα_pos hα_mem.2 hα_mem.2 hα_eq hδ
    have heq : ((L : ℝ) / 2) * (δ * χ) = (δ / (2 * t₀)) * χ := by
      dsimp only [t₀]; field_simp [hL_real.ne']
    have hmin_le : ((L : ℝ) / 2) * min (χ ^ 2) (δ * χ) ≤ ((L : ℝ) / 2) * (δ * χ) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    exact ⟨projectedGradientStep P (g μ) μ α,
      mem_projectedGradientStep ⟨μ, hμ⟩ hclosed hconv (g μ) μ α, hα_eq.le, by linarith⟩

/-- Unconstrained Approximate Generalized Cauchy (AGC) decrease on `P = Set.univ` directly in
terms of `‖projectedGradient Set.univ (g μ) μ‖`. -/
theorem exists_agcPoint_cauchyDecrease_univ {f : E → ℝ} {g : E → E} {μ : E}
    {L : ℝ≥0} {δ : ℝ} (hf : ∀ x, HasGradientAt f (g x) x)
    (hL_pos : 0 < L) (hg : LipschitzWith L g) (hδ : 0 < δ) :
    ∃ μ_agc : E, ‖μ_agc - μ‖ ≤ δ ∧
      f μ - f μ_agc ≥ (1 / 2) *
        min (‖projectedGradient Set.univ (g μ) μ‖ ^ 2 / (L : ℝ))
          (δ * ‖projectedGradient Set.univ (g μ) μ‖) := by
  have hL_real : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL_pos
  have hpg : projectedGradient Set.univ (g μ) μ = -g μ :=
    projectedGradient_eq_neg_of_sub_mem convex_univ (mem_univ μ) (mem_univ _)
  set gn := ‖projectedGradient Set.univ (g μ) μ‖
  have hgn : gn = ‖g μ‖ := by dsimp only [gn]; rw [hpg, norm_neg]
  rcases eq_or_lt_of_le (norm_nonneg (g μ)) with hg0 | hg_pos
  · refine ⟨μ, by simp [hδ.le], ?_⟩
    rw [show gn = 0 by rw [hgn, ← hg0]]; simp
  set α := min (1 / (L : ℝ)) (δ / gn)
  have hgn_pos : 0 < gn := hgn ▸ hg_pos
  have hα_pos : 0 < α := lt_min (one_div_pos.mpr hL_real) (div_pos hδ hgn_pos)
  set μ_agc := projectedGradientStep Set.univ (g μ) μ α
  have hstep : μ_agc - μ = -α • g μ := by
    simp only [μ_agc, projectedGradientStep_apply, metricProj_eq_self (mem_univ _),
      sub_sub_cancel_left, neg_smul]
  have hnorm_eq : ‖μ_agc - μ‖ = α * gn := by
    rw [hstep, norm_smul, norm_neg, Real.norm_of_nonneg hα_pos.le, hgn]
  have hball : ‖μ_agc - μ‖ ≤ δ := by
    rw [hnorm_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hgn_pos.le).trans
      (by rw [div_mul_cancel₀ _ hgn_pos.ne'])
  have hdec := sub_projectedGradientStep_le_of_lipschitzOn isClosed_univ convex_univ
    (mem_univ μ) (fun x _ ↦ hf x) hL_pos hg.lipschitzOnWith hα_pos (min_le_left _ _)
  have hlb : (1 / 2) * (α * gn ^ 2) ≤ (1 / (2 * α)) * ‖μ_agc - μ‖ ^ 2 := by
    rw [hnorm_eq]
    exact (show (1 / (2 * α)) * (α * gn) ^ 2 = (1 / 2) * (α * gn ^ 2) by
      field_simp [hα_pos.ne']).ge
  have hmin : (1 / 2 : ℝ) * min (gn ^ 2 / (L : ℝ)) (δ * gn) ≤ (1 / 2) * (α * gn ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    dsimp only [α]
    rcases le_total (1 / (L : ℝ)) (δ / gn) with h1 | h2
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by ring_nf; rfl)
    · rw [min_eq_right h2]
      exact (min_le_right _ _).trans
        (show (δ / gn) * gn ^ 2 = δ * gn by field_simp [hgn_pos.ne']).ge
  exact ⟨μ_agc, hball, by linarith⟩

/-- Sharpness counterexample on `[0, 1] ⊂ ℝ`: for `f x = -x` (`g x = -1`, `1`-Lipschitz on
`[0, 1]`), `μ = 9 / 10`, and `δ = 1`, the tangent-cone norm is `‖projectedGradient [0, 1] g μ‖ = 1`
(giving `(1 / 2) * min (1 ^ 2 / 1) (1 * 1) = 1 / 2`), whereas every feasible `μ_agc ∈ [0, 1]`
satisfies `f μ - f μ_agc ≤ 1 / 10 < 1 / 2`. -/
theorem exists_projectedGradient_cauchyDecrease_counterexample :
    let P : Set ℝ := Icc 0 1
    let f : ℝ → ℝ := fun x ↦ -x
    let g : ℝ → ℝ := fun _ ↦ -1
    let μ : ℝ := 9 / 10
    let L : ℝ≥0 := 1
    let δ : ℝ := 1
    IsClosed P ∧ Convex ℝ P ∧ μ ∈ P ∧ (∀ x ∈ P, HasGradientAt f (g x) x) ∧
      0 < L ∧ LipschitzOnWith L g P ∧ 0 < δ ∧
      (∀ μ_agc ∈ P, f μ - f μ_agc <
        (1 / 2) * min (‖projectedGradient P (g μ) μ‖ ^ 2 / (L : ℝ))
          (δ * ‖projectedGradient P (g μ) μ‖)) := by
  intro P f g μ L δ
  have hgrad : ∀ x ∈ P, HasGradientAt f (g x) x := fun x _ ↦
    ((hasDerivAt_id x).neg).hasGradientAt
  have hlip : LipschitzOnWith L g P := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _; simp only [g, dist_self]; positivity
  have hpg : projectedGradient P (g μ) μ = 1 := by
    rw [projectedGradient_def, show -g μ = (1 : ℝ) by norm_num]
    apply metricProj_eq_self
    have hmem : μ + (1 / 20 : ℝ) • (1 : ℝ) ∈ P := by
      dsimp only [P, μ]; constructor <;> norm_num
    exact radialCone_subset_bouligandTangentCone (convex_Icc 0 1)
      ⟨by norm_num, by norm_num⟩ ⟨⟨by norm_num, by norm_num⟩, 20, by norm_num,
        μ + (1 / 20 : ℝ) • (1 : ℝ), hmem, by norm_num⟩
  refine ⟨isClosed_Icc, convex_Icc 0 1, ⟨by norm_num, by norm_num⟩, hgrad,
    one_pos, hlip, one_pos, fun μ_agc hμ_agc ↦ ?_⟩
  rw [hpg]
  have hle1 : μ_agc ≤ 1 := hμ_agc.2
  simp only [f, μ, L, δ, Real.norm_eq_abs, abs_one, one_pow, NNReal.coe_one, div_one, mul_one,
    min_self]
  linarith

end ProjectedGradientRay

/-! ### Relaxed error-aware adaptive trust-region convergence and finite termination -/

section RelaxedAdaptiveTRConvergence

private lemma exists_submodule_stabilize {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h]
    [FiniteDimensional ℝ V_h] (V : ℕ → Submodule ℝ V_h) (hV : ∀ k, V k ≤ V (k + 1)) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → V (k + 1) = V k := by
  let d : ℕ → ℕ := fun k ↦ Module.finrank ℝ (V k)
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun k ↦ Submodule.finrank_mono (hV k)
  have hd_bdd : BddAbove (range d) :=
    ⟨Module.finrank ℝ V_h, by rintro _ ⟨k, rfl⟩; exact Submodule.finrank_le (V k)⟩
  obtain ⟨K, hK⟩ := Nat.sSup_mem (range_nonempty d) hd_bdd
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : d K ≤ d k := hd_mono hk
  have h2 : d k ≤ d K := hK ▸ le_csSup hd_bdd ⟨k, rfl⟩
  have h3 : d K ≤ d (k + 1) := hd_mono (hk.trans (Nat.le_succ k))
  have h4 : d (k + 1) ≤ d K := hK ▸ le_csSup hd_bdd ⟨k + 1, rfl⟩
  dsimp only [d] at h1 h2 h3 h4
  exact (Submodule.eq_of_le_of_finrank_eq (hV k) (by omega)).symm

private lemma exists_critical_of_relaxedAdaptiveTR_aux
    {E_P : Type*} [NormedAddCommGroup E_P]
    {P : Set E_P} (hP_ne : P.Nonempty) (hP_compact : IsCompact P)
    {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h] [FiniteDimensional ℝ V_h]
    (crit : (E_P → E_P) → E_P → ℝ) (hcrit_nonneg : ∀ g_fn x, 0 ≤ crit g_fn x)
    (g_fom : E_P → E_P) (V : ℕ → Submodule ℝ V_h)
    (f : ℕ → E_P → ℝ) (g : ℕ → E_P → E_P) (ε : ℕ → ℝ)
    (μ μ_agc : ℕ → E_P) (δ : ℕ → ℝ) {τ_foc : ℝ} (hτ_pos : 0 < τ_foc)
    (h_feas : ∀ k, μ k ∈ P ∧ μ_agc k ∈ P)
    (hδ_pos : ∀ k, 0 < δ k)
    (hε : IsFiniteCutoffRelaxation ε)
    (hV_mono : ∀ k, V k ≤ V (k + 1))
    (h_stab : ∀ k, V (k + 1) = V k → f (k + 1) = f k ∧ g (k + 1) = g k)
    (h_enrich : ∀ k, crit (g k) (μ (k + 1)) ≤ τ_foc →
      τ_foc < crit g_fom (μ (k + 1)) → V k < V (k + 1))
    (hf_cont : ∀ k, ContinuousOn (f k) P)
    (h_agc : ∃ κ > 0, ∀ k, f k (μ k) - f k (μ_agc k) ≥
      κ * min (crit (g k) (μ k) ^ 2) (δ k * crit (g k) (μ k)))
    (h_dec : ∀ k, f (k + 1) (μ (k + 1)) ≤ f k (μ_agc k) + ε k)
    (h_tr : ∃ δ_min > 0, ∃ c_r > 0, ∀ k, V (k + 1) = V k → ε k = 0 →
      δ (k + 1) ≥ δ k ∨ δ k ≥ min δ_min (c_r * crit (g k) (μ k))) :
    ∃ k : ℕ, crit g_fom (μ (k + 1)) ≤ τ_foc := by
  by_contra hnot; push Not at hnot
  obtain ⟨K_V, hK_V⟩ := exists_submodule_stabilize V hV_mono
  obtain ⟨K_ε, hK_ε⟩ := hε.2
  set K₀ := max K_V (K_ε + 1)
  have hV_tail : ∀ k ≥ K₀, V (k + 1) = V k := fun k hk ↦ hK_V k ((le_max_left _ _).trans hk)
  have hε_tail : ∀ k ≥ K₀, ε k = 0 := fun k hk ↦ hK_ε k ((le_max_right _ _).trans hk)
  have hfg_shift : ∀ m : ℕ, f (K₀ + m) = f K₀ ∧ g (K₀ + m) = g K₀ := fun m ↦ by
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      rw [← add_assoc]
      exact ⟨(h_stab _ (hV_tail _ (Nat.le_add_right _ _))).1.trans ih.1,
        (h_stab _ (hV_tail _ (Nat.le_add_right _ _))).2.trans ih.2⟩
  have hf_tail : ∀ k ≥ K₀, f k = f K₀ := fun k hk ↦ by
    rw [← Nat.add_sub_of_le hk]; exact (hfg_shift (k - K₀)).1
  have hg_tail : ∀ k ≥ K₀, g k = g K₀ := fun k hk ↦ by
    rw [← Nat.add_sub_of_le hk]; exact (hfg_shift (k - K₀)).2
  have hdec_tail : ∀ m : ℕ, f K₀ (μ (K₀ + (m + 1))) ≤ f K₀ (μ_agc (K₀ + m)) := fun m ↦ by
    have h := h_dec (K₀ + m); rw [add_assoc] at h
    rwa [hf_tail _ (Nat.le_add_right _ _), hf_tail _ (Nat.le_add_right _ _),
      hε_tail _ (Nat.le_add_right _ _), add_zero] at h
  obtain ⟨κ, hκ_pos, hκ_dec⟩ := h_agc
  obtain ⟨μ_min, _, hmin⟩ := hP_compact.exists_isMinOn hP_ne (hf_cont K₀)
  let u : ℕ → ℝ := fun m ↦ f K₀ (μ (K₀ + m))
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun m ↦ by
    have h1 := hdec_tail m
    have h2 : 0 ≤ f K₀ (μ (K₀ + m)) - f K₀ (μ_agc (K₀ + m)) := by
      have h := (mul_nonneg hκ_pos.le (le_min (sq_nonneg _)
        (mul_nonneg (hδ_pos (K₀ + m)).le (hcrit_nonneg _ _)))).trans (hκ_dec (K₀ + m))
      rwa [hf_tail _ (Nat.le_add_right _ _)] at h
    dsimp only [u]; linarith
  have hu_lim : Tendsto u atTop (𝓝 (⨅ m, u m)) := tendsto_atTop_ciInf hu_anti
    ⟨f K₀ μ_min, by rintro _ ⟨m, rfl⟩; exact hmin (h_feas (K₀ + m)).1⟩
  have hu_diff_lim : Tendsto (fun m ↦ (u m - u (m + 1)) / κ) atTop (𝓝 0) := by
    have h0 := hu_lim.sub ((tendsto_add_atTop_iff_nat 1).mpr hu_lim)
    simpa [sub_self] using h0.div_const κ
  have hpg_gt : ∀ m : ℕ, 1 ≤ m →
      τ_foc < crit (g K₀) (μ (K₀ + m)) := fun m hm ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hj0 : K₀ ≤ K₀ + j := Nat.le_add_right _ _
    have hnot_lt : ¬ (V (K₀ + j) < V (K₀ + j + 1)) := by
      rw [hV_tail (K₀ + j) hj0]; exact lt_irrefl _
    have hrom_gt : τ_foc < crit (g (K₀ + j)) (μ (K₀ + j + 1)) := by
      by_contra hle; push Not at hle; exact hnot_lt (h_enrich (K₀ + j) hle (hnot (K₀ + j)))
    rwa [hg_tail (K₀ + j) hj0, add_assoc] at hrom_gt
  have hδ_lim : Tendsto (fun m ↦ δ (K₀ + m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro r hr
    set r' := min (τ_foc ^ 2) (r * τ_foc)
    have hr'_pos : 0 < r' := lt_min (sq_pos_of_pos hτ_pos) (mul_pos hr hτ_pos)
    have hev_lt : ∀ᶠ m in atTop, (u m - u (m + 1)) / κ < r' := by
      filter_upwards [(Metric.tendsto_nhds.mp hu_diff_lim) r' hr'_pos] with m hm
      rw [Real.dist_eq, sub_zero] at hm; exact (le_abs_self _).trans_lt hm
    filter_upwards [eventually_ge_atTop 1, hev_lt] with m hm1 hm_lt
    have hm0 : K₀ ≤ K₀ + m := Nat.le_add_right _ _
    have hdec_m := hdec_tail m; have hagc_m := hκ_dec (K₀ + m)
    rw [hf_tail _ hm0, hg_tail _ hm0] at hagc_m
    have hpgm := hpg_gt m hm1
    have hmin_le : min (τ_foc ^ 2) (δ (K₀ + m) * τ_foc) ≤ (u m - u (m + 1)) / κ := by
      rw [le_div_iff₀ hκ_pos, mul_comm]
      have hmin_pg := min_le_min (pow_le_pow_left₀ hτ_pos.le hpgm.le 2)
        (mul_le_mul_of_nonneg_left hpgm.le (hδ_pos (K₀ + m)).le)
      exact (mul_le_mul_of_nonneg_left hmin_pg hκ_pos.le).trans (by dsimp only [u]; linarith)
    have hmin_eq : min (τ_foc ^ 2) (δ (K₀ + m) * τ_foc) = δ (K₀ + m) * τ_foc := by
      rcases min_cases (τ_foc ^ 2) (δ (K₀ + m) * τ_foc) with ⟨h, _⟩ | ⟨h, _⟩
      · have hlt := hmin_le.trans_lt (hm_lt.trans_le (min_le_left _ _)); linarith
      · exact h
    have hδτ_lt : δ (K₀ + m) * τ_foc < r * τ_foc := by
      rw [← hmin_eq]; exact hmin_le.trans_lt (hm_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos (K₀ + m))]
    exact (mul_lt_mul_iff_left₀ hτ_pos).mp hδτ_lt
  obtain ⟨δ_min, hδ_min, c_r, hc_r, h_safeguard⟩ := h_tr
  set η := min δ_min (c_r * τ_foc)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hδ_lim) η (lt_min hδ_min (mul_pos hc_r hτ_pos)))
  set M₁ := max M₀ 1
  have hδ_mono : ∀ n : ℕ, δ (K₀ + M₁) ≤ δ (K₀ + (M₁ + n)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      set j := K₀ + (M₁ + n)
      have hj0 : K₀ ≤ j := Nat.le_add_right _ _
      have hδj_lt : δ j < η := by
        have hd := hM₀ (M₁ + n) ((le_max_left M₀ 1).trans (Nat.le_add_right _ _))
        rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos j)] at hd
      have hpgj : τ_foc < crit (g j) (μ j) := by
        rw [hg_tail j hj0]; exact hpg_gt (M₁ + n) ((le_max_right M₀ 1).trans (Nat.le_add_right _ _))
      have hη_le := min_le_min (le_refl δ_min) (mul_le_mul_of_nonneg_left hpgj.le hc_r.le)
      rcases h_safeguard j (hV_tail j hj0) (hε_tail j hj0) with hge | hge
      · rw [show K₀ + (M₁ + (n + 1)) = j + 1 by omega]; exact ih.trans hge
      · exact absurd (hη_le.trans hge) (not_le_of_gt hδj_lt)
  have hδ_shift_lim : Tendsto (fun n ↦ δ (K₀ + (M₁ + n))) atTop (𝓝 0) := by
    simpa only [add_assoc, add_comm _ M₁] using (tendsto_add_atTop_iff_nat M₁).mpr hδ_lim
  exact absurd (hδ_pos (K₀ + M₁))
    (not_lt_of_ge (ge_of_tendsto hδ_shift_lim (Eventually.of_forall hδ_mono)))

/-- **Finite termination of relaxed error-aware adaptive trust-region optimization** at an
approximate FOM first-order critical point
(`‖projectedGradient P (g_fom (μ (k + 1))) (μ (k + 1))‖ ≤ τ_foc`)
on a nonempty compact subset `P` of a finite-dimensional real Hilbert space `E_P`. -/
theorem exists_fomCritical_of_relaxedAdaptiveTR
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {P : Set E_P} (hP_ne : P.Nonempty) (hP_compact : IsCompact P)
    {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h] [FiniteDimensional ℝ V_h]
    (g_fom : E_P → E_P) (V : ℕ → Submodule ℝ V_h)
    (f : ℕ → E_P → ℝ) (g : ℕ → E_P → E_P) (ε : ℕ → ℝ)
    (μ μ_agc : ℕ → E_P) (δ : ℕ → ℝ) {τ_foc : ℝ} (hτ_pos : 0 < τ_foc)
    (h_feas : ∀ k, μ k ∈ P ∧ μ_agc k ∈ P)
    (hδ_pos : ∀ k, 0 < δ k)
    (hε : IsFiniteCutoffRelaxation ε)
    (hV_mono : ∀ k, V k ≤ V (k + 1))
    (h_stab : ∀ k, V (k + 1) = V k → f (k + 1) = f k ∧ g (k + 1) = g k)
    (h_enrich : ∀ k, ‖projectedGradient P (g k (μ (k + 1))) (μ (k + 1))‖ ≤ τ_foc →
      τ_foc < ‖projectedGradient P (g_fom (μ (k + 1))) (μ (k + 1))‖ → V k < V (k + 1))
    (hf_cont : ∀ k, ContinuousOn (f k) P)
    (h_agc : ∃ κ > 0, ∀ k, f k (μ k) - f k (μ_agc k) ≥
      κ * min (‖projectedGradient P (g k (μ k)) (μ k)‖ ^ 2)
        (δ k * ‖projectedGradient P (g k (μ k)) (μ k)‖))
    (h_dec : ∀ k, f (k + 1) (μ (k + 1)) ≤ f k (μ_agc k) + ε k)
    (h_tr : ∃ δ_min > 0, ∃ c_r > 0, ∀ k, V (k + 1) = V k → ε k = 0 →
      δ (k + 1) ≥ δ k ∨ δ k ≥ min δ_min (c_r * ‖projectedGradient P (g k (μ k)) (μ k)‖)) :
    ∃ k : ℕ, ‖projectedGradient P (g_fom (μ (k + 1))) (μ (k + 1))‖ ≤ τ_foc :=
  exists_critical_of_relaxedAdaptiveTR_aux hP_ne hP_compact
    (fun g_fn x ↦ ‖projectedGradient P (g_fn x) x‖) (fun _ _ ↦ norm_nonneg _)
    g_fom V f g ε μ μ_agc δ hτ_pos h_feas hδ_pos hε hV_mono h_stab h_enrich hf_cont h_agc
    h_dec h_tr

/-- **Finite termination of relaxed adaptive trust-region optimization** in terms of the unit
projected-gradient criticality residual
`‖projectedGradientStep P (g_fom (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ ≤ τ_foc`. -/
theorem exists_fomCritical_projectedStep_of_relaxedAdaptiveTR
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {P : Set E_P} (hP_ne : P.Nonempty) (hP_compact : IsCompact P)
    {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h] [FiniteDimensional ℝ V_h]
    (g_fom : E_P → E_P) (V : ℕ → Submodule ℝ V_h)
    (f : ℕ → E_P → ℝ) (g : ℕ → E_P → E_P) (ε : ℕ → ℝ)
    (μ μ_agc : ℕ → E_P) (δ : ℕ → ℝ) {τ_foc : ℝ} (hτ_pos : 0 < τ_foc)
    (h_feas : ∀ k, μ k ∈ P ∧ μ_agc k ∈ P)
    (hδ_pos : ∀ k, 0 < δ k)
    (hε : IsFiniteCutoffRelaxation ε)
    (hV_mono : ∀ k, V k ≤ V (k + 1))
    (h_stab : ∀ k, V (k + 1) = V k → f (k + 1) = f k ∧ g (k + 1) = g k)
    (h_enrich : ∀ k,
      ‖projectedGradientStep P (g k (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ ≤ τ_foc →
      τ_foc < ‖projectedGradientStep P (g_fom (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ →
      V k < V (k + 1))
    (hf_cont : ∀ k, ContinuousOn (f k) P)
    (h_agc : ∃ κ > 0, ∀ k, f k (μ k) - f k (μ_agc k) ≥
      κ * min (‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖ ^ 2)
        (δ k * ‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖))
    (h_dec : ∀ k, f (k + 1) (μ (k + 1)) ≤ f k (μ_agc k) + ε k)
    (h_tr : ∃ δ_min > 0, ∃ c_r > 0, ∀ k, V (k + 1) = V k → ε k = 0 →
      δ (k + 1) ≥ δ k ∨
        δ k ≥ min δ_min (c_r * ‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖)) :
    ∃ k : ℕ, ‖projectedGradientStep P (g_fom (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ ≤ τ_foc :=
  exists_critical_of_relaxedAdaptiveTR_aux hP_ne hP_compact
    (fun g_fn x ↦ ‖projectedGradientStep P (g_fn x) x 1 - x‖) (fun _ _ ↦ norm_nonneg _)
    g_fom V f g ε μ μ_agc δ hτ_pos h_feas hδ_pos hε hV_mono h_stab h_enrich hf_cont h_agc
    h_dec h_tr

/-- **Finite termination from Lipschitz-gradient AGC comparison**: on a nonempty compact convex
set `P`, if each reduced surrogate `f k` has `L`-Lipschitz gradient `g k` on `P` and `μ_agc k`
achieves at least a fraction `c_agc > 0` of any trust-region-feasible reduction from `μ k`, then
`exists_agcPoint_cauchyDecrease` supplies the AGC lower bound automatically and guarantees finite
termination. -/
theorem exists_fomCritical_projectedStep_of_lipschitz_agc
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {P : Set E_P} (hP_ne : P.Nonempty) (hP_compact : IsCompact P) (hP_conv : Convex ℝ P)
    {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h] [FiniteDimensional ℝ V_h]
    (g_fom : E_P → E_P) (V : ℕ → Submodule ℝ V_h)
    (f : ℕ → E_P → ℝ) (g : ℕ → E_P → E_P) (ε : ℕ → ℝ)
    (μ μ_agc : ℕ → E_P) (δ : ℕ → ℝ) {τ_foc : ℝ} (hτ_pos : 0 < τ_foc)
    (h_feas : ∀ k, μ k ∈ P ∧ μ_agc k ∈ P)
    (hδ_pos : ∀ k, 0 < δ k)
    (hε : IsFiniteCutoffRelaxation ε)
    (hV_mono : ∀ k, V k ≤ V (k + 1))
    (h_stab : ∀ k, V (k + 1) = V k → f (k + 1) = f k ∧ g (k + 1) = g k)
    (h_enrich : ∀ k,
      ‖projectedGradientStep P (g k (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ ≤ τ_foc →
      τ_foc < ‖projectedGradientStep P (g_fom (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ →
      V k < V (k + 1))
    (hf_cont : ∀ k, ContinuousOn (f k) P)
    {L : ℝ≥0} (hL_pos : 0 < L)
    (hf_grad : ∀ k, ∀ x ∈ P, HasGradientAt (f k) (g k x) x)
    (hg_lip : ∀ k, LipschitzOnWith L (g k) P)
    {c_agc : ℝ} (hc_agc : 0 < c_agc)
    (h_agc_comp : ∀ k, ∀ μ_c ∈ P, ‖μ_c - μ k‖ ≤ δ k →
      c_agc * (f k (μ k) - f k μ_c) ≤ f k (μ k) - f k (μ_agc k))
    (h_dec : ∀ k, f (k + 1) (μ (k + 1)) ≤ f k (μ_agc k) + ε k)
    (h_tr : ∃ δ_min > 0, ∃ c_r > 0, ∀ k, V (k + 1) = V k → ε k = 0 →
      δ (k + 1) ≥ δ k ∨
        δ k ≥ min δ_min (c_r * ‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖)) :
    ∃ k : ℕ, ‖projectedGradientStep P (g_fom (μ (k + 1))) (μ (k + 1)) 1 - μ (k + 1)‖ ≤ τ_foc := by
  have hM_ge : (1 : ℝ) ≤ max (L : ℝ) 1 := le_max_right _ _
  have hM_pos : 0 < max (L : ℝ) 1 := lt_of_lt_of_le one_pos hM_ge
  have h_agc : ∃ κ > 0, ∀ k, f k (μ k) - f k (μ_agc k) ≥
      κ * min (‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖ ^ 2)
        (δ k * ‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖) := by
    refine ⟨c_agc / (2 * max (L : ℝ) 1), by positivity, fun k ↦ ?_⟩
    obtain ⟨μ_c, hμ_cP, hμ_c_ball, hμ_c_dec⟩ := exists_agcPoint_cauchyDecrease
      hP_compact.isClosed hP_conv (h_feas k).1 (hf_grad k) hL_pos (hg_lip k) (hδ_pos k)
    have hcomp := h_agc_comp k μ_c hμ_cP hμ_c_ball
    set r₁ := ‖projectedGradientStep P (g k (μ k)) (μ k) 1 - μ k‖
    have hmin_le : (1 / max (L : ℝ) 1) * min (r₁ ^ 2) (δ k * r₁) ≤
        min (r₁ ^ 2 / max (L : ℝ) 1) (δ k * r₁) := by
      refine le_min ?_ ?_
      · calc (1 / max (L : ℝ) 1) * min (r₁ ^ 2) (δ k * r₁)
            ≤ (1 / max (L : ℝ) 1) * r₁ ^ 2 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = r₁ ^ 2 / max (L : ℝ) 1 := by ring
      · have hinv_le : 1 / max (L : ℝ) 1 ≤ 1 := (div_le_one hM_pos).mpr hM_ge
        calc (1 / max (L : ℝ) 1) * min (r₁ ^ 2) (δ k * r₁)
            ≤ 1 * min (r₁ ^ 2) (δ k * r₁) :=
              mul_le_mul_of_nonneg_right hinv_le (le_min (sq_nonneg _)
                (mul_nonneg (hδ_pos k).le (norm_nonneg _)))
          _ ≤ δ k * r₁ := by rw [one_mul]; exact min_le_right _ _
    have hscaled : (c_agc / (2 * max (L : ℝ) 1)) * min (r₁ ^ 2) (δ k * r₁) ≤
        c_agc * ((1 / 2) * min (r₁ ^ 2 / max (L : ℝ) 1) (δ k * r₁)) := by
      have hrewrite : (c_agc / (2 * max (L : ℝ) 1)) * min (r₁ ^ 2) (δ k * r₁) =
          c_agc * ((1 / 2) * ((1 / max (L : ℝ) 1) * min (r₁ ^ 2) (δ k * r₁))) := by
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le (by norm_num)) hc_agc.le
    exact hscaled.trans ((mul_le_mul_of_nonneg_left hμ_c_dec hc_agc.le).trans hcomp)
  exact exists_fomCritical_projectedStep_of_relaxedAdaptiveTR hP_ne hP_compact g_fom V f g ε
    μ μ_agc δ hτ_pos h_feas hδ_pos hε hV_mono h_stab h_enrich hf_cont h_agc h_dec h_tr

/-- **Asymptotic cluster-point first-order criticality**: if `P` is a compact convex subset of a
real Hilbert space `E_P`, `g_fom` is continuous on `P`, and for every tolerance `τ > 0` there
exists `μ_τ ∈ P` with `‖projectedGradient P (g_fom μ_τ) μ_τ‖ ≤ τ`, then `P` contains an exact
first-order critical point `μ_bar` (`‖projectedGradient P (g_fom μ_bar) μ_bar‖ = 0`). -/
theorem exists_clusterPt_fomCritical_of_relaxedAdaptiveTR
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [CompleteSpace E_P]
    {P : Set E_P} (hP_compact : IsCompact P) (hP_conv : Convex ℝ P)
    {g_fom : E_P → E_P} (hg_cont : ContinuousOn g_fom P)
    (h_approx : ∀ τ : ℝ, 0 < τ → ∃ μ_τ ∈ P, ‖projectedGradient P (g_fom μ_τ) μ_τ‖ ≤ τ) :
    ∃ μ_bar ∈ P, ‖projectedGradient P (g_fom μ_bar) μ_bar‖ = 0 := by
  choose x hx_mem hx_le using fun n : ℕ ↦ h_approx (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨μ_bar, hμ_bar, φ, hφ_mono, hφ_lim⟩ := hP_compact.isSeqCompact hx_mem
  have hsub_mem : ∀ n : ℕ, x (φ n) ∈ P := fun n ↦ hx_mem (φ n)
  have hg_lim : Tendsto (fun n ↦ g_fom (x (φ n))) atTop (𝓝 (g_fom μ_bar)) :=
    (hg_cont.continuousWithinAt hμ_bar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall hsub_mem))
  have hpg_lim : Tendsto (fun n ↦ ‖projectedGradient P (g_fom (x (φ n))) (x (φ n))‖)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnat : n + 1 ≤ φ n + 1 := Nat.add_le_add_right (hφ_mono.id_le n) 1
    exact (hx_le (φ n)).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat))
  have hzero := projectedGradient_eq_zero_of_tendsto_zero hP_conv hμ_bar
    (Eventually.of_forall hsub_mem) hφ_lim hg_lim hpg_lim
  exact ⟨μ_bar, hμ_bar, by rw [hzero, norm_zero]⟩

/-- Family corollary combining `exists_fomCritical_of_relaxedAdaptiveTR` and
`exists_clusterPt_fomCritical_of_relaxedAdaptiveTR` across tolerances `τ > 0`. -/
theorem exists_clusterPt_fomCritical_of_relaxedAdaptiveTR_family
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {P : Set E_P} (hP_ne : P.Nonempty) (hP_compact : IsCompact P) (hP_conv : Convex ℝ P)
    {V_h : Type*} [AddCommGroup V_h] [Module ℝ V_h] [FiniteDimensional ℝ V_h]
    (g_fom : E_P → E_P) (hg_cont : ContinuousOn g_fom P)
    (h_runs : ∀ τ : ℝ, 0 < τ → ∃ (V : ℕ → Submodule ℝ V_h) (f : ℕ → E_P → ℝ)
      (g : ℕ → E_P → E_P) (ε : ℕ → ℝ) (μ μ_agc : ℕ → E_P) (δ : ℕ → ℝ),
      (∀ k, μ k ∈ P ∧ μ_agc k ∈ P) ∧ (∀ k, 0 < δ k) ∧
      IsFiniteCutoffRelaxation ε ∧ (∀ k, V k ≤ V (k + 1)) ∧
      (∀ k, V (k + 1) = V k → f (k + 1) = f k ∧ g (k + 1) = g k) ∧
      (∀ k, ‖projectedGradient P (g k (μ (k + 1))) (μ (k + 1))‖ ≤ τ →
        τ < ‖projectedGradient P (g_fom (μ (k + 1))) (μ (k + 1))‖ → V k < V (k + 1)) ∧
      (∀ k, ContinuousOn (f k) P) ∧
      (∃ κ > 0, ∀ k, f k (μ k) - f k (μ_agc k) ≥
        κ * min (‖projectedGradient P (g k (μ k)) (μ k)‖ ^ 2)
          (δ k * ‖projectedGradient P (g k (μ k)) (μ k)‖)) ∧
      (∀ k, f (k + 1) (μ (k + 1)) ≤ f k (μ_agc k) + ε k) ∧
      (∃ δ_min > 0, ∃ c_r > 0, ∀ k, V (k + 1) = V k → ε k = 0 →
        δ (k + 1) ≥ δ k ∨ δ k ≥ min δ_min (c_r * ‖projectedGradient P (g k (μ k)) (μ k)‖))) :
    ∃ μ_bar ∈ P, ‖projectedGradient P (g_fom μ_bar) μ_bar‖ = 0 := by
  refine exists_clusterPt_fomCritical_of_relaxedAdaptiveTR hP_compact hP_conv hg_cont fun τ hτ ↦ ?_
  obtain ⟨V, f, g, ε, μ, μ_agc, δ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h_runs τ hτ
  obtain ⟨k, hk⟩ := exists_fomCritical_of_relaxedAdaptiveTR hP_ne hP_compact
    g_fom V f g ε μ μ_agc δ hτ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨μ (k + 1), (h1 (k + 1)).1, hk⟩

/-- **Asymptotic cluster-point first-order criticality for projected-step residuals**: if `P` is a
compact convex subset of a real Hilbert space `E_P`, `g_fom` is continuous on `P`, and for every
tolerance `τ > 0` there exists `μ_τ ∈ P` with
`‖projectedGradientStep P (g_fom μ_τ) μ_τ 1 - μ_τ‖ ≤ τ`, then `P` contains an exact first-order
critical point `μ_bar ∈ P` satisfying all three equivalent stationarity characterizations. -/
theorem exists_clusterPt_fomCritical_projectedStep_of_relaxedAdaptiveTR
    {E_P : Type*} [NormedAddCommGroup E_P] [InnerProductSpace ℝ E_P] [CompleteSpace E_P]
    {P : Set E_P} (hP_compact : IsCompact P) (hP_conv : Convex ℝ P)
    {g_fom : E_P → E_P} (hg_cont : ContinuousOn g_fom P)
    (h_approx : ∀ τ : ℝ, 0 < τ →
      ∃ μ_τ ∈ P, ‖projectedGradientStep P (g_fom μ_τ) μ_τ 1 - μ_τ‖ ≤ τ) :
    ∃ μ_bar ∈ P,
      projectedGradientStep P (g_fom μ_bar) μ_bar 1 - μ_bar = 0 ∧
      projectedGradient P (g_fom μ_bar) μ_bar = 0 ∧
      (∀ ν ∈ P, 0 ≤ ⟪g_fom μ_bar, ν - μ_bar⟫_ℝ) := by
  choose x hx_mem hx_le using fun n : ℕ ↦ h_approx (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨μ_bar, hμ_bar, φ, hφ_mono, hφ_lim⟩ := hP_compact.isSeqCompact hx_mem
  have hsub_mem : ∀ n : ℕ, x (φ n) ∈ P := fun n ↦ hx_mem (φ n)
  have hg_lim : Tendsto (fun n ↦ g_fom (x (φ n))) atTop (𝓝 (g_fom μ_bar)) :=
    (hg_cont.continuousWithinAt hμ_bar).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall hsub_mem))
  have hstep_lim :
      Tendsto (fun n ↦ ‖projectedGradientStep P (g_fom (x (φ n))) (x (φ n)) 1 - x (φ n)‖)
        atTop (𝓝 ‖projectedGradientStep P (g_fom μ_bar) μ_bar 1 - μ_bar‖) := by
    simp only [projectedGradientStep_apply, one_smul]
    exact (((continuous_metricProj P).continuousAt.tendsto.comp
      (hφ_lim.sub hg_lim)).sub hφ_lim).norm
  have hzero_lim :
      Tendsto (fun n ↦ ‖projectedGradientStep P (g_fom (x (φ n))) (x (φ n)) 1 - x (φ n)‖)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnat : n + 1 ≤ φ n + 1 := Nat.add_le_add_right (hφ_mono.id_le n) 1
    exact (hx_le (φ n)).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat))
  have hnorm0 : ‖projectedGradientStep P (g_fom μ_bar) μ_bar 1 - μ_bar‖ = 0 :=
    tendsto_nhds_unique hstep_lim hzero_lim
  have hstep0 : projectedGradientStep P (g_fom μ_bar) μ_bar 1 - μ_bar = 0 :=
    norm_eq_zero.mp hnorm0
  have hfix : metricProj P (μ_bar - g_fom μ_bar) = μ_bar := by
    have hsub := hstep0
    simp only [projectedGradientStep_apply, one_smul] at hsub
    exact sub_eq_zero.mp hsub
  have htfae := criticality_tfae hP_compact.isClosed hP_conv hμ_bar (g_fom μ_bar)
  exact ⟨μ_bar, hμ_bar, hstep0, (htfae.out 1 4).mp hfix, (htfae.out 1 2).mp hfix⟩

end RelaxedAdaptiveTRConvergence

/-! ### Nontrivial `EuclideanSpace ℝ (Fin 2)` witnesses -/

section Witnesses

/-- The closed parameter box `[1, 4]²` inside `EuclideanSpace ℝ (Fin 2)`. -/
def boxOneFour : Set (EuclideanSpace ℝ (Fin 2)) := productSet (fun _ : Fin 2 ↦ Icc (1 : ℝ) 4)

/-- Definitional unfolding of `Optimization.boxOneFour`. -/
theorem boxOneFour_def : boxOneFour = productSet (fun _ : Fin 2 ↦ Icc (1 : ℝ) 4) := rfl

/-- Membership characterization for `Optimization.boxOneFour`. -/
@[simp, grind =]
theorem mem_boxOneFour_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boxOneFour ↔ ∀ i : Fin 2, 1 ≤ x i ∧ x i ≤ 4 := Iff.rfl

private lemma isClosed_boxOneFour : IsClosed boxOneFour := isClosed_productSet fun _ ↦ isClosed_Icc

private lemma convex_boxOneFour : Convex ℝ boxOneFour :=
  convex_productSet fun _ ↦ convex_Icc (1 : ℝ) 4

private lemma isCompact_boxOneFour : IsCompact boxOneFour := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_boxOneFour ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨8, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 8 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 := hx 0; have h1 := hx 1; nlinarith [h0.1, h0.2, h1.1, h1.2]
  nlinarith [norm_nonneg x]

private lemma norm_fin2_eq_of_nonneg (a b r : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hr : 0 ≤ r) (h0 : x 0 = a) (h1 : x 1 = b) (hsq : a ^ 2 + b ^ 2 = r ^ 2) : ‖x‖ = r := by
  have hnorm_sq : ‖x‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0, h1, hsq]
  nlinarith [norm_nonneg x]

private noncomputable abbrev witnessFomObj (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((μ 0 - 2) ^ 2 + (μ 1 - 3) ^ 2)

private abbrev witnessFomGrad (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ 0 - 2, μ 1 - 3]

private noncomputable abbrev witnessRomObj (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (μ 0 - 2) ^ 2

private abbrev witnessRomGrad (μ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ 0 - 2, (0 : ℝ)]

private lemma continuousOn_witnessRomObj : ContinuousOn witnessRomObj boxOneFour :=
  (continuous_const.mul
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).pow 2)).continuousOn

private lemma continuousOn_witnessFomObj : ContinuousOn witnessFomObj boxOneFour :=
  (continuous_const.mul
    ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).sub continuous_const).pow 2).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub
        continuous_const).pow 2))).continuousOn

private lemma witness_pg_norm_eq {x g : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boxOneFour)
    (hsub : x - g ∈ boxOneFour) (a b r : ℝ) (hr : 0 ≤ r) (h0 : (-g) 0 = a) (h1 : (-g) 1 = b)
    (hsq : a ^ 2 + b ^ 2 = r ^ 2) : ‖projectedGradient boxOneFour g x‖ = r := by
  rw [projectedGradient_eq_neg_of_sub_mem convex_boxOneFour hx hsub]
  exact norm_fin2_eq_of_nonneg a b r hr h0 h1 hsq

/-- **Nontrivial `EuclideanSpace ℝ (Fin 2)` witness and sharpness counterexample** on `[1, 4]²`:
1. *Positive finite-termination witness*: with true objective
   `f_fom μ = (1 / 2) * ((μ 0 - 2) ^ 2 + (μ 1 - 3) ^ 2)` (minimizer `(2, 3) ∈ interior [1, 4]²`),
   strictly nested subspaces `V 0 < V 1 = ⊤`, a posteriori error bound
   `IsErrorBoundedOn f_fom (f 0) Δ boxOneFour`, and nonzero finite-cutoff relaxation
   `ε 0 = 5 / 4` (`ε k = 0` for `k ≥ 1`), all hypotheses of
   `exists_fomCritical_of_relaxedAdaptiveTR` hold and the iterates terminate at `k = 1` with
   `μ 2 = (2, 3)` (`‖projectedGradient boxOneFour (g_fom (μ 2)) (μ 2)‖ = 0 ≤ 1 / 4`).
2. *Sharpness when FOM enrichment is omitted*: keeping `V k = V 0` fixed for all `k` satisfies
   all hypotheses except FOM enrichment (`V k < V (k + 1)`), and stalls forever at the
   ROM-critical boundary point `(2, 1)` with
   `‖projectedGradient boxOneFour (g_fom (μ (k + 1))) (μ (k + 1))‖ = 2 > 1 / 2` for all `k`. -/
theorem exists_relaxedAdaptiveTR_witness_fin2 :
    let P := boxOneFour
    let f_fom : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun μ ↦ (1 / 2 : ℝ) * ((μ 0 - 2) ^ 2 + (μ 1 - 3) ^ 2)
    let g_fom : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun μ ↦ WithLp.toLp 2 ![μ 0 - 2, μ 1 - 3]
    let Δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun μ ↦ (1 / 2 : ℝ) * (μ 1 - 3) ^ 2
    let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)}
    let V_pos : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun k ↦ if k = 0 then V₀ else ⊤
    let f_pos : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦
      if k = 0 then fun μ ↦ (1 / 2 : ℝ) * (μ 0 - 2) ^ 2 else f_fom
    let g_pos : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then fun μ ↦ WithLp.toLp 2 ![μ 0 - 2, (0 : ℝ)] else g_fom
    let ε_pos : ℕ → ℝ := fun k ↦ if k = 0 then 5 / 4 else 0
    let μ_pos : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 ![(3 : ℝ), 1]
      else if k = 1 then WithLp.toLp 2 ![(2 : ℝ), 3 / 2] else WithLp.toLp 2 ![(2 : ℝ), 3]
    let μ_agc_pos : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then WithLp.toLp 2 ![(2 : ℝ), 1] else WithLp.toLp 2 ![(2 : ℝ), 3]
    let δ_pos : ℕ → ℝ := fun _ ↦ 1
    (IsErrorBoundedOn f_fom (f_pos 0) Δ P ∧ V_pos 0 < V_pos 1 ∧
      (∀ k, μ_pos k ∈ P ∧ μ_agc_pos k ∈ P) ∧ (∀ k, 0 < δ_pos k) ∧
      IsFiniteCutoffRelaxation ε_pos ∧ (∀ k, V_pos k ≤ V_pos (k + 1)) ∧
      (∀ k, V_pos (k + 1) = V_pos k → f_pos (k + 1) = f_pos k ∧ g_pos (k + 1) = g_pos k) ∧
      (∀ k, ‖projectedGradient P (g_pos k (μ_pos (k + 1))) (μ_pos (k + 1))‖ ≤ 1 / 4 →
        (1 / 4 : ℝ) < ‖projectedGradient P (g_fom (μ_pos (k + 1))) (μ_pos (k + 1))‖ →
        V_pos k < V_pos (k + 1)) ∧
      (∀ k, ContinuousOn (f_pos k) P) ∧
      (∃ κ > 0, ∀ k, f_pos k (μ_pos k) - f_pos k (μ_agc_pos k) ≥
        κ * min (‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖ ^ 2)
          (δ_pos k * ‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖)) ∧
      (∀ k, f_pos (k + 1) (μ_pos (k + 1)) ≤ f_pos k (μ_agc_pos k) + ε_pos k) ∧
      (∃ δ_min > 0, ∃ c_r > 0, ∀ k, V_pos (k + 1) = V_pos k → ε_pos k = 0 →
        δ_pos (k + 1) ≥ δ_pos k ∨
          δ_pos k ≥ min δ_min (c_r * ‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖)) ∧
      ‖projectedGradient P (g_fom (μ_pos 2)) (μ_pos 2)‖ = 0 ∧
      (∃ k : ℕ, ‖projectedGradient P (g_fom (μ_pos (k + 1))) (μ_pos (k + 1))‖ ≤ 1 / 4)) ∧
    (∃ (V_st : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (f_st : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g_st : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ε_st : ℕ → ℝ) (μ_st μ_agc_st : ℕ → EuclideanSpace ℝ (Fin 2)) (δ_st : ℕ → ℝ),
      (∀ k, μ_st k ∈ P ∧ μ_agc_st k ∈ P) ∧ (∀ k, 0 < δ_st k) ∧
      IsFiniteCutoffRelaxation ε_st ∧ (∀ k, V_st k ≤ V_st (k + 1)) ∧
      (∀ k, V_st (k + 1) = V_st k → f_st (k + 1) = f_st k ∧ g_st (k + 1) = g_st k) ∧
      (∀ k, ContinuousOn (f_st k) P) ∧
      (∃ κ > 0, ∀ k, f_st k (μ_st k) - f_st k (μ_agc_st k) ≥
        κ * min (‖projectedGradient P (g_st k (μ_st k)) (μ_st k)‖ ^ 2)
          (δ_st k * ‖projectedGradient P (g_st k (μ_st k)) (μ_st k)‖)) ∧
      (∀ k, f_st (k + 1) (μ_st (k + 1)) ≤ f_st k (μ_agc_st k) + ε_st k) ∧
      (∃ δ_min > 0, ∃ c_r > 0, ∀ k, V_st (k + 1) = V_st k → ε_st k = 0 →
        δ_st (k + 1) ≥ δ_st k ∨
          δ_st k ≥ min δ_min (c_r * ‖projectedGradient P (g_st k (μ_st k)) (μ_st k)‖)) ∧
      (∀ k : ℕ, (1 / 2 : ℝ) <
        ‖projectedGradient P (g_fom (μ_st (k + 1))) (μ_st (k + 1))‖)) := by
  intro P f_fom g_fom Δ V₀ V_pos f_pos g_pos ε_pos μ_pos μ_agc_pos δ_pos
  have hP_ne : P.Nonempty := ⟨WithLp.toLp 2 ![(2 : ℝ), 3], fun i ↦ by fin_cases i <;> norm_num⟩
  have herr : IsErrorBoundedOn f_fom (f_pos 0) Δ P := fun x _ ↦ by
    have hsub : f_fom x - f_pos 0 x = (1 / 2 : ℝ) * (x 1 - 3) ^ 2 := by
      simp only [f_fom, f_pos, ↓reduceIte]; ring
    rw [hsub, abs_of_nonneg (by positivity)]
  have hV_lt : V_pos 0 < V_pos 1 := by
    change V₀ < ⊤; rw [lt_top_iff_ne_top]; intro htop
    have he₁ : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ V₀ := htop ▸ trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he₁
    have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1; simp at h1
  have hε_pos : IsFiniteCutoffRelaxation ε_pos :=
    ⟨fun k ↦ by by_cases hk : k = 0 <;> simp [ε_pos, hk]; norm_num,
      ⟨0, fun k hk ↦ by simp [ε_pos, Nat.ne_of_gt hk]⟩⟩
  have hfeas_pos : ∀ k, μ_pos k ∈ P ∧ μ_agc_pos k ∈ P := fun k ↦ by
    rcases k with _ | _ | k <;> exact ⟨fun i ↦ by fin_cases i <;> norm_num [μ_pos],
      fun i ↦ by fin_cases i <;> norm_num [μ_agc_pos]⟩
  have hδ_pos' : ∀ k, 0 < δ_pos k := fun _ ↦ one_pos
  have hV_mono : ∀ k, V_pos k ≤ V_pos (k + 1) := fun k ↦ by
    rcases k with _ | k <;> simp [V_pos]
  have h_stab : ∀ k, V_pos (k + 1) = V_pos k → f_pos (k + 1) = f_pos k ∧ g_pos (k + 1) = g_pos k :=
    fun k hk ↦ by
      rcases k with _ | k
      · exact absurd hk.symm hV_lt.ne
      · simp [f_pos, g_pos]
  have h_enrich : ∀ k, ‖projectedGradient P (g_pos k (μ_pos (k + 1))) (μ_pos (k + 1))‖ ≤ 1 / 4 →
      (1 / 4 : ℝ) < ‖projectedGradient P (g_fom (μ_pos (k + 1))) (μ_pos (k + 1))‖ →
      V_pos k < V_pos (k + 1) := fun k hle _ ↦ by
    rcases k with _ | k
    · exact hV_lt
    · have hg_eq : g_pos (k + 1) = g_fom := ite_eq_right (Nat.succ_ne_zero k)
      rw [hg_eq] at hle; linarith
  have hf_cont : ∀ k, ContinuousOn (f_pos k) P := fun k ↦ by
    rcases k with _ | k
    · exact continuousOn_witnessRomObj
    · exact continuousOn_witnessFomObj
  have h_agc : ∃ κ > 0, ∀ k, f_pos k (μ_pos k) - f_pos k (μ_agc_pos k) ≥
      κ * min (‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖ ^ 2)
        (δ_pos k * ‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖) :=
    ⟨1 / 2, by norm_num, fun k ↦ by
      rcases k with _ | _ | k
      · rw [witness_pg_norm_eq (hfeas_pos 0).1
          (fun i ↦ by fin_cases i <;> norm_num [μ_pos, g_pos]) (-1) 0 1
          (by norm_num) (by norm_num [μ_pos, g_pos])
          (by norm_num [μ_pos, g_pos]) (by norm_num)]
        norm_num [f_pos, μ_pos, μ_agc_pos, δ_pos]
      · rw [witness_pg_norm_eq (hfeas_pos 1).1
          (fun i ↦ by fin_cases i <;> norm_num [μ_pos, g_pos, g_fom]) 0 (3 / 2) (3 / 2)
          (by norm_num) (by norm_num [μ_pos, g_pos, g_fom])
          (by norm_num [μ_pos, g_pos, g_fom]) (by norm_num)]
        norm_num [f_pos, f_fom, μ_pos, μ_agc_pos, δ_pos]
      · have hg0 : g_pos (k + 2) (μ_pos (k + 2)) = 0 := by
          ext i; fin_cases i <;> norm_num [g_pos, g_fom, μ_pos]
        rw [hg0, projectedGradient_zero, norm_zero]; norm_num [f_pos, f_fom, μ_pos, μ_agc_pos]⟩
  have h_dec : ∀ k, f_pos (k + 1) (μ_pos (k + 1)) ≤ f_pos k (μ_agc_pos k) + ε_pos k := fun k ↦ by
    rcases k with _ | _ | k <;> norm_num [f_pos, f_fom, μ_pos, μ_agc_pos, ε_pos]
  have h_tr : ∃ δ_min > 0, ∃ c_r > 0, ∀ k, V_pos (k + 1) = V_pos k → ε_pos k = 0 →
      δ_pos (k + 1) ≥ δ_pos k ∨
        δ_pos k ≥ min δ_min (c_r * ‖projectedGradient P (g_pos k (μ_pos k)) (μ_pos k)‖) :=
    ⟨1, one_pos, 1, one_pos, fun _ _ _ ↦ Or.inl le_rfl⟩
  have hnorm2 : ‖projectedGradient P (g_fom (μ_pos 2)) (μ_pos 2)‖ = 0 := by
    have hg0 : g_fom (μ_pos 2) = 0 := by
      ext i; fin_cases i <;> norm_num [g_fom, μ_pos]
    rw [hg0, projectedGradient_zero, norm_zero]
  have hterm := exists_fomCritical_of_relaxedAdaptiveTR hP_ne isCompact_boxOneFour
    g_fom V_pos f_pos g_pos ε_pos μ_pos μ_agc_pos δ_pos (τ_foc := 1 / 4)
    (by norm_num) hfeas_pos hδ_pos' hε_pos hV_mono h_stab h_enrich hf_cont h_agc h_dec h_tr
  refine ⟨⟨herr, hV_lt, hfeas_pos, hδ_pos', hε_pos, hV_mono, h_stab, h_enrich, hf_cont, h_agc,
    h_dec, h_tr, hnorm2, hterm⟩, ?_⟩
  let μ_st : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(2 : ℝ), 1]
  have hμ_st_mem : ∀ k, μ_st k ∈ P := fun _ i ↦ by fin_cases i <;> norm_num [μ_st]
  have hg_st_zero : witnessRomGrad (WithLp.toLp 2 ![(2 : ℝ), 1]) = 0 := by
    ext i; fin_cases i <;> norm_num
  refine ⟨fun _ ↦ V₀, fun _ ↦ witnessRomObj, fun _ ↦ witnessRomGrad, fun _ ↦ 0,
    μ_st, μ_st, fun _ ↦ 1, fun k ↦ ⟨hμ_st_mem k, hμ_st_mem k⟩, fun _ ↦ one_pos,
    ⟨fun _ ↦ le_rfl, ⟨0, fun _ _ ↦ rfl⟩⟩, fun _ ↦ le_rfl, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun _ ↦ continuousOn_witnessRomObj,
    ⟨1 / 2, by norm_num, fun _ ↦ by
      simp only [μ_st, hg_st_zero, projectedGradient_zero, norm_zero]; norm_num⟩,
    fun _ ↦ by norm_num [witnessRomObj, μ_st],
    ⟨1, one_pos, 1, one_pos, fun _ _ _ ↦ Or.inl le_rfl⟩, fun k ↦ ?_⟩
  rw [witness_pg_norm_eq (hμ_st_mem (k + 1)) (fun i ↦ by fin_cases i <;> norm_num [μ_st, g_fom])
    0 2 2 (by norm_num) (by norm_num [μ_st, g_fom]) (by norm_num [μ_st, g_fom]) (by norm_num)]
  norm_num

end Witnesses

end Optimization
