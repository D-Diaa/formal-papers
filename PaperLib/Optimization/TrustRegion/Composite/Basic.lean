module

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Composite Linearized Models, Sharp Minima, and Sublevel Regularity

Foundational primitives and compact-sublevel regularity for composite trust-region optimization
`min_z ψ (G z)` where `G : E → F` is smooth between real normed spaces and `ψ : F → ℝ` is convex:

- **Linearized composite model (`PaperLib.CompositeTrustRegion.compLinearModel`)**:
  `ψ (G z + fderiv ℝ G z d)`, convexity in `d`, continuity, and attainment on nonempty compact
  sets (and finite-dimensional trust-region closed balls).
- **Linearized sharp growth and local sharp minima**:
  `PaperLib.CompositeTrustRegion.HasLinearizedGrowth` and
  `PaperLib.CompositeTrustRegion.HasSharpMinOn`, with direct derivation of `HasSharpMinOn` from
  `HasLinearizedGrowth` under Fréchet differentiability of `G` and local Lipschitz continuity of
  `ψ`.
- **Trust-region predicted decrease, actual decrease, and acceptance ratio**:
  `PaperLib.CompositeTrustRegion.compTrPredDec`,
  `PaperLib.CompositeTrustRegion.compTrActualDec`, and
  `PaperLib.CompositeTrustRegion.compTrRatio`.
- **Compact-sublevel regularity**: monotone sublevel invariance, compact Lipschitz bounds for `G`
  (`ContDiff ℝ 1 G`) and `ψ` (continuous convex, or convex in finite dimension), uniform continuity
  and norm boundedness of `fderiv ℝ G` on compact sets, and Lipschitz `fderiv ℝ G` under local
  Lipschitz derivative / $C^2$.

## Main definitions

- `PaperLib.CompositeTrustRegion.compLinearModel`: linearized composite model
  `ψ (G z + fderiv ℝ G z d)`.
- `PaperLib.CompositeTrustRegion.HasLinearizedGrowth`: linearized sharp growth at `zBar`.
- `PaperLib.CompositeTrustRegion.HasSharpMinOn`: local sharp minimum on a closed ball.
- `PaperLib.CompositeTrustRegion.compTrActualDec`,
  `PaperLib.CompositeTrustRegion.compTrPredDec`,
  `PaperLib.CompositeTrustRegion.compTrRatio`: actual/predicted decreases and acceptance ratio.

## Main results

- `PaperLib.CompositeTrustRegion.convexOn_compLinearModel`,
  `PaperLib.CompositeTrustRegion.continuous_compLinearModel`,
  `PaperLib.CompositeTrustRegion.exists_isMinOn_compLinearModel`,
  `PaperLib.CompositeTrustRegion.exists_isMinOn_compLinearModel_closedBall`.
- `PaperLib.CompositeTrustRegion.hasSharpMinOn_of_hasLinearizedGrowth`,
  `PaperLib.CompositeTrustRegion.hasSharpMinOn_of_hasLinearizedGrowth_of_contDiffAt`.
- `PaperLib.CompositeTrustRegion.compTrPredDec_nonneg_of_isMinOn`,
  `PaperLib.CompositeTrustRegion.compTrRatio_sub_one_eq_of_ne_zero`.
- `PaperLib.CompositeTrustRegion.sublevelSet_nonincreasing_mem`,
  `PaperLib.CompositeTrustRegion.exists_lipschitzOnWith_of_contDiff_of_isCompact`,
  `PaperLib.CompositeTrustRegion.exists_lipschitzOnWith_convex_of_continuous_of_isCompact`,
  `PaperLib.CompositeTrustRegion.exists_lipschitzOnWith_convex_finiteDim_of_isCompact`,
  `PaperLib.CompositeTrustRegion.uniformContinuousOn_fderiv_of_contDiff_of_isCompact`,
  `PaperLib.CompositeTrustRegion.bddAbove_norm_fderiv_of_contDiff_of_isCompact`,
  `PaperLib.CompositeTrustRegion.exists_lipschitzOnWith_fderiv_of_locallyLipschitz_of_isCompact`,
  `PaperLib.CompositeTrustRegion.exists_lipschitzOnWith_fderiv_of_contDiff_two_of_isCompact`.

## References

- J. V. Burke, *Descent methods for composite nondifferentiable optimization problems*,
  Mathematical Programming 33 (1985), DOI: 10.1007/bf01584377.
- J. V. Burke, *An Exact Penalization Viewpoint of Constrained Optimization*,
  SIAM Journal on Control and Optimization 29 (1991), DOI: 10.1137/0329054.
- A. R. Conn, N. I. M. Gould, and P. L. Toint, *Trust Region Methods*, SIAM (2000),
  DOI: 10.1137/1.9780898719857.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer (2006),
  DOI: 10.1007/978-0-387-40065-5.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  DOI: 10.1007/978-3-642-02431-3.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace PaperLib.CompositeTrustRegion

/-! ### Linearized composite model, sharp growth, and acceptance ratio -/

section ModelsAndGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearized composite model `M(z, d) = ψ (G z + fderiv ℝ G z d)` at base point `z` and step
`d`. -/
@[expose] noncomputable def compLinearModel (ψ : F → ℝ) (G : E → F) (z d : E) : ℝ :=
  ψ (G z + fderiv ℝ G z d)

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.compLinearModel`. -/
theorem compLinearModel_def (ψ : F → ℝ) (G : E → F) (z d : E) :
    compLinearModel ψ G z d = ψ (G z + fderiv ℝ G z d) := rfl

/-- Pointwise evaluation of `PaperLib.CompositeTrustRegion.compLinearModel`. -/
@[simp, grind =]
lemma compLinearModel_apply (ψ : F → ℝ) (G : E → F) (z d : E) :
    compLinearModel ψ G z d = ψ (G z + fderiv ℝ G z d) := rfl

/-- Evaluating the linearized composite model at step `0` recovers `ψ (G z)`. -/
@[grind =]
lemma compLinearModel_zero (ψ : F → ℝ) (G : E → F) (z : E) :
    compLinearModel ψ G z 0 = ψ (G z) := by
  simp only [compLinearModel_apply, map_zero, add_zero]

/-- For any convex `ψ : F → ℝ` and any `G : E → F`, the map `d ↦ compLinearModel ψ G z d` is
convex on `Set.univ`. -/
theorem convexOn_compLinearModel {ψ : F → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (G : E → F) (z : E) :
    ConvexOn ℝ Set.univ (compLinearModel ψ G z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [compLinearModel_apply, smul_eq_mul]
  have hlin : G z + fderiv ℝ G z (a • x + b • y) =
      a • (G z + fderiv ℝ G z x) + b • (G z + fderiv ℝ G z y) := by
    rw [map_add, map_smul, map_smul]
    calc G z + (a • fderiv ℝ G z x + b • fderiv ℝ G z y)
        = (a + b) • G z + (a • fderiv ℝ G z x + b • fderiv ℝ G z y) := by rw [hab, one_smul]
      _ = a • (G z + fderiv ℝ G z x) + b • (G z + fderiv ℝ G z y) := by
            rw [add_smul, smul_add, smul_add]; abel
  rw [hlin]
  exact hψ.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Continuity of `d ↦ compLinearModel ψ G z d` when `ψ` is continuous. -/
theorem continuous_compLinearModel {ψ : F → ℝ} (hψ : Continuous ψ) (G : E → F) (z : E) :
    Continuous (compLinearModel ψ G z) :=
  hψ.comp (continuous_const.add (fderiv ℝ G z).continuous)

/-- Attainment of a subproblem minimizer of `compLinearModel ψ G z` on any nonempty compact set
`D`. -/
theorem exists_isMinOn_compLinearModel {ψ : F → ℝ} (hψ : Continuous ψ) (G : E → F) (z : E)
    {D : Set E} (hDc : IsCompact D) (hDne : D.Nonempty) :
    ∃ d ∈ D, IsMinOn (compLinearModel ψ G z) D d :=
  hDc.exists_isMinOn hDne (continuous_compLinearModel hψ G z).continuousOn

/-- Attainment of a subproblem minimizer of `compLinearModel ψ G z` on `Metric.closedBall 0 Δ`
(`0 ≤ Δ`) in finite dimension for convex `ψ`. -/
theorem exists_isMinOn_compLinearModel_closedBall [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {ψ : F → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (G : E → F) (z : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ d ∈ Metric.closedBall (0 : E) Δ,
      IsMinOn (compLinearModel ψ G z) (Metric.closedBall (0 : E) Δ) d :=
  exists_isMinOn_compLinearModel hψ.locallyLipschitz.continuous G z (isCompact_closedBall 0 Δ)
    ⟨0, Metric.mem_closedBall_self hΔ⟩

/-- Linearized sharp growth of `(ψ, G)` at `zBar` with modulus `γ > 0`:
`ψ (G zBar) + γ * ‖d‖ ≤ compLinearModel ψ G zBar d` for all `d : E`. -/
@[expose] def HasLinearizedGrowth (ψ : F → ℝ) (G : E → F) (zBar : E) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ d : E, ψ (G zBar) + γ * ‖d‖ ≤ compLinearModel ψ G zBar d

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.HasLinearizedGrowth`. -/
theorem hasLinearizedGrowth_def (ψ : F → ℝ) (G : E → F) (zBar : E) (γ : ℝ) :
    HasLinearizedGrowth ψ G zBar γ =
      (0 < γ ∧ ∀ d : E, ψ (G zBar) + γ * ‖d‖ ≤ compLinearModel ψ G zBar d) := rfl

/-- Logical characterization of `PaperLib.CompositeTrustRegion.HasLinearizedGrowth`. -/
@[grind =]
lemma hasLinearizedGrowth_iff {ψ : F → ℝ} {G : E → F} {zBar : E} {γ : ℝ} :
    HasLinearizedGrowth ψ G zBar γ ↔
      0 < γ ∧ ∀ d : E, ψ (G zBar) + γ * ‖d‖ ≤ compLinearModel ψ G zBar d := Iff.rfl

/-- Strict positivity of the linearized sharp growth modulus. -/
theorem HasLinearizedGrowth.pos {ψ : F → ℝ} {G : E → F} {zBar : E} {γ : ℝ}
    (h : HasLinearizedGrowth ψ G zBar γ) : 0 < γ := h.1

/-- Linearized sharp growth inequality evaluated at `d : E`. -/
theorem HasLinearizedGrowth.le {ψ : F → ℝ} {G : E → F} {zBar : E} {γ : ℝ}
    (h : HasLinearizedGrowth ψ G zBar γ) (d : E) :
    ψ (G zBar) + γ * ‖d‖ ≤ compLinearModel ψ G zBar d := h.2 d

/-- Monotonicity of `HasLinearizedGrowth` when reducing the modulus `0 < γ' ≤ γ`. -/
theorem HasLinearizedGrowth.mono {ψ : F → ℝ} {G : E → F} {zBar : E} {γ γ' : ℝ}
    (h : HasLinearizedGrowth ψ G zBar γ) (hγ' : 0 < γ') (hle : γ' ≤ γ) :
    HasLinearizedGrowth ψ G zBar γ' :=
  ⟨hγ', fun d ↦ by
    calc ψ (G zBar) + γ' * ‖d‖ ≤ ψ (G zBar) + γ * ‖d‖ := by gcongr
      _ ≤ compLinearModel ψ G zBar d := h.le d⟩

end ModelsAndGrowth

section SharpMin

variable {E : Type*} [NormedAddCommGroup E]

/-- Local sharp minimum of `f : E → ℝ` at `zBar` with modulus `β > 0` on `closedBall zBar δ`
(`δ > 0`): `f zBar + β * ‖z - zBar‖ ≤ f z` for all `z ∈ closedBall zBar δ`. -/
@[expose] def HasSharpMinOn (f : E → ℝ) (zBar : E) (β δ : ℝ) : Prop :=
  0 < β ∧ 0 < δ ∧ ∀ z ∈ Metric.closedBall zBar δ, f zBar + β * ‖z - zBar‖ ≤ f z

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.HasSharpMinOn`. -/
theorem hasSharpMinOn_def (f : E → ℝ) (zBar : E) (β δ : ℝ) :
    HasSharpMinOn f zBar β δ =
      (0 < β ∧ 0 < δ ∧ ∀ z ∈ Metric.closedBall zBar δ, f zBar + β * ‖z - zBar‖ ≤ f z) := rfl

/-- Logical characterization of `PaperLib.CompositeTrustRegion.HasSharpMinOn`. -/
@[grind =]
lemma hasSharpMinOn_iff {f : E → ℝ} {zBar : E} {β δ : ℝ} :
    HasSharpMinOn f zBar β δ ↔
      0 < β ∧ 0 < δ ∧ ∀ z ∈ Metric.closedBall zBar δ, f zBar + β * ‖z - zBar‖ ≤ f z := Iff.rfl

/-- Strict positivity of the sharp minimum modulus `β`. -/
theorem HasSharpMinOn.pos_rate {f : E → ℝ} {zBar : E} {β δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) : 0 < β := h.1

/-- Strict positivity of the sharp minimum radius `δ`. -/
theorem HasSharpMinOn.pos_radius {f : E → ℝ} {zBar : E} {β δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) : 0 < δ := h.2.1

/-- Evaluation of `HasSharpMinOn` at `z ∈ closedBall zBar δ`. -/
theorem HasSharpMinOn.le {f : E → ℝ} {zBar : E} {β δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) {z : E} (hz : z ∈ Metric.closedBall zBar δ) :
    f zBar + β * ‖z - zBar‖ ≤ f z := h.2.2 z hz

/-- Shrinking the radius `0 < δ' ≤ δ` preserves `HasSharpMinOn`. -/
theorem HasSharpMinOn.mono_radius {f : E → ℝ} {zBar : E} {β δ δ' : ℝ}
    (h : HasSharpMinOn f zBar β δ) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    HasSharpMinOn f zBar β δ' :=
  ⟨h.1, hδ', fun _ hz ↦ h.le (Metric.closedBall_subset_closedBall hle hz)⟩

/-- Decreasing the modulus `0 < β' ≤ β` preserves `HasSharpMinOn`. -/
theorem HasSharpMinOn.mono_rate {f : E → ℝ} {zBar : E} {β β' δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) (hβ' : 0 < β') (hle : β' ≤ β) :
    HasSharpMinOn f zBar β' δ :=
  ⟨hβ', h.2.1, fun z hz ↦ (by gcongr : f zBar + β' * ‖z - zBar‖ ≤ f zBar + β * ‖z - zBar‖).trans
    (h.le hz)⟩

/-- A local sharp minimum is a local minimizer. -/
theorem HasSharpMinOn.isLocalMin {f : E → ℝ} {zBar : E} {β δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) : IsLocalMin f zBar := by
  rw [IsLocalMin, IsMinFilter]
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds zBar h.pos_radius) fun z hz ↦ ?_
  have hnn : 0 ≤ β * ‖z - zBar‖ := mul_nonneg h.pos_rate.le (norm_nonneg _)
  exact (le_add_of_nonneg_right hnn).trans (h.le hz)

/-- On `closedBall zBar δ`, `f z ≤ f zBar` implies `z = zBar` under `HasSharpMinOn`. -/
theorem HasSharpMinOn.eq_of_le {f : E → ℝ} {zBar : E} {β δ : ℝ}
    (h : HasSharpMinOn f zBar β δ) {z : E} (hz : z ∈ Metric.closedBall zBar δ)
    (hle : f z ≤ f zBar) : z = zBar := by
  have hmul : β * ‖z - zBar‖ ≤ 0 := by linarith [h.le hz]
  have hnorm : ‖z - zBar‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z - zBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos h.pos_rate hpos]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end SharpMin

section GrowthTransfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearized sharp growth at `zBar` implies a local sharp minimum of `ψ ∘ G` at `zBar` with
modulus `γ / 2` whenever `G` is Fréchet differentiable at `zBar` and `ψ` is locally Lipschitz at
`G zBar`. -/
theorem hasSharpMinOn_of_hasLinearizedGrowth {ψ : F → ℝ} {G : E → F} {zBar : E} {γ : ℝ}
    (hgrow : HasLinearizedGrowth ψ G zBar γ)
    (hG : HasFDerivAt G (fderiv ℝ G zBar) zBar)
    (hψ : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar)) :
    ∃ δ > 0, HasSharpMinOn (fun z ↦ ψ (G z)) zBar (γ / 2) δ := by
  rcases hψ with ⟨K, hK, U, hU, hlip⟩
  have hlin_cont : ContinuousAt (fun z ↦ G zBar + fderiv ℝ G zBar (z - zBar)) zBar :=
    continuousAt_const.add ((fderiv ℝ G zBar).continuous.continuousAt.comp
      (continuousAt_id.sub continuousAt_const))
  have hlin_mem : ∀ᶠ z in 𝓝 zBar, G zBar + fderiv ℝ G zBar (z - zBar) ∈ U :=
    hlin_cont.eventually (by simpa using hU)
  have hG_mem : ∀ᶠ z in 𝓝 zBar, G z ∈ U := hG.continuousAt.eventually hU
  have hε : 0 < γ / (2 * (K + 1)) := div_pos hgrow.pos (by positivity)
  have hrem := (Asymptotics.isLittleO_iff.1 hG.isLittleO) hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (Filter.inter_mem hG_mem hlin_mem) hrem)
  refine ⟨δ / 2, half_pos hδ, half_pos hgrow.pos, half_pos hδ, fun z hz ↦ ?_⟩
  have hz_ball : z ∈ Metric.ball zBar δ :=
    Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hδ))
  obtain ⟨⟨hzG, hzL⟩, hzR⟩ := hball hz_ball
  have hdiff : |ψ (G zBar + fderiv ℝ G zBar (z - zBar)) - ψ (G z)| ≤
      K * ‖(G zBar + fderiv ℝ G zBar (z - zBar)) - G z‖ :=
    hlip _ hzL _ hzG
  have hrem' : ‖G z - G zBar - fderiv ℝ G zBar (z - zBar)‖ ≤
      (γ / (2 * (K + 1))) * ‖z - zBar‖ := by
    simpa using hzR
  have hnorm_eq : ‖(G zBar + fderiv ℝ G zBar (z - zBar)) - G z‖ =
      ‖G z - G zBar - fderiv ℝ G zBar (z - zBar)‖ := by
    rw [← norm_neg]; congr 1; abel
  have hKbound : K * (γ / (2 * (K + 1))) ≤ γ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hgrow.pos]
  have hψ_diff : ψ (G zBar + fderiv ℝ G zBar (z - zBar)) - ψ (G z) ≤ (γ / 2) * ‖z - zBar‖ :=
    calc ψ (G zBar + fderiv ℝ G zBar (z - zBar)) - ψ (G z)
        ≤ |ψ (G zBar + fderiv ℝ G zBar (z - zBar)) - ψ (G z)| := le_abs_self _
      _ ≤ K * ‖(G zBar + fderiv ℝ G zBar (z - zBar)) - G z‖ := hdiff
      _ = K * ‖G z - G zBar - fderiv ℝ G zBar (z - zBar)‖ := by rw [hnorm_eq]
      _ ≤ K * ((γ / (2 * (K + 1))) * ‖z - zBar‖) := mul_le_mul_of_nonneg_left hrem' hK
      _ = (K * (γ / (2 * (K + 1)))) * ‖z - zBar‖ := by ring
      _ ≤ (γ / 2) * ‖z - zBar‖ := mul_le_mul_of_nonneg_right hKbound (norm_nonneg _)
  have hlin_grow := hgrow.le (z - zBar)
  simp only [compLinearModel_apply] at hlin_grow
  linarith

/-- Finite-dimensional $C^1$ specialization of `hasSharpMinOn_of_hasLinearizedGrowth`. -/
theorem hasSharpMinOn_of_hasLinearizedGrowth_of_contDiffAt [FiniteDimensional ℝ F]
    {ψ : F → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {G : E → F} {zBar : E} {γ : ℝ}
    (hgrow : HasLinearizedGrowth ψ G zBar γ) (hG : ContDiffAt ℝ 1 G zBar) :
    ∃ δ > 0, HasSharpMinOn (fun z ↦ ψ (G z)) zBar (γ / 2) δ :=
  hasSharpMinOn_of_hasLinearizedGrowth hgrow (hG.differentiableAt one_ne_zero).hasFDerivAt
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hψ.locallyLipschitz
      (G zBar))

end GrowthTransfer

section TrustRegionDecrease

/-- Actual objective decrease `ψ (G z) - ψ (G (z + d))` along step `d`. -/
@[expose] def compTrActualDec {E F : Type*} [Add E] (ψ : F → ℝ) (G : E → F) (z d : E) : ℝ :=
  ψ (G z) - ψ (G (z + d))

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.compTrActualDec`. -/
theorem compTrActualDec_def {E F : Type*} [Add E] (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrActualDec ψ G z d = ψ (G z) - ψ (G (z + d)) := rfl

@[simp, grind =]
lemma compTrActualDec_apply {E F : Type*} [Add E] (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrActualDec ψ G z d = ψ (G z) - ψ (G (z + d)) := rfl

@[grind =]
lemma compTrActualDec_zero {E F : Type*} [AddZeroClass E] (ψ : F → ℝ) (G : E → F) (z : E) :
    compTrActualDec ψ G z 0 = 0 := by
  simp [compTrActualDec_apply]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Predicted decrease `ψ (G z) - compLinearModel ψ G z d` of the linearized composite model. -/
@[expose] noncomputable def compTrPredDec (ψ : F → ℝ) (G : E → F) (z d : E) : ℝ :=
  ψ (G z) - compLinearModel ψ G z d

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.compTrPredDec`. -/
theorem compTrPredDec_def (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrPredDec ψ G z d = ψ (G z) - compLinearModel ψ G z d := rfl

@[simp, grind =]
lemma compTrPredDec_apply (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrPredDec ψ G z d = ψ (G z) - compLinearModel ψ G z d := rfl

@[grind =]
lemma compTrPredDec_zero (ψ : F → ℝ) (G : E → F) (z : E) : compTrPredDec ψ G z 0 = 0 := by
  simp only [compTrPredDec_apply, compLinearModel_zero, sub_self]

/-- Nonnegativity of predicted decrease for any subproblem minimizer on a set containing `0`. -/
theorem compTrPredDec_nonneg_of_isMinOn {ψ : F → ℝ} {G : E → F} {z : E} {D : Set E} {d : E}
    (h0 : (0 : E) ∈ D) (hmin : IsMinOn (compLinearModel ψ G z) D d) :
    0 ≤ compTrPredDec ψ G z d := by
  rw [compTrPredDec_apply, sub_nonneg, ← compLinearModel_zero ψ G z]
  exact hmin h0

/-- Trust-region acceptance ratio `compTrActualDec ψ G z d / compTrPredDec ψ G z d`. -/
@[expose] noncomputable def compTrRatio (ψ : F → ℝ) (G : E → F) (z d : E) : ℝ :=
  compTrActualDec ψ G z d / compTrPredDec ψ G z d

/-- Definitional unfolding of `PaperLib.CompositeTrustRegion.compTrRatio`. -/
theorem compTrRatio_def (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrRatio ψ G z d = compTrActualDec ψ G z d / compTrPredDec ψ G z d := rfl

@[simp, grind =]
lemma compTrRatio_apply (ψ : F → ℝ) (G : E → F) (z d : E) :
    compTrRatio ψ G z d = compTrActualDec ψ G z d / compTrPredDec ψ G z d := rfl

/-- Guarded identity `|compTrRatio ψ G z d - 1| = |compLinearModel ψ G z d - ψ (G (z + d))| /
|compTrPredDec ψ G z d|` whenever `compTrPredDec ψ G z d ≠ 0`. -/
theorem compTrRatio_sub_one_eq_of_ne_zero {ψ : F → ℝ} {G : E → F} {z d : E}
    (hne : compTrPredDec ψ G z d ≠ 0) :
    |compTrRatio ψ G z d - 1| =
      |compLinearModel ψ G z d - ψ (G (z + d))| / |compTrPredDec ψ G z d| := by
  rw [compTrRatio_apply, div_sub_one hne, abs_div]
  congr 1
  rw [compTrActualDec_apply, compTrPredDec_apply]
  ring_nf

end TrustRegionDecrease

/-! ### Sublevel invariance and compact-set regularity -/

section SublevelRegularity

/-- Any nonincreasing sequence `f (z (k + 1)) ≤ f (z k)` stays inside `{w | f w ≤ f (z 0)}`. -/
theorem sublevelSet_nonincreasing_mem {α : Type*} {f : α → ℝ} {z : ℕ → α}
    (hdec : ∀ k, f (z (k + 1)) ≤ f (z k)) (k : ℕ) :
    z k ∈ {w | f w ≤ f (z 0)} := by
  induction k with
  | zero =>
    change f (z 0) ≤ f (z 0)
    exact le_rfl
  | succ k ih =>
    change f (z (k + 1)) ≤ f (z 0)
    exact (hdec k).trans ih

private lemma locallyLipschitzOn_of_locallyLipschitz {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {f : α → β} (hf : LocallyLipschitz f) (S : Set α) :
    LocallyLipschitzOn S f := fun x _ ↦
  let ⟨K, t, ht, hlip⟩ := hf x
  ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩

section CompactContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every $C^1$ map `G : E → F` is Lipschitz on any compact set `S ⊆ E`. -/
theorem exists_lipschitzOnWith_of_contDiff_of_isCompact {G : E → F} (hG : ContDiff ℝ 1 G)
    {S : Set E} (hS : IsCompact S) :
    ∃ K : ℝ≥0, LipschitzOnWith K G S :=
  (locallyLipschitzOn_of_locallyLipschitz hG.locallyLipschitz S).exists_lipschitzOnWith_of_compact
    hS

/-- For $C^1$ `G : E → F`, `fderiv ℝ G` is uniformly continuous on any compact set `S`. -/
theorem uniformContinuousOn_fderiv_of_contDiff_of_isCompact {G : E → F} (hG : ContDiff ℝ 1 G)
    {S : Set E} (hS : IsCompact S) :
    UniformContinuousOn (fderiv ℝ G) S :=
  hS.uniformContinuousOn_of_continuous (hG.continuous_fderiv one_ne_zero).continuousOn

/-- For $C^1$ `G : E → F`, `‖fderiv ℝ G z‖` is uniformly bounded on any compact set `S`. -/
theorem bddAbove_norm_fderiv_of_contDiff_of_isCompact {G : E → F} (hG : ContDiff ℝ 1 G)
    {S : Set E} (hS : IsCompact S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ M := by
  obtain ⟨B, hB⟩ := hS.bddAbove_image
    ((hG.continuous_fderiv one_ne_zero).norm.continuousOn)
  exact ⟨max B 0, le_max_right B 0, fun z hz ↦ (hB (mem_image_of_mem _ hz)).trans (le_max_left B 0)⟩

/-- If `fderiv ℝ G` is locally Lipschitz (in particular $C^{1,1}_{\mathrm{loc}}$), then it is
Lipschitz on any compact set `S`. -/
theorem exists_lipschitzOnWith_fderiv_of_locallyLipschitz_of_isCompact {G : E → F}
    (hGf : LocallyLipschitz (fderiv ℝ G)) {S : Set E} (hS : IsCompact S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ G) S :=
  (locallyLipschitzOn_of_locallyLipschitz hGf S).exists_lipschitzOnWith_of_compact hS

/-- If `G` is $C^2$ (`ContDiff ℝ 2 G`), then `fderiv ℝ G` is Lipschitz on any compact set `S`. -/
theorem exists_lipschitzOnWith_fderiv_of_contDiff_two_of_isCompact {G : E → F}
    (hG : ContDiff ℝ 2 G) {S : Set E} (hS : IsCompact S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ G) S :=
  exists_lipschitzOnWith_fderiv_of_locallyLipschitz_of_isCompact
    ((hG.fderiv_right (m := 1) (by norm_num)).locallyLipschitz) hS

end CompactContDiff

section CompactConvex

variable {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous convex function `ψ : F → ℝ` is Lipschitz on `G '' S` whenever `S` is compact and
`G` is continuous on `S`. -/
theorem exists_lipschitzOnWith_convex_of_continuous_of_isCompact {ψ : F → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hψc : Continuous ψ) {G : E → F} {S : Set E}
    (hS : IsCompact S) (hGc : ContinuousOn G S) :
    ∃ K : ℝ≥0, LipschitzOnWith K ψ (G '' S) := by
  have hloc : LocallyLipschitzOn Set.univ ψ :=
    (hψ.locallyLipschitzOn_iff_continuousOn isOpen_univ).2 hψc.continuousOn
  exact (hloc.mono (subset_univ _)).exists_lipschitzOnWith_of_compact (hS.image_of_continuousOn hGc)

/-- Finite-dimensional specialization: any convex `ψ : F → ℝ` is Lipschitz on `G '' S` for
compact `S` and continuous `G` on `S`. -/
theorem exists_lipschitzOnWith_convex_finiteDim_of_isCompact [FiniteDimensional ℝ F] {ψ : F → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {G : E → F} {S : Set E} (hS : IsCompact S)
    (hGc : ContinuousOn G S) :
    ∃ K : ℝ≥0, LipschitzOnWith K ψ (G '' S) :=
  exists_lipschitzOnWith_convex_of_continuous_of_isCompact hψ hψ.locallyLipschitz.continuous
    hS hGc

end CompactConvex

end SublevelRegularity

/-! ### Positive and sharpness witnesses -/

section Witnesses

private noncomputable def threeHalvesOdd (z : ℝ) : ℝ :=
  (2 / 3 : ℝ) * z * Real.sqrt |z|

private lemma hasDerivAt_threeHalvesOdd (z : ℝ) :
    HasDerivAt threeHalvesOdd (Real.sqrt |z|) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (-y)) (-(1 / (2 * Real.sqrt (-z)))) z := by
      have hcomp := (Real.hasDerivAt_sqrt (neg_pos.mpr hz).ne').comp z (hasDerivAt_id z).neg
      simpa [Function.comp_def, mul_neg, one_div] using hcomp
    have hmul : HasDerivAt (fun y : ℝ ↦ ((2 / 3 : ℝ) * y) * Real.sqrt (-y))
        (((2 / 3 : ℝ) * 1) * Real.sqrt (-z) +
          ((2 / 3 : ℝ) * z) * (-(1 / (2 * Real.sqrt (-z))))) z :=
      ((hasDerivAt_id z).const_mul (2 / 3 : ℝ)).mul hsqrt
    have hev : (fun y : ℝ ↦ ((2 / 3 : ℝ) * y) * Real.sqrt (-y)) =ᶠ[𝓝 z] threeHalvesOdd := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      simp [threeHalvesOdd, abs_of_neg hy, mul_assoc]
    have hval : ((2 / 3 : ℝ) * 1) * Real.sqrt (-z) +
        ((2 / 3 : ℝ) * z) * (-(1 / (2 * Real.sqrt (-z)))) = Real.sqrt |z| := by
      have hsq : Real.sqrt (-z) * Real.sqrt (-z) = -z := Real.mul_self_sqrt (neg_pos.mpr hz).le
      have hsne : Real.sqrt (-z) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hz)).ne'
      rw [abs_of_neg hz]
      field_simp
      linarith [hsq]
    exact (hmul.congr_of_eventuallyEq hev.symm).congr_deriv hval
  · rw [abs_zero, Real.sqrt_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous (fun y : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |y|) :=
      continuous_const.mul (continuous_abs.sqrt)
    have hlim : Tendsto (fun y : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |y|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ ↦ (2 / 3 : ℝ) * Real.sqrt |y|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ))] with y hy
    have hy' : y ≠ 0 := hy
    rw [slope_def_field, sub_zero]
    simp only [threeHalvesOdd, abs_zero, Real.sqrt_zero, mul_zero, sub_zero]
    field_simp
  · have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt z)) z :=
      Real.hasDerivAt_sqrt hz.ne'
    have hmul : HasDerivAt (fun y : ℝ ↦ ((2 / 3 : ℝ) * y) * Real.sqrt y)
        (((2 / 3 : ℝ) * 1) * Real.sqrt z + ((2 / 3 : ℝ) * z) * (1 / (2 * Real.sqrt z))) z :=
      ((hasDerivAt_id z).const_mul (2 / 3 : ℝ)).mul hsqrt
    have hev : (fun y : ℝ ↦ ((2 / 3 : ℝ) * y) * Real.sqrt y) =ᶠ[𝓝 z] threeHalvesOdd := by
      filter_upwards [Ioi_mem_nhds hz] with y hy
      simp [threeHalvesOdd, abs_of_pos hy, mul_assoc]
    have hval : ((2 / 3 : ℝ) * 1) * Real.sqrt z +
        ((2 / 3 : ℝ) * z) * (1 / (2 * Real.sqrt z)) = Real.sqrt |z| := by
      have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
      have hsne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
      rw [abs_of_pos hz]
      field_simp
      linarith [hsq]
    exact (hmul.congr_of_eventuallyEq hev.symm).congr_deriv hval

/-- Positive witness on `ℝ`: `ψ(y) = |y|` and `G(z) = z` satisfy linearized sharp growth with
modulus `1` at `0` and have a local sharp minimum on `closedBall 0 1`. -/
private theorem exists_abs_linearizedGrowth_witness_real :
    ∃ (ψ : ℝ → ℝ) (G : ℝ → ℝ),
      ConvexOn ℝ Set.univ ψ ∧ ContDiff ℝ 1 G ∧
      HasLinearizedGrowth ψ G 0 1 ∧ HasSharpMinOn (fun z ↦ ψ (G z)) 0 1 1 := by
  have hconv_abs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  refine ⟨abs, id, hconv_abs, contDiff_id, ⟨zero_lt_one, fun d ↦ ?_⟩,
    ⟨zero_lt_one, zero_lt_one, fun z _ ↦ ?_⟩⟩
  · simp [compLinearModel_apply]
  · simp

/-- Sharpness witness for compact regularity: there exist a convex `ψ : ℝ × ℝ → ℝ` and a $C^1$
map `G : ℝ → ℝ × ℝ` with compact sublevel set `{z | ψ (G z) ≤ ψ (G 1)} = [-1, 1]` and linearized
sharp growth at `0`, such that `fderiv ℝ G` is NOT Lipschitz continuous on
`{z | ψ (G z) ≤ ψ (G 1)}`. -/
private theorem exists_contDiff_one_not_lipschitz_fderiv_compact_witness :
    ∃ (ψ : ℝ × ℝ → ℝ) (G : ℝ → ℝ × ℝ),
      ConvexOn ℝ Set.univ ψ ∧ ContDiff ℝ 1 G ∧
      HasLinearizedGrowth ψ G 0 1 ∧
      IsCompact {z : ℝ | ψ (G z) ≤ ψ (G 1)} ∧
      ¬ ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ G) {z : ℝ | ψ (G z) ≤ ψ (G 1)} := by
  let ψ : ℝ × ℝ → ℝ := fun y ↦ |y.1| + |y.2|
  let G : ℝ → ℝ × ℝ := fun z ↦ (z, threeHalvesOdd z)
  have hconv_abs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
  have hψ_conv : ConvexOn ℝ Set.univ ψ :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have h1 := hconv_abs.2 (mem_univ x.1) (mem_univ y.1) ha hb hab
      have h2 := hconv_abs.2 (mem_univ x.2) (mem_univ y.2) ha hb hab
      change |a * x.1 + b * y.1| + |a * x.2 + b * y.2| ≤
        a * (|x.1| + |x.2|) + b * (|y.1| + |y.2|)
      simp only [smul_eq_mul] at h1 h2
      linarith⟩
  have hG_diff : ∀ z : ℝ, HasDerivAt G (1, Real.sqrt |z|) z := fun z ↦
    (hasDerivAt_id z).prodMk (hasDerivAt_threeHalvesOdd z)
  have hG_c1 : ContDiff ℝ 1 G := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hG_diff z).differentiableAt, ?_⟩
    have hderiv_eq : deriv G = fun z : ℝ ↦ (1, Real.sqrt |z|) :=
      funext fun z ↦ (hG_diff z).deriv
    rw [hderiv_eq]
    exact continuous_const.prodMk continuous_abs.sqrt
  have hgrow : HasLinearizedGrowth ψ G 0 1 := by
    refine ⟨zero_lt_one, fun d ↦ ?_⟩
    have hG0 : G 0 = (0, 0) := by simp [G, threeHalvesOdd]
    have hfd0 : fderiv ℝ G 0 d = (d, 0) := by
      have hd0 : HasDerivAt G (1, (0 : ℝ)) 0 := by simpa using hG_diff 0
      rw [hd0.hasFDerivAt.fderiv]
      simp
    simp only [compLinearModel_apply, hG0, hfd0]
    simp [ψ, Real.norm_eq_abs]
  let S : Set ℝ := {z : ℝ | ψ (G z) ≤ ψ (G 1)}
  have hS_sub : S ⊆ Set.Icc (-1 : ℝ) 1 := fun z hz ↦ by
    have hG1 : ψ (G 1) = 1 + (2 / 3 : ℝ) := by
      norm_num [ψ, G, threeHalvesOdd]
    have hz' : |z| + (2 / 3 : ℝ) * |z| * Real.sqrt |z| ≤ 1 + (2 / 3 : ℝ) := by
      change ψ (G z) ≤ ψ (G 1) at hz
      rw [hG1] at hz
      change |z| + |(2 / 3 : ℝ) * z * (Real.sqrt |z|)| ≤ 1 + (2 / 3 : ℝ) at hz
      have hmul : |(2 / 3 : ℝ) * z * (Real.sqrt |z|)| =
          (2 / 3 : ℝ) * |z| * Real.sqrt |z| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
          abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith
    have habs_le : |z| ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hsqrt_gt : 1 < Real.sqrt |z| := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ < Real.sqrt |z| := Real.sqrt_lt_sqrt zero_le_one hgt
      have hprod_gt : (2 / 3 : ℝ) < (2 / 3 : ℝ) * |z| * Real.sqrt |z| := by
        nlinarith
      linarith
    exact abs_le.mp habs_le
  have hcontJ : Continuous (fun z : ℝ ↦ ψ (G z)) :=
    ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd)).comp
      hG_c1.continuous
  have hS_closed : IsClosed S := isClosed_le hcontJ continuous_const
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed hS_sub
  refine ⟨ψ, G, hψ_conv, hG_c1, hgrow, hS_compact, ?_⟩
  rintro ⟨K, hK⟩
  let t : ℝ := 1 / ((K : ℝ) + 2)
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [K.coe_nonneg]
  let z : ℝ := t ^ 2
  have hz_pos : 0 < z := sq_pos_of_pos ht_pos
  have hz_le_one : z ≤ 1 := by nlinarith
  have h0S : (0 : ℝ) ∈ S := by
    change |0| + |(2 / 3 : ℝ) * 0 * (Real.sqrt |0|)| ≤ |1| + |(2 / 3 : ℝ) * 1 * (Real.sqrt |1|)|
    norm_num
  have hzS : z ∈ S := by
    change |z| + |(2 / 3 : ℝ) * z * (Real.sqrt |z|)| ≤ |1| + |(2 / 3 : ℝ) * 1 * (Real.sqrt |1|)|
    rw [abs_of_pos hz_pos, Real.sqrt_sq ht_pos.le]
    have hmul : |(2 / 3 : ℝ) * z * t| = (2 / 3 : ℝ) * z * t :=
      abs_of_nonneg (by positivity)
    rw [hmul]
    norm_num
    have hzt : z * t ≤ 1 := by nlinarith
    nlinarith
  have hlip_pt := hK.dist_le_mul z hzS 0 h0S
  have hdist_df : t ≤ dist (fderiv ℝ G z) (fderiv ℝ G 0) := by
    rw [dist_eq_norm]
    have hnorm1 : ‖(fderiv ℝ G z - fderiv ℝ G 0) (1 : ℝ)‖ ≤ ‖fderiv ℝ G z - fderiv ℝ G 0‖ := by
      simpa using (fderiv ℝ G z - fderiv ℝ G 0).le_opNorm (1 : ℝ)
    have hfdz : fderiv ℝ G z 1 = (1, Real.sqrt |z|) := by
      rw [(hG_diff z).hasFDerivAt.fderiv]; simp
    have hfd0 : fderiv ℝ G 0 1 = (1, 0) := by
      rw [(hG_diff 0).hasFDerivAt.fderiv]; simp
    have hsub1 : (fderiv ℝ G z - fderiv ℝ G 0) (1 : ℝ) = ((0 : ℝ), t) := by
      simp [hfdz, hfd0, z, abs_of_pos hz_pos, Real.sqrt_sq ht_pos.le]
    have hnorm_pair : ‖((0 : ℝ), t)‖ = t := by
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos ht_pos, max_eq_right ht_pos.le]
    rw [hsub1, hnorm_pair] at hnorm1
    exact hnorm1
  have hdist_z : dist z 0 = t ^ 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
  rw [hdist_z] at hlip_pt
  have hKt : t ≤ (K : ℝ) * t ^ 2 := hdist_df.trans hlip_pt
  have h1Kt : 1 ≤ (K : ℝ) * t := by nlinarith [sq_pos_of_pos ht_pos, hKt]
  have hKt_lt : (K : ℝ) * t < 1 := by
    dsimp [t]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

end Witnesses

end PaperLib.CompositeTrustRegion
