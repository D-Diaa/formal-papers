module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic
public import PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicityCore1

@[expose] public section

namespace PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity

open MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Stationary Varifolds, First Variation, and Monotonicity Formula

This module develops the foundational theory of rectifiable `k`-varifolds in `ℝⁿ`,
their first variation `δV(X)`, generalized mean curvature `H`, and Allard's monotonicity
formula:
1. Monotonicity of `ρ ↦ exp (Λ * ρ) * ρ⁻ᵏ * μ_V(B(x₀, ρ))` for varifolds with
   generalized mean curvature bounded by `Λ` (and exact monotonicity of `ρ⁻ᵏ * μ_V(B(x₀, ρ))`
   for stationary varifolds).
2. Existence and upper semicontinuity of the `k`-dimensional density `Θᵏ(μ_V, x)`.
3. Uniform local mass bounds, existence of conical tangent functionals via weak-* compactness,
   and vanishing of the rescaled first variation in the blow-up limit.
-/

/-! ### 1. Orthogonal Projections and Tangential Divergence -/

private lemma tendsto_rescaleMeasure_ball {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    (x₀ : Euc n) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s => (rescaleMeasure k V.weight x₀ s (Metric.ball 0 R)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (density V.weight k x₀ * R ^ k)) := by
  have hmul : Tendsto (fun s => s * R) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (f := fun s => s * R)
        ((continuous_id.mul continuous_const).tendsto 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hs hR
  have hlim : Tendsto (fun s => R ^ k * massRatio V.weight k x₀ (s * R))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (density V.weight k x₀ * R ^ k)) := by
    rw [mul_comm]
    exact ((tendsto_massRatio_density hH x₀).1.comp hmul).const_mul (R ^ k)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rescaleMeasure_ball V x₀ hs hR).symm

private lemma exists_bound_evalRescaled {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ)
    (x₀ : Euc n) (f : CompactTestFun n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, |evalRescaled V x₀ s f| ≤ M := by
  obtain ⟨R', hR'⟩ := f.2.2.isCompact.isBounded.subset_ball (0 : Euc n)
  set R := max R' 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_sub : tsupport f.1 ⊆ Metric.ball (0 : Euc n) R :=
    hR'.trans (Metric.ball_subset_ball (le_max_left _ _))
  obtain ⟨C, hC⟩ := f.2.2.isCompact.exists_bound_of_continuousOn f.2.1.continuousOn
  set C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hf_bound : ∀ y : Euc n, ‖f.1 y‖ ≤ C₀ := by
    intro y
    by_cases hy : y ∈ tsupport f.1
    · exact (hC y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact hC₀
  refine ⟨C₀ * (Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal), by positivity, ?_⟩
  intro s hs
  obtain ⟨hs0, hs1⟩ := hs
  have hmeas : Measurable (fun y : Euc n => s⁻¹ • (y - x₀)) :=
    ((continuous_sub_right x₀).const_smul s⁻¹).measurable
  have hpre :
      (fun y : Euc n => s⁻¹ • (y - x₀)) ⁻¹' Metric.ball (0 : Euc n) R =
        Metric.ball x₀ (s * R) := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
    rw [inv_mul_lt_iff₀ hs0]
  have hμ_lt : rescaleMeasure k V.weight x₀ s (Metric.ball (0 : Euc n) R) < ⊤ := by
    rw [rescaleMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply hmeas Metric.isOpen_ball.measurableSet, hpre]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hEq : evalRescaled V x₀ s f =
      ∫ y in Metric.ball (0 : Euc n) R, f.1 y ∂(rescaleMeasure k V.weight x₀ s) := by
    rw [evalRescaled]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport fun hmem => hy (hR_sub hmem)).symm
  rw [hEq, ← Real.norm_eq_abs]
  calc
    ‖∫ y in Metric.ball (0 : Euc n) R, f.1 y ∂(rescaleMeasure k V.weight x₀ s)‖
      ≤ C₀ * (rescaleMeasure k V.weight x₀ s (Metric.ball (0 : Euc n) R)).toReal :=
        norm_setIntegral_le_of_norm_le_const hμ_lt (fun y _ => hf_bound y)
    _ ≤ C₀ * (Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal) :=
        mul_le_mul_of_nonneg_left (rescaleMeasure_ball_le hH x₀ hs0 hs1 hR0) hC₀

/-- **Existence of Tangent Cones**: for a rectifiable `k`-varifold with bounded generalized
mean curvature, at every point `x₀ ∈ ℝⁿ` there exists a nonnegative linear tangent cone
functional `T : C_c(ℝⁿ) → ℝ` satisfying the exact conical mass bounds determined by
`Θᵏ(μ_V, x₀)`. -/
theorem exists_tangentConeFunctional {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ) (x₀ : Euc n) :
    ∃ T : CompactTestFun n → ℝ,
      IsTangentConeFunctional V x₀ T ∧
      (∀ f g : CompactTestFun n,
        T ⟨f.1 + g.1, f.2.1.add g.2.1, f.2.2.add g.2.2⟩ = T f + T g) ∧
      (∀ (c : ℝ) (f : CompactTestFun n),
        T ⟨c • f.1, f.2.1.const_smul c, f.2.2.smul_left⟩ = c * T f) ∧
      (∀ f : CompactTestFun n, (∀ y, 0 ≤ f.1 y) → 0 ≤ T f) ∧
      (∀ (R : ℝ) (f : CompactTestFun n), 0 < R →
        (∀ y, 0 ≤ f.1 y) → (∀ y, f.1 y ≤ 1) → (∀ y, R ≤ ‖y‖ → f.1 y = 0) →
        T f ≤ density V.weight k x₀ * R ^ k) ∧
      (∀ (r : ℝ) (f : CompactTestFun n), 0 < r →
        (∀ y, 0 ≤ f.1 y) → (∀ y ∈ Metric.ball 0 r, 1 ≤ f.1 y) →
        density V.weight k x₀ * r ^ k ≤ T f) := by
  choose M hM0 hM_le using fun f : CompactTestFun n => exists_bound_evalRescaled hH x₀ f
  let K : Set (CompactTestFun n → ℝ) := Set.pi Set.univ fun f => Set.Icc (-M f) (M f)
  have hK : IsCompact K := isCompact_univ_pi fun f => isCompact_Icc
  let l : Filter (CompactTestFun n → ℝ) :=
    Filter.map (evalRescaled V x₀) (nhdsWithin 0 (Set.Ioi 0))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have : l.NeBot := Filter.map_neBot
  have hlK : l ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.mem_of_superset (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) ?_
    intro s hs f _
    exact abs_le.mp (hM_le f s hs)
  obtain ⟨T, -, hT⟩ := hK.exists_clusterPt hlK
  have h_mem : ∀ {S : Set (CompactTestFun n → ℝ)}, IsClosed S →
      (∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), evalRescaled V x₀ s ∈ S) → T ∈ S := by
    intro S hS hev
    rw [← hS.closure_eq, mem_closure_iff_clusterPt]
    exact hT.mono (Filter.le_principal_iff.mpr hev)
  have hfin : ∀ {s : ℝ}, 0 < s → IsFiniteMeasureOnCompacts (rescaleMeasure k V.weight x₀ s) := by
    intro s hs
    refine ⟨fun C hC => ?_⟩
    rw [rescaleMeasure, smul_apply, smul_eq_mul,
      Measure.map_apply (by fun_prop) hC.measurableSet]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hpre : (fun y : Euc n => s⁻¹ • (y - x₀)) ⁻¹' C = (fun z : Euc n => s • z + x₀) '' C := by
      ext y
      constructor
      · intro hy
        refine ⟨s⁻¹ • (y - x₀), hy, ?_⟩
        simp [smul_smul, mul_inv_cancel₀ hs.ne']
      · rintro ⟨z, hz, rfl⟩
        simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using hz
    rw [hpre]
    exact (hC.image (by fun_prop)).measure_lt_top
  refine ⟨T, hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    let fg : CompactTestFun n := ⟨f.1 + g.1, f.2.1.add g.2.1, f.2.2.add g.2.2⟩
    change T fg = T f + T g
    refine h_mem (isClosed_eq (continuous_apply fg)
      ((continuous_apply f).add (continuous_apply g))) ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin fun s hs => ?_
    have := hfin hs
    exact integral_add (f.2.1.integrable_of_hasCompactSupport f.2.2)
      (g.2.1.integrable_of_hasCompactSupport g.2.2)
  · intro c f
    let cf : CompactTestFun n := ⟨c • f.1, f.2.1.const_smul c, f.2.2.smul_left⟩
    change T cf = c * T f
    refine h_mem (isClosed_eq (continuous_apply cf)
      (continuous_const.mul (continuous_apply f))) ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin fun s _ => ?_
    exact integral_const_mul c f.1
  · intro f hf
    refine h_mem (isClosed_le continuous_const (continuous_apply f)) ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin fun s _ => ?_
    exact integral_nonneg hf
  · intro R f hR hf0 hf1 hfsupp
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine h_mem (isClosed_le (continuous_apply f) continuous_const) ?_
    have hev := (tendsto_order.mp (tendsto_rescaleMeasure_ball hH x₀ hR)).2
      (density V.weight k x₀ * R ^ k + ε) (by linarith)
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hlt
    have := hfin hs
    have hle : evalRescaled V x₀ s f ≤
        (rescaleMeasure k V.weight x₀ s (Metric.ball 0 R)).toReal := by
      rw [evalRescaled, ← Measure.real_def,
          ← integral_indicator_one Metric.isOpen_ball.measurableSet]
      refine integral_mono (f.2.1.integrable_of_hasCompactSupport f.2.2)
        ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          Metric.isOpen_ball.measurableSet) fun y => ?_
      by_cases hy : y ∈ Metric.ball (0 : Euc n) R
      · simpa [Set.indicator_of_mem hy] using hf1 y
      · have hnorm : R ≤ ‖y‖ := by
          simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
        simp [Set.indicator_of_notMem hy, hfsupp y hnorm]
    exact hle.trans hlt.le
  · intro r f hr hf0 hf1
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    refine h_mem (isClosed_le continuous_const (continuous_apply f)) ?_
    have hev := (tendsto_order.mp (tendsto_rescaleMeasure_ball hH x₀ hr)).1
      (density V.weight k x₀ * r ^ k - ε) (by linarith)
    filter_upwards [self_mem_nhdsWithin, hev] with s hs hgt
    have := hfin hs
    have hle : (rescaleMeasure k V.weight x₀ s (Metric.ball 0 r)).toReal ≤
        evalRescaled V x₀ s f := by
      rw [evalRescaled, ← Measure.real_def,
          ← integral_indicator_one Metric.isOpen_ball.measurableSet]
      refine integral_mono
        ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          Metric.isOpen_ball.measurableSet)
        (f.2.1.integrable_of_hasCompactSupport f.2.2) fun y => ?_
      by_cases hy : y ∈ Metric.ball (0 : Euc n) r
      · simpa [Set.indicator_of_mem hy] using hf1 y hy
      · simp [Set.indicator_of_notMem hy, hf0 y]
    exact hgt.le.trans hle

/-- **Asymptotic Stationarity of Blow-ups**: for a rectifiable `k`-varifold with bounded
generalized mean curvature, the rescaled first variation vanishes as `s → 0⁺` for every
`C¹` compactly supported vector field `X`. -/
theorem tendsto_rescaled_firstVariation {n k : ℕ} {V : RectifiableVarifold n k}
    {H : Euc n → Euc n} {Λ : ℝ} (hH : HasBoundedMeanCurvature V H Λ) (x₀ : Euc n)
    (X : Euc n → Euc n) (hX : ContDiff ℝ 1 X) (hXsupp : HasCompactSupport X) :
    Tendsto (fun s => s * s⁻¹ ^ k * firstVariation V (fun y => X (s⁻¹ • (y - x₀))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨R₀, hR₀⟩ := hXsupp.isBounded.subset_ball (0 : Euc n)
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hX_zero : ∀ y : Euc n, R ≤ ‖y‖ → X y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hlt : ‖y‖ < R₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hR₀ hmem
    linarith [le_max_left R₀ 1]
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn hX.continuous.continuousOn
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ y : Euc n, ‖X y‖ ≤ M := by
    intro y
    by_cases hy : ‖y‖ ≤ R
    · exact le_trans (hM₀ y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy))
        (le_max_left _ _)
    · rw [hX_zero y (le_of_not_ge hy), norm_zero]
      exact hM0
  set C : ℝ := Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal * (Λ * M)
  have h_ev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖s * s⁻¹ ^ k * firstVariation V (fun y => X (s⁻¹ • (y - x₀)))‖ ≤ s * C := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have hXs_diff : ContDiff ℝ 1 (fun y => X (s⁻¹ • (y - x₀))) :=
      hX.comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹)
    have hXs_zero : ∀ y, y ∉ Metric.ball x₀ (s * R) → X (s⁻¹ • (y - x₀)) = 0 := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
      apply hX_zero
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
      calc R = s⁻¹ * (s * R) := by field_simp
        _ ≤ s⁻¹ * ‖y - x₀‖ := by gcongr
    have hXs_supp : HasCompactSupport (fun y => X (s⁻¹ • (y - x₀))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (s * R)) fun y hy => by
        by_contra hnot
        exact hy (hXs_zero y fun hmem => hnot (Metric.ball_subset_closedBall hmem))
    have hfv : firstVariation V (fun y => X (s⁻¹ • (y - x₀))) =
        -∫ y, inner ℝ (H y) (X (s⁻¹ • (y - x₀))) ∂V.weight :=
      hH.2.1.2 _ hXs_diff hXs_supp
    have hball_lt : V.weight (Metric.ball x₀ (s * R)) < ⊤ :=
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
        (isCompact_closedBall x₀ (s * R)).measure_lt_top
    have hg_int : Integrable ((Metric.ball x₀ (s * R)).indicator (fun _ => Λ * M)) V.weight :=
      (integrableOn_const (hs := hball_lt.ne)).integrable_indicator measurableSet_ball
    have h_ae : ∀ᵐ y ∂V.weight, ‖inner ℝ (H y) (X (s⁻¹ • (y - x₀)))‖ ≤
        (Metric.ball x₀ (s * R)).indicator (fun _ => Λ * M) y := by
      filter_upwards [hH.2.2] with y hy
      by_cases hmem : y ∈ Metric.ball x₀ (s * R)
      · rw [Set.indicator_of_mem hmem]
        calc ‖inner ℝ (H y) (X (s⁻¹ • (y - x₀)))‖
            ≤ ‖H y‖ * ‖X (s⁻¹ • (y - x₀))‖ := norm_inner_le_norm _ _
          _ ≤ Λ * M := mul_le_mul hy (hM _) (norm_nonneg _) hH.1
      · rw [Set.indicator_of_notMem hmem, hXs_zero y hmem, inner_zero_right, norm_zero]
    have hint_le : ‖∫ y, inner ℝ (H y) (X (s⁻¹ • (y - x₀))) ∂V.weight‖ ≤
        (V.weight (Metric.ball x₀ (s * R))).toReal * (Λ * M) := by
      calc ‖∫ y, inner ℝ (H y) (X (s⁻¹ • (y - x₀))) ∂V.weight‖
          ≤ ∫ y, (Metric.ball x₀ (s * R)).indicator (fun _ => Λ * M) y ∂V.weight :=
            norm_integral_le_of_norm_le hg_int h_ae
        _ = (V.weight (Metric.ball x₀ (s * R))).toReal * (Λ * M) := by
            rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real]
    have hball_eq : s⁻¹ ^ k * (V.weight (Metric.ball x₀ (s * R))).toReal =
        (rescaleMeasure k V.weight x₀ s (Metric.ball 0 R)).toReal := by
      rw [rescaleMeasure_ball V x₀ hs0 hR, massRatio, mul_inv, mul_pow]
      have hRne : R ≠ 0 := hR.ne'
      have hsne : s ≠ 0 := hs0.ne'
      simp only [inv_pow]
      field_simp
    have hball_le : s⁻¹ ^ k * (V.weight (Metric.ball x₀ (s * R))).toReal ≤
        Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal := by
      rw [hball_eq]
      exact rescaleMeasure_ball_le hH x₀ hs0 hs1 hR
    have hΛM : 0 ≤ Λ * M := mul_nonneg hH.1 hM0
    rw [hfv, norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg hs0.le,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hs0.le) k)]
    calc s * s⁻¹ ^ k * ‖∫ y, inner ℝ (H y) (X (s⁻¹ • (y - x₀))) ∂V.weight‖
        ≤ s * s⁻¹ ^ k * ((V.weight (Metric.ball x₀ (s * R))).toReal * (Λ * M)) := by
          gcongr
      _ = s * ((s⁻¹ ^ k * (V.weight (Metric.ball x₀ (s * R))).toReal) * (Λ * M)) := by ring
      _ ≤ s * (Real.exp (Λ * R) * (V.weight (Metric.ball x₀ R)).toReal * (Λ * M)) := by
          gcongr
      _ = s * C := rfl
  have h_lim : Tendsto (fun s : ℝ => s * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using
      (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0))).mul_const C
  exact squeeze_zero_norm' h_ev h_lim

end PaperLib.Geometry.MinimalSurface.Allard.VarifoldMonotonicity
