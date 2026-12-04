module

public import PaperLib.Optimization.TrustRegion.Composite.Basic

import PaperLib.Optimization.TrustRegion.ClusterSet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Step-Size Localization, Strong Convergence, and Ratio Asymptotics

Convergence theory for first-order composite trust-region algorithms minimizing `ψ (G z)`, where
`ψ : F → ℝ` is convex and `G : E → F` is smooth between real normed spaces:

- **Uniform step-size localization**: at a point `zBar` satisfying linearized sharp growth
  (`PaperLib.CompositeTrustRegion.HasLinearizedGrowth`), any iterate `z` sufficiently close to
  `zBar` forces any descent step `d` (`compLinearModel ψ G z d ≤ compLinearModel ψ G z 0` — in
  particular any minimizer of `compLinearModel ψ G z` on any constraint set `D` with `0 ∈ D`) to
  satisfy `‖d‖ < ε`, regardless of the trust-region radius.
- **Strong convergence of the whole iterate sequence**: if `zBar` is a cluster point of `(zSeq)`
  with nonincreasing objective `f`, local sharp minimum
  (`PaperLib.CompositeTrustRegion.HasSharpMinOn`), step bound `‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖`,
  and local step-size localization near `zBar`, then the entire sequence converges to `zBar`.
  Specialization to composite trust-region problems with compact sublevel sets.
- **Trust-region ratio asymptotics**: when linearized predicted decrease is uniformly linear in
  `‖d k‖` (`c * ‖d k‖ ≤ compTrPredDec ψ G (z k) (d k)` with `c > 0`, i.e., nonstationary linearized
  descent), the acceptance ratio `compTrRatio ψ G (z k) (d k)` converges to `1`.
- **Stationary sharpness counterexample on `ℝ`**: a $C^\infty$ stationary example `|z ^ 2|` where
  global subproblem minimizers give `compTrRatio ≡ 3 / 4` while `compTrPredDec = o(‖d‖)`.

## Main results

- `PaperLib.CompositeTrustRegion.exists_norm_step_lt_of_hasLinearizedGrowth`,
  `PaperLib.CompositeTrustRegion.exists_norm_step_lt_of_isMinOn_hasLinearizedGrowth`,
  `PaperLib.CompositeTrustRegion.exists_norm_step_lt_of_hasLinearizedGrowth_of_contDiffAt`.
- `PaperLib.CompositeTrustRegion.tendsto_of_mapClusterPt_of_hasSharpMinOn`,
  `PaperLib.CompositeTrustRegion.tendsto_of_mapClusterPt_of_hasLinearizedGrowth`,
  `PaperLib.CompositeTrustRegion.exists_mapClusterPt_of_isCompact_sublevel`,
  `PaperLib.CompositeTrustRegion.tendsto_of_mapClusterPt_of_contDiffAt_hasLinearizedGrowth`.
- `PaperLib.CompositeTrustRegion.tendsto_compTrRatio_one_of_hasStrictFDerivAt`,
  `PaperLib.CompositeTrustRegion.tendsto_compTrRatio_one_of_contDiffAt`.
- `PaperLib.CompositeTrustRegion.exists_stationary_compTrRatio_const_counterexample_real`.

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

open Filter Set Optimization
open scoped Topology NNReal

namespace PaperLib.CompositeTrustRegion

/-! ### Uniform subproblem step-size localization -/

section StepLocalization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Uniform subproblem step-size localization**: if `ψ` is convex and locally Lipschitz at
`G zBar`, `G` and `fderiv ℝ G` are continuous at `zBar`, and `(ψ, G)` has linearized sharp growth
with constant `γ > 0` at `zBar`, then for every `ε > 0` there exists `η > 0` such that every `z`
with `‖z - zBar‖ < η` and every step `d` satisfying
`compLinearModel ψ G z d ≤ compLinearModel ψ G z 0` satisfies `‖d‖ < ε`. -/
theorem exists_norm_step_lt_of_hasLinearizedGrowth {ψ : F → ℝ} {G : E → F} {zBar : E} {γ : ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar))
    (hG_cont : ContinuousAt G zBar) (hGf_cont : ContinuousAt (fderiv ℝ G) zBar)
    (hgrow : HasLinearizedGrowth ψ G zBar γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z d : E, ‖z - zBar‖ < η →
      compLinearModel ψ G z d ≤ compLinearModel ψ G z 0 → ‖d‖ < ε := by
  rcases hψ_lip with ⟨K, hK, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let ε' : ℝ := min ε (r / (4 * (‖fderiv ℝ G zBar‖ + 1)))
  have hε'_pos : 0 < ε' := lt_min hε (div_pos hr (by positivity))
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_r : ‖fderiv ℝ G zBar‖ * ε' < r / 4 := by
    have hmul : ‖fderiv ℝ G zBar‖ * ε' ≤
        ‖fderiv ℝ G zBar‖ * (r / (4 * (‖fderiv ℝ G zBar‖ + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
    have hlt : ‖fderiv ℝ G zBar‖ * (r / (4 * (‖fderiv ℝ G zBar‖ + 1))) < r / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg (fderiv ℝ G zBar)]
    exact hmul.trans_lt hlt
  let δG : ℝ := min (r / 4) (γ * ε' / (6 * (K + 1)))
  let δDf : ℝ := min (r / (4 * ε')) (γ / (6 * (K + 1)))
  have hδG : 0 < δG :=
    lt_min (by positivity) (div_pos (mul_pos hgrow.pos hε'_pos) (by positivity))
  have hδDf : 0 < δDf :=
    lt_min (div_pos hr (by positivity)) (div_pos hgrow.pos (by positivity))
  have hnearG : ∀ᶠ z in 𝓝 zBar, ‖G z - G zBar‖ < δG := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hG_cont.eventually (Metric.ball_mem_nhds (G zBar) hδG)
  have hnearDf : ∀ᶠ z in 𝓝 zBar, ‖fderiv ℝ G z - fderiv ℝ G zBar‖ < δDf := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      hGf_cont.eventually (Metric.ball_mem_nhds (fderiv ℝ G zBar) hδDf)
  obtain ⟨η, hη, hballη⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hnearG hnearDf)
  refine ⟨η, hη, fun z d hz_lt hd_dec ↦ ?_⟩
  have hz_mem : z ∈ Metric.ball zBar η :=
    Metric.mem_ball.2 (by simpa [dist_eq_norm] using hz_lt)
  obtain ⟨hzG, hzDf⟩ := hballη hz_mem
  have hsphere : ∀ u : E, ‖u‖ = ε' →
      (γ / 2) * ε' ≤ compLinearModel ψ G z u - compLinearModel ψ G z 0 := fun u hu ↦ by
    have hG_dist : ‖G z - G zBar‖ < r / 4 := hzG.trans_le (min_le_left _ _)
    have hDf_dist : ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε' < r / 4 := by
      calc ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε'
          < δDf * ε' := mul_lt_mul_of_pos_right hzDf hε'_pos
        _ ≤ (r / (4 * ε')) * ε' := mul_le_mul_of_nonneg_right (min_le_left _ _) hε'_pos.le
        _ = r / 4 := by field_simp
    have hm0_U : G zBar ∈ U := hball (Metric.mem_ball_self hr)
    have hm1_U : G z ∈ U := hball (by
      simpa [Metric.mem_ball, dist_eq_norm] using hG_dist.trans (by linarith))
    have hm2_U : G zBar + fderiv ℝ G zBar u ∈ U := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖fderiv ℝ G zBar u‖ ≤ ‖fderiv ℝ G zBar‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ G zBar‖ * ε' := by rw [hu]
        _ < r / 4 := hε'_r
        _ < r := by linarith
    have hm3_U : G z + fderiv ℝ G z u ∈ U := hball <| by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : G z + fderiv ℝ G z u - G zBar =
          (G z - G zBar) + fderiv ℝ G zBar u + (fderiv ℝ G z - fderiv ℝ G zBar) u := by
        simp only [sub_apply]
        abel
      rw [hdecomp]
      have h1 : ‖fderiv ℝ G zBar u‖ < r / 4 := by
        calc ‖fderiv ℝ G zBar u‖ ≤ ‖fderiv ℝ G zBar‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ G zBar‖ * ε' := by rw [hu]
          _ < r / 4 := hε'_r
      have h2 : ‖(fderiv ℝ G z - fderiv ℝ G zBar) u‖ < r / 4 := by
        calc ‖(fderiv ℝ G z - fderiv ℝ G zBar) u‖
            ≤ ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε' := by rw [hu]
          _ < r / 4 := hDf_dist
      calc ‖(G z - G zBar) + fderiv ℝ G zBar u + (fderiv ℝ G z - fderiv ℝ G zBar) u‖
          ≤ ‖(G z - G zBar) + fderiv ℝ G zBar u‖ + ‖(fderiv ℝ G z - fderiv ℝ G zBar) u‖ :=
            norm_add_le _ _
        _ ≤ ‖G z - G zBar‖ + ‖fderiv ℝ G zBar u‖ + ‖(fderiv ℝ G z - fderiv ℝ G zBar) u‖ := by
            gcongr; exact norm_add_le _ _
        _ < r / 4 + r / 4 + r / 4 := by linarith
        _ < r := by linarith
    have hdiff_u : |compLinearModel ψ G z u - compLinearModel ψ G zBar u| ≤
        K * (‖G z - G zBar‖ + ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε') := by
      simp only [compLinearModel_apply]
      calc |ψ (G z + fderiv ℝ G z u) - ψ (G zBar + fderiv ℝ G zBar u)|
          ≤ K * ‖(G z + fderiv ℝ G z u) - (G zBar + fderiv ℝ G zBar u)‖ :=
            hlip _ hm3_U _ hm2_U
        _ = K * ‖(G z - G zBar) + (fderiv ℝ G z - fderiv ℝ G zBar) u‖ := by
            congr 2; simp only [sub_apply]; abel
        _ ≤ K * (‖G z - G zBar‖ + ‖(fderiv ℝ G z - fderiv ℝ G zBar) u‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ K * (‖G z - G zBar‖ + ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε') := by
            gcongr; simpa [hu] using (fderiv ℝ G z - fderiv ℝ G zBar).le_opNorm u
    have hdiff_0 : |ψ (G zBar) - ψ (G z)| ≤ K * ‖G z - G zBar‖ := by
      calc |ψ (G zBar) - ψ (G z)| ≤ K * ‖G zBar - G z‖ := hlip _ hm0_U _ hm1_U
        _ = K * ‖G z - G zBar‖ := by rw [norm_sub_rev]
    have hK_err : K * (2 * ‖G z - G zBar‖ + ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε') ≤
        (γ / 2) * ε' := by
      have hG_b : ‖G z - G zBar‖ ≤ γ * ε' / (6 * (K + 1)) := hzG.le.trans (min_le_right _ _)
      have hDf_b : ‖fderiv ℝ G z - fderiv ℝ G zBar‖ ≤ γ / (6 * (K + 1)) :=
        hzDf.le.trans (min_le_right _ _)
      have hsum : 2 * ‖G z - G zBar‖ + ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε' ≤
          γ * ε' / (2 * (K + 1)) := by
        calc 2 * ‖G z - G zBar‖ + ‖fderiv ℝ G z - fderiv ℝ G zBar‖ * ε'
            ≤ 2 * (γ * ε' / (6 * (K + 1))) + (γ / (6 * (K + 1))) * ε' := by gcongr
          _ = γ * ε' / (2 * (K + 1)) := by field_simp; ring
      have hK_div : K * (γ * ε' / (2 * (K + 1))) ≤ (γ / 2) * ε' := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hgrow.pos, hε'_pos]
      exact (mul_le_mul_of_nonneg_left hsum hK).trans hK_div
    have hgrow_u := hgrow.le u
    rw [compLinearModel_zero]
    have h1 := (abs_le.1 hdiff_u).1
    have h2 := (abs_le.1 hdiff_0).1
    rw [hu] at hgrow_u
    linarith
  by_contra hge
  push Not at hge
  have hge' : ε' ≤ ‖d‖ := hε'_le.trans hge
  have hd_pos : 0 < ‖d‖ := hε'_pos.trans_le hge'
  let t : ℝ := ε' / ‖d‖
  have ht_pos : 0 < t := div_pos hε'_pos hd_pos
  have ht_le : t ≤ 1 := (div_le_one hd_pos).2 hge'
  let u : E := t • d
  have hu_norm : ‖u‖ = ε' := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]
    field_simp
  have hu_pos : 0 < compLinearModel ψ G z u - compLinearModel ψ G z 0 :=
    (mul_pos (half_pos hgrow.pos) hε'_pos).trans_le (hsphere u hu_norm)
  have hconv := (convexOn_compLinearModel hψ_conv G z).2 (mem_univ (0 : E)) (mem_univ d)
    (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hu_comb : (1 - t) • (0 : E) + t • d = u := by simp [u]
  rw [hu_comb, smul_eq_mul, smul_eq_mul] at hconv
  have hle_zero : compLinearModel ψ G z u ≤ compLinearModel ψ G z 0 := by
    calc compLinearModel ψ G z u
        ≤ (1 - t) * compLinearModel ψ G z 0 + t * compLinearModel ψ G z d := hconv
      _ ≤ (1 - t) * compLinearModel ψ G z 0 + t * compLinearModel ψ G z 0 := by
          gcongr
      _ = compLinearModel ψ G z 0 := by ring
  linarith

/-- Minimizer form of `exists_norm_step_lt_of_hasLinearizedGrowth`: holds for any step `d`
minimizing `compLinearModel ψ G z` over any set `D` with `0 ∈ D`. -/
theorem exists_norm_step_lt_of_isMinOn_hasLinearizedGrowth {ψ : F → ℝ} {G : E → F} {zBar : E}
    {γ : ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar))
    (hG_cont : ContinuousAt G zBar) (hGf_cont : ContinuousAt (fderiv ℝ G) zBar)
    (hgrow : HasLinearizedGrowth ψ G zBar γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (z d : E) (D : Set E), ‖z - zBar‖ < η → (0 : E) ∈ D →
      IsMinOn (compLinearModel ψ G z) D d → ‖d‖ < ε := by
  obtain ⟨η, hη, hbound⟩ := exists_norm_step_lt_of_hasLinearizedGrowth hψ_conv hψ_lip hG_cont
    hGf_cont hgrow hε
  exact ⟨η, hη, fun z d D hz h0 hmin ↦ hbound z d hz (hmin h0)⟩

/-- Finite-dimensional $C^1$ specialization of `exists_norm_step_lt_of_hasLinearizedGrowth`. -/
theorem exists_norm_step_lt_of_hasLinearizedGrowth_of_contDiffAt [FiniteDimensional ℝ F]
    {ψ : F → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) {G : E → F} {zBar : E} {γ : ℝ}
    (hG : ContDiffAt ℝ 1 G zBar) (hgrow : HasLinearizedGrowth ψ G zBar γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z d : E, ‖z - zBar‖ < η →
      compLinearModel ψ G z d ≤ compLinearModel ψ G z 0 → ‖d‖ < ε :=
  exists_norm_step_lt_of_hasLinearizedGrowth hψ_conv
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hψ_conv.locallyLipschitz
      (G zBar))
    hG.continuousAt (hG.continuousAt_fderiv one_ne_zero) hgrow hε

end StepLocalization

/-! ### Strong convergence of the whole iterate sequence -/

section StrongConvergence

/-- **Strong convergence under a local sharp minimum**: if `zBar` is a cluster point of `zSeq`,
`f` is continuous at `zBar` and nonincreasing along `zSeq`, `f` has a local sharp minimum on
`closedBall zBar δ`, successive iterates satisfy `‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖`, and
`‖zSeq k - zBar‖ < η` forces `‖dSeq k‖ < δ / 2`, then `zSeq` converges to `zBar`. -/
theorem tendsto_of_mapClusterPt_of_hasSharpMinOn {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {zSeq dSeq : ℕ → E} {zBar : E} {β δ η : ℝ} (hclus : MapClusterPt zBar atTop zSeq)
    (hf_cont : ContinuousAt f zBar) (hdec : ∀ k, f (zSeq (k + 1)) ≤ f (zSeq k))
    (hsharp : HasSharpMinOn f zBar β δ) (hstep : ∀ k, ‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖)
    (hη : 0 < η) (hloc : ∀ k, ‖zSeq k - zBar‖ < η → ‖dSeq k‖ < δ / 2) :
    Tendsto zSeq atTop (𝓝 zBar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let r : ℝ := min (η / 2) (min (δ / 2) (ε / 2))
  have hr_pos : 0 < r := lt_min (half_pos hη) (lt_min (half_pos hsharp.pos_radius) (half_pos hε))
  have hr_lt_η : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hr_le_δ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_lt_ε : r < ε := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hnhds_z : Metric.ball zBar r ∈ 𝓝 zBar := Metric.ball_mem_nhds zBar hr_pos
  have hnhds_f : {z | f z ∈ Metric.ball (f zBar) (β * r)} ∈ 𝓝 zBar :=
    hf_cont.eventually (Metric.ball_mem_nhds (f zBar) (mul_pos hsharp.pos_rate hr_pos))
  obtain ⟨K, -, hKz, hKf⟩ :=
    (Filter.frequently_atTop.1 (hclus.frequently (Filter.inter_mem hnhds_z hnhds_f))) 0
  rw [Metric.mem_ball, dist_eq_norm] at hKz
  rw [Set.mem_ofPred_eq, Metric.mem_ball, Real.dist_eq] at hKf
  have hbase_z : ‖zSeq K - zBar‖ ≤ r := hKz.le
  have hbase_f : f (zSeq K) - f zBar ≤ β * r := (abs_lt.1 hKf).2.le
  have hind : ∀ m : ℕ, ‖zSeq (K + m) - zBar‖ ≤ r ∧ f (zSeq (K + m)) - f zBar ≤ β * r := by
    intro m
    induction m with
    | zero => simpa using And.intro hbase_z hbase_f
    | succ m ih =>
      have hf_succ : f (zSeq (K + (m + 1))) - f zBar ≤ β * r := by
        have hm := hdec (K + m)
        rw [← Nat.add_assoc]
        linarith [ih.2]
      have hz_lt_η : ‖zSeq (K + m) - zBar‖ < η := ih.1.trans_lt hr_lt_η
      have hd_lt : ‖dSeq (K + m)‖ < δ / 2 := hloc (K + m) hz_lt_η
      have htri : ‖zSeq (K + m + 1) - zBar‖ < δ := by
        calc ‖zSeq (K + m + 1) - zBar‖
            = ‖(zSeq (K + m + 1) - zSeq (K + m)) + (zSeq (K + m) - zBar)‖ := by
                congr 1; abel
          _ ≤ ‖zSeq (K + m + 1) - zSeq (K + m)‖ + ‖zSeq (K + m) - zBar‖ := norm_add_le _ _
          _ ≤ ‖dSeq (K + m)‖ + r := add_le_add (hstep (K + m)) ih.1
          _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hd_lt hr_le_δ
          _ = δ := add_halves δ
      have hmem_ball : zSeq (K + (m + 1)) ∈ Metric.closedBall zBar δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← Nat.add_assoc]
        exact htri.le
      have hsharp_next := hsharp.le hmem_ball
      have hmul_le : β * ‖zSeq (K + (m + 1)) - zBar‖ ≤ β * r := by linarith
      exact ⟨le_of_mul_le_mul_left hmul_le hsharp.pos_rate, hf_succ⟩
  refine ⟨K, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [dist_eq_norm]
  exact (hind m).1.trans_lt hr_lt_ε

/-- **Cluster-point existence under compact sublevel set**: any sequence `zSeq` in a Hausdorff
space with nonincreasing objective `f (zSeq (k + 1)) ≤ f (zSeq k)` and compact initial sublevel set
`{w | f w ≤ f (zSeq 0)}` admits at least one cluster point in that sublevel set. -/
theorem exists_mapClusterPt_of_isCompact_sublevel {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : E → ℝ} {zSeq : ℕ → E} (hcpt : IsCompact {w : E | f w ≤ f (zSeq 0)})
    (hdec : ∀ k, f (zSeq (k + 1)) ≤ f (zSeq k)) :
    ∃ zBar ∈ {w : E | f w ≤ f (zSeq 0)}, MapClusterPt zBar atTop zSeq := by
  have hmem : ∀ᶠ k in atTop, zSeq k ∈ {w : E | f w ≤ f (zSeq 0)} :=
    Eventually.of_forall fun k ↦ sublevelSet_nonincreasing_mem hdec k
  obtain ⟨zBar, hzBar⟩ := clusterSet_nonempty_of_isCompact hcpt hmem
  have hsub : clusterSet zSeq ⊆ {w : E | f w ≤ f (zSeq 0)} :=
    clusterSet_subset_of_eventually_mem hcpt.isClosed hmem
  exact ⟨zBar, hsub hzBar, (mem_clusterSet_iff.1 hzBar)⟩

section CompositeConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Composite strong convergence at a cluster point**: if `ψ` is convex and locally Lipschitz at
`G zBar`, `G` is Fréchet differentiable at `zBar` with `fderiv ℝ G` continuous at `zBar`, and
`(ψ, G)` has linearized sharp growth at a cluster point `zBar` of `(zSeq)` generated by
monotone-nonincreasing steps `dSeq`
(`compLinearModel ψ G (zSeq k) (dSeq k) ≤ compLinearModel ψ G (zSeq k) 0` and
`‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖`), then `zSeq` converges to `zBar`. -/
theorem tendsto_of_mapClusterPt_of_hasLinearizedGrowth {ψ : F → ℝ} {G : E → F}
    {zSeq dSeq : ℕ → E} {zBar : E} {γ : ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lip : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar))
    (hG_diff : HasFDerivAt G (fderiv ℝ G zBar) zBar)
    (hGf_cont : ContinuousAt (fderiv ℝ G) zBar)
    (hgrow : HasLinearizedGrowth ψ G zBar γ) (hclus : MapClusterPt zBar atTop zSeq)
    (hdec : ∀ k, ψ (G (zSeq (k + 1))) ≤ ψ (G (zSeq k)))
    (hmodel : ∀ k, compLinearModel ψ G (zSeq k) (dSeq k) ≤ compLinearModel ψ G (zSeq k) 0)
    (hstep : ∀ k, ‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖) :
    Tendsto zSeq atTop (𝓝 zBar) := by
  obtain ⟨δ, -, hsharp⟩ := hasSharpMinOn_of_hasLinearizedGrowth hgrow hG_diff hψ_lip
  obtain ⟨η, hη, hloc⟩ := exists_norm_step_lt_of_hasLinearizedGrowth hψ_conv hψ_lip
    hG_diff.continuousAt hGf_cont hgrow (half_pos hsharp.pos_radius)
  exact tendsto_of_mapClusterPt_of_hasSharpMinOn hclus
    (hψ_lip.continuousAt.comp hG_diff.continuousAt) hdec hsharp hstep hη fun k hk ↦
    hloc (zSeq k) (dSeq k) hk (hmodel k)

/-- **Finite-dimensional $C^1$ composite strong convergence**: if `F` is finite-dimensional, `ψ` is
convex, `G` is `C¹` at a cluster point `zBar` of `zSeq` where `(ψ, G)` has linearized sharp
growth, and the objective `ψ ∘ G` is nonincreasing with steps `dSeq` improving `compLinearModel` and
bounding `‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖`, then `zSeq` converges to `zBar`. -/
theorem tendsto_of_mapClusterPt_of_contDiffAt_hasLinearizedGrowth [FiniteDimensional ℝ F]
    {ψ : F → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) {G : E → F} {zSeq dSeq : ℕ → E} {zBar : E}
    {γ : ℝ} (hG : ContDiffAt ℝ 1 G zBar) (hgrow : HasLinearizedGrowth ψ G zBar γ)
    (hclus : MapClusterPt zBar atTop zSeq)
    (hdec : ∀ k, ψ (G (zSeq (k + 1))) ≤ ψ (G (zSeq k)))
    (hmodel : ∀ k, compLinearModel ψ G (zSeq k) (dSeq k) ≤ compLinearModel ψ G (zSeq k) 0)
    (hstep : ∀ k, ‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖) :
    Tendsto zSeq atTop (𝓝 zBar) :=
  tendsto_of_mapClusterPt_of_hasLinearizedGrowth hψ_conv
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hψ_conv.locallyLipschitz
      (G zBar))
    (hG.differentiableAt one_ne_zero).hasFDerivAt (hG.continuousAt_fderiv one_ne_zero) hgrow hclus
    hdec hmodel hstep

end CompositeConvergence

end StrongConvergence

/-! ### Trust-region ratio asymptotics at nonstationary linearized descent -/

section RatioAsymptotics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Nonstationary trust-region ratio asymptotics**: if `ψ` is locally Lipschitz at `G zBar`,
`G` is strictly Fréchet differentiable at `zBar` with `fderiv ℝ G` continuous at `zBar`,
`z k → zBar`, `d k → 0` with `d k ≠ 0` eventually, and `c * ‖d k‖ ≤ compTrPredDec ψ G (z k) (d k)`
eventually for some `c > 0`, then `compTrRatio ψ G (z k) (d k) → 1`. -/
theorem tendsto_compTrRatio_one_of_hasStrictFDerivAt {ψ : F → ℝ} {G : E → F} {zBar : E}
    {z d : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hψ : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar))
    (hG : HasStrictFDerivAt G (fderiv ℝ G zBar) zBar)
    (hGf : ContinuousAt (fderiv ℝ G) zBar)
    (hz : Tendsto z atTop (𝓝 zBar)) (hd : Tendsto d atTop (𝓝 0))
    (hd_ne : ∀ᶠ k in atTop, d k ≠ 0)
    (hpred : ∀ᶠ k in atTop, c * ‖d k‖ ≤ compTrPredDec ψ G (z k) (d k)) :
    Tendsto (fun k ↦ compTrRatio ψ G (z k) (d k)) atTop (𝓝 1) := by
  rcases hψ with ⟨K, hK, U, hU, hlip⟩
  have hzd : Tendsto (fun k ↦ z k + d k) atTop (𝓝 zBar) := by
    simpa using hz.add hd
  have hGzd_mem : ∀ᶠ k in atTop, G (z k + d k) ∈ U :=
    (hG.continuousAt.tendsto.comp hzd).eventually hU
  have hlin_tend : Tendsto (fun k ↦ G (z k) + fderiv ℝ G (z k) (d k)) atTop (𝓝 (G zBar)) := by
    have hGz : Tendsto (fun k ↦ G (z k)) atTop (𝓝 (G zBar)) := hG.continuousAt.tendsto.comp hz
    have hDf_d : Tendsto (fun k ↦ fderiv ℝ G (z k) (d k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 (hGf.tendsto.comp hz)) 1 zero_lt_one
      let M : ℝ := ‖fderiv ℝ G zBar‖ + 1
      have hM : 0 < M := by positivity
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hd) (ε / M) (div_pos hε hM)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hk1 : ‖fderiv ℝ G (z k) - fderiv ℝ G zBar‖ < 1 := by
        simpa [dist_eq_norm] using hN₁ k ((le_max_left N₁ N₂).trans hk)
      have hk2 : ‖d k‖ < ε / M := by
        simpa [dist_eq_norm] using hN₂ k ((le_max_right N₁ N₂).trans hk)
      have hnorm_df : ‖fderiv ℝ G (z k)‖ ≤ M := by
        calc ‖fderiv ℝ G (z k)‖
            = ‖(fderiv ℝ G (z k) - fderiv ℝ G zBar) + fderiv ℝ G zBar‖ := by
                congr 1; abel
          _ ≤ ‖fderiv ℝ G (z k) - fderiv ℝ G zBar‖ + ‖fderiv ℝ G zBar‖ := norm_add_le _ _
          _ ≤ 1 + ‖fderiv ℝ G zBar‖ := by linarith
          _ = M := add_comm _ _
      rw [dist_zero_right]
      calc ‖fderiv ℝ G (z k) (d k)‖
          ≤ ‖fderiv ℝ G (z k)‖ * ‖d k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖d k‖ := mul_le_mul_of_nonneg_right hnorm_df (norm_nonneg _)
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hk2 hM
        _ = ε := by field_simp
    simpa using hGz.add hDf_d
  have hlin_mem : ∀ᶠ k in atTop, G (z k) + fderiv ℝ G (z k) (d k) ∈ U := hlin_tend.eventually hU
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ₁ : ℝ := ε * c / (3 * (K + 1))
  have hδ₁ : 0 < δ₁ := by positivity
  have hpair_tend : Tendsto (fun k ↦ (z k + d k, z k)) atTop (𝓝 (zBar, zBar)) := hzd.prodMk_nhds hz
  have hstrict_ev : ∀ᶠ k in atTop,
      ‖G (z k + d k) - G (z k) - fderiv ℝ G zBar (d k)‖ ≤ δ₁ * ‖d k‖ := by
    filter_upwards [hpair_tend.eventually (hG.isLittleO.bound hδ₁)] with k hk
    simpa [add_sub_cancel_left] using hk
  have hcont_ev : ∀ᶠ k in atTop, ‖fderiv ℝ G (z k) - fderiv ℝ G zBar‖ < δ₁ := by
    simpa [Metric.mem_ball, dist_eq_norm] using
      (hGf.tendsto.comp hz).eventually (Metric.ball_mem_nhds (fderiv ℝ G zBar) hδ₁)
  have hall := hGzd_mem.and (hlin_mem.and (hd_ne.and (hpred.and (hstrict_ev.and hcont_ev))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hall
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hk_G, hk_L, hk_ne, hk_pred, hk_str, hk_cnt⟩ := hN k hk
  have hd_pos : 0 < ‖d k‖ := norm_pos_iff.2 hk_ne
  have hpred_pos : 0 < compTrPredDec ψ G (z k) (d k) := (mul_pos hc hd_pos).trans_le hk_pred
  rw [Real.dist_eq, compTrRatio_sub_one_eq_of_ne_zero hpred_pos.ne',
    abs_of_pos hpred_pos]
  have hdiff_G : ‖(G (z k) + fderiv ℝ G (z k) (d k)) - G (z k + d k)‖ ≤ 2 * δ₁ * ‖d k‖ := by
    have hsplit : (G (z k) + fderiv ℝ G (z k) (d k)) - G (z k + d k) =
        -(G (z k + d k) - G (z k) - fderiv ℝ G zBar (d k)) +
          (fderiv ℝ G (z k) - fderiv ℝ G zBar) (d k) := by
      simp only [sub_apply]
      abel
    rw [hsplit]
    calc ‖-(G (z k + d k) - G (z k) - fderiv ℝ G zBar (d k)) +
            (fderiv ℝ G (z k) - fderiv ℝ G zBar) (d k)‖
        ≤ ‖-(G (z k + d k) - G (z k) - fderiv ℝ G zBar (d k))‖ +
            ‖(fderiv ℝ G (z k) - fderiv ℝ G zBar) (d k)‖ := norm_add_le _ _
      _ ≤ δ₁ * ‖d k‖ + ‖fderiv ℝ G (z k) - fderiv ℝ G zBar‖ * ‖d k‖ := by
          rw [norm_neg]
          exact add_le_add hk_str (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ δ₁ * ‖d k‖ + δ₁ * ‖d k‖ := by gcongr
      _ = 2 * δ₁ * ‖d k‖ := by ring
  have hnum : |compLinearModel ψ G (z k) (d k) - ψ (G (z k + d k))| ≤
      K * (2 * δ₁ * ‖d k‖) := by
    rw [compLinearModel_apply]
    exact (hlip _ hk_L _ hk_G).trans (mul_le_mul_of_nonneg_left hdiff_G hK)
  have hKδ : K * (2 * δ₁) < ε * c := by
    have hKeq : K * (2 * (ε * c / (3 * (K + 1)))) = (2 * K / (3 * (K + 1))) * (ε * c) := by
      ring
    dsimp [δ₁]
    rw [hKeq]
    have hfac : 2 * K / (3 * (K + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [mul_pos hε hc]
  have hnum_lt : |compLinearModel ψ G (z k) (d k) - ψ (G (z k + d k))| < ε * (c * ‖d k‖) := by
    calc |compLinearModel ψ G (z k) (d k) - ψ (G (z k + d k))|
        ≤ (K * (2 * δ₁)) * ‖d k‖ := by linarith
      _ < (ε * c) * ‖d k‖ := mul_lt_mul_of_pos_right hKδ hd_pos
      _ = ε * (c * ‖d k‖) := by ring
  exact (div_lt_iff₀ hpred_pos).2 (hnum_lt.trans_le (mul_le_mul_of_nonneg_left hk_pred hε.le))

/-- $C^1$ specialization of `tendsto_compTrRatio_one_of_hasStrictFDerivAt` (using
`ContDiffAt ℝ 1 G zBar`). -/
theorem tendsto_compTrRatio_one_of_contDiffAt {ψ : F → ℝ} {G : E → F} {zBar : E}
    {z d : ℕ → E} {c : ℝ} (hc : 0 < c)
    (hψ : VariationalAnalysis.IsLocallyLipschitzAt ψ (G zBar))
    (hG : ContDiffAt ℝ 1 G zBar) (hz : Tendsto z atTop (𝓝 zBar)) (hd : Tendsto d atTop (𝓝 0))
    (hd_ne : ∀ᶠ k in atTop, d k ≠ 0)
    (hpred : ∀ᶠ k in atTop, c * ‖d k‖ ≤ compTrPredDec ψ G (z k) (d k)) :
    Tendsto (fun k ↦ compTrRatio ψ G (z k) (d k)) atTop (𝓝 1) :=
  tendsto_compTrRatio_one_of_hasStrictFDerivAt hc hψ (hG.hasStrictFDerivAt_fderiv one_ne_zero)
    (hG.continuousAt_fderiv one_ne_zero) hz hd hd_ne hpred

end RatioAsymptotics

/-! ### Concrete positive and sharpness witnesses on `ℝ` -/

section Witnesses

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩

/-- Positive strong-convergence composite witness on `ℝ`: for `ψ(y) = |y|`, `G(z) = z`,
`z_k = (1 / 2) ^ k`, and `d_k = -(1 / 2) ^ (k + 1)`, every hypothesis of
`tendsto_of_mapClusterPt_of_contDiffAt_hasLinearizedGrowth` holds at `zBar = 0` and `z_k → 0`. -/
private theorem exists_composite_strong_convergence_witness_real :
    ∃ (ψ : ℝ → ℝ) (G : ℝ → ℝ) (zSeq dSeq : ℕ → ℝ) (zBar : ℝ) (γ : ℝ),
      ConvexOn ℝ Set.univ ψ ∧ ContDiff ℝ 1 G ∧ HasLinearizedGrowth ψ G zBar γ ∧
      MapClusterPt zBar atTop zSeq ∧
      (∀ k, ψ (G (zSeq (k + 1))) ≤ ψ (G (zSeq k))) ∧
      (∀ k, compLinearModel ψ G (zSeq k) (dSeq k) ≤ compLinearModel ψ G (zSeq k) 0) ∧
      (∀ k, ‖zSeq (k + 1) - zSeq k‖ ≤ ‖dSeq k‖) ∧
      Tendsto zSeq atTop (𝓝 zBar) := by
  let zSeq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let dSeq : ℕ → ℝ := fun k ↦ -((1 / 2 : ℝ) ^ (k + 1))
  have htend : Tendsto zSeq atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨abs, id, zSeq, dSeq, 0, 1, convexOn_abs_univ, contDiff_id,
    ⟨zero_lt_one, fun d ↦ by simp [compLinearModel_apply]⟩, htend.mapClusterPt,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, htend⟩
  · have hpos1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hpos0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    change |zSeq (k + 1)| ≤ |zSeq k|
    dsimp [zSeq]
    rw [abs_of_nonneg hpos1, abs_of_nonneg hpos0, pow_succ]
    linarith
  · rw [compLinearModel_apply, compLinearModel_zero]
    dsimp only [id]
    rw [(hasDerivAt_id (zSeq k)).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one, zSeq, dSeq]
    have hpos0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hpos1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have heq : (1 / 2 : ℝ) ^ k + -((1 / 2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [heq, abs_of_nonneg hpos1, abs_of_nonneg hpos0, pow_succ]
    linarith
  · have heq : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k = -((1 / 2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    dsimp [zSeq, dSeq]
    rw [heq]

/-- Positive nonstationary ratio witness on `ℝ`: for `ψ(y) = |y|`, `G(z) = z + z ^ 2`, `zBar = 1`,
`z_k = 1 + (1 / 2) ^ k`, and `d_k = -(1 / 2) ^ (k + 1)`, linearized predicted decrease is uniformly
bounded below by `3 * ‖d_k‖` and `compTrRatio ψ G (z_k) (d_k) → 1`. -/
private theorem exists_nonstationary_compTrRatio_tendsto_one_witness_real :
    ∃ (ψ : ℝ → ℝ) (G : ℝ → ℝ) (zBar : ℝ) (z d : ℕ → ℝ) (c : ℝ),
      0 < c ∧ ConvexOn ℝ Set.univ ψ ∧ ContDiff ℝ 1 G ∧
      Tendsto z atTop (𝓝 zBar) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ k, d k ≠ 0) ∧ (∀ k, c * ‖d k‖ ≤ compTrPredDec ψ G (z k) (d k)) ∧
      Tendsto (fun k ↦ compTrRatio ψ G (z k) (d k)) atTop (𝓝 1) := by
  let G : ℝ → ℝ := fun z ↦ z + z ^ 2
  let z : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ k
  let d : ℕ → ℝ := fun k ↦ -((1 / 2 : ℝ) ^ (k + 1))
  have hGc : ContDiff ℝ 1 G := contDiff_id.add (contDiff_id.pow 2)
  have hGd : ∀ x : ℝ, HasDerivAt G (1 + 2 * x) x := fun x ↦ by
    simpa using (hasDerivAt_id x).fun_add (hasDerivAt_pow 2 x)
  have hz : Tendsto z atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [z] using tendsto_const_nhds.add h0
  have hd : Tendsto d atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa [d] using h0.neg
  have hpred : ∀ k, (3 : ℝ) * ‖d k‖ ≤ compTrPredDec abs G (z k) (d k) := fun k ↦ by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hzk_gt : 1 < z k := by dsimp [z]; linarith
    have hG_pos : 0 < G (z k) := by dsimp [G]; nlinarith [hzk_gt]
    have hfd : fderiv ℝ G (z k) (d k) = (1 + 2 * z k) * d k := by
      rw [(hGd (z k)).hasFDerivAt.fderiv]
      simp [smul_eq_mul, mul_comm]
    have harg_pos : 0 ≤ G (z k) + fderiv ℝ G (z k) (d k) := by
      rw [hfd]
      dsimp [G, z, d]
      rw [pow_succ]
      ring_nf
      positivity
    rw [compTrPredDec_apply, compLinearModel_apply, abs_of_pos hG_pos, abs_of_nonneg harg_pos, hfd]
    have hnorm : ‖d k‖ = -d k := by
      rw [Real.norm_eq_abs]
      dsimp [d]
      rw [abs_neg, abs_of_pos (by positivity), neg_neg]
    have hd_neg : d k < 0 := neg_lt_zero.mpr (by positivity)
    rw [hnorm]
    nlinarith [hzk_gt, hd_neg]
  have hne : ∀ k, d k ≠ 0 := fun k ↦ neg_ne_zero.mpr (by positivity)
  have hratio := tendsto_compTrRatio_one_of_contDiffAt (ψ := abs) (G := G) (zBar := 1) (c := 3)
    (by norm_num)
    (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      convexOn_abs_univ.locallyLipschitz (G 1))
    hGc.contDiffAt hz hd (Eventually.of_forall hne) (Eventually.of_forall hpred)
  exact ⟨abs, G, 1, z, d, 3, by norm_num, convexOn_abs_univ, hGc, hz, hd, hne, hpred, hratio⟩

/-- Sharpness counterexample for nonstationary ratio assumption: for `ψ(y) = |y|` and
`G(z) = z ^ 2` ($C^\infty$) at the stationary limit `zBar = 0`, with `z_k = (1 / 2) ^ k → 0` and
exact global linearized minimizer `d_k = -z_k / 2 → 0`, predicted decrease is positive but
`compTrRatio ψ G (z_k) (d_k) = 3 / 4` identically (never tending to `1`), because
`compTrPredDec = o(‖d_k‖)`. -/
theorem exists_stationary_compTrRatio_const_counterexample_real :
    ∃ (ψ : ℝ → ℝ) (G : ℝ → ℝ) (z d : ℕ → ℝ),
      ConvexOn ℝ Set.univ ψ ∧ ContDiff ℝ ⊤ G ∧
      Tendsto z atTop (𝓝 (0 : ℝ)) ∧ Tendsto d atTop (𝓝 (0 : ℝ)) ∧
      (∀ k, d k ≠ 0) ∧
      (∀ k, IsMinOn (compLinearModel ψ G (z k)) Set.univ (d k)) ∧
      (∀ k, 0 < compTrPredDec ψ G (z k) (d k)) ∧
      (∀ k, compTrRatio ψ G (z k) (d k) = 3 / 4) ∧
      Tendsto (fun k ↦ compTrPredDec ψ G (z k) (d k) / ‖d k‖) atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun z ↦ z ^ 2
  let z : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let d : ℕ → ℝ := fun k ↦ -z k / 2
  have hGc : ContDiff ℝ ⊤ G := contDiff_id.pow 2
  have hGd : ∀ x : ℝ, HasDerivAt G (2 * x) x := fun x ↦ by
    simpa using hasDerivAt_pow 2 x
  have hfd : ∀ x v : ℝ, fderiv ℝ G x v = 2 * x * v := fun x v ↦ by
    rw [(hGd x).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hz : Tendsto z atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : Tendsto d atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun k ↦ -z k / 2) atTop (𝓝 (-0 / 2 : ℝ)) := hz.neg.div_const 2
    simpa [d] using h0
  have hmin : ∀ k, IsMinOn (compLinearModel abs G (z k)) Set.univ (d k) := fun k u _ ↦ by
    change compLinearModel abs G (z k) (d k) ≤ compLinearModel abs G (z k) u
    rw [compLinearModel_apply, compLinearModel_apply, hfd, hfd]
    have hzero : G (z k) + 2 * z k * d k = 0 := by dsimp [G, d]; ring
    rw [hzero, abs_zero]
    exact abs_nonneg _
  have hpred : ∀ k, compTrPredDec abs G (z k) (d k) = (z k) ^ 2 := fun k ↦ by
    rw [compTrPredDec_apply, compLinearModel_apply, hfd]
    have hzero : G (z k) + 2 * z k * d k = 0 := by dsimp [G, d]; ring
    rw [hzero, abs_zero, sub_zero]
    dsimp [G]
    exact abs_of_nonneg (sq_nonneg _)
  have hpred_pos : ∀ k, 0 < compTrPredDec abs G (z k) (d k) := fun k ↦ by
    rw [hpred k]
    exact sq_pos_of_pos (by positivity)
  have hratio : ∀ k, compTrRatio abs G (z k) (d k) = 3 / 4 := fun k ↦ by
    rw [compTrRatio_apply, compTrActualDec_apply, hpred k]
    have hz_ne : z k ≠ 0 := by dsimp [z]; positivity
    have hG1 : |G (z k)| = (z k) ^ 2 := abs_of_nonneg (sq_nonneg _)
    have hG2 : |G (z k + d k)| = (z k) ^ 2 / 4 := by
      have heq : G (z k + d k) = (z k) ^ 2 / 4 := by dsimp [G, d]; ring
      rw [heq]
      exact abs_of_nonneg (by positivity)
    rw [hG1, hG2]
    field_simp [hz_ne]
    ring
  have hquot : Tendsto (fun k ↦ compTrPredDec abs G (z k) (d k) / ‖d k‖) atTop (𝓝 0) := by
    have h_eq : (fun k ↦ compTrPredDec abs G (z k) (d k) / ‖d k‖) = fun k ↦ 2 * z k := by
      ext k
      rw [hpred k]
      have hz_pos : 0 < z k := by dsimp [z]; positivity
      have hnorm : ‖d k‖ = z k / 2 := by
        rw [Real.norm_eq_abs]
        dsimp [d]
        rw [abs_div, abs_neg, abs_of_pos hz_pos, abs_of_pos (by norm_num)]
      rw [hnorm]
      field_simp [hz_pos.ne']
    rw [h_eq]
    simpa using hz.const_mul 2
  exact ⟨abs, G, z, d, convexOn_abs_univ, hGc, hz, hd,
    fun k ↦ by dsimp [d, z]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num),
    hmin, hpred_pos, hratio, hquot⟩

end Witnesses

end PaperLib.CompositeTrustRegion
