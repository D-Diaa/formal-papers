module

public import PaperLib.Dynamics.CenterManifoldReduction.Homological
public import PaperLib.Dynamics.CenterManifoldReduction.Witnesses.BaseCase

/-!
# Sharpness Counterexamples and Auxiliary Predicate Witnesses for Parabolic Slow-Manifold Reduction

Under standard Lean axioms, hypothesis-sharpness counterexamples and auxiliary predicate
separation witnesses for
sectorial evolutionary slow-manifold reduction:

* Five sharpness counterexamples: zero fast dissipation, spiral/oscillatory fast modes ($\pm i$,
  $1 \pm 2 i$), discontinuous forcing on a sectorial system, overdetermined boundary
  $\mathcal{B}((u, y), p) = p$, and underdetermined domain embedding $j(v) = (v, 0)$.
* Six separating witnesses for chart invariance, admissible trajectories, order-$1$ vs. order-$2$
  residual accuracy and uniform transfer, homological solvability, and tilted gauges.

## Main declarations

* Sharpness counterexamples: `Dynamics.not_isDissipativeSlowSystem_degenFast`,
  `Dynamics.not_isSectorialSlowSystem_degenFast`, `Dynamics.spiralFastEvolutionOp`,
  `Dynamics.spiralFastLinearOp`, `Dynamics.not_isDissipativeSlowSystem_spiralFast`,
  `Dynamics.not_isDissipativeSlowSystem_oscillatoryCenter`,
  `Dynamics.existsUnique_oscillatoryCenter_fast`,
  `Dynamics.not_isDissipativeSlowSystem_unstableSpiral`, `Dynamics.nonsmoothSlowEvolutionOp`,
  `Dynamics.isSectorialSlowSystem_nonsmoothSlow`, `Dynamics.not_isSmoothNearEquilSet_nonsmoothSlow`,
  `Dynamics.not_exists_continuous_invariantChart_nonsmoothSlow`,
  `Dynamics.isDissipativeSlowSystem_incompBoundary`,
  `Dynamics.isSmoothNearEquilSet_incompBoundary`,
  `Dynamics.not_isSectorialSlowSystem_incompBoundary`,
  `Dynamics.not_exists_invariantChart_incompBoundary`,
  `Dynamics.isDissipativeSlowSystem_underdeterminedDomain`,
  `Dynamics.isSmoothNearEquilSet_underdeterminedDomain`,
  `Dynamics.not_isSectorialSlowSystem_underdeterminedDomain`,
  `Dynamics.not_exists_invariantChart_underdeterminedDomain`.
* Auxiliary witnesses: `Dynamics.flatEquilChartMap`,
  `Dynamics.not_isInvariantEvolutionaryChartOn_flatEquilChart`,
  `Dynamics.not_hasSlowManifoldEmergence_flatEquilChart`,
  `Dynamics.not_hasSlowManifoldResidualApprox_flatEquilChart`,
  `Dynamics.not_isSlowManifoldReductionChart_flatEquilChart`,
  `Dynamics.coupledSlowRelaxingTrajectory`,
  `Dynamics.isAdmissibleEvolutionaryTrajectory_coupledSlowRelaxing`,
  `Dynamics.not_isAdmissibleEvolutionaryTrajectory_flatConst`,
  `Dynamics.isAsymptoticSlowChartApprox_flatEquilChart_one`,
  `Dynamics.not_isAsymptoticSlowChartApprox_flatEquilChart_two`,
  `Dynamics.hasUniformResidualErrorTransfer_coupledSlow_flatEquil_one`,
  `Dynamics.not_hasUniformResidualErrorTransfer_flatEquil_coupledSlow_two`,
  `Dynamics.firstOrderCoupledCorrMap`,
  `Dynamics.solvesEvolutionaryHomologicalEq_firstOrderCoupled`,
  `Dynamics.not_solvesEvolutionaryHomologicalEq_zero_coupledSlow`,
  `Dynamics.tiltedGaugeAmpGauge`, `Dynamics.isSectorialSlowSystem_tiltedGauge`,
  `Dynamics.tiltedGaugeAmpGauge_fastVec_eq_zero`,
  `Dynamics.tiltedGaugeAmpGauge_linearOp_fastVec_ne_zero`.
-/

@[expose] public section

namespace Dynamics

open PaperLib.Dynamics
open Set Filter
open ContinuousLinearMap (fst snd inr)
open scoped Topology

/-! ### Private helpers -/

section PrivateHelpers

private lemma not_linear_le_mul_sq_on_pos {δ M c : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hc : 1 ≤ c)
    (hbd : ∀ p : ℝ, 0 < p → p < δ → c * p ≤ M * p ^ 2) : False := by
  let p₀ : ℝ := min (δ / 2) (1 / (M + 1)); have hp₀ : 0 < p₀ := lt_min (half_pos hδ) (by positivity)
  have hle := hbd p₀ hp₀ ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hc_le : c ≤ M * p₀ := by nlinarith
  have hmul : M * p₀ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM
  have hlt : M * (1 / (M + 1)) < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

private lemma half_mem_slice {r : ℝ → ℝ} (hr0 : 0 < r 0) :
    ((0 : ℝ), r 0 / 2) ∈ parameterSliceSet Set.univ r :=
  ⟨trivial, by rw [Real.norm_eq_abs, abs_of_pos (half_pos hr0)]; exact half_lt_self hr0⟩

end PrivateHelpers

/-! ### Part 3: Five hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

private lemma isDissipative_negSnd {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Bop : (ℝ × ℝ) × ℝ → B} {πV : ℝ × ℝ →L[ℝ] ℝ} (hsplit : IsAmplitudeSplitting πV planarSlowIncl)
    (hB0 : ∀ v : ℝ × ℝ, Bop (v, 0) = 0) :
    IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2)) Bop πV planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) := by
  have hdiss := isSectorialSlowSystem_driftSlow.isDissipative
  refine isDissipativeSlowSystem_iff.mpr ⟨isOpen_univ, fun _ _ _ hj _ ↦ hj, hsplit,
    isAmplitudeSplitting_planarSlow, fun _ _ ↦ by simp, fun u _ ↦ hB0 _, fun u _ ↦ ?_,
    fun _ _ ↦ by simpa only [hB0] using differentiableAt_const (0 : B),
    fun u hu ↦ ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, zero_lt_one, ?_⟩⟩
  · rw [show (fun v : ℝ × ℝ ↦ ((0 : ℝ), -v.2)) = driftSlowLinearOp u by ext ⟨vx, vy⟩ <;> simp]
    exact (driftSlowLinearOp u).hasFDerivAt
  · obtain ⟨N, c₁, c₂, hc₁, hc₂, hle, hge, hres⟩ := hdiss.exists_dissipative_seminorm hu
    exact ⟨N, c₁, c₂, hc₁, hc₂, hle, hge, fun w lam hlam hw _ ↦
      hres w lam hlam hw (Subsingleton.elim _ _)⟩

/-- **Sharpness 1 (Zero Fast Dissipation)**: the degenerate zero-linearization system on
$\mathbb{R}^2$ fails `Dynamics.IsDissipativeSlowSystem`. -/
theorem not_isDissipativeSlowSystem_degenFast :
    ¬ IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ × ℝ)) (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ))
        planarSlowProj planarSlowProj planarSlowIncl (fun _ ↦ 0) (fun _ ↦ 1) := fun hE ↦
  one_ne_zero (congr_arg Prod.snd <| hE.eq_zero_of_spectralProj_eq_zero (w := ((0 : ℝ), (1 : ℝ)))
    (mem_univ 0) rfl (Subsingleton.elim _ _) rfl)

/-- The degenerate zero-linearization system fails `Dynamics.IsSectorialSlowSystem`. -/
theorem not_isSectorialSlowSystem_degenFast :
    ¬ IsSectorialSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ × ℝ)) (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ))
        planarSlowProj planarSlowProj planarSlowIncl (fun _ ↦ 0) (fun _ ↦ 1) :=
  fun hS ↦ not_isDissipativeSlowSystem_degenFast hS.isDissipative

/-- Fast-spiral evolution operator $\mathcal{F}((u, (y_1, y_2)), p) =
(0, (\alpha y_1 - \beta y_2, \beta y_1 + \alpha y_2))$. -/
def spiralFastEvolutionOp (α β : ℝ) (vp : (ℝ × (ℝ × ℝ)) × ℝ) : ℝ × (ℝ × ℝ) :=
  (0, (α * vp.1.2.1 - β * vp.1.2.2, β * vp.1.2.1 + α * vp.1.2.2))

/-- Definitional expansion of `Dynamics.spiralFastEvolutionOp`. -/
lemma spiralFastEvolutionOp_def (α β : ℝ) : spiralFastEvolutionOp α β =
    fun vp ↦ (0, (α * vp.1.2.1 - β * vp.1.2.2, β * vp.1.2.1 + α * vp.1.2.2)) := rfl

/-- Pointwise evaluation of `Dynamics.spiralFastEvolutionOp` on pairs `(v, p)`. -/
@[simp, grind =]
lemma spiralFastEvolutionOp_apply (α β : ℝ) (v : ℝ × (ℝ × ℝ)) (p : ℝ) :
    spiralFastEvolutionOp α β (v, p) = (0, (α * v.2.1 - β * v.2.2, β * v.2.1 + α * v.2.2)) := rfl

/-- Fast-spiral linear operator with eigenvalues $\alpha \pm i \beta$. -/
def spiralFastLinearOp (α β : ℝ) (_ : ℝ) : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × (ℝ × ℝ) :=
  (inr ℝ ℝ (ℝ × ℝ)).comp ((((α • fst ℝ ℝ ℝ) - (β • snd ℝ ℝ ℝ)).prod
    ((β • fst ℝ ℝ ℝ) + (α • snd ℝ ℝ ℝ))).comp (snd ℝ ℝ (ℝ × ℝ)))

/-- Definitional expansion of `Dynamics.spiralFastLinearOp`. -/
lemma spiralFastLinearOp_def (α β : ℝ) : spiralFastLinearOp α β = fun _ ↦
    (inr ℝ ℝ (ℝ × ℝ)).comp ((((α • fst ℝ ℝ ℝ) - (β • snd ℝ ℝ ℝ)).prod
      ((β • fst ℝ ℝ ℝ) + (α • snd ℝ ℝ ℝ))).comp (snd ℝ ℝ (ℝ × ℝ))) := rfl

/-- Pointwise evaluation of `Dynamics.spiralFastLinearOp`. -/
@[simp, grind =]
lemma spiralFastLinearOp_apply (α β u : ℝ) (v : ℝ × (ℝ × ℝ)) :
    spiralFastLinearOp α β u v = (0, (α * v.2.1 - β * v.2.2, β * v.2.1 + α * v.2.2)) := rfl

/-- **Sharpness 2 (Spiral and Oscillatory Fast Modes)**: any fast-spiral system with $\alpha > -1$
fails `Dynamics.IsDissipativeSlowSystem` by complex-eigenpair exclusion. -/
theorem not_isDissipativeSlowSystem_spiralFast {α : ℝ} (hα : -1 < α) (β : ℝ) :
    ¬ IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ)))
        (spiralFastEvolutionOp α β) (fun _ : (ℝ × (ℝ × ℝ)) × ℝ ↦ (0 : Fin 0 → ℝ))
        coupledSlowAmpGauge coupledSlowAmpGauge coupledSlowEquilEmbed
        (spiralFastLinearOp α β) (fun _ ↦ 1) := fun hE ↦
  hE.not_complex_eigenpair (u := 0) (w₁ := (0, (1, 0))) (w₂ := (0, (0, 1)))
    (α := α) (β := -β) (mem_univ 0) rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (by ext <;> simp) (by ext <;> simp) (by simpa using hα)
    (fun h ↦ one_ne_zero (congr_arg (fun p ↦ p.1.2.1) h))

/-- Undamped oscillatory center ($\alpha = 0, \beta = 1$, eigenvalues $\pm i$) fails
`Dynamics.IsDissipativeSlowSystem`. -/
theorem not_isDissipativeSlowSystem_oscillatoryCenter :
    ¬ IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ)))
        (spiralFastEvolutionOp 0 1) (fun _ : (ℝ × (ℝ × ℝ)) × ℝ ↦ (0 : Fin 0 → ℝ))
        coupledSlowAmpGauge coupledSlowAmpGauge coupledSlowEquilEmbed
        (spiralFastLinearOp 0 1) (fun _ ↦ 1) :=
  not_isDissipativeSlowSystem_spiralFast (by norm_num) 1

/-- The oscillatory center operator $L_0(0, (y_1, y_2)) = (0, (-y_2, y_1))$ is bijective on
$\ker \Pi_V$ at $\lambda = 0$. -/
theorem existsUnique_oscillatoryCenter_fast (z : ℝ × (ℝ × ℝ)) (hz : coupledSlowAmpGauge z = 0) :
    ∃! w : ℝ × (ℝ × ℝ), coupledSlowAmpGauge w = 0 ∧ spiralFastLinearOp 0 1 0 w = z := by
  rcases z with ⟨z₁, z₂, z₃⟩; have hz₁ : z₁ = 0 := hz; subst hz₁
  refine ⟨(0, (z₃, -z₂)), ⟨rfl, by ext <;> simp⟩, fun ⟨w₁, w₂, w₃⟩ ⟨hw₁, heq⟩ ↦ ?_⟩
  have h2 : -w₃ = z₂ := by simpa using congr_arg (fun v : ℝ × (ℝ × ℝ) ↦ v.2.1) heq
  have h3 : w₂ = z₃ := by simpa using congr_arg (fun v : ℝ × (ℝ × ℝ) ↦ v.2.2) heq
  exact Prod.ext hw₁ (Prod.ext h3 (by linarith))

/-- Unstable right-half-plane spiral ($\alpha = 1, \beta = 2$, eigenvalues $1 \pm 2 i$) fails
`Dynamics.IsDissipativeSlowSystem`. -/
theorem not_isDissipativeSlowSystem_unstableSpiral :
    ¬ IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × (ℝ × ℝ)))
        (spiralFastEvolutionOp 1 2) (fun _ : (ℝ × (ℝ × ℝ)) × ℝ ↦ (0 : Fin 0 → ℝ))
        coupledSlowAmpGauge coupledSlowAmpGauge coupledSlowEquilEmbed
        (spiralFastLinearOp 1 2) (fun _ ↦ 1) :=
  not_isDissipativeSlowSystem_spiralFast (by norm_num) 2

/-- Discontinuous-parameter evolution operator $\mathcal{F}((u, y), p) = (0, -y + 1 -
\mathbf{1}_{p = 0})$. -/
noncomputable def nonsmoothSlowEvolutionOp (vp : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (0, -vp.1.2 + if vp.2 = 0 then 0 else 1)

/-- Definitional expansion of `Dynamics.nonsmoothSlowEvolutionOp`. -/
lemma nonsmoothSlowEvolutionOp_def :
    nonsmoothSlowEvolutionOp = fun vp ↦ (0, -vp.1.2 + if vp.2 = 0 then 0 else 1) := rfl

/-- Pointwise evaluation of `Dynamics.nonsmoothSlowEvolutionOp` on pairs `(v, p)`. -/
@[simp, grind =]
lemma nonsmoothSlowEvolutionOp_apply (v : ℝ × ℝ) (p : ℝ) :
    nonsmoothSlowEvolutionOp (v, p) = (0, -v.2 + if p = 0 then 0 else 1) := rfl

/-- **Sharpness 3 (Discontinuous Forcing)**: `nonsmoothSlowEvolutionOp` is a genuine sectorial
evolutionary slow system. -/
theorem isSectorialSlowSystem_nonsmoothSlow :
    IsSectorialSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) nonsmoothSlowEvolutionOp
      (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowProj planarSlowIncl
      driftSlowLinearOp (fun _ ↦ 1) :=
  isSectorialSlowSystem_of_hasFastSpectralGap isOpen_univ isAmplitudeSplitting_planarSlow
    (fun _ _ ↦ by simp) (fun u _ ↦ by
      rw [show (fun v : ℝ × ℝ ↦ nonsmoothSlowEvolutionOp (v, 0)) = driftSlowLinearOp u by
        ext ⟨vx, vy⟩ <;> simp]; exact (driftSlowLinearOp u).hasFDerivAt)
    (fun u _ ↦ hasFastSpectralGap_driftSlow u)

/-- `nonsmoothSlowEvolutionOp` fails $C^m$-smoothness near $\mathbb{E}_0(\mathbb{R})$ for every
$m \in \mathbb{N}$. -/
theorem not_isSmoothNearEquilSet_nonsmoothSlow (m : ℕ) :
    ¬ IsSmoothNearEquilSet Set.univ planarSlowIncl nonsmoothSlowEvolutionOp
        (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) m := fun hsm ↦ by
  obtain ⟨Ω₀, hΩ₀, hsub, hF_cd, _⟩ := (isSmoothNearEquilSet_iff ..).mp hsm
  have hmem : (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ Ω₀ :=
    hsub ((mem_admissibleEquilSet_iff _ _ _).mpr ⟨0, trivial, rfl, rfl⟩)
  have hcont : ContinuousAt (fun p : ℝ ↦ (nonsmoothSlowEvolutionOp ((0, 0), p)).2) 0 :=
    continuous_snd.continuousAt.comp (((hF_cd.continuousOn _ hmem).continuousAt
      (hΩ₀.mem_nhds hmem)).comp (continuous_const.prodMk continuous_id).continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by positivity)
  have hlt := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
  have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'; simp [hne] at hlt; norm_num at hlt

/-- `nonsmoothSlowEvolutionOp` admits no continuous invariant chart on any $\Omega(\mathbb{R}, r)$
with $r(0) > 0$ and $r$ continuous at $0$. -/
theorem not_exists_continuous_invariantChart_nonsmoothSlow :
    ¬ ∃ (r : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
        0 < r 0 ∧ ContinuousAt r 0 ∧ ContinuousOn Φ (parameterSliceSet Set.univ r) ∧
        IsInvariantEvolutionaryChartOn (ContinuousLinearMap.id ℝ (ℝ × ℝ)) nonsmoothSlowEvolutionOp
          (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ)) planarSlowProj planarSlowIncl
          (parameterSliceSet Set.univ r) Φ g := by
  rintro ⟨r, Φ, g, hr0, hr_cont, hΦ_cont, hC⟩
  have hmem0 := zero_mem_parameterSliceSet (Uadm := Set.univ) (P := ℝ) trivial hr0
  have hnhds0 : parameterSliceSet Set.univ r ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    have hprod : ∀ᶠ up : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), r 0 / 2 < r up.1 ∧ ‖up.2‖ < r 0 / 2 := by
      rw [nhds_prod_eq]
      exact (hr_cont.eventually (lt_mem_nhds (half_lt_self hr0))).prod_mk
        (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hr0)))
    exact mem_of_superset hprod fun ⟨u, p⟩ ⟨hu, hp⟩ ↦ ⟨trivial, hp.trans hu⟩
  have hcont : ContinuousAt (fun p : ℝ ↦ (Φ (0, p)).2) 0 := continuous_snd.continuousAt.comp
    (((hΦ_cont _ hmem0).continuousAt hnhds0).comp
      (continuous_const.prodMk continuous_id).continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by positivity)
  let p₀ : ℝ := min (δ / 2) (r 0 / 2); have hp₀ : 0 < p₀ := lt_min (half_pos hδ) (half_pos hr0)
  have hp₀_r : ‖p₀‖ < r 0 := by
    rw [Real.norm_eq_abs, abs_of_pos hp₀]; exact (min_le_right _ _).trans_lt (half_lt_self hr0)
  have hmem_p : ((0 : ℝ), p₀) ∈ parameterSliceSet Set.univ r := ⟨trivial, hp₀_r⟩
  have hg0 : g (0, p₀) = 0 := hC.reducedField_eq_spectralProj_evolutionOp planarSlowProj
    (fun _ ↦ rfl) hmem_p ((hr_cont.eventually (lt_mem_nhds hp₀_r)).mono fun _ hu ↦ ⟨trivial, hu⟩)
  have htang := hC.tangency_eq hmem_p; rw [hg0, map_zero, map_zero] at htang
  have hy_p : (Φ (0, p₀)).2 = 1 := by
    have h2 := congr_arg Prod.snd htang
    simp only [Prod.snd_zero, nonsmoothSlowEvolutionOp_apply, hp₀.ne', ↓reduceIte] at h2; linarith
  have hy_0 : (Φ (0, 0)).2 = 0 := by rw [hC.chartMap_zero hmem0]; rfl
  have hlt := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp₀]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [hy_p, hy_0, Real.dist_eq, sub_zero, abs_one] at hlt; norm_num at hlt

/-- **Sharpness 4 (Overdetermined Boundary Operator)**: $\mathcal{F}((u, y), p) = (0, -y)$,
$\mathcal{B}((u, y), p) = p$ satisfies `Dynamics.IsDissipativeSlowSystem`. -/
theorem isDissipativeSlowSystem_incompBoundary :
    IsDissipativeSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2)) (fun vp : (ℝ × ℝ) × ℝ ↦ vp.2)
      planarSlowProj planarSlowProj planarSlowIncl driftSlowLinearOp (fun _ ↦ 1) :=
  isDissipative_negSnd isAmplitudeSplitting_planarSlow (fun _ ↦ rfl)

/-- The overdetermined boundary system is $C^m$-smooth everywhere for every $m \in \mathbb{N}$. -/
theorem isSmoothNearEquilSet_incompBoundary (m : ℕ) :
    IsSmoothNearEquilSet Set.univ planarSlowIncl (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2))
      (fun vp : (ℝ × ℝ) × ℝ ↦ vp.2) m :=
  (isSmoothNearEquilSet_iff ..).mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst).neg).contDiffOn,
    contDiff_snd.contDiffOn⟩

/-- The overdetermined boundary system fails `Dynamics.IsSectorialSlowSystem`. -/
theorem not_isSectorialSlowSystem_incompBoundary :
    ¬ IsSectorialSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2)) (fun vp : (ℝ × ℝ) × ℝ ↦ vp.2)
        planarSlowProj planarSlowProj planarSlowIncl driftSlowLinearOp (fun _ ↦ 1) := fun hS ↦ by
  obtain ⟨w, hw⟩ := hS.surjective_fderiv_boundaryOp (mem_univ 0) 1
  simp only [fderiv_const_apply, zero_apply] at hw; exact zero_ne_one hw

/-- The overdetermined boundary system admits no invariant chart on any $\Omega(\mathbb{R}, r)$
with $r(0) > 0$. -/
theorem not_exists_invariantChart_incompBoundary :
    ¬ ∃ (r : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (g : ℝ × ℝ → ℝ), 0 < r 0 ∧
        IsInvariantEvolutionaryChartOn (ContinuousLinearMap.id ℝ (ℝ × ℝ))
          (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2)) (fun vp : (ℝ × ℝ) × ℝ ↦ vp.2)
          planarSlowProj planarSlowIncl (parameterSliceSet Set.univ r) Φ g := by
  rintro ⟨r, Φ, g, hr0, hC⟩
  have hbc := hC.boundaryOp_chartMap_eq_zero (half_mem_slice hr0); linarith

/-- **Sharpness 5 (Underdetermined Domain Embedding)**: $V = \mathbb{R}$, $W = \mathbb{R}^2$,
$j(v) = (v, 0)$, $\mathcal{F}(v, p) = (0, p)$ satisfies `Dynamics.IsDissipativeSlowSystem`. -/
theorem isDissipativeSlowSystem_underdeterminedDomain :
    IsDissipativeSlowSystem Set.univ planarSlowIncl (fun vp : ℝ × ℝ ↦ ((0 : ℝ), vp.2))
      (fun _ : ℝ × ℝ ↦ (0 : Fin 0 → ℝ)) (ContinuousLinearMap.id ℝ ℝ) planarSlowProj
      (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) (fun _ ↦ 1) :=
  isDissipativeSlowSystem_iff.mpr ⟨isOpen_univ, fun _ _ w hj _ ↦ congr_arg Prod.fst hj,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ ↦ hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) _, fun _ _ ↦ differentiableAt_const _,
    fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, zero_lt_one, normSeminorm ℝ (ℝ × ℝ), 1, 1,
      zero_lt_one, zero_lt_one, fun z ↦ by simp, fun z _ ↦ by simp, fun w _ _ hw _ ↦ by
        have hw0 : w = 0 := hw; simp [hw0]⟩⟩

/-- The underdetermined domain system is $C^m$-smooth everywhere for every $m \in \mathbb{N}$. -/
theorem isSmoothNearEquilSet_underdeterminedDomain (m : ℕ) :
    IsSmoothNearEquilSet Set.univ (ContinuousLinearMap.id ℝ ℝ) (fun vp : ℝ × ℝ ↦ ((0 : ℝ), vp.2))
      (fun _ : ℝ × ℝ ↦ (0 : Fin 0 → ℝ)) m :=
  (isSmoothNearEquilSet_iff ..).mpr ⟨Set.univ, isOpen_univ, subset_univ _,
    (contDiff_const.prodMk contDiff_snd).contDiffOn, contDiffOn_const⟩

/-- The underdetermined domain system fails `Dynamics.IsSectorialSlowSystem`. -/
theorem not_isSectorialSlowSystem_underdeterminedDomain :
    ¬ IsSectorialSlowSystem Set.univ planarSlowIncl (fun vp : ℝ × ℝ ↦ ((0 : ℝ), vp.2))
        (fun _ : ℝ × ℝ ↦ (0 : Fin 0 → ℝ)) (ContinuousLinearMap.id ℝ ℝ) planarSlowProj
        (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) (fun _ ↦ 1) := fun hS ↦ by
  obtain ⟨w, _, hw_res, _⟩ := hS.bordered_surjective (mem_univ 0) le_rfl (z := (0, 1)) rfl 0
  simp only [zero_smul, zero_apply, sub_zero] at hw_res
  exact zero_ne_one (congr_arg Prod.snd hw_res)

/-- The underdetermined domain system admits no invariant chart on any $\Omega(\mathbb{R}, r)$
with $r(0) > 0$. -/
theorem not_exists_invariantChart_underdeterminedDomain :
    ¬ ∃ (r : ℝ → ℝ) (Φ : ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ), 0 < r 0 ∧
        IsInvariantEvolutionaryChartOn planarSlowIncl (fun vp : ℝ × ℝ ↦ ((0 : ℝ), vp.2))
          (fun _ : ℝ × ℝ ↦ (0 : Fin 0 → ℝ)) (ContinuousLinearMap.id ℝ ℝ)
          (ContinuousLinearMap.id ℝ ℝ) (parameterSliceSet Set.univ r) Φ g := by
  rintro ⟨r, Φ, g, hr0, hC⟩
  have h2 := congr_arg Prod.snd (hC.tangency_eq (half_mem_slice hr0))
  simp only [planarSlowIncl_apply] at h2; linarith

end SharpnessCounterexamples

/-! ### Part 4: Six auxiliary predicate positive and negative witnesses -/

section AuxiliaryPredicateWitnesses

/-- Flat equilibrium chart map $\Phi_0(u, p) = (u, (0, 0))$ on $\mathbb{R} \times \mathbb{R}$. -/
def flatEquilChartMap (up : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (up.1, (0, 0))

/-- Definitional expansion of `Dynamics.flatEquilChartMap`. -/
lemma flatEquilChartMap_def : flatEquilChartMap = fun up ↦ (up.1, (0, 0)) := rfl

/-- Pointwise evaluation of `Dynamics.flatEquilChartMap` on pairs `(u, p)`. -/
@[simp, grind =]
lemma flatEquilChartMap_apply (u p : ℝ) : flatEquilChartMap (u, p) = (u, (0, 0)) := rfl

/-- **Auxiliary Witness 1**: $(\Phi_0, 0)$ fails chart invariance on the boundary-coupled system
over $\Omega(\mathbb{R}, 1)$ at $(1, 1/2)$. -/
theorem not_isInvariantEvolutionaryChartOn_flatEquilChart :
    ¬ IsInvariantEvolutionaryChartOn coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowEquilEmbed
        (parameterSliceSet Set.univ (fun _ ↦ 1)) flatEquilChartMap coupledSlowReducedField :=
  fun hC ↦ by
    have hbc := hC.boundaryOp_chartMap_eq_zero (u := 1) (p := 1 / 2)
      ⟨trivial, by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; norm_num⟩
    simp at hbc

/-- $(\Phi_0, 0)$ fails `Dynamics.HasSlowManifoldEmergence` on $\Omega(\mathbb{R}, 1)$. -/
theorem not_hasSlowManifoldEmergence_flatEquilChart :
    ¬ HasSlowManifoldEmergence Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
        coupledSlowLinearOp (fun _ ↦ 1) flatEquilChartMap coupledSlowReducedField (fun _ ↦ 1) :=
  fun hem ↦ not_isInvariantEvolutionaryChartOn_flatEquilChart
    (hasSlowManifoldEmergence_iff.mp hem).2.2.1

/-- $(\Phi_0, 0)$ fails `Dynamics.HasSlowManifoldResidualApprox` on $\Omega(\mathbb{R}, 1)$. -/
theorem not_hasSlowManifoldResidualApprox_flatEquilChart :
    ¬ HasSlowManifoldResidualApprox Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
        coupledSlowLinearOp (fun _ ↦ 1) flatEquilChartMap coupledSlowReducedField (fun _ ↦ 1) :=
  fun happ ↦ not_isInvariantEvolutionaryChartOn_flatEquilChart
    (hasSlowManifoldResidualApprox_iff.mp happ).2.2.1

/-- $(\Phi_0, 0)$ fails `Dynamics.IsSlowManifoldReductionChart` for every $m \in \mathbb{N}$. -/
theorem not_isSlowManifoldReductionChart_flatEquilChart (m : ℕ) :
    ¬ IsSlowManifoldReductionChart Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowSpectralProj coupledSlowEquilEmbed
        coupledSlowLinearOp (fun _ ↦ 1) m (fun _ ↦ 1) flatEquilChartMap
        coupledSlowReducedField :=
  fun h ↦ not_isInvariantEvolutionaryChartOn_flatEquilChart
    (isSlowManifoldReductionChart_iff.mp h).2.2.2.2.1

/-- Fast-relaxing curve $v_+(t) = (1, (1 + e^{-t}, 2 + e^{-t}))$ at parameter $p = 1$. -/
noncomputable def coupledSlowRelaxingTrajectory (t : ℝ) : ℝ × (ℝ × ℝ) :=
  (1, (1 + Real.exp (-t), 2 + Real.exp (-t)))

/-- Definitional expansion of `Dynamics.coupledSlowRelaxingTrajectory`. -/
lemma coupledSlowRelaxingTrajectory_def :
    coupledSlowRelaxingTrajectory = fun t ↦ (1, (1 + Real.exp (-t), 2 + Real.exp (-t))) := rfl

/-- Pointwise evaluation of `Dynamics.coupledSlowRelaxingTrajectory`. -/
@[simp, grind =]
lemma coupledSlowRelaxingTrajectory_apply (t : ℝ) :
    coupledSlowRelaxingTrajectory t = (1, (1 + Real.exp (-t), 2 + Real.exp (-t))) := rfl

/-- **Auxiliary Witness 2 (Positive)**: `coupledSlowRelaxingTrajectory` is an admissible
evolutionary trajectory of the boundary-coupled system on $[0, 1]$ at $p = 1$. -/
theorem isAdmissibleEvolutionaryTrajectory_coupledSlowRelaxing :
    IsAdmissibleEvolutionaryTrajectory coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowRelaxingTrajectory 1 0 1 := by
  refine isAdmissibleEvolutionaryTrajectory_iff.mpr
    ⟨(continuous_const.prodMk
        ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).prodMk
          (continuous_const.add (Real.continuous_exp.comp continuous_neg)))).continuousOn,
      fun _ _ ↦ by simp; ring, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have htot : HasDerivAt (fun s ↦ coupledSlowDomainEmbed (coupledSlowRelaxingTrajectory s))
      (0, -Real.exp (-t)) t := (hasDerivAt_const t (1 : ℝ)).prodMk (hexp.const_add 1)
  rw [show coupledSlowEvolutionOp (coupledSlowRelaxingTrajectory t, 1) = (0, -Real.exp (-t)) by
    ext <;> simp]; exact htot.hasDerivWithinAt

/-- **Auxiliary Witness 2 (Negative)**: the constant curve $v_-(t) = (1, (0, 0))$ violates
$\mathcal{B}(v_-(0), 1) = 0$. -/
theorem not_isAdmissibleEvolutionaryTrajectory_flatConst :
    ¬ IsAdmissibleEvolutionaryTrajectory coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp (fun _ ↦ (1, (0, 0))) 1 0 1 := fun hadm ↦ by
  have hbc := (isAdmissibleEvolutionaryTrajectory_iff.mp hadm).2.1 0 ⟨le_rfl, zero_le_one⟩
  simp at hbc

private lemma evolutionaryTangencyResidual_flatEquil (u p : ℝ) :
    evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
      flatEquilChartMap coupledSlowReducedField (u, p) = (0, 2 * p * u ^ 2) := by
  rw [evolutionaryTangencyResidual_apply, coupledSlowReducedField_apply, map_zero, map_zero]
  ext <;> simp

private lemma evolutionaryBoundaryResidual_flatEquil (u p : ℝ) :
    evolutionaryBoundaryResidual coupledSlowBoundaryOp flatEquilChartMap (u, p) = -(p * u ^ 2) := by
  simp

/-- **Auxiliary Witness 3 (Positive)**: $(\Phi_0, 0)$ is locally uniformly order-$1$
residual-accurate on $\Omega(\mathbb{R}, 1)$. -/
theorem isAsymptoticSlowChartApprox_flatEquilChart_one :
    IsAsymptoticSlowChartApprox Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowEquilEmbed
      flatEquilChartMap coupledSlowReducedField (parameterSliceSet Set.univ (fun _ ↦ 1)) 1 := by
  have hnb : ∀ u₀ : ℝ, {up : ℝ × ℝ | |up.1| < |u₀| + 1} ∈ 𝓝 (u₀, (0 : ℝ)) := fun u₀ ↦
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds (by dsimp; linarith)
  have hnb2 : ∀ u₀ : ℝ, {up : (ℝ × ℝ) × ℝ |
      |up.1.1| < |u₀| + 1 ∧ |up.1.2| < |u₀| + 1 ∧ |up.2| < 1} ∈ 𝓝 ((u₀, u₀), (0 : ℝ)) := fun u₀ ↦
    ((isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_fst)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))).mem_nhds
      ⟨by dsimp; linarith, by dsimp; linarith, by simp⟩
  refine isAsymptoticSlowChartApprox_iff.mpr ⟨(contDiff_fst.prodMk contDiff_const).contDiffOn,
    contDiffOn_const, fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩, fun u₀ _ ↦ ?_, fun u₀ _ ↦ ?_,
    fun u₀ _ ↦ ?_, fun u₀ _ ↦ ?_⟩
  · refine Asymptotics.IsBigO.of_bound (2 * (|u₀| + 1) ^ 2) ?_
    filter_upwards [hnb u₀] with ⟨u, p⟩ hlt; dsimp at hlt
    have hu : u ^ 2 ≤ (|u₀| + 1) ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, abs_nonneg u₀]
    rw [evolutionaryTangencyResidual_flatEquil, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _), pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      show |2 * p * u ^ 2| = 2 * u ^ 2 * |p| by
        rw [show 2 * p * u ^ 2 = (2 * u ^ 2) * p by ring, abs_mul, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg p)
  · refine Asymptotics.IsBigO.of_bound ((|u₀| + 1) ^ 2) ?_
    filter_upwards [hnb u₀] with ⟨u, p⟩ hlt; dsimp at hlt
    have hu : u ^ 2 ≤ (|u₀| + 1) ^ 2 := by nlinarith [sq_abs u, abs_nonneg u, abs_nonneg u₀]
    rw [evolutionaryBoundaryResidual_flatEquil, Real.norm_eq_abs, abs_neg, pow_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg u), mul_comm]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg p)
  · refine Asymptotics.IsBigO.of_bound (4 * (|u₀| + 1)) ?_
    filter_upwards [hnb2 u₀] with ⟨⟨u₁, u₂⟩, p⟩ ⟨hu₁, hu₂, hp⟩
    dsimp only at hu₁ hu₂ hp ⊢
    rw [evolutionaryTangencyResidual_flatEquil, evolutionaryTangencyResidual_flatEquil,
      Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _), Nat.sub_self, pow_zero, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_abs,
      show 2 * p * u₁ ^ 2 - 2 * p * u₂ ^ 2 = 2 * p * (u₁ + u₂) * (u₁ - u₂) by ring,
      abs_mul, abs_mul, abs_mul, abs_two]
    have hsum : |u₁ + u₂| ≤ 2 * (|u₀| + 1) := (abs_add_le u₁ u₂).trans (by linarith)
    have h1 : 2 * |p| * |u₁ + u₂| ≤ 4 * (|u₀| + 1) := by
      have : 2 * |p| ≤ 2 := by linarith
      nlinarith [abs_nonneg p, abs_nonneg (u₁ + u₂)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · refine Asymptotics.IsBigO.of_bound (2 * (|u₀| + 1)) ?_
    filter_upwards [hnb2 u₀] with ⟨⟨u₁, u₂⟩, p⟩ ⟨hu₁, hu₂, hp⟩
    dsimp only at hu₁ hu₂ hp ⊢
    rw [evolutionaryBoundaryResidual_flatEquil, evolutionaryBoundaryResidual_flatEquil,
      Nat.sub_self, pow_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_abs, show -(p * u₁ ^ 2) - -(p * u₂ ^ 2) = (-p) * (u₁ + u₂) * (u₁ - u₂) by ring,
      abs_mul, abs_mul, abs_neg]
    have hsum : |u₁ + u₂| ≤ 2 * (|u₀| + 1) := (abs_add_le u₁ u₂).trans (by linarith)
    have h1 : |p| * |u₁ + u₂| ≤ 2 * (|u₀| + 1) := by
      nlinarith [abs_nonneg p, abs_nonneg (u₁ + u₂)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- **Auxiliary Witness 3 (Negative)**: $(\Phi_0, 0)$ fails locally uniform order-$2$ residual
accuracy on $\Omega(\mathbb{R}, 1)$ at $u_0 = 1$. -/
theorem not_isAsymptoticSlowChartApprox_flatEquilChart_two :
    ¬ IsAsymptoticSlowChartApprox Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp coupledSlowAmpGauge coupledSlowEquilEmbed
        flatEquilChartMap coupledSlowReducedField (parameterSliceSet Set.univ (fun _ ↦ 1)) 2 := by
  intro happ
  obtain ⟨M, hM⟩ := (happ.isBigO_boundaryResidual_nhds_zero (u := 1) trivial).bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hM
  refine not_linear_le_mul_sq_on_pos hδ (le_max_right M 0) le_rfl fun p hp hlt ↦ ?_
  have hle := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; exact hlt)
  rw [evolutionaryBoundaryResidual_flatEquil, one_pow, mul_one, Real.norm_eq_abs, abs_neg,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (pow_pos hp 2)] at hle
  rw [one_mul]; exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg p))

/-- **Auxiliary Witness 4 (Positive)**: the curved chart and flat chart satisfy open-collar
uniform order-$1$ residual-to-error transfer over $r = r_{\mathrm{app}} = 1$. -/
theorem hasUniformResidualErrorTransfer_coupledSlow_flatEquil_one :
    HasUniformResidualErrorTransfer Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
      coupledSlowBoundaryOp coupledSlowChartMap coupledSlowReducedField flatEquilChartMap
      coupledSlowReducedField (fun _ ↦ 1) (fun _ ↦ 1) 1 :=
  ((hasSlowManifoldResidualApprox_iff.mp hasSlowManifoldResidualApprox_coupledSlow).2.2.2 1 le_rfl
    flatEquilChartMap coupledSlowReducedField (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) continuousOn_const
    isAsymptoticSlowChartApprox_flatEquilChart_one).2.2

/-- **Auxiliary Witness 4 (Negative)**: reversing the curved chart and flat chart fails open-collar
uniform order-$2$ residual-to-error transfer over $r = r_{\mathrm{app}} = 1$. -/
theorem not_hasUniformResidualErrorTransfer_flatEquil_coupledSlow_two :
    ¬ HasUniformResidualErrorTransfer Set.univ coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowBoundaryOp flatEquilChartMap coupledSlowReducedField coupledSlowChartMap
        coupledSlowReducedField (fun _ ↦ 1) (fun _ ↦ 1) 2 := by
  intro htr; have hv := isInvariantEvolutionaryChartOn_coupledSlow Set.univ
  have hres0 : ∀ u ∈ (Set.univ : Set ℝ), ∀ p : ℝ, ‖p‖ < 1 →
      ‖evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
          coupledSlowChartMap coupledSlowReducedField (u, p)‖ ≤ 0 * ‖p‖ ^ 2 ∧
        ‖evolutionaryBoundaryResidual coupledSlowBoundaryOp coupledSlowChartMap (u, p)‖ ≤
          0 * ‖p‖ ^ 2 := fun u _ p _ ↦ by
    have hR0 : evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
        coupledSlowChartMap coupledSlowReducedField (u, p) = 0 := by
      rw [evolutionaryTangencyResidual_apply, hv.tangency_eq (mem_univ (u, p)), sub_self]
    refine ⟨by simp [hR0], ?_⟩
    rw [evolutionaryBoundaryResidual_apply, hv.boundaryOp_chartMap_eq_zero (mem_univ (u, p)),
      norm_zero, zero_mul]
  obtain ⟨ρ', Cerr, hρ', _, hCerr, herr⟩ := htr {(1 : ℝ)} Set.univ 1 0 isCompact_singleton
    isOpen_univ (subset_univ _) (subset_univ _) zero_lt_one le_rfl (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    hres0
  refine not_linear_le_mul_sq_on_pos hρ' hCerr (by norm_num : (1 : ℝ) ≤ 2) fun p hp hlt ↦ ?_
  have hbd := (herr 1 (mem_singleton 1) p (by rw [Real.norm_eq_abs, abs_of_pos hp]; exact hlt)).1
  have hn : ‖coupledSlowChartMap (1, p) - flatEquilChartMap (1, p)‖ = 2 * p := by
    rw [show coupledSlowChartMap (1, p) - flatEquilChartMap (1, p) = (0, (p, 2 * p)) by
        ext <;> simp,
      Prod.norm_mk, Prod.norm_mk, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_pos (by positivity : 0 < 2 * p), max_eq_right (by linarith : p ≤ 2 * p),
      max_eq_right (by positivity)]
  rwa [hn, Real.norm_eq_abs, abs_of_pos hp] at hbd

/-- First-order fast-fiber homological correction $\Phi'_1(u, p) = (0, (p u^2, 2 p u^2))$. -/
def firstOrderCoupledCorrMap (up : ℝ × ℝ) : ℝ × (ℝ × ℝ) :=
  (0, (up.2 * up.1 ^ 2, 2 * up.2 * up.1 ^ 2))

/-- Definitional expansion of `Dynamics.firstOrderCoupledCorrMap`. -/
lemma firstOrderCoupledCorrMap_def :
    firstOrderCoupledCorrMap = fun up ↦ (0, (up.2 * up.1 ^ 2, 2 * up.2 * up.1 ^ 2)) := rfl

/-- Pointwise evaluation of `Dynamics.firstOrderCoupledCorrMap` on pairs `(u, p)`. -/
@[simp, grind =]
lemma firstOrderCoupledCorrMap_apply (u p : ℝ) :
    firstOrderCoupledCorrMap (u, p) = (0, (p * u ^ 2, 2 * p * u ^ 2)) := rfl

/-- **Auxiliary Witness 5 (Positive)**: `firstOrderCoupledCorrMap` with zero slow update solves the
evolutionary homological equation driven by the flat-chart residuals at every $(u, p)$. -/
theorem solvesEvolutionaryHomologicalEq_firstOrderCoupled (u p : ℝ) :
    SolvesEvolutionaryHomologicalEq coupledSlowDomainEmbed coupledSlowBoundaryOp
      coupledSlowAmpGauge coupledSlowEquilEmbed coupledSlowLinearOp firstOrderCoupledCorrMap
      coupledSlowReducedField
      (evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
        flatEquilChartMap coupledSlowReducedField)
      (fun up ↦ -evolutionaryBoundaryResidual coupledSlowBoundaryOp flatEquilChartMap up)
      (u, p) := by
  refine (solvesEvolutionaryHomologicalEq_iff ..).mpr ⟨rfl, ?_, by
    rw [evolutionaryHomologicalOp_apply, evolutionaryTangencyResidual_flatEquil]; ext <;> simp⟩
  dsimp only
  have hB : HasFDerivAt (fun v : ℝ × (ℝ × ℝ) ↦ coupledSlowBoundaryOp (v, 0))
      (((snd ℝ ℝ ℝ) - (fst ℝ ℝ ℝ)).comp (snd ℝ ℝ (ℝ × ℝ))) (coupledSlowEquilEmbed u) := by
    rw [show (fun v : ℝ × (ℝ × ℝ) ↦ coupledSlowBoundaryOp (v, 0)) =
        (((snd ℝ ℝ ℝ) - (fst ℝ ℝ ℝ)).comp (snd ℝ ℝ (ℝ × ℝ))) by ext ⟨_, _, _⟩; simp]
    exact ContinuousLinearMap.hasFDerivAt _
  rw [hB.fderiv, evolutionaryBoundaryResidual_flatEquil]; simp; ring

/-- **Auxiliary Witness 5 (Negative)**: the zero correction $(0, 0)$ fails
`PaperLib.Dynamics.SolvesEvolutionaryHomologicalEq` at $(1, 1)$. -/
theorem not_solvesEvolutionaryHomologicalEq_zero_coupledSlow :
    ¬ SolvesEvolutionaryHomologicalEq coupledSlowDomainEmbed coupledSlowBoundaryOp
        coupledSlowAmpGauge coupledSlowEquilEmbed coupledSlowLinearOp (fun _ ↦ 0) (fun _ ↦ 0)
        (evolutionaryTangencyResidual coupledSlowDomainEmbed coupledSlowEvolutionOp
          flatEquilChartMap coupledSlowReducedField)
        (fun up ↦ -evolutionaryBoundaryResidual coupledSlowBoundaryOp flatEquilChartMap up)
        (1, 1) := fun hsol ↦ by
  have hbc := hsol.fderiv_boundaryOp_eq; simp at hbc

/-- Tilted amplitude gauge $\Pi_V(u, y) = u + y$ on $\mathbb{R} \times \mathbb{R}$. -/
def tiltedGaugeAmpGauge : ℝ × ℝ →L[ℝ] ℝ := fst ℝ ℝ ℝ + snd ℝ ℝ ℝ

/-- Definitional expansion of `Dynamics.tiltedGaugeAmpGauge`. -/
lemma tiltedGaugeAmpGauge_def : tiltedGaugeAmpGauge = fst ℝ ℝ ℝ + snd ℝ ℝ ℝ := rfl

/-- Pointwise evaluation of `Dynamics.tiltedGaugeAmpGauge`. -/
@[simp, grind =]
lemma tiltedGaugeAmpGauge_apply (v : ℝ × ℝ) : tiltedGaugeAmpGauge v = v.1 + v.2 := rfl

/-- **Auxiliary Witness 6**: equipping $\mathcal{F}((u, y), p) = (0, -y)$ with the tilted
amplitude gauge $\Pi_V(u, y) = u + y$ and spectral projection $\Pi_W(u, y) = u$ yields a genuine
`Dynamics.IsSectorialSlowSystem`. -/
theorem isSectorialSlowSystem_tiltedGauge :
    IsSectorialSlowSystem Set.univ (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (fun vp : (ℝ × ℝ) × ℝ ↦ ((0 : ℝ), -vp.1.2)) (fun _ : (ℝ × ℝ) × ℝ ↦ (0 : Fin 0 → ℝ))
      tiltedGaugeAmpGauge planarSlowProj planarSlowIncl driftSlowLinearOp (fun _ ↦ 1) :=
  let hD := isSectorialSlowSystem_iff.mp isSectorialSlowSystem_driftSlow
  isSectorialSlowSystem_iff.mpr ⟨isDissipative_negSnd (fun u ↦ add_zero u) (fun _ ↦ rfl),
    hD.2.1, hD.2.2.1, ⟨tiltedGaugeAmpGauge, ContinuousLinearMap.ext fun _ ↦ rfl⟩, hD.2.2.2.2⟩

/-- The tilted fast vector $w = (1, -1)$ lies in $\ker(\Pi_V)$ for `tiltedGaugeAmpGauge`. -/
theorem tiltedGaugeAmpGauge_fastVec_eq_zero : tiltedGaugeAmpGauge (1, -1) = 0 := by simp

/-- $\ker(\Pi_V)$ is not $L_0$-invariant under the tilted amplitude gauge:
$\Pi_V(L_0(1, -1)) = 1 \ne 0$. -/
theorem tiltedGaugeAmpGauge_linearOp_fastVec_ne_zero :
    tiltedGaugeAmpGauge (driftSlowLinearOp 0 (1, -1)) ≠ 0 := by simp

end AuxiliaryPredicateWitnesses

end Dynamics
