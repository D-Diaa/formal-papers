module

public import PaperLib.Analysis.ODE.RiemannianContraction.Distance
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Geodesic Distance Decay under Riemannian Contraction

This module proves the fundamental Riemannian contraction theorem: differential contraction
`PaperLib.Matrix.riemannianContractOp M (F t) x ≤ -(β • M x)` implies exponential decay of the
geodesic distance `PaperLib.Matrix.riemannianDist M` along ODE trajectories, both for globally
Lipschitz nonautonomous flows and for arbitrary `C¹`-in-space ODE solutions via `ContDiffBump`
spatial cutoffs.

1. **Continuous Dini-barrier principle (`PaperLib.ODE.le_of_forall_Ico_exists_le`)**:
   upgrades a uniform forward-step exponential bound on `[a, b)` to a global exponential bound on
   `[a, b]`.
2. **Variational geodesic decay for globally Lipschitz flows
   (`PaperLib.ODE.riemannianDist_nonautFlow_le`)**:
   differentiates the `ε`-regularized energy functional along the pushed-forward curve
   `s ↦ nonautFlow F t₀ t₁ t₀ (γ s) τ` via dominated convergence and parametric integration.
3. **Local `ContDiffBump` cut-off theorem without global Lipschitz assumptions
   (`PaperLib.ODE.riemannianDist_sol_le`)**:
   controls near-minimal geodesic curves via the uniform lower bound of `M`, cuts off `F` outside a
   compact ball containing the local flow sheet, and patches local decay via the Dini-barrier lemma.
4. **Autonomous contraction metric corollaries and `Fin 2` sharpness**:
   `PaperLib.ODE.riemannianDist_sol_le_of_isContractionMetric`,
   `PaperLib.ODE.norm_sub_le_of_isContractionMetric`, and
   `PaperLib.ODE.riemannianDist_id_not_contracting_fin_two`.

## Main declarations

- `PaperLib.ODE.le_of_forall_Ico_exists_le`: scalar continuous Dini-barrier lemma on `[a, b]`.
- `PaperLib.ODE.riemannianDist_nonautFlow_le`: exponential geodesic decay for globally Lipschitz
  flows.
- `PaperLib.ODE.riemannianDist_sol_le`: exponential geodesic decay for arbitrary `C¹`-in-space ODE
  solutions without global Lipschitz assumptions.
- `PaperLib.ODE.riemannianDist_sol_le_of_isContractionMetric`,
  `PaperLib.ODE.norm_sub_le_of_isContractionMetric`:
  autonomous `PaperLib.ODE.IsContractionMetric` decay specializations.
- `PaperLib.ODE.riemannianDist_id_not_contracting_fin_two`:
  negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval MatrixOrder RealInnerProductSpace

namespace PaperLib.ODE

open _root_.ODE

section GeodesicDecay

open _root_.Matrix PaperLib.Matrix

/-- **Continuous Dini-barrier lemma on `[a, b]`**: if `w` is continuous on `[a, b]` and for every
`t ∈ [a, b)` there exists `h₀ > 0` such that `w (t + h) ≤ w t * exp (K * h)` for all
`h ∈ (0, h₀)` with `t + h ≤ b`, then `w t ≤ w a * exp (K * (t - a))` for all `t ∈ [a, b]`. -/
theorem le_of_forall_Ico_exists_le {w : ℝ → ℝ} {a b K : ℝ}
    (hw : ContinuousOn w (Icc a b))
    (hstep : ∀ t ∈ Ico a b, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, t + h ≤ b →
      w (t + h) ≤ w t * Real.exp (K * h))
    {t : ℝ} (ht : t ∈ Icc a b) :
    w t ≤ w a * Real.exp (K * (t - a)) := by
  have hε : ∀ ε > 0, w t ≤ w a * Real.exp (K * (t - a)) + ε * Real.exp (K * (t - a)) := by
    intro ε hε
    let u : ℝ → ℝ := fun s ↦ w s * Real.exp (-K * (s - a)) - (w a + ε)
    have hu_cont : ContinuousOn u (Icc a b) :=
      (hw.mul (Continuous.continuousOn (by fun_prop))).sub continuousOn_const
    let S : Set ℝ := {s ∈ Icc a b | 0 < u s}
    by_contra hnot
    have hut_pos : 0 < u t := by
      have hexp : 0 < Real.exp (-K * (t - a)) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_right (lt_of_not_ge hnot) hexp
      have hinv : Real.exp (K * (t - a)) * Real.exp (-K * (t - a)) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have heq1 : (w a * Real.exp (K * (t - a)) + ε * Real.exp (K * (t - a))) *
          Real.exp (-K * (t - a)) = w a + ε := by
        calc (w a * Real.exp (K * (t - a)) + ε * Real.exp (K * (t - a))) *
              Real.exp (-K * (t - a))
            = (w a + ε) * (Real.exp (K * (t - a)) * Real.exp (-K * (t - a))) := by ring
          _ = w a + ε := by rw [hinv, mul_one]
      dsimp [u]
      linarith
    have hSne : S.Nonempty := ⟨t, ht, hut_pos⟩
    have hSbdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_ge : a ≤ s₀ := le_csInf hSne fun _ hs ↦ hs.1.1
    have hs₀_le_t : s₀ ≤ t := csInf_le hSbdd ⟨ht, hut_pos⟩
    have hs₀_mem : s₀ ∈ Icc a b := ⟨hs₀_ge, hs₀_le_t.trans ht.2⟩
    have hu_le_zero : u s₀ ≤ 0 := by
      rcases eq_or_lt_of_le hs₀_ge with h_eq | hs₀_gt
      · rw [← h_eq]; simp [u, hε.le]
      · have hzero : ∀ s ∈ Ico a s₀, u s ≤ 0 := fun s hs ↦ by
          by_contra hpos
          exact absurd (csInf_le hSbdd ⟨⟨hs.1, hs.2.le.trans hs₀_mem.2⟩, not_le.mp hpos⟩)
            (not_le_of_gt hs.2)
        have hcont : ContinuousWithinAt u (Ico a s₀) s₀ :=
          (hu_cont s₀ hs₀_mem).mono fun s hs ↦ ⟨hs.1, hs.2.le.trans hs₀_mem.2⟩
        have hne : (𝓝[Ico a s₀] s₀).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT hs₀_gt]; infer_instance
        exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall hzero)
    have hs₀_lt_b : s₀ < b := by
      refine lt_of_le_of_ne hs₀_mem.2 fun heq ↦ ?_
      have hb_le : b ≤ t := heq ▸ hs₀_le_t
      have htb : t = b := le_antisymm ht.2 hb_le
      rw [htb] at hut_pos
      rw [heq] at hu_le_zero
      linarith
    obtain ⟨h₀, hh₀_pos, hh₀⟩ := hstep s₀ ⟨hs₀_ge, hs₀_lt_b⟩
    have hlt_min : s₀ < min (s₀ + h₀) b := lt_min (by linarith) hs₀_lt_b
    obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := exists_lt_of_csInf_lt hSne hlt_min
    have hs₁_gt : s₀ < s₁ := by
      refine lt_of_le_of_ne (csInf_le hSbdd hs₁_mem) fun heq ↦ ?_
      have hpos : 0 < u s₀ := heq ▸ hs₁_mem.2
      linarith
    let h : ℝ := s₁ - s₀
    have hh_mem : h ∈ Ioo 0 h₀ := ⟨sub_pos.mpr hs₁_gt, by linarith [lt_min_iff.mp hs₁_lt]⟩
    have hh_le_b : s₀ + h ≤ b := by
      have : s₀ + h = s₁ := by dsimp [h]; ring
      rw [this]
      exact hs₁_mem.1.2
    have hstep_s₁ := hh₀ h hh_mem hh_le_b
    rw [show s₀ + h = s₁ by dsimp [h]; ring] at hstep_s₁
    have hu_s₁ : u s₁ ≤ u s₀ := by
      dsimp [u]
      have hexp_eq : Real.exp (K * h) * Real.exp (-K * (s₁ - a)) = Real.exp (-K * (s₀ - a)) := by
        rw [← Real.exp_add]; congr 1; dsimp [h]; ring
      have hmul := mul_le_mul_of_nonneg_right hstep_s₁ (Real.exp_pos (-K * (s₁ - a))).le
      rw [mul_assoc, hexp_eq] at hmul
      linarith
    linarith [hs₁_mem.2]
  have htend : Tendsto (fun ε : ℝ ↦ w a * Real.exp (K * (t - a)) + ε * Real.exp (K * (t - a)))
      (𝓝[>] 0) (𝓝 (w a * Real.exp (K * (t - a)))) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add (hid.mul_const (Real.exp (K * (t - a))))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
private lemma continuous_of_l2Op_contDiff {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM : ContDiff ℝ 1 M) : Continuous M := by
  have hcont_l2 : Continuous M := hM.continuous
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont_l2.continuousAt (x := x₀)) ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hd : ‖M x - M x₀‖ < ε := by simpa [dist_eq_norm] using h hx
  have he := Matrix.norm_apply_le_l2_opNorm (M x - M x₀) i j
  simpa [Real.dist_eq] using he.trans_lt hd

open scoped Matrix.Norms.L2Operator in
private noncomputable def toEuclideanCLM_clm :
    Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A
      map_add' := fun A B ↦ by
        ext v i
        simp [toEuclideanCLM_apply, toEuclideanLin, toLpLin_apply]
      map_smul' := fun c A ↦ by
        ext v i
        simp [toEuclideanCLM_apply, toEuclideanLin, toLpLin_apply] }
    1 fun A ↦ by simpa [one_mul] using (Matrix.l2_opNorm_toEuclideanCLM A).le

private lemma hasDerivAt_integral_Icc01 {E E' : ℝ → ℝ → ℝ} {t₁ t₂ τ : ℝ} (hτ : τ ∈ Ioo t₁ t₂)
    (hE_on : ContinuousOn (fun p : ℝ × ℝ ↦ E p.1 p.2) (Ioo t₁ t₂ ×ˢ Icc 0 1))
    (hE'_on : ContinuousOn (fun p : ℝ × ℝ ↦ E' p.1 p.2) (Ioo t₁ t₂ ×ˢ Icc 0 1))
    (hderiv : ∀ r ∈ Ioo t₁ t₂, ∀ s : ℝ, HasDerivAt (fun q ↦ E q s) (E' r s) r) :
    HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..1, E r s) (∫ s in (0 : ℝ)..1, E' τ s) τ := by
  have hfderiv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ E r p.2) p.1)
      (Ioo t₁ t₂ ×ˢ Icc 0 1) := by
    have hclm_eq : EqOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun r ↦ E r p.2) p.1)
        (fun p : ℝ × ℝ ↦ ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (E' p.1 p.2))
        (Ioo t₁ t₂ ×ˢ Icc 0 1) := fun p hp ↦ (hderiv p.1 hp.1 p.2).hasFDerivAt.fderiv
    refine ContinuousOn.congr ?_ hclm_eq
    have hsr : Continuous (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous
    exact hsr.comp_continuousOn hE'_on
  have hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℝ (fun r ↦ E r s) (Ioo t₁ t₂) :=
    fun s _ r hr ↦ (hderiv r hr s).differentiableAt.differentiableWithinAt
  have hfderiv_int := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (Ioo_mem_nhds hτ.1 hτ.2) isCompact_Icc measurableSet_Ioc
    (by simp [Real.volume_Ioc]) Ioc_subset_Icc_self hE_on hF_diff hfderiv_cont
  have hd := hfderiv_int.hasDerivAt
  have heq_int : (∫ s in (0 : ℝ)..1, E' τ s) =
      (∫ s in Ioc (0 : ℝ) 1, fderiv ℝ (fun r ↦ E r s) τ) (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hint_f : IntegrableOn (fun s ↦ fderiv ℝ (fun r ↦ E r s) τ) (Ioc (0 : ℝ) 1) volume :=
      (hfderiv_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨hτ, hs⟩).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [ContinuousLinearMap.integral_apply hint_f 1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [(hderiv τ hτ s).hasFDerivAt.fderiv]
    simp
  have heq_I : (fun r ↦ ∫ s in (0 : ℝ)..1, E r s) = fun r ↦ ∫ s in Ioc (0 : ℝ) 1, E r s := by
    ext r; exact intervalIntegral.integral_of_le zero_le_one
  simpa only [heq_I, ← heq_int] using hd

open scoped Matrix.Norms.L2Operator in
private lemma length_eps_bound
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (hM_smooth : ContDiff ℝ 1 M)
    (hMsymm : ∀ x, (M x).IsSymm) (hMcont : Continuous M)
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {a b t₁ t₂ β : ℝ}
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht₁₂ : t₁ ≤ t₂)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_iter1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2)
      (Icc a b ×ˢ univ))
    {γ : ℝ → EuclideanSpace ℝ ι} (φ w : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hφ_cont : Continuous (fun p : Icc a b × ℝ ↦ φ p.1 p.2))
    (hw_cont : Continuous (fun p : Icc a b × ℝ ↦ w p.1 p.2))
    (hφ_t₁ : ∀ s, φ t₁ s = γ s) (hw_t₁ : ∀ s, w t₁ s = deriv γ s)
    (hderiv_φ_t₂ : ∀ s, deriv (fun r ↦ φ t₂ r) s = w t₂ s)
    (η : ℝ → ℝ → ℝ) (hη_def : ∀ τ s, η τ s = ⟪w τ s, (M (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ)
    (hη_cont : Continuous (fun p : Icc a b × ℝ ↦ η p.1 p.2))
    (hη_nn : ∀ τ s, 0 ≤ η τ s)
    (hη_deriv : ∀ s : ℝ, ∀ τ ∈ Ioo t₁ t₂,
      HasDerivAt (fun r ↦ η r s)
        ⟪w τ s, (riemannianContractOp M (F τ) (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ τ)
    (hcon_traj : ∀ τ ∈ Icc t₁ t₂, ∀ s ∈ Icc (0 : ℝ) 1,
      riemannianContractOp M (F τ) (φ τ s) ≤ -(β • M (φ τ s)))
    {ε : ℝ} (hε : 0 < ε) :
    riemannianLength M (fun s ↦ φ t₂ s) ≤
      Real.exp (-(β / 2) * (t₂ - t₁)) * (riemannianLength M γ + ε) +
        (t₂ - t₁) * (|β| / 2) * ε *
          Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) := by
  let E : ℝ → ℝ → ℝ := fun τ s ↦ Real.sqrt (η τ s + ε ^ 2)
  let E' : ℝ → ℝ → ℝ := fun τ s ↦
    ⟪w τ s, (riemannianContractOp M (F τ) (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ / (2 * E τ s)
  let I : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..1, E τ s
  have hE_pos : ∀ τ s, ε ≤ E τ s := fun τ s ↦ by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hη_nn τ s))
  have hE_cont : Continuous (fun p : Icc a b × ℝ ↦ E p.1 p.2) :=
    (hη_cont.add continuous_const).sqrt
  have hE_deriv : ∀ τ ∈ Ioo t₁ t₂, ∀ s : ℝ, HasDerivAt (fun r ↦ E r s) (E' τ s) τ := fun τ hτ s ↦ by
    have hpos : η τ s + ε ^ 2 ≠ 0 := by linarith [hη_nn τ s, sq_pos_of_pos hε]
    exact ((hη_deriv s τ hτ).add_const (ε ^ 2)).sqrt hpos
  have hab : a ≤ b := ht₁.1.trans ht₁.2
  have hsub : Icc t₁ t₂ ⊆ Icc a b := fun q hq ↦ ⟨ht₁.1.trans hq.1, hq.2.trans ht₂.2⟩
  have hφ_on : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc t₁ t₂ ×ˢ Icc 0 1) := by
    have hcomp : Continuous (fun p : ℝ × ℝ ↦ φ (projIcc a b hab p.1) p.2) :=
      hφ_cont.comp ((continuous_projIcc (h := hab)).comp continuous_fst |>.prodMk continuous_snd)
    exact hcomp.continuousOn.mono (prod_mono_left hsub) |>.congr fun p hp ↦ by
      dsimp only
      rw [projIcc_of_mem hab (hsub hp.1)]
  have hw_on : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc t₁ t₂ ×ˢ Icc 0 1) := by
    have hcomp : Continuous (fun p : ℝ × ℝ ↦ w (projIcc a b hab p.1) p.2) :=
      hw_cont.comp ((continuous_projIcc (h := hab)).comp continuous_fst |>.prodMk continuous_snd)
    exact hcomp.continuousOn.mono (prod_mono_left hsub) |>.congr fun p hp ↦ by
      dsimp only
      rw [projIcc_of_mem hab (hsub hp.1)]
  have hE_on : ContinuousOn (fun p : ℝ × ℝ ↦ E p.1 p.2) (Icc t₁ t₂ ×ˢ Icc 0 1) := by
    have hcomp : Continuous (fun p : ℝ × ℝ ↦ E (projIcc a b hab p.1) p.2) :=
      hE_cont.comp ((continuous_projIcc (h := hab)).comp continuous_fst |>.prodMk continuous_snd)
    exact hcomp.continuousOn.mono (prod_mono_left hsub) |>.congr fun p hp ↦ by
      dsimp only
      rw [projIcc_of_mem hab (hsub hp.1)]
  have hE'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ E' p.1 p.2) (Ioo t₁ t₂ ×ˢ Icc 0 1) := by
    have hJw_on : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (F p.1) (φ p.1 p.2) (w p.1 p.2))
        (Icc t₁ t₂ ×ˢ Icc 0 1) :=
      (hF_iter1.comp (continuousOn_fst.prodMk hφ_on)
        fun p hp ↦ ⟨hsub hp.1, mem_univ _⟩).clm_apply hw_on
    have hMw_on : ContinuousOn (fun p : ℝ × ℝ ↦
        metricDirDeriv M (F p.1 (φ p.1 p.2)) (φ p.1 p.2)) (Icc t₁ t₂ ×ˢ Icc 0 1) := by
      have hDM : Continuous (fun z ↦ fderiv ℝ M z) := (contDiff_one_iff_fderiv.mp hM_smooth).2
      have hF_on : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 (φ p.1 p.2)) (Icc t₁ t₂ ×ˢ Icc 0 1) :=
        hF_cont.comp (continuousOn_fst.prodMk hφ_on) fun p hp ↦ ⟨hsub hp.1, mem_univ _⟩
      simp only [metricDirDeriv_def]
      exact (hDM.comp_continuousOn hφ_on).clm_apply hF_on
    have hM_on : ContinuousOn (fun p : ℝ × ℝ ↦ M (φ p.1 p.2)) (Icc t₁ t₂ ×ˢ Icc 0 1) :=
      hMcont.comp_continuousOn hφ_on
    have hheq : EqOn (fun p : ℝ × ℝ ↦
        ⟪w p.1 p.2, (riemannianContractOp M (F p.1) (φ p.1 p.2)).toEuclideanLin (w p.1 p.2)⟫_ℝ)
        (fun p : ℝ × ℝ ↦
          2 * ⟪w p.1 p.2, (M (φ p.1 p.2)).toEuclideanLin
              (fderiv ℝ (F p.1) (φ p.1 p.2) (w p.1 p.2))⟫_ℝ +
            ⟪w p.1 p.2, (metricDirDeriv M (F p.1 (φ p.1 p.2)) (φ p.1 p.2)).toEuclideanLin
              (w p.1 p.2)⟫_ℝ) (Icc t₁ t₂ ×ˢ Icc 0 1) := fun p _ ↦
      inner_riemannianContractOp_eq (hMsymm (φ p.1 p.2)) (F p.1) (w p.1 p.2)
    have hnum_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        ⟪w p.1 p.2, (riemannianContractOp M (F p.1) (φ p.1 p.2)).toEuclideanLin (w p.1 p.2)⟫_ℝ)
        (Icc t₁ t₂ ×ˢ Icc 0 1) := by
      refine ContinuousOn.congr ?_ hheq
      have hA : ContinuousOn (fun p : ℝ × ℝ ↦
          (M (φ p.1 p.2)).toEuclideanLin (fderiv ℝ (F p.1) (φ p.1 p.2) (w p.1 p.2)))
          (Icc t₁ t₂ ×ˢ Icc 0 1) := by
        change ContinuousOn (fun p : ℝ × ℝ ↦
          toEuclideanCLM_clm (M (φ p.1 p.2)) (fderiv ℝ (F p.1) (φ p.1 p.2) (w p.1 p.2)))
          (Icc t₁ t₂ ×ˢ Icc 0 1)
        exact (toEuclideanCLM_clm.continuous.comp_continuousOn hM_on).clm_apply hJw_on
      have hB : ContinuousOn (fun p : ℝ × ℝ ↦
          (metricDirDeriv M (F p.1 (φ p.1 p.2)) (φ p.1 p.2)).toEuclideanLin (w p.1 p.2))
          (Icc t₁ t₂ ×ˢ Icc 0 1) := by
        change ContinuousOn (fun p : ℝ × ℝ ↦
          toEuclideanCLM_clm (metricDirDeriv M (F p.1 (φ p.1 p.2)) (φ p.1 p.2)) (w p.1 p.2))
          (Icc t₁ t₂ ×ˢ Icc 0 1)
        exact (toEuclideanCLM_clm.continuous.comp_continuousOn hMw_on).clm_apply hw_on
      exact (continuousOn_const.mul (hw_on.inner hA)).add (hw_on.inner hB)
    have hdiv_nz : ∀ p ∈ Ioo t₁ t₂ ×ˢ Icc (0 : ℝ) 1, 2 * E p.1 p.2 ≠ 0 := fun p _ ↦ by
      have := hE_pos p.1 p.2
      linarith
    exact (hnum_cont.mono (prod_mono_left Ioo_subset_Icc_self)).div
      (continuousOn_const.mul (hE_on.mono (prod_mono_left Ioo_subset_Icc_self))) hdiv_nz
  have hI_cont : ContinuousOn I (Icc t₁ t₂) := by
    let E_proj : ℝ → ℝ → ℝ := fun τ s ↦ E (projIcc a b hab τ) s
    have hE_proj_cont : Continuous (uncurry E_proj) :=
      hE_cont.comp ((continuous_projIcc (h := hab)).comp continuous_fst |>.prodMk continuous_snd)
    have hint_cont : Continuous (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..1, E_proj τ s) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hE_proj_cont 0 1
    refine hint_cont.continuousOn.congr fun τ hτ ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [E_proj]
    rw [projIcc_of_mem hab (hsub hτ)]
  have hI_deriv : ∀ τ ∈ Ioo t₁ t₂, HasDerivAt I (∫ s in (0 : ℝ)..1, E' τ s) τ := fun τ hτ ↦
    hasDerivAt_integral_Icc01 hτ (hE_on.mono (prod_mono_left Ioo_subset_Icc_self)) hE'_cont hE_deriv
  have hE'_le : ∀ τ ∈ Ioo t₁ t₂, ∀ s ∈ Icc (0 : ℝ) 1,
      E' τ s ≤ -(β / 2) * E τ s + (|β| / 2) * ε := by
    intro τ hτ s hs
    have hcon_pt := (le_iff_forall_inner_toEuclideanLin_le
      (isHermitian_iff_isSymm.mpr (isSymm_riemannianContractOp hMsymm _ _))
      (isHermitian_iff_isSymm.mpr (((hMsymm (φ τ s)).smul β).neg))).mp
      (hcon_traj τ (Ioo_subset_Icc_self hτ) s hs) (w τ s)
    rw [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, inner_neg_right,
      inner_smul_right] at hcon_pt
    have hE_gt0 : 0 < E τ s := lt_of_lt_of_le hε (hE_pos τ s)
    have hE_sq : E τ s ^ 2 = η τ s + ε ^ 2 := Real.sq_sqrt (by linarith [hη_nn τ s, sq_nonneg ε])
    have hnum : ⟪w τ s, (riemannianContractOp M (F τ) (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ ≤
        -β * (E τ s ^ 2) + |β| * ε ^ 2 := by
      have h1 : -β * η τ s = -β * (E τ s ^ 2) + β * ε ^ 2 := by rw [hE_sq]; ring
      have h2 : β * ε ^ 2 ≤ |β| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg ε)
      rw [hη_def] at h1
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * E τ s)
    have hle_eps : (|β| * ε ^ 2) / (2 * E τ s) ≤ (|β| / 2) * ε := by
      have h1 : (|β| * ε ^ 2) / (2 * E τ s) ≤ (|β| * ε ^ 2) / (2 * ε) := by
        gcongr
        exact hE_pos τ s
      refine h1.trans_eq ?_
      field_simp
    calc E' τ s ≤ (-β * E τ s ^ 2 + |β| * ε ^ 2) / (2 * E τ s) := hdiv
      _ = -(β / 2) * E τ s + (|β| * ε ^ 2) / (2 * E τ s) := by field_simp
      _ ≤ -(β / 2) * E τ s + (|β| / 2) * ε := by linarith
  let Z : ℝ → ℝ := fun τ ↦ I τ * Real.exp ((β / 2) * (τ - t₁))
  have hZ_cont : ContinuousOn Z (Icc t₁ t₂) :=
    hI_cont.mul (Continuous.continuousOn (by fun_prop))
  have hZ_diff : DifferentiableOn ℝ Z (Ioo t₁ t₂) := fun τ hτ ↦
    ((hI_deriv τ hτ).differentiableAt.mul (by fun_prop)).differentiableWithinAt
  have hZ_deriv_le : ∀ τ ∈ Ioo t₁ t₂,
      deriv Z τ ≤ (|β| / 2) * ε * Real.exp (max (β / 2) 0 * (t₂ - t₁)) := by
    intro τ hτ
    have hexp_d : HasDerivAt (fun r ↦ Real.exp ((β / 2) * (r - t₁)))
        ((β / 2) * Real.exp ((β / 2) * (τ - t₁))) τ := by
      have hlin : HasDerivAt (fun r ↦ (β / 2) * (r - t₁)) (β / 2) τ := by
        simpa using ((hasDerivAt_id' τ).sub_const t₁).const_mul (β / 2)
      simpa [mul_comm] using hlin.exp
    have hZd : HasDerivAt (fun r ↦ I r * Real.exp ((β / 2) * (r - t₁)))
        ((∫ s in (0 : ℝ)..1, E' τ s) * Real.exp ((β / 2) * (τ - t₁)) +
          I τ * ((β / 2) * Real.exp ((β / 2) * (τ - t₁)))) τ :=
      (hI_deriv τ hτ).mul hexp_d
    change deriv (fun r ↦ I r * Real.exp ((β / 2) * (r - t₁))) τ ≤ _
    rw [hZd.deriv]
    have hEc : ContinuousOn (E τ) (Icc 0 1) :=
      hE_on.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨Ioo_subset_Icc_self hτ, hs⟩
    have hI'_le : (∫ s in (0 : ℝ)..1, E' τ s) ≤ -(β / 2) * I τ + (|β| / 2) * ε := by
      have hint1 : IntervalIntegrable (E' τ) volume 0 1 :=
        (hE'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs ↦ ⟨hτ, hs⟩).intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun s ↦ -(β / 2) * E τ s + (|β| / 2) * ε) volume 0 1 :=
        ((hEc.const_mul _).add continuousOn_const).intervalIntegrable_of_Icc zero_le_one
      have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 (hE'_le τ hτ)
      simpa only [I, intervalIntegral.integral_add
        ((hEc.const_mul _).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
        using hmono
    have hexp_pos : 0 ≤ Real.exp ((β / 2) * (τ - t₁)) := (Real.exp_pos _).le
    have hexp_max : Real.exp ((β / 2) * (τ - t₁)) ≤ Real.exp (max (β / 2) 0 * (t₂ - t₁)) := by
      refine Real.exp_le_exp.mpr ?_
      have hτ1 : 0 ≤ τ - t₁ := sub_nonneg.mpr hτ.1.le
      calc (β / 2) * (τ - t₁) ≤ max (β / 2) 0 * (τ - t₁) :=
            mul_le_mul_of_nonneg_right (le_max_left _ 0) hτ1
        _ ≤ max (β / 2) 0 * (t₂ - t₁) :=
            mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (le_max_right _ 0)
    calc (∫ s in (0 : ℝ)..1, E' τ s) * Real.exp ((β / 2) * (τ - t₁)) +
            I τ * ((β / 2) * Real.exp ((β / 2) * (τ - t₁)))
        = ((∫ s in (0 : ℝ)..1, E' τ s) + (β / 2) * I τ) * Real.exp ((β / 2) * (τ - t₁)) := by ring
      _ ≤ ((|β| / 2) * ε) * Real.exp ((β / 2) * (τ - t₁)) :=
          mul_le_mul_of_nonneg_right (by linarith) hexp_pos
      _ ≤ (|β| / 2) * ε * Real.exp (max (β / 2) 0 * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left hexp_max (by positivity)
  have hmvt := (convex_Icc t₁ t₂).image_sub_le_mul_sub_of_deriv_le hZ_cont
    (by simpa only [interior_Icc] using hZ_diff)
    (by simpa only [interior_Icc] using hZ_deriv_le)
    t₁ (left_mem_Icc.mpr ht₁₂) t₂ (right_mem_Icc.mpr ht₁₂) ht₁₂
  have hZ_t₁ : Z t₁ = I t₁ := by simp [Z]
  have hI_t₂_le : I t₂ ≤ Real.exp (-(β / 2) * (t₂ - t₁)) * I t₁ +
      (t₂ - t₁) * (|β| / 2) * ε *
        Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [hmvt, hZ_t₁] :
        Z t₂ ≤ I t₁ + (|β| / 2) * ε * Real.exp (max (β / 2) 0 * (t₂ - t₁)) * (t₂ - t₁))
      (Real.exp_pos (-(β / 2) * (t₂ - t₁))).le
    have hexp1 : Real.exp ((β / 2) * (t₂ - t₁)) * Real.exp (-(β / 2) * (t₂ - t₁)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hexp2 : Real.exp (max (β / 2) 0 * (t₂ - t₁)) * Real.exp (-(β / 2) * (t₂ - t₁)) =
        Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [Z] at hmul
    rw [mul_assoc, hexp1, mul_one] at hmul
    calc I t₂ ≤ (I t₁ + (|β| / 2) * ε * Real.exp (max (β / 2) 0 * (t₂ - t₁)) * (t₂ - t₁)) *
            Real.exp (-(β / 2) * (t₂ - t₁)) := hmul
      _ = Real.exp (-(β / 2) * (t₂ - t₁)) * I t₁ + (t₂ - t₁) * (|β| / 2) * ε *
            (Real.exp (max (β / 2) 0 * (t₂ - t₁)) * Real.exp (-(β / 2) * (t₂ - t₁))) := by ring
      _ = _ := by rw [hexp2]
  have hlen_t₂_le : riemannianLength M (fun s ↦ φ t₂ s) ≤ I t₂ := by
    rw [riemannianLength_def]
    have hcont_w : Continuous (fun s ↦ weightedNorm (M (φ t₂ s)) (deriv (fun r ↦ φ t₂ r) s)) := by
      have heq : (fun s ↦ weightedNorm (M (φ t₂ s)) (deriv (fun r ↦ φ t₂ r) s)) =
          fun s ↦ Real.sqrt (η t₂ s) := funext fun s ↦ by
        rw [weightedNorm_def, hderiv_φ_t₂ s, hη_def]
      rw [heq]
      have h1 : Continuous (fun s : ℝ ↦ η (⟨t₂, ht₂⟩ : Icc a b) s) :=
        hη_cont.comp (continuous_const.prodMk continuous_id)
      exact h1.sqrt
    have hint2 : IntervalIntegrable (E t₂) volume 0 1 := by
      have h1 : Continuous (fun s : ℝ ↦ E (⟨t₂, ht₂⟩ : Icc a b) s) :=
        hE_cont.comp (continuous_const.prodMk continuous_id)
      exact h1.intervalIntegrable 0 1
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_w.intervalIntegrable 0 1) hint2 fun s _ ↦ ?_
    rw [weightedNorm_def, hderiv_φ_t₂ s, ← hη_def]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hI_t₁_le : I t₁ ≤ riemannianLength M γ + ε := by
    have hint1 : IntervalIntegrable (E t₁) volume 0 1 := by
      have h1 : Continuous (fun s : ℝ ↦ E (⟨t₁, ht₁⟩ : Icc a b) s) :=
        hE_cont.comp (continuous_const.prodMk continuous_id)
      exact h1.intervalIntegrable 0 1
    have hcont_γ : Continuous (fun s ↦ weightedNorm (M (γ s)) (deriv γ s)) := by
      have heq : (fun s ↦ weightedNorm (M (γ s)) (deriv γ s)) = fun s ↦ Real.sqrt (η t₁ s) := by
        ext s
        rw [weightedNorm_def, hη_def, hφ_t₁, hw_t₁]
      rw [heq]
      have h1 : Continuous (fun s : ℝ ↦ η (⟨t₁, ht₁⟩ : Icc a b) s) :=
        hη_cont.comp (continuous_const.prodMk continuous_id)
      exact h1.sqrt
    have hint2 : IntervalIntegrable (fun s ↦ weightedNorm (M (γ s)) (deriv γ s) + ε) volume 0 1 :=
      (hcont_γ.intervalIntegrable 0 1).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s _ ↦ by
      have hsqrt_add :
          ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
        intro x y hx hy
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [Real.sq_sqrt (add_nonneg hx hy), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
        linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
      have heq_t₁ : η t₁ s = ⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ := by
        rw [hη_def, hφ_t₁, hw_t₁]
      dsimp [E]
      rw [heq_t₁]
      have hqnn : 0 ≤ ⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ := heq_t₁ ▸ hη_nn t₁ s
      calc Real.sqrt (⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ + ε ^ 2)
          ≤ Real.sqrt ⟪deriv γ s, (M (γ s)).toEuclideanLin (deriv γ s)⟫_ℝ + Real.sqrt (ε ^ 2) :=
            hsqrt_add _ _ hqnn (sq_nonneg ε)
        _ = weightedNorm (M (γ s)) (deriv γ s) + ε := by
            rw [weightedNorm_def, Real.sqrt_sq hε.le]
    simpa only [I, riemannianLength_def,
      intervalIntegral.integral_add (hcont_γ.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul] using hmono
  have hcomb : Real.exp (-(β / 2) * (t₂ - t₁)) * I t₁ +
      (t₂ - t₁) * (|β| / 2) * ε *
        Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) ≤
      Real.exp (-(β / 2) * (t₂ - t₁)) * (riemannianLength M γ + ε) +
        (t₂ - t₁) * (|β| / 2) * ε *
          Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) :=
    add_le_add
      (mul_le_mul_of_nonneg_left hI_t₁_le (Real.exp_pos (-(β / 2) * (t₂ - t₁))).le) le_rfl
  exact hlen_t₂_le.trans (hI_t₂_le.trans hcomb)

open scoped Matrix.Norms.L2Operator in
private lemma riemannianLength_nonautFlow_comp_le {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hM_smooth : ContDiff ℝ 1 M) (hMsymm : ∀ x, (M x).IsSymm)
    (hMnn : ∀ x, (0 : Matrix ι ι ℝ) ≤ M x) {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {a b K β t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (ht₁₂ : t₁ ≤ t₂)
    (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_smooth : ∀ τ ∈ Icc a b, ContDiff ℝ 1 (F τ))
    (hF_iter1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2)
      (Icc a b ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    {γ : ℝ → EuclideanSpace ℝ ι} (hγ : ContDiff ℝ 1 γ)
    (hcon_traj : ∀ τ ∈ Icc t₁ t₂, ∀ s ∈ Icc (0 : ℝ) 1,
      riemannianContractOp M (F τ) (nonautFlow F a b t₁ (γ s) τ) ≤
        -(β • M (nonautFlow F a b t₁ (γ s) τ))) :
    riemannianLength M (fun s ↦ nonautFlow F a b t₁ (γ s) t₂) ≤
      Real.exp (-(β / 2) * (t₂ - t₁)) * riemannianLength M γ := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | _
  · simp [nonautFlow_init F ht₁]
  have hMcont : Continuous M := continuous_of_l2Op_contDiff hM_smooth
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc a b ×ˢ univ) := by
    intro k hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
          fun p ↦ ContinuousMultilinearMap.uncurry0 ℝ (EuclideanSpace ℝ ι) (F p.1 p.2) := by
        ext p v
        simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_cont
    · have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
            (EuclideanSpace ℝ ι)).symm (fderiv ℝ (F p.1) p.2) := by
        ext p v
        simp [iteratedFDeriv_one_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_iter1
  have hflow_path : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦
      (⟨fun τ : Icc a b ↦ nonautFlow F a b t₁ x τ,
        (continuousOn_nonautFlow ht₁ hF_cont hF_lip x).comp_continuous continuous_subtype_val
          fun τ ↦ τ.2⟩ : C(Icc a b, EuclideanSpace ℝ ι))) := by
    simpa only [show ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 by rfl] using
      contDiff_nonautFlow_path (n := (0 : ℕ∞)) ht₁ hF_cont (fun τ hτ ↦ hF_smooth τ hτ)
        hF_iter hF_lip
  let Φ : EuclideanSpace ℝ ι → C(Icc a b, EuclideanSpace ℝ ι) := fun x ↦
    ⟨fun τ : Icc a b ↦ nonautFlow F a b t₁ x τ,
      (continuousOn_nonautFlow ht₁ hF_cont hF_lip x).comp_continuous continuous_subtype_val
        fun τ ↦ τ.2⟩
  have hΦ_fderiv : Continuous (fun x ↦ fderiv ℝ Φ x) := (contDiff_one_iff_fderiv.mp hflow_path).2
  let φ : ℝ → ℝ → EuclideanSpace ℝ ι := fun τ s ↦ nonautFlow F a b t₁ (γ s) τ
  let w : ℝ → ℝ → EuclideanSpace ℝ ι := fun τ s ↦
    fderiv ℝ (fun x ↦ nonautFlow F a b t₁ x τ) (γ s) (deriv γ s)
  have hw_eval : ∀ (τ : Icc a b) (x v : EuclideanSpace ℝ ι),
      fderiv ℝ (fun z ↦ nonautFlow F a b t₁ z (τ : ℝ)) x v = ((fderiv ℝ Φ x) v) τ := by
    intro τ x v
    have hcomp : (fun z ↦ nonautFlow F a b t₁ z (τ : ℝ)) =
        (ContinuousMap.evalCLM (R := ℝ) τ) ∘ Φ := rfl
    have hfd := (ContinuousMap.evalCLM (R := ℝ) τ).hasFDerivAt.comp x
      (hflow_path.differentiable (by simp) x).hasFDerivAt
    rw [hcomp, hfd.fderiv]
    rfl
  have hφ_deriv_s : ∀ τ ∈ Icc a b, ∀ s : ℝ,
      HasDerivAt (fun r ↦ φ τ r) (w τ s) s := fun τ hτ s ↦ by
    have hdiff_flow : ContDiff ℝ 1 (fun x ↦ nonautFlow F a b t₁ x τ) :=
      contDiff_nonautFlow (n := 0) ht₁ hτ (fun r hr ↦ hF_smooth r hr) hF_iter hF_lip
    have h1 := (hdiff_flow.differentiable (by simp) (γ s)).hasFDerivAt
    have h2 := (hγ.differentiable (by simp) s).hasDerivAt
    exact h1.comp_hasDerivAt s h2
  have hderiv_φ : ∀ τ ∈ Icc a b, ∀ s : ℝ, deriv (fun r ↦ φ τ r) s = w τ s :=
    fun τ hτ s ↦ (hφ_deriv_s τ hτ s).deriv
  have hw_cont : Continuous (fun p : Icc a b × ℝ ↦ w p.1 p.2) := by
    have heq : (fun p : Icc a b × ℝ ↦ w p.1 p.2) = fun p : Icc a b × ℝ ↦
        ((fderiv ℝ Φ (γ p.2)) (deriv γ p.2)) p.1 := by
      ext p i
      dsimp only [w]
      rw [hw_eval p.1 (γ p.2) (deriv γ p.2)]
    rw [heq]
    have hpath_val : Continuous (fun s ↦ fderiv ℝ Φ (γ s) (deriv γ s)) :=
      (hΦ_fderiv.comp hγ.continuous).clm_apply (contDiff_one_iff_deriv.mp hγ).2
    exact continuous_eval.comp ((hpath_val.comp continuous_snd).prodMk continuous_fst)
  have hφ_cont : Continuous (fun p : Icc a b × ℝ ↦ φ p.1 p.2) := by
    have heq : (fun p : Icc a b × ℝ ↦ φ p.1 p.2) = fun p : Icc a b × ℝ ↦ Φ (γ p.2) p.1 := rfl
    rw [heq]
    exact continuous_eval.comp (((hflow_path.continuous.comp hγ.continuous).comp
      continuous_snd).prodMk continuous_fst)
  have hw_deriv_τ : ∀ s : ℝ, ∀ τ ∈ Ioo t₁ t₂,
      HasDerivAt (fun r ↦ w r s) (fderiv ℝ (F τ) (φ τ s) (w τ s)) τ := by
    intro s τ hτ
    have hτ_mem : τ ∈ Icc a b := ⟨ht₁.1.trans hτ.1.le, hτ.2.le.trans ht₂.2⟩
    let x₀ : EuclideanSpace ℝ ι := γ s
    let v₀ : EuclideanSpace ℝ ι := deriv γ s
    have hw_int_eq : ∀ r ∈ Icc t₁ t₂,
        w r s = v₀ + ∫ q in t₁..r, fderiv ℝ (F q) (φ q s) (w q s) := fun r hr ↦ by
      have hr_ab : r ∈ Icc a b := ⟨ht₁.1.trans hr.1, hr.2.trans ht₂.2⟩
      let ψ : ℝ → ℝ → EuclideanSpace ℝ ι := fun h q ↦ nonautFlow F a b t₁ (x₀ + h • v₀) q
      let g : ℝ → ℝ → EuclideanSpace ℝ ι := fun h q ↦ h⁻¹ • (F q (ψ h q) - F q (ψ 0 q))
      let f_lim : ℝ → EuclideanSpace ℝ ι := fun q ↦ fderiv ℝ (F q) (φ q s) (w q s)
      have hψ_deriv_h : ∀ q ∈ Icc a b,
          HasDerivAt (fun h ↦ ψ h q) (fderiv ℝ (fun z ↦ nonautFlow F a b t₁ z q) x₀ v₀) 0 :=
        fun q hq ↦ by
          have hflow_q : ContDiff ℝ 1 (fun z ↦ nonautFlow F a b t₁ z q) :=
            contDiff_nonautFlow (n := 0) ht₁ hq (fun t ht ↦ hF_smooth t ht) hF_iter hF_lip
          have hline : HasDerivAt (fun z : ℝ ↦ x₀ + z • v₀) v₀ 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v₀).const_add x₀
          have hcomp := (hflow_q.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hline
          simpa only [Function.comp_def, ψ, zero_smul, add_zero] using hcomp
      have hLHS : Tendsto (fun h : ℝ ↦ h⁻¹ • (ψ h r - ψ 0 r)) (𝓝[≠] 0) (𝓝 (w r s)) := by
        have hd := (hψ_deriv_h r hr_ab).tendsto_slope_zero
        simpa only [slope_def_module, zero_add, ψ, zero_smul, add_zero, w, x₀, v₀] using hd
      have hF_meas : ∀ᶠ h : ℝ in 𝓝[≠] 0,
          AEStronglyMeasurable (g h) (volume.restrict (Ι t₁ r)) := by
        filter_upwards with h
        have hsub : Icc t₁ r ⊆ Icc a b :=
          fun q hq ↦ ⟨ht₁.1.trans hq.1, hq.2.trans (hr.2.trans ht₂.2)⟩
        have hcont_ψ : ∀ y, ContinuousOn (ψ y) (Icc a b) := fun y ↦
          continuousOn_nonautFlow ht₁ hF_cont hF_lip (x₀ + y • v₀)
        have hcont_g : ContinuousOn (g h) (Icc t₁ r) :=
          ((hF_cont.comp (continuousOn_id.prodMk ((hcont_ψ h).mono hsub))
            fun q hq ↦ ⟨hsub hq, mem_univ _⟩).sub
           (hF_cont.comp (continuousOn_id.prodMk ((hcont_ψ 0).mono hsub))
            fun q hq ↦ ⟨hsub hq, mem_univ _⟩)).const_smul h⁻¹
        rw [uIoc_of_le hr.1]
        exact (hcont_g.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      let C_bound : ℝ := max K 0 * ‖v₀‖ * Real.exp (max K 0 * (b - a))
      have h_bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ q ∂volume, q ∈ Ι t₁ r → ‖g h q‖ ≤ C_bound := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        refine ae_of_all _ fun q hq ↦ ?_
        rw [uIoc_of_le hr.1] at hq
        have hq_ab : q ∈ Icc a b := ⟨ht₁.1.trans hq.1.le, hq.2.trans (hr.2.trans ht₂.2)⟩
        have hdist := dist_nonautFlow_self_le ht₁ hq_ab hF_cont hF_lip (x₀ + h • v₀) x₀
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hdist
        have hlip_q : ‖F q (ψ h q) - F q (ψ 0 q)‖ ≤ max K 0 * ‖ψ h q - ψ 0 q‖ :=
          (hF_lip q hq_ab _ _).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
        have hexp_le : Real.exp (K * |q - t₁|) ≤ Real.exp (max K 0 * (b - a)) := by
          refine Real.exp_le_exp.mpr ?_
          have hq_ge : 0 ≤ q - t₁ := sub_nonneg.mpr hq.1.le
          rw [abs_of_nonneg hq_ge]
          calc K * (q - t₁) ≤ max K 0 * (q - t₁) :=
                mul_le_mul_of_nonneg_right (le_max_left K 0) hq_ge
            _ ≤ max K 0 * (b - a) :=
                mul_le_mul_of_nonneg_left (by linarith [ht₁.1, hq_ab.2]) (le_max_right K 0)
        calc ‖g h q‖ = |h|⁻¹ * ‖F q (ψ h q) - F q (ψ 0 q)‖ := by
              simp only [g, norm_smul, norm_inv, Real.norm_eq_abs]
          _ ≤ |h|⁻¹ * (max K 0 * (|h| * ‖v₀‖ * Real.exp (K * |q - t₁|))) := by
              gcongr
              exact hlip_q.trans (mul_le_mul_of_nonneg_left
                (by simpa only [ψ, zero_smul, add_zero] using hdist) (le_max_right K 0))
          _ ≤ |h|⁻¹ * (max K 0 * (|h| * ‖v₀‖ * Real.exp (max K 0 * (b - a)))) := by
              gcongr
          _ = C_bound := by
              have hane : |h| ≠ 0 := abs_ne_zero.mpr hh
              dsimp [C_bound]; field_simp
      have h_lim : ∀ᵐ q ∂volume, q ∈ Ι t₁ r → Tendsto (fun h ↦ g h q) (𝓝[≠] 0) (𝓝 (f_lim q)) := by
        refine ae_of_all _ fun q hq ↦ ?_
        rw [uIoc_of_le hr.1] at hq
        have hq_ab : q ∈ Icc a b := ⟨ht₁.1.trans hq.1.le, hq.2.trans (hr.2.trans ht₂.2)⟩
        have hFq : HasFDerivAt (F q) (fderiv ℝ (F q) (ψ 0 q)) (ψ 0 q) := by
          simpa only [ψ, φ, x₀, zero_smul, add_zero] using
            ((hF_smooth q hq_ab).differentiable (by simp) (φ q s)).hasFDerivAt
        have hψ_q := hψ_deriv_h q hq_ab
        have hcomp := hFq.comp_hasDerivAt 0 hψ_q
        have hslope := hcomp.tendsto_slope_zero
        simpa only [Function.comp_def, slope_def_module, zero_add, g, f_lim, ψ, φ, w, x₀, v₀,
          zero_smul, add_zero] using hslope
      have hInt_lim := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C_bound) hF_meas h_bound intervalIntegrable_const h_lim
      have h_eq_RHS : (fun h : ℝ ↦ h⁻¹ • (ψ h r - ψ 0 r)) =ᶠ[𝓝[≠] 0]
          fun h ↦ v₀ + ∫ q in t₁..r, g h q := by
        filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        have hsub : Icc t₁ r ⊆ Icc a b :=
          fun q hq ↦ ⟨ht₁.1.trans hq.1, hq.2.trans (hr.2.trans ht₂.2)⟩
        have hcont_ψ : ∀ y, ContinuousOn (ψ y) (Icc a b) := fun y ↦
          continuousOn_nonautFlow ht₁ hF_cont hF_lip (x₀ + y • v₀)
        have hint1 : IntervalIntegrable (fun q ↦ F q (ψ h q)) volume t₁ r :=
          (hF_cont.comp (continuousOn_id.prodMk ((hcont_ψ h).mono hsub))
            fun q hq ↦ ⟨hsub hq, mem_univ _⟩).intervalIntegrable_of_Icc hr.1
        have hint0 : IntervalIntegrable (fun q ↦ F q (ψ 0 q)) volume t₁ r :=
          (hF_cont.comp (continuousOn_id.prodMk ((hcont_ψ 0).mono hsub))
            fun q hq ↦ ⟨hsub hq, mem_univ _⟩).intervalIntegrable_of_Icc hr.1
        have hint_sub : (∫ q in t₁..r, g h q) =
            h⁻¹ • ((∫ q in t₁..r, F q (ψ h q)) - ∫ q in t₁..r, F q (ψ 0 q)) := by
          simp_rw [g, intervalIntegral.integral_smul, intervalIntegral.integral_sub hint1 hint0]
        rw [hint_sub]
        dsimp only [ψ]
        rw [nonautFlow_eq_integral ht₁ hF_cont hF_lip (x₀ + h • v₀) hr_ab,
          nonautFlow_eq_integral ht₁ hF_cont hF_lip (x₀ + (0 : ℝ) • v₀) hr_ab]
        simp only [zero_smul, add_zero]
        rw [show (x₀ + h • v₀ + ∫ q in t₁..r, F q (nonautFlow F a b t₁ (x₀ + h • v₀) q)) -
              (x₀ + ∫ q in t₁..r, F q (nonautFlow F a b t₁ x₀ q)) =
            h • v₀ + ((∫ q in t₁..r, F q (nonautFlow F a b t₁ (x₀ + h • v₀) q)) -
              ∫ q in t₁..r, F q (nonautFlow F a b t₁ x₀ q)) by abel,
          smul_add, smul_smul, inv_mul_cancel₀ hh, one_smul]
      have hRHS : Tendsto (fun h : ℝ ↦ h⁻¹ • (ψ h r - ψ 0 r)) (𝓝[≠] 0)
          (𝓝 (v₀ + ∫ q in t₁..r, f_lim q)) :=
        (tendsto_const_nhds.add hInt_lim).congr' h_eq_RHS.symm
      exact tendsto_nhds_unique hLHS hRHS
    let rhs : ℝ → EuclideanSpace ℝ ι := fun q ↦
      fderiv ℝ (F (projIcc a b (ht₁.1.trans ht₁.2) q))
        (φ (projIcc a b (ht₁.1.trans ht₁.2) q) s) (w (projIcc a b (ht₁.1.trans ht₁.2) q) s)
    have hrhs_cont : Continuous rhs := by
      have h1 : Continuous (fun q : ℝ ↦ fderiv ℝ (F (projIcc a b (ht₁.1.trans ht₁.2) q))
          (φ (projIcc a b (ht₁.1.trans ht₁.2) q) s)) :=
        hF_iter1.comp_continuous
          ((continuous_subtype_val.comp (continuous_projIcc (h := ht₁.1.trans ht₁.2))).prodMk
            (hφ_cont.comp ((continuous_projIcc (h := ht₁.1.trans ht₁.2)).prodMk continuous_const)))
          fun q ↦ ⟨(projIcc a b (ht₁.1.trans ht₁.2) q).2, mem_univ _⟩
      have h2 : Continuous (fun q : ℝ ↦ w (projIcc a b (ht₁.1.trans ht₁.2) q) s) :=
        hw_cont.comp ((continuous_projIcc (h := ht₁.1.trans ht₁.2)).prodMk continuous_const)
      exact h1.clm_apply h2
    have hprim := (hrhs_cont.integral_hasStrictDerivAt t₁ τ).hasDerivAt.const_add (deriv γ s)
    have hprim' : HasDerivAt (fun r ↦ deriv γ s + ∫ q in t₁..r, rhs q)
        (fderiv ℝ (F τ) (φ τ s) (w τ s)) τ := by
      simpa only [rhs, projIcc_of_mem (ht₁.1.trans ht₁.2) hτ_mem] using hprim
    refine hprim'.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ ?_)
    have hr_mem : r ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hr
    change w r s = deriv γ s + ∫ q in t₁..r, rhs q
    rw [hw_int_eq r hr_mem]
    congr 1
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    have hq_sub : q ∈ Icc a b := uIcc_subset_Icc ht₁ ⟨ht₁.1.trans hr_mem.1, hr_mem.2.trans ht₂.2⟩ hq
    simp only [rhs, projIcc_of_mem (ht₁.1.trans ht₁.2) hq_sub]
  let η : ℝ → ℝ → ℝ := fun τ s ↦ ⟪w τ s, (M (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ
  have hη_cont : Continuous (fun p : Icc a b × ℝ ↦ η p.1 p.2) := by
    have hM_comp : Continuous (fun p : Icc a b × ℝ ↦ toEuclideanCLM_clm (M (φ p.1 p.2))) :=
      toEuclideanCLM_clm.continuous.comp (hMcont.comp hφ_cont)
    exact hw_cont.inner (hM_comp.clm_apply hw_cont)
  have hη_deriv_τ : ∀ s : ℝ, ∀ τ ∈ Ioo t₁ t₂,
      HasDerivAt (fun r ↦ η r s)
        ⟪w τ s, (riemannianContractOp M (F τ) (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ τ := by
    intro s τ hτ
    have hτ_oo : τ ∈ Ioo a b := ⟨ht₁.1.trans_lt hτ.1, hτ.2.trans_le ht₂.2⟩
    have hφ_τ : HasDerivAt (fun r ↦ φ r s) (F τ (φ τ s)) τ :=
      hasDerivAt_nonautFlow ht₁ hF_cont hF_lip (γ s) hτ_oo
    have hM_τ : HasDerivAt (fun r ↦ M (φ r s)) (metricDirDeriv M (F τ (φ τ s)) (φ τ s)) τ := by
      rw [metricDirDeriv_def]
      exact (hM_smooth.differentiable (by simp) (φ τ s)).hasFDerivAt.comp_hasDerivAt τ hφ_τ
    have hL_τ : HasDerivAt (fun r ↦ toEuclideanCLM_clm (M (φ r s)))
        (toEuclideanCLM_clm (metricDirDeriv M (F τ (φ τ s)) (φ τ s))) τ := by
      have hc := toEuclideanCLM_clm.hasFDerivAt.comp_hasDerivAt τ hM_τ
      exact hc
    have hMv_τ : HasDerivAt (fun r ↦ (M (φ r s)).toEuclideanLin (w r s))
        ((metricDirDeriv M (F τ (φ τ s)) (φ τ s)).toEuclideanLin (w τ s) +
          (M (φ τ s)).toEuclideanLin (fderiv ℝ (F τ) (φ τ s) (w τ s))) τ := by
      simpa [toEuclideanCLM_clm, toEuclideanCLM_apply] using hL_τ.clm_apply (hw_deriv_τ s τ hτ)
    have hinner_τ := (hw_deriv_τ s τ hτ).inner ℝ hMv_τ
    refine hinner_τ.congr_deriv ?_
    have hcomm : ⟪fderiv ℝ (F τ) (φ τ s) (w τ s), (M (φ τ s)).toEuclideanLin (w τ s)⟫_ℝ =
        ⟪w τ s, (M (φ τ s)).toEuclideanLin (fderiv ℝ (F τ) (φ τ s) (w τ s))⟫_ℝ :=
      (inner_toEuclideanLin_comm_of_isSymm (hMsymm (φ τ s)) _ _).symm
    rw [inner_riemannianContractOp_eq (hMsymm (φ τ s)) (F τ) (w τ s), inner_add_right, hcomm]
    ring
  have hη_nn : ∀ τ s, 0 ≤ η τ s := fun τ s ↦ by
    have hle := (le_iff_forall_inner_toEuclideanLin_le
      (isHermitian_iff_isSymm.mpr isSymm_zero)
      (isHermitian_iff_isSymm.mpr (hMsymm (φ τ s)))).mp (hMnn (φ τ s)) (w τ s)
    simpa only [η, map_zero, LinearMap.zero_apply, inner_zero_right] using hle
  have hφ_t₁ : ∀ s, φ t₁ s = γ s := fun s ↦ by simp [φ, nonautFlow_init F ht₁]
  have hw_t₁ : ∀ s, w t₁ s = deriv γ s := fun s ↦ by
    have hid : (fun x ↦ nonautFlow F a b t₁ x t₁) = id := funext (nonautFlow_init F ht₁)
    simp [w, hid]
  have hε_bound : ∀ ε > 0, riemannianLength M (fun s ↦ φ t₂ s) ≤
      Real.exp (-(β / 2) * (t₂ - t₁)) * (riemannianLength M γ + ε) +
        (t₂ - t₁) * (|β| / 2) * ε *
          Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)) := fun ε hε ↦
    length_eps_bound hM_smooth hMsymm hMcont ht₁ ht₂ ht₁₂ hF_cont hF_iter1 φ w hφ_cont hw_cont
      hφ_t₁ hw_t₁ (hderiv_φ t₂ ht₂) η (fun _ _ ↦ rfl) hη_cont hη_nn hη_deriv_τ hcon_traj hε
  have htend : Tendsto (fun ε : ℝ ↦
      Real.exp (-(β / 2) * (t₂ - t₁)) * (riemannianLength M γ + ε) +
        (t₂ - t₁) * (|β| / 2) * ε *
          Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁)))
      (𝓝[>] 0) (𝓝 (Real.exp (-(β / 2) * (t₂ - t₁)) * riemannianLength M γ)) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 := (tendsto_const_nhds (x := Real.exp (-(β / 2) * (t₂ - t₁)))).mul
      ((tendsto_const_nhds (x := riemannianLength M γ)).add hid)
    have h2 := ((tendsto_const_nhds (x := (t₂ - t₁) * (|β| / 2))).mul hid).mul
      (tendsto_const_nhds (x := Real.exp (max (β / 2) 0 * (t₂ - t₁) - (β / 2) * (t₂ - t₁))))
    simpa only [id_eq, add_zero, mul_zero, zero_mul] using h1.add h2
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hε_bound)

/-- **Riemannian geodesic contraction for globally Lipschitz nonautonomous flows**: if `F` is
globally Lipschitz and `C¹`-in-space on `[t₀, t₁]` with jointly continuous `F` and `fderiv ℝ (F t)`,
and satisfies `ODE.IsTimeUniformlyContractiveOn F (Icc t₀ t₁) M β`, then
`riemannianDist M (nonautFlow F t₀ t₁ t₀ x₀ t) (nonautFlow F t₀ t₁ t₀ y₀ t)` is bounded by
`Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M x₀ y₀`. -/
theorem riemannianDist_nonautFlow_le
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t₀ t₁ K β : ℝ}
    (hF_cont : ContinuousOn (uncurry F) (Icc t₀ t₁ ×ˢ univ))
    (hF_deriv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2) (Icc t₀ t₁ ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc t₀ t₁, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖)
    (hcon : IsTimeUniformlyContractiveOn F (Icc t₀ t₁) M β)
    (x₀ y₀ : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    riemannianDist M (nonautFlow F t₀ t₁ t₀ x₀ t) (nonautFlow F t₀ t₁ t₀ y₀ t) ≤
      Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M x₀ y₀ := by
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  rcases isTimeUniformlyContractiveOn_iff.mp hcon with ⟨hM_smooth, hM_pd, _, hF_con⟩
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ k (F p.1) p.2)
        (Icc t₀ t₁ ×ˢ univ) := by
    intro k hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 0 (F p.1) p.2) =
          fun p ↦ ContinuousMultilinearMap.uncurry0 ℝ (EuclideanSpace ℝ ι) (F p.1 p.2) := by
        ext p v; simp [iteratedFDeriv_zero_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_cont
    · have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 1 (F p.1) p.2) =
          fun p ↦ (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
            (EuclideanSpace ℝ ι)).symm (fderiv ℝ (F p.1) p.2) := by
        ext p v; simp [iteratedFDeriv_one_apply]
      rw [heq]
      exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_deriv_cont
  have hexp_pos : 0 < Real.exp (-(β / 2) * (t - t₀)) := Real.exp_pos _
  have hne : {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ 1 γ ∧ γ 0 = x₀ ∧ γ 1 = y₀ ∧ L = riemannianLength M γ}.Nonempty := by
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ x₀ + s • (y₀ - x₀)
    exact ⟨riemannianLength M γ, γ, contDiff_const.add (contDiff_id.smul contDiff_const),
      by simp [γ], by simp [γ], rfl⟩
  rw [← div_le_iff₀' hexp_pos, riemannianDist_def M x₀ y₀]
  refine le_csInf hne ?_
  rintro L ⟨γ, hγ, rfl, rfl, rfl⟩
  rw [div_le_iff₀' hexp_pos]
  have hflow_cont : ContDiff ℝ 1 (fun s ↦ nonautFlow F t₀ t₁ t₀ (γ s) t) :=
    (contDiff_nonautFlow (n := 0) ht₀ ht (fun τ hτ ↦ (hF_con τ hτ).1) hF_iter hF_lip).comp hγ
  have hdist_le := riemannianDist_le_riemannianLength M hflow_cont
  have hlen_le := riemannianLength_nonautFlow_comp_le hM_smooth hM_pd.isSymm
    (fun z ↦ by
      rw [Matrix.le_iff, sub_zero]
      exact hM_pd.posSemidef z) ht₀ ht ht.1 hF_cont (fun τ hτ ↦ (hF_con τ hτ).1)
    hF_deriv_cont hF_lip hγ (fun τ hτ s _ ↦ (hF_con τ ⟨ht₀.1.trans hτ.1, hτ.2.trans ht.2⟩).2 _)
  exact hdist_le.trans hlen_le

/-- **General local `ContDiffBump` Riemannian contraction theorem without global Lipschitz
assumptions**: for ANY `C¹`-in-space vector field `F` satisfying
`ODE.IsTimeUniformlyContractiveOn F (Icc t₀ t₁) M β` with jointly continuous `F` and
`fderiv ℝ (F t)`, any two solutions `x, y` on `Icc t₀ t₁` satisfy
`riemannianDist M (x t) (y t) ≤ Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M (x t₀) (y t₀)`. -/
theorem riemannianDist_sol_le
    {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {t₀ t₁ β : ℝ}
    (hF_cont : Continuous (uncurry F))
    (hF_deriv_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2))
    (hcon : IsTimeUniformlyContractiveOn F (Icc t₀ t₁) M β)
    {x y : ℝ → EuclideanSpace ℝ ι}
    (hx : IsNonautODESolOn F x (Icc t₀ t₁)) (hy : IsNonautODESolOn F y (Icc t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    riemannianDist M (x t) (y t) ≤
      Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M (x t₀) (y t₀) := by
  rcases isTimeUniformlyContractiveOn_iff.mp hcon with ⟨hM_smooth, hM_pd, _, hF_con⟩
  have hMcont : Continuous M := continuous_of_l2Op_contDiff hM_smooth
  obtain ⟨a, ha, hlow_pt⟩ := hM_pd.smul_one_le
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let w : ℝ → ℝ := fun τ ↦ riemannianDist M (x τ) (y τ)
  have hw_cont : ContinuousOn w (Icc t₀ t₁) :=
    (continuous_riemannianDist hMcont hM_pd.isSymm).comp_continuousOn
      (hx.continuousOn.prodMk hy.continuousOn)
  have hdec := le_of_forall_Ico_exists_le (K := -(β / 2)) hw_cont (fun s hs ↦ ?_) ht
  · simpa only [mul_comm (w t₀)] using hdec
  let R₀ : ℝ := ‖x s‖ + (riemannianDist M (x s) (y s) + 1) / Real.sqrt a + 1
  have hR₀_x : ‖x s‖ < R₀ := by
    have : 0 < (riemannianDist M (x s) (y s) + 1) / Real.sqrt a + 1 := by
      have := riemannianDist_nonneg M (x s) (y s)
      positivity
    dsimp [R₀]; linarith
  have hR₀_y : ‖y s‖ < R₀ := by
    have hlow_s := sqrt_mul_norm_sub_le_riemannianDist hMcont hM_pd.isSymm ha.le hlow_pt (x s) (y s)
    have hny : ‖y s - x s‖ ≤ riemannianDist M (x s) (y s) / Real.sqrt a := by
      rw [norm_sub_rev]
      exact (le_div_iff₀' hsa_pos).mpr hlow_s
    have htri : ‖y s‖ ≤ ‖x s‖ + ‖y s - x s‖ := by simpa using norm_add_le (x s) (y s - x s)
    have hpos : 0 < 1 / Real.sqrt a + 1 := by positivity
    dsimp [R₀]
    rw [add_div] at *
    linarith
  let χ : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
    ⟨R₀ + 2, R₀ + 3, by have := hR₀_x.le.trans' (norm_nonneg _); linarith, by linarith⟩
  let F_cut : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun τ z ↦ χ z • F τ z
  have hχ_cd : ContDiff ℝ 1 χ := χ.contDiff
  have hF_cut_cont : Continuous (uncurry F_cut) :=
    (hχ_cd.continuous.comp continuous_snd).smul hF_cont
  have hF_cut_smooth : ∀ τ ∈ Icc t₀ t₁, ContDiff ℝ 1 (F_cut τ) := fun τ hτ ↦
    hχ_cd.smul (hF_con τ hτ).1
  have hF_cut_deriv_on : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F_cut p.1) p.2) (Icc t₀ t₁ ×ˢ univ) := by
    have hformula : EqOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F_cut p.1) p.2)
        (fun p ↦ (χ p.2 • fderiv ℝ (F p.1) p.2) + ((fderiv ℝ χ p.2).smulRight (F p.1 p.2)))
        (Icc t₀ t₁ ×ˢ univ) := fun p hp ↦ by
      have h1 : HasFDerivAt χ (fderiv ℝ χ p.2) p.2 :=
        (hχ_cd.differentiable (by simp) p.2).hasFDerivAt
      have h2 : HasFDerivAt (F p.1) (fderiv ℝ (F p.1) p.2) p.2 :=
        ((hF_con p.1 hp.1).1.differentiable (by simp) p.2).hasFDerivAt
      exact (h1.smul h2).fderiv
    refine ContinuousOn.congr ?_ hformula
    have hχ_df : Continuous (fun z ↦ fderiv ℝ χ z) := (contDiff_one_iff_fderiv.mp hχ_cd).2
    have hA : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ χ p.2 • fderiv ℝ (F p.1) p.2) :=
      (hχ_cd.continuous.comp continuous_snd).smul hF_deriv_cont
    have hB : Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦
        (fderiv ℝ χ p.2).smulRight (F p.1 p.2)) :=
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)).continuous₂.comp
        ((hχ_df.comp continuous_snd).prodMk hF_cont)
    exact (hA.add hB).continuousOn
  have hχ_zero_outside : ∀ z, R₀ + 3 < ‖z‖ → χ z = 0 := fun z hz ↦
    χ.zero_of_le_dist (by simpa only [dist_zero_right] using hz.le)
  have hF_cut_zero_outside : ∀ τ z, R₀ + 3 < ‖z‖ → F_cut τ z = 0 := fun τ z hz ↦ by
    simp [F_cut, hχ_zero_outside z hz]
  have hF_cut_fderiv_zero : ∀ τ z, R₀ + 3 < ‖z‖ → fderiv ℝ (F_cut τ) z = 0 := fun τ z hz ↦ by
    have hev : F_cut τ =ᶠ[𝓝 z] 0 :=
      eventually_of_mem (continuous_norm.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hz)
        fun y hy ↦ hF_cut_zero_outside τ y hy
    rw [hev.fderiv_eq]
    simp
  have hcompact : IsCompact (Icc t₀ t₁ ×ˢ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 4)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (R₀ + 4))
  obtain ⟨K_df, hK_df⟩ := hcompact.exists_bound_of_continuousOn
    (hF_cut_deriv_on.mono (prod_mono_right (subset_univ _)))
  let K : ℝ := max K_df 0
  have hK_nn : 0 ≤ K := le_max_right K_df 0
  have hF_cut_lip : ∀ τ ∈ Icc t₀ t₁, ∀ u v, ‖F_cut τ u - F_cut τ v‖ ≤ K * ‖u - v‖ := by
    intro τ hτ u v
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_cut_smooth τ hτ).differentiable (by simp) z) (fun z _ ↦ ?_)
      (mem_univ u) (mem_univ v)
    by_cases hz : ‖z‖ ≤ R₀ + 4
    · exact (hK_df (τ, z) ⟨hτ, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left K_df 0)
    · have hz2 : R₀ + 3 < ‖z‖ := by linarith [not_le.mp hz]
      rw [hF_cut_fderiv_zero τ z hz2, norm_zero]
      exact hK_nn
  obtain ⟨M_F, hM_F⟩ := hcompact.exists_bound_of_continuousOn hF_cut_cont.continuousOn
  let M_F₀ : ℝ := max M_F 0
  have hM_F₀_nn : 0 ≤ M_F₀ := le_max_right M_F 0
  have hF_cut_bound : ∀ τ ∈ Icc t₀ t₁, ∀ z, ‖F_cut τ z‖ ≤ M_F₀ := fun τ hτ z ↦ by
    by_cases hz : ‖z‖ ≤ R₀ + 4
    · exact (hM_F (τ, z) ⟨hτ, mem_closedBall_zero_iff.mpr hz⟩).trans (le_max_left M_F 0)
    · have hz2 : R₀ + 3 < ‖z‖ := by linarith [not_le.mp hz]
      rw [show F_cut τ z = 0 from hF_cut_zero_outside τ z hz2, norm_zero]
      exact hM_F₀_nn
  have hxy_stay : ∃ h₁ > 0, ∀ τ ∈ Icc t₀ t₁, s ≤ τ → τ ≤ s + h₁ →
      ‖x τ‖ ≤ R₀ + 1 ∧ ‖y τ‖ ≤ R₀ + 1 := by
    have hcx : ContinuousWithinAt x (Icc t₀ t₁) s := hx.continuousOn s (Ico_subset_Icc_self hs)
    have hcy : ContinuousWithinAt y (Icc t₀ t₁) s := hy.continuousOn s (Ico_subset_Icc_self hs)
    have hbx : ∀ᶠ τ in 𝓝[Icc t₀ t₁] s, ‖x τ‖ ≤ R₀ + 1 :=
      (continuous_norm.continuousAt.tendsto.comp hcx).eventually
        (Iic_mem_nhds (by linarith : ‖x s‖ < R₀ + 1))
    have hby : ∀ᶠ τ in 𝓝[Icc t₀ t₁] s, ‖y τ‖ ≤ R₀ + 1 :=
      (continuous_norm.continuousAt.tendsto.comp hcy).eventually
        (Iic_mem_nhds (by linarith : ‖y s‖ < R₀ + 1))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hbx.and hby)
    refine ⟨δ / 2, by positivity, fun τ hτ hsτ hτs ↦ hδ_prop ⟨?_, hτ⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h₁, hh₁_pos, hh₁_stay⟩ := hxy_stay
  let h₀ : ℝ := min (1 / (M_F₀ + 1)) h₁
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) hh₁_pos
  refine ⟨h₀, hh₀_pos, fun h hh hh_le ↦ ?_⟩
  have h_stay : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ ι) R₀, ∀ τ ∈ Icc s (s + h),
      nonautFlow F_cut t₀ t₁ s z τ ∈ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 1) := by
    intro z hz τ hτ
    have hs_ab : s ∈ Icc t₀ t₁ := Ico_subset_Icc_self hs
    have hτ_ab : τ ∈ Icc t₀ t₁ := ⟨hs.1.trans hτ.1, hτ.2.trans hh_le⟩
    have heq := nonautFlow_eq_integral hs_ab hF_cut_cont.continuousOn hF_cut_lip z hτ_ab
    have hnorm_sub : ‖nonautFlow F_cut t₀ t₁ s z τ - z‖ ≤ M_F₀ * (τ - s) := by
      rw [heq, add_sub_cancel_left]
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun q ↦ F_cut q (nonautFlow F_cut t₀ t₁ s z q)) (g := fun _ ↦ M_F₀) hτ.1
        (ae_of_all _ fun q hq ↦ hF_cut_bound q ⟨hs.1.trans hq.1.le, hq.2.trans hτ_ab.2⟩ _)
        intervalIntegrable_const
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle_int
    have hmul_lt : M_F₀ * (τ - s) < 1 := by
      have hτs_lt : τ - s < 1 / (M_F₀ + 1) :=
        lt_of_le_of_lt (by linarith [hτ.2]) (hh.2.trans_le (min_le_left _ _))
      calc M_F₀ * (τ - s) ≤ M_F₀ * (1 / (M_F₀ + 1)) := mul_le_mul_of_nonneg_left hτs_lt.le hM_F₀_nn
        _ < (M_F₀ + 1) * (1 / (M_F₀ + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = 1 := by field_simp
    rw [mem_closedBall_zero_iff] at hz ⊢
    have htri : ‖nonautFlow F_cut t₀ t₁ s z τ‖ ≤
        ‖nonautFlow F_cut t₀ t₁ s z τ - z‖ + ‖z‖ := by
      simpa using norm_add_le (nonautFlow F_cut t₀ t₁ s z τ - z) z
    linarith
  have hF_cut_eq_ball : ∀ τ, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 2),
      F_cut τ z = F τ z := fun τ z hz ↦ by
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (by simpa only [mem_closedBall_zero_iff] using hz)
    simp [F_cut, h1]
  have hF_cut_op_eq : ∀ τ ∈ Icc s (s + h), ∀ z ∈ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 1),
      riemannianContractOp M (F_cut τ) z = riemannianContractOp M (F τ) z := by
    intro τ _ z hz
    have hz_ball : z ∈ ball (0 : EuclideanSpace ℝ ι) (R₀ + 2) := by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff]
      linarith
    have hev : F_cut τ =ᶠ[𝓝 z] F τ :=
      eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun u hu ↦
        hF_cut_eq_ball τ u (ball_subset_closedBall hu)
    have hdeq : deformationMatrix (F_cut τ) z = deformationMatrix (F τ) z := by
      simp only [deformationMatrix_def, hev.fderiv_eq]
    simp only [riemannianContractOp_def, hdeq, hev.eq_of_nhds]
  have hs_ab : s ∈ Icc t₀ t₁ := Ico_subset_Icc_self hs
  have hsub_ab : Icc s (s + h) ⊆ Icc t₀ t₁ := fun τ hτ ↦ ⟨hs.1.trans hτ.1, hτ.2.trans hh_le⟩
  have hss : s ≤ s + h := by linarith [hh.1]
  have hx_eq_flow : x (s + h) = nonautFlow F_cut t₀ t₁ s (x s) (s + h) := by
    have hsol_cut : ∀ τ ∈ Icc s (s + h),
        HasDerivWithinAt x (F_cut τ (x τ)) (Icc s (s + h)) τ := fun τ hτ ↦ by
      have hd := (hx τ (hsub_ab hτ)).mono hsub_ab
      have hball : x τ ∈ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 2) := by
        rw [mem_closedBall_zero_iff]
        have := (hh₁_stay τ (hsub_ab hτ) hτ.1
          (hτ.2.trans (by linarith [hh.2.trans_le (min_le_right _ _)]))).1
        linarith
      rwa [← hF_cut_eq_ball τ (x τ) hball] at hd
    have heq_on := eq_nonautFlow_of_hasDerivWithinAt
      (a := s) (b := s + h) (t₀ := s) (left_mem_Icc.mpr hss)
      (hF_cut_cont.continuousOn.mono (prod_mono_left hsub_ab))
      (fun τ hτ ↦ hF_cut_lip τ (hsub_ab hτ)) (hx.continuousOn.mono hsub_ab) rfl hsol_cut
    have hflow_agree := eq_nonautFlow_of_hasDerivAt
      (a := s) (b := s + h) (t₀ := s) (left_mem_Icc.mpr hss)
      (hF_cut_cont.continuousOn.mono (prod_mono_left hsub_ab))
      (fun τ hτ ↦ hF_cut_lip τ (hsub_ab hτ))
      ((continuousOn_nonautFlow hs_ab hF_cut_cont.continuousOn hF_cut_lip (x s)).mono hsub_ab)
      (nonautFlow_init F_cut hs_ab (x s))
      (fun τ hτ ↦ hasDerivAt_nonautFlow hs_ab hF_cut_cont.continuousOn hF_cut_lip (x s)
        ⟨hs.1.trans_lt hτ.1, hτ.2.trans_le hh_le⟩)
    rw [heq_on (right_mem_Icc.mpr hss), ← hflow_agree (right_mem_Icc.mpr hss)]
  have hy_eq_flow : y (s + h) = nonautFlow F_cut t₀ t₁ s (y s) (s + h) := by
    have hsol_cut : ∀ τ ∈ Icc s (s + h),
        HasDerivWithinAt y (F_cut τ (y τ)) (Icc s (s + h)) τ := fun τ hτ ↦ by
      have hd := (hy τ (hsub_ab hτ)).mono hsub_ab
      have hball : y τ ∈ closedBall (0 : EuclideanSpace ℝ ι) (R₀ + 2) := by
        rw [mem_closedBall_zero_iff]
        have := (hh₁_stay τ (hsub_ab hτ) hτ.1
          (hτ.2.trans (by linarith [hh.2.trans_le (min_le_right _ _)]))).2
        linarith
      rwa [← hF_cut_eq_ball τ (y τ) hball] at hd
    have heq_on := eq_nonautFlow_of_hasDerivWithinAt
      (a := s) (b := s + h) (t₀ := s) (left_mem_Icc.mpr hss)
      (hF_cut_cont.continuousOn.mono (prod_mono_left hsub_ab))
      (fun τ hτ ↦ hF_cut_lip τ (hsub_ab hτ)) (hy.continuousOn.mono hsub_ab) rfl hsol_cut
    have hflow_agree := eq_nonautFlow_of_hasDerivAt
      (a := s) (b := s + h) (t₀ := s) (left_mem_Icc.mpr hss)
      (hF_cut_cont.continuousOn.mono (prod_mono_left hsub_ab))
      (fun τ hτ ↦ hF_cut_lip τ (hsub_ab hτ))
      ((continuousOn_nonautFlow hs_ab hF_cut_cont.continuousOn hF_cut_lip (y s)).mono hsub_ab)
      (nonautFlow_init F_cut hs_ab (y s))
      (fun τ hτ ↦ hasDerivAt_nonautFlow hs_ab hF_cut_cont.continuousOn hF_cut_lip (y s)
        ⟨hs.1.trans_lt hτ.1, hτ.2.trans_le hh_le⟩)
    rw [heq_on (right_mem_Icc.mpr hss), ← hflow_agree (right_mem_Icc.mpr hss)]
  have h_eps : ∀ ε > 0, w (s + h) ≤ Real.exp (-(β / 2) * h) * (w s + min ε 1) := by
    intro ε hε
    let ε' : ℝ := min ε 1
    have hε' : 0 < ε' := lt_min hε zero_lt_one
    let S_curves : Set ℝ := {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ 1 γ ∧ γ 0 = x s ∧ γ 1 = y s ∧ L = riemannianLength M γ}
    have hSne : S_curves.Nonempty := by
      let γ : ℝ → EuclideanSpace ℝ ι := fun u ↦ x s + u • (y s - x s)
      exact ⟨riemannianLength M γ, γ, contDiff_const.add (contDiff_id.smul contDiff_const),
        by simp [γ], by simp [γ], rfl⟩
    obtain ⟨L, ⟨γ, hγ, hγ0, hγ1, rfl⟩, hL_lt⟩ :=
      exists_lt_of_csInf_lt hSne (lt_add_of_pos_right _ hε')
    have hγ_ball :
        ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ closedBall (0 : EuclideanSpace ℝ ι) R₀ := fun u hu ↦ by
      have hftc : γ u - γ 0 = ∫ r in (0 : ℝ)..u, deriv γ r :=
        (intervalIntegral.integral_deriv_eq_sub (fun r _ ↦ hγ.differentiable (by simp) r)
          ((contDiff_one_iff_deriv.mp hγ).2.intervalIntegrable 0 u)).symm
      have hnorm_u : ‖γ u - γ 0‖ ≤ ∫ r in (0 : ℝ)..u, ‖deriv γ r‖ := by
        rw [hftc]
        exact intervalIntegral.norm_integral_le_integral_norm hu.1
      have hpt_u : ∀ r ∈ Icc (0 : ℝ) 1,
          Real.sqrt a * ‖deriv γ r‖ ≤ weightedNorm (M (γ r)) (deriv γ r) := fun r _ ↦ by
        rw [weightedNorm_def]
        have hsq : Real.sqrt a * ‖deriv γ r‖ = Real.sqrt (a * ‖deriv γ r‖ ^ 2) := by
          rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)]
        rw [hsq]
        refine Real.sqrt_le_sqrt ?_
        have hle := (le_iff_forall_inner_toEuclideanLin_le
          (isHermitian_iff_isSymm.mpr ((isSymm_one : (1 : Matrix ι ι ℝ).IsSymm).smul a))
          (isHermitian_iff_isSymm.mpr (hM_pd.isSymm (γ r)))).mp (hlow_pt (γ r)) (deriv γ r)
        rw [map_smul, LinearMap.smul_apply, inner_smul_right,
          show (1 : Matrix ι ι ℝ).toEuclideanLin (deriv γ r) = deriv γ r by
            simp [toEuclideanLin, toLpLin_one],
          real_inner_self_eq_norm_sq] at hle
        exact hle
      have hint_norm01 : IntervalIntegrable (fun r ↦ Real.sqrt a * ‖deriv γ r‖) volume 0 1 :=
        (continuous_const.mul (contDiff_one_iff_deriv.mp hγ).2.norm).intervalIntegrable 0 1
      have hlen_u_le : Real.sqrt a * ‖γ u - γ 0‖ ≤ riemannianLength M γ := by
        have hint_n01 : IntervalIntegrable (fun r ↦ ‖deriv γ r‖) volume 0 1 :=
          (contDiff_one_iff_deriv.mp hγ).2.norm.intervalIntegrable 0 1
        have hle_01 : (∫ r in (0 : ℝ)..u, ‖deriv γ r‖) ≤ ∫ r in (0 : ℝ)..1, ‖deriv γ r‖ :=
          intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
            (ae_of_all _ fun _ ↦ norm_nonneg _) hint_n01
        have hcont_w : Continuous (fun r ↦ weightedNorm (M (γ r)) (deriv γ r)) := by
          have hM_comp : Continuous (fun r ↦ toEuclideanCLM_clm (M (γ r))) :=
            toEuclideanCLM_clm.continuous.comp (hMcont.comp hγ.continuous)
          have hinner : Continuous (fun r ↦ ⟪deriv γ r, (M (γ r)).toEuclideanLin (deriv γ r)⟫_ℝ) :=
            (contDiff_one_iff_deriv.mp hγ).2.inner
              (hM_comp.clm_apply (contDiff_one_iff_deriv.mp hγ).2)
          simpa only [weightedNorm_def] using hinner.sqrt
        calc Real.sqrt a * ‖γ u - γ 0‖ ≤ Real.sqrt a * ∫ r in (0 : ℝ)..u, ‖deriv γ r‖ :=
              mul_le_mul_of_nonneg_left hnorm_u hsa_pos.le
          _ ≤ Real.sqrt a * ∫ r in (0 : ℝ)..1, ‖deriv γ r‖ :=
              mul_le_mul_of_nonneg_left hle_01 hsa_pos.le
          _ = ∫ r in (0 : ℝ)..1, Real.sqrt a * ‖deriv γ r‖ := by
              rw [intervalIntegral.integral_const_mul]
          _ ≤ riemannianLength M γ := by
              rw [riemannianLength_def]
              exact intervalIntegral.integral_mono_on zero_le_one hint_norm01
                (hcont_w.intervalIntegrable 0 1) hpt_u
      have hnorm_diff : ‖γ u - x s‖ ≤ (w s + 1) / Real.sqrt a := by
        rw [← hγ0]
        have hlen_lt : riemannianLength M γ < w s + 1 := by
          have hε'_le : ε' ≤ 1 := min_le_right ε 1
          have hs_inf : w s = sInf S_curves := riemannianDist_def M (x s) (y s)
          linarith [hL_lt]
        exact (le_div_iff₀' hsa_pos).mpr (hlen_u_le.trans hlen_lt.le)
      have htri : ‖γ u‖ ≤ ‖γ u - x s‖ + ‖x s‖ := by simpa using norm_add_le (γ u - x s) (x s)
      rw [mem_closedBall_zero_iff]
      dsimp [R₀, w]
      linarith
    have hcon_traj : ∀ τ ∈ Icc s (s + h), ∀ u ∈ Icc (0 : ℝ) 1,
        riemannianContractOp M (F_cut τ) (nonautFlow F_cut t₀ t₁ s (γ u) τ) ≤
          -(β • M (nonautFlow F_cut t₀ t₁ s (γ u) τ)) := fun τ hτ u hu ↦ by
      rw [hF_cut_op_eq τ hτ _ (h_stay (γ u) (hγ_ball u hu) τ hτ)]
      exact (hF_con τ (hsub_ab hτ)).2 _
    have hlen_le := riemannianLength_nonautFlow_comp_le hM_smooth hM_pd.isSymm
      (fun z ↦ by
        rw [Matrix.le_iff, sub_zero]
        exact hM_pd.posSemidef z)
      hs_ab ⟨hs.1.trans hss, hh_le⟩ hss
      hF_cut_cont.continuousOn hF_cut_smooth hF_cut_deriv_on hF_cut_lip hγ hcon_traj
    have hdist_le : w (s + h) ≤
        riemannianLength M (fun u ↦ nonautFlow F_cut t₀ t₁ s (γ u) (s + h)) := by
      have hflow_c1 : ContDiff ℝ 1 (fun u ↦ nonautFlow F_cut t₀ t₁ s (γ u) (s + h)) := by
        have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ k (F_cut p.1) p.2)
              (Icc t₀ t₁ ×ˢ univ) := by
          intro k hk
          have hk1 : k ≤ 1 := by exact_mod_cast hk
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
          · have heq :
                (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 0 (F_cut p.1) p.2) =
                fun p ↦ ContinuousMultilinearMap.uncurry0 ℝ (EuclideanSpace ℝ ι)
                  (F_cut p.1 p.2) := by
              ext p v; simp [iteratedFDeriv_zero_apply]
            rw [heq]
            exact (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ ι)
              (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_cut_cont.continuousOn
          · have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ iteratedFDeriv ℝ 1 (F_cut p.1) p.2) =
                fun p ↦ (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
                  (EuclideanSpace ℝ ι)).symm (fderiv ℝ (F_cut p.1) p.2) := by
              ext p v; simp [iteratedFDeriv_one_apply]
            rw [heq]
            exact (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ ι)
              (EuclideanSpace ℝ ι)).symm.continuous.comp_continuousOn hF_cut_deriv_on
        exact (contDiff_nonautFlow (n := 0) hs_ab ⟨hs.1.trans hss, hh_le⟩
          hF_cut_smooth hF_iter hF_cut_lip).comp hγ
      have h0 := riemannianDist_le_riemannianLength M hflow_c1
      simpa only [w, hγ0, hγ1, hx_eq_flow, hy_eq_flow] using h0
    calc w (s + h) ≤ riemannianLength M (fun u ↦ nonautFlow F_cut t₀ t₁ s (γ u) (s + h)) := hdist_le
      _ ≤ Real.exp (-(β / 2) * ((s + h) - s)) * riemannianLength M γ := hlen_le
      _ ≤ Real.exp (-(β / 2) * h) * (w s + ε') := by
          rw [add_sub_cancel_left]
          have hs_inf : w s = sInf S_curves := riemannianDist_def M (x s) (y s)
          rw [hs_inf]
          exact mul_le_mul_of_nonneg_left hL_lt.le (Real.exp_pos _).le
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp (-(β / 2) * h) * (w s + min ε 1))
      (𝓝[>] 0) (𝓝 (Real.exp (-(β / 2) * h) * w s)) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hmin : Tendsto (fun ε : ℝ ↦ min ε 1) (𝓝[>] 0) (𝓝 0) := by
      have h0 := hid.min (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [id_eq, min_eq_left zero_le_one] using h0
    simpa only [add_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.add hmin)
  have hfinal := ge_of_tendsto htend (eventually_nhdsWithin_of_forall h_eps)
  simpa only [mul_comm (w s)] using hfinal

/-- **Autonomous Riemannian contraction theorem**: if `PaperLib.ODE.IsContractionMetric f M β`,
then any two ODE solutions `x, y` of `x' = f x` on `[t₀, t₁]` satisfy
`riemannianDist M (x t) (y t) ≤ Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M (x t₀) (y t₀)`. -/
theorem riemannianDist_sol_le_of_isContractionMetric
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β t₀ t₁ : ℝ}
    (hf : IsContractionMetric f M β) {x y : ℝ → EuclideanSpace ℝ ι}
    (hx : IsNonautODESolOn (fun _ z ↦ f z) x (Icc t₀ t₁))
    (hy : IsNonautODESolOn (fun _ z ↦ f z) y (Icc t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    riemannianDist M (x t) (y t) ≤
      Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M (x t₀) (y t₀) := by
  obtain ⟨hf1, hM1, hMpd, hβ, hcon'⟩ := isContractionMetric_iff.mp hf
  have hf_cont : Continuous (uncurry fun (_ : ℝ) (z : EuclideanSpace ℝ ι) ↦ f z) :=
    hf1.continuous.comp continuous_snd
  have hf_deriv_cont : Continuous
      (fun p : ℝ × EuclideanSpace ℝ ι ↦
        fderiv ℝ ((fun (_ : ℝ) (z : EuclideanSpace ℝ ι) ↦ f z) p.1) p.2) :=
    (contDiff_one_iff_fderiv.mp hf1).2.comp continuous_snd
  have hcon : IsTimeUniformlyContractiveOn (fun _ z ↦ f z) (Icc t₀ t₁) M β :=
    isTimeUniformlyContractiveOn_iff.mpr ⟨hM1, hMpd, hβ, fun _ _ ↦ ⟨hf1, hcon'⟩⟩
  exact riemannianDist_sol_le hf_cont hf_deriv_cont hcon hx hy ht

/-- **Euclidean norm exponential decay from Riemannian contraction**: if
`PaperLib.ODE.IsContractionMetric f M β`, and `a • 1 ≤ M z` (`0 < a`) and `M z ≤ b • 1` (`0 ≤ b`)
on `segment ℝ (x t₀) (y t₀)`, then
`‖x t - y t‖ ≤ Real.sqrt (b / a) * Real.exp (-(β / 2) * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
theorem norm_sub_le_of_isContractionMetric
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β a b t₀ t₁ : ℝ}
    {x y : ℝ → EuclideanSpace ℝ ι}
    (hf : IsContractionMetric f M β) (ha : 0 < a) (hb : 0 ≤ b)
    (hlow : ∀ z, a • (1 : Matrix ι ι ℝ) ≤ M z)
    (hup : ∀ z ∈ segment ℝ (x t₀) (y t₀), M z ≤ b • (1 : Matrix ι ι ℝ))
    (hx : IsNonautODESolOn (fun _ z ↦ f z) x (Icc t₀ t₁))
    (hy : IsNonautODESolOn (fun _ z ↦ f z) y (Icc t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖x t - y t‖ ≤ Real.sqrt (b / a) * Real.exp (-(β / 2) * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  obtain ⟨_, hM1, hMpd, _, _⟩ := isContractionMetric_iff.mp hf
  have hMcont : Continuous M := continuous_of_l2Op_contDiff hM1
  have hlow_dist :=
    sqrt_mul_norm_sub_le_riemannianDist hMcont hMpd.isSymm ha.le hlow (x t) (y t)
  have hup_dist := riemannianDist_le_of_le_smul_one (x := x t₀) (y := y t₀) hb
    (fun z _ ↦ hMpd.isSymm z) hup
  have hdec := riemannianDist_sol_le_of_isContractionMetric hf hx hy ht
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  calc ‖x t - y t‖ ≤ riemannianDist M (x t) (y t) / Real.sqrt a :=
        (le_div_iff₀' hsa_pos).mpr hlow_dist
    _ ≤ (Real.exp (-(β / 2) * (t - t₀)) * riemannianDist M (x t₀) (y t₀)) / Real.sqrt a :=
        div_le_div_of_nonneg_right hdec hsa_pos.le
    _ ≤ (Real.exp (-(β / 2) * (t - t₀)) * (Real.sqrt b * ‖x t₀ - y t₀‖)) / Real.sqrt a := by
        gcongr
    _ = (Real.sqrt b / Real.sqrt a) * Real.exp (-(β / 2) * (t - t₀)) * ‖x t₀ - y t₀‖ := by
        ring
    _ = Real.sqrt (b / a) * Real.exp (-(β / 2) * (t - t₀)) * ‖x t₀ - y t₀‖ := by
        rw [Real.sqrt_div hb]

end GeodesicDecay

/-! ### 4. Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open _root_.Matrix PaperLib.Matrix

private theorem riemannianDist_neg_id_fin_two_witness {t₀ t₁ : ℝ}
    {x y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsNonautODESolOn (fun _ (z : EuclideanSpace ℝ (Fin 2)) ↦ -z) x (Icc t₀ t₁))
    (hy : IsNonautODESolOn (fun _ (z : EuclideanSpace ℝ (Fin 2)) ↦ -z) y (Icc t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      riemannianDist (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (x t) (y t) ≤
        Real.exp (-(t - t₀)) * dist (x t₀) (y t₀) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⟨0, EuclideanSpace.single 0 (1 : ℝ), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
      simp at h0⟩⟩
  have hdec := riemannianDist_sol_le_of_isContractionMetric
    (isContractionMetric_neg_id_fin_two) hx hy ht
  rw [show -((2 : ℝ) / 2) * (t - t₀) = -(t - t₀) by ring,
    riemannianDist_one_eq_dist (x t₀) (y t₀)] at hdec
  exact ⟨hnt, hdec⟩

/-- Negative sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the expanding vector field `x' = x`
with initial points `x(0) = e₀`, `y(0) = 0` violates geodesic decay for any metric `M` and `β > 0`.
-/
theorem riemannianDist_id_not_contracting_fin_two
    (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) {β : ℝ} (hβ : 0 < β) :
    ¬ ∃ (_ : IsUniformlyPosDef M) (_ : Continuous M),
      ∀ t ≥ 0, riemannianDist M (Real.exp t • EuclideanSpace.single 0 (1 : ℝ)) 0 ≤
        Real.exp (-(β / 2) * t) * riemannianDist M (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
  rintro ⟨hMpd, hMcont, hdec⟩
  obtain ⟨a, ha, hlow⟩ := hMpd.exists_sqrt_mul_norm_sub_le_riemannianDist hMcont
  have hsa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hlim_zero : Tendsto (fun t : ℝ ↦ Real.exp (-(β / 2) * t) * riemannianDist M e₀ 0)
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(β / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(β / 2) < 0))
    simpa only [zero_mul] using hexp.mul_const (riemannianDist M e₀ 0)
  have hge_pos : ∀ t ≥ 0, Real.sqrt a ≤ Real.exp (-(β / 2) * t) * riemannianDist M e₀ 0 := by
    intro t ht
    have h1 := hlow (Real.exp t • e₀) 0
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, he₀, mul_one] at h1
    have h2 : Real.sqrt a ≤ Real.sqrt a * Real.exp t :=
      le_mul_of_one_le_right hsa_pos.le (Real.one_le_exp ht)
    exact h2.trans (h1.trans (hdec t ht))
  have hle_zero : Real.sqrt a ≤ 0 := by
    have hle_exp : ∀ t ≥ (0 : ℝ), Real.sqrt a ≤ Real.exp (-(β / 2) * t) * riemannianDist M e₀ 0 :=
      hge_pos
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
      (eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ hle_exp t ht⟩)
  linarith

end Witnesses

end PaperLib.ODE

