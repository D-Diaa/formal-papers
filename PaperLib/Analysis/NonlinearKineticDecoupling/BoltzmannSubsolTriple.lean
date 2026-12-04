module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsolWeak

/-!
# Diagonal Weak $L^1$ Extraction for the Renormalized Boltzmann Triple

Establishes uniform equi-integrability of the renormalized damped gain operator
$\widetilde{Q}_{m_n}^+(f_n) / (1 + \delta f_n)$ on every exhausting spacetime box `subsolBox d m`,
and performs diagonal Dunford–Pettis extraction for the triple
$(\Gamma_\delta(f_n), h_\delta(f_n), \widetilde{Q}_{m_n}^+(f_n)/(1 + \delta f_n))$ yielding
pointwise-clamped measurable limits $(\overline{\Gamma}_\delta, \overline{h}_\delta,
\overline{Q}_\delta^+)$ with uniform $L^1$ approximation bounds to `W.fSt`.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_exists_gamma_weak_triple`: diagonal weak $L^1$ extraction on
  every `subsolBox d m` for the renormalized Boltzmann triple
  $(\Gamma_\delta(f_n), h_\delta(f_n), \widetilde{Q}_{m_n}^+(f_n)/(1 + \delta f_n))$ with
  pointwise clamping bounds and explicit $L^1$ approximation estimates to `W.fSt`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section GammaWeakTriple

/-- Helper: measurable-subset $L^1$ domination of the renormalized damped gain operator by the
unregularized loss frequency on `A ⊆ subsolBox d m` plus `4 * (log K)⁻¹ * cD`. -/
private lemma setIntegral_dampedGainDiv_le_lossFreq_add_dissip {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    (m : ℕ) {K δ : ℝ} (hK : 1 < K) (hδ : 0 < δ) (n : ℕ)
    {A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ subsolBox d m) :
    (∫ q in A, dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) ≤
      (K / δ) * (∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) +
        4 * (Real.log K)⁻¹ * W.S.cD := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let B_R : Set E := Metric.closedBall 0 R
  let k : ℕ := W.S.idx n
  have hlogK : 0 < Real.log K := Real.log_pos hK
  have hA_cyl : A ⊆ Set.Ioc (0 : ℝ) R ×ˢ (Set.univ ×ˢ B_R) :=
    hA_sub.trans (Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl))
  have hA_slab : A ⊆ Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)) :=
    hA_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  obtain ⟨_, _, hGain_ball⟩ := W.S.gainDiv_ball R hR
  obtain ⟨_, _, hLoss_ball⟩ := W.S.lossFreq_ball R hR
  have hGain_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 / (1 + δ * W.S.f n q.1 q.2.1 q.2.2))
      A volume := (hGain_ball K hK δ hδ n 0 R le_rfl hR.le).1.mono_set hA_cyl
  have hLoss_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) A volume :=
    (hLoss_ball n 0 R le_rfl hR.le).1.mono_set hA_cyl
  have hGain_nn : ∀ q ∈ A, 0 ≤ dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2) := fun q hq ↦ by
    have hnn := W.S.nonneg n (hA_sub hq).1.1.le q.2.1
    exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg k hnn q.2.2)
      (by linarith [mul_nonneg hδ.le (hnn q.2.2)])
  have hLoss_nn : ∀ q ∈ A, 0 ≤ boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 := fun q hq ↦
    boltzmannLossFreq_nonneg hB (W.S.nonneg n (hA_sub hq).1.1.le q.2.1) q.2.2
  have hRHS_nn : 0 ≤ (K / δ) * (∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) +
      4 * (Real.log K)⁻¹ * W.S.cD :=
    add_nonneg (mul_nonneg (by positivity) (setIntegral_nonneg hA_meas hLoss_nn))
      (mul_nonneg (by positivity) W.S.hcD)
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hGain_int ((ae_restrict_mem hA_meas).mono hGain_nn)]
  let T1 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ ω,
      ENNReal.ofReal ((K / δ) * (B (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar))
        ∂sphereSurfaceMeasure d
  let T2 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ ω,
      ENNReal.ofReal ((Real.log K)⁻¹ *
        dampedEntropyDissipationIntegrand B k (W.S.f n q.1 q.2.1) ((q.2.2, vStar), ω))
        ∂sphereSurfaceMeasure d
  have hT1_meas : Measurable T1 := by
    have hmB : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B (p.1.1.2.2 - p.1.2) p.2) :=
      hB.measurable.comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.2.2 - p.1.2, p.2)).measurable
    have hmf : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ W.S.f n p.1.1.1 p.1.1.2.1 p.1.2) :=
      (W.S.meas n).comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.1, (p.1.1.2.1, p.1.2))).measurable
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hmB.mul hmf))))
  have hpt : ∀ q ∈ A,
      ENNReal.ofReal (dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) ≤ T1 q + T2 q := fun q hq ↦ by
    have ht0 : 0 ≤ q.1 := (hA_sub hq).1.1.le
    let g := W.S.f n q.1 q.2.1
    have hg_pos : ∀ w, 0 < g w := fun w ↦ W.S.pos n q.1 ht0 q.2.1 w
    have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ (hg_pos w).le
    have hden_pos : 0 < 1 + δ * g q.2.2 := by nlinarith [hg_pos q.2.2]
    have hQ_eq : dampedCollisionGainOp B k g q.2.2 / (1 + δ * g q.2.2) =
        ∫ vStar : E, ∫ ω, (truncBoltzmannKernel B k (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)) /
            dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
              (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
          (1 + δ * g q.2.2) ∂sphereSurfaceMeasure d := by
      rw [dampedCollisionGainOp_apply, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun vStar ↦ ?_)
      dsimp only; rw [← integral_div]
    have h1_le : ENNReal.ofReal (dampedCollisionGainOp B k g q.2.2 / (1 + δ * g q.2.2)) ≤
        ∫⁻ vStar : E, ∫⁻ ω, ENNReal.ofReal ((truncBoltzmannKernel B k (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)) /
            dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
              (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
          (1 + δ * g q.2.2)) ∂sphereSurfaceMeasure d := by
      rw [hQ_eq]
      refine (ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun vStar ↦
        integral_nonneg fun ω ↦ div_nonneg (div_nonneg
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
            (mul_nonneg (hg_nn _) (hg_nn _)))
          (dampedCollisionDenom_pos k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le)
          hden_pos.le)).trans ?_
      exact lintegral_mono fun vStar ↦ ofReal_integral_le_lintegral_ofReal
        (Eventually.of_forall fun ω ↦ div_nonneg (div_nonneg
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
            (mul_nonneg (hg_nn _) (hg_nn _)))
          (dampedCollisionDenom_pos k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le) hden_pos.le)
    have hT1_v_meas : Measurable (fun vStar : E ↦ ∫⁻ ω,
        ENNReal.ofReal ((K / δ) * (B (q.2.2 - vStar) ω * g vStar)) ∂sphereSurfaceMeasure d) := by
      have hmB : Measurable (fun p : E × E ↦ B (q.2.2 - p.1) p.2) :=
        hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hmg : Measurable g :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (hmB.mul (hmg.comp measurable_fst))))
    refine h1_le.trans ?_
    dsimp only [T1, T2]
    rw [← lintegral_add_left hT1_v_meas]
    refine lintegral_mono fun vStar ↦ ?_
    have hT1_ω_meas : Measurable (fun ω : E ↦
        ENNReal.ofReal ((K / δ) * (B (q.2.2 - vStar) ω * g vStar))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
        ((hB.measurable.comp (measurable_const.prodMk measurable_id)).mul measurable_const))
    rw [← lintegral_add_left hT1_ω_meas]
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (hB.nonneg _ _) (hg_nn _)))
      (mul_nonneg (inv_nonneg.mpr hlogK.le)
        (dampedEntropyDissipationIntegrand_nonneg_of_nonneg hB.nonneg k hg_nn
          ((q.2.2, vStar), ω)))]
    refine ENNReal.ofReal_le_ofReal ?_
    let a := g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)
    let b := g q.2.2
    let c := g vStar
    let D := dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
      (g (elasticPostVelStar q.2.2 vStar ω)) b c
    let w := truncBoltzmannKernel B k (q.2.2 - vStar) ω / D
    have hD_ge : 1 ≤ D := one_le_dampedCollisionDenom k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
    have hw_nn : 0 ≤ w := div_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
      (zero_le_one.trans hD_ge)
    have hw_le : w ≤ B (q.2.2 - vStar) ω :=
      (div_le_self (truncBoltzmannKernel_nonneg hB.nonneg k _ _) hD_ge).trans
        (truncBoltzmannKernel_le hB.nonneg k _ _)
    have hdiv := (div_one_add_mul_le_min_add_dissip
      (mul_pos (hg_pos (elasticPostVel q.2.2 vStar ω))
        (hg_pos (elasticPostVelStar q.2.2 vStar ω)))
      (hg_pos q.2.2) (hg_pos vStar) hK hδ).trans (add_le_add (min_le_right _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hdiv hw_nn
    have hEqL : w * (a / (1 + δ * b)) =
        truncBoltzmannKernel B k (q.2.2 - vStar) ω * a / D / (1 + δ * b) := by
      dsimp only [w]; ring
    have hEqR : w * ((K / δ) * c + (Real.log K)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) =
        w * ((K / δ) * c) + (Real.log K)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω) := by
      rw [dampedEntropyDissipationIntegrand_apply]; dsimp only [w, a, b, c, D]; ring
    rw [hEqL, hEqR] at hmul
    refine hmul.trans (add_le_add ?_ le_rfl)
    calc w * ((K / δ) * c)
        ≤ B (q.2.2 - vStar) ω * ((K / δ) * c) :=
          mul_le_mul_of_nonneg_right hw_le (mul_nonneg (by positivity) (hg_nn vStar))
      _ = (K / δ) * (B (q.2.2 - vStar) ω * c) := by ring
  have hT1_bound : (∫⁻ q in A, T1 q) ≤
      ENNReal.ofReal ((K / δ) * ∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) := by
    obtain ⟨C_A, hC_A_nn, hC_A⟩ := boltzmann_angular_global_ball_bound hB hR
    have hA_meas_fn : Measurable (boltzmannAngularIntegral B) :=
      hB.measurable.stronglyMeasurable.integral_prod_right.measurable
    have hT1_eq_A : ∀ q ∈ A, T1 q = ENNReal.ofReal (K / δ) *
        ∫⁻ vStar : E, ENNReal.ofReal
          (boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar) := fun q hq ↦ by
      have ht0 : 0 ≤ q.1 := (hA_sub hq).1.1.le
      have hshift : ∀ᵐ vStar : E ∂volume,
          Integrable (B (q.2.2 - vStar)) (sphereSurfaceMeasure d) := by
        have h1 := (measurePreserving_sub_right (volume : Measure E)
          q.2.2).quasiMeasurePreserving.ae hB.ae_integrable
        refine h1.mono fun vStar hv ↦ hv.congr ?_
        refine (ae_norm_eq_one_sphereSurfaceMeasure (d := d)).mono fun ω hω ↦ ?_
        have hneg : vStar - q.2.2 = -(q.2.2 - vStar) := by abel
        exact hB.apply_eq_of_norm_eq (vStar - q.2.2) (q.2.2 - vStar) ω ω hω hω
          (by rw [hneg, norm_neg]) (by rw [hneg, inner_neg_left, abs_neg])
      have hinner : ∀ᵐ vStar : E ∂volume,
          (∫⁻ ω, ENNReal.ofReal ((K / δ) * (B (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar))
              ∂sphereSurfaceMeasure d) =
            ENNReal.ofReal (K / δ) * ENNReal.ofReal
              (boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar) :=
        hshift.mono fun vStar hBi ↦ by
          have hfn : 0 ≤ W.S.f n q.1 q.2.1 vStar := W.S.nonneg n ht0 q.2.1 vStar
          have hmB : Measurable (fun ω : E ↦ ENNReal.ofReal (B (q.2.2 - vStar) ω)) :=
            ENNReal.continuous_ofReal.measurable.comp
              (hB.measurable.comp (measurable_const.prodMk measurable_id))
          have hrew : (fun ω : E ↦ ENNReal.ofReal ((K / δ) *
              (B (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar))) =
              fun ω ↦ ENNReal.ofReal (K / δ) *
                (ENNReal.ofReal (W.S.f n q.1 q.2.1 vStar) *
                  ENNReal.ofReal (B (q.2.2 - vStar) ω)) := funext fun ω ↦ by
            rw [ENNReal.ofReal_mul (by positivity), mul_comm (B (q.2.2 - vStar) ω),
              ENNReal.ofReal_mul hfn]
          rw [hrew, lintegral_const_mul _ (hmB.const_mul _), lintegral_const_mul _ hmB,
            ← ofReal_integral_eq_lintegral_ofReal hBi (Eventually.of_forall fun ω ↦ hB.nonneg _ _),
            ← boltzmannAngularIntegral_apply, ← ENNReal.ofReal_mul hfn, mul_comm (W.S.f n _ _ _)]
      dsimp only [T1]
      rw [lintegral_congr_ae hinner, lintegral_const_mul]
      have hmg : Measurable (W.S.f n q.1 q.2.1) :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact ENNReal.continuous_ofReal.measurable.comp
        ((hA_meas_fn.comp (measurable_const.sub measurable_id)).mul hmg)
    let L_lint : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
      ∫⁻ vStar : E, ENNReal.ofReal
        (boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar)
    have hL_lint_meas : Measurable L_lint :=
      Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        ((hA_meas_fn.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub
          measurable_snd)).mul ((W.S.meas n).comp
            (by fun_prop : Continuous fun p : (ℝ × (E × E)) × E ↦
              (p.1.1, (p.1.2.1, p.2))).measurable)))
    have hL_lint_fin : (∫⁻ q in Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R), L_lint q) < ⊤ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hL_lint_meas.aemeasurable]
      have hslice : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) R),
          (∫⁻ p in Set.univ ×ˢ B_R, L_lint (t, p)) ≤ ENNReal.ofReal (C_A * W.S.C₀) :=
        (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
          have hball := integrableOn_boltzmannLossFreq_ball (g := W.S.f n t) hB hC_A
            ((W.S.meas n).comp (measurable_const.prodMk measurable_id)) (W.S.nonneg n ht.1.le)
            (W.S.integrable_vel_moment n ht.1.le)
          have hcongr : ∀ᵐ p : E × E ∂volume.restrict (Set.univ ×ˢ B_R),
              L_lint (t, p) = ENNReal.ofReal (boltzmannLossFreq B (W.S.f n t p.1) p.2) :=
            hball.2.2.mono fun p hp ↦ by
              dsimp only [L_lint]
              rw [boltzmannLossFreq_apply, ← ofReal_integral_eq_lintegral_ofReal hp
                (Eventually.of_forall fun vStar ↦
                  mul_nonneg (hB.angularIntegral_nonneg _) (W.S.nonneg n ht.1.le p.1 vStar))]
          rw [lintegral_congr_ae hcongr,
            ← ofReal_integral_eq_lintegral_ofReal hball.1
              (Eventually.of_forall fun p ↦
                boltzmannLossFreq_nonneg hB (W.S.nonneg n ht.1.le p.1) p.2)]
          exact ENNReal.ofReal_le_ofReal (hball.2.1.trans
            (mul_le_mul_of_nonneg_left (W.S.integral_vel_moment_le n ht.1.le) hC_A_nn))
      calc (∫⁻ t in Set.Ioc (0 : ℝ) R, ∫⁻ p in Set.univ ×ˢ B_R, L_lint (t, p))
          ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (C_A * W.S.C₀) := lintegral_mono_ae hslice
        _ = ENNReal.ofReal (C_A * W.S.C₀) * ENNReal.ofReal R := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ q ∂volume.restrict A, L_lint q < ⊤ :=
      ae_restrict_of_ae_restrict_of_subset hA_cyl (ae_lt_top hL_lint_meas hL_lint_fin.ne)
    have hT1_ae : ∀ᵐ q ∂volume.restrict A,
        T1 q = ENNReal.ofReal (K / δ) * ENNReal.ofReal
          (boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) := by
      filter_upwards [ae_restrict_mem hA_meas, hae_fin] with q hq hlt
      rw [hT1_eq_A q hq]
      congr 1
      have ht0 : 0 ≤ q.1 := (hA_sub hq).1.1.le
      have hmg : Measurable (W.S.f n q.1 q.2.1) :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hint_vs : Integrable (fun vStar : E ↦
          boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar) volume := by
        refine ⟨((hA_meas_fn.comp (measurable_const.sub measurable_id)).mul
          hmg).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hrew : (fun vStar : E ↦
            ‖boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar‖ₑ) =
            fun vStar ↦ ENNReal.ofReal
              (boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar) :=
          funext fun vStar ↦ Real.eNorm_eq_ofReal (mul_nonneg (hB.angularIntegral_nonneg _)
            (W.S.nonneg n ht0 q.2.1 vStar))
        rw [hrew]; exact hlt
      rw [boltzmannLossFreq_apply, ofReal_integral_eq_lintegral_ofReal hint_vs
        (Eventually.of_forall fun vStar ↦
          mul_nonneg (hB.angularIntegral_nonneg _) (W.S.nonneg n ht0 q.2.1 vStar))]
    have hLm : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_boltzmannLossFreq_param (g := fun z : ℝ × E ↦ W.S.f n z.1 z.2) hB
          ((W.S.meas n).comp MeasurableEquiv.prodAssoc.measurable)).comp
          MeasurableEquiv.prodAssoc.symm.measurable)
    rw [lintegral_congr_ae hT1_ae, lintegral_const_mul _ hLm,
      ← ofReal_integral_eq_lintegral_ofReal hLoss_int ((ae_restrict_mem hA_meas).mono hLoss_nn),
      ← ENNReal.ofReal_mul (by positivity)]
  have hT2_bound : (∫⁻ q in A, T2 q) ≤ ENNReal.ofReal (4 * (Real.log K)⁻¹ * W.S.cD) :=
    lintegral_dampedDissip_le hB W hR (inv_nonneg.mpr hlogK.le) n hA_slab
  calc (∫⁻ q in A, ENNReal.ofReal (dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
          (1 + δ * W.S.f n q.1 q.2.1 q.2.2)))
      ≤ ∫⁻ q in A, (T1 q + T2 q) := lintegral_mono_ae ((ae_restrict_mem hA_meas).mono hpt)
    _ = (∫⁻ q in A, T1 q) + ∫⁻ q in A, T2 q := lintegral_add_left hT1_meas _
    _ ≤ ENNReal.ofReal ((K / δ) * ∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) +
          ENNReal.ofReal (4 * (Real.log K)⁻¹ * W.S.cD) := add_le_add hT1_bound hT2_bound
    _ = ENNReal.ofReal ((K / δ) * (∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) +
          4 * (Real.log K)⁻¹ * W.S.cD) :=
        (ENNReal.ofReal_add (mul_nonneg (by positivity) (setIntegral_nonneg hA_meas hLoss_nn))
          (mul_nonneg (by positivity) W.S.hcD)).symm

/-- Uniform equi-integrability of the renormalized damped gain operator
$\widetilde{Q}_{m_n}^+(f_n)/(1 + \delta f_n)$ on every exhausting box `subsolBox d m`. -/
private lemma unifEquiIntegrable_dampedGainDiv_subsolBox {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    UnifEquiIntegrable (volume.restrict (subsolBox d m)) (fun n q ↦
      dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  intro ε hε
  let K : ℝ := max 2 (Real.exp (8 * (W.S.cD + 1) / ε))
  have hK_ge2 : 2 ≤ K := le_max_left _ _
  have hK_gt1 : 1 < K := by linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt1
  have hK_diss : 4 * (Real.log K)⁻¹ * W.S.cD ≤ ε / 2 := by
    have h1 : 8 * (W.S.cD + 1) / ε ≤ Real.log K := by
      rw [← Real.log_exp (8 * (W.S.cD + 1) / ε)]
      exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    have h2 : 8 * (W.S.cD + 1) ≤ Real.log K * ε := (div_le_iff₀ hε).mp h1
    rw [show 4 * (Real.log K)⁻¹ * W.S.cD = (4 * W.S.cD) / Real.log K by ring,
      div_le_iff₀ hlogK_pos]
    nlinarith [W.S.hcD]
  have hL_equi : UnifEquiIntegrable (volume.restrict (subsolBox d m))
      (fun n q ↦ boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) := by
    obtain ⟨_, _, hLb⟩ := W.S.lossFreq_ball R hR
    have hsub : subsolBox d m ⊆ Set.Ioc 0 R ×ˢ (Set.univ ×ˢ Metric.closedBall 0 R) :=
      Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    exact unifEquiIntegrable_of_tendsto_L1
      (fun n ↦ (hLb n 0 R le_rfl hR.le).1.mono_set hsub)
      (weakBoltzmannLimit_integrableOn_lossFreq_subsolBox hB W m)
      (weakBoltzmannLimit_tendsto_L1_lossFreq hd hB W hR hR hR).1
  obtain ⟨η, hη_pos, hη⟩ := hL_equi (ε / (2 * (K / δ))) (by positivity)
  refine ⟨η, hη_pos, fun n s hs hμs ↦ ?_⟩
  let A : Set (ℝ × (E × E)) := s ∩ subsolBox d m
  have hA_meas : MeasurableSet A := hs.inter (subsolBox_measurableSet d m)
  have hA_sub : A ⊆ subsolBox d m := Set.inter_subset_right
  have hrest_eq : (volume.restrict (subsolBox d m)).restrict s = volume.restrict A := by
    rw [Measure.restrict_restrict hs]
  have hG_nn : ∀ q ∈ A, 0 ≤ dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2) := fun q hq ↦ by
    have hnn := W.S.nonneg n (hA_sub hq).1.1.le q.2.1
    exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg (W.S.idx n) hnn q.2.2)
      (by linarith [mul_nonneg hδ.le (hnn q.2.2)])
  have hL_nn : ∀ q ∈ A, 0 ≤ boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 := fun q hq ↦
    boltzmannLossFreq_nonneg hB (W.S.nonneg n (hA_sub hq).1.1.le q.2.1) q.2.2
  have hcongr_G : (∫ q in s, |dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2)| ∂volume.restrict (subsolBox d m)) =
      ∫ q in A, dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2) := by
    rw [hrest_eq]
    exact setIntegral_congr_fun hA_meas fun q hq ↦ abs_of_nonneg (hG_nn q hq)
  have hcongr_L : (∫ q in A, boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2) =
      ∫ q in s, |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2|
        ∂volume.restrict (subsolBox d m) := by
    rw [hrest_eq]
    exact setIntegral_congr_fun hA_meas fun q hq ↦ (abs_of_nonneg (hL_nn q hq)).symm
  rw [hcongr_G]
  have hdom := setIntegral_dampedGainDiv_le_lossFreq_add_dissip hB W m hK_gt1 hδ n hA_meas hA_sub
  rw [hcongr_L] at hdom
  have hL_le := hη n s hs hμs
  have hKδ : (K / δ) * (ε / (2 * (K / δ))) = ε / 2 := by
    have hpos : (0 : ℝ) < K / δ := by positivity
    field_simp
  calc (∫ q in A, dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
          (1 + δ * W.S.f n q.1 q.2.1 q.2.2))
      ≤ (K / δ) * (∫ q in s, |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2|
          ∂volume.restrict (subsolBox d m)) + 4 * (Real.log K)⁻¹ * W.S.cD := hdom
    _ ≤ (K / δ) * (ε / (2 * (K / δ))) + ε / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hL_le (by positivity)) hK_diss
    _ = ε := by linarith

/-- **Diagonal Weak $L^1$ Extraction for the Renormalized Triple**: for any weak $L^1$ Boltzmann
limit `W : WeakBoltzmannLimit B f₀` in dimension $d \ge 1$ and any $\delta > 0$, there exists a
strictly monotone subsequence `Φ` and jointly measurable, pointwise-clamped limit functions
`(Γbar, hbar, Qbar)` such that along `W.subseq Φ` they are weak $L^1$ limits on every exhausting box
`subsolBox d m` of $(\Gamma_\delta(f_n), h_\delta(f_n), \widetilde{Q}_{m_n}^+(f_n)/(1+\delta f_n))$,
together with uniform $L^1$ approximation bounds to `W.fSt`. -/
theorem weakBoltzmannLimit_exists_gamma_weak_triple {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Φ : ℕ → ℕ)
      (Γbar hbar Qbar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      StrictMono Φ ∧
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Γbar q.1 q.2.1 q.2.2) ∧
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        hbar q.1 q.2.1 q.2.2) ∧
      Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Qbar q.1 q.2.1 q.2.2) ∧
      (∀ t x v, 0 ≤ Γbar t x v ∧ (0 < t → Γbar t x v ≤ W.fSt t x v)) ∧
      (∀ t x v, 0 ≤ hbar t x v ∧ (0 < t → hbar t x v ≤ δ⁻¹ ∧ hbar t x v ≤ W.fSt t x v)) ∧
      (∀ t x v, 0 ≤ Qbar t x v) ∧
      (∀ m : ℕ,
        TendstoWeakL1 (volume.restrict (subsolBox d m))
          (fun n q ↦ boltzmannGamma δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
          (fun q ↦ Γbar q.1 q.2.1 q.2.2) ∧
        TendstoWeakL1 (volume.restrict (subsolBox d m))
          (fun n q ↦ dipernaLionsCutoff δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
          (fun q ↦ hbar q.1 q.2.1 q.2.2) ∧
        TendstoWeakL1 (volume.restrict (subsolBox d m))
          (fun n q ↦ dampedCollisionGainOp B (W.S.idx (Φ n))
              (W.S.f (Φ n) q.1 q.2.1) q.2.2 / (1 + δ * W.S.f (Φ n) q.1 q.2.1 q.2.2))
          (fun q ↦ Qbar q.1 q.2.1 q.2.2)) ∧
      (∀ m : ℕ, ∀ L : ℝ, 2 ≤ L →
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - Γbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * ((δ / 2) * L * W.S.C₀ + W.S.cLog / Real.log L) ∧
        (∫ q in subsolBox d m, |W.fSt q.1 q.2.1 q.2.2 - hbar q.1 q.2.1 q.2.2|) ≤
          ((m : ℝ) + 1) * (δ * L * W.S.C₀ + W.S.cLog / Real.log L)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_box : ℕ → Set (ℝ × (E × E)) := subsolBox d
  have hBm : ∀ m, MeasurableSet (B_box m) := subsolBox_measurableSet d
  have hBmono : Monotone B_box := subsolBox_mono d
  have hBfin : ∀ m, volume (B_box m) < ⊤ := subsolBox_measure_lt_top d
  have hB_slab : ∀ m, B_box m ⊆ Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ Set.univ := fun m ↦
    Set.prod_mono Subset.rfl (Set.subset_univ _)
  -- Step 1: Extract subsequence `Φ₁` for `Γ_δ(f_n)`
  let uΓ : ℕ → ℝ × (E × E) → ℝ := fun n q ↦ boltzmannGamma δ (W.S.f n q.1 q.2.1 q.2.2)
  have huΓ_int : ∀ m n, IntegrableOn (uΓ n) (B_box m) volume := fun m n ↦ by
    have hT : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfi : IntegrableOn (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2) (B_box m) volume :=
      ((W.weak_spacetime ((m : ℝ) + 1) hT).1 n).mono_measure
        (Measure.restrict_mono (hB_slab m) le_rfl)
    have hm : Measurable (uΓ n) := by
      simp only [uΓ, boltzmannGamma_apply]
      exact measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul (W.S.meas n))))
    exact hfi.mono' hm.aestronglyMeasurable ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
      have hnn := W.S.nonneg n hq.1.1.le q.2.1 q.2.2
      rw [Real.norm_of_nonneg (boltzmannGamma_nonneg hδ hnn)]
      exact boltzmannGamma_le_self hδ hnn)
  have hllogl_slab : ∀ (W' : WeakBoltzmannLimit B f₀) (m n : ℕ),
      IntegrableOn (fun q : ℝ × (E × E) ↦ W'.S.f n q.1 q.2.1 q.2.2 *
        |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|) (Set.Ioc 0 ((m : ℝ) + 1) ×ˢ Set.univ) volume ∧
      (∫ q in Set.Ioc 0 ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)),
        W'.S.f n q.1 q.2.1 q.2.2 * |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|) ≤
        ((m : ℝ) + 1) * W'.S.cLog := fun W' m n ↦ by
    let T : ℝ := (m : ℝ) + 1
    have hT : 0 < T := by dsimp only [T]; positivity
    have hm : Measurable (fun q : ℝ × (E × E) ↦
        W'.S.f n q.1 q.2.1 q.2.2 * |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|) :=
      (W'.S.meas n).mul (continuous_abs.measurable.comp (Real.measurable_log.comp (W'.S.meas n)))
    have hlint : (∫⁻ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
        ENNReal.ofReal (W'.S.f n q.1 q.2.1 q.2.2 * |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|)) ≤
        ENNReal.ofReal (T * W'.S.cLog) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod (fun q : ℝ × (E × E) ↦ ENNReal.ofReal
          (W'.S.f n q.1 q.2.1 q.2.2 * |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|))
          (ENNReal.continuous_ofReal.measurable.comp hm).aemeasurable]
      calc (∫⁻ t in Set.Ioc 0 T, ∫⁻ p : E × E,
              ENNReal.ofReal (W'.S.f n t p.1 p.2 * |Real.log (W'.S.f n t p.1 p.2)|))
          ≤ ∫⁻ _t in Set.Ioc 0 T, ENNReal.ofReal W'.S.cLog := lintegral_mono_ae
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
              rw [← ofReal_integral_eq_lintegral_ofReal (W'.S.llogl_int n t ht.1.le)
                (Eventually.of_forall fun p ↦
                  mul_nonneg (W'.S.nonneg n ht.1.le p.1 p.2) (abs_nonneg _))]
              exact ENNReal.ofReal_le_ofReal (W'.S.llogl_le n t ht.1.le))
        _ = ENNReal.ofReal (T * W'.S.cLog) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul W'.S.hcLog,
              mul_comm]
    refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_mem
        (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (W'.S.nonneg n hq.1.1.le q.2.1 q.2.2)
            (abs_nonneg _))])) (hlint.trans_lt ENNReal.ofReal_lt_top)
    · have hi : IntegrableOn (fun q : ℝ × (E × E) ↦
          W'.S.f n q.1 q.2.1 q.2.2 * |Real.log (W'.S.f n q.1 q.2.1 q.2.2)|)
          (Set.Ioc 0 T ×ˢ Set.univ) volume :=
        ⟨hm.aestronglyMeasurable, by
          rw [HasFiniteIntegral]
          exact lt_of_le_of_lt (lintegral_mono_ae ((ae_restrict_mem
            (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
              rw [Real.eNorm_eq_ofReal (mul_nonneg (W'.S.nonneg n hq.1.1.le q.2.1 q.2.2)
                (abs_nonneg _))])) (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
      rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hT.le W'.S.hcLog),
        ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem
          (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦
          mul_nonneg (W'.S.nonneg n hq.1.1.le q.2.1 q.2.2) (abs_nonneg _))]
      exact hlint
  have hf_slab_le : ∀ (W' : WeakBoltzmannLimit B f₀) (m n : ℕ),
      (∫ q in Set.Ioc 0 ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)),
        W'.S.f n q.1 q.2.1 q.2.2) ≤ ((m : ℝ) + 1) * W'.S.C₀ := fun W' m n ↦ by
    let T : ℝ := (m : ℝ) + 1
    have hT : 0 < T := by dsimp only [T]; positivity
    have hprod : Integrable (fun q : ℝ × (E × E) ↦ W'.S.f n q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
      have hi := (W'.weak_spacetime T hT).1 n
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hprod]
    calc (∫ t in Set.Ioc (0 : ℝ) T, ∫ p : E × E, W'.S.f n t p.1 p.2)
        ≤ ∫ _t in Set.Ioc (0 : ℝ) T, W'.S.C₀ := integral_mono_ae hprod.integral_prod_left
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ W'.S.integral_slice_le n ht.1.le)
      _ = T * W'.S.C₀ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
  have huΓ_bdd : ∀ m, ∃ C : ℝ, ∀ n, (∫ q in B_box m, |uΓ n q|) ≤ C := fun m ↦ by
    refine ⟨((m : ℝ) + 1) * W.S.C₀, fun n ↦ ?_⟩
    have hT : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfi := (W.weak_spacetime ((m : ℝ) + 1) hT).1 n
    calc (∫ q in B_box m, |uΓ n q|)
        ≤ ∫ q in B_box m, W.S.f n q.1 q.2.1 q.2.2 := integral_mono_ae (huΓ_int m n).abs
          (hfi.mono_measure (Measure.restrict_mono (hB_slab m) le_rfl))
          ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
            have hnn := W.S.nonneg n hq.1.1.le q.2.1 q.2.2
            dsimp only [uΓ]
            rw [abs_of_nonneg (boltzmannGamma_nonneg hδ hnn)]
            exact boltzmannGamma_le_self hδ hnn)
      _ ≤ ∫ q in Set.Ioc 0 ((m : ℝ) + 1) ×ˢ (Set.univ : Set (E × E)), W.S.f n q.1 q.2.1 q.2.2 :=
          setIntegral_mono_set hfi ((ae_restrict_mem
            (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦
            W.S.nonneg n hq.1.1.le q.2.1 q.2.2) (Eventually.of_forall (hB_slab m))
      _ ≤ ((m : ℝ) + 1) * W.S.C₀ := hf_slab_le W m n
  have huΓ_equi : ∀ m, UnifEquiIntegrable (volume.restrict (B_box m)) uΓ := fun m ↦ by
    have hT : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hf_equi : UnifEquiIntegrable (volume.restrict (B_box m))
        (fun n q ↦ W.S.f n q.1 q.2.1 q.2.2) := by
      refine unifEquiIntegrable_of_llogl_bound (C := ((m : ℝ) + 1) * W.S.cLog)
        (fun n ↦ ((W.weak_spacetime ((m : ℝ) + 1) hT).1 n).mono_measure
          (Measure.restrict_mono (hB_slab m) le_rfl)) (fun n ↦ ?_)
        (fun n ↦ ?_)
      · exact ((hllogl_slab W m n).1.mono_set (hB_slab m)).congr ((ae_restrict_mem (hBm m)).mono
          fun q hq ↦ by simp [abs_of_nonneg (W.S.nonneg n hq.1.1.le q.2.1 q.2.2)])
      · have hcongr : (∫ q in B_box m, |W.S.f n q.1 q.2.1 q.2.2| *
            |Real.log (|W.S.f n q.1 q.2.1 q.2.2|)|) =
            ∫ q in B_box m, W.S.f n q.1 q.2.1 q.2.2 * |Real.log (W.S.f n q.1 q.2.1 q.2.2)| :=
          setIntegral_congr_fun (hBm m) fun q hq ↦ by
            rw [abs_of_nonneg (W.S.nonneg n hq.1.1.le q.2.1 q.2.2)]
        rw [hcongr]
        exact (setIntegral_mono_set (hllogl_slab W m n).1
          ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦
            mul_nonneg (W.S.nonneg n hq.1.1.le q.2.1 q.2.2) (abs_nonneg _))
          (Eventually.of_forall (hB_slab m))).trans (hllogl_slab W m n).2
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hf_equi ε hε
    refine ⟨η, hη_pos, fun n s hs hμs ↦ ?_⟩
    calc (∫ q in s, |uΓ n q| ∂volume.restrict (B_box m))
        ≤ ∫ q in s, |W.S.f n q.1 q.2.1 q.2.2| ∂volume.restrict (B_box m) :=
          integral_mono_ae (huΓ_int m n).abs.integrableOn
            (((W.weak_spacetime ((m : ℝ) + 1) hT).1 n).mono_measure
              (Measure.restrict_mono (hB_slab m) le_rfl)).abs.integrableOn
            (ae_restrict_of_ae ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
              have hnn := W.S.nonneg n hq.1.1.le q.2.1 q.2.2
              dsimp only [uΓ]
              rw [abs_of_nonneg (boltzmannGamma_nonneg hδ hnn), abs_of_nonneg hnn]
              exact boltzmannGamma_le_self hδ hnn))
      _ ≤ ε := hη n s hs hμs
  obtain ⟨Γ_raw, Φ₁, hΓ_raw_m, hΦ₁, hΓ_lim⟩ :=
    exists_subseq_tendstoWeakL1_boxes hBm hBmono hBfin huΓ_int huΓ_bdd huΓ_equi
  let W₁ := W.subseq hΦ₁
  -- Step 2: Extract further subsequence `Φ₂` for `h_δ(f_{Φ₁ n})`
  let uh : ℕ → ℝ × (E × E) → ℝ := fun n q ↦ dipernaLionsCutoff δ (W₁.S.f n q.1 q.2.1 q.2.2)
  have huh_int : ∀ m n, IntegrableOn (uh n) (B_box m) volume := fun m n ↦ by
    have hm : Measurable (uh n) := by
      simp only [uh, dipernaLionsCutoff_apply]
      exact (W₁.S.meas n).div (measurable_const.add (measurable_const.mul (W₁.S.meas n)))
    exact (integrableOn_const (C := δ⁻¹) (hBfin m).ne).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
        have hnn := W₁.S.nonneg n hq.1.1.le q.2.1 q.2.2
        rw [Real.norm_of_nonneg (dipernaLionsCutoff_nonneg hδ hnn)]
        exact dipernaLionsCutoff_le_inv hδ hnn)
  have huh_bdd : ∀ m, ∃ C : ℝ, ∀ n, (∫ q in B_box m, |uh n q|) ≤ C := fun m ↦ by
    refine ⟨δ⁻¹ * volume.real (B_box m), fun n ↦ ?_⟩
    calc (∫ q in B_box m, |uh n q|)
        ≤ ∫ _q in B_box m, δ⁻¹ := integral_mono_ae (huh_int m n).abs
          (integrableOn_const (hBfin m).ne) ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
            have hnn := W₁.S.nonneg n hq.1.1.le q.2.1 q.2.2
            dsimp only [uh]
            rw [abs_of_nonneg (dipernaLionsCutoff_nonneg hδ hnn)]
            exact dipernaLionsCutoff_le_inv hδ hnn)
      _ = δ⁻¹ * volume.real (B_box m) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have huh_equi : ∀ m, UnifEquiIntegrable (volume.restrict (B_box m)) uh := fun m ε hε ↦ by
    refine ⟨ε * δ, mul_pos hε hδ, fun n s hs hμs ↦ ?_⟩
    have hfin : (volume.restrict (B_box m)) s < ⊤ := hμs.trans_lt ENNReal.ofReal_lt_top
    have hreal : (volume.restrict (B_box m)).real s ≤ ε * δ := by
      rw [Measure.real_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμs
    calc (∫ q in s, |uh n q| ∂volume.restrict (B_box m))
        ≤ ∫ _q in s, δ⁻¹ ∂volume.restrict (B_box m) :=
          integral_mono_ae (huh_int m n).abs.integrableOn (integrableOn_const hfin.ne)
            (ae_restrict_of_ae ((ae_restrict_mem (hBm m)).mono fun q hq ↦ by
              have hnn := W₁.S.nonneg n hq.1.1.le q.2.1 q.2.2
              dsimp only [uh]
              rw [abs_of_nonneg (dipernaLionsCutoff_nonneg hδ hnn)]
              exact dipernaLionsCutoff_le_inv hδ hnn))
      _ = (volume.restrict (B_box m)).real s * δ⁻¹ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (ε * δ) * δ⁻¹ := mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr hδ.le)
      _ = ε := by field_simp
  obtain ⟨h_raw, Φ₂, hh_raw_m, hΦ₂, hh_lim⟩ :=
    exists_subseq_tendstoWeakL1_boxes hBm hBmono hBfin huh_int huh_bdd huh_equi
  let W₂ := W₁.subseq hΦ₂
  -- Step 3: Extract further subsequence `Φ₃` for `G_n`
  let uG : ℕ → ℝ × (E × E) → ℝ := fun n q ↦
    dampedCollisionGainOp B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W₂.S.f n q.1 q.2.1 q.2.2)
  have huG_int : ∀ m n, IntegrableOn (uG n) (B_box m) volume := fun m n ↦ by
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨_, _, hGb⟩ := W₂.S.gainDiv_ball ((m : ℝ) + 1) hR
    have hsub : B_box m ⊆ Set.Ioc 0 ((m : ℝ) + 1) ×ˢ
        (Set.univ ×ˢ Metric.closedBall 0 ((m : ℝ) + 1)) :=
      Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    exact (hGb 2 (by norm_num) δ hδ n 0 ((m : ℝ) + 1) le_rfl hR.le).1.mono_set hsub
  have huG_bdd : ∀ m, ∃ C : ℝ, ∀ n, (∫ q in B_box m, |uG n q|) ≤ C := fun m ↦ by
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    obtain ⟨C_A, _, hGb⟩ := W₂.S.gainDiv_ball ((m : ℝ) + 1) hR
    have hsub : B_box m ⊆ Set.Ioc 0 ((m : ℝ) + 1) ×ˢ
        (Set.univ ×ˢ Metric.closedBall 0 ((m : ℝ) + 1)) :=
      Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl)
    refine ⟨(2 / δ) * (C_A * W₂.S.C₀ * ((m : ℝ) + 1 - 0)) +
      4 * (Real.log 2)⁻¹ * W₂.S.cD, fun n ↦ ?_⟩
    have hGb_n := hGb 2 (by norm_num) δ hδ n 0 ((m : ℝ) + 1) le_rfl hR.le
    have hcongr : (∫ q in B_box m, |uG n q|) = ∫ q in B_box m, uG n q :=
      setIntegral_congr_fun (hBm m) fun q hq ↦ abs_of_nonneg (by
        have hnn := W₂.S.nonneg n hq.1.1.le q.2.1
        exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg (W₂.S.idx n) hnn q.2.2)
          (by linarith [mul_nonneg hδ.le (hnn q.2.2)]))
    rw [hcongr]
    exact (setIntegral_mono_set hGb_n.1 ((ae_restrict_mem (measurableSet_Ioc.prod
      (MeasurableSet.univ.prod measurableSet_closedBall))).mono fun q hq ↦ by
        have hnn := W₂.S.nonneg n hq.1.1.le q.2.1
        exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg (W₂.S.idx n) hnn q.2.2)
          (by linarith [mul_nonneg hδ.le (hnn q.2.2)]))
      (Eventually.of_forall hsub)).trans hGb_n.2
  have huG_equi : ∀ m, UnifEquiIntegrable (volume.restrict (B_box m)) uG := fun m ↦
    unifEquiIntegrable_dampedGainDiv_subsolBox hd hB W₂ hδ m
  obtain ⟨Q_raw, Φ₃, hQ_raw_m, hΦ₃, hQ_lim⟩ :=
    exists_subseq_tendstoWeakL1_boxes hBm hBmono hBfin huG_int huG_bdd huG_equi
  -- Compose subsequences and clamp pointwise
  let Φ : ℕ → ℕ := Φ₁ ∘ Φ₂ ∘ Φ₃
  have hΦ : StrictMono Φ := hΦ₁.comp (hΦ₂.comp hΦ₃)
  let Γbar : ℝ → E → E → ℝ := fun t x v ↦
    if 0 < t then min (max 0 (Γ_raw (t, (x, v)))) (W.fSt t x v) else 0
  let hbar : ℝ → E → E → ℝ := fun t x v ↦
    if 0 < t then min (max 0 (h_raw (t, (x, v)))) (min δ⁻¹ (W.fSt t x v)) else 0
  let Qbar : ℝ → E → E → ℝ := fun t x v ↦ if 0 < t then max 0 (Q_raw (t, (x, v))) else 0
  have hΓ_meas : Measurable (fun q : ℝ × (E × E) ↦ Γbar q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_const.max hΓ_raw_m).min W.fSt_meas) measurable_const
  have hh_meas : Measurable (fun q : ℝ × (E × E) ↦ hbar q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_const.max hh_raw_m).min (measurable_const.min W.fSt_meas)) measurable_const
  have hQ_meas : Measurable (fun q : ℝ × (E × E) ↦ Qbar q.1 q.2.1 q.2.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_const.max hQ_raw_m) measurable_const
  have hΓ_pt : ∀ t x v, 0 ≤ Γbar t x v ∧ (0 < t → Γbar t x v ≤ W.fSt t x v) := fun t x v ↦ by
    dsimp only [Γbar]; split_ifs with ht
    · exact ⟨le_min (le_max_left _ _) (W.fSt_nn t x v), fun _ ↦ min_le_right _ _⟩
    · exact ⟨le_rfl, fun h ↦ absurd h ht⟩
  have hh_pt : ∀ t x v, 0 ≤ hbar t x v ∧ (0 < t → hbar t x v ≤ δ⁻¹ ∧ hbar t x v ≤ W.fSt t x v) :=
    fun t x v ↦ by
      dsimp only [hbar]; split_ifs with ht
      · exact ⟨le_min (le_max_left _ _) (le_min (inv_nonneg.mpr hδ.le) (W.fSt_nn t x v)),
          fun _ ↦ ⟨(min_le_right _ _).trans (min_le_left _ _),
            (min_le_right _ _).trans (min_le_right _ _)⟩⟩
      · exact ⟨le_rfl, fun h ↦ absurd h ht⟩
  have hQ_pt : ∀ t x v, 0 ≤ Qbar t x v := fun t x v ↦ by
    dsimp only [Qbar]; split_ifs; · exact le_max_left _ _
    · exact le_rfl
  have hweak_all : ∀ m : ℕ,
      TendstoWeakL1 (volume.restrict (B_box m))
        (fun n q ↦ boltzmannGamma δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ Γbar q.1 q.2.1 q.2.2) ∧
      TendstoWeakL1 (volume.restrict (B_box m))
        (fun n q ↦ dipernaLionsCutoff δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ hbar q.1 q.2.1 q.2.2) ∧
      TendstoWeakL1 (volume.restrict (B_box m))
        (fun n q ↦ dampedCollisionGainOp B (W.S.idx (Φ n))
            (W.S.f (Φ n) q.1 q.2.1) q.2.2 / (1 + δ * W.S.f (Φ n) q.1 q.2.1 q.2.2))
        (fun q ↦ Qbar q.1 q.2.1 q.2.2) := fun m ↦ by
    have hT : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hwf_m : TendstoWeakL1 (volume.restrict (B_box m))
        (fun n q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2) (fun q ↦ W.fSt q.1 q.2.1 q.2.2) := by
      have h0 := ((W.weak_spacetime ((m : ℝ) + 1) hT).comp_strictMono hΦ).restrict (hBm m)
      rwa [Measure.restrict_restrict_of_subset (hB_slab m)] at h0
    have hΓm0 := (hΓ_lim m).comp_strictMono (hΦ₂.comp hΦ₃)
    have hhm0 := (hh_lim m).comp_strictMono hΦ₃
    have hQm0 := hQ_lim m
    have hΓ_ae_nn : 0 ≤ᵐ[volume.restrict (B_box m)] Γ_raw :=
      hΓm0.ae_nonneg fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦
        boltzmannGamma_nonneg hδ (W.S.nonneg (Φ n) hq.1.1.le q.2.1 q.2.2)
    have hΓ_ae_le : Γ_raw ≤ᵐ[volume.restrict (B_box m)] fun q ↦ W.fSt q.1 q.2.1 q.2.2 :=
      hΓm0.ae_le hwf_m fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦
        boltzmannGamma_le_self hδ (W.S.nonneg (Φ n) hq.1.1.le q.2.1 q.2.2)
    have hΓ_eq : Γ_raw =ᵐ[volume.restrict (B_box m)] fun q ↦ Γbar q.1 q.2.1 q.2.2 := by
      filter_upwards [ae_restrict_mem (hBm m), hΓ_ae_nn, hΓ_ae_le] with q hq hnn hle
      dsimp only [Γbar, Pi.zero_apply] at hnn ⊢
      simp only [hq.1.1, ↓reduceIte, max_eq_right hnn, min_eq_left hle]
    have hh_ae_nn : 0 ≤ᵐ[volume.restrict (B_box m)] h_raw :=
      hhm0.ae_nonneg fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦
        dipernaLionsCutoff_nonneg hδ (W.S.nonneg (Φ n) hq.1.1.le q.2.1 q.2.2)
    have hh_ae_le : h_raw ≤ᵐ[volume.restrict (B_box m)] fun q ↦ W.fSt q.1 q.2.1 q.2.2 :=
      hhm0.ae_le hwf_m fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦ by
        have hnn : 0 ≤ W₁.S.f (Φ₂ (Φ₃ n)) q.1 q.2.1 q.2.2 :=
          W₁.S.nonneg (Φ₂ (Φ₃ n)) hq.1.1.le q.2.1 q.2.2
        dsimp only [Function.comp_apply, uh, W₁, Φ] at hnn ⊢
        rw [dipernaLionsCutoff_apply]
        exact div_le_self hnn (by linarith [mul_nonneg hδ.le hnn])
    have hh_ae_inv : h_raw ≤ᵐ[volume.restrict (B_box m)] fun _ ↦ δ⁻¹ := by
      have hconst : TendstoWeakL1 (volume.restrict (B_box m))
          (fun _ _ ↦ δ⁻¹) (fun _ ↦ δ⁻¹) :=
        ⟨fun _ ↦ integrableOn_const (hBfin m).ne, integrableOn_const (hBfin m).ne,
          fun _ _ _ ↦ tendsto_const_nhds⟩
      exact hhm0.ae_le hconst fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦
        dipernaLionsCutoff_le_inv hδ (W.S.nonneg (Φ n) hq.1.1.le q.2.1 q.2.2)
    have hh_eq : h_raw =ᵐ[volume.restrict (B_box m)] fun q ↦ hbar q.1 q.2.1 q.2.2 := by
      filter_upwards [ae_restrict_mem (hBm m), hh_ae_nn, hh_ae_inv, hh_ae_le] with q hq hnn hi hle
      dsimp only [hbar, Pi.zero_apply] at hnn ⊢
      simp only [hq.1.1, ↓reduceIte, max_eq_right hnn, min_eq_left (le_min hi hle)]
    have hQ_ae_nn : 0 ≤ᵐ[volume.restrict (B_box m)] Q_raw :=
      hQm0.ae_nonneg fun n ↦ (ae_restrict_mem (hBm m)).mono fun q hq ↦ by
        have hnn := W.S.nonneg (Φ n) hq.1.1.le q.2.1
        have h1 : 0 ≤ 1 + δ * W.S.f (Φ n) q.1 q.2.1 q.2.2 := by
          linarith [mul_nonneg hδ.le (hnn q.2.2)]
        exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg (W.S.idx (Φ n)) hnn q.2.2) h1
    have hQ_eq : Q_raw =ᵐ[volume.restrict (B_box m)] fun q ↦ Qbar q.1 q.2.1 q.2.2 := by
      filter_upwards [ae_restrict_mem (hBm m), hQ_ae_nn] with q hq hnn
      dsimp only [Qbar, Pi.zero_apply] at hnn ⊢
      simp only [hq.1.1, ↓reduceIte, max_eq_right hnn]
    exact ⟨hΓm0.congr_limit hΓ_eq, hhm0.congr_limit hh_eq, hQm0.congr_limit hQ_eq⟩
  refine ⟨Φ, Γbar, hbar, Qbar, hΦ, hΓ_meas, hh_meas, hQ_meas, hΓ_pt, hh_pt, hQ_pt, hweak_all, ?_⟩
  intro m L hL
  let T : ℝ := (m : ℝ) + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  have hwf_m : TendstoWeakL1 (volume.restrict (B_box m))
      (fun n q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2) (fun q ↦ W.fSt q.1 q.2.1 q.2.2) := by
    have h0 := ((W.weak_spacetime T hT).comp_strictMono hΦ).restrict (hBm m)
    rwa [Measure.restrict_restrict_of_subset (hB_slab m)] at h0
  obtain ⟨hΓm, hhm, _⟩ := hweak_all m
  have hΓ_err : (∫ q in B_box m, |W.fSt q.1 q.2.1 q.2.2 - Γbar q.1 q.2.1 q.2.2|) ≤
      T * ((δ / 2) * L * W.S.C₀ + W.S.cLog / Real.log L) := by
    have hcongr : (∫ q in B_box m, |W.fSt q.1 q.2.1 q.2.2 - Γbar q.1 q.2.1 q.2.2|) =
        (∫ q in B_box m, W.fSt q.1 q.2.1 q.2.2) - ∫ q in B_box m, Γbar q.1 q.2.1 q.2.2 := by
      rw [← integral_sub hwf_m.2.1 hΓm.2.1]
      exact setIntegral_congr_fun (hBm m) fun q hq ↦
        abs_of_nonneg (sub_nonneg.mpr ((hΓ_pt q.1 q.2.1 q.2.2).2 hq.1.1))
    rw [hcongr]
    have hlim := hwf_m.tendsto_integral.sub hΓm.tendsto_integral
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [← integral_sub (hwf_m.1 n) (hΓm.1 n)]
    let g_n : ℝ × (E × E) → ℝ := fun q ↦ if 0 < q.1 then W.S.f (Φ n) q.1 q.2.1 q.2.2 else 0
    have hgn_m : Measurable g_n :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (W.S.meas (Φ n)) measurable_const
    have hgn_nn : ∀ q, 0 ≤ g_n q := fun q ↦ by
      dsimp only [g_n]; split_ifs with h; · exact W.S.nonneg (Φ n) h.le q.2.1 q.2.2
      · exact le_rfl
    have hgn_eq : g_n =ᵐ[volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))]
        fun q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2 :=
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
        simp [g_n, hq.1.1]
    have hgn_int : IntegrableOn g_n (Set.Ioc 0 T ×ˢ Set.univ) volume :=
      ((W.weak_spacetime T hT).1 (Φ n)).congr hgn_eq.symm
    have hgn_le : (∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)), g_n q) ≤ T * W.S.C₀ := by
      rw [integral_congr_ae hgn_eq]; exact hf_slab_le W m (Φ n)
    have hgn_log : IntegrableOn (fun q ↦ g_n q * |Real.log (g_n q)|)
        (Set.Ioc 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)), g_n q * |Real.log (g_n q)|) ≤
          T * W.S.cLog := by
      have hleq : (fun q ↦ g_n q * |Real.log (g_n q)|) =ᵐ[volume.restrict
          (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))]
          fun q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2 * |Real.log (W.S.f (Φ n) q.1 q.2.1 q.2.2)| :=
        hgn_eq.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq]
      refine ⟨(hllogl_slab W m (Φ n)).1.congr hleq.symm, ?_⟩
      rw [integral_congr_ae hleq]; exact (hllogl_slab W m (Φ n)).2
    have hbound := integral_sub_boltzmannGamma_le hL hδ hgn_m hgn_nn hgn_int hgn_le
      hgn_log.1 hgn_log.2
    have hEq_box : (∫ q in B_box m,
        (W.S.f (Φ n) q.1 q.2.1 q.2.2 - boltzmannGamma δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))) =
        ∫ q in B_box m, (g_n q - boltzmannGamma δ (g_n q)) :=
      setIntegral_congr_fun (hBm m) fun q hq ↦ by simp [g_n, hq.1.1]
    rw [hEq_box]
    calc (∫ q in B_box m, (g_n q - boltzmannGamma δ (g_n q)))
        ≤ ∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)), (g_n q - boltzmannGamma δ (g_n q)) :=
          setIntegral_mono_set hbound.1 (Eventually.of_forall fun q ↦
            sub_nonneg.mpr (boltzmannGamma_le_self hδ (hgn_nn q)))
            (Eventually.of_forall (hB_slab m))
      _ ≤ (δ / 2) * L * (T * W.S.C₀) + (T * W.S.cLog) / Real.log L := hbound.2
      _ = T * ((δ / 2) * L * W.S.C₀ + W.S.cLog / Real.log L) := by ring
  have hh_err : (∫ q in B_box m, |W.fSt q.1 q.2.1 q.2.2 - hbar q.1 q.2.1 q.2.2|) ≤
      T * (δ * L * W.S.C₀ + W.S.cLog / Real.log L) := by
    have hcongr : (∫ q in B_box m, |W.fSt q.1 q.2.1 q.2.2 - hbar q.1 q.2.1 q.2.2|) =
        (∫ q in B_box m, W.fSt q.1 q.2.1 q.2.2) - ∫ q in B_box m, hbar q.1 q.2.1 q.2.2 := by
      rw [← integral_sub hwf_m.2.1 hhm.2.1]
      exact setIntegral_congr_fun (hBm m) fun q hq ↦
        abs_of_nonneg (sub_nonneg.mpr ((hh_pt q.1 q.2.1 q.2.2).2 hq.1.1).2)
    rw [hcongr]
    have hlim := hwf_m.tendsto_integral.sub hhm.tendsto_integral
    refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [← integral_sub (hwf_m.1 n) (hhm.1 n)]
    let g_n : ℝ × (E × E) → ℝ := fun q ↦ if 0 < q.1 then W.S.f (Φ n) q.1 q.2.1 q.2.2 else 0
    have hgn_m : Measurable g_n :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (W.S.meas (Φ n)) measurable_const
    have hgn_nn : ∀ q, 0 ≤ g_n q := fun q ↦ by
      dsimp only [g_n]; split_ifs with h; · exact W.S.nonneg (Φ n) h.le q.2.1 q.2.2
      · exact le_rfl
    have hgn_eq : g_n =ᵐ[volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))]
        fun q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2 :=
      (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
        simp [g_n, hq.1.1]
    have hgn_int : IntegrableOn g_n (Set.Ioc 0 T ×ˢ Set.univ) volume :=
      ((W.weak_spacetime T hT).1 (Φ n)).congr hgn_eq.symm
    have hgn_le : (∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)), g_n q) ≤ T * W.S.C₀ := by
      rw [integral_congr_ae hgn_eq]; exact hf_slab_le W m (Φ n)
    have hgn_log : IntegrableOn (fun q ↦ g_n q * |Real.log (g_n q)|)
        (Set.Ioc 0 T ×ˢ Set.univ) volume ∧
        (∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)), g_n q * |Real.log (g_n q)|) ≤
          T * W.S.cLog := by
      have hleq : (fun q ↦ g_n q * |Real.log (g_n q)|) =ᵐ[volume.restrict
          (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))]
          fun q ↦ W.S.f (Φ n) q.1 q.2.1 q.2.2 * |Real.log (W.S.f (Φ n) q.1 q.2.1 q.2.2)| :=
        hgn_eq.mono fun q hq ↦ by dsimp only at hq ⊢; rw [hq]
      refine ⟨(hllogl_slab W m (Φ n)).1.congr hleq.symm, ?_⟩
      rw [integral_congr_ae hleq]; exact (hllogl_slab W m (Φ n)).2
    have hbound := integral_sub_dipernaLionsCutoff_le hL hδ hgn_m hgn_nn hgn_int hgn_le
      hgn_log.1 hgn_log.2
    have hEq_box : (∫ q in B_box m,
        (W.S.f (Φ n) q.1 q.2.1 q.2.2 - dipernaLionsCutoff δ (W.S.f (Φ n) q.1 q.2.1 q.2.2))) =
        ∫ q in B_box m, (g_n q - dipernaLionsCutoff δ (g_n q)) :=
      setIntegral_congr_fun (hBm m) fun q hq ↦ by simp [g_n, hq.1.1]
    rw [hEq_box]
    calc (∫ q in B_box m, (g_n q - dipernaLionsCutoff δ (g_n q)))
        ≤ ∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
            (g_n q - dipernaLionsCutoff δ (g_n q)) :=
          setIntegral_mono_set hbound.1 (Eventually.of_forall fun q ↦
            sub_dipernaLionsCutoff_nonneg hδ (hgn_nn q))
            (Eventually.of_forall (hB_slab m))
      _ ≤ δ * L * (T * W.S.C₀) + (T * W.S.cLog) / Real.log L := hbound.2
      _ = T * (δ * L * W.S.C₀ + W.S.cLog / Real.log L) := by ring
  exact ⟨hΓ_err, hh_err⟩

end GammaWeakTriple

end MeasureTheory
