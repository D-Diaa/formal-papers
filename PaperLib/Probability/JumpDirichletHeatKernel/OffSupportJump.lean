module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpMollification
public import PaperLib.Probability.JumpDirichletHeatKernel.SteklovHeatKernel
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Whole-Space and Ikeda–Watanabe Off-Support Jump Limits

Establishes the two off-support small-time heat-kernel jump limits needed for the weak caloric
equation:
1. `ProbabilityTheory.tendsto_wholeSpace_offSupport_heatKernel`: exact whole-space limit
   $\delta^{-1} \iint \psi(x)(1 - \chi_0(y))\,p(\delta, x, y) \to
   \iint \psi(x)(1 - \chi_0(y))\,J(x, y)$ via conservativeness of $p$.
2. `ProbabilityTheory.eventually_ge_ikedaWatanabe_complement`: eventual complement lower bound
   $\iint_{D \times V} \psi(x)\,J(x, y) - \tau \le
   \delta^{-1} \iint_{D \times V} \psi(x)\,p(\delta, x, y)$
   via the Ikeda–Watanabe formula on an inner ball $U_0 \Subset D$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section OffSupportJumpLimit

/-- Exact whole-space off-support jump limit: for compactly supported Lipschitz $\psi \ge 0$ and
$0 \le \chi_0 \le 1$ equal to $1$ on $\mathrm{tsupport}(\psi)$,
$$\delta^{-1} \iint_{\mathbb{R}^d \times \mathbb{R}^d} \psi(x)(1 - \chi_0(y)) p(\delta, x, y)
\xrightarrow{\delta \downarrow 0} \iint_{\mathbb{R}^d \times \mathbb{R}^d}
\psi(x)(1 - \chi_0(y)) J(x, y).$$ -/
theorem tendsto_wholeSpace_offSupport_heatKernel {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {Kψ Kχ : ℝ≥0} {ψ χ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_supp : HasCompactSupport ψ) (hχ_supp : HasCompactSupport χ₀)
    (hψ_lip : LipschitzWith Kψ ψ) (hχ_lip : LipschitzWith Kχ χ₀)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hχ_bd : ∀ y, 0 ≤ χ₀ y ∧ χ₀ y ≤ 1)
    (hχ_one : ∀ x ∈ tsupport ψ, χ₀ x = 1)
    (hsep : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume)) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume))) := by
  have hp_eq : pD Set.univ = p := hsys.killedFamily.pD_univ
  have hψt := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hκ.symm x y
  have hlim := hsys.tendsto_dirichletForm isOpen_univ hψ_supp hχ_supp hψ_lip hχ_lip
    (subset_univ _) (subset_univ _)
  have hrhs : (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ Set.univ ψ χ₀ =
      ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) := by
    have hψ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
      Set.univ hψ_supp hψ_lip
    have hχ_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
      Set.univ hχ_supp hχ_lip
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψt hκ hψ_dom hχ_dom,
      Set.univ_prod_univ, setIntegral_univ]
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have hswap : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.2 * (1 - χ₀ q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) := by
      have hcomp : Integrable ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2) ∘ Prod.swap)
          (volume.prod volume) :=
        (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hsep
      refine hcomp.congr (ae_of_all _ fun q ↦ ?_)
      dsimp only [Function.comp_apply, Prod.swap]
      rw [hJ_symm q.2 q.1]
    have hswap_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ q.2 * (1 - χ₀ q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) := by
      have hcomp := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      rw [← hcomp]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only [Prod.swap]; rw [hJ_symm q.2 q.1]
    have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (ψ q.1 - ψ q.2) * (χ₀ q.1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 =
        ψ q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 +
          ψ q.2 * (1 - χ₀ q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2 := fun q ↦ by
      by_cases h1 : q.1 ∈ tsupport ψ
      · by_cases h2 : q.2 ∈ tsupport ψ
        · rw [hχ_one q.1 h1, hχ_one q.2 h2]; ring
        · rw [hχ_one q.1 h1, image_eq_zero_of_notMem_tsupport h2]; ring
      · by_cases h2 : q.2 ∈ tsupport ψ
        · rw [hχ_one q.2 h2, image_eq_zero_of_notMem_tsupport h1]; ring
        · rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]; ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hsep hswap, hswap_eq]
    ring
  rw [hrhs] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  congr 1
  rw [setIntegral_univ, hp_eq]
  have hp_amb := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hψ_int : Integrable ψ volume := hψ_lip.continuous.integrable_of_hasCompactSupport hψ_supp
  have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ q.1 * (1 - χ₀ q.2) * p δ q.1 q.2) (volume.prod volume) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.1 * (1 - χ₀ q.2) * p δ q.1 q.2) :=
      ((hψ_lip.continuous.measurable.comp measurable_fst).mul
        (measurable_const.sub (hχ_lip.continuous.measurable.comp measurable_snd))).mul
        (hp_amb.measurable.comp (measurable_const.prodMk measurable_id))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
      fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mul_nonneg (mul_nonneg (hψ_nn q.1) (by linarith [(hχ_bd q.2).2]))
          (hp_amb.nonneg hδ q.1 q.2))]
    rw [lintegral_prod (fun q ↦ ENNReal.ofReal (ψ q.1 * (1 - χ₀ q.2) * p δ q.1 q.2))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (ψ x * (1 - χ₀ y) * p δ x y) ≤ ENNReal.ofReal (ψ x) :=
      fun x ↦ by
        have hle : ∀ y, ENNReal.ofReal (ψ x * (1 - χ₀ y) * p δ x y) ≤
            ENNReal.ofReal (ψ x) * ENNReal.ofReal (p δ x y) := fun y ↦ by
          rw [← ENNReal.ofReal_mul (hψ_nn x)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ψ x * (1 - χ₀ y) ≤ ψ x :=
            mul_le_of_le_one_right (hψ_nn x) (show 1 - χ₀ y ≤ 1 by linarith [(hχ_bd y).1])
          exact mul_le_mul_of_nonneg_right h1 (hp_amb.nonneg hδ x y)
        calc ∫⁻ y, ENNReal.ofReal (ψ x * (1 - χ₀ y) * p δ x y)
            ≤ ∫⁻ y, ENNReal.ofReal (ψ x) * ENNReal.ofReal (p δ x y) := lintegral_mono hle
          _ = ENNReal.ofReal (ψ x) * ∫⁻ y, ENNReal.ofReal (p δ x y) :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (hp_amb.measurable.comp (measurable_const.prodMk
                  (measurable_const.prodMk measurable_id))))
          _ = ENNReal.ofReal (ψ x) * ENNReal.ofReal (∫ y, p δ x y) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hp_amb.integrable hδ x)
                (ae_of_all _ fun y ↦ hp_amb.nonneg hδ x y)]
          _ = ENNReal.ofReal (ψ x) := by
              have hcons : ∫ y, p δ x y = 1 := by
                have h0 := hsys.killedFamily.conservative hδ x
                simpa only [survivalProb_apply, setIntegral_univ] using h0
              rw [hcons, ENNReal.ofReal_one, mul_one]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * (1 - χ₀ y) * p δ x y)
        ≤ ∫⁻ x, ENNReal.ofReal (ψ x) := lintegral_mono hrow
      _ = ENNReal.ofReal (∫ x, ψ x) :=
          (ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ hψ_nn)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [integral_prod _ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ψ
  · have hcons : ∫ y, p δ x y = 1 := by
      have h0 := hsys.killedFamily.conservative hδ x
      simpa only [survivalProb_apply, setIntegral_univ] using h0
    have hp_int := hp_amb.integrable hδ x
    have hpχ_int : Integrable (fun y ↦ p δ x y * χ₀ y) volume := by
      refine hp_int.mono' ((hp_amb.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).mul
          hχ_lip.continuous.measurable).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hp_amb.nonneg hδ x y) (hχ_bd y).1)]
      exact mul_le_of_le_one_right (hp_amb.nonneg hδ x y) (hχ_bd y).2
    calc ψ x * (χ₀ x - ∫ y in Set.univ, p δ x y * χ₀ y)
        = ψ x * ((∫ y, p δ x y) - ∫ y, p δ x y * χ₀ y) := by
          rw [hχ_one x hx, setIntegral_univ, hcons]
      _ = ∫ y, ψ x * (p δ x y - p δ x y * χ₀ y) := by
          rw [← integral_sub hp_int hpχ_int, ← integral_const_mul]
      _ = ∫ y, ψ (x, y).1 * (1 - χ₀ (x, y).2) * p δ (x, y).1 (x, y).2 :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    simp

/-- Ikeda–Watanabe complement lower bound (Term B): for open $D \supseteq B(x_0, R)$, $0 < r_1 < R
< K$, $V = D^c \cap B(x_0, K)$, and compactly supported Lipschitz $\psi \ge 0$ with
$\mathrm{tsupport}(\psi) \subseteq B(x_0, r_1)$, eventually as $\delta \downarrow 0$,
$$\iint_{D \times V} \psi(x) J(x, y) - \tau \le \delta^{-1} \iint_{D \times V} \psi(x) p(\delta,
x, y).$$ -/
theorem eventually_ge_ikedaWatanabe_complement {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₁ R K : ℝ}
    (hr₁R : r₁ < R) (hball : Metric.ball x₀ R ⊆ D)
    {Kψ : ℝ≥0} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_supp : HasCompactSupport ψ) (hψ_lip : LipschitzWith Kψ ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_sub : tsupport ψ ⊆ Metric.ball x₀ r₁)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ q in D ×ˢ (Dᶜ ∩ Metric.ball x₀ K),
          ψ q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) - τ ≤
        δ⁻¹ * ∫ q in D ×ˢ (Dᶜ ∩ Metric.ball x₀ K),
          ψ q.1 * p δ q.1 q.2 ∂(volume.prod volume) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hψt := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hψt hκ
  have hJ_nn := stableLikeJumpKernel_nonneg hψt hκ
  let V : Set (EuclideanSpace ℝ (Fin d)) := Dᶜ ∩ Metric.ball x₀ K
  have hV_meas : MeasurableSet V := hD.measurableSet.compl.inter Metric.isOpen_ball.measurableSet
  have hV_fin : volume V ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  let r_m : ℝ := (r₁ + R) / 2
  have hr₁m : r₁ < r_m := by dsimp only [r_m]; linarith
  have hrmR : r_m < R := by dsimp only [r_m]; linarith
  let U₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r_m
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hU₀_meas : MeasurableSet U₀ := hU₀_open.measurableSet
  have hU₀_sub : U₀ ⊆ D := (Metric.ball_subset_ball hrmR.le).trans hball
  have hU₀_fin : volume U₀ ≠ ⊤ := measure_ball_lt_top.ne
  have hpU₀ := hsys.killedFamily.isSymmetricSubMarkovDensity hU₀_open
  have hdisj : Disjoint U₀ V :=
    (disjoint_compl_right.mono_right inter_subset_left).mono_left hU₀_sub
  have hIW := hsys.ikedaWatanabe isOpen_univ hU₀_open (subset_univ U₀) hV_meas hV_meas subset_rfl
    (subset_univ V) hdisj
  rw [hsys.killedFamily.pD_univ] at hIW
  -- Uniform upper bound M_J on J(z, w) for z ∈ U₀ and w ∈ V (since ‖z - w‖ ≥ R - r_m > 0).
  obtain ⟨L₃, L₄, ρ, hκ_ex⟩ := hκ
  obtain ⟨M_J, hMJ_pos, hMJ⟩ : ∃ M_J > 0, ∀ z ∈ U₀, ∀ w ∈ V,
      stableLikeJumpKernel β α ψp κ z w ≤ M_J := by
    let δ₀ : ℝ := R - r_m
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hrmR
    have hrad_bd := stableLikeRadialProfile_antitoneOn d hsys.admissible.alpha_pos.le hψt
    refine ⟨L₃ * stableLikeRadialProfile β d α ψp δ₀ + 1,
      by positivity [hκ_ex.L₃_pos, stableLikeRadialProfile_nonneg d α hψt δ₀],
      fun z hz w hw ↦ ?_⟩
    have hdist : δ₀ ≤ ‖z - w‖ := by
      have hw_not : w ∉ Metric.ball x₀ R := fun hm ↦ hw.1 (hball hm)
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hw_not
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri : ‖w - x₀‖ ≤ ‖z - w‖ + ‖z - x₀‖ := by
        have heq : w - x₀ = -(z - w) + (z - x₀) := by abel
        rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
      dsimp only [δ₀]; linarith
    have h1 := (stableLikeJumpKernel_bounds hψt hκ_ex z w).2
    have h2 : stableLikeRadialProfile β d α ψp ‖z - w‖ ≤ stableLikeRadialProfile β d α ψp δ₀ :=
      hrad_bd hδ₀ (hδ₀.trans_le hdist) hdist
    have h3 := mul_le_mul_of_nonneg_left h2 hκ_ex.L₃_pos.le
    linarith
  obtain ⟨Mψ, hMψ⟩ := hψ_supp.exists_bound_of_continuous hψ_lip.continuous
  let Mψ₀ : ℝ := max Mψ 1
  have hMψ₀_pos : 0 < Mψ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ∀ x, ψ x ≤ Mψ₀ := fun x ↦ (le_abs_self _).trans ((hMψ x).trans (le_max_left _ _))
  -- Shrink L² errors of P_u 1_V and P^{U₀}_s ψ.
  let c₁ : ℝ := (Mψ₀ * volume.real U₀ + 1) * (M_J * Real.sqrt (volume.real V)) + 1
  let c₂ : ℝ := M_J * volume.real V * Real.sqrt (volume.real U₀) + 1
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hlim_V := tendsto_ambientSemigroup_l2_indicator hsys hV_meas hV_fin
  have hlim_ψ := tendsto_killedSemigroup_l2_of_lipschitz hsys hU₀_open hψ_supp hψ_lip
    (hψ_sub.trans (Metric.ball_subset_ball hr₁m.le))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_V
    ((τ / (2 * c₁)) ^ 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_ψ
    ((τ / (2 * c₂)) ^ 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos hδ₂_pos)] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt1 : δ < δ₁ := hδ.2.trans_le (min_le_left _ _)
  have hδ_lt2 : δ < δ₂ := hδ.2.trans_le (min_le_right _ _)
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∫ w in V, stableLikeJumpKernel β α ψp κ z w
  let Hu : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u z ↦
    ∫ w in V, stableLikeJumpKernel β α ψp κ z w * transitionProb p u w V volume
  have hV_J_int : ∀ z ∈ U₀, IntegrableOn (fun w ↦ stableLikeJumpKernel β α ψp κ z w) V volume :=
    fun z hz ↦ by
      refine (integrableOn_const (C := M_J) hV_fin).mono'
        (hJ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV_meas] with w hw
      rw [Real.norm_of_nonneg (hJ_nn z w)]; exact hMJ z hz w hw
  have hH_le : ∀ z ∈ U₀, H z ≤ M_J * volume.real V := fun z hz ↦ by
    calc H z ≤ ∫ _w in V, M_J := setIntegral_mono_on (hV_J_int z hz) (integrableOn_const hV_fin)
            hV_meas (fun w hw ↦ hMJ z hz w hw)
      _ = M_J * volume.real V := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have htr_meas_of : ∀ {u : ℝ},
      Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ transitionProb p u w V volume) := fun {u} ↦ by
    have hsm : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p u q.1 q.2) :=
      (hp.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := volume.restrict V)).measurable
  have hVu_int_of : ∀ {u : ℝ}, 0 < u → ∀ z ∈ U₀, IntegrableOn
      (fun w ↦ stableLikeJumpKernel β α ψp κ z w * transitionProb p u w V volume) V volume :=
    fun hu z hz ↦ by
      refine (integrableOn_const (C := M_J) hV_fin).mono'
        ((hJ_meas.comp (measurable_const.prodMk measurable_id)).mul
          htr_meas_of).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV_meas] with w hw
      rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg hu w V))]
      exact (mul_le_of_le_one_right (hJ_nn z w) (hp.transitionProb_le_one hu w V)).trans
        (hMJ z hz w hw)
  have hHu_le_H : ∀ {u : ℝ}, 0 < u → ∀ z ∈ U₀, Hu u z ≤ H z := fun hu z hz ↦
    setIntegral_mono_on (hVu_int_of hu z hz) (hV_J_int z hz) hV_meas fun w _ ↦
      mul_le_of_le_one_right (hJ_nn z w) (hp.transitionProb_le_one hu w V)
  have hH_sub : ∀ u ∈ Ioo 0 δ, ∀ z ∈ U₀, H z - Hu u z ≤ τ / (2 * (Mψ₀ * volume.real U₀ + 1)) := by
    intro u hu z hz
    have hdiff_eq : H z - Hu u z = ∫ w in V, stableLikeJumpKernel β α ψp κ z w *
        (1 - transitionProb p u w V volume) := by
      dsimp only [H, Hu]; rw [← integral_sub (hV_J_int z hz) (hVu_int_of hu.1 z hz)]
      exact setIntegral_congr_fun hV_meas fun w _ ↦ by ring
    rw [hdiff_eq]
    have hl2_u : ∫ w, (killedSemigroupOp pD Set.univ u (V.indicator (fun _ ↦ (1 : ℝ))) w -
        V.indicator (fun _ ↦ (1 : ℝ)) w) ^ 2 < (τ / (2 * c₁)) ^ 2 := by
      have hdist_u : dist u 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans hδ_lt1
      have hres := hδ₁ hu.1 hdist_u
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hres
    have htr_eq : ∀ w ∈ V, 1 - transitionProb p u w V volume =
        V.indicator (fun _ ↦ (1 : ℝ)) w -
          killedSemigroupOp pD Set.univ u (V.indicator (fun _ ↦ (1 : ℝ))) w := fun w hw ↦ by
      rw [Set.indicator_of_mem hw, killedSemigroup_of_pos hu.1, hsys.killedFamily.pD_univ,
        setIntegral_univ]
      congr 1
      rw [transitionProb_apply, ← integral_indicator hV_meas]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ V <;> simp [hy]
    have hdiff_sq_int : IntegrableOn
        (fun w ↦ (1 - transitionProb p u w V volume) ^ 2) V volume := by
      refine (integrableOn_const (C := 1) hV_fin).mono'
        ((measurable_const.sub htr_meas_of).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV_meas] with w _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h0 := hp.transitionProb_nonneg hu.1 w V
      have h1 := hp.transitionProb_le_one hu.1 w V
      nlinarith
    have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict V) := by
      rw [memLp_two_iff_integrable_sq measurable_const.aestronglyMeasurable]
      exact integrableOn_const hV_fin
    have hg_meas : Measurable (fun w ↦ 1 - transitionProb p u w V volume) :=
      measurable_const.sub htr_meas_of
    have hg_mem : MemLp (fun w ↦ 1 - transitionProb p u w V volume) 2 (volume.restrict V) :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hdiff_sq_int
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1_mem hg_mem
    have hsq_le : ∫ w in V, (1 - transitionProb p u w V volume) ^ 2 ≤ (τ / (2 * c₁)) ^ 2 := by
      have hsub_int : Integrable (fun w ↦ (killedSemigroupOp pD Set.univ u
          (V.indicator (fun _ ↦ (1 : ℝ))) w - V.indicator (fun _ ↦ (1 : ℝ)) w) ^ 2) volume := by
        have hg_m : Measurable (V.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hV_meas
        have hg2 : IntegrableOn
            (fun w ↦ (V.indicator (fun _ ↦ (1 : ℝ)) w) ^ 2) Set.univ volume := by
          rw [integrableOn_univ]
          exact ((integrableOn_const (C := (1 : ℝ)) hV_fin).integrable_indicator hV_meas).congr
            (ae_of_all _ fun w ↦ by by_cases hw : w ∈ V <;> simp [hw])
        have hP2 := (killedSemigroup_l2_contraction
          (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ) hu.1.le hg_m hg2).1
        rw [integrableOn_univ] at hP2 hg2
        refine ((hP2.add hg2).const_mul 2).mono'
          (((measurable_killedSemigroup (hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ)
            u hg_m).sub hg_m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (killedSemigroupOp pD Set.univ u (V.indicator (fun _ ↦ (1 : ℝ))) w +
          V.indicator (fun _ ↦ (1 : ℝ)) w)]
      calc ∫ w in V, (1 - transitionProb p u w V volume) ^ 2
          = ∫ w in V, (killedSemigroupOp pD Set.univ u (V.indicator (fun _ ↦ (1 : ℝ))) w -
              V.indicator (fun _ ↦ (1 : ℝ)) w) ^ 2 :=
            setIntegral_congr_fun hV_meas fun w hw ↦ by rw [htr_eq w hw]; ring
        _ ≤ ∫ w, (killedSemigroupOp pD Set.univ u (V.indicator (fun _ ↦ (1 : ℝ))) w -
              V.indicator (fun _ ↦ (1 : ℝ)) w) ^ 2 :=
            setIntegral_le_integral hsub_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ ≤ (τ / (2 * c₁)) ^ 2 := hl2_u.le
    have hL1_le : ∫ w in V, (1 - transitionProb p u w V volume) ≤
        Real.sqrt (volume.real V) * (τ / (2 * c₁)) := by
      have h1 : (∫ w in V, (1 - transitionProb p u w V volume)) ^ 2 ≤
          volume.real V * (τ / (2 * c₁)) ^ 2 := by
        have hones : ∫ _w in V, ((1 : ℝ) ^ 2) = volume.real V := by
          rw [setIntegral_const, smul_eq_mul]; ring
        have hmul1 : (∫ w in V, (1 : ℝ) * (1 - transitionProb p u w V volume)) =
            ∫ w in V, (1 - transitionProb p u w V volume) := by simp_rw [one_mul]
        rw [hmul1, hones] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg)
      have h2 : (∫ w in V, (1 - transitionProb p u w V volume)) ^ 2 ≤
          (Real.sqrt (volume.real V) * (τ / (2 * c₁))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; exact h1
      exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    have hmul_int : IntegrableOn (fun w ↦ M_J * (1 - transitionProb p u w V volume)) V volume := by
      refine (integrableOn_const (C := M_J) hV_fin).mono'
        (measurable_const.mul (measurable_const.sub htr_meas_of)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hV_meas] with w _
      have h0 := hp.transitionProb_nonneg hu.1 w V
      have h1 := hp.transitionProb_le_one hu.1 w V
      rw [Real.norm_of_nonneg (mul_nonneg hMJ_pos.le (by linarith))]
      nlinarith
    calc ∫ w in V, stableLikeJumpKernel β α ψp κ z w * (1 - transitionProb p u w V volume)
        ≤ ∫ w in V, M_J * (1 - transitionProb p u w V volume) :=
          setIntegral_mono_on (((hV_J_int z hz).sub (hVu_int_of hu.1 z hz)).congr_fun
              (fun w _ ↦ by dsimp only [Pi.sub_apply]; ring) hV_meas)
            hmul_int hV_meas fun w hw ↦
              mul_le_mul_of_nonneg_right (hMJ z hz w hw)
                (sub_nonneg.mpr (hp.transitionProb_le_one hu.1 w V))
      _ = M_J * ∫ w in V, (1 - transitionProb p u w V volume) := integral_const_mul _ _
      _ ≤ M_J * (Real.sqrt (volume.real V) * (τ / (2 * c₁))) :=
          mul_le_mul_of_nonneg_left hL1_le hMJ_pos.le
      _ ≤ τ / (2 * (Mψ₀ * volume.real U₀ + 1)) := by
          have hpos : 0 < Mψ₀ * volume.real U₀ + 1 := by positivity
          have hden : (Mψ₀ * volume.real U₀ + 1) * (M_J * Real.sqrt (volume.real V)) ≤ c₁ * 1 := by
            dsimp only [c₁]; linarith
          have hmul : M_J * (Real.sqrt (volume.real V) * (τ / (2 * c₁))) =
              (M_J * Real.sqrt (volume.real V) / c₁) * (τ / 2) := by field_simp [hc₁_pos.ne']
          have hrhs : τ / (2 * (Mψ₀ * volume.real U₀ + 1)) =
              (1 / (Mψ₀ * volume.real U₀ + 1)) * (τ / 2) := by field_simp [hpos.ne']
          rw [hmul, hrhs]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ hc₁_pos hpos]
          linarith
  -- Step 2: Identify I_J on U₀ and lower bound each time slice s ∈ (0, δ).
  let I_J : ℝ := ∫ q in D ×ˢ V, ψ q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2
    ∂(volume.prod volume)
  have hIJ_eq : I_J = ∫ z in U₀, ψ z * H z := by
    have hsep_J : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2) (D ×ˢ V) (volume.prod volume) := by
      have hsub := integrable_separated_mul_jumpKernel hsys.admissible (x₀ := x₀) (r₁ := r₁)
        (r₂ := R) (g := V.indicator (fun _ ↦ (1 : ℝ))) hr₁R hMψ₀_pos.le zero_le_one
        hψ_lip.continuous.measurable
        ((measurable_const (a := (1 : ℝ))).indicator hV_meas)
        (fun x ↦ by rw [abs_of_nonneg (hψ_nn x)]; exact hψ_le x)
        (fun y ↦ by by_cases hy : y ∈ V <;> simp [hy])
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ_sub hm)))
        (fun y hy ↦ Set.indicator_of_notMem (s := V) (fun hv ↦ hv.1 (hball hy)) _)
      refine hsub.integrableOn.congr_fun (fun q hq ↦ ?_) (hD.measurableSet.prod hV_meas)
      dsimp only; rw [Set.indicator_of_mem hq.2, mul_one]
    rw [IntegrableOn, ← Measure.prod_restrict] at hsep_J
    dsimp only [I_J]
    rw [← Measure.prod_restrict, integral_prod _ hsep_J]
    have h1 : ∫ z in D, ∫ w in V, ψ z * stableLikeJumpKernel β α ψp κ z w =
        ∫ z in U₀, ∫ w in V, ψ z * stableLikeJumpKernel β α ψp κ z w := by
      rw [← Set.inter_eq_right.mpr hU₀_sub, ← setIntegral_indicator hU₀_meas]
      refine setIntegral_congr_fun hD.measurableSet fun z _ ↦ ?_
      by_cases hzu : z ∈ U₀
      · rw [Set.indicator_of_mem hzu]
      · have hnot : z ∉ tsupport ψ := fun hm ↦ hzu (Metric.ball_subset_ball hr₁m.le (hψ_sub hm))
        rw [Set.indicator_of_notMem hzu, image_eq_zero_of_notMem_tsupport hnot]
        simp
    rw [h1]
    exact setIntegral_congr_fun hU₀_meas fun z _ ↦ integral_const_mul _ _
  have hslice_ge : ∀ s ∈ Ioo 0 δ,
      I_J - τ ≤ ∫ z in U₀, killedSemigroupOp pD U₀ s ψ z * Hu (δ - s) z := by
    intro s hs
    have hds : δ - s ∈ Ioo 0 δ := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    have hP_bd : ∀ z, 0 ≤ killedSemigroupOp pD U₀ s ψ z ∧ killedSemigroupOp pD U₀ s ψ z ≤ Mψ₀ :=
      fun z ↦ by
        rw [killedSemigroup_of_pos hs.1]
        refine ⟨setIntegral_nonneg hU₀_meas fun y _ ↦
          mul_nonneg (hpU₀.nonneg hs.1 z y) (hψ_nn y), ?_⟩
        have hint1 : IntegrableOn (fun y ↦ pD U₀ s z y * ψ y) U₀ volume :=
          ((hpU₀.integrableOn hs.1 z).const_mul Mψ₀).mono'
            ((hpU₀.measurable.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).mul
                hψ_lip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun y ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg (hpU₀.nonneg hs.1 z y) (hψ_nn y)), mul_comm]
                  exact mul_le_mul_of_nonneg_right (hψ_le y) (hpU₀.nonneg hs.1 z y))
        calc ∫ y in U₀, pD U₀ s z y * ψ y
            ≤ ∫ y in U₀, pD U₀ s z y * Mψ₀ :=
              setIntegral_mono_on hint1 ((hpU₀.integrableOn hs.1 z).mul_const Mψ₀)
                hU₀_meas fun y _ ↦ mul_le_mul_of_nonneg_left (hψ_le y) (hpU₀.nonneg hs.1 z y)
          _ = (∫ y in U₀, pD U₀ s z y) * Mψ₀ := integral_mul_const _ _
          _ ≤ 1 * Mψ₀ := mul_le_mul_of_nonneg_right (hpU₀.survivalProb_le_one hs.1 z) hMψ₀_pos.le
          _ = Mψ₀ := one_mul _
    have hH_meas : Measurable H :=
      (hJ_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict V)).measurable
    have hHu_meas : Measurable (Hu (δ - s)) :=
      ((hJ_meas.mul (htr_meas_of.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict V)).measurable
    have hP_meas := measurable_killedSemigroup hpU₀ s hψ_lip.continuous.measurable
    have hPH_int : IntegrableOn (fun z ↦ killedSemigroupOp pD U₀ s ψ z * H z) U₀ volume := by
      refine (integrableOn_const (C := Mψ₀ * (M_J * volume.real V)) hU₀_fin).mono'
        (hP_meas.mul hH_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hU₀_meas] with z hz
      have hH_nn : 0 ≤ H z := setIntegral_nonneg hV_meas fun w _ ↦ hJ_nn z w
      rw [Real.norm_of_nonneg (mul_nonneg (hP_bd z).1 hH_nn)]
      exact mul_le_mul (hP_bd z).2 (hH_le z hz) hH_nn hMψ₀_pos.le
    have hPHu_int : IntegrableOn
        (fun z ↦ killedSemigroupOp pD U₀ s ψ z * Hu (δ - s) z) U₀ volume := by
      refine (integrableOn_const (C := Mψ₀ * (M_J * volume.real V)) hU₀_fin).mono'
        (hP_meas.mul hHu_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hU₀_meas] with z hz
      have hHu_nn : 0 ≤ Hu (δ - s) z := setIntegral_nonneg hV_meas fun w _ ↦
        mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg hds.1 w V)
      rw [Real.norm_of_nonneg (mul_nonneg (hP_bd z).1 hHu_nn)]
      exact mul_le_mul (hP_bd z).2 ((hHu_le_H hds.1 z hz).trans (hH_le z hz)) hHu_nn hMψ₀_pos.le
    have hψH_int : IntegrableOn (fun z ↦ ψ z * H z) U₀ volume := by
      refine (integrableOn_const (C := Mψ₀ * (M_J * volume.real V)) hU₀_fin).mono'
        (hψ_lip.continuous.measurable.mul hH_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hU₀_meas] with z hz
      have hH_nn : 0 ≤ H z := setIntegral_nonneg hV_meas fun w _ ↦ hJ_nn z w
      rw [Real.norm_of_nonneg (mul_nonneg (hψ_nn z) hH_nn)]
      exact mul_le_mul (hψ_le z) (hH_le z hz) hH_nn hMψ₀_pos.le
    have herr1 : (∫ z in U₀, killedSemigroupOp pD U₀ s ψ z * H z) -
        (∫ z in U₀, killedSemigroupOp pD U₀ s ψ z * Hu (δ - s) z) ≤ τ / 2 := by
      rw [← integral_sub hPH_int hPHu_int]
      calc ∫ z in U₀, (killedSemigroupOp pD U₀ s ψ z * H z -
              killedSemigroupOp pD U₀ s ψ z * Hu (δ - s) z)
          ≤ ∫ _z in U₀, Mψ₀ * (τ / (2 * (Mψ₀ * volume.real U₀ + 1))) := by
            refine setIntegral_mono_on (hPH_int.sub hPHu_int) (integrableOn_const hU₀_fin)
              hU₀_meas fun z hz ↦ ?_
            rw [← mul_sub]
            exact mul_le_mul (hP_bd z).2 (hH_sub (δ - s) hds z hz)
              (sub_nonneg.mpr (hHu_le_H hds.1 z hz)) hMψ₀_pos.le
        _ = volume.real U₀ * (Mψ₀ * (τ / (2 * (Mψ₀ * volume.real U₀ + 1)))) := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ τ / 2 := by
            have hpos : 0 < Mψ₀ * volume.real U₀ + 1 := by positivity
            have hrew : volume.real U₀ * (Mψ₀ * (τ / (2 * (Mψ₀ * volume.real U₀ + 1)))) =
                (Mψ₀ * volume.real U₀ / (Mψ₀ * volume.real U₀ + 1)) * (τ / 2) := by
              field_simp [hpos.ne']
            rw [hrew]
            exact mul_le_of_le_one_left (by positivity) ((div_le_one hpos).mpr (by linarith))
    have herr2 : (∫ z in U₀, ψ z * H z) -
        (∫ z in U₀, killedSemigroupOp pD U₀ s ψ z * H z) ≤ τ / 2 := by
      rw [← integral_sub hψH_int hPH_int]
      have hl2_s : ∫ z in U₀, (killedSemigroupOp pD U₀ s ψ z - ψ z) ^ 2 < (τ / (2 * c₂)) ^ 2 := by
        have hdist_s : dist s 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans hδ_lt2
        have hres := hδ₂ hs.1 hdist_s
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hU₀_meas
          fun _ _ ↦ sq_nonneg _)] at hres
      have hdiff_sq_int : IntegrableOn (fun z ↦ (killedSemigroupOp pD U₀ s ψ z - ψ z) ^ 2)
          U₀ volume := by
        have hψ2 : IntegrableOn (fun z ↦ ψ z ^ 2) U₀ volume :=
          ((hψ_lip.continuous.pow 2).integrable_of_hasCompactSupport
            (hψ_supp.comp_left (zero_pow two_ne_zero))).integrableOn
        have hP2 := (killedSemigroup_l2_contraction hpU₀ hs.1.le hψ_lip.continuous.measurable hψ2).1
        refine ((hP2.add hψ2).const_mul 2).mono'
          ((hP_meas.sub hψ_lip.continuous.measurable).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (killedSemigroupOp pD U₀ s ψ z + ψ z)]
      have h1_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 (volume.restrict U₀) := by
        rw [memLp_two_iff_integrable_sq measurable_const.aestronglyMeasurable]
        exact integrableOn_const hU₀_fin
      have habs_m : Measurable (fun z ↦ |ψ z - killedSemigroupOp pD U₀ s ψ z|) :=
        continuous_abs.measurable.comp (hψ_lip.continuous.measurable.sub hP_meas)
      have hg_mem : MemLp (fun z ↦ |ψ z - killedSemigroupOp pD U₀ s ψ z|) 2 (volume.restrict U₀) :=
        (memLp_two_iff_integrable_sq habs_m.aestronglyMeasurable).mpr
          (hdiff_sq_int.congr_fun (fun z _ ↦ by rw [sq_abs]; ring) hU₀_meas)
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h1_mem hg_mem
      have hL1_le : ∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z| ≤
          Real.sqrt (volume.real U₀) * (τ / (2 * c₂)) := by
        have hones : ∫ _z in U₀, ((1 : ℝ) ^ 2) = volume.real U₀ := by
          rw [setIntegral_const, smul_eq_mul]; ring
        have hmul1 : (∫ z in U₀, (1 : ℝ) * |ψ z - killedSemigroupOp pD U₀ s ψ z|) =
            ∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z| := by simp_rw [one_mul]
        rw [hmul1, hones] at hcs
        have hsq_le : ∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z| ^ 2 ≤
            (τ / (2 * c₂)) ^ 2 := by
          have heq : ∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z| ^ 2 =
              ∫ z in U₀, (killedSemigroupOp pD U₀ s ψ z - ψ z) ^ 2 :=
            setIntegral_congr_fun hU₀_meas fun z _ ↦ by rw [sq_abs]; ring
          rw [heq]; exact hl2_s.le
        have h2 : (∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z|) ^ 2 ≤
            (Real.sqrt (volume.real U₀) * (τ / (2 * c₂))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
          exact hcs.trans (mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg)
        exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      have habs_int : IntegrableOn (fun z ↦ (M_J * volume.real V) *
          |ψ z - killedSemigroupOp pD U₀ s ψ z|) U₀ volume := by
        refine (integrableOn_const (C := M_J * volume.real V * (2 * Mψ₀)) hU₀_fin).mono'
          (measurable_const.mul habs_m).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hU₀_meas] with z _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hMJ_pos.le measureReal_nonneg)
          (abs_nonneg _))]
        have h1 := hψ_nn z; have h2 := hψ_le z; have h3 := hP_bd z
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMJ_pos.le measureReal_nonneg)
        rw [abs_le]; constructor <;> linarith
      calc ∫ z in U₀, (ψ z * H z - killedSemigroupOp pD U₀ s ψ z * H z)
          ≤ ∫ z in U₀, (M_J * volume.real V) * |ψ z - killedSemigroupOp pD U₀ s ψ z| := by
            refine setIntegral_mono_on (hψH_int.sub hPH_int) habs_int hU₀_meas fun z hz ↦ ?_
            rw [← sub_mul]
            have hH_nn : 0 ≤ H z := setIntegral_nonneg hV_meas fun w _ ↦ hJ_nn z w
            calc (ψ z - killedSemigroupOp pD U₀ s ψ z) * H z
                ≤ |ψ z - killedSemigroupOp pD U₀ s ψ z| * H z :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) hH_nn
              _ ≤ |ψ z - killedSemigroupOp pD U₀ s ψ z| * (M_J * volume.real V) :=
                  mul_le_mul_of_nonneg_left (hH_le z hz) (abs_nonneg _)
              _ = M_J * volume.real V * |ψ z - killedSemigroupOp pD U₀ s ψ z| := mul_comm _ _
        _ = M_J * volume.real V * ∫ z in U₀, |ψ z - killedSemigroupOp pD U₀ s ψ z| :=
            integral_const_mul _ _
        _ ≤ M_J * volume.real V * (Real.sqrt (volume.real U₀) * (τ / (2 * c₂))) :=
            mul_le_mul_of_nonneg_left hL1_le (mul_nonneg hMJ_pos.le ENNReal.toReal_nonneg)
        _ ≤ τ / 2 := by
            have hrew : M_J * volume.real V * (Real.sqrt (volume.real U₀) * (τ / (2 * c₂))) =
                (M_J * volume.real V * Real.sqrt (volume.real U₀) / c₂) * (τ / 2) := by
              field_simp [hc₂_pos.ne']
            rw [hrew]
            exact mul_le_of_le_one_left (by positivity)
              ((div_le_one hc₂_pos).mpr (by dsimp only [c₂]; linarith))
    rw [hIJ_eq]; linarith
  -- Step 3: Average over s ∈ (0, δ) and apply Tonelli + Ikeda–Watanabe on U₀.
  by_cases hneg : I_J - τ ≤ 0
  · have hnn : 0 ≤ δ⁻¹ * ∫ q in D ×ˢ V, ψ q.1 * p δ q.1 q.2 ∂(volume.prod volume) :=
      mul_nonneg (inv_nonneg.mpr hδ_pos.le)
        (setIntegral_nonneg (hD.measurableSet.prod hV_meas) fun q _ ↦
          mul_nonneg (hψ_nn q.1) (hp.nonneg hδ_pos q.1 q.2))
    linarith
  · push Not at hneg
    suffices hof : ENNReal.ofReal (I_J - τ) ≤
        ENNReal.ofReal (δ⁻¹ * ∫ q in D ×ˢ V, ψ q.1 * p δ q.1 q.2 ∂(volume.prod volume)) by
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
        (setIntegral_nonneg (hD.measurableSet.prod hV_meas) fun q _ ↦
          mul_nonneg (hψ_nn q.1) (hp.nonneg hδ_pos q.1 q.2)))).mp hof
    have hprod_p_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.1 * p δ q.1 q.2) (D ×ˢ V) (volume.prod volume) := by
      have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ q.1 * p δ q.1 q.2) :=
        (hψ_lip.continuous.measurable.comp measurable_fst).mul
          (hp.measurable.comp (measurable_const.prodMk measurable_id))
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
        fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mul_nonneg (hψ_nn q.1) (hp.nonneg hδ_pos q.1 q.2)), ← Measure.prod_restrict,
        lintegral_prod (fun q ↦ ENNReal.ofReal (ψ q.1 * p δ q.1 q.2))
          (ENNReal.measurable_ofReal.comp hm).aemeasurable]
      have hrow : ∀ x, ∫⁻ y in V, ENNReal.ofReal (ψ x * p δ x y) ≤ ENNReal.ofReal (ψ x) :=
        fun x ↦ by
        calc ∫⁻ y in V, ENNReal.ofReal (ψ x * p δ x y)
            = ENNReal.ofReal (ψ x) * ∫⁻ y in V, ENNReal.ofReal (p δ x y) := by
              simp_rw [ENNReal.ofReal_mul (hψ_nn x)]
              exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (hp.measurable.comp (measurable_const.prodMk
                  (measurable_const.prodMk measurable_id))))
          _ = ENNReal.ofReal (ψ x) * ENNReal.ofReal (transitionProb p δ x V volume) := by
              rw [transitionProb_apply,
                ofReal_integral_eq_lintegral_ofReal (hp.integrable hδ_pos x).integrableOn
                  (ae_of_all _ fun y ↦ hp.nonneg hδ_pos x y)]
          _ ≤ ENNReal.ofReal (ψ x) := by
              calc ENNReal.ofReal (ψ x) * ENNReal.ofReal (transitionProb p δ x V volume)
                  ≤ ENNReal.ofReal (ψ x) * 1 := mul_le_mul_of_nonneg_left
                    (by rw [← ENNReal.ofReal_one]
                        exact ENNReal.ofReal_le_ofReal (hp.transitionProb_le_one hδ_pos x V))
                    (by simp)
                _ = ENNReal.ofReal (ψ x) := mul_one _
      calc ∫⁻ x in D, ∫⁻ y in V, ENNReal.ofReal (ψ x * p δ x y)
          ≤ ∫⁻ x in D, ENNReal.ofReal (ψ x) := lintegral_mono hrow
        _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) := setLIntegral_le_lintegral D _
        _ = ENNReal.ofReal (∫ x, ψ x) :=
            (ofReal_integral_eq_lintegral_ofReal
              (hψ_lip.continuous.integrable_of_hasCompactSupport hψ_supp) (ae_of_all _ hψ_nn)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have htr_sz : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        transitionProb p (δ - q.1) q.2 V volume) := by
      have hsm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ p (δ - q.1.1) q.1.2 q.2) :=
        (hp.measurable.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
      exact (hsm.integral_prod_right' (ν := volume.restrict V)).measurable
    have hHu_sz : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Hu (δ - q.1) q.2) := by
      have hsm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
          stableLikeJumpKernel β α ψp κ q.1.2 q.2 * transitionProb p (δ - q.1.1) q.2 V volume) :=
        ((hJ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
          (htr_sz.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd))).stronglyMeasurable
      exact (hsm.integral_prod_right' (ν := volume.restrict V)).measurable
    have hkern_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℝ × EuclideanSpace ℝ (Fin d)) ↦
        ENNReal.ofReal (ψ q.1 * (pD U₀ q.2.1 q.1 q.2.2 * Hu (δ - q.2.1) q.2.2))) :=
      ENNReal.measurable_ofReal.comp ((hψ_lip.continuous.measurable.comp measurable_fst).mul
        ((hpU₀.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).mul
          (hHu_sz.comp measurable_snd)))
    have hkern_sz_x : Measurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (ψ q.2 * (pD U₀ q.1.1 q.2 q.1.2 * Hu (δ - q.1.1) q.1.2))) :=
      hkern_m.comp measurable_swap
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le),
      ofReal_integral_eq_lintegral_ofReal hprod_p_int
        (ae_of_all _ fun q ↦ mul_nonneg (hψ_nn q.1) (hp.nonneg hδ_pos q.1 q.2))]
    have hstep1 : ENNReal.ofReal (I_J - τ) =
        ENNReal.ofReal δ⁻¹ * ∫⁻ _s in Ioo 0 δ, ENNReal.ofReal (I_J - τ) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← mul_assoc,
        mul_comm (ENNReal.ofReal δ⁻¹), mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le), inv_mul_cancel₀ hδ_pos.ne',
        ENNReal.ofReal_one, mul_one]
    rw [hstep1]
    refine mul_le_mul_of_nonneg_left ?_ (by simp)
    calc ∫⁻ _s in Ioo 0 δ, ENNReal.ofReal (I_J - τ)
        ≤ ∫⁻ s in Ioo 0 δ, ∫⁻ z in U₀,
            ENNReal.ofReal ((∫ y in U₀, pD U₀ s z y * ψ y) * Hu (δ - s) z) := by
          have hP_joint : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              ∫ y in U₀, pD U₀ q.1 q.2 y * ψ y) := by
            have hsm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) ×
                EuclideanSpace ℝ (Fin d) ↦ pD U₀ q.1.1 q.1.2 q.2 * ψ q.2) :=
              ((hpU₀.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
                (hψ_lip.continuous.measurable.comp measurable_snd)).stronglyMeasurable
            exact (hsm.integral_prod_right' (ν := volume.restrict U₀)).measurable
          have hinner_m : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal ((∫ y in U₀, pD U₀ q.1 q.2 y * ψ y) * Hu (δ - q.1) q.2)) :=
            ENNReal.measurable_ofReal.comp (hP_joint.mul hHu_sz)
          refine setLIntegral_mono_ae hinner_m.lintegral_prod_right'.aemeasurable
            (ae_of_all _ fun s hs ↦ ?_)
          have hslice := hslice_ge s hs
          have hrew_s : (∫ z in U₀, killedSemigroupOp pD U₀ s ψ z * Hu (δ - s) z) =
              ∫ z in U₀, (∫ y in U₀, pD U₀ s z y * ψ y) * Hu (δ - s) z :=
            setIntegral_congr_fun hU₀_meas fun z _ ↦ by rw [killedSemigroup_of_pos hs.1]
          rw [hrew_s] at hslice
          refine (ENNReal.ofReal_le_ofReal hslice).trans ?_
          by_cases hint_z : IntegrableOn
              (fun z ↦ (∫ y in U₀, pD U₀ s z y * ψ y) * Hu (δ - s) z) U₀ volume
          · rw [ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun z ↦
              mul_nonneg (setIntegral_nonneg hU₀_meas fun y _ ↦
                  mul_nonneg (hpU₀.nonneg hs.1 z y) (hψ_nn y))
                (setIntegral_nonneg hV_meas fun w _ ↦
                  mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V)))]
          · rw [integral_undef hint_z, ENNReal.ofReal_zero]; exact bot_le
      _ = ∫⁻ s in Ioo 0 δ, ∫⁻ z in U₀, ∫⁻ x in U₀,
            ENNReal.ofReal (ψ x * (pD U₀ s x z * Hu (δ - s) z)) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          refine setLIntegral_congr_fun hU₀_meas fun z _ ↦ ?_
          have hHu_nn : 0 ≤ Hu (δ - s) z := setIntegral_nonneg hV_meas fun w _ ↦
            mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V)
          rw [← integral_mul_const]
          have hint_x : IntegrableOn (fun x ↦ pD U₀ s z x * ψ x * Hu (δ - s) z) U₀ volume := by
            have h1 : IntegrableOn (fun x ↦ pD U₀ s z x * ψ x) U₀ volume :=
              ((hpU₀.integrableOn hs.1 z).const_mul Mψ₀).mono'
                ((hpU₀.measurable.comp (measurable_const.prodMk
                  (measurable_const.prodMk measurable_id))).mul
                    hψ_lip.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
                      rw [Real.norm_of_nonneg (mul_nonneg (hpU₀.nonneg hs.1 z x) (hψ_nn x)),
                        mul_comm]
                      exact mul_le_mul_of_nonneg_right (hψ_le x) (hpU₀.nonneg hs.1 z x))
            exact h1.mul_const (Hu (δ - s) z)
          rw [ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun x ↦
            mul_nonneg (mul_nonneg (hpU₀.nonneg hs.1 z x) (hψ_nn x)) hHu_nn)]
          refine setLIntegral_congr_fun hU₀_meas fun x _ ↦ ?_
          rw [hpU₀.symm hs.1 z x]; congr 1; ring
      _ = ∫⁻ q in Ioo 0 δ ×ˢ U₀, (∫⁻ x in U₀,
            ENNReal.ofReal (ψ x * (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2)))
            ∂(volume.prod volume) := by
          rw [← Measure.prod_restrict,
            lintegral_prod (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ∫⁻ x in U₀,
              ENNReal.ofReal (ψ x * (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2)))
              hkern_sz_x.lintegral_prod_right'.aemeasurable]
      _ = ∫⁻ x in U₀, (∫⁻ q in Ioo 0 δ ×ˢ U₀,
            ENNReal.ofReal (ψ x * (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2))
            ∂(volume.prod volume)) := by
          rw [← Measure.prod_restrict]
          exact lintegral_lintegral_swap
            (f := fun (q : ℝ × EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) ↦
              ENNReal.ofReal (ψ x * (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2)))
            hkern_sz_x.aemeasurable
      _ = ∫⁻ x in U₀, ∫⁻ s in Ioo 0 δ, ∫⁻ z in U₀,
            ENNReal.ofReal (ψ x * (pD U₀ s x z * Hu (δ - s) z)) := by
          refine setLIntegral_congr_fun hU₀_meas fun x _ ↦ ?_
          rw [← Measure.prod_restrict]
          exact lintegral_prod (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (ψ x * (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2)))
            (hkern_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ ≤ ∫⁻ x in U₀, ENNReal.ofReal (ψ x) * ENNReal.ofReal (transitionProb p δ x V volume) := by
          refine setLIntegral_mono_ae
            ((ENNReal.measurable_ofReal.comp hψ_lip.continuous.measurable).mul
              (ENNReal.measurable_ofReal.comp htr_meas_of)).aemeasurable
            (ae_of_all _ fun x hx ↦ ?_)
          have hpull : ∫⁻ s in Ioo 0 δ, ∫⁻ z in U₀,
              ENNReal.ofReal (ψ x * (pD U₀ s x z * Hu (δ - s) z)) =
              ENNReal.ofReal (ψ x) * ∫⁻ s in Ioo 0 δ, ∫⁻ z in U₀,
                ENNReal.ofReal (pD U₀ s x z * Hu (δ - s) z) := by
            have hinner : ∀ s ∈ Ioo 0 δ,
                ∫⁻ z in U₀, ENNReal.ofReal (ψ x * (pD U₀ s x z * Hu (δ - s) z)) =
                ENNReal.ofReal (ψ x) * ∫⁻ z in U₀, ENNReal.ofReal (pD U₀ s x z * Hu (δ - s) z) :=
              fun s _ ↦ by
                simp_rw [ENNReal.ofReal_mul (hψ_nn x)]
                exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                  ((hpU₀.measurable.comp (measurable_const.prodMk
                    (measurable_const.prodMk measurable_id))).mul
                      (hHu_sz.comp (measurable_const.prodMk measurable_id))))
            rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
            have hm_sz : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                ENNReal.ofReal (pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2)) :=
              ENNReal.measurable_ofReal.comp
                ((hpU₀.measurable.comp (measurable_fst.prodMk
                  (measurable_const.prodMk measurable_snd))).mul hHu_sz)
            exact lintegral_const_mul _ hm_sz.lintegral_prod_right'
          rw [hpull]
          refine mul_le_mul_of_nonneg_left ?_ (by simp)
          have hIW_x := hIW δ hδ_pos x hx
          refine le_trans ?_ (ENNReal.ofReal_le_ofReal hIW_x)
          have hU₀_int : ∀ s ∈ Ioo 0 δ,
              IntegrableOn (fun z ↦ pD U₀ s x z * Hu (δ - s) z) U₀ volume := fun s hs ↦ by
            refine ((hpU₀.integrableOn hs.1 x).const_mul (M_J * volume.real V)).mono'
              ((hpU₀.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))).mul
                  (hHu_sz.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hU₀_meas] with z hz
            have hHu_nn : 0 ≤ Hu (δ - s) z := setIntegral_nonneg hV_meas fun w _ ↦
              mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V)
            rw [Real.norm_of_nonneg (mul_nonneg (hpU₀.nonneg hs.1 x z) hHu_nn), mul_comm]
            exact mul_le_mul_of_nonneg_right
              ((hHu_le_H (sub_pos.mpr hs.2) z hz).trans (hH_le z hz)) (hpU₀.nonneg hs.1 x z)
          have hinner_eq : ∀ s ∈ Ioo 0 δ,
              ∫⁻ z in U₀, ENNReal.ofReal (pD U₀ s x z * Hu (δ - s) z) =
                ENNReal.ofReal (∫ z in U₀, pD U₀ s x z * Hu (δ - s) z) := fun s hs ↦
            (ofReal_integral_eq_lintegral_ofReal (hU₀_int s hs) (ae_of_all _ fun z ↦
              mul_nonneg (hpU₀.nonneg hs.1 x z) (setIntegral_nonneg hV_meas fun w _ ↦
                mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V)))).symm
          have hs_int : IntegrableOn (fun s ↦ ∫ z in U₀, pD U₀ s x z * Hu (δ - s) z)
              (Ioo 0 δ) volume := by
            have hm_s : Measurable (fun s : ℝ ↦ ∫ z in U₀, pD U₀ s x z * Hu (δ - s) z) := by
              have hsm : StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                  pD U₀ q.1 x q.2 * Hu (δ - q.1) q.2) :=
                ((hpU₀.measurable.comp (measurable_fst.prodMk
                  (measurable_const.prodMk measurable_snd))).mul hHu_sz).stronglyMeasurable
              exact (hsm.integral_prod_right' (ν := volume.restrict U₀)).measurable
            refine (integrableOn_const (C := M_J * volume.real V) measure_Ioo_lt_top.ne).mono'
              hm_s.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hnn : 0 ≤ ∫ z in U₀, pD U₀ s x z * Hu (δ - s) z :=
              setIntegral_nonneg hU₀_meas fun z _ ↦
                mul_nonneg (hpU₀.nonneg hs.1 x z) (setIntegral_nonneg hV_meas fun w _ ↦
                  mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V))
            rw [Real.norm_of_nonneg hnn]
            calc ∫ z in U₀, pD U₀ s x z * Hu (δ - s) z
                ≤ ∫ z in U₀, pD U₀ s x z * (M_J * volume.real V) :=
                  setIntegral_mono_on (hU₀_int s hs)
                    ((hpU₀.integrableOn hs.1 x).mul_const _) hU₀_meas fun z hz ↦
                      mul_le_mul_of_nonneg_left
                        ((hHu_le_H (sub_pos.mpr hs.2) z hz).trans (hH_le z hz))
                        (hpU₀.nonneg hs.1 x z)
              _ = (∫ z in U₀, pD U₀ s x z) * (M_J * volume.real V) := integral_mul_const _ _
              _ ≤ 1 * (M_J * volume.real V) :=
                  mul_le_mul_of_nonneg_right (hpU₀.survivalProb_le_one hs.1 x)
                    (mul_nonneg hMJ_pos.le ENNReal.toReal_nonneg)
              _ = M_J * volume.real V := one_mul _
          rw [setLIntegral_congr_fun measurableSet_Ioo hinner_eq,
            ← ofReal_integral_eq_lintegral_ofReal hs_int
              (ae_restrict_of_forall_mem measurableSet_Ioo
              fun s hs ↦ setIntegral_nonneg hU₀_meas fun z _ ↦
                mul_nonneg (hpU₀.nonneg hs.1 x z) (setIntegral_nonneg hV_meas fun w _ ↦
                  mul_nonneg (hJ_nn z w) (hp.transitionProb_nonneg (sub_pos.mpr hs.2) w V)))]
      _ = ∫⁻ q in U₀ ×ˢ V, ENNReal.ofReal (ψ q.1 * p δ q.1 q.2) ∂(volume.prod volume) := by
          have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ψ q.1 * p δ q.1 q.2) :=
            (hψ_lip.continuous.measurable.comp measurable_fst).mul
              (hp.measurable.comp (measurable_const.prodMk measurable_id))
          rw [← Measure.prod_restrict,
            lintegral_prod (fun q ↦ ENNReal.ofReal (ψ q.1 * p δ q.1 q.2))
              (ENNReal.measurable_ofReal.comp hm).aemeasurable]
          refine setLIntegral_congr_fun hU₀_meas fun x _ ↦ ?_
          have hm_p : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
              ENNReal.ofReal (p δ x y)) :=
            ENNReal.measurable_ofReal.comp
              (hp.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id)))
          rw [transitionProb_apply,
            ofReal_integral_eq_lintegral_ofReal (hp.integrable hδ_pos x).integrableOn
              (ae_of_all _ fun y ↦ hp.nonneg hδ_pos x y),
            ← lintegral_const_mul _ hm_p]
          exact setLIntegral_congr_fun hV_meas fun y _ ↦ (ENNReal.ofReal_mul (hψ_nn x)).symm
      _ ≤ ∫⁻ q in D ×ˢ V, ENNReal.ofReal (ψ q.1 * p δ q.1 q.2) ∂(volume.prod volume) :=
          lintegral_mono_set (Set.prod_mono hU₀_sub Subset.rfl)

end OffSupportJumpLimit

end ProbabilityTheory
