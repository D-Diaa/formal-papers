module

public import PaperLib.Probability.JumpDirichletHeatKernel.OffSupportJump

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Off-Support Jump Limits and the Weak Caloric Equation for Killed Heat Kernels

Establishes the exact whole-space weak caloric equation for the Steklov time-averaged killed heat
kernel $u_h(t, x) := h^{-1} \int_t^{t+h} p_D(D, s_0 + s, x_*, x)\,ds$:
$$\int_D \partial_t u_h(t, x)\,\varphi(x)\,dx + \frac{1}{2} \iint_{\mathbb{R}^d \times
\mathbb{R}^d} (u_h(t, x) - u_h(t, y))(\varphi(x) - \varphi(y))\,J(x, y)\,dx\,dy = 0$$
for every continuous test function $\varphi \in \mathcal{F}(\mathbb{R}^d)$ compactly supported in a
ball $B(x_0, r) \subset B(x_0, R) \subseteq D$.

## Main declarations

* `ProbabilityTheory.tendsto_offSupport_heatKernel_of_continuous`: exact small-time limit
  $\delta^{-1} \int_D \psi(x) \int_D p_D(\delta, x, y)\,g(y)\,dy\,dx \to
  \iint_{D \times D} \psi(x)\,g(y)\,J(x, y)\,dx\,dy$ for disjointly supported continuous $\psi, g$.
* `ProbabilityTheory.steklovHeatKernel_weak_caloric_eq`: product-measure integrability and exact
  whole-space weak caloric equation for `steklovHeatKernel`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section OffSupportJumpLimit

/-- **Off-support killed heat-kernel jump limit**: for open $D \supseteq B(x_0, R)$, $0 < r < r_2 <
R$, continuous nonnegative $\psi$ with $\mathrm{tsupport}(\psi) \subseteq B(x_0, r)$, and bounded
nonnegative $g$ continuous on $D$ vanishing on $B(x_0, r_2)$,
$$\delta^{-1} \int_D \psi(x) \int_D p_D(D, \delta, x, y)\,g(y)\,dy\,dx \xrightarrow{\delta
\downarrow 0} \iint_{D \times D} \psi(x)\,g(y)\,J(x, y)\,dx\,dy.$$ -/
theorem tendsto_offSupport_heatKernel_of_continuous {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r r₂ R M_g : ℝ}
    (hr : 0 < r) (hrr₂ : r < r₂) (hr₂R : r₂ < R) (hball : Metric.ball x₀ R ⊆ D)
    {ψ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_sub : tsupport ψ ⊆ Metric.ball x₀ r)
    (hg_m : Measurable g) (hg_cont : ContinuousOn g D)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ M_g)
    (hg_zero : ∀ y ∈ Metric.ball x₀ r₂, g y = 0) :
    Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ x in D, ψ x * ∫ y in D, pD D δ x y * g y)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ q in D ×ˢ D, ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume))) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
  have hψt := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hα₀ := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hJ_nn := stableLikeJumpKernel_nonneg hψt hκ
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hψt hκ
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hsys.admissible
  have hψ_comp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_closure.trans hψ_sub).trans Metric.ball_subset_closedBall)
  obtain ⟨Mψ, hMψ⟩ := hψ_comp.exists_bound_of_continuous hψ_cont
  let Mψ₀ : ℝ := max Mψ 1
  have hMψ₀_pos : 0 < Mψ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ∀ x, ψ x ≤ Mψ₀ := fun x ↦ (le_abs_self _).trans ((hMψ x).trans (le_max_left _ _))
  let M_g' : ℝ := max M_g 1
  have hMg'_pos : 0 < M_g' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_le' : ∀ y, g y ≤ M_g' := fun y ↦ (hg_le y).trans (le_max_left _ _)
  -- Rewrite the iterated integral as a product integral over D ×ˢ D.
  have hprod_pD : ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.1 * g q.2 * pD D δ q.1 q.2) (D ×ˢ D) (volume.prod volume) := fun {δ} hδ ↦ by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ q.1 * g q.2 * pD D δ q.1 q.2) :=
      ((hψ_cont.measurable.comp measurable_fst).mul (hg_m.comp measurable_snd)).mul
        (hpD.measurable.comp (measurable_const.prodMk measurable_id))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
        fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mul_nonneg (mul_nonneg (hψ_nn q.1) (hg_nn q.2)) (hpD.nonneg hδ q.1 q.2)),
      ← Measure.prod_restrict,
      lintegral_prod (fun q ↦ ENNReal.ofReal (ψ q.1 * g q.2 * pD D δ q.1 q.2))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    have hrow : ∀ x, ∫⁻ y in D, ENNReal.ofReal (ψ x * g y * pD D δ x y) ≤
        ENNReal.ofReal (M_g' * ψ x) := fun x ↦ by
      calc ∫⁻ y in D, ENNReal.ofReal (ψ x * g y * pD D δ x y)
          ≤ ∫⁻ y in D, ENNReal.ofReal (M_g' * ψ x) * ENNReal.ofReal (pD D δ x y) :=
            lintegral_mono fun y ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg hMg'_pos.le (hψ_nn x))]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : ψ x * g y ≤ M_g' * ψ x := by
                rw [mul_comm M_g']; exact mul_le_mul_of_nonneg_left (hg_le' y) (hψ_nn x)
              exact mul_le_mul_of_nonneg_right h1 (hpD.nonneg hδ x y)
        _ = ENNReal.ofReal (M_g' * ψ x) * ∫⁻ y in D, ENNReal.ofReal (pD D δ x y) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hpD.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))))
        _ = ENNReal.ofReal (M_g' * ψ x) * ENNReal.ofReal (∫ y in D, pD D δ x y) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hpD.integrableOn hδ x)
              (ae_of_all _ fun y ↦ hpD.nonneg hδ x y)]
        _ ≤ ENNReal.ofReal (M_g' * ψ x) * 1 := mul_le_mul_of_nonneg_left
            (by rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hpD.survivalProb_le_one hδ x)) (by simp)
        _ = ENNReal.ofReal (M_g' * ψ x) := mul_one _
    calc ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (ψ x * g y * pD D δ x y)
        ≤ ∫⁻ x in D, ENNReal.ofReal (M_g' * ψ x) := lintegral_mono hrow
      _ ≤ ∫⁻ x, ENNReal.ofReal (M_g' * ψ x) := setLIntegral_le_lintegral D _
      _ = ENNReal.ofReal (∫ x, M_g' * ψ x) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((hψ_cont.integrable_of_hasCompactSupport hψ_comp).const_mul M_g')
            (ae_of_all _ fun x ↦ mul_nonneg hMg'_pos.le (hψ_nn x))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hiter_eq : ∀ {δ : ℝ}, 0 < δ →
      (∫ x in D, ψ x * ∫ y in D, pD D δ x y * g y) =
        ∫ q in D ×ˢ D, ψ q.1 * g q.2 * pD D δ q.1 q.2 ∂(volume.prod volume) := fun {δ} hδ ↦ by
    have hprod_pD' : Integrable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ψ q.1 * g q.2 * pD D δ q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
      have h1 := hprod_pD hδ
      rwa [IntegrableOn, ← Measure.prod_restrict] at h1
    rw [← Measure.prod_restrict, integral_prod _ hprod_pD']
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hD.measurableSet fun y _ ↦ by ring
  have hprod_J : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (D ×ˢ D) (volume.prod volume) :=
    (integrable_separated_mul_jumpKernel hsys.admissible hrr₂ hMψ₀_pos.le hMg'_pos.le
      hψ_cont.measurable hg_m (fun x ↦ by rw [abs_of_nonneg (hψ_nn x)]; exact hψ_le x)
      (fun y ↦ by rw [abs_of_nonneg (hg_nn y)]; exact hg_le' y)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψ_sub hm))) hg_zero).integrableOn
  -- Prove convergence by showing |F(δ) - I| < ε eventually for every ε > 0.
  rw [Metric.tendsto_nhds]
  intro ε hε
  let I : ℝ := ∫ q in D ×ˢ D, ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
    ∂(volume.prod volume)
  -- Lower bound: I - ε / 2 ≤ δ⁻¹ * ∫_{D ×ˢ D} ψ g pD(δ) eventually via dyadic-cube Fatou.
  have hlow := eventually_ge_integral_mul_jumpKernel_sub hsys hD
    (F := fun q ↦ ψ q.1 * g q.2)
    ((hψ_cont.continuousOn.comp continuousOn_fst fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.1).mul
      (hg_cont.comp continuousOn_snd fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.2))
    (fun q _ ↦ mul_nonneg (hψ_nn q.1) (hg_nn q.2))
    (fun t ht ↦ hprod_pD ht) hprod_J (half_pos hε)
  -- Upper bound setup: choose r < r₁ < r₁' < r₂ < R and cutoff χ₀ = jphRadialCut x₀ r₁' r₂.
  let r₁ : ℝ := (2 * r + r₂) / 3
  let r₁' : ℝ := (r + 2 * r₂) / 3
  have hrr₁ : r < r₁ := by dsimp only [r₁]; linarith
  have hr₁₁' : r₁ < r₁' := by dsimp only [r₁, r₁']; linarith
  have hr₁'₂ : r₁' < r₂ := by dsimp only [r₁']; linarith
  have hr₁R : r₁ < R := by linarith
  let χ₀ : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r₁' r₂
  have hχ₀_lip := lipschitzWith_radialCutoff x₀ hr₁'₂
  have hχ₀_supp := (hasCompactSupport_radialCutoff x₀ hr₁'₂).1
  have hχ₀_bd : ∀ y, 0 ≤ χ₀ y ∧ χ₀ y ≤ 1 := fun y ↦ radialCutoff_bounds x₀ r₁' r₂ y
  -- Choose τ > 0 small so the ψ_L - ψ error is ≤ ε / 8.
  have hΦ_pos : 0 < stableLikeScale β α (r₂ - r₁) :=
    stableLikeScale_pos β α (by linarith)
  let c_τ : ℝ := M_g' * volume.real (Metric.ball x₀ r₁) *
    (C_tail / stableLikeScale β α (r₂ - r₁)) + 1
  have hcτ_pos : 0 < c_τ := by positivity
  let τ : ℝ := min 1 (ε / (8 * c_τ))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  obtain ⟨Lψ, ψ_L, hψL_lip, hψL_supp, hψL_sub, hψL_nn, hψ_le_ψL, hψL_le⟩ :=
    exists_lipschitz_upper_approx hr hrr₁ hψ_cont hψ_nn hψ_sub hτ_pos
  have hψL_le_M : ∀ x, ψ_L x ≤ Mψ₀ + 1 := fun x ↦ by
    have := hψL_le x; have := hψ_le x; have : τ ≤ 1 := min_le_left _ _; linarith
  have hχ₀_one : ∀ x ∈ tsupport ψ_L, χ₀ x = 1 := fun x hx ↦
    radialCutoff_eq_one hr₁'₂ (by
      have h1 := Metric.mem_ball.mp (hψL_sub hx); rw [dist_eq_norm] at h1; linarith)
  have hsep_L : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
    integrable_separated_mul_jumpKernel hsys.admissible hr₁₁' (by positivity : 0 ≤ Mψ₀ + 1)
      zero_le_one hψL_lip.continuous.measurable
      (measurable_const.sub hχ₀_lip.continuous.measurable)
      (fun x ↦ by rw [abs_of_nonneg (hψL_nn x)]; exact hψL_le_M x)
      (fun y ↦ by
        dsimp only [Pi.sub_apply]
        rw [abs_of_nonneg (by linarith [(hχ₀_bd y).2])]; linarith [(hχ₀_bd y).1])
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm)))
      (fun y hy ↦ by
        dsimp only [Pi.sub_apply]
        have h1 : ‖y - x₀‖ ≤ r₁' := (Metric.mem_ball.mp hy).le |> fun h ↦ by rwa [dist_eq_norm] at h
        rw [radialCutoff_eq_one hr₁'₂ h1, sub_self])
  -- Choose K > R large so the far tail on Dᶜ \ B(x₀, K) is ≤ ε / 8.
  let A : ℝ := 8 * M_g' * (Mψ₀ + 1) * volume.real (Metric.ball x₀ r₁) * C_tail / ε + 1
  have hA_pos : 0 < A := by positivity
  let s_K : ℝ := max (R - r₁ + 1) (max 2 (A ^ α⁻¹ + 1))
  let K : ℝ := s_K + r₁
  have hRK : R < K := by
    have : R - r₁ + 1 ≤ s_K := le_max_left _ _
    dsimp only [K]; linarith
  have hsK_gt1 : 1 < s_K := by
    have : (2 : ℝ) ≤ s_K := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hsK_Φ : A ≤ stableLikeScale β α s_K := by
    have hgeA : A ^ α⁻¹ ≤ s_K := by
      have : A ^ α⁻¹ + 1 ≤ s_K := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hpow : A ≤ s_K ^ α := by
      have h1 : (A ^ α⁻¹) ^ α ≤ s_K ^ α :=
        Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hgeA hα₀.le
      rwa [← Real.rpow_mul hA_pos.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at h1
    rw [stableLikeScale_of_one_lt β α hsK_gt1]
    by_cases hβ : β = 0
    · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α (zero_lt_one.trans hsK_gt1)]; exact hpow
    · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α (zero_lt_one.trans hsK_gt1)]
      exact hpow.trans (Real.rpow_le_rpow_of_exponent_le hsK_gt1.le hα₂.le)
  let V : Set (EuclideanSpace ℝ (Fin d)) := Dᶜ ∩ Metric.ball x₀ K
  have hV_meas : MeasurableSet V := hD.measurableSet.compl.inter Metric.isOpen_ball.measurableSet
  -- Term A, Term B, Term C asymptotic bounds as δ ↓ 0.
  have hTermA := Metric.tendsto_nhds.mp (tendsto_wholeSpace_offSupport_heatKernel hsys hψL_supp
    hχ₀_supp hψL_lip hχ₀_lip hψL_nn hχ₀_bd hχ₀_one hsep_L) (ε / (8 * M_g')) (by positivity)
  have hTermB := eventually_ge_ikedaWatanabe_complement hsys hD hr₁R hball hψL_supp hψL_lip hψL_nn
    hψL_sub (K := K) (τ := ε / (8 * M_g')) (by positivity)
  have hg_le_χ₀ : ∀ y, g y ≤ M_g' * (1 - χ₀ y) := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x₀ r₂
    · rw [hg_zero y hy]
      exact mul_nonneg hMg'_pos.le (sub_nonneg.mpr (hχ₀_bd y).2)
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
      rw [show χ₀ y = 0 from radialCutoff_eq_zero hr₁'₂ hy, sub_zero, mul_one]
      exact hg_le' y
  have hprod_pD_L : ∀ {δ : ℝ}, 0 < δ →
      IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * pD D δ q.1 q.2)
        (D ×ˢ D) (volume.prod volume) := fun {δ} hδ ↦ by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * pD D δ q.1 q.2) :=
      ((hψL_lip.continuous.measurable.comp measurable_fst).mul
        ((measurable_const.mul (measurable_const.sub (hχ₀_lip.continuous.measurable.comp
          measurable_snd))).sub (hg_m.comp measurable_snd))).mul
        (hpD.measurable.comp (measurable_const.prodMk measurable_id))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
        fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mul_nonneg (mul_nonneg (hψL_nn q.1) (sub_nonneg.mpr (hg_le_χ₀ q.2)))
            (hpD.nonneg hδ q.1 q.2)),
      ← Measure.prod_restrict,
      lintegral_prod (fun q ↦ ENNReal.ofReal (ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) *
          pD D δ q.1 q.2)) (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    have hrow : ∀ x, ∫⁻ y in D, ENNReal.ofReal (ψ_L x * (M_g' * (1 - χ₀ y) - g y) * pD D δ x y) ≤
        ENNReal.ofReal (M_g' * ψ_L x) := fun x ↦ by
      calc ∫⁻ y in D, ENNReal.ofReal (ψ_L x * (M_g' * (1 - χ₀ y) - g y) * pD D δ x y)
          ≤ ∫⁻ y in D, ENNReal.ofReal (M_g' * ψ_L x) * ENNReal.ofReal (pD D δ x y) :=
            lintegral_mono fun y ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg hMg'_pos.le (hψL_nn x))]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle : M_g' * (1 - χ₀ y) - g y ≤ M_g' := by
                have := (hχ₀_bd y).1; have := hg_nn y; nlinarith
              have h1 : ψ_L x * (M_g' * (1 - χ₀ y) - g y) ≤ M_g' * ψ_L x := by
                rw [mul_comm M_g' (ψ_L x)]; exact mul_le_mul_of_nonneg_left hle (hψL_nn x)
              exact mul_le_mul_of_nonneg_right h1 (hpD.nonneg hδ x y)
        _ = ENNReal.ofReal (M_g' * ψ_L x) * ∫⁻ y in D, ENNReal.ofReal (pD D δ x y) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              (hpD.measurable.comp (measurable_const.prodMk
                (measurable_const.prodMk measurable_id))))
        _ = ENNReal.ofReal (M_g' * ψ_L x) * ENNReal.ofReal (∫ y in D, pD D δ x y) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hpD.integrableOn hδ x)
              (ae_of_all _ fun y ↦ hpD.nonneg hδ x y)]
        _ ≤ ENNReal.ofReal (M_g' * ψ_L x) * 1 := mul_le_mul_of_nonneg_left
            (by rw [← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (hpD.survivalProb_le_one hδ x)) (by simp)
        _ = ENNReal.ofReal (M_g' * ψ_L x) := mul_one _
    calc ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (ψ_L x * (M_g' * (1 - χ₀ y) - g y) * pD D δ x y)
        ≤ ∫⁻ x in D, ENNReal.ofReal (M_g' * ψ_L x) := lintegral_mono hrow
      _ ≤ ∫⁻ x, ENNReal.ofReal (M_g' * ψ_L x) := setLIntegral_le_lintegral D _
      _ = ENNReal.ofReal (∫ x, M_g' * ψ_L x) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((hψL_lip.continuous.integrable_of_hasCompactSupport hψL_supp).const_mul M_g')
            (ae_of_all _ fun x ↦ mul_nonneg hMg'_pos.le (hψL_nn x))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hprod_J_L : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (D ×ˢ D) (volume.prod volume) :=
    (integrable_separated_mul_jumpKernel hsys.admissible hr₁₁' (by positivity : 0 ≤ Mψ₀ + 1)
      hMg'_pos.le hψL_lip.continuous.measurable
      ((measurable_const.mul (measurable_const.sub hχ₀_lip.continuous.measurable)).sub hg_m)
      (fun x ↦ by rw [abs_of_nonneg (hψL_nn x)]; exact hψL_le_M x)
      (fun y ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        rw [abs_of_nonneg (sub_nonneg.mpr (hg_le_χ₀ y))]
        have := (hχ₀_bd y).1; have := hg_nn y; nlinarith)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm)))
      (fun y hy ↦ by
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        have h1 : ‖y - x₀‖ ≤ r₁' := (Metric.mem_ball.mp hy).le |> fun h ↦ by rwa [dist_eq_norm] at h
        have hy2 : y ∈ Metric.ball x₀ r₂ := Metric.ball_subset_ball hr₁'₂.le hy
        rw [radialCutoff_eq_one hr₁'₂ h1, hg_zero y hy2]; ring)).integrableOn
  have hTermC := eventually_ge_integral_mul_jumpKernel_sub hsys hD
    (F := fun q ↦ ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2))
    ((hψL_lip.continuous.continuousOn.comp continuousOn_fst fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.1).mul
      ((continuousOn_const.mul (continuousOn_const.sub
        (hχ₀_lip.continuous.continuousOn.comp continuousOn_snd
          fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.2))).sub
        (hg_cont.comp continuousOn_snd fun _ (hq : _ ∈ D ×ˢ D) ↦ hq.2)))
    (fun q _ ↦ mul_nonneg (hψL_nn q.1) (sub_nonneg.mpr (hg_le_χ₀ q.2)))
    (fun t ht ↦ hprod_pD_L ht) hprod_J_L (by positivity : 0 < ε / 8)
  -- Static J-integral decomposition and error estimates.
  have hJ_L_g_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (D ×ˢ D) (volume.prod volume) :=
    (integrable_separated_mul_jumpKernel hsys.admissible (hr₁₁'.trans hr₁'₂)
      (by positivity : 0 ≤ Mψ₀ + 1) hMg'_pos.le hψL_lip.continuous.measurable hg_m
      (fun x ↦ by rw [abs_of_nonneg (hψL_nn x)]; exact hψL_le_M x)
      (fun y ↦ by rw [abs_of_nonneg (hg_nn y)]; exact hg_le' y)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm))) hg_zero).integrableOn
  have hψ_err : (∫ q in D ×ˢ D, ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
      ∂(volume.prod volume)) - I ≤ ε / 8 := by
    dsimp only [I]
    rw [← integral_sub hJ_L_g_int hprod_J]
    have hbd_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) q.1 *
          ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') q.2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2) (D ×ˢ D) (volume.prod volume) :=
      (integrable_separated_mul_jumpKernel hsys.admissible (hr₁₁'.trans hr₁'₂)
        hτ_pos.le hMg'_pos.le (measurable_const.indicator Metric.isOpen_ball.measurableSet)
        (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by by_cases hx : x ∈ Metric.ball x₀ r₁ <;> simp [hx, abs_of_pos hτ_pos, hτ_pos.le])
        (fun y ↦ by
          by_cases hy : y ∈ (Metric.ball x₀ r₂)ᶜ <;>
            simp [hy, abs_of_pos hMg'_pos, hMg'_pos.le])
        (fun x hx ↦ Set.indicator_of_notMem hx _)
        (fun y hy ↦ Set.indicator_of_notMem (by simp [hy]) _)).integrableOn
    have hpt : ∀ q ∈ D ×ˢ D,
        ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
          ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ≤
        (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) q.1 *
          ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') q.2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2 := fun q _ ↦ by
      rw [show ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
          ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 =
          (ψ_L q.1 - ψ q.1) * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 by ring]
      by_cases hx : q.1 ∈ Metric.ball x₀ r₁
      · by_cases hy : q.2 ∈ Metric.ball x₀ r₂
        · rw [hg_zero q.2 hy, mul_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hτ_pos.le) _)
            (Set.indicator_nonneg (fun _ _ ↦ hMg'_pos.le) _)) (hJ_nn q.1 q.2)
        · rw [Set.indicator_of_mem hx,
            Set.indicator_of_mem (show q.2 ∈ (Metric.ball x₀ r₂)ᶜ from hy)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith [hψL_le q.1]) (hg_le' q.2) (hg_nn q.2) hτ_pos.le)
            (hJ_nn q.1 q.2)
      · have h1 : ψ_L q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm))
        have h2 : ψ q.1 = 0 := image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hx (Metric.ball_subset_ball hrr₁.le (hψ_sub hm)))
        rw [h1, h2, sub_self, zero_mul, zero_mul]
        exact mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hτ_pos.le) _)
          (Set.indicator_nonneg (fun _ _ ↦ hMg'_pos.le) _)) (hJ_nn q.1 q.2)
    have hdom_all : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) q.1 *
          ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') q.2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
      integrable_separated_mul_jumpKernel hsys.admissible (hr₁₁'.trans hr₁'₂)
        hτ_pos.le hMg'_pos.le (measurable_const.indicator Metric.isOpen_ball.measurableSet)
        (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by by_cases hx : x ∈ Metric.ball x₀ r₁ <;> simp [hx, abs_of_pos hτ_pos, hτ_pos.le])
        (fun y ↦ by
          by_cases hy : y ∈ (Metric.ball x₀ r₂)ᶜ <;>
            simp [hy, abs_of_pos hMg'_pos, hMg'_pos.le])
        (fun x hx ↦ Set.indicator_of_notMem hx _)
        (fun y hy ↦ Set.indicator_of_notMem (by simp [hy]) _)
    calc ∫ q in D ×ˢ D, (ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
            ψ q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) ∂(volume.prod volume)
        ≤ ∫ q in D ×ˢ D, (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) q.1 *
            ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') q.2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
          setIntegral_mono_on (hJ_L_g_int.sub hprod_J) hbd_int
            (hD.measurableSet.prod hD.measurableSet) hpt
      _ ≤ ∫ q, (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) q.1 *
            ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') q.2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
          setIntegral_le_integral hdom_all (ae_of_all _ fun q ↦
            mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hτ_pos.le) _)
              (Set.indicator_nonneg (fun _ _ ↦ hMg'_pos.le) _)) (hJ_nn q.1 q.2))
      _ = ∫ x, ∫ y, (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) x *
            ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') y *
            stableLikeJumpKernel β α ψp κ x y := integral_prod _ hdom_all
      _ ≤ ∫ x in Metric.ball x₀ r₁, τ * M_g' * (C_tail / stableLikeScale β α (r₂ - r₁)) := by
          rw [← integral_indicator Metric.isOpen_ball.measurableSet]
          refine integral_mono_ae hdom_all.integral_prod_left
            ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
              Metric.isOpen_ball.measurableSet) (ae_of_all _ fun x ↦ ?_)
          by_cases hx : x ∈ Metric.ball x₀ r₁
          · rw [Set.indicator_of_mem hx]
            obtain ⟨ht_int, ht_le⟩ := htail x (by linarith : 0 < r₂ - r₁)
            have hsub : (Metric.ball x₀ r₂)ᶜ ⊆ (Metric.ball x (r₂ - r₁))ᶜ := fun y hy hmem ↦ by
              apply hy; rw [Metric.mem_ball] at hx hmem ⊢; linarith [dist_triangle y x x₀]
            have hrew : (∫ y, (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) x *
                ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') y *
                stableLikeJumpKernel β α ψp κ x y) =
                τ * M_g' * ∫ y in (Metric.ball x₀ r₂)ᶜ, stableLikeJumpKernel β α ψp κ x y := by
              rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl, ← integral_const_mul]
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              rw [Set.indicator_of_mem hx]
              by_cases hy : y ∈ (Metric.ball x₀ r₂)ᶜ <;> simp [hy, mul_assoc]
            dsimp only
            rw [hrew]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ_pos.le hMg'_pos.le)
            exact (setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
              hsub.eventuallySubset).trans ht_le
          · rw [Set.indicator_of_notMem hx]
            dsimp only
            have h0 : ∀ y, (Metric.ball x₀ r₁).indicator (fun _ ↦ τ) x *
                ((Metric.ball x₀ r₂)ᶜ).indicator (fun _ ↦ M_g') y *
                stableLikeJumpKernel β α ψp κ x y = 0 := fun y ↦ by
              rw [Set.indicator_of_notMem hx, zero_mul, zero_mul]
            simp_rw [h0]; simp
      _ = volume.real (Metric.ball x₀ r₁) *
            (τ * M_g' * (C_tail / stableLikeScale β α (r₂ - r₁))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ε / 8 := by
          have hτ_le : τ ≤ ε / (8 * c_τ) := min_le_right _ _
          have hle1 : volume.real (Metric.ball x₀ r₁) *
              (τ * M_g' * (C_tail / stableLikeScale β α (r₂ - r₁))) ≤
              (ε / (8 * c_τ)) * (M_g' * volume.real (Metric.ball x₀ r₁) *
                (C_tail / stableLikeScale β α (r₂ - r₁))) := by
            have hrew : volume.real (Metric.ball x₀ r₁) *
                (τ * M_g' * (C_tail / stableLikeScale β α (r₂ - r₁))) =
                τ * (M_g' * volume.real (Metric.ball x₀ r₁) *
                  (C_tail / stableLikeScale β α (r₂ - r₁))) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_right hτ_le (by positivity)
          refine hle1.trans ?_
          have hrew2 : (ε / (8 * c_τ)) * (M_g' * volume.real (Metric.ball x₀ r₁) *
              (C_tail / stableLikeScale β α (r₂ - r₁))) =
              ((M_g' * volume.real (Metric.ball x₀ r₁) *
                (C_tail / stableLikeScale β α (r₂ - r₁))) / c_τ) * (ε / 8) := by
            field_simp [hcτ_pos.ne']
          rw [hrew2]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one hcτ_pos).mpr (by dsimp only [c_τ]; linarith))
  have htail_err : M_g' * ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K),
      ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) ≤ ε / 8 := by
    have hK_meas : MeasurableSet (Dᶜ \ Metric.ball x₀ K) :=
      hD.measurableSet.compl.diff Metric.isOpen_ball.measurableSet
    have hdom_K : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ_L q.1 * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) q.2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
      integrable_separated_mul_jumpKernel hsys.admissible (by linarith : r₁ < K)
        (by positivity : 0 ≤ Mψ₀ + 1) zero_le_one hψL_lip.continuous.measurable
        (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by rw [abs_of_nonneg (hψL_nn x)]; exact hψL_le_M x)
        (fun y ↦ by by_cases hy : y ∈ (Metric.ball x₀ K)ᶜ <;> simp [hy])
        (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm)))
        (fun y hy ↦ Set.indicator_of_notMem (by simp [hy]) _)
    have hint_K : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (D ×ˢ (Dᶜ \ Metric.ball x₀ K)) (volume.prod volume) :=
      hdom_K.integrableOn.congr_fun (fun q hq ↦ by
        dsimp only
        rw [Set.indicator_of_mem (show q.2 ∈ (Metric.ball x₀ K)ᶜ from hq.2.2), mul_one])
        (hD.measurableSet.prod hK_meas)
    have hle_K : ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K),
        ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) ≤
        volume.real (Metric.ball x₀ r₁) * ((Mψ₀ + 1) * (C_tail / stableLikeScale β α s_K)) := by
      calc ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K),
            ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)
          = ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K),
              ψ_L q.1 * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) q.2 *
                stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
            setIntegral_congr_fun (hD.measurableSet.prod hK_meas) fun q hq ↦ by
              rw [Set.indicator_of_mem (show q.2 ∈ (Metric.ball x₀ K)ᶜ from hq.2.2), mul_one]
        _ ≤ ∫ q, ψ_L q.1 * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) q.2 *
              stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
            setIntegral_le_integral hdom_K (ae_of_all _ fun q ↦
              mul_nonneg (mul_nonneg (hψL_nn q.1)
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (hJ_nn q.1 q.2))
        _ = ∫ x, ∫ y, ψ_L x * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y *
              stableLikeJumpKernel β α ψp κ x y := integral_prod _ hdom_K
        _ ≤ ∫ x in Metric.ball x₀ r₁, (Mψ₀ + 1) * (C_tail / stableLikeScale β α s_K) := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet]
            refine integral_mono_ae hdom_K.integral_prod_left
              ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator
                Metric.isOpen_ball.measurableSet) (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ Metric.ball x₀ r₁
            · rw [Set.indicator_of_mem hx]
              obtain ⟨ht_int, ht_le⟩ := htail x (zero_lt_one.trans hsK_gt1)
              have hsub : (Metric.ball x₀ K)ᶜ ⊆ (Metric.ball x s_K)ᶜ := fun y hy hmem ↦ by
                apply hy; rw [Metric.mem_ball] at hx hmem ⊢
                have := dist_triangle y x x₀; dsimp only [K]; linarith
              have hrew : (∫ y, ψ_L x * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y *
                  stableLikeJumpKernel β α ψp κ x y) =
                  ψ_L x * ∫ y in (Metric.ball x₀ K)ᶜ, stableLikeJumpKernel β α ψp κ x y := by
                rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl,
                  ← integral_const_mul]
                refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
                by_cases hy : y ∈ (Metric.ball x₀ K)ᶜ <;> simp [hy]
              dsimp only
              rw [hrew]
              exact mul_le_mul (hψL_le_M x)
                ((setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
                  hsub.eventuallySubset).trans ht_le)
                (setIntegral_nonneg Metric.isOpen_ball.measurableSet.compl fun y _ ↦ hJ_nn x y)
                (by positivity)
            · rw [Set.indicator_of_notMem hx]
              dsimp only
              have h0 : ∀ y, ψ_L x * ((Metric.ball x₀ K)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y *
                  stableLikeJumpKernel β α ψp κ x y = 0 := fun y ↦ by
                rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψL_sub hm)), zero_mul, zero_mul]
              simp_rw [h0]; simp
        _ = volume.real (Metric.ball x₀ r₁) * ((Mψ₀ + 1) * (C_tail / stableLikeScale β α s_K)) := by
            rw [setIntegral_const, smul_eq_mul]
    calc M_g' * ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K),
            ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)
        ≤ M_g' * (volume.real (Metric.ball x₀ r₁) *
            ((Mψ₀ + 1) * (C_tail / stableLikeScale β α s_K))) :=
          mul_le_mul_of_nonneg_left hle_K hMg'_pos.le
      _ ≤ M_g' * (volume.real (Metric.ball x₀ r₁) * ((Mψ₀ + 1) * (C_tail / A))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hC_tail.le hA_pos hsK_Φ) (by positivity))
            ENNReal.toReal_nonneg) hMg'_pos.le
      _ ≤ ε / 8 := by
          have hrew : M_g' * (volume.real (Metric.ball x₀ r₁) * ((Mψ₀ + 1) * (C_tail / A))) =
              ((8 * M_g' * (Mψ₀ + 1) * volume.real (Metric.ball x₀ r₁) * C_tail / ε) / A) *
                (ε / 8) := by
            field_simp [hA_pos.ne', hε.ne']
          rw [hrew]
          exact mul_le_of_le_one_left (by positivity)
            ((div_le_one hA_pos).mpr (by dsimp only [A]; linarith))
  -- Exact decomposition of ∫_{ℝᵈ×ℝᵈ} M_g' ψ_L(x)(1 - χ₀(y)) J(x, y).
  have hJ_split : M_g' * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
      (∫ q in D ×ˢ D, ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) +
      (∫ q in D ×ˢ D, ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) +
      M_g' * (∫ q in D ×ˢ V, ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) +
      M_g' * (∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K), ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) := by
    have hD_univ : (∫ q, ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) =
        ∫ q in D ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
          ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [← integral_indicator (hD.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      by_cases hq : q.1 ∈ D
      · rw [Set.indicator_of_mem (s := D ×ˢ Set.univ) ⟨hq, mem_univ _⟩]
      · have hnot : q.1 ∉ tsupport ψ_L := fun hm ↦
          hq (hball (Metric.ball_subset_ball hr₁R.le (hψL_sub hm)))
        rw [Set.indicator_of_notMem (s := D ×ˢ Set.univ) (fun h ↦ hq h.1)]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
    have hsplit1 : D ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = D ×ˢ D ∪ D ×ˢ Dᶜ := by
      ext ⟨x, y⟩; by_cases hy : y ∈ D <;> simp [hy]
    have hsplit2 : D ×ˢ Dᶜ = D ×ˢ V ∪ D ×ˢ (Dᶜ \ Metric.ball x₀ K) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ Metric.ball x₀ K <;> simp [V, hy]
    have hdisj1 : Disjoint (D ×ˢ D) (D ×ˢ Dᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hdisj2 : Disjoint (D ×ˢ V) (D ×ˢ (Dᶜ \ Metric.ball x₀ K)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1.2.2
    have hK_meas : MeasurableSet (Dᶜ \ Metric.ball x₀ K) :=
      hD.measurableSet.compl.diff Metric.isOpen_ball.measurableSet
    rw [hD_univ, hsplit1, setIntegral_union hdisj1 (hD.measurableSet.prod hD.measurableSet.compl)
      hsep_L.integrableOn hsep_L.integrableOn, hsplit2,
      setIntegral_union hdisj2 (hD.measurableSet.prod hK_meas)
      hsep_L.integrableOn hsep_L.integrableOn]
    have h1 : M_g' * ∫ q in D ×ˢ D, ψ_L q.1 * (1 - χ₀ q.2) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
        (∫ q in D ×ˢ D, ψ_L q.1 * g q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume)) +
        (∫ q in D ×ˢ D, ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) *
            stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) := by
      rw [← integral_add hJ_L_g_int hprod_J_L, ← integral_const_mul]
      exact setIntegral_congr_fun (hD.measurableSet.prod hD.measurableSet) fun q _ ↦ by ring
    have h2 : ∫ q in D ×ˢ V, ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) =
        ∫ q in D ×ˢ V, ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) := by
      refine setIntegral_congr_fun (hD.measurableSet.prod hV_meas) fun q hq ↦ ?_
      have hnot : q.2 ∉ Metric.ball x₀ r₂ := fun hm ↦
        hq.2.1 (hball (Metric.ball_subset_ball hr₂R.le hm))
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
      rw [show χ₀ q.2 = 0 from radialCutoff_eq_zero hr₁'₂ hnot, sub_zero, mul_one]
    have h3 : ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K), ψ_L q.1 * (1 - χ₀ q.2) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
        ∫ q in D ×ˢ (Dᶜ \ Metric.ball x₀ K), ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      refine setIntegral_congr_fun (hD.measurableSet.prod hK_meas) fun q hq ↦ ?_
      have hnot : q.2 ∉ Metric.ball x₀ r₂ := fun hm ↦
        hq.2.1 (hball (Metric.ball_subset_ball hr₂R.le hm))
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
      rw [show χ₀ q.2 = 0 from radialCutoff_eq_zero hr₁'₂ hnot, sub_zero, mul_one]
    rw [mul_add, mul_add, h1, h2, h3]; ring
  -- Combine all bounds eventually as δ ↓ 0.
  filter_upwards [self_mem_nhdsWithin, hlow, hTermA, hTermB, hTermC] with δ hδ hlo hA hB hC
  rw [hiter_eq hδ, Real.dist_eq, abs_lt]
  refine ⟨by linarith, ?_⟩
  -- For this δ > 0, establish the upper bound δ⁻¹ ∫_{D×D} ψ g pD(δ) ≤ TermA - TermC - TermB.
  have hprod_p_L : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2) (volume.prod volume) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2) :=
      ((hψL_lip.continuous.measurable.comp measurable_fst).mul
        (measurable_const.sub (hχ₀_lip.continuous.measurable.comp measurable_snd))).mul
        (hp.measurable.comp (measurable_const.prodMk measurable_id))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
        fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          mul_nonneg (mul_nonneg (hψL_nn q.1) (by linarith [(hχ₀_bd q.2).2]))
            (hp.nonneg hδ q.1 q.2)),
      lintegral_prod (fun q ↦ ENNReal.ofReal (ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2))
        (ENNReal.measurable_ofReal.comp hm).aemeasurable]
    have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (ψ_L x * (1 - χ₀ y) * p δ x y) ≤ ENNReal.ofReal (ψ_L x) :=
      fun x ↦ by
        calc ∫⁻ y, ENNReal.ofReal (ψ_L x * (1 - χ₀ y) * p δ x y)
            ≤ ∫⁻ y, ENNReal.ofReal (ψ_L x) * ENNReal.ofReal (p δ x y) :=
              lintegral_mono fun y ↦ by
                rw [← ENNReal.ofReal_mul (hψL_nn x)]
                refine ENNReal.ofReal_le_ofReal ?_
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hψL_nn x)
                  (by linarith [(hχ₀_bd y).1])) (hp.nonneg hδ x y)
          _ = ENNReal.ofReal (ψ_L x) * ∫⁻ y, ENNReal.ofReal (p δ x y) :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                (hp.measurable.comp (measurable_const.prodMk
                  (measurable_const.prodMk measurable_id))))
          _ = ENNReal.ofReal (ψ_L x) * ENNReal.ofReal (∫ y, p δ x y) := by
              rw [ofReal_integral_eq_lintegral_ofReal (hp.integrable hδ x)
                (ae_of_all _ fun y ↦ hp.nonneg hδ x y)]
          _ = ENNReal.ofReal (ψ_L x) := by
              have hcons : ∫ y, p δ x y = 1 := by
                have h0 := hsys.killedFamily.conservative hδ x
                simpa only [survivalProb_apply, setIntegral_univ] using h0
              rw [hcons, ENNReal.ofReal_one, mul_one]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ_L x * (1 - χ₀ y) * p δ x y)
        ≤ ∫⁻ x, ENNReal.ofReal (ψ_L x) := lintegral_mono hrow
      _ = ENNReal.ofReal (∫ x, ψ_L x) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hψL_lip.continuous.integrable_of_hasCompactSupport hψL_supp)
            (ae_of_all _ hψL_nn)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hprod_pD_Lg : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ψ_L q.1 * g q.2 * pD D δ q.1 q.2) (D ×ˢ D) (volume.prod volume) := by
    refine ((hprod_p_L.integrableOn.const_mul M_g').mono'
      (((hψL_lip.continuous.measurable.comp measurable_fst).mul (hg_m.comp measurable_snd)).mul
        (hpD.measurable.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod hD.measurableSet)] with q _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hψL_nn q.1) (hg_nn q.2))
        (hpD.nonneg hδ q.1 q.2))]
    have h1 : ψ_L q.1 * g q.2 ≤ M_g' * (ψ_L q.1 * (1 - χ₀ q.2)) := by
      have := mul_le_mul_of_nonneg_left (hg_le_χ₀ q.2) (hψL_nn q.1); linarith
    calc ψ_L q.1 * g q.2 * pD D δ q.1 q.2
        ≤ M_g' * (ψ_L q.1 * (1 - χ₀ q.2)) * pD D δ q.1 q.2 :=
          mul_le_mul_of_nonneg_right h1 (hpD.nonneg hδ q.1 q.2)
      _ ≤ M_g' * (ψ_L q.1 * (1 - χ₀ q.2)) * p δ q.1 q.2 :=
          mul_le_mul_of_nonneg_left (hsys.killedFamily.le_ambient hD hδ q.1 q.2)
            (mul_nonneg hMg'_pos.le (mul_nonneg (hψL_nn q.1) (by linarith [(hχ₀_bd q.2).2])))
      _ = M_g' * (ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2) := by ring
  have hsum_le : (∫ q in D ×ˢ D, ψ q.1 * g q.2 * pD D δ q.1 q.2 ∂(volume.prod volume)) +
        (∫ q in D ×ˢ D, ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * pD D δ q.1 q.2
          ∂(volume.prod volume)) +
        M_g' * (∫ q in D ×ˢ V, ψ_L q.1 * p δ q.1 q.2 ∂(volume.prod volume)) ≤
      M_g' * ∫ q, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume) := by
    have hle1 : (∫ q in D ×ˢ D, ψ q.1 * g q.2 * pD D δ q.1 q.2 ∂(volume.prod volume)) ≤
        ∫ q in D ×ˢ D, ψ_L q.1 * g q.2 * pD D δ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_mono_on (hprod_pD hδ) hprod_pD_Lg (hD.measurableSet.prod hD.measurableSet)
        fun q _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hψ_le_ψL q.1) (hg_nn q.2)) (hpD.nonneg hδ q.1 q.2)
    have hDD : (∫ q in D ×ˢ D, ψ_L q.1 * g q.2 * pD D δ q.1 q.2 ∂(volume.prod volume)) +
        (∫ q in D ×ˢ D, ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * pD D δ q.1 q.2
          ∂(volume.prod volume)) ≤
        M_g' * ∫ q in D ×ˢ D, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume) := by
      rw [← integral_add hprod_pD_Lg (hprod_pD_L hδ), ← integral_const_mul]
      refine setIntegral_mono_on (hprod_pD_Lg.add (hprod_pD_L hδ))
        (hprod_p_L.integrableOn.const_mul M_g') (hD.measurableSet.prod hD.measurableSet)
        fun q _ ↦ ?_
      have hrew : ψ_L q.1 * g q.2 * pD D δ q.1 q.2 +
          ψ_L q.1 * (M_g' * (1 - χ₀ q.2) - g q.2) * pD D δ q.1 q.2 =
          M_g' * (ψ_L q.1 * (1 - χ₀ q.2) * pD D δ q.1 q.2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hsys.killedFamily.le_ambient hD hδ q.1 q.2)
        (mul_nonneg (hψL_nn q.1) (by linarith [(hχ₀_bd q.2).2]))) hMg'_pos.le
    have hDV : ∫ q in D ×ˢ V, ψ_L q.1 * p δ q.1 q.2 ∂(volume.prod volume) ≤
        ∫ q in D ×ˢ Dᶜ, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume) := by
      have heq : ∫ q in D ×ˢ V, ψ_L q.1 * p δ q.1 q.2 ∂(volume.prod volume) =
          ∫ q in D ×ˢ V, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume) := by
        refine setIntegral_congr_fun (hD.measurableSet.prod hV_meas) fun q hq ↦ ?_
        have hnot : q.2 ∉ Metric.ball x₀ r₂ := fun hm ↦
          hq.2.1 (hball (Metric.ball_subset_ball hr₂R.le hm))
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        rw [show χ₀ q.2 = 0 from radialCutoff_eq_zero hr₁'₂ hnot, sub_zero, mul_one]
      rw [heq]
      exact setIntegral_mono_set hprod_p_L.integrableOn
        (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg (hψL_nn q.1) (by linarith [(hχ₀_bd q.2).2]))
          (hp.nonneg hδ q.1 q.2))
        (Set.prod_mono Subset.rfl inter_subset_left).eventuallySubset
    have hunion_p : (∫ q in D ×ˢ D, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume)) +
        (∫ q in D ×ˢ Dᶜ, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume)) =
        ∫ q, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume) := by
      have hdisj1 : Disjoint (D ×ˢ D) (D ×ˢ Dᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      rw [← setIntegral_union hdisj1 (hD.measurableSet.prod hD.measurableSet.compl)
        hprod_p_L.integrableOn hprod_p_L.integrableOn]
      have hsp : D ×ˢ D ∪ D ×ˢ Dᶜ = D ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
        ext ⟨x, y⟩; by_cases hy : y ∈ D <;> simp [hy]
      rw [hsp, ← integral_indicator (hD.measurableSet.prod MeasurableSet.univ)]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      by_cases hq : q.1 ∈ D
      · rw [Set.indicator_of_mem (s := D ×ˢ Set.univ) ⟨hq, mem_univ _⟩]
      · have hnot : q.1 ∉ tsupport ψ_L := fun hm ↦
          hq (hball (Metric.ball_subset_ball hr₁R.le (hψL_sub hm)))
        rw [Set.indicator_of_notMem (s := D ×ˢ Set.univ) (fun h ↦ hq h.1)]
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
    have hmul_V := mul_le_mul_of_nonneg_left hDV hMg'_pos.le
    have hmul_u := congrArg (M_g' * ·) hunion_p
    rw [mul_add] at hmul_u
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hδ.le)
  rw [mul_add, mul_add, ← mul_assoc, mul_comm δ⁻¹ M_g', mul_assoc,
    ← mul_assoc δ⁻¹ M_g', mul_comm δ⁻¹ M_g', mul_assoc] at hscaled
  rw [Real.dist_eq, abs_lt] at hA
  have hA' : M_g' * (δ⁻¹ * ∫ q, ψ_L q.1 * (1 - χ₀ q.2) * p δ q.1 q.2 ∂(volume.prod volume)) <
      M_g' * (∫ q, ψ_L q.1 * (1 - χ₀ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) + ε / 8 := by
    have h1 := mul_lt_mul_of_pos_left hA.2 hMg'_pos
    have h2 : M_g' * (ε / (8 * M_g')) = ε / 8 := by field_simp [hMg'_pos.ne']
    linarith
  have hB' : M_g' * (∫ q in D ×ˢ V, ψ_L q.1 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) - ε / 8 ≤
      M_g' * (δ⁻¹ * ∫ q in D ×ˢ V, ψ_L q.1 * p δ q.1 q.2 ∂(volume.prod volume)) := by
    have h1 := mul_le_mul_of_nonneg_left hB hMg'_pos.le
    have h2 : M_g' * (ε / (8 * M_g')) = ε / 8 := by field_simp [hMg'_pos.ne']
    linarith
  linarith [hJ_split, hψ_err, htail_err, hscaled, hA', hB', hC]

end OffSupportJumpLimit

/-! ### 2. Exact Whole-Space Weak Caloric Equation -/

section WeakCaloricEquation

/-- **Whole-space weak caloric equation for the Steklov heat kernel**: for open $D \supseteq
B(x_0, R)$, $0 < r < R$, $s_0 \ge 0$, $h, t > 0$, $x_* \in D$, and any continuous test function
$\varphi \in \mathcal{F}(\mathbb{R}^d)$ with $\mathrm{tsupport}(\varphi) \subseteq B(x_0, r)$,
the nonlocal pair integrand $(u_h(t, x) - u_h(t, y))(\varphi(x) - \varphi(y))\,J(x, y)$ is
integrable on $\mathbb{R}^d \times \mathbb{R}^d$ and satisfies
$$\int_D \partial_t u_h(t, x)\,\varphi(x)\,dx + \frac{1}{2} \iint_{\mathbb{R}^d \times
\mathbb{R}^d} (u_h(t, x) - u_h(t, y))(\varphi(x) - \varphi(y))\,J(x, y)\,dx\,dy = 0.$$ -/
theorem steklovHeatKernel_weak_caloric_eq {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ)
    (hφ_dom : φ ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ)
    (hφ_sub : tsupport φ ⊆ Metric.ball x₀ r) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (steklovHeatKernel pD D s₀ x_star h t q.1 - steklovHeatKernel pD D s₀ x_star h t q.2) *
        (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) ∧
    (∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x) +
      (1 / 2 : ℝ) * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (steklovHeatKernel pD D s₀ x_star h t q.1 - steklovHeatKernel pD D s₀ x_star h t q.2) *
          (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) = 0 := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hψt := hsys.admissible.hasTemperingProfile
  have hκ := hsys.admissible.hasEllipticHolderJumpCoeff
  have hα₀ := hsys.admissible.alpha_pos
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hκ.symm x y
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun τ x ↦ steklovHeatKernel pD D s₀ x_star h τ x
  have hu_meas : Measurable (u t) := measurable_steklovHeatKernel hpD (s₀ := s₀) (t := t) hh x_star
  have hu_dom : u t ∈ nonlocalEuclideanDirichletDomain β α ψp κ D :=
    steklovHeatKernel_mem_dirichletDomain hsys hD hs₀ hh ht hx_star
  have hu_nn : ∀ x, 0 ≤ u t x := steklovHeatKernel_nonneg hpD hs₀ hh ht x_star
  have hu_zero : ∀ x, x ∉ D → u t x = 0 := fun x hx ↦
    steklovHeatKernel_eq_zero_of_notMem hpD hs₀ hh ht hx
  have hu_cont : ContinuousOn (u t) D :=
    (continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M : ℝ := C_diag * (min (s₀ + t) 1) ^ (-(d : ℝ) / α)
  have hM_pos : 0 < M := mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hpD_le_M : ∀ {τ : ℝ}, t ≤ τ → ∀ x, pD D (s₀ + τ) x_star x ≤ M := fun hτ x ↦ by
    refine ((hglob (by linarith) x_star x).2 hD).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
        (min_le_min_right 1 (by linarith))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]) hα₀.le))
      hC_diag.le
  have hu_le_M : ∀ x, u t x ≤ M := fun x ↦
    steklovHeatKernel_le_of_upper hpD hh (fun s hs ↦ hpD_le_M hs.1.le x)
      (fun s hs ↦ hpD.nonneg (by linarith [hs.1]) x_star x)
  have hu2 : Integrable (fun x ↦ u t x ^ 2) volume :=
    steklovHeatKernel_integrable_sq hsys hD hs₀ hh ht x_star
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_closure.trans hφ_sub).trans Metric.ball_subset_closedBall)
  have hφ_sub_D : tsupport φ ⊆ D := hφ_sub.trans ((Metric.ball_subset_ball hrR.le).trans hball)
  obtain ⟨Mφ, hMφ⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
  have hφ2 : Integrable (fun x ↦ φ x ^ 2) volume :=
    (hφ_cont.pow 2).integrable_of_hasCompactSupport (hφ_supp.comp_left (zero_pow two_ne_zero))
  have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_supp
  -- Part A: LHS limit via dominated convergence and semigroup identity.
  have hlhs_lim : Tendsto (fun δ : ℝ ↦ approxDirichletForm pD D δ (u t) φ)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x))) := by
    have heq_form : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0),
        approxDirichletForm pD D δ (u t) φ =
          ∫ x in D, (δ⁻¹ * (u t x - u (t + δ) x)) * φ x := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      rw [approxDirichletForm_symm hpD hδ' hu_meas hφ_cont.measurable
          hu2.integrableOn hφ2.integrableOn,
        approxDirichletForm_eq_sub hpD hδ' hφ_cont.measurable hu_meas
          hφ2.integrableOn hu2.integrableOn,
        ← integral_sub (integrableOn_mul_of_sq hφ_cont.measurable hu_meas
          hφ2.integrableOn hu2.integrableOn)
          (integrableOn_mul_killedSemigroup hpD hδ'.le hφ_cont.measurable hu_meas
          hφ2.integrableOn hu2.integrableOn),
        ← integral_const_mul]
      refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
      rw [killedSemigroup_steklovHeatKernel hsys hD hs₀ hh ht hδ' x_star x]; ring
    rw [← integral_neg]
    refine Tendsto.congr' (heq_form.mono fun _ h ↦ h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ h⁻¹ * M * |φ x|) ?_ ?_ ((hφ_int.abs.const_mul (h⁻¹ * M)).integrableOn) ?_
    · filter_upwards [self_mem_nhdsWithin] with δ _
      exact ((measurable_const.mul (hu_meas.sub (measurable_steklovHeatKernel hpD (s₀ := s₀)
        (t := t + δ) hh x_star))).mul hφ_cont.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ')]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      -- Exact difference identity: u(t, x) - u(t + δ, x) = h⁻¹ * (∫_t^{t+δ} - ∫_{t+h}^{t+h+δ}).
      let f : ℝ → ℝ := fun s ↦ pD D (s₀ + s) x_star x
      have hf_cont : ContinuousOn f (Ioi 0) :=
        (hsys.killedFamily.continuousOn_time hD hx_star hx).comp
          (continuous_const.add continuous_id).continuousOn
          fun _ hs ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hs])
      have hint_on : ∀ {a b : ℝ}, t ≤ a → a ≤ b → IntervalIntegrable f volume a b :=
        fun ha hab ↦ (hf_cont.mono fun s hs ↦ by
          rw [uIcc_of_le hab] at hs; exact lt_of_lt_of_le ht (ha.trans hs.1)).intervalIntegrable
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_on le_rfl (by linarith : t ≤ t + δ))
        (hint_on (by linarith) (by linarith : t + δ ≤ t + h + δ))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_on le_rfl (by linarith : t ≤ t + h))
        (hint_on (by linarith) (by linarith : t + h ≤ t + h + δ))
      have hdiff : u t x - u (t + δ) x =
          h⁻¹ * ((∫ s in t..(t + δ), f s) - ∫ s in (t + h)..(t + h + δ), f s) := by
        dsimp only [u]; rw [steklovHeatKernel_def, steklovHeatKernel_def, ← mul_sub]
        congr 1
        dsimp only [f] at hsplit1 hsplit2
        rw [show t + δ + h = t + h + δ by ring]
        linarith
      have hbd_int : ∀ {a : ℝ}, t ≤ a → 0 ≤ ∫ s in a..(a + δ), f s ∧
          ∫ s in a..(a + δ), f s ≤ δ * M := fun {a} ha ↦ by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine ⟨setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          hpD.nonneg (by linarith [hs.1]) x_star x, ?_⟩
        calc ∫ s in Ioc a (a + δ), f s
            ≤ ∫ _s in Ioc a (a + δ), M :=
              setIntegral_mono_on (hint_on ha (by linarith)).1
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
                fun s hs ↦ hpD_le_M (by linarith [hs.1]) x
          _ = δ * M := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (by linarith), show a + δ - a = δ by ring]
      have h1 := hbd_int le_rfl
      have h2 := hbd_int (by linarith : t ≤ t + h)
      have habs : |u t x - u (t + δ) x| ≤ h⁻¹ * (δ * M) := by
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hh)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
        rw [abs_le]; constructor <;> linarith
      calc δ⁻¹ * |u t x - u (t + δ) x|
          ≤ δ⁻¹ * (h⁻¹ * (δ * M)) := mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hδ'.le)
        _ = h⁻¹ * M := by field_simp [hδ'.ne', hh.ne']
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      have hderiv :=
        (hasDerivAt_steklovHeatKernel hsys hD hs₀ hh ht hx_star hx).tendsto_slope_zero_right
      have hlim_neg : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (u t x - u (t + δ) x)) (nhdsWithin 0 (Ioi 0))
          (nhds (-steklovTimeDeriv pD D s₀ x_star h t x)) := by
        refine hderiv.neg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        dsimp only [u, smul_eq_mul]; ring
      simpa only [neg_mul] using hlim_neg.mul_const (φ x)
  -- Part B: RHS decomposition u(t) = u_in + u_out via χ₁ = jphRadialCut x₀ r₂ r₃.
  let r₂ : ℝ := (2 * r + R) / 3
  let r₃ : ℝ := (r + 2 * R) / 3
  let r₄ : ℝ := (r₃ + R) / 2
  have hrr₂ : r < r₂ := by dsimp only [r₂]; linarith
  have hr₂₃ : r₂ < r₃ := by dsimp only [r₂, r₃]; linarith
  have hr₃₄ : r₃ < r₄ := by dsimp only [r₃, r₄]; linarith
  have hr₄R : r₄ < R := by dsimp only [r₃, r₄]; linarith
  have hr₂R : r₂ < R := hr₂₃.trans (hr₃₄.trans hr₄R)
  let χ₁ : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r₂ r₃
  have hχ₁_lip := lipschitzWith_radialCutoff x₀ hr₂₃
  have hχ₁_info := hasCompactSupport_radialCutoff x₀ hr₂₃
  have hχ₁_bd : ∀ x, 0 ≤ χ₁ x ∧ χ₁ x ≤ 1 := fun x ↦ radialCutoff_bounds x₀ r₂ r₃ x
  let u_in : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ₁ x * u t x
  let u_out : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 - χ₁ x) * u t x
  have hu_in_m : Measurable u_in := hχ₁_lip.continuous.measurable.mul hu_meas
  have hu_out_m : Measurable u_out :=
    (measurable_const.sub hχ₁_lip.continuous.measurable).mul hu_meas
  have hu_in_2 : Integrable (fun x ↦ u_in x ^ 2) volume := by
    refine hu2.mono' (hu_in_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [u_in]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 := (hχ₁_bd x).1; have h2 := (hχ₁_bd x).2
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hu_out_2 : Integrable (fun x ↦ u_out x ^ 2) volume := by
    refine hu2.mono' (hu_out_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [u_out]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have h1 := (hχ₁_bd x).1; have h2 := (hχ₁_bd x).2
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  -- Show u_in ∈ F(Set.univ) and compactly supported in D.
  have hu_in_dom_D : u_in ∈ nonlocalEuclideanDirichletDomain β α ψp κ D := by
    have hχ₁_dom : χ₁ ∈ nonlocalEuclideanDirichletDomain β α ψp κ D :=
      mem_nonlocalEuclideanDirichletDomain_mono_domain (subset_univ D)
        (mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hsys.admissible
          Set.univ hχ₁_info.1 hχ₁_lip)
    refine ⟨hu_in_m, ?_⟩
    have hdom : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        2 * ((u t q.1 - u t q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) +
        (2 * M ^ 2) * ((χ₁ q.1 - χ₁ q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (D ×ˢ D) (volume.prod volume) :=
      (hu_dom.2.const_mul 2).add (hχ₁_dom.2.const_mul (2 * M ^ 2))
    refine hdom.mono' (((hu_in_m.comp measurable_fst).sub
      (hu_in_m.comp measurable_snd)).pow_const 2 |>.mul
        (measurable_uncurry_stableLikeJumpKernel hψt hκ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    have hJ_nn := stableLikeJumpKernel_nonneg hψt hκ q.1 q.2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_nn)]
    have hsplit : u_in q.1 - u_in q.2 =
        χ₁ q.1 * (u t q.1 - u t q.2) + (χ₁ q.1 - χ₁ q.2) * u t q.2 := by
      dsimp only [u_in]; ring
    have hsq : (u_in q.1 - u_in q.2) ^ 2 ≤
        2 * (u t q.1 - u t q.2) ^ 2 + 2 * M ^ 2 * (χ₁ q.1 - χ₁ q.2) ^ 2 := by
      have hc1 : χ₁ q.1 ^ 2 ≤ 1 := by have := (hχ₁_bd q.1).1; have := (hχ₁_bd q.1).2; nlinarith
      have huM : u t q.2 ^ 2 ≤ M ^ 2 := by
        have := hu_nn q.2; have := hu_le_M q.2; nlinarith
      have h1 : (χ₁ q.1 * (u t q.1 - u t q.2) + (χ₁ q.1 - χ₁ q.2) * u t q.2) ^ 2 ≤
          2 * (χ₁ q.1 ^ 2 * (u t q.1 - u t q.2) ^ 2) +
          2 * ((χ₁ q.1 - χ₁ q.2) ^ 2 * u t q.2 ^ 2) := by
        nlinarith [sq_nonneg (χ₁ q.1 * (u t q.1 - u t q.2) - (χ₁ q.1 - χ₁ q.2) * u t q.2)]
      rw [hsplit]
      nlinarith [sq_nonneg (u t q.1 - u t q.2), sq_nonneg (χ₁ q.1 - χ₁ q.2)]
    have hmul := mul_le_mul_of_nonneg_right hsq hJ_nn
    linarith
  have hu_in_zero : ∀ x, x ∉ Metric.ball x₀ r₄ → u_in x = 0 := fun x hx ↦ by
    have hle : r₃ ≤ ‖x - x₀‖ := by
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx; linarith
    dsimp only [u_in, χ₁]; rw [radialCutoff_eq_zero hr₂₃ hle, zero_mul]
  have hu_in_dom : u_in ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ :=
    mem_dirichletDomain_univ_of_compactSupport_subset hsys.admissible hD hr₄R hball
      hu_in_dom_D hu_in_zero hu_in_2
  have hu_in_supp_sub : Function.support u_in ⊆ Metric.closedBall x₀ r₃ := fun x hx ↦ by
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (by dsimp only [u_in, χ₁]; rw [radialCutoff_eq_zero hr₂₃ hnot.le, zero_mul])
  have hu_in_supp : HasCompactSupport u_in :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r₃) hu_in_supp_sub
  have hu_in_tsupp_D : tsupport u_in ⊆ D :=
    (closure_minimal hu_in_supp_sub Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (hr₃₄.trans hr₄R)).trans hball)
  have hlim_in := tendsto_approxDirichletForm_of_compactSupport hsys hD hu_in_dom hφ_dom
    hu_in_supp hφ_supp hu_in_tsupp_D hφ_sub_D hu_in_2 hφ2
  have hint_in : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u_in q.1 - u_in q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (volume.prod volume) := by
    have h1 := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain hψt hκ hu_in_dom hφ_dom
    rwa [Set.univ_prod_univ, integrableOn_univ] at h1
  rw [nonlocalEuclideanDirichletForm_eq_integral_prod hψt hκ hu_in_dom hφ_dom,
    Set.univ_prod_univ, setIntegral_univ] at hlim_in
  -- Exterior piece u_out: split φ = φ_+ - φ_- and apply off-support jump limit.
  let φ_pos : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (φ x) 0
  let φ_neg : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (-φ x) 0
  have hφp_cont : Continuous φ_pos := hφ_cont.max continuous_const
  have hφn_cont : Continuous φ_neg := hφ_cont.neg.max continuous_const
  have hφp_sub : tsupport φ_pos ⊆ Metric.ball x₀ r :=
    (closure_mono fun x hx ↦ by
      by_contra hnot
      have h0 : φ x = 0 := by simpa [Function.mem_support] using hnot
      exact hx (by dsimp only [φ_pos]; rw [h0, max_self])).trans hφ_sub
  have hφn_sub : tsupport φ_neg ⊆ Metric.ball x₀ r :=
    (closure_mono fun x hx ↦ by
      by_contra hnot
      have h0 : φ x = 0 := by simpa [Function.mem_support] using hnot
      exact hx (by dsimp only [φ_neg]; rw [h0, neg_zero, max_self])).trans hφ_sub
  have hφp_supp : HasCompactSupport φ_pos :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_closure.trans hφp_sub).trans Metric.ball_subset_closedBall)
  have hφn_supp : HasCompactSupport φ_neg :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_closure.trans hφn_sub).trans Metric.ball_subset_closedBall)
  have hφp2 : IntegrableOn (fun x ↦ φ_pos x ^ 2) D volume :=
    ((hφp_cont.pow 2).integrable_of_hasCompactSupport
      (hφp_supp.comp_left (zero_pow two_ne_zero))).integrableOn
  have hφn2 : IntegrableOn (fun x ↦ φ_neg x ^ 2) D volume :=
    ((hφn_cont.pow 2).integrable_of_hasCompactSupport
      (hφn_supp.comp_left (zero_pow two_ne_zero))).integrableOn
  have hu_out_cont : ContinuousOn u_out D :=
    (continuousOn_const.sub hχ₁_lip.continuous.continuousOn).mul hu_cont
  have hu_out_nn : ∀ y, 0 ≤ u_out y := fun y ↦
    mul_nonneg (sub_nonneg.mpr (hχ₁_bd y).2) (hu_nn y)
  have hu_out_le : ∀ y, u_out y ≤ M := fun y ↦
    (mul_le_of_le_one_left (hu_nn y) (by linarith [(hχ₁_bd y).1])).trans (hu_le_M y)
  have hu_out_zero_ball : ∀ y ∈ Metric.ball x₀ r₂, u_out y = 0 := fun y hy ↦ by
    have hle : ‖y - x₀‖ ≤ r₂ := (Metric.mem_ball.mp hy).le |> fun h ↦ by rwa [dist_eq_norm] at h
    dsimp only [u_out, χ₁]; rw [radialCutoff_eq_one hr₂₃ hle, sub_self, zero_mul]
  have hlim_pos := tendsto_offSupport_heatKernel_of_continuous hsys hD hr hrr₂ hr₂R hball
    hφp_cont (fun _ ↦ le_max_right _ _) hφp_sub hu_out_m hu_out_cont hu_out_nn hu_out_le
    hu_out_zero_ball
  have hlim_neg := tendsto_offSupport_heatKernel_of_continuous hsys hD hr hrr₂ hr₂R hball
    hφn_cont (fun _ ↦ le_max_right _ _) hφn_sub hu_out_m hu_out_cont hu_out_nn hu_out_le
    hu_out_zero_ball
  -- Rewrite approxDirichletForm pD D δ u_out φ as -(pos - neg).
  have hsep_out_1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
    integrable_separated_mul_jumpKernel hsys.admissible hrr₂ (abs_nonneg Mφ |> fun _ ↦
      (le_max_left (|Mφ|) 1 |> fun _ ↦ by positivity : 0 ≤ max Mφ 0)) hM_pos.le
      hφ_cont.measurable hu_out_m
      (fun x ↦ (hMφ x).trans (le_max_left _ _))
      (fun y ↦ by rw [abs_of_nonneg (hu_out_nn y)]; exact hu_out_le y)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hφ_sub hm))) hu_out_zero_ball
  have hmp := Measure.measurePreserving_swap
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hsep_out_2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      u_out q.1 * φ q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) := by
    have hcomp :=
      (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hsep_out_1
    refine hcomp.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [hJ_symm q.2 q.1]; ring
  have hpt_out : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 =
      -(φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 +
        u_out q.1 * φ q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) := fun q ↦ by
    have hvan : ∀ z, u_out z * φ z = 0 := fun z ↦ by
      by_cases hz : z ∈ Metric.ball x₀ r₂
      · rw [hu_out_zero_ball z hz, zero_mul]
      · have hnot : z ∉ tsupport φ := fun hm ↦ hz (Metric.ball_subset_ball hrr₂.le (hφ_sub hm))
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    have h1 := hvan q.1; have h2 := hvan q.2
    linear_combination (h1 + h2) * stableLikeJumpKernel β α ψp κ q.1 q.2
  have hint_out : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (volume.prod volume) :=
    (hsep_out_1.add hsep_out_2).neg.congr (ae_of_all _ fun q ↦ (hpt_out q).symm)
  have hlim_out : Tendsto (fun δ : ℝ ↦ approxDirichletForm pD D δ u_out φ)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume))) := by
    have htarget : (1 / 2 : ℝ) * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) =
        -((∫ q in D ×ˢ D, φ_pos q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume)) -
          (∫ q in D ×ˢ D, φ_neg q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume))) := by
      have hswap_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          u_out q.1 * φ q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
          ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) := by
        have hcomp := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        rw [← hcomp]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        dsimp only [Prod.swap]; rw [hJ_symm q.2 q.1]; ring
      rw [integral_congr_ae (ae_of_all _ hpt_out), integral_neg,
        integral_add hsep_out_1 hsep_out_2, hswap_eq]
      have hsep_p : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          φ_pos q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
        integrable_separated_mul_jumpKernel hsys.admissible hrr₂ (le_max_right Mφ 0) hM_pos.le
          hφp_cont.measurable hu_out_m
          (fun x ↦ by
            rw [abs_of_nonneg (le_max_right _ _)]
            exact max_le ((le_abs_self _).trans ((hMφ x).trans (le_max_left _ _)))
              (le_max_right _ _))
          (fun y ↦ by rw [abs_of_nonneg (hu_out_nn y)]; exact hu_out_le y)
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hφp_sub hm))) hu_out_zero_ball
      have hsep_n : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          φ_neg q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
        integrable_separated_mul_jumpKernel hsys.admissible hrr₂ (le_max_right Mφ 0) hM_pos.le
          hφn_cont.measurable hu_out_m
          (fun x ↦ by
            rw [abs_of_nonneg (le_max_right _ _)]
            exact max_le ((neg_le_abs _).trans ((hMφ x).trans (le_max_left _ _)))
              (le_max_right _ _))
          (fun y ↦ by rw [abs_of_nonneg (hu_out_nn y)]; exact hu_out_le y)
          (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hφn_sub hm))) hu_out_zero_ball
      have hDD_eq : ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) =
          ∫ q in D ×ˢ D, φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume) := by
        rw [← integral_indicator (hD.measurableSet.prod hD.measurableSet)]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        by_cases hq : q ∈ D ×ˢ D
        · rw [Set.indicator_of_mem hq]
        · rw [Set.indicator_of_notMem hq]
          by_cases h1 : q.1 ∈ D
          · have h2 : q.2 ∉ D := fun hm ↦ hq ⟨h1, hm⟩
            dsimp only [u_out]; rw [hu_zero q.2 h2, mul_zero, mul_zero, zero_mul]
          · have hnot : q.1 ∉ tsupport φ := fun hm ↦ h1 (hφ_sub_D hm)
            dsimp only
            rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
      rw [hDD_eq, ← integral_sub hsep_p.integrableOn hsep_n.integrableOn]
      have hsub_eq : (∫ q in D ×ˢ D,
          (φ_pos q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
          φ_neg q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2) ∂(volume.prod volume)) =
          ∫ q in D ×ˢ D, φ q.1 * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume) := by
        refine setIntegral_congr_fun (hD.measurableSet.prod hD.measurableSet) fun q _ ↦ ?_
        have hdecomp : φ_pos q.1 - φ_neg q.1 = φ q.1 := by
          dsimp only [φ_pos, φ_neg]
          rcases le_total 0 (φ q.1) with hle | hle
          · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
        linear_combination hdecomp * u_out q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2
      rw [hsub_eq]; ring
    rw [htarget]
    refine (hlim_pos.sub hlim_neg).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : 0 < δ := hδ
    have hP_int_p : IntegrableOn (fun x ↦ φ_pos x * ∫ y in D, pD D δ x y * u_out y) D volume :=
      (integrableOn_mul_killedSemigroup hpD hδ'.le hφp_cont.measurable hu_out_m
        hφp2 hu_out_2.integrableOn).congr_fun
        (fun x _ ↦ by dsimp only; rw [killedSemigroup_of_pos hδ']) hD.measurableSet
    have hP_int_n : IntegrableOn (fun x ↦ φ_neg x * ∫ y in D, pD D δ x y * u_out y) D volume :=
      (integrableOn_mul_killedSemigroup hpD hδ'.le hφn_cont.measurable hu_out_m
        hφn2 hu_out_2.integrableOn).congr_fun
        (fun x _ ↦ by dsimp only; rw [killedSemigroup_of_pos hδ']) hD.measurableSet
    rw [approxDirichletForm_symm hpD hδ' hu_out_m hφ_cont.measurable
        hu_out_2.integrableOn hφ2.integrableOn,
      approxDirichletForm_eq_sub hpD hδ' hφ_cont.measurable hu_out_m
        hφ2.integrableOn hu_out_2.integrableOn]
    have hzero_prod : ∫ x in D, φ x * u_out x = 0 := by
      have h0 : ∀ x, φ x * u_out x = 0 := fun x ↦ by
        by_cases hx : x ∈ Metric.ball x₀ r₂
        · rw [hu_out_zero_ball x hx, mul_zero]
        · have hnot : x ∉ tsupport φ := fun hm ↦ hx (Metric.ball_subset_ball hrr₂.le (hφ_sub hm))
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      simp_rw [h0]; simp
    rw [hzero_prod, zero_sub, mul_neg, ← mul_sub, ← integral_sub hP_int_p hP_int_n]
    congr 2
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    rw [killedSemigroup_of_pos hδ']
    have hdecomp : φ_pos x - φ_neg x = φ x := by
      dsimp only [φ_pos, φ_neg]
      rcases le_total 0 (φ x) with hle | hle
      · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    linear_combination hdecomp * (∫ y in D, pD D δ x y * u_out y)
  -- Combine u_in + u_out = u(t) and equate the LHS and RHS limits.
  have hsum_pt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (u t q.1 - u t q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 =
      (u_in q.1 - u_in q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 +
        (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2 :=
    fun q ↦ by dsimp only [u_in, u_out]; ring
  have hint_total : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u t q.1 - u t q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (volume.prod volume) :=
    (hint_in.add hint_out).congr (ae_of_all _ fun q ↦ (hsum_pt q).symm)
  refine ⟨hint_total, ?_⟩
  have hrhs_lim : Tendsto (fun δ : ℝ ↦ approxDirichletForm pD D δ (u t) φ)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u t q.1 - u t q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume))) := by
    have hrhs_eq : (1 / 2 : ℝ) * ∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (u t q.1 - u t q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) =
        (1 / 2 : ℝ) * (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (u_in q.1 - u_in q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume)) +
          (1 / 2 : ℝ) * (∫ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (u_out q.1 - u_out q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
            ∂(volume.prod volume)) := by
      rw [integral_congr_ae (ae_of_all _ hsum_pt), integral_add hint_in hint_out, mul_add]
    rw [hrhs_eq]
    refine (hlim_in.add hlim_out).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hu_eq : u t = fun x ↦ u_in x + u_out x := by ext x; dsimp only [u_in, u_out]; ring
    conv_rhs => rw [hu_eq]
    exact (approxDirichletForm_add_left hpD hδ hu_in_m hu_out_m hφ_cont.measurable
      hu_in_2.integrableOn hu_out_2.integrableOn hφ2.integrableOn).symm
  have huniq := tendsto_nhds_unique hlhs_lim hrhs_lim
  linarith

end WeakCaloricEquation

end ProbabilityTheory
