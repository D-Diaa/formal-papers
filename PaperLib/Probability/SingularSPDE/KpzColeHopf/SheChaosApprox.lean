module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.PathKernelBounds
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.ChaosHyper
public import PaperLib.Probability.SingularSPDE.KpzColeHopf.MildShe
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Wiener Chaos Expansion for the Mollified 1D Multiplicative SHE

This module establishes the exact $L^2(\mu)$ Wiener chaos decomposition and two-path covariance
identity for the renormalized mollified 1D multiplicative stochastic heat equation
`classicalHeatSol (ξEps om) (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε) w₀`:

* `sheApproxChaosKernel`: the $n$-th ordered Wiener chaos kernel
  $g_n^{(\varepsilon)}(t, x; z) = \mathbb{E}_B[w_0(x + \sqrt{2}B_t)\,\Phi_\varepsilon(t, B)
  \prod_{j=1}^n K_\varepsilon(t, x, B; z_j)]$.
* `integral_sheApproxChaosKernel_mul_eq`: two-path covariance identity expressing the
  $L^2(\Delta_n)$ inner product of two mollified chaos kernels via `pairCov ^ n`.
* `classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral`: exact $L^2(\mu)$ Wiener chaos
  expansion $w_\varepsilon(t, x) = \sum_{n=0}^\infty I_n^{\mathrm{ord}}(g_n^{(\varepsilon)}(t, x))$
  proved via the Feynman–Kac formula and Cameron–Martin orthogonality.
-/

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section ApproxChaosKernel

/-- The $n$-th ordered Wiener chaos kernel of the renormalized mollified 1D multiplicative SHE:
$$g_n^{(\varepsilon)}(t, x; z) = \mathbb{E}_B\!\left[w_0(x + \sqrt{2}B_t)\,\Phi_\varepsilon(t, B)
  \prod_{j=0}^{n-1} K_\varepsilon(t, x, B; z_j)\right].$$ -/
public noncomputable def sheApproxChaosKernel (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (n : ℕ) (t : ℝ) (x : UnitAddTorus (Fin 1))
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) : ℝ :=
  ∫ omB, w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
    ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j) ∂stdWienerInfinitePi

@[simp] public lemma sheApproxChaosKernel_apply (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (n : ℕ) (t : ℝ) (x : UnitAddTorus (Fin 1))
    (z : Fin n → ℝ × UnitAddTorus (Fin 1)) :
    sheApproxChaosKernel ρ ε w₀ n t x z =
      ∫ omB, w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
        ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)
      ∂stdWienerInfinitePi := by rfl

/-- At chaos order $n = 0$, `sheApproxChaosKernel` reduces to the renormalized Feynman–Kac
expectation $\mathbb{E}_B[w_0(x + \sqrt{2}B_t)\,\Phi_\varepsilon(t, B)]$. -/
public lemma sheApproxChaosKernel_zero (ρ : ℝ × (Fin 1 → ℝ) → ℝ) (ε : ℝ)
    (w₀ : UnitAddTorus (Fin 1) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin 1))
    (z : Fin 0 → ℝ × UnitAddTorus (Fin 1)) :
    sheApproxChaosKernel ρ ε w₀ 0 t x z =
      ∫ omB, w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB)
        ∂stdWienerInfinitePi := by
  simp [sheApproxChaosKernel_apply]

/-- Deterministic uniform bound on `renormFactor` for fixed $\varepsilon$ and $t \ge 0$. -/
public lemma exists_bound_renormFactor {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ γ : C(ℝ≥0, ℝ), renormFactor ρ ε t γ ≤ E := by
  obtain ⟨B, hB_nn, hB⟩ := abs_rectPairCov_le_const hρ ε ht ht
  refine ⟨Real.exp ((1 / 2 : ℝ) * B + |kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε| * t),
    (Real.exp_pos _).le, fun γ ↦ ?_⟩
  rw [renormFactor_apply]
  refine Real.exp_le_exp.mpr ?_
  have hq_eq : pathQuad ρ ε t γ = (1 / 2 : ℝ) * rectPairCov ρ ε t t 0 γ γ := by
    simp [pathQuad_apply, rectPairCov_apply]
  have hq_le : pathQuad ρ ε t γ ≤ (1 / 2 : ℝ) * B := by
    rw [hq_eq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB 0 γ γ)) (by norm_num)
  have hc_le : -(kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε * t) ≤
      |kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε| * t := by
    have h1 := neg_le_abs (kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε)
    nlinarith
  linarith

/-- Deterministic uniform bound on `pathNoiseKernel` for fixed $\varepsilon$ and $t \ge 0$. -/
public lemma exists_bound_pathNoiseKernel {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x γ sy, |pathNoiseKernel ρ ε t x γ sy| ≤ K := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_torusPeriodizedKernel hρ.1.continuous hρ.2.1 ε
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  refine ⟨t * C, by positivity, fun x γ sy ↦ ?_⟩
  rw [pathNoiseKernel_apply, ← Real.norm_eq_abs]
  have hint_c : Continuous fun u : ℝ ↦ torusPeriodizedKernel 1 ρ ε
      (t - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2) :=
    hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          (γ.continuous.comp continuous_real_toNNReal)))).sub continuous_const))
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ u in Ioc (0 : ℝ) t, ‖torusPeriodizedKernel 1 ρ ε
          (t - u - sy.1, (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * γ u.toNNReal) - sy.2)‖
      ≤ ∫ _ in Ioc (0 : ℝ) t, C := setIntegral_mono_on hint_c.norm.integrableOn_Ioc
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun _ _ ↦ hC _
    _ = t * C := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal ht]

/-- Joint continuity of `(γ, sy) ↦ pathNoiseKernel ρ ε t x γ sy`. -/
public lemma continuous_pathNoiseKernel_joint {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) (t : ℝ) (x : UnitAddTorus (Fin 1)) :
    Continuous fun p : C(ℝ≥0, ℝ) × (ℝ × UnitAddTorus (Fin 1)) ↦
      pathNoiseKernel ρ ε t x p.1 p.2 := by
  have hper_c := continuous_torusPeriodizedKernel_of_continuous hρ.1.continuous hρ.2.1 ε
  obtain ⟨C, _, hC⟩ := exists_bound_torusPeriodizedKernel hρ.1.continuous hρ.2.1 ε
  have heq : (fun p : C(ℝ≥0, ℝ) × (ℝ × UnitAddTorus (Fin 1)) ↦
      pathNoiseKernel ρ ε t x p.1 p.2) = fun p ↦
      ∫ u in Ioc (0 : ℝ) t, torusPeriodizedKernel 1 ρ ε
        (t - u - p.2.1,
          (x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * p.1 u.toNNReal) - p.2.2) :=
    funext fun p ↦ pathNoiseKernel_apply ρ ε t x p.1 p.2
  rw [heq]
  refine continuous_of_dominated (bound := fun _ ↦ C) (fun p ↦ ?_) (fun _ ↦ .of_forall fun _ ↦ hC _)
    (integrableOn_const (μ := (volume : Measure ℝ)) (hs := measure_Ioc_lt_top.ne))
    (.of_forall fun u ↦ ?_)
  · exact (hper_c.comp (((continuous_const.sub continuous_id).sub continuous_const).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          (p.1.continuous.comp continuous_real_toNNReal)))).sub
        continuous_const))).aestronglyMeasurable
  · exact hper_c.comp (((continuous_const.sub (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.comp
        (continuous_pi fun _ ↦ continuous_const.mul
          ((continuous_eval_const u.toNNReal).comp continuous_fst)))).sub
        (continuous_snd.comp continuous_snd)))

/-- Continuity and finite time support of `sheApproxChaosKernel` for fixed
$\varepsilon, t \ge 0$. -/
public lemma continuous_and_support_sheApproxChaosKernel {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    Continuous (sheApproxChaosKernel ρ ε w₀ n t x) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Fin n → ℝ × UnitAddTorus (Fin 1),
        (∃ j : Fin n, A < |(z j).1|) → sheApproxChaosKernel ρ ε w₀ n t x z = 0 := by
  obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuousOn
  have hMw_nn : 0 ≤ max 0 Mw := le_max_left 0 Mw
  obtain ⟨E, hE_nn, hE⟩ := exists_bound_renormFactor hρ ε ht
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_pathNoiseKernel hρ ε ht
  obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.2.1 ε
  have hphi_c := continuous_renormFactor hρ ε ht
  have hk_c := continuous_pathNoiseKernel_joint hρ ε t x
  constructor
  · refine continuous_of_dominated (bound := fun _ ↦ max 0 Mw * E * K ^ n)
      (fun z ↦ ?_) (fun z ↦ .of_forall fun omB ↦ ?_) (integrable_const _) (.of_forall fun omB ↦ ?_)
    · exact (((hw₀.measurable.comp (measurable_torusBM x t)).mul
        (hphi_c.measurable.comp measurable_gluedWienerPath)).mul
        (Finset.measurable_prod _ fun j _ ↦ hk_c.measurable.comp
          (measurable_gluedWienerPath.prodMk measurable_const))).aestronglyMeasurable
    · have hp : 0 < renormFactor ρ ε t (gluedWienerPath omB) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
      have h1 : |w₀ (torusBM x t omB)| ≤ max 0 Mw :=
        (Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw)
      have h2 : ∏ j : Fin n, |pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)| ≤ K ^ n := by
        calc ∏ j : Fin n, |pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)|
            ≤ ∏ _j : Fin n, K := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ hK x _ (z j)
          _ = K ^ n := by simp
      exact mul_le_mul (mul_le_mul h1 (hE _) hp.le hMw_nn) h2
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    · exact continuous_const.mul (continuous_finsetProd _ fun j _ ↦
        hk_c.comp (continuous_const.prodMk (continuous_apply j)))
  · refine ⟨t + R + 1, by linarith, fun z ⟨j, hj⟩ ↦ ?_⟩
    rw [sheApproxChaosKernel_apply]
    refine integral_eq_zero_of_ae (.of_forall fun omB ↦ ?_)
    have hkj : pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j) = 0 := by
      rw [pathNoiseKernel_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hR_zero _ ?_ _
      have htri := abs_sub_abs_le_abs_sub (z j).1 (t - u)
      have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      rw [abs_sub_comm (z j).1 (t - u)] at htri
      linarith
    dsimp only [Pi.zero_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hkj, mul_zero]

/-- A symmetric time-cylinder box `[-A, A]^n × (𝕋¹)^n` is measurable with finite
`orderedSimplexMeasure n` measure. -/
private lemma orderedSimplexMeasure_box_lt_top (n : ℕ) (A : ℝ) :
    let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
      Set.univ.pi fun _ : Fin n ↦ Icc (-A) A ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
    MeasurableSet box ∧ orderedSimplexMeasure n box < ⊤ := by
  intro box
  refine ⟨MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.prod MeasurableSet.univ, ?_⟩
  have hle : orderedSimplexMeasure n box ≤
      (Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1) box :=
    Measure.restrict_apply_le _ _
  refine lt_of_le_of_lt hle ?_
  rw [Measure.pi_pi]
  refine ENNReal.prod_lt_top fun _ _ ↦ ?_
  change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1))))
    (Icc (-A) A ×ˢ univ) < ⊤
  rw [Measure.prod_prod, Real.volume_Icc, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- For fixed $\varepsilon$, $t \ge 0$, and continuous $w_0$, `sheApproxChaosKernel` belongs to
$L^2(\Delta_n)$. -/
public lemma memLp_sheApproxChaosKernel {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsParabolicMollifier 1 ρ) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {w₀ : UnitAddTorus (Fin 1) → ℝ} (hw₀ : Continuous w₀)
    (x : UnitAddTorus (Fin 1)) (n : ℕ) :
    MemLp (sheApproxChaosKernel ρ ε w₀ n t x) 2 (orderedSimplexMeasure n) := by
  obtain ⟨hc, A, hA_nn, hA⟩ := continuous_and_support_sheApproxChaosKernel hρ ε ht hw₀ x n
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-(A + 1)) (A + 1) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  have hcomp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc.prod isCompact_univ
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n (A + 1)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  refine (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr ?_
  have hind : Integrable (box.indicator fun _ ↦ (max 0 C) ^ 2) (orderedSimplexMeasure n) :=
    (integrable_indicator_iff hbox_m).mpr (integrableOn_const (hs := hbox_fin.ne))
  refine hind.mono' (hc.measurable.pow_const 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ box
  · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((Real.norm_eq_abs _ ▸ hC z hz).trans (le_max_right 0 C)) 2
  · rw [Set.indicator_of_notMem hz]
    have hex : ∃ j : Fin n, A < |(z j).1| := by
      dsimp only [box] at hz
      simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
        not_le] at hz
      obtain ⟨j, h1 | h2⟩ := hz
      · exact ⟨j, by rw [abs_of_neg (by linarith)]; linarith⟩
      · exact ⟨j, by rw [abs_of_pos (by linarith)]; linarith⟩
    rw [hA z hex, zero_pow (by norm_num), norm_zero]

/-- **Two-path covariance identity for `sheApproxChaosKernel`**: the $L^2(\Delta_n)$ inner product
of two mollified chaos kernels at the same time $t$ equals $(n!)^{-1}$ times the two-path
Brownian expectation weighted by `pairCov ^ n`. -/
public theorem integral_sheApproxChaosKernel_mul_eq {ρ : ℝ × (Fin 1 → ℝ) → ℝ}
    (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    {w₁ w₂ : UnitAddTorus (Fin 1) → ℝ} (hw₁ : Continuous w₁) (hw₂ : Continuous w₂)
    (x₁ x₂ : UnitAddTorus (Fin 1)) (n : ℕ) :
    ∫ z, sheApproxChaosKernel ρ ε w₁ n t x₁ z * sheApproxChaosKernel ρ ε w₂ n t x₂ z
        ∂orderedSimplexMeasure n =
      ((n.factorial : ℝ)⁻¹) * ∫ p,
        (w₁ (torusBM x₁ t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₂ (torusBM x₂ t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        pairCov ρ ε t (x₁ - x₂) (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n
      ∂kpzBM2Measure := by
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hw₁.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hw₂.continuousOn
  obtain ⟨E, hE_nn, hE⟩ := exists_bound_renormFactor hρ.1 ε ht
  obtain ⟨K, hK_nn, hK⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht
  obtain ⟨R, hR_nn, hR_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
  have hphi_c := continuous_renormFactor hρ.1 ε ht
  have hk₁_c := continuous_pathNoiseKernel_joint hρ.1 ε t x₁
  have hk₂_c := continuous_pathNoiseKernel_joint hρ.1 ε t x₂
  let W₁ : (ℕ → C(unitInterval, ℝ)) → ℝ := fun omB ↦
    w₁ (torusBM x₁ t omB) * renormFactor ρ ε t (gluedWienerPath omB)
  let W₂ : (ℕ → C(unitInterval, ℝ)) → ℝ := fun omB ↦
    w₂ (torusBM x₂ t omB) * renormFactor ρ ε t (gluedWienerPath omB)
  let Φ : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
      ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun zp ↦
    (W₁ zp.2.1 * ∏ j : Fin n, pathNoiseKernel ρ ε t x₁ (gluedWienerPath zp.2.1) (zp.1 j)) *
    (W₂ zp.2.2 * ∏ j : Fin n, pathNoiseKernel ρ ε t x₂ (gluedWienerPath zp.2.2) (zp.1 j))
  have hΦ_m : Measurable Φ := by
    have hW₁_m : Measurable W₁ :=
      (hw₁.measurable.comp (measurable_torusBM x₁ t)).mul
        (hphi_c.measurable.comp measurable_gluedWienerPath)
    have hW₂_m : Measurable W₂ :=
      (hw₂.measurable.comp (measurable_torusBM x₂ t)).mul
        (hphi_c.measurable.comp measurable_gluedWienerPath)
    refine ((hW₁_m.comp (measurable_fst.comp measurable_snd)).mul
      (Finset.measurable_prod _ fun j _ ↦ hk₁_c.measurable.comp
        ((measurable_gluedWienerPath.comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply j).comp measurable_fst)))).mul ?_
    exact (hW₂_m.comp (measurable_snd.comp measurable_snd)).mul
      (Finset.measurable_prod _ fun j _ ↦ hk₂_c.measurable.comp
        ((measurable_gluedWienerPath.comp (measurable_snd.comp measurable_snd)).prodMk
          ((measurable_pi_apply j).comp measurable_fst)))
  let A : ℝ := t + R + 1
  let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-A) A ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
  obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n A
  let B : ℝ := (max 0 M₁ * E * K ^ n) * (max 0 M₂ * E * K ^ n)
  have hΦ_int : Integrable Φ ((orderedSimplexMeasure n).prod kpzBM2Measure) := by
    have hind : Integrable (fun zp : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
          ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
        (box ×ˢ (univ : Set ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))))).indicator
          (fun _ ↦ B) zp) ((orderedSimplexMeasure n).prod kpzBM2Measure) := by
      refine (integrable_indicator_iff (hbox_m.prod MeasurableSet.univ)).mpr
        (integrableOn_const (hs := ?_))
      rw [Measure.prod_prod, measure_univ, mul_one]; exact hbox_fin.ne
    refine hind.mono' hΦ_m.aestronglyMeasurable (.of_forall fun zp ↦ ?_)
    by_cases hmem : zp.1 ∈ box
    · rw [Set.indicator_of_mem (s := box ×ˢ univ) ⟨hmem, mem_univ _⟩]
      have hp1 : 0 < renormFactor ρ ε t (gluedWienerPath zp.2.1) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      have hp2 : 0 < renormFactor ρ ε t (gluedWienerPath zp.2.2) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      have hb1 : |W₁ zp.2.1 * ∏ j : Fin n, pathNoiseKernel ρ ε t x₁
          (gluedWienerPath zp.2.1) (zp.1 j)| ≤ max 0 M₁ * E * K ^ n := by
        dsimp only [W₁]
        rw [abs_mul, abs_mul, abs_of_pos hp1, Finset.abs_prod]
        refine mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hM₁ _ (mem_univ _)).trans
          (le_max_right 0 M₁)) (hE _) hp1.le (le_max_left 0 M₁)) ?_
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        calc ∏ j : Fin n, |pathNoiseKernel ρ ε t x₁ (gluedWienerPath zp.2.1) (zp.1 j)|
            ≤ ∏ _j : Fin n, K := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ hK x₁ _ (zp.1 j)
          _ = K ^ n := by simp
      have hb2 : |W₂ zp.2.2 * ∏ j : Fin n, pathNoiseKernel ρ ε t x₂
          (gluedWienerPath zp.2.2) (zp.1 j)| ≤ max 0 M₂ * E * K ^ n := by
        dsimp only [W₂]
        rw [abs_mul, abs_mul, abs_of_pos hp2, Finset.abs_prod]
        refine mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hM₂ _ (mem_univ _)).trans
          (le_max_right 0 M₂)) (hE _) hp2.le (le_max_left 0 M₂)) ?_
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        calc ∏ j : Fin n, |pathNoiseKernel ρ ε t x₂ (gluedWienerPath zp.2.2) (zp.1 j)|
            ≤ ∏ _j : Fin n, K := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun j _ ↦ hK x₂ _ (zp.1 j)
          _ = K ^ n := by simp
      dsimp only [Φ, B]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem (s := box ×ˢ univ) (fun hm ↦ hmem hm.1)]
      have hex : ∃ j : Fin n, A < |(zp.1 j).1| := by
        dsimp only [box] at hmem
        simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
          not_le] at hmem
        obtain ⟨j, h1 | h2⟩ := hmem
        · exact ⟨j, by rw [abs_of_neg (by linarith [hR_nn, ht])]; linarith⟩
        · exact ⟨j, by rw [abs_of_pos (by linarith [hR_nn, ht])]; linarith⟩
      obtain ⟨j, hj⟩ := hex
      have hkj : pathNoiseKernel ρ ε t x₁ (gluedWienerPath zp.2.1) (zp.1 j) = 0 := by
        rw [pathNoiseKernel_apply]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hR_zero _ ?_ _
        have htri := abs_sub_abs_le_abs_sub (zp.1 j).1 (t - u)
        have htu : |t - u| ≤ t := abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
        rw [abs_sub_comm (zp.1 j).1 (t - u)] at htri
        dsimp only [A] at hj; linarith
      have h0 : Φ zp = 0 := by
        dsimp only [Φ]; rw [Finset.prod_eq_zero (Finset.mem_univ j) hkj, mul_zero, zero_mul]
      rw [h0, norm_zero]
  have hlhs : ∫ z, sheApproxChaosKernel ρ ε w₁ n t x₁ z * sheApproxChaosKernel ρ ε w₂ n t x₂ z
        ∂orderedSimplexMeasure n =
      ∫ z, (∫ p, Φ (z, p) ∂kpzBM2Measure) ∂orderedSimplexMeasure n := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [sheApproxChaosKernel_apply, Φ, W₁, W₂, kpzBM2Measure_def]
    exact (integral_prod_mul _ _).symm
  have : SigmaFinite (orderedSimplexMeasure n) :=
    inferInstanceAs (SigmaFinite
      ((Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict (orderedSimplex n)))
  rw [hlhs, integral_integral_swap hΦ_int]
  have hinner : ∀ p : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)),
      ∫ z, Φ (z, p) ∂orderedSimplexMeasure n =
        ((n.factorial : ℝ)⁻¹) * (W₁ p.1 * W₂ p.2 *
          pairCov ρ ε t (x₁ - x₂) (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n) := fun p ↦ by
    have hrew : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦ Φ (z, p)) =
        fun z ↦ (W₁ p.1 * W₂ p.2) * ∏ j : Fin n,
          (pathNoiseKernel ρ ε t x₁ (gluedWienerPath p.1) (z j) *
            pathNoiseKernel ρ ε t x₂ (gluedWienerPath p.2) (z j)) := funext fun z ↦ by
      dsimp only [Φ]; rw [Finset.prod_mul_distrib]; ring
    rw [hrew, integral_const_mul]
    have hmul_int : Integrable (fun sy ↦
        pathNoiseKernel ρ ε t x₁ (gluedWienerPath p.1) sy *
          pathNoiseKernel ρ ε t x₂ (gluedWienerPath p.2) sy) (torusSpaceTimeMeasure 1) :=
      (pathNoiseKernel_memLp_two hρ.1 ε ht x₁ _).integrable_mul
        (pathNoiseKernel_memLp_two hρ.1 ε ht x₂ _)
    rw [integral_orderedSimplex_prod_eq_div_factorial n hmul_int,
      integral_pathNoiseKernel_mul_eq_pairCov hρ hε ht x₁ x₂ _ _, div_eq_inv_mul]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]

end ApproxChaosKernel

section ExactChaosExpansion

/-- Product expectation of two Wick exponentials equals
$\exp(\langle \varphi_1, \varphi_2 \rangle)$. -/
private lemma integral_wickExpFun_mul_wickExpFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {φ₁ φ₂ : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hφ₁ : MemLp φ₁ 2 (torusSpaceTimeMeasure 1)) (hφ₂ : MemLp φ₂ 2 (torusSpaceTimeMeasure 1)) :
    ∫ om, wickExpFun W φ₁ om * wickExpFun W φ₂ om ∂μ =
      Real.exp (∫ z, φ₁ z * φ₂ z ∂torusSpaceTimeMeasure 1) := by
  have hae : (fun om ↦ wickExpFun W φ₁ om * wickExpFun W φ₂ om) =ᵐ[μ]
      fun om ↦ Real.exp (-((∫ z, (φ₁ z) ^ 2 ∂torusSpaceTimeMeasure 1) / 2 +
        (∫ z, (φ₂ z) ^ 2 ∂torusSpaceTimeMeasure 1) / 2)) *
        Real.exp (1 * W (φ₁ + φ₂) om) := by
    filter_upwards [hW.map_add φ₁ φ₂ hφ₁ hφ₂] with om hadd
    simp only [wickExpFun_apply, one_mul, ← Real.exp_add]
    congr 1; rw [hadd, Pi.add_apply]; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_exp_mul_whiteNoise hW (hφ₁.add hφ₂) 1, ← Real.exp_add]
  congr 1
  have h1 : Integrable (fun z ↦ (φ₁ z) ^ 2) (torusSpaceTimeMeasure 1) := hφ₁.integrable_sq
  have h2 : Integrable (fun z ↦ (φ₂ z) ^ 2) (torusSpaceTimeMeasure 1) := hφ₂.integrable_sq
  have h12 : Integrable (fun z ↦ 2 * (φ₁ z * φ₂ z)) (torusSpaceTimeMeasure 1) :=
    (hφ₁.integrable_mul hφ₂).const_mul 2
  have hexp : ∫ z, ((φ₁ + φ₂) z) ^ 2 ∂torusSpaceTimeMeasure 1 =
      (∫ z, (φ₁ z) ^ 2 ∂torusSpaceTimeMeasure 1) +
      2 * (∫ z, φ₁ z * φ₂ z ∂torusSpaceTimeMeasure 1) +
      ∫ z, (φ₂ z) ^ 2 ∂torusSpaceTimeMeasure 1 := by
    have hpt : (fun z ↦ ((φ₁ + φ₂) z) ^ 2) =
        fun z ↦ (φ₁ z) ^ 2 + 2 * (φ₁ z * φ₂ z) + (φ₂ z) ^ 2 :=
      funext fun z ↦ by dsimp only [Pi.add_apply]; ring
    have h1_12 : Integrable (fun z ↦ (φ₁ z) ^ 2 + 2 * (φ₁ z * φ₂ z)) (torusSpaceTimeMeasure 1) :=
      h1.add h12
    rw [hpt, integral_add h1_12 h2, integral_add h1 h12, integral_const_mul]
  rw [hexp]; ring

/-- Joint measurable modification of the Feynman–Kac integrand along a smooth mollified
white noise. -/
private lemma exists_feynmanKac_joint_mod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε)
    {ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps)
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    let c : ℝ := kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε
    ∃ F : Ω → (ℕ → C(unitInterval, ℝ)) → ℝ,
      Measurable (Function.uncurry F) ∧
      (∀ᵐ om ∂μ, classicalHeatSol (ξEps om) c w₀ (t, x) =
        ∫ omB, F om omB ∂stdWienerInfinitePi) ∧
      (∀ omB : ℕ → C(unitInterval, ℝ),
        (fun om ↦ F om omB) =ᵐ[μ] fun om ↦
          w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
            wickExpFun W (pathNoiseKernel ρ ε t x (gluedWienerPath omB)) om) ∧
      MemLp (Function.uncurry F) 2 (μ.prod stdWienerInfinitePi) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  intro c
  have hw₀_c : Continuous w₀ :=
    (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hξ.1)
  let E : Set Ω := Nᶜ
  have hEm : MeasurableSet E := hNm.compl
  have hE_ae : ∀ᵐ om ∂μ, om ∈ E := by rw [ae_iff]; simpa [E] using hN0
  have hE_sm : ∀ om ∈ E, ContDiff ℝ ∞ fun w : ℝ × (Fin 1 → ℝ) ↦
      ξEps om (w.1, torusQuotient 1 w.2) := fun om hom ↦ by
    by_contra hnot; exact hom (hsubN hnot)
  have hE_cont : ∀ om ∈ E, Continuous (ξEps om) := fun om hom ↦ by
    have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusQuotient 1)) :=
      IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuotient 1)
    exact hq.isQuotientMap.continuous_iff.mpr (hE_sm om hom).continuous
  let ξ' : (ℝ × UnitAddTorus (Fin 1)) → Ω → ℝ := fun sy om ↦ E.indicator (fun om' ↦ ξEps om' sy) om
  have hξ'_m : Measurable (Function.uncurry ξ') :=
    measurable_uncurry_of_continuous_of_measurable
      (fun om ↦ by
        by_cases hom : om ∈ E
        · have heq : (fun sy ↦ ξ' sy om) = ξEps om :=
            funext fun sy ↦ Set.indicator_of_mem hom _
          rw [heq]; exact hE_cont om hom
        · have heq : (fun sy ↦ ξ' sy om) = fun _ ↦ 0 :=
            funext fun sy ↦ Set.indicator_of_notMem hom _
          rw [heq]; exact continuous_const)
      (fun sy ↦ (hξ.2.1 sy).indicator hEm)
  let I : Ω → (ℕ → C(unitInterval, ℝ)) → ℝ := fun om omB ↦
    ∫ u in Ioc (0 : ℝ) t, (ξ' (t - u, torusBM x u omB) om - c)
  have hI_m : Measurable (Function.uncurry I) := by
    let G : (Ω × (ℕ → C(unitInterval, ℝ))) × ℝ → ℝ := fun p ↦
      ξ' (t - p.2, torusBM x p.2 p.1.2) p.1.1 - c
    have hbm_joint : Measurable fun p : (Ω × (ℕ → C(unitInterval, ℝ))) × ℝ ↦
        torusBM x p.2 p.1.2 := by
      have heval : Measurable fun p : (Ω × (ℕ → C(unitInterval, ℝ))) × ℝ ↦
          gluedWienerPath p.1.2 p.2.toNNReal :=
        continuous_eval.measurable.comp
          ((measurable_gluedWienerPath.comp (measurable_snd.comp measurable_fst)).prodMk
            (continuous_real_toNNReal.measurable.comp measurable_snd))
      have heq : (fun p : (Ω × (ℕ → C(unitInterval, ℝ))) × ℝ ↦ torusBM x p.2 p.1.2) =
          fun p ↦ x + torusQuotient 1 fun _ ↦ Real.sqrt 2 * gluedWienerPath p.1.2 p.2.toNNReal :=
        funext fun p ↦ by simp [torusBM_apply, gluedWienerPath_apply]
      rw [heq]
      exact measurable_const.add ((isOpenQuotientMap_torusQuotient 1).continuous.measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_const.mul heval))
    have hG_m : Measurable G :=
      (hξ'_m.comp (((measurable_const.sub measurable_snd).prodMk hbm_joint).prodMk
        (measurable_fst.comp measurable_fst))).sub measurable_const
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    exact hG_m.stronglyMeasurable.integral_prod_right.measurable
  let F : Ω → (ℕ → C(unitInterval, ℝ)) → ℝ := fun om omB ↦
    (E ×ˢ (univ : Set (ℕ → C(unitInterval, ℝ)))).indicator
      (fun p ↦ w₀ (torusBM x t p.2) * Real.exp (I p.1 p.2)) (om, omB)
  have hF_m : Measurable (Function.uncurry F) :=
    ((hw₀_c.measurable.comp ((measurable_torusBM x t).comp measurable_snd)).mul
      hI_m.exp).indicator (hEm.prod MeasurableSet.univ)
  have hF_fk : ∀ᵐ om ∂μ, classicalHeatSol (ξEps om) c w₀ (t, x) =
      ∫ omB, F om omB ∂stdWienerInfinitePi := by
    filter_upwards [hE_ae] with om hom
    rw [classicalHeatSol_eq_feynmanKac (hE_sm om hom) c hw₀ ht x]
    refine integral_congr_ae (.of_forall fun omB ↦ ?_)
    dsimp only [F, I, ξ']
    rw [Set.indicator_of_mem (s := E ×ˢ univ) ⟨hom, mem_univ omB⟩,
      intervalIntegral.integral_of_le ht]
    congr 2; refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [Set.indicator_of_mem hom]
  have hF_ae : ∀ omB : ℕ → C(unitInterval, ℝ),
      (fun om ↦ F om omB) =ᵐ[μ] fun om ↦
        w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
          wickExpFun W (pathNoiseKernel ρ ε t x (gluedWienerPath omB)) om := fun omB ↦ by
    have hpath := integral_ξEps_along_path_ae_eq_W hW hρ.1 hε hξ ht x (gluedWienerPath omB)
    filter_upwards [hE_ae, hpath] with om hom hWom
    have hcont_u : Continuous fun u : ℝ ↦ ξEps om (t - u, torusBM x u omB) :=
      (hE_cont om hom).comp ((continuous_const.sub continuous_id).prodMk (continuous_torusBM x omB))
    have hI_eq : I om omB = W (pathNoiseKernel ρ ε t x (gluedWienerPath omB)) om - c * t := by
      have h1 : I om omB = ∫ u in (0 : ℝ)..t, (ξEps om (t - u, torusBM x u omB) - c) := by
        dsimp only [I, ξ']
        rw [intervalIntegral.integral_of_le ht]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        rw [Set.indicator_of_mem hom]
      rw [h1,
        intervalIntegral.integral_sub (hcont_u.intervalIntegrable 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c]
      have hbm_eq : (fun u : ℝ ↦ ξEps om (t - u, torusBM x u omB)) =
          fun u ↦ ξEps om (t - u, x + torusQuotient 1 fun _ ↦
            Real.sqrt 2 * gluedWienerPath omB u.toNNReal) := funext fun u ↦ by
        simp [torusBM_apply, gluedWienerPath_apply]
      rw [hbm_eq, hWom]
    dsimp only [F]
    rw [Set.indicator_of_mem (s := E ×ˢ univ) ⟨hom, mem_univ omB⟩, hI_eq, renormFactor_apply,
      wickExpFun_apply, mul_assoc, ← Real.exp_add,
      ← half_integral_pathNoiseKernel_sq hρ hε ht x (gluedWienerPath omB)]
    dsimp only [c]
    congr 2; ring
  have hF_lp : MemLp (Function.uncurry F) 2 (μ.prod stdWienerInfinitePi) := by
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
    obtain ⟨E_r, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht
    obtain ⟨B_q, hBq_nn, hBq⟩ := abs_rectPairCov_le_const hρ.1 ε ht ht
    have hB_nn : 0 ≤ (max 0 Mw * E_r) ^ 2 * Real.exp B_q := by positivity
    refine (memLp_two_iff_integrable_sq hF_m.aestronglyMeasurable).mpr ?_
    refine ⟨(hF_m.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hrew : (fun p : Ω × (ℕ → C(unitInterval, ℝ)) ↦ ‖(Function.uncurry F p) ^ 2‖ₑ) =
        fun p ↦ ENNReal.ofReal ((F p.1 p.2) ^ 2) := funext fun p ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]; rfl
    have hm_en : Measurable (fun p : Ω × (ℕ → C(unitInterval, ℝ)) ↦
        ENNReal.ofReal ((F p.1 p.2) ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp (hF_m.pow_const 2)
    rw [hrew, lintegral_prod_symm (fun p : Ω × (ℕ → C(unitInterval, ℝ)) ↦
      ENNReal.ofReal ((F p.1 p.2) ^ 2)) hm_en.aemeasurable]
    have hinner : ∀ omB, ∫⁻ om, ENNReal.ofReal ((F om omB) ^ 2) ∂μ ≤
        ENNReal.ofReal ((max 0 Mw * E_r) ^ 2 * Real.exp B_q) := fun omB ↦ by
      let φ := pathNoiseKernel ρ ε t x (gluedWienerPath omB)
      have hφ_lp := pathNoiseKernel_memLp_two hρ.1 ε ht x (gluedWienerPath omB)
      have hae_sq : (fun om ↦ ENNReal.ofReal ((F om omB) ^ 2)) =ᵐ[μ]
          fun om ↦ ENNReal.ofReal ((w₀ (torusBM x t omB) *
            renormFactor ρ ε t (gluedWienerPath omB)) ^ 2 * (wickExpFun W φ om) ^ 2) := by
        filter_upwards [hF_ae omB] with om hom
        rw [hom, mul_pow]
      rw [lintegral_congr_ae hae_sq]
      have hint : Integrable (fun om ↦ (w₀ (torusBM x t omB) *
          renormFactor ρ ε t (gluedWienerPath omB)) ^ 2 * (wickExpFun W φ om) ^ 2) μ :=
        (memLp_two_wickExpFun hW hφ_lp).integrable_sq.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_wickExpFun_sq hW hφ_lp]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp : 0 < renormFactor ρ ε t (gluedWienerPath omB) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      have hw1 : |w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB)| ≤
          max 0 Mw * E_r := by
        rw [abs_mul, abs_of_pos hp]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
          (hEr _) hp.le (le_max_left 0 Mw)
      have hq2 : ∫ z, (φ z) ^ 2 ∂torusSpaceTimeMeasure 1 ≤ B_q := by
        have h1 := half_integral_pathNoiseKernel_sq hρ hε ht x (gluedWienerPath omB)
        have h2 : pathQuad ρ ε t (gluedWienerPath omB) =
            (1 / 2 : ℝ) * rectPairCov ρ ε t t 0 (gluedWienerPath omB) (gluedWienerPath omB) := by
          simp [pathQuad_apply, rectPairCov_apply]
        have h3 := (le_abs_self _).trans (hBq 0 (gluedWienerPath omB) (gluedWienerPath omB))
        linarith
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr hq2) (Real.exp_nonneg _) (by positivity)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
    calc ∫⁻ omB, ∫⁻ om, ENNReal.ofReal ((F om omB) ^ 2) ∂μ ∂stdWienerInfinitePi
        ≤ ∫⁻ _omB, ENNReal.ofReal ((max 0 Mw * E_r) ^ 2 * Real.exp B_q) ∂stdWienerInfinitePi :=
          lintegral_mono hinner
      _ = ENNReal.ofReal ((max 0 Mw * E_r) ^ 2 * Real.exp B_q) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨F, hF_m, hF_fk, hF_ae, hF_lp⟩

/-- **Exact $L^2(\mu)$ Wiener chaos expansion of the renormalized mollified multiplicative SHE**:
for any smooth mollified white noise `ξEps`, smooth initial datum `w₀`, $t \ge 0$, and
$x \in \mathbb{T}^1$, the classical solution belongs to $L^2(\mu)$ and equals the $L^2(\mu)$-sum
of `orderedWienerIntegral hW n (sheApproxChaosKernel ρ ε w₀ n t x)`. -/
public theorem classicalHeatSol_memLp_and_hasSum_orderedWienerIntegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ} (hW : IsTorusSpaceTimeWhiteNoise 1 μ W)
    {ρ : ℝ × (Fin 1 → ℝ) → ℝ} (hρ : IsSpatiallyEvenMollifier 1 ρ) {ε : ℝ} (hε : 0 < ε)
    {ξEps : Ω → ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hξ : IsSmoothMollifiedWhiteNoiseFor 1 μ W ρ ε ξEps)
    {w₀ : UnitAddTorus (Fin 1) → ℝ}
    (hw₀ : ContDiff ℝ ∞ fun y : Fin 1 → ℝ ↦ w₀ (torusQuotient 1 y))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 1)) :
    let c : ℝ := kpzCounterterm (kpzC0 ρ) (kpzC1 ρ) ε
    have hw₀_c : Continuous w₀ :=
      (isOpenQuotientMap_torusQuotient 1).isQuotientMap.continuous_iff.mpr hw₀.continuous
    ∃ hmem : MemLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (t, x)) 2 μ,
      HasSum (fun n : ℕ ↦ orderedWienerIntegral hW n
          ((memLp_sheApproxChaosKernel hρ.1 ε ht hw₀_c x n).toLp
            (sheApproxChaosKernel ρ ε w₀ n t x)))
        (hmem.toLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (t, x))) := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  intro c hw₀_c
  obtain ⟨F, hF_m, hF_fk, hF_ae, hF_lp⟩ :=
    exists_feynmanKac_joint_mod hW hρ hε hξ hw₀ ht x
  let Ufun : Ω → ℝ := fun om ↦ ∫ omB, F om omB ∂stdWienerInfinitePi
  have hU_m : Measurable Ufun := hF_m.stronglyMeasurable.integral_prod_right.measurable
  have hU_lp : MemLp Ufun 2 μ := by
    refine (memLp_two_iff_integrable_sq hU_m.aestronglyMeasurable).mpr ?_
    have hF2 : Integrable (fun p : Ω × (ℕ → C(unitInterval, ℝ)) ↦ (F p.1 p.2) ^ 2)
        (μ.prod stdWienerInfinitePi) := hF_lp.integrable_sq
    refine hF2.integral_prod_left.mono' (hU_m.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hF2.prod_right_ae] with om hom
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hF_int : Integrable (F om) stdWienerInfinitePi :=
      ((memLp_two_iff_integrable_sq
        (hF_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr
          hom).integrable one_le_two
    let c₀ : ℝ := ∫ omB, F om omB ∂stdWienerInfinitePi
    have hvar : 0 ≤ ∫ omB, (F om omB - c₀) ^ 2 ∂stdWienerInfinitePi :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq_exp : (fun omB ↦ (F om omB - c₀) ^ 2) =
        fun omB ↦ ((F om omB) ^ 2 - (2 * c₀) * F om omB) + c₀ ^ 2 :=
      funext fun omB ↦ by ring
    have hsub_int : Integrable (fun omB ↦ (F om omB) ^ 2 - (2 * c₀) * F om omB)
        stdWienerInfinitePi := hom.sub (hF_int.const_mul (2 * c₀))
    rw [hsq_exp, integral_add hsub_int (integrable_const (c₀ ^ 2)),
      integral_sub hom (hF_int.const_mul (2 * c₀)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hvar
    dsimp only [Ufun]
    nlinarith only [hvar]
  have hmem : MemLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (t, x)) 2 μ :=
    hU_lp.ae_eq (hF_fk.mono fun _ h ↦ h.symm)
  refine ⟨hmem, ?_⟩
  let U : Lp ℝ 2 μ := hmem.toLp (fun om ↦ classicalHeatSol (ξEps om) c w₀ (t, x))
  have hU_ae : (U : Ω → ℝ) =ᵐ[μ] Ufun := by
    filter_upwards [hmem.coeFn_toLp, hF_fk] with om h1 h2; exact h1.trans h2
  let gn : ∀ n : ℕ, Lp ℝ 2 (orderedSimplexMeasure n) := fun n ↦
    (memLp_sheApproxChaosKernel hρ.1 ε ht hw₀_c x n).toLp (sheApproxChaosKernel ρ ε w₀ n t x)
  let u : ℕ → Lp ℝ 2 μ := fun n ↦ orderedWienerIntegral hW n (gn n)
  -- Step 1: exact norm-squared series `∑ ‖u n‖^2 = ‖U‖^2`
  have hnorm_u : ∀ n : ℕ, ‖u n‖ ^ 2 =
      ((n.factorial : ℝ)⁻¹) * ∫ p,
        (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) ^ n
      ∂kpzBM2Measure := fun n ↦ by
    dsimp only [u, gn]
    rw [LinearIsometry.norm_map,
      norm_sq_toLp_eq_integral_sq (memLp_sheApproxChaosKernel hρ.1 ε ht hw₀_c x n)]
    simp_rw [sq]
    simpa only [sub_self] using integral_sheApproxChaosKernel_mul_eq hρ hε ht hw₀_c hw₀_c x x n
  have hnorm_U : ‖U‖ ^ 2 = ∫ p,
      (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
      (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
      Real.exp (pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2))
      ∂kpzBM2Measure := by
    rw [norm_sq_toLp_eq_integral_sq hmem]
    have hsq_eq : ∫ om, (classicalHeatSol (ξEps om) c w₀ (t, x)) ^ 2 ∂μ =
        ∫ om, (Ufun om) ^ 2 ∂μ :=
      integral_congr_ae (hF_fk.mono fun _ h ↦ by dsimp only [c, Ufun]; rw [h])
    rw [hsq_eq]
    let H : Ω × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun q ↦
      F q.1 q.2.1 * F q.1 q.2.2
    have hH_m : Measurable H :=
      (hF_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hF_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    have hH_int : Integrable H (μ.prod kpzBM2Measure) := by
      have h1_int : Integrable (fun q : Ω × ((ℕ → C(unitInterval, ℝ)) ×
            (ℕ → C(unitInterval, ℝ))) ↦ (F q.1 q.2.1) ^ 2) (μ.prod kpzBM2Measure) := by
        rw [kpzBM2Measure_def]
        have hcomp : (fun q : Ω × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
            (F q.1 q.2.1) ^ 2) =
            (fun r : (Ω × (ℕ → C(unitInterval, ℝ))) × (ℕ → C(unitInterval, ℝ)) ↦
              (F r.1.1 r.1.2) ^ 2) ∘
              (MeasurableEquiv.prodAssoc (α := Ω)
                (β := ℕ → C(unitInterval, ℝ)) (γ := ℕ → C(unitInterval, ℝ))).symm :=
          rfl
        rw [hcomp]
        exact (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm.integrable_comp_of_integrable
          (hF_lp.integrable_sq.comp_fst stdWienerInfinitePi)
      have h2_int : Integrable (fun q : Ω × ((ℕ → C(unitInterval, ℝ)) ×
            (ℕ → C(unitInterval, ℝ))) ↦ (F q.1 q.2.2) ^ 2) (μ.prod kpzBM2Measure) := by
        have hswap : MeasurePreserving (Prod.map id Prod.swap)
            (μ.prod kpzBM2Measure) (μ.prod kpzBM2Measure) :=
          (MeasurePreserving.id μ).prod (by
            rw [kpzBM2Measure_def]; exact Measure.measurePreserving_swap)
        exact hswap.integrable_comp_of_integrable h1_int
      refine ((h1_int.add h2_int).const_mul (1 / 2 : ℝ)).mono' hH_m.aestronglyMeasurable
        (.of_forall fun q ↦ ?_)
      dsimp only [H, Pi.add_apply]; rw [Real.norm_eq_abs]
      have hsq1 := sq_nonneg (|F q.1 q.2.1| - |F q.1 q.2.2|)
      rw [abs_mul]; nlinarith [sq_abs (F q.1 q.2.1), sq_abs (F q.1 q.2.2)]
    have hlhs : ∫ om, (Ufun om) ^ 2 ∂μ = ∫ om, (∫ p, H (om, p) ∂kpzBM2Measure) ∂μ := by
      refine integral_congr_ae (.of_forall fun om ↦ ?_)
      dsimp only [Ufun, H]; rw [sq, kpzBM2Measure_def]
      exact (integral_prod_mul (F om) (F om)).symm
    rw [hlhs, integral_integral_swap hH_int]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    have hprod_ae : (fun om ↦ H (om, p)) =ᵐ[μ] fun om ↦
        (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
        (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2)) *
        (wickExpFun W (pathNoiseKernel ρ ε t x (gluedWienerPath p.1)) om *
          wickExpFun W (pathNoiseKernel ρ ε t x (gluedWienerPath p.2)) om) := by
      filter_upwards [hF_ae p.1, hF_ae p.2] with om h1 h2
      dsimp only [H]; rw [h1, h2]; ring
    dsimp only
    rw [integral_congr_ae hprod_ae, integral_const_mul,
      integral_wickExpFun_mul_wickExpFun hW (pathNoiseKernel_memLp_two hρ.1 ε ht x _)
        (pathNoiseKernel_memLp_two hρ.1 ε ht x _),
      integral_pathNoiseKernel_mul_eq_pairCov hρ hε ht x x _ _, sub_self]
  have hsum_sq : HasSum (fun n : ℕ ↦ ‖u n‖ ^ 2) (‖U‖ ^ 2) := by
    simp_rw [hnorm_u, hnorm_U]
    obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
    obtain ⟨E_r, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht
    obtain ⟨B_q, hBq_nn, hBq⟩ := abs_rectPairCov_le_const hρ.1 ε ht ht
    have hphi_c := continuous_renormFactor hρ.1 ε ht
    let Wp : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      (w₀ (torusBM x t p.1) * renormFactor ρ ε t (gluedWienerPath p.1)) *
      (w₀ (torusBM x t p.2) * renormFactor ρ ε t (gluedWienerPath p.2))
    let Yp : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
      pairCov ρ ε t 0 (gluedWienerPath p.1) (gluedWienerPath p.2)
    have hYp_eq : Yp = fun p ↦
        rectPairCov ρ ε t t 0 (gluedWienerPath p.1) (gluedWienerPath p.2) :=
      funext fun p ↦ pairCov_apply _ _ _ _ _ _
    have hWp_m : Measurable Wp :=
      ((hw₀_c.measurable.comp ((measurable_torusBM x t).comp measurable_fst)).mul
        (hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_fst))).mul
      ((hw₀_c.measurable.comp ((measurable_torusBM x t).comp measurable_snd)).mul
        (hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_snd)))
    have hYp_m : Measurable Yp := by
      rw [hYp_eq]
      exact (continuous_rectPairCov hρ.1 ε t t 0).measurable.comp
        ((measurable_gluedWienerPath.comp measurable_fst).prodMk
          (measurable_gluedWienerPath.comp measurable_snd))
    have hWp_bd : ∀ p, |Wp p| ≤ (max 0 Mw * E_r) ^ 2 := fun p ↦ by
      have hp1 : 0 < renormFactor ρ ε t (gluedWienerPath p.1) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      have hp2 : 0 < renormFactor ρ ε t (gluedWienerPath p.2) := by
        rw [renormFactor_apply]; exact Real.exp_pos _
      dsimp only [Wp]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp1, abs_of_pos hp2, sq]
      exact mul_le_mul
        (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
          (hEr _) hp1.le (le_max_left 0 Mw))
        (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans (le_max_right 0 Mw))
          (hEr _) hp2.le (le_max_left 0 Mw))
        (by positivity) (by positivity)
    have hYp_bd : ∀ p, |Yp p| ≤ B_q := fun p ↦ by rw [hYp_eq]; exact hBq 0 _ _
    have hterm_int : ∀ n : ℕ, Integrable (fun p ↦ ((n.factorial : ℝ)⁻¹) * (Wp p * Yp p ^ n))
        kpzBM2Measure := fun n ↦
      Integrable.of_bound
        ((measurable_const.mul (hWp_m.mul (hYp_m.pow_const n))).aestronglyMeasurable)
        (((n.factorial : ℝ)⁻¹) * ((max 0 Mw * E_r) ^ 2 * B_q ^ n))
        (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hWp_bd p) (pow_le_pow_left₀ (abs_nonneg _) (hYp_bd p) n)
              (pow_nonneg (abs_nonneg _) n) (by positivity)) (by positivity))
    have hhas := hasSum_integral_of_summable_integral_norm (μ := kpzBM2Measure)
      (F := fun n p ↦ ((n.factorial : ℝ)⁻¹) * (Wp p * Yp p ^ n)) hterm_int ?_
    · have hpt_sum : ∀ p, (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (Wp p * Yp p ^ n)) =
          Wp p * Real.exp (Yp p) := fun p ↦ by
        have h1 : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * (Wp p * Yp p ^ n)) =
            fun n ↦ Wp p * (Yp p ^ n / (n.factorial : ℝ)) := funext fun n ↦ by
          rw [div_eq_inv_mul]; ring
        rw [h1, tsum_mul_left, Real.exp_eq_exp_ℝ]
        congr 1
        exact (NormedSpace.expSeries_div_hasSum_exp (Yp p)).tsum_eq
      simp_rw [hpt_sum] at hhas
      exact hhas.congr_fun fun n ↦ (integral_const_mul _ _).symm
    · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) ((Real.summable_pow_div_factorial B_q).mul_left ((max 0 Mw * E_r) ^ 2))
      calc ∫ p, ‖((n.factorial : ℝ)⁻¹) * (Wp p * Yp p ^ n)‖ ∂kpzBM2Measure
          ≤ ∫ _p, ((max 0 Mw * E_r) ^ 2) * (B_q ^ n / (n.factorial : ℝ)) ∂kpzBM2Measure :=
            integral_mono (hterm_int n).norm (integrable_const _) fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow,
                div_eq_inv_mul]
              have h1 := mul_le_mul (hWp_bd p) (pow_le_pow_left₀ (abs_nonneg _) (hYp_bd p) n)
                (pow_nonneg (abs_nonneg _) n) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left h1
                (inv_nonneg.mpr (Nat.cast_nonneg n.factorial))
              linarith
        _ = (max 0 Mw * E_r) ^ 2 * (B_q ^ n / (n.factorial : ℝ)) := by
            rw [integral_const, probReal_univ, one_smul]
  -- Step 2: Cameron–Martin projection identity `⟪U, u n⟫ = ‖u n‖^2` for every `n`
  have hinner_u : ∀ n : ℕ, ⟪U, u n⟫ = ‖u n‖ ^ 2 := fun n ↦ by
    have hrect : ∀ r : OrderedRect n,
        ⟪U, orderedWienerIntegral hW n (orderedRectLp n r)⟫ =
          ⟪u n, orderedWienerIntegral hW n (orderedRectLp n r)⟫ := fun r ↦ by
      rw [orderedWienerIntegral_orderedRectLp]
      have h1 : ⟪U, orderedRectOutLp hW n r⟫ =
          ∫ omB, w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
            (∏ k : Fin n, ∫ w, pathNoiseKernel ρ ε t x (gluedWienerPath omB) w *
              rectKernel (r.a k) (r.b k) (r.φ k) w ∂torusSpaceTimeMeasure 1)
          ∂stdWienerInfinitePi := by
        rw [L2.inner_def]
        have hcongr : ∫ om, ⟪U om, orderedRectOutLp hW n r om⟫ ∂μ =
            ∫ om, Ufun om * orderedRectOutFun W r om ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hU_ae, orderedRectOutLp_coeFn hW n r] with om h1 h2
          simp only [h1, h2, Real.inner_apply, mul_comm]
        rw [hcongr]
        have hR_lp : MemLp (orderedRectOutFun W r) 2 μ := memLp_orderedRectOutFun hW r
        have hprod_int : Integrable (fun q : Ω × (ℕ → C(unitInterval, ℝ)) ↦
            F q.1 q.2 * orderedRectOutFun W r q.1) (μ.prod stdWienerInfinitePi) := by
          have hR_prod : MemLp (fun q : Ω × (ℕ → C(unitInterval, ℝ)) ↦
              orderedRectOutFun W r q.1) 2 (μ.prod stdWienerInfinitePi) :=
            hR_lp.comp_fst stdWienerInfinitePi
          exact hF_lp.integrable_mul hR_prod
        have hU_eq : ∫ om, Ufun om * orderedRectOutFun W r om ∂μ =
            ∫ om, (∫ omB, F om omB * orderedRectOutFun W r om ∂stdWienerInfinitePi) ∂μ :=
          integral_congr_ae (.of_forall fun om ↦ by
            dsimp only [Ufun]; rw [integral_mul_const])
        rw [hU_eq, integral_integral_swap hprod_int]
        refine integral_congr_ae (.of_forall fun omB ↦ ?_)
        have hae_om : (fun om ↦ F om omB * orderedRectOutFun W r om) =ᵐ[μ] fun om ↦
            (w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB)) *
              (wickExpFun W (pathNoiseKernel ρ ε t x (gluedWienerPath omB)) om *
                orderedRectOutFun W r om) := by
          filter_upwards [hF_ae omB] with om hom; rw [hom]; ring
        dsimp only
        rw [integral_congr_ae hae_om, integral_const_mul,
          integral_wickExpFun_mul_orderedRectOutFun hW
            (pathNoiseKernel_memLp_two hρ.1 ε ht x (gluedWienerPath omB)) r]
      have h2 : ⟪u n, orderedRectOutLp hW n r⟫ =
          ∫ omB, w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
            (∏ k : Fin n, ∫ w, pathNoiseKernel ρ ε t x (gluedWienerPath omB) w *
              rectKernel (r.a k) (r.b k) (r.φ k) w ∂torusSpaceTimeMeasure 1)
          ∂stdWienerInfinitePi := by
        rw [← orderedWienerIntegral_orderedRectLp hW n r, LinearIsometry.inner_map_map,
          L2.inner_def]
        have hcongr : ∫ z, ⟪gn n z, orderedRectLp n r z⟫ ∂orderedSimplexMeasure n =
            ∫ z, sheApproxChaosKernel ρ ε w₀ n t x z * orderedRectFun r z
              ∂orderedSimplexMeasure n := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_sheApproxChaosKernel hρ.1 ε ht hw₀_c x n).coeFn_toLp,
            orderedRectLp_coeFn n r] with z hz1 hz2
          simp only [gn, hz1, hz2, Real.inner_apply, mul_comm]
        rw [hcongr]
        obtain ⟨Mw, hMw⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀_c.continuousOn
        obtain ⟨E_r, hEr_nn, hEr⟩ := exists_bound_renormFactor hρ.1 ε ht
        obtain ⟨K_p, hKp_nn, hKp⟩ := exists_bound_pathNoiseKernel hρ.1 ε ht
        obtain ⟨R_t, hRt_nn, hRt_zero⟩ := exists_time_support_torusPeriodizedKernel hρ.1.2.1 ε
        have hphi_c := continuous_renormFactor hρ.1 ε ht
        have hk_c := continuous_pathNoiseKernel_joint hρ.1 ε t x
        let A_t : ℝ := t + R_t + 1
        let box : Set (Fin n → ℝ × UnitAddTorus (Fin 1)) :=
          Set.univ.pi fun _ : Fin n ↦ Icc (-A_t) A_t ×ˢ (univ : Set (UnitAddTorus (Fin 1)))
        obtain ⟨hbox_m, hbox_fin⟩ := orderedSimplexMeasure_box_lt_top n A_t
        let Ψ : (Fin n → ℝ × UnitAddTorus (Fin 1)) × (ℕ → C(unitInterval, ℝ)) → ℝ := fun q ↦
          (w₀ (torusBM x t q.2) * renormFactor ρ ε t (gluedWienerPath q.2) *
            ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath q.2) (q.1 j)) *
            orderedRectFun r q.1
        have hΨ_int : Integrable Ψ ((orderedSimplexMeasure n).prod stdWienerInfinitePi) := by
          have hbox_lp : MemLp (box.indicator fun _ ↦ (1 : ℝ)) 2 (orderedSimplexMeasure n) :=
            memLp_indicator_const 2 hbox_m.nullMeasurableSet (1 : ℝ) (Or.inr hbox_fin.ne)
          have hrect_int : Integrable (fun z ↦ box.indicator (fun _ ↦ (1 : ℝ)) z *
              |orderedRectFun r z|) (orderedSimplexMeasure n) :=
            hbox_lp.integrable_mul (memLp_orderedRectFun r).norm
          have hbound_int : Integrable (fun q : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
              (ℕ → C(unitInterval, ℝ)) ↦ (max 0 Mw * E_r * K_p ^ n) *
                (box.indicator (fun _ ↦ (1 : ℝ)) q.1 * |orderedRectFun r q.1|))
              ((orderedSimplexMeasure n).prod stdWienerInfinitePi) :=
            (hrect_int.const_mul _).comp_fst stdWienerInfinitePi
          have hΨ_m : AEStronglyMeasurable Ψ
              ((orderedSimplexMeasure n).prod stdWienerInfinitePi) := by
            have hf1 : Measurable fun q : (Fin n → ℝ × UnitAddTorus (Fin 1)) ×
                (ℕ → C(unitInterval, ℝ)) ↦
                w₀ (torusBM x t q.2) * renormFactor ρ ε t (gluedWienerPath q.2) *
                  ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath q.2) (q.1 j) :=
              (((hw₀_c.measurable.comp ((measurable_torusBM x t).comp measurable_snd)).mul
                (hphi_c.measurable.comp (measurable_gluedWienerPath.comp measurable_snd))).mul
                (Finset.measurable_prod _ fun j _ ↦ hk_c.measurable.comp
                  ((measurable_gluedWienerPath.comp measurable_snd).prodMk
                    ((measurable_pi_apply j).comp measurable_fst))))
            exact hf1.aestronglyMeasurable.mul
              ((memLp_orderedRectFun r).aestronglyMeasurable.comp_fst)
          refine hbound_int.mono' hΨ_m (.of_forall fun q ↦ ?_)
          by_cases hmem : q.1 ∈ box
          · rw [Set.indicator_of_mem hmem, one_mul]
            have hp : 0 < renormFactor ρ ε t (gluedWienerPath q.2) := by
              rw [renormFactor_apply]; exact Real.exp_pos _
            dsimp only [Ψ]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hp, Finset.abs_prod]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine mul_le_mul (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw _ (mem_univ _)).trans
              (le_max_right 0 Mw)) (hEr _) hp.le (le_max_left 0 Mw)) ?_
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            calc ∏ j : Fin n, |pathNoiseKernel ρ ε t x (gluedWienerPath q.2) (q.1 j)|
                ≤ ∏ _j : Fin n, K_p := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                  fun j _ ↦ hKp x _ (q.1 j)
              _ = K_p ^ n := by simp
          · rw [Set.indicator_of_notMem hmem, zero_mul, mul_zero]
            have hex : ∃ j : Fin n, A_t < |(q.1 j).1| := by
              dsimp only [box] at hmem
              simp only [mem_univ_pi, mem_prod, mem_Icc, mem_univ, and_true, not_forall, not_and_or,
                not_le] at hmem
              obtain ⟨j, h1 | h2⟩ := hmem
              · exact ⟨j, by rw [abs_of_neg (by linarith [hRt_nn, ht])]; linarith⟩
              · exact ⟨j, by rw [abs_of_pos (by linarith [hRt_nn, ht])]; linarith⟩
            obtain ⟨j, hj⟩ := hex
            have hkj : pathNoiseKernel ρ ε t x (gluedWienerPath q.2) (q.1 j) = 0 := by
              rw [pathNoiseKernel_apply]
              refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hRt_zero _ ?_ _
              have htri := abs_sub_abs_le_abs_sub (q.1 j).1 (t - u)
              have htu : |t - u| ≤ t :=
                abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
              rw [abs_sub_comm (q.1 j).1 (t - u)] at htri
              dsimp only [A_t] at hj; linarith
            have h0 : Ψ q = 0 := by
              dsimp only [Ψ]
              rw [Finset.prod_eq_zero (Finset.mem_univ j) hkj, mul_zero, zero_mul]
            rw [h0, norm_zero]
        have hlhs2 : ∫ z, sheApproxChaosKernel ρ ε w₀ n t x z * orderedRectFun r z
              ∂orderedSimplexMeasure n =
            ∫ z, (∫ omB, Ψ (z, omB) ∂stdWienerInfinitePi) ∂orderedSimplexMeasure n :=
          integral_congr_ae (.of_forall fun z ↦ by
            simp only [sheApproxChaosKernel_apply, Ψ, integral_mul_const])
        have : SigmaFinite (orderedSimplexMeasure n) :=
          inferInstanceAs (SigmaFinite
            ((Measure.pi fun _ : Fin n ↦ torusSpaceTimeMeasure 1).restrict (orderedSimplex n)))
        rw [hlhs2, integral_integral_swap hΨ_int]
        refine integral_congr_ae (.of_forall fun omB ↦ ?_)
        dsimp only [Ψ]
        have hrew : (fun z ↦ (w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB) *
              ∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)) *
              orderedRectFun r z) =
            fun z ↦ (w₀ (torusBM x t omB) * renormFactor ρ ε t (gluedWienerPath omB)) *
              ((∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)) *
                orderedRectFun r z) := funext fun z ↦ by ring
        rw [hrew, integral_const_mul, integral_orderedSimplexMeasure_eq_pi (fun z hz ↦ by
          rw [orderedRectFun_eq_zero_of_notMem r hz, mul_zero])]
        have hprod : (fun z : Fin n → ℝ × UnitAddTorus (Fin 1) ↦
            (∏ j : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z j)) *
              orderedRectFun r z) =
            fun z ↦ ∏ k : Fin n, pathNoiseKernel ρ ε t x (gluedWienerPath omB) (z k) *
              rectKernel (r.a k) (r.b k) (r.φ k) (z k) := funext fun z ↦ by
          simp only [orderedRectFun_apply, Finset.prod_mul_distrib]
        rw [hprod]
        congr 1
        exact integral_fin_nat_prod_eq_prod (f := fun k w ↦
          pathNoiseKernel ρ ε t x (gluedWienerPath omB) w * rectKernel (r.a k) (r.b k) (r.φ k) w)
      rw [h1, h2]
    have hall : ∀ f : Lp ℝ 2 (orderedSimplexMeasure n),
        ⟪U, orderedWienerIntegral hW n f⟫ = ⟪u n, orderedWienerIntegral hW n f⟫ := by
      intro f
      refine (denseRange_orderedRectSpan n).induction_on f
        (isClosed_eq (continuous_const.inner (orderedWienerIntegral hW n).continuous)
          (continuous_const.inner (orderedWienerIntegral hW n).continuous)) fun coeff ↦ ?_
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, inner_sum,
        real_inner_smul_right, hrect]
    simpa [u, real_inner_self_eq_norm_sq] using hall (gn n)
  -- Step 3: conclude `HasSum u U` via `‖(∑_{n ∈ s} u n) - U‖^2 = ‖U‖^2 - ∑_{n ∈ s} ‖u n‖^2 → 0`
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hdiff_sq : ∀ s : Finset ℕ, ‖(∑ n ∈ s, u n) - U‖ ^ 2 = ‖U‖ ^ 2 - ∑ n ∈ s, ‖u n‖ ^ 2 := by
    intro s
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ n ∈ s, u n), sum_inner, sum_inner]
    have hdiag : ∑ i ∈ s, ⟪u i, ∑ j ∈ s, u j⟫ = ∑ i ∈ s, ‖u i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact real_inner_self_eq_norm_sq (u i)
      · intro j _ hji; exact orderedWienerIntegral_inner_eq_zero_of_ne hW hji.symm _ _
      · intro h; exact absurd hi h
    have hcross : ∑ i ∈ s, ⟪u i, U⟫ = ∑ i ∈ s, ‖u i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, hinner_u i]
    rw [hdiag, hcross]; ring
  have hsq_tend : Tendsto (fun s : Finset ℕ ↦ ‖U‖ ^ 2 - ∑ n ∈ s, ‖u n‖ ^ 2)
      (SummationFilter.unconditional ℕ).filter (𝓝 0) := by
    rw [← sub_self (‖U‖ ^ 2)]
    exact (tendsto_const_nhds (x := ‖U‖ ^ 2)).sub hsum_sq
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Real.sqrt_zero] using hsqrt.congr fun s ↦ by
    dsimp only [Function.comp_apply]
    rw [← hdiff_sq s, Real.sqrt_sq (norm_nonneg _)]

end ExactChaosExpansion

end ProbabilityTheory.KpzColeHopf
