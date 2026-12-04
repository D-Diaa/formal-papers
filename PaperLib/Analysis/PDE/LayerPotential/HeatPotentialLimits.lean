/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.LayerPotential.HeatRegularization

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.LayerPotential.ExteriorGradient
import PaperLib.Analysis.PDE.LayerPotential.HeatEnergyLimits
import PaperLib.Analysis.PDE.LayerPotential.LatticeGreen.EnergyDuality
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Strong Gradient and Boundary Trace Limits for Truncated Heat Potentials

Strong $L^2(\mathbb{R}^3)$ convergence of $\nabla w_{t_n, T_n}$, identification of the limit
with $-\nabla(\mathcal{S}_\Omega \psi)$ on $(\partial\Omega)^c$ and with the distributional
boundary pairing against smooth compactly supported test functions, and
$\sigma_\Omega$-almost-everywhere boundary convergence of $w_{t_n, T_n}$ to
$-\mathcal{S}_\Omega \psi$ with a $|\psi|$-integrable dominating envelope.

## Main results

* `PaperLib.LayerPotential.exists_limit_gradient_heatPotential`: strong $L^2(\mathbb{R}^3)$ limit
  of $\nabla w_{t_n, T_n}$ satisfying the weak distributional boundary pairing and identifying with
  $-\nabla(\mathcal{S}_\Omega \psi)$ on $(\partial\Omega)^c$.
* `PaperLib.LayerPotential.tendsto_heatPotential_ae_surface`: $\sigma_\Omega$-a.e. boundary
  convergence of $w_{t_n, T_n}$ to $-\mathcal{S}_\Omega \psi$ with a $|\psi|$-integrable envelope.

## References

* H. Ammari, H. Kang, and H. Lee, *Layer Potential Techniques in Spectral Analysis*,
  Mathematical Surveys and Monographs 153, Amer. Math. Soc., 2009, Ch. 2
  (DOI: 10.1090/surv/153).
-/

public section

noncomputable section

namespace PaperLib.LayerPotential

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff Convolution ENNReal InnerProductSpace NNReal Topology

private lemma isFiniteMeasure_surface {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet,
    inter_self] at hlt

/-- Strong $L^2(\mathbb{R}^3)$ limit of `gradient (heatPotential Ω ψ (1 / (n + 1)) (n + 1))`
together with its weak boundary-integral identity and exterior identification with
`-gradient (singleLayerPotential3D Ω ψ)`. -/
theorem exists_limit_gradient_heatPotential
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ∃ G : Lp (EuclideanSpace ℝ (Fin 3)) 2 volume,
      Tendsto (fun n : ℕ ↦
        (memLp_gradient_heatPotential hΩ ψ (one_div_pos.mpr (Nat.cast_add_one_pos n))
          (by
            have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
            exact ((one_div_le_one_div_of_le (by positivity) hge).trans_eq
              one_div_one).trans hge)).toLp
          (gradient (heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1))))
        atTop (𝓝 G) ∧
      (∀ v : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 v → HasCompactSupport v →
        ∫ x, ⟪G x, gradient v x⟫_ℝ =
          ∫ y, v y * ψ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      (G =ᵐ[volume.restrict (frontier Ω)ᶜ]
        fun x ↦ -gradient (LayerPotential.singleLayerPotential3D Ω ψ) x) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  have hψ_int : Integrable (fun y ↦ |ψ y|) σ := ((Lp.memLp ψ).integrable one_le_two).abs
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ht_pos (n : ℕ) : 0 < t n := one_div_pos.mpr (Nat.cast_add_one_pos n)
  have htT (n : ℕ) : t n ≤ T n := by
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact ((one_div_le_one_div_of_le (by positivity) hge).trans_eq one_div_one).trans hge
  let gLp : ℕ → Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := fun n ↦
    (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).toLp
      (gradient (heatPotential Ω ψ (t n) (T n)))
  have h_diff_eq {n m : ℕ} (hnm : n < m) :
      ∀ x : EuclideanSpace ℝ (Fin 3),
        heatPotential Ω ψ (t m) (T m) x - heatPotential Ω ψ (t n) (T n) x =
          heatPotential Ω ψ (t m) (t n) x + heatPotential Ω ψ (T n) (T m) x := by
    intro x
    have htm_tn : t m ≤ t n :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos n)
        (by exact_mod_cast Nat.add_le_add_right hnm.le 1)
    have hTn_Tm : T n ≤ T m := by dsimp [T]; exact_mod_cast Nat.add_le_add_right hnm.le 1
    have hker (z : EuclideanSpace ℝ (Fin 3)) :
        heatTruncKernel (t m) (T m) z - heatTruncKernel (t n) (T n) z =
          heatTruncKernel (t m) (t n) z + heatTruncKernel (T n) (T m) z := by
      have hhk (a b : ℝ) :
          heatTruncKernel a b z = ∫ s in Set.Ioc a b, TauCeti.heatKernel s z := rfl
      simp only [hhk, ← intervalIntegral.integral_of_le (htT m),
        ← intervalIntegral.integral_of_le (htT n), ← intervalIntegral.integral_of_le htm_tn,
        ← intervalIntegral.integral_of_le hTn_Tm]
      have ha : IntervalIntegrable (fun s ↦ TauCeti.heatKernel s z) volume (t m) (t n) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le htm_tn).mpr
          (integrableOn_heatKernel_Ioc (ht_pos m) z)
      have hb : IntervalIntegrable (fun s ↦ TauCeti.heatKernel s z) volume (t n) (T n) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (htT n)).mpr
          (integrableOn_heatKernel_Ioc (ht_pos n) z)
      have hc : IntervalIntegrable (fun s ↦ TauCeti.heatKernel s z) volume (T n) (T m) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hTn_Tm).mpr
          (integrableOn_heatKernel_Ioc ((ht_pos n).trans_le (htT n)) z)
      rw [← intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
        ← intervalIntegral.integral_add_adjacent_intervals ha hb]
      ring
    have hint_f (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
        Integrable (fun y ↦ heatTruncKernel a b (x - y) * ψ y) σ := by
      refine (hψ_int.const_mul ((b - a) * (4 * Real.pi * a) ^ (-(3 : ℝ) / 2))).mono'
        (((measurable_heatTruncKernel.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ha _)]
      exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_const ha hab _) (abs_nonneg _)
    have hhp (a b : ℝ) :
        heatPotential Ω ψ a b x = ∫ y, heatTruncKernel a b (x - y) * ψ y ∂σ := rfl
    simp_rw [hhp]
    rw [← integral_sub (hint_f (t m) (T m) (ht_pos m) (htT m))
        (hint_f (t n) (T n) (ht_pos n) (htT n)),
      ← integral_add (hint_f (t m) (t n) (ht_pos m) htm_tn)
        (hint_f (T n) (T m) ((ht_pos n).trans_le (htT n)) hTn_Tm)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← sub_mul, hker (x - y), add_mul]
  have hnorm_sq_le {n m : ℕ} (hnm : n < m) :
      ‖gLp m - gLp n‖ ^ 2 ≤
        2 * (∫ u in Set.Ioc 0 (2 * t n), heatQuad Ω ψ u) +
          2 * (∫ u in Set.Ioi (2 * T n), heatQuad Ω ψ u) := by
    have htm_tn : t m ≤ t n :=
      one_div_le_one_div_of_le (Nat.cast_add_one_pos n)
        (by exact_mod_cast Nat.add_le_add_right hnm.le 1)
    have hTn_Tm : T n ≤ T m := by dsimp [T]; exact_mod_cast Nat.add_le_add_right hnm.le 1
    have hTn_pos : 0 < T n := (ht_pos n).trans_le (htT n)
    have hg_diff (x : EuclideanSpace ℝ (Fin 3)) :
        gradient (heatPotential Ω ψ (t m) (T m)) x - gradient (heatPotential Ω ψ (t n) (T n)) x =
          gradient (heatPotential Ω ψ (t m) (t n)) x +
            gradient (heatPotential Ω ψ (T n) (T m)) x := by
      have h1 : DifferentiableAt ℝ (heatPotential Ω ψ (t m) (T m)) x :=
        (contDiff_heatPotential hΩ ψ (ht_pos m) (htT m)).differentiable (by simp) x
      have h2 : DifferentiableAt ℝ (heatPotential Ω ψ (t n) (T n)) x :=
        (contDiff_heatPotential hΩ ψ (ht_pos n) (htT n)).differentiable (by simp) x
      have h3 : DifferentiableAt ℝ (heatPotential Ω ψ (t m) (t n)) x :=
        (contDiff_heatPotential hΩ ψ (ht_pos m) htm_tn).differentiable (by simp) x
      have h4 : DifferentiableAt ℝ (heatPotential Ω ψ (T n) (T m)) x :=
        (contDiff_heatPotential hΩ ψ hTn_pos hTn_Tm).differentiable (by simp) x
      have hf : fderiv ℝ (heatPotential Ω ψ (t m) (T m) - heatPotential Ω ψ (t n) (T n)) x =
          fderiv ℝ (heatPotential Ω ψ (t m) (t n) + heatPotential Ω ψ (T n) (T m)) x :=
        congrArg (fun f ↦ fderiv ℝ f x) (funext (h_diff_eq hnm))
      rw [fderiv_sub h1 h2, fderiv_add h3 h4] at hf
      simpa [gradient, map_sub, map_add] using congrArg
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm hf
    have hnorm_lp :
        ‖gLp m - gLp n‖ ^ 2 =
          ∫ x, ‖gradient (heatPotential Ω ψ (t m) (T m)) x -
            gradient (heatPotential Ω ψ (t n) (T n)) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gLp m) (gLp n),
        (memLp_gradient_heatPotential hΩ ψ (ht_pos m) (htT m)).coeFn_toLp,
        (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp] with x hsub hgm hgn
      rw [hsub, Pi.sub_apply, hgm, hgn, real_inner_self_eq_norm_sq]
    have hpt_sq (x : EuclideanSpace ℝ (Fin 3)) :
        ‖gradient (heatPotential Ω ψ (t m) (T m)) x -
            gradient (heatPotential Ω ψ (t n) (T n)) x‖ ^ 2 ≤
          2 * ‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ ^ 2 +
            2 * ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖ ^ 2 := by
      rw [hg_diff x]
      have htri : ‖gradient (heatPotential Ω ψ (t m) (t n)) x +
            gradient (heatPotential Ω ψ (T n) (T m)) x‖ ≤
          ‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ +
            ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖ := norm_add_le _ _
      have hsq1 : ‖gradient (heatPotential Ω ψ (t m) (t n)) x +
            gradient (heatPotential Ω ψ (T n) (T m)) x‖ ^ 2 ≤
          (‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ +
            ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ -
        ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖)]
    have hm1 := memLp_gradient_heatPotential hΩ ψ (ht_pos m) htm_tn
    have hm2 := memLp_gradient_heatPotential hΩ ψ hTn_pos hTn_Tm
    have hint_diff : Integrable (fun x ↦ ‖gradient (heatPotential Ω ψ (t m) (T m)) x -
        gradient (heatPotential Ω ψ (t n) (T n)) x‖ ^ 2) :=
      ((memLp_gradient_heatPotential hΩ ψ (ht_pos m) (htT m)).sub
        (memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n))).norm.integrable_sq
    have hint_rhs : Integrable (fun x ↦
        2 * ‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ ^ 2 +
          2 * ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖ ^ 2) :=
      (hm1.norm.integrable_sq.const_mul 2).add (hm2.norm.integrable_sq.const_mul 2)
    have hle_int : ‖gLp m - gLp n‖ ^ 2 ≤
        2 * (∫ x, ‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ ^ 2) +
          2 * (∫ x, ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖ ^ 2) := by
      rw [hnorm_lp]
      refine (integral_mono hint_diff hint_rhs hpt_sq).trans_eq ?_
      rw [integral_add (hm1.norm.integrable_sq.const_mul 2) (hm2.norm.integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul]
    have hb1 : ∫ x, ‖gradient (heatPotential Ω ψ (t m) (t n)) x‖ ^ 2 ≤
        ∫ u in Set.Ioc 0 (2 * t n), heatQuad Ω ψ u := by
      refine (integral_norm_gradient_sq_heatPotential_le_Ioc hΩ ψ (ht_pos m) htm_tn).trans ?_
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_mono
        (((integrableOn_heatQuad hΩ ψ).mono_set (fun u (hu : u ∈ Set.Ioc (2 * t m) (t n + t m)) ↦
          (by positivity : 0 < 2 * t m).trans hu.1)).integrable_indicator measurableSet_Ioc)
        (((integrableOn_heatQuad hΩ ψ).mono_set
          (fun u (hu : u ∈ Set.Ioc (0 : ℝ) (2 * t n)) ↦ hu.1)).integrable_indicator
          measurableSet_Ioc) fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc (2 * t m) (t n + t m)
      · have hu2 : u ∈ Set.Ioc (0 : ℝ) (2 * t n) :=
          ⟨(by positivity : 0 < 2 * t m).trans hu.1, by linarith [hu.2, htm_tn]⟩
        rw [indicator_of_mem hu, indicator_of_mem hu2]
      · rw [indicator_of_notMem hu]
        by_cases hu' : u ∈ Set.Ioc (0 : ℝ) (2 * t n)
        · rw [indicator_of_mem hu']; exact heatQuad_nonneg hΩ ψ hu'.1
        · rw [indicator_of_notMem hu']
    have hb2 : ∫ x, ‖gradient (heatPotential Ω ψ (T n) (T m)) x‖ ^ 2 ≤
        ∫ u in Set.Ioi (2 * T n), heatQuad Ω ψ u := by
      refine (integral_norm_gradient_sq_heatPotential_le_Ioc hΩ ψ hTn_pos hTn_Tm).trans ?_
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      refine integral_mono
        (((integrableOn_heatQuad hΩ ψ).mono_set (fun u (hu : u ∈ Set.Ioc (2 * T n) (T m + T n)) ↦
          (by positivity : 0 < 2 * T n).trans hu.1)).integrable_indicator measurableSet_Ioc)
        (((integrableOn_heatQuad hΩ ψ).mono_set (fun u (hu : u ∈ Set.Ioi (2 * T n)) ↦
          (by positivity : 0 < 2 * T n).trans hu)).integrable_indicator measurableSet_Ioi)
        fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc (2 * T n) (T m + T n)
      · rw [indicator_of_mem hu, indicator_of_mem hu.1]
      · rw [indicator_of_notMem hu]
        by_cases hu' : u ∈ Set.Ioi (2 * T n)
        · rw [indicator_of_mem hu']
          exact heatQuad_nonneg hΩ ψ ((by positivity : 0 < 2 * T n).trans hu')
        · rw [indicator_of_notMem hu']
    linarith
  have htail1 : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioc 0 (2 * t n), heatQuad Ω ψ u) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ u in Set.Ioc 0 (2 * t n), heatQuad Ω ψ u) =
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc 0 (2 * t n)).indicator (heatQuad Ω ψ) u := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi,
        Set.indicator_indicator, Set.inter_eq_self_of_subset_right
          fun u (hu : u ∈ Set.Ioc 0 (2 * t n)) ↦ hu.1]
    simp_rw [heq]
    suffices Tendsto (fun n : ℕ ↦
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc 0 (2 * t n)).indicator (heatQuad Ω ψ) u)
        atTop (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) by
      simpa using this
    refine tendsto_integral_of_dominated_convergence (heatQuad Ω ψ) ?_
      (integrableOn_heatQuad hΩ ψ) ?_ ?_
    · intro n
      exact (integrableOn_heatQuad hΩ ψ).aestronglyMeasurable.indicator measurableSet_Ioc
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu ↦ ?_
      by_cases hum : u ∈ Set.Ioc 0 (2 * t n)
      · rw [indicator_of_mem hum, Real.norm_of_nonneg (heatQuad_nonneg hΩ ψ hu)]
      · rw [indicator_of_notMem hum, norm_zero]; exact heatQuad_nonneg hΩ ψ hu
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos (hu : 0 < u))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [indicator_of_notMem]
      rintro ⟨_, hle⟩
      have hNle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have h1 : t n ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hNle
      linarith
  have htail2 : Tendsto (fun n : ℕ ↦ ∫ u in Set.Ioi (2 * T n), heatQuad Ω ψ u) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ u in Set.Ioi (2 * T n), heatQuad Ω ψ u) =
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (2 * T n)).indicator (heatQuad Ω ψ) u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        Set.indicator_indicator, Set.inter_eq_self_of_subset_right fun u hu ↦
          (by positivity : 0 < 2 * T n).trans hu]
    simp_rw [heq]
    suffices Tendsto (fun n : ℕ ↦
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi (2 * T n)).indicator (heatQuad Ω ψ) u)
        atTop (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) by
      simpa using this
    refine tendsto_integral_of_dominated_convergence (heatQuad Ω ψ) ?_
      (integrableOn_heatQuad hΩ ψ) ?_ ?_
    · intro n
      exact (integrableOn_heatQuad hΩ ψ).aestronglyMeasurable.indicator measurableSet_Ioi
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u hu ↦ ?_
      by_cases hum : u ∈ Set.Ioi (2 * T n)
      · rw [indicator_of_mem hum, Real.norm_of_nonneg (heatQuad_nonneg hΩ ψ hu)]
      · rw [indicator_of_notMem hum, norm_zero]; exact heatQuad_nonneg hΩ ψ hu
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun u _ ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt u
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      rw [indicator_of_notMem]
      intro hlt
      have hlt' : 2 * ((n : ℝ) + 1) < u := hlt
      have : u < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
      linarith
  have hcauchy : CauchySeq gLp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsum_tend : Tendsto (fun n : ℕ ↦
        2 * (∫ u in Set.Ioc 0 (2 * t n), heatQuad Ω ψ u) +
          2 * (∫ u in Set.Ioi (2 * T n), heatQuad Ω ψ u)) atTop (𝓝 0) := by
      simpa using (htail1.const_mul 2).add (htail2.const_mul 2)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tend) (ε ^ 2) (sq_pos_of_pos hε)
    have hdist_le {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b) : dist (gLp b) (gLp a) < ε := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simpa using hε
      have hbd := hnorm_sq_le hlt
      have hN_bd := hN a ha
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
        (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          heatQuad_nonneg hΩ ψ hu.1))
        (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
          heatQuad_nonneg hΩ ψ ((by positivity : 0 < 2 * T a).trans hu))))] at hN_bd
      have hsq_lt : ‖gLp b - gLp a‖ ^ 2 < ε ^ 2 := hbd.trans_lt hN_bd
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_or_gt n m with hnm | hmn
    · exact hdist_le hn hnm
    · rw [dist_comm]; exact hdist_le hm hmn.le
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨G, hG, ?_, ?_⟩
  · intro v hv_cd hv_supp
    have hgv_cont : Continuous (gradient v) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        (hv_cd.continuous_fderiv (by simp))
    have hgv_supp : HasCompactSupport (gradient v) := by
      refine HasCompactSupport.of_support_subset_isCompact hv_supp.isCompact fun x hx ↦ ?_
      by_contra hnot
      have hv0 : v =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hx (by simp [gradient, hv0.fderiv_eq])
    have hgv_mem : MemLp (gradient v) 2 volume :=
      hgv_cont.memLp_of_hasCompactSupport hgv_supp
    let gvLp : Lp (EuclideanSpace ℝ (Fin 3)) 2 volume := hgv_mem.toLp (gradient v)
    have hL :
        Tendsto (fun n : ℕ ↦ ∫ x, ⟪gradient (heatPotential Ω ψ (t n) (T n)) x, gradient v x⟫_ℝ)
          atTop (𝓝 (∫ x, ⟪G x, gradient v x⟫_ℝ)) := by
      have hcongr_n (n : ℕ) :
          (∫ x, ⟪gradient (heatPotential Ω ψ (t n) (T n)) x, gradient v x⟫_ℝ) =
            ⟪gLp n, gvLp⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_gradient_heatPotential hΩ ψ (ht_pos n) (htT n)).coeFn_toLp,
          hgv_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]
      have hcongr_G : (∫ x, ⟪G x, gradient v x⟫_ℝ) = ⟪G, gvLp⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hgv_mem.coeFn_toLp] with x hx2
        rw [hx2]
      simp_rw [hcongr_n, hcongr_G]
      exact (continuous_inner.comp
        (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hG
    have hR :
        Tendsto (fun n : ℕ ↦
            ∫ x, ⟪gradient (heatPotential Ω ψ (t n) (T n)) x, gradient v x⟫_ℝ)
          atTop (𝓝 (∫ y, v y * ψ y ∂σ)) := by
      have hibp (n : ℕ) :=
        integral_inner_gradient_heatPotential_eq hΩ ψ (ht_pos n) (htT n) hv_cd hv_supp
      simp_rw [hibp]
      obtain ⟨M_v, hM_v⟩ := hv_supp.exists_bound_of_continuous hv_cd.continuous
      have hM_v_nn : 0 ≤ M_v := (norm_nonneg _).trans (hM_v 0)
      let v_bcf : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 3)) ℝ :=
        ⟨⟨v, hv_cd.continuous⟩, 2 * M_v + 1, fun x y ↦ by
          rw [Real.dist_eq]
          calc |v x - v y| ≤ |v x| + |v y| := abs_sub _ _
            _ ≤ M_v + M_v := add_le_add (Real.norm_eq_abs _ ▸ hM_v x) (Real.norm_eq_abs _ ▸ hM_v y)
            _ ≤ 2 * M_v + 1 := by linarith⟩
      have h_unif := TauCeti.tendstoUniformly_heatKernel_convolution v_bcf
        (hv_supp.uniformContinuous_of_continuous hv_cd.continuous)
      have h_tend_pt (y : EuclideanSpace ℝ (Fin 3)) :
          Tendsto (fun n : ℕ ↦ (TauCeti.heatKernel (t n) ⋆ v) y - (TauCeti.heatKernel (T n) ⋆ v) y)
            atTop (𝓝 (v y)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (TauCeti.heatKernel (t n) ⋆ v) y) atTop (𝓝 (v y)) := by
          have ht_nhds : Tendsto t atTop (nhdsWithin 0 (Set.Ioi 0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ ht_pos n)
          exact (h_unif.tendsto_at y).comp ht_nhds
        have h2 : Tendsto (fun n : ℕ ↦ (TauCeti.heatKernel (T n) ⋆ v) y) atTop (𝓝 0) := by
          have hv_int : Integrable v := hv_cd.continuous.integrable_of_hasCompactSupport hv_supp
          have hbd (n : ℕ) : ‖(TauCeti.heatKernel (T n) ⋆ v) y‖ ≤
              (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * ∫ x, |v x| := by
            rw [MeasureTheory.convolution_def]
            refine (norm_integral_le_integral_norm _).trans ?_
            have hpt_x (x : EuclideanSpace ℝ (Fin 3)) :
                ‖(ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.heatKernel (T n) x) (v (y - x))‖ ≤
                  (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * |v (y - x)| := by
              have hTn_pos : 0 < T n := (ht_pos n).trans_le (htT n)
              simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
                abs_of_nonneg (TauCeti.heatKernel_pos hTn_pos x).le]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
              exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
                rw [neg_div, Left.neg_nonpos_iff]; positivity))
            have hint_v : Integrable (fun x ↦ (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * |v (y - x)|) :=
              (hv_int.abs.comp_sub_left y).const_mul _
            have hint_c : Integrable (fun x ↦
                ‖(ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.heatKernel (T n) x) (v (y - x))‖) :=
              hint_v.mono' (by
                have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel (T n) x) =
                    fun x ↦ (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) *
                      Real.exp (-‖x‖ ^ 2 / (4 * T n)) := by
                  ext x; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
                have hc_hk : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
                    TauCeti.heatKernel (T n) x := by rw [hrew]; fun_prop
                simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
                exact ((hc_hk.mul (hv_cd.continuous.comp
                  (continuous_const.sub continuous_id))).norm).aestronglyMeasurable)
                (Eventually.of_forall fun x ↦ by
                  rw [norm_norm]; exact hpt_x x)
            calc ∫ x, ‖(ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.heatKernel (T n) x) (v (y - x))‖
                ≤ ∫ x, (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * |v (y - x)| :=
                    integral_mono hint_c hint_v hpt_x
              _ = (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * ∫ x, |v x| := by
                    rw [integral_const_mul, integral_sub_left_eq_self (fun x ↦ |v x|) volume y]
          have hT_tend : Tendsto (fun n : ℕ ↦ (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2) * ∫ x, |v x|)
              atTop (𝓝 0) := by
            have hT_atTop : Tendsto (fun n : ℕ ↦ 4 * Real.pi * T n) atTop atTop :=
              Tendsto.const_mul_atTop (by positivity)
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hrpow :
                Tendsto (fun n : ℕ ↦ (4 * Real.pi * T n) ^ (-(3 : ℝ) / 2)) atTop (𝓝 0) := by
              have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hT_atTop
              simpa [Function.comp_def, show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by norm_num] using h0
            simpa using hrpow.mul_const (∫ x, |v x|)
          exact squeeze_zero_norm hbd hT_tend
        simpa using h1.sub h2
      have hconv_bd (s : ℝ) (hs : 0 < s) (y : EuclideanSpace ℝ (Fin 3)) :
          |(TauCeti.heatKernel s ⋆ v) y| ≤ M_v := by
        rw [MeasureTheory.convolution_def]
        have hint_x : Integrable (fun x ↦ TauCeti.heatKernel s x * v (y - x)) := by
          refine ((TauCeti.integrable_heatKernel hs).const_mul M_v).mono' ?_
            (Eventually.of_forall fun x ↦ ?_)
          · have hrew : (fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s x) =
                fun x ↦ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := by
              ext x; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
            have hc_hk : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ TauCeti.heatKernel s x := by
              rw [hrew]; fun_prop
            exact (hc_hk.mul
              (hv_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs x).le,
              mul_comm M_v]
            exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hM_v (y - x))
              (TauCeti.heatKernel_pos hs x).le
        simp_rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        calc |∫ x, TauCeti.heatKernel s x * v (y - x)|
            ≤ ∫ x, ‖TauCeti.heatKernel s x * v (y - x)‖ := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ x, M_v * TauCeti.heatKernel s x := by
                refine integral_mono hint_x.norm ((TauCeti.integrable_heatKernel hs).const_mul M_v)
                  fun x ↦ ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos hs x).le,
                  mul_comm M_v]
                exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ hM_v (y - x))
                  (TauCeti.heatKernel_pos hs x).le
          _ = M_v := by rw [integral_const_mul, TauCeti.integral_heatKernel hs, mul_one]
      refine tendsto_integral_of_dominated_convergence (fun y ↦ (2 * M_v) * |ψ y|)
        (fun n ↦ ?_) (hψ_int.const_mul (2 * M_v)) ?_ ?_
      · have hc1 : Continuous (TauCeti.heatKernel (t n) ⋆ v) :=
          (TauCeti.contDiff_heatKernel_convolution (M := M_v) (ht_pos n)
            (Eventually.of_forall fun x ↦ hM_v x)).continuous
        have hc2 : Continuous (TauCeti.heatKernel (T n) ⋆ v) :=
          (TauCeti.contDiff_heatKernel_convolution (M := M_v) ((ht_pos n).trans_le (htT n))
            (Eventually.of_forall fun x ↦ hM_v x)).continuous
        exact (hc1.sub hc2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ)
      · intro n
        refine Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc |(TauCeti.heatKernel (t n) ⋆ v) y - (TauCeti.heatKernel (T n) ⋆ v) y|
            ≤ |(TauCeti.heatKernel (t n) ⋆ v) y| + |(TauCeti.heatKernel (T n) ⋆ v) y| := abs_sub _ _
          _ ≤ M_v + M_v := add_le_add (hconv_bd (t n) (ht_pos n) y)
              (hconv_bd (T n) ((ht_pos n).trans_le (htT n)) y)
          _ = 2 * M_v := by ring
      · exact Eventually.of_forall fun y ↦ (h_tend_pt y).mul_const (ψ y)
    exact tendsto_nhds_unique hL hR
  · have hmeas := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hG
    obtain ⟨ns, hns_mono, hns⟩ := hmeas.exists_seq_tendsto_ae
    have hns_rest : ∀ᵐ x ∂(volume.restrict (frontier Ω)ᶜ),
        Tendsto (fun i ↦ (gLp (ns i)) x) atTop (𝓝 (G x)) :=
      ae_restrict_of_ae hns
    have hcoe_rest : ∀ᵐ x ∂(volume.restrict (frontier Ω)ᶜ),
        ∀ i, (gLp (ns i)) x = gradient (heatPotential Ω ψ (t (ns i)) (T (ns i))) x := by
      rw [ae_all_iff]
      intro i
      exact ae_restrict_of_ae (memLp_gradient_heatPotential hΩ ψ (ht_pos (ns i))
        (htT (ns i))).coeFn_toLp
    rw [EventuallyEq, ae_restrict_iff' isClosed_frontier.isOpen_compl.measurableSet]
    filter_upwards [ae_restrict_iff' isClosed_frontier.isOpen_compl.measurableSet |>.mp hns_rest,
      ae_restrict_iff' isClosed_frontier.isOpen_compl.measurableSet |>.mp hcoe_rest]
      with x hxn hxc hx_compl
    have h1 : Tendsto (fun i ↦ gradient (heatPotential Ω ψ (t (ns i)) (T (ns i))) x)
        atTop (𝓝 (G x)) := by
      simpa only [hxc hx_compl] using hxn hx_compl
    have h2 := (tendsto_gradient_heatPotential_compl_frontier hΩ ψ hx_compl).comp
      hns_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2

/-- Almost-everywhere boundary convergence of `heatPotential Ω ψ (1 / (n + 1)) (n + 1)` to
`-singleLayerOp hΩ ψ` on `∂Ω`, together with a `|ψ|`-integrable uniform dominating envelope. -/
theorem tendsto_heatPotential_ae_surface
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    (ψ : Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable (fun y ↦ F y * |ψ y|) (TauCeti.PDE.euclideanSurfaceMeasure Ω) ∧
      (∀ n : ℕ, ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω,
        |heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) y| ≤ F y) ∧
      (∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω,
        Tendsto (fun n : ℕ ↦ heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) y)
          atTop (𝓝 (-(LayerPotential.singleLayerOp hΩ ψ y)))) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_surface hΩ
  let ψ_abs : Lp ℝ 2 σ := (Lp.memLp ψ).abs.toLp (fun y ↦ |ψ y|)
  let one_Lp : Lp ℝ 2 σ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hprod1 := integrable_laplaceGreen3D_prod hΩ one_Lp ψ_abs
  have hprod2 := integrable_laplaceGreen3D_prod hΩ ψ_abs ψ_abs
  let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ ∫ y', (-LayerPotential.laplaceGreen3D (y - y')) * |ψ y'| ∂σ
  have h_one_ae1 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ one_Lp p.1) =ᵐ[
      σ.prod σ] fun _ ↦ (1 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (memLp_const (1 : ℝ)).coeFn_toLp
  have h_abs_ae1 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ψ_abs p.1) =ᵐ[
      σ.prod σ] fun p ↦ |ψ p.1| :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.memLp ψ).abs.coeFn_toLp
  have h_abs_ae2 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ψ_abs p.2) =ᵐ[
      σ.prod σ] fun p ↦ |ψ p.2| :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.memLp ψ).abs.coeFn_toLp
  have hae_int_y : ∀ᵐ y ∂σ,
      Integrable (fun y' ↦ (-LayerPotential.laplaceGreen3D (y - y')) * |ψ y'|) σ := by
    have hcongr : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (-LayerPotential.laplaceGreen3D (p.1 - p.2)) * |ψ p.2|) =ᵐ[σ.prod σ]
        fun p ↦ -(one_Lp p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ_abs p.2)) := by
      filter_upwards [h_one_ae1, h_abs_ae2] with p h1 h2
      rw [h1, h2]
      ring
    have hint_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          (-LayerPotential.laplaceGreen3D (p.1 - p.2)) * |ψ p.2|) (σ.prod σ) :=
      hprod1.neg.congr hcongr.symm
    exact hint_prod.prod_right_ae
  have hF_int : Integrable (fun y ↦ F y * |ψ y|) σ := by
    have hcongr2 : (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        |ψ p.1| * ((-LayerPotential.laplaceGreen3D (p.1 - p.2)) * |ψ p.2|)) =ᵐ[σ.prod σ]
        fun p ↦ -(ψ_abs p.1 * (LayerPotential.laplaceGreen3D (p.1 - p.2) * ψ_abs p.2)) := by
      filter_upwards [h_abs_ae1, h_abs_ae2] with p h1 h2
      rw [h1, h2]
      ring
    have hint_prod2 : Integrable
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
          |ψ p.1| * ((-LayerPotential.laplaceGreen3D (p.1 - p.2)) * |ψ p.2|)) (σ.prod σ) :=
      hprod2.neg.congr hcongr2.symm
    have hint_l := hint_prod2.integral_prod_left
    refine hint_l.congr (Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul, mul_comm]
  have hae_ne (y : EuclideanSpace ℝ (Fin 3)) : ∀ᵐ y' ∂σ, y' ≠ y := by
    rw [ae_iff]
    have hsub : {y' | ¬ y' ≠ y} = {y} := by ext z; simp
    rw [hsub]
    have hnull : NullSingletonClass (μH[(2 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 3))) :=
      Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 3)) two_pos
    have hle : σ {y} ≤ μHE[(2 : ℕ)] {y} := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω (measurableSet_singleton y)]
      exact measure_mono inter_subset_left
    have hzero : μHE[(2 : ℕ)] ({y} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
      rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, _root_.smul_apply,
        Nat.cast_ofNat, measure_singleton y, smul_zero]
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
  refine ⟨F, hF_int, fun n ↦ ?_, ?_⟩
  · filter_upwards [hae_int_y] with y hInt
    have ht : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hint_w : Integrable (fun y' ↦
        heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y') * ψ y') σ := by
      refine hInt.mono' (((measurable_heatTruncKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ)) ?_
      filter_upwards [hae_ne y] with y' hy'
      have hz : y - y' ≠ 0 := sub_ne_zero.mpr hy'.symm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
      exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_neg_laplaceGreen3D ht hz) (abs_nonneg _)
    have hhp : heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) y =
        ∫ y', heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y') * ψ y' ∂σ := rfl
    rw [hhp, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hint_w.norm hInt ?_
    filter_upwards [hae_ne y] with y' hy'
    have hz : y - y' ≠ 0 := sub_ne_zero.mpr hy'.symm
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
    exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_neg_laplaceGreen3D ht hz) (abs_nonneg _)
  · filter_upwards [hae_int_y, LayerPotential.coeFn_singleLayerOp hΩ ψ] with y hInt hS
    rw [hS, LayerPotential.singleLayerPotential3D_def]
    have hcongr_neg : -(∫ y', LayerPotential.laplaceGreen3D (y - y') * ψ y' ∂σ) =
        ∫ y', (-LayerPotential.laplaceGreen3D (y - y')) * ψ y' ∂σ := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_); dsimp only; ring
    rw [hcongr_neg]
    have hhp (n : ℕ) : heatPotential Ω ψ (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) y =
        ∫ y', heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y') * ψ y' ∂σ := rfl
    simp_rw [hhp]
    refine tendsto_integral_of_dominated_convergence
      (fun y' ↦ (-LayerPotential.laplaceGreen3D (y - y')) * |ψ y'|)
      (fun n ↦ ((measurable_heatTruncKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable ψ)))
      hInt ?_ ?_
    · intro n
      have ht : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (Nat.cast_add_one_pos n)
      filter_upwards [hae_ne y] with y' hy'
      have hz : y - y' ≠ 0 := sub_ne_zero.mpr hy'.symm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatTruncKernel_nonneg ht _)]
      exact mul_le_mul_of_nonneg_right (heatTruncKernel_le_neg_laplaceGreen3D ht hz) (abs_nonneg _)
    · filter_upwards [hae_ne y] with y' hy'
      have hz : y - y' ≠ 0 := sub_ne_zero.mpr hy'.symm
      have hint_val := LayerPotential.integral_Ioi_heatKernel_fin_three hz
      have hpos : 0 < -LayerPotential.laplaceGreen3D (y - y') :=
        neg_pos.mpr (LayerPotential.laplaceGreen3D_neg_of_ne_zero hz)
      have hint_oi : IntegrableOn (fun s ↦ TauCeti.heatKernel s (y - y')) (Set.Ioi 0) volume :=
        Integrable.of_integral_ne_zero (hint_val ▸ hpos.ne')
      have hker_tend : Tendsto (fun n : ℕ ↦
          heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y'))
          atTop (𝓝 (-LayerPotential.laplaceGreen3D (y - y'))) := by
        rw [← hint_val]
        have heq_ind (n : ℕ) :
            heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y') =
              ∫ s in Set.Ioi (0 : ℝ),
                (Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
                  (fun s ↦ TauCeti.heatKernel s (y - y')) s := by
          have hhk : heatTruncKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (y - y') =
              ∫ s in Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1),
                TauCeti.heatKernel s (y - y') := rfl
          rw [hhk, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
            Set.inter_eq_self_of_subset_right fun s (hs : s ∈ Set.Ioc _ _) ↦
              (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).trans hs.1]
        simp_rw [heq_ind]
        have hm_s : Measurable fun s : ℝ ↦ TauCeti.heatKernel s (y - y') := by
          have hrew : (fun s : ℝ ↦ TauCeti.heatKernel s (y - y')) =
              fun s ↦ (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-‖y - y'‖ ^ 2 / (4 * s)) := by
            ext s; rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
          rw [hrew]; fun_prop
        refine tendsto_integral_of_dominated_convergence (fun s ↦ TauCeti.heatKernel s (y - y'))
          (fun n ↦ (hm_s.aestronglyMeasurable.indicator measurableSet_Ioc).restrict)
          hint_oi ?_ ?_
        · intro n
          rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun s hs ↦ ?_
          have hnn : 0 ≤ TauCeti.heatKernel s (y - y') := (TauCeti.heatKernel_pos hs _).le
          by_cases hmem : s ∈ Set.Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
          · rw [indicator_of_mem hmem, Real.norm_of_nonneg hnn]
          · rw [indicator_of_notMem hmem, norm_zero]; exact hnn
        · rw [ae_restrict_iff' measurableSet_Ioi]
          refine Eventually.of_forall fun s hs ↦ ?_
          obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (hs : 0 < s)
          obtain ⟨N₂, hN₂⟩ := exists_nat_gt s
          refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
          rw [indicator_of_mem]
          constructor
          · have hN₁le : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left N₁ N₂) hn) 1
            exact (one_div_le_one_div_of_le
              (by positivity : (0 : ℝ) < (N₁ : ℝ) + 1) hN₁le).trans_lt hN₁
          · exact hN₂.le.trans (by
              have := le_trans (le_max_right N₁ N₂) hn
              exact_mod_cast this.trans (Nat.le_succ n))
      exact hker_tend.mul_const (ψ y')

end PaperLib.LayerPotential

end
