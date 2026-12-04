module

public import PaperLib.Analysis.NonlinearParabolicRegularity.LogSobolevDomain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Davies Hypercontractivity and Small-Time Gaussian Neumann Heat Kernel Bounds

This module proves the small-time Gaussian upper bound for the Neumann heat kernel on any smooth
connected bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`):

1. `exists_davies_L2_to_Linf_bound`: Davies' exponential perturbation `L² → L^∞` ultracontractivity
   estimate `e^{α ψ(x)} ∫_Ω p(T, x, z) f(z) dz ≤ C_D T^{-n/4} e^{4 T α²} ‖e^{α ψ} f‖_{L²(Ω)}`
   for smooth `ψ` with `‖∇ψ‖ ≤ 1`, proved by differentiating along `p(s) = 2 / √(1 - s / T)`.
2. `exists_neumannHeatKernel_gaussian_bound`: the small-time (`0 < t ≤ 1`) Gaussian kernel bound
   `p(t, x, y) ≤ C t^{-n/2} exp(-‖x - y‖² / (16 t))` via duality and Chapman–Kolmogorov at `t / 2`.
3. `exists_integral_exp_dist_neumannHeatKernel_le`: uniform boundedness of the exponentially
   weighted integral `∫_Ω exp(γ ‖x - z‖ / √t) p(t, x, z) dx ≤ C` for `0 < t ≤ 1`.
-/

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

public section

noncomputable section

section DaviesHypercontractivity

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma davies_hypercontractive_mono (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {C_LS : ℝ} (hCLS_pos : 0 < C_LS)
    (hLS : ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      DifferentiableOn ℝ v (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ContinuousOn (gradient v) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < v x) →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
          ε * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient v x‖ ^ 2) + 1) +
            (n : ℝ) / 2 * Real.log (C_LS / ε))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_grad : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ψ x‖ ≤ 1)
    (α : ℝ) {T : ℝ} (hT_pos : 0 < T)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), η ≤ h y) :
    let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun s x ↦ Real.exp (α * ψ x) * neumannHeatSemigroup S h (s + δ₀) x
    let p : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (1 - s / T)
    let I : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _), (w s x) ^ (p s)
    let L : ℝ → ℝ := fun s ↦ (1 / p s) * Real.log (I s)
    let K_T : ℝ := Real.log (C_LS / (8 * T))
    let H : ℝ → ℝ := fun s ↦ s - (n : ℝ) / 2 * (K_T / p s + 2 * (Real.log (p s) + 1) / p s) -
      4 * T * α ^ 2 * Real.sqrt (1 - s / T)
    ∀ s₁ ∈ Ioo 0 T, L s₁ - H s₁ ≤ L 0 - H 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ neumannHeatSemigroup S h (s + δ₀) x
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ Real.exp (α * ψ x) * u s x
  let p : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (1 - s / T)
  let I : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _), (w s x) ^ (p s)
  let L : ℝ → ℝ := fun s ↦ (1 / p s) * Real.log (I s)
  let K_T : ℝ := Real.log (C_LS / (8 * T))
  let H : ℝ → ℝ := fun s ↦ s - (n : ℝ) / 2 * (K_T / p s + 2 * (Real.log (p s) + 1) / p s) -
    4 * T * α ^ 2 * Real.sqrt (1 - s / T)
  -- Uniform bounds on `u`, `∂_s u`, and `e^{α ψ}` on `[0, T] × closure Ω`.
  obtain ⟨M₀, M₁, hM₀_nn, hM₁_nn, hu_bd, hdu_bd⟩ :=
    exists_bound_semigroup_and_deriv_on_Ioi S h hδ₀
  obtain ⟨m_e, hm_e_mem, hm_e⟩ := hΩ.isBounded.isCompact_closure.exists_isMinOn
    (hΩ.nonempty.mono subset_closure) ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn)
  obtain ⟨M_e, hM_e_mem, hM_e⟩ := hΩ.isBounded.isCompact_closure.exists_isMaxOn
    (hΩ.nonempty.mono subset_closure) ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn)
  let e_min : ℝ := Real.exp (α * ψ m_e)
  let e_max : ℝ := Real.exp (α * ψ M_e)
  have he_min_pos : 0 < e_min := Real.exp_pos _
  have he_max_pos : 0 < e_max := Real.exp_pos _
  have hu_ge : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), η ≤ u s x := fun s hs x hx ↦
    neumannHeatSemigroup_ge_of_ae_ge S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hη
      (by linarith) hx
  have hw_ge : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), e_min * η ≤ w s x := fun s hs x hx ↦
    mul_le_mul (hm_e hx) (hu_ge s hs x hx) hη_pos.le (Real.exp_pos _).le
  have hw_le : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), w s x ≤ e_max * M₀ := fun s hs x hx ↦ by
    have hu1 : u s x ≤ M₀ := (le_abs_self _).trans (hu_bd (s + δ₀) (by linarith) x)
    exact mul_le_mul (hM_e hx) hu1 (le_trans hη_pos.le (hu_ge s hs x hx)) he_max_pos.le
  have hw_pos : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), 0 < w s x := fun s hs x hx ↦
    lt_of_lt_of_le (mul_pos he_min_pos hη_pos) (hw_ge s hs x hx)
  have hp_ge2 : ∀ s ∈ Ico 0 T, 2 ≤ p s := fun s ⟨hs0, hsT⟩ ↦ by
    dsimp only [p]
    have h1 : 0 < 1 - s / T := sub_pos.mpr ((div_lt_one hT_pos).mpr hsT)
    have h2 : Real.sqrt (1 - s / T) ≤ 1 :=
      Real.sqrt_le_one.mpr (sub_le_self 1 (div_nonneg hs0 hT_pos.le))
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1)]; linarith
  have hp_pos : ∀ s ∈ Ico 0 T, 0 < p s := fun s hs ↦ lt_of_lt_of_le two_pos (hp_ge2 s hs)
  have hI_pos : ∀ s ∈ Ico 0 T, 0 < I s := fun s hs ↦ by
    have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ.nonempty).ne'
        hΩ.isBounded.measure_lt_top.ne
    have hws_cont : ContinuousOn (fun x ↦ (w s x) ^ (p s)) (closure (Ω : Set _)) :=
      (((contDiff_const.mul hψ_cd).exp.continuous.mul
        (contDiff_neumannHeatSemigroup_space S h
          (by linarith [hs.1])).continuous).continuousOn).rpow_const
        fun x hx ↦ Or.inl (hw_pos s hs.1 x hx).ne'
    have hle : volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (e_min * η) ^ (p s) ≤ I s := by
      have hconst : ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (e_min * η) ^ (p s) =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (e_min * η) ^ (p s) := by
        simp [Measure.real]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const hΩ.isBounded.measure_lt_top.ne)
        ((hws_cont.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure)
        Ω.isOpen.measurableSet fun x hx ↦
          Real.rpow_le_rpow (mul_pos he_min_pos hη_pos).le (hw_ge s hs.1 x (subset_closure hx))
            (hp_pos s hs).le
    exact lt_of_lt_of_le (mul_pos hvol_pos (Real.rpow_pos_of_pos (mul_pos he_min_pos hη_pos) _)) hle
  -- Continuity of `I`, `p`, `L`, `H` on `[0, s₁]` for every `s₁ ∈ (0, T)`.
  have hp_deriv : ∀ s ∈ Iio T, HasDerivAt p ((p s) ^ 3 / (8 * T)) s := fun s hsT ↦ by
    have h1 : 0 < 1 - s / T := sub_pos.mpr ((div_lt_one hT_pos).mpr hsT)
    have hd1 : HasDerivAt (fun r ↦ 1 - r / T) (-(1 / T)) s :=
      ((hasDerivAt_id s).div_const T).const_sub 1
    have hd2 : HasDerivAt (fun r ↦ Real.sqrt (1 - r / T))
        (-(1 / T) / (2 * Real.sqrt (1 - s / T))) s := hd1.sqrt h1.ne'
    have hdp : HasDerivAt (fun r ↦ 2 * (Real.sqrt (1 - r / T))⁻¹)
        (2 * (-(-(1 / T) / (2 * Real.sqrt (1 - s / T))) / Real.sqrt (1 - s / T) ^ 2)) s :=
      (hd2.inv (Real.sqrt_pos.mpr h1).ne').const_mul 2
    have hpeq : (fun r ↦ 2 * (Real.sqrt (1 - r / T))⁻¹) = p :=
      funext fun r ↦ by simp [p, div_eq_mul_inv]
    rw [hpeq] at hdp
    refine hdp.congr_deriv ?_
    have hsq : Real.sqrt (1 - s / T) ^ 2 = 1 - s / T := Real.sq_sqrt h1.le
    dsimp only [p]
    have hsr : Real.sqrt (1 - s / T) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    field_simp [hsr, hT_pos.ne']
    ring
  have hH_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt H (1 + (n : ℝ) / 2 * (((p s) ^ 3 / (8 * T)) / (p s) ^ 2) *
        (K_T + 2 * Real.log (p s)) + p s * α ^ 2) s := fun s ⟨hs0, hsT⟩ ↦ by
    have h1 : 0 < 1 - s / T := sub_pos.mpr ((div_lt_one hT_pos).mpr hsT)
    have hps : 0 < p s := hp_pos s ⟨hs0.le, hsT⟩
    have hdp := hp_deriv s hsT
    have hd_inv : HasDerivAt (fun r ↦ (p r)⁻¹) (-((p s) ^ 3 / (8 * T)) / (p s) ^ 2) s :=
      hdp.inv hps.ne'
    have hd_KT : HasDerivAt (fun r ↦ K_T / p r)
        (K_T * (-((p s) ^ 3 / (8 * T)) / (p s) ^ 2)) s := by
      simpa [div_eq_mul_inv] using hd_inv.const_mul K_T
    have hd_log : HasDerivAt (fun r ↦ Real.log (p r) + 1) (((p s) ^ 3 / (8 * T)) / p s) s := by
      simpa using (hdp.log hps.ne').add_const 1
    have hd_quot : HasDerivAt (fun r ↦ 2 * (Real.log (p r) + 1) / p r)
        (2 * (-Real.log (p s) * ((p s) ^ 3 / (8 * T)) / (p s) ^ 2)) s := by
      have hq : HasDerivAt (fun r ↦ 2 * ((Real.log (p r) + 1) / p r))
          (2 * ((((p s) ^ 3 / (8 * T)) / p s * p s -
            (Real.log (p s) + 1) * ((p s) ^ 3 / (8 * T))) / (p s) ^ 2)) s :=
        (hd_log.div hdp hps.ne').const_mul 2
      have hrew : (fun r ↦ 2 * ((Real.log (p r) + 1) / p r)) =
          fun r ↦ 2 * (Real.log (p r) + 1) / p r := funext fun r ↦ by ring
      rw [hrew] at hq
      refine hq.congr_deriv ?_; field_simp [hps.ne', hT_pos.ne']; ring
    have hd_sqrt : HasDerivAt (fun r ↦ 4 * T * α ^ 2 * Real.sqrt (1 - r / T))
        (-(p s * α ^ 2)) s := by
      have hd1 : HasDerivAt (fun r ↦ 1 - r / T) (-(1 / T)) s :=
        ((hasDerivAt_id s).div_const T).const_sub 1
      have hd2 := (hd1.sqrt h1.ne').const_mul (4 * T * α ^ 2)
      refine hd2.congr_deriv ?_
      dsimp only [p]
      have hsr : Real.sqrt (1 - s / T) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
      field_simp [hsr, hT_pos.ne']; ring
    have hdH := ((hasDerivAt_id s).sub ((hd_KT.add hd_quot).const_mul ((n : ℝ) / 2))).sub hd_sqrt
    refine hdH.congr_deriv ?_; field_simp [hps.ne', hT_pos.ne']; ring
  -- Derivative of `I` and `L` at `s ∈ (0, T)`, and monotonicity `L s₁ - H s₁ ≤ L 0 - H 0`.
  have hLH_le : ∀ s₁ ∈ Ioo 0 T, L s₁ - H s₁ ≤ L 0 - H 0 := by
    intro s₁ ⟨hs₁0, hs₁T⟩
    have hI_contOn : ContinuousOn I (Icc 0 s₁) := by
      have hp_max : 0 < p s₁ := hp_pos s₁ ⟨hs₁0.le, hs₁T⟩
      have hM_bound : ∀ s ∈ Icc 0 s₁, ∀ x ∈ (Ω : Set _),
          ‖(w s x) ^ (p s)‖ ≤ max 1 (e_max * M₀) ^ (p s₁) := fun s ⟨hs0, hs1⟩ x hx ↦ by
        rw [Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos (hw_pos s hs0 x (subset_closure hx)) _)]
        have hps_le : p s ≤ p s₁ := by
          dsimp only [p]
          refine div_le_div_of_nonneg_left zero_le_two
            (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hT_pos).mpr hs₁T))) ?_
          exact Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_right hs1 hT_pos.le])
        calc (w s x) ^ (p s)
            ≤ (max 1 (e_max * M₀)) ^ (p s) :=
              Real.rpow_le_rpow (hw_pos s hs0 x (subset_closure hx)).le
                ((hw_le s hs0 x (subset_closure hx)).trans (le_max_right _ _))
                (hp_pos s ⟨hs0, lt_of_le_of_lt hs1 hs₁T⟩).le
          _ ≤ (max 1 (e_max * M₀)) ^ (p s₁) :=
              Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hps_le
      refine continuousOn_of_dominated (μ := μ)
        (bound := fun _ ↦ max 1 (e_max * M₀) ^ (p s₁)) ?_ ?_ (integrable_const _) ?_
      · intro s hs
        exact ((((contDiff_const.mul hψ_cd).exp.continuous.mul
          (contDiff_neumannHeatSemigroup_space S h
            (by linarith [hs.1])).continuous).continuousOn.rpow_const
          fun x hx ↦ Or.inl (hw_pos s hs.1 x hx).ne').mono subset_closure).aestronglyMeasurable
          Ω.isOpen.measurableSet
      · intro s hs
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact hM_bound s hs x hx
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        have hw_c : ContinuousOn (fun s ↦ w s x) (Icc 0 s₁) := by
          have hu_c : ContinuousOn (fun s ↦ u s x) (Icc 0 s₁) := fun s hs ↦ by
            have h1 : ContinuousAt (fun r ↦ neumannHeatSemigroup S h r x) (s + δ₀) :=
              (hasDerivAt_neumannHeatSemigroup S h (by linarith [hs.1]) x).continuousAt
            exact (h1.comp (f := fun r ↦ r + δ₀)
              (continuousAt_id.add continuousAt_const)).continuousWithinAt
          exact continuousOn_const.mul hu_c
        have hp_c : ContinuousOn p (Icc 0 s₁) := fun s hs ↦
          (hp_deriv s (lt_of_le_of_lt hs.2 hs₁T)).continuousAt.continuousWithinAt
        exact hw_c.rpow hp_c fun s hs ↦ Or.inl (hw_pos s hs.1 x (subset_closure hx)).ne'
    have hLH_contOn : ContinuousOn (fun s ↦ L s - H s) (Icc 0 s₁) := by
      have hp_c : ContinuousOn p (Icc 0 s₁) := fun s hs ↦
        (hp_deriv s (lt_of_le_of_lt hs.2 hs₁T)).continuousAt.continuousWithinAt
      have hL_c : ContinuousOn L (Icc 0 s₁) :=
        (continuousOn_const.div hp_c fun s hs ↦ (hp_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁T⟩).ne').mul
          (hI_contOn.log fun s hs ↦ (hI_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁T⟩).ne')
      have hH_c : ContinuousOn H (Icc 0 s₁) := by
        have h1 : ContinuousOn (fun s ↦ K_T / p s) (Icc 0 s₁) :=
          continuousOn_const.div hp_c fun s hs ↦ (hp_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁T⟩).ne'
        have h2 : ContinuousOn (fun s ↦ 2 * (Real.log (p s) + 1) / p s) (Icc 0 s₁) :=
          (continuousOn_const.mul ((hp_c.log fun s hs ↦
            (hp_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁T⟩).ne').add continuousOn_const)).div hp_c
            fun s hs ↦ (hp_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs₁T⟩).ne'
        have h3 : ContinuousOn (fun s ↦ 4 * T * α ^ 2 * Real.sqrt (1 - s / T)) (Icc 0 s₁) :=
          continuousOn_const.mul
            ((continuousOn_const.sub (continuousOn_id.div_const T)).sqrt)
        exact (continuousOn_id.sub (continuousOn_const.mul (h1.add h2))).sub h3
      exact hL_c.sub hH_c
    have hderiv_nonpos : ∀ s ∈ Ioo 0 s₁, ∃ d : ℝ, HasDerivAt (fun r ↦ L r - H r) d s ∧ d ≤ 0 := by
      intro s ⟨hs0, hss₁⟩
      have hsT : s < T := lt_trans hss₁ hs₁T
      have hps_ge2 : 2 ≤ p s := hp_ge2 s ⟨hs0.le, hsT⟩
      have hps_pos : 0 < p s := hp_pos s ⟨hs0.le, hsT⟩
      have hIs_pos : 0 < I s := hI_pos s ⟨hs0.le, hsT⟩
      -- Differentiate `I` at `s` via dominated convergence on `Ioo 0 ((s + T) / 2)`.
      let b : ℝ := (s + T) / 2
      have hsb : s < b := by dsimp only [b]; linarith
      have hbT : b < T := by dsimp only [b]; linarith
      let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r x ↦ (w r x) ^ (p r)
      let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r x ↦
        ((p r) ^ 3 / (8 * T)) * (w r x) ^ (p r) * Real.log (w r x) +
          p r * Real.exp (α * ψ x) * (w r x) ^ (p r - 1) *
            deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀)
      have hF_diff : ∀ᵐ x ∂μ, ∀ r ∈ Ioo 0 b, HasDerivAt (F · x) (F' r x) r := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx r ⟨hr0, hrb⟩
        have hrT : r < T := lt_trans hrb hbT
        have hwr_pos : 0 < w r x := hw_pos r hr0.le x (subset_closure hx)
        have hdu_raw := hasDerivAt_neumannHeatSemigroup S h (t := r + δ₀) (by linarith) x
        have hdu_at : HasDerivAt (fun τ ↦ u τ x)
            (deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀)) r := by
          have hc := hdu_raw.comp r ((hasDerivAt_id r).add_const δ₀)
          rw [mul_one, ← hdu_raw.deriv] at hc
          exact hc
        have hdw_at : HasDerivAt (fun τ ↦ w τ x)
            (Real.exp (α * ψ x) * deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀)) r :=
          hdu_at.const_mul (Real.exp (α * ψ x))
        have hdlog_at : HasDerivAt (fun τ ↦ Real.log (w τ x))
            (Real.exp (α * ψ x) * deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀) /
              w r x) r := hdw_at.log hwr_pos.ne'
        have hdexp_at : HasDerivAt (fun τ ↦ Real.exp (p τ * Real.log (w τ x)))
            (Real.exp (p r * Real.log (w r x)) *
              (((p r) ^ 3 / (8 * T)) * Real.log (w r x) +
                p r * (Real.exp (α * ψ x) *
                  deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀) / w r x))) r := by
          have hmul := (hp_deriv r hrT).mul hdlog_at
          have hexp := hmul.exp
          refine hexp.congr_deriv ?_
          dsimp only [Pi.mul_apply]
        have hev : (fun τ ↦ Real.exp (p τ * Real.log (w τ x))) =ᶠ[𝓝 r] (F · x) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hr0, hrb⟩] with τ hτ
          dsimp only [F]
          rw [Real.rpow_def_of_pos (hw_pos τ hτ.1.le x (subset_closure hx)), mul_comm]
        refine (hdexp_at.congr_of_eventuallyEq hev.symm).congr_deriv ?_
        have hpow_eq : Real.exp (p r * Real.log (w r x)) = (w r x) ^ (p r) := by
          rw [Real.rpow_def_of_pos hwr_pos, mul_comm]
        have hpow_div : (w r x) ^ (p r) / w r x = (w r x) ^ (p r - 1) := by
          rw [Real.rpow_sub hwr_pos, Real.rpow_one]
        rw [hpow_eq]; dsimp only [F']
        linear_combination p r * Real.exp (α * ψ x) *
          deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀) * hpow_div
      -- Uniform bound on `F' r x` for `r ∈ (0, b)` and `x ∈ Ω`.
      let W_max : ℝ := max 1 (e_max * M₀)
      let L_max : ℝ := max |Real.log (e_min * η)| |Real.log (e_max * M₀)|
      let B_F' : ℝ := ((p b) ^ 3 / (8 * T)) * W_max ^ (p b) * L_max +
        p b * e_max * W_max ^ (p b) * M₁
      have hF'_bd : ∀ᵐ x ∂μ, ∀ r ∈ Ioo 0 b, ‖F' r x‖ ≤ B_F' := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx r ⟨hr0, hrb⟩
        have hrT : r < T := lt_trans hrb hbT
        have hpr_le : p r ≤ p b := by
          dsimp only [p]
          refine div_le_div_of_nonneg_left zero_le_two
            (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hT_pos).mpr hbT)))
            (Real.sqrt_le_sqrt (by linarith [div_le_div_of_nonneg_right hrb.le hT_pos.le]))
        have hpr_pos : 0 < p r := hp_pos r ⟨hr0.le, hrT⟩
        have hpb_pos : 0 < p b := hp_pos b ⟨by linarith, hbT⟩
        have hwr_pos : 0 < w r x := hw_pos r hr0.le x (subset_closure hx)
        have hwr_pow : (w r x) ^ (p r) ≤ W_max ^ (p b) :=
          (Real.rpow_le_rpow hwr_pos.le ((hw_le r hr0.le x (subset_closure hx)).trans
            (le_max_right _ _)) hpr_pos.le).trans
            (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hpr_le)
        have hwr_pow1 : (w r x) ^ (p r - 1) ≤ W_max ^ (p b) :=
          (Real.rpow_le_rpow hwr_pos.le ((hw_le r hr0.le x (subset_closure hx)).trans
            (le_max_right _ _)) (by linarith [hp_ge2 r ⟨hr0.le, hrT⟩])).trans
            (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith))
        have hlog_bd : |Real.log (w r x)| ≤ L_max := by
          have h1 : Real.log (e_min * η) ≤ Real.log (w r x) :=
            Real.log_le_log (mul_pos he_min_pos hη_pos) (hw_ge r hr0.le x (subset_closure hx))
          have h2 : Real.log (w r x) ≤ Real.log (e_max * M₀) :=
            Real.log_le_log hwr_pos (hw_le r hr0.le x (subset_closure hx))
          rw [abs_le]; constructor
          · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h1)
          · exact h2.trans ((le_abs_self _).trans (le_max_right _ _))
        have hdu1 : |deriv (fun τ ↦ neumannHeatSemigroup S h τ x) (r + δ₀)| ≤ M₁ :=
          hdu_bd (r + δ₀) (by linarith) x
        dsimp only [F', B_F']
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (p r) ^ 3 / (8 * T)),
            abs_of_pos (Real.rpow_pos_of_pos hwr_pos _)]
          have hp3 : (p r) ^ 3 / (8 * T) ≤ (p b) ^ 3 / (8 * T) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hpr_pos.le hpr_le 3) (by positivity)
          exact mul_le_mul (mul_le_mul hp3 hwr_pow (Real.rpow_nonneg hwr_pos.le _) (by positivity))
            hlog_bd (abs_nonneg _) (by positivity)
        · rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpr_pos, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.rpow_pos_of_pos hwr_pos _)]
          have h12 : p r * Real.exp (α * ψ x) ≤ p b * e_max :=
            mul_le_mul hpr_le (hM_e (subset_closure hx)) (Real.exp_pos _).le hpb_pos.le
          have h123 : p r * Real.exp (α * ψ x) * (w r x) ^ (p r - 1) ≤
              p b * e_max * W_max ^ (p b) :=
            mul_le_mul h12 hwr_pow1 (Real.rpow_nonneg hwr_pos.le _) (by positivity)
          exact mul_le_mul h123 hdu1 (abs_nonneg _) (by positivity)
      have hF'_s_eq : F' s =ᵐ[μ] fun x ↦
          ((p s) ^ 3 / (8 * T)) * ((w s x) ^ (p s) * Real.log (w s x)) +
            p s * (Laplacian.laplacian (u s) x * (Real.exp (α * ψ x) * (w s x) ^ (p s - 1))) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        dsimp only [F', u]
        rw [deriv_neumannHeatSemigroup_eq_laplacian S h (by linarith) (subset_closure hx)]
        ring
      have hus_c2 : ContDiff ℝ 2 (u s) :=
        (contDiff_neumannHeatSemigroup_space S h (by linarith)).of_le (by simp)
      have hws_cont : ContinuousOn (w s) (closure (Ω : Set _)) :=
        ((contDiff_const.mul hψ_cd).exp.continuous.mul hus_c2.continuous).continuousOn
      have hF'_meas : AEStronglyMeasurable (F' s) μ := by
        have hc1 : ContinuousOn (fun x ↦ ((p s) ^ 3 / (8 * T)) *
            ((w s x) ^ (p s) * Real.log (w s x))) (closure (Ω : Set _)) :=
          continuousOn_const.mul
            ((hws_cont.rpow_const fun x hx ↦ Or.inl (hw_pos s hs0.le x hx).ne').mul
            (hws_cont.log fun x hx ↦ (hw_pos s hs0.le x hx).ne'))
        have hc2 : ContinuousOn (fun x ↦ p s * (Laplacian.laplacian (u s) x *
            (Real.exp (α * ψ x) * (w s x) ^ (p s - 1)))) (closure (Ω : Set _)) :=
          continuousOn_const.mul (hus_c2.continuous_laplacian.continuousOn.mul
            (((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul
              (hws_cont.rpow_const fun x hx ↦ Or.inl (hw_pos s hs0.le x hx).ne')))
        exact (((hc1.add hc2).mono subset_closure).aestronglyMeasurable
          Ω.isOpen.measurableSet).congr hF'_s_eq.symm
      have hF_meas : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (F r) μ :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs0, hsb⟩) fun r hr ↦
          ((((contDiff_const.mul hψ_cd).exp.continuous.mul
            (contDiff_neumannHeatSemigroup_space S h
              (by linarith [hr.1])).continuous).continuousOn.rpow_const
            fun x hx ↦ Or.inl (hw_pos r hr.1.le x hx).ne').mono subset_closure).aestronglyMeasurable
            Ω.isOpen.measurableSet
      have hF_int : Integrable (F s) μ :=
        ((hws_cont.rpow_const fun x hx ↦ Or.inl (hw_pos s hs0.le x hx).ne').integrableOn_compact
          hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hdI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
        (s := Ioo 0 b) (bound := fun _ ↦ B_F') (isOpen_Ioo.mem_nhds ⟨hs0, hsb⟩)
        hF_meas hF_int hF'_meas hF'_bd (integrable_const B_F') hF_diff).2
      -- Assemble `HasDerivAt L dL s` and bound `dL ≤ dH`.
      have hdL : HasDerivAt L
          (-((p s) ^ 3 / (8 * T)) / (p s) ^ 2 * Real.log (I s) +
            (1 / p s) * ((∫ x in (Ω : Set _), F' s x) / I s)) s := by
        have h1 : HasDerivAt (fun r ↦ 1 / p r) (-((p s) ^ 3 / (8 * T)) / (p s) ^ 2) s := by
          have hinv : HasDerivAt (fun r ↦ (p r)⁻¹) (-((p s) ^ 3 / (8 * T)) / (p s) ^ 2) s :=
            (hp_deriv s hsT).inv hps_pos.ne'
          simpa only [one_div] using hinv
        have h2 := hdI.log hIs_pos.ne'
        exact h1.mul h2
      have hdH := hH_deriv s ⟨hs0, hsT⟩
      refine ⟨(-((p s) ^ 3 / (8 * T)) / (p s) ^ 2 * Real.log (I s) +
            (1 / p s) * ((∫ x in (Ω : Set _), F' s x) / I s)) -
          (1 + (n : ℝ) / 2 * (((p s) ^ 3 / (8 * T)) / (p s) ^ 2) *
            (K_T + 2 * Real.log (p s)) + p s * α ^ 2),
        hdL.sub hdH, ?_⟩
      -- Apply IBP and Log-Sobolev to `vn(x) := (w s x)^(p s / 2) / √(I s)`.
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (w s x) ^ (p s / 2)
      let vn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x / Real.sqrt (I s)
      have hv_sq : ∀ x ∈ closure (Ω : Set _), (v x) ^ 2 = (w s x) ^ (p s) := fun x hx ↦ by
        dsimp only [v]
        rw [← Real.rpow_two, ← Real.rpow_mul (hw_pos s hs0.le x hx).le]; congr 1; ring
      have hint_v2 : ∫ x in (Ω : Set _), (v x) ^ 2 = I s :=
        setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ hv_sq x (subset_closure hx)
      have hibp := ibp_weighted_semigroup_bound hn hΩ hρ_cd hρ_pos hρ_zero
        hρ_norm hψ_cd hψ_grad α
        hus_c2 (fun x hx ↦ neumann_neumannHeatSemigroup S h (by linarith) hx)
        (fun x hx ↦ lt_of_lt_of_le hη_pos (hu_ge s hs0.le x hx)) hps_ge2
      -- Split `∫_Ω F' s` into entropy part + IBP part.
      have h1_int : IntegrableOn (fun x ↦ (w s x) ^ (p s) * Real.log (w s x)) (Ω : Set _) :=
        (((hws_cont.rpow_const fun x hx ↦ Or.inl (hw_pos s hs0.le x hx).ne').mul
          (hws_cont.log fun x hx ↦ (hw_pos s hs0.le x hx).ne')).integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have h2_int : IntegrableOn (fun x ↦ Laplacian.laplacian (u s) x *
          (Real.exp (α * ψ x) * (w s x) ^ (p s - 1))) (Ω : Set _) :=
        ((hus_c2.continuous_laplacian.continuousOn.mul
          (((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul
            (hws_cont.rpow_const fun x hx ↦
              Or.inl (hw_pos s hs0.le x hx).ne'))).integrableOn_compact
            hΩ.isBounded.isCompact_closure).mono_set subset_closure
      have hF'_int_eq : ∫ x in (Ω : Set _), F' s x =
          ((p s) ^ 3 / (8 * T)) * (∫ x in (Ω : Set _), (w s x) ^ (p s) * Real.log (w s x)) +
            p s * ∫ x in (Ω : Set _), Laplacian.laplacian (u s) x *
              (Real.exp (α * ψ x) * (w s x) ^ (p s - 1)) := by
        rw [integral_congr_ae hF'_s_eq,
          integral_add (h1_int.const_mul _) (h2_int.const_mul _),
          integral_const_mul, integral_const_mul]
      -- Verify hypotheses of `hLS` for `vn`.
      have hvn_cont : ContinuousOn vn (closure (Ω : Set _)) :=
        (hws_cont.rpow_const fun x hx ↦ Or.inl (hw_pos s hs0.le x hx).ne').div_const _
      have hw_cd : ContDiff ℝ 1 (w s) :=
        ((contDiff_const.mul hψ_cd).exp.of_le (by simp)).mul (hus_c2.of_le (by simp))
      have hv_hasGrad : ∀ x ∈ closure (Ω : Set _),
          HasGradientAt v (((p s / 2) * (w s x) ^ (p s / 2 - 1)) • gradient (w s) x) x :=
        fun x hx ↦ by
          have hw_at := (hw_cd.differentiable one_ne_zero x).hasGradientAt
          have hd := (Real.hasDerivAt_rpow_const (p := p s / 2)
            (Or.inl (hw_pos s hs0.le x hx).ne')).comp_hasFDerivAt x
            (hasGradientAt_iff_hasFDerivAt.mp hw_at)
          rw [hasGradientAt_iff_hasFDerivAt, map_smul]
          exact hd
      have hvn_hasGrad : ∀ x ∈ closure (Ω : Set _),
          HasGradientAt vn ((Real.sqrt (I s))⁻¹ • gradient v x) x := fun x hx ↦ by
        have h1 := ((hasGradientAt_iff_hasFDerivAt.mp (hv_hasGrad x hx)).const_mul
          (Real.sqrt (I s))⁻¹)
        have hfun : (fun z ↦ (Real.sqrt (I s))⁻¹ * v z) = vn :=
          funext fun z ↦ by dsimp only [vn]; rw [div_eq_inv_mul]
        rw [hfun] at h1
        rw [hasGradientAt_iff_hasFDerivAt, (hv_hasGrad x hx).gradient, map_smul]
        exact h1
      have hvn_diff : DifferentiableOn ℝ vn (Ω : Set _) := fun x hx ↦
        (hvn_hasGrad x (subset_closure hx)).differentiableAt.differentiableWithinAt
      have hvn_grad_cont : ContinuousOn (gradient vn) (closure (Ω : Set _)) := by
        have hgw : Continuous (gradient (w s)) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
            (hw_cd.continuous_fderiv one_ne_zero)
        have hgv_c : ContinuousOn (gradient v) (closure (Ω : Set _)) :=
          ((continuousOn_const.mul (hws_cont.rpow_const fun x hx ↦
            Or.inl (hw_pos s hs0.le x hx).ne')).smul hgw.continuousOn).congr fun x hx ↦
              (hv_hasGrad x hx).gradient
        exact (hgv_c.const_smul (Real.sqrt (I s))⁻¹).congr fun x hx ↦ (hvn_hasGrad x hx).gradient
      have hvn_pos : ∀ x ∈ closure (Ω : Set _), 0 < vn x := fun x hx ↦
        div_pos (Real.rpow_pos_of_pos (hw_pos s hs0.le x hx) _) (Real.sqrt_pos.mpr hIs_pos)
      have hvn_norm : ∫ x in (Ω : Set _), (vn x) ^ 2 = 1 := by
        have h1 : ∀ x ∈ (Ω : Set _), (vn x) ^ 2 = (I s)⁻¹ * (v x) ^ 2 := fun x _ ↦ by
          dsimp only [vn]; rw [div_pow, Real.sq_sqrt hIs_pos.le, div_eq_inv_mul]
        rw [setIntegral_congr_fun Ω.isOpen.measurableSet h1, integral_const_mul, hint_v2,
          inv_mul_cancel₀ hIs_pos.ne']
      have hvn_grad_int : ∫ x in (Ω : Set _), ‖gradient vn x‖ ^ 2 =
          (I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2 := by
        have h1 : ∀ x ∈ (Ω : Set _), ‖gradient vn x‖ ^ 2 = (I s)⁻¹ * ‖gradient v x‖ ^ 2 :=
          fun x hx ↦ by
            rw [(hvn_hasGrad x (subset_closure hx)).gradient, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hIs_pos)), mul_pow, inv_pow,
              Real.sq_sqrt hIs_pos.le]
        rw [setIntegral_congr_fun Ω.isOpen.measurableSet h1, integral_const_mul]
      have hvn_ent : ∫ x in (Ω : Set _), (vn x) ^ 2 * Real.log ((vn x) ^ 2) =
          (p s / I s) * (∫ x in (Ω : Set _), (w s x) ^ (p s) * Real.log (w s x)) -
            Real.log (I s) := by
        have hpt : ∀ x ∈ (Ω : Set _), (vn x) ^ 2 * Real.log ((vn x) ^ 2) =
            (p s / I s) * ((w s x) ^ (p s) * Real.log (w s x)) -
              (Real.log (I s) / I s) * (w s x) ^ (p s) := fun x hx ↦ by
          have hxcl := subset_closure hx
          have hwx := hw_pos s hs0.le x hxcl
          have hvn2 : (vn x) ^ 2 = (w s x) ^ (p s) / I s := by
            dsimp only [vn]; rw [div_pow, Real.sq_sqrt hIs_pos.le, hv_sq x hxcl]
          rw [hvn2, Real.log_div (Real.rpow_pos_of_pos hwx _).ne' hIs_pos.ne',
            Real.log_rpow hwx]; ring
        rw [setIntegral_congr_fun Ω.isOpen.measurableSet hpt,
          integral_sub (h1_int.const_mul _) (hF_int.const_mul _),
          integral_const_mul, integral_const_mul]
        change (p s / I s) * _ - (Real.log (I s) / I s) * I s = _
        rw [div_mul_cancel₀ _ hIs_pos.ne']
      let p' : ℝ := (p s) ^ 3 / (8 * T)
      have hp'_pos : 0 < p' := by positivity
      let ε : ℝ := 2 * (p s - 1) / p'
      have hε_pos : 0 < ε := div_pos (by linarith) hp'_pos
      have hLS_vn := hLS hvn_cont hvn_diff hvn_grad_cont hvn_pos hvn_norm hε_pos
      rw [hvn_ent, hvn_grad_int] at hLS_vn
      have hε_ge : 8 * T / (p s) ^ 2 ≤ ε := by
        dsimp only [ε, p']
        rw [div_le_div_iff₀ (by positivity) hp'_pos]
        have : p s ≤ 2 * (p s - 1) := by linarith
        have h1 : 8 * T * ((p s) ^ 3 / (8 * T)) = (p s) ^ 3 := by field_simp [hT_pos.ne']
        nlinarith [sq_pos_of_pos hps_pos]
      have hlog_ε : Real.log (C_LS / ε) ≤ K_T + 2 * Real.log (p s) := by
        have hdiv : C_LS / ε ≤ (C_LS / (8 * T)) * (p s) ^ 2 := by
          calc C_LS / ε ≤ C_LS / (8 * T / (p s) ^ 2) :=
                div_le_div_of_nonneg_left hCLS_pos.le (by positivity) hε_ge
            _ = (C_LS / (8 * T)) * (p s) ^ 2 := by field_simp [hT_pos.ne', hps_pos.ne']
        calc Real.log (C_LS / ε)
            ≤ Real.log ((C_LS / (8 * T)) * (p s) ^ 2) :=
              Real.log_le_log (div_pos hCLS_pos hε_pos) hdiv
          _ = K_T + 2 * Real.log (p s) := by
              rw [Real.log_mul (div_pos hCLS_pos (by positivity)).ne' (sq_pos_of_pos hps_pos).ne',
                Real.log_pow]; push_cast; rfl
      have hcoeff1 : 2 * (p s - 1) / (p s) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hps_pos)]; nlinarith [sq_nonneg (p s - 1)]
      -- Combine the two terms of `dL`.
      have hdL_eq : -p' / (p s) ^ 2 * Real.log (I s) +
            (1 / p s) * ((∫ x in (Ω : Set _), F' s x) / I s) =
          (p' / (p s) ^ 2) * ((p s / I s) *
              (∫ x in (Ω : Set _), (w s x) ^ (p s) * Real.log (w s x)) - Real.log (I s)) +
            (I s)⁻¹ * ∫ x in (Ω : Set _), Laplacian.laplacian (u s) x *
              (Real.exp (α * ψ x) * (w s x) ^ (p s - 1)) := by
        rw [hF'_int_eq]; dsimp only [p']; field_simp [hps_pos.ne', hIs_pos.ne', hT_pos.ne']; ring
      have hcancel : (p' / (p s) ^ 2) * ε = 2 * (p s - 1) / (p s) ^ 2 := by
        dsimp only [ε]; field_simp [hps_pos.ne', hp'_pos.ne']
      have hibp_div : (I s)⁻¹ * ∫ x in (Ω : Set _), Laplacian.laplacian (u s) x *
            (Real.exp (α * ψ x) * (w s x) ^ (p s - 1)) ≤
          -(2 * (p s - 1) / (p s) ^ 2) * ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
            p s * α ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hibp (inv_nonneg.mpr hIs_pos.le)
        rw [hint_v2] at hmul
        have hrhs : (I s)⁻¹ * (-(2 * (p s - 1) / (p s) ^ 2) *
              (∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) + p s * α ^ 2 * I s) =
            -(2 * (p s - 1) / (p s) ^ 2) * ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
              p s * α ^ 2 := by
          field_simp [hIs_pos.ne']
        exact hmul.trans_eq hrhs
      have hLS_mul := mul_le_mul_of_nonneg_left hLS_vn (show 0 ≤ p' / (p s) ^ 2 by positivity)
      have hlog_mul := mul_le_mul_of_nonneg_left hlog_ε
        (show 0 ≤ (p' / (p s) ^ 2) * ((n : ℝ) / 2) by positivity)
      change (-p' / (p s) ^ 2 * Real.log (I s) +
          (1 / p s) * ((∫ x in (Ω : Set _), F' s x) / I s)) -
        (1 + (n : ℝ) / 2 * (p' / (p s) ^ 2) * (K_T + 2 * Real.log (p s)) + p s * α ^ 2) ≤ 0
      rw [hdL_eq, sub_nonpos]
      have hstep1 : (p' / (p s) ^ 2) *
            (ε * ((I s)⁻¹ * (∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) + 1) +
            (n : ℝ) / 2 * Real.log (C_LS / ε)) =
          (2 * (p s - 1) / (p s) ^ 2) * ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
            (2 * (p s - 1) / (p s) ^ 2) +
            (p' / (p s) ^ 2) * ((n : ℝ) / 2) * Real.log (C_LS / ε) := by
        linear_combination (((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) + 1) * hcancel
      have hLS_step : (p' / (p s) ^ 2) * ((p s / I s) *
            (∫ x in (Ω : Set _), (w s x) ^ (p s) * Real.log (w s x)) - Real.log (I s)) ≤
          (2 * (p s - 1) / (p s) ^ 2) * ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
            (2 * (p s - 1) / (p s) ^ 2) +
            (p' / (p s) ^ 2) * ((n : ℝ) / 2) * Real.log (C_LS / ε) := hLS_mul.trans_eq hstep1
      have hsum_le := add_le_add hLS_step hibp_div
      refine hsum_le.trans ?_
      have hsimp : (2 * (p s - 1) / (p s) ^ 2) *
            ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
            (2 * (p s - 1) / (p s) ^ 2) +
            (p' / (p s) ^ 2) * ((n : ℝ) / 2) * Real.log (C_LS / ε) +
            (-(2 * (p s - 1) / (p s) ^ 2) *
                ((I s)⁻¹ * ∫ x in (Ω : Set _), ‖gradient v x‖ ^ 2) +
              p s * α ^ 2) =
          (2 * (p s - 1) / (p s) ^ 2) +
            (p' / (p s) ^ 2) * ((n : ℝ) / 2) * Real.log (C_LS / ε) + p s * α ^ 2 := by ring
      rw [hsimp]
      have hlog_comm : (p' / (p s) ^ 2) * ((n : ℝ) / 2) * (K_T + 2 * Real.log (p s)) =
          (n : ℝ) / 2 * (p' / (p s) ^ 2) * (K_T + 2 * Real.log (p s)) := by ring
      rw [← hlog_comm]
      exact add_le_add (add_le_add hcoeff1 hlog_mul) le_rfl
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁) hLH_contOn
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        obtain ⟨d, hd, _⟩ := hderiv_nonpos s hs
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hle⟩ := hderiv_nonpos s hs
        rw [hd.deriv]; exact hle)
    exact hanti ⟨le_rfl, hs₁0.le⟩ ⟨hs₁0.le, le_rfl⟩ hs₁0.le
  exact hLH_le

private lemma davies_limit_of_mono {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {C_LS T α : ℝ} (hCLS_pos : 0 < C_LS) (hT_pos : 0 < T) (hT_le : T ≤ 1 / 2)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_pos : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), 0 < w s x)
    (hw_cont_s : ∀ s ∈ Ico 0 T, ContinuousOn (w s) (closure (Ω : Set _)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure (Ω : Set _))
    (hw_cont_tx : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w q.1 q.2) (T, x₀))
    (hI0_pos : 0 < ∫ z in (Ω : Set _), (w 0 z) ^ 2)
    (hLH_le :
      let p : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (1 - s / T)
      let I : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _), (w s x) ^ (p s)
      let L : ℝ → ℝ := fun s ↦ (1 / p s) * Real.log (I s)
      let K_T : ℝ := Real.log (C_LS / (8 * T))
      let H : ℝ → ℝ := fun s ↦ s - (n : ℝ) / 2 * (K_T / p s + 2 * (Real.log (p s) + 1) / p s) -
        4 * T * α ^ 2 * Real.sqrt (1 - s / T)
      ∀ s₁ ∈ Ioo 0 T, L s₁ - H s₁ ≤ L 0 - H 0) :
    w T x₀ ≤ Real.exp (1 / 2 + (n : ℝ) / 2 * (Real.log 2 + 1)) * (C_LS / 8) ^ ((n : ℝ) / 4) *
      T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
      Real.sqrt (∫ z in (Ω : Set _), (w 0 z) ^ 2) := by
  let p : ℝ → ℝ := fun s ↦ 2 / Real.sqrt (1 - s / T)
  let I : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _), (w s x) ^ (p s)
  let L : ℝ → ℝ := fun s ↦ (1 / p s) * Real.log (I s)
  let K_T : ℝ := Real.log (C_LS / (8 * T))
  let H : ℝ → ℝ := fun s ↦ s - (n : ℝ) / 2 * (K_T / p s + 2 * (Real.log (p s) + 1) / p s) -
    4 * T * α ^ 2 * Real.sqrt (1 - s / T)
  have hp_ge2 : ∀ s ∈ Ico 0 T, 2 ≤ p s := fun s ⟨hs0, hsT⟩ ↦ by
    dsimp only [p]
    have h1 : 0 < 1 - s / T := sub_pos.mpr ((div_lt_one hT_pos).mpr hsT)
    have h2 : Real.sqrt (1 - s / T) ≤ 1 :=
      Real.sqrt_le_one.mpr (sub_le_self 1 (div_nonneg hs0 hT_pos.le))
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h1)]; linarith
  have hp_pos : ∀ s ∈ Ico 0 T, 0 < p s := fun s hs ↦ lt_of_lt_of_le two_pos (hp_ge2 s hs)
  have hRHS_val : L 0 - H 0 + T ≤
      Real.log (Real.sqrt (∫ z in (Ω : Set _), (w 0 z) ^ 2)) +
        (1 / 2 + (n : ℝ) / 2 * (Real.log 2 + 1)) + (n : ℝ) / 4 * Real.log (C_LS / 8) +
        (-(n : ℝ) / 4) * Real.log T + 4 * T * α ^ 2 := by
    have hp0 : p 0 = 2 := by simp [p]
    have hI0_eq : I 0 = ∫ z in (Ω : Set _), (w 0 z) ^ 2 := by
      dsimp only [I]; rw [hp0]
      exact setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ Real.rpow_two _
    have hL0 : L 0 = Real.log (Real.sqrt (∫ z in (Ω : Set _), (w 0 z) ^ 2)) := by
      dsimp only [L]; rw [hp0, hI0_eq, Real.log_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
    have hH0 : H 0 = -(n : ℝ) / 2 * (K_T / 2 + (Real.log 2 + 1)) - 4 * T * α ^ 2 := by
      dsimp only [H]; rw [hp0]; simp; ring
    have hKT : K_T = Real.log (C_LS / 8) - Real.log T := by
      dsimp only [K_T]
      rw [show C_LS / (8 * T) = (C_LS / 8) / T by ring,
        Real.log_div (div_pos hCLS_pos (by norm_num)).ne' hT_pos.ne']
    rw [hL0, hH0, hKT]; linarith
  have hwT_pos : 0 < w T x₀ := hw_pos T hT_pos.le x₀ hx₀
  have hlog_le : ∀ lam : ℝ, 0 < lam → lam < w T x₀ → Real.log lam ≤ L 0 - H 0 + T := by
    intro lam hlam_pos hlam_lt
    have hnhd : {q : ℝ × EuclideanSpace ℝ (Fin n) | lam < w q.1 q.2} ∈ 𝓝 (T, x₀) :=
      hw_cont_tx.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlam_lt)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhd
    obtain ⟨U_t, hUt, U_x, hUx, hsub⟩ := hnhd
    obtain ⟨δ₁, hδ₁_pos, hball_t⟩ := Metric.mem_nhds_iff.mp hUt
    obtain ⟨V_x, hVx_sub, hVx_open, hx₀_Vx⟩ := mem_nhds_iff.mp hUx
    let U : Set (EuclideanSpace ℝ (Fin n)) := V_x ∩ (Ω : Set _)
    have hU_open : IsOpen U := hVx_open.inter Ω.isOpen
    have hU_sub : U ⊆ (Ω : Set _) := Set.inter_subset_right
    have hU_ne_top : volume U ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hU_sub) hΩ.isBounded.measure_lt_top).ne
    have hU_ne : U.Nonempty := mem_closure_iff.mp hx₀ V_x hVx_open hx₀_Vx
    have hU_vol : 0 < volume.real U :=
      ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_ne_top
    have h_ev : ∀ᶠ s₁ in 𝓝[<] T,
        (1 / p s₁) * Real.log (volume.real U) + Real.log lam ≤
          L 0 - H 0 + s₁ - (n : ℝ) / 2 * (K_T / p s₁) := by
      have hmem : Ioo (max 0 (T - δ₁)) T ∈ 𝓝[<] T :=
        Ioo_mem_nhdsLT (max_lt hT_pos (by linarith))
      filter_upwards [hmem] with s₁ ⟨hs₁_gt, hs₁_lt⟩
      have hs₁_pos : 0 < s₁ := lt_of_le_of_lt (le_max_left _ _) hs₁_gt
      have hs₁_dist : dist s₁ T < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [le_max_right (0 : ℝ) (T - δ₁)]
      have hps₁_ge2 : 2 ≤ p s₁ := hp_ge2 s₁ ⟨hs₁_pos.le, hs₁_lt⟩
      have hps₁_pos : 0 < p s₁ := hp_pos s₁ ⟨hs₁_pos.le, hs₁_lt⟩
      have hI_ge : volume.real U * lam ^ (p s₁) ≤ I s₁ := by
        have hconst : ∫ _ in U, lam ^ (p s₁) = volume.real U * lam ^ (p s₁) := by
          simp [Measure.real]
        have hws_cont : ContinuousOn (fun x ↦ (w s₁ x) ^ (p s₁)) (closure (Ω : Set _)) :=
          (hw_cont_s s₁ ⟨hs₁_pos.le, hs₁_lt⟩).rpow_const
            fun x hx ↦ Or.inl (hw_pos s₁ hs₁_pos.le x hx).ne'
        have hws_int : IntegrableOn (fun x ↦ (w s₁ x) ^ (p s₁)) (Ω : Set _) :=
          (hws_cont.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
        have hstep1 : ∫ _ in U, lam ^ (p s₁) ≤ ∫ x in U, (w s₁ x) ^ (p s₁) := by
          refine setIntegral_mono_on (integrableOn_const hU_ne_top)
            (hws_int.mono_set hU_sub) hU_open.measurableSet fun x hx ↦ ?_
          have hlt : lam < w s₁ x :=
            hsub (Set.mk_mem_prod (hball_t (Metric.mem_ball.mpr hs₁_dist)) (hVx_sub hx.1))
          exact Real.rpow_le_rpow hlam_pos.le hlt.le hps₁_pos.le
        have hstep2 : ∫ x in U, (w s₁ x) ^ (p s₁) ≤ I s₁ :=
          setIntegral_mono_set hws_int
            (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
              Real.rpow_nonneg (hw_pos s₁ hs₁_pos.le x (subset_closure hx)).le _)
            hU_sub.eventuallySubset
        exact hconst.symm.le.trans (hstep1.trans hstep2)
      have hL_ge : (1 / p s₁) * Real.log (volume.real U) + Real.log lam ≤ L s₁ := by
        have hlog := Real.log_le_log (mul_pos hU_vol (Real.rpow_pos_of_pos hlam_pos _)) hI_ge
        rw [Real.log_mul hU_vol.ne' (Real.rpow_pos_of_pos hlam_pos _).ne',
          Real.log_rpow hlam_pos] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / p s₁ by positivity)
        dsimp only [L]
        calc (1 / p s₁) * Real.log (volume.real U) + Real.log lam
            = 1 / p s₁ * (Real.log (volume.real U) + p s₁ * Real.log lam) := by
              field_simp [hps₁_pos.ne']
          _ ≤ 1 / p s₁ * Real.log (I s₁) := hmul
      have hH_le : H s₁ ≤ s₁ - (n : ℝ) / 2 * (K_T / p s₁) := by
        dsimp only [H]
        have hlogp_nn : 0 ≤ Real.log (p s₁) := Real.log_nonneg (by linarith)
        have hterm1 : 0 ≤ 2 * (Real.log (p s₁) + 1) / p s₁ := by positivity
        have hterm2 : 0 ≤ 4 * T * α ^ 2 * Real.sqrt (1 - s₁ / T) := by positivity
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
        nlinarith
      have hmono : L s₁ - H s₁ ≤ L 0 - H 0 := hLH_le s₁ ⟨hs₁_pos, hs₁_lt⟩
      linarith
    have hinvp_tendsto : Tendsto (fun s₁ ↦ 1 / p s₁) (𝓝[<] T) (𝓝 0) := by
      have heq : (fun s₁ ↦ 1 / p s₁) = fun s₁ ↦ (1 / 2) * Real.sqrt (1 - s₁ / T) :=
        funext fun s₁ ↦ by dsimp only [p]; rw [one_div_div]; ring
      rw [heq]
      have h1 : Tendsto (fun s₁ ↦ (1 / 2) * Real.sqrt (1 - s₁ / T)) (𝓝[<] T)
          (𝓝 ((1 / 2) * Real.sqrt (1 - T / T))) :=
        ((continuous_const.mul
          ((continuous_const.sub (continuous_id.div_const T)).sqrt)).continuousAt
            (x := T)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio T))
      simpa [div_self hT_pos.ne'] using h1
    have ht_lhs : Tendsto (fun s₁ ↦ (1 / p s₁) * Real.log (volume.real U) + Real.log lam)
        (𝓝[<] T) (𝓝 (Real.log lam)) := by
      simpa using (hinvp_tendsto.mul_const (Real.log (volume.real U))).add_const (Real.log lam)
    have ht_rhs : Tendsto (fun s₁ ↦ L 0 - H 0 + s₁ - (n : ℝ) / 2 * (K_T / p s₁))
        (𝓝[<] T) (𝓝 (L 0 - H 0 + T)) := by
      have h1 : Tendsto (fun s₁ ↦ K_T / p s₁) (𝓝[<] T) (𝓝 0) := by
        simpa [div_eq_mul_inv, one_div] using hinvp_tendsto.const_mul K_T
      have h2 := (((tendsto_const_nhds (x := L 0 - H 0)).add
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).sub (h1.const_mul ((n : ℝ) / 2)))
      simpa using h2
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs h_ev
  have hlog_wT : Real.log (w T x₀) ≤ L 0 - H 0 + T := by
    by_contra hlt
    push Not at hlt
    have hlt_exp : Real.exp (L 0 - H 0 + T) < w T x₀ := by
      rw [← Real.exp_log hwT_pos]; exact Real.exp_lt_exp.mpr hlt
    let lam : ℝ := (Real.exp (L 0 - H 0 + T) + w T x₀) / 2
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt : lam < w T x₀ := by dsimp only [lam]; linarith
    have hlam_gt : Real.exp (L 0 - H 0 + T) < lam := by dsimp only [lam]; linarith
    have h1 := hlog_le lam hlam_pos hlam_lt
    have h2 : L 0 - H 0 + T < Real.log lam := by
      rw [← Real.log_exp (L 0 - H 0 + T)]; exact Real.log_lt_log (Real.exp_pos _) hlam_gt
    linarith
  have hexp_le : w T x₀ ≤ Real.exp (Real.log (Real.sqrt (∫ z in (Ω : Set _), (w 0 z) ^ 2)) +
      (1 / 2 + (n : ℝ) / 2 * (Real.log 2 + 1)) + (n : ℝ) / 4 * Real.log (C_LS / 8) +
      (-(n : ℝ) / 4) * Real.log T + 4 * T * α ^ 2) := by
    rw [← Real.exp_log hwT_pos]; exact Real.exp_le_exp.mpr (hlog_wT.trans hRHS_val)
  refine hexp_le.trans_eq ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    Real.exp_log (Real.sqrt_pos.mpr hI0_pos),
    Real.rpow_def_of_pos (div_pos hCLS_pos (by norm_num)), Real.rpow_def_of_pos hT_pos,
    mul_comm (Real.log (C_LS / 8)), mul_comm (Real.log T)]
  ring

private lemma davies_hypercontractive_positive (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    {C_LS : ℝ} (hCLS_pos : 0 < C_LS)
    (hLS : ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn v (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      DifferentiableOn ℝ v (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ContinuousOn (gradient v) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < v x) →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 = 1 →
      ∀ {ε : ℝ}, 0 < ε →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (v x) ^ 2 * Real.log ((v x) ^ 2) ≤
          ε * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient v x‖ ^ 2) + 1) +
            (n : ℝ) / 2 * Real.log (C_LS / ε))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_grad : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ψ x‖ ≤ 1)
    (α : ℝ) {T : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ 1 / 2)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {η : ℝ} (hη_pos : 0 < η)
    (hη : ∀ᵐ y ∂(volume.restrict (Ω : Set _)), η ≤ h y)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure (Ω : Set _)) :
    Real.exp (α * ψ x₀) * neumannHeatSemigroup S h (T + δ₀) x₀ ≤
      Real.exp (1 / 2 + (n : ℝ) / 2 * (Real.log 2 + 1)) * (C_LS / 8) ^ ((n : ℝ) / 4) *
        T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
        Real.sqrt (∫ z in (Ω : Set _),
          (Real.exp (α * ψ z) * neumannHeatSemigroup S h δ₀ z) ^ 2) := by
  let w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ Real.exp (α * ψ x) * neumannHeatSemigroup S h (s + δ₀) x
  have hw_pos : ∀ s ≥ 0, ∀ x ∈ closure (Ω : Set _), 0 < w s x := fun s hs x hx ↦
    mul_pos (Real.exp_pos _) (lt_of_lt_of_le hη_pos
      (neumannHeatSemigroup_ge_of_ae_ge S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hη
        (by linarith) hx))
  have hw_cont_s : ∀ s ∈ Ico 0 T, ContinuousOn (w s) (closure (Ω : Set _)) := fun s hs ↦ by
    have hsδ : 0 < s + δ₀ := by linarith [hs.1]
    exact (((contDiff_const (c := α)).mul hψ_cd).exp.continuous.mul
      (contDiff_neumannHeatSemigroup_space S h hsδ).continuous).continuousOn
  have hw_cont_tx : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w q.1 q.2) (T, x₀) := by
    have hu_c : ContinuousAt
        (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ neumannHeatSemigroup S h (q.1 + δ₀) q.2)
        (T, x₀) := by
      have h1 := (contDiffAt_neumannHeatSemigroup_uncurry S h (t₀ := T + δ₀)
        (by linarith) x₀).continuousAt
      have hshift : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.2, q.1 + δ₀))
          (T, x₀) := continuousAt_snd.prodMk (continuousAt_fst.add continuousAt_const)
      exact ContinuousAt.comp
        (g := fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ neumannHeatSemigroup S h z.2 z.1)
        (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.2, q.1 + δ₀)) h1 hshift
    exact (((contDiff_const (c := α)).mul hψ_cd).exp.continuous.continuousAt.comp
      continuousAt_snd).mul hu_c
  have hI0_pos : 0 < ∫ z in (Ω : Set _), (w 0 z) ^ 2 := by
    obtain ⟨m_e, _, hm_e⟩ := hΩ.isBounded.isCompact_closure.exists_isMinOn
      (hΩ.nonempty.mono subset_closure)
      (((contDiff_const (c := α)).mul hψ_cd).exp.continuous.continuousOn)
    have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ.nonempty).ne'
        hΩ.isBounded.measure_lt_top.ne
    have hlb : 0 < Real.exp (α * ψ m_e) * η := mul_pos (Real.exp_pos _) hη_pos
    have hw0_int : IntegrableOn (fun z ↦ (w 0 z) ^ 2) (Ω : Set _) :=
      (((hw_cont_s 0 ⟨le_rfl, hT_pos⟩).pow 2).integrableOn_compact
        hΩ.isBounded.isCompact_closure).mono_set subset_closure
    have hle : volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
          (Real.exp (α * ψ m_e) * η) ^ 2 ≤ ∫ z in (Ω : Set _), (w 0 z) ^ 2 := by
      have hc : ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (Real.exp (α * ψ m_e) * η) ^ 2 =
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (Real.exp (α * ψ m_e) * η) ^ 2 := by
        simp [Measure.real]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const hΩ.isBounded.measure_lt_top.ne) hw0_int
        Ω.isOpen.measurableSet fun z hz ↦ ?_
      have hge : Real.exp (α * ψ m_e) * η ≤ w 0 z :=
        mul_le_mul (hm_e (subset_closure hz))
          (neumannHeatSemigroup_ge_of_ae_ge S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hη
            (by linarith) (subset_closure hz)) hη_pos.le (Real.exp_pos _).le
      exact pow_le_pow_left₀ hlb.le hge 2
    exact lt_of_lt_of_le (mul_pos hvol_pos (sq_pos_of_pos hlb)) hle
  have hmono := davies_hypercontractive_mono S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hCLS_pos hLS
    hψ_cd hψ_grad α hT_pos hδ₀ hη_pos hη
  simpa only [w, zero_add] using davies_limit_of_mono hΩ hCLS_pos hT_pos hT_le hw_pos hw_cont_s hx₀
    hw_cont_tx hI0_pos hmono

/-- **Davies `L² → L^∞` exponential-weight ultracontractivity bound.**
For every smooth `ψ` with `‖∇ψ‖ ≤ 1` on `Ω`, every `α ∈ ℝ`, every `0 < T ≤ 1/2`, and every
continuous nonnegative `f` on `closure Ω`,
`e^{α ψ(x)} ∫_Ω p(T, x, z) f(z) dz ≤ C_D T^{-n/4} e^{4 T α²} (∫_Ω e^{2 α ψ(z)} f(z)² dz)^{1/2}`. -/
theorem exists_davies_L2_to_Linf_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ ψ →
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient ψ x‖ ≤ 1) →
        ∀ (α : ℝ) {T : ℝ}, 0 < T → T ≤ 1 / 2 →
          ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
            ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
            (∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ f x) →
            ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
              Real.exp (α * ψ x) *
                  ∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), neumannHeatKernel S T x z * f z ≤
                C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
                  Real.sqrt (∫ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                    Real.exp (2 * α * ψ z) * (f z) ^ 2) := by
  obtain ⟨C_LS, hCLS_pos, hLS⟩ := logSobolev_smoothDomain hn hΩ.isSmoothBoundedDomain
  let C_D : ℝ := Real.exp (1 / 2 + (n : ℝ) / 2 * (Real.log 2 + 1)) * (C_LS / 8) ^ ((n : ℝ) / 4)
  refine ⟨C_D, by positivity,
    fun {ψ} hψ_cd hψ_grad α {T} hT_pos hT_le {f} hf_cont hf_nn x₀ hx₀ ↦ ?_⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  -- Step 1: Fixed `η > 0`, let `δ₀ → 0⁺` on `h_η := f + η`.
  have h_eta : ∀ η : ℝ, 0 < η →
      Real.exp (α * ψ x₀) * ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * (f z + η) ≤
        C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
          Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2) := by
    intro η hη
    have hfη_mem : MemLp (fun z ↦ f z + η) 2 μ := by
      obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
        (hf_cont.add continuousOn_const)
      exact MemLp.of_bound
        (((hf_cont.add continuousOn_const).mono subset_closure).aestronglyMeasurable
        Ω.isOpen.measurableSet) B
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hB z (subset_closure hz))
    let hη_lp : Lp ℝ 2 μ := hfη_mem.toLp (fun z ↦ f z + η)
    have hhη_ge : ∀ᵐ z ∂μ, η ≤ hη_lp z := by
      filter_upwards [MemLp.coeFn_toLp hfη_mem,
        ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
      rw [hz]; linarith [hf_nn z (subset_closure hzΩ)]
    have hδ_le : ∀ δ₀ > 0,
        Real.exp (α * ψ x₀) * neumannHeatSemigroup S hη_lp (T + δ₀) x₀ ≤
          C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
            Real.sqrt (∫ z in (Ω : Set _),
              (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2) := fun δ₀ hδ₀ ↦
      davies_hypercontractive_positive S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hCLS_pos hLS
        hψ_cd hψ_grad α hT_pos hT_le hδ₀ hη hhη_ge hx₀
    -- Send `δ₀ → 0⁺`: LHS tends to `e^{α ψ(x₀)} ∫_Ω p(T, x₀, z) (f z + η)`.
    have ht_lhs : Tendsto (fun δ₀ ↦ Real.exp (α * ψ x₀) * neumannHeatSemigroup S hη_lp (T + δ₀) x₀)
        (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (α * ψ x₀) *
          ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * (f z + η))) := by
      have h1 : Tendsto (fun δ₀ ↦ neumannHeatSemigroup S hη_lp (T + δ₀) x₀) (𝓝[>] (0 : ℝ))
          (𝓝 (neumannHeatSemigroup S hη_lp T x₀)) := by
        have hc : ContinuousAt (fun s ↦ neumannHeatSemigroup S hη_lp s x₀) (T + 0) := by
          rw [add_zero]
          exact (hasDerivAt_neumannHeatSemigroup S hη_lp hT_pos x₀).continuousAt
        have hcomp : ContinuousAt (fun δ₀ ↦ neumannHeatSemigroup S hη_lp (T + δ₀) x₀) 0 :=
          hc.comp (continuousAt_const.add continuousAt_id)
        simpa only [add_zero] using hcomp.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hval : neumannHeatSemigroup S hη_lp T x₀ =
          ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * (f z + η) := by
        rw [neumannHeatSemigroup_eq_integral S hη_lp hT_pos x₀]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hfη_mem] with z hz; rw [hz]
      rw [← hval]; exact h1.const_mul _
    -- RHS tends via `tendsto_neumannHeatOpL2_zero` and boundedness of `e^{α ψ}` on `closure Ω`.
    obtain ⟨M_e, hMe⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
      ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn)
    have hMe_nn : 0 ≤ M_e := le_trans (norm_nonneg _) (hMe x₀ hx₀)
    have ht_int : Tendsto (fun δ₀ ↦ ∫ z in (Ω : Set _),
          (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2)) := by
      have ht_op : Tendsto (fun δ₀ ↦ ‖neumannHeatOpL2 S δ₀ hη_lp - hη_lp‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 := (tendsto_neumannHeatOpL2_zero S hη_lp).mono_left
          (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h0)
      have ht_sq : Tendsto (fun δ₀ ↦
          ∫ z in (Ω : Set _), (neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h_ev : (fun δ₀ ↦ ∫ z in (Ω : Set _),
              (neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) ^ 2) =ᶠ[𝓝[>] (0 : ℝ)]
            fun δ₀ ↦ ‖neumannHeatOpL2 S δ₀ hη_lp - hη_lp‖ ^ 2 := by
          filter_upwards [self_mem_nhdsWithin] with δ₀ hδ₀
          have hae : (fun z ↦ neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) =ᵐ[μ]
              (neumannHeatOpL2 S δ₀ hη_lp - hη_lp : Lp ℝ 2 μ) := by
            filter_upwards [neumannHeatOpL2_ae_eq_semigroup S hη_lp hδ₀,
              MemLp.coeFn_toLp hfη_mem, Lp.coeFn_sub (neumannHeatOpL2 S δ₀ hη_lp) hη_lp]
              with z h1 h2 h3
            rw [h3, Pi.sub_apply, h1, h2]
          have hsq : ∫ z in (Ω : Set _), ((neumannHeatOpL2 S δ₀ hη_lp - hη_lp : Lp ℝ 2 μ) z) ^ 2 =
              ‖neumannHeatOpL2 S δ₀ hη_lp - hη_lp‖ ^ 2 := by
            have := L2.inner_def (𝕜 := ℝ) (neumannHeatOpL2 S δ₀ hη_lp - hη_lp)
              (neumannHeatOpL2 S δ₀ hη_lp - hη_lp)
            rw [real_inner_self_eq_norm_sq] at this
            rw [this]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [← hsq]
          exact integral_congr_ae (hae.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
        refine (Tendsto.congr' h_ev.symm ?_)
        simpa using ht_op.pow 2
      -- Compare `‖e^{α ψ} u(δ₀)‖_{L²}` and `‖e^{α ψ} (f + η)‖_{L²}` via triangle inequality.
      have ht_sqrt_diff : Tendsto (fun δ₀ ↦
          |Real.sqrt (∫ z in (Ω : Set _),
              (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2) -
            Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2)|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa using (ht_sq.sqrt).const_mul M_e)
        filter_upwards [self_mem_nhdsWithin] with δ₀ hδ₀
        let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
          Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z
        let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.exp (α * ψ z) * (f z + η)
        have hg₁_mem : MemLp g₁ 2 μ := by
          obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
            (((contDiff_const.mul hψ_cd).exp.continuous.mul
              (contDiff_neumannHeatSemigroup_space S hη_lp hδ₀).continuous).continuousOn)
          exact MemLp.of_bound
            (((contDiff_const.mul hψ_cd).exp.continuous.mul
              (contDiff_neumannHeatSemigroup_space S hη_lp hδ₀).continuous).aestronglyMeasurable)
            B ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hB z (subset_closure hz))
        have hg₂_mem : MemLp g₂ 2 μ := by
          obtain ⟨B, hB⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
            ((contDiff_const.mul hψ_cd).exp.continuous.continuousOn.mul
              (hf_cont.add continuousOn_const))
          exact MemLp.of_bound
            ((((contDiff_const.mul hψ_cd).exp.continuous.continuousOn.mul
              (hf_cont.add continuousOn_const)).mono subset_closure).aestronglyMeasurable
              Ω.isOpen.measurableSet) B
            ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hB z (subset_closure hz))
        have hnorm_lp : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : MemLp g 2 μ),
            ‖hg.toLp g‖ = Real.sqrt (∫ z in (Ω : Set _), (g z) ^ 2) := fun g hg ↦ by
          have hsq : ‖hg.toLp g‖ ^ 2 = ∫ z in (Ω : Set _), (g z) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp hg] with z hz
            rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        have htri : |Real.sqrt (∫ z in (Ω : Set _), (g₁ z) ^ 2) -
              Real.sqrt (∫ z in (Ω : Set _), (g₂ z) ^ 2)| ≤
            Real.sqrt (∫ z in (Ω : Set _), (g₁ z - g₂ z) ^ 2) := by
          rw [← hnorm_lp g₁ hg₁_mem, ← hnorm_lp g₂ hg₂_mem]
          refine (abs_norm_sub_norm_le (hg₁_mem.toLp g₁) (hg₂_mem.toLp g₂)).trans_eq ?_
          have hsub_eq : hg₁_mem.toLp g₁ - hg₂_mem.toLp g₂ =
              (hg₁_mem.sub hg₂_mem).toLp (g₁ - g₂) := by
            rw [Lp.ext_iff]
            filter_upwards [Lp.coeFn_sub (hg₁_mem.toLp g₁) (hg₂_mem.toLp g₂),
              MemLp.coeFn_toLp hg₁_mem, MemLp.coeFn_toLp hg₂_mem,
              MemLp.coeFn_toLp (hg₁_mem.sub hg₂_mem)] with z h1 h2 h3 h4
            rw [h1, h4, Pi.sub_apply, Pi.sub_apply, h2, h3]
          rw [hsub_eq, hnorm_lp (g₁ - g₂) (hg₁_mem.sub hg₂_mem)]; rfl
        have hg₂_eq : ∫ z in (Ω : Set _), (g₂ z) ^ 2 =
            ∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2 :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ by
            dsimp only [g₂]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        rw [← hg₂_eq]
        refine htri.trans ?_
        have hdiff_le : ∫ z in (Ω : Set _), (g₁ z - g₂ z) ^ 2 ≤
            M_e ^ 2 * ∫ z in (Ω : Set _), (neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) ^ 2 := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on
            (((hg₁_mem.sub hg₂_mem).integrable_sq))
            (((contDiff_neumannHeatSemigroup_space S hη_lp hδ₀).continuous.continuousOn.sub
              (hf_cont.add continuousOn_const)).pow 2 |>.integrableOn_compact
              hΩ.isBounded.isCompact_closure |>.mono_set subset_closure |>.const_mul _)
            Ω.isOpen.measurableSet fun z hz ↦ ?_
          dsimp only [g₁, g₂]
          rw [← mul_sub, mul_pow]
          have h1 : (Real.exp (α * ψ z)) ^ 2 ≤ M_e ^ 2 := by
            have := hMe z (subset_closure hz)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
            exact pow_le_pow_left₀ (Real.exp_pos _).le this 2
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        calc Real.sqrt (∫ z in (Ω : Set _), (g₁ z - g₂ z) ^ 2)
            ≤ Real.sqrt (M_e ^ 2 * ∫ z in (Ω : Set _),
                (neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) ^ 2) :=
              Real.sqrt_le_sqrt hdiff_le
          _ = M_e * Real.sqrt (∫ z in (Ω : Set _),
                (neumannHeatSemigroup S hη_lp δ₀ z - (f z + η)) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMe_nn]
      have ht_sqrt : Tendsto (fun δ₀ ↦ Real.sqrt (∫ z in (Ω : Set _),
            (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2))
          (𝓝[>] (0 : ℝ))
          (𝓝 (Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2))) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using ht_sqrt_diff)
      have hsq_eq := ht_sqrt.pow 2
      have h1 : ∀ δ₀, (Real.sqrt (∫ z in (Ω : Set _),
            (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2)) ^ 2 =
          ∫ z in (Ω : Set _),
            (Real.exp (α * ψ z) * neumannHeatSemigroup S hη_lp δ₀ z) ^ 2 := fun δ₀ ↦
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      have h2 : (Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2)) ^ 2 =
          ∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      simpa only [h1, h2] using hsq_eq
    have ht_rhs := (ht_int.sqrt).const_mul (C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2))
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
      (Filter.eventually_of_mem self_mem_nhdsWithin hδ_le)
  -- Step 2: Send `η → 0⁺`.
  have hp_int : IntegrableOn (fun z ↦ neumannHeatKernel S T x₀ z) (Ω : Set _) :=
    (((contDiff_neumannHeatKernel_uncurry_space S hT_pos).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hpf_int : IntegrableOn (fun z ↦ neumannHeatKernel S T x₀ z * f z) (Ω : Set _) :=
    ((((contDiff_neumannHeatKernel_uncurry_space S hT_pos).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.mul hf_cont).integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have he2_int : IntegrableOn (fun z ↦ Real.exp (2 * α * ψ z)) (Ω : Set _) :=
    (((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have he2f_int : IntegrableOn (fun z ↦ Real.exp (2 * α * ψ z) * f z) (Ω : Set _) :=
    ((((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul hf_cont).integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have he2f2_int : IntegrableOn (fun z ↦ Real.exp (2 * α * ψ z) * (f z) ^ 2) (Ω : Set _) :=
    ((((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul
      (hf_cont.pow 2)).integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have ht_lhs2 : Tendsto (fun η ↦ Real.exp (α * ψ x₀) *
        ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * (f z + η))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (α * ψ x₀) * ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * f z)) := by
    have heq : (fun η ↦ Real.exp (α * ψ x₀) *
          ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * (f z + η)) =
        fun η ↦ Real.exp (α * ψ x₀) *
          ((∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * f z) +
            η * ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z) := funext fun η ↦ by
      congr 1
      have h1 : (fun z ↦ neumannHeatKernel S T x₀ z * (f z + η)) =
          fun z ↦ neumannHeatKernel S T x₀ z * f z + η * neumannHeatKernel S T x₀ z :=
        funext fun z ↦ by ring
      rw [h1, integral_add hpf_int (hp_int.const_mul η), integral_const_mul]
    rw [heq]
    have hc : Continuous (fun η : ℝ ↦ Real.exp (α * ψ x₀) *
        ((∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z * f z) +
          η * ∫ z in (Ω : Set _), neumannHeatKernel S T x₀ z)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have ht_rhs2 : Tendsto (fun η ↦ C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
        Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
        Real.sqrt (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z) ^ 2))) := by
    have heq : ∀ η : ℝ, ∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z + η) ^ 2 =
        (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z) ^ 2) +
          2 * η * (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * f z) +
          η ^ 2 * (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z)) := fun η ↦ by
      have h1 : (fun z ↦ Real.exp (2 * α * ψ z) * (f z + η) ^ 2) =
          fun z ↦ (Real.exp (2 * α * ψ z) * (f z) ^ 2 +
            (2 * η) * (Real.exp (2 * α * ψ z) * f z)) +
            η ^ 2 * Real.exp (2 * α * ψ z) := funext fun z ↦ by ring
      have hadd1 : IntegrableOn (fun z ↦ Real.exp (2 * α * ψ z) * (f z) ^ 2 +
            (2 * η) * (Real.exp (2 * α * ψ z) * f z)) (Ω : Set _) :=
        (he2f2_int.add (he2f_int.const_mul (2 * η))).congr
          (ae_of_all _ fun _ ↦ Pi.add_apply _ _ _)
      rw [h1, integral_add hadd1 (he2_int.const_mul (η ^ 2)),
        integral_add he2f2_int (he2f_int.const_mul (2 * η)),
        integral_const_mul, integral_const_mul]
    simp_rw [heq]
    have hc : Continuous (fun η : ℝ ↦ C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
        Real.sqrt ((∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (f z) ^ 2) +
          2 * η * (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * f z) +
          η ^ 2 * (∫ z in (Ω : Set _), Real.exp (2 * α * ψ z)))) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto_of_tendsto ht_lhs2 ht_rhs2
    (Filter.eventually_of_mem self_mem_nhdsWithin h_eta)

end DaviesHypercontractivity

section GaussianKernelBound

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Small-time Gaussian upper bound for the Neumann heat kernel** (`0 < t ≤ 1`):
`p(t, x, y) ≤ C_G t^{-n/2} exp(-‖x - y‖² / (16 t))` for all `x, y ∈ closure Ω`. -/
theorem exists_neumannHeatKernel_gaussian_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C_G : ℝ, 0 < C_G ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
          neumannHeatKernel S t x y ≤
            C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (16 * t)) := by
  obtain ⟨C_D, hCD_pos, hDavies⟩ := exists_davies_L2_to_Linf_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  let C_G : ℝ := C_D ^ 2 * (2 : ℝ) ^ ((n : ℝ) / 2)
  refine ⟨C_G, by positivity, fun {t} ht ht1 x hx y hy ↦ ?_⟩
  let T : ℝ := t / 2
  have hT_pos : 0 < T := by positivity
  have hT_le : T ≤ 1 / 2 := by dsimp only [T]; linarith
  -- Weighted bound for any smooth `ψ` with `‖∇ψ‖ ≤ 1` and any `α : ℝ`.
  have h_psi : ∀ {ψ : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ ψ →
      (∀ z ∈ (Ω : Set _), ‖gradient ψ z‖ ≤ 1) → ∀ α : ℝ,
      neumannHeatKernel S t x y ≤
        C_G * t ^ (-(n : ℝ) / 2) * Real.exp (4 * t * α ^ 2 - α * (ψ x - ψ y)) := by
    intro ψ hψ_cd hψ_grad α
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ neumannHeatKernel S T z y
    have hq_cont : ContinuousOn q (closure (Ω : Set _)) :=
      ((contDiff_neumannHeatKernel_uncurry_space S hT_pos).continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hq_nn : ∀ z ∈ closure (Ω : Set _), 0 ≤ q z := fun z hz ↦
      neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hT_pos hz hy
    let J : ℝ := ∫ z in (Ω : Set _), Real.exp (2 * α * ψ z) * (q z) ^ 2
    have hJ_nn : 0 ≤ J := integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    -- Duality step: `√J ≤ e^{α ψ y} * C_D * T^{-n/4} * exp(4 T α²)`.
    have hsqrtJ : Real.sqrt J ≤
        Real.exp (α * ψ y) * C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) := by
      rcases eq_or_lt_of_le hJ_nn with hJ0 | hJ_pos
      · rw [← hJ0, Real.sqrt_zero]; positivity
      · have hdual := hDavies hψ_cd hψ_grad (-α) hT_pos hT_le
          (f := fun z ↦ Real.exp (2 * α * ψ z) * q z)
          (((contDiff_const.mul hψ_cd).exp.continuous.continuousOn).mul hq_cont)
          (fun z hz ↦ mul_nonneg (Real.exp_pos _).le (hq_nn z hz)) y hy
        have hlhs_eq : ∫ z in (Ω : Set _),
              neumannHeatKernel S T y z * (Real.exp (2 * α * ψ z) * q z) = J :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ by
            dsimp only [q]; rw [neumannHeatKernel_symm]; ring
        have hrhs_eq : ∫ z in (Ω : Set _),
              Real.exp (2 * (-α) * ψ z) * (Real.exp (2 * α * ψ z) * q z) ^ 2 = J :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ by
            rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
            have : 2 * (-α) * ψ z + (2 : ℕ) * (2 * α * ψ z) = 2 * α * ψ z := by push_cast; ring
            rw [this]
        rw [hlhs_eq, hrhs_eq, neg_sq] at hdual
        have hmul := mul_le_mul_of_nonneg_left hdual (Real.exp_pos (α * ψ y)).le
        have hexp_cancel : Real.exp (α * ψ y) * (Real.exp (-α * ψ y) * J) = J := by
          rw [← mul_assoc, ← Real.exp_add, show α * ψ y + -α * ψ y = 0 by ring, Real.exp_zero,
            one_mul]
        rw [hexp_cancel] at hmul
        have hsr_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ_pos
        have hsq_le : Real.sqrt J * Real.sqrt J ≤
            (Real.exp (α * ψ y) * C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2)) *
              Real.sqrt J := by
          calc Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ_nn
            _ ≤ Real.exp (α * ψ y) *
                (C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) * Real.sqrt J) := hmul
            _ = (Real.exp (α * ψ y) * C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2)) *
                Real.sqrt J := by ring
        exact le_of_mul_le_mul_right hsq_le hsr_pos
    -- Chapman–Kolmogorov step at `T + T = t`.
    have hck := hDavies hψ_cd hψ_grad α hT_pos hT_le hq_cont hq_nn x hx
    have hck_lhs : ∫ z in (Ω : Set _), neumannHeatKernel S T x z * q z =
        neumannHeatKernel S t x y := by
      have hsum : T + T = t := by dsimp only [T]; ring
      simpa only [q, hsum] using chapmanKolmogorov_neumannHeatKernel S hT_pos hT_pos x y
    rw [hck_lhs] at hck
    have hstep : Real.exp (α * ψ x) * neumannHeatKernel S t x y ≤
        C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
          (Real.exp (α * ψ y) * C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2)) :=
      hck.trans (mul_le_mul_of_nonneg_left hsqrtJ (by positivity))
    have hdiv := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-(α * ψ x))).le
    have hlhs_c : Real.exp (-(α * ψ x)) * (Real.exp (α * ψ x) * neumannHeatKernel S t x y) =
        neumannHeatKernel S t x y := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hlhs_c] at hdiv
    refine hdiv.trans_eq ?_
    have hT_pow : T ^ (-(n : ℝ) / 4) * T ^ (-(n : ℝ) / 4) =
        (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_add hT_pos]
      have he : -(n : ℝ) / 4 + -(n : ℝ) / 4 = -(n : ℝ) / 2 := by ring
      rw [he]
      dsimp only [T]
      rw [Real.div_rpow ht.le zero_le_two, div_eq_mul_inv,
        show (2 : ℝ) ^ (-(n : ℝ) / 2) = (2 : ℝ) ^ (-((n : ℝ) / 2)) by congr 1; ring,
        Real.rpow_neg zero_le_two, inv_inv, mul_comm]
    have hexp_comb : Real.exp (-(α * ψ x)) * Real.exp (4 * T * α ^ 2) *
          Real.exp (α * ψ y) * Real.exp (4 * T * α ^ 2) =
        Real.exp (4 * t * α ^ 2 - α * (ψ x - ψ y)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [T]; ring
    dsimp only [C_G]
    calc Real.exp (-(α * ψ x)) *
          (C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2) *
            (Real.exp (α * ψ y) * C_D * T ^ (-(n : ℝ) / 4) * Real.exp (4 * T * α ^ 2)))
        = C_D ^ 2 * (T ^ (-(n : ℝ) / 4) * T ^ (-(n : ℝ) / 4)) *
            (Real.exp (-(α * ψ x)) * Real.exp (4 * T * α ^ 2) *
              Real.exp (α * ψ y) * Real.exp (4 * T * α ^ 2)) := by ring
      _ = C_D ^ 2 * ((2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) *
            Real.exp (4 * t * α ^ 2 - α * (ψ x - ψ y)) := by rw [hT_pow, hexp_comb]
      _ = C_D ^ 2 * (2 : ℝ) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) *
            Real.exp (4 * t * α ^ 2 - α * (ψ x - ψ y)) := by ring
  -- Apply `h_psi` to `ψ_ε(z) = √(‖z - y‖² + ε²)` with `α = ‖x - y‖ / (8 t)` and send `ε → 0⁺`.
  let α : ℝ := ‖x - y‖ / (8 * t)
  have hα_nn : 0 ≤ α := by positivity
  have h_eps : ∀ ε > 0, neumannHeatKernel S t x y ≤
      C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (16 * t) + α * ε) := by
    intro ε hε
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z - y‖ ^ 2 + ε ^ 2
    let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.sqrt (g z)
    have hg_pos : ∀ z, 0 < g z := fun z ↦ by dsimp only [g]; positivity
    have hg_cd : ContDiff ℝ ∞ g :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
    have hψ_cd : ContDiff ℝ ∞ ψ := hg_cd.sqrt fun z ↦ (hg_pos z).ne'
    have hψ_grad : ∀ z ∈ (Ω : Set _), ‖gradient ψ z‖ ≤ 1 := fun z _ ↦ by
      have hg_at : HasGradientAt g ((2 : ℝ) • (z - y)) z := by
        have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - y)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
          (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
        have h1 : HasFDerivAt (fun w ↦ ‖w - y‖ ^ 2)
            ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (z - y)) z := by
          have hd := hsub.inner ℝ hsub
          have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪w - y, w - y⟫_ℝ) =
              fun w ↦ ‖w - y‖ ^ 2 := funext fun w ↦ real_inner_self_eq_norm_sq (w - y)
          rw [heq] at hd
          convert hd using 1; ext v
          simp only [smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
            InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply, smul_eq_mul]
          rw [real_inner_comm v (z - y)]; ring
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        convert h1.add (hasFDerivAt_const (ε ^ 2) z) using 1
        ext v; simp
      have hψ_at : HasGradientAt ψ ((1 / Real.sqrt (g z)) • (z - y)) z := by
        have hd := (hasDerivAt_sqrt (hg_pos z).ne').comp_hasFDerivAt z
          (hasGradientAt_iff_hasFDerivAt.mp hg_at)
        have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
              ((1 / Real.sqrt (g z)) • (z - y)) =
            (1 / (2 * Real.sqrt (g z))) •
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (z - y)) := by
          rw [map_smul, map_smul, smul_smul]; congr 1
          field_simp [(Real.sqrt_pos.mpr (hg_pos z)).ne']
        rw [hasGradientAt_iff_hasFDerivAt, heq]
        exact hd
      rw [hψ_at.gradient, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (hg_pos z))), one_div_mul_eq_div]
      rw [div_le_one (Real.sqrt_pos.mpr (hg_pos z))]
      calc ‖z - y‖ = Real.sqrt (‖z - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (g z) := Real.sqrt_le_sqrt (by dsimp only [g]; linarith [sq_nonneg ε])
    have hdiff : ‖x - y‖ - ε ≤ ψ x - ψ y := by
      have hψy : ψ y = ε := by simp [ψ, g, Real.sqrt_sq hε.le]
      have hψx : ‖x - y‖ ≤ ψ x := by
        dsimp only [ψ, g]
        calc ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      linarith
    have hexp_le : 4 * t * α ^ 2 - α * (ψ x - ψ y) ≤ -‖x - y‖ ^ 2 / (16 * t) + α * ε := by
      have h1 : α * (‖x - y‖ - ε) ≤ α * (ψ x - ψ y) := mul_le_mul_of_nonneg_left hdiff hα_nn
      have h2 : 4 * t * α ^ 2 - α * (‖x - y‖ - ε) = -‖x - y‖ ^ 2 / (16 * t) + α * ε := by
        dsimp only [α]; field_simp [ht.ne']; ring
      linarith
    exact (h_psi hψ_cd hψ_grad α).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hexp_le) (by positivity))
  have ht_rhs : Tendsto (fun ε ↦ C_G * t ^ (-(n : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (16 * t) + α * ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (16 * t)))) := by
    have hc : Continuous (fun ε : ℝ ↦ C_G * t ^ (-(n : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (16 * t) + α * ε)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact ge_of_tendsto ht_rhs
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ h_eps ε hε)

private lemma integrable_and_integral_gaussian_euclidean (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖x‖ ^ 2)) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-b * ‖x‖ ^ 2) =
        (Real.sqrt (Real.pi / b)) ^ n := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hfn_eq : (fun y : Fin n → ℝ ↦ Real.exp (-b * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) y‖ ^ 2)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-b * (y i) ^ 2) := funext fun y ↦ by
    have hnorm : ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) y‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖y i‖ ^ 2 = (y i) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm, Finset.mul_sum, Real.exp_sum]
  have hint_pi : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-b * (y i) ^ 2)) :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hb
  have hint_e : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    simpa only [Function.comp_def, hfn_eq] using hint_pi
  refine ⟨hint_e, ?_⟩
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖x‖ ^ 2))]
  change ∫ y : Fin n → ℝ, Real.exp (-b * ‖MeasurableEquiv.toLp 2 (Fin n → ℝ) y‖ ^ 2) = _
  rw [hfn_eq, integral_fintype_prod_volume_eq_pow (f := fun r : ℝ ↦ Real.exp (-b * r ^ 2)),
    Fintype.card_fin, integral_gaussian b]

/-- **Uniform exponentially weighted Neumann heat kernel integral** (`0 < t ≤ 1`):
for every `γ ∈ ℝ`, there exists `C > 0` such that
`∫_Ω exp(γ ‖x - z‖ / √t) p(t, x, z) dx ≤ C` for all `0 < t ≤ 1` and `z ∈ closure Ω`. -/
theorem exists_integral_exp_dist_neumannHeatKernel_le (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z ≤ C := by
  obtain ⟨C_G, hCG_pos, hG⟩ := exists_neumannHeatKernel_gaussian_bound S hρ_cd hρ_pos hρ_zero
    hρ_neg hρ_norm
  let C : ℝ := C_G * Real.exp (8 * γ ^ 2) * (Real.sqrt (32 * Real.pi)) ^ n
  have hpi_pos : 0 < 32 * Real.pi := by positivity
  refine ⟨C, by positivity, fun {t} ht ht1 z hz ↦ ?_⟩
  let b : ℝ := (32 * t)⁻¹
  have hb_pos : 0 < b := by positivity
  obtain ⟨hgauss_int, hgauss_val⟩ := integrable_and_integral_gaussian_euclidean n hb_pos
  have hshift_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖x - z‖ ^ 2)) :=
    hgauss_int.comp_sub_right z
  have hshift_val : ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-b * ‖x - z‖ ^ 2) =
      (Real.sqrt (32 * Real.pi)) ^ n * t ^ ((n : ℝ) / 2) := by
    rw [integral_sub_right_eq_self (fun x ↦ Real.exp (-b * ‖x‖ ^ 2)) z, hgauss_val]
    have h1 : Real.pi / b = 32 * Real.pi * t := by dsimp only [b]; field_simp [ht.ne']
    rw [h1, Real.sqrt_mul hpi_pos.le, mul_pow, Real.sqrt_eq_rpow t,
      ← Real.rpow_natCast (t ^ (1 / (2 : ℝ))), ← Real.rpow_mul ht.le]
    congr 2; ring
  have hlhs_int : IntegrableOn (fun x ↦
        Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z) (Ω : Set _) := by
    have hc : Continuous (fun x ↦
        Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z) :=
      (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const).norm).div_const _)).mul
        ((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.comp
          (continuous_id.prodMk continuous_const))
    exact (hc.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure
  have hpt : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z ≤
        (C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2)) *
          Real.exp (-b * ‖x - z‖ ^ 2) := fun x hx ↦ by
    have h1 := hG ht ht1 x (subset_closure hx) z hz
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (γ * ‖x - z‖ / Real.sqrt t)).le
    have hsq_exp : γ * ‖x - z‖ / Real.sqrt t + (-‖x - z‖ ^ 2 / (16 * t)) ≤
        8 * γ ^ 2 + (-b * ‖x - z‖ ^ 2) := by
      have hsq : 0 ≤ (‖x - z‖ / Real.sqrt t - 16 * γ) ^ 2 / 32 := by positivity
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hid : 8 * γ ^ 2 + (-b * ‖x - z‖ ^ 2) -
          (γ * ‖x - z‖ / Real.sqrt t + (-‖x - z‖ ^ 2 / (16 * t))) =
          (‖x - z‖ / Real.sqrt t - 16 * γ) ^ 2 / 32 := by
        dsimp only [b]
        field_simp [ht.ne', hst_ne]
        nlinarith [hst]
      linarith
    calc Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z
        ≤ Real.exp (γ * ‖x - z‖ / Real.sqrt t) *
            (C_G * t ^ (-(n : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (16 * t))) := hmul
      _ = C_G * t ^ (-(n : ℝ) / 2) *
            Real.exp (γ * ‖x - z‖ / Real.sqrt t + (-‖x - z‖ ^ 2 / (16 * t))) := by
          rw [Real.exp_add]; ring
      _ ≤ C_G * t ^ (-(n : ℝ) / 2) * Real.exp (8 * γ ^ 2 + (-b * ‖x - z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq_exp) (by positivity)
      _ = (C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2)) *
            Real.exp (-b * ‖x - z‖ ^ 2) := by rw [Real.exp_add]; ring
  calc ∫ x in (Ω : Set _), Real.exp (γ * ‖x - z‖ / Real.sqrt t) * neumannHeatKernel S t x z
      ≤ ∫ x in (Ω : Set _), (C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2)) *
          Real.exp (-b * ‖x - z‖ ^ 2) :=
        setIntegral_mono_on hlhs_int (hshift_int.integrableOn.const_mul _)
          Ω.isOpen.measurableSet hpt
    _ = (C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2)) *
          ∫ x in (Ω : Set _), Real.exp (-b * ‖x - z‖ ^ 2) := integral_const_mul _ _
    _ ≤ (C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2)) *
          ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-b * ‖x - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hshift_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
          (by positivity)
    _ = C := by
        rw [hshift_val]
        have hcancel : t ^ (-(n : ℝ) / 2) * t ^ ((n : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add ht, show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
        dsimp only [C]
        calc C_G * Real.exp (8 * γ ^ 2) * t ^ (-(n : ℝ) / 2) *
              ((Real.sqrt (32 * Real.pi)) ^ n * t ^ ((n : ℝ) / 2))
            = C_G * Real.exp (8 * γ ^ 2) * (Real.sqrt (32 * Real.pi)) ^ n *
                (t ^ (-(n : ℝ) / 2) * t ^ ((n : ℝ) / 2)) := by ring
          _ = C_G * Real.exp (8 * γ ^ 2) * (Real.sqrt (32 * Real.pi)) ^ n := by
              rw [hcancel, mul_one]

end GaussianKernelBound


end
end
end TauCeti.PDE
