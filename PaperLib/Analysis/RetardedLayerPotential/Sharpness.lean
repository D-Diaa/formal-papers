module

public import PaperLib.Analysis.RetardedLayerPotential.SphericalWave

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hypothesis-Sharpness Counterexamples for Retarded and Helmholtz Layer Potentials in `ℝ³`

Counterexamples (under standard Lean axioms) establishing the necessity of each key analytical
hypothesis in causal
retarded single-layer Kirchhoff representation (`bambergerHaDuongSayas_retardedSingleLayer`) and
Rellich–Sommerfeld exterior Helmholtz uniqueness (`coltonKress_exteriorHelmholtz_singleLayer`).

## Main declarations

* `TauCeti.sharpness_boundary_continuity_retardedSingleLayer`: dropping exterior continuity up to
  `frontier D` breaks Kirchhoff single-layer representation even when the exterior wave equation,
  Dirichlet boundary values, causality, and local finite energy all hold.
* `TauCeti.sharpness_causality_retardedSingleLayerBIE`: dropping temporal causality breaks
  uniqueness of the retarded single-layer boundary integral equation at interior Dirichlet
  eigenfrequencies (`g(t, y) = sin (π * c * t)` on `ball 0 1`).
* `TauCeti.sharpness_nonzero_frequency_exteriorHelmholtz`: dropping `ξ ≠ 0` breaks
  Rellich–Sommerfeld exterior Dirichlet uniqueness at zero frequency (`w(x) = 1 - ‖x‖⁻¹` on
  `ball 0 1`).
* `TauCeti.not_satisfiesOutgoingSommerfeld_incomingHelmholtzKernel`,
  `TauCeti.sharpness_sommerfeld_radiation_exteriorHelmholtz`: incoming Helmholtz fundamental
  solutions fail `SatisfiesOutgoingSommerfeld` at every nonzero frequency, and dropping
  `SatisfiesOutgoingSommerfeld` breaks exterior Dirichlet uniqueness on `ball 0 1` at `ξ = π * c`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Sharpness of boundary continuity, causality, nonzero frequency, and Sommerfeld radiation -/

section SharpnessCounterexamples

private lemma norm_single_zero_three (a : ℝ) :
    ‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 3))‖ = |a| := by
  have hsq : ‖(EuclideanSpace.single 0 a : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at hsqrt

private lemma norm_sub_le_norm_smul_sub_of_mem_sphere_one
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hx₀ : ‖x₀‖ = 1) (hy : ‖y‖ = 1)
    {r : ℝ} (hr : 1 ≤ r) :
    ‖x₀ - y‖ ≤ ‖r • x₀ - y‖ := by
  have hcs : ⟪x₀, y⟫_ℝ ≤ 1 := by
    calc ⟪x₀, y⟫_ℝ ≤ ‖x₀‖ * ‖y‖ := real_inner_le_norm x₀ y
      _ = 1 := by rw [hx₀, hy, mul_one]
  have hsq : ‖x₀ - y‖ ^ 2 ≤ ‖r • x₀ - y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr),
      inner_smul_left, RCLike.conj_to_real, hx₀, hy]
    nlinarith [sq_nonneg (r - 1)]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (r • x₀ - y))]
  exact Real.sqrt_le_sqrt hsq

private lemma retardedSingleLayerPotential_unitBall_eq_zero_of_ext_zero {c : ℝ} (hc : 0 < c)
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g)
      (univ ×ˢ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hg_zero : ∀ x ∈ (closure (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ, ∀ t : ℝ,
      retardedSingleLayerPotential (ball 0 1) c g x t = 0)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier (ball 0 1)) (t₁ : ℝ) :
    retardedSingleLayerPotential (ball 0 1) c g x₀ t₁ = 0 := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let D : Set E3 := ball 0 1
  have hcl : closure D = closedBall (0 : E3) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier D = sphere (0 : E3) 1 := frontier_ball 0 one_ne_zero
  have hx₀_norm : ‖x₀‖ = 1 := by rwa [hfr, mem_sphere_zero_iff_norm] at hx₀
  let r : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 2)⁻¹
  have hr_gt_one : ∀ n : ℕ, 1 < r n := fun n ↦ by
    dsimp [r]; linarith [inv_pos.mpr (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  have hr_le_two : ∀ n : ℕ, r n ≤ 2 := fun n ↦ by
    dsimp [r]
    have : ((n : ℝ) + 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    rw [show (1 : ℝ) = 1 + 0 by ring]
    exact tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  let K : Set (ℝ × E3) := Icc (t₁ - c⁻¹ * 3) t₁ ×ˢ frontier D
  have hK_compact : IsCompact K := by
    rw [show K = Icc (t₁ - c⁻¹ * 3) t₁ ×ˢ sphere (0 : E3) 1 by rw [← hfr]]
    exact isCompact_Icc.prod (isCompact_sphere 0 1)
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn
    (hg_cont.mono (prod_mono_left (subset_univ _)))
  let M₀ : ℝ := max 0 M
  have hM₀_nonneg : 0 ≤ M₀ := le_max_left 0 M
  let μ : Measure E3 := (μHE[2] : Measure E3).restrict (frontier D)
  let F : ℕ → E3 → ℝ := fun n y ↦
    g (t₁ - c⁻¹ * ‖r n • x₀ - y‖) y / (4 * Real.pi * ‖r n • x₀ - y‖)
  let f₀ : E3 → ℝ := fun y ↦
    g (t₁ - c⁻¹ * ‖x₀ - y‖) y / (4 * Real.pi * ‖x₀ - y‖)
  let bound : E3 → ℝ := fun y ↦ M₀ * (4 * Real.pi * ‖x₀ - y‖)⁻¹
  have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hne_y : ∀ y ∈ frontier D, 4 * Real.pi * ‖r n • x₀ - y‖ ≠ 0 := fun y hy ↦ by
      have hy1 : ‖y‖ = 1 := by simpa [hfr, mem_sphere_zero_iff_norm] using hy
      have hpos : 0 < ‖r n • x₀ - y‖ := by
        have hsub := norm_sub_norm_le (r n • x₀) y
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hr_gt_one n).le), hx₀_norm,
          mul_one, hy1] at hsub
        linarith [hr_gt_one n]
      exact mul_ne_zero (by positivity) hpos.ne'
    have hmap_cont : ContinuousOn (fun y : E3 ↦ (t₁ - c⁻¹ * ‖r n • x₀ - y‖, y)) (frontier D) :=
      (continuous_const.sub (continuous_const.mul
        (continuous_const.sub continuous_id).norm)).prodMk continuous_id |>.continuousOn
    have hnum_cont : ContinuousOn (fun y : E3 ↦ g (t₁ - c⁻¹ * ‖r n • x₀ - y‖) y) (frontier D) :=
      hg_cont.comp hmap_cont fun y hy ↦ ⟨trivial, hy⟩
    have hden_cont : ContinuousOn (fun y : E3 ↦ 4 * Real.pi * ‖r n • x₀ - y‖) (frontier D) :=
      (continuous_const.mul (continuous_const.sub continuous_id).norm).continuousOn
    exact (hnum_cont.div hden_cont hne_y).aestronglyMeasurable isClosed_frontier.measurableSet
  have hbound_int : Integrable bound μ :=
    (integrableOn_newtonianKernel_frontier ⟨0, mem_ball_self zero_lt_one⟩ isBounded_ball
      (isLipschitzDomain_ball_three 0 zero_lt_one) x₀).const_mul M₀
  have hae_ne : ∀ᵐ y ∂μ, y ≠ x₀ := by
    rw [ae_iff, show {y : E3 | ¬ y ≠ x₀} = {x₀} by ext; simp]
    exact le_antisymm
      ((Measure.restrict_apply_le _ _).trans_eq (euclideanHausdorffMeasure_two_singleton x₀))
      bot_le
  have hae_mem : ∀ᵐ y ∂μ, y ∈ frontier D := ae_restrict_mem isClosed_frontier.measurableSet
  have hFn_le : ∀ n : ℕ, ∀ᵐ y ∂μ, ‖F n y‖ ≤ bound y := fun n ↦ by
    filter_upwards [hae_mem, hae_ne] with y hy hy_ne
    have hy_norm : ‖y‖ = 1 := by
      have hy' : y ∈ frontier D := hy
      rwa [hfr, mem_sphere_zero_iff_norm] at hy'
    have hdist_ge : ‖x₀ - y‖ ≤ ‖r n • x₀ - y‖ :=
      norm_sub_le_norm_smul_sub_of_mem_sphere_one hx₀_norm hy_norm (hr_gt_one n).le
    have hdist_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne.symm)
    have hrn_pos : 0 < ‖r n • x₀ - y‖ := lt_of_lt_of_le hdist_pos hdist_ge
    have hdist_le_three : ‖r n • x₀ - y‖ ≤ 3 := by
      calc ‖r n • x₀ - y‖ ≤ ‖r n • x₀‖ + ‖y‖ := norm_sub_le _ _
        _ = r n * 1 + 1 := by
            rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hr_gt_one n).le), hx₀_norm,
              hy_norm]
        _ ≤ 3 := by linarith [hr_le_two n]
    have hmemK : (t₁ - c⁻¹ * ‖r n • x₀ - y‖, y) ∈ K := by
      refine ⟨⟨?_, ?_⟩, hy⟩
      · have : c⁻¹ * ‖r n • x₀ - y‖ ≤ c⁻¹ * 3 :=
          mul_le_mul_of_nonneg_left hdist_le_three (inv_nonneg.mpr hc.le)
        linarith
      · have : 0 ≤ c⁻¹ * ‖r n • x₀ - y‖ := by positivity
        linarith
    have hg_le : |g (t₁ - c⁻¹ * ‖r n • x₀ - y‖) y| ≤ M₀ :=
      (Real.norm_eq_abs _ ▸ hM _ hmemK).trans (le_max_right 0 M)
    change |g (t₁ - c⁻¹ * ‖r n • x₀ - y‖) y / (4 * Real.pi * ‖r n • x₀ - y‖)| ≤
      M₀ * (4 * Real.pi * ‖x₀ - y‖)⁻¹
    rw [abs_div, abs_of_pos (mul_pos (by positivity) hrn_pos), div_eq_mul_inv]
    exact mul_le_mul hg_le
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hdist_ge (by positivity)))
      (by positivity) hM₀_nonneg
  have hFn_lim : ∀ᵐ y ∂μ, Tendsto (fun n ↦ F n y) atTop (𝓝 (f₀ y)) := by
    filter_upwards [hae_mem, hae_ne] with y hy hy_ne
    have hdist_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne.symm)
    have hr_smul : Tendsto (fun n : ℕ ↦ ‖r n • x₀ - y‖) atTop (𝓝 ‖x₀ - y‖) := by
      simpa [one_smul] using ((hr_tend.smul_const x₀).sub_const y).norm
    have hpair : Tendsto (fun n : ℕ ↦ (t₁ - c⁻¹ * ‖r n • x₀ - y‖, y)) atTop
        (𝓝[(univ : Set ℝ) ×ˢ frontier D] (t₁ - c⁻¹ * ‖x₀ - y‖, y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds.sub (hr_smul.const_mul c⁻¹)).prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun _ ↦ ⟨trivial, hy⟩)
    have hg_tend : Tendsto (fun n : ℕ ↦ g (t₁ - c⁻¹ * ‖r n • x₀ - y‖) y) atTop
        (𝓝 (g (t₁ - c⁻¹ * ‖x₀ - y‖) y)) :=
      (hg_cont (t₁ - c⁻¹ * ‖x₀ - y‖, y) ⟨trivial, hy⟩).tendsto.comp hpair
    exact hg_tend.div (hr_smul.const_mul (4 * Real.pi))
      (mul_ne_zero (by positivity) hdist_pos.ne')
  have hdct := tendsto_integral_of_dominated_convergence bound hFn_meas hbound_int hFn_le hFn_lim
  have hFn_zero : ∀ n : ℕ, ∫ y, F n y ∂μ = 0 := fun n ↦ by
    have hmem_compl : r n • x₀ ∈ (closure D)ᶜ := by
      rw [hcl, mem_compl_iff, mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (zero_le_one.trans (hr_gt_one n).le), hx₀_norm, mul_one, not_le]
      exact hr_gt_one n
    simpa [retardedSingleLayerPotential_def] using hg_zero (r n • x₀) hmem_compl t₁
  simp_rw [hFn_zero] at hdct
  simpa [retardedSingleLayerPotential_def] using tendsto_nhds_unique hdct tendsto_const_nhds

/-- **Necessity of exterior continuity up to `frontier D` in Kirchhoff representation.**
On `D = ball 0 1 ⊂ ℝ³` (`c > 0`), for any continuous incident field `uInc` on `ℝ³ × ℝ` vanishing
for `t ≤ 1`, the piecewise field `u(x, t) = -uInc(x, t)` on `closedBall 0 1` and `u(x, t) = 0`
outside `closedBall 0 1` is continuous on `closedBall 0 1 × ℝ`, solves the classical exterior wave
equation on `(closure (ball 0 1))ᶜ`, satisfies `u = -uInc` on `frontier (ball 0 1) × ℝ`, vanishes
for `t ≤ 1` on `(interior (ball 0 1))ᶜ`, and has finite local energy on every exterior cylinder,
yet whenever `uInc x₀ t₁ ≠ 0` at some `(x₀, t₁) ∈ frontier (ball 0 1) × ℝ` there exists no
continuous boundary density `g` solving `SolvesRetardedSingleLayerBIE (ball 0 1) c g uInc` whose
retarded single-layer potential represents `u` on `(closure (ball 0 1))ᶜ × ℝ`. -/
theorem sharpness_boundary_continuity_retardedSingleLayer {c : ℝ} (hc : 0 < c)
    {uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (huInc_cont : Continuous (Function.uncurry uInc))
    (huInc_causal : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ t ≤ 1, uInc x t = 0) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ if ‖x‖ ≤ 1 then -uInc x t else 0
    ContinuousOn (Function.uncurry u) (closedBall 0 1 ×ˢ univ) ∧
      SatisfiesClassicalWaveEq c u (closure D)ᶜ ∧
      (∀ x ∈ frontier D, ∀ t : ℝ, u x t = -uInc x t) ∧
      (∀ x ∈ (interior D)ᶜ, ∀ t ≤ 1, u x t = 0) ∧
      (∀ R > 0, ∀ T : ℝ,
        MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
          (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)) ∧
        MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
          (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T))) ∧
      (∀ x₀ ∈ frontier D, ∀ t₁ : ℝ, uInc x₀ t₁ ≠ 0 →
        ¬ ∃ g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ,
          ContinuousOn (Function.uncurry g) (univ ×ˢ frontier D) ∧
          SolvesRetardedSingleLayerBIE D c g uInc ∧
          ∀ x ∈ (closure D)ᶜ, ∀ t : ℝ, u x t = retardedSingleLayerPotential D c g x t) := by
  intro D u
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hcl : closure D = closedBall (0 : E3) 1 := closure_ball 0 one_ne_zero
  have hfr : frontier D = sphere (0 : E3) 1 := frontier_ball 0 one_ne_zero
  have hu_ext : ∀ x ∈ (closure D)ᶜ, ∀ t : ℝ, u x t = 0 := fun x hx t ↦ by
    have hgt : ¬ ‖x‖ ≤ 1 := by
      rw [hcl, mem_compl_iff, mem_closedBall_zero_iff] at hx
      exact hx
    simp [u, hgt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huInc_cont.neg.continuousOn.congr fun p hp ↦ by
      have hle : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hp.1
      simp [Function.uncurry, u, hle]
  · rw [satisfiesClassicalWaveEq_iff]
    have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    refine ⟨hc, contDiffOn_const.congr (fun p hp ↦ hu_ext p.1 hp.1 p.2), fun x hx t ↦ ?_⟩
    have heq_t : u x = fun _ ↦ (0 : ℝ) := funext fun s ↦ hu_ext x hx s
    have heq_x : EqOn (fun y ↦ u y t) (fun _ ↦ (0 : ℝ)) (closure D)ᶜ :=
      fun y hy ↦ hu_ext y hy t
    have hlap0 : Δ (fun y ↦ u y t) x = Δ (fun _ : E3 ↦ (0 : ℝ)) x :=
      (laplacian_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(closure D)ᶜ, hopen.mem_nhds hx, heq_x⟩)).self_of_nhds
    rw [acousticWaveOp_def, heq_t, hlap0]
    simp [InnerProductSpace.laplacian_const]
  · intro x hx t
    have hx1 : ‖x‖ ≤ 1 := by rw [hfr, mem_sphere_zero_iff_norm] at hx; exact hx.le
    simp [u, hx1]
  · intro x _ t ht
    dsimp [u]
    split_ifs <;> simp [huInc_causal x t ht]
  · intro R _ T
    let S_RT : Set (E3 × ℝ) := (ball 0 R \ closure D) ×ˢ Iic T
    have hmeas_S : MeasurableSet S_RT :=
      (isOpen_ball.measurableSet.diff isClosed_closure.measurableSet).prod measurableSet_Iic
    have hopen : IsOpen (closure D)ᶜ := isClosed_closure.isOpen_compl
    have hfd0 : ∀ p ∈ S_RT, fderiv ℝ (fun y ↦ u y p.2) p.1 = 0 := fun p hp ↦ by
      have hev : (fun y ↦ u y p.2) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(closure D)ᶜ, hopen.mem_nhds hp.1.2, fun y hy ↦ hu_ext y hy p.2⟩
      rw [hev.fderiv_eq]; simp
    have hd0 : ∀ p ∈ S_RT, deriv (u p.1) p.2 = 0 := fun p hp ↦ by
      have heq_t : u p.1 = fun _ ↦ (0 : ℝ) := funext fun s ↦ hu_ext p.1 hp.1.2 s
      rw [heq_t]; simp
    exact ⟨MemLp.zero.mono'
        (aestronglyMeasurable_const.congr
          ((ae_restrict_mem hmeas_S).mono fun p hp ↦ (hfd0 p hp).symm))
        ((ae_restrict_mem hmeas_S).mono fun p hp ↦ by simp [hfd0 p hp]),
      MemLp.zero.mono'
        (aestronglyMeasurable_const.congr
          ((ae_restrict_mem hmeas_S).mono fun p hp ↦ (hd0 p hp).symm))
        ((ae_restrict_mem hmeas_S).mono fun p hp ↦ by simp [hd0 p hp])⟩
  · intro x₀ hx₀ t₁ hne ⟨g, hg_cont, hg_bie, hg_rep⟩
    have hf₀_zero := retardedSingleLayerPotential_unitBall_eq_zero_of_ext_zero hc hg_cont
      (fun x hx t ↦ (hg_rep x hx t).symm.trans (hu_ext x hx t)) hx₀ t₁
    have hbie_x₀ := (solvesRetardedSingleLayerBIE_iff.mp hg_bie) x₀ hx₀ t₁
    exact hne (neg_eq_zero.mp (hbie_x₀.symm.trans hf₀_zero))

/-- **Necessity of temporal causality in retarded single-layer BIE uniqueness.**
On `ball 0 1 ⊂ ℝ³` (`c > 0`), the smooth non-causal standing density `g(t, y) = sin (π * c * t)` is
nonzero on `ℝ × frontier (ball 0 1)` (`g ((2 * c)⁻¹) (single 0 1) = 1`), yet its retarded
single-layer potential vanishes identically throughout `(ball 0 1)ᶜ × ℝ`, so both `g` and `0` solve
the homogeneous retarded single-layer BIE `SolvesRetardedSingleLayerBIE (ball 0 1) c · 0`. -/
theorem sharpness_causality_retardedSingleLayerBIE {c : ℝ} (hc : 0 < c) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t _ ↦ Real.sin (Real.pi * c * t)
    ContDiff ℝ ∞ (Function.uncurry g) ∧
      EuclideanSpace.single 0 (1 : ℝ) ∈ frontier D ∧
      g ((2 * c)⁻¹) (EuclideanSpace.single 0 (1 : ℝ)) = 1 ∧
      (∀ x ∈ Dᶜ, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = 0) ∧
      SolvesRetardedSingleLayerBIE D c g 0 ∧
      SolvesRetardedSingleLayerBIE D c 0 0 := by
  intro D g
  have hfr : EuclideanSpace.single 0 (1 : ℝ) ∈ frontier D := by
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm, norm_single_zero_three]
    norm_num
  have hg_val : g ((2 * c)⁻¹) (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
    dsimp [g]
    have harg : Real.pi * c * (2 * c)⁻¹ = Real.pi / 2 := by field_simp [hc.ne']
    rw [harg, Real.sin_pi_div_two]
  have hvanish : ∀ x ∈ Dᶜ, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = 0 := by
    intro x hx t
    have hx1 : 1 ≤ ‖x‖ := by simpa [D, mem_ball_zero_iff, not_lt] using hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx1)
    have hformula := retardedSingleLayerPotential_ball_uniform (c := c) zero_lt_one 0
      (g₀ := fun τ ↦ Real.sin (Real.pi * c * τ)) (by fun_prop) x t
    dsimp only [D, g]
    rw [hformula]
    simp only [hx0, ↓reduceIte, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx1)]
    let A : ℝ → ℝ := fun s ↦ Real.pi⁻¹ * Real.cos (Real.pi * c * t - Real.pi * s)
    have hderivA : ∀ s ∈ uIcc (‖x‖ - 1) (‖x‖ + 1),
        HasDerivAt A (Real.sin (Real.pi * c * (t - c⁻¹ * s))) s := fun s _ ↦ by
      have hinner : HasDerivAt (fun τ : ℝ ↦ Real.pi * c * t - Real.pi * τ) (-Real.pi) s := by
        have h1 := ((hasDerivAt_id s).const_mul Real.pi).const_sub (Real.pi * c * t)
        exact h1.congr_deriv (by ring)
      have hcos := ((Real.hasDerivAt_cos (Real.pi * c * t - Real.pi * s)).comp s hinner).const_mul
        Real.pi⁻¹
      refine hcos.congr_deriv ?_
      have hlin : Real.pi * c * (t - c⁻¹ * s) = Real.pi * c * t - Real.pi * s := by
        field_simp [hc.ne']
      rw [hlin]
      field_simp [Real.pi_ne_zero]
    have hint : IntervalIntegrable (fun s ↦ Real.sin (Real.pi * c * (t - c⁻¹ * s))) volume
        (‖x‖ - 1) (‖x‖ + 1) :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Real.sin (Real.pi * c * (t - c⁻¹ * s))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderivA hint]
    dsimp [A]
    have hper : Real.pi * c * t - Real.pi * (‖x‖ - 1) =
        (Real.pi * c * t - Real.pi * (‖x‖ + 1)) + 2 * Real.pi := by ring
    rw [hper, Real.cos_add_two_pi, sub_self, mul_zero]
  refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst), hfr, hg_val, hvanish, ?_,
    solvesRetardedSingleLayerBIE_iff.mpr fun _ _ _ ↦ by simp [retardedSingleLayerPotential_def]⟩
  rw [solvesRetardedSingleLayerBIE_iff]
  intro x hx t
  have hx_compl : x ∈ Dᶜ := fun hm ↦ hx.2 (by rwa [isOpen_ball.interior_eq])
  simp [hvanish x hx_compl t]

/-- **Necessity of nonzero frequency `ξ ≠ 0` in Rellich–Sommerfeld exterior uniqueness.**
On `ball 0 1 ⊂ ℝ³` (`c > 0`) at zero frequency `ξ = 0`, the electrostatic field
`w(x) = 1 - ‖x‖⁻¹` (`w(0) = 0`) is continuous on `(interior (ball 0 1))ᶜ`, smooth on
`(closure (ball 0 1))ᶜ`, solves `Δ w + (0 / c)² w = 0` on `(closure (ball 0 1))ᶜ`, vanishes on
`frontier (ball 0 1)`, and satisfies `SatisfiesOutgoingSommerfeld c 0 w`, yet
`w (single 0 2) = 2⁻¹ ≠ 0`. -/
theorem sharpness_nonzero_frequency_exteriorHelmholtz {c : ℝ} (hc : 0 < c) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let w : EuclideanSpace ℝ (Fin 3) → ℂ :=
      fun x ↦ if x = 0 then 0 else (1 : ℂ) - ((‖x‖⁻¹ : ℝ) : ℂ)
    ContinuousOn w (interior D)ᶜ ∧
      ContDiffOn ℝ 2 w (closure D)ᶜ ∧
      (∀ x ∈ (closure D)ᶜ, Δ w x + (((0 / c : ℝ) : ℂ) ^ 2) * w x = 0) ∧
      (∀ x ∈ frontier D, w x = 0) ∧
      SatisfiesOutgoingSommerfeld c 0 w ∧
      EuclideanSpace.single 0 (2 : ℝ) ∈ (interior D)ᶜ ∧
      w (EuclideanSpace.single 0 (2 : ℝ)) = (2⁻¹ : ℂ) := by
  intro D w
  let E3 := EuclideanSpace ℝ (Fin 3)
  let w₀ : E3 → ℂ := fun z ↦ (1 : ℂ) - (4 * Real.pi : ℂ) * outgoingHelmholtzKernel c z 0 0
  have hw_eq : EqOn w w₀ ({0}ᶜ) := fun z hz ↦ by
    have hzn : z ≠ 0 := mem_compl_singleton_iff.mp hz
    dsimp [w, w₀]
    simp only [hzn, ↓reduceIte, outgoingHelmholtzKernel_def, zero_div, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, sub_zero]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hzn).ne']
  have hw₀_cd : ContDiffOn ℝ ∞ w₀ ({0}ᶜ) :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_outgoingHelmholtzKernel c 0 0))
  have hsub_int : (interior D)ᶜ ⊆ ({0}ᶜ : Set E3) := fun x hx hEq ↦ by
    rw [isOpen_ball.interior_eq] at hx
    exact hx (by rw [hEq]; exact mem_ball_self zero_lt_one)
  have hsub_cl : (closure D)ᶜ ⊆ ({0}ᶜ : Set E3) :=
    (compl_subset_compl.mpr interior_subset_closure).trans hsub_int
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hw₀_cd.continuousOn.mono hsub_int).congr fun x hx ↦ hw_eq (hsub_int hx)
  · exact ((hw₀_cd.of_le (WithTop.coe_le_coe.mpr le_top)).mono hsub_cl).congr
      fun x hx ↦ hw_eq (hsub_cl hx)
  · intro x hx
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp (hsub_cl hx)
    have hlap_congr : Δ w x = Δ w₀ x :=
      (laplacian_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hx0, hw_eq⟩)).self_of_nhds
    have hker_cd : ContDiffAt ℝ 2 (fun z ↦ outgoingHelmholtzKernel c z 0 0) x :=
      ((contDiffOn_outgoingHelmholtzKernel c 0 0).contDiffAt
        (isOpen_compl_singleton.mem_nhds hx0)).of_le (WithTop.coe_le_coe.mpr le_top)
    let lMul : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (4 * Real.pi : ℂ)
    have hl := hker_cd.laplacian_CLM_comp_left (l := lMul)
    have hfn : (lMul ∘ fun z ↦ outgoingHelmholtzKernel c z 0 0) =
        fun z ↦ (4 * Real.pi : ℂ) * outgoingHelmholtzKernel c z 0 0 := by ext z; simp [lMul]
    rw [hfn] at hl
    have hlap_ker : Δ (fun z ↦ outgoingHelmholtzKernel c z 0 0) x = 0 := by
      simpa using laplacian_outgoingHelmholtzKernel hc hx0 0
    have hlap_mul : Δ (fun z ↦ (4 * Real.pi : ℂ) * outgoingHelmholtzKernel c z 0 0) x = 0 := by
      simpa [lMul, hlap_ker] using hl
    have hlap_w₀ : Δ w₀ x = 0 := by
      have hw₀_sub : w₀ = (fun _ : E3 ↦ (1 : ℂ)) -
          fun z ↦ (4 * Real.pi : ℂ) * outgoingHelmholtzKernel c z 0 0 := rfl
      rw [hw₀_sub, (contDiffAt_const (c := (1 : ℂ))).laplacian_sub (contDiffAt_const.mul hker_cd),
        InnerProductSpace.laplacian_const, hlap_mul]
      simp
    rw [hlap_congr, hlap_w₀]
    simp
  · intro x hx
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hx ▸ zero_lt_one)
    simp [w, hx0, hx]
  · have hsom := satisfiesOutgoingSommerfeld_outgoingHelmholtzKernel hc 0 0
    rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact] at hsom ⊢
    have hfar : ∀ᶠ x : E3 in Bornology.cobounded E3, x ∈ ({0}ᶜ : Set E3) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1)]
        with x hx hEq
      rw [hEq, norm_zero] at hx
      linarith
    refine ⟨(hfar.and hsom.1).mono fun x ⟨hx0, hd⟩ ↦ ?_, ?_⟩
    · exact (differentiableAt_const (1 : ℂ) |>.sub (hd.const_mul (4 * Real.pi : ℂ)))
        |>.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hx0, hw_eq⟩)
    · have htend0 : Tendsto (fun x : E3 ↦
          (4 * Real.pi) *
            (‖x‖ * ‖fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 0) x (‖x‖⁻¹ • x) +
              Complex.I * ((0 / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x 0 0‖))
          (Bornology.cobounded E3) (𝓝 0) := by
        simpa using hsom.2.const_mul (4 * Real.pi)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend0
      filter_upwards [hfar, hsom.1] with x hx0 hd
      have hev : w =ᶠ[𝓝 x] w₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨{0}ᶜ, isOpen_compl_singleton.mem_nhds hx0, hw_eq⟩
      have hfd_w₀ : ∀ v : E3, fderiv ℝ w₀ x v =
          -(4 * Real.pi : ℂ) * fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 0) x v := by
        let lMul : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (4 * Real.pi : ℂ)
        have hmul : HasFDerivAt (fun z ↦ (4 * Real.pi : ℂ) * outgoingHelmholtzKernel c z 0 0)
            (lMul.comp (fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 0) x)) x :=
          lMul.hasFDerivAt.comp x hd.hasFDerivAt
        have h1 : HasFDerivAt w₀
            (0 - lMul.comp (fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 0) x)) x :=
          (hasFDerivAt_const (1 : ℂ) x).sub hmul
        intro v
        rw [h1.fderiv]
        simp [lMul, neg_mul]
      rw [hev.fderiv_eq, hfd_w₀]
      have hnorm_4pi : ‖-(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
        rw [norm_neg, show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [zero_div, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, norm_mul, hnorm_4pi]
      linarith
  · rw [isOpen_ball.interior_eq, mem_compl_iff, mem_ball_zero_iff, norm_single_zero_three]
    norm_num
  · have hnorm2 : ‖(EuclideanSpace.single 0 (2 : ℝ) : E3)‖ = 2 := by
      rw [norm_single_zero_three]; norm_num
    have hne : EuclideanSpace.single 0 (2 : ℝ) ≠ (0 : E3) := fun hEq ↦ by
      rw [hEq, norm_zero] at hnorm2; norm_num at hnorm2
    dsimp [w]
    simp only [hne, ↓reduceIte, hnorm2]
    norm_num

/-- **Failure of outgoing Sommerfeld radiation for the incoming Helmholtz fundamental solution.**
For every `c > 0`, source point `y₀ ∈ ℝ³`, and nonzero real frequency `ξ ≠ 0`, the incoming
Helmholtz kernel `x ↦ outgoingHelmholtzKernel c x y₀ (-ξ)` solves the homogeneous Helmholtz
equation `Δ v + (ξ / c)² v = 0` on `{y₀}ᶜ` yet fails `SatisfiesOutgoingSommerfeld c ξ`. -/
theorem not_satisfiesOutgoingSommerfeld_incomingHelmholtzKernel {c : ℝ} (hc : 0 < c)
    (y₀ : EuclideanSpace ℝ (Fin 3)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∀ x ≠ y₀,
      Δ (fun z ↦ outgoingHelmholtzKernel c z y₀ (-ξ)) x +
        (((ξ / c : ℝ) : ℂ) ^ 2) * outgoingHelmholtzKernel c x y₀ (-ξ) = 0) ∧
      ¬ SatisfiesOutgoingSommerfeld c ξ (fun x ↦ outgoingHelmholtzKernel c x y₀ (-ξ)) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let vin : E3 → ℂ := fun z ↦ outgoingHelmholtzKernel c z y₀ (-ξ)
  refine ⟨fun x hx ↦ ?_, fun hsom_out ↦ ?_⟩
  · have hlap := laplacian_outgoingHelmholtzKernel hc hx (-ξ)
    have hsq : (((-ξ / c : ℝ) : ℂ) ^ 2) = (((ξ / c : ℝ) : ℂ) ^ 2) := by push_cast; ring
    rwa [hsq] at hlap
  · have hsom_in := satisfiesOutgoingSommerfeld_outgoingHelmholtzKernel hc y₀ (-ξ)
    rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact] at hsom_out hsom_in
    let xSeq : ℕ → E3 := fun n ↦ ((n : ℝ) + 2 * ‖y₀‖ + 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hxSeq_norm : ∀ n : ℕ, ‖xSeq n‖ = (n : ℝ) + 2 * ‖y₀‖ + 2 := fun n ↦ by
      have hpos : 0 ≤ (n : ℝ) + 2 * ‖y₀‖ + 2 := by positivity
      dsimp [xSeq]
      rw [norm_smul, Real.norm_of_nonneg hpos, norm_single_zero_three]
      norm_num
    have hxSeq_cob : Tendsto xSeq atTop (Bornology.cobounded E3) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
      rw [hxSeq_norm n]
      linarith [norm_nonneg y₀]
    let radSum : E3 → ℝ := fun x ↦
      ‖x‖ * ‖fderiv ℝ vin x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * vin x‖ +
        ‖x‖ * ‖fderiv ℝ vin x (‖x‖⁻¹ • x) + Complex.I * ((-ξ / c : ℝ) : ℂ) * vin x‖
    have hlim0 : Tendsto (radSum ∘ xSeq) atTop (𝓝 0) := by
      have hadd := hsom_out.2.add hsom_in.2
      rw [add_zero] at hadd
      exact hadd.comp hxSeq_cob
    let c₀ : ℝ := (|ξ| / c) / (3 * Real.pi)
    have hc₀_pos : 0 < c₀ := by
      dsimp [c₀]
      have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
      positivity
    have hge : ∀ n : ℕ, c₀ ≤ (radSum ∘ xSeq) n := fun n ↦ by
      set x := xSeq n
      have hx_norm : ‖x‖ = (n : ℝ) + 2 * ‖y₀‖ + 2 := hxSeq_norm n
      have hx_pos : 0 < ‖x‖ := by rw [hx_norm]; positivity
      have hxy_pos : 0 < ‖x - y₀‖ := by
        have h1 := norm_sub_norm_le x y₀
        rw [hx_norm] at h1
        linarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg y₀]
      have hxy_le : ‖x - y₀‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
        have h1 := norm_sub_le x y₀
        have h2 : ‖x‖ + ‖y₀‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
          rw [hx_norm]; linarith [Nat.cast_nonneg (α := ℝ) n, norm_nonneg y₀]
        exact h1.trans h2
      let a₁ : ℂ := fderiv ℝ vin x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * vin x
      let a₂ : ℂ := fderiv ℝ vin x (‖x‖⁻¹ • x) + Complex.I * ((-ξ / c : ℝ) : ℂ) * vin x
      have hdiff : a₁ - a₂ = (2 : ℂ) * Complex.I * ((ξ / c : ℝ) : ℂ) * vin x := by
        dsimp [a₁, a₂]; push_cast; ring
      have htri : ‖a₁ - a₂‖ ≤ ‖a₁‖ + ‖a₂‖ := norm_sub_le a₁ a₂
      have hnorm_diff : ‖a₁ - a₂‖ = 2 * (|ξ| / c) * (4 * Real.pi * ‖x - y₀‖)⁻¹ := by
        rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hc]
        dsimp [vin]
        rw [norm_outgoingHelmholtzKernel]
      calc c₀ = (|ξ| / c) / (3 * Real.pi) := rfl
        _ = ‖x‖ * (2 * (|ξ| / c) * (4 * Real.pi * ((3 / 2 : ℝ) * ‖x‖))⁻¹) := by
            field_simp [hx_pos.ne', Real.pi_ne_zero]; ring
        _ ≤ ‖x‖ * (2 * (|ξ| / c) * (4 * Real.pi * ‖x - y₀‖)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hxy_le (by positivity)))
              (by positivity)) hx_pos.le
        _ = ‖x‖ * ‖a₁ - a₂‖ := by rw [hnorm_diff]
        _ ≤ ‖x‖ * (‖a₁‖ + ‖a₂‖) := mul_le_mul_of_nonneg_left htri hx_pos.le
        _ = (radSum ∘ xSeq) n := by dsimp [radSum, Function.comp_apply, a₁, a₂, x]; ring
    have hle0 : c₀ ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall hge)
    linarith

/-- **Necessity of the outgoing Sommerfeld radiation condition in Rellich–Sommerfeld uniqueness.**
On `ball 0 1 ⊂ ℝ³` (`c > 0`) at frequency `ξ = π * c ≠ 0`, the standing spherical wave
`w(x) = outgoingHelmholtzKernel c x 0 (-(π * c)) - outgoingHelmholtzKernel c x 0 (π * c)` is
continuous on `(interior (ball 0 1))ᶜ`, of class `C²` on `(closure (ball 0 1))ᶜ`, solves
`Δ w + (π * c / c)² w = 0` on `(closure (ball 0 1))ᶜ`, and vanishes on `frontier (ball 0 1)`, yet
fails `SatisfiesOutgoingSommerfeld c (π * c) w` and satisfies
`w (single 0 (3 / 2)) ≠ 0`. -/
theorem sharpness_sommerfeld_radiation_exteriorHelmholtz {c : ℝ} (hc : 0 < c) :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let ξ : ℝ := Real.pi * c
    let w : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
      outgoingHelmholtzKernel c x 0 (-ξ) - outgoingHelmholtzKernel c x 0 ξ
    ξ ≠ 0 ∧
      ContinuousOn w (interior D)ᶜ ∧
      ContDiffOn ℝ 2 w (closure D)ᶜ ∧
      (∀ x ∈ (closure D)ᶜ, Δ w x + (((ξ / c : ℝ) : ℂ) ^ 2) * w x = 0) ∧
      (∀ x ∈ frontier D, w x = 0) ∧
      ¬ SatisfiesOutgoingSommerfeld c ξ w ∧
      EuclideanSpace.single 0 (3 / 2 : ℝ) ∈ (interior D)ᶜ ∧
      w (EuclideanSpace.single 0 (3 / 2 : ℝ)) ≠ 0 := by
  intro D ξ w
  let E3 := EuclideanSpace ℝ (Fin 3)
  have hξ_ne : ξ ≠ 0 := mul_ne_zero Real.pi_ne_zero hc.ne'
  have hsub_int : (interior D)ᶜ ⊆ ({0}ᶜ : Set E3) := fun x hx hEq ↦ by
    rw [isOpen_ball.interior_eq] at hx
    exact hx (by rw [hEq]; exact mem_ball_self zero_lt_one)
  have hsub_cl : (closure D)ᶜ ⊆ ({0}ᶜ : Set E3) :=
    (compl_subset_compl.mpr interior_subset_closure).trans hsub_int
  have hw_cd : ContDiffOn ℝ ∞ w ({0}ᶜ) :=
    (contDiffOn_outgoingHelmholtzKernel c 0 (-ξ)).sub (contDiffOn_outgoingHelmholtzKernel c 0 ξ)
  have hw_sin : ∀ x : E3,
      w x = Complex.I * ((Real.sin (Real.pi * ‖x‖) / (2 * Real.pi * ‖x‖) : ℝ) : ℂ) := fun x ↦ by
    dsimp [w, ξ]
    rw [outgoingHelmholtzKernel_eq_cos_sin, outgoingHelmholtzKernel_eq_cos_sin]
    have h1 : -(Real.pi * c) / c = -Real.pi := by field_simp [hc.ne']
    have h2 : Real.pi * c / c = Real.pi := by field_simp [hc.ne']
    simp only [sub_zero, h1, h2, neg_mul, Real.cos_neg, Real.sin_neg, neg_div]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  refine ⟨hξ_ne, (hw_cd.continuousOn).mono hsub_int,
    (hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).mono hsub_cl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp (hsub_cl hx)
    have hcd1 : ContDiffAt ℝ 2 (fun z ↦ outgoingHelmholtzKernel c z 0 (-ξ)) x :=
      ((contDiffOn_outgoingHelmholtzKernel c 0 (-ξ)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hx0)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd2 : ContDiffAt ℝ 2 (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x :=
      ((contDiffOn_outgoingHelmholtzKernel c 0 ξ).contDiffAt
        (isOpen_compl_singleton.mem_nhds hx0)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hlap_in := (not_satisfiesOutgoingSommerfeld_incomingHelmholtzKernel hc 0 hξ_ne).1 x hx0
    have hlap_out := laplacian_outgoingHelmholtzKernel hc hx0 ξ
    have hw_sub : w = (fun z ↦ outgoingHelmholtzKernel c z 0 (-ξ)) -
        fun z ↦ outgoingHelmholtzKernel c z 0 ξ := rfl
    rw [hw_sub, hcd1.laplacian_sub hcd2]
    change Δ (fun z ↦ outgoingHelmholtzKernel c z 0 (-ξ)) x -
        Δ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x +
        (((ξ / c : ℝ) : ℂ) ^ 2) *
          (outgoingHelmholtzKernel c x 0 (-ξ) - outgoingHelmholtzKernel c x 0 ξ) = 0
    linear_combination hlap_in - hlap_out
  · intro x hx
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hx
    rw [hw_sin x, hx, mul_one, Real.sin_pi]
    simp
  · intro hsom_w
    have hsom_out := satisfiesOutgoingSommerfeld_outgoingHelmholtzKernel hc 0 ξ
    have hnot_in := (not_satisfiesOutgoingSommerfeld_incomingHelmholtzKernel hc 0 hξ_ne).2
    refine hnot_in ?_
    rw [satisfiesOutgoingSommerfeld_iff, ← Metric.cobounded_eq_cocompact] at hsom_w hsom_out ⊢
    have hsum_eq : ∀ z : E3,
        outgoingHelmholtzKernel c z 0 (-ξ) = w z + outgoingHelmholtzKernel c z 0 ξ :=
      fun z ↦ by simp [w]
    have hsum_fn : (fun z ↦ outgoingHelmholtzKernel c z 0 (-ξ)) =
        w + fun z ↦ outgoingHelmholtzKernel c z 0 ξ := funext hsum_eq
    refine ⟨(hsom_w.1.and hsom_out.1).mono fun x ⟨hdw, hdo⟩ ↦ ?_, ?_⟩
    · exact (hdw.add hdo).congr_of_eventuallyEq (Eventually.of_forall hsum_eq)
    · have htend0 : Tendsto (fun x : E3 ↦
          (‖x‖ * ‖fderiv ℝ w x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * w x‖) +
            (‖x‖ * ‖fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x (‖x‖⁻¹ • x) +
              Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x 0 ξ‖))
          (Bornology.cobounded E3) (𝓝 0) := by
        have hadd := hsom_w.2.add hsom_out.2
        rw [add_zero] at hadd
        exact hadd
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ htend0
      filter_upwards [hsom_w.1, hsom_out.1] with x hdw hdo
      have hfd_add : fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 (-ξ)) x =
          fderiv ℝ w x + fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x := by
        rw [hsum_fn]
        exact (hdw.hasFDerivAt.add hdo.hasFDerivAt).fderiv
      rw [hfd_add, hsum_eq x, add_apply]
      have hrew : (fderiv ℝ w x (‖x‖⁻¹ • x) +
            fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x (‖x‖⁻¹ • x)) +
            Complex.I * ((ξ / c : ℝ) : ℂ) * (w x + outgoingHelmholtzKernel c x 0 ξ) =
          (fderiv ℝ w x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * w x) +
            (fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x (‖x‖⁻¹ • x) +
              Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x 0 ξ) := by ring
      rw [hrew]
      nlinarith [norm_add_le
        (fderiv ℝ w x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * w x)
        (fderiv ℝ (fun z ↦ outgoingHelmholtzKernel c z 0 ξ) x (‖x‖⁻¹ • x) +
          Complex.I * ((ξ / c : ℝ) : ℂ) * outgoingHelmholtzKernel c x 0 ξ), norm_nonneg x]
  · rw [isOpen_ball.interior_eq, mem_compl_iff, mem_ball_zero_iff, norm_single_zero_three]
    norm_num
  · rw [hw_sin]
    have hnorm : ‖(EuclideanSpace.single 0 (3 / 2 : ℝ) : E3)‖ = 3 / 2 := by
      rw [norm_single_zero_three]; norm_num
    have hsin : Real.sin (Real.pi * (3 / 2 : ℝ)) = -1 := by
      rw [show Real.pi * (3 / 2 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [hnorm, hsin]
    have hreal_ne : ((-1 / (2 * Real.pi * (3 / 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (by positivity))
    exact mul_ne_zero Complex.I_ne_zero hreal_ne

end SharpnessCounterexamples

end TauCeti

end
