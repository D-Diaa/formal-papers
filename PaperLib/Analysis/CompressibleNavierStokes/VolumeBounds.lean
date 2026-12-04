module

public import PaperLib.Analysis.CompressibleNavierStokes.UniformEntropy

import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Non-Cavitation and Volume Upper Bound

This module establishes time-horizon-uniform pointwise lower and upper bounds on the specific
volume `v` for any smooth slab solution `(v, u)` of the 1D unit-viscosity Lagrangian compressible
Navier–Stokes system on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`:

1. `uniform_volume_lower_bound`: strict positive lower bound `c_T ≤ v (t, x)` from the basic
   relative energy and Bresch–Desjardins entropy bounds.
2. `uniform_volume_upper_bound`: upper bound `v (t, x) ≤ C_T` via the ODE inequality
   `∂_t (h_x) + v^(α - γ) h_x ≤ v^(α - γ) ∂_t v` and the whole-line parabolic comparison principle.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti
open scoped ContDiff ENNReal

section VolumeBounds

/-- Every iterated derivative of a `C^∞` function is `C^∞`. -/
theorem contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

/-- Uniform `L^∞` bounds on all positive-order derivatives and on `u₀` itself for admissible
initial data `(v₀, u₀)`. -/
theorem exists_bounds_of_admissible_init {v_minus u_minus v_plus u_plus : ℝ} {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    (∀ k : ℕ, 1 ≤ k → ∃ M ≥ 0, ∀ x : ℝ,
      |iteratedDeriv k v₀ x| ≤ M ∧ |iteratedDeriv k u₀ x| ≤ M) ∧
    (∃ M₀ ≥ 0, ∀ x : ℝ, |u₀ x| ≤ M₀) := by
  rcases hinit with ⟨_, _, hv₀_cd, hu₀_cd, _, _, hu₀_hl, hd₀_lp⟩
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hv_cd : ContDiff ℝ 1 (iteratedDeriv k v₀) :=
      (contDiff_iteratedDeriv_infty hv₀_cd k).of_le (by simp)
    have hu_cd : ContDiff ℝ 1 (iteratedDeriv k u₀) :=
      (contDiff_iteratedDeriv_infty hu₀_cd k).of_le (by simp)
    have hdv : MemLp (deriv (iteratedDeriv k v₀)) 2 volume := by
      have heq : deriv (iteratedDeriv k v₀) = iteratedDeriv (k + 1) v₀ := by
        ext x; rw [iteratedDeriv_succ]
      rw [heq]; exact (hd₀_lp (k + 1) (by omega)).1
    have hdu : MemLp (deriv (iteratedDeriv k u₀)) 2 volume := by
      have heq : deriv (iteratedDeriv k u₀) = iteratedDeriv (k + 1) u₀ := by
        ext x; rw [iteratedDeriv_succ]
      rw [heq]; exact (hd₀_lp (k + 1) (by omega)).2.2.1
    let Mv : ℝ := Real.sqrt (∫ y : ℝ, iteratedDeriv k v₀ y ^ 2) +
      Real.sqrt (∫ y : ℝ, deriv (iteratedDeriv k v₀) y ^ 2)
    let Mu : ℝ := Real.sqrt (∫ y : ℝ, iteratedDeriv k u₀ y ^ 2) +
      Real.sqrt (∫ y : ℝ, deriv (iteratedDeriv k u₀) y ^ 2)
    refine ⟨max Mv Mu, le_trans (by dsimp only [Mv]; positivity) (le_max_left _ _), fun x ↦ ?_⟩
    exact ⟨(abs_le_sqrt_integral_sq_add_sqrt_deriv hv_cd (hd₀_lp k hk).1 hdv x).trans
      (le_max_left _ _),
      (abs_le_sqrt_integral_sq_add_sqrt_deriv hu_cd (hd₀_lp k hk).2.2.1 hdu x).trans
      (le_max_right _ _)⟩
  · let U : ℝ → ℝ := transitionProfile u_minus u_plus
    have hf_cd : ContDiff ℝ 1 (fun x ↦ u₀ x - U x) :=
      (hu₀_cd.sub (contDiff_transitionProfile u_minus u_plus)).of_le (by simp)
    have hf_l2 : MemLp (fun x ↦ u₀ x - U x) 2 volume :=
      (matchesHalfLineLp_two_iff_memLp_sub_transitionProfile.1 hu₀_hl)
    obtain ⟨MU', hMU'_nn, hMU'_bd⟩ := exists_bound_deriv_transitionProfile u_minus u_plus
    have hU'_l2 : MemLp (deriv U) 2 volume :=
      memLp_two_of_support_Icc (R_s := 1) (C := MU')
        ((contDiff_infty_iff_deriv.1 (contDiff_transitionProfile u_minus u_plus)).2.continuous)
        (fun x _ ↦ hMU'_bd x)
        (fun x hx ↦ deriv_transitionProfile_eq_zero_of_one_lt_abs u_minus u_plus <| by
          rcases not_and_or.1 hx with h1 | h2
          · push Not at h1; exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
          · push Not at h2; exact lt_of_lt_of_le h2 (le_abs_self x))
    have hdf_eq : deriv (fun x ↦ u₀ x - U x) = fun x ↦ iteratedDeriv 1 u₀ x - deriv U x := by
      ext x
      rw [deriv_fun_sub (hu₀_cd.differentiable (by simp) x)
        ((contDiff_transitionProfile u_minus u_plus).differentiable (by simp) x), iteratedDeriv_one]
    have hdf_l2 : MemLp (deriv (fun x ↦ u₀ x - U x)) 2 volume := by
      rw [hdf_eq]; exact (hd₀_lp 1 le_rfl).2.2.1.sub hU'_l2
    let C_sub : ℝ := Real.sqrt (∫ y : ℝ, (u₀ y - U y) ^ 2) +
      Real.sqrt (∫ y : ℝ, deriv (fun z ↦ u₀ z - U z) y ^ 2)
    let M_U : ℝ := max |u_minus| |u_plus|
    refine ⟨C_sub + M_U, add_nonneg (by dsimp only [C_sub]; positivity)
      (le_trans (abs_nonneg _) (le_max_left _ _)), fun x ↦ ?_⟩
    have h1 : |u₀ x - U x| ≤ C_sub :=
      abs_le_sqrt_integral_sq_add_sqrt_deriv hf_cd hf_l2 hdf_l2 x
    have h2 : |U x| ≤ M_U := abs_transitionProfile_le u_minus u_plus x
    have htri : |u₀ x| ≤ |u₀ x - U x| + |U x| := by
      simpa only [sub_add_cancel] using abs_add_le (u₀ x - U x) (U x)
    linarith

/-- Unpacks the basic energy and BD entropy integrals on a smooth slab into individual bounds on
`∫ Q_γ(v | V)`, `∫ (u - U)^2`, `∫ (h - U)^2`, and the viscous dissipation integral. -/
theorem slab_energy_components_le
    {γ α v_minus u_minus v_plus u_plus T₁ M_E : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hv_m : 0 < v_minus) (hv_p : 0 < v_plus)
    (hT₁ : 0 < T₁) {v u : ℝ × ℝ → ℝ}
    (hsol : IsSmoothSlabSolution γ α 0 T₁ v u)
    (hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u)
    {t : ℝ} (ht : t ∈ Icc 0 T₁)
    (hE1 : (∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
        (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2) ≤ M_E)
    (hEbd : (∫ x : ℝ, (1 / 2) * (bdEffectiveVelocity γ α 1 v u (t, x) -
          eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) +
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
        γ ^ 2 * v (s, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (s, z)) x ^ 2) ≤ M_E) :
    Integrable (fun x : ℝ ↦
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) volume ∧
      (∫ x : ℝ, relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) ≤ M_E ∧
      MemLp (fun x : ℝ ↦ u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ 2 * M_E ∧
      MemLp (fun x : ℝ ↦ bdEffectiveVelocity γ α 1 v u (t, x) -
        eulerianRefVel u_minus u_plus v u (t, x)) 2 volume ∧
      (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
        eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) ≤ 2 * M_E ∧
      (∫ s in (0 : ℝ)..t, ∫ x : ℝ,
        (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2) ≤ M_E := by
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, hmass, _⟩
  obtain ⟨B_s, _, hB_bd⟩ := hM 0
  have hu_bd : ∀ s ∈ Icc 0 T₁, ∀ x, |u (s, x)| ≤ B_s := fun s hs x ↦ by
    simpa only [iteratedDeriv_zero] using (hB_bd s hs x).2
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hvs_pos : 0 < min v_minus v_plus := lt_min hv_m hv_p
  have hv_pos : ∀ s ∈ Icc 0 T₁, ∀ x, 0 < v (s, x) := fun s hs x ↦
    lt_of_lt_of_le hc_s (hv_bd s hs x).1
  have hV_mem : ∀ q, eulerianRefVol v_minus v_plus v u q ∈
      Icc (min v_minus v_plus) (max v_minus v_plus) := fun q ↦
    transitionProfile_mem_Icc v_minus v_plus (eulerianCoord v u q)
  have hV_pos : ∀ q, 0 < eulerianRefVol v_minus v_plus v u q := fun q ↦
    lt_of_lt_of_le hvs_pos (hV_mem q).1
  obtain ⟨K_ref, _, hKref_bd⟩ :=
    slab_eulerian_ref_memLp hγ hα hT₁ hc_s hv_cd hu_cd hv_bd hu_bd hadm
  have hv_sl := contDiff_snd_slice_slab hv_cd ht
  have hy_sl : Continuous (fun x ↦ eulerianCoord v u (t, x)) :=
    (continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
  have hV_c : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x)) :=
    (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
  have hQ_cont : Continuous (fun x ↦
      relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) := by
    have h1 : Continuous (fun x ↦ v (t, x) ^ (1 - γ) / (γ - 1)) :=
      (hv_sl.continuous.rpow_const fun x ↦ Or.inl (hv_pos t ht x).ne').div_const _
    have h2 : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (1 - γ) / (γ - 1)) :=
      (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').div_const _
    have h3 : Continuous (fun x ↦ eulerianRefVol v_minus v_plus v u (t, x) ^ (-γ) *
        (v (t, x) - eulerianRefVol v_minus v_plus v u (t, x))) :=
      (hV_c.rpow_const fun x ↦ Or.inl (hV_pos (t, x)).ne').mul (hv_sl.continuous.sub hV_c)
    exact (h1.sub h2).add h3
  let a_min : ℝ := min c_s (min v_minus v_plus)
  have hamin_pos : 0 < a_min := lt_min hc_s hvs_pos
  have hQ_int : Integrable (fun x ↦
      relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) volume := by
    refine (((hKref_bd t ht).1.integrable_sq).const_mul ((1 / 2) * γ * a_min ^ (-γ - 1))).mono'
      hQ_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x)))]
    exact relativePotential_le_quadratic_of_ge hγ hamin_pos
      ((min_le_left _ _).trans (hv_bd t ht x).1) ((min_le_right _ _).trans (hV_mem (t, x)).1)
  have huU_mem := (hKref_bd t ht).2.2.1
  have hhU_mem := (hKref_bd t ht).2.2.2.2.1
  have hD1_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
      (1 / 2) * γ * v (s, x) ^ (-α - 1) * deriv (fun z ↦ u (s, z)) x ^ 2 := by
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ integral_nonneg fun x ↦ ?_
    have hvs := hv_pos s ⟨hs.1, hs.2.trans ht.2⟩ x
    positivity
  have hDbd_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ x : ℝ,
      γ ^ 2 * v (s, x) ^ (-γ - α - 2) * deriv (fun z ↦ v (s, z)) x ^ 2 := by
    refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ integral_nonneg fun x ↦ ?_
    have hvs := hv_pos s ⟨hs.1, hs.2.trans ht.2⟩ x
    positivity
  have hE1_nn : 0 ≤ ∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
      relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x)) :=
    integral_nonneg fun x ↦
      add_nonneg (by positivity) (relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x)))
  have hQ_nn : 0 ≤ ∫ x : ℝ,
      relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x)) :=
    integral_nonneg fun x ↦ relativePotential_nonneg hγ (hv_pos t ht x) (hV_pos (t, x))
  have hsplit1 : (∫ x : ℝ, (1 / 2) * (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) =
      (1 / 2) * (∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) +
        (∫ x : ℝ, relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) := by
    rw [integral_add (huU_mem.integrable_sq.const_mul (1 / 2)) hQ_int, integral_const_mul]
  have hsplit_bd : (∫ x : ℝ, (1 / 2) * (bdEffectiveVelocity γ α 1 v u (t, x) -
          eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 +
        relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) =
      (1 / 2) * (∫ x : ℝ, (bdEffectiveVelocity γ α 1 v u (t, x) -
          eulerianRefVel u_minus u_plus v u (t, x)) ^ 2) +
        (∫ x : ℝ, relativePotential γ (v (t, x)) (eulerianRefVol v_minus v_plus v u (t, x))) := by
    rw [integral_add (hhU_mem.integrable_sq.const_mul (1 / 2)) hQ_int, integral_const_mul]
  have hu_sq_nn : 0 ≤ ∫ x : ℝ, (u (t, x) - eulerianRefVel u_minus u_plus v u (t, x)) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hQ_int, by linarith, huU_mem, by linarith, hhU_mem, by linarith, by linarith⟩

/-- Uniform strictly positive lower bound `c_T ≤ v (t, x)` (non-cavitation) over all smooth slab
solutions `(v, u)` on `[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`. -/
theorem uniform_volume_lower_bound
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c_T > 0,
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁, ∀ x : ℝ, c_T ≤ v (t, x) := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have hv_m : 0 < v_minus := hinit.1
  have hv_p : 0 < v_plus := hinit.2.1
  obtain ⟨M_E, hME_nn, hME_bd⟩ := uniform_energy_and_bd_bounds hγ hα hαγ hT hinit
  let v_star : ℝ := min v_minus v_plus
  have hvs_pos : 0 < v_star := lt_min hv_m hv_p
  let K_low : ℝ := (γ - 1) * M_E + γ * v_star ^ (1 - γ)
  have hKlow_pos : 0 < K_low := by
    dsimp only [K_low]
    have h1 : 0 ≤ (γ - 1) * M_E := by positivity
    have h2 : 0 < γ * v_star ^ (1 - γ) := by positivity
    linarith
  let c_1 : ℝ := K_low ^ (1 / (1 - γ))
  have hc1_pos : 0 < c_1 := Real.rpow_pos_of_pos hKlow_pos _
  let K_α : ℝ := c_1 ^ (-α) + 1 / 2 + 4 * (α / γ) ^ 2 * M_E
  have hKα_pos : 0 < K_α := by
    dsimp only [K_α]
    have h1 : 0 < c_1 ^ (-α) := Real.rpow_pos_of_pos hc1_pos _
    have h2 : 0 ≤ 4 * (α / γ) ^ 2 * M_E := by positivity
    linarith
  let c_T : ℝ := K_α ^ (-1 / α)
  refine ⟨c_T, Real.rpow_pos_of_pos hKα_pos _, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0 t ht x
  have hadm : SlabAdmissible v_minus u_minus v_plus u_plus 0 T₁ v u := by
    rcases hinit with ⟨_, _, _, _, _, hv₀_hl, hu₀_hl, hd₀_lp⟩
    refine propagate_slab_admissibility hγ_pos hα hv_m hv_p hT₁ hsol
      (by simpa only [hv0] using hv₀_hl) (by simpa only [hu0] using hu₀_hl) fun k hk ↦ ?_
    have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
    have hu_eq : (fun y ↦ u (0, y)) = u₀ := funext hu0
    rw [hv_eq, hu_eq]
    exact ⟨(hd₀_lp k hk).1, (hd₀_lp k hk).2.2.1⟩
  have hME_t := hME_bd hT₁ hT₁_le hsol hv0 hu0 t ht
  obtain ⟨hQ_int, hQ_le, huU_mem, huU_le, hhU_mem, hhU_le, _⟩ :=
    slab_energy_components_le hγ hα hv_m hv_p hT₁ hsol hadm ht hME_t.1 hME_t.2
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, hmass, _⟩
  obtain ⟨B_s, _, hB_bd⟩ := hM 0
  have hu_bd : ∀ s ∈ Icc 0 T₁, ∀ y, |u (s, y)| ≤ B_s := fun s hs y ↦ by
    simpa only [iteratedDeriv_zero] using (hB_bd s hs y).2
  have hv_pos : ∀ y, 0 < v (t, y) := fun y ↦ lt_of_lt_of_le hc_s (hv_bd t ht y).1
  have hv_sl := contDiff_snd_slice_slab hv_cd ht
  have hy_sl : Continuous (fun y ↦ eulerianCoord v u (t, y)) :=
    (continuousOn_eulerianCoord hT₁ hv_cd hu_cd hmass hu_bd).comp_continuous
      (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  have hV_c : Continuous (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y)) :=
    (contDiff_transitionProfile v_minus v_plus).continuous.comp hy_sl
  have hV_ge : ∀ y, v_star ≤ eulerianRefVol v_minus v_plus v u (t, y) := fun y ↦
    (transitionProfile_mem_Icc v_minus v_plus (eulerianCoord v u (t, y))).1
  have hV_pos : ∀ y, 0 < eulerianRefVol v_minus v_plus v u (t, y) := fun y ↦
    lt_of_lt_of_le hvs_pos (hV_ge y)
  have hQ_cont : Continuous (fun y ↦
      relativePotential γ (v (t, y)) (eulerianRefVol v_minus v_plus v u (t, y))) := by
    have h1 : Continuous (fun y ↦ v (t, y) ^ (1 - γ) / (γ - 1)) :=
      (hv_sl.continuous.rpow_const fun y ↦ Or.inl (hv_pos y).ne').div_const _
    have h2 : Continuous (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y) ^ (1 - γ) / (γ - 1)) :=
      (hV_c.rpow_const fun y ↦ Or.inl (hV_pos y).ne').div_const _
    have h3 : Continuous (fun y ↦ eulerianRefVol v_minus v_plus v u (t, y) ^ (-γ) *
        (v (t, y) - eulerianRefVol v_minus v_plus v u (t, y))) :=
      (hV_c.rpow_const fun y ↦ Or.inl (hV_pos y).ne').mul (hv_sl.continuous.sub hV_c)
    exact (h1.sub h2).add h3
  have hz₀_ex : ∃ z₀ ∈ Icc x (x + 1),
      relativePotential γ (v (t, z₀)) (eulerianRefVol v_minus v_plus v u (t, z₀)) ≤ M_E := by
    by_contra hno
    push Not at hno
    obtain ⟨z_m, hzm_mem, hzm_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith : x ≤ x + 1)) hQ_cont.continuousOn
    set m := relativePotential γ (v (t, z_m)) (eulerianRefVol v_minus v_plus v u (t, z_m))
    have hm_gt : M_E < m := hno z_m hzm_mem
    have hset_le : ∫ z in Icc x (x + 1), m ≤
        ∫ z in Icc x (x + 1),
          relativePotential γ (v (t, z)) (eulerianRefVol v_minus v_plus v u (t, z)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hQ_int.integrableOn
        measurableSet_Icc fun z hz ↦ hzm_min hz
    have hconst : ∫ _ in Icc x (x + 1), m = m := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have hle_all : ∫ z in Icc x (x + 1),
          relativePotential γ (v (t, z)) (eulerianRefVol v_minus v_plus v u (t, z)) ≤
        ∫ z : ℝ, relativePotential γ (v (t, z)) (eulerianRefVol v_minus v_plus v u (t, z)) :=
      setIntegral_le_integral hQ_int
        (Eventually.of_forall fun z ↦ relativePotential_nonneg hγ (hv_pos z) (hV_pos z))
    linarith
  obtain ⟨z₀, hz₀_mem, hz₀_Q⟩ := hz₀_ex
  have hz₀_ge : c_1 ≤ v (t, z₀) := by
    set vz := v (t, z₀)
    set Vz := eulerianRefVol v_minus v_plus v u (t, z₀)
    have hvz_pos : 0 < vz := hv_pos z₀
    have hVz_pos : 0 < Vz := hV_pos z₀
    have hVz_pow : Vz ^ (-γ) * Vz = Vz ^ (1 - γ) := by
      rw [← Real.rpow_add_one hVz_pos.ne']
      congr 1; ring
    have hQ_eq : relativePotential γ vz Vz =
        vz ^ (1 - γ) / (γ - 1) + Vz ^ (-γ) * vz - (γ / (γ - 1)) * Vz ^ (1 - γ) := by
      rw [relativePotential_apply]
      have hne : γ - 1 ≠ 0 := hγ1_pos.ne'
      have h1 : Vz ^ (-γ) * (vz - Vz) = Vz ^ (-γ) * vz - Vz ^ (1 - γ) := by
        rw [mul_sub, hVz_pow]
      rw [h1]
      field_simp [hne]
      ring
    have hVz_le : Vz ^ (1 - γ) ≤ v_star ^ (1 - γ) :=
      Real.rpow_le_rpow_of_nonpos hvs_pos (hV_ge z₀) (by linarith)
    have hterm_pos : 0 ≤ Vz ^ (-γ) * vz := by positivity
    have hpow_le : vz ^ (1 - γ) ≤ K_low := by
      have hdiv : vz ^ (1 - γ) / (γ - 1) ≤ M_E + (γ / (γ - 1)) * v_star ^ (1 - γ) := by
        have hm := mul_le_mul_of_nonneg_left hVz_le (show 0 ≤ γ / (γ - 1) by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hγ1_pos.le
      have hne : γ - 1 ≠ 0 := hγ1_pos.ne'
      have hlhs : (γ - 1) * (vz ^ (1 - γ) / (γ - 1)) = vz ^ (1 - γ) := by field_simp [hne]
      have hrhs : (γ - 1) * (M_E + (γ / (γ - 1)) * v_star ^ (1 - γ)) = K_low := by
        dsimp only [K_low]; field_simp [hne]
      linarith
    have hraise := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hvz_pos (1 - γ)) hpow_le
      (show 1 / (1 - γ) ≤ 0 by exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    have hcancel : (vz ^ (1 - γ)) ^ (1 / (1 - γ)) = vz := by
      rw [← Real.rpow_mul hvz_pos.le, mul_one_div_cancel (show (1 - γ : ℝ) ≠ 0 by linarith),
        Real.rpow_one]
    rwa [hcancel] at hraise
  let φ : ℝ → ℝ := fun z ↦ v (t, z) ^ (-α)
  have hφ_hd : ∀ z, HasDerivAt φ
      ((α / γ) * ((bdEffectiveVelocity γ α 1 v u (t, z) -
          eulerianRefVel u_minus u_plus v u (t, z)) -
        (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)))) z := fun z ↦ by
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) z) z :=
      (hv_sl.differentiable (by simp) z).hasDerivAt
    have hr := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos z).ne') (p := -α)).comp z hdv
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) (v := v) hγ_pos.ne' hα.ne' u
      (p := (t, z)) (Eventually.of_forall hv_pos) (hv_sl.differentiable (by simp) z)
    refine hr.congr_deriv ?_
    rw [hbd, one_mul]
    have hγ_ne : γ ≠ 0 := hγ_pos.ne'
    field_simp [hγ_ne]
    ring
  have hφ'_eq : ∀ z, deriv φ z =
      (α / γ) * ((bdEffectiveVelocity γ α 1 v u (t, z) -
          eulerianRefVel u_minus u_plus v u (t, z)) -
        (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z))) := fun z ↦ (hφ_hd z).deriv
  have hφ'_cont : Continuous (deriv φ) := by
    have hcd : ContDiff ℝ ∞ φ := hv_sl.rpow_const_of_ne fun z ↦ (hv_pos z).ne'
    exact (contDiff_infty_iff_deriv.1 hcd).2.continuous
  have hφ'_sq_int : Integrable (fun z ↦ deriv φ z ^ 2) volume := by
    have hmem : MemLp (deriv φ) 2 volume := by
      have heq : deriv φ = fun z ↦ (α / γ) * ((bdEffectiveVelocity γ α 1 v u (t, z) -
          eulerianRefVel u_minus u_plus v u (t, z)) -
          (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z))) := funext hφ'_eq
      rw [heq]
      exact (hhU_mem.sub huU_mem).const_mul (α / γ)
    exact hmem.integrable_sq
  have hφ'_sq_le : (∫ z : ℝ, deriv φ z ^ 2) ≤ 8 * (α / γ) ^ 2 * M_E := by
    have hdom : Integrable (fun z ↦ 2 * (α / γ) ^ 2 *
        ((bdEffectiveVelocity γ α 1 v u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2 +
          (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2)) volume :=
      (hhU_mem.integrable_sq.add huU_mem.integrable_sq).const_mul _
    have hpt : ∀ z, deriv φ z ^ 2 ≤ 2 * (α / γ) ^ 2 *
        ((bdEffectiveVelocity γ α 1 v u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2 +
          (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2) := fun z ↦ by
      rw [hφ'_eq z, mul_pow]
      set a := bdEffectiveVelocity γ α 1 v u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)
      set b := u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)
      have hsq : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg (α / γ))
      linarith
    calc
      ∫ z : ℝ, deriv φ z ^ 2 ≤ ∫ z : ℝ, 2 * (α / γ) ^ 2 *
          ((bdEffectiveVelocity γ α 1 v u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2 +
            (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2) :=
        integral_mono hφ'_sq_int hdom hpt
      _ = 2 * (α / γ) ^ 2 *
          ((∫ z : ℝ, (bdEffectiveVelocity γ α 1 v u (t, z) -
              eulerianRefVel u_minus u_plus v u (t, z)) ^ 2) +
            (∫ z : ℝ, (u (t, z) - eulerianRefVel u_minus u_plus v u (t, z)) ^ 2)) := by
        rw [integral_const_mul, integral_add hhU_mem.integrable_sq huU_mem.integrable_sq]
      _ ≤ 2 * (α / γ) ^ 2 * (2 * M_E + 2 * M_E) :=
        mul_le_mul_of_nonneg_left (add_le_add hhU_le huU_le) (by positivity)
      _ = 8 * (α / γ) ^ 2 * M_E := by ring
  have hftc : ∫ z in x..z₀, deriv φ z = φ z₀ - φ x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hφ_hd z).congr_deriv (hφ'_eq z).symm)
      (hφ'_cont.intervalIntegrable x z₀)
  have hdiff_le : φ x - φ z₀ ≤ 1 / 2 + 4 * (α / γ) ^ 2 * M_E := by
    have h1 : φ x - φ z₀ ≤ ∫ z in x..z₀, |deriv φ z| := by
      have habs : |∫ z in x..z₀, deriv φ z| ≤ ∫ z in x..z₀, |deriv φ z| :=
        intervalIntegral.abs_integral_le_integral_abs hz₀_mem.1
      rw [hftc] at habs
      linarith [neg_abs_le (φ z₀ - φ x)]
    have h2 : ∫ z in x..z₀, |deriv φ z| ≤ ∫ z in x..z₀, ((1 / 2 : ℝ) + (1 / 2) * deriv φ z ^ 2) :=
      intervalIntegral.integral_mono_on hz₀_mem.1 (hφ'_cont.abs.intervalIntegrable x z₀)
        ((continuous_const.add (continuous_const.mul (hφ'_cont.pow 2))).intervalIntegrable x z₀)
        fun z _ ↦ by nlinarith [sq_nonneg (1 - |deriv φ z|), sq_abs (deriv φ z)]
    have h3 : ∫ z in x..z₀, ((1 / 2 : ℝ) + (1 / 2) * deriv φ z ^ 2) =
        (1 / 2) * (z₀ - x) + (1 / 2) * ∫ z in x..z₀, deriv φ z ^ 2 := by
      rw [intervalIntegral.integral_add (f := fun _ ↦ (1 / 2 : ℝ))
        (g := fun z ↦ (1 / 2) * deriv φ z ^ 2)
        (continuous_const.intervalIntegrable x z₀)
        (((hφ'_cont.pow 2).const_mul (1 / 2)).intervalIntegrable x z₀),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    have h4 : ∫ z in x..z₀, deriv φ z ^ 2 ≤ ∫ z : ℝ, deriv φ z ^ 2 := by
      rw [intervalIntegral.integral_of_le hz₀_mem.1]
      exact setIntegral_le_integral hφ'_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith [hz₀_mem.2]
  have hφz₀_le : φ z₀ ≤ c_1 ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hc1_pos hz₀_ge (by linarith)
  have hφx_le : v (t, x) ^ (-α) ≤ K_α := by
    dsimp only [K_α, φ] at *
    linarith
  have hraise := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hv_pos x) (-α)) hφx_le
    (show -1 / α ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hα.le)
  have hcancel : (v (t, x) ^ (-α)) ^ (-1 / α) = v (t, x) := by
    rw [← Real.rpow_mul (hv_pos x).le]
    have hne : α ≠ 0 := hα.ne'
    have hexp : (-α) * (-1 / α) = 1 := by field_simp [hne]
    rw [hexp, Real.rpow_one]
  rwa [hcancel] at hraise

/-- Uniform upper bound `v (t, x) ≤ C_T` over all smooth slab solutions `(v, u)` on
`[0, T₁] × ℝ` (`0 < T₁ ≤ T`) with admissible initial data `(v₀, u₀)`. -/
theorem uniform_volume_upper_bound
    {γ α v_minus u_minus v_plus u_plus T : ℝ}
    (hγ : 1 < γ) (hα : 0 < α) (hαγ : α ≤ γ) (hT : 0 < T)
    {v₀ u₀ : ℝ → ℝ}
    (hinit : IsAdmissibleLagrangianNSInitialData v_minus u_minus v_plus u_plus v₀ u₀) :
    ∃ c_T > 0, ∃ C_T > 0,
      ∀ {T₁ : ℝ} {v u : ℝ × ℝ → ℝ},
        0 < T₁ → T₁ ≤ T →
        IsSmoothSlabSolution γ α 0 T₁ v u →
        (∀ x, v (0, x) = v₀ x) →
        (∀ x, u (0, x) = u₀ x) →
        ∀ t ∈ Icc 0 T₁, ∀ x : ℝ, c_T ≤ v (t, x) ∧ v (t, x) ≤ C_T := by
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨c_T, hcT_pos, hcT_bd⟩ := uniform_volume_lower_bound hγ hα hαγ hT hinit
  obtain ⟨hd₀_bd, _⟩ := exists_bounds_of_admissible_init hinit
  obtain ⟨M_10, hM10_nn, hM10_bd⟩ := hd₀_bd 1 le_rfl
  obtain ⟨M_20, hM20_nn, hM20_bd⟩ := hd₀_bd 2 (by omega)
  rcases hinit with ⟨_, _, hv₀_cd, hu₀_cd, ⟨c₀, hc₀_pos, C₀, hC₀_pos, hv₀_bd⟩, _, _, _⟩
  let K_q : ℝ := c_T ^ (α - γ)
  have hKq_pos : 0 < K_q := Real.rpow_pos_of_pos hcT_pos _
  let H₁ : ℝ := M_10 + γ * c₀ ^ (-α - 1) * M_20 + γ * (α + 1) * c₀ ^ (-α - 2) * M_10 ^ 2
  have hH1_nn : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  let C_T : ℝ := (C₀ + H₁ / K_q) * Real.exp (K_q * T)
  have hCT_pos : 0 < C_T := by
    dsimp only [C_T]
    have h1 : 0 < C₀ + H₁ / K_q := by positivity
    positivity
  refine ⟨c_T, hcT_pos, C_T, hCT_pos, ?_⟩
  intro T₁ v u hT₁ hT₁_le hsol hv0 hu0
  have hv_lo : ∀ t ∈ Icc 0 T₁, ∀ x, c_T ≤ v (t, x) := hcT_bd hT₁ hT₁_le hsol hv0 hu0
  rcases hsol with ⟨hv_cd, hu_cd, ⟨c_s, hc_s, C_s, _, hv_bd⟩, hM, hmass, hmom⟩
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := hM 1
  have hv_pos : ∀ t ∈ Icc 0 T₁, ∀ x, 0 < v (t, x) := fun t ht x ↦
    lt_of_lt_of_le hc_s (hv_bd t ht x).1
  let h_eff : ℝ × ℝ → ℝ := bdEffectiveVelocity γ α 1 v u
  have hh_eq : ∀ q ∈ Icc 0 T₁ ×ˢ (univ : Set ℝ),
      h_eff q = u q - γ * v q ^ (-α - 1) * iteratedDeriv 1 (fun y ↦ v (q.1, y)) q.2 := by
    intro q hq
    have hv_sl := contDiff_snd_slice_slab hv_cd hq.1
    have hbd := bdEffectiveVelocity_eq_sub_rpow_deriv (ν := 1) hγ_pos.ne' hα.ne' u
      (p := q) (Eventually.of_forall fun y ↦ hv_pos q.1 hq.1 y)
      (hv_sl.differentiable (by simp) q.2)
    simpa only [h_eff, one_mul, iteratedDeriv_one] using hbd
  have hh_cd : ContDiffOn ℝ ∞ h_eff (Icc 0 T₁ ×ˢ univ) := by
    have hv1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 1
    have hr := contDiffOn_rpow_of_pos hv_cd (fun q hq ↦ hv_pos q.1 hq.1 q.2) (-α - 1)
    exact (hu_cd.sub ((contDiffOn_const.mul hr).mul hv1)).congr hh_eq
  have hhx_eq : ∀ t ∈ Icc 0 T₁, ∀ x,
      deriv (fun y ↦ h_eff (t, y)) x =
        deriv (fun y ↦ u (t, y)) x -
        γ * v (t, x) ^ (-α - 1) * deriv (deriv (fun y ↦ v (t, y))) x +
        γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x ^ 2 := by
    intro t ht x
    have hv_sl := contDiff_snd_slice_slab hv_cd ht
    have hu_sl := contDiff_snd_slice_slab hu_cd ht
    have heq_t : (fun y ↦ h_eff (t, y)) =
        fun y ↦ u (t, y) - γ * v (t, y) ^ (-α - 1) * deriv (fun z ↦ v (t, z)) y := by
      ext y; simpa only [iteratedDeriv_one] using hh_eq (t, y) ⟨ht, mem_univ y⟩
    rw [heq_t]
    have hdu : HasDerivAt (fun y ↦ u (t, y)) (deriv (fun y ↦ u (t, y)) x) x :=
      (hu_sl.differentiable (by simp) x).hasDerivAt
    have hdv : HasDerivAt (fun y ↦ v (t, y)) (deriv (fun y ↦ v (t, y)) x) x :=
      (hv_sl.differentiable (by simp) x).hasDerivAt
    have hdv2 : HasDerivAt (fun y ↦ deriv (fun z ↦ v (t, z)) y)
        (deriv (deriv (fun y ↦ v (t, y))) x) x :=
      ((contDiff_infty_iff_deriv.1 hv_sl).2.differentiable (by simp) x).hasDerivAt
    have hr : HasDerivAt (fun y ↦ γ * v (t, y) ^ (-α - 1))
        (γ * ((-α - 1) * v (t, x) ^ (-α - 1 - 1) * deriv (fun y ↦ v (t, y)) x)) x := by
      simpa only [Function.comp_def] using
        ((Real.hasDerivAt_rpow_const (Or.inl (hv_pos t ht x).ne') (p := -α - 1)).comp
          x hdv).const_mul γ
    have hall := hdu.fun_sub (hr.fun_mul hdv2)
    rw [hall.deriv, show (-α - 1 - 1 : ℝ) = -α - 2 by ring]
    ring
  have hhx_0_le : ∀ x, deriv (fun y ↦ h_eff (0, y)) x ≤ H₁ := by
    intro x
    rw [hhx_eq 0 (left_mem_Icc.2 hT₁.le) x]
    have hv_eq : (fun y ↦ v (0, y)) = v₀ := funext hv0
    have hu_eq : (fun y ↦ u (0, y)) = u₀ := funext hu0
    rw [hv_eq, hu_eq, hv0 x]
    have hv0_lo : c₀ ≤ v₀ x := (hv₀_bd x).1
    have hv0_p : 0 < v₀ x := lt_of_lt_of_le hc₀_pos hv0_lo
    have hu1 : deriv u₀ x ≤ M_10 := by
      have h := (hM10_bd x).2; rw [iteratedDeriv_one] at h; exact (le_abs_self _).trans h
    have hv1_abs : |deriv v₀ x| ≤ M_10 := by
      have h := (hM10_bd x).1; rwa [iteratedDeriv_one] at h
    have hv2_abs : |deriv (deriv v₀) x| ≤ M_20 := by
      have h := (hM20_bd x).1; rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
    have ht2 : -(γ * v₀ x ^ (-α - 1) * deriv (deriv v₀) x) ≤ γ * c₀ ^ (-α - 1) * M_20 := by
      have h1 : γ * v₀ x ^ (-α - 1) ≤ γ * c₀ ^ (-α - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀_pos hv0_lo (by linarith)) hγ_pos.le
      have h2 : |-(γ * v₀ x ^ (-α - 1) * deriv (deriv v₀) x)| ≤ γ * c₀ ^ (-α - 1) * M_20 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hγ_pos,
          abs_of_pos (Real.rpow_pos_of_pos hv0_p _)]
        exact mul_le_mul h1 hv2_abs (abs_nonneg _) (by positivity)
      exact (le_abs_self _).trans h2
    have ht3 : γ * (α + 1) * v₀ x ^ (-α - 2) * deriv v₀ x ^ 2 ≤
        γ * (α + 1) * c₀ ^ (-α - 2) * M_10 ^ 2 := by
      have h1 : γ * (α + 1) * v₀ x ^ (-α - 2) ≤ γ * (α + 1) * c₀ ^ (-α - 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc₀_pos hv0_lo (by linarith)) (by positivity)
      have h2 : deriv v₀ x ^ 2 ≤ M_10 ^ 2 := by
        rw [← sq_abs (deriv v₀ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hv1_abs 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    dsimp only [H₁]; linarith
  let Ψ : ℝ → ℝ := fun y ↦ ∫ r in c_T..y, r ^ (α - γ)
  have hΨ_hd : ∀ y > 0, HasDerivAt Ψ (y ^ (α - γ)) y := fun y hy ↦ by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (α - γ)) (Ioi 0) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id (Or.inl (mem_Ioi.1 hr).ne')).continuousWithinAt
    have hsub : uIcc c_T y ⊆ Ioi 0 := by
      intro r hr
      exact lt_of_lt_of_le (lt_min hcT_pos hy) hr.1
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono hsub).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (hcont.continuousAt (Ioi_mem_nhds hy))
  have hΨ_nn : ∀ y, c_T ≤ y → 0 ≤ Ψ y := fun y hy ↦
    intervalIntegral.integral_nonneg hy fun r hr ↦
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hcT_pos hr.1) _).le
  have hΨ_le : ∀ y, c_T ≤ y → Ψ y ≤ K_q * y := fun y hy ↦ by
    have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (α - γ)) (uIcc c_T y) := fun r hr ↦
      (ContinuousAt.rpow_const continuousAt_id
        (Or.inl (lt_of_lt_of_le
          (lt_min hcT_pos (lt_of_lt_of_le hcT_pos hy)) hr.1).ne')).continuousWithinAt
    have h1 : Ψ y ≤ ∫ _ in c_T..y, K_q :=
      intervalIntegral.integral_mono_on hy hcont.intervalIntegrable intervalIntegrable_const
        fun r hr ↦ Real.rpow_le_rpow_of_nonpos hcT_pos hr.1 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith
  have hhx_le : ∀ t ∈ Icc 0 T₁, ∀ x, deriv (fun y ↦ h_eff (t, y)) x ≤ K_q * v (t, x) + H₁ := by
    intro t ht x
    let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, v (r, x) ^ (α - γ)
    let φ : ℝ → ℝ := fun s ↦ Real.exp (A s) * (deriv (fun y ↦ h_eff (s, y)) x - Ψ (v (s, x)))
    have hvx_cont : ContinuousOn (fun s ↦ v (s, x)) (Icc 0 T₁) :=
      hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩
    have hq_cont : ContinuousOn (fun s ↦ v (s, x) ^ (α - γ)) (Icc 0 T₁) := fun s hs ↦
      (hvx_cont s hs).rpow_const (Or.inl (hv_pos s hs x).ne')
    have hA_cont : ContinuousOn A (Icc 0 T₁) := by
      have hint : IntegrableOn (fun r ↦ v (r, x) ^ (α - γ)) (uIcc 0 T₁) volume := by
        rw [uIcc_of_le hT₁.le]; exact hq_cont.integrableOn_Icc
      simpa only [uIcc_of_le hT₁.le] using intervalIntegral.continuousOn_primitive_interval hint
    have hhx_cont : ContinuousOn (fun s ↦ deriv (fun y ↦ h_eff (s, y)) x) (Icc 0 T₁) := by
      have hcd1 := contDiffOn_iteratedDeriv_snd_of_contDiffOn hT₁ hh_cd 1
      have hc := hcd1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩
      simpa only [Function.comp_def, id_eq, iteratedDeriv_one] using hc
    have hΨ_cont : ContinuousOn Ψ (Ioi 0) := fun y hy ↦
      (hΨ_hd y (mem_Ioi.1 hy)).continuousAt.continuousWithinAt
    have hΨv_cont : ContinuousOn (fun s ↦ Ψ (v (s, x))) (Icc 0 T₁) :=
      hΨ_cont.comp hvx_cont fun s hs ↦ hv_pos s hs x
    have hφ_cont : ContinuousOn φ (Icc 0 T₁) :=
      (Real.continuous_exp.comp_continuousOn hA_cont).mul (hhx_cont.sub hΨv_cont)
    have hφ_hd : ∀ s ∈ Ioo 0 T₁, HasDerivAt φ
        (Real.exp (A s) * (γ * (α - γ) * v (s, x) ^ (-γ - 2) * deriv (fun y ↦ v (s, y)) x ^ 2 -
          v (s, x) ^ (α - γ) * Ψ (v (s, x)))) s := by
      intro s hs
      have hs_icc : s ∈ Icc 0 T₁ := Ioo_subset_Icc_self hs
      have hnhds : Icc 0 T₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have hA_d : HasDerivAt A (v (s, x) ^ (α - γ)) s := by
        have hint : IntervalIntegrable (fun r ↦ v (r, x) ^ (α - γ)) volume 0 s :=
          (hq_cont.mono (by
            rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
        exact intervalIntegral.integral_hasDerivAt_right hint
          ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hq_cont.continuousAt hnhds)
      have hv_d : HasDerivAt (fun r ↦ v (r, x)) (deriv (fun y ↦ u (s, y)) x) s := by
        have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 s hs_icc x
        simp only [iteratedDeriv_zero] at hdw
        rw [hmass s hs_icc x] at hdw
        exact hdw.hasDerivAt hnhds
      have hΨv_d : HasDerivAt (fun r ↦ Ψ (v (r, x)))
          (v (s, x) ^ (α - γ) * deriv (fun y ↦ u (s, y)) x) s := by
        simpa only [Function.comp_def] using (hΨ_hd (v (s, x)) (hv_pos s hs_icc x)).comp s hv_d
      have hhx_d : HasDerivAt (fun r ↦ deriv (fun y ↦ h_eff (r, y)) x)
          (γ * v (s, x) ^ (-γ - 1) * deriv (deriv (fun y ↦ v (s, y))) x -
            γ * (γ + 1) * v (s, x) ^ (-γ - 2) * deriv (fun y ↦ v (s, y)) x ^ 2) s := by
        have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hh_cd 1 s hs_icc x
        simp only [iteratedDeriv_one] at hdw
        have hht_eq : (fun y ↦ derivWithin (fun r ↦ h_eff (r, y)) (Icc 0 T₁) s) =
            fun y ↦ γ * v (s, y) ^ (-γ - 1) * deriv (fun z ↦ v (s, z)) y := by
          ext y
          have h1 := (hasDerivWithinAt_bdEffectiveVelocity_slab hγ_pos hα hT₁ hv_cd hu_cd hv_pos
            hmass hmom hs_icc y).derivWithin (uniqueDiffOn_Icc hT₁ s hs_icc)
          rw [show h_eff = bdEffectiveVelocity γ α 1 v u from rfl, h1]
          have hv_sl := contDiff_snd_slice_slab hv_cd hs_icc
          have hdv : HasDerivAt (fun z ↦ v (s, z)) (deriv (fun z ↦ v (s, z)) y) y :=
            (hv_sl.differentiable (by simp) y).hasDerivAt
          have hr := (Real.hasDerivAt_rpow_const (Or.inl (hv_pos s hs_icc y).ne') (p := -γ)).comp
            y hdv
          have hdr : deriv (fun z ↦ v (s, z) ^ (-γ)) y =
              (-γ) * v (s, y) ^ (-γ - 1) * deriv (fun z ↦ v (s, z)) y := by
            simpa only [Function.comp_def] using hr.deriv
          rw [hdr]; ring
        rw [hht_eq] at hdw
        have hv_sl := contDiff_snd_slice_slab hv_cd hs_icc
        have hdv : HasDerivAt (fun y ↦ v (s, y)) (deriv (fun y ↦ v (s, y)) x) x :=
          (hv_sl.differentiable (by simp) x).hasDerivAt
        have hdv2 : HasDerivAt (fun y ↦ deriv (fun z ↦ v (s, z)) y)
            (deriv (deriv (fun y ↦ v (s, y))) x) x :=
          ((contDiff_infty_iff_deriv.1 hv_sl).2.differentiable (by simp) x).hasDerivAt
        have hr : HasDerivAt (fun y ↦ γ * v (s, y) ^ (-γ - 1))
            (γ * ((-γ - 1) * v (s, x) ^ (-γ - 1 - 1) * deriv (fun y ↦ v (s, y)) x)) x := by
          simpa only [Function.comp_def] using
            ((Real.hasDerivAt_rpow_const (Or.inl (hv_pos s hs_icc x).ne')
              (p := -γ - 1)).comp x hdv).const_mul γ
        have hd_val : deriv (fun y ↦ γ * v (s, y) ^ (-γ - 1) * deriv (fun z ↦ v (s, z)) y) x =
            γ * v (s, x) ^ (-γ - 1) * deriv (deriv (fun y ↦ v (s, y))) x -
              γ * (γ + 1) * v (s, x) ^ (-γ - 2) * deriv (fun y ↦ v (s, y)) x ^ 2 := by
          rw [(hr.fun_mul hdv2).deriv, show (-γ - 1 - 1 : ℝ) = -γ - 2 by ring]
          ring
        rw [hd_val] at hdw
        exact hdw.hasDerivAt hnhds
      have hcomb := (hA_d.exp).fun_mul (hhx_d.fun_sub hΨv_d)
      refine hcomb.congr_deriv ?_
      rw [hhx_eq s hs_icc x]
      have hp1 : v (s, x) ^ (α - γ) * v (s, x) ^ (-α - 1) = v (s, x) ^ (-γ - 1) := by
        rw [← Real.rpow_add (hv_pos s hs_icc x)]; congr 1; ring
      have hp2 : v (s, x) ^ (α - γ) * v (s, x) ^ (-α - 2) = v (s, x) ^ (-γ - 2) := by
        rw [← Real.rpow_add (hv_pos s hs_icc x)]; congr 1; ring
      set E := Real.exp (A s)
      set vs := v (s, x)
      set ux := deriv (fun y ↦ u (s, y)) x
      set vx := deriv (fun y ↦ v (s, y)) x
      set vxx := deriv (deriv (fun y ↦ v (s, y))) x
      set q := vs ^ (α - γ)
      have hrw1 : q * (γ * vs ^ (-α - 1) * vxx) = γ * vs ^ (-γ - 1) * vxx := by
        calc
          q * (γ * vs ^ (-α - 1) * vxx) = γ * (q * vs ^ (-α - 1)) * vxx := by ring
          _ = γ * vs ^ (-γ - 1) * vxx := by rw [hp1]
      have hrw2 : q * (γ * (α + 1) * vs ^ (-α - 2) * vx ^ 2) =
          γ * (α + 1) * vs ^ (-γ - 2) * vx ^ 2 := by
        calc
          q * (γ * (α + 1) * vs ^ (-α - 2) * vx ^ 2) =
              γ * (α + 1) * (q * vs ^ (-α - 2)) * vx ^ 2 := by ring
          _ = γ * (α + 1) * vs ^ (-γ - 2) * vx ^ 2 := by rw [hp2]
      calc
        E * q * (ux - γ * vs ^ (-α - 1) * vxx + γ * (α + 1) * vs ^ (-α - 2) * vx ^ 2 - Ψ vs) +
            E * (γ * vs ^ (-γ - 1) * vxx - γ * (γ + 1) * vs ^ (-γ - 2) * vx ^ 2 - q * ux)
          = E * (-(q * (γ * vs ^ (-α - 1) * vxx)) +
              q * (γ * (α + 1) * vs ^ (-α - 2) * vx ^ 2) +
              γ * vs ^ (-γ - 1) * vxx - γ * (γ + 1) * vs ^ (-γ - 2) * vx ^ 2 - q * Ψ vs) := by
            ring
        _ = E * (γ * (α - γ) * vs ^ (-γ - 2) * vx ^ 2 - q * Ψ vs) := by
            rw [hrw1, hrw2]; ring
    have hanti : AntitoneOn φ (Icc 0 T₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₁) hφ_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hφ_hd s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hφ_hd s hs).deriv]
        have hs_icc : s ∈ Icc 0 T₁ := Ioo_subset_Icc_self hs
        have h1 : γ * (α - γ) * v (s, x) ^ (-γ - 2) * deriv (fun y ↦ v (s, y)) x ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (by linarith))
              (Real.rpow_pos_of_pos (hv_pos s hs_icc x) _).le)
            (sq_nonneg _)
        have h2 : 0 ≤ v (s, x) ^ (α - γ) * Ψ (v (s, x)) :=
          mul_nonneg (Real.rpow_pos_of_pos (hv_pos s hs_icc x) _).le
            (hΨ_nn _ (hv_lo s hs_icc x))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hle0 : φ t ≤ φ 0 := hanti (left_mem_Icc.2 hT₁.le) ht ht.1
    have hA0 : A 0 = 0 := intervalIntegral.integral_same
    have hAt_nn : 0 ≤ A t := intervalIntegral.integral_nonneg ht.1 fun r hr ↦
      (Real.rpow_pos_of_pos (hv_pos r ⟨hr.1, hr.2.trans ht.2⟩ x) _).le
    have h1_le_exp : 1 ≤ Real.exp (A t) := Real.one_le_exp hAt_nn
    have hφ0_le : φ 0 ≤ H₁ := by
      dsimp only [φ]
      rw [hA0, Real.exp_zero, one_mul]
      linarith [hhx_0_le x, hΨ_nn (v (0, x)) (hv_lo 0 (left_mem_Icc.2 hT₁.le) x)]
    have hsub_le : deriv (fun y ↦ h_eff (t, y)) x - Ψ (v (t, x)) ≤ H₁ := by
      have hE_pos : 0 < Real.exp (A t) := Real.exp_pos (A t)
      have hmul : Real.exp (A t) * (deriv (fun y ↦ h_eff (t, y)) x - Ψ (v (t, x))) ≤
          Real.exp (A t) * H₁ :=
        (hle0.trans hφ0_le).trans (by nlinarith)
      exact le_of_mul_le_mul_left hmul hE_pos
    linarith [hΨ_le (v (t, x)) (hv_lo t ht x)]
  let B : ℝ → ℝ → ℝ := fun t _ ↦ (C₀ + H₁ / K_q) * Real.exp (K_q * t) - H₁ / K_q
  let a : ℝ → ℝ → ℝ := fun t x ↦ γ * v (t, x) ^ (-α - 1)
  let b : ℝ → ℝ → ℝ := fun t x ↦ -γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x
  let c : ℝ → ℝ → ℝ := fun _ _ ↦ K_q
  have hv_le_B : ∀ ⦃t⦄, t ∈ Icc 0 T₁ → ∀ x, v (t, x) ≤ B t x := by
    refine PDE.le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := a) (b := b) (c := c) (u := fun t x ↦ v (t, x)) (v := B)
      (Lam := γ * c_s ^ (-α - 1)) (β := γ * (α + 1) * c_s ^ (-α - 2) * M₁) (γ := K_q)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht x
      exact (mul_pos hγ_pos
        (Real.rpow_pos_of_pos (hv_pos t (Ioo_subset_Icc_self ht) x) _)).le
    · intro t ht x
      have h1 : γ * v (t, x) ^ (-α - 1) ≤ γ * c_s ^ (-α - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t (Ioo_subset_Icc_self ht) x).1 (by linarith))
          hγ_pos.le
      nlinarith [sq_nonneg x, show 0 ≤ γ * c_s ^ (-α - 1) by positivity]
    · intro t ht x
      have ht_icc := Ioo_subset_Icc_self ht
      have hvx_p := hv_pos t ht_icc x
      dsimp only [b]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hγ_pos,
        abs_of_pos (by linarith : 0 < α + 1), abs_of_pos (Real.rpow_pos_of_pos hvx_p _)]
      have h1 : γ * (α + 1) * v (t, x) ^ (-α - 2) ≤ γ * (α + 1) * c_s ^ (-α - 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc_s (hv_bd t ht_icc x).1 (by linarith)) (by positivity)
      have h2 : |deriv (fun y ↦ v (t, y)) x| ≤ M₁ := by
        simpa only [iteratedDeriv_one] using (hM₁_bd t ht_icc x).1
      have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      nlinarith [abs_nonneg x, show 0 ≤ γ * (α + 1) * c_s ^ (-α - 2) * M₁ by positivity]
    · intro _ _ _; exact le_rfl
    · exact hv_cd.continuousOn
    · exact (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_fst))).sub continuous_const)).continuousOn
    · refine ⟨C_s - C₀, ?_⟩
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      dsimp only [Function.uncurry, Pi.sub_apply, B]
      have hexp : 1 ≤ Real.exp (K_q * t) := Real.one_le_exp (mul_nonneg hKq_pos.le ht.1)
      have hB_ge : C₀ ≤ (C₀ + H₁ / K_q) * Real.exp (K_q * t) - H₁ / K_q := by
        nlinarith [show 0 ≤ C₀ + H₁ / K_q by positivity]
      linarith [(hv_bd t ht x).2]
    · intro t ht x
      exact ((contDiff_snd_slice_slab hv_cd (Ioo_subset_Icc_self ht)).of_le (by simp)).contDiffAt
    · intro _ _ _; exact contDiffAt_const
    · intro t ht x
      have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 t
        (Ioo_subset_Icc_self ht) x
      simp only [iteratedDeriv_zero] at hdw
      exact (hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt
    · intro t _ _
      exact (((((hasDerivAt_id t).const_mul K_q).exp).const_mul (C₀ + H₁ / K_q)).sub_const
        (H₁ / K_q)).differentiableAt
    · intro t ht x
      have ht_icc := Ioo_subset_Icc_self ht
      have hdw := hasDerivWithinAt_iteratedDeriv_snd_of_contDiffOn hT₁ hv_cd 0 t ht_icc x
      simp only [iteratedDeriv_zero] at hdw
      rw [hmass t ht_icc x] at hdw
      have hvt : deriv (fun s ↦ v (s, x)) t = deriv (fun y ↦ u (t, y)) x :=
        (hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
      have hBt : deriv (fun s ↦ B s x) t = (C₀ + H₁ / K_q) * (Real.exp (K_q * t) * K_q) := by
        have hd : HasDerivAt (fun s ↦ B s x)
            ((C₀ + H₁ / K_q) * (Real.exp (K_q * t) * K_q)) t := by
          simpa only [B, id_eq, mul_one] using
            (((((hasDerivAt_id t).const_mul K_q).exp).const_mul (C₀ + H₁ / K_q)).sub_const
              (H₁ / K_q))
        exact hd.deriv
      have hBx : deriv (B t) x = 0 := deriv_const x _
      have hBxx : deriv (deriv (B t)) x = 0 := by
        have heq : deriv (B t) = fun _ ↦ (0 : ℝ) := by ext y; exact deriv_const y _
        rw [heq]; exact deriv_const x 0
      rw [hvt, hBt, hBx, hBxx]
      dsimp only [a, b, c, B]
      have hrhs : (C₀ + H₁ / K_q) * (Real.exp (K_q * t) * K_q) -
          (γ * v (t, x) ^ (-α - 1) * 0 +
            -γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x * 0 +
            K_q * ((C₀ + H₁ / K_q) * Real.exp (K_q * t) - H₁ / K_q)) = H₁ := by
        have hne : K_q ≠ 0 := hKq_pos.ne'
        field_simp [hne]; ring
      rw [hrhs]
      have hlhs : deriv (fun y ↦ u (t, y)) x -
          (γ * v (t, x) ^ (-α - 1) * deriv (deriv (fun y ↦ v (t, y))) x +
            -γ * (α + 1) * v (t, x) ^ (-α - 2) * deriv (fun y ↦ v (t, y)) x *
              deriv (fun y ↦ v (t, y)) x + K_q * v (t, x)) =
          deriv (fun y ↦ h_eff (t, y)) x - K_q * v (t, x) := by
        rw [hhx_eq t ht_icc x]; ring
      rw [hlhs]
      linarith [hhx_le t ht_icc x]
    · intro x
      dsimp only [B]
      rw [mul_zero, Real.exp_zero, mul_one, add_sub_cancel_right, hv0 x]
      exact (hv₀_bd x).2
  intro t ht x
  refine ⟨hv_lo t ht x, (hv_le_B ht x).trans ?_⟩
  dsimp only [B, C_T]
  have hexp_le : Real.exp (K_q * t) ≤ Real.exp (K_q * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ht.2.trans hT₁_le) hKq_pos.le)
  have h1 : (C₀ + H₁ / K_q) * Real.exp (K_q * t) ≤ (C₀ + H₁ / K_q) * Real.exp (K_q * T) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  linarith [show 0 ≤ H₁ / K_q by positivity]


end VolumeBounds

end CompressibleNavierStokes
