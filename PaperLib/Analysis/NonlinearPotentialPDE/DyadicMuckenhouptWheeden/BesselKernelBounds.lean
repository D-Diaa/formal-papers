/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BesselKernel

/-!
# Pointwise Lower Bounds and Exterior `L^σ` Estimates for the Bessel Kernel

Establishes quantitative near-zero lower bounds, exterior `L^∞` upper bounds, and exterior `L^σ`
integrability for the Fourier-normalized Bessel potential kernel `TauCeti.besselKernel s` (`s > 0`)
on real inner product spaces `E` (with finite-dimensional `E` for `L^σ` membership):

1. **Near-zero Riesz-type lower bound** (`TauCeti.PDE.besselKernel_lower_near_zero`):
   for `s > 0` and `R₀ > 0`, there exists `c₀ > 0` such that
   `c₀ * ‖z‖ ^ (s - dim E) ≤ TauCeti.besselKernel s z` whenever `0 < ‖z‖ ≤ R₀`, proved by
   establishing `IntegrableOn` of the heat-kernel subordination integrand on `(0, ∞)` (splitting at
   `u = 1` via `Real.pow_div_factorial_le_exp` and `Real.GammaIntegral_convergent`) and
   restricting the integral to `(‖z‖², 2‖z‖²)`.
2. **Exterior `L^∞` upper bound and `L^σ` integrability** (`TauCeti.PDE.besselKernel_compl_ball_le`,
   `TauCeti.PDE.memLp_besselKernel_compl_ball`, `TauCeti.PDE.memLp_besselKernel_compl_ball_top`):
   for every `s > 0` and `δ₀ > 0`, `TauCeti.besselKernel s` is uniformly bounded on
   `{z : E | δ₀ ≤ ‖z‖}` and, when `E` is finite-dimensional, its cutoff outside the open ball
   `B(0, δ₀)` belongs to `L^σ(E)` for every `1 ≤ σ ≤ ∞`, including the supercritical regime
   `s < dim E` where global `L^σ(E)` membership fails.
3. **Concrete 3D Euclidean witnesses** (`TauCeti.PDE.besselKernel_lower_witness_fin3`,
   `TauCeti.PDE.memLp_besselKernel_compl_ball_witness_fin3`):
   non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` illustrating strict positivity near zero and
   `L⁴` integrability outside the unit ball at `s = 1` (`1 < 3`).

## Main declarations

* `TauCeti.PDE.besselKernel_lower_near_zero`: uniform Riesz-type lower bound on `0 < ‖z‖ ≤ R₀`.
* `TauCeti.PDE.besselKernel_pos_of_ne_zero`: strict positivity of `besselKernel s z` for `z ≠ 0`.
* `TauCeti.PDE.besselKernel_compl_ball_le`: uniform `L^∞` upper bound on `{z | δ₀ ≤ ‖z‖}`.
* `TauCeti.PDE.memLp_besselKernel_compl_ball`: `L^σ` membership (`1 ≤ σ < ∞`) of the exterior
  cutoff `if δ₀ ≤ ‖z‖ then besselKernel s z else 0`.
* `TauCeti.PDE.memLp_besselKernel_compl_ball_top`: `L^∞` membership of the exterior cutoff.
* `TauCeti.PDE.besselKernel_lower_witness_fin3`,
  `TauCeti.PDE.memLp_besselKernel_compl_ball_witness_fin3`: concrete witnesses on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real

namespace TauCeti.PDE

/-! ### 1. Subordination Integrability and Near-Zero Lower Bound -/

section SubordinationBounds

private lemma besselIntegrand_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (x : E) {u : ℝ} (hu : 0 < u) :
    u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) x =
      π ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (u ^ ((s - (Module.finrank ℝ E : ℝ)) / 2 - 1) * Real.exp (-u) *
          Real.exp (-(π ^ 2 * ‖x‖ ^ 2) / u)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have h4pi : 4 * π * (u / (2 * π) ^ 2) = u / π := by field_simp; ring
  have hexp_arg : -‖x‖ ^ 2 / (4 * (u / (2 * π) ^ 2)) = -(π ^ 2 * ‖x‖ ^ 2) / u := by
    field_simp; ring
  have hpi_div : (u / π) ^ (-N / 2) = u ^ (-N / 2) * π ^ (N / 2) := by
    rw [Real.div_rpow hu.le Real.pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg Real.pi_pos.le]
    congr 2; ring
  have hpow_u : u ^ (s / 2 - 1) * u ^ (-N / 2) = u ^ ((s - N) / 2 - 1) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [TauCeti.heatKernel_apply, h4pi, hexp_arg, show -(Module.finrank ℝ E : ℝ) / 2 = -N / 2 by rfl,
    hpi_div]
  calc u ^ (s / 2 - 1) * Real.exp (-u) *
        (u ^ (-N / 2) * π ^ (N / 2) * Real.exp (-(π ^ 2 * ‖x‖ ^ 2) / u))
      = π ^ (N / 2) *
          (u ^ (s / 2 - 1) * u ^ (-N / 2) * Real.exp (-u) *
            Real.exp (-(π ^ 2 * ‖x‖ ^ 2) / u)) := by ring
    _ = π ^ (N / 2) *
          (u ^ ((s - N) / 2 - 1) * Real.exp (-u) * Real.exp (-(π ^ 2 * ‖x‖ ^ 2) / u)) := by
        rw [hpow_u]

private lemma integrableOn_subordination_core (α a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u) * Real.exp (-a / u))
      (Ioi 0) volume := by
  let g : ℝ → ℝ := fun u ↦ u ^ (α - 1) * Real.exp (-u) * Real.exp (-a / u)
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul ?_
    exact Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne')
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioi
  have hint_ioc : IntegrableOn g (Ioc 0 1) volume := by
    obtain ⟨k, hk⟩ := exists_nat_gt (-α)
    have hk_pos : 0 < α + (k : ℝ) := by linarith
    have hmaj : IntegrableOn
        (fun u : ℝ ↦ ((Nat.factorial k : ℝ) / a ^ k) *
          (Real.exp (-u) * u ^ (α + (k : ℝ) - 1)))
        (Ioc 0 1) volume :=
      ((Real.GammaIntegral_convergent hk_pos).mono_set Ioc_subset_Ioi_self).const_mul _
    refine hmaj.mono' (hg_meas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu.1
    have hpow_fac : (a / u) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a / u) :=
      Real.pow_div_factorial_le_exp (a / u) (div_nonneg ha.le hu_pos.le) k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < (a / u) ^ k := by positivity
    have hexp_bound : Real.exp (-a / u) ≤ (Nat.factorial k : ℝ) / a ^ k * u ^ k := by
      have hdiv_pos : 0 < (a / u) ^ k / (Nat.factorial k : ℝ) := div_pos hpow_pos hfac_pos
      have hinv := inv_anti₀ hdiv_pos hpow_fac
      rw [← Real.exp_neg, ← neg_div] at hinv
      calc Real.exp (-a / u) ≤ ((a / u) ^ k / (Nat.factorial k : ℝ))⁻¹ := hinv
        _ = (Nat.factorial k : ℝ) / a ^ k * u ^ k := by rw [div_pow]; field_simp
    have hpow_comb : u ^ (α - 1) * u ^ k = u ^ (α + (k : ℝ) - 1) := by
      rw [← Real.rpow_natCast u k, ← Real.rpow_add hu_pos]
      congr 1; ring
    have hg_nn : 0 ≤ g u := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    calc u ^ (α - 1) * Real.exp (-u) * Real.exp (-a / u)
        ≤ u ^ (α - 1) * Real.exp (-u) * ((Nat.factorial k : ℝ) / a ^ k * u ^ k) := by gcongr
      _ = ((Nat.factorial k : ℝ) / a ^ k) * (Real.exp (-u) * (u ^ (α - 1) * u ^ k)) := by ring
      _ = ((Nat.factorial k : ℝ) / a ^ k) *
            (Real.exp (-u) * u ^ (α + (k : ℝ) - 1)) := by rw [hpow_comb]
  have hint_ioi : IntegrableOn g (Ioi 1) volume := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max 0 α)
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left 0 α) hm
    have hm_ge : α ≤ (m : ℝ) := (le_max_right 0 α).trans hm.le
    have hmaj : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((m : ℝ) - 1)) (Ioi 1) volume :=
      (Real.GammaIntegral_convergent hm_pos).mono_set (Ioi_subset_Ioi zero_le_one)
    refine hmaj.mono' (hg_meas.mono_set (Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    have hu_gt : 1 < u := hu
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt
    have hg_nn : 0 ≤ g u := by dsimp only [g]; positivity
    have hexp_le : Real.exp (-a / u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hu_pos.le)
    have hrpow_le : u ^ (α - 1) ≤ u ^ ((m : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hu_gt.le (by linarith)
    rw [Real.norm_of_nonneg hg_nn]
    calc u ^ (α - 1) * Real.exp (-u) * Real.exp (-a / u)
        ≤ u ^ (α - 1) * Real.exp (-u) * 1 := by gcongr
      _ = Real.exp (-u) * u ^ (α - 1) := by ring
      _ ≤ Real.exp (-u) * u ^ ((m : ℝ) - 1) := by gcongr
  have hunion : (Ioi (0 : ℝ)) = Ioc 0 1 ∪ Ioi 1 := by
    ext u
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u 1 with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr h
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · linarith
  rw [hunion]
  exact hint_ioc.union hint_ioi

private lemma integrableOn_besselIntegrand_of_norm_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} {x : E} (hx : 0 < ‖x‖) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) x)
      (Ioi 0) volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have ha : 0 < π ^ 2 * ‖x‖ ^ 2 := by positivity
  have hbase :=
    (integrableOn_subordination_core ((s - N) / 2) (π ^ 2 * ‖x‖ ^ 2) ha).const_mul (π ^ (N / 2))
  exact IntegrableOn.congr_fun hbase (fun u hu ↦ (besselIntegrand_eq s x hu).symm) measurableSet_Ioi

/-- **Near-zero Riesz-type lower bound for the Bessel potential kernel.** For `s > 0` and `R₀ > 0`
on a real inner product space `E`, there exists `c₀ > 0` such that
`c₀ * ‖z‖ ^ (s - dim E) ≤ TauCeti.besselKernel s z` whenever `0 < ‖z‖ ≤ R₀`. -/
theorem besselKernel_lower_near_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s R₀ : ℝ} (hs : 0 < s) (hR₀ : 0 < R₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : E, 0 < ‖z‖ → ‖z‖ ≤ R₀ →
      c₀ * ‖z‖ ^ (s - (Module.finrank ℝ E : ℝ)) ≤ TauCeti.besselKernel s z := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := (s - N) / 2 - 1
  set c₀ : ℝ := (Real.Gamma (s / 2))⁻¹ * π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) *
    Real.exp (-π ^ 2) * min 1 (2 ^ p)
  have hγ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hc₀_pos : 0 < c₀ := by
    have hmin : 0 < min (1 : ℝ) (2 ^ p) := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two p)
    dsimp only [c₀]
    positivity
  refine ⟨c₀, hc₀_pos, fun z hz_pos hz_le ↦ ?_⟩
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := hz_pos
  have hint_full := integrableOn_besselIntegrand_of_norm_pos (E := E) (s := s) hz_pos
  have hsub_set : Ioc (r ^ 2) (2 * r ^ 2) ⊆ Ioi (0 : ℝ) :=
    fun _ hu ↦ (sq_pos_of_pos hr_pos).trans hu.1
  have hsub_int : IntegrableOn
      (fun u : ℝ ↦ u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z)
      (Ioc (r ^ 2) (2 * r ^ 2)) volume :=
    hint_full.mono_set hsub_set
  have hpt : ∀ u ∈ Ioc (r ^ 2) (2 * r ^ 2),
      π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) * r ^ (s - N - 2) ≤
        u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z := by
    intro u hu
    have hu_gt : r ^ 2 < u := hu.1
    have hu_le : u ≤ 2 * r ^ 2 := hu.2
    have hu_pos : 0 < u := (sq_pos_of_pos hr_pos).trans hu_gt
    have hexp_u : Real.exp (-2 * R₀ ^ 2) ≤ Real.exp (-u) := by
      refine Real.exp_le_exp.mpr ?_
      have hr2 : r ^ 2 ≤ R₀ ^ 2 := sq_le_sq' (by linarith) hz_le
      linarith
    have hexp_a : Real.exp (-π ^ 2) ≤ Real.exp (-(π ^ 2 * r ^ 2) / u) := by
      refine Real.exp_le_exp.mpr ?_
      rw [le_div_iff₀ hu_pos]
      nlinarith [sq_nonneg π]
    have hr_pow_eq : (r ^ 2) ^ p = r ^ (s - N - 2) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
      congr 1; push_cast; simp only [p]; ring
    have hu_pow : min 1 (2 ^ p) * r ^ (s - N - 2) ≤ u ^ p := by
      rw [← hr_pow_eq]
      rcases le_or_gt 0 p with hp_nn | hp_neg
      · calc min (1 : ℝ) (2 ^ p) * (r ^ 2) ^ p
            ≤ 1 * (r ^ 2) ^ p :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (sq_nonneg r) _)
          _ = (r ^ 2) ^ p := one_mul _
          _ ≤ u ^ p := Real.rpow_le_rpow (sq_nonneg r) hu_gt.le hp_nn
      · have h2p : (2 * r ^ 2) ^ p = 2 ^ p * (r ^ 2) ^ p :=
          Real.mul_rpow zero_le_two (sq_nonneg r)
        calc min (1 : ℝ) (2 ^ p) * (r ^ 2) ^ p
            ≤ 2 ^ p * (r ^ 2) ^ p :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (sq_nonneg r) _)
          _ = (2 * r ^ 2) ^ p := h2p.symm
          _ ≤ u ^ p := Real.rpow_le_rpow_of_nonpos hu_pos hu_le hp_neg.le
    rw [besselIntegrand_eq s z hu_pos]
    calc π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) *
          min 1 (2 ^ p) * r ^ (s - N - 2)
        = π ^ (N / 2) * ((min 1 (2 ^ p) * r ^ (s - N - 2)) *
            Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2)) := by ring
      _ ≤ π ^ (N / 2) * (u ^ p * Real.exp (-u) * Real.exp (-(π ^ 2 * r ^ 2) / u)) := by
          gcongr
  have hint_const :
      ∫ _u in Ioc (r ^ 2) (2 * r ^ 2),
          π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) *
            r ^ (s - N - 2) =
        π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) *
          r ^ (s - N) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by nlinarith [sq_nonneg r])]
    have hr_mul : (2 * r ^ 2 - r ^ 2) * r ^ (s - N - 2) = r ^ (s - N) := by
      have h2 : 2 * r ^ 2 - r ^ 2 = r ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
      rw [h2, ← Real.rpow_add hr_pos]
      congr 1; ring
    calc (2 * r ^ 2 - r ^ 2) * (π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) *
          min 1 (2 ^ p) * r ^ (s - N - 2))
        = π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) *
            ((2 * r ^ 2 - r ^ 2) * r ^ (s - N - 2)) := by ring
      _ = _ := by rw [hr_mul]
  have hint_le_sub :
      ∫ u in Ioc (r ^ 2) (2 * r ^ 2),
          (π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) *
            r ^ (s - N - 2)) ≤
        ∫ u in Ioc (r ^ 2) (2 * r ^ 2),
          u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z :=
    setIntegral_mono_on (integrableOn_const (by simp)) hsub_int measurableSet_Ioc hpt
  have hsub_le_full :
      ∫ u in Ioc (r ^ 2) (2 * r ^ 2),
          u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z ≤
        ∫ u in Ioi (0 : ℝ),
          u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z := by
    refine setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_) hsub_set.eventuallySubset
    have hu_pos : 0 < u := hu
    have hK := TauCeti.heatKernel_pos (E := E) (by positivity : 0 < u / (2 * π) ^ 2) z
    dsimp only
    positivity
  rw [TauCeti.besselKernel_def]
  calc c₀ * r ^ (s - N)
      = (Real.Gamma (s / 2))⁻¹ *
          (π ^ (N / 2) * Real.exp (-2 * R₀ ^ 2) * Real.exp (-π ^ 2) * min 1 (2 ^ p) *
            r ^ (s - N)) := by simp only [c₀]; ring
    _ ≤ (Real.Gamma (s / 2))⁻¹ *
          ∫ u in Ioi (0 : ℝ),
            u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z := by
        gcongr
        exact (hint_const ▸ hint_le_sub).trans hsub_le_full

/-- Strict positivity of the Bessel potential kernel at every nonzero point `z ≠ 0` on a real
inner product space `E` (`s > 0`). -/
theorem besselKernel_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℝ} (hs : 0 < s) {z : E} (hz : z ≠ 0) :
    0 < TauCeti.besselKernel s z := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨c₀, hc₀, hlow⟩ := besselKernel_lower_near_zero (E := E) hs hz_pos
  exact lt_of_lt_of_le (by positivity) (hlow z hz_pos le_rfl)

end SubordinationBounds

/-! ### 2. Exterior-Ball `L^∞` Upper Bound and `L^σ` Integrability -/

section ExteriorBallLp

/-- **Uniform `L^∞` upper bound for the Bessel potential kernel outside a ball.** For every `s > 0`
and `δ₀ > 0` on a real inner product space `E`, there exists `M > 0` such that
`TauCeti.besselKernel s z ≤ M` whenever `δ₀ ≤ ‖z‖`. -/
theorem besselKernel_compl_ball_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : E, δ₀ ≤ ‖z‖ → TauCeti.besselKernel s z ≤ M := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set a₀ : ℝ := π ^ 2 * δ₀ ^ 2
  have ha₀ : 0 < a₀ := by positivity
  have hint₀ := integrableOn_subordination_core ((s - N) / 2) a₀ ha₀
  set I₀ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ ((s - N) / 2 - 1) * Real.exp (-u) * Real.exp (-a₀ / u)
  have hγ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hI₀_nn : 0 ≤ I₀ :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
      have hu' : 0 < u := hu
      positivity
  set M : ℝ := (Real.Gamma (s / 2))⁻¹ * π ^ (N / 2) * I₀ + 1
  refine ⟨M, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := hδ₀.trans_le hz
  have hint_z := integrableOn_besselIntegrand_of_norm_pos (E := E) (s := s) hz_pos
  have hint_mono :
      ∫ u in Ioi (0 : ℝ),
          u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z ≤
        π ^ (N / 2) * I₀ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_z (hint₀.const_mul (π ^ (N / 2))) measurableSet_Ioi
      fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    rw [besselIntegrand_eq s z hu_pos]
    have ha_le : a₀ ≤ π ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [a₀]
      gcongr
    have hexp_le : Real.exp (-(π ^ 2 * ‖z‖ ^ 2) / u) ≤ Real.exp (-a₀ / u) := by
      refine Real.exp_le_exp.mpr ?_
      exact div_le_div_of_nonneg_right (neg_le_neg ha_le) hu_pos.le
    gcongr
  rw [TauCeti.besselKernel_def]
  calc (Real.Gamma (s / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          u ^ (s / 2 - 1) * Real.exp (-u) * TauCeti.heatKernel (u / (2 * π) ^ 2) z
      ≤ (Real.Gamma (s / 2))⁻¹ * (π ^ (N / 2) * I₀) := by gcongr
    _ ≤ M := by dsimp only [M]; linarith

private lemma aestronglyMeasurable_besselKernel_compl_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (δ₀ : ℝ) :
    AEStronglyMeasurable (fun z : E ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0)
      volume := by
  have heq : (fun z : E ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0) =
      {z : E | δ₀ ≤ ‖z‖}.indicator (TauCeti.besselKernel s) := by
    ext z; simp [Set.indicator]
  have hset : MeasurableSet {z : E | δ₀ ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  exact heq ▸ (TauCeti.integrable_besselKernel hs).aestronglyMeasurable.indicator hset

/-- **Exterior-ball `L^σ` integrability of the Bessel potential kernel (`1 ≤ σ < ∞`).** For every
`s > 0`, `δ₀ > 0`, and `1 ≤ σ < ∞` (with no restriction between `s` and `dim E`), cutting off
`TauCeti.besselKernel s` outside `{z | ‖z‖ < δ₀}` yields a function in `L^σ(E)`. -/
theorem memLp_besselKernel_compl_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) {σ : ℝ≥0∞} (hσ : 1 ≤ σ) (hσ_top : σ ≠ ⊤) :
    MemLp (fun z : E ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0) σ volume := by
  let f : E → ℝ := fun z ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_besselKernel_compl_ball hs δ₀
  obtain ⟨M, -, hM⟩ := besselKernel_compl_ball_le (E := E) hs hδ₀
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  have hσr : 1 ≤ σ.toReal := by exact_mod_cast ENNReal.toReal_mono hσ_top hσ
  have hσr_pos : 0 < σ.toReal := zero_lt_one.trans_le hσr
  have hpt : ∀ z : E,
      ‖f z‖ₑ ^ σ.toReal ≤ ENNReal.ofReal M ^ (σ.toReal - 1) * ‖TauCeti.besselKernel s z‖ₑ := by
    intro z
    by_cases hfz : f z = 0
    · rw [hfz, eNorm_zero, ENNReal.zero_rpow_of_pos hσr_pos]
      exact bot_le
    · have hz_norm : δ₀ ≤ ‖z‖ := by
        by_contra hnot
        exact hfz (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
      have hf_val : f z = TauCeti.besselKernel s z := ite_eq_left_iff.mpr fun h ↦ (h hz_norm).elim
      have hf_nn : 0 ≤ f z := hf_val ▸ TauCeti.besselKernel_nonneg hs z
      have hf_le_M : ‖f z‖ₑ ≤ ENNReal.ofReal M := by
        rw [Real.eNorm_eq_ofReal hf_nn]
        exact ENNReal.ofReal_le_ofReal (hf_val ▸ hM z hz_norm)
      have hf_split : ‖f z‖ₑ ^ σ.toReal = ‖f z‖ₑ ^ (σ.toReal - 1) * ‖f z‖ₑ := by
        conv_lhs => rw [show σ.toReal = (σ.toReal - 1) + 1 by ring]
        rw [ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr hfz) eNorm_ne_top, ENNReal.rpow_one]
      rw [hf_split, ← hf_val]
      exact mul_le_mul' (ENNReal.rpow_le_rpow hf_le_M (sub_nonneg.mpr hσr)) le_rfl
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top hf_meas]
  have hint_one : ∫⁻ z : E, ‖TauCeti.besselKernel s z‖ₑ = 1 := by
    have he := TauCeti.eLpNorm_one_besselKernel (E := E) hs
    rwa [eLpNorm_one_eq_lintegral_eNorm
      (TauCeti.integrable_besselKernel hs).aestronglyMeasurable] at he
  have hlint_lt : ∫⁻ z : E, ‖f z‖ₑ ^ σ.toReal < ⊤ := by
    calc ∫⁻ z : E, ‖f z‖ₑ ^ σ.toReal
        ≤ ∫⁻ z : E, ENNReal.ofReal M ^ (σ.toReal - 1) * ‖TauCeti.besselKernel s z‖ₑ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal M ^ (σ.toReal - 1) * ∫⁻ z : E, ‖TauCeti.besselKernel s z‖ₑ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hσr)
            ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal M ^ (σ.toReal - 1) := by rw [hint_one, mul_one]
      _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hσr) ENNReal.ofReal_ne_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt.ne

/-- **Exterior-ball `L^∞` membership of the Bessel potential kernel.** For every `s > 0` and
`δ₀ > 0`, cutting off `TauCeti.besselKernel s` outside `{z | ‖z‖ < δ₀}` yields a function in
`L^∞(E)`. -/
theorem memLp_besselKernel_compl_ball_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s δ₀ : ℝ} (hs : 0 < s) (hδ₀ : 0 < δ₀) :
    MemLp (fun z : E ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0) ⊤ volume := by
  have hf_meas : AEStronglyMeasurable
      (fun z : E ↦ if δ₀ ≤ ‖z‖ then TauCeti.besselKernel s z else 0) volume :=
    aestronglyMeasurable_besselKernel_compl_ball hs δ₀
  obtain ⟨M, hM_pos, hM⟩ := besselKernel_compl_ball_le (E := E) hs hδ₀
  refine memLp_top_of_bound hf_meas M (.of_forall fun z ↦ ?_)
  by_cases hz : δ₀ ≤ ‖z‖
  · simp only [hz, ↓reduceIte, Real.norm_of_nonneg (TauCeti.besselKernel_nonneg hs z)]
    exact hM z hz
  · simp [hz, hM_pos.le]

end ExteriorBallLp

/-! ### 3. Concrete Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

/-- Concrete near-zero lower-bound witness on `ℝ³ = EuclideanSpace ℝ (Fin 3)` at order `s = 1`:
there exists `c₀ > 0` and a point `z` with `‖z‖ = 1 / 2` such that
`0 < c₀ * ‖z‖ ^ (-2 : ℝ) ≤ TauCeti.besselKernel 1 z`. -/
theorem besselKernel_lower_witness_fin3 :
    ∃ (c₀ : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      0 < c₀ ∧ 0 < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
        0 < c₀ * ‖z‖ ^ (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) ∧
        c₀ * ‖z‖ ^ (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) ≤
          TauCeti.besselKernel 1 z := by
  obtain ⟨c₀, hc₀, hlow⟩ :=
    besselKernel_lower_near_zero (E := EuclideanSpace ℝ (Fin 3)) one_pos one_pos
  let z : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hz_norm : ‖z‖ = 1 / 2 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single]
    norm_num
  have hz_pos : 0 < ‖z‖ := by rw [hz_norm]; norm_num
  have hz_le : ‖z‖ ≤ 1 := by rw [hz_norm]; norm_num
  exact ⟨c₀, z, hc₀, hz_pos, hz_le, by positivity, hlow z hz_pos hz_le⟩

/-- Concrete exterior-ball `L⁴` witness on `ℝ³ = EuclideanSpace ℝ (Fin 3)` at order `s = 1`:
even though `3 * (1 - 1 / 4) = 9 / 4 > 1` puts `σ = 4` outside the global `L^σ` range of
`TauCeti.memLp_besselKernel`, the cutoff outside the unit ball belongs to `L⁴(ℝ³)`. -/
theorem memLp_besselKernel_compl_ball_witness_fin3 :
    MemLp (fun z : EuclideanSpace ℝ (Fin 3) ↦
      if (1 : ℝ) ≤ ‖z‖ then TauCeti.besselKernel 1 z else 0) 4 volume :=
  memLp_besselKernel_compl_ball one_pos one_pos (by norm_num) ENNReal.ofNat_ne_top

end Witnesses

end TauCeti.PDE
