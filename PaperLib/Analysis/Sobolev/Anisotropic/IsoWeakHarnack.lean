module

public import PaperLib.Analysis.Sobolev.Anisotropic.WeakHarnack
public import PaperLib.Analysis.Sobolev.Anisotropic.IsoMoserHarnack

import PaperLib.Analysis.Sobolev.Anisotropic.IsoMoserBMO
import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTestFunc
import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Average
import Mathlib.Topology.Bases
import Mathlib.Basic.Real.Basic

/-!
# Cube Weak Harnack Inequality and Connected Strong Minimum Principle

This module extends the ball-level isotropic weak Harnack theory to the supercritical Morrey
regime `p₀ > N`, establishes the uniform weak Harnack inequality on coordinate `ℓ^∞` cubes for
all `p₀ ≥ 2` (`2 ≤ p₀ ≤ N` and `p₀ > N`, `N ≥ 2`) without an `ε` shift, and deduces the strong
minimum principle on connected open domains for nonnegative weak supersolutions under standard
Lean axioms.

## Main declarations

* `AnisotropicSobolev.exists_isoAnisoWeakSupersol_cube_weakHarnack_le`: uniform cube-level weak
  Harnack inequality `(⨍⁻_{K(x₀, 2 ρ)} u^β)^{1/β} ≤ C * essInf_{K(x₀, ρ)} u` for bounded
  nonnegative isotropic weak supersolutions with `p_j = p₀ ≥ 2` (`N ≥ 2`) and `β > 0`
  (`β < N (p₀ - 1) / (N - p₀)` if `p₀ < N`), with `C` depending only on `(N, p₀, α, Λ, β)`.
* `AnisotropicSobolev.isConnected_ae_eq_zero_or_ae_pos_of_isoAnisoWeakSupersol`: connected strong
  minimum principle showing every nonnegative weak supersolution on a connected open set is either
  almost everywhere zero or almost everywhere strictly positive.

## References

* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–747.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti PaperLib.Analysis.NonlinearPotentialPDE

/-! ### 1. Private Cutoff, Averaging, and Supercritical Morrey Ball Helpers -/

section PrivateHelpers

private lemma euclidean_norm_rpow_le_sum {N : ℕ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ p₀ ≤ (N : ℝ) ^ (p₀ / 2) * ∑ j : Fin N, |v j| ^ p₀ := by
  set S : ℝ := ∑ j : Fin N, |v j| ^ p₀
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hterm (j : Fin N) : |v j| ^ 2 ≤ S ^ (2 / p₀) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.single_le_sum (f := fun i : Fin N ↦ |v i| ^ p₀)
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j))
      (by positivity : 0 ≤ 2 / p₀)
    rwa [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp₀.ne', Real.rpow_two] at h
  have hsq : ‖v‖ ^ 2 ≤ (N : ℝ) * S ^ (2 / p₀) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_le_sum fun j _ ↦ by simpa [Real.norm_eq_abs] using hterm j).trans_eq
      (by simp)
  have hpow := Real.rpow_le_rpow (sq_nonneg ‖v‖) hsq (by positivity : 0 ≤ p₀ / 2)
  rwa [Real.mul_rpow (Nat.cast_nonneg N) (Real.rpow_nonneg hS_nn _), ← Real.rpow_mul hS_nn,
    div_mul_div_comm, mul_comm 2 p₀, div_self (by positivity : p₀ * 2 ≠ 0), Real.rpow_one,
    ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show (2 : ℕ) * (p₀ / 2) = p₀ by push_cast; ring] at hpow

private lemma exists_cutoff_w1p0Aniso {N : ℕ} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    {y : EuclideanSpace ℝ (Fin N)} {r M : ℝ} (hr : 0 < r)
    (u : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M) :
    ∃ u_cut : W1p0Aniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p,
      (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), 0 ≤ W1p0Aniso.value u_cut x) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
        x ∈ Metric.ball y ((15 / 4) * r) → W1p0Aniso.value u_cut x = W1pAniso.value u x ∧
          ∀ j, W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.partialDerivLp Fact.out u j x := by
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  obtain ⟨_, _, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨ζ, hζ_sm, hζ_c, hζ_01, hζ_one, hζ_B, _⟩ :=
    hcut y (r := (15 / 4) * r) (R := 4 * r) (by positivity) (by linarith)
  let ζ_d : 𝓓(B₄, ℝ) := ⟨ζ, hζ_sm, hζ_c, hζ_B⟩
  let φ : W1p0Aniso B₄ p := W1p0Aniso.ofTestFunction (Omega := B₄) (p := p) ζ_d
  have hu_top : MemLp (W1pAniso.value u) ∞ (volume.restrict (B₄ : Set _)) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) (max M 0) (hu_bounds.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2.trans (le_max_left _ _))
  have hφ_top : MemLp (W1pAniso.value φ.toW1pAniso) ∞ (volume.restrict (B₄ : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 ?_
    filter_upwards [W1p0Aniso.value_ofTestFunction_ae (p := p) ζ_d] with x hx
    rw [← W1p0Aniso.value_def, hx]; change |ζ x| ≤ 1
    rw [abs_of_nonneg (hζ_01 x).1]; exact (hζ_01 x).2
  let u_cut : W1p0Aniso B₄ p :=
    ⟨W1pAniso.mulBounded u φ.toW1pAniso,
      W1pAniso.mulBounded_mem_w1p0AnisoSubmodule hu_top hφ_top φ.mem_w1p0AnisoSubmodule⟩
  refine ⟨u_cut, ?_, ?_⟩
  · filter_upwards [W1pAniso.value_mulBounded_ae hu_top hφ_top,
      W1p0Aniso.value_ofTestFunction_ae (p := p) ζ_d, hu_bounds] with x hmul hφx hx_bd
    rw [W1p0Aniso.value_def, hmul, ← W1p0Aniso.value_def, hφx]
    exact mul_nonneg hx_bd.1 (hζ_01 x).1
  · have hder_all : ∀ᵐ x ∂volume.restrict (B₄ : Set _), ∀ j : Fin N,
        W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.value u x * partialDerivTestFun ζ_d j x +
          W1pAniso.partialDerivLp Fact.out u j x * ζ x :=
      ae_all_iff.mpr fun j ↦ by
        filter_upwards [W1pAniso.partialDerivLp_mulBounded_ae hu_top hφ_top j,
          W1p0Aniso.value_ofTestFunction_ae (p := p) ζ_d,
          W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) ζ_d j] with x hm hv hd
        rw [W1p0Aniso.partialDerivLp_def, hm, ← W1p0Aniso.partialDerivLp_def,
          ← W1p0Aniso.value_def, hv, hd, ← partialDerivTestFun_apply]; rfl
    filter_upwards [W1pAniso.value_mulBounded_ae hu_top hφ_top,
      W1p0Aniso.value_ofTestFunction_ae (p := p) ζ_d, hder_all] with x hmul hφx hdx hx
    have hζ1 : ζ x = 1 := hζ_one x (Metric.ball_subset_closedBall hx)
    have hgrad0 : ∇ ζ x = 0 := by
      have hev : ζ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hx) fun z hz ↦ hζ_one z (Metric.ball_subset_closedBall hz)
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [W1p0Aniso.value_def, hmul, ← W1p0Aniso.value_def, hφx]
      change W1pAniso.value u x * ζ x = W1pAniso.value u x; rw [hζ1, mul_one]
    · rw [hdx j, partialDerivTestFun_apply]
      change W1pAniso.value u x * (∇ ζ x) j + W1pAniso.partialDerivLp Fact.out u j x * ζ x = _
      rw [hgrad0, PiLp.zero_apply, mul_zero, zero_add, hζ1, mul_one]

private lemma iso_ball_log_grad_caccioppoli {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ}
    (hp₀2 : 2 ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)],
        (∀ j, p j = p₀) → ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
        {M : ℝ}, 0 ≤ M → ∀ {y : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
        IsAnisoWeakSupersol a 0 u →
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), α ≤ a x ∧ a x ≤ Λ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M) →
        Metric.ball y (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ W_log₂ : W1p volume ⟨Metric.ball y (2 * r), Metric.isOpen_ball⟩ (ENNReal.ofReal p₀),
            (∀ᵐ x ∂volume.restrict (Metric.ball y (2 * r)),
              W1p.value W_log₂ x = Real.log (W1pAniso.value u x + ε) ∧
              ∀ j : Fin N, (W1p.gradient W_log₂ x) j =
                (W1pAniso.value u x + ε)⁻¹ * W1pAniso.partialDerivLp Fact.out u j x) ∧
            ‖W1p.gradient W_log₂‖ₑ ≤
              ENNReal.ofReal (C_g / r) * volume (Metric.ball y (2 * r)) ^ p₀⁻¹ := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 0 < p₀ - 1 := by linarith
  have hΛ0 : 0 < Λ := hα.trans_le hαΛ
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  set n : ℕ := Nat.ceil p₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := hp₀_pos.trans_le (Nat.le_ceil p₀)
  set C_cac : ℝ := (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * (p₀ - 1) * p₀)) ^ (p₀ - 1) *
    (Λ * (n : ℝ) / p₀) / (α * (p₀ - 1) / 2)
  have hC_cac_pos : 0 < C_cac := by dsimp only [C_cac]; positivity
  set C_g : ℝ := ((N : ℝ) ^ (p₀ / 2 + 1) * C_cac * ((3 : ℝ) / 2) ^ N) ^ (1 / p₀) * c_η
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; positivity
  refine ⟨C_g, hC_g_pos, ?_⟩
  intro Omega p _ hp_iso a u M _hM y r hr hu ha_meas ha_bounds hu_bounds hB4 ε hε
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (2 * r), Metric.isOpen_ball⟩
  have hB24 : B₂ ≤ B₄ := Metric.ball_subset_ball (by linarith : 2 * r ≤ 4 * r)
  have hB24_set : (B₂ : Set (EuclideanSpace ℝ (Fin N))) ⊆ (B₄ : Set _) := hB24
  have hB34 : Metric.ball y (3 * r) ⊆ (B₄ : Set _) :=
    Metric.ball_subset_ball (by linarith : 3 * r ≤ 4 * r)
  have hB23 : (B₂ : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.ball y (3 * r) :=
    Metric.ball_subset_ball (by linarith : 2 * r ≤ 3 * r)
  have hBr2 : Metric.ball y r ⊆ (B₂ : Set _) :=
    Metric.ball_subset_ball (by linarith : r ≤ 2 * r)
  have hBr4 : Metric.ball y r ⊆ (B₄ : Set _) := hBr2.trans hB24_set
  let uU : W1pAniso B₄ p := W1pAniso.restrictSubOpen hB4 u
  have hval_B4 : (W1pAniso.value uU : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (B₄ : Set _)] W1pAniso.value u :=
    W1pAniso.value_restrictSubOpen_ae (U := B₄) hB4 u
  have huU : IsAnisoWeakSupersol a 0 uU := hu.restrictSubOpen hB4
  have ha_measU := ha_meas.mono_measure (Measure.restrict_mono hB4 le_rfl)
  have ha_boundsU := ae_mono (Measure.restrict_mono hB4 le_rfl) ha_bounds
  have hu_boundsU : ∀ᵐ x ∂volume.restrict (B₄ : Set _),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M := by
    filter_upwards [hval_B4, ae_mono (Measure.restrict_mono hB4 le_rfl) hu_bounds] with x h1 h2
    rwa [h1]
  obtain ⟨u_cut, huc_nn, huc_eq⟩ := exists_cutoff_w1p0Aniso hr uU hu_boundsU
  obtain ⟨η_log, hη_sm, hη_c, _, hη_one, hη_B, _⟩ :=
    hcut y (r := 3 * r) (R := 4 * r) (by positivity) (by linarith)
  let η_log_d : 𝓓(B₄, ℝ) := ⟨η_log, hη_sm, hη_c, hη_B⟩
  obtain ⟨W_log, hWlog_val, hWlog_grad⟩ :=
    exists_isoW1p0_mul_contDiffComp hp_iso hu_boundsU η_log_d
      (TauCeti.PDE.contDiff_logTest (a := 0) hε) (inv_nonneg.mpr hε.le)
      (TauCeti.PDE.abs_deriv_logTest_le hε)
  let W_log₂ : W1p volume B₂ (ENNReal.ofReal p₀) := W1p.restrictL hB24 W_log.1
  have hWlog₂_eq : ∀ᵐ x ∂volume.restrict (B₂ : Set _),
      W1p.value W_log₂ x = Real.log (W1pAniso.value uU x + ε) ∧
      ∀ j : Fin N, (W1p.gradient W_log₂ x) j =
        (W1pAniso.value uU x + ε)⁻¹ * W1pAniso.partialDerivLp Fact.out uU j x := by
    have hgrad_all : ∀ᵐ x ∂volume.restrict (B₂ : Set _), ∀ j : Fin N,
        (W1p.gradient W_log₂ x) j =
          η_log x * deriv (TauCeti.PDE.logTest 0 ε) (W1pAniso.value uU x) *
            W1pAniso.partialDerivLp Fact.out uU j x +
          TauCeti.PDE.logTest 0 ε (W1pAniso.value uU x) * partialDerivTestFun η_log_d j x := by
      have hg_r := W1p.gradient_restrictL_ae hB24 W_log.1
      rw [ae_all_iff]; intro j
      filter_upwards [hg_r, ae_mono (Measure.restrict_mono hB24_set le_rfl) (hWlog_grad j)]
        with x hx1 hx2
      rw [hx1]; exact hx2
    filter_upwards [W1p.value_restrictL_ae hB24 W_log.1,
      ae_mono (Measure.restrict_mono hB24_set le_rfl) hWlog_val, hgrad_all,
      ae_mono (Measure.restrict_mono hB24_set le_rfl) hu_boundsU,
      ae_restrict_mem measurableSet_ball] with x hvr hfv hgx ⟨hu0, _⟩ hx2
    have hx3 : x ∈ Metric.ball y (3 * r) := hB23 hx2
    have hη1 : η_log x = 1 := hη_one x (Metric.ball_subset_closedBall hx3)
    have hg0 : ∇ η_log x = 0 := by
      have hev : η_log =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hx3) fun z hz ↦ hη_one z (Metric.ball_subset_closedBall hz)
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hvr, hfv]; change η_log x * TauCeti.PDE.logTest 0 ε _ = _
      rw [hη1, one_mul, TauCeti.PDE.logTest_eq_of_ge hu0, sub_zero]
    · rw [hgx j, partialDerivTestFun_apply]
      change η_log x * deriv (TauCeti.PDE.logTest 0 ε) _ * _ +
          TauCeti.PDE.logTest 0 ε _ * (∇ η_log x) j = _
      rw [hη1, one_mul, TauCeti.PDE.deriv_logTest_eq_of_ge hε hu0, sub_zero, hg0, PiLp.zero_apply,
        mul_zero, add_zero]
  -- Negative-power Caccioppoli at `γ = p₀ - 1` bounds `‖∇ W_log₂‖_{L^{p₀}(B₂)}`.
  obtain ⟨η_c, hηc_sm, hηc_c, hηc_01, hηc_one, hηc_B, hηc_grad⟩ :=
    hcut y (r := 2 * r) (R := 3 * r) (by positivity) (by linarith)
  let η_c_d : 𝓓(B₄, ℝ) := ⟨η_c, hηc_sm, hηc_c, hηc_B.trans hB34⟩
  have hcac := huU.caccioppoli_negPow_ball hp₀2 hp_iso hα hαΛ hε hp₀1 ha_measU ha_boundsU
    hu_boundsU u_cut η_c_d hηc_01 huc_nn (huc_eq.mono fun x hx hηx ↦
      hx (Metric.ball_subset_ball (by linarith) (hηc_B (subset_tsupport _ hηx))))
  have hgrad_Wlog₂_le : ‖W1p.gradient W_log₂‖ₑ ≤
      ENNReal.ofReal (C_g / r) * volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹ := by
    have hgn_m : AEStronglyMeasurable (W1p.gradient W_log₂) (volume.restrict (B₂ : Set _)) :=
      Lp.aestronglyMeasurable _
    have hgn_int : IntegrableOn (fun x ↦ ‖W1p.gradient W_log₂ x‖ ^ p₀) (B₂ : Set _) volume := by
      have hm : MemLp (W1p.gradient W_log₂) (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _)) :=
        Lp.memLp _
      change Integrable _ (volume.restrict (B₂ : Set (EuclideanSpace ℝ (Fin N))))
      simpa [ENNReal.toReal_ofReal hp₀_pos.le] using
        hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top
    have hdu_int (j : Fin N) : IntegrableOn
        (fun x ↦ η_c x ^ n * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
          |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀) (B₄ : Set _) volume := by
      have hdu_lp : MemLp (W1pAniso.partialDerivLp Fact.out uU j) (ENNReal.ofReal p₀)
          (volume.restrict (B₄ : Set _)) := by
        simpa only [hp_iso j] using Lp.memLp (W1pAniso.partialDerivLp Fact.out uU j)
      have hdu_i : IntegrableOn (fun x ↦ |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀)
          (B₄ : Set _) volume := by
        change Integrable _ (volume.restrict (B₄ : Set (EuclideanSpace ℝ (Fin N))))
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp₀_pos.le] using
          hdu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top
      refine (hdu_i.const_mul (ε ^ (-(p₀ - 1) - 1))).mono'
        ((((hηc_sm.continuous.pow n).aestronglyMeasurable.restrict.mul
          ((((Lp.aestronglyMeasurable (W1pAniso.value uU)).aemeasurable.add_const ε).pow_const
            (-(p₀ - 1) - 1)).aestronglyMeasurable)).mul hdu_i.aestronglyMeasurable)) ?_
      filter_upwards [hu_boundsU] with x ⟨_, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hηc_01 x).1 n)
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))]
      have h1 : η_c x ^ n * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) ≤ ε ^ (-(p₀ - 1) - 1) :=
        (mul_le_mul (pow_le_one₀ (hηc_01 x).1 (hηc_01 x).2)
          (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith))
          (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
    let g_sum : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (N : ℝ) ^ (p₀ / 2) * ∑ j : Fin N,
      η_c x ^ n * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀
    have hg_int : IntegrableOn g_sum (B₄ : Set _) volume :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hdu_int j).const_mul _
    have hpt : ∀ᵐ x ∂volume.restrict (B₂ : Set _), ‖W1p.gradient W_log₂ x‖ ^ p₀ ≤ g_sum x := by
      filter_upwards [hWlog₂_eq, ae_mono (Measure.restrict_mono hB24_set le_rfl) hu_boundsU,
        ae_restrict_mem measurableSet_ball] with x ⟨_, hgx⟩ ⟨_, _⟩ hx2
      have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
      refine (euclidean_norm_rpow_le_sum hp₀_pos _).trans_eq ?_
      dsimp only [g_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hgx j, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        abs_of_pos (inv_pos.mpr hv_pos), Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le,
        hηc_one x (Metric.ball_subset_closedBall hx2), one_pow, one_mul,
        show -p₀ = -(p₀ - 1) - 1 by ring]
    have hg_nn : 0 ≤ᵐ[volume.restrict (B₄ : Set _)] g_sum :=
      Filter.Eventually.mono hu_boundsU fun x ⟨_, _⟩ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (hηc_01 x).1 _)
          (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))
    have hRHS_j (j : Fin N) : ∫ x in (B₄ : Set _),
        (W1pAniso.value uU x + ε) ^ (p₀ - 1 - (p₀ - 1)) * |partialDerivTestFun η_c_d j x| ^ p₀
          ∂volume ≤
        (c_η / r) ^ p₀ * volume.real (Metric.ball y (3 * r)) := by
      have hrpow0 : ∀ x, (W1pAniso.value uU x + ε) ^ (p₀ - 1 - (p₀ - 1)) = 1 := fun x ↦ by
        simp [sub_self, Real.rpow_zero]
      simp_rw [hrpow0, one_mul]
      have hrestrict : ∫ x in (B₄ : Set _), |partialDerivTestFun η_c_d j x| ^ p₀ ∂volume =
          ∫ x in Metric.ball y (3 * r), |partialDerivTestFun η_c_d j x| ^ p₀ ∂volume := by
        rw [show (B₄ : Set (EuclideanSpace ℝ (Fin N))) = Metric.ball y (4 * r) from rfl,
          ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx3 : x ∈ Metric.ball y (3 * r)
        · rw [indicator_of_mem (Metric.ball_subset_ball (by linarith) hx3), indicator_of_mem hx3]
        · have hd0 : partialDerivTestFun η_c_d j x = 0 := by
            have hfd : fderiv ℝ (η_c_d : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun ht ↦ hx3 (hηc_B (tsupport_fderiv_subset ℝ ht))
            rw [partialDerivTestFun_apply, gradient, hfd, map_zero, PiLp.zero_apply]
          by_cases hx4 : x ∈ Metric.ball y (4 * r)
          · rw [indicator_of_mem hx4, indicator_of_notMem hx3, hd0, abs_zero,
              Real.zero_rpow hp₀_pos.ne']
          · rw [indicator_of_notMem hx4, indicator_of_notMem hx3]
      rw [hrestrict]
      have hpt_cont : Continuous (fun x ↦ partialDerivTestFun η_c_d j x) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
          ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            (η_c_d.contDiff.continuous_fderiv (by simp)))
      have hd_le (x : EuclideanSpace ℝ (Fin N)) : |partialDerivTestFun η_c_d j x| ≤ c_η / r := by
        rw [partialDerivTestFun_apply]
        have h1 : |(∇ (η_c : _ → ℝ) x) j| ≤ ‖∇ (η_c : _ → ℝ) x‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ (η_c : _ → ℝ) x) j
        refine h1.trans ?_
        simpa only [show 3 * r - 2 * r = r by ring] using hηc_grad x
      have hint_j : IntegrableOn (fun x ↦ |partialDerivTestFun η_c_d j x| ^ p₀)
          (Metric.ball y (3 * r)) volume :=
        ((hpt_cont.abs.rpow_const fun _ ↦ Or.inr hp₀_pos.le).continuousOn.integrableOn_compact
          (isCompact_closedBall y (3 * r))).mono_set Metric.ball_subset_closedBall
      have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (c_η / r) ^ p₀)
          (Metric.ball y (3 * r)) volume :=
        integrableOn_const measure_ball_lt_top.ne
      refine (integral_mono hint_j hconst_int fun x ↦
        Real.rpow_le_rpow (abs_nonneg _) (hd_le x) hp₀_pos.le).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hvol_32 : volume.real (Metric.ball y (3 * r)) =
        ((3 : ℝ) / 2) ^ N * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) := by
      change volume.real (Metric.ball y (3 * r)) =
        ((3 : ℝ) / 2) ^ N * volume.real (Metric.ball y (2 * r))
      rw [TauCeti.PDE.volume_real_ball_eq_pow y (by positivity),
        TauCeti.PDE.volume_real_ball_eq_pow y (by positivity), ← mul_assoc]
      congr 1
      rw [← mul_pow, show (3 : ℝ) / 2 * (2 * r) = 3 * r by ring]
    have hC_eq : (N : ℝ) ^ (p₀ / 2) * (C_cac * ((N : ℝ) * ((c_η / r) ^ p₀ *
        (((3 : ℝ) / 2) ^ N * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))))))) =
        (C_g / r) ^ p₀ * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [Real.div_rpow hc_η.le hr.le, Real.div_rpow hC_g_pos.le hr.le]
      dsimp only [C_g]
      rw [Real.mul_rpow (by positivity) hc_η.le, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hp₀_pos.ne', Real.rpow_one, Real.rpow_add hN_pos, Real.rpow_one]
      ring
    have hgrad_real : ∫ x in (B₂ : Set _), ‖W1p.gradient W_log₂ x‖ ^ p₀ ∂volume ≤
        (C_g / r) ^ p₀ * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) := calc
      _ ≤ ∫ x in (B₂ : Set _), g_sum x ∂volume :=
          integral_mono_ae hgn_int (hg_int.mono_set hB24_set) hpt
      _ ≤ ∫ x in (B₄ : Set _), g_sum x ∂volume :=
          MeasureTheory.setIntegral_mono_set hg_int hg_nn (Eventually.of_forall hB24_set)
      _ = (N : ℝ) ^ (p₀ / 2) * ∑ j : Fin N, ∫ x in (B₄ : Set _),
            η_c x ^ n * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
              |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume := by
          dsimp only [g_sum]
          rw [integral_const_mul,
            MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hdu_int j]
      _ ≤ (N : ℝ) ^ (p₀ / 2) * (C_cac * ∑ j : Fin N, ∫ x in (B₄ : Set _),
            (W1pAniso.value uU x + ε) ^ (p₀ - 1 - (p₀ - 1)) *
              |partialDerivTestFun η_c_d j x| ^ p₀ ∂volume) :=
          mul_le_mul_of_nonneg_left hcac (by positivity)
      _ ≤ (N : ℝ) ^ (p₀ / 2) * (C_cac * ∑ _j : Fin N,
            ((c_η / r) ^ p₀ * volume.real (Metric.ball y (3 * r)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ hRHS_j j) hC_cac_pos.le) (by positivity)
      _ = (C_g / r) ^ p₀ * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hvol_32, hC_eq]
    have hlint_eq : ∫⁻ x in (B₂ : Set _), ‖W1p.gradient W_log₂ x‖ₑ ^ p₀ ∂volume =
        ENNReal.ofReal (∫ x in (B₂ : Set _), ‖W1p.gradient W_log₂ x‖ ^ p₀ ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgn_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le]
    rw [Lp.eNorm_def]
    change eLpNorm (W1p.gradient W_log₂) (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _)) ≤ _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀_pos).ne'
      ENNReal.ofReal_ne_top hgn_m, ENNReal.toReal_ofReal hp₀_pos.le, hlint_eq, one_div]
    refine (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal hgrad_real) (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_measureReal (s := (B₂ : Set (EuclideanSpace ℝ (Fin N)))) measure_ball_lt_top.ne,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (div_nonneg hC_g_pos.le hr.le), mul_inv_cancel₀ hp₀_pos.ne', Real.rpow_one]
  refine ⟨W_log₂, ?_, hgrad_Wlog₂_le⟩
  have hdu_B4 : ∀ᵐ x ∂volume.restrict (B₄ : Set _), ∀ j : Fin N,
      W1pAniso.partialDerivLp Fact.out uU j x = W1pAniso.partialDerivLp Fact.out u j x :=
    ae_all_iff.mpr fun j ↦
      W1pAniso.partialDerivLp_restrictSubOpen_ae (U := B₄) Fact.out hB4 u j
  filter_upwards [hWlog₂_eq, ae_mono (Measure.restrict_mono hB24_set le_rfl) hval_B4,
    ae_mono (Measure.restrict_mono hB24_set le_rfl) hdu_B4] with x ⟨hv, hg⟩ hvU hdu
  exact ⟨by rw [hv, hvU], fun j ↦ by rw [hg j, hvU, hdu j]⟩

private lemma iso_ball_log_cutoff_grad_bound {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ}
    (hp₀2 : 2 ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) :
    ∃ C_grad : ℝ, 0 < C_grad ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)],
        (∀ j, p j = p₀) → ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
        {M : ℝ}, 0 ≤ M → ∀ {y : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
        IsAnisoWeakSupersol a 0 u →
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), α ≤ a x ∧ a x ≤ Λ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M) →
        Metric.ball y (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (w_iso : W1p0 volume ⟨Metric.ball y (2 * r), Metric.isOpen_ball⟩ (ENNReal.ofReal p₀))
            (m₂ : ℝ),
            ((W1p.value w_iso.1 : EuclideanSpace ℝ (Fin N) → ℝ)
              =ᵐ[volume.restrict (Metric.ball y r)]
              fun x ↦ Real.log (W1pAniso.value u x + ε) - m₂) ∧
            ‖W1p.gradient w_iso.1‖ₑ ≤
              ENNReal.ofReal (C_grad / r) * volume (Metric.ball y (2 * r)) ^ p₀⁻¹ := by
  have _ : NeZero N := ⟨by omega⟩
  have hp₀_pos : 0 < p₀ := by linarith
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨C_g, hC_g_pos, hlog_cacc⟩ := iso_ball_log_grad_caccioppoli hN hp₀2 hα hαΛ
  let C_grad : ℝ := C_g + c_η * (2 ^ (N + 2) * C_g)
  have hC_grad_pos : 0 < C_grad := by dsimp only [C_grad]; positivity
  refine ⟨C_grad, hC_grad_pos, ?_⟩
  intro Omega p _ hp_iso a u M hM y r hr hu ha_meas ha_bounds hu_bounds hB4 ε hε
  obtain ⟨W_log₂, hWlog₂_eq, hgrad_Wlog₂_le⟩ :=
    hlog_cacc hp_iso hM hr hu ha_meas ha_bounds hu_bounds hB4 hε
  let B₂ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (2 * r), Metric.isOpen_ball⟩
  have hB24 : (B₂ : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set _) :=
    (Metric.ball_subset_ball (by linarith : 2 * r ≤ 4 * r)).trans hB4
  have hBr2 : Metric.ball y r ⊆ (B₂ : Set _) := Metric.ball_subset_ball (by linarith)
  have hBr4 : Metric.ball y r ⊆ (Omega : Set _) := hBr2.trans hB24
  -- Apply Poincaré–Wirtinger on `B₂` and cut off `log(u + ε) - m₂` on `B₂`.
  let m₂ : ℝ := ⨍ x in (B₂ : Set _), W1p.value W_log₂ x ∂volume
  have hPW := TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball (mu := volume) (Omega := B₂)
    (p := ENNReal.ofReal p₀) ENNReal.ofReal_ne_top (c := y) (R := 2 * r) rfl W_log₂
  rw [finrank_euclideanSpace_fin] at hPW
  have hPW_bd : eLpNorm (fun x ↦ W1p.value W_log₂ x - m₂) (ENNReal.ofReal p₀)
      (volume.restrict (B₂ : Set _)) ≤
      ENNReal.ofReal (2 ^ (N + 2) * C_g) *
        volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹ := by
    refine (hPW.trans (mul_le_mul' le_rfl hgrad_Wlog₂_le)).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [pow_succ]; field_simp [hr.ne']; ring
  let u₂ : W1pAniso B₂ p := W1pAniso.restrictSubOpen hB24 u
  have hval_2 : (W1pAniso.value u₂ : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (B₂ : Set _)] W1pAniso.value u :=
    W1pAniso.value_restrictSubOpen_ae (U := B₂) hB24 u
  have hu₂_bounds : ∀ᵐ x ∂volume.restrict (B₂ : Set _),
      0 ≤ W1pAniso.value u₂ x ∧ W1pAniso.value u₂ x ≤ M := by
    filter_upwards [hval_2, ae_mono (Measure.restrict_mono hB24 le_rfl) hu_bounds]
      with x h1 h2
    rwa [h1]
  obtain ⟨η₁₂, hη12_sm, hη12_c, hη12_01, hη12_one, hη12_B, hη12_grad⟩ :=
    hcut y (r := r) (R := 2 * r) hr.le (by linarith)
  let η₁₂_d : 𝓓(B₂, ℝ) := ⟨η₁₂, hη12_sm, hη12_c, hη12_B⟩
  let Φ : ℝ → ℝ := fun t ↦ TauCeti.PDE.logTest 0 ε t - m₂
  have hΦ : ContDiff ℝ 1 Φ := (TauCeti.PDE.contDiff_logTest (a := 0) hε).sub contDiff_const
  have hΦ_deriv (t : ℝ) : |deriv Φ t| ≤ ε⁻¹ := by
    rw [show deriv Φ t = deriv (TauCeti.PDE.logTest 0 ε) t from
      ((((TauCeti.PDE.contDiff_logTest (a := 0) hε).differentiable
        one_ne_zero t).hasDerivAt).sub_const m₂).deriv]
    exact TauCeti.PDE.abs_deriv_logTest_le hε t
  obtain ⟨w_iso, hw_val, hw_grad⟩ := exists_isoW1p0_mul_contDiffComp hp_iso hu₂_bounds η₁₂_d
    hΦ (inv_nonneg.mpr hε.le) hΦ_deriv
  -- Bound `‖∇ w_iso.1‖_{L^{p₀}(B₂)}` via `∇ w_iso = η₁₂ • ∇ W_log₂ + (W_log₂ - m₂) • ∇ η₁₂`.
  have hgrad_w_bd : ‖W1p.gradient w_iso.1‖ₑ ≤
      ENNReal.ofReal (C_grad / r) * volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹ := by
    let g₁ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ η₁₂ x • W1p.gradient W_log₂ x
    let g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ (W1p.value W_log₂ x - m₂) • gradient η₁₂ x
    have hdu₂_all : ∀ᵐ x ∂volume.restrict (B₂ : Set _), ∀ j : Fin N,
        W1pAniso.partialDerivLp Fact.out u₂ j x = W1pAniso.partialDerivLp Fact.out u j x :=
      ae_all_iff.mpr fun j ↦
        W1pAniso.partialDerivLp_restrictSubOpen_ae (U := B₂) Fact.out hB24 u j
    have hg_ae : (W1p.gradient w_iso.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        =ᵐ[volume.restrict (B₂ : Set _)] (g₁ + g₂) := by
      filter_upwards [ae_all_iff.mpr hw_grad, hval_2, hdu₂_all, hWlog₂_eq,
        ae_mono (Measure.restrict_mono hB24 le_rfl) hu_bounds]
        with x hwx hvx hdx ⟨hWv, hWg⟩ ⟨hu0, _⟩
      ext j
      change (W1p.gradient w_iso.1 x) j =
        η₁₂ x * (W1p.gradient W_log₂ x) j + (W1p.value W_log₂ x - m₂) * (gradient η₁₂ x) j
      rw [hwx j, hvx, hdx j, hWv, hWg j, partialDerivTestFun_apply]
      change η₁₂ x * deriv (fun t ↦ TauCeti.PDE.logTest 0 ε t - m₂) (W1pAniso.value u x) *
          W1pAniso.partialDerivLp Fact.out u j x +
        (TauCeti.PDE.logTest 0 ε (W1pAniso.value u x) - m₂) * (gradient η₁₂ x) j =
        η₁₂ x * ((W1pAniso.value u x + ε)⁻¹ * W1pAniso.partialDerivLp Fact.out u j x) +
        (Real.log (W1pAniso.value u x + ε) - m₂) * (gradient η₁₂ x) j
      rw [show deriv (fun t ↦ TauCeti.PDE.logTest 0 ε t - m₂) (W1pAniso.value u x) =
          deriv (TauCeti.PDE.logTest 0 ε) (W1pAniso.value u x) from
        ((TauCeti.PDE.contDiff_logTest (a := 0) hε).differentiable one_ne_zero _
          |>.hasDerivAt.sub_const m₂).deriv,
        TauCeti.PDE.deriv_logTest_eq_of_ge hε hu0, TauCeti.PDE.logTest_eq_of_ge hu0, sub_zero]
      ring
    have hg₁_m : AEStronglyMeasurable g₁ (volume.restrict (B₂ : Set _)) :=
      hη12_sm.continuous.aestronglyMeasurable.restrict.smul (Lp.aestronglyMeasurable _)
    have hgradη_cont : Continuous (gradient η₁₂) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη12_sm.continuous_fderiv (by simp))
    have hg₂_m : AEStronglyMeasurable g₂ (volume.restrict (B₂ : Set _)) :=
      ((Lp.aestronglyMeasurable (W1p.value W_log₂)).sub
        aestronglyMeasurable_const).smul hgradη_cont.aestronglyMeasurable.restrict
    have hg₁_bd : eLpNorm g₁ (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _)) ≤
        ‖W1p.gradient W_log₂‖ₑ := by
      rw [Lp.eNorm_def]
      refine eLpNorm_mono_eNorm hg₁_m fun x ↦ ?_
      dsimp only [g₁]
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hη12_01 x).1]
      exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr (hη12_01 x).2)
    have hg₂_bd : eLpNorm g₂ (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _)) ≤
        ENNReal.ofReal (c_η / r) *
          eLpNorm (fun x ↦ W1p.value W_log₂ x - m₂) (ENNReal.ofReal p₀)
            (volume.restrict (B₂ : Set _)) := by
      have hsc := eLpNorm_mono_eNorm (p := ENNReal.ofReal p₀) (μ := volume.restrict (B₂ : Set _))
        (f := g₂) (g := fun x ↦ (c_η / r) * (W1p.value W_log₂ x - m₂)) hg₂_m fun x ↦ by
        dsimp only [g₂]
        rw [eNorm_smul, eNorm_mul, mul_comm ‖W1p.value W_log₂ x - m₂‖ₑ]
        refine mul_le_mul' ?_ le_rfl
        rw [← ofReal_norm (gradient η₁₂ x), Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (div_nonneg hc_η.le hr.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [show 2 * r - r = r by ring] using hη12_grad x
      refine hsc.trans_eq ?_
      rw [show (fun x ↦ (c_η / r) * (W1p.value W_log₂ x - m₂)) =
          (c_η / r) • (fun x ↦ W1p.value W_log₂ x - m₂) from by ext; simp [smul_eq_mul],
        eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (div_nonneg hc_η.le hr.le)]
    rw [Lp.eNorm_def, eLpNorm_congr_ae hg_ae]
    refine (eLpNorm_add_le Fact.out).trans ?_
    calc eLpNorm g₁ (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _)) +
          eLpNorm g₂ (ENNReal.ofReal p₀) (volume.restrict (B₂ : Set _))
        ≤ ‖W1p.gradient W_log₂‖ₑ + ENNReal.ofReal (c_η / r) *
            eLpNorm (fun x ↦ W1p.value W_log₂ x - m₂) (ENNReal.ofReal p₀)
              (volume.restrict (B₂ : Set _)) := add_le_add hg₁_bd hg₂_bd
      _ ≤ ENNReal.ofReal (C_g / r) * volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹ +
            ENNReal.ofReal (c_η / r) *
              (ENNReal.ofReal (2 ^ (N + 2) * C_g) *
                volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹) :=
          add_le_add hgrad_Wlog₂_le (mul_le_mul' le_rfl hPW_bd)
      _ = ENNReal.ofReal (C_grad / r) *
            volume (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ p₀⁻¹ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hc_η.le hr.le), ← add_mul,
            ← ENNReal.ofReal_add (div_nonneg hC_g_pos.le hr.le) (by positivity)]
          congr 2; dsimp only [C_grad]; ring
  refine ⟨w_iso, m₂, ?_, hgrad_w_bd⟩
  filter_upwards [ae_mono (Measure.restrict_mono hBr2 le_rfl) hw_val,
    ae_mono (Measure.restrict_mono hBr2 le_rfl) hval_2,
    ae_mono (Measure.restrict_mono hBr4 le_rfl) hu_bounds,
    ae_restrict_mem measurableSet_ball] with x h1 h2 ⟨hu0, _⟩ hxr
  rw [h1, h2]
  change η₁₂ x * Φ (W1pAniso.value u x) = _
  rw [hη12_one x (Metric.ball_subset_closedBall hxr), one_mul]
  dsimp only [Φ]
  rw [TauCeti.PDE.logTest_eq_of_ge hu0, sub_zero]

private lemma iso_ball_weakHarnack_supercritical {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ}
    (hp₀N : (N : ℝ) < p₀) {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) {β : ℝ} (hβ_pos : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)],
        (∀ j, p j = p₀) → ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
        {M : ℝ}, 0 ≤ M → ∀ {y : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
        IsAnisoWeakSupersol a 0 u →
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), α ≤ a x ∧ a x ≤ Λ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M) →
        Metric.ball y (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) →
        ∀ {ε : ℝ}, 0 < ε →
          (((⨍⁻ x in Metric.ball y r,
              ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal) ≤
            ENNReal.ofReal C *
              ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hp₀2 : 2 ≤ p₀ := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 0 < p₀ - 1 := by linarith
  have _ : Fact (1 ≤ ENNReal.ofReal p₀) := aniso_fact_one_le (by linarith : 1 ≤ p₀)
  obtain ⟨C_grad, hC_grad_pos, hlog_grad⟩ :=
    iso_ball_log_cutoff_grad_bound hN hp₀2 hα hαΛ
  let vol1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let C_M : ℝ := 2 ^ (N + 1) / ((N : ℝ) * vol1) *
    ((N : ℝ) * vol1 * (p₀ - 1) / (p₀ - (N : ℝ))) ^ (1 - 1 / p₀) * 2 ^ (1 - (N : ℝ) / p₀)
  have hC_M_nn : 0 ≤ C_M := by
    have : 0 < p₀ - (N : ℝ) := sub_pos.mpr hp₀N
    dsimp only [C_M]; positivity
  let C_osc : ℝ := 2 * C_M * C_grad * vol1 ^ (1 / p₀)
  refine ⟨Real.exp C_osc, Real.exp_pos C_osc, ?_⟩
  intro Omega p _ hp_iso a u M hM y r hr hu ha_meas ha_bounds hu_bounds hB4 ε hε
  obtain ⟨w_iso, m₂, hw_ae, hgrad_w_bd⟩ :=
    hlog_grad hp_iso hM hr hu ha_meas ha_bounds hu_bounds hB4 hε
  let B₂ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (2 * r), Metric.isOpen_ball⟩
  have hBr2 : Metric.ball y r ⊆ (B₂ : Set _) := Metric.ball_subset_ball (by linarith)
  have hBr4 : Metric.ball y r ⊆ (Omega : Set _) :=
    (Metric.ball_subset_ball (by linarith : r ≤ 4 * r)).trans hB4
  -- Extend `w_iso` by zero to `ℝ^N` and apply Morrey's embedding.
  let pNN : ℝ≥0 := p₀.toNNReal
  have hpNN_coe : (pNN : ℝ) = p₀ := Real.coe_toNNReal p₀ hp₀_pos.le
  have _ : Fact (1 ≤ (pNN : ℝ≥0∞)) :=
    ⟨by rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one,
      hpNN_coe]; linarith⟩
  have hp_gt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0) < pNN := by
    rw [finrank_euclideanSpace_fin, ← NNReal.coe_lt_coe, NNReal.coe_natCast, hpNN_coe]
    exact hp₀N
  let W_ext : W1p0 volume ⊤ (ENNReal.ofReal p₀) := TauCeti.W1p0.extendByZeroL le_top w_iso
  let W_ext_nn : W1p volume ⊤ (pNN : ℝ≥0∞) := W_ext.1
  let g : EuclideanSpace ℝ (Fin N) → ℝ := TauCeti.W1p.morreyRepresentative W_ext_nn hp_gt
  have hg_hold := TauCeti.W1p.holderWith_morreyRepresentative W_ext_nn hp_gt
  change HolderWith _ _ g at hg_hold
  rw [finrank_euclideanSpace_fin, hpNN_coe] at hg_hold
  have hnorm_ext : ‖W1p.gradient W_ext_nn‖ ≤
      (C_grad / r) * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / p₀) := by
    have h1 : ‖W1p.gradient W_ext_nn‖ = ‖W1p.gradient w_iso.1‖ :=
      TauCeti.W1p0.norm_gradient_extendByZeroL le_top w_iso
    rw [h1, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
    have h2 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        measure_ball_lt_top.ne)) hgrad_w_bd
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hC_grad_pos.le hr.le),
      ← ENNReal.toReal_rpow, ← measureReal_def, ← one_div] at h2
    exact h2
  have hg_osc : ∀ x₁ ∈ Metric.ball y r, ∀ x₂ ∈ Metric.ball y r, g x₁ - g x₂ ≤ C_osc := by
    intro x₁ hx₁ x₂ hx₂
    have hdist : dist x₁ x₂ ≤ 2 * r := by
      rw [Metric.mem_ball] at hx₁ hx₂
      linarith [dist_triangle x₁ y x₂, dist_comm y x₂]
    have hC_M_eq :
        ((Real.toNNReal (2 ^ (N + 1) / ((N : ℝ) * vol1) *
          ((N : ℝ) * vol1 * (p₀ - 1) / (p₀ - (N : ℝ))) ^ (1 - 1 / p₀) *
          2 ^ (1 - (N : ℝ) / p₀)) *
            ‖W1p.gradient W_ext_nn‖₊ : ℝ≥0) : ℝ) =
        C_M * ‖W1p.gradient W_ext_nn‖ := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hC_M_nn, coe_nnNorm]
    have hr_exp : ((1 - (N : ℝ≥0) / pNN : ℝ≥0) : ℝ) = 1 - (N : ℝ) / p₀ := by
      have hdiv_le : (N : ℝ≥0) / pNN ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, hpNN_coe, NNReal.coe_one]
        exact (div_le_one hp₀_pos).mpr hp₀N.le
      rw [NNReal.coe_sub hdiv_le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, hpNN_coe]
    have hle : |g x₁ - g x₂| ≤ C_M * ‖W1p.gradient W_ext_nn‖ * (2 * r) ^ (1 - (N : ℝ) / p₀) := by
      have h0 := hg_hold.dist_le_of_le hdist
      rwa [Real.dist_eq, hC_M_eq, hr_exp] at h0
    have hvol2 : volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / p₀) =
        (2 * r) ^ ((N : ℝ) / p₀) * vol1 ^ (1 / p₀) := by
      change volume.real (Metric.ball y (2 * r)) ^ (1 / p₀) = _
      rw [TauCeti.PDE.volume_real_ball_eq_pow y (by positivity),
        Real.mul_rpow (pow_nonneg (by positivity) N) hvol1_pos.le, ← Real.rpow_natCast (2 * r) N,
        ← Real.rpow_mul (by positivity), mul_one_div]
    have hpow_cancel : r⁻¹ * (2 * r) ^ ((N : ℝ) / p₀) * (2 * r) ^ (1 - (N : ℝ) / p₀) = 2 := by
      rw [mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * r), add_sub_cancel, Real.rpow_one]
      field_simp [hr.ne']
    calc g x₁ - g x₂ ≤ |g x₁ - g x₂| := le_abs_self _
      _ ≤ C_M * ‖W1p.gradient W_ext_nn‖ * (2 * r) ^ (1 - (N : ℝ) / p₀) := hle
      _ ≤ C_M * ((C_grad / r) * volume.real (B₂ : Set (EuclideanSpace ℝ (Fin N))) ^ (1 / p₀)) *
            (2 * r) ^ (1 - (N : ℝ) / p₀) := by gcongr
      _ = C_M * C_grad * vol1 ^ (1 / p₀) *
            (r⁻¹ * (2 * r) ^ ((N : ℝ) / p₀) * (2 * r) ^ (1 - (N : ℝ) / p₀)) := by
          rw [hvol2, div_eq_mul_inv]; ring
      _ = C_osc := by rw [hpow_cancel]; dsimp only [C_osc]; ring
  have hg_ae : ∀ᵐ x ∂volume.restrict (Metric.ball y r),
      g x = Real.log (W1pAniso.value u x + ε) - m₂ := by
    have hW_r : (W1p.value W_ext_nn : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Metric.ball y r)] g :=
      ae_mono Measure.restrict_le_self
        (TauCeti.W1p.value_ae_eq_morreyRepresentative W_ext_nn hp_gt)
    have hW_rest : (W1p.value W_ext_nn : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (B₂ : Set _)] W1p.value w_iso.1 := by
      have hr1 := W1p.value_restrictL_ae (le_top : B₂ ≤ ⊤) W_ext.1
      rw [TauCeti.W1p0.restrictL_extendByZeroL le_top w_iso] at hr1
      exact hr1.symm
    filter_upwards [hW_r, ae_mono (Measure.restrict_mono hBr2 le_rfl) hW_rest, hw_ae]
      with x h1 h2 h3
    rw [← h1, h2, h3]
  have hε_le_inf : (ε : EReal) ≤
      ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r := by
    refine le_ballEssInf_iff.mpr ?_
    filter_upwards [ae_mono (Measure.restrict_mono hBr4 le_rfl) hu_bounds] with x ⟨hu0, _⟩
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  cases hinf : ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r with
  | bot => rw [hinf] at hε_le_inf; exact absurd hε_le_inf (not_le.mpr (EReal.bot_lt_coe ε))
  | top =>
    have hc_pos : (0 : EReal) < (ENNReal.ofReal (Real.exp C_osc) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos C_osc).le]
      exact EReal.coe_pos.mpr (Real.exp_pos C_osc)
    rw [EReal.mul_top_of_pos hc_pos]; exact le_top
  | coe m_inf =>
    rw [hinf, EReal.coe_le_coe_iff] at hε_le_inf
    have hm_pos : 0 < m_inf := hε.trans_le hε_le_inf
    have hu_le_ae : ∀ᵐ x₁ ∂volume.restrict (Metric.ball y r),
        W1pAniso.value u x₁ + ε ≤ Real.exp C_osc * m_inf := by
      have h_all_k : ∀ᵐ x₁ ∂volume.restrict (Metric.ball y r), ∀ k : ℕ,
          W1pAniso.value u x₁ + ε ≤ Real.exp C_osc * (m_inf + ((k : ℝ) + 1)⁻¹) := by
        rw [ae_all_iff]; intro k
        have hnot_all : ¬ ∀ᵐ x₂ ∂volume.restrict (Metric.ball y r),
            m_inf + ((k : ℝ) + 1)⁻¹ ≤ W1pAniso.value u x₂ + ε := by
          intro h_ae
          have hle : ((m_inf + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) ≤ (m_inf : EReal) := by
            rw [← hinf]
            exact le_ballEssInf_iff.mpr
              (h_ae.mono fun _ hx ↦ EReal.coe_le_coe_iff.mpr hx)
          rw [EReal.coe_le_coe_iff] at hle
          have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
          linarith
        have hex : ∃ x₂ ∈ Metric.ball y r,
            g x₂ = Real.log (W1pAniso.value u x₂ + ε) - m₂ ∧
            0 ≤ W1pAniso.value u x₂ ∧
            W1pAniso.value u x₂ + ε < m_inf + ((k : ℝ) + 1)⁻¹ := by
          by_contra! hno
          apply hnot_all
          filter_upwards [ae_restrict_mem measurableSet_ball, hg_ae,
            ae_mono (Measure.restrict_mono hBr4 le_rfl) hu_bounds] with x₂ hx2 hg2 ⟨hu20, _⟩
          exact hno x₂ hx2 hg2 hu20
        obtain ⟨x₂, hx2, hg2, hu20, hlt2⟩ := hex
        have hv2_pos : 0 < W1pAniso.value u x₂ + ε := by linarith
        filter_upwards [ae_restrict_mem measurableSet_ball, hg_ae,
          ae_mono (Measure.restrict_mono hBr4 le_rfl) hu_bounds] with x₁ hx1 hg1 ⟨hu10, _⟩
        have hv1_pos : 0 < W1pAniso.value u x₁ + ε := by linarith
        have hdiff :
            Real.log ((W1pAniso.value u x₁ + ε) / (W1pAniso.value u x₂ + ε)) ≤ C_osc := by
          rw [Real.log_div hv1_pos.ne' hv2_pos.ne']
          have hosc := hg_osc x₁ hx1 x₂ hx2
          linarith
        have hdiv_le :
            (W1pAniso.value u x₁ + ε) / (W1pAniso.value u x₂ + ε) ≤ Real.exp C_osc := by
          rw [← Real.log_exp C_osc] at hdiff
          exact (Real.log_le_log_iff (div_pos hv1_pos hv2_pos) (Real.exp_pos C_osc)).mp hdiff
        calc W1pAniso.value u x₁ + ε
            ≤ Real.exp C_osc * (W1pAniso.value u x₂ + ε) := (div_le_iff₀ hv2_pos).mp hdiv_le
          _ ≤ Real.exp C_osc * (m_inf + ((k : ℝ) + 1)⁻¹) :=
              mul_le_mul_of_nonneg_left hlt2.le (Real.exp_pos C_osc).le
      filter_upwards [h_all_k] with x₁ hk
      have htend : Tendsto (fun k : ℕ ↦ Real.exp C_osc * (m_inf + ((k : ℝ) + 1)⁻¹)) atTop
          (𝓝 (Real.exp C_osc * (m_inf + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      rw [add_zero] at htend
      exact ge_of_tendsto htend (Eventually.of_forall hk)
    have havg_le : ⨍⁻ x in Metric.ball y r, ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
        ENNReal.ofReal (Real.exp C_osc * m_inf) ^ β := by
      have h1 : ⨍⁻ x in Metric.ball y r, ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
          ⨍⁻ _ in Metric.ball y r, ENNReal.ofReal (Real.exp C_osc * m_inf) ^ β ∂volume := by
        rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        exact mul_le_mul' le_rfl (lintegral_mono_ae (hu_le_ae.mono fun _ hx ↦
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hβ_pos.le))
      rwa [setLAverage_const
        (Metric.measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne] at h1
    have hpow_le : (⨍⁻ x in Metric.ball y r,
          ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) ≤
        ENNReal.ofReal (Real.exp C_osc) * ENNReal.ofReal m_inf := by
      refine (ENNReal.rpow_le_rpow havg_le (by positivity)).trans_eq ?_
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hβ_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_mul (Real.exp_pos C_osc).le]
    calc (((⨍⁻ x in Metric.ball y r,
            ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal (Real.exp C_osc) * ENNReal.ofReal m_inf : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpow_le
      _ = (ENNReal.ofReal (Real.exp C_osc) : EReal) * (m_inf : EReal) := by
          simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
            max_eq_left (Real.exp_pos C_osc).le, max_eq_left hm_pos.le]

end PrivateHelpers

/-! ### 2. Cube Weak Harnack Inequality and Connected Strong Minimum Principle -/

section CubeAndMinimumPrinciple

/-- Uniform weak Harnack inequality on coordinate `ℓ^∞` cubes for bounded nonnegative isotropic
weak supersolutions (`p_j = p₀ ≥ 2`, `N ≥ 2`), covering both `2 ≤ p₀ ≤ N` and `p₀ > N`, without
an `ε` shift. -/
theorem exists_isoAnisoWeakSupersol_cube_weakHarnack_le {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ}
    (hp₀2 : 2 ≤ p₀) {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) {β : ℝ} (hβ_pos : 0 < β)
    (hβ_bound : p₀ < (N : ℝ) → β < (N : ℝ) * (p₀ - 1) / ((N : ℝ) - p₀)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)],
        (∀ j, p j = p₀) → ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
        {M : ℝ}, 0 ≤ M → ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {ρ : ℝ}, 0 < ρ →
        IsAnisoWeakSupersol a 0 u →
        AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), α ≤ a x ∧ a x ≤ Λ) →
        (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
          0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M) →
        anisoOpenCube x₀ (3 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) →
        (((⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u x) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal C *
            cubeEssInf (fun x ↦ ((W1pAniso.value u x : ℝ) : EReal)) x₀ ρ := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨C_ball, hC_ball_pos, hball⟩ := (le_or_gt p₀ (N : ℝ)).elim
    (fun hp₀N ↦ exists_isoAnisoWeakSupersol_ball_weakHarnack_le hN hp₀2 hp₀N hα hαΛ hβ_pos
      hβ_bound)
    (fun hp₀N ↦ iso_ball_weakHarnack_supercritical hN hp₀N hα hαΛ hβ_pos)
  set C_step : ℝ := 2 ^ ((N : ℝ) / β) * C_ball
  have hC_step_pos : 0 < C_step := by dsimp only [C_step]; positivity
  set K : ℕ := 24 * N
  set M_grid : ℕ := 16 * N
  have hM_grid_pos : (0 : ℝ) < (M_grid : ℝ) := by dsimp only [M_grid]; positivity
  set N_grid : ℝ := ((2 * M_grid + 1 : ℕ) : ℝ) ^ N
  have hN_grid_pos : 0 < N_grid := by dsimp only [N_grid]; positivity
  set C : ℝ := (N_grid * (1 / 8 : ℝ) ^ N) ^ (1 / β) * C_ball * C_step ^ K
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro Omega p _ hp_iso a u M hM x₀ ρ hρ hu ha_meas ha_bounds hu_bounds hcube3
  set r : ℝ := ρ / 4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hcube2_sub : anisoOpenCube x₀ (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) :=
    (anisoOpenCube_mono_radius x₀ (by linarith)).trans hcube3
  have hcube1_sub : anisoOpenCube x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) :=
    (anisoOpenCube_mono_radius x₀ (by linarith)).trans hcube3
  have hz_ball_sub (z : EuclideanSpace ℝ (Fin N)) (hz : z ∈ anisoClosedCube x₀ (2 * ρ)) :
      Metric.ball z (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) := by
    refine Subset.trans (fun x hx ↦ ?_) hcube3
    rw [mem_anisoOpenCube_iff]; intro j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : |x j - z j| < ρ := by
      simpa [Real.norm_eq_abs, show 4 * r = ρ by dsimp only [r]; ring] using
        (PiLp.norm_apply_le (x - z) j).trans_lt hx
    have h2 : |z j - x₀ j| ≤ 2 * ρ := hz j
    linarith [abs_sub_le (x j) (z j) (x₀ j)]
  -- Grid covering `anisoOpenCube x₀ R` with centers in `anisoClosedCube x₀ R` for `R ≤ 2 * ρ`.
  let I_grid : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(M_grid : ℤ)) (M_grid : ℤ)
  have hI_ne : I_grid.Nonempty := ⟨fun _ ↦ 0, Fintype.mem_piFinset.mpr fun _ ↦
    Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩
  let gridPt (R : ℝ) (g : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
    x₀ + WithLp.toLp 2 (fun j : Fin N ↦ ((g j : ℝ) / (M_grid : ℝ)) * R)
  have hgrid_mem {R : ℝ} (hR : 0 ≤ R) (g : Fin N → ℤ) (hg : g ∈ I_grid) :
      gridPt R g ∈ anisoClosedCube x₀ R := by
    intro j
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hg j)
    have habs : |(g j : ℝ)| ≤ (M_grid : ℝ) := abs_le.mpr ⟨by exact_mod_cast hj.1,
      by exact_mod_cast hj.2⟩
    have hdiv : |(g j : ℝ) / (M_grid : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hM_grid_pos, div_le_one hM_grid_pos]; exact habs
    simpa [gridPt, abs_mul, abs_of_nonneg hR] using mul_le_of_le_one_left hR hdiv
  have hgrid_cover {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2 * ρ) :
      anisoOpenCube x₀ R ⊆ ⋃ g ∈ I_grid, Metric.ball (gridPt R g) r := fun x hx ↦ by
    let g : Fin N → ℤ := fun j ↦ ⌊((x j - x₀ j) / R) * (M_grid : ℝ)⌋
    have hg_mem : g ∈ I_grid := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr (by
      have hj := abs_lt.mp (hx j)
      have hlo : ((-(M_grid : ℤ) : ℤ) : ℝ) ≤ ((x j - x₀ j) / R) * (M_grid : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast]
        have : -1 < (x j - x₀ j) / R := (lt_div_iff₀ hR).mpr (by linarith)
        nlinarith
      have hhi : ((x j - x₀ j) / R) * (M_grid : ℝ) < ((M_grid : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
        have : (x j - x₀ j) / R < 1 := (div_lt_iff₀ hR).mpr (by linarith)
        nlinarith
      exact ⟨Int.le_floor.mpr hlo, (Int.floor_lt.mpr hhi).le⟩)
    refine mem_iUnion₂.mpr ⟨g, hg_mem, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hterm (j : Fin N) : ‖(x - gridPt R g) j‖ ^ 2 < r ^ 2 / (N : ℝ) := by
      have hdiff : (x - gridPt R g) j = (R / (M_grid : ℝ)) *
          (((x j - x₀ j) / R) * (M_grid : ℝ) - (g j : ℝ)) := by
        simp only [PiLp.sub_apply, PiLp.add_apply, gridPt]
        change (x j - (x₀ j + (g j : ℝ) / (M_grid : ℝ) * R)) = _
        field_simp [hR.ne', hM_grid_pos.ne']; ring
      have hfl0 : 0 ≤ ((x j - x₀ j) / R) * (M_grid : ℝ) - (g j : ℝ) :=
        sub_nonneg.mpr (Int.floor_le _)
      have hfl1 : ((x j - x₀ j) / R) * (M_grid : ℝ) - (g j : ℝ) < 1 :=
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
      have hnorm_lt : ‖(x - gridPt R g) j‖ < r / (2 * (N : ℝ)) := by
        rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (div_pos hR hM_grid_pos),
          abs_of_nonneg hfl0]
        calc (R / (M_grid : ℝ)) * (((x j - x₀ j) / R) * (M_grid : ℝ) - (g j : ℝ))
            < (R / (M_grid : ℝ)) * 1 := mul_lt_mul_of_pos_left hfl1 (div_pos hR hM_grid_pos)
          _ = R / (M_grid : ℝ) := mul_one _
          _ ≤ (2 * ρ) / (16 * (N : ℝ)) := by
              rw [show (M_grid : ℝ) = 16 * (N : ℝ) by dsimp only [M_grid]; push_cast; ring]
              exact div_le_div_of_nonneg_right hR2 (by positivity)
          _ = r / (2 * (N : ℝ)) := by dsimp only [r]; ring
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
      have hsq : ‖(x - gridPt R g) j‖ ^ 2 < (r / (2 * (N : ℝ))) ^ 2 := by
        nlinarith [norm_nonneg ((x - gridPt R g) j)]
      refine hsq.trans_le ?_
      rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) hN_pos]
      have hN_le : (N : ℝ) ≤ 2 ^ 2 * (N : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hN_le (sq_nonneg r)
    have hsum : ∑ j : Fin N, ‖(x - gridPt R g) j‖ ^ 2 < r ^ 2 :=
      (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm j).trans_eq (by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne'])
    exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum).trans_eq
      (Real.sqrt_sq hr.le)
  have hcard_le : (I_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h2 : I_grid.card = (2 * M_grid + 1) ^ N := by
      rw [Fintype.card_piFinset, show (Finset.Icc (-(M_grid : ℤ)) (M_grid : ℤ)).card =
          2 * M_grid + 1 by
        rw [Int.card_Icc, show (M_grid : ℤ) + 1 - -(M_grid : ℤ) = ((2 * M_grid + 1 : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast]]
      simp
    rw [← ENNReal.ofReal_natCast, h2]; dsimp only [N_grid]; push_cast; exact le_rfl
  -- Check `cubeEssInf u x₀ ρ`.
  have hcube1_nn : (0 : EReal) ≤ cubeEssInf (fun x ↦ ((W1pAniso.value u x : ℝ) : EReal)) x₀ ρ :=
    le_cubeEssInf_iff.mpr (Filter.Eventually.mono
      (ae_mono (Measure.restrict_mono hcube1_sub le_rfl) hu_bounds)
      fun _ ⟨hx0, _⟩ ↦ EReal.coe_le_coe_iff.mpr hx0)
  cases hinf : cubeEssInf (fun x ↦ ((W1pAniso.value u x : ℝ) : EReal)) x₀ ρ with
  | bot => rw [hinf] at hcube1_nn; exact absurd hcube1_nn (not_le.mpr (EReal.bot_lt_coe 0))
  | top =>
    have hc_pos : (0 : EReal) < (ENNReal.ofReal C : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC_pos.le]
      exact EReal.coe_pos.mpr hC_pos
    rw [EReal.mul_top_of_pos hc_pos]; exact le_top
  | coe m_inf =>
    rw [hinf, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hcube1_nn
    have hcube1_vol_ne0 : volume (anisoOpenCube x₀ ρ) ≠ 0 :=
      ((Metric.measure_ball_pos volume x₀ hρ).trans_le
        (measure_mono (ball_subset_anisoOpenCube x₀ ρ))).ne'
    have hcube2_vol_ne0 : volume (anisoOpenCube x₀ (2 * ρ)) ≠ 0 :=
      ((Metric.measure_ball_pos volume x₀ (by positivity)).trans_le
        (measure_mono (ball_subset_anisoOpenCube x₀ (2 * ρ)))).ne'
    have hcube2_vol_top : volume (anisoOpenCube x₀ (2 * ρ)) ≠ ⊤ :=
      ((measure_mono (anisoOpenCube_subset_ball x₀ (by positivity))).trans_lt
        measure_ball_lt_top).ne
    have hmain_eps : ∀ {ε : ℝ}, 0 < ε →
        (⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
          ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) ≤
          ENNReal.ofReal (C * (m_inf + ε)) := fun {ε} hε ↦ by
      -- Step A: adjacent ball comparison on `anisoClosedCube x₀ (2 * ρ)`.
      have hadj : ∀ {z₁ z₂ : EuclideanSpace ℝ (Fin N)},
          z₁ ∈ anisoClosedCube x₀ (2 * ρ) → z₂ ∈ anisoClosedCube x₀ (2 * ρ) → dist z₁ z₂ ≤ r / 2 →
          ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ r ≤
            ENNReal.ofReal C_step *
              ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₂ r := by
        intro z₁ z₂ hz₁ hz₂ hd12
        have hr2 : 0 < r / 2 := half_pos hr
        have hsub1 : Metric.ball z₁ (r / 2) ⊆ Metric.ball z₁ r :=
          Metric.ball_subset_ball (by linarith)
        have hsub2 : Metric.ball z₁ (r / 2) ⊆ Metric.ball z₂ r := fun x hx ↦ by
          rw [Metric.mem_ball] at hx ⊢; linarith [dist_triangle x z₁ z₂]
        have h1 : ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ r ≤
            ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2) :=
          ballEssInf_le_of_subset hsub1
        have h2 :
            ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2) ≤
              (((⨍⁻ x in Metric.ball z₁ (r / 2),
                  ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) :
                EReal) := by
          have hsub_om : Metric.ball z₁ (r / 2) ⊆ (Omega : Set _) :=
            (hsub1.trans (Metric.ball_subset_ball (by linarith))).trans (hz_ball_sub z₁ hz₁)
          have hu_bd : ∀ᵐ x ∂volume.restrict (Metric.ball z₁ (r / 2)),
              ((W1pAniso.value u x + ε : ℝ) : EReal) ≤ ((M + ε : ℝ) : EReal) :=
            Filter.Eventually.mono (ae_mono (Measure.restrict_mono hsub_om le_rfl) hu_bounds)
              fun _ ⟨_, hxM⟩ ↦ EReal.coe_le_coe_iff.mpr (by linarith)
          have hε_bd : (ε : EReal) ≤
              ballEssInf
                (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2) :=
            le_ballEssInf_iff.mpr
              (Filter.Eventually.mono (ae_mono (Measure.restrict_mono hsub_om le_rfl) hu_bounds)
                fun _ ⟨hx0, _⟩ ↦ EReal.coe_le_coe_iff.mpr (by linarith))
          cases hinf_h : ballEssInf
              (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2) with
          | bot => rw [hinf_h] at hε_bd; exact absurd hε_bd (not_le.mpr (EReal.bot_lt_coe ε))
          | top =>
            have hc_ae := ballEssInf_ae_le
              (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2)
            rw [hinf_h] at hc_ae
            have hfalse : ∀ᵐ _ ∂volume.restrict (Metric.ball z₁ (r / 2)), False := by
              filter_upwards [hc_ae, hu_bd] with x hx1 hx2
              exact (not_le.mpr (EReal.coe_lt_top (M + ε))) (hx1.trans hx2)
            exact absurd ((ae_iff.mp hfalse)) (by
              simpa [Measure.restrict_apply_univ] using
                (Metric.measure_ball_pos volume z₁ hr2).ne')
          | coe m_h =>
            rw [hinf_h, EReal.coe_le_coe_iff] at hε_bd
            have hm_h_pos : 0 < m_h := hε.trans_le hε_bd
            have hae_h : ∀ᵐ x ∂volume.restrict (Metric.ball z₁ (r / 2)),
                m_h ≤ W1pAniso.value u x + ε := by
              have hle := ballEssInf_ae_le
                (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2)
              rw [hinf_h] at hle
              exact hle.mono fun _ hx ↦ EReal.coe_le_coe_iff.mp hx
            have havg_lo : ENNReal.ofReal m_h ^ β ≤
                ⨍⁻ x in Metric.ball z₁ (r / 2),
                  ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume := by
              have h1' : ⨍⁻ _ in Metric.ball z₁ (r / 2), ENNReal.ofReal m_h ^ β ∂volume ≤
                  ⨍⁻ x in Metric.ball z₁ (r / 2),
                    ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume := by
                rw [setLAverage_eq, setLAverage_eq,
                  ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
                exact mul_le_mul' le_rfl (lintegral_mono_ae (hae_h.mono fun _ hx ↦
                  ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hβ_pos.le))
              rwa [setLAverage_const (Metric.measure_ball_pos volume z₁ hr2).ne'
                measure_ball_lt_top.ne] at h1'
            have hrpow_lo := ENNReal.rpow_le_rpow havg_lo (show 0 ≤ 1 / β by positivity)
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hβ_pos.ne', ENNReal.rpow_one] at hrpow_lo
            calc (m_h : EReal) = ((ENNReal.ofReal m_h : ℝ≥0∞) : EReal) := by
                  rw [EReal.coe_ennreal_ofReal, max_eq_left hm_h_pos.le]
              _ ≤ _ := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hrpow_lo
        have h3 : (⨍⁻ x in Metric.ball z₁ (r / 2),
              ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) ≤
            ENNReal.ofReal (2 ^ ((N : ℝ) / β)) *
              (⨍⁻ x in Metric.ball z₂ r,
                ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) := by
          have hsub_avg := TauCeti.setLAverage_le_div_mul_setLAverage_of_subset
            (μ := volume) (g := fun x ↦ ENNReal.ofReal (W1pAniso.value u x + ε) ^ β)
            hsub2 measure_ball_lt_top.ne
          have hvol_eq : volume (Metric.ball z₂ r) / volume (Metric.ball z₁ (r / 2)) =
              ENNReal.ofReal ((2 : ℝ) ^ N) := by
            rw [TauCeti.PDE.volume_ball_eq_ofReal_pow z₂ hr,
              TauCeti.PDE.volume_ball_eq_ofReal_pow z₁ hr2,
              ENNReal.mul_div_mul_right _ _ (Metric.measure_ball_pos volume 0 one_pos).ne'
                measure_ball_lt_top.ne,
              ← ENNReal.ofReal_div_of_pos (pow_pos hr2 N)]
            congr 1; rw [← div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
          rw [hvol_eq] at hsub_avg
          have hrp := ENNReal.rpow_le_rpow hsub_avg (show 0 ≤ 1 / β by positivity)
          rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg zero_le_two N) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul zero_le_two, mul_one_div] at hrp
        have h4 := hball hp_iso hM hr hu ha_meas ha_bounds hu_bounds (hz_ball_sub z₂ hz₂) hε
        calc ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ r
            ≤ ballEssInf
                (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₁ (r / 2) := h1
          _ ≤ (((⨍⁻ x in Metric.ball z₁ (r / 2),
                ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal) :=
                h2
          _ ≤ ((ENNReal.ofReal (2 ^ ((N : ℝ) / β)) *
                (⨍⁻ x in Metric.ball z₂ r,
                  ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) :
                EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h3
          _ = (ENNReal.ofReal (2 ^ ((N : ℝ) / β)) : EReal) *
                (((⨍⁻ x in Metric.ball z₂ r,
                    ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) :
                  EReal) :=
                EReal.coe_ennreal_mul _ _
          _ ≤ (ENNReal.ofReal (2 ^ ((N : ℝ) / β)) : EReal) *
                ((ENNReal.ofReal C_ball : EReal) *
                  ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₂ r) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (ENNReal.ofReal C_step : EReal) *
                ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z₂ r := by
                rw [← mul_assoc, ← EReal.coe_ennreal_mul, ← ENNReal.ofReal_mul (by positivity)]
      -- Step B: segment chain of length `K = 24 * N` on `anisoClosedCube x₀ (2 * ρ)`.
      have hchain : ∀ {z w : EuclideanSpace ℝ (Fin N)},
          z ∈ anisoClosedCube x₀ (2 * ρ) → w ∈ anisoClosedCube x₀ (2 * ρ) →
          ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z r ≤
            ENNReal.ofReal (C_step ^ K) *
              ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w r := by
        intro z w hz hw
        let γ : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦
          (1 - (k : ℝ) / (K : ℝ)) • w + ((k : ℝ) / (K : ℝ)) • z
        have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
        have hγ_mem (k : ℕ) (hk : k ≤ K) : γ k ∈ anisoClosedCube x₀ (2 * ρ) := fun j ↦ by
          have ht0 : 0 ≤ (k : ℝ) / (K : ℝ) := by positivity
          have ht1 : (k : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hk)
          have hid : (γ k) j - x₀ j =
              (1 - (k : ℝ) / (K : ℝ)) * (w j - x₀ j) + ((k : ℝ) / (K : ℝ)) * (z j - x₀ j) := by
            simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hid]
          calc |(1 - (k : ℝ) / (K : ℝ)) * (w j - x₀ j) + ((k : ℝ) / (K : ℝ)) * (z j - x₀ j)|
              ≤ |(1 - (k : ℝ) / (K : ℝ)) * (w j - x₀ j)| +
                  |((k : ℝ) / (K : ℝ)) * (z j - x₀ j)| := abs_add_le _ _
            _ = (1 - (k : ℝ) / (K : ℝ)) * |w j - x₀ j| + ((k : ℝ) / (K : ℝ)) * |z j - x₀ j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
            _ ≤ (1 - (k : ℝ) / (K : ℝ)) * (2 * ρ) + ((k : ℝ) / (K : ℝ)) * (2 * ρ) :=
                add_le_add (mul_le_mul_of_nonneg_left (hw j) (sub_nonneg.mpr ht1))
                  (mul_le_mul_of_nonneg_left (hz j) ht0)
            _ = 2 * ρ := by ring
        have hwz_dist : dist w z ≤ 4 * √(N : ℝ) * ρ := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq]
          have hsum : ∑ j : Fin N, ‖(w - z) j‖ ^ 2 ≤ (4 * √(N : ℝ) * ρ) ^ 2 := by
            have hterm (j : Fin N) : ‖(w - z) j‖ ^ 2 ≤ (4 * ρ) ^ 2 := by
              rw [Real.norm_eq_abs, PiLp.sub_apply]
              have h1 : |w j - z j| ≤ 4 * ρ := by
                linarith [abs_sub_le (w j) (x₀ j) (z j), hw j, hz j, abs_sub_comm (x₀ j) (z j)]
              nlinarith [abs_nonneg (w j - z j)]
            calc ∑ j : Fin N, ‖(w - z) j‖ ^ 2
                ≤ ∑ _ : Fin N, (4 * ρ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
              _ = (N : ℝ) * (4 * ρ) ^ 2 := by simp
              _ = (4 * √(N : ℝ) * ρ) ^ 2 := by
                  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]; ring
          exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))
        have hstep_dist (k : ℕ) : dist (γ (k + 1)) (γ k) ≤ r / 2 := by
          have hdiff : γ (k + 1) - γ k = ((1 : ℝ) / (K : ℝ)) • (z - w) := by
            dsimp only [γ]; ext j
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            push_cast; ring
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
            dist_comm z w]
          have hN_sq : 32 * √(N : ℝ) ≤ (K : ℝ) := by
            have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have hsq : (32 * √(N : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := by
              dsimp only [K]; push_cast
              rw [mul_pow, Real.sq_sqrt hN_pos.le]
              nlinarith
            nlinarith [Real.sqrt_nonneg N, hK_pos]
          calc ((1 : ℝ) / (K : ℝ)) * dist w z
              ≤ ((1 : ℝ) / (K : ℝ)) * (4 * √(N : ℝ) * ρ) :=
                mul_le_mul_of_nonneg_left hwz_dist (by positivity)
            _ ≤ ((1 : ℝ) / (32 * √(N : ℝ))) * (4 * √(N : ℝ) * ρ) := by gcongr
            _ = r / 2 := by
                dsimp only [r]; field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; ring
        have hind : ∀ k ≤ K,
            ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) (γ k) r ≤
              ENNReal.ofReal (C_step ^ k) *
                ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w r := by
          intro k; induction k with
          | zero => intro _; simp [γ]
          | succ k ih =>
            intro hk
            have hk_le : k ≤ K := Nat.le_of_succ_le hk
            have hs1 := hadj (hγ_mem (k + 1) hk) (hγ_mem k hk_le) (hstep_dist k)
            calc ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal))
                  (γ (k + 1)) r
                ≤ (ENNReal.ofReal C_step : EReal) *
                    ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal))
                      (γ k) r := hs1
              _ ≤ (ENNReal.ofReal C_step : EReal) * ((ENNReal.ofReal (C_step ^ k) : EReal) *
                    ballEssInf
                      (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w r) :=
                  mul_le_mul_of_nonneg_left (ih hk_le) (by positivity)
              _ = (ENNReal.ofReal (C_step ^ (k + 1)) : EReal) *
                    ballEssInf
                      (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w r := by
                  rw [← mul_assoc, ← EReal.coe_ennreal_mul,
                    ← ENNReal.ofReal_mul hC_step_pos.le, ← pow_succ']
        have hγ0 : γ 0 = w := by dsimp only [γ]; simp
        have hγK : γ K = z := by dsimp only [γ]; rw [div_self hK_pos.ne']; simp
        simpa only [hγ0, hγK] using hind K le_rfl
      -- Step C: inner grid minimum `w₀ ∈ anisoClosedCube x₀ ρ` satisfies
      -- `ballEssInf (u + ε) w₀ r ≤ m_inf + ε`.
      obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := Finset.exists_min_image I_grid
        (fun g ↦ ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal))
          (gridPt ρ g) r) hI_ne
      let w₀ : EuclideanSpace ℝ (Fin N) := gridPt ρ g₀
      have hw₀_mem : w₀ ∈ anisoClosedCube x₀ (2 * ρ) := fun j ↦
        (hgrid_mem hρ.le g₀ hg₀_mem j).trans (by linarith)
      have hw₀_le_cube :
          ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w₀ r ≤
            cubeEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) x₀ ρ := by
        refine le_cubeEssInf_iff.mpr (ae_mono
          (Measure.restrict_mono (hgrid_cover hρ (by linarith)) le_rfl) ?_)
        refine (MeasureTheory.ae_restrict_biUnion_finset_iff (fun g ↦ Metric.ball (gridPt ρ g) r)
          I_grid _).mpr fun g hg ↦ ?_
        exact (ballEssInf_ae_le
          (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) (gridPt ρ g) r).mono fun x hx ↦
          (hg₀_min g hg).trans hx
      have hcube_eps_le :
          cubeEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) x₀ ρ ≤
            ((m_inf + ε : ℝ) : EReal) := by
        refine sSup_le fun c hc ↦ ?_
        cases c with
        | bot => exact bot_le
        | top =>
          have hfalse : ∀ᵐ _ ∂volume.restrict (anisoOpenCube x₀ ρ), False :=
            hc.mono fun x hx ↦
              not_le.mpr (EReal.coe_lt_top (W1pAniso.value u x + ε)) hx
          exact absurd (ae_iff.mp hfalse) (by
            simpa [Measure.restrict_apply_univ] using hcube1_vol_ne0)
        | coe c₀ =>
          have hc_sub : ((c₀ - ε : ℝ) : EReal) ≤
              cubeEssInf (fun x ↦ ((W1pAniso.value u x : ℝ) : EReal)) x₀ ρ :=
            le_cubeEssInf_iff.mpr (hc.mono fun x hx ↦ by
              rw [EReal.coe_le_coe_iff] at hx ⊢; linarith)
          rw [hinf, EReal.coe_le_coe_iff] at hc_sub
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      have hw₀_le_m :
          ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w₀ r ≤
            ((m_inf + ε : ℝ) : EReal) := hw₀_le_cube.trans hcube_eps_le
      -- Step D: bound the average over `anisoOpenCube x₀ (2 * ρ)` by the outer grid cover.
      have hball_eps_le (g : Fin N → ℤ) (hg : g ∈ I_grid) :
          ∫⁻ x in Metric.ball (gridPt (2 * ρ) g) r,
            ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
              ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β := by
        let z := gridPt (2 * ρ) g
        have hz_mem : z ∈ anisoClosedCube x₀ (2 * ρ) := hgrid_mem (by positivity) g hg
        have hb1 := hball hp_iso hM hr hu ha_meas ha_bounds hu_bounds (hz_ball_sub z hz_mem) hε
        have hb2 := hchain hz_mem hw₀_mem
        have hb_ereal :
            (((⨍⁻ x in Metric.ball z r,
              ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal) ≤
              ((ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) : ℝ≥0∞) : EReal) := by
          calc _ ≤ (ENNReal.ofReal C_ball : EReal) *
                  ballEssInf
                    (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) z r := hb1
            _ ≤ (ENNReal.ofReal C_ball : EReal) * ((ENNReal.ofReal (C_step ^ K) : EReal) *
                  ballEssInf (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) w₀ r) :=
                mul_le_mul_of_nonneg_left hb2 (by positivity)
            _ ≤ (ENNReal.ofReal C_ball : EReal) * ((ENNReal.ofReal (C_step ^ K) : EReal) *
                  ((m_inf + ε : ℝ) : EReal)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw₀_le_m (by positivity))
                  (by positivity)
            _ = ((ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) : ℝ≥0∞) : EReal) := by
                rw [← mul_assoc, ← EReal.coe_ennreal_mul,
                  ← ENNReal.ofReal_mul hC_ball_pos.le,
                  show ((m_inf + ε : ℝ) : EReal) =
                      ((ENNReal.ofReal (m_inf + ε) : ℝ≥0∞) : EReal) by
                    rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)],
                  ← EReal.coe_ennreal_mul,
                  ← ENNReal.ofReal_mul (mul_nonneg hC_ball_pos.le (pow_nonneg hC_step_pos.le K))]
        have hb_enn :
            (⨍⁻ x in Metric.ball z r,
              ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^ (1 / β) ≤
              ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mp hb_ereal
        have havg_le : ⨍⁻ x in Metric.ball z r,
              ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
            ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β := by
          have hrp := ENNReal.rpow_le_rpow hb_enn hβ_pos.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hβ_pos.ne', ENNReal.rpow_one] at hrp
        have hvol_eq : volume (Metric.ball z r) =
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) := by
          rw [TauCeti.PDE.volume_ball_eq_ofReal_pow z hr,
            TauCeti.PDE.volume_ball_eq_ofReal_pow 0 hr]
        rw [setLAverage_eq, ENNReal.div_le_iff (Metric.measure_ball_pos volume z hr).ne'
          measure_ball_lt_top.ne, hvol_eq, mul_comm] at havg_le
        exact havg_le
      have hlint_cube : ∫⁻ x in anisoOpenCube x₀ (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
          ENNReal.ofReal N_grid * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
            ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β := by
        calc _ ≤ ∫⁻ x in ⋃ g ∈ I_grid, Metric.ball (gridPt (2 * ρ) g) r,
                ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume :=
              lintegral_mono_set (hgrid_cover (by positivity) le_rfl)
          _ ≤ ∑ g ∈ I_grid, ∫⁻ x in Metric.ball (gridPt (2 * ρ) g) r,
                ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume := by
              refine Finset.induction_on I_grid (by simp) fun g s hgs ih ↦ ?_
              rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
              exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
          _ ≤ ∑ _g ∈ I_grid, volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β :=
              Finset.sum_le_sum hball_eps_le
          _ = (I_grid.card : ℝ≥0∞) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal N_grid * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β) :=
              mul_le_mul' hcard_le le_rfl
          _ = _ := by ring
      have hvol_ratio : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) /
            volume (anisoOpenCube x₀ (2 * ρ)) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ N) := by
        have hle_b : volume (Metric.ball x₀ (2 * ρ)) ≤ volume (anisoOpenCube x₀ (2 * ρ)) :=
          measure_mono (ball_subset_anisoOpenCube x₀ (2 * ρ))
        have hdiv_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) /
              volume (anisoOpenCube x₀ (2 * ρ)) ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) /
              volume (Metric.ball x₀ (2 * ρ)) :=
          ENNReal.div_le_div_left hle_b _
        refine hdiv_le.trans_eq ?_
        rw [TauCeti.PDE.volume_ball_eq_ofReal_pow 0 hr,
          TauCeti.PDE.volume_ball_eq_ofReal_pow x₀ (by positivity),
          ENNReal.mul_div_mul_right _ _ (Metric.measure_ball_pos volume 0 one_pos).ne'
            measure_ball_lt_top.ne,
          ← ENNReal.ofReal_div_of_pos (pow_pos (by positivity) N), ← div_pow]
        congr 2; dsimp only [r]; field_simp [hρ.ne']; ring
      have havg_cube : ⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume ≤
          ENNReal.ofReal (N_grid * (1 / 8 : ℝ) ^ N) *
            ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β := by
        rw [setLAverage_eq, ENNReal.div_eq_inv_mul, mul_comm (volume (anisoOpenCube x₀ (2 * ρ)))⁻¹]
        calc (∫⁻ x in anisoOpenCube x₀ (2 * ρ),
                ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) *
              (volume (anisoOpenCube x₀ (2 * ρ)))⁻¹
            ≤ (ENNReal.ofReal N_grid * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β) *
              (volume (anisoOpenCube x₀ (2 * ρ)))⁻¹ :=
              mul_le_mul' hlint_cube le_rfl
          _ = ENNReal.ofReal N_grid *
                (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r) /
                  volume (anisoOpenCube x₀ (2 * ρ))) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β := by
              rw [ENNReal.div_eq_inv_mul]; ring
          _ ≤ ENNReal.ofReal N_grid * ENNReal.ofReal ((1 / 8 : ℝ) ^ N) *
                ENNReal.ofReal (C_ball * C_step ^ K * (m_inf + ε)) ^ β :=
              mul_le_mul' (mul_le_mul' le_rfl hvol_ratio) le_rfl
          _ = _ := by rw [← ENNReal.ofReal_mul hN_grid_pos.le]
      have hrpow_cube := ENNReal.rpow_le_rpow havg_cube (show 0 ≤ 1 / β by positivity)
      refine hrpow_cube.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hβ_pos.ne', ENNReal.rpow_one,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [C]; ring
    -- Step E: pass `ε = ((k : ℝ) + 1)⁻¹ → 0⁺`.
    have h_no_eps : (⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
          ENNReal.ofReal (W1pAniso.value u x) ^ β ∂volume) ^ (1 / β) ≤
        ENNReal.ofReal C * ENNReal.ofReal m_inf := by
      have hk_bound (k : ℕ) :
          (⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
              ENNReal.ofReal (W1pAniso.value u x) ^ β ∂volume) ^ (1 / β) ≤
            ENNReal.ofReal (C * (m_inf + ((k : ℝ) + 1)⁻¹)) := by
        have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        have hmono : ⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
              ENNReal.ofReal (W1pAniso.value u x) ^ β ∂volume ≤
            ⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
              ENNReal.ofReal (W1pAniso.value u x + ((k : ℝ) + 1)⁻¹) ^ β ∂volume := by
          rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [ae_mono (Measure.restrict_mono hcube2_sub le_rfl) hu_bounds]
            with x ⟨_, _⟩
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hβ_pos.le
        exact (ENNReal.rpow_le_rpow hmono (by positivity)).trans (hmain_eps hk_pos)
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * (m_inf + ((k : ℝ) + 1)⁻¹))) atTop
          (𝓝 (ENNReal.ofReal (C * (m_inf + 0)))) :=
        ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (tendsto_const_nhds.add
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))))
      rw [add_zero] at htend
      exact (ge_of_tendsto htend (Eventually.of_forall hk_bound)).trans_eq
        (ENNReal.ofReal_mul hC_pos.le)
    calc (((⨍⁻ x in anisoOpenCube x₀ (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u x) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal C * ENNReal.ofReal m_inf : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr h_no_eps
      _ = (ENNReal.ofReal C : EReal) * (m_inf : EReal) := by
          simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
            max_eq_left hC_pos.le, max_eq_left hcube1_nn]

/-- Connected strong minimum principle for nonnegative weak supersolutions in the isotropic
regime `p_j = p₀ ≥ 2` (`N ≥ 2`), without requiring `u` to be bounded: on a connected open set
`Omega`, either `u = 0` a.e. or `u > 0` a.e. -/
theorem isConnected_ae_eq_zero_or_ae_pos_of_isoAnisoWeakSupersol {N : ℕ} (hN : 2 ≤ N)
    {p₀ : ℝ} (hp₀2 : 2 ≤ p₀) {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp_iso : ∀ j, p j = p₀)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hconn : IsConnected (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {a : EuclideanSpace ℝ (Fin N) → ℝ} {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      α ≤ a x ∧ a x ≤ Λ)
    {u : W1pAniso Omega p} (hu : IsAnisoWeakSupersol a 0 u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ W1pAniso.value u x) :
    (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))), W1pAniso.value u x = 0) ∨
      (∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        0 < W1pAniso.value u x) := by
  have _ : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hβ_bound : p₀ < (N : ℝ) → (1 : ℝ) < (N : ℝ) * (p₀ - 1) / ((N : ℝ) - p₀) := fun hpN ↦ by
    rw [lt_div_iff₀ (sub_pos.mpr hpN)]
    have : (0 : ℝ) ≤ (N : ℝ) * (p₀ - 2) := mul_nonneg hN_pos.le (sub_nonneg.mpr hp₀2)
    linarith
  obtain ⟨C, hC_pos, hcube⟩ :=
    exists_isoAnisoWeakSupersol_cube_weakHarnack_le hN hp₀2 hα hαΛ one_pos hβ_bound
  let u₁ : W1pAniso Omega p := W1pAniso.clamp (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u
  have hu₁ : IsAnisoWeakSupersol a 0 u₁ :=
    hu.clamp_zero_one ha_meas (ha_bounds.mono fun _ h ↦ ⟨hα.le.trans h.1, h.2⟩) hu_nn
  have hu₁_eq : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      W1pAniso.value u₁ x = min (W1pAniso.value u x) 1 := by
    filter_upwards [W1pAniso.value_clamp_ae (le_rfl : (0 : ℝ) ≤ 0) zero_le_one u, hu_nn]
      with x hcl hx0
    rw [hcl, max_eq_left hx0]
  have hu₁_bounds : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      0 ≤ W1pAniso.value u₁ x ∧ W1pAniso.value u₁ x ≤ 1 := by
    filter_upwards [hu₁_eq, hu_nn] with x hx hx0
    rw [hx]; exact ⟨le_min hx0 zero_le_one, min_le_right _ _⟩
  let Idx := EuclideanSpace ℝ (Fin N) × ℝ
  let S_pred (c : Idx) : Prop :=
    0 < c.2 ∧ anisoOpenCube c.1 (3 * c.2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) ∧
      ∀ᵐ y ∂volume.restrict (anisoOpenCube c.1 (2 * c.2)), W1pAniso.value u₁ y = 0
  let P_pred (c : Idx) : Prop :=
    0 < c.2 ∧ anisoOpenCube c.1 (3 * c.2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) ∧
      (0 : EReal) < cubeEssInf (fun y ↦ ((W1pAniso.value u₁ y : ℝ) : EReal)) c.1 c.2
  let S : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ c : {c : Idx // S_pred c}, anisoOpenCube c.1.1 (2 * c.1.2)
  let P : Set (EuclideanSpace ℝ (Fin N)) :=
    ⋃ c : {c : Idx // P_pred c}, anisoOpenCube c.1.1 c.1.2
  have hS_open : IsOpen S := isOpen_iUnion fun c ↦ isOpen_anisoOpenCube c.1.1 (2 * c.1.2)
  have hP_open : IsOpen P := isOpen_iUnion fun c ↦ isOpen_anisoOpenCube c.1.1 c.1.2
  have hSP_disj : Disjoint S P := by
    rw [Set.disjoint_iff]
    rintro y ⟨hyS, hyP⟩
    rw [mem_iUnion] at hyS hyP
    obtain ⟨c₁, hc₁⟩ := hyS
    obtain ⟨c₂, hc₂⟩ := hyP
    let U : Set (EuclideanSpace ℝ (Fin N)) :=
      anisoOpenCube c₁.1.1 (2 * c₁.1.2) ∩ anisoOpenCube c₂.1.1 c₂.1.2
    have hU_open : IsOpen U := (isOpen_anisoOpenCube _ _).inter (isOpen_anisoOpenCube _ _)
    have hU_pos : volume U ≠ 0 := (hU_open.measure_pos volume ⟨y, hc₁, hc₂⟩).ne'
    have h0 : ∀ᵐ z ∂volume.restrict U, W1pAniso.value u₁ z = 0 :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) c₁.2.2.2
    have hm : ∀ᵐ z ∂volume.restrict U,
        cubeEssInf (fun w ↦ ((W1pAniso.value u₁ w : ℝ) : EReal)) c₂.1.1 c₂.1.2 ≤
          ((W1pAniso.value u₁ z : ℝ) : EReal) :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
        (cubeEssInf_ae_le (fun w ↦ ((W1pAniso.value u₁ w : ℝ) : EReal)) c₂.1.1 c₂.1.2)
    have hfalse : ∀ᵐ _ ∂volume.restrict U, False := by
      filter_upwards [h0, hm] with z hz0 hzm
      rw [hz0, EReal.coe_zero] at hzm
      exact not_le.mpr c₂.2.2.2 hzm
    exact hU_pos (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse)
  have hOm_sub : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆ S ∪ P := fun x hx ↦ by
    obtain ⟨δ, hδ, hBδ⟩ := Metric.isOpen_iff.mp Omega.isOpen x hx
    set ρ : ℝ := δ / (4 * √(N : ℝ))
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    have hcube3 : anisoOpenCube x (3 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) := by
      refine Subset.trans (anisoOpenCube_subset_ball x (by positivity)) ?_
      refine Subset.trans (Metric.ball_subset_ball ?_) hBδ
      dsimp only [ρ]
      have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
      calc √(N : ℝ) * (3 * (δ / (4 * √(N : ℝ)))) = (3 / 4) * δ := by
            field_simp [hsN_pos.ne']
        _ ≤ δ := by linarith
    by_cases hm_pos : (0 : EReal) <
        cubeEssInf (fun y ↦ ((W1pAniso.value u₁ y : ℝ) : EReal)) x ρ
    · right
      exact mem_iUnion.mpr ⟨⟨(x, ρ), hρ, hcube3, hm_pos⟩,
        fun j ↦ by simpa only [sub_self, abs_zero] using hρ⟩
    · left
      have hm_le0 : cubeEssInf (fun y ↦ ((W1pAniso.value u₁ y : ℝ) : EReal)) x ρ ≤ 0 :=
        not_lt.mp hm_pos
      have hwh := hcube hp_iso (M := 1) zero_le_one hρ hu₁ ha_meas ha_bounds hu₁_bounds hcube3
      have hwh0 : (((⨍⁻ y in anisoOpenCube x (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u₁ y) ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) : ℝ≥0∞) :
            EReal) ≤ 0 := by
        refine hwh.trans (le_trans (mul_le_mul_of_nonneg_left hm_le0 (by positivity)) ?_)
        simp
      have havg0 : ⨍⁻ y in anisoOpenCube x (2 * ρ),
            ENNReal.ofReal (W1pAniso.value u₁ y) ∂volume = 0 := by
        have hle0 : (⨍⁻ y in anisoOpenCube x (2 * ρ),
              ENNReal.ofReal (W1pAniso.value u₁ y) ^ (1 : ℝ) ∂volume) ^ (1 / (1 : ℝ)) ≤ 0 :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mp
            (by simpa only [EReal.coe_ennreal_zero] using hwh0)
        simpa only [ENNReal.rpow_one, div_one, nonpos_iff_eq_zero] using hle0
      have hvol_top : volume (anisoOpenCube x (2 * ρ)) ≠ ⊤ :=
        ((measure_mono (anisoOpenCube_subset_ball x (by positivity))).trans_lt
          measure_ball_lt_top).ne
      have hlint0 : ∫⁻ y in anisoOpenCube x (2 * ρ),
          ENNReal.ofReal (W1pAniso.value u₁ y) ∂volume = 0 := by
        rw [setLAverage_eq, ENNReal.div_eq_zero_iff] at havg0
        exact havg0.resolve_right hvol_top
      have hcube2_sub : anisoOpenCube x (2 * ρ) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))) :=
        (anisoOpenCube_mono_radius x (by linarith)).trans hcube3
      have h_ofReal0 : ∀ᵐ y ∂volume.restrict (anisoOpenCube x (2 * ρ)),
          ENNReal.ofReal (W1pAniso.value u₁ y) = 0 :=
        (lintegral_eq_zero_iff' (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((Lp.aestronglyMeasurable (W1pAniso.value u₁)).mono_measure
            (Measure.restrict_mono hcube2_sub le_rfl)).aemeasurable)).mp hlint0
      have hzero : ∀ᵐ y ∂volume.restrict (anisoOpenCube x (2 * ρ)), W1pAniso.value u₁ y = 0 := by
        filter_upwards [h_ofReal0,
          ae_mono (Measure.restrict_mono hcube2_sub le_rfl) hu₁_bounds] with y hy0 ⟨hy_nn, _⟩
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy0) hy_nn
      exact mem_iUnion.mpr ⟨⟨(x, ρ), hρ, hcube3, hzero⟩,
        fun j ↦ by simpa only [sub_self, abs_zero] using (by positivity : 0 < 2 * ρ)⟩
  rcases hconn.isPreconnected.subset_or_subset hS_open hP_open hSP_disj hOm_sub with hOmS | hOmP
  · left
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun c : {c : Idx // S_pred c} ↦ anisoOpenCube c.1.1 (2 * c.1.2))
      (fun _ ↦ isOpen_anisoOpenCube _ _)
    have hS_ae : ∀ᵐ y ∂volume.restrict S, W1pAniso.value u₁ y = 0 := by
      rw [show S = ⋃ c ∈ T, anisoOpenCube c.1.1 (2 * c.1.2) from hT_eq.symm,
        MeasureTheory.ae_restrict_biUnion_iff _ hT_cnt]
      intro c _
      exact c.2.2.2
    filter_upwards [ae_mono (Measure.restrict_mono hOmS le_rfl) hS_ae, hu₁_eq]
      with y hy1 hmin
    rw [hmin] at hy1
    rcases le_total (W1pAniso.value u y) 1 with hle | hge
    · rwa [min_eq_left hle] at hy1
    · rw [min_eq_right hge] at hy1; norm_num at hy1
  · right
    obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun c : {c : Idx // P_pred c} ↦ anisoOpenCube c.1.1 c.1.2)
      (fun _ ↦ isOpen_anisoOpenCube _ _)
    have hP_ae : ∀ᵐ y ∂volume.restrict P, 0 < W1pAniso.value u₁ y := by
      rw [show P = ⋃ c ∈ T, anisoOpenCube c.1.1 c.1.2 from hT_eq.symm,
        MeasureTheory.ae_restrict_biUnion_iff _ hT_cnt]
      intro c _
      filter_upwards [cubeEssInf_ae_le (fun w ↦ ((W1pAniso.value u₁ w : ℝ) : EReal))
        c.1.1 c.1.2] with y hy
      exact EReal.coe_lt_coe_iff.mp (c.2.2.2.trans_le hy)
    filter_upwards [ae_mono (Measure.restrict_mono hOmP le_rfl) hP_ae, hu₁_eq] with y hy1 hmin
    rw [hmin] at hy1
    exact hy1.trans_le (min_le_left _ _)

end CubeAndMinimumPrinciple

end AnisotropicSobolev

end
