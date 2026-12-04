module

public import PaperLib.Analysis.Sobolev.Anisotropic.WeakHarnack

import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedTestFunc
import PaperLib.Analysis.Sobolev.Anisotropic.IsoMoserBMO
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.Average

/-!
# Isotropic Moser Weak Harnack Inequality on Euclidean Balls

This module establishes the negative-power Caccioppoli gradient estimate on subballs, the
logarithmic BMO-to-John–Nirenberg crossover lemma, positive and negative Moser iterations, and the
uniform ball-level weak Harnack inequality for bounded nonnegative weak supersolutions of
`p_j`-Laplace type equations in the isotropic subcritical and borderline regime `2 ≤ p₀ ≤ N`
(`N ≥ 2`), proved under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.exists_isoAnisoWeakSupersol_ball_weakHarnack_le`: uniform ball-level weak
  Harnack inequality `(⨍⁻_{B(y, r)} (u + ε)^β)^{1/β} ≤ C * essInf_{B(y, r)} (u + ε)` for
  `2 ≤ p₀ ≤ N` and `β > 0` (`β < N (p₀ - 1) / (N - p₀)` if `p₀ < N`), with `C` depending only on
  `(N, p₀, α, Λ, β)`.

## References

* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–747.
* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591; *A Harnack inequality for parabolic differential equations*, Comm. Pure
  Appl. Math. **17** (1964), 101–134.
* A. Di Castro, *Existence and regularity results for anisotropic elliptic problems*, Adv.
  Nonlinear Stud. **9** (2009), 367–393.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### 1. Private Measure, Integrability, and Cutoff Helpers -/

section PrivateHelpers

private lemma lavg_congr_of_ae {E : Type*} [MeasurableSpace E] {μ : Measure E} {s : Set E}
    {f g : E → ℝ≥0∞} (h : f =ᵐ[μ.restrict s] g) : ⨍⁻ x in s, f x ∂μ = ⨍⁻ x in s, g x ∂μ := by
  rw [setLAverage_eq, setLAverage_eq, lintegral_congr_ae h]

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

private lemma integrableOn_test_grad_term {N : ℕ} {B : Opens (EuclideanSpace ℝ (Fin N))}
    (hB : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin N)))) {p₀ : ℝ} (hp₀ : 0 < p₀)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_m : AEStronglyMeasurable u (volume.restrict (B : Set _)))
    {M : ℝ} (hu_bd : ∀ᵐ x ∂volume.restrict (B : Set _), |u x| ≤ M)
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g) :
    IntegrableOn (fun x ↦ |u x * g x| ^ p₀) (B : Set _) volume := by
  obtain ⟨K, hK⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hg_cont.continuousOn
  refine (integrableOn_const (C := (max M 0 * max K 0) ^ p₀) hB.measure_lt_top.ne).mono'
    ((hu_m.mul hg_cont.aestronglyMeasurable.restrict).norm.aemeasurable.pow_const
      p₀).aestronglyMeasurable ?_
  filter_upwards [hu_bd, ae_restrict_mem B.isOpen.measurableSet] with x hux hxB
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp₀.le
  rw [abs_mul, ← Real.norm_eq_abs (g x)]
  exact mul_le_mul (hux.trans (le_max_left _ _))
    ((hK x (subset_closure hxB)).trans (le_max_left K 0)) (norm_nonneg _) (le_max_right _ _)

private lemma integrableOn_du_grad_term {N : ℕ} {B : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀) (hp_iso : ∀ j, p j = p₀) (u : W1pAniso B p)
    (j : Fin N) (hp : ∀ i, 1 ≤ p i) {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_m : AEStronglyMeasurable c (volume.restrict (B : Set _)))
    {L : ℝ} (hc_bd : ∀ᵐ x ∂volume.restrict (B : Set _), |c x| ≤ L) :
    IntegrableOn (fun x ↦ |c x * W1pAniso.partialDerivLp hp u j x| ^ p₀) (B : Set _) volume := by
  have hdu_lp : MemLp (W1pAniso.partialDerivLp hp u j) (ENNReal.ofReal p₀)
      (volume.restrict (B : Set _)) := by
    simpa only [hp_iso j] using Lp.memLp (W1pAniso.partialDerivLp hp u j)
  have hdu_int : IntegrableOn (fun x ↦ |W1pAniso.partialDerivLp hp u j x| ^ p₀)
      (B : Set _) volume := by
    change Integrable _ (volume.restrict (B : Set (EuclideanSpace ℝ (Fin N))))
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp₀.le] using
      hdu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top
  refine (hdu_int.const_mul (max L 0 ^ p₀)).mono'
    ((hc_m.mul hdu_lp.aestronglyMeasurable).norm.aemeasurable.pow_const
      p₀).aestronglyMeasurable ?_
  filter_upwards [hc_bd] with x hcx
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hcx.trans (le_max_left _ _))
    hp₀.le) (Real.rpow_nonneg (abs_nonneg _) _)

end PrivateHelpers

/-! ### 2. Cutoffs, BMO Crossover, Moser Steps, and Weak Harnack Inequality -/

section IsoWeakHarnack

private def isoCacConst (p₀ α Λ γ : ℝ) : ℝ :=
  let n : ℕ := Nat.ceil p₀
  (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ * p₀)) ^ (p₀ - 1) * (Λ * (n : ℝ) / p₀) / (α * γ / 2)

private lemma isoCacConst_nonneg {p₀ α Λ γ : ℝ} (hp₀ : 1 ≤ p₀) (hα : 0 < α) (hΛ : 0 ≤ Λ)
    (hγ : 0 < γ) : 0 ≤ isoCacConst p₀ α Λ γ := by
  have : 0 ≤ p₀ - 1 := sub_nonneg.mpr hp₀
  have : 0 < p₀ := zero_lt_one.trans_le hp₀
  dsimp only [isoCacConst]; positivity

private def isoStepConst (N : ℕ) (p₀ α Λ c_η q s_exp γ_cac : ℝ) : ℝ :=
  let n : ℕ := Nat.ceil p₀
  2 ^ ((N : ℝ) / q) * isoSobConst N p₀ q *
    ((N : ℝ) * (|s_exp / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac + (n : ℝ) ^ p₀)) ^ (1 / p₀) * c_η

private lemma isoStepConst_pos {N : ℕ} [NeZero N] {p₀ α Λ c_η q s_exp γ_cac : ℝ}
    (hp₀ : 1 < p₀) (hα : 0 < α) (hΛ : 0 < Λ) (hc_η : 0 < c_η) (hpq : p₀ ≤ q)
    (hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹) (hγ : 0 < γ_cac) :
    0 < isoStepConst N p₀ α Λ c_η q s_exp γ_cac := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have _ : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have _ : (0 : ℝ) < (Nat.ceil p₀ : ℝ) := hp₀_pos.trans_le (Nat.le_ceil p₀)
  have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le (n := N))
  have : 0 ≤ p₀⁻¹ - q⁻¹ := sub_nonneg.mpr (inv_anti₀ hp₀_pos hpq)
  have : 0 < 1 - (p₀⁻¹ - q⁻¹) := by linarith
  have : 0 < (N : ℝ)⁻¹ - (p₀⁻¹ - q⁻¹) := sub_pos.mpr hδn
  have hCS : 0 < isoSobConst N p₀ q := isoSobConst_pos hp₀_pos hpq hδn
  have hCac : 0 ≤ isoCacConst p₀ α Λ γ_cac := isoCacConst_nonneg hp₀.le hα hΛ.le hγ
  have hsum : 0 < (N : ℝ) * (|s_exp / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac +
      (Nat.ceil p₀ : ℝ) ^ p₀) :=
    mul_pos hN_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hCac) (by positivity))
  dsimp only [isoStepConst]; positivity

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

private lemma iso_integrableOn_rpow {N : ℕ} {p : Fin N → ℝ}
    {y : EuclideanSpace ℝ (Fin N)} {r M ε e : ℝ} (hε : 0 < ε)
    {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p}
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M)
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : s ⊆ Metric.ball y (4 * r)) (hs_fin : volume s ≠ ⊤) :
    IntegrableOn (fun x ↦ (W1pAniso.value uU x + ε) ^ e) s volume := by
  have hm : AEStronglyMeasurable (fun x ↦ (W1pAniso.value uU x + ε) ^ e) (volume.restrict s) :=
    ((((Lp.aestronglyMeasurable (W1pAniso.value uU)).mono_measure
      (Measure.restrict_mono hs le_rfl)).aemeasurable.add_const ε).pow_const e).aestronglyMeasurable
  refine (integrableOn_const (C := max (ε ^ e) ((M + ε) ^ e)) hs_fin).mono' hm ?_
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hu_bounds] with x ⟨_, _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rcases le_or_gt 0 e with he | he
  · exact (Real.rpow_le_rpow (by linarith) (by linarith) he).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hε (by linarith) he.le).trans (le_max_left _ _)

private lemma iso_integrableOn_cac_term {N : ℕ} {p : Fin N → ℝ} {p₀ : ℝ}
    (hp₀ : 0 < p₀) (hp_iso : ∀ j, p j = p₀) {y : EuclideanSpace ℝ (Fin N)} {r M ε e : ℝ}
    (hε : 0 < ε) (he : e ≤ 0) {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p}
    (j : Fin N) (hp : ∀ i, 1 ≤ p i)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hηc : Continuous η) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (n : ℕ) {s : Set (EuclideanSpace ℝ (Fin N))} (hs : s ⊆ Metric.ball y (4 * r)) :
    IntegrableOn (fun x ↦ η x ^ n * (W1pAniso.value uU x + ε) ^ e *
      |W1pAniso.partialDerivLp hp uU j x| ^ p₀) s volume := by
  have hdu := (integrableOn_du_grad_term hp₀ hp_iso uU j hp
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ ↦ (1 : ℝ)) _)
    (Eventually.of_forall fun _ ↦ abs_one.le)).mono_set hs
  simp only [one_mul] at hdu
  have hm : AEStronglyMeasurable (fun x ↦ η x ^ n * (W1pAniso.value uU x + ε) ^ e *
      |W1pAniso.partialDerivLp hp uU j x| ^ p₀) (volume.restrict s) :=
    ((hηc.pow n).aestronglyMeasurable.restrict.mul
      ((((Lp.aestronglyMeasurable (W1pAniso.value uU)).mono_measure
        (Measure.restrict_mono hs le_rfl)).aemeasurable.add_const ε).pow_const
          e).aestronglyMeasurable).mul hdu.aestronglyMeasurable
  refine (hdu.const_mul (ε ^ e)).mono' hm ?_
  filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hu_bounds] with x ⟨_, _⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 n)
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))]
  have h1 : η x ^ n * (W1pAniso.value uU x + ε) ^ e ≤ ε ^ e :=
    (mul_le_mul (pow_le_one₀ (hη01 x).1 (hη01 x).2)
      (Real.rpow_le_rpow_of_nonpos hε (by linarith) he)
      (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)

private lemma iso_caccioppoli_subball {N : ℕ} {p₀ : ℝ} (hp₀2 : 2 ≤ p₀)
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp_iso : ∀ j, p j = p₀)
    {y : EuclideanSpace ℝ (Fin N)} {r α Λ M ε γ : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hαΛ : α ≤ Λ) (hε : 0 < ε) (hγ : 0 < γ)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p}
    (hu : IsAnisoWeakSupersol a 0 uU)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M)
    (u_cut : W1p0Aniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p)
    (huc_nn : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), 0 ≤ W1p0Aniso.value u_cut x)
    (huc_eq : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      x ∈ Metric.ball y ((15 / 4) * r) → W1p0Aniso.value u_cut x = W1pAniso.value uU x ∧
        ∀ j, W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.partialDerivLp Fact.out uU j x)
    {z : EuclideanSpace ℝ (Fin N)} {s₂ : ℝ} (hz : Metric.ball z s₂ ⊆ Metric.ball y ((15 / 4) * r))
    (η : 𝓓(⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩, ℝ)) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hηB : tsupport (η : EuclideanSpace ℝ (Fin N) → ℝ) ⊆ Metric.ball z s₂) {B_grad : ℝ}
    (_hB_grad0 : 0 ≤ B_grad)
    (hη_grad : ∀ x, ‖gradient (η : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤ B_grad) :
    ∑ j : Fin N, ∫ x in Metric.ball z s₂,
        η x ^ Nat.ceil p₀ * (W1pAniso.value uU x + ε) ^ (-γ - 1) *
          |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume ≤
      (N : ℝ) * isoCacConst p₀ α Λ γ * B_grad ^ p₀ *
        ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) ∂volume := by
  have hp₀_pos : 0 < p₀ := by linarith
  have hz4 : Metric.ball z s₂ ⊆ Metric.ball y (4 * r) :=
    hz.trans (Metric.ball_subset_ball (by linarith))
  have hcac := hu.caccioppoli_negPow_ball hp₀2 hp_iso hα hαΛ hε hγ ha_meas ha_bounds hu_bounds
    u_cut η hη01 huc_nn (huc_eq.mono fun x hx hηx ↦ hx (hz (hηB (subset_tsupport _ hηx))))
  have hLHS : ∑ j : Fin N, ∫ x in Metric.ball z s₂, η x ^ Nat.ceil p₀ *
        (W1pAniso.value uU x + ε) ^ (-γ - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume ≤
      ∑ j : Fin N, ∫ x in Metric.ball y (4 * r), η x ^ Nat.ceil p₀ *
        (W1pAniso.value uU x + ε) ^ (-γ - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume :=
    Finset.sum_le_sum fun j _ ↦ MeasureTheory.setIntegral_mono_set
      (iso_integrableOn_cac_term hp₀_pos hp_iso hε (by linarith) j Fact.out hu_bounds
        η.contDiff.continuous hη01 _ subset_rfl)
      (hu_bounds.mono fun x ⟨_, _⟩ ↦ mul_nonneg (mul_nonneg (pow_nonneg (hη01 x).1 _)
        (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _))
      (Eventually.of_forall hz4)
  have hV_int := iso_integrableOn_rpow hε hu_bounds hz4 measure_ball_lt_top.ne (e := p₀ - 1 - γ)
  have hRHS_j (j : Fin N) : ∫ x in Metric.ball y (4 * r),
      (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀ ∂volume ≤
      B_grad ^ p₀ * ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) ∂volume := by
    have hrestrict : ∫ x in Metric.ball y (4 * r),
        (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) * |partialDerivTestFun η j x| ^ p₀ ∂volume =
        ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) *
          |partialDerivTestFun η j x| ^ p₀ ∂volume := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx2 : x ∈ Metric.ball z s₂
      · rw [indicator_of_mem (hz4 hx2), indicator_of_mem hx2]
      · have hd0 : partialDerivTestFun η j x = 0 := by
          have hfd : fderiv ℝ (η : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun ht ↦ hx2 (hηB (tsupport_fderiv_subset ℝ ht))
          rw [partialDerivTestFun_apply, gradient, hfd, map_zero, PiLp.zero_apply]
        by_cases hx4 : x ∈ Metric.ball y (4 * r)
        · rw [indicator_of_mem hx4, indicator_of_notMem hx2, hd0, abs_zero,
            Real.zero_rpow hp₀_pos.ne', mul_zero]
        · rw [indicator_of_notMem hx4, indicator_of_notMem hx2]
    rw [hrestrict, ← integral_const_mul]
    have hpt_cont : Continuous (fun x ↦ partialDerivTestFun η j x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          (η.contDiff.continuous_fderiv (by simp)))
    have hd_le (x : EuclideanSpace ℝ (Fin N)) : |partialDerivTestFun η j x| ≤ B_grad := by
      rw [partialDerivTestFun_apply]
      have h1 : |(∇ (η : _ → ℝ) x) j| ≤ ‖∇ (η : _ → ℝ) x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ (η : _ → ℝ) x) j
      exact h1.trans (hη_grad x)
    have hbm : IntegrableOn (fun x ↦ (W1pAniso.value uU x + ε) ^ (p₀ - 1 - γ) *
        |partialDerivTestFun η j x| ^ p₀) (Metric.ball z s₂) volume := by
      refine (hV_int.const_mul (B_grad ^ p₀)).mono'
        (hV_int.aestronglyMeasurable.mul
          (hpt_cont.abs.aemeasurable.pow_const p₀).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_mono (Measure.restrict_mono hz4 le_rfl) hu_bounds] with x ⟨_, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (abs_nonneg _) _)), mul_comm (B_grad ^ p₀)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hd_le x) hp₀_pos.le)
        (Real.rpow_nonneg (by linarith) _)
    refine integral_mono_ae hbm (hV_int.const_mul _) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hz4 le_rfl) hu_bounds] with x ⟨_, _⟩
    rw [mul_comm (B_grad ^ p₀)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hd_le x) hp₀_pos.le)
      (Real.rpow_nonneg (by linarith) _)
  have hC_nn := isoCacConst_nonneg (p₀ := p₀) (by linarith) hα (hα.trans_le hαΛ).le hγ
  have hmul := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hRHS_j j) hC_nn
  refine (hLHS.trans hcac).trans (hmul.trans_eq ?_)
  dsimp only [isoCacConst]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma iso_log_bmo_on_ball {N : ℕ} [NeZero N] {p₀ : ℝ} (hp₀2 : 2 ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp_iso : ∀ j, p j = p₀)
    {y : EuclideanSpace ℝ (Fin N)} {r α Λ M ε c_η : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hαΛ : α ≤ Λ) (hε : 0 < ε) (hc_η : 0 < c_η)
    (hcut : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ Metric.closedBall x₀ r, η x = 1) ∧
        tsupport η ⊆ Metric.ball x₀ R ∧ ∀ x, ‖gradient η x‖ ≤ c_η / (R - r))
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p}
    (hu : IsAnisoWeakSupersol a 0 uU)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M)
    (u_cut : W1p0Aniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p)
    (huc_nn : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), 0 ≤ W1p0Aniso.value u_cut x)
    (huc_eq : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      x ∈ Metric.ball y ((15 / 4) * r) → W1p0Aniso.value u_cut x = W1pAniso.value uU x ∧
        ∀ j, W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.partialDerivLp Fact.out uU j x)
    (W_iso : W1p volume ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ (ENNReal.ofReal p₀))
    (hlog_grad : ∀ᵐ x ∂volume.restrict (Metric.ball y (3 * r)), ∀ j : Fin N,
      (W1p.gradient W_iso x) j =
        (W1pAniso.value uU x + ε)⁻¹ * W1pAniso.partialDerivLp Fact.out uU j x)
    {z : EuclideanSpace ℝ (Fin N)} {s : ℝ}
    (hzs : Metric.ball z s ⊆ Metric.ball y (3 * r)) (hs_le : s ≤ r / 2) :
    let C_grad := ((N : ℝ) ^ (p₀ / 2 + 1) * isoCacConst p₀ α Λ (p₀ - 1) *
      (2 : ℝ) ^ N) ^ (1 / p₀) * c_η
    ⨍⁻ x in Metric.ball z s,
        ‖W1p.value W_iso x - ⨍ t in Metric.ball z s, W1p.value W_iso t ∂volume‖ₑ ∂volume ≤
      ((2 : ℝ) ^ (N + 1) * C_grad).toNNReal := by
  intro C_grad
  rcases le_or_gt s 0 with hs | hs
  · rw [Metric.ball_eq_empty.mpr hs, setLAverage_eq, Measure.restrict_empty,
      lintegral_zero_measure, ENNReal.zero_div]
    exact zero_le
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 0 < p₀ - 1 := by linarith
  have hΛ : 0 < Λ := hα.trans_le hαΛ
  have hC_cac_pos : 0 < isoCacConst p₀ α Λ (p₀ - 1) := by
    have : 0 < (Nat.ceil p₀ : ℝ) := hp₀_pos.trans_le (Nat.le_ceil p₀)
    dsimp only [isoCacConst]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hC_grad_pos : 0 < C_grad := by dsimp only [C_grad]; positivity
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  have hB34 : Metric.ball y (3 * r) ⊆ (B₄ : Set _) := Metric.ball_subset_ball (by linarith)
  have h2s_sub : Metric.ball z (2 * s) ⊆ Metric.ball y ((15 / 4) * r) := by
    have := (TauCeti.ball_subset_ball_iff hs).mp hzs
    exact Metric.ball_subset_ball' (by linarith [dist_nonneg (x := z) (y := y)])
  have h2s_sub4 : Metric.ball z (2 * s) ⊆ (B₄ : Set _) :=
    h2s_sub.trans (Metric.ball_subset_ball (by linarith))
  obtain ⟨η_z, hηz_sm, hηz_c, hηz_01, hηz_one, hηz_B, hηz_grad⟩ :=
    hcut z (r := s) (R := 2 * s) hs.le (by linarith)
  let η_z_d : 𝓓(B₄, ℝ) := ⟨η_z, hηz_sm, hηz_c, hηz_B.trans h2s_sub4⟩
  have hcac := iso_caccioppoli_subball hp₀2 hp_iso hr hα hαΛ hε hp₀1 hu ha_meas ha_bounds
    hu_bounds u_cut huc_nn huc_eq h2s_sub η_z_d hηz_01 hηz_B (by positivity : 0 ≤ c_η / s)
    (fun x ↦ by have := hηz_grad x; rwa [show 2 * s - s = s by ring] at this)
  have hs_2s : Metric.ball z s ⊆ Metric.ball z (2 * s) := Metric.ball_subset_ball (by linarith)
  have hgn_m : AEStronglyMeasurable (W1p.gradient W_iso) (volume.restrict (Metric.ball z s)) :=
    (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono (hzs.trans hB34) le_rfl)
  have hgn_int : IntegrableOn (fun x ↦ ‖W1p.gradient W_iso x‖ ^ p₀) (Metric.ball z s) volume := by
    have hm : MemLp (W1p.gradient W_iso) (ENNReal.ofReal p₀)
        (volume.restrict (Metric.ball z s)) :=
      (Lp.memLp _).mono_measure (Measure.restrict_mono (hzs.trans hB34) le_rfl)
    change Integrable _ (volume.restrict (Metric.ball z s))
    simpa [ENNReal.toReal_ofReal hp₀_pos.le] using
      hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top
  have hdu_int (j : Fin N) : IntegrableOn
      (fun x ↦ η_z x ^ Nat.ceil p₀ * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀) (Metric.ball z (2 * s)) volume :=
    iso_integrableOn_cac_term hp₀_pos hp_iso hε (by linarith) j Fact.out hu_bounds
      hηz_sm.continuous hηz_01 _ h2s_sub4
  let g_sum : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (N : ℝ) ^ (p₀ / 2) * ∑ j : Fin N,
    η_z x ^ Nat.ceil p₀ * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
      |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀
  have hg_int : IntegrableOn g_sum (Metric.ball z (2 * s)) volume :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hdu_int j).const_mul _
  have hpt : ∀ᵐ x ∂volume.restrict (Metric.ball z s), ‖W1p.gradient W_iso x‖ ^ p₀ ≤ g_sum x := by
    filter_upwards [ae_mono (Measure.restrict_mono hzs le_rfl) hlog_grad,
      ae_mono (Measure.restrict_mono (hs_2s.trans h2s_sub4) le_rfl) hu_bounds,
      ae_restrict_mem measurableSet_ball] with x hgx ⟨_, _⟩ hxs
    have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
    refine (euclidean_norm_rpow_le_sum hp₀_pos _).trans_eq ?_
    dsimp only [g_sum]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hgx j, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hv_pos), Real.inv_rpow hv_pos.le, ← Real.rpow_neg hv_pos.le,
      hηz_one x (Metric.ball_subset_closedBall hxs), one_pow, one_mul,
      show -p₀ = -(p₀ - 1) - 1 by ring]
  have hg_nn : 0 ≤ᵐ[volume.restrict (Metric.ball z (2 * s))] g_sum :=
    Filter.Eventually.mono (ae_mono (Measure.restrict_mono h2s_sub4 le_rfl) hu_bounds)
      fun x ⟨_, _⟩ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg
        (pow_nonneg (hηz_01 x).1 _) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hvol_2s : volume.real (Metric.ball z (2 * s)) =
      (2 : ℝ) ^ N * volume.real (Metric.ball z s) := by
    rw [TauCeti.PDE.volume_real_ball_eq_pow z (by positivity),
      TauCeti.PDE.volume_real_ball_eq_pow z hs, mul_pow, mul_assoc]
  have hC_eq : (N : ℝ) ^ (p₀ / 2) * ((N : ℝ) * isoCacConst p₀ α Λ (p₀ - 1) *
      (c_η / s) ^ p₀ * (2 : ℝ) ^ N) = (C_grad / s) ^ p₀ := by
    rw [Real.div_rpow hc_η.le hs.le, Real.div_rpow hC_grad_pos.le hs.le]
    dsimp only [C_grad]
    rw [Real.mul_rpow (by positivity) hc_η.le, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp₀_pos.ne', Real.rpow_one, Real.rpow_add hN_pos, Real.rpow_one]; ring
  have hgrad_real : ∫ x in Metric.ball z s, ‖W1p.gradient W_iso x‖ ^ p₀ ∂volume ≤
      (C_grad / s) ^ p₀ * volume.real (Metric.ball z s) := calc
    _ ≤ ∫ x in Metric.ball z s, g_sum x ∂volume :=
        integral_mono_ae hgn_int (hg_int.mono_set hs_2s) hpt
    _ ≤ ∫ x in Metric.ball z (2 * s), g_sum x ∂volume :=
        MeasureTheory.setIntegral_mono_set hg_int hg_nn (Eventually.of_forall hs_2s)
    _ = (N : ℝ) ^ (p₀ / 2) * ∑ j : Fin N, ∫ x in Metric.ball z (2 * s),
          η_z x ^ Nat.ceil p₀ * (W1pAniso.value uU x + ε) ^ (-(p₀ - 1) - 1) *
            |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume := by
        dsimp only [g_sum]
        rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hdu_int j]
    _ ≤ (N : ℝ) ^ (p₀ / 2) * ((N : ℝ) * isoCacConst p₀ α Λ (p₀ - 1) * (c_η / s) ^ p₀ *
          ∫ x in Metric.ball z (2 * s), (W1pAniso.value uU x + ε) ^ (p₀ - 1 - (p₀ - 1)) ∂volume) :=
        mul_le_mul_of_nonneg_left hcac (by positivity)
    _ = (C_grad / s) ^ p₀ * volume.real (Metric.ball z s) := by
        simp only [sub_self, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one, hvol_2s]
        rw [← hC_eq]; ring
  have hgrad_lp : eLpNorm (W1p.gradient W_iso) (ENNReal.ofReal p₀)
      (volume.restrict (Metric.ball z s)) ≤
      ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p₀⁻¹ := by
    have hlint_eq : ∫⁻ x in Metric.ball z s, ‖W1p.gradient W_iso x‖ₑ ^ p₀ ∂volume =
        ENNReal.ofReal (∫ x in Metric.ball z s, ‖W1p.gradient W_iso x‖ ^ p₀ ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hgn_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp₀_pos).ne'
      ENNReal.ofReal_ne_top hgn_m, ENNReal.toReal_ofReal hp₀_pos.le, hlint_eq, one_div]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hgrad_real) (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (div_nonneg hC_grad_pos.le hs.le), mul_inv_cancel₀ hp₀_pos.ne',
      Real.rpow_one]
  have hPW := TauCeti.W1p.setLAverage_enorm_value_sub_setAverage_ball_le_mul_measure_rpow
    (hzs.trans hB34) W_iso
  rw [finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp₀_pos.le] at hPW
  have hB0 : volume (Metric.ball z s) ≠ 0 := (Metric.measure_ball_pos volume z hs).ne'
  refine (hPW.trans (mul_le_mul' le_rfl hgrad_lp)).trans_eq ?_
  rw [show ENNReal.ofReal (2 ^ (N + 1) * s) * volume (Metric.ball z s) ^ (-p₀⁻¹) *
        (ENNReal.ofReal (C_grad / s) * volume (Metric.ball z s) ^ p₀⁻¹) =
      ENNReal.ofReal (2 ^ (N + 1) * s * (C_grad / s)) *
        (volume (Metric.ball z s) ^ (-p₀⁻¹) * volume (Metric.ball z s) ^ p₀⁻¹) by
    rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity)],
    ← ENNReal.rpow_add _ _ hB0 measure_ball_lt_top.ne, neg_add_cancel, ENNReal.rpow_zero,
    mul_one, show (2 : ℝ) ^ (N + 1) * s * (C_grad / s) = 2 ^ (N + 1) * C_grad by
      field_simp [hs.ne']]
  rfl

private lemma iso_log_crossover {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ} (hp₀2 : 2 ≤ p₀)
    {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) :
    ∃ σ_max : ℝ, 0 < σ_max ∧ ∃ C_JN : ℝ, 0 < C_JN ∧
      ∀ {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)], (∀ j, p j = p₀) →
        ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)} {r M ε : ℝ},
          0 < r → 0 ≤ M → 0 < ε →
          ∀ {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p},
            IsAnisoWeakSupersol a 0 uU →
            AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
              0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M) →
            ∀ {σ : ℝ}, 0 < σ → σ ≤ σ_max →
              (⨍⁻ x in Metric.ball y (2 * r),
                  ENNReal.ofReal (W1pAniso.value uU x + ε) ^ σ ∂volume) *
                (⨍⁻ x in Metric.ball y (2 * r),
                  ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ σ ∂volume) ≤
                ENNReal.ofReal C_JN := by
  have _ : NeZero N := ⟨by omega⟩
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 0 < p₀ - 1 := by linarith
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  obtain ⟨A_JN, hA_JN, C_JN, hC_JN, hJN⟩ := bmo_crossover_ball_of_ball_subset (N := N)
  have hΛ : 0 < Λ := hα.trans_le hαΛ
  set C_grad : ℝ := ((N : ℝ) ^ (p₀ / 2 + 1) * isoCacConst p₀ α Λ (p₀ - 1) *
    (2 : ℝ) ^ N) ^ (1 / p₀) * c_η
  have hC_grad_pos : 0 < C_grad := by
    have : 0 < isoCacConst p₀ α Λ (p₀ - 1) := by
      have : 0 < (Nat.ceil p₀ : ℝ) := hp₀_pos.trans_le (Nat.le_ceil p₀)
      dsimp only [isoCacConst]; positivity
    have : (0 : ℝ) < (N : ℝ) := by positivity
    dsimp only [C_grad]; positivity
  set M_BMO : ℝ := (2 : ℝ) ^ (N + 1) * C_grad
  have hM_BMO_pos : 0 < M_BMO := by dsimp only [M_BMO]; positivity
  refine ⟨A_JN / M_BMO, div_pos hA_JN hM_BMO_pos, C_JN, hC_JN, ?_⟩
  intro p _ hp_iso a y r M ε hr _hM hε uU hu ha_meas ha_bounds ha_bounds_u σ hσ_pos hσ_le
  have _ := aniso_fact_one_le (by linarith : 1 ≤ p₀)
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  obtain ⟨u_cut, huc_nn, huc_eq⟩ := exists_cutoff_w1p0Aniso hr uU ha_bounds_u
  obtain ⟨η_log, hη_sm, hη_c, _, hη_one, hη_B, _⟩ :=
    hcut y (r := 3 * r) (R := 4 * r) (by positivity) (by linarith)
  let η_log_d : 𝓓(B₄, ℝ) := ⟨η_log, hη_sm, hη_c, hη_B⟩
  obtain ⟨w_iso, hw_val, hw_grad⟩ := exists_isoW1p0_mul_contDiffComp hp_iso ha_bounds_u η_log_d
    (TauCeti.PDE.contDiff_logTest (a := 0) hε) (inv_nonneg.mpr hε.le)
    (TauCeti.PDE.abs_deriv_logTest_le hε)
  let W_iso : W1p volume B₄ (ENNReal.ofReal p₀) := w_iso.1
  have hB34 : Metric.ball y (3 * r) ⊆ (B₄ : Set _) := Metric.ball_subset_ball (by linarith)
  have hf_int : IntegrableOn (W1p.value W_iso) (Metric.ball y (3 * r)) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball y (3 * r))) :=
      ⟨by simpa using measure_ball_lt_top⟩
    exact ((Lp.memLp (W1p.value W_iso)).mono_measure
      (Measure.restrict_mono hB34 le_rfl)).integrable Fact.out
  have hlog_eq : ∀ᵐ x ∂volume.restrict (Metric.ball y (3 * r)),
      W1p.value W_iso x = Real.log (W1pAniso.value uU x + ε) ∧
      ∀ j : Fin N, (W1p.gradient W_iso x) j =
        (W1pAniso.value uU x + ε)⁻¹ * W1pAniso.partialDerivLp Fact.out uU j x := by
    filter_upwards [ae_mono (Measure.restrict_mono hB34 le_rfl) hw_val,
      ae_mono (Measure.restrict_mono hB34 le_rfl) (ae_all_iff.mpr hw_grad),
      ae_mono (Measure.restrict_mono hB34 le_rfl) ha_bounds_u,
      ae_restrict_mem measurableSet_ball] with x hfx hgx ⟨hu0, _⟩ hx3
    have hη1 : η_log x = 1 := hη_one x (Metric.ball_subset_closedBall hx3)
    have hg0 : ∇ η_log x = 0 := by
      have hev : η_log =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hx3) fun z hz ↦ hη_one z (Metric.ball_subset_closedBall hz)
      rw [gradient, hev.fderiv_eq, (hasFDerivAt_const (1 : ℝ) x).fderiv, map_zero]
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [show W1p.value W_iso x = W1p.value w_iso.1 x from rfl, hfx]
      change η_log x * TauCeti.PDE.logTest 0 ε _ = _
      rw [hη1, one_mul, TauCeti.PDE.logTest_eq_of_ge hu0, sub_zero]
    · rw [show (W1p.gradient W_iso x) j = (W1p.gradient w_iso.1 x) j from rfl,
        hgx j, partialDerivTestFun_apply]
      change η_log x * deriv (TauCeti.PDE.logTest 0 ε) _ * _ +
          TauCeti.PDE.logTest 0 ε _ * (∇ η_log x) j = _
      rw [hη1, one_mul, TauCeti.PDE.deriv_logTest_eq_of_ge hε hu0, sub_zero, hg0, PiLp.zero_apply,
        mul_zero, add_zero]
  have hJN_app := hJN (M := M_BMO.toNNReal) (σ := σ) hr hf_int
    (fun z s hzs hs_le ↦ iso_log_bmo_on_ball hp₀2 hp_iso hr hα hαΛ hε hc_η hcut hu ha_meas
      ha_bounds ha_bounds_u u_cut huc_nn huc_eq W_iso (hlog_eq.mono fun _ h ↦ h.2) hzs hs_le)
    (by
      rw [abs_of_pos hσ_pos, Real.coe_toNNReal _ hM_BMO_pos.le]
      exact (mul_le_mul_of_nonneg_right hσ_le hM_BMO_pos.le).trans_eq
        (div_mul_cancel₀ A_JN hM_BMO_pos.ne'))
  have hB23 : Metric.ball y (2 * r) ⊆ Metric.ball y (3 * r) := Metric.ball_subset_ball (by linarith)
  have hu2r := ae_mono (Measure.restrict_mono (hB23.trans hB34) le_rfl) ha_bounds_u
  have hexp_eq (τ : ℝ) :
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (τ * W1p.value W_iso x)) ∂volume =
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ τ) ∂volume := by
    refine lavg_congr_of_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono hB23 le_rfl) hlog_eq, hu2r]
      with x ⟨hlog, _⟩ ⟨_, _⟩
    rw [hlog, Real.rpow_def_of_pos (by linarith : 0 < W1pAniso.value uU x + ε), mul_comm]
  have hpos_avg :
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (W1pAniso.value uU x + ε) ^ σ ∂volume =
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (σ * W1p.value W_iso x)) ∂volume :=
    (hexp_eq σ).symm ▸ lavg_congr_of_ae (Filter.Eventually.mono hu2r fun _ ⟨_, _⟩ ↦
      ENNReal.ofReal_rpow_of_pos (by linarith))
  have hneg_avg :
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ σ ∂volume =
      ⨍⁻ x in Metric.ball y (2 * r),
        ENNReal.ofReal (Real.exp (-(σ * W1p.value W_iso x))) ∂volume := by
    have heq := hexp_eq (-σ); simp only [neg_mul] at heq
    rw [heq]; refine lavg_congr_of_ae (Filter.Eventually.mono hu2r fun x ⟨_, _⟩ ↦ ?_)
    have hv : 0 < W1pAniso.value uU x + ε := by linarith
    dsimp only
    rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv), Real.inv_rpow hv.le, ← Real.rpow_neg hv.le]
  rwa [hpos_avg, hneg_avg]

private lemma iso_moser_step_subball {N : ℕ} [NeZero N] {p₀ : ℝ} (hp₀2 : 2 ≤ p₀)
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp_iso : ∀ j, p j = p₀)
    {y : EuclideanSpace ℝ (Fin N)} {r α Λ M ε : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hαΛ : α ≤ Λ) (hε : 0 < ε)
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p}
    (hu : IsAnisoWeakSupersol a 0 uU)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))))
    (ha_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ)
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M)
    (u_cut : W1p0Aniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p)
    (huc_nn : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), 0 ≤ W1p0Aniso.value u_cut x)
    (huc_eq : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      x ∈ Metric.ball y ((15 / 4) * r) → W1p0Aniso.value u_cut x = W1pAniso.value uU x ∧
        ∀ j, W1p0Aniso.partialDerivLp u_cut j x = W1pAniso.partialDerivLp Fact.out uU j x)
    {c_η : ℝ} (hc_η : 0 < c_η)
    (hcut : ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ Metric.closedBall x₀ r, η x = 1) ∧
        tsupport η ⊆ Metric.ball x₀ R ∧ ∀ x, ‖gradient η x‖ ≤ c_η / (R - r))
    {z : EuclideanSpace ℝ (Fin N)} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂_2 : s₂ ≤ 2 * s₁)
    (hz : Metric.ball z s₂ ⊆ Metric.ball y ((15 / 4) * r))
    {s_exp γ_cac q : ℝ} (hγ_cac : 0 < γ_cac) (hs_exp : p₀ - 1 - γ_cac = s_exp)
    (hpq : p₀ ≤ q) (hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t, |deriv Φ t| ≤ L)
    (hΦ_eq : ∀ t, 0 ≤ t → t ≤ M →
      Φ t = (t + ε) ^ (s_exp / p₀) ∧ |deriv Φ t| = |s_exp / p₀| * (t + ε) ^ (s_exp / p₀ - 1)) :
    (⨍⁻ x in Metric.ball z s₁,
        ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ^ (q / p₀) ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal (isoStepConst N p₀ α Λ c_η q s_exp γ_cac * (s₂ / (s₂ - s₁))) *
        (⨍⁻ x in Metric.ball z s₂,
          ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ∂volume) ^ (1 / p₀) := by
  have hp₀1 : 1 ≤ p₀ := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hq_pos : 0 < q := hp₀_pos.trans_le hpq
  have hs₂ : 0 < s₂ := hs₁.trans hs₁₂
  set n : ℕ := Nat.ceil p₀
  have hn_ne : n ≠ 0 := by
    have hn2 : 2 ≤ n := by exact_mod_cast hp₀2.trans (Nat.le_ceil p₀)
    omega
  have hz4 : Metric.ball z s₂ ⊆ Metric.ball y (4 * r) :=
    hz.trans (Metric.ball_subset_ball (by linarith))
  have hs₁₂_sub : Metric.ball z s₁ ⊆ Metric.ball z s₂ := Metric.ball_subset_ball hs₁₂.le
  obtain ⟨η_raw, hη_sm, hη_c, hη_01, hη_one, hη_B, hη_grad⟩ :=
    hcut z (r := s₁) (R := s₂) hs₁.le hs₁₂
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball z s₂, Metric.isOpen_ball⟩
  let u₂ : W1pAniso B₂ p := W1pAniso.restrictSubOpen hz4 uU
  have hval_ae : (W1pAniso.value u₂ : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Metric.ball z s₂)] W1pAniso.value uU :=
    W1pAniso.value_restrictSubOpen_ae (U := B₂) hz4 uU
  have hu₂_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball z s₂),
      0 ≤ W1pAniso.value u₂ x ∧ W1pAniso.value u₂ x ≤ M := by
    filter_upwards [hval_ae, ae_mono (Measure.restrict_mono hz4 le_rfl) hu_bounds] with x h1 h2
    rwa [h1]
  let η₂ : 𝓓(B₂, ℝ) :=
    ⟨fun x ↦ η_raw x ^ n, (hη_sm.of_le (by simp)).pow n,
      TauCeti.PDE.hasCompactSupport_pow_of_ne_zero hη_c hn_ne,
      (TauCeti.PDE.tsupport_pow_le hn_ne).trans hη_B⟩
  let ηU : 𝓓(B₄, ℝ) := ⟨η_raw, hη_sm, hη_c, hη_B.trans hz4⟩
  have hsob := isoSobolev_ball_mul_comp hp₀1 hpq hδn hp_iso hs₂ hu₂_bounds η₂ hΦ hL0 hL
  have hLHS_eq : ⨍⁻ x in Metric.ball z s₁,
        ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ^ (q / p₀) ∂volume =
      ⨍⁻ x in Metric.ball z s₁, ‖η₂ x * Φ (W1pAniso.value u₂ x)‖ₑ ^ q ∂volume := by
    refine lavg_congr_of_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono hs₁₂_sub le_rfl) hval_ae,
      ae_mono (Measure.restrict_mono (hs₁₂_sub.trans hz4) le_rfl) hu_bounds,
      ae_restrict_mem measurableSet_ball] with x hval ⟨hx0, hxM⟩ hx1
    have hη1 : η₂ x = 1 := by
      change η_raw x ^ n = 1; rw [hη_one x (Metric.ball_subset_closedBall hx1), one_pow]
    have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
    rw [hη1, one_mul, hval, (hΦ_eq _ hx0 hxM).1,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg hv_pos.le _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hv_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hv_pos _),
      ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hv_pos.le]
    congr 2; field_simp [hp₀_pos.ne']
  have hLHS_mono : (⨍⁻ x in Metric.ball z s₁,
        ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ^ (q / p₀) ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal (2 ^ ((N : ℝ) / q)) *
        (⨍⁻ x in Metric.ball z s₂, ‖η₂ x * Φ (W1pAniso.value u₂ x)‖ₑ ^ q ∂volume) ^ (1 / q) := by
    rw [hLHS_eq]
    have hmono := TauCeti.PDE.setLAverage_ball_mono_radius (x₀ := z) hs₁ hs₁₂.le
      (fun x ↦ ‖η₂ x * Φ (W1pAniso.value u₂ x)‖ₑ ^ q)
    refine (ENNReal.rpow_le_rpow hmono (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_natCast (s₂ / s₁) N, ← Real.rpow_mul (by positivity), mul_one_div]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ hs₁).mpr hs₂_2) (by positivity))
  have hcac := iso_caccioppoli_subball hp₀2 hp_iso hr hα hαΛ hε hγ_cac hu ha_meas ha_bounds
    hu_bounds u_cut huc_nn huc_eq hz ηU hη_01 hη_B (by positivity : 0 ≤ c_η / (s₂ - s₁)) hη_grad
  rw [hs_exp] at hcac
  have hd_all : ∀ᵐ x ∂volume.restrict (Metric.ball z s₂), ∀ j : Fin N,
      W1pAniso.partialDerivLp Fact.out u₂ j x = W1pAniso.partialDerivLp Fact.out uU j x :=
    ae_all_iff.mpr fun j ↦
      W1pAniso.partialDerivLp_restrictSubOpen_ae (U := B₂) Fact.out hz4 uU j
  have hV_int := iso_integrableOn_rpow hε hu_bounds hz4 measure_ball_lt_top.ne (e := s_exp)
  let maj : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ∑ j : Fin N,
    (|s_exp / p₀| ^ p₀ * (η_raw x ^ n * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀) +
      (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ * (W1pAniso.value uU x + ε) ^ s_exp)
  have hmaj_pt : ∀ᵐ x ∂volume.restrict (Metric.ball z s₂), ∑ j : Fin N,
      (|η₂ x * deriv Φ (W1pAniso.value u₂ x) * W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ +
       |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀) ≤ maj x := by
    filter_upwards [hval_ae, hd_all,
      ae_mono (Measure.restrict_mono hz4 le_rfl) hu_bounds] with x hval hdu ⟨hx0, hxM⟩
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
    have hη_le : |η₂ x| ^ p₀ ≤ η_raw x ^ n := by
      change |η_raw x ^ n| ^ p₀ ≤ η_raw x ^ n
      have h01 : 0 ≤ η_raw x ^ n ∧ η_raw x ^ n ≤ 1 :=
        ⟨pow_nonneg (hη_01 x).1 n, pow_le_one₀ (hη_01 x).1 (hη_01 x).2⟩
      rw [abs_of_nonneg h01.1]
      rcases eq_or_lt_of_le h01.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hp₀_pos.ne']
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos h01.2 hp₀1).trans_eq (Real.rpow_one _)
    have hder_eq : |deriv Φ (W1pAniso.value uU x)| ^ p₀ =
        |s_exp / p₀| ^ p₀ * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) := by
      rw [(hΦ_eq _ hx0 hxM).2, Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hv_pos.le _),
        ← Real.rpow_mul hv_pos.le]; congr 2; rw [← hs_exp]; field_simp [hp₀_pos.ne']; ring
    have ht1 : |η₂ x * deriv Φ (W1pAniso.value u₂ x) *
        W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ ≤
        |s_exp / p₀| ^ p₀ * (η_raw x ^ n * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) *
          |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀) := by
      rw [hval, hdu j, abs_mul, abs_mul, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (abs_nonneg _), Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hder_eq]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_le (by positivity))
        (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
    have hd_η2 : |partialDerivTestFun η₂ j x| ^ p₀ ≤ (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ := by
      have hgr := TauCeti.PDE.gradient_pow_apply (hη_sm.of_le (by simp)) n x
      have hgn : |(∇ η_raw x) j| ≤ ‖∇ η_raw x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ η_raw x) j
      have h1 : |partialDerivTestFun η₂ j x| ≤ (n : ℝ) * (c_η / (s₂ - s₁)) := by
        change |((∇ (fun y ↦ η_raw y ^ n) x) j)| ≤ _
        rw [hgr, PiLp.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hη_01 x).1 _))]
        exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg n)
          (pow_le_one₀ (hη_01 x).1 (hη_01 x).2)) (hgn.trans (hη_grad x))
          (abs_nonneg _) (Nat.cast_nonneg n)
      exact (Real.rpow_le_rpow (abs_nonneg _) h1 hp₀_pos.le).trans_eq
        (Real.mul_rpow (Nat.cast_nonneg n) (div_nonneg hc_η.le (sub_pos.mpr hs₁₂).le))
    have ht2 : |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀ ≤
        (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ * (W1pAniso.value uU x + ε) ^ s_exp := by
      rw [hval, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), (hΦ_eq _ hx0 hxM).1,
        abs_of_pos (Real.rpow_pos_of_pos hv_pos _), ← Real.rpow_mul hv_pos.le,
        div_mul_cancel₀ _ hp₀_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_right hd_η2 (Real.rpow_nonneg hv_pos.le _)
    exact add_le_add ht1 ht2
  have hterm1 (j : Fin N) : IntegrableOn
      (fun x ↦ |s_exp / p₀| ^ p₀ * (η_raw x ^ n * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀)) (Metric.ball z s₂) volume :=
    (iso_integrableOn_cac_term hp₀_pos hp_iso hε (by linarith) j Fact.out hu_bounds
      hη_sm.continuous hη_01 n hz4).const_mul _
  have hterm2 : IntegrableOn
      (fun x ↦ (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ * (W1pAniso.value uU x + ε) ^ s_exp)
      (Metric.ball z s₂) volume :=
    hV_int.const_mul ((n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀)
  have hsum_j (j : Fin N) : IntegrableOn
      (fun x ↦ |s_exp / p₀| ^ p₀ * (η_raw x ^ n * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) *
        |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀) +
        (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ * (W1pAniso.value uU x + ε) ^ s_exp)
      (Metric.ball z s₂) volume :=
    (hterm1 j).add hterm2
  have hmaj_int : IntegrableOn maj (Metric.ball z s₂) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hsum_j j
  have hη₂_bd (x : EuclideanSpace ℝ (Fin N)) : |η₂ x| ≤ 1 := by
    change |η_raw x ^ n| ≤ 1
    rw [abs_of_nonneg (pow_nonneg (hη_01 x).1 n)]; exact pow_le_one₀ (hη_01 x).1 (hη_01 x).2
  have hsum_int : IntegrableOn (fun x ↦ ∑ j : Fin N,
      (|η₂ x * deriv Φ (W1pAniso.value u₂ x) * W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ +
       |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀))
      (Metric.ball z s₂) volume := by
    refine hmaj_int.mono' (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_) ?_
    · have h1 := integrableOn_du_grad_term hp₀_pos hp_iso u₂ j Fact.out
        ((η₂.contDiff.continuous.aestronglyMeasurable.restrict).mul
          ((hΦ.continuous_deriv le_rfl).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (W1pAniso.value u₂))))
        (Eventually.of_forall fun x ↦ by
          rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hη₂_bd x) (hL _) (abs_nonneg _) zero_le_one)
      obtain ⟨K_Φ, hK_Φ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
        hΦ.continuous.continuousOn
      have h2 := integrableOn_test_grad_term Metric.isBounded_ball hp₀_pos
        ((hΦ.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1pAniso.value u₂))))
        (hu₂_bounds.mono fun x hx ↦ (hK_Φ _ hx).trans (le_max_left K_Φ 0))
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
          ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            (η₂.contDiff.continuous_fderiv (by simp))))
      refine (h1.aestronglyMeasurable.add h2.aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, mul_assoc, partialDerivTestFun_apply,
            Function.comp_apply]
          rfl)
    · filter_upwards [hmaj_pt] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
      exact hx
  have hRHS_real : ∫ x in Metric.ball z s₂, ∑ j : Fin N,
        (|η₂ x * deriv Φ (W1pAniso.value u₂ x) * W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ +
         |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀) ∂volume ≤
      (N : ℝ) * (|s_exp / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac + (n : ℝ) ^ p₀) *
        (c_η / (s₂ - s₁)) ^ p₀ *
        ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ s_exp ∂volume := by
    have hsplit : ∫ x in Metric.ball z s₂, maj x ∂volume =
        |s_exp / p₀| ^ p₀ * ∑ j : Fin N, ∫ x in Metric.ball z s₂,
          η_raw x ^ n * (W1pAniso.value uU x + ε) ^ (-γ_cac - 1) *
            |W1pAniso.partialDerivLp Fact.out uU j x| ^ p₀ ∂volume +
        (N : ℝ) * (n : ℝ) ^ p₀ * (c_η / (s₂ - s₁)) ^ p₀ *
          ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ s_exp ∂volume := by
      change ∫ x in Metric.ball z s₂, (∑ j : Fin N, _) ∂volume = _
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hsum_j j]
      simp_rw [integral_add (hterm1 _) hterm2, integral_const_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    calc _ ≤ ∫ x in Metric.ball z s₂, maj x ∂volume := integral_mono_ae hsum_int hmaj_int hmaj_pt
      _ = _ := hsplit
      _ ≤ |s_exp / p₀| ^ p₀ * ((N : ℝ) * isoCacConst p₀ α Λ γ_cac * (c_η / (s₂ - s₁)) ^ p₀ *
            ∫ x in Metric.ball z s₂, (W1pAniso.value uU x + ε) ^ s_exp ∂volume) + _ :=
          add_le_add (mul_le_mul_of_nonneg_left hcac (by positivity)) le_rfl
      _ = _ := by ring
  have hC_nn := isoCacConst_nonneg hp₀1 hα (hα.trans_le hαΛ).le hγ_cac
  have hcs_nn : 0 ≤ c_η / (s₂ - s₁) := div_nonneg hc_η.le (sub_pos.mpr hs₁₂).le
  have hRHS_avg : (⨍⁻ x in Metric.ball z s₂, ENNReal.ofReal (∑ j : Fin N,
          (|η₂ x * deriv Φ (W1pAniso.value u₂ x) * W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ +
           |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀)) ∂volume) ^ (1 / p₀) ≤
      ENNReal.ofReal (((N : ℝ) * (|s_exp / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac + (n : ℝ) ^ p₀)) ^
          (1 / p₀) * (c_η / (s₂ - s₁))) *
        (⨍⁻ x in Metric.ball z s₂,
          ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ∂volume) ^ (1 / p₀) := by
    have havg : ⨍⁻ x in Metric.ball z s₂, ENNReal.ofReal (∑ j : Fin N,
          (|η₂ x * deriv Φ (W1pAniso.value u₂ x) * W1pAniso.partialDerivLp Fact.out u₂ j x| ^ p₀ +
           |Φ (W1pAniso.value u₂ x) * partialDerivTestFun η₂ j x| ^ p₀)) ∂volume ≤
        ENNReal.ofReal ((N : ℝ) * (|s_exp / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac + (n : ℝ) ^ p₀) *
            (c_η / (s₂ - s₁)) ^ p₀) *
          ⨍⁻ x in Metric.ball z s₂, ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_exp) ∂volume := by
      rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hV_int (Filter.Eventually.mono
          (ae_mono (Measure.restrict_mono hz4 le_rfl) hu_bounds)
          fun x ⟨_, _⟩ ↦ Real.rpow_nonneg (by linarith) _),
        ← ENNReal.ofReal_mul (by positivity), ← ofReal_integral_eq_lintegral_ofReal hsum_int
          (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg
            (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
      exact ENNReal.ofReal_le_ofReal hRHS_real
    refine (ENNReal.rpow_le_rpow havg (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hcs_nn _))
        (by positivity), Real.mul_rpow (by positivity) (Real.rpow_nonneg hcs_nn _),
      ← Real.rpow_mul hcs_nn, mul_one_div_cancel hp₀_pos.ne', Real.rpow_one]
  have hCS_nn := isoSobConst_nonneg hp₀_pos hpq hδn
  have hfin := hLHS_mono.trans (mul_le_mul' le_rfl (hsob.trans (mul_le_mul' le_rfl hRHS_avg)))
  refine hfin.trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [isoStepConst, n]; ring_nf

private lemma iso_neg_moser {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ} (hp₀2 : 2 ≤ p₀) (hp₀N : p₀ ≤ (N : ℝ))
    {α Λ q₀ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) (hq₀ : 0 < q₀) :
    ∃ C_neg : ℝ, 0 < C_neg ∧
      ∀ {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)], (∀ j, p j = p₀) →
        ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)} {r M ε : ℝ},
          0 < r → 0 ≤ M → 0 < ε →
          ∀ {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p},
            IsAnisoWeakSupersol a 0 uU →
            AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
              0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M) →
            ∀ᵐ x ∂volume.restrict (Metric.ball y r), ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ≤
              ENNReal.ofReal C_neg * (⨍⁻ z in Metric.ball y (2 * r),
                ENNReal.ofReal ((W1pAniso.value uU z + ε)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀) := by
  have _ : NeZero N := ⟨by omega⟩
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 1 < p₀ := by linarith
  set κ : ℝ := TauCeti.PDE.sobolevGain N p₀
  have hκ1 : 1 < κ := TauCeti.PDE.one_lt_sobolevGain hp₀1 hp₀N
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  set q : ℝ := κ * p₀
  have hpq : p₀ ≤ q := le_mul_of_one_le_left hp₀_pos.le hκ1.le
  have hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹ := by
    have hden : 2 * (N : ℝ) - p₀ ≠ 0 := by linarith
    have heq : p₀⁻¹ - q⁻¹ = (2 * (N : ℝ))⁻¹ := by
      dsimp only [q, κ]; rw [TauCeti.PDE.sobolevGain_def]; field_simp; ring
    rw [heq]; exact inv_strictAnti₀ (by positivity) (by linarith)
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  set n : ℕ := Nat.ceil p₀
  have hΛ0 : 0 < Λ := hα.trans_le hαΛ
  have hn0 : 0 < (n : ℝ) := hp₀_pos.trans_le (Nat.le_ceil p₀)
  set C_cac_u : ℝ := (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * p₀)) ^ (p₀ - 1) *
    (Λ * (n : ℝ) / p₀) / (α / 2) / p₀ ^ p₀
  set A_step : ℝ := max 1 (2 ^ ((N : ℝ) / q) * isoSobConst N p₀ q *
    ((N : ℝ) * (C_cac_u + (n : ℝ) ^ p₀)) ^ (1 / p₀) * c_η)
  have hA1 : 1 ≤ A_step := le_max_left _ _
  set C_neg : ℝ := (A_step * 4) ^ (p₀ * κ / (q₀ * (κ - 1))) * 2 ^ (p₀ * κ / (q₀ * (κ - 1) ^ 2))
  refine ⟨C_neg, by dsimp only [C_neg]; have := sub_pos.mpr hκ1; positivity, ?_⟩
  intro p _ hp_iso a y r M ε hr _hM hε uU hu ha_meas ha_bounds hu_bounds
  obtain ⟨u_cut, huc_nn, huc_eq⟩ := exists_cutoff_w1p0Aniso hr uU hu_bounds
  set F : EuclideanSpace ℝ (Fin N) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹)
  have hF_m : AEMeasurable F (volume.restrict (Metric.ball y (2 * r))) :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((Lp.aestronglyMeasurable (W1pAniso.value uU)).aemeasurable.add_const ε).inv)).mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)
  have hstep : ∀ {ρ₁ ρ₂ γ : ℝ}, (2 * r) / 2 ≤ ρ₁ → ρ₁ < ρ₂ → ρ₂ ≤ 2 * r → q₀ ≤ γ →
      (⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume) ^ (1 / (κ * γ)) ≤
        ENNReal.ofReal ((A_step * (ρ₂ / (ρ₂ - ρ₁))) ^ (p₀ / γ)) *
          (⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume) ^ (1 / γ) := by
    intro ρ₁ ρ₂ γ hlo h12 hhi hγ
    have hρ₁ : 0 < ρ₁ := by linarith
    have hγ0 : 0 < γ := hq₀.trans_le hγ
    set γ_cac : ℝ := γ + p₀ - 1
    have hγ_cac : 0 < γ_cac := by dsimp only [γ_cac]; linarith
    have hs_exp : p₀ - 1 - γ_cac = -γ := by dsimp only [γ_cac]; ring
    have hΦ_eq : ∀ t : ℝ, 0 ≤ t → t ≤ M →
        TauCeti.PDE.negPowTest 0 ε (γ / p₀) t = (t + ε) ^ ((-γ) / p₀) ∧
        |deriv (TauCeti.PDE.negPowTest 0 ε (γ / p₀)) t| =
          |(-γ) / p₀| * (t + ε) ^ ((-γ) / p₀ - 1) := fun t ht _ ↦
      ⟨by rw [TauCeti.PDE.negPowTest_eq_of_ge ht, sub_zero, neg_div],
       by rw [TauCeti.PDE.deriv_negPowTest_eq_of_ge hε ht, sub_zero, abs_neg,
            abs_of_nonneg (mul_nonneg (div_nonneg hγ0.le hp₀_pos.le) (Real.rpow_nonneg
              (by linarith) _)), neg_div, abs_neg, abs_of_nonneg (div_nonneg hγ0.le hp₀_pos.le)]⟩
    have hms := iso_moser_step_subball hp₀2 hp_iso hr hα hαΛ hε hu ha_meas ha_bounds hu_bounds
      u_cut huc_nn huc_eq hc_η hcut hρ₁ h12 (by linarith) (Metric.ball_subset_ball (by linarith))
      hγ_cac hs_exp hpq hδn (TauCeti.PDE.contDiff_negPowTest (a := 0) hε) (by positivity)
      (TauCeti.PDE.abs_deriv_negPowTest_le (a := 0) hε (div_pos hγ0 hp₀_pos)) hΦ_eq
    have hC_le : |(-γ) / p₀| ^ p₀ * isoCacConst p₀ α Λ γ_cac ≤ C_cac_u := by
      have h1 : |(-γ) / p₀| ^ p₀ = γ ^ p₀ / p₀ ^ p₀ := by
        rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hγ0.le hp₀_pos.le),
          Real.div_rpow hγ0.le hp₀_pos.le]
      have h2 : isoCacConst p₀ α Λ γ_cac = ((2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * p₀)) ^ (p₀ - 1) *
          (Λ * (n : ℝ) / p₀) / (α / 2)) / γ_cac ^ p₀ := by
        dsimp only [isoCacConst]
        change (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ_cac * p₀)) ^ (p₀ - 1) *
          (Λ * (n : ℝ) / p₀) / (α * γ_cac / 2) = _
        rw [show 2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * γ_cac * p₀) =
            (2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * p₀)) / γ_cac by ring_nf,
          Real.div_rpow (by positivity) hγ_cac.le]
        have hγp : γ_cac ^ (p₀ - 1) * γ_cac = γ_cac ^ p₀ := by
          rw [← Real.rpow_add_one hγ_cac.ne']; congr 1; ring
        field_simp [hγ_cac.ne', (Real.rpow_pos_of_pos hγ_cac (p₀ - 1)).ne']; exact hγp.symm
      rw [h1, h2]
      have hrat : (γ / γ_cac) ^ p₀ ≤ 1 :=
        (Real.rpow_le_rpow (div_nonneg hγ0.le hγ_cac.le)
          ((div_le_one hγ_cac).mpr (by dsimp only [γ_cac]; linarith)) hp₀_pos.le).trans_eq
          (Real.one_rpow p₀)
      rw [Real.div_rpow hγ0.le hγ_cac.le] at hrat
      calc (γ ^ p₀ / p₀ ^ p₀) *
            ((2 * (p₀ - 1) * (Λ * (n : ℝ)) / (α * p₀)) ^ (p₀ - 1) * (Λ * (n : ℝ) / p₀) /
              (α / 2) / γ_cac ^ p₀)
          = C_cac_u * (γ ^ p₀ / γ_cac ^ p₀) := by dsimp only [C_cac_u]; ring
        _ ≤ C_cac_u * 1 :=
            mul_le_mul_of_nonneg_left hrat (by dsimp only [C_cac_u]; positivity)
        _ = C_cac_u := mul_one _
    have hstep_le : isoStepConst N p₀ α Λ c_η q (-γ) γ_cac ≤ A_step := by
      have hCS_nn := isoSobConst_nonneg hp₀_pos hpq hδn
      have hC_nn := isoCacConst_nonneg hp₀1.le hα hΛ0.le hγ_cac
      dsimp only [isoStepConst]; refine le_trans ?_ (le_max_right 1 _); gcongr
    have hFL : ⨍⁻ x in Metric.ball y ρ₁,
          ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ (-γ)) ^ (q / p₀) ∂volume =
        ⨍⁻ x in Metric.ball y ρ₁, F x ^ (κ * γ) ∂volume := by
      refine lavg_congr_of_ae (Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_bounds)
        fun x ⟨_, _⟩ ↦ ?_)
      have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
      dsimp only [F]
      rw [Real.rpow_neg hv_pos.le, ← Real.inv_rpow hv_pos.le,
        ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv_pos), ← ENNReal.rpow_mul,
        show γ * (q / p₀) = κ * γ by dsimp only [q]; field_simp [hp₀_pos.ne']]
    have hFR : ⨍⁻ x in Metric.ball y ρ₂, ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ (-γ)) ∂volume =
        ⨍⁻ x in Metric.ball y ρ₂, F x ^ γ ∂volume := by
      refine lavg_congr_of_ae (Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_bounds)
        fun x ⟨_, _⟩ ↦ ?_)
      have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
      dsimp only [F]
      rw [Real.rpow_neg hv_pos.le, ← Real.inv_rpow hv_pos.le,
        ← ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hv_pos)]
    rw [hFL, hFR] at hms
    have hpow := ENNReal.rpow_le_rpow (hms.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hstep_le (div_nonneg (by linarith) (sub_pos.mpr h12).le)))
      le_rfl)) (show 0 ≤ p₀ / γ by positivity)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith)
        (sub_pos.mpr h12).le)) (by positivity)] at hpow
    rwa [show 1 / q * (p₀ / γ) = 1 / (κ * γ) by
        dsimp only [q]; field_simp [hp₀_pos.ne', hκ0.ne', hγ0.ne'],
      show 1 / p₀ * (p₀ / γ) = 1 / γ by field_simp [hp₀_pos.ne', hγ0.ne']] at hpow
  have hmoser := TauCeti.PDE.moser_iteration hκ1 hp₀_pos hq₀ hA1 (by positivity : 0 < 2 * r)
    hF_m hstep
  rwa [show 2 * r / 2 = r by ring] at hmoser

private lemma iso_pos_moser {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ} (hp₀2 : 2 ≤ p₀) (hp₀N : p₀ ≤ (N : ℝ))
    {α Λ β σ_max : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ) (hβ_pos : 0 < β)
    (hβ_bound : p₀ < (N : ℝ) → β < (N : ℝ) * (p₀ - 1) / ((N : ℝ) - p₀)) (hσ_max : 0 < σ_max) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ σ_max ∧ ∃ C_pos : ℝ, 0 < C_pos ∧
      ∀ {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)], (∀ j, p j = p₀) →
        ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)} {r M ε : ℝ},
          0 < r → 0 ≤ M → 0 < ε →
          ∀ {uU : W1pAniso ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩ p},
            IsAnisoWeakSupersol a 0 uU →
            AEStronglyMeasurable a (volume.restrict (Metric.ball y (4 * r))) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)), α ≤ a x ∧ a x ≤ Λ) →
            (∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
              0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M) →
            (⨍⁻ x in Metric.ball y r,
                ENNReal.ofReal (W1pAniso.value uU x + ε) ^ β ∂volume) ^ (1 / β) ≤
              ENNReal.ofReal C_pos * (⨍⁻ x in Metric.ball y (2 * r),
                ENNReal.ofReal (W1pAniso.value uU x + ε) ^ q₀ ∂volume) ^ (1 / q₀) := by
  have _ : NeZero N := ⟨by omega⟩
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀1 : 1 < p₀ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set κ : ℝ := TauCeti.PDE.sobolevGain N p₀
  have hκ1 : 1 < κ := TauCeti.PDE.one_lt_sobolevGain hp₀1 hp₀N
  have hκ0 : 0 < κ := zero_lt_one.trans hκ1
  set lo : ℝ := if p₀ < (N : ℝ) then β * ((N : ℝ) - p₀) / (N : ℝ) else 0
  set hi : ℝ := min (p₀ - 1) β
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]; split_ifs with hlt
    · refine lt_min ?_ ?_
      · have h1 := (lt_div_iff₀ (sub_pos.mpr hlt)).mp (hβ_bound hlt)
        rw [div_lt_iff₀ hN_pos]; linarith
      · have : (N : ℝ) - p₀ < (N : ℝ) := by linarith
        rw [div_lt_iff₀ hN_pos]; nlinarith
    · exact lt_min (by linarith) hβ_pos
  set s_last : ℝ := (lo + hi) / 2
  have hlo_nn : 0 ≤ lo := by
    dsimp only [lo]; split_ifs with hlt
    · exact div_nonneg (mul_nonneg hβ_pos.le (sub_pos.mpr hlt).le) hN_pos.le
    · exact le_rfl
  have hs_last_pos : 0 < s_last := by dsimp only [s_last]; linarith
  have hs_last_lt_p1 : s_last < p₀ - 1 :=
    (by dsimp only [s_last]; linarith : s_last < hi).trans_le (min_le_left _ _)
  have hs_last_lt_β : s_last < β :=
    (by dsimp only [s_last]; linarith : s_last < hi).trans_le (min_le_right _ _)
  set q_last : ℝ := β * p₀ / s_last
  have hpq_last : p₀ ≤ q_last := by
    dsimp only [q_last]; rw [le_div_iff₀ hs_last_pos]
    exact (mul_le_mul_of_nonneg_left hs_last_lt_β.le hp₀_pos.le).trans_eq (mul_comm _ _)
  have hδn_last : p₀⁻¹ - q_last⁻¹ < (N : ℝ)⁻¹ := by
    rw [show q_last⁻¹ = s_last / (β * p₀) by dsimp only [q_last]; rw [inv_div]]
    rcases lt_or_ge p₀ (N : ℝ) with hlt | hge
    · have hlo_eq : lo = β * ((N : ℝ) - p₀) / (N : ℝ) := by
        dsimp only [lo]; exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      have hid : p₀⁻¹ - (N : ℝ)⁻¹ = lo / (β * p₀) := by
        rw [hlo_eq]; field_simp [hp₀_pos.ne', hN_pos.ne', hβ_pos.ne']
      have hgt := div_lt_div_of_pos_right (by dsimp only [s_last]; linarith : lo < s_last)
        (mul_pos hβ_pos hp₀_pos)
      rw [← hid] at hgt; linarith
    · rw [le_antisymm hp₀N hge]
      have : 0 < s_last / (β * (N : ℝ)) := div_pos hs_last_pos (mul_pos hβ_pos hN_pos)
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((s_last / σ_max) / (κ - 1))
  set q₀ : ℝ := s_last / κ ^ m
  have hq₀_pos : 0 < q₀ := div_pos hs_last_pos (pow_pos hκ0 m)
  have hq₀_le : q₀ ≤ σ_max := by
    have hbern : 1 + (m : ℝ) * (κ - 1) ≤ κ ^ m := by
      simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ κ - 1 by linarith) m
    have h1 : s_last / σ_max < (m : ℝ) * (κ - 1) := (div_lt_iff₀ (sub_pos.mpr hκ1)).mp hm
    dsimp only [q₀]; rw [div_le_iff₀ (pow_pos hκ0 m)]
    exact ((div_le_iff₀ hσ_max).mp (by linarith)).trans_eq (mul_comm _ _)
  obtain ⟨c_η, hc_η, hcut⟩ := TauCeti.PDE.exists_smooth_radial_cutoff N
  have hΛ0 : 0 < Λ := hα.trans_le hαΛ
  set stepFac : ℝ → ℝ → ℝ → ℝ := fun q_st s_ex γ_c ↦
    (isoStepConst N p₀ α Λ c_η q_st s_ex γ_c * (2 * ((m : ℝ) + 1))) ^ (p₀ / s_ex)
  have hstepFac_pos : ∀ {q_st s_ex γ_c : ℝ}, p₀ ≤ q_st → p₀⁻¹ - q_st⁻¹ < (N : ℝ)⁻¹ →
      0 < s_ex → 0 < γ_c → 0 < stepFac q_st s_ex γ_c := fun {q_st s_ex γ_c} hpq' hδ' _ hγ' ↦ by
    have hS := isoStepConst_pos (N := N) hp₀1 hα hΛ0 hc_η hpq' hδ' (s_exp := s_ex) hγ'
    dsimp only [stepFac]; exact Real.rpow_pos_of_pos (mul_pos hS (by positivity)) (p₀ / s_ex)
  set q_step : ℝ := κ * p₀
  have hpq_step : p₀ ≤ q_step := le_mul_of_one_le_left hp₀_pos.le hκ1.le
  have hδn_step : p₀⁻¹ - q_step⁻¹ < (N : ℝ)⁻¹ := by
    have hden : 2 * (N : ℝ) - p₀ ≠ 0 := by linarith
    have heq : p₀⁻¹ - q_step⁻¹ = (2 * (N : ℝ))⁻¹ := by
      dsimp only [q_step, κ]; rw [TauCeti.PDE.sobolevGain_def]; field_simp; ring
    rw [heq]; exact inv_strictAnti₀ (by positivity) (by linarith)
  set γ_pow : ℕ → ℝ := fun k ↦ κ ^ k * q₀
  set fac_iter : ℕ → ℝ := fun k ↦ stepFac q_step (γ_pow k) (p₀ - 1 - γ_pow k)
  have hγ_pos : ∀ k, 0 < γ_pow k := fun k ↦ by dsimp only [γ_pow]; positivity
  have hγ_lt : ∀ k ≤ m, γ_pow k < p₀ - 1 := fun k hk ↦ by
    have hpow : κ ^ k ≤ κ ^ m := pow_le_pow_right₀ hκ1.le hk
    have h1 : γ_pow k ≤ s_last := by
      dsimp only [γ_pow, q₀]; rw [mul_div_assoc', div_le_iff₀ (pow_pos hκ0 m)]
      exact (mul_le_mul_of_nonneg_right hpow hs_last_pos.le).trans_eq (mul_comm _ _)
    exact h1.trans_lt hs_last_lt_p1
  have hfac_pos : ∀ k ≤ m, 0 < fac_iter k := fun k hk ↦
    hstepFac_pos hpq_step hδn_step (hγ_pos k) (sub_pos.mpr (hγ_lt k hk))
  set C_iter : ℝ := ∏ k ∈ Finset.range m, fac_iter k
  have hC_iter_pos : 0 < C_iter :=
    Finset.prod_pos fun k hk ↦ hfac_pos k (Nat.le_of_lt (Finset.mem_range.mp hk))
  set C_last : ℝ := stepFac q_last s_last (p₀ - 1 - s_last)
  have hC_last_pos : 0 < C_last :=
    hstepFac_pos hpq_last hδn_last hs_last_pos (sub_pos.mpr hs_last_lt_p1)
  refine ⟨q₀, hq₀_pos, hq₀_le, C_last * C_iter, mul_pos hC_last_pos hC_iter_pos, ?_⟩
  intro p _ hp_iso a y r M ε hr _hM hε uU hu ha_meas ha_bounds hu_bounds
  obtain ⟨u_cut, huc_nn, huc_eq⟩ := exists_cutoff_w1p0Aniso hr uU hu_bounds
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  let A_avg (ρ s : ℝ) : ℝ≥0∞ := (⨍⁻ x in Metric.ball y ρ,
    ENNReal.ofReal (W1pAniso.value uU x + ε) ^ s ∂volume) ^ (1 / s)
  have hpos_step : ∀ {s₁ s₂ q_st s_ex : ℝ}, r ≤ s₁ → s₁ < s₂ → s₂ ≤ 2 * r →
      p₀ ≤ q_st → p₀⁻¹ - q_st⁻¹ < (N : ℝ)⁻¹ → 0 < s_ex → s_ex < p₀ - 1 →
      s₂ / (s₂ - s₁) ≤ 2 * ((m : ℝ) + 1) →
      A_avg s₁ (s_ex * (q_st / p₀)) ≤ ENNReal.ofReal (stepFac q_st s_ex (p₀ - 1 - s_ex)) *
        A_avg s₂ s_ex := by
    intro s₁ s₂ q_st s_ex hs₁_ge hs₁₂ hs₂_le hpq' hδ' hs_ex_pos hs_ex_lt hrat
    set Φ := TauCeti.PDE.posPowClamp 0 (M + 1) ε (s_ex / p₀)
    have hΦ_eq : ∀ t : ℝ, 0 ≤ t → t ≤ M → Φ t = (t + ε) ^ (s_ex / p₀) ∧
        |deriv Φ t| = |s_ex / p₀| * (t + ε) ^ (s_ex / p₀ - 1) := fun t ht0 htM ↦ by
      dsimp only [Φ]
      exact ⟨by rw [TauCeti.PDE.posPowClamp_eq_of_mem ht0 (by linarith), sub_zero],
        by rw [TauCeti.PDE.deriv_posPowClamp_eq_of_mem hM1 hε ht0 (by linarith), sub_zero,
          abs_of_nonneg (mul_nonneg (div_nonneg hs_ex_pos.le hp₀_pos.le)
            (Real.rpow_nonneg (by linarith) _)),
          abs_of_nonneg (div_nonneg hs_ex_pos.le hp₀_pos.le)]⟩
    have hms := iso_moser_step_subball hp₀2 hp_iso hr hα hαΛ hε hu ha_meas ha_bounds hu_bounds
      u_cut huc_nn huc_eq hc_η hcut (hr.trans_le hs₁_ge) hs₁₂ (by linarith)
      (Metric.ball_subset_ball (by linarith)) (sub_pos.mpr hs_ex_lt) (by ring : _ = s_ex) hpq' hδ'
      (TauCeti.PDE.contDiff_posPowClamp (a := 0) (k := M + 1) hM1 hε) (by positivity)
      (TauCeti.PDE.abs_deriv_posPowClamp_le (a := 0) (k := M + 1) hM1 hε
        (div_pos hs_ex_pos hp₀_pos)) hΦ_eq
    have hL_eq : ⨍⁻ x in Metric.ball y s₁,
          ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_ex) ^ (q_st / p₀) ∂volume =
        ⨍⁻ x in Metric.ball y s₁,
          ENNReal.ofReal (W1pAniso.value uU x + ε) ^ (s_ex * (q_st / p₀)) ∂volume := by
      refine lavg_congr_of_ae (Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_bounds)
        fun x ⟨_, _⟩ ↦ ?_)
      dsimp only
      rw [← ENNReal.ofReal_rpow_of_pos (by linarith), ← ENNReal.rpow_mul]
    have hR_eq : ⨍⁻ x in Metric.ball y s₂, ENNReal.ofReal ((W1pAniso.value uU x + ε) ^ s_ex)
          ∂volume =
        ⨍⁻ x in Metric.ball y s₂, ENNReal.ofReal (W1pAniso.value uU x + ε) ^ s_ex ∂volume :=
      lavg_congr_of_ae (Filter.Eventually.mono
        (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_bounds)
        fun x ⟨_, _⟩ ↦ (ENNReal.ofReal_rpow_of_pos (by linarith)).symm)
    rw [hL_eq, hR_eq] at hms
    have hStep_nn := (isoStepConst_pos (N := N) hp₀1 hα hΛ0 hc_η hpq' hδ'
      (s_exp := s_ex) (sub_pos.mpr hs_ex_lt)).le
    have hpow := ENNReal.rpow_le_rpow
      (hms.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrat hStep_nn))
        le_rfl)) (show 0 ≤ p₀ / s_ex by positivity)
    have hq_st_pos : 0 < q_st := hp₀_pos.trans_le hpq'
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hStep_nn (by positivity)) (by positivity)] at hpow
    rwa [show 1 / q_st * (p₀ / s_ex) = 1 / (s_ex * (q_st / p₀)) by
        field_simp [hq_st_pos.ne', hp₀_pos.ne', hs_ex_pos.ne'],
      show 1 / p₀ * (p₀ / s_ex) = 1 / s_ex by field_simp [hp₀_pos.ne', hs_ex_pos.ne']] at hpow
  set rad : ℕ → ℝ := fun k ↦ 2 * r - (k : ℝ) * (r / ((m : ℝ) + 1))
  have hrad_ge (k : ℕ) (hk : k ≤ m + 1) : r ≤ rad k := by
    dsimp only [rad]; have hk1 : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
    have : (k : ℝ) * (r / ((m : ℝ) + 1)) ≤ r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hrad_le (k : ℕ) : rad k ≤ 2 * r := sub_le_self _ (by positivity)
  have hrad_rat (k : ℕ) (_ : k ≤ m) : rad k / (rad k - rad (k + 1)) ≤ 2 * ((m : ℝ) + 1) := by
    have hdiff : rad k - rad (k + 1) = r / ((m : ℝ) + 1) := by dsimp only [rad]; push_cast; ring
    rw [hdiff, div_le_iff₀ (by positivity), show 2 * ((m : ℝ) + 1) * (r / ((m : ℝ) + 1)) = 2 * r by
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]]
    exact hrad_le k
  have hiter : ∀ k ≤ m, A_avg (rad k) (γ_pow k) ≤
      ENNReal.ofReal (∏ i ∈ Finset.range k, fac_iter i) * A_avg (2 * r) q₀ := fun k hk ↦ by
    induction k with
    | zero => simp [show rad 0 = 2 * r by dsimp only [rad]; ring,
        show γ_pow 0 = q₀ by dsimp only [γ_pow]; ring]
    | succ l ihl =>
      have hl_le : l ≤ m := Nat.le_of_succ_le hk
      have hdiff : rad l - rad (l + 1) = r / ((m : ℝ) + 1) := by dsimp only [rad]; push_cast; ring
      have hγ_next : γ_pow (l + 1) = γ_pow l * (q_step / p₀) := by
        dsimp only [γ_pow, q_step]; rw [pow_succ']; field_simp [hp₀_pos.ne']
      have hst := hpos_step (hrad_ge (l + 1) (by omega))
        (by linarith [show 0 < r / ((m : ℝ) + 1) by positivity]) (hrad_le l) hpq_step hδn_step
        (hγ_pos l) (hγ_lt l hl_le) (hrad_rat l hl_le)
      rw [← hγ_next] at hst
      calc _ ≤ ENNReal.ofReal (fac_iter l) * (ENNReal.ofReal (∏ i ∈ Finset.range l, fac_iter i) *
              A_avg (2 * r) q₀) := hst.trans (mul_le_mul' le_rfl (ihl hl_le))
        _ = ENNReal.ofReal (∏ i ∈ Finset.range (l + 1), fac_iter i) * A_avg (2 * r) q₀ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (hfac_pos l hl_le).le, Finset.prod_range_succ,
              mul_comm (fac_iter l)]
  have hm_bound := hiter m le_rfl
  rw [show γ_pow m = s_last by
    dsimp only [γ_pow, q₀]; rw [mul_div_cancel₀ _ (pow_pos hκ0 m).ne']] at hm_bound
  have hs_last_step := hpos_step (hrad_ge (m + 1) le_rfl) (by
      have hdiff : rad m - rad (m + 1) = r / ((m : ℝ) + 1) := by dsimp only [rad]; push_cast; ring
      linarith [show 0 < r / ((m : ℝ) + 1) by positivity])
    (hrad_le m) hpq_last hδn_last hs_last_pos hs_last_lt_p1 (hrad_rat m le_rfl)
  rw [show rad (m + 1) = r by
      dsimp only [rad]; push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring,
    show s_last * (q_last / p₀) = β by
      dsimp only [q_last]; field_simp [hp₀_pos.ne', hs_last_pos.ne']] at hs_last_step
  exact (hs_last_step.trans (mul_le_mul' le_rfl hm_bound)).trans_eq
    (by rw [← mul_assoc, ← ENNReal.ofReal_mul hC_last_pos.le])

/-- Uniform ball-level weak Harnack inequality for bounded nonnegative anisotropic weak
supersolutions in the isotropic subcritical and borderline regime `2 ≤ p₀ ≤ N` (`N ≥ 2`):
for every `β > 0` (with `β < N (p₀ - 1) / (N - p₀)` when `p₀ < N`), there exists `C > 0`
depending only on `(N, p₀, α, Λ, β)` such that on every ball `B(y, r)` with `B(y, 4 r) ⊆ Ω` and
every `ε > 0`,
`(⨍⁻_{B(y, r)} (u + ε)^β)^{1/β} ≤ C * essInf_{B(y, r)} (u + ε)`. -/
theorem exists_isoAnisoWeakSupersol_ball_weakHarnack_le {N : ℕ} (hN : 2 ≤ N) {p₀ : ℝ}
    (hp₀2 : 2 ≤ p₀) (hp₀N : p₀ ≤ (N : ℝ)) {α Λ : ℝ} (hα : 0 < α) (hαΛ : α ≤ Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_bound : p₀ < (N : ℝ) → β < (N : ℝ) * (p₀ - 1) / ((N : ℝ) - p₀)) :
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
              PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf
                (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r := by
  obtain ⟨σ_max, hσ_max, C_JN, hC_JN, hcross⟩ := iso_log_crossover hN hp₀2 hα hαΛ
  obtain ⟨q₀, hq₀_pos, hq₀_le, C_pos, hC_pos, hpos⟩ :=
    iso_pos_moser hN hp₀2 hp₀N hα hαΛ hβ_pos hβ_bound hσ_max
  obtain ⟨C_neg, hC_neg, hneg⟩ := iso_neg_moser hN hp₀2 hp₀N hα hαΛ hq₀_pos
  set C : ℝ := C_pos * C_JN ^ (1 / q₀) * C_neg
  have hC_pos' : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos', ?_⟩
  intro Omega p _ hp_iso a u M hM y r hr hu ha_meas ha_bounds hu_bounds hB4 ε hε
  let B₄ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y (4 * r), Metric.isOpen_ball⟩
  let uU : W1pAniso B₄ p := W1pAniso.restrictSubOpen hB4 u
  have hval_B4 : (W1pAniso.value uU : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Metric.ball y (4 * r))] W1pAniso.value u :=
    W1pAniso.value_restrictSubOpen_ae (U := B₄) hB4 u
  have huU : IsAnisoWeakSupersol a 0 uU := hu.restrictSubOpen hB4
  have ha_measU := ha_meas.mono_measure (Measure.restrict_mono hB4 le_rfl)
  have ha_boundsU := ae_mono (Measure.restrict_mono hB4 le_rfl) ha_bounds
  have hu_boundsU : ∀ᵐ x ∂volume.restrict (Metric.ball y (4 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M := by
    filter_upwards [hval_B4, ae_mono (Measure.restrict_mono hB4 le_rfl) hu_bounds] with x h1 h2
    rwa [h1]
  have hpos_final := hpos hp_iso hr hM hε huU ha_measU ha_boundsU hu_boundsU
  have hneg_u := hneg hp_iso hr hM hε huU ha_measU ha_boundsU hu_boundsU
  set I_pos : ℝ≥0∞ := (⨍⁻ x in Metric.ball y (2 * r),
    ENNReal.ofReal (W1pAniso.value uU x + ε) ^ q₀ ∂volume) ^ (1 / q₀)
  set I_neg : ℝ≥0∞ := (⨍⁻ x in Metric.ball y (2 * r),
    ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ q₀ ∂volume) ^ (1 / q₀)
  have hu_2r : ∀ᵐ x ∂volume.restrict (Metric.ball y (2 * r)),
      0 ≤ W1pAniso.value uU x ∧ W1pAniso.value uU x ≤ M :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl) hu_boundsU
  have hI_neg_pos : I_neg ≠ 0 := by
    have hlo : ENNReal.ofReal ((M + ε)⁻¹) ^ q₀ ≤
        ⨍⁻ x in Metric.ball y (2 * r),
          ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ q₀ ∂volume := by
      have h2 : ∫⁻ _ in Metric.ball y (2 * r), ENNReal.ofReal ((M + ε)⁻¹) ^ q₀ ∂volume ≤
          ∫⁻ x in Metric.ball y (2 * r),
            ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ q₀ ∂volume :=
        lintegral_mono_ae (Filter.Eventually.mono hu_2r fun x ⟨_, _⟩ ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) (by linarith))) hq₀_pos.le)
      rw [setLIntegral_const] at h2
      rwa [setLAverage_eq, ENNReal.le_div_iff_mul_le
        (Or.inl (Metric.measure_ball_pos volume y (by positivity)).ne')
        (Or.inl measure_ball_lt_top.ne)]
    have hpos_lo : (0 : ℝ≥0∞) < (ENNReal.ofReal ((M + ε)⁻¹) ^ q₀) ^ (1 / q₀) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀_pos.ne', ENNReal.rpow_one]
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith))
    exact (hpos_lo.trans_le (ENNReal.rpow_le_rpow hlo (by positivity))).ne'
  have hI_neg_top : I_neg ≠ ⊤ := by
    have hhi : ⨍⁻ x in Metric.ball y (2 * r),
          ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ q₀ ∂volume ≤
        ENNReal.ofReal (ε⁻¹) ^ q₀ := by
      have h2 : ∫⁻ x in Metric.ball y (2 * r),
            ENNReal.ofReal ((W1pAniso.value uU x + ε)⁻¹) ^ q₀ ∂volume ≤
          ∫⁻ _ in Metric.ball y (2 * r), ENNReal.ofReal (ε⁻¹) ^ q₀ ∂volume :=
        lintegral_mono_ae (Filter.Eventually.mono hu_2r fun x ⟨_, _⟩ ↦ ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (inv_anti₀ hε (by linarith))) hq₀_pos.le)
      rw [setLIntegral_const] at h2
      rwa [setLAverage_eq, ENNReal.div_le_iff
        (Metric.measure_ball_pos volume y (by positivity)).ne' measure_ball_lt_top.ne]
    have htop_hi : (ENNReal.ofReal (ε⁻¹) ^ q₀) ^ (1 / q₀) ≠ ⊤ := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq₀_pos.ne', ENNReal.rpow_one]
      exact ENNReal.ofReal_ne_top
    exact ((ENNReal.rpow_le_rpow hhi (by positivity)).trans_lt htop_hi.lt_top).ne
  set b_enn : ℝ≥0∞ := (ENNReal.ofReal C_neg * I_neg)⁻¹
  have hb_top : b_enn ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_neg).ne' hI_neg_pos)
  have hb_pos : 0 < b_enn.toReal := ENNReal.toReal_pos
    (ENNReal.inv_pos.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_neg_top)).ne' hb_top
  have hr4 : Metric.ball y r ⊆ Metric.ball y (4 * r) := Metric.ball_subset_ball (by linarith)
  have hb_le_inf : (b_enn.toReal : EReal) ≤
      PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf
        (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r := by
    refine PaperLib.Analysis.NonlinearPotentialPDE.le_ballEssInf_iff.mpr ?_
    filter_upwards [hneg_u, ae_mono (Measure.restrict_mono hr4 le_rfl) hu_boundsU,
      ae_mono (Measure.restrict_mono hr4 le_rfl) hval_B4] with x hx_neg ⟨_, _⟩ hval
    have hv_pos : 0 < W1pAniso.value uU x + ε := by linarith
    have hinv_le : (ENNReal.ofReal (W1pAniso.value uU x + ε))⁻¹ ≤ ENNReal.ofReal C_neg * I_neg := by
      rwa [← ENNReal.ofReal_inv_of_pos hv_pos]
    have hb_le_v : b_enn ≤ ENNReal.ofReal (W1pAniso.value uU x + ε) := by
      have := ENNReal.inv_le_inv.mpr hinv_le; rwa [inv_inv] at this
    have hreal : b_enn.toReal ≤ W1pAniso.value uU x + ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb_le_v
      rwa [ENNReal.toReal_ofReal hv_pos.le] at h1
    rw [EReal.coe_le_coe_iff, ← hval]; exact hreal
  have hlhs_eq : (⨍⁻ x in Metric.ball y r, ENNReal.ofReal (W1pAniso.value u x + ε) ^ β ∂volume) ^
        (1 / β) =
      (⨍⁻ x in Metric.ball y r, ENNReal.ofReal (W1pAniso.value uU x + ε) ^ β ∂volume) ^
        (1 / β) :=
    congrArg (· ^ (1 / β))
      (lavg_congr_of_ae (Filter.Eventually.mono (ae_mono (Measure.restrict_mono hr4 le_rfl) hval_B4)
        fun x hx ↦ by dsimp only; rw [← hx]))
  rw [hlhs_eq]
  cases hinf : PaperLib.Analysis.NonlinearPotentialPDE.ballEssInf
      (fun x ↦ ((W1pAniso.value u x + ε : ℝ) : EReal)) y r with
  | bot => rw [hinf] at hb_le_inf; exact absurd hb_le_inf (not_le.mpr (EReal.bot_lt_coe _))
  | top =>
    have hc_pos : (0 : EReal) < (ENNReal.ofReal C : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hC_pos'.le]; exact EReal.coe_pos.mpr hC_pos'
    rw [EReal.mul_top_of_pos hc_pos]; exact le_top
  | coe m_inf =>
    rw [hinf, EReal.coe_le_coe_iff] at hb_le_inf
    have hm_nn : 0 ≤ m_inf := hb_pos.le.trans hb_le_inf
    have hb_le_m : b_enn ≤ ENNReal.ofReal m_inf := by
      rw [← ENNReal.ofReal_toReal hb_top]; exact ENNReal.ofReal_le_ofReal hb_le_inf
    have hprod : I_pos * I_neg ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) := by
      have hrp := ENNReal.rpow_le_rpow
        (hcross hp_iso hr hM hε huU ha_measU ha_boundsU hu_boundsU hq₀_pos hq₀_le)
        (show 0 ≤ 1 / q₀ by positivity)
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_pos hC_JN] at hrp
    have hI_pos_le : I_pos ≤ ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal m_inf := by
      have hmul_inv : I_pos = (I_pos * I_neg) * I_neg⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hI_neg_pos hI_neg_top, mul_one]
      have hinv_eq : I_neg⁻¹ = ENNReal.ofReal C_neg * b_enn := by
        dsimp only [b_enn]
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hC_neg).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_neg).ne' ENNReal.ofReal_ne_top, one_mul]
      calc I_pos = (I_pos * I_neg) * (ENNReal.ofReal C_neg * b_enn) := by
            conv_lhs => rw [hmul_inv, hinv_eq]
        _ ≤ ENNReal.ofReal (C_JN ^ (1 / q₀)) * (ENNReal.ofReal C_neg * ENNReal.ofReal m_inf) :=
            mul_le_mul' hprod (mul_le_mul' le_rfl hb_le_m)
        _ = ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal m_inf := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hfinal : (⨍⁻ x in Metric.ball y r,
          ENNReal.ofReal (W1pAniso.value uU x + ε) ^ β ∂volume) ^ (1 / β) ≤
        ENNReal.ofReal C * ENNReal.ofReal m_inf := by
      calc _ ≤ ENNReal.ofReal C_pos * I_pos := hpos_final
        _ ≤ ENNReal.ofReal C_pos *
              (ENNReal.ofReal (C_JN ^ (1 / q₀) * C_neg) * ENNReal.ofReal m_inf) :=
            mul_le_mul' le_rfl hI_pos_le
        _ = ENNReal.ofReal C * ENNReal.ofReal m_inf := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le, ← mul_assoc]
    calc (((⨍⁻ x in Metric.ball y r,
            ENNReal.ofReal (W1pAniso.value uU x + ε) ^ β ∂volume) ^ (1 / β) : ℝ≥0∞) : EReal)
        ≤ ((ENNReal.ofReal C * ENNReal.ofReal m_inf : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.mpr hfinal
      _ = (ENNReal.ofReal C : EReal) * (m_inf : EReal) := by
          simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
            max_eq_left hC_pos'.le, max_eq_left hm_nn]

end IsoWeakHarnack

end AnisotropicSobolev

end
