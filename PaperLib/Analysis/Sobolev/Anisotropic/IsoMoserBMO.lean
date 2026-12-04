module

public import PaperLib.Analysis.Sobolev.Anisotropic.WeakHarnack

import PaperLib.Analysis.NonlinearPotentialPDE.MoserCaccioppoli
import PaperLib.Analysis.Sobolev.Anisotropic.Embedding
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.BoundedMeanOscillation
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Open-Subset Restriction, Ball Sobolev Estimates, and BMO Crossover for Isotropic Problems

This module provides open-subset restriction for `AnisotropicSobolev.W1pAniso` and
`AnisotropicSobolev.IsAnisoWeakSupersol`, the smooth cutoff composition lemma on Euclidean balls,
the scale-invariant ball Sobolev inequality for `η * Φ(u)`, and the ball-to-ball John–Nirenberg
BMO crossover estimate under standard Lean axioms.

## Main declarations

* `AnisotropicSobolev.W1pAniso.restrictSubOpen`,
  `AnisotropicSobolev.W1pAniso.value_restrictSubOpen_ae`,
  `AnisotropicSobolev.W1pAniso.partialDerivLp_restrictSubOpen_ae`,
  `AnisotropicSobolev.IsAnisoWeakSupersol.restrictSubOpen`: open-subset restriction API.
* `AnisotropicSobolev.exists_isoW1p0_mul_contDiffComp`: cutoff-times-`C¹` composition in
  `W_0^{1, p₀}(B)` with chain-rule gradient formula.
* `AnisotropicSobolev.isoSobConst`, `AnisotropicSobolev.isoSobConst_nonneg`,
  `AnisotropicSobolev.isoSobolev_ball_mul_comp`: scale-invariant ball Sobolev inequality for
  `η * Φ(u)`.
* `AnisotropicSobolev.bmo_crossover_ball_of_ball_subset`: local BMO-to-John–Nirenberg crossover
  product bound on `B(y, 2 r)` from local BMO bounds on subballs of `B(y, 3 r)`.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  **14** (1961), 577–591.
* F. John and L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math.
  **14** (1961), 415–426.
* N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic
  equations*, Comm. Pure Appl. Math. **20** (1967), 721–747.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### 1. Open-Subset Restriction for `W1pAniso` and `IsAnisoWeakSupersol` -/

section SubOpenRestriction

/-- Restrict an anisotropic Sobolev function `u : W1pAniso Omega p` to an open subset
`U ⊆ Omega`. -/
def W1pAniso.restrictSubOpen {N : ℕ} {Omega U : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) : W1pAniso U p :=
  have hv : MemLp (W1p.value u.toW1p1 : EuclideanSpace ℝ (Fin N) → ℝ) 1
      (volume.restrict (U : Set _)) :=
    (Lp.memLp (W1p.value u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)
  have hg : MemLp (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) 1
      (volume.restrict (U : Set _)) :=
    (Lp.memLp (W1p.gradient u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)
  let w1 : W1p volume U 1 := W1p.mk (hv.toLp _) (hg.toLp _)
    (((W1p.hasWeakFDerivOn u.toW1p1).mono hU).congr_ae hv.coeFn_toLp.symm |>.congr_ae_deriv
      (hg.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
  { toW1p1 := w1
    memLp_partialDeriv := fun j ↦
      ((u.memLp_partialDeriv j).mono_measure (Measure.restrict_mono hU le_rfl)).ae_eq (by
        have hg' : (W1p.gradient w1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
            =ᵐ[volume.restrict (U : Set _)]
              (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
          dsimp only [w1]; rw [W1p.gradient_mk]; exact hg.coeFn_toLp
        filter_upwards [hg'] with x hx
        rw [anisoPartialDerivFun_def, anisoPartialDerivFun_def]; dsimp only; rw [hx]) }

/-- Almost everywhere agreement of `W1pAniso.value (W1pAniso.restrictSubOpen hU u)` with
`W1pAniso.value u` on `U`. -/
theorem W1pAniso.value_restrictSubOpen_ae {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) :
    (W1pAniso.value (W1pAniso.restrictSubOpen hU u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set _)] (W1pAniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [W1pAniso.value_def, W1pAniso.value_def]; dsimp only [W1pAniso.restrictSubOpen]
  rw [W1p.value_mk]
  exact ((Lp.memLp (W1p.value u.toW1p1)).mono_measure (Measure.restrict_mono hU le_rfl)).coeFn_toLp

/-- Almost everywhere agreement of `W1pAniso.partialDerivLp hp (W1pAniso.restrictSubOpen hU u) j`
with `W1pAniso.partialDerivLp hp u j` on `U`. -/
theorem W1pAniso.partialDerivLp_restrictSubOpen_ae {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} (hp : ∀ j, 1 ≤ p j)
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hp (W1pAniso.restrictSubOpen hU u) j :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (U : Set _)]
        (W1pAniso.partialDerivLp hp u j : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have hg : (W1p.gradient (W1pAniso.restrictSubOpen hU u).toW1p1 :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (U : Set _)]
        (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
    dsimp only [W1pAniso.restrictSubOpen]; rw [W1p.gradient_mk]
    exact ((Lp.memLp (W1p.gradient u.toW1p1)).mono_measure
      (Measure.restrict_mono hU le_rfl)).coeFn_toLp
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae hp (W1pAniso.restrictSubOpen hU u) j,
    ae_mono (Measure.restrict_mono hU le_rfl) (W1pAniso.coeFn_partialDerivLp_ae hp u j),
    hg] with x h1 h2 h3
  rw [h1, h2, anisoPartialDerivFun_def, anisoPartialDerivFun_def]; dsimp only; rw [h3]

/-- Restriction of a weak supersolution `u : W1pAniso Omega p` to an open subset `U ⊆ Omega` is
again a weak supersolution with the same coefficients and source. -/
theorem IsAnisoWeakSupersol.restrictSubOpen {N : ℕ}
    {Omega U : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hU : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {a h : EuclideanSpace ℝ (Fin N) → ℝ} {u : W1pAniso Omega p}
    (hu : IsAnisoWeakSupersol a h u) :
    IsAnisoWeakSupersol a h (W1pAniso.restrictSubOpen hU u) := by
  intro φ hφ
  let ψ : 𝓓(Omega, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩
  have hsup := hu ψ hφ
  have hlhs : ∫ x in (U : Set _), h x * φ x ∂volume =
      ∫ x in (Omega : Set _), h x * ψ x ∂volume := by
    rw [← integral_indicator U.isOpen.measurableSet,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : x ∈ (U : Set _)
    · rw [indicator_of_mem hxU, indicator_of_mem (hU hxU)]; rfl
    · by_cases hxOm : x ∈ (Omega : Set _)
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hxU (φ.tsupport_subset ht)
        rw [indicator_of_notMem hxU, indicator_of_mem hxOm, h0, mul_zero]
      · rw [indicator_of_notMem hxU, indicator_of_notMem hxOm]
  rw [hlhs]; refine hsup.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← integral_indicator Omega.isOpen.measurableSet, ← integral_indicator U.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [ae_imp_of_ae_restrict
    (W1pAniso.partialDerivLp_restrictSubOpen_ae Fact.out hU u j)] with x hx
  by_cases hxU : x ∈ (U : Set _)
  · rw [indicator_of_mem (hU hxU), indicator_of_mem hxU, hx hxU]; rfl
  · by_cases hxOm : x ∈ (Omega : Set _)
    · have hev : (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun ht ↦ hxU (φ.tsupport_subset ht)
      rw [indicator_of_notMem hxU, indicator_of_mem hxOm, partialDerivTestFun_apply,
        show ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 from
          by simp only [gradient, hev.fderiv_eq, fderiv_zero, Pi.zero_apply, map_zero]]
      simp
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxOm]

end SubOpenRestriction

/-! ### 2. Scale-Invariant Ball Sobolev Estimate and BMO Crossover -/

section BallSobolevAndBMO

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

/-- Smooth cutoff product `η * Φ(u)` in `W_0^{1, p₀}(B(y, ρ))` for bounded nonnegative `u` and
globally bounded-derivative `Φ ∈ C^1(ℝ)`. -/
theorem exists_isoW1p0_mul_contDiffComp {N : ℕ} {p₀ : ℝ} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hp_iso : ∀ j, p j = p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] {y : EuclideanSpace ℝ (Fin N)}
    {ρ : ℝ} {u : W1pAniso ⟨Metric.ball y ρ, Metric.isOpen_ball⟩ p} {M : ℝ}
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ),
      0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M)
    (η : 𝓓(⟨Metric.ball y ρ, Metric.isOpen_ball⟩, ℝ)) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t, |deriv Φ t| ≤ L) :
    ∃ w_iso : W1p0 volume ⟨Metric.ball y ρ, Metric.isOpen_ball⟩ (ENNReal.ofReal p₀),
      (W1p.value w_iso.1 : EuclideanSpace ℝ (Fin N) → ℝ)
        =ᵐ[volume.restrict (Metric.ball y ρ)] (fun x ↦ η x * Φ (W1pAniso.value u x)) ∧
      ∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), (W1p.gradient w_iso.1 x) j =
        η x * deriv Φ (W1pAniso.value u x) * W1pAniso.partialDerivLp Fact.out u j x +
          Φ (W1pAniso.value u x) * partialDerivTestFun η j x := by
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball y ρ, Metric.isOpen_ball⟩
  let Φ₀ : ℝ → ℝ := fun t ↦ Φ t - Φ 0
  have hΦ₀ : ContDiff ℝ 1 Φ₀ := hΦ.sub contDiff_const
  have hL' (t : ℝ) : ‖deriv Φ₀ t‖₊ ≤ L.toNNReal := NNReal.coe_le_coe.mp (by
    rw [coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal _ hL0,
      ((hΦ.differentiable one_ne_zero t).hasDerivAt.sub_const (Φ 0)).deriv]; exact hL t)
  let w₀ : W1pAniso B p := W1pAniso.contDiffComp hΦ₀ hL' (sub_self (Φ 0)) u
  let φ₀ : W1p0Aniso B p := W1p0Aniso.ofTestFunction (Omega := B) (p := p) η
  obtain ⟨K_Φ, hK_Φ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hw₀_top : MemLp (W1pAniso.value w₀) ∞ (volume.restrict (B : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (max K_Φ 0 + |Φ 0|) ?_
    filter_upwards [W1pAniso.value_contDiffComp_ae hΦ₀ hL' (sub_self (Φ 0)) u, hu_bounds]
      with x hwx hx_bd
    rw [Real.norm_eq_abs, hwx]
    exact (abs_sub _ _).trans (add_le_add
      (by rw [← Real.norm_eq_abs]; exact (hK_Φ _ hx_bd).trans (le_max_left K_Φ 0)) le_rfl)
  obtain ⟨K_η, hK_η⟩ := η.hasCompactSupport.exists_bound_of_continuous η.contDiff.continuous
  have hφ₀_top : MemLp (W1pAniso.value φ₀.toW1pAniso) ∞ (volume.restrict (B : Set _)) := by
    refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (max K_η 0) ?_
    filter_upwards [W1p0Aniso.value_ofTestFunction_ae (p := p) η] with x hx
    rw [← W1p0Aniso.value_def, hx, Real.norm_eq_abs]; exact (hK_η x).trans (le_max_left _ _)
  let mb : W1p0Aniso B p := ⟨W1pAniso.mulBounded w₀ φ₀.toW1pAniso,
    W1pAniso.mulBounded_mem_w1p0AnisoSubmodule hw₀_top hφ₀_top φ₀.mem_w1p0AnisoSubmodule⟩
  let w_aniso : W1p0Aniso B p := mb + Φ 0 • φ₀
  refine ⟨W1p0Aniso.toW1p0 Metric.isBounded_ball p₀ (fun j ↦ (hp_iso j).ge) w_aniso, ?_, ?_⟩
  · filter_upwards [W1p0Aniso.toW1p0_value_ae Metric.isBounded_ball p₀
        (fun j ↦ (hp_iso j).ge) w_aniso,
      Lp.coeFn_add (W1p0Aniso.value mb) (W1p0Aniso.value (Φ 0 • φ₀)),
      Lp.coeFn_smul (Φ 0) (W1p0Aniso.value φ₀), W1pAniso.value_mulBounded_ae hw₀_top hφ₀_top,
      W1pAniso.value_contDiffComp_ae hΦ₀ hL' (sub_self (Φ 0)) u,
      W1p0Aniso.value_ofTestFunction_ae (p := p) η] with x h1 hadd hsm hmul hcomp hηx
    rw [h1, W1p0Aniso.value_add, hadd, Pi.add_apply, W1p0Aniso.value_smul, hsm, Pi.smul_apply,
      smul_eq_mul, W1p0Aniso.value_def, hmul, hcomp, ← W1p0Aniso.value_def, hηx]
    dsimp only [Φ₀]; ring
  · intro j
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    filter_upwards [W1p0Aniso.toW1p0_partialDeriv_ae Metric.isBounded_ball p₀
        (fun i ↦ (hp_iso i).ge) w_aniso j,
      Lp.coeFn_add (W1p0Aniso.partialDerivLp mb j) (W1p0Aniso.partialDerivLp (Φ 0 • φ₀) j),
      Lp.coeFn_smul (Φ 0) (W1p0Aniso.partialDerivLp φ₀ j),
      W1pAniso.partialDerivLp_mulBounded_ae hw₀_top hφ₀_top j,
      W1pAniso.value_contDiffComp_ae hΦ₀ hL' (sub_self (Φ 0)) u,
      W1pAniso.partialDerivLp_contDiffComp_ae hΦ₀ hL' (sub_self (Φ 0)) Fact.out u j,
      W1p0Aniso.value_ofTestFunction_ae (p := p) η,
      W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) η j]
      with x h1 hadd hsm hmul hcv hcd hηv hηd
    rw [h1, W1p0Aniso.partialDerivLp_add, hadd, Pi.add_apply, W1p0Aniso.partialDerivLp_smul, hsm,
      Pi.smul_apply, smul_eq_mul, W1p0Aniso.partialDerivLp_def, hmul, hcv, hcd,
      ((hΦ.differentiable one_ne_zero _).hasDerivAt.sub_const (Φ 0)).deriv,
      ← W1p0Aniso.value_def, ← W1p0Aniso.partialDerivLp_def, hηv, hηd, ← partialDerivTestFun_apply]
    dsimp only [Φ₀]; ring

private lemma laverage_grad_rpow_le {N : ℕ} {p₀ : ℝ} (hp₀_pos : 0 < p₀)
    {y : EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (A B : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (hG : ∀ j : Fin N, ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), (G x) j = A j x + B j x) :
    (⨍⁻ x in Metric.ball y ρ, ‖G x‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) ≤
      ENNReal.ofReal (2 * √(N : ℝ)) * (⨍⁻ x in Metric.ball y ρ,
        ENNReal.ofReal (∑ j : Fin N, (|A j x| ^ p₀ + |B j x| ^ p₀)) ∂volume) ^ (1 / p₀) := by
  have hpt : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ), ‖G x‖ₑ ^ p₀ ≤
      ENNReal.ofReal ((N : ℝ) ^ (p₀ / 2) * 2 ^ p₀) *
        ENNReal.ofReal (∑ j : Fin N, (|A j x| ^ p₀ + |B j x| ^ p₀)) := by
    filter_upwards [ae_all_iff.mpr hG] with x hx
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((euclidean_norm_rpow_le_sum hp₀_pos (G x)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hx j]
    exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp₀_pos.le).trans
      (TauCeti.PDE.rpow_add_le_two_rpow hp₀_pos.le (abs_nonneg _) (abs_nonneg _))
  have havg_le : ⨍⁻ x in Metric.ball y ρ, ‖G x‖ₑ ^ p₀ ∂volume ≤
      ENNReal.ofReal ((N : ℝ) ^ (p₀ / 2) * 2 ^ p₀) *
        ⨍⁻ x in Metric.ball y ρ,
          ENNReal.ofReal (∑ j : Fin N, (|A j x| ^ p₀ + |B j x| ^ p₀)) ∂volume := by
    rw [setLAverage_eq, setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      mul_left_comm]
    exact mul_le_mul' le_rfl (by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact lintegral_mono_ae hpt)
  have hrp := ENNReal.rpow_le_rpow havg_le (by positivity : 0 ≤ 1 / p₀)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg N),
    ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp₀_pos.ne', Real.rpow_one,
    show p₀ / 2 * (1 / p₀) = 1 / 2 by field_simp [hp₀_pos.ne'], ← Real.sqrt_eq_rpow,
    mul_comm (√(N : ℝ)) (2 : ℝ)] at hrp

/-- Scale-invariant Sobolev constant on Euclidean balls for `isoSobolev_ball_mul_comp`. -/
def isoSobConst (N : ℕ) (p₀ q : ℝ) : ℝ :=
  let δ := p₀⁻¹ - q⁻¹
  (N : ℝ)⁻¹ * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) * (2 * √(N : ℝ))

/-- Nonnegativity of `isoSobConst` in the subcritical regime `p₀⁻¹ - q⁻¹ < N⁻¹`. -/
theorem isoSobConst_nonneg {N : ℕ} [NeZero N] {p₀ q : ℝ} (hp₀ : 0 < p₀) (hpq : p₀ ≤ q)
    (hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹) : 0 ≤ isoSobConst N p₀ q := by
  have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le (n := N))
  have : 0 ≤ p₀⁻¹ - q⁻¹ := sub_nonneg.mpr (inv_anti₀ hp₀ hpq)
  have : 0 < 1 - (p₀⁻¹ - q⁻¹) := by linarith
  have : 0 < (N : ℝ)⁻¹ - (p₀⁻¹ - q⁻¹) := sub_pos.mpr hδn
  dsimp only [isoSobConst]; positivity

/-- Positivity of `isoSobConst` in the subcritical regime `p₀⁻¹ - q⁻¹ < N⁻¹`. -/
theorem isoSobConst_pos {N : ℕ} [NeZero N] {p₀ q : ℝ} (hp₀ : 0 < p₀) (hpq : p₀ ≤ q)
    (hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹) : 0 < isoSobConst N p₀ q := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le (n := N))
  have : 0 ≤ p₀⁻¹ - q⁻¹ := sub_nonneg.mpr (inv_anti₀ hp₀ hpq)
  have : 0 < 1 - (p₀⁻¹ - q⁻¹) := by linarith
  have : 0 < (N : ℝ)⁻¹ - (p₀⁻¹ - q⁻¹) := sub_pos.mpr hδn
  dsimp only [isoSobConst]; positivity

private lemma isoSobolev_ball_vol_fac {N : ℕ} (p₀ q : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) {ρ : ℝ} (hρ : 0 < ρ) :
    let δ : ℝ := p₀⁻¹ - q⁻¹
    let vol1 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
    let C₀ : ℝ := (N : ℝ)⁻¹ * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
    volume (Metric.ball y ρ) ^ (-q⁻¹) *
      ENNReal.ofReal ((N : ℝ)⁻¹ * vol1 ^ (-δ) * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) *
        ρ ^ (1 - (N : ℝ) * δ)) * volume (Metric.ball y ρ) ^ p₀⁻¹ =
      ENNReal.ofReal (C₀ * ρ) := by
  intro δ vol1 C₀
  have hB0 : volume (Metric.ball y ρ) ≠ 0 := (Metric.measure_ball_pos volume y hρ).ne'
  have hBtop : volume (Metric.ball y ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hB_eq : volume (Metric.ball y ρ) = ENNReal.ofReal (ρ ^ N * vol1) := by
    have hm : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) = ENNReal.ofReal vol1 :=
      (ofReal_measureReal
        (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1)).ne).symm
    rw [TauCeti.PDE.volume_ball_eq_ofReal_pow y hρ, hm,
      ← ENNReal.ofReal_mul (pow_nonneg hρ.le N)]
  have hpow_vol : volume (Metric.ball y ρ) ^ (-q⁻¹) * volume (Metric.ball y ρ) ^ p₀⁻¹ =
      volume (Metric.ball y ρ) ^ δ := by
    rw [← ENNReal.rpow_add _ _ hB0 hBtop]; congr 1; dsimp only [δ]; ring
  rw [mul_right_comm, hpow_vol, hB_eq, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (pow_nonneg hρ.le N) hvol1_pos.le, ← Real.rpow_natCast ρ N,
    ← Real.rpow_mul hρ.le]
  have h1 : vol1 ^ (-δ) * vol1 ^ δ = 1 := by
    rw [← Real.rpow_add hvol1_pos, neg_add_cancel, Real.rpow_zero]
  have h2 : ρ ^ (1 - (N : ℝ) * δ) * ρ ^ ((N : ℝ) * δ) = ρ := by
    rw [← Real.rpow_add hρ, sub_add_cancel, Real.rpow_one]
  calc _ = C₀ * (vol1 ^ (-δ) * vol1 ^ δ) * (ρ ^ (1 - (N : ℝ) * δ) * ρ ^ ((N : ℝ) * δ)) := by
        dsimp only [C₀]; ring
    _ = C₀ * ρ := by rw [h1, h2, mul_one]

/-- Scale-invariant ball Sobolev inequality for smooth cutoff products `η * Φ(u)` in
`W_0^{1, p₀}(B(y, ρ))`. -/
theorem isoSobolev_ball_mul_comp {N : ℕ} [NeZero N] {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {q : ℝ} (hpq : p₀ ≤ q) (hδn : p₀⁻¹ - q⁻¹ < (N : ℝ)⁻¹)
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (hp_iso : ∀ j, p j = p₀)
    {y : EuclideanSpace ℝ (Fin N)} {ρ : ℝ} (hρ : 0 < ρ)
    {u : W1pAniso ⟨Metric.ball y ρ, Metric.isOpen_ball⟩ p} {M : ℝ}
    (hu_bounds : ∀ᵐ x ∂volume.restrict (Metric.ball y ρ),
      0 ≤ W1pAniso.value u x ∧ W1pAniso.value u x ≤ M)
    (η : 𝓓(⟨Metric.ball y ρ, Metric.isOpen_ball⟩, ℝ))
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ t, |deriv Φ t| ≤ L) :
    (⨍⁻ x in Metric.ball y ρ, ‖η x * Φ (W1pAniso.value u x)‖ₑ ^ q ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal (isoSobConst N p₀ q * ρ) *
        (⨍⁻ x in Metric.ball y ρ,
          ENNReal.ofReal (∑ j : Fin N,
            (|η x * deriv Φ (W1pAniso.value u x) * W1pAniso.partialDerivLp Fact.out u j x| ^ p₀ +
             |Φ (W1pAniso.value u x) * partialDerivTestFun η j x| ^ p₀)) ∂volume) ^ (1 / p₀) := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans_le hp₀
  have hq_pos : 0 < q := hp₀_pos.trans_le hpq
  have _ := aniso_fact_one_le hp₀
  have _ : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos N⟩ 1,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, NeZero.pos N⟩) h⟩⟩
  obtain ⟨w_iso, hw_val, hw_grad⟩ := exists_isoW1p0_mul_contDiffComp hp_iso hu_bounds η hΦ hL0 hL
  set qNN : ℝ≥0 := ⟨q, hq_pos.le⟩
  have hq_coe : (qNN : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal_eq_coe_nnreal hq_pos.le]; rfl
  set δ : ℝ := p₀⁻¹ - q⁻¹
  have hδ_eq : (ENNReal.ofReal p₀).toReal⁻¹ - (qNN : ℝ)⁻¹ = δ := by
    rw [ENNReal.toReal_ofReal hp₀_pos.le]; rfl
  have hsob := TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
    (mu := volume) (Omega := ⟨Metric.ball y ρ, Metric.isOpen_ball⟩) (p := ENNReal.ofReal p₀)
    ENNReal.ofReal_ne_top hρ rfl ((ENNReal.ofReal_le_ofReal hpq).trans_eq hq_coe.symm)
    hδ_eq (by rwa [finrank_euclideanSpace_fin]) w_iso.2
  rw [finrank_euclideanSpace_fin, hq_coe] at hsob
  have hB0 : volume (Metric.ball y ρ) ≠ 0 := (Metric.measure_ball_pos volume y hρ).ne'
  have hBtop : volume (Metric.ball y ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have havgL : (⨍⁻ x in Metric.ball y ρ, ‖η x * Φ (W1pAniso.value u x)‖ₑ ^ q ∂volume) ^ (1 / q) =
      volume (Metric.ball y ρ) ^ (-q⁻¹) *
        eLpNorm (W1p.value w_iso.1 : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal q) (volume.restrict (Metric.ball y ρ)) := by
    have hlhs_fac (I : ℝ≥0∞) : (I / volume (Metric.ball y ρ)) ^ (1 / q) =
        volume (Metric.ball y ρ) ^ (-q⁻¹) * I ^ (1 / q) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, show (-1 : ℝ) * (1 / q) = -q⁻¹ by ring]
    have hlin : ∫⁻ x in Metric.ball y ρ, ‖W1p.value w_iso.1 x‖ₑ ^ q ∂volume =
        ∫⁻ x in Metric.ball y ρ, ‖η x * Φ (W1pAniso.value u x)‖ₑ ^ q ∂volume :=
      lintegral_congr_ae (hw_val.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [setLAverage_eq, hlhs_fac, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (μ := volume.restrict (Metric.ball y ρ))
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable (W1p.value w_iso.1)), ENNReal.toReal_ofReal hq_pos.le, hlin]
  have havgR : ‖W1p.gradient w_iso.1‖ₑ =
      volume (Metric.ball y ρ) ^ p₀⁻¹ *
        (⨍⁻ x in Metric.ball y ρ, ‖W1p.gradient w_iso.1 x‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) := by
    have hrhs_fac (I : ℝ≥0∞) :
        volume (Metric.ball y ρ) ^ p₀⁻¹ * (I / volume (Metric.ball y ρ)) ^ (1 / p₀) =
          I ^ (1 / p₀) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, show (-1 : ℝ) * (1 / p₀) = -p₀⁻¹ by ring,
        ← mul_assoc, ← ENNReal.rpow_add _ _ hB0 hBtop, add_neg_cancel, ENNReal.rpow_zero, one_mul]
    rw [Lp.eNorm_def]
    change eLpNorm (W1p.gradient w_iso.1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal p₀) (volume.restrict (Metric.ball y ρ)) = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume.restrict (Metric.ball y ρ))
        (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable (W1p.gradient w_iso.1)), ENNReal.toReal_ofReal hp₀_pos.le,
      setLAverage_eq, hrhs_fac]
  let C₀ : ℝ := (N : ℝ)⁻¹ * ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
  have hC₀_nn : 0 ≤ C₀ := by
    have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le (n := N))
    have : 0 ≤ δ := sub_nonneg.mpr (inv_anti₀ hp₀_pos hpq)
    have : 0 < 1 - δ := by linarith
    have : 0 < (N : ℝ)⁻¹ - δ := sub_pos.mpr hδn
    dsimp only [C₀]; positivity
  have hvol_fac := isoSobolev_ball_vol_fac p₀ q y hρ
  have hgrad_pt := laverage_grad_rpow_le hp₀_pos (W1p.gradient w_iso.1)
    (fun j x ↦ η x * deriv Φ (W1pAniso.value u x) * W1pAniso.partialDerivLp Fact.out u j x)
    (fun j x ↦ Φ (W1pAniso.value u x) * partialDerivTestFun η j x) hw_grad
  have hmul4 (a b c d : ℝ≥0∞) : a * (b * (c * d)) = (a * b * c) * d := by ring
  have hstep1 := havgL.trans_le (mul_le_mul' le_rfl hsob)
  have hstep2 : volume (Metric.ball y ρ) ^ (-q⁻¹) *
      (ENNReal.ofReal ((N : ℝ)⁻¹ *
          (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ^ (-δ) *
          ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ) * ρ ^ (1 - (N : ℝ) * δ)) *
        ‖W1p.gradient w_iso.1‖ₑ) =
      ENNReal.ofReal (C₀ * ρ) *
        (⨍⁻ x in Metric.ball y ρ, ‖W1p.gradient w_iso.1 x‖ₑ ^ p₀ ∂volume) ^ (1 / p₀) := by
    rw [havgR, hmul4]; exact congrArg₂ (· * ·) hvol_fac rfl
  have hstep3 := (hstep1.trans_eq hstep2).trans (mul_le_mul' le_rfl hgrad_pt)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC₀_nn hρ.le),
    show C₀ * ρ * (2 * √(N : ℝ)) = isoSobConst N p₀ q * ρ by dsimp only [C₀, isoSobConst, δ]; ring]
    at hstep3

/-- Ball-to-ball John–Nirenberg BMO crossover product bound: local mean-oscillation bounds on
subballs of `B(y, 3 r)` of radius `s ≤ r / 2` yield a uniform `exp(σ f) * exp(-σ f)` average
product bound on `B(y, 2 r)` for sufficiently small `|σ|`. -/
theorem bmo_crossover_ball_of_ball_subset {N : ℕ} [NeZero N] :
    ∃ A_JN : ℝ, 0 < A_JN ∧ ∃ C_JN : ℝ, 0 < C_JN ∧
      ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ} {y : EuclideanSpace ℝ (Fin N)} {r : ℝ}
        {M : ℝ≥0} {σ : ℝ}, 0 < r → IntegrableOn f (Metric.ball y (3 * r)) volume →
        (∀ z s, Metric.ball z s ⊆ Metric.ball y (3 * r) → s ≤ r / 2 →
          ⨍⁻ x in Metric.ball z s,
            ‖f x - ⨍ t in Metric.ball z s, f t ∂volume‖ₑ ∂volume ≤ M) →
        |σ| * (M : ℝ) ≤ A_JN →
        (⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (σ * f x)) ∂volume) *
          (⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (-(σ * f x))) ∂volume) ≤
          ENNReal.ofReal C_JN := by
  obtain ⟨A_JN, hA_JN, C_loc, hJN⟩ :=
    TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := Fin N)
  set K_ch : ℕ := 24 * N
  set C_chain : ℝ := (K_ch : ℝ) * (2 : ℝ) ^ (N + 1)
  set N_grid : ℝ := ((2 * (16 * N) + 1 : ℕ) : ℝ) ^ N
  set C_JN : ℝ := N_grid ^ 2 * ((C_loc : ℝ) + 1) ^ 2 * Real.exp (2 * C_chain * A_JN)
  refine ⟨A_JN, hA_JN, C_JN, by dsimp only [C_JN]; positivity, ?_⟩
  intro f y r M σ hr hf_int hBMO hσM
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.one_le (n := N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsN_ge1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr hN1
  have hsN_le_N : √(N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hN_pos.le)
  set ρ : ℝ := r / (4 * √(N : ℝ))
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le : ρ ≤ r / 4 := div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith)
  set R_loc : ℝ := 2 * √(N : ℝ) * ρ
  have hR_loc_eq : R_loc = r / 2 := by dsimp only [R_loc, ρ]; field_simp [hsN_pos.ne']; ring
  have hrad_div : R_loc / (2 * √(Fintype.card (Fin N) : ℝ)) = ρ := by
    rw [Fintype.card_fin]; dsimp only [R_loc]; field_simp [hsN_pos.ne']
  have hball_safe (z : EuclideanSpace ℝ (Fin N)) (hz : dist z y < (5 / 2) * r) :
      Metric.ball z R_loc ⊆ Metric.ball y (3 * r) :=
    (TauCeti.ball_subset_ball_iff (by rw [hR_loc_eq]; positivity)).mpr (by rw [hR_loc_eq]; linarith)
  have hstep_avg (z₁ z₂ : EuclideanSpace ℝ (Fin N)) (hz₁ : dist z₁ y < (5 / 2) * r)
      (hz₂ : dist z₂ y < (5 / 2) * r) (hd12 : dist z₂ z₁ ≤ ρ / 2) :
      |⨍ x in Metric.ball z₁ ρ, f x ∂volume - ⨍ x in Metric.ball z₂ ρ, f x ∂volume| ≤
        (2 : ℝ) ^ (N + 1) * (M : ℝ) := by
    have hs1 : Metric.ball z₁ (ρ / 2) ⊆ Metric.ball z₁ ρ := Metric.ball_subset_ball (by linarith)
    have hs2 : Metric.ball z₁ (ρ / 2) ⊆ Metric.ball z₂ ρ := fun x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢; linarith [dist_triangle x z₁ z₂, dist_comm z₁ z₂]
    have hρ_R : ρ ≤ R_loc := by
      dsimp only [R_loc]; exact le_mul_of_one_le_left hρ_pos.le (by nlinarith)
    have ht1 := (Metric.ball_subset_ball hρ_R).trans (hball_safe z₁ hz₁)
    have ht2 := (Metric.ball_subset_ball hρ_R).trans (hball_safe z₂ hz₂)
    have hasm := hf_int.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (hs1.trans ht1) le_rfl)
    have hs0 : volume (Metric.ball z₁ (ρ / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume z₁ (by positivity)).ne'
    have hvol (w : EuclideanSpace ℝ (Fin N)) :
        volume (Metric.ball w ρ) / volume (Metric.ball z₁ (ρ / 2)) =
          ENNReal.ofReal ((2 : ℝ) ^ N) := by
      rw [TauCeti.PDE.volume_ball_eq_ofReal_pow w hρ_pos,
        TauCeti.PDE.volume_ball_eq_ofReal_pow z₁ (half_pos hρ_pos),
        ENNReal.mul_div_mul_right _ _ (Metric.measure_ball_pos volume 0 one_pos).ne'
          measure_ball_lt_top.ne, ← ENNReal.ofReal_div_of_pos (pow_pos (half_pos hρ_pos) N)]
      congr 1; rw [← div_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ hρ_pos.ne']
    have hle {w : EuclideanSpace ℝ (Fin N)} (hw : Metric.ball w ρ ⊆ Metric.ball y (3 * r))
        (hsw : Metric.ball z₁ (ρ / 2) ⊆ Metric.ball w ρ) :
        |⨍ x in Metric.ball z₁ (ρ / 2), f x ∂volume - ⨍ x in Metric.ball w ρ, f x ∂volume| ≤
          (2 : ℝ) ^ N * (M : ℝ) := by
      have he := TauCeti.enorm_setAverage_sub_le_of_subset hsw hs0 measure_ball_lt_top.ne hasm
        (⨍ x in Metric.ball w ρ, f x ∂volume)
      rw [hvol w] at he
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      exact he.trans (mul_le_mul' le_rfl (hBMO w ρ hw (by linarith [hρ_le])))
    have htri := abs_sub_le (⨍ x in Metric.ball z₁ ρ, f x ∂volume)
      (⨍ x in Metric.ball z₁ (ρ / 2), f x ∂volume) (⨍ x in Metric.ball z₂ ρ, f x ∂volume)
    have h1 := hle ht1 hs1; rw [abs_sub_comm] at h1
    exact (htri.trans (add_le_add h1 (hle ht2 hs2))).trans_eq (by rw [pow_succ]; ring)
  have hchain (z : EuclideanSpace ℝ (Fin N)) (hz : dist z y < 2 * r + ρ) :
      |⨍ x in Metric.ball z ρ, f x ∂volume - ⨍ x in Metric.ball y ρ, f x ∂volume| ≤
        C_chain * (M : ℝ) := by
    let γ : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ y + ((k : ℝ) / (K_ch : ℝ)) • (z - y)
    have hK_pos : (0 : ℝ) < (K_ch : ℝ) := by dsimp only [K_ch]; push_cast; positivity
    have hγ_dist (k : ℕ) (hk : k ≤ K_ch) : dist (γ k) y < (5 / 2) * r := by
      rw [dist_eq_norm, show γ k - y = ((k : ℝ) / (K_ch : ℝ)) • (z - y) by simp [γ], norm_smul,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have hk1 : (k : ℝ) / (K_ch : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hk)
      nlinarith [dist_nonneg (x := z) (y := y)]
    have hind : ∀ k ≤ K_ch, |⨍ x in Metric.ball (γ k) ρ, f x ∂volume -
        ⨍ x in Metric.ball y ρ, f x ∂volume| ≤ (k : ℝ) * ((2 : ℝ) ^ (N + 1) * (M : ℝ)) := by
      intro k; induction k with
      | zero => intro _; simp [γ]
      | succ k ih =>
        intro hk; have hk_le : k ≤ K_ch := Nat.le_of_succ_le hk
        have hdk : dist (γ (k + 1)) (γ k) ≤ ρ / 2 := by
          have hsub : γ (k + 1) - γ k = ((1 : ℝ) / (K_ch : ℝ)) • (z - y) := by
            dsimp only [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
          calc _ ≤ (1 / (K_ch : ℝ)) * (3 * r) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = r / (8 * (N : ℝ)) := by dsimp only [K_ch]; push_cast; field_simp [hN_pos.ne']; ring
            _ ≤ r / (8 * √(N : ℝ)) := div_le_div_of_nonneg_left hr.le (by positivity) (by nlinarith)
            _ = ρ / 2 := by dsimp only [ρ]; ring
        have hstep := hstep_avg (γ (k + 1)) (γ k) (hγ_dist (k + 1) hk) (hγ_dist k hk_le)
          (by rw [dist_comm]; exact hdk)
        have htri := abs_sub_le (⨍ x in Metric.ball (γ (k + 1)) ρ, f x ∂volume)
          (⨍ x in Metric.ball (γ k) ρ, f x ∂volume) (⨍ x in Metric.ball y ρ, f x ∂volume)
        exact (htri.trans (add_le_add hstep (ih hk_le))).trans_eq (by push_cast; ring)
    have hγK : γ K_ch = z := by
      dsimp only [γ]; rw [div_self hK_pos.ne', one_smul, add_sub_cancel]
    simpa [hγK, C_chain, mul_assoc] using hind K_ch le_rfl
  set h : ℝ := ρ / √(N : ℝ)
  have hh_pos : 0 < h := div_pos hρ_pos hsN_pos
  set B_int : ℤ := 16 * (N : ℤ)
  let I_grid : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-B_int) B_int
  let gridPt : (Fin N → ℤ) → EuclideanSpace ℝ (Fin N) := fun g ↦
    y + WithLp.toLp 2 (fun i : Fin N ↦ (g i : ℝ) * h)
  let S_grid : Finset (Fin N → ℤ) := I_grid.filter fun g ↦ dist (gridPt g) y < 2 * r + ρ
  have hcover : Metric.ball y (2 * r) ⊆ ⋃ g ∈ S_grid, Metric.ball (gridPt g) ρ := fun x hx ↦ by
    rw [Metric.mem_ball] at hx
    let g : Fin N → ℤ := fun i ↦ ⌊((x - y) i) / h⌋
    have hg_dist : dist x (gridPt g) < ρ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hterm (i : Fin N) : ‖(x - gridPt g) i‖ ^ 2 < h ^ 2 := by
        rw [show (x - gridPt g) i = (x - y) i - (g i : ℝ) * h by simp [gridPt]; ring,
          Real.norm_eq_abs]
        have hlo : 0 ≤ (x - y) i - (g i : ℝ) * h := by
          have := (le_div_iff₀ hh_pos).mp (Int.floor_le (((x - y) i) / h)); linarith
        have hhi : (x - y) i - (g i : ℝ) * h < h := by
          have := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (((x - y) i) / h)); linarith
        rw [abs_of_nonneg hlo]; nlinarith
      have hsum_lt : ∑ i : Fin N, ‖(x - gridPt g) i‖ ^ 2 < ρ ^ 2 :=
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i).trans_eq
          (by simp [h, div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne'])
      exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt).trans_eq
        (Real.sqrt_sq hρ_pos.le)
    have hg_mem_I : g ∈ I_grid := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by
      have h1 : |(x - y) i| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
      have hci : |(x - y) i| ≤ 2 * r := h1.trans (by rw [← dist_eq_norm]; exact hx.le)
      have hdiv_le : |(x - y) i / h| ≤ 8 * (N : ℝ) := by
        rw [abs_div, abs_of_pos hh_pos]
        exact (div_le_div_of_nonneg_right hci hh_pos.le).trans_eq (by
          dsimp only [h, ρ]; field_simp [hN_pos.ne', hsN_pos.ne']
          rw [Real.sq_sqrt hN_pos.le]; ring)
      have hB_cast : (B_int : ℝ) = 16 * (N : ℝ) := by dsimp only [B_int]; push_cast; ring
      exact ⟨Int.le_floor.mpr (by rw [Int.cast_neg, hB_cast]; linarith [(abs_le.mp hdiv_le).1]),
        Int.floor_le_iff.mpr (by rw [hB_cast]; linarith [(abs_le.mp hdiv_le).2])⟩)
    exact mem_iUnion₂.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_mem_I,
      by linarith [dist_triangle (gridPt g) x y, dist_comm (gridPt g) x]⟩, hg_dist⟩
  have hcard_le : (S_grid.card : ℝ≥0∞) ≤ ENNReal.ofReal N_grid := by
    have h2 : I_grid.card = (2 * (16 * N) + 1) ^ N := by
      rw [Fintype.card_piFinset, show (Finset.Icc (-B_int) B_int).card = 2 * (16 * N) + 1 by
        rw [Int.card_Icc, show B_int + 1 - -B_int = ((2 * (16 * N) + 1 : ℕ) : ℤ) by
          dsimp only [B_int]; push_cast; ring, Int.toNat_natCast]]; simp
    rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
    exact (Nat.cast_le.mpr (Finset.card_filter_le I_grid _)).trans_eq
      (by rw [h2]; dsimp only [N_grid]; push_cast; rfl)
  have hvol_small (g : Fin N → ℤ) :
      volume (Metric.ball (gridPt g) ρ) ≤ volume (Metric.ball y (2 * r)) := by
    rw [TauCeti.PDE.volume_ball_eq_ofReal_pow (gridPt g) hρ_pos,
      TauCeti.PDE.volume_ball_eq_ofReal_pow y (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ_pos.le (by linarith) N)) le_rfl
  set a_y : ℝ := ⨍ x in Metric.ball y ρ, f x ∂volume
  have htau (τ : ℝ) (hτ : |τ| = |σ|) :
      ⨍⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (τ * f x)) ∂volume ≤
        ENNReal.ofReal (N_grid * ((C_loc : ℝ) + 1) * Real.exp (C_chain * A_JN) *
          Real.exp (τ * a_y)) := by
    have hball_tau : ∀ g ∈ S_grid,
        ∫⁻ x in Metric.ball (gridPt g) ρ, ENNReal.ofReal (Real.exp (τ * f x)) ∂volume ≤
          ENNReal.ofReal (((C_loc : ℝ) + 1) * Real.exp (C_chain * A_JN) *
            Real.exp (τ * a_y)) * volume (Metric.ball y (2 * r)) := fun g hg ↦ by
      have hg_dist : dist (gridPt g) y < 2 * r + ρ := (Finset.mem_filter.mp hg).2
      have hsafe := hball_safe (gridPt g) (by linarith)
      have hjn_g := hJN (μ := volume) (hf_int.mono_set hsafe)
        (fun z s hzs ↦ hBMO z s (hzs.trans hsafe) (by
          rcases le_or_gt s 0 with hs | hs
          · linarith
          · linarith [(TauCeti.ball_subset_ball_iff hs).mp hzs,
              dist_nonneg (x := z) (y := gridPt g), hR_loc_eq])) hσM
      rw [hrad_div] at hjn_g
      set a_g : ℝ := ⨍ x in Metric.ball (gridPt g) ρ, f x ∂volume
      have hch_g := hchain (gridPt g) hg_dist
      have hshift : ∫⁻ x in Metric.ball (gridPt g) ρ, ENNReal.ofReal (Real.exp (τ * f x)) ∂volume ≤
          ENNReal.ofReal (Real.exp (τ * a_y + C_chain * A_JN)) *
            ∫⁻ x in Metric.ball (gridPt g) ρ,
              ENNReal.ofReal (Real.exp (|σ| * ‖f x - a_g‖)) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have h1 : τ * (a_g - a_y) ≤ |σ| * (C_chain * (M : ℝ)) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, hτ]; exact mul_le_mul_of_nonneg_left hch_g (abs_nonneg _)
        have h2 : |σ| * (C_chain * (M : ℝ)) ≤ C_chain * A_JN := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hσM (by dsimp only [C_chain]; positivity)
        have h3 : τ * (f x - a_g) ≤ |σ| * ‖f x - a_g‖ := by
          rw [Real.norm_eq_abs, ← hτ, ← abs_mul]; exact le_abs_self _
        linarith [show τ * f x = τ * a_y + τ * (a_g - a_y) + τ * (f x - a_g) by ring]
      calc _ ≤ ENNReal.ofReal (Real.exp (τ * a_y + C_chain * A_JN)) *
              ((C_loc : ℝ≥0∞) * volume (Metric.ball (gridPt g) ρ)) :=
            hshift.trans (mul_le_mul' le_rfl hjn_g)
        _ ≤ ENNReal.ofReal (Real.exp (τ * a_y + C_chain * A_JN)) *
              (ENNReal.ofReal ((C_loc : ℝ) + 1) * volume (Metric.ball y (2 * r))) :=
            mul_le_mul' le_rfl (mul_le_mul' (by
              rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith))
              (hvol_small g))
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_add]; congr 2; ring
    have hsum_le : ∫⁻ x in Metric.ball y (2 * r), ENNReal.ofReal (Real.exp (τ * f x)) ∂volume ≤
        ENNReal.ofReal (N_grid * ((C_loc : ℝ) + 1) * Real.exp (C_chain * A_JN) *
          Real.exp (τ * a_y)) * volume (Metric.ball y (2 * r)) := by
      have hN_nn : 0 ≤ N_grid := by dsimp only [N_grid]; positivity
      calc _ ≤ ∫⁻ x in ⋃ g ∈ S_grid, Metric.ball (gridPt g) ρ,
              ENNReal.ofReal (Real.exp (τ * f x)) ∂volume := lintegral_mono_set hcover
        _ ≤ ∑ g ∈ S_grid, ∫⁻ x in Metric.ball (gridPt g) ρ,
              ENNReal.ofReal (Real.exp (τ * f x)) ∂volume := by
            refine Finset.induction_on S_grid (by simp) fun g s hgs ih ↦ ?_
            rw [Finset.set_biUnion_insert, Finset.sum_insert hgs]
            exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
        _ ≤ ENNReal.ofReal N_grid * (ENNReal.ofReal (((C_loc : ℝ) + 1) * Real.exp (C_chain * A_JN) *
              Real.exp (τ * a_y)) * volume (Metric.ball y (2 * r))) :=
            ((Finset.sum_le_sum hball_tau).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
              (mul_le_mul' hcard_le le_rfl)
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hN_nn]; congr 2; ring
    rw [setLAverage_eq, ENNReal.div_le_iff (Metric.measure_ball_pos volume y (by positivity)).ne'
      measure_ball_lt_top.ne]
    exact hsum_le
  have hneg := htau (-σ) (abs_neg σ); simp only [neg_mul] at hneg
  refine (mul_le_mul' (htau σ rfl) hneg).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by dsimp only [N_grid]; positivity)]; congr 1
  have hexp : Real.exp (σ * a_y) * Real.exp (-(σ * a_y)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  dsimp only [C_JN]
  calc _ = N_grid ^ 2 * ((C_loc : ℝ) + 1) ^ 2 * (Real.exp (C_chain * A_JN) *
          Real.exp (C_chain * A_JN)) * (Real.exp (σ * a_y) * Real.exp (-(σ * a_y))) := by ring
    _ = N_grid ^ 2 * ((C_loc : ℝ) + 1) ^ 2 * Real.exp (2 * C_chain * A_JN) := by
        rw [hexp, mul_one, ← Real.exp_add,
          show C_chain * A_JN + C_chain * A_JN = 2 * C_chain * A_JN by ring]

end BallSobolevAndBMO

end AnisotropicSobolev

end
