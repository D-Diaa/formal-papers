module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMoser
public import PaperLib.Analysis.PDE.NeumannEvolution.L2Weak

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Time-Differentiated De Giorgi–Moser $L^\infty$ Estimates and Parabolic $L^p$ Bootstrap

This module connects the `L²`-initial-datum weak homogeneous Neumann parabolic solver in
`NeumannEvolution.L2Weak` with the De Giorgi–Moser `L^∞(Q_T)` theorem and the parabolic maximal
`L^p` regularity infrastructure in `NonlinearParabolicRegularity.NeumannMoser`, proved under
standard Lean axioms:

1. **Time-differentiated De Giorgi–Moser `L^∞(Q_T)` estimate**
   (`memLp_top_timeDeriv_of_linearNeumannParabolic`): deduces a damping-independent `L^∞(Q_T)`
   bound on `∂_t ρ` from `lsu_parabolicNeumann_moser_linfty`.
2. **Parabolic `L^p` / `W^{2,p}` bootstrap** (`exists_lp_regularity_of_linearNeumannParabolic`):
   upgrades any `IsLinearNeumannParabolicSolution` with `L^p` data to `L^p(0, T; W^{2,p}(Ω))` and
   `∂_t ρ ∈ L^p(Q_T)` with a uniform `L^p` bound.
3. **Non-vacuity and compatibility witnesses**
   (`exists_timeDiff_moser_nonstationary_witness_unitBall`,
   `not_isNeumannCompatibleW2p_coord_unitBall`): nonstationary spatially constant witness on the 1D
   unit ball and negative compatibility witness for `x ↦ x 0`.

## Main declarations

* `TauCeti.PDE.memLp_top_timeDeriv_of_linearNeumannParabolic`
* `TauCeti.PDE.exists_lp_regularity_of_linearNeumannParabolic`
* `TauCeti.PDE.exists_timeDiff_moser_nonstationary_witness_unitBall`
* `TauCeti.PDE.not_isNeumannCompatibleW2p_coord_unitBall`
-/

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

public section
noncomputable section
namespace TauCeti.PDE

open PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

private lemma isFiniteMeasure_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_of_volume_ne_top {E : Type*} [MeasureSpace E] {Ω : Set E}
    (hΩ : volume Ω ≠ ⊤) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.lt_top⟩

private lemma l2_inner_ae_eq_integral_mul {E : Type*} [MeasureSpace E] {Ω : Set E}
    (u v : Lp ℝ 2 (volume.restrict Ω)) {f : E → ℝ} (hf : (v : E → ℝ) =ᵐ[volume.restrict Ω] f) :
    ⟪u, v⟫_ℝ = ∫ x in Ω, (u : E → ℝ) x * f x := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.mono fun x hx ↦ by
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm])

/-! ### Part 1: Time-differentiated De Giorgi–Moser `L^∞(Q_T)` theorem -/

section TimeDiffMoserLinfty

private lemma memLp_two_cylinder_of_slice_ae {E : Type*} [MeasureSpace E] {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {T : ℝ} {w : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hw : MemLp w 2 (volume.restrict (Ioo 0 T))) {u_st : E × ℝ → ℝ}
    (hu_meas : AEMeasurable u_st ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))))
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (w t : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ u_st (x, t)) :
    MemLp u_st 2 ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) := by
  have := isFiniteMeasure_of_volume_ne_top hΩ_fin; have := isFiniteMeasure_Ioo_local 0 T
  refine (memLp_two_iff_integrable_sq_norm hu_meas.aestronglyMeasurable).mpr ?_
  have hsq_meas : AEStronglyMeasurable (fun z : E × ℝ ↦ ‖u_st z‖ ^ 2)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 T))) :=
    (hu_meas.aestronglyMeasurable.norm).pow 2
  refine ⟨hsq_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hsq_meas.eNorm]
  have hslice_eq : ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖‖u_st (x, t)‖ ^ 2‖ₑ =
      ∫⁻ t in Ioo 0 T, ENNReal.ofReal (‖w t‖ ^ 2) :=
    lintegral_congr_ae (hslice.mono fun t ht ↦ by
      dsimp only
      have h1 : ∫⁻ x in Ω, ‖‖u_st (x, t)‖ ^ 2‖ₑ =
          ∫⁻ x in Ω, ENNReal.ofReal (‖(w t : E → ℝ) x‖ ^ 2) :=
        lintegral_congr_ae (ht.mono fun x hx ↦ by
          dsimp only at hx
          change ‖‖u_st (x, t)‖ ^ 2‖ₑ = ENNReal.ofReal (‖(w t : E → ℝ) x‖ ^ 2)
          rw [← hx, Real.eNorm_eq_ofReal (sq_nonneg _)])
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w t))).mp (Lp.memLp (w t)))
        (.of_forall fun _ ↦ sq_nonneg _), Lp.integral_norm_sq_eq_norm_sq])
  rw [hslice_eq, ← ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw)
    (.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

private lemma gradient_mul_const_eq_smul_euclid {N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun y ↦ ψ y * c) x = c • gradient ψ x :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective <| by
    ext v
    have h1 : HasFDerivAt (fun y ↦ ψ y * c) (c • fderiv ℝ ψ x) x :=
      ((hψ.differentiable one_ne_zero x).hasFDerivAt.mul_const c).congr_fderiv
        (by ext w; simp [smul_eq_mul])
    rw [toDual_gradient, map_smul, toDual_gradient, h1.fderiv]

private lemma damped_grad_fubini {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    (wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T)))
    {φ : ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Ioo 0 T, ∫ x in ↑Ω,
      inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ y * φ t) x) =
      ∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω,
        inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient ψ x) :=
  integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [gradient_mul_const_eq_smul_euclid hψ (φ t) x, real_inner_smul_right]))

private lemma damped_time_fubini {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T : ℝ}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u_st : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu_int : Integrable u_st (parabolicCylinderMeasure ↑Ω T))
    (hw_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (w t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_st (x, t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ x * φ s) t =
      ∫ z, u_st z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T := by
  rw [integral_parabolicCylinderMeasure_mul hΩ_bdd hu_int hψ.continuous
    (hφ.continuous_deriv le_rfl)]
  refine integral_congr_ae (hw_slice.mono fun t ht ↦ ?_)
  dsimp only; rw [← integral_const_mul]
  exact integral_congr_ae (ht.mono fun x hx ↦ by
    have hd : deriv (fun s ↦ ψ x * φ s) t = ψ x * deriv φ t :=
      ((hφ.differentiable one_ne_zero t).hasDerivAt.const_mul (ψ x)).deriv
    dsimp only at hx ⊢; rw [hx, hd]; ring)

private lemma damped_rhs_fubini {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T : ℝ}
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {β u_st F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hβu_int : Integrable (fun z ↦ β z * u_st z) (parabolicCylinderMeasure ↑Ω T))
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    (hH_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (H t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ -β (x, t) * u_st (x, t) + F (x, t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * (ψ x * φ t) =
      -(∫ z, β z * u_st z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) +
        ∫ z, F z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T := by
  rw [integral_parabolicCylinderMeasure_mul hΩ_bdd hβu_int hψ.continuous hφ.continuous,
    integral_parabolicCylinderMeasure_mul hΩ_bdd hF_int hψ.continuous hφ.continuous]
  have houter : ∀ {G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      Integrable G (parabolicCylinderMeasure ↑Ω T) →
      IntegrableOn (fun t ↦ φ t * ∫ x in ↑Ω, G (x, t) * ψ x) (Ioo 0 T) volume := fun hG ↦ by
    have hprod := integrable_parabolicCylinder_test_mul hΩ_bdd hG hψ.continuous hφ.continuous
    rw [parabolicCylinderMeasure_def] at hprod
    exact hprod.integral_prod_right.congr (.of_forall fun t ↦ by
      dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring))
  have hslice_int : ∀ {G : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      Integrable G (parabolicCylinderMeasure ↑Ω T) →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        Integrable (fun x ↦ G (x, t) * ψ x) (volume.restrict ↑Ω) := fun hG ↦ by
    have hprod := integrable_parabolicCylinder_test_mul hΩ_bdd hG hψ.continuous
      (continuous_const (y := (1 : ℝ)))
    have hswap := (measurePreserving_swap_parabolicCylinderMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin N))) T).integrable_comp_of_integrable hprod
    exact hswap.prod_right_ae.mono fun t ht ↦
      ht.congr (.of_forall fun x ↦ by dsimp [Prod.swap]; rw [mul_one])
  rw [neg_add_eq_sub, ← integral_sub (houter hF_int) (houter hβu_int)]
  refine integral_congr_ae ?_
  filter_upwards [hH_slice, hslice_int hβu_int, hslice_int hF_int] with t hHt hβt hFt
  change (∫ x in ↑Ω, (H t : _ → ℝ) x * (ψ x * φ t)) =
    φ t * (∫ x in ↑Ω, F (x, t) * ψ x) - φ t * ∫ x in ↑Ω, β (x, t) * u_st (x, t) * ψ x
  rw [← mul_sub, ← integral_sub hFt hβt, ← integral_const_mul]
  exact integral_congr_ae (hHt.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; ring)

private lemma isWeakDampedNeumannSolution_of_spaceTime_id {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T κ : ℝ} (hT : 0 < T)
    {u₀_l2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {u₀_top : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu₀_ae : (u₀_top : _ → ℝ) =ᵐ[volume.restrict ↑Ω] u₀_l2)
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {wH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw_cont : ContinuousOn w (Icc 0 T))
    (hwH1_val : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), TauCeti.W1p.value (wH1 t) = w t)
    {H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hw_st : ∀ (ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContDiff ℝ 1 ψ →
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ψ (x, T) = 0) →
      -κ * (∫ t in Ioo 0 T, ∫ x in ↑Ω, (w t : _ → ℝ) x * deriv (fun s ↦ ψ (x, s)) t) -
        κ * (∫ x in ↑Ω, (u₀_l2 : _ → ℝ) x * ψ (x, 0)) +
        (∫ t in Ioo 0 T, ∫ x in ↑Ω,
          inner ℝ (TauCeti.W1p.gradient (wH1 t) x) (gradient (fun y ↦ ψ (y, t)) x)) =
        ∫ t in Ioo 0 T, ∫ x in ↑Ω, (H t : _ → ℝ) x * ψ (x, t))
    {u_st β F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {M_β : ℝ}
    (hu_meas : AEMeasurable u_st (parabolicCylinderMeasure ↑Ω T))
    (hw_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (w t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_st (x, t))
    (hβ_meas : AEStronglyMeasurable β (parabolicCylinderMeasure ↑Ω T))
    (hβ_bd : ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z ∧ β z ≤ M_β)
    (hF_int : Integrable F (parabolicCylinderMeasure ↑Ω T))
    (hH_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (H t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ -β (x, t) * u_st (x, t) + F (x, t)) :
    ∃ uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T)),
      IsWeakDampedNeumannSolution Ω T κ u₀_top β F u_st uLinftyL2 wH1 := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd T
  have hu_l2 : MemLp u_st 2 (parabolicCylinderMeasure ↑Ω T) := by
    rw [parabolicCylinderMeasure_def] at hu_meas ⊢
    exact memLp_two_cylinder_of_slice_ae hΩ_bdd.measure_lt_top.ne
      (hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self 2) hu_meas hw_slice
  have hw_top : MemLp w ⊤ (volume.restrict (Ioo (0 : ℝ) T)) :=
    hw_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self ⊤
  have hβu_int : Integrable (fun z ↦ β z * u_st z) (parabolicCylinderMeasure ↑Ω T) :=
    ((hu_l2.integrable one_le_two).norm.const_mul M_β).mono'
      (hβ_meas.mul hu_l2.aestronglyMeasurable) (hβ_bd.mono fun z hz ↦ by
        rw [norm_mul, Real.norm_of_nonneg hz.1]
        exact mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _))
  refine ⟨hw_top.toLp w, isWeakDampedNeumannSolution_iff.mpr
    ⟨hΩ_bdd, hT, hβ_bd.mono fun _ h ↦ h.1, hβu_int, hu_l2,
      by filter_upwards [hw_top.coeFn_toLp, hw_slice] with t h1 h2; rw [h1]; exact h2,
      by filter_upwards [hwH1_val, hw_slice] with t h1 h2; rw [h1]; exact h2,
      (Lp.memLp u₀_top).integrable le_top, hF_int, fun φ hφ hφT ψ hψ ↦ ?_⟩⟩
  have hst := hw_st (fun z ↦ ψ z.1 * φ z.2) ((hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd))
    fun x _ ↦ by simp [hφT]
  dsimp only at hst
  have hterm1 := damped_time_fubini hΩ_bdd (hu_l2.integrable one_le_two) hw_slice hφ hψ
  have hterm2 : ∫ x in ↑Ω, (u₀_l2 : _ → ℝ) x * (ψ x * φ 0) =
      φ 0 * ∫ x in ↑Ω, (u₀_top : _ → ℝ) x * ψ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hu₀_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  have hterm3 := damped_grad_fubini wH1 (φ := φ) hψ
  have hterm4 := damped_rhs_fubini hΩ_bdd hβu_int hF_int hH_slice hφ hψ
  rw [hterm1, hterm2, hterm3, hterm4] at hst
  linarith

/-- **Time-differentiated De Giorgi–Moser `L^∞(Q_T)` theorem**:
on any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T > 0`, `κ > 0`, and
`q > lsuMoserThreshold N`, there exists a constant `C_q > 0` independent of the nonnegative
bounded damping coefficient `β` and its upper bound `M_β` such that whenever `ρ` solves
`IsLinearNeumannParabolicSolution` with Neumann-compatible `ρ₀ ∈ W^{2,2}(Ω)`, forcing
`g(t) = g₀ + ∫₀ᵗ H(s) ds` where `H(t) = -β(·, t) u_st(·, t) + F(·, t)`, `u_st` represents `ρ'`,
and `u₀_top =ᵐ κ⁻¹ (Δ_w ρ₀ + g₀) ∈ L^∞(Ω)`, we have `u_st ∈ L^∞(Q_T)` with
`lpNorm u_st ⊤ Q_T ≤ C_q * (‖u₀_top‖ + ‖F‖)`, proved under standard Lean axioms. -/
theorem memLp_top_timeDeriv_of_linearNeumannParabolic {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ C_q : ℝ, 0 < C_q ∧
      ∀ (ρ₀ : TauCeti.Wkp volume Ω 2 2)
        (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (u₀_top : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (g H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (ρ : ℝ → TauCeti.W1p volume Ω 2)
        (ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (u_st β : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (M_β : ℝ)
        (F : Lp ℝ (ENNReal.ofReal q)
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
        IsNeumannCompatibleW2p Ω 2 ρ₀ →
        ((u₀_top : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
          ((κ⁻¹ • (wkpWeakLaplacian ρ₀ + g₀) :
            Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℝ)) →
        IsLinearNeumannParabolicSolution Ω T κ (TauCeti.Wkp.firstOrder 1 ρ₀) g ρ ρ' →
        AEMeasurable u_st (parabolicCylinderMeasure ↑Ω T) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (ρ' t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_st (x, t)) →
        AEStronglyMeasurable β (parabolicCylinderMeasure ↑Ω T) →
        (∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z ∧ β z ≤ M_β) →
        MemLp H 2 (volume.restrict (Ioo (0 : ℝ) T)) →
        (∀ t ∈ Icc 0 T, g t = g₀ + ∫ s in (0 : ℝ)..t, H s) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (H t : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
            fun x ↦ -β (x, t) * u_st (x, t) + (F : _ → ℝ) (x, t)) →
        MemLp u_st ⊤ (parabolicCylinderMeasure ↑Ω T) ∧
          lpNorm u_st ⊤ (parabolicCylinderMeasure ↑Ω T) ≤ C_q * (‖u₀_top‖ + ‖F‖) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    have hq1 : 1 ≤ q := by linarith [four_le_lsuMoserThreshold N]
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
  obtain ⟨C_q, hCq, hmoser⟩ := lsu_parabolicNeumann_moser_linfty hN hΩ hT hκ hq
  refine ⟨C_q, hCq, fun ρ₀ g₀ u₀_top g H ρ ρ' u_st β M_β F hcompat hu₀_ae hsol hu_meas
      hρ'_slice hβ_meas hβ_bd hH hg hH_slice ↦ ?_⟩
  let u₀_l2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    κ⁻¹ • (wkpWeakLaplacian ρ₀ + g₀)
  obtain ⟨w, wH1, hw_cont, _, hwH1_val, hw_int, hw_st⟩ :=
    exists_l2_weakNeumannParabolic hN hΩ hT hκ u₀_l2 hH
  obtain ⟨_, hρ'_eq_w⟩ := ae_eq_of_isLinearNeumannParabolicSolution_of_l2_weak hN hΩ hT hκ hcompat
    hH hg hsol hw_cont hwH1_val hw_int
  have hw_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (w t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_st (x, t) := by
    filter_upwards [hρ'_eq_w, hρ'_slice] with t ht1 ht2; rw [← ht1]; exact ht2
  obtain ⟨uLinftyL2, hwk⟩ := isWeakDampedNeumannSolution_of_spaceTime_id hΩ.isBounded hT hu₀_ae
    hw_cont hwH1_val hw_st hu_meas hw_slice hβ_meas hβ_bd ((Lp.memLp F).integrable h1_le_q)
    hH_slice
  obtain ⟨u_top, hu_ae, hu_bd⟩ := hmoser u₀_top β F u_st uLinftyL2 wH1 hwk
  refine ⟨(Lp.memLp u_top).ae_eq hu_ae, ?_⟩
  rw [lpNorm, eLpNorm_congr_ae hu_ae.symm, ← Lp.norm_def]; exact hu_bd

end TimeDiffMoserLinfty

/-! ### Part 2: Parabolic `L^p` / `W^{2,p}` bootstrap -/

section ParabolicLpBootstrap

private lemma exists_bochnerW1p_of_linearSol {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T κ : ℝ} (hT : 0 < T)
    {u₀ : TauCeti.W1p volume Ω 2} {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → TauCeti.W1p volume Ω 2} {u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h u u') :
    ∃ (U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set E))))
      (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
      bochnerW1pHasTraceZero U_tm (TauCeti.W1p.value u₀) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pValue U_tm t = TauCeti.W1p.value (u t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pDeriv U_tm t = u' t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = u t) := by
  have := isFiniteMeasure_Ioo_local 0 T
  let H := Lp ℝ 2 (volume.restrict (Ω : Set E))
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  rcases isLinearNeumannParabolicSolution_iff.mp hsol with ⟨hu_cont, hu0, hu'_mem, hu_ftc, _⟩
  have hval_cont : ContinuousOn (fun t ↦ TauCeti.W1p.value (u t)) (Icc 0 T) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hu_cont).congr fun t _ ↦ (TauCeti.W1p.valueL_apply (u t)).symm
  have hval_mem : MemLp (fun t ↦ TauCeti.W1p.value (u t)) 2 ν :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hu_mem : MemLp u 2 ν :=
    hu_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  let smulR : H →L[ℝ] (ℝ →L[ℝ] H) :=
    ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)
  let U_val : Lp H 2 ν := hval_mem.toLp (fun t ↦ TauCeti.W1p.value (u t))
  have hsmul_mem : MemLp (fun t ↦ smulR (u' t)) 2 ν := smulR.comp_memLp' hu'_mem
  let U_der : Lp (ℝ →L[ℝ] H) 2 ν := hsmul_mem.toLp (fun t ↦ smulR (u' t))
  have hwd_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value u₀ + ∫ s in (0 : ℝ)..t, u' s) u' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (TauCeti.W1p.value u₀)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hu'_mem.integrable one_le_two)))
      |>.congr_ae_deriv (.of_forall fun t ↦ zero_add (u' t))
  have hwd_f : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ TauCeti.W1p.value (u t)) (fun t ↦ smulR (u' t)) :=
    (TauCeti.hasWeakFDerivOn_iff.mpr fun r ↦ by
      have hr := (hwd_prim.smul_direction r).congr_ae_deriv (.of_forall fun _ ↦ rfl)
      rwa [smul_eq_mul, mul_one] at hr).congr_ae <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hu_ftc t (Ioo_subset_Icc_self ht)).symm
  have hwd_U : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp H 2 ν)) U_val) U_der :=
    (hwd_f.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv hsmul_mem.coeFn_toLp.symm
  let U_tm : BochnerW1p T 2 H := bochnerW1pMk U_val U_der hwd_U
  have hUtm_val : ∀ᵐ t ∂ν, bochnerW1pValue U_tm t = TauCeti.W1p.value (u t) := by
    rw [bochnerW1pValue_mk]; exact hval_mem.coeFn_toLp
  have hUtm_der : ∀ᵐ t ∂ν, bochnerW1pDeriv U_tm t = u' t := by
    rw [bochnerW1pDeriv_mk]
    filter_upwards [(ContinuousLinearMap.apply ℝ H (1 : ℝ)).coeFn_compLpL U_der,
      hsmul_mem.coeFn_toLp] with t h1 h2
    rw [h1, ContinuousLinearMap.apply_apply, h2]; simp [smulR]
  exact ⟨U_tm, hu_mem.toLp u, bochnerW1pHasTraceZero_iff.mpr
    ⟨hT, fun t ↦ TauCeti.W1p.value (u t), hval_cont, hUtm_val, congrArg TauCeti.W1p.value hu0⟩,
    hUtm_val, hUtm_der, hu_mem.coeFn_toLp⟩

private lemma slice_pde_of_linearNeumannParabolic {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T κ : ℝ}
    {u₀ : TauCeti.W1p volume Ω 2}
    {h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {ρ : ℝ → TauCeti.W1p volume Ω 2}
    {ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hsol : IsLinearNeumannParabolicSolution Ω T κ u₀ h ρ ρ')
    {U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    {f_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hUtm_der : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pDeriv U_tm t = ρ' t)
    (huH1_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), uH1 t = ρ t)
    (hf_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (h t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ f_cyl (x, t))
    (ψ : EuclideanSpace ℝ (Fin N) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      κ * (∫ x in ↑Ω, (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x) +
        (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ x in ↑Ω, f_cyl (x, t) * ψ x := by
  obtain ⟨vψ, hvψ_val, hvψ_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) isOpen_univ hψ.contDiffOn hΩ_bdd.isCompact_closure subset_closure (subset_univ _)
  filter_upwards [(isLinearNeumannParabolicSolution_iff.mp hsol).2.2.2.2, hUtm_der, huH1_ae,
    hf_slice] with t hpde hdt hu hft
  have ht1 : ⟪ρ' t, TauCeti.W1p.value vψ⟫_ℝ =
      ∫ x in ↑Ω, (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x := by
    rw [← hdt]; exact l2_inner_ae_eq_integral_mul _ _ hvψ_val
  have ht2 : ⟪TauCeti.W1p.gradient (ρ t), TauCeti.W1p.gradient vψ⟫_ℝ =
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x) := by
    rw [hu, L2.inner_def]
    exact integral_congr_ae (hvψ_grad.mono fun x hx ↦ by
      change inner ℝ _ (TauCeti.W1p.gradient vψ x) = _; rw [hx])
  have ht3 : ⟪h t, TauCeti.W1p.value vψ⟫_ℝ = ∫ x in ↑Ω, f_cyl (x, t) * ψ x := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hft.and hvψ_val).mono fun _ ⟨hx1, hx2⟩ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, hx1, hx2, mul_comm])
  have h1 := hpde vψ; rw [ht1, ht2, ht3] at h1; exact h1

private def lpSpatialToOneCLM {E : Type*} [MeasureSpace E] {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hqt : q < ⊤) :
    Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ 1 (volume.restrict Ω) := by
  have := isFiniteMeasure_of_volume_ne_top hΩ_fin
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  refine LinearMap.mkContinuous
    { toFun := fun w ↦ ((Lp.memLp w).mono_exponent hq).toLp w
      map_add' := fun w₁ w₂ ↦ Lp.ext (by
        filter_upwards [((Lp.memLp (w₁ + w₂)).mono_exponent hq).coeFn_toLp, Lp.coeFn_add w₁ w₂,
          Lp.coeFn_add (((Lp.memLp w₁).mono_exponent hq).toLp w₁)
            (((Lp.memLp w₂).mono_exponent hq).toLp w₂),
          ((Lp.memLp w₁).mono_exponent hq).coeFn_toLp,
          ((Lp.memLp w₂).mono_exponent hq).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5])
      map_smul' := fun c w ↦ Lp.ext (by
        filter_upwards [((Lp.memLp (c • w)).mono_exponent hq).coeFn_toLp, Lp.coeFn_smul c w,
          Lp.coeFn_smul c (((Lp.memLp w).mono_exponent hq).toLp w),
          ((Lp.memLp w).mono_exponent hq).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4]) }
    ((volume.restrict Ω univ) ^ (1 - 1 / q.toReal)).toReal fun w ↦ ?_
  change ‖((Lp.memLp w).mono_exponent hq).toLp w‖ ≤ _
  rw [Lp.norm_def, eLpNorm_congr_ae ((Lp.memLp w).mono_exponent hq).coeFn_toLp]
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq (Lp.aestronglyMeasurable w)
  have hfin : eLpNorm w q (volume.restrict Ω) *
      (volume.restrict Ω univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp w).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by
        simp only [ENNReal.toReal_one, div_one, sub_nonneg]
        exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hqt.ne hq)
          ENNReal.toReal_nonneg) (measure_ne_top _ _))
  exact (ENNReal.toReal_mono hfin he).trans_eq (by
    rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_one, div_one, mul_comm])

private lemma coeFn_lpSpatialToOneCLM {E : Type*} [MeasureSpace E] {Ω : Set E}
    (hΩ_fin : volume Ω ≠ ⊤) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqt : q < ⊤)
    (w : Lp ℝ q (volume.restrict Ω)) :
    (lpSpatialToOneCLM hΩ_fin q hqt w : E → ℝ) =ᵐ[volume.restrict Ω] w := by
  have := isFiniteMeasure_of_volume_ne_top hΩ_fin
  exact ((Lp.memLp w).mono_exponent (Fact.out : 1 ≤ q)).coeFn_toLp

/-- **Parabolic `L^p` / `W^{2,p}` regularity bootstrap**:
on any smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T > 0`, `κ > 0`, and `1 < p < ∞`, any
`IsLinearNeumannParabolicSolution` whose Neumann-compatible initial datum `ρ₀ ∈ W^{2,2}(Ω)` has
`ρ₀, Δ_w ρ₀ ∈ L^p(Ω)` and whose forcing `h` is represented by `f_cyl ∈ L^p(Q_T)` upgrades to
`ρ₀_p ∈ W^{2,p}(Ω)`, `U_sp ∈ L^p(0, T; W^{2,p}(Ω))`, and `u'_cyl ∈ L^p(Q_T)` obeying the uniform
parabolic maximal `L^p` estimate. -/
theorem exists_lp_regularity_of_linearNeumannParabolic {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (ρ₀ : TauCeti.Wkp volume Ω 2 2)
        (h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (ρ : ℝ → TauCeti.W1p volume Ω 2)
        (ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (u_cyl u'_cyl f_cyl : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsNeumannCompatibleW2p Ω 2 ρ₀ →
        MemLp (TauCeti.Wkp.value 2 ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) →
        MemLp (wkpWeakLaplacian ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) →
        IsLinearNeumannParabolicSolution Ω T κ (TauCeti.Wkp.firstOrder 1 ρ₀) h ρ ρ' →
        MemLp u_cyl 2 (parabolicCylinderMeasure ↑Ω T) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (TauCeti.W1p.value (ρ t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_cyl (x, t)) →
        AEStronglyMeasurable u'_cyl (parabolicCylinderMeasure ↑Ω T) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (ρ' t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u'_cyl (x, t)) →
        MemLp f_cyl p (parabolicCylinderMeasure ↑Ω T) →
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
          (h t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ f_cyl (x, t)) →
        ∃ (ρ₀_p : TauCeti.Wkp volume Ω p 2)
          (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))),
          IsNeumannCompatibleW2p Ω p ρ₀_p ∧
          ((TauCeti.Wkp.value 2 ρ₀_p : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
            TauCeti.Wkp.value 2 ρ₀) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            (TauCeti.Wkp.value 2 (U_sp t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
              TauCeti.W1p.value (ρ t)) ∧
          MemLp u'_cyl p (parabolicCylinderMeasure ↑Ω T) ∧
          ‖U_sp‖ + lpNorm u'_cyl p (parabolicCylinderMeasure ↑Ω T) ≤
            C_p * (lpNorm (TauCeti.Wkp.value 2 ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) +
              lpNorm (wkpWeakLaplacian ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) +
              lpNorm f_cyl p (parabolicCylinderMeasure ↑Ω T)) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  obtain ⟨C_ell, hCell, hell⟩ := existsUnique_wkp_two_of_elliptic_neumann hN hΩ hp1 hpt
  obtain ⟨C_par, hCpar, hpar⟩ := lsu_parabolicNeumann_lp_regularity hN hΩ hT hκ hp1 hpt
  let C_p : ℝ := C_par * max C_ell 1
  refine ⟨C_p, by positivity, fun ρ₀ h ρ ρ' u_cyl u'_cyl f_cyl hcompat hρ₀_val_p hρ₀_lap_p
      hsol hu_l2 hu_slice hu'_meas hu'_slice hf_p hf_slice ↦ ?_⟩
  let v₀p := hρ₀_val_p.toLp (TauCeti.Wkp.value 2 ρ₀ : _ → ℝ)
  let g₀p := -(hρ₀_lap_p.toLp (wkpWeakLaplacian ρ₀ : _ → ℝ))
  have hv₀_ae : (TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 ρ₀) : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] v₀p := by
    rw [TauCeti.Wkp.value_firstOrder 1]; exact hρ₀_val_p.coeFn_toLp.symm
  have hell_eq : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ₀) x) (gradient ψ x) =
        ∫ x in ↑Ω, (g₀p : _ → ℝ) x * ψ x := fun ψ hψ ↦ by
    rw [isNeumannCompatibleW2p_pairing_of_isBounded hΩ.isBounded hcompat hψ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (hρ₀_lap_p.toLp (wkpWeakLaplacian ρ₀ : _ → ℝ)),
      hρ₀_lap_p.coeFn_toLp] with x h1 h2
    dsimp only [g₀p]; rw [h1, Pi.neg_apply, h2, neg_mul]
  obtain ⟨ρ₀_p, ⟨hρ₀p_val, hρ₀p_nc, _, hρ₀p_norm⟩, _⟩ :=
    hell (TauCeti.Wkp.firstOrder 1 ρ₀) v₀p g₀p hv₀_ae hell_eq
  have hρ₀p_ae : (TauCeti.Wkp.value 2 ρ₀_p : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      TauCeti.Wkp.value 2 ρ₀ := by rw [hρ₀p_val]; exact hρ₀_val_p.coeFn_toLp
  let f_lp := hf_p.toLp f_cyl
  have hf_lp_slice : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (h t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ (f_lp : _ → ℝ) (x, t) := by
    filter_upwards [hf_slice, slice_ae_of_ae_eq_parabolicCylinderMeasure hf_p.coeFn_toLp]
      with t ht1 ht2; exact ht1.trans ht2.symm
  obtain ⟨U_tm, uH1, htr0, hUtm_val, hUtm_der, huH1_ae⟩ := exists_bochnerW1p_of_linearSol hT hsol
  have hUtm_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pValue U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_cyl (x, t) := by
    filter_upwards [hUtm_val, hu_slice] with t h1 h2; rw [h1]; exact h2
  have huH1_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_cyl (x, t) := by
    filter_upwards [huH1_ae, hu_slice] with t h1 h2; rw [h1]; exact h2
  have hslice_pde := slice_pde_of_linearNeumannParabolic hΩ.isBounded hsol hUtm_der huH1_ae
    hf_lp_slice
  rcases isWeakNeumannHeatSolution_of_bochnerH1 hΩ.isBounded hκ hu_l2
      ((Lp.memLp f_lp).integrable Fact.out) htr0 hUtm_u huH1_u
      (fun ψ hψ _ ↦ hslice_pde ψ hψ) with
    ⟨hT', hκ', hu', huH1', -, hf', hid⟩
  have hwk : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 ρ₀_p) f_lp u_cyl uH1 := by
    refine ⟨hT', hκ', hu', huH1', (Lp.memLp _).integrable Fact.out, hf',
      fun φ hφ hφT ψ hψ hψ_cpt ↦ ?_⟩
    have htr_eq : (TauCeti.Wkp.value 2 ρ₀_p : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
        TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 ρ₀) := by
      rw [TauCeti.Wkp.value_firstOrder 1]; exact hρ₀p_ae
    rw [integral_congr_ae (htr_eq.mono fun x hx ↦ congrArg (· * ψ x) hx)]
    exact hid φ hφ hφT ψ hψ hψ_cpt
  obtain ⟨U_sp, U_tm_p, u_cyl_p, v_dt_p, hstrong, hu_cyl_ae, hbd⟩ :=
    hpar ρ₀_p f_lp u_cyl uH1 hρ₀p_nc hwk
  rcases hstrong with ⟨hsp_cyl, htm_cyl, htm_dt, -, -, -⟩
  let M₂₁ := lpSpatialToOneCLM hΩ_fin 2 ENNReal.ofNat_lt_top
  let Mp₁ := lpSpatialToOneCLM hΩ_fin p hpt
  have hval_ae : (M₂₁ ∘ bochnerW1pValue U_tm) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      (Mp₁ ∘ bochnerW1pValue U_tm_p) := by
    filter_upwards [hUtm_u, htm_cyl, slice_ae_of_ae_eq_parabolicCylinderMeasure hu_cyl_ae]
      with t h1 h2 h3
    exact Lp.ext ((coeFn_lpSpatialToOneCLM hΩ_fin _ _).trans
      (h1.trans (h3.symm.trans (h2.symm.trans (coeFn_lpSpatialToOneCLM hΩ_fin _ _).symm))))
  have hder_ae := ((hasWeakLineDerivOn_bochnerW1p U_tm).clm_comp M₂₁).ae_eq
    (((hasWeakLineDerivOn_bochnerW1p U_tm_p).clm_comp Mp₁).congr_ae hval_ae.symm)
  have hu'_ae : u'_cyl =ᵐ[parabolicCylinderMeasure ↑Ω T] v_dt_p := by
    refine ae_eq_parabolicCylinderMeasure_of_slice_ae hu'_meas (Lp.aestronglyMeasurable v_dt_p) ?_
    filter_upwards [hUtm_der, hu'_slice, hder_ae, htm_dt] with t hdt hvt hder hsp
    have hl1 : (M₂₁ (bochnerW1pDeriv U_tm t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
        Mp₁ (bochnerW1pDeriv U_tm_p t) :=
      EventuallyEq.of_eq (congrArg
        (fun q : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦ (q : _ → ℝ)) hder)
    rw [hdt] at hl1
    exact hvt.symm.trans ((coeFn_lpSpatialToOneCLM hΩ_fin _ _).symm.trans
      (hl1.trans ((coeFn_lpSpatialToOneCLM hΩ_fin _ _).trans hsp)))
  refine ⟨ρ₀_p, U_sp, hρ₀p_nc, hρ₀p_ae, ?_, (Lp.memLp v_dt_p).ae_eq hu'_ae.symm, ?_⟩
  · filter_upwards [hsp_cyl, slice_ae_of_ae_eq_parabolicCylinderMeasure hu_cyl_ae, hu_slice]
      with t h1 h2 h3; exact h1.trans (h2.trans h3.symm)
  · have hv_norm : lpNorm u'_cyl p (parabolicCylinderMeasure ↑Ω T) = ‖v_dt_p‖ := by
      rw [lpNorm, eLpNorm_congr_ae hu'_ae, ← Lp.norm_def]
    have hv0_norm : ‖v₀p‖ = lpNorm (TauCeti.Wkp.value 2 ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hρ₀_val_p.coeFn_toLp, lpNorm]
    have hg0_norm : ‖g₀p‖ = lpNorm (wkpWeakLaplacian ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) := by
      dsimp only [g₀p]
      rw [norm_neg, Lp.norm_def, eLpNorm_congr_ae hρ₀_lap_p.coeFn_toLp, lpNorm]
    have hf_norm : ‖f_lp‖ = lpNorm f_cyl p (parabolicCylinderMeasure ↑Ω T) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hf_p.coeFn_toLp, lpNorm]
    rw [hv_norm]
    have h1 : ‖U_sp‖ + ‖v_dt_p‖ ≤ C_par * (‖ρ₀_p‖ + ‖f_lp‖) := by linarith [norm_nonneg U_tm_p]
    have h2 : ‖ρ₀_p‖ + ‖f_lp‖ ≤ max C_ell 1 * (‖v₀p‖ + ‖g₀p‖ + ‖f_lp‖) := by
      nlinarith [le_max_left C_ell 1, le_max_right C_ell 1,
        norm_nonneg v₀p, norm_nonneg g₀p, norm_nonneg f_lp]
    calc ‖U_sp‖ + ‖v_dt_p‖ ≤ C_par * (‖ρ₀_p‖ + ‖f_lp‖) := h1
      _ ≤ C_par * (max C_ell 1 * (‖v₀p‖ + ‖g₀p‖ + ‖f_lp‖)) :=
          mul_le_mul_of_nonneg_left h2 hCpar.le
      _ = C_p * (lpNorm (TauCeti.Wkp.value 2 ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) +
            lpNorm (wkpWeakLaplacian ρ₀ : _ → ℝ) p (volume.restrict ↑Ω) +
            lpNorm f_cyl p (parabolicCylinderMeasure ↑Ω T)) := by
          rw [hv0_norm, hg0_norm, hf_norm]; dsimp [C_p]; ring

end ParabolicLpBootstrap

/-! ### Part 3: Non-vacuity and compatibility witnesses on the 1D unit ball -/

section Witnesses

/-- **Positive nonstationary spatially constant witness**:
on the 1D unit ball `B(0, 1) ⊆ ℝ¹` with `T = 1`, `κ = 1`, `q = 5 > lsuMoserThreshold 1`,
`ρ(x, t) = 1 - exp (-t)` satisfies `IsLinearNeumannParabolicSolution` with `ρ₀ = 0`,
`g(x, t) = exp (-t)`, `H(x, t) = -exp (-t) = -β u_st + F` (`β ≡ 1`, `F ≡ 0`), and
`u_st(x, t) = exp (-t) ≠ 0`, confirming non-vacuity of
`memLp_top_timeDeriv_of_linearNeumannParabolic`. -/
theorem exists_timeDiff_moser_nonstationary_witness_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let Q₁ := parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin 1))) 1
    ∃ (C_q : ℝ) (ρ₀ : TauCeti.Wkp volume Ω 2 2)
      (g₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
      (u₀_top : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
      (g H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
      (ρ : ℝ → TauCeti.W1p volume Ω 2)
      (ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))))
      (u_st β : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ)
      (F : Lp ℝ (ENNReal.ofReal 5) Q₁),
      0 < C_q ∧
      IsNeumannCompatibleW2p Ω 2 ρ₀ ∧
      IsLinearNeumannParabolicSolution Ω 1 1 (TauCeti.Wkp.firstOrder 1 ρ₀) g ρ ρ' ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t = g₀ + ∫ s in (0 : ℝ)..t, H s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        (H t : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
          fun x ↦ -β (x, t) * u_st (x, t) + (F : _ → ℝ) (x, t)) ∧
      ¬ (u_st =ᵐ[Q₁] 0) ∧
      MemLp u_st ⊤ Q₁ ∧
      lpNorm u_st ⊤ Q₁ ≤ C_q * (‖u₀_top‖ + ‖F‖) := by
  intro Ω Q₁
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded 1
  have := isFiniteMeasure_Ioo_local 0 1
  have hq : lsuMoserThreshold 1 < (5 : ℝ) := by
    rw [lsuMoserThreshold_eq_four_of_le_two (by decide)]; norm_num
  obtain ⟨C_q, hCq, hmoser⟩ :=
    memLp_top_timeDeriv_of_linearNeumannParabolic (N := 1) le_rfl hΩ zero_lt_one zero_lt_one hq
  let one_h1 : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const 1
  let one_l2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := Lp.const 2 _ 1
  let one_top : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := Lp.const ⊤ _ 1
  let ρ : ℝ → TauCeti.W1p volume Ω 2 := fun t ↦ (1 - Real.exp (-t)) • one_h1
  let ρ' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun t ↦ (Real.exp (-t)) • one_l2
  let g := ρ'
  let H : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    fun t ↦ (-(Real.exp (-t))) • one_l2
  let u_st : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun z ↦ Real.exp (-z.2)
  let β : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun _ ↦ 1
  let F : Lp ℝ (ENNReal.ofReal 5) Q₁ := 0
  have hone_val : TauCeti.W1p.value one_h1 = one_l2 := TauCeti.W1p.value_const 1
  have hρ_sol : IsLinearNeumannParabolicSolution Ω 1 1
      (TauCeti.Wkp.firstOrder 1 (0 : TauCeti.Wkp volume Ω 2 2)) g ρ ρ' := by
    rw [show TauCeti.Wkp.firstOrder 1 (0 : TauCeti.Wkp volume Ω 2 2) = 0 by
      rw [← TauCeti.Wkp.firstOrderL_apply, map_zero]]
    refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).smul
        continuous_const).continuousOn, by simp [ρ],
        (((Real.continuous_exp.comp continuous_neg).smul
          continuous_const).continuousOn).memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2, fun t _ ↦ ?_, ?_⟩
    · rw [show TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 by
          rw [← TauCeti.W1p.valueL_apply, map_zero],
        zero_add, show TauCeti.W1p.value (ρ t) = (1 - Real.exp (-t)) • one_l2 by
          dsimp only [ρ]
          rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, hone_val]]
      have hint : ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ -Real.exp (-s)) (f' := fun s : ℝ ↦ Real.exp (-s)) (a := 0) (b := t)
          (fun s _ ↦ (((hasDerivAt_id s).neg.exp).neg).congr_deriv (by simp))
          ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)
        simp only [neg_zero, Real.exp_zero] at hftc; linarith
      rw [intervalIntegral.integral_smul_const, hint]
    · refine .of_forall fun t v ↦ ?_
      rw [show TauCeti.W1p.gradient (ρ t) = 0 by
          dsimp only [ρ]
          rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
            TauCeti.W1p.gradient_const, smul_zero],
        inner_zero_left, add_zero, one_mul]
  have hH_mem : MemLp H 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((((Real.continuous_exp.comp continuous_neg).neg).smul
      continuous_const).continuousOn).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hg_prim : ∀ t ∈ Icc (0 : ℝ) 1, g t = one_l2 + ∫ s in (0 : ℝ)..t, H s := fun t _ ↦ by
    have hint : ∫ s in (0 : ℝ)..t, -Real.exp (-s) = Real.exp (-t) - 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.exp (-s)) (f' := fun s : ℝ ↦ -Real.exp (-s)) (a := 0) (b := t)
        (fun s _ ↦ ((hasDerivAt_id s).neg.exp).congr_deriv (by simp))
        (((Real.continuous_exp.comp continuous_neg).neg).intervalIntegrable 0 t)
      simp only [neg_zero, Real.exp_zero] at hftc; exact hftc
    dsimp only [g, ρ', H]
    rw [intervalIntegral.integral_smul_const, hint, sub_smul, one_smul, add_sub_cancel]
  have hu₀_ae : (one_top : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      (((1 : ℝ)⁻¹ • (wkpWeakLaplacian (0 : TauCeti.Wkp volume Ω 2 2) + one_l2) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))) : _ → ℝ) := by
    rw [wkpWeakLaplacian_zero, zero_add, inv_one, one_smul]
    exact (Lp.coeFn_const ⊤ _ (1 : ℝ)).trans (Lp.coeFn_const 2 _ (1 : ℝ)).symm
  have hρ'_sl : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (ρ' t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u_st (x, t) := .of_forall fun t ↦ by
    filter_upwards [Lp.coeFn_smul (Real.exp (-t)) one_l2, Lp.coeFn_const 2 _ (1 : ℝ)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one]
  have hH_sl : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (H t : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ -β (x, t) * u_st (x, t) + (F : _ → ℝ) (x, t) := by
    filter_upwards [slice_ae_of_ae_eq_parabolicCylinderMeasure
      (Lp.coeFn_zero ℝ (ENNReal.ofReal 5) Q₁)] with t hFt
    filter_upwards [Lp.coeFn_smul (-Real.exp (-t)) one_l2, Lp.coeFn_const 2 _ (1 : ℝ), hFt]
      with x h1 h2 h3
    dsimp only [β, u_st, F] at h3 ⊢
    rw [h1, Pi.smul_apply, h2, Function.const_apply, smul_eq_mul, mul_one, h3, Pi.zero_apply,
      add_zero, neg_one_mul]
  obtain ⟨hm, hbd⟩ := hmoser 0 one_l2 one_top g H ρ ρ' u_st β 1 F
    (isNeumannCompatibleW2p_zero Ω 2) hu₀_ae hρ_sol
    ((Real.continuous_exp.comp (continuous_neg.comp continuous_snd)).aemeasurable) hρ'_sl
    aestronglyMeasurable_const (.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    hH_mem hg_prim hH_sl
  have hne : ¬ (u_st =ᵐ[Q₁] 0) := fun h0 ↦ by
    have : Filter.NeBot (ae Q₁) := by
      rw [ae_neBot]; intro hz
      have h1 : Q₁ univ = 0 := by rw [hz]; rfl
      rw [parabolicCylinderMeasure_apply_univ] at h1
      exact mul_ne_zero (Ω.isOpen.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
        (ENNReal.ofReal_pos.mpr zero_lt_one).ne' h1
    obtain ⟨z, hz⟩ := h0.exists
    exact (Real.exp_pos (-z.2)).ne' hz
  exact ⟨C_q, 0, one_l2, one_top, g, H, ρ, ρ', u_st, β, F,
    hCq, isNeumannCompatibleW2p_zero Ω 2, hρ_sol, hg_prim, hH_sl, hne, hm, hbd⟩

/-- **Negative compatibility witness on the 1D unit ball**:
the linear coordinate function `x ↦ x 0` belongs to
`W^{2,2}(B(0, 1))` with vanishing weak Laplacian `Δ_w(x 0) = 0`, nonzero gradient energy
`‖∇(x 0)‖² = 2`, and fails `IsNeumannCompatibleW2p`. -/
theorem not_isNeumannCompatibleW2p_coord_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u₀ : TauCeti.Wkp volume Ω 2 2,
      ((TauCeti.Wkp.value 2 u₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ x 0) ∧
      wkpWeakLaplacian u₀ = 0 ∧
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀)‖ ^ 2 = 2 ∧
      ¬ IsNeumannCompatibleW2p Ω 2 u₀ := by
  intro Ω
  let φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := Metric.isBounded_ball
  obtain ⟨u₀, hu₀⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) 2 isOpen_univ (φ.contDiff (n := 2)).contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)
  have hgrad_φ : ∀ x, gradient (φ : _ → ℝ) x = EuclideanSpace.single (0 : Fin 1) 1 := fun x ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective <| by
      ext v; rw [toDual_gradient, φ.hasFDerivAt.fderiv]
      simp [φ, EuclideanSpace.inner_single_left]
  have hu_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) : _ → _)
      =ᵐ[volume.restrict ↑Ω] fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    have h1 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u₀)
      (φ.contDiff (n := 1)).contDiffOn (by simpa only [TauCeti.Wkp.value_succ] using hu₀)
    rw [← TauCeti.Wkp.gradient_firstOrder_one] at h1
    exact h1.trans (.of_forall fun x ↦ by rw [TauCeti.iteratedGradientChain_zero, hgrad_φ x])
  have hlap0 : Laplacian.laplacian (φ : _ → ℝ) = 0 := funext fun x ↦ by
    rw [← sum_diag_hessianMatrix_eq_laplacian]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hessianMatrix_apply,
      show fderiv ℝ (φ : _ → ℝ) = fun _ ↦ φ from funext fun _ ↦ φ.fderiv,
      fderiv_const_apply]; simp
  have hlap : wkpWeakLaplacian u₀ = 0 := Lp.ext <| by
    have h1 := wkpWeakLaplacian_ae_eq_of_contDiffOn u₀ (φ.contDiff (n := 2)).contDiffOn hu₀
    rw [hlap0] at h1
    exact h1.trans (Lp.coeFn_zero ℝ 2 _).symm
  have hnorm_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀)‖ ^ 2 = 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq,
      show ∫ x in ↑Ω, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x‖ ^ 2 =
        ∫ _ in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), (1 : ℝ) from
        integral_congr_ae (hu_grad.mono fun x hx ↦ by
          change ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x‖ ^ 2 = 1
          rw [hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun t ↦ EuclideanSpace.single (0 : Fin 1) t
        invFun := fun x ↦ x 0
        left_inv := fun _ ↦ by simp
        right_inv := fun _ ↦ by ext i; fin_cases i; simp
        map_add' := fun _ _ ↦ by ext i; fin_cases i; simp
        map_smul' := fun _ _ ↦ by ext i; fin_cases i; simp
        norm_map' := fun _ ↦ by simp }
    have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = Ioo (-1 : ℝ) 1 := by
      ext t; simp [e, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt]
    rw [← e.measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      hpre, Real.volume_Ioo]
    norm_num
  exact ⟨u₀, hu₀, hlap, hnorm_sq, not_isNeumannCompatibleW2p_coord zero_lt_one hbdd
    (Metric.nonempty_ball.mpr zero_lt_one) 2 u₀ hu₀⟩

end Witnesses

end TauCeti.PDE
