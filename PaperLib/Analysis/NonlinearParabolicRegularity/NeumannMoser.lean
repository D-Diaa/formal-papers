module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMoser.Witnesses
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMaximalLp
import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMoserProof
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Neumann Parabolic Maximal `L^p` Regularity and De Giorgi–Moser `L^∞` Estimates

Parabolic homogeneous Neumann maximal `L^p` regularity and its consequences, alongside the global
De Giorgi–Moser `L^∞` estimate and its corollaries on smooth bounded Euclidean domains, proved
under standard Lean axioms. Base-case witnesses and sharpness counterexamples are re-exported from
`PaperLib.Analysis.NonlinearParabolicRegularity.NeumannMoser.Witnesses`.

## Main declarations

* Base-case witnesses and sharpness counterexamples (re-exported from `.Witnesses`):
  `exists_strongNeumannLpSolution_spatiallyHomogeneous`,
  `exists_linfty_bound_damped_spatiallyHomogeneous`, `not_uniform_linfty_bound_antidamping_ball`.
* Maximal `L^p` regularity and De Giorgi–Moser theorems:
  `lsu_parabolicNeumann_lp_regularity`, `lsu_parabolicNeumann_moser_linfty`.
* Corollaries: `existsUnique_strongNeumannLpSolution`, `memLp_timeDeriv_of_bochnerH1_neumannLp`,
  `existsUnique_wkp_two_of_elliptic_neumann`, `memLp_top_of_parabolicNeumannMoser`,
  `memLp_top_of_time_diff_neumannMoser`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set TopologicalSpace Topology PaperLib.PDE
open PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Maximal `L^p` regularity and De Giorgi–Moser theorems -/

/-- **Ladyženskaja–Solonnikov–Ural'ceva Parabolic Homogeneous Neumann Maximal `L^p` Regularity.**
On a smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T, κ > 0` and `1 < p < ∞`, every weak
homogeneous Neumann heat solution with Neumann-compatible initial datum `u₀ ∈ W^{2,p}(Ω)` and
forcing `f ∈ L^p(Q_T)` upgrades to a strong solution in
`L^p(0, T; W^{2,p}(Ω)) ∩ W^{1,p}(0, T; L^p(Ω))` obeying the uniform maximal `L^p` estimate.
Refs: O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasilinear Equations of
Parabolic Type* (AMS, 1968), Ch. IV, Thm. 9.1; R. Denk, M. Hieber, J. Prüss, Mem. AMS 788 (2003),
Thm. 8.2. -/
theorem lsu_parabolicNeumann_lp_regularity {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : TauCeti.Wkp volume Ω p 2)
        (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
        (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        IsNeumannCompatibleW2p Ω p u₀ →
        IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1 →
        ∃ (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
          (U_tm : BochnerW1p T p
            (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
          (u_cyl v_dt : Lp ℝ p
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
          IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩ ∧
          ((u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) ∧
          ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * (‖u₀‖ + ‖f‖) :=
  lsu_parabolicNeumann_lp_regularity_proof hN hΩ hT hκ hp1 hpt

/-- **Ladyženskaja–Solonnikov–Ural'ceva Global Parabolic Homogeneous Neumann De Giorgi–Moser
`L^∞` Estimate.** On a smooth bounded domain `Ω ⊂ ℝ^N` (`N ≥ 1`), for `T, κ > 0` and
`q > lsuMoserThreshold N`, there exists a damping-independent constant `C > 0` bounding
`‖u‖_{L^∞(Q_T)} ≤ C (‖u₀‖_{L^∞(Ω)} + ‖F‖_{L^q(Q_T)})` for all weak damped homogeneous Neumann
solutions with `β ≥ 0`.
Refs: O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasilinear Equations of
Parabolic Type* (AMS, 1968), Ch. III, §7 (Thm. 7.1); J. Moser, CPAM 17 (1964), 101–134. -/
theorem lsu_parabolicNeumann_moser_linfty {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
        (β : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (F : Lp ℝ (ENNReal.ofReal q)
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
        (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uLinftyL2 : Lp
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
          ⊤ (volume.restrict (Ioo (0 : ℝ) T)))
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 →
        ∃ u_top : Lp ℝ ⊤
          (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T),
          ((u_top : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) ∧
          ‖u_top‖ ≤ C * (‖u₀‖ + ‖F‖) :=
  lsu_parabolicNeumann_moser_linfty_proof hN hΩ hT hκ hq

/-! ### Maximal `L^p` regularity corollaries -/

/-- Existence and uniqueness of the strong parabolic homogeneous Neumann `L^p` trajectory
representing a given weak solution, with uniform maximal `L^p` norm bound. -/
theorem existsUnique_strongNeumannLpSolution {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : TauCeti.Wkp volume Ω p 2)
        (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
        (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        IsNeumannCompatibleW2p Ω p u₀ →
        IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1 →
        ∃ (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
          (U_tm : BochnerW1p T p
            (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
          (u_cyl v_dt : Lp ℝ p
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
          (IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm, u_cyl, v_dt⟩ ∧
            ((u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) ∧
            ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * (‖u₀‖ + ‖f‖)) ∧
          ∀ (U_sp' : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
            (U_tm' : BochnerW1p T p
              (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
            (u_cyl' v_dt' : Lp ℝ p
              (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
            IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp', U_tm', u_cyl', v_dt'⟩ →
            ((u_cyl' : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u) →
            U_sp' = U_sp ∧ U_tm' = U_tm ∧ u_cyl' = u_cyl ∧ v_dt' = v_dt := by
  have hm := lsu_parabolicNeumann_lp_regularity hN hΩ hT hκ hp1 hpt
  refine ⟨hm.choose, hm.choose_spec.1, fun u₀ f u uH1 hcompat hwk ↦ ?_⟩
  have h1 := hm.choose_spec.2 u₀ f u uH1 hcompat hwk
  have h2 := h1.choose_spec
  have h3 := h2.choose_spec
  have h4 := h3.choose_spec
  refine ⟨h1.choose, h2.choose, h3.choose, h4.choose, h4.choose_spec,
    fun U_sp' U_tm' u_cyl' v_dt' hsol' hae' ↦ ?_⟩
  have heq := eq_of_isStrongNeumannLpSolution_ae_eq hsol' h4.choose_spec.1
    (hae'.trans h4.choose_spec.2.1.symm)
  exact ⟨congrArg StrongNeumannLpTrajectory.sp heq, congrArg StrongNeumannLpTrajectory.tm heq,
    congrArg StrongNeumannLpTrajectory.cyl heq, congrArg StrongNeumannLpTrajectory.dt heq⟩

private def lpSpatialMonoOneCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (volume.restrict Ω) →L[ℝ] Lp ℝ 1 (volume.restrict Ω) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hq : (1 : ℝ≥0∞) ≤ q := Fact.out
  refine LinearMap.mkContinuous
    { toFun := fun w ↦ ((Lp.memLp w).mono_exponent hq).toLp w
      map_add' := fun w₁ w₂ ↦ Lp.ext (by
        filter_upwards [((Lp.memLp (w₁ + w₂)).mono_exponent hq).coeFn_toLp,
          Lp.coeFn_add w₁ w₂, Lp.coeFn_add (((Lp.memLp w₁).mono_exponent hq).toLp w₁)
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
      (volume.restrict Ω univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (Lp.memLp w).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _))
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne q ⊤ with rfl | hqt
    · simp
    · exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hqt hq) ENNReal.toReal_nonneg
  refine (ENNReal.toReal_mono hfin he).trans_eq ?_
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_one, div_one, mul_comm]

private lemma coeFn_lpSpatialMonoOneCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) {q : ℝ≥0∞} [Fact (1 ≤ q)] (w : Lp ℝ q (volume.restrict Ω)) :
    (lpSpatialMonoOneCLM hΩ_bdd q w : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict Ω] w := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  exact ((Lp.memLp w).mono_exponent (Fact.out : 1 ≤ q)).coeFn_toLp

private lemma memLp_timeDeriv_of_strong {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T κ C : ℝ} (hC : 0 < C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : TauCeti.Wkp volume Ω p 2}
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u v_dt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hUtm_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pValue U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hv_dt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pDeriv U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ v_dt (x, t))
    (hv_meas : AEStronglyMeasurable v_dt (parabolicCylinderMeasure ↑Ω T))
    (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
    (U_tm_p : BochnerW1p T p (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (u_cyl v_dt_p : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (hsol : IsStrongNeumannLpSolution Ω T κ p u₀ f ⟨U_sp, U_tm_p, u_cyl, v_dt_p⟩)
    (hu_cyl_ae : (u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] u)
    (hbd : ‖U_sp‖ + ‖U_tm_p‖ + ‖v_dt_p‖ ≤ C * (‖u₀‖ + ‖f‖)) :
    ∃ C' : ℝ, 0 < C' ∧
      MemLp v_dt p (parabolicCylinderMeasure ↑Ω T) ∧
      lpNorm v_dt p (parabolicCylinderMeasure ↑Ω T) ≤ C' * (‖u₀‖ + ‖f‖) := by
  let M₂₁ := lpSpatialMonoOneCLM hΩ_bdd 2
  let Mp₁ := lpSpatialMonoOneCLM hΩ_bdd p
  have hwd₁ := (hasWeakLineDerivOn_bochnerW1p U_tm).clm_comp M₂₁
  have hwd₂ := (hasWeakLineDerivOn_bochnerW1p U_tm_p).clm_comp Mp₁
  have hval_ae : (M₂₁ ∘ bochnerW1pValue U_tm) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      (Mp₁ ∘ bochnerW1pValue U_tm_p) := by
    filter_upwards [hUtm_u, hsol.2.1, slice_ae_of_ae_eq_parabolicCylinderMeasure hu_cyl_ae]
      with t h1 h2 h3
    exact Lp.ext ((coeFn_lpSpatialMonoOneCLM hΩ_bdd _).trans
      (h1.trans (h3.symm.trans (h2.symm.trans
        (coeFn_lpSpatialMonoOneCLM hΩ_bdd _).symm))))
  have hder_ae := hwd₁.ae_eq (hwd₂.congr_ae hval_ae.symm)
  have hslice_dt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (fun x ↦ v_dt (x, t)) =ᵐ[volume.restrict ↑Ω] fun x ↦ (v_dt_p : _ → ℝ) (x, t) := by
    filter_upwards [hv_dt, hder_ae, hsol.2.2.1] with t hvt hdt hsp
    have hl1 : (M₂₁ (bochnerW1pDeriv U_tm t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
        Mp₁ (bochnerW1pDeriv U_tm_p t) :=
      EventuallyEq.of_eq (congrArg
        (fun w : Lp ℝ 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦ (w : _ → ℝ)) hdt)
    exact hvt.symm.trans ((coeFn_lpSpatialMonoOneCLM hΩ_bdd _).symm.trans
      (hl1.trans ((coeFn_lpSpatialMonoOneCLM hΩ_bdd _).trans hsp)))
  have hv_ae : v_dt =ᵐ[parabolicCylinderMeasure ↑Ω T] v_dt_p :=
    ae_eq_parabolicCylinderMeasure_of_slice_ae hv_meas (Lp.aestronglyMeasurable v_dt_p) hslice_dt
  refine ⟨C, hC, (Lp.memLp v_dt_p).ae_eq hv_ae.symm, ?_⟩
  rw [lpNorm, eLpNorm_congr_ae hv_ae, ← Lp.norm_def]
  linarith [norm_nonneg U_sp, norm_nonneg U_tm_p]

/-- Bochner `H¹(0, T; L²(Ω))` time-derivative `L^p(Q_T)` regularity bootstrap: if `u` solves the
weak slicewise Neumann heat equation with Neumann-compatible `u₀ ∈ W^{2,p}(Ω)` and `f ∈ L^p(Q_T)`,
and `v_dt` represents `∂_t u`, then `v_dt ∈ L^p(Q_T)` with `lpNorm v_dt p ≤ C (‖u₀‖ + ‖f‖)`. -/
theorem memLp_timeDeriv_of_bochnerH1_neumannLp {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤)
    {u₀ : TauCeti.Wkp volume Ω p 2} (hu₀_compat : IsNeumannCompatibleW2p Ω p u₀)
    {u₀_l2 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hu₀_ae : (u₀_l2 : _ → ℝ) =ᵐ[volume.restrict ↑Ω] TauCeti.Wkp.value 2 u₀)
    {f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {u v_dt : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (htr0 : bochnerW1pHasTraceZero U_tm u₀_l2)
    (hUtm_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pValue U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hv_dt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pDeriv U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ v_dt (x, t))
    (hv_meas : AEStronglyMeasurable v_dt (parabolicCylinderMeasure ↑Ω T))
    (huH1_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hslice : ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        κ * (∫ x in ↑Ω, (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
        ∫ x in ↑Ω, (f : _ → ℝ) (x, t) * ψ x) :
    ∃ C : ℝ, 0 < C ∧
      MemLp v_dt p (parabolicCylinderMeasure ↑Ω T) ∧
      lpNorm v_dt p (parabolicCylinderMeasure ↑Ω T) ≤ C * (‖u₀‖ + ‖f‖) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have hm := lsu_parabolicNeumann_lp_regularity hN hΩ hT hκ hp1 hpt
  rcases isWeakNeumannHeatSolution_of_bochnerH1 hΩ.isBounded hκ hu_l2
      ((Lp.memLp f).integrable Fact.out) htr0 hUtm_u huH1_u (fun ψ hψ _ ↦ hslice ψ hψ) with
    ⟨hT', hκ', hu', huH1', -, hf', hid⟩
  have hwk : IsWeakNeumannHeatSolution Ω T κ (TauCeti.Wkp.value 2 u₀) f u uH1 := by
    refine ⟨hT', hκ', hu', huH1', (Lp.memLp _).integrable Fact.out, hf',
      fun φ hφ hφT ψ hψ hψ_cpt ↦ ?_⟩
    rw [← integral_congr_ae (hu₀_ae.mono fun x hx ↦ congrArg (· * ψ x) hx)]
    exact hid φ hφ hφT ψ hψ hψ_cpt
  have h1 := hm.choose_spec.2 u₀ f u uH1 hu₀_compat hwk
  have h2 := h1.choose_spec
  have h3 := h2.choose_spec
  have h4 := h3.choose_spec
  exact memLp_timeDeriv_of_strong hΩ.isBounded hm.choose_spec.1 hUtm_u hv_dt hv_meas
    h1.choose h2.choose h3.choose h4.choose h4.choose_spec.1 h4.choose_spec.2.1 h4.choose_spec.2.2

private lemma exists_good_slice_upper_half {X : Type*} [NormedAddCommGroup X]
    {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_lt : p < ⊤)
    (U : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) (P : ℝ → Prop)
    (hP : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P t) :
    ∃ t ∈ Ioo (T / 2) T, P t ∧ ‖U t‖ ≤ (4 / T) ^ (1 / p.toReal) * ‖U‖ := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  have hfin : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioo 0 T
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'; have hpt : p ≠ ⊤ := hp_lt.ne
  have hrp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  let S := Ioo (T / 2) T
  have hS_sub : S ⊆ Ioo 0 T := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hνS : ν S = ENNReal.ofReal (T / 2) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hS_sub,
      Real.volume_Ioo]; congr 1; ring
  have hne : Filter.NeBot (ae (ν.restrict S)) := by
    rw [ae_neBot]; intro hz
    have h0 : (ν.restrict S) univ = 0 := by rw [hz]; rfl
    rw [Measure.restrict_apply_univ, hνS] at h0
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' h0
  by_cases hU0 : ‖U‖ = 0
  · have hU : U = 0 := norm_eq_zero.mp hU0; subst hU
    obtain ⟨t, htP, ht0, htS⟩ := (Filter.Eventually.and (ae_mono Measure.restrict_le_self hP)
      (Filter.Eventually.and (ae_mono Measure.restrict_le_self (Lp.coeFn_zero X p ν))
        (ae_restrict_mem (μ := ν) (s := S) measurableSet_Ioo))).exists
    exact ⟨t, htS, htP, by rw [ht0]; simp⟩
  · have hU_pos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU0)
    have hint_rpow : Integrable (fun t ↦ ‖U t‖ ^ p.toReal) ν :=
      (Lp.memLp U).integrable_norm_rpow hp0 hpt
    by_contra! hnot
    let b : ℝ := ((4 / T) ^ (1 / p.toReal) * ‖U‖) ^ p.toReal
    have hae_ge : ∀ᵐ t ∂ν.restrict S, b ≤ ‖U t‖ ^ p.toReal := by
      filter_upwards [ae_mono Measure.restrict_le_self hP, ae_restrict_mem measurableSet_Ioo]
        with t htP htS
      exact Real.rpow_le_rpow (by positivity) (hnot t htS htP).le hrp.le
    have h1 := (integral_mono_ae (integrable_const b) hint_rpow.integrableOn hae_ge).trans
      (setIntegral_le_integral hint_rpow (.of_forall fun _ ↦ by positivity))
    have huniv_eq : ∫ t, ‖U t‖ ^ p.toReal ∂ν = ‖U‖ ^ p.toReal := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (Lp.aestronglyMeasurable U),
        ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hrp.ne', ENNReal.rpow_one,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
          hint_rpow.aestronglyMeasurable]
      congr 1; exact lintegral_congr fun t ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrp.le, ofReal_norm]
    have hb_eq : ∫ _ in S, b ∂ν = 2 * ‖U‖ ^ p.toReal := by
      rw [setIntegral_const, Measure.real, hνS, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      dsimp [b]; rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hrp.ne', Real.rpow_one]
      field_simp [hT.ne']; ring
    linarith [Real.rpow_pos_of_pos hU_pos p.toReal]

private lemma bochner_linear_ramp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : X) :
    ∃ U : BochnerW1p T p X,
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pValue U t = t • v) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), bochnerW1pDeriv U t = v) ∧
      bochnerW1pHasTraceZero U 0 := by
  let L_v : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L_op := (ContinuousLinearMap.id ℝ ℝ).smulRight L_v
  have hid_mem : MemLp (fun t : ℝ ↦ t) p (volume.restrict (Ioo (0 : ℝ) T)) :=
    continuous_id.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  let c1 : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) T)) := Lp.const p _ (1 : ℝ)
  let U_val := L_v.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (hid_mem.toLp _)
  let U_der := L_op.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) c1
  have hwd_id : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t : ℝ ↦ t) (fun _ ↦ (1 : ℝ)) 1 :=
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_const
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 T) volume)).congr_ae
      (.of_forall fun t ↦ by simp)
  have hwd_U : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp X p (volume.restrict (Ioo (0 : ℝ) T)))) U_val) U_der := by
    have hwf : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ (L_v ∘ id)
        (fun _ ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (L_v 1)) := by
      rw [TauCeti.hasWeakFDerivOn_iff]; intro w
      have hsm := (hwd_id.clm_comp L_v).smul_direction w; rw [smul_eq_mul, mul_one] at hsm
      exact hsm.congr_ae_deriv (.of_forall fun _ ↦ rfl)
    refine (hwf.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [L_v.coeFn_compLpL (hid_mem.toLp _), hid_mem.coeFn_toLp] with t h1 h2
      rw [ContinuousLinearMap.id_apply, h1, h2]; rfl
    · filter_upwards [L_op.coeFn_compLpL c1,
        Lp.coeFn_const p (volume.restrict (Ioo (0 : ℝ) T)) (1 : ℝ)] with t h1 h2
      rw [h1, h2]; ext; simp [L_op, L_v]
  refine ⟨bochnerW1pMk U_val U_der hwd_U, ?_, ?_, ?_⟩
  · rw [bochnerW1pValue_mk]
    filter_upwards [L_v.coeFn_compLpL (hid_mem.toLp _), hid_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2]; rfl
  · rw [bochnerW1pDeriv_mk]
    filter_upwards [(ContinuousLinearMap.apply ℝ _ (1 : ℝ)).coeFn_compLpL U_der,
      L_op.coeFn_compLpL c1,
      Lp.coeFn_const p (volume.restrict (Ioo (0 : ℝ) T)) (1 : ℝ)] with t h1 h2 h3
    rw [h1, ContinuousLinearMap.apply_apply, h2, h3]; simp [L_op, L_v]
  · refine bochnerW1pHasTraceZero_iff.mpr
      ⟨hT, fun t ↦ t • v, L_v.continuous.continuousOn, ?_, zero_smul ℝ v⟩
    rw [bochnerW1pValue_mk]
    filter_upwards [L_v.coeFn_compLpL (hid_mem.toLp _), hid_mem.coeFn_toLp] with t h1 h2
    rw [h1, h2]; rfl

private lemma elliptic_ramp_hslice {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v₀ : TauCeti.W1p volume Ω 2)
    (v₀p g₀ : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (fw : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) 1))
    (U_ramp2 : BochnerW1p 1 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hU2_der : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      bochnerW1pDeriv U_ramp2 t = TauCeti.W1p.value v₀)
    (huH1_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), uH1 t = t • v₀)
    (hv_ae : (TauCeti.W1p.value v₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] v₀p)
    (hfw_ae : (fw : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω 1]
      fun z ↦ (v₀p : _ → ℝ) z.1 + z.2 * (g₀ : _ → ℝ) z.1)
    (hell : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient v₀ x) (gradient ψ x) =
        ∫ x in ↑Ω, (g₀ : _ → ℝ) x * ψ x) :
    ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        (1 : ℝ) * (∫ x in ↑Ω, (bochnerW1pDeriv U_ramp2 t : _ → ℝ) x * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
        ∫ x in ↑Ω, (fw : _ → ℝ) (x, t) * ψ x := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfw_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure hfw_ae
  intro ψ hψ
  obtain ⟨B, hB⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hψ.continuous.continuousOn
  have hMψ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ max B 0 :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
      (hB x (subset_closure hx)).trans (le_max_left B 0)
  have hi_v : Integrable (fun x ↦ (v₀p : _ → ℝ) x * ψ x) (volume.restrict ↑Ω) := by
    simpa [mul_comm] using ((Lp.memLp v₀p).integrable Fact.out).bdd_mul
      hψ.continuous.aestronglyMeasurable hMψ
  have hi_g : Integrable (fun x ↦ (g₀ : _ → ℝ) x * ψ x) (volume.restrict ↑Ω) := by
    simpa [mul_comm] using ((Lp.memLp g₀).integrable Fact.out).bdd_mul
      hψ.continuous.aestronglyMeasurable hMψ
  filter_upwards [hU2_der, huH1_ae, hfw_slice] with t hdt hu_t hf_t
  have hg_t : ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x) =
      t * ∫ x in ↑Ω, (g₀ : _ → ℝ) x * ψ x := by
    rw [hu_t, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
      ← hell ψ hψ, ← integral_const_mul]
    exact integral_congr_ae ((Lp.coeFn_smul t (TauCeti.W1p.gradient v₀)).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left])
  have hf_i : ∫ x in ↑Ω, (fw : _ → ℝ) (x, t) * ψ x =
      (∫ x in ↑Ω, (v₀p : _ → ℝ) x * ψ x) + t * ∫ x in ↑Ω, (g₀ : _ → ℝ) x * ψ x := by
    rw [integral_congr_ae (hf_t.mono fun x hx ↦
        (congrArg (· * ψ x) hx).trans (by rw [add_mul, mul_assoc])),
      integral_add hi_v (hi_g.const_mul t), integral_const_mul]
  have hdt_i : ∫ x in ↑Ω, (bochnerW1pDeriv U_ramp2 t : _ → ℝ) x * ψ x =
      ∫ x in ↑Ω, (v₀p : _ → ℝ) x * ψ x :=
    (congrArg (fun q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦
        ∫ x in ↑Ω, (q : _ → ℝ) x * ψ x) hdt).trans
      (integral_congr_ae (hv_ae.mono fun x hx ↦ congrArg (· * ψ x) hx))
  exact (congrArg₂ (· + ·) ((one_mul _).trans hdt_i) hg_t).trans hf_i.symm

private lemma elliptic_ramp_isWeakSolution {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v₀ : TauCeti.W1p volume Ω 2)
    (v₀p g₀ : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (fw : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) 1))
    (hv_ae : (TauCeti.W1p.value v₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] v₀p)
    (hfw_ae : (fw : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω 1]
      fun z ↦ (v₀p : _ → ℝ) z.1 + z.2 * (g₀ : _ → ℝ) z.1)
    (hell : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient v₀ x) (gradient ψ x) =
        ∫ x in ↑Ω, (g₀ : _ → ℝ) x * ψ x) :
    ∃ uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      IsWeakNeumannHeatSolution Ω 1 1 (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2))
        fw (fun z ↦ z.2 * (TauCeti.W1p.value v₀ : _ → ℝ) z.1) uH1 := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ_bdd 1
  have hid2 : MemLp (fun t : ℝ ↦ t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    continuous_id.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  have hw_l2 : MemLp (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      z.2 * (TauCeti.W1p.value v₀ : _ → ℝ) z.1) 2 (parabolicCylinderMeasure ↑Ω 1) :=
    (memLp_prod_mul_of_ne_top (T := 1) two_ne_zero ENNReal.ofNat_ne_top
      hid2 (Lp.memLp (TauCeti.W1p.value v₀))).1
  have hUr := bochner_linear_ramp (T := 1) zero_lt_one 2 (TauCeti.W1p.value v₀)
  have hUr_s := hUr.choose_spec
  let y2 := hid2.toLp (fun t : ℝ ↦ t)
  let L_v0 : ℝ →L[ℝ] TauCeti.W1p volume Ω 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  let uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    L_v0.compLpL 2 (volume.restrict (Ioo (0 : ℝ) 1)) y2
  have huH1_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), uH1 t = t • v₀ :=
    (L_v0.coeFn_compLpL y2).mp (hid2.coeFn_toLp.mono fun _ h2 h1 ↦ by
      rw [h1]; exact congrArg (· • v₀) h2)
  have hsm : ∀ t : ℝ, ((t • TauCeti.W1p.value v₀ :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ t * (TauCeti.W1p.value v₀ : _ → ℝ) x :=
    fun t ↦ (Lp.coeFn_smul t (TauCeti.W1p.value v₀)).mono fun _ hx ↦
      hx.trans (by rw [Pi.smul_apply, smul_eq_mul])
  have hUtm_u := hUr_s.1.mono fun t ht ↦ (EventuallyEq.of_eq (congrArg
    (fun q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦ (q : _ → ℝ))
    ht)).trans (hsm t)
  have huH1_u := huH1_ae.mono fun t ht ↦ (EventuallyEq.of_eq (congrArg
    (fun q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦ (q : _ → ℝ))
    ((congrArg TauCeti.W1p.value ht).trans (by
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply])))).trans (hsm t)
  rcases isWeakNeumannHeatSolution_of_bochnerH1 hΩ_bdd (zero_lt_one : (0 : ℝ) < 1) hw_l2
      ((Lp.memLp fw).integrable Fact.out) hUr_s.2.2 hUtm_u huH1_u
      (fun ψ hψ _ ↦ elliptic_ramp_hslice hΩ_bdd v₀ v₀p g₀ fw hUr.choose uH1
        hUr_s.2.1 huH1_ae hv_ae hfw_ae hell ψ hψ) with
    ⟨hT', hκ', hu', huH1', -, hf', hid⟩
  have h0_l1 : Integrable (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2) : _ → ℝ)
      (volume.restrict ↑Ω) :=
    (Lp.memLp (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2))).integrable Fact.out
  have h0p : TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2) = 0 := by
    rw [← TauCeti.Wkp.valueL_apply, map_zero]
  have h0p_ae : (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      (0 : EuclideanSpace ℝ (Fin N) → ℝ) :=
    (EventuallyEq.of_eq (congrArg
      (fun q : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) ↦ (q : _ → ℝ))
      h0p)).trans (Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
  refine ⟨uH1, ⟨hT', hκ', hu', huH1', h0_l1, hf', fun φ hφ hφT ψ hψ hψ_cpt ↦ ?_⟩⟩
  have hz : ∫ x in ↑Ω, (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume Ω p 2) : _ → ℝ) x * ψ x =
      ∫ x in ↑Ω, ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℝ) x *
        ψ x :=
    (integral_eq_zero_of_ae (h0p_ae.mono fun _ hx ↦ by rw [hx, Pi.zero_apply, zero_mul])).trans
      (integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun _ hx ↦ by
        rw [hx, Pi.zero_apply, zero_mul])).symm
  exact (congrArg (fun r : ℝ ↦ _ - _ * r + _) hz).trans (hid φ hφ hφT ψ hψ hψ_cpt)

private lemma elliptic_wkp_extract {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p < ⊤) {C_par K_t : ℝ} (hC_par : 0 < C_par)
    (v₀ : TauCeti.W1p volume Ω 2)
    (v₀p g₀ : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (fw : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) 1))
    (hv_ae : (TauCeti.W1p.value v₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] v₀p)
    (hfw_norm : ‖fw‖ ≤ K_t * (‖v₀p‖ + ‖g₀‖))
    (hfw_ae : (fw : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω 1]
      fun z ↦ (v₀p : _ → ℝ) z.1 + z.2 * (g₀ : _ → ℝ) z.1)
    (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) 1)))
    (U_tm : BochnerW1p 1 p (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (u_cyl v_dt : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) 1))
    (hsol : IsStrongNeumannLpSolution Ω 1 1 p 0 fw ⟨U_sp, U_tm, u_cyl, v_dt⟩)
    (hu_cyl_ae : (u_cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω 1]
      fun z ↦ z.2 * (TauCeti.W1p.value v₀ : _ → ℝ) z.1)
    (hbd : ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C_par * (‖(0 : TauCeti.Wkp volume Ω p 2)‖ + ‖fw‖)) :
    ∃! V₀ : TauCeti.Wkp volume Ω p 2,
      TauCeti.Wkp.value 2 V₀ = v₀p ∧
      IsNeumannCompatibleW2p Ω p V₀ ∧
      wkpWeakLaplacian V₀ = -g₀ ∧
      ‖V₀‖ ≤ (2 * (4 / 1 : ℝ) ^ (1 / p.toReal) * C_par * K_t) * (‖v₀p‖ + ‖g₀‖) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hfw_slice := slice_ae_of_ae_eq_parabolicCylinderMeasure hfw_ae
  have hcyl_w : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (fun x ↦ (u_cyl : _ → ℝ) (x, t)) =ᵐ[volume.restrict ↑Ω] fun x ↦ t * (v₀p : _ → ℝ) x :=
    (slice_ae_of_ae_eq_parabolicCylinderMeasure hu_cyl_ae).mono fun t ht ↦
      ht.trans (hv_ae.mono fun x hx ↦ congrArg (t * ·) hx)
  have hUtm_der : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), bochnerW1pDeriv U_tm t = v₀p := by
    obtain ⟨U_rampp, hUp_val, hUp_der, -⟩ := bochner_linear_ramp (T := 1) zero_lt_one p v₀p
    have hUtm_eq : U_tm = U_rampp := TauCeti.WeakDerivStep.ext <| Lp.ext <| by
      filter_upwards [hsol.2.1, hcyl_w, hUp_val] with t h1 h2 h3
      rw [← bochnerW1pValue_def, ← bochnerW1pValue_def, h3]
      exact Lp.ext (h1.trans (h2.trans (Lp.coeFn_smul t v₀p).symm))
    rw [hUtm_eq]; exact hUp_der
  have hall : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      TauCeti.Wkp.value 2 (U_sp t) = t • v₀p ∧
      IsNeumannCompatibleW2p Ω p (U_sp t) ∧ wkpWeakLaplacian (U_sp t) = (-t) • g₀ := by
    filter_upwards [hsol.1, hcyl_w, hsol.2.2.2.2.1, hsol.2.2.2.2.2, hUtm_der, hfw_slice]
      with t hsp hcw hnc hpde hdt hf_t
    rw [hdt, one_smul] at hpde
    have hv : TauCeti.Wkp.value 2 (U_sp t) = t • v₀p :=
      Lp.ext (hsp.trans (hcw.trans (Lp.coeFn_smul t v₀p).symm))
    have hsub : v₀p - wkpWeakLaplacian (U_sp t) = v₀p + t • g₀ := Lp.ext (by
      filter_upwards [hpde, hf_t, Lp.coeFn_add v₀p (t • g₀), Lp.coeFn_smul t g₀]
        with x h1 h2 h3 h4; rw [h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul])
    have hlap : wkpWeakLaplacian (U_sp t) = (-t) • g₀ := by
      have h := congrArg (fun q ↦ v₀p - q) hsub
      rw [sub_sub_cancel, sub_add_cancel_left, ← neg_smul] at h; exact h
    exact ⟨hv, hnc, hlap⟩
  obtain ⟨t_s, ht_mem, ⟨ht_v, ht_nc, ht_lap⟩, ht_norm⟩ :=
    exists_good_slice_upper_half zero_lt_one hpt U_sp _ hall
  have ht_pos : 0 < t_s := by linarith [ht_mem.1]
  have hV₀_val : TauCeti.Wkp.value 2 (t_s⁻¹ • U_sp t_s) = v₀p := by
    rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply, ht_v,
      inv_smul_smul₀ ht_pos.ne']
  have hV₀_lap : wkpWeakLaplacian (t_s⁻¹ • U_sp t_s) = -g₀ := by
    rw [wkpWeakLaplacian_smul, ht_lap, smul_smul,
      show t_s⁻¹ * -t_s = -1 by field_simp [ht_pos.ne'], neg_one_smul]
  have hV₀_norm : ‖t_s⁻¹ • U_sp t_s‖ ≤
      (2 * (4 / 1 : ℝ) ^ (1 / p.toReal) * C_par * K_t) * (‖v₀p‖ + ‖g₀‖) := by
    have h0n : ‖(0 : TauCeti.Wkp volume Ω p 2)‖ = 0 := norm_zero
    have hbd' : ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C_par * ‖fw‖ :=
      hbd.trans_eq (congrArg (C_par * ·) (by rw [h0n, zero_add]))
    have hsp_le : ‖U_sp‖ ≤ C_par * (K_t * (‖v₀p‖ + ‖g₀‖)) :=
      (by linarith [hbd', norm_nonneg U_tm, norm_nonneg v_dt] : ‖U_sp‖ ≤ C_par * ‖fw‖).trans
        (mul_le_mul_of_nonneg_left hfw_norm hC_par.le)
    have hinv : t_s⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ht_pos zero_lt_two]; linarith [ht_mem.1]
    calc ‖t_s⁻¹ • U_sp t_s‖ = t_s⁻¹ * ‖U_sp t_s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      _ ≤ 2 * ((4 / 1 : ℝ) ^ (1 / p.toReal) * (C_par * (K_t * (‖v₀p‖ + ‖g₀‖)))) :=
        mul_le_mul hinv (ht_norm.trans (mul_le_mul_of_nonneg_left hsp_le (by positivity)))
          (norm_nonneg _) zero_le_two
      _ = (2 * (4 / 1 : ℝ) ^ (1 / p.toReal) * C_par * K_t) * (‖v₀p‖ + ‖g₀‖) := by ring
  exact ⟨t_s⁻¹ • U_sp t_s, ⟨hV₀_val, isNeumannCompatibleW2p_smul t_s⁻¹ ht_nc,
    hV₀_lap, hV₀_norm⟩, fun W₀ hW₀ ↦ TauCeti.Wkp.ext 2 (hW₀.1.trans hV₀_val.symm)⟩

/-- Elliptic homogeneous Neumann `W^{2,p}(Ω)` regularity bootstrap from parabolic maximal `L^p`
regularity: any weak elliptic Neumann solution `v₀ ∈ H¹(Ω)` with `v₀ = v₀p ∈ L^p(Ω)` and forcing
`g₀ ∈ L^p(Ω)` lifts uniquely to `V₀ ∈ W^{2,p}(Ω)` with `IsNeumannCompatibleW2p Ω p V₀`,
`wkpWeakLaplacian V₀ = -g₀`, and `‖V₀‖ ≤ C_ell (‖v₀p‖ + ‖g₀‖)`. -/
theorem existsUnique_wkp_two_of_elliptic_neumann {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C_ell : ℝ, 0 < C_ell ∧
      ∀ (v₀ : TauCeti.W1p volume Ω 2)
        (v₀p g₀ : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))),
        ((TauCeti.W1p.value v₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] v₀p) →
        (∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
          ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient v₀ x) (gradient ψ x) =
            ∫ x in ↑Ω, (g₀ : _ → ℝ) x * ψ x) →
        ∃! V₀ : TauCeti.Wkp volume Ω p 2,
          TauCeti.Wkp.value 2 V₀ = v₀p ∧
          IsNeumannCompatibleW2p Ω p V₀ ∧
          wkpWeakLaplacian V₀ = -g₀ ∧
          ‖V₀‖ ≤ C_ell * (‖v₀p‖ + ‖g₀‖) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded 1
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hm :=
    lsu_parabolicNeumann_lp_regularity hN hΩ (T := 1) (κ := 1) zero_lt_one zero_lt_one hp1 hpt
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  have hid_p : MemLp (fun t : ℝ ↦ t) p ν :=
    continuous_id.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self p
  have h1_p : MemLp (fun _ : ℝ ↦ (1 : ℝ)) p ν := memLp_const 1
  let K_t : ℝ := max (lpNorm (fun _ : ℝ ↦ (1 : ℝ)) p ν) (lpNorm (fun t : ℝ ↦ t) p ν) + 1
  refine ⟨2 * (4 / 1 : ℝ) ^ (1 / p.toReal) * hm.choose * K_t, by
    have hC_par : 0 < hm.choose := hm.choose_spec.1
    have hnn : 0 ≤ max (lpNorm (fun _ : ℝ ↦ (1 : ℝ)) p ν) (lpNorm (fun t : ℝ ↦ t) p ν) :=
      le_max_of_le_left ENNReal.toReal_nonneg
    positivity, fun v₀ v₀p g₀ hv_ae hell ↦ ?_⟩
  have hf1 := memLp_prod_mul_of_ne_top (T := 1) hp0 hpt.ne h1_p (Lp.memLp v₀p)
  have hf2 := memLp_prod_mul_of_ne_top (T := 1) hp0 hpt.ne hid_p (Lp.memLp g₀)
  let fw : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) 1) :=
    hf1.1.toLp _ + hf2.1.toLp _
  have hfw_norm : ‖fw‖ ≤ K_t * (‖v₀p‖ + ‖g₀‖) := by
    have hnn1 : lpNorm (fun _ : ℝ ↦ (1 : ℝ)) p ν ≤ K_t := (le_max_left _ _).trans (by linarith)
    have hnn2 : lpNorm (fun t : ℝ ↦ t) p ν ≤ K_t := (le_max_right _ _).trans (by linarith)
    calc ‖fw‖ ≤ ‖hf1.1.toLp _‖ + ‖hf2.1.toLp _‖ := norm_add_le _ _
      _ = lpNorm (fun _ : ℝ ↦ (1 : ℝ)) p ν * ‖v₀p‖ + lpNorm (fun t : ℝ ↦ t) p ν * ‖g₀‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp, ← lpNorm, ← lpNorm, hf1.2, hf2.2,
          Lp.norm_def v₀p, Lp.norm_def g₀]; rfl
      _ ≤ K_t * ‖v₀p‖ + K_t * ‖g₀‖ := add_le_add
        (mul_le_mul_of_nonneg_right hnn1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hnn2 (norm_nonneg _))
      _ = K_t * (‖v₀p‖ + ‖g₀‖) := by ring
  have hfw_ae : (fw : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω 1]
      fun z ↦ (v₀p : _ → ℝ) z.1 + z.2 * (g₀ : _ → ℝ) z.1 := by
    filter_upwards [Lp.coeFn_add (hf1.1.toLp _) (hf2.1.toLp _), hf1.1.coeFn_toLp, hf2.1.coeFn_toLp]
      with z h1 h2 h3; rw [h1, Pi.add_apply, h2, h3, one_mul]
  have hramp := elliptic_ramp_isWeakSolution hΩ.isBounded v₀ v₀p g₀ fw hv_ae hfw_ae hell
  have h1 := hm.choose_spec.2 0 fw _ hramp.choose
    (isNeumannCompatibleW2p_zero Ω p) hramp.choose_spec
  have h2 := h1.choose_spec
  have h3 := h2.choose_spec
  have h4 := h3.choose_spec
  exact elliptic_wkp_extract hΩ.isBounded hpt hm.choose_spec.1 v₀ v₀p g₀ fw hv_ae hfw_norm hfw_ae
    h1.choose h2.choose h3.choose h4.choose h4.choose_spec.1 h4.choose_spec.2.1 h4.choose_spec.2.2

/-! ### De Giorgi–Moser corollaries -/

/-- Pointwise `MemLp` and `lpNorm` elimination corollary of `lsu_parabolicNeumann_moser_linfty`. -/
theorem memLp_top_of_parabolicNeumannMoser {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
        (uLinftyL2 : Lp
          (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
          ⊤ (volume.restrict (Ioo (0 : ℝ) T)))
        (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))),
        MemLp u₀ ⊤ (volume.restrict ↑Ω) →
        MemLp F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T) →
        IsWeakDampedNeumannSolution Ω T κ u₀ β F u uLinftyL2 uH1 →
        MemLp u ⊤ (parabolicCylinderMeasure ↑Ω T) ∧
          lpNorm u ⊤ (parabolicCylinderMeasure ↑Ω T) ≤
            C * (lpNorm u₀ ⊤ (volume.restrict ↑Ω) +
              lpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T)) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  obtain ⟨C, hC, hreg⟩ := lsu_parabolicNeumann_moser_linfty hN hΩ hT hκ hq
  have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    have hq1 : 1 ≤ q := by linarith [four_le_lsuMoserThreshold N]
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
  refine ⟨C, hC, fun u₀ β F u uLinftyL2 uH1 hu₀ hF hwk ↦ ?_⟩
  have hwk0 := isWeakDampedNeumannSolution_iff.mp hwk
  let u₀_lp := hu₀.toLp u₀; let F_lp := hF.toLp F
  have hwk' : IsWeakDampedNeumannSolution Ω T κ u₀_lp β F_lp u uLinftyL2 uH1 := by
    refine isWeakDampedNeumannSolution_iff.mpr
      ⟨hwk0.1, hwk0.2.1, hwk0.2.2.1, hwk0.2.2.2.1, hwk0.2.2.2.2.1,
        hwk0.2.2.2.2.2.1, hwk0.2.2.2.2.2.2.1,
        (Lp.memLp u₀_lp).integrable le_top, (Lp.memLp F_lp).integrable h1_le_q,
        fun φ hφ hφT ψ hψ ↦ ?_⟩
    rw [integral_congr_ae (hu₀.coeFn_toLp.mono fun x hx ↦ congrArg (· * ψ x) hx),
      integral_congr_ae (hF.coeFn_toLp.mono fun z hz ↦ congrArg (· * ψ z.1 * φ z.2) hz)]
    exact hwk0.2.2.2.2.2.2.2.2.2 φ hφ hφT ψ hψ
  obtain ⟨u_top, hu_ae, hu_bd⟩ := hreg u₀_lp β F_lp u uLinftyL2 uH1 hwk'
  refine ⟨(Lp.memLp u_top).ae_eq hu_ae, ?_⟩
  rw [lpNorm, eLpNorm_congr_ae hu_ae.symm, ← Lp.norm_def, lpNorm, lpNorm,
    ← Lp.norm_toLp u₀ hu₀, ← Lp.norm_toLp F hF]
  exact hu_bd

/-- Time-differentiated De Giorgi–Moser `L^∞` estimate: combining
`isWeakDampedNeumannSolution_of_time_diff` with `memLp_top_of_parabolicNeumannMoser` bounds the
time derivative `u = ∂_t ρ` in `L^∞(Q_T)` directly from `κ⁻¹ (Δ_w ρ₀ + G₀) ∈ L^∞(Ω)` and
`F ∈ L^q(Q_T)`. -/
theorem memLp_top_of_time_diff_neumannMoser {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ q : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hq : lsuMoserThreshold N < q)
    {ρ₀ : TauCeti.Wkp volume Ω 2 2} (hρ₀_compat : IsNeumannCompatibleW2p Ω 2 ρ₀)
    {ρ_sp : BochnerW1p T 2 (TauCeti.W1p volume Ω 2)}
    (htr0_sp : bochnerW1pHasTraceZero ρ_sp (TauCeti.Wkp.firstOrder 1 ρ₀))
    {G₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hG₀_int : Integrable G₀ (volume.restrict ↑Ω))
    {G β F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hG_int : Integrable G (parabolicCylinderMeasure ↑Ω T))
    (hβ_nn : ∀ᵐ z ∂parabolicCylinderMeasure ↑Ω T, 0 ≤ β z)
    (hβu_int : Integrable (fun z ↦ β z * u z) (parabolicCylinderMeasure ↑Ω T))
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (hF_mem : MemLp F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T))
    (hu₀_mem : MemLp (fun x ↦ κ⁻¹ * ((wkpWeakLaplacian ρ₀ : _ → ℝ) x + G₀ x)) ⊤
      (volume.restrict ↑Ω))
    {uLinftyL2 : Lp (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) ⊤
      (volume.restrict (Ioo (0 : ℝ) T))}
    (hLinfty : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (uLinftyL2 t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hu_sp : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (bochnerW1pDeriv ρ_sp t) : _ → ℝ)
        =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hρ_eq : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        κ * (∫ x in ↑Ω, u (x, t) * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (bochnerW1pValue ρ_sp t) x)
            (gradient ψ x)) = ∫ x in ↑Ω, G (x, t) * ψ x)
    (hG_dt : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ →
        -(∫ z, G z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
            φ 0 * (∫ x in ↑Ω, G₀ x * ψ x) =
          ∫ z, (-β z * u z + F z) * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T) :
    ∃ C : ℝ, 0 < C ∧
      MemLp u ⊤ (parabolicCylinderMeasure ↑Ω T) ∧
      lpNorm u ⊤ (parabolicCylinderMeasure ↑Ω T) ≤
        C * (lpNorm (fun x ↦ κ⁻¹ * ((wkpWeakLaplacian ρ₀ : _ → ℝ) x + G₀ x)) ⊤
          (volume.restrict ↑Ω) +
          lpNorm F (ENNReal.ofReal q) (parabolicCylinderMeasure ↑Ω T)) := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ.isBounded T
  have h1_le_q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    have hq1 : 1 ≤ q := by linarith [four_le_lsuMoserThreshold N]
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by linarith)]
  obtain ⟨C, hC, hmoser⟩ := memLp_top_of_parabolicNeumannMoser hN hΩ hT hκ hq
  have hwk := isWeakDampedNeumannSolution_of_time_diff hΩ.isBounded hT hκ.ne' hρ₀_compat htr0_sp
    hG₀_int hG_int hβ_nn hβu_int hu_l2 (hF_mem.integrable h1_le_q) hLinfty hu_sp hρ_eq hG_dt
  obtain ⟨hm, hbd⟩ := hmoser _ β F u uLinftyL2 (bochnerW1pDeriv ρ_sp) hu₀_mem hF_mem hwk
  exact ⟨C, hC, hm, hbd⟩

end TauCeti.PDE
