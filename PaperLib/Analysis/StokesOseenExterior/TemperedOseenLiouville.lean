module

public import PaperLib.Analysis.StokesOseenExterior.TorusSpace

import PaperLib.Analysis.StokesOseenExterior.TemperedOseenCore
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Time-Periodic Torus-Space Oseen Liouville Theorems

This module establishes the time-periodic torus-space Liouville uniqueness theorems for the
homogeneous modified Oseen system on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$
(`IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p`), via temporal Fourier-mode
decomposition (`fourierCoeff` on `AddCircle T`) and the Euclidean tempered elliptic Liouville
theorems from `TemperedOseenCore`.

## Main declarations

* `TauCeti.PDE.bruhat_torus_oseen_liouville_lq`: for a homogeneous modified time-periodic Oseen
  solution with weak time/spatial derivatives $(W_t, D^2 u, \partial_1 u) \in L^q$, all of
  $W_t$, $D^2 u$, $\partial_1 u$, and $\nabla \mathfrak{p}$ vanish almost everywhere.
* `TauCeti.PDE.bruhat_torus_oseen_liouville_mixed`: for a homogeneous modified time-periodic Oseen
  solution with $u = u_1 + u_2 \in L^1(\mathbb{T}_{\mathcal{T}}; L^{r_0}(\mathbb{R}^3)) +
  L^1(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$, $u = 0$ a.e. and
  $\mathfrak{p}(t, x) = d(t)$ a.e. for a purely time-dependent function $d$.
-/

public section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set
open scoped ContDiff Distributions ENNReal Laplacian LineDeriv Real SchwartzMap Topology

/-! ### Temporal Fourier Modes and Torus-Space $L^p$ Transfer -/

section TimeModes

private noncomputable def timeMode (T : ℝ) [Fact (0 < T)]
    (g : AddCircle T × Euclid3 → ℂ) (k : ℤ) (x : Euclid3) : ℂ :=
  fourierCoeff (fun t ↦ g (t, x)) k

private lemma timeMode_apply {T : ℝ} [Fact (0 < T)] (g : AddCircle T × Euclid3 → ℂ)
    (k : ℤ) (x : Euclid3) :
    timeMode T g k x =
      ∫ t : AddCircle T, fourier (-k) t * g (t, x) ∂(@AddCircle.haarAddCircle T _) := rfl

private lemma locallyIntegrable_piLp_coord_torus {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → PiLp 2 fun _ : ι ↦ ℂ}
    (hu : LocallyIntegrable u (torusSpaceMeasure T)) (i : ι) :
    LocallyIntegrable (fun z ↦ u z i) (torusSpaceMeasure T) :=
  hu.mono ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (u z) i)

private lemma memLp_piLp_coord_torus {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0 < T)]
    {p : ℝ≥0∞} {u : AddCircle T × Euclid3 → PiLp 2 fun _ : ι ↦ ℂ}
    (hu : MemLp u p (torusSpaceMeasure T)) (i : ι) :
    MemLp (fun z ↦ u z i) p (torusSpaceMeasure T) :=
  hu.norm.mono' ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (u z) i)

private lemma integrable_fourier_mul_of_integrable {T : ℝ} [Fact (0 < T)]
    {ν : Measure Euclid3} {g : AddCircle T × Euclid3 → ℂ}
    (hg : Integrable g ((@AddCircle.haarAddCircle T _).prod ν)) (k : ℤ) :
    Integrable (fun z : AddCircle T × Euclid3 ↦ fourier (-k) z.1 * g z)
      ((@AddCircle.haarAddCircle T _).prod ν) :=
  hg.norm.mono'
    ((((fourier (T := T) (-k)).continuous.comp continuous_fst).aestronglyMeasurable).mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])

private lemma locallyIntegrable_timeMode_of_locallyIntegrable {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T))
    (k : ℤ) :
    LocallyIntegrable (timeMode T g k) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hprod : Integrable g ((@AddCircle.haarAddCircle T _).prod (volume.restrict K)) := by
    have h1 := hg.integrableOn_isCompact (isCompact_univ.prod hK)
    rwa [IntegrableOn, torusSpaceMeasure_def, ← Measure.prod_restrict,
      Measure.restrict_univ] at h1
  exact (integrable_fourier_mul_of_integrable hprod k).integral_prod_right

private lemma ae_integrable_time_slice_of_locallyIntegrable {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T)) :
    ∀ᵐ x ∂volume, Integrable (fun t ↦ g (t, x)) (@AddCircle.haarAddCircle T _) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure Euclid3)),
    ← iUnion_closedBall_nat (0 : Euclid3), ae_restrict_iUnion_iff]
  intro m
  have h1 := hg.integrableOn_isCompact (isCompact_univ.prod (isCompact_closedBall 0 (m : ℝ)))
  rw [IntegrableOn, torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ] at h1
  exact h1.prod_left_ae

private lemma ae_eq_zero_of_forall_timeMode_ae_eq_zero {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T))
    (hzero : ∀ k : ℤ, timeMode T g k =ᵐ[volume] 0) :
    g =ᵐ[torusSpaceMeasure T] 0 := by
  set g' : AddCircle T × Euclid3 → ℂ := hg.aestronglyMeasurable.mk g
  have hg_eq : g =ᵐ[torusSpaceMeasure T] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hslice_eq : ∀ᵐ x ∂volume,
      (fun t ↦ g (t, x)) =ᵐ[@AddCircle.haarAddCircle T _] (fun t ↦ g' (t, x)) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure Euclid3))
        (ν := (@AddCircle.haarAddCircle T _))).quasiMeasurePreserving.ae hg_eq)
  have hslice_zero : ∀ᵐ x ∂volume, ∀ᵐ t ∂(@AddCircle.haarAddCircle T _), g' (t, x) = 0 := by
    filter_upwards [ae_integrable_time_slice_of_locallyIntegrable (hg.congr hg_eq),
      hslice_eq, ae_all_iff.mpr hzero] with x hx_int hx_eq hx_modes
    exact hx_int.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun k ↦ by
      rw [← fourierCoeff_congr_ae hx_eq]; exact hx_modes k
  have hprod_swap : ∀ᵐ p ∂(volume.prod (@AddCircle.haarAddCircle T _)), g' p.swap = 0 :=
    (Measure.ae_prod_iff_ae_ae
      ((hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_swap)
        (measurableSet_singleton (0 : ℂ)))).mpr hslice_zero
  exact hg_eq.trans (((Measure.measurePreserving_swap (μ := (@AddCircle.haarAddCircle T _))
    (ν := (volume : Measure Euclid3))).quasiMeasurePreserving.ae hprod_swap).mono fun _ hz ↦ hz)

private lemma lintegral_ofReal_lpNorm_lt_top {E : Type*} [NormedAddCommGroup E]
    {T r : ℝ} [Fact (0 < T)] {w : AddCircle T × Euclid3 → E}
    (hw : MemMixedTorusSpaceLp T 1 r w) :
    ∫⁻ t, ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
      ∂(@AddCircle.haarAddCircle T _) < ⊤ := by
  have h1 := hw.2.2.eLpNorm_lt_top
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hw.2.2.aestronglyMeasurable] at h1
  exact lt_of_eq_of_lt (lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal lpNorm_nonneg).symm) h1

private lemma enorm_timeMode_le {T : ℝ} [Fact (0 < T)] (w : AddCircle T × Euclid3 → ℂ)
    (k : ℤ) (x : Euclid3) :
    ‖timeMode T w k x‖ₑ ≤ ∫⁻ t, ‖w (t, x)‖ₑ ∂(@AddCircle.haarAddCircle T _) := by
  rw [timeMode_apply]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t ↦ ?_)
  rw [eNorm_mul, fourier_apply, eNorm_eq_nnNorm, Circle.nnNorm_coe, ENNReal.coe_one, one_mul]

private lemma locallyIntegrable_of_memMixedTorusSpaceLp {E : Type*} [NormedAddCommGroup E]
    {T r : ℝ} [Fact (0 < T)] (hr : 1 ≤ r) {w : AddCircle T × Euclid3 → E}
    (hw : MemMixedTorusSpaceLp T 1 r w) :
    LocallyIntegrable w (torusSpaceMeasure T) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  set S : Set Euclid3 := Prod.snd '' K
  have hK_sub : K ⊆ Set.univ ×ˢ S := fun z hz ↦ ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  refine IntegrableOn.mono_set ?_ hK_sub
  rw [IntegrableOn, torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
  have hw_meas : AEStronglyMeasurable w
      ((@AddCircle.haarAddCircle T _).prod (volume.restrict S)) :=
    hw.1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ⟨hw_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hw_meas.eNorm]
  set C : ℝ≥0∞ := volume S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal r).toReal)
  have hC_ne_top : C ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (hK.image continuous_snd).measure_lt_top.ne
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal hr0.le, div_one]
    linarith [(div_le_one hr0).mpr hr]
  have hslice_le : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      (∫⁻ x in S, ‖w (t, x)‖ₑ ∂volume) ≤
        ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) * C := by
    filter_upwards [hw.2.1] with t ht
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S) hr1
      (ht.aestronglyMeasurable.restrict (s := S))
    rw [eLpNorm_one_eq_lintegral_eNorm (ht.aestronglyMeasurable.restrict (s := S)),
      Measure.restrict_apply_univ] at h1
    refine h1.trans (mul_le_mul' ?_ le_rfl)
    calc eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) (volume.restrict S)
        ≤ eLpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) := by
          rw [← toReal_eLpNorm, ENNReal.ofReal_toReal ht.eLpNorm_lt_top.ne]
  calc ∫⁻ t, ∫⁻ x in S, ‖w (t, x)‖ₑ ∂volume ∂(@AddCircle.haarAddCircle T _)
      ≤ ∫⁻ t, ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) * C
          ∂(@AddCircle.haarAddCircle T _) := lintegral_mono_ae hslice_le
    _ = (∫⁻ t, ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
          ∂(@AddCircle.haarAddCircle T _)) * C :=
        lintegral_mul_const'' C
          (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
            hw.2.2.aestronglyMeasurable.aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top (lintegral_ofReal_lpNorm_lt_top hw) hC_ne_top.lt_top

private lemma memLp_timeMode_of_memMixedTorusSpaceLp {T r : ℝ} [Fact (0 < T)] (hr : 1 ≤ r)
    {w : AddCircle T × Euclid3 → ℂ} (hw : MemMixedTorusSpaceLp T 1 r w) (k : ℤ) :
    MemLp (timeMode T w k) (ENNReal.ofReal r) volume := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hmeas_tm : AEStronglyMeasurable (timeMode T w k) volume :=
    (locallyIntegrable_timeMode_of_locallyIntegrable
      (locallyIntegrable_of_memMixedTorusSpaceLp hr hw) k).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas_tm,
    ENNReal.toReal_ofReal hr0.le]
  have hF_meas : AEMeasurable (Function.uncurry fun x t ↦ ‖w (t, x)‖ₑ)
      (volume.prod (@AddCircle.haarAddCircle T _)) :=
    hw.1.eNorm.comp_quasiMeasurePreserving (Measure.measurePreserving_swap
      (μ := (volume : Measure Euclid3))
      (ν := (@AddCircle.haarAddCircle T _))).quasiMeasurePreserving
  have hslice_eq : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      (∫⁻ x, ‖w (t, x)‖ₑ ^ r ∂volume) ^ (1 / r) =
        ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume) := by
    filter_upwards [hw.2.1] with t ht
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      ht.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hr0.le] at h1
    rw [← h1, ← toReal_eLpNorm, ENNReal.ofReal_toReal ht.eLpNorm_lt_top.ne]
  calc (∫⁻ x, ‖timeMode T w k x‖ₑ ^ r ∂volume) ^ (1 / r)
      ≤ (∫⁻ x, (∫⁻ t, ‖w (t, x)‖ₑ ∂(@AddCircle.haarAddCircle T _)) ^ r
          ∂volume) ^ (1 / r) :=
        ENNReal.rpow_le_rpow
          (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (enorm_timeMode_le w k x) hr0.le)
          (by positivity)
    _ ≤ ∫⁻ t, (∫⁻ x, ‖w (t, x)‖ₑ ^ r ∂volume) ^ (1 / r)
          ∂(@AddCircle.haarAddCircle T _) := TauCeti.lintegral_Lp_lintegral_le hF_meas hr
    _ = ∫⁻ t, ENNReal.ofReal (lpNorm (fun x ↦ w (t, x)) (ENNReal.ofReal r) volume)
          ∂(@AddCircle.haarAddCircle T _) := lintegral_congr_ae hslice_eq
    _ < ⊤ := lintegral_ofReal_lpNorm_lt_top hw

private lemma memLp_timeMode_of_memLp {T q : ℝ} [Fact (0 < T)] (hq : 1 ≤ q)
    {w : AddCircle T × Euclid3 → ℂ} (hw : MemLp w (ENNReal.ofReal q) (torusSpaceMeasure T))
    (k : ℤ) :
    MemLp (timeMode T w k) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hmeas_tm : AEStronglyMeasurable (timeMode T w k) volume :=
    (locallyIntegrable_timeMode_of_locallyIntegrable
      (hw.locallyIntegrable hq1) k).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hmeas_tm,
    ENNReal.toReal_ofReal hq0.le]
  have hpoint_le : ∀ᵐ x ∂volume,
      ‖timeMode T w k x‖ₑ ^ q ≤
        ∫⁻ t, ‖w (t, x)‖ₑ ^ q ∂(@AddCircle.haarAddCircle T _) := by
    filter_upwards [ae_integrable_time_slice_of_locallyIntegrable (hw.locallyIntegrable hq1)]
      with x hx_int
    have hx := hx_int.aestronglyMeasurable
    have h2 := eLpNorm_le_eLpNorm_of_exponent_le (f := fun t ↦ w (t, x))
      (μ := (@AddCircle.haarAddCircle T _)) hq1
    rw [eLpNorm_one_eq_lintegral_eNorm hx,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hx,
      ENNReal.toReal_ofReal hq0.le] at h2
    calc ‖timeMode T w k x‖ₑ ^ q
        ≤ ((∫⁻ t, ‖w (t, x)‖ₑ ^ q ∂(@AddCircle.haarAddCircle T _)) ^ (1 / q)) ^ q :=
          ENNReal.rpow_le_rpow ((enorm_timeMode_le w k x).trans h2) hq0.le
      _ = ∫⁻ t, ‖w (t, x)‖ₑ ^ q ∂(@AddCircle.haarAddCircle T _) := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hlt : ∫⁻ z, ‖w z‖ₑ ^ q ∂(torusSpaceMeasure T) < ⊤ := by
    have h1 := hw.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hw.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at h1
    by_contra hge
    rw [eq_top_iff.mpr (not_lt.mp hge), ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)] at h1
    exact lt_irrefl ⊤ h1
  calc (∫⁻ x, ‖timeMode T w k x‖ₑ ^ q ∂volume) ^ (1 / q)
      ≤ (∫⁻ x, ∫⁻ t, ‖w (t, x)‖ₑ ^ q ∂(@AddCircle.haarAddCircle T _)
          ∂volume) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono_ae hpoint_le) (by positivity)
    _ = (∫⁻ z, ‖w z‖ₑ ^ q ∂(torusSpaceMeasure T)) ^ (1 / q) := by
        rw [torusSpaceMeasure_def,
          lintegral_prod_symm _ (hw.aestronglyMeasurable.eNorm.pow_const q)]
    _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memMixedTorusSpaceLp_piLp_coord {T ρ : ℝ} [Fact (0 < T)] (hρ : 1 ≤ ρ)
    {w : AddCircle T × Euclid3 → Vec3C} (hw : MemMixedTorusSpaceLp T 1 ρ w) (j : Fin 3) :
    MemMixedTorusSpaceLp T 1 ρ (fun z ↦ w z j) := by
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hρ)).ne'
  have hcoord_meas : AEStronglyMeasurable (fun z ↦ w z j) (torusSpaceMeasure T) :=
    (PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable hw.1
  have hslice_mem : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
      MemLp (fun x ↦ w (t, x) j) (ENNReal.ofReal ρ) volume :=
    hw.2.1.mono fun t ht ↦ ht.norm.mono'
      ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable ht.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ PiLp.norm_apply_le (w (t, x)) j)
  refine ⟨hcoord_meas, hslice_mem, hw.2.2.mono' ?_ ?_⟩
  · have hle : ∀ᵐ t ∂(@AddCircle.haarAddCircle T _),
        eLpNorm (fun x ↦ w (t, x) j) (ENNReal.ofReal ρ) volume =
          (∫⁻ x, ‖w (t, x) j‖ₑ ^ (ENNReal.ofReal ρ).toReal ∂volume) ^
            (1 / (ENNReal.ofReal ρ).toReal) :=
      hslice_mem.mono fun t ht ↦
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top ht.aestronglyMeasurable
    exact (((hcoord_meas.eNorm.pow_const _).lintegral_prod_right'.pow_const _).congr
      (hle.mono fun _ h ↦ h.symm)).ennreal_toReal.aestronglyMeasurable
  · filter_upwards [hw.2.1, hslice_mem] with t ht htj
    rw [Real.norm_of_nonneg lpNorm_nonneg]
    exact ENNReal.toReal_mono ht.eLpNorm_lt_top.ne
      (eLpNorm_mono htj.aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (w (t, x)) j)

end TimeModes

/-! ### Separated Periodic Test Functions and Fourier-Mode Pairing -/

section SeparatedTests

private noncomputable def cosMode (T : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  Real.cos (2 * π * (k : ℝ) / T * t)

private noncomputable def sinMode (T : ℝ) (k : ℤ) (t : ℝ) : ℝ :=
  -Real.sin (2 * π * (k : ℝ) / T * t)

private lemma contDiff_cosMode (T : ℝ) (k : ℤ) : ContDiff ℝ ∞ (cosMode T k) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma contDiff_sinMode (T : ℝ) (k : ℤ) : ContDiff ℝ ∞ (sinMode T k) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

private lemma periodic_cosMode {T : ℝ} [hT : Fact (0 < T)] (k : ℤ) (t : ℝ) :
    cosMode T k (t + T) = cosMode T k t := by
  have hT0 : T ≠ 0 := hT.out.ne'
  rw [cosMode, cosMode, show 2 * π * (k : ℝ) / T * (t + T) =
    2 * π * (k : ℝ) / T * t + (k : ℝ) * (2 * π) by field_simp, Real.cos_add_int_mul_two_pi]

private lemma periodic_sinMode {T : ℝ} [hT : Fact (0 < T)] (k : ℤ) (t : ℝ) :
    sinMode T k (t + T) = sinMode T k t := by
  have hT0 : T ≠ 0 := hT.out.ne'
  rw [sinMode, sinMode, show 2 * π * (k : ℝ) / T * (t + T) =
    2 * π * (k : ℝ) / T * t + (k : ℝ) * (2 * π) by field_simp, Real.sin_add_int_mul_two_pi]

private lemma deriv_cosMode (T : ℝ) (k : ℤ) (t : ℝ) :
    deriv (cosMode T k) t = (2 * π * (k : ℝ) / T) * sinMode T k t := by
  have hd : HasDerivAt (cosMode T k) _ t :=
    (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul (2 * π * (k : ℝ) / T))
  rw [hd.deriv, sinMode]; ring

private lemma deriv_sinMode (T : ℝ) (k : ℤ) (t : ℝ) :
    deriv (sinMode T k) t = -(2 * π * (k : ℝ) / T) * cosMode T k t := by
  have hd : HasDerivAt (sinMode T k) _ t :=
    ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (2 * π * (k : ℝ) / T))).neg
  rw [hd.deriv, cosMode, id_eq]; ring

private lemma cosMode_add_I_sinMode {T : ℝ} (k : ℤ) (t : ℝ) :
    (cosMode T k t : ℂ) + Complex.I * (sinMode T k t : ℂ) =
      fourier (T := T) (-k) (t : AddCircle T) := by
  rw [fourier_coe_apply, show (2 * (π : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (t : ℂ) / (T : ℂ)) =
      ((-(2 * π * (k : ℝ) / T * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  dsimp only [cosMode, sinMode]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring

private def sepTest (a : ℝ → ℝ) (ψ : Euclid3 → ℝ) (p : ℝ × Euclid3) : ℝ :=
  a p.1 * ψ p.2

private lemma isPeriodicSpaceTimeTest_sepTest {T : ℝ} {a : ℝ → ℝ} {ψ : Euclid3 → ℝ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IsPeriodicSpaceTimeTest T (sepTest a ψ) := by
  obtain ⟨R, hRsub⟩ := hψ_cs.isCompact.isBounded.subset_ball (0 : Euclid3)
  refine ⟨(ha_cd.comp contDiff_fst).mul (hψ_cd.comp contDiff_snd),
    fun t x ↦ by simp only [sepTest, ha_per t],
    max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun t x hx ↦ ?_⟩
  have hnot : x ∉ tsupport ψ := fun hm ↦ by
    have hlt : ‖x‖ < R := by simpa [mem_ball_zero_iff] using hRsub hm
    linarith [le_max_left R 1]
  simp [sepTest, image_eq_zero_of_notMem_tsupport hnot]

private lemma timePartialSpaceTime_sepTest {a : ℝ → ℝ} {ψ : Euclid3 → ℝ}
    (ha_cd : ContDiff ℝ ∞ a) :
    timePartialSpaceTime (sepTest a ψ) = sepTest (deriv a) ψ := by
  ext ⟨t, x⟩; rw [timePartialSpaceTime_apply]
  exact (((ha_cd.differentiable (by simp) t).hasDerivAt).mul_const (ψ x)).deriv

private lemma partialDerivReal_const_mul (j : Fin 3) (c : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    partialDerivReal j (fun x ↦ c * ψ x) = fun x ↦ c * partialDerivReal j ψ x := by
  ext x; rw [partialDerivReal_apply, partialDerivReal_apply,
    ((hψ.differentiable (by simp) x).hasFDerivAt.const_mul c).fderiv]; rfl

private lemma partialDerivReal_add_fun (j : Fin 3) {ψ₁ ψ₂ : Euclid3 → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) :
    partialDerivReal j (fun x ↦ ψ₁ x + ψ₂ x) =
      fun x ↦ partialDerivReal j ψ₁ x + partialDerivReal j ψ₂ x := by
  ext x; rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply]
  change fderiv ℝ (ψ₁ + ψ₂) x (EuclideanSpace.single j 1) = _
  rw [((h₁.differentiable (by simp) x).hasFDerivAt.add
    (h₂.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl

private lemma contDiff_iterate_partialDerivReal (j : Fin 3) :
    ∀ (m : ℕ) {ψ : Euclid3 → ℝ}, ContDiff ℝ ∞ ψ →
      ContDiff ℝ ∞ ((partialDerivReal j)^[m] ψ)
  | 0, _, hψ => hψ
  | m + 1, _, hψ => by
      rw [Function.iterate_succ_apply']
      exact contDiff_partialDerivReal j (contDiff_iterate_partialDerivReal j m hψ)

private lemma iterate_partialDerivReal_const_mul (j : Fin 3) (c : ℝ) :
    ∀ (m : ℕ) {ψ : Euclid3 → ℝ}, ContDiff ℝ ∞ ψ →
      (partialDerivReal j)^[m] (fun x ↦ c * ψ x) =
        fun x ↦ c * (partialDerivReal j)^[m] ψ x
  | 0, _, _ => rfl
  | m + 1, ψ, hψ => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        iterate_partialDerivReal_const_mul j c m hψ,
        partialDerivReal_const_mul j c (contDiff_iterate_partialDerivReal j m hψ)]

private lemma multiIndexPartialDeriv_const_mul (α : Fin 3 → ℕ) (c : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    multiIndexPartialDeriv α (fun x ↦ c * ψ x) = fun x ↦ c * multiIndexPartialDeriv α ψ x := by
  have h2 := contDiff_iterate_partialDerivReal 2 (α 2) hψ
  rw [multiIndexPartialDeriv_def, multiIndexPartialDeriv_def,
    iterate_partialDerivReal_const_mul 2 c (α 2) hψ,
    iterate_partialDerivReal_const_mul 1 c (α 1) h2,
    iterate_partialDerivReal_const_mul 0 c (α 0) (contDiff_iterate_partialDerivReal 1 (α 1) h2)]

private lemma partialDerivReal_comm_multiIndex (m : Fin 3) (α : Fin 3 → ℕ)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    multiIndexPartialDeriv α (partialDerivReal m ψ) =
      partialDerivReal m (multiIndexPartialDeriv α ψ) := by
  rw [← multiIndexPartialDeriv_unitMultiIndex m ψ,
    ← multiIndexPartialDeriv_add α (unitMultiIndex m) hψ, add_comm,
    multiIndexPartialDeriv_add (unitMultiIndex m) α hψ, multiIndexPartialDeriv_unitMultiIndex]

private lemma spaceMultiPartialSpaceTime_sepTest (α : Fin 3 → ℕ) (a : ℝ → ℝ)
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    spaceMultiPartialSpaceTime α (sepTest a ψ) = sepTest a (multiIndexPartialDeriv α ψ) := by
  ext ⟨t, x⟩; rw [spaceMultiPartialSpaceTime_apply]
  exact congrFun (multiIndexPartialDeriv_const_mul α (a t) hψ) x

private lemma hasCompactSupport_finset_sum {ι β : Type*} [AddCommMonoid β]
    {s : Finset ι} {f : ι → Euclid3 → β} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) :=
  HasCompactSupport.of_support_subset_isCompact
    (s.isCompact_biUnion fun i hi ↦ (hf i hi).isCompact) fun x hx ↦ by
    by_contra hnot
    exact hx (Finset.sum_eq_zero fun i hi ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (Set.mem_biUnion hi hm))

private noncomputable def liftTest (T : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (q : AddCircle T × Euclid3) : ℂ :=
  (liftPeriodicSpaceTime T φ hφ.periodic q : ℂ)

private lemma liftTest_coe {T : ℝ} {φ : ℝ × Euclid3 → ℝ}
    (hφ : IsPeriodicSpaceTimeTest T φ) (t : ℝ) (x : Euclid3) :
    liftTest T φ hφ ((t : AddCircle T), x) = (φ (t, x) : ℂ) := by
  rw [liftTest, liftPeriodicSpaceTime_coe]

private lemma liftTest_congr {T : ℝ} {φ₁ φ₂ : ℝ × Euclid3 → ℝ}
    (h₁ : IsPeriodicSpaceTimeTest T φ₁) (h₂ : IsPeriodicSpaceTimeTest T φ₂)
    (heq : φ₁ = φ₂) (q : AddCircle T × Euclid3) :
    liftTest T φ₁ h₁ q = liftTest T φ₂ h₂ q := by
  rcases q with ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [liftTest_coe, liftTest_coe, heq]

private lemma sepTest_cos_test (T : ℝ) [Fact (0 < T)] (k : ℤ) {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IsPeriodicSpaceTimeTest T (sepTest (cosMode T k) ψ) :=
  isPeriodicSpaceTimeTest_sepTest (contDiff_cosMode T k) (periodic_cosMode k) hψ_cd hψ_cs

private lemma sepTest_sin_test (T : ℝ) [Fact (0 < T)] (k : ℤ) {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IsPeriodicSpaceTimeTest T (sepTest (sinMode T k) ψ) :=
  isPeriodicSpaceTimeTest_sepTest (contDiff_sinMode T k) (periodic_sinMode k) hψ_cd hψ_cs

private lemma sepTest_multi_test {T : ℝ} {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a)
    (ha_per : ∀ t, a (t + T) = a t) (α : Fin 3 → ℕ) {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    IsPeriodicSpaceTimeTest T (sepTest a (multiIndexPartialDeriv α ψ)) :=
  isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
    (contDiff_multiIndexPartialDeriv α hψ_cd) (hasCompactSupport_multiIndexPartialDeriv α hψ_cs)

private lemma integrable_loc_mul_real {h : Euclid3 → ℂ} (hloc : LocallyIntegrable h volume)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) :
    Integrable (fun x ↦ h x * (η x : ℂ)) volume := by
  simpa only [smul_eq_mul, Function.comp_def] using
    hloc.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp hη_cd.continuous) (hη_cs.comp_left Complex.ofReal_zero)

private noncomputable def lapReal (ψ : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  ∑ l : Fin 3, multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) ψ x

private lemma contDiff_lapReal {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (lapReal ψ) :=
  ContDiff.sum fun _ _ ↦ contDiff_multiIndexPartialDeriv _ hψ

private lemma hasCompactSupport_lapReal {ψ : Euclid3 → ℝ} (hψ : HasCompactSupport ψ) :
    HasCompactSupport (lapReal ψ) :=
  hasCompactSupport_finset_sum fun _ _ ↦ hasCompactSupport_multiIndexPartialDeriv _ hψ

private lemma partialDerivReal_lapReal (j : Fin 3) {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : Euclid3) :
    partialDerivReal j (lapReal ψ) x =
      ∑ m : Fin 3, multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m)
        (partialDerivReal j ψ) x := by
  have hlap : lapReal ψ = fun y ↦
      multiIndexPartialDeriv (unitMultiIndex 0 + unitMultiIndex 0) ψ y +
      (multiIndexPartialDeriv (unitMultiIndex 1 + unitMultiIndex 1) ψ y +
       multiIndexPartialDeriv (unitMultiIndex 2 + unitMultiIndex 2) ψ y) := by
    ext y; simp only [lapReal, Fin.sum_univ_three, add_assoc]
  rw [hlap, partialDerivReal_add_fun j (contDiff_multiIndexPartialDeriv _ hψ)
      ((contDiff_multiIndexPartialDeriv _ hψ).add (contDiff_multiIndexPartialDeriv _ hψ)),
    partialDerivReal_add_fun j (contDiff_multiIndexPartialDeriv _ hψ)
      (contDiff_multiIndexPartialDeriv _ hψ)]
  simp only [Fin.sum_univ_three, add_assoc]
  rw [partialDerivReal_comm_multiIndex j (unitMultiIndex 0 + unitMultiIndex 0) hψ,
    partialDerivReal_comm_multiIndex j (unitMultiIndex 1 + unitMultiIndex 1) hψ,
    partialDerivReal_comm_multiIndex j (unitMultiIndex 2 + unitMultiIndex 2) hψ]

private lemma integrable_loc_mul_liftTest {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun q ↦ g q * liftTest T φ hφ q) (torusSpaceMeasure T) := by
  obtain ⟨_, _, hR⟩ := hφ.2.2
  simpa only [liftTest, smul_eq_mul, Function.comp_def] using
    hg.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp
        (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.periodic))
      ((hasCompactSupport_liftPeriodicSpaceTime hφ.periodic hR).comp_left Complex.ofReal_zero)

private lemma integral_cos_add_I_sin_sepTest {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T)) (k : ℤ)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    (∫ q, g q * liftTest T (sepTest (cosMode T k) ψ) (sepTest_cos_test T k hψ_cd hψ_cs) q
        ∂(torusSpaceMeasure T)) +
      Complex.I * (∫ q, g q * liftTest T (sepTest (sinMode T k) ψ)
        (sepTest_sin_test T k hψ_cd hψ_cs) q ∂(torusSpaceMeasure T)) =
    ∫ x, timeMode T g k x * (ψ x : ℂ) := by
  have hc := sepTest_cos_test T k hψ_cd hψ_cs
  have hs := sepTest_sin_test T k hψ_cd hψ_cs
  have hic := integrable_loc_mul_liftTest hg hc
  have his := integrable_loc_mul_liftTest hg hs
  have hcomb_eq : (fun q : AddCircle T × Euclid3 ↦
      g q * liftTest T (sepTest (cosMode T k) ψ) hc q +
      Complex.I * (g q * liftTest T (sepTest (sinMode T k) ψ) hs q)) =
      fun q ↦ (fourier (T := T) (-k) q.1 * g q) * (ψ q.2 : ℂ) := by
    ext ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [liftTest_coe, liftTest_coe]; dsimp only [sepTest]
    rw [← cosMode_add_I_sinMode (T := T) k τ]; push_cast; ring
  have hcomb_int : Integrable (fun q : AddCircle T × Euclid3 ↦
      (fourier (T := T) (-k) q.1 * g q) * (ψ q.2 : ℂ)) (torusSpaceMeasure T) := by
    rw [← hcomb_eq]; exact hic.add (his.const_mul Complex.I)
  rw [← integral_const_mul, ← integral_add hic (his.const_mul Complex.I), hcomb_eq,
    torusSpaceMeasure_def, ← integral_prod_swap]
  have hswap_int : Integrable (fun z : Euclid3 × AddCircle T ↦
      (fourier (T := T) (-k) z.2 * g (z.2, z.1)) * (ψ z.1 : ℂ))
      (volume.prod (@AddCircle.haarAddCircle T _)) := hcomb_int.swap
  rw [show (∫ z : Euclid3 × AddCircle T,
      (fourier (T := T) (-k) z.swap.1 * g z.swap) * (ψ z.swap.2 : ℂ)
        ∂(volume.prod (@AddCircle.haarAddCircle T _))) =
      ∫ z : Euclid3 × AddCircle T,
        (fourier (T := T) (-k) z.2 * g (z.2, z.1)) * (ψ z.1 : ℂ)
        ∂(volume.prod (@AddCircle.haarAddCircle T _)) from rfl,
    integral_prod _ hswap_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [integral_mul_const, timeMode_apply]

private lemma integral_deriv_cos_add_I_sin_sepTest {T : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T)) (k : ℤ)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    (∫ q, g q * liftTest T (timePartialSpaceTime (sepTest (cosMode T k) ψ))
        (sepTest_cos_test T k hψ_cd hψ_cs).timePartial q ∂(torusSpaceMeasure T)) +
      Complex.I * (∫ q, g q * liftTest T (timePartialSpaceTime (sepTest (sinMode T k) ψ))
        (sepTest_sin_test T k hψ_cd hψ_cs).timePartial q ∂(torusSpaceMeasure T)) =
    -Complex.I * ((2 * π * (k : ℝ) / T : ℝ) : ℂ) * ∫ x, timeMode T g k x * (ψ x : ℂ) := by
  have hc := sepTest_cos_test T k hψ_cd hψ_cs
  have hs := sepTest_sin_test T k hψ_cd hψ_cs
  have htc : ∀ q, g q * liftTest T (timePartialSpaceTime (sepTest (cosMode T k) ψ))
      hc.timePartial q = ((2 * π * (k : ℝ) / T : ℝ) : ℂ) *
        (g q * liftTest T (sepTest (sinMode T k) ψ) hs q) := by
    rintro ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [liftTest_coe, liftTest_coe, timePartialSpaceTime_sepTest (contDiff_cosMode T k)]
    dsimp only [sepTest]; rw [deriv_cosMode]; push_cast; ring
  have hts : ∀ q, g q * liftTest T (timePartialSpaceTime (sepTest (sinMode T k) ψ))
      hs.timePartial q = -((2 * π * (k : ℝ) / T : ℝ) : ℂ) *
        (g q * liftTest T (sepTest (cosMode T k) ψ) hc q) := by
    rintro ⟨t, x⟩; obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [liftTest_coe, liftTest_coe, timePartialSpaceTime_sepTest (contDiff_sinMode T k)]
    dsimp only [sepTest]; rw [deriv_sinMode]; push_cast; ring
  simp_rw [htc, hts, integral_const_mul, ← integral_cos_add_I_sin_sepTest hg k hψ_cd hψ_cs]
  ring_nf; rw [Complex.I_sq]; ring

private noncomputable def realToSchwartz {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) : 𝓢(Euclid3, ℂ) :=
  (hψ_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ_cd)

private lemma realToSchwartz_apply {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (x : Euclid3) :
    realToSchwartz hψ_cd hψ_cs x = (ψ x : ℂ) := rfl

private lemma lineDerivOp_realToSchwartz (m : Fin 3) {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (x : Euclid3) :
    ∂_{EuclideanSpace.single m (1 : ℝ)} (realToSchwartz hψ_cd hψ_cs) x =
      (partialDerivReal m ψ x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, partialDerivReal_apply]
  have hfd := (Complex.ofRealCLM.hasFDerivAt.comp x
    (hψ_cd.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (Complex.ofRealCLM ∘ ψ) x (EuclideanSpace.single m 1) = _
  rw [hfd]; rfl

private lemma laplacian_realToSchwartz {ψ : Euclid3 → ℝ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (x : Euclid3) :
    Δ (realToSchwartz hψ_cd hψ_cs) x = (lapReal ψ x : ℂ) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)
    (realToSchwartz hψ_cd hψ_cs), lapReal]
  simp only [sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin 3) ℝ m = EuclideanSpace.single m (1 : ℝ) := by
    ext i; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hd1 : ∂_{EuclideanSpace.single m (1 : ℝ)} (realToSchwartz hψ_cd hψ_cs) =
      realToSchwartz (contDiff_partialDerivReal m hψ_cd)
        (hasCompactSupport_partialDerivReal m hψ_cs) := by
    ext y; exact lineDerivOp_realToSchwartz m hψ_cd hψ_cs y
  rw [hb, hd1, lineDerivOp_realToSchwartz m (contDiff_partialDerivReal m hψ_cd)
    (hasCompactSupport_partialDerivReal m hψ_cs) x,
    multiIndexPartialDeriv_add (unitMultiIndex m) (unitMultiIndex m) hψ_cd,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex]

private lemma hasCompactSupport_lineDerivOp_schwartz (w : Euclid3) {g : 𝓢(Euclid3, ℂ)}
    (hg : HasCompactSupport g) : HasCompactSupport (∂_{w} g : 𝓢(Euclid3, ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact hg.isCompact fun x hx ↦ by
    by_contra hnot
    have hz : fderiv ℝ g x = 0 :=
      HasFDerivAt.fderiv ((hasFDerivAt_const (0 : ℂ) x).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun _ h ↦ h))
    exact hx (by rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hz]; simp)

private lemma hasCompactSupport_laplacian_schwartz {f : 𝓢(Euclid3, ℂ)}
    (hf : HasCompactSupport f) : HasCompactSupport (Δ f : 𝓢(Euclid3, ℂ)) := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) f]
  convert hasCompactSupport_finset_sum (s := Finset.univ)
    (f := fun m : Fin 3 ↦ ((∂_{EuclideanSpace.basisFun (Fin 3) ℝ m}
      (∂_{EuclideanSpace.basisFun (Fin 3) ℝ m} f) : 𝓢(Euclid3, ℂ)) : Euclid3 → ℂ))
    fun m _ ↦ hasCompactSupport_lineDerivOp_schwartz _
      (hasCompactSupport_lineDerivOp_schwartz _ hf) using 1
  ext x; exact sum_apply _ _ _

private lemma hasCompactSupport_const_smul_schwartz (c : ℂ) {f : 𝓢(Euclid3, ℂ)}
    (hf : HasCompactSupport f) : HasCompactSupport (c • f : 𝓢(Euclid3, ℂ)) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx ↦
    subset_tsupport _ fun h0 ↦ hx (by simp [smul_apply, h0])

private lemma hasCompactSupport_oseenEllipticOp_schwartz {cΔ c0 c1 : ℝ} {v : Euclid3}
    {f : 𝓢(Euclid3, ℂ)} (hf : HasCompactSupport f) :
    HasCompactSupport (oseenEllipticOp cΔ c0 c1 v f) :=
  ((hasCompactSupport_const_smul_schwartz (cΔ : ℂ) (hasCompactSupport_laplacian_schwartz hf)).add
    (hasCompactSupport_const_smul_schwartz (Complex.I * (c0 : ℂ)) hf)).add
    (hasCompactSupport_const_smul_schwartz (c1 : ℂ) (hasCompactSupport_lineDerivOp_schwartz v hf))

private lemma oseenEllipticOp_add {cΔ c0 c1 : ℝ} {v : Euclid3} (f g : 𝓢(Euclid3, ℂ)) :
    oseenEllipticOp cΔ c0 c1 v (f + g) =
      oseenEllipticOp cΔ c0 c1 v f + oseenEllipticOp cΔ c0 c1 v g := by
  ext x
  have hΔ : Δ (f + g) = Δ f + Δ g := by
    rw [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_add,
      SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacianCLM_eq]
  simp only [oseenEllipticOp_apply, hΔ, LineDeriv.lineDerivOp_add, add_apply]; ring

private lemma oseenEllipticOp_smul {cΔ c0 c1 : ℝ} {v : Euclid3}
    (a : ℂ) (f : 𝓢(Euclid3, ℂ)) :
    oseenEllipticOp cΔ c0 c1 v (a • f) = a • oseenEllipticOp cΔ c0 c1 v f := by
  ext x
  have hΔ : Δ (a • f) = a • Δ f := by
    rw [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_smul, SchwartzMap.laplacianCLM_eq]
  simp only [oseenEllipticOp_apply, hΔ, LineDeriv.lineDerivOp_smul, smul_apply, smul_eq_mul]; ring

private lemma integral_linear_op_complex_zero_of_real_zero
    {L : 𝓢(Euclid3, ℂ) → 𝓢(Euclid3, ℂ)}
    (hadd : ∀ f g, L (f + g) = L f + L g) (hsmul : ∀ (a : ℂ) f, L (a • f) = a • L f)
    (hcs : ∀ {f : 𝓢(Euclid3, ℂ)}, HasCompactSupport f → HasCompactSupport (L f))
    {h : Euclid3 → ℂ} (hloc : LocallyIntegrable h volume)
    (hreal : ∀ (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ),
      ∫ x, h x * L (realToSchwartz hψ_cd hψ_cs) x = 0)
    (χ : 𝓢(Euclid3, ℂ)) (hχ : HasCompactSupport χ) :
    ∫ x, h x * L χ x = 0 := by
  have hre_cd : ContDiff ℝ ∞ (fun x ↦ (χ x).re) := Complex.reCLM.contDiff.comp (χ.smooth (⊤ : ℕ∞))
  have him_cd : ContDiff ℝ ∞ (fun x ↦ (χ x).im) := Complex.imCLM.contDiff.comp (χ.smooth (⊤ : ℕ∞))
  have hre_cs : HasCompactSupport (fun x ↦ (χ x).re) := hχ.comp_left Complex.zero_re
  have him_cs : HasCompactSupport (fun x ↦ (χ x).im) := hχ.comp_left Complex.zero_im
  let χre : 𝓢(Euclid3, ℂ) := realToSchwartz hre_cd hre_cs
  let χim : 𝓢(Euclid3, ℂ) := realToSchwartz him_cd him_cs
  have hχ_eq : χ = χre + Complex.I • χim := by
    ext x
    rw [add_apply, smul_apply, smul_eq_mul, realToSchwartz_apply, realToSchwartz_apply]
    conv_lhs => rw [← Complex.re_add_im (χ x)]
    ring
  have hire : Integrable (fun x ↦ h x * L χre x) volume := by
    simpa only [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport
      (L χre).continuous (hcs (hre_cs.comp_left Complex.ofReal_zero))
  have hiim : Integrable (fun x ↦ h x * L χim x) volume := by
    simpa only [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport
      (L χim).continuous (hcs (him_cs.comp_left Complex.ofReal_zero))
  rw [hχ_eq, hadd, hsmul]
  have hrew : (fun x ↦ h x * (L χre + Complex.I • L χim) x) =
      fun x ↦ h x * L χre x + Complex.I * (h x * L χim x) := by
    ext x; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hrew, integral_add hire (hiim.const_mul Complex.I), integral_const_mul,
    hreal _ hre_cd hre_cs, hreal _ him_cd him_cs, mul_zero, add_zero]

end SeparatedTests

/-! ### Shared Torus-Space Oseen Test Identities -/

section TorusOseenIdentities

private noncomputable def oseenTestExpr (T lam s : ℝ) (φ : ℝ × Euclid3 → ℝ)
    (hφ : IsPeriodicSpaceTimeTest T φ) (q : AddCircle T × Euclid3) : ℂ :=
  (Complex.I * (s : ℂ)) * liftTest T φ hφ q -
    liftTest T (timePartialSpaceTime φ) hφ.timePartial q -
    (∑ k : Fin 3, liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex k + unitMultiIndex k) φ)
      (hφ.spaceMultiPartial _) q) +
    (lam : ℂ) * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex 0) φ)
      (hφ.spaceMultiPartial _) q

private lemma integrable_mul_oseenTestExpr {T : ℝ} [Fact (0 < T)] (lam s : ℝ)
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun q ↦ g q * oseenTestExpr T lam s φ hφ q) (torusSpaceMeasure T) := by
  have h1 := (integrable_loc_mul_liftTest hg hφ).const_mul (Complex.I * (s : ℂ))
  have h2 := integrable_loc_mul_liftTest hg hφ.timePartial
  have h3 := integrable_finsetSum Finset.univ fun k : Fin 3 ↦ fun _ ↦
    integrable_loc_mul_liftTest hg (hφ.spaceMultiPartial (unitMultiIndex k + unitMultiIndex k))
  have h4 := (integrable_loc_mul_liftTest hg (hφ.spaceMultiPartial (unitMultiIndex 0))).const_mul
    (lam : ℂ)
  refine (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, oseenTestExpr, Fin.sum_univ_three]; ring

private lemma integral_mul_oseenTestExpr_eq {T lam s : ℝ} [Fact (0 < T)]
    {g : AddCircle T × Euclid3 → ℂ} (hg : LocallyIntegrable g (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    ∫ q, g q * oseenTestExpr T lam s φ hφ q ∂(torusSpaceMeasure T) =
      (Complex.I * (s : ℂ)) * (∫ q, g q * liftTest T φ hφ q ∂(torusSpaceMeasure T)) -
      (∫ q, g q * liftTest T (timePartialSpaceTime φ) hφ.timePartial q
        ∂(torusSpaceMeasure T)) -
      (∑ l : Fin 3, ∫ q, g q * liftTest T
        (spaceMultiPartialSpaceTime (unitMultiIndex l + unitMultiIndex l) φ)
        (hφ.spaceMultiPartial _) q ∂(torusSpaceMeasure T)) +
      (lam : ℂ) * (∫ q, g q * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex 0) φ)
        (hφ.spaceMultiPartial _) q ∂(torusSpaceMeasure T)) := by
  let f1 q := (Complex.I * (s : ℂ)) * (g q * liftTest T φ hφ q)
  let f2 q := g q * liftTest T (timePartialSpaceTime φ) hφ.timePartial q
  let f3 l q := g q * liftTest T
    (spaceMultiPartialSpaceTime (unitMultiIndex l + unitMultiIndex l) φ)
    (hφ.spaceMultiPartial _) q
  let f4 q := (lam : ℂ) * (g q * liftTest T
    (spaceMultiPartialSpaceTime (unitMultiIndex 0) φ) (hφ.spaceMultiPartial _) q)
  have h1 : Integrable f1 (torusSpaceMeasure T) :=
    (integrable_loc_mul_liftTest hg hφ).const_mul (Complex.I * (s : ℂ))
  have h2 : Integrable f2 (torusSpaceMeasure T) := integrable_loc_mul_liftTest hg hφ.timePartial
  have h3 (l : Fin 3) : Integrable (f3 l) (torusSpaceMeasure T) :=
    integrable_loc_mul_liftTest hg (hφ.spaceMultiPartial _)
  have h3s : Integrable (fun q ↦ ∑ l : Fin 3, f3 l q) (torusSpaceMeasure T) :=
    integrable_finsetSum Finset.univ fun l _ ↦ h3 l
  have h4 : Integrable f4 (torusSpaceMeasure T) :=
    (integrable_loc_mul_liftTest hg (hφ.spaceMultiPartial _)).const_mul (lam : ℂ)
  have hrew : (fun q ↦ g q * oseenTestExpr T lam s φ hφ q) =
      fun q ↦ ((f1 q - f2 q) - ∑ l : Fin 3, f3 l q) + f4 q := by
    ext q; simp only [f1, f2, f3, f4, oseenTestExpr, Fin.sum_univ_three]; ring
  have h12 : Integrable (fun q ↦ f1 q - f2 q) (torusSpaceMeasure T) := h1.sub h2
  have h123 : Integrable (fun q ↦ (f1 q - f2 q) - ∑ l : Fin 3, f3 l q) (torusSpaceMeasure T) :=
    h12.sub h3s
  rw [hrew, integral_add h123 h4, integral_sub h12 h3s, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ h3 l]

private lemma momentum_singleCoord {T lam s : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    (j : Fin 3) {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    ∫ q, (u q j * oseenTestExpr T lam s φ hφ q -
      p q * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex j) φ)
        (hφ.spaceMultiPartial _) q) ∂(torusSpaceMeasure T) = 0 := by
  let Φ : ℝ × Euclid3 → Fin 3 → ℝ := fun q m ↦ if m = j then φ q else 0
  have hΦ : ∀ m : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q m) := fun m ↦ by
    by_cases hm : m = j
    · subst hm; simpa [Φ] using hφ
    · rw [show (fun q ↦ Φ q m) = 0 from funext fun _ ↦ by simp [Φ, hm]]
      exact isPeriodicSpaceTimeTest_zero T
  have hmom := hpde.2.2.2.2 Φ hΦ
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero] at hmom
  rw [← hmom]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  have hu_sum : (∑ m : Fin 3, u q m * oseenTestExpr T lam s (fun r ↦ Φ r m) (hΦ m) q) =
      u q j * oseenTestExpr T lam s φ hφ q := by
    rw [Finset.sum_eq_single j]
    · congr 1
      simp only [oseenTestExpr, liftTest,
        show (fun r ↦ Φ r j) = φ from funext fun _ ↦ by simp [Φ]]
    · intro m _ hm
      simp only [oseenTestExpr, liftTest,
        show (fun r ↦ Φ r m) = 0 from funext fun _ ↦ by simp [Φ, hm], timePartialSpaceTime_zero,
        spaceMultiPartialSpaceTime_zero, liftPeriodicSpaceTime_zero, Pi.zero_apply,
        Complex.ofReal_zero, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hp_sum : (∑ m : Fin 3, liftTest T
      (spaceMultiPartialSpaceTime (unitMultiIndex m) (fun r ↦ Φ r m))
      ((hΦ m).spaceMultiPartial _) q) =
      liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex j) φ)
        (hφ.spaceMultiPartial _) q := by
    rw [Finset.sum_eq_single j]
    · simp only [liftTest, show (fun r ↦ Φ r j) = φ from funext fun _ ↦ by simp [Φ]]
    · intro m _ hm
      simp only [liftTest, show (fun r ↦ Φ r m) = 0 from funext fun _ ↦ by simp [Φ, hm],
        spaceMultiPartialSpaceTime_zero, liftPeriodicSpaceTime_zero, Pi.zero_apply,
        Complex.ofReal_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  change u q j * oseenTestExpr T lam s φ hφ q - _ = _
  rw [← hu_sum, ← hp_sum]; rfl

private lemma integral_oseen_grad_sepTest_eq_zero {T lam s : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    let Φ : ℝ × Euclid3 → Fin 3 → ℝ := fun q m ↦ sepTest a (partialDerivReal m ψ) q
    have hΦ : ∀ m : Fin 3, IsPeriodicSpaceTimeTest T (fun q ↦ Φ q m) := fun m ↦
      isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
        (contDiff_partialDerivReal m hψ_cd) (hasCompactSupport_partialDerivReal m hψ_cs)
    ∫ q, ∑ m : Fin 3, u q m * oseenTestExpr T lam s (fun r ↦ Φ r m) (hΦ m) q
      ∂(torusSpaceMeasure T) = 0 := by
  intro Φ hΦ
  have hu_loc (m : Fin 3) := locallyIntegrable_piLp_coord_torus hpde.1 m
  have hdiv_sep {b : ℝ → ℝ} (hb_cd : ContDiff ℝ ∞ b) (hb_per : ∀ t, b (t + T) = b t)
      {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) :
      ∑ m : Fin 3, ∫ q, u q m * liftTest T (sepTest b (partialDerivReal m η))
        (isPeriodicSpaceTimeTest_sepTest hb_cd hb_per
          (contDiff_partialDerivReal m hη_cd) (hasCompactSupport_partialDerivReal m hη_cs)) q
        ∂(torusSpaceMeasure T) = 0 := by
    have hη_test := isPeriodicSpaceTimeTest_sepTest hb_cd hb_per hη_cd hη_cs
    rw [← integral_finsetSum Finset.univ fun m _ ↦ integrable_loc_mul_liftTest (hu_loc m) _,
      ← hpde.2.2.2.1 (sepTest b η) hη_test]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ Finset.sum_congr rfl fun m _ ↦ ?_)
    exact congrArg (u q m * ·) (liftTest_congr _ (hη_test.spaceMultiPartial _) (by
      rw [spaceMultiPartialSpaceTime_sepTest (unitMultiIndex m) b hη_cd,
        multiIndexPartialDeriv_unitMultiIndex]) q)
  have ha'_cd : ContDiff ℝ ∞ (deriv a) := ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp ha_cd).2.2
  have ha'_per : ∀ t, deriv a (t + T) = deriv a t := fun t ↦ by
    have h := congrArg (fun g : ℝ → ℝ ↦ deriv g t) (funext ha_per)
    rwa [deriv_comp_add_const a T t] at h
  rw [integral_finsetSum Finset.univ fun m _ ↦
    integrable_mul_oseenTestExpr lam s (hu_loc m) (hΦ m)]
  simp_rw [integral_mul_oseenTestExpr_eq (hu_loc _)]
  have h1 : ∑ m : Fin 3, ∫ q, u q m * liftTest T (fun r ↦ Φ r m) (hΦ m) q
      ∂(torusSpaceMeasure T) = 0 := hdiv_sep ha_cd ha_per hψ_cd hψ_cs
  have h2 : ∑ m : Fin 3, ∫ q, u q m * liftTest T (timePartialSpaceTime (fun r ↦ Φ r m))
      (hΦ m).timePartial q ∂(torusSpaceMeasure T) = 0 := by
    rw [← hdiv_sep ha'_cd ha'_per hψ_cd hψ_cs]
    refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    exact congrArg (u q m * ·) (liftTest_congr _ _ (timePartialSpaceTime_sepTest ha_cd) q)
  have h3 (α : Fin 3 → ℕ) :
      ∑ m : Fin 3, ∫ q, u q m * liftTest T (spaceMultiPartialSpaceTime α (fun r ↦ Φ r m))
        ((hΦ m).spaceMultiPartial α) q ∂(torusSpaceMeasure T) = 0 := by
    rw [← hdiv_sep ha_cd ha_per (contDiff_multiIndexPartialDeriv α hψ_cd)
      (hasCompactSupport_multiIndexPartialDeriv α hψ_cs)]
    refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    exact congrArg (u q m * ·) (liftTest_congr _ _ (by
      change spaceMultiPartialSpaceTime α (sepTest a (partialDerivReal m ψ)) = _
      rw [spaceMultiPartialSpaceTime_sepTest α a (contDiff_partialDerivReal m hψ_cd),
        partialDerivReal_comm_multiIndex m α hψ_cd]) q)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), h1, h2, h3,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

private lemma integral_p_laplacian_sepTest_eq_zero {T lam s : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
    {η : Euclid3 → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η) :
    ∑ m : Fin 3, ∫ z, p z * liftTest T
      (sepTest a (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) η))
      (sepTest_multi_test ha_cd ha_per _ hη_cd hη_cs) z ∂(torusSpaceMeasure T) = 0 := by
  let Φ : ℝ × Euclid3 → Fin 3 → ℝ := fun z m ↦ sepTest a (partialDerivReal m η) z
  have hΦ : ∀ m : Fin 3, IsPeriodicSpaceTimeTest T (fun z ↦ Φ z m) := fun m ↦
    isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
      (contDiff_partialDerivReal m hη_cd) (hasCompactSupport_partialDerivReal m hη_cs)
  have hmom := hpde.2.2.2.2 Φ hΦ
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, integral_zero] at hmom
  have hu_int : Integrable (fun z ↦ ∑ m : Fin 3,
      u z m * oseenTestExpr T lam s (fun r ↦ Φ r m) (hΦ m) z) (torusSpaceMeasure T) :=
    integrable_finsetSum Finset.univ fun m _ ↦
      integrable_mul_oseenTestExpr lam s (locallyIntegrable_piLp_coord_torus hpde.1 m) (hΦ m)
  have hp_int : Integrable (fun z ↦ p z * ∑ m : Fin 3, liftTest T
      (spaceMultiPartialSpaceTime (unitMultiIndex m) (fun r ↦ Φ r m))
      ((hΦ m).spaceMultiPartial _) z) (torusSpaceMeasure T) :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      integrable_loc_mul_liftTest hpde.2.1 ((hΦ m).spaceMultiPartial (unitMultiIndex m))).congr
      (Eventually.of_forall fun _ ↦ by simp only [Fin.sum_univ_three]; ring)
  change ∫ z, ((∑ m : Fin 3, u z m * oseenTestExpr T lam s (fun r ↦ Φ r m) (hΦ m) z) -
    p z * ∑ m : Fin 3, liftTest T
      (spaceMultiPartialSpaceTime (unitMultiIndex m) (fun r ↦ Φ r m))
      ((hΦ m).spaceMultiPartial _) z) ∂(torusSpaceMeasure T) = 0 at hmom
  rw [integral_sub hu_int hp_int, integral_oseen_grad_sepTest_eq_zero hpde ha_cd ha_per hη_cd hη_cs,
    zero_sub, neg_eq_zero] at hmom
  rw [← hmom, ← integral_finsetSum Finset.univ fun m _ ↦
    integrable_loc_mul_liftTest hpde.2.1 _]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (p z * ·) (liftTest_congr _ _ ?_ z)
  change _ = spaceMultiPartialSpaceTime (unitMultiIndex m) (sepTest a (partialDerivReal m η))
  rw [spaceMultiPartialSpaceTime_sepTest (unitMultiIndex m) a (contDiff_partialDerivReal m hη_cd),
    multiIndexPartialDeriv_add (unitMultiIndex m) (unitMultiIndex m) hη_cd]
  simp only [multiIndexPartialDeriv_unitMultiIndex]

private lemma integral_timeMode_oseenEllipticOp_real_eq_zero
    {T lam s : ℝ} [Fact (0 < T)] {w : AddCircle T × Euclid3 → ℂ}
    (hw : LocallyIntegrable w (torusSpaceMeasure T)) (k : ℤ)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hcos : ∫ q, w q * oseenTestExpr T lam s (sepTest (cosMode T k) ψ)
      (sepTest_cos_test T k hψ_cd hψ_cs) q ∂(torusSpaceMeasure T) = 0)
    (hsin : ∫ q, w q * oseenTestExpr T lam s (sepTest (sinMode T k) ψ)
      (sepTest_sin_test T k hψ_cd hψ_cs) q ∂(torusSpaceMeasure T) = 0) :
    ∫ x, timeMode T w k x *
      oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam (EuclideanSpace.single 0 1)
        (realToSchwartz hψ_cd hψ_cs) x = 0 := by
  let hc := sepTest_cos_test T k hψ_cd hψ_cs
  let hs := sepTest_sin_test T k hψ_cd hψ_cs
  have hcomb : (∫ q, w q * oseenTestExpr T lam s (sepTest (cosMode T k) ψ) hc q
      ∂(torusSpaceMeasure T)) +
      Complex.I * (∫ q, w q * oseenTestExpr T lam s (sepTest (sinMode T k) ψ) hs q
      ∂(torusSpaceMeasure T)) = 0 := by rw [hcos, hsin, mul_zero, add_zero]
  rw [integral_mul_oseenTestExpr_eq hw hc, integral_mul_oseenTestExpr_eq hw hs] at hcomb
  have hsp_cos (α : Fin 3 → ℕ) :
      ∫ q, w q * liftTest T (spaceMultiPartialSpaceTime α (sepTest (cosMode T k) ψ))
        (hc.spaceMultiPartial α) q ∂(torusSpaceMeasure T) =
      ∫ q, w q * liftTest T (sepTest (cosMode T k) (multiIndexPartialDeriv α ψ))
        (sepTest_cos_test T k (contDiff_multiIndexPartialDeriv α hψ_cd)
          (hasCompactSupport_multiIndexPartialDeriv α hψ_cs)) q ∂(torusSpaceMeasure T) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ congrArg (w q * ·)
      (liftTest_congr _ _ (spaceMultiPartialSpaceTime_sepTest α (cosMode T k) hψ_cd) q))
  have hsp_sin (α : Fin 3 → ℕ) :
      ∫ q, w q * liftTest T (spaceMultiPartialSpaceTime α (sepTest (sinMode T k) ψ))
        (hs.spaceMultiPartial α) q ∂(torusSpaceMeasure T) =
      ∫ q, w q * liftTest T (sepTest (sinMode T k) (multiIndexPartialDeriv α ψ))
        (sepTest_sin_test T k (contDiff_multiIndexPartialDeriv α hψ_cd)
          (hasCompactSupport_multiIndexPartialDeriv α hψ_cs)) q ∂(torusSpaceMeasure T) :=
    integral_congr_ae (Eventually.of_forall fun q ↦ congrArg (w q * ·)
      (liftTest_congr _ _ (spaceMultiPartialSpaceTime_sepTest α (sinMode T k) hψ_cd) q))
  simp_rw [hsp_cos, hsp_sin] at hcomb
  have hcomb2 : (Complex.I * (s : ℂ)) * (∫ x, timeMode T w k x * (ψ x : ℂ)) -
      (-Complex.I * ((2 * π * (k : ℝ) / T : ℝ) : ℂ) * ∫ x, timeMode T w k x * (ψ x : ℂ)) -
      (∑ l : Fin 3, ∫ x, timeMode T w k x *
        (multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) ψ x : ℂ)) +
      (lam : ℂ) * (∫ x, timeMode T w k x *
        (multiIndexPartialDeriv (unitMultiIndex 0) ψ x : ℂ)) = 0 := by
    rw [← integral_deriv_cos_add_I_sin_sepTest hw k hψ_cd hψ_cs,
      ← integral_cos_add_I_sin_sepTest hw k hψ_cd hψ_cs]
    simp_rw [← integral_cos_add_I_sin_sepTest hw k
      (contDiff_multiIndexPartialDeriv _ hψ_cd)
      (hasCompactSupport_multiIndexPartialDeriv _ hψ_cs)]
    rw [← hcomb]; simp only [Fin.sum_univ_three]; ring
  have htm_loc := locallyIntegrable_timeMode_of_locallyIntegrable hw k
  let g1 x := (Complex.I * ((s + 2 * π * (k : ℝ) / T : ℝ) : ℂ)) * (timeMode T w k x * (ψ x : ℂ))
  let g2 l x := timeMode T w k x *
    (multiIndexPartialDeriv (unitMultiIndex l + unitMultiIndex l) ψ x : ℂ)
  let g3 x := (lam : ℂ) * (timeMode T w k x * (multiIndexPartialDeriv (unitMultiIndex 0) ψ x : ℂ))
  have h1 : Integrable g1 volume := (integrable_loc_mul_real htm_loc hψ_cd hψ_cs).const_mul _
  have h2 (l : Fin 3) : Integrable (g2 l) volume := integrable_loc_mul_real htm_loc
    (contDiff_multiIndexPartialDeriv _ hψ_cd) (hasCompactSupport_multiIndexPartialDeriv _ hψ_cs)
  have h2s : Integrable (fun x ↦ ∑ l : Fin 3, g2 l x) volume :=
    integrable_finsetSum Finset.univ fun l _ ↦ h2 l
  have h3 : Integrable g3 volume := (integrable_loc_mul_real htm_loc
    (contDiff_multiIndexPartialDeriv _ hψ_cd)
    (hasCompactSupport_multiIndexPartialDeriv _ hψ_cs)).const_mul _
  have h12 : Integrable (fun x ↦ g1 x - ∑ l : Fin 3, g2 l x) volume := h1.sub h2s
  have hrew : (fun x ↦ timeMode T w k x *
      oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam (EuclideanSpace.single 0 1)
        (realToSchwartz hψ_cd hψ_cs) x) =
      fun x ↦ (g1 x - ∑ l : Fin 3, g2 l x) + g3 x := by
    ext x
    rw [oseenEllipticOp_apply, laplacian_realToSchwartz hψ_cd hψ_cs x,
      lineDerivOp_realToSchwartz 0 hψ_cd hψ_cs x, realToSchwartz_apply]
    simp only [g1, g2, g3, lapReal, multiIndexPartialDeriv_unitMultiIndex, Fin.sum_univ_three]
    push_cast; ring
  rw [hrew, integral_add h12 h3, integral_sub h1 h2s, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun l _ ↦ h2 l, ← hcomb2]
  push_cast; ring

private lemma integral_timeMode_oseenEllipticOp_eq_zero_of_oseenTestExpr_zero
    {T lam s : ℝ} [Fact (0 < T)] {w : AddCircle T × Euclid3 → ℂ}
    (hw : LocallyIntegrable w (torusSpaceMeasure T))
    (hvan : ∀ (a : ℝ → ℝ) (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
      (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ),
      ∫ q, w q * oseenTestExpr T lam s (sepTest a ψ)
        (isPeriodicSpaceTimeTest_sepTest ha_cd ha_per hψ_cd hψ_cs) q
        ∂(torusSpaceMeasure T) = 0)
    (k : ℤ) (χ : 𝓢(Euclid3, ℂ)) (hχ : HasCompactSupport χ) :
    ∫ x, timeMode T w k x *
      oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam (EuclideanSpace.single 0 1) χ x = 0 :=
  integral_linear_op_complex_zero_of_real_zero
    (L := oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam (EuclideanSpace.single 0 1))
    oseenEllipticOp_add oseenEllipticOp_smul hasCompactSupport_oseenEllipticOp_schwartz
    (locallyIntegrable_timeMode_of_locallyIntegrable hw k)
    (fun ψ hψ_cd hψ_cs ↦ integral_timeMode_oseenEllipticOp_real_eq_zero hw k hψ_cd hψ_cs
      (hvan _ (contDiff_cosMode T k) (periodic_cosMode k) ψ hψ_cd hψ_cs)
      (hvan _ (contDiff_sinMode T k) (periodic_sinMode k) ψ hψ_cd hψ_cs))
    χ hχ

end TorusOseenIdentities

/-! ### Part 2(i): Torus-Space $L^q$ Oseen Liouville Uniqueness -/

section TorusOseenLqLiouville

/-- Torus-space $L^q$ Liouville uniqueness for the homogeneous modified time-periodic Oseen system:
if $W_t, D^2 u, \partial_1 u \in L^q(\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3)$ ($1 < q$), then
$W_t = 0$, $D^2 u = 0$, $\partial_1 u = 0$, and $\nabla \mathfrak{p} = 0$ almost everywhere. -/
theorem bruhat_torus_oseen_liouville_lq {T : ℝ} [Fact (0 < T)] {lam s : ℝ} (_hlam : 0 < lam)
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    {q : ℝ} {Du : AddCircle T × Euclid3 → Mat3C} {D2u : AddCircle T × Euclid3 → Hess3C}
    {Wt Dp : AddCircle T × Euclid3 → Vec3C}
    (hq : 1 < q) (hhess : HasSpaceTimeSpatialHessVec T u Du D2u)
    (hgradp : HasSpaceTimeSpatialGradScalar T p Dp)
    (hwt : HasWeakShiftedTimeDerivVec T s u Wt)
    (hWt_mem : MemLp Wt (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hD2u_mem : MemLp D2u (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hDu0_mem : MemLp (fun z ↦ gradCol (Du z) 0) (ENNReal.ofReal q) (torusSpaceMeasure T)) :
    Wt =ᵐ[torusSpaceMeasure T] 0 ∧ D2u =ᵐ[torusSpaceMeasure T] 0 ∧
      (fun z ↦ gradCol (Du z) 0) =ᵐ[torusSpaceMeasure T] 0 ∧
      Dp =ᵐ[torusSpaceMeasure T] 0 := by
  -- Step 1: Recover the pointwise a.e. momentum balance `Wt_j - Δu_j - lam Du_{j,0} + Dp_j = 0`.
  have hbal (j : Fin 3) :
      (fun z ↦ Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) -
        (lam : ℂ) * Du z (j, 0) + Dp z j) =ᵐ[torusSpaceMeasure T] 0 := by
    set res : AddCircle T × Euclid3 → ℂ := fun z ↦
      Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) - (lam : ℂ) * Du z (j, 0) + Dp z j
    have hres_loc : LocallyIntegrable res (torusSpaceMeasure T) :=
      (((locallyIntegrable_piLp_coord_torus hwt.2.1 j).sub
        (locallyIntegrable_finsetSum Finset.univ fun k _ ↦ (hhess.2 j k k).1.2.1)).sub
        ((hhess.1 j 0).2.1.smul (lam : ℂ))).add (hgradp j).2.1
    have hres_van (φ : ℝ × Euclid3 → ℝ) (hφ : IsPeriodicSpaceTimeTest T φ) :
        ∫ z, res z * liftTest T φ hφ z ∂(torusSpaceMeasure T) = 0 := by
      have hmom := momentum_singleCoord hpde j hφ
      have hu_loc := locallyIntegrable_piLp_coord_torus hpde.1 j
      rw [integral_sub (integrable_mul_oseenTestExpr lam s hu_loc hφ)
          (integrable_loc_mul_liftTest hpde.2.1 (hφ.spaceMultiPartial _)),
        integral_mul_oseenTestExpr_eq hu_loc hφ] at hmom
      have hwt_eq : (Complex.I * (s : ℂ)) *
            (∫ z, u z j * liftTest T φ hφ z ∂(torusSpaceMeasure T)) -
          (∫ z, u z j * liftTest T (timePartialSpaceTime φ) hφ.timePartial z
            ∂(torusSpaceMeasure T)) =
          ∫ z, Wt z j * liftTest T φ hφ z ∂(torusSpaceMeasure T) := by
        have hwt_j : ∫ z, Wt z j * liftTest T φ hφ z ∂(torusSpaceMeasure T) =
            ∫ z, u z j * ((Complex.I * (s : ℂ)) * liftTest T φ hφ z -
              liftTest T (timePartialSpaceTime φ) hφ.timePartial z)
              ∂(torusSpaceMeasure T) := (hwt.2.2 j φ hφ).symm
        rw [← integral_const_mul,
          ← integral_sub ((integrable_loc_mul_liftTest hu_loc hφ).const_mul (Complex.I * (s : ℂ)))
            (integrable_loc_mul_liftTest hu_loc hφ.timePartial), hwt_j]
        exact integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp only; ring)
      have hlap_ibp : (∑ k : Fin 3, ∫ z, u z j * liftTest T
          (spaceMultiPartialSpaceTime (unitMultiIndex k + unitMultiIndex k) φ)
          (hφ.spaceMultiPartial _) z ∂(torusSpaceMeasure T)) =
          ∑ k : Fin 3, ∫ z, D2u z (j, k, k) * liftTest T φ hφ z ∂(torusSpaceMeasure T) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h := (hhess.2 j k k).1.2.2 φ hφ
        rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex] at h
        simpa [liftTest] using h
      have hd0_ibp : ∫ z, u z j * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex 0) φ)
          (hφ.spaceMultiPartial _) z ∂(torusSpaceMeasure T) =
          -(∫ z, Du z (j, 0) * liftTest T φ hφ z ∂(torusSpaceMeasure T)) := by
        have h := (hhess.1 j 0).2.2 φ hφ
        rw [multiIndexAbs_unitMultiIndex] at h; simpa [liftTest] using h
      have hp_ibp : ∫ z, p z * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex j) φ)
          (hφ.spaceMultiPartial _) z ∂(torusSpaceMeasure T) =
          -(∫ z, Dp z j * liftTest T φ hφ z ∂(torusSpaceMeasure T)) := by
        have h := (hgradp j).2.2 φ hφ
        rw [multiIndexAbs_unitMultiIndex] at h; simpa [liftTest] using h
      rw [hwt_eq, hlap_ibp, hd0_ibp, hp_ibp] at hmom
      let t1 z := Wt z j * liftTest T φ hφ z
      let t2 k z := D2u z (j, k, k) * liftTest T φ hφ z
      let t3 z := (lam : ℂ) * (Du z (j, 0) * liftTest T φ hφ z)
      let t4 z := Dp z j * liftTest T φ hφ z
      have hi1 : Integrable t1 (torusSpaceMeasure T) :=
        integrable_loc_mul_liftTest (locallyIntegrable_piLp_coord_torus hwt.2.1 j) hφ
      have hi2 (k : Fin 3) : Integrable (t2 k) (torusSpaceMeasure T) :=
        integrable_loc_mul_liftTest (hhess.2 j k k).1.2.1 hφ
      have hi2s : Integrable (fun z ↦ ∑ k : Fin 3, t2 k z) (torusSpaceMeasure T) :=
        integrable_finsetSum Finset.univ fun k _ ↦ hi2 k
      have hi3 : Integrable t3 (torusSpaceMeasure T) :=
        (integrable_loc_mul_liftTest (hhess.1 j 0).2.1 hφ).const_mul (lam : ℂ)
      have hi4 : Integrable t4 (torusSpaceMeasure T) :=
        integrable_loc_mul_liftTest (hgradp j).2.1 hφ
      have h12 : Integrable (fun z ↦ t1 z - ∑ k : Fin 3, t2 k z) (torusSpaceMeasure T) :=
        hi1.sub hi2s
      have h123 : Integrable (fun z ↦ (t1 z - ∑ k : Fin 3, t2 k z) - t3 z)
          (torusSpaceMeasure T) := h12.sub hi3
      have hrew_res : (fun z ↦ res z * liftTest T φ hφ z) =
          fun z ↦ ((t1 z - ∑ k : Fin 3, t2 k z) - t3 z) + t4 z := by
        ext z; simp only [res, t1, t2, t3, t4, Fin.sum_univ_three]; ring
      rw [hrew_res, integral_add h123 hi4, integral_sub h12 hi3, integral_sub hi1 hi2s,
        integral_finsetSum Finset.univ fun k _ ↦ hi2 k, integral_const_mul, ← hmom]; ring
    refine ae_eq_zero_of_forall_timeMode_ae_eq_zero hres_loc fun k ↦ ?_
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrable_timeMode_of_locallyIntegrable hres_loc k) fun ψ hψ_cd hψ_cs ↦ ?_
    rw [show (fun x ↦ ψ x • timeMode T res k x) = fun x ↦ timeMode T res k x * (ψ x : ℂ) from
        funext fun x ↦ by rw [Complex.real_smul, mul_comm],
      ← integral_cos_add_I_sin_sepTest hres_loc k hψ_cd hψ_cs,
      hres_van _ (sepTest_cos_test T k hψ_cd hψ_cs),
      hres_van _ (sepTest_sin_test T k hψ_cd hψ_cs), mul_zero, add_zero]
  -- Step 2: `Dp ∈ L^q` and each coordinate `Dp_j` is harmonic, hence `Dp =ᵐ 0`.
  have hDp_coord_mem (j : Fin 3) :
      MemLp (fun z ↦ Dp z j) (ENNReal.ofReal q) (torusSpaceMeasure T) := by
    have h1 : MemLp (fun z ↦ -(Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) -
        (lam : ℂ) * Du z (j, 0))) (ENNReal.ofReal q) (torusSpaceMeasure T) :=
      (((memLp_piLp_coord_torus hWt_mem j).sub
        (memLp_finsetSum Finset.univ fun k _ ↦ memLp_piLp_coord_torus hD2u_mem (j, k, k))).sub
        ((memLp_piLp_coord_torus hDu0_mem j).const_mul (lam : ℂ))).neg
    refine h1.ae_eq ((hbal j).mono fun z hz ↦ ?_)
    have h0 : Wt z j - (∑ k : Fin 3, D2u z (j, k, k)) -
        (lam : ℂ) * Du z (j, 0) + Dp z j = 0 := hz
    linear_combination -h0
  have hDp_coord_zero (j : Fin 3) : (fun z ↦ Dp z j) =ᵐ[torusSpaceMeasure T] 0 := by
    refine ae_eq_zero_of_forall_timeMode_ae_eq_zero (hgradp j).2.1 fun k ↦ ?_
    have hvan_real {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
        {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
        ∑ m : Fin 3, ∫ z, Dp z j * liftTest T
          (sepTest a (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ))
          (sepTest_multi_test ha_cd ha_per _ hψ_cd hψ_cs) z ∂(torusSpaceMeasure T) = 0 := by
      have hp0 := integral_p_laplacian_sepTest_eq_zero hpde ha_cd ha_per
        (contDiff_partialDerivReal j hψ_cd) (hasCompactSupport_partialDerivReal j hψ_cs)
      have hterm (m : Fin 3) :
          ∫ z, p z * liftTest T
            (sepTest a (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m)
              (partialDerivReal j ψ)))
            (sepTest_multi_test ha_cd ha_per _ (contDiff_partialDerivReal j hψ_cd)
              (hasCompactSupport_partialDerivReal j hψ_cs)) z ∂(torusSpaceMeasure T) =
          -(∫ z, Dp z j * liftTest T
            (sepTest a (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ))
            (sepTest_multi_test ha_cd ha_per _ hψ_cd hψ_cs) z ∂(torusSpaceMeasure T)) := by
        have h := (hgradp j).2.2 _ (sepTest_multi_test ha_cd ha_per
          (unitMultiIndex m + unitMultiIndex m) hψ_cd hψ_cs)
        rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at h
        refine (integral_congr_ae (Eventually.of_forall fun z ↦
          congrArg (p z * ·) (liftTest_congr _
            ((sepTest_multi_test ha_cd ha_per _ hψ_cd hψ_cs).spaceMultiPartial _) (by
              rw [spaceMultiPartialSpaceTime_sepTest (unitMultiIndex j) a
                  (contDiff_multiIndexPartialDeriv _ hψ_cd),
                multiIndexPartialDeriv_unitMultiIndex,
                partialDerivReal_comm_multiIndex j _ hψ_cd]) z))).trans ?_
        simpa [liftTest] using h
      simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hp0
      exact hp0
    have hvan_cs (χ : 𝓢(Euclid3, ℂ)) (hχ : HasCompactSupport χ) :
        ∫ x, (timeMode T (fun z ↦ Dp z j) k x + 0) * oseenEllipticOp 1 0 0 0 χ x = 0 := by
      simp only [add_zero]
      refine integral_linear_op_complex_zero_of_real_zero
        (L := oseenEllipticOp 1 0 0 0) oseenEllipticOp_add oseenEllipticOp_smul
        hasCompactSupport_oseenEllipticOp_schwartz
        (locallyIntegrable_timeMode_of_locallyIntegrable (hgradp j).2.1 k)
        (fun ψ hψ_cd hψ_cs ↦ ?_) χ hχ
      have hi (m : Fin 3) := integrable_loc_mul_real
        (locallyIntegrable_timeMode_of_locallyIntegrable (hgradp j).2.1 k)
        (contDiff_multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) hψ_cd)
        (hasCompactSupport_multiIndexPartialDeriv _ hψ_cs)
      have hrew : (fun x ↦ timeMode T (fun z ↦ Dp z j) k x *
            oseenEllipticOp 1 0 0 0 (realToSchwartz hψ_cd hψ_cs) x) =
          fun x ↦ ∑ m : Fin 3, timeMode T (fun z ↦ Dp z j) k x *
            (multiIndexPartialDeriv (unitMultiIndex m + unitMultiIndex m) ψ x : ℂ) := by
        ext x
        rw [oseenEllipticOp_apply, laplacian_realToSchwartz hψ_cd hψ_cs x, lapReal]
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
          Complex.ofReal_sum, Finset.mul_sum]
      rw [hrew, integral_finsetSum Finset.univ fun m _ ↦ hi m]
      simp_rw [← integral_cos_add_I_sin_sepTest (hgradp j).2.1 k
        (contDiff_multiIndexPartialDeriv _ hψ_cd)
        (hasCompactSupport_multiIndexPartialDeriv _ hψ_cs),
        Finset.sum_add_distrib, ← Finset.mul_sum,
        hvan_real (contDiff_cosMode T k) (periodic_cosMode k) hψ_cd hψ_cs,
        hvan_real (contDiff_sinMode T k) (periodic_sinMode k) hψ_cd hψ_cs, mul_zero, add_zero]
    have h0 := ae_eq_zero_of_integral_oseenEllipticOp_cs_eq_zero (cΔ := 1) (by norm_num) 0
      hq.le hq.le (memLp_timeMode_of_memLp hq.le (hDp_coord_mem j) k) MemLp.zero hvan_cs
    exact h0.mono fun x hx ↦ by simpa using hx
  have hDp_zero : Dp =ᵐ[torusSpaceMeasure T] 0 :=
    (ae_all_iff.mpr hDp_coord_zero).mono fun z hz ↦ by ext j; exact hz j
  -- Step 3: With `Dp =ᵐ 0`, every `L^q` spatial weak derivative of `u_j` vanishes.
  have hu_oseen_zero (j : Fin 3) {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
      ∫ z, u z j * oseenTestExpr T lam s φ hφ z ∂(torusSpaceMeasure T) = 0 := by
    have hmom := momentum_singleCoord hpde j hφ
    have hp_zero : ∫ z, p z * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex j) φ)
        (hφ.spaceMultiPartial _) z ∂(torusSpaceMeasure T) = 0 := by
      have h := (hgradp j).2.2 φ hφ
      have h0 : ∫ z, Dp z j * (liftPeriodicSpaceTime T φ hφ.2.1 z : ℂ)
          ∂(torusSpaceMeasure T) = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℂ))
          ((hDp_coord_zero j).mono fun z hz ↦ by simp [hz]), integral_zero]
      simpa [liftTest, h0] using h
    rw [integral_sub (integrable_mul_oseenTestExpr lam s
          (locallyIntegrable_piLp_coord_torus hpde.1 j) hφ)
        (integrable_loc_mul_liftTest hpde.2.1 (hφ.spaceMultiPartial _)),
      hp_zero, sub_zero] at hmom
    exact hmom
  have hweak_zero (j : Fin 3) (α : Fin 3 → ℕ) {w : AddCircle T × Euclid3 → ℂ}
      (hw_deriv : HasSpaceTimeSpatialWeakDeriv T α (fun z ↦ u z j) w)
      (hw_mem : MemLp w (ENNReal.ofReal q) (torusSpaceMeasure T)) :
      w =ᵐ[torusSpaceMeasure T] 0 := by
    refine ae_eq_zero_of_forall_timeMode_ae_eq_zero hw_deriv.2.1 fun k ↦ ?_
    have hw_van (a : ℝ → ℝ) (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
        (ψ : Euclid3 → ℝ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
        ∫ z, w z * oseenTestExpr T lam s (sepTest a ψ)
          (isPeriodicSpaceTimeTest_sepTest ha_cd ha_per hψ_cd hψ_cs) z
          ∂(torusSpaceMeasure T) = 0 := by
      have hφ := isPeriodicSpaceTimeTest_sepTest ha_cd ha_per hψ_cd hψ_cs
      have hu0 := hu_oseen_zero j (hφ.spaceMultiPartial α)
      rw [integral_mul_oseenTestExpr_eq (locallyIntegrable_piLp_coord_torus hpde.1 j)
        (hφ.spaceMultiPartial α)] at hu0
      have hibp (φ' : ℝ × Euclid3 → ℝ) (hφ' : IsPeriodicSpaceTimeTest T φ') :
          ∫ z, u z j * liftTest T (spaceMultiPartialSpaceTime α φ')
              (hφ'.spaceMultiPartial α) z ∂(torusSpaceMeasure T) =
            (-1 : ℂ) ^ multiIndexAbs α *
              ∫ z, w z * liftTest T φ' hφ' z ∂(torusSpaceMeasure T) :=
        hw_deriv.2.2 φ' hφ'
      have hterm_t : ∫ z, u z j * liftTest T
            (timePartialSpaceTime (spaceMultiPartialSpaceTime α (sepTest a ψ)))
            (hφ.spaceMultiPartial α).timePartial z ∂(torusSpaceMeasure T) =
          (-1 : ℂ) ^ multiIndexAbs α * ∫ z, w z * liftTest T
            (timePartialSpaceTime (sepTest a ψ)) hφ.timePartial z ∂(torusSpaceMeasure T) := by
        rw [← hibp _ hφ.timePartial]
        exact integral_congr_ae (Eventually.of_forall fun z ↦
          congrArg (u z j * ·) (liftTest_congr _ _ (by
            rw [spaceMultiPartialSpaceTime_sepTest α a hψ_cd, timePartialSpaceTime_sepTest ha_cd,
              timePartialSpaceTime_sepTest ha_cd,
              spaceMultiPartialSpaceTime_sepTest α (deriv a) hψ_cd]) z))
      have hterm_s (β : Fin 3 → ℕ) : ∫ z, u z j * liftTest T
            (spaceMultiPartialSpaceTime β (spaceMultiPartialSpaceTime α (sepTest a ψ)))
            ((hφ.spaceMultiPartial α).spaceMultiPartial β) z ∂(torusSpaceMeasure T) =
          (-1 : ℂ) ^ multiIndexAbs α * ∫ z, w z * liftTest T
            (spaceMultiPartialSpaceTime β (sepTest a ψ))
            (hφ.spaceMultiPartial β) z ∂(torusSpaceMeasure T) := by
        rw [← hibp _ (hφ.spaceMultiPartial β)]
        exact integral_congr_ae (Eventually.of_forall fun z ↦
          congrArg (u z j * ·) (liftTest_congr _ _ (by
            rw [spaceMultiPartialSpaceTime_sepTest α a hψ_cd,
              spaceMultiPartialSpaceTime_sepTest β a (contDiff_multiIndexPartialDeriv α hψ_cd),
              spaceMultiPartialSpaceTime_sepTest β a hψ_cd,
              spaceMultiPartialSpaceTime_sepTest α a (contDiff_multiIndexPartialDeriv β hψ_cd),
              ← multiIndexPartialDeriv_add β α hψ_cd, add_comm,
              multiIndexPartialDeriv_add α β hψ_cd]) z))
      rw [hibp _ hφ, hterm_t, hterm_s (unitMultiIndex 0)] at hu0
      simp_rw [hterm_s] at hu0
      have hfac : (-1 : ℂ) ^ multiIndexAbs α *
          ∫ z, w z * oseenTestExpr T lam s (sepTest a ψ) hφ z ∂(torusSpaceMeasure T) = 0 := by
        rw [integral_mul_oseenTestExpr_eq hw_deriv.2.1 hφ, ← hu0]
        simp only [Fin.sum_univ_three]; ring
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (by norm_num))
    have hvan_cs (χ : 𝓢(Euclid3, ℂ)) (hχ : HasCompactSupport χ) :
        ∫ x, (timeMode T w k x + 0) * oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam
          (EuclideanSpace.single 0 1) χ x = 0 := by
      simp only [add_zero]
      exact integral_timeMode_oseenEllipticOp_eq_zero_of_oseenTestExpr_zero
        hw_deriv.2.1 hw_van k χ hχ
    have h0 := ae_eq_zero_of_integral_oseenEllipticOp_cs_eq_zero (cΔ := -1) (by norm_num)
      (EuclideanSpace.single 0 1) hq.le hq.le (memLp_timeMode_of_memLp hq.le hw_mem k)
      MemLp.zero hvan_cs
    exact h0.mono fun x hx ↦ by simpa using hx
  have hDu0_coord_zero (j : Fin 3) : (fun z ↦ Du z (j, 0)) =ᵐ[torusSpaceMeasure T] 0 :=
    hweak_zero j (unitMultiIndex 0) (hhess.1 j 0) (memLp_piLp_coord_torus hDu0_mem j)
  have hDu0_zero : (fun z ↦ gradCol (Du z) 0) =ᵐ[torusSpaceMeasure T] 0 :=
    (ae_all_iff.mpr hDu0_coord_zero).mono fun z hz ↦ by ext j; rw [gradCol_apply]; exact hz j
  have hD2u_zero : D2u =ᵐ[torusSpaceMeasure T] 0 := by
    have hall : ∀ᵐ z ∂(torusSpaceMeasure T), ∀ j l m : Fin 3, D2u z (j, l, m) = 0 :=
      ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun m ↦
        hweak_zero j (unitMultiIndex l + unitMultiIndex m) (hhess.2 j l m).1
          (memLp_piLp_coord_torus hD2u_mem (j, l, m))
    exact hall.mono fun z hz ↦ by ext ⟨j, l, m⟩; exact hz j l m
  have hWt_zero : Wt =ᵐ[torusSpaceMeasure T] 0 := by
    refine (ae_all_iff.mpr fun j ↦ ?_).mono fun z hz ↦ by ext j; exact hz j
    filter_upwards [hbal j, hD2u_zero, hDu0_coord_zero j, hDp_coord_zero j]
      with z hb hd2 hd0 hdp
    have h1 : D2u z = 0 := hd2
    have h2 : Du z (j, 0) = 0 := hd0
    have h3 : Dp z j = 0 := hdp
    simp only [h1, h2, h3, PiLp.zero_apply, Finset.sum_const_zero, sub_zero, mul_zero,
      add_zero] at hb
    exact hb
  exact ⟨hWt_zero, hD2u_zero, hDu0_zero, hDp_zero⟩

end TorusOseenLqLiouville

/-! ### Part 2(ii): Torus-Space Mixed-$L^1;L^r$ Oseen Liouville Vanishing -/

section TorusOseenMixedLiouville

private lemma ae_const_of_forall_integral_partialDerivReal_eq_zero {f : Euclid3 → ℂ}
    (hf : LocallyIntegrable f volume)
    (hvan : ∀ (m : Fin 3) (φ : Euclid3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, f x * (partialDerivReal m φ x : ℂ) = 0) :
    ∃ c : ℂ, f =ᵐ[volume] fun _ ↦ c := by
  let Ω : TopologicalSpace.Opens Euclid3 := ⊤
  let T : 𝓓'(Ω, ℂ) := Distribution.ofFun Ω f volume ⊤
  have hloc_on : LocallyIntegrableOn f Ω volume := hf.locallyIntegrableOn _
  have hT_zero (v : Euclid3) : ∂_{v} T = 0 := by
    ext φ
    rw [Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc_on,
      zero_apply, neg_eq_zero]
    have hφ_cd : ContDiff ℝ ∞ (φ : Euclid3 → ℝ) := φ.contDiff
    have hφ_cs : HasCompactSupport (φ : Euclid3 → ℝ) := φ.hasCompactSupport
    have hv_eq : v = ∑ m : Fin 3, (v m) • EuclideanSpace.single m (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, Fin.sum_univ_three]
    have hld_eq (x : Euclid3) :
        ∂_{v} φ x = ∑ m : Fin 3, v m * partialDerivReal m (φ : Euclid3 → ℝ) x := by
      rw [TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ), TestFunction.lineDerivCLM_apply]
      simp only [le_top, ↓reduceIte]
      rw [(hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, partialDerivReal_apply]
    have hi (m : Fin 3) := integrable_loc_mul_real hf
      (contDiff_partialDerivReal m hφ_cd) (hasCompactSupport_partialDerivReal m hφ_cs)
    have hrew : (fun x ↦ (∂_{v} φ x) • f x) = fun x ↦ ∑ m : Fin 3,
        (v m : ℂ) * (f x * (partialDerivReal m (φ : Euclid3 → ℝ) x : ℂ)) := by
      ext x; rw [hld_eq x, Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by push_cast; ring
    rw [hrew, integral_finsetSum Finset.univ fun m _ ↦ (hi m).const_mul _]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [integral_const_mul, hvan m _ hφ_cd hφ_cs, mul_zero]
  obtain ⟨c, hc, -⟩ :=
    T.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero volume isConnected_univ hT_zero
  exact ⟨c, by simpa [Ω, Measure.restrict_univ] using
    Distribution.ofFun_injective hloc_on (locallyIntegrableOn_const c) hc⟩

/-- Torus-space mixed-$L^1;L^r$ Liouville vanishing for the homogeneous modified time-periodic Oseen
system: if $u = u_1 + u_2$ with $u_1 \in L^1(\mathbb{T}_{\mathcal{T}}; L^{r_0}(\mathbb{R}^3))$ and
$u_2 \in L^1(\mathbb{T}_{\mathcal{T}}; L^r(\mathbb{R}^3))$ ($1 \le r_0, r$), then $u = 0$ a.e. and
$\mathfrak{p}(t, x) = d(t)$ a.e. for some purely time-dependent function $d$. -/
theorem bruhat_torus_oseen_liouville_mixed {T : ℝ} [Fact (0 < T)] {lam s : ℝ} (_hlam : 0 < lam)
    {u : AddCircle T × Euclid3 → Vec3C} {p : AddCircle T × Euclid3 → ℂ}
    (hpde : IsDistributionalModifiedTimePeriodicOseen T lam s 0 u p)
    {r₀ r : ℝ} {u₁ u₂ : AddCircle T × Euclid3 → Vec3C}
    (hr₀ : 1 ≤ r₀) (hr : 1 ≤ r) (hu_eq : u = u₁ + u₂)
    (hu₁ : MemMixedTorusSpaceLp T 1 r₀ u₁) (hu₂ : MemMixedTorusSpaceLp T 1 r u₂) :
    u =ᵐ[torusSpaceMeasure T] 0 ∧
      ∃ d : AddCircle T → ℂ, p =ᵐ[torusSpaceMeasure T] fun z ↦ d z.1 := by
  -- Step 1: Testing `momentum_singleCoord` on `Δψ` cancels `p` and gives `u =ᵐ 0`.
  have hu_coord_zero (j : Fin 3) : (fun z ↦ u z j) =ᵐ[torusSpaceMeasure T] 0 := by
    have hu₁j := memMixedTorusSpaceLp_piLp_coord hr₀ hu₁ j
    have hu₂j := memMixedTorusSpaceLp_piLp_coord hr hu₂ j
    have h_uj_loc := locallyIntegrable_piLp_coord_torus hpde.1 j
    refine ae_eq_zero_of_forall_timeMode_ae_eq_zero h_uj_loc fun k ↦ ?_
    have htm_split : timeMode T (fun z ↦ u z j) k =ᵐ[volume]
        fun x ↦ timeMode T (fun z ↦ u₁ z j) k x + timeMode T (fun z ↦ u₂ z j) k x := by
      filter_upwards
        [ae_integrable_time_slice_of_locallyIntegrable
          (locallyIntegrable_of_memMixedTorusSpaceLp hr₀ hu₁j),
         ae_integrable_time_slice_of_locallyIntegrable
          (locallyIntegrable_of_memMixedTorusSpaceLp hr hu₂j)] with x h1 h2
      have hfun : (fun t ↦ u (t, x) j) = (fun t ↦ u₁ (t, x) j) + (fun t ↦ u₂ (t, x) j) :=
        funext fun _ ↦ by rw [hu_eq]; rfl
      rw [timeMode, hfun, fourierCoeff.add h1 h2]; rfl
    have h_oseen_lap {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t)
        {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
        ∫ z, u z j * oseenTestExpr T lam s (sepTest a (lapReal ψ))
          (isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
            (contDiff_lapReal hψ_cd) (hasCompactSupport_lapReal hψ_cs)) z
          ∂(torusSpaceMeasure T) = 0 := by
      have hφ := isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
        (contDiff_lapReal hψ_cd) (hasCompactSupport_lapReal hψ_cs)
      have hmom := momentum_singleCoord hpde j hφ
      have hp_zero : ∫ z, p z * liftTest T (spaceMultiPartialSpaceTime (unitMultiIndex j)
          (sepTest a (lapReal ψ))) (hφ.spaceMultiPartial _) z ∂(torusSpaceMeasure T) = 0 := by
        have hp0 := integral_p_laplacian_sepTest_eq_zero hpde ha_cd ha_per
          (contDiff_partialDerivReal j hψ_cd) (hasCompactSupport_partialDerivReal j hψ_cs)
        rw [← hp0, ← integral_finsetSum Finset.univ fun m _ ↦
          integrable_loc_mul_liftTest hpde.2.1 _]
        refine integral_congr_ae (Eventually.of_forall fun ⟨t, x⟩ ↦ ?_)
        obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
        dsimp only
        rw [liftTest_coe,
          spaceMultiPartialSpaceTime_sepTest (unitMultiIndex j) a (contDiff_lapReal hψ_cd),
          multiIndexPartialDeriv_unitMultiIndex]
        simp only [liftTest_coe, sepTest, partialDerivReal_lapReal j hψ_cd x,
          Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
      rw [integral_sub (integrable_mul_oseenTestExpr lam s h_uj_loc hφ)
          (integrable_loc_mul_liftTest hpde.2.1 (hφ.spaceMultiPartial _)),
        hp_zero, sub_zero] at hmom
      exact hmom
    have hvan_cs (χ : 𝓢(Euclid3, ℂ)) (hχ : HasCompactSupport χ) :
        ∫ x, (timeMode T (fun z ↦ u₁ z j) k x + timeMode T (fun z ↦ u₂ z j) k x) *
          oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam
            (EuclideanSpace.single 0 1) (Δ χ) x = 0 := by
      rw [integral_congr_ae (htm_split.symm.mono fun x hx ↦ congrArg (· * _) hx)]
      refine integral_linear_op_complex_zero_of_real_zero
        (L := fun f ↦ oseenEllipticOp (-1) (s + 2 * π * (k : ℝ) / T) lam
          (EuclideanSpace.single 0 1) (Δ f))
        (fun f g ↦ by
          have hΔ : Δ (f + g) = Δ f + Δ g := by
            rw [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_add,
              SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacianCLM_eq]
          rw [hΔ, oseenEllipticOp_add])
        (fun a f ↦ by
          have hΔ : Δ (a • f) = a • Δ f := by
            rw [← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_smul, SchwartzMap.laplacianCLM_eq]
          rw [hΔ, oseenEllipticOp_smul])
        (fun hf ↦ hasCompactSupport_oseenEllipticOp_schwartz
          (hasCompactSupport_laplacian_schwartz hf))
        (locallyIntegrable_timeMode_of_locallyIntegrable h_uj_loc k)
        (fun ψ hψ_cd hψ_cs ↦ ?_) χ hχ
      rw [show Δ (realToSchwartz hψ_cd hψ_cs) =
          realToSchwartz (contDiff_lapReal hψ_cd) (hasCompactSupport_lapReal hψ_cs) from
            SchwartzMap.ext fun x ↦ laplacian_realToSchwartz hψ_cd hψ_cs x]
      exact integral_timeMode_oseenEllipticOp_real_eq_zero h_uj_loc k
        (contDiff_lapReal hψ_cd) (hasCompactSupport_lapReal hψ_cs)
        (h_oseen_lap (contDiff_cosMode T k) (periodic_cosMode k) hψ_cd hψ_cs)
        (h_oseen_lap (contDiff_sinMode T k) (periodic_sinMode k) hψ_cd hψ_cs)
    exact htm_split.trans (ae_eq_zero_of_integral_oseenEllipticOp_laplacian_cs_eq_zero (cΔ := -1)
      (by norm_num) (EuclideanSpace.single 0 1) hr₀ hr
      (memLp_timeMode_of_memMixedTorusSpaceLp hr₀ hu₁j k)
      (memLp_timeMode_of_memMixedTorusSpaceLp hr hu₂j k) hvan_cs)
  have hu_zero : u =ᵐ[torusSpaceMeasure T] 0 :=
    (ae_all_iff.mpr hu_coord_zero).mono fun z hz ↦ by ext j; exact hz j
  -- Step 2: With `u =ᵐ 0`, every Fourier mode `p_k` is a.e. constant; pairing `p` against a
  -- normalized spatial bump builds `d`.
  have hp_mode_const (k : ℤ) : ∃ c : ℂ, timeMode T p k =ᵐ[volume] fun _ ↦ c := by
    refine ae_const_of_forall_integral_partialDerivReal_eq_zero
      (locallyIntegrable_timeMode_of_locallyIntegrable hpde.2.1 k) fun m ψ hψ_cd hψ_cs ↦ ?_
    have hp_sep {a : ℝ → ℝ} (ha_cd : ContDiff ℝ ∞ a) (ha_per : ∀ t, a (t + T) = a t) :
        ∫ q, p q * liftTest T (sepTest a (partialDerivReal m ψ))
          (isPeriodicSpaceTimeTest_sepTest ha_cd ha_per
            (contDiff_partialDerivReal m hψ_cd) (hasCompactSupport_partialDerivReal m hψ_cs)) q
          ∂(torusSpaceMeasure T) = 0 := by
      have hφ := isPeriodicSpaceTimeTest_sepTest ha_cd ha_per hψ_cd hψ_cs
      have hmom := momentum_singleCoord hpde m hφ
      have hu0 : ∫ q, u q m * oseenTestExpr T lam s (sepTest a ψ) hφ q
          ∂(torusSpaceMeasure T) = 0 := by
        rw [integral_congr_ae (g := fun _ ↦ (0 : ℂ)) (hu_zero.mono fun q hq ↦ by simp [hq]),
          integral_zero]
      rw [integral_sub (integrable_mul_oseenTestExpr lam s
            (locallyIntegrable_piLp_coord_torus hpde.1 m) hφ)
          (integrable_loc_mul_liftTest hpde.2.1 (hφ.spaceMultiPartial _)),
        hu0, zero_sub, neg_eq_zero] at hmom
      rw [← hmom]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ congrArg (p q * ·)
        (liftTest_congr _ _ (by
          rw [spaceMultiPartialSpaceTime_sepTest (unitMultiIndex m) a hψ_cd,
            multiIndexPartialDeriv_unitMultiIndex]) q))
    rw [← integral_cos_add_I_sin_sepTest hpde.2.1 k
      (contDiff_partialDerivReal m hψ_cd) (hasCompactSupport_partialDerivReal m hψ_cs),
      hp_sep (contDiff_cosMode T k) (periodic_cosMode k),
      hp_sep (contDiff_sinMode T k) (periodic_sinMode k), mul_zero, add_zero]
  choose c hc using hp_mode_const
  let b : ContDiffBump (0 : Euclid3) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let χ : Euclid3 → ℝ := b.normed volume
  let d : AddCircle T → ℂ := fun t ↦ ∫ x, (χ x : ℂ) * p (t, x)
  have hχp_int : Integrable (fun q : AddCircle T × Euclid3 ↦ (χ q.2 : ℂ) * p q)
      (torusSpaceMeasure T) := by
    have hχ_cs : HasCompactSupport χ := b.hasCompactSupport_normed
    have hcs_prod : HasCompactSupport (fun q : AddCircle T × Euclid3 ↦ (χ q.2 : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hχ_cs.isCompact)
        fun q hq ↦ ⟨Set.mem_univ _, subset_tsupport χ fun h0 ↦
          hq (by dsimp only; rw [h0, Complex.ofReal_zero])⟩
    simpa only [smul_eq_mul, Function.comp_def] using
      hpde.2.1.integrable_smul_left_of_hasCompactSupport
        (Complex.continuous_ofReal.comp ((b.contDiff_normed (n := (⊤ : ℕ∞))).continuous.comp
          continuous_snd)) hcs_prod
  have hd_int : Integrable d (@AddCircle.haarAddCircle T _) := hχp_int.integral_prod_left
  have hd_loc :
      LocallyIntegrable (fun q : AddCircle T × Euclid3 ↦ d q.1) (torusSpaceMeasure T) := by
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    set S : Set Euclid3 := Prod.snd '' K
    have hK_sub : K ⊆ Set.univ ×ˢ S := fun z hz ↦ ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
    refine IntegrableOn.mono_set ?_ hK_sub
    rw [IntegrableOn, torusSpaceMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]
    have hfin : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hK.image continuous_snd).measure_lt_top⟩
    simpa using hd_int.mul_prod (integrable_const (1 : ℂ) (μ := volume.restrict S))
  have hcoeff_d (k : ℤ) : fourierCoeff d k = c k := by
    calc fourierCoeff d k
        = ∫ t, fourier (T := T) (-k) t * (∫ x, (χ x : ℂ) * p (t, x))
            ∂(@AddCircle.haarAddCircle T _) := rfl
      _ = ∫ t, ∫ x, fourier (T := T) (-k) t * ((χ x : ℂ) * p (t, x))
            ∂volume ∂(@AddCircle.haarAddCircle T _) :=
          integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm)
      _ = ∫ x, ∫ t, fourier (T := T) (-k) t * ((χ x : ℂ) * p (t, x))
            ∂(@AddCircle.haarAddCircle T _) ∂volume :=
          integral_integral_swap (integrable_fourier_mul_of_integrable hχp_int k)
      _ = ∫ x, (χ x : ℂ) * timeMode T p k x ∂volume := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only; rw [timeMode_apply, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      _ = ∫ x, (χ x : ℂ) * c k ∂volume :=
          integral_congr_ae ((hc k).mono fun x hx ↦ congrArg ((χ x : ℂ) * ·) hx)
      _ = ((∫ x, χ x : ℝ) : ℂ) * c k := by rw [integral_mul_const, integral_complex_ofReal]
      _ = c k := by rw [b.integral_normed, Complex.ofReal_one, one_mul]
  have hp_sub_zero :
      (fun q : AddCircle T × Euclid3 ↦ p q - d q.1) =ᵐ[torusSpaceMeasure T] 0 := by
    refine ae_eq_zero_of_forall_timeMode_ae_eq_zero (hpde.2.1.sub hd_loc) fun k ↦ ?_
    filter_upwards [ae_integrable_time_slice_of_locallyIntegrable hpde.2.1, hc k]
      with x hx_int hck
    have hsub : (fun t ↦ p (t, x) - d t) = (fun t ↦ p (t, x)) + (fun t ↦ (-1 : ℂ) * d t) := by
      ext t; simp only [Pi.add_apply]; ring
    rw [timeMode, hsub, fourierCoeff.add hx_int (hd_int.const_mul (-1 : ℂ)),
      Pi.add_apply, fourierCoeff.const_mul, hcoeff_d k]
    change timeMode T p k x + -1 * c k = 0
    rw [hck]; ring
  exact ⟨hu_zero, d, hp_sub_zero.mono fun q hq ↦ sub_eq_zero.mp hq⟩

end TorusOseenMixedLiouville

end TauCeti.PDE
