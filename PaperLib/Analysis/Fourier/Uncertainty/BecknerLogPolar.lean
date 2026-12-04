module

public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLogHecke
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic

import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Log-Polar Spherical-Harmonic Decomposition for $d$-Dimensional Beckner Uncertainty

This module constructs the log-polar radial spherical-harmonic mode projections `radialMode`
on `EuclideanSpace ℝ (Fin d)` and proves the $L^2$ Parseval/Plancherel decompositions for
weighted radial and logarithmic moments (`memLp_radialMode_weighted`, `parseval_radialMode_nonneg`,
`radialMode_log_eq_sum`).

## Main declarations

* `MeasureTheory.sphericalHarmonicModePoly`, `MeasureTheory.sphericalHarmonicModeFun`
* `MeasureTheory.logPolarLift`, `MeasureTheory.radialMode`
* `MeasureTheory.memLp_radialMode_weighted`, `MeasureTheory.parseval_radialMode_nonneg`,
  `MeasureTheory.radialMode_log_eq_sum`

## Source correspondence

* William Beckner, *Pitt's inequality and the uncertainty principle*, Proc. Amer. Math. Soc. 123
  (1995), no. 6, 1897–1905.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace

namespace MeasureTheory

/-- Homogeneous harmonic polynomial representative of the spherical-harmonic basis element `ι`
on `ℝ^d`. -/
noncomputable def sphericalHarmonicModePoly {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    MvPolynomial (Fin d) ℝ :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d)
  let hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) ι
  let Y := (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose
  let hY := (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose_spec.1
  (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY).choose

/-- Continuous spherical-harmonic representative on the unit sphere `S^{d-1}` corresponding to
basis index `ι`. -/
noncomputable def sphericalHarmonicModeFun {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) ι
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose

theorem sphericalHarmonicModePoly_mem {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    sphericalHarmonicModePoly hd ι ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ι.1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) ι
  let hY := (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose_spec.1
  exact (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY).choose_spec.1

theorem sphereEval_sphericalHarmonicModePoly {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    MvPolynomial.sphereEval (sphericalHarmonicModePoly hd ι) = sphericalHarmonicModeFun hd ι := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) ι
  let hY := (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose_spec.1
  exact (MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY).choose_spec.2

private lemma toLp_sphericalHarmonicModeFun {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    ContinuousMap.toLp 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) ℝ
        (sphericalHarmonicModeFun hd ι) =
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d) ι := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let hmem := MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) ι
  exact (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hmem).choose_spec.2

/-- Log-polar unitary lift `(u, θ) ↦ e^{(d/2) u} f(e^u θ)` on `ℝ × S^{d-1}`. -/
noncomputable def logPolarLift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℂ :=
  (Real.exp (((d : ℝ) / 2) * u) : ℂ) * f (Real.exp u • (θ : EuclideanSpace ℝ (Fin d)))

theorem logPolarLift_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (u : ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    logPolarLift f u θ =
      (Real.exp (((d : ℝ) / 2) * u) : ℂ) * f (Real.exp u • (θ : EuclideanSpace ℝ (Fin d))) := by
  unfold logPolarLift; rfl

@[simp] theorem logPolarLift_zero {d : ℕ} (u : ℝ)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    logPolarLift (0 : EuclideanSpace ℝ (Fin d) → ℂ) u θ = 0 := by
  rw [logPolarLift_apply]; simp

/-- Spherical-harmonic radial coefficient `∫_{S^{d-1}} logPolarLift f u θ · Y_ι(θ) dσ(θ)` on `ℝ`. -/
noncomputable def radialMode {d : ℕ} (hd : 1 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)))
    (u : ℝ) : ℂ :=
  ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    logPolarLift f u θ * (sphericalHarmonicModeFun hd ι θ : ℂ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

theorem radialMode_apply {d : ℕ} (hd : 1 ≤ d) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)))
    (u : ℝ) :
    radialMode hd f ι u =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        logPolarLift f u θ * (sphericalHarmonicModeFun hd ι θ : ℂ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  unfold radialMode; rfl

@[simp] theorem radialMode_zero {d : ℕ} (hd : 1 ≤ d)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)))
    (u : ℝ) :
    radialMode hd (0 : EuclideanSpace ℝ (Fin d) → ℂ) ι u = 0 := by
  rw [radialMode_apply]; simp

private lemma quasiMeasurePreserving_exp_smul_sphere {d : ℕ} (hd : 1 ≤ d) :
    QuasiMeasurePreserving
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp p.1 • (p.2 : EuclideanSpace ℝ (Fin d)))
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let φ : ℝ × sphere (0 : E) 1 → E := fun p ↦ Real.exp p.1 • (p.2 : E)
  have hφ_meas : Measurable φ :=
    (Real.continuous_exp.comp continuous_fst).measurable.smul
      (continuous_subtype_val.measurable.comp measurable_snd)
  refine ⟨hφ_meas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hs]
  have hmap_zero : (volume.prod σ) (φ ⁻¹' s) =
      ∫⁻ p : ℝ × sphere (0 : E) 1, s.indicator (1 : E → ℝ≥0∞) (φ p) ∂(volume.prod σ) := by
    rw [← lintegral_indicator_one (hs.preimage hφ_meas)]
    rfl
  rw [hmap_zero]
  have hswap0 :
      (∫⁻ p : ℝ × sphere (0 : E) 1, s.indicator (1 : E → ℝ≥0∞) (φ p) ∂(volume.prod σ)) =
        ∫⁻ θ : sphere (0 : E) 1, ∫⁻ u : ℝ, s.indicator (1 : E → ℝ≥0∞) (φ (u, θ)) ∂volume ∂σ :=
    lintegral_prod_symm' (fun p : ℝ × sphere (0 : E) 1 ↦ s.indicator (1 : E → ℝ≥0∞) (φ p))
      ((measurable_one.indicator hs).comp hφ_meas)
  rw [hswap0]
  have h_all : (∫⁻ θ : sphere (0 : E) 1, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)) ∂volume ∂σ) = 0 := by
    rw [← TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hs),
      lintegral_indicator_one hs, hs0]
  have h_ae_θ : ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)) = 0 := by
    have hm_int : Measurable fun θ : sphere (0 : E) 1 ↦ ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)) := by
      have hm_pair : Measurable fun p : sphere (0 : E) 1 × ℝ ↦
          ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E - 1)) *
            s.indicator (1 : E → ℝ≥0∞) (p.2 • (p.1 : E)) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
          ((measurable_one.indicator hs).comp
            (measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)))
      exact hm_pair.lintegral_prod_right'
    exact (lintegral_eq_zero_iff hm_int).mp h_all
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h_ae_θ] with θ hθ
  have hθ' : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)) = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp hθ
    exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      ((measurable_one.indicator hs).comp
        (measurable_id.smul (measurable_const : Measurable fun _ : ℝ ↦ (θ : E))))
  have h_ind_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)) = 0 := by
    filter_upwards [hθ', ae_restrict_mem measurableSet_Ioi] with r hr hr0
    have hpow_ne : ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos hr0 _)).ne'
    exact (mul_eq_zero.mp hr).resolve_left hpow_ne
  have himage : Real.exp '' Set.univ = Ioi (0 : ℝ) := by rw [Set.image_univ, Real.range_exp]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r ↦ s.indicator (1 : E → ℝ≥0∞) (r • (θ : E)))
  rw [himage, Measure.restrict_univ] at hjac
  rw [lintegral_congr_ae h_ind_ae, lintegral_zero] at hjac
  have h_ae_u : ∀ᵐ u : ℝ ∂volume,
      ENNReal.ofReal |Real.exp u| * s.indicator (1 : E → ℝ≥0∞) (Real.exp u • (θ : E)) = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp hjac.symm
    exact (ENNReal.measurable_ofReal.comp (Real.continuous_exp.abs.measurable)).mul
      ((measurable_one.indicator hs).comp
        ((Real.continuous_exp.measurable).smul (measurable_const : Measurable fun _ : ℝ ↦ (θ : E))))
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h_ae_u] with u hu
  have hexp_ne : ENNReal.ofReal |Real.exp u| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (abs_pos.mpr (Real.exp_pos u).ne')).ne'
  exact (mul_eq_zero.mp hu).resolve_left hexp_ne

private lemma lintegral_polar_logPolarLift_nonneg {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ} (hw_meas : Measurable w)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume) :
    (∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (w (Real.log ‖x‖) * ‖f x‖ ^ 2)) =
      ∫⁻ u : ℝ, ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (w u * ‖logPolarLift f u θ‖ ^ 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0,
    fun h ↦ by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hfin : Module.finrank ℝ E = d := by simp [E]
  obtain ⟨g, hg_sm, hg_ae⟩ := hf_meas
  have hg_meas : Measurable g := hg_sm.measurable
  have hcongr1 :
      (∫⁻ x : E, ENNReal.ofReal (w (Real.log ‖x‖) * ‖f x‖ ^ 2)) =
        ∫⁻ x : E, ENNReal.ofReal (w (Real.log ‖x‖) * ‖g x‖ ^ 2) :=
    lintegral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_ae_prod :
      (fun p : ℝ × sphere (0 : E) 1 ↦ f (Real.exp p.1 • (p.2 : E))) =ᵐ[volume.prod σ]
        fun p : ℝ × sphere (0 : E) 1 ↦ g (Real.exp p.1 • (p.2 : E)) :=
    (quasiMeasurePreserving_exp_smul_sphere hd).ae_eq_comp hg_ae
  have hm_prod : Measurable fun p : ℝ × sphere (0 : E) 1 ↦
      ENNReal.ofReal (w p.1 * ‖logPolarLift g p.1 p.2‖ ^ 2) := by
    have hm1 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ w p.1 := hw_meas.comp measurable_fst
    have hm2 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦
        Real.exp (((d : ℝ) / 2) * p.1) := by fun_prop
    have hm3 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ g (Real.exp p.1 • (p.2 : E)) :=
      hg_meas.comp ((Real.continuous_exp.comp continuous_fst).measurable.smul
        (continuous_subtype_val.measurable.comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      (hm1.mul (((Complex.continuous_ofReal.measurable.comp hm2).mul hm3).norm.pow_const 2))
  have hcongr2 :
      (∫⁻ u : ℝ, ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (w u * ‖logPolarLift f u θ‖ ^ 2) ∂σ) =
        ∫⁻ u : ℝ, ∫⁻ θ : sphere (0 : E) 1, ENNReal.ofReal (w u * ‖logPolarLift g u θ‖ ^ 2) ∂σ := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with u hu
    refine lintegral_congr_ae ?_
    filter_upwards [hu] with θ hθ
    simp [logPolarLift, hθ]
  rw [hcongr1, hcongr2]
  have hmeas_F : Measurable fun x : E ↦ ENNReal.ofReal (w (Real.log ‖x‖) * ‖g x‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((hw_meas.comp (Real.measurable_log.comp continuous_norm.measurable)).mul
        (hg_meas.norm.pow_const 2))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_F]
  have h_ray (θ : sphere (0 : E) 1) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal (w (Real.log ‖r • (θ : E)‖) * ‖g (r • (θ : E))‖ ^ 2)) =
        ∫⁻ u : ℝ, ENNReal.ofReal (w u * ‖logPolarLift g u θ‖ ^ 2) := by
    have himage : Real.exp '' Set.univ = Ioi (0 : ℝ) := by rw [Set.image_univ, Real.range_exp]
    rw [← himage]
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      MeasurableSet.univ (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
      Real.exp_injective.injOn
      (fun r ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ENNReal.ofReal (w (Real.log ‖r • (θ : E)‖) * ‖g (r • (θ : E))‖ ^ 2))
    rw [Measure.restrict_univ] at hjac
    rw [hjac]
    refine lintegral_congr fun u ↦ ?_
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, ← ENNReal.ofReal_mul (pow_nonneg hexp.le _), ← ENNReal.ofReal_mul hexp.le]
    congr 1
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hexp.le, Real.log_exp,
      hfin, logPolarLift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_pow]
    have hpow : Real.exp u * Real.exp u ^ (d - 1) = Real.exp (((d : ℝ) / 2) * u) ^ 2 := by
      rw [← pow_succ', Nat.sub_add_cancel hd, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
    have hmul_eq : (Real.exp u : ℝ) *
        (Real.exp u ^ (d - 1) * (w u * ‖g (Real.exp u • (θ : E))‖ ^ 2)) =
        w u * (Real.exp (((d : ℝ) / 2) * u) ^ 2 * ‖g (Real.exp u • (θ : E))‖ ^ 2) := by
      linear_combination (w u * ‖g (Real.exp u • (θ : E))‖ ^ 2) * hpow
    exact hmul_eq
  simp_rw [h_ray]
  let G : ℝ × sphere (0 : E) 1 → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (w p.1 * ‖logPolarLift g p.1 p.2‖ ^ 2)
  have hswap : (∫⁻ θ : sphere (0 : E) 1, ∫⁻ u : ℝ, G (u, θ) ∂volume ∂σ) =
      ∫⁻ u : ℝ, ∫⁻ θ : sphere (0 : E) 1, G (u, θ) ∂σ := by
    rw [← MeasureTheory.lintegral_prod_symm' G hm_prod,
      MeasureTheory.lintegral_prod _ hm_prod.aemeasurable]
  exact hswap

private lemma integrable_logPolar_nonneg_iff {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ u, 0 ≤ w u)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w (Real.log ‖x‖) * ‖f x‖ ^ 2) volume ↔
      Integrable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        w p.1 * ‖logPolarLift f p.1 p.2‖ ^ 2)
        (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hm_x : AEStronglyMeasurable
      (fun x : E ↦ w (Real.log ‖x‖) * ‖f x‖ ^ 2) volume :=
    ((hw_meas.comp (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable).mul
      (hf_meas.norm.pow 2)
  have hm_p : AEStronglyMeasurable
      (fun p : ℝ × sphere (0 : E) 1 ↦ w p.1 * ‖logPolarLift f p.1 p.2‖ ^ 2) (volume.prod σ) := by
    have hm_f : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦
        f (Real.exp p.1 • (p.2 : E))) (volume.prod σ) :=
      hf_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_exp_smul_sphere hd)
    have hm1 : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦ w p.1) (volume.prod σ) :=
      (hw_meas.comp measurable_fst).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun p : ℝ × sphere (0 : E) 1 ↦
        (Real.exp (((d : ℝ) / 2) * p.1) : ℂ)) (volume.prod σ) := by
      exact (by fun_prop : Continuous fun p : ℝ × sphere (0 : E) 1 ↦
        (Real.exp (((d : ℝ) / 2) * p.1) : ℂ)).aestronglyMeasurable
    exact hm1.mul ((hm2.mul hm_f).norm.pow 2)
  have hm_prod_p : AEMeasurable
      (fun p : ℝ × sphere (0 : E) 1 ↦ ENNReal.ofReal (w p.1 * ‖logPolarLift f p.1 p.2‖ ^ 2))
      (volume.prod σ) := ENNReal.measurable_ofReal.comp_aemeasurable hm_p.aemeasurable
  have hl_eq :
      (∫⁻ x : E, ‖w (Real.log ‖x‖) * ‖f x‖ ^ 2‖ₑ) =
        ∫⁻ p : ℝ × sphere (0 : E) 1,
          ‖w p.1 * ‖logPolarLift f p.1 p.2‖ ^ 2‖ₑ ∂(volume.prod σ) := by
    rw [lintegral_congr_ae (ae_of_all _ fun x ↦
          Real.eNorm_eq_ofReal (mul_nonneg (hw_nn _) (sq_nonneg _))),
      lintegral_congr_ae (ae_of_all _ fun p ↦
          Real.eNorm_eq_ofReal (mul_nonneg (hw_nn _) (sq_nonneg _))),
      lintegral_polar_logPolarLift_nonneg hd hw_meas hf_meas,
      ← lintegral_prod _ hm_prod_p]
  exact ⟨fun hx ↦ ⟨hm_p, by rw [HasFiniteIntegral, ← hl_eq]; exact hx.2⟩,
    fun hp ↦ ⟨hm_x, by rw [HasFiniteIntegral, hl_eq]; exact hp.2⟩⟩

private lemma integral_polar_logPolarLift_nonneg {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ u, 0 ≤ w u)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w (Real.log ‖x‖) * ‖f x‖ ^ 2)
      volume) :
    (∫ x : EuclideanSpace ℝ (Fin d), w (Real.log ‖x‖) * ‖f x‖ ^ 2) =
      ∫ u : ℝ, w u * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖logPolarLift f u θ‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  have hp_int := (integrable_logPolar_nonneg_iff hd hw_meas hw_nn hf_meas).mp hf_int
  have h1 := ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ mul_nonneg (hw_nn _) (sq_nonneg _))
  have h2 := lintegral_polar_logPolarLift_nonneg hd hw_meas hf_meas
  have hinner_int : ∀ᵐ u : ℝ ∂volume,
      Integrable (fun θ : sphere (0 : E) 1 ↦ w u * ‖logPolarLift f u θ‖ ^ 2) σ :=
    hp_int.prod_right_ae
  have houter_int : Integrable (fun u : ℝ ↦ ∫ θ : sphere (0 : E) 1,
      w u * ‖logPolarLift f u θ‖ ^ 2 ∂σ) volume := hp_int.integral_prod_left
  have h3 := ofReal_integral_eq_lintegral_ofReal houter_int (by
    filter_upwards [hinner_int] with u hu
    exact integral_nonneg fun θ ↦ mul_nonneg (hw_nn u) (sq_nonneg _))
  have h_ae_u :
      (fun u : ℝ ↦ ∫⁻ θ : sphere (0 : E) 1,
        ENNReal.ofReal (w u * ‖logPolarLift f u θ‖ ^ 2) ∂σ) =ᵐ[volume]
        fun u : ℝ ↦ ENNReal.ofReal
          (∫ θ : sphere (0 : E) 1, w u * ‖logPolarLift f u θ‖ ^ 2 ∂σ) := by
    filter_upwards [hinner_int] with u hu
    exact (ofReal_integral_eq_lintegral_ofReal hu
      (ae_of_all _ fun θ ↦ mul_nonneg (hw_nn u) (sq_nonneg _))).symm
  rw [h2, lintegral_congr_ae h_ae_u, ← h3] at h1
  have h_eq := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hw_nn _) (sq_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg fun u ↦
      integral_nonneg fun θ ↦ mul_nonneg (hw_nn u) (sq_nonneg _))] at h_eq
  rw [h_eq]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  exact integral_const_mul (w u) _

private lemma parseval_sphere_complex {d : ℕ} (hd : 1 ≤ d)
    {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ}
    (hg : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :
    HasSum
      (fun ι : Σ m : ℕ,
          Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m)) ↦
        ‖∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            g θ * (sphericalHarmonicModeFun hd ι θ : ℂ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere‖ ^ 2)
      (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖g θ‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let b := MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d)
  have hre : MemLp (fun θ ↦ (g θ).re) 2 σ := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.reCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr ?_
    exact (hg.integrable_norm_pow two_ne_zero).mono'
      ((Complex.reCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (g θ)) 2)
  have him : MemLp (fun θ ↦ (g θ).im) 2 σ := by
    refine (memLp_two_iff_integrable_sq_norm
      (Complex.imCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr ?_
    exact (hg.integrable_norm_pow two_ne_zero).mono'
      ((Complex.imCLM.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).norm.pow 2)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (g θ)) 2)
  have hsum_re : HasSum
      (fun ι ↦ (inner ℝ (b ι) (hre.toLp (fun θ ↦ (g θ).re))) ^ 2)
      (‖hre.toLp (fun θ ↦ (g θ).re)‖ ^ 2) := by
    have hs := b.hasSum_inner_mul_inner (hre.toLp (fun θ ↦ (g θ).re)) (hre.toLp (fun θ ↦ (g θ).re))
    rw [real_inner_self_eq_norm_sq] at hs
    refine hs.congr_fun fun ι ↦ ?_
    rw [real_inner_comm (b ι), sq]
  have hsum_im : HasSum
      (fun ι ↦ (inner ℝ (b ι) (him.toLp (fun θ ↦ (g θ).im))) ^ 2)
      (‖him.toLp (fun θ ↦ (g θ).im)‖ ^ 2) := by
    have hs := b.hasSum_inner_mul_inner (him.toLp (fun θ ↦ (g θ).im)) (him.toLp (fun θ ↦ (g θ).im))
    rw [real_inner_self_eq_norm_sq] at hs
    refine hs.congr_fun fun ι ↦ ?_
    rw [real_inner_comm (b ι), sq]
  have h_add := hsum_re.add hsum_im
  have h_coeff (ι) :
      ‖∫ θ : sphere (0 : E) 1, g θ * (sphericalHarmonicModeFun hd ι θ : ℂ) ∂σ‖ ^ 2 =
        (inner ℝ (b ι) (hre.toLp (fun θ ↦ (g θ).re))) ^ 2 +
          (inner ℝ (b ι) (him.toLp (fun θ ↦ (g θ).im))) ^ 2 := by
    let Y := sphericalHarmonicModeFun hd ι
    have h_inner_eq (h : sphere (0 : E) 1 → ℝ) (hh : MemLp h 2 σ) :
        inner ℝ (b ι) (hh.toLp h) = ∫ θ : sphere (0 : E) 1, Y θ * h θ ∂σ := by
      rw [← toLp_sphericalHarmonicModeFun hd ι, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σ Y, hh.coeFn_toLp] with θ h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        mul_comm]
    rw [h_inner_eq _ hre, h_inner_eq _ him]
    have h_int_re : Integrable (fun θ : sphere (0 : E) 1 ↦ (g θ).re * Y θ) σ := by
      have hY_mem : MemLp (fun θ ↦ Y θ) 2 σ := (Y.continuous.memLp_of_hasCompactSupport
        (.of_compactSpace _) : MemLp (Y : sphere (0 : E) 1 → ℝ) 2 σ)
      exact (hre.integrable_mul hY_mem).congr (ae_of_all _ fun θ ↦ by simp)
    have h_int_im : Integrable (fun θ : sphere (0 : E) 1 ↦ (g θ).im * Y θ) σ := by
      have hY_mem : MemLp (fun θ ↦ Y θ) 2 σ := (Y.continuous.memLp_of_hasCompactSupport
        (.of_compactSpace _) : MemLp (Y : sphere (0 : E) 1 → ℝ) 2 σ)
      exact (him.integrable_mul hY_mem).congr (ae_of_all _ fun θ ↦ by simp)
    have h_split : (∫ θ : sphere (0 : E) 1, g θ * (Y θ : ℂ) ∂σ) =
        ((∫ θ : sphere (0 : E) 1, (g θ).re * Y θ ∂σ : ℝ) : ℂ) +
          Complex.I * ((∫ θ : sphere (0 : E) 1, (g θ).im * Y θ ∂σ : ℝ) : ℂ) := by
      have hfn : (fun θ : sphere (0 : E) 1 ↦ g θ * (Y θ : ℂ)) =
          fun θ ↦ (Complex.ofRealCLM ((g θ).re * Y θ) : ℂ) +
            Complex.I * (Complex.ofRealCLM ((g θ).im * Y θ) : ℂ) := by
        ext θ; apply Complex.ext <;> simp
      rw [hfn, integral_add (Complex.ofRealCLM.integrable_comp h_int_re)
        ((Complex.ofRealCLM.integrable_comp h_int_im).const_mul Complex.I),
        Complex.ofRealCLM.integral_comp_comm h_int_re, integral_const_mul,
        Complex.ofRealCLM.integral_comp_comm h_int_im]
      rfl
    rw [h_split, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [mul_comm (Y _)]
    ring
  have h_tot : ‖hre.toLp (fun θ ↦ (g θ).re)‖ ^ 2 + ‖him.toLp (fun θ ↦ (g θ).im)‖ ^ 2 =
      ∫ θ : sphere (0 : E) 1, ‖g θ‖ ^ 2 ∂σ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    have h1 : (∫ θ : sphere (0 : E) 1, ‖(hre.toLp (fun θ ↦ (g θ).re)) θ‖ ^ 2 ∂σ) =
        ∫ θ : sphere (0 : E) 1, (g θ).re ^ 2 ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [hre.coeFn_toLp] with θ hθ; rw [hθ, Real.norm_eq_abs, sq_abs]
    have h2 : (∫ θ : sphere (0 : E) 1, ‖(him.toLp (fun θ ↦ (g θ).im)) θ‖ ^ 2 ∂σ) =
        ∫ θ : sphere (0 : E) 1, (g θ).im ^ 2 ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [him.coeFn_toLp] with θ hθ; rw [hθ, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, ← integral_add (hre.integrable_norm_pow two_ne_zero |>.congr
        (ae_of_all _ fun θ ↦ by simp))
      (him.integrable_norm_pow two_ne_zero |>.congr (ae_of_all _ fun θ ↦ by simp))]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    change (g θ).re ^ 2 + (g θ).im ^ 2 = ‖g θ‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have h_res : HasSum
      (fun ι ↦ ‖∫ θ : sphere (0 : E) 1, g θ * (sphericalHarmonicModeFun hd ι θ : ℂ) ∂σ‖ ^ 2)
      (∫ θ : sphere (0 : E) 1, ‖g θ‖ ^ 2 ∂σ) := by
    rw [← h_tot]
    exact h_add.congr_fun fun ι ↦ h_coeff ι
  exact h_res

private lemma aestronglyMeasurable_logPolarLift {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable
      (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ logPolarLift f p.1 p.2)
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  have hm_f : AEStronglyMeasurable (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      f (Real.exp p.1 • (p.2 : EuclideanSpace ℝ (Fin d))))
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) :=
    hf_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_exp_smul_sphere hd)
  have hm_e : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (Real.exp (((d : ℝ) / 2) * p.1) : ℂ) := by fun_prop
  exact hm_e.aestronglyMeasurable.mul hm_f

theorem memLp_radialMode_weighted {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ} (hw_meas : Measurable w)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_w : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w (Real.log ‖x‖) ^ 2 * ‖f x‖ ^ 2)
      volume)
    (ι : Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) :
    MemLp (fun u : ℝ ↦ (w u : ℂ) * radialMode hd f ι u) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let Y := sphericalHarmonicModeFun hd ι
  have hp_int := (integrable_logPolar_nonneg_iff hd (hw_meas.pow_const 2)
    (fun _ ↦ sq_nonneg _) hf_meas).mp hf_w
  have hnorm_Y : ∫ θ : sphere (0 : E) 1, ‖(Y θ : ℂ)‖ ^ 2 ∂σ = 1 := by
    have h_inner : inner ℝ (ContinuousMap.toLp 2 σ ℝ Y) (ContinuousMap.toLp 2 σ ℝ Y) = 1 := by
      rw [toLp_sphericalHarmonicModeFun hd ι]
      have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      have ho := (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d)).orthonormal.1 ι
      rw [real_inner_self_eq_norm_sq, ho, one_pow]
    rw [L2.inner_def] at h_inner
    have h_eq : (∫ θ : sphere (0 : E) 1,
          inner ℝ (ContinuousMap.toLp 2 σ ℝ Y θ) (ContinuousMap.toLp 2 σ ℝ Y θ) ∂σ) =
        ∫ θ : sphere (0 : E) 1, ‖(Y θ : ℂ)‖ ^ 2 ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) σ Y] with θ hθ
      rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
    exact h_eq.symm.trans h_inner
  obtain ⟨g, hg_sm, hg_ae⟩ := hf_meas
  have hg_meas : Measurable g := hg_sm.measurable
  have h_ae_prod :
      (fun p : ℝ × sphere (0 : E) 1 ↦ f (Real.exp p.1 • (p.2 : E))) =ᵐ[volume.prod σ]
        fun p : ℝ × sphere (0 : E) 1 ↦ g (Real.exp p.1 • (p.2 : E)) :=
    (quasiMeasurePreserving_exp_smul_sphere hd).ae_eq_comp hg_ae
  have h_ae_u : ∀ᵐ u : ℝ ∂volume, ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      logPolarLift f u θ = logPolarLift g u θ := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with u hu
    filter_upwards [hu] with θ hθ
    simp [logPolarLift, hθ]
  have hrad_ae_eq : (fun u : ℝ ↦ (w u : ℂ) * radialMode hd f ι u) =ᵐ[volume]
      fun u : ℝ ↦ (w u : ℂ) * radialMode hd g ι u := by
    filter_upwards [h_ae_u] with u hu
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hu] with θ hθ; rw [hθ]
  have hm_g_prod : Measurable fun p : ℝ × sphere (0 : E) 1 ↦
      (w p.1 : ℂ) * logPolarLift g p.1 p.2 * (Y p.2 : ℂ) := by
    have hm1 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ (w p.1 : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hw_meas.comp measurable_fst)
    have hm2 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦
        (Real.exp (((d : ℝ) / 2) * p.1) : ℂ) := by fun_prop
    have hm3 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ g (Real.exp p.1 • (p.2 : E)) :=
      hg_meas.comp ((Real.continuous_exp.comp continuous_fst).measurable.smul
        (continuous_subtype_val.measurable.comp measurable_snd))
    have hm4 : Measurable fun p : ℝ × sphere (0 : E) 1 ↦ (Y p.2 : ℂ) :=
      (Complex.continuous_ofReal.comp Y.continuous).measurable.comp measurable_snd
    exact (hm1.mul (hm2.mul hm3)).mul hm4
  have hrad_meas_g : AEStronglyMeasurable
      (fun u : ℝ ↦ (w u : ℂ) * radialMode hd g ι u) volume := by
    have hm_int := hm_g_prod.aestronglyMeasurable (μ := (volume : Measure ℝ).prod σ)
      |>.integral_prod_right'
    refine hm_int.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [radialMode]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    ring
  have hY_L2 : MemLp (fun θ : sphere (0 : E) 1 ↦ (Y θ : ℂ)) 2 σ :=
    (Complex.continuous_ofReal.comp Y.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hbound : ∀ᵐ u : ℝ ∂volume,
      ‖(w u : ℂ) * radialMode hd g ι u‖ ^ 2 ≤
        ∫ θ : sphere (0 : E) 1, w u ^ 2 * ‖logPolarLift f u θ‖ ^ 2 ∂σ := by
    filter_upwards [hp_int.prod_right_ae, h_ae_u] with u hu_int hu_ae
    have hm_ug : Measurable fun θ : sphere (0 : E) 1 ↦
        (w u : ℂ) * logPolarLift g u θ := by
      have hm_e : Measurable fun _ : sphere (0 : E) 1 ↦ (Real.exp (((d : ℝ) / 2) * u) : ℂ) :=
        measurable_const
      have hm_g' : Measurable fun θ : sphere (0 : E) 1 ↦ g (Real.exp u • (θ : E)) :=
        hg_meas.comp ((measurable_const : Measurable fun _ : sphere (0 : E) 1 ↦ Real.exp u).smul
          continuous_subtype_val.measurable)
      exact measurable_const.mul (hm_e.mul hm_g')
    have hu_L2 : MemLp (fun θ : sphere (0 : E) 1 ↦ (w u : ℂ) * logPolarLift g u θ) 2 σ := by
      refine (memLp_two_iff_integrable_sq_norm hm_ug.aestronglyMeasurable).mpr ?_
      refine hu_int.congr ?_
      filter_upwards [hu_ae] with θ hθ
      rw [← hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hu_norm_L2 : MemLp (fun θ ↦ ‖(w u : ℂ) * logPolarLift g u θ‖) (ENNReal.ofReal 2) σ := by
      rw [← h2_eq]; exact hu_L2.norm
    have hY_norm_L2 : MemLp (fun θ ↦ ‖(Y θ : ℂ)‖) (ENNReal.ofReal 2) σ := by
      rw [← h2_eq]; exact hY_L2.norm
    have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      Real.HolderConjugate.two_two hu_norm_L2 hY_norm_L2
    have h_eq : (w u : ℂ) * radialMode hd g ι u =
        ∫ θ : sphere (0 : E) 1, ((w u : ℂ) * logPolarLift g u θ) * (Y θ : ℂ) ∂σ := by
      dsimp only [radialMode]; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); ring
    have hnorm_le : ‖(w u : ℂ) * radialMode hd g ι u‖ ≤
        Real.sqrt (∫ θ : sphere (0 : E) 1, ‖(w u : ℂ) * logPolarLift g u θ‖ ^ 2 ∂σ) *
          Real.sqrt (∫ θ : sphere (0 : E) 1, ‖(Y θ : ℂ)‖ ^ 2 ∂σ) := by
      rw [h_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (le_of_eq (integral_congr_ae (ae_of_all _ fun θ ↦ ?_))).trans hcs |>.trans_eq ?_
      · simp [norm_mul]
      · simp [Real.sqrt_eq_rpow]
    rw [hnorm_Y, Real.sqrt_one, mul_one] at hnorm_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    refine hsq.trans_eq (integral_congr_ae ?_)
    filter_upwards [hu_ae] with θ hθ
    rw [← hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq_int : Integrable (fun u : ℝ ↦ ‖(w u : ℂ) * radialMode hd g ι u‖ ^ 2) volume := by
    refine hp_int.integral_prod_left.mono' (hrad_meas_g.norm.pow 2) ?_
    filter_upwards [hbound] with u hu
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hu
  exact ((memLp_two_iff_integrable_sq_norm hrad_meas_g).mpr hsq_int).ae_eq hrad_ae_eq.symm

theorem parseval_radialMode_nonneg {d : ℕ} (hd : 1 ≤ d)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ u, 0 ≤ w u)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_w : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ w (Real.log ‖x‖) * ‖f x‖ ^ 2)
      volume) :
    Summable (fun ι : (Σ m : ℕ,
        Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))) ↦
      ∫ u : ℝ, w u * ‖radialMode hd f ι u‖ ^ 2) ∧
      (∑' ι : (Σ m : ℕ,
          Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))),
        ∫ u : ℝ, w u * ‖radialMode hd f ι u‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin d), w (Real.log ‖x‖) * ‖f x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere
  let I : Type := Σ m : ℕ,
    Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))
  have hm_g_check : AEStronglyMeasurable f volume := hf_meas
  obtain ⟨g, hg_sm, hg_ae⟩ := hm_g_check
  have hg_meas : Measurable g := hg_sm.measurable
  have hp_int := (integrable_logPolar_nonneg_iff hd hw_meas hw_nn hf_meas).mp hf_w
  have h_ae_prod :
      (fun p : ℝ × sphere (0 : E) 1 ↦ f (Real.exp p.1 • (p.2 : E))) =ᵐ[volume.prod σ]
        fun p : ℝ × sphere (0 : E) 1 ↦ g (Real.exp p.1 • (p.2 : E)) :=
    (quasiMeasurePreserving_exp_smul_sphere hd).ae_eq_comp hg_ae
  have h_ae_u : ∀ᵐ u : ℝ ∂volume, ∀ᵐ θ : sphere (0 : E) 1 ∂σ,
      logPolarLift f u θ = logPolarLift g u θ := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with u hu
    filter_upwards [hu] with θ hθ; simp [logPolarLift, hθ]
  have hparseval_u : ∀ᵐ u : ℝ ∂volume,
      HasSum (fun ι : I ↦ w u * ‖radialMode hd f ι u‖ ^ 2)
        (w u * ∫ θ : sphere (0 : E) 1, ‖logPolarLift f u θ‖ ^ 2 ∂σ) := by
    filter_upwards [hp_int.prod_right_ae, h_ae_u] with u hu_int hu_ae
    let s : ℝ := Real.sqrt (w u)
    have hm_g : Measurable fun θ : sphere (0 : E) 1 ↦ (s : ℂ) * logPolarLift g u θ := by
      have hm1 : Measurable fun _ : sphere (0 : E) 1 ↦
          (s : ℂ) * (Real.exp (((d : ℝ) / 2) * u) : ℂ) := measurable_const
      have hm2 : Measurable fun θ : sphere (0 : E) 1 ↦
          (s : ℂ) * (Real.exp (((d : ℝ) / 2) * u) : ℂ) * g (Real.exp u • (θ : E)) :=
        hm1.mul (hg_meas.comp ((measurable_const : Measurable fun _ : sphere (0 : E) 1 ↦
          Real.exp u).smul continuous_subtype_val.measurable))
      have hfn_eq : (fun θ : sphere (0 : E) 1 ↦
          (s : ℂ) * (Real.exp (((d : ℝ) / 2) * u) : ℂ) * g (Real.exp u • (θ : E))) =
          fun θ : sphere (0 : E) 1 ↦ (s : ℂ) * logPolarLift g u θ := by
        ext θ; simp [logPolarLift, mul_assoc]
      rwa [hfn_eq] at hm2
    have hm_f : AEStronglyMeasurable (fun θ : sphere (0 : E) 1 ↦ (s : ℂ) * logPolarLift f u θ) σ :=
      hm_g.aestronglyMeasurable.congr (hu_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ])
    have hL2_s : MemLp (fun θ : sphere (0 : E) 1 ↦ (s : ℂ) * logPolarLift f u θ) 2 σ := by
      refine (memLp_two_iff_integrable_sq_norm hm_f).mpr ?_
      refine hu_int.congr (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw_nn u)]
    have hp := parseval_sphere_complex hd hL2_s
    have h_lhs (ι : I) :
        ‖∫ θ : sphere (0 : E) 1, ((s : ℂ) * logPolarLift f u θ) *
            (sphericalHarmonicModeFun hd ι θ : ℂ) ∂σ‖ ^ 2 =
          w u * ‖radialMode hd f ι u‖ ^ 2 := by
      have h_pull : (∫ θ : sphere (0 : E) 1, ((s : ℂ) * logPolarLift f u θ) *
            (sphericalHarmonicModeFun hd ι θ : ℂ) ∂σ) =
          (s : ℂ) * radialMode hd f ι u := by
        dsimp only [radialMode]; rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_); ring
      rw [h_pull, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hw_nn u)]
    have h_rhs : (∫ θ : sphere (0 : E) 1, ‖(s : ℂ) * logPolarLift f u θ‖ ^ 2 ∂σ) =
        w u * ∫ θ : sphere (0 : E) 1, ‖logPolarLift f u θ‖ ^ 2 ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw_nn u)]
    rw [h_rhs] at hp
    exact hp.congr_fun fun ι ↦ (h_lhs ι).symm
  have hw_rad_meas (ι : I) : AEStronglyMeasurable
      (fun u : ℝ ↦ w u * ‖radialMode hd f ι u‖ ^ 2) volume := by
    have hmem := memLp_radialMode_weighted hd (hw_meas.sqrt) hf_meas
      (hf_w.congr (ae_of_all _ fun x ↦ by dsimp only; rw [Real.sq_sqrt (hw_nn _)])) ι
    refine (hmem.integrable_norm_pow two_ne_zero).aestronglyMeasurable.congr ?_
    filter_upwards with u
    change ‖(Real.sqrt (w u) : ℂ) * radialMode hd f ι u‖ ^ 2 = w u * ‖radialMode hd f ι u‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw_nn u)]
  have hk_int (ι : I) : Integrable (fun u : ℝ ↦ w u * ‖radialMode hd f ι u‖ ^ 2) volume := by
    have hmem := memLp_radialMode_weighted hd (hw_meas.sqrt) hf_meas
      (hf_w.congr (ae_of_all _ fun x ↦ by dsimp only; rw [Real.sq_sqrt (hw_nn _)])) ι
    refine (hmem.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun u ↦ ?_)
    change ‖(Real.sqrt (w u) : ℂ) * radialMode hd f ι u‖ ^ 2 = w u * ‖radialMode hd f ι u‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hw_nn u)]
  have htonelli :
      ∑' ι : I, ∫⁻ u : ℝ, ENNReal.ofReal (w u * ‖radialMode hd f ι u‖ ^ 2) =
        ∫⁻ u : ℝ, ENNReal.ofReal
          (w u * ∫ θ : sphere (0 : E) 1, ‖logPolarLift f u θ‖ ^ 2 ∂σ) := by
    have hm_k (ι : I) :
        AEMeasurable (fun u : ℝ ↦ ENNReal.ofReal (w u * ‖radialMode hd f ι u‖ ^ 2)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hw_rad_meas ι).aemeasurable
    rw [← lintegral_tsum hm_k]
    refine lintegral_congr_ae ?_
    filter_upwards [hparseval_u] with u hu
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ι ↦ mul_nonneg (hw_nn u) (sq_nonneg _)) hu.summable,
      hu.tsum_eq]
  have hRHS_int : Integrable (fun u : ℝ ↦
      w u * ∫ θ : sphere (0 : E) 1, ‖logPolarLift f u θ‖ ^ 2 ∂σ) volume := by
    refine hp_int.integral_prod_left.congr ?_
    filter_upwards [hp_int.prod_right_ae] with u _
    exact integral_const_mul (w u) _
  have hRHS_lint :
      (∫⁻ u : ℝ, ENNReal.ofReal (w u * ∫ θ : sphere (0 : E) 1, ‖logPolarLift f u θ‖ ^ 2 ∂σ)) =
        ENNReal.ofReal (∫ x : E, w (Real.log ‖x‖) * ‖f x‖ ^ 2) := by
    rw [integral_polar_logPolarLift_nonneg hd hw_meas hw_nn hf_meas hf_w,
      ofReal_integral_eq_lintegral_ofReal hRHS_int]
    exact ae_of_all _ fun u ↦ mul_nonneg (hw_nn u) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hk_lint (ι : I) :
      (∫⁻ u : ℝ, ENNReal.ofReal (w u * ‖radialMode hd f ι u‖ ^ 2)) =
        ENNReal.ofReal (∫ u : ℝ, w u * ‖radialMode hd f ι u‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal (hk_int ι)
      (ae_of_all _ fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))).symm
  simp_rw [hk_lint] at htonelli
  rw [hRHS_lint] at htonelli
  have hsum_ne_top :
      (∑' ι : I, ENNReal.ofReal (∫ u : ℝ, w u * ‖radialMode hd f ι u‖ ^ 2)) ≠ ⊤ := by
    rw [htonelli]; exact ENNReal.ofReal_ne_top
  have hsummable : Summable (fun ι : I ↦ ∫ u : ℝ, w u * ‖radialMode hd f ι u‖ ^ 2) :=
    (ENNReal.summable_toReal hsum_ne_top).congr fun ι ↦
      ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))
  refine ⟨hsummable, ?_⟩
  have htoReal := congrArg ENNReal.toReal htonelli
  rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (hw_nn _) (sq_nonneg _))] at htoReal
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun u ↦ mul_nonneg (hw_nn u) (sq_nonneg _))]
    using htoReal

theorem radialMode_log_eq_sum {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf2 : MemLp f 2 volume)
    (hf_log2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2) volume) :
    let I := Σ m : ℕ,
      Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) m))
    Summable (fun ι : I ↦ ∫ u : ℝ, u * ‖radialMode hd f ι u‖ ^ 2) ∧
      (∑' ι : I, ∫ u : ℝ, u * ‖radialMode hd f ι u‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2 := by
  intro I
  have hf_meas := hf2.aestronglyMeasurable
  have hf_log_abs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      |Real.log ‖x‖| * ‖f x‖ ^ 2) volume := by
    refine ((hf2.integrable_norm_pow two_ne_zero).add hf_log2).mono'
      ((continuous_abs.measurable.comp (Real.measurable_log.comp
        continuous_norm.measurable)).aestronglyMeasurable.mul
        (hf_meas.norm.pow 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have hle : |Real.log ‖x‖| ≤ 1 + Real.log ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (|Real.log ‖x‖| - 1), sq_abs (Real.log ‖x‖)]
    calc |Real.log ‖x‖| * ‖f x‖ ^ 2
        ≤ (1 + Real.log ‖x‖ ^ 2) * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = ‖f x‖ ^ 2 + Real.log ‖x‖ ^ 2 * ‖f x‖ ^ 2 := by ring
  have hpos := parseval_radialMode_nonneg hd (w := fun u ↦ max u 0)
    (measurable_id.max measurable_const) (fun u ↦ le_max_right u 0) hf_meas
    (hf_log_abs.mono'
      (((measurable_id.max measurable_const).comp
        (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
        (hf_meas.norm.pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)))
  have hneg := parseval_radialMode_nonneg hd (w := fun u ↦ max (-u) 0)
    (measurable_neg.max measurable_const) (fun u ↦ le_max_right (-u) 0) hf_meas
    (hf_log_abs.mono'
      (((measurable_neg.max measurable_const).comp
        (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
        (hf_meas.norm.pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _)))
  have hdiff_ι (ι : I) :
      (∫ u : ℝ, u * ‖radialMode hd f ι u‖ ^ 2) =
        (∫ u : ℝ, max u 0 * ‖radialMode hd f ι u‖ ^ 2) -
          ∫ u : ℝ, max (-u) 0 * ‖radialMode hd f ι u‖ ^ 2 := by
    have hmem1 := memLp_radialMode_weighted hd (w := fun u ↦ Real.sqrt (max u 0))
      ((measurable_id.max measurable_const).sqrt) hf_meas
      (hf_log_abs.mono'
        (((measurable_id.max measurable_const).sqrt.pow_const 2 |>.comp
          (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
          (hf_meas.norm.pow 2))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            Real.sq_sqrt (le_max_right _ _)]
          exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _)))
      ι
    have hmem2 := memLp_radialMode_weighted hd (w := fun u ↦ Real.sqrt (max (-u) 0))
      ((measurable_neg.max measurable_const).sqrt) hf_meas
      (hf_log_abs.mono'
        (((measurable_neg.max measurable_const).sqrt.pow_const 2 |>.comp
          (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
          (hf_meas.norm.pow 2))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            Real.sq_sqrt (le_max_right _ _)]
          exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _)))
      ι
    have hint1 : Integrable (fun u : ℝ ↦ max u 0 * ‖radialMode hd f ι u‖ ^ 2) volume :=
      (hmem1.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun u ↦ by
        dsimp only []
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (le_max_right _ _)])
    have hint2 : Integrable (fun u : ℝ ↦ max (-u) 0 * ‖radialMode hd f ι u‖ ^ 2) volume :=
      (hmem2.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun u ↦ by
        dsimp only []
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (le_max_right _ _)])
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hsplit : max u 0 - max (-u) 0 = u := by rcases le_total 0 u with hu | hu <;> simp [hu]
    linear_combination -hsplit * ‖radialMode hd f ι u‖ ^ 2
  refine ⟨(hpos.1.sub hneg.1).congr fun ι ↦ (hdiff_ι ι).symm, ?_⟩
  have hf_log_pos_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      max (Real.log ‖x‖) 0 * ‖f x‖ ^ 2) volume :=
    hf_log_abs.mono'
      (((measurable_id.max measurable_const).comp
        (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
        (hf_meas.norm.pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (sq_nonneg _))
  have hf_log_neg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      max (-Real.log ‖x‖) 0 * ‖f x‖ ^ 2) volume :=
    hf_log_abs.mono'
      (((measurable_neg.max measurable_const).comp
        (Real.measurable_log.comp continuous_norm.measurable)).aestronglyMeasurable.mul
        (hf_meas.norm.pow 2))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (sq_nonneg _))
  have h_split_x :
      (∫ x : EuclideanSpace ℝ (Fin d), Real.log ‖x‖ * ‖f x‖ ^ 2) =
        (∫ x : EuclideanSpace ℝ (Fin d), max (Real.log ‖x‖) 0 * ‖f x‖ ^ 2) -
          ∫ x : EuclideanSpace ℝ (Fin d), max (-Real.log ‖x‖) 0 * ‖f x‖ ^ 2 := by
    rw [← integral_sub hf_log_pos_int hf_log_neg_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hsplit : max (Real.log ‖x‖) 0 - max (-Real.log ‖x‖) 0 = Real.log ‖x‖ := by
      rcases le_total 0 (Real.log ‖x‖) with h | h <;> simp [h]
    linear_combination -hsplit * ‖f x‖ ^ 2
  rw [h_split_x, ← hpos.2, ← hneg.2, ← hpos.1.tsum_sub hneg.1]
  exact tsum_congr fun ι ↦ hdiff_ι ι

end MeasureTheory

end
