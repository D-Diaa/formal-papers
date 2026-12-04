module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.TorusSobolev.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.PhaseGroup
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Semi-Periodic Fourier Analysis and Schrödinger Group on $\mathbb{T}^m \times \mathbb{R}^d$

This module sets up harmonic analysis and the free Schrödinger propagator on the mixed
semi-periodic domain $\mathbb{T}^m \times \mathbb{R}^d$, modeled canonically on
`UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d)` equipped with the product measure of
`UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)` (corresponding to $[0, 2\pi]^m$) and
Lebesgue measure `volume` on $\mathbb{R}^d$.

## Main declarations

* `PaperLib.SemiperiodicSchrodinger.semiperiodicSpaceMeasure`,
  `PaperLib.SemiperiodicSchrodinger.semiperiodicDualMeasure`: canonical product measures on
  $\mathbb{T}^m \times \mathbb{R}^d$ and $\mathbb{Z}^m \times \mathbb{R}^d$.
* `PaperLib.SemiperiodicSchrodinger.semiperiodicFourier`: pointwise Fourier transform
  normalized by $(2\pi)^{-(m+d)/2}$ for integrable functions.
* `PaperLib.SemiperiodicSchrodinger.scaledFourierL2`: unitary
  $(2\pi)^{-d/2} \mathcal{F}(\cdot / 2\pi)$ on $L^2(\mathbb{R}^d)$.
* `PaperLib.SemiperiodicSchrodinger.torusMode`: $k$-th periodic Fourier mode map
  $L^2(\mathbb{T}^m \times \mathbb{R}^d) \to L^2(\mathbb{R}^d)$ and Parseval identity.
* `PaperLib.SemiperiodicSchrodinger.semiperiodicFourierL2`: unitary Plancherel isomorphism
  from $L^2(\mathbb{T}^m \times \mathbb{R}^d)$ to $L^2(\mathbb{Z}^m \times \mathbb{R}^d)$
  agreeing a.e. with `semiperiodicFourier` on $L^1 \cap L^2$.
* `PaperLib.SemiperiodicSchrodinger.semiperiodicFreqSq`,
  `PaperLib.SemiperiodicSchrodinger.semiperiodicSchrodinger`: unitary free Schrödinger group
  $e^{it\Delta}$ on $L^2(\mathbb{T}^m \times \mathbb{R}^d)$ and its modewise factorization via
  `TauCeti.schrodingerPropagator`.

## References

* J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and
  applications to nonlinear evolution equations*, Geom. Funct. Anal. (1993),
  `doi:10.1007/bf01895688`.
* D. De Silva, N. Pavlović, G. Staffilani, N. Tzirakis, *Global well-posedness for a periodic
  nonlinear Schrödinger equation in 1D and 2D*, Discrete Contin. Dyn. Syst. (2007),
  `doi:10.3934/dcds.2007.19.37`.
* T. Cazenave, *Semilinear Schrödinger Equations*, AMS (2003), `doi:10.1090/cln/010`.
* L. Grafakos, *Classical Fourier Analysis*, Springer (2014), `doi:10.1007/978-1-4939-1194-3`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace PaperLib.SemiperiodicSchrodinger

/-! ### 1. Canonical Measures and Pointwise Fourier Transform -/

section MeasuresAndPointwise

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_mFourier_apply_eq_one {ι : Type*} [Fintype ι] (k : ι → ℤ)
    (x : UnitAddTorus ι) : ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply]

/-- Canonical product measure on $\mathbb{T}^m \times \mathbb{R}^d$, identifying $\mathbb{T}^m$
with $[0, 2\pi]^m$ via `UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)`. -/
def semiperiodicSpaceMeasure (m d : ℕ) :
    Measure (UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d)) :=
  (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume

/-- Definitional unfolding of `semiperiodicSpaceMeasure`. -/
theorem semiperiodicSpaceMeasure_def (m d : ℕ) :
    semiperiodicSpaceMeasure m d =
      (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume := by rfl

/-- Canonical dual measure `Measure.count.prod volume` on $\mathbb{Z}^m \times \mathbb{R}^d$. -/
def semiperiodicDualMeasure (m d : ℕ) :
    Measure ((Fin m → ℤ) × EuclideanSpace ℝ (Fin d)) :=
  Measure.count.prod volume

/-- Definitional unfolding of `semiperiodicDualMeasure`. -/
theorem semiperiodicDualMeasure_def (m d : ℕ) :
    semiperiodicDualMeasure m d = Measure.count.prod volume := by rfl

instance instSigmaFiniteSemiperiodicSpaceMeasure (m d : ℕ) :
    SigmaFinite (semiperiodicSpaceMeasure m d) := by
  rw [semiperiodicSpaceMeasure_def]; infer_instance

instance instSigmaFiniteSemiperiodicDualMeasure (m d : ℕ) :
    SigmaFinite (semiperiodicDualMeasure m d) := by
  rw [semiperiodicDualMeasure_def]; infer_instance

/-- Total squared frequency `|k|^2 + ‖ξ‖^2` on $\mathbb{Z}^m \times \mathbb{R}^d$. -/
def semiperiodicFreqSq {m d : ℕ} (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin m, (k i : ℝ) ^ 2) + ‖ξ‖ ^ 2

/-- Definitional unfolding of `semiperiodicFreqSq`. -/
theorem semiperiodicFreqSq_def {m d : ℕ} (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    semiperiodicFreqSq k ξ = (∑ i : Fin m, (k i : ℝ) ^ 2) + ‖ξ‖ ^ 2 := by rfl

@[simp]
theorem semiperiodicFreqSq_nonneg {m d : ℕ} (k : Fin m → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ semiperiodicFreqSq k ξ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Pointwise Fourier transform on $\mathbb{T}^m \times \mathbb{R}^d$ normalized by
$(2\pi)^{-(m+d)/2}$:
`(2π)^{-(m+d)/2} ∫ f(x, y) mFourier(-k)(x) exp(-i ⟪y, ξ⟫) dμ`. -/
def semiperiodicFourier (m d : ℕ)
    (f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi) ^ (-((m + d : ℝ) / 2)) : ℝ) : ℂ) *
    ∫ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
      f p * (UnitAddTorus.mFourier (-k) p.1 * Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)))
      ∂(semiperiodicSpaceMeasure m d)

/-- Definitional unfolding of `semiperiodicFourier`. -/
theorem semiperiodicFourier_def (m d : ℕ) :
    semiperiodicFourier m d =
      fun f k ξ ↦
        (((2 * Real.pi) ^ (-((m + d : ℝ) / 2)) : ℝ) : ℂ) *
          ∫ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
            f p *
              (UnitAddTorus.mFourier (-k) p.1 *
                Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)))
            ∂(semiperiodicSpaceMeasure m d) := by rfl

/-- Application lemma for `semiperiodicFourier`. -/
theorem semiperiodicFourier_apply (m d : ℕ)
    (f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    semiperiodicFourier m d f k ξ =
      (((2 * Real.pi) ^ (-((m + d : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
          f p *
            (UnitAddTorus.mFourier (-k) p.1 *
              Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)))
          ∂(semiperiodicSpaceMeasure m d) := by rfl

/-- $L^1 \to L^\infty$ bound for `semiperiodicFourier`. -/
theorem norm_semiperiodicFourier_le (m d : ℕ)
    (f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖semiperiodicFourier m d f k ξ‖ ≤
      (2 * Real.pi) ^ (-((m + d : ℝ) / 2)) *
        ∫ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d), ‖f p‖
          ∂(semiperiodicSpaceMeasure m d) := by
  rw [semiperiodicFourier_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun p ↦ ?_))
  dsimp only
  rw [norm_mul, norm_mul, norm_mFourier_apply_eq_one, norm_exp_neg_I_mul_ofReal, mul_one, mul_one]

private lemma integrable_semiperiodicFourier_integrand {m d : ℕ}
    {f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f (semiperiodicSpaceMeasure m d))
    (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        f p * (UnitAddTorus.mFourier (-k) p.1 * Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))))
      (semiperiodicSpaceMeasure m d) := by
  have hcont : Continuous fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
      UnitAddTorus.mFourier (-k) p.1 * Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ)) :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_snd).inner continuous_const))))
  refine (hf.bdd_mul (c := 1) hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)).congr
      (ae_of_all _ fun p ↦ mul_comm _ _)
  rw [norm_mul, norm_mFourier_apply_eq_one, norm_exp_neg_I_mul_ofReal, mul_one]

/-- Iterated integral expression for `semiperiodicFourier` via Mathlib's `𝓕` on
`EuclideanSpace ℝ (Fin d)` and `UnitAddTorus.mFourier` on `UnitAddTorus (Fin m)`. -/
theorem semiperiodicFourier_eq_iterated {m d : ℕ}
    {f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f (semiperiodicSpaceMeasure m d))
    (k : Fin m → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    semiperiodicFourier m d f k ξ =
      (((2 * Real.pi) ^ (((m : ℝ) - d) / 2) : ℝ) : ℂ) *
        ∫ x : UnitAddTorus (Fin m),
          UnitAddTorus.mFourier (-k) x *
            𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (x, y)) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [semiperiodicFourier_apply, semiperiodicSpaceMeasure_def,
    integral_prod _ (by simpa [semiperiodicSpaceMeasure_def] using
      integrable_semiperiodicFourier_integrand hf k ξ),
    UnitAddTorus.integral_periodicBoxMeasure (by positivity)]
  have hchar : ∀ y : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) =
        (𝐞 (-⟪y, (2 * Real.pi)⁻¹ • ξ⟫_ℝ) : ℂ) := fun y ↦ by
    rw [Real.fourierChar_apply, inner_smul_right]; congr 1; push_cast; field_simp [Real.pi_ne_zero]
  have hinner : ∀ x : UnitAddTorus (Fin m),
      (∫ y : EuclideanSpace ℝ (Fin d), f (x, y) *
          (UnitAddTorus.mFourier (-k) x * Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)))) =
      UnitAddTorus.mFourier (-k) x *
        𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ f (x, y))
          ((2 * Real.pi)⁻¹ • ξ) := fun x ↦ by
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [Circle.smul_def, ← hchar y]; ring
  simp_rw [hinner]
  rw [real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast (2 * Real.pi) m, ← Real.rpow_add hpi]
  congr 1; ring

end MeasuresAndPointwise

/-! ### 2. Rescaled Euclidean $L^2$ Fourier Transform -/

section ScaledFourierL2

private lemma quasiMeasurePreserving_invTwoPi (d : ℕ) :
    QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ)
      volume volume := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.map_addHaar_smul volume (inv_ne_zero (by positivity : (2 * Real.pi) ≠ 0))]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

/-- Rescaled Euclidean $L^2$ Fourier transform `G(ξ) = (2π)^{-d/2} (𝓕 f) ((2π)^{-1} • ξ)`
on `Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))`, a `ℂ`-linear isometric equivalence
matching the $(2\pi)^{-d/2}$ convention. -/
def scaledFourierL2 (d : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let E := EuclideanSpace ℝ (Fin d)
  let hc : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  let D := MeasureTheory.Measure.dilateLp (F := ℂ) (volume : Measure E) 2 (2 * Real.pi) hc
  let equivC : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := D, invFun := D.symm, left_inv := D.left_inv, right_inv := D.right_inv
      map_add' := D.map_add
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        have hc_eq : (c • D f : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
            fun x ↦ c * (D f x) := Lp.coeFn_smul c (D f)
        have hD_cf : (D (c • f) : E → ℂ) =ᵐ[volume]
            fun x ↦ ((2 * Real.pi) ^
              (-((Module.finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal)) : ℝ) •
              ((c • f : Lp ℂ 2 (volume : Measure E)) ((2 * Real.pi)⁻¹ • x)) := by
          simpa [D] using MeasureTheory.Measure.coeFn_dilateLp (F := ℂ)
            (μ := (volume : Measure E)) (p := 2) hc (c • f)
        have hD_f : (D f : E → ℂ) =ᵐ[volume]
            fun x ↦ ((2 * Real.pi) ^
              (-((Module.finrank ℝ E : ℝ) / (2 : ℝ≥0∞).toReal)) : ℝ) •
              (f ((2 * Real.pi)⁻¹ • x)) := by
          simpa [D] using MeasureTheory.Measure.coeFn_dilateLp (F := ℂ)
            (μ := (volume : Measure E)) (p := 2) hc f
        have hsmul_cf :
            (fun x : E ↦ (c • f : Lp ℂ 2 (volume : Measure E)) ((2 * Real.pi)⁻¹ • x))
              =ᵐ[volume] fun x : E ↦ c * f ((2 * Real.pi)⁻¹ • x) :=
          (quasiMeasurePreserving_invTwoPi d).ae (Lp.coeFn_smul c f)
        filter_upwards [hc_eq, hD_cf, hD_f, hsmul_cf] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply] at h1 ⊢
        rw [h1, h2, h3, h4]; simp only [real_smul]; ring
      norm_map' := D.norm_map }
  (Lp.fourierTransformₗᵢ E ℂ).trans equivC

/-- Almost-everywhere formula for `scaledFourierL2 d f` in terms of `Lp.fourierTransformₗᵢ`. -/
theorem coeFn_scaledFourierL2 (d : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (scaledFourierL2 d f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
          ((2 * Real.pi)⁻¹ • ξ) := by
  have hD := MeasureTheory.Measure.coeFn_dilateLp (F := ℂ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2)
    (by positivity : 0 < 2 * Real.pi)
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
  filter_upwards [hD] with ξ hξ
  change (MeasureTheory.Measure.dilateLp (F := ℂ) (volume : Measure (EuclideanSpace ℝ (Fin d)))
    2 (2 * Real.pi) (by positivity)
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)) ξ = _
  rw [hξ, real_smul, finrank_euclideanSpace_fin, ENNReal.toReal_ofNat]

/-- On $L^1 \cap L^2$, `scaledFourierL2 d f` agrees almost everywhere with the normalized
Fourier integral `(2π)^{-d/2} ∫ f(y) exp(-i ⟪y, ξ⟫) dy`. -/
theorem coeFn_scaledFourierL2_eq_integral {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (scaledFourierL2 d (hf₂.toLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ y, Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * f y := by
  have h1 := coeFn_scaledFourierL2 d (hf₂.toLp f)
  have h2_dil := (quasiMeasurePreserving_invTwoPi d).ae (hf₁.coeFn_fourier_toLp hf₂)
  filter_upwards [h1, h2_dil] with ξ hξ1 hξ2
  rw [hξ1, show (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hf₂.toLp f))
      ((2 * Real.pi)⁻¹ • ξ) =
    (𝓕 (hf₂.toLp f)) ((2 * Real.pi)⁻¹ • ξ) from rfl, hξ2]
  congr 1; rw [Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
  congr 2; push_cast; field_simp [Real.pi_ne_zero]

/-- On $L^2(\mathbb{R}^d)$, `TauCeti.schrodingerPropagator ℂ t` intertwines with
`scaledFourierL2 d` via multiplication by `exp(-i t ‖ξ‖^2)`. -/
theorem coeFn_scaledFourierL2_schrodingerPropagator (d : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (scaledFourierL2 d (TauCeti.schrodingerPropagator ℂ t f) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦
        Complex.exp (-Complex.I * ((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * scaledFourierL2 d f ξ := by
  have hS := TauCeti.coeFn_fourier_phasePropagator (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
    TauCeti.laplacianSymbol t f
  filter_upwards [coeFn_scaledFourierL2 d (TauCeti.schrodingerPropagator ℂ t f),
    coeFn_scaledFourierL2 d f, (quasiMeasurePreserving_invTwoPi d).ae hS] with ξ h1 h2 h3
  rw [h1, h2, show (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (TauCeti.schrodingerPropagator ℂ t f)) ((2 * Real.pi)⁻¹ • ξ) =
    (𝓕 (TauCeti.phasePropagator ℂ TauCeti.laplacianSymbol t f))
      ((2 * Real.pi)⁻¹ • ξ) from rfl,
    h3, TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply, smul_eq_mul]
  have hexp :
      (((t * -(4 * Real.pi ^ 2 * ‖(2 * Real.pi)⁻¹ • ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
      -Complex.I * ((t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), mul_pow, inv_pow]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hexp]
  change (((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)
          ((2 * Real.pi)⁻¹ • ξ)) = _
  ring

end ScaledFourierL2

/-! ### 3. Torus Fourier Modes and Mixed $L^2$ Plancherel Isomorphism -/

section TorusModesAndPlancherel

private lemma quasiMeasurePreserving_fst_space (m d : ℕ) :
    QuasiMeasurePreserving
      (Prod.fst : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → UnitAddTorus (Fin m))
      (semiperiodicSpaceMeasure m d) (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
  rw [semiperiodicSpaceMeasure_def]
  exact Measure.quasiMeasurePreserving_fst

private lemma quasiMeasurePreserving_snd_space (m d : ℕ) :
    QuasiMeasurePreserving
      (Prod.snd : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (semiperiodicSpaceMeasure m d) volume := by
  rw [semiperiodicSpaceMeasure_def]
  exact Measure.quasiMeasurePreserving_snd

private lemma lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ∫⁻ x : α, ‖u x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  have hu2 := (Lp.memLp u).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat] at hu2
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hu2

private lemma lintegral_enorm_sq_toReal_eq_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) :
    (∫⁻ x : α, ‖u x‖ₑ ^ (2 : ℝ) ∂μ).toReal = ‖u‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.rpow_two,
    ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num

private lemma ofReal_norm_sq_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : α, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [← lintegral_enorm_sq_toReal_eq_norm_sq u,
    ENNReal.ofReal_toReal (lintegral_enorm_sq_lt_top u).ne]

private lemma norm_modeEmbed_integrand (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (x : UnitAddTorus (Fin m)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) * UnitAddTorus.mFourier k x * u y‖ₑ ^
        (2 : ℝ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ))) * (‖u y‖ₑ ^ (2 : ℝ)) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rw [eNorm_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have hm1 : ‖UnitAddTorus.mFourier k x‖ₑ = 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]; congr 1
    rw [← NNReal.coe_inj]; simp [norm_mFourier_apply_eq_one]
  have hc2 : ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ))) := by
    have hc_nn : 0 ≤ (2 * Real.pi) ^ (-((m : ℝ) / 2)) := Real.rpow_nonneg h2pi.le _
    have hr2 : ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) =
        ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) := by norm_cast
    rw [hr2, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg hc_nn, ← ENNReal.ofReal_pow hc_nn, ← Real.rpow_two,
      ← Real.rpow_mul h2pi.le]
    congr 2; ring
  rw [hm1, ENNReal.one_rpow, mul_one, hc2]

private lemma aesm_modeEmbed_integrand (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) * UnitAddTorus.mFourier k p.1 * u p.2)
      (semiperiodicSpaceMeasure m d) :=
  ((continuous_const.mul
      ((UnitAddTorus.mFourier k).continuous.comp continuous_fst)).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving (quasiMeasurePreserving_snd_space m d))

private lemma lintegral_modeEmbed_sq (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
        ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) * UnitAddTorus.mFourier k p.1 * u p.2‖ₑ ^
          (2 : ℝ) ∂(semiperiodicSpaceMeasure m d) =
      ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖u y‖ₑ ^ (2 : ℝ) := by
  rw [semiperiodicSpaceMeasure_def, lintegral_prod]
  · simp_rw [norm_modeEmbed_integrand m d k u, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const, UnitAddTorus.periodicBoxMeasure_univ]
    have hcancel : ENNReal.ofReal ((2 * Real.pi) ^ m) *
        ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (2 * Real.pi) m,
        ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    rw [mul_left_comm, mul_comm (ENNReal.ofReal ((2 * Real.pi) ^ (-(m : ℝ)))), hcancel, mul_one]
  · exact (aesm_modeEmbed_integrand m d k u).eNorm.pow_const 2

private lemma memLp_modeEmbed (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) * UnitAddTorus.mFourier k p.1 * u p.2)
      2 (semiperiodicSpaceMeasure m d) := by
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aesm_modeEmbed_integrand m d k u), ENNReal.toReal_ofNat, lintegral_modeEmbed_sq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_enorm_sq_lt_top u).ne

/-- Isometric embedding of `L²(ℝ^d)` as the `k`-th torus Fourier mode in
`L²(𝕋^m × ℝ^d)`: `(x, y) ↦ (2π)^{-m/2} mFourier k x * u y`. -/
def modeEmbed (m d : ℕ) (k : Fin m → ℤ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp ℂ 2 (semiperiodicSpaceMeasure m d) where
  toFun u := (memLp_modeEmbed m d k u).toLp _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_modeEmbed m d k (u + v)),
      Lp.coeFn_add ((memLp_modeEmbed m d k u).toLp _) ((memLp_modeEmbed m d k v).toLp _),
      MemLp.coeFn_toLp (memLp_modeEmbed m d k u),
      MemLp.coeFn_toLp (memLp_modeEmbed m d k v),
      (quasiMeasurePreserving_snd_space m d).ae (Lp.coeFn_add u v)] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]; ring
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_modeEmbed m d k (c • u)),
      Lp.coeFn_smul c ((memLp_modeEmbed m d k u).toLp _),
      MemLp.coeFn_toLp (memLp_modeEmbed m d k u),
      (quasiMeasurePreserving_snd_space m d).ae (Lp.coeFn_smul c u)] with p h1 h2 h3 h4
    dsimp only [RingHom.id_apply] at h2 ⊢
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' u := by
    change ‖(memLp_modeEmbed m d k u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aesm_modeEmbed_integrand m d k u),
      Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat, lintegral_modeEmbed_sq]

/-- Almost-everywhere formula for `modeEmbed m d k u`. -/
theorem coeFn_modeEmbed (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (modeEmbed m d k u : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[semiperiodicSpaceMeasure m d]
      fun p ↦ (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
        UnitAddTorus.mFourier k p.1 * u p.2 :=
  MemLp.coeFn_toLp (memLp_modeEmbed m d k u)

/-- Orthogonality and isometry of `modeEmbed` across torus wavevectors `k`. -/
theorem inner_modeEmbed (m d : ℕ) (k₁ k₂ : Fin m → ℤ)
    (u₁ u₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⟪modeEmbed m d k₁ u₁, modeEmbed m d k₂ u₂⟫_ℂ =
      if k₁ = k₂ then ⟪u₁, u₂⟫_ℂ else 0 := by
  rw [L2.inner_def]
  have hint : Integrable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₁ p.1 * u₁ p.2) *
          ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₂ p.1 * u₂ p.2))
      (semiperiodicSpaceMeasure m d) := by
    refine (L2.integrable_inner (modeEmbed m d k₁ u₁) (modeEmbed m d k₂ u₂)).congr ?_
    filter_upwards [coeFn_modeEmbed m d k₁ u₁, coeFn_modeEmbed m d k₂ u₂] with p hp1 hp2
    rw [hp1, hp2]; simp only [RCLike.inner_apply, mul_comm]
  have hae : (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        ⟪(modeEmbed m d k₁ u₁) p, (modeEmbed m d k₂ u₂) p⟫_ℂ)
      =ᵐ[semiperiodicSpaceMeasure m d]
      fun p ↦ conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
          UnitAddTorus.mFourier k₁ p.1 * u₁ p.2) *
        ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
          UnitAddTorus.mFourier k₂ p.1 * u₂ p.2) := by
    filter_upwards [coeFn_modeEmbed m d k₁ u₁, coeFn_modeEmbed m d k₂ u₂] with p hp1 hp2
    rw [hp1, hp2]; simp only [RCLike.inner_apply, mul_comm]
  rw [integral_congr_ae hae, semiperiodicSpaceMeasure_def, integral_prod _ hint,
    UnitAddTorus.integral_periodicBoxMeasure (by positivity)]
  have hinner_eq : ∀ x : UnitAddTorus (Fin m),
      (∫ y : EuclideanSpace ℝ (Fin d),
        conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₁ x * u₁ y) *
          ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₂ x * u₂ y)) =
      (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ) *
        (conj (UnitAddTorus.mFourier k₁ x) * UnitAddTorus.mFourier k₂ x) *
          ⟪u₁, u₂⟫_ℂ := by
    intro x
    have hfactor : ∀ y : EuclideanSpace ℝ (Fin d),
        conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₁ x * u₁ y) *
          ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k₂ x * u₂ y) =
          ((((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ) *
            (conj (UnitAddTorus.mFourier k₁ x) * UnitAddTorus.mFourier k₂ x)) *
          ⟪u₁ y, u₂ y⟫_ℂ := by
      intro y
      simp only [map_mul, Complex.conj_ofReal, RCLike.inner_apply]
      have hsq : (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) =
          (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
        congr 2; ring
      linear_combination (conj (UnitAddTorus.mFourier k₁ x) * UnitAddTorus.mFourier k₂ x *
        (conj (u₁ y) * u₂ y)) * hsq
    simp_rw [hfactor, integral_const_mul, ← L2.inner_def]
  simp_rw [hinner_eq, integral_mul_const, integral_const_mul, real_smul]
  have hpi_cancel : (((2 * Real.pi) ^ m : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_natCast (2 * Real.pi) m,
      ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  have horth : (∫ x : UnitAddTorus (Fin m),
      conj (UnitAddTorus.mFourier k₁ x) * UnitAddTorus.mFourier k₂ x) =
      if k₁ = k₂ then 1 else 0 := by
    have hcoeff : (∫ x : UnitAddTorus (Fin m),
        conj (UnitAddTorus.mFourier k₁ x) * UnitAddTorus.mFourier k₂ x) =
        UnitAddTorus.mFourierCoeff
          (UnitAddTorus.mFourier k₂ : UnitAddTorus (Fin m) → ℂ) k₁ := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      simp only [UnitAddTorus.mFourier_neg, smul_eq_mul]
    rw [hcoeff, ← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr,
      UnitAddTorus.mFourierBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis]
    simpa using orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin m)) k₁ k₂
  rw [horth]
  by_cases hk : k₁ = k₂
  · simp only [hk, ↓reduceIte, mul_one, ← mul_assoc, hpi_cancel, one_mul]
  · simp only [hk, ↓reduceIte, mul_zero, zero_mul]

/-- The `k`-th torus Fourier mode projection `L²(𝕋^m × ℝ^d) →L[ℂ] L²(ℝ^d)`. -/
def torusMode (m d : ℕ) (k : Fin m → ℤ) :
    Lp ℂ 2 (semiperiodicSpaceMeasure m d) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (modeEmbed m d k).toContinuousLinearMap.adjoint

theorem inner_torusMode (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    ⟪u, torusMode m d k f⟫_ℂ = ⟪modeEmbed m d k u, f⟫_ℂ := by
  rw [torusMode, ContinuousLinearMap.adjoint_inner_right]
  rfl

@[simp]
theorem torusMode_modeEmbed_self (m d : ℕ) (k : Fin m → ℤ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    torusMode m d k (modeEmbed m d k u) = u := by
  apply ext_inner_left ℂ
  intro v
  simp [inner_torusMode]

@[simp]
theorem torusMode_modeEmbed_of_ne (m d : ℕ) {k₁ k₂ : Fin m → ℤ} (hk : k₁ ≠ k₂)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    torusMode m d k₁ (modeEmbed m d k₂ u) = 0 := by
  apply ext_inner_left ℂ
  intro v
  simp [inner_torusMode, inner_modeEmbed, hk]

theorem norm_torusMode_le (m d : ℕ) (k : Fin m → ℤ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    ‖torusMode m d k f‖ ≤ ‖f‖ := by
  by_cases h0 : torusMode m d k f = 0
  · simp [h0]
  have hpos : 0 < ‖torusMode m d k f‖ := norm_pos_iff.mpr h0
  have hsq : ‖torusMode m d k f‖ ^ 2 ≤ ‖torusMode m d k f‖ * ‖f‖ := by
    calc
      ‖torusMode m d k f‖ ^ 2 = RCLike.re ⟪torusMode m d k f, torusMode m d k f⟫_ℂ :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = RCLike.re ⟪modeEmbed m d k (torusMode m d k f), f⟫_ℂ := by
          rw [inner_torusMode]
      _ ≤ ‖⟪modeEmbed m d k (torusMode m d k f), f⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖modeEmbed m d k (torusMode m d k f)‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = ‖torusMode m d k f‖ * ‖f‖ := by rw [(modeEmbed m d k).norm_map]
  nlinarith

private noncomputable def torusSliceFn (m d : ℕ) (k : Fin m → ℤ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
    ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) x * f (x, y)
      ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi))

private lemma ae_memLp_slice_torus (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      MemLp (fun x : UnitAddTorus (Fin m) ↦ f (x, y)) 2
        (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
  let fRep := (Lp.aestronglyMeasurable f).mk f
  have hf_ae : (f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume] fRep :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hf_slice_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      (fun x : UnitAddTorus (Fin m) ↦ f (x, y))
        =ᵐ[UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)] fun x ↦ fRep (x, y) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf_ae)
  have hf_sq : Integrable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦ ‖f p‖ ^ 2)
      ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  filter_upwards [hf_slice_ae, hf_sq.prod_left_ae] with y hy_eq hy_sq
  have haesm_y : AEStronglyMeasurable (fun x : UnitAddTorus (Fin m) ↦ f (x, y))
      (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
    have hsm : StronglyMeasurable fun x : UnitAddTorus (Fin m) ↦ fRep (x, y) :=
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk measurable_const)
    exact hsm.aestronglyMeasurable.congr hy_eq.symm
  exact (memLp_two_iff_integrable_sq_norm haesm_y).mpr hy_sq

private lemma norm_sq_torusSliceFn_hasSum (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      HasSum (fun k : Fin m → ℤ ↦ ‖torusSliceFn m d k f y‖ ^ 2)
        (∫ x : UnitAddTorus (Fin m), ‖f (x, y)‖ ^ 2
          ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi))) := by
  have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  filter_upwards [ae_memLp_slice_torus m d f] with y hy
  let fy : Lp ℂ 2 (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := hy.toLp _
  have hsum := UnitAddTorus.hasSum_norm_sq_complex_periodicBoxMeasure h2pi fy
  have hnorm_fy : ‖fy‖ ^ 2 = ∫ x : UnitAddTorus (Fin m), ‖f (x, y)‖ ^ 2
      ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
    have hre :
        ‖fy‖ ^ 2 = RCLike.re ⟪fy, fy⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) fy).symm
    rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner fy fy)]
    refine integral_congr_ae ?_
    filter_upwards [hy.coeFn_toLp] with x hx
    rw [hx]; exact inner_self_eq_norm_sq (𝕜 := ℂ) (f (x, y))
  rw [hnorm_fy] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hcoeff : UnitAddTorus.mFourierCoeff (fy : UnitAddTorus (Fin m) → ℂ) k =
      ((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) *
        ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) x * f (x, y)
          ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    have hae : (fun z ↦ UnitAddTorus.mFourier (-k) z • (fy : UnitAddTorus (Fin m) → ℂ) z)
        =ᵐ[volume] fun z ↦ UnitAddTorus.mFourier (-k) z * f (z, y) := by
      have hae_box := hy.coeFn_toLp
      dsimp only [EventuallyEq] at hae_box
      rw [UnitAddTorus.ae_periodicBoxMeasure_iff h2pi] at hae_box
      filter_upwards [hae_box] with z hz
      rw [smul_eq_mul, hz]
    rw [integral_congr_ae hae, UnitAddTorus.integral_periodicBoxMeasure h2pi.le,
      Complex.real_smul]
    have hpi : (((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ m : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_natCast (2 * Real.pi) m,
        ← Real.rpow_add h2pi, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
    rw [← mul_assoc, hpi, one_mul]
  rw [hcoeff, torusSliceFn, norm_mul, norm_mul,
    mul_pow (‖(((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ)‖),
    mul_pow (‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)‖)]
  have hn1 : ‖(((2 * Real.pi) ^ (-(m : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
      (2 * Real.pi) ^ (-2 * (m : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2pi.le _),
      ← Real.rpow_two, ← Real.rpow_mul h2pi.le]
    congr 1; ring
  have hn2 : ‖(((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)‖ ^ 2 =
      (2 * Real.pi) ^ (-(m : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2pi.le _),
      ← Real.rpow_two, ← Real.rpow_mul h2pi.le]
    congr 1; ring
  rw [hn1, hn2, ← mul_assoc, ← Real.rpow_natCast (2 * Real.pi) m, ← Real.rpow_add h2pi]
  congr 1; congr 1; ring

private lemma memLp_torusSliceFn (m d : ℕ) (k : Fin m → ℤ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    MemLp (torusSliceFn m d k f) 2 volume := by
  have hf_meas : AEStronglyMeasurable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        UnitAddTorus.mFourier (-k) p.1 * f p)
      ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) :=
    ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  let g := hf_meas.mk _
  have hg_sm : StronglyMeasurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : UnitAddTorus (Fin m), g (x, y)
        ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) :=
    hf_meas.stronglyMeasurable_mk.integral_prod_left'
  have haesm : AEStronglyMeasurable (torusSliceFn m d k f) volume := by
    refine (hg_sm.const_mul
      (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)).aestronglyMeasurable.congr ?_
    have hae_swap := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hf_meas.ae_eq_mk)
    filter_upwards [hae_swap] with y hy
    dsimp only [torusSliceFn]
    congr 1
    exact integral_congr_ae (hy.mono fun x hx ↦ hx.symm)
  have hf_sq :
      Integrable (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦ ‖f p‖ ^ 2)
        ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hprod_int := hf_sq.integral_prod_right
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  refine hprod_int.mono' (haesm.norm.pow 2) ?_
  filter_upwards [norm_sq_torusSliceFn_hasSum m d f] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hy.summable.le_tsum k (fun _ _ ↦ sq_nonneg _) |>.trans_eq hy.tsum_eq

/-- Almost-everywhere integral formula for `torusMode m d k f`. -/
theorem coeFn_torusMode (m d : ℕ) (k : Fin m → ℤ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    (torusMode m d k f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun y ↦ (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) x * f (x, y)
          ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := by
  let h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (memLp_torusSliceFn m d k f).toLp _
  have heq : torusMode m d k f = h := by
    apply ext_inner_left ℂ
    intro u
    rw [inner_torusMode, L2.inner_def, L2.inner_def]
    have hae_u :
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ⟪u y, (h : EuclideanSpace ℝ (Fin d) → ℂ) y⟫_ℂ)
        =ᵐ[volume] fun y ↦ conj (u y) * torusSliceFn m d k f y := by
      filter_upwards [(memLp_torusSliceFn m d k f).coeFn_toLp] with y hy
      rw [hy]; simp only [RCLike.inner_apply, mul_comm]
    have hint_lhs : Integrable
        (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k p.1 * u p.2) * f p)
        ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) := by
      refine (L2.integrable_inner (modeEmbed m d k u) f).congr ?_
      filter_upwards [coeFn_modeEmbed m d k u] with p hp
      rw [hp]; simp only [RCLike.inner_apply, mul_comm]
    have hae_lhs : (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          ⟪(modeEmbed m d k u) p, f p⟫_ℂ)
        =ᵐ[semiperiodicSpaceMeasure m d]
        fun p ↦ conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
          UnitAddTorus.mFourier k p.1 * u p.2) * f p := by
      filter_upwards [coeFn_modeEmbed m d k u] with p hp
      rw [hp]; simp only [RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae hae_u, integral_congr_ae hae_lhs]
    change (∫ p, conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
          UnitAddTorus.mFourier k p.1 * u p.2) * f p
        ∂((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume)) = _
    rw [integral_prod_symm _ hint_lhs]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hfactor : (fun x : UnitAddTorus (Fin m) ↦
          conj ((((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
            UnitAddTorus.mFourier k x * u y) * f (x, y)) =
        fun x ↦ (conj (u y) * (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ)) *
          (UnitAddTorus.mFourier (-k) x * f (x, y)) := funext fun x ↦ by
      simp only [map_mul, Complex.conj_ofReal, UnitAddTorus.mFourier_neg]
      ring
    dsimp only
    rw [hfactor, integral_const_mul, torusSliceFn]
    ring
  rw [heq]
  exact (memLp_torusSliceFn m d k f).coeFn_toLp

/-- Parseval identity for torus modes on `L²(𝕋^m × ℝ^d)`. -/
theorem hasSum_norm_sq_torusMode (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    HasSum (fun k : Fin m → ℤ ↦ ‖torusMode m d k f‖ ^ 2) (‖f‖ ^ 2) := by
  have henorm :
      (∑' k : Fin m → ℤ,
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖torusMode m d k f y‖ₑ ^ (2 : ℝ)) =
        ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d), ‖f p‖ₑ ^ (2 : ℝ)
          ∂(semiperiodicSpaceMeasure m d) := by
    have hslice_enorm : ∀ k : Fin m → ℤ,
        ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖torusMode m d k f y‖ₑ ^ (2 : ℝ) =
          ∫⁻ y : EuclideanSpace ℝ (Fin d), ‖torusSliceFn m d k f y‖ₑ ^ (2 : ℝ) := by
      intro k
      refine lintegral_congr_ae ?_
      filter_upwards [coeFn_torusMode m d k f] with y hy
      rw [hy]; rfl
    simp_rw [hslice_enorm]
    rw [← lintegral_tsum fun k ↦
      ((memLp_torusSliceFn m d k f).aestronglyMeasurable.eNorm.pow_const 2)]
    change _ =
      ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d), ‖f p‖ₑ ^ (2 : ℝ)
        ∂((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume)
    rw [lintegral_prod_symm _ ((Lp.aestronglyMeasurable f).eNorm.pow_const 2)]
    refine lintegral_congr_ae ?_
    filter_upwards [norm_sq_torusSliceFn_hasSum m d f, ae_memLp_slice_torus m d f] with y hsum hy
    have hofReal : ∀ k : Fin m → ℤ,
        ‖torusSliceFn m d k f y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (‖torusSliceFn m d k f y‖ ^ 2) := fun k ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, eNorm_eq_nnNorm,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
      rfl
    simp_rw [hofReal]
    have htsum_eq : ∑' k : Fin m → ℤ, ENNReal.ofReal (‖torusSliceFn m d k f y‖ ^ 2) =
        ENNReal.ofReal (∫ x : UnitAddTorus (Fin m), ‖f (x, y)‖ ^ 2
          ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi))) := by
      rw [← hsum.tsum_eq]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable).symm
    rw [htsum_eq]
    have hint_sq : Integrable (fun x : UnitAddTorus (Fin m) ↦ ‖f (x, y)‖ ^ 2)
        (UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) :=
      hy.integrable_norm_pow two_ne_zero
    rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [show ‖f (x, y)‖ₑ ^ (2 : ℝ) = ‖f (x, y)‖ₑ ^ (2 : ℕ) by norm_cast,
      eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow (NNReal.coe_nonneg _), coe_nnNorm]
  have hnorm_sq : ∀ k : Fin m → ℤ, ‖torusMode m d k f‖ ^ 2 =
      (∫⁻ y : EuclideanSpace ℝ (Fin d), ‖torusMode m d k f y‖ₑ ^ (2 : ℝ)).toReal :=
    fun k ↦ (lintegral_enorm_sq_toReal_eq_norm_sq (torusMode m d k f)).symm
  have hf_norm_sq : ‖f‖ ^ 2 =
      (∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d), ‖f p‖ₑ ^ (2 : ℝ)
        ∂(semiperiodicSpaceMeasure m d)).toReal :=
    (lintegral_enorm_sq_toReal_eq_norm_sq f).symm
  have hfin :
      ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d), ‖f p‖ₑ ^ (2 : ℝ)
        ∂(semiperiodicSpaceMeasure m d) ≠ ⊤ := (lintegral_enorm_sq_lt_top f).ne
  have htsum_ne :
      (∑' k : Fin m → ℤ,
        ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖torusMode m d k f y‖ₑ ^ (2 : ℝ)) ≠ ⊤ := by
    rw [henorm]; exact hfin
  have hsum_real := ENNReal.hasSum_toReal htsum_ne
  rw [← ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_le_ne_top htsum_ne
      (CompleteLattice.summable.le_tsum k (fun _ _ ↦ zero_le))), henorm] at hsum_real
  simpa only [hnorm_sq, hf_norm_sq] using hsum_real

/-- Modewise orthogonal series reconstruction on `L²(𝕋^m × ℝ^d)`. -/
theorem hasSum_modeEmbed_torusMode (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    HasSum (fun k : Fin m → ℤ ↦ modeEmbed m d k (torusMode m d k f)) f := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ s : Finset (Fin m → ℤ),
      ‖(∑ k ∈ s, modeEmbed m d k (torusMode m d k f)) - f‖ ^ 2 =
        ‖f‖ ^ 2 - ∑ k ∈ s, ‖torusMode m d k f‖ ^ 2 := by
    intro s
    let S := ∑ k ∈ s, modeEmbed m d k (torusMode m d k f)
    have hSf : RCLike.re ⟪S, f⟫_ℂ = ∑ k ∈ s, ‖torusMode m d k f‖ ^ 2 := by
      simp only [S, sum_inner, map_sum, ← inner_torusMode, inner_self_eq_norm_sq]
    have hfS : RCLike.re ⟪f, S⟫_ℂ = ∑ k ∈ s, ‖torusMode m d k f‖ ^ 2 := by
      rw [← inner_conj_symm, RCLike.conj_re, hSf]
    have hSS : RCLike.re ⟪S, S⟫_ℂ = ∑ k ∈ s, ‖torusMode m d k f‖ ^ 2 := by
      simp only [S, sum_inner, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      rw [Finset.sum_eq_single k₁]
      · simp [← Complex.ofReal_pow]
      · intro k₂ _ hk₂; simp [inner_modeEmbed, hk₂]
      · intro hk'; exact absurd hk₁ hk'
    have hre : ‖S - f‖ ^ 2 = RCLike.re ⟪S - f, S - f⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (S - f)).symm
    rw [hre, inner_sub_left, inner_sub_right, inner_sub_right, map_sub, map_sub, map_sub,
      hSS, hSf, hfS, inner_self_eq_norm_sq]; ring
  have htend_sq : Tendsto
      (fun s : Finset (Fin m → ℤ) ↦
        ‖(∑ k ∈ s, modeEmbed m d k (torusMode m d k f)) - f‖ ^ 2)
      (SummationFilter.unconditional (Fin m → ℤ)).filter (𝓝 0) := by
    simp_rw [hsq]
    convert (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub (hasSum_norm_sq_torusMode m d f)
    rw [sub_self]
  have hsqrt : Tendsto
      (fun s : Finset (Fin m → ℤ) ↦
        Real.sqrt (‖(∑ k ∈ s, modeEmbed m d k (torusMode m d k f)) - f‖ ^ 2))
      (SummationFilter.unconditional (Fin m → ℤ)).filter (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp htend_sq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

private lemma measurable_prod_of_countable_left {α β γ : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {g : α × β → γ} (hg : ∀ a, Measurable fun b ↦ g (a, b)) : Measurable g := by
  intro s hs
  have heq : g ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun b ↦ g (a, b)) ⁻¹' s) := by
    ext ⟨a, b⟩; simp [Set.mem_iUnion]
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod (hg a hs)

private noncomputable def dualFourierFn (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d))
    (p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Lp.aestronglyMeasurable (scaledFourierL2 d (torusMode m d p.1 f))).mk _) p.2

private lemma eLpNorm_dualFourierFn_eq (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    eLpNorm (dualFourierFn m d f) 2 (semiperiodicDualMeasure m d) =
      (ENNReal.ofReal (‖f‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (dualFourierFn m d f) := by
    refine measurable_prod_of_countable_left fun k ↦ ?_
    exact ((Lp.aestronglyMeasurable
      (scaledFourierL2 d (torusMode m d k f))).stronglyMeasurable_mk).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat, semiperiodicDualMeasure_def,
    lintegral_prod (fun p ↦ ‖dualFourierFn m d f p‖ₑ ^ (2 : ℝ))
      (hm.aestronglyMeasurable.eNorm.pow_const 2), lintegral_count]
  have hterm : ∀ k : Fin m → ℤ,
      ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖dualFourierFn m d f (k, ξ)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖torusMode m d k f‖ ^ 2) := fun k ↦ by
    have hae := (Lp.aestronglyMeasurable (scaledFourierL2 d (torusMode m d k f))).ae_eq_mk
    have hl : ∫⁻ ξ, ‖dualFourierFn m d f (k, ξ)‖ₑ ^ (2 : ℝ) =
        ∫⁻ ξ, ‖(scaledFourierL2 d (torusMode m d k f) :
          EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) :=
      lintegral_congr_ae (hae.mono fun ξ hξ ↦ by dsimp only [dualFourierFn]; rw [hξ])
    rw [hl, ← (scaledFourierL2 d).norm_map (torusMode m d k f), ofReal_norm_sq_eq_lintegral]
  simp_rw [hterm]
  have hsum := hasSum_norm_sq_torusMode m d f
  have htsum_eq : ∑' k : Fin m → ℤ, ENNReal.ofReal (‖torusMode m d k f‖ ^ 2) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hsum.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable).symm
  rw [htsum_eq]

private lemma memLp_dualFourierFn (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    MemLp (dualFourierFn m d f) 2 (semiperiodicDualMeasure m d) := by
  rw [MemLp, eLpNorm_dualFourierFn_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

private lemma tsum_lintegral_dual_slice_lt_top (m d : ℕ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    (∑' j : Fin m → ℤ, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖g (j, ξ)‖ₑ ^ (2 : ℝ)) < ⊤ := by
  have hprod_fin :
      (∫⁻ p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d), ‖g p‖ₑ ^ (2 : ℝ)
        ∂(Measure.count.prod volume)) < ⊤ := by
    rw [← semiperiodicDualMeasure_def]; exact lintegral_enorm_sq_lt_top g
  have hgm : AEMeasurable
      (fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) ↦ ‖g p‖ₑ ^ (2 : ℝ))
      (Measure.count.prod volume) := by
    rw [← semiperiodicDualMeasure_def]; exact (Lp.aestronglyMeasurable g).eNorm.pow_const 2
  rwa [lintegral_prod _ hgm, lintegral_count] at hprod_fin

private lemma ae_memLp_dual_slice (m d : ℕ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) (k : Fin m → ℤ) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g (k, ξ)) 2 volume := by
  let gRep := (Lp.aestronglyMeasurable g).mk g
  have hg_ae : (g : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[Measure.count.prod volume] gRep := by
    rw [← semiperiodicDualMeasure_def]; exact (Lp.aestronglyMeasurable g).ae_eq_mk
  have hg_slice : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g (k, ξ))
      =ᵐ[volume] fun ξ ↦ gRep (k, ξ) := by
    have hae := Measure.ae_ae_of_ae_prod hg_ae
    rw [Measure.ae_count_iff] at hae; exact hae k
  have haesm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g (k, ξ)) volume := by
    have hsm : StronglyMeasurable fun ξ : EuclideanSpace ℝ (Fin d) ↦ gRep (k, ξ) :=
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.comp_measurable
        (measurable_const.prodMk measurable_id)
    exact hsm.aestronglyMeasurable.congr hg_slice.symm
  have hk_fin : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖g (k, ξ)‖ₑ ^ (2 : ℝ)) < ⊤ :=
    lt_of_le_of_lt
      (le_tsum (fun j ↦ ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖g (j, ξ)‖ₑ ^ (2 : ℝ)) k)
      (tsum_lintegral_dual_slice_lt_top m d g)
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk_fin.ne

private noncomputable def dualToSpaceInv (m d : ℕ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    Lp ℂ 2 (semiperiodicSpaceMeasure m d) :=
  ∑' k : Fin m → ℤ,
    modeEmbed m d k ((scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g k).toLp _))

private lemma summable_dualToSpaceInv (m d : ℕ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    Summable fun k : Fin m → ℤ ↦
      modeEmbed m d k ((scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g k).toLp _)) := by
  let u := fun k : Fin m → ℤ ↦
    (scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g k).toLp _)
  let v := fun k : Fin m → ℤ ↦ modeEmbed m d k (u k)
  have hnorm_sum : Summable fun k : Fin m → ℤ ↦ ‖v k‖ ^ 2 := by
    have hnorm_ennreal :
        (∑' k : Fin m → ℤ, ENNReal.ofReal (‖u k‖ ^ 2)) ≠ ⊤ := by
      have hterm : ∀ k : Fin m → ℤ,
          ENNReal.ofReal (‖u k‖ ^ 2) =
            ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ‖g (k, ξ)‖ₑ ^ (2 : ℝ) := fun k ↦ by
        let wk := (ae_memLp_dual_slice m d g k).toLp _
        rw [(scaledFourierL2 d).symm.norm_map wk, ofReal_norm_sq_eq_lintegral wk]
        exact lintegral_congr_ae
          ((ae_memLp_dual_slice m d g k).coeFn_toLp.mono fun ξ hξ ↦
            congrArg (‖·‖ₑ ^ (2 : ℝ)) hξ)
      simp_rw [hterm]
      exact (tsum_lintegral_dual_slice_lt_top m d g).ne
    have hsu : Summable fun k : Fin m → ℤ ↦ ‖u k‖ ^ 2 :=
      (ENNReal.summable_toReal hnorm_ennreal).congr fun k ↦
        ENNReal.toReal_ofReal (sq_nonneg _)
    exact hsu.congr fun k ↦ by simp [v, (modeEmbed m d k).norm_map]
  have horth_sum : ∀ A : Finset (Fin m → ℤ),
      ‖∑ k ∈ A, v k‖ ^ 2 = ∑ k ∈ A, ‖v k‖ ^ 2 := by
    intro A
    have hre :
        ‖∑ k ∈ A, v k‖ ^ 2 = RCLike.re ⟪∑ k ∈ A, v k, ∑ k ∈ A, v k⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hre, sum_inner]
    simp_rw [inner_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · simp [← Complex.ofReal_pow]
    · intro k₂ _ hk₂; simp [v, inner_modeEmbed, hk₂.symm]
    · intro hk'; exact absurd hk₁ hk'
  rw [summable_iff_cauchySeq_finset]
  rw [summable_iff_cauchySeq_finset] at hnorm_sum
  rw [Metric.cauchySeq_iff] at hnorm_sum ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hnorm_sum (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun s hs t ht ↦ ?_⟩
  have hs_le : ‖∑ k ∈ s \ t, v k‖ ^ 2 < ε ^ 2 / 2 := by
    have hdist := hN (N ∪ (s \ t)) Finset.subset_union_left N Subset.rfl
    have hdisj : Disjoint N (s \ t) := Finset.disjoint_left.mpr fun k hkN hk ↦
      (Finset.mem_sdiff.mp hk).2 (ht hkN)
    rw [Real.dist_eq, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist
    rwa [horth_sum]
  have ht_le : ‖∑ k ∈ t \ s, v k‖ ^ 2 < ε ^ 2 / 2 := by
    have hdist := hN (N ∪ (t \ s)) Finset.subset_union_left N Subset.rfl
    have hdisj : Disjoint N (t \ s) := Finset.disjoint_left.mpr fun k hkN hk ↦
      (Finset.mem_sdiff.mp hk).2 (hs hkN)
    rw [Real.dist_eq, Finset.sum_union hdisj, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist
    rwa [horth_sum]
  have hdiff : ∑ k ∈ s, v k - ∑ k ∈ t, v k = ∑ k ∈ s \ t, v k - ∑ k ∈ t \ s, v k :=
    (Finset.sum_sdiff_sub_sum_sdiff).symm
  have horth_diff : ⟪∑ k ∈ s \ t, v k, ∑ k ∈ t \ s, v k⟫_ℂ = 0 := by
    simp only [sum_inner, inner_sum]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
    have hne : k₁ ≠ k₂ := fun heq ↦ by
      subst heq
      exact (Finset.mem_sdiff.mp hk₂).2 (Finset.mem_sdiff.mp hk₁).1
    simp [v, inner_modeEmbed, hne.symm]
  have horth_diff' : ⟪∑ k ∈ t \ s, v k, ∑ k ∈ s \ t, v k⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth_diff, map_zero]
  have hnorm_diff : ‖∑ k ∈ s, v k - ∑ k ∈ t, v k‖ ^ 2 =
      ‖∑ k ∈ s \ t, v k‖ ^ 2 + ‖∑ k ∈ t \ s, v k‖ ^ 2 := by
    rw [hdiff]
    have hre : ‖(∑ k ∈ s \ t, v k) - ∑ k ∈ t \ s, v k‖ ^ 2 =
        RCLike.re ⟪(∑ k ∈ s \ t, v k) - ∑ k ∈ t \ s, v k,
          (∑ k ∈ s \ t, v k) - ∑ k ∈ t \ s, v k⟫_ℂ :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hre, inner_sub_left, inner_sub_right, inner_sub_right, horth_diff, horth_diff',
      map_sub, map_sub, map_sub, map_zero, zero_sub, sub_zero, sub_neg_eq_add,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  rw [dist_eq_norm]
  have hsq_lt : ‖∑ k ∈ s, v k - ∑ k ∈ t, v k‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_diff]; linarith
  nlinarith [norm_nonneg (∑ k ∈ s, v k - ∑ k ∈ t, v k), hsq_lt]

private lemma ae_eq_of_slice_ae_eq (m d : ℕ)
    {g₁ g₂ : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : ∀ k : Fin m → ℤ, (fun ξ ↦ g₁ (k, ξ)) =ᵐ[volume] fun ξ ↦ g₂ (k, ξ)) :
    g₁ =ᵐ[semiperiodicDualMeasure m d] g₂ := by
  rw [EventuallyEq, ae_iff, semiperiodicDualMeasure_def]
  have hsub : {p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) | g₁ p ≠ g₂ p} ⊆
      ⋃ k : Fin m → ℤ, ({k} : Set (Fin m → ℤ)) ×ˢ
        toMeasurable volume {ξ : EuclideanSpace ℝ (Fin d) | g₁ (k, ξ) ≠ g₂ (k, ξ)} := by
    rintro ⟨k, ξ⟩ hne
    exact Set.mem_iUnion.mpr ⟨k, rfl, subset_toMeasurable _ _ hne⟩
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [Measure.prod_prod, Measure.count_singleton, one_mul, measure_toMeasurable]
  exact ae_iff.mp (hg k)

private lemma semiperiodicFourierL2_left_inv (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    dualToSpaceInv m d ((memLp_dualFourierFn m d f).toLp _) = f := by
  have hslice : ∀ k : Fin m → ℤ,
      (ae_memLp_dual_slice m d ((memLp_dualFourierFn m d f).toLp _) k).toLp _ =
        scaledFourierL2 d (torusMode m d k f) := by
    intro k
    refine Lp.ext ?_
    have h1 := (ae_memLp_dual_slice m d ((memLp_dualFourierFn m d f).toLp _) k).coeFn_toLp
    have h2 := (memLp_dualFourierFn m d f).coeFn_toLp
    have h2s : (fun ξ ↦ ((memLp_dualFourierFn m d f).toLp _ : _ → ℂ) (k, ξ)) =ᵐ[volume]
        fun ξ ↦ dualFourierFn m d f (k, ξ) := by
      have hae := Measure.ae_ae_of_ae_prod h2
      rw [Measure.ae_count_iff] at hae; exact hae k
    have h3 := (Lp.aestronglyMeasurable (scaledFourierL2 d (torusMode m d k f))).ae_eq_mk
    filter_upwards [h1, h2s, h3] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, dualFourierFn, ← hξ3]
  simp_rw [dualToSpaceInv, hslice, LinearIsometryEquiv.symm_apply_apply]
  exact (hasSum_modeEmbed_torusMode m d f).tsum_eq

private lemma semiperiodicFourierL2_right_inv (m d : ℕ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    (memLp_dualFourierFn m d (dualToSpaceInv m d g)).toLp _ = g := by
  refine Lp.ext ?_
  have hmode : ∀ k : Fin m → ℤ,
      torusMode m d k (dualToSpaceInv m d g) =
        (scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g k).toLp _) := by
    intro k
    have hsum := (summable_dualToSpaceInv m d g).hasSum
    have hmap := hsum.map (torusMode m d k) (torusMode m d k).continuous
    have hval : (fun j : Fin m → ℤ ↦ torusMode m d k (modeEmbed m d j
        ((scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g j).toLp _)))) =
        fun j ↦ if j = k then
          (scaledFourierL2 d).symm ((ae_memLp_dual_slice m d g k).toLp _) else 0 := by
      funext j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, torusMode_modeEmbed_of_ne m d (Ne.symm hj)]
    rw [Function.comp_def] at hmap
    simp_rw [hval] at hmap
    dsimp only [dualToSpaceInv]
    exact hmap.unique (hasSum_ite_eq k _)
  have hae := (memLp_dualFourierFn m d (dualToSpaceInv m d g)).coeFn_toLp
  refine hae.trans (ae_eq_of_slice_ae_eq m d fun k ↦ ?_)
  have h3 := (Lp.aestronglyMeasurable
    (scaledFourierL2 d (torusMode m d k (dualToSpaceInv m d g)))).ae_eq_mk
  have h4 := (ae_memLp_dual_slice m d g k).coeFn_toLp
  filter_upwards [h3, h4] with ξ hξ3 hξ4
  rw [dualFourierFn, ← hξ3, hmode k, LinearIsometryEquiv.apply_symm_apply, hξ4]

private lemma semiperiodicFourierL2_map_add (m d : ℕ)
    (f₁ f₂ : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    (memLp_dualFourierFn m d (f₁ + f₂)).toLp _ =
      (memLp_dualFourierFn m d f₁).toLp _ + (memLp_dualFourierFn m d f₂).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [(memLp_dualFourierFn m d (f₁ + f₂)).coeFn_toLp,
    Lp.coeFn_add ((memLp_dualFourierFn m d f₁).toLp _) ((memLp_dualFourierFn m d f₂).toLp _),
    (memLp_dualFourierFn m d f₁).coeFn_toLp,
    (memLp_dualFourierFn m d f₂).coeFn_toLp,
    ae_eq_of_slice_ae_eq m d (g₁ := dualFourierFn m d (f₁ + f₂))
      (g₂ := fun p ↦ dualFourierFn m d f₁ p + dualFourierFn m d f₂ p) fun k ↦ by
      have hm1 := (Lp.aestronglyMeasurable
        (scaledFourierL2 d (torusMode m d k (f₁ + f₂)))).ae_eq_mk
      have hm2 := (Lp.aestronglyMeasurable
        (scaledFourierL2 d (torusMode m d k f₁))).ae_eq_mk
      have hm3 := (Lp.aestronglyMeasurable
        (scaledFourierL2 d (torusMode m d k f₂))).ae_eq_mk
      have hadd : scaledFourierL2 d (torusMode m d k (f₁ + f₂)) =
          scaledFourierL2 d (torusMode m d k f₁) + scaledFourierL2 d (torusMode m d k f₂) := by
        rw [map_add, map_add]
      have hcoe := Lp.coeFn_add (scaledFourierL2 d (torusMode m d k f₁))
        (scaledFourierL2 d (torusMode m d k f₂))
      filter_upwards [hm1, hm2, hm3, hcoe] with ξ h1 h2 h3 h4
      rw [dualFourierFn, ← h1, hadd, h4, Pi.add_apply, dualFourierFn,
        dualFourierFn, ← h2, ← h3]]
    with p h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]

private lemma semiperiodicFourierL2_map_smul (m d : ℕ) (c : ℂ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    (memLp_dualFourierFn m d (c • f)).toLp _ =
      c • (memLp_dualFourierFn m d f).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [(memLp_dualFourierFn m d (c • f)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_dualFourierFn m d f).toLp _),
    (memLp_dualFourierFn m d f).coeFn_toLp,
    ae_eq_of_slice_ae_eq m d (g₁ := dualFourierFn m d (c • f))
      (g₂ := fun p ↦ c * dualFourierFn m d f p) fun k ↦ by
      have hm1 := (Lp.aestronglyMeasurable
        (scaledFourierL2 d (torusMode m d k (c • f)))).ae_eq_mk
      have hm2 := (Lp.aestronglyMeasurable
        (scaledFourierL2 d (torusMode m d k f))).ae_eq_mk
      have hsmul : scaledFourierL2 d (torusMode m d k (c • f)) =
          c • scaledFourierL2 d (torusMode m d k f) := by
        rw [map_smul, map_smul]
      have hcoe := Lp.coeFn_smul c (scaledFourierL2 d (torusMode m d k f))
      filter_upwards [hm1, hm2, hcoe] with ξ h1 h2 h3
      rw [dualFourierFn, ← h1, hsmul, h3, Pi.smul_apply, smul_eq_mul, dualFourierFn, ← h2]]
    with p h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma semiperiodicFourierL2_norm_map (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    ‖(memLp_dualFourierFn m d f).toLp _‖ = ‖f‖ := by
  rw [Lp.norm_toLp, eLpNorm_dualFourierFn_eq, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- Unitary mixed Plancherel isomorphism
`L²(𝕋^m × ℝ^d) ≃ₗᵢ[ℂ] L²(ℤ^m × ℝ^d)`. -/
def semiperiodicFourierL2 (m d : ℕ) :
    Lp ℂ 2 (semiperiodicSpaceMeasure m d) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (semiperiodicDualMeasure m d) where
  toFun f := (memLp_dualFourierFn m d f).toLp _
  invFun g := dualToSpaceInv m d g
  left_inv := semiperiodicFourierL2_left_inv m d
  right_inv := semiperiodicFourierL2_right_inv m d
  map_add' := semiperiodicFourierL2_map_add m d
  map_smul' := semiperiodicFourierL2_map_smul m d
  norm_map' := semiperiodicFourierL2_norm_map m d

/-- Slicewise almost-everywhere formula relating `semiperiodicFourierL2` to
`scaledFourierL2 d (torusMode m d k f)`. -/
theorem coeFn_semiperiodicFourierL2_slice (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) (k : Fin m → ℤ) :
    (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (semiperiodicFourierL2 m d f) (k, ξ)) =ᵐ[volume]
      scaledFourierL2 d (torusMode m d k f) := by
  have h1 := (memLp_dualFourierFn m d f).coeFn_toLp
  have h1s : (fun ξ ↦ (semiperiodicFourierL2 m d f : _ → ℂ) (k, ξ)) =ᵐ[volume]
      fun ξ ↦ dualFourierFn m d f (k, ξ) := by
    have hae := Measure.ae_ae_of_ae_prod h1
    rw [Measure.ae_count_iff] at hae; exact hae k
  have h2 := (Lp.aestronglyMeasurable (scaledFourierL2 d (torusMode m d k f))).ae_eq_mk
  filter_upwards [h1s, h2] with ξ hξ1 hξ2
  exact hξ1.trans (hξ2.symm)

/-- On $L^1 \cap L^2$, `semiperiodicFourierL2` agrees a.e. with `semiperiodicFourier`. -/
theorem coeFn_semiperiodicFourierL2_eq_fourier {m d : ℕ}
    {f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f (semiperiodicSpaceMeasure m d))
    (hf₂ : MemLp f 2 (semiperiodicSpaceMeasure m d)) :
    (semiperiodicFourierL2 m d (hf₂.toLp f) :
        (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[semiperiodicDualMeasure m d]
      fun p ↦ semiperiodicFourier m d f p.1 p.2 := by
  refine ae_eq_of_slice_ae_eq m d fun k ↦ ?_
  have hslice := coeFn_semiperiodicFourierL2_slice m d (hf₂.toLp f) k
  let gk : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
      ∫ x : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) x * f (x, y)
        ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi))
  have hgk_int : Integrable gk volume := by
    have hint_prod : Integrable
        (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
          UnitAddTorus.mFourier (-k) p.1 * f p)
        ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) := by
      rw [← semiperiodicSpaceMeasure_def]
      exact hf₁.bdd_mul (c := 1)
        ((UnitAddTorus.mFourier (-k)).continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ le_of_eq (norm_mFourier_apply_eq_one _ _))
    exact hint_prod.integral_prod_right.const_mul _
  have hgk_ae :
      (torusMode m d k (hf₂.toLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] gk := by
    have hcoe : (hf₂.toLp f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) → ℂ)
        =ᵐ[(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume] f := by
      rw [← semiperiodicSpaceMeasure_def]; exact hf₂.coeFn_toLp
    have hae_prod := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hcoe)
    filter_upwards [coeFn_torusMode m d k (hf₂.toLp f), hae_prod] with y hy hy_slice
    rw [hy]; dsimp only [gk]; congr 1
    exact integral_congr_ae
      (hy_slice.mono fun x hx ↦ by dsimp only [Prod.swap] at hx ⊢; rw [hx])
  have hgk_mem : MemLp gk 2 volume :=
    (Lp.memLp (torusMode m d k (hf₂.toLp f))).ae_eq hgk_ae
  have htoLp_eq : hgk_mem.toLp gk = torusMode m d k (hf₂.toLp f) :=
    Lp.ext (hgk_mem.coeFn_toLp.trans hgk_ae.symm)
  have hint_sc := coeFn_scaledFourierL2_eq_integral hgk_int hgk_mem
  rw [htoLp_eq] at hint_sc
  filter_upwards [hslice, hint_sc] with ξ hξ1 hξ2
  rw [hξ1, hξ2, semiperiodicFourier_apply]
  have hint_f : Integrable
      (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d) ↦
        f p * (UnitAddTorus.mFourier (-k) p.1 * Complex.exp (-Complex.I * (⟪p.2, ξ⟫_ℝ : ℂ))))
      ((UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)).prod volume) := by
    simpa [semiperiodicSpaceMeasure_def] using integrable_semiperiodicFourier_integrand hf₁ k ξ
  rw [semiperiodicSpaceMeasure_def, integral_prod_symm _ hint_f]
  have hswap : ∀ y : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) * gk y =
      (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) *
        ∫ x : UnitAddTorus (Fin m),
          f (x, y) *
            (UnitAddTorus.mFourier (-k) x * Complex.exp (-Complex.I * (⟪y, ξ⟫_ℝ : ℂ)))
            ∂(UnitAddTorus.periodicBoxMeasure m (2 * Real.pi)) := fun y ↦ by
    dsimp only [gk]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hpi : (((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-((m : ℝ) / 2)) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-((m + d : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]; congr 2; ring
  simp_rw [hswap, integral_const_mul]
  rw [← mul_assoc, hpi]

end TorusModesAndPlancherel

/-! ### 4. Semi-Periodic Free Schrödinger Group -/

section SemiSchrodinger

private lemma continuous_semiperiodicFreqSq_exp {m d : ℕ} (t : ℝ) :
    Continuous fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * ((t * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_of_discreteTopology (f := fun k : Fin m → ℤ ↦
      ∑ i : Fin m, (k i : ℝ) ^ 2)).comp continuous_fst |>.add
      ((continuous_norm.pow 2).comp continuous_snd)))))

private noncomputable def phaseMulFn (m d : ℕ) (t : ℝ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d))
    (p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (-Complex.I * ((t * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) * g p

private lemma memLp_phaseMulFn (m d : ℕ) (t : ℝ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    MemLp (phaseMulFn m d t g) 2 (semiperiodicDualMeasure m d) :=
  (Lp.memLp g).of_le_mul ((continuous_semiperiodicFreqSq_exp t).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g))
    (ae_of_all _ fun p ↦ by rw [phaseMulFn, norm_mul, norm_exp_neg_I_mul_ofReal])

private lemma dualPhaseMul_norm_map (m d : ℕ) (t : ℝ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    ‖(memLp_phaseMulFn m d t g).toLp _‖ = ‖g‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (memLp_phaseMulFn m d t g).aestronglyMeasurable
    (Lp.aestronglyMeasurable g) (ae_of_all _ fun p ↦ by
      rw [phaseMulFn, norm_mul, norm_exp_neg_I_mul_ofReal, one_mul])

private noncomputable def dualPhaseMul (m d : ℕ) (t : ℝ) :
    Lp ℂ 2 (semiperiodicDualMeasure m d) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (semiperiodicDualMeasure m d) where
  toFun g := (memLp_phaseMulFn m d t g).toLp _
  invFun g := (memLp_phaseMulFn m d (-t) g).toLp _
  left_inv g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phaseMulFn m d (-t) ((memLp_phaseMulFn m d t g).toLp _)).coeFn_toLp,
      (memLp_phaseMulFn m d t g).coeFn_toLp] with p h1 h2
    rw [h1, phaseMulFn, h2, phaseMulFn, ← mul_assoc, ← Complex.exp_add]; simp
  right_inv g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phaseMulFn m d t ((memLp_phaseMulFn m d (-t) g).toLp _)).coeFn_toLp,
      (memLp_phaseMulFn m d (-t) g).coeFn_toLp] with p h1 h2
    rw [h1, phaseMulFn, h2, phaseMulFn, ← mul_assoc, ← Complex.exp_add]; simp
  map_add' g₁ g₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phaseMulFn m d t (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_phaseMulFn m d t g₁).toLp _) ((memLp_phaseMulFn m d t g₂).toLp _),
      (memLp_phaseMulFn m d t g₁).coeFn_toLp, (memLp_phaseMulFn m d t g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with p h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, phaseMulFn, phaseMulFn, phaseMulFn, h5, Pi.add_apply]; ring
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phaseMulFn m d t (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_phaseMulFn m d t g).toLp _),
      (memLp_phaseMulFn m d t g).coeFn_toLp, Lp.coeFn_smul c g] with p h1 h2 h3 h4
    dsimp only [RingHom.id_apply] at h2 ⊢
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, phaseMulFn, phaseMulFn, h4, Pi.smul_apply,
      smul_eq_mul]; ring
  norm_map' := dualPhaseMul_norm_map m d t

private lemma coeFn_dualPhaseMul (m d : ℕ) (t : ℝ)
    (g : Lp ℂ 2 (semiperiodicDualMeasure m d)) :
    (dualPhaseMul m d t g : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ)
      =ᵐ[semiperiodicDualMeasure m d] phaseMulFn m d t g :=
  (memLp_phaseMulFn m d t g).coeFn_toLp

/-- Unitary free Schrödinger group `e^{i t Δ}` on `L²(𝕋^m × ℝ^d)`. -/
def semiperiodicSchrodinger (m d : ℕ) (t : ℝ) :
    Lp ℂ 2 (semiperiodicSpaceMeasure m d) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (semiperiodicSpaceMeasure m d) :=
  (semiperiodicFourierL2 m d).trans
    ((dualPhaseMul m d t).trans (semiperiodicFourierL2 m d).symm)

@[simp]
theorem semiperiodicSchrodinger_zero (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    semiperiodicSchrodinger m d 0 f = f := by
  apply (semiperiodicFourierL2 m d).injective
  simp only [semiperiodicSchrodinger, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_dualPhaseMul m d 0 (semiperiodicFourierL2 m d f)] with p hp
  simp [hp, phaseMulFn]

theorem semiperiodicSchrodinger_add (m d : ℕ) (s t : ℝ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    semiperiodicSchrodinger m d (s + t) f =
      semiperiodicSchrodinger m d s (semiperiodicSchrodinger m d t f) := by
  apply (semiperiodicFourierL2 m d).injective
  simp only [semiperiodicSchrodinger, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_dualPhaseMul m d (s + t) (semiperiodicFourierL2 m d f),
    coeFn_dualPhaseMul m d s (dualPhaseMul m d t (semiperiodicFourierL2 m d f)),
    coeFn_dualPhaseMul m d t (semiperiodicFourierL2 m d f)] with p h1 h2 h3
  rw [h1, h2]; simp only [phaseMulFn]; rw [h3]
  simp only [phaseMulFn, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem coeFn_semiperiodicFourierL2_semiperiodicSchrodinger (m d : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    (semiperiodicFourierL2 m d (semiperiodicSchrodinger m d t f) :
        (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[semiperiodicDualMeasure m d]
      fun p ↦ Complex.exp (-Complex.I * ((t * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) *
        semiperiodicFourierL2 m d f p := by
  simp only [semiperiodicSchrodinger, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact coeFn_dualPhaseMul m d t (semiperiodicFourierL2 m d f)

/-- Strong continuity `t ↦ semiperiodicSchrodinger m d t f` in `L²(𝕋^m × ℝ^d)`. -/
theorem continuous_semiperiodicSchrodinger (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    Continuous (fun t : ℝ ↦ semiperiodicSchrodinger m d t f) := by
  rw [continuous_iff_seqContinuous]
  intro u t₀ hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g := semiperiodicFourierL2 m d f
  let F : ℕ → (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℝ := fun n p ↦
    ‖(Complex.exp (-Complex.I * ((u n * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ))) *
      (g : _ → ℂ) p‖ ^ 2
  have hnorm_sq : ∀ n : ℕ,
      ‖semiperiodicSchrodinger m d (u n) f - semiperiodicSchrodinger m d t₀ f‖ ^ 2 =
        ∫ p, F n p ∂(semiperiodicDualMeasure m d) := fun n ↦ by
    have hmap : ‖semiperiodicSchrodinger m d (u n) f - semiperiodicSchrodinger m d t₀ f‖ =
        ‖semiperiodicFourierL2 m d (semiperiodicSchrodinger m d (u n) f) -
          semiperiodicFourierL2 m d (semiperiodicSchrodinger m d t₀ f)‖ := by
      rw [← map_sub, (semiperiodicFourierL2 m d).norm_map]
    rw [hmap, (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (semiperiodicFourierL2 m d (semiperiodicSchrodinger m d (u n) f))
        (semiperiodicFourierL2 m d (semiperiodicSchrodinger m d t₀ f)),
      coeFn_semiperiodicFourierL2_semiperiodicSchrodinger m d (u n) f,
      coeFn_semiperiodicFourierL2_semiperiodicSchrodinger m d t₀ f] with p hp h1 h2
    rw [hp, Pi.sub_apply, h1, h2, inner_self_eq_norm_sq (𝕜 := ℂ)]; simp only [F]; congr 2; ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (semiperiodicDualMeasure m d) := fun n ↦
    ((((continuous_semiperiodicFreqSq_exp (u n)).sub
      (continuous_semiperiodicFreqSq_exp t₀)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)).norm).pow 2
  have htend_sq := tendsto_integral_of_dominated_convergence
    (fun p ↦ (4 : ℝ) * ‖(g : _ → ℂ) p‖ ^ 2) hF_meas
    (((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul 4)
    (fun n ↦ ae_of_all _ fun p ↦ by
      dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hle2 : ‖Complex.exp (-Complex.I * ((u n * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ))‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          rw [norm_exp_neg_I_mul_ofReal, norm_exp_neg_I_mul_ofReal]; norm_num)
      have hsq : ‖Complex.exp (-Complex.I * ((u n * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp
          (-Complex.I * ((u n * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)))]
      exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring))
    (ae_of_all _ fun p ↦ by
      have hc : Continuous fun t : ℝ ↦
          ‖(Complex.exp (-Complex.I * ((t * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ))) *
            (g : _ → ℂ) p‖ ^ 2 :=
        (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))).sub continuous_const).mul
          continuous_const).norm.pow 2
      have h0 : ‖(Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t₀ * semiperiodicFreqSq p.1 p.2 : ℝ) : ℂ))) *
          (g : _ → ℂ) p‖ ^ 2 = 0 := by simp
      simpa only [F, Function.comp_def, h0] using (hc.tendsto t₀).comp hu)
  simp_rw [integral_zero, ← hnorm_sq] at htend_sq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp htend_sq

/-- Modewise factorization of the semi-periodic Schrödinger group:
`(e^{i t Δ} f)_k = e^{-i t |k|^2} • TauCeti.schrodingerPropagator ℂ t (f_k)`. -/
theorem torusMode_semiperiodicSchrodinger (m d : ℕ) (t : ℝ) (k : Fin m → ℤ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    torusMode m d k (semiperiodicSchrodinger m d t f) =
      Complex.exp (-Complex.I * ((t * ∑ i : Fin m, (k i : ℝ) ^ 2 : ℝ) : ℂ)) •
        TauCeti.schrodingerPropagator ℂ t (torusMode m d k f) := by
  apply (scaledFourierL2 d).injective
  refine Lp.ext ?_
  have h1 := coeFn_semiperiodicFourierL2_slice m d (semiperiodicSchrodinger m d t f) k
  have h2 := coeFn_semiperiodicFourierL2_semiperiodicSchrodinger m d t f
  have h2s : (fun ξ ↦ (semiperiodicFourierL2 m d (semiperiodicSchrodinger m d t f) :
        _ → ℂ) (k, ξ)) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-Complex.I * ((t * semiperiodicFreqSq k ξ : ℝ) : ℂ)) *
        semiperiodicFourierL2 m d f (k, ξ) := by
    have hae := Measure.ae_ae_of_ae_prod h2
    rw [Measure.ae_count_iff] at hae; exact hae k
  have h3 := coeFn_semiperiodicFourierL2_slice m d f k
  have h5 := coeFn_scaledFourierL2_schrodingerPropagator d t (torusMode m d k f)
  have hsmul : scaledFourierL2 d
      (Complex.exp (-Complex.I * ((t * ∑ i : Fin m, (k i : ℝ) ^ 2 : ℝ) : ℂ)) •
        TauCeti.schrodingerPropagator ℂ t (torusMode m d k f)) =
      Complex.exp (-Complex.I * ((t * ∑ i : Fin m, (k i : ℝ) ^ 2 : ℝ) : ℂ)) •
        scaledFourierL2 d (TauCeti.schrodingerPropagator ℂ t (torusMode m d k f)) :=
    map_smul _ _ _
  have h6 := Lp.coeFn_smul
    (Complex.exp (-Complex.I * ((t * ∑ i : Fin m, (k i : ℝ) ^ 2 : ℝ) : ℂ)))
    (scaledFourierL2 d (TauCeti.schrodingerPropagator ℂ t (torusMode m d k f)))
  filter_upwards [h1, h2s, h3, h5, h6] with ξ hξ1 hξ2 hξ3 hξ5 hξ6
  rw [← hξ1, hξ2, hξ3, hsmul, hξ6, Pi.smul_apply, smul_eq_mul, hξ5, semiperiodicFreqSq_def]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

end SemiSchrodinger

end PaperLib.SemiperiodicSchrodinger
