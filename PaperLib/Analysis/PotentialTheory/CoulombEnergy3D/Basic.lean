module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PaperLib.Analysis.PotentialTheory.CoulombEnergy3D.ShellTheorem
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Three-Dimensional Coulomb Bilinear Form and Energy

The three-dimensional Coulomb bilinear form
`coulombBilin3D f g = (1 / 2) * ∫ x, ∫ y, (f x * g y) / ‖x - y‖` and Coulomb energy
`coulombEnergy3D f = coulombBilin3D f f` on `EuclideanSpace ℝ (Fin 3)` with respect to canonical
Lebesgue measure `volume`.

We establish product integrability and quantitative `L¹ ∩ L²` bounds, algebraic and geometric
symmetries (symmetry, bilinearity, translation invariance, mass-preserving dilation scaling,
positivity, and monotonicity), the Gaussian kernel representation giving positive semidefiniteness
and Cauchy–Schwarz, Benguria–Brezis–Lieb attraction control on `W^{1,2}(ℝ³) ∩ L¹(ℝ³)`, and Fatou
lower semicontinuity.

## Main definitions

* `PaperLib.PotentialTheory.coulombBilin3D`: the three-dimensional Coulomb bilinear form
  `(1 / 2) * ∫ x, ∫ y, (f x * g y) / ‖x - y‖`.
* `PaperLib.PotentialTheory.coulombEnergy3D`: the three-dimensional Coulomb self-energy
  `coulombBilin3D f f`.

## Main results

* Basic API:
  - `PaperLib.PotentialTheory.coulombBilin3D_def`, `PaperLib.PotentialTheory.coulombEnergy3D_def`
  - `PaperLib.PotentialTheory.coulombBilin3D_congr_ae`,
    `PaperLib.PotentialTheory.coulombEnergy3D_congr_ae`
  - `PaperLib.PotentialTheory.coulombBilin3D_zero_left`,
    `PaperLib.PotentialTheory.coulombBilin3D_zero_right`,
    `PaperLib.PotentialTheory.coulombEnergy3D_zero`
* Integrability, bounds, and symmetries on `L¹(ℝ³) ∩ L²(ℝ³)`:
  - `PaperLib.PotentialTheory.integrable_coulomb_prod`,
    `PaperLib.PotentialTheory.abs_coulombBilin3D_le`
  - `PaperLib.PotentialTheory.coulombBilin3D_comm`
  - `PaperLib.PotentialTheory.coulombBilin3D_add_left`,
    `PaperLib.PotentialTheory.coulombBilin3D_add_right`
  - `PaperLib.PotentialTheory.coulombBilin3D_smul_left`,
    `PaperLib.PotentialTheory.coulombBilin3D_smul_right`
  - `PaperLib.PotentialTheory.coulombBilin3D_sub_left`,
    `PaperLib.PotentialTheory.coulombBilin3D_sub_right`
  - `PaperLib.PotentialTheory.coulombBilin3D_neg_left`,
    `PaperLib.PotentialTheory.coulombBilin3D_neg_right`
  - `PaperLib.PotentialTheory.coulombEnergy3D_add`,
    `PaperLib.PotentialTheory.coulombEnergy3D_sub`,
    `PaperLib.PotentialTheory.coulombEnergy3D_smul`
  - `PaperLib.PotentialTheory.coulombBilin3D_translate`
  - `PaperLib.PotentialTheory.coulombBilin3D_dilate`,
    `PaperLib.PotentialTheory.coulombEnergy3D_dilate`
  - `PaperLib.PotentialTheory.coulombBilin3D_nonneg_of_nonneg`,
    `PaperLib.PotentialTheory.coulombBilin3D_mono`
* Gaussian representation, positive semidefiniteness, and Cauchy–Schwarz:
  - `PaperLib.PotentialTheory.inv_norm_sub_eq_integral_gaussian_fin3`
  - `PaperLib.PotentialTheory.coulombEnergy3D_nonneg`,
    `PaperLib.PotentialTheory.abs_coulombBilin3D_le_sqrt`
* Benguria–Brezis–Lieb attraction control:
  - `PaperLib.PotentialTheory.integrable_div_norm_of_l1_l2`,
    `PaperLib.PotentialTheory.integral_abs_div_norm_le_of_l1_l2`
  - `PaperLib.PotentialTheory.exists_coulomb_attraction_bound`
* Fatou lower semicontinuity:
  - `PaperLib.PotentialTheory.ofReal_coulombBilin3D_le_liminf`,
    `PaperLib.PotentialTheory.ofReal_coulombEnergy3D_le_liminf`,
    `PaperLib.PotentialTheory.coulombEnergy3D_le_liminf`

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972.
  DOI: `10.1007/978-3-642-65183-0`.
* Elliott Lieb and Michael Loss, *Analysis*, Graduate Studies in Mathematics, Vol. 14,
  American Mathematical Society, 2001. DOI: `10.1090/gsm/014`.
* Sylvia Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2015. DOI: `10.4171/152`.
* B. C. Carlson and G. S. Rushbrooke, *On the expansion of a Coulomb potential in spherical
  harmonics*, Math. Proc. Cambridge Philos. Soc. 46(4) (1950), 626–633.
  DOI: `10.1017/s0305004100026190`.
* Etienne Sandier and Sylvia Serfaty, *2D Coulomb gases and the renormalized energy*,
  Ann. Probab. 43(4) (2015), 2026–2083. DOI: `10.1214/14-aop927`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.PotentialTheory

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Definitions and basic API -/

/-- The three-dimensional Coulomb bilinear form
`(1 / 2) * ∫ x, ∫ y, (f x * g y) / ‖x - y‖` on `EuclideanSpace ℝ (Fin 3)`. -/
def coulombBilin3D (f g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 2) * ∫ x : EuclideanSpace ℝ (Fin 3),
    ∫ y : EuclideanSpace ℝ (Fin 3), (f x * g y) / ‖x - y‖ ∂volume ∂volume

/-- The three-dimensional Coulomb self-energy `coulombBilin3D f f` on
`EuclideanSpace ℝ (Fin 3)`. -/
def coulombEnergy3D (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  coulombBilin3D f f

/-- Unfolding identity for `PaperLib.PotentialTheory.coulombBilin3D`. -/
theorem coulombBilin3D_def (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D f g =
      (1 / 2) * ∫ x : EuclideanSpace ℝ (Fin 3),
        ∫ y : EuclideanSpace ℝ (Fin 3), (f x * g y) / ‖x - y‖ ∂volume ∂volume := by
  rfl

/-- Unfolding identity for `PaperLib.PotentialTheory.coulombEnergy3D`. -/
theorem coulombEnergy3D_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombEnergy3D f = coulombBilin3D f f := by
  rfl

/-- Congruence of `coulombBilin3D` under almost everywhere equality in both arguments. -/
theorem coulombBilin3D_congr_ae {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    coulombBilin3D f₁ g₁ = coulombBilin3D f₂ g₂ := by
  simp only [coulombBilin3D]
  congr 1
  exact integral_congr_ae (hf.mono fun x hx ↦
    integral_congr_ae (hg.mono fun y hy ↦ by dsimp only; rw [hx, hy]))

/-- Congruence of `coulombEnergy3D` under almost everywhere equality. -/
theorem coulombEnergy3D_congr_ae {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) :
    coulombEnergy3D f₁ = coulombEnergy3D f₂ :=
  coulombBilin3D_congr_ae hf hf

/-- The 3D Coulomb bilinear form vanishes when its left argument is zero. -/
@[simp]
theorem coulombBilin3D_zero_left (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D 0 g = 0 := by simp [coulombBilin3D]

/-- The 3D Coulomb bilinear form vanishes when its right argument is zero. -/
@[simp]
theorem coulombBilin3D_zero_right (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D f 0 = 0 := by simp [coulombBilin3D]

/-- The 3D Coulomb self-energy of the zero function vanishes. -/
@[simp]
theorem coulombEnergy3D_zero :
    coulombEnergy3D 0 = 0 := by rw [coulombEnergy3D_def, coulombBilin3D_zero_left]

/-! ### Integrability, quantitative bounds, and symmetries -/

private lemma ae_prod_ne_fin3 :
    ∀ᵐ p : R3 × R3 ∂((volume : Measure R3).prod volume), p.1 ≠ p.2 := by
  have hdiag : MeasurableSet {p : R3 × R3 | p.1 ≠ p.2} :=
    (isClosed_diagonal (X := R3)).measurableSet.compl
  rw [Measure.ae_prod_iff_ae_ae hdiag]
  exact Eventually.of_forall fun x ↦ ((volume : Measure R3).ae_ne x).mono fun _ hy ↦ hy.symm

private lemma lintegral_enorm_sq_eq_ofReal_integral_sq {f : R3 → ℝ} (hf2 : MemLp f 2 volume) :
    ∫⁻ x : R3, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = ENNReal.ofReal (∫ x : R3, f x ^ 2 ∂volume) := by
  have hsq : Integrable (fun x : R3 ↦ f x ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).mp hf2).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun _ ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma lintegral_enorm_sq_rpow_half_eq {f f₀ : R3 → ℝ}
    (hf2 : MemLp f 2 volume) (hae : f =ᵐ[volume] f₀) :
    (∫⁻ x : R3, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (√(∫ x : R3, f x ^ 2 ∂volume)) := by
  rw [lintegral_congr_ae (hae.symm.mono fun _ hx ↦ by rw [hx]),
    lintegral_enorm_sq_eq_ofReal_integral_sq hf2,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow]

private lemma lintegral_enorm_eq_ofReal_integral_abs {f : R3 → ℝ} (hf1 : Integrable f volume) :
    ∫⁻ x : R3, ‖f x‖ₑ ∂volume = ENNReal.ofReal (∫ x : R3, |f x| ∂volume) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf1.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]

private lemma lintegral_inv_enorm_ball_one_fin3 :
    ∫⁻ z in Metric.ball (0 : R3) 1, ‖z‖ₑ⁻¹ ∂volume = ENNReal.ofReal (2 * Real.pi) := by
  have hball := integral_inv_norm_ball_fin3 (R := 1) zero_le_one
  rw [one_pow, mul_one] at hball
  rw [← hball, ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_norm_ball_fin3 1)
    (Eventually.of_forall fun z ↦ inv_nonneg.mpr (norm_nonneg z))]
  refine lintegral_congr_ae
    ((ae_restrict_of_ae ((volume : Measure R3).ae_ne 0)).mono fun z hz ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hz), ofReal_norm]

private lemma lintegral_ball_coulomb_prod_le {f g f₀ g₀ : R3 → ℝ}
    (hf2 : MemLp f 2 volume) (hg2 : MemLp g 2 volume)
    (hf₀m : Measurable f₀) (hg₀m : Measurable g₀)
    (hf₀ae : f =ᵐ[volume] f₀) (hg₀ae : g =ᵐ[volume] g₀) :
    ∫⁻ p : R3 × R3, (Metric.ball (0 : R3) 1).indicator (fun z ↦ ‖z‖ₑ⁻¹) (p.1 - p.2) *
        (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) *
        √(∫ x : R3, g x ^ 2 ∂volume)) := by
  let w : R3 → ℝ≥0∞ := (Metric.ball (0 : R3) 1).indicator fun z ↦ ‖z‖ₑ⁻¹
  have hw_meas : Measurable w := continuous_eNorm.measurable.inv.indicator measurableSet_ball
  have h1_meas : Measurable fun p : R3 × R3 ↦ w (p.1 - p.2) * (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) :=
    (hw_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((hf₀m.eNorm.comp measurable_fst).mul (hg₀m.eNorm.comp measurable_snd))
  rw [lintegral_prod _ h1_meas.aemeasurable]
  have hshift : ∀ x : R3, ∫⁻ y : R3, w (x - y) * (‖f₀ x‖ₑ * ‖g₀ y‖ₑ) ∂volume =
      ∫⁻ z : R3, w z * (‖f₀ x‖ₑ * ‖g₀ (x - z)‖ₑ) ∂volume := fun x ↦ by
    rw [← ((volume : Measure R3).measurePreserving_sub_left x).lintegral_comp_emb
      (MeasurableEquiv.subLeft x : R3 ≃ᵐ R3).measurableEmbedding]
    simp [sub_sub_cancel]
  simp_rw [hshift]
  have hswap_meas : AEMeasurable
      (Function.uncurry fun x z : R3 ↦ w z * (‖f₀ x‖ₑ * ‖g₀ (x - z)‖ₑ)) (volume.prod volume) :=
    ((hw_meas.comp measurable_snd).mul ((hf₀m.eNorm.comp measurable_fst).mul
      (hg₀m.eNorm.comp (measurable_fst.sub measurable_snd)))).aemeasurable
  rw [lintegral_lintegral_swap hswap_meas]
  have hinner : ∀ z : R3, ∫⁻ x : R3, w z * (‖f₀ x‖ₑ * ‖g₀ (x - z)‖ₑ) ∂volume ≤
      w z * (ENNReal.ofReal (√(∫ x : R3, f x ^ 2 ∂volume)) *
        ENNReal.ofReal (√(∫ x : R3, g x ^ 2 ∂volume))) := fun z ↦ by
    have hm_prod : Measurable fun x : R3 ↦ ‖f₀ x‖ₑ * ‖g₀ (x - z)‖ₑ :=
      hf₀m.eNorm.mul (hg₀m.eNorm.comp (measurable_id.sub measurable_const))
    rw [lintegral_const_mul (w z) hm_prod]
    refine mul_le_mul_right ?_ (w z)
    have hg_meas : Measurable fun x : R3 ↦ ‖g₀ (x - z)‖ₑ :=
      hg₀m.eNorm.comp (measurable_id.sub (measurable_const (a := z)))
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
      (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1))
      hf₀m.eNorm.aemeasurable hg_meas.aemeasurable
    have htrans : ∫⁻ x : R3, ‖g₀ (x - z)‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x : R3, ‖g₀ x‖ₑ ^ (2 : ℝ) ∂volume :=
      (measurePreserving_sub_right (volume : Measure R3) z).lintegral_comp_emb
        (MeasurableEquiv.subRight z : R3 ≃ᵐ R3).measurableEmbedding (fun y ↦ ‖g₀ y‖ₑ ^ (2 : ℝ))
    simpa only [Pi.mul_apply, htrans, lintegral_enorm_sq_rpow_half_eq hf2 hf₀ae,
      lintegral_enorm_sq_rpow_half_eq hg2 hg₀ae] using hcs
  calc
    ∫⁻ z : R3, ∫⁻ x : R3, w z * (‖f₀ x‖ₑ * ‖g₀ (x - z)‖ₑ) ∂volume ∂volume
      ≤ ∫⁻ z : R3, w z * (ENNReal.ofReal (√(∫ x : R3, f x ^ 2 ∂volume)) *
          ENNReal.ofReal (√(∫ x : R3, g x ^ 2 ∂volume))) ∂volume := lintegral_mono hinner
    _ = (∫⁻ z : R3, w z ∂volume) * (ENNReal.ofReal (√(∫ x : R3, f x ^ 2 ∂volume)) *
          ENNReal.ofReal (√(∫ x : R3, g x ^ 2 ∂volume))) := lintegral_mul_const _ hw_meas
    _ = ENNReal.ofReal (2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) *
          √(∫ x : R3, g x ^ 2 ∂volume)) := by
        rw [lintegral_indicator measurableSet_ball, lintegral_inv_enorm_ball_one_fin3,
          ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma lintegral_coulomb_prod_le {f g : R3 → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ p : R3 × R3, ‖(f p.1 * g p.2) / ‖p.1 - p.2‖‖ₑ ∂(volume.prod volume) ≤
      ENNReal.ofReal (2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) *
          √(∫ x : R3, g x ^ 2 ∂volume) +
        (∫ x : R3, |f x| ∂volume) * (∫ x : R3, |g x| ∂volume)) := by
  let f₀ : R3 → ℝ := hf1.aestronglyMeasurable.mk f
  let g₀ : R3 → ℝ := hg1.aestronglyMeasurable.mk g
  have hf₀m : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀m : Measurable g₀ := hg1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hg₀ae : g =ᵐ[volume] g₀ := hg1.aestronglyMeasurable.ae_eq_mk
  have hker_ae : (fun p : R3 × R3 ↦ ‖(f p.1 * g p.2) / ‖p.1 - p.2‖‖ₑ) =ᵐ[volume.prod volume]
      fun p ↦ (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) / ‖p.1 - p.2‖ₑ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₀ae,
      Measure.quasiMeasurePreserving_snd.ae hg₀ae, ae_prod_ne_fin3] with p hfp hgp hne
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [hfp, hgp, ← ofReal_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpos,
      ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs,
      ← Real.norm_eq_abs, ofReal_norm, ofReal_norm, ofReal_norm]
  rw [lintegral_congr_ae hker_ae]
  let w : R3 → ℝ≥0∞ := (Metric.ball (0 : R3) 1).indicator fun z ↦ ‖z‖ₑ⁻¹
  have h1_meas : Measurable fun p : R3 × R3 ↦ w (p.1 - p.2) * (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) :=
    ((continuous_eNorm.measurable.inv.indicator measurableSet_ball).comp
      (measurable_fst.sub measurable_snd)).mul
      ((hf₀m.eNorm.comp measurable_fst).mul (hg₀m.eNorm.comp measurable_snd))
  have h2_meas : Measurable fun p : R3 × R3 ↦ ‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ :=
    (hf₀m.eNorm.comp measurable_fst).mul (hg₀m.eNorm.comp measurable_snd)
  have hsplit : ∀ᵐ p : R3 × R3 ∂(volume.prod volume),
      (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) / ‖p.1 - p.2‖ₑ ≤
        w (p.1 - p.2) * (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) + ‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ :=
    ae_prod_ne_fin3.mono fun p _ ↦ by
      by_cases hlt : ‖p.1 - p.2‖ < 1
      · have hmem : p.1 - p.2 ∈ Metric.ball (0 : R3) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        simp only [w, Set.indicator_of_mem hmem, div_eq_mul_inv, mul_comm (‖p.1 - p.2‖ₑ⁻¹)]
        exact le_self_add
      · push Not at hlt
        have hinv : ‖p.1 - p.2‖ₑ⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr
          (by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hlt)
        exact ((div_eq_mul_inv _ _).le.trans ((mul_le_mul_right hinv _).trans_eq (mul_one _))).trans
          le_add_self
  have hlong : ∫⁻ p : R3 × R3, ‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ ∂(volume.prod volume) =
      ENNReal.ofReal ((∫ x : R3, |f x| ∂volume) * (∫ x : R3, |g x| ∂volume)) := by
    have hfa : ∫⁻ x : R3, ‖f₀ x‖ₑ ∂volume = ENNReal.ofReal (∫ x : R3, |f x| ∂volume) := by
      rw [lintegral_congr_ae (hf₀ae.symm.mono fun _ hx ↦ by rw [hx])]
      exact lintegral_enorm_eq_ofReal_integral_abs hf1
    have hga : ∫⁻ x : R3, ‖g₀ x‖ₑ ∂volume = ENNReal.ofReal (∫ x : R3, |g x| ∂volume) := by
      rw [lintegral_congr_ae (hg₀ae.symm.mono fun _ hx ↦ by rw [hx])]
      exact lintegral_enorm_eq_ofReal_integral_abs hg1
    rw [lintegral_prod _ h2_meas.aemeasurable]
    simp_rw [lintegral_const_mul _ hg₀m.eNorm]
    rw [lintegral_mul_const _ hf₀m.eNorm, hfa, hga,
      ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
  calc
    ∫⁻ p : R3 × R3, (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) / ‖p.1 - p.2‖ₑ ∂(volume.prod volume)
      ≤ (∫⁻ p : R3 × R3, w (p.1 - p.2) * (‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ) ∂(volume.prod volume)) +
          ∫⁻ p : R3 × R3, ‖f₀ p.1‖ₑ * ‖g₀ p.2‖ₑ ∂(volume.prod volume) := by
        rw [← lintegral_add_left h1_meas]; exact lintegral_mono_ae hsplit
    _ ≤ ENNReal.ofReal (2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) *
            √(∫ x : R3, g x ^ 2 ∂volume)) +
          ENNReal.ofReal ((∫ x : R3, |f x| ∂volume) * (∫ x : R3, |g x| ∂volume)) := by
        rw [hlong]
        exact add_le_add_left (lintegral_ball_coulomb_prod_le hf2 hg2 hf₀m hg₀m hf₀ae hg₀ae) _
    _ = ENNReal.ofReal (2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) *
            √(∫ x : R3, g x ^ 2 ∂volume) +
          (∫ x : R3, |f x| ∂volume) * (∫ x : R3, |g x| ∂volume)) :=
        (ENNReal.ofReal_add (by positivity)
          (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
            (integral_nonneg fun _ ↦ abs_nonneg _))).symm

/-- For `f, g ∈ L¹(ℝ³) ∩ L²(ℝ³)`, the 3D Coulomb integrand `(x, y) ↦ (f x * g y) / ‖x - y‖` is
integrable on `ℝ³ × ℝ³`. -/
theorem integrable_coulomb_prod {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (f p.1 * g p.2) / ‖p.1 - p.2‖) (volume.prod volume) := by
  have hm : AEStronglyMeasurable
      (fun p : R3 × R3 ↦ (f p.1 * g p.2) / ‖p.1 - p.2‖) (volume.prod volume) := by
    simp_rw [div_eq_mul_inv]
    exact ((hf1.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      (hg1.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul
      (continuous_fst.sub continuous_snd).norm.measurable.inv.aestronglyMeasurable
  exact ⟨hm, (lintegral_coulomb_prod_le hf1 hf2 hg1 hg2).trans_lt ENNReal.ofReal_lt_top⟩

private lemma coulombBilin3D_eq_integral_prod {f g : R3 → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombBilin3D f g = (1 / 2) * ∫ p : R3 × R3, (f p.1 * g p.2) / ‖p.1 - p.2‖
      ∂(volume.prod volume) := by
  rw [coulombBilin3D_def, integral_prod _ (integrable_coulomb_prod hf1 hf2 hg1 hg2)]

/-- Quantitative `L¹ ∩ L²` upper bound on the 3D Coulomb bilinear form:
`|coulombBilin3D f g| ≤ π * √(∫ f²) * √(∫ g²) + (1 / 2) * (∫ |f|) * (∫ |g|)`. -/
theorem abs_coulombBilin3D_le {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    |coulombBilin3D f g| ≤
      Real.pi * √(∫ x : EuclideanSpace ℝ (Fin 3), f x ^ 2 ∂volume) *
          √(∫ x : EuclideanSpace ℝ (Fin 3), g x ^ 2 ∂volume) +
        (1 / 2) * (∫ x : EuclideanSpace ℝ (Fin 3), |f x| ∂volume) *
          (∫ x : EuclideanSpace ℝ (Fin 3), |g x| ∂volume) := by
  have hint := integrable_coulomb_prod hf1 hf2 hg1 hg2
  set B : ℝ := 2 * Real.pi * √(∫ x : R3, f x ^ 2 ∂volume) * √(∫ x : R3, g x ^ 2 ∂volume) +
    (∫ x : R3, |f x| ∂volume) * (∫ x : R3, |g x| ∂volume)
  have hBnn : 0 ≤ B := add_nonneg (by positivity)
    (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
  have hint_norm : ∫ p : R3 × R3, ‖(f p.1 * g p.2) / ‖p.1 - p.2‖‖ ∂(volume.prod volume) ≤ B := by
    refine (ENNReal.ofReal_le_ofReal_iff hBnn).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simpa only [ofReal_norm] using lintegral_coulomb_prod_le hf1 hf2 hg1 hg2
  rw [coulombBilin3D_eq_integral_prod hf1 hf2 hg1 hg2, abs_mul, abs_of_nonneg (by norm_num)]
  have hnorm_le : |∫ p : R3 × R3, (f p.1 * g p.2) / ‖p.1 - p.2‖ ∂(volume.prod volume)| ≤ B :=
    (norm_integral_le_integral_norm _).trans hint_norm
  linarith

/-- Symmetry of the 3D Coulomb bilinear form on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombBilin3D_comm {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombBilin3D f g = coulombBilin3D g f := by
  simp only [coulombBilin3D]
  congr 1
  rw [integral_integral_swap (integrable_coulomb_prod hf1 hf2 hg1 hg2)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦
    integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [mul_comm, norm_sub_rev]))

/-- Left additivity of the 3D Coulomb bilinear form on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombBilin3D_add_left {f₁ f₂ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁1 : Integrable f₁ volume) (hf₁2 : MemLp f₁ 2 volume)
    (hf₂1 : Integrable f₂ volume) (hf₂2 : MemLp f₂ 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombBilin3D (f₁ + f₂) g = coulombBilin3D f₁ g + coulombBilin3D f₂ g := by
  rw [coulombBilin3D_eq_integral_prod (hf₁1.add hf₂1) (hf₁2.add hf₂2) hg1 hg2,
    coulombBilin3D_eq_integral_prod hf₁1 hf₁2 hg1 hg2,
    coulombBilin3D_eq_integral_prod hf₂1 hf₂2 hg1 hg2, ← mul_add,
    ← integral_add (integrable_coulomb_prod hf₁1 hf₁2 hg1 hg2)
      (integrable_coulomb_prod hf₂1 hf₂2 hg1 hg2)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp only [Pi.add_apply, add_mul, add_div])

/-- Right additivity of the 3D Coulomb bilinear form on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombBilin3D_add_right {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg₁1 : Integrable g₁ volume) (hg₁2 : MemLp g₁ 2 volume)
    (hg₂1 : Integrable g₂ volume) (hg₂2 : MemLp g₂ 2 volume) :
    coulombBilin3D f (g₁ + g₂) = coulombBilin3D f g₁ + coulombBilin3D f g₂ := by
  rw [coulombBilin3D_comm hf1 hf2 (hg₁1.add hg₂1) (hg₁2.add hg₂2),
    coulombBilin3D_add_left hg₁1 hg₁2 hg₂1 hg₂2 hf1 hf2,
    coulombBilin3D_comm hg₁1 hg₁2 hf1 hf2, coulombBilin3D_comm hg₂1 hg₂2 hf1 hf2]

/-- Left homogeneity of the 3D Coulomb bilinear form. -/
theorem coulombBilin3D_smul_left (c : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D (c • f) g = c * coulombBilin3D f g := by
  simp only [coulombBilin3D, Pi.smul_apply, smul_eq_mul]
  have h : ∀ x : R3, ∫ y : R3, (c * f x * g y) / ‖x - y‖ ∂volume =
      c * ∫ y : R3, (f x * g y) / ‖x - y‖ ∂volume := fun x ↦ by
    rw [← integral_const_mul]; congr 1; funext y; ring
  simp_rw [h, integral_const_mul]; ring

/-- Right homogeneity of the 3D Coulomb bilinear form. -/
theorem coulombBilin3D_smul_right (c : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D f (c • g) = c * coulombBilin3D f g := by
  simp only [coulombBilin3D, Pi.smul_apply, smul_eq_mul]
  have h : ∀ x : R3, ∫ y : R3, (f x * (c * g y)) / ‖x - y‖ ∂volume =
      c * ∫ y : R3, (f x * g y) / ‖x - y‖ ∂volume := fun x ↦ by
    rw [← integral_const_mul]; congr 1; funext y; ring
  simp_rw [h, integral_const_mul]; ring

/-- Left negation law for the 3D Coulomb bilinear form. -/
theorem coulombBilin3D_neg_left (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D (-f) g = -coulombBilin3D f g := by
  simpa only [neg_one_smul, neg_one_mul] using coulombBilin3D_smul_left (-1) f g

/-- Right negation law for the 3D Coulomb bilinear form. -/
theorem coulombBilin3D_neg_right (f g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombBilin3D f (-g) = -coulombBilin3D f g := by
  simpa only [neg_one_smul, neg_one_mul] using coulombBilin3D_smul_right (-1) f g

/-- Left subtraction law for the 3D Coulomb bilinear form on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombBilin3D_sub_left {f₁ f₂ g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁1 : Integrable f₁ volume) (hf₁2 : MemLp f₁ 2 volume)
    (hf₂1 : Integrable f₂ volume) (hf₂2 : MemLp f₂ 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombBilin3D (f₁ - f₂) g = coulombBilin3D f₁ g - coulombBilin3D f₂ g := by
  rw [sub_eq_add_neg, coulombBilin3D_add_left hf₁1 hf₁2 hf₂1.neg hf₂2.neg hg1 hg2,
    coulombBilin3D_neg_left, sub_eq_add_neg]

/-- Right subtraction law for the 3D Coulomb bilinear form on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombBilin3D_sub_right {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg₁1 : Integrable g₁ volume) (hg₁2 : MemLp g₁ 2 volume)
    (hg₂1 : Integrable g₂ volume) (hg₂2 : MemLp g₂ 2 volume) :
    coulombBilin3D f (g₁ - g₂) = coulombBilin3D f g₁ - coulombBilin3D f g₂ := by
  rw [sub_eq_add_neg, coulombBilin3D_add_right hf1 hf2 hg₁1 hg₁2 hg₂1.neg hg₂2.neg,
    coulombBilin3D_neg_right, sub_eq_add_neg]

/-- Quadratic homogeneity of the 3D Coulomb energy under scalar multiplication. -/
theorem coulombEnergy3D_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coulombEnergy3D (c • f) = c ^ 2 * coulombEnergy3D f := by
  rw [coulombEnergy3D_def, coulombBilin3D_smul_left, coulombBilin3D_smul_right,
    ← coulombEnergy3D_def]
  ring

/-- Quadratic expansion of the 3D Coulomb energy of a sum on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombEnergy3D_add {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombEnergy3D (f + g) =
      coulombEnergy3D f + 2 * coulombBilin3D f g + coulombEnergy3D g := by
  rw [coulombEnergy3D_def, coulombBilin3D_add_left hf1 hf2 hg1 hg2 (hf1.add hg1) (hf2.add hg2),
    coulombBilin3D_add_right hf1 hf2 hf1 hf2 hg1 hg2,
    coulombBilin3D_add_right hg1 hg2 hf1 hf2 hg1 hg2,
    coulombBilin3D_comm hg1 hg2 hf1 hf2, ← coulombEnergy3D_def, ← coulombEnergy3D_def]
  ring

/-- Quadratic expansion of the 3D Coulomb energy of a difference on `L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem coulombEnergy3D_sub {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    coulombEnergy3D (f - g) =
      coulombEnergy3D f - 2 * coulombBilin3D f g + coulombEnergy3D g := by
  have hneg : coulombEnergy3D (-g) = coulombEnergy3D g := by
    simpa only [neg_one_smul, neg_one_sq, one_mul] using coulombEnergy3D_smul (-1) g
  rw [sub_eq_add_neg, coulombEnergy3D_add hf1 hf2 hg1.neg hg2.neg, coulombBilin3D_neg_right, hneg]
  ring

/-- Translation invariance of the 3D Coulomb bilinear form. -/
theorem coulombBilin3D_translate (f g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (h : EuclideanSpace ℝ (Fin 3)) :
    coulombBilin3D (fun x ↦ f (x + h)) (fun x ↦ g (x + h)) = coulombBilin3D f g := by
  simp only [coulombBilin3D]
  congr 1
  have hinner : ∀ x : R3, ∫ y : R3, (f (x + h) * g (y + h)) / ‖x - y‖ ∂volume =
      ∫ y : R3, (f (x + h) * g y) / ‖(x + h) - y‖ ∂volume := fun x ↦ by
    simp_rw [show ∀ y : R3, ‖x - y‖ = ‖(x + h) - (y + h)‖ from fun _ ↦ by
      rw [add_sub_add_right_eq_sub]]
    exact integral_add_right_eq_self (fun y : R3 ↦ (f (x + h) * g y) / ‖(x + h) - y‖) h
  simp_rw [hinner]
  exact integral_add_right_eq_self (fun x : R3 ↦ ∫ y : R3, (f x * g y) / ‖x - y‖ ∂volume) h

/-- Mass-preserving dilation scaling of the 3D Coulomb bilinear form: for `σ > 0`,
`coulombBilin3D (fun x ↦ σ ^ 3 * f (σ • x)) (fun x ↦ σ ^ 3 * g (σ • x)) = σ * coulombBilin3D f g`.
-/
theorem coulombBilin3D_dilate (f g : EuclideanSpace ℝ (Fin 3) → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    coulombBilin3D (fun x ↦ σ ^ 3 * f (σ • x)) (fun x ↦ σ ^ 3 * g (σ • x)) =
      σ * coulombBilin3D f g := by
  simp only [coulombBilin3D]
  have hinner : ∀ x : R3,
      ∫ y : R3, (σ ^ 3 * f (σ • x) * (σ ^ 3 * g (σ • y))) / ‖x - y‖ ∂volume =
        σ ^ 4 * ∫ v : R3, (f (σ • x) * g v) / ‖σ • x - v‖ ∂volume := fun x ↦ by
    have hrew : (fun y : R3 ↦ (σ ^ 3 * f (σ • x) * (σ ^ 3 * g (σ • y))) / ‖x - y‖) =
        fun y : R3 ↦ σ ^ 7 * ((f (σ • x) * g (σ • y)) / ‖σ • x - σ • y‖) := by
      funext y
      have hns : ‖σ • x - σ • y‖ = σ * ‖x - y‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hσ.le]
      rw [hns]; field_simp [hσ.ne']
    rw [hrew, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun v : R3 ↦ (f (σ • x) * g v) / ‖σ • x - v‖) σ (hR := hσ.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
    field_simp [hσ.ne']
  simp_rw [hinner]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun u : R3 ↦ ∫ v : R3, (f u * g v) / ‖u - v‖ ∂volume) σ (hR := hσ.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp [hσ.ne']

/-- Mass-preserving dilation scaling of the 3D Coulomb energy: for `σ > 0`,
`coulombEnergy3D (fun x ↦ σ ^ 3 * f (σ • x)) = σ * coulombEnergy3D f`. -/
theorem coulombEnergy3D_dilate (f : EuclideanSpace ℝ (Fin 3) → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    coulombEnergy3D (fun x ↦ σ ^ 3 * f (σ • x)) = σ * coulombEnergy3D f :=
  coulombBilin3D_dilate f f hσ

/-- Nonnegativity of `coulombBilin3D f g` when `f ≥ 0` and `g ≥ 0` almost everywhere. -/
theorem coulombBilin3D_nonneg_of_nonneg {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ᵐ x ∂volume, 0 ≤ f x) (hg : ∀ᵐ y ∂volume, 0 ≤ g y) :
    0 ≤ coulombBilin3D f g := by
  rw [coulombBilin3D_def]
  exact mul_nonneg (by norm_num) (integral_nonneg_of_ae (hf.mono fun _ hx ↦
    integral_nonneg_of_ae (hg.mono fun _ hy ↦ div_nonneg (mul_nonneg hx hy) (norm_nonneg _))))

/-- Monotonicity of `coulombBilin3D` on nonnegative functions dominated by `L¹ ∩ L²` envelopes. -/
theorem coulombBilin3D_mono {f₁ f₂ g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₁0 : ∀ᵐ x ∂volume, 0 ≤ f₁ x) (hf₁₂ : ∀ᵐ x ∂volume, f₁ x ≤ f₂ x)
    (hg₁0 : ∀ᵐ y ∂volume, 0 ≤ g₁ y) (hg₁₂ : ∀ᵐ y ∂volume, g₁ y ≤ g₂ y)
    (hf₂1 : Integrable f₂ volume) (hf₂2 : MemLp f₂ 2 volume)
    (hg₂1 : Integrable g₂ volume) (hg₂2 : MemLp g₂ 2 volume) :
    coulombBilin3D f₁ g₁ ≤ coulombBilin3D f₂ g₂ := by
  have hint2 := integrable_coulomb_prod hf₂1 hf₂2 hg₂1 hg₂2
  have hf₂0 : ∀ᵐ x ∂volume, 0 ≤ f₂ x := hf₁0.mp (hf₁₂.mono fun _ h12 h1 ↦ h1.trans h12)
  have hg₂0 : ∀ᵐ y ∂volume, 0 ≤ g₂ y := hg₁0.mp (hg₁₂.mono fun _ h12 h1 ↦ h1.trans h12)
  have hinner_le : ∀ᵐ x ∂volume,
      ∫ y : R3, (f₁ x * g₁ y) / ‖x - y‖ ∂volume ≤ ∫ y : R3, (f₂ x * g₂ y) / ‖x - y‖ ∂volume := by
    filter_upwards [hf₁0, hf₁₂, hint2.prod_right_ae] with x hx1 hx12 hxint2
    by_cases hxint1 : Integrable (fun y : R3 ↦ (f₁ x * g₁ y) / ‖x - y‖) volume
    · refine integral_mono_ae hxint1 hxint2 ?_
      filter_upwards [hg₁0, hg₁₂] with y hy1 hy12
      exact div_le_div_of_nonneg_right
        (mul_le_mul hx12 hy12 hy1 (hx1.trans hx12)) (norm_nonneg _)
    · rw [integral_undef hxint1]
      exact integral_nonneg_of_ae (hg₂0.mono fun _ hy2 ↦
        div_nonneg (mul_nonneg (hx1.trans hx12) hy2) (norm_nonneg _))
  rw [coulombBilin3D_def, coulombBilin3D_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases houter1 : Integrable (fun x : R3 ↦ ∫ y : R3, (f₁ x * g₁ y) / ‖x - y‖ ∂volume) volume
  · exact integral_mono_ae houter1 hint2.integral_prod_left hinner_le
  · rw [integral_undef houter1]
    exact integral_nonneg_of_ae (hf₂0.mono fun _ hx2 ↦
      integral_nonneg_of_ae (hg₂0.mono fun _ hy2 ↦ div_nonneg (mul_nonneg hx2 hy2) (norm_nonneg _)))

/-! ### Gaussian representation, positive semidefiniteness, and Cauchy–Schwarz -/

private lemma exp_gaussian_pair_eq (x y z : R3) (t : ℝ) :
    Real.exp (-2 * t * ‖z - x‖ ^ 2) * Real.exp (-2 * t * ‖z - y‖ ^ 2) =
      Real.exp (-t * ‖x - y‖ ^ 2) * Real.exp (-(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  have hpara : 2 * ‖z - x‖ ^ 2 + 2 * ‖z - y‖ ^ 2 =
      4 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2 := by
    simp only [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      mul_pow, norm_add_sq_real, inner_smul_right, inner_add_right]
    ring
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  calc
    -2 * t * ‖z - x‖ ^ 2 + -2 * t * ‖z - y‖ ^ 2
      = -t * (2 * ‖z - x‖ ^ 2 + 2 * ‖z - y‖ ^ 2) := by ring
    _ = -t * (4 * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 + ‖x - y‖ ^ 2) := by rw [hpara]
    _ = -t * ‖x - y‖ ^ 2 + -(4 * t) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by ring

private lemma integrable_exp_neg_mul_sq_norm_fin3 {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : R3 ↦ Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := R3) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine hc.norm.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_gaussian_pair_fin3 (x y : R3) {t : ℝ} (ht : 0 < t) :
    ∫ z : R3, Real.exp (-2 * t * ‖z - x‖ ^ 2) * Real.exp (-2 * t * ‖z - y‖ ^ 2) ∂volume =
      Real.exp (-t * ‖x - y‖ ^ 2) * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) := by
  simp_rw [exp_gaussian_pair_eq]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun z : R3 ↦ Real.exp (-(4 * t) * ‖z‖ ^ 2))
      ((1 / 2 : ℝ) • (x + y)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := R3) (by positivity : 0 < 4 * t),
    finrank_euclideanSpace_fin]
  norm_num

private lemma t_mul_pi_div_four_t_rpow {t : ℝ} (ht : 0 < t) :
    t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) = (Real.pi ^ (3 / 2 : ℝ) / 8) * t ^ (-1 / 2 : ℝ) := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have htpow : t / t ^ (3 / 2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; norm_num
  rw [Real.div_rpow Real.pi_pos.le (by positivity), Real.mul_rpow (by norm_num) ht.le, h4, ← htpow]
  ring

private lemma integral_Ioi_t_mul_gaussian_pair_fin3 {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) * Real.exp (-t * a ^ 2) =
      Real.pi ^ 2 / (8 * a) := by
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) * Real.exp (-t * a ^ 2))
      (fun t : ℝ ↦ (Real.pi ^ (3 / 2 : ℝ) / 8) *
        (t ^ (-1 / 2 : ℝ) * Real.exp (-a ^ 2 * t ^ (1 : ℝ)))) (Ioi 0) := fun t ht ↦ by
    dsimp only; rw [t_mul_pi_div_four_t_rpow ht, Real.rpow_one]; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -1 / 2) (b := a ^ 2)
      zero_lt_one (by norm_num) (sq_pos_of_pos ha)]
  have hga : Real.Gamma ((-1 / 2 + 1) / 1) = Real.pi ^ (1 / 2 : ℝ) := by
    norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have ha_pow : (a ^ 2) ^ (-((-1 / 2 : ℝ) + 1) / 1) = a⁻¹ := by
    rw [show -((-1 / 2 : ℝ) + 1) / 1 = -1 / 2 by norm_num,
      ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    norm_num [Real.rpow_neg_one]
  have hpi : Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi ^ 2 := by
    rw [← Real.rpow_add Real.pi_pos]; norm_num
  rw [hga, ha_pow]
  calc
    Real.pi ^ (3 / 2 : ℝ) / 8 * (a⁻¹ * (1 / 1) * Real.pi ^ (1 / 2 : ℝ))
      = (Real.pi ^ (3 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ)) / (8 * a) := by ring
    _ = Real.pi ^ 2 / (8 * a) := by rw [hpi]

private lemma lintegral_gaussian_kernel_fin3 {x y : R3} (hne : x ≠ y) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : R3,
        ENNReal.ofReal (t * (Real.exp (-2 * t * ‖z - x‖ ^ 2) *
          Real.exp (-2 * t * ‖z - y‖ ^ 2))) ∂volume ∂volume =
      ENNReal.ofReal (Real.pi ^ 2 / (8 * ‖x - y‖)) := by
  have ha : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hinner : Set.EqOn
      (fun t : ℝ ↦ ∫⁻ z : R3, ENNReal.ofReal (t * (Real.exp (-2 * t * ‖z - x‖ ^ 2) *
          Real.exp (-2 * t * ‖z - y‖ ^ 2))) ∂volume)
      (fun t : ℝ ↦ ENNReal.ofReal (t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) *
          Real.exp (-t * ‖x - y‖ ^ 2))) (Ioi 0) := fun t ht ↦ by
    dsimp only
    have hmem : 0 < t := ht
    have hint_z : Integrable (fun z : R3 ↦ t * (Real.exp (-2 * t * ‖z - x‖ ^ 2) *
        Real.exp (-2 * t * ‖z - y‖ ^ 2))) volume := by
      simp_rw [exp_gaussian_pair_eq, ← mul_assoc]
      exact ((integrable_exp_neg_mul_sq_norm_fin3 (by positivity : 0 < 4 * t)).comp_sub_right
        ((1 / 2 : ℝ) • (x + y))).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (Eventually.of_forall fun _ ↦ by positivity),
      integral_const_mul, integral_gaussian_pair_fin3 x y hmem]
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hint_t : IntegrableOn
      (fun t : ℝ ↦ t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) * Real.exp (-t * ‖x - y‖ ^ 2))
      (Ioi 0) volume := by
    have hbase := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -1 / 2)
      (b := ‖x - y‖ ^ 2) (by norm_num) zero_lt_one (sq_pos_of_pos ha)).const_mul
      (Real.pi ^ (3 / 2 : ℝ) / 8)
    refine IntegrableOn.congr_fun hbase (fun t ht ↦ ?_) measurableSet_Ioi
    rw [t_mul_pi_div_four_t_rpow ht, Real.rpow_one]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint_t
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by have : 0 < t := ht; positivity),
    integral_Ioi_t_mul_gaussian_pair_fin3 ha]

/-- **Gaussian representation of the 3D Coulomb kernel**: for all `x, y ∈ ℝ³` with `x ≠ y`,
`‖x - y‖⁻¹ = (8 / π²) * ∫ t in Ioi 0, t * ∫ z, exp (-2 * t * ‖z - x‖²) * exp (-2 * t * ‖z - y‖²)`.
-/
theorem inv_norm_sub_eq_integral_gaussian_fin3 {x y : EuclideanSpace ℝ (Fin 3)} (hne : x ≠ y) :
    ‖x - y‖⁻¹ =
      (8 / Real.pi ^ 2) * ∫ t in Ioi (0 : ℝ),
        t * ∫ z : EuclideanSpace ℝ (Fin 3),
          Real.exp (-2 * t * ‖z - x‖ ^ 2) * Real.exp (-2 * t * ‖z - y‖ ^ 2) ∂volume ∂volume := by
  have ha : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ t * ∫ z : R3, Real.exp (-2 * t * ‖z - x‖ ^ 2) *
        Real.exp (-2 * t * ‖z - y‖ ^ 2) ∂volume)
      (fun t : ℝ ↦ t * (Real.pi / (4 * t)) ^ (3 / 2 : ℝ) * Real.exp (-t * ‖x - y‖ ^ 2))
      (Ioi 0) := fun t ht ↦ by dsimp only; rw [integral_gaussian_pair_fin3 x y ht]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_t_mul_gaussian_pair_fin3 ha]
  field_simp [Real.pi_ne_zero, ha.ne']

private lemma integrable_gaussian_coulomb_kernel {f₀ : R3 → ℝ}
    (hf₀m : Measurable f₀) (hf₀1 : Integrable f₀ volume) (hf₀2 : MemLp f₀ 2 volume) :
    Integrable (fun q : (ℝ × R3) × (R3 × R3) ↦
      q.1.1 * (f₀ q.2.1 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.1‖ ^ 2)) *
        (f₀ q.2.2 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.2‖ ^ 2)))
      (((volume.restrict (Ioi (0 : ℝ))).prod volume).prod ((volume : Measure R3).prod volume)) := by
  let G : (ℝ × R3) × (R3 × R3) → ℝ := fun q ↦
    q.1.1 * (f₀ q.2.1 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.1‖ ^ 2)) *
      (f₀ q.2.2 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.2‖ ^ 2))
  have hGm : Measurable G := by
    have ht : Measurable fun q : (ℝ × R3) × (R3 × R3) ↦ q.1.1 := measurable_fst.comp measurable_fst
    have hz : Measurable fun q : (ℝ × R3) × (R3 × R3) ↦ q.1.2 := measurable_snd.comp measurable_fst
    have hx : Measurable fun q : (ℝ × R3) × (R3 × R3) ↦ q.2.1 := measurable_fst.comp measurable_snd
    have hy : Measurable fun q : (ℝ × R3) × (R3 × R3) ↦ q.2.2 := measurable_snd.comp measurable_snd
    exact (ht.mul ((hf₀m.comp hx).mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul ht).mul ((hz.sub hx).norm.pow_const 2))))).mul
      ((hf₀m.comp hy).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul ht).mul ((hz.sub hy).norm.pow_const 2))))
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hGm.eNorm.aemeasurable]
  have hinner : ∀ p : R3 × R3, p.1 ≠ p.2 →
      ∫⁻ tz : ℝ × R3, ‖G (tz, p)‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
        ENNReal.ofReal (Real.pi ^ 2 / 8) * ‖(f₀ p.1 * f₀ p.2) / ‖p.1 - p.2‖‖ₑ := fun p hne ↦ by
    have ha : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hm_tz : Measurable fun tz : ℝ × R3 ↦ ‖G (tz, p)‖ₑ :=
      hGm.eNorm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hm_tz.aemeasurable]
    have hcongr_t : Set.EqOn (fun t : ℝ ↦ ∫⁻ z : R3, ‖G ((t, z), p)‖ₑ ∂volume)
        (fun t : ℝ ↦ (‖f₀ p.1‖ₑ * ‖f₀ p.2‖ₑ) *
          ∫⁻ z : R3, ENNReal.ofReal (t * (Real.exp (-2 * t * ‖z - p.1‖ ^ 2) *
            Real.exp (-2 * t * ‖z - p.2‖ ^ 2))) ∂volume) (Ioi 0) := fun t ht ↦ by
      dsimp only; have ht0 : 0 < t := ht
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)]
      refine lintegral_congr fun z ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      congr 1
      simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos ht0, abs_of_pos (Real.exp_pos _)]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_t,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top),
      lintegral_gaussian_kernel_fin3 hne,
      ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha]; ring
  rw [lintegral_congr_ae (ae_prod_ne_fin3.mono hinner),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (integrable_coulomb_prod hf₀1 hf₀2 hf₀1 hf₀2).2

/-- **Positive semidefiniteness of the 3D Coulomb energy**: every `f ∈ L¹(ℝ³) ∩ L²(ℝ³)` satisfies
`0 ≤ coulombEnergy3D f`. -/
theorem coulombEnergy3D_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    0 ≤ coulombEnergy3D f := by
  let f₀ : R3 → ℝ := hf1.aestronglyMeasurable.mk f
  have hf₀m : Measurable f₀ := hf1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀ae : f =ᵐ[volume] f₀ := hf1.aestronglyMeasurable.ae_eq_mk
  have hf₀1 : Integrable f₀ volume := hf1.congr hf₀ae
  have hf₀2 : MemLp f₀ 2 volume := hf2.ae_eq hf₀ae
  rw [coulombEnergy3D_congr_ae hf₀ae]
  let μ₁ : Measure (ℝ × R3) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let G : (ℝ × R3) × (R3 × R3) → ℝ := fun q ↦
    q.1.1 * (f₀ q.2.1 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.1‖ ^ 2)) *
      (f₀ q.2.2 * Real.exp (-2 * q.1.1 * ‖q.1.2 - q.2.2‖ ^ 2))
  have hG_int : Integrable G (μ₁.prod (volume.prod volume)) :=
    integrable_gaussian_coulomb_kernel hf₀m hf₀1 hf₀2
  have hlhs : 0 ≤ ∫ tz : ℝ × R3, ∫ p : R3 × R3, G (tz, p) ∂(volume.prod volume) ∂μ₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with tz htz
    have hfac : (fun p : R3 × R3 ↦ G (tz, p)) =
        fun p : R3 × R3 ↦ tz.1 * ((f₀ p.1 * Real.exp (-2 * tz.1 * ‖tz.2 - p.1‖ ^ 2)) *
          (f₀ p.2 * Real.exp (-2 * tz.1 * ‖tz.2 - p.2‖ ^ 2))) := by
      funext p; dsimp only [G]; ring
    rw [hfac, integral_const_mul,
      integral_prod_mul
        (f := fun x : R3 ↦ f₀ x * Real.exp (-2 * tz.1 * ‖tz.2 - x‖ ^ 2))
        (g := fun y : R3 ↦ f₀ y * Real.exp (-2 * tz.1 * ‖tz.2 - y‖ ^ 2))]
    exact mul_nonneg htz.le (mul_self_nonneg _)
  have hrhs : ∫ p : R3 × R3, ∫ tz : ℝ × R3, G (tz, p) ∂μ₁ ∂(volume.prod volume) =
      (Real.pi ^ 2 / 4) * coulombEnergy3D f₀ := by
    have hinner_p : ∀ᵐ p : R3 × R3 ∂(volume.prod volume),
        ∫ tz : ℝ × R3, G (tz, p) ∂μ₁ = (Real.pi ^ 2 / 8) * ((f₀ p.1 * f₀ p.2) / ‖p.1 - p.2‖) := by
      filter_upwards [ae_prod_ne_fin3, hG_int.prod_left_ae] with p hne hpint
      rw [integral_prod _ hpint]
      have hcongr : Set.EqOn (fun t : ℝ ↦ ∫ z : R3, G ((t, z), p) ∂volume)
          (fun t : ℝ ↦ (f₀ p.1 * f₀ p.2) *
            (t * ∫ z : R3, Real.exp (-2 * t * ‖z - p.1‖ ^ 2) *
              Real.exp (-2 * t * ‖z - p.2‖ ^ 2) ∂volume)) (Ioi 0) := fun _ _ ↦ by
        dsimp only; rw [← integral_const_mul, ← integral_const_mul]
        congr 1; funext z; dsimp only [G]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
      have hval : ∫ t in Ioi (0 : ℝ), t * ∫ z : R3,
          Real.exp (-2 * t * ‖z - p.1‖ ^ 2) * Real.exp (-2 * t * ‖z - p.2‖ ^ 2) ∂volume ∂volume =
          (Real.pi ^ 2 / 8) * ‖p.1 - p.2‖⁻¹ := by
        have hmul := congrArg (Real.pi ^ 2 / 8 * ·) (inv_norm_sub_eq_integral_gaussian_fin3 hne)
        have hcoef : (Real.pi ^ 2 / 8) * (8 / Real.pi ^ 2) = 1 := by
          field_simp [pow_ne_zero 2 Real.pi_ne_zero]
        rw [← mul_assoc, hcoef, one_mul] at hmul
        exact hmul.symm
      rw [hval, div_eq_mul_inv]; ring
    rw [integral_congr_ae hinner_p, integral_const_mul, coulombEnergy3D_def,
      coulombBilin3D_eq_integral_prod hf₀1 hf₀2 hf₀1 hf₀2]
    ring
  rw [integral_integral_swap (f := fun tz p ↦ G (tz, p)) hG_int, hrhs] at hlhs
  exact nonneg_of_mul_nonneg_right hlhs (by positivity)

/-- **Cauchy–Schwarz inequality for the 3D Coulomb bilinear form** on `L¹(ℝ³) ∩ L²(ℝ³)`:
`|coulombBilin3D f g| ≤ √(coulombEnergy3D f) * √(coulombEnergy3D g)`. -/
theorem abs_coulombBilin3D_le_sqrt {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    |coulombBilin3D f g| ≤ √(coulombEnergy3D f) * √(coulombEnergy3D g) := by
  set a : ℝ := coulombEnergy3D f
  set b : ℝ := coulombBilin3D f g
  set c : ℝ := coulombEnergy3D g
  have ha : 0 ≤ a := coulombEnergy3D_nonneg hf1 hf2
  have hc : 0 ≤ c := coulombEnergy3D_nonneg hg1 hg2
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn := coulombEnergy3D_nonneg (hf1.add (hg1.smul t)) (hf2.add (hg2.const_smul t))
    rw [coulombEnergy3D_add hf1 hf2 (hg1.smul t) (hg2.const_smul t),
      coulombBilin3D_smul_right, coulombEnergy3D_smul] at hnn
    linarith
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := by
        by_contra hbne
        have h := hquad (-(a + 1) / (2 * b))
        rw [hc0, mul_zero, add_zero] at h
        have hsimp : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hbne]
        linarith
      rw [hb0, hc0]; norm_num
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hmul : 0 ≤ c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) :=
        mul_nonneg hc (hquad (-b / c))
      have hsimp : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
        field_simp [hcpos.ne']; ring
      linarith
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ### Benguria–Brezis–Lieb attraction control -/

private lemma lintegral_div_norm_le_of_l1_l2 {u : R3 → ℝ}
    (hu1 : Integrable u volume) (hu2 : MemLp u 2 volume) :
    ∫⁻ x : R3, ‖u x / ‖x‖‖ₑ ∂volume ≤
      ENNReal.ofReal (√(4 * Real.pi) * √(∫ x : R3, u x ^ 2 ∂volume) +
        ∫ x : R3, |u x| ∂volume) := by
  rw [← lintegral_add_compl _ measurableSet_ball (s := Metric.ball (0 : R3) 1)]
  have hball : ∫⁻ x in Metric.ball (0 : R3) 1, ‖u x / ‖x‖‖ₑ ∂volume ≤
      ENNReal.ofReal (√(4 * Real.pi) * √(∫ x : R3, u x ^ 2 ∂volume)) := by
    have hrew : ∫⁻ x in Metric.ball (0 : R3) 1, ‖u x / ‖x‖‖ₑ ∂volume =
        ∫⁻ x in Metric.ball (0 : R3) 1, ‖x‖ₑ⁻¹ * ‖u x‖ₑ ∂volume := by
      refine lintegral_congr_ae
        ((ae_restrict_of_ae ((volume : Measure R3).ae_ne 0)).mono fun x hx ↦ ?_)
      dsimp only; have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_of_pos hxpos,
        ENNReal.ofReal_div_of_pos hxpos, div_eq_mul_inv, mul_comm, ← Real.norm_eq_abs,
        ofReal_norm, ofReal_norm]
    rw [hrew]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1))
      (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1))
      continuous_eNorm.measurable.inv.aemeasurable hu1.aestronglyMeasurable.restrict.eNorm
    have hinv_sq : ∫⁻ x in Metric.ball (0 : R3) 1, (‖x‖ₑ⁻¹) ^ (2 : ℝ) ∂volume =
        ENNReal.ofReal (4 * Real.pi) := by
      have hval := integral_inv_norm_sq_ball_fin3 (R := 1) zero_le_one
      rw [mul_one] at hval
      rw [← hval, ofReal_integral_eq_lintegral_ofReal (integrableOn_inv_norm_sq_ball_fin3 1)
        (Eventually.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr_ae
        ((ae_restrict_of_ae ((volume : Measure R3).ae_ne 0)).mono fun x hx ↦ ?_)
      dsimp only
      rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)), ENNReal.inv_rpow,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num), Real.rpow_two]
    have hu_sq : ∫⁻ x in Metric.ball (0 : R3) 1, ‖u x‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal (∫ x : R3, u x ^ 2 ∂volume) :=
      (setLIntegral_le_lintegral _ _).trans_eq (lintegral_enorm_sq_eq_ofReal_integral_sq hu2)
    calc
      ∫⁻ x in Metric.ball (0 : R3) 1, ‖x‖ₑ⁻¹ * ‖u x‖ₑ ∂volume
        ≤ (∫⁻ x in Metric.ball (0 : R3) 1, (‖x‖ₑ⁻¹) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
            (∫⁻ x in Metric.ball (0 : R3) 1, ‖u x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := hcs
      _ ≤ ENNReal.ofReal (4 * Real.pi) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (∫ x : R3, u x ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
          rw [hinv_sq]; exact mul_le_mul_right (ENNReal.rpow_le_rpow hu_sq (by norm_num)) _
      _ = ENNReal.ofReal (√(4 * Real.pi) * √(∫ x : R3, u x ^ 2 ∂volume)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hcompl : ∫⁻ x in (Metric.ball (0 : R3) 1)ᶜ, ‖u x / ‖x‖‖ₑ ∂volume ≤
      ENNReal.ofReal (∫ x : R3, |u x| ∂volume) := by
    calc
      ∫⁻ x in (Metric.ball (0 : R3) 1)ᶜ, ‖u x / ‖x‖‖ₑ ∂volume
        ≤ ∫⁻ x in (Metric.ball (0 : R3) 1)ᶜ, ‖u x‖ₑ ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_ball.compl (Eventually.of_forall fun x hx ↦ ?_)
          have h1 : (1 : ℝ) ≤ ‖x‖ := by
            simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
            abs_of_pos (lt_of_lt_of_le zero_lt_one h1)]
          exact div_le_self (abs_nonneg _) h1
      _ ≤ ∫⁻ x : R3, ‖u x‖ₑ ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ x : R3, |u x| ∂volume) := lintegral_enorm_eq_ofReal_integral_abs hu1
  exact (add_le_add hball hcompl).trans_eq
    (ENNReal.ofReal_add (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)).symm

/-- Every `u ∈ L¹(ℝ³) ∩ L²(ℝ³)` has `x ↦ u x / ‖x‖` integrable on `ℝ³`. -/
theorem integrable_div_norm_of_l1_l2 {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu1 : Integrable u volume) (hu2 : MemLp u 2 volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x / ‖x‖) volume := by
  have hm : AEStronglyMeasurable (fun x : R3 ↦ u x / ‖x‖) volume := by
    simp_rw [div_eq_mul_inv]
    exact hu1.aestronglyMeasurable.mul continuous_norm.measurable.inv.aestronglyMeasurable
  exact ⟨hm, (lintegral_div_norm_le_of_l1_l2 hu1 hu2).trans_lt ENNReal.ofReal_lt_top⟩

/-- Quantitative `L¹ ∩ L²` bound for the nuclear attraction integral:
`∫ x, |u x| / ‖x‖ ≤ √(4 * π) * √(∫ x, u x ^ 2) + ∫ x, |u x|`. -/
theorem integral_abs_div_norm_le_of_l1_l2 {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu1 : Integrable u volume) (hu2 : MemLp u 2 volume) :
    ∫ x : EuclideanSpace ℝ (Fin 3), |u x| / ‖x‖ ∂volume ≤
      √(4 * Real.pi) * √(∫ x : EuclideanSpace ℝ (Fin 3), u x ^ 2 ∂volume) +
        ∫ x : EuclideanSpace ℝ (Fin 3), |u x| ∂volume := by
  have hint := integrable_div_norm_of_l1_l2 hu1 hu2
  have hBnn : 0 ≤ √(4 * Real.pi) * √(∫ x : R3, u x ^ 2 ∂volume) + ∫ x : R3, |u x| ∂volume :=
    add_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  refine (ENNReal.ofReal_le_ofReal_iff hBnn).mp ?_
  have hrew : (fun x : R3 ↦ |u x| / ‖x‖) = fun x : R3 ↦ ‖u x / ‖x‖‖ := by
    funext x; rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg x)]
  rw [hrew, ofReal_integral_eq_lintegral_ofReal hint.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  simpa only [ofReal_norm] using lintegral_div_norm_le_of_l1_l2 hu1 hu2

private lemma sobolev_hexp_fin3 :
    (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ R3 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [finrank_euclideanSpace_fin, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma ball_inv_norm_holder_sobolev_le (u : TauCeti.W1p (volume : Measure R3) ⊤ 2) :
    ∫⁻ x : R3, (Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x *
        ‖TauCeti.W1p.value u x‖ₑ ∂volume ≤
      ENNReal.ofReal
        ((∫ x in Metric.ball (0 : R3) 1, ‖x‖ ^ (-(6 / 5 : ℝ)) ∂volume) ^ (5 / 6 : ℝ) *
          (SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) (2 : ℝ≥0∞).toReal : ℝ) *
          ‖TauCeti.W1p.gradient u‖) := by
  have hK_int : IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-(6 / 5 : ℝ))) (Metric.ball 0 1) volume :=
    TauCeti.integrableOn_norm_rpow_ball (E := R3) (mu := volume)
      (by rw [finrank_euclideanSpace_fin]; norm_num)
  let K : ℝ := (∫ x in Metric.ball (0 : R3) 1, ‖x‖ ^ (-(6 / 5 : ℝ)) ∂volume) ^ (5 / 6 : ℝ)
  have hK_nn : 0 ≤ K := Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (norm_nonneg x) _) _
  let C_S : ℝ := SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) (2 : ℝ≥0∞).toReal
  let Su := TauCeti.W1p.sobolevEmbeddingTopL (E := R3) (mu := volume) (p := 2)
    (pstar := 6) (by norm_num) sobolev_hexp_fin3 u
  let fSu : R3 → ℝ := Su
  let fu : R3 → ℝ := TauCeti.W1p.value u
  have hres_top : (volume : Measure R3).restrict ((⊤ : TopologicalSpace.Opens R3) : Set R3) =
      volume := by simp
  have hS := TauCeti.W1p.norm_sobolevEmbeddingTopL_le (E := R3) (mu := volume) (p := 2)
    (pstar := 6) (by norm_num) sobolev_hexp_fin3 u
  have hS_ae : fSu =ᵐ[volume] fu := by
    have h : fSu =ᵐ[(volume : Measure R3).restrict ((⊤ : TopologicalSpace.Opens R3) : Set R3)]
        fu := TauCeti.W1p.coeFn_sobolevEmbeddingTopL (E := R3) (mu := volume)
          (p := 2) (pstar := 6) (by norm_num) sobolev_hexp_fin3 u
    rwa [hres_top] at h
  have hSu_ne_top : eLpNorm fSu 6 volume ≠ ⊤ := by
    have h : eLpNorm fSu 6 ((volume : Measure R3).restrict
        ((⊤ : TopologicalSpace.Opens R3) : Set R3)) ≠ ⊤ := Lp.eLpNorm_ne_top Su
    rwa [hres_top] at h
  have hu_L6 : (∫⁻ x : R3, ‖TauCeti.W1p.value u x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ) ≤
      ENNReal.ofReal (C_S * ‖TauCeti.W1p.gradient u‖) := by
    have heq : (∫⁻ x : R3, ‖TauCeti.W1p.value u x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ) =
        eLpNorm fSu 6 volume := by
      rw [eLpNorm_congr_ae hS_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (TauCeti.W1p.memLp_value u).aestronglyMeasurable]
      norm_num
    have hnorm : eLpNorm fSu 6 volume = ENNReal.ofReal ‖Su‖ := by
      have hlp : ‖Su‖ = (eLpNorm fSu 6 ((volume : Measure R3).restrict
          ((⊤ : TopologicalSpace.Opens R3) : Set R3))).toReal := Lp.norm_def Su
      have hdef : ‖Su‖ = (eLpNorm fSu 6 volume).toReal :=
        hlp.trans (congrArg (fun μ ↦ (eLpNorm fSu 6 μ).toReal) hres_top)
      rw [hdef, ENNReal.ofReal_toReal hSu_ne_top]
    rw [heq, hnorm]
    exact ENNReal.ofReal_le_ofReal hS
  have hK_L65 : (∫⁻ x : R3, ((Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x) ^
      (6 / 5 : ℝ) ∂volume) ^ (1 / (6 / 5) : ℝ) = ENNReal.ofReal K := by
    have hrew : (fun x : R3 ↦ ((Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x) ^
        (6 / 5 : ℝ)) = (Metric.ball (0 : R3) 1).indicator fun x ↦ (‖x‖ₑ⁻¹) ^ (6 / 5 : ℝ) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : R3) 1
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 6 / 5)]
    rw [hrew, lintegral_indicator measurableSet_ball]
    have hker_eq : ∫⁻ x in Metric.ball (0 : R3) 1, (‖x‖ₑ⁻¹) ^ (6 / 5 : ℝ) ∂volume =
        ENNReal.ofReal (∫ x in Metric.ball (0 : R3) 1, ‖x‖ ^ (-(6 / 5 : ℝ)) ∂volume) := by
      rw [ofReal_integral_eq_lintegral_ofReal hK_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) _)]
      refine lintegral_congr_ae
        ((ae_restrict_of_ae ((volume : Measure R3).ae_ne 0)).mono fun x hx ↦ ?_)
      dsimp only
      rw [Real.rpow_neg (norm_nonneg x),
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _),
        ENNReal.inv_rpow, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) (by norm_num)]
    rw [hker_eq, ENNReal.ofReal_rpow_of_nonneg
      (setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (norm_nonneg x) _)
      (by norm_num)]
    congr 2; norm_num
  have hw_m : Measurable ((Metric.ball (0 : R3) 1).indicator fun y ↦ ‖y‖ₑ⁻¹) :=
    continuous_eNorm.measurable.inv.indicator measurableSet_ball
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
    (Real.holderConjugate_iff.mpr (by norm_num : (1 : ℝ) < 6 / 5 ∧
      (6 / 5 : ℝ)⁻¹ + (6 : ℝ)⁻¹ = 1))
    hw_m.aemeasurable (TauCeti.W1p.memLp_value u).aestronglyMeasurable.eNorm
  calc
    ∫⁻ x : R3, (Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x *
        ‖TauCeti.W1p.value u x‖ₑ ∂volume
      ≤ (∫⁻ x : R3, ((Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x) ^
          (6 / 5 : ℝ) ∂volume) ^ (1 / (6 / 5) : ℝ) *
        (∫⁻ x : R3, ‖TauCeti.W1p.value u x‖ₑ ^ (6 : ℝ) ∂volume) ^ (1 / 6 : ℝ) := hcs
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C_S * ‖TauCeti.W1p.gradient u‖) := by
        rw [hK_L65]; exact mul_le_mul_right hu_L6 _
    _ = ENNReal.ofReal (K * C_S * ‖TauCeti.W1p.gradient u‖) := by
        rw [← ENNReal.ofReal_mul hK_nn, ← mul_assoc]

/-- **Benguria–Brezis–Lieb attraction control**: there exists a universal constant `C > 0` such
that for every `Z ≥ 0` and every `u ∈ W^{1,2}(ℝ³)` with `u ∈ L¹(ℝ³)`,
`∫ x, Z * u x / ‖x‖ ≤ C * Z ^ 2 + (1 / 4) * ∫ x, ‖∇u x‖ ^ 2 + (1 / 2) * coulombEnergy3D u`. -/
theorem exists_coulomb_attraction_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : ℝ), 0 ≤ Z →
      ∀ (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2),
        Integrable (TauCeti.W1p.value u : EuclideanSpace ℝ (Fin 3) → ℝ) volume →
        ∫ x : EuclideanSpace ℝ (Fin 3), Z * (TauCeti.W1p.value u x) / ‖x‖ ∂volume ≤
          C * Z ^ 2 +
            (1 / 4) * ∫ x : EuclideanSpace ℝ (Fin 3),
              ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume +
            (1 / 2) * coulombEnergy3D (TauCeti.W1p.value u) := by
  let g : ℝ → ℝ := (Set.Iic (1 : ℝ)).indicator fun _ ↦ 3 / (4 * Real.pi)
  let ψ : R3 → ℝ := fun y ↦ g ‖y‖
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  have hg_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ g r := fun r _ ↦
    Set.indicator_nonneg (fun _ _ ↦ by positivity) r
  have hψ_ind : ψ = (Metric.closedBall (0 : R3) 1).indicator fun _ ↦ 3 / (4 * Real.pi) := by
    funext y
    by_cases hy : ‖y‖ ≤ 1
    · rw [show ψ y = 3 / (4 * Real.pi) from Set.indicator_of_mem (mem_Iic.mpr hy) _,
        Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hy)]
    · rw [show ψ y = 0 from Set.indicator_of_notMem (by simpa [mem_Iic] using hy) _,
        Set.indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hy)]
  have hψ_supp : Function.support ψ ⊆ Metric.closedBall (0 : R3) 1 := by
    rw [hψ_ind]; exact Set.support_indicator_subset
  have hψ_int : Integrable ψ volume := by
    rw [hψ_ind]
    exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hψ_memLp : MemLp ψ 2 volume := by
    rw [hψ_ind]
    exact memLp_indicator_const 2 isClosed_closedBall.measurableSet.nullMeasurableSet
      (3 / (4 * Real.pi)) (Or.inr measure_closedBall_lt_top.ne)
  have hψ_mass : ∫ y : R3, g ‖y‖ ∂volume = 1 := by
    change ∫ y : R3, ψ y ∂volume = 1
    rw [hψ_ind, integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
      Measure.real_def, ((volume : Measure R3).addHaar_closedBall_ae_eq_ball 0 1).measure_eq,
      ← Measure.real_def, volume_ball_fin3 zero_le_one, one_pow, mul_one, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  let Φ : R3 → ℝ := fun x ↦ ∫ y : R3, ψ y / ‖x - y‖ ∂volume
  let V₁ : R3 → ℝ := fun x ↦ 1 / ‖x‖ - Φ x
  let C₁ : ℝ := (∫ x in Metric.ball (0 : R3) 1, ‖x‖ ^ (-(6 / 5 : ℝ)) ∂volume) ^ (5 / 6 : ℝ) *
    (SNormLESNormFDerivOfEqConst ℝ (volume : Measure R3) (2 : ℝ≥0∞).toReal : ℝ)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Real.rpow_nonneg
    (setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (norm_nonneg x) _) _)
    (NNReal.coe_nonneg _)
  have hDψ_nn : 0 ≤ coulombEnergy3D ψ := coulombEnergy3D_nonneg hψ_int hψ_memLp
  let C : ℝ := C₁ ^ 2 + 2 * coulombEnergy3D ψ + 1
  refine ⟨C, by positivity, fun Z hZ u hu1 ↦ ?_⟩
  have hu2 : MemLp (TauCeti.W1p.value u : R3 → ℝ) 2 volume := TauCeti.W1p.memLp_value u
  have hΦu_eq : ∀ x : R3, Φ x * TauCeti.W1p.value u x =
      ∫ y : R3, (TauCeti.W1p.value u x * ψ y) / ‖x - y‖ ∂volume := fun x ↦ by
    rw [show Φ x * TauCeti.W1p.value u x =
        TauCeti.W1p.value u x * ∫ y : R3, ψ y / ‖x - y‖ ∂volume by ring, ← integral_const_mul]
    congr 1; funext y; ring
  have hΦu_int : Integrable (fun x : R3 ↦ Φ x * TauCeti.W1p.value u x) volume := by
    simpa only [hΦu_eq] using (integrable_coulomb_prod hu1 hu2 hψ_int hψ_memLp).integral_prod_left
  have hV₁u_int : Integrable (fun x : R3 ↦ V₁ x * TauCeti.W1p.value u x) volume := by
    have hdiff : (fun x : R3 ↦ V₁ x * TauCeti.W1p.value u x) =
        fun x : R3 ↦ TauCeti.W1p.value u x / ‖x‖ - Φ x * TauCeti.W1p.value u x := by
      funext x; dsimp only [V₁]; ring
    rw [hdiff]; exact (integrable_div_norm_of_l1_l2 hu1 hu2).sub hΦu_int
  have hsplit : ∫ x : R3, Z * (TauCeti.W1p.value u x) / ‖x‖ ∂volume =
      Z * (∫ x : R3, V₁ x * TauCeti.W1p.value u x ∂volume) +
        Z * (∫ x : R3, Φ x * TauCeti.W1p.value u x ∂volume) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hV₁u_int.const_mul Z) (hΦu_int.const_mul Z)]
    congr 1; funext x; dsimp only [V₁]; ring
  have hlong_le : Z * (∫ x : R3, Φ x * TauCeti.W1p.value u x ∂volume) ≤
      2 * coulombEnergy3D ψ * Z ^ 2 + (1 / 2) * coulombEnergy3D (TauCeti.W1p.value u) := by
    have hlong_eq : ∫ x : R3, Φ x * TauCeti.W1p.value u x ∂volume =
        2 * coulombBilin3D (TauCeti.W1p.value u) ψ := by
      simp_rw [hΦu_eq]; rw [coulombBilin3D_def]; ring
    rw [hlong_eq]
    have hle : coulombBilin3D (TauCeti.W1p.value u) ψ ≤
        √(coulombEnergy3D (TauCeti.W1p.value u)) * √(coulombEnergy3D ψ) :=
      (le_abs_self _).trans (abs_coulombBilin3D_le_sqrt hu1 hu2 hψ_int hψ_memLp)
    have hDu_nn : 0 ≤ coulombEnergy3D (TauCeti.W1p.value u) := coulombEnergy3D_nonneg hu1 hu2
    nlinarith [sq_nonneg (2 * Z * √(coulombEnergy3D ψ) -
      √(coulombEnergy3D (TauCeti.W1p.value u))), Real.sq_sqrt hDψ_nn, Real.sq_sqrt hDu_nn]
  have hV₁_bound : ∀ᵐ x : R3 ∂volume, ‖V₁ x * TauCeti.W1p.value u x‖ₑ ≤
      (Metric.ball (0 : R3) 1).indicator (fun y ↦ ‖y‖ₑ⁻¹) x * ‖TauCeti.W1p.value u x‖ₑ := by
    filter_upwards [(volume : Measure R3).ae_ne 0] with x hx
    have hΦ_nn : 0 ≤ Φ x := integral_nonneg fun y ↦
      div_nonneg (hg_nonneg _ (norm_nonneg y)) (norm_nonneg _)
    by_cases hlt : ‖x‖ < 1
    · have hmem : x ∈ Metric.ball (0 : R3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have hΦ_le : Φ x ≤ 1 / ‖x‖ := by
        dsimp only [Φ, ψ]
        simpa only [hψ_mass] using integral_radial_div_norm_sub_le hg_meas hg_nonneg hψ_int hx
      rw [Set.indicator_of_mem hmem, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hx),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg x))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hΦ_le), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (by rw [one_div]; linarith) (norm_nonneg _)
    · push Not at hlt
      have hΦ_eq : Φ x = 1 / ‖x‖ := by
        dsimp only [Φ, ψ]
        simpa only [hψ_mass] using
          integral_radial_div_norm_sub_eq_of_support_subset_closedBall hg_meas hψ_supp hlt
      simp [V₁, hΦ_eq]
  have hshort_int : ∫ x : R3, V₁ x * TauCeti.W1p.value u x ∂volume ≤
      C₁ * ‖TauCeti.W1p.gradient u‖ := by
    have h1 : ∫ x : R3, V₁ x * TauCeti.W1p.value u x ∂volume ≤
        ∫ x : R3, ‖V₁ x * TauCeti.W1p.value u x‖ ∂volume :=
      (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _)
    refine h1.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁_nn (norm_nonneg _))).mp ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hV₁u_int.norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [ofReal_norm]
    exact (lintegral_mono_ae hV₁_bound).trans (ball_inv_norm_holder_sobolev_le u)
  have hgrad_sq : ∫ x : R3, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume =
      ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    simpa only [TopologicalSpace.Opens.coe_top, setIntegral_univ] using
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  have hshort_le : Z * (∫ x : R3, V₁ x * TauCeti.W1p.value u x ∂volume) ≤
      C₁ ^ 2 * Z ^ 2 + (1 / 4) * ∫ x : R3, ‖TauCeti.W1p.gradient u x‖ ^ 2 ∂volume := by
    rw [hgrad_sq]
    have hmul : Z * (∫ x : R3, V₁ x * TauCeti.W1p.value u x ∂volume) ≤
        Z * (C₁ * ‖TauCeti.W1p.gradient u‖) := mul_le_mul_of_nonneg_left hshort_int hZ
    nlinarith [sq_nonneg (C₁ * Z - (1 / 2) * ‖TauCeti.W1p.gradient u‖)]
  rw [hsplit]
  have hC_step : (C₁ ^ 2 + 2 * coulombEnergy3D ψ) * Z ^ 2 ≤ C * Z ^ 2 := by
    dsimp only [C]; nlinarith [sq_nonneg Z]
  linarith

/-! ### Fatou lower semicontinuity -/

private lemma lintegral_ofReal_coulomb_eq {f g : R3 → ℝ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) (hf0 : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) (hg0 : ∀ᵐ y ∂volume, 0 ≤ g y) :
    ∫⁻ p : R3 × R3, ENNReal.ofReal ((1 / 2 : ℝ) * ((f p.1 * g p.2) / ‖p.1 - p.2‖))
        ∂(volume.prod volume) =
      ENNReal.ofReal (coulombBilin3D f g) := by
  have hint := (integrable_coulomb_prod hf1 hf2 hg1 hg2).const_mul (1 / 2)
  have hnn : ∀ᵐ p : R3 × R3 ∂(volume.prod volume),
      0 ≤ (1 / 2 : ℝ) * ((f p.1 * g p.2) / ‖p.1 - p.2‖) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf0,
      Measure.quasiMeasurePreserving_snd.ae hg0] with _ hfx hgy
    exact mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hfx hgy) (norm_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    coulombBilin3D_eq_integral_prod hf1 hf2 hg1 hg2]

/-- **Fatou lower semicontinuity of the 3D Coulomb bilinear form (`ℝ≥0∞` form)**: for sequences of
a.e. nonnegative functions `f n, g n ∈ L¹(ℝ³) ∩ L²(ℝ³)` converging a.e. to
`f_lim, g_lim ∈ L¹(ℝ³) ∩ L²(ℝ³)`, `ENNReal.ofReal (coulombBilin3D f_lim g_lim)` is bounded above
by `Filter.liminf (fun n ↦ ENNReal.ofReal (coulombBilin3D (f n) (g n))) atTop`. -/
theorem ofReal_coulombBilin3D_le_liminf
    {f g : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {f_lim g_lim : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf1 : ∀ n, Integrable (f n) volume) (hf2 : ∀ n, MemLp (f n) 2 volume)
    (hf0 : ∀ n, ∀ᵐ x ∂volume, 0 ≤ f n x)
    (hg1 : ∀ n, Integrable (g n) volume) (hg2 : ∀ n, MemLp (g n) 2 volume)
    (hg0 : ∀ n, ∀ᵐ x ∂volume, 0 ≤ g n x)
    (hf_lim1 : Integrable f_lim volume) (hf_lim2 : MemLp f_lim 2 volume)
    (hg_lim1 : Integrable g_lim volume) (hg_lim2 : MemLp g_lim 2 volume)
    (hf_tendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ f n x) atTop (𝓝 (f_lim x)))
    (hg_tendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 (g_lim x))) :
    ENNReal.ofReal (coulombBilin3D f_lim g_lim) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (coulombBilin3D (f n) (g n))) atTop := by
  let K : ℕ → R3 × R3 → ℝ≥0∞ := fun n p ↦
    ENNReal.ofReal ((1 / 2 : ℝ) * ((f n p.1 * g n p.2) / ‖p.1 - p.2‖))
  let Klim : R3 × R3 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((1 / 2 : ℝ) * ((f_lim p.1 * g_lim p.2) / ‖p.1 - p.2‖))
  have hf_lim0 : ∀ᵐ x ∂volume, 0 ≤ f_lim x := by
    filter_upwards [ae_all_iff.mpr hf0, hf_tendsto] with _ hx0 hxt; exact ge_of_tendsto' hxt hx0
  have hg_lim0 : ∀ᵐ x ∂volume, 0 ≤ g_lim x := by
    filter_upwards [ae_all_iff.mpr hg0, hg_tendsto] with _ hx0 hxt; exact ge_of_tendsto' hxt hx0
  have hK_meas : ∀ n, AEMeasurable (K n) (volume.prod volume) := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((integrable_coulomb_prod (hf1 n) (hf2 n) (hg1 n) (hg2 n)).const_mul (1 / 2)).aemeasurable
  have hlim_ae : Klim =ᵐ[volume.prod volume] fun p ↦ Filter.liminf (fun n ↦ K n p) atTop := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf_tendsto,
      Measure.quasiMeasurePreserving_snd.ae hg_tendsto] with p hft hgt
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((hft.mul hgt).div_const ‖p.1 - p.2‖).const_mul (1 / 2 : ℝ))).liminf_eq.symm
  rw [← lintegral_ofReal_coulomb_eq hf_lim1 hf_lim2 hf_lim0 hg_lim1 hg_lim2 hg_lim0,
    lintegral_congr_ae hlim_ae]
  simpa only [K, fun n ↦
      lintegral_ofReal_coulomb_eq (hf1 n) (hf2 n) (hf0 n) (hg1 n) (hg2 n) (hg0 n)]
    using lintegral_liminf_le' hK_meas

/-- **Fatou lower semicontinuity of the 3D Coulomb energy (`ℝ≥0∞` form)**. -/
theorem ofReal_coulombEnergy3D_le_liminf
    {u : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu1 : ∀ n, Integrable (u n) volume) (hu2 : ∀ n, MemLp (u n) 2 volume)
    (hu0 : ∀ n, ∀ᵐ x ∂volume, 0 ≤ u n x)
    (hv1 : Integrable v volume) (hv2 : MemLp v 2 volume)
    (htendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x))) :
    ENNReal.ofReal (coulombEnergy3D v) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (coulombEnergy3D (u n))) atTop :=
  ofReal_coulombBilin3D_le_liminf hu1 hu2 hu0 hu1 hu2 hu0 hv1 hv2 hv1 hv2 htendsto htendsto

/-- **Fatou lower semicontinuity of the 3D Coulomb energy (`ℝ` form)**: for a sequence of a.e.
nonnegative functions `u n ∈ L¹(ℝ³) ∩ L²(ℝ³)` with uniformly bounded Coulomb energies converging
a.e. to `v ∈ L¹(ℝ³) ∩ L²(ℝ³)`, `coulombEnergy3D v ≤ liminf (fun n ↦ coulombEnergy3D (u n)) atTop`.
-/
theorem coulombEnergy3D_le_liminf
    {u : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu1 : ∀ n, Integrable (u n) volume) (hu2 : ∀ n, MemLp (u n) 2 volume)
    (hu0 : ∀ n, ∀ᵐ x ∂volume, 0 ≤ u n x)
    (hv1 : Integrable v volume) (hv2 : MemLp v 2 volume)
    (htendsto : ∀ᵐ x ∂volume, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hbdd : ∃ B : ℝ, ∀ n, coulombEnergy3D (u n) ≤ B) :
    coulombEnergy3D v ≤ Filter.liminf (fun n ↦ coulombEnergy3D (u n)) atTop := by
  obtain ⟨B, hB⟩ := hbdd
  have hle_enn : ∀ᶠ n in atTop,
      ENNReal.ofReal (coulombEnergy3D (u n)) ≤ ENNReal.ofReal B :=
    Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hB n)
  have hlim_le : Filter.liminf (fun n ↦ ENNReal.ofReal (coulombEnergy3D (u n))) atTop ≤
      ENNReal.ofReal B :=
    Filter.liminf_le_of_le ⟨0, by simp⟩ fun _ hy ↦ by
      obtain ⟨_, hn1, hn2⟩ := (hy.and hle_enn).exists; exact hn1.trans hn2
  have htoReal : Filter.liminf (fun n ↦ coulombEnergy3D (u n)) atTop =
      (Filter.liminf (fun n ↦ ENNReal.ofReal (coulombEnergy3D (u n))) atTop).toReal := by
    have hcongr : (fun n ↦ coulombEnergy3D (u n)) =
        fun n ↦ (ENNReal.ofReal (coulombEnergy3D (u n))).toReal :=
      funext fun n ↦ (ENNReal.toReal_ofReal (coulombEnergy3D_nonneg (hu1 n) (hu2 n))).symm
    rw [hcongr]
    exact ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hle_enn
  rw [htoReal, ← ENNReal.toReal_ofReal (coulombEnergy3D_nonneg hv1 hv2)]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlim_le)
    (ofReal_coulombEnergy3D_le_liminf hu1 hu2 hu0 hv1 hv2 htendsto)

/-! ### Non-vacuity witness -/

-- Non-vacuity witness: the uniform density `1_{B(0, 1)}` on the unit ball in `ℝ³` has strictly
-- positive 3D Coulomb energy.
example :
    0 < coulombEnergy3D
      (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (fun _ ↦ (1 : ℝ))) := by
  let χ : R3 → ℝ := (Metric.ball (0 : R3) 1).indicator fun _ ↦ (1 : ℝ)
  have hχ1 : Integrable χ volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hχ2 : MemLp χ 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  let h : R3 × R3 → ℝ :=
    (Metric.ball (0 : R3) 1 ×ˢ Metric.ball (0 : R3) 1).indicator fun _ ↦ (1 / 2 : ℝ)
  have hset_meas : MeasurableSet (Metric.ball (0 : R3) 1 ×ˢ Metric.ball (0 : R3) 1) :=
    measurableSet_ball.prod measurableSet_ball
  have hset_fin : ((volume : Measure R3).prod volume)
      (Metric.ball (0 : R3) 1 ×ˢ Metric.ball (0 : R3) 1) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  have hh_int : Integrable h (volume.prod volume) :=
    (integrableOn_const (hs := hset_fin)).integrable_indicator hset_meas
  have hh_le : ∀ᵐ p : R3 × R3 ∂(volume.prod volume),
      h p ≤ (χ p.1 * χ p.2) / ‖p.1 - p.2‖ :=
    ae_prod_ne_fin3.mono fun p hne ↦ by
      by_cases hp : p ∈ Metric.ball (0 : R3) 1 ×ˢ Metric.ball (0 : R3) 1
      · have hdist_le : ‖p.1 - p.2‖ ≤ 2 := by
          have h1 : ‖p.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
          have h2 : ‖p.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
          linarith [norm_sub_le p.1 p.2]
        simp only [h, χ, Set.indicator_of_mem hp, Set.indicator_of_mem hp.1,
          Set.indicator_of_mem hp.2, mul_one]
        exact one_div_le_one_div_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hdist_le
      · simp only [h, Set.indicator_of_notMem hp]
        exact div_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (norm_nonneg _)
  have hmono : ∫ p : R3 × R3, h p ∂(volume.prod volume) ≤
      ∫ p : R3 × R3, (χ p.1 * χ p.2) / ‖p.1 - p.2‖ ∂(volume.prod volume) :=
    integral_mono_ae hh_int (integrable_coulomb_prod hχ1 hχ2 hχ1 hχ2) hh_le
  have hh_pos : 0 < ∫ p : R3 × R3, h p ∂(volume.prod volume) := by
    rw [integral_indicator hset_meas, setIntegral_const, Measure.real_def, Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real_def, volume_ball_fin3 zero_le_one, smul_eq_mul]
    positivity
  change 0 < coulombEnergy3D χ
  rw [coulombEnergy3D_def, coulombBilin3D_eq_integral_prod hχ1 hχ2 hχ1 hχ2]
  linarith

end PaperLib.PotentialTheory
