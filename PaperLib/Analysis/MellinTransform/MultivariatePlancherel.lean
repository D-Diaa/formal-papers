module

public import PaperLib.Analysis.MellinTransform.WeightedSpace

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Multidimensional Mellin Transform, Fourier Bridge, and Mellin--Plancherel Isometry

This module develops the $n$-dimensional Mellin transform `MeasureTheory.mellinPi` and inverse
Mellin integral `MeasureTheory.mellinInvPi` on `MeasureTheory.mellinPosOrthant n`, their
$L^1$ convergence domain `MeasureTheory.MellinConvergentPi`, the logarithmic Fourier bridge to
`EuclideanSpace ℝ (Fin n)`, and the unitary multidimensional Mellin--Plancherel isometry
`MeasureTheory.mellinPlancherelPiₗᵢ`.

## Main declarations

- `MeasureTheory.mellinPi`, `MeasureTheory.mellinPi_def`, `MeasureTheory.MellinConvergentPi`,
  `MeasureTheory.mellinConvergentPi_def`, `MeasureTheory.mellinInvPi`,
  `MeasureTheory.mellinInvPi_def`
- `MeasureTheory.mellinConvergentPi_iff_re`, `MeasureTheory.MellinConvergentPi.re`,
  `MeasureTheory.MellinConvergentPi.of_re`, `MeasureTheory.mellinConvergentPi_add_mul_I_iff`,
  `MeasureTheory.MellinConvergentPi.add`, `MeasureTheory.MellinConvergentPi.sub`,
  `MeasureTheory.MellinConvergentPi.const_smul`, `MeasureTheory.mellinPi_add`,
  `MeasureTheory.mellinPi_sub`
- `MeasureTheory.memXWeightedLpPi_one_iff_mellinConvergentPi`,
  `MeasureTheory.mellinConvergentPi_iff_integrable_mellinLogPullbackPi`,
  `MeasureTheory.mellinConvergentPi_iff_integrable_euclideanSpace`,
  `MeasureTheory.mellinPi_eq_fourier_mellinLogPullbackPi`, `MeasureTheory.mellinInvPi_eq_fourierInv`
- `MeasureTheory.integrableOn_rpow_smul_inner_of_memLp_mellinMeasurePi`,
  `MeasureTheory.memLp_mellinPi_vertical_two_mellinVerticalPiMeasure`,
  `MeasureTheory.memLp_mellinPi_vertical_two`, `MeasureTheory.integrable_inner_mellinPi_vertical`,
  `MeasureTheory.mellinPlancherelPi_inner`, `MeasureTheory.mellinPlancherelPi_norm_sq`,
  `MeasureTheory.mellinPlancherelPi_norm_sq_eq_xWeightedNormPi`
- `MeasureTheory.mellinLogPullbackPiL2ₗᵢ`, `MeasureTheory.coeFn_mellinLogPullbackPiL2ₗᵢ`,
  `MeasureTheory.coeFn_mellinLogPullbackPiL2ₗᵢ_symm_posOrthant`,
  `MeasureTheory.coeFn_mellinLogPullbackPiL2ₗᵢ_symm`, `MeasureTheory.mellinLogPullbackPiL2ₗᵢ_toLp`
- `MeasureTheory.mellinVerticalScalePiL2ₗᵢ`,
  `MeasureTheory.coeFn_mellinVerticalScalePiL2ₗᵢ_mellinVerticalPiMeasure`,
  `MeasureTheory.coeFn_mellinVerticalScalePiL2ₗᵢ`,
  `MeasureTheory.coeFn_mellinVerticalScalePiL2ₗᵢ_symm`
- `MeasureTheory.mellinPlancherelPiₗᵢ`, `MeasureTheory.mellinPlancherelPiₗᵢ_def`,
  `MeasureTheory.norm_mellinPlancherelPiₗᵢ`, `MeasureTheory.inner_mellinPlancherelPiₗᵢ`,
  `MeasureTheory.coeFn_mellinPlancherelPiₗᵢ_toLp_mellinVerticalPiMeasure`,
  `MeasureTheory.coeFn_mellinPlancherelPiₗᵢ_toLp`,
  `MeasureTheory.coeFn_mellinPlancherelPiₗᵢ_symm_toLp`,
  `MeasureTheory.coeFn_mellinPlancherelPiₗᵢ_symm_toLp_mellinMeasurePi`,
  `MeasureTheory.eq_mellinPlancherelPi_of_ae_eq_mellinPi`,
  `MeasureTheory.eq_mellinPlancherelPiₗᵢ_of_ae_eq_mellinPi`,
  `MeasureTheory.existsUnique_mellinPlancherelPiₗᵢ`
- `MeasureTheory.mellinConvergentPi_indicator_Ioc_one_fin_two`,
  `MeasureTheory.memLp_two_mellinMeasurePi_indicator_Ioc_one_fin_two`,
  `MeasureTheory.memXWeightedLpPi_two_indicator_Ioc_one_fin_two`,
  `MeasureTheory.xWeightedNormPi_two_indicator_Ioc_one_fin_two`,
  `MeasureTheory.mellinPlancherelPi_norm_sq_indicator_Ioc_one_fin_two`,
  `MeasureTheory.not_memLp_two_mellinMeasurePi_const_one`,
  `MeasureTheory.not_memLp_two_mellinMeasurePi_const_one_fin_two`
-/

public section

open Filter Set Real Complex SchwartzMap WithLp
open scoped Topology FourierTransform ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### Multidimensional Mellin transform, convergence, and Fourier bridge -/

section TransformsAndBridge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multidimensional Mellin transform of `f : (Fin n → ℝ) → E` at complex parameter
`s : Fin n → ℂ`: `∫ x in mellinPosOrthant n, (∏ i, (x i : ℂ) ^ (s i - 1)) • f x`. -/
noncomputable def mellinPi (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) : E :=
  ∫ x in mellinPosOrthant n, (∏ i, (x i : ℂ) ^ (s i - 1)) • f x

/-- Definitional unfolding of `MeasureTheory.mellinPi`. -/
theorem mellinPi_def (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) :
    mellinPi f s = ∫ x in mellinPosOrthant n, (∏ i, (x i : ℂ) ^ (s i - 1)) • f x := by
  rfl

/-- Convergence predicate for the multidimensional Mellin transform of `f` at `s : Fin n → ℂ`. -/
def MellinConvergentPi (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) : Prop :=
  IntegrableOn (fun x ↦ (∏ i, (x i : ℂ) ^ (s i - 1)) • f x) (mellinPosOrthant n) volume

/-- Definitional unfolding of `MeasureTheory.MellinConvergentPi`. -/
theorem mellinConvergentPi_def (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) :
    MellinConvergentPi f s ↔
      IntegrableOn (fun x ↦ (∏ i, (x i : ℂ) ^ (s i - 1)) • f x) (mellinPosOrthant n) volume := by
  rfl

/-- Multidimensional inverse Mellin integral of `φ : (Fin n → ℂ) → E` along `Re s = c`. -/
noncomputable def mellinInvPi (c : Fin n → ℝ) (φ : (Fin n → ℂ) → E) (x : Fin n → ℝ) : E :=
  ((2 * Real.pi : ℂ)⁻¹ ^ n) •
    ∫ t : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
      φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)

/-- Definitional unfolding of `MeasureTheory.mellinInvPi`. -/
theorem mellinInvPi_def (c : Fin n → ℝ) (φ : (Fin n → ℂ) → E) (x : Fin n → ℝ) :
    mellinInvPi c φ x = ((2 * Real.pi : ℂ)⁻¹ ^ n) •
      ∫ t : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
        φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) := by
  rfl

/-- `mellinPi` of the zero function is `0`. -/
@[simp]
theorem mellinPi_zero (s : Fin n → ℂ) :
    mellinPi (0 : (Fin n → ℝ) → E) s = 0 := by
  simp [mellinPi_def]

/-- `mellinInvPi` of the zero function is `0`. -/
@[simp]
theorem mellinInvPi_zero (c : Fin n → ℝ) (x : Fin n → ℝ) :
    mellinInvPi c (0 : (Fin n → ℂ) → E) x = 0 := by
  simp [mellinInvPi_def]

/-- Homogeneity of `mellinPi` under scalar multiplication by a normed field. -/
theorem mellinPi_const_smul (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E] (a : 𝕜) :
    mellinPi (fun x ↦ a • f x) s = a • mellinPi f s := by
  simp only [mellinPi_def, smul_comm, integral_smul]

/-- `mellinPi` depends on `f` only up to almost-everywhere equality on `mellinPosOrthant n`. -/
theorem mellinPi_congr_ae {f g : (Fin n → ℝ) → E}
    (h : f =ᵐ[volume.restrict (mellinPosOrthant n)] g) (s : Fin n → ℂ) :
    mellinPi f s = mellinPi g s := by
  rw [mellinPi_def, mellinPi_def]
  refine integral_congr_ae (h.mono fun x hx ↦ ?_)
  dsimp only; rw [hx]

private lemma continuousOn_cpow_prod_posOrthant (s : Fin n → ℂ) :
    ContinuousOn (fun x : Fin n → ℝ ↦ ∏ i, (x i : ℂ) ^ (s i)) (mellinPosOrthant n) :=
  continuousOn_finsetProd Finset.univ fun i _ ↦
    (continuousOn_of_forall_continuousAt (s := Set.Ioi (0 : ℝ)) fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ht : 0 < t).ne')).comp
      (continuous_apply i).continuousOn fun _ hx ↦ mem_mellinPosOrthant.1 hx i

private lemma aestronglyMeasurable_of_mellinConvergentPi {f : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) :
    AEStronglyMeasurable f (volume.restrict (mellinPosOrthant n)) := by
  have hpow := (continuousOn_cpow_prod_posOrthant (fun i ↦ 1 - s i)).aestronglyMeasurable
    (μ := volume) (measurableSet_mellinPosOrthant n)
  refine (hpow.smul hf.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
  change (∏ i, (x i : ℂ) ^ (1 - s i)) • ((∏ i, (x i : ℂ) ^ (s i - 1)) • f x) = f x
  rw [smul_smul, ← Finset.prod_mul_distrib]
  have h1 : (∏ i : Fin n, (x i : ℂ) ^ (1 - s i) * (x i : ℂ) ^ (s i - 1)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (mem_mellinPosOrthant.1 hx i).ne'),
        sub_add_sub_cancel', sub_self, Complex.cpow_zero]
  rw [h1, one_smul]

private lemma mellinConvergentPi_iff_norm {f : (Fin n → ℝ) → E}
    (hfm : AEStronglyMeasurable f (volume.restrict (mellinPosOrthant n))) (s : Fin n → ℂ) :
    MellinConvergentPi f s ↔
      IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ ((s i).re - 1)) * ‖f x‖)
        (mellinPosOrthant n) volume := by
  have hm : AEStronglyMeasurable
      (fun x : Fin n → ℝ ↦ (∏ i, (x i : ℂ) ^ (s i - 1)) • f x)
      (volume.restrict (mellinPosOrthant n)) :=
    ((continuousOn_cpow_prod_posOrthant (fun i ↦ s i - 1)).aestronglyMeasurable
      (measurableSet_mellinPosOrthant n)).smul hfm
  rw [mellinConvergentPi_def, IntegrableOn, ← integrable_norm_iff hm, ← IntegrableOn]
  refine integrableOn_congr_fun (fun x hx ↦ ?_) (measurableSet_mellinPosOrthant n)
  rw [norm_smul, Complex.norm_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (mem_mellinPosOrthant.1 hx i), Complex.sub_re,
      Complex.one_re]

/-- Convergence of the multidimensional Mellin integral at `s : Fin n → ℂ` depends only on the
coordinatewise real parts `fun i ↦ (s i).re`. -/
theorem mellinConvergentPi_iff_re {f : (Fin n → ℝ) → E} {s : Fin n → ℂ} :
    MellinConvergentPi f s ↔ MellinConvergentPi f (fun i ↦ ((s i).re : ℂ)) := by
  constructor <;> intro h
  · have hfm := aestronglyMeasurable_of_mellinConvergentPi h
    rw [mellinConvergentPi_iff_norm hfm]
    simpa only [Complex.ofReal_re] using (mellinConvergentPi_iff_norm hfm s).1 h
  · have hfm := aestronglyMeasurable_of_mellinConvergentPi h
    rw [mellinConvergentPi_iff_norm hfm]
    simpa only [Complex.ofReal_re] using
      (mellinConvergentPi_iff_norm hfm (fun i ↦ ((s i).re : ℂ))).1 h

/-- Projection from `MellinConvergentPi f s` to `fun i ↦ ((s i).re : ℂ)`. -/
theorem MellinConvergentPi.re {f : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) :
    MellinConvergentPi f (fun i ↦ ((s i).re : ℂ)) :=
  mellinConvergentPi_iff_re.1 hf

/-- Lift `MellinConvergentPi` from `fun i ↦ ((s i).re : ℂ)` to `s`. -/
theorem MellinConvergentPi.of_re {f : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f (fun i ↦ ((s i).re : ℂ))) :
    MellinConvergentPi f s :=
  mellinConvergentPi_iff_re.2 hf

/-- Vertical shift invariance of `MellinConvergentPi`. -/
@[simp]
theorem mellinConvergentPi_add_mul_I_iff {f : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (t : Fin n → ℝ) :
    MellinConvergentPi f (fun i ↦ s i + (t i : ℂ) * I) ↔ MellinConvergentPi f s := by
  rw [mellinConvergentPi_iff_re, mellinConvergentPi_iff_re (s := s)]; simp

/-- Additivity of `MellinConvergentPi`. -/
theorem MellinConvergentPi.add {f g : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) (hg : MellinConvergentPi g s) :
    MellinConvergentPi (f + g) s :=
  (Integrable.add hf hg).congr (.of_forall fun _ ↦ (smul_add _ _ _).symm)

/-- Subtraction preserves `MellinConvergentPi`. -/
theorem MellinConvergentPi.sub {f g : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) (hg : MellinConvergentPi g s) :
    MellinConvergentPi (f - g) s :=
  (Integrable.sub hf hg).congr (.of_forall fun _ ↦ (smul_sub _ _ _).symm)

/-- Scalar multiplication preserves `MellinConvergentPi`. -/
theorem MellinConvergentPi.const_smul {f : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] [SMulCommClass ℂ 𝕜 E] (a : 𝕜) :
    MellinConvergentPi (fun x ↦ a • f x) s :=
  (Integrable.smul a hf).congr (.of_forall fun _ ↦ (smul_comm _ _ _).symm)

/-- Additivity of `MeasureTheory.mellinPi` on convergent functions. -/
theorem mellinPi_add {f g : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) (hg : MellinConvergentPi g s) :
    mellinPi (f + g) s = mellinPi f s + mellinPi g s := by
  simpa only [mellinPi_def, Pi.add_apply, smul_add] using integral_add hf hg

/-- Subtraction identity for `MeasureTheory.mellinPi` on convergent functions. -/
theorem mellinPi_sub {f g : (Fin n → ℝ) → E} {s : Fin n → ℂ}
    (hf : MellinConvergentPi f s) (hg : MellinConvergentPi g s) :
    mellinPi (f - g) s = mellinPi f s - mellinPi g s := by
  simpa only [mellinPi_def, Pi.sub_apply, smul_sub] using integral_sub hf hg

/-- Equivalence between `MemXWeightedLpPi c 1 f` and `MellinConvergentPi f (fun i ↦ (c i : ℂ))`.
-/
theorem memXWeightedLpPi_one_iff_mellinConvergentPi {c : Fin n → ℝ} {f : (Fin n → ℝ) → E} :
    MemXWeightedLpPi c 1 f ↔ MellinConvergentPi f (fun i ↦ (c i : ℂ)) := by
  rw [memXWeightedLpPi_one_iff, mellinConvergentPi_def]
  refine integrableOn_congr_fun (fun x hx ↦ ?_) (measurableSet_mellinPosOrthant n)
  rw [← Complex.coe_smul (∏ i : Fin n, x i ^ (c i - 1)), Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [show ((c i : ℂ) - 1) = ((c i - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (le_of_lt (mem_mellinPosOrthant.1 hx i))]

private lemma inv_smul_cpow_prod_smul {x : Fin n → ℝ}
    (hx : x ∈ mellinPosOrthant n) (s : Fin n → ℂ) (v : E) :
    (∏ i, (x i)⁻¹) • ((∏ i, (x i : ℂ) ^ (s i)) • v) =
      (∏ i, (x i : ℂ) ^ (s i - 1)) • v := by
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hxi : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_mellinPosOrthant.1 hx i).ne'
  rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxi, add_comm,
    ← sub_eq_add_neg]

private lemma expNegPi_cpow_prod (s : Fin n → ℂ) (u : Fin n → ℝ) (v : E) :
    (∏ i, (Real.exp (-u i) : ℂ) ^ (s i)) • v =
      Complex.exp (-∑ i, s i * (u i : ℂ)) • v := by
  congr 1
  have hterm : ∀ i : Fin n, (Real.exp (-u i) : ℂ) ^ (s i) = Complex.exp (-(s i * (u i : ℂ))) :=
    fun i ↦ by
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg)]
      congr 1; push_cast; ring
  simp_rw [hterm, ← Complex.exp_sum, Finset.sum_neg_distrib]

private lemma expNegPi_real_cpow_prod (c : Fin n → ℝ) (f : (Fin n → ℝ) → E) (u : Fin n → ℝ) :
    (∏ i, (Real.exp (-u i) : ℂ) ^ (c i : ℂ)) • f (fun i ↦ Real.exp (-u i)) =
      mellinLogPullbackPi c f u := by
  rw [expNegPi_cpow_prod, mellinLogPullbackPi_apply]
  have hsum : (-∑ i : Fin n, (c i : ℂ) * (u i : ℂ)) = ((-∑ i : Fin n, c i * u i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hsum, ← Complex.ofReal_exp, Complex.coe_smul]

private lemma measurable_mellinZeroWeightPi (n : ℕ) :
    Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i, x i ^ (2 * (0 : ℝ) - 1))) :=
  (Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).pow_const _).ennreal_ofReal

/-- `MellinConvergentPi f s` is equivalent to Lebesgue integrability of
`mellinLogPullbackPi (fun i ↦ (s i).re) f` on `Fin n → ℝ`. -/
theorem mellinConvergentPi_iff_integrable_mellinLogPullbackPi {f : (Fin n → ℝ) → E}
    {s : Fin n → ℂ} :
    MellinConvergentPi f s ↔
      Integrable (mellinLogPullbackPi (fun i ↦ (s i).re) f) (volume : Measure (Fin n → ℝ)) := by
  rw [mellinConvergentPi_iff_re, mellinConvergentPi_def]
  have hw_fin : ∀ᵐ x ∂volume.restrict (mellinPosOrthant n),
      ENNReal.ofReal (∏ i, x i ^ (2 * (0 : ℝ) - 1)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  let h : (Fin n → ℝ) → E := fun x ↦ (∏ i, (x i : ℂ) ^ ((s i).re : ℂ)) • f x
  have h0 : Integrable h (mellinMeasurePi 0) ↔
      IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, (x i : ℂ) ^ (((s i).re : ℂ) - 1)) • f x)
        (mellinPosOrthant n) volume := by
    rw [mellinMeasurePi_eq_withDensity]
    simp only [Pi.zero_apply]
    rw [integrable_withDensity_iff_integrable_smul' (measurable_mellinZeroWeightPi n) hw_fin,
      IntegrableOn]
    refine integrable_congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
    have hnn : 0 ≤ ∏ i : Fin n, x i ^ (2 * (0 : ℝ) - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _
    rw [ENNReal.toReal_ofReal hnn]
    simp_rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one]
    exact inv_smul_cpow_prod_smul hx (fun i ↦ ((s i).re : ℂ)) (f x)
  rw [← h0, ← (measurePreserving_exp_neg_mellinMeasurePi_zero n).integrable_comp_emb
    (measurableEmbedding_exp_neg_mellinMeasurePi_zero n)]
  exact integrable_congr (.of_forall fun u ↦ expNegPi_real_cpow_prod (fun i ↦ (s i).re) f u)

/-- `MellinConvergentPi f s` is equivalent to Lebesgue integrability on `EuclideanSpace ℝ (Fin n)`
of `mellinLogPullbackPi (fun i ↦ (s i).re) f ∘ WithLp.ofLp`. -/
theorem mellinConvergentPi_iff_integrable_euclideanSpace {f : (Fin n → ℝ) → E} {s : Fin n → ℂ} :
    MellinConvergentPi f s ↔
      Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        mellinLogPullbackPi (fun i ↦ (s i).re) f (WithLp.ofLp u))
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rw [mellinConvergentPi_iff_integrable_mellinLogPullbackPi]
  exact ((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).measurableEmbedding).symm

/-- **Multidimensional Fourier bridge**: `mellinPi f s` equals the Euclidean Fourier transform of
`mellinLogPullbackPi (fun i ↦ (s i).re) f ∘ WithLp.ofLp` at
`WithLp.toLp 2 (fun i ↦ (s i).im / (2 * π))`. -/
theorem mellinPi_eq_fourier_mellinLogPullbackPi (f : (Fin n → ℝ) → E) (s : Fin n → ℂ) :
    mellinPi f s =
      𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦
          mellinLogPullbackPi (fun i ↦ (s i).re) f (WithLp.ofLp u))
        (WithLp.toLp 2 fun i ↦ (s i).im / (2 * Real.pi)) := by
  have h0 : mellinPi f s = ∫ x : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (s i)) • f x ∂mellinMeasurePi 0 := by
    rw [mellinMeasurePi_eq_withDensity]
    simp only [Pi.zero_apply]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_mellinZeroWeightPi n)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), mellinPi_def]
    refine setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ ?_
    have hnn : 0 ≤ ∏ i : Fin n, x i ^ (2 * (0 : ℝ) - 1) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (le_of_lt (mem_mellinPosOrthant.1 hx i)) _
    rw [ENNReal.toReal_ofReal hnn]
    simp_rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one]
    exact (inv_smul_cpow_prod_smul hx s (f x)).symm
  rw [h0, ← (measurePreserving_exp_neg_mellinMeasurePi_zero n).integral_comp
    (measurableEmbedding_exp_neg_mellinMeasurePi_zero n)
    (fun x : Fin n → ℝ ↦ (∏ i, (x i : ℂ) ^ s i) • f x),
    ← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).measurableEmbedding _,
    Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [expNegPi_cpow_prod, mellinLogPullbackPi_apply]
  have hsum : -∑ i : Fin n, s i * (WithLp.ofLp u i : ℂ) =
      ↑(-2 * Real.pi * ⟪u, WithLp.toLp 2 fun i ↦ (s i).im / (2 * Real.pi)⟫_ℝ) * I +
        ((-∑ i : Fin n, (s i).re * WithLp.ofLp u i : ℝ) : ℂ) := by
    have hinner : ⟪u, WithLp.toLp 2 fun i ↦ (s i).im / (2 * Real.pi)⟫_ℝ =
        ∑ i : Fin n, (s i).im / (2 * Real.pi) * WithLp.ofLp u i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    rw [hinner]
    have hmul : -2 * Real.pi * ∑ i : Fin n, (s i).im / (2 * Real.pi) * WithLp.ofLp u i =
        -∑ i : Fin n, (s i).im * WithLp.ofLp u i := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2π : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [h2π]
    rw [hmul]
    have hreim : ∀ i : Fin n, s i = ((s i).re : ℂ) + ((s i).im : ℂ) * I := fun i ↦
      (Complex.re_add_im (s i)).symm
    have hsplit : (-∑ i : Fin n, s i * (WithLp.ofLp u i : ℂ)) =
        (↑(-∑ i : Fin n, (s i).im * WithLp.ofLp u i) : ℂ) * I +
          ((-∑ i : Fin n, (s i).re * WithLp.ofLp u i : ℝ) : ℂ) := by
      conv_lhs =>
        arg 1; arg 2; ext i
        rw [hreim i, add_mul, mul_right_comm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      push_cast
      ring
    exact hsplit
  rw [hsum, Complex.exp_add, mul_smul, ← Complex.ofReal_exp, Complex.coe_smul]

/-- On `mellinPosOrthant n`, `mellinInvPi c φ x` agrees with the inverse Fourier transform on
`EuclideanSpace ℝ (Fin n)` evaluated at `WithLp.toLp 2 (fun i ↦ -Real.log (x i))`. -/
theorem mellinInvPi_eq_fourierInv (c : Fin n → ℝ) (φ : (Fin n → ℂ) → E)
    {x : Fin n → ℝ} (hx : x ∈ mellinPosOrthant n) :
    mellinInvPi c φ x =
      (∏ i, x i ^ (-c i)) •
        𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) ↦
            φ (fun i ↦ (c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I))
          (WithLp.toLp 2 fun i ↦ -Real.log (x i)) := by
  have hint_eq :
      ((2 * Real.pi : ℂ)⁻¹ ^ n) •
          ∫ t : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
            φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I))) •
            φ (fun i ↦ (c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I) := by
    have hm : ((2 * Real.pi : ℂ)⁻¹ ^ n) •
          ∫ t : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
            φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) =
        ∫ t : Fin n → ℝ, (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
            φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) ∂mellinVerticalPiMeasure n := by
      rw [mellinVerticalPiMeasure_eq_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n),
        ← Complex.coe_smul]
      push_cast; rfl
    rw [hm, ← (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n).integral_comp
      (measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure n)
      (fun t : Fin n → ℝ ↦ (∏ i, (x i : ℂ) ^ (-((c i : ℂ) + (t i : ℂ) * I))) •
        φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I))]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mellinInvPi_def, hint_eq, Real.fourierInv_eq', ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← Complex.coe_smul (∏ i : Fin n, x i ^ (-c i)), smul_smul]
  congr 1
  have hinner : 2 * Real.pi * ⟪ξ, WithLp.toLp 2 fun i ↦ -Real.log (x i)⟫_ℝ =
      ∑ i : Fin n, -(2 * Real.pi * ξ i) * Real.log (x i) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hinner]; push_cast; rw [Finset.sum_mul, Complex.exp_sum]
  have hpow : ∀ i : Fin n, (x i : ℂ) ^ (-((c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I)) =
      ((x i ^ (-c i) : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * (ξ i : ℂ)) * (Real.log (x i) : ℂ) * I) := fun i ↦ by
    have hxi : 0 < x i := mem_mellinPosOrthant.1 hx i
    have hxic : (x i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxi.ne'
    rw [neg_add, Complex.cpow_add _ _ hxic,
      show (-(c i : ℂ)) = ((-c i : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hxi.le, Complex.cpow_def_of_ne_zero hxic,
      ← Complex.ofReal_log hxi.le]
    congr 2; ring
  simp_rw [hpow, Finset.prod_mul_distrib]

end TransformsAndBridge

/-! ### Multidimensional Mellin--Plancherel identities on $L^1 \cap L^2$ -/

section PlancherelL1L2

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma mellinPi_vertical_eq_fourier_pullback (f : (Fin n → ℝ) → E) (c t : Fin n → ℝ) :
    mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) =
      𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u))
        (WithLp.toLp 2 fun i ↦ t i / (2 * Real.pi)) := by
  rw [mellinPi_eq_fourier_mellinLogPullbackPi]; simp

/-- Cauchy--Schwarz in `Lp E 2 (mellinMeasurePi c)`: if `f` and `g` lie in
`MemLp · 2 (mellinMeasurePi c)`, then `x ↦ (∏ i, x i ^ (2 * c i - 1)) • ⟪f x, g x⟫_ℂ` is
integrable on `mellinPosOrthant n`. -/
theorem integrableOn_rpow_smul_inner_of_memLp_mellinMeasurePi {c : Fin n → ℝ}
    {f g : (Fin n → ℝ) → E} (hf : MemLp f 2 (mellinMeasurePi c))
    (hg : MemLp g 2 (mellinMeasurePi c)) :
    IntegrableOn (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (2 * c i - 1)) • ⟪f x, g x⟫_ℂ)
      (mellinPosOrthant n) volume := by
  refine ((memLp_two_mellinMeasurePi_iff_rpow_smul.1 hf).integrable_inner (𝕜 := ℂ)
    (memLp_two_mellinMeasurePi_iff_rpow_smul.1 hg)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
  rw [← Complex.coe_smul (∏ i : Fin n, x i ^ (c i - 1 / 2)) (f x),
    ← Complex.coe_smul (∏ i : Fin n, x i ^ (c i - 1 / 2)) (g x),
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Finset.prod_mul_distrib, Complex.real_smul]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_add (mem_mellinPosOrthant.1 hx i), show c i - 1 / 2 + (c i - 1 / 2) =
    2 * c i - 1 by ring]

variable [CompleteSpace E]

/-- If `f` is Mellin convergent at `fun i ↦ (c i : ℂ)` and belongs to
`MemLp · 2 (mellinMeasurePi c)`, then its vertical restriction
`t ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)` belongs to
`MemLp · 2 (mellinVerticalPiMeasure n)`. -/
theorem memLp_mellinPi_vertical_two_mellinVerticalPiMeasure {c : Fin n → ℝ}
    {f : (Fin n → ℝ) → E} (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ)))
    (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    MemLp (fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2
      (mellinVerticalPiMeasure n) := by
  have hL1 : Integrable
      (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) := by
    simpa only [Complex.ofReal_re] using mellinConvergentPi_iff_integrable_euclideanSpace.1 hf₁
  have hL2 := memLp_two_mellinMeasurePi_iff_euclideanSpace.1 hf₂
  have hfour := (hL1.memLp_fourier_two hL2).comp_measurePreserving
    (measurePreserving_div_two_pi_mellinVerticalPiMeasure n)
  exact hfour.ae_eq (.of_forall fun t ↦ (mellinPi_vertical_eq_fourier_pullback f c t).symm)

/-- If `f` is Mellin convergent at `fun i ↦ (c i : ℂ)` and belongs to
`MemLp · 2 (mellinMeasurePi c)`, then its vertical restriction
`t ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)` is square-integrable on `Fin n → ℝ`. -/
theorem memLp_mellinPi_vertical_two {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    MemLp (fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2 volume :=
  memLp_two_mellinVerticalPiMeasure_iff.1
    (memLp_mellinPi_vertical_two_mellinVerticalPiMeasure hf₁ hf₂)

/-- For `f` and `g` in $L^1 \cap L^2$ at real abscissa `c`, the vertical inner-product pairing
`t ↦ ⟪mellinPi f (c + i t), mellinPi g (c + i t)⟫_ℂ` is Lebesgue integrable on `Fin n → ℝ`. -/
theorem integrable_inner_mellinPi_vertical {c : Fin n → ℝ} {f g : (Fin n → ℝ) → E}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c))
    (hg₁ : MellinConvergentPi g (fun i ↦ (c i : ℂ))) (hg₂ : MemLp g 2 (mellinMeasurePi c)) :
    Integrable
      (fun t : Fin n → ℝ ↦
        ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
          mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ)
      volume :=
  (memLp_mellinPi_vertical_two hf₁ hf₂).integrable_inner (𝕜 := ℂ)
    (memLp_mellinPi_vertical_two hg₁ hg₂)

private lemma exp_neg_two_sum_eq_prod_rpow {n : ℕ} (c u : Fin n → ℝ) :
    Real.exp (-(∑ i, c i * u i + ∑ i, c i * u i)) = ∏ i : Fin n, Real.exp (-u i) ^ (2 * c i) := by
  have hterm : ∀ i : Fin n, Real.exp (-u i) ^ (2 * c i) = Real.exp (-(2 * c i * u i)) :=
    fun i ↦ by rw [Real.rpow_def_of_pos (Real.exp_pos (-u i)), Real.log_exp]; ring_nf
  simp_rw [hterm, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 1
  rw [← two_mul (∑ i : Fin n, c i * u i), Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Polarized multidimensional Mellin--Plancherel identity on $L^1 \cap L^2$**. -/
theorem mellinPlancherelPi_inner {c : Fin n → ℝ} {f g : (Fin n → ℝ) → E}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c))
    (hg₁ : MellinConvergentPi g (fun i ↦ (c i : ℂ))) (hg₂ : MemLp g 2 (mellinMeasurePi c)) :
    ((2 * Real.pi : ℂ)⁻¹ ^ n *
        ∫ t : Fin n → ℝ,
          ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
            mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ) =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) • ⟪f x, g x⟫_ℂ := by
  let Lf : EuclideanSpace ℝ (Fin n) → E := fun u ↦ mellinLogPullbackPi c f (WithLp.ofLp u)
  let Lg : EuclideanSpace ℝ (Fin n) → E := fun u ↦ mellinLogPullbackPi c g (WithLp.ofLp u)
  have hLf₁ : Integrable Lf := by
    simpa only [Complex.ofReal_re] using mellinConvergentPi_iff_integrable_euclideanSpace.1 hf₁
  have hLf₂ : MemLp Lf 2 := memLp_two_mellinMeasurePi_iff_euclideanSpace.1 hf₂
  have hLg₁ : Integrable Lg := by
    simpa only [Complex.ofReal_re] using mellinConvergentPi_iff_integrable_euclideanSpace.1 hg₁
  have hLg₂ : MemLp Lg 2 := memLp_two_mellinMeasurePi_iff_euclideanSpace.1 hg₂
  have hfour : (∫ ξ : EuclideanSpace ℝ (Fin n), ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ) =
      ∫ u : EuclideanSpace ℝ (Fin n), ⟪Lf u, Lg u⟫_ℂ := by
    have h1 : ⟪𝓕 (hLf₂.toLp Lf), 𝓕 (hLg₂.toLp Lg)⟫_ℂ =
        ∫ ξ : EuclideanSpace ℝ (Fin n), ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hLf₁.coeFn_fourier_toLp hLf₂, hLg₁.coeFn_fourier_toLp hLg₂] with ξ h₁ h₂
      rw [h₁, h₂]
    have h2 : ⟪hLf₂.toLp Lf, hLg₂.toLp Lg⟫_ℂ =
        ∫ u : EuclideanSpace ℝ (Fin n), ⟪Lf u, Lg u⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hLf₂.coeFn_toLp, hLg₂.coeFn_toLp] with u h₁ h₂
      rw [h₁, h₂]
    rw [← h1, ← h2, Lp.inner_fourier_eq]
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ ^ n *
        ∫ t : Fin n → ℝ,
          ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
            mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), ⟪𝓕 Lf ξ, 𝓕 Lg ξ⟫_ℂ := by
    have hm : ((2 * Real.pi : ℂ)⁻¹ ^ n *
          ∫ t : Fin n → ℝ,
            ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
              mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ) =
        ∫ t : Fin n → ℝ,
          ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
            mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ
          ∂mellinVerticalPiMeasure n := by
      rw [mellinVerticalPiMeasure_eq_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 Real.two_pi_pos.le) n), Complex.real_smul]
      push_cast; rfl
    rw [hm, ← (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n).integral_comp
      (measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure n)
      (fun t : Fin n → ℝ ↦
        ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
          mellinPi g (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [Lf, Lg]
    rw [mellinPi_vertical_eq_fourier_pullback, mellinPi_vertical_eq_fourier_pullback]
    have hmul : (WithLp.toLp 2 fun i ↦ 2 * Real.pi * ξ i / (2 * Real.pi)) = ξ := by
      ext i; simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    rw [hmul]
  have hrhs : (∫ u : EuclideanSpace ℝ (Fin n), ⟪Lf u, Lg u⟫_ℂ) =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) • ⟪f x, g x⟫_ℂ := by
    rw [(PiLp.volume_preserving_ofLp (Fin n)).integral_comp
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).measurableEmbedding
      (fun u : Fin n → ℝ ↦ ⟪mellinLogPullbackPi c f u, mellinLogPullbackPi c g u⟫_ℂ)]
    have h0 : (∫ u : Fin n → ℝ, ⟪mellinLogPullbackPi c f u, mellinLogPullbackPi c g u⟫_ℂ) =
        ∫ x : Fin n → ℝ, (∏ i, x i ^ (2 * c i)) • ⟪f x, g x⟫_ℂ ∂mellinMeasurePi 0 := by
      rw [← (measurePreserving_exp_neg_mellinMeasurePi_zero n).integral_comp
        (measurableEmbedding_exp_neg_mellinMeasurePi_zero n)
        (fun x : Fin n → ℝ ↦ (∏ i, x i ^ (2 * c i)) • ⟪f x, g x⟫_ℂ)]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [mellinLogPullbackPi_apply, mellinLogPullbackPi_apply,
        ← Complex.coe_smul (Real.exp (-∑ i, c i * u i)),
        ← Complex.coe_smul (Real.exp (-∑ i, c i * u i)),
        inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.exp_add, ← neg_add, Complex.real_smul, exp_neg_two_sum_eq_prod_rpow]
    have hm0 : mellinMeasurePi (0 : Fin n → ℝ) =
        (volume.restrict (mellinPosOrthant n)).withDensity
          (fun x ↦ ENNReal.ofReal (∏ i, x i ^ (2 * (0 : ℝ) - 1))) := by
      rw [mellinMeasurePi_eq_withDensity]; simp only [Pi.zero_apply]
    rw [h0, hm0,
      integral_withDensity_eq_integral_toReal_smul (measurable_mellinZeroWeightPi n)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun (measurableSet_mellinPosOrthant n) fun x hx ↦ ?_
    have hpos : ∀ i : Fin n, 0 < x i := mem_mellinPosOrthant.1 hx
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hpos i).le _),
      smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_add (hpos i), show (2 : ℝ) * 0 - 1 + 2 * c i = 2 * c i - 1 by ring]
  exact hlhs.trans (hfour.trans hrhs)

/-- **Multidimensional Mellin--Plancherel norm identity on $L^1 \cap L^2$**. -/
theorem mellinPlancherelPi_norm_sq {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    (2 * Real.pi)⁻¹ ^ n *
        (∫ t : Fin n → ℝ, ‖mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      ∫ x : Fin n → ℝ in mellinPosOrthant n, (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2 := by
  have hinner := mellinPlancherelPi_inner hf₁ hf₂ hf₁ hf₂
  have hself (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ ^ n *
        ∫ t : Fin n → ℝ,
          ⟪mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I),
            mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)⟫_ℂ) =
      (((2 * Real.pi)⁻¹ ^ n *
        ∫ t : Fin n → ℝ, ‖mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hself]
    rw [integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hrhs : (∫ x : Fin n → ℝ in mellinPosOrthant n,
        (∏ i, x i ^ (2 * c i - 1)) • ⟪f x, f x⟫_ℂ) =
      ((∫ x : Fin n → ℝ in mellinPosOrthant n,
        (∏ i, x i ^ (2 * c i - 1)) * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hself, Complex.real_smul, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  exact Complex.ofReal_injective (hlhs.symm.trans (hinner.trans hrhs))

/-- `X_c^2` norm-squared form of `mellinPlancherelPi_norm_sq`. -/
theorem mellinPlancherelPi_norm_sq_eq_xWeightedNormPi {c : Fin n → ℝ} {f : (Fin n → ℝ) → E}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemXWeightedLpPi c 2 f) :
    (2 * Real.pi)⁻¹ ^ n *
        (∫ t : Fin n → ℝ, ‖mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      xWeightedNormPi c 2 f ^ 2 := by
  rw [xWeightedNormPi_two_sq_eq hf₂]
  exact mellinPlancherelPi_norm_sq hf₁ (memXWeightedLpPi_two_iff.1 hf₂)

end PlancherelL1L2

/-! ### Unitary multidimensional Mellin--Plancherel isometry and uniqueness -/

section PullbackAndScaleIsometries

private noncomputable def mellinLogPullbackPiInv {n : ℕ} (c : Fin n → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℂ) : (Fin n → ℝ) → ℂ :=
  Set.indicator (mellinPosOrthant n)
    (fun x ↦ ((∏ i, x i ^ (-c i)) : ℝ) • h (WithLp.toLp 2 fun i ↦ -Real.log (x i)))

private lemma mellinLogPullbackPi_mellinLogPullbackPiInv {n : ℕ} (c : Fin n → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℂ) (u : EuclideanSpace ℝ (Fin n)) :
    mellinLogPullbackPi c (mellinLogPullbackPiInv c h) (WithLp.ofLp u) = h u := by
  have hexp_mem : (fun i ↦ Real.exp (-WithLp.ofLp u i)) ∈ mellinPosOrthant n :=
    mem_mellinPosOrthant.2 fun i ↦ Real.exp_pos _
  rw [mellinLogPullbackPi_apply, mellinLogPullbackPiInv, Set.indicator_of_mem hexp_mem]
  have hlog : (WithLp.toLp 2 fun i ↦ -Real.log (Real.exp (-WithLp.ofLp u i))) = u := by
    ext i; simp
  have hprod : Real.exp (-∑ i, c i * WithLp.ofLp u i) *
      ∏ i, (Real.exp (-WithLp.ofLp u i)) ^ (-c i) = 1 := by
    have hterm : ∀ i : Fin n, (Real.exp (-WithLp.ofLp u i)) ^ (-c i) =
        Real.exp (c i * WithLp.ofLp u i) := fun i ↦ by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
    simp_rw [hterm, ← Real.exp_sum, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hlog, smul_smul, hprod, one_smul]

private lemma memLp_mellinLogPullbackPi_of_Lp {n : ℕ} (c : Fin n → ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) :
    MemLp (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  memLp_two_mellinMeasurePi_iff_euclideanSpace.1 (Lp.memLp f)

private lemma memLp_mellinLogPullbackPiInv {n : ℕ} (c : Fin n → ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    MemLp (mellinLogPullbackPiInv c h) 2 (mellinMeasurePi c) := by
  rw [memLp_two_mellinMeasurePi_iff_euclideanSpace]
  exact (Lp.memLp h).ae_eq (.of_forall fun u ↦
    (mellinLogPullbackPi_mellinLogPullbackPiInv c h u).symm)

private lemma ae_mellinLogPullbackPi_congr {n : ℕ} {c : Fin n → ℝ}
    {f₁ f₂ : (Fin n → ℝ) → ℂ} (hf : f₁ =ᵐ[mellinMeasurePi c] f₂) :
    (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f₁ (WithLp.ofLp u)) =ᵐ[volume]
      fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f₂ (WithLp.ofLp u) := by
  have hf0 : f₁ =ᵐ[mellinMeasurePi 0] f₂ := ae_mellinMeasurePi_iff.2 (ae_mellinMeasurePi_iff.1 hf)
  have h1 := (measurePreserving_exp_neg_mellinMeasurePi_zero n).quasiMeasurePreserving.ae_eq_comp
    hf0
  have h2 := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [h2] with u hu
  dsimp only [Function.comp_apply] at hu
  rw [mellinLogPullbackPi_apply, mellinLogPullbackPi_apply, hu]

private lemma ae_mellinLogPullbackPiInv_congr {n : ℕ} {c : Fin n → ℝ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℂ} (hh : h₁ =ᵐ[volume] h₂) :
    mellinLogPullbackPiInv c h₁ =ᵐ[mellinMeasurePi c] mellinLogPullbackPiInv c h₂ := by
  have htoLp := (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp hh
  have hlog :=
    (measurePreserving_neg_log_mellinMeasurePi_zero n).quasiMeasurePreserving.ae_eq_comp htoLp
  refine ae_mellinMeasurePi_iff.2 ?_
  filter_upwards [ae_mellinMeasurePi_iff.1 hlog,
    ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx hx0
  change Set.indicator (mellinPosOrthant n)
      (fun y ↦ ((∏ i, y i ^ (-c i)) : ℝ) • h₁ (WithLp.toLp 2 fun i ↦ -Real.log (y i))) x =
    Set.indicator (mellinPosOrthant n)
      (fun y ↦ ((∏ i, y i ^ (-c i)) : ℝ) • h₂ (WithLp.toLp 2 fun i ↦ -Real.log (y i))) x
  rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx0]
  dsimp only [Function.comp_apply] at hx
  rw [hx]

/-- Explicit $\mathbb{C}$-linear isometric equivalence
`Lp ℂ 2 (mellinMeasurePi c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))`. -/
noncomputable def mellinLogPullbackPiL2ₗᵢ {n : ℕ} (c : Fin n → ℝ) :
    Lp ℂ 2 (mellinMeasurePi c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) where
  toFun f := (memLp_mellinLogPullbackPi_of_Lp c f).toLp
    (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u))
  invFun h := (memLp_mellinLogPullbackPiInv c h).toLp (mellinLogPullbackPiInv c h)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    refine (ae_mellinLogPullbackPi_congr (Lp.coeFn_add f₁ f₂)).trans (.of_forall fun u ↦ ?_)
    simp [mellinLogPullbackPi_apply, smul_add]
  map_smul' a f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    refine (ae_mellinLogPullbackPi_congr (Lp.coeFn_smul a f)).trans (.of_forall fun u ↦ ?_)
    simp [mellinLogPullbackPi_apply, mul_left_comm]
  left_inv f := by
    let g := (memLp_mellinLogPullbackPi_of_Lp c f).toLp
      (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u))
    refine Lp.ext ((MemLp.coeFn_toLp (memLp_mellinLogPullbackPiInv c g)).trans ?_)
    refine (ae_mellinLogPullbackPiInv_congr (MemLp.coeFn_toLp _)).trans
      (ae_mellinMeasurePi_iff.2 ?_)
    filter_upwards [ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx
    rw [mellinLogPullbackPiInv, Set.indicator_of_mem hx, mellinLogPullbackPi_apply]
    have hexp : (fun i : Fin n ↦ Real.exp (-WithLp.ofLp (WithLp.toLp 2 fun j ↦
        -Real.log (x j)) i)) = x := by
      ext i; simp [Real.exp_log (mem_mellinPosOrthant.1 hx i)]
    have hprod : (∏ i, x i ^ (-c i)) *
        Real.exp (-∑ i, c i * WithLp.ofLp (WithLp.toLp 2 fun j ↦ -Real.log (x j)) i) = 1 := by
      have hterm : ∀ i : Fin n, x i ^ (-c i) = Real.exp (-c i * Real.log (x i)) := fun i ↦ by
        rw [Real.rpow_def_of_pos (mem_mellinPosOrthant.1 hx i)]; ring_nf
      simp_rw [hterm, ← Real.exp_sum, ← Real.exp_add]
      convert Real.exp_zero using 2
      simp [Finset.sum_neg_distrib]
    rw [hexp, smul_smul, hprod, one_smul]
  right_inv h := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    refine (ae_mellinLogPullbackPi_congr
      (MemLp.coeFn_toLp (memLp_mellinLogPullbackPiInv c h))).trans (.of_forall fun u ↦ ?_)
    exact mellinLogPullbackPi_mellinLogPullbackPiInv c h u
  norm_map' f := (Lp.norm_toLp _ (memLp_mellinLogPullbackPi_of_Lp c f)).trans <| by
    rw [Lp.norm_def, eLpNorm_two_mellinMeasurePi_eq_mellinLogPullbackPi]
    have heq : (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) =
        ⇑(MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm := rfl
    conv_rhs =>
      rw [← (PiLp.volume_preserving_ofLp (Fin n)).map_eq, heq,
        (((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).measurableEmbedding).eLpNorm_map_measure]
    rfl

/-- Almost-everywhere evaluation of `mellinLogPullbackPiL2ₗᵢ c`. -/
theorem coeFn_mellinLogPullbackPiL2ₗᵢ {n : ℕ} (c : Fin n → ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) :
    (mellinLogPullbackPiL2ₗᵢ c f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun u ↦ mellinLogPullbackPi c f (WithLp.ofLp u) :=
  MemLp.coeFn_toLp (memLp_mellinLogPullbackPi_of_Lp c f)

/-- Almost-everywhere evaluation of `(mellinLogPullbackPiL2ₗᵢ c).symm` on `mellinPosOrthant n`. -/
theorem coeFn_mellinLogPullbackPiL2ₗᵢ_symm_posOrthant {n : ℕ} (c : Fin n → ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((mellinLogPullbackPiL2ₗᵢ c).symm h : (Fin n → ℝ) → ℂ) =ᵐ[
        volume.restrict (mellinPosOrthant n)]
      fun x : Fin n → ℝ ↦
        ((∏ i, x i ^ (-c i)) : ℝ) • h (WithLp.toLp 2 fun i ↦ -Real.log (x i)) := by
  change ((memLp_mellinLogPullbackPiInv c h).toLp (mellinLogPullbackPiInv c h) :
      (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (mellinPosOrthant n)] _
  filter_upwards [ae_mellinMeasurePi_iff.1 (MemLp.coeFn_toLp (memLp_mellinLogPullbackPiInv c h)),
    ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx hx0
  rw [hx, mellinLogPullbackPiInv, Set.indicator_of_mem hx0]

/-- Almost-everywhere evaluation of `(mellinLogPullbackPiL2ₗᵢ c).symm` under `mellinMeasurePi c`.
-/
theorem coeFn_mellinLogPullbackPiL2ₗᵢ_symm {n : ℕ} (c : Fin n → ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((mellinLogPullbackPiL2ₗᵢ c).symm h : (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c]
      fun x : Fin n → ℝ ↦ ((∏ i, x i ^ (-c i)) : ℝ) • h (WithLp.toLp 2 fun i ↦ -Real.log (x i)) :=
  ae_mellinMeasurePi_iff.2 (coeFn_mellinLogPullbackPiL2ₗᵢ_symm_posOrthant c h)

/-- Action of `MeasureTheory.mellinLogPullbackPiL2ₗᵢ` on the `Lp` equivalence class of `f`. -/
@[simp]
theorem mellinLogPullbackPiL2ₗᵢ_toLp {n : ℕ} {c : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : MemLp f 2 (mellinMeasurePi c)) :
    mellinLogPullbackPiL2ₗᵢ c (hf.toLp f) =
      (memLp_two_mellinMeasurePi_iff_euclideanSpace.1 hf).toLp
        (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) := by
  refine Lp.ext ((coeFn_mellinLogPullbackPiL2ₗᵢ c (hf.toLp f)).trans ?_)
  exact (ae_mellinLogPullbackPi_congr hf.coeFn_toLp).trans (MemLp.coeFn_toLp _).symm

/-- Explicit $\mathbb{C}$-linear isometric equivalence
`Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinVerticalPiMeasure n)`.
-/
noncomputable def mellinVerticalScalePiL2ₗᵢ (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (mellinVerticalPiMeasure n) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_div_two_pi_mellinVerticalPiMeasure n)
    (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n) (.of_forall fun ξ ↦ by
      ext i; simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'])

/-- Almost-everywhere evaluation of `mellinVerticalScalePiL2ₗᵢ n` under
`mellinVerticalPiMeasure n`. -/
theorem coeFn_mellinVerticalScalePiL2ₗᵢ_mellinVerticalPiMeasure (n : ℕ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (mellinVerticalScalePiL2ₗᵢ n h : (Fin n → ℝ) → ℂ) =ᵐ[mellinVerticalPiMeasure n]
      fun t : Fin n → ℝ ↦ h (WithLp.toLp 2 fun i ↦ t i / (2 * Real.pi)) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_div_two_pi_mellinVerticalPiMeasure n)
    (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n) _ h

/-- Almost-everywhere evaluation of `mellinVerticalScalePiL2ₗᵢ n` under `volume`. -/
theorem coeFn_mellinVerticalScalePiL2ₗᵢ (n : ℕ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (mellinVerticalScalePiL2ₗᵢ n h : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun t : Fin n → ℝ ↦ h (WithLp.toLp 2 fun i ↦ t i / (2 * Real.pi)) :=
  ae_mellinVerticalPiMeasure_iff.1 (coeFn_mellinVerticalScalePiL2ₗᵢ_mellinVerticalPiMeasure n h)

/-- Almost-everywhere evaluation of `(mellinVerticalScalePiL2ₗᵢ n).symm` under `volume`. -/
theorem coeFn_mellinVerticalScalePiL2ₗᵢ_symm (n : ℕ) (g : Lp ℂ 2 (mellinVerticalPiMeasure n)) :
    ((mellinVerticalScalePiL2ₗᵢ n).symm g : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦ g (fun i ↦ 2 * Real.pi * ξ i) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (measurePreserving_div_two_pi_mellinVerticalPiMeasure n)
    (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n) _ g

end PullbackAndScaleIsometries

section MellinPlancherelIsometry

/-- **Unitary multidimensional Mellin--Plancherel $\mathbb{C}$-linear isometric equivalence**
from `Lp ℂ 2 (mellinMeasurePi c)` onto `Lp ℂ 2 (mellinVerticalPiMeasure n)`. -/
noncomputable def mellinPlancherelPiₗᵢ {n : ℕ} (c : Fin n → ℝ) :
    Lp ℂ 2 (mellinMeasurePi c) ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinVerticalPiMeasure n) :=
  (mellinLogPullbackPiL2ₗᵢ c).trans
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).trans (mellinVerticalScalePiL2ₗᵢ n))

/-- Definitional unfolding of `MeasureTheory.mellinPlancherelPiₗᵢ`. -/
theorem mellinPlancherelPiₗᵢ_def {n : ℕ} (c : Fin n → ℝ) :
    mellinPlancherelPiₗᵢ c = (mellinLogPullbackPiL2ₗᵢ c).trans
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).trans
        (mellinVerticalScalePiL2ₗᵢ n)) := by
  rfl

/-- `mellinPlancherelPiₗᵢ` preserves `L²` norms. -/
theorem norm_mellinPlancherelPiₗᵢ {n : ℕ} (c : Fin n → ℝ)
    (f : Lp ℂ 2 (mellinMeasurePi c)) :
    ‖mellinPlancherelPiₗᵢ c f‖ = ‖f‖ :=
  (mellinPlancherelPiₗᵢ c).norm_map f

/-- `mellinPlancherelPiₗᵢ` preserves `L²` inner products. -/
theorem inner_mellinPlancherelPiₗᵢ {n : ℕ} (c : Fin n → ℝ)
    (f g : Lp ℂ 2 (mellinMeasurePi c)) :
    ⟪mellinPlancherelPiₗᵢ c f, mellinPlancherelPiₗᵢ c g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (mellinPlancherelPiₗᵢ c).inner_map_map f g

/-- On $L^1 \cap L^2$ at real abscissa `c`, `mellinPlancherelPiₗᵢ c (hf₂.toLp f)` agrees
`mellinVerticalPiMeasure n`-almost everywhere with `t ↦ mellinPi f (c + i t)`. -/
theorem coeFn_mellinPlancherelPiₗᵢ_toLp_mellinVerticalPiMeasure {n : ℕ} {c : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℂ} (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ)))
    (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    (mellinPlancherelPiₗᵢ c (hf₂.toLp f) : (Fin n → ℝ) → ℂ) =ᵐ[mellinVerticalPiMeasure n]
      fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) := by
  have hLf₁ : Integrable
      (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) := by
    simpa only [Complex.ofReal_re] using mellinConvergentPi_iff_integrable_euclideanSpace.1 hf₁
  have hLf₂ := memLp_two_mellinMeasurePi_iff_euclideanSpace.1 hf₂
  rw [mellinPlancherelPiₗᵢ_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    mellinLogPullbackPiL2ₗᵢ_toLp]
  have hfour : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
      (hLf₂.toLp fun u : EuclideanSpace ℝ (Fin n) ↦
        mellinLogPullbackPi c f (WithLp.ofLp u)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      𝓕 (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) :=
    hLf₁.coeFn_fourier_toLp hLf₂
  filter_upwards [coeFn_mellinVerticalScalePiL2ₗᵢ_mellinVerticalPiMeasure n
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ
        (hLf₂.toLp fun u : EuclideanSpace ℝ (Fin n) ↦
          mellinLogPullbackPi c f (WithLp.ofLp u))),
    (measurePreserving_div_two_pi_mellinVerticalPiMeasure n).quasiMeasurePreserving.ae_eq_comp
      hfour] with t ht₁ ht₂
  dsimp only [Function.comp_apply] at ht₂
  rw [ht₁, ht₂, mellinPi_vertical_eq_fourier_pullback]

/-- On $L^1 \cap L^2$ at real abscissa `c`, `mellinPlancherelPiₗᵢ c (hf₂.toLp f)` agrees
Lebesgue-almost everywhere on `Fin n → ℝ` with `t ↦ mellinPi f (c + i t)`. -/
theorem coeFn_mellinPlancherelPiₗᵢ_toLp {n : ℕ} {c : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ))) (hf₂ : MemLp f 2 (mellinMeasurePi c)) :
    (mellinPlancherelPiₗᵢ c (hf₂.toLp f) : (Fin n → ℝ) → ℂ) =ᵐ[volume]
      fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I) :=
  ae_mellinVerticalPiMeasure_iff.1
    (coeFn_mellinPlancherelPiₗᵢ_toLp_mellinVerticalPiMeasure hf₁ hf₂)

/-- On vertical $L^1 \cap L^2$ slices, `(mellinPlancherelPiₗᵢ c).symm` agrees almost everywhere on
`mellinPosOrthant n` with `mellinInvPi c φ`. -/
theorem coeFn_mellinPlancherelPiₗᵢ_symm_toLp {n : ℕ} {c : Fin n → ℝ} {φ : (Fin n → ℂ) → ℂ}
    (hφ₁ : Integrable (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) volume)
    (hφ₂ : MemLp (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2
      (mellinVerticalPiMeasure n)) :
    ((mellinPlancherelPiₗᵢ c).symm
        (hφ₂.toLp fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) :
        (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (mellinPosOrthant n)]
      mellinInvPi c φ := by
  let Φ : (Fin n → ℝ) → ℂ := fun t ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)
  let Ψ : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ φ (fun i ↦ (c i : ℂ) + (2 * Real.pi * ξ i : ℂ) * I)
  have hΨ : Integrable Ψ (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    have h1 : Integrable Φ (mellinVerticalPiMeasure n) := by
      rw [mellinVerticalPiMeasure_eq_smul]
      exact hφ₁.smul_measure ENNReal.ofReal_lt_top.ne
    have hcomp := ((measurePreserving_two_pi_mul_mellinVerticalPiMeasure n).integrable_comp_emb
      (measurableEmbedding_two_pi_mul_mellinVerticalPiMeasure n)).2 h1
    simpa only [Function.comp_def, Φ, Ψ, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_assoc] using hcomp
  let u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (mellinVerticalScalePiL2ₗᵢ n).symm (hφ₂.toLp Φ)
  have huΨ : (u : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] Ψ := by
    filter_upwards [coeFn_mellinVerticalScalePiL2ₗᵢ_symm n (hφ₂.toLp Φ),
      (measurePreserving_two_pi_mul_mellinVerticalPiMeasure n).quasiMeasurePreserving.ae_eq_comp
        hφ₂.coeFn_toLp] with ξ hξ₁ hξ₂
    rw [hξ₁]
    simpa only [Function.comp_apply, Φ, Ψ, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_assoc] using hξ₂
  let v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕⁻ u
  have hfinv : (v : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 𝓕⁻ Ψ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq v
      hΨ.continuous_fourierInv.locallyIntegrable fun ψ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply u hΨ huΨ ψ
  have hsymm : (mellinPlancherelPiₗᵢ c).symm (hφ₂.toLp Φ) =
      (mellinLogPullbackPiL2ₗᵢ c).symm v := by
    rw [mellinPlancherelPiₗᵢ_def]; rfl
  rw [hsymm]
  have htoLp := (PiLp.volume_preserving_toLp (Fin n)).quasiMeasurePreserving.ae_eq_comp hfinv
  have hlog := ae_mellinMeasurePi_iff.1
    ((measurePreserving_neg_log_mellinMeasurePi_zero n).quasiMeasurePreserving.ae_eq_comp htoLp)
  filter_upwards [coeFn_mellinLogPullbackPiL2ₗᵢ_symm_posOrthant c v, hlog,
    ae_restrict_mem (measurableSet_mellinPosOrthant n)] with x hx₁ hx₂ hx0
  have hx_eq : (v : EuclideanSpace ℝ (Fin n) → ℂ) (WithLp.toLp 2 fun i ↦ -Real.log (x i)) =
      𝓕⁻ Ψ (WithLp.toLp 2 fun i ↦ -Real.log (x i)) := hx₂
  rw [hx₁, hx_eq, mellinInvPi_eq_fourierInv c φ hx0]

/-- Under vertical $L^1 \cap L^2$ integrability, `(mellinPlancherelPiₗᵢ c).symm` agrees
`mellinMeasurePi c`-almost everywhere with `mellinInvPi c φ`. -/
theorem coeFn_mellinPlancherelPiₗᵢ_symm_toLp_mellinMeasurePi {n : ℕ} {c : Fin n → ℝ}
    {φ : (Fin n → ℂ) → ℂ}
    (hφ₁ : Integrable (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) volume)
    (hφ₂ : MemLp (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2
      (mellinVerticalPiMeasure n)) :
    ((mellinPlancherelPiₗᵢ c).symm
        (hφ₂.toLp fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) :
        (Fin n → ℝ) → ℂ) =ᵐ[mellinMeasurePi c]
      mellinInvPi c φ :=
  ae_mellinMeasurePi_iff.2 (coeFn_mellinPlancherelPiₗᵢ_symm_toLp hφ₁ hφ₂)

/-- **Uniqueness of continuous linear extensions from $L^1 \cap L^2$** to `mellinPlancherelPiₗᵢ c`.
-/
theorem eq_mellinPlancherelPi_of_ae_eq_mellinPi {n : ℕ} {c : Fin n → ℝ}
    {T : Lp ℂ 2 (mellinMeasurePi c) →L[ℂ] Lp ℂ 2 (mellinVerticalPiMeasure n)}
    (hT : ∀ (f : (Fin n → ℝ) → ℂ), MellinConvergentPi f (fun i ↦ (c i : ℂ)) →
      ∀ (hf₂ : MemLp f 2 (mellinMeasurePi c)),
        (T (hf₂.toLp f) : (Fin n → ℝ) → ℂ) =ᵐ[volume]
          fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) :
    T = (mellinPlancherelPiₗᵢ c).toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  let P := mellinLogPullbackPiL2ₗᵢ c
  suffices hcomp : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      T (P.symm u) = mellinPlancherelPiₗᵢ c (P.symm u) by
    change T g = mellinPlancherelPiₗᵢ c g
    rw [← P.symm_apply_apply g, hcomp (P g)]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer (T.continuous.comp P.symm.continuous)
    ((mellinPlancherelPiₗᵢ c).continuous.comp P.symm.continuous)
    (funext fun φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ ?_))
  let f : (Fin n → ℝ) → ℂ := mellinLogPullbackPiInv c φ
  have hpull : (fun u : EuclideanSpace ℝ (Fin n) ↦ mellinLogPullbackPi c f (WithLp.ofLp u)) =
      (φ : EuclideanSpace ℝ (Fin n) → ℂ) :=
    funext fun u ↦ mellinLogPullbackPi_mellinLogPullbackPiInv c φ u
  have hf₁ : MellinConvergentPi f (fun i ↦ (c i : ℂ)) :=
    mellinConvergentPi_iff_integrable_euclideanSpace.2 <| by
      simpa only [Complex.ofReal_re, hpull] using φ.integrable (μ := volume)
  have hf₂ : MemLp f 2 (mellinMeasurePi c) :=
    memLp_two_mellinMeasurePi_iff_euclideanSpace.2 (hpull ▸ φ.memLp 2 (μ := volume))
  have hPsym : P.symm (SchwartzMap.toLpCLM ℂ (E := EuclideanSpace ℝ (Fin n)) ℂ 2 volume φ) =
      hf₂.toLp f := by
    apply P.injective
    rw [LinearIsometryEquiv.apply_symm_apply, SchwartzMap.toLpCLM_apply]
    exact Lp.ext <| (MemLp.coeFn_toLp _).trans
      ((coeFn_mellinLogPullbackPiL2ₗᵢ c (hf₂.toLp f)).trans
        ((ae_mellinLogPullbackPi_congr hf₂.coeFn_toLp).trans
          (EventuallyEq.of_eq hpull))).symm
  dsimp only [Function.comp_apply]
  rw [hPsym]
  exact Lp.ext (ae_mellinVerticalPiMeasure_iff.2
    ((hT f hf₁ hf₂).trans (coeFn_mellinPlancherelPiₗᵢ_toLp hf₁ hf₂).symm))

/-- **Uniqueness of the unitary multidimensional Mellin--Plancherel isometry**. -/
theorem eq_mellinPlancherelPiₗᵢ_of_ae_eq_mellinPi {n : ℕ} {c : Fin n → ℝ}
    {U : Lp ℂ 2 (mellinMeasurePi c) ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinVerticalPiMeasure n)}
    (hU : ∀ (f : (Fin n → ℝ) → ℂ), MellinConvergentPi f (fun i ↦ (c i : ℂ)) →
      ∀ (hf₂ : MemLp f 2 (mellinMeasurePi c)),
        (U (hf₂.toLp f) : (Fin n → ℝ) → ℂ) =ᵐ[volume]
          fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) :
    U = mellinPlancherelPiₗᵢ c := by
  have heq := eq_mellinPlancherelPi_of_ae_eq_mellinPi
    (T := U.toLinearIsometry.toContinuousLinearMap) hU
  exact LinearIsometryEquiv.ext fun f ↦ congrFun (congrArg DFunLike.coe heq) f

/-- **Existence and uniqueness of the unitary multidimensional Mellin--Plancherel isometry**. -/
theorem existsUnique_mellinPlancherelPiₗᵢ {n : ℕ} (c : Fin n → ℝ) :
    ∃! U : Lp ℂ 2 (mellinMeasurePi c) ≃ₗᵢ[ℂ] Lp ℂ 2 (mellinVerticalPiMeasure n),
      (∀ (f : (Fin n → ℝ) → ℂ), MellinConvergentPi f (fun i ↦ (c i : ℂ)) →
        ∀ (hf₂ : MemLp f 2 (mellinMeasurePi c)),
          (U (hf₂.toLp f) : (Fin n → ℝ) → ℂ) =ᵐ[volume]
            fun t : Fin n → ℝ ↦ mellinPi f (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) ∧
      (∀ (φ : (Fin n → ℂ) → ℂ),
        Integrable (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) volume →
        ∀ (hφ₂ : MemLp (fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) 2
          (mellinVerticalPiMeasure n)),
          (U.symm (hφ₂.toLp fun t : Fin n → ℝ ↦ φ (fun i ↦ (c i : ℂ) + (t i : ℂ) * I)) :
              (Fin n → ℝ) → ℂ) =ᵐ[volume.restrict (mellinPosOrthant n)]
            mellinInvPi c φ) :=
  ⟨mellinPlancherelPiₗᵢ c,
    ⟨fun _ hf₁ hf₂ ↦ coeFn_mellinPlancherelPiₗᵢ_toLp hf₁ hf₂,
     fun _ hφ₁ hφ₂ ↦ coeFn_mellinPlancherelPiₗᵢ_symm_toLp hφ₁ hφ₂⟩,
    fun _ ⟨hU, _⟩ ↦ eq_mellinPlancherelPiₗᵢ_of_ae_eq_mellinPi hU⟩

end MellinPlancherelIsometry

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma mellinMeasure_one_Ioc_lt_top : mellinMeasure 1 (Set.Ioc 0 1) < ∞ := by
  rw [mellinMeasure_apply 1 measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self]
  refine (setLIntegral_mono' measurableSet_Ioc (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) fun t ht ↦ ?_).trans_lt
    (by simp [Real.volume_Ioc])
  rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ht.2

/-- Positive non-vacuity witness on `Fin 2`: the product indicator of `(0, 1] × (0, 1]` is
Mellin convergent at `(1, 1)`. -/
theorem mellinConvergentPi_indicator_Ioc_one_fin_two :
    MellinConvergentPi
      (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1) (1 : (Fin 2 → ℝ) → ℂ))
      (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hvol : volume B < ∞ := by
    change volume (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1) < ∞
    rw [volume_pi_pi]; simp [Real.volume_Ioc]
  have hint : Integrable (Set.indicator B (1 : (Fin 2 → ℝ) → ℂ)) volume :=
    (integrable_indicator_iff hB).2 (integrableOn_const (hs := hvol.ne))
  exact hint.integrableOn.congr_fun (fun _ _ ↦ by simp [B, sub_self, Complex.cpow_zero])
    (measurableSet_mellinPosOrthant 2)

/-- Positive non-vacuity witness on `Fin 2`: the product indicator of `(0, 1] × (0, 1]` lies in
`MemLp · 2 (mellinMeasurePi (fun _ ↦ 1))`. -/
theorem memLp_two_mellinMeasurePi_indicator_Ioc_one_fin_two :
    MemLp
      (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1) (1 : (Fin 2 → ℝ) → ℂ))
      2 (mellinMeasurePi (fun _ : Fin 2 ↦ 1)) := by
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hfin : mellinMeasurePi (fun _ : Fin 2 ↦ 1) B < ∞ := by
    change mellinMeasurePi (fun _ : Fin 2 ↦ 1)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1) < ∞
    rw [mellinMeasurePi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ mellinMeasure_one_Ioc_lt_top
  exact memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne)

/-- Positive witness on `Fin 2`: the product indicator of `(0, 1]^2` lies in
`MemXWeightedLpPi (fun _ ↦ 1) 2`. -/
theorem memXWeightedLpPi_two_indicator_Ioc_one_fin_two :
    MemXWeightedLpPi (fun _ : Fin 2 ↦ 1) 2
      (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
        (1 : (Fin 2 → ℝ) → ℂ)) :=
  memXWeightedLpPi_two_iff.2 memLp_two_mellinMeasurePi_indicator_Ioc_one_fin_two

/-- Nonzero Plancherel norm-squared witness on `Fin 2`: for the product indicator `f` of `(0, 1]^2`
at weight `c = (1, 1)`, `(2 * π)⁻¹ ^ 2 * ∫ t, ‖mellinPi f (1 + i t)‖ ^ 2 = 1 / 4`. -/
theorem mellinPlancherelPi_norm_sq_indicator_Ioc_one_fin_two :
    (2 * Real.pi)⁻¹ ^ 2 *
        (∫ t : Fin 2 → ℝ,
          ‖mellinPi
            (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
              (1 : (Fin 2 → ℝ) → ℂ))
            (fun i ↦ (1 : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      1 / 4 := by
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioc (0 : ℝ) 1
  let f : (Fin 2 → ℝ) → ℂ := Set.indicator B 1
  have hpl : (2 * Real.pi)⁻¹ ^ 2 *
        (∫ t : Fin 2 → ℝ, ‖mellinPi f (fun i ↦ (1 : ℂ) + (t i : ℂ) * I)‖ ^ 2) =
      ∫ x : Fin 2 → ℝ in mellinPosOrthant 2,
        (∏ i : Fin 2, x i ^ (2 * (1 : ℝ) - 1)) * ‖f x‖ ^ 2 := by
    simpa using mellinPlancherelPi_norm_sq (c := fun _ : Fin 2 ↦ 1) (f := f)
      (by simpa using mellinConvergentPi_indicator_Ioc_one_fin_two)
      memLp_two_mellinMeasurePi_indicator_Ioc_one_fin_two
  refine hpl.trans ?_
  have hBsub : B ⊆ mellinPosOrthant 2 := fun x hx ↦ mem_mellinPosOrthant.2 fun i ↦
    (hx i (Set.mem_univ i)).1
  have hBmeas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have heq : Set.EqOn
      (fun x : Fin 2 → ℝ ↦ (∏ i : Fin 2, x i ^ (2 * (1 : ℝ) - 1)) * ‖f x‖ ^ 2)
      (Set.indicator B (fun x : Fin 2 → ℝ ↦ x 0 * x 1)) (mellinPosOrthant 2) := fun x _ ↦ by
    by_cases hx : x ∈ B <;> simp [f, B, hx, Fin.prod_univ_two]
    norm_num
  rw [setIntegral_congr_fun (measurableSet_mellinPosOrthant 2) heq,
    setIntegral_indicator hBmeas, Set.inter_eq_self_of_subset_right hBsub]
  have hprod : (∫ x : Fin 2 → ℝ in B, x 0 * x 1) =
      (∫ t : ℝ in Set.Ioc 0 1, t) * (∫ t : ℝ in Set.Ioc 0 1, t) := by
    rw [← integral_indicator hBmeas, ← integral_indicator measurableSet_Ioc]
    have hind : (B.indicator fun x : Fin 2 → ℝ ↦ x 0 * x 1) =
        fun x ↦ ∏ i : Fin 2, (Set.Ioc (0 : ℝ) 1).indicator id (x i) := by
      ext x
      by_cases hx : x ∈ B
      · have hx0 : x 0 ∈ Set.Ioc (0 : ℝ) 1 := hx 0 (Set.mem_univ 0)
        have hx1 : x 1 ∈ Set.Ioc (0 : ℝ) 1 := hx 1 (Set.mem_univ 1)
        simp [B, hx, hx0, hx1, Fin.prod_univ_two]
      · simp only [Set.indicator_of_notMem hx]
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ∉ Set.Ioc (0 : ℝ) 1 := by
          by_contra hnot; push Not at hnot; exact hx fun i _ ↦ hnot i
        rw [eq_comm]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    rw [hind, integral_fintype_prod_volume_eq_pow]
    simp only [Fintype.card_fin, pow_two]; rfl
  rw [hprod, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Exact `X_1^2` norm evaluation on `Fin 2`: the product indicator of `(0, 1]^2` has norm `1 / 2`.
-/
theorem xWeightedNormPi_two_indicator_Ioc_one_fin_two :
    xWeightedNormPi (fun _ : Fin 2 ↦ 1) 2
      (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
        (1 : (Fin 2 → ℝ) → ℂ)) =
      1 / 2 := by
  have hsq : xWeightedNormPi (fun _ : Fin 2 ↦ 1) 2
      (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1)
        (1 : (Fin 2 → ℝ) → ℂ)) ^ 2 = (1 / 2) ^ 2 := by
    rw [← mellinPlancherelPi_norm_sq_eq_xWeightedNormPi
      (by simpa using mellinConvergentPi_indicator_Ioc_one_fin_two)
      memXWeightedLpPi_two_indicator_Ioc_one_fin_two]
    simpa only [Complex.ofReal_one] using
      mellinPlancherelPi_norm_sq_indicator_Ioc_one_fin_two.trans (by norm_num)
  nlinarith [xWeightedNormPi_nonneg (fun _ : Fin 2 ↦ 1) 2
    (Set.indicator (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) 1) (1 : (Fin 2 → ℝ) → ℂ))]

/-- Non-tautology witness: for every `n` with `[NeZero n]` and every `c : Fin n → ℝ`, the
constant function `1 : (Fin n → ℝ) → ℂ` does not belong to `Lp ℂ 2 (mellinMeasurePi c)`. -/
theorem not_memLp_two_mellinMeasurePi_const_one {n : ℕ} [NeZero n] (c : Fin n → ℝ) :
    ¬ MemLp (1 : (Fin n → ℝ) → ℂ) 2 (mellinMeasurePi c) := by
  intro h
  rw [memLp_two_mellinMeasurePi_iff_mellinLogPullbackPi] at h
  let S : Fin n → Set ℝ := fun i ↦ if 0 ≤ c i then Set.Iic 0 else Set.Ici 0
  let B : Set (Fin n → ℝ) := Set.pi Set.univ S
  have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦ by
    dsimp only [S]; split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ici]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi hS_meas
  have hB_inf : volume B = ∞ := by
    change volume (Set.pi Set.univ S) = ∞
    rw [volume_pi_pi]
    have h_i : ∀ i : Fin n, volume (S i) = ∞ := fun i ↦ by
      dsimp only [S]; split_ifs <;> [exact Real.volume_Iic; exact Real.volume_Ici]
    simp_rw [h_i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.top_pow (NeZero.ne n)
  have hres : MemLp (fun _ : Fin n → ℝ ↦ (1 : ℂ)) 2 (volume.restrict B) := by
    refine (h.restrict B).mono aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hB_meas] with u hu
    simp only [norm_one]
    rw [norm_mellinLogPullbackPi, Pi.one_apply, norm_one, mul_one]
    refine Real.one_le_exp (neg_nonneg.2 (Finset.sum_nonpos fun i _ ↦ ?_))
    have hui := hu i (Set.mem_univ i)
    dsimp only [S] at hui
    split_ifs at hui with hc
    · exact mul_nonpos_of_nonneg_of_nonpos hc hui
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hui
  rw [memLp_const_iff (by norm_num) ENNReal.ofNat_ne_top] at hres
  rcases hres with h0 | hlt
  · exact absurd h0 one_ne_zero
  · simp only [Measure.restrict_apply_univ, hB_inf] at hlt
    exact (lt_self_iff_false ∞).1 hlt

/-- Non-tautology witness on `Fin 2`: for every `c : Fin 2 → ℝ`, the constant function `1` does
not belong to `Lp ℂ 2 (mellinMeasurePi c)`. -/
theorem not_memLp_two_mellinMeasurePi_const_one_fin_two (c : Fin 2 → ℝ) :
    ¬ MemLp (1 : (Fin 2 → ℝ) → ℂ) 2 (mellinMeasurePi c) :=
  not_memLp_two_mellinMeasurePi_const_one c

end Witnesses

end MeasureTheory
