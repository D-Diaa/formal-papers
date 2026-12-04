module

public import PaperLib.Analysis.IntegralEquation.HalfLineVolterra
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Basic
public import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Defs

import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Sumudu Transform of Causal Convolutions, Fractional Operators, and Mittag-Leffler Kernels

Develops the operational calculus of the unilateral real Sumudu transform
`PaperLib.SumuduTransform.sumuduTransform` and integrability predicate
`PaperLib.SumuduTransform.SumuduIntegrableAt` on $(0, \infty)$ for causal half-line
convolutions `MeasureTheory.halfLineConv`, left-sided Riemann–Liouville fractional integrals
`MeasureTheory.riemannLiouvilleIntegral`, Caputo fractional derivatives
`MeasureTheory.caputoDeriv`, and one-parameter Mittag-Leffler kernels `Real.mittagLefflerOne`,
together with positive and pole sharpness witnesses. All results in this module are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.SumuduTransform.sumuduIntegrableAt_abs`: equivalence transfer from Sumudu
  integrability of $f$ to $|f|$.
* `PaperLib.SumuduTransform.sumuduIntegrableAt_halfLineConv`,
  `PaperLib.SumuduTransform.sumuduTransform_halfLineConv`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_halfLineConv_of_isExpOrderOnPos`,
  `PaperLib.SumuduTransform.sumuduTransform_halfLineConv_of_isExpOrderOnPos`: causal
  half-line convolution theorem
  $\mathcal{S}[\psi * \zeta](u) = u\,\mathcal{S}[\psi](u)\,\mathcal{S}[\zeta](u)$
  for $u > 0$, plus exponential-order corollaries.
* `PaperLib.SumuduTransform.riemannLiouvilleIntegral_zero_eq_halfLineConv`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_riemannLiouvilleIntegral`,
  `PaperLib.SumuduTransform.sumuduTransform_riemannLiouvilleIntegral`: causal convolution
  realization and Sumudu transform $\mathcal{S}[I_{0^+}^\alpha f](u) = u^\alpha \mathcal{S}[f](u)$
  ($\alpha > 0$, $u > 0$).
* `PaperLib.SumuduTransform.sumuduIntegrableAt_caputoDeriv`,
  `PaperLib.SumuduTransform.sumuduTransform_caputoDeriv`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_caputoDeriv_of_isExpOrderOnPos`,
  `PaperLib.SumuduTransform.sumuduTransform_caputoDeriv_of_isExpOrderOnPos`: Sumudu transform of the
  Caputo fractional derivative
  $\mathcal{S}[{}^C D_{0^+}^\alpha k](u) = u^{-\alpha}(\mathcal{S}[k](u) - k(0))$ for
  $\alpha < 1$ and $u > 0$, plus exponential-order corollaries.
* `PaperLib.SumuduTransform.sumuduIntegrableAt_mittagLefflerOne_neg_mul_rpow`,
  `PaperLib.SumuduTransform.sumuduTransform_mittagLefflerOne_neg_mul_rpow`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_one_sub_mittagLefflerOne_neg_mul_rpow`,
  `PaperLib.SumuduTransform.sumuduTransform_one_sub_mittagLefflerOne_neg_mul_rpow`: Sumudu
  transforms of $E_\alpha(-a t^\alpha)$ and $1 - E_\alpha(-a t^\alpha)$ for $\alpha, u > 0$ with
  $|a| u^\alpha < 1$.
* `PaperLib.SumuduTransform.not_sumuduIntegrableAt_mittagLefflerOne_at_pole`: non-integrability
  pole sharpness witness at $\alpha = 1, a = -1, u = 1$.

## References

* M. A. Asiru, *Further properties of the Sumudu transform and its applications*, Int. J. Math.
  Educ. Sci. Technol. **33** (2002), no. 3, 441–449, DOI `10.1080/002073902760047940`.
* A. Kılıçman and H. E. Gadain, *On the applications of Laplace and Sumudu transforms*,
  J. Franklin Inst. **347** (2010), no. 5, 848–862, DOI `10.1016/j.jfranklin.2010.03.008`.
* H. Bulut, H. M. Baskonus, and F. B. M. Belgacem, *The analytical solution of some fractional
  ordinary differential equations by the Sumudu transform method*, Abstr. Appl. Anal. **2013**
  (2013), Article ID 203875, DOI `10.1155/2013/203875`.
* Y. Zhou, *Basic Theory of Fractional Differential Equations*, World Scientific, 2013,
  DOI `10.1142/9069`.
* C. Li and M. Cai, *Theory and Numerical Approximations of Fractional Integrals and Derivatives*,
  SIAM, 2019, DOI `10.1137/1.9781611975888`.
-/

public section

namespace PaperLib.SumuduTransform

open Filter MeasureTheory Set
open scoped Topology

/-! ### Integrability Helpers and Causal Convolution Theorem -/

/-- If $f$ is Sumudu integrable at $u$, then $|f|$ is also Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_abs {f : ℝ → ℝ} {u : ℝ} (hf : SumuduIntegrableAt f u) :
    SumuduIntegrableAt (fun t ↦ |f t|) u := by
  rw [sumuduIntegrableAt_iff] at hf ⊢
  refine IntegrableOn.congr_fun hf.norm (fun t _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]

private lemma sumuduIntegrableAt_of_abs_le {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf_meas : Measurable f) (hfg : ∀ t, |f t| ≤ g t) (hg_int : SumuduIntegrableAt g u) :
    SumuduIntegrableAt f u := by
  rw [sumuduIntegrableAt_iff_laplace _ hu] at hg_int ⊢
  refine hg_int.mono'
    ((Continuous.aestronglyMeasurable
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(u⁻¹ * x)))).smul
      hf_meas.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hfg x) (Real.exp_pos _).le

private lemma integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt {f : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hf : SumuduIntegrableAt f u) :
    IntegrableOn (fun x ↦ Real.exp (-u⁻¹ * x) * f x) (Ici 0) := by
  have h := ((sumuduIntegrableAt_iff_laplace f hu).mp hf).congr_set_ae Ioi_ae_eq_Ici.symm
  simpa only [smul_eq_mul, neg_mul] using h

private lemma exp_neg_mul_halfLineConv (s : ℝ) (ψ ζ : ℝ → ℝ) (x : ℝ) :
    Real.exp (-s * x) * halfLineConv ψ ζ x =
      halfLineConv (fun t ↦ Real.exp (-s * t) * ψ t) (fun t ↦ Real.exp (-s * t) * ζ t) x := by
  rw [halfLineConv_apply, halfLineConv_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  have hexp : Real.exp (-s * x) = Real.exp (-s * y) * Real.exp (-s * (x - y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma sumuduIntegrableAt_halfLineConv_nonneg {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ t ≥ 0, 0 ≤ f t) (hg₀ : ∀ t ≥ 0, 0 ≤ g t)
    (hf_int : SumuduIntegrableAt f u) (hg_int : SumuduIntegrableAt g u) :
    SumuduIntegrableAt (halfLineConv f g) u := by
  let s : ℝ := u⁻¹
  let fs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f t
  let gs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * g t
  have hfs_m : Measurable fs := (continuous_const.mul continuous_id).rexp.measurable.mul hf
  have hgs_m : Measurable gs := (continuous_const.mul continuous_id).rexp.measurable.mul hg
  have hfs_nn : ∀ t ≥ 0, 0 ≤ fs t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hf₀ t ht)
  have hgs_nn : ∀ t ≥ 0, 0 ≤ gs t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hg₀ t ht)
  have hconv := integrableOn_halfLineConv_Ici hfs_m hgs_m hfs_nn hgs_nn
    (integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hf_int)
    (integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hg_int)
  rw [sumuduIntegrableAt_iff_laplace _ hu]
  refine (hconv.mono_set Ioi_subset_Ici_self).congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, ← neg_mul]
  exact (exp_neg_mul_halfLineConv s f g x).symm

private lemma sumuduTransform_halfLineConv_nonneg {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ t ≥ 0, 0 ≤ f t) (hg₀ : ∀ t ≥ 0, 0 ≤ g t)
    (hf_int : SumuduIntegrableAt f u) (hg_int : SumuduIntegrableAt g u) :
    sumuduTransform (halfLineConv f g) u = u * sumuduTransform f u * sumuduTransform g u := by
  let s : ℝ := u⁻¹
  let fs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * f t
  let gs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * g t
  have hfs_m : Measurable fs := (continuous_const.mul continuous_id).rexp.measurable.mul hf
  have hgs_m : Measurable gs := (continuous_const.mul continuous_id).rexp.measurable.mul hg
  have hfs_nn : ∀ t ≥ 0, 0 ≤ fs t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hf₀ t ht)
  have hgs_nn : ∀ t ≥ 0, 0 ≤ gs t := fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hg₀ t ht)
  have hfs_i : IntegrableOn fs (Ici 0) :=
    integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hf_int
  have hgs_i : IntegrableOn gs (Ici 0) :=
    integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hg_int
  have hprod :
      ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * halfLineConv f g x =
        (∫ x in Ioi (0 : ℝ), fs x) * (∫ x in Ioi (0 : ℝ), gs x) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ exp_neg_mul_halfLineConv s f g x,
      Measure.restrict_congr_set Ioi_ae_eq_Ici,
      setIntegral_Ici_halfLineConv hfs_m hgs_m hfs_nn hgs_nn hfs_i hgs_i,
      ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hf_lap : LaplaceTransform.realLaplaceTransform f u⁻¹ = u * sumuduTransform f u := by
    rw [sumuduTransform_eq_inv_mul_realLaplaceTransform f hu, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', one_mul]
  have hg_lap : LaplaceTransform.realLaplaceTransform g u⁻¹ = u * sumuduTransform g u := by
    rw [sumuduTransform_eq_inv_mul_realLaplaceTransform g hu, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', one_mul]
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    LaplaceTransform.realLaplaceTransform_def]
  change u⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * halfLineConv f g x = _
  rw [hprod]
  change u⁻¹ * (LaplaceTransform.realLaplaceTransform f u⁻¹ *
    LaplaceTransform.realLaplaceTransform g u⁻¹) = _
  rw [hf_lap, hg_lap]
  field_simp [hu.ne']

/-- **Causal half-line convolution integrability**: for $u > 0$, if $\psi$ and $\zeta$ are
measurable and $|\psi|$, $|\zeta|$ are Sumudu integrable at $u$, then the causal convolution
`MeasureTheory.halfLineConv ψ ζ` is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_halfLineConv {ψ ζ : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hψ : Measurable ψ) (hζ : Measurable ζ)
    (hψ_int : SumuduIntegrableAt (fun t ↦ |ψ t|) u)
    (hζ_int : SumuduIntegrableAt (fun t ↦ |ζ t|) u) :
    SumuduIntegrableAt (halfLineConv ψ ζ) u := by
  have hconv_nn := sumuduIntegrableAt_halfLineConv_nonneg hu (continuous_abs.measurable.comp hψ)
    (continuous_abs.measurable.comp hζ) (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    hψ_int hζ_int
  refine sumuduIntegrableAt_of_abs_le hu (measurable_halfLineConv hψ hζ) (fun x ↦ ?_) hconv_nn
  rw [halfLineConv_apply, halfLineConv_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  rfl

/-- **Sumudu convolution theorem**: for $u > 0$, if $\psi$ and $\zeta$ are measurable and
$|\psi|$, $|\zeta|$ are Sumudu integrable at $u$, then
$\mathcal{S}[\psi * \zeta](u) = u\,\mathcal{S}[\psi](u)\,\mathcal{S}[\zeta](u)$. -/
theorem sumuduTransform_halfLineConv {ψ ζ : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hψ : Measurable ψ) (hζ : Measurable ζ)
    (hψ_int : SumuduIntegrableAt (fun t ↦ |ψ t|) u)
    (hζ_int : SumuduIntegrableAt (fun t ↦ |ζ t|) u) :
    sumuduTransform (halfLineConv ψ ζ) u = u * sumuduTransform ψ u * sumuduTransform ζ u := by
  let ψp : ℝ → ℝ := fun t ↦ max (ψ t) 0
  let ψn : ℝ → ℝ := fun t ↦ max (-ψ t) 0
  let ζp : ℝ → ℝ := fun t ↦ max (ζ t) 0
  let ζn : ℝ → ℝ := fun t ↦ max (-ζ t) 0
  have hψp_m : Measurable ψp := hψ.max measurable_const
  have hψn_m : Measurable ψn := hψ.neg.max measurable_const
  have hζp_m : Measurable ζp := hζ.max measurable_const
  have hζn_m : Measurable ζn := hζ.neg.max measurable_const
  have hψp_nn : ∀ t ≥ 0, 0 ≤ ψp t := fun _ _ ↦ le_max_right _ _
  have hψn_nn : ∀ t ≥ 0, 0 ≤ ψn t := fun _ _ ↦ le_max_right _ _
  have hζp_nn : ∀ t ≥ 0, 0 ≤ ζp t := fun _ _ ↦ le_max_right _ _
  have hζn_nn : ∀ t ≥ 0, 0 ≤ ζn t := fun _ _ ↦ le_max_right _ _
  have hψp_le : ∀ t, |ψp t| ≤ |ψ t| := fun t ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hψn_le : ∀ t, |ψn t| ≤ |ψ t| := fun t ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hζp_le : ∀ t, |ζp t| ≤ |ζ t| := fun t ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hζn_le : ∀ t, |ζn t| ≤ |ζ t| := fun t ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hψp_i : SumuduIntegrableAt ψp u := sumuduIntegrableAt_of_abs_le hu hψp_m hψp_le hψ_int
  have hψn_i : SumuduIntegrableAt ψn u := sumuduIntegrableAt_of_abs_le hu hψn_m hψn_le hψ_int
  have hζp_i : SumuduIntegrableAt ζp u := sumuduIntegrableAt_of_abs_le hu hζp_m hζp_le hζ_int
  have hζn_i : SumuduIntegrableAt ζn u := sumuduIntegrableAt_of_abs_le hu hζn_m hζn_le hζ_int
  have hψ_eq : ψ = ψp - ψn := funext fun t ↦ by
    dsimp only [Pi.sub_apply, ψp, ψn]
    rcases le_total (ψ t) 0 with h | h <;> simp [h]
  have hζ_eq : ζ = ζp - ζn := funext fun t ↦ by
    dsimp only [Pi.sub_apply, ζp, ζn]
    rcases le_total (ζ t) 0 with h | h <;> simp [h]
  let s : ℝ := u⁻¹
  let absΨs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * |ψ t|
  let absΖs : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * |ζ t|
  have hae_slice : ∀ᵐ x ∂(volume.restrict (Ici 0)),
      IntegrableOn (fun y ↦ absΨs y * absΖs (x - y)) (Icc 0 x) :=
    ae_integrableOn_Icc_mul_sub
      ((continuous_const.mul continuous_id).rexp.measurable.mul (continuous_abs.measurable.comp hψ))
      ((continuous_const.mul continuous_id).rexp.measurable.mul (continuous_abs.measurable.comp hζ))
      (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hψ_int)
      (integrableOn_exp_neg_mul_Ici_of_sumuduIntegrableAt hu hζ_int)
  have hae_split : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      halfLineConv ψ ζ x =
        (halfLineConv ψp ζp - halfLineConv ψp ζn -
          (halfLineConv ψn ζp - halfLineConv ψn ζn)) x := by
    filter_upwards
        [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self hae_slice] with x hx
    have habs_int : IntegrableOn (fun y ↦ |ψ y| * |ζ (x - y)|) (Icc 0 x) := by
      refine IntegrableOn.congr_fun (hx.const_mul (Real.exp (s * x))) (fun y _ ↦ ?_)
        measurableSet_Icc
      dsimp only [absΨs, absΖs]
      have hexp : Real.exp (s * x) * (Real.exp (-s * y) * Real.exp (-s * (x - y))) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show s * x + (-s * y + -s * (x - y)) = 0 by ring, Real.exp_zero]
      linear_combination (|ψ y| * |ζ (x - y)|) * hexp
    have hsub_int : ∀ {f g : ℝ → ℝ}, Measurable f → Measurable g →
        (∀ t, |f t| ≤ |ψ t|) → (∀ t, |g t| ≤ |ζ t|) →
        IntegrableOn (fun y ↦ f y * g (x - y)) (Icc 0 x) := fun hf hg hfp hgp ↦ by
      refine habs_int.mono'
        (hf.mul (hg.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfp y) (hgp (x - y)) (abs_nonneg _) (abs_nonneg _)
    have hpp := hsub_int hψp_m hζp_m hψp_le hζp_le
    have hpn := hsub_int hψp_m hζn_m hψp_le hζn_le
    have hnp := hsub_int hψn_m hζp_m hψn_le hζp_le
    have hnn := hsub_int hψn_m hζn_m hψn_le hζn_le
    have h1 : (∫ y in Icc 0 x, ψp y * ζp (x - y)) - ∫ y in Icc 0 x, ψp y * ζn (x - y) =
        ∫ y in Icc 0 x, (ψp y * ζp (x - y) - ψp y * ζn (x - y)) :=
      (integral_sub hpp hpn).symm
    have h2 : (∫ y in Icc 0 x, ψn y * ζp (x - y)) - ∫ y in Icc 0 x, ψn y * ζn (x - y) =
        ∫ y in Icc 0 x, (ψn y * ζp (x - y) - ψn y * ζn (x - y)) :=
      (integral_sub hnp hnn).symm
    have h3 : (∫ y in Icc 0 x, (ψp y * ζp (x - y) - ψp y * ζn (x - y))) -
        ∫ y in Icc 0 x, (ψn y * ζp (x - y) - ψn y * ζn (x - y)) =
        ∫ y in Icc 0 x, ((ψp y * ζp (x - y) - ψp y * ζn (x - y)) -
          (ψn y * ζp (x - y) - ψn y * ζn (x - y))) :=
      (integral_sub (hpp.sub hpn) (hnp.sub hnn)).symm
    dsimp only [Pi.sub_apply]
    rw [halfLineConv_apply, halfLineConv_apply, halfLineConv_apply, halfLineConv_apply,
      halfLineConv_apply, h1, h2, h3]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    have hy1 := congrFun hψ_eq y
    have hy2 := congrFun hζ_eq (x - y)
    dsimp only [Pi.sub_apply] at hy1 hy2
    rw [hy1, hy2]
    ring
  have hsum_congr : sumuduTransform (halfLineConv ψ ζ) u =
      sumuduTransform (fun x ↦ (halfLineConv ψp ζp x - halfLineConv ψp ζn x) -
        (halfLineConv ψn ζp x - halfLineConv ψn ζn x)) u := by
    rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
      sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
      LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae_split] with x hx
    rw [hx]
    rfl
  have hcpp := sumuduIntegrableAt_halfLineConv_nonneg hu hψp_m hζp_m hψp_nn hζp_nn hψp_i hζp_i
  have hcpn := sumuduIntegrableAt_halfLineConv_nonneg hu hψp_m hζn_m hψp_nn hζn_nn hψp_i hζn_i
  have hcnp := sumuduIntegrableAt_halfLineConv_nonneg hu hψn_m hζp_m hψn_nn hζp_nn hψn_i hζp_i
  have hcnn := sumuduIntegrableAt_halfLineConv_nonneg hu hψn_m hζn_m hψn_nn hζn_nn hψn_i hζn_i
  rw [hsum_congr, sumuduTransform_sub (hcpp.sub hcpn) (hcnp.sub hcnn),
    sumuduTransform_sub hcpp hcpn, sumuduTransform_sub hcnp hcnn,
    sumuduTransform_halfLineConv_nonneg hu hψp_m hζp_m hψp_nn hζp_nn hψp_i hζp_i,
    sumuduTransform_halfLineConv_nonneg hu hψp_m hζn_m hψp_nn hζn_nn hψp_i hζn_i,
    sumuduTransform_halfLineConv_nonneg hu hψn_m hζp_m hψn_nn hζp_nn hψn_i hζp_i,
    sumuduTransform_halfLineConv_nonneg hu hψn_m hζn_m hψn_nn hζn_nn hψn_i hζn_i]
  have hSψ : sumuduTransform ψ u = sumuduTransform ψp u - sumuduTransform ψn u := by
    simpa only [Pi.sub_apply] using
      (congrArg (fun f ↦ sumuduTransform f u) hψ_eq).trans (sumuduTransform_sub hψp_i hψn_i)
  have hSζ : sumuduTransform ζ u = sumuduTransform ζp u - sumuduTransform ζn u := by
    simpa only [Pi.sub_apply] using
      (congrArg (fun f ↦ sumuduTransform f u) hζ_eq).trans (sumuduTransform_sub hζp_i hζn_i)
  rw [hSψ, hSζ]
  ring

private lemma sumuduIntegrableAt_abs_of_isExpOrderOnPos {f : ℝ → ℝ} {η u : ℝ}
    (hf : Measurable f) (hf_ord : IsExpOrderOnPos f η) (hu₀ : 0 < u) (hu₁ : u < η) :
    SumuduIntegrableAt (fun t ↦ |f t|) u := by
  have h_ord_abs : IsExpOrderOnPos (fun t ↦ |f t|) η := by
    rcases hf_ord with ⟨hη, Q, hQ, hpos⟩
    exact ⟨hη, Q, hQ, fun t ht ↦ by simpa only [Real.norm_eq_abs, abs_abs] using hpos t ht⟩
  exact h_ord_abs.sumuduIntegrableAt ⟨hu₀.le, hu₁⟩
    (((continuous_abs.measurable.comp hf).comp
      (measurable_const.mul measurable_id)).aestronglyMeasurable)

/-- Causal convolution Sumudu integrability under one-sided exponential-order growth on
$[0, \infty)$. -/
theorem sumuduIntegrableAt_halfLineConv_of_isExpOrderOnPos {ψ ζ : ℝ → ℝ} {η₁ η₂ u : ℝ}
    (hψ : Measurable ψ) (hζ : Measurable ζ)
    (hψ_ord : IsExpOrderOnPos ψ η₁) (hζ_ord : IsExpOrderOnPos ζ η₂)
    (hu₀ : 0 < u) (hu₁ : u < η₁) (hu₂ : u < η₂) :
    SumuduIntegrableAt (halfLineConv ψ ζ) u :=
  sumuduIntegrableAt_halfLineConv hu₀ hψ hζ
    (sumuduIntegrableAt_abs_of_isExpOrderOnPos hψ hψ_ord hu₀ hu₁)
    (sumuduIntegrableAt_abs_of_isExpOrderOnPos hζ hζ_ord hu₀ hu₂)

/-- Sumudu convolution theorem under one-sided exponential-order growth on $[0, \infty)$. -/
theorem sumuduTransform_halfLineConv_of_isExpOrderOnPos {ψ ζ : ℝ → ℝ} {η₁ η₂ u : ℝ}
    (hψ : Measurable ψ) (hζ : Measurable ζ)
    (hψ_ord : IsExpOrderOnPos ψ η₁) (hζ_ord : IsExpOrderOnPos ζ η₂)
    (hu₀ : 0 < u) (hu₁ : u < η₁) (hu₂ : u < η₂) :
    sumuduTransform (halfLineConv ψ ζ) u = u * sumuduTransform ψ u * sumuduTransform ζ u :=
  sumuduTransform_halfLineConv hu₀ hψ hζ
    (sumuduIntegrableAt_abs_of_isExpOrderOnPos hψ hψ_ord hu₀ hu₁)
    (sumuduIntegrableAt_abs_of_isExpOrderOnPos hζ hζ_ord hu₀ hu₂)

/-! ### Riemann–Liouville Fractional Integral and Caputo Fractional Derivative Formulas -/

/-- Causal half-line convolution realization of the zero-anchored left-sided Riemann–Liouville
fractional integral: for all $\alpha, t \in \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R}$,
$(I_{0^+}^\alpha f)(t) = \bigl((s \mapsto s^{\alpha - 1} / \Gamma(\alpha)) * f\bigr)(t)$. -/
theorem riemannLiouvilleIntegral_zero_eq_halfLineConv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleIntegral α 0 f t =
      halfLineConv (fun s ↦ s ^ (α - 1) / Real.Gamma α) f t := by
  rw [riemannLiouvilleIntegral_def, halfLineConv_comm, halfLineConv_eq_setIntegral_Ioc,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma sumuduIntegrableAt_abs_rpow_div_gamma {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    SumuduIntegrableAt (fun s ↦ |s ^ (α - 1) / Real.Gamma α|) u := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hpow : SumuduIntegrableAt (fun s : ℝ ↦ s ^ (α - 1) / Real.Gamma α) u := by
    simpa only [div_eq_inv_mul] using
      (sumuduIntegrableAt_rpow (by linarith : -1 < α - 1) hu).const_mul (Real.Gamma α)⁻¹
  rw [sumuduIntegrableAt_iff] at hpow ⊢
  refine hpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have hut : 0 < u * t := mul_pos hu (mem_Ioi.mp ht)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hut.le _) hG.le)]

/-- For $\alpha > 0$ and $u > 0$, if $f$ is measurable and $|f|$ is Sumudu integrable at $u$, then
`MeasureTheory.riemannLiouvilleIntegral α 0 f` is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_riemannLiouvilleIntegral {α u : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u) (hf_meas : Measurable f)
    (hf_int : SumuduIntegrableAt (fun t ↦ |f t|) u) :
    SumuduIntegrableAt (riemannLiouvilleIntegral α 0 f) u := by
  let g : ℝ → ℝ := fun s ↦ s ^ (α - 1) / Real.Gamma α
  have hg_meas : Measurable g := (measurable_id.pow_const (α - 1)).div_const _
  have heq : riemannLiouvilleIntegral α 0 f = halfLineConv g f :=
    funext (riemannLiouvilleIntegral_zero_eq_halfLineConv α f)
  rw [heq]
  exact sumuduIntegrableAt_halfLineConv hu hg_meas hf_meas
    (sumuduIntegrableAt_abs_rpow_div_gamma hα hu) hf_int

/-- **Sumudu transform of the Riemann–Liouville fractional integral**: for $\alpha > 0$ and
$u > 0$, if $f$ is measurable and $|f|$ is Sumudu integrable at $u$, then
$\mathcal{S}[I_{0^+}^\alpha f](u) = u^\alpha\,\mathcal{S}[f](u)$. -/
theorem sumuduTransform_riemannLiouvilleIntegral {α u : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hu : 0 < u) (hf_meas : Measurable f)
    (hf_int : SumuduIntegrableAt (fun t ↦ |f t|) u) :
    sumuduTransform (riemannLiouvilleIntegral α 0 f) u = u ^ α * sumuduTransform f u := by
  let g : ℝ → ℝ := fun s ↦ s ^ (α - 1) / Real.Gamma α
  have hg_meas : Measurable g := (measurable_id.pow_const (α - 1)).div_const _
  have heq : riemannLiouvilleIntegral α 0 f = halfLineConv g f :=
    funext (riemannLiouvilleIntegral_zero_eq_halfLineConv α f)
  have hg_val : sumuduTransform g u = u ^ (α - 1) := by
    simpa only [sub_add_cancel] using
      sumuduTransform_rpow_div_gamma (by linarith : -1 < α - 1) hu
  rw [heq, sumuduTransform_halfLineConv hu hg_meas hf_meas
    (sumuduIntegrableAt_abs_rpow_div_gamma hα hu) hf_int, hg_val]
  congr 1
  calc
    u * u ^ (α - 1) = u ^ (1 : ℝ) * u ^ (α - 1) := by rw [Real.rpow_one]
    _ = u ^ (1 + (α - 1)) := by rw [Real.rpow_add hu]
    _ = u ^ α := by ring_nf

/-- For $\alpha < 1$ and $u > 0$, if $|k'|$ is Sumudu integrable at $u$, then
`MeasureTheory.caputoDeriv α 0 k` is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_caputoDeriv {α u : ℝ} {k : ℝ → ℝ}
    (hα1 : α < 1) (hu : 0 < u)
    (hk'_int : SumuduIntegrableAt (fun t ↦ |deriv k t|) u) :
    SumuduIntegrableAt (caputoDeriv α 0 k) u := by
  have heq : caputoDeriv α 0 k = riemannLiouvilleIntegral (1 - α) 0 (deriv k) :=
    funext (caputoDeriv_def α 0 k)
  rw [heq]
  exact sumuduIntegrableAt_riemannLiouvilleIntegral (sub_pos.mpr hα1) hu (measurable_deriv k)
    hk'_int

/-- **Sumudu transform of the Caputo fractional derivative**: for $\alpha < 1$ and $u > 0$, if $k$
is continuous on $[0, \infty)$, differentiable on $(0, \infty)$, $k$ and $|k'|$ are Sumudu
integrable at $u$, and $k(t u)\,\mathrm{e}^{-t} \to 0$ as $t \to \infty$, then
$\mathcal{S}[{}^C D_{0^+}^\alpha k](u) = u^{-\alpha}\bigl(\mathcal{S}[k](u) - k(0)\bigr)$. -/
theorem sumuduTransform_caputoDeriv {α u : ℝ} {k : ℝ → ℝ}
    (hα1 : α < 1) (hu : 0 < u)
    (hcont : ContinuousOn k (Ici 0)) (hdiff : ∀ t > 0, DifferentiableAt ℝ k t)
    (hk_int : SumuduIntegrableAt k u)
    (hk'_int : SumuduIntegrableAt (fun t ↦ |deriv k t|) u)
    (htend : Tendsto (fun t ↦ k (t * u) * Real.exp (-t)) atTop (𝓝 0)) :
    sumuduTransform (caputoDeriv α 0 k) u = u ^ (-α) * (sumuduTransform k u - k 0) := by
  have heq : caputoDeriv α 0 k = riemannLiouvilleIntegral (1 - α) 0 (deriv k) :=
    funext (caputoDeriv_def α 0 k)
  have hk'_abs_int : SumuduIntegrableAt (deriv k) u :=
    sumuduIntegrableAt_of_abs_le hu (measurable_deriv k) (fun _ ↦ le_rfl) hk'_int
  have htend' : Tendsto (fun t ↦ Real.exp (-t) * k (u * t)) atTop (𝓝 0) := by
    simpa only [mul_comm] using htend
  have hderiv : sumuduTransform (deriv k) u = u⁻¹ * (sumuduTransform k u - k 0) :=
    sumuduTransform_deriv_real hu (hcont 0 self_mem_Ici)
      (fun t ht ↦ (hdiff t ht).hasDerivAt) hk_int hk'_abs_int htend'
  rw [heq,
    sumuduTransform_riemannLiouvilleIntegral (sub_pos.mpr hα1) hu (measurable_deriv k) hk'_int,
    hderiv, ← mul_assoc]
  congr 1
  calc
    u ^ (1 - α) * u⁻¹ = u ^ (1 - α) * u ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
    _ = u ^ (1 - α + -1) := by rw [Real.rpow_add hu]
    _ = u ^ (-α) := by ring_nf

/-- Caputo fractional derivative Sumudu integrability when `deriv k` is of one-sided exponential
order on $[0, \infty)$. -/
theorem sumuduIntegrableAt_caputoDeriv_of_isExpOrderOnPos {α η u : ℝ} {k : ℝ → ℝ}
    (hα1 : α < 1) (hk'_ord : IsExpOrderOnPos (deriv k) η) (hu : u ∈ Ioo 0 η) :
    SumuduIntegrableAt (caputoDeriv α 0 k) u :=
  sumuduIntegrableAt_caputoDeriv hα1 hu.1
    (sumuduIntegrableAt_abs_of_isExpOrderOnPos (measurable_deriv k) hk'_ord hu.1 hu.2)

/-- Caputo fractional derivative Sumudu formula under one-sided exponential order on
$[0, \infty)$. -/
theorem sumuduTransform_caputoDeriv_of_isExpOrderOnPos {α η u : ℝ} {k : ℝ → ℝ}
    (hα1 : α < 1) (hcont : ContinuousOn k (Ici 0)) (hdiff : ∀ t > 0, DifferentiableAt ℝ k t)
    (hk_ord : IsExpOrderOnPos k η) (hk'_ord : IsExpOrderOnPos (deriv k) η)
    (hu : u ∈ Ioo 0 η) :
    sumuduTransform (caputoDeriv α 0 k) u = u ^ (-α) * (sumuduTransform k u - k 0) := by
  have hk_meas : AEStronglyMeasurable (fun t ↦ k (u * t)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact hcont.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦
      mul_nonneg hu.1.le ht.le
  have hk_int : SumuduIntegrableAt k u := hk_ord.sumuduIntegrableAt ⟨hu.1.le, hu.2⟩ hk_meas
  have hk'_int : SumuduIntegrableAt (fun t ↦ |deriv k t|) u :=
    sumuduIntegrableAt_abs_of_isExpOrderOnPos (measurable_deriv k) hk'_ord hu.1 hu.2
  have htend : Tendsto (fun t ↦ k (t * u) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [smul_eq_mul, mul_comm] using tendsto_exp_neg_smul_of_isExpOrderOnPos hk_ord hu
  exact sumuduTransform_caputoDeriv hα1 hu.1 hcont hdiff hk_int hk'_int htend

/-! ### Sumudu Transforms of Mittag-Leffler Kernels -/

private lemma abs_neg_lt_inv_rpow {α a u : ℝ} (hu : 0 < u) (ha : |a| * u ^ α < 1) :
    |-a| < (u⁻¹) ^ α := by
  have huα : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  rw [abs_neg, Real.inv_rpow hu.le, inv_eq_one_div, lt_div_iff₀ huα]
  exact ha

/-- For $\alpha > 0$, $u > 0$, and $|a|\,u^\alpha < 1$, the Mittag-Leffler kernel
$t \mapsto E_\alpha(-a t^\alpha)$ is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_mittagLefflerOne_neg_mul_rpow {α a u : ℝ}
    (hα : 0 < α) (hu : 0 < u) (ha : |a| * u ^ α < 1) :
    SumuduIntegrableAt (fun t ↦ Real.mittagLefflerOne α (-a * t ^ α)) u := by
  rw [sumuduIntegrableAt_iff_laplace _ hu]
  simpa only [smul_eq_mul, neg_mul] using
    Real.integrableOn_exp_neg_mul_mittagLefflerOne hα (inv_pos.mpr hu)
      (abs_neg_lt_inv_rpow hu ha)

/-- For $\alpha > 0$, $u > 0$, and $|a|\,u^\alpha < 1$,
$\mathcal{S}[t \mapsto E_\alpha(-a t^\alpha)](u) = (1 + a u^\alpha)^{-1}$. -/
theorem sumuduTransform_mittagLefflerOne_neg_mul_rpow {α a u : ℝ}
    (hα : 0 < α) (hu : 0 < u) (ha : |a| * u ^ α < 1) :
    sumuduTransform (fun t ↦ Real.mittagLefflerOne α (-a * t ^ α)) u =
      (1 + a * u ^ α)⁻¹ := by
  have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have hden_pos : 0 < 1 + a * u ^ α := by
    have hle : -(a * u ^ α) ≤ |a * u ^ α| := neg_le_abs _
    rw [abs_mul, abs_of_pos huα_pos] at hle
    linarith
  rw [sumuduTransform_eq_inv_mul_realLaplaceTransform _ hu,
    LaplaceTransform.realLaplaceTransform_mittagLefflerOne hα (inv_pos.mpr hu)
      (abs_neg_lt_inv_rpow hu ha)]
  have hnum : u⁻¹ * (u⁻¹) ^ (α - 1) = (u ^ α)⁻¹ := by
    calc
      u⁻¹ * (u⁻¹) ^ (α - 1) = (u⁻¹) ^ (1 : ℝ) * (u⁻¹) ^ (α - 1) := by rw [Real.rpow_one]
      _ = (u⁻¹) ^ (1 + (α - 1)) := by rw [Real.rpow_add (inv_pos.mpr hu)]
      _ = (u⁻¹) ^ α := by ring_nf
      _ = (u ^ α)⁻¹ := Real.inv_rpow hu.le α
  rw [mul_div_assoc', hnum, Real.inv_rpow hu.le, sub_neg_eq_add]
  field_simp [huα_pos.ne', hden_pos.ne']

/-- For $\alpha > 0$, $u > 0$, and $|a|\,u^\alpha < 1$, the subtracted Mittag-Leffler kernel
$t \mapsto 1 - E_\alpha(-a t^\alpha)$ is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_one_sub_mittagLefflerOne_neg_mul_rpow {α a u : ℝ}
    (hα : 0 < α) (hu : 0 < u) (ha : |a| * u ^ α < 1) :
    SumuduIntegrableAt (fun t ↦ 1 - Real.mittagLefflerOne α (-a * t ^ α)) u :=
  (sumuduIntegrableAt_const (1 : ℝ) u).sub
    (sumuduIntegrableAt_mittagLefflerOne_neg_mul_rpow hα hu ha)

/-- For $\alpha > 0$, $u > 0$, and $|a|\,u^\alpha < 1$,
$\mathcal{S}[t \mapsto 1 - E_\alpha(-a t^\alpha)](u) = a u^\alpha / (1 + a u^\alpha)$. -/
theorem sumuduTransform_one_sub_mittagLefflerOne_neg_mul_rpow {α a u : ℝ}
    (hα : 0 < α) (hu : 0 < u) (ha : |a| * u ^ α < 1) :
    sumuduTransform (fun t ↦ 1 - Real.mittagLefflerOne α (-a * t ^ α)) u =
      a * u ^ α / (1 + a * u ^ α) := by
  have huα_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu α
  have hden_pos : 0 < 1 + a * u ^ α := by
    have hle : -(a * u ^ α) ≤ |a * u ^ α| := neg_le_abs _
    rw [abs_mul, abs_of_pos huα_pos] at hle
    linarith
  rw [sumuduTransform_sub (sumuduIntegrableAt_const (1 : ℝ) u)
      (sumuduIntegrableAt_mittagLefflerOne_neg_mul_rpow hα hu ha),
    sumuduTransform_const, sumuduTransform_mittagLefflerOne_neg_mul_rpow hα hu ha]
  field_simp [hden_pos.ne']
  ring

/-! ### Positive and Sharpness Witnesses -/

-- Positive evaluation witness for the Mittag-Leffler Sumudu formulas at α = 1, a = 1, u = 1 / 2.
example :
    SumuduIntegrableAt (fun t ↦ Real.mittagLefflerOne 1 (-(1 : ℝ) * t ^ (1 : ℝ))) (1 / 2) ∧
      sumuduTransform (fun t ↦ Real.mittagLefflerOne 1 (-(1 : ℝ) * t ^ (1 : ℝ))) (1 / 2) =
        2 / 3 ∧
      sumuduTransform (fun t ↦ 1 - Real.mittagLefflerOne 1 (-(1 : ℝ) * t ^ (1 : ℝ))) (1 / 2) =
        1 / 3 := by
  have ha : |(1 : ℝ)| * (1 / 2 : ℝ) ^ (1 : ℝ) < 1 := by norm_num
  refine ⟨sumuduIntegrableAt_mittagLefflerOne_neg_mul_rpow one_pos (by norm_num) ha, ?_, ?_⟩
  · rw [sumuduTransform_mittagLefflerOne_neg_mul_rpow one_pos (by norm_num) ha]
    norm_num
  · rw [sumuduTransform_one_sub_mittagLefflerOne_neg_mul_rpow one_pos (by norm_num) ha]
    norm_num

/-- Sharpness pole witness at $\alpha = 1$, $a = -1$, $u = 1$: $t \mapsto E_1(t) = \mathrm{e}^t$
fails Sumudu integrability at $u = 1$. -/
theorem not_sumuduIntegrableAt_mittagLefflerOne_at_pole :
    ¬ SumuduIntegrableAt (fun t ↦ Real.mittagLefflerOne 1 (-(-1) * t ^ (1 : ℝ))) 1 := by
  intro hint
  rw [sumuduIntegrableAt_iff] at hint
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [smul_eq_mul, one_mul, Real.rpow_one, neg_neg, one_mul, Real.mittagLefflerOne_one,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hm := h1.measure_ge_lt_top one_pos
  have hset : {_a : ℝ | (1 : ℝ) ≤ 1} = univ := by
    ext t
    simp
  rw [hset, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioi] at hm
  exact absurd hm (by simp)

end PaperLib.SumuduTransform
