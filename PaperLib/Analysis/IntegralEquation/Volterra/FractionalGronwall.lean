module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Weakly Singular Fractional Gronwall Inequalities

Develops the Ye–Gao–Ding generalized weakly singular fractional Gronwall inequality of arbitrary
order $\beta > 0$ in both extended-real (`ℝ≥0∞`) and real Bochner-integral forms, built directly on
`Real.mittagLeffler`, `MeasureTheory.riemannLiouvilleIntegral`, and Euler's Beta integral.

## Main declarations

* `MeasureTheory.ennrealRLIntegral`, `MeasureTheory.ennrealRLIntegral_def`,
  `MeasureTheory.ennrealRLIntegral_of_le`, `MeasureTheory.ennrealRLIntegral_same`,
  `MeasureTheory.ennrealRLIntegral_mono`, `MeasureTheory.ennrealRLIntegral_add`,
  `MeasureTheory.ennrealRLIntegral_const_mul`, `MeasureTheory.ennrealRLIntegral_comp`.
* `MeasureTheory.fractionalGronwallTerm`, `MeasureTheory.fractionalGronwallSeries`,
  `MeasureTheory.fractionalGronwallTerm_nonneg`, `MeasureTheory.fractionalGronwallSeries_nonneg`,
  `MeasureTheory.summable_fractionalGronwallTerm`,
  `MeasureTheory.fractionalGronwallSeries_eq_mul_mittagLeffler`,
  `MeasureTheory.fractionalGronwallSeries_mono_weight`,
  `MeasureTheory.fractionalGronwallSeries_eq_tsum_nat_succ`,
  `MeasureTheory.ofReal_fractionalGronwallSeries`.
* `MeasureTheory.ennreal_fractional_gronwall`.
* `MeasureTheory.intervalIntegrable_fractionalGronwallSeries_mul`,
  `MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable`,
  `MeasureTheory.ae_intervalIntegrable_fractionalGronwallSeries_mul_Ico`,
  `MeasureTheory.ae_fractional_gronwall_Ico`, `MeasureTheory.ae_fractional_gronwall_Ici`.
* `MeasureTheory.mittagLeffler_mono_of_nonneg`,
  `MeasureTheory.integral_fractionalGronwallSeries_mul_rpow`,
  `MeasureTheory.fractional_gronwall_rpow_mittagLeffler`.
* `MeasureTheory.locallyIntegrableOn_indicator_Ioo_one_sub_rpow_neg_half`,
  `MeasureTheory.not_intervalIntegrable_fractionalGronwallSeries_half_indicator`,
  `MeasureTheory.fractional_gronwall_exp_witness`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Extended-Real Riemann–Liouville Operator -/

section ENNRealRL

/-- Extended-real left-sided Riemann–Liouville fractional integral of order $\beta \in \mathbb{R}$
anchored at $a \in \mathbb{R}$, valued in $[0, \infty]$. -/
noncomputable def ennrealRLIntegral (β a : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.Gamma β)⁻¹ *
    ∫⁻ s in Ioc a x, ENNReal.ofReal ((x - s) ^ (β - 1)) * f s

/-- Definitional unfolding of `MeasureTheory.ennrealRLIntegral`. -/
lemma ennrealRLIntegral_def (β a : ℝ) (f : ℝ → ℝ≥0∞) (x : ℝ) :
    ennrealRLIntegral β a f x =
      ENNReal.ofReal (Real.Gamma β)⁻¹ *
        ∫⁻ s in Ioc a x, ENNReal.ofReal ((x - s) ^ (β - 1)) * f s := rfl

/-- When $x \le a$, the extended-real Riemann–Liouville integral vanishes. -/
theorem ennrealRLIntegral_of_le {β a x : ℝ} (h : x ≤ a) (f : ℝ → ℝ≥0∞) :
    ennrealRLIntegral β a f x = 0 := by
  rw [ennrealRLIntegral_def, Ioc_eq_empty_of_le h, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero]

/-- At the base point $x = a$, the extended-real Riemann–Liouville integral vanishes. -/
@[simp, grind =] theorem ennrealRLIntegral_same (β a : ℝ) (f : ℝ → ℝ≥0∞) :
    ennrealRLIntegral β a f a = 0 :=
  ennrealRLIntegral_of_le le_rfl f

/-- Pointwise monotonicity of `ennrealRLIntegral` on $(a, x]$. -/
theorem ennrealRLIntegral_mono {β a x : ℝ} {f g : ℝ → ℝ≥0∞}
    (hfg : ∀ s ∈ Ioc a x, f s ≤ g s) :
    ennrealRLIntegral β a f x ≤ ennrealRLIntegral β a g x := by
  rw [ennrealRLIntegral_def, ennrealRLIntegral_def]
  have hle : ∫⁻ s in Ioc a x, ENNReal.ofReal ((x - s) ^ (β - 1)) * f s ≤
      ∫⁻ s in Ioc a x, ENNReal.ofReal ((x - s) ^ (β - 1)) * g s := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have := hfg s hs; gcongr
  gcongr

/-- Additivity of `ennrealRLIntegral` when the first summand is `AEMeasurable` on $(a, x]$. -/
theorem ennrealRLIntegral_add {β a x : ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioc a x))) :
    ennrealRLIntegral β a (fun s ↦ f s + g s) x =
      ennrealRLIntegral β a f x + ennrealRLIntegral β a g x := by
  rw [ennrealRLIntegral_def, ennrealRLIntegral_def, ennrealRLIntegral_def, ← mul_add]
  congr 1
  have hm : AEMeasurable (fun s ↦ ENNReal.ofReal ((x - s) ^ (β - 1)) * f s)
      (volume.restrict (Ioc a x)) :=
    (((measurable_const.sub measurable_id).pow_const (β - 1)).ennreal_ofReal.aemeasurable).mul hf
  simp_rw [mul_add]; exact lintegral_add_left' hm _

/-- Constant-multiplication homogeneity of `ennrealRLIntegral` for `AEMeasurable` functions. -/
theorem ennrealRLIntegral_const_mul {β a x : ℝ} {f : ℝ → ℝ≥0∞} (c : ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict (Ioc a x))) :
    ennrealRLIntegral β a (fun s ↦ c * f s) x = c * ennrealRLIntegral β a f x := by
  rw [ennrealRLIntegral_def, ennrealRLIntegral_def]
  have hm : AEMeasurable (fun s ↦ ENNReal.ofReal ((x - s) ^ (β - 1)) * f s)
      (volume.restrict (Ioc a x)) :=
    (((measurable_const.sub measurable_id).pow_const (β - 1)).ennreal_ofReal.aemeasurable).mul hf
  have hswap : (fun s ↦ ENNReal.ofReal ((x - s) ^ (β - 1)) * (c * f s)) =
      fun s ↦ c * (ENNReal.ofReal ((x - s) ^ (β - 1)) * f s) := by ext s; ring
  rw [hswap, lintegral_const_mul'' c hm]; ring

private lemma lintegral_sub_rpow_mul_sub_rpow {α β s x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsx : s < x) :
    ∫⁻ τ in Ioc s x,
        ENNReal.ofReal ((x - τ) ^ (α - 1)) * ENNReal.ofReal ((τ - s) ^ (β - 1)) =
      ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) *
        (x - s) ^ (α + β - 1)) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hrl := riemannLiouvilleIntegral_sub_rpow (α := α) (β := β - 1) (a := s) (x := x)
    hα (by linarith) hsx
  rw [riemannLiouvilleIntegral_def] at hrl
  have hint_prod : IntegrableOn (fun τ : ℝ ↦ (x - τ) ^ (α - 1) * (τ - s) ^ (β - 1))
      (Ioo s x) volume := by
    have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := s) (q := x) (α := β - 1) (β := α - 1) (by linarith) (by linarith)
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hsx.le).mp (hbeta.congr fun τ hτ ↦ ?_)
    rw [uIoc_of_le hsx.le] at hτ
    rw [abs_of_pos (sub_pos.mpr hτ.1), abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub, mul_comm]
  have hval : ∫ τ in Ioo s x, (x - τ) ^ (α - 1) * (τ - s) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (x - s) ^ (α + β - 1) := by
    have h1 : ∫ τ in Ioo s x, ((x - τ) ^ (α - 1) / Real.Gamma α) • (τ - s) ^ (β - 1) =
        (Real.Gamma α)⁻¹ * ∫ τ in Ioo s x, (x - τ) ^ (α - 1) * (τ - s) ^ (β - 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [smul_eq_mul]; ring
    rw [h1] at hrl
    have h2 : ∫ τ in Ioo s x, (x - τ) ^ (α - 1) * (τ - s) ^ (β - 1) =
        Real.Gamma α * (Real.Gamma (β - 1 + 1) / Real.Gamma (α + (β - 1) + 1) *
          (x - s) ^ (α + (β - 1))) := by
      rw [← hrl, ← mul_assoc, mul_inv_cancel₀ hGα.ne', one_mul]
    rw [h2, show β - 1 + 1 = β by ring, show α + (β - 1) + 1 = α + β by ring,
      show α + (β - 1) = α + β - 1 by ring]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo s x)]
      fun τ ↦ (x - τ) ^ (α - 1) * (τ - s) ^ (β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _)
      (Real.rpow_nonneg (sub_nonneg.mpr hτ.1.le) _)
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint_prod hnn, restrict_Ioo_eq_restrict_Ioc]
  exact setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
    (ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)).symm

/-- Extended-real Riemann–Liouville fractional semigroup theorem: for $\alpha > 0$, $\beta > 0$,
and any `AEMeasurable` function $f : \mathbb{R} \to [0, \infty]$ on $(a, x]$,
$(I_{a^+}^\alpha (I_{a^+}^\beta f))(x) = (I_{a^+}^{\alpha + \beta} f)(x)$. -/
theorem ennrealRLIntegral_comp {α β a x : ℝ} {f : ℝ → ℝ≥0∞}
    (hα : 0 < α) (hβ : 0 < β) (hf : AEMeasurable f (volume.restrict (Ioc a x))) :
    ennrealRLIntegral α a (ennrealRLIntegral β a f) x =
      ennrealRLIntegral (α + β) a f x := by
  rcases le_or_gt x a with hle | hax
  · rw [ennrealRLIntegral_of_le hle, ennrealRLIntegral_of_le hle]
  · let v : ℝ → ℝ≥0∞ := hf.mk f
    have hv_meas : Measurable v := hf.measurable_mk
    have hfv : f =ᵐ[volume.restrict (Ioc a x)] v := hf.ae_eq_mk
    have hlhs_v : ennrealRLIntegral α a (ennrealRLIntegral β a f) x =
        ennrealRLIntegral α a (ennrealRLIntegral β a v) x := by
      rw [ennrealRLIntegral_def, ennrealRLIntegral_def]; congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      congr 1; rw [ennrealRLIntegral_def, ennrealRLIntegral_def]; congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hτ.2) hfv]
        with s hs; rw [hs]
    have hrhs_v : ennrealRLIntegral (α + β) a f x = ennrealRLIntegral (α + β) a v x := by
      rw [ennrealRLIntegral_def, ennrealRLIntegral_def]; congr 1
      refine lintegral_congr_ae ?_; filter_upwards [hfv] with s hs; rw [hs]
    rw [hlhs_v, hrhs_v]
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (add_pos hα hβ)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦
      ENNReal.ofReal ((x - p.1) ^ (α - 1)) * ENNReal.ofReal ((p.1 - p.2) ^ (β - 1)) * v p.2
    have hK_meas : Measurable K :=
      (((((measurable_const.sub measurable_fst).pow_const (α - 1)).ennreal_ofReal).mul
        (((measurable_fst.sub measurable_snd).pow_const (β - 1)).ennreal_ofReal)).mul
        (hv_meas.comp measurable_snd)).indicator hS
    have hslice_τ : ∀ τ ∈ Ioc a x, ∫⁻ s in Ioc a x, K (τ, s) =
        ENNReal.ofReal ((x - τ) ^ (α - 1)) *
          ∫⁻ s in Ioc a τ, ENNReal.ofReal ((τ - s) ^ (β - 1)) * v s := by
      intro τ hτ
      have hcongr : ∫⁻ s in Ioc a x, K (τ, s) = ∫⁻ s in Ioc a x, (Ioc a τ).indicator
          (fun s ↦ ENNReal.ofReal ((x - τ) ^ (α - 1)) *
            (ENNReal.ofReal ((τ - s) ^ (β - 1)) * v s)) s :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          by_cases hsτ : s ≤ τ
          · simp [K, S, hsτ, indicator_of_mem (show s ∈ Ioc a τ from ⟨hs.1, hsτ⟩), mul_assoc]
          · simp [K, S, hsτ, show s ∉ Ioc a τ from fun h ↦ hsτ h.2]
      rw [hcongr, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hτ.2),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hslice_s : ∀ s ∈ Ioo a x, ∫⁻ τ in Ioc a x, K (τ, s) =
        ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) *
          (x - s) ^ (α + β - 1)) * v s := by
      intro s hs
      have hcongr : ∫⁻ τ in Ioc a x, K (τ, s) = ∫⁻ τ in Ioc a x, (Ioc s x).indicator
          (fun τ ↦ ENNReal.ofReal ((x - τ) ^ (α - 1)) *
            ENNReal.ofReal ((τ - s) ^ (β - 1)) * v s) τ := by
        refine lintegral_congr_ae ?_
        have hne : ∀ᵐ τ ∂volume, τ ≠ s := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with τ hτ hτs
        by_cases hsτ : s ≤ τ
        · simp [K, S, hsτ,
            indicator_of_mem (show τ ∈ Ioc s x from ⟨lt_of_le_of_ne hsτ hτs.symm, hτ.2⟩)]
        · simp [K, S, hsτ, show τ ∉ Ioc s x from fun h ↦ hsτ h.1.le]
      have hm : Measurable fun τ : ℝ ↦
          ENNReal.ofReal ((x - τ) ^ (α - 1)) * ENNReal.ofReal ((τ - s) ^ (β - 1)) :=
        (((measurable_const.sub measurable_id).pow_const (α - 1)).ennreal_ofReal).mul
          (((measurable_id.sub measurable_const).pow_const (β - 1)).ennreal_ofReal)
      rw [hcongr, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hs.1.le),
        lintegral_mul_const _ hm, lintegral_sub_rpow_mul_sub_rpow hα hβ hs.2]
    have hlhs_eq : ennrealRLIntegral α a (ennrealRLIntegral β a v) x =
        ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal (Real.Gamma β)⁻¹ *
          ∫⁻ τ in Ioc a x, ∫⁻ s in Ioc a x, K (τ, s) := by
      rw [ennrealRLIntegral_def, mul_assoc]; congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ by
        rw [ennrealRLIntegral_def, hslice_τ τ hτ]; ring
    have hrhs_eq : ∫⁻ s in Ioc a x, ∫⁻ τ in Ioc a x, K (τ, s) =
        ENNReal.ofReal (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) *
          ∫⁻ s in Ioc a x, ENNReal.ofReal ((x - s) ^ (α + β - 1)) * v s := by
      rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [restrict_Ioo_eq_restrict_Ioc, hslice_s s hs, ENNReal.ofReal_mul (by positivity),
          mul_assoc]
    have hswap : ∫⁻ τ in Ioc a x, ∫⁻ s in Ioc a x, K (τ, s) =
        ∫⁻ s in Ioc a x, ∫⁻ τ in Ioc a x, K (τ, s) :=
      lintegral_lintegral_swap (f := Function.curry K) hK_meas.aemeasurable
    rw [hlhs_eq, hswap, hrhs_eq, ennrealRLIntegral_def, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hGα.le),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hGα.le) (inv_nonneg.mpr hGβ.le))]
    congr 1; field_simp [hGα.ne', hGβ.ne', hGαβ.ne']

private lemma aemeasurable_ennrealRLIntegral {β a b : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioc a b))) :
    AEMeasurable (ennrealRLIntegral β a f) (volume.restrict (Ioc a b)) := by
  let v : ℝ → ℝ≥0∞ := hf.mk f
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK : Measurable (S.indicator fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((p.1 - p.2) ^ (β - 1)) * v p.2) :=
    ((((measurable_fst.sub measurable_snd).pow_const (β - 1)).ennreal_ofReal).mul
      (hf.measurable_mk.comp measurable_snd)).indicator hS
  have hm : Measurable (ennrealRLIntegral β a v) := by
    have hfun : ennrealRLIntegral β a v = fun r ↦ ENNReal.ofReal (Real.Gamma β)⁻¹ *
        ∫⁻ s, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal ((p.1 - p.2) ^ (β - 1)) * v p.2) (r, s) := by
      ext r; rw [ennrealRLIntegral_def]; congr 1
      rw [← lintegral_indicator measurableSet_Ioc]; congr 1
    rw [hfun]; exact measurable_const.mul hK.lintegral_prod_right'
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [ennrealRLIntegral_def, ennrealRLIntegral_def]; congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hf.ae_eq_mk]
    with s hs; rw [hs]

end ENNRealRL

/-! ### 2. Fractional Gronwall Resolvent Kernel and Series -/

section ResolventKernel

/-- The $k$-th term ($n = k + 1$) of the weakly singular fractional Gronwall resolvent kernel of
order $\beta$ and weight $w$:
$\frac{(w \Gamma(\beta))^{k + 1}}{\Gamma((k + 1)\beta)} (t - s)^{(k + 1)\beta - 1}$. -/
noncomputable def fractionalGronwallTerm (β w : ℝ) (k : ℕ) (t s : ℝ) : ℝ :=
  (w * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β) *
    (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1)

/-- Definitional unfolding of `MeasureTheory.fractionalGronwallTerm`. -/
lemma fractionalGronwallTerm_def (β w : ℝ) (k : ℕ) (t s : ℝ) :
    fractionalGronwallTerm β w k t s =
      (w * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β) *
        (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) := rfl

/-- The weakly singular fractional Gronwall resolvent kernel series of order $\beta$ and weight
$w$: $\sum_{k = 0}^\infty \mathrm{fractionalGronwallTerm}\,\beta\,w\,k\,t\,s$. -/
noncomputable def fractionalGronwallSeries (β w t s : ℝ) : ℝ :=
  ∑' k : ℕ, fractionalGronwallTerm β w k t s

/-- Definitional unfolding of `MeasureTheory.fractionalGronwallSeries`. -/
lemma fractionalGronwallSeries_def (β w t s : ℝ) :
    fractionalGronwallSeries β w t s = ∑' k : ℕ, fractionalGronwallTerm β w k t s := rfl

/-- Nonnegativity of each fractional Gronwall resolvent term for $\beta > 0$, $w \ge 0$, and
$s \le t$. -/
theorem fractionalGronwallTerm_nonneg {β w t s : ℝ} (hβ : 0 < β) (hw : 0 ≤ w)
    (hst : s ≤ t) (k : ℕ) :
    0 ≤ fractionalGronwallTerm β w k t s := by
  rw [fractionalGronwallTerm_def]
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGkβ : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos (by positivity)
  exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg hw hGβ.le) _) hGkβ.le)
    (Real.rpow_nonneg (sub_nonneg.mpr hst) _)

/-- Nonnegativity of the fractional Gronwall resolvent series for $\beta > 0$, $w \ge 0$, and
$s \le t$. -/
theorem fractionalGronwallSeries_nonneg {β w t s : ℝ} (hβ : 0 < β) (hw : 0 ≤ w)
    (hst : s ≤ t) :
    0 ≤ fractionalGronwallSeries β w t s :=
  tsum_nonneg fun k ↦ fractionalGronwallTerm_nonneg hβ hw hst k

private lemma fractionalGronwallTerm_eq_mittagLeffler_term {β w t s : ℝ} (hst : s < t) (k : ℕ) :
    fractionalGronwallTerm β w k t s =
      (w * Real.Gamma β) * (t - s) ^ (β - 1) *
        ((w * Real.Gamma β * (t - s) ^ β) ^ k / Real.Gamma (β * (k : ℝ) + β)) := by
  rw [fractionalGronwallTerm_def]
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrpow : (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) =
      (t - s) ^ (β - 1) * ((t - s) ^ β) ^ k := by
    rw [show ((k + 1 : ℕ) : ℝ) * β - 1 = (β - 1) + (k : ℝ) * β by push_cast; ring,
      Real.rpow_add hts, mul_comm (k : ℝ) β, Real.rpow_mul hts.le, Real.rpow_natCast]
  rw [hrpow, show ((k + 1 : ℕ) : ℝ) * β = β * (k : ℝ) + β by push_cast; ring,
    pow_succ', mul_pow]; ring

/-- Summability of the fractional Gronwall resolvent terms for $\beta > 0$ and $s \le t$. -/
theorem summable_fractionalGronwallTerm {β w t s : ℝ} (hβ : 0 < β) (hst : s ≤ t) :
    Summable fun k : ℕ ↦ fractionalGronwallTerm β w k t s := by
  rcases hst.eq_or_lt with rfl | hlt
  · refine summable_of_ne_finset_zero (s := {Nat.floor (1 / β) - 1}) fun k hk ↦ ?_
    rw [fractionalGronwallTerm_def, sub_self]
    by_cases hexp : ((k + 1 : ℕ) : ℝ) * β - 1 = 0
    · exfalso
      have hk_eq : ((k + 1 : ℕ) : ℝ) = 1 / β := by rw [eq_div_iff hβ.ne']; linarith
      have hfloor : Nat.floor (1 / β) = k + 1 := by rw [← hk_eq, Nat.floor_natCast]
      have hne : k ≠ Nat.floor (1 / β) - 1 := by simpa using hk
      omega
    · rw [Real.zero_rpow hexp, mul_zero]
  · have hml := (Real.hasSum_mittagLeffler hβ β (w * Real.Gamma β * (t - s) ^ β)).summable
    exact (hml.mul_left ((w * Real.Gamma β) * (t - s) ^ (β - 1))).congr fun k ↦
      (fractionalGronwallTerm_eq_mittagLeffler_term hlt k).symm

/-- Closed-form identification of `fractionalGronwallSeries` with `Real.mittagLeffler`: for
$\beta > 0$ and $s < t$,
$R_{\beta, w}(t, s) = w \Gamma(\beta) (t - s)^{\beta - 1}
E_{\beta, \beta}(w \Gamma(\beta) (t - s)^\beta)$. -/
theorem fractionalGronwallSeries_eq_mul_mittagLeffler {β w t s : ℝ} (hβ : 0 < β) (hst : s < t) :
    fractionalGronwallSeries β w t s =
      (w * Real.Gamma β) * (t - s) ^ (β - 1) *
        Real.mittagLeffler β β (w * Real.Gamma β * (t - s) ^ β) := by
  have hsum : HasSum (fun k : ℕ ↦ fractionalGronwallTerm β w k t s)
      ((w * Real.Gamma β) * (t - s) ^ (β - 1) *
        Real.mittagLeffler β β (w * Real.Gamma β * (t - s) ^ β)) :=
    ((Real.hasSum_mittagLeffler hβ β
      (w * Real.Gamma β * (t - s) ^ β)).mul_left ((w * Real.Gamma β) * (t - s) ^ (β - 1))).congr_fun
      fun k ↦ fractionalGronwallTerm_eq_mittagLeffler_term hst k
  rw [fractionalGronwallSeries_def]; exact hsum.tsum_eq

/-- Monotonicity of the fractional Gronwall resolvent series in the nonnegative weight $w$. -/
theorem fractionalGronwallSeries_mono_weight {β w₁ w₂ t s : ℝ}
    (hβ : 0 < β) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) (hst : s ≤ t) :
    fractionalGronwallSeries β w₁ t s ≤ fractionalGronwallSeries β w₂ t s := by
  rw [fractionalGronwallSeries_def, fractionalGronwallSeries_def]
  refine (summable_fractionalGronwallTerm hβ hst).tsum_le_tsum (fun k ↦ ?_)
    (summable_fractionalGronwallTerm hβ hst)
  rw [fractionalGronwallTerm_def, fractionalGronwallTerm_def]
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGkβ : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : (w₁ * Real.Gamma β) ^ (k + 1) ≤ (w₂ * Real.Gamma β) ^ (k + 1) :=
    pow_le_pow_left₀ (mul_nonneg hw₁ hGβ.le) (mul_le_mul_of_nonneg_right hw hGβ.le) _
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hGkβ.le)
    (Real.rpow_nonneg (sub_nonneg.mpr hst) _)

/-- Index-shifted $n \ge 1$ series representation of `MeasureTheory.fractionalGronwallSeries`. -/
theorem fractionalGronwallSeries_eq_tsum_nat_succ (β w t s : ℝ) :
    fractionalGronwallSeries β w t s =
      ∑' n : ℕ, if n = 0 then 0 else
        (w * Real.Gamma β) ^ n / Real.Gamma ((n : ℝ) * β) *
          (t - s) ^ ((n : ℝ) * β - 1) := by
  rw [fractionalGronwallSeries_def]
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 0 else
    (w * Real.Gamma β) ^ n / Real.Gamma ((n : ℝ) * β) * (t - s) ^ ((n : ℝ) * β - 1)
  have hf_succ : (fun k : ℕ ↦ f (k + 1)) = fun k ↦ fractionalGronwallTerm β w k t s := by
    ext k; simp [f, fractionalGronwallTerm_def]
  change ∑' k : ℕ, fractionalGronwallTerm β w k t s = ∑' n : ℕ, f n
  rw [← hf_succ]
  by_cases hs : Summable f
  · rw [hs.tsum_eq_zero_add]; simp [f]
  · have hs' : ¬ Summable (fun k ↦ f (k + 1)) := fun h ↦ hs ((summable_nat_add_iff 1).mp h)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

/-- Commutation of `ENNReal.ofReal` with `fractionalGronwallSeries` for $\beta > 0$, $w \ge 0$,
and $s \le t$. -/
theorem ofReal_fractionalGronwallSeries {β w t s : ℝ} (hβ : 0 < β) (hw : 0 ≤ w) (hst : s ≤ t) :
    ENNReal.ofReal (fractionalGronwallSeries β w t s) =
      ∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β w k t s) := by
  rw [fractionalGronwallSeries_def]
  exact ENNReal.ofReal_tsum_of_nonneg (fractionalGronwallTerm_nonneg hβ hw hst)
    (summable_fractionalGronwallTerm hβ hst)

end ResolventKernel

/-! ### 3. Unconditional Extended-Real Fractional Gronwall Inequality -/

section ENNRealGronwall

private lemma ofReal_pow_mul_Gamma_inv {β w : ℝ} (hβ : 0 < β) (hw : 0 ≤ w) (k : ℕ) :
    ENNReal.ofReal (w * Real.Gamma β) ^ (k + 1) *
        ENNReal.ofReal (Real.Gamma (((k + 1 : ℕ) : ℝ) * β))⁻¹ =
      ENNReal.ofReal ((w * Real.Gamma β) ^ (k + 1) /
        Real.Gamma (((k + 1 : ℕ) : ℝ) * β)) := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  rw [← ENNReal.ofReal_pow (mul_nonneg hw hGβ.le),
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hw hGβ.le) _), div_eq_mul_inv]

private lemma ennreal_fractional_gronwall_iter {β w t : ℝ} {a u : ℝ → ℝ≥0∞}
    (hβ : 0 < β)
    (ha_meas : AEMeasurable a (volume.restrict (Ioc 0 t)))
    (hu_meas : AEMeasurable u (volume.restrict (Ioc 0 t)))
    (hstep : ∀ r ∈ Ioc 0 t,
      u r ≤ a r + ENNReal.ofReal (w * Real.Gamma β) * ennrealRLIntegral β 0 u r) :
    ∀ N : ℕ, ∀ r ∈ Ioc 0 t,
      u r ≤ a r +
        (∑ k ∈ Finset.range N,
          ENNReal.ofReal (w * Real.Gamma β) ^ (k + 1) *
            ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a r) +
        ENNReal.ofReal (w * Real.Gamma β) ^ (N + 1) *
          ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u r := by
  let C : ℝ≥0∞ := ENNReal.ofReal (w * Real.Gamma β)
  intro N
  induction N with
  | zero => intro r hr; simpa [C] using hstep r hr
  | succ N ih =>
    intro r hr
    have hsub : Ioc 0 r ⊆ Ioc 0 t := Ioc_subset_Ioc_right hr.2
    have ha_r := ha_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hu_r := hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hstep_rl : ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u r ≤
        ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 a r +
          C * ennrealRLIntegral (((N + 2 : ℕ) : ℝ) * β) 0 u r := by
      calc ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u r
          ≤ ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0
              (fun s ↦ a s + C * ennrealRLIntegral β 0 u s) r :=
            ennrealRLIntegral_mono fun s hs ↦ hstep s (hsub hs)
        _ = ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 a r +
              C * ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 (ennrealRLIntegral β 0 u) r := by
            rw [ennrealRLIntegral_add ha_r,
              ennrealRLIntegral_const_mul C (aemeasurable_ennrealRLIntegral hu_r)]
        _ = ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 a r +
              C * ennrealRLIntegral (((N + 2 : ℕ) : ℝ) * β) 0 u r := by
            rw [ennrealRLIntegral_comp (by positivity) hβ hu_r,
              show ((N + 1 : ℕ) : ℝ) * β + β = ((N + 2 : ℕ) : ℝ) * β by push_cast; ring]
    calc u r ≤ a r +
            (∑ k ∈ Finset.range N,
              C ^ (k + 1) * ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a r) +
            C ^ (N + 1) * ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u r := ih r hr
      _ ≤ a r +
            (∑ k ∈ Finset.range N,
              C ^ (k + 1) * ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a r) +
            C ^ (N + 1) * (ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 a r +
              C * ennrealRLIntegral (((N + 2 : ℕ) : ℝ) * β) 0 u r) := by gcongr
      _ = a r +
            (∑ k ∈ Finset.range (N + 1),
              C ^ (k + 1) * ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a r) +
            C ^ (N + 2) * ennrealRLIntegral (((N + 2 : ℕ) : ℝ) * β) 0 u r := by
            rw [Finset.sum_range_succ, mul_add, ← mul_assoc, ← pow_succ]; ac_rfl

/-- Unconditional everywhere-pointwise extended-real (`ℝ≥0∞`) fractional Gronwall inequality of
arbitrary order $\beta > 0$ on $[0, b]$. -/
theorem ennreal_fractional_gronwall {β b : ℝ} {a u : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (hβ : 0 < β)
    (ha_meas : AEMeasurable a (volume.restrict (Ioc 0 b)))
    (hu_meas : AEMeasurable u (volume.restrict (Ioc 0 b)))
    (hg_nn : ∀ r ∈ Icc 0 b, 0 ≤ g r)
    (hg_mono : MonotoneOn g (Icc 0 b))
    (hstep : ∀ r ∈ Ioc 0 b,
      u r ≤ a r + ENNReal.ofReal (g r * Real.Gamma β) * ennrealRLIntegral β 0 u r)
    {t : ℝ} (ht : t ∈ Ioc 0 b)
    (hu_fin : ∫⁻ τ in Ioc 0 t, u τ ≠ ⊤) :
    u t ≤ a t + ∫⁻ s in Ioc 0 t,
      (∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s)) * a s := by
  have hsub : Ioc 0 t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
  have ha_t := ha_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hu_t := hu_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw : 0 ≤ g t := hg_nn t (Ioc_subset_Icc_self ht)
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hstep_w : ∀ r ∈ Ioc 0 t,
      u r ≤ a r + ENNReal.ofReal (g t * Real.Gamma β) * ennrealRLIntegral β 0 u r := fun r hr ↦ by
    refine (hstep r (hsub hr)).trans ?_
    gcongr; exact hg_mono (Ioc_subset_Icc_self (hsub hr)) (Ioc_subset_Icc_self ht) hr.2
  have hiter := ennreal_fractional_gronwall_iter hβ ha_t hu_t hstep_w
  have hterm_eq : ∀ k : ℕ,
      ENNReal.ofReal (g t * Real.Gamma β) ^ (k + 1) *
          ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a t =
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s) * a s := by
    intro k
    have hGkβ : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos (by positivity)
    rw [ennrealRLIntegral_def, ← mul_assoc, ofReal_pow_mul_Gamma_inv hβ hw k,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), fractionalGronwallTerm_def]
  have hsum_le : ∀ N : ℕ,
      (∑ k ∈ Finset.range N,
        ENNReal.ofReal (g t * Real.Gamma β) ^ (k + 1) *
          ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a t) ≤
      ∫⁻ s in Ioc 0 t,
        (∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s)) * a s := by
    intro N
    simp_rw [hterm_eq]
    have hm : ∀ k : ℕ, AEMeasurable
        (fun s ↦ ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s) * a s)
        (volume.restrict (Ioc 0 t)) := fun k ↦
      ((((measurable_const.sub measurable_id).pow_const _).const_mul _).ennreal_ofReal
        |>.aemeasurable).mul ha_t
    have htsum_eq : ∑' k : ℕ, ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s) * a s =
        ∫⁻ s in Ioc 0 t,
          (∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s)) * a s := by
      rw [← lintegral_tsum hm]; congr 1 with s; rw [ENNReal.tsum_mul_right]
    rw [← htsum_eq]
    exact sum_le_tsum (Finset.range N)
  have hrem_bound : ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (g t * Real.Gamma β) ^ (N + 1) *
          ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u t ≤
        ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0) * ∫⁻ τ in Ioc 0 t, u τ := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (1 / β))] with N hN
    have hexp_nn : 0 ≤ ((N + 1 : ℕ) : ℝ) * β - 1 := by
      have h1 : 1 / β ≤ (N : ℝ) := (Nat.le_ceil (1 / β)).trans (by exact_mod_cast hN)
      have h2 : 1 ≤ (N : ℝ) * β := by
        calc (1 : ℝ) = (1 / β) * β := by field_simp [hβ.ne']
          _ ≤ (N : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ.le
      have h3 : ((N + 1 : ℕ) : ℝ) * β = (N : ℝ) * β + β := by push_cast; ring
      linarith
    have hGkβ : 0 < Real.Gamma (((N + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos (by positivity)
    rw [ennrealRLIntegral_def, ← mul_assoc, ofReal_pow_mul_Gamma_inv hβ hw N]
    have hle_int : ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal ((t - s) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) * u s ≤
        ENNReal.ofReal ((t - 0) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) * ∫⁻ τ in Ioc 0 t, u τ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hrp : ENNReal.ofReal ((t - s) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) ≤
          ENNReal.ofReal ((t - 0) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (sub_nonneg.mpr hs.2)
          (by linarith [hs.1]) hexp_nn)
      gcongr
    calc ENNReal.ofReal ((g t * Real.Gamma β) ^ (N + 1) / Real.Gamma (((N + 1 : ℕ) : ℝ) * β)) *
            ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) * u s
        ≤ ENNReal.ofReal ((g t * Real.Gamma β) ^ (N + 1) / Real.Gamma (((N + 1 : ℕ) : ℝ) * β)) *
            (ENNReal.ofReal ((t - 0) ^ (((N + 1 : ℕ) : ℝ) * β - 1)) * ∫⁻ τ in Ioc 0 t, u τ) := by
          gcongr
      _ = ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0) * ∫⁻ τ in Ioc 0 t, u τ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), fractionalGronwallTerm_def]
  have hterm_tendsto : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0) * ∫⁻ τ in Ioc 0 t, u τ)
      atTop (𝓝 0) := by
    have h0 := (summable_fractionalGronwallTerm (w := g t) hβ ht.1.le).tendsto_atTop_zero
    have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hu_fin)
  let A : ℝ≥0∞ := a t + ∫⁻ s in Ioc 0 t,
    (∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s)) * a s
  have hle_ev : ∀ᶠ N : ℕ in atTop, u t ≤ A +
      ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0) * ∫⁻ τ in Ioc 0 t, u τ := by
    filter_upwards [hrem_bound] with N hN
    calc u t ≤ a t + (∑ k ∈ Finset.range N, ENNReal.ofReal (g t * Real.Gamma β) ^ (k + 1) *
              ennrealRLIntegral (((k + 1 : ℕ) : ℝ) * β) 0 a t) +
            ENNReal.ofReal (g t * Real.Gamma β) ^ (N + 1) *
              ennrealRLIntegral (((N + 1 : ℕ) : ℝ) * β) 0 u t := hiter N t ⟨ht.1, le_rfl⟩
      _ ≤ A + ENNReal.ofReal (fractionalGronwallTerm β (g t) N t 0) * ∫⁻ τ in Ioc 0 t, u τ := by
          have hs := hsum_le N; dsimp only [A]; gcongr
  exact ge_of_tendsto (by simpa using tendsto_const_nhds.add hterm_tendsto) hle_ev

end ENNRealGronwall

/-! ### 4. Real Bochner Fractional Gronwall Inequalities -/

section RealBochnerGronwall

/-- For $\beta > 0$, $t \ge 0$, any real weight $w$, and any `IntervalIntegrable` function $a$ on
$[0, t]$, if all finitely many singular modes $(k + 1)\beta < 1$ are interval-integrable against
$a$ on $[0, t]$, then $s \mapsto \mathrm{fractionalGronwallSeries}\,\beta\,w\,t\,s \cdot a(s)$ is
interval-integrable on $[0, t]$. -/
theorem intervalIntegrable_fractionalGronwallSeries_mul {β t : ℝ} (w : ℝ) {a : ℝ → ℝ}
    (hβ : 0 < β) (ht : 0 ≤ t)
    (ha_int : IntervalIntegrable a volume 0 t)
    (ha_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * β < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) volume 0 t) :
    IntervalIntegrable (fun s ↦ fractionalGronwallSeries β w t s * a s) volume 0 t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact IntervalIntegrable.refl
  · let N : ℕ := Nat.ceil (1 / β)
    have htail_exp : ∀ m : ℕ, 0 ≤ ((m + N + 1 : ℕ) : ℝ) * β - 1 := fun m ↦ by
      have h1 : 1 / β ≤ (N : ℝ) := Nat.le_ceil (1 / β)
      have h2 : 1 ≤ (N : ℝ) * β := by
        calc (1 : ℝ) = (1 / β) * β := by field_simp [hβ.ne']
          _ ≤ (N : ℝ) * β := mul_le_mul_of_nonneg_right h1 hβ.le
      have h3 : ((m + N + 1 : ℕ) : ℝ) * β = (m : ℝ) * β + (N : ℝ) * β + β := by push_cast; ring
      have hm : 0 ≤ (m : ℝ) * β := by positivity
      linarith
    have hhead : IntervalIntegrable
        (fun s ↦ (∑ k ∈ Finset.range N, fractionalGronwallTerm β w k t s) * a s) volume 0 t := by
      have hrewrite : (fun s ↦ (∑ k ∈ Finset.range N, fractionalGronwallTerm β w k t s) * a s) =
          ∑ k ∈ Finset.range N, fun s ↦ fractionalGronwallTerm β w k t s * a s := by
        ext s; simp [Finset.sum_mul]
      rw [hrewrite]
      refine IntervalIntegrable.sum (Finset.range N) fun k _ ↦ ?_
      have hfactor : (fun s ↦ fractionalGronwallTerm β w k t s * a s) =
          fun s ↦ ((w * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β)) *
            ((t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) := by
        ext s; rw [fractionalGronwallTerm_def]; ring
      rw [hfactor]
      refine IntervalIntegrable.const_mul ?_ _
      by_cases hlt : ((k + 1 : ℕ) : ℝ) * β < 1
      · exact ha_sing k hlt
      · push Not at hlt
        exact ha_int.continuousOn_mul
          ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith))
    let tail : ℝ → ℝ := fun s ↦ ∑' m : ℕ, fractionalGronwallTerm β w (m + N) t s
    let C : ℝ := ∑' m : ℕ, fractionalGronwallTerm β |w| (m + N) t 0
    have hC_sum : Summable fun m : ℕ ↦ fractionalGronwallTerm β |w| (m + N) t 0 :=
      (summable_fractionalGronwallTerm hβ ht_pos.le).comp_injective (add_left_injective N)
    have htail_meas : Measurable tail :=
      Measurable.tsum fun _ ↦
        measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)
    have htail_int : IntervalIntegrable (fun s ↦ tail s * a s) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
      have ha_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp ha_int
      refine (ha_on.norm.const_mul C).mono'
        (htail_meas.aestronglyMeasurable.mul ha_on.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hterm_norm : ∀ m : ℕ, ‖fractionalGronwallTerm β w (m + N) t s‖ ≤
          fractionalGronwallTerm β |w| (m + N) t 0 := fun m ↦ by
        rw [fractionalGronwallTerm_def, fractionalGronwallTerm_def, Real.norm_eq_abs, abs_mul,
          abs_div, abs_pow, abs_mul, abs_of_pos (Real.Gamma_pos_of_pos hβ),
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity)),
          abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1]) (htail_exp m))
          (by positivity)
      have hsm : Summable fun m : ℕ ↦ ‖fractionalGronwallTerm β w (m + N) t s‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm hC_sum
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((norm_tsum_le_tsum_norm hsm).trans (hsm.tsum_le_tsum hterm_norm hC_sum)) (norm_nonneg _)
    refine (hhead.add htail_int).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht_pos.le] at hs
    have hsplit := (summable_fractionalGronwallTerm (w := w) hβ hs.2).sum_add_tsum_nat_add N
    dsimp only [tail]; rw [← add_mul, hsplit, ← fractionalGronwallSeries_def]

private lemma ofReal_step_of_bochner_step {β r gr : ℝ} {a u : ℝ → ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hgr : 0 ≤ gr) (ha_nn : 0 ≤ a r)
    (hu_int : IntegrableOn u (Ioc 0 r) volume) (hu_nn : ∀ s ∈ Ioc 0 r, 0 ≤ u s)
    (hstep : u r ≤ a r + gr * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s) :
    ENNReal.ofReal (u r) ≤ ENNReal.ofReal (a r) +
      ENNReal.ofReal (gr * Real.Gamma β) *
        ennrealRLIntegral β 0 (fun s ↦ ENNReal.ofReal (u s)) r := by
  rcases hgr.eq_or_lt with rfl | hgr_pos
  · simp only [zero_mul, ENNReal.ofReal_zero, add_zero] at hstep ⊢
    exact ENNReal.ofReal_le_ofReal hstep
  · have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    by_cases hconv : IntegrableOn (fun s ↦ (r - s) ^ (β - 1) * u s) (Ioc 0 r) volume
    · have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun s ↦ (r - s) ^ (β - 1) * u s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (hu_nn s hs)
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
        rw [intervalIntegral.integral_of_le hr.le]
        exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (hu_nn s hs)
      have hrl_eq : ENNReal.ofReal (gr * Real.Gamma β) *
          ennrealRLIntegral β 0 (fun s ↦ ENNReal.ofReal (u s)) r =
          ENNReal.ofReal (gr * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s) := by
        rw [ennrealRLIntegral_def, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hgr_pos.le hGβ.le),
          mul_assoc, mul_inv_cancel₀ hGβ.ne', mul_one,
          intervalIntegral.integral_of_le hr.le, ENNReal.ofReal_mul hgr_pos.le,
          ofReal_integral_eq_lintegral_ofReal hconv hnn_ae]
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          (ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).symm
      rw [hrl_eq, ← ENNReal.ofReal_add ha_nn (mul_nonneg hgr_pos.le hint_nn)]
      exact ENNReal.ofReal_le_ofReal hstep
    · have hmeas : AEStronglyMeasurable (fun s ↦ (r - s) ^ (β - 1) * u s)
          (volume.restrict (Ioc 0 r)) :=
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable.mul
          hu_int.aestronglyMeasurable
      have htop : ∫⁻ s in Ioc 0 r,
          ENNReal.ofReal ((r - s) ^ (β - 1)) * ENNReal.ofReal (u s) = ⊤ := by
        by_contra hne_top; apply hconv; refine ⟨hmeas, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine (lintegral_congr_ae ?_).trans_lt (lt_top_iff_ne_top.mpr hne_top)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
          Real.eNorm_eq_ofReal (hu_nn s hs)]
      rw [ennrealRLIntegral_def, htop,
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hGβ)),
        ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hgr_pos hGβ)), add_top]
      exact le_top

private lemma real_fractional_gronwall_Ioc {β b : ℝ} {a u g : ℝ → ℝ}
    (hβ : 0 < β) (ha_nn : ∀ s ∈ Ioc 0 b, 0 ≤ a s) (hu_nn : ∀ s ∈ Ioc 0 b, 0 ≤ u s)
    (ha_int : IntervalIntegrable a volume 0 b) (hu_int : IntervalIntegrable u volume 0 b)
    (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc 0 b))
    (hstep : ∀ r ∈ Ioc 0 b, u r ≤ a r + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s)
    {t : ℝ} (ht : t ∈ Ioc 0 b)
    (ha_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * β < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) volume 0 t) :
    u t ≤ a t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
  have hb_nn : 0 ≤ b := ht.1.le.trans ht.2
  have ha_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_nn).mp ha_int
  have hu_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_nn).mp hu_int
  have hsub : Ioc 0 t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
  have hu_fin : ∫⁻ τ in Ioc 0 t, ENNReal.ofReal (u τ) ≠ ⊤ := by
    have hu_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hu_nn s (hsub hs)
    rw [← ofReal_integral_eq_lintegral_ofReal (hu_on.mono_set hsub) hu_ae]
    exact ENNReal.ofReal_ne_top
  have henn := ennreal_fractional_gronwall hβ
    ha_on.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hu_on.aestronglyMeasurable.aemeasurable.ennreal_ofReal hg_nn hg_mono
    (fun r hr ↦ ofReal_step_of_bochner_step hβ hr.1 (hg_nn r (Ioc_subset_Icc_self hr))
      (ha_nn r hr) (hu_on.mono_set (Ioc_subset_Ioc_right hr.2))
      (fun s hs ↦ hu_nn s ⟨hs.1, hs.2.trans hr.2⟩) (hstep r hr)) ht hu_fin
  have hgt_nn : 0 ≤ g t := hg_nn t (Ioc_subset_Icc_self ht)
  have hser_int : IntegrableOn (fun s ↦ fractionalGronwallSeries β (g t) t s * a s)
      (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp
      (intervalIntegrable_fractionalGronwallSeries_mul (g t) hβ ht.1.le
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr (ha_on.mono_set hsub)) ha_sing)
  have hser_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)]
      fun s ↦ fractionalGronwallSeries β (g t) t s * a s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (fractionalGronwallSeries_nonneg hβ hgt_nn hs.2) (ha_nn s (hsub hs))
  have hlint_eq : ∫⁻ s in Ioc 0 t,
      (∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β (g t) k t s)) * ENNReal.ofReal (a s) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s) := by
    rw [intervalIntegral.integral_of_le ht.1.le,
      ofReal_integral_eq_lintegral_ofReal hser_int hser_nn]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [← ofReal_fractionalGronwallSeries hβ hgt_nn hs.2,
        ← ENNReal.ofReal_mul (fractionalGronwallSeries_nonneg hβ hgt_nn hs.2)]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
    rw [intervalIntegral.integral_of_le ht.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (fractionalGronwallSeries_nonneg hβ hgt_nn hs.2) (ha_nn s (hsub hs))
  rw [hlint_eq, ← ENNReal.ofReal_add (ha_nn t ht) hint_nn] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (ha_nn t ht) hint_nn)).mp henn

/-- Everywhere-pointwise real Bochner-integral fractional Gronwall inequality on $[0, b]$ under
finite-singular-mode integrability at $t \in [0, b]$. -/
theorem fractional_gronwall_Icc_of_intervalIntegrable {β b : ℝ} {a u g : ℝ → ℝ}
    (hβ : 0 < β)
    (ha_nn : ∀ s ∈ Ioc 0 b, 0 ≤ a s)
    (hu_nn : ∀ s ∈ Ioc 0 b, 0 ≤ u s)
    (ha_int : IntervalIntegrable a volume 0 b)
    (hu_int : IntervalIntegrable u volume 0 b)
    (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hg_mono : MonotoneOn g (Icc 0 b))
    (h0 : u 0 ≤ a 0)
    (hstep : ∀ r ∈ Ioc 0 b,
      u r ≤ a r + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc 0 b)
    (ha_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * β < 1 →
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) volume 0 t) :
    u t ≤ a t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using h0
  · exact real_fractional_gronwall_Ioc hβ ha_nn hu_nn ha_int hu_int hg_nn hg_mono hstep
      ⟨ht_pos, ht.2⟩ ha_sing

private lemma ae_intervalIntegrable_sub_rpow_mul {α b : ℝ} {a : ℝ → ℝ}
    (hα : 0 < α) (ha : IntegrableOn a (Ioc 0 b) volume) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 b),
      IntervalIntegrable (fun s ↦ (t - s) ^ (α - 1) * a s) volume 0 t := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  have hae_enorm : AEMeasurable (fun s ↦ ‖a s‖ₑ) (volume.restrict (Ioc 0 b)) :=
    ha.aestronglyMeasurable.eNorm
  let v : ℝ → ℝ≥0∞ := hae_enorm.mk (fun s ↦ ‖a s‖ₑ)
  have hv_meas : Measurable v := hae_enorm.measurable_mk
  have hv_ae : (fun s ↦ ‖a s‖ₑ) =ᵐ[volume.restrict (Ioc 0 b)] v := hae_enorm.ae_eq_mk
  let K : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1)) * v p.2
  have hK_meas : Measurable K :=
    ((((measurable_fst.sub measurable_snd).pow_const (α - 1)).ennreal_ofReal).mul
      (hv_meas.comp measurable_snd)).indicator hS
  have hinner_s : ∀ s ∈ Ioc 0 b,
      ∫⁻ t in Ioc 0 b, K (t, s) ≤ ENNReal.ofReal (b ^ α / α) * v s := by
    intro s hs
    have hcongr : ∫⁻ t in Ioc 0 b, K (t, s) =
        ∫⁻ t in Ioc s b, ENNReal.ofReal ((t - s) ^ (α - 1)) * v s := by
      have h1 : ∫⁻ t in Ioc 0 b, K (t, s) =
          ∫⁻ t in Ioc 0 b, (Ioc s b).indicator
            (fun t ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * v s) t := by
        refine lintegral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ s := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht hts
        by_cases hst : s ≤ t
        · simp [K, S, hst,
            indicator_of_mem (show t ∈ Ioc s b from ⟨lt_of_le_of_ne hst hts.symm, ht.2⟩)]
        · simp [K, S, hst, show t ∉ Ioc s b from fun h ↦ hst h.1.le]
      rw [h1, lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left hs.1.le)]
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) :=
      ((measurable_id.sub measurable_const).pow_const (α - 1)).ennreal_ofReal
    have hpow_int : ∫⁻ t in Ioc s b, ENNReal.ofReal ((t - s) ^ (α - 1)) =
        ENNReal.ofReal ((b - s) ^ α / α) := by
      have hi1 : IntegrableOn (fun t : ℝ ↦ (t - s) ^ (α - 1)) (Ioc s b) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b - s)
          (by linarith)).comp_sub_right s
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc s b)] fun t ↦ (t - s) ^ (α - 1) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg (sub_nonneg.mpr ht.1.le) _
      rw [← ofReal_integral_eq_lintegral_ofReal hi1 hnn, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (α - 1)) s, sub_self,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
    rw [hcongr, lintegral_mul_const _ hm, hpow_int]
    have hle : (b - s) ^ α / α ≤ b ^ α / α := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (sub_nonneg.mpr hs.2) (by linarith [hs.1]) hα.le) hα.le
    gcongr
  have hfin : ∫⁻ t in Ioc 0 b, ∫⁻ s in Ioc 0 b, K (t, s) < ⊤ := by
    have hswap : ∫⁻ t in Ioc 0 b, ∫⁻ s in Ioc 0 b, K (t, s) =
        ∫⁻ s in Ioc 0 b, ∫⁻ t in Ioc 0 b, K (t, s) :=
      lintegral_lintegral_swap (f := Function.curry K) hK_meas.aemeasurable
    rw [hswap]
    have hle : ∫⁻ s in Ioc 0 b, ∫⁻ t in Ioc 0 b, K (t, s) ≤
        ENNReal.ofReal (b ^ α / α) * ∫⁻ s in Ioc 0 b, ‖a s‖ₑ := by
      calc ∫⁻ s in Ioc 0 b, ∫⁻ t in Ioc 0 b, K (t, s)
          ≤ ∫⁻ s in Ioc 0 b, ENNReal.ofReal (b ^ α / α) * v s := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hinner_s s hs
        _ = ENNReal.ofReal (b ^ α / α) * ∫⁻ s in Ioc 0 b, ‖a s‖ₑ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr_ae hv_ae.symm]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha.2)
  filter_upwards [ae_lt_top hK_meas.lintegral_prod_right' hfin.ne,
    ae_restrict_mem measurableSet_Ioc] with t ht_lt ht
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
  have hsub : Ioc 0 t ⊆ Ioc 0 b := Ioc_subset_Ioc_right ht.2
  refine ⟨(((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable).mul
    (ha.mono_set hsub).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hslice_eq : ∫⁻ s in Ioc 0 t, ‖(t - s) ^ (α - 1) * a s‖ₑ = ∫⁻ s in Ioc 0 b, K (t, s) := by
    have h1 : ∫⁻ s in Ioc 0 b, K (t, s) =
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (α - 1)) * v s := by
      have h2 : ∫⁻ s in Ioc 0 b, K (t, s) = ∫⁻ s in Ioc 0 b, (Ioc 0 t).indicator
          (fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * v s) s :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          by_cases hst : s ≤ t
          · simp [K, S, hst, indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs.1, hst⟩)]
          · simp [K, S, hst, show s ∉ Ioc 0 t from fun h ↦ hst h.2]
      rw [h2, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hsub]
    rw [h1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub hv_ae] with s hs hsv
    rw [eNorm_mul, Real.eNorm_eq_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _), hsv]
  rw [hslice_eq]; exact ht_lt

private lemma ae_restrict_Ico_of_forall_Ioc_compact {T : ℝ} {P : ℝ → Prop}
    (hP : ∀ b ∈ Ioo 0 T, ∀ᵐ t ∂volume.restrict (Ioc 0 b), P t) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T), P t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ico_eq_empty_of_le hT, Measure.restrict_empty]; simp
  · let b : ℕ → ℝ := fun n ↦ T - T / ((n : ℝ) + 2)
    have hb_mem : ∀ n : ℕ, b n ∈ Ioo 0 T := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_lt : T / ((n : ℝ) + 2) < T := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self T (div_pos hT (by positivity))⟩
    have hunion : Ioo 0 T = ⋃ n : ℕ, Ioc 0 (b n) := by
      ext t; simp only [mem_Ioo, mem_iUnion, mem_Ioc]
      refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨n, ht0, htb⟩ ↦ ⟨ht0, htb.trans_lt (hb_mem n).2⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (T / (T - t))
      refine ⟨n, ht0, ?_⟩
      have hpos : 0 < T - t := sub_pos.mpr htT
      have h2 : T < (n : ℝ) * (T - t) := (div_lt_iff₀ hpos).mp hn
      have h1 : T / ((n : ℝ) + 2) < T - t := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      dsimp only [b]; linarith
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Ioo 0 T), P t := by
      rw [hunion, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc)]
      have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Ioc 0 (b n) → P t :=
        ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mp (hP (b n) (hb_mem n))
      filter_upwards [hall] with t ht hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem; exact ht n hn
    rwa [← restrict_Ioo_eq_restrict_Ico]

/-- For $\beta > 0$ and any function $a$ locally integrable on $[0, T)$, for almost every
$t \in [0, T)$ the resolvent convolution integrand
$s \mapsto \mathrm{fractionalGronwallSeries}\,\beta\,(g\,t)\,t\,s \cdot a(s)$ is
interval-integrable on $[0, t]$. -/
theorem ae_intervalIntegrable_fractionalGronwallSeries_mul_Ico {β T : ℝ} (g : ℝ → ℝ)
    {a : ℝ → ℝ} (hβ : 0 < β) (ha_loc : LocallyIntegrableOn a (Ico 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T),
      IntervalIntegrable (fun s ↦ fractionalGronwallSeries β (g t) t s * a s) volume 0 t := by
  refine ae_restrict_Ico_of_forall_Ioc_compact fun b hb ↦ ?_
  have hsub : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩
  have ha_on : IntegrableOn a (Ioc 0 b) volume :=
    (ha_loc.integrableOn_compact_subset hsub isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hae_all : ∀ᵐ t ∂volume.restrict (Ioc 0 b), ∀ k : ℕ,
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a s) volume 0 t :=
    ae_all_iff.mpr fun k ↦ ae_intervalIntegrable_sub_rpow_mul (by positivity) ha_on
  filter_upwards [hae_all, ae_restrict_mem measurableSet_Ioc] with t ht_all ht
  exact intervalIntegrable_fractionalGronwallSeries_mul (g t) hβ ht.1.le
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
      (ha_on.mono_set (Ioc_subset_Ioc_right ht.2))) (fun k _ ↦ ht_all k)

/-- Unconditional almost-everywhere real Bochner-integral fractional Gronwall inequality on
$[0, T)$ for locally integrable functions $a, u \in L^1_{\mathrm{loc}}[0, T)$. -/
theorem ae_fractional_gronwall_Ico {β T : ℝ} {a u g : ℝ → ℝ}
    (hβ : 0 < β)
    (ha_loc : LocallyIntegrableOn a (Ico 0 T) volume)
    (hu_loc : LocallyIntegrableOn u (Ico 0 T) volume)
    (ha_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ico 0 T)] u)
    (hg_nn : ∀ t ∈ Ico 0 T, 0 ≤ g t)
    (hg_mono : MonotoneOn g (Ico 0 T))
    (hstep : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      u t ≤ a t + g t * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T),
      u t ≤ a t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
  refine ae_restrict_Ico_of_forall_Ioc_compact fun b hb ↦ ?_
  have hsub_cc : Icc 0 b ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hb.2⟩
  have hsub_oc : Ioc 0 b ⊆ Ico 0 T := Ioc_subset_Icc_self.trans hsub_cc
  have ha_on : IntegrableOn a (Ioc 0 b) volume :=
    (ha_loc.integrableOn_compact_subset hsub_cc isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hu_on : IntegrableOn u (Ioc 0 b) volume :=
    (hu_loc.integrableOn_compact_subset hsub_cc isCompact_Icc).mono_set Ioc_subset_Icc_self
  classical
  let good : Set ℝ := {r | 0 ≤ a r ∧ 0 ≤ u r ∧
    u r ≤ a r + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s}
  have hgood_ae : ∀ᵐ r ∂volume.restrict (Ioc 0 b), r ∈ good := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oc ha_nn,
      ae_restrict_of_ae_restrict_of_subset hsub_oc hu_nn,
      ae_restrict_of_ae_restrict_of_subset hsub_oc hstep] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  let a' : ℝ → ℝ := fun r ↦ if r ∈ good then a r else 0
  let u' : ℝ → ℝ := fun r ↦ if r ∈ good then u r else 0
  have ha'_ae : a' =ᵐ[volume.restrict (Ioc 0 b)] a := by
    filter_upwards [hgood_ae] with r hr; simp [a', hr]
  have hu'_ae : u' =ᵐ[volume.restrict (Ioc 0 b)] u := by
    filter_upwards [hgood_ae] with r hr; simp [u', hr]
  have ha'_on : IntegrableOn a' (Ioc 0 b) volume := ha_on.congr_fun_ae ha'_ae.symm
  have hu'_on : IntegrableOn u' (Ioc 0 b) volume := hu_on.congr_fun_ae hu'_ae.symm
  have ha'_nn : ∀ r ∈ Ioc 0 b, 0 ≤ a' r := fun r _ ↦ by
    dsimp only [a']; split_ifs with h <;> [exact h.1; exact le_rfl]
  have hu'_nn : ∀ r ∈ Ioc 0 b, 0 ≤ u' r := fun r _ ↦ by
    dsimp only [u']; split_ifs with h <;> [exact h.2.1; exact le_rfl]
  have hstep' : ∀ r ∈ Ioc 0 b,
      u' r ≤ a' r + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u' s := by
    intro r hr
    have hint_eq : ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u' s =
        ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
      rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hr.2) hu'_ae]
        with s hs; rw [hs]
    dsimp only [a', u']
    split_ifs with h
    · rw [hint_eq]; exact h.2.2
    · rw [zero_add]
      refine mul_nonneg (hg_nn r (hsub_oc hr)) ?_
      rw [intervalIntegral.integral_of_le hr.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
          (hu'_nn s ⟨hs.1, hs.2.trans hr.2⟩)
  have hae_sing : ∀ᵐ t ∂volume.restrict (Ioc 0 b), ∀ k : ℕ,
      IntervalIntegrable (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * a' s) volume 0 t :=
    ae_all_iff.mpr fun k ↦ ae_intervalIntegrable_sub_rpow_mul (by positivity) ha'_on
  filter_upwards [hgood_ae, hae_sing, ae_restrict_mem measurableSet_Ioc] with t ht_good ht_sing ht
  have hbound := real_fractional_gronwall_Ioc hβ ha'_nn hu'_nn
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mpr ha'_on)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mpr hu'_on)
    (fun s hs ↦ hg_nn s (hsub_cc hs)) (hg_mono.mono hsub_cc) hstep' ht (fun k _ ↦ ht_sing k)
  have hint_eq : ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a' s =
      ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) ha'_ae]
      with s hs; rw [hs]
  rw [hint_eq] at hbound; simpa [a', u', ht_good] using hbound

/-- Unconditional almost-everywhere real Bochner-integral fractional Gronwall inequality on the
ray $[0, \infty)$ for locally integrable functions $a, u \in L^1_{\mathrm{loc}}[0, \infty)$. -/
theorem ae_fractional_gronwall_Ici {β : ℝ} {a u g : ℝ → ℝ}
    (hβ : 0 < β)
    (ha_loc : LocallyIntegrableOn a (Ici 0) volume)
    (hu_loc : LocallyIntegrableOn u (Ici 0) volume)
    (ha_nn : 0 ≤ᵐ[volume.restrict (Ici 0)] a)
    (hu_nn : 0 ≤ᵐ[volume.restrict (Ici 0)] u)
    (hg_nn : ∀ t ∈ Ici 0, 0 ≤ g t)
    (hg_mono : MonotoneOn g (Ici 0))
    (hstep : ∀ᵐ t ∂volume.restrict (Ici 0),
      u t ≤ a t + g t * ∫ s in (0 : ℝ)..t, (t - s) ^ (β - 1) * u s) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      u t ≤ a t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s := by
  have hunion : Ici (0 : ℝ) = ⋃ n : ℕ, Ico 0 ((n + 1 : ℕ) : ℝ) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Ico]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht, _⟩ ↦ ht⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, hn.trans (by exact_mod_cast Nat.lt_succ_self n)⟩
  rw [hunion, ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ico)]
  have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Ico 0 ((n + 1 : ℕ) : ℝ) →
      u t ≤ a t + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * a s :=
    ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Ico).mp <|
      ae_fractional_gronwall_Ico hβ (ha_loc.mono_set Ico_subset_Ici_self)
        (hu_loc.mono_set Ico_subset_Ici_self)
        (ae_restrict_of_ae_restrict_of_subset Ico_subset_Ici_self ha_nn)
        (ae_restrict_of_ae_restrict_of_subset Ico_subset_Ici_self hu_nn)
        (fun t ht ↦ hg_nn t ht.1) (hg_mono.mono Ico_subset_Ici_self)
        (ae_restrict_of_ae_restrict_of_subset Ico_subset_Ici_self hstep)
  filter_upwards [hall] with t ht hmem
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem; exact ht n hn

end RealBochnerGronwall

/-! ### 5. Power-Forcing Mittag–Leffler Evaluation and Monotonicity -/

section PowerForcingMittagLeffler

/-- Monotonicity of `Real.mittagLeffler α β` on $[0, \infty)$ for $\alpha > 0$ and $\beta > 0$. -/
theorem mittagLeffler_mono_of_nonneg {α β x y : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLeffler α β x ≤ Real.mittagLeffler α β y := by
  have hx_sum := Real.hasSum_mittagLeffler hα β x
  have hy_sum := Real.hasSum_mittagLeffler hα β y
  rw [← hx_sum.tsum_eq, ← hy_sum.tsum_eq]
  refine hx_sum.summable.tsum_le_tsum (fun n ↦ ?_) hy_sum.summable
  have hG : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n) hG.le

/-- Exact Mittag–Leffler evaluation of the fractional Gronwall resolvent against $s^{\gamma - 1}$:
for $\beta > 0$, $\gamma > 0$, $w \ge 0$, and $t > 0$,
$t^{\gamma - 1} + \int_0^t R_{\beta, w}(t, s)\,s^{\gamma - 1}\,\mathrm{d}s
= \Gamma(\gamma) t^{\gamma - 1} E_{\beta, \gamma}(w \Gamma(\beta) t^\beta)$. -/
theorem integral_fractionalGronwallSeries_mul_rpow {β γ w t : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hw : 0 ≤ w) (ht : 0 < t) :
    t ^ (γ - 1) + ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β w t s * s ^ (γ - 1) =
      Real.Gamma γ * t ^ (γ - 1) * Real.mittagLeffler β γ (w * Real.Gamma β * t ^ β) := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  let z : ℝ := w * Real.Gamma β * t ^ β
  have hz : 0 ≤ z := by positivity
  have hterm_int : ∀ k : ℕ,
      ∫⁻ s in Ioc 0 t, ENNReal.ofReal (fractionalGronwallTerm β w k t s * s ^ (γ - 1)) =
        ENNReal.ofReal (Real.Gamma γ * t ^ (γ - 1) *
          (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ))) := by
    intro k
    have hkβ : 0 < ((k + 1 : ℕ) : ℝ) * β := by positivity
    have hGkβ : 0 < Real.Gamma (((k + 1 : ℕ) : ℝ) * β) := Real.Gamma_pos_of_pos hkβ
    have hrew : ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (fractionalGronwallTerm β w k t s * s ^ (γ - 1)) =
        ENNReal.ofReal ((w * Real.Gamma β) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * β)) *
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal ((t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1)) *
            ENNReal.ofReal ((s - 0) ^ (γ - 1)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [sub_zero, fractionalGronwallTerm_def,
          ENNReal.ofReal_mul (mul_nonneg (by positivity)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)),
          ENNReal.ofReal_mul (by positivity), mul_assoc]
    rw [hrew, lintegral_sub_rpow_mul_sub_rpow hkβ hγ ht, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [sub_zero]
    have hpow : t ^ (((k + 1 : ℕ) : ℝ) * β + γ - 1) = t ^ (γ - 1) * (t ^ β) ^ (k + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) * β + γ - 1 = (γ - 1) + ((k + 1 : ℕ) : ℝ) * β by ring,
        Real.rpow_add ht, mul_comm ((k + 1 : ℕ) : ℝ) β, Real.rpow_mul ht.le, Real.rpow_natCast]
    rw [hpow, show ((k + 1 : ℕ) : ℝ) * β + γ = β * ((k + 1 : ℕ) : ℝ) + γ by ring]
    dsimp only [z]; field_simp [hGkβ.ne']; rw [mul_pow, mul_pow]; ring
  have hml_sum := (Real.hasSum_mittagLeffler hβ γ z).summable
  have htail_sum : Summable fun k : ℕ ↦
      Real.Gamma γ * t ^ (γ - 1) * (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ)) :=
    (hml_sum.comp_injective (add_left_injective 1)).mul_left _
  have htail_nn : ∀ k : ℕ, 0 ≤ Real.Gamma γ * t ^ (γ - 1) *
      (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ)) := fun k ↦ by
    have hG : 0 < Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hlint : ∫⁻ s in Ioc 0 t,
      ENNReal.ofReal (fractionalGronwallSeries β w t s * s ^ (γ - 1)) =
      ENNReal.ofReal (∑' k : ℕ, Real.Gamma γ * t ^ (γ - 1) *
        (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ))) := by
    have h1 : ∫⁻ s in Ioc 0 t,
        ENNReal.ofReal (fractionalGronwallSeries β w t s * s ^ (γ - 1)) =
        ∫⁻ s in Ioc 0 t,
          ∑' k : ℕ, ENNReal.ofReal (fractionalGronwallTerm β w k t s * s ^ (γ - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [ENNReal.ofReal_mul (fractionalGronwallSeries_nonneg hβ hw hs.2),
          ofReal_fractionalGronwallSeries hβ hw hs.2, ← ENNReal.tsum_mul_right]
        congr 1 with k
        rw [← ENNReal.ofReal_mul (fractionalGronwallTerm_nonneg hβ hw hs.2 k)]
    have hm : ∀ k : ℕ, AEMeasurable
        (fun s : ℝ ↦ ENNReal.ofReal (fractionalGronwallTerm β w k t s * s ^ (γ - 1)))
        (volume.restrict (Ioc 0 t)) := fun k ↦
      (((measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
        (measurable_id.pow_const _)).ennreal_ofReal).aemeasurable
    rw [h1, lintegral_tsum hm]; simp_rw [hterm_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg htail_nn htail_sum]
  have hmeas_ser : Measurable fun s : ℝ ↦ fractionalGronwallSeries β w t s * s ^ (γ - 1) :=
    (Measurable.tsum fun k ↦
      measurable_const.mul ((measurable_const.sub measurable_id).pow_const _)).mul
      (measurable_id.pow_const _)
  have hint_ser : IntegrableOn (fun s : ℝ ↦ fractionalGronwallSeries β w t s * s ^ (γ - 1))
      (Ioc 0 t) volume := by
    refine ⟨hmeas_ser.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∫⁻ s in Ioc 0 t, ‖fractionalGronwallSeries β w t s * s ^ (γ - 1)‖ₑ =
        ∫⁻ s in Ioc 0 t, ENNReal.ofReal (fractionalGronwallSeries β w t s * s ^ (γ - 1)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        Real.eNorm_eq_ofReal (mul_nonneg (fractionalGronwallSeries_nonneg hβ hw hs.2)
          (Real.rpow_nonneg hs.1.le _))
    rw [heq, hlint]; exact ENNReal.ofReal_lt_top
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioc 0 t)]
      fun s : ℝ ↦ fractionalGronwallSeries β w t s * s ^ (γ - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (fractionalGronwallSeries_nonneg hβ hw hs.2) (Real.rpow_nonneg hs.1.le _)
  have hint_val : ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β w t s * s ^ (γ - 1) =
      ∑' k : ℕ, Real.Gamma γ * t ^ (γ - 1) *
        (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ)) := by
    rw [intervalIntegral.integral_of_le ht.le]
    have hof : ENNReal.ofReal (∫ s in Ioc 0 t,
        fractionalGronwallSeries β w t s * s ^ (γ - 1)) =
        ENNReal.ofReal (∑' k : ℕ, Real.Gamma γ * t ^ (γ - 1) *
          (z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ))) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_ser hnn_ae, hlint]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (fractionalGronwallSeries_nonneg hβ hw hs.2) (Real.rpow_nonneg hs.1.le _))
      (tsum_nonneg htail_nn)).mp hof
  have hml_shift : Real.mittagLeffler β γ z = (Real.Gamma γ)⁻¹ +
      ∑' k : ℕ, z ^ (k + 1) / Real.Gamma (β * ((k + 1 : ℕ) : ℝ) + γ) := by
    rw [← (Real.hasSum_mittagLeffler hβ γ z).tsum_eq, hml_sum.tsum_eq_zero_add]; simp [one_div]
  rw [hint_val, tsum_mul_left, hml_shift, mul_add]
  have h0 : Real.Gamma γ * t ^ (γ - 1) * (Real.Gamma γ)⁻¹ = t ^ (γ - 1) := by field_simp [hGγ.ne']
  rw [h0]

/-- Power-forcing Mittag–Leffler specialization of the fractional Gronwall inequality: for
$\beta > 0$, $\gamma > 0$, $c \ge 0$, nonnegative interval-integrable $u$ on $[0, b]$, nonnegative
nondecreasing $g$ on $[0, b]$ with $g(t) \le w$, and
$u(r) \le c r^{\gamma - 1} + g(r) \int_0^r (r - s)^{\beta - 1} u(s)\,\mathrm{d}s$ on $(0, b]$,
every $t \in (0, b]$ satisfies
$u(t) \le c \Gamma(\gamma) t^{\gamma - 1} E_{\beta, \gamma}(w \Gamma(\beta) t^\beta)$. -/
theorem fractional_gronwall_rpow_mittagLeffler {β γ b c w : ℝ} {u g : ℝ → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 ≤ c)
    (hu_nn : ∀ s ∈ Ioc 0 b, 0 ≤ u s)
    (hu_int : IntervalIntegrable u volume 0 b)
    (hg_nn : ∀ s ∈ Icc 0 b, 0 ≤ g s)
    (hg_mono : MonotoneOn g (Icc 0 b))
    (hstep : ∀ r ∈ Ioc 0 b,
      u r ≤ c * r ^ (γ - 1) + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s)
    {t : ℝ} (ht : t ∈ Ioc 0 b) (hg_le : g t ≤ w) :
    u t ≤ c * Real.Gamma γ * t ^ (γ - 1) *
      Real.mittagLeffler β γ (w * Real.Gamma β * t ^ β) := by
  have ht_pos : 0 < t := ht.1
  have ha_int : IntervalIntegrable (fun s : ℝ ↦ c * s ^ (γ - 1)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
  have ha_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * β < 1 →
      IntervalIntegrable
        (fun s ↦ (t - s) ^ (((k + 1 : ℕ) : ℝ) * β - 1) * (c * s ^ (γ - 1))) volume 0 t := by
    intro k _
    have hkβ : 0 < ((k + 1 : ℕ) : ℝ) * β := by positivity
    have hbeta := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := 0) (q := t) (α := γ - 1) (β := ((k + 1 : ℕ) : ℝ) * β - 1) (by linarith) (by linarith)
    refine (hbeta.const_mul c).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht_pos.le] at hs
    rw [sub_zero, abs_of_pos hs.1, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]; ring
  have hreal := real_fractional_gronwall_Ioc hβ
    (fun s hs ↦ mul_nonneg hc (Real.rpow_nonneg hs.1.le (γ - 1)))
    hu_nn ha_int hu_int hg_nn hg_mono hstep ht ha_sing
  have hpull : c * t ^ (γ - 1) +
      ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * (c * s ^ (γ - 1)) =
      c * (t ^ (γ - 1) +
        ∫ s in (0 : ℝ)..t, fractionalGronwallSeries β (g t) t s * s ^ (γ - 1)) := by
    have hr : (fun s ↦ fractionalGronwallSeries β (g t) t s * (c * s ^ (γ - 1))) =
        fun s ↦ c * (fractionalGronwallSeries β (g t) t s * s ^ (γ - 1)) := by ext s; ring
    rw [hr, intervalIntegral.integral_const_mul, ← mul_add]
  have hgt_nn : 0 ≤ g t := hg_nn t (Ioc_subset_Icc_self ht)
  rw [hpull, integral_fractionalGronwallSeries_mul_rpow hβ hγ hgt_nn ht_pos] at hreal
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hmono : Real.mittagLeffler β γ (g t * Real.Gamma β * t ^ β) ≤
      Real.mittagLeffler β γ (w * Real.Gamma β * t ^ β) :=
    mittagLeffler_mono_of_nonneg hβ hγ (by positivity) (by gcongr)
  calc u t ≤ c * (Real.Gamma γ * t ^ (γ - 1) *
          Real.mittagLeffler β γ (g t * Real.Gamma β * t ^ β)) := hreal
    _ = c * Real.Gamma γ * t ^ (γ - 1) *
          Real.mittagLeffler β γ (g t * Real.Gamma β * t ^ β) := by ring
    _ ≤ c * Real.Gamma γ * t ^ (γ - 1) *
          Real.mittagLeffler β γ (w * Real.Gamma β * t ^ β) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

end PowerForcingMittagLeffler

/-! ### 6. Sharpness Counterexample and Non-Vacuity Witnesses -/

section Witnesses

/-- The indicator function $(0, 1) \ni x \mapsto |1 - x|^{-1/2}$ is locally integrable on
$[0, 2)$. -/
theorem locallyIntegrableOn_indicator_Ioo_one_sub_rpow_neg_half :
    LocallyIntegrableOn ((Ioo (0 : ℝ) 1).indicator fun x ↦ |1 - x| ^ (-(1 / 2 : ℝ)))
      (Ico 0 2) volume := by
  have hint_on : IntegrableOn (fun x : ℝ ↦ |1 - x| ^ (-(1 / 2 : ℝ))) (Ioo 0 1) volume := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa [sub_zero, sub_self] using (h0.comp_sub_left 1).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h1).congr_fun
      (fun x hx ↦ by rw [abs_of_pos (sub_pos.mpr hx.2)]) measurableSet_Ioo
  have hint : Integrable ((Ioo (0 : ℝ) 1).indicator fun x ↦ |1 - x| ^ (-(1 / 2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hint_on
  exact hint.locallyIntegrable.locallyIntegrableOn _

/-- Sharpness witness for finite-singular-mode integrability: at $\beta = 1 / 2$, $w = 1$, and
$t = 1$, the resolvent series multiplied by $\mathbf{1}_{(0, 1)}(s)\,|1 - s|^{-1/2}$ is not
interval-integrable on $[0, 1]$. -/
theorem not_intervalIntegrable_fractionalGronwallSeries_half_indicator :
    ¬ IntervalIntegrable
        (fun s ↦ fractionalGronwallSeries (1 / 2) 1 1 s *
          (Ioo (0 : ℝ) 1).indicator (fun x ↦ |1 - x| ^ (-(1 / 2 : ℝ))) s) volume 0 1 := by
  intro hint
  have hinv_int : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    have h_on := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint
    refine h_on.mono' (((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hterm0 : (1 - s) ^ (-(1 / 2 : ℝ)) ≤ fractionalGronwallSeries (1 / 2) 1 1 s := by
      have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have h0 : fractionalGronwallTerm (1 / 2) 1 0 1 s = (1 - s) ^ (-(1 / 2 : ℝ)) := by
        rw [fractionalGronwallTerm_def]; norm_num; field_simp [hG]
      rw [← h0, fractionalGronwallSeries_def]
      exact (summable_fractionalGronwallTerm (by norm_num) hs.2.le).le_tsum 0
        fun k _ ↦ fractionalGronwallTerm_nonneg (by norm_num) zero_le_one hs.2.le k
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1s.le _), indicator_of_mem hs, abs_of_pos h1s]
    calc (1 - s) ^ (-1 : ℝ)
        = (1 - s) ^ (-(1 / 2 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add h1s]; norm_num
      _ ≤ fractionalGronwallSeries (1 / 2) 1 1 s * (1 - s) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hterm0 (Real.rpow_nonneg h1s.le _)
  have href : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo 0 1) volume := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv_int
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (by simpa [sub_zero, sub_self] using (h1.comp_sub_left 1).symm)
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp href
  linarith

/-- Positive non-vacuity and sharpness witness at $\beta = 1$, $a \equiv 1$, $g \equiv 1$:
$u(t) = e^t$ satisfies the fractional Gronwall integral inequality with equality on $(0, b]$ and
matches the Mittag–Leffler bound $1 \cdot \Gamma(1) t^0 E_{1, 1}(1 \cdot \Gamma(1) t^1) = e^t$. -/
theorem fractional_gronwall_exp_witness (b : ℝ) :
    (∀ r ∈ Ioc 0 b,
      Real.exp r = 1 * r ^ ((1 : ℝ) - 1) +
        (1 : ℝ) * ∫ s in (0 : ℝ)..r, (r - s) ^ ((1 : ℝ) - 1) * Real.exp s) ∧
    (∀ t ∈ Ioc 0 b,
      Real.exp t = 1 * Real.Gamma 1 * t ^ ((1 : ℝ) - 1) *
        Real.mittagLeffler 1 1 (1 * Real.Gamma 1 * t ^ (1 : ℝ))) := by
  refine ⟨fun r _ ↦ ?_, fun t _ ↦ ?_⟩
  · simp [integral_exp]
  · simp [Real.mittagLeffler_one_one]

end Witnesses

end MeasureTheory
