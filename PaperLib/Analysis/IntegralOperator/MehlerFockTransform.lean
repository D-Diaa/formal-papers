module

public import PaperLib.Analysis.IntegralOperator.MehlerFock
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mehler–Fock Inversion and Finite Carleman Eigenvalue Identity

This module builds on `PaperLib.Analysis.IntegralOperator.MehlerFock` to establish the
unit-interval Carleman eigenvalue identity and the hyperbolic Mehler–Fock transform inversion and
Plancherel theorems under standard Lean axioms:
1. **Finite Carleman unit-interval eigenfunctions** (`Real.carlemanUnitEigenfun`): defined on
   $x \in (0, 1]$ by $u(x; \mu) = x^{-1} P_{-1/2 + i\mu}(x^{-1})
   = x^{-1} P_{-1/2 + i\mu}(\cosh(\mathrm{arcosh}(x^{-1})))$, satisfying the logarithmic bound
   $|u(x; \mu)| \le \sqrt{2} x^{-1} \log(1 + \sinh(\tfrac{1}{2}\mathrm{arcosh}(x^{-1})))
   / \sinh(\tfrac{1}{2}\mathrm{arcosh}(x^{-1}))$ (hence $u(\cdot; \mu) \in L^p(0, 1)$ for every
   $1 \le p < 2$, though $u(\cdot; \mu) \notin L^2(0, 1)$) and the exact eigenvalue identity
   $\int_0^1 u(y; \mu) (x + y)^{-1}\,dy = (\pi / \cosh(\pi \mu)) u(x; \mu)$.
2. **Hyperbolic Abel factorization, Mehler–Fock inversion, and Plancherel**
   (`Real.abelTransform`, `Real.mehlerTransform`): for $g \in C_c^\infty((0, \infty))$, the
   Mehler–Fock transform equals the Fourier cosine transform of the hyperbolic Abel transform,
   yielding pointwise inversion $g(r) = \int_0^\infty \widehat{g}(\mu) P_{-1/2 + i\mu}(\cosh r)
   \mu \tanh(\pi \mu)\,d\mu$ and the Plancherel identity
   $\int_0^\infty g(t)^2 \sinh t\,dt = \int_0^\infty \widehat{g}(\mu)^2 \mu \tanh(\pi \mu)\,d\mu$.

The companion modules `PaperLib.Analysis.IntegralOperator.MehlerUnitTransform` and
`PaperLib.Analysis.IntegralOperator.CarlemanDiagonalization` extend these identities to the
surjective unitary $u$-transform equivalence on $L^2(0, 1)$ and the bounded $L^2(0, 1)$ spectral
diagonalization of the finite Carleman operator.

## Main declarations

- `Real.carlemanUnitEigenfun`, `Real.carlemanUnitEigenfun_def`, `Real.carlemanUnitEigenfun_one`,
  `Real.carlemanUnitEigenfun_neg_right`, `Real.abs_carlemanUnitEigenfun_le_inv`,
  `Real.abs_carlemanUnitEigenfun_le_log`, `Real.continuousOn_carlemanUnitEigenfun`,
  `Real.integral_Ioo_carlemanUnitEigenfun_div_add`,
  `Real.integral_Ioo_carlemanUnitEigenfun_one_zero`
- `Real.abelTransform`, `Real.abelTransform_def`, `Real.abelTransform_neg`,
  `Real.mehlerTransform`, `Real.mehlerTransform_def`, `Real.mehlerTransform_neg`,
  `Real.mehlerTransform_eq_fourierCos_abelTransform`, `Real.mehlerTransform_inversion`,
  `Real.integral_sq_mul_sinh_eq_mehler`, `Real.integrableOn_sq_mehlerTransform_mul_tanh`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal RealInnerProductSpace
  SchwartzMap Topology

namespace Real

/-! ### Section 1: Finite Carleman unit-interval eigenfunctions -/

/-- Unit-interval Carleman eigenfunction `u(x; μ) = x⁻¹ * P_{-1/2 + iμ}(x⁻¹) =
x⁻¹ * conicalLegendre μ (arcosh x⁻¹)` for `x ∈ (0, 1]` and `μ ∈ ℝ` (totalized to `0` off
`(0, 1]`). -/
@[expose]
def carlemanUnitEigenfun (x μ : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then x⁻¹ * conicalLegendre μ (arcosh x⁻¹) else 0

/-- Defining formula for `Real.carlemanUnitEigenfun`. -/
theorem carlemanUnitEigenfun_def (x μ : ℝ) :
    carlemanUnitEigenfun x μ =
      if 0 < x ∧ x ≤ 1 then x⁻¹ * conicalLegendre μ (arcosh x⁻¹) else 0 :=
  rfl

/-- At `x = 1`, `carlemanUnitEigenfun 1 μ = 1`. -/
@[simp, grind =]
theorem carlemanUnitEigenfun_one (μ : ℝ) : carlemanUnitEigenfun 1 μ = 1 := by
  simp [carlemanUnitEigenfun_def]

/-- `carlemanUnitEigenfun` is even in the spectral parameter `μ`. -/
@[simp, grind =]
theorem carlemanUnitEigenfun_neg_right (x μ : ℝ) :
    carlemanUnitEigenfun x (-μ) = carlemanUnitEigenfun x μ := by
  by_cases hx : 0 < x ∧ x ≤ 1 <;> simp [carlemanUnitEigenfun_def, hx]

/-- Coarse bound `|carlemanUnitEigenfun x μ| ≤ x⁻¹` for `x ∈ (0, 1]`. -/
theorem abs_carlemanUnitEigenfun_le_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (μ : ℝ) :
    |carlemanUnitEigenfun x μ| ≤ x⁻¹ := by
  rw [carlemanUnitEigenfun_def, ite_eq_left ⟨hx0, hx1⟩, abs_mul, abs_of_pos (inv_pos.mpr hx0)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hx0.le) (abs_conicalLegendre_le_one μ _)

/-- Logarithmic endpoint bound `|carlemanUnitEigenfun x μ| ≤ √2 * x⁻¹ *
log (1 + sinh (arcosh x⁻¹ / 2)) / sinh (arcosh x⁻¹ / 2)` on `(0, 1)`. -/
theorem abs_carlemanUnitEigenfun_le_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (μ : ℝ) :
    |carlemanUnitEigenfun x μ| ≤
      √2 * x⁻¹ * log (1 + sinh (arcosh x⁻¹ / 2)) / sinh (arcosh x⁻¹ / 2) := by
  have hx_gt1 : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  have ht_pos : 0 < arcosh x⁻¹ := arcosh_pos hx_gt1
  rw [carlemanUnitEigenfun_def, ite_eq_left ⟨hx0, hx1.le⟩, abs_mul, abs_of_pos (inv_pos.mpr hx0)]
  calc x⁻¹ * |conicalLegendre μ (arcosh x⁻¹)|
      ≤ x⁻¹ * (√2 * log (1 + sinh (arcosh x⁻¹ / 2)) / sinh (arcosh x⁻¹ / 2)) :=
        mul_le_mul_of_nonneg_left (abs_conicalLegendre_le_log_div μ ht_pos) (inv_nonneg.mpr hx0.le)
    _ = √2 * x⁻¹ * log (1 + sinh (arcosh x⁻¹ / 2)) / sinh (arcosh x⁻¹ / 2) := by ring

/-- Joint continuity of `carlemanUnitEigenfun` on `Ioc (0 : ℝ) 1 ×ˢ univ`. -/
theorem continuousOn_carlemanUnitEigenfun :
    ContinuousOn (Function.uncurry carlemanUnitEigenfun) (Ioc (0 : ℝ) 1 ×ˢ univ) := by
  let U : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ univ
  have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1⁻¹) U :=
    continuousOn_fst.inv₀ fun p hp ↦ hp.1.1.ne'
  have harc : ContinuousOn (fun p : ℝ × ℝ ↦ arcosh p.1⁻¹) U :=
    ContinuousOn.comp (g := arcosh) (f := fun p : ℝ × ℝ ↦ p.1⁻¹) (t := Ici 1) (s := U)
      continuousOn_arcosh hinv fun p hp ↦ one_le_inv₀ hp.1.1 |>.mpr hp.1.2
  have hleg : ContinuousOn (fun p : ℝ × ℝ ↦ conicalLegendre p.2 (arcosh p.1⁻¹)) U :=
    Continuous.comp_continuousOn (g := Function.uncurry conicalLegendre)
      (f := fun p : ℝ × ℝ ↦ (p.2, arcosh p.1⁻¹)) (s := U) continuous_conicalLegendre
      (continuousOn_snd.prodMk harc)
  exact (hinv.mul hleg).congr fun p hp ↦ by
    rw [Function.uncurry_apply_pair, carlemanUnitEigenfun_def, ite_eq_left ⟨hp.1.1, hp.1.2⟩]; rfl

private lemma sqrt_cosh_sub_bijOn_Ioi {s : ℝ} (hs : 0 ≤ s) :
    (∀ t ∈ Ioi s, HasDerivWithinAt (fun t ↦ √(cosh t - cosh s))
      (sinh t / (2 * √(cosh t - cosh s))) (Ioi s) t) ∧
    InjOn (fun t ↦ √(cosh t - cosh s)) (Ioi s) ∧
    (fun t ↦ √(cosh t - cosh s)) '' Ioi s = Ioi 0 := by
  have hsub_pos : ∀ {t : ℝ}, s < t → 0 < cosh t - cosh s := fun {t} ht ↦
    sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_nonneg hs, abs_of_pos (hs.trans_lt ht)]; exact ht))
  refine ⟨fun t ht ↦
      (((hasDerivAt_cosh t).sub_const (cosh s)).sqrt (hsub_pos ht).ne').hasDerivWithinAt,
    fun t₁ ht₁ t₂ ht₂ heq ↦ ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) heq
    rw [sq_sqrt (hsub_pos ht₁).le, sq_sqrt (hsub_pos ht₂).le, sub_left_inj] at hsq
    exact cosh_injOn (hs.trans ht₁.le) (hs.trans ht₂.le) hsq
  · ext u; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ sqrt_pos.mpr (hsub_pos ht), fun hu ↦ ?_⟩
    have hy1 : 1 < cosh s + u ^ 2 := by linarith [one_le_cosh s, sq_pos_of_pos hu]
    refine ⟨arcosh (cosh s + u ^ 2), ?_, ?_⟩
    · have hlt := (arcosh_lt_arcosh (cosh_pos s)
        (add_pos (cosh_pos s) (sq_pos_of_pos hu))).mpr (by linarith [sq_pos_of_pos hu])
      rwa [arcosh_cosh hs] at hlt
    · rw [cosh_arcosh hy1.le, add_sub_cancel_left, sqrt_sq hu.le]

private lemma sinh_div_cosh_add_mul_sqrt_integrable_and_integral {r s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ sinh t / ((cosh r + cosh t) * √(cosh t - cosh s))) (Ioi s) ∧
      ∫ t in Ioi s, sinh t / ((cosh r + cosh t) * √(cosh t - cosh s)) =
        π / √(cosh s + cosh r) := by
  set a : ℝ := √(cosh r + cosh s)
  have ha : 0 < a := sqrt_pos.mpr (add_pos (cosh_pos r) (cosh_pos s))
  obtain ⟨hφ_deriv, hφ_inj, hφ_img⟩ := sqrt_cosh_sub_bijOn_Ioi hs.le
  have hsub_pos : ∀ {t : ℝ}, s < t → 0 < cosh t - cosh s := fun {t} ht ↦
    sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos (hs.trans ht)]; exact ht))
  let g : ℝ → ℝ := fun u ↦ 2 / (a ^ 2 + u ^ 2)
  have hg_anti : ∀ u : ℝ, HasDerivAt (fun x ↦ (2 / a) * arctan (x / a)) (g u) u := fun u ↦
    ((((hasDerivAt_id' u).div_const a).arctan).const_mul (2 / a)).congr_deriv
      (by dsimp only [g]; have := ha.ne'; field_simp)
  have hg_tendsto : Tendsto (fun x ↦ (2 / a) * arctan (x / a)) atTop (𝓝 ((2 / a) * (π / 2))) :=
    tendsto_const_nhds.mul
      ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Filter.Tendsto.atTop_div_const ha tendsto_id))
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hg_anti x)
      (fun _ _ ↦ by dsimp only [g]; positivity) hg_tendsto
  have hg_val : ∫ u in Ioi 0, g u = π / a := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hg_anti x)
      (fun _ _ ↦ by dsimp only [g]; positivity) hg_tendsto]
    simp only [zero_div, arctan_zero, mul_zero, sub_zero]; field_simp
  have ha_sq : a ^ 2 = cosh r + cosh s := sq_sqrt (add_pos (cosh_pos r) (cosh_pos s)).le
  have hpoint : ∀ t ∈ Ioi s, |sinh t / (2 * √(cosh t - cosh s))| • g √(cosh t - cosh s) =
      sinh t / ((cosh r + cosh t) * √(cosh t - cosh s)) := fun t ht ↦ by
    have hsh : 0 < sinh t := sinh_pos_iff.mpr (hs.trans ht)
    have hrt : 0 < √(cosh t - cosh s) := sqrt_pos.mpr (hsub_pos ht)
    rw [smul_eq_mul, abs_of_pos (div_pos hsh (mul_pos two_pos hrt))]
    dsimp only [g]
    rw [ha_sq, sq_sqrt (hsub_pos ht).le,
      show cosh r + cosh s + (cosh t - cosh s) = cosh r + cosh t by ring]
    have hden : cosh r + cosh t ≠ 0 := (add_pos (cosh_pos r) (cosh_pos t)).ne'
    have hrt_ne : √(cosh t - cosh s) ≠ 0 := hrt.ne'
    field_simp
  have hint_pull : IntegrableOn
      (fun t ↦ |sinh t / (2 * √(cosh t - cosh s))| • g √(cosh t - cosh s)) (Ioi s) := by
    rwa [← integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj,
      hφ_img]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj g
  rw [hφ_img, hg_val] at hcov
  refine ⟨hint_pull.congr_fun hpoint measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpoint, ← hcov]; dsimp only [a]; rw [add_comm]

private lemma aestronglyMeasurable_ite_lt {F : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn F ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ∩ {p : ℝ × ℝ | p.2 < p.1})) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then F p else 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  have hS : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have h0 : AEStronglyMeasurable F
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).restrict {p : ℝ × ℝ | p.2 < p.1}) := by
    rw [Measure.restrict_restrict hopen.measurableSet, inter_comm]
    exact hcont.aestronglyMeasurable (hS.inter hopen.measurableSet)
  rw [Measure.prod_restrict]
  exact ((aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr h0).congr
    ((ae_restrict_mem hS).mono fun p _ ↦ by by_cases h : p.2 < p.1 <;> simp [h])

/-- **Finite Carleman eigenvalue identity**: for `x ∈ (0, 1]` and `μ ∈ ℝ`,
`∫ y in Ioo 0 1, carlemanUnitEigenfun y μ / (x + y) =
(π / cosh (π * μ)) * carlemanUnitEigenfun x μ`. -/
theorem integral_Ioo_carlemanUnitEigenfun_div_add {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (μ : ℝ) :
    ∫ y in Ioo (0 : ℝ) 1, carlemanUnitEigenfun y μ / (x + y) =
      (π / cosh (π * μ)) * carlemanUnitEigenfun x μ := by
  have hx_inv_ge : 1 ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx1
  set r : ℝ := arcosh x⁻¹
  have hr : 0 ≤ r := arcosh_nonneg hx_inv_ge
  have hcosh_r : cosh r = x⁻¹ := cosh_arcosh hx_inv_ge
  have hx_eq : x = (cosh r)⁻¹ := by rw [hcosh_r, inv_inv]
  let ψ : ℝ → ℝ := fun t ↦ (cosh t)⁻¹
  let ψ' : ℝ → ℝ := fun t ↦ -sinh t / cosh t ^ 2
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' t) (Ioi 0) t := fun t _ ↦
    ((hasDerivAt_cosh t).fun_inv (cosh_pos t).ne').hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := fun t₁ ht₁ t₂ ht₂ heq ↦
    cosh_injOn ht₁.le ht₂.le (inv_injective heq)
  have hct_gt1 : ∀ {t : ℝ}, 0 < t → 1 < cosh t := fun {t} ht ↦ by
    rw [← cosh_zero, cosh_lt_cosh, abs_zero, abs_of_pos ht]; exact ht
  have hψ_img : ψ '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext y; simp only [mem_image, mem_Ioi, mem_Ioo, ψ]
    refine ⟨?_, fun ⟨hy0, hy1⟩ ↦ ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨inv_pos.mpr (cosh_pos t), inv_lt_one_of_one_lt₀ (hct_gt1 ht)⟩
    · have hy_inv : 1 < y⁻¹ := one_lt_inv₀ hy0 |>.mpr hy1
      exact ⟨arcosh y⁻¹, arcosh_pos hy_inv, by rw [cosh_arcosh hy_inv.le, inv_inv]⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hψ_deriv hψ_inj (fun y ↦ carlemanUnitEigenfun y μ / (x + y))
  rw [hψ_img] at hcov
  have hpoint_t : ∀ t ∈ Ioi (0 : ℝ),
      |ψ' t| • (carlemanUnitEigenfun (ψ t) μ / (x + ψ t)) =
        cosh r * (conicalLegendre μ t * sinh t / (cosh r + cosh t)) := by
    intro t (ht : 0 < t)
    have hψ_mem : 0 < ψ t ∧ ψ t ≤ 1 :=
      ⟨inv_pos.mpr (cosh_pos t), (inv_lt_one_of_one_lt₀ (hct_gt1 ht)).le⟩
    have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
    have habs : |ψ' t| = sinh t / cosh t ^ 2 := by
      dsimp only [ψ']; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have harc : arcosh (ψ t)⁻¹ = t := by dsimp only [ψ]; rw [inv_inv, arcosh_cosh ht.le]
    rw [smul_eq_mul, habs, carlemanUnitEigenfun_def, ite_eq_left hψ_mem, harc, hx_eq]
    dsimp only [ψ]
    rw [inv_inv]
    have hcr_ne : cosh r ≠ 0 := (cosh_pos r).ne'
    have hct_ne : cosh t ≠ 0 := (cosh_pos t).ne'
    have hsum_ne : cosh r + cosh t ≠ 0 := (add_pos (cosh_pos r) (cosh_pos t)).ne'
    field_simp
    ring
  let μIoi : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (√2 / π) * cos (μ * p.2) * sinh p.1 / ((cosh r + cosh p.1) * √(cosh p.1 - cosh p.2))
    else 0
  let D : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (√2 / π) * sinh p.1 / ((cosh r + cosh p.1) * √(cosh p.1 - cosh p.2))
    else 0
  have hS_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hK_meas : AEStronglyMeasurable K (μIoi.prod μIoi) :=
    aestronglyMeasurable_ite_lt fun p ⟨⟨hp1, hp2⟩, hlt⟩ ↦ by
      have hpos : 0 < cosh p.1 - cosh p.2 :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
      exact (ContinuousAt.div
        ((continuousAt_const.mul
          (continuous_cos.comp (continuous_const.mul continuous_snd)).continuousAt).mul
          (continuous_sinh.comp continuous_fst).continuousAt)
        ((continuousAt_const.add (continuous_cosh.comp continuous_fst).continuousAt).mul
          (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
            (continuous_cosh.comp continuous_snd))).continuousAt)
        (mul_pos (add_pos (cosh_pos r) (cosh_pos p.1)) (sqrt_pos.mpr hpos)).ne').continuousWithinAt
  have hD_meas : AEStronglyMeasurable D (μIoi.prod μIoi) :=
    aestronglyMeasurable_ite_lt fun p ⟨⟨hp1, hp2⟩, hlt⟩ ↦ by
      have hpos : 0 < cosh p.1 - cosh p.2 :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
      exact (ContinuousAt.div
        (continuousAt_const.mul (continuous_sinh.comp continuous_fst).continuousAt)
        ((continuousAt_const.add (continuous_cosh.comp continuous_fst).continuousAt).mul
          (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
            (continuous_cosh.comp continuous_snd))).continuousAt)
        (mul_pos (add_pos (cosh_pos r) (cosh_pos p.1)) (sqrt_pos.mpr hpos)).ne').continuousWithinAt
  have hD_slice_s : ∀ s ∈ Ioi (0 : ℝ), Integrable (fun t ↦ D (t, s)) μIoi ∧
      ∫ t, D (t, s) ∂μIoi = √2 / √(cosh s + cosh r) := fun s (hs : 0 < s) ↦ by
    obtain ⟨hint, hval⟩ := sinh_div_cosh_add_mul_sqrt_integrable_and_integral (r := r) hs
    have heq : EqOn (fun t ↦ D (t, s)) ((Ioi s).indicator fun t ↦
        (√2 / π) * (sinh t / ((cosh r + cosh t) * √(cosh t - cosh s)))) (Ioi 0) := fun t _ ↦ by
      by_cases h : s < t <;> simp [D, h, mul_div_assoc]
    have hint_c : IntegrableOn
        (fun t ↦ (√2 / π) * (sinh t / ((cosh r + cosh t) * √(cosh t - cosh s)))) (Ioi s) :=
      hint.const_mul (√2 / π)
    have hint_ind : IntegrableOn ((Ioi s).indicator fun t ↦
        (√2 / π) * (sinh t / ((cosh r + cosh t) * √(cosh t - cosh s)))) (Ioi 0) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hint_c |>.integrableOn
    refine ⟨hint_ind.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    change ∫ t in Ioi 0, D (t, s) = √2 / √(cosh s + cosh r)
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hs.le),
      integral_const_mul, hval]
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp
  have hcosh_dom_int : IntegrableOn (fun s ↦ √2 / √(cosh s + cosh r)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0).const_mul 2).mono'
      ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun s _ ↦
        (continuousAt_const.div
          (Continuous.sqrt (continuous_cosh.add continuous_const)).continuousAt
          (sqrt_pos.mpr (add_pos (cosh_pos s) (cosh_pos r))).ne').continuousWithinAt)
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hge : exp s / 2 ≤ cosh s + cosh r := by
        rw [cosh_eq]; linarith [exp_pos (-s), cosh_pos r]
      have hsq : exp (s / 2) / √2 ≤ √(cosh s + cosh r) := by
        rw [div_le_iff₀ (by positivity), ← sqrt_sq (exp_pos (s / 2)).le,
          mul_comm _ √2, ← sqrt_mul two_pos.le]
        refine sqrt_le_sqrt ?_
        have hexp : exp (s / 2) ^ 2 = exp s := by rw [sq, ← exp_add]; ring_nf
        linarith
      calc √2 / √(cosh s + cosh r) ≤ √2 / (exp (s / 2) / √2) :=
            div_le_div₀ (by positivity) le_rfl (by positivity) hsq
        _ = 2 * exp (-(1 / 2 : ℝ) * s) := by
            have hs2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
            rw [div_div_eq_mul_div, hs2, div_eq_mul_inv, ← exp_neg]
            congr 2; ring
  have hD_int : Integrable D (μIoi.prod μIoi) := by
    refine (integrable_prod_iff' hD_meas).mpr ?_
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ (hD_slice_s s hs).1, ?_⟩
    have hnorm : EqOn (fun s ↦ ∫ t, ‖D (t, s)‖ ∂μIoi)
        (fun s ↦ √2 / √(cosh s + cosh r)) (Ioi 0) := fun s (hs : 0 < s) ↦ by
      have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ D (t, s) := fun t (ht : 0 < t) ↦ by
        dsimp only [D]
        split_ifs with hlt
        · have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
          positivity
        · exact le_rfl
      change ∫ t in Ioi 0, ‖D (t, s)‖ = √2 / √(cosh s + cosh r)
      rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Real.norm_of_nonneg (hnn t ht)]
      exact (hD_slice_s s hs).2
    exact hcosh_dom_int.congr_fun hnorm.symm measurableSet_Ioi
  have hK_int : Integrable K (μIoi.prod μIoi) := by
    refine hD_int.mono' hK_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hS_meas]
      with ⟨t, s⟩ ⟨(ht : 0 < t), (hs : 0 < s)⟩
    dsimp only [K, D]
    split_ifs with hlt
    · have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
      have hpos : 0 < cosh t - cosh s :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos ht]; exact hlt))
      have hden : 0 < (cosh r + cosh t) * √(cosh t - cosh s) :=
        mul_pos (add_pos (cosh_pos r) (cosh_pos t)) (sqrt_pos.mpr hpos)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos hsh, abs_of_pos hden]
      have hnum_le : √2 / π * |cos (μ * s)| * sinh t ≤ √2 / π * sinh t :=
        mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)) hsh.le
      exact div_le_div_of_nonneg_right hnum_le hden.le
    · simp
  have hfub := integral_prod_symm K hK_int
  have hlhs_fub : ∫ t, (∫ s, K (t, s) ∂μIoi) ∂μIoi =
      ∫ t in Ioi 0, conicalLegendre μ t * sinh t / (cosh r + cosh t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have heq : EqOn (fun s ↦ K (t, s)) ((Ioo 0 t).indicator fun s ↦
        (sinh t / (cosh r + cosh t)) * ((√2 / π) * (cos (μ * s) / √(cosh t - cosh s))))
        (Ioi 0) := fun s (hs : 0 < s) ↦ by
      by_cases h : s < t
      · have hm : s ∈ Ioo 0 t := ⟨hs, h⟩
        dsimp only [K]
        rw [ite_eq_left h, indicator_of_mem hm]
        have hden1 : cosh r + cosh t ≠ 0 := (add_pos (cosh_pos r) (cosh_pos t)).ne'
        have hpos : 0 < cosh t - cosh s :=
          sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos ht]; exact h))
        have hden2 : √(cosh t - cosh s) ≠ 0 := (sqrt_pos.mpr hpos).ne'
        field_simp
      · have hm : s ∉ Ioo 0 t := fun hh ↦ h hh.2
        simp [K, h, hm]
    change ∫ s in Ioi 0, K (t, s) = conicalLegendre μ t * sinh t / (cosh r + cosh t)
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul, integral_const_mul, ← conicalLegendre_eq_integral_Ioo μ ht]
    ring
  have hrhs_fub : ∫ s, (∫ t, K (t, s) ∂μIoi) ∂μIoi =
      (√2 / π) * π * ∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r) := by
    have hinner : EqOn (fun s ↦ ∫ t, K (t, s) ∂μIoi)
        (fun s ↦ √2 * (cos (μ * s) / √(cosh s + cosh r))) (Ioi 0) := fun s (hs : 0 < s) ↦ by
      have heq : EqOn (fun t ↦ K (t, s)) ((Ioi s).indicator fun t ↦
          ((√2 / π) * cos (μ * s)) * (sinh t / ((cosh r + cosh t) * √(cosh t - cosh s))))
          (Ioi 0) := fun t _ ↦ by
        by_cases h : s < t <;> simp [K, h, mul_div_assoc]
      change ∫ t in Ioi 0, K (t, s) = √2 * (cos (μ * s) / √(cosh s + cosh r))
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hs.le),
        integral_const_mul, (sinh_div_cosh_add_mul_sqrt_integrable_and_integral (r := r) hs).2]
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp
    change ∫ s in Ioi 0, (∫ t, K (t, s) ∂μIoi) =
      (√2 / π) * π * ∫ s in Ioi 0, cos (μ * s) / √(cosh s + cosh r)
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    have hpi : π ≠ 0 := pi_ne_zero
    congr 1; field_simp
  rw [hcov, setIntegral_congr_fun measurableSet_Ioi hpoint_t, integral_const_mul]
  have hswap : ∫ t in Ioi 0, conicalLegendre μ t * sinh t / (cosh r + cosh t) =
      (π / cosh (π * μ)) * conicalLegendre μ r := by
    have h1 := integral_prod K hK_int
    rw [hlhs_fub] at h1
    rw [← h1, hfub, hrhs_fub, integral_Ioi_cos_div_sqrt_cosh_add μ hr]
    have hpi : π ≠ 0 := pi_ne_zero
    have hsq2 : √2 ≠ 0 := by positivity
    have hch : cosh (π * μ) ≠ 0 := (cosh_pos _).ne'
    field_simp
  rw [hswap, carlemanUnitEigenfun_def, ite_eq_left ⟨hx0, hx1⟩]
  have h1 : x⁻¹ = cosh r := hcosh_r.symm
  have h2 : arcosh x⁻¹ = r := rfl
  rw [h2, h1]
  ring

/-- Concrete base evaluation at `x = 1, μ = 0`:
`∫ y in Ioo 0 1, carlemanUnitEigenfun y 0 / (1 + y) = π`. -/
theorem integral_Ioo_carlemanUnitEigenfun_one_zero :
    ∫ y in Ioo (0 : ℝ) 1, carlemanUnitEigenfun y 0 / (1 + y) = π := by
  simpa using integral_Ioo_carlemanUnitEigenfun_div_add zero_lt_one le_rfl 0

/-! ### Section 2: Hyperbolic Abel factorization, Mehler–Fock inversion, and Plancherel -/

/-- Hyperbolic Abel transform `(A g)(s) = 2 * √2 * ∫ u in Ioi 0, g (arcosh (cosh s + u ^ 2))`,
nonsingular across `s = 0` and even in `s`, agreeing for `s ≥ 0` with
`√2 * ∫ t in Ioi s, g t * sinh t / √(cosh t - cosh s)`. -/
@[expose]
def abelTransform (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * √2 * ∫ u in Ioi (0 : ℝ), g (arcosh (cosh s + u ^ 2))

/-- Defining formula for `Real.abelTransform`. -/
theorem abelTransform_def (g : ℝ → ℝ) (s : ℝ) :
    abelTransform g s = 2 * √2 * ∫ u in Ioi (0 : ℝ), g (arcosh (cosh s + u ^ 2)) :=
  rfl

/-- `Real.abelTransform g` is even on `ℝ`. -/
@[simp, grind =]
theorem abelTransform_neg (g : ℝ → ℝ) (s : ℝ) :
    abelTransform g (-s) = abelTransform g s := by
  simp [abelTransform_def]

/-- Hyperbolic Mehler–Fock transform
`(M g)(μ) = ∫ t in Ioi 0, g t * conicalLegendre μ t * sinh t`. -/
@[expose]
def mehlerTransform (g : ℝ → ℝ) (μ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), g t * conicalLegendre μ t * sinh t

/-- Defining formula for `Real.mehlerTransform`. -/
theorem mehlerTransform_def (g : ℝ → ℝ) (μ : ℝ) :
    mehlerTransform g μ = ∫ t in Ioi (0 : ℝ), g t * conicalLegendre μ t * sinh t :=
  rfl

/-- `Real.mehlerTransform g` is even in `μ`. -/
@[simp, grind =]
theorem mehlerTransform_neg (g : ℝ → ℝ) (μ : ℝ) :
    mehlerTransform g (-μ) = mehlerTransform g μ := by
  simp [mehlerTransform_def]

private lemma exists_Icc_support_of_tsupport_subset_Ioi {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0) :
    ∃ δ R : ℝ, 0 < δ ∧ δ < R ∧ ∀ t, t ∉ Icc δ R → g t = 0 := by
  rcases (tsupport g).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 2, zero_lt_one, one_lt_two, fun t _ ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport (by simp [hemp])
  · obtain ⟨a, ha_mem, ha_min⟩ := hg_supp.isCompact.exists_isLeast hne
    obtain ⟨b, hb_mem, hb_max⟩ := hg_supp.isCompact.exists_isGreatest hne
    refine ⟨a, max b (a + 1), hg_pos ha_mem, lt_of_lt_of_le (lt_add_one a) (le_max_right _ _),
      fun t ht ↦ image_eq_zero_of_notMem_tsupport fun htm ↦ ht ⟨ha_min htm,
        (hb_max htm).trans (le_max_left _ _)⟩⟩

private lemma smooth_arcosh_pullback {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    {δ R : ℝ} (hδ : 0 < δ) (hsupp : ∀ t, t ∉ Icc δ R → g t = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ y, 1 ≤ y → φ y = g (arcosh y)) ∧
      (∀ y, y ∉ Icc (cosh δ) (cosh R) → φ y = 0) := by
  let φ : ℝ → ℝ := fun y ↦ if 1 < y then g (arcosh y) else 0
  have h1_lt : 1 < cosh δ := by
    rw [← cosh_zero, cosh_lt_cosh, abs_zero, abs_of_pos hδ]; exact hδ
  have hφ_ge1 : ∀ y, 1 ≤ y → φ y = g (arcosh y) := fun y hy ↦ by
    rcases eq_or_lt_of_le hy with rfl | hlt
    · dsimp only [φ]
      rw [ite_eq_right (lt_irrefl 1), arcosh_zero]
      exact (hsupp 0 fun h0 ↦ by linarith [h0.1]).symm
    · simp [φ, hlt]
  have hφ_supp : ∀ y, y ∉ Icc (cosh δ) (cosh R) → φ y = 0 := fun y hy ↦ by
    by_cases hgt : 1 < y
    · dsimp only [φ]; rw [ite_eq_left hgt]
      apply hsupp
      intro hmem
      apply hy
      have hy0 : 0 ≤ arcosh y := arcosh_nonneg hgt.le
      refine ⟨?_, ?_⟩
      · calc cosh δ ≤ cosh (arcosh y) :=
              (cosh_le_cosh.mpr (by rw [abs_of_pos hδ, abs_of_nonneg hy0]; exact hmem.1))
          _ = y := cosh_arcosh hgt.le
      · have hR0 : 0 < R := hδ.trans_le (hmem.1.trans hmem.2)
        calc y = cosh (arcosh y) := (cosh_arcosh hgt.le).symm
          _ ≤ cosh R := cosh_le_cosh.mpr (by rw [abs_of_nonneg hy0, abs_of_pos hR0]; exact hmem.2)
    · simp [φ, hgt]
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro y₀
    by_cases hy₀ : y₀ < (1 + cosh δ) / 2
    · have hy₀_lt : y₀ < cosh δ := by linarith
      have hev : φ =ᶠ[𝓝 y₀] 0 := by
        filter_upwards [Iio_mem_nhds hy₀_lt] with y (hy : y < cosh δ)
        exact hφ_supp y fun hm ↦ not_le_of_gt hy hm.1
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hy₀_gt : 1 < y₀ := by linarith [not_lt.mp hy₀]
      have hev : φ =ᶠ[𝓝 y₀] fun y ↦ g (arcosh y) := by
        filter_upwards [Ioi_mem_nhds hy₀_gt] with y (hy : 1 < y)
        simp [φ, hy]
      exact (hg_smooth.contDiffAt.comp y₀ (contDiffAt_arcosh hy₀_gt)).congr_of_eventuallyEq hev
  exact ⟨φ, hφ_smooth, hφ_ge1, hφ_supp⟩

private lemma abelTransform_eq_integral_Ioi {g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    abelTransform g s = √2 * ∫ t in Ioi s, g t * sinh t / √(cosh t - cosh s) := by
  obtain ⟨hψ_deriv, hψ_inj, hψ_img⟩ := sqrt_cosh_sub_bijOn_Ioi hs
  have hsub_pos : ∀ {t : ℝ}, s < t → 0 < cosh t - cosh s := fun {t} ht ↦
    sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_nonneg hs, abs_of_pos (hs.trans_lt ht)]; exact ht))
  let h : ℝ → ℝ := fun u ↦ g (arcosh (cosh s + u ^ 2))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hψ_deriv hψ_inj h
  rw [hψ_img] at hcov
  have hpoint : ∀ t ∈ Ioi s, |sinh t / (2 * √(cosh t - cosh s))| • h √(cosh t - cosh s) =
      (1 / 2 : ℝ) * (g t * sinh t / √(cosh t - cosh s)) := fun t ht ↦ by
    have hsh : 0 < sinh t := sinh_pos_iff.mpr (hs.trans_lt ht)
    have hrt : 0 < √(cosh t - cosh s) := sqrt_pos.mpr (hsub_pos ht)
    rw [smul_eq_mul, abs_of_pos (div_pos hsh (mul_pos two_pos hrt))]; dsimp only [h]
    rw [sq_sqrt (hsub_pos ht).le, show cosh s + (cosh t - cosh s) = cosh t by ring,
      arcosh_cosh (hs.trans ht.le)]
    have hrt_ne : √(cosh t - cosh s) ≠ 0 := hrt.ne'
    field_simp
  rw [abelTransform_def, hcov, setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
  ring

private lemma self_le_sinh_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ sinh u := by
  simpa using monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (continuous_sinh.sub continuous_id).continuousOn
    (differentiable_sinh.sub differentiable_id).differentiableOn
    (fun x _ ↦ by
      rw [deriv_sub differentiable_sinh.differentiableAt differentiable_id.differentiableAt,
        Real.deriv_sinh, deriv_id]; linarith [one_le_cosh x])
    (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

private lemma sinh_div_sqrt_cosh_sub_integrableOn {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s ↦ sinh t / √(cosh t - cosh s)) (Ioo 0 t) := by
  have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
  have hsh2 : 0 < sinh (t / 2) := sinh_pos_iff.mpr (half_pos ht)
  have hcont : ContinuousOn (fun s ↦ sinh t / √(cosh t - cosh s)) (Ioo 0 t) := fun s hs ↦ by
    have hpos : 0 < cosh t - cosh s :=
      sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs.1, abs_of_pos ht]; exact hs.2))
    exact (continuousAt_const.div
      (Continuous.sqrt (continuous_const.sub continuous_cosh)).continuousAt
      (sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hdom : IntegrableOn (fun s ↦ (sinh t / √(sinh (t / 2))) * (t - s) ^ (-(1 / 2 : ℝ)))
      (Ioo 0 t) := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
      have hcomp := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := (0 : ℝ)) (b := t)
      have hsub := hcomp.comp_sub_left t
      simpa [sub_self, sub_zero] using hsub.symm
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h1).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s ⟨hs0, hst⟩
  have hdiff_ge : sinh (t / 2) * (t - s) ≤ cosh t - cosh s := by
    have h1 : cosh t - cosh s = 2 * sinh ((t - s) / 2) * sinh ((t + s) / 2) := by
      have ha := cosh_add ((t + s) / 2) ((t - s) / 2)
      have hb := cosh_sub ((t + s) / 2) ((t - s) / 2)
      rw [show (t + s) / 2 + (t - s) / 2 = t by ring] at ha
      rw [show (t + s) / 2 - (t - s) / 2 = s by ring] at hb
      linarith
    have h2 : (t - s) / 2 ≤ sinh ((t - s) / 2) := self_le_sinh_nonneg (by linarith)
    have h3 : sinh (t / 2) ≤ sinh ((t + s) / 2) := sinh_le_sinh.mpr (by linarith)
    rw [h1]
    nlinarith [sinh_pos_iff.mpr (show 0 < (t - s) / 2 by linarith)]
  have hsub_pos : 0 < t - s := sub_pos.mpr hst
  have hdiff_pos : 0 < cosh t - cosh s := lt_of_lt_of_le (mul_pos hsh2 hsub_pos) hdiff_ge
  have hsq : √(sinh (t / 2)) * √(t - s) ≤ √(cosh t - cosh s) := by
    rw [← sqrt_mul hsh2.le]; exact sqrt_le_sqrt hdiff_ge
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hsh (sqrt_pos.mpr hdiff_pos))]
  calc sinh t / √(cosh t - cosh s)
      ≤ sinh t / (√(sinh (t / 2)) * √(t - s)) :=
        div_le_div₀ hsh.le le_rfl (mul_pos (sqrt_pos.mpr hsh2) (sqrt_pos.mpr hsub_pos)) hsq
    _ = (sinh t / √(sinh (t / 2))) * (t - s) ^ (-(1 / 2 : ℝ)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (sinh t / √(sinh (t / 2))),
          sqrt_eq_rpow (t - s), rpow_neg hsub_pos.le]

/-- **Hyperbolic Abel factorization of the Mehler–Fock transform**: for continuous compactly
supported `g : ℝ → ℝ` with `tsupport g ⊆ (0, ∞)` and any `μ ∈ ℝ`,
`mehlerTransform g μ = (1 / π) * ∫ s in Ioi 0, cos (μ * s) * abelTransform g s`. -/
theorem mehlerTransform_eq_fourierCos_abelTransform {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0)
    (μ : ℝ) :
    mehlerTransform g μ = (1 / π) * ∫ s in Ioi (0 : ℝ), cos (μ * s) * abelTransform g s := by
  obtain ⟨δ, R, hδ, hδR, hsupp⟩ := exists_Icc_support_of_tsupport_subset_Ioi hg_supp hg_pos
  let μIoi : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (√2 / π) * g p.1 * sinh p.1 * cos (μ * p.2) / √(cosh p.1 - cosh p.2)
    else 0
  let D : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < p.1 then
      (√2 / π) * |g p.1| * sinh p.1 / √(cosh p.1 - cosh p.2)
    else 0
  have hS_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hK_meas : AEStronglyMeasurable K (μIoi.prod μIoi) :=
    aestronglyMeasurable_ite_lt fun p ⟨⟨hp1, hp2⟩, hlt⟩ ↦ by
      have hpos : 0 < cosh p.1 - cosh p.2 :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
      exact (ContinuousAt.div
        (((continuousAt_const.mul (hg_cont.comp continuous_fst).continuousAt).mul
          (continuous_sinh.comp continuous_fst).continuousAt).mul
          (continuous_cos.comp (continuous_const.mul continuous_snd)).continuousAt)
        (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
          (continuous_cosh.comp continuous_snd))).continuousAt
        (sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hD_meas : AEStronglyMeasurable D (μIoi.prod μIoi) :=
    aestronglyMeasurable_ite_lt fun p ⟨⟨hp1, hp2⟩, hlt⟩ ↦ by
      have hpos : 0 < cosh p.1 - cosh p.2 :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hp2, abs_of_pos hp1]; exact hlt))
      exact (ContinuousAt.div
        ((continuousAt_const.mul (hg_cont.abs.comp continuous_fst).continuousAt).mul
          (continuous_sinh.comp continuous_fst).continuousAt)
        (Continuous.sqrt ((continuous_cosh.comp continuous_fst).sub
          (continuous_cosh.comp continuous_snd))).continuousAt
        (sqrt_pos.mpr hpos).ne').continuousWithinAt
  have hD_slice_t : ∀ t ∈ Ioi (0 : ℝ), Integrable (fun s ↦ D (t, s)) μIoi ∧
      ∫ s, ‖D (t, s)‖ ∂μIoi = |g t| * conicalLegendre 0 t * sinh t := fun t (ht : 0 < t) ↦ by
    have heq : EqOn (fun s ↦ D (t, s)) ((Ioo 0 t).indicator fun s ↦
        ((√2 / π) * |g t|) * (sinh t / √(cosh t - cosh s))) (Ioi 0) := fun s (hs : 0 < s) ↦ by
      by_cases h : s < t
      · have hm : s ∈ Ioo 0 t := ⟨hs, h⟩
        dsimp only [D]; rw [ite_eq_left h, indicator_of_mem hm]; ring
      · have hm : s ∉ Ioo 0 t := fun hh ↦ h hh.2
        simp [D, h, hm]
    have hint_c : IntegrableOn
        (fun s ↦ ((√2 / π) * |g t|) * (sinh t / √(cosh t - cosh s))) (Ioo 0 t) :=
      (sinh_div_sqrt_cosh_sub_integrableOn ht).const_mul _
    have hint_ind : IntegrableOn ((Ioo 0 t).indicator fun s ↦
        ((√2 / π) * |g t|) * (sinh t / √(cosh t - cosh s))) (Ioi 0) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hint_c |>.integrableOn
    refine ⟨hint_ind.congr_fun heq.symm measurableSet_Ioi, ?_⟩
    have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ D (t, s) := fun s (hs : 0 < s) ↦ by
      dsimp only [D]
      split_ifs with h
      · have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
        positivity
      · exact le_rfl
    change ∫ s in Ioi 0, ‖D (t, s)‖ = |g t| * conicalLegendre 0 t * sinh t
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ Real.norm_of_nonneg (hnn s hs),
      setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hleg0 := conicalLegendre_eq_integral_Ioo 0 ht
    simp only [zero_mul, cos_zero] at hleg0
    have heq2 : ∫ s in Ioo 0 t, ((√2 / π) * |g t|) * (sinh t / √(cosh t - cosh s)) =
        (|g t| * sinh t) * ((√2 / π) * ∫ s in Ioo 0 t, 1 / √(cosh t - cosh s)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [heq2, ← hleg0]; ring
  have hD_int : Integrable D (μIoi.prod μIoi) := by
    refine (integrable_prod_iff hD_meas).mpr ?_
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hD_slice_t t ht).1, ?_⟩
    have hcont_rhs : Continuous fun t : ℝ ↦ |g t| * conicalLegendre 0 t * sinh t :=
      (hg_cont.abs.mul (continuous_conicalLegendre.comp
        (continuous_const.prodMk continuous_id))).mul continuous_sinh
    have hsupp_rhs : HasCompactSupport (fun t : ℝ ↦ |g t| * conicalLegendre 0 t * sinh t) := by
      refine HasCompactSupport.intro (K := Icc δ R) isCompact_Icc fun t ht ↦ ?_
      rw [hsupp t ht, abs_zero, zero_mul, zero_mul]
    have hint_rhs : IntegrableOn (fun t : ℝ ↦ |g t| * conicalLegendre 0 t * sinh t) (Ioi 0) :=
      (hcont_rhs.integrable_of_hasCompactSupport hsupp_rhs).integrableOn
    exact hint_rhs.congr_fun (fun t ht ↦ ((hD_slice_t t ht).2).symm) measurableSet_Ioi
  have hK_int : Integrable K (μIoi.prod μIoi) := by
    refine hD_int.mono' hK_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hS_meas] with ⟨t, s⟩ ⟨(ht : 0 < t), (hs : 0 < s)⟩
    dsimp only [K, D]
    split_ifs with hlt
    · have hsh : 0 < sinh t := sinh_pos_iff.mpr ht
      have hpos : 0 < cosh t - cosh s :=
        sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hs, abs_of_pos ht]; exact hlt))
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity),
        abs_of_pos hsh, abs_of_pos (sqrt_pos.mpr hpos)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)) (sqrt_nonneg _)
    · simp
  have hfub := integral_prod_symm K hK_int
  have hlhs : ∫ t, (∫ s, K (t, s) ∂μIoi) ∂μIoi = mehlerTransform g μ := by
    rw [mehlerTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have heq : EqOn (fun s ↦ K (t, s)) ((Ioo 0 t).indicator fun s ↦
        (g t * sinh t) * ((√2 / π) * (cos (μ * s) / √(cosh t - cosh s)))) (Ioi 0) :=
      fun s (hs : 0 < s) ↦ by
        by_cases h : s < t
        · have hm : s ∈ Ioo 0 t := ⟨hs, h⟩
          dsimp only [K]; rw [ite_eq_left h, indicator_of_mem hm]; ring
        · have hm : s ∉ Ioo 0 t := fun hh ↦ h hh.2
          simp [K, h, hm]
    change ∫ s in Ioi 0, K (t, s) = g t * conicalLegendre μ t * sinh t
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul, integral_const_mul, ← conicalLegendre_eq_integral_Ioo μ ht]
    ring
  have hrhs : ∫ s, (∫ t, K (t, s) ∂μIoi) ∂μIoi =
      (1 / π) * ∫ s in Ioi (0 : ℝ), cos (μ * s) * abelTransform g s := by
    have hinner : EqOn (fun s ↦ ∫ t, K (t, s) ∂μIoi)
        (fun s ↦ (1 / π) * (cos (μ * s) * abelTransform g s)) (Ioi 0) := fun s (hs : 0 < s) ↦ by
      have heq : EqOn (fun t ↦ K (t, s)) ((Ioi s).indicator fun t ↦
          ((1 / π) * cos (μ * s) * √2) * (g t * sinh t / √(cosh t - cosh s))) (Ioi 0) :=
        fun t _ ↦ by
          by_cases h : s < t
          · dsimp only [K]; rw [ite_eq_left h, indicator_of_mem h]; ring
          · simp [K, h]
      change ∫ t in Ioi 0, K (t, s) = (1 / π) * (cos (μ * s) * abelTransform g s)
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hs.le),
        integral_const_mul, abelTransform_eq_integral_Ioi hs.le]
      ring
    change ∫ s in Ioi 0, (∫ t, K (t, s) ∂μIoi) =
      (1 / π) * ∫ s in Ioi (0 : ℝ), cos (μ * s) * abelTransform g s
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  have h1 := integral_prod K hK_int
  rw [hlhs] at h1
  rw [← h1, hfub, hrhs]

private lemma integral_univ_even {f : ℝ → ℝ} (hf_even : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have heq : (fun x : ℝ ↦ f |x|) = f := funext fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hf_even]
  simpa [heq] using (integral_comp_abs (f := f))

private lemma abelTransform_smooth_and_inversion {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0) :
    ContDiff ℝ ∞ (abelTransform g) ∧
      HasCompactSupport (abelTransform g) ∧
      ∀ {r : ℝ}, 0 < r →
        -(1 / (√2 * π)) * ∫ s in Ioi r, deriv (abelTransform g) s / √(cosh s - cosh r) = g r := by
  obtain ⟨δ, R, hδ, hδR, hsupp⟩ := exists_Icc_support_of_tsupport_subset_Ioi hg_supp hg_pos
  have hR_pos : 0 < R := hδ.trans hδR
  obtain ⟨φ, hφ_smooth, hφ_ge1, hφ_supp⟩ := smooth_arcosh_pullback hg_smooth hδ hsupp
  have hφ_csupp : HasCompactSupport φ :=
    HasCompactSupport.intro (K := Icc (cosh δ) (cosh R)) isCompact_Icc hφ_supp
  set M : ℝ := √(cosh R)
  have hM_pos : 0 < M := sqrt_pos.mpr (cosh_pos R)
  let H : ℝ → ℝ := fun x ↦ √2 * ∫ u in Icc (-M) M, φ (x + u ^ 2)
  have hH_smooth : ContDiff ℝ ∞ H := by
    have hpar : ContDiff ℝ ∞ (fun x : ℝ ↦ ∫ u in Icc (-M) M, φ (x + u ^ 2)) :=
      ContDiff.parametric_integral (𝕜 := ℝ) (f := fun x u : ℝ ↦ φ (x + u ^ 2))
        (k := Icc (-M) M) (s₀ := Icc (-M) M) isCompact_Icc Subset.rfl
        isCompact_Icc.measure_lt_top.ne (n := ⊤)
        (hφ_smooth.comp (contDiff_fst.add (contDiff_snd.pow 2)))
    exact contDiff_const.mul hpar
  have hH_eq_univ : ∀ x ≥ 1, H x = √2 * ∫ u : ℝ, φ (x + u ^ 2) := fun x hx ↦ by
    dsimp only [H]; congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ hφ_supp _ fun hmem ↦ hu ?_
    have hm2 : M ^ 2 = cosh R := sq_sqrt (cosh_pos R).le
    have hu2 : u ^ 2 ≤ M ^ 2 := by linarith [hmem.2]
    exact ⟨by nlinarith, by nlinarith⟩
  have hA_eq_H : abelTransform g = fun s ↦ H (cosh s) := by
    ext s
    rw [abelTransform_def, hH_eq_univ (cosh s) (one_le_cosh s),
      integral_univ_even (fun u ↦ by simp)]
    have heq : EqOn (fun u : ℝ ↦ φ (cosh s + u ^ 2))
        (fun u : ℝ ↦ g (arcosh (cosh s + u ^ 2))) (Ioi 0) := fun u _ ↦
      hφ_ge1 _ (by linarith [one_le_cosh s, sq_nonneg u])
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    ring
  have hA_smooth : ContDiff ℝ ∞ (abelTransform g) := by
    rw [hA_eq_H]; exact hH_smooth.comp contDiff_cosh
  have hA_supp : HasCompactSupport (abelTransform g) := by
    refine HasCompactSupport.intro (K := Icc (-R) R) isCompact_Icc fun s hs ↦ ?_
    rw [abelTransform_def]
    have hzero : ∀ u ∈ Ioi (0 : ℝ), g (arcosh (cosh s + u ^ 2)) = 0 := fun u hu ↦ by
      apply hsupp; intro hmem; apply hs
      have hs_abs : R < |s| := not_le.mp fun hle ↦ hs (abs_le.mp hle)
      have hcs : cosh R < cosh s := cosh_lt_cosh.mpr (by rw [abs_of_pos hR_pos]; exact hs_abs)
      have harc : R < arcosh (cosh s + u ^ 2) := by
        have hlt := (arcosh_lt_arcosh (cosh_pos R)
          (add_pos (cosh_pos s) (sq_pos_of_pos hu))).mpr (by linarith [sq_pos_of_pos hu])
        rwa [arcosh_cosh hR_pos.le] at hlt
      linarith [hmem.2]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
  have hH_deriv : ∀ {x : ℝ}, 1 ≤ x → HasDerivAt H (√2 * ∫ u : ℝ, deriv φ (x + u ^ 2)) x :=
    fun {x} hx1 ↦ by
      let F : ℝ → ℝ → ℝ := fun y u ↦ φ (y + u ^ 2)
      let F' : ℝ → ℝ → ℝ := fun y u ↦ deriv φ (y + u ^ 2)
      obtain ⟨B, hB⟩ := hφ_csupp.deriv.isCompact.exists_bound_of_continuousOn
        (hφ_smooth.continuous_deriv (by simp)).continuousOn
      have hB_all : ∀ z : ℝ, ‖deriv φ z‖ ≤ max B 0 := fun z ↦ by
        by_cases hz : z ∈ tsupport (deriv φ)
        · exact (hB z hz).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
      have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Icc (-M) M)) (s := univ) (x₀ := x) (F := F) (F' := F')
        (bound := fun _ ↦ max B 0) Filter.univ_mem
        (Eventually.of_forall fun _ ↦
          (hφ_smooth.continuous.comp
            (continuous_const.add (continuous_id.pow 2))).aestronglyMeasurable)
        ((hφ_smooth.continuous.comp
          (continuous_const.add (continuous_id.pow 2))).integrableOn_Icc)
        (((hφ_smooth.continuous_deriv (by simp)).comp
          (continuous_const.add (continuous_id.pow 2))).aestronglyMeasurable)
        (ae_of_all _ fun u y _ ↦ hB_all (y + u ^ 2))
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        (ae_of_all _ fun u y _ ↦ by
          have hd1 : HasDerivAt φ (deriv φ (y + u ^ 2)) (y + u ^ 2) :=
            (hφ_smooth.differentiable (by simp) _).hasDerivAt
          have hd2 : HasDerivAt (fun z : ℝ ↦ z + u ^ 2) 1 y :=
            (hasDerivAt_id' y).add_const (u ^ 2)
          exact (hd1.comp y hd2).congr_deriv (mul_one _))
      have h_eq : ∫ u in Icc (-M) M, deriv φ (x + u ^ 2) = ∫ u : ℝ, deriv φ (x + u ^ 2) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
        have hm2 : M ^ 2 = cosh R := sq_sqrt (cosh_pos R).le
        have habs : M < |u| := not_le.mp fun hle ↦ hu (abs_le.mp hle)
        have hu2 : M ^ 2 < u ^ 2 := by nlinarith [abs_nonneg u, sq_abs u]
        have hstrict : cosh R < x + u ^ 2 := by linarith
        have hev : φ =ᶠ[𝓝 (x + u ^ 2)] 0 := by
          filter_upwards [Ioi_mem_nhds hstrict] with z (hz : cosh R < z)
          exact hφ_supp z fun hm ↦ not_le_of_gt hz hm.2
        simpa using hev.deriv_eq
      have hdH : HasDerivAt H (√2 * ∫ u in Icc (-M) M, F' x u) x := hd_int.2.const_mul √2
      dsimp only [F'] at hdH
      rwa [h_eq] at hdH
  refine ⟨hA_smooth, hA_supp, ?_⟩
  intro r hr
  have hA_deriv : ∀ s > 0, deriv (abelTransform g) s = deriv H (cosh s) * sinh s := fun s _ ↦ by
    have hd : HasDerivAt (abelTransform g) (deriv H (cosh s) * sinh s) s := by
      rw [hA_eq_H]
      exact (hH_smooth.differentiable (by simp) (cosh s)).hasDerivAt.comp s (hasDerivAt_cosh s)
    exact hd.deriv
  obtain ⟨hψ_deriv, hψ_inj, hψ_img⟩ := sqrt_cosh_sub_bijOn_Ioi hr.le
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hψ_deriv hψ_inj (fun v : ℝ ↦ 2 * deriv H (cosh r + v ^ 2))
  rw [hψ_img] at hsub
  have hrhs_sub : ∫ s in Ioi r, |sinh s / (2 * √(cosh s - cosh r))| •
      (2 * deriv H (cosh r + √(cosh s - cosh r) ^ 2)) =
      ∫ s in Ioi r, deriv (abelTransform g) s / √(cosh s - cosh r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : r < s) ↦ ?_
    have hs_pos : 0 < s := hr.trans hs
    have hsh : 0 < sinh s := sinh_pos_iff.mpr hs_pos
    have hdiff : 0 < cosh s - cosh r :=
      sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hr, abs_of_pos hs_pos]; exact hs))
    rw [abs_of_pos (div_pos hsh (mul_pos zero_lt_two (sqrt_pos.mpr hdiff))),
      smul_eq_mul, sq_sqrt hdiff.le, add_sub_cancel, hA_deriv s hs_pos]
    have hne : √(cosh s - cosh r) ≠ 0 := (sqrt_pos.mpr hdiff).ne'
    field_simp [hne]
  rw [hrhs_sub] at hsub
  have hlhs_even : ∫ v in Ioi (0 : ℝ), 2 * deriv H (cosh r + v ^ 2) =
      √2 * ∫ v : ℝ, ∫ u : ℝ, deriv φ (cosh r + (v ^ 2 + u ^ 2)) := by
    rw [integral_const_mul, ← integral_univ_even (fun v ↦ by simp)]
    have heq_d : ∀ v : ℝ, deriv H (cosh r + v ^ 2) =
        √2 * ∫ u : ℝ, deriv φ (cosh r + (v ^ 2 + u ^ 2)) := fun v ↦ by
      have hx_ge : 1 ≤ cosh r + v ^ 2 := by linarith [one_le_cosh r, sq_nonneg v]
      simpa [add_assoc] using (hH_deriv hx_ge).deriv
    simp_rw [heq_d, integral_const_mul]
  let P : ℝ × ℝ → ℝ := fun p ↦ deriv φ (cosh r + (p.1 ^ 2 + p.2 ^ 2))
  have hP_cont : Continuous P :=
    (hφ_smooth.continuous_deriv (by simp)).comp
      (continuous_const.add ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
  have hP_supp : HasCompactSupport P := by
    refine HasCompactSupport.intro (K := Icc (-M) M ×ˢ Icc (-M) M)
      (isCompact_Icc.prod isCompact_Icc) fun p hp ↦ ?_
    have hstrict : cosh R < cosh r + (p.1 ^ 2 + p.2 ^ 2) := by
      have hm2 : M ^ 2 = cosh R := sq_sqrt (cosh_pos R).le
      by_cases hp1 : p.1 ∈ Icc (-M) M
      · have hp2 : p.2 ∉ Icc (-M) M := fun h2 ↦ hp ⟨hp1, h2⟩
        have habs : M < |p.2| := not_le.mp fun hle ↦ hp2 (abs_le.mp hle)
        have hsq : M ^ 2 < p.2 ^ 2 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
        linarith [one_le_cosh r, sq_nonneg p.1]
      · have habs : M < |p.1| := not_le.mp fun hle ↦ hp1 (abs_le.mp hle)
        have hsq : M ^ 2 < p.1 ^ 2 := by nlinarith [abs_nonneg p.1, sq_abs p.1]
        linarith [one_le_cosh r, sq_nonneg p.2]
    have hev : φ =ᶠ[𝓝 (cosh r + (p.1 ^ 2 + p.2 ^ 2))] 0 := by
      filter_upwards [Ioi_mem_nhds hstrict] with z (hz : cosh R < z)
      exact hφ_supp z fun hm ↦ not_le_of_gt hz hm.2
    simpa [P] using hev.deriv_eq
  have hP_int : Integrable P := hP_cont.integrable_of_hasCompactSupport hP_supp
  have hP_polar : ∫ v : ℝ, ∫ u : ℝ, deriv φ (cosh r + (v ^ 2 + u ^ 2)) = -π * g r := by
    change ∫ v : ℝ, ∫ u : ℝ, P (v, u) = -π * g r
    have hP_int' : Integrable P (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [← integral_prod P hP_int', ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm P]
    have hpol_eq : EqOn (fun p : ℝ × ℝ ↦ p.1 • P (polarCoord.symm p))
        (fun p : ℝ × ℝ ↦ p.1 * deriv φ (cosh r + p.1 ^ 2)) polarCoord.target := fun p _ ↦ by
      dsimp only [P, smul_eq_mul]
      rw [polarCoord_symm_apply]
      congr 3
      have hcs := cos_sq_add_sin_sq p.2
      calc (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2
          = p.1 ^ 2 * (cos p.2 ^ 2 + sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [hcs, mul_one]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol_eq]
    change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * deriv φ (cosh r + p.1 ^ 2) = -π * g r
    let q : ℝ → ℝ := fun ρ ↦ ρ * deriv φ (cosh r + ρ ^ 2)
    have hfub : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, q p.1 * (1 : ℝ) =
        (∫ ρ in Ioi (0 : ℝ), q ρ) * (∫ _ in Ioo (-π) π, (1 : ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul q (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) (Ioo (-π) π)
    have h1_eq : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 * deriv φ (cosh r + p.1 ^ 2)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, q p.1 * (1 : ℝ) := by
      simp [q]
    have hθ_val : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
      rw [MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_neg_eq_add,
        ← two_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
    rw [h1_eq, hfub, hθ_val]
    let Q : ℝ → ℝ := fun ρ ↦ (1 / 2 : ℝ) * φ (cosh r + ρ ^ 2)
    have hQ_smooth : ContDiff ℝ 1 Q :=
      contDiff_const.mul ((hφ_smooth.of_le (by simp)).comp
        (contDiff_const.add (contDiff_id.pow 2)))
    have hQ_supp : HasCompactSupport Q := by
      refine HasCompactSupport.intro (K := Icc (-M) M) isCompact_Icc fun ρ hρ ↦ ?_
      have hm2 : M ^ 2 = cosh R := sq_sqrt (cosh_pos R).le
      have habs : M < |ρ| := not_le.mp fun hle ↦ hρ (abs_le.mp hle)
      have hsq : M ^ 2 < ρ ^ 2 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
      have hvan := hφ_supp (cosh r + ρ ^ 2) fun hm ↦ by linarith [one_le_cosh r, hm.2]
      simp [Q, hvan]
    have hQ_deriv : ∀ ρ : ℝ, deriv Q ρ = q ρ := fun ρ ↦ by
      have hd1 : HasDerivAt φ (deriv φ (cosh r + ρ ^ 2)) (cosh r + ρ ^ 2) :=
        (hφ_smooth.differentiable (by simp) _).hasDerivAt
      have hd2 : HasDerivAt (fun ρ : ℝ ↦ cosh r + ρ ^ 2) (2 * ρ) ρ := by
        simpa using ((hasDerivAt_pow 2 ρ).const_add (cosh r))
      have hdQ : HasDerivAt Q ((1 / 2 : ℝ) * (deriv φ (cosh r + ρ ^ 2) * (2 * ρ))) ρ :=
        (hd1.comp ρ hd2).const_mul (1 / 2 : ℝ)
      rw [hdQ.deriv]; dsimp only [q]; ring
    have hftc := hQ_supp.integral_Ioi_deriv_eq hQ_smooth 0
    simp_rw [hQ_deriv] at hftc
    have hQ0 : Q 0 = (1 / 2 : ℝ) * g r := by
      simp [Q, hφ_ge1 (cosh r) (one_le_cosh r), arcosh_cosh hr.le]
    rw [hQ0] at hftc
    rw [hftc]; ring
  rw [← hsub, hlhs_even, hP_polar]
  have hpi : π ≠ 0 := pi_ne_zero
  have hsq2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hpi, hsq2]

private lemma fourier_abelTransform_and_deriv {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0) :
    Continuous (mehlerTransform g) ∧
      Integrable (fun μ : ℝ ↦ |μ| * |mehlerTransform g μ|) ∧
      Integrable (fun μ : ℝ ↦ |mehlerTransform g μ|) ∧
      ∀ s : ℝ, deriv (abelTransform g) s =
        -2 * ∫ μ in Ioi (0 : ℝ), μ * mehlerTransform g μ * sin (μ * s) := by
  obtain ⟨hA_smooth, hA_supp, _⟩ := abelTransform_smooth_and_inversion hg_smooth hg_supp hg_pos
  let Ac : ℝ → ℂ := fun t ↦ (abelTransform g t : ℂ)
  have hAc_smooth : ContDiff ℝ ∞ Ac := Complex.ofRealCLM.contDiff.comp hA_smooth
  have hAc_supp : HasCompactSupport Ac := hA_supp.comp_left Complex.ofReal_zero
  let F : 𝓢(ℝ, ℂ) := hAc_supp.toSchwartzMap hAc_smooth
  have hF_apply : ∀ t : ℝ, (F : ℝ → ℂ) t = (abelTransform g t : ℂ) := fun _ ↦ rfl
  have hF_fourier : ∀ ξ : ℝ, (𝓕 F) ξ = ((2 * π * mehlerTransform g (2 * π * ξ) : ℝ) : ℂ) :=
    fun ξ ↦ by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      have heq : (fun v : ℝ ↦ Complex.exp (↑(-2 * π * ⟪v, ξ⟫_ℝ) * Complex.I) • (F : ℝ → ℂ) v) =
          fun v : ℝ ↦ ((cos (2 * π * ξ * v) * abelTransform g v : ℝ) : ℂ) +
            ((-sin (2 * π * ξ * v) * abelTransform g v : ℝ) : ℂ) * Complex.I := by
        ext v
        rw [hF_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          smul_eq_mul]
        have hexp : Complex.exp (↑(-2 * π * (ξ * v)) * Complex.I) =
            ↑(cos (2 * π * ξ * v)) + ↑(-sin (2 * π * ξ * v)) * Complex.I := by
          have h1 : (↑(-2 * π * (ξ * v)) : ℂ) = (↑(-(2 * π * ξ * v)) : ℂ) := by push_cast; ring
          rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
        rw [hexp]; push_cast; ring
      rw [heq]
      have h_im_int : Integrable (fun v : ℝ ↦ -sin (2 * π * ξ * v) * abelTransform g v) :=
        ((continuous_sin.comp (continuous_const.mul continuous_id)).neg.mul
          hA_smooth.continuous).integrable_of_hasCompactSupport hA_supp.mul_left
      have h_re_int : Integrable (fun v : ℝ ↦ cos (2 * π * ξ * v) * abelTransform g v) :=
        ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
          hA_smooth.continuous).integrable_of_hasCompactSupport hA_supp.mul_left
      have h_odd : ∫ v : ℝ, -sin (2 * π * ξ * v) * abelTransform g v = 0 := by
        have hneg := integral_neg_eq_self
          (fun v : ℝ ↦ -sin (2 * π * ξ * v) * abelTransform g v) volume
        have hsimp : (fun v : ℝ ↦ -sin (2 * π * ξ * (-v)) * abelTransform g (-v)) =
            fun v : ℝ ↦ -(-sin (2 * π * ξ * v) * abelTransform g v) := by
          ext v; rw [abelTransform_neg, mul_neg, sin_neg]; ring
        rw [hsimp, integral_neg] at hneg
        linarith
      have hre_c : Integrable (fun v : ℝ ↦ ((cos (2 * π * ξ * v) * abelTransform g v : ℝ) : ℂ)) :=
        Complex.ofRealCLM.integrable_comp h_re_int
      have him_c : Integrable
          (fun v : ℝ ↦ ((-sin (2 * π * ξ * v) * abelTransform g v : ℝ) : ℂ) * Complex.I) :=
        (Complex.ofRealCLM.integrable_comp h_im_int).mul_const Complex.I
      rw [integral_add hre_c him_c, integral_mul_const, integral_complex_ofReal,
        integral_complex_ofReal, h_odd, Complex.ofReal_zero, zero_mul, add_zero]
      congr 1
      rw [integral_univ_even (fun v ↦ by rw [abelTransform_neg, mul_neg, cos_neg]),
        mehlerTransform_eq_fourierCos_abelTransform hg_smooth.continuous hg_supp hg_pos (2 * π * ξ)]
      field_simp [pi_ne_zero]
  have hM_eq : ∀ μ : ℝ, mehlerTransform g μ =
      (2 * π)⁻¹ * Complex.re ((𝓕 F) ((2 * π)⁻¹ * μ)) := fun μ ↦ by
    have h := hF_fourier ((2 * π)⁻¹ * μ)
    have hmul : 2 * π * ((2 * π)⁻¹ * μ) = μ := by field_simp [pi_ne_zero]
    rw [hmul] at h
    rw [h, Complex.ofReal_re]
    field_simp [pi_ne_zero]
  have hM_cont : Continuous (mehlerTransform g) := by
    rw [show mehlerTransform g = fun μ ↦ (2 * π)⁻¹ * Complex.re ((𝓕 F) ((2 * π)⁻¹ * μ)) from
      funext hM_eq]
    exact continuous_const.mul (Complex.continuous_re.comp
      ((𝓕 F).continuous.comp (continuous_const.mul continuous_id)))
  have h2pi_pos : 0 < 2 * π := by positivity
  have hM_int0 : Integrable (fun μ : ℝ ↦ |mehlerTransform g μ|) := by
    have hi := ((𝓕 F).integrable (μ := volume)).norm.comp_mul_left' (inv_ne_zero h2pi_pos.ne')
    have heq : (fun μ : ℝ ↦ |mehlerTransform g μ|) =
        fun μ ↦ (2 * π)⁻¹ * ‖(𝓕 F) ((2 * π)⁻¹ * μ)‖ := by
      ext μ
      have h := hF_fourier ((2 * π)⁻¹ * μ)
      have hmul : 2 * π * ((2 * π)⁻¹ * μ) = μ := by field_simp [pi_ne_zero]
      rw [hmul] at h
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos h2pi_pos]
      field_simp [pi_ne_zero]
    rw [heq]; exact hi.const_mul _
  have hM_int1 : Integrable (fun μ : ℝ ↦ |μ| * |mehlerTransform g μ|) := by
    have hi := ((𝓕 F).integrable_pow_mul volume 1).comp_mul_left' (inv_ne_zero h2pi_pos.ne')
    have heq : (fun μ : ℝ ↦ |μ| * |mehlerTransform g μ|) =
        fun μ ↦ ‖(2 * π)⁻¹ * μ‖ ^ 1 * ‖(𝓕 F) ((2 * π)⁻¹ * μ)‖ := by
      ext μ
      have h := hF_fourier ((2 * π)⁻¹ * μ)
      have hmul : 2 * π * ((2 * π)⁻¹ * μ) = μ := by field_simp [pi_ne_zero]
      rw [hmul] at h
      rw [h, pow_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_inv, abs_of_pos h2pi_pos]
      field_simp [pi_ne_zero]
    rw [heq]; exact hi
  have hA_inv : ∀ s : ℝ, abelTransform g s = ∫ μ : ℝ, mehlerTransform g μ * cos (μ * s) :=
    fun s ↦ by
    have hinv_fn := F.continuous.fourierInv_fourier_eq F.integrable (𝓕 F).integrable
    have hinv : Complex.re (𝓕⁻ (𝓕 (F : ℝ → ℂ)) s) = Complex.re ((F : ℝ → ℂ) s) :=
      congrArg (fun f : ℝ → ℂ ↦ Complex.re (f s)) hinv_fn
    rw [hF_apply, Complex.ofReal_re, ← SchwartzMap.fourier_coe, Real.fourierInv_eq'] at hinv
    rw [← hinv]
    have hre : Complex.re (∫ v : ℝ, Complex.exp (↑(2 * π * ⟪v, s⟫_ℝ) * Complex.I) • (𝓕 F) v) =
        ∫ v : ℝ, 2 * π * mehlerTransform g (2 * π * v) * cos (2 * π * v * s) := by
      have hint : Integrable
          (fun v : ℝ ↦ Complex.exp (↑(2 * π * ⟪v, s⟫_ℝ) * Complex.I) • (𝓕 F) v) := by
        refine ((𝓕 F).integrable (μ := volume)).norm.mono'
          (((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul
              continuous_const)).smul (𝓕 F).continuous).aestronglyMeasurable) ?_
        refine ae_of_all _ fun v ↦ ?_
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      change (Complex.reCLM (∫ v : ℝ, Complex.exp (↑(2 * π * ⟪v, s⟫_ℝ) * Complex.I) • (𝓕 F) v)) = _
      rw [← Complex.reCLM.integral_comp_comm hint]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hF_fourier v, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, smul_eq_mul]
      have hexp : Complex.exp (↑(2 * π * (s * v)) * Complex.I) *
          ↑(2 * π * mehlerTransform g (2 * π * v)) =
          ↑(2 * π * mehlerTransform g (2 * π * v) * cos (2 * π * v * s)) +
            ↑(2 * π * mehlerTransform g (2 * π * v) * sin (2 * π * v * s)) * Complex.I := by
        have h1 : (↑(2 * π * (s * v)) : ℂ) = (↑(2 * π * v * s) : ℂ) := by push_cast; ring
        rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [Complex.reCLM_apply, hexp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    rw [hre]
    have hchg := Measure.integral_comp_mul_left (fun μ : ℝ ↦ mehlerTransform g μ * cos (μ * s))
      (a := 2 * π)
    rw [abs_inv, abs_of_pos h2pi_pos, smul_eq_mul] at hchg
    have hpull : (∫ v : ℝ, 2 * π * mehlerTransform g (2 * π * v) * cos (2 * π * v * s)) =
        (2 * π) * ∫ x : ℝ, mehlerTransform g (2 * π * x) * cos (2 * π * x * s) := by
      rw [← integral_const_mul]; congr 1; ext v; ring
    rw [hpull, hchg, ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
  refine ⟨hM_cont, hM_int1, hM_int0, fun s ↦ ?_⟩
  let G : ℝ → ℝ → ℝ := fun y μ ↦ mehlerTransform g μ * cos (μ * y)
  let G' : ℝ → ℝ → ℝ := fun y μ ↦ -μ * mehlerTransform g μ * sin (μ * y)
  have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := univ) (x₀ := s) (F := G) (F' := G')
    (bound := fun μ ↦ |μ| * |mehlerTransform g μ|) Filter.univ_mem
    (Eventually.of_forall fun _ ↦
      (hM_cont.mul (continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (hM_int0.mono'
      (hM_cont.mul (continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun μ ↦ by
        dsimp only [G]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)))
    (((continuous_id.neg.mul hM_cont).mul
      (continuous_sin.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun μ y _ ↦ by
      dsimp only [G']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_sin_le_one _))
    hM_int1
    (ae_of_all _ fun μ y _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ μ * z) μ y := by
        simpa using (hasDerivAt_id' y).const_mul μ
      have hd1 : HasDerivAt (fun z : ℝ ↦ cos (μ * z)) (-sin (μ * y) * μ) y :=
        (hasDerivAt_cos (μ * y)).comp y hlin
      have hd2 := hd1.const_mul (mehlerTransform g μ)
      convert hd2 using 1; dsimp only [G']; ring)
  have hdA : HasDerivAt (abelTransform g) (∫ μ : ℝ, G' s μ) s := by
    rw [show abelTransform g = fun y ↦ ∫ μ : ℝ, G y μ from funext hA_inv]
    exact hd_int.2
  rw [hdA.deriv]
  have heven : ∀ μ : ℝ, G' s (-μ) = G' s μ := fun μ ↦ by
    dsimp only [G']; rw [mehlerTransform_neg]
    have hs1 : sin (-μ * s) = -sin (μ * s) := by rw [neg_mul, sin_neg]
    rw [hs1]; ring
  rw [integral_univ_even heven]
  have heq : (∫ μ in Ioi (0 : ℝ), G' s μ) =
      -(∫ μ in Ioi (0 : ℝ), μ * mehlerTransform g μ * sin (μ * s)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ by dsimp only [G']; ring
  rw [heq]; ring

/-- **Mehler–Fock pointwise inversion theorem**: for every smooth compactly supported
`g : ℝ → ℝ` with `tsupport g ⊆ (0, ∞)` and every `r > 0`,
`g r = ∫ μ in Ioi 0, mehlerTransform g μ * conicalLegendre μ r * μ * tanh (π * μ)`. -/
theorem mehlerTransform_inversion {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0)
    {r : ℝ} (hr : 0 < r) :
    g r = ∫ μ in Ioi (0 : ℝ), mehlerTransform g μ * conicalLegendre μ r * μ * tanh (π * μ) := by
  obtain ⟨_, _, hAbel_inv⟩ := abelTransform_smooth_and_inversion hg_smooth hg_supp hg_pos
  obtain ⟨hM_cont, hM_int1, _, hA_deriv⟩ := fourier_abelTransform_and_deriv hg_smooth hg_supp hg_pos
  rw [← hAbel_inv hr]
  have hshift_fn : ∀ f : ℝ → ℝ, ∫ s in Ioi r, f s = ∫ u in Ioi (0 : ℝ), f (r + u) := fun f ↦ by
    have h := integral_add_left_eq_self
      (μ := volume) (fun s : ℝ ↦ (Ioi r).indicator f s) r
    simp only [← integral_indicator measurableSet_Ioi] at h ⊢
    rw [← h]; congr 1; ext u
    by_cases hu : 0 < u
    · have hru : r < r + u := by linarith
      rw [indicator_of_mem hru, indicator_of_mem hu]
    · have hru : (r + u) ∉ Ioi r := fun hh : r < r + u ↦ hu (by linarith)
      rw [indicator_of_notMem hru, indicator_of_notMem hu]
  rw [hshift_fn (fun s ↦ deriv (abelTransform g) s / √(cosh s - cosh r))]
  let μIoi : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ := fun p ↦
    p.2 * mehlerTransform g p.2 * sin (p.2 * (r + p.1)) / √(cosh (r + p.1) - cosh r)
  have hS_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hK_meas : AEStronglyMeasurable K (μIoi.prod μIoi) := by
    have hcont : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      intro p ⟨(hp1 : 0 < p.1), _⟩
      have hpos : 0 < cosh (r + p.1) - cosh r :=
        sub_pos.mpr (cosh_lt_cosh.mpr
          (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith))
      have hnum_cont : Continuous fun q : ℝ × ℝ ↦
          q.2 * mehlerTransform g q.2 * sin (q.2 * (r + q.1)) :=
        (continuous_snd.mul (hM_cont.comp continuous_snd)).mul
          (continuous_sin.comp (continuous_snd.mul (continuous_const.add continuous_fst)))
      exact (ContinuousAt.div hnum_cont.continuousAt
        (Continuous.sqrt ((continuous_cosh.comp (continuous_const.add continuous_fst)).sub
          continuous_const)).continuousAt
        (sqrt_pos.mpr hpos).ne').continuousWithinAt
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable hS_meas
  let Du : ℝ → ℝ := fun u ↦
    if u < 2 then (√(sinh r))⁻¹ * u ^ (-(1 / 2 : ℝ)) else 4 * exp (-(1 / 2 : ℝ) * u)
  have hDu_int : IntegrableOn Du (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ (√(sinh r))⁻¹ * u ^ (-(1 / 2 : ℝ))) (Ioo 0 2) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr (by norm_num) |>.const_mul _
    have h2 : IntegrableOn (fun u : ℝ ↦ 4 * exp (-(1 / 2 : ℝ) * u)) (Ici 2) := by
      rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 2).const_mul 4
    have hunion : Ioi (0 : ℝ) = Ioo 0 2 ∪ Ici 2 := by
      ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hu ↦ (lt_or_ge u 2).imp (fun h ↦ ⟨hu, h⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ by linarith)⟩
    rw [hunion]
    exact IntegrableOn.union
      (h1.congr_fun (fun u hu ↦ by dsimp only [Du]; rw [ite_eq_left hu.2]) measurableSet_Ioo)
      (h2.congr_fun (fun u (hu : 2 ≤ u) ↦ by
        dsimp only [Du]; rw [ite_eq_right (not_lt.mpr hu)]) measurableSet_Ici)
  have hDu_bound : ∀ u > 0, 1 / √(cosh (r + u) - cosh r) ≤ Du u := fun u hu ↦ by
    have hprod : cosh (r + u) - cosh r = 2 * sinh (u / 2) * sinh (r + u / 2) := by
      have ha := cosh_add (r + u / 2) (u / 2)
      have hb := cosh_sub (r + u / 2) (u / 2)
      rw [show r + u / 2 + u / 2 = r + u by ring] at ha
      rw [show r + u / 2 - u / 2 = r by ring] at hb
      linarith
    dsimp only [Du]
    split_ifs with hlt
    · have hsh1 : u / 2 ≤ sinh (u / 2) := self_le_sinh_nonneg (by positivity)
      have hsh2 : sinh r ≤ sinh (r + u / 2) := sinh_le_sinh.mpr (by linarith)
      have hshr : 0 < sinh r := sinh_pos_iff.mpr hr
      have hge : sinh r * u ≤ cosh (r + u) - cosh r := by
        rw [hprod]; nlinarith [sinh_pos_iff.mpr (half_pos hu)]
      have hsq : √(sinh r) * √u ≤ √(cosh (r + u) - cosh r) := by
        rw [← sqrt_mul hshr.le]; exact sqrt_le_sqrt hge
      calc 1 / √(cosh (r + u) - cosh r)
          ≤ 1 / (√(sinh r) * √u) :=
            one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr hshr) (sqrt_pos.mpr hu)) hsq
        _ = (√(sinh r))⁻¹ * u ^ (-(1 / 2 : ℝ)) := by
            rw [one_div, mul_inv, sqrt_eq_rpow u, rpow_neg hu.le]
    · have hu2 : 2 ≤ u := not_lt.mp hlt
      have hexp_inv : exp (-(u / 2)) ≤ (1 / 2 : ℝ) := by
        have he1 : exp (-1 : ℝ) ≤ (1 / 2 : ℝ) := by
          have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
          rw [exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le zero_lt_two h2
        exact (exp_le_exp.mpr (by linarith)).trans he1
      have hsh_ge : exp (u / 2) / 4 ≤ sinh (u / 2) := by
        rw [sinh_eq]
        have hge1 : (1 : ℝ) ≤ exp (u / 2) := one_le_exp (by positivity)
        linarith
      have hsh2_ge : sinh (u / 2) ≤ sinh (r + u / 2) := sinh_le_sinh.mpr (by linarith)
      have hge : (exp (u / 2) / 4) ^ 2 ≤ cosh (r + u) - cosh r := by
        rw [hprod]
        have h1 : (exp (u / 2) / 4) ^ 2 ≤ 2 * (exp (u / 2) / 4) * (exp (u / 2) / 4) := by
          nlinarith [exp_pos (u / 2)]
        have h2 : 2 * (exp (u / 2) / 4) * (exp (u / 2) / 4) ≤ 2 * sinh (u / 2) * sinh (r + u / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsh_ge zero_le_two)
            (hsh_ge.trans hsh2_ge) (by positivity) (by linarith [exp_pos (u / 2)])
        exact h1.trans h2
      have hsq : exp (u / 2) / 4 ≤ √(cosh (r + u) - cosh r) := by
        rw [← sqrt_sq (by positivity : 0 ≤ exp (u / 2) / 4)]
        exact sqrt_le_sqrt hge
      calc 1 / √(cosh (r + u) - cosh r)
          ≤ 1 / (exp (u / 2) / 4) := one_div_le_one_div_of_le (by positivity) hsq
        _ = 4 * exp (-(1 / 2 : ℝ) * u) := by
            rw [one_div_div, div_eq_mul_inv, ← exp_neg]; congr 2; ring
  have hK_int : Integrable K (μIoi.prod μIoi) := by
    refine (hDu_int.mul_prod hM_int1.integrableOn).mono' hK_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem hS_meas] with ⟨u, μ⟩ ⟨(hu : 0 < u), _⟩
    dsimp only [K]
    have hpos : 0 < cosh (r + u) - cosh r :=
      sub_pos.mpr (cosh_lt_cosh.mpr (by rw [abs_of_pos hr, abs_of_pos (by linarith)]; linarith))
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (sqrt_pos.mpr hpos)]
    calc |μ| * |mehlerTransform g μ| * |sin (μ * (r + u))| / √(cosh (r + u) - cosh r)
        ≤ |μ| * |mehlerTransform g μ| * 1 / √(cosh (r + u) - cosh r) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by positivity)) (sqrt_nonneg _)
      _ = (1 / √(cosh (r + u) - cosh r)) * (|μ| * |mehlerTransform g μ|) := by ring
      _ ≤ Du u * (|μ| * |mehlerTransform g μ|) :=
          mul_le_mul_of_nonneg_right (hDu_bound u hu) (by positivity)
  have hfub := integral_prod_symm K hK_int
  have hlhs : ∫ u in Ioi (0 : ℝ), deriv (abelTransform g) (r + u) / √(cosh (r + u) - cosh r) =
      -2 * ∫ u, (∫ μ, K (u, μ) ∂μIoi) ∂μIoi := by
    change _ = -2 * ∫ u in Ioi 0, ∫ μ in Ioi 0, K (u, μ)
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [hA_deriv (r + u)]; dsimp only [K]
    have heq_in : ∫ μ in Ioi (0 : ℝ),
        μ * mehlerTransform g μ * sin (μ * (r + u)) / √(cosh (r + u) - cosh r) =
        (∫ μ in Ioi (0 : ℝ), μ * mehlerTransform g μ * sin (μ * (r + u))) /
          √(cosh (r + u) - cosh r) := by
      simp_rw [div_eq_mul_inv]; exact integral_mul_const _ _
    rw [heq_in]; ring
  have hrhs : ∫ μ, (∫ u, K (u, μ) ∂μIoi) ∂μIoi =
      (π / √2) * ∫ μ in Ioi (0 : ℝ),
        mehlerTransform g μ * conicalLegendre μ r * μ * tanh (π * μ) := by
    change ∫ μ in Ioi 0, (∫ u in Ioi 0, K (u, μ)) = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    have hu_eq : ∫ u in Ioi (0 : ℝ), K (u, μ) =
        (μ * mehlerTransform g μ) * ∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r) := by
      dsimp only [K]
      have h1 : (fun u : ℝ ↦ μ * mehlerTransform g μ * sin (μ * (r + u)) /
          √(cosh (r + u) - cosh r)) =
          fun u ↦ (μ * mehlerTransform g μ) *
            (sin (μ * (r + u)) / √(cosh (r + u) - cosh r)) := by ext u; ring
      rw [h1, integral_const_mul, ← hshift_fn (fun s ↦ sin (μ * s) / √(cosh s - cosh r))]
    rw [hu_eq]
    have hsin := integral_Ioi_sin_div_sqrt_cosh_sub μ hr.le
    have hsq2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
    have hpi : π ≠ 0 := pi_ne_zero
    have hsin' : ∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r) =
        (π / √2) * (tanh (π * μ) * conicalLegendre μ r) := by
      have hmul : (π / √2) * ((√2 / π) * ∫ s in Ioi r, sin (μ * s) / √(cosh s - cosh r)) =
          (π / √2) * (tanh (π * μ) * conicalLegendre μ r) := congrArg ((π / √2) * ·) hsin
      rw [← mul_assoc] at hmul
      have hc : (π / √2) * (√2 / π) = 1 := by field_simp [hpi, hsq2]
      rwa [hc, one_mul] at hmul
    rw [hsin']; ring
  have h1 := integral_prod K hK_int
  rw [hlhs, ← h1, hfub, hrhs]
  have hsq2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.mpr zero_lt_two).ne'
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp [hpi, hsq2]
  rw [sq_sqrt zero_lt_two.le]

private lemma continuous_tanh_pi_mul : Continuous (fun μ : ℝ ↦ tanh (π * μ)) := by
  simp_rw [tanh_eq_sinh_div_cosh]
  exact (continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (continuous_cosh.comp (continuous_const.mul continuous_id)) fun _ ↦ (cosh_pos _).ne'

private lemma tanh_pi_mul_pos_and_le_one {μ : ℝ} (hμ : 0 < μ) :
    0 < tanh (π * μ) ∧ tanh (π * μ) ≤ 1 := by
  rw [tanh_eq_sinh_div_cosh]
  exact ⟨div_pos (sinh_pos_iff.mpr (mul_pos pi_pos hμ)) (cosh_pos _),
    (div_le_one (cosh_pos _)).mpr (by rw [sinh_eq, cosh_eq]; linarith [exp_pos (-(π * μ))])⟩

/-- **Mehler–Fock Plancherel identity** on `(0, ∞)` with weight `sinh t`: for smooth compactly
supported `g : ℝ → ℝ` with `tsupport g ⊆ (0, ∞)`,
`∫ t in Ioi 0, g t ^ 2 * sinh t = ∫ μ in Ioi 0, mehlerTransform g μ ^ 2 * μ * tanh (π * μ)`. -/
theorem integral_sq_mul_sinh_eq_mehler {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0) :
    ∫ t in Ioi (0 : ℝ), g t ^ 2 * sinh t =
      ∫ μ in Ioi (0 : ℝ), mehlerTransform g μ ^ 2 * μ * tanh (π * μ) := by
  obtain ⟨hM_cont, hM_int1, _, _⟩ := fourier_abelTransform_and_deriv hg_smooth hg_supp hg_pos
  let μIoi : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ := fun p ↦
    g p.1 * sinh p.1 * mehlerTransform g p.2 * conicalLegendre p.2 p.1 * p.2 * tanh (π * p.2)
  have hK_cont : Continuous K :=
    ((((((hg_smooth.continuous.comp continuous_fst).mul (continuous_sinh.comp continuous_fst)).mul
      (hM_cont.comp continuous_snd)).mul
      (continuous_conicalLegendre.comp (continuous_snd.prodMk continuous_fst))).mul
      continuous_snd).mul (continuous_tanh_pi_mul.comp continuous_snd))
  have hgt_int : IntegrableOn (fun t : ℝ ↦ |g t| * sinh t) (Ioi 0) :=
    ((hg_smooth.continuous.abs.mul continuous_sinh).integrable_of_hasCompactSupport
      hg_supp.abs.mul_right).integrableOn
  have hK_int : Integrable K (μIoi.prod μIoi) := by
    refine (hgt_int.mul_prod hM_int1.integrableOn).mono' hK_cont.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      with ⟨t, μ⟩ ⟨(ht : 0 < t), (hμ : 0 < μ)⟩
    dsimp only [K]
    obtain ⟨hth_pos, hth_le⟩ := tanh_pi_mul_pos_and_le_one hμ
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (sinh_pos_iff.mpr ht), abs_of_pos hth_pos]
    calc |g t| * sinh t * |mehlerTransform g μ| * |conicalLegendre μ t| * |μ| * tanh (π * μ)
        ≤ |g t| * sinh t * |mehlerTransform g μ| * 1 * |μ| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_conicalLegendre_le_one μ t)
              (mul_nonneg (mul_nonneg (abs_nonneg _) (sinh_pos_iff.mpr ht).le) (abs_nonneg _)))
            (abs_nonneg μ)) hth_le hth_pos.le
            (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (sinh_pos_iff.mpr ht).le)
              (abs_nonneg _)) zero_le_one |> mul_nonneg <| abs_nonneg _)
      _ = (|g t| * sinh t) * (|μ| * |mehlerTransform g μ|) := by ring
  have hlhs : ∫ t, (∫ μ, K (t, μ) ∂μIoi) ∂μIoi = ∫ t in Ioi (0 : ℝ), g t ^ 2 * sinh t := by
    change ∫ t in Ioi 0, (∫ μ in Ioi 0, K (t, μ)) = _
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have heq : (fun μ : ℝ ↦ K (t, μ)) = fun μ ↦
        (g t * sinh t) * (mehlerTransform g μ * conicalLegendre μ t * μ * tanh (π * μ)) := by
      ext μ; dsimp only [K]; ring
    rw [heq, integral_const_mul, ← mehlerTransform_inversion hg_smooth hg_supp hg_pos ht]; ring
  have hrhs : ∫ μ, (∫ t, K (t, μ) ∂μIoi) ∂μIoi =
      ∫ μ in Ioi (0 : ℝ), mehlerTransform g μ ^ 2 * μ * tanh (π * μ) := by
    change ∫ μ in Ioi 0, (∫ t in Ioi 0, K (t, μ)) = _
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ ↦ ?_
    have heq : (fun t : ℝ ↦ K (t, μ)) = fun t ↦
        (mehlerTransform g μ * μ * tanh (π * μ)) * (g t * conicalLegendre μ t * sinh t) := by
      ext t; dsimp only [K]; ring
    rw [heq, integral_const_mul, ← mehlerTransform_def]; ring
  have h1 := integral_prod K hK_int
  rw [hlhs] at h1
  rw [← h1, integral_prod_symm K hK_int, hrhs]

/-- For `g ∈ C_c^\infty((0, ∞))`, the Plancherel integrand
`μ ↦ mehlerTransform g μ ^ 2 * μ * tanh (π * μ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_sq_mehlerTransform_mul_tanh {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_pos : tsupport g ⊆ Ioi 0) :
    IntegrableOn (fun μ : ℝ ↦ mehlerTransform g μ ^ 2 * μ * tanh (π * μ)) (Ioi 0) := by
  obtain ⟨hM_cont, hM_int1, _, _⟩ := fourier_abelTransform_and_deriv hg_smooth hg_supp hg_pos
  have hgt_int : IntegrableOn (fun t : ℝ ↦ |g t| * sinh t) (Ioi 0) :=
    ((hg_smooth.continuous.abs.mul continuous_sinh).integrable_of_hasCompactSupport
      hg_supp.abs.mul_right).integrableOn
  set C : ℝ := ∫ t in Ioi (0 : ℝ), |g t| * sinh t
  have hM_le : ∀ μ : ℝ, |mehlerTransform g μ| ≤ C := fun μ ↦ by
    have hbd : ∀ᵐ t ∂volume.restrict (Ioi 0),
        ‖g t * conicalLegendre μ t * sinh t‖ ≤ |g t| * sinh t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (sinh_pos_iff.mpr ht)]
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_conicalLegendre_le_one μ t) (abs_nonneg _))
        (sinh_pos_iff.mpr ht).le
    rw [mehlerTransform_def, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (hgt_int.mono' ((((hg_smooth.continuous.mul
        (continuous_conicalLegendre.comp (continuous_const.prodMk continuous_id))).mul
        continuous_sinh).norm).aestronglyMeasurable)
        (hbd.mono fun t ht ↦ by rwa [norm_norm])) hgt_int hbd)
  refine (hM_int1.integrableOn.const_mul C).mono'
    (((hM_cont.pow 2).mul continuous_id).mul continuous_tanh_pi_mul).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ (hμ : 0 < μ)
  obtain ⟨hth_pos, hth_le⟩ := tanh_pi_mul_pos_and_le_one hμ
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hth_pos]
  calc |mehlerTransform g μ| ^ 2 * |μ| * tanh (π * μ)
      ≤ |mehlerTransform g μ| ^ 2 * |μ| * 1 := mul_le_mul_of_nonneg_left hth_le (by positivity)
    _ = |mehlerTransform g μ| * (|μ| * |mehlerTransform g μ|) := by ring
    _ ≤ C * (|μ| * |mehlerTransform g μ|) :=
        mul_le_mul_of_nonneg_right (hM_le μ) (by positivity)

end Real
