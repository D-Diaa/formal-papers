module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adiabatic Compression, Compressor Complementarity, and Isothermal Reservoir Mass Balance

Reusable real-analytic foundations (under standard Lean axioms) for adiabatic gas compression,
unidirectional and bidirectional uncompressed-reverse compressor complementarity, symmetric
compressor–regulator ratio windows, and rigid isothermal reservoir mass conservation.

## Main definitions

- `PaperLib.AdiabaticCompression.isentropicExp`: the isentropic compression exponent
  $m(\gamma) = (\gamma - 1) / \gamma$.
- `PaperLib.AdiabaticCompression.specificWork`: adiabatic specific compression work per unit mass.
- `PaperLib.AdiabaticCompression.IsUnidirectionalCompressor`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor`: unidirectional and bidirectional
  (uncompressed-reverse) booster compressor complementarity laws.
- `PaperLib.AdiabaticCompression.IsInCRRatioWindow`,
  `PaperLib.AdiabaticCompression.IsCompressorRegulatorStation`: symmetric multiplicative ratio
  window and combined compressor–regulator station law.
- `PaperLib.AdiabaticCompression.IsReservoirMassBalance`,
  `PaperLib.AdiabaticCompression.IsInReservoirMassWindow`: rigid isothermal reservoir mass
  conservation ODE and stored-mass capacity window.

## Main results

- **Isentropic exponent & specific work**: `PaperLib.AdiabaticCompression.isentropicExp_pos`,
  `PaperLib.AdiabaticCompression.isentropicExp_lt_one`,
  `PaperLib.AdiabaticCompression.isentropicExp_mem_Ioo`,
  `PaperLib.AdiabaticCompression.strictMonoOn_isentropicExp_Ioi`,
  `PaperLib.AdiabaticCompression.specificWork_pos_of_one_lt`,
  `PaperLib.AdiabaticCompression.specificWork_nonneg_of_one_le`,
  `PaperLib.AdiabaticCompression.specificWork_neg_of_lt_one`,
  `PaperLib.AdiabaticCompression.specificWork_eq_zero_iff`,
  `PaperLib.AdiabaticCompression.hasDerivAt_specificWork`,
  `PaperLib.AdiabaticCompression.deriv_specificWork`,
  `PaperLib.AdiabaticCompression.strictMonoOn_specificWork_Ici`,
  `PaperLib.AdiabaticCompression.strictConcaveOn_specificWork_Ici`,
  `PaperLib.AdiabaticCompression.strictConcaveOn_specificWork_Ioi`,
  `PaperLib.AdiabaticCompression.concaveOn_specificWork_Ici`,
  `PaperLib.AdiabaticCompression.specificWork_le_linear`,
  `PaperLib.AdiabaticCompression.log_mul_le_specificWork`.
- **Compressor complementarity**: `PaperLib.AdiabaticCompression.tfae_mul_one_sub_nonpos`,
  `PaperLib.AdiabaticCompression.IsUnidirectionalCompressor.toBidirectional`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.ratio_eq_one_of_neg`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.rhoOut_eq_rhoIn_of_neg`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.specificWork_eq_zero_of_neg`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.power_nonneg`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.power_eq_zero_of_neg`,
  `PaperLib.AdiabaticCompression.power_pos_of_pos_and_one_lt`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.power_pos_of_ne_zero_and_one_lt`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.power_pos_iff`,
  `PaperLib.AdiabaticCompression.IsBidirectionalCompressor.power_eq_zero_iff`.
- **Compressor–regulator station**: `PaperLib.AdiabaticCompression.one_mem_isInCRRatioWindow`,
  `PaperLib.AdiabaticCompression.IsInCRRatioWindow.inv`,
  `PaperLib.AdiabaticCompression.IsInCRRatioWindow.pos`,
  `PaperLib.AdiabaticCompression.IsInCRRatioWindow.mono`,
  `PaperLib.AdiabaticCompression.isInCRRatioWindow_iff_abs_log_le`,
  `PaperLib.AdiabaticCompression.isLeast_crRatioWindow`,
  `PaperLib.AdiabaticCompression.isGreatest_crRatioWindow`,
  `PaperLib.AdiabaticCompression.IsCompressorRegulatorStation.symm`,
  `PaperLib.AdiabaticCompression.IsCompressorRegulatorStation.rhoJunc_lt_rhoWh_of_lt_one`,
  `PaperLib.AdiabaticCompression.IsCompressorRegulatorStation.rhoWh_lt_rhoJunc_of_one_lt`.
- **Isothermal reservoir mass balance**:
  `PaperLib.AdiabaticCompression.isReservoirMassBalance_iff_hasDerivAt_div`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.mono`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.integral_eq_sub`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.monotoneOn_of_nonneg`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.antitoneOn_of_nonpos`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.strictMonoOn_of_pos`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.strictAntiOn_of_neg`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.const_of_flow_eq_zero`,
  `PaperLib.AdiabaticCompression.IsReservoirMassBalance.eq_of_eq_init`,
  `PaperLib.AdiabaticCompression.isReservoirMassBalance_scale_iff`,
  `PaperLib.AdiabaticCompression.isInReservoirMassWindow_scale_iff`.

## References

- P. D. Lax, *Hyperbolic Systems of Conservation Laws and the Mathematical Theory of Shock Waves*,
  Society for Industrial and Applied Mathematics, 1973, `doi:10.1137/1.9781611970562`.
- H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, Applied
  Mathematical Sciences, Springer, 2011, `doi:10.1007/978-3-642-23911-3`.
- M. C. Steinbach, *On PDE solution in transient optimization of gas networks*, Journal of
  Computational and Applied Mathematics, 2006, `doi:10.1016/j.cam.2006.04.018`.
- M. Schmidt, M. C. Steinbach, and B. M. Willert, *High detail stationary optimization models for
  gas networks*, Optimization and Engineering, 2014, `doi:10.1007/s11081-014-9246-x`.
- S. Misra, M. W. Fisher, S. Backhaus, R. Bent, M. Chertkov, and F. Pan, *Optimal Compression in
  Natural Gas Networks: A Geometric Programming Approach*, IEEE Transactions on Control of Network
  Systems, 2014, `doi:10.1109/tcns.2014.2367360`.
-/

public section

open Set MeasureTheory

namespace PaperLib.AdiabaticCompression

section IsentropicWork

/-- The isentropic compression exponent $m(\gamma) = (\gamma - 1) / \gamma$. -/
noncomputable def isentropicExp (γ : ℝ) : ℝ := (γ - 1) / γ

/-- Definitional equality for `isentropicExp`. -/
theorem isentropicExp_def (γ : ℝ) : isentropicExp γ = (γ - 1) / γ := by rfl

@[simp, grind =] theorem isentropicExp_zero : isentropicExp 0 = 0 := by simp [isentropicExp]

@[simp, grind =] theorem isentropicExp_one : isentropicExp 1 = 0 := by simp [isentropicExp]

/-- For $\gamma \ne 0$, $m(\gamma) = 1 - \gamma^{-1}$. -/
theorem isentropicExp_eq_one_sub_inv {γ : ℝ} (hγ : γ ≠ 0) : isentropicExp γ = 1 - γ⁻¹ := by
  rw [isentropicExp_def, sub_div, div_self hγ, one_div]

/-- For $\gamma > 1$, the isentropic exponent is strictly positive. -/
theorem isentropicExp_pos {γ : ℝ} (hγ : 1 < γ) : 0 < isentropicExp γ :=
  div_pos (sub_pos.mpr hγ) (by linarith)

/-- For $\gamma > 0$, the isentropic exponent satisfies $m(\gamma) < 1$. -/
theorem isentropicExp_lt_one {γ : ℝ} (hγ : 0 < γ) : isentropicExp γ < 1 := by
  rw [isentropicExp_eq_one_sub_inv hγ.ne']; linarith [inv_pos.mpr hγ]

/-- For $\gamma > 1$, the isentropic exponent lies in $(0, 1)$. -/
theorem isentropicExp_mem_Ioo {γ : ℝ} (hγ : 1 < γ) : isentropicExp γ ∈ Ioo 0 1 :=
  ⟨isentropicExp_pos hγ, isentropicExp_lt_one (by linarith)⟩

/-- Derivative exponent identity $m(\gamma) - 1 = -1/\gamma$ for $\gamma \ne 0$. -/
theorem isentropicExp_sub_one {γ : ℝ} (hγ : γ ≠ 0) : isentropicExp γ - 1 = -(1 / γ) := by
  rw [isentropicExp_eq_one_sub_inv hγ, one_div]; ring

/-- The isentropic exponent is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_isentropicExp_Ioi : StrictMonoOn isentropicExp (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  rw [isentropicExp_eq_one_sub_inv (mem_Ioi.mp hγ₁).ne',
    isentropicExp_eq_one_sub_inv (mem_Ioi.mp hγ₂).ne']
  exact sub_lt_sub_left (inv_strictAnti₀ (mem_Ioi.mp hγ₁) hlt) 1

/-- Adiabatic specific compression work per unit mass
$W(R_s, \gamma, T_g, \alpha) = \frac{\gamma T_g}{\gamma - 1} R_s (\alpha^{m(\gamma)} - 1)$. -/
noncomputable def specificWork (R_s γ T_g α : ℝ) : ℝ :=
  (γ * T_g / (γ - 1)) * R_s * (α ^ isentropicExp γ - 1)

/-- Definitional equality for `specificWork`. -/
theorem specificWork_def (R_s γ T_g α : ℝ) :
    specificWork R_s γ T_g α = (γ * T_g / (γ - 1)) * R_s * (α ^ isentropicExp γ - 1) := by rfl

@[simp, grind =] theorem specificWork_one (R_s γ T_g : ℝ) : specificWork R_s γ T_g 1 = 0 := by
  simp [specificWork]

@[simp, grind =] theorem specificWork_zero_gasConst (γ T_g α : ℝ) :
    specificWork 0 γ T_g α = 0 := by simp [specificWork]

@[simp, grind =] theorem specificWork_zero_temp (R_s γ α : ℝ) :
    specificWork R_s γ 0 α = 0 := by simp [specificWork]

section WorkProps
variable {R_s γ T_g α : ℝ}

private lemma coeff_pos (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    0 < (γ * T_g / (γ - 1)) * R_s :=
  mul_pos (div_pos (mul_pos (by linarith) hT) (sub_pos.mpr hγ)) hR

private lemma coeff_nonneg (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) :
    0 ≤ (γ * T_g / (γ - 1)) * R_s :=
  mul_nonneg (div_nonneg (mul_nonneg (by linarith) hT) (sub_pos.mpr hγ).le) hR

/-- `specificWork` is strictly positive for $R_s > 0$, $\gamma > 1$, $T_g > 0$, $\alpha > 1$. -/
theorem specificWork_pos_of_one_lt (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) (hα : 1 < α) :
    0 < specificWork R_s γ T_g α := by
  rw [specificWork_def]
  exact mul_pos (coeff_pos hR hγ hT) (sub_pos.mpr (Real.one_lt_rpow hα (isentropicExp_pos hγ)))

/-- `specificWork` is nonnegative for $R_s \ge 0$, $\gamma > 1$, $T_g \ge 0$, $\alpha \ge 1$. -/
theorem specificWork_nonneg_of_one_le (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) (hα : 1 ≤ α) :
    0 ≤ specificWork R_s γ T_g α := by
  rw [specificWork_def]
  exact mul_nonneg (coeff_nonneg hR hγ hT)
    (sub_nonneg.mpr (Real.one_le_rpow hα (isentropicExp_pos hγ).le))

/-- `specificWork` is strictly negative for $0 \le \alpha < 1$, $R_s > 0$, $\gamma > 1$,
$T_g > 0$. -/
theorem specificWork_neg_of_lt_one (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) : specificWork R_s γ T_g α < 0 := by
  rw [specificWork_def]
  have hm : 0 < isentropicExp γ := isentropicExp_pos hγ
  have hr : α ^ isentropicExp γ < 1 := by
    rcases hα₀.eq_or_lt with rfl | hpos
    · rw [Real.zero_rpow hm.ne']; norm_num
    · exact Real.rpow_lt_one hpos.le hα₁ hm
  exact mul_neg_of_pos_of_neg (coeff_pos hR hγ hT) (sub_neg.mpr hr)

/-- For $R_s > 0$, $\gamma > 1$, $T_g > 0$, $\alpha \ge 0$, `specificWork` vanishes iff
$\alpha = 1$. -/
theorem specificWork_eq_zero_iff (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) (hα : 0 ≤ α) :
    specificWork R_s γ T_g α = 0 ↔ α = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy α 1 with hlt | heq | hgt
  · exact absurd h (specificWork_neg_of_lt_one hR hγ hT hα hlt).ne
  · exact heq
  · exact absurd h (specificWork_pos_of_one_lt hR hγ hT hgt).ne'

/-- Derivative of `specificWork` at $\alpha > 0$: $\partial_\alpha W = R_s T_g \alpha^{-1/\gamma}$
for $\gamma \ne 0, 1$. -/
theorem hasDerivAt_specificWork (hγ : γ ≠ 0) (hγ₁ : γ ≠ 1) (hα : 0 < α) :
    HasDerivAt (specificWork R_s γ T_g) (R_s * T_g * α ^ (-(1 / γ))) α := by
  have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ isentropicExp γ - 1)
      (isentropicExp γ * α ^ (isentropicExp γ - 1)) α := by
    simpa using (Real.hasDerivAt_rpow_const (p := isentropicExp γ) (Or.inl hα.ne')).sub_const 1
  have hval : (γ * T_g / (γ - 1)) * R_s * (isentropicExp γ * α ^ (isentropicExp γ - 1)) =
      R_s * T_g * α ^ (-(1 / γ)) := by
    rw [isentropicExp_sub_one hγ, isentropicExp_def]; field_simp [hγ, hsub]
  exact hval ▸ h1.const_mul ((γ * T_g / (γ - 1)) * R_s)

/-- Formula for `deriv (specificWork R_s γ T_g) α` at $\alpha > 0$ when $\gamma \ne 0, 1$. -/
theorem deriv_specificWork (hγ : γ ≠ 0) (hγ₁ : γ ≠ 1) (hα : 0 < α) :
    deriv (specificWork R_s γ T_g) α = R_s * T_g * α ^ (-(1 / γ)) :=
  (hasDerivAt_specificWork hγ hγ₁ hα).deriv

/-- Continuity of `specificWork R_s γ T_g` on $[0, \infty)$ for $\gamma > 1$. -/
theorem continuousOn_specificWork_Ici (hγ : 1 < γ) :
    ContinuousOn (specificWork R_s γ T_g) (Ici 0) :=
  (((Real.continuous_rpow_const (isentropicExp_pos hγ).le).sub continuous_const).const_mul
    _).continuousOn

/-- `specificWork` is strictly increasing on $[0, \infty)$ for $R_s, T_g > 0$, $\gamma > 1$. -/
theorem strictMonoOn_specificWork_Ici (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    StrictMonoOn (specificWork R_s γ T_g) (Ici 0) := by
  intro x hx y _ hlt
  rw [specificWork_def, specificWork_def]
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_right (Real.rpow_lt_rpow (mem_Ici.mp hx) hlt (isentropicExp_pos hγ)) 1)
    (coeff_pos hR hγ hT)

/-- `specificWork` is strictly concave on $[0, \infty)$ for $R_s, T_g > 0$, $\gamma > 1$. -/
theorem strictConcaveOn_specificWork_Ici (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    StrictConcaveOn ℝ (Ici 0) (specificWork R_s γ T_g) := by
  have hγ₀ : γ ≠ 0 := by linarith
  have hγ₁ : γ ≠ 1 := by linarith
  have hanti : StrictAntiOn (deriv (specificWork R_s γ T_g)) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y hy hlt
    rw [deriv_specificWork hγ₀ hγ₁ hx, deriv_specificWork hγ₀ hγ₁ hy]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg (mem_Ioi.mp hx) hlt
      (neg_lt_zero.mpr (one_div_pos.mpr (by linarith)))) (mul_pos hR hT)
  exact hanti.strictConcaveOn_of_deriv (convex_Ici 0) (continuousOn_specificWork_Ici hγ)

/-- `specificWork` is strictly concave on $(0, \infty)$ for $R_s, T_g > 0$, $\gamma > 1$. -/
theorem strictConcaveOn_specificWork_Ioi (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    StrictConcaveOn ℝ (Ioi 0) (specificWork R_s γ T_g) :=
  (strictConcaveOn_specificWork_Ici hR hγ hT).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-- `specificWork` is concave on $[0, \infty)$ for $R_s, T_g \ge 0$, $\gamma > 1$. -/
theorem concaveOn_specificWork_Ici (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) :
    ConcaveOn ℝ (Ici 0) (specificWork R_s γ T_g) := by
  rcases hR.eq_or_lt with rfl | hR'
  · have hfn : specificWork 0 γ T_g = fun _ ↦ (0 : ℝ) := by ext; simp
    rw [hfn]; exact concaveOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  · rcases hT.eq_or_lt with rfl | hT'
    · have hfn : specificWork R_s γ 0 = fun _ ↦ (0 : ℝ) := by ext; simp
      rw [hfn]; exact concaveOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
    · exact (strictConcaveOn_specificWork_Ici hR' hγ hT').concaveOn

/-- Concavity tangent upper bound at $\alpha = 1$:
$W(R_s, \gamma, T_g, \alpha) \le R_s T_g (\alpha - 1)$ for $\alpha, R_s, T_g \ge 0$,
$\gamma > 1$. -/
theorem specificWork_le_linear (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) (hα : 0 ≤ α) :
    specificWork R_s γ T_g α ≤ R_s * T_g * (α - 1) := by
  have hconc := concaveOn_specificWork_Ici hR hγ hT
  have hd1 : HasDerivAt (specificWork R_s γ T_g) (R_s * T_g) 1 := by
    simpa using hasDerivAt_specificWork (R_s := R_s) (T_g := T_g) (by linarith) (by linarith)
      zero_lt_one
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hle := hconc.le_slope_of_hasDerivAt hα (by norm_num) hlt hd1
    rw [slope_def_field, specificWork_one] at hle
    linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hle]
  · simp
  · have hle := hconc.slope_le_of_hasDerivAt (by norm_num) hα hgt hd1
    rw [slope_def_field, specificWork_one] at hle
    linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hle]

/-- Isothermal work lower bound: $R_s T_g \ln \alpha \le W(R_s, \gamma, T_g, \alpha)$ for
$\alpha > 0$, $R_s, T_g \ge 0$, $\gamma > 1$. -/
theorem log_mul_le_specificWork (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) (hα : 0 < α) :
    R_s * T_g * Real.log α ≤ specificWork R_s γ T_g α := by
  have hm_exp : Real.log α * isentropicExp γ ≤ α ^ isentropicExp γ - 1 := by
    have h1 := Real.add_one_le_exp (Real.log α * isentropicExp γ)
    rw [← Real.rpow_def_of_pos hα] at h1; linarith
  have hid : (γ * T_g / (γ - 1)) * R_s * (Real.log α * isentropicExp γ) =
      R_s * T_g * Real.log α := by
    have hγ₀ : γ ≠ 0 := by linarith
    have hsub : γ - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
    rw [isentropicExp_def]; field_simp [hγ₀, hsub]
  rw [← hid, specificWork_def]
  exact mul_le_mul_of_nonneg_left hm_exp (coeff_nonneg hR hγ hT)

/-- Positive compression power for $f > 0$, $\alpha > 1$, $R_s, T_g > 0$, $\gamma > 1$. -/
theorem power_pos_of_pos_and_one_lt {f : ℝ} (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g)
    (hf : 0 < f) (hα : 1 < α) : 0 < specificWork R_s γ T_g α * f :=
  mul_pos (specificWork_pos_of_one_lt hR hγ hT hα) hf

end WorkProps

end IsentropicWork

section CompressorComplementarity

/-- Four-way equivalence (`List.TFAE`) for the complementarity constraint $f (1 - \alpha) \le 0$
under $\alpha \ge 1$. -/
theorem tfae_mul_one_sub_nonpos {α f : ℝ} (hα : 1 ≤ α) :
    List.TFAE [f * (1 - α) ≤ 0, f < 0 → α = 1, 1 < α → 0 ≤ f, 0 ≤ f ∨ α = 1] := by
  tfae_have 1 → 2 := fun h hf ↦ by
    by_contra hne
    linarith [mul_pos_of_neg_of_neg hf (sub_neg.mpr (lt_of_le_of_ne hα (Ne.symm hne)))]
  tfae_have 2 → 3 := fun h hlt ↦ by
    by_contra hneg; push Not at hneg; exact hlt.ne' (h hneg)
  tfae_have 3 → 4 := fun h ↦ by
    rcases hα.eq_or_lt with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl (h hlt)
  tfae_have 4 → 1 := by
    rintro (hf | rfl)
    · exact mul_nonpos_of_nonneg_of_nonpos hf (sub_nonpos.mpr hα)
    · simp
  tfae_finish

/-- A unidirectional compressor allows forward flow only ($f \ge 0$) and boosts density by
$\alpha \ge 1$: $\rho_{\mathrm{out}} = \alpha \rho_{\mathrm{in}}$. -/
def IsUnidirectionalCompressor (ρ_in ρ_out α f : ℝ) : Prop :=
  ρ_out = α * ρ_in ∧ 0 ≤ f ∧ 1 ≤ α

/-- A bidirectional compressor allows uncompressed reverse flow: whenever $f < 0$, the
complementarity constraint $f (1 - \alpha) \le 0$ with $\alpha \ge 1$ forces $\alpha = 1$. -/
def IsBidirectionalCompressor (ρ_in ρ_out α f : ℝ) : Prop :=
  ρ_out = α * ρ_in ∧ 1 ≤ α ∧ f * (1 - α) ≤ 0

section CompressorProps
variable {ρ_in ρ_out α f R_s γ T_g : ℝ}

@[grind =] theorem isUnidirectionalCompressor_iff :
    IsUnidirectionalCompressor ρ_in ρ_out α f ↔ ρ_out = α * ρ_in ∧ 0 ≤ f ∧ 1 ≤ α := Iff.rfl

@[grind =] theorem isBidirectionalCompressor_iff :
    IsBidirectionalCompressor ρ_in ρ_out α f ↔ ρ_out = α * ρ_in ∧ 1 ≤ α ∧ f * (1 - α) ≤ 0 :=
  Iff.rfl

/-- Every unidirectional compressor state is also a bidirectional compressor state. -/
theorem IsUnidirectionalCompressor.toBidirectional (h : IsUnidirectionalCompressor ρ_in ρ_out α f) :
    IsBidirectionalCompressor ρ_in ρ_out α f :=
  ⟨h.1, h.2.2, mul_nonpos_of_nonneg_of_nonpos h.2.1 (sub_nonpos.mpr h.2.2)⟩

/-- Under reverse flow ($f < 0$), a bidirectional compressor enforces $\alpha = 1$. -/
theorem IsBidirectionalCompressor.ratio_eq_one_of_neg (h : IsBidirectionalCompressor ρ_in ρ_out α f)
    (hf : f < 0) : α = 1 :=
  ((tfae_mul_one_sub_nonpos h.2.1).out 1 2 : _ ↔ (f < 0 → α = 1)).mp h.2.2 hf

/-- Under strict compression ($\alpha > 1$), flow is nonnegative. -/
theorem IsBidirectionalCompressor.flow_nonneg_of_one_lt
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) (hα : 1 < α) : 0 ≤ f :=
  ((tfae_mul_one_sub_nonpos h.2.1).out 1 3 : _ ↔ (1 < α → 0 ≤ f)).mp h.2.2 hα

/-- Dichotomy for a bidirectional compressor: either $f \ge 0$ or $\alpha = 1$. -/
theorem IsBidirectionalCompressor.nonneg_or_ratio_eq_one
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) : 0 ≤ f ∨ α = 1 :=
  ((tfae_mul_one_sub_nonpos h.2.1).out 1 4).mp h.2.2

/-- Under reverse flow ($f < 0$), inlet and outlet densities coincide. -/
theorem IsBidirectionalCompressor.rhoOut_eq_rhoIn_of_neg
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) (hf : f < 0) : ρ_out = ρ_in := by
  rw [h.1, h.ratio_eq_one_of_neg hf, one_mul]

/-- Under reverse flow ($f < 0$), adiabatic specific work vanishes. -/
theorem IsBidirectionalCompressor.specificWork_eq_zero_of_neg
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) (R_s γ T_g : ℝ) (hf : f < 0) :
    specificWork R_s γ T_g α = 0 := by rw [h.ratio_eq_one_of_neg hf, specificWork_one]

/-- Compressor power $W \cdot f$ is nonnegative for $R_s, T_g \ge 0$, $\gamma > 1$. -/
theorem IsBidirectionalCompressor.power_nonneg (h : IsBidirectionalCompressor ρ_in ρ_out α f)
    (hR : 0 ≤ R_s) (hγ : 1 < γ) (hT : 0 ≤ T_g) : 0 ≤ specificWork R_s γ T_g α * f := by
  rcases h.nonneg_or_ratio_eq_one with hf | rfl
  · exact mul_nonneg (specificWork_nonneg_of_one_le hR hγ hT h.2.1) hf
  · simp

/-- Under reverse flow ($f < 0$), compressor power vanishes identically. -/
theorem IsBidirectionalCompressor.power_eq_zero_of_neg
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) (R_s γ T_g : ℝ) (hf : f < 0) :
    specificWork R_s γ T_g α * f = 0 := by
  rw [h.specificWork_eq_zero_of_neg R_s γ T_g hf, zero_mul]

/-- In a bidirectional state with $f \ne 0$ and $\alpha > 1$, compression power is strictly
positive ($R_s, T_g > 0$, $\gamma > 1$); complementarity rules out $f < 0$. -/
theorem IsBidirectionalCompressor.power_pos_of_ne_zero_and_one_lt
    (h : IsBidirectionalCompressor ρ_in ρ_out α f) (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g)
    (hf : f ≠ 0) (hα : 1 < α) : 0 < specificWork R_s γ T_g α * f :=
  power_pos_of_pos_and_one_lt hR hγ hT (lt_of_le_of_ne (h.flow_nonneg_of_one_lt hα) hf.symm) hα

/-- Exact characterization of strictly positive compression power ($R_s, T_g > 0$, $\gamma > 1$). -/
theorem IsBidirectionalCompressor.power_pos_iff (h : IsBidirectionalCompressor ρ_in ρ_out α f)
    (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    0 < specificWork R_s γ T_g α * f ↔ 0 < f ∧ 1 < α := by
  refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun ⟨hf, hα⟩ ↦ power_pos_of_pos_and_one_lt hR hγ hT hf hα⟩
  · by_contra hf'; push Not at hf'
    rcases hf'.eq_or_lt with rfl | hneg
    · simp at hpos
    · rw [h.power_eq_zero_of_neg R_s γ T_g hneg] at hpos; exact lt_irrefl 0 hpos
  · rcases h.2.1.eq_or_lt with rfl | hlt
    · simp at hpos
    · exact hlt

/-- Exact zero-power characterization ($R_s, T_g > 0$, $\gamma > 1$): power is $0$ iff
$\alpha = 1$ or $f = 0$. -/
theorem IsBidirectionalCompressor.power_eq_zero_iff (h : IsBidirectionalCompressor ρ_in ρ_out α f)
    (hR : 0 < R_s) (hγ : 1 < γ) (hT : 0 < T_g) :
    specificWork R_s γ T_g α * f = 0 ↔ α = 1 ∨ f = 0 := by
  rw [mul_eq_zero, specificWork_eq_zero_iff hR hγ hT (by linarith [h.2.1])]

end CompressorProps
end CompressorComplementarity

section CompressorRegulatorStation

/-- Symmetric multiplicative compression–regulation ratio window
$\alpha_{\max}^{-1} \le \alpha \le \alpha_{\max}$. -/
def IsInCRRatioWindow (α_max α : ℝ) : Prop := α_max⁻¹ ≤ α ∧ α ≤ α_max

/-- Combined compressor–regulator station linking junction density $\rho_{\mathrm{junc}}$ and
wellhead density $\rho_{\mathrm{wh}}$ by $\rho_{\mathrm{junc}} = \alpha \rho_{\mathrm{wh}}$
with $\alpha \in [\alpha_{\max}^{-1}, \alpha_{\max}]$. -/
def IsCompressorRegulatorStation (α_max ρ_junc ρ_wh α : ℝ) : Prop :=
  ρ_junc = α * ρ_wh ∧ IsInCRRatioWindow α_max α

section CRProps
variable {α_max α ρ_junc ρ_wh : ℝ}

@[simp, grind =]
theorem isInCRRatioWindow_iff : IsInCRRatioWindow α_max α ↔ α_max⁻¹ ≤ α ∧ α ≤ α_max := Iff.rfl

/-- Unit ratio $\alpha = 1$ lies in the symmetric window whenever $\alpha_{\max} \ge 1$. -/
theorem one_mem_isInCRRatioWindow (hmax : 1 ≤ α_max) : IsInCRRatioWindow α_max 1 :=
  ⟨inv_le_one_of_one_le₀ hmax, hmax⟩

/-- Every ratio inside a symmetric window with $\alpha_{\max} > 0$ is strictly positive. -/
theorem IsInCRRatioWindow.pos (hpos : 0 < α_max) (h : IsInCRRatioWindow α_max α) : 0 < α :=
  lt_of_lt_of_le (inv_pos.mpr hpos) h.1

/-- The symmetric ratio window is closed under inversion when $\alpha_{\max} > 0$. -/
theorem IsInCRRatioWindow.inv (hpos : 0 < α_max) (h : IsInCRRatioWindow α_max α) :
    IsInCRRatioWindow α_max α⁻¹ :=
  ⟨inv_anti₀ (h.pos hpos) h.2, by simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hpos) h.1⟩

/-- Monotonicity of the symmetric ratio window in the upper bound $\alpha_{\max} > 0$. -/
theorem IsInCRRatioWindow.mono {α_max₁ α_max₂ : ℝ} (hpos : 0 < α_max₁) (hle : α_max₁ ≤ α_max₂)
    (h : IsInCRRatioWindow α_max₁ α) : IsInCRRatioWindow α_max₂ α :=
  ⟨(inv_anti₀ hpos hle).trans h.1, h.2.trans hle⟩

/-- Logarithmic characterization: for $\alpha_{\max} \ge 1$ and $\alpha > 0$,
$\alpha_{\max}^{-1} \le \alpha \le \alpha_{\max}$ iff $|\ln \alpha| \le \ln \alpha_{\max}$. -/
theorem isInCRRatioWindow_iff_abs_log_le (hmax : 1 ≤ α_max) (hα : 0 < α) :
    IsInCRRatioWindow α_max α ↔ |Real.log α| ≤ Real.log α_max := by
  have hpos : 0 < α_max := by linarith
  rw [isInCRRatioWindow_iff, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, Real.log_le_log hα hhi⟩
    have h := Real.log_le_log (inv_pos.mpr hpos) hlo; rwa [Real.log_inv] at h
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, (Real.log_le_log_iff hα hpos).mp hhi⟩
    rw [← Real.log_le_log_iff (inv_pos.mpr hpos) hα, Real.log_inv]; exact hlo

/-- Least element of the symmetric ratio window for $\alpha_{\max} \ge 1$. -/
theorem isLeast_crRatioWindow (hmax : 1 ≤ α_max) :
    IsLeast {α : ℝ | IsInCRRatioWindow α_max α} α_max⁻¹ :=
  ⟨⟨le_rfl, (inv_le_one_of_one_le₀ hmax).trans hmax⟩, fun _ h ↦ h.1⟩

/-- Greatest element of the symmetric ratio window for $\alpha_{\max} \ge 1$. -/
theorem isGreatest_crRatioWindow (hmax : 1 ≤ α_max) :
    IsGreatest {α : ℝ | IsInCRRatioWindow α_max α} α_max :=
  ⟨⟨(inv_le_one_of_one_le₀ hmax).trans hmax, le_rfl⟩, fun _ h ↦ h.2⟩

@[simp, grind =]
theorem isCompressorRegulatorStation_iff :
    IsCompressorRegulatorStation α_max ρ_junc ρ_wh α ↔
      ρ_junc = α * ρ_wh ∧ IsInCRRatioWindow α_max α := Iff.rfl

/-- Inversion symmetry: swapping densities replaces $\alpha$ by $\alpha^{-1}$ for
$\alpha_{\max} > 0$. -/
theorem IsCompressorRegulatorStation.symm (hpos : 0 < α_max)
    (h : IsCompressorRegulatorStation α_max ρ_junc ρ_wh α) :
    IsCompressorRegulatorStation α_max ρ_wh ρ_junc α⁻¹ :=
  ⟨by rw [h.1, inv_mul_cancel_left₀ (h.2.pos hpos).ne'], h.2.inv hpos⟩

/-- In reduction mode ($\alpha < 1$) with $\rho_{\mathrm{wh}} > 0$, junction density is strictly
below wellhead density. -/
theorem IsCompressorRegulatorStation.rhoJunc_lt_rhoWh_of_lt_one
    (h : IsCompressorRegulatorStation α_max ρ_junc ρ_wh α) (hρ : 0 < ρ_wh) (hα : α < 1) :
    ρ_junc < ρ_wh := by rw [h.1]; nlinarith

/-- In compression mode ($\alpha > 1$) with $\rho_{\mathrm{wh}} > 0$, wellhead density is strictly
below junction density. -/
theorem IsCompressorRegulatorStation.rhoWh_lt_rhoJunc_of_one_lt
    (h : IsCompressorRegulatorStation α_max ρ_junc ρ_wh α) (hρ : 0 < ρ_wh) (hα : 1 < α) :
    ρ_wh < ρ_junc := by rw [h.1]; nlinarith

end CRProps
end CompressorRegulatorStation

section ReservoirMassBalance

/-- Mass conservation ODE for a rigid isothermal storage reservoir of constant volume $V$:
$\frac{d}{dt}(V \rho(t)) = f(t)$ for all $t \in S$ (division-free when $V = 0$). -/
def IsReservoirMassBalance (V : ℝ) (ρ f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt (fun s ↦ V * ρ s) (f t) t

/-- Capacity-window constraint for stored gas mass $\rho V \in [m_{\min}, m_{\max}]$. -/
def IsInReservoirMassWindow (V m_min m_max ρ : ℝ) : Prop := m_min ≤ ρ * V ∧ ρ * V ≤ m_max

section ReservoirProps
variable {V a b : ℝ} {ρ f : ℝ → ℝ} {S : Set ℝ}

@[grind =] theorem isReservoirMassBalance_iff :
    IsReservoirMassBalance V ρ f S ↔ ∀ t ∈ S, HasDerivAt (fun s ↦ V * ρ s) (f t) t := Iff.rfl

/-- For $V \ne 0$, `IsReservoirMassBalance V ρ f S` is equivalent to $\dot{\rho} = f / V$ on $S$. -/
theorem isReservoirMassBalance_iff_hasDerivAt_div (hV : V ≠ 0) :
    IsReservoirMassBalance V ρ f S ↔ ∀ t ∈ S, HasDerivAt ρ (f t / V) t := by
  constructor
  · intro h t ht
    have hfun : (fun s ↦ V⁻¹ * (V * ρ s)) = ρ := funext fun s ↦ inv_mul_cancel_left₀ hV (ρ s)
    exact (div_eq_inv_mul (f t) V).symm ▸ hfun ▸ (h t ht).const_mul V⁻¹
  · intro h t ht
    exact (mul_div_cancel₀ (f t) hV) ▸ (h t ht).const_mul V

/-- Pointwise density derivative $\dot{\rho}(t) = f(t)/V$ when $V \ne 0$. -/
theorem IsReservoirMassBalance.hasDerivAt_div (h : IsReservoirMassBalance V ρ f S) (hV : V ≠ 0)
    {t : ℝ} (ht : t ∈ S) : HasDerivAt ρ (f t / V) t :=
  (isReservoirMassBalance_iff_hasDerivAt_div hV).mp h t ht

/-- Antitonicity (restriction) of `IsReservoirMassBalance` in the time domain $S$. -/
theorem IsReservoirMassBalance.mono {S₁ S₂ : Set ℝ} (h : IsReservoirMassBalance V ρ f S₂)
    (hsub : S₁ ⊆ S₂) : IsReservoirMassBalance V ρ f S₁ := fun t ht ↦ h t (hsub ht)

/-- Integral mass balance: $\int_a^b f(t)\,dt = V (\rho(b) - \rho(a))$ for $a \le b$,
$[a, b] \subseteq S$, and interval-integrable $f$. -/
theorem IsReservoirMassBalance.integral_eq_sub (h : IsReservoirMassBalance V ρ f S)
    (hab : a ≤ b) (hS : Icc a b ⊆ S) (hint : IntervalIntegrable f volume a b) :
    ∫ t in a..b, f t = V * (ρ b - ρ a) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun s ↦ V * ρ s) (f x) x := fun x hx ↦
    h x (hS (uIcc_of_le hab ▸ hx))
  simpa [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma continuousOn_of_massBalance (h : IsReservoirMassBalance V ρ f S) (hV : V ≠ 0)
    (hS : Icc a b ⊆ S) : ContinuousOn ρ (Icc a b) :=
  fun _ ht ↦ (h.hasDerivAt_div hV (hS ht)).continuousAt.continuousWithinAt

private lemma diffOn_interior_of_massBalance (h : IsReservoirMassBalance V ρ f S) (hV : V ≠ 0)
    (hS : Icc a b ⊆ S) : DifferentiableOn ℝ ρ (interior (Icc a b)) := fun _ ht ↦
  (h.hasDerivAt_div hV (hS (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht)))).differentiableAt
    |>.differentiableWithinAt

private lemma deriv_eq_div_of_massBalance (h : IsReservoirMassBalance V ρ f S) (hV : V ≠ 0)
    (hS : Icc a b ⊆ S) {t : ℝ} (ht : t ∈ interior (Icc a b)) : deriv ρ t = f t / V :=
  (h.hasDerivAt_div hV (hS (Ioo_subset_Icc_self (by rwa [interior_Icc] at ht)))).deriv

/-- If $V > 0$ and $f \ge 0$ on $(a, b)$, then $\rho$ is monotone nondecreasing on $[a, b]$. -/
theorem IsReservoirMassBalance.monotoneOn_of_nonneg (h : IsReservoirMassBalance V ρ f S)
    (hV : 0 < V) (hS : Icc a b ⊆ S) (hf : ∀ t ∈ Ioo a b, 0 ≤ f t) : MonotoneOn ρ (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (continuousOn_of_massBalance h hV.ne' hS)
    (diffOn_interior_of_massBalance h hV.ne' hS) fun t ht ↦ by
      rw [deriv_eq_div_of_massBalance h hV.ne' hS ht]
      exact div_nonneg (hf t (by rwa [interior_Icc] at ht)) hV.le

/-- If $V > 0$ and $f \le 0$ on $(a, b)$, then $\rho$ is antitone nonincreasing on $[a, b]$. -/
theorem IsReservoirMassBalance.antitoneOn_of_nonpos (h : IsReservoirMassBalance V ρ f S)
    (hV : 0 < V) (hS : Icc a b ⊆ S) (hf : ∀ t ∈ Ioo a b, f t ≤ 0) : AntitoneOn ρ (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) (continuousOn_of_massBalance h hV.ne' hS)
    (diffOn_interior_of_massBalance h hV.ne' hS) fun t ht ↦ by
      rw [deriv_eq_div_of_massBalance h hV.ne' hS ht]
      exact div_nonpos_of_nonpos_of_nonneg (hf t (by rwa [interior_Icc] at ht)) hV.le

/-- If $V > 0$ and $f > 0$ on $(a, b)$, then $\rho$ is strictly increasing on $[a, b]$. -/
theorem IsReservoirMassBalance.strictMonoOn_of_pos (h : IsReservoirMassBalance V ρ f S)
    (hV : 0 < V) (hS : Icc a b ⊆ S) (hf : ∀ t ∈ Ioo a b, 0 < f t) : StrictMonoOn ρ (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_of_massBalance h hV.ne' hS) fun t ht ↦ by
    rw [deriv_eq_div_of_massBalance h hV.ne' hS ht]
    exact div_pos (hf t (by rwa [interior_Icc] at ht)) hV

/-- If $V > 0$ and $f < 0$ on $(a, b)$, then $\rho$ is strictly decreasing on $[a, b]$. -/
theorem IsReservoirMassBalance.strictAntiOn_of_neg (h : IsReservoirMassBalance V ρ f S)
    (hV : 0 < V) (hS : Icc a b ⊆ S) (hf : ∀ t ∈ Ioo a b, f t < 0) : StrictAntiOn ρ (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) (continuousOn_of_massBalance h hV.ne' hS) fun t ht ↦ by
    rw [deriv_eq_div_of_massBalance h hV.ne' hS ht]
    exact div_neg_of_neg_of_pos (hf t (by rwa [interior_Icc] at ht)) hV

/-- Zero-flow invariance: if $V \ne 0$ and $f = 0$ on $(a, b)$ with $[a, b] \subseteq S$, then
$\rho$ is constant on $[a, b]$. -/
theorem IsReservoirMassBalance.const_of_flow_eq_zero (h : IsReservoirMassBalance V ρ f S)
    (hV : V ≠ 0) (hS : Icc a b ⊆ S) (hf : ∀ t ∈ Ioo a b, f t = 0)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : ρ x = ρ y := by
  have hzero : ∀ t ∈ interior (Icc a b), deriv ρ t = 0 := fun t ht ↦ by
    rw [deriv_eq_div_of_massBalance h hV hS ht, hf t (by rwa [interior_Icc] at ht), zero_div]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (continuousOn_of_massBalance h hV hS) (diffOn_interior_of_massBalance h hV hS)
    fun t ht ↦ (hzero t ht).ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (continuousOn_of_massBalance h hV hS) (diffOn_interior_of_massBalance h hV hS)
    fun t ht ↦ (hzero t ht).le
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

/-- Initial-value uniqueness: two densities satisfying the same reservoir mass balance on
$[a, b]$ with $V \ne 0$ and equal value at $a$ agree throughout $[a, b]$. -/
theorem IsReservoirMassBalance.eq_of_eq_init {ρ₁ ρ₂ : ℝ → ℝ}
    (h₁ : IsReservoirMassBalance V ρ₁ f S) (h₂ : IsReservoirMassBalance V ρ₂ f S) (hV : V ≠ 0)
    (hS : Icc a b ⊆ S) (hinit : ρ₁ a = ρ₂ a) {t : ℝ} (ht : t ∈ Icc a b) : ρ₁ t = ρ₂ t := by
  have hdiff : IsReservoirMassBalance V (fun s ↦ ρ₁ s - ρ₂ s) (fun _ ↦ 0) S := by
    rw [isReservoirMassBalance_iff_hasDerivAt_div hV]
    intro s hs
    exact (by simp : f s / V - f s / V = 0 / V) ▸
      (h₁.hasDerivAt_div hV hs).sub (h₂.hasDerivAt_div hV hs)
  have hconst := hdiff.const_of_flow_eq_zero hV hS (fun _ _ ↦ rfl) ht ⟨le_rfl, ht.1.trans ht.2⟩
  linarith

/-- Non-dimensional scaling equivalence for the reservoir mass conservation ODE under
$\hat{\rho}(\hat{t}) = \rho(t_0 \hat{t}) / \rho_0$, $\hat{V} = V / V_0$,
$\hat{f}(\hat{t}) = f(t_0 \hat{t}) / f_0$ with $\rho_0 \ne 0$, $V_0 \ne 0$, and
$\rho_0 V_0 = f_0 t_0$. -/
theorem isReservoirMassBalance_scale_iff {ρ₀ V₀ f₀ t₀ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hV₀ : V₀ ≠ 0) (hdim : ρ₀ * V₀ = f₀ * t₀) :
    IsReservoirMassBalance (V / V₀) (fun s ↦ ρ (t₀ * s) / ρ₀) (fun s ↦ f (t₀ * s) / f₀)
      ((fun s ↦ t₀ * s) ⁻¹' S) ↔ IsReservoirMassBalance V ρ f S := by
  have hprod : f₀ * t₀ ≠ 0 := hdim ▸ mul_ne_zero hρ₀ hV₀
  have hf₀ : f₀ ≠ 0 := left_ne_zero_of_mul hprod
  have ht₀ : t₀ ≠ 0 := right_ne_zero_of_mul hprod
  constructor
  · intro h t ht
    have hmem : t / t₀ ∈ (fun s ↦ t₀ * s) ⁻¹' S := by
      change t₀ * (t / t₀) ∈ S; rwa [mul_div_cancel₀ _ ht₀]
    have hlin : HasDerivAt (fun s : ℝ ↦ s / t₀) (1 / t₀) t := by
      simpa using (hasDerivAt_id t).div_const t₀
    have hmul := ((h (t / t₀) hmem).comp t hlin).const_mul (ρ₀ * V₀)
    have hval : ρ₀ * V₀ * (f (t₀ * (t / t₀)) / f₀ * (1 / t₀)) = f t := by
      rw [mul_div_cancel₀ _ ht₀, hdim]; field_simp [hf₀, ht₀]
    refine (hval ▸ hmul).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]; rw [mul_div_cancel₀ _ ht₀]; field_simp [hρ₀, hV₀]
  · intro h t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ t₀ * s) t₀ t := by
      simpa using (hasDerivAt_id t).const_mul t₀
    have hdiv := ((h (t₀ * t) ht).comp t hlin).div_const (ρ₀ * V₀)
    have hval : f (t₀ * t) * t₀ / (ρ₀ * V₀) = f (t₀ * t) / f₀ := by
      rw [hdim]; field_simp [hf₀, ht₀]
    refine (hval ▸ hdiv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]; field_simp [hρ₀, hV₀]

end ReservoirProps

@[simp, grind =]
theorem isInReservoirMassWindow_iff {V m_min m_max ρ : ℝ} :
    IsInReservoirMassWindow V m_min m_max ρ ↔ m_min ≤ ρ * V ∧ ρ * V ≤ m_max := Iff.rfl

/-- Non-dimensional scaling equivalence for `IsInReservoirMassWindow` under $\rho_0 > 0$ and
$V_0 > 0$. -/
theorem isInReservoirMassWindow_scale_iff {V m_min m_max ρ ρ₀ V₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hV₀ : 0 < V₀) :
    IsInReservoirMassWindow (V / V₀) (m_min / (ρ₀ * V₀)) (m_max / (ρ₀ * V₀)) (ρ / ρ₀) ↔
      IsInReservoirMassWindow V m_min m_max ρ := by
  have hm₀ : 0 < ρ₀ * V₀ := mul_pos hρ₀ hV₀
  have heq : (ρ / ρ₀) * (V / V₀) = (ρ * V) / (ρ₀ * V₀) := by ring
  rw [isInReservoirMassWindow_iff, isInReservoirMassWindow_iff, heq,
    div_le_div_iff_of_pos_right hm₀, div_le_div_iff_of_pos_right hm₀]

end ReservoirMassBalance

section Witnesses

/-- Concrete evaluation witness: $m(2) = 1/2$. -/
theorem isentropicExp_two : isentropicExp 2 = 1 / 2 := by norm_num [isentropicExp]

/-- Concrete evaluation witness: $W(1, 2, 1, 4) = 2$. -/
theorem specificWork_one_two_one_four : specificWork 1 2 1 4 = 2 := by
  rw [specificWork_def, isentropicExp_two]
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

/-- Positive witness for `IsUnidirectionalCompressor`. -/
theorem exists_isUnidirectionalCompressor :
    ∃ ρ_in ρ_out α f : ℝ, IsUnidirectionalCompressor ρ_in ρ_out α f :=
  ⟨2, 4, 2, 3, by rw [isUnidirectionalCompressor_iff]; norm_num⟩

/-- Negative witness for `IsUnidirectionalCompressor` (reverse flow violates $f \ge 0$). -/
theorem exists_not_isUnidirectionalCompressor :
    ∃ ρ_in ρ_out α f : ℝ, ¬ IsUnidirectionalCompressor ρ_in ρ_out α f :=
  ⟨2, 2, 1, -1, by rw [isUnidirectionalCompressor_iff]; norm_num⟩

/-- Strict separation witness: uncompressed reverse flow satisfies `IsBidirectionalCompressor`
while failing `IsUnidirectionalCompressor`. -/
theorem exists_bidirectional_not_unidirectional :
    ∃ ρ_in ρ_out α f : ℝ,
      IsBidirectionalCompressor ρ_in ρ_out α f ∧ ¬ IsUnidirectionalCompressor ρ_in ρ_out α f :=
  ⟨2, 2, 1, -1, by rw [isBidirectionalCompressor_iff, isUnidirectionalCompressor_iff]; norm_num⟩

/-- Alternating two-regime witness for `IsBidirectionalCompressor`: forward compression for
$t \ge 0$ ($\alpha = 2$, $f = 3$) and uncompressed reverse flow for $t < 0$ ($\alpha = 1$,
$f = -1$). -/
private theorem exists_alternating_bidirectional_witness :
    ∃ (ρ_in ρ_out α f : ℝ → ℝ),
      (∀ t : ℝ, IsBidirectionalCompressor (ρ_in t) (ρ_out t) (α t) (f t)) ∧
      (∃ t : ℝ, IsUnidirectionalCompressor (ρ_in t) (ρ_out t) (α t) (f t) ∧ 1 < α t) ∧
      (∃ t : ℝ, ¬ IsUnidirectionalCompressor (ρ_in t) (ρ_out t) (α t) (f t)) := by
  classical
  refine ⟨fun _ ↦ 2, fun t ↦ if 0 ≤ t then 4 else 2,
    fun t ↦ if 0 ≤ t then 2 else 1, fun t ↦ if 0 ≤ t then 3 else -1, ?_,
    ⟨1, by rw [isUnidirectionalCompressor_iff]; norm_num⟩,
    ⟨-1, by rw [isUnidirectionalCompressor_iff]; norm_num⟩⟩
  intro t; dsimp only; rw [isBidirectionalCompressor_iff]; split_ifs <;> norm_num

/-- Negative witness for `IsBidirectionalCompressor` (compression under reverse flow). -/
theorem exists_not_isBidirectionalCompressor :
    ∃ ρ_in ρ_out α f : ℝ, ¬ IsBidirectionalCompressor ρ_in ρ_out α f :=
  ⟨2, 4, 2, -1, by rw [isBidirectionalCompressor_iff]; norm_num⟩

/-- Positive witness for `IsInCRRatioWindow`. -/
theorem exists_isInCRRatioWindow : ∃ α_max α : ℝ, IsInCRRatioWindow α_max α :=
  ⟨2, 1 / 2, by norm_num⟩

/-- Negative witness for `IsInCRRatioWindow`. -/
theorem exists_not_isInCRRatioWindow : ∃ α_max α : ℝ, ¬ IsInCRRatioWindow α_max α :=
  ⟨2, 3, by norm_num⟩

/-- Positive witnesses for `IsCompressorRegulatorStation` in compression ($\alpha > 1$) and
reduction ($\alpha < 1$) modes. -/
theorem exists_isCompressorRegulatorStation_both_modes :
    (∃ α_max ρ_junc ρ_wh α : ℝ, IsCompressorRegulatorStation α_max ρ_junc ρ_wh α ∧ 1 < α) ∧
    (∃ α_max ρ_junc ρ_wh α : ℝ, IsCompressorRegulatorStation α_max ρ_junc ρ_wh α ∧ α < 1) :=
  ⟨⟨2, 6, 3, 2, by norm_num⟩, ⟨2, 3, 6, 1 / 2, by norm_num⟩⟩

/-- Negative witness for `IsCompressorRegulatorStation`. -/
theorem exists_not_isCompressorRegulatorStation :
    ∃ α_max ρ_junc ρ_wh α : ℝ, ¬ IsCompressorRegulatorStation α_max ρ_junc ρ_wh α :=
  ⟨2, 9, 3, 3, by norm_num⟩

/-- Positive non-constant witness for `IsReservoirMassBalance` on `Set.univ`:
$V = 2$, $\rho(t) = 1 + t \cdot t$, $f(t) = 4 t$. -/
theorem exists_isReservoirMassBalance :
    ∃ (V : ℝ) (ρ f : ℝ → ℝ), 0 < V ∧ IsReservoirMassBalance V ρ f univ := by
  refine ⟨2, fun t ↦ 1 + t * t, fun t ↦ 4 * t, by norm_num, fun t _ ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * s) (1 * t + t * 1) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add (1 : ℝ)
  convert h1.const_mul (2 : ℝ) using 1
  ring

/-- Negative witness for `IsReservoirMassBalance`: $V = 2$, $\rho(t) = t$, $f(t) = 0$ on
$[0, 1]$. -/
theorem exists_not_isReservoirMassBalance :
    ∃ (V : ℝ) (ρ f : ℝ → ℝ) (S : Set ℝ), 0 < V ∧ S.Nonempty ∧
      ¬ IsReservoirMassBalance V ρ f S := by
  refine ⟨2, id, fun _ ↦ 0, Icc 0 1, by norm_num, ⟨0, by norm_num⟩, fun h ↦ ?_⟩
  have h02 : (0 : ℝ) = 2 := (h 0 (by norm_num)).unique
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ))
  norm_num at h02

/-- Positive witness for `IsInReservoirMassWindow`. -/
theorem exists_isInReservoirMassWindow :
    ∃ V m_min m_max ρ : ℝ, 0 < V ∧ IsInReservoirMassWindow V m_min m_max ρ :=
  ⟨2, 4, 10, 3, by norm_num⟩

/-- Negative witness for `IsInReservoirMassWindow`. -/
theorem exists_not_isInReservoirMassWindow :
    ∃ V m_min m_max ρ : ℝ, 0 < V ∧ m_min < m_max ∧ ¬ IsInReservoirMassWindow V m_min m_max ρ :=
  ⟨2, 4, 10, 1, by norm_num⟩

end Witnesses

end PaperLib.AdiabaticCompression
