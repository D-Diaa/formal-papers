module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-!
# Stable-Like Jump Kernel Profiles, Aronson Comparison Profiles, and Green Integral Bounds

Under standard Lean axioms, analytic foundations for symmetric tempered/truncated stable-like jump
kernels and
Chen--Kumagai / Chen--Kim--Kumagai whole-space heat-kernel comparison profiles on $\mathbb{R}^d$.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Logarithmic and Spatial-Temporal Scale Functions -/

section ScaleFunctions
/-- Truncated positive logarithm $\log_+(u) := \mathbf{1}_{[1, \infty)}(u)\,\log u$. -/
noncomputable def truncatedPosLog (u : ℝ) : ℝ := if 1 ≤ u then Real.log u else 0
/-- Definitional unfolding of `truncatedPosLog`. -/
lemma truncatedPosLog_def (u : ℝ) : truncatedPosLog u = if 1 ≤ u then Real.log u else 0 := rfl
/-- On $u \ge 1$, `truncatedPosLog u` equals $\log u$. -/
@[simp, grind =] lemma truncatedPosLog_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    truncatedPosLog u = Real.log u := by simp [truncatedPosLog_def, hu]
/-- On $u < 1$, `truncatedPosLog u` vanishes. -/
@[simp, grind =] lemma truncatedPosLog_of_lt_one {u : ℝ} (hu : u < 1) :
    truncatedPosLog u = 0 := by simp [truncatedPosLog_def, not_le.mpr hu]
/-- `truncatedPosLog u` is nonnegative for every $u \in \mathbb{R}$. -/
lemma truncatedPosLog_nonneg (u : ℝ) : 0 ≤ truncatedPosLog u := by
  by_cases hu : 1 ≤ u; · simp [hu, Real.log_nonneg hu]
  · simp [not_le.mp hu]
/-- `ProbabilityTheory.truncatedPosLog` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_truncatedPosLog : Monotone truncatedPosLog := fun u v huv ↦ by
  by_cases hu : 1 ≤ u
  · simp [hu, hu.trans huv, Real.log_le_log (zero_lt_one.trans_le hu) huv]
  · rw [truncatedPosLog_of_lt_one (not_le.mp hu)]; exact truncatedPosLog_nonneg v
/-- Subadditive rescaling bound $\log_+(u) \le \log B + \log_+(B^{-1} u)$ for $B \ge 1$. -/
theorem truncatedPosLog_le_log_add_inv_mul {B : ℝ} (hB : 1 ≤ B) (u : ℝ) :
    truncatedPosLog u ≤ Real.log B + truncatedPosLog (B⁻¹ * u) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  by_cases hu : 1 ≤ u
  · rw [truncatedPosLog_of_one_le hu]; by_cases hBu : 1 ≤ B⁻¹ * u
    · rw [truncatedPosLog_of_one_le hBu, ← Real.log_mul hB0.ne' (zero_lt_one.trans_le hBu).ne',
        mul_inv_cancel_left₀ hB0.ne']
    · push Not at hBu; rw [truncatedPosLog_of_lt_one hBu, add_zero]
      exact Real.log_le_log (zero_lt_one.trans_le hu)
        (by simpa [mul_inv_cancel_left₀ hB0.ne'] using (mul_lt_mul_of_pos_left hBu hB0).le)
  · rw [truncatedPosLog_of_lt_one (not_le.mp hu)]
    exact add_nonneg (Real.log_nonneg hB) (truncatedPosLog_nonneg _)
/-- Borel measurability of `ProbabilityTheory.truncatedPosLog`. -/
theorem measurable_truncatedPosLog : Measurable truncatedPosLog := by
  rw [show truncatedPosLog = fun u ↦ if u ∈ Ici (1 : ℝ) then Real.log u else 0 from
    funext fun u ↦ by simp [truncatedPosLog_def]]
  exact Measurable.ite measurableSet_Ici Real.measurable_log measurable_const

/-- Asymptotic space-time scale $\varphi_{\beta, \alpha}(r)$. -/
noncomputable def stableLikeAsymptoticScale (β : ℝ≥0∞) (α r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if β = 0 then r ^ α else r ^ (2 : ℝ)
/-- Generalized inverse $\varphi_{\beta, \alpha}^{-1}(t)$ of the asymptotic space-time scale. -/
noncomputable def stableLikeAsymptoticScaleInv (β : ℝ≥0∞) (α t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if β = 0 then t ^ α⁻¹ else t ^ (2⁻¹ : ℝ)
/-- Global space-time scale $\Phi_{\beta, \alpha}(r)$. -/
noncomputable def stableLikeScale (β : ℝ≥0∞) (α r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ 1 then r ^ α else stableLikeAsymptoticScale β α r

section ScaleAPI
variable (β : ℝ≥0∞) (α : ℝ)
/-- Definitional unfolding of `stableLikeAsymptoticScale`. -/
lemma stableLikeAsymptoticScale_def (r : ℝ) : stableLikeAsymptoticScale β α r =
    if r ≤ 0 then 0 else if β = 0 then r ^ α else r ^ (2 : ℝ) := rfl
/-- `stableLikeAsymptoticScale` vanishes for $r \le 0$. -/
@[simp, grind =] lemma stableLikeAsymptoticScale_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    stableLikeAsymptoticScale β α r = 0 := by simp [stableLikeAsymptoticScale_def, hr]
/-- For $\beta = 0$ and $r > 0$, `stableLikeAsymptoticScale 0 α r = r ^ α`. -/
@[simp, grind =] lemma stableLikeAsymptoticScale_zero_of_pos {r : ℝ} (hr : 0 < r) :
    stableLikeAsymptoticScale 0 α r = r ^ α := by
  simp [stableLikeAsymptoticScale_def, not_le.mpr hr]
/-- For $\beta \neq 0$ and $r > 0$, `stableLikeAsymptoticScale β α r = r ^ 2`. -/
@[simp, grind =] lemma stableLikeAsymptoticScale_of_ne_zero_of_pos {β : ℝ≥0∞} (hβ : β ≠ 0)
    (α : ℝ) {r : ℝ} (hr : 0 < r) : stableLikeAsymptoticScale β α r = r ^ (2 : ℝ) := by
  simp [stableLikeAsymptoticScale_def, not_le.mpr hr, hβ]
/-- `stableLikeAsymptoticScale` is strictly positive for $r > 0$. -/
lemma stableLikeAsymptoticScale_pos {r : ℝ} (hr : 0 < r) : 0 < stableLikeAsymptoticScale β α r := by
  by_cases hβ : β = 0 <;> simp [hβ, hr, Real.rpow_pos_of_pos]
/-- `stableLikeAsymptoticScale` is nonnegative everywhere. -/
lemma stableLikeAsymptoticScale_nonneg (r : ℝ) : 0 ≤ stableLikeAsymptoticScale β α r := by
  by_cases hr : r ≤ 0; · simp [hr]
  · exact (stableLikeAsymptoticScale_pos β α (not_le.mp hr)).le
/-- Definitional unfolding of `stableLikeAsymptoticScaleInv`. -/
lemma stableLikeAsymptoticScaleInv_def (t : ℝ) : stableLikeAsymptoticScaleInv β α t =
    if t ≤ 0 then 0 else if β = 0 then t ^ α⁻¹ else t ^ (2⁻¹ : ℝ) := rfl
/-- `stableLikeAsymptoticScaleInv` vanishes for $t \le 0$. -/
@[simp, grind =] lemma stableLikeAsymptoticScaleInv_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    stableLikeAsymptoticScaleInv β α t = 0 := by simp [stableLikeAsymptoticScaleInv_def, ht]
/-- For $\beta = 0$ and $t > 0$, `stableLikeAsymptoticScaleInv 0 α t = t ^ α⁻¹`. -/
@[simp, grind =] lemma stableLikeAsymptoticScaleInv_zero_of_pos {t : ℝ} (ht : 0 < t) :
    stableLikeAsymptoticScaleInv 0 α t = t ^ α⁻¹ := by
  simp [stableLikeAsymptoticScaleInv_def, not_le.mpr ht]
/-- For $\beta \neq 0$ and $t > 0$, `stableLikeAsymptoticScaleInv β α t = t ^ (2⁻¹)`. -/
@[simp, grind =] lemma stableLikeAsymptoticScaleInv_ne_zero_of_pos {β : ℝ≥0∞} (hβ : β ≠ 0)
    (α : ℝ) {t : ℝ} (ht : 0 < t) : stableLikeAsymptoticScaleInv β α t = t ^ (2⁻¹ : ℝ) := by
  simp [stableLikeAsymptoticScaleInv_def, not_le.mpr ht, hβ]
/-- `stableLikeAsymptoticScaleInv` is strictly positive for $t > 0$. -/
lemma stableLikeAsymptoticScaleInv_pos {t : ℝ} (ht : 0 < t) :
    0 < stableLikeAsymptoticScaleInv β α t := by
  by_cases hβ : β = 0 <;> simp [hβ, ht, Real.rpow_pos_of_pos]
/-- `stableLikeAsymptoticScaleInv` is nonnegative everywhere. -/
lemma stableLikeAsymptoticScaleInv_nonneg (t : ℝ) : 0 ≤ stableLikeAsymptoticScaleInv β α t := by
  by_cases ht : t ≤ 0; · simp [ht]
  · exact (stableLikeAsymptoticScaleInv_pos β α (not_le.mp ht)).le
/-- Definitional unfolding of `stableLikeScale`. -/
lemma stableLikeScale_def (r : ℝ) : stableLikeScale β α r =
    if r ≤ 0 then 0 else if r ≤ 1 then r ^ α else stableLikeAsymptoticScale β α r := rfl
/-- `stableLikeScale` vanishes for $r \le 0$. -/
@[simp, grind =] lemma stableLikeScale_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    stableLikeScale β α r = 0 := by simp [stableLikeScale_def, hr]
/-- On $(0, 1]$, `stableLikeScale β α r = r ^ α`. -/
@[simp, grind =] lemma stableLikeScale_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 1) :
    stableLikeScale β α r = r ^ α := by simp [stableLikeScale_def, not_le.mpr hr.1, hr.2]
/-- On $(1, \infty)$, `stableLikeScale` coincides with `stableLikeAsymptoticScale`. -/
@[simp, grind =] lemma stableLikeScale_of_one_lt {r : ℝ} (hr : 1 < r) :
    stableLikeScale β α r = stableLikeAsymptoticScale β α r := by
  simp [stableLikeScale_def, not_le.mpr (zero_lt_one.trans hr), not_le.mpr hr]
/-- At $\beta = 0$, `stableLikeScale 0` coincides globally with `stableLikeAsymptoticScale 0`. -/
lemma stableLikeScale_zero_left (r : ℝ) :
    stableLikeScale 0 α r = stableLikeAsymptoticScale 0 α r := by
  by_cases hr0 : r ≤ 0; · simp [hr0]
  · push Not at hr0; by_cases hr1 : r ≤ 1
    · rw [stableLikeScale_of_mem_Ioc 0 α ⟨hr0, hr1⟩, stableLikeAsymptoticScale_zero_of_pos α hr0]
    · rw [stableLikeScale_of_one_lt 0 α (not_le.mp hr1)]
/-- `stableLikeScale` is strictly positive for $r > 0$. -/
lemma stableLikeScale_pos {r : ℝ} (hr : 0 < r) : 0 < stableLikeScale β α r := by
  by_cases hr1 : r ≤ 1
  · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]; exact Real.rpow_pos_of_pos hr α
  · rw [stableLikeScale_of_one_lt β α (not_le.mp hr1)]; exact stableLikeAsymptoticScale_pos β α hr
/-- `stableLikeScale` is nonnegative everywhere. -/
lemma stableLikeScale_nonneg (r : ℝ) : 0 ≤ stableLikeScale β α r := by
  by_cases hr : r ≤ 0; · simp [hr]
  · exact (stableLikeScale_pos β α (not_le.mp hr)).le
end ScaleAPI

/-- Monotonicity of `ProbabilityTheory.stableLikeScale` for every $\alpha > 0$. -/
theorem stableLikeScale_mono (β : ℝ≥0∞) {α r₁ r₂ : ℝ} (hα : 0 < α) (h : r₁ ≤ r₂) :
    stableLikeScale β α r₁ ≤ stableLikeScale β α r₂ := by
  by_cases hr₁ : r₁ ≤ 0
  · rw [stableLikeScale_of_nonpos β α hr₁]; exact stableLikeScale_nonneg β α r₂
  · push Not at hr₁; have hr₂ : 0 < r₂ := hr₁.trans_le h
    by_cases hr₁1 : r₁ ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hr₁, hr₁1⟩]; by_cases hr₂1 : r₂ ≤ 1
      · rw [stableLikeScale_of_mem_Ioc β α ⟨hr₂, hr₂1⟩]; exact Real.rpow_le_rpow hr₁.le h hα.le
      · push Not at hr₂1; rw [stableLikeScale_of_one_lt β α hr₂1]
        have h1 := Real.rpow_le_one hr₁.le hr₁1 hα.le
        by_cases hβ : β = 0
        · simpa [hβ, hr₂] using h1.trans (Real.one_le_rpow hr₂1.le hα.le)
        · simpa [hβ, hr₂] using h1.trans (Real.one_le_rpow hr₂1.le (by norm_num : (0 : ℝ) ≤ 2))
    · push Not at hr₁1
      rw [stableLikeScale_of_one_lt β α hr₁1, stableLikeScale_of_one_lt β α (hr₁1.trans_le h)]
      by_cases hβ : β = 0
      · simpa [hβ, hr₁, hr₂] using Real.rpow_le_rpow hr₁.le h hα.le
      · simpa [hβ, hr₁, hr₂] using Real.rpow_le_rpow hr₁.le h (by norm_num : (0 : ℝ) ≤ 2)
/-- Exact scaling identity $\Phi_{0, \alpha}(a\,\varphi_{0, \alpha}^{-1}(t)) = a^\alpha t$. -/
theorem stableLikeScale_mul_asymptoticScaleInv_zero {α a t : ℝ} (hα : 0 < α) (ha : 0 < a)
    (ht : 0 < t) :
    stableLikeScale 0 α (a * stableLikeAsymptoticScaleInv 0 α t) = a ^ α * t := by
  have hr := mul_pos ha (stableLikeAsymptoticScaleInv_pos 0 α ht)
  rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hr,
    stableLikeAsymptoticScaleInv_zero_of_pos α ht, Real.mul_rpow ha.le (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul ht.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
/-- Uniform scale comparison $t \le \kappa_0\,\Phi_{\beta, \alpha}(a\,\varphi_{\beta,
\alpha}^{-1}(t))$ for all $t \ge T > 0$. -/
theorem exists_le_mul_stableLikeScale_asymptoticScaleInv (β : ℝ≥0∞) {α a T : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hT : 0 < T) :
    ∃ κ₀ > 0, ∀ t ≥ T,
      t ≤ κ₀ * stableLikeScale β α (a * stableLikeAsymptoticScaleInv β α t) := by
  by_cases hβ : β = 0
  · subst hβ; refine ⟨a ^ (-α), Real.rpow_pos_of_pos ha _, fun t ht ↦ ?_⟩
    rw [stableLikeScale_mul_asymptoticScaleInv_zero hα ha (hT.trans_le ht), ← mul_assoc,
      ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  · let κ₀ : ℝ := max (a ^ (2 : ℝ))⁻¹ ((a ^ (2 : ℝ))⁻¹ * (a * T ^ (2⁻¹ : ℝ)) ^ (-α))
    have hκ₀ : 0 < κ₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have ha2 : a ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha 2).ne'
    refine ⟨κ₀, hκ₀, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := hT.trans_le ht; set r := a * stableLikeAsymptoticScaleInv β α t
    have hr_eq : r = a * t ^ (2⁻¹ : ℝ) := by
      simp [r, stableLikeAsymptoticScaleInv_ne_zero_of_pos hβ α ht0]
    have hr_pos : 0 < r := by rw [hr_eq]; positivity
    have hr_sq : r ^ (2 : ℝ) = a ^ (2 : ℝ) * t := by
      rw [hr_eq, Real.mul_rpow ha.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]; norm_num
    by_cases hr1 : 1 < r
    · rw [stableLikeScale_of_one_lt β α hr1,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr_pos, hr_sq]
      exact (inv_mul_cancel_left₀ ha2 t).symm.trans_le
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hr1; rw [stableLikeScale_of_mem_Ioc β α ⟨hr_pos, hr1⟩]
      have ht_le : t ≤ (a ^ (2 : ℝ))⁻¹ := ((inv_mul_cancel_left₀ ha2 t).symm.trans_le
        (mul_le_mul_of_nonneg_left (hr_sq ▸ Real.rpow_le_one hr_pos.le hr1 (by norm_num))
          (by positivity))).trans_eq (mul_one _)
      have hrα_lb := Real.rpow_le_rpow (by positivity)
        (hr_eq ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le ht (by norm_num)) ha.le) hα.le
      refine ht_le.trans ?_
      rw [show (a ^ (2 : ℝ))⁻¹ =
          ((a ^ (2 : ℝ))⁻¹ * (a * T ^ (2⁻¹ : ℝ)) ^ (-α)) * (a * T ^ (2⁻¹ : ℝ)) ^ α by
        rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]]
      exact mul_le_mul (le_max_right _ _) hrα_lb (Real.rpow_nonneg (by positivity) _) hκ₀.le
end ScaleFunctions

/-! ### 2. Tempering Profiles, Elliptic Hölder Coefficients, and Admissible Jump Kernels -/

section TemperingAndElliptic
/-- Radial tempering profile $\psi$ of exponent $\beta$ with constants $(L_1, L_2, \gamma_1,
\gamma_2)$. -/
def IsTemperingProfile (β : ℝ≥0∞) (L₁ L₂ γ₁ γ₂ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  0 < L₁ ∧ 0 < L₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ MonotoneOn ψ (Ici 0) ∧ (∀ r ∈ Ioc 0 1, ψ r = 1) ∧
    (β ≠ ⊤ → ∀ r > 1,
      L₁ * Real.exp (γ₁ * r ^ β.toReal) ≤ ψ r ∧ ψ r ≤ L₂ * Real.exp (γ₂ * r ^ β.toReal))
/-- Definitional characterization of `IsTemperingProfile`. -/
@[simp, grind =] lemma isTemperingProfile_iff (β : ℝ≥0∞) (L₁ L₂ γ₁ γ₂ : ℝ) (ψ : ℝ → ℝ) :
    IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ ↔
      0 < L₁ ∧ 0 < L₂ ∧ 0 < γ₁ ∧ 0 < γ₂ ∧ MonotoneOn ψ (Ici 0) ∧ (∀ r ∈ Ioc 0 1, ψ r = 1) ∧
        (β ≠ ⊤ → ∀ r > 1,
          L₁ * Real.exp (γ₁ * r ^ β.toReal) ≤ ψ r ∧ ψ r ≤ L₂ * Real.exp (γ₂ * r ^ β.toReal)) :=
  Iff.rfl
/-- Existential specification that $\psi$ is a radial tempering profile of exponent $\beta$. -/
def HasTemperingProfile (β : ℝ≥0∞) (ψ : ℝ → ℝ) : Prop :=
  ∃ L₁ L₂ γ₁ γ₂, IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ
/-- Definitional characterization of `HasTemperingProfile`. -/
@[simp, grind =] lemma hasTemperingProfile_iff (β : ℝ≥0∞) (ψ : ℝ → ℝ) :
    HasTemperingProfile β ψ ↔ ∃ L₁ L₂ γ₁ γ₂, IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ := Iff.rfl
section TemperingProjections
variable {β : ℝ≥0∞} {L₁ L₂ γ₁ γ₂ : ℝ} {ψ : ℝ → ℝ}
section
variable (h : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
include h
/-- Positivity of the lower tempering prefactor $L_1$. -/
lemma IsTemperingProfile.L₁_pos : 0 < L₁ := h.1
/-- Positivity of the upper tempering prefactor $L_2$. -/
lemma IsTemperingProfile.L₂_pos : 0 < L₂ := h.2.1
/-- Positivity of the lower tempering rate $\gamma_1$. -/
lemma IsTemperingProfile.γ₁_pos : 0 < γ₁ := h.2.2.1
/-- Positivity of the upper tempering rate $\gamma_2$. -/
lemma IsTemperingProfile.γ₂_pos : 0 < γ₂ := h.2.2.2.1
/-- Monotonicity of a tempering profile $\psi$ on $[0, \infty)$. -/
lemma IsTemperingProfile.monotoneOn : MonotoneOn ψ (Ici 0) := h.2.2.2.2.1
/-- Unit normalization $\psi(r) = 1$ on $(0, 1]$. -/
lemma IsTemperingProfile.eq_one_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 1) : ψ r = 1 :=
  h.2.2.2.2.2.1 r hr
/-- Two-sided stretched-exponential bounds for $\psi(r)$ when $\beta \neq \infty$ and $r > 1$. -/
lemma IsTemperingProfile.bounds_of_ne_top (hβ : β ≠ ⊤) {r : ℝ} (hr : 1 < r) :
    L₁ * Real.exp (γ₁ * r ^ β.toReal) ≤ ψ r ∧ ψ r ≤ L₂ * Real.exp (γ₂ * r ^ β.toReal) :=
  h.2.2.2.2.2.2 hβ r hr
/-- Forgetful lift from `IsTemperingProfile` to `HasTemperingProfile`. -/
lemma IsTemperingProfile.hasTemperingProfile : HasTemperingProfile β ψ := ⟨L₁, L₂, γ₁, γ₂, h⟩
/-- Lower bound $\psi(r) \ge 1$ for every $r > 0$. -/
lemma IsTemperingProfile.one_le_of_pos {r : ℝ} (hr : 0 < r) : 1 ≤ ψ r := by
  by_cases hr1 : r ≤ 1; · rw [h.eq_one_of_mem_Ioc ⟨hr, hr1⟩]
  · rw [← h.eq_one_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩]
    exact h.monotoneOn zero_le_one hr.le (not_le.mp hr1).le
/-- Strict positivity $\psi(r) > 0$ for every $r > 0$. -/
lemma IsTemperingProfile.pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < ψ r :=
  zero_lt_one.trans_le (h.one_le_of_pos hr)
end
section
variable (h : HasTemperingProfile β ψ)
include h
/-- Monotonicity of $\psi$ on $[0, \infty)$ from `HasTemperingProfile`. -/
lemma HasTemperingProfile.monotoneOn : MonotoneOn ψ (Ici 0) :=
  let ⟨_, _, _, _, hψ⟩ := h; hψ.monotoneOn
/-- Unit normalization $\psi(r) = 1$ on $(0, 1]$ from `HasTemperingProfile`. -/
lemma HasTemperingProfile.eq_one_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 1) : ψ r = 1 :=
  let ⟨_, _, _, _, hψ⟩ := h; hψ.eq_one_of_mem_Ioc hr
/-- Lower bound $\psi(r) \ge 1$ for $r > 0$ from `HasTemperingProfile`. -/
lemma HasTemperingProfile.one_le_of_pos {r : ℝ} (hr : 0 < r) : 1 ≤ ψ r :=
  let ⟨_, _, _, _, hψ⟩ := h; hψ.one_le_of_pos hr
/-- Strict positivity $\psi(r) > 0$ for $r > 0$ from `HasTemperingProfile`. -/
lemma HasTemperingProfile.pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < ψ r :=
  let ⟨_, _, _, _, hψ⟩ := h; hψ.pos_of_pos hr
end
end TemperingProjections

/-- Symmetric uniformly elliptic locally Hölder jump coefficient $\kappa$ with constants
$(L_3, L_4, \rho)$. -/
def IsEllipticHolderJumpCoeff {d : ℕ} (α L₃ L₄ ρ : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < L₃ ∧ 0 < L₄ ∧ α / 2 < ρ ∧ Measurable (Function.uncurry κ) ∧
    (∀ x y, κ x y = κ y x) ∧ (∀ x y, L₃⁻¹ ≤ κ x y ∧ κ x y ≤ L₃) ∧
    (∀ x y, ‖x - y‖ < 1 → |κ x y - κ x x| ≤ L₄ * ‖x - y‖ ^ ρ)
/-- Definitional characterization of `IsEllipticHolderJumpCoeff`. -/
@[simp, grind =] lemma isEllipticHolderJumpCoeff_iff {d : ℕ} (α L₃ L₄ ρ : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ ↔
      0 < L₃ ∧ 0 < L₄ ∧ α / 2 < ρ ∧ Measurable (Function.uncurry κ) ∧
        (∀ x y, κ x y = κ y x) ∧ (∀ x y, L₃⁻¹ ≤ κ x y ∧ κ x y ≤ L₃) ∧
        (∀ x y, ‖x - y‖ < 1 → |κ x y - κ x x| ≤ L₄ * ‖x - y‖ ^ ρ) := Iff.rfl
/-- Existential specification of a symmetric elliptic locally Hölder jump coefficient $\kappa$. -/
def HasEllipticHolderJumpCoeff {d : ℕ} (α : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ L₃ L₄ ρ, IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ
/-- Definitional characterization of `HasEllipticHolderJumpCoeff`. -/
@[simp, grind =] lemma hasEllipticHolderJumpCoeff_iff {d : ℕ} (α : ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasEllipticHolderJumpCoeff α κ ↔ ∃ L₃ L₄ ρ, IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ := Iff.rfl
section EllipticProjections
variable {d : ℕ} {α L₃ L₄ ρ : ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
section
variable (h : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
include h
/-- Positivity of the ellipticity constant $L_3$. -/
lemma IsEllipticHolderJumpCoeff.L₃_pos : 0 < L₃ := h.1
/-- Positivity of the local Hölder constant $L_4$. -/
lemma IsEllipticHolderJumpCoeff.L₄_pos : 0 < L₄ := h.2.1
/-- Strict lower bound $\alpha / 2 < \rho$ on the Hölder exponent. -/
lemma IsEllipticHolderJumpCoeff.half_lt_rho : α / 2 < ρ := h.2.2.1
/-- Joint measurability of $\kappa$. -/
lemma IsEllipticHolderJumpCoeff.measurable_uncurry : Measurable (Function.uncurry κ) := h.2.2.2.1
/-- Symmetry $\kappa(x, y) = \kappa(y, x)$ of the jump coefficient. -/
lemma IsEllipticHolderJumpCoeff.symm (x y) : κ x y = κ y x := h.2.2.2.2.1 x y
/-- Uniform ellipticity lower bound $L_3^{-1} \le \kappa(x, y)$. -/
lemma IsEllipticHolderJumpCoeff.lower_le (x y) : L₃⁻¹ ≤ κ x y := (h.2.2.2.2.2.1 x y).1
/-- Uniform ellipticity upper bound $\kappa(x, y) \le L_3$. -/
lemma IsEllipticHolderJumpCoeff.le_upper (x y) : κ x y ≤ L₃ := (h.2.2.2.2.2.1 x y).2
/-- Strict positivity $\kappa(x, y) > 0$. -/
lemma IsEllipticHolderJumpCoeff.pos (x y) : 0 < κ x y :=
  (inv_pos.mpr h.L₃_pos).trans_le (h.lower_le x y)
/-- Nonnegativity $\kappa(x, y) \ge 0$. -/
lemma IsEllipticHolderJumpCoeff.nonneg (x y) : 0 ≤ κ x y := (h.pos x y).le
/-- Local Hölder bound $|\kappa(x, y) - \kappa(x, x)| \le L_4 \|x - y\|^\rho$ for $\|x - y\| < 1$.
-/
lemma IsEllipticHolderJumpCoeff.holder_bound {x y} (hxy : ‖x - y‖ < 1) :
    |κ x y - κ x x| ≤ L₄ * ‖x - y‖ ^ ρ := h.2.2.2.2.2.2 x y hxy
/-- Forgetful lift from `IsEllipticHolderJumpCoeff` to `HasEllipticHolderJumpCoeff`. -/
lemma IsEllipticHolderJumpCoeff.hasEllipticHolderJumpCoeff : HasEllipticHolderJumpCoeff α κ :=
  ⟨L₃, L₄, ρ, h⟩
end
section
variable (h : HasEllipticHolderJumpCoeff α κ)
include h
/-- Joint measurability of $\kappa$ from `HasEllipticHolderJumpCoeff`. -/
lemma HasEllipticHolderJumpCoeff.measurable_uncurry : Measurable (Function.uncurry κ) :=
  let ⟨_, _, _, hκ⟩ := h; hκ.measurable_uncurry
/-- Symmetry $\kappa(x, y) = \kappa(y, x)$ from `HasEllipticHolderJumpCoeff`. -/
lemma HasEllipticHolderJumpCoeff.symm (x y) : κ x y = κ y x := let ⟨_, _, _, hκ⟩ := h; hκ.symm x y
/-- Strict positivity $\kappa(x, y) > 0$ from `HasEllipticHolderJumpCoeff`. -/
lemma HasEllipticHolderJumpCoeff.pos (x y) : 0 < κ x y := let ⟨_, _, _, hκ⟩ := h; hκ.pos x y
/-- Nonnegativity $\kappa(x, y) \ge 0$ from `HasEllipticHolderJumpCoeff`. -/
lemma HasEllipticHolderJumpCoeff.nonneg (x y) : 0 ≤ κ x y := (h.pos x y).le
end
end EllipticProjections

/-- Radial jump profile $j(r)$ for tempered ($\beta < \infty$) or truncated ($\beta = \infty$)
stable-like jump kernels on $\mathbb{R}^d$. -/
noncomputable def stableLikeRadialProfile (β : ℝ≥0∞) (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if β = ⊤ then (if r ≤ 1 then r ^ (-(d : ℝ) - α) else 0)
  else r ^ (-(d : ℝ) - α) * (ψ r)⁻¹
section RadialAPI
variable (β : ℝ≥0∞) (d : ℕ) (α : ℝ) (ψ : ℝ → ℝ)
/-- Definitional unfolding of `stableLikeRadialProfile`. -/
lemma stableLikeRadialProfile_def (r : ℝ) : stableLikeRadialProfile β d α ψ r =
    if r ≤ 0 then 0 else if β = ⊤ then (if r ≤ 1 then r ^ (-(d : ℝ) - α) else 0)
    else r ^ (-(d : ℝ) - α) * (ψ r)⁻¹ := rfl
/-- `stableLikeRadialProfile` vanishes for $r \le 0$. -/
@[simp, grind =] lemma stableLikeRadialProfile_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    stableLikeRadialProfile β d α ψ r = 0 := by simp [stableLikeRadialProfile_def, hr]
/-- In the truncated case $\beta = \infty$, $j(r) = r^{-d - \alpha}$ on $(0, 1]$. -/
lemma stableLikeRadialProfile_top_of_mem_Ioc {r : ℝ} (hr : r ∈ Ioc 0 1) :
    stableLikeRadialProfile ⊤ d α ψ r = r ^ (-(d : ℝ) - α) := by
  simp [stableLikeRadialProfile_def, not_le.mpr hr.1, hr.2]
/-- In the truncated case $\beta = \infty$, $j(r) = 0$ for $r > 1$. -/
lemma stableLikeRadialProfile_top_of_one_lt {r : ℝ} (hr : 1 < r) :
    stableLikeRadialProfile ⊤ d α ψ r = 0 := by
  simp [stableLikeRadialProfile_def, not_le.mpr (zero_lt_one.trans hr), not_le.mpr hr]
/-- For $\beta \neq \infty$ and $r > 0$, $j(r) = r^{-d - \alpha} \psi(r)^{-1}$. -/
lemma stableLikeRadialProfile_of_ne_top_of_pos {β : ℝ≥0∞} (hβ : β ≠ ⊤) (d : ℕ) (α : ℝ)
    (ψ : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    stableLikeRadialProfile β d α ψ r = r ^ (-(d : ℝ) - α) * (ψ r)⁻¹ := by
  simp [stableLikeRadialProfile_def, not_le.mpr hr, hβ]
end RadialAPI
/-- Pointwise nonnegativity of `ProbabilityTheory.stableLikeRadialProfile`. -/
theorem stableLikeRadialProfile_nonneg {β : ℝ≥0∞} (d : ℕ) (α : ℝ) {ψ : ℝ → ℝ}
    (hψ : HasTemperingProfile β ψ) (r : ℝ) : 0 ≤ stableLikeRadialProfile β d α ψ r := by
  rw [stableLikeRadialProfile_def]; split_ifs with hr hβ hr1
  · exact le_rfl
  · exact Real.rpow_nonneg (not_le.mp hr).le _
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (not_le.mp hr).le _)
      (inv_nonneg.mpr (hψ.pos_of_pos (not_le.mp hr)).le)
/-- Radial antitonicity of `ProbabilityTheory.stableLikeRadialProfile` on $(0, \infty)$. -/
theorem stableLikeRadialProfile_antitoneOn {β : ℝ≥0∞} (d : ℕ) {α : ℝ} (hα : 0 ≤ α)
    {ψ : ℝ → ℝ} (hψ : HasTemperingProfile β ψ) :
    AntitoneOn (stableLikeRadialProfile β d α ψ) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hrpow := Real.rpow_le_rpow_of_nonpos hr₁ hle
    (by linarith [Nat.cast_nonneg (α := ℝ) d] : -(d : ℝ) - α ≤ 0)
  by_cases hβ : β = ⊤
  · subst hβ; by_cases hr₂1 : r₂ ≤ 1
    · rwa [stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hr₂, hr₂1⟩,
        stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hr₁, hle.trans hr₂1⟩]
    · rw [stableLikeRadialProfile_top_of_one_lt d α ψ (not_le.mp hr₂1)]
      exact stableLikeRadialProfile_nonneg d α hψ r₁
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr₁,
      stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr₂]
    exact mul_le_mul hrpow
      ((inv_le_inv₀ (hψ.pos_of_pos hr₂) (hψ.pos_of_pos hr₁)).mpr (hψ.monotoneOn hr₁.le hr₂.le hle))
      (inv_nonneg.mpr (hψ.pos_of_pos hr₂).le) (Real.rpow_nonneg hr₁.le _)
/-- Upper power comparison $j(r) \le r^{-d - \alpha}$ for $r > 0$. -/
theorem stableLikeRadialProfile_le_rpow {β : ℝ≥0∞} (d : ℕ) (α : ℝ) {ψ : ℝ → ℝ}
    (hψ : HasTemperingProfile β ψ) {r : ℝ} (hr : 0 < r) :
    stableLikeRadialProfile β d α ψ r ≤ r ^ (-(d : ℝ) - α) := by
  by_cases hβ : β = ⊤
  · subst hβ; by_cases hr1 : r ≤ 1; · rw [stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hr, hr1⟩]
    · rw [stableLikeRadialProfile_top_of_one_lt d α ψ (not_le.mp hr1)]
      exact Real.rpow_nonneg hr.le _
  · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _)
      (inv_le_one_of_one_le₀ (hψ.one_le_of_pos hr))
/-- Borel measurability of `ProbabilityTheory.stableLikeRadialProfile`. -/
theorem measurable_stableLikeRadialProfile {β : ℝ≥0∞} (d : ℕ) (α : ℝ) {ψ : ℝ → ℝ}
    (hψ : HasTemperingProfile β ψ) : Measurable (stableLikeRadialProfile β d α ψ) := by
  have hψ'_mono : Monotone (fun r ↦ if 0 ≤ r then ψ r else ψ 0) := fun r₁ r₂ hle ↦ by
    dsimp only; split_ifs with h₁ h₂ h₂
    · exact hψ.monotoneOn h₁ h₂ hle
    · linarith
    · exact hψ.monotoneOn le_rfl h₂ h₂
    · exact le_rfl
  have hrpow : Measurable fun r : ℝ ↦ r ^ (-(d : ℝ) - α) := measurable_id.pow_const _
  by_cases hβ : β = ⊤
  · rw [show stableLikeRadialProfile β d α ψ = fun r ↦
        if r ∈ Iic (0 : ℝ) then 0 else if r ∈ Iic (1 : ℝ) then r ^ (-(d : ℝ) - α) else 0 from
      funext fun r ↦ by simp [stableLikeRadialProfile_def, hβ]]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic hrpow measurable_const)
  · rw [show stableLikeRadialProfile β d α ψ = fun r ↦
        if r ∈ Iic (0 : ℝ) then 0 else r ^ (-(d : ℝ) - α) * (if 0 ≤ r then ψ r else ψ 0)⁻¹ from
      funext fun r ↦ by
        by_cases hr : r ≤ 0; · simp [hr]
        · simp [stableLikeRadialProfile_def, hr, hβ, (not_le.mp hr).le]]
    exact Measurable.ite measurableSet_Iic measurable_const (hrpow.mul hψ'_mono.measurable.inv)

/-- Symmetric jumping intensity kernel $J(x, y) := \kappa(x, y)\,j(\|x - y\|)$ on $\mathbb{R}^d$. -/
noncomputable def stableLikeJumpKernel {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ x y * stableLikeRadialProfile β d α ψ ‖x - y‖
/-- Evaluation formula for `stableLikeJumpKernel`. -/
@[simp, grind =] lemma stableLikeJumpKernel_apply {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stableLikeJumpKernel β α ψ κ x y = κ x y * stableLikeRadialProfile β d α ψ ‖x - y‖ := rfl
section JumpKernelAPI
variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Symmetry $J(x, y) = J(y, x)$ of `ProbabilityTheory.stableLikeJumpKernel`. -/
theorem stableLikeJumpKernel_symm (hκ : ∀ x y, κ x y = κ y x) (x y) :
    stableLikeJumpKernel β α ψ κ x y = stableLikeJumpKernel β α ψ κ y x := by
  simp only [stableLikeJumpKernel_apply, hκ x y, norm_sub_rev]
/-- Nonnegativity of `ProbabilityTheory.stableLikeJumpKernel`. -/
theorem stableLikeJumpKernel_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (x y) : 0 ≤ stableLikeJumpKernel β α ψ κ x y :=
  mul_nonneg (hκ.nonneg x y) (stableLikeRadialProfile_nonneg d α hψ ‖x - y‖)
/-- Joint Borel measurability of $(x, y) \mapsto J(x, y)$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem measurable_uncurry_stableLikeJumpKernel (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) :
    Measurable (Function.uncurry (stableLikeJumpKernel β α ψ κ)) :=
  hκ.measurable_uncurry.mul ((measurable_stableLikeRadialProfile d α hψ).comp
    (continuous_fst.sub continuous_snd).norm.measurable)
/-- Two-sided ellipticity comparison $L_3^{-1}\,j(\|x - y\|) \le J(x, y) \le L_3\,j(\|x - y\|)$. -/
theorem stableLikeJumpKernel_bounds {L₃ L₄ ρ : ℝ} (hψ : HasTemperingProfile β ψ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ) (x y) :
    L₃⁻¹ * stableLikeRadialProfile β d α ψ ‖x - y‖ ≤ stableLikeJumpKernel β α ψ κ x y ∧
      stableLikeJumpKernel β α ψ κ x y ≤ L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖ :=
  let hj := stableLikeRadialProfile_nonneg d α hψ ‖x - y‖
  ⟨mul_le_mul_of_nonneg_right (hκ.lower_le x y) hj,
    mul_le_mul_of_nonneg_right (hκ.le_upper x y) hj⟩
end JumpKernelAPI

/-- Admissibility specification for a Euclidean stable-like jump kernel $(\beta, \alpha, \psi,
\kappa)$. -/
def IsAdmissibleJumpKernel {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ d ∧ 0 < α ∧ α < 2 ∧ HasTemperingProfile β ψ ∧ HasEllipticHolderJumpCoeff α κ
/-- Definitional characterization of `IsAdmissibleJumpKernel`. -/
@[simp, grind =] lemma isAdmissibleJumpKernel_iff {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleJumpKernel β α ψ κ ↔
      1 ≤ d ∧ 0 < α ∧ α < 2 ∧ HasTemperingProfile β ψ ∧ HasEllipticHolderJumpCoeff α κ := Iff.rfl
section AdmissibleProjections
variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable (h : IsAdmissibleJumpKernel β α ψ κ)
include h
/-- Ambient dimension satisfies $1 \le d$. -/
lemma IsAdmissibleJumpKernel.one_le_dim : 1 ≤ d := h.1
/-- Stability index satisfies $\alpha > 0$. -/
lemma IsAdmissibleJumpKernel.alpha_pos : 0 < α := h.2.1
/-- Stability index satisfies $\alpha < 2$. -/
lemma IsAdmissibleJumpKernel.alpha_lt_two : α < 2 := h.2.2.1
/-- The radial tempering profile $\psi$ satisfies `HasTemperingProfile`. -/
lemma IsAdmissibleJumpKernel.hasTemperingProfile : HasTemperingProfile β ψ := h.2.2.2.1
/-- The jump coefficient $\kappa$ satisfies `HasEllipticHolderJumpCoeff`. -/
lemma IsAdmissibleJumpKernel.hasEllipticHolderJumpCoeff : HasEllipticHolderJumpCoeff α κ :=
  h.2.2.2.2
/-- Ambient Euclidean space $\mathbb{R}^d$ is nontrivial for every admissible jump kernel. -/
theorem IsAdmissibleJumpKernel.nontrivial_space : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, h.one_le_dim⟩ 1, 0, fun heq ↦ by simpa using congr_arg Norm.norm heq⟩⟩
end AdmissibleProjections

/-- Canonical radial tempering profile $\psi_{\beta, \gamma}(r)$. -/
noncomputable def canonicalTemperingProfile (β : ℝ≥0∞) (γ r : ℝ) : ℝ :=
  if r ≤ 1 then 1 else if β = ⊤ then 1 else Real.exp (γ * r ^ β.toReal)
/-- Definitional unfolding of `canonicalTemperingProfile`. -/
lemma canonicalTemperingProfile_def (β : ℝ≥0∞) (γ r : ℝ) : canonicalTemperingProfile β γ r =
    if r ≤ 1 then 1 else if β = ⊤ then 1 else Real.exp (γ * r ^ β.toReal) := rfl
/-- On $r \le 1$, `canonicalTemperingProfile` evaluates to $1$. -/
@[simp, grind =] lemma canonicalTemperingProfile_of_le_one (β : ℝ≥0∞) (γ : ℝ) {r : ℝ}
    (hr : r ≤ 1) : canonicalTemperingProfile β γ r = 1 := by
  simp [canonicalTemperingProfile_def, hr]
/-- In the truncated case $\beta = \infty$, `canonicalTemperingProfile` is identically $1$. -/
@[simp, grind =] lemma canonicalTemperingProfile_top (γ r : ℝ) :
    canonicalTemperingProfile ⊤ γ r = 1 := by simp [canonicalTemperingProfile_def]
/-- For $\beta \neq \infty$ and $r > 1$, `canonicalTemperingProfile` equals $\exp(\gamma r^\beta)$.
-/
lemma canonicalTemperingProfile_of_one_lt_of_ne_top {β : ℝ≥0∞} (hβ : β ≠ ⊤) (γ : ℝ) {r : ℝ}
    (hr : 1 < r) : canonicalTemperingProfile β γ r = Real.exp (γ * r ^ β.toReal) := by
  simp [canonicalTemperingProfile_def, not_le.mpr hr, hβ]
/-- `ProbabilityTheory.canonicalTemperingProfile` satisfies `IsTemperingProfile`. -/
theorem isTemperingProfile_canonicalTemperingProfile (β : ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) :
    IsTemperingProfile β 1 1 γ γ (canonicalTemperingProfile β γ) := by
  refine ⟨zero_lt_one, zero_lt_one, hγ, hγ, ?_, fun r hr ↦ by simp [hr.2], fun hβ r hr ↦ ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hle; rw [canonicalTemperingProfile_def, canonicalTemperingProfile_def]
    split_ifs with h1 h2 hβ hβ hβ <;> try exact le_rfl
    · exact Real.one_le_exp (mul_nonneg hγ.le (Real.rpow_nonneg hr₂ _))
    · linarith
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₁ hle ENNReal.toReal_nonneg) hγ.le)
  · rw [canonicalTemperingProfile_of_one_lt_of_ne_top hβ γ hr, one_mul]; exact ⟨le_rfl, le_rfl⟩
/-- `ProbabilityTheory.canonicalTemperingProfile` satisfies `HasTemperingProfile`. -/
theorem hasTemperingProfile_canonicalTemperingProfile (β : ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) :
    HasTemperingProfile β (canonicalTemperingProfile β γ) :=
  (isTemperingProfile_canonicalTemperingProfile β hγ).hasTemperingProfile
/-- Positive witness: constant $1$ satisfies `IsTemperingProfile` for $\beta = \infty$. -/
theorem isTemperingProfile_top_const_one :
    IsTemperingProfile ⊤ 1 1 1 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, monotoneOn_const,
    fun _ _ ↦ rfl, fun h _ _ ↦ (h rfl).elim⟩
/-- Positive witness: constant $1$ satisfies `HasTemperingProfile` for $\beta = \infty$. -/
theorem hasTemperingProfile_top_const_one :
    HasTemperingProfile ⊤ (fun _ : ℝ ↦ (1 : ℝ)) :=
  isTemperingProfile_top_const_one.hasTemperingProfile
/-- Negative witness: $\psi \equiv 0$ violates `IsTemperingProfile`. -/
theorem not_isTemperingProfile_zero (β : ℝ≥0∞) (L₁ L₂ γ₁ γ₂ : ℝ) :
    ¬ IsTemperingProfile β L₁ L₂ γ₁ γ₂ (fun _ : ℝ ↦ (0 : ℝ)) := fun h ↦ by
  have h1 := h.eq_one_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩; norm_num at h1
/-- Negative witness: $\psi \equiv 0$ violates `HasTemperingProfile`. -/
theorem not_hasTemperingProfile_zero (β : ℝ≥0∞) :
    ¬ HasTemperingProfile β (fun _ : ℝ ↦ (0 : ℝ)) := fun ⟨L₁, L₂, γ₁, γ₂, h⟩ ↦
  not_isTemperingProfile_zero β L₁ L₂ γ₁ γ₂ h
/-- Spatially varying canonical elliptic Lipschitz jump coefficient on $\mathbb{R}^d$. -/
noncomputable def perturbedEllipticJumpCoeff (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + (1 / 4 : ℝ) * ((1 + ‖x‖)⁻¹ + (1 + ‖y‖)⁻¹)
/-- Evaluation formula for `perturbedEllipticJumpCoeff`. -/
@[simp, grind =] lemma perturbedEllipticJumpCoeff_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    perturbedEllipticJumpCoeff d x y = 1 + (1 / 4 : ℝ) * ((1 + ‖x‖)⁻¹ + (1 + ‖y‖)⁻¹) := rfl
/-- `ProbabilityTheory.perturbedEllipticJumpCoeff` satisfies `IsEllipticHolderJumpCoeff`. -/
theorem isEllipticHolderJumpCoeff_perturbedEllipticJumpCoeff (d : ℕ) {α : ℝ} (hα₂ : α < 2) :
    IsEllipticHolderJumpCoeff α 2 (1 / 4) 1 (perturbedEllipticJumpCoeff d) := by
  refine ⟨by norm_num, by norm_num, by linarith, ?_, fun x y ↦ by simp; ring, ?_, ?_⟩
  · have hinv : ∀ f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d), Continuous f → Continuous fun p ↦ (1 + ‖f p‖)⁻¹ := fun f hf ↦
      (continuous_const.add hf.norm).inv₀ fun p ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'
    exact (continuous_const.add
      (continuous_const.mul ((hinv _ continuous_fst).add (hinv _ continuous_snd)))).measurable
  · intro x y; simp only [perturbedEllipticJumpCoeff_apply]
    have hx1 : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
    have hy1 : (1 + ‖y‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])
    constructor <;> linarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + ‖x‖),
      inv_nonneg.mpr (by positivity : 0 ≤ 1 + ‖y‖)]
  · intro x y _; simp only [perturbedEllipticJumpCoeff_apply, Real.rpow_one]
    have hx : 0 < 1 + ‖x‖ := by positivity
    have hy : 0 < 1 + ‖y‖ := by positivity
    rw [show (1 + (1 / 4 : ℝ) * ((1 + ‖x‖)⁻¹ + (1 + ‖y‖)⁻¹)) -
        (1 + (1 / 4 : ℝ) * ((1 + ‖x‖)⁻¹ + (1 + ‖x‖)⁻¹)) =
        (1 / 4 : ℝ) * ((‖x‖ - ‖y‖) / ((1 + ‖y‖) * (1 + ‖x‖))) by field_simp; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div, abs_of_pos (mul_pos hy hx)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg y])
        (by linarith [norm_nonneg x]))).trans (abs_norm_sub_norm_le x y)) (by norm_num)
/-- `ProbabilityTheory.perturbedEllipticJumpCoeff` satisfies `HasEllipticHolderJumpCoeff`. -/
theorem hasEllipticHolderJumpCoeff_perturbedEllipticJumpCoeff (d : ℕ) {α : ℝ} (hα₂ : α < 2) :
    HasEllipticHolderJumpCoeff α (perturbedEllipticJumpCoeff d) :=
  (isEllipticHolderJumpCoeff_perturbedEllipticJumpCoeff d hα₂).hasEllipticHolderJumpCoeff
/-- Positive witness: constant $1$ satisfies `HasEllipticHolderJumpCoeff` when $\alpha < 2$. -/
theorem hasEllipticHolderJumpCoeff_const_one (d : ℕ) {α : ℝ} (hα₂ : α < 2) :
    HasEllipticHolderJumpCoeff α (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, by linarith, measurable_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨by norm_num, le_rfl⟩, fun _ _ _ ↦ by simp⟩
/-- Non-constancy witness for `perturbedEllipticJumpCoeff d` whenever $d \ge 1$. -/
theorem exists_ne_perturbedEllipticJumpCoeff {d : ℕ} (hd : 1 ≤ d) :
    ∃ x y : EuclideanSpace ℝ (Fin d),
      perturbedEllipticJumpCoeff d x y ≠ perturbedEllipticJumpCoeff d x x := by
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
  simp only [perturbedEllipticJumpCoeff_apply, norm_zero, PiLp.norm_single, norm_one]; norm_num
/-- Canonical positive realization of `ProbabilityTheory.IsAdmissibleJumpKernel`. -/
theorem isAdmissibleJumpKernel_canonical {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα₀ : 0 < α)
    (hα₂ : α < 2) (β : ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) :
    IsAdmissibleJumpKernel β α (canonicalTemperingProfile β γ) (perturbedEllipticJumpCoeff d) :=
  ⟨hd, hα₀, hα₂, hasTemperingProfile_canonicalTemperingProfile β hγ,
    hasEllipticHolderJumpCoeff_perturbedEllipticJumpCoeff d hα₂⟩
/-- Explicit `Nontrivial` positive realization of `ProbabilityTheory.IsAdmissibleJumpKernel`. -/
theorem exists_isAdmissibleJumpKernel {d : ℕ} (hd : 1 ≤ d) (β : ℝ≥0∞) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d))) (ψ : ℝ → ℝ)
      (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsAdmissibleJumpKernel β 1 ψ κ ∧ ∃ x y, κ x y ≠ κ x x :=
  let h := isAdmissibleJumpKernel_canonical hd zero_lt_one one_lt_two β zero_lt_one
  ⟨h.nontrivial_space, canonicalTemperingProfile β 1, perturbedEllipticJumpCoeff d, h,
    exists_ne_perturbedEllipticJumpCoeff hd⟩
/-- Negative witness: $\kappa \equiv 0$ violates `IsEllipticHolderJumpCoeff`. -/
theorem not_isEllipticHolderJumpCoeff_zero (d : ℕ) (α L₃ L₄ ρ : ℝ) :
    ¬ IsEllipticHolderJumpCoeff α L₃ L₄ ρ
      (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := fun h ↦ by linarith [h.pos 0 0]
/-- Negative witness: $\kappa \equiv 0$ violates `HasEllipticHolderJumpCoeff`. -/
theorem not_hasEllipticHolderJumpCoeff_zero (d : ℕ) (α : ℝ) :
    ¬ HasEllipticHolderJumpCoeff α (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
  fun ⟨L₃, L₄, ρ, hκ⟩ ↦ not_isEllipticHolderJumpCoeff_zero d α L₃ L₄ ρ hκ
/-- Negative witness: $\kappa \equiv 0$ violates `IsAdmissibleJumpKernel`. -/
theorem not_isAdmissibleJumpKernel_zero_coeff (d : ℕ) (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ) :
    ¬ IsAdmissibleJumpKernel β α ψ (fun _ _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := fun h ↦
  let ⟨L₃, L₄, ρ, hκ⟩ := h.hasEllipticHolderJumpCoeff
  not_isEllipticHolderJumpCoeff_zero d α L₃ L₄ ρ hκ
/-- Negative witness: dimension $d = 0$ violates `IsAdmissibleJumpKernel`. -/
theorem not_isAdmissibleJumpKernel_dim_zero (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ) :
    ¬ IsAdmissibleJumpKernel β α ψ κ := fun h ↦ Nat.not_succ_le_zero 0 h.one_le_dim
/-- Negative witness: stability index $\alpha = 2$ violates `IsAdmissibleJumpKernel`. -/
theorem not_isAdmissibleJumpKernel_alpha_two {d : ℕ} (β : ℝ≥0∞) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsAdmissibleJumpKernel β 2 ψ κ := fun h ↦ lt_irrefl (2 : ℝ) h.alpha_lt_two
end TemperingAndElliptic

/-! ### 3. Aronson Comparison Profiles $\Psi^1$, $\Psi^2$, and Global Spliced Profile $\Psi$ -/
section AronsonComparisonProfiles
/-- Small-time Aronson comparison profile $\Psi^1_{a, b, T}(t, r)$. -/
noncomputable def stableLikeSmallTimeProfile (β : ℝ≥0∞) (d : ℕ) (α a b T t r : ℝ) : ℝ :=
  if t ≤ 0 ∨ T ≤ 0 then 0 else if r ≤ 0 then t ^ (-(d : ℝ) / α)
  else if β ≤ 1 then
    min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α) * Real.exp (-b * r ^ β.toReal))
  else if r < 1 then min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))
  else if β ≠ ⊤ then
    t * Real.exp (-a * min
      (r * (truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ β.toReal))
  else (t / (T * r)) ^ (a * r)
section SmallTimeAPI
variable {β : ℝ≥0∞} {d : ℕ} {α a b T t r : ℝ}
/-- Definitional unfolding of `stableLikeSmallTimeProfile`. -/
lemma stableLikeSmallTimeProfile_def (β : ℝ≥0∞) (d : ℕ) (α a b T t r : ℝ) :
    stableLikeSmallTimeProfile β d α a b T t r =
      if t ≤ 0 ∨ T ≤ 0 then 0 else if r ≤ 0 then t ^ (-(d : ℝ) / α)
      else if β ≤ 1 then
        min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α) * Real.exp (-b * r ^ β.toReal))
      else if r < 1 then min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))
      else if β ≠ ⊤ then
        t * Real.exp (-a * min
          (r * (truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ β.toReal))
      else (t / (T * r)) ^ (a * r) := rfl
/-- `stableLikeSmallTimeProfile` vanishes for $t \le 0$. -/
@[simp, grind =] lemma stableLikeSmallTimeProfile_of_time_nonpos (β : ℝ≥0∞) (d : ℕ) (α a b T : ℝ)
    {t : ℝ} (ht : t ≤ 0) (r : ℝ) : stableLikeSmallTimeProfile β d α a b T t r = 0 := by
  simp [stableLikeSmallTimeProfile, ht]
/-- On-diagonal small-time profile evaluation at $r = 0$. -/
lemma stableLikeSmallTimeProfile_zero_right (ht : 0 < t) (hT : 0 < T) :
    stableLikeSmallTimeProfile β d α a b T t 0 = t ^ (-(d : ℝ) / α) := by
  simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT]
/-- Small-time profile formula in the regime $\beta \le 1$, $r > 0$. -/
lemma stableLikeSmallTimeProfile_of_le_one (hβ : β ≤ 1) (ht : 0 < t) (hT : 0 < T) (hr : 0 < r) :
    stableLikeSmallTimeProfile β d α a b T t r =
      min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α) * Real.exp (-b * r ^ β.toReal)) := by
  simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT, not_le.mpr hr, hβ]
/-- Small-time profile formula for $\beta > 1$ and $0 < r < 1$. -/
lemma stableLikeSmallTimeProfile_of_gt_one_of_lt_one (hβ : 1 < β) (ht : 0 < t) (hT : 0 < T)
    (hr0 : 0 < r) (hr1 : r < 1) :
    stableLikeSmallTimeProfile β d α a b T t r =
      min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) := by
  simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT, not_le.mpr hr0, not_le.mpr hβ,
    hr1]
/-- Small-time profile formula for $1 < \beta < \infty$ and $r \ge 1$. -/
lemma stableLikeSmallTimeProfile_of_Ioo_one_top (hβ1 : 1 < β) (hβtop : β ≠ ⊤) (ht : 0 < t)
    (hT : 0 < T) (hr : 1 ≤ r) :
    stableLikeSmallTimeProfile β d α a b T t r = t * Real.exp (-a * min
      (r * (truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ β.toReal)) := by
  simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT,
    not_le.mpr (zero_lt_one.trans_le hr), not_le.mpr hβ1, not_lt.mpr hr, hβtop]
/-- Small-time profile formula in the truncated regime $\beta = \infty$, $r \ge 1$. -/
lemma stableLikeSmallTimeProfile_of_top (ht : 0 < t) (hT : 0 < T) (hr : 1 ≤ r) :
    stableLikeSmallTimeProfile ⊤ d α a b T t r = (t / (T * r)) ^ (a * r) := by
  simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT,
    not_le.mpr (zero_lt_one.trans_le hr), not_lt.mpr hr]
end SmallTimeAPI
/-- Nonnegativity of `ProbabilityTheory.stableLikeSmallTimeProfile`. -/
theorem stableLikeSmallTimeProfile_nonneg (β : ℝ≥0∞) (d : ℕ) (α a b T t r : ℝ) :
    0 ≤ stableLikeSmallTimeProfile β d α a b T t r := by
  rw [stableLikeSmallTimeProfile_def]
  by_cases h0 : t ≤ 0 ∨ T ≤ 0; · simp [h0]
  · simp only [h0, ↓reduceIte]; push Not at h0; split_ifs with hr hβ hr1 htop
    · exact Real.rpow_nonneg h0.1.le _
    · push Not at hr; exact le_min (Real.rpow_nonneg h0.1.le _)
        (mul_nonneg (mul_nonneg h0.1.le (Real.rpow_nonneg hr.le _)) (Real.exp_pos _).le)
    · push Not at hr
      exact le_min (Real.rpow_nonneg h0.1.le _) (mul_nonneg h0.1.le (Real.rpow_nonneg hr.le _))
    · exact mul_nonneg h0.1.le (Real.exp_pos _).le
    · push Not at hr; exact Real.rpow_nonneg (div_nonneg h0.1.le (mul_nonneg h0.2.le hr.le)) _
/-- Parameter antitonicity of `ProbabilityTheory.stableLikeSmallTimeProfile` on $0 < t \le T$. -/
theorem stableLikeSmallTimeProfile_anti_param (β : ℝ≥0∞) (d : ℕ) (α : ℝ)
    {a₁ a₂ b₁ b₂ T t : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (ht : 0 < t) (htT : t ≤ T) (r : ℝ) :
    stableLikeSmallTimeProfile β d α a₂ b₂ T t r ≤
      stableLikeSmallTimeProfile β d α a₁ b₁ T t r := by
  have hT : 0 < T := ht.trans_le htT; by_cases hr : r ≤ 0
  · simp [stableLikeSmallTimeProfile, not_le.mpr ht, not_le.mpr hT, hr]
  · push Not at hr; by_cases hβ : β ≤ 1
    · simp only [stableLikeSmallTimeProfile_of_le_one hβ ht hT hr]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Real.rpow_nonneg hr.le _)))
        (mul_nonneg ht.le (Real.rpow_nonneg hr.le _)))
    · push Not at hβ; by_cases hr1 : r < 1
      · simp [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ ht hT hr hr1]
      · push Not at hr1; by_cases htop : β ≠ ⊤
        · simp only [stableLikeSmallTimeProfile_of_Ioo_one_top hβ htop ht hT hr1]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg ha) (le_min (mul_nonneg hr.le
              (Real.rpow_nonneg (truncatedPosLog_nonneg _) _)) (Real.rpow_nonneg hr.le _)))) ht.le
        · push Not at htop; subst htop; simp only [stableLikeSmallTimeProfile_of_top ht hT hr1]
          exact Real.rpow_le_rpow_of_exponent_ge (div_pos ht (mul_pos hT hr))
            ((div_le_one (mul_pos hT hr)).mpr (htT.trans (le_mul_of_one_le_right hT.le hr1)))
            (mul_le_mul_of_nonneg_right ha hr.le)
/-- Borel measurability of $t \mapsto \Psi^1_{a, b, T}(t, r)$. -/
theorem measurable_stableLikeSmallTimeProfile_left (β : ℝ≥0∞) (d : ℕ) (α a b T r : ℝ) :
    Measurable fun t ↦ stableLikeSmallTimeProfile β d α a b T t r := by
  by_cases hT : T ≤ 0
  · convert measurable_const (a := (0 : ℝ)) using 1; ext t; simp [stableLikeSmallTimeProfile, hT]
  · have hlog : Measurable fun t : ℝ ↦ truncatedPosLog (T * r / t) :=
      measurable_truncatedPosLog.comp (measurable_const.div measurable_id)
    simp_rw [stableLikeSmallTimeProfile_def, hT, or_false]
    refine Measurable.ite measurableSet_Iic measurable_const ?_; split_ifs
    · exact measurable_id.pow_const _
    · exact (measurable_id.pow_const _).min
        ((measurable_id.mul measurable_const).mul measurable_const)
    · exact (measurable_id.pow_const _).min (measurable_id.mul measurable_const)
    · exact measurable_id.mul ((measurable_const.mul
        ((measurable_const.mul (hlog.pow_const _)).min measurable_const)).exp)
    · exact (measurable_id.div measurable_const).pow_const _
/-- Large-time Aronson comparison profile $\Psi^2_{a, T}(t, r)$. -/
noncomputable def stableLikeLargeTimeProfile (β : ℝ≥0∞) (d : ℕ) (α a T t r : ℝ) : ℝ :=
  if t ≤ 0 ∨ T ≤ 0 then 0 else if β = 0 then
    if r ≤ 0 then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))
  else if r ≤ 0 then t ^ (-(d : ℝ) / 2)
  else if β ≤ 1 then t ^ (-(d : ℝ) / 2) * Real.exp (-a * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))
  else if β ≠ ⊤ then t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
      (r * (1 + truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ (2 : ℕ) / t))
  else t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
      (r * (1 + truncatedPosLog (T * r / t))) (r ^ (2 : ℕ) / t))
section LargeTimeAPI
variable {β : ℝ≥0∞} {d : ℕ} {α a T t r : ℝ}
/-- Definitional unfolding of `stableLikeLargeTimeProfile`. -/
lemma stableLikeLargeTimeProfile_def (β : ℝ≥0∞) (d : ℕ) (α a T t r : ℝ) :
    stableLikeLargeTimeProfile β d α a T t r =
      if t ≤ 0 ∨ T ≤ 0 then 0 else if β = 0 then
        if r ≤ 0 then t ^ (-(d : ℝ) / α) else min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))
      else if r ≤ 0 then t ^ (-(d : ℝ) / 2)
      else if β ≤ 1 then t ^ (-(d : ℝ) / 2) * Real.exp (-a * min (r ^ β.toReal) (r ^ (2 : ℕ) / t))
      else if β ≠ ⊤ then t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
          (r * (1 + truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ (2 : ℕ) / t))
      else t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
          (r * (1 + truncatedPosLog (T * r / t))) (r ^ (2 : ℕ) / t)) := rfl
/-- `stableLikeLargeTimeProfile` vanishes for $t \le 0$. -/
@[simp, grind =] lemma stableLikeLargeTimeProfile_of_time_nonpos (β : ℝ≥0∞) (d : ℕ) (α a T : ℝ)
    {t : ℝ} (ht : t ≤ 0) (r : ℝ) : stableLikeLargeTimeProfile β d α a T t r = 0 := by
  simp [stableLikeLargeTimeProfile, ht]
/-- Large-time profile evaluation for $\beta = 0$ and $r \le 0$. -/
lemma stableLikeLargeTimeProfile_zero_of_nonpos (ht : 0 < t) (hT : 0 < T) (hr : r ≤ 0) :
    stableLikeLargeTimeProfile 0 d α a T t r = t ^ (-(d : ℝ) / α) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT, hr]
/-- Large-time profile formula for $\beta = 0$ and $r > 0$. -/
lemma stableLikeLargeTimeProfile_zero_of_pos (ht : 0 < t) (hT : 0 < T) (hr : 0 < r) :
    stableLikeLargeTimeProfile 0 d α a T t r =
      min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT, not_le.mpr hr]
/-- Large-time profile evaluation for $\beta \neq 0$ and $r \le 0$. -/
lemma stableLikeLargeTimeProfile_ne_zero_of_nonpos (hβ : β ≠ 0) (ht : 0 < t) (hT : 0 < T)
    (hr : r ≤ 0) : stableLikeLargeTimeProfile β d α a T t r = t ^ (-(d : ℝ) / 2) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT, hβ, hr]
/-- Large-time profile formula for $0 < \beta \le 1$ and $r > 0$. -/
lemma stableLikeLargeTimeProfile_of_Ioc_zero_one (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) (ht : 0 < t)
    (hT : 0 < T) (hr : 0 < r) :
    stableLikeLargeTimeProfile β d α a T t r =
      t ^ (-(d : ℝ) / 2) * Real.exp (-a * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT, hβ0, not_le.mpr hr, hβ1]
/-- Large-time profile formula for $1 < \beta < \infty$ and $r > 0$. -/
lemma stableLikeLargeTimeProfile_of_Ioo_one_top (hβ1 : 1 < β) (hβtop : β ≠ ⊤) (ht : 0 < t)
    (hT : 0 < T) (hr : 0 < r) :
    stableLikeLargeTimeProfile β d α a T t r = t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
      (r * (1 + truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal)) (r ^ (2 : ℕ) / t)) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT,
    (zero_lt_one.trans hβ1).ne', not_le.mpr hr, not_le.mpr hβ1, hβtop]
/-- Large-time profile formula for $\beta = \infty$ and $r > 0$. -/
lemma stableLikeLargeTimeProfile_of_top (ht : 0 < t) (hT : 0 < T) (hr : 0 < r) :
    stableLikeLargeTimeProfile ⊤ d α a T t r = t ^ (-(d : ℝ) / 2) * Real.exp (-a * min
      (r * (1 + truncatedPosLog (T * r / t))) (r ^ (2 : ℕ) / t)) := by
  simp [stableLikeLargeTimeProfile, not_le.mpr ht, not_le.mpr hT, not_le.mpr hr]
end LargeTimeAPI
private lemma exists_largeTimeProfile_eq_mul_exp {β : ℝ≥0∞} (hβ0 : β ≠ 0) (d : ℕ) (α T t r : ℝ)
    (ht : 0 < t) (hT : 0 < T) (hr : 0 < r) :
    ∃ X ≥ 0, (1 ≤ r → r ^ (if β ≤ 1 then β.toReal else 1) ≤ X) ∧
      ∀ a, stableLikeLargeTimeProfile β d α a T t r =
        t ^ (-(d : ℝ) / 2) * Real.exp (-a * min X (r ^ (2 : ℕ) / t)) := by
  by_cases hβ1 : β ≤ 1
  · exact ⟨r ^ β.toReal, Real.rpow_nonneg hr.le _, fun _ ↦ by simp [hβ1],
      fun a ↦ stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 ht hT hr⟩
  · have hlog := le_add_of_nonneg_right (a := (1 : ℝ)) (truncatedPosLog_nonneg (T * r / t))
    by_cases htop : β ≠ ⊤
    · have hβr : 1 < β.toReal :=
        ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono htop (not_le.mp hβ1)
      refine ⟨r * (1 + truncatedPosLog (T * r / t)) ^ ((β.toReal - 1) / β.toReal),
        mul_nonneg hr.le (Real.rpow_nonneg (zero_le_one.trans hlog) _), fun _ ↦ by
          simpa [hβ1] using le_mul_of_one_le_right hr.le
            (Real.one_le_rpow hlog (div_nonneg (by linarith) (by linarith))),
        fun a ↦ stableLikeLargeTimeProfile_of_Ioo_one_top (not_le.mp hβ1) htop ht hT hr⟩
    · push Not at htop; subst htop
      exact ⟨r * (1 + truncatedPosLog (T * r / t)), mul_nonneg hr.le (zero_le_one.trans hlog),
        fun _ ↦ by simpa using le_mul_of_one_le_right hr.le hlog,
        fun a ↦ stableLikeLargeTimeProfile_of_top ht hT hr⟩
/-- Nonnegativity of `ProbabilityTheory.stableLikeLargeTimeProfile`. -/
theorem stableLikeLargeTimeProfile_nonneg (β : ℝ≥0∞) (d : ℕ) (α a T t r : ℝ) :
    0 ≤ stableLikeLargeTimeProfile β d α a T t r := by
  rw [stableLikeLargeTimeProfile_def]
  by_cases h0 : t ≤ 0 ∨ T ≤ 0; · simp [h0]
  · simp only [h0, ↓reduceIte]; push Not at h0; split_ifs with hβ hr hr hβ1 htop
    · exact Real.rpow_nonneg h0.1.le _
    · push Not at hr
      exact le_min (Real.rpow_nonneg h0.1.le _) (mul_nonneg h0.1.le (Real.rpow_nonneg hr.le _))
    · exact Real.rpow_nonneg h0.1.le _
    all_goals exact mul_nonneg (Real.rpow_nonneg h0.1.le _) (Real.exp_pos _).le
/-- Borel measurability of $t \mapsto \Psi^2_{a, T}(t, r)$. -/
theorem measurable_stableLikeLargeTimeProfile_left (β : ℝ≥0∞) (d : ℕ) (α a T r : ℝ) :
    Measurable fun t ↦ stableLikeLargeTimeProfile β d α a T t r := by
  by_cases hT : T ≤ 0
  · convert measurable_const (a := (0 : ℝ)) using 1; ext t; simp [stableLikeLargeTimeProfile, hT]
  · have hlog : Measurable fun t : ℝ ↦ truncatedPosLog (T * r / t) :=
      measurable_truncatedPosLog.comp (measurable_const.div measurable_id)
    have hsq : Measurable fun t : ℝ ↦ r ^ (2 : ℕ) / t := measurable_const.div measurable_id
    simp_rw [stableLikeLargeTimeProfile_def, hT, or_false]
    refine Measurable.ite measurableSet_Iic measurable_const ?_; split_ifs
    · exact measurable_id.pow_const _
    · exact (measurable_id.pow_const _).min (measurable_id.mul measurable_const)
    · exact measurable_id.pow_const _
    · exact (measurable_id.pow_const _).mul ((measurable_const.mul (measurable_const.min hsq)).exp)
    · exact (measurable_id.pow_const _).mul ((measurable_const.mul
        ((measurable_const.mul ((measurable_const.add hlog).pow_const _)).min hsq)).exp)
    · exact (measurable_id.pow_const _).mul
        ((measurable_const.mul ((measurable_const.mul (measurable_const.add hlog)).min hsq)).exp)
/-- Global spliced Aronson comparison profile $\Psi_{a, b, T}(t, r)$. -/
noncomputable def stableLikeGlobalProfile (β : ℝ≥0∞) (d : ℕ) (α a b T t r : ℝ) : ℝ :=
  if t ≤ T then stableLikeSmallTimeProfile β d α a b T t r
  else stableLikeLargeTimeProfile β d α a T t r
/-- For $t \le T$, the global comparison profile agrees with `stableLikeSmallTimeProfile`. -/
@[simp, grind =] lemma stableLikeGlobalProfile_of_le (β : ℝ≥0∞) (d : ℕ) (α a b : ℝ) {T t : ℝ}
    (ht : t ≤ T) (r : ℝ) :
    stableLikeGlobalProfile β d α a b T t r = stableLikeSmallTimeProfile β d α a b T t r := by
  simp [stableLikeGlobalProfile, ht]
/-- For $t > T$, the global comparison profile agrees with `stableLikeLargeTimeProfile`. -/
@[simp, grind =] lemma stableLikeGlobalProfile_of_gt (β : ℝ≥0∞) (d : ℕ) (α a b : ℝ) {T t : ℝ}
    (ht : T < t) (r : ℝ) :
    stableLikeGlobalProfile β d α a b T t r = stableLikeLargeTimeProfile β d α a T t r := by
  simp [stableLikeGlobalProfile, not_le.mpr ht]
/-- Nonnegativity of `ProbabilityTheory.stableLikeGlobalProfile`. -/
theorem stableLikeGlobalProfile_nonneg (β : ℝ≥0∞) (d : ℕ) (α a b T t r : ℝ) :
    0 ≤ stableLikeGlobalProfile β d α a b T t r := by
  by_cases ht : t ≤ T <;>
    simp [stableLikeGlobalProfile, ht, stableLikeSmallTimeProfile_nonneg,
      stableLikeLargeTimeProfile_nonneg]
/-- Borel measurability of $t \mapsto \Psi_{a, b, T}(t, r)$. -/
theorem measurable_stableLikeGlobalProfile_left (β : ℝ≥0∞) (d : ℕ) (α a b T r : ℝ) :
    Measurable fun t ↦ stableLikeGlobalProfile β d α a b T t r :=
  Measurable.ite measurableSet_Iic (measurable_stableLikeSmallTimeProfile_left β d α a b T r)
    (measurable_stableLikeLargeTimeProfile_left β d α a T r)
end AronsonComparisonProfiles

/-! ### 4. Transient-Regime Green-Function Integral Comparability on $(0, \infty)$ -/

section GreenProfileBounds

private lemma exp_neg_mul_le_one {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
private lemma setIntegral_mono_on {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (h : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ≤ ∫ x in s, g x :=
  integral_mono_ae hf hg (by filter_upwards [ae_restrict_mem hs] with x hx; exact h x hx)
private lemma setIntegral_mono_on_subset {f g : ℝ → ℝ} {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) (hf : IntegrableOn f s volume)
    (hg : IntegrableOn g t volume) (h0 : ∀ x ∈ t, 0 ≤ g x) (hle : ∀ x ∈ s, f x ≤ g x) :
    ∫ x in s, f x ≤ ∫ x in t, g x :=
  (setIntegral_mono_on hs hf (hg.mono_set hst) hle).trans (setIntegral_mono_set hg
    (by filter_upwards [ae_restrict_mem ht] with x hx; exact h0 x hx) hst.eventuallySubset)
private lemma setIntegral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioi a) volume) :
    ∫ x in Ioi a, f x = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  have hu : Ioi a = Ioc a b ∪ Ioi b := (Ioc_union_Ioi_eq_Ioi hab).symm
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set (hu ▸ subset_union_left)) (hf.mono_set (hu ▸ subset_union_right))]
private lemma integrableOn_mono_nonneg {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg : IntegrableOn g s volume) (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ x ∈ s, 0 ≤ f x) (hle : ∀ x ∈ s, f x ≤ g x) : IntegrableOn f s volume :=
  hg.mono' hf.restrict (by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (h0 x hx)]; exact hle x hx)
private lemma smallTimeProfile_le_one_of_gt_one {β : ℝ≥0∞} (hβ : 1 < β) (d : ℕ) {α a b t r : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioc 0 1) (hr : 1 ≤ r) :
    stableLikeSmallTimeProfile β d α a b 1 t r ≤ 1 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  by_cases htop : β ≠ ⊤
  · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ htop ht.1 zero_lt_one hr]
    exact (mul_le_of_le_one_right ht.1.le (exp_neg_mul_le_one ha.le
      (le_min (mul_nonneg hr0.le (Real.rpow_nonneg (truncatedPosLog_nonneg _) _))
        (Real.rpow_nonneg hr0.le _)))).trans ht.2
  · push Not at htop; subst htop; rw [stableLikeSmallTimeProfile_of_top ht.1 zero_lt_one hr]
    exact Real.rpow_le_one (div_nonneg ht.1.le (by positivity))
      ((div_le_one (by positivity)).mpr (by rw [one_mul]; exact ht.2.trans hr))
      (mul_nonneg ha.le hr0.le)
private lemma stableLikeLargeTimeProfile_le_rpow_of_ne_zero {β : ℝ≥0∞} (hβ : β ≠ 0) (d : ℕ)
    {α a t r : ℝ} (ha : 0 < a) (ht : 0 < t) (hr : 0 < r) :
    stableLikeLargeTimeProfile β d α a 1 t r ≤ t ^ (-(d : ℝ) / 2) := by
  obtain ⟨X, hX, _, heq⟩ := exists_largeTimeProfile_eq_mul_exp hβ d α 1 t r ht zero_lt_one hr
  rw [heq]; exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _)
    (exp_neg_mul_le_one ha.le (le_min hX (div_nonneg (sq_nonneg r) ht.le)))

/-- Off-diagonal time integrability of $t \mapsto \Psi_{a, b, 1}(t, r)$ on $(0, \infty)$ in the
transient dimension regime. -/
theorem integrableOn_Ioi_stableLikeGlobalProfile (β : ℝ≥0∞) {d : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t ↦ stableLikeGlobalProfile β d α a b 1 t r) (Ioi 0) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  have hmeas :=
    (measurable_stableLikeGlobalProfile_left β d α a b 1 r).aestronglyMeasurable (μ := volume)
  refine IntegrableOn.union (integrableOn_mono_nonneg measurableSet_Ioc
      (integrableOn_const (C := max (1 : ℝ) (r ^ (-(d : ℝ) - α))) (by simp)) hmeas
      (fun _ _ ↦ stableLikeGlobalProfile_nonneg ..) fun t ht ↦ ?_) ?_
  · have ht0 : 0 < t := ht.1; rw [stableLikeGlobalProfile_of_le β d α a b ht.2 r]
    by_cases hβ : β ≤ 1
    · rw [stableLikeSmallTimeProfile_of_le_one hβ ht0 zero_lt_one hr]
      exact ((min_le_right _ _).trans (mul_le_of_le_one_right (by positivity)
        (exp_neg_mul_le_one hb.le (Real.rpow_nonneg hr.le _)))).trans
        ((mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) ht.2).trans (le_max_right _ _))
    · push Not at hβ; by_cases hr1 : r < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ ht0 zero_lt_one hr hr1]
        exact (min_le_right _ _).trans
          ((mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) ht.2).trans (le_max_right _ _))
      · exact (smallTimeProfile_le_one_of_gt_one hβ d ha ht (not_lt.mp hr1)).trans (le_max_left _ _)
  · by_cases hβ : β = 0
    · subst hβ; simp only [↓reduceIte] at hd
      refine integrableOn_mono_nonneg measurableSet_Ioi
        (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / α) ((div_lt_iff₀ hα₀).mpr (by linarith))
          zero_lt_one) hmeas (fun _ _ ↦ stableLikeGlobalProfile_nonneg ..) fun t ht ↦ by
        rw [stableLikeGlobalProfile_of_gt 0 d α a b ht r,
          stableLikeLargeTimeProfile_zero_of_pos (zero_lt_one.trans ht) zero_lt_one hr]
        exact min_le_left _ _
    · simp only [hβ, ↓reduceIte] at hd
      refine integrableOn_mono_nonneg measurableSet_Ioi
        (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / 2) (by linarith) zero_lt_one) hmeas
        (fun _ _ ↦ stableLikeGlobalProfile_nonneg ..) fun t ht ↦ by
        rw [stableLikeGlobalProfile_of_gt β d α a b ht r]
        exact stableLikeLargeTimeProfile_le_rpow_of_ne_zero hβ d ha (zero_lt_one.trans ht) hr

section GreenHelpers
variable {β : ℝ≥0∞} {d : ℕ} {α a b r : ℝ}
section
variable (h : IntegrableOn (fun t ↦ stableLikeGlobalProfile β d α a b 1 t r) (Ioi 0) volume)
include h
private lemma integrableOn_small_Ioc :
    IntegrableOn (fun t ↦ stableLikeSmallTimeProfile β d α a b 1 t r) (Ioc 0 1) volume :=
  (h.mono_set Ioc_subset_Ioi_self).congr_fun
    (fun _ ht ↦ stableLikeGlobalProfile_of_le β d α a b ht.2 r) measurableSet_Ioc
private lemma integrableOn_large_Ioi :
    IntegrableOn (fun t ↦ stableLikeLargeTimeProfile β d α a 1 t r) (Ioi 1) volume :=
  (h.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
    (fun _ ht ↦ stableLikeGlobalProfile_of_gt β d α a b ht r) measurableSet_Ioi
private lemma setIntegral_Ioi_globalProfile_split :
    ∫ t in Ioi 0, stableLikeGlobalProfile β d α a b 1 t r =
      (∫ t in Ioc 0 1, stableLikeSmallTimeProfile β d α a b 1 t r) +
        ∫ t in Ioi 1, stableLikeLargeTimeProfile β d α a 1 t r := by
  rw [setIntegral_Ioi_split zero_le_one h]
  exact congr_arg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Ioc
      fun _ ht ↦ stableLikeGlobalProfile_of_le β d α a b ht.2 r)
    (setIntegral_congr_fun measurableSet_Ioi
      fun _ ht ↦ stableLikeGlobalProfile_of_gt β d α a b ht r)
end
private lemma setIntegral_Ioc_rpow_alpha (hr : 0 < r) :
    ∫ t in Ioc 0 (r ^ α), t ^ (1 : ℝ) * r ^ (-(d : ℝ) - α) = (1 / 2) * r ^ (α - (d : ℝ)) := by
  rw [integral_mul_const, ← intervalIntegral.integral_of_le (Real.rpow_pos_of_pos hr α).le,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1)), Real.zero_rpow (by norm_num), sub_zero,
    show (r ^ α) ^ ((1 : ℝ) + 1) / ((1 : ℝ) + 1) * r ^ (-(d : ℝ) - α) =
      (1 / 2) * ((r ^ α) ^ ((1 : ℝ) + 1) * r ^ (-(d : ℝ) - α)) by ring,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 2; ring
private lemma setIntegral_Ioi_rpow_neg_div {c s : ℝ} (hc : 1 < c) (hs : 0 < s) :
    ∫ t in Ioi s, t ^ (-c) = s ^ (1 - c) / (c - 1) := by
  rw [integral_Ioi_rpow_of_lt (by linarith) hs, show -c + 1 = 1 - c by ring, neg_div]
  have := sub_ne_zero.mpr hc.ne'; have := sub_ne_zero.mpr hc.ne; field_simp; linarith
private lemma setIntegral_Ioi_rpow_neg_half (hd : 2 < (d : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, t ^ (-(d : ℝ) / 2) = (2 / ((d : ℝ) - 2)) * s ^ (1 - (d : ℝ) / 2) := by
  rw [show (fun t : ℝ ↦ t ^ (-(d : ℝ) / 2)) = fun t ↦ t ^ (-((d : ℝ) / 2)) from
    funext fun t ↦ by rw [neg_div], setIntegral_Ioi_rpow_neg_div (by linarith) hs]
  have := sub_ne_zero.mpr hd.ne'; field_simp
private lemma setIntegral_Ioi_rpow_neg_half_sq (hd : 2 < (d : ℝ)) (hr : 0 < r) :
    ∫ t in Ioi (r ^ (2 : ℕ)), t ^ (-(d : ℝ) / 2) = (2 / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ)) := by
  rw [setIntegral_Ioi_rpow_neg_half hd (by positivity), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le]; congr 2; norm_num; ring
private lemma mul_rpow_le_rpow_neg_div_iff {t : ℝ} (hα : 0 < α) (ht : 0 < t) (hr : 0 < r) :
    t * r ^ (-(d : ℝ) - α) ≤ t ^ (-(d : ℝ) / α) ↔ t ≤ r ^ α := by
  rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, neg_div, Real.rpow_neg hr.le,
    Real.rpow_neg ht.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos ht _), one_mul,
    ← Real.rpow_one_add' ht.le (by positivity),
    show r ^ ((d : ℝ) + α) = (r ^ α) ^ (1 + (d : ℝ) / α) by
      rw [← Real.rpow_mul hr.le]; congr 1; field_simp; ring]
  exact Real.rpow_le_rpow_iff ht.le (Real.rpow_nonneg hr.le _) (by positivity)
private lemma integrableOn_pureStableKernel (hα : 0 < α) (hd : α < (d : ℝ)) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)))
      (Ioi 0) volume := by
  have hs := Real.rpow_pos_of_pos hr α; rw [(Ioc_union_Ioi_eq_Ioi hs.le).symm]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α))) volume :=
    ((measurable_id.pow_const _).min (measurable_id.mul measurable_const)).aestronglyMeasurable
  exact IntegrableOn.union
    (integrableOn_mono_nonneg measurableSet_Ioc
      (integrableOn_const (C := r ^ α * r ^ (-(d : ℝ) - α)) (by simp)) hmeas
      (fun t ht ↦ le_min (Real.rpow_nonneg ht.1.le _)
        (mul_nonneg ht.1.le (Real.rpow_nonneg hr.le _)))
      fun t ht ↦ (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ht.2 (by positivity)))
    (integrableOn_mono_nonneg measurableSet_Ioi
      (integrableOn_Ioi_rpow_of_lt (a := -(d : ℝ) / α) ((div_lt_iff₀ hα).mpr (by linarith)) hs)
      hmeas (fun t ht ↦ le_min (Real.rpow_nonneg (hs.trans ht).le _)
        (mul_nonneg (hs.trans ht).le (by positivity))) fun _ _ ↦ min_le_left _ _)
private lemma setIntegral_pureStableKernel (hα : 0 < α) (hd : α < (d : ℝ)) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) =
      (1 / 2 + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) := by
  have hs := Real.rpow_pos_of_pos hr α
  rw [setIntegral_Ioi_split hs.le (integrableOn_pureStableKernel hα hd hr),
    setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ t ^ (1 : ℝ) * r ^ (-(d : ℝ) - α))
      fun t ht ↦ by
        dsimp only
        rw [min_eq_right ((mul_rpow_le_rpow_neg_div_iff hα ht.1 hr).mpr ht.2), Real.rpow_one],
    setIntegral_Ioc_rpow_alpha hr,
    setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ t ^ (-((d : ℝ) / α))) fun t ht ↦ by
      dsimp only; have hge : t ^ (-(d : ℝ) / α) ≤ t * r ^ (-(d : ℝ) - α) := by
        by_contra hlt; push Not at hlt
        exact not_le.mpr ht ((mul_rpow_le_rpow_neg_div_iff hα (hs.trans ht) hr).mp hlt.le)
      rw [min_eq_left hge, neg_div],
    setIntegral_Ioi_rpow_neg_div ((one_lt_div hα).mpr hd) hs, ← Real.rpow_mul hr.le,
    show α * (1 - (d : ℝ) / α) = α - (d : ℝ) by field_simp]
  have := sub_ne_zero.mpr hd.ne'; have := sub_ne_zero.mpr ((one_lt_div hα).mpr hd).ne'; field_simp
private lemma exp_neg_le_factorial_div_pow {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (-u) ≤ (n.factorial : ℝ) / u ^ n := by
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu n), one_mul]
  exact ((div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp u hu.le n)).trans_eq (mul_comm _ _)
private lemma exp_neg_mul_le_rpow_neg_dim {θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hr : 1 ≤ r) :
    let k := Nat.ceil ((d : ℝ) / θ)
    Real.exp (-a * r ^ θ) ≤ ((k.factorial : ℝ) / a ^ k) * r ^ (-(d : ℝ)) := by
  intro k; have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : Real.exp (-a * r ^ θ) ≤ ((k.factorial : ℝ) / a ^ k) * (r ^ θ) ^ (-(k : ℝ)) := by
    rw [neg_mul]
    refine (exp_neg_le_factorial_div_pow (mul_pos ha (Real.rpow_pos_of_pos hr0 θ)) k).trans_eq ?_
    rw [mul_pow, Real.rpow_neg (Real.rpow_nonneg hr0.le _), Real.rpow_natCast]; field_simp
  have hk : (d : ℝ) ≤ (k : ℝ) * θ := (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Real.rpow_mul hr0.le]; exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
private lemma smallTimeProfile_le_of_ge_one {t : ℝ} (hα₀ : 0 < α) (hd : 2 < (d : ℝ)) (ha : 0 < a)
    (hb : 0 < b) (ht : t ∈ Ioc 0 1) (hr : 1 ≤ r) :
    stableLikeSmallTimeProfile β d α a b 1 t r ≤
      max (Real.exp 1 ^ ((d : ℝ) - 2)) ((d.factorial : ℝ) / a ^ d) * r ^ (2 - (d : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr; have ht0 : 0 < t := ht.1
  set C := max (Real.exp 1 ^ ((d : ℝ) - 2)) ((d.factorial : ℝ) / a ^ d)
  have hC1 : 1 ≤ C :=
    (Real.one_le_rpow (Real.one_le_exp zero_le_one) (by linarith)).trans (le_max_left _ _)
  by_cases hβ1 : β ≤ 1
  · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 zero_lt_one hr0]
    exact (((min_le_right _ _).trans (mul_le_of_le_one_right (by positivity)
      (exp_neg_mul_le_one hb.le (Real.rpow_nonneg hr0.le _)))).trans
      ((mul_le_of_le_one_left (by positivity) ht.2).trans
        (Real.rpow_le_rpow_of_exponent_le hr (by linarith)))).trans
      (le_mul_of_one_le_left (by positivity) hC1)
  · push Not at hβ1; by_cases hre : r < Real.exp 1
    · refine (smallTimeProfile_le_one_of_gt_one hβ1 d ha ht hr).trans ?_
      rw [show (1 : ℝ) = r ^ ((d : ℝ) - 2) * r ^ (2 - (d : ℝ)) by
        rw [← Real.rpow_add hr0, show (d : ℝ) - 2 + (2 - (d : ℝ)) = 0 by ring, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow hr0.le hre.le (by linarith)).trans (le_max_left _ _)) (by positivity)
    · push Not at hre
      have hexp : Real.exp (-a * r) ≤ C * r ^ (2 - (d : ℝ)) := by
        have h1 := exp_neg_mul_le_rpow_neg_dim (d := d) ha zero_lt_one hr
        simp only [Real.rpow_one, div_one, Nat.ceil_natCast] at h1
        exact h1.trans (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) (by positivity)
          (zero_le_one.trans hC1))
      refine le_trans ?_ hexp; by_cases htop : β ≠ ⊤
      · rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 htop ht0 zero_lt_one hr, one_mul]
        have hβr : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono htop hβ1
        have hrt : Real.exp 1 ≤ r / t := hre.trans (le_div_self hr0.le ht0 ht.2)
        have hlog : 1 ≤ truncatedPosLog (r / t) := by
          rw [truncatedPosLog_of_one_le ((Real.one_le_exp zero_le_one).trans hrt)]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hrt)
        exact (mul_le_of_le_one_left (Real.exp_pos _).le ht.2).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (le_min (le_mul_of_one_le_right hr0.le
            (Real.one_le_rpow hlog (div_nonneg (by linarith) (by linarith))))
            ((Real.rpow_one r).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hr hβr.le)))
            (neg_nonpos.mpr ha.le)))
      · push Not at htop; subst htop; rw [stableLikeSmallTimeProfile_of_top ht0 zero_lt_one hr]
        have hbase : t / (1 * r) ≤ Real.exp (-1) := by
          rw [one_mul, Real.exp_neg]
          exact ((div_le_div_of_nonneg_right ht.2 hr0.le).trans_eq (one_div r)).trans
            ((inv_le_inv₀ hr0 (Real.exp_pos 1)).mpr hre)
        exact (Real.rpow_le_rpow (div_nonneg ht0.le (by positivity)) hbase
          (mul_nonneg ha.le hr0.le)).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
private lemma setIntegral_Ioi_large_le_of_ge_one (hβ0 : β ≠ 0) (hα₀ : 0 < α) (hd : 2 < (d : ℝ))
    (ha : 0 < a) (hr : 1 ≤ r) :
    let θ := if β ≤ 1 then β.toReal else 1
    let k := Nat.ceil ((d : ℝ) / θ)
    ∫ t in Ioi 1, stableLikeLargeTimeProfile β d α a 1 t r ≤
      (2 / ((d : ℝ) - 2) + (k.factorial : ℝ) / a ^ k + (d.factorial : ℝ) / a ^ d) *
        r ^ (2 - (d : ℝ)) := by
  intro θ k; have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr2 : 1 ≤ r ^ (2 : ℕ) := one_le_pow₀ hr
  have hθ_pos : 0 < θ := by
    dsimp [θ]; split_ifs with hβ1
    · exact ENNReal.toReal_pos hβ0 (lt_of_le_of_lt hβ1 ENNReal.one_lt_top).ne
    · exact zero_lt_one
  have hint_lg := integrableOn_large_Ioi (integrableOn_Ioi_stableLikeGlobalProfile β (d := d) hα₀ ha
    zero_lt_one (by simpa [hβ0] using hd) hr0)
  rw [setIntegral_Ioi_split hr2 hint_lg]
  have htail : ∫ t in Ioi (r ^ (2 : ℕ)), stableLikeLargeTimeProfile β d α a 1 t r ≤
      (2 / ((d : ℝ) - 2)) * r ^ (2 - (d : ℝ)) :=
    (setIntegral_mono_on measurableSet_Ioi (hint_lg.mono_set (Ioi_subset_Ioi hr2))
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)) fun t ht ↦
        stableLikeLargeTimeProfile_le_rpow_of_ne_zero hβ0 d ha
          ((by positivity : (0 : ℝ) < r ^ (2 : ℕ)).trans ht) hr0).trans_eq
      (setIntegral_Ioi_rpow_neg_half_sq hd hr0)
  set M := (k.factorial : ℝ) / a ^ k + (d.factorial : ℝ) / a ^ d
  have hmid : ∫ t in Ioc 1 (r ^ (2 : ℕ)), stableLikeLargeTimeProfile β d α a 1 t r ≤
      M * r ^ (2 - (d : ℝ)) := by
    refine ((setIntegral_mono_on measurableSet_Ioc (hint_lg.mono_set Ioc_subset_Ioi_self)
      (integrableOn_const (C := M * r ^ (-(d : ℝ))) (by simp)) fun t ht ↦ ?_).trans_eq
      (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hr2), smul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans_eq (by
        rw [show r ^ (2 : ℕ) * (M * r ^ (-(d : ℝ))) = M * (r ^ (2 : ℕ) * r ^ (-(d : ℝ))) by ring,
          ← Real.rpow_natCast r 2, ← Real.rpow_add hr0, Nat.cast_ofNat, ← sub_eq_add_neg]))
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    obtain ⟨X, _, hX_ge, heq⟩ :=
      exists_largeTimeProfile_eq_mul_exp hβ0 d α 1 t r ht0 zero_lt_one hr0
    rw [heq]
    have hmin : Real.exp (-a * min X (r ^ (2 : ℕ) / t)) ≤
        Real.exp (-a * r ^ θ) + Real.exp (-a * (r ^ (2 : ℕ) / t)) := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_min (hX_ge hr) le_rfl)
        (neg_nonpos.mpr ha.le))).trans ?_
      rcases min_cases (r ^ θ) (r ^ (2 : ℕ) / t) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have h1 : t ^ (-(d : ℝ) / 2) * Real.exp (-a * r ^ θ) ≤
        ((k.factorial : ℝ) / a ^ k) * r ^ (-(d : ℝ)) :=
      (mul_le_of_le_one_left (Real.exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le
        (by linarith))).trans (exp_neg_mul_le_rpow_neg_dim (d := d) ha hθ_pos hr)
    have h2 : t ^ (-(d : ℝ) / 2) * Real.exp (-a * (r ^ (2 : ℕ) / t)) ≤
        ((d.factorial : ℝ) / a ^ d) * r ^ (-(d : ℝ)) := by
      have htd : t ^ ((d : ℝ) / 2) ≤ r ^ d := by
        have := Real.rpow_le_rpow ht0.le ht.2 (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2)
        rwa [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le,
          show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by norm_num; ring, Real.rpow_natCast] at this
      have ht1 : t ^ (-(d : ℝ) / 2) * t ^ d = t ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast t d, ← Real.rpow_add ht0]; congr 1; ring
      rw [neg_mul]; refine (mul_le_mul_of_nonneg_left (exp_neg_le_factorial_div_pow
        (u := a * (r ^ (2 : ℕ) / t)) (by positivity) d) (Real.rpow_nonneg ht0.le _)).trans ?_
      rw [mul_pow, div_pow, pow_right_comm, sq, Real.rpow_neg hr0.le, Real.rpow_natCast]
      have := pow_ne_zero d ha.ne'; have := pow_ne_zero d hr0.ne'; have := pow_ne_zero d ht0.ne'
      rw [show t ^ (-(d : ℝ) / 2) * ((d.factorial : ℝ) / (a ^ d * (r ^ d * r ^ d / t ^ d))) =
          ((d.factorial : ℝ) / a ^ d) * (r ^ d)⁻¹ * (t ^ ((d : ℝ) / 2) / r ^ d) by
        rw [← ht1]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr htd)
    have htot := (mul_le_mul_of_nonneg_left hmin (Real.rpow_nonneg ht0.le (-(d : ℝ) / 2))).trans_eq
      (mul_add _ _ _)
    dsimp only [M]; linarith
  dsimp only [M] at hmid; linarith
private lemma green_profile_bounds_zero (hα₀ : 0 < α) (ha : 0 < a) (hb : 0 < b) (hd : α < (d : ℝ))
    (hr : 0 < r) :
    let K := 1 / 2 + α / ((d : ℝ) - α)
    (Real.exp (-b) * K) * r ^ (α - (d : ℝ)) ≤
        (∫ t in Ioi 0, stableLikeGlobalProfile 0 d α a b 1 t r) ∧
      (∫ t in Ioi 0, stableLikeGlobalProfile 0 d α a b 1 t r) ≤ K * r ^ (α - (d : ℝ)) := by
  intro K
  have hint_g := integrableOn_Ioi_stableLikeGlobalProfile 0 (d := d) hα₀ ha hb (by simpa) hr
  have hint_p := integrableOn_pureStableKernel hα₀ hd hr
  have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hpw : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-b) * min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) ≤
        stableLikeGlobalProfile 0 d α a b 1 t r ∧
      stableLikeGlobalProfile 0 d α a b 1 t r ≤
        min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) := fun t (ht : 0 < t) ↦ by
    by_cases ht1 : t ≤ 1
    · rw [stableLikeGlobalProfile_of_le 0 d α a b ht1 r,
        stableLikeSmallTimeProfile_of_le_one zero_le_one ht zero_lt_one hr, ENNReal.toReal_zero,
        Real.rpow_zero, mul_one, mul_min_of_nonneg _ _ (Real.exp_pos _).le]
      exact ⟨min_le_min (mul_le_of_le_one_left (Real.rpow_nonneg ht.le _) hexp) (by rw [mul_comm]),
        min_le_min le_rfl (mul_le_of_le_one_right (by positivity) hexp)⟩
    · rw [stableLikeGlobalProfile_of_gt 0 d α a b (not_le.mp ht1) r,
        stableLikeLargeTimeProfile_zero_of_pos ht zero_lt_one hr]
      exact ⟨mul_le_of_le_one_left (le_min (Real.rpow_nonneg ht.le _) (by positivity)) hexp, le_rfl⟩
  have hlo := (integral_const_mul (Real.exp (-b)) _).symm.trans_le
    (setIntegral_mono_on measurableSet_Ioi (hint_p.const_mul _) hint_g fun t ht ↦ (hpw t ht).1)
  have hhi := setIntegral_mono_on measurableSet_Ioi hint_g hint_p fun t ht ↦ (hpw t ht).2
  rw [setIntegral_pureStableKernel hα₀ hd hr] at hlo hhi
  exact ⟨by simpa [K, mul_assoc] using hlo, by simpa [K] using hhi⟩
private lemma green_profile_bounds_ne_zero_lt_one (hβ0 : β ≠ 0) (hα₀ : 0 < α) (hα₂ : α < 2)
    (ha : 0 < a) (hb : 0 < b) (hd : 2 < (d : ℝ)) (hr : 0 < r) (hr1 : r < 1) :
    (Real.exp (-b) / 2) * r ^ (α - (d : ℝ)) ≤
        (∫ t in Ioi 0, stableLikeGlobalProfile β d α a b 1 t r) ∧
      (∫ t in Ioi 0, stableLikeGlobalProfile β d α a b 1 t r) ≤
        (1 / 2 + α / ((d : ℝ) - α) + 2 / ((d : ℝ) - 2)) * r ^ (α - (d : ℝ)) := by
  have hαd : α < (d : ℝ) := hα₂.trans hd
  have hint_g := integrableOn_Ioi_stableLikeGlobalProfile β (d := d) hα₀ ha hb
    (by simpa [hβ0] using hd) hr
  constructor
  · rw [show (Real.exp (-b) / 2) * r ^ (α - (d : ℝ)) =
        ∫ t in Ioc 0 (r ^ α), Real.exp (-b) * (t ^ (1 : ℝ) * r ^ (-(d : ℝ) - α)) by
      rw [integral_const_mul, setIntegral_Ioc_rpow_alpha hr]; ring]
    refine setIntegral_mono_on_subset measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self
      ((((continuousOn_id.rpow_const fun _ _ ↦ Or.inr zero_le_one).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self).mul_const _ |>.const_mul _)
      hint_g (fun _ _ ↦ stableLikeGlobalProfile_nonneg ..) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [Real.rpow_one, stableLikeGlobalProfile_of_le β d α a b
      (ht.2.trans (Real.rpow_le_one hr.le hr1.le hα₀.le)) r]
    have hmin := (mul_rpow_le_rpow_neg_div_iff (d := d) hα₀ ht0 hr).mpr ht.2
    have hexp : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
    by_cases hβ1 : β ≤ 1
    · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 zero_lt_one hr]
      have hrb : r ^ β.toReal ≤ 1 := Real.rpow_le_one hr.le hr1.le ENNReal.toReal_nonneg
      exact le_min ((mul_le_of_le_one_left (by positivity) hexp).trans hmin)
        (mul_comm (Real.exp (-b)) _ ▸
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (not_le.mp hβ1) ht0 zero_lt_one hr hr1,
        min_eq_right hmin]; exact mul_le_of_le_one_left (by positivity) hexp
  · rw [setIntegral_Ioi_globalProfile_split hint_g]
    have hsm : ∫ t in Ioc 0 1, stableLikeSmallTimeProfile β d α a b 1 t r ≤
        (1 / 2 + α / ((d : ℝ) - α)) * r ^ (α - (d : ℝ)) := by
      rw [← setIntegral_pureStableKernel hα₀ hαd hr]
      refine setIntegral_mono_on_subset measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self
        (integrableOn_small_Ioc hint_g) (integrableOn_pureStableKernel hα₀ hαd hr)
        (fun t (ht : 0 < t) ↦ le_min (Real.rpow_nonneg ht.le _) (by positivity)) fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1; by_cases hβ1 : β ≤ 1
      · rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht0 zero_lt_one hr]
        exact min_le_min le_rfl (mul_le_of_le_one_right (by positivity)
          (exp_neg_mul_le_one hb.le (Real.rpow_nonneg hr.le _)))
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (not_le.mp hβ1) ht0 zero_lt_one hr hr1]
    have hlg : ∫ t in Ioi 1, stableLikeLargeTimeProfile β d α a 1 t r ≤
        (2 / ((d : ℝ) - 2)) * r ^ (α - (d : ℝ)) :=
      ((setIntegral_mono_on measurableSet_Ioi (integrableOn_large_Ioi hint_g)
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) fun t ht ↦
          stableLikeLargeTimeProfile_le_rpow_of_ne_zero hβ0 d ha (zero_lt_one.trans ht) hr).trans_eq
        (by rw [setIntegral_Ioi_rpow_neg_half hd zero_lt_one, Real.one_rpow, mul_one])).trans
        (le_mul_of_one_le_right (div_nonneg (by norm_num) (by linarith))
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1.le (by linarith)))
    linarith
end GreenHelpers

/-- Sharp two-sided Green-function integral comparability on $(0, \infty)$ in the transient
dimension regime $d > \alpha\,\mathbf{1}_{\beta = 0} + 2\,\mathbf{1}_{\beta \ne 0}$. -/
theorem exists_green_profile_bounds (β : ℝ≥0∞) {d : ℕ} {α a b : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (ha : 0 < a) (hb : 0 < b)
    (hd : (if β = 0 then α else 2) < (d : ℝ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ r > 0,
      c₁ * (r ^ (α - (d : ℝ)) + (if β = 0 then 0 else r ^ (2 - (d : ℝ)))) ≤
        (∫ t in Ioi 0, stableLikeGlobalProfile β d α a b 1 t r) ∧
      (∫ t in Ioi 0, stableLikeGlobalProfile β d α a b 1 t r) ≤
        c₂ * (r ^ (α - (d : ℝ)) + (if β = 0 then 0 else r ^ (2 - (d : ℝ)))) := by
  by_cases hβ0 : β = 0
  · subst hβ0; simp only [↓reduceIte, add_zero] at hd ⊢
    let K := 1 / 2 + α / ((d : ℝ) - α); have hK : 0 < K := by dsimp [K]; positivity
    exact ⟨Real.exp (-b) * K, K, mul_pos (Real.exp_pos _) hK, hK,
      fun r hr ↦ green_profile_bounds_zero hα₀ ha hb hd hr⟩
  · simp only [hβ0, ↓reduceIte] at hd ⊢
    let θ := if β ≤ 1 then β.toReal else 1; let k := Nat.ceil ((d : ℝ) / θ)
    let c₁ := min (Real.exp (-b) / 4) (Real.exp (-a) / ((d : ℝ) - 2))
    let C_sm := max (Real.exp 1 ^ ((d : ℝ) - 2)) ((d.factorial : ℝ) / a ^ d)
    let C_lg := 2 / ((d : ℝ) - 2) + (k.factorial : ℝ) / a ^ k + (d.factorial : ℝ) / a ^ d
    let c₂ := max (1 / 2 + α / ((d : ℝ) - α) + 2 / ((d : ℝ) - 2)) (C_sm + C_lg)
    have hc₁ : 0 < c₁ := lt_min (by positivity) (div_pos (Real.exp_pos _) (by linarith))
    have hc₂ : 0 < c₂ := lt_of_lt_of_le (add_pos (add_pos (by norm_num)
      (div_pos hα₀ (by linarith))) (div_pos (by norm_num) (by linarith))) (le_max_left _ _)
    refine ⟨c₁, c₂, hc₁, hc₂, fun r hr ↦ ?_⟩
    by_cases hr1 : r < 1
    · obtain ⟨hlo, hhi⟩ := green_profile_bounds_ne_zero_lt_one hβ0 hα₀ hα₂ ha hb hd hr hr1
      have hsum : r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ)) ≤ 2 * r ^ (α - (d : ℝ)) := by
        linarith [Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith : α - (d : ℝ) ≤ 2 - d)]
      exact ⟨((mul_le_mul (min_le_left _ _) hsum (by positivity) (by positivity)).trans_eq
          (by ring)).trans hlo, hhi.trans (mul_le_mul (le_max_left _ _)
          (le_add_of_nonneg_right (by positivity)) (by positivity) hc₂.le)⟩
    · push Not at hr1; have hr2 : 1 ≤ r ^ (2 : ℕ) := one_le_pow₀ hr1
      have hint_g := integrableOn_Ioi_stableLikeGlobalProfile β (d := d) hα₀ ha hb
        (by simpa [hβ0] using hd) hr
      have hsum : r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ)) ≤ 2 * r ^ (2 - (d : ℝ)) := by
        linarith [Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : α - (d : ℝ) ≤ 2 - d)]
      constructor
      · refine ((mul_le_mul (min_le_right _ _) hsum (by positivity)
            (div_nonneg (Real.exp_pos _).le (by linarith))).trans_eq
          (show Real.exp (-a) / ((d : ℝ) - 2) * (2 * r ^ (2 - (d : ℝ))) =
              ∫ t in Ioi (r ^ (2 : ℕ)), Real.exp (-a) * t ^ (-(d : ℝ) / 2) by
            rw [integral_const_mul, setIntegral_Ioi_rpow_neg_half_sq hd hr]; ring)).trans ?_
        refine setIntegral_mono_on_subset measurableSet_Ioi measurableSet_Ioi
          (Ioi_subset_Ioi (by positivity))
          ((integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)).const_mul _) hint_g
          (fun _ _ ↦ stableLikeGlobalProfile_nonneg ..) fun t ht ↦ ?_
        have ht1 : 1 < t := lt_of_le_of_lt hr2 ht; have ht0 : 0 < t := zero_lt_one.trans ht1
        obtain ⟨X, _, _, heq⟩ := exists_largeTimeProfile_eq_mul_exp hβ0 d α 1 t r ht0 zero_lt_one hr
        rw [stableLikeGlobalProfile_of_gt β d α a b ht1 r, heq, mul_comm (Real.exp (-a))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith [(min_le_right X (r ^ (2 : ℕ) / t)).trans ((div_le_one ht0).mpr ht.le)]))
          (Real.rpow_nonneg ht0.le _)
      · rw [setIntegral_Ioi_globalProfile_split hint_g]
        have hsm : ∫ t in Ioc 0 1, stableLikeSmallTimeProfile β d α a b 1 t r ≤
            C_sm * r ^ (2 - (d : ℝ)) :=
          (setIntegral_mono_on measurableSet_Ioc (integrableOn_small_Ioc hint_g)
            (integrableOn_const (by simp)) fun t ht ↦
              smallTimeProfile_le_of_ge_one hα₀ hd ha hb ht hr1).trans_eq
            (by rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.ofReal_one, ENNReal.toReal_one, one_smul])
        have hlg := setIntegral_Ioi_large_le_of_ge_one (α := α) hβ0 hα₀ hd ha hr1
        have htot : (C_sm + C_lg) * r ^ (2 - (d : ℝ)) ≤
            c₂ * (r ^ (α - (d : ℝ)) + r ^ (2 - (d : ℝ))) :=
          mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (by positivity))
            (by positivity) hc₂.le
        dsimp only [C_sm, C_lg, θ, k] at htot hsm; linarith

end GreenProfileBounds

end ProbabilityTheory
