module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Extremal Length, Kerckhoff Distance, Short-Curve Weights, and Minsky Dual Estimators

Reusable Teichmüller-geometric infrastructure: the modified logarithm $\log_+$, multiplicative and
additive coarse comparisons, the Kerckhoff extremal-length distance and distortion bounds, Maskit's
hyperbolic–extremal length comparison, Gauss–Bonnet hyperbolic area, the Gardiner–Masur crossing
bound, short-curve weights $G(X) = 1 + \prod_{\alpha \in S} \mathrm{Ext}_X(\alpha)^{-1/2}$,
Minsky's dual curve estimator $e^{-1} + e t^2$, and exact flat rectangular torus witnesses.

## Main declarations

- **Modified logarithm**: `Dynamics.modLog`, `Dynamics.one_le_modLog`, `Dynamics.modLog_pos`,
  `Dynamics.modLog_eq_one_of_le_exp`, `Dynamics.modLog_eq_log_of_exp_le`, `Dynamics.modLog_mono`,
  `Dynamics.log_le_modLog`, `Dynamics.modLog_mul_le`, `Dynamics.modLog_div_le`,
  `Dynamics.abs_modLog_sub_modLog_le_of_mul`, `Dynamics.abs_modLog_sub_modLog_le_modLog_of_mul`.
- **Coarse comparisons**: `Dynamics.IsCoarseLeMul`, `Dynamics.IsCoarseAsympMul`,
  `Dynamics.IsCoarseLeAdd`, `Dynamics.IsCoarseAsympAdd`, algebra stability, and log-coarsening
  (`Dynamics.IsCoarseLeMul.modLog_comp`, `Dynamics.IsCoarseAsympMul.modLog_comp`).
- **Kerckhoff distance**: `Dynamics.kerckhoffRatio`, `Dynamics.kerckhoffDist`,
  `Dynamics.kerckhoffDirectedDist`, `Dynamics.kerckhoffDist_nonneg`, `Dynamics.kerckhoffDist_self`,
  `Dynamics.kerckhoffDist_symm`, `Dynamics.kerckhoffDist_triangle`,
  `Dynamics.ext_le_exp_two_mul_kerckhoffDist`, `Dynamics.exp_neg_two_mul_kerckhoffDist_le_ext`,
  `Dynamics.kerckhoffDist_eq_max_directed`,
  `Dynamics.kerckhoffDirectedDist_eq_kerckhoffDist_of_symm`.
- **Maskit & Gardiner–Masur**: `Dynamics.IsMaskitComparable`, `Dynamics.hyperbolicArea`,
  `Dynamics.IsMaskitComparable.isCoarseAsympMul_on_short`,
  `Dynamics.IsMaskitComparable.sq_div_hyperbolicArea_le_ext`, `Dynamics.sq_div_ext_le_of_crossing`,
  `Dynamics.inv_le_ext_of_crossing`, `Dynamics.not_both_ext_lt_one_of_crossing`.
- **Short-curve weights**: `Dynamics.shortCurveProd`, `Dynamics.shortCurveWeight`,
  `Dynamics.shortCurveProd_mono_subset`, `Dynamics.shortCurveWeight_mono_subset`,
  `Dynamics.shortCurveProd_le_exp_mul_kerckhoffDist`,
  `Dynamics.shortCurveWeight_le_exp_mul_kerckhoffDist`.
- **Minsky estimator**: `Dynamics.minskyDualExt`, `Dynamics.minskyDualExt_min_eq_inv`,
  `Dynamics.minskyDualExt_bounds_max`, `Dynamics.isCoarseAsympMul_minskyDualExt`,
  `Dynamics.exists_int_minskyDualExt_sub_le`.
- **Witnesses**: `Dynamics.rectTorusExt`, `Dynamics.kerckhoffDist_rectTorusExt`,
  `Dynamics.kerckhoffDist_rectTorusExt_pos_witness`,
  `Dynamics.shortCurveWeight_rectTorusExt_singleton_witness`,
  `Dynamics.shortCurveWeight_rectTorusExt_univ`, `Dynamics.minskyDualExt_sharp_witness`.
-/

@[expose] public section

namespace Dynamics

private lemma exp_neg_mul_le_of_swap {a b d : ℝ} (h : b ≤ Real.exp d * a) :
    Real.exp (-d) * b ≤ a := by
  rw [Real.exp_neg, ← div_eq_inv_mul]; exact (div_le_iff₀ (Real.exp_pos d)).mpr (by linarith)

section ModLog
/-- Modified logarithm $\max(\log(\max(t, 0)), 1)$, clamping negatives and bounded below by $1$. -/
noncomputable def modLog (t : ℝ) : ℝ := max (Real.log (max t 0)) 1

theorem modLog_def (t : ℝ) : modLog t = max (Real.log (max t 0)) 1 := rfl

/-- `Dynamics.modLog` is bounded below by $1$. -/
theorem one_le_modLog (t : ℝ) : 1 ≤ modLog t := le_max_right _ _

/-- `Dynamics.modLog` is strictly positive everywhere. -/
theorem modLog_pos (t : ℝ) : 0 < modLog t := lt_of_lt_of_le zero_lt_one (one_le_modLog t)

/-- If $t \le e$, then $\log_+(t) = 1$. -/
theorem modLog_eq_one_of_le_exp {t : ℝ} (ht : t ≤ Real.exp 1) : modLog t = 1 := by
  rw [modLog_def, max_eq_right_iff]; by_cases h0 : t ≤ 0
  · rw [max_eq_right h0, Real.log_zero]; exact zero_le_one
  · push Not at h0; rw [max_eq_left h0.le]; exact (Real.log_le_log h0 ht).trans_eq (Real.log_exp 1)

/-- At any nonpositive real number, `Dynamics.modLog` equals $1$. -/
theorem modLog_eq_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : modLog t = 1 :=
  modLog_eq_one_of_le_exp (ht.trans (Real.exp_pos 1).le)

@[simp] theorem modLog_zero : modLog 0 = 1 := modLog_eq_one_of_nonpos le_rfl

@[simp] theorem modLog_one : modLog 1 = 1 := modLog_eq_one_of_le_exp (Real.one_le_exp zero_le_one)

/-- If $e \le t$, then $\log_+(t) = \log t$. -/
theorem modLog_eq_log_of_exp_le {t : ℝ} (ht : Real.exp 1 ≤ t) : modLog t = Real.log t := by
  rw [modLog_def, max_eq_left (lt_of_lt_of_le (Real.exp_pos 1) ht).le, max_eq_left_iff]
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) ht)

/-- `Dynamics.modLog` is monotone on $\mathbb{R}$. -/
theorem modLog_mono : Monotone modLog := by
  intro a b hab; by_cases ha : a ≤ 0
  · rw [modLog_eq_one_of_nonpos ha]; exact one_le_modLog b
  · push Not at ha; rw [modLog_def, modLog_def, max_eq_left ha.le, max_eq_left (ha.le.trans hab)]
    exact max_le_max_right 1 (Real.log_le_log ha hab)

/-- For $t > 0$, $\log t \le \log_+(t)$. -/
theorem log_le_modLog {t : ℝ} (ht : 0 < t) : Real.log t ≤ modLog t := by
  rw [modLog_def, max_eq_left ht.le]; exact le_max_left _ _

/-- Subadditivity of `Dynamics.modLog` under multiplication of nonnegative reals. -/
theorem modLog_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    modLog (a * b) ≤ modLog a + modLog b := by
  rcases ha.eq_or_lt with rfl | ha'; · rw [zero_mul, modLog_zero]; linarith [one_le_modLog b]
  rcases hb.eq_or_lt with rfl | hb'; · rw [mul_zero, modLog_zero]; linarith [one_le_modLog a]
  rw [modLog_def, max_eq_left (mul_pos ha' hb').le]
  refine max_le ?_ (by linarith [one_le_modLog a, one_le_modLog b])
  rw [Real.log_mul ha'.ne' hb'.ne']; exact add_le_add (log_le_modLog ha') (log_le_modLog hb')

/-- Sharp multiplicative shift bound for `Dynamics.modLog` using $\log(\max(c, 1))$. -/
theorem modLog_mul_le_add_log_max {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    modLog (c * a) ≤ modLog a + Real.log (max c 1) := by
  have hlog : 0 ≤ Real.log (max c 1) := Real.log_nonneg (le_max_right c 1)
  rcases ha.eq_or_lt with rfl | ha'; · rw [mul_zero, modLog_zero]; linarith
  rw [modLog_def, max_eq_left (mul_pos hc ha').le]
  refine max_le ?_ (by linarith [one_le_modLog a])
  rw [Real.log_mul hc.ne' ha'.ne', add_comm]
  exact add_le_add (log_le_modLog ha') (Real.log_le_log hc (le_max_left c 1))

/-- Quotient bound for `Dynamics.modLog` in terms of $|\log b|$. -/
theorem modLog_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    modLog (a / b) ≤ modLog a + |Real.log b| := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_div, modLog_zero]; linarith [abs_nonneg (Real.log b)]
  rw [modLog_def, max_eq_left (div_pos ha' hb).le]
  refine max_le ?_ (by linarith [one_le_modLog a, abs_nonneg (Real.log b)])
  rw [Real.log_div ha'.ne' hb.ne', sub_eq_add_neg]
  exact add_le_add (log_le_modLog ha') (neg_le_abs _)

/-- Quotient bound for `Dynamics.modLog` in terms of `modLog b⁻¹`. -/
theorem modLog_div_le_add_inv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    modLog (a / b) ≤ modLog a + modLog b⁻¹ := by
  rw [div_eq_mul_inv]; exact modLog_mul_le ha (inv_pos.mpr hb).le

private lemma log_max_one_le_abs_log (c : ℝ) : Real.log (max c 1) ≤ |Real.log c| := by
  by_cases h1 : 1 ≤ c
  · rw [max_eq_left h1]; exact le_abs_self _
  · push Not at h1; rw [max_eq_right h1.le, Real.log_one]; exact abs_nonneg _

private lemma log_max_one_le_modLog {c : ℝ} (hc : 0 < c) : Real.log (max c 1) ≤ modLog c := by
  by_cases h1 : 1 ≤ c
  · rw [max_eq_left h1]; exact log_le_modLog hc
  · push Not at h1; rw [max_eq_right h1.le, Real.log_one]; exact (modLog_pos c).le

/-- Two-sided multiplicative comparability bounds $|\log_+ a - \log_+ b| \le \log(\max(c, 1))$. -/
theorem abs_modLog_sub_modLog_le_of_mul {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a / c ≤ b) (hhi : b ≤ c * a) : |modLog a - modLog b| ≤ Real.log (max c 1) := by
  have hab : a ≤ c * b := by simpa [mul_comm] using (div_le_iff₀ hc).mp hlo
  rw [abs_sub_le_iff]
  exact ⟨by linarith [modLog_mono hab, modLog_mul_le_add_log_max hb hc],
    by linarith [modLog_mono hhi, modLog_mul_le_add_log_max ha hc]⟩

/-- Corollary of `abs_modLog_sub_modLog_le_of_mul` with additive constant $|\log c|$. -/
theorem abs_modLog_sub_modLog_le_abs_log_of_mul {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlo : a / c ≤ b) (hhi : b ≤ c * a) : |modLog a - modLog b| ≤ |Real.log c| :=
  (abs_modLog_sub_modLog_le_of_mul hc ha hb hlo hhi).trans (log_max_one_le_abs_log c)

/-- Corollary of `abs_modLog_sub_modLog_le_of_mul` with additive constant `modLog c`. -/
theorem abs_modLog_sub_modLog_le_modLog_of_mul {a b c : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hlo : a / c ≤ b) (hhi : b ≤ c * a) : |modLog a - modLog b| ≤ modLog c :=
  (abs_modLog_sub_modLog_le_of_mul hc ha hb hlo hhi).trans (log_max_one_le_modLog hc)
end ModLog

section CoarseComparison
variable {ι : Type*} {c c₁ c₂ a : ℝ} {f g h f₁ f₂ g₁ g₂ : ι → ℝ}
/-- Non-strict multiplicative coarse inequality: $c > 0$ and $f(x) \le c g(x)$ for all $x$. -/
def IsCoarseLeMul (c : ℝ) (f g : ι → ℝ) : Prop := 0 < c ∧ ∀ x, f x ≤ c * g x

theorem isCoarseLeMul_def : IsCoarseLeMul c f g = (0 < c ∧ ∀ x, f x ≤ c * g x) := rfl

@[simp, grind =] theorem isCoarseLeMul_iff :
    IsCoarseLeMul c f g ↔ 0 < c ∧ ∀ x, f x ≤ c * g x := Iff.rfl

/-- Two-sided multiplicative coarse equivalence: $c > 0$ and $c^{-1} g(x) \le f(x) \le c g(x)$. -/
def IsCoarseAsympMul (c : ℝ) (f g : ι → ℝ) : Prop :=
  0 < c ∧ ∀ x, (1 / c) * g x ≤ f x ∧ f x ≤ c * g x

theorem isCoarseAsympMul_def :
    IsCoarseAsympMul c f g = (0 < c ∧ ∀ x, (1 / c) * g x ≤ f x ∧ f x ≤ c * g x) := rfl

@[simp, grind =] theorem isCoarseAsympMul_iff :
    IsCoarseAsympMul c f g ↔ 0 < c ∧ ∀ x, (1 / c) * g x ≤ f x ∧ f x ≤ c * g x := Iff.rfl

/-- Additive coarse inequality: $c \ge 0$ and $f(x) \le g(x) + c$ for all $x$. -/
def IsCoarseLeAdd (c : ℝ) (f g : ι → ℝ) : Prop := 0 ≤ c ∧ ∀ x, f x ≤ g x + c

theorem isCoarseLeAdd_def : IsCoarseLeAdd c f g = (0 ≤ c ∧ ∀ x, f x ≤ g x + c) := rfl

@[simp, grind =] theorem isCoarseLeAdd_iff :
    IsCoarseLeAdd c f g ↔ 0 ≤ c ∧ ∀ x, f x ≤ g x + c := Iff.rfl

/-- Two-sided additive coarse equivalence: $c \ge 0$ and $|f(x) - g(x)| \le c$ for all $x$. -/
def IsCoarseAsympAdd (c : ℝ) (f g : ι → ℝ) : Prop := 0 ≤ c ∧ ∀ x, |f x - g x| ≤ c

theorem isCoarseAsympAdd_def : IsCoarseAsympAdd c f g = (0 ≤ c ∧ ∀ x, |f x - g x| ≤ c) := rfl

@[simp, grind =] theorem isCoarseAsympAdd_iff :
    IsCoarseAsympAdd c f g ↔ 0 ≤ c ∧ ∀ x, |f x - g x| ≤ c := Iff.rfl

/-- Reflexivity of `Dynamics.IsCoarseLeMul` with constant $1$. -/
theorem isCoarseLeMul_refl (f : ι → ℝ) : IsCoarseLeMul 1 f f := ⟨zero_lt_one, fun x ↦ by simp⟩

/-- Transitivity of `Dynamics.IsCoarseLeMul`, multiplying constants. -/
theorem IsCoarseLeMul.trans (h₁ : IsCoarseLeMul c₁ f g) (h₂ : IsCoarseLeMul c₂ g h) :
    IsCoarseLeMul (c₁ * c₂) f h :=
  ⟨mul_pos h₁.1 h₂.1, fun x ↦ (h₁.2 x).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂.2 x) h₁.1.le⟩

/-- Monotonicity of `Dynamics.IsCoarseLeMul` in the constant for nonnegative right-hand side. -/
theorem IsCoarseLeMul.mono_const (h : IsCoarseLeMul c₁ f g) (hg : ∀ x, 0 ≤ g x)
    (hc : c₁ ≤ c₂) : IsCoarseLeMul c₂ f g :=
  ⟨lt_of_lt_of_le h.1 hc, fun x ↦ (h.2 x).trans (mul_le_mul_of_nonneg_right hc (hg x))⟩

/-- Scaling invariance of `Dynamics.IsCoarseLeMul` by a nonnegative constant. -/
theorem IsCoarseLeMul.const_mul (h : IsCoarseLeMul c f g) (ha : 0 ≤ a) :
    IsCoarseLeMul c (fun x ↦ a * f x) (fun x ↦ a * g x) :=
  ⟨h.1, fun x ↦ (mul_le_mul_of_nonneg_left (h.2 x) ha).trans_eq (by ring)⟩

/-- Stability of `Dynamics.IsCoarseLeMul` under addition for nonnegative right-hand sides. -/
theorem IsCoarseLeMul.add (h₁ : IsCoarseLeMul c₁ f₁ g₁) (h₂ : IsCoarseLeMul c₂ f₂ g₂)
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    IsCoarseLeMul (max c₁ c₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) :=
  ⟨lt_of_lt_of_le h₁.1 (le_max_left _ _), fun x ↦ by
    linarith [(h₁.mono_const hg₁ (le_max_left c₁ c₂)).2 x,
      (h₂.mono_const hg₂ (le_max_right c₁ c₂)).2 x]⟩

/-- Stability of `Dynamics.IsCoarseLeMul` under multiplication for nonnegative functions. -/
theorem IsCoarseLeMul.mul (h₁ : IsCoarseLeMul c₁ f₁ g₁) (h₂ : IsCoarseLeMul c₂ f₂ g₂)
    (hf₂ : ∀ x, 0 ≤ f₂ x) (hg₁ : ∀ x, 0 ≤ g₁ x) :
    IsCoarseLeMul (c₁ * c₂) (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) :=
  ⟨mul_pos h₁.1 h₂.1, fun x ↦
    (mul_le_mul (h₁.2 x) (h₂.2 x) (hf₂ x) (mul_nonneg h₁.1.le (hg₁ x))).trans_eq (by ring)⟩

/-- Two-sided multiplicative comparison is equivalent to both one-sided comparisons. -/
theorem isCoarseAsympMul_iff_and_leMul :
    IsCoarseAsympMul c f g ↔ IsCoarseLeMul c f g ∧ IsCoarseLeMul c g f :=
  ⟨fun ⟨hc, h⟩ ↦ ⟨⟨hc, fun x ↦ (h x).2⟩, ⟨hc, fun x ↦ by
      have hlo : g x / c ≤ f x := by simpa [one_div, div_eq_inv_mul] using (h x).1
      linarith [(div_le_iff₀ hc).mp hlo]⟩⟩,
    fun ⟨⟨hc, hfg⟩, ⟨_, hgf⟩⟩ ↦ ⟨hc, fun x ↦ ⟨by
      simpa [one_div, div_eq_inv_mul] using (div_le_iff₀ hc).mpr (by linarith [hgf x]), hfg x⟩⟩⟩

/-- Reflexivity of `Dynamics.IsCoarseAsympMul` with constant $1$. -/
theorem isCoarseAsympMul_refl (f : ι → ℝ) : IsCoarseAsympMul 1 f f :=
  isCoarseAsympMul_iff_and_leMul.mpr ⟨isCoarseLeMul_refl f, isCoarseLeMul_refl f⟩

/-- Symmetry of `Dynamics.IsCoarseAsympMul`. -/
theorem IsCoarseAsympMul.symm (h : IsCoarseAsympMul c f g) : IsCoarseAsympMul c g f :=
  isCoarseAsympMul_iff_and_leMul.mpr (isCoarseAsympMul_iff_and_leMul.mp h).symm

/-- Transitivity of `Dynamics.IsCoarseAsympMul`, multiplying constants. -/
theorem IsCoarseAsympMul.trans (h₁ : IsCoarseAsympMul c₁ f g) (h₂ : IsCoarseAsympMul c₂ g h) :
    IsCoarseAsympMul (c₁ * c₂) f h := by
  rw [isCoarseAsympMul_iff_and_leMul] at h₁ h₂ ⊢
  exact ⟨h₁.1.trans h₂.1, mul_comm c₂ c₁ ▸ h₂.2.trans h₁.2⟩

/-- Scaling invariance of `Dynamics.IsCoarseAsympMul` by a nonnegative constant. -/
theorem IsCoarseAsympMul.const_mul (h : IsCoarseAsympMul c f g) (ha : 0 ≤ a) :
    IsCoarseAsympMul c (fun x ↦ a * f x) (fun x ↦ a * g x) := by
  rw [isCoarseAsympMul_iff_and_leMul] at h ⊢; exact ⟨h.1.const_mul ha, h.2.const_mul ha⟩

/-- Stability of `Dynamics.IsCoarseAsympMul` under addition for nonnegative functions. -/
theorem IsCoarseAsympMul.add (h₁ : IsCoarseAsympMul c₁ f₁ g₁) (h₂ : IsCoarseAsympMul c₂ f₂ g₂)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    IsCoarseAsympMul (max c₁ c₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rw [isCoarseAsympMul_iff_and_leMul] at h₁ h₂ ⊢
  exact ⟨h₁.1.add h₂.1 hg₁ hg₂, h₁.2.add h₂.2 hf₁ hf₂⟩

/-- Stability of `Dynamics.IsCoarseAsympMul` under multiplication for nonnegative functions. -/
theorem IsCoarseAsympMul.mul (h₁ : IsCoarseAsympMul c₁ f₁ g₁) (h₂ : IsCoarseAsympMul c₂ f₂ g₂)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x) (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x) :
    IsCoarseAsympMul (c₁ * c₂) (fun x ↦ f₁ x * f₂ x) (fun x ↦ g₁ x * g₂ x) := by
  rw [isCoarseAsympMul_iff_and_leMul] at h₁ h₂ ⊢
  exact ⟨h₁.1.mul h₂.1 hf₂ hg₁, h₁.2.mul h₂.2 hg₂ hf₁⟩

/-- Reflexivity of `Dynamics.IsCoarseLeAdd` with constant $0$. -/
theorem isCoarseLeAdd_refl (f : ι → ℝ) : IsCoarseLeAdd 0 f f := ⟨le_rfl, fun x ↦ by simp⟩

/-- Transitivity of `Dynamics.IsCoarseLeAdd`, adding constants. -/
theorem IsCoarseLeAdd.trans (h₁ : IsCoarseLeAdd c₁ f g) (h₂ : IsCoarseLeAdd c₂ g h) :
    IsCoarseLeAdd (c₁ + c₂) f h := ⟨add_nonneg h₁.1 h₂.1, fun x ↦ by linarith [h₁.2 x, h₂.2 x]⟩

/-- Monotonicity of `Dynamics.IsCoarseLeAdd` in the additive constant. -/
theorem IsCoarseLeAdd.mono_const (h : IsCoarseLeAdd c₁ f g) (hc : c₁ ≤ c₂) :
    IsCoarseLeAdd c₂ f g := ⟨h.1.trans hc, fun x ↦ by linarith [h.2 x]⟩

/-- Scaling stability of `Dynamics.IsCoarseLeAdd` by a nonnegative constant. -/
theorem IsCoarseLeAdd.const_mul (h : IsCoarseLeAdd c f g) (ha : 0 ≤ a) :
    IsCoarseLeAdd (a * c) (fun x ↦ a * f x) (fun x ↦ a * g x) :=
  ⟨mul_nonneg ha h.1, fun x ↦ (mul_le_mul_of_nonneg_left (h.2 x) ha).trans_eq (by ring)⟩

/-- Stability of `Dynamics.IsCoarseLeAdd` under addition. -/
theorem IsCoarseLeAdd.add (h₁ : IsCoarseLeAdd c₁ f₁ g₁) (h₂ : IsCoarseLeAdd c₂ f₂ g₂) :
    IsCoarseLeAdd (c₁ + c₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) :=
  ⟨add_nonneg h₁.1 h₂.1, fun x ↦ by linarith [h₁.2 x, h₂.2 x]⟩

/-- Two-sided additive comparison is equivalent to both one-sided additive comparisons. -/
theorem isCoarseAsympAdd_iff_and_leAdd :
    IsCoarseAsympAdd c f g ↔ IsCoarseLeAdd c f g ∧ IsCoarseLeAdd c g f :=
  ⟨fun ⟨hc, h⟩ ↦ ⟨⟨hc, fun x ↦ by linarith [(abs_sub_le_iff.mp (h x)).1]⟩,
      ⟨hc, fun x ↦ by linarith [(abs_sub_le_iff.mp (h x)).2]⟩⟩,
    fun ⟨⟨hc, hfg⟩, ⟨_, hgf⟩⟩ ↦
      ⟨hc, fun x ↦ abs_sub_le_iff.mpr ⟨by linarith [hfg x], by linarith [hgf x]⟩⟩⟩

/-- Reflexivity of `Dynamics.IsCoarseAsympAdd` with constant $0$. -/
theorem isCoarseAsympAdd_refl (f : ι → ℝ) : IsCoarseAsympAdd 0 f f := ⟨le_rfl, fun x ↦ by simp⟩

/-- Symmetry of `Dynamics.IsCoarseAsympAdd`. -/
theorem IsCoarseAsympAdd.symm (h : IsCoarseAsympAdd c f g) : IsCoarseAsympAdd c g f :=
  ⟨h.1, fun x ↦ by rw [abs_sub_comm]; exact h.2 x⟩

/-- Transitivity of `Dynamics.IsCoarseAsympAdd`, adding constants. -/
theorem IsCoarseAsympAdd.trans (h₁ : IsCoarseAsympAdd c₁ f g) (h₂ : IsCoarseAsympAdd c₂ g h) :
    IsCoarseAsympAdd (c₁ + c₂) f h :=
  ⟨add_nonneg h₁.1 h₂.1, fun x ↦ (abs_sub_le _ (g x) _).trans (add_le_add (h₁.2 x) (h₂.2 x))⟩

/-- Monotonicity of `Dynamics.IsCoarseAsympAdd` in the additive constant. -/
theorem IsCoarseAsympAdd.mono_const (h : IsCoarseAsympAdd c₁ f g) (hc : c₁ ≤ c₂) :
    IsCoarseAsympAdd c₂ f g := ⟨h.1.trans hc, fun x ↦ (h.2 x).trans hc⟩

/-- Scaling stability of `Dynamics.IsCoarseAsympAdd` by a nonnegative constant. -/
theorem IsCoarseAsympAdd.const_mul (h : IsCoarseAsympAdd c f g) (ha : 0 ≤ a) :
    IsCoarseAsympAdd (a * c) (fun x ↦ a * f x) (fun x ↦ a * g x) :=
  ⟨mul_nonneg ha h.1, fun x ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (h.2 x) ha⟩

/-- Stability of `Dynamics.IsCoarseAsympAdd` under addition. -/
theorem IsCoarseAsympAdd.add (h₁ : IsCoarseAsympAdd c₁ f₁ g₁) (h₂ : IsCoarseAsympAdd c₂ f₂ g₂) :
    IsCoarseAsympAdd (c₁ + c₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  rw [isCoarseAsympAdd_iff_and_leAdd] at h₁ h₂ ⊢; exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- One-sided log-coarsening under composition with `Dynamics.modLog`. -/
theorem IsCoarseLeMul.modLog_comp (h : IsCoarseLeMul c f g) (hg : ∀ x, 0 ≤ g x) :
    IsCoarseLeAdd (Real.log (max c 1)) (modLog ∘ f) (modLog ∘ g) :=
  ⟨Real.log_nonneg (le_max_right c 1), fun x ↦
    (modLog_mono (h.2 x)).trans (modLog_mul_le_add_log_max (hg x) h.1)⟩

/-- Two-sided log-coarsening under `Dynamics.modLog` with sharp constant $\log(\max(c, 1))$. -/
theorem IsCoarseAsympMul.modLog_comp (h : IsCoarseAsympMul c f g) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) : IsCoarseAsympAdd (Real.log (max c 1)) (modLog ∘ f) (modLog ∘ g) :=
  isCoarseAsympAdd_iff_and_leAdd.mpr
    ⟨(isCoarseAsympMul_iff_and_leMul.mp h).1.modLog_comp hg,
      (isCoarseAsympMul_iff_and_leMul.mp h).2.modLog_comp hf⟩

/-- Log-coarsening corollary with additive constant `modLog c`. -/
theorem IsCoarseAsympMul.modLog_comp_modLog (h : IsCoarseAsympMul c f g) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, 0 ≤ g x) : IsCoarseAsympAdd (modLog c) (modLog ∘ f) (modLog ∘ g) :=
  (h.modLog_comp hf hg).mono_const (log_max_one_le_modLog h.1)
end CoarseComparison

section KerckhoffDistance
variable {X C : Type*}
/-- Symmetric extremal-length ratio $\max(e_x/e_y, e_y/e_x)$ for a curve $\alpha$. -/
noncomputable def kerckhoffRatio (ext : X → C → ℝ) (x y : X) (α : C) : ℝ :=
  max (ext x α / ext y α) (ext y α / ext x α)

theorem kerckhoffRatio_def (ext : X → C → ℝ) (x y : X) (α : C) :
    kerckhoffRatio ext x y α = max (ext x α / ext y α) (ext y α / ext x α) := rfl

/-- Symmetrized Kerckhoff extremal-length distance. -/
noncomputable def kerckhoffDist (ext : X → C → ℝ) (x y : X) : ℝ :=
  (1 / 2) * Real.log (sSup (Set.range fun α ↦ kerckhoffRatio ext x y α))

theorem kerckhoffDist_def (ext : X → C → ℝ) (x y : X) : kerckhoffDist ext x y =
    (1 / 2) * Real.log (sSup (Set.range fun α ↦ kerckhoffRatio ext x y α)) := rfl

/-- Directed Kerckhoff extremal-length distance. -/
noncomputable def kerckhoffDirectedDist (ext : X → C → ℝ) (x y : X) : ℝ :=
  (1 / 2) * Real.log (sSup (Set.range fun α ↦ ext x α / ext y α))

theorem kerckhoffDirectedDist_def (ext : X → C → ℝ) (x y : X) : kerckhoffDirectedDist ext x y =
    (1 / 2) * Real.log (sSup (Set.range fun α ↦ ext x α / ext y α)) := rfl

/-- Symmetry of `Dynamics.kerckhoffRatio`. -/
theorem kerckhoffRatio_symm (ext : X → C → ℝ) (x y : X) (α : C) :
    kerckhoffRatio ext x y α = kerckhoffRatio ext y x α := max_comm _ _

/-- Symmetry of `Dynamics.kerckhoffDist`. -/
theorem kerckhoffDist_symm (ext : X → C → ℝ) (x y : X) :
    kerckhoffDist ext x y = kerckhoffDist ext y x := by
  simp only [kerckhoffDist_def, kerckhoffRatio_symm ext x y]

section Ratios
variable {ext : X → C → ℝ} {x y z : X} {α : C}
/-- On equal points with positive extremal length, `Dynamics.kerckhoffRatio` equals $1$. -/
theorem kerckhoffRatio_self (hx : 0 < ext x α) : kerckhoffRatio ext x x α = 1 := by
  simp [kerckhoffRatio_def, div_self hx.ne']

/-- For positive extremal lengths, `Dynamics.kerckhoffRatio` is at least $1$. -/
theorem one_le_kerckhoffRatio (hx : 0 < ext x α) (hy : 0 < ext y α) :
    1 ≤ kerckhoffRatio ext x y α := by
  rw [kerckhoffRatio_def]; rcases le_total (ext x α) (ext y α) with h | h
  · exact ((one_le_div hx).mpr h).trans (le_max_right _ _)
  · exact ((one_le_div hy).mpr h).trans (le_max_left _ _)

/-- For positive extremal lengths, `Dynamics.kerckhoffRatio` is strictly positive. -/
theorem kerckhoffRatio_pos (hx : 0 < ext x α) (hy : 0 < ext y α) :
    0 < kerckhoffRatio ext x y α := lt_of_lt_of_le zero_lt_one (one_le_kerckhoffRatio hx hy)

/-- Multiplicative triangle inequality for `Dynamics.kerckhoffRatio`. -/
theorem kerckhoffRatio_triangle (hx : 0 < ext x α) (hy : 0 < ext y α) (hz : 0 < ext z α) :
    kerckhoffRatio ext x z α ≤ kerckhoffRatio ext x y α * kerckhoffRatio ext y z α := by
  rw [kerckhoffRatio_def]; refine max_le ?_ ?_
  · rw [show ext x α / ext z α = (ext x α / ext y α) * (ext y α / ext z α) by field_simp [hy.ne']]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (div_pos hy hz).le
      ((div_pos hx hy).le.trans (le_max_left _ _))
  · rw [show ext z α / ext x α = (ext y α / ext x α) * (ext z α / ext y α) by field_simp [hy.ne']]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (div_pos hz hy).le
      ((div_pos hy hx).le.trans (le_max_right _ _))

/-- Boundedness of `kerckhoffRatio` is equivalent to boundedness of both directed ratios. -/
theorem bddAbove_kerckhoffRatio_iff :
    BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α) ↔
      BddAbove (Set.range fun α ↦ ext x α / ext y α) ∧
        BddAbove (Set.range fun α ↦ ext y α / ext x α) :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨⟨M, fun _ ⟨α, h⟩ ↦ h ▸ (le_max_left _ _).trans (hM ⟨α, rfl⟩)⟩,
      ⟨M, fun _ ⟨α, h⟩ ↦ h ▸ (le_max_right _ _).trans (hM ⟨α, rfl⟩)⟩⟩,
    fun ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ ↦
      ⟨max M₁ M₂, fun _ ⟨α, h⟩ ↦ h ▸ max_le_max (hM₁ ⟨α, rfl⟩) (hM₂ ⟨α, rfl⟩)⟩⟩

/-- Symmetry of `BddAbove` for `Dynamics.kerckhoffRatio`. -/
theorem bddAbove_kerckhoffRatio_symm (h : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    BddAbove (Set.range fun α ↦ kerckhoffRatio ext y x α) := by
  simpa only [kerckhoffRatio_symm ext x y] using h

/-- Transitivity of `BddAbove` for `Dynamics.kerckhoffRatio`. -/
theorem bddAbove_kerckhoffRatio_trans (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hz : ∀ α, 0 < ext z α) (hxy : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α))
    (hyz : BddAbove (Set.range fun α ↦ kerckhoffRatio ext y z α)) :
    BddAbove (Set.range fun α ↦ kerckhoffRatio ext x z α) := by
  rcases hxy with ⟨M₁, hM₁⟩; rcases hyz with ⟨M₂, hM₂⟩
  refine ⟨max M₁ 0 * max M₂ 0, fun _ ⟨α, h⟩ ↦ h ▸ ?_⟩
  exact (kerckhoffRatio_triangle (hx α) (hy α) (hz α)).trans
    (mul_le_mul ((hM₁ ⟨α, rfl⟩).trans (le_max_left _ _)) ((hM₂ ⟨α, rfl⟩).trans (le_max_left _ _))
      (kerckhoffRatio_pos (hy α) (hz α)).le (le_max_right _ _))
end Ratios

section NonemptyCurves
variable [Nonempty C] {ext : X → C → ℝ} {x y z : X}
/-- The supremum of `Dynamics.kerckhoffRatio` is at least $1$. -/
theorem one_le_sSup_kerckhoffRatio (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    1 ≤ sSup (Set.range fun α ↦ kerckhoffRatio ext x y α) := by
  obtain ⟨α₀⟩ := ‹Nonempty C›
  exact (one_le_kerckhoffRatio (hx α₀) (hy α₀)).trans (le_csSup hbdd ⟨α₀, rfl⟩)

/-- Nonnegativity of `Dynamics.kerckhoffDist`. -/
theorem kerckhoffDist_nonneg (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) : 0 ≤ kerckhoffDist ext x y :=
  mul_nonneg (by norm_num) (Real.log_nonneg (one_le_sSup_kerckhoffRatio hx hy hbdd))

/-- Zero self-distance for `Dynamics.kerckhoffDist`. -/
theorem kerckhoffDist_self (hx : ∀ α, 0 < ext x α) : kerckhoffDist ext x x = 0 := by
  have hrange : (Set.range fun α ↦ kerckhoffRatio ext x x α) = {1} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨α, h⟩ ↦ h ▸ kerckhoffRatio_self (hx α),
      fun h ↦ by obtain ⟨α₀⟩ := ‹Nonempty C›; exact ⟨α₀, h ▸ kerckhoffRatio_self (hx α₀)⟩⟩
  rw [kerckhoffDist_def, hrange, csSup_singleton, Real.log_one, mul_zero]

/-- Upper bound criterion for `Dynamics.kerckhoffDist` from a uniform ratio bound. -/
theorem kerckhoffDist_le_of_ratio_le {K : ℝ} (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hK : ∀ α, kerckhoffRatio ext x y α ≤ K) : kerckhoffDist ext x y ≤ (1 / 2) * Real.log K := by
  have hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α) := ⟨K, fun _ ⟨α, h⟩ ↦ h ▸ hK α⟩
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_sSup_kerckhoffRatio hx hy hbdd))
      (csSup_le (Set.range_nonempty _) fun _ ⟨α, h⟩ ↦ h ▸ hK α)) (by norm_num)

/-- Triangle inequality for `Dynamics.kerckhoffDist`. -/
theorem kerckhoffDist_triangle (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hz : ∀ α, 0 < ext z α) (hxy : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α))
    (hyz : BddAbove (Set.range fun α ↦ kerckhoffRatio ext y z α)) :
    kerckhoffDist ext x z ≤ kerckhoffDist ext x y + kerckhoffDist ext y z := by
  set Sxy := sSup (Set.range fun α ↦ kerckhoffRatio ext x y α)
  set Syz := sSup (Set.range fun α ↦ kerckhoffRatio ext y z α)
  have hSxy : 0 < Sxy := lt_of_lt_of_le zero_lt_one (one_le_sSup_kerckhoffRatio hx hy hxy)
  have hSyz : 0 < Syz := lt_of_lt_of_le zero_lt_one (one_le_sSup_kerckhoffRatio hy hz hyz)
  have hle := kerckhoffDist_le_of_ratio_le hx hz fun α ↦
    (kerckhoffRatio_triangle (hx α) (hy α) (hz α)).trans
      (mul_le_mul (le_csSup hxy ⟨α, rfl⟩) (le_csSup hyz ⟨α, rfl⟩)
        (kerckhoffRatio_pos (hy α) (hz α)).le hSxy.le)
  rw [Real.log_mul hSxy.ne' hSyz.ne'] at hle
  linarith [kerckhoffDist_def ext x y, kerckhoffDist_def ext y z]

/-- Upper distortion bound: $\mathrm{ext}(x,\alpha) \le e^{2 d_K(x,y)} \mathrm{ext}(y,\alpha)$. -/
theorem ext_le_exp_two_mul_kerckhoffDist (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) (α : C) :
    ext x α ≤ Real.exp (2 * kerckhoffDist ext x y) * ext y α := by
  set S := sSup (Set.range fun β ↦ kerckhoffRatio ext x y β)
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (one_le_sSup_kerckhoffRatio hx hy hbdd)
  rw [show Real.exp (2 * kerckhoffDist ext x y) = S by
    rw [show 2 * kerckhoffDist ext x y = Real.log S by rw [kerckhoffDist_def]; ring,
      Real.exp_log hS]]
  exact (div_le_iff₀ (hy α)).mp ((le_max_left _ _).trans (le_csSup hbdd ⟨α, rfl⟩))

/-- Lower distortion bound: $e^{-2 d_K(x,y)} \mathrm{ext}(y,\alpha) \le \mathrm{ext}(x,\alpha)$. -/
theorem exp_neg_two_mul_kerckhoffDist_le_ext (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) (α : C) :
    Real.exp (-(2 * kerckhoffDist ext x y)) * ext y α ≤ ext x α := by
  have h := ext_le_exp_two_mul_kerckhoffDist hy hx (bddAbove_kerckhoffRatio_symm hbdd) α
  rw [kerckhoffDist_symm ext y x] at h; exact exp_neg_mul_le_of_swap h

/-- Extremal lengths at `x` and `y` are coarse-equivalent with constant $e^{2 d_K(x,y)}$. -/
theorem isCoarseAsympMul_ext_of_kerckhoffDist (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    IsCoarseAsympMul (Real.exp (2 * kerckhoffDist ext x y)) (ext x) (ext y) :=
  isCoarseAsympMul_iff_and_leMul.mpr
    ⟨⟨Real.exp_pos _, ext_le_exp_two_mul_kerckhoffDist hx hy hbdd⟩,
      ⟨Real.exp_pos _, fun α ↦ by
        rw [kerckhoffDist_symm ext x y]
        exact ext_le_exp_two_mul_kerckhoffDist hy hx (bddAbove_kerckhoffRatio_symm hbdd) α⟩⟩

private lemma sSup_range_max {f g : C → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g)) :
    sSup (Set.range fun α ↦ max (f α) (g α)) = max (sSup (Set.range f)) (sSup (Set.range g)) := by
  have hfg : BddAbove (Set.range fun α ↦ max (f α) (g α)) := by
    rcases hf with ⟨M₁, hM₁⟩; rcases hg with ⟨M₂, hM₂⟩
    exact ⟨max M₁ M₂, fun _ ⟨α, h⟩ ↦ h ▸ max_le_max (hM₁ ⟨α, rfl⟩) (hM₂ ⟨α, rfl⟩)⟩
  exact le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨α, h⟩ ↦
      h ▸ max_le_max (le_csSup hf ⟨α, rfl⟩) (le_csSup hg ⟨α, rfl⟩))
    (max_le (csSup_le (Set.range_nonempty _) fun _ ⟨α, h⟩ ↦
        h ▸ (le_max_left _ _).trans (le_csSup hfg ⟨α, rfl⟩))
      (csSup_le (Set.range_nonempty _) fun _ ⟨α, h⟩ ↦
        h ▸ (le_max_right _ _).trans (le_csSup hfg ⟨α, rfl⟩)))

/-- The symmetrized Kerckhoff distance equals the maximum of the two directed distances. -/
theorem kerckhoffDist_eq_max_directed (hx : ∀ α, 0 < ext x α) (hy : ∀ α, 0 < ext y α)
    (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    kerckhoffDist ext x y =
      max (kerckhoffDirectedDist ext x y) (kerckhoffDirectedDist ext y x) := by
  obtain ⟨hf, hg⟩ := bddAbove_kerckhoffRatio_iff.mp hbdd; obtain ⟨α₀⟩ := ‹Nonempty C›
  set A := sSup (Set.range fun α ↦ ext x α / ext y α)
  set B := sSup (Set.range fun α ↦ ext y α / ext x α)
  have hA : 0 < A := lt_of_lt_of_le (div_pos (hx α₀) (hy α₀)) (le_csSup hf ⟨α₀, rfl⟩)
  have hB : 0 < B := lt_of_lt_of_le (div_pos (hy α₀) (hx α₀)) (le_csSup hg ⟨α₀, rfl⟩)
  have hsSup : sSup (Set.range fun α ↦ kerckhoffRatio ext x y α) = max A B := by
    simp only [kerckhoffRatio_def]; exact sSup_range_max hf hg
  have hlog : Real.log (max A B) = max (Real.log A) (Real.log B) := by
    rcases le_total A B with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_le_log hA h)]
    · rw [max_eq_left h, max_eq_left (Real.log_le_log hB h)]
  rw [kerckhoffDist_def, hsSup, hlog, kerckhoffDirectedDist_def, kerckhoffDirectedDist_def,
    mul_max_of_nonneg _ _ (by norm_num)]

/-- A symmetric directed Kerckhoff distance coincides with `Dynamics.kerckhoffDist`. -/
theorem kerckhoffDirectedDist_eq_kerckhoffDist_of_symm (hx : ∀ α, 0 < ext x α)
    (hy : ∀ α, 0 < ext y α) (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α))
    (hsymm : kerckhoffDirectedDist ext x y = kerckhoffDirectedDist ext y x) :
    kerckhoffDirectedDist ext x y = kerckhoffDist ext x y := by
  rw [kerckhoffDist_eq_max_directed hx hy hbdd, ← hsymm, max_self]
end NonemptyCurves
end KerckhoffDistance

section MaskitAndCrossing
variable {C : Type*} {hypLen ext : C → ℝ}
/-- Maskit bounds: $\ell(\alpha)>0$ and $\ell(\alpha)/\pi \le \mathrm{ext}(\alpha) \le
\frac{1}{2}\ell(\alpha)e^{\ell(\alpha)/2}$. -/
def IsMaskitComparable (hypLen ext : C → ℝ) : Prop :=
  ∀ α, 0 < hypLen α ∧ hypLen α / Real.pi ≤ ext α ∧
    ext α ≤ (1 / 2) * hypLen α * Real.exp (hypLen α / 2)

theorem isMaskitComparable_def (hypLen ext : C → ℝ) :
    IsMaskitComparable hypLen ext = (∀ α, 0 < hypLen α ∧ hypLen α / Real.pi ≤ ext α ∧
      ext α ≤ (1 / 2) * hypLen α * Real.exp (hypLen α / 2)) := rfl

@[simp, grind =] theorem isMaskitComparable_iff :
    IsMaskitComparable hypLen ext ↔ ∀ α, 0 < hypLen α ∧ hypLen α / Real.pi ≤ ext α ∧
      ext α ≤ (1 / 2) * hypLen α * Real.exp (hypLen α / 2) := Iff.rfl

/-- Positivity of hyperbolic lengths under `Dynamics.IsMaskitComparable`. -/
theorem IsMaskitComparable.hypLen_pos (h : IsMaskitComparable hypLen ext) (α : C) :
    0 < hypLen α := (h α).1

/-- Positivity of extremal lengths under `Dynamics.IsMaskitComparable`. -/
theorem IsMaskitComparable.ext_pos (h : IsMaskitComparable hypLen ext) (α : C) : 0 < ext α :=
  lt_of_lt_of_le (div_pos (h α).1 Real.pi_pos) (h α).2.1

/-- Maskit bounds on the ratio $\mathrm{ext}(\alpha) / \ell(\alpha)$. -/
theorem IsMaskitComparable.ratio_bounds (h : IsMaskitComparable hypLen ext) (α : C) :
    1 / Real.pi ≤ ext α / hypLen α ∧ ext α / hypLen α ≤ (1 / 2) * Real.exp (hypLen α / 2) := by
  refine ⟨?_, (div_le_iff₀ (h α).1).mpr (by linarith [(h α).2.2])⟩
  rw [div_le_div_iff₀ Real.pi_pos (h α).1, one_mul]
  linarith [(div_le_iff₀ Real.pi_pos).mp (h α).2.1]

/-- Explicit linear bounds on extremal length for short curves $\ell(\alpha) \le L_0$. -/
theorem IsMaskitComparable.ext_bounds_of_hypLen_le {L₀ : ℝ} (h : IsMaskitComparable hypLen ext)
    {α : C} (hα : hypLen α ≤ L₀) :
    hypLen α / Real.pi ≤ ext α ∧ ext α ≤ ((1 / 2) * Real.exp (L₀ / 2)) * hypLen α :=
  ⟨(h α).2.1, (h α).2.2.trans <| (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith : hypLen α / 2 ≤ L₀ / 2))
    (by linarith [(h α).1] : 0 ≤ (1 / 2) * hypLen α)).trans_eq (by ring)⟩

/-- On curves with $\ell(\alpha) \le L_0$, Maskit comparability gives coarse equivalence. -/
theorem IsMaskitComparable.isCoarseAsympMul_on_short {L₀ : ℝ}
    (h : IsMaskitComparable hypLen ext) :
    IsCoarseAsympMul (max Real.pi ((1 / 2) * Real.exp (L₀ / 2)))
      (fun α : {α : C // hypLen α ≤ L₀} ↦ ext α.1)
      (fun α : {α : C // hypLen α ≤ L₀} ↦ hypLen α.1) := by
  have hc : 0 < max Real.pi ((1 / 2) * Real.exp (L₀ / 2)) :=
    lt_of_lt_of_le Real.pi_pos (le_max_left _ _)
  rw [isCoarseAsympMul_iff_and_leMul]
  refine ⟨⟨hc, fun α ↦ (h.ext_bounds_of_hypLen_le α.2).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.hypLen_pos α.1).le)⟩, ⟨hc, fun α ↦ ?_⟩⟩
  have hlo : hypLen α.1 ≤ Real.pi * ext α.1 := by
    linarith [(div_le_iff₀ Real.pi_pos).mp (h α.1).2.1]
  exact hlo.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.ext_pos α.1).le)

/-- Gauss–Bonnet hyperbolic area $2\pi(2g - 2 + p)$ (correcting the factor of $2$). -/
noncomputable def hyperbolicArea (g p : ℕ) : ℝ := 2 * Real.pi * (2 * (g : ℝ) - 2 + (p : ℝ))

theorem hyperbolicArea_def (g p : ℕ) :
    hyperbolicArea g p = 2 * Real.pi * (2 * (g : ℝ) - 2 + (p : ℝ)) := rfl

/-- Positivity of the hyperbolic Gauss–Bonnet area when $2 < 2g + p$ ($\chi < 0$). -/
theorem hyperbolicArea_pos {g p : ℕ} (hχ : 2 < 2 * g + p) : 0 < hyperbolicArea g p := by
  rw [hyperbolicArea_def]
  have hcast : (2 : ℝ) < 2 * (g : ℝ) + (p : ℝ) := by exact_mod_cast hχ
  exact mul_pos (mul_pos two_pos Real.pi_pos) (by linarith)

/-- Under Maskit's lower bound, $\ell^2 / \mathrm{Area}(S_{g,p}) \le \mathrm{ext}$ for short
curves $\ell(\alpha) \le 2(2g - 2 + p)$. -/
theorem IsMaskitComparable.sq_div_hyperbolicArea_le_ext {g p : ℕ}
    (h : IsMaskitComparable hypLen ext) (hχ : 2 < 2 * g + p) {α : C}
    (hshort : hypLen α ≤ 2 * (2 * (g : ℝ) - 2 + (p : ℝ))) :
    (hypLen α) ^ 2 / hyperbolicArea g p ≤ ext α := by
  have h1 : (hypLen α) ^ 2 / hyperbolicArea g p ≤ hypLen α / Real.pi := by
    rw [div_le_div_iff₀ (hyperbolicArea_pos hχ) Real.pi_pos, hyperbolicArea_def]
    have hpos : 0 ≤ hypLen α * Real.pi := mul_nonneg (h.hypLen_pos α).le Real.pi_pos.le
    nlinarith
  exact h1.trans (h α).2.1

/-- Direct supremum evaluation for extremal length at a metric of area `hyperbolicArea g p`. -/
theorem sq_div_hyperbolicArea_le_sSup {M : Type*} {len area : M → ℝ} {g p : ℕ} {ρ₀ : M}
    (hbdd : BddAbove (Set.range fun ρ ↦ (len ρ) ^ 2 / area ρ))
    (harea : area ρ₀ = hyperbolicArea g p) :
    (len ρ₀) ^ 2 / hyperbolicArea g p ≤ sSup (Set.range fun ρ ↦ (len ρ) ^ 2 / area ρ) := by
  rw [← harea]; exact le_csSup hbdd ⟨ρ₀, rfl⟩

/-- Gardiner–Masur bound: $i(\alpha,\beta)^2 / \mathrm{ext}(\alpha) \le \mathrm{ext}(\beta)$. -/
theorem sq_div_ext_le_of_crossing {i : C → C → ℝ} {α β : C} (hi : 0 ≤ i α β) (hα : 0 < ext α)
    (hβ : 0 ≤ ext β) (hgm : i α β ≤ Real.sqrt (ext α) * Real.sqrt (ext β)) :
    (i α β) ^ 2 / ext α ≤ ext β := by
  have hsq := pow_le_pow_left₀ hi hgm 2
  rw [mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hβ] at hsq
  exact (div_le_iff₀ hα).mpr (by linarith)

/-- Gardiner–Masur reciprocal bound for crossing curves ($i(\alpha,\beta) \ge 1$). -/
theorem inv_le_ext_of_crossing {i : C → C → ℝ} {α β : C} (hα : 0 < ext α)
    (hgm : i α β ≤ Real.sqrt (ext α) * Real.sqrt (ext β)) (hcross : 1 ≤ i α β) :
    1 / ext α ≤ ext β := by
  have hβ : 0 < ext β := by
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle, mul_zero] at hgm; linarith
  have h1 : 1 / ext α ≤ (i α β) ^ 2 / ext α := by
    simpa [one_pow] using
      div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le_one hcross 2) hα.le
  exact h1.trans (sq_div_ext_le_of_crossing (zero_le_one.trans hcross) hα hβ.le hgm)

/-- Two crossing curves ($i(\alpha,\beta) \ge 1$) cannot both have extremal length $< 1$. -/
theorem not_both_ext_lt_one_of_crossing {i : C → C → ℝ} {α β : C}
    (hgm : i α β ≤ Real.sqrt (ext α) * Real.sqrt (ext β)) (hcross : 1 ≤ i α β) :
    ¬ (ext α < 1 ∧ ext β < 1) := by
  rintro ⟨hα, hβ⟩
  have hα_pos : 0 < ext α := by
    by_contra hle; push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle, zero_mul] at hgm; linarith
  linarith [inv_le_ext_of_crossing hα_pos hgm hcross, (one_lt_div hα_pos).mpr hα]
end MaskitAndCrossing

section ShortCurveWeight
variable {C : Type*}
/-- Short-curve extremal-length product $\prod_{\alpha \in S} \mathrm{ext}(\alpha)^{-1/2}$. -/
noncomputable def shortCurveProd (ext : C → ℝ) (S : Finset C) : ℝ :=
  ∏ α ∈ S, (1 / Real.sqrt (ext α))

theorem shortCurveProd_def (ext : C → ℝ) (S : Finset C) :
    shortCurveProd ext S = ∏ α ∈ S, (1 / Real.sqrt (ext α)) := rfl

/-- Short-curve weight $1 + \prod_{\alpha \in S} \mathrm{ext}(\alpha)^{-1/2}$. -/
noncomputable def shortCurveWeight (ext : C → ℝ) (S : Finset C) : ℝ := 1 + shortCurveProd ext S

theorem shortCurveWeight_def (ext : C → ℝ) (S : Finset C) :
    shortCurveWeight ext S = 1 + shortCurveProd ext S := rfl

@[simp, grind =] theorem shortCurveProd_empty (ext : C → ℝ) : shortCurveProd ext ∅ = 1 := by
  simp [shortCurveProd_def]

@[simp, grind =] theorem shortCurveWeight_empty (ext : C → ℝ) : shortCurveWeight ext ∅ = 2 := by
  norm_num [shortCurveWeight_def]

@[simp, grind =] theorem shortCurveProd_singleton (ext : C → ℝ) (α : C) :
    shortCurveProd ext {α} = 1 / Real.sqrt (ext α) := by simp [shortCurveProd_def]

/-- Nonnegativity of `Dynamics.shortCurveProd`. -/
theorem shortCurveProd_nonneg (ext : C → ℝ) (S : Finset C) : 0 ≤ shortCurveProd ext S :=
  Finset.prod_nonneg fun α _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg (ext α))

/-- Strict positivity of `Dynamics.shortCurveProd` when extremal lengths on `S` are positive. -/
theorem shortCurveProd_pos {ext : C → ℝ} {S : Finset C} (hpos : ∀ α ∈ S, 0 < ext α) :
    0 < shortCurveProd ext S :=
  Finset.prod_pos fun α hα ↦ div_pos zero_lt_one (Real.sqrt_pos.mpr (hpos α hα))

/-- The short-curve weight `Dynamics.shortCurveWeight` is always at least $1$. -/
theorem one_le_shortCurveWeight (ext : C → ℝ) (S : Finset C) : 1 ≤ shortCurveWeight ext S := by
  rw [shortCurveWeight_def]; linarith [shortCurveProd_nonneg ext S]

/-- Strict positivity of `Dynamics.shortCurveWeight`. -/
theorem shortCurveWeight_pos (ext : C → ℝ) (S : Finset C) : 0 < shortCurveWeight ext S :=
  lt_of_lt_of_le zero_lt_one (one_le_shortCurveWeight ext S)

/-- Monotonicity of `shortCurveProd` under set inclusion when $0 < \mathrm{ext} \le 1$. -/
theorem shortCurveProd_mono_subset {ext : C → ℝ} {S₁ S₂ : Finset C} (hsub : S₁ ⊆ S₂)
    (hpos : ∀ α ∈ S₂, 0 < ext α) (hle : ∀ α ∈ S₂, ext α ≤ 1) :
    shortCurveProd ext S₁ ≤ shortCurveProd ext S₂ :=
  Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (fun α hα _ ↦
      (one_le_div (Real.sqrt_pos.mpr (hpos α hα))).mpr (Real.sqrt_le_one.mpr (hle α hα)))

/-- Monotonicity of `shortCurveWeight` under set inclusion when $0 < \mathrm{ext} \le 1$. -/
theorem shortCurveWeight_mono_subset {ext : C → ℝ} {S₁ S₂ : Finset C} (hsub : S₁ ⊆ S₂)
    (hpos : ∀ α ∈ S₂, 0 < ext α) (hle : ∀ α ∈ S₂, ext α ≤ 1) :
    shortCurveWeight ext S₁ ≤ shortCurveWeight ext S₂ := by
  rw [shortCurveWeight_def, shortCurveWeight_def]
  linarith [shortCurveProd_mono_subset hsub hpos hle]

/-- Multiplicative distortion of `Dynamics.shortCurveProd` under a uniform ratio bound. -/
theorem shortCurveProd_le_mul_of_ratio_le {ext₁ ext₂ : C → ℝ} {S : Finset C} {K : ℝ}
    (hK : 0 < K) (h₁ : ∀ α ∈ S, 0 < ext₁ α) (h₂ : ∀ α ∈ S, 0 < ext₂ α)
    (hratio : ∀ α ∈ S, ext₂ α ≤ K * ext₁ α) :
    shortCurveProd ext₁ S ≤ (Real.sqrt K) ^ S.card * shortCurveProd ext₂ S := by
  rw [shortCurveProd_def, shortCurveProd_def]
  have hterm : ∀ α ∈ S, 1 / Real.sqrt (ext₁ α) ≤ Real.sqrt K * (1 / Real.sqrt (ext₂ α)) := by
    intro α hα
    have hsq : Real.sqrt (ext₂ α) ≤ Real.sqrt K * Real.sqrt (ext₁ α) := by
      rw [← Real.sqrt_mul hK.le]; exact Real.sqrt_le_sqrt (hratio α hα)
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.mpr (h₁ α hα)) (Real.sqrt_pos.mpr (h₂ α hα)),
      one_mul]; linarith
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _))
    hterm).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const])

section WeightDistortion
variable {X : Type*} [Nonempty C] {ext : X → C → ℝ} {x y : X}
/-- Upper Kerckhoff distortion bound for `Dynamics.shortCurveProd`. -/
theorem shortCurveProd_le_exp_mul_kerckhoffDist (S : Finset C) (hx : ∀ α, 0 < ext x α)
    (hy : ∀ α, 0 < ext y α) (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    shortCurveProd (ext x) S ≤
      Real.exp ((S.card : ℝ) * kerckhoffDist ext x y) * shortCurveProd (ext y) S := by
  set d := kerckhoffDist ext x y
  have hsqrt : Real.sqrt (Real.exp (2 * d)) = Real.exp d := by
    rw [show Real.exp (2 * d) = Real.exp d * Real.exp d by rw [← Real.exp_add]; ring_nf,
      Real.sqrt_mul_self (Real.exp_pos d).le]
  have hpow : (Real.sqrt (Real.exp (2 * d))) ^ S.card = Real.exp ((S.card : ℝ) * d) := by
    rw [hsqrt, ← Real.exp_nat_mul]
  have hle := shortCurveProd_le_mul_of_ratio_le (S := S) (Real.exp_pos (2 * d))
    (fun α _ ↦ hx α) (fun α _ ↦ hy α) fun α _ ↦ by
      simpa only [kerckhoffDist_symm ext y x, d] using
        ext_le_exp_two_mul_kerckhoffDist hy hx (bddAbove_kerckhoffRatio_symm hbdd) α
  simpa only [hpow] using hle

/-- Lower Kerckhoff distortion bound for `Dynamics.shortCurveProd`. -/
theorem exp_neg_mul_kerckhoffDist_le_shortCurveProd (S : Finset C) (hx : ∀ α, 0 < ext x α)
    (hy : ∀ α, 0 < ext y α) (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    Real.exp (-((S.card : ℝ) * kerckhoffDist ext x y)) * shortCurveProd (ext y) S ≤
      shortCurveProd (ext x) S := by
  have h := shortCurveProd_le_exp_mul_kerckhoffDist S hy hx (bddAbove_kerckhoffRatio_symm hbdd)
  rw [kerckhoffDist_symm ext y x] at h; exact exp_neg_mul_le_of_swap h

/-- Upper Kerckhoff distortion bound for `Dynamics.shortCurveWeight`. -/
theorem shortCurveWeight_le_exp_mul_kerckhoffDist (S : Finset C) (hx : ∀ α, 0 < ext x α)
    (hy : ∀ α, 0 < ext y α) (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    shortCurveWeight (ext x) S ≤
      Real.exp ((S.card : ℝ) * kerckhoffDist ext x y) * shortCurveWeight (ext y) S := by
  have hexp : 1 ≤ Real.exp ((S.card : ℝ) * kerckhoffDist ext x y) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (kerckhoffDist_nonneg hx hy hbdd))
  have hprod := shortCurveProd_le_exp_mul_kerckhoffDist S hx hy hbdd
  rw [shortCurveWeight_def, shortCurveWeight_def, mul_add, mul_one]; linarith

/-- Lower Kerckhoff distortion bound for `Dynamics.shortCurveWeight`. -/
theorem exp_neg_mul_kerckhoffDist_le_shortCurveWeight (S : Finset C) (hx : ∀ α, 0 < ext x α)
    (hy : ∀ α, 0 < ext y α) (hbdd : BddAbove (Set.range fun α ↦ kerckhoffRatio ext x y α)) :
    Real.exp (-((S.card : ℝ) * kerckhoffDist ext x y)) * shortCurveWeight (ext y) S ≤
      shortCurveWeight (ext x) S := by
  have h := shortCurveWeight_le_exp_mul_kerckhoffDist S hy hx (bddAbove_kerckhoffRatio_symm hbdd)
  rw [kerckhoffDist_symm ext y x] at h; exact exp_neg_mul_le_of_swap h
end WeightDistortion
end ShortCurveWeight

section MinskyDualEstimator
/-- Minsky's collar estimator $e^{-1} + e t^2$ for a curve dual to a short curve of length $e$. -/
noncomputable def minskyDualExt (e t : ℝ) : ℝ := 1 / e + e * t ^ 2

theorem minskyDualExt_def (e t : ℝ) : minskyDualExt e t = 1 / e + e * t ^ 2 := rfl

/-- Strict positivity of `Dynamics.minskyDualExt` for $e > 0$. -/
theorem minskyDualExt_pos {e : ℝ} (he : 0 < e) (t : ℝ) : 0 < minskyDualExt e t := by
  rw [minskyDualExt_def]; linarith [div_pos zero_lt_one he, mul_nonneg he.le (sq_nonneg t)]

/-- Lower bound $1 / e \le \mathrm{minskyDualExt}(e, t)$ for $e \ge 0$. -/
theorem inv_le_minskyDualExt {e : ℝ} (he : 0 ≤ e) (t : ℝ) : 1 / e ≤ minskyDualExt e t := by
  rw [minskyDualExt_def]; linarith [mul_nonneg he (sq_nonneg t)]

/-- Lower bound $e t^2 \le \mathrm{minskyDualExt}(e, t)$ for $e \ge 0$. -/
theorem mul_sq_le_minskyDualExt {e : ℝ} (he : 0 ≤ e) (t : ℝ) : e * t ^ 2 ≤ minskyDualExt e t := by
  rw [minskyDualExt_def]; linarith [div_nonneg zero_le_one he]

@[simp, grind =] theorem minskyDualExt_neg (e t : ℝ) :
    minskyDualExt e (-t) = minskyDualExt e t := by simp [minskyDualExt_def]

@[simp, grind =] theorem minskyDualExt_zero (e : ℝ) :
    minskyDualExt e 0 = 1 / e := by simp [minskyDualExt_def]

/-- Equality in `inv_le_minskyDualExt` holds iff $t = 0$ (when $e > 0$). -/
theorem minskyDualExt_eq_inv_iff {e : ℝ} (he : 0 < e) (t : ℝ) :
    minskyDualExt e t = 1 / e ↔ t = 0 := by
  rw [minskyDualExt_def]; refine ⟨fun h ↦ ?_, by rintro rfl; ring⟩
  rcases mul_eq_zero.mp (by linarith : e * t ^ 2 = 0) with rfl | ht
  exacts [(he.ne' rfl).elim, sq_eq_zero_iff.mp ht]

/-- Global minimum of `Dynamics.minskyDualExt e` over all twists $t \in \mathbb{R}$ is $1 / e$. -/
theorem minskyDualExt_min_eq_inv {e : ℝ} (he : 0 ≤ e) :
    sInf (Set.range (minskyDualExt e)) = 1 / e :=
  le_antisymm
    (csInf_le ⟨1 / e, fun _ ⟨t, ht⟩ ↦ ht ▸ inv_le_minskyDualExt he t⟩ ⟨0, minskyDualExt_zero e⟩)
    (le_csInf (Set.range_nonempty _) fun _ ⟨t, ht⟩ ↦ ht ▸ inv_le_minskyDualExt he t)

/-- Monotonicity of `Dynamics.minskyDualExt` in $|t|$ for $e \ge 0$. -/
theorem minskyDualExt_mono_abs {e t₁ t₂ : ℝ} (he : 0 ≤ e) (ht : |t₁| ≤ |t₂|) :
    minskyDualExt e t₁ ≤ minskyDualExt e t₂ := by
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by
    rw [← sq_abs t₁, ← sq_abs t₂]; exact pow_le_pow_left₀ (abs_nonneg t₁) ht 2
  rw [minskyDualExt_def, minskyDualExt_def]; linarith [mul_le_mul_of_nonneg_left hsq he]

/-- Three-regime comparison: $\max(1/e, e t^2) \le e^{-1} + e t^2 \le 2 \max(1/e, e t^2)$. -/
theorem minskyDualExt_bounds_max {e : ℝ} (he : 0 ≤ e) (t : ℝ) :
    max (1 / e) (e * t ^ 2) ≤ minskyDualExt e t ∧
      minskyDualExt e t ≤ 2 * max (1 / e) (e * t ^ 2) :=
  ⟨max_le (inv_le_minskyDualExt he t) (mul_sq_le_minskyDualExt he t), by
    rw [minskyDualExt_def]
    linarith [le_max_left (1 / e) (e * t ^ 2), le_max_right (1 / e) (e * t ^ 2)]⟩

/-- Coarse equivalence of `minskyDualExt e` with $t \mapsto \max(1/e, e t^2)$ (constant $2$). -/
theorem isCoarseAsympMul_minskyDualExt {e : ℝ} (he : 0 ≤ e) :
    IsCoarseAsympMul 2 (minskyDualExt e) (fun t ↦ max (1 / e) (e * t ^ 2)) := by
  refine ⟨by norm_num, fun t ↦ ?_⟩; obtain ⟨hlo, hhi⟩ := minskyDualExt_bounds_max he t
  have hnn : 0 ≤ max (1 / e) (e * t ^ 2) := (div_nonneg zero_le_one he).trans (le_max_left _ _)
  exact ⟨by linarith, hhi⟩

/-- Optimal Dehn twist reduction: shifting $t$ by `round t` gives $\le 1/e + e/4$. -/
theorem exists_int_minskyDualExt_sub_le {e : ℝ} (he : 0 ≤ e) (t : ℝ) :
    ∃ k : ℤ, minskyDualExt e (t - k) ≤ 1 / e + e / 4 := by
  refine ⟨round t, ?_⟩
  have hsq : (t - round t) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round t) 2).trans_eq (by norm_num)
  rw [minskyDualExt_def]; linarith [mul_le_mul_of_nonneg_left hsq he]
end MinskyDualEstimator

section Witnesses
/-- Extremal lengths of $(1,0)$ and $(0,1)$ on a flat rectangular torus of aspect ratio $L > 0$. -/
noncomputable def rectTorusExt (L : {r : ℝ // 0 < r}) : Fin 2 → ℝ
  | ⟨0, _⟩ => L.1
  | ⟨1, _⟩ => L.1⁻¹

@[simp, grind =] theorem rectTorusExt_zero (L : {r : ℝ // 0 < r}) : rectTorusExt L 0 = L.1 := rfl

@[simp, grind =] theorem rectTorusExt_one (L : {r : ℝ // 0 < r}) : rectTorusExt L 1 = L.1⁻¹ := rfl

theorem rectTorusExt_def (L : {r : ℝ // 0 < r}) (i : Fin 2) :
    rectTorusExt L i = if i = 0 then L.1 else L.1⁻¹ := by fin_cases i <;> simp

/-- Strict positivity of extremal lengths on a flat rectangular torus. -/
theorem rectTorusExt_pos (L : {r : ℝ // 0 < r}) (i : Fin 2) : 0 < rectTorusExt L i := by
  fin_cases i; exacts [L.2, inv_pos.mpr L.2]

/-- Both basis curves on a rectangular torus share the ratio $\max(L_1/L_2, L_2/L_1)$. -/
theorem kerckhoffRatio_rectTorusExt (L₁ L₂ : {r : ℝ // 0 < r}) (i : Fin 2) :
    kerckhoffRatio rectTorusExt L₁ L₂ i = max (L₁.1 / L₂.1) (L₂.1 / L₁.1) := by
  fin_cases i
  · simp [kerckhoffRatio_def]
  · simp only [kerckhoffRatio_def, Fin.mk_one, rectTorusExt_one, inv_div_inv]; exact max_comm _ _

/-- Exact Kerckhoff distance on rectangular tori: $d_K(L_1, L_2) = \frac{1}{2}|\log(L_1/L_2)|$. -/
theorem kerckhoffDist_rectTorusExt (L₁ L₂ : {r : ℝ // 0 < r}) :
    kerckhoffDist rectTorusExt L₁ L₂ = (1 / 2) * |Real.log (L₁.1 / L₂.1)| := by
  have hrange : (Set.range fun i : Fin 2 ↦ kerckhoffRatio rectTorusExt L₁ L₂ i) =
      {max (L₁.1 / L₂.1) (L₂.1 / L₁.1)} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; exact kerckhoffRatio_rectTorusExt L₁ L₂ i,
      by rintro rfl; exact ⟨0, kerckhoffRatio_rectTorusExt L₁ L₂ 0⟩⟩
  rw [kerckhoffDist_def, hrange, csSup_singleton]; congr 1
  rcases le_total L₂.1 L₁.1 with h | h
  · have hge : 1 ≤ L₁.1 / L₂.1 := (one_le_div L₂.2).mpr h
    rw [max_eq_left (((div_le_one L₁.2).mpr h).trans hge), abs_of_nonneg (Real.log_nonneg hge)]
  · have hge : 1 ≤ L₂.1 / L₁.1 := (one_le_div L₁.2).mpr h
    have hlog := Real.log_nonpos (div_pos L₁.2 L₂.2).le ((div_le_one L₂.2).mpr h)
    rw [max_eq_right (((div_le_one L₂.2).mpr h).trans hge), ← inv_div L₁.1 L₂.1,
      Real.log_inv, abs_of_nonpos hlog]

/-- Strict positivity witness: $d_K(1, e^2) = 1 > 0$ on rectangular tori. -/
theorem kerckhoffDist_rectTorusExt_pos_witness :
    kerckhoffDist rectTorusExt ⟨1, one_pos⟩ ⟨Real.exp 2, Real.exp_pos 2⟩ = 1 ∧
      0 < kerckhoffDist rectTorusExt ⟨1, one_pos⟩ ⟨Real.exp 2, Real.exp_pos 2⟩ := by
  have hval : kerckhoffDist rectTorusExt ⟨1, one_pos⟩ ⟨Real.exp 2, Real.exp_pos 2⟩ = 1 := by
    rw [kerckhoffDist_rectTorusExt]; dsimp only
    rw [Real.log_div one_ne_zero (Real.exp_ne_zero 2), Real.log_one, Real.log_exp]; norm_num
  exact ⟨hval, by linarith⟩

/-- Explicit short-curve weight witness on the torus $L = 1/4$: `prod = 2` and `weight = 3`. -/
theorem shortCurveWeight_rectTorusExt_singleton_witness :
    shortCurveProd (rectTorusExt ⟨1 / 4, by norm_num⟩) {0} = 2 ∧
      shortCurveWeight (rectTorusExt ⟨1 / 4, by norm_num⟩) {0} = 3 := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  have hp : shortCurveProd (rectTorusExt ⟨1 / 4, by norm_num⟩) {0} = 2 := by
    rw [shortCurveProd_singleton, rectTorusExt_zero, hsqrt]; norm_num
  exact ⟨hp, by rw [shortCurveWeight_def, hp]; norm_num⟩

/-- Over both basis curves of any rectangular torus, `shortCurveProd = 1` and `weight = 2`. -/
theorem shortCurveWeight_rectTorusExt_univ (L : {r : ℝ // 0 < r}) :
    shortCurveProd (rectTorusExt L) Finset.univ = 1 ∧
      shortCurveWeight (rectTorusExt L) Finset.univ = 2 := by
  have hp : shortCurveProd (rectTorusExt L) Finset.univ = 1 := by
    rw [shortCurveProd_def, Fin.prod_univ_two, rectTorusExt_zero, rectTorusExt_one, Real.sqrt_inv]
    have hs : Real.sqrt L.1 ≠ 0 := (Real.sqrt_pos.mpr L.2).ne'; field_simp [hs]
  exact ⟨hp, by rw [shortCurveWeight_def, hp]; norm_num⟩

/-- Sharpness witness for Dehn twist reduction at $e=1/4, t=3/2$: minimum $65/16$ at $k=1$. -/
theorem minskyDualExt_sharp_witness :
    minskyDualExt (1 / 4) (3 / 2) = 73 / 16 ∧
      minskyDualExt (1 / 4) (3 / 2 - (1 : ℤ)) = 65 / 16 ∧
      ∀ k : ℤ, 1 / (1 / 4 : ℝ) + (1 / 4 : ℝ) / 4 ≤ minskyDualExt (1 / 4) (3 / 2 - k) := by
  refine ⟨by norm_num [minskyDualExt_def], by norm_num [minskyDualExt_def], fun k ↦ ?_⟩
  have hodd : (1 : ℝ) ≤ |3 - 2 * (k : ℝ)| := by
    have hne : (3 : ℤ) - 2 * k ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  have hhalf : (1 / 2 : ℝ) ≤ |3 / 2 - (k : ℝ)| := by
    rw [show (3 : ℝ) - 2 * (k : ℝ) = 2 * (3 / 2 - (k : ℝ)) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hodd; linarith
  have hsq : (1 / 4 : ℝ) ≤ (3 / 2 - (k : ℝ)) ^ 2 := by
    rw [← sq_abs]
    exact (by norm_num : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hhalf 2)
  rw [minskyDualExt_def]; linarith

/-- Non-vacuity and non-tautology witnesses for coarse comparisons on `ℝ → ℝ`. -/
theorem coarse_comparison_witnesses :
    IsCoarseAsympMul 2 (fun x : ℝ ↦ 2 * |x|) (fun x : ℝ ↦ |x|) ∧
      (¬ ∃ c : ℝ, IsCoarseLeMul c (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ |x|)) ∧
      IsCoarseAsympAdd 1 (fun x : ℝ ↦ x + 1) (fun x : ℝ ↦ x) ∧
      (¬ ∃ c : ℝ, IsCoarseLeAdd c (fun x : ℝ ↦ 2 * x) (fun x : ℝ ↦ x)) := by
  refine ⟨⟨by norm_num, fun x ↦ ⟨by linarith [abs_nonneg x], by linarith⟩⟩, ?_,
    ⟨by norm_num, fun x ↦ by norm_num⟩, ?_⟩
  · rintro ⟨c, hc, hle⟩; have h := hle (c + 1); dsimp only at h
    rw [abs_of_pos (by linarith)] at h; nlinarith
  · rintro ⟨c, hc, hle⟩; have h := hle (c + 1); dsimp only at h; linarith

/-- Non-vacuity and non-tautology witnesses for `Dynamics.IsMaskitComparable` on `Fin 2`. -/
theorem isMaskitComparable_witnesses :
    IsMaskitComparable (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      ¬ IsMaskitComparable (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) := by
  refine ⟨fun _ ↦ ⟨zero_lt_one, ?_,
    by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)]⟩,
    fun h ↦ by linarith [div_pos zero_lt_one Real.pi_pos, (h 0).2.1]⟩
  have hpi : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  rw [div_le_div_iff₀ Real.pi_pos two_pos]; linarith
end Witnesses

end Dynamics
