module

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Marchaud Fractional Derivative on Hölder Spaces

Develops the finite-interval left-sided Marchaud fractional derivative on real Banach spaces
following Samko–Kilbas–Marichev (1993), Sections 2.3–2.4 and 13.1–13.2: definition and basic
algebraic API, comparison with the Marchaud–Caputo derivative, Bochner integrability of the
Marchaud difference-quotient kernel on Hölder functions, decomposition and differentiation of the
Riemann–Liouville fractional integral of order $1 - \gamma$, Marchaud's theorem on the
preservation of Hölder continuity of order $\beta - \gamma$, the fundamental theorem of
calculus for the Marchaud derivative, inversion of the Riemann–Liouville fractional integral on
Hölder spaces vanishing at the left endpoint, power-law explicit evaluation, and boundary-defect
counterexamples.

## Main declarations

- `MeasureTheory.marchaudIntervalDeriv`, `MeasureTheory.marchaudIntervalDeriv_def`,
  `MeasureTheory.marchaudIntervalDeriv_of_le`, `MeasureTheory.marchaudIntervalDeriv_same`,
  `MeasureTheory.marchaudIntervalDeriv_apply_of_lt`, `MeasureTheory.marchaudIntervalDeriv_congr`,
  `MeasureTheory.marchaudIntervalDeriv_zero`, `MeasureTheory.marchaudIntervalDeriv_const_smul`,
  `MeasureTheory.marchaudIntervalDeriv_eq_marchaudCaputoDeriv_add`,
  `MeasureTheory.marchaudIntervalDeriv_eq_marchaudCaputoDeriv_of_eq_zero`: finite-interval
  left-sided Marchaud fractional derivative, basic API, and comparison with `marchaudCaputoDeriv`.
- `MeasureTheory.marchaudIntervalDeriv_integrableOn`,
  `MeasureTheory.riemannLiouvilleIntegral_one_sub_eq_of_continuousOn`,
  `MeasureTheory.riemannLiouvilleIntegral_one_sub_eq`: integrability of the Marchaud difference
  kernel and decomposition of $(I_{a^+}^{1 - \gamma} f)(x)$ for continuous and $\beta$-Hölder
  functions.
- `MeasureTheory.hasDerivAt_riemannLiouvilleIntegral_one_sub_of_holderOnWith`,
  `MeasureTheory.riemannLiouvilleDeriv_eq_marchaudIntervalDeriv`: differentiability of
  $I_{a^+}^{1 - \gamma} f$ on $(a, b)$ and coincidence with the Riemann–Liouville fractional
  derivative.
- `MeasureTheory.holderOnWith_marchaudIntervalDeriv`,
  `MeasureTheory.continuousOn_marchaudIntervalDeriv`,
  `MeasureTheory.exists_norm_marchaudIntervalDeriv_le`,
  `MeasureTheory.integral_marchaudIntervalDeriv_eq_riemannLiouvilleIntegral`: Marchaud's theorem
  that $\mathbf{D}_{a^+}^\gamma f$ is $(\beta - \gamma)$-Hölder continuous on $[a, b]$ when
  $f(a) = 0$, continuity, uniform bound, and fundamental theorem of calculus.
- `MeasureTheory.riemannLiouvilleIntegral_marchaudIntervalDeriv_eq`,
  `MeasureTheory.integral_eq_integral_marchaudIntervalDeriv`: inversion of the Riemann–Liouville
  fractional integral on Hölder functions with $f(a) = 0$.
- `MeasureTheory.holderOnWith_sub_rpow`, `MeasureTheory.marchaudIntervalDeriv_sub_rpow`,
  `MeasureTheory.riemannLiouvilleIntegral_marchaudIntervalDeriv_sub_rpow`,
  `MeasureTheory.marchaudIntervalDeriv_const_one_zero`,
  `MeasureTheory.riemannLiouvilleIntegral_marchaudIntervalDeriv_const_one_zero_at_zero`,
  `MeasureTheory.riemannLiouvilleIntegral_marchaudIntervalDeriv_const_one_zero_of_pos`:
  power-function witness and boundary-defect counterexample when $f(a) \neq 0$.
-/

public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-! ### Definition and Basic API -/

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite-interval left-sided Marchaud fractional derivative of order $\gamma \in \mathbb{R}$
anchored at $a \in \mathbb{R}$:
$(\mathbf{D}_{a^+}^\gamma f)(x) = \frac{1}{\Gamma(1 - \gamma)}\Bigl((x - a)^{-\gamma} f(x) +
\gamma \int_a^x (x - t)^{-\gamma - 1}(f(x) - f(t))\,\mathrm{d}t\Bigr)$ for $x > a$, and $0$ for
$x \le a$. -/
noncomputable def marchaudIntervalDeriv (γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if a < x then
    (Real.Gamma (1 - γ))⁻¹ •
      ((x - a) ^ (-γ) • f x + γ • ∫ t in Ioo a x, (x - t) ^ (-γ - 1) • (f x - f t))
  else 0

/-- Definitional unfolding of `MeasureTheory.marchaudIntervalDeriv`. -/
theorem marchaudIntervalDeriv_def (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    marchaudIntervalDeriv γ a f x =
      if a < x then
        (Real.Gamma (1 - γ))⁻¹ •
          ((x - a) ^ (-γ) • f x + γ • ∫ t in Ioo a x, (x - t) ^ (-γ - 1) • (f x - f t))
      else 0 := by rfl

/-- For $x \le a$, the left-sided Marchaud fractional derivative vanishes. -/
@[simp] theorem marchaudIntervalDeriv_of_le {γ a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    marchaudIntervalDeriv γ a f x = 0 := by
  rw [marchaudIntervalDeriv_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- At the left endpoint $x = a$, the Marchaud fractional derivative vanishes. -/
theorem marchaudIntervalDeriv_same (γ a : ℝ) (f : ℝ → E) :
    marchaudIntervalDeriv γ a f a = 0 := marchaudIntervalDeriv_of_le le_rfl f

/-- Evaluation of `MeasureTheory.marchaudIntervalDeriv` for $a < x$. -/
theorem marchaudIntervalDeriv_apply_of_lt {γ a x : ℝ} (h : a < x) (f : ℝ → E) :
    marchaudIntervalDeriv γ a f x =
      (Real.Gamma (1 - γ))⁻¹ •
        ((x - a) ^ (-γ) • f x + γ • ∫ t in Ioo a x, (x - t) ^ (-γ - 1) • (f x - f t)) := by
  rw [marchaudIntervalDeriv_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

/-- Congruence of `MeasureTheory.marchaudIntervalDeriv` for functions agreeing on $(a, x]$. -/
theorem marchaudIntervalDeriv_congr {γ a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioc a x)) :
    marchaudIntervalDeriv γ a f x = marchaudIntervalDeriv γ a g x := by
  rcases le_or_gt x a with hle | hlt
  · simp [marchaudIntervalDeriv_of_le hle]
  · rw [marchaudIntervalDeriv_apply_of_lt hlt, marchaudIntervalDeriv_apply_of_lt hlt, h ⟨hlt,
    le_rfl⟩]
    congr 3
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [h ⟨ht.1, ht.2.le⟩]

/-- The Marchaud fractional derivative of the zero function vanishes identically. -/
@[simp] theorem marchaudIntervalDeriv_zero (γ a x : ℝ) :
    marchaudIntervalDeriv γ a (0 : ℝ → E) x = 0 := by
  rcases le_or_gt x a with hle | hlt
  · exact marchaudIntervalDeriv_of_le hle _
  · simp [marchaudIntervalDeriv_apply_of_lt hlt]

/-- Real scalar homogeneity of `MeasureTheory.marchaudIntervalDeriv`. -/
theorem marchaudIntervalDeriv_const_smul (γ a c : ℝ) (f : ℝ → E) (x : ℝ) :
    marchaudIntervalDeriv γ a (c • f) x = c • marchaudIntervalDeriv γ a f x := by
  rcases le_or_gt x a with hle | hlt
  · simp [marchaudIntervalDeriv_of_le hle]
  · rw [marchaudIntervalDeriv_apply_of_lt hlt, marchaudIntervalDeriv_apply_of_lt hlt]
    simp only [Pi.smul_apply, ← smul_sub, smul_comm _ c, integral_smul]
    module

/-- Relation between `MeasureTheory.marchaudIntervalDeriv` and `MeasureTheory.marchaudCaputoDeriv`
for $a < x$: the two operators differ by the boundary term
$\Gamma(1 - \gamma)^{-1} (x - a)^{-\gamma} f(a)$. -/
theorem marchaudIntervalDeriv_eq_marchaudCaputoDeriv_add {γ a x : ℝ} (h : a < x) (f : ℝ → E) :
    marchaudIntervalDeriv γ a f x =
      marchaudCaputoDeriv γ a f x + (Real.Gamma (1 - γ))⁻¹ • ((x - a) ^ (-γ) • f a) := by
  rw [marchaudIntervalDeriv_apply_of_lt h, marchaudCaputoDeriv_def, marchaudCaputoRaw_def,
    ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)]
  have hint : (∫ t in Ioo a x, (x - t) ^ (-γ - 1) • (f x - f t)) =
      ∫ s in Ioo a x, (x - s) ^ (-1 - γ) • (f x - f s) := by
    simp only [show -γ - 1 = -1 - γ by ring]
  have hbd : (x - a) ^ (-γ) • f x = (x - a) ^ (-γ) • (f x - f a) + (x - a) ^ (-γ) • f a := by
    rw [← smul_add, sub_add_cancel]
  rw [hint, hbd]
  module

/-- When $f(a) = 0$, the Marchaud and Marchaud–Caputo fractional derivatives coincide
everywhere. -/
theorem marchaudIntervalDeriv_eq_marchaudCaputoDeriv_of_eq_zero {γ a : ℝ} {f : ℝ → E}
    (hfa : f a = 0) (x : ℝ) :
    marchaudIntervalDeriv γ a f x = marchaudCaputoDeriv γ a f x := by
  rcases le_or_gt x a with hle | hlt
  · rw [marchaudIntervalDeriv_of_le hle, marchaudCaputoDeriv_of_le hle]
  · rw [marchaudIntervalDeriv_eq_marchaudCaputoDeriv_add hlt, hfa, smul_zero, smul_zero, add_zero]

end BasicDefs

/-! ### Private Power-Integral and Hölder Helpers -/

section RealHelpers

private lemma integrableOn_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1)) (Ioo a x) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (x - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume a x := by
    simpa [sub_self] using (h0.comp_sub_left x).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hax).mp h1

private lemma integral_sub_rpow_Ioo {α a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    (∫ t in Ioo a x, (x - t) ^ (α - 1)) = (x - a) ^ α / α := by
  rcases eq_or_lt_of_le hax with rfl | _
  · simp [Real.zero_rpow hα.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (α - 1)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

private lemma integral_sub_rpow_Ioo_subinterval {p c d x : ℝ}
    (hp : p ≠ -1) (hcd : c ≤ d) (hdx : d < x) :
    (∫ t in Ioo c d, (x - t) ^ p) = ((x - c) ^ (p + 1) - (x - d) ^ (p + 1)) / (p + 1) := by
  rcases eq_or_lt_of_le hcd with rfl | _
  · simp
  · have hp1 : p + 1 ≠ 0 := fun h0 ↦ hp (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ p) (uIcc c d) := by
      rw [uIcc_of_le hcd]
      exact ContinuousOn.rpow_const ((continuousOn_const (s := Icc c d)).sub continuousOn_id)
        fun t ht ↦ Or.inl (sub_ne_zero.mpr (ht.2.trans_lt hdx).ne')
    have hderiv : ∀ t ∈ Icc c d,
        HasDerivAt (fun s : ℝ ↦ -((x - s) ^ (p + 1) / (p + 1))) ((x - t) ^ p) t := fun t ht ↦ by
      have hxt : 0 < x - t := sub_pos.mpr (ht.2.trans_lt hdx)
      have h1 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (p + 1)) ((-1) * (p + 1) * (x - t) ^ p) t := by
        simpa [add_sub_cancel_right] using
          (((hasDerivAt_const t x).sub (hasDerivAt_id' t)).rpow_const (p := p + 1)
            (Or.inl hxt.ne'))
      exact (h1.div_const (p + 1)).neg.congr_deriv (by field_simp [hp1])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := d)
      (fun t ht ↦ by rw [uIcc_of_le hcd] at ht; exact hderiv t ht) hcont.intervalIntegrable
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd, hint]
    ring

private lemma integrableOn_sub_rpow_Ioo_subinterval {p c d x : ℝ} (hdx : d < x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ p) (Ioo c d) :=
  (ContinuousOn.integrableOn_Icc (ContinuousOn.rpow_const
    ((continuousOn_const (s := Icc c d)).sub continuousOn_id)
    fun _ ht ↦ Or.inl (sub_ne_zero.mpr (ht.2.trans_lt hdx).ne'))).mono_set Ioo_subset_Icc_self

private lemma rpow_neg_sub_le {p u₁ u₂ : ℝ} (hp : 0 < p) (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) :
    u₁ ^ (-p) - u₂ ^ (-p) ≤ p * u₁ ^ (-p - 1) * (u₂ - u₁) := by
  rcases eq_or_lt_of_le hu₁₂ with rfl | _
  · simp
  · have hdiff : ∀ t ∈ Icc u₁ u₂,
        HasDerivAt (fun s : ℝ ↦ -s ^ (-p)) (p * t ^ (-p - 1)) t := fun t ht ↦
      (((hasDerivAt_id' t).rpow_const (p := -p)
        (Or.inl (hu₁.trans_le ht.1).ne')).neg).congr_deriv (by ring)
    have hmv := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u₁ u₂)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hdiff t (interior_subset ht)).deriv]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hu₁ (interior_subset ht).1 (by linarith)) hp.le)
      u₁ (left_mem_Icc.mpr hu₁₂) u₂ (right_mem_Icc.mpr hu₁₂) hu₁₂
    linarith

end RealHelpers

section NormedGroupHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_sub_le_of_holderOnWith {C r : ℝ≥0} {f : ℝ → E} {s : Set ℝ}
    (hf : HolderOnWith C r f s) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ (C : ℝ) * |x - y| ^ (r : ℝ) := by
  simpa [dist_eq_norm, Real.dist_eq] using hf.dist_le hx hy

private lemma norm_le_of_holderOnWith_zero {C r : ℝ≥0} {f : ℝ → E} {a x : ℝ} {s : Set ℝ}
    (hf : HolderOnWith C r f s) (ha : a ∈ s) (hx : x ∈ s) (hax : a ≤ x) (hfa : f a = 0) :
    ‖f x‖ ≤ (C : ℝ) * (x - a) ^ (r : ℝ) := by
  have h := norm_sub_le_of_holderOnWith hf hx ha
  rwa [hfa, sub_zero, abs_of_nonneg (sub_nonneg.mpr hax)] at h

private lemma holderOnWith_of_le {C : ℝ≥0} {r : ℝ} (hr : 0 < r) {f : ℝ → E} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ‖f y - f x‖ ≤ (C : ℝ) * (y - x) ^ r) :
    HolderOnWith C (⟨r, hr.le⟩ : ℝ≥0) f (Icc a b) := by
  intro x hx y hy
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
  change ENNReal.ofReal ‖f x - f y‖ ≤ (C : ℝ≥0∞) * ENNReal.ofReal |x - y| ^ r
  have hbound : ‖f x - f y‖ ≤ (C : ℝ) * |x - y| ^ r := by
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact h x hx y hy hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact h y hy x hx hyx
  calc ENNReal.ofReal ‖f x - f y‖
      ≤ ENNReal.ofReal ((C : ℝ) * |x - y| ^ r) := ENNReal.ofReal_le_ofReal hbound
    _ = (C : ℝ≥0∞) * (ENNReal.ofReal |x - y|) ^ r := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le]

private lemma holderOnWith_add {C₁ C₂ r : ℝ≥0} {f g : ℝ → E} {s : Set ℝ}
    (hf : HolderOnWith C₁ r f s) (hg : HolderOnWith C₂ r g s) :
    HolderOnWith (C₁ + C₂) r (f + g) s := fun x hx y hy ↦ by
  simp only [Pi.add_apply, ENNReal.coe_add]
  exact (edist_add_add_le _ _ _ _).trans
    ((add_le_add (hf x hx y hy) (hg x hx y hy)).trans_eq (add_mul _ _ _).symm)

private lemma exists_continuous_extension_Icc {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → E, Continuous g ∧ EqOn g f (Icc a b) := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine ⟨fun t ↦ f (clamp t),
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem,
    fun t ht ↦ by simp [clamp, min_eq_right ht.2, max_eq_right ht.1]⟩

end NormedGroupHelpers

section NormedSpaceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma holderOnWith_const_smul {C r : ℝ≥0} (c : ℝ) {f : ℝ → E} {s : Set ℝ}
    (hf : HolderOnWith C r f s) :
    HolderOnWith (‖c‖₊ * C) r (fun x ↦ c • f x) s := fun x hx y hy ↦ by
  rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hf x hx y hy

end NormedSpaceHelpers

/-! ### Integrability and Decomposition of $I_{a^+}^{1 - \gamma} f$ -/

section IntegrabilityAndDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability of the Marchaud difference kernel**: if $f : \mathbb{R} \to E$ is
$\beta$-Hölder on $[a, b]$ with $0 < \gamma < \beta$, then
$t \mapsto (x - t)^{-\gamma - 1}(f(x) - f(t))$ is Bochner integrable on $(a, x)$ for every
$x \in (a, b]$. -/
theorem marchaudIntervalDeriv_integrableOn {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b))
    (hx : x ∈ Ioc a b) :
    IntegrableOn (fun t ↦ (x - t) ^ (-γ - 1) • (f x - f t)) (Ioo a x) := by
  have h := integrableOn_marchaud_of_holderOnWith (γ := ⟨β, by linarith⟩)
    (hγ.trans hγβ) hγβ hx.1.le (hf.mono (Icc_subset_Icc_right hx.2))
  simpa only [show -1 - γ = -γ - 1 by ring] using h

/-- **Decomposition of $I_{a^+}^{1 - \gamma} f$**: for $\gamma < 1$, $a \le x$, and
$f : \mathbb{R} \to E$ continuous on $[a, x]$,
$(I_{a^+}^{1 - \gamma} f)(x) = \frac{1}{\Gamma(1 - \gamma)}\Bigl(
\frac{(x - a)^{1 - \gamma}}{1 - \gamma} f(x) +
\int_a^x (x - t)^{-\gamma}(f(t) - f(x))\,\mathrm{d}t\Bigr)$. -/
theorem riemannLiouvilleIntegral_one_sub_eq_of_continuousOn [CompleteSpace E]
    {γ a x : ℝ} {f : ℝ → E}
    (hγ : γ < 1) (hf : ContinuousOn f (Icc a x)) (hax : a ≤ x) :
    riemannLiouvilleIntegral (1 - γ) a f x =
      (Real.Gamma (1 - γ))⁻¹ •
        (((x - a) ^ (1 - γ) / (1 - γ)) • f x +
          ∫ t in Ioo a x, (x - t) ^ (-γ) • (f t - f x)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hint1 : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-γ) • f x) (Ioo a x) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ (x - t) ^ ((1 - γ) - 1) • f x) (Ioo a x) :=
      (integrableOn_sub_rpow_Ioo h1γ hax).smul_const (f x)
    rwa [show (1 - γ) - 1 = -γ by ring] at h0
  have hint2 : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (-γ) • (f t - f x)) (Ioo a x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ f t - f x) (Icc a x) :=
      hf.sub continuousOn_const
    have hrl := riemannLiouvilleIntegrable_iff.mp
      (ContinuousOn.riemannLiouvilleIntegrable h1γ hcont)
    have heq : (fun t : ℝ ↦ (x - t) ^ (-γ) • (f t - f x)) =
        (Real.Gamma (1 - γ)) •
          fun t : ℝ ↦ ((x - t) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) • (f t - f x) := by
      ext t
      have hG : (Real.Gamma (1 - γ)) ≠ 0 := (Real.Gamma_pos_of_pos h1γ).ne'
      rw [Pi.smul_apply, smul_smul, mul_div_cancel₀ _ hG, show (1 - γ) - 1 = -γ by ring]
    rw [heq]
    exact hrl.smul _
  rw [riemannLiouvilleIntegral_def]
  have hpull : (∫ t in Ioo a x, ((x - t) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) • f t) =
      (Real.Gamma (1 - γ))⁻¹ • ∫ t in Ioo a x, (x - t) ^ (-γ) • f t := by
    rw [← integral_smul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [smul_smul, div_eq_inv_mul, show (1 - γ) - 1 = -γ by ring]
  rw [hpull]
  congr 1
  have hsplit : (∫ t in Ioo a x, (x - t) ^ (-γ) • f t) =
      ∫ t in Ioo a x, ((x - t) ^ (-γ) • f x + (x - t) ^ (-γ) • (f t - f x)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [← smul_add, add_sub_cancel]
  rw [hsplit, integral_add hint1 hint2, integral_smul_const]
  congr 1
  congr 1
  have hrpow := integral_sub_rpow_Ioo h1γ hax
  rwa [show (1 - γ) - 1 = -γ by ring] at hrpow

/-- **Decomposition of $I_{a^+}^{1 - \gamma} f$** for Hölder functions: for
$0 < \gamma < \beta \le 1$, $f : \mathbb{R} \to E$ $\beta$-Hölder on $[a, b]$, and
$x \in (a, b]$,
$(I_{a^+}^{1 - \gamma} f)(x) = \frac{1}{\Gamma(1 - \gamma)}\Bigl(
\frac{(x - a)^{1 - \gamma}}{1 - \gamma} f(x) +
\int_a^x (x - t)^{-\gamma}(f(t) - f(x))\,\mathrm{d}t\Bigr)$. -/
theorem riemannLiouvilleIntegral_one_sub_eq [CompleteSpace E]
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hx : x ∈ Ioc a b) :
    riemannLiouvilleIntegral (1 - γ) a f x =
      (Real.Gamma (1 - γ))⁻¹ •
        (((x - a) ^ (1 - γ) / (1 - γ)) • f x +
          ∫ t in Ioo a x, (x - t) ^ (-γ) • (f t - f x)) :=
  riemannLiouvilleIntegral_one_sub_eq_of_continuousOn (hγβ.trans_le hβ)
    ((hf.continuousOn (by exact_mod_cast hγ.trans hγβ)).mono (Icc_subset_Icc_right hx.2)) hx.1.le

end IntegrabilityAndDecomposition

/-! ### Differentiation of $I_{a^+}^{1 - \gamma} f$ and Coincidence with the Marchaud Derivative -/

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- For $0 < \gamma < \beta \le 1$, $f : \mathbb{R} \to E$ $\beta$-Hölder on $[a, b]$, and
$x \in (a, b)$, the fractional integral $I_{a^+}^{1 - \gamma} f$ has derivative
$(\mathbf{D}_{a^+}^\gamma f)(x)$ at $x$. -/
theorem hasDerivAt_riemannLiouvilleIntegral_one_sub_of_holderOnWith
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral (1 - γ) a f) (marchaudIntervalDeriv γ a f x) x := by
  let r : ℝ≥0 := ⟨β, by linarith⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn (by exact_mod_cast hγ.trans hγβ)
  have hd1 : HasDerivAt (riemannLiouvilleIntegral (1 - γ) a (fun t ↦ f t - f a))
      (marchaudCaputoDeriv γ a f x) x :=
    hasDerivAt_riemannLiouvilleIntegral_sub_eq_marchaudCaputoDeriv (γ := r) hγ hγβ hβ hx hf
  have hd2 : HasDerivAt
      (fun y : ℝ ↦ ((y - a) ^ (1 - γ) / Real.Gamma ((1 - γ) + 1)) • f a)
      ((Real.Gamma (1 - γ))⁻¹ • ((x - a) ^ (-γ) • f a)) x := by
    have hxa : 0 < x - a := sub_pos.mpr hx.1
    have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
    have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - γ)) ((1 - γ) * (x - a) ^ (-γ)) x :=
      (((hasDerivAt_id' x).sub_const a).rpow_const (p := 1 - γ)
        (Or.inl hxa.ne')).congr_deriv (by rw [show (1 - γ) - 1 = -γ by ring]; ring)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (1 - γ) / Real.Gamma ((1 - γ) + 1))
        ((Real.Gamma (1 - γ))⁻¹ * (x - a) ^ (-γ)) x :=
      (hpow.div_const (Real.Gamma ((1 - γ) + 1))).congr_deriv
        (by rw [Real.Gamma_add_one h1γ.ne']; field_simp [h1γ.ne', hG.ne'])
    simpa [smul_smul] using hdiv.smul_const (f a)
  have hev : riemannLiouvilleIntegral (1 - γ) a f =ᶠ[𝓝 x] fun y ↦
      riemannLiouvilleIntegral (1 - γ) a (fun t ↦ f t - f a) y +
        ((y - a) ^ (1 - γ) / Real.Gamma ((1 - γ) + 1)) • f a := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hint1 : RiemannLiouvilleIntegrable (1 - γ) a (fun t ↦ f t - f a) y :=
      ContinuousOn.riemannLiouvilleIntegrable h1γ
        ((hf_cont.mono (Icc_subset_Icc_right hy.2.le)).sub continuousOn_const)
    have hint2 : RiemannLiouvilleIntegrable (1 - γ) a (fun _ : ℝ ↦ f a) y :=
      ContinuousOn.riemannLiouvilleIntegrable h1γ continuousOn_const
    have hfun : f = (fun t ↦ f t - f a) + fun _ ↦ f a := funext fun t ↦ (sub_add_cancel _ _).symm
    conv_lhs => rw [hfun]
    rw [riemannLiouvilleIntegral_add hint1 hint2, riemannLiouvilleIntegral_const h1γ hy.1.le]
  rw [marchaudIntervalDeriv_eq_marchaudCaputoDeriv_add hx.1]
  exact (hd1.add hd2).congr_of_eventuallyEq hev

/-- For $0 < \gamma < \beta \le 1$, $f : \mathbb{R} \to E$ $\beta$-Hölder on $[a, b]$, and
$x \in (a, b)$, the Riemann–Liouville fractional derivative $(D_{a^+}^\gamma f)(x)$ equals the
Marchaud fractional derivative $(\mathbf{D}_{a^+}^\gamma f)(x)$. -/
theorem riemannLiouvilleDeriv_eq_marchaudIntervalDeriv
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv γ a f x = marchaudIntervalDeriv γ a f x := by
  rw [riemannLiouvilleDeriv_def]
  exact (hasDerivAt_riemannLiouvilleIntegral_one_sub_of_holderOnWith hγ hγβ hβ hf hx).deriv

end Differentiation

/-! ### Marchaud's Hölder Theorem and Fundamental Theorem of Calculus -/

section HolderRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def marchaudBoundary (γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if a < x then (x - a) ^ (-γ) • f x else 0

private noncomputable def marchaudIntegralPart (γ a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if a < x then ∫ t in Ioo a x, (x - t) ^ (-γ - 1) • (f x - f t) else 0

private lemma marchaudIntervalDeriv_eq_parts (γ a : ℝ) (f : ℝ → E) (x : ℝ) :
    marchaudIntervalDeriv γ a f x =
      (Real.Gamma (1 - γ))⁻¹ •
        (marchaudBoundary γ a f x + γ • marchaudIntegralPart γ a f x) := by
  rw [marchaudIntervalDeriv_def, marchaudBoundary, marchaudIntegralPart]
  split_ifs <;> simp

private lemma holderOnWith_marchaudBoundary
    {γ β : ℝ} {C : ℝ≥0} {a b : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) :
    HolderOnWith (2 * C) ⟨β - γ, by linarith⟩ (marchaudBoundary γ a f) (Icc a b) := by
  have hβγ : 0 < β - γ := sub_pos.mpr hγβ
  refine holderOnWith_of_le hβγ fun x hx y hy hxy ↦ ?_
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt_xy
  · simp [Real.zero_rpow hβγ.ne']
  · have hh : 0 < y - x := sub_pos.mpr hlt_xy
    rcases eq_or_lt_of_le hx.1 with hxa_eq | hax
    · rw [← hxa_eq] at hlt_xy hh ⊢
      have hBy : marchaudBoundary γ a f y = (y - a) ^ (-γ) • f y := by
        simp [marchaudBoundary, hlt_xy]
      have hBx : marchaudBoundary γ a f a = 0 := by simp [marchaudBoundary]
      rw [hBy, hBx, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hh _)]
      have hfy := norm_le_of_holderOnWith_zero hf ha_mem hy hy.1 hfa
      change ‖f y‖ ≤ (C : ℝ) * (y - a) ^ β at hfy
      have h1 : (y - a) ^ (-γ) * ‖f y‖ ≤ (C : ℝ) * (y - a) ^ (β - γ) :=
        calc (y - a) ^ (-γ) * ‖f y‖
            ≤ (y - a) ^ (-γ) * ((C : ℝ) * (y - a) ^ β) := by gcongr
          _ = (C : ℝ) * ((y - a) ^ (-γ) * (y - a) ^ β) := by ring
          _ = (C : ℝ) * (y - a) ^ (β - γ) := by rw [← Real.rpow_add hh]; congr 2; ring
      have hnn : 0 ≤ (C : ℝ) * (y - a) ^ (β - γ) :=
        mul_nonneg C.coe_nonneg (Real.rpow_nonneg hh.le _)
      push_cast; linarith
    · have hay : a < y := hax.trans hlt_xy
      have hxa : 0 < x - a := sub_pos.mpr hax
      have hya_pos : 0 < y - a := sub_pos.mpr hay
      have hBy : marchaudBoundary γ a f y = (y - a) ^ (-γ) • f y := by simp [marchaudBoundary, hay]
      have hBx : marchaudBoundary γ a f x = (x - a) ^ (-γ) • f x := by simp [marchaudBoundary, hax]
      rw [hBy, hBx, show (y - a) ^ (-γ) • f y - (x - a) ^ (-γ) • f x =
        (y - a) ^ (-γ) • (f y - f x) + ((y - a) ^ (-γ) - (x - a) ^ (-γ)) • f x by module]
      have hterm1 : ‖(y - a) ^ (-γ) • (f y - f x)‖ ≤ (C : ℝ) * (y - x) ^ (β - γ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hya_pos _)]
        have hrpow : (y - a) ^ (-γ) ≤ (y - x) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hh (by linarith) (by linarith)
        have hfyx := norm_sub_le_of_holderOnWith hf hy hx
        change ‖f y - f x‖ ≤ (C : ℝ) * |y - x| ^ β at hfyx
        rw [abs_of_pos hh] at hfyx
        calc (y - a) ^ (-γ) * ‖f y - f x‖
            ≤ (y - x) ^ (-γ) * ((C : ℝ) * (y - x) ^ β) :=
              mul_le_mul hrpow hfyx (norm_nonneg _) (Real.rpow_nonneg hh.le _)
          _ = (C : ℝ) * ((y - x) ^ (-γ) * (y - x) ^ β) := by ring
          _ = (C : ℝ) * (y - x) ^ (β - γ) := by rw [← Real.rpow_add hh]; congr 2; ring
      have hterm2 : ‖((y - a) ^ (-γ) - (x - a) ^ (-γ)) • f x‖ ≤
          (C : ℝ) * (y - x) ^ (β - γ) := by
        have hle_pow : (y - a) ^ (-γ) ≤ (x - a) ^ (-γ) :=
          Real.rpow_le_rpow_of_nonpos hxa (by linarith) (by linarith)
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_pow)]
        have hfx := norm_le_of_holderOnWith_zero hf ha_mem hx hx.1 hfa
        change ‖f x‖ ≤ (C : ℝ) * (x - a) ^ β at hfx
        rcases le_or_gt (x - a) (y - x) with hsmall | hlarge
        · calc ((x - a) ^ (-γ) - (y - a) ^ (-γ)) * ‖f x‖
              ≤ (x - a) ^ (-γ) * ((C : ℝ) * (x - a) ^ β) :=
                mul_le_mul (sub_le_self _ (Real.rpow_nonneg hya_pos.le _)) hfx
                  (norm_nonneg _) (Real.rpow_nonneg hxa.le _)
            _ = (C : ℝ) * ((x - a) ^ (-γ) * (x - a) ^ β) := by ring
            _ = (C : ℝ) * (x - a) ^ (β - γ) := by rw [← Real.rpow_add hxa]; congr 2; ring
            _ ≤ (C : ℝ) * (y - x) ^ (β - γ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxa.le hsmall hβγ.le) C.coe_nonneg
        · have hmvt := rpow_neg_sub_le hγ hxa (by linarith : x - a ≤ y - a)
          rw [show (y - a) - (x - a) = y - x by ring] at hmvt
          have hpow_le : (x - a) ^ (β - γ - 1) ≤ (y - x) ^ (β - γ - 1) :=
            Real.rpow_le_rpow_of_nonpos hh hlarge.le (by linarith)
          calc ((x - a) ^ (-γ) - (y - a) ^ (-γ)) * ‖f x‖
              ≤ (γ * (x - a) ^ (-γ - 1) * (y - x)) * ((C : ℝ) * (x - a) ^ β) :=
                mul_le_mul hmvt hfx (norm_nonneg _) (by positivity)
            _ = γ * (C : ℝ) * ((x - a) ^ (-γ - 1) * (x - a) ^ β) * (y - x) := by ring
            _ = γ * (C : ℝ) * (x - a) ^ (β - γ - 1) * (y - x) := by
                rw [← Real.rpow_add hxa]; congr 3; ring
            _ ≤ γ * (C : ℝ) * (y - x) ^ (β - γ - 1) * (y - x) := by gcongr
            _ = γ * ((C : ℝ) * ((y - x) ^ (β - γ - 1) * (y - x) ^ (1 : ℝ))) := by
                rw [Real.rpow_one]; ring
            _ = γ * ((C : ℝ) * (y - x) ^ (β - γ)) := by rw [← Real.rpow_add hh]; congr 3; ring
            _ ≤ 1 * ((C : ℝ) * (y - x) ^ (β - γ)) := by gcongr; linarith
            _ = (C : ℝ) * (y - x) ^ (β - γ) := one_mul _
      push_cast
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma norm_integral_sub_rpow_holder_le
    {γ β : ℝ} {C : ℝ≥0} {a b c z : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b))
    (hcz : c ≤ z) (hsub : Icc c z ⊆ Icc a b) :
    ‖∫ t in Ioo c z, (z - t) ^ (-γ - 1) • (f z - f t)‖ ≤
      (C : ℝ) * (z - c) ^ (β - γ) / (β - γ) := by
  have hβγ : 0 < β - γ := sub_pos.mpr hγβ
  have hdom : IntegrableOn (fun t : ℝ ↦ (C : ℝ) * (z - t) ^ ((β - γ) - 1)) (Ioo c z) :=
    (integrableOn_sub_rpow_Ioo hβγ hcz).const_mul (C : ℝ)
  have hle : ‖∫ t in Ioo c z, (z - t) ^ (-γ - 1) • (f z - f t)‖ ≤
      ∫ t in Ioo c z, (C : ℝ) * (z - t) ^ ((β - γ) - 1) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hzt : 0 < z - t := sub_pos.mpr ht.2
    have hhol := norm_sub_le_of_holderOnWith hf (hsub ⟨hcz, le_rfl⟩)
      (hsub (Ioo_subset_Icc_self ht))
    change ‖f z - f t‖ ≤ (C : ℝ) * |z - t| ^ β at hhol
    rw [abs_of_pos hzt] at hhol
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hzt _)]
    calc (z - t) ^ (-γ - 1) * ‖f z - f t‖
        ≤ (z - t) ^ (-γ - 1) * ((C : ℝ) * (z - t) ^ β) := by gcongr
      _ = (C : ℝ) * ((z - t) ^ (-γ - 1) * (z - t) ^ β) := by ring
      _ = (C : ℝ) * (z - t) ^ ((β - γ) - 1) := by rw [← Real.rpow_add hzt]; congr 2; ring
  rwa [integral_const_mul, integral_sub_rpow_Ioo hβγ hcz, ← mul_div_assoc] at hle

private lemma split_setIntegral_Ioo {a c z : ℝ} {g : ℝ → E}
    (hac : a ≤ c) (hcz : c ≤ z) (hg : IntegrableOn g (Ioo a z)) :
    (∫ t in Ioo a z, g t) = (∫ t in Ioo a c, g t) + ∫ t in Ioo c z, g t := by
  have hg_ioc : IntegrableOn g (Ioc a z) := hg.congr_set_ae Ioo_ae_eq_Ioc.symm
  rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hac hcz,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_ioc.mono_set (Ioc_subset_Ioc_right hcz))
      (hg_ioc.mono_set (Ioc_subset_Ioc_left hac)),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

private lemma holderOnWith_marchaudIntegralPart
    {γ β : ℝ} {C : ℝ≥0} {a b : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) :
    ∃ K : ℝ≥0, HolderOnWith K ⟨β - γ, by linarith⟩ (marchaudIntegralPart γ a f) (Icc a b) := by
  have hβγ : 0 < β - γ := sub_pos.mpr hγβ
  have h1βγ : 0 < 1 - (β - γ) := by linarith
  let K_real : ℝ :=
    (C : ℝ) * (1 / γ + (γ + 1) / (1 - (β - γ)) + (2 ^ (β - γ) + 1) / (β - γ))
  have hK_nn : 0 ≤ K_real := by dsimp only [K_real]; positivity
  refine ⟨⟨K_real, hK_nn⟩, holderOnWith_of_le hβγ fun x hx y hy hxy ↦ ?_⟩
  change ‖marchaudIntegralPart γ a f y - marchaudIntegralPart γ a f x‖ ≤
    K_real * (y - x) ^ (β - γ)
  rcases eq_or_lt_of_le hxy with rfl | hlt_xy
  · simp [Real.zero_rpow hβγ.ne']
  · set h : ℝ := y - x
    have hh : 0 < h := sub_pos.mpr hlt_xy
    have hnonneg_extra : 0 ≤ (C : ℝ) * (1 / γ + (γ + 1) / (1 - (β - γ))) * h ^ (β - γ) := by
      positivity
    rcases le_or_gt (x - a) h with hsmall | hlarge
    · have hψx : ‖marchaudIntegralPart γ a f x‖ ≤ (C : ℝ) * h ^ (β - γ) / (β - γ) := by
        rw [marchaudIntegralPart]
        split_ifs with hax
        · exact (norm_integral_sub_rpow_holder_le hγ hγβ hf hx.1
            (Icc_subset_Icc_right hx.2)).trans (by gcongr)
        · simp only [norm_zero]; positivity
      have hay : a < y := by linarith [hx.1]
      have hya_le : y - a ≤ 2 * h := by linarith
      have hψy : ‖marchaudIntegralPart γ a f y‖ ≤
          (C : ℝ) * (2 ^ (β - γ) * h ^ (β - γ)) / (β - γ) := by
        rw [marchaudIntegralPart, ite_eq_left_iff.mpr fun hn ↦ absurd hay hn]
        exact (norm_integral_sub_rpow_holder_le hγ hγβ hf hy.1
          (Icc_subset_Icc_right hy.2)).trans
          ((by gcongr : (C : ℝ) * (y - a) ^ (β - γ) / (β - γ) ≤
            (C : ℝ) * (2 * h) ^ (β - γ) / (β - γ)).trans_eq
            (by rw [Real.mul_rpow zero_le_two hh.le]))
      have htail_eq : (C : ℝ) * (2 ^ (β - γ) * h ^ (β - γ)) / (β - γ) +
          (C : ℝ) * h ^ (β - γ) / (β - γ) =
          (C : ℝ) * ((2 ^ (β - γ) + 1) / (β - γ)) * h ^ (β - γ) := by ring
      have hk_split : K_real * h ^ (β - γ) =
          (C : ℝ) * (1 / γ + (γ + 1) / (1 - (β - γ))) * h ^ (β - γ) +
            (C : ℝ) * ((2 ^ (β - γ) + 1) / (β - γ)) * h ^ (β - γ) := by
        dsimp only [K_real]; ring
      exact (norm_sub_le _ _).trans
        ((add_le_add hψy hψx).trans (by rw [htail_eq, hk_split]; linarith))
    · set c : ℝ := x - h
      have hac : a < c := by dsimp only [c]; linarith
      have hcx : c < x := by dsimp only [c]; linarith
      have hcy : c < y := hcx.trans hlt_xy
      have hax : a < x := hac.trans hcx
      have hay : a < y := hac.trans hcy
      let Gy : ℝ → E := fun t ↦ (y - t) ^ (-γ - 1) • (f y - f t)
      let Gx : ℝ → E := fun t ↦ (x - t) ^ (-γ - 1) • (f x - f t)
      have hGy_int : IntegrableOn Gy (Ioo a y) :=
        marchaudIntervalDeriv_integrableOn hγ hγβ hf ⟨hay, hy.2⟩
      have hGx_int : IntegrableOn Gx (Ioo a x) :=
        marchaudIntervalDeriv_integrableOn hγ hγβ hf ⟨hax, hx.2⟩
      rw [marchaudIntegralPart, marchaudIntegralPart,
        ite_eq_left_iff.mpr fun hn ↦ absurd hay hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hax hn,
        split_setIntegral_Ioo hac.le hcy.le hGy_int,
        split_setIntegral_Ioo hac.le hcx.le hGx_int]
      have hmain_sub : (∫ t in Ioo a c, Gy t) - (∫ t in Ioo a c, Gx t) =
          ∫ t in Ioo a c, (Gy t - Gx t) :=
        (integral_sub (hGy_int.mono_set (Ioo_subset_Ioo_right hcy.le))
          (hGx_int.mono_set (Ioo_subset_Ioo_right hcx.le))).symm
      rw [show ((∫ t in Ioo a c, Gy t) + ∫ t in Ioo c y, Gy t) -
          ((∫ t in Ioo a c, Gx t) + ∫ t in Ioo c x, Gx t) =
          (∫ t in Ioo a c, (Gy t - Gx t)) + (∫ t in Ioo c y, Gy t) - ∫ t in Ioo c x, Gx t by
        rw [← hmain_sub]; abel]
      have htail_y : ‖∫ t in Ioo c y, Gy t‖ ≤
          (C : ℝ) * (2 ^ (β - γ) * h ^ (β - γ)) / (β - γ) := by
        have hyc : y - c = 2 * h := by dsimp only [c, h]; ring
        exact (norm_integral_sub_rpow_holder_le hγ hγβ hf hcy.le
          (Icc_subset_Icc hac.le hy.2)).trans_eq
          (by rw [hyc, Real.mul_rpow zero_le_two hh.le])
      have htail_x : ‖∫ t in Ioo c x, Gx t‖ ≤ (C : ℝ) * h ^ (β - γ) / (β - γ) := by
        have hxc : x - c = h := by dsimp only [c]; ring
        exact (norm_integral_sub_rpow_holder_le hγ hγβ hf hcx.le
          (Icc_subset_Icc hac.le hx.2)).trans_eq (by rw [hxc])
      have hdom_ac : IntegrableOn
          (fun t : ℝ ↦ (C : ℝ) * h ^ β * (x - t) ^ (-γ - 1) +
            (C : ℝ) * (γ + 1) * h * (x - t) ^ (β - γ - 2)) (Ioo a c) :=
        ((integrableOn_sub_rpow_Ioo_subinterval hcx).const_mul _).add
          ((integrableOn_sub_rpow_Ioo_subinterval hcx).const_mul _)
      have hmain_le : ‖∫ t in Ioo a c, (Gy t - Gx t)‖ ≤
          (C : ℝ) * (1 / γ + (γ + 1) / (1 - (β - γ))) * h ^ (β - γ) := by
        have hint_le : ‖∫ t in Ioo a c, (Gy t - Gx t)‖ ≤
            ∫ t in Ioo a c, ((C : ℝ) * h ^ β * (x - t) ^ (-γ - 1) +
              (C : ℝ) * (γ + 1) * h * (x - t) ^ (β - γ - 2)) := by
          refine norm_integral_le_of_norm_le hdom_ac ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hxt : 0 < x - t := sub_pos.mpr (ht.2.trans hcx)
          have hyt : 0 < y - t := sub_pos.mpr (ht.2.trans hcy)
          have ht_mem : t ∈ Icc a b := ⟨ht.1.le, (ht.2.trans hcx).le.trans hx.2⟩
          rw [show Gy t - Gx t = (y - t) ^ (-γ - 1) • (f y - f x) +
            ((y - t) ^ (-γ - 1) - (x - t) ^ (-γ - 1)) • (f x - f t) by dsimp only [Gy, Gx]; module]
          have hp1 : ‖(y - t) ^ (-γ - 1) • (f y - f x)‖ ≤
              (C : ℝ) * h ^ β * (x - t) ^ (-γ - 1) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hyt _)]
            have hrpow : (y - t) ^ (-γ - 1) ≤ (x - t) ^ (-γ - 1) :=
              Real.rpow_le_rpow_of_nonpos hxt (by linarith) (by linarith)
            have hfyx := norm_sub_le_of_holderOnWith hf hy hx
            change ‖f y - f x‖ ≤ (C : ℝ) * |h| ^ β at hfyx
            rw [abs_of_pos hh] at hfyx
            exact (mul_le_mul hrpow hfyx (norm_nonneg _)
              (Real.rpow_nonneg hxt.le _)).trans_eq (by ring)
          have hp2 : ‖((y - t) ^ (-γ - 1) - (x - t) ^ (-γ - 1)) • (f x - f t)‖ ≤
              (C : ℝ) * (γ + 1) * h * (x - t) ^ (β - γ - 2) := by
            have hle_pow : (y - t) ^ (-γ - 1) ≤ (x - t) ^ (-γ - 1) :=
              Real.rpow_le_rpow_of_nonpos hxt (by linarith) (by linarith)
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_pow)]
            have hmvt := rpow_neg_sub_le (p := γ + 1) (by linarith) hxt
              (by linarith : x - t ≤ y - t)
            rw [show -(γ + 1) = -γ - 1 by ring, show -γ - 1 - 1 = -γ - 2 by ring,
              show (y - t) - (x - t) = h by dsimp only [h]; ring] at hmvt
            have hfxt := norm_sub_le_of_holderOnWith hf hx ht_mem
            change ‖f x - f t‖ ≤ (C : ℝ) * |x - t| ^ β at hfxt
            rw [abs_of_pos hxt] at hfxt
            calc ((x - t) ^ (-γ - 1) - (y - t) ^ (-γ - 1)) * ‖f x - f t‖
                ≤ ((γ + 1) * (x - t) ^ (-γ - 2) * h) * ((C : ℝ) * (x - t) ^ β) :=
                  mul_le_mul hmvt hfxt (norm_nonneg _) (by positivity)
              _ = (C : ℝ) * (γ + 1) * h * ((x - t) ^ (-γ - 2) * (x - t) ^ β) := by ring
              _ = (C : ℝ) * (γ + 1) * h * (x - t) ^ (β - γ - 2) := by
                  rw [← Real.rpow_add hxt]; congr 2; ring
          exact (norm_add_le _ _).trans (add_le_add hp1 hp2)
        have hi1 : (∫ t in Ioo a c, (x - t) ^ (-γ - 1)) ≤ h ^ (-γ) / γ := by
          have hp_ne : -γ - 1 ≠ -1 := fun h0 ↦ hγ.ne' (by linarith)
          rw [integral_sub_rpow_Ioo_subinterval hp_ne hac.le hcx,
            show -γ - 1 + 1 = -γ by ring, show x - c = h by dsimp only [c]; ring,
            show ((x - a) ^ (-γ) - h ^ (-γ)) / (-γ) = (h ^ (-γ) - (x - a) ^ (-γ)) / γ by
              field_simp [hγ.ne']; ring]
          exact div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_pos_of_pos (sub_pos.mpr hax) _).le) hγ.le
        have hi2 : (∫ t in Ioo a c, (x - t) ^ (β - γ - 2)) ≤
            h ^ (β - γ - 1) / (1 - (β - γ)) := by
          have hp_ne : β - γ - 2 ≠ -1 := fun h0 ↦ h1βγ.ne' (by linarith)
          have hden : β - γ - 1 ≠ 0 := fun h0 ↦ h1βγ.ne' (by linarith)
          rw [integral_sub_rpow_Ioo_subinterval hp_ne hac.le hcx,
            show β - γ - 2 + 1 = β - γ - 1 by ring, show x - c = h by dsimp only [c]; ring,
            show ((x - a) ^ (β - γ - 1) - h ^ (β - γ - 1)) / (β - γ - 1) =
              (h ^ (β - γ - 1) - (x - a) ^ (β - γ - 1)) / (1 - (β - γ)) by
              field_simp [hden, h1βγ.ne']; ring]
          exact div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_pos_of_pos (sub_pos.mpr hax) _).le) h1βγ.le
        rw [integral_add ((integrableOn_sub_rpow_Ioo_subinterval hcx).const_mul _)
          ((integrableOn_sub_rpow_Ioo_subinterval hcx).const_mul _),
          integral_const_mul, integral_const_mul] at hint_le
        have hb1 : (C : ℝ) * h ^ β * ∫ t in Ioo a c, (x - t) ^ (-γ - 1) ≤
            (C : ℝ) * (1 / γ) * h ^ (β - γ) :=
          (mul_le_mul_of_nonneg_left hi1 (by positivity)).trans_eq
            (by rw [show (C : ℝ) * h ^ β * (h ^ (-γ) / γ) =
              (C : ℝ) * (1 / γ) * (h ^ β * h ^ (-γ)) by ring, ← Real.rpow_add hh]; rfl)
        have hb2 : (C : ℝ) * (γ + 1) * h * ∫ t in Ioo a c, (x - t) ^ (β - γ - 2) ≤
            (C : ℝ) * ((γ + 1) / (1 - (β - γ))) * h ^ (β - γ) :=
          (mul_le_mul_of_nonneg_left hi2 (by positivity)).trans_eq
            (by rw [show (C : ℝ) * (γ + 1) * h * (h ^ (β - γ - 1) / (1 - (β - γ))) =
              (C : ℝ) * ((γ + 1) / (1 - (β - γ))) * (h ^ (1 : ℝ) * h ^ (β - γ - 1)) by
              rw [Real.rpow_one]; ring, ← Real.rpow_add hh,
              show (1 : ℝ) + (β - γ - 1) = β - γ by ring])
        linarith
      calc ‖(∫ t in Ioo a c, (Gy t - Gx t)) + (∫ t in Ioo c y, Gy t) - ∫ t in Ioo c x, Gx t‖
          ≤ ‖(∫ t in Ioo a c, (Gy t - Gx t)) + ∫ t in Ioo c y, Gy t‖ +
              ‖∫ t in Ioo c x, Gx t‖ := norm_sub_le _ _
        _ ≤ ‖∫ t in Ioo a c, (Gy t - Gx t)‖ + ‖∫ t in Ioo c y, Gy t‖ +
              ‖∫ t in Ioo c x, Gx t‖ := by gcongr; exact norm_add_le _ _
        _ ≤ (C : ℝ) * (1 / γ + (γ + 1) / (1 - (β - γ))) * h ^ (β - γ) +
              (C : ℝ) * (2 ^ (β - γ) * h ^ (β - γ)) / (β - γ) +
              (C : ℝ) * h ^ (β - γ) / (β - γ) := add_le_add (add_le_add hmain_le htail_y) htail_x
        _ = K_real * h ^ (β - γ) := by dsimp only [K_real]; ring

/-- **Marchaud's Hölder regularity theorem**: if $0 < \gamma < \beta \le 1$ and
$f : \mathbb{R} \to E$ is $\beta$-Hölder on $[a, b]$ with $f(a) = 0$, then
$\mathbf{D}_{a^+}^\gamma f$ is $(\beta - \gamma)$-Hölder on $[a, b]$. -/
theorem holderOnWith_marchaudIntervalDeriv
    {γ β : ℝ} {C : ℝ≥0} {a b : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) :
    ∃ K : ℝ≥0, HolderOnWith K ⟨β - γ, by linarith⟩ (marchaudIntervalDeriv γ a f) (Icc a b) := by
  have hB := holderOnWith_marchaudBoundary hγ hγβ hβ hf hfa
  obtain ⟨K₂, hI⟩ := holderOnWith_marchaudIntegralPart hγ hγβ hβ hf
  have htot := holderOnWith_const_smul (Real.Gamma (1 - γ))⁻¹
    (holderOnWith_add hB (holderOnWith_const_smul γ hI))
  have hfun : marchaudIntervalDeriv γ a f = fun x ↦ (Real.Gamma (1 - γ))⁻¹ •
      ((marchaudBoundary γ a f + fun t ↦ γ • marchaudIntegralPart γ a f t) x) :=
    funext (marchaudIntervalDeriv_eq_parts γ a f)
  rw [hfun]
  exact ⟨_, htot⟩

/-- Continuity of `MeasureTheory.marchaudIntervalDeriv` on $[a, b]$ for $\beta$-Hölder functions
vanishing at $a$ ($0 < \gamma < \beta \le 1$). -/
theorem continuousOn_marchaudIntervalDeriv
    {γ β : ℝ} {C : ℝ≥0} {a b : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) :
    ContinuousOn (marchaudIntervalDeriv γ a f) (Icc a b) := by
  obtain ⟨K, hK⟩ := holderOnWith_marchaudIntervalDeriv hγ hγβ hβ hf hfa
  exact hK.continuousOn (by exact_mod_cast sub_pos.mpr hγβ)

/-- Uniform norm bound on `MeasureTheory.marchaudIntervalDeriv` over $[a, b]$ for $\beta$-Hölder
functions vanishing at $a$ ($0 < \gamma < \beta \le 1$). -/
theorem exists_norm_marchaudIntervalDeriv_le
    {γ β : ℝ} {C : ℝ≥0} {a b : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) :
    ∃ M ≥ 0, ∀ x ∈ Icc a b, ‖marchaudIntervalDeriv γ a f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_marchaudIntervalDeriv hγ hγβ hβ hf hfa)
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩

/-- **Fundamental theorem of calculus for the Marchaud derivative**: on a real Banach space $E$,
for $0 < \gamma < \beta \le 1$, $f : \mathbb{R} \to E$ $\beta$-Hölder on $[a, b]$, and
$x \in [a, b]$, $\int_a^x (\mathbf{D}_{a^+}^\gamma f)(t)\,\mathrm{d}t =
(I_{a^+}^{1 - \gamma} f)(x)$. -/
theorem integral_marchaudIntervalDeriv_eq_riemannLiouvilleIntegral [CompleteSpace E]
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hx : x ∈ Icc a b) :
    ∫ t in Ioo a x, marchaudIntervalDeriv γ a f t = riemannLiouvilleIntegral (1 - γ) a f x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · have h1γ : 0 < 1 - γ := by linarith
    have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn (by exact_mod_cast hγ.trans hγβ)
    let f₀ : ℝ → E := fun s ↦ f s - f a
    have hf₀ : HolderOnWith C ⟨β, by linarith⟩ f₀ (Icc a b) := fun u hu v hv ↦ by
      simpa [f₀, sub_sub_sub_cancel_right] using hf u hu v hv
    have hg₀_int : IntegrableOn (marchaudIntervalDeriv γ a f₀) (Ioo a x) :=
      ((continuousOn_marchaudIntervalDeriv hγ hγβ hβ hf₀ (sub_self _)).mono
        (Icc_subset_Icc_right hx.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpow_int : IntegrableOn
        (fun t : ℝ ↦ (Real.Gamma (1 - γ))⁻¹ • ((t - a) ^ (-γ) • f a)) (Ioo a x) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-γ)) volume 0 (x - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - a) ^ (-γ)) volume a x := by
        simpa [sub_self] using h0.comp_sub_right a
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mp h1).smul_const
        (f a)).smul (Real.Gamma (1 - γ))⁻¹
    have hg_int : IntervalIntegrable (marchaudIntervalDeriv γ a f) volume a x := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr ?_
      refine (hg₀_int.add hpow_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have hcap : marchaudCaputoDeriv γ a f₀ t = marchaudCaputoDeriv γ a f t := by
        rw [marchaudCaputoDeriv_def, marchaudCaputoDeriv_def, marchaudCaputoRaw_def,
          marchaudCaputoRaw_def]
        split_ifs <;> simp [f₀, sub_sub_sub_cancel_right]
      simp only [Pi.add_apply]
      rw [marchaudIntervalDeriv_eq_marchaudCaputoDeriv_of_eq_zero (f :=
        f₀) (sub_self (f a)) t, hcap,
        ← marchaudIntervalDeriv_eq_marchaudCaputoDeriv_add ht.1]
    have hF_cont : ContinuousOn (riemannLiouvilleIntegral (1 - γ) a f) (Icc a x) :=
      continuousOn_riemannLiouvilleIntegral h1γ hx.1 (hf_cont.mono (Icc_subset_Icc_right hx.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hF_cont
      (fun t ht ↦ hasDerivAt_riemannLiouvilleIntegral_one_sub_of_holderOnWith hγ hγβ hβ hf
        ⟨ht.1, ht.2.trans_le hx.2⟩) hg_int
    rwa [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
      riemannLiouvilleIntegral_same, sub_zero] at hftc

end HolderRegularity

/-! ### Inversion of the Riemann–Liouville Integral on Hölder Spaces -/

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn' {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in Ioo a y, f t) (f x) x := by
  obtain ⟨fext, hfext, hfext_eq⟩ :=
    exists_continuous_extension_Icc (hx.1.le.trans hx.2.le) hf
  have hderiv : HasDerivAt (fun y ↦ ∫ t in a..y, fext t) (fext x) x :=
    intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable a x)
      hfext.aestronglyMeasurable.stronglyMeasurableAtFilter hfext.continuousAt
  rw [hfext_eq (Ioo_subset_Icc_self hx)] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    (hfext_eq ⟨ht.1.le, ht.2.le.trans hy.2.le⟩).symm

/-- **Marchaud inversion of the Riemann–Liouville fractional integral**: on a real Banach space
$E$, if $0 < \gamma < \beta \le 1$ and $f : \mathbb{R} \to E$ is $\beta$-Hölder on $[a, b]$
with $f(a) = 0$, then $(I_{a^+}^\gamma (\mathbf{D}_{a^+}^\gamma f))(x) = f(x)$ for every
$x \in [a, b]$. -/
theorem riemannLiouvilleIntegral_marchaudIntervalDeriv_eq
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral γ a (marchaudIntervalDeriv γ a f) x = f x := by
  let g : ℝ → E := marchaudIntervalDeriv γ a f
  let H : ℝ → E := riemannLiouvilleIntegral γ a g
  have hab : a ≤ b := hx.1.trans hx.2
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_marchaudIntervalDeriv hγ hγβ hβ hf hfa
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn (by exact_mod_cast hγ.trans hγβ)
  have hH_cont : ContinuousOn H (Icc a b) := continuousOn_riemannLiouvilleIntegral hγ hab hg_cont
  have hint_eq : ∀ z ∈ Icc a b, ∫ t in Ioo a z, H t = ∫ t in Ioo a z, f t := fun z hz ↦ by
    have hcongr : riemannLiouvilleIntegral γ a (riemannLiouvilleIntegral 1 a g) z =
        riemannLiouvilleIntegral γ a (riemannLiouvilleIntegral (1 - γ) a f) z :=
      riemannLiouvilleIntegral_congr fun y hy ↦ by
        rw [riemannLiouvilleIntegral_one]
        exact integral_marchaudIntervalDeriv_eq_riemannLiouvilleIntegral hγ hγβ hβ hf
          ⟨hy.1.le, hy.2.le.trans hz.2⟩
    calc ∫ t in Ioo a z, H t
        = riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral γ a g) z :=
          (riemannLiouvilleIntegral_one a H z).symm
      _ = riemannLiouvilleIntegral (1 + γ) a g z :=
          riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hγ hg_cont hz
      _ = riemannLiouvilleIntegral (γ + 1) a g z := by rw [add_comm]
      _ = riemannLiouvilleIntegral γ a (riemannLiouvilleIntegral 1 a g) z :=
          (riemannLiouvilleIntegral_riemannLiouvilleIntegral hγ one_pos hg_cont hz).symm
      _ = riemannLiouvilleIntegral γ a (riemannLiouvilleIntegral (1 - γ) a f) z := hcongr
      _ = riemannLiouvilleIntegral (γ + (1 - γ)) a f z :=
          riemannLiouvilleIntegral_riemannLiouvilleIntegral hγ (by linarith) hf_cont hz
      _ = riemannLiouvilleIntegral 1 a f z := by rw [add_sub_cancel]
      _ = ∫ t in Ioo a z, f t := riemannLiouvilleIntegral_one a f z
  have hIoo_eq : ∀ y ∈ Ioo a b, H y = f y := fun y hy ↦ by
    have hdH := hasDerivAt_setIntegral_Ioo_of_continuousOn' hH_cont hy
    have hdf := hasDerivAt_setIntegral_Ioo_of_continuousOn' hf_cont hy
    have hev : (fun z ↦ ∫ t in Ioo a z, f t) =ᶠ[𝓝 y] fun z ↦ ∫ t in Ioo a z, H t := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact (hint_eq z (Ioo_subset_Icc_self hz)).symm
    exact (hdH.congr_of_eventuallyEq hev).unique hdf
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [hfa]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · have hne : (𝓝[Ioo a x] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hax.ne]; exact ⟨hax.le, le_rfl⟩)
      have htH : Tendsto H (𝓝[Ioo a x] x) (𝓝 (H x)) :=
        (hH_cont x ⟨hax.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have htf : Tendsto f (𝓝[Ioo a x] x) (𝓝 (f x)) :=
        (hf_cont x ⟨hax.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hev : H =ᶠ[𝓝[Ioo a x] x] f := by
        filter_upwards [self_mem_nhdsWithin] with y hy using hIoo_eq y hy
      exact tendsto_nhds_unique (htH.congr' hev) htf
    · exact hIoo_eq x ⟨hax, hxb⟩

/-- Integral representation of $\int_a^x f(t)\,\mathrm{d}t$ in terms of the Marchaud fractional
derivative for $\beta$-Hölder functions vanishing at $a$ ($0 < \gamma < \beta \le 1$). -/
theorem integral_eq_integral_marchaudIntervalDeriv
    {γ β : ℝ} {C : ℝ≥0} {a b x : ℝ} {f : ℝ → E}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1)
    (hf : HolderOnWith C ⟨β, by linarith⟩ f (Icc a b)) (hfa : f a = 0) (hx : x ∈ Icc a b) :
    ∫ t in Ioo a x, f t =
      (Real.Gamma (γ + 1))⁻¹ • ∫ s in Ioo a x, (x - s) ^ γ • marchaudIntervalDeriv γ a f s := by
  let g : ℝ → E := marchaudIntervalDeriv γ a f
  have hg_cont : ContinuousOn g (Icc a b) := continuousOn_marchaudIntervalDeriv hγ hγβ hβ hf hfa
  have hcongr : riemannLiouvilleIntegral 1 a f x =
      riemannLiouvilleIntegral 1 a (riemannLiouvilleIntegral γ a g) x :=
    riemannLiouvilleIntegral_congr fun y hy ↦
      (riemannLiouvilleIntegral_marchaudIntervalDeriv_eq hγ hγβ hβ hf hfa
        ⟨hy.1.le, hy.2.le.trans hx.2⟩).symm
  rw [← riemannLiouvilleIntegral_one, hcongr,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hγ hg_cont hx,
    add_comm 1 γ, riemannLiouvilleIntegral_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
    rw [add_sub_cancel_right, div_eq_inv_mul, smul_smul]

end Inversion

/-! ### Power-Function Evaluation and Boundary-Defect Counterexample -/

section Witnesses

/-- For $\beta \in (0, 1]$, the shifted power function $t \mapsto (t - a)^\beta$ is
$\beta$-Hölder on $[a, b]$ with constant $1$. -/
theorem holderOnWith_sub_rpow {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    HolderOnWith 1 ⟨β, hβ0.le⟩ (fun t : ℝ ↦ (t - a) ^ β) (Icc a b) := by
  refine holderOnWith_of_le hβ0 fun x hx y _ hxy ↦ ?_
  have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hxa (by linarith) hβ0.le)),
    NNReal.coe_one, one_mul]
  have hadd := Real.rpow_add_le_add_rpow hxa hyx hβ0.le hβ1
  rw [show (x - a) + (y - x) = y - a by ring] at hadd
  linarith

/-- Explicit evaluation of `MeasureTheory.marchaudIntervalDeriv` on $t \mapsto (t - a)^\beta$ for
$0 < \gamma < \beta \le 1$ and $a < x$. -/
theorem marchaudIntervalDeriv_sub_rpow {γ β a x : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1) (hax : a < x) :
    marchaudIntervalDeriv γ a (fun t : ℝ ↦ (t - a) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β - γ + 1) * (x - a) ^ (β - γ) := by
  have hx_mem : x ∈ Ioo a (x + 1) := ⟨hax, lt_add_one x⟩
  have hhol := holderOnWith_sub_rpow (a := a) (b := x + 1) (hγ.trans hγβ) hβ
  rw [← riemannLiouvilleDeriv_eq_marchaudIntervalDeriv hγ hγβ hβ hhol hx_mem,
    riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - γ) a (fun t : ℝ ↦ (t - a) ^ β) =ᶠ[𝓝 x]
      fun y ↦ Real.Gamma (β + 1) / Real.Gamma ((β - γ + 1) + 1) * (y - a) ^ (β - γ + 1) := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    rw [riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) (mem_Ioi.mp hy),
      show (1 - γ) + β + 1 = (β - γ + 1) + 1 by ring,
      show (1 - γ) + β = β - γ + 1 by ring]
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hp : 0 < β - γ + 1 := by linarith
  have hG : 0 < Real.Gamma (β - γ + 1) := Real.Gamma_pos_of_pos hp
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - a) ^ (β - γ + 1))
      ((β - γ + 1) * (x - a) ^ (β - γ)) x :=
    (((hasDerivAt_id' x).sub_const a).rpow_const (p := β - γ + 1)
      (Or.inl hxa.ne')).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hderiv : HasDerivAt
      (fun y : ℝ ↦ Real.Gamma (β + 1) / Real.Gamma ((β - γ + 1) + 1) * (y - a) ^ (β - γ + 1))
      (Real.Gamma (β + 1) / Real.Gamma (β - γ + 1) * (x - a) ^ (β - γ)) x :=
    (hpow.const_mul _).congr_deriv (by rw [Real.Gamma_add_one hp.ne']; field_simp [hp.ne', hG.ne'])
  exact (hderiv.congr_of_eventuallyEq hev).deriv

/-- Explicit verification of Marchaud inversion on $t \mapsto (t - a)^\beta$ for
$0 < \gamma < \beta \le 1$ and $a \le x$. -/
theorem riemannLiouvilleIntegral_marchaudIntervalDeriv_sub_rpow {γ β a x : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ : β ≤ 1) (hax : a ≤ x) :
    riemannLiouvilleIntegral γ a (marchaudIntervalDeriv γ a (fun t : ℝ ↦ (t - a) ^ β)) x =
      (x - a) ^ β := by
  have hβ0 : 0 < β := hγ.trans hγβ
  have hhol := holderOnWith_sub_rpow (a := a) (b := x) hβ0 hβ
  have hfa : (a - a) ^ β = 0 := by simp [Real.zero_rpow hβ0.ne']
  exact riemannLiouvilleIntegral_marchaudIntervalDeriv_eq hγ hγβ hβ hhol hfa ⟨hax, le_rfl⟩

/-- Explicit evaluation of `MeasureTheory.marchaudIntervalDeriv` on the constant function $1$
anchored at $0$: for $x > 0$, $(\mathbf{D}_{0^+}^\gamma 1)(x) = \Gamma(1 - \gamma)^{-1}
x^{-\gamma}$. -/
theorem marchaudIntervalDeriv_const_one_zero {γ x : ℝ} (hx : 0 < x) :
    marchaudIntervalDeriv γ 0 (fun _ : ℝ ↦ (1 : ℝ)) x = (Real.Gamma (1 - γ))⁻¹ * x ^ (-γ) := by
  rw [marchaudIntervalDeriv_apply_of_lt hx]
  simp [smul_eq_mul]

/-- At the left endpoint $x = 0$, $I_{0^+}^\gamma (\mathbf{D}_{0^+}^\gamma 1)(0) = 0 \neq 1$,
witnessing that the vanishing condition $f(a) = 0$ in
`MeasureTheory.riemannLiouvilleIntegral_marchaudIntervalDeriv_eq` cannot be omitted on $[a, b]$. -/
theorem riemannLiouvilleIntegral_marchaudIntervalDeriv_const_one_zero_at_zero (γ : ℝ) :
    riemannLiouvilleIntegral γ 0 (marchaudIntervalDeriv γ 0 (fun _ : ℝ ↦ (1 : ℝ))) 0 = 0 :=
  riemannLiouvilleIntegral_same γ 0 _

/-- For $0 < \gamma < 1$ and $x > 0$, $I_{0^+}^\gamma (\mathbf{D}_{0^+}^\gamma 1)(x) = 1$, so
$I_{0^+}^\gamma (\mathbf{D}_{0^+}^\gamma 1)$ has a jump discontinuity at $x = 0$ when
$f(0) = 1 \neq 0$. -/
theorem riemannLiouvilleIntegral_marchaudIntervalDeriv_const_one_zero_of_pos {γ x : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hx : 0 < x) :
    riemannLiouvilleIntegral γ 0 (marchaudIntervalDeriv γ 0 (fun _ : ℝ ↦ (1 : ℝ))) x = 1 := by
  have hG : Real.Gamma (1 - γ) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)).ne'
  have hcongr : riemannLiouvilleIntegral γ 0 (marchaudIntervalDeriv γ 0 (fun _ : ℝ ↦ (1 : ℝ))) x =
      riemannLiouvilleIntegral γ 0
        ((Real.Gamma (1 - γ))⁻¹ • fun t : ℝ ↦ (t - 0) ^ (-γ)) x :=
    riemannLiouvilleIntegral_congr fun t ht ↦ by simp [marchaudIntervalDeriv_const_one_zero ht.1]
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow hγ0 (by linarith) hx,
    show -γ + 1 = 1 - γ by ring, show γ + -γ + 1 = 1 by ring, show γ + -γ = 0 by ring,
    Real.Gamma_one, div_one, Real.rpow_zero, mul_one, inv_mul_cancel₀ hG]

end Witnesses

end MeasureTheory
