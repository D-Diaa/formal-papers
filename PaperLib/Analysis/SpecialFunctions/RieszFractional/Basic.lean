module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Symmetric and Asymmetric Riesz–Caputo Fractional Derivatives

Develops the symmetric and asymmetric Riesz–Caputo fractional derivative
$(D_{l_A, l_B}^\alpha f)(x) = \frac{1}{2}\Gamma(2 - \alpha)\bigl(l_A^{\alpha - 1}
({}^C D_{(x - l_A)^+}^\alpha f)(x) - l_B^{\alpha - 1}({}^C D_{(x + l_B)^-}^\alpha f)(x)\bigr)$
on normed and Banach spaces over $\mathbb{R}$, parameterized by fractional order $\alpha$ and
independent left and right nonlocal horizon lengths $l_A, l_B$:

- definition `MeasureTheory.rieszCaputoDeriv`, unfolding `rieszCaputoDeriv_def`, algebraic
  linearity API (`_zero`, `_neg`, `_const_smul`, `_congr`, `_add`, `_sub`, `_finset_sum`), and
  degenerate vanishing (`_of_nonpos`, `_one`);
- integral representation `rieszCaputoDeriv_eq_integral` and Eringen power-law attenuation kernel
  `MeasureTheory.rieszAttenuationKernel` with convolution formula
  `rieszCaputoDeriv_eq_integral_kernel`;
- constant annihilation (`rieszCaputoDeriv_const`), affine frame-invariance identity
  `rieszCaputoDeriv_affine` for $\alpha < 1$, $l_A > 0$, $l_B > 0$, and boundary-vanishing
  sharpness witnesses (`lA = 0` or `lB = 0`);
- boundary-truncation one-sided limits `tendsto_rieszCaputoDeriv_nhdsGT_left` ($l_A \to 0^+$) and
  `tendsto_rieszCaputoDeriv_nhdsGT_right` ($l_B \to 0^+$), and the classical local limit
  `tendsto_rieszCaputoDeriv_nhdsLT_one` as $\alpha \to 1^-$.

## Main declarations

- `MeasureTheory.rieszCaputoDeriv`, `MeasureTheory.rieszCaputoDeriv_def`,
  `MeasureTheory.rieszAttenuationKernel`, `MeasureTheory.rieszAttenuationKernel_def`
- `MeasureTheory.rieszCaputoDeriv_eq_integral`,
  `MeasureTheory.rieszCaputoDeriv_eq_integral_kernel`
- `MeasureTheory.rieszCaputoDeriv_const`, `MeasureTheory.rieszCaputoDeriv_affine`,
  `MeasureTheory.rieszCaputoDeriv_linear`,
  `MeasureTheory.rieszCaputoDeriv_affine_left_zero`,
  `MeasureTheory.rieszCaputoDeriv_affine_right_zero`
- `MeasureTheory.tendsto_rieszCaputoDeriv_nhdsGT_left`,
  `MeasureTheory.tendsto_rieszCaputoDeriv_nhdsGT_right`,
  `MeasureTheory.tendsto_rieszCaputoDeriv_nhdsLT_one`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

/-! ### Definition, Algebraic API, and Attenuation Kernel Representation -/

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric and asymmetric Riesz–Caputo fractional derivative of order $\alpha$ with left and
right horizon lengths $l_A, l_B$ evaluated at $x \in \mathbb{R}$:
$(D_{l_A, l_B}^\alpha f)(x) = \frac{1}{2}\Gamma(2 - \alpha)\bigl(l_A^{\alpha - 1}
({}^C D_{(x - l_A)^+}^\alpha f)(x) - l_B^{\alpha - 1}({}^C D_{(x + l_B)^-}^\alpha f)(x)\bigr)$.
-/
noncomputable def rieszCaputoDeriv (α lA lB : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (1 / 2 * Real.Gamma (2 - α)) •
    (lA ^ (α - 1) • caputoDeriv α (x - lA) f x -
      lB ^ (α - 1) • caputoDerivRightOrder 1 α (x + lB) f x)

/-- Definitional unfolding of `MeasureTheory.rieszCaputoDeriv`. -/
lemma rieszCaputoDeriv_def (α lA lB : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszCaputoDeriv α lA lB f x =
      (1 / 2 * Real.Gamma (2 - α)) •
        (lA ^ (α - 1) • caputoDeriv α (x - lA) f x -
          lB ^ (α - 1) • caputoDerivRightOrder 1 α (x + lB) f x) := by
  rw [rieszCaputoDeriv]

/-- Eringen power-law attenuation kernel associated with the Riesz–Caputo fractional derivative on
$(x - l_A, x + l_B)$. -/
noncomputable def rieszAttenuationKernel (α lA lB x s : ℝ) : ℝ :=
  if s < x then (1 - α) / 2 * lA ^ (α - 1) * (x - s) ^ (-α)
  else if x < s then (1 - α) / 2 * lB ^ (α - 1) * (s - x) ^ (-α)
  else 0

/-- Definitional unfolding of `MeasureTheory.rieszAttenuationKernel`. -/
lemma rieszAttenuationKernel_def (α lA lB x s : ℝ) :
    rieszAttenuationKernel α lA lB x s =
      if s < x then (1 - α) / 2 * lA ^ (α - 1) * (x - s) ^ (-α)
      else if x < s then (1 - α) / 2 * lB ^ (α - 1) * (s - x) ^ (-α)
      else 0 := by
  rw [rieszAttenuationKernel]

@[simp, grind =] theorem rieszAttenuationKernel_of_lt {α lA lB x s : ℝ} (h : s < x) :
    rieszAttenuationKernel α lA lB x s = (1 - α) / 2 * lA ^ (α - 1) * (x - s) ^ (-α) := by
  simp [rieszAttenuationKernel_def, h]

@[simp, grind =] theorem rieszAttenuationKernel_of_gt {α lA lB x s : ℝ} (h : x < s) :
    rieszAttenuationKernel α lA lB x s = (1 - α) / 2 * lB ^ (α - 1) * (s - x) ^ (-α) := by
  simp [rieszAttenuationKernel_def, h, not_lt_of_gt h]

@[simp, grind =] theorem rieszAttenuationKernel_self (α lA lB x : ℝ) :
    rieszAttenuationKernel α lA lB x x = 0 := by
  simp [rieszAttenuationKernel_def]

/-- Nonnegativity of `rieszAttenuationKernel` for $\alpha \le 1$ and $l_A, l_B \ge 0$. -/
theorem rieszAttenuationKernel_nonneg {α lA lB x s : ℝ}
    (hα : α ≤ 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB) :
    0 ≤ rieszAttenuationKernel α lA lB x s := by
  rw [rieszAttenuationKernel_def]
  split_ifs with h1 h2
  · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
    have hxs : 0 ≤ x - s := (sub_pos.mpr h1).le
    exact mul_nonneg (mul_nonneg (div_nonneg h1α (by norm_num)) (Real.rpow_nonneg hlA _))
      (Real.rpow_nonneg hxs _)
  · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα
    have hsx : 0 ≤ s - x := (sub_pos.mpr h2).le
    exact mul_nonneg (mul_nonneg (div_nonneg h1α (by norm_num)) (Real.rpow_nonneg hlB _))
      (Real.rpow_nonneg hsx _)
  · exact le_rfl

@[simp, grind =] theorem rieszCaputoDeriv_zero (α lA lB x : ℝ) :
    rieszCaputoDeriv α lA lB (0 : ℝ → E) x = 0 := by
  rw [rieszCaputoDeriv_def, ← caputoDerivOrder_one, caputoDerivOrder_zero,
    caputoDerivRightOrder_zero]
  simp

@[simp, grind =] theorem rieszCaputoDeriv_neg (α lA lB : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (-f) x = -rieszCaputoDeriv α lA lB f x := by
  simp only [rieszCaputoDeriv_def, ← caputoDerivOrder_one, caputoDerivOrder_neg,
    caputoDerivRightOrder_neg]
  module

@[simp, grind =] theorem rieszCaputoDeriv_const_smul (α lA lB c : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (c • f) x = c • rieszCaputoDeriv α lA lB f x := by
  simp only [rieszCaputoDeriv_def, ← caputoDerivOrder_one, caputoDerivOrder_const_smul,
    caputoDerivRightOrder_smul, smul_sub, smul_comm _ c]

/-- Whenever $l_A \le 0$ and $l_B \le 0$, `rieszCaputoDeriv α lA lB f x = 0`. -/
theorem rieszCaputoDeriv_of_nonpos {α lA lB : ℝ} (hlA : lA ≤ 0) (hlB : lB ≤ 0)
    (f : ℝ → E) (x : ℝ) : rieszCaputoDeriv α lA lB f x = 0 := by
  rw [rieszCaputoDeriv_def, ← caputoDerivOrder_one,
    caputoDerivOrder_of_le (by linarith : x ≤ x - lA),
    caputoDerivRightOrder_of_le (by linarith : x + lB ≤ x)]
  simp

/-- At the classical integer order $\alpha = 1$, the totalized Bochner kernel vanishes via
$\Gamma(0) = 0$. -/
@[simp, grind =] theorem rieszCaputoDeriv_one (lA lB : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszCaputoDeriv 1 lA lB f x = 0 := by
  rw [rieszCaputoDeriv_def, ← caputoDerivOrder_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    caputoDerivOrder_self, caputoDerivRightOrder_def, sub_self,
    riemannLiouvilleIntegralRight_def]
  simp

/-- `rieszCaputoDeriv α lA lB f x` depends only on `f` on $(x - l_A, x)$ and $(x, x + l_B)$. -/
theorem rieszCaputoDeriv_congr {α lA lB x : ℝ} {f g : ℝ → E}
    (hL : EqOn f g (Ioo (x - lA) x)) (hR : EqOn f g (Ioo x (x + lB))) :
    rieszCaputoDeriv α lA lB f x = rieszCaputoDeriv α lA lB g x := by
  simp only [rieszCaputoDeriv_def, ← caputoDerivOrder_one, caputoDerivOrder_congr hL,
    caputoDerivRightOrder_congr hR]

/-- For nonnegative horizons $l_A, l_B \ge 0$, `rieszCaputoDeriv α lA lB f x` depends only on the
values of `f` on $(x - l_A, x + l_B)$. -/
theorem rieszCaputoDeriv_congr_Ioo {α lA lB x : ℝ} {f g : ℝ → E}
    (hlA : 0 ≤ lA) (hlB : 0 ≤ lB) (h : EqOn f g (Ioo (x - lA) (x + lB))) :
    rieszCaputoDeriv α lA lB f x = rieszCaputoDeriv α lA lB g x :=
  rieszCaputoDeriv_congr
    (h.mono (Ioo_subset_Ioo_right (by linarith)))
    (h.mono (Ioo_subset_Ioo_left (by linarith)))

private lemma gamma_two_sub_div_one_sub {α : ℝ} (hα : α < 1) :
    Real.Gamma (2 - α) / Real.Gamma (1 - α) = 1 - α := by
  have h1α : (1 : ℝ) - α ≠ 0 := by linarith
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α, mul_div_cancel_right₀ _ hG]

/-- Exact integral representation of `rieszCaputoDeriv` for $\alpha < 1$:
$(D_{l_A, l_B}^\alpha f)(x) = \frac{1 - \alpha}{2}\bigl(l_A^{\alpha - 1}
\int_{(x - l_A, x)} (x - s)^{-\alpha} f'(s)\,\mathrm{d}s + l_B^{\alpha - 1}
\int_{(x, x + l_B)} (s - x)^{-\alpha} f'(s)\,\mathrm{d}s\bigr)$. -/
theorem rieszCaputoDeriv_eq_integral {α : ℝ} (hα : α < 1) (lA lB : ℝ) (f : ℝ → E) (x : ℝ) :
    rieszCaputoDeriv α lA lB f x =
      ((1 - α) / 2) •
        (lA ^ (α - 1) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s) +
          lB ^ (α - 1) • (∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s)) := by
  have hL : caputoDeriv α (x - lA) f x =
      (Real.Gamma (1 - α))⁻¹ • ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_smul, show (1 - α) - 1 = -α by ring, div_eq_inv_mul, mul_comm]
  have hR : caputoDerivRightOrder 1 α (x + lB) f x =
      -((Real.Gamma (1 - α))⁻¹ • ∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s) := by
    rw [caputoDerivRightOrder_def, Nat.cast_one, pow_one, iteratedDeriv_one,
      riemannLiouvilleIntegralRight_def]
    simp only [neg_one_smul]
    congr 1
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_smul, show (1 - α) - 1 = -α by ring, div_eq_inv_mul, mul_comm]
  have hcoeff : (1 / 2 * Real.Gamma (2 - α)) * (Real.Gamma (1 - α))⁻¹ = (1 - α) / 2 := by
    rw [mul_assoc, ← div_eq_mul_inv, gamma_two_sub_div_one_sub hα]
    ring
  rw [rieszCaputoDeriv_def, hL, hR, smul_neg, sub_neg_eq_add, smul_comm (lA ^ _),
    smul_comm (lB ^ _), ← smul_add, smul_smul, hcoeff]

/-- Additivity of `rieszCaputoDeriv` under differentiability on the open left and right horizons
and left/right Riemann–Liouville integrability of the derivatives. -/
theorem rieszCaputoDeriv_add {α lA lB x : ℝ} {f g : ℝ → E}
    (hfd : ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB), DifferentiableAt ℝ f t)
    (hgd : ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB), DifferentiableAt ℝ g t)
    (hfL : RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv f) x)
    (hgL : RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv g) x)
    (hfR : RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv f) x)
    (hgR : RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv g) x) :
    rieszCaputoDeriv α lA lB (f + g) x =
      rieszCaputoDeriv α lA lB f x + rieszCaputoDeriv α lA lB g x := by
  have hL : caputoDeriv α (x - lA) (f + g) x =
      caputoDeriv α (x - lA) f x + caputoDeriv α (x - lA) g x := by
    rw [caputoDeriv_def, caputoDeriv_def, caputoDeriv_def, ← riemannLiouvilleIntegral_add hfL hgL]
    refine riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    exact deriv_add (hfd t (Or.inl ht)) (hgd t (Or.inl ht))
  have hR : caputoDerivRightOrder 1 α (x + lB) (f + g) x =
      caputoDerivRightOrder 1 α (x + lB) f x + caputoDerivRightOrder 1 α (x + lB) g x := by
    simp only [caputoDerivRightOrder_def, Nat.cast_one, pow_one, neg_one_smul, iteratedDeriv_one]
    rw [← neg_add, ← riemannLiouvilleIntegralRight_add hfR hgR]
    congr 1
    refine riemannLiouvilleIntegralRight_congr fun t ht ↦ ?_
    exact deriv_add (hfd t (Or.inr ht)) (hgd t (Or.inr ht))
  simp only [rieszCaputoDeriv_def, hL, hR, smul_add, smul_sub]
  abel

/-- Subtractivity of `rieszCaputoDeriv` under differentiability on the open left and right horizons
and left/right Riemann–Liouville integrability of the derivatives. -/
theorem rieszCaputoDeriv_sub {α lA lB x : ℝ} {f g : ℝ → E}
    (hfd : ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB), DifferentiableAt ℝ f t)
    (hgd : ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB), DifferentiableAt ℝ g t)
    (hfL : RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv f) x)
    (hgL : RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv g) x)
    (hfR : RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv f) x)
    (hgR : RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv g) x) :
    rieszCaputoDeriv α lA lB (f - g) x =
      rieszCaputoDeriv α lA lB f x - rieszCaputoDeriv α lA lB g x := by
  have hsub : f - g = f + (-g) := sub_eq_add_neg f g
  have hnegL : RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv (-g)) x := by
    rw [riemannLiouvilleIntegrable_iff]
    refine ((riemannLiouvilleIntegrable_iff.mp hgL).neg).congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    simp [deriv.neg]
  have hnegR : RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv (-g)) x := by
    rw [riemannLiouvilleIntegrableRight_iff]
    refine ((riemannLiouvilleIntegrableRight_iff.mp hgR).neg).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioo
    simp [deriv.neg]
  rw [hsub, rieszCaputoDeriv_add hfd (fun t ht ↦ (hgd t ht).neg) hfL hnegL hfR hnegR,
    rieszCaputoDeriv_neg, sub_eq_add_neg]

private lemma deriv_continuousOn_riemannLiouvilleIntegrableRight {α x lB : ℝ} {f : ℝ → E}
    (hα : α < 1) (hf : ContinuousOn (deriv f) (Icc x (x + lB))) :
    RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv f) x := by
  rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub (1 - α) 0 (x + lB) (deriv f) x]
  refine ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα) ?_
  refine hf.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

omit [NormedSpace ℝ E] in
private lemma integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι) {S : Set ℝ}
    {g : ι → ℝ → E} (hg : ∀ i ∈ s, IntegrableOn (g i) S) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, g i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun t ↦ ∑ j ∈ insert i s, g j t) = fun t ↦ g i t + ∑ j ∈ s, g j t := by
      ext t; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Finite-sum linearity of `rieszCaputoDeriv` under differentiability on the open left and right
horizons and left/right Riemann–Liouville integrability of the summand derivatives. -/
theorem rieszCaputoDeriv_finset_sum {ι : Type*} (s : Finset ι) {α lA lB x : ℝ}
    {f : ι → ℝ → E}
    (hdiff : ∀ i ∈ s, ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB), DifferentiableAt ℝ (f i) t)
    (hL : ∀ i ∈ s, RiemannLiouvilleIntegrable (1 - α) (x - lA) (deriv (f i)) x)
    (hR : ∀ i ∈ s, RiemannLiouvilleIntegrableRight (1 - α) (x + lB) (deriv (f i)) x) :
    rieszCaputoDeriv α lA lB (fun t ↦ ∑ i ∈ s, f i t) x =
      ∑ i ∈ s, rieszCaputoDeriv α lA lB (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rieszCaputoDeriv_zero α lA lB x
  | insert i s hi ih =>
    have hsum_eq : (fun t ↦ ∑ j ∈ insert i s, f j t) =
        f i + fun t ↦ ∑ j ∈ s, f j t := by
      ext t; simp [Finset.sum_insert hi]
    have hi_diff := hdiff i (Finset.mem_insert_self i s)
    have hs_diff : ∀ t ∈ Ioo (x - lA) x ∪ Ioo x (x + lB),
        DifferentiableAt ℝ (fun t ↦ ∑ j ∈ s, f j t) t := fun t ht ↦
      DifferentiableAt.fun_sum fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj) t ht
    have hs_L : RiemannLiouvilleIntegrable (1 - α) (x - lA)
        (deriv fun t ↦ ∑ j ∈ s, f j t) x := by
      have hcongr : EqOn (deriv fun t ↦ ∑ j ∈ s, f j t) (fun t ↦ ∑ j ∈ s, deriv (f j) t)
          (Ioo (x - lA) x) := fun t ht ↦
        deriv_fun_sum fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj) t (Or.inl ht)
      rw [riemannLiouvilleIntegrable_iff]
      refine IntegrableOn.congr_fun ?_ (fun t ht ↦ by rw [hcongr ht]) measurableSet_Ioo
      simp only [Finset.smul_sum]
      exact integrableOn_finset_sum_aux s fun j hj ↦
        (riemannLiouvilleIntegrable_iff).mp (hL j (Finset.mem_insert_of_mem hj))
    have hs_R : RiemannLiouvilleIntegrableRight (1 - α) (x + lB)
        (deriv fun t ↦ ∑ j ∈ s, f j t) x := by
      have hcongr : EqOn (deriv fun t ↦ ∑ j ∈ s, f j t) (fun t ↦ ∑ j ∈ s, deriv (f j) t)
          (Ioo x (x + lB)) := fun t ht ↦
        deriv_fun_sum fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj) t (Or.inr ht)
      rw [riemannLiouvilleIntegrableRight_iff]
      refine IntegrableOn.congr_fun ?_ (fun t ht ↦ by rw [hcongr ht]) measurableSet_Ioo
      simp only [Finset.smul_sum]
      exact integrableOn_finset_sum_aux s fun j hj ↦
        (riemannLiouvilleIntegrableRight_iff).mp (hR j (Finset.mem_insert_of_mem hj))
    rw [hsum_eq, rieszCaputoDeriv_add hi_diff hs_diff (hL i (Finset.mem_insert_self i s)) hs_L
      (hR i (Finset.mem_insert_self i s)) hs_R,
      ih (fun j hj ↦ hdiff j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hL j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hR j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi]

/-- Eringen power-law convolution representation: for $\alpha < 1$, $l_A, l_B \ge 0$, and $f'$
continuous on $[x - l_A, x + l_B]$,
$(D_{l_A, l_B}^\alpha f)(x) = \int_{(x - l_A, x + l_B)} K_{\alpha, l_A, l_B}(x, s)\,f'(s)\,
\mathrm{d}s$. -/
theorem rieszCaputoDeriv_eq_integral_kernel {α lA lB x : ℝ} {f : ℝ → E}
    (hα : α < 1) (hlA : 0 ≤ lA) (hlB : 0 ≤ lB)
    (hf : ContinuousOn (deriv f) (Icc (x - lA) (x + lB))) :
    rieszCaputoDeriv α lA lB f x =
      ∫ s in Ioo (x - lA) (x + lB), rieszAttenuationKernel α lA lB x s • deriv f s := by
  have hintL : IntegrableOn (fun s ↦ rieszAttenuationKernel α lA lB x s • deriv f s)
      (Ioo (x - lA) x) := by
    have hrl : IntegrableOn (fun s ↦ ((x - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv f s)
        (Ioo (x - lA) x) :=
      (riemannLiouvilleIntegrable_iff).mp
        (ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα)
          (hf.mono (Icc_subset_Icc_right (by linarith))))
    refine IntegrableOn.congr_fun
      (hrl.smul ((1 - α) / 2 * lA ^ (α - 1) * Real.Gamma (1 - α)))
      (fun s hs ↦ ?_) measurableSet_Ioo
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
    dsimp only [Pi.smul_apply]
    rw [rieszAttenuationKernel_of_lt hs.2, smul_smul, show (1 - α) - 1 = -α by ring]
    congr 1
    field_simp [hG]
  have hintR : IntegrableOn (fun s ↦ rieszAttenuationKernel α lA lB x s • deriv f s)
      (Ioo x (x + lB)) := by
    have hrl : IntegrableOn (fun s ↦ ((s - x) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv f s)
        (Ioo x (x + lB)) :=
      (riemannLiouvilleIntegrableRight_iff).mp
        (deriv_continuousOn_riemannLiouvilleIntegrableRight hα
          (hf.mono (Icc_subset_Icc_left (by linarith))))
    refine IntegrableOn.congr_fun
      (hrl.smul ((1 - α) / 2 * lB ^ (α - 1) * Real.Gamma (1 - α)))
      (fun s hs ↦ ?_) measurableSet_Ioo
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
    dsimp only [Pi.smul_apply]
    rw [rieszAttenuationKernel_of_gt hs.1, smul_smul, show (1 - α) - 1 = -α by ring]
    congr 1
    field_simp [hG]
  have hL_eq : ((1 - α) / 2) • (lA ^ (α - 1) • ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s) =
      ∫ s in Ioo (x - lA) x, rieszAttenuationKernel α lA lB x s • deriv f s := by
    rw [smul_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [rieszAttenuationKernel_of_lt hs.2, smul_smul]
  have hR_eq : ((1 - α) / 2) • (lB ^ (α - 1) • ∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s) =
      ∫ s in Ioo x (x + lB), rieszAttenuationKernel α lA lB x s • deriv f s := by
    rw [smul_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [rieszAttenuationKernel_of_gt hs.1, smul_smul]
  have hae : (Ioo (x - lA) (x + lB) : Set ℝ) =ᵐ[volume]
      Ioo (x - lA) x ∪ Ioo x (x + lB) := by
    change ∀ᵐ s ∂volume, s ∈ Ioo (x - lA) (x + lB) ↔ s ∈ Ioo (x - lA) x ∪ Ioo x (x + lB)
    rw [ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton x)
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo] at hs
    by_contra hne
    have h1 : x - lA < s ∧ s < x + lB ↔ (x - lA < s ∧ s < x) ∨ (x < s ∧ s < x + lB) :=
      ⟨fun h ↦ (lt_or_gt_of_ne hne).elim (fun hl ↦ Or.inl ⟨h.1, hl⟩) (fun hr ↦ Or.inr ⟨hr, h.2⟩),
        fun h ↦ h.elim (fun hl ↦ ⟨hl.1, hl.2.trans_le (by linarith)⟩)
          (fun hr ↦ ⟨(by linarith : x - lA ≤ x).trans_lt hr.1, hr.2⟩)⟩
    exact hs h1
  have hdisj : Disjoint (Ioo (x - lA) x) (Ioo x (x + lB)) :=
    disjoint_left.mpr fun s hs1 hs2 ↦ not_lt_of_gt hs2.1 hs1.2
  rw [rieszCaputoDeriv_eq_integral hα, smul_add, hL_eq, hR_eq,
    ← setIntegral_union hdisj measurableSet_Ioo hintL hintR, setIntegral_congr_set hae]

/-- Constant functions are annihilated unconditionally by `rieszCaputoDeriv`. -/
@[simp] theorem rieszCaputoDeriv_const (α lA lB : ℝ) (c : E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (fun _ ↦ c) x = 0 := by
  rw [rieszCaputoDeriv_def, caputoDeriv_const, caputoDerivRightOrder_const (by omega)]
  simp

end BasicAPI

/-! ### Frame Invariance, Boundary Limits, and Local Recovery as $\alpha \to 1^-$ -/

section BanachProps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma integral_Ioo_sub_rpow_const {α a x : ℝ} (hα : α < 1) (hax : a ≤ x) :
    ∫ s in Ioo a x, (x - s) ^ (-α) = (x - a) ^ (1 - α) / (1 - α) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), show (-α : ℝ) + 1 = 1 - α by ring,
      Real.zero_rpow (sub_pos.mpr hα).ne', sub_zero]

private lemma integral_Ioo_rpow_sub_const {α x b : ℝ} (hα : α < 1) (hxb : x ≤ b) :
    ∫ s in Ioo x b, (s - x) ^ (-α) = (b - x) ^ (1 - α) / (1 - α) := by
  rcases eq_or_lt_of_le hxb with rfl | hlt
  · simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxb,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (-α)) x, sub_self,
      integral_rpow (Or.inl (by linarith)), show (-α : ℝ) + 1 = 1 - α by ring,
      Real.zero_rpow (sub_pos.mpr hα).ne', sub_zero]

private lemma rieszCaputoDeriv_affine_eval {α lA lB : ℝ} (hα : α < 1) (hlA : 0 ≤ lA)
    (hlB : 0 ≤ lB) (c v : E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (fun s ↦ c + s • v) x =
      ((1 / 2 : ℝ) * (lA ^ (α - 1) * lA ^ (1 - α) + lB ^ (α - 1) * lB ^ (1 - α))) • v := by
  have hd : deriv (fun s : ℝ ↦ c + s • v) = fun _ ↦ v := by
    ext s
    exact (((hasDerivAt_id' s).smul_const v).const_add c).congr_deriv (one_smul ℝ v) |>.deriv
  rw [rieszCaputoDeriv_eq_integral hα, hd]
  change ((1 - α) / 2) • (lA ^ (α - 1) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • v) +
    lB ^ (α - 1) • (∫ s in Ioo x (x + lB), (s - x) ^ (-α) • v)) = _
  rw [integral_smul_const (fun s ↦ (x - s) ^ (-α)) v,
    integral_smul_const (fun s ↦ (s - x) ^ (-α)) v,
    integral_Ioo_sub_rpow_const hα (by linarith), integral_Ioo_rpow_sub_const hα (by linarith),
    show x - (x - lA) = lA by ring, show x + lB - x = lB by ring, smul_smul, smul_smul,
    ← add_smul, smul_smul]
  congr 1
  have h1α : (1 : ℝ) - α ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [h1α]

/-- **Frame invariance on affine maps**: for $\alpha < 1$, $l_A > 0$, and $l_B > 0$,
$(D_{l_A, l_B}^\alpha (s \mapsto c + s \cdot v))(x) = v$. -/
theorem rieszCaputoDeriv_affine {α lA lB : ℝ} (hα : α < 1) (hlA : 0 < lA) (hlB : 0 < lB)
    (c v : E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (fun s ↦ c + s • v) x = v := by
  rw [rieszCaputoDeriv_affine_eval hα hlA.le hlB.le,
    ← Real.rpow_add hlA, ← Real.rpow_add hlB, show α - 1 + (1 - α) = 0 by ring,
    Real.rpow_zero]
  norm_num

/-- **Linearity reproduction**: for $\alpha < 1$, $l_A > 0$, and $l_B > 0$,
$(D_{l_A, l_B}^\alpha (s \mapsto s \cdot v))(x) = v$. -/
theorem rieszCaputoDeriv_linear {α lA lB : ℝ} (hα : α < 1) (hlA : 0 < lA) (hlB : 0 < lB)
    (v : E) (x : ℝ) :
    rieszCaputoDeriv α lA lB (fun s ↦ s • v) x = v := by
  simpa using rieszCaputoDeriv_affine hα hlA hlB 0 v x

/-- Sharpness witness for $0 < l_A$: when $l_A = 0$ and $0 < l_B$,
$(D_{0, l_B}^\alpha (s \mapsto c + s \cdot v))(x) = \frac{1}{2} v$ (strictly half of $v$ when
$v \neq 0$). -/
theorem rieszCaputoDeriv_affine_left_zero {α lB : ℝ} (hα : α < 1) (hlB : 0 < lB)
    (c v : E) (x : ℝ) :
    rieszCaputoDeriv α 0 lB (fun s ↦ c + s • v) x = (1 / 2 : ℝ) • v := by
  rw [rieszCaputoDeriv_affine_eval hα le_rfl hlB.le,
    Real.zero_rpow (by linarith : α - 1 ≠ 0), zero_mul, zero_add,
    ← Real.rpow_add hlB, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, mul_one]

/-- Sharpness witness for $0 < l_B$: when $0 < l_A$ and $l_B = 0$,
$(D_{l_A, 0}^\alpha (s \mapsto c + s \cdot v))(x) = \frac{1}{2} v$. -/
theorem rieszCaputoDeriv_affine_right_zero {α lA : ℝ} (hα : α < 1) (hlA : 0 < lA)
    (c v : E) (x : ℝ) :
    rieszCaputoDeriv α lA 0 (fun s ↦ c + s • v) x = (1 / 2 : ℝ) • v := by
  rw [rieszCaputoDeriv_affine_eval hα hlA.le le_rfl,
    Real.zero_rpow (by linarith : α - 1 ≠ 0), zero_mul, add_zero,
    ← Real.rpow_add hlA, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero, mul_one]

private lemma tendsto_left_caputo_horizon_nhdsGT {α r x : ℝ} {g : ℝ → E}
    (hα : α < 1) (hr : 0 < r) (hg : ContinuousOn g (Icc (x - r) x)) :
    Tendsto (fun lA : ℝ ↦ ((1 - α) * lA ^ (α - 1)) • ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g s)
      (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp (hg x ⟨by linarith, le_rfl⟩)
    (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hδ)] with lA hlA
  have hlA_pos : 0 < lA := hlA.1
  have hlA_r : lA < r := hlA.2.trans_le (min_le_left _ _)
  have hlA_δ : lA < δ := hlA.2.trans_le (min_le_right _ _)
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hscale : ((1 - α) * lA ^ (α - 1)) * (lA ^ (1 - α) / (1 - α)) = 1 := by
    rw [mul_div_assoc', mul_assoc, ← Real.rpow_add hlA_pos, show α - 1 + (1 - α) = 0 by ring,
      Real.rpow_zero, mul_one, div_self h1α.ne']
  have hint_g : IntegrableOn (fun s ↦ (x - s) ^ (-α) • g s) (Ioo (x - lA) x) := by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable h1α
      (hg.mono (Icc_subset_Icc_left (by linarith : x - r ≤ x - lA) :
        Icc (x - lA) x ⊆ Icc (x - r) x))
    refine IntegrableOn.congr_fun (((riemannLiouvilleIntegrable_iff).mp hrl).smul
      (Real.Gamma (1 - α))) (fun s _ ↦ ?_) measurableSet_Ioo
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
    dsimp only [Pi.smul_apply]
    rw [smul_smul, show (1 - α) - 1 = -α by ring, mul_div_cancel₀ _ hG]
  have hint_c : IntegrableOn (fun s ↦ (x - s) ^ (-α) • g x) (Ioo (x - lA) x) := by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (a := x - lA) (x := x) h1α
      (continuousOn_const (c := g x))
    refine IntegrableOn.congr_fun (((riemannLiouvilleIntegrable_iff).mp hrl).smul
      (Real.Gamma (1 - α))) (fun s _ ↦ ?_) measurableSet_Ioo
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
    dsimp only [Pi.smul_apply]
    rw [smul_smul, show (1 - α) - 1 = -α by ring, mul_div_cancel₀ _ hG]
  have hgx_eq : ((1 - α) * lA ^ (α - 1)) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g x) = g x := by
    rw [integral_smul_const, integral_Ioo_sub_rpow_const hα (by linarith),
      show x - (x - lA) = lA by ring, smul_smul, hscale, one_smul]
  have hdiff : ((1 - α) * lA ^ (α - 1)) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g s) - g x =
      ((1 - α) * lA ^ (α - 1)) • ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • (g s - g x) := by
    calc ((1 - α) * lA ^ (α - 1)) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g s) - g x
        = ((1 - α) * lA ^ (α - 1)) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g s) -
            ((1 - α) * lA ^ (α - 1)) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g x) := by
          rw [hgx_eq]
      _ = ((1 - α) * lA ^ (α - 1)) •
            ((∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g s) -
              (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • g x)) := (smul_sub _ _ _).symm
      _ = ((1 - α) * lA ^ (α - 1)) •
            ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • (g s - g x) := by
          rw [← integral_sub hint_g hint_c]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ (smul_sub _ (g s) (g x)).symm
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg
    (mul_nonneg h1α.le (Real.rpow_pos_of_pos hlA_pos _).le)]
  have hdom : IntegrableOn (fun s ↦ (ε / 2) * (x - s) ^ (-α)) (Ioo (x - lA) x) := by
    have hrl := ContinuousOn.riemannLiouvilleIntegrable (a := x - lA) (x := x) h1α
      (continuousOn_const (c := ε / 2))
    refine IntegrableOn.congr_fun (((riemannLiouvilleIntegrable_iff).mp hrl).smul
      (Real.Gamma (1 - α))) (fun s _ ↦ ?_) measurableSet_Ioo
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
    dsimp only [Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul, show (1 - α) - 1 = -α by ring]
    field_simp [hG]
  have hle : ‖∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • (g s - g x)‖ ≤
      (ε / 2) * (lA ^ (1 - α) / (1 - α)) := by
    calc ‖∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • (g s - g x)‖
        ≤ ∫ s in Ioo (x - lA) x, (ε / 2) * (x - s) ^ (-α) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hxs : 0 < x - s := sub_pos.mpr hs.2
          have hdist : dist s x < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
            linarith [hs.1]
          have hgs : ‖g s - g x‖ ≤ ε / 2 := by
            rw [← dist_eq_norm]
            exact (hδ_spec ⟨by linarith [hs.1, hlA_r], hs.2.le⟩ hdist).le
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hxs _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right hgs (Real.rpow_pos_of_pos hxs _).le
      _ = (ε / 2) * (lA ^ (1 - α) / (1 - α)) := by
          rw [integral_const_mul, integral_Ioo_sub_rpow_const hα (by linarith),
            show x - (x - lA) = lA by ring]
  calc ((1 - α) * lA ^ (α - 1)) * ‖∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • (g s - g x)‖
      ≤ ((1 - α) * lA ^ (α - 1)) * ((ε / 2) * (lA ^ (1 - α) / (1 - α))) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg h1α.le (Real.rpow_pos_of_pos hlA_pos _).le)
    _ = ε / 2 := by rw [← mul_assoc, mul_comm _ (ε / 2), mul_assoc, hscale, mul_one]
    _ < ε := half_lt_self hε

/-- **Left boundary-truncation limit ($l_A \to 0^+$)**: for $\alpha < 1$ and $f'$ continuous on
$[x - r, x]$ ($r > 0$),
$\lim_{l_A \to 0^+} (D_{l_A, l_B}^\alpha f)(x) = \frac{1}{2} f'(x) +
\frac{1 - \alpha}{2} l_B^{\alpha - 1} \int_{(x, x + l_B)} (s - x)^{-\alpha} f'(s)\,\mathrm{d}s$.
-/
theorem tendsto_rieszCaputoDeriv_nhdsGT_left {α lB r x : ℝ} {f : ℝ → E}
    (hα : α < 1) (hr : 0 < r) (hf : ContinuousOn (deriv f) (Icc (x - r) x)) :
    Tendsto (fun lA ↦ rieszCaputoDeriv α lA lB f x) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • deriv f x +
        ((1 - α) / 2) • (lB ^ (α - 1) • (∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s)))) := by
  have hleft : Tendsto (fun lA : ℝ ↦
      ((1 - α) / 2) • (lA ^ (α - 1) • ∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • deriv f x)) := by
    have h1 := (tendsto_left_caputo_horizon_nhdsGT hα hr hf).const_smul (1 / 2 : ℝ)
    refine h1.congr fun lA ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    ring
  have htot := hleft.add (tendsto_const_nhds (x :=
    ((1 - α) / 2) • (lB ^ (α - 1) • (∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s))))
  refine htot.congr fun lA ↦ ?_
  rw [rieszCaputoDeriv_eq_integral hα, smul_add]

/-- **Right boundary-truncation limit ($l_B \to 0^+$)**: for $\alpha < 1$ and $f'$ continuous on
$[x, x + r]$ ($r > 0$),
$\lim_{l_B \to 0^+} (D_{l_A, l_B}^\alpha f)(x) =
\frac{1 - \alpha}{2} l_A^{\alpha - 1} \int_{(x - l_A, x)} (x - s)^{-\alpha} f'(s)\,\mathrm{d}s +
\frac{1}{2} f'(x)$. -/
theorem tendsto_rieszCaputoDeriv_nhdsGT_right {α lA r x : ℝ} {f : ℝ → E}
    (hα : α < 1) (hr : 0 < r) (hf : ContinuousOn (deriv f) (Icc x (x + r))) :
    Tendsto (fun lB ↦ rieszCaputoDeriv α lA lB f x) (𝓝[>] 0)
      (𝓝 (((1 - α) / 2) • (lA ^ (α - 1) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s)) +
        (1 / 2 : ℝ) • deriv f x)) := by
  let g : ℝ → E := fun s ↦ -deriv f (2 * x - s)
  have hg : ContinuousOn g (Icc (x - r) x) := by
    refine (hf.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_).neg
    change 2 * x - s ∈ Icc x (x + r)
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hleft := (tendsto_left_caputo_horizon_nhdsGT hα hr hg).const_smul (1 / 2 : ℝ)
  have hright : Tendsto (fun lB : ℝ ↦
      ((1 - α) / 2) • (lB ^ (α - 1) • ∫ s in Ioo x (x + lB), (s - x) ^ (-α) • deriv f s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • deriv f x)) := by
    have hgx : g x = -deriv f x := by dsimp [g]; rw [two_mul, add_sub_cancel_right]
    have hneg := hleft.neg
    rw [hgx, smul_neg, neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lB (hlB : 0 < lB)
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ (u - x) ^ (-α) • deriv f u) (2 * x) (a := x - lB) (b := x)
    rw [show 2 * x - x = x by ring, show 2 * x - (x - lB) = x + lB by ring] at hcomp
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : x - lB ≤ x),
      ← intervalIntegral.integral_of_le (by linarith : x ≤ x + lB)]
    have hcongr : ∫ s in (x - lB)..x, (x - s) ^ (-α) • g s =
        -(∫ u in x..(x + lB), (u - x) ^ (-α) • deriv f u) := by
      rw [← hcomp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp [g]
      rw [smul_neg, show 2 * x - s - x = x - s by ring]
    rw [hcongr, smul_neg, smul_neg, neg_neg, smul_smul, smul_smul]
    congr 1
    ring
  have htot := (tendsto_const_nhds (x :=
    ((1 - α) / 2) • (lA ^ (α - 1) • (∫ s in Ioo (x - lA) x, (x - s) ^ (-α) • deriv f s)))).add
    hright
  refine htot.congr fun lB ↦ ?_
  rw [rieszCaputoDeriv_eq_integral hα, smul_add]

omit [CompleteSpace E] in
private lemma deriv_comp_const_sub_eq (c : ℝ) (f : ℝ → E) (s : ℝ) :
    deriv (fun t ↦ f (c - t)) s = -deriv f (c - s) := by
  by_cases hd : DifferentiableAt ℝ f (c - s)
  · have hsub : HasDerivAt (fun t : ℝ ↦ c - t) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub c
    have hcomp : HasDerivAt (fun t ↦ f (c - t)) (-deriv f (c - s)) s := by
      simpa [Function.comp_def, smul_eq_mul, neg_one_smul] using hd.hasDerivAt.scomp s hsub
    exact hcomp.deriv
  · have hnd : ¬DifferentiableAt ℝ (fun t ↦ f (c - t)) s := by
      intro hd2
      have hcs : c - (c - s) = s := sub_sub_cancel c s
      rw [← hcs] at hd2
      have hcomp := hd2.comp (c - s)
        ((differentiable_const c).sub differentiable_id).differentiableAt
      change DifferentiableAt ℝ (fun t ↦ f (c - (c - t))) (c - s) at hcomp
      simp only [sub_sub_cancel] at hcomp
      exact hd hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]

/-- **Classical local limit ($\alpha \to 1^-$)**: for $l_A > 0$, $l_B > 0$, and $f'$ continuous
on $[x - l_A, x + l_B]$,
$\lim_{\alpha \to 1^-} (D_{l_A, l_B}^\alpha f)(x) = f'(x)$. -/
theorem tendsto_rieszCaputoDeriv_nhdsLT_one {lA lB x : ℝ} {f : ℝ → E}
    (hlA : 0 < lA) (hlB : 0 < lB) (hf : ContinuousOn (deriv f) (Icc (x - lA) (x + lB))) :
    Tendsto (fun α ↦ rieszCaputoDeriv α lA lB f x) (𝓝[<] (1 : ℝ)) (𝓝 (deriv f x)) := by
  have hG : Tendsto (fun α : ℝ ↦ Real.Gamma (2 - α)) (𝓝[<] 1) (𝓝 1) := by
    have hcont : ContinuousAt Real.Gamma 1 :=
      (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hsub : Tendsto (fun α : ℝ ↦ (2 : ℝ) - α) (𝓝 1) (𝓝 1) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
        (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
    have h1 := (hcont.tendsto.comp hsub).mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simpa [Function.comp_def, Real.Gamma_one] using h1
  have hrpow_tendsto : ∀ {l : ℝ}, 0 < l →
      Tendsto (fun α : ℝ ↦ l ^ (α - 1)) (𝓝[<] 1) (𝓝 1) := fun {l} hl ↦ by
    have hc : ContinuousAt (fun α : ℝ ↦ l ^ (α - 1)) 1 :=
      ContinuousAt.rpow continuousAt_const (continuousAt_id.sub continuousAt_const) (Or.inl hl.ne')
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
    simpa [sub_self, Real.rpow_zero] using h1
  have hcapL : Tendsto (fun α ↦ caputoDeriv α (x - lA) f x) (𝓝[<] 1) (𝓝 (deriv f x)) :=
    tendsto_caputoDeriv_nhdsLT_one (by linarith) (hf.mono (Icc_subset_Icc_right (by linarith)))
  have hcapR : Tendsto (fun α ↦ caputoDerivRightOrder 1 α (x + lB) f x)
      (𝓝[<] 1) (𝓝 (-deriv f x)) := by
    have heq : ∀ α, caputoDerivRightOrder 1 α (x + lB) f x =
        caputoDeriv α 0 (fun s ↦ f (x + lB - s)) lB := fun α ↦ by
      rw [caputoDerivRightOrder_eq_left_comp_sub 1 α 0 (x + lB) f x, zero_add,
        show x + lB - x = lB by ring, caputoDerivOrder_one]
    simp_rw [heq]
    have hcont_g : ContinuousOn (deriv (fun s ↦ f (x + lB - s))) (Icc 0 lB) := by
      have heq_d : deriv (fun s ↦ f (x + lB - s)) = fun s ↦ -deriv f (x + lB - s) :=
        funext (deriv_comp_const_sub_eq (x + lB) f)
      rw [heq_d]
      refine (hf.comp (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_).neg
      change x + lB - s ∈ Icc (x - lA) (x + lB)
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hlim := tendsto_caputoDeriv_nhdsLT_one hlB hcont_g
    rwa [deriv_comp_const_sub_eq, add_sub_cancel_right] at hlim
  have hmain := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hG).smul
    (((hrpow_tendsto hlA).smul hcapL).sub ((hrpow_tendsto hlB).smul hcapR))
  have hlim_eq : (1 / 2 * (1 : ℝ)) • ((1 : ℝ) • deriv f x - (1 : ℝ) • -deriv f x) = deriv f x := by
    rw [mul_one, one_smul, one_smul, sub_neg_eq_add, ← two_smul ℝ (deriv f x), smul_smul]
    norm_num
  rw [hlim_eq] at hmain
  refine hmain.congr fun α ↦ ?_
  rw [rieszCaputoDeriv_def]

end BanachProps

end MeasureTheory
