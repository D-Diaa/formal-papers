module

public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Basic
public import PaperLib.Analysis.FractionalCalculus.MarchaudCaputo.Equivalence
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Unnormalized Caputo Derivatives, Marchaud Equivalence, and Mixed Time Operators

Develops the unnormalized left-sided Caputo fractional derivative `MeasureTheory.caputoRaw`,
scaled by $\Gamma(1 - \alpha)$ relative to `MeasureTheory.caputoDeriv`, together with its
equivalence with `MeasureTheory.marchaudCaputoRaw`, derivative-of-integral representations,
initial-value defect and minimum non-positivity principles, and mixed fractional–classical time
operators:

1. **Unnormalized Caputo operator**: `MeasureTheory.caputoRaw`, defined by
   `caputoRaw α a f t = Real.Gamma (1 - α) • caputoDeriv α a f t`, with algebraic, locality, and
   integral representations $\int_{(a, t)} (t - \tau)^{-\alpha} f'(\tau)\,\mathrm{d}\tau$ for
   $\alpha < 1$.
2. **Marchaud equivalence and derivative-of-integral bridge**: equality `caputoRaw α a f t =
   marchaudCaputoRaw α a f t` under interior differentiability with upper Lipschitz control or
   $C^1([a, t])$ regularity, and `HasDerivAt` of
   $x \mapsto \int_{(a, x)} (x - \tau)^{-\alpha} (f(\tau) - f(a))\,\mathrm{d}\tau$ on Hölder and
   $C^1$ functions.
3. **Power rule, boundary defect, and extremum non-positivity**: shifted power rule on
   $(t - a)^\beta$, normalized/unnormalized Riemann–Liouville boundary defect formula, and
   non-positivity of `marchaudCaputoRaw` and `caputoRaw` at right-endpoint minima or zeros of
   nonnegative functions.
4. **Mixed fractional–classical time operator**: `MeasureTheory.mixedCaputoDeriv` and
   `MeasureTheory.mixedMarchaudDeriv`, defined as
   $\lambda_1 D_{\mathrm{raw}}^\alpha f(t) + \lambda_2 f'(t)$, with algebraic rules, $C^1$
   equivalence, extremum non-positivity, and explicit power and cutoff examples.

## Main declarations

* `MeasureTheory.caputoRaw`, `MeasureTheory.caputoRaw_def`,
  `MeasureTheory.caputoRaw_eq_integral_deriv`: unnormalized Caputo derivative and its integral
  formula.
* `MeasureTheory.caputoRaw_eq_marchaudCaputoRaw_of_hasDerivAt`,
  `MeasureTheory.caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn`,
  `MeasureTheory.hasDerivAt_integral_sub_eq_marchaudCaputoRaw`,
  `MeasureTheory.hasDerivAt_integral_sub_eq_caputoRaw`: equivalence with `marchaudCaputoRaw` and
  differentiation of the singular difference integral.
* `MeasureTheory.caputoRaw_sub_rpow`,
  `MeasureTheory.riemannLiouvilleDeriv_eq_caputoRaw_div_gamma_add`,
  `MeasureTheory.marchaudCaputoRaw_nonpos_of_le`,
  `MeasureTheory.marchaudCaputoRaw_nonpos_of_nonneg_of_eq_zero`,
  `MeasureTheory.caputoRaw_nonpos_of_le`, `MeasureTheory.caputoRaw_nonpos_of_nonneg_of_eq_zero`:
  power rule, boundary defect, and extremum non-positivity.
* `MeasureTheory.mixedCaputoDeriv`, `MeasureTheory.mixedMarchaudDeriv`,
  `MeasureTheory.mixedCaputoDeriv_eq_mixedMarchaudDeriv_of_contDiffOn`,
  `MeasureTheory.mixedMarchaudDeriv_nonpos_of_le`, `MeasureTheory.mixedCaputoDeriv_nonpos_of_le`:
  mixed fractional–classical operators and extremum non-positivity.
* `MeasureTheory.caputoRaw_one_half_zero_id`, `MeasureTheory.marchaudCaputoRaw_one_half_zero_id`,
  `MeasureTheory.mixedCaputoDeriv_one_half_zero_id`,
  `MeasureTheory.mixedMarchaudDeriv_one_half_zero_id`,
  `MeasureTheory.marchaudCaputoRaw_cutoff_neg`, `MeasureTheory.marchaudCaputoRaw_cutoff_nonpos`,
  `MeasureTheory.mixedCaputoDeriv_sq_sub_one_nonpos`: concrete power and cutoff examples.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace MeasureTheory

/-! ### 1. Unnormalized Caputo Derivative and Basic Algebraic API -/

section CaputoRawBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unnormalized left-sided Caputo fractional derivative of order `α` anchored at `a`:
`Real.Gamma (1 - α) • caputoDeriv α a f t`. For `α < 1`, this equals
`∫ τ in Ioo a t, (t - τ) ^ (-α) • deriv f τ`. -/
noncomputable def caputoRaw (α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  Real.Gamma (1 - α) • caputoDeriv α a f t

/-- Definitional unfolding of `MeasureTheory.caputoRaw`. -/
lemma caputoRaw_def (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRaw α a f t = Real.Gamma (1 - α) • caputoDeriv α a f t := by
  rw [caputoRaw]

/-- Vanishing of `caputoRaw` to the left of the anchor `a`. -/
@[grind =] theorem caputoRaw_of_le {α a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    caputoRaw α a f t = 0 := by
  rw [caputoRaw_def, caputoDeriv_def, riemannLiouvilleIntegral_of_le ht, smul_zero]

@[simp, grind =] theorem caputoRaw_same (α a : ℝ) (f : ℝ → E) :
    caputoRaw α a f a = 0 := caputoRaw_of_le le_rfl f

@[simp, grind =] theorem caputoRaw_zero (α a t : ℝ) :
    caputoRaw α a (0 : ℝ → E) t = 0 := by
  rw [caputoRaw_def, caputoDeriv_def, deriv_zero, riemannLiouvilleIntegral_zero, smul_zero]

@[simp] theorem caputoRaw_const (α a : ℝ) (c : E) (t : ℝ) :
    caputoRaw α a (fun _ ↦ c) t = 0 := by
  rw [caputoRaw_def, caputoDeriv_const, smul_zero]

@[simp, grind =] theorem caputoRaw_neg (α a : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRaw α a (-f) t = -caputoRaw α a f t := by
  rw [caputoRaw_def, caputoRaw_def, caputoDeriv_def, caputoDeriv_def]
  have hd : deriv (-f) = -deriv f := by ext s; exact deriv.neg
  rw [hd, riemannLiouvilleIntegral_neg, smul_neg]

@[simp, grind =] theorem caputoRaw_const_smul (α a c : ℝ) (f : ℝ → E) (t : ℝ) :
    caputoRaw α a (c • f) t = c • caputoRaw α a f t := by
  rw [caputoRaw_def, caputoRaw_def, caputoDeriv_def, caputoDeriv_def]
  have hd : deriv (c • f) = c • deriv f := by
    ext s
    exact deriv_const_smul_field c f
  rw [hd, riemannLiouvilleIntegral_const_smul, smul_comm]

/-- Locality of `caputoRaw` on `(a, t)`. -/
theorem caputoRaw_congr {α a t : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a t)) :
    caputoRaw α a f t = caputoRaw α a g t := by
  rw [caputoRaw_def, caputoRaw_def, caputoDeriv_def, caputoDeriv_def]
  congr 1
  refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
  exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) h).deriv_eq

/-- Additivity of `caputoRaw` under interior differentiability and Riemann–Liouville
integrability of the derivatives. -/
theorem caputoRaw_add {α a t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a t)) (hg_diff : DifferentiableOn ℝ g (Ioo a t))
    (hf_int : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t)
    (hg_int : RiemannLiouvilleIntegrable (1 - α) a (deriv g) t) :
    caputoRaw α a (f + g) t = caputoRaw α a f t + caputoRaw α a g t := by
  rw [caputoRaw_def, caputoRaw_def, caputoRaw_def, caputoDeriv_def, caputoDeriv_def,
    caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) a (deriv (f + g)) t =
      riemannLiouvilleIntegral (1 - α) a (deriv f + deriv g) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦
      deriv_add (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
        (hg_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
  rw [hcongr, riemannLiouvilleIntegral_add hf_int hg_int, smul_add]

/-- Subtractivity of `caputoRaw` under interior differentiability and Riemann–Liouville
integrability of the derivatives. -/
theorem caputoRaw_sub {α a t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a t)) (hg_diff : DifferentiableOn ℝ g (Ioo a t))
    (hf_int : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t)
    (hg_int : RiemannLiouvilleIntegrable (1 - α) a (deriv g) t) :
    caputoRaw α a (f - g) t = caputoRaw α a f t - caputoRaw α a g t := by
  rw [caputoRaw_def, caputoRaw_def, caputoRaw_def, caputoDeriv_def, caputoDeriv_def,
    caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) a (deriv (f - g)) t =
      riemannLiouvilleIntegral (1 - α) a (deriv f - deriv g) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦
      deriv_sub (hf_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
        (hg_diff.differentiableAt (isOpen_Ioo.mem_nhds hs))
  rw [hcongr, riemannLiouvilleIntegral_sub hf_int hg_int, smul_sub]

private lemma riemannLiouvilleIntegrable_deriv_of_contDiffOn {α a t : ℝ} {f : ℝ → E}
    (hα : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a t)) :
    RiemannLiouvilleIntegrable (1 - α) a (deriv f) t := by
  rcases le_or_gt t a with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle _
  · have hd_cont : ContinuousOn (derivWithin f (Icc a t)) (Icc a t) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have hint := ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα) hd_cont
    rw [riemannLiouvilleIntegrable_iff] at hint ⊢
    refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

/-- Additivity of `caputoRaw` for order `α < 1` on `C^1([a, t])` functions. -/
theorem caputoRaw_add_of_contDiffOn {α a t : ℝ} {f g : ℝ → E} (hα : α < 1)
    (hf : ContDiffOn ℝ 1 f (Icc a t)) (hg : ContDiffOn ℝ 1 g (Icc a t)) :
    caputoRaw α a (f + g) t = caputoRaw α a f t + caputoRaw α a g t :=
  caputoRaw_add
    ((hf.differentiableOn (by decide)).mono Ioo_subset_Icc_self)
    ((hg.differentiableOn (by decide)).mono Ioo_subset_Icc_self)
    (riemannLiouvilleIntegrable_deriv_of_contDiffOn hα hf)
    (riemannLiouvilleIntegrable_deriv_of_contDiffOn hα hg)

/-- Subtractivity of `caputoRaw` for order `α < 1` on `C^1([a, t])` functions. -/
theorem caputoRaw_sub_of_contDiffOn {α a t : ℝ} {f g : ℝ → E} (hα : α < 1)
    (hf : ContDiffOn ℝ 1 f (Icc a t)) (hg : ContDiffOn ℝ 1 g (Icc a t)) :
    caputoRaw α a (f - g) t = caputoRaw α a f t - caputoRaw α a g t :=
  caputoRaw_sub
    ((hf.differentiableOn (by decide)).mono Ioo_subset_Icc_self)
    ((hg.differentiableOn (by decide)).mono Ioo_subset_Icc_self)
    (riemannLiouvilleIntegrable_deriv_of_contDiffOn hα hf)
    (riemannLiouvilleIntegrable_deriv_of_contDiffOn hα hg)

/-- Integral representation of the unnormalized Caputo derivative: for `α < 1`,
`caputoRaw α a f t = ∫ τ in Ioo a t, (t - τ) ^ (-α) • deriv f τ`. -/
theorem caputoRaw_eq_integral_deriv {α a t : ℝ} {f : ℝ → E} (hα : α < 1) :
    caputoRaw α a f t = ∫ τ in Ioo a t, (t - τ) ^ (-α) • deriv f τ := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [caputoRaw_def, caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [smul_smul, show (1 - α) - 1 = -α by ring, mul_div_cancel₀ _ hG]

/-- Recovery of `caputoDeriv` from `caputoRaw` when `α < 1`. -/
theorem caputoDeriv_eq_inv_gamma_smul_caputoRaw {α a t : ℝ} {f : ℝ → E} (hα : α < 1) :
    caputoDeriv α a f t = (Real.Gamma (1 - α))⁻¹ • caputoRaw α a f t := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  rw [caputoRaw_def, smul_smul, inv_mul_cancel₀ hG, one_smul]

end CaputoRawBasic

/-! ### 2. Equivalence with Marchaud–Caputo and Derivative-of-Integral Bridge -/

section MarchaudEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Marchaud–Caputo / unnormalized Caputo equivalence under pointwise differentiability**:
on a real Banach space `E`, if `α < 1`, `a < t`, `f` is continuous on `[a, t]`, differentiable on
`(a, t)` with `IntegrableOn (fun s ↦ (t - s) ^ (-α) • deriv f s) (Ioo a t)`, and
`‖f t - f s‖ ≤ L * (t - s)` near `t`, then `caputoRaw α a f t = marchaudCaputoRaw α a f t`. -/
theorem caputoRaw_eq_marchaudCaputoRaw_of_hasDerivAt {α a t L δ : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hat : a < t) (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Icc a t))
    (hf_diff : ∀ s ∈ Ioo a t, HasDerivAt f (deriv f s) s)
    (hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-α) • deriv f s) (Ioo a t))
    (hf_lip : ∀ s ∈ Ico (t - δ) t, ‖f t - f s‖ ≤ L * (t - s)) :
    caputoRaw α a f t = marchaudCaputoRaw α a f t := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have h := marchaudCaputoDeriv_eq_caputoDeriv_of_hasDerivAt hα1 hat hδ hf_cont hf_diff hf_int
    hf_lip
  have hs := congrArg (Real.Gamma (1 - α) • ·) h
  rw [marchaudCaputoDeriv_def, smul_smul, mul_inv_cancel₀ hG, one_smul, ← caputoRaw_def] at hs
  exact hs.symm

/-- **Marchaud–Caputo / unnormalized Caputo equivalence on `C^1([a, t])`**: on a real Banach
space `E`, if `α < 1`, `a < t`, and `f` is `C^1` on `[a, t]`, then
`caputoRaw α a f t = marchaudCaputoRaw α a f t`. -/
theorem caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn {α a t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hat : a < t) (hf : ContDiffOn ℝ 1 f (Icc a t)) :
    caputoRaw α a f t = marchaudCaputoRaw α a f t := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have h := marchaudCaputoDeriv_eq_caputoDeriv_of_contDiffOn hα1 hat hf
  have hs := congrArg (Real.Gamma (1 - α) • ·) h
  rw [marchaudCaputoDeriv_def, smul_smul, mul_inv_cancel₀ hG, one_smul, ← caputoRaw_def] at hs
  exact hs.symm

/-- **Derivative-of-integral formula for `marchaudCaputoRaw` on Hölder functions**: on a real
Banach space `E`, if `0 < α < γ ≤ 1`, `t ∈ (a, b)`, and `HolderOnWith C γ f (Icc a b)`, then
`x ↦ ∫ τ in Ioo a x, (x - τ) ^ (-α) • (f τ - f a)` has derivative `marchaudCaputoRaw α a f t`
at `t`. -/
theorem hasDerivAt_integral_sub_eq_marchaudCaputoRaw {α a b t : ℝ} {C γ : ℝ≥0} {f : ℝ → E}
    (hα0 : 0 < α) (hαγ : α < (γ : ℝ)) (hγ1 : (γ : ℝ) ≤ 1)
    (ht : t ∈ Ioo a b) (hf : HolderOnWith C γ f (Icc a b)) :
    HasDerivAt (fun x ↦ ∫ τ in Ioo a x, (x - τ) ^ (-α) • (f τ - f a))
      (marchaudCaputoRaw α a f t) t := by
  have hα1 : α < 1 := lt_of_lt_of_le hαγ hγ1
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  have hd := (hasDerivAt_riemannLiouvilleIntegral_sub_eq_marchaudCaputoDeriv
    hα0 hαγ hγ1 ht hf).const_smul (Real.Gamma (1 - α))
  change HasDerivAt (fun x ↦ Real.Gamma (1 - α) •
      riemannLiouvilleIntegral (1 - α) a (fun τ ↦ f τ - f a) x)
    (Real.Gamma (1 - α) • marchaudCaputoDeriv α a f t) t at hd
  have hfun : (fun x ↦ Real.Gamma (1 - α) •
      riemannLiouvilleIntegral (1 - α) a (fun τ ↦ f τ - f a) x) =
      fun x ↦ ∫ τ in Ioo a x, (x - τ) ^ (-α) • (f τ - f a) := by
    ext x
    rw [riemannLiouvilleIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [smul_smul, show (1 - α) - 1 = -α by ring, mul_div_cancel₀ _ hG]
  have hval : Real.Gamma (1 - α) • marchaudCaputoDeriv α a f t = marchaudCaputoRaw α a f t := by
    rw [marchaudCaputoDeriv_def, smul_smul, mul_inv_cancel₀ hG, one_smul]
  rw [hfun, hval] at hd
  exact hd

/-- **Derivative-of-integral formula for `caputoRaw` on `C^1([a, b])`**: on a real Banach space
`E`, if `0 < α < 1`, `t ∈ (a, b)`, and `ContDiffOn ℝ 1 f (Icc a b)`, then
`x ↦ ∫ τ in Ioo a x, (x - τ) ^ (-α) • (f τ - f a)` has derivative `caputoRaw α a f t` at `t`. -/
theorem hasDerivAt_integral_sub_eq_caputoRaw {α a b t : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Ioo a b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    HasDerivAt (fun x ↦ ∫ τ in Ioo a x, (x - τ) ^ (-α) • (f τ - f a))
      (caputoRaw α a f t) t := by
  have hab : a < b := ht.1.trans ht.2
  have hd_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hd_cont
  let M : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  have hholder : HolderOnWith M 1 f (Icc a b) := by
    intro x hx y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) (C := (M : ℝ))
      (f := f) (s := Icc a b) (hf.differentiableOn (by decide))
      (fun z hz ↦ (hL z hz).trans (le_max_left L 0)) (convex_Icc a b) hy hx
    have hedist : edist (f x) (f y) ≤ (M : ℝ≥0∞) * edist x y := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul M.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hmvt
    simpa [NNReal.coe_one, ENNReal.rpow_one] using hedist
  have hd := hasDerivAt_integral_sub_eq_marchaudCaputoRaw
    hα0 (by exact_mod_cast hα1) le_rfl ht hholder
  rwa [← caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn hα1 ht.1
    (hf.mono (Icc_subset_Icc_right ht.2.le))] at hd

end MarchaudEquivalence

/-! ### 3. Power Rule, Boundary Defect, and Extremum Non-Positivity -/

section PowerDefectAndNonpos

/-- Power rule for `caputoRaw`: for `α < 1`, `β > 0`, and `a < x`,
`caputoRaw α a (fun t ↦ (t - a) ^ β) x =
Real.Gamma (1 - α) * Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) * (x - a) ^ (β - α)`. -/
theorem caputoRaw_sub_rpow {α β a x : ℝ} (hα1 : α < 1) (hβ : 0 < β) (hax : a < x) :
    caputoRaw α a (fun t ↦ (t - a) ^ β) x =
      Real.Gamma (1 - α) * Real.Gamma (β + 1) / Real.Gamma (β + 1 - α) *
        (x - a) ^ (β - α) := by
  rw [caputoRaw_def, caputoDeriv_sub_rpow hα1 hβ hax, smul_eq_mul]
  ring

/-- Normalized vs. unnormalized Riemann–Liouville initial-value defect formula: on a real Banach
space `E`, for `α < 1`, `ContDiffOn ℝ 1 f (Icc a b)`, and `x ∈ (a, b)`,
`riemannLiouvilleDeriv α a f x =
(Real.Gamma (1 - α))⁻¹ • caputoRaw α a f x + ((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a`. -/
theorem riemannLiouvilleDeriv_eq_caputoRaw_div_gamma_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α a b x : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv α a f x =
      (Real.Gamma (1 - α))⁻¹ • caputoRaw α a f x +
        ((x - a) ^ (-α) / Real.Gamma (1 - α)) • f a := by
  rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hf hx,
    caputoDeriv_eq_inv_gamma_smul_caputoRaw hα1]

/-- Scaled Riemann–Liouville initial-value defect formula in terms of `caputoRaw`:
`Real.Gamma (1 - α) • riemannLiouvilleDeriv α a f x = caputoRaw α a f x + (x - a) ^ (-α) • f a`.
-/
theorem gamma_smul_riemannLiouvilleDeriv_eq_caputoRaw_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α a b x : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    Real.Gamma (1 - α) • riemannLiouvilleDeriv α a f x =
      caputoRaw α a f x + (x - a) ^ (-α) • f a := by
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [riemannLiouvilleDeriv_eq_caputoRaw_div_gamma_add hα1 hf hx, smul_add, smul_smul,
    mul_inv_cancel₀ hG, one_smul, smul_smul, mul_div_cancel₀ _ hG]

/-- **Right-endpoint minimum non-positivity of `marchaudCaputoRaw`**: for `0 ≤ α` and a
real-valued function `f` satisfying `f t ≤ f a` and `∀ s ∈ Ioo a t, f t ≤ f s`, we have
`marchaudCaputoRaw α a f t ≤ 0`. Note that in Mathlib's Bochner integral convention, non-positivity
holds without requiring integrability of the difference quotient. -/
theorem marchaudCaputoRaw_nonpos_of_le {α a t : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hfa : f t ≤ f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) :
    marchaudCaputoRaw α a f t ≤ 0 := by
  rw [marchaudCaputoRaw_def]
  split_ifs with hta
  · exact le_rfl
  · have hat : a < t := not_le.mp hta
    have h1 : (t - a) ^ (-α) • (f t - f a) ≤ 0 := by
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (sub_pos.mpr hat).le _)
        (sub_nonpos.mpr hfa)
    have hint : ∫ s in Ioo a t, (t - s) ^ (-1 - α) • (f t - f s) ≤ 0 := by
      rw [← neg_nonneg, ← integral_neg]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
      rw [smul_eq_mul, neg_mul_eq_mul_neg]
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (neg_nonneg.mpr (sub_nonpos.mpr (hfs s hs)))
    exact add_nonpos h1 (by rw [smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hα hint)

/-- Strict right-endpoint minimum negativity of `marchaudCaputoRaw`: if `0 ≤ α`, `a < t`,
`f t < f a`, and `∀ s ∈ Ioo a t, f t ≤ f s`, then `marchaudCaputoRaw α a f t < 0`. -/
theorem marchaudCaputoRaw_neg_of_lt_of_le {α a t : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hat : a < t) (hfa : f t < f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) :
    marchaudCaputoRaw α a f t < 0 := by
  rw [marchaudCaputoRaw_def, ite_eq_right (not_le.mpr hat)]
  have h1 : (t - a) ^ (-α) • (f t - f a) < 0 := by
    rw [smul_eq_mul]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (sub_pos.mpr hat) _) (sub_neg.mpr hfa)
  have hint : ∫ s in Ioo a t, (t - s) ^ (-1 - α) • (f t - f s) ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, neg_mul_eq_mul_neg]
    exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (neg_nonneg.mpr (sub_nonpos.mpr (hfs s hs)))
  have h2 : α • ∫ s in Ioo a t, (t - s) ^ (-1 - α) • (f t - f s) ≤ 0 := by
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hα hint
  linarith

/-- **Zero-minimum non-positivity of `marchaudCaputoRaw`**: if `0 ≤ α`, `0 ≤ f` on `[a, t]`,
and `f t = 0`, then `marchaudCaputoRaw α a f t ≤ 0`. -/
theorem marchaudCaputoRaw_nonpos_of_nonneg_of_eq_zero {α a t : ℝ} {f : ℝ → ℝ}
    (hα : 0 ≤ α) (hf_nn : ∀ s ∈ Icc a t, 0 ≤ f s) (hft : f t = 0) :
    marchaudCaputoRaw α a f t ≤ 0 := by
  rcases le_or_gt t a with hle | hlt
  · rw [marchaudCaputoRaw_of_le hle]
  · refine marchaudCaputoRaw_nonpos_of_le hα ?_ ?_
    · rw [hft]
      exact hf_nn a ⟨le_rfl, hlt.le⟩
    · intro s hs
      rw [hft]
      exact hf_nn s (Ioo_subset_Icc_self hs)

/-- **Right-endpoint minimum non-positivity of `caputoRaw`**: for `0 ≤ α < 1`, `a < t`, and a
`C^1([a, t])` function `f : ℝ → ℝ` with `f t ≤ f a` and `∀ s ∈ Ioo a t, f t ≤ f s`, we have
`caputoRaw α a f t ≤ 0`. -/
theorem caputoRaw_nonpos_of_le {α a t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hat : a < t) (hf : ContDiffOn ℝ 1 f (Icc a t))
    (hfa : f t ≤ f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) :
    caputoRaw α a f t ≤ 0 := by
  rw [caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn hα1 hat hf]
  exact marchaudCaputoRaw_nonpos_of_le hα0 hfa hfs

/-- **Zero-minimum non-positivity of `caputoRaw`**: if `0 ≤ α < 1`, `a < t`, `ContDiffOn ℝ 1 f
(Icc a t)`, `0 ≤ f` on `[a, t]`, and `f t = 0`, then `caputoRaw α a f t ≤ 0`. -/
theorem caputoRaw_nonpos_of_nonneg_of_eq_zero {α a t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hat : a < t) (hf : ContDiffOn ℝ 1 f (Icc a t))
    (hf_nn : ∀ s ∈ Icc a t, 0 ≤ f s) (hft : f t = 0) :
    caputoRaw α a f t ≤ 0 :=
  caputoRaw_nonpos_of_le hα0 hα1 hat hf (by rw [hft]; exact hf_nn a ⟨le_rfl, hat.le⟩)
    (fun s hs ↦ by rw [hft]; exact hf_nn s (Ioo_subset_Icc_self hs))

end PowerDefectAndNonpos

/-! ### 4. Mixed Fractional–Classical Time Operators -/

section MixedOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed unnormalized Caputo–classical time derivative operator:
`lam₁ • caputoRaw α a f t + lam₂ • deriv f t`. -/
noncomputable def mixedCaputoDeriv (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  lam₁ • caputoRaw α a f t + lam₂ • deriv f t

/-- Definitional unfolding of `MeasureTheory.mixedCaputoDeriv`. -/
lemma mixedCaputoDeriv_def (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = lam₁ • caputoRaw α a f t + lam₂ • deriv f t := by
  rw [mixedCaputoDeriv]

@[simp, grind =] theorem mixedCaputoDeriv_zero (lam₁ lam₂ α a t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a (0 : ℝ → E) t = 0 := by
  rw [mixedCaputoDeriv_def, caputoRaw_zero, deriv_zero, smul_zero, Pi.zero_apply, smul_zero,
    add_zero]

@[simp] theorem mixedCaputoDeriv_const (lam₁ lam₂ α a : ℝ) (c : E) (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a (fun _ ↦ c) t = 0 := by
  rw [mixedCaputoDeriv_def, caputoRaw_const, deriv_const, smul_zero, smul_zero, add_zero]

@[simp, grind =] theorem mixedCaputoDeriv_neg (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a (-f) t = -mixedCaputoDeriv lam₁ lam₂ α a f t := by
  rw [mixedCaputoDeriv_def, mixedCaputoDeriv_def, caputoRaw_neg, deriv.neg, smul_neg, smul_neg,
    neg_add]

@[simp, grind =] theorem mixedCaputoDeriv_const_smul (lam₁ lam₂ α a c : ℝ) (f : ℝ → E)
    (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a (c • f) t = c • mixedCaputoDeriv lam₁ lam₂ α a f t := by
  rw [mixedCaputoDeriv_def, mixedCaputoDeriv_def, caputoRaw_const_smul,
    deriv_const_smul_field, smul_comm lam₁ c, smul_comm lam₂ c, smul_add]

@[simp] theorem mixedCaputoDeriv_zero_left (lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv 0 lam₂ α a f t = lam₂ • deriv f t := by
  rw [mixedCaputoDeriv_def, zero_smul, zero_add]

/-- Reduction of `mixedCaputoDeriv` to the classical derivative term when `lam₁ = 0`. -/
theorem mixedCaputoDeriv_of_eq_zero_left {lam₁ : ℝ} (h : lam₁ = 0) (lam₂ α a : ℝ)
    (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = lam₂ • deriv f t := by
  subst h
  exact mixedCaputoDeriv_zero_left lam₂ α a f t

@[simp] theorem mixedCaputoDeriv_zero_right (lam₁ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv lam₁ 0 α a f t = lam₁ • caputoRaw α a f t := by
  rw [mixedCaputoDeriv_def, zero_smul, add_zero]

/-- Reduction of `mixedCaputoDeriv` to the fractional term when `lam₂ = 0`. -/
theorem mixedCaputoDeriv_of_eq_zero_right (lam₁ : ℝ) {lam₂ : ℝ} (h : lam₂ = 0) (α a : ℝ)
    (f : ℝ → E) (t : ℝ) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = lam₁ • caputoRaw α a f t := by
  subst h
  exact mixedCaputoDeriv_zero_right lam₁ α a f t

/-- Reduction of `mixedCaputoDeriv` to the classical derivative term for `t ≤ a`. -/
theorem mixedCaputoDeriv_of_le (lam₁ lam₂ α : ℝ) {a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = lam₂ • deriv f t := by
  rw [mixedCaputoDeriv_def, caputoRaw_of_le ht, smul_zero, zero_add]

/-- Locality of `mixedCaputoDeriv` under agreement on `(a, t)` and near `t`. -/
theorem mixedCaputoDeriv_congr (lam₁ lam₂ : ℝ) {α a t : ℝ} {f g : ℝ → E}
    (hIoo : EqOn f g (Ioo a t)) (ht : f =ᶠ[𝓝 t] g) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = mixedCaputoDeriv lam₁ lam₂ α a g t := by
  rw [mixedCaputoDeriv_def, mixedCaputoDeriv_def, caputoRaw_congr hIoo, ht.deriv_eq]

/-- Additivity of `mixedCaputoDeriv` under differentiability and integrability hypotheses. -/
theorem mixedCaputoDeriv_add (lam₁ lam₂ : ℝ) {α a t : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a t)) (hg_diff : DifferentiableOn ℝ g (Ioo a t))
    (hf_at : DifferentiableAt ℝ f t) (hg_at : DifferentiableAt ℝ g t)
    (hf_int : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t)
    (hg_int : RiemannLiouvilleIntegrable (1 - α) a (deriv g) t) :
    mixedCaputoDeriv lam₁ lam₂ α a (f + g) t =
      mixedCaputoDeriv lam₁ lam₂ α a f t + mixedCaputoDeriv lam₁ lam₂ α a g t := by
  rw [mixedCaputoDeriv_def, mixedCaputoDeriv_def, mixedCaputoDeriv_def,
    caputoRaw_add hf_diff hg_diff hf_int hg_int, deriv_add hf_at hg_at, smul_add, smul_add]
  abel

/-- Mixed Marchaud–classical time derivative operator:
`lam₁ • marchaudCaputoRaw α a f t + lam₂ • deriv f t`. -/
noncomputable def mixedMarchaudDeriv (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  lam₁ • marchaudCaputoRaw α a f t + lam₂ • deriv f t

/-- Definitional unfolding of `MeasureTheory.mixedMarchaudDeriv`. -/
lemma mixedMarchaudDeriv_def (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t =
      lam₁ • marchaudCaputoRaw α a f t + lam₂ • deriv f t := by
  rw [mixedMarchaudDeriv]

@[simp, grind =] theorem mixedMarchaudDeriv_zero (lam₁ lam₂ α a t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a (0 : ℝ → E) t = 0 := by
  rw [mixedMarchaudDeriv_def, marchaudCaputoRaw_zero, deriv_zero, smul_zero, Pi.zero_apply,
    smul_zero, add_zero]

@[simp] theorem mixedMarchaudDeriv_const (lam₁ lam₂ α a : ℝ) (c : E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a (fun _ ↦ c) t = 0 := by
  rw [mixedMarchaudDeriv_def, marchaudCaputoRaw_const, deriv_const, smul_zero, smul_zero,
    add_zero]

@[simp, grind =] theorem mixedMarchaudDeriv_neg (lam₁ lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a (-f) t = -mixedMarchaudDeriv lam₁ lam₂ α a f t := by
  rw [mixedMarchaudDeriv_def, mixedMarchaudDeriv_def, marchaudCaputoRaw_neg, deriv.neg, smul_neg,
    smul_neg, neg_add]

@[simp, grind =] theorem mixedMarchaudDeriv_const_smul (lam₁ lam₂ α a c : ℝ) (f : ℝ → E)
    (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a (c • f) t = c • mixedMarchaudDeriv lam₁ lam₂ α a f t := by
  rw [mixedMarchaudDeriv_def, mixedMarchaudDeriv_def, marchaudCaputoRaw_const_smul,
    deriv_const_smul_field, smul_comm lam₁ c, smul_comm lam₂ c, smul_add]

@[simp] theorem mixedMarchaudDeriv_zero_left (lam₂ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv 0 lam₂ α a f t = lam₂ • deriv f t := by
  rw [mixedMarchaudDeriv_def, zero_smul, zero_add]

/-- Reduction of `mixedMarchaudDeriv` to the classical derivative term when `lam₁ = 0`. -/
theorem mixedMarchaudDeriv_of_eq_zero_left {lam₁ : ℝ} (h : lam₁ = 0) (lam₂ α a : ℝ)
    (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t = lam₂ • deriv f t := by
  subst h
  exact mixedMarchaudDeriv_zero_left lam₂ α a f t

@[simp] theorem mixedMarchaudDeriv_zero_right (lam₁ α a : ℝ) (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ 0 α a f t = lam₁ • marchaudCaputoRaw α a f t := by
  rw [mixedMarchaudDeriv_def, zero_smul, add_zero]

/-- Reduction of `mixedMarchaudDeriv` to the Marchaud fractional term when `lam₂ = 0`. -/
theorem mixedMarchaudDeriv_of_eq_zero_right (lam₁ : ℝ) {lam₂ : ℝ} (h : lam₂ = 0) (α a : ℝ)
    (f : ℝ → E) (t : ℝ) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t = lam₁ • marchaudCaputoRaw α a f t := by
  subst h
  exact mixedMarchaudDeriv_zero_right lam₁ α a f t

/-- Reduction of `mixedMarchaudDeriv` to the classical derivative term for `t ≤ a`. -/
theorem mixedMarchaudDeriv_of_le (lam₁ lam₂ α : ℝ) {a t : ℝ} (ht : t ≤ a) (f : ℝ → E) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t = lam₂ • deriv f t := by
  rw [mixedMarchaudDeriv_def, marchaudCaputoRaw_of_le ht, smul_zero, zero_add]

/-- Locality of `mixedMarchaudDeriv` under agreement on `[a, t]` and near `t`. -/
theorem mixedMarchaudDeriv_congr (lam₁ lam₂ : ℝ) {α a t : ℝ} {f g : ℝ → E}
    (hIcc : EqOn f g (Icc a t)) (ht : f =ᶠ[𝓝 t] g) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t = mixedMarchaudDeriv lam₁ lam₂ α a g t := by
  rw [mixedMarchaudDeriv_def, mixedMarchaudDeriv_def, marchaudCaputoRaw_congr hIcc, ht.deriv_eq]

/-- Additivity of `mixedMarchaudDeriv` under kernel integrability and differentiability at `t`.
-/
theorem mixedMarchaudDeriv_add (lam₁ lam₂ : ℝ) {α a t : ℝ} {f g : ℝ → E}
    (hf_at : DifferentiableAt ℝ f t) (hg_at : DifferentiableAt ℝ g t)
    (hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) • (f t - f s)) (Ioo a t))
    (hg_int : IntegrableOn (fun s ↦ (t - s) ^ (-1 - α) • (g t - g s)) (Ioo a t)) :
    mixedMarchaudDeriv lam₁ lam₂ α a (f + g) t =
      mixedMarchaudDeriv lam₁ lam₂ α a f t + mixedMarchaudDeriv lam₁ lam₂ α a g t := by
  rw [mixedMarchaudDeriv_def, mixedMarchaudDeriv_def, mixedMarchaudDeriv_def,
    marchaudCaputoRaw_add hf_int hg_int, deriv_add hf_at hg_at, smul_add, smul_add]
  abel

/-- Equivalence between `mixedCaputoDeriv` and `mixedMarchaudDeriv` on `C^1([a, t])`. -/
theorem mixedCaputoDeriv_eq_mixedMarchaudDeriv_of_contDiffOn [CompleteSpace E]
    (lam₁ lam₂ : ℝ) {α a t : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hat : a < t) (hf : ContDiffOn ℝ 1 f (Icc a t)) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = mixedMarchaudDeriv lam₁ lam₂ α a f t := by
  rw [mixedCaputoDeriv_def, mixedMarchaudDeriv_def,
    caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn hα1 hat hf]

/-- Equivalence between `mixedCaputoDeriv` and `mixedMarchaudDeriv` under interior
differentiability and upper Lipschitz control. -/
theorem mixedCaputoDeriv_eq_mixedMarchaudDeriv_of_hasDerivAt [CompleteSpace E]
    (lam₁ lam₂ : ℝ) {α a t L δ : ℝ} {f : ℝ → E}
    (hα1 : α < 1) (hat : a < t) (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Icc a t))
    (hf_diff : ∀ s ∈ Ioo a t, HasDerivAt f (deriv f s) s)
    (hf_int : IntegrableOn (fun s ↦ (t - s) ^ (-α) • deriv f s) (Ioo a t))
    (hf_lip : ∀ s ∈ Ico (t - δ) t, ‖f t - f s‖ ≤ L * (t - s)) :
    mixedCaputoDeriv lam₁ lam₂ α a f t = mixedMarchaudDeriv lam₁ lam₂ α a f t := by
  rw [mixedCaputoDeriv_def, mixedMarchaudDeriv_def,
    caputoRaw_eq_marchaudCaputoRaw_of_hasDerivAt hα1 hat hδ hf_cont hf_diff hf_int hf_lip]

end MixedOperator

section MixedNonpos

private lemma deriv_nonpos_of_le_Ioo {a t : ℝ} {f : ℝ → ℝ}
    (hat : a < t) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) (hft : DifferentiableAt ℝ f t) :
    deriv f t ≤ 0 := by
  have hne : (𝓝[Ioo a t] t).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo hat.ne]
    exact ⟨hat.le, le_rfl⟩
  have htend : Tendsto (slope f t) (𝓝[Ioo a t] t) (𝓝 (deriv f t)) :=
    hft.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono t fun _ hs ↦ hs.2.ne)
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hfs s hs)) (sub_neg.mpr hs.2).le

/-- Right-endpoint minimum non-positivity for `mixedMarchaudDeriv`: if `0 ≤ lam₁`, `0 ≤ lam₂`,
`0 ≤ α`, `f t ≤ f a`, `∀ s ∈ Ioo a t, f t ≤ f s`, and `deriv f t ≤ 0`, then
`mixedMarchaudDeriv lam₁ lam₂ α a f t ≤ 0`. -/
theorem mixedMarchaudDeriv_nonpos_of_le {lam₁ lam₂ α a t : ℝ} {f : ℝ → ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hα : 0 ≤ α)
    (hfa : f t ≤ f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) (hd : deriv f t ≤ 0) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t ≤ 0 := by
  rw [mixedMarchaudDeriv_def, smul_eq_mul, smul_eq_mul]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hlam₁ (marchaudCaputoRaw_nonpos_of_le hα hfa hfs))
    (mul_nonpos_of_nonneg_of_nonpos hlam₂ hd)

/-- Right-endpoint minimum non-positivity for `mixedMarchaudDeriv` when `f` is differentiable
at `t`, without needing to assume `deriv f t ≤ 0` separately. -/
theorem mixedMarchaudDeriv_nonpos_of_min_differentiableAt {lam₁ lam₂ α a t : ℝ} {f : ℝ → ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hα : 0 ≤ α) (hat : a < t)
    (hfa : f t ≤ f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s) (hft : DifferentiableAt ℝ f t) :
    mixedMarchaudDeriv lam₁ lam₂ α a f t ≤ 0 :=
  mixedMarchaudDeriv_nonpos_of_le hlam₁ hlam₂ hα hfa hfs
    (deriv_nonpos_of_le_Ioo hat hfs hft)

/-- Right-endpoint minimum non-positivity for `mixedCaputoDeriv` on `C^1([a, t])` functions
differentiable at `t`. -/
theorem mixedCaputoDeriv_nonpos_of_le {lam₁ lam₂ α a t : ℝ} {f : ℝ → ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hα0 : 0 ≤ α) (hα1 : α < 1) (hat : a < t)
    (hf : ContDiffOn ℝ 1 f (Icc a t)) (hfa : f t ≤ f a) (hfs : ∀ s ∈ Ioo a t, f t ≤ f s)
    (hft_diff : DifferentiableAt ℝ f t) :
    mixedCaputoDeriv lam₁ lam₂ α a f t ≤ 0 := by
  rw [mixedCaputoDeriv_eq_mixedMarchaudDeriv_of_contDiffOn lam₁ lam₂ hα1 hat hf]
  exact mixedMarchaudDeriv_nonpos_of_min_differentiableAt hlam₁ hlam₂ hα0 hat hfa hfs hft_diff

/-- Zero-minimum non-positivity for `mixedCaputoDeriv` on `C^1([a, t])` functions differentiable
at `t`. -/
theorem mixedCaputoDeriv_nonpos_of_nonneg_of_eq_zero {lam₁ lam₂ α a t : ℝ} {f : ℝ → ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hα0 : 0 ≤ α) (hα1 : α < 1) (hat : a < t)
    (hf : ContDiffOn ℝ 1 f (Icc a t)) (hf_nn : ∀ s ∈ Icc a t, 0 ≤ f s) (hft : f t = 0)
    (hft_diff : DifferentiableAt ℝ f t) :
    mixedCaputoDeriv lam₁ lam₂ α a f t ≤ 0 :=
  mixedCaputoDeriv_nonpos_of_le hlam₁ hlam₂ hα0 hα1 hat hf
    (by rw [hft]; exact hf_nn a ⟨le_rfl, hat.le⟩)
    (fun s hs ↦ by rw [hft]; exact hf_nn s (Ioo_subset_Icc_self hs)) hft_diff

end MixedNonpos

/-! ### 5. Concrete Evaluations and Examples -/

section Examples

/-- Concrete evaluation of `caputoRaw (1 / 2) 0 (fun τ ↦ τ) t` as `2 * Real.sqrt t` for `0 < t`.
-/
theorem caputoRaw_one_half_zero_id {t : ℝ} (ht : 0 < t) :
    caputoRaw (1 / 2) 0 (fun τ : ℝ ↦ τ) t = 2 * Real.sqrt t := by
  have hcongr : caputoRaw (1 / 2) 0 (fun τ : ℝ ↦ τ) t =
      caputoRaw (1 / 2) 0 (fun τ : ℝ ↦ (τ - 0) ^ (1 : ℝ)) t := by
    refine caputoRaw_congr fun τ _ ↦ ?_
    rw [sub_zero, Real.rpow_one]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hcongr, caputoRaw_sub_rpow (by norm_num) one_pos ht, sub_zero,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hG2,
    show (1 : ℝ) + 1 - 1 / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]
  field_simp [hG]

/-- Concrete evaluation of `marchaudCaputoRaw (1 / 2) 0 (fun τ ↦ τ) t` as `2 * Real.sqrt t` for
`0 < t`. -/
theorem marchaudCaputoRaw_one_half_zero_id {t : ℝ} (ht : 0 < t) :
    marchaudCaputoRaw (1 / 2) 0 (fun τ : ℝ ↦ τ) t = 2 * Real.sqrt t := by
  have hc : ContDiffOn ℝ 1 (fun τ : ℝ ↦ τ) (Icc 0 t) :=
    (contDiff_id : ContDiff ℝ 1 (fun τ : ℝ ↦ τ)).contDiffOn
  rw [← caputoRaw_eq_marchaudCaputoRaw_of_contDiffOn (by norm_num) ht hc,
    caputoRaw_one_half_zero_id ht]

/-- Concrete evaluation of `mixedCaputoDeriv` on the identity function for `0 < t`. -/
theorem mixedCaputoDeriv_one_half_zero_id {lam₁ lam₂ t : ℝ} (ht : 0 < t) :
    mixedCaputoDeriv lam₁ lam₂ (1 / 2) 0 (fun τ : ℝ ↦ τ) t = lam₁ * (2 * Real.sqrt t) + lam₂ := by
  rw [mixedCaputoDeriv_def, caputoRaw_one_half_zero_id ht, deriv_id'', smul_eq_mul, smul_eq_mul,
    mul_one]

/-- Concrete evaluation of `mixedMarchaudDeriv` on the identity function for `0 < t`. -/
theorem mixedMarchaudDeriv_one_half_zero_id {lam₁ lam₂ t : ℝ} (ht : 0 < t) :
    mixedMarchaudDeriv lam₁ lam₂ (1 / 2) 0 (fun τ : ℝ ↦ τ) t =
      lam₁ * (2 * Real.sqrt t) + lam₂ := by
  rw [mixedMarchaudDeriv_def, marchaudCaputoRaw_one_half_zero_id ht, deriv_id'', smul_eq_mul,
    smul_eq_mul, mul_one]

/-- Strict negativity of `marchaudCaputoRaw` on the non-`C^1` cutoff function
`s ↦ max 0 (1 - s)` vanishing at `t = 1`. -/
theorem marchaudCaputoRaw_cutoff_neg {α : ℝ} (hα : 0 ≤ α) :
    marchaudCaputoRaw α 0 (fun s : ℝ ↦ max 0 (1 - s)) 1 < 0 := by
  refine marchaudCaputoRaw_neg_of_lt_of_le hα zero_lt_one ?_ ?_
  · norm_num
  · intro s _
    norm_num [le_max_left]

/-- Non-positivity of `marchaudCaputoRaw` on the cutoff `s ↦ max 0 (1 - s)` at `t = 1`. -/
theorem marchaudCaputoRaw_cutoff_nonpos {α : ℝ} (hα : 0 ≤ α) :
    marchaudCaputoRaw α 0 (fun s : ℝ ↦ max 0 (1 - s)) 1 ≤ 0 :=
  (marchaudCaputoRaw_cutoff_neg hα).le

/-- Non-positivity of `mixedCaputoDeriv` on `s ↦ (s - 1) ^ 2` at `t = 1` for `0 ≤ lam₁`,
`0 ≤ lam₂`, `0 ≤ α < 1`. -/
theorem mixedCaputoDeriv_sq_sub_one_nonpos {lam₁ lam₂ α : ℝ}
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    mixedCaputoDeriv lam₁ lam₂ α 0 (fun s : ℝ ↦ (s - 1) ^ 2) 1 ≤ 0 := by
  have hc : ContDiff ℝ 1 (fun s : ℝ ↦ (s - 1) ^ 2) := (contDiff_id.sub contDiff_const).pow 2
  exact mixedCaputoDeriv_nonpos_of_nonneg_of_eq_zero hlam₁ hlam₂ hα0 hα1 zero_lt_one
    hc.contDiffOn (fun s _ ↦ sq_nonneg _) (by norm_num) (hc.differentiable one_ne_zero 1)

end Examples

end MeasureTheory
