module

public import PaperLib.Analysis.ODE.Sturm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sturm's Convexity Theorem on Spacing Between Consecutive Zeros

This module proves Sturm's convexity (zero-spacing monotonicity) theorem for second-order linear
ordinary differential equations `y'' + q(x) y = 0` (`p ≡ 1`) with strictly monotone continuous
potential `q`:

1. **Strictly increasing potential (`ODE.sturm_convexity_strictMono`)**: If `q` is continuous and
   strictly increasing on `[x₀, x₂]` and `y` is a solution of `y'' + q y = 0` with consecutive
   zeros `x₀ < x₁ < x₂` (so `y ≠ 0` on `(x₀, x₁)` and `(x₁, x₂)`), then the spacing shrinks:
   `x₂ - x₁ < x₁ - x₀`. The open-interval convenience version `ODE.sturm_convexity_strictMono_Ioo`
   works directly on `(a, b)`.
2. **Strictly decreasing potential (`ODE.sturm_convexity_strictAnti`)**: By reflection `s ↦ -s`,
   if `q` is continuous and strictly decreasing on `[x₀, x₂]`, then the spacing expands:
   `x₁ - x₀ < x₂ - x₁`, with open-interval variant `ODE.sturm_convexity_strictAnti_Ioo`.
3. **Ergonomic `HasDerivAt` / `deriv` variants**: `ODE.sturm_convexity_of_hasDerivAt_strictMono`
   and `ODE.sturm_convexity_of_hasDerivAt_strictAnti` on `(a, b)` construct
   `ODE.IsSturmLiouvilleSolOn` with `deriv y` internally.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: the Euler–Cauchy oscillatory equation
   `y'' + (5 / (4 x^2)) y = 0` with explicit solution `√x * sin (log x)` on `[1, exp (2π)]`
   (and its reflection on `[-exp (2π), -1]`), together with the harmonic oscillator `sin x`
   (`q ≡ 1`) on `[0, 2π]` showing that strict monotonicity of `q` cannot be weakened to nonstrict
   monotonicity.

## Main declarations

* `ODE.sturm_convexity_strictMono`, `ODE.sturm_convexity_strictMono_Ioo`.
* `ODE.sturm_convexity_strictAnti`, `ODE.sturm_convexity_strictAnti_Ioo`.
* `ODE.sturm_convexity_of_hasDerivAt_strictMono`, `ODE.sturm_convexity_of_hasDerivAt_strictAnti`.
* `ODE.isSturmLiouvilleSolOn_eulerCauchy`,
  `ODE.sturm_convexity_strictAnti_eulerCauchy_witness`,
  `ODE.sturm_convexity_strictMono_eulerCauchy_witness`,
  `ODE.sturm_convexity_sharpness_sin_witness`.

## Formalization notes

None.
-/

public section

open Set

namespace ODE

/-! ### Affine Sturm–Liouville Change-of-Variables Helpers -/

section Helpers

private theorem isSturmLiouvilleSolOn_comp_add {q y y' : ℝ → ℝ} {S T : Set ℝ} {c : ℝ}
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' T)
    (hmaps : MapsTo (fun s ↦ c + s) S T) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (c + s))
      (fun s ↦ y (c + s)) (fun s ↦ y' (c + s)) S := by
  rw [isSturmLiouvilleSolOn_iff]
  intro s hs
  have ht : c + s ∈ T := hmaps hs
  have hlin : HasDerivWithinAt (fun t ↦ c + t) 1 S s :=
    ((hasDerivAt_id' s).const_add c).hasDerivWithinAt
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [Function.comp_def, div_one, smul_eq_mul, one_mul] using
      (hy.hasDerivWithinAt_left ht).scomp s hlin hmaps
  · simpa only [Function.comp_def, smul_eq_mul, one_mul] using
      (hy.hasDerivWithinAt_right ht).scomp s hlin hmaps

private theorem isSturmLiouvilleSolOn_comp_sub {q y y' : ℝ → ℝ} {S T : Set ℝ} {c : ℝ}
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' T)
    (hmaps : MapsTo (fun s ↦ c - s) S T) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (c - s))
      (fun s ↦ y (c - s)) (fun s ↦ -y' (c - s)) S := by
  rw [isSturmLiouvilleSolOn_iff]
  intro s hs
  have ht : c - s ∈ T := hmaps hs
  have hlin : HasDerivWithinAt (fun t ↦ c - t) (-1) S s :=
    ((hasDerivAt_id' s).const_sub c).hasDerivWithinAt
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [Function.comp_def, div_one, smul_eq_mul, neg_mul, one_mul] using
      (hy.hasDerivWithinAt_left ht).scomp s hlin hmaps
  · have hd := ((hy.hasDerivWithinAt_right ht).scomp s hlin hmaps).neg
    simpa only [Function.comp_def, Pi.neg_def, smul_eq_mul, neg_mul, one_mul, neg_neg] using hd

end Helpers

/-! ### Sturm's Convexity Theorems -/

section SturmConvexity

/-- **Sturm's convexity theorem for strictly increasing potentials on `[x₀, x₂]`.** If `q` is
continuous and strictly increasing on `Icc x₀ x₂` and `(y, y')` solves `y'' + q y = 0` on
`Icc x₀ x₂` with `x₀ < x₁ < x₂`, consecutive zeros `y x₀ = 0`, `y x₁ = 0`, and `y` vanishing
nowhere on `Ioo x₀ x₁` or `Ioo x₁ x₂` (generalizing the classical consecutive-zero hypothesis by
not requiring `y x₂ = 0`), then `x₂ - x₁ < x₁ - x₀`. -/
theorem sturm_convexity_strictMono {q y y' : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Icc x₀ x₂)) (hq_mono : StrictMonoOn q (Icc x₀ x₂))
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Icc x₀ x₂))
    (hy₀ : y x₀ = 0) (hy₁ : y x₁ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₂ - x₁ < x₁ - x₀ := by
  by_contra! hle
  set d : ℝ := x₁ - x₀
  have hd_pos : 0 < d := sub_pos.2 hx₀₁
  have hmaps₁ : MapsTo (fun s ↦ x₁ - s) (Icc 0 d) (Icc x₀ x₂) := fun s hs ↦
    ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hx₁₂]⟩
  have hmaps₂ : MapsTo (fun s ↦ x₁ + s) (Icc 0 d) (Icc x₀ x₂) := fun s hs ↦
    ⟨by linarith [hs.1, hx₀₁], by linarith [hs.2, hle]⟩
  have hu := isSturmLiouvilleSolOn_comp_sub hy hmaps₁
  have hv := isSturmLiouvilleSolOn_comp_add hy hmaps₂
  have hq₁_cont : ContinuousOn (fun s ↦ q (x₁ - s)) (Icc 0 d) :=
    hq_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps₁
  have hq₂_cont : ContinuousOn (fun s ↦ q (x₁ + s)) (Icc 0 d) :=
    hq_cont.comp (continuous_const.add continuous_id).continuousOn hmaps₂
  have hq_le : ∀ s ∈ Icc 0 d, q (x₁ - s) ≤ q (x₁ + s) := fun s hs ↦
    hq_mono.monotoneOn (hmaps₁ hs) (hmaps₂ hs) (by linarith [hs.1])
  have hmid_mem : d / 2 ∈ Icc 0 d := ⟨by linarith, by linarith⟩
  have hmid_lt : q (x₁ - d / 2) < q (x₁ + d / 2) :=
    hq_mono (hmaps₁ hmid_mem) (hmaps₂ hmid_mem) (by linarith)
  have hmid_ioo : x₁ - d / 2 ∈ Ioo x₀ x₁ := ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hvs⟩ := exists_mem_Ioo_eq_zero_of_lt_q hd_pos continuousOn_const hq₁_cont
    continuousOn_const hq₂_cont (fun _ _ ↦ le_rfl) hq_le hu hv
    (by simp [hy₁]) (by simpa [d] using hy₀) ⟨d / 2, hmid_mem, hmid_lt, h_ne₁ _ hmid_ioo⟩
  exact h_ne₂ (x₁ + s) ⟨by linarith [hs.1], by linarith [hs.2, hle]⟩ hvs

/-- **Sturm's convexity theorem for strictly increasing potentials on `(a, b)`.** Open-interval
convenience form of `ODE.sturm_convexity_strictMono` for `x₀ < x₁ < x₂` in `Ioo a b` with
consecutive zeros `y x₀ = 0`, `y x₁ = 0` and `y ≠ 0` on `Ioo x₀ x₁` and `Ioo x₁ x₂` (generalizing
the classical consecutive-zero hypothesis by not requiring `y x₂ = 0`). -/
theorem sturm_convexity_strictMono_Ioo {q y y' : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_mono : StrictMonoOn q (Ioo a b))
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Ioo a b))
    (hy₀ : y x₀ = 0) (hy₁ : y x₁ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₂ - x₁ < x₁ - x₀ := by
  have hsub : Icc x₀ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₀.1 hx₂.2
  exact sturm_convexity_strictMono hx₀₁ hx₁₂ (hq_cont.mono hsub) (hq_mono.mono hsub)
    (hy.mono hsub) hy₀ hy₁ h_ne₁ h_ne₂

/-- **Sturm's convexity theorem for strictly decreasing potentials on `[x₀, x₂]`.** If `q` is
continuous and strictly decreasing on `Icc x₀ x₂` and `(y, y')` solves `y'' + q y = 0` on
`Icc x₀ x₂` with `x₀ < x₁ < x₂`, consecutive zeros `y x₁ = 0`, `y x₂ = 0`, and `y` vanishing
nowhere on `Ioo x₀ x₁` or `Ioo x₁ x₂` (generalizing the classical consecutive-zero hypothesis by
not requiring `y x₀ = 0`), then `x₁ - x₀ < x₂ - x₁`. -/
theorem sturm_convexity_strictAnti {q y y' : ℝ → ℝ} {x₀ x₁ x₂ : ℝ}
    (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Icc x₀ x₂)) (hq_anti : StrictAntiOn q (Icc x₀ x₂))
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Icc x₀ x₂))
    (hy₁ : y x₁ = 0) (hy₂ : y x₂ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₁ - x₀ < x₂ - x₁ := by
  have hmaps : MapsTo (fun s : ℝ ↦ 0 - s) (Icc (-x₂) (-x₀)) (Icc x₀ x₂) := fun s hs ↦ by
    dsimp only; rw [zero_sub]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hy_ref : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun s ↦ q (-s))
      (fun s ↦ y (-s)) (fun s ↦ -y' (-s)) (Icc (-x₂) (-x₀)) := by
    simpa only [zero_sub] using isSturmLiouvilleSolOn_comp_sub hy hmaps
  have hmaps' : MapsTo (fun s : ℝ ↦ -s) (Icc (-x₂) (-x₀)) (Icc x₀ x₂) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hq_cont_ref : ContinuousOn (fun s ↦ q (-s)) (Icc (-x₂) (-x₀)) :=
    hq_cont.comp continuous_neg.continuousOn hmaps'
  have hq_mono_ref : StrictMonoOn (fun s ↦ q (-s)) (Icc (-x₂) (-x₀)) := fun _ hs₁ _ hs₂ hlt ↦
    hq_anti (hmaps' hs₂) (hmaps' hs₁) (neg_lt_neg hlt)
  have h := sturm_convexity_strictMono (neg_lt_neg hx₁₂) (neg_lt_neg hx₀₁)
    hq_cont_ref hq_mono_ref hy_ref
    (by simpa only [neg_neg] using hy₂) (by simpa only [neg_neg] using hy₁)
    (fun s hs ↦ h_ne₂ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs ↦ h_ne₁ (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  linarith

/-- **Sturm's convexity theorem for strictly decreasing potentials on `(a, b)`.** Open-interval
convenience form of `ODE.sturm_convexity_strictAnti` for `x₀ < x₁ < x₂` in `Ioo a b` with
consecutive zeros `y x₁ = 0`, `y x₂ = 0` and `y ≠ 0` on `Ioo x₀ x₁` and `Ioo x₁ x₂` (generalizing
the classical consecutive-zero hypothesis by not requiring `y x₀ = 0`). -/
theorem sturm_convexity_strictAnti_Ioo {q y y' : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_anti : StrictAntiOn q (Ioo a b))
    (hy : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Ioo a b))
    (hy₁ : y x₁ = 0) (hy₂ : y x₂ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₁ - x₀ < x₂ - x₁ := by
  have hsub : Icc x₀ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₀.1 hx₂.2
  exact sturm_convexity_strictAnti hx₀₁ hx₁₂ (hq_cont.mono hsub) (hq_anti.mono hsub)
    (hy.mono hsub) hy₁ hy₂ h_ne₁ h_ne₂

/-- **Ergonomic `HasDerivAt` Sturm convexity for strictly increasing potentials on `(a, b)`.**
Constructs `ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q y (deriv y) (Icc x₀ x₂)` internally from
pointwise `HasDerivAt y (deriv y x) x` and `HasDerivAt (deriv y) (-(q x * y x)) x` on `Ioo a b`,
generalizing the classical consecutive-zero hypothesis by not requiring `y x₂ = 0`. -/
theorem sturm_convexity_of_hasDerivAt_strictMono {q y : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_mono : StrictMonoOn q (Ioo a b))
    (hy : ∀ x ∈ Ioo a b, HasDerivAt y (deriv y x) x)
    (hy' : ∀ x ∈ Ioo a b, HasDerivAt (deriv y) (-(q x * y x)) x)
    (hy₀ : y x₀ = 0) (hy₁ : y x₁ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₂ - x₁ < x₁ - x₀ := by
  have hsub : Icc x₀ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₀.1 hx₂.2
  have hsol : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y (deriv y) (Icc x₀ x₂) :=
    isSturmLiouvilleSolOn_iff.2 fun x hx ↦
      ⟨zero_lt_one, by simpa only [div_one] using (hy x (hsub hx)).hasDerivWithinAt,
        (hy' x (hsub hx)).hasDerivWithinAt⟩
  exact sturm_convexity_strictMono hx₀₁ hx₁₂ (hq_cont.mono hsub) (hq_mono.mono hsub)
    hsol hy₀ hy₁ h_ne₁ h_ne₂

/-- **Ergonomic `HasDerivAt` Sturm convexity for strictly decreasing potentials on `(a, b)`.**
Constructs `ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) q y (deriv y) (Icc x₀ x₂)` internally from
pointwise `HasDerivAt y (deriv y x) x` and `HasDerivAt (deriv y) (-(q x * y x)) x` on `Ioo a b`,
generalizing the classical consecutive-zero hypothesis by not requiring `y x₀ = 0`. -/
theorem sturm_convexity_of_hasDerivAt_strictAnti {q y : ℝ → ℝ} {a b x₀ x₁ x₂ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (hx₀₁ : x₀ < x₁) (hx₁₂ : x₁ < x₂)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_anti : StrictAntiOn q (Ioo a b))
    (hy : ∀ x ∈ Ioo a b, HasDerivAt y (deriv y x) x)
    (hy' : ∀ x ∈ Ioo a b, HasDerivAt (deriv y) (-(q x * y x)) x)
    (hy₁ : y x₁ = 0) (hy₂ : y x₂ = 0)
    (h_ne₁ : ∀ x ∈ Ioo x₀ x₁, y x ≠ 0) (h_ne₂ : ∀ x ∈ Ioo x₁ x₂, y x ≠ 0) :
    x₁ - x₀ < x₂ - x₁ := by
  have hsub : Icc x₀ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₀.1 hx₂.2
  have hsol : IsSturmLiouvilleSolOn (fun _ ↦ 1) q y (deriv y) (Icc x₀ x₂) :=
    isSturmLiouvilleSolOn_iff.2 fun x hx ↦
      ⟨zero_lt_one, by simpa only [div_one] using (hy x (hsub hx)).hasDerivWithinAt,
        (hy' x (hsub hx)).hasDerivWithinAt⟩
  exact sturm_convexity_strictAnti hx₀₁ hx₁₂ (hq_cont.mono hsub) (hq_anti.mono hsub)
    hsol hy₁ hy₂ h_ne₁ h_ne₂

end SturmConvexity

/-! ### Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- The Euler–Cauchy oscillatory function `y x = √x * sin (log x)` with quasi-derivative
`y' x = (sin (log x) + 2 * cos (log x)) / (2 * √x)` solves `ODE.IsSturmLiouvilleSolOn` with
`p = 1` and `q x = 5 / (4 * x ^ 2)` on any subset `S ⊆ Ioi 0`. -/
theorem isSturmLiouvilleSolOn_eulerCauchy {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ 5 / (4 * x ^ 2))
      (fun x ↦ Real.sqrt x * Real.sin (Real.log x))
      (fun x ↦ (Real.sin (Real.log x) + 2 * Real.cos (Real.log x)) / (2 * Real.sqrt x)) S := by
  rw [isSturmLiouvilleSolOn_iff]
  intro x hxS
  have hx : 0 < x := hS hxS
  have hx_ne : x ≠ 0 := hx.ne'
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsqrt_ne : Real.sqrt x ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx_ne
  have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
  have hd_sinlog : HasDerivAt (fun t ↦ Real.sin (Real.log t)) (Real.cos (Real.log x) * x⁻¹) x :=
    (Real.hasDerivAt_sin (Real.log x)).comp x hd_log
  have hd_coslog : HasDerivAt (fun t ↦ Real.cos (Real.log t)) (-Real.sin (Real.log x) * x⁻¹) x :=
    (Real.hasDerivAt_cos (Real.log x)).comp x hd_log
  refine ⟨zero_lt_one, ?_, ?_⟩
  · refine (hd_sqrt.mul hd_sinlog).hasDerivWithinAt.congr_deriv ?_
    set s : ℝ := Real.sqrt x
    set S₀ : ℝ := Real.sin (Real.log x)
    set C₀ : ℝ := Real.cos (Real.log x)
    have hsq : s ^ 2 = x := hsqrt_sq
    rw [div_one, ← hsq]
    field_simp [hsqrt_ne]
  · have hd_num : HasDerivAt (fun t ↦ Real.sin (Real.log t) + 2 * Real.cos (Real.log t))
        (Real.cos (Real.log x) * x⁻¹ + 2 * (-Real.sin (Real.log x) * x⁻¹)) x :=
      hd_sinlog.add (hd_coslog.const_mul 2)
    have hd_den : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt x))) x :=
      hd_sqrt.const_mul 2
    refine (hd_num.div hd_den (mul_ne_zero two_ne_zero hsqrt_ne)).hasDerivWithinAt.congr_deriv ?_
    set s : ℝ := Real.sqrt x
    set S₀ : ℝ := Real.sin (Real.log x)
    set C₀ : ℝ := Real.cos (Real.log x)
    have hsq : s ^ 2 = x := hsqrt_sq
    rw [← hsq]
    field_simp [hsqrt_ne]
    ring

/-- Joint positive witness for `ODE.sturm_convexity_strictAnti`: on `[1, exp (2π)]`,
`y x = √x * sin (log x)` solves `y'' + (5 / (4 x^2)) y = 0` with strictly decreasing continuous
potential `q x = 5 / (4 x^2)`, consecutive zeros `1 < exp π < exp (2π)`, and expanding spacing
`exp π - 1 < exp (2π) - exp π`. -/
theorem sturm_convexity_strictAnti_eulerCauchy_witness :
    let q : ℝ → ℝ := fun x ↦ 5 / (4 * x ^ 2)
    let y : ℝ → ℝ := fun x ↦ Real.sqrt x * Real.sin (Real.log x)
    let y' : ℝ → ℝ := fun x ↦
      (Real.sin (Real.log x) + 2 * Real.cos (Real.log x)) / (2 * Real.sqrt x)
    let x₀ : ℝ := 1
    let x₁ : ℝ := Real.exp Real.pi
    let x₂ : ℝ := Real.exp (2 * Real.pi)
    x₀ < x₁ ∧ x₁ < x₂ ∧ ContinuousOn q (Icc x₀ x₂) ∧ StrictAntiOn q (Icc x₀ x₂) ∧
      IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Icc x₀ x₂) ∧
      y x₀ = 0 ∧ y x₁ = 0 ∧ y x₂ = 0 ∧
      (∀ x ∈ Ioo x₀ x₁, y x ≠ 0) ∧ (∀ x ∈ Ioo x₁ x₂, y x ≠ 0) ∧
      x₁ - x₀ < x₂ - x₁ := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx₀₁ : (1 : ℝ) < Real.exp Real.pi := Real.one_lt_exp_iff.2 hpi
  have hx₁₂ : Real.exp Real.pi < Real.exp (2 * Real.pi) :=
    Real.exp_lt_exp.2 (by linarith)
  have hpos : ∀ x ∈ Icc (1 : ℝ) (Real.exp (2 * Real.pi)), 0 < x := fun x hx ↦
    lt_of_lt_of_le zero_lt_one hx.1
  have hq_cont : ContinuousOn (fun x : ℝ ↦ 5 / (4 * x ^ 2)) (Icc 1 (Real.exp (2 * Real.pi))) :=
    continuousOn_const.div (continuousOn_const.mul (continuous_id.pow 2).continuousOn)
      fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hpos x hx).ne')
  have hq_anti : StrictAntiOn (fun x : ℝ ↦ 5 / (4 * x ^ 2)) (Icc 1 (Real.exp (2 * Real.pi))) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := hpos a ha
    have hb_pos : 0 < b := hpos b hb
    have hden_pos : 0 < 4 * a ^ 2 := by positivity
    have hden_lt : 4 * a ^ 2 < 4 * b ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt
  have hsol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ 5 / (4 * x ^ 2))
      (fun x ↦ Real.sqrt x * Real.sin (Real.log x))
      (fun x ↦ (Real.sin (Real.log x) + 2 * Real.cos (Real.log x)) / (2 * Real.sqrt x))
      (Icc 1 (Real.exp (2 * Real.pi))) :=
    isSturmLiouvilleSolOn_eulerCauchy fun x hx ↦ hpos x hx
  have hy₀ : Real.sqrt 1 * Real.sin (Real.log 1) = 0 := by simp
  have hy₁ : Real.sqrt (Real.exp Real.pi) * Real.sin (Real.log (Real.exp Real.pi)) = 0 := by
    simp [Real.sin_pi]
  have hy₂ : Real.sqrt (Real.exp (2 * Real.pi)) *
      Real.sin (Real.log (Real.exp (2 * Real.pi))) = 0 := by
    simp [Real.sin_two_mul]
  have hne₁ : ∀ x ∈ Ioo (1 : ℝ) (Real.exp Real.pi),
      Real.sqrt x * Real.sin (Real.log x) ≠ 0 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx.1
    have hlog_lt : Real.log x < Real.pi := by
      simpa only [Real.log_exp] using (Real.log_lt_log hx_pos hx.2)
    exact mul_ne_zero (Real.sqrt_pos.2 hx_pos).ne'
      (Real.sin_pos_of_pos_of_lt_pi hlog_pos hlog_lt).ne'
  have hne₂ : ∀ x ∈ Ioo (Real.exp Real.pi) (Real.exp (2 * Real.pi)),
      Real.sqrt x * Real.sin (Real.log x) ≠ 0 := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos Real.pi) hx.1
    have hlog_gt : Real.pi < Real.log x := by
      simpa only [Real.log_exp] using (Real.log_lt_log (Real.exp_pos Real.pi) hx.1)
    have hlog_lt : Real.log x < 2 * Real.pi := by
      simpa only [Real.log_exp] using (Real.log_lt_log hx_pos hx.2)
    have hsin_neg : Real.sin (Real.log x) < 0 := by
      have hpos_shift : 0 < Real.sin (Real.log x - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlog_gt) (by linarith)
      have hsin_eq : Real.sin (Real.log x) = -Real.sin (Real.log x - Real.pi) := by
        have h1 := Real.sin_add_pi (Real.log x - Real.pi)
        rw [sub_add_cancel] at h1
        linarith
      linarith
    exact mul_ne_zero (Real.sqrt_pos.2 hx_pos).ne' hsin_neg.ne
  exact ⟨hx₀₁, hx₁₂, hq_cont, hq_anti, hsol, hy₀, hy₁, hy₂, hne₁, hne₂,
    sturm_convexity_strictAnti hx₀₁ hx₁₂ hq_cont hq_anti hsol hy₁ hy₂ hne₁ hne₂⟩

/-- Joint positive witness for `ODE.sturm_convexity_strictMono`: reflecting the Euler–Cauchy
witness to `[-exp (2π), -1]` gives `y x = √(-x) * sin (log (-x))` solving
`y'' + (5 / (4 x^2)) y = 0` with strictly increasing potential `q x = 5 / (4 x^2)` and shrinking
zero spacing. -/
theorem sturm_convexity_strictMono_eulerCauchy_witness :
    let q : ℝ → ℝ := fun x ↦ 5 / (4 * x ^ 2)
    let y : ℝ → ℝ := fun x ↦ Real.sqrt (-x) * Real.sin (Real.log (-x))
    let y' : ℝ → ℝ := fun x ↦
      -(Real.sin (Real.log (-x)) + 2 * Real.cos (Real.log (-x))) / (2 * Real.sqrt (-x))
    let x₀ : ℝ := -Real.exp (2 * Real.pi)
    let x₁ : ℝ := -Real.exp Real.pi
    let x₂ : ℝ := -1
    x₀ < x₁ ∧ x₁ < x₂ ∧ ContinuousOn q (Icc x₀ x₂) ∧ StrictMonoOn q (Icc x₀ x₂) ∧
      IsSturmLiouvilleSolOn (fun _ ↦ 1) q y y' (Icc x₀ x₂) ∧
      y x₀ = 0 ∧ y x₁ = 0 ∧ y x₂ = 0 ∧
      (∀ x ∈ Ioo x₀ x₁, y x ≠ 0) ∧ (∀ x ∈ Ioo x₁ x₂, y x ≠ 0) ∧
      x₂ - x₁ < x₁ - x₀ := by
  dsimp only
  obtain ⟨h₁, h₂, hq_cont, hq_anti, hsol, hy₀, hy₁, hy₂, hne₁, hne₂, _⟩ :=
    sturm_convexity_strictAnti_eulerCauchy_witness
  have hx₀₁ : -Real.exp (2 * Real.pi) < -Real.exp Real.pi := neg_lt_neg h₂
  have hx₁₂ : -Real.exp Real.pi < (-1 : ℝ) := neg_lt_neg h₁
  have hmaps : MapsTo (fun x : ℝ ↦ 0 - x) (Icc (-Real.exp (2 * Real.pi)) (-1))
      (Icc 1 (Real.exp (2 * Real.pi))) := fun x hx ↦ by
    dsimp only; rw [zero_sub]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmaps' : MapsTo (fun x : ℝ ↦ -x) (Icc (-Real.exp (2 * Real.pi)) (-1))
      (Icc 1 (Real.exp (2 * Real.pi))) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hq_cont_ref : ContinuousOn (fun x : ℝ ↦ 5 / (4 * x ^ 2))
      (Icc (-Real.exp (2 * Real.pi)) (-1)) := by
    have hc := hq_cont.comp continuous_neg.continuousOn hmaps'
    dsimp only [Function.comp_def] at hc
    simpa only [neg_sq] using hc
  have hq_mono_ref : StrictMonoOn (fun x : ℝ ↦ 5 / (4 * x ^ 2))
      (Icc (-Real.exp (2 * Real.pi)) (-1)) := fun a ha b hb hab ↦ by
    have hlt := hq_anti (hmaps' hb) (hmaps' ha) (neg_lt_neg hab)
    simpa only [neg_sq] using hlt
  have hsol_ref : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun x ↦ 5 / (4 * x ^ 2))
      (fun x ↦ Real.sqrt (-x) * Real.sin (Real.log (-x)))
      (fun x ↦ -(Real.sin (Real.log (-x)) + 2 * Real.cos (Real.log (-x))) / (2 * Real.sqrt (-x)))
      (Icc (-Real.exp (2 * Real.pi)) (-1)) := by
    have hraw := isSturmLiouvilleSolOn_comp_sub hsol hmaps
    simpa only [zero_sub, neg_sq, neg_div] using hraw
  have hy₀_ref : Real.sqrt (- -Real.exp (2 * Real.pi)) *
      Real.sin (Real.log (- -Real.exp (2 * Real.pi))) = 0 := by
    simpa only [neg_neg] using hy₂
  have hy₁_ref : Real.sqrt (- -Real.exp Real.pi) *
      Real.sin (Real.log (- -Real.exp Real.pi)) = 0 := by
    simpa only [neg_neg] using hy₁
  have hy₂_ref : Real.sqrt (-(-1 : ℝ)) * Real.sin (Real.log (-(-1 : ℝ))) = 0 := by
    simpa only [neg_neg] using hy₀
  have hne₁_ref : ∀ x ∈ Ioo (-Real.exp (2 * Real.pi)) (-Real.exp Real.pi),
      Real.sqrt (-x) * Real.sin (Real.log (-x)) ≠ 0 := fun x hx ↦
    hne₂ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hne₂_ref : ∀ x ∈ Ioo (-Real.exp Real.pi) (-1 : ℝ),
      Real.sqrt (-x) * Real.sin (Real.log (-x)) ≠ 0 := fun x hx ↦
    hne₁ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact ⟨hx₀₁, hx₁₂, hq_cont_ref, hq_mono_ref, hsol_ref, hy₀_ref, hy₁_ref, hy₂_ref,
    hne₁_ref, hne₂_ref,
    sturm_convexity_strictMono hx₀₁ hx₁₂ hq_cont_ref hq_mono_ref hsol_ref
      hy₀_ref hy₁_ref hne₁_ref hne₂_ref⟩

/-- Sharpness witness showing strict monotonicity of `q` is essential: the constant-potential
harmonic oscillator `(sin, cos)` with `q ≡ 1` on `[0, 2π]` satisfies both `MonotoneOn` and
`AntitoneOn`, solves `y'' + y = 0`, has consecutive zeros `0 < π < 2π`, and achieves exact
spacing equality `2π - π = π - 0`. -/
theorem sturm_convexity_sharpness_sin_witness :
    (0 : ℝ) < Real.pi ∧ Real.pi < 2 * Real.pi ∧
      ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (2 * Real.pi)) ∧
      MonotoneOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (2 * Real.pi)) ∧
      AntitoneOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (2 * Real.pi)) ∧
      IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) Real.sin Real.cos (Icc 0 (2 * Real.pi)) ∧
      Real.sin 0 = 0 ∧ Real.sin Real.pi = 0 ∧ Real.sin (2 * Real.pi) = 0 ∧
      (∀ x ∈ Ioo 0 Real.pi, Real.sin x ≠ 0) ∧
      (∀ x ∈ Ioo Real.pi (2 * Real.pi), Real.sin x ≠ 0) ∧
      2 * Real.pi - Real.pi = Real.pi - 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨hpi, by linarith, continuousOn_const, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl, isSturmLiouvilleSolOn_sin_cos _,
    Real.sin_zero, Real.sin_pi, by rw [Real.sin_two_mul, Real.sin_pi, mul_zero, zero_mul],
    ?_, ?_, by ring⟩
  · exact fun x hx ↦ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  · intro x hx
    have hpos : 0 < Real.sin (x - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hx.1) (by linarith [hx.2])
    have hsin_eq : Real.sin x = -Real.sin (x - Real.pi) := by
      have h1 := Real.sin_add_pi (x - Real.pi)
      rw [sub_add_cancel] at h1
      linarith
    linarith

end Witnesses

end ODE

end
