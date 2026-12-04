/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Normed.RegularNorm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Smooth, Regular, and Absolute Seminorms

Defines `κ`-smooth seminorms (`PaperLib.NormedSpace.IsSmoothSeminorm`), `(κ, ς)`-regular norms
(`PaperLib.NormedSpace.IsRegularNorm`), absolute norms on `EuclideanSpace ℝ ι`
(`PaperLib.NormedSpace.IsAbsoluteNorm`), and root-mean-square sign-flip symmetrization
(`PaperLib.NormedSpace.signAvgSeminorm`), together with pullback, duality characterizations,
monotonicity, and the non-smoothness witness for `ℓ₁` on `ℝ²`.

## Main declarations

* `PaperLib.NormedSpace.IsSmoothSeminorm`, `PaperLib.NormedSpace.isSmoothSeminorm_def`,
  `PaperLib.NormedSpace.isSmoothSeminorm_iff`,
  `PaperLib.NormedSpace.isSmoothSeminorm_iff_dualSeminorm_gradient_sub_le`,
  `PaperLib.NormedSpace.isSmoothSeminorm_iff_inner_gradient_sub_le`,
  `PaperLib.NormedSpace.IsSmoothSeminorm.mono`,
  `PaperLib.NormedSpace.IsSmoothSeminorm.comp_injective`,
  `PaperLib.NormedSpace.isSmoothSeminorm_one_normSeminorm`: `κ`-smooth norms and characterizations.
* `PaperLib.NormedSpace.IsRegularNorm`, `PaperLib.NormedSpace.isRegularNorm_def`,
  `PaperLib.NormedSpace.isRegularNorm_iff`, `PaperLib.NormedSpace.IsSmoothSeminorm.isRegularNorm`,
  `PaperLib.NormedSpace.IsRegularNorm.mono`, `PaperLib.NormedSpace.IsRegularNorm.of_withinFactor`,
  `PaperLib.NormedSpace.IsRegularNorm.comp_injective`,
  `PaperLib.NormedSpace.isRegularNorm_one_one_normSeminorm`: `(κ, ς)`-regular norms.
* `PaperLib.NormedSpace.IsAbsoluteNorm`, `PaperLib.NormedSpace.isAbsoluteNorm_def`,
  `PaperLib.NormedSpace.isAbsoluteNorm_iff`, `PaperLib.NormedSpace.IsAbsoluteNorm.le_of_abs_le`,
  `PaperLib.NormedSpace.IsAbsoluteNorm.monotone_of_nonneg`, `PaperLib.NormedSpace.signFlip`,
  `PaperLib.NormedSpace.signAvgSeminorm`, `PaperLib.NormedSpace.signAvgSeminorm_apply`,
  `PaperLib.NormedSpace.signAvgSeminorm_sq`, `PaperLib.NormedSpace.isAbsoluteNorm_signAvgSeminorm`,
  `PaperLib.NormedSpace.IsSmoothSeminorm.signAvgSeminorm`,
  `PaperLib.NormedSpace.WithinFactor.signAvgSeminorm`: absolute norms and quadratic sign-flip
  symmetrization.
* `PaperLib.NormedSpace.l1Seminorm`, `PaperLib.NormedSpace.l1Seminorm_apply`,
  `PaperLib.NormedSpace.isNorm_l1Seminorm`,
  `PaperLib.NormedSpace.not_isSmoothSeminorm_l1_fin_two`: sharpness witness showing `ℓ₁(ℝ²)` is not
  `κ`-smooth for any `κ`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace PaperLib.NormedSpace

section SmoothAndRegular

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A seminorm `p` on an inner product space is `κ`-smooth (`κ ≥ 1`) if it is a norm,
`x ↦ (p x)^2` is `C¹`, and `(p (x + h))^2 ≤ (p x)^2 + ⟪∇ (p ·)² x, h⟫_ℝ + κ * (p h)^2`. -/
def IsSmoothSeminorm (κ : ℝ) (p : Seminorm ℝ E) : Prop :=
  1 ≤ κ ∧ IsNorm p ∧ ContDiff ℝ 1 (fun x : E ↦ (p x) ^ 2) ∧
    ∀ x h : E, (p (x + h)) ^ 2 ≤
      (p x) ^ 2 + ⟪gradient (fun z : E ↦ (p z) ^ 2) x, h⟫_ℝ + κ * (p h) ^ 2

/-- Definitional characterization of `PaperLib.NormedSpace.IsSmoothSeminorm`. -/
theorem isSmoothSeminorm_def (κ : ℝ) (p : Seminorm ℝ E) :
    IsSmoothSeminorm κ p ↔
      1 ≤ κ ∧ IsNorm p ∧ ContDiff ℝ 1 (fun x : E ↦ (p x) ^ 2) ∧
        ∀ x h : E, (p (x + h)) ^ 2 ≤
          (p x) ^ 2 + ⟪gradient (fun z : E ↦ (p z) ^ 2) x, h⟫_ℝ + κ * (p h) ^ 2 := Iff.rfl

@[grind =]
theorem isSmoothSeminorm_iff (κ : ℝ) (p : Seminorm ℝ E) :
    IsSmoothSeminorm κ p ↔
      1 ≤ κ ∧ IsNorm p ∧ ContDiff ℝ 1 (fun x : E ↦ (p x) ^ 2) ∧
        ∀ x h : E, (p (x + h)) ^ 2 ≤
          (p x) ^ 2 + ⟪gradient (fun z : E ↦ (p z) ^ 2) x, h⟫_ℝ + κ * (p h) ^ 2 := Iff.rfl

omit [CompleteSpace E] in
private theorem convexOn_seminorm_sq (p : Seminorm ℝ E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ (p x) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : p (a • x + b • y) ≤ a * p x + b * p y := by
    calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = a * p x + b * p y := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 := pow_le_pow_left₀ (apply_nonneg p _) h1 2
  have h3 : (a * p x + b * p y) ^ 2 ≤ a * (p x) ^ 2 + b * (p y) ^ 2 := by
    have hdiff : a * (p x) ^ 2 + b * (p y) ^ 2 - (a * p x + b * p y) ^ 2 =
        a * b * (p x - p y) ^ 2 := by
      have : a = 1 - b := by linarith
      subst this; ring
    have hnn : 0 ≤ a * b * (p x - p y) ^ 2 := by positivity
    linarith
  exact h2.trans h3

/-- Characterization of `IsSmoothSeminorm κ p` via `2κ`-Lipschitz continuity of `∇ (p ·)²`. -/
theorem isSmoothSeminorm_iff_dualSeminorm_gradient_sub_le [FiniteDimensional ℝ E]
    (κ : ℝ) (p : Seminorm ℝ E) :
    IsSmoothSeminorm κ p ↔
      1 ≤ κ ∧ IsNorm p ∧ ContDiff ℝ 1 (fun x : E ↦ (p x) ^ 2) ∧
        ∀ x y : E, dualSeminorm p
          (gradient (fun z : E ↦ (p z) ^ 2) x - gradient (fun z : E ↦ (p z) ^ 2) y) ≤
            2 * κ * p (x - y) := by
  constructor
  · rintro ⟨hκ, hp, hc1, hquad⟩
    refine ⟨hκ, hp, hc1, ?_⟩
    have hq' : ∀ x ∈ Set.univ, ∀ h : E, x + h ∈ Set.univ →
        (p (x + h)) ^ 2 ≤ (p x) ^ 2 + ⟪h, gradient (fun z : E ↦ (p z) ^ 2) x⟫_ℝ +
          (2 * κ / 2) * (p h) ^ 2 := fun x _ h _ ↦ by
      rw [mul_div_cancel_left₀ κ two_ne_zero, real_inner_comm]; exact hquad x h
    have hlip := (convex_quad_upper_bound_iff_dualSeminorm_gradient_sub_le hp
      (by linarith) isOpen_univ convex_univ hc1.contDiffOn (convexOn_seminorm_sq p)).1 hq'
    intro x y; simpa [add_sub_cancel] using hlip y trivial (x - y) trivial
  · rintro ⟨hκ, hp, hc1, hlip⟩
    refine ⟨hκ, hp, hc1, ?_⟩
    have hlip' : ∀ x ∈ Set.univ, ∀ h : E, x + h ∈ Set.univ →
        dualSeminorm p (gradient (fun z : E ↦ (p z) ^ 2) (x + h) -
          gradient (fun z : E ↦ (p z) ^ 2) x) ≤ 2 * κ * p h := fun x _ h _ ↦ by
      simpa [add_sub_cancel_left] using hlip (x + h) x
    have hq := (convex_quad_upper_bound_iff_dualSeminorm_gradient_sub_le hp
      (by linarith) isOpen_univ convex_univ hc1.contDiffOn (convexOn_seminorm_sq p)).2 hlip'
    intro x h; have hstep := hq x trivial h trivial
    rwa [mul_div_cancel_left₀ κ two_ne_zero, real_inner_comm] at hstep

/-- Characterization of `IsSmoothSeminorm κ p` via directional gradient monotonicity. -/
theorem isSmoothSeminorm_iff_inner_gradient_sub_le [FiniteDimensional ℝ E]
    (κ : ℝ) (p : Seminorm ℝ E) :
    IsSmoothSeminorm κ p ↔
      1 ≤ κ ∧ IsNorm p ∧ ContDiff ℝ 1 (fun x : E ↦ (p x) ^ 2) ∧
        ∀ x h : E, ⟪h, gradient (fun z : E ↦ (p z) ^ 2) (x + h) -
          gradient (fun z : E ↦ (p z) ^ 2) x⟫_ℝ ≤ 2 * κ * (p h) ^ 2 := by
  constructor
  · rintro ⟨hκ, hp, hc1, hquad⟩
    refine ⟨hκ, hp, hc1, ?_⟩
    have hq' : ∀ x ∈ Set.univ, ∀ h : E, x + h ∈ Set.univ →
        (p (x + h)) ^ 2 ≤ (p x) ^ 2 + ⟪h, gradient (fun z : E ↦ (p z) ^ 2) x⟫_ℝ +
          (2 * κ / 2) * (p h) ^ 2 := fun x _ h _ ↦ by
      rw [mul_div_cancel_left₀ κ two_ne_zero, real_inner_comm]; exact hquad x h
    have hdir := (convex_quad_upper_bound_iff_inner_gradient_sub_le hp
      (by linarith) isOpen_univ convex_univ hc1.contDiffOn (convexOn_seminorm_sq p)).1 hq'
    intro x h; exact hdir x trivial h trivial
  · rintro ⟨hκ, hp, hc1, hdir⟩
    refine ⟨hκ, hp, hc1, ?_⟩
    have hq := (convex_quad_upper_bound_iff_inner_gradient_sub_le hp
      (by linarith) isOpen_univ convex_univ hc1.contDiffOn (convexOn_seminorm_sq p)).2
      (fun x _ h _ ↦ hdir x h)
    intro x h; have hstep := hq x trivial h trivial
    rwa [mul_div_cancel_left₀ κ two_ne_zero, real_inner_comm] at hstep

/-- Monotonicity of `IsSmoothSeminorm` in the smoothness parameter `κ`. -/
theorem IsSmoothSeminorm.mono {κ₁ κ₂ : ℝ} {p : Seminorm ℝ E}
    (hp : IsSmoothSeminorm κ₁ p) (hκ : κ₁ ≤ κ₂) : IsSmoothSeminorm κ₂ p := by
  obtain ⟨h1, hnorm, hc1, hquad⟩ := hp
  refine ⟨h1.trans hκ, hnorm, hc1, fun x h ↦ (hquad x h).trans ?_⟩
  nlinarith [sq_nonneg (p h)]

/-- Pullback of a `κ`-smooth norm along an injective linear map from a finite-dimensional real
inner product space is `κ`-smooth. -/
theorem IsSmoothSeminorm.comp_injective {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {κ : ℝ} {p : Seminorm ℝ E}
    (hp : IsSmoothSeminorm κ p) {L : F →ₗ[ℝ] E} (hL : Function.Injective L) :
    IsSmoothSeminorm κ (p.comp L) := by
  obtain ⟨hκ, hnorm, hc1, hquad⟩ := hp
  let Lc : F →L[ℝ] E := L.toContinuousLinearMap
  have hfun : (fun x : F ↦ ((p.comp L) x) ^ 2) = (fun z : E ↦ (p z) ^ 2) ∘ Lc := rfl
  refine ⟨hκ, hnorm.comp_injective hL, hfun ▸ hc1.comp Lc.contDiff, fun x h ↦ ?_⟩
  have hgrad : ⟪gradient (fun z : F ↦ ((p.comp L) z) ^ 2) x, h⟫_ℝ =
      ⟪gradient (fun z : E ↦ (p z) ^ 2) (L x), L h⟫_ℝ := by
    rw [inner_gradient_left, inner_gradient_left, hfun]
    have hdiffE : DifferentiableAt ℝ (fun z : E ↦ (p z) ^ 2) (Lc x) :=
      hc1.differentiable one_ne_zero (Lc x)
    rw [fderiv_comp x hdiffE Lc.differentiableAt, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.fderiv]
    rfl
  rw [hgrad]
  simpa only [Seminorm.comp_apply, map_add] using hquad (L x) (L h)

/-- The ambient Euclidean norm `normSeminorm ℝ E` is `1`-smooth. -/
theorem isSmoothSeminorm_one_normSeminorm : IsSmoothSeminorm 1 (normSeminorm ℝ E) := by
  have hc1 : ContDiff ℝ 1 (fun x : E ↦ (normSeminorm ℝ E x) ^ 2) := by
    rw [show (fun x : E ↦ (normSeminorm ℝ E x) ^ 2) = fun x : E ↦ ⟪x, x⟫_ℝ from
      funext fun x ↦ by simp]
    exact ContDiff.inner ℝ contDiff_id contDiff_id
  refine ⟨le_rfl, isNorm_normSeminorm, hc1, fun x h ↦ ?_⟩
  have hgrad : gradient (fun z : E ↦ (normSeminorm ℝ E z) ^ 2) x = (2 : ℝ) • x := by
    rw [show (fun z : E ↦ (normSeminorm ℝ E z) ^ 2) = fun z : E ↦ ‖z - 0‖ ^ 2 from
      funext fun z ↦ by simp, TauCeti.gradient_norm_sq_sub, sub_zero]
  rw [hgrad, real_inner_smul_left]
  simp only [coe_normSeminorm, one_mul, norm_add_sq_real]; linarith

/-- A seminorm `p` is `(κ, ς)`-regular (`κ, ς ≥ 1`) if it is a norm and lies within factor `ς`
of some `κ`-smooth norm `q`. -/
def IsRegularNorm (κ ς : ℝ) (p : Seminorm ℝ E) : Prop :=
  1 ≤ κ ∧ 1 ≤ ς ∧ IsNorm p ∧ ∃ q : Seminorm ℝ E, IsSmoothSeminorm κ q ∧ WithinFactor ς p q

/-- Definitional characterization of `PaperLib.NormedSpace.IsRegularNorm`. -/
theorem isRegularNorm_def (κ ς : ℝ) (p : Seminorm ℝ E) :
    IsRegularNorm κ ς p ↔
      1 ≤ κ ∧ 1 ≤ ς ∧ IsNorm p ∧
        ∃ q : Seminorm ℝ E, IsSmoothSeminorm κ q ∧ WithinFactor ς p q := Iff.rfl

/-- Equivalence form of `PaperLib.NormedSpace.IsRegularNorm`. -/
theorem isRegularNorm_iff (κ ς : ℝ) (p : Seminorm ℝ E) :
    IsRegularNorm κ ς p ↔
      1 ≤ κ ∧ 1 ≤ ς ∧ IsNorm p ∧
        ∃ q : Seminorm ℝ E, IsSmoothSeminorm κ q ∧ WithinFactor ς p q := Iff.rfl

/-- Every `κ`-smooth norm is `(κ, 1)`-regular. -/
theorem IsSmoothSeminorm.isRegularNorm {κ : ℝ} {p : Seminorm ℝ E} (hp : IsSmoothSeminorm κ p) :
    IsRegularNorm κ 1 p := ⟨hp.1, le_rfl, hp.2.1, p, hp, WithinFactor.refl p⟩

/-- Monotonicity of `IsRegularNorm` in both parameters `κ` and `ς`. -/
theorem IsRegularNorm.mono {κ₁ κ₂ ς₁ ς₂ : ℝ} {p : Seminorm ℝ E}
    (hp : IsRegularNorm κ₁ ς₁ p) (hκ : κ₁ ≤ κ₂) (hς : ς₁ ≤ ς₂) :
    IsRegularNorm κ₂ ς₂ p := by
  obtain ⟨h1, h2, hnorm, q, hq, hwf⟩ := hp
  exact ⟨h1.trans hκ, h2.trans hς, hnorm, q, hq.mono hκ, hwf.mono hς⟩

/-- A seminorm within factor `α` of a `(κ, ς)`-regular norm is `(κ, α * ς)`-regular. -/
theorem IsRegularNorm.of_withinFactor {κ ς α : ℝ} {p q : Seminorm ℝ E}
    (hq : IsRegularNorm κ ς q) (hpq : WithinFactor α p q) :
    IsRegularNorm κ (α * ς) p := by
  obtain ⟨hκ, hς, hnorm, r, hr, hqr⟩ := hq
  exact ⟨hκ, one_le_mul_of_one_le_of_one_le ((withinFactor_iff _ _ _).1 hpq).1 hς,
    hpq.isNorm_iff.2 hnorm, r, hr, hpq.trans hqr⟩

/-- Pullback of a `(κ, ς)`-regular norm along an injective linear map from a finite-dimensional
real inner product space is `(κ, ς)`-regular. -/
theorem IsRegularNorm.comp_injective {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {κ ς : ℝ} {p : Seminorm ℝ E} (hp : IsRegularNorm κ ς p)
    {L : F →ₗ[ℝ] E} (hL : Function.Injective L) :
    IsRegularNorm κ ς (p.comp L) := by
  obtain ⟨hκ, hς, hnorm, q, hq, hwf⟩ := hp
  exact ⟨hκ, hς, hnorm.comp_injective hL, q.comp L, hq.comp_injective hL, hwf.comp L⟩

/-- The ambient Euclidean norm `normSeminorm ℝ E` is `(1, 1)`-regular. -/
theorem isRegularNorm_one_one_normSeminorm : IsRegularNorm 1 1 (normSeminorm ℝ E) :=
  isSmoothSeminorm_one_normSeminorm.isRegularNorm

end SmoothAndRegular

/-! ### Absolute norms and quadratic sign-flip symmetrization -/

section AbsoluteNorm

variable {ι : Type*}

/-- A seminorm on `EuclideanSpace ℝ ι` is an absolute norm if it is definite and depends only
on the coordinatewise absolute values `|x_i|`. -/
def IsAbsoluteNorm (p : Seminorm ℝ (EuclideanSpace ℝ ι)) : Prop :=
  IsNorm p ∧ ∀ x y : EuclideanSpace ℝ ι, (∀ i, |x.ofLp i| = |y.ofLp i|) → p x = p y

/-- Definitional characterization of `PaperLib.NormedSpace.IsAbsoluteNorm`. -/
theorem isAbsoluteNorm_def (p : Seminorm ℝ (EuclideanSpace ℝ ι)) :
    IsAbsoluteNorm p ↔
      IsNorm p ∧ ∀ x y : EuclideanSpace ℝ ι, (∀ i, |x.ofLp i| = |y.ofLp i|) → p x = p y := Iff.rfl

/-- Equivalence form of `PaperLib.NormedSpace.IsAbsoluteNorm`. -/
theorem isAbsoluteNorm_iff (p : Seminorm ℝ (EuclideanSpace ℝ ι)) :
    IsAbsoluteNorm p ↔
      IsNorm p ∧ ∀ x y : EuclideanSpace ℝ ι, (∀ i, |x.ofLp i| = |y.ofLp i|) → p x = p y := Iff.rfl

private theorem IsAbsoluteNorm.le_of_abs_le_single {p : Seminorm ℝ (EuclideanSpace ℝ ι)}
    (hp : IsAbsoluteNorm p) {x y : EuclideanSpace ℝ ι} {k : ι}
    (hagree : ∀ i, i ≠ k → x.ofLp i = y.ofLp i) (hk : |x.ofLp k| ≤ |y.ofLp k|) :
    p x ≤ p y := by
  classical
  by_cases hyk : y.ofLp k = 0
  · have hxk : x.ofLp k = 0 := abs_nonpos_iff.1 (hk.trans (by simp [hyk]))
    rw [show x = y by
      ext i
      rcases eq_or_ne i k with rfl | hik
      · rw [hxk, hyk]
      · exact hagree i hik]
  · let y' : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update y.ofLp k (-(y.ofLp k)))
    have hy' : p y' = p y := hp.2 y' y fun i ↦ by
      simp only [y', Function.update_apply]; split_ifs with h
      · subst h; simp
      · rfl
    set t : ℝ := (1 + x.ofLp k / y.ofLp k) / 2
    have hratio_bounds := abs_le.1 ((abs_div _ _).trans_le (div_le_one (abs_pos.2 hyk) |>.2 hk))
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    have hcomb : x = t • y + (1 - t) • y' := by
      ext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        y', Function.update_apply]
      by_cases hik : i = k
      · subst hik; simp only [ite_true]
        rw [show t * y.ofLp i + (1 - t) * -y.ofLp i = (2 * t - 1) * y.ofLp i by ring]
        dsimp [t]; field_simp [hyk]; ring
      · simp only [hik, ite_false]; rw [hagree i hik]; ring
    calc p x = p (t • y + (1 - t) • y') := by rw [hcomb]
      _ ≤ p (t • y) + p ((1 - t) • y') := map_add_le_add p _ _
      _ = t * p y + (1 - t) * p y' := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht0, abs_of_nonneg ht1]
      _ = p y := by rw [hy']; ring

/-- An absolute norm is monotone with respect to coordinatewise absolute value:
if `|x_i| ≤ |y_i|` for all `i`, then `p x ≤ p y`. -/
theorem IsAbsoluteNorm.le_of_abs_le [Finite ι] {p : Seminorm ℝ (EuclideanSpace ℝ ι)}
    (hp : IsAbsoluteNorm p) {x y : EuclideanSpace ℝ ι}
    (hxy : ∀ i, |x.ofLp i| ≤ |y.ofLp i|) : p x ≤ p y := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∀ x y : EuclideanSpace ℝ ι,
      (∀ i, i ∉ s → x.ofLp i = y.ofLp i) → (∀ i, |x.ofLp i| ≤ |y.ofLp i|) → p x ≤ p y from
    h Finset.univ x y (fun i hi ↦ absurd (Finset.mem_univ i) hi) hxy
  intro s; induction s using Finset.induction_on with
  | empty => intro x y hagree _; rw [show x = y by ext i; exact hagree i (Finset.notMem_empty i)]
  | insert k s hks ih =>
    intro x y hagree habs
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update y.ofLp k (x.ofLp k))
    have hxz : p x ≤ p z := ih x z
      (fun i hi ↦ by
        by_cases hik : i = k
        · subst hik; simp [z]
        · simp only [z, Function.update_of_ne hik]; exact hagree i (by simp [hik, hi]))
      (fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp [z]
        · simp only [z, Function.update_of_ne hik]; exact habs i)
    exact hxz.trans (hp.le_of_abs_le_single (k := k)
      (fun i hik ↦ by simp [z, Function.update_of_ne hik])
      (by simp only [z, Function.update_self]; exact habs k))

/-- An absolute norm is coordinatewise monotone on the nonnegative orthant. -/
theorem IsAbsoluteNorm.monotone_of_nonneg [Finite ι] {p : Seminorm ℝ (EuclideanSpace ℝ ι)}
    (hp : IsAbsoluteNorm p) {x y : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x.ofLp i) (hxy : ∀ i, x.ofLp i ≤ y.ofLp i) : p x ≤ p y :=
  hp.le_of_abs_le fun i ↦ by
    rw [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))]; exact hxy i

variable [Fintype ι]

/-- Coordinate sign-flip linear isometry equivalence on `EuclideanSpace ℝ ι` determined by
`s : ι → Bool` (keeping coordinate `i` when `s i = false` and negating it when `s i = true`). -/
noncomputable def signFlip (s : ι → Bool) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦ if s i then -(x.ofLp i) else x.ofLp i
  invFun x := WithLp.toLp 2 fun i ↦ if s i then -(x.ofLp i) else x.ofLp i
  map_add' x y := by
    ext i; by_cases hs : s i
    · simp only [hs, ite_true, WithLp.ofLp_add, Pi.add_apply]; ring
    · simp [hs]
  map_smul' c x := by ext i; by_cases hs : s i <;> simp [hs]
  left_inv x := by ext i; by_cases hs : s i <;> simp [hs]
  right_inv x := by ext i; by_cases hs : s i <;> simp [hs]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : s i <;> simp [hs]

@[simp]
theorem signFlip_apply (s : ι → Bool) (x : EuclideanSpace ℝ ι) (i : ι) :
    (signFlip s x).ofLp i = if s i then -(x.ofLp i) else x.ofLp i := by
  rw [signFlip]; rfl

@[simp]
theorem signFlip_symm (s : ι → Bool) : (signFlip s).symm = signFlip s := by ext x i; rfl

/-- Root-mean-square sign-flip symmetrization of a seminorm `p` on `EuclideanSpace ℝ ι`:
`signAvgSeminorm p x = (2^{-|ι|} ∑_{s : ι → Bool} (p (signFlip s x))²)^{1/2}`. -/
noncomputable def signAvgSeminorm [DecidableEq ι] (p : Seminorm ℝ (EuclideanSpace ℝ ι)) :
    Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of
    (fun x ↦ Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2))
    (fun x y ↦ by
      have hcard : (0 : ℝ) < (2 ^ Fintype.card ι : ℝ)⁻¹ := by positivity
      have htri : ∀ s : ι → Bool, p (signFlip s (x + y)) ≤
          p (signFlip s x) + p (signFlip s y) := fun s ↦ by
        rw [map_add]; exact map_add_le_add p _ _
      let u : EuclideanSpace ℝ (ι → Bool) := WithLp.toLp 2 fun s ↦ p (signFlip s x)
      let v : EuclideanSpace ℝ (ι → Bool) := WithLp.toLp 2 fun s ↦ p (signFlip s y)
      let w : EuclideanSpace ℝ (ι → Bool) := WithLp.toLp 2 fun s ↦ p (signFlip s (x + y))
      have hw_le : ‖w‖ ≤ ‖u + v‖ := by
        simp only [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ ↦ ?_)
        simp only [Real.norm_eq_abs, sq_abs, w, u, v, WithLp.ofLp_add, Pi.add_apply]
        exact pow_le_pow_left₀ (apply_nonneg p _) (htri s) 2
      have hmink : ‖w‖ ≤ ‖u‖ + ‖v‖ := hw_le.trans (norm_add_le u v)
      have hscale : ∀ (z : EuclideanSpace ℝ (ι → Bool)),
          Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (z.ofLp s) ^ 2) =
            Real.sqrt (2 ^ Fintype.card ι : ℝ)⁻¹ * ‖z‖ := fun z ↦ by
        rw [Real.sqrt_mul hcard.le, EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
      calc Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s, (p (signFlip s (x + y))) ^ 2)
          = Real.sqrt (2 ^ Fintype.card ι : ℝ)⁻¹ * ‖w‖ := hscale w
        _ ≤ Real.sqrt (2 ^ Fintype.card ι : ℝ)⁻¹ * (‖u‖ + ‖v‖) :=
            mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 ^ Fintype.card ι : ℝ)⁻¹ * ‖u‖ +
              Real.sqrt (2 ^ Fintype.card ι : ℝ)⁻¹ * ‖v‖ := mul_add _ _ _
        _ = Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s, (p (signFlip s x)) ^ 2) +
              Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s, (p (signFlip s y)) ^ 2) := by
            rw [← hscale u, ← hscale v])
    (fun c x ↦ by
      simp only [map_smul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum]
      rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)])

/-- Explicit formula for `PaperLib.NormedSpace.signAvgSeminorm`. -/
theorem signAvgSeminorm_apply [DecidableEq ι] (p : Seminorm ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    signAvgSeminorm p x =
      Real.sqrt ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2) := by
  rw [signAvgSeminorm]; rfl

/-- The square of `signAvgSeminorm p` is the arithmetic mean of `(p (signFlip s x))^2`. -/
theorem signAvgSeminorm_sq [DecidableEq ι] (p : Seminorm ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    (signAvgSeminorm p x) ^ 2 =
      (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- If `p` is definite, then `signAvgSeminorm p` is an absolute norm. -/
theorem isAbsoluteNorm_signAvgSeminorm [DecidableEq ι] {p : Seminorm ℝ (EuclideanSpace ℝ ι)}
    (hp : IsNorm p) : IsAbsoluteNorm (signAvgSeminorm p) := by
  classical
  constructor
  · rw [isNorm_iff]
    intro x hx
    have hsq : (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 = 0 := by
      rw [← signAvgSeminorm_sq, hx, zero_pow two_ne_zero]
    have hsum : ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 = 0 :=
      (mul_eq_zero.1 hsq).resolve_left (by positivity)
    have h0 : (p (signFlip (fun _ ↦ false) x)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).1 hsum
        (fun _ ↦ false) (Finset.mem_univ _)
    have hpx : p x = 0 := by
      have : signFlip (fun _ ↦ false) x = x := by ext i; simp
      rw [this] at h0; exact sq_eq_zero_iff.1 h0
    exact (isNorm_iff p).1 hp x hpx
  · intro x y habs
    let t : ι → Bool := fun i ↦ decide (x.ofLp i ≠ y.ofLp i)
    have hy_eq : y = signFlip t x := by
      ext i; rw [signFlip_apply]
      by_cases hxy : x.ofLp i = y.ofLp i
      · simp [t, hxy]
      · have ht : t i = true := by simp [t, hxy]
        simp only [ht, ↓reduceIte]
        rcases abs_eq_abs.1 (habs i) with h | h
        · exact absurd h hxy
        · linarith
    rw [hy_eq, signAvgSeminorm_apply, signAvgSeminorm_apply]
    congr 2
    let e : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun s i ↦ xor (s i) (t i)
        invFun := fun s i ↦ xor (s i) (t i)
        left_inv := fun s ↦ funext fun i ↦ by cases hs : s i <;> cases ht : t i <;> simp [hs, ht]
        right_inv := fun s ↦ funext fun i ↦ by cases hs : s i <;> cases ht : t i <;> simp [hs, ht] }
    refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).symm
    have hcomp : signFlip s (signFlip t x) = signFlip (e s) x := by
      ext i; simp only [signFlip_apply, e, Equiv.coe_fn_mk]
      cases hs : s i <;> cases ht : t i <;> simp
    rw [hcomp]

/-- `signAvgSeminorm` preserves `κ`-smoothness. -/
theorem IsSmoothSeminorm.signAvgSeminorm [DecidableEq ι] {κ : ℝ}
    {p : Seminorm ℝ (EuclideanSpace ℝ ι)} (hp : IsSmoothSeminorm κ p) :
    IsSmoothSeminorm κ (PaperLib.NormedSpace.signAvgSeminorm p) := by
  obtain ⟨hκ, hnorm, hc1, hquad⟩ := hp
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ (PaperLib.NormedSpace.signAvgSeminorm p x) ^ 2) =
      fun x ↦ (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 :=
    funext fun x ↦ signAvgSeminorm_sq p x
  have hterm_c1 : ∀ s : ι → Bool, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦
      (p (signFlip s x)) ^ 2) := fun s ↦
    hc1.comp (signFlip s).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hsum_c1 : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ ι ↦ (PaperLib.NormedSpace.signAvgSeminorm p x) ^ 2) := by
    rw [hfun]; exact contDiff_const.mul (ContDiff.sum fun s _ ↦ hterm_c1 s)
  refine ⟨hκ, (isAbsoluteNorm_signAvgSeminorm hnorm).1, hsum_c1, fun x h ↦ ?_⟩
  have hgrad_inner : ⟪gradient (fun z ↦ (PaperLib.NormedSpace.signAvgSeminorm p z) ^ 2) x, h⟫_ℝ =
      (2 ^ Fintype.card ι : ℝ)⁻¹ *
        ∑ s : ι → Bool, ⟪gradient (fun z ↦ (p z) ^ 2) (signFlip s x), signFlip s h⟫_ℝ := by
    have hdiff_s : ∀ s : ι → Bool, HasFDerivAt (fun z ↦ (p (signFlip s z)) ^ 2)
        ((fderiv ℝ (fun z ↦ (p z) ^ 2) (signFlip s x)).comp
          (signFlip s).toContinuousLinearEquiv.toContinuousLinearMap) x := fun s ↦
      (hc1.differentiable one_ne_zero (signFlip s x)).hasFDerivAt.comp x
        (signFlip s).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hderiv_all : HasFDerivAt (fun z ↦ (PaperLib.NormedSpace.signAvgSeminorm p z) ^ 2)
        ((2 ^ Fintype.card ι : ℝ)⁻¹ •
          ∑ s : ι → Bool, (fderiv ℝ (fun z ↦ (p z) ^ 2) (signFlip s x)).comp
            (signFlip s).toContinuousLinearEquiv.toContinuousLinearMap) x := by
      rw [hfun]
      exact (HasFDerivAt.fun_sum fun s _ ↦ hdiff_s s).const_smul (2 ^ Fintype.card ι : ℝ)⁻¹
    rw [inner_gradient_left, hderiv_all.fderiv]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, inner_gradient_left]
    rfl
  rw [hgrad_inner, signAvgSeminorm_sq, signAvgSeminorm_sq, signAvgSeminorm_sq]
  have hc : (0 : ℝ) ≤ (2 ^ Fintype.card ι : ℝ)⁻¹ := by positivity
  calc (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s (x + h))) ^ 2
      ≤ (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool,
          ((p (signFlip s x)) ^ 2 +
            ⟪gradient (fun z ↦ (p z) ^ 2) (signFlip s x), signFlip s h⟫_ℝ +
            κ * (p (signFlip s h)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hc
        rw [map_add]; exact hquad (signFlip s x) (signFlip s h)
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 +
          (2 ^ Fintype.card ι : ℝ)⁻¹ *
            ∑ s : ι → Bool, ⟪gradient (fun z ↦ (p z) ^ 2) (signFlip s x), signFlip s h⟫_ℝ +
          κ * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s h)) ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- If an absolute norm `r` is within factor `ς` of `p`, then `r` is also within factor `ς` of
`signAvgSeminorm p`. -/
theorem WithinFactor.signAvgSeminorm [DecidableEq ι] {ς : ℝ}
    {r p : Seminorm ℝ (EuclideanSpace ℝ ι)} (hr : IsAbsoluteNorm r) (hrp : WithinFactor ς r p) :
    WithinFactor ς r (PaperLib.NormedSpace.signAvgSeminorm p) := by
  obtain ⟨hς1, hrp2⟩ := (withinFactor_iff _ _ _).1 hrp
  have hς : 0 < ς := lt_of_lt_of_le zero_lt_one hς1
  have hcard : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
  have hinv_card : (2 ^ Fintype.card ι : ℝ)⁻¹ * (Fintype.card (ι → Bool) : ℝ) = 1 := by
    rw [hcard, inv_mul_cancel₀ (by positivity)]
  rw [withinFactor_iff]
  refine ⟨hς1, fun x ↦ ?_⟩
  have hr_flip : ∀ s : ι → Bool, r (signFlip s x) = r x := fun s ↦
    hr.2 (signFlip s x) x fun i ↦ by simp only [signFlip_apply]; split_ifs <;> simp
  have hlower_sq : (ς⁻¹ * PaperLib.NormedSpace.signAvgSeminorm p x) ^ 2 ≤ (r x) ^ 2 := by
    rw [mul_pow, signAvgSeminorm_sq]
    have hsum : ∑ s : ι → Bool, (p (signFlip s x)) ^ 2 ≤
        ∑ _s : ι → Bool, (ς * r x) ^ 2 := Finset.sum_le_sum fun s _ ↦ by
      have h1 := (hrp2 (signFlip s x)).1; rw [hr_flip s] at h1
      exact pow_le_pow_left₀ (apply_nonneg p _) ((inv_mul_le_iff₀ hς).1 h1) 2
    calc (ς⁻¹) ^ 2 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s, (p (signFlip s x)) ^ 2)
        ≤ (ς⁻¹) ^ 2 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ _s : ι → Bool, (ς * r x) ^ 2) := by gcongr
      _ = (ς⁻¹) ^ 2 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * (Fintype.card (ι → Bool) : ℝ) *
            (ς * r x) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ = (r x) ^ 2 := by rw [hinv_card, one_mul, mul_pow]; field_simp [hς.ne']
  have hupper_sq : (r x) ^ 2 ≤ (ς * PaperLib.NormedSpace.signAvgSeminorm p x) ^ 2 := by
    rw [mul_pow, signAvgSeminorm_sq]
    have hsum : ∑ _s : ι → Bool, (r x) ^ 2 ≤
        ∑ s : ι → Bool, (ς * p (signFlip s x)) ^ 2 := Finset.sum_le_sum fun s _ ↦ by
      have h2 := (hrp2 (signFlip s x)).2; rw [hr_flip s] at h2
      exact pow_le_pow_left₀ (apply_nonneg r _) h2 2
    calc (r x) ^ 2 = (2 ^ Fintype.card ι : ℝ)⁻¹ * (Fintype.card (ι → Bool) : ℝ) * (r x) ^ 2 := by
          rw [hinv_card, one_mul]
      _ = (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ _s : ι → Bool, (r x) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ (2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (ς * p (signFlip s x)) ^ 2 := by gcongr
      _ = ς ^ 2 * ((2 ^ Fintype.card ι : ℝ)⁻¹ * ∑ s : ι → Bool, (p (signFlip s x)) ^ 2) := by
          simp only [mul_pow, ← Finset.mul_sum]; ring
  exact ⟨le_of_sq_le_sq hlower_sq (apply_nonneg r x),
    le_of_sq_le_sq hupper_sq (mul_nonneg hς.le (apply_nonneg _ x))⟩

end AbsoluteNorm

/-! ### Non-vacuity and sharpness witness: `ℓ₁` on `ℝ²` is not smooth -/

section Sharpness

/-- The `ℓ₁` norm on `EuclideanSpace ℝ ι`, defined by `x ↦ ∑ i, |x_i|`. -/
noncomputable def l1Seminorm (ι : Type*) [Fintype ι] : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (fun x ↦ ∑ i, |x.ofLp i|)
    (fun x y ↦ (Finset.sum_le_sum fun i _ ↦ abs_add_le _ _).trans_eq Finset.sum_add_distrib)
    (fun c x ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs,
        ← Finset.mul_sum])

@[simp]
theorem l1Seminorm_apply {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    l1Seminorm ι x = ∑ i, |x.ofLp i| := by
  rw [l1Seminorm]; rfl

/-- The `ℓ₁` seminorm on `EuclideanSpace ℝ ι` is definite. -/
theorem isNorm_l1Seminorm (ι : Type*) [Fintype ι] : IsNorm (l1Seminorm ι) := by
  rw [isNorm_iff]
  intro x hx
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).1 hx
  ext i; exact abs_eq_zero.1 (hzero i (Finset.mem_univ i))

/-- Sharpness witness: the `ℓ₁` norm on `EuclideanSpace ℝ (Fin 2)` is not `κ`-smooth for any
`κ : ℝ`, because its square is not differentiable at `(1, 0)`. -/
theorem not_isSmoothSeminorm_l1_fin_two (κ : ℝ) :
    ¬ IsSmoothSeminorm κ (l1Seminorm (Fin 2)) := by
  rintro ⟨_, _, hc1, _⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ (l1Seminorm (Fin 2) (e₀ + t • e₁)) ^ 2) 0 := by
    simpa [Function.comp_def] using
      (hc1.differentiable one_ne_zero (e₀ + (0 : ℝ) • e₁)).comp 0
        (show DifferentiableAt ℝ (fun t : ℝ ↦ e₀ + t • e₁) 0 by fun_prop)
  have hformula : (fun t : ℝ ↦ (l1Seminorm (Fin 2) (e₀ + t • e₁)) ^ 2) =
      fun t : ℝ ↦ (1 + |t|) ^ 2 := by
    ext t; simp [l1Seminorm_apply, Fin.sum_univ_two, e₀, e₁]
  rw [hformula] at hdiff
  set d := deriv (fun t : ℝ ↦ (1 + |t|) ^ 2) 0
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + |t|) ^ 2) d 0 := hdiff.hasDerivAt
  have hright : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2)) (𝓝[>] 0)
      (𝓝 2) := by
    refine (show Tendsto (fun t : ℝ ↦ 2 + t) (𝓝[>] 0) (𝓝 2) from by
      have hc : Continuous fun t : ℝ ↦ (2 : ℝ) + t := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_of_pos ht, abs_zero]; field_simp [ht.ne']; ring
  have hleft : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 + |t|) ^ 2 - (1 + |(0 : ℝ)|) ^ 2)) (𝓝[<] 0)
      (𝓝 (-2)) := by
    refine (show Tendsto (fun t : ℝ ↦ -2 + t) (𝓝[<] 0) (𝓝 (-2)) from by
      have hc : Continuous fun t : ℝ ↦ (-2 : ℝ) + t := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [abs_of_neg ht, abs_zero]; field_simp [ht.ne]; ring
  have hd_eq2 : d = 2 := tendsto_nhds_unique
    (by simpa [smul_eq_mul, zero_add] using hd.tendsto_slope_zero_right) hright
  have hd_eq_neg2 : d = -2 := tendsto_nhds_unique
    (by simpa [smul_eq_mul, zero_add] using hd.tendsto_slope_zero_left) hleft
  linarith

end Sharpness

end PaperLib.NormedSpace
