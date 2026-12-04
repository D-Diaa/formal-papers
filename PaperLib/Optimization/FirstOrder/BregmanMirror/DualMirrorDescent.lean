module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Dual Relative Smoothness and Dual Mirror Descent

This module develops dual relative smoothness and the convergence theory of dual mirror descent
(also known as Hamiltonian descent / dual-space Bregman gradient descent) on real Hilbert spaces:

1. **Dual relative smoothness (`PaperLib.Optimization.IsDualRelSmoothOn`,
   `PaperLib.Optimization.IsDualRelSmooth`)**: an objective `f : H → ℝ` is `L`-relatively smooth
   in the dual sense with respect to a dual potential `phiStar : H → ℝ` on `S : Set H` if `0 < L`
   and `D_{phiStar}(∇f(x), ∇f(y)) ≤ L * D_f(y, x)` for all `x, y ∈ S`, together with the Legendre
   duality bridge `PaperLib.Optimization.isDualRelSmoothOn_of_bregman_grad_le` connecting dual
   relative smoothness to primal relative smoothness of `phiStar` with respect to the Legendre
   conjugate `fStar`.
2. **Dual mirror descent step and sequence (`PaperLib.Optimization.dualMirrorStep`,
   `PaperLib.Optimization.dualMirrorSeq`)**: the primal-dual update
   `x⁺ = x - (1 / L) • ∇phiStar(∇f(x))` and its iteration sequence.
3. **One-step descent and residual monotonicity**:
   `PaperLib.Optimization.dualMirrorStep_descentOn`,
   `PaperLib.Optimization.dualMirrorStep_descent`,
   `PaperLib.Optimization.dualMirrorStep_descent_one`,
   `PaperLib.Optimization.bregmanDivergence_dualMirrorStep_le`, and
   `PaperLib.Optimization.bregmanDivergence_dualMirrorSeq_antitone`.
4. **Sublinear $O(1/k)$ convergence**:
   `PaperLib.Optimization.dualMirrorSeq_bregmanDivergence_le`,
   `PaperLib.Optimization.dualMirrorSeq_phiStar_sub_le`, and
   `PaperLib.Optimization.dualMirrorSeq_phiStar_le` establishing
   `D_{phiStar}(∇f(x_k), 0) ≤ (L / k) * (f(x₀) - f(xStar))` for `0 < k`.
5. **Mirror Polyak–Łojasiewicz linear convergence and parameter bound**:
   `PaperLib.Optimization.mu_le_of_isDualRelSmooth`,
   `PaperLib.Optimization.dualMirrorSeq_linear_convergence`,
   `PaperLib.Optimization.dualMirrorSeq_linear_convergence_of_le`, and
   `PaperLib.Optimization.dualMirrorSeq_linear_convergence_of_gap`.
6. **Nontrivial sharpness witnesses**: `PaperLib.Optimization.isDualRelSmooth_half_norm_sq`,
   `PaperLib.Optimization.not_isDualRelSmooth_half_norm_sq_of_lt_one`, and
   `PaperLib.Optimization.not_mirrorPL_half_norm_sq_of_one_lt` on any `[Nontrivial H]` real
   Hilbert space using `f(x) = (1 / 2) * ‖x‖ ^ 2` and `phiStar(ξ) = (1 / 2) * ‖ξ‖ ^ 2`.

## Main declarations

- `PaperLib.Optimization.IsDualRelSmoothOn`, `PaperLib.Optimization.isDualRelSmoothOn_def`,
  `PaperLib.Optimization.isDualRelSmoothOn_iff`, `PaperLib.Optimization.IsDualRelSmoothOn.pos`,
  `PaperLib.Optimization.IsDualRelSmoothOn.bregmanDivergence_le`,
  `PaperLib.Optimization.IsDualRelSmoothOn.mono`,
  `PaperLib.Optimization.IsDualRelSmoothOn.mono_set`.
- `PaperLib.Optimization.IsDualRelSmooth`, `PaperLib.Optimization.isDualRelSmooth_def`,
  `PaperLib.Optimization.isDualRelSmooth_iff`, `PaperLib.Optimization.IsDualRelSmooth.pos`,
  `PaperLib.Optimization.IsDualRelSmooth.bregmanDivergence_le`,
  `PaperLib.Optimization.IsDualRelSmooth.mono`,
  `PaperLib.Optimization.bregmanDivergence_grad_eq_of_legendre`,
  `PaperLib.Optimization.isDualRelSmoothOn_of_bregman_grad_le`.
- `PaperLib.Optimization.dualMirrorStep`, `PaperLib.Optimization.dualMirrorStep_def`,
  `PaperLib.Optimization.dualMirrorStep_one`, `PaperLib.Optimization.dualMirrorSeq`,
  `PaperLib.Optimization.dualMirrorSeq_zero`, `PaperLib.Optimization.dualMirrorSeq_succ`.
- `PaperLib.Optimization.dualMirrorStep_descentOn`,
  `PaperLib.Optimization.dualMirrorStep_descent`,
  `PaperLib.Optimization.dualMirrorStep_descent_one`.
- `PaperLib.Optimization.bregmanDivergence_dualMirrorStepOn_le`,
  `PaperLib.Optimization.bregmanDivergence_dualMirrorStep_le`,
  `PaperLib.Optimization.bregmanDivergence_dualMirrorSeq_antitone`.
- `PaperLib.Optimization.dualMirrorSeq_bregmanDivergence_le`,
  `PaperLib.Optimization.dualMirrorSeq_phiStar_sub_le`,
  `PaperLib.Optimization.dualMirrorSeq_phiStar_le`.
- `PaperLib.Optimization.mu_le_of_isDualRelSmooth`,
  `PaperLib.Optimization.mu_le_of_isDualRelSmooth_of_isMin`,
  `PaperLib.Optimization.dualMirrorStep_sub_le_of_mirrorPL`,
  `PaperLib.Optimization.dualMirrorSeq_linear_convergence`,
  `PaperLib.Optimization.dualMirrorSeq_linear_convergence_of_le`,
  `PaperLib.Optimization.dualMirrorSeq_linear_convergence_of_gap`.
- `PaperLib.Optimization.isDualRelSmooth_half_norm_sq`,
  `PaperLib.Optimization.not_isDualRelSmooth_half_norm_sq_of_lt_one`,
  `PaperLib.Optimization.not_mirrorPL_half_norm_sq_of_one_lt`.
-/

public section

open Set
open scoped InnerProductSpace

namespace PaperLib.Optimization

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bregmanDivergence_eq_inner {f : H → ℝ} {y : H} (hf : DifferentiableAt ℝ f y)
    (x : H) :
    bregmanDivergence f x y = f x - f y - ⟪gradient f y, x - y⟫_ℝ := by
  rw [hf.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply]

/-! ### Dual relative smoothness and Legendre duality bridge -/

/-- A differentiable objective `f : H → ℝ` is `L`-relatively smooth in the dual sense with respect
to a dual potential `phiStar : H → ℝ` on `S : Set H` if `0 < L` and
`bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x` for all
`x, y ∈ S`. -/
@[expose] def IsDualRelSmoothOn (f phiStar : H → ℝ) (S : Set H) (L : ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ S, ∀ y ∈ S,
    bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x

/-- Definitional unfolding of `IsDualRelSmoothOn`. -/
theorem isDualRelSmoothOn_def (f phiStar : H → ℝ) (S : Set H) (L : ℝ) :
    IsDualRelSmoothOn f phiStar S L ↔
      0 < L ∧ ∀ x ∈ S, ∀ y ∈ S,
        bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x :=
  Iff.rfl

/-- Unfolding of `IsDualRelSmoothOn` with implicit arguments. -/
@[grind =]
theorem isDualRelSmoothOn_iff {f phiStar : H → ℝ} {S : Set H} {L : ℝ} :
    IsDualRelSmoothOn f phiStar S L ↔
      0 < L ∧ ∀ x ∈ S, ∀ y ∈ S,
        bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x :=
  Iff.rfl

/-- Positivity of the dual relative smoothness constant `L`. -/
theorem IsDualRelSmoothOn.pos {f phiStar : H → ℝ} {S : Set H} {L : ℝ}
    (h : IsDualRelSmoothOn f phiStar S L) : 0 < L :=
  h.1

/-- Pointwise Bregman divergence inequality from `IsDualRelSmoothOn`. -/
theorem IsDualRelSmoothOn.bregmanDivergence_le {f phiStar : H → ℝ} {S : Set H} {L : ℝ}
    (h : IsDualRelSmoothOn f phiStar S L) {x y : H} (hx : x ∈ S) (hy : y ∈ S) :
    bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x :=
  h.2 x hx y hy

/-- Increasing the dual relative smoothness constant preserves `IsDualRelSmoothOn` when the
primal Bregman divergence is nonnegative on `S`. -/
theorem IsDualRelSmoothOn.mono {f phiStar : H → ℝ} {S : Set H} {L₁ L₂ : ℝ}
    (h : IsDualRelSmoothOn f phiStar S L₁) (hL : L₁ ≤ L₂)
    (hf : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ bregmanDivergence f y x) :
    IsDualRelSmoothOn f phiStar S L₂ :=
  ⟨lt_of_lt_of_le h.1 hL, fun x hx y hy ↦
    (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hL (hf x hx y hy))⟩

/-- Restricting `IsDualRelSmoothOn` to a subset `S₁ ⊆ S₂`. -/
theorem IsDualRelSmoothOn.mono_set {f phiStar : H → ℝ} {S₁ S₂ : Set H} {L : ℝ}
    (h : IsDualRelSmoothOn f phiStar S₂ L) (hS : S₁ ⊆ S₂) :
    IsDualRelSmoothOn f phiStar S₁ L :=
  ⟨h.1, fun x hx y hy ↦ h.2 x (hS hx) y (hS hy)⟩

/-- Global dual `L`-relative smoothness of `f` with respect to `phiStar` on `H`. -/
@[expose] def IsDualRelSmooth (f phiStar : H → ℝ) (L : ℝ) : Prop :=
  IsDualRelSmoothOn f phiStar Set.univ L

/-- Definitional unfolding of `IsDualRelSmooth`. -/
theorem isDualRelSmooth_def (f phiStar : H → ℝ) (L : ℝ) :
    IsDualRelSmooth f phiStar L ↔
      0 < L ∧ ∀ x y : H,
        bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x := by
  simp [IsDualRelSmooth, IsDualRelSmoothOn]

/-- Unfolding of `IsDualRelSmooth` with implicit arguments. -/
@[grind =]
theorem isDualRelSmooth_iff {f phiStar : H → ℝ} {L : ℝ} :
    IsDualRelSmooth f phiStar L ↔
      0 < L ∧ ∀ x y : H,
        bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x := by
  simp [IsDualRelSmooth, IsDualRelSmoothOn]

/-- Positivity of the global dual relative smoothness constant `L`. -/
theorem IsDualRelSmooth.pos {f phiStar : H → ℝ} {L : ℝ}
    (h : IsDualRelSmooth f phiStar L) : 0 < L :=
  h.1

/-- Pointwise Bregman divergence inequality from `IsDualRelSmooth`. -/
theorem IsDualRelSmooth.bregmanDivergence_le {f phiStar : H → ℝ} {L : ℝ}
    (h : IsDualRelSmooth f phiStar L) (x y : H) :
    bregmanDivergence phiStar (gradient f x) (gradient f y) ≤ L * bregmanDivergence f y x :=
  h.2 x (Set.mem_univ x) y (Set.mem_univ y)

/-- Increasing the global dual relative smoothness constant preserves `IsDualRelSmooth` when the
primal Bregman divergence is everywhere nonnegative. -/
theorem IsDualRelSmooth.mono {f phiStar : H → ℝ} {L₁ L₂ : ℝ}
    (h : IsDualRelSmooth f phiStar L₁) (hL : L₁ ≤ L₂)
    (hf : ∀ x y : H, 0 ≤ bregmanDivergence f y x) :
    IsDualRelSmooth f phiStar L₂ :=
  IsDualRelSmoothOn.mono h hL (fun x _ y _ ↦ hf x y)

/-- **Legendre Bregman duality**: if `f` is differentiable at `x`, `fStar` is differentiable at
`gradient f y`, `gradient fStar (gradient f y) = y`, and the Fenchel–Young equality holds at `x`
and `y`, then `bregmanDivergence fStar (gradient f x) (gradient f y) = bregmanDivergence f y x`. -/
theorem bregmanDivergence_grad_eq_of_legendre {f fStar : H → ℝ} {x y : H}
    (hfx : DifferentiableAt ℝ f x) (hfStar : DifferentiableAt ℝ fStar (gradient f y))
    (hgrad : gradient fStar (gradient f y) = y)
    (hconj_x : fStar (gradient f x) = ⟪gradient f x, x⟫_ℝ - f x)
    (hconj_y : fStar (gradient f y) = ⟪gradient f y, y⟫_ℝ - f y) :
    bregmanDivergence fStar (gradient f x) (gradient f y) = bregmanDivergence f y x := by
  rw [bregmanDivergence_eq_inner hfStar, bregmanDivergence_eq_inner hfx,
    hgrad, hconj_x, hconj_y, inner_sub_right, inner_sub_right,
    real_inner_comm y (gradient f x), real_inner_comm y (gradient f y)]
  ring

/-- **Legendre duality bridge for dual relative smoothness**: if `fStar` is Legendre-dual to `f`
along `S` (`gradient fStar (gradient f x) = x` and
`fStar (gradient f x) = ⟪gradient f x, x⟫_ℝ - f x`) and
`D_{phiStar}(∇f(x), ∇f(y)) ≤ L * D_{fStar}(∇f(x), ∇f(y))` on `S` with `0 < L`, then
`IsDualRelSmoothOn f phiStar S L`. -/
theorem isDualRelSmoothOn_of_bregman_grad_le {f fStar phiStar : H → ℝ} {S : Set H} {L : ℝ}
    (hL : 0 < L) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hfStar : ∀ x ∈ S, DifferentiableAt ℝ fStar (gradient f x))
    (hgrad : ∀ x ∈ S, gradient fStar (gradient f x) = x)
    (hconj : ∀ x ∈ S, fStar (gradient f x) = ⟪gradient f x, x⟫_ℝ - f x)
    (hle : ∀ x ∈ S, ∀ y ∈ S,
      bregmanDivergence phiStar (gradient f x) (gradient f y) ≤
        L * bregmanDivergence fStar (gradient f x) (gradient f y)) :
    IsDualRelSmoothOn f phiStar S L := by
  refine ⟨hL, fun x hx y hy ↦ ?_⟩
  have h1 := hle x hx y hy
  rwa [bregmanDivergence_grad_eq_of_legendre (hf x hx) (hfStar y hy) (hgrad y hy)
    (hconj x hx) (hconj y hy)] at h1

/-! ### Dual mirror descent step and iterate sequence -/

/-- One step of dual mirror descent on `f` with dual potential `phiStar` and smoothness parameter
`L`: `x - (1 / L) • gradient phiStar (gradient f x)`. -/
@[expose] noncomputable def dualMirrorStep (f phiStar : H → ℝ) (L : ℝ) (x : H) : H :=
  x - (1 / L) • gradient phiStar (gradient f x)

/-- Definitional unfolding of `dualMirrorStep`. -/
theorem dualMirrorStep_def (f phiStar : H → ℝ) (L : ℝ) (x : H) :
    dualMirrorStep f phiStar L x = x - (1 / L) • gradient phiStar (gradient f x) :=
  rfl

/-- Unit-parameter specialization of `dualMirrorStep`. -/
@[simp]
theorem dualMirrorStep_one (f phiStar : H → ℝ) (x : H) :
    dualMirrorStep f phiStar 1 x = x - gradient phiStar (gradient f x) := by
  simp [dualMirrorStep]

/-- Dual mirror descent iterate sequence starting from `x₀`. -/
@[expose] noncomputable def dualMirrorSeq (f phiStar : H → ℝ) (L : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => dualMirrorStep f phiStar L (dualMirrorSeq f phiStar L x₀ k)

/-- Initial iterate of `dualMirrorSeq`. -/
@[simp]
theorem dualMirrorSeq_zero (f phiStar : H → ℝ) (L : ℝ) (x₀ : H) :
    dualMirrorSeq f phiStar L x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `dualMirrorSeq`. -/
@[simp]
theorem dualMirrorSeq_succ (f phiStar : H → ℝ) (L : ℝ) (x₀ : H) (k : ℕ) :
    dualMirrorSeq f phiStar L x₀ (k + 1) =
      dualMirrorStep f phiStar L (dualMirrorSeq f phiStar L x₀ k) :=
  rfl

/-! ### One-step descent and dual Bregman residual monotonicity -/

private lemma mul_bregmanDivergence_step_left {f phiStar : H → ℝ} {L : ℝ} (hL : L ≠ 0)
    {x : H} (hf : DifferentiableAt ℝ f (dualMirrorStep f phiStar L x)) :
    L * bregmanDivergence f x (dualMirrorStep f phiStar L x) =
      L * f x - L * f (dualMirrorStep f phiStar L x) -
        ⟪gradient f (dualMirrorStep f phiStar L x), gradient phiStar (gradient f x)⟫_ℝ := by
  set xPlus : H := dualMirrorStep f phiStar L x
  have hx_sub : x - xPlus = (1 / L) • gradient phiStar (gradient f x) := by
    simp [xPlus, dualMirrorStep]
  rw [bregmanDivergence_eq_inner hf x, hx_sub, inner_smul_right]
  field_simp

private lemma mul_bregmanDivergence_step_right {f phiStar : H → ℝ} {L : ℝ} (hL : L ≠ 0)
    {x : H} (hf : DifferentiableAt ℝ f x) :
    L * bregmanDivergence f (dualMirrorStep f phiStar L x) x =
      L * f (dualMirrorStep f phiStar L x) - L * f x +
        ⟪gradient f x, gradient phiStar (gradient f x)⟫_ℝ := by
  set xPlus : H := dualMirrorStep f phiStar L x
  have hxPlus_sub : xPlus - x = -((1 / L) • gradient phiStar (gradient f x)) := by
    simp [xPlus, dualMirrorStep]
  rw [bregmanDivergence_eq_inner hf xPlus, hxPlus_sub, inner_neg_right, inner_smul_right]
  field_simp
  ring

private lemma bregmanDivergence_grad_step_add {f phiStar : H → ℝ} {L : ℝ}
    (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ) (hphi0 : gradient phiStar 0 = 0)
    (x : H) :
    bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) (gradient f x) +
        ⟪gradient f (dualMirrorStep f phiStar L x), gradient phiStar (gradient f x)⟫_ℝ =
      bregmanDivergence phiStar 0 (gradient f x) +
        bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 := by
  set g : H := gradient f x
  set gPlus : H := gradient f (dualMirrorStep f phiStar L x)
  rw [bregmanDivergence_eq_inner (hphi g) gPlus, bregmanDivergence_eq_inner (hphi g) 0,
    bregmanDivergence_eq_inner (hphi 0) gPlus, hphi0, inner_zero_left, sub_zero, zero_sub,
    inner_neg_right, inner_sub_right, real_inner_comm (gradient phiStar g) gPlus]
  ring

private lemma bregmanDivergence_grad_step_sub {f phiStar : H → ℝ} {L : ℝ}
    (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ) (hphi0 : gradient phiStar 0 = 0)
    (x : H) :
    bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) (gradient f x) +
        ⟪gradient f (dualMirrorStep f phiStar L x), gradient phiStar (gradient f x)⟫_ℝ -
        ⟪gradient f x, gradient phiStar (gradient f x)⟫_ℝ =
      bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 -
        bregmanDivergence phiStar (gradient f x) 0 := by
  set g : H := gradient f x
  set gPlus : H := gradient f (dualMirrorStep f phiStar L x)
  rw [bregmanDivergence_eq_inner (hphi g) gPlus, bregmanDivergence_eq_inner (hphi 0) gPlus,
    bregmanDivergence_eq_inner (hphi 0) g, hphi0, inner_zero_left, inner_zero_left,
    sub_zero, sub_zero, inner_sub_right, real_inner_comm (gradient phiStar g) gPlus,
    real_inner_comm (gradient phiStar g) g]
  ring

/-- **Set-invariant one-step descent inequality** for dual mirror descent: if `x ∈ S` and
`x⁺ := dualMirrorStep f phiStar L x ∈ S`, then
`f x⁺ - f x ≤ -(1 / L) * D_{phiStar}(0, ∇f(x)) - (1 / L) * D_{phiStar}(∇f(x⁺), 0)`. -/
theorem dualMirrorStep_descentOn {f phiStar : H → ℝ} {S : Set H} {L : ℝ}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hphi0 : gradient phiStar 0 = 0) (hsmooth : IsDualRelSmoothOn f phiStar S L)
    {x : H} (hx : x ∈ S) (hx_step : dualMirrorStep f phiStar L x ∈ S) :
    f (dualMirrorStep f phiStar L x) - f x ≤
      -(1 / L) * bregmanDivergence phiStar 0 (gradient f x) -
        (1 / L) * bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 := by
  set xPlus : H := dualMirrorStep f phiStar L x
  have hL_pos : 0 < L := hsmooth.pos
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hrel := hsmooth.bregmanDivergence_le hx_step hx
  have hL_breg := mul_bregmanDivergence_step_left (phiStar := phiStar) hL_ne (hf xPlus hx_step)
  have hadd := bregmanDivergence_grad_step_add (f := f) (L := L) hphi hphi0 x
  have hsum_L : bregmanDivergence phiStar 0 (gradient f x) +
      bregmanDivergence phiStar (gradient f xPlus) 0 ≤ L * f x - L * f xPlus := by
    linarith
  have hinv_pos : 0 < 1 / L := div_pos zero_lt_one hL_pos
  have hscaled := mul_le_mul_of_nonneg_left hsum_L hinv_pos.le
  have hcancel : (1 / L) * (L * f x - L * f xPlus) = f x - f xPlus := by
    field_simp
  linarith

/-- **One-step descent inequality** for dual mirror descent on `H`. -/
theorem dualMirrorStep_descent {f phiStar : H → ℝ} {L : ℝ}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hphi0 : gradient phiStar 0 = 0) (hsmooth : IsDualRelSmooth f phiStar L) (x : H) :
    f (dualMirrorStep f phiStar L x) - f x ≤
      -(1 / L) * bregmanDivergence phiStar 0 (gradient f x) -
        (1 / L) * bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 :=
  dualMirrorStep_descentOn (fun z _ ↦ hf z) hphi hphi0 hsmooth (Set.mem_univ x) (Set.mem_univ _)

/-- Unit-parameter (`L = 1`) specialization of `dualMirrorStep_descent`. -/
theorem dualMirrorStep_descent_one {f phiStar : H → ℝ}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hphi0 : gradient phiStar 0 = 0) (hsmooth : IsDualRelSmooth f phiStar 1) (x : H) :
    f (x - gradient phiStar (gradient f x)) - f x ≤
      -bregmanDivergence phiStar 0 (gradient f x) -
        bregmanDivergence phiStar (gradient f (x - gradient phiStar (gradient f x))) 0 := by
  simpa using dualMirrorStep_descent hf hphi hphi0 hsmooth x

/-- **Set-invariant monotonicity of the dual Bregman residual**: when `phiStar` is convex on
`Set.univ`, `x ∈ S`, and `x⁺ := dualMirrorStep f phiStar L x ∈ S`, one has
`D_{phiStar}(∇f(x⁺), 0) ≤ D_{phiStar}(∇f(x), 0)`. -/
theorem bregmanDivergence_dualMirrorStepOn_le {f phiStar : H → ℝ} {S : Set H} {L : ℝ}
    (hf : ∀ z ∈ S, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmoothOn f phiStar S L)
    {x : H} (hx : x ∈ S) (hx_step : dualMirrorStep f phiStar L x ∈ S) :
    bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 ≤
      bregmanDivergence phiStar (gradient f x) 0 := by
  have hL_ne : L ≠ 0 := hsmooth.pos.ne'
  have hrel1 := hsmooth.bregmanDivergence_le hx_step hx
  have hrel2 := hsmooth.bregmanDivergence_le hx hx_step
  have hL_breg1 := mul_bregmanDivergence_step_left (phiStar := phiStar) hL_ne
    (hf (dualMirrorStep f phiStar L x) hx_step)
  have hL_breg2 := mul_bregmanDivergence_step_right (phiStar := phiStar) hL_ne (hf x hx)
  have hsub := bregmanDivergence_grad_step_sub (f := f) (L := L) hphi hphi0 x
  have hnonneg :
      0 ≤ bregmanDivergence phiStar (gradient f x) (gradient f (dualMirrorStep f phiStar L x)) :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hphi).mp hconv _ _
  linarith

/-- **One-step monotonicity of the dual Bregman residual**: when `phiStar` is convex on `Set.univ`,
`D_{phiStar}(∇f(x⁺), 0) ≤ D_{phiStar}(∇f(x), 0)`. -/
theorem bregmanDivergence_dualMirrorStep_le {f phiStar : H → ℝ} {L : ℝ}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (x : H) :
    bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 ≤
      bregmanDivergence phiStar (gradient f x) 0 :=
  bregmanDivergence_dualMirrorStepOn_le (fun z _ ↦ hf z) hphi hconv hphi0 hsmooth
    (Set.mem_univ x) (Set.mem_univ _)

/-- Along `dualMirrorSeq`, the dual Bregman residual `k ↦ D_{phiStar}(∇f(x_k), 0)` is antitone. -/
theorem bregmanDivergence_dualMirrorSeq_antitone {f phiStar : H → ℝ} {L : ℝ}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (x₀ : H) :
    Antitone
      (fun k : ℕ ↦ bregmanDivergence phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) 0) :=
  antitone_nat_of_succ_le fun k ↦
    bregmanDivergence_dualMirrorStep_le hf hphi hconv hphi0 hsmooth
      (dualMirrorSeq f phiStar L x₀ k)

/-! ### Sublinear $O(1/k)$ convergence -/

/-- **Sublinear $O(1/k)$ convergence of dual mirror descent (Bregman residual form)**:
for `0 < k`, `D_{phiStar}(∇f(x_k), 0) ≤ (L / k) * (f(x₀) - f(xStar))`. -/
theorem dualMirrorSeq_bregmanDivergence_le {f phiStar : H → ℝ} {L : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    {k : ℕ} (hk : 0 < k) :
    bregmanDivergence phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) 0 ≤
      (L / (k : ℝ)) * (f x₀ - f xStar) := by
  let x : ℕ → H := dualMirrorSeq f phiStar L x₀
  let D : ℕ → ℝ := fun j ↦ bregmanDivergence phiStar (gradient f (x j)) 0
  have hanti : Antitone D :=
    bregmanDivergence_dualMirrorSeq_antitone hf hphi hconv hphi0 hsmooth x₀
  have hL_pos : 0 < L := hsmooth.pos
  have hinv_nonneg : 0 ≤ 1 / L := div_nonneg zero_le_one hL_pos.le
  have hstep : ∀ j : ℕ, (1 / L) * D (j + 1) ≤ f (x j) - f (x (j + 1)) := fun j ↦ by
    have hdesc := dualMirrorStep_descent hf hphi hphi0 hsmooth (x j)
    have hbreg_nonneg : 0 ≤ bregmanDivergence phiStar 0 (gradient f (x j)) :=
      (convexOn_univ_iff_bregmanDivergence_nonneg hphi).mp hconv 0 (gradient f (x j))
    have hterm : 0 ≤ (1 / L) * bregmanDivergence phiStar 0 (gradient f (x j)) :=
      mul_nonneg hinv_nonneg hbreg_nonneg
    change f (x (j + 1)) - f (x j) ≤
      -(1 / L) * bregmanDivergence phiStar 0 (gradient f (x j)) - (1 / L) * D (j + 1) at hdesc
    linarith
  have hsum_step :
      (∑ j ∈ Finset.range k, (1 / L) * D (j + 1)) ≤
        ∑ j ∈ Finset.range k, (f (x j) - f (x (j + 1))) :=
    Finset.sum_le_sum fun j _ ↦ hstep j
  have hsum_const :
      (∑ _j ∈ Finset.range k, (1 / L) * D k) ≤ ∑ j ∈ Finset.range k, (1 / L) * D (j + 1) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (hanti hj_lt) hinv_nonneg
  have hconst_eq : (∑ _j ∈ Finset.range k, (1 / L) * D k) = (k : ℝ) * ((1 / L) * D k) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have htelescope : (∑ j ∈ Finset.range k, (f (x j) - f (x (j + 1)))) = f x₀ - f (x k) := by
    simpa [x] using Finset.sum_range_sub' (fun j ↦ f (x j)) k
  have hmin_k : f x₀ - f (x k) ≤ f x₀ - f xStar := sub_le_sub_left (hmin (x k)) (f x₀)
  have hcomb : (k : ℝ) * ((1 / L) * D k) ≤ f x₀ - f xStar := by
    linarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hscale_pos : 0 < L / (k : ℝ) := div_pos hL_pos hk_pos
  have hscaled := mul_le_mul_of_nonneg_left hcomb hscale_pos.le
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hleft : (L / (k : ℝ)) * ((k : ℝ) * ((1 / L) * D k)) = D k := by
    field_simp
  rwa [hleft] at hscaled

/-- **Sublinear $O(1/k)$ convergence of dual mirror descent (centered dual potential form)**:
for `0 < k`,
`phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) - phiStar 0 ≤ (L / k) * (f x₀ - f xStar)`. -/
theorem dualMirrorSeq_phiStar_sub_le {f phiStar : H → ℝ} {L : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    {k : ℕ} (hk : 0 < k) :
    phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) - phiStar 0 ≤
      (L / (k : ℝ)) * (f x₀ - f xStar) := by
  have hbound := dualMirrorSeq_bregmanDivergence_le x₀ hf hphi hconv hphi0 hsmooth hmin hk
  rw [bregmanDivergence_eq_inner (hphi 0), hphi0, inner_zero_left, sub_zero] at hbound
  exact hbound

/-- **Sublinear $O(1/k)$ convergence of dual mirror descent (normalized dual potential form)**:
when `phiStar 0 = 0`,
`phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) ≤ (L / k) * (f x₀ - f xStar)`. -/
theorem dualMirrorSeq_phiStar_le {f phiStar : H → ℝ} {L : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hzero : phiStar 0 = 0)
    (hphi0 : gradient phiStar 0 = 0) (hsmooth : IsDualRelSmooth f phiStar L)
    (hmin : ∀ y : H, f xStar ≤ f y) {k : ℕ} (hk : 0 < k) :
    phiStar (gradient f (dualMirrorSeq f phiStar L x₀ k)) ≤
      (L / (k : ℝ)) * (f x₀ - f xStar) := by
  have hbound := dualMirrorSeq_phiStar_sub_le x₀ hf hphi hconv hphi0 hsmooth hmin hk
  rwa [hzero, sub_zero] at hbound

/-! ### Mirror Polyak–Łojasiewicz linear convergence and parameter bound -/

/-- Under dual `L`-relative smoothness, if `gradient f xStar = 0`, `f` satisfies the
`μ`-Mirror Polyak–Łojasiewicz inequality
`μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x)`, and `f` has a nontrivial
sublevel gap `∃ x, f xStar < f x`, then `μ ≤ L`. -/
theorem mu_le_of_isDualRelSmooth {f phiStar : H → ℝ} {L μ : ℝ} {xStar : H}
    (hf : DifferentiableAt ℝ f xStar) (hsmooth : IsDualRelSmooth f phiStar L)
    (hgrad : gradient f xStar = 0)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (hgap : ∃ x : H, f xStar < f x) :
    μ ≤ L := by
  obtain ⟨x, hx⟩ := hgap
  have h1 : μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x) := hpl x
  have h2 : bregmanDivergence phiStar (gradient f xStar) (gradient f x) ≤
      L * bregmanDivergence f x xStar :=
    hsmooth.bregmanDivergence_le xStar x
  rw [hgrad, bregmanDivergence_eq_inner hf x, hgrad, inner_zero_left, sub_zero] at h2
  exact le_of_mul_le_mul_right (h1.trans h2) (sub_pos.mpr hx)

/-- Global-minimizer specialization of `mu_le_of_isDualRelSmooth`: `gradient f xStar = 0` is
deduced automatically from differentiability at `xStar` and `∀ y, f xStar ≤ f y`. -/
theorem mu_le_of_isDualRelSmooth_of_isMin {f phiStar : H → ℝ} {L μ : ℝ} {xStar : H}
    (hf : DifferentiableAt ℝ f xStar) (hsmooth : IsDualRelSmooth f phiStar L)
    (hmin : ∀ y : H, f xStar ≤ f y)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (hgap : ∃ x : H, f xStar < f x) :
    μ ≤ L := by
  have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall hmin
  have hgrad : gradient f xStar = 0 := by
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  exact mu_le_of_isDualRelSmooth hf hsmooth hgrad hpl hgap

/-- One-step function-value contraction under dual `L`-relative smoothness and the `μ`-Mirror
Polyak–Łojasiewicz inequality: `f(x⁺) - f(xStar) ≤ (1 - μ / L) * (f(x) - f(xStar))`. -/
theorem dualMirrorStep_sub_le_of_mirrorPL {f phiStar : H → ℝ} {L μ : ℝ} {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (x : H) :
    f (dualMirrorStep f phiStar L x) - f xStar ≤ (1 - μ / L) * (f x - f xStar) := by
  have hdesc := dualMirrorStep_descent hf hphi hphi0 hsmooth x
  have hbreg_nonneg :
      0 ≤ bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 :=
    (convexOn_univ_iff_bregmanDivergence_nonneg hphi).mp hconv _ 0
  have hinv_nonneg : 0 ≤ 1 / L := div_nonneg zero_le_one hsmooth.pos.le
  have h1 : (1 / L) * (μ * (f x - f xStar)) ≤
      (1 / L) * bregmanDivergence phiStar 0 (gradient f x) :=
    mul_le_mul_of_nonneg_left (hpl x) hinv_nonneg
  have h2 :
      0 ≤ (1 / L) * bregmanDivergence phiStar (gradient f (dualMirrorStep f phiStar L x)) 0 :=
    mul_nonneg hinv_nonneg hbreg_nonneg
  have hstep : f (dualMirrorStep f phiStar L x) - f x ≤ -(1 / L) * (μ * (f x - f xStar)) := by
    linarith
  have hring : (f x - f xStar) + -(1 / L) * (μ * (f x - f xStar)) =
      (1 - μ / L) * (f x - f xStar) := by
    ring
  linarith

private lemma dualMirrorSeq_sub_le_max_pow {f phiStar : H → ℝ} {L μ : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (k : ℕ) :
    f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤
      (max 0 (1 - μ / L)) ^ k * (f x₀ - f xStar) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [dualMirrorSeq_succ]
    set xj : H := dualMirrorSeq f phiStar L x₀ j
    have hstep := dualMirrorStep_sub_le_of_mirrorPL hf hphi hconv hphi0 hsmooth hpl xj
    have hgap_nonneg : 0 ≤ f xj - f xStar := sub_nonneg.mpr (hmin xj)
    have hle_max :
        (1 - μ / L) * (f xj - f xStar) ≤ max 0 (1 - μ / L) * (f xj - f xStar) :=
      mul_le_mul_of_nonneg_right (le_max_right 0 (1 - μ / L)) hgap_nonneg
    have hmul_ih := mul_le_mul_of_nonneg_left ih (le_max_left 0 (1 - μ / L))
    have hpow :
        max 0 (1 - μ / L) * ((max 0 (1 - μ / L)) ^ j * (f x₀ - f xStar)) =
          (max 0 (1 - μ / L)) ^ (j + 1) * (f x₀ - f xStar) := by
      rw [pow_succ']
      ring
    linarith

/-- **Mirror Polyak–Łojasiewicz linear convergence (unconditional rate for `0 < μ`)**:
if `f` is dual `L`-relatively smooth with respect to a convex differentiable `phiStar` with
`gradient phiStar 0 = 0`, `xStar` is a global minimizer of `f`, and `f` satisfies the
`μ`-Mirror PL inequality (`0 < μ`), then `0 ≤ max 0 (1 - μ / L) < 1` and
`f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤ (max 0 (1 - μ / L)) ^ k * (f x₀ - f xStar)`. -/
theorem dualMirrorSeq_linear_convergence {f phiStar : H → ℝ} {L μ : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    (hμ : 0 < μ)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (k : ℕ) :
    (0 ≤ max 0 (1 - μ / L) ∧ max 0 (1 - μ / L) < 1) ∧
      f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤
        (max 0 (1 - μ / L)) ^ k * (f x₀ - f xStar) := by
  refine ⟨⟨le_max_left 0 (1 - μ / L), max_lt zero_lt_one ?_⟩, ?_⟩
  · have hdiv : 0 < μ / L := div_pos hμ hsmooth.pos
    linarith
  · exact dualMirrorSeq_sub_le_max_pow x₀ hf hphi hconv hphi0 hsmooth hmin hpl k

/-- **Mirror Polyak–Łojasiewicz linear convergence (exact rate when `μ ≤ L`)**:
when `μ ≤ L`, `max 0 (1 - μ / L) = 1 - μ / L` and
`f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤ (1 - μ / L) ^ k * (f x₀ - f xStar)`. -/
theorem dualMirrorSeq_linear_convergence_of_le {f phiStar : H → ℝ} {L μ : ℝ} (x₀ : H) {xStar : H}
    (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (hμL : μ ≤ L) (k : ℕ) :
    f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤ (1 - μ / L) ^ k * (f x₀ - f xStar) := by
  have hnonneg : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hsmooth.pos).mpr hμL)
  have hmax : max 0 (1 - μ / L) = 1 - μ / L := max_eq_right hnonneg
  have hbound := dualMirrorSeq_sub_le_max_pow x₀ hf hphi hconv hphi0 hsmooth hmin hpl k
  rwa [hmax] at hbound

/-- **Mirror Polyak–Łojasiewicz linear convergence with nontrivial sublevel gap**:
when `f` has a global minimizer `xStar` and a nontrivial sublevel gap `∃ x, f xStar < f x`,
`μ ≤ L` holds automatically by `mu_le_of_isDualRelSmooth_of_isMin`, giving the exact rate
`(1 - μ / L) ^ k`. -/
theorem dualMirrorSeq_linear_convergence_of_gap {f phiStar : H → ℝ} {L μ : ℝ} (x₀ : H)
    {xStar : H} (hf : ∀ z, DifferentiableAt ℝ f z) (hphi : ∀ ξ, DifferentiableAt ℝ phiStar ξ)
    (hconv : ConvexOn ℝ Set.univ phiStar) (hphi0 : gradient phiStar 0 = 0)
    (hsmooth : IsDualRelSmooth f phiStar L) (hmin : ∀ y : H, f xStar ≤ f y)
    (hpl : ∀ x : H, μ * (f x - f xStar) ≤ bregmanDivergence phiStar 0 (gradient f x))
    (hgap : ∃ x : H, f xStar < f x) (k : ℕ) :
    f (dualMirrorSeq f phiStar L x₀ k) - f xStar ≤ (1 - μ / L) ^ k * (f x₀ - f xStar) :=
  dualMirrorSeq_linear_convergence_of_le x₀ hf hphi hconv hphi0 hsmooth hmin hpl
    (mu_le_of_isDualRelSmooth_of_isMin (hf xStar) hsmooth hmin hpl hgap) k

/-! ### Positive and negative sharpness witnesses on nontrivial Hilbert spaces -/

private lemma gradient_half_norm_sq (y : H) :
    gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y = y := by
  have hgrad : HasGradientAt (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) y y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_half_norm_sq y using 1
    ext v
    simp
  exact hgrad.gradient

/-- **Positive dual relative smoothness witness**: on any real Hilbert space `H`,
`f(x) = (1 / 2) * ‖x‖ ^ 2` is `1`-dual-relatively smooth with respect to
`phiStar(ξ) = (1 / 2) * ‖ξ‖ ^ 2`. -/
theorem isDualRelSmooth_half_norm_sq :
    IsDualRelSmooth (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 1 := by
  rw [isDualRelSmooth_iff]
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  simp only [gradient_half_norm_sq, bregmanDivergence_half_norm_sq, one_mul, norm_sub_rev]
  exact le_rfl

/-- **Negative smoothness sharpness witness**: on any nontrivial real Hilbert space `H`,
`f(x) = (1 / 2) * ‖x‖ ^ 2` is not `L`-dual-relatively smooth with respect to
`phiStar(ξ) = (1 / 2) * ‖ξ‖ ^ 2` for any `L < 1`. -/
theorem not_isDualRelSmooth_half_norm_sq_of_lt_one [Nontrivial H] {L : ℝ} (hL : L < 1) :
    ¬ IsDualRelSmooth (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) L := by
  intro hsmooth
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hbound := hsmooth.bregmanDivergence_le v 0
  simp only [gradient_half_norm_sq, bregmanDivergence_half_norm_sq, sub_zero, zero_sub,
    norm_neg] at hbound
  have hv_pos : 0 < (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  have h1 : 1 ≤ L := by nlinarith
  linarith

/-- **Negative Mirror PL sharpness witness**: on any nontrivial real Hilbert space `H`, for
`f(x) = (1 / 2) * ‖x‖ ^ 2` and `phiStar(ξ) = (1 / 2) * ‖ξ‖ ^ 2` with minimizer `0`, no Mirror PL
parameter `μ > 1` holds. -/
theorem not_mirrorPL_half_norm_sq_of_one_lt [Nontrivial H] {μ : ℝ} (hμ : 1 < μ) :
    ¬ (∀ x : H,
      μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2) ≤
        bregmanDivergence (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 0
          (gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x)) := by
  intro hpl
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hf0 : DifferentiableAt ℝ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 :=
    (hasFDerivAt_half_norm_sq 0).differentiableAt
  have hgrad0 : gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) 0 = 0 :=
    gradient_half_norm_sq 0
  have hgap : ∃ x : H, (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2 < (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    refine ⟨v, ?_⟩
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hle := mu_le_of_isDualRelSmooth hf0 isDualRelSmooth_half_norm_sq hgrad0 hpl hgap
  linarith

/-- **Positive and negative sharpness witnesses for dual mirror descent** on any nontrivial real
Hilbert space `H` for `f(x) = (1 / 2) * ‖x‖ ^ 2` and `phiStar(ξ) = (1 / 2) * ‖ξ‖ ^ 2`:
1. `IsDualRelSmooth f phiStar 1` holds (`L = 1` is achievable);
2. `¬ IsDualRelSmooth f phiStar L` for every `L < 1` (`L = 1` is sharp);
3. there exists `v : H` with strictly positive sublevel gap and initial dual Bregman residual
   whose unit-step iterate `dualMirrorStep f phiStar 1 v` reaches `0`;
4. `μ = 1` satisfies the Mirror PL inequality at `0`, while no `μ > 1` satisfies it (`μ = 1` is
   sharp). -/
private theorem dualMirror_nontrivial_witnesses [Nontrivial H] :
    IsDualRelSmooth (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 1 ∧
    (∀ L : ℝ, L < 1 →
      ¬ IsDualRelSmooth (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) L) ∧
    (∃ v : H,
      (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2 < (1 / 2 : ℝ) * ‖v‖ ^ 2 ∧
      0 < bregmanDivergence (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2)
        (gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) v) 0 ∧
      dualMirrorStep (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 1 v = 0) ∧
    ((∀ x : H,
      1 * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2) ≤
        bregmanDivergence (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 0
          (gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x)) ∧
     ∀ μ : ℝ, 1 < μ →
      ¬ (∀ x : H,
        μ * ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖(0 : H)‖ ^ 2) ≤
          bregmanDivergence (fun ξ : H ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2) 0
            (gradient (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) x))) := by
  refine ⟨isDualRelSmooth_half_norm_sq, fun _ hL ↦ not_isDualRelSmooth_half_norm_sq_of_lt_one hL,
    ?_, ?_, fun _ hμ ↦ not_mirrorPL_half_norm_sq_of_one_lt hμ⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    refine ⟨v, ?_, ?_, ?_⟩
    · have : 0 < ‖v‖ := norm_pos_iff.mpr hv
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · simp only [gradient_half_norm_sq, bregmanDivergence_half_norm_sq, sub_zero]
      have : 0 < ‖v‖ := norm_pos_iff.mpr hv
      positivity
    · rw [dualMirrorStep_one, gradient_half_norm_sq, gradient_half_norm_sq, sub_self]
  · intro x
    simp only [gradient_half_norm_sq, bregmanDivergence_half_norm_sq, zero_sub, norm_neg,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      one_mul, le_rfl]

end HilbertSpace

end PaperLib.Optimization
