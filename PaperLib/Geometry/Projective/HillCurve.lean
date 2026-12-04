/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Virasoro.CoadjointOrbit
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Projective Curves on $\mathbb{RP}^1$, Hill Operators, and Connection Miura Maps

Develops the classical correspondence between smooth nondegenerate curves in the real projective
line `ℙ ℝ (Fin 2 → ℝ)` modulo `PGL(2, ℝ)` and smooth 1D Hill operators `∂² + u(t)`, together with:

1. **Bol–Scherer density equivariance and Appell's quadratic product identity**:
   - Weight-`p` density pullback `densityPullback` and Hill operator `hillOperator`.
   - `hillOperator_bol_scherer`: under `ũ = (f')² (u ∘ f) + (1/2) S(f)` for `f' > 0`,
     `L_ũ ((f')^(-1/2) (ψ ∘ f)) = (f')^(3/2) ((L_u ψ) ∘ f)`.
   - `bolOperator3_quadratic_of_hillOperator_eq_zero` (**Appell's identity**): any quadratic
     combination `g = a ψ₁² + b ψ₁ ψ₂ + c ψ₂²` of smooth solutions of `L_u ψ_i = 0` satisfies the
     third-order Virasoro/Bol equation `g''' + 4 u g' + 2 u' g = 0`
     (`LieAlgebra.Virasoro.bolOperator3 u (1 / 2) g = 0`).
2. **1D affine connection Miura map and Schwarzian geodetic reparametrization**:
   - `connectionMiura Γ = Γ' - (1/2) Γ²` transforms as a Virasoro coadjoint element of central
     charge `1` under `affineConnectionPullback1D`, whereas `Γ' + k Γ²` has cross-term anomaly
     `(1 + 2 k) x'' (Γ ∘ x)`.
   - `schwarzian_eq_two_mul_of_log_deriv_scale` (**Thomas–Whitehead Schwarzian identity**): if
     `f'' / f' = -2 λ' / λ` near `τ` and `λ''(τ) + λ(τ) Q(τ) = 0`, then `S(f)(τ) = 2 Q(τ)`.
3. **Global smooth Hill fundamental lifts and Sturm–Ovsienko–Tabachnikov classification**:
   - `exists_smooth_hill_fundamental_lift`: global `C^∞` fundamental solution lift `Φ : ℝ → ℝ²`
     of `ψ'' + u ψ = 0` on all of `ℝ` with `W(Φ) ≡ 1`, constructed by gluing forward and backward
     Cauchy–Lipschitz–Picard rays and bootstrapping `ContDiff ℝ ∞`.
   - `nondegenProjCurveQuotientEquivHillPotential`: canonical `Equiv` between `PGL(2, ℝ)`-classes
     of smooth nondegenerate curves `ℝ → ℙ ℝ (Fin 2 → ℝ)` and smooth potentials
     `{u : ℝ → ℝ // ContDiff ℝ ∞ u}`, with affine-coordinate formula `u(t) = (1/2) S(f)(t)`
     (`hillPotentialOfLift_eq_half_schwarzian`).

## Main declarations

* `ProjectiveGeometry.densityPullback`, `ProjectiveGeometry.hillOperator`,
  `ProjectiveGeometry.hillOperator_bol_scherer`,
  `ProjectiveGeometry.bolOperator3_quadratic_of_hillOperator_eq_zero`.
* `ProjectiveGeometry.affineConnectionPullback1D`, `ProjectiveGeometry.connectionMiura`,
  `ProjectiveGeometry.connectionMiura_affineConnectionPullback1D`,
  `ProjectiveGeometry.connectionQuadratic_pullback_anomaly`,
  `ProjectiveGeometry.schwarzian_eq_two_mul_of_log_deriv_scale`.
* `ProjectiveGeometry.NondegenProjLift`, `ProjectiveGeometry.NondegenProjCurve`,
  `ProjectiveGeometry.pglCurveSetoid`, `ProjectiveGeometry.exists_smooth_hill_fundamental_lift`,
  `ProjectiveGeometry.hillPotentialOfLift`,
  `ProjectiveGeometry.hillPotentialOfLift_eq_half_schwarzian`,
  `ProjectiveGeometry.nondegenProjCurveQuotientEquivHillPotential`.
-/

public section

open Filter Function
open scoped ContDiff LinearAlgebra.Projectivization Topology

namespace ProjectiveGeometry

/-! ### 1. Smooth Calculus Helpers -/

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate]
  have hlt : ((m + k : ℕ) : ℕ∞ω) < ∞ :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m + k))
  exact hf.differentiable_iteratedDeriv (m + k) hlt

private lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  simpa using contDiff_iteratedDeriv_top hf 1

private lemma const_of_sq_eq_one {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hsq : ∀ t, s t ^ 2 = 1) :
    ∀ t, s t = s 0 := by
  have hd_zero : ∀ t, deriv s t = 0 := fun t ↦ by
    have hds := (hs.differentiable (by simp) t).hasDerivAt
    have hd := (hds.mul hds).deriv
    have heq : s * s = fun _ : ℝ ↦ (1 : ℝ) := funext fun x ↦ by
      change s x * s x = 1
      simpa [sq] using hsq x
    rw [heq, deriv_const] at hd
    have hs_ne : s t ≠ 0 := by
      intro h0
      have h1 := hsq t
      rw [h0] at h1
      norm_num at h1
    have h2 : 2 * s t * deriv s t = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h2s | hres
    · exfalso; exact hs_ne (by linarith)
    · exact hres
  exact fun t ↦ is_const_of_deriv_eq_zero (fun x ↦ hs.differentiable (by simp) x) hd_zero t 0

/-! ### 2. Tensor Densities, Hill Operator, Bol–Scherer Equivariance, and Appell's Identity -/

/-- Pullback `(D_p(f) ψ)(x) = (f'(x))^p * ψ(f(x))` of a real weight-`p` tensor density `ψ` along an
orientation-preserving map `f : ℝ → ℝ`. -/
noncomputable def densityPullback (p : ℝ) (f ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (deriv f x) ^ p * ψ (f x)

theorem densityPullback_def (p : ℝ) (f ψ : ℝ → ℝ) (x : ℝ) :
    densityPullback p f ψ x = (deriv f x) ^ p * ψ (f x) := by rfl

@[simp, grind =]
theorem densityPullback_apply (p : ℝ) (f ψ : ℝ → ℝ) (x : ℝ) :
    densityPullback p f ψ x = (deriv f x) ^ p * ψ (f x) := by rfl

/-- One-dimensional Hill / Sturm–Liouville operator `(L_u ψ)(x) = ψ''(x) + u(x) * ψ(x)`. -/
noncomputable def hillOperator (u ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv 2 ψ x + u x * ψ x

theorem hillOperator_def (u ψ : ℝ → ℝ) (x : ℝ) :
    hillOperator u ψ x = iteratedDeriv 2 ψ x + u x * ψ x := by rfl

@[simp, grind =]
theorem hillOperator_apply (u ψ : ℝ → ℝ) (x : ℝ) :
    hillOperator u ψ x = iteratedDeriv 2 ψ x + u x * ψ x := by rfl

/-- **Bol–Scherer Virasoro equivariance of the 1D Hill operator**: if `f : ℝ → ℝ` is `C³` at `x`
with `deriv f x > 0` and `ψ : ℝ → ℝ` is `C²` at `f x`, then for the Virasoro-transformed potential
`ũ(y) = (f'(y))² u(f(y)) + (1/2) S(f)(y)`, the Hill operator intertwines weight `-1/2` to weight
`+3/2` densities:
`hillOperator ũ (densityPullback (-1/2) f ψ) x = (f'(x))^(3/2) * hillOperator u ψ (f x)`. -/
theorem hillOperator_bol_scherer {f ψ : ℝ → ℝ} (u : ℝ → ℝ) {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hfx_pos : 0 < deriv f x) (hψ : ContDiffAt ℝ 2 ψ (f x)) :
    hillOperator (fun y ↦ deriv f y ^ 2 * u (f y) + (1 / 2 : ℝ) * Dynamics.schwarzian f y)
        (densityPullback (-(1 / 2 : ℝ)) f ψ) x =
      (deriv f x) ^ (3 / 2 : ℝ) * hillOperator u ψ (f x) := by
  have hdf : ContDiffAt ℝ 2 (deriv f) x := hf.derivWithin (by norm_num)
  have hddf : ContDiffAt ℝ 1 (deriv (deriv f)) x := hdf.derivWithin (by norm_num)
  have hdψ : ContDiffAt ℝ 1 (deriv ψ) (f x) := hψ.derivWithin (by norm_num)
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < deriv f y :=
    hdf.continuousAt.eventually (lt_mem_nhds hfx_pos)
  have hf1_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 f y := hf.eventually (by norm_num)
  have hdf1_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (deriv f) y := hdf.eventually (by norm_num)
  have hψ1_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 ψ (f y) :=
    hf.continuousAt.eventually (hψ.eventually (by norm_num))
  have hd_pull_ev : deriv (densityPullback (-(1 / 2 : ℝ)) f ψ) =ᶠ[𝓝 x] fun y ↦
      -(1 / 2 : ℝ) * (deriv f y) ^ (-(3 / 2 : ℝ)) * deriv (deriv f) y * ψ (f y) +
        (deriv f y) ^ (1 / 2 : ℝ) * deriv ψ (f y) := by
    filter_upwards [hpos_ev, hf1_ev, hdf1_ev, hψ1_ev] with y hy_pos hfy hdfy hψy
    have hd_rpow : HasDerivAt (fun z ↦ (deriv f z) ^ (-(1 / 2 : ℝ)))
        (deriv (deriv f) y * (-(1 / 2 : ℝ)) * (deriv f y) ^ (-(1 / 2 : ℝ) - 1)) y :=
      (hdfy.differentiableAt (by norm_num)).hasDerivAt.rpow_const (Or.inl hy_pos.ne')
    have hd_comp : HasDerivAt (fun z ↦ ψ (f z)) (deriv ψ (f y) * deriv f y) y := by
      have hc := HasDerivAt.scomp y (hψy.differentiableAt (by norm_num)).hasDerivAt
        (hfy.differentiableAt (by norm_num)).hasDerivAt
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
    have hmul : deriv (densityPullback (-(1 / 2 : ℝ)) f ψ) y =
        deriv (deriv f) y * -(1 / 2 : ℝ) * (deriv f y) ^ (-(1 / 2 : ℝ) - 1) * ψ (f y) +
          (deriv f y) ^ (-(1 / 2 : ℝ)) * (deriv ψ (f y) * deriv f y) :=
      (hd_rpow.mul hd_comp).deriv
    rw [hmul]
    have hexp1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by ring
    have hrpow_mul : (deriv f y) ^ (-(1 / 2 : ℝ)) * deriv f y =
        (deriv f y) ^ (1 / 2 : ℝ) := by
      calc (deriv f y) ^ (-(1 / 2 : ℝ)) * deriv f y
          = (deriv f y) ^ (-(1 / 2 : ℝ)) * (deriv f y) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (deriv f y) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hy_pos _ _).symm
        _ = (deriv f y) ^ (1 / 2 : ℝ) := by norm_num
    rw [hexp1]
    calc
      deriv (deriv f) y * -(1 / 2 : ℝ) * (deriv f y) ^ (-(3 / 2 : ℝ)) * ψ (f y) +
          (deriv f y) ^ (-(1 / 2 : ℝ)) * (deriv ψ (f y) * deriv f y)
        = -(1 / 2 : ℝ) * (deriv f y) ^ (-(3 / 2 : ℝ)) * deriv (deriv f) y * ψ (f y) +
          ((deriv f y) ^ (-(1 / 2 : ℝ)) * deriv f y) * deriv ψ (f y) := by ring
      _ = _ := by rw [hrpow_mul]
  have hd1_rpow32 : HasDerivAt (fun y ↦ (deriv f y) ^ (-(3 / 2 : ℝ)))
      (deriv (deriv f) x * (-(3 / 2 : ℝ)) * (deriv f x) ^ (-(3 / 2 : ℝ) - 1)) x :=
    (hdf.differentiableAt (by norm_num)).hasDerivAt.rpow_const (Or.inl hfx_pos.ne')
  have hd1_rpow12 : HasDerivAt (fun y ↦ (deriv f y) ^ (1 / 2 : ℝ))
      (deriv (deriv f) x * (1 / 2 : ℝ) * (deriv f x) ^ ((1 / 2 : ℝ) - 1)) x :=
    (hdf.differentiableAt (by norm_num)).hasDerivAt.rpow_const (Or.inl hfx_pos.ne')
  have hd1_ddf : HasDerivAt (deriv (deriv f)) (iteratedDeriv 3 f x) x := by
    have h := (hddf.differentiableAt (by norm_num)).hasDerivAt
    rwa [show deriv (deriv (deriv f)) x = iteratedDeriv 3 f x by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hd1_ψf : HasDerivAt (fun y ↦ ψ (f y)) (deriv ψ (f x) * deriv f x) x := by
    have hc := HasDerivAt.scomp x (hψ.differentiableAt (by norm_num)).hasDerivAt
      (hf.differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  have hd1_dψf : HasDerivAt (fun y ↦ deriv ψ (f y)) (iteratedDeriv 2 ψ (f x) * deriv f x) x := by
    have hc := HasDerivAt.scomp x (hdψ.differentiableAt (by norm_num)).hasDerivAt
      (hf.differentiableAt (by norm_num)).hasDerivAt
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  have htermA := (((hd1_rpow32.const_mul (-(1 / 2 : ℝ))).mul hd1_ddf).mul hd1_ψf)
  have htermB := (hd1_rpow12.mul hd1_dψf)
  have hd2_pull : iteratedDeriv 2 (densityPullback (-(1 / 2 : ℝ)) f ψ) x =
      (-(1 / 2 : ℝ) * (deriv (deriv f) x * (-(3 / 2 : ℝ)) *
          (deriv f x) ^ (-(3 / 2 : ℝ) - 1)) * deriv (deriv f) x +
        -(1 / 2 : ℝ) * (deriv f x) ^ (-(3 / 2 : ℝ)) * iteratedDeriv 3 f x) * ψ (f x) +
      -(1 / 2 : ℝ) * (deriv f x) ^ (-(3 / 2 : ℝ)) * deriv (deriv f) x *
        (deriv ψ (f x) * deriv f x) +
      ((deriv (deriv f) x * (1 / 2 : ℝ) * (deriv f x) ^ ((1 / 2 : ℝ) - 1)) *
        deriv ψ (f x) +
        (deriv f x) ^ (1 / 2 : ℝ) * (iteratedDeriv 2 ψ (f x) * deriv f x)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_pull_ev.deriv_eq]
    exact (htermA.add htermB).deriv
  set r := deriv f x
  have hr_ne : r ≠ 0 := hfx_pos.ne'
  have hr_32_sub : r ^ (-(3 / 2 : ℝ) - 1) = r ^ (-(1 / 2 : ℝ)) / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr_ne), ← Real.rpow_natCast r 2, ← Real.rpow_add hfx_pos]
    norm_num
  have hr_neg32 : r ^ (-(3 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) / r := by
    rw [eq_div_iff hr_ne]
    calc r ^ (-(3 / 2 : ℝ)) * r
        = r ^ (-(3 / 2 : ℝ)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hfx_pos _ _).symm
      _ = r ^ (-(1 / 2 : ℝ)) := by norm_num
  have hr_half_sub : r ^ ((1 / 2 : ℝ) - 1) = r ^ (-(1 / 2 : ℝ)) := by norm_num
  have hr_pos12 : r ^ (1 / 2 : ℝ) = r ^ (-(1 / 2 : ℝ)) * r := by
    calc r ^ (1 / 2 : ℝ)
        = r ^ (-(1 / 2 : ℝ) + 1) := by norm_num
      _ = r ^ (-(1 / 2 : ℝ)) * r ^ (1 : ℝ) := Real.rpow_add hfx_pos _ _
      _ = r ^ (-(1 / 2 : ℝ)) * r := by rw [Real.rpow_one]
  have hr_pos32 : r ^ (3 / 2 : ℝ) = r ^ (-(1 / 2 : ℝ)) * r ^ 2 := by
    calc r ^ (3 / 2 : ℝ)
        = r ^ (-(1 / 2 : ℝ) + (2 : ℕ)) := by norm_num
      _ = r ^ (-(1 / 2 : ℝ)) * r ^ ((2 : ℕ) : ℝ) := Real.rpow_add hfx_pos _ _
      _ = r ^ (-(1 / 2 : ℝ)) * r ^ 2 := by rw [Real.rpow_natCast]
  have hdd_eq : deriv (deriv f) x = iteratedDeriv 2 f x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hillOperator_apply, hillOperator_apply, densityPullback_apply, hd2_pull,
    Dynamics.schwarzian_def]
  change _ + (r ^ 2 * u (f x) + (1 / 2 : ℝ) *
      (iteratedDeriv 3 f x / r - (3 / 2 : ℝ) * (iteratedDeriv 2 f x / r) ^ 2)) *
      (r ^ (-(1 / 2 : ℝ)) * ψ (f x)) =
    r ^ (3 / 2 : ℝ) * (iteratedDeriv 2 ψ (f x) + u (f x) * ψ (f x))
  rw [hr_32_sub, hr_neg32, hr_half_sub, hr_pos12, hr_pos32, hdd_eq]
  field_simp
  ring

/-- **Appell's third-order quadratic product identity**: if `ψ₁, ψ₂ : ℝ → ℝ` are smooth solutions
of `hillOperator u ψ_i = 0` for a smooth potential `u`, then any quadratic combination
`g(t) = a ψ₁(t)² + b ψ₁(t) ψ₂(t) + c ψ₂(t)²` satisfies
`g'''(t) + 4 u(t) g'(t) + 2 u'(t) g(t) = 0`, i.e.,
`LieAlgebra.Virasoro.bolOperator3 u (1/2) g = 0`. -/
theorem bolOperator3_quadratic_of_hillOperator_eq_zero
    {u ψ₁ ψ₂ : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hsol₁ : ∀ t, hillOperator u ψ₁ t = 0) (hsol₂ : ∀ t, hillOperator u ψ₂ t = 0)
    (a b c t : ℝ) :
    LieAlgebra.Virasoro.bolOperator3 u (1 / 2 : ℝ)
      (fun s ↦ a * ψ₁ s ^ 2 + b * ψ₁ s * ψ₂ s + c * ψ₂ s ^ 2) t = 0 := by
  let g : ℝ → ℝ := fun s ↦ a * ψ₁ s ^ 2 + b * ψ₁ s * ψ₂ s + c * ψ₂ s ^ 2
  have hdd₁ : ∀ s, deriv (deriv ψ₁) s = -u s * ψ₁ s := fun s ↦ by
    have h := hsol₁ s
    rw [hillOperator_apply, iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith
  have hdd₂ : ∀ s, deriv (deriv ψ₂) s = -u s * ψ₂ s := fun s ↦ by
    have h := hsol₂ s
    rw [hillOperator_apply, iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith
  have hg1 : ∀ s, deriv g s =
      2 * a * ψ₁ s * deriv ψ₁ s + b * (deriv ψ₁ s * ψ₂ s + ψ₁ s * deriv ψ₂ s) +
        2 * c * ψ₂ s * deriv ψ₂ s := fun s ↦ by
    have hd1 := (hψ₁.differentiable (by simp) s).hasDerivAt
    have hd2 := (hψ₂.differentiable (by simp) s).hasDerivAt
    have htot := (((hd1.mul hd1).const_mul a).add ((hd1.mul hd2).const_mul b)).add
      ((hd2.mul hd2).const_mul c)
    have hfun : g = ((fun y ↦ a * (ψ₁ * ψ₁) y) + fun y ↦ b * (ψ₁ * ψ₂) y) +
        fun y ↦ c * (ψ₂ * ψ₂) y := funext fun r ↦ by dsimp [g]; ring
    rw [hfun]
    exact htot.deriv.trans (by ring)
  have hg2 : ∀ s, deriv (deriv g) s =
      2 * a * deriv ψ₁ s ^ 2 + 2 * b * deriv ψ₁ s * deriv ψ₂ s + 2 * c * deriv ψ₂ s ^ 2 -
        2 * u s * g s := fun s ↦ by
    have hd1 := (hψ₁.differentiable (by simp) s).hasDerivAt
    have hd2 := (hψ₂.differentiable (by simp) s).hasDerivAt
    have hdd1 := ((contDiff_deriv_top hψ₁).differentiable (by simp) s).hasDerivAt
    have hdd2 := ((contDiff_deriv_top hψ₂).differentiable (by simp) s).hasDerivAt
    have htot := (((hd1.const_mul (2 * a)).mul hdd1).add
      (((hdd1.mul hd2).add (hd1.mul hdd2)).const_mul b)).add
      ((hd2.const_mul (2 * c)).mul hdd2)
    have hfun : deriv g = (((fun y ↦ 2 * a * ψ₁ y) * deriv ψ₁) +
        fun y ↦ b * (deriv ψ₁ * ψ₂ + ψ₁ * deriv ψ₂) y) +
        (fun y ↦ 2 * c * ψ₂ y) * deriv ψ₂ := funext fun r ↦ by
      rw [hg1 r]; dsimp
    rw [hfun, htot.deriv, hdd₁ s, hdd₂ s]
    dsimp [g]
    ring
  have hg3 : iteratedDeriv 3 g t = -4 * u t * deriv g t - 2 * deriv u t * g t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hdd1 := ((contDiff_deriv_top hψ₁).differentiable (by simp) t).hasDerivAt
    have hdd2 := ((contDiff_deriv_top hψ₂).differentiable (by simp) t).hasDerivAt
    have hdu := (hu.differentiable (by simp) t).hasDerivAt
    have hg_diff : ContDiff ℝ ∞ g := by dsimp [g]; fun_prop
    have hdg := (hg_diff.differentiable (by simp) t).hasDerivAt
    have htot := (((((hdd1.mul hdd1).const_mul (2 * a)).add
      ((hdd1.const_mul (2 * b)).mul hdd2)).add
      ((hdd2.mul hdd2).const_mul (2 * c)))).sub
      ((hdu.const_mul 2).mul hdg)
    have hfun : deriv (deriv g) =
        (((fun y ↦ 2 * a * (deriv ψ₁ * deriv ψ₁) y) +
          (fun y ↦ 2 * b * deriv ψ₁ y) * deriv ψ₂) +
          fun y ↦ 2 * c * (deriv ψ₂ * deriv ψ₂) y) -
        (fun y ↦ 2 * u y) * g := funext fun r ↦ by
      rw [hg2 r]; dsimp; simp only [sq, mul_assoc]
    rw [hfun, htot.deriv, hdd₁ t, hdd₂ t, hg1 t]
    ring
  rw [LieAlgebra.Virasoro.bolOperator3_def, hg3]
  ring

/-! ### 3. 1D Affine Connection Miura Map and Schwarzian Geodetic Reparametrization -/

/-- Pullback `(A(x) Γ)(θ) = x'(θ) Γ(x(θ)) + x''(θ) / x'(θ)` of a 1D affine connection component
`Γ : ℝ → ℝ` along a coordinate transformation `x : ℝ → ℝ`. -/
noncomputable def affineConnectionPullback1D (x Γ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv x θ * Γ (x θ) + iteratedDeriv 2 x θ / deriv x θ

theorem affineConnectionPullback1D_def (x Γ : ℝ → ℝ) (θ : ℝ) :
    affineConnectionPullback1D x Γ θ =
      deriv x θ * Γ (x θ) + iteratedDeriv 2 x θ / deriv x θ := by rfl

/-- General quadratic 1D connection combination `Σ_k(Γ)(t) = Γ'(t) + k * Γ(t)²`. -/
noncomputable def connectionQuadratic (k : ℝ) (Γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv Γ t + k * Γ t ^ 2

/-- The **1D affine connection Miura map** `Σ(Γ)(t) = Γ'(t) - (1/2) * Γ(t)²` sending 1D affine
connections to Virasoro quadratic differentials of central charge `1`. -/
noncomputable def connectionMiura (Γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv Γ t - (1 / 2 : ℝ) * Γ t ^ 2

theorem connectionMiura_def (Γ : ℝ → ℝ) (t : ℝ) :
    connectionMiura Γ t = deriv Γ t - (1 / 2 : ℝ) * Γ t ^ 2 := by rfl

@[simp, grind =]
theorem connectionMiura_eq_connectionQuadratic (Γ : ℝ → ℝ) (t : ℝ) :
    connectionMiura Γ t = connectionQuadratic (-(1 / 2 : ℝ)) Γ t := by
  rw [connectionMiura_def, connectionQuadratic]
  ring

/-- **General quadratic connection anomaly formula**: under `affineConnectionPullback1D x Γ`,
`Σ_k(A(x) Γ)(θ) = (x'(θ))² Σ_k(Γ)(x(θ)) + x'''(θ)/x'(θ) + (k - 1)(x''(θ)/x'(θ))² +
(1 + 2k) x''(θ) Γ(x(θ))`. -/
theorem connectionQuadratic_pullback_anomaly {x Γ : ℝ → ℝ} (k : ℝ) {θ : ℝ}
    (hx : ContDiffAt ℝ 3 x θ) (hx_ne : deriv x θ ≠ 0) (hΓ : DifferentiableAt ℝ Γ (x θ)) :
    connectionQuadratic k (affineConnectionPullback1D x Γ) θ =
      deriv x θ ^ 2 * connectionQuadratic k Γ (x θ) +
        iteratedDeriv 3 x θ / deriv x θ +
        (k - 1) * (iteratedDeriv 2 x θ / deriv x θ) ^ 2 +
        (1 + 2 * k) * iteratedDeriv 2 x θ * Γ (x θ) := by
  have hdx : ContDiffAt ℝ 2 (deriv x) θ := hx.derivWithin (by norm_num)
  have hddx : ContDiffAt ℝ 1 (deriv (deriv x)) θ := hdx.derivWithin (by norm_num)
  have hd_dx : HasDerivAt (deriv x) (iteratedDeriv 2 x θ) θ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdx.differentiableAt (by norm_num)).hasDerivAt
  have hd_ddx : HasDerivAt (iteratedDeriv 2 x) (iteratedDeriv 3 x θ) θ := by
    have hfun : iteratedDeriv 2 x = deriv (deriv x) := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hval : iteratedDeriv 3 x θ = deriv (deriv (deriv x)) θ := by
      rw [iteratedDeriv_succ, hfun]
    rw [hfun, hval]
    exact (hddx.differentiableAt (by norm_num)).hasDerivAt
  have hd_Γx : HasDerivAt (fun s ↦ Γ (x s)) (deriv Γ (x θ) * deriv x θ) θ := by
    have hc := HasDerivAt.scomp θ hΓ.hasDerivAt (hx.differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hc
  have hd_pull : HasDerivAt (affineConnectionPullback1D x Γ)
      ((iteratedDeriv 2 x θ * Γ (x θ) + deriv x θ * (deriv Γ (x θ) * deriv x θ)) +
        (iteratedDeriv 3 x θ * deriv x θ - iteratedDeriv 2 x θ * iteratedDeriv 2 x θ) /
          deriv x θ ^ 2) θ :=
    (hd_dx.mul hd_Γx).add (hd_ddx.div hd_dx hx_ne)
  rw [connectionQuadratic, connectionQuadratic, hd_pull.deriv, affineConnectionPullback1D_def]
  field_simp
  ring

/-- **Virasoro transformation law of `connectionMiura`**: `k = -1/2` uniquely cancels the `x'' Γ`
anomaly and turns `connectionMiura` into a Virasoro coadjoint element of central charge `1`:
`connectionMiura (affineConnectionPullback1D x Γ) θ =
  (x'(θ))² * connectionMiura Γ (x θ) + Dynamics.schwarzian x θ`. -/
theorem connectionMiura_affineConnectionPullback1D {x Γ : ℝ → ℝ} {θ : ℝ}
    (hx : ContDiffAt ℝ 3 x θ) (hx_ne : deriv x θ ≠ 0) (hΓ : DifferentiableAt ℝ Γ (x θ)) :
    connectionMiura (affineConnectionPullback1D x Γ) θ =
      deriv x θ ^ 2 * connectionMiura Γ (x θ) + Dynamics.schwarzian x θ := by
  rw [connectionMiura_eq_connectionQuadratic, connectionMiura_eq_connectionQuadratic,
    connectionQuadratic_pullback_anomaly (-(1 / 2 : ℝ)) hx hx_ne hΓ, Dynamics.schwarzian_def]
  ring

/-- **Thomas–Whitehead Schwarzian geodetic reparametrization identity**: if `f` is `C³` at `τ` with
`f'(τ) ≠ 0`, `lam` is `C²` at `τ` with `lam(τ) ≠ 0`, `f''(s)/f'(s) = -2 * lam'(s)/lam(s)` on a
neighborhood of `τ`, and `lam''(τ) + lam(τ) * Q = 0`, then `Dynamics.schwarzian f τ = 2 * Q`. -/
theorem schwarzian_eq_two_mul_of_log_deriv_scale {f lam : ℝ → ℝ} {Q τ : ℝ}
    (hf : ContDiffAt ℝ 3 f τ) (hf_ne : deriv f τ ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam τ) (hlam_ne : lam τ ≠ 0)
    (hlog : (fun s ↦ iteratedDeriv 2 f s / deriv f s) =ᶠ[𝓝 τ]
      fun s ↦ -2 * deriv lam s / lam s)
    (hode : iteratedDeriv 2 lam τ + lam τ * Q = 0) :
    Dynamics.schwarzian f τ = 2 * Q := by
  have hdf : ContDiffAt ℝ 2 (deriv f) τ := hf.derivWithin (by norm_num)
  have hddf : ContDiffAt ℝ 1 (deriv (deriv f)) τ := hdf.derivWithin (by norm_num)
  have hdlam : ContDiffAt ℝ 1 (deriv lam) τ := hlam.derivWithin (by norm_num)
  have hd_f1 : HasDerivAt (deriv f) (iteratedDeriv 2 f τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdf.differentiableAt (by norm_num)).hasDerivAt
  have hd_f2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f τ) τ := by
    have hfun : iteratedDeriv 2 f = deriv (deriv f) := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hval : iteratedDeriv 3 f τ = deriv (deriv (deriv f)) τ := by
      rw [iteratedDeriv_succ, hfun]
    rw [hfun, hval]
    exact (hddf.differentiableAt (by norm_num)).hasDerivAt
  have hd_lam1 : HasDerivAt lam (deriv lam τ) τ :=
    (hlam.differentiableAt (by norm_num)).hasDerivAt
  have hd_lam2 : HasDerivAt (deriv lam) (iteratedDeriv 2 lam τ) τ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdlam.differentiableAt (by norm_num)).hasDerivAt
  have hlhs := (hd_f2.div hd_f1 hf_ne).deriv
  have hrhs := ((hd_lam2.const_mul (-2)).div hd_lam1 hlam_ne).deriv
  have hderiv_eq : deriv (iteratedDeriv 2 f / deriv f) τ =
      deriv ((fun y ↦ -2 * deriv lam y) / lam) τ := hlog.deriv_eq
  rw [hlhs, hrhs] at hderiv_eq
  have hpt : iteratedDeriv 2 f τ / deriv f τ = -2 * deriv lam τ / lam τ := hlog.self_of_nhds
  have hlam2_eq : iteratedDeriv 2 lam τ = -lam τ * Q := by linarith
  rw [Dynamics.schwarzian_def]
  have hdiv_f : (iteratedDeriv 3 f τ * deriv f τ - iteratedDeriv 2 f τ * iteratedDeriv 2 f τ) /
      deriv f τ ^ 2 = iteratedDeriv 3 f τ / deriv f τ - (iteratedDeriv 2 f τ / deriv f τ) ^ 2 := by
    field_simp
  have hdiv_l : (-2 * iteratedDeriv 2 lam τ * lam τ - (-2 * deriv lam τ) * deriv lam τ) /
      lam τ ^ 2 = -2 * (iteratedDeriv 2 lam τ / lam τ) + 2 * (deriv lam τ / lam τ) ^ 2 := by
    field_simp; ring
  rw [hdiv_f, hdiv_l, hlam2_eq] at hderiv_eq
  have hq_div : -lam τ * Q / lam τ = -Q := by field_simp
  rw [hq_div] at hderiv_eq
  have hsq_pt : (iteratedDeriv 2 f τ / deriv f τ) ^ 2 = 4 * (deriv lam τ / lam τ) ^ 2 := by
    rw [hpt]; field_simp; ring
  linarith

/-! ### 4. Global Smooth Hill Fundamental Basis on `ℝ` -/

private noncomputable def hillSysVec (u : ℝ → ℝ) (t : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 1, -u t * v 0]

private lemma hillSysVec_lip (u : ℝ → ℝ) (t : ℝ) (v w : Fin 2 → ℝ) :
    ‖hillSysVec u t v - hillSysVec u t w‖ ≤ (1 + |u t|) * ‖v - w‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · change ‖v 1 - w 1‖ ≤ (1 + |u t|) * ‖v - w‖
    calc ‖v 1 - w 1‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) 1
      _ ≤ (1 + |u t|) * ‖v - w‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (u t)])
  · change ‖-u t * v 0 - -u t * w 0‖ ≤ (1 + |u t|) * ‖v - w‖
    have heq : -u t * v 0 - -u t * w 0 = -u t * (v 0 - w 0) := by ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_neg]
    calc |u t| * |v 0 - w 0|
      _ ≤ |u t| * ‖v - w‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (v - w) 0) (abs_nonneg _)
      _ ≤ (1 + |u t|) * ‖v - w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private structure IsRaySol (f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x₀ : Fin 2 → ℝ) (x : ℝ → (Fin 2 → ℝ)) : Prop where
  continuousOn : ContinuousOn x (Set.Ici 0)
  apply_zero : x 0 = x₀
  hasDerivWithinAt : ∀ {t : ℝ}, t ∈ Set.Ici 0 → HasDerivWithinAt x (f t (x t)) (Set.Ici 0) t

private lemma IsRaySol.hasDerivAt {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {x₀ : Fin 2 → ℝ} {x : ℝ → (Fin 2 → ℝ)} (hx : IsRaySol f x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (f t (x t)) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

private lemma icc_mem_nhdsWithin_ici {a b t : ℝ} (ht : t < b) :
    Set.Icc a b ∈ 𝓝[Set.Ici a] t :=
  mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma eqOn_of_isRaySol {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {L : ℝ → ℝ}
    {x₀ : Fin 2 → ℝ} {x y : ℝ → (Fin 2 → ℝ)} (hL : ContinuousOn L (Set.Ici 0))
    (hf_lip : ∀ t ∈ Set.Ici 0, ∀ u v, ‖f t u - f t v‖ ≤ L t * ‖u - v‖)
    (hx : IsRaySol f x₀ x) (hy : IsRaySol f x₀ y) : Set.EqOn x y (Set.Ici 0) := by
  intro t ht
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hL.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0))
  let K : NNReal := (max C 0).toNNReal
  have hK_le : ∀ s ∈ Set.Ico 0 t, LipschitzOnWith K (f s) Set.univ := fun s hs ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hLs : L s ≤ (K : ℝ) := by
        rw [Real.coe_toNNReal _ (le_max_right _ _)]
        have habs : |L s| ≤ C := by
          simpa [Real.norm_eq_abs] using hC s (Set.Ico_subset_Icc_self hs)
        exact (le_abs_self _).trans (habs.trans (le_max_left _ _))
      exact (hf_lip s hs.1 u v).trans (mul_le_mul_of_nonneg_right hLs (norm_nonneg _))
  have hdist := dist_le_of_trajectories_ODE_of_mem hK_le
    (hx.continuousOn.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hx.hasDerivWithinAt hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) (fun _ _ ↦ trivial)
    (hy.continuousOn.mono Set.Icc_subset_Ici_self)
    (fun s hs ↦ (hy.hasDerivWithinAt hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)) (fun _ _ ↦ trivial)
    (by rw [hx.apply_zero, hy.apply_zero, dist_self]) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

private lemma continuousOn_uncurry_icc {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {T K : ℝ}
    (hK : 0 ≤ K) (hf_cont : ∀ u, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 T))
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖f t u - f t v‖ ≤ K * ‖u - v‖) :
    ContinuousOn (uncurry f) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hlip : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith K.toNNReal (f t) Set.univ := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
      exact hf_lip t ht u v
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith' (uncurry f) K.toNNReal hlip
    fun u _ ↦ hf_cont u

private noncomputable def picardRay2D {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hf_cont : ∀ u, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 T))
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖f t u - f t v‖ ≤ K * ‖u - v‖)
    (x₀ : Fin 2 → ℝ) (y : C(Set.Icc 0 T, Fin 2 → ℝ)) : C(Set.Icc 0 T, Fin 2 → ℝ) where
  toFun t := x₀ + ∫ s in (0 : ℝ)..t.1, f s (Set.IccExtend hT y s)
  continuous_toFun := by
    have hcomp : ContinuousOn (fun s ↦ f s (Set.IccExtend hT y s)) (Set.Icc 0 T) :=
      ODE.continuousOn_comp (continuousOn_uncurry_icc hK hf_cont hf_lip)
        y.continuous.Icc_extend'.continuousOn fun _ _ ↦ trivial
    have hI : MeasureTheory.IntegrableOn (fun s ↦ f s (Set.IccExtend hT y s)) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]; exact hcomp.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hI
    rw [Set.uIcc_of_le hT] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtype_val Subtype.prop

private lemma dist_iterate_picardRay2D_le {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hf_cont : ∀ u, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 T))
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖f t u - f t v‖ ≤ K * ‖u - v‖)
    (x₀ : Fin 2 → ℝ) (n : ℕ) (y z : C(Set.Icc 0 T, Fin 2 → ℝ)) (t : Set.Icc 0 T) :
    dist ((picardRay2D hT hK hf_cont hf_lip x₀)^[n] y t)
        ((picardRay2D hT hK hf_cont hf_lip x₀)^[n] z t) ≤
      (K * t.1) ^ n / Nat.factorial n * dist y z := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.dist_apply_le_dist (f := y) (g := z) t
  | succ n ih =>
    set P := picardRay2D hT hK hf_cont hf_lip x₀
    set Y := P^[n] y; set Z := P^[n] z
    have hcomp : ∀ W : C(Set.Icc 0 T, Fin 2 → ℝ),
        ContinuousOn (fun s ↦ f s (Set.IccExtend hT W s)) (Set.Icc 0 T) := fun W ↦
      ODE.continuousOn_comp (continuousOn_uncurry_icc hK hf_cont hf_lip)
        W.continuous.Icc_extend'.continuousOn fun _ _ ↦ trivial
    have hint : ∀ W : C(Set.Icc 0 T, Fin 2 → ℝ),
        IntervalIntegrable (fun s ↦ f s (Set.IccExtend hT W s)) MeasureTheory.volume 0 t.1 :=
      fun W ↦ ((hcomp W).mono
        (by rw [Set.uIcc_of_le t.2.1]; exact Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖(x₀ + ∫ s in (0 : ℝ)..t.1, f s (Set.IccExtend hT Y s)) -
        (x₀ + ∫ s in (0 : ℝ)..t.1, f s (Set.IccExtend hT Z s))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint Y) (hint Z)]
    calc ‖∫ s in (0 : ℝ)..t.1, (f s (Set.IccExtend hT Y s) - f s (Set.IccExtend hT Z s))‖
      _ ≤ ∫ s in (0 : ℝ)..t.1, K * ((K * s) ^ n / Nat.factorial n * dist y z) := by
          refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
            (Eventually.of_forall fun s hs ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
          have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [Set.IccExtend_of_mem hT _ hs', Set.IccExtend_of_mem hT _ hs']
          refine (hf_lip s hs' _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
          simpa [dist_eq_norm] using ih ⟨s, hs'⟩
      _ = (K * t.1) ^ (n + 1) / Nat.factorial (n + 1) * dist y z := by
          have hrew : ∫ s in (0 : ℝ)..t.1, K * ((K * s) ^ n / Nat.factorial n * dist y z) =
              K ^ (n + 1) * dist y z / Nat.factorial n * ∫ s in (0 : ℝ)..t.1, s ^ n := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext s; rw [mul_pow, pow_succ]; ring
          rw [hrew, integral_pow, zero_pow n.succ_ne_zero, sub_zero, Nat.factorial_succ, mul_pow]
          push_cast; field_simp

private lemma exists_sol_on_icc2D {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hf_cont : ∀ u, ContinuousOn (fun t ↦ f t u) (Set.Icc 0 T))
    (hf_lip : ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖f t u - f t v‖ ≤ K * ‖u - v‖) (x₀ : Fin 2 → ℝ) :
    ∃ x : ℝ → (Fin 2 → ℝ), ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (f t (x t)) (Set.Icc 0 T) t := by
  let P := picardRay2D hT hK hf_cont hf_lip x₀
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K * T)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have hC : ContractingWith ((K * T) ^ n / Nat.factorial n).toNNReal P^[n] := by
    refine ⟨Real.toNNReal_lt_one.2 hn, LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), ContinuousMap.dist_le (by positivity)]
    intro t
    refine (dist_iterate_picardRay2D_le hT hK hf_cont hf_lip x₀ n y z t).trans ?_
    have h1 : 0 ≤ K * t.1 := mul_nonneg hK t.2.1
    have h2 : K * t.1 ≤ K * T := mul_le_mul_of_nonneg_left t.2.2 hK
    gcongr
  let y : C(Set.Icc 0 T, Fin 2 → ℝ) := hC.fixedPoint P^[n]
  have hy : IsFixedPt P y := hC.isFixedPt_fixedPoint_iterate
  let x : ℝ → (Fin 2 → ℝ) := Set.IccExtend hT y
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := y.continuous.Icc_extend'.continuousOn
  have hx_pic : ∀ t ∈ Set.Icc 0 T, x t = ODE.picard f 0 x₀ x t := fun t ht ↦ by
    rw [show x t = y ⟨t, ht⟩ from Set.IccExtend_of_mem hT y ht]
    conv_lhs => rw [← hy]
    rfl
  have hunc := continuousOn_uncurry_icc hK hf_cont hf_lip
  refine ⟨x, hx_cont, by simpa using hx_pic 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
  exact (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hunc hx_cont
    (fun _ _ ↦ trivial) x₀ ht).congr hx_pic (hx_pic t ht)

private lemma exists_isRaySol {f : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Set.Ici 0))
    (hf_cont : ∀ u, ContinuousOn (fun t ↦ f t u) (Set.Ici 0))
    (hf_lip : ∀ t ∈ Set.Ici 0, ∀ u v, ‖f t u - f t v‖ ≤ L t * ‖u - v‖) (x₀ : Fin 2 → ℝ) :
    ∃ x : ℝ → (Fin 2 → ℝ), IsRaySol f x₀ x := by
  classical
  have hbound_nat : ∀ N : ℕ, ∃ K ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) N, ∀ u v,
      ‖f t u - f t v‖ ≤ K * ‖u - v‖ := fun N ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hL.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) N ⊆ Set.Ici 0))
    refine ⟨max C 0, le_max_right _ _, fun t ht u v ↦ ?_⟩
    have habs : |L t| ≤ C := by simpa [Real.norm_eq_abs] using hC t ht
    have hLt : L t ≤ max C 0 := (le_abs_self (L t)).trans (habs.trans (le_max_left _ _))
    exact (hf_lip t ht.1 u v).trans (mul_le_mul_of_nonneg_right hLt (norm_nonneg _))
  have hex_nat : ∀ N : ℕ, ∃ x : ℝ → (Fin 2 → ℝ), ContinuousOn x (Set.Icc 0 N) ∧ x 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) N, HasDerivWithinAt x (f t (x t)) (Set.Icc 0 N) t := fun N ↦ by
    obtain ⟨K, hK, hKlip⟩ := hbound_nat N
    exact exists_sol_on_icc2D (Nat.cast_nonneg N) hK
      (fun u ↦ (hf_cont u).mono Set.Icc_subset_Ici_self) hKlip x₀
  choose xN hxN_cont hxN_zero hxN_deriv using hex_nat
  have hagree : ∀ {M N : ℕ}, M ≤ N → Set.EqOn (xN M) (xN N) (Set.Icc 0 M) := by
    intro M N hMN t ht
    obtain ⟨K, hK, hKlip⟩ := hbound_nat M
    have hLip : ∀ s ∈ Set.Ico (0 : ℝ) M, LipschitzOnWith K.toNNReal (f s) Set.univ :=
      fun s hs ↦ LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
        exact hKlip s (Set.Ico_subset_Icc_self hs) u v
    have hderiv_right : ∀ (R : ℕ), M ≤ R → ∀ s ∈ Set.Ico (0 : ℝ) M,
        HasDerivWithinAt (xN R) (f s (xN R s)) (Set.Ici s) s := fun R hMR s hs ↦ by
      have hsR : s ∈ Set.Ico (0 : ℝ) R := ⟨hs.1, hs.2.trans_le (Nat.cast_le.mpr hMR)⟩
      exact ((hxN_deriv R s (Set.Ico_subset_Icc_self hsR)).mono
        (Set.Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_ici hsR.2)
    have hdist := dist_le_of_trajectories_ODE_of_mem hLip (hxN_cont M)
      (hderiv_right M le_rfl) (fun _ _ ↦ trivial)
      ((hxN_cont N).mono (Set.Icc_subset_Icc_right (Nat.cast_le.mpr hMN)))
      (hderiv_right N hMN) (fun _ _ ↦ trivial)
      (by rw [hxN_zero M, hxN_zero N, dist_self]) t ht
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  let x : ℝ → (Fin 2 → ℝ) := fun t ↦ xN (⌈max t 0⌉₊ + 1) t
  have hx_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) N → x t = xN N t := fun N t ht ↦ by
    let M : ℕ := ⌈max t 0⌉₊ + 1
    have htM : t ∈ Set.Icc (0 : ℝ) M :=
      ⟨ht.1, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))⟩
    rcases le_total M N with hMN | hNM
    · exact hagree hMN htM
    · exact (hagree hNM ht).symm
  have hlt_ceil : ∀ t : ℝ, t < ((⌈t⌉₊ + 1 : ℕ) : ℝ) := fun t ↦
    (Nat.le_ceil t).trans_lt (by exact_mod_cast Nat.lt_succ_self ⌈t⌉₊)
  refine ⟨x, fun t ht ↦ ?_, ?_, fun {t} ht ↦ ?_⟩
  · let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    exact ((hxN_cont N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs)
      (hx_eq N ⟨ht, htlt.le⟩)).mono_of_mem_nhdsWithin (icc_mem_nhdsWithin_ici htlt)
  · rw [hx_eq 0 ⟨le_rfl, Nat.cast_nonneg 0⟩, hxN_zero 0]
  · let N : ℕ := ⌈t⌉₊ + 1
    have htlt : t < (N : ℝ) := hlt_ceil t
    have hxt : x t = xN N t := hx_eq N ⟨ht, htlt.le⟩
    rw [hxt]
    exact ((hxN_deriv N t ⟨ht, htlt.le⟩).congr (fun s hs ↦ hx_eq N hs) hxt).mono_of_mem_nhdsWithin
      (icc_mem_nhdsWithin_ici htlt)

/-- Global two-sided Cauchy–Lipschitz existence and `C^∞` regularity for the linear Hill system
`Y'(t) = (Y₁(t), -u(t) Y₀(t))` on all of `ℝ`. -/
private theorem exists_global_smooth_hill_vec {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (v₀ : Fin 2 → ℝ) :
    ∃ Y : ℝ → (Fin 2 → ℝ), ContDiff ℝ ∞ Y ∧ Y 0 = v₀ ∧
      ∀ t, HasDerivAt Y (hillSysVec u t (Y t)) t := by
  have hu_cont : Continuous u := hu.continuous
  obtain ⟨Yf, hYf⟩ := exists_isRaySol
    (f := hillSysVec u) (L := fun t ↦ 1 + |u t|)
    (continuous_const.add hu_cont.abs).continuousOn
    (fun v ↦ (Continuous.continuousOn <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact hu_cont.neg.mul (continuous_const (y := v 0))))
    (fun t _ v w ↦ hillSysVec_lip u t v w) v₀
  let fb : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun s v ↦ -hillSysVec u (-s) v
  obtain ⟨Yb, hYb⟩ := exists_isRaySol
    (f := fb) (L := fun s ↦ 1 + |u (-s)|)
    (continuous_const.add (hu_cont.comp continuous_neg).abs).continuousOn
    (fun v ↦ (Continuous.continuousOn <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const (y := -v 1)
      · change Continuous fun s ↦ -(-u (-s) * v 0)
        exact ((hu_cont.comp continuous_neg).neg.mul (continuous_const (y := v 0))).neg))
    (fun s _ v w ↦ by
      change ‖-hillSysVec u (-s) v - -hillSysVec u (-s) w‖ ≤ (1 + |u (-s)|) * ‖v - w‖
      rw [show -hillSysVec u (-s) v - -hillSysVec u (-s) w =
        -(hillSysVec u (-s) v - hillSysVec u (-s) w) by abel, norm_neg]
      exact hillSysVec_lip u (-s) v w) v₀
  let Y : ℝ → (Fin 2 → ℝ) := fun t ↦ if 0 ≤ t then Yf t else Yb (-t)
  have hY0 : Y 0 = v₀ := by simp [Y, hYf.apply_zero]
  have hY_pos : ∀ t ≥ 0, Y t = Yf t := fun t ht ↦ by simp [Y, ht]
  have hY_neg : ∀ t ≤ 0, Y t = Yb (-t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [Y, hYf.apply_zero, hYb.apply_zero]
    · simp [Y, not_le.mpr hlt]
  have hY_deriv : ∀ t, HasDerivAt Y (hillSysVec u t (Y t)) t := fun t ↦ by
    rcases lt_trichotomy 0 t with ht_pos | rfl | ht_neg
    · have hev : Y =ᶠ[𝓝 t] Yf := by
        filter_upwards [lt_mem_nhds ht_pos] with s hs
        exact hY_pos s hs.le
      rw [hY_pos t ht_pos.le]
      exact (hYf.hasDerivAt ht_pos).congr_of_eventuallyEq hev
    · have hright : HasDerivWithinAt Y (hillSysVec u 0 (Y 0)) (Set.Ici 0) 0 := by
        rw [hY0, ← hYf.apply_zero]
        exact (hYf.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).congr
          (fun s hs ↦ hY_pos s hs) (by simp [hY0, hYf.apply_zero])
      have hleft_Yb : HasDerivWithinAt (fun s ↦ Yb (-s)) (hillSysVec u 0 (Yb 0)) (Set.Iic 0) 0 := by
        have hneg_maps : Set.MapsTo Neg.neg (Set.Iic (0 : ℝ)) (Set.Ici 0) :=
          fun s hs ↦ neg_nonneg.mpr hs
        have hcomp := HasDerivWithinAt.scomp (0 : ℝ)
          (by simpa using hYb.hasDerivWithinAt (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
          (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hneg_maps
        simpa [Function.comp_def, fb] using hcomp
      have hleft : HasDerivWithinAt Y (hillSysVec u 0 (Y 0)) (Set.Iic 0) 0 := by
        rw [hY0, ← hYb.apply_zero]
        exact hleft_Yb.congr (fun s hs ↦ hY_neg s hs) (by simp [hY0, hYb.apply_zero])
      have hunion := hleft.union hright
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion
    · have hev : Y =ᶠ[𝓝 t] fun s ↦ Yb (-s) := by
        filter_upwards [gt_mem_nhds ht_neg] with s hs
        exact hY_neg s hs.le
      have hcomp := HasDerivAt.scomp t (hYb.hasDerivAt (neg_pos.mpr ht_neg)) (hasDerivAt_neg t)
      have h1 : HasDerivAt (fun s ↦ Yb (-s)) (hillSysVec u t (Yb (-t))) t := by
        simpa [Function.comp_def, fb] using hcomp
      rw [hY_neg t ht_neg.le]
      exact h1.congr_of_eventuallyEq hev
  have hY_diff : Differentiable ℝ Y := fun t ↦ (hY_deriv t).differentiableAt
  have hY_deriv_eq : deriv Y = fun t ↦ hillSysVec u t (Y t) := funext fun t ↦ (hY_deriv t).deriv
  have hY_ck : ∀ n : ℕ, ContDiff ℝ n Y := by
    intro n
    induction n with
    | zero => exact contDiff_zero.mpr hY_diff.continuous
    | succ n ih =>
      push_cast
      rw [contDiff_succ_iff_deriv]
      refine ⟨hY_diff, by simp, ?_⟩
      rw [hY_deriv_eq, contDiff_pi]
      intro i
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp ih
      · exact (hu.of_le (by simp)).neg.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp ih)
  exact ⟨Y, contDiff_infty.mpr hY_ck, hY0, hY_deriv⟩

/-- Global Cauchy uniqueness on all of `ℝ` for smooth solutions of `hillOperator u ψ = 0`. -/
theorem hillOperator_eq_zero_unique {u ψ₁ ψ₂ : ℝ → ℝ} (hu : Continuous u)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hsol₁ : ∀ t, hillOperator u ψ₁ t = 0) (hsol₂ : ∀ t, hillOperator u ψ₂ t = 0)
    (h0 : ψ₁ 0 = ψ₂ 0) (hd0 : deriv ψ₁ 0 = deriv ψ₂ 0) :
    ψ₁ = ψ₂ := by
  let vecOf (ψ : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := ![ψ t, deriv ψ t]
  have hvec_sol (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hsol : ∀ t, hillOperator u ψ t = 0) :
      ∀ t, HasDerivAt (vecOf ψ) (hillSysVec u t (vecOf ψ t)) t := fun t ↦ by
    have hd1 : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable (by simp) t).hasDerivAt
    have hd2 : HasDerivAt (deriv ψ) (-u t * ψ t) t := by
      have h := ((contDiff_deriv_top hψ).differentiable (by simp) t).hasDerivAt
      have heq : deriv (deriv ψ) t = -u t * ψ t := by
        have hs := hsol t
        rw [hillOperator_apply, iteratedDeriv_succ, iteratedDeriv_one] at hs
        linarith
      rwa [heq] at h
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hd1
    · exact hd2
  have h1 := hvec_sol ψ₁ hψ₁ hsol₁
  have h2 := hvec_sol ψ₂ hψ₂ hsol₂
  have hinit : vecOf ψ₁ 0 = vecOf ψ₂ 0 := by ext i; fin_cases i <;> simp [vecOf, h0, hd0]
  have hf_sol (ψ : ℝ → ℝ) (h : ∀ t, HasDerivAt (vecOf ψ) (hillSysVec u t (vecOf ψ t)) t) :
      IsRaySol (hillSysVec u) (vecOf ψ 0) (vecOf ψ) :=
    ⟨(continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt).continuousOn,
      rfl, fun _ ↦ (h _).hasDerivWithinAt⟩
  have h_pos : Set.EqOn (vecOf ψ₁) (vecOf ψ₂) (Set.Ici 0) :=
    eqOn_of_isRaySol (L := fun t ↦ 1 + |u t|) (continuous_const.add hu.abs).continuousOn
      (fun t _ v w ↦ hillSysVec_lip u t v w) (hf_sol ψ₁ h1) (hinit ▸ hf_sol ψ₂ h2)
  let fb : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun s v ↦ -hillSysVec u (-s) v
  have hb_sol (ψ : ℝ → ℝ) (h : ∀ t, HasDerivAt (vecOf ψ) (hillSysVec u t (vecOf ψ t)) t) :
      IsRaySol fb (vecOf ψ 0) (fun s ↦ vecOf ψ (-s)) := by
    have hcont : Continuous (fun s ↦ vecOf ψ (-s)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt).comp continuous_neg
    refine ⟨hcont.continuousOn, by simp, fun {s} _ ↦ ?_⟩
    have hc := HasDerivAt.scomp s (h (-s)) (hasDerivAt_neg s)
    exact (by simpa [Function.comp_def, fb] using hc : HasDerivAt _ _ s).hasDerivWithinAt
  have h_neg : Set.EqOn (fun s ↦ vecOf ψ₁ (-s)) (fun s ↦ vecOf ψ₂ (-s)) (Set.Ici 0) :=
    eqOn_of_isRaySol (L := fun s ↦ 1 + |u (-s)|)
      (continuous_const.add (hu.comp continuous_neg).abs).continuousOn
      (fun s _ v w ↦ by
        change ‖-hillSysVec u (-s) v - -hillSysVec u (-s) w‖ ≤ (1 + |u (-s)|) * ‖v - w‖
        rw [show -hillSysVec u (-s) v - -hillSysVec u (-s) w =
          -(hillSysVec u (-s) v - hillSysVec u (-s) w) by abel, norm_neg]
        exact hillSysVec_lip u (-s) v w) (hb_sol ψ₁ h1) (hinit ▸ hb_sol ψ₂ h2)
  ext t
  rcases le_total 0 t with ht | ht
  · exact congrFun (h_pos ht) 0
  · simpa [vecOf] using congrFun (h_neg (neg_nonneg.mpr ht)) 0

/-! ### 5. Nondegenerate Projective Curves and Sturm–Ovsienko–Tabachnikov Bijection -/

/-- Planar Wronskian `W(Φ)(t) = Φ₀(t) Φ₁'(t) - Φ₀'(t) Φ₁(t)` of a curve
`Φ : ℝ → (Fin 2 → ℝ)`. -/
noncomputable def wronskianLift (Φ : ℝ → (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  Φ t 0 * deriv (fun s ↦ Φ s 1) t - deriv (fun s ↦ Φ s 0) t * Φ t 1

/-- Smooth nondegenerate homogeneous lift `Φ : ℝ → ℝ²` of a projective curve, whose planar
Wronskian `wronskianLift Φ t` vanishes nowhere on `ℝ`. -/
@[ext]
structure NondegenProjLift where
  /-- Underlying smooth planar curve `ℝ → (Fin 2 → ℝ)`. -/
  toFun : ℝ → (Fin 2 → ℝ)
  /-- Global `C^∞` smoothness on `ℝ`. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- Nonvanishing planar Wronskian everywhere on `ℝ`. -/
  wronskian_ne_zero : ∀ t : ℝ, wronskianLift toFun t ≠ 0

instance : CoeFun NondegenProjLift (fun _ ↦ ℝ → (Fin 2 → ℝ)) := ⟨NondegenProjLift.toFun⟩

namespace NondegenProjLift

theorem contDiff_coord (Φ : NondegenProjLift) (i : Fin 2) :
    ContDiff ℝ ∞ (fun t ↦ Φ t i) :=
  (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) i).comp Φ.contDiff

theorem ne_zero (Φ : NondegenProjLift) (t : ℝ) : Φ t ≠ 0 := by
  intro h0
  apply Φ.wronskian_ne_zero t
  have h00 : Φ t 0 = 0 := congrFun h0 0
  have h01 : Φ t 1 = 0 := congrFun h0 1
  simp [wronskianLift, h00, h01]

theorem norm_sq_pos (Φ : NondegenProjLift) (t : ℝ) : 0 < Φ t 0 ^ 2 + Φ t 1 ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  have h0 : Φ t 0 = 0 := by nlinarith [sq_nonneg (Φ t 0), sq_nonneg (Φ t 1)]
  have h1 : Φ t 1 = 0 := by nlinarith [sq_nonneg (Φ t 0), sq_nonneg (Φ t 1)]
  apply Φ.ne_zero t
  ext i; fin_cases i <;> assumption

theorem contDiff_wronskian (Φ : NondegenProjLift) : ContDiff ℝ ∞ (wronskianLift Φ) :=
  ((Φ.contDiff_coord 0).mul (contDiff_deriv_top (Φ.contDiff_coord 1))).sub
    ((contDiff_deriv_top (Φ.contDiff_coord 0)).mul (Φ.contDiff_coord 1))

end NondegenProjLift

private lemma wronskianLift_smul {μ : ℝ → ℝ} {Φ : ℝ → (Fin 2 → ℝ)} (hμ : Differentiable ℝ μ)
    (hΦ0 : Differentiable ℝ (fun s ↦ Φ s 0)) (hΦ1 : Differentiable ℝ (fun s ↦ Φ s 1)) (t : ℝ) :
    wronskianLift (fun s ↦ μ s • Φ s) t = μ t ^ 2 * wronskianLift Φ t := by
  have hd0 : deriv (fun s ↦ μ s * Φ s 0) t = deriv μ t * Φ t 0 + μ t * deriv (fun s ↦ Φ s 0) t :=
    ((hμ t).hasDerivAt.mul (hΦ0 t).hasDerivAt).deriv
  have hd1 : deriv (fun s ↦ μ s * Φ s 1) t = deriv μ t * Φ t 1 + μ t * deriv (fun s ↦ Φ s 1) t :=
    ((hμ t).hasDerivAt.mul (hΦ1 t).hasDerivAt).deriv
  dsimp [wronskianLift]
  change μ t * Φ t 0 * deriv (fun s ↦ μ s * Φ s 1) t -
    deriv (fun s ↦ μ s * Φ s 0) t * (μ t * Φ t 1) = _
  rw [hd0, hd1]
  ring

private lemma linearEquiv_fin_two_coord (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ)
    (i : Fin 2) :
    e v i = e ![1, 0] i * v 0 + e ![0, 1] i * v 1 := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp [mul_comm]

private lemma wronskianLift_linearEquiv (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
    {Φ : ℝ → (Fin 2 → ℝ)} (hΦ0 : Differentiable ℝ (fun s ↦ Φ s 0))
    (hΦ1 : Differentiable ℝ (fun s ↦ Φ s 1)) (t : ℝ) :
    wronskianLift (fun s ↦ e (Φ s)) t =
      (e ![1, 0] 0 * e ![0, 1] 1 - e ![0, 1] 0 * e ![1, 0] 1) * wronskianLift Φ t := by
  have hc0 : (fun s ↦ e (Φ s) 0) = fun s ↦ e ![1, 0] 0 * Φ s 0 + e ![0, 1] 0 * Φ s 1 :=
    funext fun s ↦ linearEquiv_fin_two_coord e (Φ s) 0
  have hc1 : (fun s ↦ e (Φ s) 1) = fun s ↦ e ![1, 0] 1 * Φ s 0 + e ![0, 1] 1 * Φ s 1 :=
    funext fun s ↦ linearEquiv_fin_two_coord e (Φ s) 1
  have hd0 : deriv (fun s ↦ e (Φ s) 0) t =
      e ![1, 0] 0 * deriv (fun s ↦ Φ s 0) t + e ![0, 1] 0 * deriv (fun s ↦ Φ s 1) t := by
    rw [hc0]
    exact (((hΦ0 t).hasDerivAt.const_mul (e ![1, 0] 0)).add
      ((hΦ1 t).hasDerivAt.const_mul (e ![0, 1] 0))).deriv
  have hd1 : deriv (fun s ↦ e (Φ s) 1) t =
      e ![1, 0] 1 * deriv (fun s ↦ Φ s 0) t + e ![0, 1] 1 * deriv (fun s ↦ Φ s 1) t := by
    rw [hc1]
    exact (((hΦ0 t).hasDerivAt.const_mul (e ![1, 0] 1)).add
      ((hΦ1 t).hasDerivAt.const_mul (e ![0, 1] 1))).deriv
  dsimp [wronskianLift]
  rw [congrFun hc0 t, congrFun hc1 t, hd0, hd1]
  ring

private lemma det_two_linearEquiv_ne_zero (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) :
    e ![1, 0] 0 * e ![0, 1] 1 - e ![0, 1] 0 * e ![1, 0] 1 ≠ 0 := by
  intro h0
  by_cases hb : e ![0, 1] 1 = 0
  · rw [hb] at h0
    have ha : e ![0, 1] 0 = 0 ∨ e ![1, 0] 1 = 0 := by
      rcases mul_eq_zero.mp (by linarith : e ![0, 1] 0 * e ![1, 0] 1 = 0) with h | h
      · exact Or.inl h
      · exact Or.inr h
    rcases ha with ha0 | ha1
    · have he01 : e ![0, 1] = 0 := by ext i; fin_cases i <;> assumption
      have hne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := by
        intro hc; have := congrFun hc 1; norm_num at this
      exact hne (e.injective (he01.trans e.map_zero.symm))
    · -- Both `e ![1, 0] 1 = 0` and `e ![0, 1] 1 = 0`, contradicting surjectivity onto `![0, 1]`!
      obtain ⟨v, hv⟩ := e.surjective ![0, 1]
      have hv1 := linearEquiv_fin_two_coord e v 1
      rw [hv, ha1, hb] at hv1
      norm_num at hv1
  · let v : Fin 2 → ℝ := ![e ![0, 1] 1, -e ![1, 0] 1]
    have hv_ne : v ≠ 0 := by
      intro hc; exact hb (congrFun hc 0)
    have hev : e v = 0 := by
      ext i
      rw [linearEquiv_fin_two_coord e v i]
      fin_cases i
      · dsimp [v]; linarith
      · dsimp [v]; ring
    exact hv_ne (e.injective (hev.trans e.map_zero.symm))

/-- Unit-Wronskian normalization `Φ̂(t) = ((W(Φ)(t))²)^(-1/4) • Φ(t)` of a `NondegenProjLift`,
satisfying `(W(Φ̂)(t))² = 1` and constant `W(Φ̂)(t) = W(Φ̂)(0) ∈ {±1}` everywhere on `ℝ`. -/
noncomputable def normalizeLift (Φ : NondegenProjLift) : NondegenProjLift where
  toFun t := ((wronskianLift Φ t ^ 2) ^ (-(1 / 4 : ℝ))) • Φ t
  contDiff := by
    have hrpow : ContDiff ℝ ∞ (fun t ↦ (wronskianLift Φ t ^ 2) ^ (-(1 / 4 : ℝ))) :=
      (Φ.contDiff_wronskian.pow 2).rpow contDiff_const
        (fun t ↦ pow_ne_zero 2 (Φ.wronskian_ne_zero t))
    rw [contDiff_pi]
    intro i
    exact hrpow.mul (Φ.contDiff_coord i)
  wronskian_ne_zero t := by
    have hrpow : ContDiff ℝ ∞ (fun s ↦ (wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ))) :=
      (Φ.contDiff_wronskian.pow 2).rpow contDiff_const
        (fun s ↦ pow_ne_zero 2 (Φ.wronskian_ne_zero s))
    rw [wronskianLift_smul (hrpow.differentiable (by simp))
      ((Φ.contDiff_coord 0).differentiable (by simp))
      ((Φ.contDiff_coord 1).differentiable (by simp))]
    exact mul_ne_zero (pow_ne_zero 2 (Real.rpow_pos_of_pos
      (sq_pos_of_ne_zero (Φ.wronskian_ne_zero t)) _).ne') (Φ.wronskian_ne_zero t)

private lemma wronskianLift_normalizeLift_sq (Φ : NondegenProjLift) (t : ℝ) :
    wronskianLift (normalizeLift Φ) t ^ 2 = 1 := by
  have hrpow : ContDiff ℝ ∞ (fun s ↦ (wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ))) :=
    (Φ.contDiff_wronskian.pow 2).rpow contDiff_const
      (fun s ↦ pow_ne_zero 2 (Φ.wronskian_ne_zero s))
  have hw := wronskianLift_smul (hrpow.differentiable (by simp))
    ((Φ.contDiff_coord 0).differentiable (by simp))
    ((Φ.contDiff_coord 1).differentiable (by simp)) t
  change wronskianLift (fun s ↦ ((wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ))) • Φ s) t ^ 2 = 1
  rw [hw]
  set w2 := wronskianLift Φ t ^ 2
  have hw2_pos : 0 < w2 := sq_pos_of_ne_zero (Φ.wronskian_ne_zero t)
  calc
    ((w2 ^ (-(1 / 4 : ℝ))) ^ 2 * wronskianLift Φ t) ^ 2
        = (w2 ^ (-(1 / 4 : ℝ))) ^ 4 * w2 := by ring
    _ = w2 ^ (-(1 / 4 : ℝ) * (4 : ℕ)) * w2 ^ (1 : ℝ) := by
      rw [← Real.rpow_mul_natCast hw2_pos.le, Real.rpow_one]
    _ = w2 ^ (-(1 / 4 : ℝ) * (4 : ℕ) + 1) := (Real.rpow_add hw2_pos _ _).symm
    _ = 1 := by norm_num

private lemma wronskianLift_normalizeLift_const (Φ : NondegenProjLift) (t : ℝ) :
    wronskianLift (normalizeLift Φ) t = wronskianLift (normalizeLift Φ) 0 :=
  const_of_sq_eq_one (normalizeLift Φ).contDiff_wronskian (wronskianLift_normalizeLift_sq Φ) t

/-- Canonical smooth Hill potential `u[Φ]` associated to a `NondegenProjLift` via its unit-Wronskian
normalization `normalizeLift Φ`. -/
noncomputable def hillPotentialOfLift (Φ : NondegenProjLift) (t : ℝ) : ℝ :=
  (iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 1) t * deriv (fun s ↦ normalizeLift Φ s 0) t -
    iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 0) t * deriv (fun s ↦ normalizeLift Φ s 1) t) /
    wronskianLift (normalizeLift Φ) t

theorem contDiff_hillPotentialOfLift (Φ : NondegenProjLift) :
    ContDiff ℝ ∞ (hillPotentialOfLift Φ) :=
  (((contDiff_iteratedDeriv_top ((normalizeLift Φ).contDiff_coord 1) 2).mul
      (contDiff_deriv_top ((normalizeLift Φ).contDiff_coord 0))).sub
    ((contDiff_iteratedDeriv_top ((normalizeLift Φ).contDiff_coord 0) 2).mul
      (contDiff_deriv_top ((normalizeLift Φ).contDiff_coord 1)))).div
    (normalizeLift Φ).contDiff_wronskian (normalizeLift Φ).wronskian_ne_zero

/-- Both coordinates of `normalizeLift Φ` solve `hillOperator (hillPotentialOfLift Φ) ψ = 0`. -/
theorem hillOperator_normalizeLift_eq_zero (Φ : NondegenProjLift) (i : Fin 2) (t : ℝ) :
    hillOperator (hillPotentialOfLift Φ) (fun s ↦ normalizeLift Φ s i) t = 0 := by
  have hW_deriv : normalizeLift Φ t 0 * iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 1) t -
      iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 0) t * normalizeLift Φ t 1 = 0 := by
    have hd0 := (((normalizeLift Φ).contDiff_coord 0).differentiable (by simp) t).hasDerivAt
    have hd1 := (((normalizeLift Φ).contDiff_coord 1).differentiable (by simp) t).hasDerivAt
    have hdd0 :=
      ((contDiff_deriv_top ((normalizeLift Φ).contDiff_coord 0)).differentiable (by simp)
        t).hasDerivAt
    have hdd1 :=
      ((contDiff_deriv_top ((normalizeLift Φ).contDiff_coord 1)).differentiable (by simp)
        t).hasDerivAt
    have hw_has : HasDerivAt (wronskianLift (normalizeLift Φ))
        ((deriv (fun s ↦ normalizeLift Φ s 0) t * deriv (fun s ↦ normalizeLift Φ s 1) t +
            normalizeLift Φ t 0 * deriv (deriv (fun s ↦ normalizeLift Φ s 1)) t) -
          (deriv (deriv (fun s ↦ normalizeLift Φ s 0)) t * normalizeLift Φ t 1 +
            deriv (fun s ↦ normalizeLift Φ s 0) t * deriv (fun s ↦ normalizeLift Φ s 1) t)) t :=
      (hd0.mul hdd1).sub (hdd0.mul hd1)
    have hconst_fun : wronskianLift (normalizeLift Φ) = fun _ ↦ wronskianLift (normalizeLift Φ) 0 :=
      funext (wronskianLift_normalizeLift_const Φ)
    have hzero : HasDerivAt (wronskianLift (normalizeLift Φ)) 0 t := by
      rw [hconst_fun]; exact hasDerivAt_const t _
    have heq := hw_has.unique hzero
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    linarith
  have hw_ne : wronskianLift (normalizeLift Φ) t ≠ 0 := (normalizeLift Φ).wronskian_ne_zero t
  rw [hillOperator_apply, hillPotentialOfLift]
  fin_cases i
  · change iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 0) t + _ * normalizeLift Φ t 0 = 0
    rw [div_mul_eq_mul_div, add_div' _ _ _ hw_ne, div_eq_zero_iff]
    left
    dsimp only [wronskianLift]
    linear_combination deriv (fun s ↦ normalizeLift Φ s 0) t * hW_deriv
  · change iteratedDeriv 2 (fun s ↦ normalizeLift Φ s 1) t + _ * normalizeLift Φ t 1 = 0
    rw [div_mul_eq_mul_div, add_div' _ _ _ hw_ne, div_eq_zero_iff]
    left
    dsimp only [wronskianLift]
    linear_combination deriv (fun s ↦ normalizeLift Φ s 1) t * hW_deriv

/-- If any `NondegenProjLift` `Φ` already satisfies `hillOperator u (Φ · 0) = 0` and
`hillOperator u (Φ · 1) = 0` with constant Wronskian, then `hillPotentialOfLift Φ = u`. -/
private lemma hillPotentialOfLift_eq_of_sol {Φ : NondegenProjLift} {u : ℝ → ℝ}
    (h0 : ∀ t, hillOperator u (fun s ↦ Φ s 0) t = 0)
    (h1 : ∀ t, hillOperator u (fun s ↦ Φ s 1) t = 0)
    (hw_const : ∀ t, wronskianLift Φ t = wronskianLift Φ 0) :
    hillPotentialOfLift Φ = u := by
  let c : ℝ := (wronskianLift Φ 0 ^ 2) ^ (-(1 / 4 : ℝ))
  have hnorm : ∀ s, normalizeLift Φ s = c • Φ s := fun s ↦ by
    ext i
    change (wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ)) * Φ s i = c * Φ s i
    rw [hw_const s]
  have hnorm_sol (i : Fin 2) (t : ℝ) :
      hillOperator u (fun s ↦ normalizeLift Φ s i) t = 0 := by
    have hfun : (fun s ↦ normalizeLift Φ s i) = fun s ↦ c * Φ s i :=
      funext fun s ↦ congrFun (hnorm s) i
    rw [hillOperator_apply, hfun, iteratedDeriv_const_mul_field, congrFun (hnorm t) i,
      Pi.smul_apply, smul_eq_mul]
    have hi := if h : i = 0 then h ▸ h0 t else
      (by fin_cases i <;> [contradiction; exact h1 t])
    rw [hillOperator_apply] at hi
    linear_combination c * hi
  ext t
  have ha0 := hillOperator_normalizeLift_eq_zero Φ 0 t
  have ha1 := hillOperator_normalizeLift_eq_zero Φ 1 t
  have hb0 := hnorm_sol 0 t
  have hb1 := hnorm_sol 1 t
  rw [hillOperator_apply] at ha0 ha1 hb0 hb1
  have hdiff0 : (hillPotentialOfLift Φ t - u t) * normalizeLift Φ t 0 = 0 := by linarith
  have hdiff1 : (hillPotentialOfLift Φ t - u t) * normalizeLift Φ t 1 = 0 := by linarith
  have hsq : (hillPotentialOfLift Φ t - u t) *
      (normalizeLift Φ t 0 ^ 2 + normalizeLift Φ t 1 ^ 2) = 0 := by
    linear_combination normalizeLift Φ t 0 * hdiff0 + normalizeLift Φ t 1 * hdiff1
  have hpos := (normalizeLift Φ).norm_sq_pos t
  rcases mul_eq_zero.mp hsq with hzero | hbad
  · exact sub_eq_zero.mp hzero
  · exfalso; linarith

/-- **Invariance of `hillPotentialOfLift` under `GL(2, ℝ)` and smooth nowhere-vanishing rescaling**:
if `Ψ(t) = μ(t) • e (Φ(t))` for a smooth `μ` and `e : ℝ² ≃ₗ[ℝ] ℝ²`, then
`hillPotentialOfLift Ψ = hillPotentialOfLift Φ`. -/
theorem hillPotentialOfLift_smul_linearEquiv {Φ Ψ : NondegenProjLift} {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
    (hΨ : ∀ t, Ψ t = μ t • e (Φ t)) :
    hillPotentialOfLift Ψ = hillPotentialOfLift Φ := by
  have hμ_ne : ∀ t, μ t ≠ 0 := fun t h0 ↦ by
    apply Ψ.ne_zero t
    rw [hΨ t, h0, zero_smul]
  let r : ℝ → ℝ := fun t ↦ (wronskianLift Φ t ^ 2) ^ (-(1 / 4 : ℝ))
  have hr_pos : ∀ t, 0 < r t := fun t ↦
    Real.rpow_pos_of_pos (sq_pos_of_ne_zero (Φ.wronskian_ne_zero t)) _
  have hΨ_eq : ∀ t, Ψ t = (μ t / r t) • e (normalizeLift Φ t) := fun t ↦ by
    rw [hΨ t]
    have hΦn : normalizeLift Φ t = r t • Φ t := rfl
    rw [hΦn, map_smul, smul_smul, div_mul_cancel₀ _ (hr_pos t).ne']
  let ν : ℝ → ℝ := fun t ↦ μ t / r t
  have hν_smooth : ContDiff ℝ ∞ ν :=
    hμ.div ((Φ.contDiff_wronskian.pow 2).rpow contDiff_const
      (fun t ↦ pow_ne_zero 2 (Φ.wronskian_ne_zero t))) (fun t ↦ (hr_pos t).ne')
  have hν_ne : ∀ t, ν t ≠ 0 := fun t ↦ div_ne_zero (hμ_ne t) (hr_pos t).ne'
  let D : ℝ := e ![1, 0] 0 * e ![0, 1] 1 - e ![0, 1] 0 * e ![1, 0] 1
  have hdet_ne : D ≠ 0 := det_two_linearEquiv_ne_zero e
  have hwΨ : ∀ t, wronskianLift Ψ t = ν t ^ 2 * D * wronskianLift (normalizeLift Φ) t := fun t ↦ by
    have hfun : (⇑Ψ) = fun s ↦ ν s • e (normalizeLift Φ s) := funext hΨ_eq
    have heΦn : ContDiff ℝ ∞ (fun s ↦ e (normalizeLift Φ s)) :=
      e.toContinuousLinearEquiv.contDiff.comp (normalizeLift Φ).contDiff
    rw [hfun, wronskianLift_smul (hν_smooth.differentiable (by simp))
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp heΦn).differentiable (by simp))
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp heΦn).differentiable (by simp)),
      wronskianLift_linearEquiv e (((normalizeLift Φ).contDiff_coord 0).differentiable (by simp))
        (((normalizeLift Φ).contDiff_coord 1).differentiable (by simp))]
    dsimp [D]
    ring
  let s : ℝ → ℝ := fun t ↦ ν t * (ν t ^ 2) ^ (-(1 / 2 : ℝ))
  have hs_smooth : ContDiff ℝ ∞ s :=
    hν_smooth.mul ((hν_smooth.pow 2).rpow contDiff_const (fun t ↦ pow_ne_zero 2 (hν_ne t)))
  have hs_sq : ∀ t, s t ^ 2 = 1 := fun t ↦ by
    dsimp [s]
    have hpos : 0 < ν t ^ 2 := sq_pos_of_ne_zero (hν_ne t)
    calc
      (ν t * (ν t ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2
          = ν t ^ 2 * ((ν t ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 := by ring
      _ = (ν t ^ 2) ^ (1 : ℝ) * (ν t ^ 2) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) := by
        rw [Real.rpow_one, ← Real.rpow_mul_natCast hpos.le]
      _ = (ν t ^ 2) ^ (1 + -(1 / 2 : ℝ) * (2 : ℕ)) := (Real.rpow_add hpos _ _).symm
      _ = 1 := by norm_num
  have hs_const : ∀ t, s t = s 0 := const_of_sq_eq_one hs_smooth hs_sq
  let d : ℝ := s 0 * (D ^ 2) ^ (-(1 / 4 : ℝ))
  have hΨn_eq : ∀ t, normalizeLift Ψ t = d • e (normalizeLift Φ t) := fun t ↦ by
    change ((wronskianLift Ψ t ^ 2) ^ (-(1 / 4 : ℝ))) • Ψ t = d • e (normalizeLift Φ t)
    rw [hwΨ t, hΨ_eq t]
    have hw_sq : wronskianLift (normalizeLift Φ) t ^ 2 = 1 := wronskianLift_normalizeLift_sq Φ t
    have hprod_sq : (ν t ^ 2 * D * wronskianLift (normalizeLift Φ) t) ^ 2 =
        (ν t ^ 2) ^ 2 * D ^ 2 := by
      calc (ν t ^ 2 * D * wronskianLift (normalizeLift Φ) t) ^ 2
          = (ν t ^ 2) ^ 2 * D ^ 2 * wronskianLift (normalizeLift Φ) t ^ 2 := by ring
        _ = (ν t ^ 2) ^ 2 * D ^ 2 := by rw [hw_sq, mul_one]
    have hν2_pos : 0 < ν t ^ 2 := sq_pos_of_ne_zero (hν_ne t)
    have hdet2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hdet_ne
    have hrpow_split : ((ν t ^ 2) ^ 2 * D ^ 2) ^ (-(1 / 4 : ℝ)) =
        (ν t ^ 2) ^ (-(1 / 2 : ℝ)) * (D ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.mul_rpow (sq_nonneg _) hdet2_pos.le,
        ← Real.rpow_natCast (ν t ^ 2) 2, ← Real.rpow_mul hν2_pos.le]
      norm_num
    rw [hprod_sq, hrpow_split, smul_smul]
    congr 1
    calc
      ((ν t ^ 2) ^ (-(1 / 2 : ℝ)) * (D ^ 2) ^ (-(1 / 4 : ℝ))) * ν t
          = s t * (D ^ 2) ^ (-(1 / 4 : ℝ)) := by dsimp [s]; ring
      _ = d := by rw [hs_const t]
  have hΨn_sol : ∀ (i : Fin 2) (t : ℝ),
      hillOperator (hillPotentialOfLift Φ) (fun x ↦ normalizeLift Ψ x i) t = 0 := fun i t ↦ by
    let c0 : ℝ := d * e ![1, 0] i
    let c1 : ℝ := d * e ![0, 1] i
    have hcoord : (fun x ↦ normalizeLift Ψ x i) =
        (fun x ↦ c0 * normalizeLift Φ x 0) + fun x ↦ c1 * normalizeLift Φ x 1 := by
      ext x
      rw [hΨn_eq x, Pi.smul_apply, smul_eq_mul, linearEquiv_fin_two_coord e (normalizeLift Φ x) i]
      dsimp [c0, c1]
      ring
    rw [hillOperator_apply, hcoord, congrFun hcoord t]
    have h1 : ContDiffAt ℝ 2 (fun x ↦ c0 * normalizeLift Φ x 0) t :=
      (contDiff_const.mul ((normalizeLift Φ).contDiff_coord 0)).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ 2 (fun x ↦ c1 * normalizeLift Φ x 1) t :=
      (contDiff_const.mul ((normalizeLift Φ).contDiff_coord 1)).contDiffAt.of_le (by simp)
    rw [iteratedDeriv_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    dsimp only [Pi.add_apply]
    have hsol0 := hillOperator_normalizeLift_eq_zero Φ 0 t
    have hsol1 := hillOperator_normalizeLift_eq_zero Φ 1 t
    rw [hillOperator_apply] at hsol0 hsol1
    linear_combination c0 * hsol0 + c1 * hsol1
  ext t
  have ha0 := hillOperator_normalizeLift_eq_zero Ψ 0 t
  have ha1 := hillOperator_normalizeLift_eq_zero Ψ 1 t
  have hb0 := hΨn_sol 0 t
  have hb1 := hΨn_sol 1 t
  rw [hillOperator_apply] at ha0 ha1 hb0 hb1
  have h0 : (hillPotentialOfLift Ψ t - hillPotentialOfLift Φ t) * normalizeLift Ψ t 0 = 0 := by
    linarith
  have h1 : (hillPotentialOfLift Ψ t - hillPotentialOfLift Φ t) * normalizeLift Ψ t 1 = 0 := by
    linarith
  have hsq : (hillPotentialOfLift Ψ t - hillPotentialOfLift Φ t) *
      (normalizeLift Ψ t 0 ^ 2 + normalizeLift Ψ t 1 ^ 2) = 0 := by
    linear_combination normalizeLift Ψ t 0 * h0 + normalizeLift Ψ t 1 * h1
  rcases mul_eq_zero.mp hsq with hzero | hbad
  · exact sub_eq_zero.mp hzero
  · exfalso; linarith [(normalizeLift Ψ).norm_sq_pos t]

/-- **Affine-chart Schwarzian formula (`u(t) = (1/2) S(f)(t)`)**: for any `NondegenProjLift` `Φ`,
at any point `t` where `Φ t 1 ≠ 0`, the inhomogeneous coordinate `f(s) = Φ s 0 / Φ s 1` satisfies
`hillPotentialOfLift Φ t = (1 / 2) * Dynamics.schwarzian f t`. -/
theorem hillPotentialOfLift_eq_half_schwarzian (Φ : NondegenProjLift) {t : ℝ}
    (hΦ1 : Φ t 1 ≠ 0) :
    hillPotentialOfLift Φ t = (1 / 2 : ℝ) * Dynamics.schwarzian (fun s ↦ Φ s 0 / Φ s 1) t := by
  let Φn := normalizeLift Φ
  have hr_pos : ∀ s, 0 < (wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ)) := fun s ↦
    Real.rpow_pos_of_pos (sq_pos_of_ne_zero (Φ.wronskian_ne_zero s)) _
  have hΦ1_ev : ∀ᶠ s in 𝓝 t, Φ s 1 ≠ 0 :=
    (Φ.contDiff_coord 1).continuous.continuousAt.eventually_ne hΦ1
  have hΦn1_ne : Φn t 1 ≠ 0 := mul_ne_zero (hr_pos t).ne' hΦ1
  have hΦn1_ev : ∀ᶠ s in 𝓝 t, Φn s 1 ≠ 0 :=
    (Φn.contDiff_coord 1).continuous.continuousAt.eventually_ne hΦn1_ne
  let g : ℝ → ℝ := fun s ↦ Φn s 0 / Φn s 1
  have hfg_ev : (fun s ↦ Φ s 0 / Φ s 1) =ᶠ[𝓝 t] g := by
    filter_upwards [hΦ1_ev] with s hs1
    change Φ s 0 / Φ s 1 =
      (((wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ))) * Φ s 0) /
        (((wronskianLift Φ s ^ 2) ^ (-(1 / 4 : ℝ))) * Φ s 1)
    exact (mul_div_mul_left (Φ s 0) (Φ s 1) (hr_pos s).ne').symm
  rw [Dynamics.schwarzian_congr_nhds hfg_ev]
  have hg_smooth : ContDiffAt ℝ 3 g t :=
    ((Φn.contDiff_coord 0).contDiffAt.div (Φn.contDiff_coord 1).contDiffAt hΦn1_ne).of_le
      (by simp)
  let w0 : ℝ := wronskianLift Φn 0
  have hw0_ne : w0 ≠ 0 := Φn.wronskian_ne_zero 0
  have hdg_ev : deriv g =ᶠ[𝓝 t] fun s ↦ -w0 / Φn s 1 ^ 2 := by
    filter_upwards [hΦn1_ev] with s hs1
    have hd := (((Φn.contDiff_coord 0).differentiable (by simp) s).hasDerivAt.div
      ((Φn.contDiff_coord 1).differentiable (by simp) s).hasDerivAt hs1).deriv
    change deriv ((fun x ↦ Φn x 0) / fun x ↦ Φn x 1) s = _
    rw [hd]
    have hw := wronskianLift_normalizeLift_const Φ s
    dsimp [wronskianLift, Φn] at hw
    have hnum : deriv (fun x ↦ Φn x 0) s * Φn s 1 - Φn s 0 * deriv (fun x ↦ Φn x 1) s = -w0 := by
      dsimp [w0, Φn, wronskianLift]; linarith
    rw [hnum]
  have hdg_ne : deriv g t ≠ 0 := by
    rw [hdg_ev.self_of_nhds]
    exact div_ne_zero (neg_ne_zero.mpr hw0_ne) (pow_ne_zero 2 hΦn1_ne)
  have hddg_ev : iteratedDeriv 2 g =ᶠ[𝓝 t]
      fun s ↦ 2 * w0 * deriv (fun x ↦ Φn x 1) s / Φn s 1 ^ 3 := by
    have h2 : iteratedDeriv 2 g = deriv (deriv g) := by
      ext s; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    refine hdg_ev.deriv.trans ?_
    filter_upwards [hΦn1_ev] with s hs1
    have hd1 := ((Φn.contDiff_coord 1).differentiable (by simp) s).hasDerivAt
    have hd_sq : HasDerivAt (fun x ↦ Φn x 1 ^ 2) (2 * Φn s 1 * deriv (fun x ↦ Φn x 1) s) s := by
      have hm := (hd1.mul hd1).congr_deriv (by ring : deriv (fun x ↦ Φn x 1) s * Φn s 1 +
        Φn s 1 * deriv (fun x ↦ Φn x 1) s = 2 * Φn s 1 * deriv (fun x ↦ Φn x 1) s)
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hquot := ((hasDerivAt_const s (-w0)).div hd_sq (pow_ne_zero 2 hs1)).deriv
    change deriv ((fun _ : ℝ ↦ -w0) / fun x ↦ Φn x 1 ^ 2) s = _
    rw [hquot]
    field_simp
    ring
  have hlog : (fun s ↦ iteratedDeriv 2 g s / deriv g s) =ᶠ[𝓝 t]
      fun s ↦ -2 * deriv (fun x ↦ Φn x 1) s / Φn s 1 := by
    filter_upwards [hdg_ev, hddg_ev, hΦn1_ev] with s hds hdds hs1
    rw [hdds, hds]
    field_simp
  have hsol1 := hillOperator_normalizeLift_eq_zero Φ 1 t
  rw [hillOperator_apply, mul_comm (hillPotentialOfLift Φ t)] at hsol1
  have hS := schwarzian_eq_two_mul_of_log_deriv_scale hg_smooth hdg_ne
    ((Φn.contDiff_coord 1).contDiffAt.of_le (by simp)) hΦn1_ne hlog hsol1
  linarith

/-- **Global smooth fundamental Hill lift**: every `u : ℝ → ℝ` with `ContDiff ℝ ∞ u` admits a
`NondegenProjLift` `Φ` solving `L_u Φ₀ = L_u Φ₁ = 0` with initial conditions
`(Φ₀(0), Φ₀'(0)) = (1, 0)`, `(Φ₁(0), Φ₁'(0)) = (0, 1)` and unit Wronskian `W(Φ) ≡ 1`. -/
theorem exists_smooth_hill_fundamental_lift {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    ∃ Φ : NondegenProjLift,
      (∀ t, hillOperator u (fun s ↦ Φ s 0) t = 0) ∧
      (∀ t, hillOperator u (fun s ↦ Φ s 1) t = 0) ∧
      Φ 0 0 = 1 ∧ deriv (fun s ↦ Φ s 0) 0 = 0 ∧
      Φ 0 1 = 0 ∧ deriv (fun s ↦ Φ s 1) 0 = 1 ∧
      (∀ t, wronskianLift Φ t = 1) := by
  obtain ⟨Y0, hY0_smooth, hY0_init, hY0_deriv⟩ := exists_global_smooth_hill_vec hu ![1, 0]
  obtain ⟨Y1, hY1_smooth, hY1_init, hY1_deriv⟩ := exists_global_smooth_hill_vec hu ![0, 1]
  have hcomp_sol (Y : ℝ → (Fin 2 → ℝ))
      (hY_d : ∀ t, HasDerivAt Y (hillSysVec u t (Y t)) t) :
      (∀ t, deriv (fun s ↦ Y s 0) t = Y t 1) ∧
        (∀ t, hillOperator u (fun s ↦ Y s 0) t = 0) := by
    have hd0 : ∀ t, deriv (fun s ↦ Y s 0) t = Y t 1 := fun t ↦
      ((hasDerivAt_pi.mp (hY_d t)) 0).deriv
    refine ⟨hd0, fun t ↦ ?_⟩
    have hd1 : deriv (fun s ↦ Y s 1) t = -u t * Y t 0 :=
      ((hasDerivAt_pi.mp (hY_d t)) 1).deriv
    rw [hillOperator_apply, iteratedDeriv_succ, iteratedDeriv_one, funext hd0, hd1]
    ring
  obtain ⟨hd_Y0, hsol_Y0⟩ := hcomp_sol Y0 hY0_deriv
  obtain ⟨hd_Y1, hsol_Y1⟩ := hcomp_sol Y1 hY1_deriv
  let raw : ℝ → (Fin 2 → ℝ) := fun t ↦ ![Y0 t 0, Y1 t 0]
  have hc0 : ContDiff ℝ ∞ (fun s ↦ Y0 s 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hY0_smooth
  have hc1 : ContDiff ℝ ∞ (fun s ↦ Y1 s 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hY1_smooth
  have hraw_smooth : ContDiff ℝ ∞ raw := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hraw_w : ∀ t, wronskianLift raw t = 1 := by
    have hw0 : wronskianLift raw 0 = 1 := by
      dsimp [wronskianLift, raw]
      rw [hd_Y0 0, hd_Y1 0, hY0_init, hY1_init]
      norm_num
    have hw_d : ∀ t, deriv (wronskianLift raw) t = 0 := fun t ↦ by
      have hd_a := (hc0.differentiable (by simp) t).hasDerivAt
      have hd_b := (hc1.differentiable (by simp) t).hasDerivAt
      have hdd_a := ((contDiff_deriv_top hc0).differentiable (by simp) t).hasDerivAt
      have hdd_b := ((contDiff_deriv_top hc1).differentiable (by simp) t).hasDerivAt
      have hw_has : deriv (wronskianLift raw) t =
          (deriv (fun s ↦ Y0 s 0) t * deriv (fun s ↦ Y1 s 0) t +
            Y0 t 0 * deriv (deriv (fun s ↦ Y1 s 0)) t) -
          (deriv (deriv (fun s ↦ Y0 s 0)) t * Y1 t 0 +
            deriv (fun s ↦ Y0 s 0) t * deriv (fun s ↦ Y1 s 0) t) :=
        ((hd_a.mul hdd_b).sub (hdd_a.mul hd_b)).deriv
      rw [hw_has]
      have hs0 := hsol_Y0 t
      have hs1 := hsol_Y1 t
      rw [hillOperator_apply, iteratedDeriv_succ, iteratedDeriv_one] at hs0 hs1
      linear_combination Y0 t 0 * hs1 - Y1 t 0 * hs0
    have hw_diff : Differentiable ℝ (wronskianLift raw) :=
      ((hc0.mul (contDiff_deriv_top hc1)).sub
        ((contDiff_deriv_top hc0).mul hc1)).differentiable (by simp)
    exact fun t ↦ (is_const_of_deriv_eq_zero hw_diff hw_d t 0).trans hw0
  let Φ : NondegenProjLift := ⟨raw, hraw_smooth, fun t ↦ by rw [hraw_w t]; exact one_ne_zero⟩
  refine ⟨Φ, hsol_Y0, hsol_Y1, ?_, ?_, ?_, ?_, hraw_w⟩
  · change Y0 0 0 = 1; rw [hY0_init]; rfl
  · change deriv (fun s ↦ Y0 s 0) 0 = 0; rw [hd_Y0 0, hY0_init]; rfl
  · change Y1 0 0 = 0; rw [hY1_init]; rfl
  · change deriv (fun s ↦ Y1 s 0) 0 = 1; rw [hd_Y1 0, hY1_init]; rfl

/-- Smooth nondegenerate curve `γ : ℝ → ℙ ℝ (Fin 2 → ℝ)` in the real projective line admitting a
global smooth nondegenerate homogeneous lift `Φ : NondegenProjLift`. -/
@[ext]
structure NondegenProjCurve where
  /-- Underlying curve `ℝ → ℙ ℝ (Fin 2 → ℝ)`. -/
  toFun : ℝ → ℙ ℝ (Fin 2 → ℝ)
  /-- Existence of a smooth nondegenerate homogeneous lift. -/
  exists_lift : ∃ Φ : NondegenProjLift,
    ∀ t : ℝ, toFun t = Projectivization.mk ℝ (Φ t) (Φ.ne_zero t)

instance : CoeFun NondegenProjCurve (fun _ ↦ ℝ → ℙ ℝ (Fin 2 → ℝ)) := ⟨NondegenProjCurve.toFun⟩

/-- Projective (`PGL(2, ℝ)`) equivalence relation on `NondegenProjCurve`: `γ₁ ≈ γ₂` iff there exists
`e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)` with `γ₂(t) = Projectivization.map e.toLinearMap _ (γ₁(t))`. -/
def pglCurveSetoid : Setoid NondegenProjCurve where
  r γ₁ γ₂ := ∃ e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
    ∀ t : ℝ, γ₂ t = Projectivization.map e.toLinearMap e.injective (γ₁ t)
  iseqv :=
    { refl := fun γ ↦ ⟨LinearEquiv.refl ℝ _, fun t ↦ by
        induction (γ t) using Projectivization.ind with | h v hv => rfl⟩
      symm := by
        rintro γ₁ γ₂ ⟨e, he⟩
        refine ⟨e.symm, fun t ↦ ?_⟩
        rw [he t]
        induction (γ₁ t) using Projectivization.ind with
        | h v hv => simp [Projectivization.map_mk]
      trans := by
        rintro γ₁ γ₂ γ₃ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
        refine ⟨e₁.trans e₂, fun t ↦ ?_⟩
        rw [he₂ t, he₁ t]
        induction (γ₁ t) using Projectivization.ind with
        | h v hv => simp [Projectivization.map_mk] }

private lemma exists_smooth_ratio_of_proj_eq {Φ Ψ : NondegenProjLift}
    (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))
    (hproj : ∀ t : ℝ, Projectivization.mk ℝ (Ψ t) (Ψ.ne_zero t) =
      Projectivization.map e.toLinearMap e.injective
        (Projectivization.mk ℝ (Φ t) (Φ.ne_zero t))) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ∀ t : ℝ, Ψ t = μ t • e (Φ t) := by
  let EΦ : ℝ → (Fin 2 → ℝ) := fun t ↦ e (Φ t)
  have hEΦ_smooth : ContDiff ℝ ∞ EΦ := e.toContinuousLinearEquiv.contDiff.comp Φ.contDiff
  have hEΦ_ne : ∀ t, EΦ t ≠ 0 := fun t h0 ↦ Φ.ne_zero t (e.injective (h0.trans e.map_zero.symm))
  have hEΦ_pos : ∀ t, 0 < EΦ t 0 ^ 2 + EΦ t 1 ^ 2 := fun t ↦ by
    by_contra hle; rw [not_lt] at hle
    have h0 : EΦ t 0 = 0 := by nlinarith [sq_nonneg (EΦ t 0), sq_nonneg (EΦ t 1)]
    have h1 : EΦ t 1 = 0 := by nlinarith [sq_nonneg (EΦ t 0), sq_nonneg (EΦ t 1)]
    apply hEΦ_ne t; ext i; fin_cases i <;> assumption
  let cE0 := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hEΦ_smooth
  let cE1 := (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp hEΦ_smooth
  let μ : ℝ → ℝ := fun t ↦ (Ψ t 0 * EΦ t 0 + Ψ t 1 * EΦ t 1) / (EΦ t 0 ^ 2 + EΦ t 1 ^ 2)
  have hμ_smooth : ContDiff ℝ ∞ μ :=
    (((Ψ.contDiff_coord 0).mul cE0).add ((Ψ.contDiff_coord 1).mul cE1)).div
      ((cE0.pow 2).add (cE1.pow 2)) fun t ↦ (hEΦ_pos t).ne'
  refine ⟨μ, hμ_smooth, fun t ↦ ?_⟩
  have hmk : Projectivization.mk ℝ (Ψ t) (Ψ.ne_zero t) =
      Projectivization.mk ℝ (EΦ t) (hEΦ_ne t) := by
    simpa [Projectivization.map_mk, EΦ] using hproj t
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ (Ψ t) (EΦ t) (Ψ.ne_zero t) (hEΦ_ne t)).mp hmk
  have hμ_eq_a : μ t = a := by
    dsimp [μ]; rw [← ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hne := (hEΦ_pos t).ne'; field_simp
  rw [hμ_eq_a, ha]

private noncomputable def hillPotentialOfCurve (γ : NondegenProjCurve) :
    {u : ℝ → ℝ // ContDiff ℝ ∞ u} :=
  ⟨hillPotentialOfLift γ.exists_lift.choose, contDiff_hillPotentialOfLift γ.exists_lift.choose⟩

private noncomputable def curveOfLift (Φ : NondegenProjLift) : NondegenProjCurve :=
  ⟨fun t ↦ Projectivization.mk ℝ (Φ t) (Φ.ne_zero t), ⟨Φ, fun _ ↦ rfl⟩⟩

/-- **Sturm–Ovsienko–Tabachnikov classification theorem**: canonical bijection between
`PGL(2, ℝ)`-equivalence classes of smooth nondegenerate curves `ℝ → ℙ ℝ (Fin 2 → ℝ)` and smooth
Hill potentials `{u : ℝ → ℝ // ContDiff ℝ ∞ u}`. -/
noncomputable def nondegenProjCurveQuotientEquivHillPotential :
    Quotient pglCurveSetoid ≃ {u : ℝ → ℝ // ContDiff ℝ ∞ u} where
  toFun := Quotient.lift hillPotentialOfCurve fun γ₁ γ₂ ⟨e, he⟩ ↦ by
    apply Subtype.ext
    obtain ⟨μ, hμ, hΨ⟩ := exists_smooth_ratio_of_proj_eq (Φ := γ₁.exists_lift.choose)
      (Ψ := γ₂.exists_lift.choose) e fun t ↦ by
      rw [← γ₂.exists_lift.choose_spec t, ← γ₁.exists_lift.choose_spec t, he t]
    exact (hillPotentialOfLift_smul_linearEquiv hμ e hΨ).symm
  invFun u :=
    Quotient.mk pglCurveSetoid (curveOfLift (exists_smooth_hill_fundamental_lift u.2).choose)
  right_inv u := by
    apply Subtype.ext
    let h := exists_smooth_hill_fundamental_lift u.2; let Φu := h.choose
    obtain ⟨hsol0, hsol1, -, -, -, -, hw1⟩ := h.choose_spec
    let γ := curveOfLift Φu; let Φc := γ.exists_lift.choose
    obtain ⟨μ, hμ, hΨ⟩ := exists_smooth_ratio_of_proj_eq (Φ := Φu) (Ψ := Φc)
      (LinearEquiv.refl ℝ _) fun t ↦ by
      rw [Projectivization.map_mk]; exact (γ.exists_lift.choose_spec t).symm
    exact (hillPotentialOfLift_smul_linearEquiv hμ (LinearEquiv.refl ℝ _) hΨ).trans
      (hillPotentialOfLift_eq_of_sol hsol0 hsol1 fun t ↦ by rw [hw1 t, hw1 0])
  left_inv q := by
    induction q using Quotient.ind with
    | _ γ =>
      apply Quotient.sound
      let Φraw := γ.exists_lift.choose; let Φ₁ := normalizeLift Φraw
      let u := hillPotentialOfCurve γ; let h := exists_smooth_hill_fundamental_lift u.2
      let Φu := h.choose
      obtain ⟨hsol_u0, hsol_u1, hu00, hud00, hu01, hud01, -⟩ := h.choose_spec
      let M : Matrix (Fin 2) (Fin 2) ℝ :=
        !![Φ₁ 0 0, deriv (fun s ↦ Φ₁ s 0) 0; Φ₁ 0 1, deriv (fun s ↦ Φ₁ s 1) 0]
      have hdetM : IsUnit M.det := by
        rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
        simpa [M, wronskianLift] using Φ₁.wronskian_ne_zero 0
      let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
        (Matrix.toLin'OfInv (Matrix.mul_nonsing_inv M hdetM) (Matrix.nonsing_inv_mul M hdetM)).symm
      have hcoord_eq : ∀ i : Fin 2, (fun t ↦ Φ₁ t i) =
          (fun t ↦ M i 0 * Φu t 0) + fun t ↦ M i 1 * Φu t 1 := fun i ↦ by
        refine hillOperator_eq_zero_unique u.2.continuous (Φ₁.contDiff_coord i)
          ((contDiff_const.mul (Φu.contDiff_coord 0)).add
            (contDiff_const.mul (Φu.contDiff_coord 1)))
          (hillOperator_normalizeLift_eq_zero Φraw i) (fun t ↦ ?_) ?_ ?_
        · rw [hillOperator_apply]
          have hc0 : ContDiffAt ℝ 2 (fun s ↦ M i 0 * Φu s 0) t :=
            (contDiff_const.mul (Φu.contDiff_coord 0)).contDiffAt.of_le (by simp)
          have hc1 : ContDiffAt ℝ 2 (fun s ↦ M i 1 * Φu s 1) t :=
            (contDiff_const.mul (Φu.contDiff_coord 1)).contDiffAt.of_le (by simp)
          rw [iteratedDeriv_add hc0 hc1, iteratedDeriv_const_mul_field,
            iteratedDeriv_const_mul_field]
          dsimp only [Pi.add_apply]; have hs0 := hsol_u0 t; have hs1 := hsol_u1 t
          rw [hillOperator_apply] at hs0 hs1
          linear_combination M i 0 * hs0 + M i 1 * hs1
        · dsimp only [Pi.add_apply]; rw [hu00, hu01]; fin_cases i <;> simp [M]
        · have hd := ((((Φu.contDiff_coord 0).differentiable (by simp) 0).hasDerivAt.const_mul
            (M i 0)).add (((Φu.contDiff_coord 1).differentiable (by simp) 0).hasDerivAt.const_mul
            (M i 1))).deriv
          rw [hd, hud00, hud01]; fin_cases i <;> simp [M]
      have hΦ1_eq_e : ∀ t, Φ₁ t = e (Φu t) := fun t ↦ by
        ext i; have hi := congrFun (hcoord_eq i) t; dsimp only [Pi.add_apply] at hi
        have he_apply : e (Φu t) i = M i 0 * Φu t 0 + M i 1 * Φu t 1 := by
          simp [e, Matrix.toLin'OfInv_symm_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two]
        exact hi.trans he_apply.symm
      refine ⟨e, fun t ↦ ?_⟩
      rw [γ.exists_lift.choose_spec t]
      have hmk_norm : Projectivization.mk ℝ (Φ₁ t) (Φ₁.ne_zero t) =
          Projectivization.mk ℝ (Φraw t) (Φraw.ne_zero t) := by
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨(wronskianLift Φraw t ^ 2) ^ (-(1 / 4 : ℝ)), rfl⟩
      rw [← hmk_norm]; dsimp only [curveOfLift]; rw [Projectivization.map_mk]
      congr 1; exact hΦ1_eq_e t

end ProjectiveGeometry
