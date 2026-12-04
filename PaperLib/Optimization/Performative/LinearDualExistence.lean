/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Performative.LinearDualSensitivity

import PaperLib.Optimization.Performative.Sensitivity
import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Linear-Constraint KKT Existence and Canonical Constrained Minimizers

Unconditional primal-dual existence, Slater feasibility, and selector-free parametric stability for
linearly constrained strongly convex optimization `min { f x | G x ≤ v }` on a real Hilbert space
`E`, where `G : E →L[ℝ] EuclideanSpace ℝ (Fin m)` satisfies `Performative.IsCoerciveRowRank G w`.

## Main declarations

- `Performative.strongConvexOn_linearLagrangian`,
  `Performative.existsUnique_isMinOn_linearLagrangian_of_lsc`,
  `Performative.existsUnique_isMinOn_linearLagrangian`, `Performative.lagrangianMin`,
  `Performative.lagrangianMin_def`, `Performative.isMinOn_lagrangianMin_of_lsc`,
  `Performative.isMinOn_lagrangianMin`, `Performative.eq_lagrangianMin_of_isMinOn`,
  `Performative.lagrangianMin_eq_of_isMinOn`,
  `Performative.grad_add_adjoint_eq_zero_of_isMinOn_linearLagrangian`: unconstrained strongly convex
  Lagrangian attainment and canonical minimizer `lagrangianMin`.
- `Performative.lagrangeDualFun_eq_linearLagrangian_lagrangianMin`,
  `Performative.norm_lagrangianMin_sub_lagrangianMin_le`,
  `Performative.norm_lagrangeDualGrad_lagrangianMin_sub_le`,
  `Performative.hasFDerivAt_lagrangeDualFun_lagrangianMin`,
  `Performative.continuous_lagrangeDualFun`,
  `Performative.strongConvexOn_neg_lagrangeDualFun_of_strongConvex`,
  `Performative.lagrangeDualFun_le_tangent_sub_sq_lagrangianMin`: selector-free Lagrange dual
  Danskin differentiability, smoothness, and strong concavity.
- `Performative.IsCoerciveRowRank.nontrivial`, `Performative.IsCoerciveRowRank.surjective`,
  `Performative.exists_strict_mem_linearIneqSet_of_isCoerciveRowRank`,
  `Performative.linearIneqSet_nonempty_of_isCoerciveRowRank`,
  `Performative.exists_isLinearKKTPair_of_strongConvexOn`,
  `Performative.existsUnique_isLinearKKTPair_of_strongConvexOn`,
  `Performative.existsUnique_dual_isLinearKKTPair_of_isMinOn`: surjectivity, strict Slater points,
  and unconditional KKT primal-dual existence and uniqueness without gradient Lipschitzness.
- `Performative.existsUnique_isMinOn_linearIneqSet_of_lsc`,
  `Performative.existsUnique_isMinOn_linearIneqSet`, `Performative.linearConstrainedMin`,
  `Performative.linearConstrainedMin_def`, `Performative.linearConstrainedMin_mem`,
  `Performative.isMinOn_linearConstrainedMin`, `Performative.eq_linearConstrainedMin_of_isMinOn`,
  `Performative.linearConstrainedMin_eq_of_isMinOn`,
  `Performative.existsUnique_isLinearKKTPair_linearConstrainedMin`,
  `Performative.norm_linearConstrainedMin_sub_le`,
  `Performative.continuous_linearConstrainedMin`,
  `Performative.opNorm_fderiv_linearConstrainedMin_le`: canonical linearly constrained minimizer
  and selector-free RHS sensitivity.
- `Performative.exists_empty_linearIneqSet_of_not_isCoerciveRowRank`,
  `Performative.exists_unboundedBelow_linearLagrangian_of_not_strongConvex`,
  `Performative.exists_nonunique_dual_of_not_isCoerciveRowRank`: sharpness and failure witnesses
  when coercivity or strong convexity is omitted.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Performative

/-! ### Unconstrained Lagrangian attainment and selector-free dual regularity -/

section LagrangianDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Adding the linear constraint pairing `x ↦ ⟪lam, G x - v⟫_ℝ` preserves `γ`-strong convexity
on `Set.univ`. -/
theorem strongConvexOn_linearLagrangian {f : E → ℝ} {γ : ℝ} (hf : StrongConvexOn univ γ f)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn univ γ (fun x ↦ linearLagrangian f G v x lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsc := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have haff : ⟪lam, G (a • x + b • y) - v⟫_ℝ =
      a * ⟪lam, G x - v⟫_ℝ + b * ⟪lam, G y - v⟫_ℝ := by
    rw [map_add, map_smul, map_smul]
    have hv : v = a • v + b • v := by rw [← add_smul, hab, one_smul]
    calc
      ⟪lam, a • G x + b • G y - v⟫_ℝ
          = ⟪lam, a • G x + b • G y - (a • v + b • v)⟫_ℝ := by conv_lhs => rw [hv]
      _ = ⟪lam, a • (G x - v) + b • (G y - v)⟫_ℝ := by congr 1; module
      _ = a * ⟪lam, G x - v⟫_ℝ + b * ⟪lam, G y - v⟫_ℝ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [linearLagrangian_def, smul_eq_mul] at hsc ⊢
  linarith

/-- Canonical global minimizer `Classical.epsilon` of `x ↦ linearLagrangian f G v x lam`. -/
@[expose]
noncomputable def lagrangianMin (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v lam : EuclideanSpace ℝ (Fin m)) : E :=
  Classical.epsilon (fun x ↦ IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x)

theorem lagrangianMin_def (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v lam : EuclideanSpace ℝ (Fin m)) :
    lagrangianMin f G v lam =
      Classical.epsilon (fun x ↦ IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x) := rfl

/-- Any minimizer `x` of a strongly convex `linearLagrangian` equals `lagrangianMin f G v lam`. -/
theorem eq_lagrangianMin_of_isMinOn {f : E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v lam : EuclideanSpace ℝ (Fin m)} {x : E}
    (hmin : IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x) :
    x = lagrangianMin f G v lam :=
  eq_of_isMinOn_of_strongConvexOn hγ (strongConvexOn_linearLagrangian hf G v lam)
    (mem_univ x) (mem_univ _) hmin (Classical.epsilon_spec ⟨x, hmin⟩)

/-- Symmetric form of `eq_lagrangianMin_of_isMinOn`. -/
theorem lagrangianMin_eq_of_isMinOn {f : E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v lam : EuclideanSpace ℝ (Fin m)} {x : E}
    (hmin : IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x) :
    lagrangianMin f G v lam = x :=
  (eq_lagrangianMin_of_isMinOn hγ hf hmin).symm

end LagrangianDefs

section LagrangianExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- If `xHat` minimizes `x ↦ linearLagrangian f G v x lam` on `Set.univ` and `f` has Fréchet
gradient `g xHat` at `xHat`, then `g xHat + G.adjoint lam = 0`. -/
theorem grad_add_adjoint_eq_zero_of_isMinOn_linearLagrangian {f : E → ℝ} {g : E → E}
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {v lam : EuclideanSpace ℝ (Fin m)} {xHat : E}
    (hfg : HasFDerivAt f (innerSL ℝ (g xHat)) xHat)
    (hmin : IsMinOn (fun x ↦ linearLagrangian f G v x lam) univ xHat) :
    g xHat + G.adjoint lam = 0 := by
  have hL_deriv : HasFDerivAt (fun x ↦ linearLagrangian f G v x lam)
      (innerSL ℝ (g xHat + G.adjoint lam)) xHat := by
    have hlin : HasFDerivAt (fun x ↦ ⟪lam, G x - v⟫_ℝ) (innerSL ℝ (G.adjoint lam)) xHat := by
      have heq : (fun x ↦ ⟪lam, G x - v⟫_ℝ) =
          fun x ↦ innerSL ℝ (G.adjoint lam) x + (-⟪lam, v⟫_ℝ) := by
        ext x
        rw [inner_sub_right, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
          sub_eq_add_neg]
      rw [heq]
      exact (innerSL ℝ (G.adjoint lam)).hasFDerivAt.add_const (-⟪lam, v⟫_ℝ)
    have hadd := hfg.add hlin
    have hclm : innerSL ℝ (g xHat) + innerSL ℝ (G.adjoint lam) =
        innerSL ℝ (g xHat + G.adjoint lam) := by
      ext w
      simp
    rwa [hclm] at hadd
  have hzero : innerSL ℝ (g xHat + G.adjoint lam) = 0 :=
    hL_deriv.fderiv ▸ IsLocalMin.fderiv_eq_zero (hmin.isLocalMin univ_mem)
  have hself : ⟪g xHat + G.adjoint lam, g xHat + G.adjoint lam⟫_ℝ = 0 := by
    have h0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L (g xHat + G.adjoint lam)) hzero
    simpa only [innerSL_apply_apply, zero_apply] using h0
  exact inner_self_eq_zero.mp hself

/-- **Unconstrained Lagrangian existence and uniqueness (lower-semicontinuous version)**: if `E` is
a complete inner product space, `f` is `γ`-strongly convex on `Set.univ` (`0 < γ`), and `f` is
lower semicontinuous, then `x ↦ linearLagrangian f G v x lam` admits a unique global minimizer. -/
theorem existsUnique_isMinOn_linearLagrangian_of_lsc {f : E → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f) (hlsc : LowerSemicontinuous f)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    ∃! x : E, IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x := by
  have hlsc_lag : LowerSemicontinuousOn (fun z ↦ linearLagrangian f G v z lam) univ := by
    have hcont : Continuous (fun z : E ↦ ⟪lam, G z - v⟫_ℝ) := by fun_prop
    simpa only [linearLagrangian_def] using
      (hlsc.lowerSemicontinuousOn univ).add hcont.continuousOn.lowerSemicontinuousOn
  obtain ⟨x, ⟨_, hmin⟩, huniq⟩ :=
    PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
      isClosed_univ univ_nonempty hγ (strongConvexOn_linearLagrangian hf G v lam) hlsc_lag
  exact ⟨x, hmin, fun y hy ↦ huniq y ⟨mem_univ y, hy⟩⟩

/-- **Unconstrained Lagrangian existence and uniqueness (differentiable version)**: under strong
convexity and everywhere Fréchet differentiability of `f`, `x ↦ linearLagrangian f G v x lam`
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_linearLagrangian {f : E → ℝ} {g : E → E} {γ : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    ∃! x : E, IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x :=
  existsUnique_isMinOn_linearLagrangian_of_lsc hγ hf
    (continuous_iff_continuousAt.mpr fun x ↦ (hfg x).continuousAt).lowerSemicontinuous G v lam

/-- `lagrangianMin f G v lam` globally minimizes `linearLagrangian f G v · lam` under lower
semicontinuity and strong convexity. -/
theorem isMinOn_lagrangianMin_of_lsc {f : E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hlsc : LowerSemicontinuous f)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ (lagrangianMin f G v lam) :=
  Classical.epsilon_spec (existsUnique_isMinOn_linearLagrangian_of_lsc hγ hf hlsc G v lam).exists

/-- `lagrangianMin f G v lam` globally minimizes `linearLagrangian f G v · lam` under Fréchet
differentiability and strong convexity. -/
theorem isMinOn_lagrangianMin {f : E → ℝ} {g : E → E} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ (lagrangianMin f G v lam) :=
  Classical.epsilon_spec (existsUnique_isMinOn_linearLagrangian hγ hf hfg G v lam).exists

/-- Evaluation of `lagrangeDualFun f G v lam` at the canonical minimizer `lagrangianMin`. -/
theorem lagrangeDualFun_eq_linearLagrangian_lagrangianMin {f : E → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f) (hlsc : LowerSemicontinuous f)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    lagrangeDualFun f G v lam = linearLagrangian f G v (lagrangianMin f G v lam) lam :=
  (lagrangeDualFun_eq_neg_fenchelConjugate
    (isMinOn_lagrangianMin_of_lsc hγ hf hlsc G v lam)).1

/-- Selector-free primal response Lipschitz continuity for `lagrangianMin`. -/
theorem norm_lagrangianMin_sub_lagrangianMin_le {f : E → ℝ} {g : E → E}
    {γ : ℝ} (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    ‖lagrangianMin f G v lam₁ - lagrangianMin f G v lam₂‖ ≤ (‖G‖ / γ) * ‖lam₁ - lam₂‖ :=
  norm_lagrangianMin_sub_le hγ hf hfg
    (isMinOn_lagrangianMin hγ hf hfg G v lam₁) (isMinOn_lagrangianMin hγ hf hfg G v lam₂)

/-- Selector-free `L_d`-Lipschitz smoothness of the canonical dual gradient map
`lam ↦ lagrangeDualGrad G v (lagrangianMin f G v lam)`. -/
theorem norm_lagrangeDualGrad_lagrangianMin_sub_le {f : E → ℝ} {g : E → E}
    {γ : ℝ} (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    ‖lagrangeDualGrad G v (lagrangianMin f G v lam₁) -
        lagrangeDualGrad G v (lagrangianMin f G v lam₂)‖ ≤
      (‖G‖ ^ 2 / γ) * ‖lam₁ - lam₂‖ :=
  norm_lagrangeDualGrad_sub_le hγ hf hfg
    (fun lam ↦ isMinOn_lagrangianMin hγ hf hfg G v lam) lam₁ lam₂

/-- Selector-free Danskin theorem: `lagrangeDualFun f G v` is Fréchet differentiable at `lam`
with gradient `lagrangeDualGrad G v (lagrangianMin f G v lam)`. -/
theorem hasFDerivAt_lagrangeDualFun_lagrangianMin {f : E → ℝ} {g : E → E}
    {γ : ℝ} (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v lam : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (lagrangeDualFun f G v)
      (innerSL ℝ (lagrangeDualGrad G v (lagrangianMin f G v lam))) lam :=
  hasFDerivAt_lagrangeDualFun hγ hf hfg
    (fun mu ↦ isMinOn_lagrangianMin hγ hf hfg G v mu) lam

/-- Under strong convexity and everywhere Fréchet differentiability of `f`, `lagrangeDualFun f G v`
is everywhere continuous. -/
theorem continuous_lagrangeDualFun {f : E → ℝ} {g : E → E} {γ : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (G : E →L[ℝ] EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    Continuous (lagrangeDualFun f G v) :=
  continuous_iff_continuousAt.mpr fun lam ↦
    (hasFDerivAt_lagrangeDualFun_lagrangianMin hγ hf hfg G v lam).continuousAt

/-- Selector-free strong concavity of `lagrangeDualFun f G v`. -/
theorem strongConvexOn_neg_lagrangeDualFun_of_strongConvex {f : E → ℝ}
    {g : E → E} {γ β w : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    StrongConvexOn univ (w ^ 2 / β) (fun lam ↦ -lagrangeDualFun f G v lam) :=
  strongConvexOn_neg_lagrangeDualFun hγ hβ hf hfg hglip hG
    (fun mu ↦ isMinOn_lagrangianMin hγ hf hfg G v mu)

/-- Selector-free quadratic tangent upper bound for the strongly concave Lagrange dual. -/
theorem lagrangeDualFun_le_tangent_sub_sq_lagrangianMin {f : E → ℝ}
    {g : E → E} {γ β w : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) :
    lagrangeDualFun f G v lam₁ ≤
      lagrangeDualFun f G v lam₂ +
        ⟪lagrangeDualGrad G v (lagrangianMin f G v lam₂), lam₁ - lam₂⟫_ℝ -
        (w ^ 2 / β) / 2 * ‖lam₁ - lam₂‖ ^ 2 :=
  lagrangeDualFun_le_tangent_sub_sq hγ hβ hf hfg hglip hG
    (fun mu ↦ isMinOn_lagrangianMin hγ hf hfg G v mu) lam₁ lam₂

end LagrangianExistence

/-! ### Coercive row rank surjectivity, Slater feasibility, and unconditional KKT existence -/

section KKTExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- When `0 < m` and `G` has `w`-coercive row rank, the ambient Hilbert space `E` is nontrivial. -/
theorem IsCoerciveRowRank.nontrivial {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) (hm : 0 < m) : Nontrivial E := by
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hle : w ≤ ‖G.adjoint e‖ := by simpa [he] using hG.norm_le e
  have hne : G.adjoint e ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hle
    linarith [hG.pos]
  exact ⟨⟨G.adjoint e, 0, hne⟩⟩

/-- **Surjectivity from coercive row rank**: any `G : E →L[ℝ] EuclideanSpace ℝ (Fin m)` with
`IsCoerciveRowRank G w` is surjective (via injectivity of the finite-dimensional Gram operator
`G ∘ G.adjoint`). -/
theorem IsCoerciveRowRank.surjective {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ}
    (hG : IsCoerciveRowRank G w) : Function.Surjective G := by
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (G.comp G.adjoint).toLinearMap
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro lam hlam
    have hG0 : G (G.adjoint lam) = 0 := hlam
    have hinner : ⟪G.adjoint lam, G.adjoint lam⟫_ℝ = 0 := by
      calc
        ⟪G.adjoint lam, G.adjoint lam⟫_ℝ = ⟪lam, G (G.adjoint lam)⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left G (G.adjoint lam) lam)
        _ = ⟪lam, (0 : EuclideanSpace ℝ (Fin m))⟫_ℝ := by rw [hG0]
        _ = 0 := inner_zero_right lam
    exact hG.adjoint_injective (by rw [inner_self_eq_zero.mp hinner, map_zero])
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  intro v
  obtain ⟨lam, hlam⟩ := hT_surj v
  exact ⟨G.adjoint lam, hlam⟩

/-- Strict Slater feasibility under `IsCoerciveRowRank`: for every `v`, there exists `x` such that
`G x i = v i - 1` (hence `G x i < v i`) for all `i : Fin m`. -/
theorem exists_strict_mem_linearIneqSet_of_isCoerciveRowRank
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} {w : ℝ} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃ x : E, ∀ i : Fin m, G x i = v i - 1 := by
  let target : EuclideanSpace ℝ (Fin m) := v - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  obtain ⟨x, hx⟩ := hG.surjective target
  refine ⟨x, fun i ↦ ?_⟩
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z i) hx
  simpa [target] using hi

/-- Every linear inequality feasible set under `IsCoerciveRowRank` is nonempty. -/
theorem linearIneqSet_nonempty_of_isCoerciveRowRank {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {w : ℝ} (hG : IsCoerciveRowRank G w) (v : EuclideanSpace ℝ (Fin m)) :
    (linearIneqSet G v).Nonempty := by
  obtain ⟨x, hx⟩ := exists_strict_mem_linearIneqSet_of_isCoerciveRowRank hG v
  exact ⟨x, fun i ↦ by linarith [hx i]⟩

/-- **Unconditional linear KKT existence**: on a complete real inner product space `E`, if `f` is
`γ`-strongly convex on `Set.univ` (`0 < γ`) with everywhere Fréchet gradient `g` and `G` has
`w`-coercive row rank, then for every `v : EuclideanSpace ℝ (Fin m)` there exists a linear KKT pair
`(xHat, lamStar)` for `(G, v, g)`. No gradient Lipschitzness assumption is needed. -/
theorem exists_isLinearKKTPair_of_strongConvexOn {f : E → ℝ} {g : E → E} {γ w : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃ (x : E) (lam : EuclideanSpace ℝ (Fin m)), IsLinearKKTPair G v g x lam := by
  obtain ⟨x_s, hx_s_eq⟩ := exists_strict_mem_linearIneqSet_of_isCoerciveRowRank hG v
  let d : EuclideanSpace ℝ (Fin m) → ℝ := lagrangeDualFun f G v
  have hd_cont : Continuous d := continuous_lagrangeDualFun hγ hf hfg G v
  let C : Set (EuclideanSpace ℝ (Fin m)) := nonnegOrthant m ∩ {lam | d 0 ≤ d lam}
  have hC_closed : IsClosed C :=
    (isClosed_nonnegOrthant m).inter (isClosed_le continuous_const hd_cont)
  have hC_ne : C.Nonempty := ⟨0, zero_mem_nonnegOrthant m, show d 0 ≤ d 0 from le_rfl⟩
  let R : ℝ := max (f x_s - d 0) 0
  have hR : 0 ≤ R := le_max_right _ 0
  have hC_bdd : ∀ lam ∈ C, ‖lam‖ ≤ R := by
    intro lam ⟨hlam_nn, hlam_d⟩
    have hd0 : d 0 ≤ d lam := hlam_d
    have hmin_lam := isMinOn_lagrangianMin hγ hf hfg G v lam
    have hbdd_lam : BddBelow (Set.range fun x ↦ linearLagrangian f G v x lam) :=
      ⟨linearLagrangian f G v (lagrangianMin f G v lam) lam,
        fun _ ⟨x, hx⟩ ↦ hx ▸ hmin_lam (mem_univ x)⟩
    have hd_le : d lam ≤ f x_s + ⟪lam, G x_s - v⟫_ℝ := csInf_le hbdd_lam ⟨x_s, rfl⟩
    have hinner_s : ⟪lam, G x_s - v⟫_ℝ = -∑ i : Fin m, lam i := by
      rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hx_s_eq i]
      ring
    have hsum_le : ∑ i : Fin m, lam i ≤ R := by
      have h1 : ∑ i : Fin m, lam i ≤ f x_s - d 0 := by linarith
      exact h1.trans (le_max_left _ 0)
    have hsq_le : ‖lam‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin m, ‖lam i‖ ^ 2 = ∑ i : Fin m, (lam i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin m, lam i * (∑ j : Fin m, lam j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (hlam_nn i)
        _ = (∑ i : Fin m, lam i) ^ 2 := by rw [← Finset.sum_mul, sq]
        _ ≤ R ^ 2 := by
          have hsum_nn : 0 ≤ ∑ i : Fin m, lam i := Finset.sum_nonneg fun i _ ↦ hlam_nn i
          nlinarith
    exact (sq_le_sq₀ (norm_nonneg lam) hR).mp hsq_le
  have hC_compact : IsCompact C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset hC_closed
      fun lam hlam ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC_bdd lam hlam
  obtain ⟨lamStar, hlamStar_C, hmax_C⟩ := hC_compact.exists_isMaxOn hC_ne hd_cont.continuousOn
  have hlamStar_nn : lamStar ∈ nonnegOrthant m := hlamStar_C.1
  have hmax_orth : IsMaxOn d (nonnegOrthant m) lamStar := by
    intro mu hmu
    by_cases h0 : d 0 ≤ d mu
    · exact hmax_C ⟨hmu, h0⟩
    · exact (not_le.mp h0).le.trans hlamStar_C.2
  let xHat : E := lagrangianMin f G v lamStar
  have hxHat_min : IsMinOn (fun z ↦ linearLagrangian f G v z lamStar) univ xHat :=
    isMinOn_lagrangianMin hγ hf hfg G v lamStar
  have hopt_neg : IsFirstOrderOptimalOn (nonnegOrthant m)
      (fun lam ↦ -lagrangeDualGrad G v (lagrangianMin f G v lam)) lamStar :=
    isFirstOrderOptimalOn_of_isMinOn (convex_nonnegOrthant m) hlamStar_nn hmax_orth.neg
      ((hasFDerivAt_lagrangeDualFun_lagrangianMin hγ hf hfg G v lamStar).neg.congr_fderiv
        (by ext w; simp))
  have hineq : ∀ mu ∈ nonnegOrthant m, ⟪G xHat - v, mu - lamStar⟫_ℝ ≤ 0 := fun mu hmu ↦ by
    have h0 := hopt_neg.2 mu hmu
    rw [inner_neg_left, neg_nonneg] at h0
    simpa only [xHat, lagrangeDualGrad_def] using h0
  have hfeas : ∀ i : Fin m, G xHat i ≤ v i := fun i ↦ by
    let mu : EuclideanSpace ℝ (Fin m) := lamStar + EuclideanSpace.single i 1
    have hmu_nn : mu ∈ nonnegOrthant m := fun j ↦ by
      have hsingle : (0 : ℝ) ≤ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m)) j := by
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      exact add_nonneg (hlamStar_nn j) hsingle
    have htest := hineq mu hmu_nn
    have hsub : mu - lamStar = EuclideanSpace.single i 1 := by simp [mu]
    rw [hsub, EuclideanSpace.inner_single_right] at htest
    simp only [one_mul, starRingEnd_apply, star_trivial, PiLp.sub_apply] at htest
    linarith
  have hcomp_inner : 0 ≤ ⟪lamStar, G xHat - v⟫_ℝ := by
    have h0 := hineq 0 (zero_mem_nonnegOrthant m)
    rwa [zero_sub, inner_neg_right, real_inner_comm, neg_nonpos] at h0
  have hcomp : ∀ i : Fin m, lamStar i * (G xHat i - v i) = 0 := by
    have hterm_nonpos : ∀ i : Fin m, lamStar i * (G xHat i - v i) ≤ 0 := fun i ↦
      mul_nonpos_of_nonneg_of_nonpos (hlamStar_nn i) (sub_nonpos.mpr (hfeas i))
    have hsum_eq : ∑ i : Fin m, lamStar i * (G xHat i - v i) = 0 := by
      have hle0 : ∑ i : Fin m, lamStar i * (G xHat i - v i) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hterm_nonpos i
      have hge0 : 0 ≤ ∑ i : Fin m, lamStar i * (G xHat i - v i) := by
        simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hcomp_inner
      exact le_antisymm hle0 hge0
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hterm_nonpos j).mp hsum_eq i
      (Finset.mem_univ i)
  have hstat : g xHat + G.adjoint lamStar = 0 :=
    grad_add_adjoint_eq_zero_of_isMinOn_linearLagrangian (hfg xHat) hxHat_min
  exact ⟨xHat, lamStar, hfeas, hlamStar_nn, hcomp, hstat⟩

/-- **Unconditional linear KKT existence and uniqueness**: `(G, v, g)` admits a unique linear KKT
pair `(x, lam)` whenever `f` is `γ`-strongly convex on `Set.univ` (`0 < γ`) with Fréchet
gradient `g` and `G` has `w`-coercive row rank. -/
theorem existsUnique_isLinearKKTPair_of_strongConvexOn {f : E → ℝ} {g : E → E} {γ w : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃! p : E × EuclideanSpace ℝ (Fin m), IsLinearKKTPair G v g p.1 p.2 := by
  obtain ⟨x, lam, hkkt⟩ := exists_isLinearKKTPair_of_strongConvexOn hγ hf hfg hG v
  have hconv : ConvexOn ℝ univ f := hf.convexOn (fun r ↦ by positivity)
  have hf_sub : StrongConvexOn (linearIneqSet G v) γ f :=
    ⟨convex_linearIneqSet G v, fun a _ b _ s t hs ht hst ↦ hf.2 (mem_univ a) (mem_univ b) hs ht hst⟩
  refine ⟨(x, lam), hkkt, fun ⟨x', lam'⟩ hkkt' ↦ ?_⟩
  have hmin : IsMinOn f (linearIneqSet G v) x := hkkt.isMinOn hconv (hfg x)
  have hmin' : IsMinOn f (linearIneqSet G v) x' := hkkt'.isMinOn hconv (hfg x')
  have hx_eq : x' = x := eq_of_isMinOn_of_strongConvexOn hγ hf_sub hkkt'.1 hkkt.1 hmin' hmin
  subst hx_eq
  have hlam_eq : lam' = lam := hkkt'.unique_dual hG hkkt
  rw [hlam_eq]

/-- Given a constrained minimizer `x ∈ linearIneqSet G v` of a strongly convex differentiable `f`,
under `IsCoerciveRowRank G w` there exists a unique KKT multiplier `lam` such that
`IsLinearKKTPair G v g x lam`. -/
theorem existsUnique_dual_isLinearKKTPair_of_isMinOn {f : E → ℝ} {g : E → E} {γ w : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v : EuclideanSpace ℝ (Fin m)} {x : E} (hx : x ∈ linearIneqSet G v)
    (hmin : IsMinOn f (linearIneqSet G v) x) :
    ∃! lam : EuclideanSpace ℝ (Fin m), IsLinearKKTPair G v g x lam := by
  obtain ⟨xHat, lamHat, hkkt⟩ := exists_isLinearKKTPair_of_strongConvexOn hγ hf hfg hG v
  have hconv : ConvexOn ℝ univ f := hf.convexOn (fun r ↦ by positivity)
  have hf_sub : StrongConvexOn (linearIneqSet G v) γ f :=
    ⟨convex_linearIneqSet G v, fun a _ b _ s t hs ht hst ↦ hf.2 (mem_univ a) (mem_univ b) hs ht hst⟩
  have hx_eq : x = xHat :=
    eq_of_isMinOn_of_strongConvexOn hγ hf_sub hx hkkt.1 hmin (hkkt.isMinOn hconv (hfg xHat))
  rw [hx_eq]
  exact ⟨lamHat, hkkt, fun mu hmu ↦ hmu.unique_dual hG hkkt⟩

end KKTExistence

/-! ### Canonical constrained minimizers and selector-free RHS sensitivity -/

section LinearConstrainedMinDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- Canonical constrained minimizer `arg min { f x | G x ≤ v }`. -/
@[expose]
noncomputable def linearConstrainedMin (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : E :=
  Classical.epsilon (fun x ↦ x ∈ linearIneqSet G v ∧ IsMinOn f (linearIneqSet G v) x)

theorem linearConstrainedMin_def (f : E → ℝ) (G : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) :
    linearConstrainedMin f G v =
      Classical.epsilon (fun x ↦ x ∈ linearIneqSet G v ∧ IsMinOn f (linearIneqSet G v) x) :=
  rfl

/-- Any feasible minimizer `x` of a strongly convex function on `linearIneqSet G v` coincides with
`linearConstrainedMin f G v`. -/
theorem eq_linearConstrainedMin_of_isMinOn {f : E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {x : E} (hx : x ∈ linearIneqSet G v)
    (hmin : IsMinOn f (linearIneqSet G v) x) :
    x = linearConstrainedMin f G v := by
  have hspec := Classical.epsilon_spec (p := fun z ↦ z ∈ linearIneqSet G v ∧
    IsMinOn f (linearIneqSet G v) z) ⟨x, hx, hmin⟩
  have hf_sub : StrongConvexOn (linearIneqSet G v) γ f :=
    ⟨convex_linearIneqSet G v, fun a _ b _ s t hs ht hst ↦ hf.2 (mem_univ a) (mem_univ b) hs ht hst⟩
  exact eq_of_isMinOn_of_strongConvexOn hγ hf_sub hx hspec.1 hmin hspec.2

/-- Symmetric form of `eq_linearConstrainedMin_of_isMinOn`. -/
theorem linearConstrainedMin_eq_of_isMinOn {f : E → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin m)} {x : E} (hx : x ∈ linearIneqSet G v)
    (hmin : IsMinOn f (linearIneqSet G v) x) :
    linearConstrainedMin f G v = x :=
  (eq_linearConstrainedMin_of_isMinOn hγ hf hx hmin).symm

end LinearConstrainedMinDefs

section LinearConstrainedMin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ}

/-- **Existence and uniqueness of constrained minimizers on `linearIneqSet G v` (lower
semicontinuous version)**. -/
theorem existsUnique_isMinOn_linearIneqSet_of_lsc {f : E → ℝ} {γ w : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hlsc : LowerSemicontinuous f)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃! x : E, x ∈ linearIneqSet G v ∧ IsMinOn f (linearIneqSet G v) x := by
  have hf_sub : StrongConvexOn (linearIneqSet G v) γ f :=
    ⟨convex_linearIneqSet G v, fun a _ b _ s t hs ht hst ↦ hf.2 (mem_univ a) (mem_univ b) hs ht hst⟩
  exact PaperLib.Optimization.existsUnique_isMinOn_of_strongConvexOn_closed
    (isClosed_linearIneqSet G v)
    (linearIneqSet_nonempty_of_isCoerciveRowRank hG v) hγ hf_sub (hlsc.lowerSemicontinuousOn _)

/-- **Existence and uniqueness of constrained minimizers on `linearIneqSet G v` (differentiable
version)**. -/
theorem existsUnique_isMinOn_linearIneqSet {f : E → ℝ} {g : E → E} {γ w : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃! x : E, x ∈ linearIneqSet G v ∧ IsMinOn f (linearIneqSet G v) x :=
  existsUnique_isMinOn_linearIneqSet_of_lsc hγ hf
    (continuous_iff_continuousAt.mpr fun x ↦ (hfg x).continuousAt).lowerSemicontinuous hG v

/-- `linearConstrainedMin f G v` lies in `linearIneqSet G v` under strong convexity, Fréchet
differentiability, and `IsCoerciveRowRank`. -/
theorem linearConstrainedMin_mem {f : E → ℝ} {g : E → E} {γ w : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    linearConstrainedMin f G v ∈ linearIneqSet G v :=
  (Classical.epsilon_spec (existsUnique_isMinOn_linearIneqSet hγ hf hfg hG v).exists).1

/-- `linearConstrainedMin f G v` minimizes `f` on `linearIneqSet G v`. -/
theorem isMinOn_linearConstrainedMin {f : E → ℝ} {g : E → E} {γ w : ℝ} (hγ : 0 < γ)
    (hf : StrongConvexOn univ γ f) (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    IsMinOn f (linearIneqSet G v) (linearConstrainedMin f G v) :=
  (Classical.epsilon_spec (existsUnique_isMinOn_linearIneqSet hγ hf hfg hG v).exists).2

/-- `linearConstrainedMin f G v` admits a unique KKT multiplier `lam`. -/
theorem existsUnique_isLinearKKTPair_linearConstrainedMin {f : E → ℝ} {g : E → E} {γ w : ℝ}
    (hγ : 0 < γ) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∃! lam : EuclideanSpace ℝ (Fin m),
      IsLinearKKTPair G v g (linearConstrainedMin f G v) lam :=
  existsUnique_dual_isLinearKKTPair_of_isMinOn hγ hf hfg hG
    (linearConstrainedMin_mem hγ hf hfg hG v) (isMinOn_linearConstrainedMin hγ hf hfg hG v)

/-- **Selector-free quantitative RHS primal sensitivity**:
`‖linearConstrainedMin f G v₁ - linearConstrainedMin f G v₂‖ ≤`
`(Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖`. -/
theorem norm_linearConstrainedMin_sub_le {f : E → ℝ} {g : E → E} {γ β w : ℝ} (hγ : 0 < γ)
    (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    ‖linearConstrainedMin f G v₁ - linearConstrainedMin f G v₂‖ ≤
      (Real.sqrt (β / γ) / w) * ‖v₁ - v₂‖ := by
  obtain ⟨lam₁, hkkt₁, _⟩ := existsUnique_isLinearKKTPair_linearConstrainedMin hγ hf hfg hG v₁
  obtain ⟨lam₂, hkkt₂, _⟩ := existsUnique_isLinearKKTPair_linearConstrainedMin hγ hf hfg hG v₂
  exact norm_primal_sub_le_of_isLinearKKTPair_rhs hγ hβ hf hfg hglip hG hkkt₁ hkkt₂

/-- **Selector-free continuity of the constrained RHS optimum map**:
`v ↦ linearConstrainedMin f G v` is globally Lipschitz and hence continuous. -/
theorem continuous_linearConstrainedMin {f : E → ℝ} {g : E → E} {γ β w : ℝ} (hγ : 0 < γ)
    (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w) :
    Continuous (linearConstrainedMin f G) := by
  let L : ℝ≥0 := ⟨Real.sqrt (β / γ) / w, by positivity [hG.pos]⟩
  have hLip : LipschitzWith L (linearConstrainedMin f G) :=
    LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_linearConstrainedMin_sub_le hγ hβ hf hfg hglip hG v₁ v₂
  exact hLip.continuous

/-- **Selector-free operator-norm bound on `fderiv` of `linearConstrainedMin f G`**: wherever
`linearConstrainedMin f G` is Fréchet differentiable with derivative `D`,
`‖D‖ ≤ Real.sqrt (β / γ) / w`. -/
theorem opNorm_fderiv_linearConstrainedMin_le {f : E → ℝ} {g : E → E} {γ β w : ℝ} (hγ : 0 < γ)
    (hβ : 0 < β) (hf : StrongConvexOn univ γ f)
    (hfg : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hglip : ∀ x y : E, ‖g x - g y‖ ≤ β * ‖x - y‖)
    {G : E →L[ℝ] EuclideanSpace ℝ (Fin m)} (hG : IsCoerciveRowRank G w)
    {v : EuclideanSpace ℝ (Fin m)} {D : EuclideanSpace ℝ (Fin m) →L[ℝ] E}
    (hD : HasFDerivAt (linearConstrainedMin f G) D v) :
    ‖D‖ ≤ Real.sqrt (β / γ) / w :=
  opNorm_fderiv_le_of_lipschitz (by positivity [hG.pos])
    (norm_linearConstrainedMin_sub_le hγ hβ hf hfg hglip hG) hD

end LinearConstrainedMin

/-! ### Sharpness and failure witnesses when hypotheses are dropped -/

section Counterexamples

/-- **Failure of feasible-set nonemptiness without `IsCoerciveRowRank`**: on `ℝ¹`, the zero
operator `G = 0` fails `IsCoerciveRowRank G w` for all `w` and produces an empty feasible set
`linearIneqSet 0 v = ∅` at `v = -1`. -/
theorem exists_empty_linearIneqSet_of_not_isCoerciveRowRank :
    ∃ (G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (v : EuclideanSpace ℝ (Fin 1)),
      (∀ w : ℝ, ¬ IsCoerciveRowRank G w) ∧ linearIneqSet G v = ∅ := by
  let G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  refine ⟨G, v, fun w hw ↦ ?_, ?_⟩
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hle := hw.norm_le e
    rw [he, mul_one] at hle
    simp only [G, map_zero, zero_apply, norm_zero] at hle
    linarith [hw.pos]
  · ext x
    simp only [mem_linearIneqSet_iff, mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, ?_⟩
    simp [G, v]

/-- **Failure of Lagrangian attainment without strong convexity (`0 < γ`)**: for the linear-convex
function `f = 0` (only `0`-strongly convex), `G = id`, `v = 0`, and `lam = 1`, the Lagrangian
`x ↦ linearLagrangian f G v x lam` is unbounded below and has no global minimizer. -/
theorem exists_unboundedBelow_linearLagrangian_of_not_strongConvex :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (v lam : EuclideanSpace ℝ (Fin 1)),
      StrongConvexOn univ 0 f ∧
        ¬ BddBelow (Set.range fun x ↦ linearLagrangian f G v x lam) ∧
        ∀ x, ¬ IsMinOn (fun z ↦ linearLagrangian f G v z lam) univ x := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearMap.id ℝ _
  let v : EuclideanSpace ℝ (Fin 1) := 0
  let lam : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hsc : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr (convexOn_const 0 convex_univ)
  have hL : ∀ x : EuclideanSpace ℝ (Fin 1), linearLagrangian f G v x lam = x 0 := fun x ↦ by
    simp only [linearLagrangian_def, f, G, v, lam, ContinuousLinearMap.id_apply, sub_zero, zero_add]
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  refine ⟨f, G, v, lam, hsc, ?_, ?_⟩
  · intro ⟨m, hm⟩
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ m - 1)
    have hx : m ≤ linearLagrangian f G v x lam := hm ⟨x, rfl⟩
    rw [hL x] at hx
    have hx0 : x 0 = m - 1 := rfl
    linarith
  · intro x hmin
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ x 0 - 1)
    have hxy : linearLagrangian f G v x lam ≤ linearLagrangian f G v y lam := hmin (mem_univ y)
    rw [hL x, hL y] at hxy
    have hy0 : y 0 = x 0 - 1 := rfl
    linarith

/-- **Non-uniqueness of KKT dual multipliers without `IsCoerciveRowRank`**: on `ℝ¹` with
`f x = (1 / 2) * ‖x‖²` (`1`-strongly convex) and redundant rows `G x = (x 0, x 0)` (`m = 2`), both
`(1, 0)` and `(0, 1)` are linear KKT multipliers at `x = (-1)` and `v = (-1, -1)`. -/
theorem exists_nonunique_dual_of_not_isCoerciveRowRank :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 1))
      (lam₁ lam₂ : EuclideanSpace ℝ (Fin 2)),
      StrongConvexOn univ 1 f ∧ (∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
        (∀ w : ℝ, ¬ IsCoerciveRowRank G w) ∧
        IsLinearKKTPair G v g x lam₁ ∧ IsLinearKKTPair G v g x lam₂ ∧ lam₁ ≠ lam₂ := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let G : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) := matrixToEuclideanCLM A
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let lam₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let lam₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hG_apply : ∀ z : EuclideanSpace ℝ (Fin 1), ∀ i : Fin 2, G z i = z 0 := fun z i ↦ by
    simp [G, matrixToEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, A]
  have hf_deriv : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ hasFDerivAt_half_norm_sq z
  have hf_sc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hf_deriv z).hasFDerivWithinAt)]
    intro z₁ _ z₂ _
    simp only [sub_apply, innerSL_apply_apply, g, id_eq, one_mul]
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hG_not : ∀ w : ℝ, ¬ IsCoerciveRowRank G w := fun w hw ↦ by
    let lam : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hlam_norm : ‖lam‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num [lam]
    have hG_adj : G.adjoint lam = 0 := by
      have h0 : ⟪G.adjoint lam, G.adjoint lam⟫_ℝ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_left G (G.adjoint lam) lam,
          PiLp.inner_apply, Fin.sum_univ_two]
        simp [hG_apply, lam, RCLike.inner_apply]
      exact inner_self_eq_zero.mp h0
    have hle := hw.norm_le lam
    rw [hG_adj, norm_zero] at hle
    have hlam_pos : 0 < ‖lam‖ := by
      by_contra hlt
      have h0 : ‖lam‖ = 0 := le_antisymm (not_lt.mp hlt) (norm_nonneg _)
      rw [h0] at hlam_norm
      norm_num at hlam_norm
    have := mul_pos hw.pos hlam_pos
    linarith
  have hadj₁ : G.adjoint lam₁ = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    ext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hinner : ⟪G.adjoint lam₁, EuclideanSpace.single 0 1⟫_ℝ = 1 := by
      rw [ContinuousLinearMap.adjoint_inner_left G (EuclideanSpace.single 0 1) lam₁,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [hG_apply, lam₁, RCLike.inner_apply]
    simpa [EuclideanSpace.inner_single_right] using hinner
  have hadj₂ : G.adjoint lam₂ = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
    ext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hinner : ⟪G.adjoint lam₂, EuclideanSpace.single 0 1⟫_ℝ = 1 := by
      rw [ContinuousLinearMap.adjoint_inner_left G (EuclideanSpace.single 0 1) lam₂,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [hG_apply, lam₂, RCLike.inner_apply]
    simpa [EuclideanSpace.inner_single_right] using hinner
  have hstat₁ : g x + G.adjoint lam₁ = 0 := by
    ext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have h1 : g x 0 = -1 := rfl
    have h2 : (G.adjoint lam₁) 0 = 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hadj₁
    simp only [PiLp.add_apply, h1, h2]
    norm_num
  have hstat₂ : g x + G.adjoint lam₂ = 0 := by
    ext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have h1 : g x 0 = -1 := rfl
    have h2 : (G.adjoint lam₂) 0 = 1 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hadj₂
    simp only [PiLp.add_apply, h1, h2]
    norm_num
  have hkkt₁ : IsLinearKKTPair G v g x lam₁ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hstat₁⟩
    · rw [hG_apply]
    · fin_cases i <;> simp [lam₁]
    · rw [hG_apply]; simp [x, v]
  have hkkt₂ : IsLinearKKTPair G v g x lam₂ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hstat₂⟩
    · rw [hG_apply]
    · fin_cases i <;> simp [lam₂]
    · rw [hG_apply]; simp [x, v]
  have hne : lam₁ ≠ lam₂ := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [lam₁, lam₂] at h0
  exact ⟨f, g, G, v, x, lam₁, lam₂, hf_sc, hf_deriv, hG_not, hkkt₁, hkkt₂, hne⟩

end Counterexamples

end Performative
