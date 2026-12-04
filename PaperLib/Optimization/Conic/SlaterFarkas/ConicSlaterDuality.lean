/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SlaterFarkas.AlternativesConicFarkas
public import PaperLib.Optimization.Conic.Biconvex.ConicPrograms

import PaperLib.Optimization.Conic.DualityGap

/-!
# Proper-Cone Slater Strong Duality, Convex Conic Inequality Duality, and SDP Sharpness

This module develops conic linear and convex programming duality over proper cones `K` in real
Hilbert and Euclidean spaces, together with second-order cone (SOCP) and semidefinite (SDP)
specializations and sharp `2 × 2` SDP counterexamples when Slater regularity fails, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Conic linear programming weak duality, Slater strong duality, and KKT optimality**:
   unconditional weak duality `PaperLib.Optimization.ConicDualityToolkit.conic_weakDuality`,
   primal Slater strong duality and dual attainment
   `PaperLib.Optimization.ConicDualityToolkit.conic_strongDuality_of_slater` and
   `PaperLib.Optimization.ConicDualityToolkit.conic_dualAttainment_of_slater`, dual Slater strong
   duality and primal attainment
   `PaperLib.Optimization.ConicDualityToolkit.conic_strongDuality_of_dualSlater` and
   `PaperLib.Optimization.ConicDualityToolkit.conic_primalAttainment_of_dualSlater`, complementary
   slackness `PaperLib.Optimization.ConicDualityToolkit.conic_complementarySlackness_iff`, and
   joint Slater KKT existence `PaperLib.Optimization.ConicDualityToolkit.conic_kkt_of_slater`.
2. **General $K$-convex conic inequality programs (`g(x) ⪯_K 0` on `X`)**:
   feasible set `PaperLib.Optimization.ConicDualityToolkit.coneIneqFeasible`, interior Slater
   condition `PaperLib.Optimization.ConicDualityToolkit.HasConeIneqSlater`, conic Lagrangian
   `PaperLib.Optimization.ConicDualityToolkit.coneIneqLagrangian`, extended-real primal/dual optimal
   values `PaperLib.Optimization.ConicDualityToolkit.coneIneqPrimalOptVal` and
   `PaperLib.Optimization.ConicDualityToolkit.coneIneqDualOptVal`, weak duality
   `PaperLib.Optimization.ConicDualityToolkit.coneIneq_weakDuality`, Uzawa–Slater Lagrange
   multiplier existence
   `PaperLib.Optimization.ConicDualityToolkit.coneIneq_lagrangeMultiplier_of_slater`,
   strong duality and dual attainment
   `PaperLib.Optimization.ConicDualityToolkit.coneIneq_strongDuality_of_slater`, and saddle-point
   complementary slackness
   `PaperLib.Optimization.ConicDualityToolkit.coneIneq_complementarySlackness_iff`.
3. **SOCP and SDP specializations and `2 × 2` SDP non-attainment counterexamples**:
   specializations `PaperLib.Optimization.ConicDualityToolkit.socp_strongDuality_of_slater`,
   `PaperLib.Optimization.ConicDualityToolkit.socp_strongDuality_of_dualSlater`,
   `PaperLib.Optimization.ConicDualityToolkit.socp_complementarySlackness_iff`,
   `PaperLib.Optimization.ConicDualityToolkit.sdp_strongDuality_of_slater`,
   `PaperLib.Optimization.ConicDualityToolkit.sdp_strongDuality_of_dualSlater`,
   `PaperLib.Optimization.ConicDualityToolkit.sdp_complementarySlackness_iff`, and
   `PaperLib.Optimization.ConicDualityToolkit.sdp_kkt_of_slater`, together with concrete `2 × 2`
   semidefinite programs exhibiting strictly unattained primal
   (`PaperLib.Optimization.ConicDualityToolkit.sdpFin2PrimalUnattainedOp`) and dual
   (`PaperLib.Optimization.ConicDualityToolkit.sdpFin2DualUnattainedOp`) zero-gap optima when one
   Slater condition fails.

## Main definitions

* `PaperLib.Optimization.ConicDualityToolkit.coneIneqFeasible`,
  `PaperLib.Optimization.ConicDualityToolkit.HasConeIneqSlater`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneqLagrangian`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneqPrimalOptVal`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneqDualOptVal`: generalized $K$-convex conic
  inequality feasible set, interior Slater condition, Lagrangian, and primal/dual optimal values.
* `PaperLib.Optimization.ConicDualityToolkit.sdpFin2PrimalUnattainedOp`,
  `PaperLib.Optimization.ConicDualityToolkit.sdpFin2PrimalUnattainedCost`,
  `PaperLib.Optimization.ConicDualityToolkit.sdpFin2DualUnattainedOp`,
  `PaperLib.Optimization.ConicDualityToolkit.sdpFin2DualUnattainedRhs`,
  `PaperLib.Optimization.ConicDualityToolkit.sdpFin2DualUnattainedCost`: sharp `2 × 2` SDP
  operators and data exhibiting unattained zero-gap optima.

## Main results

* `PaperLib.Optimization.ConicDualityToolkit.conic_weakDuality`,
  `PaperLib.Optimization.ConicDualityToolkit.conic_strongDuality_of_slater`,
  `PaperLib.Optimization.ConicDualityToolkit.conic_strongDuality_of_dualSlater`,
  `PaperLib.Optimization.ConicDualityToolkit.conic_complementarySlackness_iff`,
  `PaperLib.Optimization.ConicDualityToolkit.conic_kkt_of_slater`: conic linear programming duality.
* `PaperLib.Optimization.ConicDualityToolkit.coneIneq_weakDuality`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneq_lagrangeMultiplier_of_slater`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneq_strongDuality_of_slater`,
  `PaperLib.Optimization.ConicDualityToolkit.coneIneq_complementarySlackness_iff`:
  general $K$-convex conic inequality duality.
* `PaperLib.Optimization.ConicDualityToolkit.socp_strongDuality_of_slater`,
  `PaperLib.Optimization.ConicDualityToolkit.sdp_strongDuality_of_slater`,
  `PaperLib.Optimization.ConicDualityToolkit.not_exists_isPrimalOptimal_sdpFin2PrimalUnattained`,
  `PaperLib.Optimization.ConicDualityToolkit.not_exists_isDualOptimal_sdpFin2DualUnattained`:
  SOCP/SDP specializations and sharp non-attainment theorems.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN 978-0-521-83378-3, doi:10.1017/cbo9780511804441 (Chapter 5, §§5.2.3 & 5.9).
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  ISBN 978-0-691-01586-6.
* A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization: Analysis, Algorithms,
  and Engineering Applications*, MPS/SIAM Series on Optimization, SIAM, 2001,
  doi:10.1137/1.9780898718829.
* K. J. Arrow, L. Hurwicz, and H. Uzawa, *Studies in Linear and Non-Linear Programming*,
  Stanford University Press, 1958.

## Tags

conic programming, Slater condition, strong duality, Lagrange multiplier, second-order cone,
semidefinite programming
-/

public section

open scoped Matrix
open PaperLib.Optimization (ConeConvexOn)
open Optimization.ConicDualityToolkit
  (dualProperCone mem_dualProperCone_iff inner_nonneg_of_mem_dualProperCone
    inner_pos_of_mem_interior_of_mem_dualProperCone)

namespace PaperLib.Optimization.ConicDualityToolkit

/-! ### 1. Conic linear programming weak duality, Slater strong duality, and KKT optimality -/

section ConicLinearProgramming

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Dual feasibility `y ∈ K.dualFeasible A c` characterized via `dualProperCone K`. -/
theorem mem_conicDualFeasible_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E} {y : F} :
    y ∈ K.dualFeasible A c ↔ c - A.adjoint y ∈ dualProperCone K :=
  .rfl

/-- Dual Slater strict feasibility `K.HasDualSlater A c` characterized via `dualProperCone K`. -/
theorem hasConicDualSlater_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E} :
    K.HasDualSlater A c ↔ ∃ y : F, c - A.adjoint y ∈ interior (dualProperCone K : Set E) :=
  .rfl

/-- Pointwise weak conic linear programming duality: `⟨b, y⟩ ≤ ⟨c, x⟩` for any primal feasible
`x` and dual feasible `y`. -/
theorem conic_weakDuality_of_mem {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c x : E} {y : F}
    (hx : x ∈ K.primalFeasible A b) (hy : y ∈ K.dualFeasible A c) :
    inner ℝ b y ≤ inner ℝ c x :=
  K.weak_duality_of_mem hx hy

/-- Unconditional weak duality in `EReal` for conic linear programs over proper cones:
`K.dualOptVal A b c ≤ K.primalOptVal A b c`. -/
theorem conic_weakDuality (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E) :
    K.dualOptVal A b c ≤ K.primalOptVal A b c :=
  K.dualOptVal_le_primalOptVal A b c

/-- **Dual Slater strong duality** for conic linear programs in complete real Hilbert spaces:
if there exists `y₀ : F` with `c - A* y₀ ∈ int(K*)`, then `K.dualOptVal A b c =
  K.primalOptVal A b c`. -/
theorem conic_strongDuality_of_dualSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hD : K.HasDualSlater A c) :
    K.dualOptVal A b c = K.primalOptVal A b c :=
  hD.dualOptVal_eq_primalOptVal

/-- Under dual Slater strict feasibility, whenever `K.dualOptVal A b c < ⊤`, there exists a primal
optimal point `x*` attaining `(⟨c, x*⟩ : EReal) = K.dualOptVal A b c`. -/
theorem conic_primalAttainment_of_dualSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hD : K.HasDualSlater A c) (hfin : K.dualOptVal A b c < ⊤) :
    ∃ x, K.IsPrimalOptimal A b c x ∧ (inner ℝ c x : EReal) = K.dualOptVal A b c :=
  hD.exists_isPrimalOptimal_of_dualOptVal_lt_top hfin

/-- Under dual Slater strict feasibility and nonempty primal feasible set, there exists a primal
optimal point `x*` attaining `(⟨c, x*⟩ : EReal) = K.dualOptVal A b c`. -/
theorem conic_primalAttainment_of_dualSlater_of_primalFeasible_nonempty
    {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hD : K.HasDualSlater A c) (hP : (K.primalFeasible A b).Nonempty) :
    ∃ x, K.IsPrimalOptimal A b c x ∧ (inner ℝ c x : EReal) = K.dualOptVal A b c :=
  hD.exists_isPrimalOptimal_of_primalFeasible_nonempty hP

/-- **Conic complementary slackness equivalence**: `(x, y)` is primal–dual optimal with zero
duality gap if and only if `x` is primal feasible, `y` is dual feasible, and `⟨x, c - A* y⟩ = 0`. -/
theorem conic_complementarySlackness_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F}
    {c x : E} {y : F} :
    (K.IsPrimalOptimal A b c x ∧ K.IsDualOptimal A b c y ∧
        K.primalOptVal A b c = K.dualOptVal A b c) ↔
      (x ∈ K.primalFeasible A b ∧ y ∈ K.dualFeasible A c ∧ inner ℝ x (c - A.adjoint y) = 0) :=
  K.isPrimalOptimal_and_isDualOptimal_and_eq_iff

section FiniteDimCodomain

variable [FiniteDimensional ℝ F]

/-- **Primal Slater strong duality** for conic linear programs: when `F` is finite-dimensional
and `∃ x₀ ∈ int(K), A x₀ = b`, zero duality gap `K.dualOptVal A b c =
  K.primalOptVal A b c` holds. -/
theorem conic_strongDuality_of_slater {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hP : K.HasPrimalSlater A b) :
    K.dualOptVal A b c = K.primalOptVal A b c :=
  hP.dualOptVal_eq_primalOptVal

/-- Under primal Slater strict feasibility (`FiniteDimensional ℝ F`), whenever
`⊥ < K.primalOptVal A b c`, there exists a dual optimal multiplier `y*` attaining
`(⟨b, y*⟩ : EReal) = K.primalOptVal A b c`. -/
theorem conic_dualAttainment_of_slater {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hP : K.HasPrimalSlater A b) (hfin : ⊥ < K.primalOptVal A b c) :
    ∃ y, K.IsDualOptimal A b c y ∧ (inner ℝ b y : EReal) = K.primalOptVal A b c :=
  hP.exists_isDualOptimal_of_bot_lt_primalOptVal hfin

/-- Under primal Slater strict feasibility (`FiniteDimensional ℝ F`) and nonempty dual feasible
set, there exists a dual optimal multiplier `y*` attaining
`(⟨b, y*⟩ : EReal) = K.primalOptVal A b c`. -/
theorem conic_dualAttainment_of_slater_of_dualFeasible_nonempty
    {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hP : K.HasPrimalSlater A b) (hD : (K.dualFeasible A c).Nonempty) :
    ∃ y, K.IsDualOptimal A b c y ∧ (inner ℝ b y : EReal) = K.primalOptVal A b c :=
  hP.exists_isDualOptimal_of_dualFeasible_nonempty hD

/-- **Combined Slater conic KKT theorem**: when `F` is finite-dimensional and both primal and
dual Slater conditions hold, the common optimal value is finite and attained by a KKT pair
`(x*, y*)` satisfying `⟨x*, c - A* y*⟩ = 0`. -/
theorem conic_kkt_of_slater {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} {c : E}
    (hP : K.HasPrimalSlater A b) (hD : K.HasDualSlater A c) :
    ⊥ < K.dualOptVal A b c ∧ K.dualOptVal A b c = K.primalOptVal A b c ∧
      K.primalOptVal A b c < ⊤ ∧
      ∃ x y, K.IsPrimalOptimal A b c x ∧ K.IsDualOptimal A b c y ∧
        inner ℝ x (c - A.adjoint y) = 0 :=
  ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD

end FiniteDimCodomain

end ConicLinearProgramming

/-! ### 2. General $K$-convex conic inequality programs (`g(x) ⪯_K 0` on `X`) -/

section ConeIneqDefinitions

variable {E G : Type*} [AddCommGroup G] [TopologicalSpace G] [Module ℝ G]

/-- The feasible set `{x ∈ X | PaperLib.ProperCone.ConeLe K (g x) 0}` of a generalized conic
inequality program `min_{x ∈ X} f₀ x` subject to `g x ⪯_K 0` (`-g x ∈ K`). -/
@[expose] def coneIneqFeasible (K : ProperCone ℝ G) (X : Set E) (g : E → G) : Set E :=
  {x ∈ X | PaperLib.ProperCone.ConeLe K (g x) 0}

/-- Definitional set equality for `coneIneqFeasible`. -/
lemma coneIneqFeasible_def (K : ProperCone ℝ G) (X : Set E) (g : E → G) :
    coneIneqFeasible K X g = {x ∈ X | PaperLib.ProperCone.ConeLe K (g x) 0} := rfl

/-- Membership in `coneIneqFeasible K X g` means `x ∈ X` and
`PaperLib.ProperCone.ConeLe K (g x) 0`. -/
@[simp, grind =]
theorem mem_coneIneqFeasible_iff {K : ProperCone ℝ G} {X : Set E} {g : E → G} {x : E} :
    x ∈ coneIneqFeasible K X g ↔ x ∈ X ∧ PaperLib.ProperCone.ConeLe K (g x) 0 := .rfl

/-- Membership in `coneIneqFeasible K X g` expressed directly as `x ∈ X ∧ -g x ∈ K`. -/
theorem mem_coneIneqFeasible_iff_neg_mem {K : ProperCone ℝ G} {X : Set E} {g : E → G} {x : E} :
    x ∈ coneIneqFeasible K X g ↔ x ∈ X ∧ -g x ∈ K := by
  rw [mem_coneIneqFeasible_iff, PaperLib.ProperCone.coneLe_iff, zero_sub]

/-- The feasible set of a $K$-convex conic inequality constraint on a convex domain `X` is
convex. -/
theorem convex_coneIneqFeasible [AddCommMonoid E] [SMul ℝ E]
    {K : ProperCone ℝ G} {X : Set E} {g : E → G}
    (hg : ConeConvexOn K X g) :
    Convex ℝ (coneIneqFeasible K X g) :=
  hg.sublevel_nonpos

/-- The *interior Slater condition* holds for a conic inequality constraint `g x ⪯_K 0` on `X`
if there exists `xHat ∈ X` with `-g xHat ∈ interior (K : Set G)`. -/
@[expose] def HasConeIneqSlater (K : ProperCone ℝ G) (X : Set E) (g : E → G) : Prop :=
  ∃ xHat ∈ X, -g xHat ∈ interior (K : Set G)

/-- Definitional equality for `HasConeIneqSlater`. -/
lemma hasConeIneqSlater_def (K : ProperCone ℝ G) (X : Set E) (g : E → G) :
    HasConeIneqSlater K X g = (∃ xHat ∈ X, -g xHat ∈ interior (K : Set G)) := rfl

/-- Characterization of `HasConeIneqSlater`. -/
theorem hasConeIneqSlater_iff {K : ProperCone ℝ G} {X : Set E} {g : E → G} :
    HasConeIneqSlater K X g ↔ ∃ xHat ∈ X, -g xHat ∈ interior (K : Set G) := .rfl

/-- Interior Slater strict feasibility implies nonemptiness of `coneIneqFeasible K X g`. -/
theorem HasConeIneqSlater.coneIneqFeasible_nonempty {K : ProperCone ℝ G} {X : Set E} {g : E → G}
    (hsl : HasConeIneqSlater K X g) :
    (coneIneqFeasible K X g).Nonempty :=
  let ⟨xHat, hxX, hxInt⟩ := hsl
  ⟨xHat, mem_coneIneqFeasible_iff_neg_mem.mpr ⟨hxX, interior_subset hxInt⟩⟩

end ConeIneqDefinitions

section ConeIneqLagrangianAndValues

variable {E G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The conic Lagrangian `L(x, λ) = f₀ x + ⟨λ, g x⟩` for a conic inequality program with
constraint `g x ⪯_K 0` and dual multiplier `λ ∈ dualProperCone K`. -/
@[expose] def coneIneqLagrangian (f₀ : E → ℝ) (g : E → G) (x : E) (lam : G) : ℝ :=
  f₀ x + inner ℝ lam (g x)

/-- Definitional equality for `coneIneqLagrangian`. -/
lemma coneIneqLagrangian_def (f₀ : E → ℝ) (g : E → G) :
    coneIneqLagrangian f₀ g = fun x lam ↦ f₀ x + inner ℝ lam (g x) := rfl

/-- Evaluation formula for `coneIneqLagrangian`. -/
@[grind =]
theorem coneIneqLagrangian_apply (f₀ : E → ℝ) (g : E → G) (x : E) (lam : G) :
    coneIneqLagrangian f₀ g x lam = f₀ x + inner ℝ lam (g x) := rfl

/-- Evaluating `coneIneqLagrangian` at `lam = 0` recovers the primal objective `f₀ x`. -/
@[simp]
theorem coneIneqLagrangian_zero (f₀ : E → ℝ) (g : E → G) (x : E) :
    coneIneqLagrangian f₀ g x 0 = f₀ x := by
  rw [coneIneqLagrangian_apply, inner_zero_left, add_zero]

/-- For any dual-feasible multiplier `lam ∈ dualProperCone K`, the Lagrangian
`x ↦ coneIneqLagrangian f₀ g x lam` is convex on `X` whenever `f₀` is convex and `g` is
`K`-convex on `X`. -/
theorem convexOn_coneIneqLagrangian [AddCommMonoid E] [SMul ℝ E] [CompleteSpace G]
    {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G} {lam : G}
    (hf₀ : ConvexOn ℝ X f₀) (hg : ConeConvexOn K X g) (hlam : lam ∈ dualProperCone K) :
    ConvexOn ℝ X (fun x ↦ coneIneqLagrangian f₀ g x lam) := by
  refine ⟨hf₀.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconv₀ : f₀ (a • x + b • y) ≤ a * f₀ x + b * f₀ y := hf₀.2 hx hy ha hb hab
  have hconvg : (a • g x + b • g y) - g (a • x + b • y) ∈ K :=
    PaperLib.ProperCone.coneLe_iff.mp (hg.2 hx hy ha hb hab)
  have hpair : 0 ≤ inner ℝ ((a • g x + b • g y) - g (a • x + b • y)) lam :=
    inner_nonneg_of_mem_dualProperCone hconvg hlam
  rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real] at hpair
  have hcomm1 : inner ℝ (g x) lam = inner ℝ lam (g x) := real_inner_comm lam (g x)
  have hcomm2 : inner ℝ (g y) lam = inner ℝ lam (g y) := real_inner_comm lam (g y)
  have hcomm3 : inner ℝ (g (a • x + b • y)) lam = inner ℝ lam (g (a • x + b • y)) :=
    real_inner_comm lam (g (a • x + b • y))
  rw [hcomm1, hcomm2, hcomm3] at hpair
  simp only [coneIneqLagrangian_apply, smul_eq_mul]
  linarith

/-- The primal optimal value `inf_{x ∈ coneIneqFeasible K X g} f₀ x` in `EReal`. -/
@[expose] noncomputable def coneIneqPrimalOptVal (K : ProperCone ℝ G) (X : Set E)
    (f₀ : E → ℝ) (g : E → G) : EReal :=
  sInf ((fun x ↦ (f₀ x : EReal)) '' coneIneqFeasible K X g)

/-- Definitional `sInf` formula for `coneIneqPrimalOptVal`. -/
lemma coneIneqPrimalOptVal_def (K : ProperCone ℝ G) (X : Set E) (f₀ : E → ℝ) (g : E → G) :
    coneIneqPrimalOptVal K X f₀ g = sInf ((fun x ↦ (f₀ x : EReal)) '' coneIneqFeasible K X g) := rfl

/-- When the conic inequality feasible set is empty, `coneIneqPrimalOptVal` equals `⊤`. -/
theorem coneIneqPrimalOptVal_eq_top_of_empty {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ}
    {g : E → G} (h : coneIneqFeasible K X g = ∅) :
    coneIneqPrimalOptVal K X f₀ g = ⊤ := by
  simp [coneIneqPrimalOptVal_def, h]

/-- Universal lower-bound characterization of `coneIneqPrimalOptVal` in `EReal`. -/
theorem le_coneIneqPrimalOptVal_iff {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G}
    {v : EReal} :
    v ≤ coneIneqPrimalOptVal K X f₀ g ↔ ∀ x ∈ coneIneqFeasible K X g, v ≤ (f₀ x : EReal) := by
  rw [coneIneqPrimalOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every feasible point `x ∈ coneIneqFeasible K X g` upper-bounds `coneIneqPrimalOptVal`. -/
theorem coneIneqPrimalOptVal_le_of_mem {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G}
    {x : E} (hx : x ∈ coneIneqFeasible K X g) :
    coneIneqPrimalOptVal K X f₀ g ≤ (f₀ x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

/-- Nonemptiness of `coneIneqFeasible K X g` implies `coneIneqPrimalOptVal K X f₀ g < ⊤`. -/
theorem coneIneqPrimalOptVal_lt_top_of_nonempty {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ}
    {g : E → G} (hne : (coneIneqFeasible K X g).Nonempty) :
    coneIneqPrimalOptVal K X f₀ g < ⊤ :=
  let ⟨x, hx⟩ := hne
  (coneIneqPrimalOptVal_le_of_mem hx).trans_lt (EReal.coe_lt_top (f₀ x))

end ConeIneqLagrangianAndValues

section ConeIneqDualityTheorems

variable {E G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The Lagrangian dual optimal value
`sup_{λ ∈ dualProperCone K} inf_{x ∈ X} (f₀ x + ⟨λ, g x⟩)` in `EReal`. -/
@[expose] noncomputable def coneIneqDualOptVal (K : ProperCone ℝ G) (X : Set E)
    (f₀ : E → ℝ) (g : E → G) : EReal :=
  sSup ((fun lam : G ↦ sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lam : EReal)) '' X)) ''
    (dualProperCone K : Set G))

/-- Definitional `sSup` formula for `coneIneqDualOptVal`. -/
lemma coneIneqDualOptVal_def (K : ProperCone ℝ G) (X : Set E) (f₀ : E → ℝ) (g : E → G) :
    coneIneqDualOptVal K X f₀ g =
      sSup ((fun lam : G ↦ sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lam : EReal)) '' X)) ''
        (dualProperCone K : Set G)) := rfl

/-- Universal upper-bound characterization of `coneIneqDualOptVal` in `EReal`. -/
theorem coneIneqDualOptVal_le_iff {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G}
    {v : EReal} :
    coneIneqDualOptVal K X f₀ g ≤ v ↔
      ∀ lam ∈ dualProperCone K,
        sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lam : EReal)) '' X) ≤ v := by
  simp only [coneIneqDualOptVal_def, sSup_le_iff, Set.forall_mem_image, SetLike.mem_coe]

/-- Every dual multiplier `lam ∈ dualProperCone K` lower-bounds `coneIneqDualOptVal`. -/
theorem le_coneIneqDualOptVal_of_mem {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G}
    {lam : G} (hlam : lam ∈ dualProperCone K) :
    sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lam : EReal)) '' X) ≤
      coneIneqDualOptVal K X f₀ g :=
  le_sSup ⟨lam, hlam, rfl⟩

/-- Complementary pairing sign: for `lam ∈ dualProperCone K` and `x ∈ coneIneqFeasible K X g`,
`inner ℝ lam (g x) ≤ 0`. -/
theorem inner_nonpos_of_mem_coneIneqFeasible {K : ProperCone ℝ G} {X : Set E} {g : E → G}
    {lam : G} {x : E} (hlam : lam ∈ dualProperCone K) (hx : x ∈ coneIneqFeasible K X g) :
    inner ℝ lam (g x) ≤ 0 := by
  have hneg_mem : -g x ∈ K := (mem_coneIneqFeasible_iff_neg_mem.mp hx).2
  have hnonneg : 0 ≤ inner ℝ (-g x) lam := inner_nonneg_of_mem_dualProperCone hneg_mem hlam
  rw [inner_neg_left, neg_nonneg, real_inner_comm] at hnonneg
  exact hnonneg

/-- Pointwise weak duality for conic inequality constraints: for `lam ∈ dualProperCone K` and
`x ∈ coneIneqFeasible K X g`, `inner ℝ lam (g x) ≤ 0` and `coneIneqLagrangian f₀ g x lam ≤ f₀ x`. -/
theorem coneIneq_weakDuality_of_mem {K : ProperCone ℝ G} {X : Set E} (f₀ : E → ℝ) {g : E → G}
    {lam : G} {x : E} (hlam : lam ∈ dualProperCone K) (hx : x ∈ coneIneqFeasible K X g) :
    inner ℝ lam (g x) ≤ 0 ∧ coneIneqLagrangian f₀ g x lam ≤ f₀ x := by
  have hle0 := inner_nonpos_of_mem_coneIneqFeasible hlam hx
  exact ⟨hle0, by simp only [coneIneqLagrangian_apply]; linarith⟩

/-- Unconditional weak duality in `EReal` for general conic inequality programs:
`coneIneqDualOptVal K X f₀ g ≤ coneIneqPrimalOptVal K X f₀ g`. -/
theorem coneIneq_weakDuality (K : ProperCone ℝ G) (X : Set E) (f₀ : E → ℝ) (g : E → G) :
    coneIneqDualOptVal K X f₀ g ≤ coneIneqPrimalOptVal K X f₀ g :=
  coneIneqDualOptVal_le_iff.mpr fun _ hlam ↦
    le_coneIneqPrimalOptVal_iff.mpr fun _ hx ↦
      (sInf_le (Set.mem_image_of_mem _ (mem_coneIneqFeasible_iff.mp hx).1)).trans
        (EReal.coe_le_coe_iff.mpr (coneIneq_weakDuality_of_mem f₀ hlam hx).2)

private lemma nonneg_of_forall_pos_add_mul_nonneg' {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma mem_dualProperCone_of_forall_inner_add_nonneg
    {K : ProperCone ℝ G} {y : G} {c : ℝ}
    (h : ∀ u ∈ K, 0 ≤ inner ℝ y u + c) :
    y ∈ dualProperCone K := by
  rw [mem_dualProperCone_iff]
  intro u₀ hu₀
  rw [real_inner_comm]
  refine nonneg_of_forall_pos_add_mul_nonneg' (b := c) fun s hs ↦ ?_
  have hle := h (s⁻¹ • u₀) (K.smul_mem hu₀ (inv_nonneg.mpr hs.le))
  rw [inner_smul_right] at hle
  have hmul := mul_nonneg hs.le hle
  have hsimp : s * (s⁻¹ * inner ℝ y u₀ + c) = inner ℝ y u₀ + s * c := by
    field_simp
  rwa [hsimp] at hmul

private lemma exists_dualMultiplier_of_le_coneIneqPrimalOptVal
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ G]
    {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G} {p : ℝ}
    (hf₀ : ConvexOn ℝ X f₀) (hg : ConeConvexOn K X g) (hsl : HasConeIneqSlater K X g)
    (hp : ∀ x ∈ coneIneqFeasible K X g, p ≤ f₀ x) :
    ∃ lamStar ∈ dualProperCone K, ∀ x ∈ X, p ≤ coneIneqLagrangian f₀ g x lamStar := by
  obtain ⟨xHat, hxHatX, hxHatInt⟩ := hsl
  -- Step 1: form the convex epigraph-image set `W ⊆ G × ℝ` disjoint from `0`
  let W : Set (WithLp 2 (G × ℝ)) :=
    {z | ∃ x ∈ X, ∃ u ∈ K, ∃ t : ℝ, 0 < t ∧
      z = WithLp.toLp 2 (g x + u, f₀ x - p + t)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨x₁, hx₁, u₁, hu₁, t₁, ht₁, rfl⟩ _ ⟨x₂, hx₂, u₂, hu₂, t₂, ht₂, rfl⟩ a b ha hb hab
    have ht_pos : 0 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' ht₁) (mul_nonneg hb ht₂.le)
    let x := a • x₁ + b • x₂
    let w := (a • g x₁ + b • g x₂) - g x
    let u := w + (a • u₁ + b • u₂)
    let δ := (a * f₀ x₁ + b * f₀ x₂) - f₀ x
    let t := δ + (a * t₁ + b * t₂)
    have hw_mem : w ∈ K := PaperLib.ProperCone.coneLe_iff.mp (hg.2 hx₁ hx₂ ha hb hab)
    have hu_mem : u ∈ K :=
      K.add_mem hw_mem (K.add_mem (K.smul_mem hu₁ ha) (K.smul_mem hu₂ hb))
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (hf₀.2 hx₁ hx₂ ha hb hab)
    refine ⟨x, hf₀.1 hx₁ hx₂ ha hb hab, u, hu_mem, t, by linarith,
      (WithLp.equiv 2 (G × ℝ)).injective (Prod.ext ?_ ?_)⟩
    · change a • (g x₁ + u₁) + b • (g x₂ + u₂) = g x + u
      dsimp [u, w]
      rw [smul_add, smul_add]
      abel
    · change a * (f₀ x₁ - p + t₁) + b * (f₀ x₂ - p + t₂) = f₀ x - p + t
      dsimp [t, δ]
      have hp_eq : a * p + b * p = p := by rw [← add_mul, hab, one_mul]
      linarith
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (g xHat + 0, f₀ xHat - p + 1), xHat, hxHatX, 0, K.zero_mem, 1, zero_lt_one, rfl⟩
  have h0_not_mem : (0 : WithLp 2 (G × ℝ)) ∉ W := by
    rintro ⟨x, hxX, u, huK, t, ht, heq⟩
    have hfst : g x + u = 0 := congrArg (fun z ↦ z.fst) heq.symm
    have hsnd : f₀ x - p + t = 0 := congrArg (fun z ↦ z.snd) heq.symm
    have hneg_gx : -g x ∈ K := by
      have hgu : -g x = u := (eq_neg_of_add_eq_zero_right hfst).symm
      rwa [hgu]
    linarith [hp x (mem_coneIneqFeasible_iff_neg_mem.mpr ⟨hxX, hneg_gx⟩)]
  -- Step 2: separate `0` from `W` in `WithLp 2 (G × ℝ)`
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let y₀ : G := v.fst
  let μ : ℝ := v.snd
  have hv_ne : y₀ ≠ 0 ∨ μ ≠ 0 := by
    by_contra h0; push Not at h0
    exact hv0 ((WithLp.equiv 2 (G × ℝ)).injective (Prod.ext h0.1 h0.2))
  have hsep {x : E} (hx : x ∈ X) {u : G} (hu : u ∈ K) {t : ℝ} (ht : 0 < t) :
      0 ≤ inner ℝ y₀ (g x) + inner ℝ y₀ u + μ * (f₀ x - p + t) := by
    have hle := hvW _ ⟨x, hx, u, hu, t, ht, rfl⟩
    rw [WithLp.prod_inner_apply] at hle
    simpa [y₀, μ, inner_add_right, RCLike.inner_apply, mul_comm, add_assoc] using hle
  -- Step 3: show `0 < μ` using unbounded `t > 0` and the Slater interior point `xHat`
  have hμ_nonneg : 0 ≤ μ := by
    by_contra hμ_neg; push Not at hμ_neg
    have hneg_μ : 0 < -μ := neg_pos.mpr hμ_neg
    let B : ℝ := (|inner ℝ y₀ (g xHat)| + 1) / (-μ)
    let t : ℝ := B + |f₀ xHat - p| + 1
    have hle := hsep hxHatX K.zero_mem (show 0 < t by positivity)
    rw [inner_zero_right, add_zero] at hle
    have hB_le : B ≤ f₀ xHat - p + t := by
      dsimp [t]; linarith [neg_abs_le (f₀ xHat - p)]
    have hmul_le : μ * (f₀ xHat - p + t) ≤ μ * B :=
      mul_le_mul_of_nonpos_left hB_le hμ_neg.le
    have hμB : μ * B = -(|inner ℝ y₀ (g xHat)| + 1) := by
      calc μ * ((|inner ℝ y₀ (g xHat)| + 1) / (-μ))
          = -((-μ) * ((|inner ℝ y₀ (g xHat)| + 1) / (-μ))) := by ring
        _ = -(|inner ℝ y₀ (g xHat)| + 1) := by rw [mul_div_cancel₀ _ hneg_μ.ne']
    linarith [le_abs_self (inner ℝ y₀ (g xHat))]
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_nonneg fun h0 ↦ ?_
    have hμ0 : μ = 0 := h0.symm
    have hy₀_ne : y₀ ≠ 0 := hv_ne.resolve_right (not_not.mpr hμ0)
    have hy₀_dual : y₀ ∈ dualProperCone K :=
      mem_dualProperCone_of_forall_inner_add_nonneg (c := inner ℝ y₀ (g xHat)) fun u hu ↦ by
        have hle := hsep hxHatX hu zero_lt_one
        rw [hμ0, zero_mul, add_zero] at hle
        linarith
    have hneg_pos : 0 < inner ℝ (-g xHat) y₀ :=
      inner_pos_of_mem_interior_of_mem_dualProperCone hxHatInt hy₀_dual hy₀_ne
    rw [inner_neg_left, real_inner_comm] at hneg_pos
    have hle := hsep hxHatX K.zero_mem zero_lt_one
    rw [hμ0, zero_mul, add_zero, inner_zero_right, add_zero] at hle
    linarith
  -- Step 4: normalize `lamStar := μ⁻¹ • y₀ ∈ dualProperCone K` and conclude
  let lamStar : G := μ⁻¹ • y₀
  have hdiv {x : E} (hx : x ∈ X) {u : G} (hu : u ∈ K) :
      0 ≤ inner ℝ lamStar (g x) + inner ℝ lamStar u + (f₀ x - p) := by
    refine nonneg_of_forall_pos_add_mul_nonneg' (b := 1) fun t ht ↦ ?_
    rw [mul_one]
    have hle := mul_nonneg (inv_nonneg.mpr hμ_pos.le) (hsep hx hu ht)
    have hsimp : μ⁻¹ * (inner ℝ y₀ (g x) + inner ℝ y₀ u + μ * (f₀ x - p + t)) =
        inner ℝ lamStar (g x) + inner ℝ lamStar u + (f₀ x - p) + t := by
      dsimp [lamStar]
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      have := hμ_pos.ne'; field_simp; ring
    rwa [hsimp] at hle
  have hlamStar_mem : lamStar ∈ dualProperCone K :=
    mem_dualProperCone_of_forall_inner_add_nonneg
      (c := inner ℝ lamStar (g xHat) + (f₀ xHat - p)) fun u hu ↦ by
      have hle := hdiv hxHatX hu
      linarith
  refine ⟨lamStar, hlamStar_mem, fun x hx ↦ ?_⟩
  have h0 := hdiv hx K.zero_mem
  rw [inner_zero_right, add_zero] at h0
  simp only [coneIneqLagrangian_apply]
  linarith

/-- **Uzawa–Slater conic Lagrange multiplier theorem**: for a $K$-convex program on a convex set
`X` in a finite-dimensional codomain `G` satisfying `HasConeIneqSlater K X g`, every feasible
minimizer `xBar` admits a dual multiplier `lamBar ∈ dualProperCone K` satisfying complementary
slackness `⟨lamBar, g xBar⟩ = 0` and minimizing the Lagrangian `x ↦ f₀ x + ⟨lamBar, g x⟩` over
all `x ∈ X`. -/
theorem coneIneq_lagrangeMultiplier_of_slater [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ G]
    {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G} {xBar : E}
    (hf₀ : ConvexOn ℝ X f₀) (hg : ConeConvexOn K X g) (hsl : HasConeIneqSlater K X g)
    (hfeas : xBar ∈ coneIneqFeasible K X g)
    (hmin : IsMinOn f₀ (coneIneqFeasible K X g) xBar) :
    ∃ lamBar ∈ dualProperCone K,
      inner ℝ lamBar (g xBar) = 0 ∧
      ∀ x ∈ X, coneIneqLagrangian f₀ g xBar lamBar ≤ coneIneqLagrangian f₀ g x lamBar := by
  obtain ⟨lamBar, hlamBar, hbound⟩ := exists_dualMultiplier_of_le_coneIneqPrimalOptVal
    hf₀ hg hsl (fun x hx ↦ hmin hx)
  have hge0 : 0 ≤ inner ℝ lamBar (g xBar) := by
    have hx := hbound xBar hfeas.1
    simp only [coneIneqLagrangian_apply] at hx
    linarith
  have hle0 : inner ℝ lamBar (g xBar) ≤ 0 := inner_nonpos_of_mem_coneIneqFeasible hlamBar hfeas
  have hcompl : inner ℝ lamBar (g xBar) = 0 := le_antisymm hle0 hge0
  refine ⟨lamBar, hlamBar, hcompl, fun x hx ↦ ?_⟩
  have hfx := hbound x hx
  simp only [coneIneqLagrangian_apply, hcompl, add_zero] at hfx ⊢
  exact hfx

/-- **General $K$-convex Slater strong duality and dual attainment**: for a $K$-convex program on
`X` with finite-dimensional `G` satisfying `HasConeIneqSlater K X g`, zero duality gap
`coneIneqDualOptVal K X f₀ g = coneIneqPrimalOptVal K X f₀ g` holds, and whenever
`⊥ < coneIneqPrimalOptVal K X f₀ g` (i.e., the primal value is finite), a dual optimal multiplier
`lamStar ∈ dualProperCone K` attains the common optimal value. -/
theorem coneIneq_strongDuality_of_slater [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ G]
    {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G}
    (hf₀ : ConvexOn ℝ X f₀) (hg : ConeConvexOn K X g) (hsl : HasConeIneqSlater K X g) :
    coneIneqDualOptVal K X f₀ g = coneIneqPrimalOptVal K X f₀ g ∧
      (⊥ < coneIneqPrimalOptVal K X f₀ g →
        ∃ lamStar ∈ dualProperCone K,
          sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamStar : EReal)) '' X) =
            coneIneqPrimalOptVal K X f₀ g) := by
  have htop : coneIneqPrimalOptVal K X f₀ g < ⊤ :=
    coneIneqPrimalOptVal_lt_top_of_nonempty hsl.coneIneqFeasible_nonempty
  have hatt : ⊥ < coneIneqPrimalOptVal K X f₀ g →
      ∃ lamStar ∈ dualProperCone K,
        sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamStar : EReal)) '' X) =
          coneIneqPrimalOptVal K X f₀ g := by
    intro hbot
    let p : ℝ := (coneIneqPrimalOptVal K X f₀ g).toReal
    have hp : coneIneqPrimalOptVal K X f₀ g = (p : EReal) :=
      (EReal.coe_toReal htop.ne hbot.ne').symm
    have hp_le : ∀ x ∈ coneIneqFeasible K X g, p ≤ f₀ x := fun x hx ↦
      EReal.coe_le_coe_iff.mp (hp ▸ coneIneqPrimalOptVal_le_of_mem hx)
    obtain ⟨lamStar, hlamStar, hbound⟩ :=
      exists_dualMultiplier_of_le_coneIneqPrimalOptVal hf₀ hg hsl hp_le
    have hinf_ge : (p : EReal) ≤
        sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamStar : EReal)) '' X) := by
      rw [le_sInf_iff, Set.forall_mem_image]
      exact fun x hx ↦ EReal.coe_le_coe_iff.mpr (hbound x hx)
    have hinf_le : sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamStar : EReal)) '' X) ≤
        coneIneqPrimalOptVal K X f₀ g :=
      (le_coneIneqDualOptVal_of_mem hlamStar).trans (coneIneq_weakDuality K X f₀ g)
    exact ⟨lamStar, hlamStar, le_antisymm hinf_le (hp ▸ hinf_ge)⟩
  refine ⟨?_, hatt⟩
  rcases eq_bot_or_bot_lt (coneIneqPrimalOptVal K X f₀ g) with hbot | hbot
  · exact le_antisymm (coneIneq_weakDuality K X f₀ g) (hbot ▸ bot_le)
  · obtain ⟨lamStar, hlamStar, heq⟩ := hatt hbot
    exact le_antisymm (coneIneq_weakDuality K X f₀ g)
      (heq ▸ le_coneIneqDualOptVal_of_mem hlamStar)

/-- **Conic inequality KKT / saddle-point complementary slackness equivalence**: `(xBar, lamBar)`
is primal–dual optimal with zero duality gap if and only if `xBar` is feasible, `lamBar` lies in
`dualProperCone K`, complementary slackness `⟨lamBar, g xBar⟩ = 0` holds, and `xBar` minimizes
`x ↦ coneIneqLagrangian f₀ g x lamBar` over `X`. -/
theorem coneIneq_complementarySlackness_iff
    {K : ProperCone ℝ G} {X : Set E} {f₀ : E → ℝ} {g : E → G} {xBar : E} {lamBar : G} :
    (xBar ∈ coneIneqFeasible K X g ∧
        IsMinOn f₀ (coneIneqFeasible K X g) xBar ∧
        lamBar ∈ dualProperCone K ∧
        sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamBar : EReal)) '' X) =
          coneIneqDualOptVal K X f₀ g ∧
        coneIneqPrimalOptVal K X f₀ g = coneIneqDualOptVal K X f₀ g) ↔
      (xBar ∈ coneIneqFeasible K X g ∧
        lamBar ∈ dualProperCone K ∧
        inner ℝ lamBar (g xBar) = 0 ∧
        ∀ x ∈ X, coneIneqLagrangian f₀ g xBar lamBar ≤ coneIneqLagrangian f₀ g x lamBar) := by
  refine ⟨fun ⟨hxFeas, hxMin, hlamMem, hlamOpt, hgap⟩ ↦ ?_,
    fun ⟨hxFeas, hlamMem, hcompl, hlagMin⟩ ↦ ?_⟩
  · have hp_eq : coneIneqPrimalOptVal K X f₀ g = (f₀ xBar : EReal) :=
      le_antisymm (coneIneqPrimalOptVal_le_of_mem hxFeas)
        (le_coneIneqPrimalOptVal_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hxMin hx))
    have hinf_eq : sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamBar : EReal)) '' X) =
        (f₀ xBar : EReal) := hlamOpt.trans (hgap.symm.trans hp_eq)
    have hle_all : ∀ x ∈ X, f₀ xBar ≤ coneIneqLagrangian f₀ g x lamBar := fun x hx ↦
      EReal.coe_le_coe_iff.mp (hinf_eq ▸ sInf_le ⟨x, hx, rfl⟩)
    have hge0 : 0 ≤ inner ℝ lamBar (g xBar) := by
      have hx := hle_all xBar hxFeas.1
      simp only [coneIneqLagrangian_apply] at hx
      linarith
    have hcompl : inner ℝ lamBar (g xBar) = 0 :=
      le_antisymm (inner_nonpos_of_mem_coneIneqFeasible hlamMem hxFeas) hge0
    refine ⟨hxFeas, hlamMem, hcompl, fun x hx ↦ ?_⟩
    simp only [coneIneqLagrangian_apply, hcompl, add_zero] at hle_all ⊢
    exact hle_all x hx
  · have hbar_eq : coneIneqLagrangian f₀ g xBar lamBar = f₀ xBar := by
      simp [coneIneqLagrangian_apply, hcompl]
    have hxMin : IsMinOn f₀ (coneIneqFeasible K X g) xBar := by
      intro x hx
      have h1 := hlagMin x hx.1
      have h2 := (coneIneq_weakDuality_of_mem f₀ hlamMem hx).2
      rw [hbar_eq] at h1
      exact h1.trans h2
    have hp_eq : coneIneqPrimalOptVal K X f₀ g = (f₀ xBar : EReal) :=
      le_antisymm (coneIneqPrimalOptVal_le_of_mem hxFeas)
        (le_coneIneqPrimalOptVal_iff.mpr fun x hx ↦ EReal.coe_le_coe_iff.mpr (hxMin hx))
    have hinf_eq : sInf ((fun x ↦ (coneIneqLagrangian f₀ g x lamBar : EReal)) '' X) =
        (f₀ xBar : EReal) := by
      refine le_antisymm (hbar_eq ▸ sInf_le ⟨xBar, hxFeas.1, rfl⟩) ?_
      rw [le_sInf_iff, Set.forall_mem_image]
      exact fun x hx ↦ EReal.coe_le_coe_iff.mpr (hbar_eq ▸ hlagMin x hx)
    have hd_eq : coneIneqDualOptVal K X f₀ g = (f₀ xBar : EReal) :=
      le_antisymm (hp_eq ▸ coneIneq_weakDuality K X f₀ g)
        (hinf_eq ▸ le_coneIneqDualOptVal_of_mem hlamMem)
    exact ⟨hxFeas, hxMin, hlamMem, hinf_eq.trans hd_eq.symm, hp_eq.trans hd_eq.symm⟩

end ConeIneqDualityTheorems

/-! ### 3. SOCP and SDP specializations and sharp `2 × 2` SDP non-attainment witnesses -/

section SocpAndSdpSpecializations

/-- Dual feasibility for second-order cone programs on `ProperCone.secondOrderCone E`. -/
theorem mem_socpDualFeasible_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (ℝ × E) →L[ℝ] F} {c : WithLp 2 (ℝ × E)} {y : F} :
    y ∈ (ProperCone.secondOrderCone E).dualFeasible A c ↔
      ‖(c - A.adjoint y).snd‖ ≤ (c - A.adjoint y).fst := by
  rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_secondOrderCone,
    ProperCone.mem_secondOrderCone_iff]

/-- Dual Slater strict feasibility for second-order cone programs on
`ProperCone.secondOrderCone E`. -/
theorem hasSocpDualSlater_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (ℝ × E) →L[ℝ] F} {c : WithLp 2 (ℝ × E)} :
    (ProperCone.secondOrderCone E).HasDualSlater A c ↔
      ∃ y : F, ‖(c - A.adjoint y).snd‖ < (c - A.adjoint y).fst := by
  rw [ProperCone.hasDualSlater_iff, ProperCone.innerDual_secondOrderCone]
  simp only [ProperCone.mem_interior_secondOrderCone_iff]

/-- **SOCP primal Slater strong duality**: on `ProperCone.secondOrderCone E` with
`FiniteDimensional ℝ F`, strict primal feasibility `∃ x, ‖x.snd‖ < x.fst ∧ A x = b` implies zero
duality gap. -/
theorem socp_strongDuality_of_slater {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : WithLp 2 (ℝ × E) →L[ℝ] F} {b : F} {c : WithLp 2 (ℝ × E)}
    (hP : ∃ x : WithLp 2 (ℝ × E), ‖x.snd‖ < x.fst ∧ A x = b) :
    (ProperCone.secondOrderCone E).dualOptVal A b c =
      (ProperCone.secondOrderCone E).primalOptVal A b c := by
  refine conic_strongDuality_of_slater ?_
  simpa only [ProperCone.hasPrimalSlater_iff, ProperCone.mem_interior_secondOrderCone_iff] using hP

/-- **SOCP dual Slater strong duality**: on `ProperCone.secondOrderCone E`, strict dual
feasibility `∃ y, ‖(c - A* y).snd‖ < (c - A* y).fst` implies zero duality gap. -/
theorem socp_strongDuality_of_dualSlater {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (ℝ × E) →L[ℝ] F} {b : F} {c : WithLp 2 (ℝ × E)}
    (hD : ∃ y : F, ‖(c - A.adjoint y).snd‖ < (c - A.adjoint y).fst) :
    (ProperCone.secondOrderCone E).dualOptVal A b c =
      (ProperCone.secondOrderCone E).primalOptVal A b c :=
  conic_strongDuality_of_dualSlater (hasSocpDualSlater_iff.mpr hD)

/-- **SOCP complementary slackness equivalence**: `(x, y)` is primal–dual optimal with zero
duality gap on `ProperCone.secondOrderCone E` iff `‖x.snd‖ ≤ x.fst`, `A x = b`,
`‖(c - A* y).snd‖ ≤ (c - A* y).fst`, and `⟨x, c - A* y⟩ = 0`. -/
theorem socp_complementarySlackness_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : WithLp 2 (ℝ × E) →L[ℝ] F} {b : F} {c x : WithLp 2 (ℝ × E)} {y : F} :
    ((ProperCone.secondOrderCone E).IsPrimalOptimal A b c x ∧
        (ProperCone.secondOrderCone E).IsDualOptimal A b c y ∧
        (ProperCone.secondOrderCone E).primalOptVal A b c =
          (ProperCone.secondOrderCone E).dualOptVal A b c) ↔
      (‖x.snd‖ ≤ x.fst ∧ A x = b ∧
        ‖(c - A.adjoint y).snd‖ ≤ (c - A.adjoint y).fst ∧
        inner ℝ x (c - A.adjoint y) = 0) := by
  rw [conic_complementarySlackness_iff, ProperCone.mem_primalFeasible_iff,
    ProperCone.mem_secondOrderCone_iff, mem_socpDualFeasible_iff]
  tauto

/-- **SDP primal Slater strong duality**: on `ProperCone.psdCone n` with `FiniteDimensional ℝ F`,
existence of `X ≻ 0` with `A X = b` implies zero duality gap. -/
theorem sdp_strongDuality_of_slater {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hP : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b) :
    (ProperCone.psdCone n).dualOptVal A b C = (ProperCone.psdCone n).primalOptVal A b C :=
  conic_strongDuality_of_slater (ProperCone.hasPrimalSlater_psdCone_iff.mpr hP)

/-- **SDP dual Slater strong duality**: on `ProperCone.psdCone n`, existence of `y : F` with
`C - A* y ≻ 0` implies zero duality gap. -/
theorem sdp_strongDuality_of_dualSlater {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hD : ∃ y : F, (C - A.adjoint y).toMatrix.PosDef) :
    (ProperCone.psdCone n).dualOptVal A b C = (ProperCone.psdCone n).primalOptVal A b C :=
  conic_strongDuality_of_dualSlater (ProperCone.hasDualSlater_psdCone_iff.mpr hD)

/-- **SDP complementary slackness with matrix product `X * S = 0`**: on `ProperCone.psdCone n`,
`(X, y)` is primal–dual optimal with zero duality gap iff `X ⪰ 0`, `A X = b`, `C - A* y ⪰ 0`,
and `X.toMatrix * (C - A.adjoint y).toMatrix = 0`. -/
theorem sdp_complementarySlackness_iff {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n} {y : F} :
    ((ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
        (ProperCone.psdCone n).IsDualOptimal A b C y ∧
        (ProperCone.psdCone n).primalOptVal A b C =
          (ProperCone.psdCone n).dualOptVal A b C) ↔
      (X.toMatrix.PosSemidef ∧ A X = b ∧ (C - A.adjoint y).toMatrix.PosSemidef ∧
        X.toMatrix * (C - A.adjoint y).toMatrix = 0) :=
  ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff

/-- **Combined Slater SDP KKT theorem**: when `F` is finite-dimensional and both primal and dual
SDP Slater conditions hold, the common optimal value is finite and attained by `(X*, y*)` with
`X*.toMatrix * (C - A.adjoint y*).toMatrix = 0`. -/
theorem sdp_kkt_of_slater {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hP : ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b)
    (hD : ∃ y : F, (C - A.adjoint y).toMatrix.PosDef) :
    ⊥ < (ProperCone.psdCone n).dualOptVal A b C ∧
      (ProperCone.psdCone n).dualOptVal A b C = (ProperCone.psdCone n).primalOptVal A b C ∧
      (ProperCone.psdCone n).primalOptVal A b C < ⊤ ∧
      ∃ X y, (ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
        (ProperCone.psdCone n).IsDualOptimal A b C y ∧
        X.toMatrix * (C - A.adjoint y).toMatrix = 0 := by
  obtain ⟨hbot, heq, htop, X, y, hxOpt, hyOpt, _⟩ :=
    conic_kkt_of_slater (ProperCone.hasPrimalSlater_psdCone_iff.mpr hP)
      (ProperCone.hasDualSlater_psdCone_iff.mpr hD)
  have hmul := (sdp_complementarySlackness_iff.mp ⟨hxOpt, hyOpt, heq.symm⟩).2.2.2
  exact ⟨hbot, heq, htop, X, y, hxOpt, hyOpt, hmul⟩

end SocpAndSdpSpecializations

/-! ### 4. Concrete `2 × 2` SDP non-attainment and duality-gap counterexamples -/

section SdpFinTwoCounterexamples

private lemma dotProduct_toMatrix_fin2_mulVec (X : Matrix.SymmFrobenius (Fin 2)) (v : Fin 2 → ℝ) :
    v ⬝ᵥ X.toMatrix.mulVec v =
      X.toMatrix 0 0 * v 0 ^ 2 + 2 * X.toMatrix 0 1 * v 0 * v 1 +
        X.toMatrix 1 1 * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, X.toMatrix_apply_comm 1 0]
  ring

private lemma mul_dotProduct_toMatrix_fin2_mulVec (X : Matrix.SymmFrobenius (Fin 2))
    (v : Fin 2 → ℝ) :
    X.toMatrix 0 0 * (v ⬝ᵥ X.toMatrix.mulVec v) =
      (X.toMatrix 0 0 * v 0 + X.toMatrix 0 1 * v 1) ^ 2 +
        (X.toMatrix 0 0 * X.toMatrix 1 1 - X.toMatrix 0 1 ^ 2) * v 1 ^ 2 := by
  rw [dotProduct_toMatrix_fin2_mulVec]
  ring

private lemma posSemidef_toMatrix_fin2_iff (X : Matrix.SymmFrobenius (Fin 2)) :
    X.toMatrix.PosSemidef ↔
      0 ≤ X.toMatrix 0 0 ∧ 0 ≤ X.toMatrix 1 1 ∧
        X.toMatrix 0 1 ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
  refine ⟨fun hX ↦ ?_, fun ⟨h00, h11, hdet⟩ ↦ ?_⟩
  · have h0 : 0 ≤ X.toMatrix 0 0 := by
      have hq := hX.dotProduct_mulVec_nonneg (![1, 0] : Fin 2 → ℝ)
      rw [star_trivial, dotProduct_toMatrix_fin2_mulVec] at hq
      simpa using hq
    have h1 : 0 ≤ X.toMatrix 1 1 := by
      have hq := hX.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
      rw [star_trivial, dotProduct_toMatrix_fin2_mulVec] at hq
      simpa using hq
    have hd : X.toMatrix 0 1 ^ 2 ≤ X.toMatrix 0 0 * X.toMatrix 1 1 := by
      rcases eq_or_lt_of_le h0 with h0_eq | h0_pos
      · by_cases hb : X.toMatrix 0 1 = 0
        · rw [hb, ← h0_eq]; norm_num
        · exfalso
          let t : ℝ := -(X.toMatrix 1 1 + 1) / (2 * X.toMatrix 0 1)
          have hq := hX.dotProduct_mulVec_nonneg (![t, 1] : Fin 2 → ℝ)
          rw [star_trivial, dotProduct_toMatrix_fin2_mulVec, ← h0_eq] at hq
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            zero_mul, zero_add, mul_one, one_pow] at hq
          have hmul : 2 * X.toMatrix 0 1 * t = -(X.toMatrix 1 1 + 1) := by
            dsimp [t]; field_simp
          linarith
      · have hq := hX.dotProduct_mulVec_nonneg (![X.toMatrix 0 1, -X.toMatrix 0 0] : Fin 2 → ℝ)
        rw [star_trivial, dotProduct_toMatrix_fin2_mulVec] at hq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq
        have hid : X.toMatrix 0 0 * X.toMatrix 0 1 ^ 2 +
            2 * X.toMatrix 0 1 * X.toMatrix 0 1 * (-X.toMatrix 0 0) +
            X.toMatrix 1 1 * (-X.toMatrix 0 0) ^ 2 =
            X.toMatrix 0 0 * (X.toMatrix 0 0 * X.toMatrix 1 1 - X.toMatrix 0 1 ^ 2) := by ring
        rw [hid] at hq
        nlinarith
    exact ⟨h0, h1, hd⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg X.isHermitian_toMatrix fun v ↦ ?_
    rw [star_trivial]
    rcases eq_or_lt_of_le h00 with h00_eq | h00_pos
    · have hb0 : X.toMatrix 0 1 = 0 := by nlinarith [hdet, sq_nonneg (X.toMatrix 0 1)]
      rw [dotProduct_toMatrix_fin2_mulVec, ← h00_eq, hb0]
      nlinarith [h11, sq_nonneg (v 1)]
    · have hid := mul_dotProduct_toMatrix_fin2_mulVec X v
      nlinarith [hdet, hid,
        sq_nonneg (X.toMatrix 0 0 * v 0 + X.toMatrix 0 1 * v 1), sq_nonneg (v 1)]

private lemma posDef_toMatrix_fin2_of_sylvester (X : Matrix.SymmFrobenius (Fin 2))
    (h00 : 0 < X.toMatrix 0 0)
    (hdet : X.toMatrix 0 1 ^ 2 < X.toMatrix 0 0 * X.toMatrix 1 1) :
    X.toMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos X.isHermitian_toMatrix fun v hv ↦ ?_
  rw [star_trivial]
  have hid := mul_dotProduct_toMatrix_fin2_mulVec X v
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [h0, hv1])
    have hv0_sq : 0 < v 0 ^ 2 := sq_pos_iff.mpr hv0
    rw [dotProduct_toMatrix_fin2_mulVec, hv1]
    nlinarith
  · have hv1_sq : 0 < v 1 ^ 2 := sq_pos_iff.mpr hv1
    nlinarith [sq_nonneg (X.toMatrix 0 0 * v 0 + X.toMatrix 0 1 * v 1)]

/-- Single-constraint `2 × 2` SDP operator `A(X) = ⟪E₀₁ + E₁₀, X⟫ = 2 X₀₁` on
`Matrix.SymmFrobenius (Fin 2)` for the primal-Slater, primal-unattained SDP witness. -/
@[expose] noncomputable def sdpFin2PrimalUnattainedOp : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (Matrix.SymmFrobenius.symmSingle 0 1)

/-- Definitional formula for `sdpFin2PrimalUnattainedOp`. -/
lemma sdpFin2PrimalUnattainedOp_def :
    sdpFin2PrimalUnattainedOp = innerSL ℝ (Matrix.SymmFrobenius.symmSingle 0 1) := rfl

/-- Evaluation formula `sdpFin2PrimalUnattainedOp X = 2 * X.toMatrix 0 1`. -/
@[simp, grind =]
theorem sdpFin2PrimalUnattainedOp_apply (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpFin2PrimalUnattainedOp X = 2 * X.toMatrix 0 1 := by
  rw [sdpFin2PrimalUnattainedOp_def, innerSL_apply_apply]
  exact Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1) X

/-- Hilbert adjoint of `sdpFin2PrimalUnattainedOp`: `A*(y) = y • symmSingle 0 1`. -/
@[simp, grind =]
theorem adjoint_sdpFin2PrimalUnattainedOp_apply (y : ℝ) :
    sdpFin2PrimalUnattainedOp.adjoint y = y • Matrix.SymmFrobenius.symmSingle 0 1 := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, RCLike.inner_apply,
    RCLike.conj_to_real, sdpFin2PrimalUnattainedOp_apply,
    Matrix.SymmFrobenius.inner_symmSingle_right_of_ne (by decide : (0 : Fin 2) ≠ 1)]

/-- Cost matrix `C = E₀₀` (`Matrix.SymmFrobenius.symmSingle 0 0`) in `Matrix.SymmFrobenius (Fin 2)`
for the primal-unattained `2 × 2` SDP witness. -/
@[expose] noncomputable def sdpFin2PrimalUnattainedCost : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 0

/-- Definitional formula for `sdpFin2PrimalUnattainedCost`. -/
lemma sdpFin2PrimalUnattainedCost_def :
    sdpFin2PrimalUnattainedCost = Matrix.SymmFrobenius.symmSingle 0 0 := rfl

/-- Primal Slater strict feasibility holds for
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, 2)` via the positive definite matrix
`[[2, 1], [1, 1]]`. -/
theorem hasPrimalSlater_sdpFin2PrimalUnattained :
    (ProperCone.psdCone (Fin 2)).HasPrimalSlater sdpFin2PrimalUnattainedOp 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  let X₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm M hM
  rw [ProperCone.hasPrimalSlater_psdCone_iff]
  refine ⟨X₀, posDef_toMatrix_fin2_of_sylvester X₀ ?_ ?_, ?_⟩
  · simp [X₀, M]
  · simp [X₀, M]
  · simp [X₀, M]

/-- The dual feasible set of
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, sdpFin2PrimalUnattainedCost)` is `{0}`. -/
theorem dualFeasible_sdpFin2PrimalUnattained :
    (ProperCone.psdCone (Fin 2)).dualFeasible
      sdpFin2PrimalUnattainedOp sdpFin2PrimalUnattainedCost = {0} := by
  ext y
  rw [ProperCone.mem_dualFeasible_psdCone_iff, posSemidef_toMatrix_fin2_iff,
    Set.mem_singleton_iff, sdpFin2PrimalUnattainedCost_def, adjoint_sdpFin2PrimalUnattainedOp_apply]
  simp only [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Fin.isValue, true_and, or_self, ↓reduceIte,
    mul_one, one_ne_zero, and_false, mul_zero, sub_zero, zero_ne_one, and_true,
    or_false, sub_self, zero_sub, le_refl]
  exact ⟨fun ⟨_, h⟩ ↦ by nlinarith [h, sq_nonneg y], fun hy ↦ by rw [hy]; norm_num⟩

/-- Dual Slater strict feasibility fails for
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, sdpFin2PrimalUnattainedCost)`. -/
theorem not_hasDualSlater_sdpFin2PrimalUnattained :
    ¬ (ProperCone.psdCone (Fin 2)).HasDualSlater
      sdpFin2PrimalUnattainedOp sdpFin2PrimalUnattainedCost := by
  rintro ⟨y, hy⟩
  have hy0 : y = 0 := by
    have hmem : y ∈ (ProperCone.psdCone (Fin 2)).dualFeasible
        sdpFin2PrimalUnattainedOp sdpFin2PrimalUnattainedCost :=
      ProperCone.mem_dualFeasible_iff.mpr (interior_subset hy)
    rwa [dualFeasible_sdpFin2PrimalUnattained, Set.mem_singleton_iff] at hmem
  rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff] at hy
  have h11 := hy.dotProduct_mulVec_pos (show (![0, 1] : Fin 2 → ℝ) ≠ 0 by
    intro h0; exact one_ne_zero (congrFun h0 1))
  rw [star_trivial, dotProduct_toMatrix_fin2_mulVec, hy0, map_zero, sub_zero,
    sdpFin2PrimalUnattainedCost_def] at h11
  simp [Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h11

/-- The dual optimal value of
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, 2, sdpFin2PrimalUnattainedCost)` is `0`. -/
theorem dualOptVal_sdpFin2PrimalUnattained :
    (ProperCone.psdCone (Fin 2)).dualOptVal
      sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost = 0 := by
  have hopt : (ProperCone.psdCone (Fin 2)).IsDualOptimal
      sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost 0 := by
    rw [ProperCone.isDualOptimal_iff, dualFeasible_sdpFin2PrimalUnattained]
    exact ⟨Set.mem_singleton 0, fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]⟩
  rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hopt).2, inner_zero_right, EReal.coe_zero]

/-- By primal Slater strong duality, the primal optimal value of
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, 2, sdpFin2PrimalUnattainedCost)` is `0`. -/
theorem primalOptVal_sdpFin2PrimalUnattained :
    (ProperCone.psdCone (Fin 2)).primalOptVal
      sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost = 0 := by
  rw [← hasPrimalSlater_sdpFin2PrimalUnattained.dualOptVal_eq_primalOptVal,
    dualOptVal_sdpFin2PrimalUnattained]

/-- No primal feasible symmetric matrix attains the primal infimum `0` of
`(psdCone (Fin 2), sdpFin2PrimalUnattainedOp, 2, sdpFin2PrimalUnattainedCost)`. -/
theorem not_exists_isPrimalOptimal_sdpFin2PrimalUnattained :
    ¬ ∃ X, (ProperCone.psdCone (Fin 2)).IsPrimalOptimal
      sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost X := by
  rintro ⟨X, hXOpt⟩
  obtain ⟨hX_feas, hp⟩ := ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hXOpt
  rw [primalOptVal_sdpFin2PrimalUnattained] at hp
  have h00_eq : X.toMatrix 0 0 = 0 := by
    have hinner : inner ℝ sdpFin2PrimalUnattainedCost X = 0 :=
      EReal.coe_eq_coe_iff.mp (hp.symm.trans EReal.coe_zero.symm)
    rwa [sdpFin2PrimalUnattainedCost_def,
      Matrix.SymmFrobenius.inner_symmSingle_self_left] at hinner
  obtain ⟨hXpsd, hAX⟩ := ProperCone.mem_primalFeasible_iff.mp hX_feas
  rw [ProperCone.mem_psdCone_iff, posSemidef_toMatrix_fin2_iff] at hXpsd
  rw [sdpFin2PrimalUnattainedOp_apply] at hAX
  nlinarith [hXpsd.2.2]

/-- Two-constraint diagonal `2 × 2` SDP operator `A(X) = (X₀₀, X₁₁)` on
`Matrix.SymmFrobenius (Fin 2)` for the dual-Slater, dual-unattained SDP witness. -/
@[expose] noncomputable def sdpFin2DualUnattainedOp :
    Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun X := !₂[inner ℝ (Matrix.SymmFrobenius.symmSingle 0 0) X,
    inner ℝ (Matrix.SymmFrobenius.symmSingle 1 1) X]
  map_add' X₁ X₂ := by ext i; fin_cases i <;> simp [inner_add_right]
  map_smul' r X := by ext i; fin_cases i <;> simp [inner_smul_right]
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop

/-- Definitional formula for `sdpFin2DualUnattainedOp`. -/
lemma sdpFin2DualUnattainedOp_def (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpFin2DualUnattainedOp X =
      !₂[inner ℝ (Matrix.SymmFrobenius.symmSingle 0 0) X,
        inner ℝ (Matrix.SymmFrobenius.symmSingle 1 1) X] := rfl

/-- Evaluation formula `sdpFin2DualUnattainedOp X = !₂[X.toMatrix 0 0, X.toMatrix 1 1]`. -/
@[simp, grind =]
theorem sdpFin2DualUnattainedOp_apply (X : Matrix.SymmFrobenius (Fin 2)) :
    sdpFin2DualUnattainedOp X = !₂[X.toMatrix 0 0, X.toMatrix 1 1] := by
  ext i
  fin_cases i <;> simp [sdpFin2DualUnattainedOp_def]

/-- Hilbert adjoint of `sdpFin2DualUnattainedOp`:
`A*(y) = y₀ • symmSingle 0 0 + y₁ • symmSingle 1 1`. -/
@[simp, grind =]
theorem adjoint_sdpFin2DualUnattainedOp_apply (y : EuclideanSpace ℝ (Fin 2)) :
    sdpFin2DualUnattainedOp.adjoint y =
      y.ofLp 0 • Matrix.SymmFrobenius.symmSingle 0 0 +
        y.ofLp 1 • Matrix.SymmFrobenius.symmSingle 1 1 := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two,
    inner_add_right, inner_smul_right, inner_smul_right]
  simp [sdpFin2DualUnattainedOp_apply, RCLike.inner_apply]

/-- Right-hand side `b = (1, 0)` in `EuclideanSpace ℝ (Fin 2)` for the dual-unattained `2 × 2`
SDP witness. -/
@[expose] noncomputable def sdpFin2DualUnattainedRhs : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Definitional formula for `sdpFin2DualUnattainedRhs`. -/
lemma sdpFin2DualUnattainedRhs_def : sdpFin2DualUnattainedRhs = !₂[1, 0] := rfl

/-- Cost matrix `C = symmSingle 0 1` (`[[0, 1], [1, 0]]`) in `Matrix.SymmFrobenius (Fin 2)` for
the dual-unattained `2 × 2` SDP witness. -/
@[expose] noncomputable def sdpFin2DualUnattainedCost : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.symmSingle 0 1

/-- Definitional formula for `sdpFin2DualUnattainedCost`. -/
lemma sdpFin2DualUnattainedCost_def :
    sdpFin2DualUnattainedCost = Matrix.SymmFrobenius.symmSingle 0 1 := rfl

/-- Dual Slater strict feasibility holds for
`(psdCone (Fin 2), sdpFin2DualUnattainedOp, sdpFin2DualUnattainedCost)` via `y = (-2, -2)`, giving
positive definite slack `[[2, 1], [1, 2]]`. -/
theorem hasDualSlater_sdpFin2DualUnattained :
    (ProperCone.psdCone (Fin 2)).HasDualSlater
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedCost := by
  rw [ProperCone.hasDualSlater_psdCone_iff]
  refine ⟨!₂[-2, -2], posDef_toMatrix_fin2_of_sylvester _ ?_ ?_⟩
  · simp [sdpFin2DualUnattainedCost_def, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  · simp only [sdpFin2DualUnattainedCost_def, adjoint_sdpFin2DualUnattainedOp_apply, map_sub,
      map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_ne_one, and_false, or_self,
      ↓reduceIte, mul_one, mul_zero, add_zero, one_ne_zero, and_true, zero_add, sub_zero]
    norm_num

/-- Primal Slater strict feasibility fails for
`(psdCone (Fin 2), sdpFin2DualUnattainedOp, sdpFin2DualUnattainedRhs)` because `A(X) = b` forces
`X₁₁ = 0`. -/
theorem not_hasPrimalSlater_sdpFin2DualUnattained :
    ¬ (ProperCone.psdCone (Fin 2)).HasPrimalSlater
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs := by
  rintro ⟨X, hXint, hAX⟩
  rw [ProperCone.mem_interior_psdCone_iff] at hXint
  have h11 : X.toMatrix 1 1 = 0 := by
    simpa [sdpFin2DualUnattainedOp_apply, sdpFin2DualUnattainedRhs_def] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hAX
  have hpos := hXint.dotProduct_mulVec_pos (show (![0, 1] : Fin 2 → ℝ) ≠ 0 by
    intro h0; exact one_ne_zero (congrFun h0 1))
  rw [star_trivial, dotProduct_toMatrix_fin2_mulVec, h11] at hpos
  simp at hpos

/-- The primal optimal value of
`(psdCone (Fin 2), sdpFin2DualUnattainedOp, sdpFin2DualUnattainedRhs, sdpFin2DualUnattainedCost)` is
`0`, attained at `E₀₀ = [[1, 0], [0, 0]]`. -/
theorem primalOptVal_sdpFin2DualUnattained :
    (ProperCone.psdCone (Fin 2)).primalOptVal
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost = 0 := by
  have hE00_feas : Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ∈
      (ProperCone.psdCone (Fin 2)).primalFeasible
        sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs := by
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_⟩
    ext i; fin_cases i <;> simp [sdpFin2DualUnattainedRhs_def,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  have hopt : (ProperCone.psdCone (Fin 2)).IsPrimalOptimal
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost
      (Matrix.SymmFrobenius.symmSingle 0 0) := by
    refine ⟨hE00_feas, fun X hX ↦ ?_⟩
    obtain ⟨hXpsd, hAX⟩ := ProperCone.mem_primalFeasible_iff.mp hX
    rw [ProperCone.mem_psdCone_iff, posSemidef_toMatrix_fin2_iff] at hXpsd
    have h00 : X.toMatrix 0 0 = 1 := by
      simpa [sdpFin2DualUnattainedOp_apply, sdpFin2DualUnattainedRhs_def] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hAX
    have h11 : X.toMatrix 1 1 = 0 := by
      simpa [sdpFin2DualUnattainedOp_apply, sdpFin2DualUnattainedRhs_def] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hAX
    have h01 : X.toMatrix 0 1 = 0 := by
      nlinarith [hXpsd.2.2, h00, h11, sq_nonneg (X.toMatrix 0 1)]
    rw [sdpFin2DualUnattainedCost_def,
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, h01]
    simp
  rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hopt).2, sdpFin2DualUnattainedCost_def,
    Matrix.SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
  simp

/-- By dual Slater strong duality, the dual optimal value of
`(psdCone (Fin 2), sdpFin2DualUnattainedOp, sdpFin2DualUnattainedRhs, sdpFin2DualUnattainedCost)` is
`0`. -/
theorem dualOptVal_sdpFin2DualUnattained :
    (ProperCone.psdCone (Fin 2)).dualOptVal
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost = 0 := by
  rw [hasDualSlater_sdpFin2DualUnattained.dualOptVal_eq_primalOptVal,
    primalOptVal_sdpFin2DualUnattained]

/-- No dual feasible multiplier attains the dual supremum `0` of
`(psdCone (Fin 2), sdpFin2DualUnattainedOp, sdpFin2DualUnattainedRhs,
  sdpFin2DualUnattainedCost)`. -/
theorem not_exists_isDualOptimal_sdpFin2DualUnattained :
    ¬ ∃ y, (ProperCone.psdCone (Fin 2)).IsDualOptimal
      sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost y := by
  rintro ⟨y, hyOpt⟩
  obtain ⟨hy_feas, hd⟩ := ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hyOpt
  rw [dualOptVal_sdpFin2DualUnattained] at hd
  have hy0 : y.ofLp 0 = 0 := by
    have hinner : inner ℝ sdpFin2DualUnattainedRhs y = 0 :=
      EReal.coe_eq_coe_iff.mp (hd.symm.trans EReal.coe_zero.symm)
    simpa [sdpFin2DualUnattainedRhs_def, PiLp.inner_apply, Fin.sum_univ_two] using hinner
  rw [ProperCone.mem_dualFeasible_psdCone_iff, posSemidef_toMatrix_fin2_iff,
    sdpFin2DualUnattainedCost_def, adjoint_sdpFin2DualUnattainedOp_apply] at hy_feas
  simp only [map_sub, map_add, map_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Fin.isValue, or_self,
    ↓reduceIte, mul_one, zero_ne_one, and_false, or_false, mul_zero, add_zero, zero_sub,
    one_ne_zero, and_true, zero_add, sub_zero, hy0] at hy_feas
  linarith [hy_feas.2.2]

/-- **Sharpness of Slater regularity in semidefinite programming**: exhibits concrete finite
semidefinite programs demonstrating:
1. Primal Slater without dual Slater (`2 × 2` SDP): `p* = d* = 0` with unattained primal infimum.
2. Dual Slater without primal Slater (`2 × 2` SDP): `p* = d* = 0` with unattained dual supremum.
3. Failure of both Slater conditions (`3 × 3` SDP): strictly positive finite duality gap
   `d* = 0 < 1 = p*`. -/
private theorem exists_sdp_slater_gap_and_unattained_witnesses :
    ((ProperCone.psdCone (Fin 2)).HasPrimalSlater sdpFin2PrimalUnattainedOp 2 ∧
        ¬ (ProperCone.psdCone (Fin 2)).HasDualSlater
          sdpFin2PrimalUnattainedOp sdpFin2PrimalUnattainedCost ∧
        (ProperCone.psdCone (Fin 2)).primalOptVal
          sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost = 0 ∧
        (ProperCone.psdCone (Fin 2)).dualOptVal
          sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost = 0 ∧
        ¬ ∃ X, (ProperCone.psdCone (Fin 2)).IsPrimalOptimal
          sdpFin2PrimalUnattainedOp 2 sdpFin2PrimalUnattainedCost X) ∧
      ((ProperCone.psdCone (Fin 2)).HasDualSlater
          sdpFin2DualUnattainedOp sdpFin2DualUnattainedCost ∧
        ¬ (ProperCone.psdCone (Fin 2)).HasPrimalSlater
          sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs ∧
        (ProperCone.psdCone (Fin 2)).primalOptVal
          sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost = 0 ∧
        (ProperCone.psdCone (Fin 2)).dualOptVal
          sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost = 0 ∧
        ¬ ∃ y, (ProperCone.psdCone (Fin 2)).IsDualOptimal
          sdpFin2DualUnattainedOp sdpFin2DualUnattainedRhs sdpFin2DualUnattainedCost y) ∧
      (¬ (ProperCone.psdCone (Fin 3)).HasPrimalSlater ProperCone.sdpGapOp ProperCone.sdpGapRhs ∧
        ¬ (ProperCone.psdCone (Fin 3)).HasDualSlater ProperCone.sdpGapOp ProperCone.sdpGapCost ∧
        (ProperCone.psdCone (Fin 3)).dualOptVal
          ProperCone.sdpGapOp ProperCone.sdpGapRhs ProperCone.sdpGapCost <
          (ProperCone.psdCone (Fin 3)).primalOptVal
            ProperCone.sdpGapOp ProperCone.sdpGapRhs ProperCone.sdpGapCost) :=
  ⟨⟨hasPrimalSlater_sdpFin2PrimalUnattained, not_hasDualSlater_sdpFin2PrimalUnattained,
      primalOptVal_sdpFin2PrimalUnattained, dualOptVal_sdpFin2PrimalUnattained,
      not_exists_isPrimalOptimal_sdpFin2PrimalUnattained⟩,
    ⟨hasDualSlater_sdpFin2DualUnattained, not_hasPrimalSlater_sdpFin2DualUnattained,
      primalOptVal_sdpFin2DualUnattained, dualOptVal_sdpFin2DualUnattained,
      not_exists_isDualOptimal_sdpFin2DualUnattained⟩,
    ⟨ProperCone.not_hasPrimalSlater_sdpGap, ProperCone.not_hasDualSlater_sdpGap,
      ProperCone.dualOptVal_lt_primalOptVal_sdpGap⟩⟩

end SdpFinTwoCounterexamples

end PaperLib.Optimization.ConicDualityToolkit
