/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.DCProgramming.Basic
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import PaperLib.Optimization.Nonconvex.DirectionalStationarity
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Boosted Difference-of-Convex Algorithm (BDCA): Program, Optimality, and Descent Direction

Program specification, first-order necessary optimality conditions, subproblem minimization,
Armijo-type backtracking steps, and descent-direction analysis for the Boosted Difference-of-Convex
Algorithm (BDCA) minimizing $g(x) \mathbin{\dot{-}} h(x)$ on a complete real Hilbert space $H$.

In `namespace PaperLib.Optimization`:

## Main definitions

- `PaperLib.Optimization.BDCAProgram`: BDCA program carrier with strong convexity modulus $\rho > 0$
  and open $C^1$ domain $U$, with `PaperLib.Optimization.BDCAProgram.obj`,
  `PaperLib.Optimization.BDCAProgram.gradG`, `PaperLib.Optimization.BDCAProgram.toDCProgram`,
  `PaperLib.Optimization.BDCAProgram.ofRealH`, `PaperLib.Optimization.BDCAProgram.ofRealFinDim`, and
  `PaperLib.Optimization.BDCAProgram.subproblemMin`.
- `PaperLib.Optimization.IsArmijoBacktrack`, `PaperLib.Optimization.IsBDCAStep`,
  `PaperLib.Optimization.IsBDCASequence`: Armijo backtracking rule, single BDCA step, and infinite
  BDCA trajectories.

## Main results

- **Domain, regularity, and optimality**: `PaperLib.Optimization.BDCAProgram.dom_g_eq_U`,
  `PaperLib.Optimization.BDCAProgram.dom_h_eq_U`, `PaperLib.Optimization.BDCAProgram.convex_U`,
  `PaperLib.Optimization.BDCAProgram.hasGradientAt_g`,
  `PaperLib.Optimization.BDCAProgram.continuousOn_gradG`,
  `PaperLib.Optimization.BDCAProgram.subdifferential_g_eq_singleton`,
  `PaperLib.Optimization.BDCAProgram.first_order_necessary`,
  `PaperLib.Optimization.BDCAProgram.isDCStationary_iff`,
  `PaperLib.Optimization.BDCAProgram.isDCCritical_iff`.
- **Subproblem well-posedness**: `PaperLib.Optimization.BDCAProgram.existsUnique_subproblem_min`,
  `PaperLib.Optimization.BDCAProgram.isMinOn_subproblem_iff`,
  `PaperLib.Optimization.BDCAProgram.subproblemMin_mem_U`,
  `PaperLib.Optimization.BDCAProgram.gradG_subproblemMin`,
  `PaperLib.Optimization.BDCAProgram.subproblemMin_eq_iff`,
  `PaperLib.Optimization.BDCAProgram.isDCCritical_of_subproblemMin_eq`.
- **Descent direction and backtracking**: `PaperLib.Optimization.BDCAProgram.obj_subproblemMin_le`,
  `PaperLib.Optimization.BDCAProgram.toReal_obj_subproblemMin_le`,
  `PaperLib.Optimization.BDCAProgram.tendsto_rightDirectionalDeriv_obj`,
  `PaperLib.Optimization.BDCAProgram.rightDirectionalDeriv_le`,
  `PaperLib.Optimization.BDCAProgram.exists_pos_armijo_interval`,
  `PaperLib.Optimization.BDCAProgram.exists_backtrack_nat`,
  `PaperLib.Optimization.BDCAProgram.exists_armijoBacktrack`.

## References

- F. J. Aragón Artacho, R. M. T. Fleming, and P. T. Vuong, *Accelerating the DC algorithm for
  smooth functions*, Math. Program. (2017/2018), DOI: `10.1007/s10107-017-1180-1`.
- H. A. Le Thi and T. Pham Dinh, *DC programming and DCA: thirty years of developments*,
  Math. Program. (2018), DOI: `10.1007/s10107-018-1235-y`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, 1998,
  DOI: `10.1007/978-3-642-02431-3`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer, 2017, DOI: `10.1007/978-3-319-48311-5`.
-/

public section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open TauCeti (subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential IsStronglyConvexWith)
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Private Helpers -/

private lemma toReal_sub_toReal_of_ne {u v : EReal} (hub : u ≠ ⊥) (hut : u ≠ ⊤)
    (hvb : v ≠ ⊥) (hvt : v ≠ ⊤) : u - v = (((u.toReal - v.toReal : ℝ) : EReal)) := by
  conv_lhs => rw [← EReal.coe_toReal hut hub, ← EReal.coe_toReal hvt hvb]
  rw [← EReal.coe_sub]

private lemma strongConvexOn_sub_linear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U : Set H} {ρ : ℝ} {f : H → ℝ} (hf : StrongConvexOn U ρ f) (u : H) :
    StrongConvexOn U ρ (fun z ↦ f z - ⟪u, z⟫_ℝ) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy ha hb hab
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right] at h ⊢
  have hlin : a * ⟪u, x⟫_ℝ + b * ⟪u, y⟫_ℝ = ⟪u, a • x + b • y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [hlin]

/-! ### 2. BDCA Program Structure and Constructors -/

section BDCAProgramDef

/-- A Boosted Difference-of-Convex Algorithm (BDCA) program minimizing
$(g \mathbin{\dot{-}} h)(x)$ over a complete real Hilbert space $H$, where $g, h : H \to
\overline{\mathbb{R}}$ are $\rho$-strongly convex ($\rho > 0$) and never take $-\infty$, $g$ is
lower semicontinuous on $H$, $U \subseteq H$ is a nonempty open set with $\mathrm{dom}\,h \subseteq
U$, $\partial h(x) \ne \emptyset$ on $\mathrm{dom}\,h$, $g$ is finite and $C^1$ on $U$, and
$\inf_{z \in H} (g \mathbin{\dot{-}} h)(z) > -\infty$. -/
@[ext]
structure BDCAProgram (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  /-- First convex DC component $g : H \to \overline{\mathbb{R}}$. -/
  g : H → EReal
  /-- Second convex DC component $h : H \to \overline{\mathbb{R}}$. -/
  h : H → EReal
  /-- Open domain $U \subseteq H$ containing $\mathrm{dom}\,h$ on which $g$ is finite and $C^1$. -/
  U : Set H
  /-- Common strong-convexity modulus $\rho > 0$ of both $g$ and $h$. -/
  ρ : ℝ
  /-- Positivity of the strong-convexity modulus $\rho > 0$. -/
  ρ_pos : 0 < ρ
  /-- $\rho$-strong convexity of $g$ on $H$. -/
  strong_convex_g : IsStronglyConvexWith ρ g
  /-- $\rho$-strong convexity of $h$ on $H$. -/
  strong_convex_h : IsStronglyConvexWith ρ h
  /-- Lower finiteness of $g$ ($g(z) \ne -\infty$). -/
  g_ne_bot : ∀ z, g z ≠ ⊥
  /-- Lower finiteness of $h$ ($h(z) \ne -\infty$). -/
  h_ne_bot : ∀ z, h z ≠ ⊥
  /-- Lower semicontinuity of $g$ on $H$. -/
  g_lsc : LowerSemicontinuous g
  /-- Openness of the domain $U$. -/
  U_open : IsOpen U
  /-- Nonemptiness of the domain $U$. -/
  U_nonempty : U.Nonempty
  /-- Containment $\mathrm{dom}\,h \subseteq U$. -/
  dom_h_subset : {z | h z ≠ ⊤} ⊆ U
  /-- Nonemptiness of $\partial h(x)$ on $\mathrm{dom}\,h$. -/
  subdiff_h_nonempty : ∀ x, h x ≠ ⊤ → (subdifferential (innerₗ H) h x).Nonempty
  /-- Finiteness of $g$ on $U$. -/
  g_finite_on : ∀ x ∈ U, g x ≠ ⊤
  /-- Continuous Fréchet differentiability ($C^1$) of $g$ on $U$. -/
  g_c1_on : ContDiffOn ℝ 1 (fun z ↦ (g z).toReal) U
  /-- Lower boundedness $\inf_{z \in H} (g \mathbin{\dot{-}} h)(z) > -\infty$. -/
  iInf_ne_bot : (⨅ z : H, erealDcObj g h z) ≠ ⊥

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The domain-guarded DC objective $x \mapsto (g \mathbin{\dot{-}} h)(x)$ of a `BDCAProgram`. -/
@[expose] noncomputable def BDCAProgram.obj (P : BDCAProgram H) (x : H) : EReal :=
  erealDcObj P.g P.h x

/-- Definitional unfolding of `BDCAProgram.obj`. -/
theorem BDCAProgram.obj_def (P : BDCAProgram H) (x : H) : P.obj x = erealDcObj P.g P.h x := rfl

/-- Evaluation rule for `BDCAProgram.obj`. -/
@[grind =] theorem BDCAProgram.obj_apply (P : BDCAProgram H) (x : H) :
    P.obj x = erealDcObj P.g P.h x := rfl

/-- The Hilbert-space gradient $\nabla g(x)$ of the real representative of $P.g$ at $x$. -/
@[expose] noncomputable def BDCAProgram.gradG (P : BDCAProgram H) (x : H) : H :=
  gradient (fun z ↦ (P.g z).toReal) x

/-- Definitional unfolding of `BDCAProgram.gradG`. -/
theorem BDCAProgram.gradG_def (P : BDCAProgram H) (x : H) :
    P.gradG x = gradient (fun z ↦ (P.g z).toReal) x := rfl

/-- Forget strong convexity and openness to view a `BDCAProgram` as a `DCProgram`. -/
@[expose] def BDCAProgram.toDCProgram (P : BDCAProgram H) : DCProgram H where
  g := P.g
  h := P.h
  convex_epigraph_g := by exact P.strong_convex_g.convex_epigraph P.ρ_pos.le
  convex_epigraph_h := by exact P.strong_convex_h.convex_epigraph P.ρ_pos.le
  g_ne_bot := P.g_ne_bot
  h_ne_bot := P.h_ne_bot

/-- First component `g` of `P.toDCProgram`. -/
@[simp] theorem BDCAProgram.toDCProgram_g (P : BDCAProgram H) : P.toDCProgram.g = P.g := rfl

/-- Second component `h` of `P.toDCProgram`. -/
@[simp] theorem BDCAProgram.toDCProgram_h (P : BDCAProgram H) : P.toDCProgram.h = P.h := rfl

/-- Objective agreement between `P.toDCProgram` and `P`. -/
@[simp] theorem BDCAProgram.toDCProgram_obj (P : BDCAProgram H) (x : H) :
    P.toDCProgram.obj x = P.obj x := rfl

/-- Construct a `BDCAProgram` on `U = Set.univ` from globally real-valued $\rho$-strongly convex
functions $g_0, h_0 : H \to \mathbb{R}$ with $g_0 \in C^1(H)$, nonempty $\partial h_0(x)$,
and $g_0 - h_0$ bounded below. -/
@[expose] noncomputable def BDCAProgram.ofRealH (g₀ h₀ : H → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hg_sc : StrongConvexOn Set.univ ρ g₀) (hh_sc : StrongConvexOn Set.univ ρ h₀)
    (hg_c1 : ContDiff ℝ 1 g₀)
    (hh_subdiff : ∀ x : H, (subdifferential (innerₗ H) (fun z ↦ (h₀ z : EReal)) x).Nonempty)
    (hbdd : BddBelow (Set.range (g₀ - h₀))) : BDCAProgram H where
  g z := (g₀ z : EReal)
  h z := (h₀ z : EReal)
  U := Set.univ
  ρ := ρ
  ρ_pos := hρ
  strong_convex_g := by exact VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hg_sc
  strong_convex_h := by exact VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hh_sc
  g_ne_bot _ := by exact EReal.coe_ne_bot _
  h_ne_bot _ := by exact EReal.coe_ne_bot _
  g_lsc := by exact (continuous_coe_real_ereal.comp hg_c1.continuous).lowerSemicontinuous
  U_open := isOpen_univ
  U_nonempty := by exact Set.univ_nonempty
  dom_h_subset := by exact Set.subset_univ _
  subdiff_h_nonempty x _ := by exact hh_subdiff x
  g_finite_on _ _ := by exact EReal.coe_ne_top _
  g_c1_on := by simpa only [EReal.toReal_coe] using hg_c1.contDiffOn
  iInf_ne_bot := by
    obtain ⟨C, hC⟩ := hbdd
    have hle : (C : EReal) ≤
        ⨅ z : H, erealDcObj (fun w ↦ (g₀ w : EReal)) (fun w ↦ (h₀ w : EReal)) z :=
      le_iInf fun z ↦ by
        rw [erealDcObj_coe_coe, EReal.coe_le_coe_iff]
        exact hC ⟨z, rfl⟩
    exact ne_bot_of_gt ((EReal.bot_lt_coe C).trans_le hle)

section OfRealHSimp
variable (g₀ h₀ : H → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
  (hg_sc : StrongConvexOn Set.univ ρ g₀) (hh_sc : StrongConvexOn Set.univ ρ h₀)
  (hg_c1 : ContDiff ℝ 1 g₀)
  (hh_subdiff : ∀ x : H, (subdifferential (innerₗ H) (fun z ↦ (h₀ z : EReal)) x).Nonempty)
  (hbdd : BddBelow (Set.range (g₀ - h₀)))

/-- First component `g` of `BDCAProgram.ofRealH`. -/
@[simp] theorem BDCAProgram.ofRealH_g :
    (BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1 hh_subdiff hbdd).g =
      fun z ↦ (g₀ z : EReal) := rfl

/-- Second component `h` of `BDCAProgram.ofRealH`. -/
@[simp] theorem BDCAProgram.ofRealH_h :
    (BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1 hh_subdiff hbdd).h =
      fun z ↦ (h₀ z : EReal) := rfl

/-- Open domain `U` of `BDCAProgram.ofRealH`. -/
@[simp] theorem BDCAProgram.ofRealH_U :
    (BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1 hh_subdiff hbdd).U = Set.univ := rfl

/-- Strong-convexity modulus `ρ` of `BDCAProgram.ofRealH`. -/
@[simp] theorem BDCAProgram.ofRealH_ρ :
    (BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1 hh_subdiff hbdd).ρ = ρ := rfl

/-- Objective evaluation formula for `BDCAProgram.ofRealH`. -/
theorem BDCAProgram.ofRealH_obj (x : H) :
    (BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1 hh_subdiff hbdd).obj x =
      ((g₀ x - h₀ x : ℝ) : EReal) := by
  simp [BDCAProgram.obj_apply]

end OfRealHSimp

/-- Construct a `BDCAProgram` on a finite-dimensional real inner product space from globally
real-valued $\rho$-strongly convex functions $g_0, h_0 : H \to \mathbb{R}$ with $g_0 \in C^1(H)$
and $g_0 - h_0$ bounded below (nonemptiness of $\partial h_0$ is automatic). -/
@[expose] noncomputable def BDCAProgram.ofRealFinDim [FiniteDimensional ℝ H] (g₀ h₀ : H → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hg_sc : StrongConvexOn Set.univ ρ g₀)
    (hh_sc : StrongConvexOn Set.univ ρ h₀) (hg_c1 : ContDiff ℝ 1 g₀)
    (hbdd : BddBelow (Set.range (g₀ - h₀))) : BDCAProgram H :=
  BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1
    (fun _ ↦ by
      have hh_conv : ConvexOn ℝ Set.univ h₀ :=
        hh_sc.convexOn fun r ↦ mul_nonneg (div_nonneg hρ.le two_pos.le) (sq_nonneg r)
      have hh_cont : Continuous h₀ :=
        continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh_conv)
      exact nonempty_subdifferential_innerₗ_coe hh_conv hh_cont.continuousAt)
    hbdd

/-- Definitional reduction of `BDCAProgram.ofRealFinDim` to `BDCAProgram.ofRealH`. -/
theorem BDCAProgram.ofRealFinDim_eq [FiniteDimensional ℝ H] (g₀ h₀ : H → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hg_sc : StrongConvexOn Set.univ ρ g₀) (hh_sc : StrongConvexOn Set.univ ρ h₀)
    (hg_c1 : ContDiff ℝ 1 g₀) (hbdd : BddBelow (Set.range (g₀ - h₀))) :
    BDCAProgram.ofRealFinDim g₀ h₀ hρ hg_sc hh_sc hg_c1 hbdd =
      BDCAProgram.ofRealH g₀ h₀ hρ hg_sc hh_sc hg_c1
        (fun _ ↦ by
          have hh_conv : ConvexOn ℝ Set.univ h₀ :=
            hh_sc.convexOn fun r ↦ mul_nonneg (div_nonneg hρ.le two_pos.le) (sq_nonneg r)
          have hh_cont : Continuous h₀ :=
            continuousOn_univ.mp (ConvexOn.continuousOn isOpen_univ hh_conv)
          exact nonempty_subdifferential_innerₗ_coe hh_conv hh_cont.continuousAt)
        hbdd := rfl

end BDCAProgramDef

/-! ### 3. Automatic Domain, Regularity, and First-Order Necessary Conditions -/

section DomainAndOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : BDCAProgram H)

/-- Effective domain of `P.g` equals `P.U`: $U \subseteq \mathrm{dom}\,g \subseteq \mathrm{dom}\,h
\subseteq U$. -/
theorem BDCAProgram.dom_g_eq_U : {z | P.g z ≠ ⊤} = P.U :=
  Set.Subset.antisymm
    ((P.toDCProgram.dom_g_subset_dom_h_of_iInf_ne_bot P.iInf_ne_bot).trans P.dom_h_subset)
    fun z hz ↦ P.g_finite_on z hz

/-- Effective domain of `P.h` equals `P.U`. -/
theorem BDCAProgram.dom_h_eq_U : {z | P.h z ≠ ⊤} = P.U :=
  Set.Subset.antisymm P.dom_h_subset fun z hz ↦
    (P.toDCProgram.dom_g_subset_dom_h_of_iInf_ne_bot P.iInf_ne_bot) (P.g_finite_on z hz)

/-- Finiteness of `P.g x` is equivalent to membership `x ∈ P.U`. -/
theorem BDCAProgram.g_ne_top_iff {x : H} : P.g x ≠ ⊤ ↔ x ∈ P.U := by
  rw [← P.dom_g_eq_U, Set.mem_ofPred_eq]

/-- Finiteness of `P.h x` is equivalent to membership `x ∈ P.U`. -/
theorem BDCAProgram.h_ne_top_iff {x : H} : P.h x ≠ ⊤ ↔ x ∈ P.U := by
  rw [← P.dom_h_eq_U, Set.mem_ofPred_eq]

/-- Effective domain of the underlying `DCProgram` equals `P.U`. -/
theorem BDCAProgram.dom_eq_U : P.toDCProgram.dom = P.U := by
  rw [DCProgram.dom_eq_setOf_g_ne_top, P.toDCProgram_g, P.dom_g_eq_U]

/-- Convexity of the open domain `P.U`. -/
theorem BDCAProgram.convex_U : Convex ℝ P.U := by
  rw [← P.dom_g_eq_U]
  exact TauCeti.convex_setOf_ne_top (P.strong_convex_g.convex_epigraph P.ρ_pos.le)

/-- Real-valued $\rho$-strong convexity of $z \mapsto (P.g(z)).\mathrm{toReal}$ on `P.U`. -/
theorem BDCAProgram.strongConvexOn_g : StrongConvexOn P.U P.ρ (fun z ↦ (P.g z).toReal) := by
  rw [← P.dom_g_eq_U]
  exact (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn P.g_ne_bot).mp
    P.strong_convex_g

/-- Real-valued $\rho$-strong convexity of $z \mapsto (P.h(z)).\mathrm{toReal}$ on `P.U`. -/
theorem BDCAProgram.strongConvexOn_h : StrongConvexOn P.U P.ρ (fun z ↦ (P.h z).toReal) := by
  rw [← P.dom_h_eq_U]
  exact (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn P.h_ne_bot).mp
    P.strong_convex_h

/-- Real-valued convexity of $z \mapsto (P.g(z)).\mathrm{toReal}$ on `P.U`. -/
theorem BDCAProgram.convexOn_g : ConvexOn ℝ P.U (fun z ↦ (P.g z).toReal) :=
  P.strongConvexOn_g.convexOn fun r ↦ mul_nonneg (div_nonneg P.ρ_pos.le two_pos.le) (sq_nonneg r)

/-- Real-valued convexity of $z \mapsto (P.h(z)).\mathrm{toReal}$ on `P.U`. -/
theorem BDCAProgram.convexOn_h : ConvexOn ℝ P.U (fun z ↦ (P.h z).toReal) :=
  P.strongConvexOn_h.convexOn fun r ↦ mul_nonneg (div_nonneg P.ρ_pos.le two_pos.le) (sq_nonneg r)

/-- Membership $P.g \in \Gamma_0(H)$ (proper, lower semicontinuous, and convex). -/
theorem BDCAProgram.inGamma0_g : InGamma0 P.g :=
  ⟨⟨P.g_ne_bot, let ⟨x₀, hx₀⟩ := P.U_nonempty; ⟨x₀, P.g_finite_on x₀ hx₀⟩⟩,
    P.g_lsc, P.strong_convex_g.convex_epigraph P.ρ_pos.le⟩

/-- On `P.U`, `P.obj x` equals the coerced real difference `(P.g x).toReal - (P.h x).toReal`. -/
theorem BDCAProgram.obj_eq_coe_of_mem {x : H} (hx : x ∈ P.U) :
    P.obj x = (((P.g x).toReal - (P.h x).toReal : ℝ) : EReal) := by
  rw [BDCAProgram.obj_apply, erealDcObj_of_ne_top (P.g_ne_top_iff.mpr hx)]
  exact toReal_sub_toReal_of_ne (P.g_ne_bot x) (P.g_ne_top_iff.mpr hx)
    (P.h_ne_bot x) (P.h_ne_top_iff.mpr hx)

/-- Outside `P.U`, `P.obj x` equals $+\infty$. -/
theorem BDCAProgram.obj_eq_top_of_notMem {x : H} (hx : x ∉ P.U) : P.obj x = ⊤ := by
  rw [BDCAProgram.obj_apply, erealDcObj_eq_top_of_eq_top]
  exact not_not.mp ((P.g_ne_top_iff).not.mpr hx)

/-- On `P.U`, `(P.obj x).toReal` equals `(P.g x).toReal - (P.h x).toReal`. -/
theorem BDCAProgram.toReal_obj_of_mem {x : H} (hx : x ∈ P.U) :
    (P.obj x).toReal = (P.g x).toReal - (P.h x).toReal := by
  rw [P.obj_eq_coe_of_mem hx, EReal.toReal_coe]

/-- Everywhere on $H$, `(P.obj x).toReal` equals `(P.g x).toReal - (P.h x).toReal`. -/
theorem BDCAProgram.toReal_obj_eq_sub (x : H) :
    (P.obj x).toReal = (P.g x).toReal - (P.h x).toReal := by
  by_cases hx : x ∈ P.U
  · exact P.toReal_obj_of_mem hx
  · have hg : P.g x = ⊤ := not_not.mp ((P.g_ne_top_iff).not.mpr hx)
    have hh : P.h x = ⊤ := not_not.mp ((P.h_ne_top_iff).not.mpr hx)
    rw [P.obj_eq_top_of_notMem hx, hg, hh, EReal.toReal_top, sub_self]

/-- The global infimum $\inf_{z \in H} P.\mathrm{obj}(z)$ is strictly less than $+\infty$. -/
theorem BDCAProgram.iInf_ne_top : (⨅ z : H, P.obj z) ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := P.U_nonempty
  exact ne_top_of_le_ne_top (by rw [P.obj_eq_coe_of_mem hx₀]; exact EReal.coe_ne_top _)
    (iInf_le P.obj x₀)

/-- Real-valued lower bound `(⨅ z, P.obj z).toReal ≤ (P.obj x).toReal` for `x ∈ P.U`. -/
theorem BDCAProgram.iInf_toReal_le {x : H} (hx : x ∈ P.U) :
    (⨅ z : H, P.obj z).toReal ≤ (P.obj x).toReal := by
  have hx_top : P.obj x ≠ ⊤ := by rw [P.obj_eq_coe_of_mem hx]; exact EReal.coe_ne_top _
  have hx_bot : P.obj x ≠ ⊥ := by rw [P.obj_eq_coe_of_mem hx]; exact EReal.coe_ne_bot _
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal P.iInf_ne_top P.iInf_ne_bot,
    EReal.coe_toReal hx_top hx_bot]
  exact iInf_le P.obj x

/-- Fréchet gradient of $z \mapsto (P.g(z)).\mathrm{toReal}$ at any `x ∈ P.U`. -/
theorem BDCAProgram.hasGradientAt_g {x : H} (hx : x ∈ P.U) :
    HasGradientAt (fun z ↦ (P.g z).toReal) (P.gradG x) x :=
  ((P.g_c1_on.differentiableOn one_ne_zero).differentiableAt
    (P.U_open.mem_nhds hx)).hasGradientAt

/-- Continuity of `P.gradG` on the open domain `P.U`. -/
theorem BDCAProgram.continuousOn_gradG : ContinuousOn P.gradG P.U :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp_continuousOn
    (P.g_c1_on.continuousOn_fderiv_of_isOpen P.U_open le_rfl)

/-- Continuity of $z \mapsto (P.g(z)).\mathrm{toReal}$ at any `x ∈ P.U`. -/
theorem BDCAProgram.continuousAt_g_toReal {x : H} (hx : x ∈ P.U) :
    ContinuousAt (fun z ↦ (P.g z).toReal) x :=
  (P.hasGradientAt_g hx).continuousAt

/-- On `P.U`, the subdifferential $\partial P.g(x)$ reduces to the singleton `{P.gradG x}`. -/
theorem BDCAProgram.subdifferential_g_eq_singleton {x : H} (hx : x ∈ P.U) :
    subdifferential (innerₗ H) P.g x = {P.gradG x} :=
  subdifferential_innerₗ_eq_singleton_of_hasGradientAt
    (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hx P.g_finite_on
    (P.hasGradientAt_g hx)

/-- Lower semicontinuity of $z \mapsto (P.h(z)).\mathrm{toReal}$ at any `x ∈ P.U`. -/
theorem BDCAProgram.lowerSemicontinuousAt_h_toReal {x : H} (hx : x ∈ P.U) :
    LowerSemicontinuousAt (fun z ↦ (P.h z).toReal) x := by
  obtain ⟨v, hv⟩ := P.subdiff_h_nonempty x (P.h_ne_top_iff.mpr hx)
  intro y hy
  have hcont : ContinuousAt (fun z : H ↦ (P.h x).toReal + ⟪z - x, v⟫_ℝ) x := by fun_prop
  filter_upwards [P.U_open.mem_nhds hx, hcont.eventually (lt_mem_nhds (by simpa using hy))] with
    z hz hlt
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv
    (P.h_ne_top_iff.mpr hz)
  simp only [innerₗ_apply_apply] at hsub
  exact hlt.trans_le hsub

/-- In finite dimensions, continuity of $z \mapsto (P.h(z)).\mathrm{toReal}$ at any
`x ∈ P.U`. -/
theorem BDCAProgram.continuousAt_h_toReal [FiniteDimensional ℝ H] {x : H} (hx : x ∈ P.U) :
    ContinuousAt (fun z ↦ (P.h z).toReal) x :=
  (ConvexOn.continuousOn P.U_open P.convexOn_h).continuousAt (P.U_open.mem_nhds hx)

/-- **First-order necessary condition**: every global DC minimizer $x^\star$ of `P` lies in
`P.U` and satisfies $\partial h(x^\star) = \{\nabla g(x^\star)\}$. -/
theorem BDCAProgram.first_order_necessary {xstar : H} (hmin : IsDCMinimizer P.g P.h xstar) :
    xstar ∈ P.U ∧ subdifferential (innerₗ H) P.h xstar = {P.gradG xstar} := by
  have hxstar : xstar ∈ P.U := P.g_ne_top_iff.mp hmin.g_ne_top
  have hne := P.subdiff_h_nonempty xstar (P.h_ne_top_iff.mpr hxstar)
  refine ⟨hxstar, hmin.subdifferential_eq_singleton_of_hasGradientAt hne
    (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hxstar P.g_finite_on
    (P.hasGradientAt_g hxstar)⟩

/-- Characterization of DC stationarity for `P`: $x \in P.U$ and
$\partial h(x) = \{\nabla g(x)\}$. -/
theorem BDCAProgram.isDCStationary_iff {x : H} :
    IsDCStationary P.g P.h x ↔ x ∈ P.U ∧ subdifferential (innerₗ H) P.h x = {P.gradG x} := by
  constructor
  · intro hst
    obtain ⟨u, hu⟩ := hst.nonempty_subdifferential
    have hxU : x ∈ P.U := P.h_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
    exact ⟨hxU, (isDCStationary_iff_subdifferential_eq_singleton
      (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hxU P.g_finite_on
      (P.hasGradientAt_g hxU)).mp hst⟩
  · rintro ⟨hxU, heq⟩
    exact (isDCStationary_iff_subdifferential_eq_singleton
      (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hxU P.g_finite_on
      (P.hasGradientAt_g hxU)).mpr heq

/-- Characterization of DC criticality for `P`: $x \in P.U$ and
$\nabla g(x) \in \partial h(x)$. -/
theorem BDCAProgram.isDCCritical_iff {x : H} :
    IsDCCritical P.g P.h x ↔ x ∈ P.U ∧ P.gradG x ∈ subdifferential (innerₗ H) P.h x := by
  constructor
  · rintro ⟨v, hvg, hvh⟩
    have hxU : x ∈ P.U := P.g_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hvg)
    exact ⟨hxU, (isDCCritical_iff_grad_mem_subdifferential
      (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hxU P.g_finite_on
      (P.hasGradientAt_g hxU)).mp ⟨v, hvg, hvh⟩⟩
  · rintro ⟨hxU, hmem⟩
    exact (isDCCritical_iff_grad_mem_subdifferential
      (P.strong_convex_g.convex_epigraph P.ρ_pos.le) P.g_ne_bot P.U_open hxU P.g_finite_on
      (P.hasGradientAt_g hxU)).mpr hmem

end DomainAndOptimality

/-! ### 4. Subproblem Well-Posedness and BDCA Iteration -/

section SubproblemAndSteps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : BDCAProgram H)

private lemma subproblem_inGamma0 (u : H) :
    InGamma0 (fun z ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) := by
  have hbot : ∀ z : H, P.g z - (⟪u, z⟫_ℝ : EReal) ≠ ⊥ := fun z ↦ by
    induction hgz : P.g z with
    | bot => exact absurd hgz (P.g_ne_bot z)
    | top => simp [sub_eq_add_neg, ← EReal.coe_neg]
    | coe r => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _
  obtain ⟨x₀, hx₀⟩ := P.U_nonempty
  have hx₀_top : P.g x₀ - (⟪u, x₀⟫_ℝ : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal (P.g_finite_on x₀ hx₀) (P.g_ne_bot x₀), ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous (fun z : H ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) := by
    have h1 : (fun z : H ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) =
        fun z ↦ P.g z + ((-⟪u, z⟫_ℝ : ℝ) : EReal) := funext fun z ↦ by simp [sub_eq_add_neg]
    rw [h1]
    exact P.g_lsc.add' (continuous_coe_real_ereal.comp
      (continuous_const.inner continuous_id).neg).lowerSemicontinuous
      fun z ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (P.g_ne_bot z))
  have hconv : Convex ℝ {p : H × ℝ | P.g p.1 - (⟪u, p.1⟫_ℝ : EReal) ≤ p.2} := by
    have haff := (TauCeti.convex_epigraph_add_affine_iff (innerₗ H) (-u) 0).mpr
      (P.strong_convex_g.convex_epigraph P.ρ_pos.le)
    convert haff using 3 with p
    simp [innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]
  exact ⟨⟨hbot, x₀, hx₀_top⟩, hlsc, hconv⟩

private lemma subproblem_isCoercive (u : H) :
    VariationalAnalysis.IsCoercive (fun z ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  obtain ⟨x₀, hx₀⟩ := P.U_nonempty
  have hg₀_mem : P.gradG x₀ ∈ subdifferential (innerₗ H) P.g x₀ := by
    rw [P.subdifferential_g_eq_singleton hx₀]; exact mem_singleton _
  intro M
  let a : ℝ := ‖P.gradG x₀ - u‖
  let c₀ : ℝ := (P.g x₀).toReal - ⟪u, x₀⟫_ℝ
  let r₁ : ℝ := max 1 (max (2 * (a + 1) / P.ρ) (M - c₀))
  refine ⟨r₁ + ‖x₀‖, fun z hz ↦ ?_⟩
  by_cases hzU : z ∈ P.U
  · have hquad := P.strong_convex_g.toReal_add_inner_add_sq_le hg₀_mem (P.g_finite_on z hzU)
    have hcs : -a * ‖z - x₀‖ ≤ ⟪P.gradG x₀ - u, z - x₀⟫_ℝ := by
      simpa [a] using (abs_le.mp (abs_real_inner_le_norm (P.gradG x₀ - u) (z - x₀))).1
    have hdiff_ge : r₁ ≤ ‖z - x₀‖ := by
      have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
      linarith
    have hr₁_ge : 2 * (a + 1) / P.ρ ≤ ‖z - x₀‖ :=
      (le_trans (le_max_left _ _) (le_max_right 1 _)).trans hdiff_ge
    have hmul_ge : a + 1 ≤ P.ρ / 2 * ‖z - x₀‖ := by
      have h2 := (div_le_iff₀ P.ρ_pos).mp hr₁_ge
      nlinarith
    have hr₁_pos : 0 < ‖z - x₀‖ :=
      lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hdiff_ge)
    have hsq : 1 * ‖z - x₀‖ ≤ (P.ρ / 2 * ‖z - x₀‖ - a) * ‖z - x₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hr₁_pos.le
    have hM_le : M - c₀ ≤ ‖z - x₀‖ :=
      ((le_max_right _ _).trans (le_max_right 1 _)).trans hdiff_ge
    have hinner_split :
        ⟪P.gradG x₀ - u, z - x₀⟫_ℝ = ⟪z - x₀, P.gradG x₀⟫_ℝ - ⟪u, z⟫_ℝ + ⟪u, x₀⟫_ℝ := by
      have h1 : ⟪z - x₀, P.gradG x₀⟫_ℝ = ⟪P.gradG x₀, z⟫_ℝ - ⟪P.gradG x₀, x₀⟫_ℝ := by
        rw [inner_sub_left, real_inner_comm z, real_inner_comm x₀]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    rw [← EReal.coe_toReal (P.g_finite_on z hzU) (P.g_ne_bot z), ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    dsimp only [c₀] at hM_le
    nlinarith
  · have htop : P.g z = ⊤ := not_not.mp ((P.g_ne_top_iff).not.mpr hzU)
    rw [htop, EReal.top_sub_coe]
    exact le_top

/-- Existence and uniqueness of the BDCA convex subproblem minimizer for any tilt $u \in H$. -/
theorem BDCAProgram.existsUnique_subproblem_min (u : H) :
    ∃! y : H, IsMinOn (fun z ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) Set.univ y := by
  obtain ⟨y, hy⟩ := (subproblem_inGamma0 P u).exists_isMinOn_of_isCoercive
    (subproblem_isCoercive P u)
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := P.U_nonempty
  have hy_top : P.g y ≠ ⊤ := fun htop ↦ by
    have hle : P.g y - (⟪u, y⟫_ℝ : EReal) ≤ P.g x₀ - (⟪u, x₀⟫_ℝ : EReal) := hy (mem_univ x₀)
    rw [htop, EReal.top_sub_coe, ← EReal.coe_toReal (P.g_finite_on x₀ hx₀) (P.g_ne_bot x₀),
      ← EReal.coe_sub, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hy'_top : P.g y' ≠ ⊤ := fun htop ↦ by
    have hle : P.g y' - (⟪u, y'⟫_ℝ : EReal) ≤ P.g x₀ - (⟪u, x₀⟫_ℝ : EReal) := hy' (mem_univ x₀)
    rw [htop, EReal.top_sub_coe, ← EReal.coe_toReal (P.g_finite_on x₀ hx₀) (P.g_ne_bot x₀),
      ← EReal.coe_sub, top_le_iff] at hle
    exact EReal.coe_ne_top _ hle
  have hyU : y ∈ P.U := P.g_ne_top_iff.mp hy_top
  have hy'U : y' ∈ P.U := P.g_ne_top_iff.mp hy'_top
  have hmid := (strongConvexOn_sub_linear P.strongConvexOn_g u).2 hyU hy'U
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmidU : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' ∈ P.U :=
    P.convex_U hyU hy'U (by norm_num) (by norm_num) (by norm_num)
  have hle1 : (P.g y).toReal - ⟪u, y⟫_ℝ ≤
      (P.g ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y')).toReal -
        ⟪u, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'⟫_ℝ := by
    have h : P.g y - (⟪u, y⟫_ℝ : EReal) ≤
        P.g ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y') -
          (⟪u, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'⟫_ℝ : EReal) :=
      hy (mem_univ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y'))
    rw [← EReal.coe_toReal hy_top (P.g_ne_bot y),
      ← EReal.coe_toReal (P.g_finite_on _ hmidU) (P.g_ne_bot _),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact h
  have hle2 : (P.g y).toReal - ⟪u, y⟫_ℝ = (P.g y').toReal - ⟪u, y'⟫_ℝ := by
    have h1 : P.g y - (⟪u, y⟫_ℝ : EReal) ≤ P.g y' - (⟪u, y'⟫_ℝ : EReal) := hy (mem_univ y')
    have h2 : P.g y' - (⟪u, y'⟫_ℝ : EReal) ≤ P.g y - (⟪u, y⟫_ℝ : EReal) := hy' (mem_univ y)
    rw [← EReal.coe_toReal hy_top (P.g_ne_bot y),
      ← EReal.coe_toReal hy'_top (P.g_ne_bot y'),
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2
    exact le_antisymm h1 h2
  have hnorm_pos : 0 < ‖y - y'‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hne))
  simp only [smul_eq_mul] at hmid
  have hρ := P.ρ_pos
  nlinarith

/-- Characterization of the BDCA subproblem minimizer: $y$ minimizes $z \mapsto P.g(z) -
\langle u, z \rangle$ iff $y \in P.U$ and $\nabla g(y) = u$. -/
theorem BDCAProgram.isMinOn_subproblem_iff (u y : H) :
    IsMinOn (fun z ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) Set.univ y ↔ y ∈ P.U ∧ P.gradG y = u := by
  rw [← mem_subdifferential_innerₗ_iff_isMinOn_sub P.inGamma0_g.isProperPotential]
  constructor
  · intro hu
    have hyU : y ∈ P.U := P.g_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
    rw [P.subdifferential_g_eq_singleton hyU, mem_singleton_iff] at hu
    exact ⟨hyU, hu.symm⟩
  · rintro ⟨hyU, hgrad⟩
    rw [P.subdifferential_g_eq_singleton hyU, mem_singleton_iff]
    exact hgrad.symm

/-- The unique minimizer of $z \mapsto P.g(z) - \langle u, z \rangle$ on $H$. -/
@[expose] noncomputable def BDCAProgram.subproblemMin (u : H) : H :=
  (P.existsUnique_subproblem_min u).exists.choose

/-- Optimality specification: `P.subproblemMin u` minimizes
$z \mapsto P.g(z) - \langle u, z \rangle$ on $H$. -/
theorem BDCAProgram.subproblemMin_spec (u : H) :
    IsMinOn (fun z ↦ P.g z - (⟪u, z⟫_ℝ : EReal)) Set.univ (P.subproblemMin u) :=
  (P.existsUnique_subproblem_min u).exists.choose_spec

/-- The subproblem minimizer `P.subproblemMin u` lies in `P.U`. -/
theorem BDCAProgram.subproblemMin_mem_U (u : H) : P.subproblemMin u ∈ P.U :=
  ((P.isMinOn_subproblem_iff u (P.subproblemMin u)).mp (P.subproblemMin_spec u)).1

/-- First-order optimality of `P.subproblemMin u`: `P.gradG (P.subproblemMin u) = u`. -/
theorem BDCAProgram.gradG_subproblemMin (u : H) : P.gradG (P.subproblemMin u) = u :=
  ((P.isMinOn_subproblem_iff u (P.subproblemMin u)).mp (P.subproblemMin_spec u)).2

/-- Characterization of `P.subproblemMin u = y`: `y ∈ P.U` and `P.gradG y = u`. -/
theorem BDCAProgram.subproblemMin_eq_iff {u y : H} :
    P.subproblemMin u = y ↔ y ∈ P.U ∧ P.gradG y = u := by
  constructor
  · rintro rfl; exact ⟨P.subproblemMin_mem_U u, P.gradG_subproblemMin u⟩
  · intro hy
    exact (P.existsUnique_subproblem_min u).unique (P.subproblemMin_spec u)
      ((P.isMinOn_subproblem_iff u y).mpr hy)

/-- **BDCA stopping criterion**: if $x \in P.U$, $u \in \partial h(x)$, and
$P.\mathrm{subproblemMin}(u) - x = 0$, then $x$ is a DC critical point of $(P.g, P.h)$. -/
theorem BDCAProgram.isDCCritical_of_subproblemMin_eq {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) (hzero : P.subproblemMin u - x = 0) :
    IsDCCritical P.g P.h x := by
  have hyx : P.subproblemMin u = x := sub_eq_zero.mp hzero
  have hgrad : P.gradG x = u := by rw [← hyx, P.gradG_subproblemMin]
  exact P.isDCCritical_iff.mpr ⟨hx, hgrad ▸ hu⟩

/-- Armijo backtracking acceptance rule for step size $\lambda = \beta^m \bar{\lambda}$ at $(y, d)$
with minimal backtracking index $m \in \mathbb{N}$. -/
@[expose] def IsArmijoBacktrack (α β lamBar : ℝ) (y d : H) (lam : ℝ) : Prop :=
  ∃ m : ℕ, lam = β ^ m * lamBar ∧ y + lam • d ∈ P.U ∧
    (P.obj (y + lam • d)).toReal ≤ (P.obj y).toReal - α * lam ^ 2 * ‖d‖ ^ 2 ∧
    ∀ j < m, ¬ (y + (β ^ j * lamBar) • d ∈ P.U ∧
      (P.obj (y + (β ^ j * lamBar) • d)).toReal ≤
        (P.obj y).toReal - α * (β ^ j * lamBar) ^ 2 * ‖d‖ ^ 2)

section ArmijoAPI
variable {P} {α β lamBar : ℝ} {y d : H} {lam : ℝ}

/-- Definitional unfolding of `IsArmijoBacktrack`. -/
theorem isArmijoBacktrack_def :
    IsArmijoBacktrack P α β lamBar y d lam =
      (∃ m : ℕ, lam = β ^ m * lamBar ∧ y + lam • d ∈ P.U ∧
        (P.obj (y + lam • d)).toReal ≤ (P.obj y).toReal - α * lam ^ 2 * ‖d‖ ^ 2 ∧
        ∀ j < m, ¬ (y + (β ^ j * lamBar) • d ∈ P.U ∧
          (P.obj (y + (β ^ j * lamBar) • d)).toReal ≤
            (P.obj y).toReal - α * (β ^ j * lamBar) ^ 2 * ‖d‖ ^ 2)) := rfl

/-- An Armijo-accepted step size $\lambda$ is nonnegative when $\beta > 0$ and
$\bar{\lambda} \ge 0$. -/
theorem IsArmijoBacktrack.nonneg (hβ : 0 < β) (hbar : 0 ≤ lamBar)
    (h : IsArmijoBacktrack P α β lamBar y d lam) : 0 ≤ lam := by
  obtain ⟨m, rfl, -⟩ := h; exact mul_nonneg (pow_nonneg hβ.le m) hbar

/-- An Armijo-accepted step size $\lambda$ is positive when $\beta > 0$ and
$\bar{\lambda} > 0$. -/
theorem IsArmijoBacktrack.pos (hβ : 0 < β) (hbar : 0 < lamBar)
    (h : IsArmijoBacktrack P α β lamBar y d lam) : 0 < lam := by
  obtain ⟨m, rfl, -⟩ := h; exact mul_pos (pow_pos hβ m) hbar

/-- Domain feasibility `y + lam • d ∈ P.U` of an Armijo-accepted step. -/
theorem IsArmijoBacktrack.mem_U (h : IsArmijoBacktrack P α β lamBar y d lam) :
    y + lam • d ∈ P.U := h.choose_spec.2.1

/-- Armijo quadratic descent inequality for an `IsArmijoBacktrack` step. -/
theorem IsArmijoBacktrack.armijo (h : IsArmijoBacktrack P α β lamBar y d lam) :
    (P.obj (y + lam • d)).toReal ≤ (P.obj y).toReal - α * lam ^ 2 * ‖d‖ ^ 2 :=
  h.choose_spec.2.2.1

end ArmijoAPI

/-- Single BDCA iteration step from `x` to `x_next` (allowing either Armijo backtracking or
explicit stopping with `lam = 0` when `y - x = 0`). -/
@[expose] def IsBDCAStep (α β lamBar : ℝ) (x u y : H) (lam : ℝ) (x_next : H) : Prop :=
  0 < α ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ lamBar ∧
    x ∈ P.U ∧ u ∈ subdifferential (innerₗ H) P.h x ∧ y = P.subproblemMin u ∧
    x_next = y + lam • (y - x) ∧ x_next ∈ P.U ∧
    ((y - x = 0 ∧ lam = 0) ∨ IsArmijoBacktrack P α β lamBar y (y - x) lam)

section BDCAStepAPI
variable {P} {α β lamBar : ℝ} {x u y : H} {lam : ℝ} {x_next : H}

/-- Definitional unfolding of `IsBDCAStep`. -/
theorem isBDCAStep_def :
    IsBDCAStep P α β lamBar x u y lam x_next =
      (0 < α ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 ≤ lamBar ∧
        x ∈ P.U ∧ u ∈ subdifferential (innerₗ H) P.h x ∧ y = P.subproblemMin u ∧
        x_next = y + lam • (y - x) ∧ x_next ∈ P.U ∧
        ((y - x = 0 ∧ lam = 0) ∨ IsArmijoBacktrack P α β lamBar y (y - x) lam)) := rfl

/-- Nonnegativity of the step size `lam` in any `IsBDCAStep`. -/
theorem IsBDCAStep.lam_nonneg (h : IsBDCAStep P α β lamBar x u y lam x_next) : 0 ≤ lam := by
  rcases h.2.2.2.2.2.2.2.2 with ⟨_, rfl⟩ | hback
  · exact le_rfl
  · exact hback.nonneg h.2.1.1 h.2.2.1

/-- Armijo objective decrease from `y` to `x_next` in any `IsBDCAStep`. -/
theorem IsBDCAStep.armijo (h : IsBDCAStep P α β lamBar x u y lam x_next) :
    (P.obj x_next).toReal ≤ (P.obj y).toReal - α * lam ^ 2 * ‖y - x‖ ^ 2 := by
  rw [h.2.2.2.2.2.2.1]
  rcases h.2.2.2.2.2.2.2.2 with ⟨hzero, hlam⟩ | hback
  · simp [hzero, hlam]
  · exact hback.armijo

/-- Constructor for `IsBDCAStep` from an `IsArmijoBacktrack` step size. -/
theorem IsBDCAStep.of_armijoBacktrack (hα : 0 < α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hbar : 0 ≤ lamBar) (hx : x ∈ P.U) (hu : u ∈ subdifferential (innerₗ H) P.h x)
    (hback : IsArmijoBacktrack P α β lamBar (P.subproblemMin u) (P.subproblemMin u - x) lam) :
    IsBDCAStep P α β lamBar x u (P.subproblemMin u) lam
      (P.subproblemMin u + lam • (P.subproblemMin u - x)) :=
  ⟨hα, hβ, hbar, hx, hu, rfl, rfl, hback.mem_U, Or.inr hback⟩

/-- Constructor for `IsBDCAStep` at a fixed point `P.subproblemMin u - x = 0` with `lam = 0`. -/
theorem IsBDCAStep.of_stop (hα : 0 < α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hbar : 0 ≤ lamBar)
    (hx : x ∈ P.U) (hu : u ∈ subdifferential (innerₗ H) P.h x)
    (hstop : P.subproblemMin u - x = 0) :
    IsBDCAStep P α β lamBar x u (P.subproblemMin u) 0
      (P.subproblemMin u + (0 : ℝ) • (P.subproblemMin u - x)) :=
  ⟨hα, hβ, hbar, hx, hu, rfl, rfl, by simpa using P.subproblemMin_mem_U u, Or.inl ⟨hstop, rfl⟩⟩

end BDCAStepAPI

/-- An infinite BDCA trajectory `(x, u, y, lamBar, lam)` generated by iterating `IsBDCAStep`. -/
@[expose] def IsBDCASequence (α β : ℝ) (lamBar : ℕ → ℝ) (x u y : ℕ → H) (lam : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, IsBDCAStep P α β (lamBar k) (x k) (u k) (y k) (lam k) (x (k + 1))

/-- Definitional unfolding of `IsBDCASequence`. -/
theorem isBDCASequence_def (α β : ℝ) (lamBar : ℕ → ℝ) (x u y : ℕ → H) (lam : ℕ → ℝ) :
    IsBDCASequence P α β lamBar x u y lam =
      ∀ k : ℕ, IsBDCAStep P α β (lamBar k) (x k) (u k) (y k) (lam k) (x (k + 1)) := rfl

end SubproblemAndSteps

/-! ### 5. Descent Direction Properties (Aragón Artacho–Fleming–Vuong (2018), Proposition 2) -/

section DescentDirection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : BDCAProgram H)

/-- **Subproblem descent bound (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(i),
real form)**: the convex subproblem minimizer $y$ satisfies
$\varphi(y) \le \varphi(x) - \rho \|y - x\|^2$. -/
theorem BDCAProgram.toReal_obj_subproblemMin_le {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) :
    (P.obj (P.subproblemMin u)).toReal ≤
      (P.obj x).toReal - P.ρ * ‖P.subproblemMin u - x‖ ^ 2 := by
  set y : H := P.subproblemMin u
  have hy : y ∈ P.U := P.subproblemMin_mem_U u
  have hug : u ∈ subdifferential (innerₗ H) P.g y := by
    rw [P.subdifferential_g_eq_singleton hy, mem_singleton_iff]
    exact (P.gradG_subproblemMin u).symm
  have hg := P.strong_convex_g.toReal_add_inner_add_sq_le hug (P.g_finite_on x hx)
  have hh := P.strong_convex_h.toReal_add_inner_add_sq_le hu (P.h_ne_top_iff.mpr hy)
  rw [norm_sub_rev x y, show x - y = -(y - x) by abel, inner_neg_left] at hg
  rw [P.toReal_obj_of_mem hx, P.toReal_obj_of_mem hy]
  linarith

/-- **Subproblem descent bound (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(i),
`EReal` form)**: $(g \mathbin{\dot{-}} h)(y) \le (g \mathbin{\dot{-}} h)(x) - \rho \|y - x\|^2$. -/
theorem BDCAProgram.obj_subproblemMin_le {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) :
    P.obj (P.subproblemMin u) ≤
      P.obj x - ((P.ρ * ‖P.subproblemMin u - x‖ ^ 2 : ℝ) : EReal) := by
  have hy : P.subproblemMin u ∈ P.U := P.subproblemMin_mem_U u
  rw [P.obj_eq_coe_of_mem hx, P.obj_eq_coe_of_mem hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have h := P.toReal_obj_subproblemMin_le hx hu
  rw [P.toReal_obj_of_mem hx, P.toReal_obj_of_mem hy] at h
  exact h

/-- **Directional derivative limit (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(ii))**:
at $y = P.\mathrm{subproblemMin}(u)$ along any direction $d$, the right-hand difference quotient of
$z \mapsto (P.\mathrm{obj}(z)).\mathrm{toReal}$ converges as $t \to 0^+$ to
$\langle \nabla g(y), d \rangle - h'_{+}(y; d)$. -/
theorem BDCAProgram.tendsto_rightDirectionalDeriv_obj {u : H} (d : H) :
    Tendsto
      (fun t : ℝ ↦ ((P.obj (P.subproblemMin u + t • d)).toReal -
        (P.obj (P.subproblemMin u)).toReal) / t)
      (𝓝[>] 0)
      (𝓝 (⟪P.gradG (P.subproblemMin u), d⟫_ℝ -
        TauCeti.rightDirDerivOn (fun z ↦ (P.h z).toReal) P.U (P.subproblemMin u) d)) := by
  set y : H := P.subproblemMin u
  have hy : y ∈ P.U := P.subproblemMin_mem_U u
  have hy_int : y ∈ interior P.U := by rwa [P.U_open.interior_eq]
  obtain ⟨δ, hδ, hδ_mem⟩ := TauCeti.radially_internal_of_mem_interior hy_int d
  have hseg : ∃ δ₀ : ℝ, 0 < δ₀ ∧ y - δ₀ • d ∈ P.U ∧ y + δ₀ • d ∈ P.U :=
    ⟨δ, hδ, by simpa [sub_eq_add_neg, neg_smul] using hδ_mem (-δ) (by rw [abs_neg, abs_of_pos hδ]),
      hδ_mem δ (by rw [abs_of_pos hδ])⟩
  have hg_lim : Tendsto
      (fun t : ℝ ↦ ((P.g (y + t • d)).toReal - (P.g y).toReal) / t)
      (𝓝[>] 0) (𝓝 ⟪P.gradG y, d⟫_ℝ) := by
    simpa only [innerSL_apply_apply] using
      tendsto_rightDirectionalDeriv_of_hasFDerivAt
        (hasGradientAt_iff_hasFDerivAt_innerSL.mp (P.hasGradientAt_g hy)) d
  have hh_lim : Tendsto
      (fun t : ℝ ↦ ((P.h (y + t • d)).toReal - (P.h y).toReal) / t)
      (𝓝[>] 0) (𝓝 (TauCeti.rightDirDerivOn (fun z ↦ (P.h z).toReal) P.U y d)) :=
    TauCeti.tendsto_rightDirDerivOn P.convexOn_h hy hseg
  refine (hg_lim.sub hh_lim).congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [P.toReal_obj_eq_sub]
  ring

/-- **Directional derivative formula (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(ii))**:
at $y = P.\mathrm{subproblemMin}(u)$ along any direction $d$,
$\varphi'(y; d) = \langle \nabla g(y), d \rangle - h'_{+}(y; d)$. -/
theorem BDCAProgram.rightDirectionalDeriv_obj_eq {u : H} (d : H) :
    rightDirectionalDeriv (fun z ↦ (P.obj z).toReal) (P.subproblemMin u) d =
      ⟪P.gradG (P.subproblemMin u), d⟫_ℝ -
        TauCeti.rightDirDerivOn (fun z ↦ (P.h z).toReal) P.U (P.subproblemMin u) d :=
  rightDirectionalDeriv_eq_of_tendsto (φ := fun z ↦ (P.obj z).toReal)
    (x := P.subproblemMin u) (d := d) (P.tendsto_rightDirectionalDeriv_obj d)

private lemma strongConvex_secant_quotient_ge {ρ t a b c dnormSq : ℝ} (ht : 0 < t)
    (hsc : b ≤ (t / (1 + t)) * a + (1 / (1 + t)) * c -
      (t / (1 + t)) * (1 / (1 + t)) * (ρ / 2 * ((1 + t) ^ 2 * dnormSq))) :
    (b - a) + (ρ / 2) * (1 + t) * dnormSq ≤ (c - b) / t := by
  have h1t : 0 < 1 + t := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsc h1t.le
  have hlhs : (1 + t) * ((t / (1 + t)) * a + (1 / (1 + t)) * c -
      (t / (1 + t)) * (1 / (1 + t)) * (ρ / 2 * ((1 + t) ^ 2 * dnormSq))) =
      t * a + c - t * (ρ / 2 * (1 + t) * dnormSq) := by
    field_simp [h1t.ne']
  rw [hlhs] at hmul
  rw [le_div_iff₀ ht]
  nlinarith

/-- **Descent direction inequality (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(ii))**:
at $y = P.\mathrm{subproblemMin}(u)$ along $d = y - x$, $\varphi'(y; d) \le -\rho \|d\|^2$. -/
theorem BDCAProgram.rightDirectionalDeriv_le {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) :
    rightDirectionalDeriv (fun z ↦ (P.obj z).toReal)
      (P.subproblemMin u) (P.subproblemMin u - x) ≤ -P.ρ * ‖P.subproblemMin u - x‖ ^ 2 := by
  set y : H := P.subproblemMin u
  set d : H := y - x
  rw [P.rightDirectionalDeriv_obj_eq d]
  have hy : y ∈ P.U := P.subproblemMin_mem_U u
  have hy_int : y ∈ interior P.U := by rwa [P.U_open.interior_eq]
  obtain ⟨δ, hδ, hδ_mem⟩ := TauCeti.radially_internal_of_mem_interior hy_int d
  have hseg : ∃ δ₀ : ℝ, 0 < δ₀ ∧ y - δ₀ • d ∈ P.U ∧ y + δ₀ • d ∈ P.U :=
    ⟨δ, hδ, by simpa [sub_eq_add_neg, neg_smul] using hδ_mem (-δ) (by rw [abs_neg, abs_of_pos hδ]),
      hδ_mem δ (by rw [abs_of_pos hδ])⟩
  have hh_lim := TauCeti.tendsto_rightDirDerivOn P.convexOn_h hy hseg
  let φ : H → ℝ := fun z ↦ (P.h z).toReal
  have hlower_lim : Tendsto (fun t : ℝ ↦ (φ y - φ x) + (P.ρ / 2) * (1 + t) * ‖d‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((φ y - φ x) + (P.ρ / 2) * ‖d‖ ^ 2)) := by
    have hc : Tendsto (fun t : ℝ ↦ (φ y - φ x) + (P.ρ / 2) * (1 + t) * ‖d‖ ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 ((φ y - φ x) + (P.ρ / 2) * (1 + 0) * ‖d‖ ^ 2)) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (φ y - φ x) + (P.ρ / 2) * (1 + t) * ‖d‖ ^ 2).tendsto 0
    simpa only [add_zero, mul_one] using hc.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (φ y - φ x) + (P.ρ / 2) * (1 + t) * ‖d‖ ^ 2 ≤ (φ (y + t • d) - φ y) / t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 + t := by linarith
    have hytU : y + t • d ∈ P.U := hδ_mem t (by rw [abs_of_pos ht_pos]; exact ht.2.le)
    have hx_eq : x = y - d := by simp [d]
    have hcomb : (t / (1 + t)) • x + (1 / (1 + t)) • (y + t • d) = y := by
      rw [hx_eq]
      have h1 : (t / (1 + t) + 1 / (1 + t)) • y = y := by
        rw [← add_div, add_comm t 1, div_self h1t_pos.ne', one_smul]
      calc (t / (1 + t)) • (y - d) + (1 / (1 + t)) • (y + t • d)
          = (t / (1 + t) + 1 / (1 + t)) • y +
              (-(t / (1 + t)) + 1 / (1 + t) * t) • d := by module
        _ = y := by rw [h1, show -(t / (1 + t)) + 1 / (1 + t) * t = 0 by ring, zero_smul, add_zero]
    have hsum1 : t / (1 + t) + 1 / (1 + t) = 1 := by
      rw [← add_div, add_comm t 1, div_self h1t_pos.ne']
    have hsc := P.strongConvexOn_h.2 hx hytU (div_nonneg ht_pos.le h1t_pos.le)
      (div_nonneg zero_le_one h1t_pos.le) hsum1
    have hdiff : x - (y + t • d) = (-(1 + t)) • d := by rw [hx_eq]; module
    have hnorm : ‖x - (y + t • d)‖ ^ 2 = (1 + t) ^ 2 * ‖d‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1t_pos, mul_pow]
    dsimp only at hsc
    rw [hcomb, hnorm, smul_eq_mul, smul_eq_mul] at hsc
    exact strongConvex_secant_quotient_ge ht_pos hsc
  have hdir_ge : φ y - φ x + (P.ρ / 2) * ‖d‖ ^ 2 ≤ TauCeti.rightDirDerivOn φ P.U y d :=
    le_of_tendsto_of_tendsto hlower_lim hh_lim hle_ev
  have hh_sub := P.strong_convex_h.toReal_add_inner_add_sq_le hu (P.h_ne_top_iff.mpr hy)
  change φ x + ⟪d, u⟫_ℝ + (P.ρ / 2) * ‖d‖ ^ 2 ≤ φ y at hh_sub
  rw [← P.gradG_subproblemMin u, real_inner_comm] at hh_sub
  linarith

/-- **Armijo acceptance interval (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(iii))**:
for any $\alpha > 0$, there exists $\delta > 0$ such that every step size $\lambda \in [0, \delta]$
stays in $P.U$ and satisfies the Armijo descent inequality. -/
theorem BDCAProgram.exists_pos_armijo_interval {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) {α : ℝ} (hα : 0 < α) :
    ∃ δ > 0, ∀ lam ∈ Set.Icc (0 : ℝ) δ,
      P.subproblemMin u + lam • (P.subproblemMin u - x) ∈ P.U ∧
      (P.obj (P.subproblemMin u + lam • (P.subproblemMin u - x))).toReal ≤
        (P.obj (P.subproblemMin u)).toReal - α * lam ^ 2 * ‖P.subproblemMin u - x‖ ^ 2 := by
  set y : H := P.subproblemMin u
  set d : H := y - x
  have hy : y ∈ P.U := P.subproblemMin_mem_U u
  by_cases hd0 : d = 0
  · refine ⟨1, zero_lt_one, fun lam _ ↦ ?_⟩
    simp [hd0, hy]
  · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
    have hlim := P.tendsto_rightDirectionalDeriv_obj (u := u) d
    have hdir := P.rightDirectionalDeriv_le hx hu
    rw [P.rightDirectionalDeriv_obj_eq d] at hdir
    have hlt : ⟪P.gradG y, d⟫_ℝ -
        TauCeti.rightDirDerivOn (fun z ↦ (P.h z).toReal) P.U y d < -(P.ρ / 2) * ‖d‖ ^ 2 := by
      nlinarith [P.ρ_pos, hd_pos]
    have hquot_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ((P.obj (y + t • d)).toReal - (P.obj y).toReal) / t < -(P.ρ / 2) * ‖d‖ ^ 2 :=
      hlim.eventually (gt_mem_nhds hlt)
    have hU_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • d ∈ P.U :=
      (by fun_prop : Continuous fun t : ℝ ↦ y + t • d).continuousAt.preimage_mem_nhds
        (by simpa using P.U_open.mem_nhds hy)
    have hcomb_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        0 < t → y + t • d ∈ P.U ∧
          ((P.obj (y + t • d)).toReal - (P.obj y).toReal) / t < -(P.ρ / 2) * ‖d‖ ^ 2 :=
      eventually_nhdsWithin_iff.mp ((hU_ev.filter_mono nhdsWithin_le_nhds).and hquot_ev)
    obtain ⟨r, hr, hr_ball⟩ := Metric.eventually_nhds_iff.mp hcomb_ev
    refine ⟨min (r / 2) (P.ρ / (2 * α)), lt_min (half_pos hr) (by positivity [P.ρ_pos, hα]), ?_⟩
    rintro lam ⟨hlam0, hlam_le⟩
    rcases hlam0.eq_or_lt with rfl | hlam_pos
    · refine ⟨by simpa using hy, by simp⟩
    · have hdist : dist lam 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
        exact hlam_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
      obtain ⟨hmem, hquot⟩ := hr_ball hdist hlam_pos
      refine ⟨hmem, ?_⟩
      have hmul : (P.obj (y + lam • d)).toReal - (P.obj y).toReal ≤
          -(P.ρ / 2) * lam * ‖d‖ ^ 2 := by
        have h1 := (div_lt_iff₀ hlam_pos).mp hquot
        linarith
      have hlam_ρ : α * lam ≤ P.ρ / 2 := by
        have h1 : lam ≤ P.ρ / (2 * α) := hlam_le.trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 hα.le
        rwa [show α * (P.ρ / (2 * α)) = P.ρ / 2 by field_simp [hα.ne']] at h2
      have hquad : α * lam ^ 2 * ‖d‖ ^ 2 ≤ (P.ρ / 2) * lam * ‖d‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hlam_ρ hlam_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖d‖)
        nlinarith [sq_nonneg ‖d‖, hlam_pos.le]
      linarith

/-- **Backtracking termination (Aragón Artacho–Fleming–Vuong (2018), Proposition 2(iii))**:
Armijo backtracking terminates in finitely many halvings $m \in \mathbb{N}$. -/
theorem BDCAProgram.exists_backtrack_nat {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) {α β lamBar : ℝ} (hα : 0 < α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hbar : 0 ≤ lamBar) :
    ∃ m : ℕ, P.subproblemMin u + (β ^ m * lamBar) • (P.subproblemMin u - x) ∈ P.U ∧
      (P.obj (P.subproblemMin u + (β ^ m * lamBar) • (P.subproblemMin u - x))).toReal ≤
        (P.obj (P.subproblemMin u)).toReal -
          α * (β ^ m * lamBar) ^ 2 * ‖P.subproblemMin u - x‖ ^ 2 := by
  obtain ⟨δ, hδ, hIcc⟩ := P.exists_pos_armijo_interval hx hu hα
  have htend : Tendsto (fun m : ℕ ↦ β ^ m * lamBar) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2).mul_const lamBar
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ)).exists
  exact ⟨m, hIcc (β ^ m * lamBar) ⟨mul_nonneg (pow_nonneg hβ.1.le m) hbar, hm.le⟩⟩

/-- **Existence of minimal Armijo step size (Aragón Artacho–Fleming–Vuong (2018),
Proposition 2(iii))**: there exists $\lambda \in \mathbb{R}$ satisfying `IsArmijoBacktrack` at
`(P.subproblemMin u, P.subproblemMin u - x)`. -/
theorem BDCAProgram.exists_armijoBacktrack {x u : H} (hx : x ∈ P.U)
    (hu : u ∈ subdifferential (innerₗ H) P.h x) {α β lamBar : ℝ} (hα : 0 < α)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hbar : 0 ≤ lamBar) :
    ∃ lam : ℝ, IsArmijoBacktrack P α β lamBar (P.subproblemMin u) (P.subproblemMin u - x) lam := by
  classical
  have hex := P.exists_backtrack_nat hx hu hα hβ hbar
  let m : ℕ := Nat.find hex
  refine ⟨β ^ m * lamBar, m, rfl, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hcontra
  exact Nat.find_min hex hj hcontra

end DescentDirection

/-! ### 6. Convergence Setup for BDCA (Aragón Artacho–Fleming–Vuong (2018), Theorem 3) -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : BDCAProgram H} {α β : ℝ} {lamBar : ℕ → ℝ} {x u y : ℕ → H} {lam : ℕ → ℝ}
  (hseq : IsBDCASequence P α β lamBar x u y lam)
include hseq

/-- Positivity of the Armijo parameter `α` along an `IsBDCASequence`. -/
theorem IsBDCASequence.α_pos : 0 < α := (hseq 0).1

/-- Every iterate `x k` of an `IsBDCASequence` belongs to `P.U`. -/
theorem IsBDCASequence.mem_U (k : ℕ) : x k ∈ P.U := (hseq k).2.2.2.1

/-- At step `k`, `u k` belongs to $\partial h(x_k)$ along an `IsBDCASequence`. -/
theorem IsBDCASequence.mem_subdiff (k : ℕ) : u k ∈ subdifferential (innerₗ H) P.h (x k) :=
  (hseq k).2.2.2.2.1

/-- At step `k`, `y k` equals the convex subproblem minimizer `P.subproblemMin (u k)`. -/
theorem IsBDCASequence.y_eq (k : ℕ) : y k = P.subproblemMin (u k) := (hseq k).2.2.2.2.2.1

/-- Every subproblem iterate `y k` of an `IsBDCASequence` belongs to `P.U`. -/
theorem IsBDCASequence.y_mem_U (k : ℕ) : y k ∈ P.U := hseq.y_eq k ▸ P.subproblemMin_mem_U (u k)

/-- Boosted extrapolation update `x (k + 1) = y k + lam k • (y k - x k)`. -/
theorem IsBDCASequence.x_succ_eq (k : ℕ) : x (k + 1) = y k + lam k • (y k - x k) :=
  (hseq k).2.2.2.2.2.2.1

/-- Nonnegativity of every accepted step size `lam k` along an `IsBDCASequence`. -/
theorem IsBDCASequence.lam_nonneg (k : ℕ) : 0 ≤ lam k := (hseq k).lam_nonneg

end Convergence

end PaperLib.Optimization
