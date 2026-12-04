/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.PDE.TuringInstability
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Slow-Fast Relaxation Oscillators and Fold Equilibria

Foundational definitions, calculus, equilibrium localization, and instability results under
standard Lean axioms for planar two-timescale slow-fast ODE systems
$$\varepsilon \dot{x} = f(x, y), \qquad \dot{y} = g(x, y)$$
with an S-shaped critical manifold $S = \{(x, \varphi(x)) : x \in \mathbb{R}\}$ satisfying the
Krupa--Szmolyan non-degenerate fold and slow-flow orientation hypotheses:

1. **Slow-fast vector fields and periodic orbits**: `ODE.slowFastField`, `ODE.IsSlowFastSolOn`,
   `ODE.IsPlanarPeriodicOrbit`, partial-derivative helpers `ODE.partialX`, `ODE.partialY`,
   `ODE.partialXX`, and singular relaxation cycles `ODE.singularCycle` /
   `ODE.singularCycleClosure` (with compactness).
2. **Krupa--Szmolyan relaxation oscillator predicate**: `ODE.IsRelaxationOscillator` encoding
   smoothness (`ContDiff ℝ ⊤`), global graph structure `f x y = 0 ↔ y = φ x`, exactly two
   non-degenerate extrema `xm < xM`, jump anchors `xA < xm` and `xC > xM`, attracting outer
   branches `S_l, S_r` and repelling middle branch `S_m`, non-degenerate fold conditions, and
   consistent slow-flow directions.
3. **Standard Lean axiom geometric and equilibrium theory**:
   - Exact sign profile of `deriv φ` (`< 0` on `S_l ∪ S_r`, `> 0` on `S_m`), `partialY < 0` on `S`,
     and fast-flow sign separation `f x y < 0` above `φ` and `0 < f x y` below `φ`.
   - Slow-flow signs `g x (φ x) < 0` for `x ≤ xm` and `0 < g x (φ x)` for `x ≥ xM`.
   - Equilibrium localization on `S_m` for arbitrary continuous `g`, uniqueness for affine
     `g x y = x + μ * y + λ` with `μ ≤ 0` and small `|μ|`, and instability (`¬ IsLyapunovStable`)
     of that unique equilibrium for sufficiently small `ε > 0`.
4. **Nontrivial active and sharpness witnesses**: the shifted cubic relaxation oscillator on
   `(0, ∞)²`, plus two sharpness counterexamples showing how dropping the slow-flow orientation
   or the attracting outer-branch sign produces a locally asymptotically stable equilibrium instead
   of a repelling middle equilibrium.

## Main declarations

- `ODE.partialX`, `ODE.partialY`, `ODE.partialXX`, `ODE.slowFastField`, `ODE.IsSlowFastSolOn`,
  `ODE.IsPlanarPeriodicOrbit`, `ODE.singularCycle`, `ODE.singularCycleClosure`,
  `ODE.IsRelaxationOscillator`.
- `ODE.IsRelaxationOscillator.deriv_neg_left`,
  `ODE.IsRelaxationOscillator.deriv_pos_mid`,
  `ODE.IsRelaxationOscillator.deriv_neg_right`,
  `ODE.IsRelaxationOscillator.partialY_neg_on_manifold`,
  `ODE.IsRelaxationOscillator.f_lt_zero_of_gt`,
  `ODE.IsRelaxationOscillator.f_gt_zero_of_lt`,
  `ODE.IsRelaxationOscillator.g_neg_le_xm`,
  `ODE.IsRelaxationOscillator.g_pos_ge_xM`.
- `ODE.IsRelaxationOscillator.equilibrium_mem_mid`,
  `ODE.IsRelaxationOscillator.exists_equilibrium_mid`,
  `ODE.IsRelaxationOscillator.existsUnique_equilibrium_affine`,
  `ODE.IsRelaxationOscillator.not_isLyapunovStable_equilibrium_affine`.
- `ODE.shiftedCubicPhi`, `ODE.shiftedCubicF`, `ODE.shiftedCubicG`,
  `ODE.isRelaxationOscillator_shiftedCubic`,
  `ODE.exists_shiftedCubic_stable_equilibrium_of_bad_slowFlow`,
  `ODE.exists_shiftedCubic_stable_equilibrium_of_flipped_fast`.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace ODE

/-! ## 1. Slow-Fast Vector Fields, Partial Derivatives, and Singular Cycles -/

section CoreDefs

/-- First partial derivative $\partial_x f(x, y)$ of a planar scalar function `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ f u y) x

lemma partialX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialX f x y = deriv (fun u ↦ f u y) x := rfl

/-- Second partial derivative $\partial_y f(x, y)$ of a planar scalar function `f : ℝ → ℝ → ℝ`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun v ↦ f x v) y

lemma partialY_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialY f x y = deriv (fun v ↦ f x v) y := rfl

/-- Pure second partial derivative $\partial_{xx} f(x, y)$ holding `y` fixed. -/
noncomputable def partialXX (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ partialX f u y) x

lemma partialXX_def (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    partialXX f x y = deriv (fun u ↦ partialX f u y) x := rfl

/-- The planar two-timescale vector field `(x, y) ↦ (f x y / ε, g x y)` corresponding to
`ε * x' = f x y`, `y' = g x y`. -/
noncomputable def slowFastField (ε : ℝ) (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f p.1 p.2 / ε, g p.1 p.2)

lemma slowFastField_def (ε : ℝ) (f g : ℝ → ℝ → ℝ) :
    slowFastField ε f g = fun p ↦ (f p.1 p.2 / ε, g p.1 p.2) := rfl

@[simp, grind =]
lemma slowFastField_apply (ε : ℝ) (f g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    slowFastField ε f g p = (f p.1 p.2 / ε, g p.1 p.2) := rfl

/-- A curve `z : ℝ → ℝ × ℝ` solves the planar slow-fast ODE on a time subset `s ⊆ ℝ` if at every
`t ∈ s` it satisfies `HasDerivWithinAt z (slowFastField ε f g (z t)) s t`. -/
def IsSlowFastSolOn (ε : ℝ) (f g : ℝ → ℝ → ℝ) (z : ℝ → ℝ × ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt z (slowFastField ε f g (z t)) s t

lemma isSlowFastSolOn_def (ε : ℝ) (f g : ℝ → ℝ → ℝ) (z : ℝ → ℝ × ℝ) (s : Set ℝ) :
    IsSlowFastSolOn ε f g z s =
      ∀ t ∈ s, HasDerivWithinAt z (slowFastField ε f g (z t)) s t := rfl

@[simp, grind =]
lemma isSlowFastSolOn_iff {ε : ℝ} {f g : ℝ → ℝ → ℝ} {z : ℝ → ℝ × ℝ} {s : Set ℝ} :
    IsSlowFastSolOn ε f g z s ↔
      ∀ t ∈ s, HasDerivWithinAt z (slowFastField ε f g (z t)) s t := Iff.rfl

/-- A curve `γ : ℝ → ℝ × ℝ` is a non-constant `T`-periodic orbit (`T > 0`) of an autonomous
planar vector field `v : ℝ × ℝ → ℝ × ℝ`. -/
def IsPlanarPeriodicOrbit (v : ℝ × ℝ → ℝ × ℝ) (T : ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  0 < T ∧ Function.Periodic γ T ∧ (∀ t : ℝ, HasDerivAt γ (v (γ t)) t) ∧ ¬ (∀ t : ℝ, γ t = γ 0)

lemma isPlanarPeriodicOrbit_def (v : ℝ × ℝ → ℝ × ℝ) (T : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsPlanarPeriodicOrbit v T γ =
      (0 < T ∧ Function.Periodic γ T ∧ (∀ t : ℝ, HasDerivAt γ (v (γ t)) t) ∧
        ¬ (∀ t : ℝ, γ t = γ 0)) := rfl

@[simp, grind =]
lemma isPlanarPeriodicOrbit_iff {v : ℝ × ℝ → ℝ × ℝ} {T : ℝ} {γ : ℝ → ℝ × ℝ} :
    IsPlanarPeriodicOrbit v T γ ↔
      0 < T ∧ Function.Periodic γ T ∧ (∀ t : ℝ, HasDerivAt γ (v (γ t)) t) ∧
        ¬ (∀ t : ℝ, γ t = γ 0) := Iff.rfl

/-- Open-segment union of the singular relaxation trajectory `Γ` connecting `A(xA, φ xM)`,
`B(xm, φ xm)`, `C(xC, φ xm)`, and `D(xM, φ xM)`. -/
def singularCycle (φ : ℝ → ℝ) (xA xm xM xC : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo xA xm ∧ p.2 = φ p.1} ∪
    {p | p.1 ∈ Ioo xm xC ∧ p.2 = φ xm} ∪
    {p | p.1 ∈ Ioo xM xC ∧ p.2 = φ p.1} ∪
    {p | p.1 ∈ Ioo xA xM ∧ p.2 = φ xM}

/-- Closed singular relaxation cycle `Γ̄` obtained by closing the four segments of `singularCycle`
(including the corner/fold vertices `A, B, C, D`). -/
def singularCycleClosure (φ : ℝ → ℝ) (xA xm xM xC : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc xA xm ∧ p.2 = φ p.1} ∪
    {p | p.1 ∈ Icc xm xC ∧ p.2 = φ xm} ∪
    {p | p.1 ∈ Icc xM xC ∧ p.2 = φ p.1} ∪
    {p | p.1 ∈ Icc xA xM ∧ p.2 = φ xM}

lemma singularCycle_subset_closure (φ : ℝ → ℝ) (xA xm xM xC : ℝ) :
    singularCycle φ xA xm xM xC ⊆ singularCycleClosure φ xA xm xM xC := by
  rintro ⟨x, y⟩ (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
  · left; left; left; exact ⟨Ioo_subset_Icc_self hx, hy⟩
  · left; left; right; exact ⟨Ioo_subset_Icc_self hx, hy⟩
  · left; right; exact ⟨Ioo_subset_Icc_self hx, hy⟩
  · right; exact ⟨Ioo_subset_Icc_self hx, hy⟩

lemma isCompact_singularCycleClosure {φ : ℝ → ℝ} (hφ : Continuous φ) {xA xm xM xC : ℝ} :
    IsCompact (singularCycleClosure φ xA xm xM xC) := by
  have h1 : IsCompact ((fun x ↦ (x, φ x)) '' Icc xA xm) :=
    isCompact_Icc.image (continuous_id.prodMk hφ)
  have h2 : IsCompact ((fun x ↦ (x, φ xm)) '' Icc xm xC) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have h3 : IsCompact ((fun x ↦ (x, φ x)) '' Icc xM xC) :=
    isCompact_Icc.image (continuous_id.prodMk hφ)
  have h4 : IsCompact ((fun x ↦ (x, φ xM)) '' Icc xA xM) :=
    isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have heq : singularCycleClosure φ xA xm xM xC =
      ((fun x ↦ (x, φ x)) '' Icc xA xm) ∪ ((fun x ↦ (x, φ xm)) '' Icc xm xC) ∪
      ((fun x ↦ (x, φ x)) '' Icc xM xC) ∪ ((fun x ↦ (x, φ xM)) '' Icc xA xM) := by
    ext ⟨x, y⟩
    simp [singularCycleClosure, eq_comm]
  rw [heq]
  exact ((h1.union h2).union h3).union h4

lemma closure_singularCycle_eq {φ : ℝ → ℝ} (hφ : Continuous φ) {xA xm xM xC : ℝ}
    (hxA : xA < xm) (hxm : xm < xM) (hxM : xM < xC) :
    closure (singularCycle φ xA xm xM xC) = singularCycleClosure φ xA xm xM xC := by
  refine subset_antisymm
    ((isCompact_singularCycleClosure hφ).isClosed.closure_subset_iff.mpr
      (singularCycle_subset_closure φ xA xm xM xC)) ?_
  have hgraph {a b : ℝ} (hab : a < b) :
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 = φ p.1} ⊆
        closure {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 = φ p.1} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    subst hy
    have hcont : Continuous (fun t ↦ (t, φ t)) := continuous_id.prodMk hφ
    have hxcl : x ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]; exact hx
    have himg : (x, φ x) ∈ closure ((fun t ↦ (t, φ t)) '' Ioo a b) :=
      image_closure_subset_closure_image hcont (mem_image_of_mem _ hxcl)
    refine closure_mono ?_ himg
    rintro ⟨t, z⟩ ⟨s, hs, hsz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsz
    exact ⟨hs, rfl⟩
  have hconst {a b val : ℝ} (hab : a < b) :
      {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 = val} ⊆
        closure {p : ℝ × ℝ | p.1 ∈ Ioo a b ∧ p.2 = val} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    subst y
    have hcont : Continuous (fun t : ℝ ↦ (t, val)) := continuous_id.prodMk continuous_const
    have hxcl : x ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]; exact hx
    have himg : (x, val) ∈ closure ((fun t : ℝ ↦ (t, val)) '' Ioo a b) :=
      image_closure_subset_closure_image hcont (mem_image_of_mem _ hxcl)
    refine closure_mono ?_ himg
    rintro ⟨t, z⟩ ⟨s, hs, hsz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsz
    exact ⟨hs, rfl⟩
  have hxC : xm < xC := hxm.trans hxM
  have hxM' : xA < xM := hxA.trans hxm
  refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
  · exact (hgraph hxA).trans (closure_mono (subset_union_of_subset_left
      (subset_union_of_subset_left subset_union_left _) _))
  · exact (hconst hxC).trans (closure_mono (subset_union_of_subset_left
      (subset_union_of_subset_left subset_union_right _) _))
  · exact (hgraph hxM).trans (closure_mono (subset_union_of_subset_left subset_union_right _))
  · exact (hconst hxM').trans (closure_mono subset_union_right)

end CoreDefs

/-! ## 2. Krupa–Szmolyan Relaxation Oscillator Predicate -/

section OscillatorClass

/-- Smooth planar slow-fast relaxation oscillator satisfying Hypothesis 3.1 of
Krupa--Szmolyan (2001):
- `xA < xm < xM < xC`;
- `f`, `g`, `φ` are smooth (`ContDiff ℝ ⊤`);
- `f x y = 0 ↔ y = φ x` globally;
- `φ` has precisely two critical points `xm` (non-degenerate min) and `xM` (non-degenerate max),
  with jump anchor values `φ xA = φ xM` and `φ xC = φ xm`;
- `S_l` (`x < xm`) and `S_r` (`x > xM`) are attracting (`∂_x f < 0`), while `S_m` (`xm < x < xM`)
  is repelling (`∂_x f > 0`);
- both fold points satisfy `∂_{xx} f ≠ 0`, `∂_y f ≠ 0`, `g ≠ 0`;
- the slow flow `dx/dt = g(x, φ(x)) / φ'(x)` satisfies `dx/dt > 0` on `S_l` and `dx/dt < 0` on
  `S_r`. -/
@[mk_iff]
class IsRelaxationOscillator
    (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (xA xm xM xC : ℝ) : Prop where
  xA_lt_xm : xA < xm
  xm_lt_xM : xm < xM
  xM_lt_xC : xM < xC
  smooth_f : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2)
  smooth_g : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ g p.1 p.2)
  smooth_phi : ContDiff ℝ ⊤ φ
  critical_manifold_iff : ∀ x y : ℝ, f x y = 0 ↔ y = φ x
  deriv_phi_eq_zero_iff : ∀ x : ℝ, deriv φ x = 0 ↔ x = xm ∨ x = xM
  min_nondegen : 0 < deriv (deriv φ) xm
  max_nondegen : deriv (deriv φ) xM < 0
  anchor_left : φ xA = φ xM
  anchor_right : φ xC = φ xm
  attracting_left : ∀ x < xm, partialX f x (φ x) < 0
  repelling_mid : ∀ x, xm < x → x < xM → 0 < partialX f x (φ x)
  attracting_right : ∀ x > xM, partialX f x (φ x) < 0
  fold_fxx_xm : partialXX f xm (φ xm) ≠ 0
  fold_fy_xm : partialY f xm (φ xm) ≠ 0
  fold_g_xm : g xm (φ xm) ≠ 0
  fold_fxx_xM : partialXX f xM (φ xM) ≠ 0
  fold_fy_xM : partialY f xM (φ xM) ≠ 0
  fold_g_xM : g xM (φ xM) ≠ 0
  slow_flow_left : ∀ x < xm, 0 < g x (φ x) / deriv φ x
  slow_flow_right : ∀ x > xM, g x (φ x) / deriv φ x < 0

lemma isRelaxationOscillator_def (f g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (xA xm xM xC : ℝ) :
    IsRelaxationOscillator f g φ xA xm xM xC =
      (xA < xm ∧ xm < xM ∧ xM < xC ∧
        ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
        ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ g p.1 p.2) ∧
        ContDiff ℝ ⊤ φ ∧
        (∀ x y : ℝ, f x y = 0 ↔ y = φ x) ∧
        (∀ x : ℝ, deriv φ x = 0 ↔ x = xm ∨ x = xM) ∧
        0 < deriv (deriv φ) xm ∧ deriv (deriv φ) xM < 0 ∧
        φ xA = φ xM ∧ φ xC = φ xm ∧
        (∀ x < xm, partialX f x (φ x) < 0) ∧
        (∀ x, xm < x → x < xM → 0 < partialX f x (φ x)) ∧
        (∀ x > xM, partialX f x (φ x) < 0) ∧
        partialXX f xm (φ xm) ≠ 0 ∧ partialY f xm (φ xm) ≠ 0 ∧ g xm (φ xm) ≠ 0 ∧
        partialXX f xM (φ xM) ≠ 0 ∧ partialY f xM (φ xM) ≠ 0 ∧ g xM (φ xM) ≠ 0 ∧
        (∀ x < xm, 0 < g x (φ x) / deriv φ x) ∧
        (∀ x > xM, g x (φ x) / deriv φ x < 0)) :=
  propext (isRelaxationOscillator_iff f g φ xA xm xM xC)

namespace IsRelaxationOscillator

variable {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
  (h : IsRelaxationOscillator f g φ xA xm xM xC)

include h

lemma differentiable_phi : Differentiable ℝ φ :=
  h.smooth_phi.differentiable (by simp)

lemma continuous_phi : Continuous φ :=
  h.differentiable_phi.continuous

lemma continuous_deriv_phi : Continuous (deriv φ) :=
  h.smooth_phi.continuous_deriv (by simp)

lemma differentiable_deriv_phi : Differentiable ℝ (deriv φ) :=
  ((contDiff_infty_iff_deriv.mp (h.smooth_phi.of_le (by simp))).2).differentiable (by simp)

lemma continuous_f : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
  h.smooth_f.continuous

lemma continuous_g : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
  h.smooth_g.continuous

lemma hasFDerivAt_f (x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((partialX f x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (partialY f x y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) :=
    h.smooth_f.differentiable (by simp) (x, y)
  set D := fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y)
  have hDx : D (1, 0) = partialX f x y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDy : D (0, 1) = partialY f x y := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have heq : D = (partialX f x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (partialY f x y • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have huv : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hD : D p = p.1 * partialX f x y + p.2 * partialY f x y := by
      conv_lhs => rw [huv]
      rw [map_add, map_smul, map_smul, hDx, hDy, smul_eq_mul, smul_eq_mul]
    simp [hD]; ring
  rw [← heq]
  exact hdiff.hasFDerivAt

lemma hasFDerivAt_g (x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((partialX g x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (partialY g x y • ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, y) := by
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y) :=
    h.smooth_g.differentiable (by simp) (x, y)
  set D := fderiv ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x, y)
  have hDx : D (1, 0) = partialX g x y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
      (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt x h1).deriv.symm
  have hDy : D (0, 1) = partialY g x y := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt y h1).deriv.symm
  have heq : D = (partialX g x y • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (partialY g x y • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    have huv : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hD : D p = p.1 * partialX g x y + p.2 * partialY g x y := by
      conv_lhs => rw [huv]
      rw [map_add, map_smul, map_smul, hDx, hDy, smul_eq_mul, smul_eq_mul]
    simp [hD]; ring
  rw [← heq]
  exact hdiff.hasFDerivAt

lemma continuous_partialX_f : Continuous (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) := by
  have hf1 : Continuous (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)) :=
    h.smooth_f.continuous_fderiv (by simp)
  have happly : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (1, 0)) :=
    hf1.clm_apply continuous_const
  refine happly.congr fun ⟨x, y⟩ ↦ ?_
  have hd := (h.hasFDerivAt_f x y).fderiv
  simp [hd]

lemma continuous_partialY_f : Continuous (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) := by
  have hf1 : Continuous (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)) :=
    h.smooth_f.continuous_fderiv (by simp)
  have happly : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p (0, 1)) :=
    hf1.clm_apply continuous_const
  refine happly.congr fun ⟨x, y⟩ ↦ ?_
  have hd := (h.hasFDerivAt_f x y).fderiv
  simp [hd]

lemma f_phi_eq_zero (x : ℝ) : f x (φ x) = 0 :=
  (h.critical_manifold_iff x (φ x)).mpr rfl

lemma deriv_phi_xm : deriv φ xm = 0 :=
  (h.deriv_phi_eq_zero_iff xm).mpr (Or.inl rfl)

lemma deriv_phi_xM : deriv φ xM = 0 :=
  (h.deriv_phi_eq_zero_iff xM).mpr (Or.inr rfl)

lemma deriv_phi_ne_zero_left {x : ℝ} (hx : x < xm) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x).mp hz with rfl | rfl
  · exact lt_irrefl _ hx
  · exact absurd (hx.trans h.xm_lt_xM) (lt_irrefl _)

lemma deriv_phi_ne_zero_mid {x : ℝ} (hx1 : xm < x) (hx2 : x < xM) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x).mp hz with rfl | rfl
  · exact lt_irrefl _ hx1
  · exact lt_irrefl _ hx2

lemma deriv_phi_ne_zero_right {x : ℝ} (hx : xM < x) : deriv φ x ≠ 0 := by
  intro hz
  rcases (h.deriv_phi_eq_zero_iff x).mp hz with rfl | rfl
  · exact absurd (h.xm_lt_xM.trans hx) (lt_irrefl _)
  · exact lt_irrefl _ hx

/-- On the left branch `x < xm`, `φ'(x) < 0`. -/
lemma deriv_neg_left {x : ℝ} (hx : x < xm) : deriv φ x < 0 := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xm) xm :=
    (h.differentiable_deriv_phi xm).hasDerivAt
  have hlim := hd.tendsto_slope_zero_left
  have hneg_near : ∃ x₁ < xm, deriv φ x₁ < 0 := by
    have hlt : ∀ᶠ t : ℝ in 𝓝[<] 0, deriv φ (xm + t) < 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[<] 0, 0 < t⁻¹ * (deriv φ (xm + t) - deriv φ xm) :=
        hlim (Ioi_mem_nhds h.min_nondegen)
      filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
      rw [h.deriv_phi_xm, sub_zero] at ht
      have ht_neg : t < 0 := ht0
      have hmul := mul_neg_of_pos_of_neg ht ht_neg
      have heq : t⁻¹ * deriv φ (xm + t) * t = deriv φ (xm + t) := by
        field_simp [ht_neg.ne]
      linarith
    obtain ⟨t, ht1, ht0⟩ := (hlt.and self_mem_nhdsWithin).exists
    exact ⟨xm + t, by linarith [show t < 0 from ht0], ht1⟩
  obtain ⟨x₁, hx₁, hdx₁⟩ := hneg_near
  by_contra! hge
  have hle : 0 < deriv φ x := lt_of_le_of_ne hge (h.deriv_phi_ne_zero_left hx).symm
  rcases le_total x x₁ with hxx₁ | hx₁x
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hxx₁ h.continuous_deriv_phi.continuousOn
      ⟨hdx₁.le, hle.le⟩
    exact h.deriv_phi_ne_zero_left (lt_of_le_of_lt hc.2 hx₁) hcz
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hx₁x h.continuous_deriv_phi.continuousOn
      ⟨hdx₁.le, hle.le⟩
    exact h.deriv_phi_ne_zero_left (lt_of_le_of_lt hc.2 hx) hcz

/-- On the middle branch `xm < x < xM`, `0 < φ'(x)`. -/
lemma deriv_pos_mid {x : ℝ} (hx1 : xm < x) (hx2 : x < xM) : 0 < deriv φ x := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xm) xm :=
    (h.differentiable_deriv_phi xm).hasDerivAt
  have hlim := hd.tendsto_slope_zero_right
  have hpos_near : ∃ x₁ ∈ Ioo xm xM, 0 < deriv φ x₁ := by
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * (deriv φ (xm + t) - deriv φ xm) :=
      hlim (Ioi_mem_nhds h.min_nondegen)
    have hlt_xM : ∀ᶠ t : ℝ in 𝓝[>] 0, t < xM - xm :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h.xm_lt_xM))
    obtain ⟨t, ht1, ht2, ht0⟩ := (hpos.and (hlt_xM.and self_mem_nhdsWithin)).exists
    rw [h.deriv_phi_xm, sub_zero] at ht1
    refine ⟨xm + t, ⟨by linarith [show 0 < t from ht0], by linarith⟩, ?_⟩
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht0)).mp ht1
  obtain ⟨x₁, hx₁, hdx₁⟩ := hpos_near
  by_contra! hle
  have hlt : deriv φ x < 0 := lt_of_le_of_ne hle (h.deriv_phi_ne_zero_mid hx1 hx2)
  rcases le_total x x₁ with hxx₁ | hx₁x
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hxx₁ h.continuous_deriv_phi.continuousOn
      ⟨hlt.le, hdx₁.le⟩
    exact h.deriv_phi_ne_zero_mid (hx1.trans_le hc.1) (hc.2.trans_lt hx₁.2) hcz
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hx₁x h.continuous_deriv_phi.continuousOn
      ⟨hlt.le, hdx₁.le⟩
    exact h.deriv_phi_ne_zero_mid (hx₁.1.trans_le hc.1) (hc.2.trans_lt hx2) hcz

/-- On the right branch `xM < x`, `φ'(x) < 0`. -/
lemma deriv_neg_right {x : ℝ} (hx : xM < x) : deriv φ x < 0 := by
  have hd : HasDerivAt (deriv φ) (deriv (deriv φ) xM) xM :=
    (h.differentiable_deriv_phi xM).hasDerivAt
  have hlim := hd.tendsto_slope_zero_right
  have hneg_near : ∃ x₁ > xM, deriv φ x₁ < 0 := by
    have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (deriv φ (xM + t) - deriv φ xM) < 0 :=
      hlim (Iio_mem_nhds h.max_nondegen)
    obtain ⟨t, ht1, ht0⟩ := (hneg.and self_mem_nhdsWithin).exists
    rw [h.deriv_phi_xM, sub_zero] at ht1
    refine ⟨xM + t, by linarith [show 0 < t from ht0], ?_⟩
    have ht_pos : 0 < t := ht0
    have := mul_neg_of_neg_of_pos ht1 ht_pos
    have heq : t⁻¹ * deriv φ (xM + t) * t = deriv φ (xM + t) := by
      field_simp [ht_pos.ne']
    linarith
  obtain ⟨x₁, hx₁, hdx₁⟩ := hneg_near
  by_contra! hge
  have hpos : 0 < deriv φ x := lt_of_le_of_ne hge (h.deriv_phi_ne_zero_right hx).symm
  rcases le_total x x₁ with hxx₁ | hx₁x
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hxx₁ h.continuous_deriv_phi.continuousOn
      ⟨hdx₁.le, hpos.le⟩
    exact h.deriv_phi_ne_zero_right (lt_of_lt_of_le hx hc.1) hcz
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hx₁x h.continuous_deriv_phi.continuousOn
      ⟨hdx₁.le, hpos.le⟩
    exact h.deriv_phi_ne_zero_right (lt_of_lt_of_le hx₁ hc.1) hcz

lemma phi_lt_phi_xM_of_Ioo {x : ℝ} (hx1 : xA < x) (hx2 : x < xM) : φ x < φ xM := by
  have hanti : StrictAntiOn φ (Iic xm) :=
    strictAntiOn_of_deriv_neg (convex_Iic xm) h.continuous_phi.continuousOn fun t ht ↦ by
      rw [interior_Iic] at ht; exact h.deriv_neg_left ht
  have hmono : StrictMonoOn φ (Icc xm xM) :=
    strictMonoOn_of_deriv_pos (convex_Icc xm xM) h.continuous_phi.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; exact h.deriv_pos_mid ht.1 ht.2
  rcases le_or_gt x xm with hle | hgt
  · have := hanti (show xA ≤ xm from h.xA_lt_xm.le) hle hx1
    rwa [h.anchor_left] at this
  · exact hmono ⟨hgt.le, hx2.le⟩ (right_mem_Icc.mpr h.xm_lt_xM.le) hx2

lemma phi_xm_lt_of_Ioo {x : ℝ} (hx1 : xm < x) (hx2 : x < xC) : φ xm < φ x := by
  have hmono : StrictMonoOn φ (Icc xm xM) :=
    strictMonoOn_of_deriv_pos (convex_Icc xm xM) h.continuous_phi.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; exact h.deriv_pos_mid ht.1 ht.2
  have hanti : StrictAntiOn φ (Ici xM) :=
    strictAntiOn_of_deriv_neg (convex_Ici xM) h.continuous_phi.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; exact h.deriv_neg_right ht
  rcases le_or_gt x xM with hle | hgt
  · exact hmono (left_mem_Icc.mpr h.xm_lt_xM.le) ⟨hx1.le, hle⟩ hx1
  · have := hanti hgt.le (show xM ≤ xC from h.xM_lt_xC.le) hx2
    rwa [h.anchor_right] at this

lemma phi_xm_lt_phi_xM : φ xm < φ xM :=
  h.phi_lt_phi_xM_of_Ioo h.xA_lt_xm h.xm_lt_xM

/-- Implicit-function identity `∂_x f(x, φ x) + ∂_y f(x, φ x) * φ'(x) = 0` along the critical
manifold. -/
lemma partialX_add_partialY_mul_deriv (x : ℝ) :
    partialX f x (φ x) + partialY f x (φ x) * deriv φ x = 0 := by
  have hcomp : HasDerivAt (fun u ↦ f u (φ u))
      (partialX f x (φ x) * 1 + partialY f x (φ x) * deriv φ x) x := by
    have hcurve : HasDerivAt (fun u ↦ (u, φ u)) (1, deriv φ x) x :=
      (hasDerivAt_id' x).prodMk (h.differentiable_phi x).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f x (φ x)).comp_hasDerivAt x hcurve
  have hzero : HasDerivAt (fun u ↦ f u (φ u)) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ h.f_phi_eq_zero u)
  simpa only [mul_one] using hcomp.unique hzero

/-- Everywhere along the critical manifold `S`, `∂_y f(x, φ x) < 0`. -/
lemma partialY_neg_on_manifold (x : ℝ) : partialY f x (φ x) < 0 := by
  have hid := h.partialX_add_partialY_mul_deriv
  have hlt : ∀ t : ℝ, t ≠ xm → t ≠ xM → partialY f t (φ t) < 0 := fun t htm htM ↦ by
    rcases lt_trichotomy t xm with ht1 | rfl | ht2
    · have h1 := h.attracting_left t ht1
      have h2 := h.deriv_neg_left ht1
      have h3 := hid t
      nlinarith
    · exact absurd rfl htm
    · rcases lt_trichotomy t xM with ht3 | rfl | ht4
      · have h1 := h.repelling_mid t ht2 ht3
        have h2 := h.deriv_pos_mid ht2 ht3
        have h3 := hid t
        nlinarith
      · exact absurd rfl htM
      · have h1 := h.attracting_right t ht4
        have h2 := h.deriv_neg_right ht4
        have h3 := hid t
        nlinarith
  have hle : partialY f x (φ x) ≤ 0 := by
    by_cases hxm : x = xm
    · subst hxm
      have hcont : Continuous (fun t ↦ partialY f t (φ t)) :=
        h.continuous_partialY_f.comp (continuous_id.prodMk h.continuous_phi)
      have hlt_ev : ∀ᶠ t in 𝓝[<] x, partialY f t (φ t) < 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < x)
        exact hlt t ht.ne (ht.trans h.xm_lt_xM).ne
      exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hlt_ev.mono fun _ ht ↦ ht.le)
    · by_cases hxM : x = xM
      · subst hxM
        have hcont : Continuous (fun t ↦ partialY f t (φ t)) :=
          h.continuous_partialY_f.comp (continuous_id.prodMk h.continuous_phi)
        have hlt_ev : ∀ᶠ t in 𝓝[>] x, partialY f t (φ t) < 0 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
          exact hlt t (h.xm_lt_xM.trans ht).ne' ht.ne'
        exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hlt_ev.mono fun _ ht ↦ ht.le)
      · exact (hlt x hxm hxM).le
  by_cases hxm : x = xm
  · subst hxm; exact lt_of_le_of_ne hle h.fold_fy_xm
  · by_cases hxM : x = xM
    · subst hxM; exact lt_of_le_of_ne hle h.fold_fy_xM
    · exact hlt x hxm hxM

/-- Above the critical manifold (`φ x < y`), `f x y < 0`. -/
lemma f_lt_zero_of_gt {x y : ℝ} (hy : φ x < y) : f x y < 0 := by
  have hfy : partialY f x (φ x) < 0 := h.partialY_neg_on_manifold x
  have hdiff : Differentiable ℝ (fun v ↦ f x v) := fun v ↦
    ((h.hasFDerivAt_f x v).comp_hasDerivAt v
      ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))).differentiableAt
  have hd : HasDerivAt (fun v ↦ f x v) (partialY f x (φ x)) (φ x) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f x (φ x)).comp_hasDerivAt (φ x)
        ((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id' (φ x)))
  have hneg_near : ∃ y₁ > φ x, f x y₁ < 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f x (φ x + t) - f x (φ x)) < 0 :=
      hd.tendsto_slope_zero_right (Iio_mem_nhds hfy)
    obtain ⟨t, ht1, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [h.f_phi_eq_zero x, sub_zero] at ht1
    refine ⟨φ x + t, by linarith [show 0 < t from ht0], ?_⟩
    have := mul_pos (show 0 < t from ht0) (neg_pos.mpr ht1)
    nlinarith [mul_inv_cancel₀ (show t ≠ 0 from ht0.ne')]
  obtain ⟨y₁, hy₁, hfy₁⟩ := hneg_near
  have hne : ∀ z : ℝ, z > φ x → f x z ≠ 0 := fun z hz h0 ↦
    hz.ne' ((h.critical_manifold_iff x z).mp h0)
  by_contra! hge
  have hpos : 0 < f x y := lt_of_le_of_ne hge (hne y hy).symm
  have hcont : Continuous (fun v ↦ f x v) := hdiff.continuous
  rcases le_total y y₁ with hyy₁ | hy₁y
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hyy₁ hcont.continuousOn ⟨hfy₁.le, hpos.le⟩
    exact hne c (lt_of_lt_of_le hy hc.1) hcz
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hy₁y hcont.continuousOn ⟨hfy₁.le, hpos.le⟩
    exact hne c (lt_of_lt_of_le hy₁ hc.1) hcz

/-- Below the critical manifold (`y < φ x`), `0 < f x y`. -/
lemma f_gt_zero_of_lt {x y : ℝ} (hy : y < φ x) : 0 < f x y := by
  have hfy : partialY f x (φ x) < 0 := h.partialY_neg_on_manifold x
  have hdiff : Differentiable ℝ (fun v ↦ f x v) := fun v ↦
    ((h.hasFDerivAt_f x v).comp_hasDerivAt v
      ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))).differentiableAt
  have hd : HasDerivAt (fun v ↦ f x v) (partialY f x (φ x)) (φ x) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (h.hasFDerivAt_f x (φ x)).comp_hasDerivAt (φ x)
        ((hasDerivAt_const (φ x) x).prodMk (hasDerivAt_id' (φ x)))
  have hpos_near : ∃ y₁ < φ x, 0 < f x y₁ := by
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 0, t⁻¹ * (f x (φ x + t) - f x (φ x)) < 0 :=
      hd.tendsto_slope_zero_left (Iio_mem_nhds hfy)
    obtain ⟨t, ht1, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [h.f_phi_eq_zero x, sub_zero] at ht1
    refine ⟨φ x + t, by linarith [show t < 0 from ht0], ?_⟩
    have ht_neg : t < 0 := ht0
    have := mul_pos (neg_pos.mpr ht1) (neg_pos.mpr ht_neg)
    have heq : -(t⁻¹ * f x (φ x + t)) * (-t) = f x (φ x + t) := by
      field_simp [ht_neg.ne]
    nlinarith
  obtain ⟨y₁, hy₁, hfy₁⟩ := hpos_near
  have hne : ∀ z : ℝ, z < φ x → f x z ≠ 0 := fun z hz h0 ↦
    hz.ne ((h.critical_manifold_iff x z).mp h0)
  by_contra! hle
  have hneg : f x y < 0 := lt_of_le_of_ne hle (hne y hy)
  have hcont : Continuous (fun v ↦ f x v) := hdiff.continuous
  rcases le_total y y₁ with hyy₁ | hy₁y
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hyy₁ hcont.continuousOn ⟨hneg.le, hfy₁.le⟩
    exact hne c (lt_of_le_of_lt hc.2 hy₁) hcz
  · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hy₁y hcont.continuousOn ⟨hneg.le, hfy₁.le⟩
    exact hne c (lt_of_le_of_lt hc.2 hy) hcz

lemma g_neg_left {x : ℝ} (hx : x < xm) : g x (φ x) < 0 := by
  have hs := h.slow_flow_left x hx
  have hd := h.deriv_neg_left hx
  rcases div_pos_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 hd.not_gt
  · exact h1

lemma g_pos_right {x : ℝ} (hx : xM < x) : 0 < g x (φ x) := by
  have hs := h.slow_flow_right x hx
  have hd := h.deriv_neg_right hx
  rcases div_neg_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd h2 hd.not_gt

lemma g_xm_neg : g xm (φ xm) < 0 := by
  have hcont : Continuous (fun t ↦ g t (φ t)) :=
    h.continuous_g.comp (continuous_id.prodMk h.continuous_phi)
  have hle : g xm (φ xm) ≤ 0 := by
    refine le_of_tendsto
      (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio xm))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < xm)
    exact (h.g_neg_left ht).le
  exact lt_of_le_of_ne hle h.fold_g_xm

lemma g_xM_pos : 0 < g xM (φ xM) := by
  have hcont : Continuous (fun t ↦ g t (φ t)) :=
    h.continuous_g.comp (continuous_id.prodMk h.continuous_phi)
  have hge : 0 ≤ g xM (φ xM) := by
    refine ge_of_tendsto
      (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi xM))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : xM < t)
    exact (h.g_pos_right ht).le
  exact lt_of_le_of_ne hge h.fold_g_xM.symm

lemma g_neg_le_xm {x : ℝ} (hx : x ≤ xm) : g x (φ x) < 0 := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact h.g_neg_left hlt
  · exact h.g_xm_neg

lemma g_pos_ge_xM {x : ℝ} (hx : xM ≤ x) : 0 < g x (φ x) := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact h.g_pos_right hlt
  · exact h.g_xM_pos

/-! ## 3. Equilibrium Localization, Uniqueness, and Instability (Lemma 3.2) -/

/-- Every equilibrium `(x, y)` of `slowFastField ε f g` (`ε ≠ 0`) lies strictly on the repelling
middle branch `S_m` (`xm < x < xM ∧ y = φ x`). -/
lemma equilibrium_mem_mid {ε x y : ℝ} (hε : ε ≠ 0)
    (heq : slowFastField ε f g (x, y) = 0) : xm < x ∧ x < xM ∧ y = φ x := by
  have hf0 : f x y = 0 := by
    have := congrArg Prod.fst heq
    simpa [slowFastField_apply, div_eq_zero_iff, hε] using this
  have hg0 : g x y = 0 := by
    have := congrArg Prod.snd heq
    simpa [slowFastField_apply] using this
  obtain rfl : y = φ x := (h.critical_manifold_iff x y).mp hf0
  refine ⟨?_, ?_, rfl⟩
  · by_contra! hle
    exact (h.g_neg_le_xm hle).ne hg0
  · by_contra! hge
    exact (h.g_pos_ge_xM hge).ne' hg0

/-- Existence of at least one equilibrium on the repelling middle branch `S_m` for every `ε : ℝ`
(Lemma 3.2, first part). -/
theorem exists_equilibrium_mid (ε : ℝ) :
    ∃ x ∈ Ioo xm xM, slowFastField ε f g (x, φ x) = 0 := by
  have hcont : Continuous (fun t ↦ g t (φ t)) :=
    h.continuous_g.comp (continuous_id.prodMk h.continuous_phi)
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo h.xm_lt_xM.le hcont.continuousOn
    ⟨h.g_xm_neg, h.g_xM_pos⟩
  refine ⟨x, hx, ?_⟩
  ext
  · simp [slowFastField_apply, h.f_phi_eq_zero]
  · simp [slowFastField_apply, hgx]

/-- For an affine slow field `g x y = x + μ * y + λ` with `μ ≤ 0` and `|μ|` sufficiently small
(`∀ x ∈ [xm, xM], 0 < 1 + μ * deriv φ x`), there exists a unique equilibrium `E` of
`slowFastField ε f g`, and `E` lies strictly on `S_m`. -/
theorem existsUnique_equilibrium_affine {μ lam : ℝ}
    (hg_eq : ∀ x y, g x y = x + μ * y + lam)
    (hmu_small : ∀ x ∈ Icc xm xM, 0 < 1 + μ * deriv φ x) {ε : ℝ} :
    ∃! p : ℝ × ℝ, slowFastField ε f g p = 0 ∧ xm < p.1 ∧ p.1 < xM ∧ p.2 = φ p.1 := by
  obtain ⟨xStar, hxStar_mem, hE⟩ := h.exists_equilibrium_mid ε
  refine ⟨(xStar, φ xStar), ⟨hE, hxStar_mem.1, hxStar_mem.2, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨heq, hx1, hx2, hy⟩
  dsimp only at hx1 hx2 hy
  subst hy
  have hx_eq : g x (φ x) = 0 := by simpa [slowFastField_apply] using congrArg Prod.snd heq
  have hxStar_eq : g xStar (φ xStar) = 0 := by
    simpa [slowFastField_apply] using congrArg Prod.snd hE
  have hmono : StrictMonoOn (fun t ↦ g t (φ t)) (Icc xm xM) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc xm xM)
      (h.continuous_g.comp (continuous_id.prodMk h.continuous_phi)).continuousOn fun t ht ↦ ?_
    have hd : HasDerivAt (fun s ↦ s + μ * φ s + lam) (1 + μ * deriv φ t) t :=
      (((hasDerivAt_id' t).add ((h.differentiable_phi t).hasDerivAt.const_mul μ)).add_const lam)
    have hfun : (fun s ↦ g s (φ s)) = (fun s ↦ s + μ * φ s + lam) :=
      funext fun s ↦ hg_eq s (φ s)
    rw [hfun, hd.deriv]
    exact hmu_small t (interior_subset ht)
  have hxeq : x = xStar := by
    rcases lt_trichotomy x xStar with hlt | rfl | hgt
    · exact absurd (hx_eq.trans hxStar_eq.symm)
        (hmono ⟨hx1.le, hx2.le⟩ (Ioo_subset_Icc_self hxStar_mem) hlt).ne
    · rfl
    · exact absurd (hxStar_eq.trans hx_eq.symm)
        (hmono (Ioo_subset_Icc_self hxStar_mem) ⟨hx1.le, hx2.le⟩ hgt).ne
  rw [hxeq]

end IsRelaxationOscillator

end OscillatorClass

/-! ## 4. Uniqueness and Instability of the Affine Middle-Branch Equilibrium -/


section AffineEquilibrium

/-- Under `IsRelaxationOscillator` and `g x y = x + μ * y + λ` with `μ ≤ 0` and `|μ|`
sufficiently small (`0 < 1 + μ * φ'(x)` on `[xm, xM]`), the unique equilibrium `E = (x*, φ x*)` is
unstable (`¬ IsLyapunovStable`) for every `ε > 0` satisfying `μ * ε + ∂_x f(x*, φ x*) > 0`
(in particular for all `ε > 0` when `μ = 0`, and for all sufficiently small `ε > 0` when `μ < 0`).
-/
theorem IsRelaxationOscillator.not_isLyapunovStable_equilibrium_affine
    {f g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {xA xm xM xC : ℝ}
    (h : IsRelaxationOscillator f g φ xA xm xM xC)
    {μ lam ε : ℝ}
    (hg_eq : ∀ x y, g x y = x + μ * y + lam)
    (hmu_small : ∀ x ∈ Icc xm xM, 0 < 1 + μ * deriv φ x)
    (hε_pos : 0 < ε)
    (hε_small : ∀ x ∈ Ioo xm xM, g x (φ x) = 0 → 0 < partialX f x (φ x) / ε + μ) :
    ∃ E : ℝ × ℝ, slowFastField ε f g E = 0 ∧ xm < E.1 ∧ E.1 < xM ∧ E.2 = φ E.1 ∧
      ¬ IsLyapunovStable (slowFastField ε f g) E := by
  obtain ⟨E, ⟨hE0, hE1, hE2, hE3⟩, _⟩ :=
    h.existsUnique_equilibrium_affine (ε := ε) hg_eq hmu_small
  refine ⟨E, hE0, hE1, hE2, hE3, ?_⟩
  have hgE : g E.1 (φ E.1) = 0 := by
    have := congrArg Prod.snd hE0
    simpa [slowFastField_apply, hE3] using this
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => partialX f E.1 E.2 / ε
      | 0, 1 => partialY f E.1 E.2 / ε
      | 1, 0 => 1
      | 1, 1 => μ
  have hv_c1 : ContDiffAt ℝ 1 (slowFastField ε f g) E := by
    have hf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε) :=
      (h.smooth_f.of_le (by simp)).div_const ε
    have hg1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 p.2) := h.smooth_g.of_le (by simp)
    exact (hf1.prodMk hg1).contDiffAt
  have hv' : HasFDerivAt (slowFastField ε f g) (prodMatrixCLM M) E := by
    have hf' : HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2 / ε)
        ((ε⁻¹) • (partialX f E.1 E.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialY f E.1 E.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) E := by
      have hm := (h.hasFDerivAt_f E.1 E.2).const_mul (ε⁻¹)
      refine hm.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
      simp [div_eq_mul_inv, mul_comm]
    have hg' : HasFDerivAt (fun p : ℝ × ℝ ↦ g p.1 p.2)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ) E := by
      have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ +
        μ • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := E)).add_const lam
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
      · simp [hg_eq p.1 p.2]
      · refine ContinuousLinearMap.ext fun p ↦ ?_; simp [one_smul]
    have hpair := hf'.prodMk hg'
    refine hpair.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    ext <;> simp [M, prodMatrixCLM_apply, div_eq_mul_inv]; ring
  have htr : 0 < M.trace := by
    have ht := hε_small E.1 ⟨hE1, hE2⟩ hgE
    rw [Matrix.trace_fin_two]
    simpa [M, hE3] using ht
  have hdet : 0 < M.det := by
    have hfx : 0 < partialX f E.1 (φ E.1) := h.repelling_mid E.1 hE1 hE2
    have hφ' : 0 < deriv φ E.1 := h.deriv_pos_mid hE1 hE2
    have hid := h.partialX_add_partialY_mul_deriv E.1
    have hmu1 : 0 < 1 + μ * deriv φ E.1 := hmu_small E.1 ⟨hE1.le, hE2.le⟩
    have hfy_eq : partialY f E.1 (φ E.1) = -(partialX f E.1 (φ E.1)) / deriv φ E.1 := by
      field_simp [hφ'.ne']; linarith
    rw [Matrix.det_fin_two]
    dsimp [M]
    rw [hE3, hfy_eq]
    have hcalc : partialX f E.1 (φ E.1) / ε * μ -
        (-partialX f E.1 (φ E.1) / deriv φ E.1) / ε * 1 =
        (partialX f E.1 (φ E.1) / (ε * deriv φ E.1)) * (1 + μ * deriv φ E.1) := by
      field_simp [hε_pos.ne', hφ'.ne']; ring
    rw [hcalc]
    exact mul_pos (div_pos hfx (mul_pos hε_pos hφ')) hmu1
  exact not_isLyapunovStable_of_contDiffAt_trace_pos_det_pos hE0 hv_c1 hv' htr hdet

end AffineEquilibrium

/-! ## 6. Concrete Active and Sharpness Witnesses Under Standard Lean Axioms -/

section Witnesses

/-- Shifted cubic manifold `φ(x) = -(x - 1)³ + 6(x - 1)² - 9(x - 1) + 5` lying strictly in
`(0, ∞)²` with extrema at `xm = 2`, `xM = 4` and jump anchors at `xA = 1`, `xC = 5`. -/
def shiftedCubicPhi (x : ℝ) : ℝ :=
  -(x - 1) ^ 3 + 6 * (x - 1) ^ 2 - 9 * (x - 1) + 5

lemma shiftedCubicPhi_def :
    shiftedCubicPhi = fun x ↦ -(x - 1) ^ 3 + 6 * (x - 1) ^ 2 - 9 * (x - 1) + 5 := rfl

@[simp, grind =] lemma shiftedCubicPhi_apply (x : ℝ) :
    shiftedCubicPhi x = -(x - 1) ^ 3 + 6 * (x - 1) ^ 2 - 9 * (x - 1) + 5 := rfl

/-- Fast vector-field component `f(x, y) = shiftedCubicPhi x - y`. -/
def shiftedCubicF (x y : ℝ) : ℝ := shiftedCubicPhi x - y

lemma shiftedCubicF_def : shiftedCubicF = fun x y ↦ shiftedCubicPhi x - y := rfl

@[simp, grind =] lemma shiftedCubicF_apply (x y : ℝ) :
    shiftedCubicF x y = shiftedCubicPhi x - y := rfl

/-- Slow vector-field component `g(x, y) = x - 3` (`μ = 0`, `λ = -3`). -/
def shiftedCubicG (x _y : ℝ) : ℝ := x - 3

lemma shiftedCubicG_def : shiftedCubicG = fun x _ ↦ x - 3 := rfl

@[simp, grind =] lemma shiftedCubicG_apply (x y : ℝ) : shiftedCubicG x y = x - 3 := rfl

private lemma hasDerivAt_shiftedCubicPhi (x : ℝ) :
    HasDerivAt shiftedCubicPhi (-3 * (x - 2) * (x - 4)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have h3 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 3) (((3 : ℕ) : ℝ) * (x - 1) ^ (3 - 1) * 1) x :=
    h1.pow 3
  have h2 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (((2 : ℕ) : ℝ) * (x - 1) ^ (2 - 1) * 1) x :=
    h1.pow 2
  have hd := (((h3.neg.add (h2.const_mul 6)).sub (h1.const_mul 9)).add_const 5)
  refine hd.congr_deriv ?_
  norm_num; ring

private lemma hasDerivAt_deriv_shiftedCubicPhi (x : ℝ) :
    HasDerivAt (deriv shiftedCubicPhi) (-6 * (x - 3)) x := by
  have heq : deriv shiftedCubicPhi = fun u ↦ -3 * (u - 2) * (u - 4) :=
    funext fun u ↦ (hasDerivAt_shiftedCubicPhi u).deriv
  rw [heq]
  have hd := (((hasDerivAt_id' x).sub_const 2).const_mul (-3)).mul ((hasDerivAt_id' x).sub_const 4)
  refine hd.congr_deriv ?_
  ring

/-- The shifted cubic system `(shiftedCubicF, shiftedCubicG, shiftedCubicPhi, 1, 2, 4, 5)`
satisfies `ODE.IsRelaxationOscillator` unconditionally under standard Lean axioms, with
its singular cycle `singularCycleClosure` contained in the strict first quadrant `(0, ∞)²`. -/
theorem isRelaxationOscillator_shiftedCubic :
    IsRelaxationOscillator shiftedCubicF shiftedCubicG shiftedCubicPhi 1 2 4 5 ∧
      singularCycleClosure shiftedCubicPhi 1 2 4 5 ⊆ Ioi 0 ×ˢ Ioi 0 := by
  have hderiv : ∀ x : ℝ, deriv shiftedCubicPhi x = -3 * (x - 2) * (x - 4) :=
    fun x ↦ (hasDerivAt_shiftedCubicPhi x).deriv
  have hderiv2 : ∀ x : ℝ, deriv (deriv shiftedCubicPhi) x = -6 * (x - 3) :=
    fun x ↦ (hasDerivAt_deriv_shiftedCubicPhi x).deriv
  have hfx : ∀ x y : ℝ, partialX shiftedCubicF x y = -3 * (x - 2) * (x - 4) := fun x y ↦ by
    rw [partialX_def]
    have hd : HasDerivAt (fun u ↦ shiftedCubicPhi u - y) (-3 * (x - 2) * (x - 4)) x :=
      (hasDerivAt_shiftedCubicPhi x).sub_const y
    exact hd.deriv
  have hfy : ∀ x y : ℝ, partialY shiftedCubicF x y = -1 := fun x y ↦ by
    rw [partialY_def]
    have hd : HasDerivAt (fun v ↦ shiftedCubicPhi x - v) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub (shiftedCubicPhi x)
    exact hd.deriv
  have hfxx : ∀ x y : ℝ, partialXX shiftedCubicF x y = -6 * (x - 3) := fun x y ↦ by
    rw [partialXX_def]
    simp_rw [hfx]
    have hd := (((hasDerivAt_id' x).sub_const 2).const_mul (-3)).mul
      ((hasDerivAt_id' x).sub_const 4)
    refine (hd.congr_deriv (by ring)).deriv
  have hsetup : IsRelaxationOscillator shiftedCubicF shiftedCubicG shiftedCubicPhi 1 2 4 5 :=
    { xA_lt_xm := by norm_num
      xm_lt_xM := by norm_num
      xM_lt_xC := by norm_num
      smooth_f := by
        unfold shiftedCubicF shiftedCubicPhi
        fun_prop
      smooth_g := by
        unfold shiftedCubicG
        fun_prop
      smooth_phi := by
        unfold shiftedCubicPhi
        fun_prop
      critical_manifold_iff := fun x y ↦ by
        rw [shiftedCubicF_apply, sub_eq_zero, eq_comm]
      deriv_phi_eq_zero_iff := fun x ↦ by
        rw [hderiv]; simp [mul_eq_zero, sub_eq_zero]
      min_nondegen := by rw [hderiv2]; norm_num
      max_nondegen := by rw [hderiv2]; norm_num
      anchor_left := by norm_num [shiftedCubicPhi]
      anchor_right := by norm_num [shiftedCubicPhi]
      attracting_left := fun x hx ↦ by rw [hfx]; nlinarith
      repelling_mid := fun x hx1 hx2 ↦ by rw [hfx]; nlinarith
      attracting_right := fun x hx ↦ by rw [hfx]; nlinarith
      fold_fxx_xm := by rw [hfxx]; norm_num
      fold_fy_xm := by rw [hfy]; norm_num
      fold_g_xm := by norm_num [shiftedCubicG]
      fold_fxx_xM := by rw [hfxx]; norm_num
      fold_fy_xM := by rw [hfy]; norm_num
      fold_g_xM := by norm_num [shiftedCubicG]
      slow_flow_left := fun x hx ↦ by
        rw [hderiv]; simp only [shiftedCubicG]
        exact div_pos_of_neg_of_neg (by linarith) (by nlinarith)
      slow_flow_right := fun x hx ↦ by
        rw [hderiv]; simp only [shiftedCubicG]
        exact div_neg_of_pos_of_neg (by linarith) (by nlinarith) }
  refine ⟨hsetup, ?_⟩
  have hphi_pos : ∀ x ∈ Icc (1 : ℝ) 5, 0 < shiftedCubicPhi x := fun x hx ↦ by
    have hfact : shiftedCubicPhi x = (x - 2) ^ 2 * (5 - x) + 1 := by
      dsimp [shiftedCubicPhi]; ring
    rw [hfact]
    have : 0 ≤ (x - 2) ^ 2 * (5 - x) := mul_nonneg (sq_nonneg _) (by linarith [hx.2])
    linarith
  rintro ⟨x, y⟩ (((⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩) | ⟨hx, hy⟩)
  · dsimp only at hx hy; subst y; rw [mem_Icc] at hx; rw [mem_prod, mem_Ioi, mem_Ioi]
    exact ⟨by linarith [hx.1], hphi_pos x ⟨hx.1, by linarith [hx.2]⟩⟩
  · dsimp only at hx hy; subst y; rw [mem_Icc] at hx; rw [mem_prod, mem_Ioi, mem_Ioi]
    exact ⟨by linarith [hx.1], by norm_num [shiftedCubicPhi]⟩
  · dsimp only at hx hy; subst y; rw [mem_Icc] at hx; rw [mem_prod, mem_Ioi, mem_Ioi]
    exact ⟨by linarith [hx.1], hphi_pos x ⟨by linarith [hx.1], hx.2⟩⟩
  · dsimp only at hx hy; subst y; rw [mem_Icc] at hx; rw [mem_prod, mem_Ioi, mem_Ioi]
    exact ⟨by linarith [hx.1], by norm_num [shiftedCubicPhi]⟩

/-- **Sharpness counterexample 1 (violating slow-flow orientation on `S_r`)**: replacing
`g(x, y) = x - 3` by `g_bad(x, y) = x - 5` keeps `S_l, S_m, S_r`, `f`, and `φ` intact, but
breaks `slow_flow_right` and places a locally asymptotically stable equilibrium `(5, 1)` on `S_r`
for `ε = 1`. -/
theorem exists_shiftedCubic_stable_equilibrium_of_bad_slowFlow :
    let gBad : ℝ → ℝ → ℝ := fun x _ ↦ x - 5
    ¬ IsRelaxationOscillator shiftedCubicF gBad shiftedCubicPhi 1 2 4 5 ∧
      IsLocallyAsymptoticallyStable (slowFastField 1 shiftedCubicF gBad) (5, 1) := by
  intro gBad
  refine ⟨fun hbad ↦ ?_, ?_⟩
  · have h5 := hbad.g_pos_right (show (4 : ℝ) < 5 by norm_num)
    norm_num [gBad] at h5
  · let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -9 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
    have hv0 : slowFastField 1 shiftedCubicF gBad (5, 1) = 0 := by
      ext <;> norm_num [slowFastField_apply, shiftedCubicF, shiftedCubicPhi, gBad]
    have hv' : HasFDerivAt (slowFastField 1 shiftedCubicF gBad) (prodMatrixCLM M) (5, 1) := by
      have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ shiftedCubicF p.1 p.2 / 1)
          ((-9 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (5, 1) := by
        have h1 : HasDerivAt shiftedCubicPhi (-9) 5 :=
          (hasDerivAt_shiftedCubicPhi 5).congr_deriv (by norm_num)
        have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ shiftedCubicPhi p.1 - p.2)
            ((-9 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (5, 1) := by
          have hd := (h1.comp_hasFDerivAt (5, 1)
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          refine hd.congr_fderiv ?_
          refine ContinuousLinearMap.ext fun p ↦ ?_; simp; ring
        simpa [shiftedCubicF, div_one] using h2
      have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ gBad p.1 p.2)
          ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (5, 1) := by
        simpa [gBad] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 5
      refine (hf.prodMk hg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> simp [M, prodMatrixCLM_apply]
    exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hv0 hv'
      (by norm_num [M, Matrix.trace_fin_two]) (by norm_num [M, Matrix.det_fin_two])

/-- **Sharpness counterexample 2 (violating middle-branch repelling / fold sign)**: inverting the
cubic manifold to `φ_bad(x) = 10 - shiftedCubicPhi x` and setting `f_bad(x, y) = φ_bad x - y`
keeps `g(x, y) = x - 3` unchanged, flips `repelling_mid` so `∂_x f_bad < 0` on `S_m`, and turns
the unique equilibrium `(3, 7)` on `S_m` into a locally asymptotically stable equilibrium for
`ε = 1`. -/
theorem exists_shiftedCubic_stable_equilibrium_of_flipped_fast :
    let phiBad : ℝ → ℝ := fun x ↦ 10 - shiftedCubicPhi x
    let fBad : ℝ → ℝ → ℝ := fun x y ↦ phiBad x - y
    ¬ IsRelaxationOscillator fBad shiftedCubicG phiBad 1 2 4 5 ∧
      IsLocallyAsymptoticallyStable (slowFastField 1 fBad shiftedCubicG) (3, 7) := by
  intro phiBad fBad
  refine ⟨fun hbad ↦ ?_, ?_⟩
  · have h3 := hbad.repelling_mid 3 (by norm_num) (by norm_num)
    have hd2 : HasDerivAt (fun u : ℝ ↦ fBad u (phiBad 3)) (-3) 3 := by
      have h0 : HasDerivAt phiBad (-3) 3 :=
        ((hasDerivAt_shiftedCubicPhi 3).const_sub 10).congr_deriv (by norm_num)
      exact (h0.sub_const (phiBad 3)).congr_deriv (by ring)
    rw [partialX_def, hd2.deriv] at h3
    norm_num at h3
  · let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ match i, j with | 0, 0 => -3 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
    have hv0 : slowFastField 1 fBad shiftedCubicG (3, 7) = 0 := by
      ext <;> norm_num [slowFastField_apply, fBad, phiBad, shiftedCubicPhi, shiftedCubicG]
    have hv' : HasFDerivAt (slowFastField 1 fBad shiftedCubicG) (prodMatrixCLM M) (3, 7) := by
      have hf : HasFDerivAt (fun p : ℝ × ℝ ↦ fBad p.1 p.2 / 1)
          ((-3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (3, 7) := by
        have h1 : HasDerivAt phiBad (-3) 3 :=
          ((hasDerivAt_shiftedCubicPhi 3).const_sub 10).congr_deriv (by norm_num)
        have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ phiBad p.1 - p.2)
            ((-3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (3, 7) := by
          have hd := (h1.comp_hasFDerivAt (3, 7)
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          refine hd.congr_fderiv ?_
          refine ContinuousLinearMap.ext fun p ↦ ?_; simp; ring
        simpa [fBad, div_one] using h2
      have hg : HasFDerivAt (fun p : ℝ × ℝ ↦ shiftedCubicG p.1 p.2)
          ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (3, 7) := by
        simpa [shiftedCubicG] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.sub_const 3
      refine (hf.prodMk hg).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun p ↦ ?_
      ext <;> simp [M, prodMatrixCLM_apply]
    exact isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hv0 hv'
      (by norm_num [M, Matrix.trace_fin_two]) (by norm_num [M, Matrix.det_fin_two])

end Witnesses

end ODE

end
