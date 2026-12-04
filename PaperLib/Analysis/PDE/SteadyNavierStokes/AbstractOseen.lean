/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FixedPoint.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Abstract Oseen–Picard Operators, Steady Navier–Stokes Stability, and Discrete Stokes Bounds

Domain-agnostic variational theory of steady incompressible Navier–Stokes equations, Oseen–Picard
linearizations, dual form norms, finite-dimensional and Hilbert Lax–Milgram well-posedness,
small-data contraction/existence, large-data non-uniqueness, and abstract discrete Stokes
higher-order bounds over a real vector space equipped with parameterized inner-product forms.

## Main declarations

- **Dual form norm**: `TauCeti.PDE.dualFormNorm`, `TauCeti.PDE.dualFormNorm_le_of_forall_le`,
  `TauCeti.PDE.abs_apply_le_dualFormNorm_mul`,
  `TauCeti.PDE.dualFormNorm_bddAbove_of_finiteDimensional`,
  `TauCeti.PDE.abs_apply_le_dualFormNorm_mul_of_finiteDimensional`,
  `TauCeti.PDE.dualFormNorm_apply_left`.
- **Variational predicates & parameter**: `TauCeti.PDE.IsWeakSteadyNSSolution`,
  `TauCeti.PDE.IsOseenPicardStep`, `TauCeti.PDE.oseenKappa`,
  `TauCeti.PDE.isWeakSteadyNSSolution_iff_isOseenPicardStep_self`, plus positive/negative witnesses.
- **Stability, contraction, uniqueness & non-uniqueness**:
  `TauCeti.PDE.formNorm_le_of_isOseenPicardStep`,
  `TauCeti.PDE.formNorm_le_of_isWeakSteadyNSSolution`,
  `TauCeti.PDE.formNorm_sub_le_of_isOseenPicardStep`,
  `TauCeti.PDE.eq_of_isOseenPicardStep_same_prev`,
  `TauCeti.PDE.eq_of_isWeakSteadyNSSolution`,
  `TauCeti.PDE.exists_large_data_nonunique_steadyNS`.
- **Oseen–Picard solution operators**: `TauCeti.PDE.existsUnique_isOseenPicardStep`,
  `TauCeti.PDE.oseenPicardMap`,
  `TauCeti.PDE.existsUnique_isWeakSteadyNSSolution_of_oseenKappa_lt_one`,
  `TauCeti.PDE.oseenContinuousBilin`, `TauCeti.PDE.isCoercive_oseenContinuousBilin`,
  `TauCeti.PDE.existsUnique_isOseenPicardStep_of_hilbert`, `TauCeti.PDE.hilbertOseenPicardMap`.
- **Abstract discrete Stokes operator & higher-order bounds**:
  `TauCeti.PDE.bijective_of_isInnerProductForm`, `TauCeti.PDE.formDiscreteStokesOp`,
  `TauCeti.PDE.half_nu_mul_formNorm_stokes_le`,
  `TauCeti.PDE.formNorm_stokes_le_two_nu_inv_add`,
  `TauCeti.PDE.formNorm_stokes_le_of_linear_stokes`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

/-! ### Dual norm relative to an inner-product form -/

section DualFormNorm

open scoped Pointwise

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Dual norm of a linear functional $f : V_h \to_{\mathbb{R}} \mathbb{R}$ relative to a real
bilinear form $A$:
$\|f\|_{A^{-1}} = \sup \{ |f(v)| : v \in V_h,\, \|v\|_A \le 1 \}$. -/
def dualFormNorm (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (f : Vh →ₗ[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|}

/-- Explicit formula unfolding `dualFormNorm`. -/
lemma dualFormNorm_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (f : Vh →ₗ[ℝ] ℝ) :
    dualFormNorm A f = sSup {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|} :=
  rfl

private lemma dualFormNorm_set_nonempty (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (f : Vh →ₗ[ℝ] ℝ) :
    {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|}.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

private lemma dualFormNorm_set_bddAbove_of_bound {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f : Vh →ₗ[ℝ] ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v : Vh, |f v| ≤ C * formNorm A v) :
    BddAbove {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|} := by
  refine ⟨C, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  calc
    |f v| ≤ C * formNorm A v := hf v
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv hC
    _ = C := mul_one C

/-- The dual form norm is always nonnegative: $0 \le \|f\|_{A^{-1}}$. -/
lemma dualFormNorm_nonneg (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (f : Vh →ₗ[ℝ] ℝ) :
    0 ≤ dualFormNorm A f :=
  Real.sSup_nonneg fun _ ⟨v, _, hr⟩ ↦ hr ▸ abs_nonneg (f v)

/-- The dual form norm of the zero functional vanishes: $\|0\|_{A^{-1}} = 0$. -/
@[simp, grind =]
lemma dualFormNorm_zero (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) :
    dualFormNorm A (0 : Vh →ₗ[ℝ] ℝ) = 0 := by
  rw [dualFormNorm_def]
  have hset : {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |(0 : Vh →ₗ[ℝ] ℝ) v|} = {0} := by
    ext r
    simp only [LinearMap.zero_apply, abs_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr, fun hr ↦ ⟨0, by simp, hr⟩⟩
  rw [hset, csSup_singleton]

/-- Negation invariance of `dualFormNorm`: $\|-f\|_{A^{-1}} = \|f\|_{A^{-1}}$. -/
@[simp, grind =]
lemma dualFormNorm_neg (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (f : Vh →ₗ[ℝ] ℝ) :
    dualFormNorm A (-f) = dualFormNorm A f := by
  simp [dualFormNorm_def]

/-- Absolute homogeneity of `dualFormNorm`: $\|c f\|_{A^{-1}} = |c| \|f\|_{A^{-1}}$. -/
lemma dualFormNorm_smul (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (c : ℝ) (f : Vh →ₗ[ℝ] ℝ) :
    dualFormNorm A (c • f) = |c| * dualFormNorm A f := by
  rw [dualFormNorm_def, dualFormNorm_def]
  have himg :
      {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |(c • f) v|} =
        |c| • {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|} := by
    ext r
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨|f v|, ⟨v, hv, rfl⟩, by simp [LinearMap.smul_apply, smul_eq_mul, abs_mul]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, by simp [LinearMap.smul_apply, smul_eq_mul, abs_mul]⟩
  rw [himg, Real.sSup_smul_of_nonneg (abs_nonneg c)]
  rfl

/-- If $|f(v)| \le C \|v\|_A$ for all $v \in V_h$ with $C \ge 0$, then $\|f\|_{A^{-1}} \le C$. -/
theorem dualFormNorm_le_of_forall_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f : Vh →ₗ[ℝ] ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ v : Vh, |f v| ≤ C * formNorm A v) :
    dualFormNorm A f ≤ C :=
  csSup_le (dualFormNorm_set_nonempty A f) fun _ ⟨v, hv, hr⟩ ↦
    hr ▸ (hf v).trans (by simpa using mul_le_mul_of_nonneg_left hv hC)

/-- Boundedness of the dual form norm functional pairing: for an inner-product form $A$ and any
$A$-bounded linear functional $f$, $|f(v)| \le \|f\|_{A^{-1}} \|v\|_A$ for every $v \in V_h$. -/
theorem abs_apply_le_dualFormNorm_mul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {f : Vh →ₗ[ℝ] ℝ} (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v) (v : Vh) :
    |f v| ≤ dualFormNorm A f * formNorm A v := by
  obtain ⟨C, hC⟩ := hbdd
  have hC' : ∀ w : Vh, |f w| ≤ max C 0 * formNorm A w := fun w ↦
    (hC w).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg A w))
  have hbddSet : BddAbove {r : ℝ | ∃ w : Vh, formNorm A w ≤ 1 ∧ r = |f w|} :=
    dualFormNorm_set_bddAbove_of_bound (le_max_right C 0) hC'
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < formNorm A v := (formNorm_pos_iff hA).mpr hv
    set w : Vh := (formNorm A v)⁻¹ • v
    have hw_norm : formNorm A w ≤ 1 := by
      rw [formNorm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hle : |f w| ≤ dualFormNorm A f := le_csSup hbddSet ⟨w, hw_norm, rfl⟩
    have hfw : |f w| = (formNorm A v)⁻¹ * |f v| := by
      simp only [w, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rwa [hfw, inv_mul_le_iff₀ hpos, mul_comm] at hle

/-- On a finite-dimensional real vector space $V_h$, every linear functional $f$ is bounded with
respect to `formNorm A` for any inner-product form $A$. -/
theorem dualFormNorm_bddAbove_of_finiteDimensional [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (f : Vh →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v := by
  let : InnerProductSpace.Core ℝ Vh := hA.toCore
  let : NormedAddCommGroup Vh := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : NormedSpace ℝ Vh := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
  let fCLM : Vh →L[ℝ] ℝ := f.toContinuousLinearMap
  refine ⟨‖fCLM‖, fun v ↦ ?_⟩
  have hnorm : ‖v‖ = formNorm A v := rfl
  simpa [fCLM, Real.norm_eq_abs, hnorm] using fCLM.le_opNorm v

/-- On a finite-dimensional real vector space $V_h$ with an inner-product form $A$, every linear
functional $f$ satisfies $|f(v)| \le \|f\|_{A^{-1}} \|v\|_A$ unconditionally. -/
theorem abs_apply_le_dualFormNorm_mul_of_finiteDimensional [FiniteDimensional ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (f : Vh →ₗ[ℝ] ℝ) (v : Vh) :
    |f v| ≤ dualFormNorm A f * formNorm A v :=
  abs_apply_le_dualFormNorm_mul hA (dualFormNorm_bddAbove_of_finiteDimensional hA f) v

/-- Riesz isometry for the dual form norm: for any inner-product form $A$ and vector $w \in V_h$,
the represented functional $v \mapsto A(w, v)$ satisfies $\|A(w, \cdot)\|_{A^{-1}} = \|w\|_A$. -/
@[grind =]
theorem dualFormNorm_apply_left {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) (w : Vh) :
    dualFormNorm A (A w) = formNorm A w := by
  have hle : dualFormNorm A (A w) ≤ formNorm A w :=
    dualFormNorm_le_of_forall_le (formNorm_nonneg A w) fun v ↦ abs_apply_le_formNorm_mul hA w v
  by_cases hw : w = 0
  · subst hw
    simp
  · have hpos : 0 < formNorm A w := (formNorm_pos_iff hA).mpr hw
    have hge : formNorm A w ≤ dualFormNorm A (A w) := by
      have hbdd : ∃ C : ℝ, ∀ v : Vh, |A w v| ≤ C * formNorm A v :=
        ⟨formNorm A w, fun v ↦ abs_apply_le_formNorm_mul hA w v⟩
      have htest := abs_apply_le_dualFormNorm_mul hA hbdd w
      rw [← formNorm_sq hA w, abs_of_nonneg (sq_nonneg _), sq] at htest
      exact le_of_mul_le_mul_right htest hpos
    exact le_antisymm hle hge

end DualFormNorm

/-! ### Weak steady Navier–Stokes and Oseen–Picard predicates -/

section Predicates

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Weak steady Navier–Stokes variational predicate: $u \in V_h$ solves the steady equation for
bilinear form $A$, trilinear convection $b^*$, viscosity $\nu$, and forcing $f$ if
$\nu A(u, v) + b^*(u, u, v) = f(v)$ for all $v \in V_h$. -/
def IsWeakSteadyNSSolution (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (u : Vh) : Prop :=
  ∀ v : Vh, ν * A u v + bStar u u v = f v

/-- Defining equivalence unfolding `IsWeakSteadyNSSolution`. -/
@[simp, grind =]
lemma isWeakSteadyNSSolution_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {u : Vh} :
    IsWeakSteadyNSSolution A bStar ν f u ↔ ∀ v : Vh, ν * A u v + bStar u u v = f v :=
  Iff.rfl

/-- Oseen–Picard linearization step predicate: $u_{\mathrm{next}} \in V_h$ is an Oseen–Picard
update from $u_{\mathrm{prev}} \in V_h$ if
$\nu A(u_{\mathrm{next}}, v) + b^*(u_{\mathrm{prev}}, u_{\mathrm{next}}, v) = f(v)$ for all
$v \in V_h$. -/
def IsOseenPicardStep (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ)
    (uPrev uNext : Vh) : Prop :=
  ∀ v : Vh, ν * A uNext v + bStar uPrev uNext v = f v

/-- Defining equivalence unfolding `IsOseenPicardStep`. -/
@[simp, grind =]
lemma isOseenPicardStep_iff {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {uPrev uNext : Vh} :
    IsOseenPicardStep A bStar ν f uPrev uNext ↔
      ∀ v : Vh, ν * A uNext v + bStar uPrev uNext v = f v :=
  Iff.rfl

/-- Dimensionless small-data parameter $\kappa = M \nu^{-2} F$ governing contraction and
uniqueness of the steady Navier–Stokes and Oseen–Picard formulations. -/
def oseenKappa (M ν F : ℝ) : ℝ :=
  M * ν⁻¹ ^ 2 * F

/-- Explicit formula unfolding `oseenKappa`. -/
lemma oseenKappa_def (M ν F : ℝ) : oseenKappa M ν F = M * ν⁻¹ ^ 2 * F :=
  rfl

/-- `oseenKappa` vanishes when the convective bound $M = 0$. -/
@[simp, grind =]
lemma oseenKappa_zero_left (ν F : ℝ) : oseenKappa 0 ν F = 0 := by
  simp [oseenKappa_def]

/-- `oseenKappa` vanishes when the forcing bound $F = 0$. -/
@[simp, grind =]
lemma oseenKappa_zero_right (M ν : ℝ) : oseenKappa M ν 0 = 0 := by
  simp [oseenKappa_def]

/-- Nonnegativity of `oseenKappa` whenever $0 \le M$ and $0 \le F$. -/
lemma oseenKappa_nonneg {M ν F : ℝ} (hM : 0 ≤ M) (hF : 0 ≤ F) :
    0 ≤ oseenKappa M ν F := by
  rw [oseenKappa_def]
  positivity

/-- A vector $u$ is a weak steady Navier–Stokes solution if and only if it is a fixed point of
the Oseen–Picard step relation. -/
theorem isWeakSteadyNSSolution_iff_isOseenPicardStep_self {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {u : Vh} :
    IsWeakSteadyNSSolution A bStar ν f u ↔ IsOseenPicardStep A bStar ν f u u :=
  Iff.rfl

/-- Positive non-vacuity witness for `IsWeakSteadyNSSolution` on the nontrivial space $\mathbb{R}$
with $A(x, y) = x y$, $b^* = 0$, $\nu = 1$, $f(v) = v$, and $u = 1$. -/
lemma exists_isWeakSteadyNSSolution :
    ∃ (u : ℝ), IsWeakSteadyNSSolution (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      1 (LinearMap.id) u :=
  ⟨1, fun v ↦ by simp⟩

/-- Negative non-tautology witness for `IsWeakSteadyNSSolution` on $\mathbb{R}$: $u = 0$ fails
the equation with unit forcing $f = \mathrm{id}$. -/
lemma exists_not_isWeakSteadyNSSolution :
    ∃ (u : ℝ), ¬ IsWeakSteadyNSSolution (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      1 (LinearMap.id) u := by
  refine ⟨0, fun h ↦ ?_⟩
  have h1 := h 1
  norm_num at h1

/-- Positive non-vacuity witness for `IsOseenPicardStep` on $\mathbb{R}$. -/
lemma exists_isOseenPicardStep :
    ∃ (uPrev uNext : ℝ),
      IsOseenPicardStep (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        1 (LinearMap.id) uPrev uNext :=
  ⟨0, 1, fun v ↦ by simp⟩

/-- Negative non-tautology witness for `IsOseenPicardStep` on $\mathbb{R}$. -/
lemma exists_not_isOseenPicardStep :
    ∃ (uPrev uNext : ℝ),
      ¬ IsOseenPicardStep (LinearMap.mul ℝ ℝ) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        1 (LinearMap.id) uPrev uNext := by
  refine ⟨0, 0, fun h ↦ ?_⟩
  have h1 := h 1
  norm_num at h1

end Predicates

/-! ### A priori stability, contraction, uniqueness, and large-data non-uniqueness -/

section StabilityAndContraction

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Uniform a priori energy stability bound for an Oseen–Picard step: if $A$ is an inner-product
form, $\nu > 0$, $b^*(u_{\mathrm{prev}}, u_{\mathrm{next}}, u_{\mathrm{next}}) = 0$, and
$|f(v)| \le F \|v\|_A$ with $F \ge 0$, then $\|u_{\mathrm{next}}\|_A \le \nu^{-1} F$. -/
theorem formNorm_le_of_isOseenPicardStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν F : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    {uPrev uNext : Vh} (hb : bStar uPrev uNext uNext = 0)
    (hstep : IsOseenPicardStep A bStar ν f uPrev uNext) :
    formNorm A uNext ≤ ν⁻¹ * F := by
  have htest := hstep uNext
  rw [hb, add_zero, ← formNorm_sq hA uNext] at htest
  have hle : ν * formNorm A uNext ^ 2 ≤ F * formNorm A uNext := by
    calc
      ν * formNorm A uNext ^ 2 = f uNext := htest
      _ ≤ |f uNext| := le_abs_self (f uNext)
      _ ≤ F * formNorm A uNext := hf uNext
  by_cases h0 : formNorm A uNext = 0
  · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hν.le) hF
  · have hpos : 0 < formNorm A uNext := lt_of_le_of_ne (formNorm_nonneg A uNext) (Ne.symm h0)
    have hmul : ν * formNorm A uNext ≤ F := by
      nlinarith [sq (formNorm A uNext)]
    exact (le_inv_mul_iff₀ hν).mpr hmul

/-- Corollary of `formNorm_le_of_isOseenPicardStep` expressed with $F = \|f\|_{A^{-1}}$. -/
theorem formNorm_le_dualFormNorm_of_isOseenPicardStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v)
    {uPrev uNext : Vh} (hb : bStar uPrev uNext uNext = 0)
    (hstep : IsOseenPicardStep A bStar ν f uPrev uNext) :
    formNorm A uNext ≤ ν⁻¹ * dualFormNorm A f :=
  formNorm_le_of_isOseenPicardStep hA hν (dualFormNorm_nonneg A f)
    (abs_apply_le_dualFormNorm_mul hA hbdd) hb hstep

/-- Uniform a priori energy stability bound for a weak steady Navier–Stokes solution:
$\|u\|_A \le \nu^{-1} F$. -/
theorem formNorm_le_of_isWeakSteadyNSSolution {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν F : ℝ} (hν : 0 < ν) (hF : 0 ≤ F)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F * formNorm A v)
    {u : Vh} (hb : bStar u u u = 0)
    (hsol : IsWeakSteadyNSSolution A bStar ν f u) :
    formNorm A u ≤ ν⁻¹ * F :=
  formNorm_le_of_isOseenPicardStep hA hν hF hf hb
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)

/-- Corollary of `formNorm_le_of_isWeakSteadyNSSolution` with $F = \|f\|_{A^{-1}}$. -/
theorem formNorm_le_dualFormNorm_of_isWeakSteadyNSSolution {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v)
    {u : Vh} (hb : bStar u u u = 0)
    (hsol : IsWeakSteadyNSSolution A bStar ν f u) :
    formNorm A u ≤ ν⁻¹ * dualFormNorm A f :=
  formNorm_le_dualFormNorm_of_isOseenPicardStep hA hν hbdd hb
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)

/-- Lipschitz contraction estimate for the Oseen–Picard step relation (covering both error and
residual contraction): if $v_1, v_2$ are Oseen–Picard updates from $u_1, u_2$, with
$b^*(u_1, w, w) = 0$ for all $w$, trilinear bound
$|b^*(x, y, z)| \le M \|x\|_A \|y\|_A \|z\|_A$ ($M \ge 0$), and $\|v_2\|_A \le \nu^{-1} F$,
then $\|v_1 - v_2\|_A \le \kappa \|u_1 - u_2\|_A$ with $\kappa = M \nu^{-2} F$. -/
theorem formNorm_sub_le_of_isOseenPicardStep {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {u₁ v₁ u₂ v₂ : Vh}
    (hskew : ∀ w : Vh, bStar u₁ w w = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hv₂ : formNorm A v₂ ≤ ν⁻¹ * F)
    (hstep₁ : IsOseenPicardStep A bStar ν f u₁ v₁)
    (hstep₂ : IsOseenPicardStep A bStar ν f u₂ v₂) :
    formNorm A (v₁ - v₂) ≤ oseenKappa M ν F * formNorm A (u₁ - u₂) := by
  set e : Vh := v₁ - v₂
  have hdiff : ν * A e e = -bStar (u₁ - u₂) v₂ e := by
    have h1 := hstep₁ e
    have h2 := hstep₂ e
    have hsub : ν * (A v₁ e - A v₂ e) + (bStar u₁ v₁ e - bStar u₂ v₂ e) = 0 := by linarith
    have hAsub : A v₁ e - A v₂ e = A e e := by
      simp only [e, map_sub, LinearMap.sub_apply]
      ring
    have hbsub : bStar u₁ v₁ e - bStar u₂ v₂ e = bStar u₁ e e + bStar (u₁ - u₂) v₂ e := by
      simp only [e, map_sub, LinearMap.sub_apply]
      ring
    rw [hAsub, hbsub, hskew e, zero_add] at hsub
    linarith
  rw [← formNorm_sq hA e] at hdiff
  have hle : ν * formNorm A e ^ 2 ≤ M * formNorm A (u₁ - u₂) * (ν⁻¹ * F) * formNorm A e := by
    calc
      ν * formNorm A e ^ 2 = -bStar (u₁ - u₂) v₂ e := hdiff
      _ ≤ |-bStar (u₁ - u₂) v₂ e| := le_abs_self _
      _ = |bStar (u₁ - u₂) v₂ e| := abs_neg _
      _ ≤ M * formNorm A (u₁ - u₂) * formNorm A v₂ * formNorm A e := hbBound (u₁ - u₂) v₂ e
      _ ≤ M * formNorm A (u₁ - u₂) * (ν⁻¹ * F) * formNorm A e := by
        have h1 : 0 ≤ M * formNorm A (u₁ - u₂) := mul_nonneg hM (formNorm_nonneg A _)
        have h2 : 0 ≤ formNorm A e := formNorm_nonneg A e
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₂ h1) h2
  have hF : 0 ≤ F := by
    have h0 : 0 ≤ ν⁻¹ * F := (formNorm_nonneg A v₂).trans hv₂
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hν)).mp h0
  by_cases he : formNorm A e = 0
  · rw [he]
    exact mul_nonneg (oseenKappa_nonneg hM hF) (formNorm_nonneg A _)
  · have hpos : 0 < formNorm A e := lt_of_le_of_ne (formNorm_nonneg A e) (Ne.symm he)
    have hmul : ν * formNorm A e ≤ M * formNorm A (u₁ - u₂) * (ν⁻¹ * F) := by
      nlinarith [sq (formNorm A e)]
    have hinv : formNorm A e ≤ ν⁻¹ * (M * formNorm A (u₁ - u₂) * (ν⁻¹ * F)) :=
      (le_inv_mul_iff₀ hν).mpr hmul
    have hrw :
        ν⁻¹ * (M * formNorm A (u₁ - u₂) * (ν⁻¹ * F)) =
          oseenKappa M ν F * formNorm A (u₁ - u₂) := by
      rw [oseenKappa_def]
      ring
    exact hrw ▸ hinv

/-- Uniqueness of the Oseen–Picard update from a fixed previous iterate $u_{\mathrm{prev}}$ on an
arbitrary real vector space equipped with an inner-product form $A$, viscosity $\nu > 0$, and
skew-symmetric convection $b^*(u_{\mathrm{prev}}, w, w) = 0$. -/
theorem eq_of_isOseenPicardStep_same_prev {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    {f : Vh →ₗ[ℝ] ℝ} {uPrev v₁ v₂ : Vh}
    (hskew : ∀ w : Vh, bStar uPrev w w = 0)
    (hstep₁ : IsOseenPicardStep A bStar ν f uPrev v₁)
    (hstep₂ : IsOseenPicardStep A bStar ν f uPrev v₂) :
    v₁ = v₂ := by
  set e : Vh := v₁ - v₂
  have h1 := hstep₁ e
  have h2 := hstep₂ e
  have hsub : ν * (A v₁ e - A v₂ e) + (bStar uPrev v₁ e - bStar uPrev v₂ e) = 0 := by linarith
  have hAsub : A v₁ e - A v₂ e = A e e := by simp [e]
  have hbsub : bStar uPrev v₁ e - bStar uPrev v₂ e = bStar uPrev e e := by simp [e]
  rw [hAsub, hbsub, hskew e, add_zero] at hsub
  exact sub_eq_zero.mp (hA.apply_self_eq_zero_iff.mp ((mul_eq_zero.mp hsub).resolve_left hν.ne'))

/-- Small-data uniqueness of weak steady Navier–Stokes solutions: whenever $\kappa = M \nu^{-2} F
< 1$, any two solutions $u_1, u_2$ with $\|u_2\|_A \le \nu^{-1} F$ coincide. -/
theorem eq_of_isWeakSteadyNSSolution {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hκ : oseenKappa M ν F < 1) {f : Vh →ₗ[ℝ] ℝ} {u₁ u₂ : Vh}
    (hskew : ∀ w : Vh, bStar u₁ w w = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hu₂ : formNorm A u₂ ≤ ν⁻¹ * F)
    (hsol₁ : IsWeakSteadyNSSolution A bStar ν f u₁)
    (hsol₂ : IsWeakSteadyNSSolution A bStar ν f u₂) :
    u₁ = u₂ := by
  have hcontr := formNorm_sub_le_of_isOseenPicardStep hA hν hM hskew hbBound hu₂
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol₁)
    (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol₂)
  have h0 : formNorm A (u₁ - u₂) = 0 := by
    have hnn : 0 ≤ formNorm A (u₁ - u₂) := formNorm_nonneg A (u₁ - u₂)
    nlinarith
  exact sub_eq_zero.mp ((formNorm_eq_zero_iff hA).mp h0)

/-- Large-data non-uniqueness witness: for every viscosity $\nu > 0$, there exist an
inner-product form $A$, a skew-symmetric trilinear form $b^*$ ($b^*(u, v, v) = 0$), and forcing
$f$ on $\mathrm{Fin}\,2 \to \mathbb{R}$ admitting two distinct weak steady Navier–Stokes
solutions. -/
theorem exists_large_data_nonunique_steadyNS {ν : ℝ} (hν : 0 < ν) :
    ∃ (A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
      (u₁ u₂ : Fin 2 → ℝ),
      IsInnerProductForm A ∧
      (∀ u v : Fin 2 → ℝ, bStar u v v = 0) ∧
      IsWeakSteadyNSSolution A bStar ν f u₁ ∧
      IsWeakSteadyNSSolution A bStar ν f u₂ ∧
      u₁ ≠ u₂ := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1)
      (fun x₁ x₂ y ↦ by simp; ring)
      (fun c x y ↦ by simp; ring)
      (fun x y₁ y₂ ↦ by simp; ring)
      (fun c x y ↦ by simp; ring)
  let bStar : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun x y ↦
        { toFun := fun z ↦ x 0 * (y 0 * z 1 - y 1 * z 0)
          map_add' := fun z₁ z₂ ↦ by simp; ring
          map_smul' := fun c z ↦ by simp; ring })
      (fun x₁ x₂ y ↦ by ext z; simp; ring)
      (fun c x y ↦ by ext z; simp; ring)
      (fun x y₁ y₂ ↦ by ext z; simp; ring)
      (fun c x y ↦ by ext z; simp; ring)
  let f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (ν ^ 2 + 1) * z 1
      map_add' := fun z₁ z₂ ↦ by simp; ring
      map_smul' := fun c z ↦ by simp; ring }
  let u₁ : Fin 2 → ℝ := ![0, (ν ^ 2 + 1) / ν]
  let u₂ : Fin 2 → ℝ := ![1, ν]
  refine ⟨A, bStar, f, u₁, u₂, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x y ↦ by change x 0 * y 0 + x 1 * y 1 = y 0 * x 0 + y 1 * x 1; ring,
      fun x hx ↦ ?_⟩
    change 0 < x 0 * x 0 + x 1 * x 1
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · intro u v
    change u 0 * (v 0 * v 1 - v 1 * v 0) = 0
    ring
  · intro v
    change ν * (u₁ 0 * v 0 + u₁ 1 * v 1) + u₁ 0 * (u₁ 0 * v 1 - u₁ 1 * v 0) = (ν ^ 2 + 1) * v 1
    simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hν.ne']
    ring
  · intro v
    change ν * (u₂ 0 * v 0 + u₂ 1 * v 1) + u₂ 0 * (u₂ 0 * v 1 - u₂ 1 * v 0) = (ν ^ 2 + 1) * v 1
    simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro h
    have h0 := congrFun h 0
    norm_num [u₁, u₂] at h0

end StabilityAndContraction

/-! ### Finite-dimensional Oseen–Picard well-posedness and Banach fixed-point existence -/

section FiniteDimOseenPicard

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh] [FiniteDimensional ℝ Vh]

/-- On a finite-dimensional real vector space $V_h$ equipped with an inner-product form $A$,
viscosity $\nu > 0$, and skew-symmetric convection $b^*(u_{\mathrm{prev}}, v, v) = 0$, the
linearized Oseen–Picard problem admits a unique solution $u_{\mathrm{next}}$ for every
$u_{\mathrm{prev}}$ and every linear functional $f$. -/
theorem existsUnique_isOseenPicardStep
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    ∃! uNext : Vh, IsOseenPicardStep A bStar ν f uPrev uNext := by
  let T : Vh →ₗ[ℝ] (Vh →ₗ[ℝ] ℝ) := ν • A + bStar uPrev
  have hT_apply : ∀ u v : Vh, T u v = ν * A u v + bStar uPrev u v := fun u v ↦ by simp [T]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : T u u = 0 := by rw [hu]; rfl
    rw [hT_apply, hskew uPrev u, add_zero] at h0
    exact hA.apply_self_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hν.ne')
  have hfinrank : Module.finrank ℝ Vh = Module.finrank ℝ (Module.Dual ℝ Vh) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := Vh)).symm
  obtain ⟨uNext, huNext⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hT_inj f
  refine ⟨uNext, fun v ↦ ?_, fun u hu ↦ hT_inj ?_⟩
  · simpa [hT_apply] using DFunLike.congr_fun huNext v
  · ext v; rw [hT_apply, hu v, ← huNext]

/-- The finite-dimensional Oseen–Picard solution operator $g : V_h \to V_h$, mapping
$u_{\mathrm{prev}}$ to the unique solution $u_{\mathrm{next}}$ of
$\nu A(u_{\mathrm{next}}, v) + b^*(u_{\mathrm{prev}}, u_{\mathrm{next}}, v) = f(v)$. -/
def oseenPicardMap
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) : Vh :=
  Classical.choose (existsUnique_isOseenPicardStep hA hν hskew f uPrev)

/-- Explicit formula unfolding `oseenPicardMap` to `Classical.choose`. -/
lemma oseenPicardMap_def
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    oseenPicardMap hA hν hskew f uPrev =
      Classical.choose (existsUnique_isOseenPicardStep hA hν hskew f uPrev) :=
  rfl

/-- `oseenPicardMap` satisfies the Oseen–Picard variational equation. -/
lemma oseenPicardMap_spec
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    IsOseenPicardStep A bStar ν f uPrev (oseenPicardMap hA hν hskew f uPrev) :=
  (Classical.choose_spec (existsUnique_isOseenPicardStep hA hν hskew f uPrev)).1

/-- Any solution of the Oseen–Picard step from $u_{\mathrm{prev}}$ equals
`oseenPicardMap hA hν hskew f uPrev`. -/
lemma eq_oseenPicardMap_of_isOseenPicardStep
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) {f : Vh →ₗ[ℝ] ℝ} {uPrev uNext : Vh}
    (hstep : IsOseenPicardStep A bStar ν f uPrev uNext) :
    uNext = oseenPicardMap hA hν hskew f uPrev :=
  (Classical.choose_spec (existsUnique_isOseenPicardStep hA hν hskew f uPrev)).2 uNext hstep

/-- Fixed points of `oseenPicardMap` coincide with weak steady Navier–Stokes solutions. -/
@[simp]
theorem oseenPicardMap_fixed_iff_isWeakSteadyNSSolution
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (u : Vh) :
    oseenPicardMap hA hν hskew f u = u ↔ IsWeakSteadyNSSolution A bStar ν f u := by
  refine ⟨fun hfix ↦ ?_, fun hsol ↦ ?_⟩
  · rw [isWeakSteadyNSSolution_iff_isOseenPicardStep_self]
    have hspec := oseenPicardMap_spec hA hν hskew f u
    rwa [hfix] at hspec
  · exact (eq_oseenPicardMap_of_isOseenPicardStep hA hν hskew
      (isWeakSteadyNSSolution_iff_isOseenPicardStep_self.mp hsol)).symm

/-- Uniform a priori norm bound for the finite-dimensional Oseen–Picard solution operator:
$\|g(u_{\mathrm{prev}})\|_A \le \nu^{-1} \|f\|_{A^{-1}}$. -/
theorem formNorm_oseenPicardMap_le
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν : ℝ} (hν : 0 < ν)
    (hskew : ∀ w v : Vh, bStar w v v = 0) (f : Vh →ₗ[ℝ] ℝ) (uPrev : Vh) :
    formNorm A (oseenPicardMap hA hν hskew f uPrev) ≤ ν⁻¹ * dualFormNorm A f :=
  formNorm_le_dualFormNorm_of_isOseenPicardStep hA hν
    (dualFormNorm_bddAbove_of_finiteDimensional hA f)
    (hskew uPrev _) (oseenPicardMap_spec hA hν hskew f uPrev)

/-- Global Lipschitz contraction of `oseenPicardMap`:
$\|g(u_1) - g(u_2)\|_A \le \kappa \|u_1 - u_2\|_A$ with
$\kappa = M \nu^{-2} \|f\|_{A^{-1}}$. -/
theorem formNorm_oseenPicardMap_sub_le
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (f : Vh →ₗ[ℝ] ℝ) (u₁ u₂ : Vh) :
    formNorm A (oseenPicardMap hA hν hskew f u₁ - oseenPicardMap hA hν hskew f u₂) ≤
      oseenKappa M ν (dualFormNorm A f) * formNorm A (u₁ - u₂) :=
  formNorm_sub_le_of_isOseenPicardStep hA hν hM (hskew u₁) hbBound
    (formNorm_oseenPicardMap_le hA hν hskew f u₂)
    (oseenPicardMap_spec hA hν hskew f u₁) (oseenPicardMap_spec hA hν hskew f u₂)

/-- Small-data existence and uniqueness of a finite-dimensional weak steady Navier–Stokes
solution via the Banach contraction mapping theorem applied to `oseenPicardMap`. -/
theorem existsUnique_isWeakSteadyNSSolution_of_oseenKappa_lt_one
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hskew : ∀ w v : Vh, bStar w v v = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (f : Vh →ₗ[ℝ] ℝ) (hκ : oseenKappa M ν (dualFormNorm A f) < 1) :
    ∃! u : Vh, IsWeakSteadyNSSolution A bStar ν f u := by
  let : InnerProductSpace.Core ℝ Vh := hA.toCore
  let : NormedAddCommGroup Vh := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : NormedSpace ℝ Vh := InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
  have : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let g : Vh → Vh := oseenPicardMap hA hν hskew f
  let K : NNReal := ⟨oseenKappa M ν (dualFormNorm A f),
    oseenKappa_nonneg hM (dualFormNorm_nonneg A f)⟩
  have hLip : LipschitzWith K g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    have hnorm : ∀ z : Vh, ‖z‖ = formNorm A z := fun _ ↦ rfl
    rw [hnorm, hnorm]
    exact formNorm_oseenPicardMap_sub_le hA hν hM hskew hbBound f x y
  have hContr : ContractingWith K g := ⟨hκ, hLip⟩
  refine ⟨hContr.fixedPoint g, ?_, fun u hu ↦ ?_⟩
  · exact (oseenPicardMap_fixed_iff_isWeakSteadyNSSolution hA hν hskew f _).mp
      hContr.fixedPoint_isFixedPt
  · exact hContr.fixedPoint_unique
      ((oseenPicardMap_fixed_iff_isWeakSteadyNSSolution hA hν hskew f u).mpr hu)

end FiniteDimOseenPicard

/-! ### Hilbert-space Oseen–Picard well-posedness via Lax–Milgram -/

section HilbertOseenPicard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous Oseen–Picard bilinear form
$(u, v) \mapsto \nu A(u, v) + b^*(u_{\mathrm{prev}}, u, v)$ on a normed inner-product space
$H$. -/
def oseenContinuousBilin (A : H →L[ℝ] H →L[ℝ] ℝ)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ) (uPrev : H) : H →L[ℝ] H →L[ℝ] ℝ :=
  ν • A + bStar uPrev

/-- Explicit formula unfolding `oseenContinuousBilin`. -/
lemma oseenContinuousBilin_def (A : H →L[ℝ] H →L[ℝ] ℝ)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ) (uPrev : H) :
    oseenContinuousBilin A bStar ν uPrev = ν • A + bStar uPrev :=
  rfl

/-- Pointwise evaluation formula for `oseenContinuousBilin`. -/
@[simp, grind =]
lemma oseenContinuousBilin_apply (A : H →L[ℝ] H →L[ℝ] ℝ)
    (bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ) (ν : ℝ) (uPrev u v : H) :
    oseenContinuousBilin A bStar ν uPrev u v = ν * A u v + bStar uPrev u v := by
  simp [oseenContinuousBilin_def]

/-- Coercivity of `oseenContinuousBilin` whenever $\nu > 0$, $A$ is coercive with constant
$c_A > 0$, and $b^*(u_{\mathrm{prev}}, v, v) = 0$. -/
theorem isCoercive_oseenContinuousBilin {A : H →L[ℝ] H →L[ℝ] ℝ}
    {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ} {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v)
    (hskew : ∀ w v : H, bStar w v v = 0) (uPrev : H) :
    IsCoercive (oseenContinuousBilin A bStar ν uPrev) := by
  refine ⟨ν * cA, mul_pos hν hcA, fun v ↦ ?_⟩
  rw [oseenContinuousBilin_apply, hskew uPrev v, add_zero]
  calc
    ν * cA * ‖v‖ * ‖v‖ = ν * (cA * ‖v‖ * ‖v‖) := by ring
    _ ≤ ν * A v v := mul_le_mul_of_nonneg_left (hcoerc v) hν.le

variable [CompleteSpace H]

/-- Hilbert-space Oseen–Picard well-posedness via Lax–Milgram: on a real Hilbert space $H$ with
a continuous coercive bilinear form $A$, continuous trilinear form $b^*$ satisfying
$b^*(w, v, v) = 0$, viscosity $\nu > 0$, and continuous forcing $f \in H^*$, there exists a
unique solution $u_{\mathrm{next}} \in H$ to the Oseen–Picard step for every
$u_{\mathrm{prev}} \in H$. -/
theorem existsUnique_isOseenPicardStep_of_hilbert
    {A : H →L[ℝ] H →L[ℝ] ℝ} {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ}
    {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev : H) :
    ∃! uNext : H, ∀ v : H, ν * A uNext v + bStar uPrev uNext v = f v := by
  have hB := isCoercive_oseenContinuousBilin hν hcA hcoerc hskew uPrev
  simpa [oseenContinuousBilin_apply] using hB.existsUnique_forall_eq f

/-- Hilbert-space Oseen–Picard solution operator constructed via Lax–Milgram
(`IsCoercive.solutionOfFunctional`). -/
def hilbertOseenPicardMap
    {A : H →L[ℝ] H →L[ℝ] ℝ} {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ}
    {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev : H) : H :=
  (isCoercive_oseenContinuousBilin hν hcA hcoerc hskew uPrev).solutionOfFunctional f

/-- Explicit formula unfolding `hilbertOseenPicardMap`. -/
lemma hilbertOseenPicardMap_def
    {A : H →L[ℝ] H →L[ℝ] ℝ} {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ}
    {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev : H) :
    hilbertOseenPicardMap hν hcA hcoerc hskew f uPrev =
      (isCoercive_oseenContinuousBilin hν hcA hcoerc hskew uPrev).solutionOfFunctional f :=
  rfl

/-- `hilbertOseenPicardMap` satisfies the Hilbert-space Oseen–Picard variational identity. -/
lemma hilbertOseenPicardMap_spec
    {A : H →L[ℝ] H →L[ℝ] ℝ} {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ}
    {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    (f : StrongDual ℝ H) (uPrev v : H) :
    ν * A (hilbertOseenPicardMap hν hcA hcoerc hskew f uPrev) v +
        bStar uPrev (hilbertOseenPicardMap hν hcA hcoerc hskew f uPrev) v = f v := by
  have h :=
    (isCoercive_oseenContinuousBilin hν hcA hcoerc hskew uPrev).apply_solutionOfFunctional_eq f v
  rw [oseenContinuousBilin_apply] at h
  exact h

/-- Any Hilbert-space Oseen–Picard step solution coincides with `hilbertOseenPicardMap`. -/
lemma eq_hilbertOseenPicardMap_of_isOseenPicardStep
    {A : H →L[ℝ] H →L[ℝ] ℝ} {bStar : H →L[ℝ] H →L[ℝ] H →L[ℝ] ℝ}
    {ν cA : ℝ} (hν : 0 < ν) (hcA : 0 < cA)
    (hcoerc : ∀ v : H, cA * ‖v‖ * ‖v‖ ≤ A v v) (hskew : ∀ w v : H, bStar w v v = 0)
    {f : StrongDual ℝ H} {uPrev uNext : H}
    (hstep : ∀ v : H, ν * A uNext v + bStar uPrev uNext v = f v) :
    uNext = hilbertOseenPicardMap hν hcA hcoerc hskew f uPrev :=
  (isCoercive_oseenContinuousBilin hν hcA hcoerc hskew uPrev).eq_solutionOfFunctional
    (by simpa [oseenContinuousBilin_apply] using hstep)

end HilbertOseenPicard

/-! ### Abstract discrete Stokes operator and sharp higher-order bounds -/

section DiscreteStokes

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh] [FiniteDimensional ℝ Vh]

/-- On a finite-dimensional real vector space $V_h$, any inner-product form $L$ induces a
bijective linear map $V_h \to V_h^*$. -/
theorem bijective_of_isInnerProductForm {L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L) :
    Function.Bijective L := by
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : L u u = 0 := by rw [hu]; rfl
    exact hL.apply_self_eq_zero_iff.mp h0
  have hfinrank : Module.finrank ℝ Vh = Module.finrank ℝ (Module.Dual ℝ Vh) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := Vh)).symm
  exact ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hL_inj⟩

/-- Abstract discrete Stokes operator $\Delta_h : V_h \to_{\mathbb{R}} V_h$ induced by a bilinear
stiffness form $A$ and an $L^2$-type inner-product form $L$ on a finite-dimensional real vector
space $V_h$, uniquely characterized by $L(\Delta_h u, v) = A(u, v)$ for all $u, v \in V_h$. -/
def formDiscreteStokesOp (A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hL : IsInnerProductForm L) : Vh →ₗ[ℝ] Vh :=
  (LinearEquiv.ofBijective L (bijective_of_isInnerProductForm hL)).symm.toLinearMap.comp A

/-- Explicit formula unfolding `formDiscreteStokesOp`. -/
lemma formDiscreteStokesOp_def (A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hL : IsInnerProductForm L) :
    formDiscreteStokesOp A L hL =
      (LinearEquiv.ofBijective L (bijective_of_isInnerProductForm hL)).symm.toLinearMap.comp A :=
  rfl

/-- Defining variational characterization of the abstract discrete Stokes operator:
$L(\Delta_h u, v) = A(u, v)$ for all $u, v \in V_h$. -/
@[simp, grind =]
theorem formDiscreteStokesOp_spec (A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hL : IsInnerProductForm L)
    (u v : Vh) : L (formDiscreteStokesOp A L hL u) v = A u v := by
  have heq : L (formDiscreteStokesOp A L hL u) = A u :=
    (LinearEquiv.ofBijective L (bijective_of_isInnerProductForm hL)).apply_symm_apply (A u)
  exact DFunLike.congr_fun heq v

/-- Uniqueness of the abstract discrete Stokes operator: any $w \in V_h$ satisfying
$L(w, v) = A(u, v)$ for all $v \in V_h$ equals $\Delta_h u$. -/
theorem eq_formDiscreteStokesOp {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L)
    {u w : Vh} (hw : ∀ v : Vh, L w v = A u v) : w = formDiscreteStokesOp A L hL u := by
  apply (bijective_of_isInnerProductForm hL).1
  ext v; rw [hw v, formDiscreteStokesOp_spec]

/-- $L$-symmetry of the abstract discrete Stokes operator whenever $A$ is symmetric:
$L(\Delta_h u, v) = L(u, \Delta_h v)$. -/
theorem apply_formDiscreteStokesOp_symm {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L)
    (hAsymm : ∀ x y : Vh, A x y = A y x) (u v : Vh) :
    L (formDiscreteStokesOp A L hL u) v = L u (formDiscreteStokesOp A L hL v) := by
  rw [formDiscreteStokesOp_spec, hAsymm u v, ← formDiscreteStokesOp_spec A L hL v u, hL.symm]

/-- Injectivity of the abstract discrete Stokes operator when $A$ is an inner-product form:
$\Delta_h u = 0$ if and only if $u = 0$. -/
theorem formDiscreteStokesOp_eq_zero_iff {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (hL : IsInnerProductForm L) {u : Vh} : formDiscreteStokesOp A L hL u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hAu : A u u = 0 := by
    rw [← formDiscreteStokesOp_spec A L hL u u, h, map_zero, LinearMap.zero_apply]
  exact hA.apply_self_eq_zero_iff.mp hAu

/-- Sharp pre-division higher-order Stokes bound for an Oseen–Picard step:
$(\nu / 2) \|\Delta_h u_{\mathrm{next}}\|_L \le F_0 + (C_s^2 / 2) \nu^{-4} F_1^3$. -/
theorem half_nu_mul_formNorm_stokes_le
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν Cs F₀ F₁ : ℝ}
    (hν : 0 < ν) (hCs : 0 ≤ Cs) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F₀ * formNorm L v)
    {uPrev uNext : Vh} (huPrev : formNorm A uPrev ≤ ν⁻¹ * F₁)
    (huNext : formNorm A uNext ≤ ν⁻¹ * F₁)
    (hb : |bStar uPrev uNext (formDiscreteStokesOp A L hL uNext)| ≤
      Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) *
        Real.sqrt (formNorm L (formDiscreteStokesOp A L hL uNext)) *
        formNorm L (formDiscreteStokesOp A L hL uNext))
    (hstep : IsOseenPicardStep A bStar ν f uPrev uNext) :
    (ν / 2) * formNorm L (formDiscreteStokesOp A L hL uNext) ≤
      F₀ + (Cs ^ 2 / 2) * ν⁻¹ ^ 4 * F₁ ^ 3 := by
  set d : Vh := formDiscreteStokesOp A L hL uNext
  set D : ℝ := formNorm L d
  have hD_nn : 0 ≤ D := formNorm_nonneg L d
  by_cases hD0 : D = 0
  · rw [hD0, mul_zero]; positivity
  · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
    have htest := hstep d
    have hAd : A uNext d = D ^ 2 := by
      rw [← formDiscreteStokesOp_spec A L hL uNext d, formNorm_sq hL d]
    rw [hAd] at htest
    have hD_sq_le :
        ν * D ^ 2 ≤ F₀ * D +
          Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) * Real.sqrt D * D := by
      have heq : ν * D ^ 2 = f d - bStar uPrev uNext d := by linarith
      calc
        ν * D ^ 2 = f d - bStar uPrev uNext d := heq
        _ ≤ |f d| + |bStar uPrev uNext d| := by
          linarith [le_abs_self (f d), neg_le_abs (bStar uPrev uNext d)]
        _ ≤ F₀ * D +
            Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) * Real.sqrt D * D :=
          add_le_add (hf d) hb
    have hstep1 :
        ν * D ≤ F₀ + Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) * Real.sqrt D := by
      nlinarith [sq D]
    have hprod_le :
        Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) ≤
          Cs * (ν⁻¹ * F₁) * Real.sqrt (ν⁻¹ * F₁) := by
      have h1 : Cs * formNorm A uPrev ≤ Cs * (ν⁻¹ * F₁) := mul_le_mul_of_nonneg_left huPrev hCs
      have h2 : 0 ≤ Cs * (ν⁻¹ * F₁) := by positivity
      exact mul_le_mul h1 (Real.sqrt_le_sqrt huNext) (Real.sqrt_nonneg _) h2
    set P : ℝ := Cs * (ν⁻¹ * F₁) * Real.sqrt (ν⁻¹ * F₁)
    have hstep2 : ν * D ≤ F₀ + P * Real.sqrt D := by
      have h3 := mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg D)
      linarith
    have hYoung : P * Real.sqrt D ≤ ν⁻¹ / 2 * P ^ 2 + ν / 2 * D := by
      have hsq : 0 ≤ (Real.sqrt ν⁻¹ * P - Real.sqrt ν * Real.sqrt D) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt ν⁻¹ ^ 2 = ν⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hν.le)
      have h2 : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν.le
      have h3 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nn
      have h4 : Real.sqrt ν⁻¹ * Real.sqrt ν = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hν.le), inv_mul_cancel₀ hν.ne', Real.sqrt_one]
      have hexp :
          (Real.sqrt ν⁻¹ * P - Real.sqrt ν * Real.sqrt D) ^ 2 =
            ν⁻¹ * P ^ 2 - 2 * (P * Real.sqrt D) + ν * D := by
        calc
          (Real.sqrt ν⁻¹ * P - Real.sqrt ν * Real.sqrt D) ^ 2 =
              Real.sqrt ν⁻¹ ^ 2 * P ^ 2 -
                2 * ((Real.sqrt ν⁻¹ * Real.sqrt ν) * (P * Real.sqrt D)) +
                Real.sqrt ν ^ 2 * Real.sqrt D ^ 2 := by ring
          _ = ν⁻¹ * P ^ 2 - 2 * (P * Real.sqrt D) + ν * D := by rw [h1, h2, h3, h4, one_mul]
      linarith
    have hPsq : ν⁻¹ / 2 * P ^ 2 = (Cs ^ 2 / 2) * ν⁻¹ ^ 4 * F₁ ^ 3 := by
      have hsqF : Real.sqrt (ν⁻¹ * F₁) ^ 2 = ν⁻¹ * F₁ :=
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) hF₁)
      dsimp only [P]
      calc
        ν⁻¹ / 2 * (Cs * (ν⁻¹ * F₁) * Real.sqrt (ν⁻¹ * F₁)) ^ 2 =
            ν⁻¹ / 2 * (Cs ^ 2 * (ν⁻¹ * F₁) ^ 2 * Real.sqrt (ν⁻¹ * F₁) ^ 2) := by ring
        _ = ν⁻¹ / 2 * (Cs ^ 2 * (ν⁻¹ * F₁) ^ 2 * (ν⁻¹ * F₁)) := by rw [hsqF]
        _ = (Cs ^ 2 / 2) * ν⁻¹ ^ 4 * F₁ ^ 3 := by ring
    linarith

/-- Sharp post-division higher-order Stokes bound for an Oseen–Picard step:
$\|\Delta_h u_{\mathrm{next}}\|_L \le 2 \nu^{-1} F_0 + C_s^2 \nu^{-5} F_1^3$. -/
theorem formNorm_stokes_le_two_nu_inv_add
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν Cs F₀ F₁ : ℝ}
    (hν : 0 < ν) (hCs : 0 ≤ Cs) (hF₀ : 0 ≤ F₀) (hF₁ : 0 ≤ F₁)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F₀ * formNorm L v)
    {uPrev uNext : Vh} (huPrev : formNorm A uPrev ≤ ν⁻¹ * F₁)
    (huNext : formNorm A uNext ≤ ν⁻¹ * F₁)
    (hb : |bStar uPrev uNext (formDiscreteStokesOp A L hL uNext)| ≤
      Cs * formNorm A uPrev * Real.sqrt (formNorm A uNext) *
        Real.sqrt (formNorm L (formDiscreteStokesOp A L hL uNext)) *
        formNorm L (formDiscreteStokesOp A L hL uNext))
    (hstep : IsOseenPicardStep A bStar ν f uPrev uNext) :
    formNorm L (formDiscreteStokesOp A L hL uNext) ≤
      2 * ν⁻¹ * F₀ + Cs ^ 2 * ν⁻¹ ^ 5 * F₁ ^ 3 := by
  have hhalf := half_nu_mul_formNorm_stokes_le hL hν hCs hF₀ hF₁ hf huPrev huNext hb hstep
  have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * ν⁻¹)
  have hlhs :
      2 * ν⁻¹ * ((ν / 2) * formNorm L (formDiscreteStokesOp A L hL uNext)) =
        formNorm L (formDiscreteStokesOp A L hL uNext) := by field_simp [hν.ne']
  have hrhs :
      2 * ν⁻¹ * (F₀ + (Cs ^ 2 / 2) * ν⁻¹ ^ 4 * F₁ ^ 3) =
        2 * ν⁻¹ * F₀ + Cs ^ 2 * ν⁻¹ ^ 5 * F₁ ^ 3 := by ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Linear Stokes sub-regime ($b^* = 0$): testing against $\Delta_h u_{\mathrm{next}}$ yields the
sharp factor-$1$ bound $\|\Delta_h u_{\mathrm{next}}\|_L \le \nu^{-1} F_0$. -/
theorem formNorm_stokes_le_of_linear_stokes
    {A L : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hL : IsInnerProductForm L)
    {ν F₀ : ℝ} (hν : 0 < ν) (hF₀ : 0 ≤ F₀)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ v : Vh, |f v| ≤ F₀ * formNorm L v)
    {uPrev uNext : Vh}
    (hstep : IsOseenPicardStep A (0 : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) ν f uPrev uNext) :
    formNorm L (formDiscreteStokesOp A L hL uNext) ≤ ν⁻¹ * F₀ := by
  set d : Vh := formDiscreteStokesOp A L hL uNext
  set D : ℝ := formNorm L d
  have htest := hstep d
  simp only [LinearMap.zero_apply, add_zero] at htest
  have hAd : A uNext d = D ^ 2 := by
    rw [← formDiscreteStokesOp_spec A L hL uNext d, formNorm_sq hL d]
  rw [hAd] at htest
  have hle : ν * D ^ 2 ≤ F₀ * D := by
    calc
      ν * D ^ 2 = f d := htest
      _ ≤ |f d| := le_abs_self (f d)
      _ ≤ F₀ * D := hf d
  by_cases hD0 : D = 0
  · rw [hD0]; exact mul_nonneg (inv_nonneg.mpr hν.le) hF₀
  · have hD_pos : 0 < D := lt_of_le_of_ne (formNorm_nonneg L d) (Ne.symm hD0)
    have hmul : ν * D ≤ F₀ := by nlinarith [sq D]
    exact (le_inv_mul_iff₀ hν).mpr hmul

end DiscreteStokes

end TauCeti.PDE
