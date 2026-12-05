/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Open-Set Multi-Index Calculus and Stein's Regularized Lipschitz Profile

This module provides arbitrary-dimension open-set multi-index partial derivative calculus on
`ℝ^n` together with Stein's regularized boundary profile `steinRegProfile φ` on the upper
half-space `ℝ^{d+1}_+` for an `M`-Lipschitz profile `φ : ℝ^d → ℝ`:

1. **Open-set multi-index calculus**: `tangentialCoord`, `upperHalf`, `coordPartialDeriv`, and
   `multiIndexPartialDeriv`, together with `C^∞` preservation, local congruence, linearity,
   product rule, and Schwarz commutation `∂^(α + β) f = ∂^α (∂^β f)` on open sets `U ⊆ ℝ^n`.
2. **Regularized Lipschitz profile**: smoothing `φ` against a radial `C_c^∞` bump mollifier at
   scale `x_d > 0`, giving `C^∞` smoothness on `upperHalf d`, approximation
   `|Φ(x) - φ(x')| ≤ M · x_d`, and scale-invariant derivative bounds
   `|∂^α Φ(x)| ≤ C_α · M · x_d^(1 - |α|)` for all `|α| ≥ 1`.

## Main declarations

* `PaperLib.Analysis.Sobolev.tangentialCoord`, `PaperLib.Analysis.Sobolev.upperHalf`,
  `PaperLib.Analysis.Sobolev.coordPartialDeriv`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv`.
* `PaperLib.Analysis.Sobolev.contDiffOn_coordPartialDeriv`,
  `PaperLib.Analysis.Sobolev.contDiffOn_multiIndexPartialDeriv`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_eqOn_of_eqOn`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_add_on`,
  `PaperLib.Analysis.Sobolev.coordPartialDeriv_add_on`,
  `PaperLib.Analysis.Sobolev.coordPartialDeriv_const_mul_on`,
  `PaperLib.Analysis.Sobolev.coordPartialDeriv_mul_on`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_add_fun_on`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_const_mul_on`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_const_eq_zero`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_zero`,
  `PaperLib.Analysis.Sobolev.multiIndexPartialDeriv_single`.
* `PaperLib.Analysis.Sobolev.steinRegProfile`,
  `PaperLib.Analysis.Sobolev.steinRegProfileDerivConst`,
  `PaperLib.Analysis.Sobolev.steinRegProfileDerivConst_nonneg`,
  `PaperLib.Analysis.Sobolev.contDiffOn_steinRegProfile`,
  `PaperLib.Analysis.Sobolev.abs_steinRegProfile_sub_le`,
  `PaperLib.Analysis.Sobolev.abs_multiIndexPartialDeriv_steinRegProfile_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Coordinates, upper half-space, and multi-index partial derivatives -/

/-- Orthogonal projection onto the first `d` tangential coordinates of `x ∈ ℝ^{d+1}`. -/
@[expose] def tangentialCoord {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ x i.castSucc

/-- Coordinate evaluation of `tangentialCoord`. -/
@[simp] theorem tangentialCoord_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    tangentialCoord x i = x i.castSucc := rfl

/-- Open upper half-space `{x ∈ ℝ^{d+1} | 0 < x_d}`. -/
@[expose] def upperHalf (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | 0 < x (Fin.last d)}

/-- Membership characterization for `upperHalf d`. -/
@[simp] theorem mem_upperHalf {d : ℕ} {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ upperHalf d ↔ 0 < x (Fin.last d) := Iff.rfl

/-- Classical `j`-th directional partial derivative `∂_j f(x) = Df(x)(e_j)` on `ℝ^n`. -/
@[expose] def coordPartialDeriv {n : ℕ} (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Evaluation lemma for `coordPartialDeriv`. -/
@[simp] theorem coordPartialDeriv_apply {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := rfl

/-- Iterated classical partial derivative `∂^α f = ∂_0^{α_0} ⋯ ∂_{n-1}^{α_{n-1}} f` on `ℝ^n`. -/
@[expose] def multiIndexPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  Fin.foldr n (fun j acc ↦ (coordPartialDeriv j)^[α j] ∘ acc) id f

section Helpers

private abbrev EuclidD (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

private abbrev EuclidD1 (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

private def tangentialCLM (d : ℕ) : EuclidD1 d →L[ℝ] EuclidD d :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }

private theorem tangentialCLM_apply {d : ℕ} (x : EuclidD1 d) :
    tangentialCLM d x = tangentialCoord x := rfl

private theorem isOpen_upperHalf (d : ℕ) : IsOpen (upperHalf d) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).continuous

private theorem tangentialCoord_single_castSucc {d : ℕ} (i : Fin d) :
    tangentialCoord (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hik : k = i
  · subst hik; simp [tangentialCoord]
  · simp [tangentialCoord, hik]

private theorem tangentialCoord_single_last {d : ℕ} :
    tangentialCoord (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) = 0 := by
  ext k
  simp [tangentialCoord]

end Helpers

/-! ### Open-set multi-index partial derivatives in arbitrary dimension -/

section OpenSetMultiIndex

private theorem coordPartialDeriv_congr_of_eventuallyEq {n : ℕ} {f g : EuclidD n → ℝ}
    {x : EuclidD n} (h : f =ᶠ[𝓝 x] g) (j : Fin n) :
    coordPartialDeriv j f x = coordPartialDeriv j g x := by
  simp only [coordPartialDeriv, h.fderiv_eq]

/-- `coordPartialDeriv` preserves `ContDiffOn ℝ ∞` on an open set `U ⊆ ℝ^n`. -/
theorem contDiffOn_coordPartialDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (j : Fin n) :
    ContDiffOn ℝ ∞ (coordPartialDeriv j f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f U) U := hf.fderivWithin hU.uniqueDiffOn le_rfl
  have heval : ContDiffOn ℝ ∞ (fun x ↦ fderivWithin ℝ f U x (EuclideanSpace.single j 1)) U :=
    hfd.clm_apply contDiffOn_const
  refine heval.congr fun x hx ↦ ?_
  rw [coordPartialDeriv, fderivWithin_of_isOpen hU hx]

private theorem contDiffOn_iterate_coordPartialDeriv {n : ℕ} {U : Set (EuclidD n)}
    (hU : IsOpen U) (j : Fin n) :
    ∀ (k : ℕ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ ((coordPartialDeriv j)^[k] f) U
  | 0, _, hf => hf
  | k + 1, f, hf => by
      rw [Function.iterate_succ']
      exact contDiffOn_coordPartialDeriv hU (contDiffOn_iterate_coordPartialDeriv hU j k hf) j

private theorem iterate_coordPartialDeriv_eqOn_of_eqOn {n : ℕ} {U : Set (EuclidD n)}
    (hU : IsOpen U) (j : Fin n) :
    ∀ (k : ℕ) {f g : EuclidD n → ℝ}, EqOn f g U →
      EqOn ((coordPartialDeriv j)^[k] f) ((coordPartialDeriv j)^[k] g) U
  | 0, _, _, h => h
  | k + 1, _, _, h => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact coordPartialDeriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_coordPartialDeriv_eqOn_of_eqOn hU j k h⟩) j

private theorem coordPartialDeriv_comm_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    {f : EuclidD n → ℝ} (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    EqOn (coordPartialDeriv i (coordPartialDeriv j f))
      (coordPartialDeriv j (coordPartialDeriv i f)) U := by
  intro x hx
  have h2 : ContDiffAt ℝ 2 f x := (hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp)
  have hsym := h2.isSymmSndFDerivAt (by norm_num)
  have hfd := (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have heq : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]; simp
  have heq' : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]; simp
  change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1)
  rw [heq, heq', hsym.eq]

private theorem coordPartialDeriv_comm_iterate_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    (i j : Fin n) :
    ∀ (k : ℕ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn (coordPartialDeriv i ((coordPartialDeriv j)^[k] f))
        ((coordPartialDeriv j)^[k] (coordPartialDeriv i f)) U
  | 0, _, _ => fun _ _ ↦ rfl
  | k + 1, _, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := coordPartialDeriv_comm_on hU
        (contDiffOn_iterate_coordPartialDeriv hU j k hf) i j hx
      have h2 := iterate_coordPartialDeriv_eqOn_of_eqOn hU j 1
        (coordPartialDeriv_comm_iterate_on hU i j k hf) hx
      exact h1.trans (by simpa [Function.iterate_one] using h2)

private theorem iterate_coordPartialDeriv_comm_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    (i j : Fin n) :
    ∀ (a b : ℕ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn ((coordPartialDeriv i)^[a] ((coordPartialDeriv j)^[b] f))
        ((coordPartialDeriv j)^[b] ((coordPartialDeriv i)^[a] f)) U
  | 0, _, _, _ => fun _ _ ↦ rfl
  | a + 1, b, f, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep := coordPartialDeriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_coordPartialDeriv_comm_on hU i j a b hf⟩) i
      exact hstep.trans (coordPartialDeriv_comm_iterate_on hU i j b
        (contDiffOn_iterate_coordPartialDeriv hU i a hf) hx)

/-- Additivity of `coordPartialDeriv` on an open set `U ⊆ ℝ^n` for smooth functions. -/
theorem coordPartialDeriv_add_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (j : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    coordPartialDeriv j (fun y ↦ f y + g y) x =
      coordPartialDeriv j f x + coordPartialDeriv j g x := by
  have hfd := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.add
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (f + g) x (EuclideanSpace.single j 1) = _
  rw [hfd.fderiv]; rfl

/-- Scalar linearity of `coordPartialDeriv` on an open set `U ⊆ ℝ^n` for smooth functions. -/
theorem coordPartialDeriv_const_mul_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    coordPartialDeriv j (fun y ↦ c * f y) x = c * coordPartialDeriv j f x := by
  have hfd := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.const_mul c
  change fderiv ℝ (fun y ↦ c * f y) x (EuclideanSpace.single j 1) = _
  rw [hfd.fderiv]; rfl

/-- Product rule for `coordPartialDeriv` on an open set `U ⊆ ℝ^n` for smooth functions. -/
theorem coordPartialDeriv_mul_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (j : Fin n) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    coordPartialDeriv j (fun y ↦ f y * g y) x =
      coordPartialDeriv j f x * g x + f x * coordPartialDeriv j g x := by
  have hfd := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.mul
    ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (f * g) x (EuclideanSpace.single j 1) = _
  rw [hfd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, coordPartialDeriv]
  ring

private theorem iterate_coordPartialDeriv_add_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    (j : Fin n) :
    ∀ (k : ℕ) {f g : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      EqOn ((coordPartialDeriv j)^[k] (fun y ↦ f y + g y))
        (fun y ↦ (coordPartialDeriv j)^[k] f y + (coordPartialDeriv j)^[k] g y) U
  | 0, _, _, _, _ => fun _ _ ↦ rfl
  | k + 1, _, _, hf, hg => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := coordPartialDeriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_coordPartialDeriv_add_on hU j k hf hg⟩) j
      have h2 := coordPartialDeriv_add_on hU
        (contDiffOn_iterate_coordPartialDeriv hU j k hf)
        (contDiffOn_iterate_coordPartialDeriv hU j k hg) j hx
      exact h1.trans h2

private theorem iterate_coordPartialDeriv_const_mul_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    (j : Fin n) :
    ∀ (k : ℕ) (c : ℝ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn ((coordPartialDeriv j)^[k] (fun y ↦ c * f y))
        (fun y ↦ c * (coordPartialDeriv j)^[k] f y) U
  | 0, _, _, _ => fun _ _ ↦ rfl
  | k + 1, c, _, hf => by
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1 := coordPartialDeriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, iterate_coordPartialDeriv_const_mul_on hU j k c hf⟩) j
      have h2 := coordPartialDeriv_const_mul_on hU
        (contDiffOn_iterate_coordPartialDeriv hU j k hf) c j hx
      exact h1.trans h2

private def applyMultiDeriv {n : ℕ} :
    ∀ (m : ℕ), (Fin m → Fin n) → (Fin m → ℕ) → (EuclidD n → ℝ) → (EuclidD n → ℝ)
  | 0, _, _, f => f
  | m + 1, ι, α, f =>
      (coordPartialDeriv (ι 0))^[α 0]
        (applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ) f)

private theorem foldr_eq_applyMultiDeriv {n : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) (f : EuclidD n → ℝ),
      Fin.foldr m (fun j acc ↦ (coordPartialDeriv (ι j))^[α j] ∘ acc) id f =
        applyMultiDeriv m ι α f
  | 0, _, _, _ => rfl
  | m + 1, ι, α, f => by
      rw [Fin.foldr_succ]
      simpa [applyMultiDeriv] using congrArg ((coordPartialDeriv (ι 0))^[α 0])
        (foldr_eq_applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ) f)

private theorem multiIndexPartialDeriv_eq_applyMultiDeriv {n : ℕ} (α : Fin n → ℕ)
    (f : EuclidD n → ℝ) :
    multiIndexPartialDeriv α f = applyMultiDeriv n id α f :=
  foldr_eq_applyMultiDeriv n id α f

private theorem contDiffOn_applyMultiDeriv {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) {f : EuclidD n → ℝ},
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (applyMultiDeriv m ι α f) U
  | 0, _, _, _, hf => hf
  | m + 1, ι, α, _, hf =>
      contDiffOn_iterate_coordPartialDeriv hU (ι 0) (α 0)
        (contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf)

/-- `multiIndexPartialDeriv` preserves `ContDiffOn ℝ ∞` on an open set `U ⊆ ℝ^n`. -/
theorem contDiffOn_multiIndexPartialDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (α : Fin n → ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (multiIndexPartialDeriv α f) U := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact contDiffOn_applyMultiDeriv hU n id α hf

private theorem applyMultiDeriv_eqOn_of_eqOn {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) {f g : EuclidD n → ℝ},
      EqOn f g U → EqOn (applyMultiDeriv m ι α f) (applyMultiDeriv m ι α g) U
  | 0, _, _, _, _, h => h
  | m + 1, ι, α, _, _, h =>
      iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0)
        (applyMultiDeriv_eqOn_of_eqOn hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) h)

/-- `multiIndexPartialDeriv` depends only on the restriction of `f` to an open set `U ⊆ ℝ^n`. -/
theorem multiIndexPartialDeriv_eqOn_of_eqOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (α : Fin n → ℕ) {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : EqOn f g U) :
    EqOn (multiIndexPartialDeriv α f) (multiIndexPartialDeriv α g) U := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv, multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_eqOn_of_eqOn hU n id α h

private theorem iterate_comm_applyMultiDeriv_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U)
    (k : Fin n) (c : ℕ) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn ((coordPartialDeriv k)^[c] (applyMultiDeriv m ι α f))
        (applyMultiDeriv m ι α ((coordPartialDeriv k)^[c] f)) U
  | 0, _, _, _, _ => fun _ _ ↦ rfl
  | m + 1, ι, α, f, hf => by
      intro x hx
      have hf_sub := contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf
      have h1 := iterate_coordPartialDeriv_comm_on hU k (ι 0) c (α 0) hf_sub hx
      have ih := iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0)
        (iterate_comm_applyMultiDeriv_on hU k c m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf) hx
      exact h1.trans ih

private theorem applyMultiDeriv_add_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α β : Fin m → ℕ) {f : EuclidD n → ℝ}, ContDiffOn ℝ ∞ f U →
      EqOn (applyMultiDeriv m ι (α + β) f)
        (applyMultiDeriv m ι α (applyMultiDeriv m ι β f)) U
  | 0, _, _, _, _, _ => fun _ _ ↦ rfl
  | m + 1, ι, α, β, f, hf => by
      intro x hx
      change (coordPartialDeriv (ι 0))^[α 0 + β 0]
          (applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ + β ∘ Fin.succ) f) x =
        (coordPartialDeriv (ι 0))^[α 0]
          (applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ)
            ((coordPartialDeriv (ι 0))^[β 0]
              (applyMultiDeriv m (ι ∘ Fin.succ) (β ∘ Fin.succ) f))) x
      have h1 := iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0 + β 0)
        (applyMultiDeriv_add_on hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) (β ∘ Fin.succ) hf) hx
      simp only [Function.iterate_add_apply] at h1 ⊢
      have hfβ := contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (β ∘ Fin.succ) hf
      have h2 := iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0)
        (iterate_comm_applyMultiDeriv_on hU (ι 0) (β 0) m (ι ∘ Fin.succ) (α ∘ Fin.succ) hfβ) hx
      exact h1.trans h2

/-- Semigroup law `∂^(α + β) f = ∂^α (∂^β f)` on an open set `U ⊆ ℝ^n` for `f ∈ C^∞(U)`. -/
theorem multiIndexPartialDeriv_add_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (α β : Fin n → ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    multiIndexPartialDeriv (α + β) f x =
      multiIndexPartialDeriv α (multiIndexPartialDeriv β f) x := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv, multiIndexPartialDeriv_eq_applyMultiDeriv,
    multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_add_on hU n id α β hf hx

private theorem applyMultiDeriv_zero {n : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (f : EuclidD n → ℝ), applyMultiDeriv m ι 0 f = f
  | 0, _, _ => rfl
  | m + 1, ι, f => by
      change (coordPartialDeriv (ι 0))^[0] (applyMultiDeriv m (ι ∘ Fin.succ) 0 f) = f
      simpa using applyMultiDeriv_zero m (ι ∘ Fin.succ) f

/-- Order-zero evaluation `∂^0 f = f` for `multiIndexPartialDeriv`. -/
@[simp] theorem multiIndexPartialDeriv_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiIndexPartialDeriv (0 : Fin n → ℕ) f = f := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_zero n id f

private theorem applyMultiDeriv_unit {n : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (k : Fin m) (α : Fin m → ℕ)
      (_hk : α k = 1) (_hne : ∀ i ≠ k, α i = 0) (f : EuclidD n → ℝ),
      applyMultiDeriv m ι α f = coordPartialDeriv (ι k) f
  | 0, _, k, _, _, _, _ => Fin.elim0 k
  | m + 1, ι, k, α, hk, hne, f => by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · have hsucc0 : α ∘ Fin.succ = 0 := by
          ext i; exact hne i.succ (Fin.succ_ne_zero i)
        change (coordPartialDeriv (ι 0))^[α 0]
            (applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ) f) = coordPartialDeriv (ι 0) f
        rw [hk, hsucc0, applyMultiDeriv_zero]
        rfl
      · have h0 : α 0 = 0 := hne 0 (Fin.succ_ne_zero k').symm
        change (coordPartialDeriv (ι 0))^[α 0]
            (applyMultiDeriv m (ι ∘ Fin.succ) (α ∘ Fin.succ) f) =
          coordPartialDeriv (ι k'.succ) f
        rw [h0, Function.iterate_zero_apply]
        exact applyMultiDeriv_unit m (ι ∘ Fin.succ) k' (α ∘ Fin.succ) hk
          (fun i hi ↦ hne i.succ (fun h ↦ hi (Fin.succ_inj.mp h))) f

/-- Unit multi-index evaluation `∂^(Pi.single j 1) f = ∂_j f`. -/
@[simp] theorem multiIndexPartialDeriv_single {n : ℕ} (j : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    multiIndexPartialDeriv (Pi.single j 1) f = coordPartialDeriv j f := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_unit n id j (Pi.single j 1)
    (Pi.single_eq_same j 1) (fun i hi ↦ Pi.single_eq_of_ne hi 1) f

private theorem applyMultiDeriv_add_fun_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) {f g : EuclidD n → ℝ},
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      EqOn (applyMultiDeriv m ι α (fun y ↦ f y + g y))
        (fun y ↦ applyMultiDeriv m ι α f y + applyMultiDeriv m ι α g y) U
  | 0, _, _, _, _, _, _ => fun _ _ ↦ rfl
  | m + 1, ι, α, f, g, hf, hg => by
      intro x hx
      have hfm := contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf
      have hgm := contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hg
      have heq := iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0)
        (applyMultiDeriv_add_fun_on hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf hg) hx
      exact heq.trans (iterate_coordPartialDeriv_add_on hU (ι 0) (α 0) hfm hgm hx)

/-- Additivity of `multiIndexPartialDeriv` on an open set `U ⊆ ℝ^n` for smooth functions. -/
theorem multiIndexPartialDeriv_add_fun_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (α : Fin n → ℕ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    multiIndexPartialDeriv α (fun y ↦ f y + g y) x =
      multiIndexPartialDeriv α f x + multiIndexPartialDeriv α g x := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv, multiIndexPartialDeriv_eq_applyMultiDeriv,
    multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_add_fun_on hU n id α hf hg hx

private theorem applyMultiDeriv_const_mul_on {n : ℕ} {U : Set (EuclidD n)} (hU : IsOpen U) :
    ∀ (m : ℕ) (ι : Fin m → Fin n) (α : Fin m → ℕ) (c : ℝ) {f : EuclidD n → ℝ},
      ContDiffOn ℝ ∞ f U →
      EqOn (applyMultiDeriv m ι α (fun y ↦ c * f y))
        (fun y ↦ c * applyMultiDeriv m ι α f y) U
  | 0, _, _, _, _, _ => fun _ _ ↦ rfl
  | m + 1, ι, α, c, f, hf => by
      intro x hx
      have hfm := contDiffOn_applyMultiDeriv hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) hf
      have heq := iterate_coordPartialDeriv_eqOn_of_eqOn hU (ι 0) (α 0)
        (applyMultiDeriv_const_mul_on hU m (ι ∘ Fin.succ) (α ∘ Fin.succ) c hf) hx
      exact heq.trans (iterate_coordPartialDeriv_const_mul_on hU (ι 0) (α 0) c hfm hx)

/-- Scalar linearity of `multiIndexPartialDeriv` on an open set `U ⊆ ℝ^n` for smooth functions. -/
theorem multiIndexPartialDeriv_const_mul_on {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (α : Fin n → ℕ) (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    multiIndexPartialDeriv α (fun y ↦ c * f y) x = c * multiIndexPartialDeriv α f x := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv, multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_const_mul_on hU n id α c hf hx

/-- Vanishing of `multiIndexPartialDeriv` on constant functions for `1 ≤ ∑ i, α i`. -/
theorem multiIndexPartialDeriv_const_eq_zero {n : ℕ} {α : Fin n → ℕ}
    (hα : 1 ≤ ∑ i, α i) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    multiIndexPartialDeriv α (fun _ ↦ c) x = 0 := by
  have hex : ∃ j : Fin n, 1 ≤ α j := by
    by_contra hall
    push Not at hall
    have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.lt_one_iff.mp (hall j)
    omega
  obtain ⟨j, hj⟩ := hex
  let β : Fin n → ℕ := fun i ↦ if i = j then α j - 1 else α i
  have hαeq : α = β + Pi.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst hi; simp only [β, Pi.add_apply, ↓reduceIte, Pi.single_eq_same]; omega
    · simp only [β, Pi.add_apply, hi, ↓reduceIte, Pi.single_eq_of_ne hi, add_zero]
  rw [hαeq, multiIndexPartialDeriv_add_on isOpen_univ β (Pi.single j 1)
    contDiffOn_const (mem_univ x), multiIndexPartialDeriv_single]
  have h0 : coordPartialDeriv j (fun _ : EuclidD n ↦ c) = fun _ ↦ 0 := by
    ext y; simp [coordPartialDeriv]
  rw [h0]
  have hmul := multiIndexPartialDeriv_const_mul_on isOpen_univ β 0
    (f := fun _ : EuclidD n ↦ (1 : ℝ)) contDiffOn_const (mem_univ x)
  simpa using hmul

end OpenSetMultiIndex

/-! ### Stein's regularized Lipschitz profile in arbitrary dimension -/

section RegularizedProfile

private def bumpD (d : ℕ) : ContDiffBump (0 : EuclidD d) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def mollifierD (d : ℕ) : EuclidD d → ℝ := (bumpD d).normed volume

private theorem contDiff_mollifierD (d : ℕ) : ContDiff ℝ ∞ (mollifierD d) :=
  (bumpD d).contDiff_normed

private theorem nonneg_mollifierD {d : ℕ} (z : EuclidD d) : 0 ≤ mollifierD d z :=
  (bumpD d).nonneg_normed z

private theorem integral_mollifierD (d : ℕ) : ∫ z : EuclidD d, mollifierD d z = 1 :=
  (bumpD d).integral_normed

private theorem tsupport_mollifierD_subset (d : ℕ) :
    tsupport (mollifierD d) ⊆ closedBall (0 : EuclidD d) (1 / 2) := by
  rw [mollifierD, (bumpD d).tsupport_normed_eq]; rfl

private def scaleKernel {d : ℕ} (Ψ : EuclidD d → ℝ) (k : ℕ) (x : EuclidD1 d)
    (w : EuclidD d) : ℝ :=
  (x (Fin.last d)) ^ (-(k : ℤ)) * Ψ ((x (Fin.last d))⁻¹ • (tangentialCoord x - w))

private def scaleKernelInt {d : ℕ} (φ Ψ : EuclidD d → ℝ) (k : ℕ) (x : EuclidD1 d) : ℝ :=
  ∫ w : EuclidD d, φ w * scaleKernel Ψ k x w

/-- Smoothly regularized boundary profile `Φ(x', t) = ∫ φ(x' - t z) η(z) dz` on `upperHalf d`. -/
def steinRegProfile {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  scaleKernelInt φ (mollifierD d) d x

private theorem scaleKernelInt_eq_z_integral {d : ℕ} (φ Ψ : EuclidD d → ℝ) (k : ℕ)
    {x : EuclidD1 d} (hx : 0 < x (Fin.last d)) :
    scaleKernelInt φ Ψ k x =
      (x (Fin.last d)) ^ ((d : ℤ) - (k : ℤ)) *
        ∫ z : EuclidD d, φ (tangentialCoord x - x (Fin.last d) • z) * Ψ z := by
  unfold scaleKernelInt scaleKernel
  have hpull :
      (∫ w : EuclidD d, φ w * ((x (Fin.last d)) ^ (-(k : ℤ)) *
          Ψ ((x (Fin.last d))⁻¹ • (tangentialCoord x - w)))) =
        (x (Fin.last d)) ^ (-(k : ℤ)) *
          ∫ w : EuclidD d, φ w * Ψ ((x (Fin.last d))⁻¹ • (tangentialCoord x - w)) := by
    rw [← integral_const_mul]
    congr 1; ext w; ring
  rw [hpull]
  have hsub :
      (∫ w : EuclidD d, φ w * Ψ ((x (Fin.last d))⁻¹ • (tangentialCoord x - w))) =
        ∫ u : EuclidD d, φ (tangentialCoord x - u) * Ψ ((x (Fin.last d))⁻¹ • u) := by
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun w ↦ φ w * Ψ ((x (Fin.last d))⁻¹ • (tangentialCoord x - w)))
        volume (tangentialCoord x)).symm
  rw [hsub]
  have hsmul :
      (∫ u : EuclidD d, φ (tangentialCoord x - u) * Ψ ((x (Fin.last d))⁻¹ • u)) =
        (x (Fin.last d)) ^ d *
          ∫ z : EuclidD d, φ (tangentialCoord x - x (Fin.last d) • z) * Ψ z := by
    let F : EuclidD d → ℝ := fun z ↦ φ (tangentialCoord x - x (Fin.last d) • z) * Ψ z
    have hf : (fun u : EuclidD d ↦ φ (tangentialCoord x - u) * Ψ ((x (Fin.last d))⁻¹ • u)) =
        fun u ↦ F ((x (Fin.last d))⁻¹ • u) := by
      ext u; simp [F, smul_smul, mul_inv_cancel₀ hx.ne']
    rw [hf, Measure.integral_comp_inv_smul_of_nonneg (μ := volume) F hx.le,
      finrank_euclideanSpace_fin]
    simp [F]
  rw [hsmul, ← mul_assoc]
  congr 1
  rw [show ((d : ℤ) - (k : ℤ)) = -(k : ℤ) + (d : ℤ) by ring, zpow_add₀ hx.ne']
  norm_cast

private theorem steinRegProfile_eq_z_integral {d : ℕ} (φ : EuclidD d → ℝ) {x : EuclidD1 d}
    (hx : 0 < x (Fin.last d)) :
    steinRegProfile φ x =
      ∫ z : EuclidD d, φ (tangentialCoord x - x (Fin.last d) • z) * mollifierD d z := by
  simpa [steinRegProfile] using scaleKernelInt_eq_z_integral φ (mollifierD d) d hx

private theorem steinRegProfile_const_one {d : ℕ} {x : EuclidD1 d} (hx : 0 < x (Fin.last d)) :
    steinRegProfile (fun _ ↦ (1 : ℝ)) x = 1 := by
  rw [steinRegProfile_eq_z_integral _ hx]
  simp [integral_mollifierD d]

/-- Approximation bound `|Φ(x) - φ(x')| ≤ M · x_d` on `upperHalf d`. -/
theorem abs_steinRegProfile_sub_le {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0}
    (hφ : LipschitzWith M φ) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ upperHalf d) :
    |steinRegProfile φ x - φ (tangentialCoord x)| ≤ (M : ℝ) * x (Fin.last d) := by
  have hxpos : 0 < x (Fin.last d) := hx
  rw [steinRegProfile_eq_z_integral φ hxpos]
  have hφc := hφ.continuous
  have hcs : HasCompactSupport (mollifierD d) := (bumpD d).hasCompactSupport_normed
  have hcont1 : Continuous
      (fun z : EuclidD d ↦ φ (tangentialCoord x - x (Fin.last d) • z) * mollifierD d z) :=
    (hφc.comp (by fun_prop)).mul (contDiff_mollifierD d).continuous
  have hint1 : Integrable
      (fun z : EuclidD d ↦ φ (tangentialCoord x - x (Fin.last d) • z) * mollifierD d z) :=
    hcont1.integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun z : EuclidD d ↦ φ (tangentialCoord x) * mollifierD d z) :=
    (bumpD d).integrable_normed.const_mul _
  have hdiff :
      (∫ z : EuclidD d, φ (tangentialCoord x - x (Fin.last d) • z) * mollifierD d z) -
          φ (tangentialCoord x) =
        ∫ z : EuclidD d, (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
          mollifierD d z := by
    have hconst : ∫ z : EuclidD d, φ (tangentialCoord x) * mollifierD d z =
        φ (tangentialCoord x) := by
      rw [integral_const_mul, integral_mollifierD d, mul_one]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint1 hint2]
    congr 1; ext z; ring
  have hint_sub : Integrable
      (fun z : EuclidD d ↦
        (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) * mollifierD d z) :=
    (hint1.sub hint2).congr (by filter_upwards with z; simp only [Pi.sub_apply]; ring)
  rw [hdiff]
  calc |∫ z : EuclidD d,
          (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) * mollifierD d z|
      ≤ ∫ z : EuclidD d,
          |(φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
            mollifierD d z| := abs_integral_le_integral_abs
    _ ≤ ∫ z : EuclidD d, ((M : ℝ) * x (Fin.last d)) * mollifierD d z := by
        refine integral_mono hint_sub.abs ((bumpD d).integrable_normed.const_mul _) fun z ↦ ?_
        by_cases hz : z ∈ closedBall (0 : EuclidD d) (1 / 2)
        · rw [abs_mul, abs_of_nonneg (nonneg_mollifierD z)]
          have hlip : |φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)| ≤
              (M : ℝ) * ‖(tangentialCoord x - x (Fin.last d) • z) - tangentialCoord x‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using
              hφ.dist_le_mul (tangentialCoord x - x (Fin.last d) • z) (tangentialCoord x)
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hxpos.le] at hlip
          have hzle : ‖z‖ ≤ 1 := by
            have h12 : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz
            linarith
          have hbound : |φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)| ≤
              (M : ℝ) * x (Fin.last d) := by
            calc |φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)|
                ≤ (M : ℝ) * (x (Fin.last d) * ‖z‖) := hlip
              _ ≤ (M : ℝ) * (x (Fin.last d) * 1) := by gcongr
              _ = (M : ℝ) * x (Fin.last d) := by ring
          exact mul_le_mul_of_nonneg_right hbound (nonneg_mollifierD z)
        · have hm0 : mollifierD d z = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hz (tsupport_mollifierD_subset d hm)
          simp [hm0]
    _ = (M : ℝ) * x (Fin.last d) := by rw [integral_const_mul, integral_mollifierD d, mul_one]

private def stepKernel {d : ℕ} (j : Fin (d + 1)) (k : ℕ) (Ψ : EuclidD d → ℝ)
    (z : EuclidD d) : ℝ :=
  Fin.lastCases (-(k : ℝ) * Ψ z - fderiv ℝ Ψ z z)
    (fun i : Fin d ↦ fderiv ℝ Ψ z (EuclideanSpace.single i 1)) j

private theorem contDiff_stepKernel {d : ℕ} (j : Fin (d + 1)) (k : ℕ) {Ψ : EuclidD d → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) : ContDiff ℝ ∞ (stepKernel j k Ψ) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Ψ) := hΨ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)
  refine Fin.lastCases ?_ ?_ j
  · have hfn : stepKernel (Fin.last d) k Ψ = fun z ↦ -(k : ℝ) * Ψ z - fderiv ℝ Ψ z z := by
      ext z; simp [stepKernel]
    rw [hfn]
    exact (contDiff_const.mul hΨ).sub (hfd.clm_apply contDiff_id)
  · intro i
    have hfn : stepKernel i.castSucc k Ψ =
        fun z ↦ fderiv ℝ Ψ z (EuclideanSpace.single i 1) := by
      ext z; simp [stepKernel]
    rw [hfn]
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff).comp hfd

private theorem tsupport_stepKernel_subset {d : ℕ} (j : Fin (d + 1)) (k : ℕ) {Ψ : EuclidD d → ℝ}
    (hΨ : tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2)) :
    tsupport (stepKernel j k Ψ) ⊆ closedBall (0 : EuclidD d) (1 / 2) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hz
  by_contra hnot
  have hnot' : z ∉ tsupport Ψ := fun hm ↦ hnot (hΨ hm)
  have h0 : Ψ z = 0 := image_eq_zero_of_notMem_tsupport hnot'
  have hd0 : fderiv ℝ Ψ z = 0 := fderiv_of_notMem_tsupport ℝ hnot'
  refine Fin.lastCases (motive := fun m ↦ stepKernel m k Ψ z ≠ 0 → False) ?_ ?_ j hz
  · simp [stepKernel, h0, hd0]
  · intro i; simp [stepKernel, hd0]

private theorem contDiffOn_scaleKernel {d : ℕ} (Ψ : EuclidD d → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ scaleKernel Ψ k p.1 p.2)
      (upperHalf d ×ˢ (univ : Set (EuclidD d))) := by
  have hcoord : ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ p.1 (Fin.last d))
      (upperHalf d ×ˢ univ) :=
    ((EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).contDiff.comp
      contDiff_fst).contDiffOn
  have hne : ∀ p ∈ upperHalf d ×ˢ (univ : Set (EuclidD d)), p.1 (Fin.last d) ≠ 0 :=
    fun p hp ↦ ne_of_gt hp.1
  have hinv : ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ (p.1 (Fin.last d))⁻¹)
      (upperHalf d ×ˢ univ) := hcoord.inv hne
  have hpow : ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ (p.1 (Fin.last d)) ^ (-(k : ℤ)))
      (upperHalf d ×ˢ univ) := by
    refine (hinv.pow k).congr fun p _ ↦ ?_
    dsimp only
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hdiff : ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ tangentialCoord p.1 - p.2)
      (upperHalf d ×ˢ univ) :=
    (((tangentialCLM d).contDiff.comp contDiff_fst).sub contDiff_snd).contDiffOn
  have harg : ContDiffOn ℝ ∞
      (fun p : EuclidD1 d × EuclidD d ↦ (p.1 (Fin.last d))⁻¹ • (tangentialCoord p.1 - p.2))
      (upperHalf d ×ˢ univ) := hinv.smul hdiff
  exact hpow.mul (hΨ.comp_contDiffOn harg)

private theorem coordPartialDeriv_scaleKernel {d : ℕ} (Ψ : EuclidD d → ℝ) (hΨ : ContDiff ℝ ∞ Ψ)
    (k : ℕ) (j : Fin (d + 1)) {x : EuclidD1 d} (hx : 0 < x (Fin.last d)) (w : EuclidD d) :
    coordPartialDeriv j (fun y ↦ scaleKernel Ψ k y w) x =
      scaleKernel (stepKernel j k Ψ) (k + 1) x w := by
  have hxne : x (Fin.last d) ≠ 0 := hx.ne'
  have hcoord : HasFDerivAt (fun y : EuclidD1 d ↦ y (Fin.last d))
      (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).hasFDerivAt
  have hpow_z : HasFDerivAt (fun y : EuclidD1 d ↦ (y (Fin.last d)) ^ (-(k : ℤ)))
      ((-(k : ℝ) * (x (Fin.last d)) ^ (-(k : ℤ) - 1)) •
        (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ)) x := by
    have h1 := (hasDerivAt_zpow (𝕜 := ℝ) (-(k : ℤ)) (x (Fin.last d))
      (Or.inl hxne)).comp_hasFDerivAt x hcoord
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_natCast] using h1
  have hinv : HasFDerivAt (fun y : EuclidD1 d ↦ (y (Fin.last d))⁻¹)
      ((-((x (Fin.last d)) ^ 2)⁻¹) •
        (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ)) x :=
    (hasDerivAt_inv hxne).comp_hasFDerivAt x hcoord
  have hsub : HasFDerivAt (fun y : EuclidD1 d ↦ tangentialCoord y - w) (tangentialCLM d) x := by
    have h1 := (tangentialCLM d).hasFDerivAt.fun_sub (hasFDerivAt_const w x)
    have htang : (fun y : EuclidD1 d ↦ tangentialCLM d y - w) = fun y ↦ tangentialCoord y - w :=
      funext fun y ↦ by simp [tangentialCLM_apply]
    simpa [htang] using h1
  have harg : HasFDerivAt (fun y : EuclidD1 d ↦ (y (Fin.last d))⁻¹ • (tangentialCoord y - w))
      (((-((x (Fin.last d)) ^ 2)⁻¹) •
          (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ)).smulRight
        (tangentialCoord x - w) + (x (Fin.last d))⁻¹ • tangentialCLM d) x := by
    simpa [add_comm] using hinv.fun_smul hsub
  set u : EuclidD d := (x (Fin.last d))⁻¹ • (tangentialCoord x - w)
  have hΨu : HasFDerivAt Ψ (fderiv ℝ Ψ u) u := (hΨ.differentiable (by simp) u).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclidD1 d ↦ Ψ ((y (Fin.last d))⁻¹ • (tangentialCoord y - w)))
      ((fderiv ℝ Ψ u).comp
        (((-((x (Fin.last d)) ^ 2)⁻¹) •
            (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ)).smulRight
          (tangentialCoord x - w) + (x (Fin.last d))⁻¹ • tangentialCLM d)) x :=
    hΨu.comp x harg
  have hprod := hpow_z.fun_mul hcomp
  have hproj (v : EuclidD1 d) : (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ) v =
      v (Fin.last d) := rfl
  rw [coordPartialDeriv, show (fun y ↦ scaleKernel Ψ k y w) =
    fun y ↦ (y (Fin.last d)) ^ (-(k : ℤ)) *
      Ψ ((y (Fin.last d))⁻¹ • (tangentialCoord y - w)) from rfl, hprod.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, hproj, tangentialCLM_apply]
  refine Fin.lastCases ?_ ?_ j
  · have he2 : (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) (Fin.last d) = 1 := by
      simp
    have het : tangentialCoord (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) = 0 :=
      tangentialCoord_single_last
    change (x (Fin.last d)) ^ (-(k : ℤ)) *
        fderiv ℝ Ψ u (((-((x (Fin.last d)) ^ 2)⁻¹) *
            (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) (Fin.last d)) •
            (tangentialCoord x - w) +
          (x (Fin.last d))⁻¹ • tangentialCoord
            (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d)) +
        Ψ u * (-(k : ℝ) * (x (Fin.last d)) ^ (-(k : ℤ) - 1) *
          (EuclideanSpace.single (Fin.last d) (1 : ℝ) : EuclidD1 d) (Fin.last d)) =
      scaleKernel (stepKernel (Fin.last d) k Ψ) (k + 1) x w
    rw [he2, het]
    simp only [smul_zero, add_zero, mul_one, scaleKernel, stepKernel, Fin.lastCases_last]
    have hsm : (-((x (Fin.last d)) ^ 2)⁻¹) • (tangentialCoord x - w) =
        (-(x (Fin.last d))⁻¹) • u := by
      simp only [u, smul_smul]; congr 1; field_simp
    rw [hsm, map_smul, smul_eq_mul]
    have hexp1 : -(k : ℤ) - 1 = -(↑(k + 1) : ℤ) := by push_cast; ring
    have hpow_next : (x (Fin.last d)) ^ (-(k : ℤ)) * -(x (Fin.last d))⁻¹ =
        -(x (Fin.last d)) ^ (-(↑(k + 1) : ℤ)) := by
      rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add₀ hxne,
        zpow_neg_one]
      ring
    rw [hexp1]; push_cast
    calc (x (Fin.last d)) ^ (-(k : ℤ)) * (-(x (Fin.last d))⁻¹ * fderiv ℝ Ψ u u) +
          Ψ u * (-(k : ℝ) * (x (Fin.last d)) ^ (-(↑(k + 1) : ℤ)))
        = ((x (Fin.last d)) ^ (-(k : ℤ)) * -(x (Fin.last d))⁻¹) * fderiv ℝ Ψ u u +
            -(k : ℝ) * (x (Fin.last d)) ^ (-(↑(k + 1) : ℤ)) * Ψ u := by ring
      _ = (-(x (Fin.last d)) ^ (-(↑(k + 1) : ℤ))) * fderiv ℝ Ψ u u +
            -(k : ℝ) * (x (Fin.last d)) ^ (-(↑(k + 1) : ℤ)) * Ψ u := by rw [hpow_next]
      _ = (x (Fin.last d)) ^ (-(↑(k + 1) : ℤ)) *
            (-(k : ℝ) * Ψ u - fderiv ℝ Ψ u u) := by ring
  · intro i
    have he2 : (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) (Fin.last d) = 0 := by
      simp [Fin.castSucc_ne_last i]
    have het : tangentialCoord (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) =
        EuclideanSpace.single i 1 := tangentialCoord_single_castSucc i
    change (x (Fin.last d)) ^ (-(k : ℤ)) *
        fderiv ℝ Ψ u (((-((x (Fin.last d)) ^ 2)⁻¹) *
            (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) (Fin.last d)) •
            (tangentialCoord x - w) +
          (x (Fin.last d))⁻¹ • tangentialCoord
            (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d)) +
        Ψ u * (-(k : ℝ) * (x (Fin.last d)) ^ (-(k : ℤ) - 1) *
          (EuclideanSpace.single i.castSucc (1 : ℝ) : EuclidD1 d) (Fin.last d)) =
      scaleKernel (stepKernel i.castSucc k Ψ) (k + 1) x w
    rw [he2, het]
    simp only [mul_zero, zero_smul, zero_add, map_smul, smul_eq_mul, add_zero,
      scaleKernel, stepKernel, Fin.lastCases_castSucc]
    rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1 : ℤ) by push_cast; ring, zpow_add₀ hxne,
      zpow_neg_one]
    ring

private theorem scaleKernelInt_contDiffOn_and_coordPartialDeriv {d : ℕ} {φ Ψ : EuclidD d → ℝ}
    (hφ : Continuous φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨsupp : tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2)) (k : ℕ) :
    ContDiffOn ℝ ∞ (scaleKernelInt φ Ψ k) (upperHalf d) ∧
      ∀ j : Fin (d + 1), ∀ x ∈ upperHalf d,
        coordPartialDeriv j (scaleKernelInt φ Ψ k) x =
          scaleKernelInt φ (stepKernel j k Ψ) (k + 1) x := by
  have hloc : ∀ x₀ ∈ upperHalf d,
      ContDiffAt ℝ ∞ (scaleKernelInt φ Ψ k) x₀ ∧
        ∀ j : Fin (d + 1), coordPartialDeriv j (scaleKernelInt φ Ψ k) x₀ =
          scaleKernelInt φ (stepKernel j k Ψ) (k + 1) x₀ := by
    intro x₀ hx₀
    have hx₀pos : 0 < x₀ (Fin.last d) := hx₀
    let U : Set (EuclidD1 d) :=
      {x | ‖tangentialCoord x - tangentialCoord x₀‖ < 1 ∧
        x₀ (Fin.last d) / 2 < x (Fin.last d) ∧ x (Fin.last d) < 2 * x₀ (Fin.last d)}
    have hUopen : IsOpen U :=
      (isOpen_lt ((tangentialCLM d).continuous.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt continuous_const
          (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (Fin.last d) : EuclidD1 d →L[ℝ] ℝ).continuous
            continuous_const))
    have hx₀U : x₀ ∈ U := ⟨by simp, by linarith, by linarith⟩
    have hUsub : U ⊆ upperHalf d := fun x hx ↦ by
      change 0 < x (Fin.last d); linarith [hx.2.1]
    let K : Set (EuclidD d) := closedBall (tangentialCoord x₀) (1 + x₀ (Fin.last d))
    have hKcomp : IsCompact K := isCompact_closedBall _ _
    have hKmeas : MeasurableSet K := measurableSet_closedBall
    have hvanish : ∀ (Ψ' : EuclidD d → ℝ),
        tsupport Ψ' ⊆ closedBall (0 : EuclidD d) (1 / 2) →
        ∀ (m : ℕ) (x : EuclidD1 d), x ∈ U → ∀ w ∉ K, φ w * scaleKernel Ψ' m x w = 0 := by
      intro Ψ' hsupp' m x hx w hw
      have hnot : (x (Fin.last d))⁻¹ • (tangentialCoord x - w) ∉
          closedBall (0 : EuclidD d) (1 / 2) := by
        intro hmem
        apply hw
        have hpos : 0 < x (Fin.last d) := hUsub hx
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
          at hmem
        have hwx : ‖w - tangentialCoord x‖ ≤ x (Fin.last d) / 2 := by
          rw [norm_sub_rev]
          have hmul := mul_le_mul_of_nonneg_left hmem hpos.le
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
          linarith
        have htri : ‖w - tangentialCoord x₀‖ ≤
            ‖w - tangentialCoord x‖ + ‖tangentialCoord x - tangentialCoord x₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (w - tangentialCoord x) (tangentialCoord x - tangentialCoord x₀)
        rw [mem_closedBall, dist_eq_norm]
        linarith [hx.1, hx.2.2]
      have h0 : Ψ' ((x (Fin.last d))⁻¹ • (tangentialCoord x - w)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsupp' hm)
      simp [scaleKernel, h0]
    have hEqU : ∀ (Ψ' : EuclidD d → ℝ), tsupport Ψ' ⊆ closedBall (0 : EuclidD d) (1 / 2) →
        ∀ (m : ℕ) (x : EuclidD1 d), x ∈ U →
          scaleKernelInt φ Ψ' m x =
            ∫ y : K, φ y.1 • scaleKernel Ψ' m x y.1 ∂(volume.comap ((↑) : K → EuclidD d)) := by
      intro Ψ' hsupp' m x hx
      rw [scaleKernelInt,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
          (fun w hw ↦ hvanish Ψ' hsupp' m x hx w hw),
        ← integral_subtype_comap hKmeas]
      simp [smul_eq_mul]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKcomp
    have : IsFiniteMeasure (volume.comap ((↑) : K → EuclidD d)) :=
      ⟨by rw [(MeasurableEmbedding.subtype_coe hKmeas).comap_apply, image_univ, Subtype.range_coe]
          exact measure_closedBall_lt_top⟩
    have hφint : Integrable (fun y : K ↦ φ y.1) (volume.comap ((↑) : K → EuclidD d)) :=
      integrableOn_univ.1
        ((hφ.comp continuous_subtype_val).continuousOn.integrableOn_compact isCompact_univ)
    have hFcd : ContDiffOn ℝ ∞ (fun p : EuclidD1 d × EuclidD d ↦ scaleKernel Ψ k p.1 p.2)
        (upperHalf d ×ˢ univ) := contDiffOn_scaleKernel Ψ hΨ k
    have hWopen : IsOpen (upperHalf d ×ˢ (univ : Set (EuclidD d))) :=
      (isOpen_upperHalf d).prod isOpen_univ
    have hcdU : ContDiffOn ℝ ∞
        (fun x ↦ ∫ y : K, φ y.1 • scaleKernel Ψ k x y.1
          ∂(volume.comap ((↑) : K → EuclidD d))) U :=
      TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := volume.comap ((↑) : K → EuclidD d))
        (ι := ((↑) : K → EuclidD d)) (W := upperHalf d ×ˢ univ) hφint continuous_subtype_val
        hWopen hFcd fun x hx _ ↦ ⟨hUsub hx, mem_univ _⟩
    have hcdAt : ContDiffAt ℝ ∞ (scaleKernelInt φ Ψ k) x₀ := by
      refine (hcdU.contDiffAt (hUopen.mem_nhds hx₀U)).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨U, hUopen.mem_nhds hx₀U, fun x hx ↦ hEqU Ψ hΨsupp k x hx⟩
    refine ⟨hcdAt, fun j ↦ ?_⟩
    have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
      (μ := volume.comap ((↑) : K → EuclidD d)) (ι := ((↑) : K → EuclidD d))
      (W := upperHalf d ×ˢ univ) hφint continuous_subtype_val hWopen (hFcd.of_le (by simp))
      (x₀ := x₀) fun _ ↦ ⟨hx₀, mem_univ _⟩
    have hfd_eq : fderiv ℝ (scaleKernelInt φ Ψ k) x₀ =
        ∫ y : K, φ y.1 • fderiv ℝ (fun x ↦ scaleKernel Ψ k x y.1) x₀
          ∂(volume.comap ((↑) : K → EuclidD d)) := by
      have heq : (scaleKernelInt φ Ψ k) =ᶠ[𝓝 x₀]
          fun x ↦ ∫ y : K, φ y.1 • scaleKernel Ψ k x y.1
            ∂(volume.comap ((↑) : K → EuclidD d)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hUopen.mem_nhds hx₀U, fun x hx ↦ hEqU Ψ hΨsupp k x hx⟩
      rw [heq.fderiv_eq, hfd.fderiv]
    have hDcont : ContinuousOn (fun p : EuclidD1 d × EuclidD d ↦
        fderiv ℝ (fun x ↦ scaleKernel Ψ k x p.2) p.1) (upperHalf d ×ˢ univ) :=
      ((hFcd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).fderiv_partial_of_isOpen (m := 0)
        hWopen).continuousOn
    have hintD : Integrable (fun y : K ↦ φ y.1 • fderiv ℝ (fun x ↦ scaleKernel Ψ k x y.1) x₀)
        (volume.comap ((↑) : K → EuclidD d)) :=
      TauCeti.integrable_smul_of_continuousOn hφint continuous_subtype_val hDcont
        fun _ ↦ ⟨hx₀, mem_univ _⟩
    rw [coordPartialDeriv, hfd_eq,
      ContinuousLinearMap.integral_apply hintD (EuclideanSpace.single j 1),
      hEqU (stepKernel j k Ψ) (tsupport_stepKernel_subset j k hΨsupp) (k + 1) x₀ hx₀U]
    congr 1; ext y
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [← coordPartialDeriv, coordPartialDeriv_scaleKernel Ψ hΨ k j hx₀pos y.1]
  exact ⟨fun x hx ↦ (hloc x hx).1.contDiffWithinAt, fun j x hx ↦ (hloc x hx).2 j⟩

private def iterStepKernel {d : ℕ} (j : Fin (d + 1)) :
    ℕ → ℕ → (EuclidD d → ℝ) → (EuclidD d → ℝ)
  | 0, _, Ψ => Ψ
  | n + 1, k, Ψ => stepKernel j (k + n) (iterStepKernel j n k Ψ)

private theorem contDiff_iterStepKernel {d : ℕ} (j : Fin (d + 1)) :
    ∀ (n k : ℕ) {Ψ : EuclidD d → ℝ}, ContDiff ℝ ∞ Ψ →
      ContDiff ℝ ∞ (iterStepKernel j n k Ψ)
  | 0, _, _, hΨ => hΨ
  | n + 1, k, _, hΨ => contDiff_stepKernel j (k + n) (contDiff_iterStepKernel j n k hΨ)

private theorem tsupport_iterStepKernel_subset {d : ℕ} (j : Fin (d + 1)) :
    ∀ (n k : ℕ) {Ψ : EuclidD d → ℝ}, tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2) →
      tsupport (iterStepKernel j n k Ψ) ⊆ closedBall (0 : EuclidD d) (1 / 2)
  | 0, _, _, hΨ => hΨ
  | n + 1, k, _, hΨ =>
      tsupport_stepKernel_subset j (k + n) (tsupport_iterStepKernel_subset j n k hΨ)

private theorem iterate_coordPartialDeriv_scaleKernelInt {d : ℕ} (j : Fin (d + 1)) :
    ∀ (n k : ℕ) {φ Ψ : EuclidD d → ℝ}, Continuous φ → ContDiff ℝ ∞ Ψ →
      tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2) →
      EqOn ((coordPartialDeriv j)^[n] (scaleKernelInt φ Ψ k))
        (scaleKernelInt φ (iterStepKernel j n k Ψ) (k + n)) (upperHalf d)
  | 0, _, _, _, _, _, _ => fun _ _ ↦ rfl
  | n + 1, k, φ, Ψ, hφ, hΨ, hsupp => by
      intro x hx
      rw [Function.iterate_succ_apply']
      have ih := iterate_coordPartialDeriv_scaleKernelInt j n k hφ hΨ hsupp
      have h1 := coordPartialDeriv_congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨upperHalf d, (isOpen_upperHalf d).mem_nhds hx, ih⟩) j
      have h2 := (scaleKernelInt_contDiffOn_and_coordPartialDeriv hφ
        (contDiff_iterStepKernel j n k hΨ)
        (tsupport_iterStepKernel_subset j n k hsupp) (k + n)).2 j x hx
      simpa [iterStepKernel, Nat.add_assoc] using h1.trans h2

private def foldStepKernel {d : ℕ} :
    ∀ (m : ℕ), (Fin m → Fin (d + 1)) → (Fin m → ℕ) → ℕ → (EuclidD d → ℝ) → (EuclidD d → ℝ)
  | 0, _, _, _, Ψ => Ψ
  | m + 1, ι, α, k₀, Ψ =>
      let kRest := ∑ j : Fin m, α j.succ
      iterStepKernel (ι 0) (α 0) (k₀ + kRest)
        (foldStepKernel m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ Ψ)

private theorem contDiff_foldStepKernel {d : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin (d + 1)) (α : Fin m → ℕ) (k₀ : ℕ) {Ψ : EuclidD d → ℝ},
      ContDiff ℝ ∞ Ψ → ContDiff ℝ ∞ (foldStepKernel m ι α k₀ Ψ)
  | 0, _, _, _, _, hΨ => hΨ
  | m + 1, ι, α, k₀, _, hΨ =>
      contDiff_iterStepKernel (ι 0) (α 0) _
        (contDiff_foldStepKernel m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ hΨ)

private theorem tsupport_foldStepKernel_subset {d : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin (d + 1)) (α : Fin m → ℕ) (k₀ : ℕ) {Ψ : EuclidD d → ℝ},
      tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2) →
      tsupport (foldStepKernel m ι α k₀ Ψ) ⊆ closedBall (0 : EuclidD d) (1 / 2)
  | 0, _, _, _, _, hΨ => hΨ
  | m + 1, ι, α, k₀, _, hΨ =>
      tsupport_iterStepKernel_subset (ι 0) (α 0) _
        (tsupport_foldStepKernel_subset m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ hΨ)

private theorem applyMultiDeriv_scaleKernelInt {d : ℕ} :
    ∀ (m : ℕ) (ι : Fin m → Fin (d + 1)) (α : Fin m → ℕ) (k₀ : ℕ) {φ Ψ : EuclidD d → ℝ},
      Continuous φ → ContDiff ℝ ∞ Ψ →
      tsupport Ψ ⊆ closedBall (0 : EuclidD d) (1 / 2) →
      EqOn (applyMultiDeriv m ι α (scaleKernelInt φ Ψ k₀))
        (scaleKernelInt φ (foldStepKernel m ι α k₀ Ψ) (k₀ + ∑ j : Fin m, α j))
        (upperHalf d)
  | 0, _, _, _, _, _, _, _, _ => fun _ _ ↦ by simp [applyMultiDeriv, foldStepKernel]
  | m + 1, ι, α, k₀, φ, Ψ, hφ, hΨ, hsupp => by
      intro x hx
      have ih := applyMultiDeriv_scaleKernelInt m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ hφ hΨ hsupp
      have h1 := iterate_coordPartialDeriv_eqOn_of_eqOn (isOpen_upperHalf d) (ι 0) (α 0) ih hx
      have h2 := iterate_coordPartialDeriv_scaleKernelInt (ι 0) (α 0)
        (k₀ + ∑ j : Fin m, α j.succ) hφ
        (contDiff_foldStepKernel m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ hΨ)
        (tsupport_foldStepKernel_subset m (ι ∘ Fin.succ) (α ∘ Fin.succ) k₀ hsupp) hx
      have hsum : k₀ + ∑ j : Fin m, α j.succ + α 0 = k₀ + ∑ j : Fin (m + 1), α j := by
        rw [Fin.sum_univ_succ]; ring
      simpa [applyMultiDeriv, foldStepKernel, hsum] using h1.trans h2

private def multiStepKernel {d : ℕ} (α : Fin (d + 1) → ℕ) : EuclidD d → ℝ :=
  foldStepKernel (d + 1) id α d (mollifierD d)

private theorem contDiff_multiStepKernel {d : ℕ} (α : Fin (d + 1) → ℕ) :
    ContDiff ℝ ∞ (multiStepKernel α) :=
  contDiff_foldStepKernel (d + 1) id α d (contDiff_mollifierD d)

private theorem tsupport_multiStepKernel_subset {d : ℕ} (α : Fin (d + 1) → ℕ) :
    tsupport (multiStepKernel α) ⊆ closedBall (0 : EuclidD d) (1 / 2) :=
  tsupport_foldStepKernel_subset (d + 1) id α d (tsupport_mollifierD_subset d)

private theorem hasCompactSupport_multiStepKernel {d : ℕ} (α : Fin (d + 1) → ℕ) :
    HasCompactSupport (multiStepKernel α) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
    ((subset_tsupport _).trans (tsupport_multiStepKernel_subset α))

/-- Smoothness `ContDiffOn ℝ ∞ (steinRegProfile φ) (upperHalf d)` for continuous `φ`. -/
theorem contDiffOn_steinRegProfile {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) :
    ContDiffOn ℝ ∞ (steinRegProfile φ) (upperHalf d) :=
  (scaleKernelInt_contDiffOn_and_coordPartialDeriv hφ (contDiff_mollifierD d)
    (tsupport_mollifierD_subset d) d).1

private theorem multiIndexPartialDeriv_steinRegProfile {d : ℕ} {φ : EuclidD d → ℝ}
    (hφ : Continuous φ) (α : Fin (d + 1) → ℕ) {x : EuclidD1 d} (hx : x ∈ upperHalf d) :
    multiIndexPartialDeriv α (steinRegProfile φ) x =
      scaleKernelInt φ (multiStepKernel α) (d + ∑ i, α i) x := by
  rw [multiIndexPartialDeriv_eq_applyMultiDeriv]
  exact applyMultiDeriv_scaleKernelInt (d + 1) id α d hφ (contDiff_mollifierD d)
    (tsupport_mollifierD_subset d) hx

private theorem integral_multiStepKernel_eq_zero {d : ℕ} {α : Fin (d + 1) → ℕ}
    (hα : 1 ≤ ∑ i, α i) : ∫ z : EuclidD d, multiStepKernel α z = 0 := by
  let eLast : EuclidD1 d := EuclideanSpace.single (Fin.last d) 1
  have heLast : eLast ∈ upperHalf d := by change 0 < eLast (Fin.last d); simp [eLast]
  have h1 : multiIndexPartialDeriv α (steinRegProfile (fun _ : EuclidD d ↦ (1 : ℝ))) eLast =
      0 := by
    have heq : EqOn (steinRegProfile (fun _ : EuclidD d ↦ (1 : ℝ))) (fun _ ↦ (1 : ℝ))
        (upperHalf d) := fun y hy ↦ steinRegProfile_const_one hy
    rw [multiIndexPartialDeriv_eqOn_of_eqOn (isOpen_upperHalf d) α heq heLast,
      multiIndexPartialDeriv_const_eq_zero hα 1 eLast]
  have h2 := multiIndexPartialDeriv_steinRegProfile (φ := fun _ : EuclidD d ↦ (1 : ℝ))
    continuous_const α heLast
  rw [h1, scaleKernelInt_eq_z_integral _ _ _ heLast] at h2
  have heval : eLast (Fin.last d) = 1 := by simp [eLast]
  simpa [heval] using h2.symm

/-- Universal constant `C_α = ∫ ‖z‖ · |Ψ_α(z)| dz ≥ 0` bounding `∂^α (steinRegProfile φ)`. -/
def steinRegProfileDerivConst {d : ℕ} (α : Fin (d + 1) → ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ * |multiStepKernel α z|

/-- Nonnegativity `0 ≤ steinRegProfileDerivConst α`. -/
theorem steinRegProfileDerivConst_nonneg {d : ℕ} (α : Fin (d + 1) → ℕ) :
    0 ≤ steinRegProfileDerivConst α :=
  integral_nonneg fun z ↦ mul_nonneg (norm_nonneg z) (abs_nonneg _)

/-- Scale-invariant derivative bound `|∂^α Φ(x)| ≤ C_α · M · x_d^(1 - |α|)` for `|α| ≥ 1`. -/
theorem abs_multiIndexPartialDeriv_steinRegProfile_le {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ≥0} (hφ : LipschitzWith M φ)
    {α : Fin (d + 1) → ℕ} (hα : 1 ≤ ∑ i, α i) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ upperHalf d) :
    |multiIndexPartialDeriv α (steinRegProfile φ) x| ≤
      steinRegProfileDerivConst α * (M : ℝ) * (x (Fin.last d)) ^ (1 - (∑ i, α i : ℤ)) := by
  have hφc := hφ.continuous
  have hxpos : 0 < x (Fin.last d) := hx
  rw [multiIndexPartialDeriv_steinRegProfile hφc α hx, scaleKernelInt_eq_z_integral _ _ _ hxpos]
  have hcs := hasCompactSupport_multiStepKernel α
  have hcont1 : Continuous
      (fun z : EuclidD d ↦ φ (tangentialCoord x - x (Fin.last d) • z) * multiStepKernel α z) :=
    (hφc.comp (by fun_prop)).mul (contDiff_multiStepKernel α).continuous
  have hint1 : Integrable (fun z : EuclidD d ↦
      φ (tangentialCoord x - x (Fin.last d) • z) * multiStepKernel α z) :=
    hcont1.integrable_of_hasCompactSupport hcs.mul_left
  have hint2 : Integrable (fun z : EuclidD d ↦ φ (tangentialCoord x) * multiStepKernel α z) :=
    ((contDiff_multiStepKernel α).continuous.integrable_of_hasCompactSupport hcs).const_mul _
  have hsub : (∫ z : EuclidD d,
        φ (tangentialCoord x - x (Fin.last d) • z) * multiStepKernel α z) =
      ∫ z : EuclidD d,
        (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
          multiStepKernel α z := by
    have hz : ∫ z : EuclidD d, φ (tangentialCoord x) * multiStepKernel α z = 0 := by
      rw [integral_const_mul, integral_multiStepKernel_eq_zero hα, mul_zero]
    rw [← sub_zero (∫ z, _), ← hz, ← integral_sub hint1 hint2]
    congr 1; ext z; ring
  have hint_sub : Integrable
      (fun z : EuclidD d ↦
        (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
          multiStepKernel α z) :=
    (hint1.sub hint2).congr (by filter_upwards with z; simp only [Pi.sub_apply]; ring)
  rw [hsub, abs_mul, abs_of_pos (zpow_pos hxpos _)]
  have hint_rhs : Integrable (fun z : EuclidD d ↦ ‖z‖ * |multiStepKernel α z|) :=
    (continuous_norm.mul
      (contDiff_multiStepKernel α).continuous.abs).integrable_of_hasCompactSupport
      hcs.abs.mul_left
  have habs_le :
      |∫ z : EuclidD d,
          (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
            multiStepKernel α z| ≤
        (M : ℝ) * x (Fin.last d) * steinRegProfileDerivConst α := by
    calc |∫ z : EuclidD d,
            (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
              multiStepKernel α z|
        ≤ ∫ z : EuclidD d,
            |(φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
              multiStepKernel α z| := abs_integral_le_integral_abs
      _ ≤ ∫ z : EuclidD d, ((M : ℝ) * x (Fin.last d)) * (‖z‖ * |multiStepKernel α z|) := by
          refine integral_mono hint_sub.abs (hint_rhs.const_mul _) fun z ↦ ?_
          rw [abs_mul]
          have hlip : |φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)| ≤
              (M : ℝ) * ‖(tangentialCoord x - x (Fin.last d) • z) - tangentialCoord x‖ := by
            simpa [Real.dist_eq, dist_eq_norm] using
              hφ.dist_le_mul (tangentialCoord x - x (Fin.last d) • z) (tangentialCoord x)
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hxpos.le] at hlip
          calc |φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)| *
                |multiStepKernel α z|
              ≤ ((M : ℝ) * (x (Fin.last d) * ‖z‖)) * |multiStepKernel α z| :=
                mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
            _ = ((M : ℝ) * x (Fin.last d)) * (‖z‖ * |multiStepKernel α z|) := by ring
      _ = (M : ℝ) * x (Fin.last d) * steinRegProfileDerivConst α := by
          rw [integral_const_mul, steinRegProfileDerivConst]
  have hexp : (x (Fin.last d)) ^ ((d : ℤ) - ((d + ∑ i, α i : ℕ) : ℤ)) *
        x (Fin.last d) =
      (x (Fin.last d)) ^ (1 - (∑ i, α i : ℤ)) := by
    rw [show (1 - (∑ i, α i : ℤ)) =
      ((d : ℤ) - ((d + ∑ i, α i : ℕ) : ℤ)) + 1 by push_cast; ring,
      zpow_add_one₀ hxpos.ne']
  calc (x (Fin.last d)) ^ ((d : ℤ) - ((d + ∑ i, α i : ℕ) : ℤ)) *
          |∫ z : EuclidD d,
            (φ (tangentialCoord x - x (Fin.last d) • z) - φ (tangentialCoord x)) *
              multiStepKernel α z|
      ≤ (x (Fin.last d)) ^ ((d : ℤ) - ((d + ∑ i, α i : ℕ) : ℤ)) *
          ((M : ℝ) * x (Fin.last d) * steinRegProfileDerivConst α) :=
        mul_le_mul_of_nonneg_left habs_le (zpow_nonneg hxpos.le _)
    _ = steinRegProfileDerivConst α * (M : ℝ) *
          ((x (Fin.last d)) ^ ((d : ℤ) - ((d + ∑ i, α i : ℕ) : ℤ)) *
            x (Fin.last d)) := by ring
    _ = steinRegProfileDerivConst α * (M : ℝ) *
          (x (Fin.last d)) ^ (1 - (∑ i, α i : ℤ)) := by rw [hexp]

end RegularizedProfile

end PaperLib.Analysis.Sobolev
