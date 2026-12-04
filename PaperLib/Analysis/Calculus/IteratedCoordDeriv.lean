/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Iterated Coordinate Directional Derivatives on Euclidean Space

This module defines tuples of standard Euclidean basis vectors indexed by lists of coordinate
indices, first-order coordinate directional derivatives via `lineDeriv`, and their iterated
composition on `EuclideanSpace ℝ (Fin d)` for arbitrary dimension `d : ℕ` and arbitrary real normed
target space `F`. It establishes unit norms for basis-tuple entries, list-concatenation
composition, locality on open sets, and identification on open sets with evaluations of
`iteratedFDeriv` at basis tuples. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.basisTuple`: the tuple `Fin β.length → EuclideanSpace ℝ (Fin d)` of standard
  orthonormal basis vectors corresponding to a coordinate list `β : List (Fin d)`.
- `PaperLib.Analysis.euclideanCoordDeriv`: the `i`-th coordinate directional derivative
  `lineDeriv ℝ f x (EuclideanSpace.single i 1)` of `f : EuclideanSpace ℝ (Fin d) → F`.
- `PaperLib.Analysis.iterEuclideanCoordDeriv`: the iterated coordinate directional derivative along
  a list `β : List (Fin d)`.

## Main results

- `PaperLib.Analysis.norm_basisTuple`: every entry of `basisTuple β` has Euclidean norm `1`.
- `PaperLib.Analysis.iterEuclideanCoordDeriv_append`: `iterEuclideanCoordDeriv (α ++ β) f =
  iterEuclideanCoordDeriv α (iterEuclideanCoordDeriv β f)`.
- `PaperLib.Analysis.iterEuclideanCoordDeriv_eqOn_open`: `iterEuclideanCoordDeriv β` depends only
  on the restriction of `f` to an open set `U`.
- `PaperLib.Analysis.iterEuclideanCoordDeriv_eq_iteratedFDeriv_basisTuple`: for `f` of class `C^n`
  on an open set `U` and `β.length ≤ n`, `iterEuclideanCoordDeriv β f x = iteratedFDeriv ℝ β.length
  f x (basisTuple β)` for all `x ∈ U`.

## References

- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2010, doi:10.1007/978-0-387-70914-7.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Classics in Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2.
- S. Lang, *Real and Functional Analysis*, Graduate Texts in Mathematics 142, Springer, 1993,
  doi:10.1007/978-1-4612-0897-6.

## Tags

coordinate derivative, directional derivative, iterated Fréchet derivative, Euclidean space
-/

open Filter
open scoped Topology

public section

noncomputable section

namespace PaperLib.Analysis

section BasisTuple

variable {d : ℕ}

/-- Tuple of standard orthonormal basis vectors in `EuclideanSpace ℝ (Fin d)` associated with a
list `β : List (Fin d)` of coordinate indices. -/
@[expose] def basisTuple : (β : List (Fin d)) → Fin β.length → EuclideanSpace ℝ (Fin d)
  | [] => Fin.elim0
  | i :: β => Fin.cons (EuclideanSpace.single i (1 : ℝ)) (basisTuple β)

/-- Evaluating `basisTuple` on the empty list yields `Fin.elim0`. -/
@[simp] theorem basisTuple_nil :
    basisTuple ([] : List (Fin d)) = Fin.elim0 :=
  rfl

/-- Every entry of `basisTuple β` is a unit vector in `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_basisTuple (β : List (Fin d)) (j : Fin β.length) :
    ‖basisTuple β j‖ = 1 := by
  induction β with
  | nil => exact Fin.elim0 j
  | cons i γ ih =>
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [basisTuple]
    · simpa [basisTuple] using ih k

end BasisTuple

section IterEuclideanCoordDeriv

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th coordinate directional derivative of `f : EuclideanSpace ℝ (Fin d) → F` at `x`,
defined as the line derivative along the `i`-th standard basis vector
`EuclideanSpace.single i 1`. -/
@[expose] def euclideanCoordDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Unfolding `euclideanCoordDeriv i f x` into `lineDeriv` along `EuclideanSpace.single i 1`. -/
theorem euclideanCoordDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanCoordDeriv i f x = lineDeriv ℝ f x (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- Iterated coordinate directional derivative of `f : EuclideanSpace ℝ (Fin d) → F` along a list
of coordinate indices, applying the tail derivatives first and the head derivative last. -/
@[expose] def iterEuclideanCoordDeriv :
    List (Fin d) → (EuclideanSpace ℝ (Fin d) → F) → EuclideanSpace ℝ (Fin d) → F
  | [], f => f
  | i :: β, f => euclideanCoordDeriv i (iterEuclideanCoordDeriv β f)

/-- Iterating coordinate differentiation along the empty list leaves `f` unchanged. -/
@[simp] theorem iterEuclideanCoordDeriv_nil (f : EuclideanSpace ℝ (Fin d) → F) :
    iterEuclideanCoordDeriv ([] : List (Fin d)) f = f :=
  rfl

/-- Iterating coordinate differentiation along `i :: β` applies `euclideanCoordDeriv i` to
`iterEuclideanCoordDeriv β f`. -/
@[simp] theorem iterEuclideanCoordDeriv_cons (i : Fin d) (β : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → F) :
    iterEuclideanCoordDeriv (i :: β) f = euclideanCoordDeriv i (iterEuclideanCoordDeriv β f) :=
  rfl

/-- Iterated coordinate differentiation respects list concatenation. -/
theorem iterEuclideanCoordDeriv_append (α β : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → F) :
    iterEuclideanCoordDeriv (α ++ β) f =
      iterEuclideanCoordDeriv α (iterEuclideanCoordDeriv β f) := by
  induction α with
  | nil => rfl
  | cons i α' ih =>
    simp only [List.cons_append, iterEuclideanCoordDeriv_cons, ih]

private theorem lineDeriv_congr_of_eqOn_open {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin d) → F} (hfg : Set.EqOn f g U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (v : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ f x v = lineDeriv ℝ g x v := by
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by
    fun_prop
  have hmem : (fun t : ℝ ↦ x + t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have h0 : x + (0 : ℝ) • v ∈ U := by simpa using hx
    exact hcont.preimage_mem_nhds (hU.mem_nhds h0)
  have hev : (fun t : ℝ ↦ f (x + t • v)) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ g (x + t • v)) := by
    filter_upwards [hmem] with t ht
    exact hfg ht
  exact hev.deriv_eq

/-- On an open set `U`, `iterEuclideanCoordDeriv β f` depends only on the values of `f` on `U`. -/
theorem iterEuclideanCoordDeriv_eqOn_open {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin d) → F} (hfg : Set.EqOn f g U) (β : List (Fin d)) :
    Set.EqOn (iterEuclideanCoordDeriv β f) (iterEuclideanCoordDeriv β g) U := by
  induction β with
  | nil => exact hfg
  | cons i γ ih =>
    intro x hx
    exact lineDeriv_congr_of_eqOn_open hU ih hx (EuclideanSpace.single i (1 : ℝ))

/-- On an open set `U`, the iterated coordinate directional derivative of a `C^n` map along a
coordinate list `β` of length at most `n` coincides with evaluating `iteratedFDeriv ℝ β.length f`
at `basisTuple β`. -/
theorem iterEuclideanCoordDeriv_eq_iteratedFDeriv_basisTuple
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → F} {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f U) (β : List (Fin d)) (hβ : (β.length : WithTop ℕ∞) ≤ n) :
    ∀ x ∈ U, iterEuclideanCoordDeriv β f x = iteratedFDeriv ℝ β.length f x (basisTuple β) := by
  induction β with
  | nil =>
    intro x _
    simp [iteratedFDeriv_zero_apply]
  | cons i γ ih =>
    have hγ_le : (γ.length : WithTop ℕ∞) ≤ n := by
      have hlt : (γ.length : WithTop ℕ∞) ≤ ((i :: γ).length : WithTop ℕ∞) := by
        exact_mod_cast Nat.le_succ γ.length
      exact hlt.trans hβ
    have hEqOn : Set.EqOn (iterEuclideanCoordDeriv γ f)
        (fun y ↦ iteratedFDeriv ℝ γ.length f y (basisTuple γ)) U :=
      fun y hy ↦ ih hγ_le y hy
    intro x hx
    have hline :
        iterEuclideanCoordDeriv (i :: γ) f x =
          lineDeriv ℝ (fun y ↦ iteratedFDeriv ℝ γ.length f y (basisTuple γ)) x
            (EuclideanSpace.single i (1 : ℝ)) :=
      lineDeriv_congr_of_eqOn_open hU hEqOn hx (EuclideanSpace.single i (1 : ℝ))
    rw [hline]
    have hlt : (γ.length : WithTop ℕ∞) < n := by
      have hsucc : (γ.length : WithTop ℕ∞) < ((γ.length + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast Nat.lt_succ_self γ.length
      exact lt_of_lt_of_le hsucc (by simpa using hβ)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ γ.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv hlt
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin γ.length ↦ EuclideanSpace ℝ (Fin d)) F →L[ℝ]
        F :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.length ↦ EuclideanSpace ℝ (Fin d)) F
        (basisTuple γ)
    have hcomp : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ γ.length f y (basisTuple γ))
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ γ.length f) x)) x :=
      ev.hasFDerivAt.comp x hdiff.hasFDerivAt
    have hline_eval :
        lineDeriv ℝ (fun y ↦ iteratedFDeriv ℝ γ.length f y (basisTuple γ)) x
            (EuclideanSpace.single i (1 : ℝ)) =
          fderiv ℝ (iteratedFDeriv ℝ γ.length f) x (EuclideanSpace.single i (1 : ℝ))
            (basisTuple γ) := by
      simpa [ev] using hcomp.hasLineDerivAt (EuclideanSpace.single i (1 : ℝ)) |>.lineDeriv
    rw [hline_eval]
    change fderiv ℝ (iteratedFDeriv ℝ γ.length f) x (EuclideanSpace.single i (1 : ℝ))
        (basisTuple γ) =
      iteratedFDeriv ℝ (γ.length + 1) f x (basisTuple (i :: γ))
    rw [iteratedFDeriv_succ_apply_left]
    simp [basisTuple]

/-- Non-vacuity witness on `ℝ²`: for `f(x) = x 0 * x 1`, the mixed iterated coordinate derivative
along `[0, 1]` agrees with the second iterated Fréchet derivative at `basisTuple [0, 1]` and equals
`1`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 * y 1
    iterEuclideanCoordDeriv [0, 1] f x = iteratedFDeriv ℝ 2 f x (basisTuple [0, 1]) ∧
      iterEuclideanCoordDeriv [0, 1] f x = 1 := by
  intro f
  have hproj0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hproj1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hf : ContDiffOn ℝ 2 f Set.univ := (hproj0.mul hproj1).contDiffOn
  refine ⟨iterEuclideanCoordDeriv_eq_iteratedFDeriv_basisTuple isOpen_univ hf [0, 1]
    le_rfl x trivial, ?_⟩
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 2), euclideanCoordDeriv 1 f y = y 0 := by
    intro y
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
        (y 0) 0 := by
      have hfun : (fun t : ℝ ↦ f (y + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
          fun t : ℝ ↦ y 0 * (y 1 + t) := by
        ext t
        simp [f, EuclideanSpace.single]
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y 1)).const_mul (y 0)
    exact hderiv.deriv
  have h0 : euclideanCoordDeriv 0 (euclideanCoordDeriv 1 f) x = 1 := by
    have hEq : euclideanCoordDeriv 1 f = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := funext h1
    rw [hEq]
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) 1 0 := by
      have hfun : (fun t : ℝ ↦ (x + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
          fun t : ℝ ↦ x 0 + t := by
        ext t
        simp [EuclideanSpace.single]
      rw [hfun]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    exact hderiv.deriv
  simpa [iterEuclideanCoordDeriv_cons, iterEuclideanCoordDeriv_nil] using h0

end IterEuclideanCoordDeriv

end PaperLib.Analysis

end
end
