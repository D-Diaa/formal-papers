/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Lie.ArchimedeanWhittaker
public import PaperLib.RepresentationTheory.Lie.HarishChandraModule

import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Radial Actions, K-Finiteness, and (g_C, K)-Modules for Archimedean Whittaker Functions

General-`n` radial derivative formulas, `O(n)`-finiteness, `(𝔤_ℂ, K)`-module structures,
intertwining homomorphisms, and canonical nonzero Whittaker test vectors on `GL (Fin n) ℝ`,
building on `PaperLib.RepresentationTheory.Lie.ArchimedeanWhittaker` and
`PaperLib.RepresentationTheory.Lie.HarishChandraModule`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.GL.posDiagOfRatios`, `Matrix.GL.posDiagScaleAt`: positive diagonal ratio coordinates
  and single-coordinate radial scaling curves in `GL (Fin n) ℝ`.
* `Matrix.GL.smoothOrthRep`, `Matrix.GL.smoothKFiniteSubmodule`: the right-translation
  `O(n)`-representation on `SmoothFun n` and its `K`-finite submodule.
* `Matrix.GL.whittakerKFiniteSubmodule`, `Matrix.GL.whittakerKFiniteUEAAction`,
  `Matrix.GL.whittakerKFiniteOrthRep`, `Matrix.GL.GkModuleHom`: the `(𝔤_ℂ, K)`-Whittaker module
  and `(𝔤_ℂ, K)`-module homomorphisms.
* `Matrix.GL.ArchimedeanWhittakerSpace`, `Matrix.GL.WhittakerIntertwining`,
  `Matrix.GL.whittakerScaleIntertwining`, `Matrix.GL.whittakerIwasawaTestFun`: smooth
  moderate-growth `K`-finite Whittaker spaces, moderate-growth intertwiners, and canonical nonzero
  Iwasawa test vectors.

## Main results

* `Matrix.GL.rightLieDeriv_single_diag`, `Matrix.GL.rightLieDeriv_single_lt`,
  `Matrix.GL.rightLieDeriv_single_superdiag`, `Matrix.GL.rightLieDeriv_single_above_superdiag`,
  `Matrix.GL.rightLieDeriv_eq_zero_of_right_orthogonal_invariant`: general-`n` Euler radial
  derivative formula, superdiagonal eigenvalue formula, strict upper-triangular vanishing, and
  skew-symmetric annihilation for `O(n)`-invariant functions.
* `Matrix.GL.rightTranslate_orth_mem_smoothKFiniteSubmodule`,
  `Matrix.GL.complexLieOp_mem_smoothKFiniteSubmodule`,
  `Matrix.GL.rightUEAAction_mem_smoothKFiniteSubmodule`: `(𝔤_ℂ, K)`-stability of
  `smoothKFiniteSubmodule`.
* `Matrix.GL.whittakerScaleEquiv_mem_archimedeanWhittakerSpace`,
  `Matrix.GL.contMDiff_unipotentChar_iwasawaN`, `Matrix.GL.whittakerIwasawaTestFun_ne_zero`,
  `Matrix.GL.whittakerIwasawaTestFun_mem_archimedeanWhittakerSpace`,
  `Matrix.GL.whittakerIwasawaTestFun_mem_whittakerKFiniteSubmodule`: character-shift preservation
  and non-triviality of `ArchimedeanWhittakerSpace` for arbitrary `n : ℕ`.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, doi:10.1017/cbo9780511609572.
* H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*, Bull. Soc. Math.
  France **95** (1967), 243–309, doi:10.24033/bsmf.1654.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, ISBN 9780817642594.

## Tags

Whittaker function, Harish-Chandra module, Iwasawa coordinates, general linear group, K-finiteness
-/

public section

noncomputable section

open Matrix PaperLib.Matrix Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Matrix.GL

variable {n : ℕ}

section

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. General `n` Radial Positive Diagonal Coordinates and Lie Derivatives -/

/-- Positive diagonal matrix `a(y) ∈ A` with `r`-th entry `∏ m ∈ Finset.Ici r, y m`. -/
def posDiagOfRatios (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) :
    TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
  ⟨TauCeti.diagGL fun r ↦ Units.mk0 (∏ m ∈ Finset.Ici r, y m)
      (Finset.prod_pos fun m _ ↦ hy m).ne',
    TauCeti.diagGL_mem_posDiagonalSubgroup_iff.mpr fun _ ↦ Finset.prod_pos fun m _ ↦ hy m⟩

/-- Definitional unfolding of `Matrix.GL.posDiagOfRatios`. -/
theorem posDiagOfRatios_def (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) :
    (posDiagOfRatios y hy : GL (Fin n) ℝ) =
      TauCeti.diagGL fun r ↦ Units.mk0 (∏ m ∈ Finset.Ici r, y m)
        (Finset.prod_pos fun m _ ↦ hy m).ne' := by rw [posDiagOfRatios]

/-- Matrix coercion of `posDiagOfRatios y hy` as a diagonal matrix. -/
@[simp] theorem coe_posDiagOfRatios (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) :
    ((posDiagOfRatios y hy : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun r ↦ ∏ m ∈ Finset.Ici r, y m := by
  rw [posDiagOfRatios_def, TauCeti.diagGL_coe]; rfl

/-- Matrix coercion of the inverse `(posDiagOfRatios y hy : GL (Fin n) ℝ)⁻¹`. -/
theorem coe_posDiagOfRatios_inv (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) :
    (((posDiagOfRatios y hy : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun r ↦ (∏ m ∈ Finset.Ici r, y m)⁻¹ := by
  rw [posDiagOfRatios_def, ← map_inv, TauCeti.diagGL_coe]; rfl

/-- Positive diagonal curve `u ↦ a(update y i u)` in `GL (Fin n) ℝ` for `0 < u`. -/
def posDiagScaleAt (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (i : Fin n) (u : ℝ) : GL (Fin n) ℝ :=
  if hu : 0 < u then
    (posDiagOfRatios (Function.update y i u) (fun r ↦ by
      rw [Function.update_apply]; split_ifs <;> [exact hu; exact hy r]) : GL (Fin n) ℝ)
  else (posDiagOfRatios y hy : GL (Fin n) ℝ)

/-- Definitional unfolding of `Matrix.GL.posDiagScaleAt`. -/
theorem posDiagScaleAt_def (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (i : Fin n) (u : ℝ) :
    posDiagScaleAt y hy i u = if hu : 0 < u then
      (posDiagOfRatios (Function.update y i u) (fun r ↦ by
        rw [Function.update_apply]; split_ifs <;> [exact hu; exact hy r]) : GL (Fin n) ℝ)
    else (posDiagOfRatios y hy : GL (Fin n) ℝ) := by rw [posDiagScaleAt]

/-- At `u = y i`, `posDiagScaleAt y hy i (y i)` equals `posDiagOfRatios y hy`. -/
@[simp] theorem posDiagScaleAt_self (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (i : Fin n) :
    posDiagScaleAt y hy i (y i) = (posDiagOfRatios y hy : GL (Fin n) ℝ) := by
  apply Units.ext; simp [posDiagScaleAt_def, hy i, Function.update_eq_self]

/-- Matrix coercion of `posDiagScaleAt y hy i u` on the positive branch `0 < u`. -/
theorem coe_posDiagScaleAt_pos (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (i : Fin n) {u : ℝ}
    (hu : 0 < u) :
    (posDiagScaleAt y hy i u : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun r ↦ ∏ m ∈ Finset.Ici r, Function.update y i u m := by
  simp [posDiagScaleAt_def, hu]

private lemma hasDerivAt_smoothFun_curve (f : SmoothFun n) (g : GL (Fin n) ℝ)
    (γ : ℝ → GL (Fin n) ℝ) (t₀ : ℝ) (hγ : γ t₀ = g) (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : HasDerivAt (fun t ↦ (γ t : Matrix (Fin n) (Fin n) ℝ)) V t₀) :
    HasDerivAt (fun t ↦ f (γ t))
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) g f)
        (g : Matrix (Fin n) (Fin n) ℝ) V) t₀ := by
  have hmd := f.contMDiff.mdifferentiableAt (by simp) (x := g)
  rw [mdifferentiableAt_iff] at hmd
  have hdf : DifferentiableAt ℝ
      (writtenInExtChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) g f)
      (g : Matrix (Fin n) (Fin n) ℝ) := by
    have := hmd.2.differentiableAt (by simp)
    simpa [extChartAt_coe, Units.chartAt_apply] using this
  rw [← hγ] at hdf; have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t₀ hV; rw [hγ] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def, writtenInExtChartAt]
  simp only [extChartAt_coe, modelWithCornersSelf_coe, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply]
  exact congrArg f ((chartAt (Matrix (Fin n) (Fin n) ℝ) g).left_inv
    ((Units.chartAt_source (R := Matrix (Fin n) (Fin n) ℝ) (a := g)).symm ▸
      Set.mem_univ (γ t))).symm

private def posDiagScaleDerivMat (y : Fin n → ℝ) (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun r ↦ if r ≤ j then (∏ m ∈ Finset.Ici r, y m) / y j else 0

private lemma hasDerivAt_posDiagScaleAt (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (j : Fin n) :
    HasDerivAt (fun u ↦ (posDiagScaleAt y hy j u : Matrix (Fin n) (Fin n) ℝ))
      (posDiagScaleDerivMat y j) (y j) := by
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun r ↦ if r ≤ j then 0 else ∏ m ∈ Finset.Ici r, y m
  have hd := ((hasDerivAt_id (y j)).smul_const (posDiagScaleDerivMat y j)).const_add A
  rw [one_smul] at hd
  refine hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds (hy j)) fun u hu ↦ ?_)
  dsimp only [id_eq]; rw [coe_posDiagScaleAt_pos y hy j hu]
  ext r s; by_cases hrs : r = s
  · subst hrs; simp only [A, posDiagScaleDerivMat, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs with hrj
    · rw [zero_add]
      have h1 := Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.Ici r) j
        (fun m ↦ Function.update y j u m) (fun h ↦ absurd (Finset.mem_Ici.mpr hrj) h)
      have h2 := Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.Ici r) j y
        (fun h ↦ absurd (Finset.mem_Ici.mpr hrj) h)
      have hsub : ∏ m ∈ Finset.Ici r \ {j}, Function.update y j u m =
          ∏ m ∈ Finset.Ici r \ {j}, y m :=
        Finset.prod_congr rfl fun m hm ↦
          Function.update_of_ne (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hm).2) _ _
      rw [h1, Function.update_self, hsub, h2]; field_simp [(hy j).ne']
    · rw [mul_zero, add_zero]; exact Finset.prod_congr rfl fun m hm ↦
        Function.update_of_ne (fun h ↦ hrj ((Finset.mem_Ici.mp hm).trans_eq h)) _ _
  · simp [A, posDiagScaleDerivMat, Matrix.diagonal_apply_ne _ hrs]

/-- General-`n` Euler radial derivative formula for `E_{i,i}` on `posDiagOfRatios y hy`. -/
theorem rightLieDeriv_single_diag (f : SmoothFun n) (y : Fin n → ℝ) (hy : ∀ r, 0 < y r)
    (i : Fin n) :
    rightLieDeriv (Matrix.single i i 1) f (posDiagOfRatios y hy : GL (Fin n) ℝ) =
      (y i : ℂ) * deriv (fun u ↦ f (posDiagScaleAt y hy i u)) (y i) -
        if hi : 0 < i.1 then
          (y ⟨i.1 - 1, by omega⟩ : ℂ) *
            deriv (fun u ↦ f (posDiagScaleAt y hy ⟨i.1 - 1, by omega⟩ u))
              (y ⟨i.1 - 1, by omega⟩)
        else 0 := by
  -- Step 1: Differentiate along each radial coordinate curve `u ↦ posDiagScaleAt y hy j u`.
  let a : GL (Fin n) ℝ := (posDiagOfRatios y hy : GL (Fin n) ℝ)
  let d : Fin n → ℝ := fun r ↦ ∏ m ∈ Finset.Ici r, y m
  let L := fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) a f)
    (a : Matrix (Fin n) (Fin n) ℝ)
  have hcur (j : Fin n) : deriv (fun u ↦ f (posDiagScaleAt y hy j u)) (y j) =
      L (posDiagScaleDerivMat y j) :=
    (hasDerivAt_smoothFun_curve f a (posDiagScaleAt y hy j) (y j)
      (posDiagScaleAt_self y hy j) (posDiagScaleDerivMat y j)
      (hasDerivAt_posDiagScaleAt y hy j)).deriv
  -- Step 2: Compute the directional derivative along `t ↦ a * expGL (t • E_{i,i})`.
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun r ↦ if r = i then 0 else d r
  have hexp (t : ℝ) :
      (((a * PaperLib.Matrix.expGL (t • Matrix.single i i (1 : ℝ)) : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) = A + Real.exp t • (d i • Matrix.single i i (1 : ℝ)) := by
    rw [Units.val_mul, PaperLib.Matrix.coe_expGL, ← Matrix.diagonal_single,
      show t • Matrix.diagonal (Pi.single i (1 : ℝ)) =
        Matrix.diagonal (t • Pi.single i (1 : ℝ)) by ext; simp,
      Matrix.exp_diagonal, coe_posDiagOfRatios, Matrix.diagonal_mul_diagonal]
    ext r s; by_cases hrs : r = s
    · subst hrs; by_cases hri : r = i
      · subst hri; simp [A, Real.exp_eq_exp_ℝ, d, mul_comm]
      · simp [A, hri, NormedSpace.exp_zero, d]
    · simp [A, hrs]
  have hcurve0 : HasDerivAt (fun t : ℝ ↦
      ((a * PaperLib.Matrix.expGL (t • Matrix.single i i (1 : ℝ)) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)) (d i • Matrix.single i i (1 : ℝ)) 0 := by
    simp_rw [hexp]; simpa only [Real.exp_zero, one_smul] using
      ((Real.hasDerivAt_exp 0).smul_const (d i • Matrix.single i i (1 : ℝ))).const_add A
  have hL0 : rightLieDeriv (Matrix.single i i 1) f a = L (d i • Matrix.single i i (1 : ℝ)) := by
    rw [rightLieDeriv_def]
    exact (hasDerivAt_smoothFun_curve f a
      (fun t ↦ a * PaperLib.Matrix.expGL (t • Matrix.single i i (1 : ℝ))) 0
      (by simp) (d i • Matrix.single i i (1 : ℝ)) hcurve0).deriv
  -- Step 3: Express `d i • E_{i,i}` in terms of `posDiagScaleDerivMat` and apply `ℂ`-linearity.
  have hmat : d i • Matrix.single i i (1 : ℝ) = y i • posDiagScaleDerivMat y i -
      if hi : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ • posDiagScaleDerivMat y ⟨i.1 - 1, by omega⟩
      else 0 := by
    ext r s; by_cases hrs : r = s
    · subst hrs; split_ifs with hi
      · simp only [posDiagScaleDerivMat, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.single_apply, smul_eq_mul, and_self]
        by_cases hr1 : r ≤ ⟨i.1 - 1, by omega⟩ <;> by_cases hr2 : r ≤ i
        · have hne : r ≠ i := fun h ↦ by subst h; simp only [Fin.le_def] at hr1; omega
          simp [hr2, hr1, hne.symm, mul_div_cancel₀ _ (hy i).ne',
            mul_div_cancel₀ _ (hy ⟨i.1 - 1, by omega⟩).ne']
        · exfalso; exact hr2 (le_trans hr1 (Fin.le_def.mpr (Nat.sub_le _ _)))
        · have heq : i = r := Fin.ext (by simp only [Fin.le_def] at hr1 hr2; omega)
          subst heq; simp only [ite_true, le_refl, hr1, ite_false, mul_zero, sub_zero, d]
          rw [mul_div_cancel₀ _ (hy i).ne', mul_one]
        · have hne : ¬ (i = r) := fun h ↦ hr2 h.symm.le
          simp [hr2, hr1, hne]
      · simp only [posDiagScaleDerivMat, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.single_apply, smul_eq_mul, and_self, Matrix.zero_apply,
          sub_zero]
        by_cases hri : i = r
        · subst hri; simp only [ite_true, le_refl, d]; rw [mul_div_cancel₀ _ (hy i).ne', mul_one]
        · have hle : ¬ r ≤ i := by simp only [Fin.le_def]; omega
          simp [hri, hle]
    · have hsing : Matrix.single i i (1 : ℝ) r s = 0 := by
        simp only [Matrix.single_apply]; split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hrs
        · rfl
      split_ifs <;> simp [hsing, posDiagScaleDerivMat, hrs]
  rw [hL0, hmat, map_sub]
  split_ifs with hi
  · rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul, hcur i, hcur ⟨i.1 - 1, by omega⟩]
  · rw [map_smul, map_zero, Complex.real_smul, hcur i]

private lemma expGL_smul_single_ne {i j : Fin n} (hij : i ≠ j) (s : ℝ) :
    (PaperLib.Matrix.expGL (s • Matrix.single i j (1 : ℝ)) : Matrix (Fin n) (Fin n) ℝ) =
      1 + s • Matrix.single i j (1 : ℝ) := by
  rw [PaperLib.Matrix.coe_expGL, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  have hsq : (s • Matrix.single i j (1 : ℝ)) ^ 2 = 0 := by
    rw [sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      Matrix.single_mul_single_of_ne 1 i j i hij.symm 1, smul_zero, smul_zero]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_add, hsq, mul_zero, smul_zero]

private lemma whittaker_conj_expGL_single {i j : Fin n} (hij : i < j)
    (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (t : ℝ) :
    ∃ x : TauCeti.upperUnitriangularGroup (Fin n) ℝ,
      (x : GL (Fin n) ℝ) * (posDiagOfRatios y hy : GL (Fin n) ℝ) =
        (posDiagOfRatios y hy : GL (Fin n) ℝ) *
          PaperLib.Matrix.expGL (t • Matrix.single i j (1 : ℝ)) ∧
      ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        1 + (t * (∏ m ∈ Finset.Ici i, y m) / (∏ m ∈ Finset.Ici j, y m)) •
          Matrix.single i j (1 : ℝ) := by
  let d : Fin n → ℝ := fun r ↦ ∏ m ∈ Finset.Ici r, y m
  have hd_pos : ∀ r, 0 < d r := fun r ↦ Finset.prod_pos fun m _ ↦ hy m
  let g : GL (Fin n) ℝ := (posDiagOfRatios y hy : GL (Fin n) ℝ) *
    PaperLib.Matrix.expGL (t • Matrix.single i j (1 : ℝ)) *
    (posDiagOfRatios y hy : GL (Fin n) ℝ)⁻¹
  have hgmat : (g : Matrix (Fin n) (Fin n) ℝ) =
      1 + (t * d i / d j) • Matrix.single i j (1 : ℝ) := by
    rw [Units.val_mul, Units.val_mul, coe_posDiagOfRatios, coe_posDiagOfRatios_inv,
      expGL_smul_single_ne hij.ne]
    ext r s; simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hrs : r = s <;> by_cases hij' : i = r ∧ j = s
    · exfalso; exact hij.ne (hij'.1.trans (hrs.trans hij'.2.symm))
    · subst hrs; simp only [Matrix.diagonal_apply_eq, hij', ↓reduceIte, mul_zero, add_zero,
        Matrix.one_apply_eq]; exact mul_inv_cancel₀ (hd_pos r).ne'
    · rcases hij' with ⟨rfl, rfl⟩; simp [hrs, div_eq_mul_inv]; ring
    · simp [hrs, hij']
  have hx : g ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def, hgmat]
    refine ⟨fun r s hrs ↦ ?_, fun r ↦ ?_⟩
    · have hne : ¬ (i = r ∧ j = s) := fun ⟨h1, h2⟩ ↦ hrs.not_gt (h1 ▸ h2 ▸ hij)
      simp [Matrix.one_apply_ne (show r ≠ s from hrs.ne'), hne]
    · have hne : ¬ (i = r ∧ j = r) := fun ⟨h1, h2⟩ ↦ hij.ne (h1.trans h2.symm)
      simp [hne]
  exact ⟨⟨g, hx⟩, by simp only [g, mul_assoc, inv_mul_cancel, mul_one], hgmat⟩

private lemma sum_unipotentChar_single (c : Fin (n - 1) → ℝ) {i j : Fin n} (hij : i < j)
    (s : ℝ) :
    ∑ m : Fin (n - 1), (c m : ℂ) *
        (((1 + s • Matrix.single i j (1 : ℝ)) (superDiagRow m) (superDiagCol m) : ℝ) : ℂ) =
      if h : j.1 = i.1 + 1 then (c ⟨i.1, by omega⟩ : ℂ) * (s : ℂ) else 0 := by
  split_ifs with h
  · let k : Fin (n - 1) := ⟨i.1, by omega⟩
    have hterm (m : Fin (n - 1)) :
        (c m : ℂ) * (((1 + s • Matrix.single i j (1 : ℝ))
          (superDiagRow m) (superDiagCol m) : ℝ) : ℂ) =
        if m = k then (c k : ℂ) * (s : ℂ) else 0 := by
      by_cases hmk : m = k
      · subst hmk
        have hi' : i = superDiagRow k := Fin.ext (by simp [k])
        have hj' : j = superDiagCol k := Fin.ext (by simp [k, h])
        simp [← hi', ← hj', Matrix.one_apply_ne hij.ne]
      · have hne : ¬ (i = superDiagRow m ∧ j = superDiagCol m) := fun ⟨h1, _⟩ ↦
          hmk (Fin.ext (by simpa [superDiagRow_val] using (congrArg Fin.val h1).symm))
        simp [hmk, Matrix.one_apply_ne (superDiagRow_lt_superDiagCol m).ne, hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · exact Finset.sum_eq_zero fun m _ ↦ by
      have hne : ¬ (i = superDiagRow m ∧ j = superDiagCol m) := fun ⟨h1, h2⟩ ↦ by
        have := congrArg Fin.val h1; have := congrArg Fin.val h2
        simp only [superDiagRow_val, superDiagCol_val] at *; omega
      simp [Matrix.one_apply_ne (superDiagRow_lt_superDiagCol m).ne, hne]

/-- Unified radial `E_{i,j}` action formula (`i < j`) on `(N, ψ_c)`-Whittaker functions. -/
theorem rightLieDeriv_single_lt (c : Fin (n - 1) → ℝ)
    {f : GL (Fin n) ℝ → ℂ} (hf : IsWhittakerEquivariant (unipotentCharHom c) f)
    (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) {i j : Fin n} (hij : i < j) :
    rightLieDeriv (Matrix.single i j 1) f (posDiagOfRatios y hy : GL (Fin n) ℝ) =
      if h : j.1 = i.1 + 1 then
        2 * Real.pi * Complex.I * (c ⟨i.1, by omega⟩ : ℂ) * (y i : ℂ) *
          f (posDiagOfRatios y hy : GL (Fin n) ℝ)
      else 0 := by
  let a : GL (Fin n) ℝ := (posDiagOfRatios y hy : GL (Fin n) ℝ)
  split_ifs with h
  · -- Step 1: On a superdiagonal `j = i + 1`, conjugation extracts a linear exponential in `t`.
    let k : Fin (n - 1) := ⟨i.1, by omega⟩
    have hratio : (∏ r ∈ Finset.Ici i, y r) / (∏ r ∈ Finset.Ici j, y r) = y i := by
      have hIci : Finset.Ici i \ {i} = Finset.Ici j := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_Ici, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]; omega
      have hp := Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.Ici i) i y
        (fun h' ↦ absurd (Finset.mem_Ici.mpr le_rfl) h')
      rw [hIci] at hp; rw [hp]
      exact mul_div_cancel_right₀ _ (Finset.prod_pos fun m _ ↦ hy m).ne'
    have hfun : (fun t : ℝ ↦ f (a * PaperLib.Matrix.expGL (t • Matrix.single i j (1 : ℝ)))) =
        fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (c k : ℂ) * (y i : ℂ)) * t) *
          f a := by
      funext t; obtain ⟨x, hxmul, hxmat⟩ := whittaker_conj_expGL_single hij y hy t
      rw [← hxmul, (isWhittakerEquivariant_def _ _).mp hf x a, coe_unipotentCharHom,
        unipotentChar_def, hxmat, sum_unipotentChar_single c hij]
      simp only [h, ↓reduceDIte, mul_div_assoc, hratio]
      push_cast; congr 2; ring
    rw [rightLieDeriv_def, hfun]
    have hd := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
      (2 * Real.pi * Complex.I * (c k : ℂ) * (y i : ℂ))).cexp).mul_const (f a)
    exact (by simpa [Complex.exp_zero] using hd :
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (c k : ℂ) * (y i : ℂ)) * t)
        * f a) ((2 * Real.pi * Complex.I * (c k : ℂ) * (y i : ℂ)) * f a) 0).deriv
  · -- Step 2: Above the superdiagonal (`j ≠ i + 1`), `ψ_c` annihilates the conjugated factor.
    have hfun : (fun t : ℝ ↦ f (a * PaperLib.Matrix.expGL (t • Matrix.single i j (1 : ℝ)))) =
        fun _ ↦ f a := by
      funext t; obtain ⟨x, hxmul, hxmat⟩ := whittaker_conj_expGL_single hij y hy t
      rw [← hxmul, (isWhittakerEquivariant_def _ _).mp hf x a, coe_unipotentCharHom,
        unipotentChar_def, hxmat, sum_unipotentChar_single c hij]
      simp [h]
    rw [rightLieDeriv_def, hfun, deriv_const]

/-- General-`n` radial action of `E_{k, k+1}` on `(N, ψ_c)`-Whittaker functions along
`posDiagOfRatios y hy`. -/
theorem rightLieDeriv_single_superdiag (c : Fin (n - 1) → ℝ)
    {f : GL (Fin n) ℝ → ℂ} (hf : IsWhittakerEquivariant (unipotentCharHom c) f)
    (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) (k : Fin (n - 1)) :
    rightLieDeriv (Matrix.single (superDiagRow k) (superDiagCol k) 1) f
        (posDiagOfRatios y hy : GL (Fin n) ℝ) =
      2 * Real.pi * Complex.I * (c k : ℂ) * (y (superDiagRow k) : ℂ) *
        f (posDiagOfRatios y hy : GL (Fin n) ℝ) := by
  have hk := rightLieDeriv_single_lt c hf y hy (superDiagRow_lt_superDiagCol k)
  simpa [show (superDiagCol k : ℕ) = (superDiagRow k : ℕ) + 1 by simp] using hk

/-- General-`n` vanishing of `rightLieDeriv (Matrix.single i j 1)` on `(N, ψ_c)`-Whittaker
functions when `i.1 + 1 < j.1`. -/
theorem rightLieDeriv_single_above_superdiag (c : Fin (n - 1) → ℝ)
    {f : GL (Fin n) ℝ → ℂ} (hf : IsWhittakerEquivariant (unipotentCharHom c) f)
    (y : Fin n → ℝ) (hy : ∀ r, 0 < y r) {i j : Fin n} (hij : i.1 + 1 < j.1) :
    rightLieDeriv (Matrix.single i j 1) f (posDiagOfRatios y hy : GL (Fin n) ℝ) = 0 := by
  have hk := rightLieDeriv_single_lt (i := i) (j := j) c hf y hy (Fin.lt_def.mpr (by omega))
  simpa [show j.1 ≠ i.1 + 1 by omega] using hk

/-- Any right `O(n)`-invariant function is annihilated by `rightLieDeriv X` for skew-symmetric
`X` (`Xᵀ + X = 0`). -/
theorem rightLieDeriv_eq_zero_of_right_orthogonal_invariant {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ + X = 0) {f : GL (Fin n) ℝ → ℂ}
    (hf : ∀ (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) (g : GL (Fin n) ℝ),
      f (g * (k : GL (Fin n) ℝ)) = f g) (g : GL (Fin n) ℝ) :
    rightLieDeriv X f g = 0 := by
  have hmem := PaperLib.Matrix.mem_matrixLieSubmodule_iff.mp
    (PaperLib.Matrix.mem_matrixLieSubmodule_orthogonal_iff.mpr hX)
  rw [rightLieDeriv_def,
    show (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) = fun _ ↦ f g from
      funext fun t ↦ hf ⟨PaperLib.Matrix.expGL (t • X), hmem t⟩ g, deriv_const]

/-! ### 2. `K`-Finiteness and `(𝔤_ℂ, K)`-Whittaker Modules -/

private lemma finite_of_le {M : Type*} [AddCommGroup M] [Module ℂ M] {S T : Submodule ℂ M}
    [Module.Finite ℂ T] (h : S ≤ T) : Module.Finite ℂ S :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Right-translation representation of `PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)` on
`SmoothFun n`. -/
def smoothOrthRep (n : ℕ) :
    Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) (SmoothFun n) :=
  (rightTranslateRep n).comp (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)).subtype

/-- Definitional unfolding of `Matrix.GL.smoothOrthRep`. -/
theorem smoothOrthRep_def (n : ℕ) : smoothOrthRep n =
    (rightTranslateRep n).comp (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)).subtype := by
  rw [smoothOrthRep]

/-- Evaluation of `smoothOrthRep n k f` as right translation by `k : GL (Fin n) ℝ`. -/
@[simp] theorem smoothOrthRep_apply (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n))
    (f : SmoothFun n) : smoothOrthRep n k f = rightTranslate (k : GL (Fin n) ℝ) f := by
  rw [smoothOrthRep_def, MonoidHom.comp_apply, Subgroup.coe_subtype, rightTranslateRep_apply]

/-- The `ℂ`-submodule of smooth `K`-finite functions on `GL (Fin n) ℝ`, defined via
`Representation.kFiniteSubmodule`. -/
def smoothKFiniteSubmodule (n : ℕ) : Submodule ℂ (SmoothFun n) :=
  (smoothOrthRep n).kFiniteSubmodule

/-- Definitional unfolding of `Matrix.GL.smoothKFiniteSubmodule`. -/
theorem smoothKFiniteSubmodule_def (n : ℕ) :
    smoothKFiniteSubmodule n = (smoothOrthRep n).kFiniteSubmodule := by rw [smoothKFiniteSubmodule]

/-- Membership in `smoothKFiniteSubmodule n` means the `O(n)`-orbit span of `f` is
finite-dimensional over `ℂ`. -/
@[simp] theorem mem_smoothKFiniteSubmodule_iff {f : SmoothFun n} :
    f ∈ smoothKFiniteSubmodule n ↔
      FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
          smoothOrthRep n k f)) := by
  rw [smoothKFiniteSubmodule_def, Representation.mem_kFiniteSubmodule]

/-- `smoothKFiniteSubmodule n` is invariant under right translation by `K = O(n)`. -/
theorem rightTranslate_orth_mem_smoothKFiniteSubmodule
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) {f : SmoothFun n}
    (hf : f ∈ smoothKFiniteSubmodule n) :
    rightTranslate (k : GL (Fin n) ℝ) f ∈ smoothKFiniteSubmodule n := by
  rw [smoothKFiniteSubmodule_def] at hf ⊢
  simpa only [smoothOrthRep_apply] using
    (smoothOrthRep n).apply_mem_kFiniteSubmodule_of_mem hf k

/-- `smoothKFiniteSubmodule n` is stable under the complexified Lie operator `complexLieOp`. -/
theorem complexLieOp_mem_smoothKFiniteSubmodule (Z : Matrix (Fin n) (Fin n) ℂ) {f : SmoothFun n}
    (hf : f ∈ smoothKFiniteSubmodule n) : complexLieOp n Z f ∈ smoothKFiniteSubmodule n := by
  rw [mem_smoothKFiniteSubmodule_iff] at hf ⊢
  let W := Submodule.span ℂ
    (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦ smoothOrthRep n k f)
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] W →ₗ[ℂ] SmoothFun n :=
    { toFun := fun M ↦ ⟨⟨fun w ↦ complexLieOp n M w.1, fun _ _ ↦ map_add _ _ _⟩,
        fun c _ ↦ map_smul _ c _⟩
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply] }
  let Ψ := TensorProduct.lift Φ
  refine finite_of_le (show Submodule.span ℂ
      (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
        smoothOrthRep n k (complexLieOp n Z f)) ≤
      LinearMap.range Ψ by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    rw [smoothOrthRep_apply, rightTranslate_complexLieOp]
    refine ⟨(((k : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom * Z *
      ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom) ⊗ₜ[ℂ]
      ⟨rightTranslate (k : GL (Fin n) ℝ) f,
        by dsimp only [W]; exact Submodule.subset_span ⟨k, smoothOrthRep_apply k f⟩⟩, ?_⟩
    simp [Ψ, Φ])

/-- `smoothKFiniteSubmodule n` is stable under the universal enveloping algebra action
`rightUEAAction`. -/
theorem rightUEAAction_mem_smoothKFiniteSubmodule
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) {f : SmoothFun n}
    (hf : f ∈ smoothKFiniteSubmodule n) :
    rightUEAAction n u f ∈ smoothKFiniteSubmodule n := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | ι Z => rw [rightUEAAction_ι]; exact complexLieOp_mem_smoothKFiniteSubmodule Z hf
  | algebraMap c => simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ c hf
  | add a b ha hb =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ (ha hf) (hb hf)
  | mul a b ha hb => simpa only [map_mul, mul_apply_eq_comp] using ha (hb hf)

/-- The `(𝔤_ℂ, K)`-submodule of smooth `K`-finite left `(N, ψ)`-Whittaker functions. -/
def whittakerKFiniteSubmodule (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) : Submodule ℂ (SmoothFun n) :=
  whittakerSmoothSubmodule n ψ ⊓ (smoothOrthRep n).kFiniteSubmodule

/-- Definitional unfolding of `Matrix.GL.whittakerKFiniteSubmodule`. -/
theorem whittakerKFiniteSubmodule_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    whittakerKFiniteSubmodule n ψ =
      whittakerSmoothSubmodule n ψ ⊓ (smoothOrthRep n).kFiniteSubmodule := by
  rw [whittakerKFiniteSubmodule]

/-- Membership characterization in `whittakerKFiniteSubmodule n ψ`. -/
@[simp] theorem mem_whittakerKFiniteSubmodule_iff
    {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ} {f : SmoothFun n} :
    f ∈ whittakerKFiniteSubmodule n ψ ↔
      IsWhittakerEquivariant ψ f ∧
        FiniteDimensional ℂ
          (Submodule.span ℂ (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
            smoothOrthRep n k f)) := by
  rw [whittakerKFiniteSubmodule_def, Submodule.mem_inf, mem_whittakerSmoothSubmodule_iff,
    Representation.mem_kFiniteSubmodule]

/-- The `U(𝔤_ℂ)`-algebra action on `whittakerKFiniteSubmodule n ψ`. -/
def whittakerKFiniteUEAAction (n : ℕ) (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ]
      Module.End ℂ (whittakerKFiniteSubmodule n ψ) where
  toFun u :=
    { toFun := fun f ↦ ⟨rightUEAAction n u f.1, Submodule.mem_inf.mpr
        ⟨rightUEAAction_mem_whittakerSmoothSubmodule u (Submodule.mem_inf.mp f.2).1,
        rightUEAAction_mem_smoothKFiniteSubmodule u (Submodule.mem_inf.mp f.2).2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_apply_eq_comp]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  commutes' _ := by ext; simp [Module.algebraMap_end_apply]

/-- Definitional unfolding of `Matrix.GL.whittakerKFiniteUEAAction`. -/
theorem whittakerKFiniteUEAAction_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : whittakerKFiniteSubmodule n ψ) :
    (whittakerKFiniteUEAAction n ψ u f : SmoothFun n) = rightUEAAction n u f.1 := by
  rw [whittakerKFiniteUEAAction]; rfl

/-- Pointwise evaluation of `whittakerKFiniteUEAAction n ψ u f`. -/
@[simp] theorem whittakerKFiniteUEAAction_apply
    {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : whittakerKFiniteSubmodule n ψ) (g : GL (Fin n) ℝ) :
    ((whittakerKFiniteUEAAction n ψ u f : whittakerKFiniteSubmodule n ψ) : SmoothFun n) g =
      rightUEAAction n u f.1 g := by rw [whittakerKFiniteUEAAction_def]

/-- The `K = O(n)`-representation on `whittakerKFiniteSubmodule n ψ`. -/
def whittakerKFiniteOrthRep (n : ℕ) (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n))
      (whittakerKFiniteSubmodule n ψ) where
  toFun k :=
    { toFun := fun f ↦ ⟨rightTranslate (k : GL (Fin n) ℝ) f.1, Submodule.mem_inf.mpr
        ⟨rightTranslate_mem_whittakerSmoothSubmodule (Submodule.mem_inf.mp f.2).1 _,
        rightTranslate_orth_mem_smoothKFiniteSubmodule k (Submodule.mem_inf.mp f.2).2⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

/-- Definitional unfolding of `Matrix.GL.whittakerKFiniteOrthRep`. -/
theorem whittakerKFiniteOrthRep_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ)
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) (f : whittakerKFiniteSubmodule n ψ) :
    (whittakerKFiniteOrthRep n ψ k f : SmoothFun n) =
      rightTranslate (k : GL (Fin n) ℝ) f.1 := by rw [whittakerKFiniteOrthRep]; rfl

/-- Pointwise evaluation of `whittakerKFiniteOrthRep n ψ k f`. -/
@[simp] theorem whittakerKFiniteOrthRep_apply
    {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) (f : whittakerKFiniteSubmodule n ψ)
    (g : GL (Fin n) ℝ) :
    ((whittakerKFiniteOrthRep n ψ k f : whittakerKFiniteSubmodule n ψ) : SmoothFun n) g =
      f.1 (g * (k : GL (Fin n) ℝ)) := by rw [whittakerKFiniteOrthRep_def, rightTranslate_apply]

section

/-- Morphism of `(𝔤_ℂ, K)`-modules commuting with `U(𝔤_ℂ)` and `K = O(n)`. -/
structure GkModuleHom {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Module.End ℂ V₁)
    (ρ₁ : Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) V₁)
    (π₂ : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Module.End ℂ V₂)
    (ρ₂ : Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) V₂) extends
    V₁ →ₗ[ℂ] V₂ where
  /-- Equivariance under the complexified universal enveloping algebra `U(𝔤_ℂ)`. -/
  map_uea' : ∀ u v, toLinearMap (π₁ u v) = π₂ u (toLinearMap v)
  /-- Equivariance under the orthogonal group `K = O(n)`. -/
  map_orth' : ∀ k v, toLinearMap (ρ₁ k v) = ρ₂ k (toLinearMap v)

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  {π₁ : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Module.End ℂ V₁}
  {ρ₁ : Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) V₁}
  {π₂ : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Module.End ℂ V₂}
  {ρ₂ : Representation ℂ (PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) V₂}

/-- `FunLike` instance for `(𝔤_ℂ, K)`-module homomorphisms `GkModuleHom`. -/
instance instFunLikeGkModuleHom : FunLike (GkModuleHom π₁ ρ₁ π₂ ρ₂) V₁ V₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr 1; exact LinearMap.coe_injective h

/-- `LinearMapClass` instance for `(𝔤_ℂ, K)`-module homomorphisms `GkModuleHom`. -/
instance instLinearMapClassGkModuleHom : LinearMapClass (GkModuleHom π₁ ρ₁ π₂ ρ₂) ℂ V₁ V₂ where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

/-- Extensionality for `(𝔤_ℂ, K)`-module homomorphisms `GkModuleHom`. -/
@[ext] theorem GkModuleHom.ext {f g : GkModuleHom π₁ ρ₁ π₂ ρ₂} (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

/-- A `GkModuleHom` intertwines the `U(𝔤_ℂ)`-actions. -/
theorem GkModuleHom.map_uea (f : GkModuleHom π₁ ρ₁ π₂ ρ₂) (u) (v : V₁) :
    f (π₁ u v) = π₂ u (f v) := f.map_uea' u v

/-- A `GkModuleHom` intertwines the `K = O(n)`-representations. -/
theorem GkModuleHom.map_orth (f : GkModuleHom π₁ ρ₁ π₂ ρ₂) (k) (v : V₁) :
    f (ρ₁ k v) = ρ₂ k (f v) := f.map_orth' k v

end

/-! ### 3. Whittaker Space, Intertwining Morphisms, and Canonical Test Vectors -/

/-- The smooth, moderate-growth, `K`-finite Whittaker space `𝒲(ψ)` on `GL (Fin n) ℝ`. -/
def ArchimedeanWhittakerSpace (n : ℕ) (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    Submodule ℂ (SmoothFun n) where
  carrier := {f : SmoothFun n | IsWhittakerEquivariant ψ f ∧ HasModerateGrowth f ∧
    f ∈ (smoothOrthRep n).kFiniteSubmodule}
  zero_mem' := ⟨isWhittakerEquivariant_zero ψ, hasModerateGrowth_zero n, Submodule.zero_mem _⟩
  add_mem' h₁ h₂ := ⟨isWhittakerEquivariant_add h₁.1 h₂.1, hasModerateGrowth_add h₁.2.1 h₂.2.1,
    Submodule.add_mem _ h₁.2.2 h₂.2.2⟩
  smul_mem' a f h :=
    ⟨by simpa only [show (⇑(a • f) : GL (Fin n) ℝ → ℂ) = a • (⇑f : GL (Fin n) ℝ → ℂ) from
        funext fun x ↦ ContMDiffMap.complex_smul_apply a f x] using
        isWhittakerEquivariant_smul a h.1,
    by simpa only [show (⇑(a • f) : GL (Fin n) ℝ → ℂ) = a • (⇑f : GL (Fin n) ℝ → ℂ) from
      funext fun x ↦ ContMDiffMap.complex_smul_apply a f x] using hasModerateGrowth_smul a h.2.1,
    Submodule.smul_mem _ a h.2.2⟩

/-- Definitional unfolding of `Matrix.GL.ArchimedeanWhittakerSpace` as a set. -/
theorem archimedeanWhittakerSpace_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    (ArchimedeanWhittakerSpace n ψ : Set (SmoothFun n)) =
      {f : SmoothFun n | IsWhittakerEquivariant ψ f ∧ HasModerateGrowth f ∧
        f ∈ (smoothOrthRep n).kFiniteSubmodule} := by rw [ArchimedeanWhittakerSpace]; rfl

/-- Membership characterization in `ArchimedeanWhittakerSpace n ψ`. -/
@[simp] theorem mem_archimedeanWhittakerSpace_iff
    {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ} {f : SmoothFun n} :
    f ∈ ArchimedeanWhittakerSpace n ψ ↔
      IsWhittakerEquivariant ψ f ∧ HasModerateGrowth f ∧
        FiniteDimensional ℂ
          (Submodule.span ℂ (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
            smoothOrthRep n k f)) := by
  change f ∈ (ArchimedeanWhittakerSpace n ψ : Set (SmoothFun n)) ↔ _
  rw [archimedeanWhittakerSpace_def, Set.mem_ofPred_eq, Representation.mem_kFiniteSubmodule]

/-- `ArchimedeanWhittakerSpace n ψ` is contained in `whittakerSmoothSubmodule n ψ`. -/
theorem archimedeanWhittakerSpace_le_whittakerSmoothSubmodule (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    ArchimedeanWhittakerSpace n ψ ≤ whittakerSmoothSubmodule n ψ :=
  fun _ hf ↦ mem_whittakerSmoothSubmodule_iff.mpr hf.1

/-- `ArchimedeanWhittakerSpace n ψ` is invariant under right translation by `K = O(n)`. -/
theorem rightTranslate_orth_mem_archimedeanWhittakerSpace
    {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) {f : SmoothFun n}
    (hf : f ∈ ArchimedeanWhittakerSpace n ψ) :
    rightTranslate (k : GL (Fin n) ℝ) f ∈ ArchimedeanWhittakerSpace n ψ := by
  refine ⟨mem_whittakerSmoothSubmodule_iff.mp
      (rightTranslate_mem_whittakerSmoothSubmodule (mem_whittakerSmoothSubmodule_iff.mpr hf.1) _),
    ?_, ?_⟩
  · simpa only [show (⇑(rightTranslate (k : GL (Fin n) ℝ) f) : GL (Fin n) ℝ → ℂ) =
      fun g ↦ f (g * (k : GL (Fin n) ℝ)) from funext fun g ↦ rightTranslate_apply _ f g] using
      hasModerateGrowth_rightTranslate hf.2.1 (k : GL (Fin n) ℝ)
  · simpa only [smoothOrthRep_apply] using
      (smoothOrthRep n).apply_mem_kFiniteSubmodule_of_mem hf.2.2 k

private lemma leftTranslate_mem_smoothKFiniteSubmodule (g₀ : GL (Fin n) ℝ) {f : SmoothFun n}
    (hf : f ∈ (smoothOrthRep n).kFiniteSubmodule) :
    leftTranslate g₀ f ∈ (smoothOrthRep n).kFiniteSubmodule := by
  rw [Representation.mem_kFiniteSubmodule] at hf ⊢
  refine finite_of_le (show Submodule.span ℂ
      (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
        smoothOrthRep n k (leftTranslate g₀ f)) ≤
      LinearMap.range ((leftTranslate g₀).toLinearMap.comp
        (Submodule.span ℂ
          (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
            smoothOrthRep n k f)).subtype) by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    refine ⟨⟨rightTranslate (k : GL (Fin n) ℝ) f,
      Submodule.subset_span ⟨k, smoothOrthRep_apply k f⟩⟩, ?_⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.coe_subtype,
      smoothOrthRep_apply]
    exact leftTranslate_rightTranslate g₀ (k : GL (Fin n) ℝ) f)

/-- The scaling isomorphism `whittakerScaleEquiv c hc` maps `ArchimedeanWhittakerSpace n ψ₁`
into `ArchimedeanWhittakerSpace n ψ_c`. -/
theorem whittakerScaleEquiv_mem_archimedeanWhittakerSpace (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    {f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))}
    (hf : f.1 ∈ ArchimedeanWhittakerSpace n (unipotentCharHom (fun _ ↦ 1))) :
    (whittakerScaleEquiv c hc f : SmoothFun n) ∈
      ArchimedeanWhittakerSpace n (unipotentCharHom c) := by
  refine ⟨mem_whittakerSmoothSubmodule_iff.mp (whittakerScaleEquiv c hc f).2,
    hasModerateGrowth_whittakerScaleEquiv c hc f hf.2.1, ?_⟩
  rw [whittakerScaleEquiv_def]
  exact leftTranslate_mem_smoothKFiniteSubmodule (whittakerScaleMatrix c hc) hf.2.2

/-- Intertwining `(𝔤_ℂ, K)`-module homomorphism between `whittakerKFiniteSubmodule`s that
preserves moderate growth. -/
structure WhittakerIntertwining (n : ℕ)
    (ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) extends
    GkModuleHom (whittakerKFiniteUEAAction n ψ₁) (whittakerKFiniteOrthRep n ψ₁)
      (whittakerKFiniteUEAAction n ψ₂) (whittakerKFiniteOrthRep n ψ₂) where
  /-- Preservation of moderate growth on `GL (Fin n) ℝ`. -/
  map_moderateGrowth' : ∀ f : whittakerKFiniteSubmodule n ψ₁,
    HasModerateGrowth (f.1 : GL (Fin n) ℝ → ℂ) →
      HasModerateGrowth ((toGkModuleHom f).1 : GL (Fin n) ℝ → ℂ)

/-- `FunLike` instance for moderate-growth Whittaker intertwiners `WhittakerIntertwining`. -/
instance instFunLikeWhittakerIntertwining
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ} :
    FunLike (WhittakerIntertwining n ψ₁ ψ₂) (whittakerKFiniteSubmodule n ψ₁)
      (whittakerKFiniteSubmodule n ψ₂) where
  coe f := f.toGkModuleHom
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- `LinearMapClass` instance for moderate-growth Whittaker intertwiners
`WhittakerIntertwining`. -/
instance instLinearMapClassWhittakerIntertwining
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ} :
    LinearMapClass (WhittakerIntertwining n ψ₁ ψ₂) ℂ (whittakerKFiniteSubmodule n ψ₁)
      (whittakerKFiniteSubmodule n ψ₂) where
  map_add f := map_add f.toGkModuleHom
  map_smulₛₗ f := map_smul f.toGkModuleHom

/-- Extensionality for moderate-growth Whittaker intertwiners `WhittakerIntertwining`. -/
@[ext] theorem WhittakerIntertwining.ext
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    {f g : WhittakerIntertwining n ψ₁ ψ₂} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

/-- A `WhittakerIntertwining` morphism intertwines the `U(𝔤_ℂ)`-actions on
`whittakerKFiniteSubmodule`. -/
theorem WhittakerIntertwining.map_uea
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (F : WhittakerIntertwining n ψ₁ ψ₂)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : whittakerKFiniteSubmodule n ψ₁) :
    F (whittakerKFiniteUEAAction n ψ₁ u f) = whittakerKFiniteUEAAction n ψ₂ u (F f) :=
  F.toGkModuleHom.map_uea u f

/-- A `WhittakerIntertwining` morphism intertwines the `K = O(n)`-representations on
`whittakerKFiniteSubmodule`. -/
theorem WhittakerIntertwining.map_orth
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (F : WhittakerIntertwining n ψ₁ ψ₂) (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n))
    (f : whittakerKFiniteSubmodule n ψ₁) :
    F (whittakerKFiniteOrthRep n ψ₁ k f) = whittakerKFiniteOrthRep n ψ₂ k (F f) :=
  F.toGkModuleHom.map_orth k f

/-- A `WhittakerIntertwining` morphism preserves moderate growth. -/
theorem WhittakerIntertwining.map_moderateGrowth
    {ψ₁ ψ₂ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}
    (F : WhittakerIntertwining n ψ₁ ψ₂) {f : whittakerKFiniteSubmodule n ψ₁}
    (hf : HasModerateGrowth (f.1 : GL (Fin n) ℝ → ℂ)) :
    HasModerateGrowth ((F f).1 : GL (Fin n) ℝ → ℂ) := F.map_moderateGrowth' f hf

private lemma leftTranslate_whittakerScale_mem {c : Fin (n - 1) → ℝ} (hc : ∀ i, c i ≠ 0)
    {f : SmoothFun n} (hf : f ∈ whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    leftTranslate (whittakerScaleMatrix c hc) f ∈
      whittakerSmoothSubmodule n (unipotentCharHom c) := by
  let f' : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1)) := ⟨f, hf⟩
  rw [← whittakerScaleEquiv_def c hc f']
  exact (whittakerScaleEquiv c hc f').2

/-- Diagonal character-shift isomorphism `Ξ_c` packaged as a `WhittakerIntertwining`. -/
def whittakerScaleIntertwining (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) :
    WhittakerIntertwining n (unipotentCharHom (fun _ ↦ 1)) (unipotentCharHom c) where
  toFun f := ⟨leftTranslate (whittakerScaleMatrix c hc) f.1, Submodule.mem_inf.mpr
    ⟨leftTranslate_whittakerScale_mem hc (Submodule.mem_inf.mp f.2).1,
    leftTranslate_mem_smoothKFiniteSubmodule _ (Submodule.mem_inf.mp f.2).2⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a _ := Subtype.ext (map_smul _ a _)
  map_uea' u f := Subtype.ext (by
    simp only [whittakerKFiniteUEAAction_def, LinearMap.coe_mk, AddHom.coe_mk]
    exact (rightUEAAction_apply_comp_leftTranslate _ u f.1).symm)
  map_orth' k f := Subtype.ext (by
    simp only [whittakerKFiniteOrthRep_def, LinearMap.coe_mk, AddHom.coe_mk]
    exact leftTranslate_rightTranslate _ (k : GL (Fin n) ℝ) f.1)
  map_moderateGrowth' f hf := by
    change HasModerateGrowth ⇑(leftTranslate (whittakerScaleMatrix c hc) f.1)
    rw [show (⇑(leftTranslate (whittakerScaleMatrix c hc) f.1) : GL (Fin n) ℝ → ℂ) =
        fun g ↦ f.1 (whittakerScaleMatrix c hc * g) from
      funext fun g ↦ leftTranslate_apply _ f.1 g]
    exact hasModerateGrowth_leftTranslate hf (whittakerScaleMatrix c hc)

/-- Definitional unfolding of `Matrix.GL.whittakerScaleIntertwining`. -/
theorem whittakerScaleIntertwining_def (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerKFiniteSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    (whittakerScaleIntertwining c hc f : SmoothFun n) =
      leftTranslate (whittakerScaleMatrix c hc) f.1 := by
  rw [whittakerScaleIntertwining]; rfl

/-- Pointwise evaluation of `whittakerScaleIntertwining c hc f`. -/
@[simp] theorem whittakerScaleIntertwining_apply (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerKFiniteSubmodule n (unipotentCharHom (fun _ ↦ 1))) (g : GL (Fin n) ℝ) :
    ((whittakerScaleIntertwining c hc f : whittakerKFiniteSubmodule n (unipotentCharHom c)) :
        SmoothFun n) g = f.1 (whittakerScaleMatrix c hc * g) := by
  rw [whittakerScaleIntertwining_def, leftTranslate_apply]

/-- Smoothness of `g ↦ unipotentChar c (iwasawaN g)` on `GL (Fin n) ℝ`. -/
theorem contMDiff_unipotentChar_iwasawaN (n : ℕ) (c : Fin (n - 1) → ℝ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞
      (fun g : GL (Fin n) ℝ ↦ unipotentChar c (iwasawaN g)) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℂ :=
    ({ toFun := fun M ↦ 2 * Real.pi * Complex.I * ∑ i : Fin (n - 1),
        (c i : ℂ) * ((M (superDiagRow i) (superDiagCol i) : ℝ) : ℂ)
       map_add' := fun M₁ M₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun r M ↦ by
         simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
           Complex.real_smul, Finset.mul_sum]
         refine Finset.sum_congr rfl fun i _ ↦ by ring } :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hcomp : (fun g : GL (Fin n) ℝ ↦ unipotentChar c (iwasawaN g)) =
      Complex.exp ∘ (fun g ↦ L ((iwasawaN g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
    funext g; simp [unipotentChar_def, L]
  rw [hcomp]
  exact Complex.contDiff_exp.comp_contMDiff
    (L.contDiff.comp_contMDiff (Units.contMDiff_val.comp (contMDiff_iwasawaN n)))

/-- Canonical nonzero test vector `g ↦ ψ_c(n(g))` in
`ArchimedeanWhittakerSpace n (unipotentCharHom c)`, witnessing non-triviality for arbitrary
`n : ℕ`. -/
def whittakerIwasawaTestFun (n : ℕ) (c : Fin (n - 1) → ℝ) : SmoothFun n :=
  ⟨fun g ↦ unipotentChar c (iwasawaN g), contMDiff_unipotentChar_iwasawaN n c⟩

/-- Definitional unfolding of `Matrix.GL.whittakerIwasawaTestFun`. -/
theorem whittakerIwasawaTestFun_def (n : ℕ) (c : Fin (n - 1) → ℝ) :
    whittakerIwasawaTestFun n c =
      ⟨fun g ↦ unipotentChar c (iwasawaN g), contMDiff_unipotentChar_iwasawaN n c⟩ := by
  rw [whittakerIwasawaTestFun]

/-- Pointwise evaluation of `whittakerIwasawaTestFun n c` as `unipotentChar c (iwasawaN g)`. -/
@[simp] theorem whittakerIwasawaTestFun_apply (n : ℕ) (c : Fin (n - 1) → ℝ) (g : GL (Fin n) ℝ) :
    whittakerIwasawaTestFun n c g = unipotentChar c (iwasawaN g) := by
  rw [whittakerIwasawaTestFun_def]; rfl

/-- The Iwasawa test function evaluates to `1` at the identity matrix. -/
theorem whittakerIwasawaTestFun_one (n : ℕ) (c : Fin (n - 1) → ℝ) :
    whittakerIwasawaTestFun n c 1 = 1 := by simp

/-- The Iwasawa test function is nonzero for every `n : ℕ` and `c`. -/
theorem whittakerIwasawaTestFun_ne_zero (n : ℕ) (c : Fin (n - 1) → ℝ) :
    whittakerIwasawaTestFun n c ≠ 0 := by
  intro h; have h1 := DFunLike.congr_fun h 1
  simp only [whittakerIwasawaTestFun_one, ContMDiffMap.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

/-- `whittakerIwasawaTestFun n c` belongs to `ArchimedeanWhittakerSpace n (unipotentCharHom c)`. -/
theorem whittakerIwasawaTestFun_mem_archimedeanWhittakerSpace (n : ℕ) (c : Fin (n - 1) → ℝ) :
    whittakerIwasawaTestFun n c ∈ ArchimedeanWhittakerSpace n (unipotentCharHom c) := by
  refine ⟨(isWhittakerEquivariant_def _ _).mpr fun x g ↦ ?_,
    (hasModerateGrowth_def _).mpr ⟨1, one_pos, 0, fun g ↦ by simp⟩, ?_⟩
  · simp [iwasawaN_mul_left_unipotent, unipotentChar_mul]
  · rw [Representation.mem_kFiniteSubmodule]
    refine finite_of_le (show Submodule.span ℂ
        (Set.range fun k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ↦
          smoothOrthRep n k (whittakerIwasawaTestFun n c)) ≤
        Submodule.span ℂ {whittakerIwasawaTestFun n c} by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
      have hfix : smoothOrthRep n k (whittakerIwasawaTestFun n c) =
          whittakerIwasawaTestFun n c := by
        ext g; simp [iwasawaN_mul_right_orthogonal]
      rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _))

/-- `whittakerIwasawaTestFun n c` belongs to `whittakerKFiniteSubmodule n (unipotentCharHom c)`. -/
theorem whittakerIwasawaTestFun_mem_whittakerKFiniteSubmodule (n : ℕ) (c : Fin (n - 1) → ℝ) :
    whittakerIwasawaTestFun n c ∈ whittakerKFiniteSubmodule n (unipotentCharHom c) := by
  have h := whittakerIwasawaTestFun_mem_archimedeanWhittakerSpace n c
  rw [whittakerKFiniteSubmodule_def, Submodule.mem_inf, mem_whittakerSmoothSubmodule_iff]
  exact ⟨h.1, h.2.2⟩

end

end Matrix.GL
