/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Serre

import Mathlib.LinearAlgebra.FreeAlgebra
import TauCeti.Algebra.Lie.Sl2.Straightening
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Integrable Highest-Weight Modules for Generalized Cartan Matrices

For any index type `B` (possibly empty), any generalized Cartan matrix `A : Matrix B B ℤ`
(`A i i = 2`, `A i j ≤ 0` for `i ≠ j`, `A i j = 0 ↔ A j i = 0`), and any dominant integral weight
`lam : B → ℕ`, this module constructs the integrable highest-weight `Matrix.ToLieAlgebra ℚ A`-module
`PaperLib.LieModule.hwtSpace A lam` of highest weight `lam` (`H_i v = lam i • v`,
`F_i ^ (lam i + 1) v = 0` for all `i : B`) directly as a quotient of `FreeAlgebra ℚ B`, proved
unconditionally under standard Lean axioms without invoking the Poincaré–Birkhoff–Witt or
Gabber–Kac theorems. Specializing `lam := fun _ ↦ 1` recovers the Weyl-vector module `V(ρ)`.

## Main definitions

* `PaperLib.LieModule.serreRelator`: the lowering Serre relator in `FreeAlgebra ℚ B`.
* `PaperLib.LieModule.hwtKernel`, `PaperLib.LieModule.hwtSpace`, `PaperLib.LieModule.hwtGen`:
  the defining kernel, quotient carrier, and highest-weight generator for arbitrary dominant
  integral weight `lam : B → ℕ`.
* `PaperLib.LieModule.hwtF`, `PaperLib.LieModule.hwtH`, `PaperLib.LieModule.hwtE`: the Chevalley–
  Serre lowering, Cartan, and raising operators on `hwtSpace A lam`.
* `PaperLib.LieModule.hwtDeg`, `PaperLib.LieModule.hwtProj`: the `B →₀ ℕ`-multidegree components
  and canonical degree projections on `hwtSpace A lam`.

## Main results

* `PaperLib.LieModule.hwtGen_ne_zero`: nonvanishing of the highest-weight generator.
* `PaperLib.LieModule.hwtH_hwtGen`, `PaperLib.LieModule.hwtE_hwtGen`,
  `PaperLib.LieModule.hwtF_pow_hwtGen`: highest-weight and integrability relations on `hwtGen`.
* `PaperLib.LieModule.isSerreSystem_hwt`: Chevalley–Serre system structure on `hwtSpace A lam`.
* `PaperLib.LieModule.exists_hwtE_pow_apply_eq_zero`,
  `PaperLib.LieModule.exists_hwtF_pow_apply_eq_zero`: local nilpotence of raising and lowering
  operators.
* `PaperLib.LieModule.isInternal_hwtDeg`, `PaperLib.LieModule.hwtDeg_zero_eq_span`,
  `PaperLib.LieModule.hwtH_apply_of_mem_hwtDeg`, `PaperLib.LieModule.hwtF_apply_mem_hwtDeg`,
  `PaperLib.LieModule.hwtE_apply_mem_hwtDeg`,
  `PaperLib.LieModule.hwtE_apply_eq_zero_of_mem_hwtDeg`: internal multidegree direct sum
  decomposition and compatibility with the Serre operators.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, 1990,
  Chapters 9–10. DOI: 10.1017/cbo9780511626234.
* S. Kumar, *Kac–Moody Groups, their Flag Varieties and Representation Theory*, Progress in
  Mathematics 204, Birkhäuser Boston, 2002. DOI: 10.1007/978-1-4612-0105-2.
-/

public section

namespace PaperLib.LieModule

open TauCeti

universe u

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

/-! ### 1. Operators on `FreeAlgebra ℚ B` -/

section FreeAlgebraOps

variable {B : Type u}

private abbrev T (B : Type u) := FreeAlgebra ℚ B

private noncomputable def monom (w : List B) : T B :=
  (w.map (FreeAlgebra.ι ℚ)).prod

private theorem monom_cons (i : B) (w : List B) :
    monom (i :: w) = FreeAlgebra.ι ℚ i * monom w := by simp [monom]

private theorem monom_append (u w : List B) :
    monom (u ++ w) = monom u * monom w := by simp [monom]

private theorem freeBasis_apply_eq (w : FreeMonoid B) :
    FreeAlgebra.basisFreeMonoid ℚ B w = monom w.toList :=
  TauCeti.basisFreeMonoid_apply ℚ B w

private theorem freeBasis_ofList (w : List B) :
    FreeAlgebra.basisFreeMonoid ℚ B (FreeMonoid.ofList w) = monom w := by
  rw [freeBasis_apply_eq, FreeMonoid.toList_ofList]

private theorem monom_ext {f g : T B →ₗ[ℚ] T B}
    (h : ∀ w : List B, f (monom w) = g (monom w)) : f = g :=
  (FreeAlgebra.basisFreeMonoid ℚ B).ext fun w ↦ by rw [freeBasis_apply_eq]; exact h w.toList

private noncomputable def wordDeg (w : List B) : B →₀ ℕ :=
  (w.map fun i ↦ Finsupp.single i 1).sum

private theorem wordDeg_cons (i : B) (w : List B) :
    wordDeg (i :: w) = Finsupp.single i 1 + wordDeg w := by simp [wordDeg]

private theorem wordDeg_append (u w : List B) :
    wordDeg (u ++ w) = wordDeg u + wordDeg w := by simp [wordDeg]

private theorem wordDeg_eq_zero_iff (w : List B) : wordDeg w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [wordDeg]
  | cons i w =>
    simp only [wordDeg_cons, List.cons_ne_nil, iff_false]
    intro h; have hi := DFunLike.congr_fun h i; simp at hi

private def wordWeight (A : Matrix B B ℤ) (i : B) (w : List B) : ℤ :=
  (w.map (A i)).sum

private theorem wordWeight_eq_sum_wordDeg (A : Matrix B B ℤ) (i : B) (w : List B) :
    wordWeight A i w = (wordDeg w).sum fun j n ↦ (n : ℤ) * A i j := by
  induction w with
  | nil => simp [wordWeight, wordDeg]
  | cons j w ih =>
    rw [wordWeight, List.map_cons, List.sum_cons, ← wordWeight, wordDeg_cons, ih,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    simp

private noncomputable def freeWtOp (A : Matrix B B ℤ) (i : B) : Module.End ℚ (T B) :=
  (FreeAlgebra.basisFreeMonoid ℚ B).constr ℚ fun w ↦
    ((wordWeight A i w.toList : ℤ) : ℚ) • FreeAlgebra.basisFreeMonoid ℚ B w

private theorem freeWtOp_monom (A : Matrix B B ℤ) (i : B) (w : List B) :
    freeWtOp A i (monom w) = ((wordWeight A i w : ℤ) : ℚ) • monom w := by
  rw [← freeBasis_ofList w, freeWtOp, Module.Basis.constr_basis, FreeMonoid.toList_ofList,
    freeBasis_ofList]

private theorem freeWtOp_ι (A : Matrix B B ℤ) (i j : B) :
    freeWtOp A i (FreeAlgebra.ι ℚ j) = (A i j : ℚ) • FreeAlgebra.ι ℚ j := by
  simpa [monom, wordWeight] using freeWtOp_monom A i [j]

private theorem freeWtOp_mul (A : Matrix B B ℤ) (i : B) (a b : T B) :
    freeWtOp A i (a * b) = freeWtOp A i a * b + a * freeWtOp A i b := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r =>
    have h1 : freeWtOp A i (1 : T B) = 0 := by
      simpa [monom, wordWeight] using freeWtOp_monom A i []
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, zero_mul, zero_add,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul]
  | grade1 j =>
    refine LinearMap.congr_fun (monom_ext
      (f := (freeWtOp A i).comp (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)))
      (g := LinearMap.mulLeft ℚ (freeWtOp A i (FreeAlgebra.ι ℚ j)) +
        (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)).comp (freeWtOp A i)) fun w ↦ ?_) b
    change freeWtOp A i (FreeAlgebra.ι ℚ j * monom w) =
      freeWtOp A i (FreeAlgebra.ι ℚ j) * monom w + FreeAlgebra.ι ℚ j * freeWtOp A i (monom w)
    rw [← monom_cons, freeWtOp_monom, freeWtOp_ι, freeWtOp_monom, smul_mul_assoc,
      mul_smul_comm, ← monom_cons, ← add_smul]
    congr 1; simp only [wordWeight, List.map_cons, List.sum_cons]; push_cast; ring
  | mul x y hx hy =>
    rw [mul_assoc, hx (y * b), hy b, hx y, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]
    abel
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul, add_mul, add_add_add_comm]

private theorem freeWtOp_ι_pow (A : Matrix B B ℤ) (k i : B) (n : ℕ) :
    freeWtOp A k (FreeAlgebra.ι ℚ i ^ n) =
      (((n : ℤ) * A k i : ℤ) : ℚ) • FreeAlgebra.ι ℚ i ^ n := by
  induction n with
  | zero =>
    simpa [monom, wordWeight] using freeWtOp_monom A k []
  | succ n ih =>
    rw [pow_succ', freeWtOp_mul, freeWtOp_ι, ih, smul_mul_assoc, mul_smul_comm, ← add_smul,
      ← pow_succ']
    congr 1; push_cast; ring

private noncomputable def freeOpF (i : B) : Module.End ℚ (T B) :=
  LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ i)

private noncomputable def freeOpH (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) : Module.End ℚ (T B) :=
  (lam i : ℚ) • 1 - freeWtOp A i

private theorem freeOpH_monom (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) (w : List B) :
    freeOpH A lam i (monom w) = (((lam i : ℤ) - wordWeight A i w : ℤ) : ℚ) • monom w := by
  change (lam i : ℚ) • monom w - freeWtOp A i (monom w) = _
  rw [freeWtOp_monom, Int.cast_sub, Int.cast_natCast, sub_smul]

private theorem freeOpH_one (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    freeOpH A lam i 1 = (lam i : ℚ) • 1 := by
  simpa [monom, wordWeight] using freeOpH_monom A lam i []

private noncomputable def freeDerWord [DecidableEq B] (i : B) : List B → T B
  | [] => 0
  | j :: w => (if i = j then monom w else 0) + FreeAlgebra.ι ℚ j * freeDerWord i w

private noncomputable def freeDer [DecidableEq B] (i : B) : Module.End ℚ (T B) :=
  (FreeAlgebra.basisFreeMonoid ℚ B).constr ℚ fun w ↦ freeDerWord i w.toList

private theorem freeDer_monom [DecidableEq B] (i : B) (w : List B) :
    freeDer i (monom w) = freeDerWord i w := by
  rw [← freeBasis_ofList w, freeDer, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

private theorem freeDer_ι [DecidableEq B] (i j : B) :
    freeDer i (FreeAlgebra.ι ℚ j) = if i = j then 1 else 0 := by
  simpa [monom, freeDerWord] using freeDer_monom i [j]

private theorem freeDer_mul [DecidableEq B] (i : B) (a b : T B) :
    freeDer i (a * b) = freeDer i a * b + a * freeDer i b := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r =>
    have h1 : freeDer i (1 : T B) = 0 := by simpa [monom, freeDerWord] using freeDer_monom i []
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, zero_mul, zero_add,
      smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul]
  | grade1 j =>
    refine LinearMap.congr_fun (monom_ext
      (f := (freeDer i).comp (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)))
      (g := LinearMap.mulLeft ℚ (freeDer i (FreeAlgebra.ι ℚ j)) +
        (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)).comp (freeDer i)) fun w ↦ ?_) b
    change freeDer i (FreeAlgebra.ι ℚ j * monom w) =
      freeDer i (FreeAlgebra.ι ℚ j) * monom w + FreeAlgebra.ι ℚ j * freeDer i (monom w)
    rw [← monom_cons, freeDer_monom, freeDer_ι, freeDer_monom]
    simp only [freeDerWord]
    split_ifs <;> simp
  | mul x y hx hy =>
    rw [mul_assoc, hx (y * b), hy b, hx y, add_mul, mul_add, mul_assoc, mul_assoc, mul_assoc]
    abel
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul, add_mul, add_add_add_comm]

private theorem freeDer_ad_ι_pow [DecidableEq B] (k i : B) (n : ℕ) (x : T B) :
    freeDer k ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ n) x) =
      (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ n) (freeDer k x) := by
  have hlie (y : T B) :
      freeDer k ⁅FreeAlgebra.ι ℚ i, y⁆ = ⁅FreeAlgebra.ι ℚ i, freeDer k y⁆ := by
    change freeDer k (FreeAlgebra.ι ℚ i * y - y * FreeAlgebra.ι ℚ i) =
      FreeAlgebra.ι ℚ i * freeDer k y - freeDer k y * FreeAlgebra.ι ℚ i
    rw [map_sub, freeDer_mul, freeDer_mul, freeDer_ι]
    split_ifs <;> simp [sub_eq_add_neg]; abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, hlie, ih, ← LieAlgebra.ad_apply (R := ℚ),
      ← mul_apply_eq_comp]

private noncomputable def freeOpEWord [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    List B → T B
  | [] => 0
  | j :: w =>
    (if i = j then (((lam i : ℤ) - wordWeight A i w : ℤ) : ℚ) • monom w else 0) +
      FreeAlgebra.ι ℚ j * freeOpEWord A lam i w

private noncomputable def freeOpE [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    Module.End ℚ (T B) :=
  (FreeAlgebra.basisFreeMonoid ℚ B).constr ℚ fun w ↦ freeOpEWord A lam i w.toList

private theorem freeOpE_monom [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i : B)
    (w : List B) :
    freeOpE A lam i (monom w) = freeOpEWord A lam i w := by
  rw [← freeBasis_ofList w, freeOpE, Module.Basis.constr_basis, FreeMonoid.toList_ofList]

private theorem freeOpE_one [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    freeOpE A lam i 1 = 0 := by
  simpa [monom, freeOpEWord] using freeOpE_monom A lam i []

private theorem freeOpE_ι [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    freeOpE A lam i (FreeAlgebra.ι ℚ j) = if i = j then (lam i : ℚ) • 1 else 0 := by
  simpa [monom, freeOpEWord, wordWeight] using freeOpE_monom A lam i [j]

private theorem freeOpE_mul [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (k : B) (a b : T B) :
    freeOpE A lam k (a * b) =
      freeOpE A lam k a * b + a * freeOpE A lam k b - freeDer k a * freeWtOp A k b := by
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 r =>
    have hd : freeDer k (1 : T B) = 0 := by simpa [monom, freeDerWord] using freeDer_monom k []
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, freeOpE_one, hd, smul_zero,
      zero_mul, zero_mul, zero_add, sub_zero, smul_mul_assoc, smul_mul_assoc,
      one_mul, one_mul, map_smul]
  | grade1 j =>
    refine LinearMap.congr_fun (monom_ext
      (f := (freeOpE A lam k).comp (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)))
      (g := LinearMap.mulLeft ℚ (freeOpE A lam k (FreeAlgebra.ι ℚ j)) +
        (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)).comp (freeOpE A lam k) -
        (LinearMap.mulLeft ℚ (freeDer k (FreeAlgebra.ι ℚ j))).comp (freeWtOp A k))
      fun w ↦ ?_) b
    change freeOpE A lam k (FreeAlgebra.ι ℚ j * monom w) =
      freeOpE A lam k (FreeAlgebra.ι ℚ j) * monom w +
        FreeAlgebra.ι ℚ j * freeOpE A lam k (monom w) -
        freeDer k (FreeAlgebra.ι ℚ j) * freeWtOp A k (monom w)
    rw [← monom_cons, freeOpE_monom, freeOpE_ι, freeOpE_monom, freeDer_ι, freeWtOp_monom]
    simp only [freeOpEWord]
    split_ifs
    · rw [smul_mul_assoc, one_mul, one_mul, Int.cast_sub, Int.cast_natCast, sub_smul]; abel
    · simp
  | mul x y hx hy =>
    rw [mul_assoc, hx (y * b), hy b, hx y, freeDer_mul, freeWtOp_mul]
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]; abel
  | add x y hx hy =>
    rw [add_mul, map_add, map_add, map_add, hx, hy]
    simp only [add_mul, sub_eq_add_neg, neg_add]; abel

private theorem lie_bracket_left {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ + ⁅⁅x, z⁆, y⁆ := by
  have h := leibniz_lie x y z
  rw [← lie_skew y ⁅x, z⁆] at h
  rw [h]; abel

private theorem lie_freeOpH_freeOpH (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    ⁅freeOpH A lam i, freeOpH A lam j⁆ = 0 := by
  apply monom_ext; intro w
  change freeOpH A lam i (freeOpH A lam j (monom w)) -
      freeOpH A lam j (freeOpH A lam i (monom w)) = 0
  rw [freeOpH_monom A lam j w, freeOpH_monom A lam i w, map_smul, map_smul,
    freeOpH_monom A lam i w, freeOpH_monom A lam j w, smul_smul, smul_smul, mul_comm, sub_self]

private theorem lie_freeOpE_freeOpF [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    ⁅freeOpE A lam i, freeOpF j⁆ = if i = j then freeOpH A lam i else 0 := by
  apply LinearMap.ext; intro x
  change freeOpE A lam i (FreeAlgebra.ι ℚ j * x) - FreeAlgebra.ι ℚ j * freeOpE A lam i x = _
  rw [freeOpE_mul, freeOpE_ι, freeDer_ι]
  split_ifs
  · change ((lam i : ℚ) • 1 * x + FreeAlgebra.ι ℚ j * freeOpE A lam i x - 1 * freeWtOp A i x) -
      FreeAlgebra.ι ℚ j * freeOpE A lam i x = (lam i : ℚ) • x - freeWtOp A i x
    rw [smul_mul_assoc, one_mul, one_mul]; abel
  · simp

private theorem freeWtOp_freeOpE_monom [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B)
    (w : List B) :
    freeWtOp A i (freeOpE A lam j (monom w)) =
      ((wordWeight A i w - A i j : ℤ) : ℚ) • freeOpE A lam j (monom w) := by
  induction w with
  | nil => simp [monom, freeOpE_one]
  | cons l w ih =>
    rw [freeOpE_monom]
    simp only [freeOpEWord]
    rw [map_add, freeWtOp_mul, freeWtOp_ι, ← freeOpE_monom, ih]
    have hterm2 : (A i l : ℚ) • FreeAlgebra.ι ℚ l * freeOpE A lam j (monom w) +
        FreeAlgebra.ι ℚ l *
          (((wordWeight A i w - A i j : ℤ) : ℚ) • freeOpE A lam j (monom w)) =
        ((wordWeight A i (l :: w) - A i j : ℤ) : ℚ) •
          (FreeAlgebra.ι ℚ l * freeOpE A lam j (monom w)) := by
      rw [smul_mul_assoc, mul_smul_comm, ← add_smul]
      congr 1; simp only [wordWeight, List.map_cons, List.sum_cons]; push_cast; ring
    rw [hterm2]
    split_ifs with hjl
    · subst hjl
      rw [map_smul, freeWtOp_monom, smul_smul, smul_add, smul_smul]
      congr 1; congr 1; simp only [wordWeight, List.map_cons, List.sum_cons]; push_cast; ring
    · simp

private theorem lie_freeOpH_freeOpE [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    ⁅freeOpH A lam i, freeOpE A lam j⁆ = A i j • freeOpE A lam j := by
  apply monom_ext; intro w
  change ((lam i : ℚ) • freeOpE A lam j (monom w) -
      freeWtOp A i (freeOpE A lam j (monom w))) -
    freeOpE A lam j (freeOpH A lam i (monom w)) = A i j • freeOpE A lam j (monom w)
  rw [freeWtOp_freeOpE_monom, freeOpH_monom, map_smul, ← Int.cast_smul_eq_zsmul ℚ]
  set v := freeOpE A lam j (monom w)
  calc ((lam i : ℚ) • v - ((wordWeight A i w - A i j : ℤ) : ℚ) • v) -
        (((lam i : ℤ) - wordWeight A i w : ℤ) : ℚ) • v
      = ((lam i : ℚ) - ((wordWeight A i w - A i j : ℤ) : ℚ) -
          (((lam i : ℤ) - wordWeight A i w : ℤ) : ℚ)) • v := by rw [sub_smul, sub_smul]
    _ = (A i j : ℚ) • v := by congr 1; push_cast; ring

private theorem lie_freeOpH_freeOpF (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    ⁅freeOpH A lam i, freeOpF j⁆ = -(A i j • freeOpF j) := by
  apply monom_ext; intro w
  change freeOpH A lam i (FreeAlgebra.ι ℚ j * monom w) -
      FreeAlgebra.ι ℚ j * freeOpH A lam i (monom w) =
    -(A i j • (FreeAlgebra.ι ℚ j * monom w))
  rw [← monom_cons, freeOpH_monom, freeOpH_monom, mul_smul_comm, ← monom_cons,
    ← sub_smul, ← Int.cast_smul_eq_zsmul ℚ, ← neg_smul]
  congr 1; simp only [wordWeight, List.map_cons, List.sum_cons]; push_cast; ring

private theorem eq_zero_of_apply_one_of_lie_freeOpF {D : Module.End ℚ (T B)}
    (h1 : D 1 = 0) (hF : ∀ k : B, ⁅D, freeOpF k⁆ = 0) : D = 0 := by
  apply monom_ext; intro w
  induction w with
  | nil => simpa [monom] using h1
  | cons k w ih =>
    have hk : D (FreeAlgebra.ι ℚ k * monom w) - FreeAlgebra.ι ℚ k * D (monom w) = 0 :=
      LinearMap.congr_fun (hF k) (monom w)
    rw [monom_cons, sub_eq_zero.mp hk, ih, LinearMap.zero_apply, mul_zero, LinearMap.zero_apply]

private theorem ad_pow_freeOpE_apply_one [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (i j : B) (r : ℕ) :
    ((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j)) 1 = 0 := by
  induction r with
  | zero => simpa using freeOpE_one A lam j
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change freeOpE A lam i _ -
      ((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j))
        (freeOpE A lam i 1) = 0
    rw [ih, freeOpE_one, map_zero, map_zero, sub_self]

private theorem lie_freeOpH_ad_pow_freeOpE [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (k i j : B) (r : ℕ) :
    ⁅freeOpH A lam k,
      (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j)⁆ =
      ((r : ℤ) * A k i + A k j) •
        (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j) := by
  induction r with
  | zero => simpa using lie_freeOpH_freeOpE A lam k j
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, leibniz_lie,
      lie_freeOpH_freeOpE, ih, zsmul_lie, lie_zsmul, ← add_zsmul]
    congr 1; push_cast; ring

private theorem lie_ad_pow_freeOpE_freeOpF_ne [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    {k i j : B} (hki : k ≠ i) (hkj : k ≠ j) (r : ℕ) :
    ⁅(LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j),
      freeOpF k⁆ = 0 := by
  induction r with
  | zero => simp [lie_freeOpE_freeOpF, hkj.symm]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, lie_bracket_left, ih,
      lie_freeOpE_freeOpF]
    simp only [hki.symm, ↓reduceIte, lie_zero, zero_lie, add_zero]

private theorem lie_ad_pow_freeOpE_freeOpF_right [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    {i j : B} (hij : i ≠ j) :
    ∀ r : ℕ,
      ⁅(LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ (r + 1)) (freeOpE A lam j),
        freeOpF j⁆ = if r = 0 then -(A j i • freeOpE A lam i) else 0
  | 0 => by
    rw [pow_one, LieAlgebra.ad_apply, lie_bracket_left, lie_freeOpE_freeOpF, lie_freeOpE_freeOpF]
    simp only [hij, ↓reduceIte, zero_lie, add_zero]
    rw [← lie_skew, lie_freeOpH_freeOpE]
  | 1 => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, lie_bracket_left]
    have h0 := lie_ad_pow_freeOpE_freeOpF_right A lam hij 0
    simp only [Nat.zero_add, ↓reduceIte] at h0
    rw [h0, lie_freeOpE_freeOpF]
    simp only [hij, ↓reduceIte, zero_lie, add_zero, lie_neg, lie_zsmul, lie_self, smul_zero,
      neg_zero]
    rfl
  | r + 2 => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, lie_bracket_left]
    have hr := lie_ad_pow_freeOpE_freeOpF_right A lam hij (r + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hr
    rw [hr, lie_freeOpE_freeOpF]
    simp only [hij, ↓reduceIte, lie_zero, zero_lie, add_zero]
    rfl

private theorem lie_ad_pow_freeOpE_freeOpF_left [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) {i j : B} (hij : i ≠ j) (r : ℕ) :
    ⁅(LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ (r + 1)) (freeOpE A lam j),
      freeOpF i⁆ =
      (((r + 1 : ℤ) * ((r : ℤ) + A i j)) : ℤ) •
        (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j) := by
  induction r with
  | zero =>
    rw [pow_one, pow_zero, one_apply_eq_self, LieAlgebra.ad_apply, lie_bracket_left,
      lie_freeOpE_freeOpF, lie_freeOpE_freeOpF]
    simp only [hij.symm, ↓reduceIte, lie_zero, zero_add, lie_freeOpH_freeOpE]
    simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, lie_bracket_left, ih,
      lie_freeOpE_freeOpF]
    simp only [↓reduceIte]
    rw [lie_freeOpH_ad_pow_freeOpE, lie_zsmul, hdiag i,
      show ⁅freeOpE A lam i,
          (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ r) (freeOpE A lam j)⁆ =
        (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ (r + 1)) (freeOpE A lam j) by
        rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply],
      ← add_zsmul]
    congr 1; push_cast; ring

private theorem ad_pow_lie_freeOpE_freeOpE [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i j : B) :
    (LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpE A lam i) ^ (-A i j).toNat)
      ⁅freeOpE A lam i, freeOpE A lam j⁆ = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp
  · rw [← LieAlgebra.ad_apply (R := ℚ), ← mul_apply_eq_comp, ← pow_succ]
    refine eq_zero_of_apply_one_of_lie_freeOpF (ad_pow_freeOpE_apply_one A lam i j _) fun k ↦ ?_
    by_cases hki : k = i
    · subst hki
      rw [lie_ad_pow_freeOpE_freeOpF_left A lam hdiag hij]
      have hm : ((-A k j).toNat : ℤ) + A k j = 0 := by have := hoff k j hij; omega
      rw [hm, mul_zero, zero_zsmul]
    · by_cases hkj : k = j
      · subst hkj
        rw [lie_ad_pow_freeOpE_freeOpF_right A lam hij]
        split_ifs with h0
        · have hA0 : A i k = 0 := by have := hoff i k hij; omega
          simp [(hsymm i k).mp hA0]
        · rfl
      · exact lie_ad_pow_freeOpE_freeOpF_ne A lam hki hkj _

/-! ### 2. Lowering Serre Relators and the Defining Kernel -/

/-- The lowering Serre relator `(ad (ι i)) ^ (-A i j).toNat ⁅ι i, ι j⁆` in `FreeAlgebra ℚ B`. -/
noncomputable def serreRelator (A : Matrix B B ℤ) (i j : B) : FreeAlgebra ℚ B :=
  (LieAlgebra.ad ℚ (FreeAlgebra ℚ B) (FreeAlgebra.ι ℚ i) ^ (-A i j).toNat)
    ⁅FreeAlgebra.ι ℚ i, FreeAlgebra.ι ℚ j⁆

private theorem serreRelator_eq_ad_pow (A : Matrix B B ℤ) (i j : B) :
    serreRelator A i j =
      (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ ((-A i j).toNat + 1)) (FreeAlgebra.ι ℚ j) := by
  rw [serreRelator, pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply]

private theorem freeDer_ad_ι_pow_ι [DecidableEq B] (k i j : B) (r : ℕ) :
    freeDer k ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ (r + 1)) (FreeAlgebra.ι ℚ j)) = 0 := by
  rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, freeDer_ad_ι_pow]
  have h1 : freeDer k ⁅FreeAlgebra.ι ℚ i, FreeAlgebra.ι ℚ j⁆ = 0 := by
    change freeDer k (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j -
      FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i) = 0
    rw [map_sub, freeDer_mul, freeDer_mul, freeDer_ι, freeDer_ι]
    split_ifs <;> simp; abel
  rw [h1, map_zero]

private theorem freeWtOp_ad_ι_pow_ι (A : Matrix B B ℤ) (k i j : B) (r : ℕ) :
    freeWtOp A k ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ r) (FreeAlgebra.ι ℚ j)) =
      (((r : ℤ) * A k i + A k j : ℤ) : ℚ) •
        (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ r) (FreeAlgebra.ι ℚ j) := by
  induction r with
  | zero => simpa using freeWtOp_ι A k j
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change freeWtOp A k (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeWtOp_mul, freeWtOp_mul, freeWtOp_ι, ih,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
    change ((A k i : ℚ) • _ + _ • _) - (_ • _ + (A k i : ℚ) • _) =
      _ • (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i)
    rw [← add_smul, ← add_smul, add_comm (((r : ℤ) * A k i + A k j : ℤ) : ℚ) (A k i : ℚ),
      ← smul_sub]
    congr 1; push_cast; ring

private theorem freeOpE_ad_ι_pow_ι_ne [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    {k i j : B} (hki : k ≠ i) (hkj : k ≠ j) (r : ℕ) :
    freeOpE A lam k ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ r) (FreeAlgebra.ι ℚ j)) = 0 := by
  induction r with
  | zero => simp [freeOpE_ι, hkj]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change freeOpE A lam k (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) = 0
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeDer_ι, ih]
    simp only [hki, ↓reduceIte]
    rcases r with _ | r
    · simp [freeDer_ι, hkj]
    · simp [freeDer_ad_ι_pow_ι]

private theorem freeOpE_ad_ι_pow_ι_right [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    {i j : B} (hij : i ≠ j) :
    ∀ r : ℕ,
      freeOpE A lam j ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ (r + 1)) (FreeAlgebra.ι ℚ j)) =
        if r = 0 then (A j i : ℚ) • FreeAlgebra.ι ℚ i else 0
  | 0 => by
    rw [pow_one, LieAlgebra.ad_apply]
    change freeOpE A lam j (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j -
      FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeOpE_ι, freeDer_ι, freeDer_ι]
    simp [hij.symm, freeWtOp_ι]
  | 1 => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change freeOpE A lam j (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeDer_ι, freeDer_ad_ι_pow_ι]
    have h0 := freeOpE_ad_ι_pow_ι_right A lam hij 0
    simp only [Nat.zero_add, ↓reduceIte] at h0
    rw [h0]; simp [hij.symm]
  | r + 2 => by
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change freeOpE A lam j (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeDer_ι, freeDer_ad_ι_pow_ι]
    have hr := freeOpE_ad_ι_pow_ι_right A lam hij (r + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hr
    rw [hr]; simp [hij.symm]

private theorem freeOpE_ad_ι_pow_ι_left [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) {i j : B} (hij : i ≠ j) (r : ℕ) :
    freeOpE A lam i ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ (r + 1)) (FreeAlgebra.ι ℚ j)) =
      -(((r + 1 : ℤ) * ((r : ℤ) + A i j) : ℤ) : ℚ) •
        (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ r) (FreeAlgebra.ι ℚ j) := by
  induction r with
  | zero =>
    rw [pow_one, pow_zero, one_apply_eq_self, LieAlgebra.ad_apply]
    change freeOpE A lam i (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j -
      FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeOpE_ι, freeDer_ι, freeDer_ι, freeWtOp_ι]
    simp [hij]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    set z := (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ (r + 1)) (FreeAlgebra.ι ℚ j)
    set c : ℚ := -(((r + 1 : ℤ) * ((r : ℤ) + A i j) : ℤ) : ℚ)
    set w := (LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ r) (FreeAlgebra.ι ℚ j)
    change freeOpE A lam i (FreeAlgebra.ι ℚ i * z - z * FreeAlgebra.ι ℚ i) = _
    rw [map_sub, freeOpE_mul, freeOpE_mul, freeOpE_ι, freeDer_ι, freeDer_ad_ι_pow_ι,
      freeWtOp_ad_ι_pow_ι, hdiag i, ih]
    simp only [↓reduceIte, one_mul, zero_mul, sub_zero]
    have hlam1 : ((lam i : ℚ) • (1 : T B)) * z = (lam i : ℚ) • z := by
      rw [smul_mul_assoc, one_mul]
    have hlam2 : z * ((lam i : ℚ) • (1 : T B)) = (lam i : ℚ) • z := by
      rw [mul_smul_comm, mul_one]
    have hlie : FreeAlgebra.ι ℚ i * (c • w) - (c • w) * FreeAlgebra.ι ℚ i = c • z := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1; change ⁅FreeAlgebra.ι ℚ i, w⁆ = z
      rw [← LieAlgebra.ad_apply (R := ℚ), ← mul_apply_eq_comp, ← pow_succ']
    rw [hlam1, hlam2]
    calc ((lam i : ℚ) • z + FreeAlgebra.ι ℚ i * (c • w) -
            ((((r + 1 : ℕ) : ℤ) * 2 + A i j : ℤ) : ℚ) • z) -
          ((c • w) * FreeAlgebra.ι ℚ i + (lam i : ℚ) • z)
        = (FreeAlgebra.ι ℚ i * (c • w) - (c • w) * FreeAlgebra.ι ℚ i) -
          ((((r + 1 : ℕ) : ℤ) * 2 + A i j : ℤ) : ℚ) • z := by abel
      _ = c • z - ((((r + 1 : ℕ) : ℤ) * 2 + A i j : ℤ) : ℚ) • z := by rw [hlie]
      _ = _ := by rw [← sub_smul]; congr 1; simp only [c]; push_cast; ring

private theorem freeOpE_serreRelator [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (k : B) {i j : B} (hij : i ≠ j) :
    freeOpE A lam k (serreRelator A i j) = 0 := by
  rw [serreRelator_eq_ad_pow]
  by_cases hki : k = i
  · subst hki; rw [freeOpE_ad_ι_pow_ι_left A lam hdiag hij]
    have hm : ((-A k j).toNat : ℤ) + A k j = 0 := by have := hoff k j hij; omega
    rw [hm, mul_zero, Int.cast_zero, neg_zero, zero_smul]
  · by_cases hkj : k = j
    · subst hkj; rw [freeOpE_ad_ι_pow_ι_right A lam hij]
      split_ifs with h0
      · have hA0 : A i k = 0 := by have := hoff i k hij; omega
        simp [(hsymm i k).mp hA0]
      · rfl
    · exact freeOpE_ad_ι_pow_ι_ne A lam hki hkj _

private theorem freeOpE_ι_pow_ne [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ) {k i : B}
    (hki : k ≠ i) :
    ∀ n : ℕ, freeOpE A lam k (FreeAlgebra.ι ℚ i ^ n) = 0
  | 0 => by simpa using freeOpE_one A lam k
  | n + 1 => by
    rw [pow_succ', freeOpE_mul, freeOpE_ι, freeDer_ι, freeOpE_ι_pow_ne A lam hki n]
    simp [hki]

private theorem freeOpE_ι_pow_self [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (i : B) :
    ∀ n : ℕ, freeOpE A lam i (FreeAlgebra.ι ℚ i ^ (n + 1)) =
      (((n + 1 : ℤ) * ((lam i : ℤ) - n) : ℤ) : ℚ) • FreeAlgebra.ι ℚ i ^ n
  | 0 => by
    rw [pow_one, pow_zero, freeOpE_ι]
    simp
  | n + 1 => by
    rw [pow_succ', freeOpE_mul, freeOpE_ι, freeDer_ι, freeOpE_ι_pow_self A lam hdiag i n,
      freeWtOp_ι_pow, hdiag i]
    simp only [↓reduceIte, smul_mul_assoc, one_mul, mul_smul_comm, ← pow_succ']
    rw [← add_smul, ← sub_smul]
    congr 1; push_cast; ring

private theorem freeOpE_ι_pow_lam_succ [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (k i : B) :
    freeOpE A lam k (FreeAlgebra.ι ℚ i ^ (lam i + 1)) = 0 := by
  by_cases hki : k = i
  · subst hki
    rw [freeOpE_ι_pow_self A lam hdiag k (lam k)]
    simp
  · exact freeOpE_ι_pow_ne A lam hki (lam i + 1)

/-- The defining submodule `K ≤ FreeAlgebra ℚ B` of the integrable highest-weight module of
dominant integral weight `lam : B → ℕ`, generated by two-sided multiples of the lowering Serre
relators `serreRelator A i j` (`i ≠ j`) and left multiples of
`FreeAlgebra.ι ℚ i ^ (lam i + 1)`. -/
noncomputable def hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) : Submodule ℚ (FreeAlgebra ℚ B) :=
  Submodule.span ℚ
    ({x | ∃ (u w : FreeAlgebra ℚ B) (i j : B), i ≠ j ∧ x = u * serreRelator A i j * w} ∪
     {x | ∃ (u : FreeAlgebra ℚ B) (i : B), x = u * FreeAlgebra.ι ℚ i ^ (lam i + 1)})

private theorem mul_serreRelator_mul_mem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) (u w : T B)
    {i j : B} (hij : i ≠ j) : u * serreRelator A i j * w ∈ hwtKernel A lam :=
  Submodule.subset_span (Or.inl ⟨u, w, i, j, hij, rfl⟩)

private theorem mul_ι_pow_mem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) (u : T B) (i : B) :
    u * FreeAlgebra.ι ℚ i ^ (lam i + 1) ∈ hwtKernel A lam :=
  Submodule.subset_span (Or.inr ⟨u, i, rfl⟩)

private theorem freeOpF_mem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) (k : B) :
    hwtKernel A lam ≤ (hwtKernel A lam).comap (freeOpF k) := by
  rw [hwtKernel, Submodule.span_le]
  rintro x (⟨u, w, i, j, hij, rfl⟩ | ⟨u, i, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_comap, freeOpF, LinearMap.mulLeft_apply, ← mul_assoc]
    exact mul_serreRelator_mul_mem_hwtKernel A lam (FreeAlgebra.ι ℚ k * u) w hij
  · simp only [SetLike.mem_coe, Submodule.mem_comap, freeOpF, LinearMap.mulLeft_apply, ← mul_assoc]
    exact mul_ι_pow_mem_hwtKernel A lam (FreeAlgebra.ι ℚ k * u) i

private theorem freeWtOp_mem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) (k : B) :
    hwtKernel A lam ≤ (hwtKernel A lam).comap (freeWtOp A k) := by
  rw [hwtKernel, Submodule.span_le]
  rintro x (⟨u, w, i, j, hij, rfl⟩ | ⟨u, i, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [freeWtOp_mul, freeWtOp_mul, serreRelator_eq_ad_pow, freeWtOp_ad_ι_pow_ι,
      ← serreRelator_eq_ad_pow, mul_smul_comm, add_mul, smul_mul_assoc]
    exact add_mem (add_mem (mul_serreRelator_mul_mem_hwtKernel A lam _ w hij)
      (Submodule.smul_mem _ _ (mul_serreRelator_mul_mem_hwtKernel A lam u w hij)))
      (mul_serreRelator_mul_mem_hwtKernel A lam u _ hij)
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [freeWtOp_mul, freeWtOp_ι_pow, mul_smul_comm]
    exact add_mem (mul_ι_pow_mem_hwtKernel A lam _ i)
      (Submodule.smul_mem _ _ (mul_ι_pow_mem_hwtKernel A lam u i))

private theorem freeOpH_mem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) (k : B) :
    hwtKernel A lam ≤ (hwtKernel A lam).comap (freeOpH A lam k) := fun _ hx ↦
  sub_mem (Submodule.smul_mem _ _ hx) (freeWtOp_mem_hwtKernel A lam k hx)

private theorem freeOpE_mem_hwtKernel [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (k : B) :
    hwtKernel A lam ≤ (hwtKernel A lam).comap (freeOpE A lam k) := by
  rw [hwtKernel, Submodule.span_le]
  rintro x (⟨u, w, i, j, hij, rfl⟩ | ⟨u, i, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [mul_assoc, freeOpE_mul, freeOpE_mul, freeOpE_serreRelator A lam hdiag hoff hsymm k hij,
      serreRelator_eq_ad_pow, freeDer_ad_ι_pow_ι, freeWtOp_mul, freeWtOp_ad_ι_pow_ι,
      ← serreRelator_eq_ad_pow]
    simp only [zero_mul, zero_add, sub_zero, mul_add, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    refine sub_mem (add_mem (mul_serreRelator_mul_mem_hwtKernel A lam _ w hij)
      (mul_serreRelator_mul_mem_hwtKernel A lam u _ hij)) ?_
    exact add_mem (Submodule.smul_mem _ _ (mul_serreRelator_mul_mem_hwtKernel A lam _ w hij))
      (mul_serreRelator_mul_mem_hwtKernel A lam _ _ hij)
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [freeOpE_mul, freeOpE_ι_pow_lam_succ A lam hdiag k i, mul_zero, add_zero, freeWtOp_ι_pow,
      mul_smul_comm]
    exact sub_mem (mul_ι_pow_mem_hwtKernel A lam _ i)
      (Submodule.smul_mem _ _ (mul_ι_pow_mem_hwtKernel A lam _ i))

private theorem one_notMem_hwtKernel (A : Matrix B B ℤ) (lam : B → ℕ) :
    (1 : FreeAlgebra ℚ B) ∉ hwtKernel A lam := by
  let aug : T B →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ (fun _ : B ↦ (0 : ℚ))
  have hι : ∀ i : B, aug (FreeAlgebra.ι ℚ i) = 0 := FreeAlgebra.lift_ι_apply _
  have hrel : ∀ i j : B, aug (serreRelator A i j) = 0 := fun i j ↦ by
    rw [serreRelator_eq_ad_pow]; generalize (-A i j).toNat + 1 = r
    induction r with
    | zero => exact hι j
    | succ r _ =>
      rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      change aug (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) = 0
      rw [map_sub, map_mul, map_mul, hι, zero_mul, mul_zero, sub_self]
  have hle : hwtKernel A lam ≤ LinearMap.ker aug.toLinearMap := by
    rw [hwtKernel, Submodule.span_le]
    rintro x (⟨u, w, i, j, _, rfl⟩ | ⟨u, i, rfl⟩)
    · simp [hrel]
    · simp [hι]
  intro h1
  have h0 : aug 1 = 0 := hle h1
  rw [map_one] at h0; exact one_ne_zero h0

/-! ### 3. The Quotient Module, Operators, and Local Nilpotence -/

/-- The carrier of the integrable highest-weight `Matrix.ToLieAlgebra ℚ A`-module of dominant
integral highest weight `lam : B → ℕ`. -/
abbrev hwtSpace (A : Matrix B B ℤ) (lam : B → ℕ) : Type u :=
  FreeAlgebra ℚ B ⧸ hwtKernel A lam

/-- The highest-weight generator `v_lam = 1 mod hwtKernel A lam` of `hwtSpace A lam`. -/
noncomputable def hwtGen (A : Matrix B B ℤ) (lam : B → ℕ) : hwtSpace A lam :=
  (hwtKernel A lam).mkQ 1

/-- The highest-weight generator is nonzero (even when `B` is empty or `lam = 0`). -/
theorem hwtGen_ne_zero (A : Matrix B B ℤ) (lam : B → ℕ) : hwtGen A lam ≠ 0 := by
  rw [hwtGen, Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  exact one_notMem_hwtKernel A lam

/-- The lowering operator `F_i` on `hwtSpace A lam`. -/
noncomputable def hwtF (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    Module.End ℚ (hwtSpace A lam) :=
  (hwtKernel A lam).mapQ (hwtKernel A lam) (freeOpF i) (freeOpF_mem_hwtKernel A lam i)

/-- The Cartan operator `H_i` on `hwtSpace A lam`. -/
noncomputable def hwtH (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    Module.End ℚ (hwtSpace A lam) :=
  (hwtKernel A lam).mapQ (hwtKernel A lam) (freeOpH A lam i) (freeOpH_mem_hwtKernel A lam i)

/-- The raising operator `E_i` on `hwtSpace A lam`. -/
noncomputable def hwtE (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) : Module.End ℚ (hwtSpace A lam) :=
  let _ := Classical.decEq B
  (hwtKernel A lam).mapQ (hwtKernel A lam) (freeOpE A lam i)
    (freeOpE_mem_hwtKernel A lam hdiag hoff hsymm i)

/-- Action of `hwtF A lam i` on a quotient class `(hwtKernel A lam).mkQ x`. -/
theorem hwtF_mkQ (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) (x : FreeAlgebra ℚ B) :
    hwtF A lam i ((hwtKernel A lam).mkQ x) = (hwtKernel A lam).mkQ (FreeAlgebra.ι ℚ i * x) := by
  rw [hwtF, Submodule.mkQ_apply, Submodule.mapQ_apply]; rfl

private theorem hwtF_pow_mkQ (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) (n : ℕ)
    (x : FreeAlgebra ℚ B) :
    (hwtF A lam i ^ n) ((hwtKernel A lam).mkQ x) =
      (hwtKernel A lam).mkQ (FreeAlgebra.ι ℚ i ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, hwtF_mkQ, pow_succ', mul_assoc]

private theorem hwtH_mkQ (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) (x : FreeAlgebra ℚ B) :
    hwtH A lam i ((hwtKernel A lam).mkQ x) = (hwtKernel A lam).mkQ (freeOpH A lam i x) := by
  rw [hwtH, Submodule.mkQ_apply, Submodule.mapQ_apply]; rfl

private theorem hwtE_mkQ (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) (x : FreeAlgebra ℚ B) :
    let _ := Classical.decEq B
    hwtE A lam hdiag hoff hsymm i ((hwtKernel A lam).mkQ x) =
      (hwtKernel A lam).mkQ (freeOpE A lam i x) := by
  let _ := Classical.decEq B
  rw [hwtE, Submodule.mkQ_apply, Submodule.mapQ_apply]; rfl

/-- Every Cartan generator `H_i` acts on `hwtGen A lam` by the scalar `(lam i : ℚ)`. -/
@[simp]
theorem hwtH_hwtGen (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    hwtH A lam i (hwtGen A lam) = (lam i : ℚ) • hwtGen A lam := by
  rw [hwtGen, hwtH_mkQ, freeOpH_one, map_smul]

/-- Every raising generator `E_i` annihilates `hwtGen A lam`. -/
@[simp]
theorem hwtE_hwtGen (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) :
    hwtE A lam hdiag hoff hsymm i (hwtGen A lam) = 0 := by
  let _ := Classical.decEq B
  rw [hwtGen, hwtE_mkQ, freeOpE_one, map_zero]

/-- The `(lam i + 1)`-st power of the lowering generator `F_i` annihilates `hwtGen A lam`. -/
@[simp]
theorem hwtF_pow_hwtGen (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) :
    (hwtF A lam i ^ (lam i + 1)) (hwtGen A lam) = 0 := by
  rw [hwtGen, hwtF_pow_mkQ, mul_one, ← one_mul (FreeAlgebra.ι ℚ i ^ (lam i + 1)),
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mul_ι_pow_mem_hwtKernel A lam 1 i

private theorem mapQ_ad_pow {K : Submodule ℚ (T B)} {f g : Module.End ℚ (T B)}
    (hf : K ≤ K.comap f) (hg : K ≤ K.comap g) (n : ℕ) (x : T B) :
    ((LieAlgebra.ad ℚ (Module.End ℚ (T B ⧸ K)) (K.mapQ K f hf) ^ n) (K.mapQ K g hg))
      (K.mkQ x) = K.mkQ (((LieAlgebra.ad ℚ (Module.End ℚ (T B)) f ^ n) g) x) := by
  have hmap (y : T B) : K.mapQ K f hf (K.mkQ y) = K.mkQ (f y) := by
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply]; rfl
  induction n generalizing x with
  | zero => rw [pow_zero, one_apply_eq_self, pow_zero, one_apply_eq_self, Submodule.mkQ_apply,
      Submodule.mapQ_apply]; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change K.mapQ K f hf
        (((LieAlgebra.ad ℚ (Module.End ℚ (T B ⧸ K)) (K.mapQ K f hf) ^ n) (K.mapQ K g hg))
          (K.mkQ x)) -
      ((LieAlgebra.ad ℚ (Module.End ℚ (T B ⧸ K)) (K.mapQ K f hf) ^ n) (K.mapQ K g hg))
        (K.mapQ K f hf (K.mkQ x)) = _
    rw [ih x, hmap, hmap, ih (f x), ← map_sub]
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    rfl

private theorem ad_pow_freeOpF_apply (i : B) (a : T B) (n : ℕ) (u : T B) :
    ((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpF i) ^ n) (LinearMap.mulLeft ℚ a)) u =
      ((LieAlgebra.ad ℚ (T B) (FreeAlgebra.ι ℚ i) ^ n) a) * u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change FreeAlgebra.ι ℚ i *
        (((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpF i) ^ n) (LinearMap.mulLeft ℚ a)) u) -
      ((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpF i) ^ n) (LinearMap.mulLeft ℚ a))
        (FreeAlgebra.ι ℚ i * u) = _
    rw [ih u, ih (FreeAlgebra.ι ℚ i * u), pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change _ = (FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i) * u
    rw [sub_mul, mul_assoc, mul_assoc]

private theorem ad_pow_hwtF_eq_zero (A : Matrix B B ℤ) (lam : B → ℕ) (i j : B) :
    (LieAlgebra.ad ℚ (Module.End ℚ (hwtSpace A lam)) (hwtF A lam i) ^ ((-A i j).toNat + 1))
      (hwtF A lam j) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply, lie_self, map_zero]
  · apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have hmap := mapQ_ad_pow (freeOpF_mem_hwtKernel A lam i) (freeOpF_mem_hwtKernel A lam j)
      ((-A i j).toNat + 1) x
    change ((LieAlgebra.ad ℚ (Module.End ℚ (hwtSpace A lam)) (hwtF A lam i) ^
      ((-A i j).toNat + 1)) (hwtF A lam j)) ((hwtKernel A lam).mkQ x) = 0
    rw [hwtF, hwtF, hmap]
    have had := ad_pow_freeOpF_apply i (FreeAlgebra.ι ℚ j) ((-A i j).toNat + 1) x
    change (hwtKernel A lam).mkQ
      (((LieAlgebra.ad ℚ (Module.End ℚ (T B)) (freeOpF i) ^ ((-A i j).toNat + 1))
        (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j))) x) = 0
    rw [had, ← serreRelator_eq_ad_pow, ← one_mul (serreRelator A i j), Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact mul_serreRelator_mul_mem_hwtKernel A lam 1 x hij

/-- The operators `(hwtH A lam, hwtE A lam ..., hwtF A lam)` form a Serre system for `A` in
`Module.End ℚ (hwtSpace A lam)`. -/
theorem isSerreSystem_hwt (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) :
    TauCeti.IsSerreSystem ℚ A (hwtH A lam) (hwtE A lam hdiag hoff hsymm) (hwtF A lam) where
  lie_H_H i j := by
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have h := LinearMap.congr_fun (lie_freeOpH_freeOpH A lam i j) x
    change hwtH A lam i (hwtH A lam j ((hwtKernel A lam).mkQ x)) -
      hwtH A lam j (hwtH A lam i ((hwtKernel A lam).mkQ x)) = 0
    rw [hwtH_mkQ, hwtH_mkQ, hwtH_mkQ, hwtH_mkQ, ← map_sub]
    exact (congrArg (hwtKernel A lam).mkQ h).trans (map_zero _)
  lie_E_F_self i := by
    let _ := Classical.decEq B
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have h := LinearMap.congr_fun (lie_freeOpE_freeOpF A lam i i) x
    simp only [↓reduceIte] at h
    change hwtE A lam hdiag hoff hsymm i (hwtF A lam i ((hwtKernel A lam).mkQ x)) -
      hwtF A lam i (hwtE A lam hdiag hoff hsymm i ((hwtKernel A lam).mkQ x)) =
        hwtH A lam i ((hwtKernel A lam).mkQ x)
    rw [hwtF_mkQ, hwtE_mkQ, hwtE_mkQ, hwtF_mkQ, hwtH_mkQ, ← map_sub]
    exact congrArg (hwtKernel A lam).mkQ h
  lie_E_F_of_ne i j hij := by
    let _ := Classical.decEq B
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have h := LinearMap.congr_fun (lie_freeOpE_freeOpF A lam i j) x
    simp only [hij, ↓reduceIte] at h
    change hwtE A lam hdiag hoff hsymm i (hwtF A lam j ((hwtKernel A lam).mkQ x)) -
      hwtF A lam j (hwtE A lam hdiag hoff hsymm i ((hwtKernel A lam).mkQ x)) = 0
    rw [hwtF_mkQ, hwtE_mkQ, hwtE_mkQ, hwtF_mkQ, ← map_sub]
    exact (congrArg (hwtKernel A lam).mkQ h).trans (map_zero _)
  lie_H_E i j := by
    let _ := Classical.decEq B
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have h := LinearMap.congr_fun (lie_freeOpH_freeOpE A lam i j) x
    change hwtH A lam i (hwtE A lam hdiag hoff hsymm j ((hwtKernel A lam).mkQ x)) -
      hwtE A lam hdiag hoff hsymm j (hwtH A lam i ((hwtKernel A lam).mkQ x)) =
      A i j • hwtE A lam hdiag hoff hsymm j ((hwtKernel A lam).mkQ x)
    rw [hwtE_mkQ, hwtH_mkQ, hwtH_mkQ, hwtE_mkQ, ← map_sub, ← map_zsmul]
    exact congrArg (hwtKernel A lam).mkQ h
  lie_H_F i j := by
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    have h := LinearMap.congr_fun (lie_freeOpH_freeOpF A lam i j) x
    change hwtH A lam i (hwtF A lam j ((hwtKernel A lam).mkQ x)) -
      hwtF A lam j (hwtH A lam i ((hwtKernel A lam).mkQ x)) =
      -(A i j • hwtF A lam j ((hwtKernel A lam).mkQ x))
    rw [hwtF_mkQ, hwtH_mkQ, hwtH_mkQ, hwtF_mkQ, ← map_sub, ← map_zsmul, ← map_neg]
    exact congrArg (hwtKernel A lam).mkQ h
  ad_pow_lie_E_E i j := by
    let _ := Classical.decEq B
    apply LinearMap.ext; intro v; obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    rw [← LieAlgebra.ad_apply (R := ℚ), ← mul_apply_eq_comp, ← pow_succ]
    change ((LieAlgebra.ad ℚ (Module.End ℚ (hwtSpace A lam)) (hwtE A lam hdiag hoff hsymm i) ^
        ((-A i j).toNat + 1)) (hwtE A lam hdiag hoff hsymm j)) ((hwtKernel A lam).mkQ x) = 0
    rw [hwtE, hwtE, mapQ_ad_pow, pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply,
      ad_pow_lie_freeOpE_freeOpE A lam hdiag hoff hsymm i j, LinearMap.zero_apply, map_zero]
  ad_pow_lie_F_F i j := by
    rw [← LieAlgebra.ad_apply (R := ℚ), ← mul_apply_eq_comp, ← pow_succ]
    exact ad_pow_hwtF_eq_zero A lam i j

private theorem freeOpE_monom_mem_span_lt [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (i : B) (w : List B) :
    freeOpE A lam i (monom w) ∈
      Submodule.span ℚ {x : T B | ∃ u : List B, u.length < w.length ∧ x = monom u} := by
  induction w with
  | nil => simp [monom, freeOpE_one]
  | cons j w ih =>
    rw [freeOpE_monom]
    simp only [freeOpEWord]
    rw [← freeOpE_monom]
    refine add_mem ?_ ?_
    · split_ifs
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, Nat.lt_succ_self _, rfl⟩)
      · exact zero_mem _
    · have hmul :
          (Submodule.span ℚ {x : T B | ∃ u : List B, u.length < w.length ∧ x = monom u}).map
            (LinearMap.mulLeft ℚ (FreeAlgebra.ι ℚ j)) ≤
          Submodule.span ℚ {x : T B | ∃ u : List B, u.length < (j :: w).length ∧ x = monom u} := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨j :: u, Nat.succ_lt_succ hu, (monom_cons j u).symm⟩
      exact hmul (Submodule.mem_map_of_mem ih)

private theorem freeOpE_pow_monom_eq_zero [DecidableEq B] (A : Matrix B B ℤ) (lam : B → ℕ)
    (i : B) :
    ∀ (n : ℕ) (w : List B), w.length < n → (freeOpE A lam i ^ n) (monom w) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, hw => by
    rw [pow_succ, mul_apply_eq_comp]
    have hle : Submodule.span ℚ {x : T B | ∃ u : List B, u.length < w.length ∧ x = monom u} ≤
        LinearMap.ker (freeOpE A lam i ^ n) := by
      rw [Submodule.span_le]
      rintro _ ⟨u, hu, rfl⟩
      exact freeOpE_pow_monom_eq_zero A lam i n u (by omega)
    exact hle (freeOpE_monom_mem_span_lt A lam i w)

private theorem pow_max_eq_zero_of_eq_zero {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Module.End ℚ M) {a b : M} {n₁ n₂ : ℕ}
    (h₁ : (f ^ n₁) a = 0) (h₂ : (f ^ n₂) b = 0) :
    (f ^ max n₁ n₂) (a + b) = 0 := by
  rw [map_add,
    show (f ^ max n₁ n₂) a = 0 by
      rw [← Nat.sub_add_cancel (le_max_left n₁ n₂), pow_add, mul_apply_eq_comp, h₁, map_zero],
    show (f ^ max n₁ n₂) b = 0 by
      rw [← Nat.sub_add_cancel (le_max_right n₁ n₂), pow_add, mul_apply_eq_comp, h₂, map_zero],
    add_zero]

private theorem freeAlgebra_induction_monom {P : T B → Prop} (x : T B)
    (hmon : ∀ w : FreeMonoid B, P (monom w.toList)) (hzero : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℚ) a, P a → P (c • a)) :
    P x := by
  have hmem : x ∈ Submodule.span ℚ (Set.range (FreeAlgebra.basisFreeMonoid ℚ B)) := by
    rw [(FreeAlgebra.basisFreeMonoid ℚ B).span_eq]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [freeBasis_apply_eq]
    exact hmon w
  | zero => exact hzero
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsmul c a ha

/-- Every raising operator `hwtE ... i` acts locally nilpotently on `hwtSpace A lam`. -/
theorem exists_hwtE_pow_apply_eq_zero (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) (v : hwtSpace A lam) :
    ∃ n : ℕ, (hwtE A lam hdiag hoff hsymm i ^ n) v = 0 := by
  let _ := Classical.decEq B
  obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
  have hx : ∃ n : ℕ, (freeOpE A lam i ^ n) x = 0 := by
    refine freeAlgebra_induction_monom
      (P := fun y ↦ ∃ n : ℕ, (freeOpE A lam i ^ n) y = 0) x
      (fun w ↦ ⟨w.toList.length + 1,
        freeOpE_pow_monom_eq_zero A lam i _ w.toList (Nat.lt_succ_self _)⟩)
      ⟨0, by simp⟩ ?_ (fun c a ⟨n, hn⟩ ↦ ⟨n, by rw [map_smul, hn, smul_zero]⟩)
    rintro a b ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    exact ⟨max n₁ n₂, pow_max_eq_zero_of_eq_zero (freeOpE A lam i) h₁ h₂⟩
  obtain ⟨n, hn⟩ := hx
  have hpow : ∀ m y, (hwtE A lam hdiag hoff hsymm i ^ m) ((hwtKernel A lam).mkQ y) =
      (hwtKernel A lam).mkQ ((freeOpE A lam i ^ m) y) := fun m ↦ by
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y; rw [pow_succ', mul_apply_eq_comp, ih, hwtE_mkQ, pow_succ', mul_apply_eq_comp]
  exact ⟨n, by rw [hpow, hn, map_zero]⟩

private theorem pow_add_apply_eq_zero_of_ad_pow {V : Type*} [AddCommGroup V] [Module ℚ V]
    {x : Module.End ℚ V} :
    ∀ (M : ℕ) (y : Module.End ℚ V),
      (LieAlgebra.ad ℚ (Module.End ℚ V) x ^ M) y = 0 →
      ∀ (N : ℕ) (v : V), (x ^ N) v = 0 → (x ^ (M + N)) (y v) = 0
  | 0, y, hy, _, _, _ => by
    simp only [pow_zero, one_apply_eq_self] at hy; simp [hy]
  | M + 1, y, hy, N, v, hv => by
    induction N generalizing v with
    | zero => simp only [pow_zero, one_apply_eq_self] at hv; simp [hv]
    | succ N ihN =>
      have hcomm : x (y v) = y (x v) + ⁅x, y⁆ v := by
        change x (y v) = y (x v) + (x (y v) - y (x v)); abel
      have hpow : (x ^ (M + 1 + (N + 1))) (y v) = (x ^ (M + 1 + N)) (x (y v)) := by
        rw [show M + 1 + (N + 1) = (M + 1 + N) + 1 by omega, pow_succ, mul_apply_eq_comp]
      rw [hpow, hcomm, map_add]
      have h1 : (x ^ (M + 1 + N)) (y (x v)) = 0 :=
        ihN (x v) (by rwa [pow_succ, mul_apply_eq_comp] at hv)
      have h2 : (x ^ (M + 1 + N)) (⁅x, y⁆ v) = 0 := by
        rw [show M + 1 + N = M + (N + 1) by omega]
        apply pow_add_apply_eq_zero_of_ad_pow M ⁅x, y⁆ _ (N + 1) v hv
        rwa [pow_succ, mul_apply_eq_comp, LieAlgebra.ad_apply] at hy
      rw [h1, h2, add_zero]

/-- Every lowering operator `hwtF A lam i` acts locally nilpotently on `hwtSpace A lam`. -/
theorem exists_hwtF_pow_apply_eq_zero (A : Matrix B B ℤ) (lam : B → ℕ) (i : B)
    (v : hwtSpace A lam) :
    ∃ n : ℕ, (hwtF A lam i ^ n) v = 0 := by
  obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
  refine freeAlgebra_induction_monom
    (P := fun y ↦ ∃ n : ℕ, (hwtF A lam i ^ n) ((hwtKernel A lam).mkQ y) = 0) x
    (fun w ↦ ?_) ⟨0, by simp⟩ ?_
    (fun c a ⟨n, hn⟩ ↦ ⟨n, by rw [map_smul, map_smul, hn, smul_zero]⟩)
  · induction w.toList with
    | nil => exact ⟨lam i + 1, hwtF_pow_hwtGen A lam i⟩
    | cons j w ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨(-A i j).toNat + 1 + N, ?_⟩
      rw [monom_cons, ← hwtF_mkQ]
      exact pow_add_apply_eq_zero_of_ad_pow _ (hwtF A lam j) (ad_pow_hwtF_eq_zero A lam i j) N _ hN
  · rintro a b ⟨n₁, h₁⟩ ⟨n₂, h₂⟩
    exact ⟨max n₁ n₂, by rw [map_add]; exact pow_max_eq_zero_of_eq_zero (hwtF A lam i) h₁ h₂⟩

/-! ### 4. Multidegree Grading on `hwtSpace A lam` -/

private noncomputable def freeDeg (β : B →₀ ℕ) : Submodule ℚ (T B) :=
  Submodule.span ℚ {x : T B | ∃ w : List B, wordDeg w = β ∧ x = monom w}

private noncomputable def freeProj [DecidableEq (B →₀ ℕ)] (β : B →₀ ℕ) : Module.End ℚ (T B) :=
  (FreeAlgebra.basisFreeMonoid ℚ B).constr ℚ fun w ↦
    if wordDeg w.toList = β then FreeAlgebra.basisFreeMonoid ℚ B w else 0

private theorem freeProj_monom [DecidableEq (B →₀ ℕ)] (β : B →₀ ℕ) (w : List B) :
    freeProj β (monom w) = if wordDeg w = β then monom w else 0 := by
  rw [← freeBasis_ofList w, freeProj, Module.Basis.constr_basis, FreeMonoid.toList_ofList,
    freeBasis_ofList]

private theorem freeProj_apply_mem_freeDeg [DecidableEq (B →₀ ℕ)] (β : B →₀ ℕ) (x : T B) :
    freeProj β x ∈ freeDeg β := by
  refine freeAlgebra_induction_monom (P := fun y ↦ freeProj β y ∈ freeDeg β) x (fun w ↦ ?_)
    (by simp) (fun a b ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun c a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha)
  rw [freeProj_monom]
  split_ifs with h
  · exact Submodule.subset_span ⟨w.toList, h, rfl⟩
  · exact zero_mem _

private theorem freeProj_apply_of_mem_freeDeg [DecidableEq (B →₀ ℕ)] {β : B →₀ ℕ} {x : T B}
    (hx : x ∈ freeDeg β) :
    freeProj β x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; simp only [freeProj_monom, hw, ↓reduceIte]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz]
  | smul c y _ hy => rw [map_smul, hy]

private theorem freeProj_apply_of_mem_freeDeg_ne [DecidableEq (B →₀ ℕ)] {β γ : B →₀ ℕ}
    (h : γ ≠ β) {x : T B} (hx : x ∈ freeDeg γ) : freeProj β x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; simp only [freeProj_monom, hw, h, ↓reduceIte]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

private theorem mul_mem_freeDeg {α β : B →₀ ℕ} {a b : T B}
    (ha : a ∈ freeDeg α) (hb : b ∈ freeDeg β) : a * b ∈ freeDeg (α + β) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      rw [← monom_append]; exact Submodule.subset_span ⟨u ++ w, wordDeg_append u w, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

private theorem ι_mem_freeDeg (i : B) :
    FreeAlgebra.ι ℚ i ∈ freeDeg (Finsupp.single i 1) :=
  Submodule.subset_span ⟨[i], by simp [wordDeg], by simp [monom]⟩

private theorem ι_pow_mem_freeDeg (i : B) (n : ℕ) :
    FreeAlgebra.ι ℚ i ^ n ∈ freeDeg (Finsupp.single i n) := by
  induction n with
  | zero =>
    rw [pow_zero, Finsupp.single_zero]
    exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', show n + 1 = 1 + n by omega, Finsupp.single_add]
    exact mul_mem_freeDeg (ι_mem_freeDeg i) ih

private theorem serreRelator_mem_freeDeg (A : Matrix B B ℤ) (i j : B) :
    serreRelator A i j ∈ freeDeg (Finsupp.single i ((-A i j).toNat + 1) + Finsupp.single j 1) := by
  rw [serreRelator_eq_ad_pow]; generalize (-A i j).toNat + 1 = r
  induction r with
  | zero => simpa using ι_mem_freeDeg j
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
    change FreeAlgebra.ι ℚ i * _ - _ * FreeAlgebra.ι ℚ i ∈ _
    have h1 : Finsupp.single i 1 + (Finsupp.single i r + Finsupp.single j 1) =
        Finsupp.single i (r + 1) + Finsupp.single j 1 := by
      rw [← add_assoc, ← Finsupp.single_add, add_comm 1 r]
    have h2 : (Finsupp.single i r + Finsupp.single j 1) + Finsupp.single i 1 =
        Finsupp.single i (r + 1) + Finsupp.single j 1 := by
      rw [add_right_comm, ← Finsupp.single_add]
    exact sub_mem (h1 ▸ mul_mem_freeDeg (ι_mem_freeDeg i) ih)
      (h2 ▸ mul_mem_freeDeg ih (ι_mem_freeDeg i))

private theorem exists_finset_sum_freeProj [DecidableEq (B →₀ ℕ)] (x : T B) :
    ∃ S : Finset (B →₀ ℕ), ∑ β ∈ S, freeProj β x = x := by
  refine freeAlgebra_induction_monom
    (P := fun y ↦ ∃ S : Finset (B →₀ ℕ), ∑ β ∈ S, freeProj β y = y) x
    (fun w ↦ ⟨{wordDeg w.toList}, by simp [freeProj_monom]⟩)
    ⟨∅, by simp⟩ ?_ (fun c a ⟨S, hS⟩ ↦ ⟨S, by simp [← Finset.smul_sum, hS]⟩)
  rintro a b ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  have extend (y : T B) (S₁ S₂ : Finset (B →₀ ℕ)) (h : ∑ β ∈ S₁, freeProj β y = y) :
      ∑ β ∈ S₁ ∪ S₂, freeProj β y = y := by
    refine (Finset.sum_subset Finset.subset_union_left fun β _ hnot ↦ ?_).symm.trans h
    rw [← h, map_sum]
    exact Finset.sum_eq_zero fun γ hγ ↦
      freeProj_apply_of_mem_freeDeg_ne (by rintro rfl; exact hnot hγ)
        (freeProj_apply_mem_freeDeg γ y)
  refine ⟨S₁ ∪ S₂, ?_⟩
  simp only [map_add, Finset.sum_add_distrib]
  rw [extend a S₁ S₂ h₁, Finset.union_comm, extend b S₂ S₁ h₂]

private theorem freeProj_mem_hwtKernel [DecidableEq (B →₀ ℕ)] (A : Matrix B B ℤ) (lam : B → ℕ)
    (β : B →₀ ℕ) :
    hwtKernel A lam ≤ (hwtKernel A lam).comap (freeProj β) := by
  rw [hwtKernel, Submodule.span_le]
  rintro x (⟨u, w, i, j, hij, rfl⟩ | ⟨u, i, rfl⟩)
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    obtain ⟨Su, hu⟩ := exists_finset_sum_freeProj u
    obtain ⟨Sw, hw⟩ := exists_finset_sum_freeProj w
    rw [← hu, ← hw, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun γ _ ↦ ?_
    have hmem : freeProj α u * serreRelator A i j * freeProj γ w ∈
        freeDeg (α + (Finsupp.single i ((-A i j).toNat + 1) + Finsupp.single j 1) + γ) :=
      mul_mem_freeDeg (mul_mem_freeDeg (freeProj_apply_mem_freeDeg α u)
        (serreRelator_mem_freeDeg A i j)) (freeProj_apply_mem_freeDeg γ w)
    by_cases hEq : α + (Finsupp.single i ((-A i j).toNat + 1) + Finsupp.single j 1) + γ = β
    · rw [hEq] at hmem; rw [freeProj_apply_of_mem_freeDeg hmem]
      exact mul_serreRelator_mul_mem_hwtKernel A lam _ _ hij
    · rw [freeProj_apply_of_mem_freeDeg_ne hEq hmem]; exact zero_mem _
  · simp only [SetLike.mem_coe, Submodule.mem_comap]
    obtain ⟨Su, hu⟩ := exists_finset_sum_freeProj u
    rw [← hu, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    have hmem : freeProj α u * FreeAlgebra.ι ℚ i ^ (lam i + 1) ∈
        freeDeg (α + Finsupp.single i (lam i + 1)) :=
      mul_mem_freeDeg (freeProj_apply_mem_freeDeg α u) (ι_pow_mem_freeDeg i (lam i + 1))
    by_cases hEq : α + Finsupp.single i (lam i + 1) = β
    · rw [hEq] at hmem; rw [freeProj_apply_of_mem_freeDeg hmem]
      exact mul_ι_pow_mem_hwtKernel A lam _ i
    · rw [freeProj_apply_of_mem_freeDeg_ne hEq hmem]; exact zero_mem _

/-- The `β`-multidegree graded component of `hwtSpace A lam`, spanned by the images of words of
content `β : B →₀ ℕ`. -/
noncomputable def hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ) (β : B →₀ ℕ) :
    Submodule ℚ (hwtSpace A lam) :=
  (freeDeg β).map (hwtKernel A lam).mkQ

/-- The canonical projection of `hwtSpace A lam` onto its `β`-multidegree component
`hwtDeg A lam β`. -/
noncomputable def hwtProj (A : Matrix B B ℤ) (lam : B → ℕ) (β : B →₀ ℕ) :
    Module.End ℚ (hwtSpace A lam) :=
  let _ := Classical.decEq (B →₀ ℕ)
  (hwtKernel A lam).mapQ (hwtKernel A lam) (freeProj β) (freeProj_mem_hwtKernel A lam β)

private theorem hwtProj_mkQ (A : Matrix B B ℤ) (lam : B → ℕ) (β : B →₀ ℕ)
    (x : FreeAlgebra ℚ B) :
    let _ := Classical.decEq (B →₀ ℕ)
    hwtProj A lam β ((hwtKernel A lam).mkQ x) = (hwtKernel A lam).mkQ (freeProj β x) := by
  let _ := Classical.decEq (B →₀ ℕ)
  rw [hwtProj, Submodule.mkQ_apply, Submodule.mapQ_apply]; rfl

/-- `hwtProj A lam β` lands in `hwtDeg A lam β`. -/
theorem hwtProj_apply_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ) (β : B →₀ ℕ)
    (v : hwtSpace A lam) :
    hwtProj A lam β v ∈ hwtDeg A lam β := by
  let _ := Classical.decEq (B →₀ ℕ)
  obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
  rw [hwtProj_mkQ]
  exact Submodule.mem_map_of_mem (freeProj_apply_mem_freeDeg β x)

/-- `hwtProj A lam β` fixes every element of `hwtDeg A lam β`. -/
theorem hwtProj_apply_of_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ) {β : B →₀ ℕ}
    {v : hwtSpace A lam} (hv : v ∈ hwtDeg A lam β) : hwtProj A lam β v = v := by
  let _ := Classical.decEq (B →₀ ℕ)
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtProj_mkQ, freeProj_apply_of_mem_freeDeg hx]

/-- `hwtProj A lam β` annihilates every element of `hwtDeg A lam γ` for `γ ≠ β`. -/
theorem hwtProj_apply_of_mem_hwtDeg_ne (A : Matrix B B ℤ) (lam : B → ℕ) {β γ : B →₀ ℕ}
    (h : γ ≠ β) {v : hwtSpace A lam} (hv : v ∈ hwtDeg A lam γ) : hwtProj A lam β v = 0 := by
  let _ := Classical.decEq (B →₀ ℕ)
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtProj_mkQ, freeProj_apply_of_mem_freeDeg_ne h hx, map_zero]

/-- The highest-weight generator lies in degree `0`. -/
theorem hwtGen_mem_hwtDeg_zero (A : Matrix B B ℤ) (lam : B → ℕ) :
    hwtGen A lam ∈ hwtDeg A lam 0 :=
  Submodule.mem_map_of_mem (Submodule.subset_span ⟨[], rfl, rfl⟩)

/-- The degree-`0` component of `hwtSpace A lam` is the line spanned by `hwtGen A lam`. -/
theorem hwtDeg_zero_eq_span (A : Matrix B B ℤ) (lam : B → ℕ) :
    hwtDeg A lam 0 = ℚ ∙ hwtGen A lam := by
  have hfree0 : freeDeg (B := B) 0 = ℚ ∙ (1 : T B) := by
    rw [freeDeg]; congr 1; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩; rw [(wordDeg_eq_zero_iff w).mp hw]; rfl
    · rintro rfl; exact ⟨[], rfl, rfl⟩
  rw [hwtDeg, hfree0, Submodule.map_span, Set.image_singleton, hwtGen]

/-- `hwtSpace A lam` decomposes internally as the direct sum of its multidegree components
`hwtDeg A lam`. -/
theorem isInternal_hwtDeg [DecidableEq (B →₀ ℕ)] (A : Matrix B B ℤ) (lam : B → ℕ) :
    DirectSum.IsInternal (hwtDeg A lam) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]; intro β; rw [Submodule.disjoint_def]; intro v hv1 hv2
    have hle : (⨆ (γ : B →₀ ℕ) (_ : γ ≠ β), hwtDeg A lam γ) ≤ LinearMap.ker (hwtProj A lam β) :=
      iSup₂_le fun _ hγ _ hw ↦ hwtProj_apply_of_mem_hwtDeg_ne A lam hγ hw
    exact (hwtProj_apply_of_mem_hwtDeg A lam hv1).symm.trans (hle hv2)
  · rw [eq_top_iff]; intro v _
    obtain ⟨x, rfl⟩ := (hwtKernel A lam).mkQ_surjective v
    obtain ⟨S, hS⟩ := exists_finset_sum_freeProj x
    rw [← hS, map_sum]
    exact Submodule.sum_mem _ fun β _ ↦
      Submodule.mem_iSup_of_mem β (Submodule.mem_map_of_mem (freeProj_apply_mem_freeDeg β x))

/-- On `hwtDeg A lam β`, the Cartan operator `hwtH A lam i` acts by the integer scalar
`lam i - ∑ j, β j * A i j`. -/
theorem hwtH_apply_of_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) {β : B →₀ ℕ}
    {v : hwtSpace A lam} (hv : v ∈ hwtDeg A lam β) :
    hwtH A lam i v = (((lam i : ℤ) - β.sum fun j n ↦ (n : ℤ) * A i j : ℤ) : ℚ) • v := by
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtH_mkQ, ← map_smul]; congr 1
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl, rfl⟩ := hy; rw [freeOpH_monom, wordWeight_eq_sum_wordDeg]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, smul_add]
  | smul c y _ hy => rw [map_smul, hy, smul_comm]

/-- `hwtF A lam i` raises multidegree by `Finsupp.single i 1`. -/
theorem hwtF_apply_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ) (i : B) {β : B →₀ ℕ}
    {v : hwtSpace A lam} (hv : v ∈ hwtDeg A lam β) :
    hwtF A lam i v ∈ hwtDeg A lam (β + Finsupp.single i 1) := by
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtF_mkQ, add_comm]
  exact Submodule.mem_map_of_mem (mul_mem_freeDeg (ι_mem_freeDeg i) hx)

private theorem freeOpE_monom_mem_freeDeg (hdec : DecidableEq B) (A : Matrix B B ℤ) (lam : B → ℕ)
    (i : B) (w : List B) :
    @freeOpE B hdec A lam i (monom w) ∈ freeDeg (wordDeg w - Finsupp.single i 1) ∧
      (wordDeg w i = 0 → @freeOpE B hdec A lam i (monom w) = 0) := by
  let _ := hdec
  induction w with
  | nil => simp [monom, freeOpE_one]
  | cons j w ih =>
    rw [freeOpE_monom]
    simp only [freeOpEWord]
    rw [← freeOpE_monom, wordDeg_cons]
    by_cases hij : i = j
    · subst hij
      have hsub : Finsupp.single i 1 + wordDeg w - Finsupp.single i 1 = wordDeg w := by
        ext k; simp
      have hne0 : (Finsupp.single i 1 + wordDeg w : B →₀ ℕ) i ≠ 0 := by simp
      refine ⟨?_, fun h ↦ absurd h hne0⟩
      rw [hsub]; simp only [↓reduceIte]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl, rfl⟩)) ?_
      by_cases hw0 : wordDeg w i = 0
      · rw [ih.2 hw0, mul_zero]; exact zero_mem _
      · have hre : Finsupp.single i 1 + (wordDeg w - Finsupp.single i 1) = wordDeg w := by
          ext k; by_cases hk : k = i
          · subst hk; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [hk]
        exact hre ▸ mul_mem_freeDeg (ι_mem_freeDeg i) ih.1
    · simp only [hij, ↓reduceIte, zero_add]
      have hcoord : (Finsupp.single j 1 + wordDeg w : B →₀ ℕ) i = wordDeg w i := by
        simp [hij]
      refine ⟨?_, fun h ↦ by rw [hcoord] at h; rw [ih.2 h, mul_zero]⟩
      by_cases hw0 : wordDeg w i = 0
      · rw [ih.2 hw0, mul_zero]; exact zero_mem _
      · have hre : Finsupp.single j 1 + (wordDeg w - Finsupp.single i 1) =
            Finsupp.single j 1 + wordDeg w - Finsupp.single i 1 := by
          ext k; by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hki]
        exact hre ▸ mul_mem_freeDeg (ι_mem_freeDeg j) ih.1

/-- `hwtE ... i` lowers multidegree by `Finsupp.single i 1`. -/
theorem hwtE_apply_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} {v : hwtSpace A lam}
    (hv : v ∈ hwtDeg A lam β) :
    hwtE A lam hdiag hoff hsymm i v ∈ hwtDeg A lam (β - Finsupp.single i 1) := by
  let _ := Classical.decEq B
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtE_mkQ]; refine Submodule.mem_map_of_mem ?_
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy; exact (freeOpE_monom_mem_freeDeg (Classical.decEq B) A lam i w).1
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- `hwtE ... i` annihilates `hwtDeg A lam β` whenever `β i = 0`. -/
theorem hwtE_apply_eq_zero_of_mem_hwtDeg (A : Matrix B B ℤ) (lam : B → ℕ)
    (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hsymm : ∀ i j, A i j = 0 ↔ A j i = 0) (i : B) {β : B →₀ ℕ} (hβ : β i = 0)
    {v : hwtSpace A lam} (hv : v ∈ hwtDeg A lam β) :
    hwtE A lam hdiag hoff hsymm i v = 0 := by
  let _ := Classical.decEq B
  obtain ⟨x, hx, rfl⟩ := hv
  rw [hwtE_mkQ]
  have hx0 : freeOpE A lam i x = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      exact (freeOpE_monom_mem_freeDeg (Classical.decEq B) A lam i w).2 hβ
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  rw [hx0, map_zero]

/-! ### 5. Non-Vacuity Witness (Rank-One `sl₂`, Highest Weight `2`) -/

example :
    let A : Matrix Unit Unit ℤ := Matrix.of fun _ _ ↦ 2
    let lam : Unit → ℕ := fun _ ↦ 2
    hwtGen A lam ≠ 0 ∧
      hwtH A lam () (hwtGen A lam) = (2 : ℚ) • hwtGen A lam ∧
      (hwtF A lam () ^ 3) (hwtGen A lam) = 0 ∧
      hwtF A lam () (hwtGen A lam) ≠ 0 := by
  intro A lam
  have hdiag : ∀ i : Unit, A i i = 2 := fun _ ↦ rfl
  have hoff : ∀ i j : Unit, i ≠ j → A i j ≤ 0 := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hsymm : ∀ i j : Unit, A i j = 0 ↔ A j i = 0 := fun _ _ ↦ Iff.rfl
  refine ⟨hwtGen_ne_zero A lam, by simp [lam], by simp [lam], fun hF ↦ ?_⟩
  have hsys := isSerreSystem_hwt A lam hdiag hoff hsymm
  have hbr := LinearMap.congr_fun (hsys.lie_E_F_self ()) (hwtGen A lam)
  change hwtE A lam hdiag hoff hsymm () (hwtF A lam () (hwtGen A lam)) -
      hwtF A lam () (hwtE A lam hdiag hoff hsymm () (hwtGen A lam)) =
      hwtH A lam () (hwtGen A lam) at hbr
  simp only [hF, hwtE_hwtGen, map_zero, sub_self, hwtH_hwtGen, lam, Nat.cast_ofNat] at hbr
  have h2 : (2 : ℚ) • hwtGen A lam = 0 := hbr.symm
  exact hwtGen_ne_zero A lam ((smul_eq_zero.mp h2).resolve_left (by norm_num))

end FreeAlgebraOps

end PaperLib.LieModule
