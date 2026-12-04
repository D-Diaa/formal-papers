/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Chekanov–Eliashberg DGA, Augmentations, and Tame-Isomorphism Invariance

This module constructs the combinatorial Chekanov–Eliashberg differential graded algebra over
`ZMod 2` under standard Lean axioms, proves `∂² = 0` and degree `-1`, constructs tame
isomorphisms, graded augmentations, and linearized homology, and establishes tame-isomorphism
invariance of the linearized Poincaré polynomial set.

## Main definitions

- `PaperLib.LowDimTopology.Contact.freeAlgebraDeriv`: universal `ZMod 2`-linear derivation on
  `FreeAlgebra (ZMod 2) ι`.
- `PaperLib.LowDimTopology.Contact.LegendrianDiskComplex`,
  `PaperLib.LowDimTopology.Contact.chekanovDiff`,
  `PaperLib.LowDimTopology.Contact.chekanovGradedPiece`: combinatorial Legendrian disk complex,
  Chekanov–Eliashberg differential, and Maslov-graded homogeneous pieces.
- `PaperLib.LowDimTopology.Contact.ElementaryTameAut`,
  `PaperLib.LowDimTopology.Contact.ChekanovIsTameAlgEquiv`,
  `PaperLib.LowDimTopology.Contact.TameIso`: elementary tame automorphisms and graded tame
  isomorphisms of semi-free differential graded algebras.
- `PaperLib.LowDimTopology.Contact.Augmentation`,
  `PaperLib.LowDimTopology.Contact.chekanovLinearizedDiff`,
  `PaperLib.LowDimTopology.Contact.chekanovLinearizedPoincare`,
  `PaperLib.LowDimTopology.Contact.chekanovPoincareSet`: graded augmentations, linearized
  differential `∂_ε`, linearized Betti dimensions, and the Chekanov invariant `I(A, ∂)`.

## Main results

- `PaperLib.LowDimTopology.Contact.chekanovEliashbergDGA_dSquared_zero`: the Chekanov–Eliashberg
  differential satisfies `∂² = 0` and lowers Maslov degree by `1`.
- `PaperLib.LowDimTopology.Contact.chekanovLinearizedDiff_sq_zero`,
  `PaperLib.LowDimTopology.Contact.chekanovLinearizedPoincare_eq_sub`: the linearized differential
  squares to zero, lowers degree by `1`, and has Betti numbers `dim Z_k - dim B_k`.
- `PaperLib.LowDimTopology.Contact.chekanovPoincareSet_of_tameIso`: invariance of
  `PaperLib.LowDimTopology.Contact.chekanovPoincareSet` under graded tame isomorphisms.

## References

- Yu. Chekanov, *Differential algebra of Legendrian links*, Invent. Math. **150** (2002), no. 3,
  441–483, `doi:10.1007/s002220200212`.
- J. B. Etnyre, *Legendrian and Transversal Knots*, in *Handbook of Knot Theory*, Elsevier B. V.,
  Amsterdam, 2005, pp. 105–185, `doi:10.1016/b978-044451452-3/50004-6`, `arXiv:math/0306256`.
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics,
  vol. 109, Cambridge University Press, Cambridge, 2008, `doi:10.1017/cbo9780511611438`.
-/

namespace PaperLib.LowDimTopology.Contact

open scoped BigOperators

private instance instChekanovFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := rfl
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = (1 + 1 : ZMod 2) • x := (add_smul (1 : ZMod 2) 1 x).symm
    _ = 0 := by rw [h, zero_smul]

/-! ### Part 1: Universal Derivation and Combinatorial Chekanov–Eliashberg DGA -/

private noncomputable def derivDualHom {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) :
    FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2]
      TrivSqZeroExt (FreeAlgebra (ZMod 2) ι) (FreeAlgebra (ZMod 2) ι) :=
  FreeAlgebra.lift (ZMod 2) (fun x ↦
    TrivSqZeroExt.inl (FreeAlgebra.ι (ZMod 2) x) + TrivSqZeroExt.inr (dGen x))

private theorem derivDualHom_fst {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι)
    (a : FreeAlgebra (ZMod 2) ι) :
    (derivDualHom dGen a).fst = a := by
  have hcomp :
      (TrivSqZeroExt.fstHom (ZMod 2) (FreeAlgebra (ZMod 2) ι)
        (FreeAlgebra (ZMod 2) ι)).comp (derivDualHom dGen) =
        AlgHom.id (ZMod 2) (FreeAlgebra (ZMod 2) ι) := by
    apply FreeAlgebra.hom_ext
    ext x
    simp [derivDualHom]
  exact DFunLike.congr_fun hcomp a

public section

/-- Universal `ZMod 2`-linear derivation on `FreeAlgebra (ZMod 2) ι` specified on generators. -/
noncomputable def freeAlgebraDeriv {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) :
    FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] FreeAlgebra (ZMod 2) ι where
  toFun a := (derivDualHom dGen a).snd
  map_add' a b := by simp [map_add]
  map_smul' c a := by simp [map_smul]

/-- `freeAlgebraDeriv` evaluates on a generator `ι x` to `dGen x`. -/
@[simp]
theorem freeAlgebraDeriv_ι {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) (x : ι) :
    freeAlgebraDeriv dGen (FreeAlgebra.ι (ZMod 2) x) = dGen x := by
  simp [freeAlgebraDeriv, derivDualHom]

/-- `freeAlgebraDeriv` vanishes on `1`. -/
@[simp]
theorem freeAlgebraDeriv_one {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) :
    freeAlgebraDeriv dGen 1 = 0 := by
  simp [freeAlgebraDeriv]

/-- `freeAlgebraDeriv` vanishes on scalar multiples of `1`. -/
@[simp]
theorem freeAlgebraDeriv_algebraMap {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι)
    (c : ZMod 2) :
    freeAlgebraDeriv dGen (algebraMap (ZMod 2) (FreeAlgebra (ZMod 2) ι) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, freeAlgebraDeriv_one, smul_zero]

/-- Leibniz rule for `freeAlgebraDeriv`. -/
theorem freeAlgebraDeriv_mul {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι)
    (a b : FreeAlgebra (ZMod 2) ι) :
    freeAlgebraDeriv dGen (a * b) =
      a * freeAlgebraDeriv dGen b + freeAlgebraDeriv dGen a * b := by
  change (derivDualHom dGen (a * b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, derivDualHom_fst, derivDualHom_fst]
  rfl

/-- Uniqueness of derivations on `FreeAlgebra (ZMod 2) ι`: two `ZMod 2`-linear derivations
agreeing on every generator are equal. -/
theorem freeAlgebraDeriv_ext {ι : Type*}
    {D₁ D₂ : FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] FreeAlgebra (ZMod 2) ι}
    (h1 : ∀ a b, D₁ (a * b) = a * D₁ b + D₁ a * b)
    (h2 : ∀ a b, D₂ (a * b) = a * D₂ b + D₂ a * b)
    (hι : ∀ x, D₁ (FreeAlgebra.ι (ZMod 2) x) = D₂ (FreeAlgebra.ι (ZMod 2) x)) :
    D₁ = D₂ := by
  have hD1_one : D₁ 1 = 0 := by
    have h := h1 1 1
    simp only [mul_one, one_mul] at h
    rw [add_self_zmod2] at h
    exact h
  have hD2_one : D₂ 1 = 0 := by
    have h := h2 1 1
    simp only [mul_one, one_mul] at h
    rw [add_self_zmod2] at h
    exact h
  ext a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hD1_one, hD2_one]
  | grade1 x => exact hι x
  | mul a b ha hb => rw [h1, h2, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- In characteristic 2, the square of `freeAlgebraDeriv dGen` is again a derivation. -/
theorem freeAlgebraDeriv_sq_eq {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) :
    freeAlgebraDeriv dGen ∘ₗ freeAlgebraDeriv dGen =
      freeAlgebraDeriv (fun x ↦ freeAlgebraDeriv dGen (dGen x)) := by
  apply freeAlgebraDeriv_ext
  · intro a b
    simp only [LinearMap.comp_apply]
    rw [freeAlgebraDeriv_mul, map_add, freeAlgebraDeriv_mul, freeAlgebraDeriv_mul]
    have hmid :
        freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b +
          freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b = 0 :=
      add_self_zmod2 _
    calc
      a * freeAlgebraDeriv dGen (freeAlgebraDeriv dGen b) +
          freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b +
          (freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b +
            freeAlgebraDeriv dGen (freeAlgebraDeriv dGen a) * b)
          = a * freeAlgebraDeriv dGen (freeAlgebraDeriv dGen b) +
              (freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b +
                freeAlgebraDeriv dGen a * freeAlgebraDeriv dGen b) +
              freeAlgebraDeriv dGen (freeAlgebraDeriv dGen a) * b := by abel
      _ = a * freeAlgebraDeriv dGen (freeAlgebraDeriv dGen b) +
            freeAlgebraDeriv dGen (freeAlgebraDeriv dGen a) * b := by rw [hmid, add_zero]
  · exact freeAlgebraDeriv_mul _
  · intro x
    simp

/-- A characteristic-2 derivation squares to zero on the entire free algebra if and only if
its square vanishes on every generator. -/
theorem freeAlgebraDeriv_sq_eq_zero_iff {ι : Type*} (dGen : ι → FreeAlgebra (ZMod 2) ι) :
    freeAlgebraDeriv dGen ∘ₗ freeAlgebraDeriv dGen = 0 ↔
      ∀ x, freeAlgebraDeriv dGen (dGen x) = 0 := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h (FreeAlgebra.ι (ZMod 2) x)
    simpa using hx
  · intro h
    rw [freeAlgebraDeriv_sq_eq]
    apply freeAlgebraDeriv_ext (freeAlgebraDeriv_mul _)
    · intro a b; simp
    · intro x; simp [h x]

/-- Product of generators along a word `w : List ι` in `FreeAlgebra (ZMod 2) ι`. -/
def chekanovWordProd {ι : Type*} (w : List ι) : FreeAlgebra (ZMod 2) ι :=
  (w.map (FreeAlgebra.ι (ZMod 2))).prod

@[simp]
theorem chekanovWordProd_nil {ι : Type*} :
    chekanovWordProd ([] : List ι) = 1 := by rfl

@[simp]
theorem chekanovWordProd_cons {ι : Type*} (x : ι) (w : List ι) :
    chekanovWordProd (x :: w) = FreeAlgebra.ι (ZMod 2) x * chekanovWordProd w := by rfl

@[simp]
theorem chekanovWordProd_append {ι : Type*} (w₁ w₂ : List ι) :
    chekanovWordProd (w₁ ++ w₂) = chekanovWordProd w₁ * chekanovWordProd w₂ := by
  simp [chekanovWordProd]

/-- Degree of a word `w : List ι` with respect to a generator grading `deg : ι → ZMod m`. -/
def chekanovWordDeg {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (w : List ι) : ZMod m :=
  (w.map deg).sum

@[simp]
theorem chekanovWordDeg_nil {ι : Type*} {m : ℕ} (deg : ι → ZMod m) :
    chekanovWordDeg deg [] = 0 := by rfl

@[simp]
theorem chekanovWordDeg_cons {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (x : ι) (w : List ι) :
    chekanovWordDeg deg (x :: w) = deg x + chekanovWordDeg deg w := by rfl

@[simp]
theorem chekanovWordDeg_append {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (w₁ w₂ : List ι) :
    chekanovWordDeg deg (w₁ ++ w₂) = chekanovWordDeg deg w₁ + chekanovWordDeg deg w₂ := by
  simp [chekanovWordDeg]

@[simp]
theorem chekanovWordDeg_map {ι₁ ι₂ : Type*} {m : ℕ} (f : ι₁ → ι₂) (deg : ι₂ → ZMod m)
    (w : List ι₁) :
    chekanovWordDeg deg (w.map f) = chekanovWordDeg (deg ∘ f) w := by
  induction w with
  | nil => rfl
  | cons x t ih => simp [chekanovWordDeg_cons, ih]

/-- Word obtained by replacing the `i`-th entry of `w₁` with the word `w₂`. -/
def chekanovSpliceWord {ι : Type*} (w₁ : List ι) (i : Fin w₁.length) (w₂ : List ι) : List ι :=
  w₁.take i.1 ++ w₂ ++ w₁.drop (i.1 + 1)

/-- Definitional equation for `chekanovSpliceWord`. -/
theorem chekanovSpliceWord_def {ι : Type*} (w₁ : List ι) (i : Fin w₁.length) (w₂ : List ι) :
    chekanovSpliceWord w₁ i w₂ = w₁.take i.1 ++ w₂ ++ w₁.drop (i.1 + 1) := by rfl

/-- Number of 2-story broken disks `(w₁, i, w₂)` starting at positive corner `x` whose
glued negative boundary word equals `u`. -/
def chekanovBrokenDiskCount {ι : Type*} [DecidableEq ι]
    (disks : ι → Finset (List ι)) (x : ι) (u : List ι) : ℕ :=
  ∑ w₁ ∈ disks x, ∑ i : Fin w₁.length,
    ((disks (w₁[i])).filter (fun w₂ ↦ chekanovSpliceWord w₁ i w₂ = u)).card

/-- Definitional equation for `chekanovBrokenDiskCount`. -/
theorem chekanovBrokenDiskCount_def {ι : Type*} [DecidableEq ι]
    (disks : ι → Finset (List ι)) (x : ι) (u : List ι) :
    chekanovBrokenDiskCount disks x u =
      ∑ w₁ ∈ disks x, ∑ i : Fin w₁.length,
        ((disks (w₁[i])).filter (fun w₂ ↦ chekanovSpliceWord w₁ i w₂ = u)).card := by rfl

/-- Homogeneous degree-`k` submodule of `FreeAlgebra (ZMod 2) ι`. -/
def chekanovGradedPiece {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (k : ZMod m) :
    Submodule (ZMod 2) (FreeAlgebra (ZMod 2) ι) :=
  Submodule.span (ZMod 2) {a | ∃ w : List ι, chekanovWordDeg deg w = k ∧ a = chekanovWordProd w}

/-- Every word product lies in the homogeneous piece of its Maslov degree. -/
theorem chekanovWordProd_mem_gradedPiece {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (w : List ι) :
    chekanovWordProd w ∈ chekanovGradedPiece deg (chekanovWordDeg deg w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

private lemma chekanov_ι_mem_gradedPiece {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (x : ι) :
    FreeAlgebra.ι (ZMod 2) x ∈ chekanovGradedPiece deg (deg x) := by
  have h := chekanovWordProd_mem_gradedPiece deg [x]
  have h1 : chekanovWordProd [x] = FreeAlgebra.ι (ZMod 2) x := by
    rw [chekanovWordProd_cons, chekanovWordProd_nil, mul_one]
  have h2 : chekanovWordDeg deg [x] = deg x := by
    rw [chekanovWordDeg_cons, chekanovWordDeg_nil, add_zero]
  rwa [h1, h2] at h

/-- Multiplication adds Maslov degrees on homogeneous pieces. -/
theorem chekanovGradedPiece_mul {ι : Type*} {m : ℕ} (deg : ι → ZMod m)
    {k₁ k₂ : ZMod m} {a b : FreeAlgebra (ZMod 2) ι}
    (ha : a ∈ chekanovGradedPiece deg k₁) (hb : b ∈ chekanovGradedPiece deg k₂) :
    a * b ∈ chekanovGradedPiece deg (k₁ + k₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w₁, hw₁, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨w₂, hw₂, rfl⟩
      rw [← chekanovWordProd_append, ← hw₁, ← hw₂, ← chekanovWordDeg_append]
      exact chekanovWordProd_mem_gradedPiece deg (w₁ ++ w₂)
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- Combinatorial immersed-disk complex defining a Chekanov–Eliashberg DGA over `ZMod 2`. -/
structure LegendrianDiskComplex (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Rotation number determining the Maslov grading modulus `2 * |rot|`. -/
  rot : ℤ
  /-- Maslov grading of each crossing generator. -/
  deg : ι → ZMod (2 * rot.natAbs)
  /-- Finite set of boundary negative-corner words of rigid immersed disks at each crossing. -/
  disks : ι → Finset (List ι)
  /-- Every rigid disk at `x` lowers total Maslov degree by `1`. -/
  deg_disk : ∀ x, ∀ w ∈ disks x, chekanovWordDeg deg w = deg x - 1
  /-- 1-dimensional moduli spaces have evenly many 2-story broken-disk ends. -/
  brokenDisk_even : ∀ x, ∀ u : List ι, Even (chekanovBrokenDiskCount disks x u)

/-- The Chekanov–Eliashberg differential on `FreeAlgebra (ZMod 2) ι`. -/
noncomputable def chekanovDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) :
    FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] FreeAlgebra (ZMod 2) ι :=
  freeAlgebraDeriv (fun x ↦ ∑ w ∈ C.disks x, chekanovWordProd w)

@[simp]
theorem chekanovDiff_ι {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (x : ι) :
    chekanovDiff C (FreeAlgebra.ι (ZMod 2) x) = ∑ w ∈ C.disks x, chekanovWordProd w :=
  freeAlgebraDeriv_ι _ x

@[simp]
theorem chekanovDiff_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) :
    chekanovDiff C 1 = 0 :=
  freeAlgebraDeriv_one _

/-- Leibniz rule for the Chekanov–Eliashberg differential `chekanovDiff`. -/
theorem chekanovDiff_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (a b : FreeAlgebra (ZMod 2) ι) :
    chekanovDiff C (a * b) = a * chekanovDiff C b + chekanovDiff C a * b :=
  freeAlgebraDeriv_mul _ a b

end

private theorem freeAlgebraDeriv_wordProd {ι : Type*}
    (dGen : ι → FreeAlgebra (ZMod 2) ι) (w : List ι) :
    freeAlgebraDeriv dGen (chekanovWordProd w) =
      ∑ i : Fin w.length,
        chekanovWordProd (w.take i.1) * dGen (w[i]) * chekanovWordProd (w.drop (i.1 + 1)) := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rw [chekanovWordProd_cons, freeAlgebraDeriv_mul, freeAlgebraDeriv_ι, ih]
    rw [show (∑ i : Fin (x :: t).length,
        chekanovWordProd ((x :: t).take i.1) * dGen ((x :: t)[i]) *
          chekanovWordProd ((x :: t).drop (i.1 + 1))) =
        dGen x * chekanovWordProd t +
          ∑ j : Fin t.length,
            FreeAlgebra.ι (ZMod 2) x *
              (chekanovWordProd (t.take j.1) * dGen (t[j]) *
                chekanovWordProd (t.drop (j.1 + 1))) by
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro j _
        simp [mul_assoc]]
    rw [← Finset.mul_sum, add_comm]

private theorem chekanovDiff_wordProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (w : List ι) :
    chekanovDiff C (chekanovWordProd w) =
      ∑ i : Fin w.length, ∑ w₂ ∈ C.disks (w[i]),
        chekanovWordProd (chekanovSpliceWord w i w₂) := by
  rw [chekanovDiff, freeAlgebraDeriv_wordProd]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w₂ _
  simp [chekanovSpliceWord, mul_assoc]

private theorem chekanovWordDeg_spliceWord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (w : List ι) (i : Fin w.length) {w₂ : List ι}
    (hw₂ : w₂ ∈ C.disks (w[i])) :
    chekanovWordDeg C.deg (chekanovSpliceWord w i w₂) = chekanovWordDeg C.deg w - 1 := by
  have hsplit : w = w.take i.1 ++ [w[i]] ++ w.drop (i.1 + 1) := by
    have h1 := List.take_append_drop i.1 w
    have h2 : w.drop i.1 = w[i] :: w.drop (i.1 + 1) := List.drop_eq_getElem_cons i.2
    rw [h2] at h1
    rw [List.append_assoc]
    exact h1.symm
  have hdegW : chekanovWordDeg C.deg w =
      chekanovWordDeg C.deg (w.take i.1) + C.deg (w[i]) +
        chekanovWordDeg C.deg (w.drop (i.1 + 1)) := by
    conv_lhs => rw [hsplit]
    simp [chekanovWordDeg]
  rw [chekanovSpliceWord, chekanovWordDeg_append, chekanovWordDeg_append,
    C.deg_disk _ _ hw₂, hdegW]
  ring

public section

/-- Main theorem of Part 1: for every combinatorial `LegendrianDiskComplex`, the
Chekanov–Eliashberg differential satisfies $\partial^2 = 0$ and lowers Maslov degree by $1$. -/
theorem chekanovEliashbergDGA_dSquared_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) :
    chekanovDiff C ∘ₗ chekanovDiff C = 0 ∧
      ∀ (k : ZMod (2 * C.rot.natAbs)) (a : FreeAlgebra (ZMod 2) ι),
        a ∈ chekanovGradedPiece C.deg k →
          chekanovDiff C a ∈ chekanovGradedPiece C.deg (k - 1) := by
  constructor
  · rw [chekanovDiff, freeAlgebraDeriv_sq_eq_zero_iff]
    intro x
    change chekanovDiff C (∑ w₁ ∈ C.disks x, chekanovWordProd w₁) = 0
    rw [map_sum]
    have hstep :
        ∑ w₁ ∈ C.disks x, chekanovDiff C (chekanovWordProd w₁) =
          ∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length, ∑ w₂ ∈ C.disks (w₁[i]),
            chekanovWordProd (chekanovSpliceWord w₁ i w₂) := by
      apply Finset.sum_congr rfl
      intro w₁ _
      exact chekanovDiff_wordProd C w₁
    rw [hstep]
    let U : Finset (List ι) :=
      (C.disks x).biUnion fun w₁ ↦
        Finset.univ.biUnion fun i : Fin w₁.length ↦
          (C.disks (w₁[i])).image (chekanovSpliceWord w₁ i)
    have hsplit :
        ∀ w₁ ∈ C.disks x, ∀ i : Fin w₁.length, ∀ w₂ ∈ C.disks (w₁[i]),
          chekanovWordProd (chekanovSpliceWord w₁ i w₂) =
            ∑ u ∈ U, if chekanovSpliceWord w₁ i w₂ = u then chekanovWordProd u else 0 := by
      intro w₁ hw₁ i w₂ hw₂
      have hmem : chekanovSpliceWord w₁ i w₂ ∈ U := by
        simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨w₁, hw₁, i, w₂, hw₂, rfl⟩
      simp [Finset.sum_ite_eq, hmem]
    calc
      ∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length, ∑ w₂ ∈ C.disks (w₁[i]),
          chekanovWordProd (chekanovSpliceWord w₁ i w₂)
          = ∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length, ∑ w₂ ∈ C.disks (w₁[i]),
              ∑ u ∈ U, if chekanovSpliceWord w₁ i w₂ = u then chekanovWordProd u else 0 := by
            apply Finset.sum_congr rfl
            intro w₁ hw₁
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro w₂ hw₂
            exact hsplit w₁ hw₁ i w₂ hw₂
      _ = ∑ u ∈ U, ∑ w₁ ∈ C.disks x, ∑ i : Fin w₁.length, ∑ w₂ ∈ C.disks (w₁[i]),
            if chekanovSpliceWord w₁ i w₂ = u then chekanovWordProd u else 0 := by
            simp_rw [Finset.sum_comm (s := C.disks _), Finset.sum_comm (s := Finset.univ)]
            rw [Finset.sum_comm]
      _ = ∑ u ∈ U, (chekanovBrokenDiskCount C.disks x u : ZMod 2) • chekanovWordProd u := by
            apply Finset.sum_congr rfl
            intro u _
            rw [chekanovBrokenDiskCount, Nat.cast_sum, Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro w₁ _
            rw [Nat.cast_sum, Finset.sum_smul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              Nat.cast_smul_eq_nsmul]
      _ = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            rcases C.brokenDisk_even x u with ⟨k, hk⟩
            have hzero : (chekanovBrokenDiskCount C.disks x u : ZMod 2) = 0 := by
              rw [hk, Nat.cast_add, add_self_zmod2]
            simp [hzero]
  · intro k a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w, hw, rfl⟩
      rw [chekanovDiff_wordProd]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro w₂ hw₂
      have hdeg := chekanovWordDeg_spliceWord C w i hw₂
      rw [hw] at hdeg
      rw [← hdeg]
      exact chekanovWordProd_mem_gradedPiece C.deg _
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

end

/-- Non-trivial witness complex with genuine 2-step broken-disk cancellation:
`∂(0) = 1 + 2`, `∂(1) = 3`, `∂(2) = 3`, `∂(3) = 0`, so `brokenDiskCount 0 [3] = 2`. -/
private def chekanovBrokenDiskWitness : LegendrianDiskComplex (Fin 4) where
  rot := 0
  deg := ![2, 1, 1, 0]
  disks := ![{[1], [2]}, {[3]}, {[3]}, ∅]
  deg_disk := by
    intro x w hw
    fin_cases x
    · change w ∈ ({[1], [2]} : Finset (List (Fin 4))) at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> decide
    · change w ∈ ({[3]} : Finset (List (Fin 4))) at hw
      rw [Finset.mem_singleton] at hw
      subst hw
      decide
    · change w ∈ ({[3]} : Finset (List (Fin 4))) at hw
      rw [Finset.mem_singleton] at hw
      subst hw
      decide
    · exact absurd hw (by simp)
  brokenDisk_even := by
    intro x u
    fin_cases x
    · refine ⟨if u = [3] then 1 else 0, ?_⟩
      by_cases hu : u = [3]
      · subst hu
        decide
      · have hne : [3] ≠ u := Ne.symm hu
        simp [chekanovBrokenDiskCount, chekanovSpliceWord, hne, hu]
    · refine ⟨0, ?_⟩
      simp [chekanovBrokenDiskCount]
    · refine ⟨0, ?_⟩
      simp [chekanovBrokenDiskCount]
    · refine ⟨0, ?_⟩
      simp [chekanovBrokenDiskCount]

/-- The broken-disk witness has nonzero differentials on intermediate generators and an exact
pair (`count = 2`) of cancelling 2-story broken disks from generator `0` to `[3]`. -/
private theorem chekanovBrokenDiskWitness_nontrivial :
    chekanovDiff chekanovBrokenDiskWitness (FreeAlgebra.ι (ZMod 2) (1 : Fin 4)) ≠ 0 ∧
      chekanovBrokenDiskCount chekanovBrokenDiskWitness.disks 0 [3] = 2 := by
  constructor
  · simp [chekanovBrokenDiskWitness, chekanovWordProd, FreeAlgebra.ι_ne_zero]
  · decide

/-! ### Part 2: Tame Isomorphisms, Stabilizations, Augmentations, and Linearized Homology -/

public section

/-- An elementary tame automorphism `x ↦ x + shift` of `FreeAlgebra (ZMod 2) ι`, where `shift`
is homogeneous of degree `deg target` and lies in the subalgebra generated by `{y | y ≠ target}`. -/
structure ElementaryTameAut {ι : Type*} {m : ℕ} (deg : ι → ZMod m) where
  /-- The generator shifted by the elementary automorphism. -/
  target : ι
  /-- The homogeneous shift polynomial in the complementary generators. -/
  shift : FreeAlgebra (ZMod 2) ι
  /-- `shift` uses only generators distinct from `target`. -/
  shift_mem_other :
    shift ∈ Algebra.adjoin (ZMod 2)
      (Set.range (fun y : {y : ι // y ≠ target} ↦ FreeAlgebra.ι (ZMod 2) y.1))
  /-- `shift` is homogeneous of the same degree as `target`. -/
  shift_deg : shift ∈ chekanovGradedPiece deg (deg target)

/-- Algebra endomorphism induced by an elementary tame automorphism. -/
noncomputable def ElementaryTameAut.toAlgHom {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι :=
  FreeAlgebra.lift (ZMod 2) (fun x ↦
    if x = E.target then FreeAlgebra.ι (ZMod 2) x + E.shift else FreeAlgebra.ι (ZMod 2) x)

@[simp]
theorem ElementaryTameAut.toAlgHom_ι_target {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    E.toAlgHom (FreeAlgebra.ι (ZMod 2) E.target) =
      FreeAlgebra.ι (ZMod 2) E.target + E.shift := by
  simp [ElementaryTameAut.toAlgHom]

@[simp]
theorem ElementaryTameAut.toAlgHom_ι_ne {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) {x : ι} (hx : x ≠ E.target) :
    E.toAlgHom (FreeAlgebra.ι (ZMod 2) x) = FreeAlgebra.ι (ZMod 2) x := by
  simp [ElementaryTameAut.toAlgHom, hx]

/-- Every elementary tame automorphism fixes its shift polynomial `E.shift`. -/
theorem ElementaryTameAut.toAlgHom_shift {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    E.toAlgHom E.shift = E.shift := by
  have hle :
      Algebra.adjoin (ZMod 2)
        (Set.range (fun y : {y : ι // y ≠ E.target} ↦ FreeAlgebra.ι (ZMod 2) y.1)) ≤
        AlgHom.equalizer E.toAlgHom (AlgHom.id (ZMod 2) _) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    exact E.toAlgHom_ι_ne hy
  exact hle E.shift_mem_other

/-- Every elementary tame automorphism over `ZMod 2` is an involution. -/
theorem ElementaryTameAut.toAlgHom_comp_self {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    E.toAlgHom.comp E.toAlgHom = AlgHom.id (ZMod 2) _ := by
  apply FreeAlgebra.hom_ext
  ext x
  by_cases hx : x = E.target
  · subst hx
    simp only [Function.comp_apply, AlgHom.coe_comp, AlgHom.id_apply, E.toAlgHom_ι_target,
      map_add, E.toAlgHom_shift]
    rw [add_assoc, add_self_zmod2, add_zero]
  · simp [E.toAlgHom_ι_ne hx]

/-- Invertible graded algebra equivalence induced by an elementary tame automorphism. -/
noncomputable def ElementaryTameAut.toAlgEquiv {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    FreeAlgebra (ZMod 2) ι ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι :=
  AlgEquiv.ofAlgHom E.toAlgHom E.toAlgHom E.toAlgHom_comp_self E.toAlgHom_comp_self

@[simp]
theorem ElementaryTameAut.toAlgEquiv_apply {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) (a : FreeAlgebra (ZMod 2) ι) :
    E.toAlgEquiv a = E.toAlgHom a := by rfl

@[simp]
theorem ElementaryTameAut.toAlgEquiv_symm {ι : Type*} [DecidableEq ι] {m : ℕ}
    {deg : ι → ZMod m} (E : ElementaryTameAut deg) :
    E.toAlgEquiv.symm = E.toAlgEquiv := by rfl

/-- Generator relabeling equivalence on `FreeAlgebra (ZMod 2)`. -/
noncomputable def chekanovRelabelEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂ :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift (ZMod 2) (fun x ↦ FreeAlgebra.ι (ZMod 2) (e x)))
    (FreeAlgebra.lift (ZMod 2) (fun y ↦ FreeAlgebra.ι (ZMod 2) (e.symm y)))
    (by apply FreeAlgebra.hom_ext; ext y; simp)
    (by apply FreeAlgebra.hom_ext; ext x; simp)

@[simp]
theorem chekanovRelabelEquiv_ι {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (x : ι₁) :
    chekanovRelabelEquiv e (FreeAlgebra.ι (ZMod 2) x) = FreeAlgebra.ι (ZMod 2) (e x) := by
  simp [chekanovRelabelEquiv]

/-- Graded algebra homomorphisms preserving homogeneous degree pieces. -/
theorem chekanovAlgHom_maps_gradedPiece {ι₁ ι₂ : Type*} {m : ℕ}
    {deg₁ : ι₁ → ZMod m} {deg₂ : ι₂ → ZMod m}
    (φ : FreeAlgebra (ZMod 2) ι₁ →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂)
    (hφ : ∀ x, φ (FreeAlgebra.ι (ZMod 2) x) ∈ chekanovGradedPiece deg₂ (deg₁ x))
    (k : ZMod m) {a : FreeAlgebra (ZMod 2) ι₁} (ha : a ∈ chekanovGradedPiece deg₁ k) :
    φ a ∈ chekanovGradedPiece deg₂ k := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, hw, rfl⟩
    rw [← hw]
    clear hw
    induction w with
    | nil =>
      simpa using chekanovWordProd_mem_gradedPiece deg₂ ([] : List ι₂)
    | cons y t ih =>
      rw [chekanovWordProd_cons, map_mul, chekanovWordDeg_cons]
      exact chekanovGradedPiece_mul deg₂ (hφ y) ih
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Inductive predicate characterizing tame graded algebra equivalences generated by
degree-preserving generator relabelings and elementary tame automorphisms. -/
inductive ChekanovIsTameAlgEquiv.{u} {m : ℕ} :
    ∀ {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂],
      (ι₁ → ZMod m) → (ι₂ → ZMod m) →
        (FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂) → Prop
  | relabel {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
      {deg₁ : ι₁ → ZMod m} {deg₂ : ι₂ → ZMod m}
      (e : ι₁ ≃ ι₂) (he : ∀ x, deg₂ (e x) = deg₁ x) :
      ChekanovIsTameAlgEquiv deg₁ deg₂ (chekanovRelabelEquiv e)
  | elementary {ι : Type u} [DecidableEq ι] {deg : ι → ZMod m}
      (E : ElementaryTameAut deg) :
      ChekanovIsTameAlgEquiv deg deg E.toAlgEquiv
  | trans {ι₁ ι₂ ι₃ : Type u} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
      {deg₁ : ι₁ → ZMod m} {deg₂ : ι₂ → ZMod m} {deg₃ : ι₃ → ZMod m}
      {φ : FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂}
      {ψ : FreeAlgebra (ZMod 2) ι₂ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₃} :
      ChekanovIsTameAlgEquiv deg₁ deg₂ φ → ChekanovIsTameAlgEquiv deg₂ deg₃ ψ →
        ChekanovIsTameAlgEquiv deg₁ deg₃ (φ.trans ψ)

/-- Tame graded algebra equivalences preserve homogeneous Maslov degree pieces. -/
theorem ChekanovIsTameAlgEquiv.maps_gradedPiece.{u} {m : ℕ}
    {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
    {deg₁ : ι₁ → ZMod m} {deg₂ : ι₂ → ZMod m}
    {φ : FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂}
    (h : ChekanovIsTameAlgEquiv deg₁ deg₂ φ) :
    ∀ k a, a ∈ chekanovGradedPiece deg₁ k → φ a ∈ chekanovGradedPiece deg₂ k := by
  induction h with
  | relabel e he =>
    intro k a ha
    refine chekanovAlgHom_maps_gradedPiece (chekanovRelabelEquiv e).toAlgHom ?_ k ha
    intro x
    change chekanovRelabelEquiv e (FreeAlgebra.ι (ZMod 2) x) ∈ _
    rw [chekanovRelabelEquiv_ι, ← he x]
    exact chekanov_ι_mem_gradedPiece _ (e x)
  | elementary E =>
    intro k a ha
    refine chekanovAlgHom_maps_gradedPiece E.toAlgEquiv.toAlgHom ?_ k ha
    intro x
    change E.toAlgEquiv (FreeAlgebra.ι (ZMod 2) x) ∈ _
    by_cases hx : x = E.target
    · subst hx
      rw [E.toAlgEquiv_apply, E.toAlgHom_ι_target]
      refine Submodule.add_mem _ ?_ E.shift_deg
      exact chekanov_ι_mem_gradedPiece _ E.target
    · rw [E.toAlgEquiv_apply, E.toAlgHom_ι_ne hx]
      exact chekanov_ι_mem_gradedPiece _ x
  | trans _ _ ih₁ ih₂ =>
    intro k a ha
    exact ih₂ k _ (ih₁ k a ha)

/-- The inverse of a tame graded algebra equivalence is tame. -/
theorem ChekanovIsTameAlgEquiv.symm.{u} {m : ℕ}
    {ι₁ ι₂ : Type u} [DecidableEq ι₁] [DecidableEq ι₂]
    {deg₁ : ι₁ → ZMod m} {deg₂ : ι₂ → ZMod m}
    {φ : FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂}
    (h : ChekanovIsTameAlgEquiv deg₁ deg₂ φ) :
    ChekanovIsTameAlgEquiv deg₂ deg₁ φ.symm := by
  induction h with
  | relabel e he =>
    have hsymm : (chekanovRelabelEquiv e).symm = chekanovRelabelEquiv e.symm := by
      ext y; rfl
    rw [hsymm]
    exact ChekanovIsTameAlgEquiv.relabel e.symm (fun y ↦ by simpa using (he (e.symm y)).symm)
  | elementary E =>
    simpa using ChekanovIsTameAlgEquiv.elementary E
  | trans _ _ ih₁ ih₂ =>
    exact ChekanovIsTameAlgEquiv.trans ih₂ ih₁

/-- Tame DGA isomorphism between two `LegendrianDiskComplex`es with equal rotation number. -/
structure TameIso.{u} {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : LegendrianDiskComplex ι₁) (C₂ : LegendrianDiskComplex ι₂) where
  /-- Rotation numbers coincide. -/
  hrot : C₁.rot = C₂.rot
  /-- Underlying algebra isomorphism. -/
  equiv : FreeAlgebra (ZMod 2) ι₁ ≃ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂
  /-- The algebra isomorphism is tame with respect to the Maslov gradings. -/
  isTame : ChekanovIsTameAlgEquiv (hrot ▸ C₁.deg) C₂.deg equiv
  /-- Intertwines the Chekanov–Eliashberg differentials. -/
  comm_diff : ∀ a, equiv (chekanovDiff C₁ a) = chekanovDiff C₂ (equiv a)

/-- Identity tame isomorphism. -/
noncomputable def TameIso.refl.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) : TameIso C C where
  hrot := rfl
  equiv := chekanovRelabelEquiv (Equiv.refl ι)
  isTame := ChekanovIsTameAlgEquiv.relabel (Equiv.refl ι) (fun _ ↦ rfl)
  comm_diff := by
    intro a
    have hid : chekanovRelabelEquiv (Equiv.refl ι) = AlgEquiv.refl := by
      apply AlgEquiv.coe_toAlgHom_injective
      apply FreeAlgebra.hom_ext
      ext x; simp
    simp [hid]

/-- Inverse tame isomorphism. -/
noncomputable def TameIso.symm.{u} {ι₁ ι₂ : Type u} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : LegendrianDiskComplex ι₁} {C₂ : LegendrianDiskComplex ι₂}
    (T : TameIso C₁ C₂) : TameIso C₂ C₁ where
  hrot := T.hrot.symm
  equiv := T.equiv.symm
  isTame := by
    cases C₁; cases C₂
    rcases T with ⟨hrot, equiv, isTame, _⟩
    dsimp only at hrot isTame ⊢
    subst hrot
    exact isTame.symm
  comm_diff a := by
    apply T.equiv.injective
    rw [T.equiv.apply_symm_apply, T.comm_diff, T.equiv.apply_symm_apply]

/-- Graded augmentation `ε : (𝒜(Λ), ∂) → (ZMod 2, 0)`. -/
structure Augmentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) where
  /-- Underlying `ZMod 2`-algebra homomorphism. -/
  toAlgHom : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2
  /-- `ε ∘ ∂ = 0`. -/
  map_diff : ∀ a, toAlgHom (chekanovDiff C a) = 0
  /-- `ε` vanishes on generators of nonzero Maslov degree. -/
  map_deg_ne_zero : ∀ x, C.deg x ≠ 0 → toAlgHom (FreeAlgebra.ι (ZMod 2) x) = 0

/-- Extensionality for graded augmentations on crossing generators. -/
theorem Augmentation.ext {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : LegendrianDiskComplex ι} {ε₁ ε₂ : Augmentation C}
    (h : ∀ x, ε₁.toAlgHom (FreeAlgebra.ι (ZMod 2) x) =
      ε₂.toAlgHom (FreeAlgebra.ι (ZMod 2) x)) :
    ε₁ = ε₂ := by
  cases ε₁
  cases ε₂
  congr 1
  apply FreeAlgebra.hom_ext
  ext x
  exact h x

end

/-! #### Linearization via Dual Numbers and Universal `ε`-Derivations -/

private noncomputable def linEvalDual {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] TrivSqZeroExt (ZMod 2) (ι → ZMod 2) :=
  FreeAlgebra.lift (ZMod 2) (fun x ↦
    TrivSqZeroExt.inl (ε (FreeAlgebra.ι (ZMod 2) x)) + TrivSqZeroExt.inr (Pi.single x 1))

private theorem linEvalDual_fst {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) (a : FreeAlgebra (ZMod 2) ι) :
    (linEvalDual ε a).fst = ε a := by
  have hcomp :
      (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ι → ZMod 2)).comp (linEvalDual ε) = ε := by
    apply FreeAlgebra.hom_ext
    ext x
    simp [linEvalDual]
  exact DFunLike.congr_fun hcomp a

private noncomputable def linProj {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun a := (linEvalDual ε a).snd
  map_add' a b := by simp [map_add]
  map_smul' c a := by simp [map_smul]

private theorem linProj_ι {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) (x : ι) :
    linProj ε (FreeAlgebra.ι (ZMod 2) x) = Pi.single x 1 := by
  simp [linProj, linEvalDual]

private theorem linProj_one {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    linProj ε 1 = 0 := by
  simp [linProj]

private theorem linProj_mul {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) (a b : FreeAlgebra (ZMod 2) ι) :
    linProj ε (a * b) = ε a • linProj ε b + ε b • linProj ε a := by
  change (linEvalDual ε (a * b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, linEvalDual_fst, linEvalDual_fst, op_smul_eq_smul]
  rfl

private theorem linProj_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2)
    (f : FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] W)
    (hf : ∀ a b, f (a * b) = ε a • f b + ε b • f a) :
    ∀ a, (∑ x : ι, linProj ε a x • f (FreeAlgebra.ι (ZMod 2) x)) = f a := by
  have hf1 : f 1 = 0 := by
    have h := hf 1 1
    simp only [mul_one, map_one, one_smul] at h
    rw [add_self_zmod2] at h
    exact h
  intro a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, linProj_one, smul_zero, hf1, smul_zero]
    simp
  | grade1 x =>
    rw [linProj_ι]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  | mul a b ha hb =>
    rw [linProj_mul, hf]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      mul_smul, ← Finset.smul_sum, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]

public section

/-- Universal `ε`-linear projection `FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] (ι → ZMod 2)` extracting
the linear part after shifting generators by `ε`. -/
noncomputable def chekanovLinProj {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    FreeAlgebra (ZMod 2) ι →ₗ[ZMod 2] (ι → ZMod 2) :=
  linProj ε

@[simp]
theorem chekanovLinProj_ι {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) (x : ι) :
    chekanovLinProj ε (FreeAlgebra.ι (ZMod 2) x) = Pi.single x 1 :=
  linProj_ι ε x

@[simp]
theorem chekanovLinProj_one {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    chekanovLinProj ε 1 = 0 :=
  linProj_one ε

@[simp]
theorem chekanovLinProj_mul {ι : Type*} [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) (a b : FreeAlgebra (ZMod 2) ι) :
    chekanovLinProj ε (a * b) = ε a • chekanovLinProj ε b + ε b • chekanovLinProj ε a :=
  linProj_mul ε a b

/-- Degree-`k` subspace of the generator vector space `ι → ZMod 2`. -/
def chekanovGenGradedSubspace {ι : Type*} {m : ℕ} (deg : ι → ZMod m) (k : ZMod m) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | ∀ x, deg x ≠ k → v x = 0}
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  zero_mem' x _ := rfl
  smul_mem' c v hv x hx := by simp [hv x hx]

/-- Membership characterization for `chekanovGenGradedSubspace`. -/
theorem mem_chekanovGenGradedSubspace_iff {ι : Type*} {m : ℕ}
    (deg : ι → ZMod m) (k : ZMod m) (v : ι → ZMod 2) :
    v ∈ chekanovGenGradedSubspace deg k ↔ ∀ x, deg x ≠ k → v x = 0 := by rfl

/-- The linearized Chekanov–Eliashberg differential `∂_ε` on `ι → ZMod 2`, obtained by
conjugating `∂` with the tame shift `x ↦ x + ε(x)` and extracting the linear part. -/
noncomputable def chekanovLinearizedDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun v := ∑ x : ι, v x • linProj ε.toAlgHom (chekanovDiff C (FreeAlgebra.ι (ZMod 2) x))
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

/-- Evaluation of the linearized differential on the basis vector `Pi.single x 1`. -/
theorem chekanovLinearizedDiff_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (x : ι) :
    chekanovLinearizedDiff C ε (Pi.single x 1) =
      chekanovLinProj ε.toAlgHom (chekanovDiff C (FreeAlgebra.ι (ZMod 2) x)) := by
  simp only [chekanovLinearizedDiff, chekanovLinProj, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Pi.single_eq_of_ne hy]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

end

private theorem chekanovLinearizedDiff_comp_linProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (a : FreeAlgebra (ZMod 2) ι) :
    chekanovLinearizedDiff C ε (linProj ε.toAlgHom a) =
      linProj ε.toAlgHom (chekanovDiff C a) := by
  apply linProj_factor ε.toAlgHom ((linProj ε.toAlgHom).comp (chekanovDiff C))
  intro u v
  simp only [LinearMap.comp_apply, chekanovDiff_mul, map_add, linProj_mul,
    ε.map_diff, zero_smul, zero_add, add_zero]

private theorem augmentation_wordProd_eq_zero_of_deg_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (w : List ι)
    (hw : chekanovWordDeg C.deg w ≠ 0) :
    ε.toAlgHom (chekanovWordProd w) = 0 := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons x t ih =>
    rw [chekanovWordProd_cons, map_mul]
    by_cases hx : C.deg x = 0
    · rw [chekanovWordDeg_cons, hx, zero_add] at hw
      rw [ih hw, mul_zero]
    · rw [ε.map_deg_ne_zero x hx, zero_mul]

private theorem linProj_wordProd_mem_gradedSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (w : List ι) :
    linProj ε.toAlgHom (chekanovWordProd w) ∈
      chekanovGenGradedSubspace C.deg (chekanovWordDeg C.deg w) := by
  induction w with
  | nil =>
    rw [chekanovWordProd_nil, linProj_one]
    exact Submodule.zero_mem _
  | cons x t ih =>
    rw [chekanovWordProd_cons, linProj_mul, chekanovWordDeg_cons]
    apply Submodule.add_mem
    · by_cases hx : C.deg x = 0
      · rw [hx, zero_add]
        exact Submodule.smul_mem _ _ ih
      · rw [ε.map_deg_ne_zero x hx, zero_smul]
        exact Submodule.zero_mem _
    · by_cases ht : chekanovWordDeg C.deg t = 0
      · rw [ht, add_zero]
        apply Submodule.smul_mem
        rw [linProj_ι]
        intro y hy
        have hyx : y ≠ x := fun h ↦ hy (h ▸ rfl)
        exact Pi.single_eq_of_ne hyx _
      · rw [augmentation_wordProd_eq_zero_of_deg_ne_zero C ε t ht, zero_smul]
        exact Submodule.zero_mem _

private theorem linProj_mem_gradedSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs))
    {a : FreeAlgebra (ZMod 2) ι} (ha : a ∈ chekanovGradedPiece C.deg k) :
    linProj ε.toAlgHom a ∈ chekanovGenGradedSubspace C.deg k := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨w, hw, rfl⟩
    rw [← hw]
    exact linProj_wordProd_mem_gradedSubspace C ε w
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

public section

/-- The linearized differential squares to zero: `∂_ε ∘ ∂_ε = 0`. -/
theorem chekanovLinearizedDiff_sq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) :
    chekanovLinearizedDiff C ε ∘ₗ chekanovLinearizedDiff C ε = 0 := by
  apply LinearMap.ext
  intro v
  have hbasis : v = ∑ y : ι, v y • Pi.single y (1 : ZMod 2) := by
    ext z
    simp [Finset.sum_apply, Pi.single_apply]
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hbasis, map_sum, map_sum]
  simp only [map_smul]
  have hzero :
      ∀ y : ι, chekanovLinearizedDiff C ε (chekanovLinearizedDiff C ε (Pi.single y 1)) = 0 := by
    intro y
    rw [← linProj_ι ε.toAlgHom y, chekanovLinearizedDiff_comp_linProj,
      chekanovLinearizedDiff_comp_linProj]
    have hsq := (chekanovEliashbergDGA_dSquared_zero C).1
    have hy := LinearMap.congr_fun hsq (FreeAlgebra.ι (ZMod 2) y)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hy
    rw [hy, map_zero]
  simp [hzero]

/-- `chekanovLinearizedDiff` lowers generator degree by `1`. -/
theorem chekanovLinearizedDiff_maps_gradedSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs))
    {v : ι → ZMod 2} (hv : v ∈ chekanovGenGradedSubspace C.deg k) :
    chekanovLinearizedDiff C ε v ∈ chekanovGenGradedSubspace C.deg (k - 1) := by
  change ∑ x : ι, v x • linProj ε.toAlgHom (chekanovDiff C (FreeAlgebra.ι (ZMod 2) x)) ∈ _
  apply Submodule.sum_mem
  intro x _
  by_cases hx : C.deg x = k
  · apply Submodule.smul_mem
    apply linProj_mem_gradedSubspace C ε (k - 1)
    apply (chekanovEliashbergDGA_dSquared_zero C).2 k
    rw [← hx]
    simpa [chekanovWordProd, chekanovWordDeg] using chekanovWordProd_mem_gradedPiece C.deg [x]
  · rw [hv x hx, zero_smul]
    exact Submodule.zero_mem _

/-- Degree-`k` linearized cycles `Z_k(C, ε) = V_k ∩ ker(∂_ε)`. -/
noncomputable def chekanovLinearizedCycles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  chekanovGenGradedSubspace C.deg k ⊓ LinearMap.ker (chekanovLinearizedDiff C ε)

/-- Definitional equation for `chekanovLinearizedCycles`. -/
theorem chekanovLinearizedCycles_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedCycles C ε k =
      chekanovGenGradedSubspace C.deg k ⊓ LinearMap.ker (chekanovLinearizedDiff C ε) := by rfl

/-- Degree-`k` linearized boundaries `B_k(C, ε) = ∂_ε(V_{k+1})`. -/
noncomputable def chekanovLinearizedBoundaries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    Submodule (ZMod 2) (ι → ZMod 2) :=
  (chekanovGenGradedSubspace C.deg (k + 1)).map (chekanovLinearizedDiff C ε)

/-- Definitional equation for `chekanovLinearizedBoundaries`. -/
theorem chekanovLinearizedBoundaries_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedBoundaries C ε k =
      (chekanovGenGradedSubspace C.deg (k + 1)).map (chekanovLinearizedDiff C ε) := by rfl

/-- Linearized boundaries are cycles: `B_k(C, ε) ≤ Z_k(C, ε)`. -/
theorem chekanovLinearizedBoundaries_le_cycles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedBoundaries C ε k ≤ chekanovLinearizedCycles C ε k := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, ?_⟩
  · have h := chekanovLinearizedDiff_maps_gradedSubspace C ε (k + 1) hv
    simpa [add_sub_cancel_right] using h
  · exact LinearMap.congr_fun (chekanovLinearizedDiff_sq_zero C ε) v

/-- Degree-`k` linearized Betti dimension `dim H_k^{lin}(C, ε)` over `ZMod 2`. -/
noncomputable def chekanovLinearizedPoincare {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) : ℕ :=
  Module.finrank (ZMod 2)
    (chekanovLinearizedCycles C ε k ⧸
      (chekanovLinearizedBoundaries C ε k).comap (chekanovLinearizedCycles C ε k).subtype)

/-- The linearized Betti number equals `dim Z_k(C, ε) - dim B_k(C, ε)`. -/
theorem chekanovLinearizedPoincare_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (ε : Augmentation C) (k : ZMod (2 * C.rot.natAbs)) :
    chekanovLinearizedPoincare C ε k =
      Module.finrank (ZMod 2) (chekanovLinearizedCycles C ε k) -
        Module.finrank (ZMod 2) (chekanovLinearizedBoundaries C ε k) := by
  have hadd := Submodule.finrank_quotient_add_finrank
    ((chekanovLinearizedBoundaries C ε k).comap (chekanovLinearizedCycles C ε k).subtype)
  have hmap :
      ((chekanovLinearizedBoundaries C ε k).comap (chekanovLinearizedCycles C ε k).subtype).map
        (chekanovLinearizedCycles C ε k).subtype =
        chekanovLinearizedBoundaries C ε k := by
    rw [Submodule.map_comap_eq_self]
    simpa [Submodule.range_subtype] using chekanovLinearizedBoundaries_le_cycles C ε k
  have hfin :
      Module.finrank (ZMod 2)
        ((chekanovLinearizedBoundaries C ε k).comap (chekanovLinearizedCycles C ε k).subtype) =
        Module.finrank (ZMod 2) (chekanovLinearizedBoundaries C ε k) := by
    rw [← Submodule.finrank_map_subtype_eq (chekanovLinearizedCycles C ε k), hmap]
  rw [chekanovLinearizedPoincare]
  omega

/-- The Chekanov invariant: set of linearized Poincaré functions over all graded augmentations. -/
def chekanovPoincareSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) : Set (ZMod (2 * C.rot.natAbs) → ℕ) :=
  {P | ∃ ε : Augmentation C, chekanovLinearizedPoincare C ε = P}

/-- Membership characterization for `chekanovPoincareSet`. -/
theorem mem_chekanovPoincareSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : LegendrianDiskComplex ι) (P : ZMod (2 * C.rot.natAbs) → ℕ) :
    P ∈ chekanovPoincareSet C ↔ ∃ ε : Augmentation C, chekanovLinearizedPoincare C ε = P := by
  rfl

end

/-! #### Invariance of `chekanovPoincareSet` under Tame Isomorphisms -/

private noncomputable def pullbackAugmentation.{u} {ι₁ ι₂ : Type u}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : LegendrianDiskComplex ι₁} {C₂ : LegendrianDiskComplex ι₂}
    (T : TameIso C₁ C₂) (ε₂ : Augmentation C₂) : Augmentation C₁ where
  toAlgHom := ε₂.toAlgHom.comp T.equiv.toAlgHom
  map_diff a := by
    change ε₂.toAlgHom (T.equiv (chekanovDiff C₁ a)) = 0
    rw [T.comm_diff, ε₂.map_diff]
  map_deg_ne_zero x hx := by
    change ε₂.toAlgHom (T.equiv (FreeAlgebra.ι (ZMod 2) x)) = 0
    have hmem : T.equiv (FreeAlgebra.ι (ZMod 2) x) ∈
        chekanovGradedPiece C₂.deg ((T.hrot ▸ C₁.deg) x) := by
      apply T.isTame.maps_gradedPiece
      exact chekanov_ι_mem_gradedPiece (T.hrot ▸ C₁.deg) x
    have hdeg_ne : (T.hrot ▸ C₁.deg) x ≠ 0 := by
      cases C₁; cases C₂
      rcases T with ⟨hrot, _, _, _⟩
      dsimp only at hrot hx ⊢
      subst hrot
      exact hx
    refine Submodule.span_induction
      (p := fun a _ ↦ ε₂.toAlgHom a = 0) ?_ ?_ ?_ ?_ hmem
    · rintro a ⟨w, hw, rfl⟩
      exact augmentation_wordProd_eq_zero_of_deg_ne_zero C₂ ε₂ w (hw.symm ▸ hdeg_ne)
    · simp
    · intro a b _ _ iha ihb; simp [iha, ihb]
    · intro c a _ iha; simp [iha]

private noncomputable def inducedLinMap {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₂]
    (φ : FreeAlgebra (ZMod 2) ι₁ →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂)
    (ε₂ : FreeAlgebra (ZMod 2) ι₂ →ₐ[ZMod 2] ZMod 2) :
    (ι₁ → ZMod 2) →ₗ[ZMod 2] (ι₂ → ZMod 2) where
  toFun v := ∑ x : ι₁, v x • linProj ε₂ (φ (FreeAlgebra.ι (ZMod 2) x))
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private theorem inducedLinMap_comp_linProj {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [DecidableEq ι₂]
    (φ : FreeAlgebra (ZMod 2) ι₁ →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂)
    (ε₂ : FreeAlgebra (ZMod 2) ι₂ →ₐ[ZMod 2] ZMod 2) (a : FreeAlgebra (ZMod 2) ι₁) :
    inducedLinMap φ ε₂ (linProj (ε₂.comp φ) a) = linProj ε₂ (φ a) := by
  apply linProj_factor (ε₂.comp φ) ((linProj ε₂).comp φ.toLinearMap)
  intro u v
  simp [linProj_mul]

private theorem inducedLinMap_comp {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [DecidableEq ι₃]
    (φ : FreeAlgebra (ZMod 2) ι₁ →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₂)
    (ψ : FreeAlgebra (ZMod 2) ι₂ →ₐ[ZMod 2] FreeAlgebra (ZMod 2) ι₃)
    (ε₃ : FreeAlgebra (ZMod 2) ι₃ →ₐ[ZMod 2] ZMod 2) :
    (inducedLinMap ψ ε₃).comp (inducedLinMap φ (ε₃.comp ψ)) =
      inducedLinMap (ψ.comp φ) ε₃ := by
  classical
  apply LinearMap.ext
  intro v
  have hbasis : v = ∑ x : ι₁, v x • Pi.single x (1 : ZMod 2) := by
    ext y; simp [Finset.sum_apply, Pi.single_apply]
  rw [hbasis, LinearMap.comp_apply, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_smul]
  congr 1
  rw [← linProj_ι (ε₃.comp (ψ.comp φ)) x]
  have heq : ε₃.comp (ψ.comp φ) = (ε₃.comp ψ).comp φ := rfl
  rw [heq, inducedLinMap_comp_linProj, inducedLinMap_comp_linProj,
    ← heq, inducedLinMap_comp_linProj]
  rfl

private theorem inducedLinMap_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : FreeAlgebra (ZMod 2) ι →ₐ[ZMod 2] ZMod 2) :
    inducedLinMap (AlgHom.id (ZMod 2) (FreeAlgebra (ZMod 2) ι)) ε = LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext x
  simp [inducedLinMap, linProj_ι, Finset.sum_apply, Pi.single_apply]

private theorem linearizedPoincare_eq_of_tameIso.{u} {ι₁ ι₂ : Type u}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : LegendrianDiskComplex ι₁} {C₂ : LegendrianDiskComplex ι₂}
    (T : TameIso C₁ C₂) (ε₂ : Augmentation C₂) (k : ZMod (2 * C₂.rot.natAbs)) :
    chekanovLinearizedPoincare C₁ (pullbackAugmentation T ε₂) (T.hrot.symm ▸ k) =
      chekanovLinearizedPoincare C₂ ε₂ k := by
  cases C₁ with | mk rot₁ deg₁ disks₁ dd₁ bd₁ =>
  cases C₂ with | mk rot₂ deg₂ disks₂ dd₂ bd₂ =>
  rcases T with ⟨hrot, equiv, isTame, comm_diff⟩
  dsimp only at hrot isTame comm_diff k ⊢
  subst hrot
  let C₁ : LegendrianDiskComplex ι₁ := ⟨rot₁, deg₁, disks₁, dd₁, bd₁⟩
  let C₂ : LegendrianDiskComplex ι₂ := ⟨rot₁, deg₂, disks₂, dd₂, bd₂⟩
  let T' : TameIso C₁ C₂ := ⟨rfl, equiv, isTame, comm_diff⟩
  let ε₁ := pullbackAugmentation T' ε₂
  have hcomp_symm : ε₁.toAlgHom.comp equiv.symm.toAlgHom = ε₂.toAlgHom := by
    ext a
    simp [ε₁, pullbackAugmentation, T']
  let L : (ι₁ → ZMod 2) ≃ₗ[ZMod 2] (ι₂ → ZMod 2) :=
    LinearEquiv.ofLinearMap
      (inducedLinMap equiv.toAlgHom ε₂.toAlgHom)
      (inducedLinMap equiv.symm.toAlgHom ε₁.toAlgHom)
      (by
        have h := inducedLinMap_comp equiv.symm.toAlgHom equiv.toAlgHom ε₂.toAlgHom
        have heq : equiv.toAlgHom.comp equiv.symm.toAlgHom = AlgHom.id (ZMod 2) _ := by
          ext a; simp
        simpa [heq, inducedLinMap_id, ε₁, pullbackAugmentation, T'] using h)
      (by
        have h := inducedLinMap_comp equiv.toAlgHom equiv.symm.toAlgHom ε₁.toAlgHom
        have heq : equiv.symm.toAlgHom.comp equiv.toAlgHom = AlgHom.id (ZMod 2) _ := by
          ext a; simp
        simpa [heq, hcomp_symm, inducedLinMap_id] using h)
  have hL_comm : ∀ v, L (chekanovLinearizedDiff C₁ ε₁ v) = chekanovLinearizedDiff C₂ ε₂ (L v) := by
    intro v
    have hbasis : v = ∑ x : ι₁, v x • Pi.single x (1 : ZMod 2) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    rw [hbasis, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [map_smul]
    congr 1
    change inducedLinMap equiv.toAlgHom ε₂.toAlgHom
      (chekanovLinearizedDiff C₁ ε₁ (Pi.single x 1)) =
      chekanovLinearizedDiff C₂ ε₂ (inducedLinMap equiv.toAlgHom ε₂.toAlgHom (Pi.single x 1))
    rw [← linProj_ι ε₁.toAlgHom x, chekanovLinearizedDiff_comp_linProj]
    have hε₁ : ε₁.toAlgHom = ε₂.toAlgHom.comp equiv.toAlgHom := rfl
    rw [hε₁, inducedLinMap_comp_linProj, inducedLinMap_comp_linProj,
      chekanovLinearizedDiff_comp_linProj]
    exact congrArg (linProj ε₂.toAlgHom) (comm_diff (FreeAlgebra.ι (ZMod 2) x))
  have hL_graded : ∀ j,
      (chekanovGenGradedSubspace deg₁ j).map L.toLinearMap =
        chekanovGenGradedSubspace deg₂ j := by
    intro j
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      change ∑ x : ι₁, v x • linProj ε₂.toAlgHom (equiv (FreeAlgebra.ι (ZMod 2) x)) ∈ _
      apply Submodule.sum_mem
      intro x _
      by_cases hx : deg₁ x = j
      · apply Submodule.smul_mem
        apply linProj_mem_gradedSubspace C₂ ε₂ j
        apply isTame.maps_gradedPiece j
        rw [← hx]
        exact chekanov_ι_mem_gradedPiece deg₁ x
      · rw [hv x hx, zero_smul]
        exact Submodule.zero_mem _
    · intro w hw
      refine ⟨L.symm w, ?_, L.apply_symm_apply w⟩
      change ∑ y : ι₂, w y • linProj ε₁.toAlgHom (equiv.symm (FreeAlgebra.ι (ZMod 2) y)) ∈ _
      apply Submodule.sum_mem
      intro y _
      by_cases hy : deg₂ y = j
      · apply Submodule.smul_mem
        apply linProj_mem_gradedSubspace C₁ ε₁ j
        apply isTame.symm.maps_gradedPiece j
        rw [← hy]
        exact chekanov_ι_mem_gradedPiece deg₂ y
      · rw [hw y hy, zero_smul]
        exact Submodule.zero_mem _
  have hZ : (chekanovLinearizedCycles C₁ ε₁ k).map L.toLinearMap =
      chekanovLinearizedCycles C₂ ε₂ k := by
    ext w
    simp only [Submodule.mem_map, chekanovLinearizedCycles, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hL_graded k]; exact ⟨v, hv1, rfl⟩
      · change chekanovLinearizedDiff C₂ ε₂ (L v) = 0
        rw [← hL_comm v, hv2, map_zero]
    · rintro ⟨hw1, hw2⟩
      refine ⟨L.symm w, ⟨?_, ?_⟩, L.apply_symm_apply w⟩
      · rw [← hL_graded k] at hw1
        rcases hw1 with ⟨v, hv, rfl⟩
        simpa using hv
      · apply L.injective
        rw [hL_comm, L.apply_symm_apply, hw2, map_zero]
  have hB : (chekanovLinearizedBoundaries C₁ ε₁ k).map L.toLinearMap =
      chekanovLinearizedBoundaries C₂ ε₂ k := by
    ext w
    simp only [Submodule.mem_map, chekanovLinearizedBoundaries]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨L v, ?_, (hL_comm v).symm⟩
      rw [← hL_graded (k + 1)]
      exact ⟨v, hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← hL_graded (k + 1)] at hu
      rcases hu with ⟨v, hv, rfl⟩
      exact ⟨chekanovLinearizedDiff C₁ ε₁ v, ⟨v, hv, rfl⟩, hL_comm v⟩
  rw [chekanovLinearizedPoincare_eq_sub, chekanovLinearizedPoincare_eq_sub]
  have hZfin := LinearEquiv.finrank_map_eq L (chekanovLinearizedCycles C₁ ε₁ k)
  have hBfin := LinearEquiv.finrank_map_eq L (chekanovLinearizedBoundaries C₁ ε₁ k)
  rw [hZ] at hZfin
  rw [hB] at hBfin
  rw [hZfin, hBfin]

public section

/-- Tame-isomorphism invariance of the Chekanov invariant `chekanovPoincareSet`. -/
theorem chekanovPoincareSet_of_tameIso.{u} {ι₁ ι₂ : Type u}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : LegendrianDiskComplex ι₁} {C₂ : LegendrianDiskComplex ι₂}
    (T : TameIso C₁ C₂) (hrot : C₁.rot = C₂.rot) :
    chekanovPoincareSet C₁ =
      (fun P k ↦ P (hrot.symm ▸ k)) ⁻¹' chekanovPoincareSet C₂ := by
  cases C₁ with | mk rot₁ deg₁ disks₁ dd₁ bd₁ =>
  cases C₂ with | mk rot₂ deg₂ disks₂ dd₂ bd₂ =>
  dsimp only at T hrot ⊢
  subst hrot
  ext P
  simp only [Set.mem_preimage]
  constructor
  · rintro ⟨ε₁, rfl⟩
    refine ⟨pullbackAugmentation T.symm ε₁, ?_⟩
    funext k
    exact linearizedPoincare_eq_of_tameIso T.symm ε₁ k
  · rintro ⟨ε₂, hP⟩
    refine ⟨pullbackAugmentation T ε₂, ?_⟩
    funext k
    simpa [hP] using linearizedPoincare_eq_of_tameIso T ε₂ k

end

end PaperLib.LowDimTopology.Contact
