/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
public import PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting
public import PaperLib.Algebra.KTheory.HomologyStability.FlagLinkAcyclicity
public import PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# High Acyclicity of the Split Unimodular Frame Complex over Dedekind Domains

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17; *J. Pure Appl. Algebra* **19**
(1980), 107–129), W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), and H. Bass
(*Publ. Math. IHÉS* **22** (1964), 5–60), this module proves under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the high acyclicity, transitive
`SL_N(R)` action, pure-block `SL_{N-(p+1)}(R)` stabilizer identification, and sharp low-rank
obstructions for the ordered split unimodular frame complex over arbitrary Dedekind domains:

* `SplitFrameComplex`: ordered simplicial complex of `SplitUnimodularFrame (p + 1) N R` with
  equivariant `GL_N(R)` / `SL_N(R)` simplicial actions (`splitFrameFace_actGL`,
  `boundary_splitChainActGL`, `augment_splitChainActGL`).
* `slSplitSimplexStabilizer`, `slSplitSimplexStabilizerMulEquiv`: pure-block isomorphism of the
  `SL_N(R)` stabilizer of `stdSplitSimplex p N R h` with `SL_{N - (p + 1)}(R)`.
* `exists_slElementary_simplexAct_eq_std`, `exists_sl_simplexAct_eq_std`,
  `sl_transitive_splitSimplex`: `SL_N(R)` transitivity on `p`-simplices for `p + 2 ≤ N`.
* `RestrictedSplitFrameComplex`, `restrictedSplitFrame_isAugmentedAcyclic`
  (`a + b + 3 * q + 5 ≤ N`), `splitFrameComplex_isAugmentedAcyclic` (`3 * q + 5 ≤ N`), and sharp
  degree-`0` acyclicity `splitFrameComplex_isAugmentedAcyclic_zero` (`3 ≤ N`).
* Sharpness counterexamples `not_isAugmentedAcyclic_zero_rank_two` (`N = 2`),
  `not_sl_transitive_top_simplex_int_two` (`p = 1, N = 2`), and concrete ground witnesses over
  `ℤ` and `ℚ` (`dedekindSplitFrameAcyclicity_ground_int_and_rat`).
-/

public noncomputable section

open IsDedekindDomain Matrix
open PaperLib.Algebra.KTheory.HomologyStability (hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.SuslinLinearStability
  (slElementarySubgroup mem_slElementarySubgroup_iff_toGL)
open PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction (bass_stable_two)
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex (HasBassStab)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame stdSplitFrame splitFrameAct splitFrameAct_one splitFrameAct_mul
    exists_slElementary_splitFrameAct_eq_stdSplitFrame splitFrameStabilizerSubgroup)
open PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting
open PaperLib.Algebra.KTheory.HomologyStability.FlagLinkAcyclicity
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.HomologyStability.DedekindSplitFrameAcyclicity

universe u

private theorem splitFrameAct_cols {k N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (u : SplitUnimodularFrame k N R) (a : Fin k) : (splitFrameAct g u).cols a = g.val *ᵥ u.cols a :=
  rfl

private theorem splitFrameAct_rows {k N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (u : SplitUnimodularFrame k N R) (a : Fin k) :
    (splitFrameAct g u).rows a = (g⁻¹).val.transpose *ᵥ u.rows a := rfl

private theorem stdSplitFrame_cols {k N : ℕ} {R : Type u} [CommRing R] (h : k ≤ N) (a : Fin k) :
    (stdSplitFrame k N R h).cols a = Pi.single (Fin.castLE h a) (1 : R) := rfl

private theorem stdSplitFrame_rows {k N : ℕ} {R : Type u} [CommRing R] (h : k ≤ N) (a : Fin k) :
    (stdSplitFrame k N R h).rows a = Pi.single (Fin.castLE h a) (1 : R) := rfl

/-! ### 1. The Split Unimodular Frame Complex and Equivariant `GL_N`/`SL_N` Actions -/

/-- Simplicial face map forgetting the `i`-th vector/covector pair of a split unimodular
`(p + 2)`-frame (`\label{def:hs-dsfa-complex}`). -/
@[expose] def splitFrameFace {p N : ℕ} {R : Type u} [CommRing R] (i : Fin (p + 2))
    (u : SplitUnimodularFrame (p + 2) N R) : SplitUnimodularFrame (p + 1) N R where
  cols := u.cols ∘ i.succAbove
  rows := u.rows ∘ i.succAbove
  biorthogonal a b := by
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      u.biorthogonal (i.succAbove a) (i.succAbove b)

/-- Simplicial identity `dᵢ ∘ d_{j+1} = dⱼ ∘ dᵢ` on `SplitUnimodularFrame`
(`\label{def:hs-dsfa-complex}`). -/
theorem splitFrameFace_comp_succ {p N : ℕ} {R : Type u} [CommRing R] {i j : Fin (p + 2)}
    (hij : i ≤ j) (u : SplitUnimodularFrame (p + 3) N R) :
    splitFrameFace i (splitFrameFace j.succ u) =
      splitFrameFace j (splitFrameFace i.castSucc u) := by
  have hidx : ∀ a : Fin (p + 1),
      j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := fun a ↦ by
    apply Fin.ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
    by_cases ha1 : (a : ℕ) < (i : ℕ)
    · simp [ha1, show (a : ℕ) < (j : ℕ) + 1 by omega, show (a : ℕ) < (j : ℕ) by omega]
    · by_cases ha3 : (a : ℕ) < (j : ℕ)
      · simp [ha1, ha3, show (a : ℕ) + 1 < (j : ℕ) + 1 by omega]
      · simp [ha1, ha3, show ¬ (a : ℕ) + 1 < (j : ℕ) + 1 by omega,
          show ¬ (a : ℕ) + 1 < (i : ℕ) by omega]
  exact SplitUnimodularFrame.ext (funext fun a ↦ congrArg u.cols (hidx a))
    (funext fun a ↦ congrArg u.rows (hidx a))

/-- The ordered split unimodular frame complex `SplitFrameComplex R N` whose `p`-simplices are
`SplitUnimodularFrame (p + 1) N R` (`\label{def:hs-dsfa-complex}`). -/
@[expose] def SplitFrameComplex (R : Type u) [CommRing R] (N : ℕ) :
    OrderedSimplicialComplex.{u} where
  simplex p := SplitUnimodularFrame (p + 1) N R
  face i u := splitFrameFace i u
  face_comp_succ hij u := splitFrameFace_comp_succ hij u

/-- Standard coordinate `p`-simplex in `SplitFrameComplex R N` for `p + 1 ≤ N`
(`\label{def:hs-dsfa-complex}`). -/
@[expose] def stdSplitSimplex (p N : ℕ) (R : Type u) [CommRing R] (h : p + 1 ≤ N) :
    (SplitFrameComplex R N).simplex p := stdSplitFrame (p + 1) N R h

/-- Left simplicial `GL_N(R)`-action on `p`-simplices of `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
@[expose] def splitSimplexActGL {p N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (u : (SplitFrameComplex R N).simplex p) : (SplitFrameComplex R N).simplex p := splitFrameAct g u

/-- Left simplicial `SL_N(R)`-action on `p`-simplices of `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
@[expose] def splitSimplexActSL {p N : ℕ} {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin N) R) (u : (SplitFrameComplex R N).simplex p) :
    (SplitFrameComplex R N).simplex p := splitFrameAct s.toGL u

private theorem splitSimplexActGL_one {p N : ℕ} {R : Type u} [CommRing R]
    (u : (SplitFrameComplex R N).simplex p) : splitSimplexActGL 1 u = u := splitFrameAct_one u

private theorem splitSimplexActGL_mul {p N : ℕ} {R : Type u} [CommRing R]
    (g₁ g₂ : GL (Fin N) R) (u : (SplitFrameComplex R N).simplex p) :
    splitSimplexActGL (g₁ * g₂) u = splitSimplexActGL g₁ (splitSimplexActGL g₂ u) :=
  splitFrameAct_mul g₁ g₂ u

/-- `GL_N(R)`-equivariance of simplicial faces on `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
theorem splitFrameFace_actGL {p N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (i : Fin (p + 2)) (u : (SplitFrameComplex R N).simplex (p + 1)) :
    (SplitFrameComplex R N).face i (splitSimplexActGL g u) =
      splitSimplexActGL g ((SplitFrameComplex R N).face i u) := SplitUnimodularFrame.ext rfl rfl

/-- `SL_N(R)`-equivariance of simplicial faces on `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
theorem splitFrameFace_actSL {p N : ℕ} {R : Type u} [CommRing R]
    (s : SpecialLinearGroup (Fin N) R) (i : Fin (p + 2))
    (u : (SplitFrameComplex R N).simplex (p + 1)) :
    (SplitFrameComplex R N).face i (splitSimplexActSL s u) =
      splitSimplexActSL s ((SplitFrameComplex R N).face i u) := splitFrameFace_actGL s.toGL i u

/-- Induced `GL_N(R)`-action on `p`-chains of `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
def splitChainActGL (p N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R) :
    (SplitFrameComplex R N).chain p →ₗ[ℤ] (SplitFrameComplex R N).chain p :=
  Finsupp.lmapDomain ℤ ℤ (splitSimplexActGL g)

/-- Induced `SL_N(R)`-action on `p`-chains of `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
def splitChainActSL (p N : ℕ) {R : Type u} [CommRing R] (s : SpecialLinearGroup (Fin N) R) :
    (SplitFrameComplex R N).chain p →ₗ[ℤ] (SplitFrameComplex R N).chain p :=
  splitChainActGL p N s.toGL

/-- `GL_N(R)`-equivariance of the simplicial boundary on `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
theorem boundary_splitChainActGL (p N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (z : (SplitFrameComplex R N).chain (p + 1)) :
    (SplitFrameComplex R N).boundary p (splitChainActGL (p + 1) N g z) =
      splitChainActGL p N g ((SplitFrameComplex R N).boundary p z) := by
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, ha, hb]) fun u c ↦ ?_
  rw [splitChainActGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    (SplitFrameComplex R N).boundary_single, (SplitFrameComplex R N).boundary_single,
    splitChainActGL, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, splitFrameFace_actGL]

/-- `GL_N(R)`-invariance of the augmentation on `SplitFrameComplex R N`
(`\label{def:hs-dsfa-complex}`). -/
@[scoped simp]
theorem augment_splitChainActGL (N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (z : (SplitFrameComplex R N).chain 0) :
    (SplitFrameComplex R N).augment (splitChainActGL 0 N g z) =
      (SplitFrameComplex R N).augment z := by
  refine Finsupp.induction_linear z (by simp)
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, ha, hb]) fun u c ↦ ?_
  rw [splitChainActGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    (SplitFrameComplex R N).augment_single, (SplitFrameComplex R N).augment_single]

/-- Unconditional surjectivity of augmentation on `SplitFrameComplex R N` for `1 ≤ N`
(`\label{thm:hs-dsfa-acyclic}`). -/
theorem surjective_splitFrameAugment (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    Function.Surjective (SplitFrameComplex R N).augment :=
  (SplitFrameComplex R N).surjective_augment_of_nonempty ⟨stdSplitSimplex 0 N R hN⟩

/-! ### 2. Pure-Block `SL_{N-(p+1)}(R)` Stabilizer and `SL_N(R)` Transitivity (`p + 2 ≤ N`) -/

/-- `SL_N(R)` stabilizer subgroup of `stdSplitSimplex p N R h` (`\label{def:hs-dsfa-sl-stab}`). -/
@[expose] def slSplitSimplexStabilizer (p N : ℕ) (R : Type u) [CommRing R] (h : p + 1 ≤ N) :
    Subgroup (SpecialLinearGroup (Fin N) R) :=
  (splitFrameStabilizerSubgroup (p + 1) N R h).comap SpecialLinearGroup.toGL

/-- Membership in `slSplitSimplexStabilizer` (`\label{def:hs-dsfa-sl-stab}`). -/
@[scoped simp]
theorem mem_slSplitSimplexStabilizer_iff {p N : ℕ} {R : Type u} [CommRing R] {h : p + 1 ≤ N}
    {s : SpecialLinearGroup (Fin N) R} :
    s ∈ slSplitSimplexStabilizer p N R h ↔
      splitSimplexActSL s (stdSplitSimplex p N R h) = stdSplitSimplex p N R h :=
  Iff.rfl

private def tailBlockEquiv {k m N : ℕ} (h : k + m = N) : Fin k ⊕ Fin m ≃ Fin N where
  toFun := Sum.elim (Fin.castLE (by omega)) (fun j ↦ ⟨k + j.val, by omega⟩)
  invFun p := if hp : p.val < k then Sum.inl ⟨p.val, hp⟩ else Sum.inr ⟨p.val - k, by omega⟩
  left_inv s := by
    rcases s with a | j
    · simp only [Sum.elim_inl, Fin.val_castLE, a.isLt, ↓reduceDIte]
    · simp only [Sum.elim_inr, Nat.not_lt.mpr (Nat.le_add_right k j.val), ↓reduceDIte,
        Nat.add_sub_cancel_left]
  right_inv p := by
    by_cases hp : p.val < k
    · simp only [hp, ↓reduceDIte, Sum.elim_inl]; exact Fin.ext rfl
    · simp only [hp, ↓reduceDIte, Sum.elim_inr]
      exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hp))

private def tailBlockMat {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin N) (Fin N) R :=
  Matrix.reindex (tailBlockEquiv h) (tailBlockEquiv h)
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0 M)

private theorem tailBlockMat_submatrix {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (M : Matrix (Fin m) (Fin m) R) :
    (tailBlockMat h M).submatrix (tailBlockEquiv h) (tailBlockEquiv h) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0 M := by
  ext x y; simp [tailBlockMat, Matrix.reindex_apply]

private theorem det_tailBlockMat {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (M : Matrix (Fin m) (Fin m) R) : (tailBlockMat h M).det = M.det := by
  rw [tailBlockMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

private theorem tailBlockMat_one {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N) :
    tailBlockMat h (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [tailBlockMat, Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem tailBlockMat_mul {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (M₁ M₂ : Matrix (Fin m) (Fin m) R) :
    tailBlockMat h M₁ * tailBlockMat h M₂ = tailBlockMat h (M₁ * M₂) := by
  rw [tailBlockMat, tailBlockMat, tailBlockMat, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp

private def tailBlockSL {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (t : SpecialLinearGroup (Fin m) R) : SpecialLinearGroup (Fin N) R :=
  ⟨tailBlockMat h t.1, (det_tailBlockMat h t.1).trans t.2⟩

private theorem tailBlockSL_toGL_inv {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (t : SpecialLinearGroup (Fin m) R) :
    (((tailBlockSL h t).toGL⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) =
      tailBlockMat h ((t.toGL⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
  have hm1 : tailBlockMat h t.1 * tailBlockMat h (t.toGL⁻¹).val = 1 :=
    (tailBlockMat_mul h _ _).trans ((congrArg (tailBlockMat h) (Units.mul_inv t.toGL)).trans
      (tailBlockMat_one h))
  have hm2 : tailBlockMat h (t.toGL⁻¹).val * tailBlockMat h t.1 = 1 :=
    (tailBlockMat_mul h _ _).trans ((congrArg (tailBlockMat h) (Units.inv_mul t.toGL)).trans
      (tailBlockMat_one h))
  exact congrArg Units.val (inv_eq_of_mul_eq_one_right (a := (tailBlockSL h t).toGL)
    (b := ⟨tailBlockMat h (t.toGL⁻¹).val, tailBlockMat h t.1, hm2, hm1⟩) (Units.ext hm1))

private theorem tailBlockSL_mem_stab {k m N : ℕ} {R : Type u} [CommRing R] (h : k + m = N)
    (t : SpecialLinearGroup (Fin m) R) :
    (tailBlockSL h t).toGL ∈ splitFrameStabilizerSubgroup k N R (by omega) := by
  have hne : ∀ (a : Fin k) (i : Fin m),
      (⟨k + i.val, by omega⟩ : Fin N) ≠ Fin.castLE (by omega) a := fun a i ↦
    Fin.ne_of_val_ne (by simp only [Fin.val_castLE]; have := a.isLt; omega)
  change splitFrameAct (tailBlockSL h t).toGL (stdSplitFrame k N R (by omega)) =
    stdSplitFrame k N R (by omega)
  ext a p
  · rw [splitFrameAct_cols, stdSplitFrame_cols, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Fin.castLE (by omega) a)
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Pi.single_eq_same, mul_one]
    change tailBlockMat h t.1 p (Fin.castLE (by omega) a) = _
    obtain ⟨x, rfl⟩ := (tailBlockEquiv h).surjective p
    have hsub := congrFun (congrFun (tailBlockMat_submatrix h t.1) x) (Sum.inl a)
    rcases x with b | i
    · simpa [tailBlockEquiv, Matrix.one_apply, Pi.single_apply,
        (Fin.castLE_injective (by omega : k ≤ N)).eq_iff, eq_comm] using hsub
    · simpa [tailBlockEquiv, Pi.single_eq_of_ne (hne a i)] using hsub
  · rw [splitFrameAct_rows, stdSplitFrame_rows, tailBlockSL_toGL_inv, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Fin.castLE (by omega) a)
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (fun hm ↦ absurd (Finset.mem_univ _) hm),
      Matrix.transpose_apply, Pi.single_eq_same, mul_one]
    obtain ⟨y, rfl⟩ := (tailBlockEquiv h).surjective p
    have hsub := congrFun (congrFun (tailBlockMat_submatrix h (t.toGL⁻¹).val) (Sum.inl a)) y
    rcases y with b | j
    · simpa [tailBlockEquiv, Matrix.one_apply, Pi.single_apply,
        (Fin.castLE_injective (by omega : k ≤ N)).eq_iff, eq_comm] using hsub
    · simpa [tailBlockEquiv, Pi.single_eq_of_ne (hne a j)] using hsub

private theorem stab_submatrix_fromBlocks {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    {g : GL (Fin N) R} (hg : g ∈ splitFrameStabilizerSubgroup k N R hkn) :
    (g.val).submatrix (tailBlockEquiv (by omega : k + (N - k) = N))
      (tailBlockEquiv (by omega : k + (N - k) = N)) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0
        (Matrix.of fun i j : Fin (N - k) ↦ g.val ⟨k + i.val, by omega⟩ ⟨k + j.val, by omega⟩) := by
  have hcol : ∀ (p : Fin N) (a : Fin k), g.val p (Fin.castLE hkn a) =
      if p = Fin.castLE hkn a then 1 else 0 := fun p a ↦ by
    have hc := congrFun (congrFun (congrArg SplitUnimodularFrame.cols hg) a) p
    rw [splitFrameAct_cols, stdSplitFrame_cols, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Fin.castLE hkn a) (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), Pi.single_eq_same, mul_one] at hc
    simpa [Pi.single_apply, eq_comm] using hc
  have hrow : ∀ (a : Fin k) (q : Fin N), g.val (Fin.castLE hkn a) q =
      if Fin.castLE hkn a = q then 1 else 0 := fun a q ↦ by
    have hr := congrFun (congrFun (congrArg SplitUnimodularFrame.rows (inv_mem hg)) a) q
    rw [splitFrameAct_rows, stdSplitFrame_rows, inv_inv, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Fin.castLE hkn a) (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.transpose_apply, Pi.single_eq_same,
      mul_one] at hr
    simpa [Pi.single_apply, eq_comm] using hr
  ext x y; rw [Matrix.submatrix_apply]
  rcases x with a | i <;> rcases y with b | j
  · simp [tailBlockEquiv, hrow, (Fin.castLE_injective hkn).eq_iff, Matrix.one_apply]
  · have hne : Fin.castLE hkn a ≠ (⟨k + j.val, by omega⟩ : Fin N) :=
      Fin.ne_of_val_ne (by simp only [Fin.val_castLE]; have := a.isLt; omega)
    simp [tailBlockEquiv, hrow, hne]
  · have hne : (⟨k + i.val, by omega⟩ : Fin N) ≠ Fin.castLE hkn b :=
      Fin.ne_of_val_ne (by simp only [Fin.val_castLE]; have := b.isLt; omega)
    simp [tailBlockEquiv, hcol, hne]
  · rfl

/-- **Pure-Block `SL` Stabilizer Isomorphism**: for every commutative ring `R` and `p + 1 ≤ N`,
`slSplitSimplexStabilizer p N R h` is canonically isomorphic to `SL_{N - (p + 1)}(R)`
(`\label{thm:hs-dsfa-sl-stab}`). -/
def slSplitSimplexStabilizerMulEquiv (p N : ℕ) (R : Type u) [CommRing R] (h : p + 1 ≤ N) :
    slSplitSimplexStabilizer p N R h ≃* SpecialLinearGroup (Fin (N - (p + 1))) R :=
  let hsum : (p + 1) + (N - (p + 1)) = N := by omega
  let subM : slSplitSimplexStabilizer p N R h → Matrix (Fin (N - (p + 1))) (Fin (N - (p + 1))) R :=
    fun s ↦ Matrix.of fun i j ↦
      (s.1 : Matrix (Fin N) (Fin N) R) ⟨(p + 1) + i.val, by omega⟩ ⟨(p + 1) + j.val, by omega⟩
  { toFun := fun s ↦ ⟨subM s, by
      have hd := congrArg Matrix.det (stab_submatrix_fromBlocks h s.2)
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        one_mul] at hd
      exact hd.symm.trans s.1.prop⟩
    invFun := fun t ↦ ⟨tailBlockSL hsum t, tailBlockSL_mem_stab hsum t⟩
    left_inv := fun s ↦ Subtype.ext (Subtype.ext (Matrix.ext fun a b ↦ by
      have hre := congrFun (congrFun (congrArg (Matrix.reindex (tailBlockEquiv hsum)
        (tailBlockEquiv hsum)) (stab_submatrix_fromBlocks h s.2)) a) b
      simpa [subM, tailBlockSL, tailBlockMat, Matrix.reindex_apply] using hre.symm))
    right_inv := fun t ↦ Subtype.ext (Matrix.ext fun i j ↦ by
      have hsub := congrFun (congrFun (tailBlockMat_submatrix hsum t.1) (Sum.inr i)) (Sum.inr j)
      simpa [subM, tailBlockSL, tailBlockEquiv] using hsub)
    map_mul' := fun s₁ s₂ ↦ Subtype.ext (by
      change subM (s₁ * s₂) = subM s₁ * subM s₂
      have hmul : (s₁.1.toGL.val).submatrix (tailBlockEquiv hsum) (tailBlockEquiv hsum) *
          (s₂.1.toGL.val).submatrix (tailBlockEquiv hsum) (tailBlockEquiv hsum) =
          ((s₁.1.toGL * s₂.1.toGL).val).submatrix (tailBlockEquiv hsum) (tailBlockEquiv hsum) :=
        Matrix.submatrix_mul_equiv _ _ _ _ _
      rw [stab_submatrix_fromBlocks h s₁.2, stab_submatrix_fromBlocks h s₂.2,
        stab_submatrix_fromBlocks h (mul_mem s₁.2 s₂.2), Matrix.fromBlocks_multiply] at hmul
      ext i j; simpa [subM, Matrix.fromBlocks_apply₂₂] using
        (congrFun (congrFun hmul (Sum.inr i)) (Sum.inr j)).symm) }

private theorem exists_sl2_splitFrameAct_eq_std {R : Type u} [CommRing R]
    (u : SplitUnimodularFrame 1 2 R) :
    ∃ s : SpecialLinearGroup (Fin 2) R,
      splitFrameAct s.toGL u = stdSplitFrame 1 2 R (by decide) := by
  let a := u.cols 0 0; let b := u.cols 0 1; let c := u.rows 0 0; let d := u.rows 0 1
  have hbi : c * a + d * b = 1 := by simpa [a, b, c, d, Fin.sum_univ_two] using u.biorthogonal 0 0
  let M : Matrix (Fin 2) (Fin 2) R := ![![c, d], ![-b, a]]
  let Nmat : Matrix (Fin 2) (Fin 2) R := ![![a, -d], ![b, c]]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linear_combination hbi
  let s : SpecialLinearGroup (Fin 2) R := ⟨M, hdet⟩
  have hMN : M * Nmat = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [M, Nmat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.mk_one, Fin.zero_eta,
      ↓reduceIte, Fin.reduceEq] <;> first | linear_combination hbi | ring
  have hNM : Nmat * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [M, Nmat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.mk_one, Fin.zero_eta,
      ↓reduceIte, Fin.reduceEq] <;> first | linear_combination hbi | ring
  have hMinv : ((s.toGL⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = Nmat :=
    congrArg Units.val (inv_eq_of_mul_eq_one_right (b := ⟨Nmat, M, hNM, hMN⟩) (Units.ext hMN))
  refine ⟨s, ?_⟩
  ext x m <;> rw [Subsingleton.elim x 0]
  · rw [splitFrameAct_cols, stdSplitFrame_cols]
    change (M *ᵥ u.cols 0) m = (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) m
    fin_cases m <;> simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), a, b] <;>
      first | linear_combination hbi | ring
  · rw [splitFrameAct_rows, stdSplitFrame_rows, hMinv]
    change (Nmat.transpose *ᵥ u.rows 0) m = (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) m
    rw [Matrix.mulVec_transpose]
    fin_cases m <;> simp only [Nmat, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), c, d] <;>
      first | linear_combination hbi | ring

/-- Elementary transitivity on `p`-simplices of `SplitFrameComplex R N` for `p + 3 ≤ N`
(`\label{thm:hs-dsfa-sl-trans}`). -/
theorem exists_slElementary_simplexAct_eq_std {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {p N : ℕ} (hN : p + 3 ≤ N) (u : (SplitFrameComplex R N).simplex p) :
    ∃ s ∈ slElementarySubgroup N R,
      splitSimplexActSL s u = stdSplitSimplex p N R (by omega) :=
  exists_slElementary_splitFrameAct_eq_stdSplitFrame (by omega : (p + 1) + 2 ≤ N) u

/-- **`SL_N(R)` Transitivity on `p`-Simplices (`p + 2 ≤ N`)**: over any commutative ring `R` with
`Ring.HasStableRange 2 R`, every `p`-simplex of `SplitFrameComplex R N` lies in the `SL_N(R)`-orbit
of `stdSplitSimplex p N R` whenever `p + 2 ≤ N` (`\label{thm:hs-dsfa-sl-trans}`). -/
theorem exists_sl_simplexAct_eq_std {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {p N : ℕ} (hN : p + 2 ≤ N) (u : (SplitFrameComplex R N).simplex p) :
    ∃ s : SpecialLinearGroup (Fin N) R,
      splitSimplexActSL s u = stdSplitSimplex p N R (by omega) := by
  by_cases h3 : p + 3 ≤ N
  · obtain ⟨s, -, hs⟩ := exists_slElementary_simplexAct_eq_std h3 u
    exact ⟨s, hs⟩
  · have hEq : N = p + 2 := by omega
    subst hEq
    cases p with
    | zero => exact exists_sl2_splitFrameAct_eq_std u
    | succ k =>
      let uInit : SplitUnimodularFrame (k + 1) (k + 3) R :=
        { cols := fun a ↦ u.cols a.castSucc
          rows := fun a ↦ u.rows a.castSucc
          biorthogonal := fun a b ↦ by
            simpa only [(Fin.castSucc_injective (k + 1)).eq_iff] using
              u.biorthogonal a.castSucc b.castSucc }
      obtain ⟨s₁, -, hs₁⟩ :=
        exists_slElementary_splitFrameAct_eq_stdSplitFrame (by omega : (k + 1) + 2 ≤ k + 3) uInit
      let u₁ : SplitUnimodularFrame (k + 2) (k + 3) R := splitFrameAct s₁.toGL u
      have hu₁_init : ∀ a : Fin (k + 1),
          u₁.cols a.castSucc = Pi.single (Fin.castLE (by omega) a) (1 : R) ∧
          u₁.rows a.castSucc = Pi.single (Fin.castLE (by omega) a) (1 : R) := fun a ↦
        ⟨congrFun (congrArg SplitUnimodularFrame.cols hs₁) a,
         congrFun (congrArg SplitUnimodularFrame.rows hs₁) a⟩
      have hu₁_head : ∀ m : Fin (k + 3), m.val < k + 1 →
          u₁.cols (Fin.last (k + 1)) m = 0 ∧ u₁.rows (Fin.last (k + 1)) m = 0 := fun m hm ↦ by
        let a : Fin (k + 1) := ⟨m.val, hm⟩
        have ham : Fin.castLE (by omega : k + 1 ≤ k + 3) a = m := Fin.ext rfl
        have h1 := u₁.biorthogonal a.castSucc (Fin.last (k + 1))
        have h2 := u₁.biorthogonal (Fin.last (k + 1)) a.castSucc
        simp only [Fin.castSucc_ne_last, (Fin.castSucc_ne_last a).symm, ↓reduceIte,
          (hu₁_init a).1, (hu₁_init a).2, ham] at h1 h2
        rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
          (fun h ↦ absurd (Finset.mem_univ m) h), Pi.single_eq_same, one_mul] at h1
        rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
          (fun h ↦ absurd (Finset.mem_univ m) h), Pi.single_eq_same, mul_one] at h2
        exact ⟨h1, h2⟩
      let tailIdx : Fin 2 → Fin (k + 3) := fun j ↦ ⟨(k + 1) + j.val, by omega⟩
      have htailIdx_inj : Function.Injective tailIdx :=
        fun _ _ hj ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))
      let emb : Fin 2 ↪ Fin (k + 3) := ⟨tailIdx, htailIdx_inj⟩
      let uTail : SplitUnimodularFrame 1 2 R :=
        { cols := fun _ j ↦ u₁.cols (Fin.last (k + 1)) (tailIdx j)
          rows := fun _ j ↦ u₁.rows (Fin.last (k + 1)) (tailIdx j)
          biorthogonal := fun a b ↦ by
            rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp only [↓reduceIte]
            have hbi := u₁.biorthogonal (Fin.last (k + 1)) (Fin.last (k + 1))
            simp only [↓reduceIte] at hbi; rw [← hbi]
            change (∑ j : Fin 2, u₁.rows (Fin.last (k + 1)) (emb j) *
              u₁.cols (Fin.last (k + 1)) (emb j)) = _
            rw [← Finset.sum_map Finset.univ emb
              (fun m ↦ u₁.rows (Fin.last (k + 1)) m * u₁.cols (Fin.last (k + 1)) m)]
            refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not ↦ ?_
            by_cases hm : m.val < k + 1
            · rw [(hu₁_head m hm).2, zero_mul]
            · exact absurd (Finset.mem_map.mpr ⟨⟨m.val - (k + 1), by omega⟩, Finset.mem_univ _,
                Fin.ext (show (k + 1) + (m.val - (k + 1)) = m.val by omega)⟩) hm_not }
      obtain ⟨sTail, hsTail⟩ := exists_sl2_splitFrameAct_eq_std uTail
      have hk2 : (k + 1) + 2 = k + 3 := by omega
      let s₂ : SpecialLinearGroup (Fin (k + 3)) R := tailBlockSL hk2 sTail
      have hs₂_stab : s₂.toGL ∈ splitFrameStabilizerSubgroup (k + 1) (k + 3) R (by omega) :=
        tailBlockSL_mem_stab hk2 sTail
      have hblock_mulVec : ∀ (B : Matrix (Fin 2) (Fin 2) R) (v : Fin (k + 3) → R),
          (∀ m : Fin (k + 3), m.val < k + 1 → v m = 0) →
          (B *ᵥ (fun j ↦ v (tailIdx j)) = Pi.single 0 (1 : R)) →
          ∀ m : Fin (k + 3), (tailBlockMat hk2 B *ᵥ v) m =
            (Pi.single (Fin.castLE (by omega) (Fin.last (k + 1))) (1 : R) : Fin (k + 3) → R) m := by
        intro B v hv hBv m; rw [Matrix.mulVec, dotProduct]
        have htail_entry : ∀ x y : Fin (k + 1) ⊕ Fin 2,
            tailBlockMat hk2 B (tailBlockEquiv hk2 x) (tailBlockEquiv hk2 y) =
              Matrix.fromBlocks (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) 0 0 B x y := fun x y ↦
          congrFun (congrFun (tailBlockMat_submatrix hk2 B) x) y
        by_cases hm : m.val < k + 1
        · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          by_cases hq : q.val < k + 1
          · rw [hv q hq, mul_zero]
          · have hm_eq : m = tailBlockEquiv hk2 (Sum.inl ⟨m.val, hm⟩) := Fin.ext rfl
            have hq_eq : q = tailBlockEquiv hk2 (Sum.inr ⟨q.val - (k + 1), by omega⟩) :=
              Fin.ext (by simp only [tailBlockEquiv, Equiv.coe_fn_mk, Sum.elim_inr]; omega)
            rw [hm_eq, hq_eq, htail_entry, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul]
        · rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
          · rw [Finset.sum_map]
            have hm_eq : m = tailBlockEquiv hk2 (Sum.inr ⟨m.val - (k + 1), by omega⟩) :=
              Fin.ext (by simp only [tailBlockEquiv, Equiv.coe_fn_mk, Sum.elim_inr]; omega)
            have hterm : ∀ j : Fin 2, tailBlockMat hk2 B m (emb j) * v (emb j) =
                B ⟨m.val - (k + 1), by omega⟩ j * v (tailIdx j) := fun j ↦ by
              conv_lhs => rw [hm_eq]
              rw [show emb j = tailBlockEquiv hk2 (Sum.inr j) from rfl, htail_entry,
                Matrix.fromBlocks_apply₂₂]; rfl
            rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
            change (B *ᵥ fun j ↦ v (tailIdx j)) ⟨m.val - (k + 1), by omega⟩ = _; rw [hBv]
            by_cases hm_eq' : m.val = k + 1
            · rw [show (⟨m.val - (k + 1), by omega⟩ : Fin 2) = 0 from Fin.ext (by dsimp; omega),
                show m = Fin.castLE (by omega) (Fin.last (k + 1)) from Fin.ext hm_eq',
                Pi.single_eq_same, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)),
                Pi.single_eq_of_ne (Fin.ne_of_val_ne (by
                  simp only [Fin.val_castLE, Fin.val_last, ne_eq]; exact hm_eq'))]
          · intro q _ hq_not
            by_cases hq : q.val < k + 1
            · rw [hv q hq, mul_zero]
            · exact absurd (Finset.mem_map.mpr ⟨⟨q.val - (k + 1), by omega⟩, Finset.mem_univ _,
                Fin.ext (show (k + 1) + (q.val - (k + 1)) = q.val by omega)⟩) hq_not
      refine ⟨s₂ * s₁, ?_⟩
      change splitSimplexActGL (s₂ * s₁).toGL u = stdSplitFrame (k + 2) (k + 3) R (by omega)
      rw [map_mul, splitSimplexActGL_mul]
      change splitFrameAct s₂.toGL u₁ = stdSplitFrame (k + 2) (k + 3) R (by omega)
      have hfix : splitFrameAct s₂.toGL (stdSplitFrame (k + 1) (k + 3) R (by omega)) =
          stdSplitFrame (k + 1) (k + 3) R (by omega) := hs₂_stab
      ext x m
      · refine Fin.lastCases ?_ (fun a ↦ ?_) x
        · exact hblock_mulVec sTail.1 (u₁.cols (Fin.last (k + 1))) (fun q hq ↦ (hu₁_head q hq).1)
            (congrFun (congrArg SplitUnimodularFrame.cols hsTail) 0) m
        · rw [splitFrameAct_cols, stdSplitFrame_cols, (hu₁_init a).1]
          exact congrFun (congrFun (congrArg SplitUnimodularFrame.cols hfix) a) m
      · refine Fin.lastCases ?_ (fun a ↦ ?_) x
        · have htr : (tailBlockMat hk2 ((sTail.toGL⁻¹ : GL (Fin 2) R) : Matrix _ _ R)).transpose =
              tailBlockMat hk2 ((sTail.toGL⁻¹ : GL (Fin 2) R) : Matrix _ _ R).transpose := by
            ext p q; simp only [tailBlockMat, Matrix.reindex_apply, Matrix.transpose_apply,
              Matrix.submatrix_apply]
            rcases (tailBlockEquiv hk2).symm p with a' | i <;>
              rcases (tailBlockEquiv hk2).symm q with b' | j <;>
              simp [Matrix.one_apply, eq_comm]
          rw [splitFrameAct_rows, stdSplitFrame_rows, tailBlockSL_toGL_inv hk2 sTail, htr]
          exact hblock_mulVec ((sTail.toGL⁻¹ : GL (Fin 2) R) : Matrix _ _ R).transpose
            (u₁.rows (Fin.last (k + 1))) (fun q hq ↦ (hu₁_head q hq).2)
            (congrFun (congrArg SplitUnimodularFrame.rows hsTail) 0) m
        · rw [splitFrameAct_rows, stdSplitFrame_rows, (hu₁_init a).2]
          exact congrFun (congrFun (congrArg SplitUnimodularFrame.rows hfix) a) m

/-- **Pairwise `SL_N(R)` Transitivity (`p + 2 ≤ N`)**: any two `p`-simplices of
`SplitFrameComplex R N` lie in the same `SL_N(R)`-orbit whenever `Ring.HasStableRange 2 R` and
`p + 2 ≤ N` (`\label{thm:hs-dsfa-sl-trans}`). -/
theorem sl_transitive_splitSimplex {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {p N : ℕ} (hN : p + 2 ≤ N) (u v : (SplitFrameComplex R N).simplex p) :
    ∃ s : SpecialLinearGroup (Fin N) R, splitSimplexActSL s u = v := by
  obtain ⟨s₁, h₁⟩ := exists_sl_simplexAct_eq_std hN u
  obtain ⟨s₂, h₂⟩ := exists_sl_simplexAct_eq_std hN v
  refine ⟨s₂⁻¹ * s₁, ?_⟩
  change splitSimplexActGL (s₂⁻¹ * s₁).toGL u = v
  rw [map_mul, map_inv, splitSimplexActGL_mul]
  change splitSimplexActGL s₂.toGL⁻¹ (splitSimplexActSL s₁ u) = v
  rw [h₁, ← h₂]
  change splitSimplexActGL s₂.toGL⁻¹ (splitSimplexActGL s₂.toGL v) = v
  rw [← splitSimplexActGL_mul, inv_mul_cancel, splitSimplexActGL_one]

/-- Specialization of `sl_transitive_splitSimplex` to any Dedekind domain `R`
(`\label{thm:hs-dsfa-sl-trans}`). -/
theorem sl_transitive_splitSimplex_of_isDedekindDomain (R : Type u) [CommRing R]
    [IsDedekindDomain R] {p N : ℕ} (hN : p + 2 ≤ N) (u v : (SplitFrameComplex R N).simplex p) :
    ∃ s : SpecialLinearGroup (Fin N) R, splitSimplexActSL s u = v := by
  have _ : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact sl_transitive_splitSimplex hN u v

/-! ### 3. High Acyclicity of `SplitFrameComplex R N` over Dedekind Domains -/

/-- Vertices of `SplitFrameComplex R N` (`1`-frames in `R^N`) (`\label{def:hs-dsfa-restricted}`). -/
abbrev SplitVertex (R : Type u) [CommRing R] (N : ℕ) : Type u :=
  SplitUnimodularFrame 1 N R

/-- Biorthogonality relation on `SplitVertex R N` (`\label{def:hs-dsfa-restricted}`). -/
@[expose] def splitCompat {R : Type u} [CommRing R] {N : ℕ} (x y : SplitVertex R N) : Prop :=
  (∑ m : Fin N, x.rows 0 m * y.cols 0 m) = 0 ∧ (∑ m : Fin N, y.rows 0 m * x.cols 0 m) = 0

private theorem splitCompat_symm {R : Type u} [CommRing R] {N : ℕ} {x y : SplitVertex R N}
    (h : splitCompat x y) : splitCompat y x :=
  ⟨h.2, h.1⟩

/-- Orthogonality predicate cutting out split vertices annihilated by vectors `A` and covectors `B`
(`\label{def:hs-dsfa-restricted}`). -/
@[expose] def splitOrthoPred {R : Type u} [CommRing R] {N a b : ℕ} (A : Fin a → Fin N → R)
    (B : Fin b → Fin N → R) (x : SplitVertex R N) : Prop :=
  (∀ i : Fin a, (∑ m : Fin N, x.rows 0 m * A i m) = 0) ∧
    (∀ j : Fin b, (∑ m : Fin N, B j m * x.cols 0 m) = 0)

/-- Restricted split unimodular frame complex `RestrictedSplitFrameComplex R N A B`
(`\label{def:hs-dsfa-restricted}`). -/
@[expose] def RestrictedSplitFrameComplex (R : Type u) [CommRing R] (N : ℕ) {a b : ℕ}
    (A : Fin a → Fin N → R) (B : Fin b → Fin N → R) : OrderedSimplicialComplex.{u} :=
  SubFlagComplex (SplitVertex R N) splitCompat (splitOrthoPred A B)

private def splitFrameToFlagIso (R : Type u) [CommRing R] (N : ℕ) :
    OrderedSimplicialComplex.Iso (SplitFrameComplex R N)
      (FlagComplex (SplitVertex R N) splitCompat) where
  equiv p :=
    { toFun := fun u ↦
        { verts := fun a ↦
            { cols := fun _ ↦ u.cols a
              rows := fun _ ↦ u.rows a
              biorthogonal := fun x y ↦ by
                rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
                simpa using u.biorthogonal a a }
          pairwise := fun a b hab ↦
            ⟨by simpa [hab] using u.biorthogonal a b,
             by simpa [hab.symm] using u.biorthogonal b a⟩ }
      invFun := fun σ ↦
        { cols := fun a ↦ (σ.verts a).cols 0
          rows := fun a ↦ (σ.verts a).rows 0
          biorthogonal := fun a b ↦ by
            by_cases hab : a = b
            · subst hab; simpa using (σ.verts a).biorthogonal 0 0
            · simpa [hab] using (σ.pairwise a b hab).1 }
      left_inv := fun _ ↦ SplitUnimodularFrame.ext rfl rfl
      right_inv := fun σ ↦ FlagSimplex.ext (funext fun a ↦
        SplitUnimodularFrame.ext (funext fun x ↦ congrArg (σ.verts a).cols (Subsingleton.elim 0 x))
          (funext fun x ↦ congrArg (σ.verts a).rows (Subsingleton.elim 0 x))) }
  map_face _ _ := FlagSimplex.ext rfl

private theorem dotProduct_glAct {R : Type u} [CommRing R] {N : ℕ} (g : GL (Fin N) R)
    (w v : Fin N → R) :
    (∑ m : Fin N, ((g⁻¹).val.transpose *ᵥ w) m * (g.val *ᵥ v) m) = ∑ m : Fin N, w m * v m := by
  change dotProduct ((g⁻¹).val.transpose *ᵥ w) (g.val *ᵥ v) = dotProduct w v
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul,
    Matrix.vecMul_one]

private theorem splitCompat_actGL {R : Type u} [CommRing R] {N : ℕ} (g : GL (Fin N) R)
    (x y : SplitVertex R N) :
    splitCompat (splitFrameAct g x) (splitFrameAct g y) ↔ splitCompat x y := by
  simp only [splitCompat, splitFrameAct_cols, splitFrameAct_rows, dotProduct_glAct]

private def padZeroVec {R : Type u} [CommRing R] {m N : ℕ} (v : Fin (N - m) → R) : Fin N → R :=
  fun p ↦ if hp : m ≤ p.val then v ⟨p.val - m, by omega⟩ else 0

private def dropHeadVec {R : Type u} {m N : ℕ} (v : Fin N → R) : Fin (N - m) → R :=
  fun j ↦ v ⟨m + j.val, by omega⟩

private theorem dotProduct_padZero {R : Type u} [CommRing R] {m N : ℕ} (h : m ≤ N)
    (w : Fin N → R) (v : Fin (N - m) → R) :
    (∑ p : Fin N, w p * padZeroVec (m := m) v p) =
      ∑ j : Fin (N - m), dropHeadVec (m := m) w j * v j := by
  let fEmb : Fin (N - m) → Fin N := fun j ↦ ⟨m + j.val, by omega⟩
  have hfEmb : Function.Injective fEmb :=
    fun _ _ hj ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))
  let emb : Fin (N - m) ↪ Fin N := ⟨fEmb, hfEmb⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [emb, Function.Embedding.coeFn_mk, fEmb, padZeroVec, dropHeadVec,
      show m ≤ m + j.val from Nat.le_add_right m j.val, dite_true]
    rw [show (⟨m + j.val - m, by omega⟩ : Fin (N - m)) = j from Fin.ext (by dsimp; omega)]
  · intro p _ hp_not; by_cases hp : m ≤ p.val
    · exact absurd (Finset.mem_map.mpr ⟨⟨p.val - m, by omega⟩, Finset.mem_univ _,
        Fin.ext (show m + (p.val - m) = p.val by omega)⟩) hp_not
    · simp [padZeroVec, hp]

private theorem dotProduct_padZero_left {R : Type u} [CommRing R] {m N : ℕ} (h : m ≤ N)
    (w : Fin (N - m) → R) (v : Fin N → R) :
    (∑ p : Fin N, padZeroVec (m := m) w p * v p) =
      ∑ j : Fin (N - m), w j * dropHeadVec (m := m) v j := by
  simpa only [mul_comm] using dotProduct_padZero h v w

private theorem dropHeadVec_padZeroVec {R : Type u} [CommRing R] {m N : ℕ}
    (v : Fin (N - m) → R) : dropHeadVec (m := m) (padZeroVec (m := m) v) = v :=
  funext fun j ↦ by
    simp only [dropHeadVec, padZeroVec, Nat.le_add_right, dite_true]
    exact congrArg v (Fin.ext (show m + j.val - m = j.val by omega))

private theorem padZeroVec_dropHeadVec {R : Type u} [CommRing R] {m N : ℕ} {v : Fin N → R}
    (hv : ∀ p : Fin N, p.val < m → v p = 0) :
    padZeroVec (m := m) (dropHeadVec (m := m) v) = v :=
  funext fun p ↦ by
    by_cases hp : m ≤ p.val
    · simp only [padZeroVec, dropHeadVec, hp, dite_true]
      exact congrArg v (Fin.ext (show m + (p.val - m) = p.val by omega))
    · simp only [padZeroVec, hp, dite_false]; exact (hv p (Nat.lt_of_not_ge hp)).symm

private theorem dotProduct_padZero_both {R : Type u} [CommRing R] {m N : ℕ} (h : m ≤ N)
    (w v : Fin (N - m) → R) :
    (∑ p : Fin N, padZeroVec (m := m) w p * padZeroVec (m := m) v p) =
      ∑ j : Fin (N - m), w j * v j := by rw [dotProduct_padZero h, dropHeadVec_padZeroVec]

private theorem goodLinkRestrictedIso {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {N a b m : ℕ} (hmN : m + 2 ≤ N) (A : Fin a → Fin N → R) (B : Fin b → Fin N → R)
    (x₀ : { v : SplitVertex R N // splitOrthoPred A B v })
    (σ : Fin m → { v : SplitVertex R N // splitOrthoPred A B v })
    (hσ : ∀ i j : Fin m, i ≠ j → splitCompat (σ i).1 (σ j).1) :
    ∃ (A' : Fin (a + 1) → Fin (N - m) → R) (B' : Fin (b + 1) → Fin (N - m) → R),
      Nonempty (OrderedSimplicialComplex.Iso
        (RestrictedSplitFrameComplex R (N - m) A' B')
        (GoodLink { v : SplitVertex R N // splitOrthoPred A B v }
          (fun x y ↦ splitCompat x.1 y.1) (fun v ↦ splitCompat x₀.1 v.1) σ)) := by
  have hm_le : m ≤ N := by omega
  let uσ : SplitUnimodularFrame m N R :=
    { cols := fun i ↦ (σ i).1.cols 0
      rows := fun i ↦ (σ i).1.rows 0
      biorthogonal := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; simpa using (σ i).1.biorthogonal 0 0
        · simpa [hij] using (hσ i j hij).1 }
  obtain ⟨s, -, hs⟩ := exists_slElementary_splitFrameAct_eq_stdSplitFrame hmN uσ
  let g : GL (Fin N) R := s.toGL
  let A_ext : Fin (a + 1) → Fin N → R := Fin.snoc A (x₀.1.cols 0)
  let B_ext : Fin (b + 1) → Fin N → R := Fin.snoc B (x₀.1.rows 0)
  let A' : Fin (a + 1) → Fin (N - m) → R := fun i ↦ dropHeadVec (m := m) (g.val *ᵥ A_ext i)
  let B' : Fin (b + 1) → Fin (N - m) → R :=
    fun j ↦ dropHeadVec (m := m) ((g⁻¹).val.transpose *ᵥ B_ext j)
  have hcompat_std : ∀ y : SplitVertex R N,
      (∀ l : Fin m, splitCompat y (splitFrameAct g (σ l).1)) ↔
        ∀ p : Fin N, p.val < m → y.cols 0 p = 0 ∧ y.rows 0 p = 0 := fun y ↦ by
    have hgl : ∀ l : Fin m,
        (splitFrameAct g (σ l).1).cols 0 = Pi.single (Fin.castLE hm_le l) (1 : R) ∧
        (splitFrameAct g (σ l).1).rows 0 = Pi.single (Fin.castLE hm_le l) (1 : R) := fun l ↦
      ⟨congrFun (congrArg SplitUnimodularFrame.cols hs) l,
       congrFun (congrArg SplitUnimodularFrame.rows hs) l⟩
    have hsum_single : ∀ (f : Fin N → R) (p : Fin N),
        (∑ x : Fin N, f x * (Pi.single p (1 : R) : Fin N → R) x) = f p := fun f p ↦ by
      rw [Finset.sum_eq_single p (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ p) h), Pi.single_eq_same, mul_one]
    have hsum_single' : ∀ (f : Fin N → R) (p : Fin N),
        (∑ x : Fin N, (Pi.single p (1 : R) : Fin N → R) x * f x) = f p := fun f p ↦ by
      simpa only [mul_comm] using hsum_single f p
    refine ⟨fun h p hp ↦ ?_, fun h l ↦ ?_⟩
    · let l : Fin m := ⟨p.val, hp⟩
      have hlp : Fin.castLE hm_le l = p := Fin.ext rfl
      obtain ⟨h1, h2⟩ := h l
      rw [(hgl l).1, hlp, hsum_single] at h1; rw [(hgl l).2, hlp, hsum_single'] at h2
      exact ⟨h2, h1⟩
    · rw [splitCompat, (hgl l).1, (hgl l).2, hsum_single, hsum_single']
      exact ⟨(h _ l.isLt).2, (h _ l.isLt).1⟩
  let padVert : SplitVertex R (N - m) → SplitVertex R N := fun v ↦
    { cols := fun _ ↦ padZeroVec (m := m) (v.cols 0)
      rows := fun _ ↦ padZeroVec (m := m) (v.rows 0)
      biorthogonal := fun x y ↦ by
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
        simpa [dotProduct_padZero_both hm_le] using v.biorthogonal 0 0 }
  let dropVert : ∀ y : SplitVertex R N,
      (∀ p : Fin N, p.val < m → y.cols 0 p = 0 ∧ y.rows 0 p = 0) → SplitVertex R (N - m) :=
    fun y hy ↦
    { cols := fun _ ↦ dropHeadVec (m := m) (y.cols 0)
      rows := fun _ ↦ dropHeadVec (m := m) (y.rows 0)
      biorthogonal := fun a b ↦ by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        have hbi := y.biorthogonal 0 0
        rw [← padZeroVec_dropHeadVec (fun p hp ↦ (hy p hp).1),
          ← padZeroVec_dropHeadVec (fun p hp ↦ (hy p hp).2), dotProduct_padZero_both hm_le] at hbi
        exact hbi }
  let eV : { v : SplitVertex R (N - m) // splitOrthoPred A' B' v } ≃
      { v : { u : SplitVertex R N // splitOrthoPred A B u } //
        splitCompat x₀.1 v.1 ∧ ∀ l : Fin m, splitCompat v.1 (σ l).1 } :=
    { toFun := fun v ↦
        let w := splitFrameAct g⁻¹ (padVert v.1)
        have hgw : splitFrameAct g w = padVert v.1 := by
          rw [← splitFrameAct_mul, mul_inv_cancel, splitFrameAct_one]
        have hw_Aext : ∀ i : Fin (a + 1), (∑ p : Fin N, w.rows 0 p * A_ext i p) = 0 := fun i ↦ by
          rw [← dotProduct_glAct g (w.rows 0) (A_ext i),
            show ((g⁻¹).val.transpose *ᵥ w.rows 0) = (padVert v.1).rows 0 from
              congrFun (congrArg SplitUnimodularFrame.rows hgw) 0]
          exact (dotProduct_padZero_left hm_le _ _).trans (v.2.1 i)
        have hw_Bext : ∀ j : Fin (b + 1), (∑ p : Fin N, B_ext j p * w.cols 0 p) = 0 := fun j ↦ by
          rw [← dotProduct_glAct g (B_ext j) (w.cols 0),
            show g.val *ᵥ w.cols 0 = (padVert v.1).cols 0 from
              congrFun (congrArg SplitUnimodularFrame.cols hgw) 0]
          exact (dotProduct_padZero hm_le _ _).trans (v.2.2 j)
        ⟨⟨w, fun i ↦ by simpa [A_ext] using hw_Aext i.castSucc,
            fun j ↦ by simpa [B_ext] using hw_Bext j.castSucc⟩,
          ⟨by simpa [B_ext] using hw_Bext (Fin.last b),
            by simpa [A_ext] using hw_Aext (Fin.last a)⟩,
          fun l ↦ by
            rw [← splitCompat_actGL g, hgw]
            exact (hcompat_std (padVert v.1)).mpr (fun p hp ↦ by
              simp [padVert, padZeroVec, not_le_of_gt hp]) l⟩
      invFun := fun v ↦
        let y := splitFrameAct g v.1.1
        have hy_head : ∀ p : Fin N, p.val < m → y.cols 0 p = 0 ∧ y.rows 0 p = 0 :=
          (hcompat_std y).mp fun l ↦ (splitCompat_actGL g v.1.1 (σ l).1).mpr (v.2.2 l)
        ⟨dropVert y hy_head,
          ⟨fun i ↦ by
            change (∑ j : Fin (N - m), dropHeadVec (m := m) (y.rows 0) j *
              dropHeadVec (m := m) (g.val *ᵥ A_ext i) j) = 0
            rw [← dotProduct_padZero_left hm_le,
              padZeroVec_dropHeadVec (fun p hp ↦ (hy_head p hp).2),
              show y.rows 0 = (g⁻¹).val.transpose *ᵥ v.1.1.rows 0 from rfl, dotProduct_glAct]
            exact Fin.lastCases (by simpa [A_ext] using v.2.1.2)
              (fun i' ↦ by simpa [A_ext] using v.1.2.1 i') i,
           fun j ↦ by
            change (∑ l : Fin (N - m), dropHeadVec (m := m) ((g⁻¹).val.transpose *ᵥ B_ext j) l *
              dropHeadVec (m := m) (y.cols 0) l) = 0
            rw [← dotProduct_padZero hm_le,
              padZeroVec_dropHeadVec (fun p hp ↦ (hy_head p hp).1),
              show y.cols 0 = g.val *ᵥ v.1.1.cols 0 from rfl, dotProduct_glAct]
            exact Fin.lastCases (by simpa [B_ext] using v.2.1.1)
              (fun j' ↦ by simpa [B_ext] using v.1.2.2 j') j⟩⟩
      left_inv := fun v ↦ Subtype.ext (by
        have hact : splitFrameAct g (splitFrameAct g⁻¹ (padVert v.1)) = padVert v.1 := by
          rw [← splitFrameAct_mul, mul_inv_cancel, splitFrameAct_one]
        ext a j <;> rw [Subsingleton.elim a 0]
        · exact (congrFun (congrArg (dropHeadVec (m := m))
            (congrFun (congrArg SplitUnimodularFrame.cols hact) 0)) j).trans
            (congrFun (dropHeadVec_padZeroVec (v.1.cols 0)) j)
        · exact (congrFun (congrArg (dropHeadVec (m := m))
            (congrFun (congrArg SplitUnimodularFrame.rows hact) 0)) j).trans
            (congrFun (dropHeadVec_padZeroVec (v.1.rows 0)) j))
      right_inv := fun v ↦ Subtype.ext (Subtype.ext (by
        let y := splitFrameAct g v.1.1
        have hy_head : ∀ p : Fin N, p.val < m → y.cols 0 p = 0 ∧ y.rows 0 p = 0 :=
          (hcompat_std y).mp fun l ↦ (splitCompat_actGL g v.1.1 (σ l).1).mpr (v.2.2 l)
        have hpad : padVert (dropVert y hy_head) = y := by
          ext a p <;> rw [Subsingleton.elim a 0]
          · exact congrFun (padZeroVec_dropHeadVec (fun q hq ↦ (hy_head q hq).1)) p
          · exact congrFun (padZeroVec_dropHeadVec (fun q hq ↦ (hy_head q hq).2)) p
        change splitFrameAct g⁻¹ (padVert (dropVert y hy_head)) = v.1.1
        rw [hpad, ← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one])) }
  have heV_compat : ∀ x y, splitCompat (eV x).1.1 (eV y).1.1 ↔ splitCompat x.1 y.1 := fun x y ↦ by
    change splitCompat (splitFrameAct g⁻¹ (padVert x.1)) (splitFrameAct g⁻¹ (padVert y.1)) ↔ _
    rw [splitCompat_actGL]
    simp only [splitCompat, padVert, dotProduct_padZero_both hm_le]
  refine ⟨A', B', ⟨{
    equiv := fun p ↦
      { toFun := fun τ ↦ ⟨eV ∘ τ.verts, fun i j hij ↦ (heV_compat _ _).mpr (τ.pairwise i j hij)⟩
        invFun := fun τ ↦
          ⟨eV.symm ∘ τ.verts, fun i j hij ↦ (heV_compat _ _).mp (by
            simpa only [Function.comp_apply, Equiv.apply_symm_apply] using τ.pairwise i j hij)⟩
        left_inv := fun τ ↦ FlagSimplex.ext (funext fun i ↦ eV.symm_apply_apply (τ.verts i))
        right_inv := fun τ ↦ FlagSimplex.ext (funext fun i ↦ eV.apply_symm_apply (τ.verts i)) }
    map_face := fun _ _ ↦ FlagSimplex.ext rfl }⟩⟩

/-- **High Acyclicity of Restricted Split-Frame Complexes (`a + b + 3 * q + 5 ≤ N`)**: over any
Dedekind domain `R`, the augmented integer chain complex of `RestrictedSplitFrameComplex R N A B`
is exact in degree `q` whenever `a + b + 3 * q + 5 ≤ N` (`\label{thm:hs-dsfa-acyclic}`). -/
theorem restrictedSplitFrame_isAugmentedAcyclic (R : Type u) [CommRing R] [IsDedekindDomain R]
    (q : ℕ) :
    ∀ {N a b : ℕ} (A : Fin a → Fin N → R) (B : Fin b → Fin N → R),
      a + b + 3 * q + 5 ≤ N →
      (RestrictedSplitFrameComplex R N A B).IsAugmentedAcyclic q := by
  have _ : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  refine Nat.strong_induction_on q fun q ih N a b A B hN ↦ ?_
  obtain ⟨u₀, φ₀, hbi₀, hA₀, hB₀⟩ :=
    exists_split_ortho_of_isDedekindDomain R (by omega : a + b + 2 ≤ N) A B
  let x₀ : { v : SplitVertex R N // splitOrthoPred A B v } :=
    ⟨{ cols := fun _ ↦ u₀
       rows := fun _ ↦ φ₀
       biorthogonal := fun i j ↦ by
         rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa using hbi₀ }, hA₀, hB₀⟩
  refine flagComplex_isAugmentedAcyclic_of_goodLink (fun h ↦ splitCompat_symm h)
    (G := fun v ↦ splitCompat x₀.1 v.1) (x₀ := x₀) (fun _ h ↦ h) q ?_ ?_
  · intro σ hσ _
    obtain ⟨A', B', ⟨eIso⟩⟩ := goodLinkRestrictedIso (by omega : (q + 1) + 2 ≤ N) A B x₀ σ hσ
    obtain ⟨u', φ', hbi', hA', hB'⟩ := exists_split_ortho_of_isDedekindDomain R
      (by omega : (a + 1) + (b + 1) + 2 ≤ N - (q + 1)) A' B'
    let v' : { v : SplitVertex R (N - (q + 1)) // splitOrthoPred A' B' v } :=
      ⟨{ cols := fun _ ↦ u'
         rows := fun _ ↦ φ'
         biorthogonal := fun i j ↦ by
           rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simpa using hbi' }, hA', hB'⟩
    let τ' : (RestrictedSplitFrameComplex R (N - (q + 1)) A' B').simplex 0 :=
      ⟨fun _ ↦ v', fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
    exact ⟨(eIso.equiv 0 τ').verts 0⟩
  · intro m hm1 hmq σ hσ _
    obtain ⟨A', B', ⟨eIso⟩⟩ := goodLinkRestrictedIso (by omega : m + 2 ≤ N) A B x₀ σ hσ
    exact (ih (q - m) (by omega) A' B' (by omega)).of_iso eIso

/-- **Charney–van der Kallen High Acyclicity of `SplitFrameComplex R N` (`3 * q + 5 ≤ N`)**: over
any Dedekind domain `R`, the augmented integer chain complex of `SplitFrameComplex R N` is exact in
every degree `q` satisfying `3 * q + 5 ≤ N` (`\label{thm:hs-dsfa-acyclic}`). -/
theorem splitFrameComplex_isAugmentedAcyclic (R : Type u) [CommRing R] [IsDedekindDomain R]
    {q N : ℕ} (hN : 3 * q + 5 ≤ N) :
    (SplitFrameComplex R N).IsAugmentedAcyclic q := by
  have hres := restrictedSplitFrame_isAugmentedAcyclic R q (N := N) (a := 0) (b := 0)
    Fin.elim0 Fin.elim0 (by omega)
  let eTop : OrderedSimplicialComplex.Iso
      (RestrictedSplitFrameComplex R N (Fin.elim0 : Fin 0 → Fin N → R) Fin.elim0)
      (FlagComplex (SplitVertex R N) splitCompat) :=
    { equiv := fun p ↦
        { toFun := fun τ ↦ ⟨fun i ↦ (τ.verts i).1, τ.pairwise⟩
          invFun := fun τ ↦ ⟨fun i ↦ ⟨τ.verts i, fun j ↦ j.elim0, fun j ↦ j.elim0⟩, τ.pairwise⟩
          left_inv := fun _ ↦ FlagSimplex.ext rfl
          right_inv := fun _ ↦ FlagSimplex.ext rfl }
      map_face := fun _ _ ↦ FlagSimplex.ext rfl }
  let eBack : OrderedSimplicialComplex.Iso
      (FlagComplex (SplitVertex R N) splitCompat) (SplitFrameComplex R N) :=
    { equiv := fun p ↦ ((splitFrameToFlagIso R N).equiv p).symm
      map_face := fun i σ ↦ by
        apply ((splitFrameToFlagIso R N).equiv _).injective
        rw [(splitFrameToFlagIso R N).map_face, Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  exact (hres.of_iso eTop).of_iso eBack

/-! ### 4. Sharp Degree-0 Acyclicity (`3 ≤ N`) under Bass Stable Range Two -/

private def coordSplitVertex {R : Type u} [CommRing R] {N : ℕ} (m : Fin N) : SplitVertex R N where
  cols := fun _ ↦ Pi.single m 1
  rows := fun _ ↦ Pi.single m 1
  biorthogonal := fun a b ↦ by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    rw [Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp

private theorem splitFrameAct_transvectionUnit_coord_of_ne {R : Type u} [CommRing R] {N : ℕ}
    {i j m : Fin N} (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) (c : R) :
    splitFrameAct (TauCeti.transvectionUnit hij c) (coordSplitVertex m) = coordSplitVertex m := by
  have hg_inv : (TauCeti.transvectionUnit hij c)⁻¹ = TauCeti.transvectionUnit hij (-c) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← TauCeti.transvectionUnit_add, add_neg_cancel, TauCeti.transvectionUnit_zero])
  ext a p <;> rw [Subsingleton.elim a 0]
  · rw [splitFrameAct_cols]; dsimp only [coordSplitVertex]
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single m
        (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp [hmj.symm]
  · rw [splitFrameAct_rows, hg_inv]; dsimp only [coordSplitVertex]
    rw [TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single m (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
        (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp [Matrix.transpose_apply, hmi.symm]

private theorem transvection_stdZero_sub_mem_range {R : Type u} [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    {i j : Fin N} (hij : i ≠ j) (c : R) :
    Finsupp.single (splitSimplexActGL (TauCeti.transvectionUnit hij c)
        (stdSplitSimplex 0 N R (by omega))) (1 : ℤ) -
      Finsupp.single (stdSplitSimplex 0 N R (by omega)) (1 : ℤ) ∈
      LinearMap.range ((SplitFrameComplex R N).boundary 0) := by
  let i₀ : Fin N := Fin.castLE (by omega) (0 : Fin 1)
  let e₀ : (SplitFrameComplex R N).simplex 0 := stdSplitSimplex 0 N R (by omega)
  let g : GL (Fin N) R := TauCeti.transvectionUnit hij c
  have h0eq : ∀ u v : (SplitFrameComplex R N).simplex 0,
      u.cols 0 = v.cols 0 → u.rows 0 = v.rows 0 → u = v := fun u v hc hr ↦
    SplitUnimodularFrame.ext (funext fun a ↦ by rw [show a = 0 from Fin.ext (by omega)]; exact hc)
      (funext fun a ↦ by rw [show a = 0 from Fin.ext (by omega)]; exact hr)
  have he₀_eq : e₀ = coordSplitVertex i₀ := h0eq _ _ rfl rfl
  have hcard : ({i, j} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card :=
    Finset.card_le_two.trans_lt (by simpa using (show 2 < N by omega))
  by_cases h0_in : i₀ = i ∨ i₀ = j
  · obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hmi : m ≠ i := fun h ↦ hm (by simp [h])
    have hmj : m ≠ j := fun h ↦ hm (by simp [h])
    have hm0 : m ≠ i₀ := fun h ↦ by rcases h0_in with rfl | rfl <;> exact hm (by simp [h])
    let em : (SplitFrameComplex R N).simplex 0 := coordSplitVertex m
    have hgem : splitFrameAct g em = em := splitFrameAct_transvectionUnit_coord_of_ne hij hmi hmj c
    have hpair : ∀ x y : (SplitFrameComplex R N).simplex 0, splitCompat x y →
        ∃ e : (SplitFrameComplex R N).simplex 1,
          (SplitFrameComplex R N).face 0 e = y ∧ (SplitFrameComplex R N).face 1 e = x :=
      fun x y hxy ↦
        ⟨{ cols := ![x.cols 0, y.cols 0], rows := ![x.rows 0, y.rows 0]
           biorthogonal := Fin.forall_fin_two.mpr
             ⟨Fin.forall_fin_two.mpr ⟨by simpa using x.biorthogonal 0 0, by simpa using hxy.1⟩,
              Fin.forall_fin_two.mpr ⟨by simpa using hxy.2, by simpa using y.biorthogonal 0 0⟩⟩ },
         h0eq _ _ rfl rfl, h0eq _ _ rfl rfl⟩
    have hcomp0m : splitCompat e₀ em := by
      refine ⟨?_, ?_⟩ <;> rw [Finset.sum_eq_single m (fun x _ hx ↦ by
        simp [em, coordSplitVertex, Pi.single_eq_of_ne hx]) (fun h ↦ absurd (Finset.mem_univ m) h)]
      · simp [e₀, stdSplitSimplex, stdSplitFrame_rows, em, coordSplitVertex, i₀, hm0]
      · simp [e₀, stdSplitSimplex, stdSplitFrame_cols, em, coordSplitVertex, i₀, hm0]
    have hcomp_gm : splitCompat em (splitFrameAct g e₀) := by
      have := (splitCompat_actGL g em e₀).mpr (splitCompat_symm hcomp0m); rwa [hgem] at this
    obtain ⟨edge₁, hf10, hf11⟩ := hpair e₀ em hcomp0m
    obtain ⟨edge₂, hf20, hf21⟩ := hpair em (splitSimplexActGL g e₀) hcomp_gm
    refine ⟨Finsupp.single edge₁ (1 : ℤ) + Finsupp.single edge₂ (1 : ℤ), ?_⟩
    rw [map_add, (SplitFrameComplex R N).boundary_single, (SplitFrameComplex R N).boundary_single,
      Fin.sum_univ_two, Fin.sum_univ_two, hf10, hf11, hf20, hf21]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]; abel
  · push Not at h0_in
    have hfix : splitSimplexActGL g e₀ = e₀ := by
      change splitFrameAct g e₀ = e₀; rw [he₀_eq]
      exact splitFrameAct_transvectionUnit_coord_of_ne hij h0_in.1 h0_in.2 c
    rw [hfix, sub_self]; exact zero_mem _

/-- **Sharp Degree-$0$ Acyclicity (`3 ≤ N`)**: over any commutative ring `R` with
`Ring.HasStableRange 2 R` (in particular any Dedekind domain `R`) and every `N ≥ 3`,
`(SplitFrameComplex R N).IsAugmentedAcyclic 0` (`\label{thm:hs-dsfa-acyclic-zero}`). -/
theorem splitFrameComplex_isAugmentedAcyclic_zero (R : Type u) [CommRing R]
    [Ring.HasStableRange 2 R] {N : ℕ} (hN : 3 ≤ N) :
    (SplitFrameComplex R N).IsAugmentedAcyclic 0 := by
  let X := SplitFrameComplex R N
  let e₀ : X.simplex 0 := stdSplitSimplex 0 N R (by omega)
  let B := LinearMap.range (X.boundary 0)
  have hact_mem : ∀ (g : GL (Fin N) R) {w : X.chain 0}, w ∈ B → splitChainActGL 0 N g w ∈ B :=
    fun g {w} ⟨y, hy⟩ ↦ ⟨splitChainActGL 1 N g y,
      (boundary_splitChainActGL 0 N g y).trans (congrArg _ hy)⟩
  let S : Subgroup (GL (Fin N) R) :=
    { carrier := {g | Finsupp.single (splitSimplexActGL g e₀) (1 : ℤ) - Finsupp.single e₀ 1 ∈ B}
      one_mem' := by
        change Finsupp.single (splitSimplexActGL 1 e₀) (1 : ℤ) - Finsupp.single e₀ 1 ∈ B
        rw [splitSimplexActGL_one, sub_self]; exact B.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        have hsplit : Finsupp.single (splitSimplexActGL (a * b) e₀) (1 : ℤ) - Finsupp.single e₀ 1 =
            splitChainActGL 0 N a (Finsupp.single (splitSimplexActGL b e₀) 1 - Finsupp.single e₀ 1)
              + (Finsupp.single (splitSimplexActGL a e₀) 1 - Finsupp.single e₀ 1) := by
          rw [map_sub, splitChainActGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← splitSimplexActGL_mul]; abel
        change _ ∈ B; rw [hsplit]; exact B.add_mem (hact_mem a hb) ha
      inv_mem' := fun {a} ha ↦ by
        have himg := hact_mem a⁻¹ ha
        rw [map_sub, splitChainActGL, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← splitSimplexActGL_mul,
          inv_mul_cancel, splitSimplexActGL_one] at himg
        have hneg : Finsupp.single (splitSimplexActGL a⁻¹ e₀) (1 : ℤ) - Finsupp.single e₀ 1 =
            -(Finsupp.single e₀ 1 - Finsupp.single (splitSimplexActGL a⁻¹ e₀) 1) := by abel
        change _ ∈ B; rw [hneg]; exact B.neg_mem himg }
  have hle : TauCeti.elementarySubgroup (Fin N) R ≤ S :=
    TauCeti.elementarySubgroup_le_iff.mpr fun _ _ hij c ↦
      transvection_stdZero_sub_mem_range hN hij c
  refine le_antisymm (fun z hz ↦ ?_) fun z ⟨y, hy⟩ ↦ by
    rw [LinearMap.mem_ker, ← hy, ← LinearMap.comp_apply, X.augment_comp_boundary]; rfl
  have hdiff : ∀ u : X.simplex 0, ∀ c : ℤ, Finsupp.single u c - Finsupp.single e₀ c ∈ B := by
    intro u c
    obtain ⟨s, hs, hsu⟩ := exists_slElementary_simplexAct_eq_std (by omega : 0 + 3 ≤ N) u
    have hg_el : s.toGL⁻¹ ∈ TauCeti.elementarySubgroup (Fin N) R :=
      inv_mem (mem_slElementarySubgroup_iff_toGL.mp hs)
    have hgu : splitSimplexActGL s.toGL⁻¹ e₀ = u := by
      rw [show e₀ = splitSimplexActGL s.toGL u from hsu.symm, ← splitSimplexActGL_mul,
        inv_mul_cancel, splitSimplexActGL_one]
    have h1 := B.smul_mem c (hle hg_el)
    rwa [hgu, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single,
      smul_eq_mul, mul_one] at h1
  have hdecomp : z - Finsupp.single e₀ (X.augment z) ∈ B :=
    Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ by
      have hrew : (a + b) - Finsupp.single e₀ (X.augment (a + b)) =
          (a - Finsupp.single e₀ (X.augment a)) + (b - Finsupp.single e₀ (X.augment b)) := by
        rw [map_add, Finsupp.single_add]; abel
      rw [hrew]; exact B.add_mem ha hb) (fun u c ↦ by rw [X.augment_single]; exact hdiff u c)
  rwa [LinearMap.mem_ker.mp hz, Finsupp.single_zero, sub_zero] at hdecomp

/-! ### 5. Sharpness Counterexamples and Concrete Ground Witnesses over `ℤ` and `ℚ` -/

/-- **Rank-$2$ Sharpness Counterexample**: over any integral domain `R` (e.g. `ℤ` or `ℚ`),
`SplitFrameComplex R 2` is NOT degree-`0` acyclic, proving `3 ≤ N` in
`splitFrameComplex_isAugmentedAcyclic_zero` is sharp (`\label{prop:hs-dsfa-sharpness}`). -/
theorem not_isAugmentedAcyclic_zero_rank_two (R : Type u) [CommRing R] [IsDomain R] :
    ¬ (SplitFrameComplex R 2).IsAugmentedAcyclic 0 := by
  classical
  let isAxis : (SplitFrameComplex R 2).simplex 0 → Prop := fun u ↦
    (u.cols 0 0 = 0 ∧ u.rows 0 0 = 0) ∨ (u.cols 0 1 = 0 ∧ u.rows 0 1 = 0)
  have hinv : ∀ e : (SplitFrameComplex R 2).simplex 1,
      isAxis ((SplitFrameComplex R 2).face 0 e) ↔ isAxis ((SplitFrameComplex R 2).face 1 e) := by
    have hstep : ∀ x y : (SplitFrameComplex R 2).simplex 0, splitCompat x y → isAxis x → isAxis y :=
      fun x y ⟨hxy, hyx⟩ hx ↦ by
        rcases hx with ⟨hc0, hr0⟩ | ⟨hc1, hr1⟩
        · have hbi : x.rows 0 1 * x.cols 0 1 = 1 := by
            simpa [Fin.sum_univ_two, hc0, hr0] using x.biorthogonal 0 0
          exact Or.inr ⟨(mul_eq_zero.mp (by simpa [Fin.sum_univ_two, hr0] using hxy)).resolve_left
              (left_ne_zero_of_mul_eq_one hbi),
            (mul_eq_zero.mp (by simpa [Fin.sum_univ_two, hc0] using hyx)).resolve_right
              (right_ne_zero_of_mul_eq_one hbi)⟩
        · have hbi : x.rows 0 0 * x.cols 0 0 = 1 := by
            simpa [Fin.sum_univ_two, hc1, hr1] using x.biorthogonal 0 0
          exact Or.inl ⟨(mul_eq_zero.mp (by simpa [Fin.sum_univ_two, hr1] using hxy)).resolve_left
              (left_ne_zero_of_mul_eq_one hbi),
            (mul_eq_zero.mp (by simpa [Fin.sum_univ_two, hc1] using hyx)).resolve_right
              (right_ne_zero_of_mul_eq_one hbi)⟩
    intro e
    have hcomp : splitCompat ((SplitFrameComplex R 2).face 0 e)
        ((SplitFrameComplex R 2).face 1 e) :=
      ⟨by simpa [SplitFrameComplex, splitFrameFace] using e.biorthogonal 1 0,
       by simpa [SplitFrameComplex, splitFrameFace] using e.biorthogonal 0 1⟩
    exact ⟨hstep _ _ hcomp, hstep _ _ (splitCompat_symm hcomp)⟩
  let χ : (SplitFrameComplex R 2).chain 0 →ₗ[ℤ] ℤ :=
    Finsupp.lsum ℤ fun u ↦ if isAxis u then LinearMap.id else 0
  have hχ_bd : χ.comp ((SplitFrameComplex R 2).boundary 0) = 0 := by
    refine Finsupp.lhom_ext fun e c ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, (SplitFrameComplex R 2).boundary_single,
      Fin.sum_univ_two, map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [χ, Finsupp.lsum_single, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_one_smul, hinv e]
    split_ifs <;> simp
  let u₀ : (SplitFrameComplex R 2).simplex 0 := stdSplitSimplex 0 2 R (by decide)
  let u₁ : (SplitFrameComplex R 2).simplex 0 :=
    { cols := fun _ ↦ ![1, 1]
      rows := fun _ ↦ ![1, 0]
      biorthogonal := fun a b ↦ by
        rw [show a = 0 from Fin.ext (by omega), show b = 0 from Fin.ext (by omega)]
        simp [Fin.sum_univ_two] }
  have hu₀ : isAxis u₀ := Or.inr ⟨by simp [u₀, stdSplitSimplex, stdSplitFrame_cols],
    by simp [u₀, stdSplitSimplex, stdSplitFrame_rows]⟩
  have hu₁ : ¬ isAxis u₁ := by
    rintro (⟨h0, _⟩ | ⟨h1, _⟩) <;> exact one_ne_zero (by simpa [u₁] using ‹_›)
  intro hEq
  let z : (SplitFrameComplex R 2).chain 0 := Finsupp.single u₀ (1 : ℤ) - Finsupp.single u₁ 1
  have hz_ker : z ∈ LinearMap.ker (SplitFrameComplex R 2).augment := by
    rw [LinearMap.mem_ker]
    change (SplitFrameComplex R 2).augment (Finsupp.single u₀ 1 - Finsupp.single u₁ 1) = 0
    rw [map_sub, (SplitFrameComplex R 2).augment_single, (SplitFrameComplex R 2).augment_single,
      sub_self]
  rw [hEq] at hz_ker; obtain ⟨y, hy⟩ := hz_ker
  have hχz : χ z = 0 := by rw [← hy, ← LinearMap.comp_apply, hχ_bd, LinearMap.zero_apply]
  dsimp only [z, χ] at hχz
  rw [map_sub, Finsupp.lsum_single, Finsupp.lsum_single] at hχz
  simp only [hu₀, hu₁, ↓reduceIte, LinearMap.id_apply, LinearMap.zero_apply, sub_zero] at hχz
  exact one_ne_zero hχz

/-- **Top-Simplex `SL_2(ℤ)` Non-Transitivity Sharpness**: at `p = 1, N = 2` (`p + 1 = N`), `SL_2(ℤ)`
does not act transitively on `1`-simplices of `SplitFrameComplex ℤ 2`, proving `p + 2 ≤ N` in
`exists_sl_simplexAct_eq_std` is sharp (`\label{prop:hs-dsfa-sharpness}`). -/
theorem not_sl_transitive_top_simplex_int_two :
    ∃ u : (SplitFrameComplex ℤ 2).simplex 1,
      ∀ s : SpecialLinearGroup (Fin 2) ℤ,
        splitSimplexActSL s u ≠ stdSplitSimplex 1 2 ℤ (by decide) := by
  let u : (SplitFrameComplex ℤ 2).simplex 1 :=
    { cols := ![![1, 0], ![0, -1]]
      rows := ![![1, 0], ![0, -1]]
      biorthogonal := Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
         Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩ }
  refine ⟨u, fun s hs ↦ ?_⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ u.cols j i
  have hmul : (s : Matrix (Fin 2) (Fin 2) ℤ) * U = 1 := by
    ext i j
    have hc := congrFun (congrFun (congrArg SplitUnimodularFrame.cols hs) j) i
    rw [splitSimplexActSL, splitFrameAct_cols, stdSplitSimplex, stdSplitFrame_cols] at hc
    fin_cases i <;> fin_cases j <;>
      simpa [U, u, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply, Pi.single_apply] using hc
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, s.prop, one_mul, Matrix.det_one, (by decide : U.det = -1)] at hdet
  exact (by decide : (-1 : ℤ) ≠ 1) hdet

/-- Closed ground witnesses over `ℤ` and `ℚ` exercising high acyclicity (`q = 0, 1` over `ℤ`,
`q = 2` over `ℚ`), sharp `N = 3` degree-`0` acyclicity, `SL_N` transitivity at `p + 2 = N`,
pure-block `SL` stabilizer equivalence, and Bass unimodular shortening
(`\label{prop:hs-dsfa-ground}`). -/
theorem dedekindSplitFrameAcyclicity_ground_int_and_rat :
    (SplitFrameComplex ℤ 3).IsAugmentedAcyclic 0 ∧
      (SplitFrameComplex ℤ 8).IsAugmentedAcyclic 1 ∧
      (SplitFrameComplex ℚ 11).IsAugmentedAcyclic 2 ∧
      (∃ s : SpecialLinearGroup (Fin 4) ℤ,
        splitSimplexActSL s
          { cols := ![![1, 2, 0, 0], ![0, 1, 3, 0], ![0, 0, 1, 0]]
            rows := ![![1, 0, 0, 0], ![-2, 1, 0, 0], ![6, -3, 1, 0]]
            biorthogonal := by decide } = stdSplitSimplex 2 4 ℤ (by decide)) ∧
      (slSplitSimplexStabilizerMulEquiv 1 5 ℚ (by decide) 1 = 1) ∧
      HasBassStab ℤ := by
  have _ : Ring.HasStableRange 2 ℤ := hasStableRange_two_of_isDedekindDomain ℤ
  exact ⟨splitFrameComplex_isAugmentedAcyclic_zero ℤ (by decide),
    splitFrameComplex_isAugmentedAcyclic ℤ (q := 1) (N := 8) (by decide),
    splitFrameComplex_isAugmentedAcyclic ℚ (q := 2) (N := 11) (by decide),
    exists_sl_simplexAct_eq_std (p := 2) (N := 4) (by decide) _,
    map_one _,
    bass_stable_two ℤ⟩

end PaperLib.Algebra.KTheory.HomologyStability.DedekindSplitFrameAcyclicity
