/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability

/-!
# The Split Unimodular Frame Complex and Induced Chain Modules

Following R. Charney (*Invent. Math.* **56** (1980), 1–17; *J. Pure Appl. Algebra* **19** (1980),
107–129), W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), and O. Randal-Williams and
N. Wahl (*Invent. Math.* **209** (2017), 501–602), this module constructs the ordered
semi-simplicial complex of biorthogonal split unimodular frames `SplitFrameSimplex R N p`, its
augmented `GL_N(R)`-equivariant integral chain complex `splitFrameChainComplex R N`, the pure
upper-left block stabilizer of the tail-ordered coordinate split frame, the orbit-stabilizer
identification of `k`-chains with induced representations `Ind_{GL_{N-k}(R)}^{GL_N(R)} ℤ`, the
face-transport permutation matrices centralizing `GL_{N-k-1}(R)`, and rank-`2` disconnectedness
sharpness under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main definitions

* `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.SplitFrameSimplex`:
  ordered `p`-simplices of biorthogonal split unimodular `(p + 1)`-frames in `R^N`.
* `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameFace`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameBoundary`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameAugment`:
  simplicial face maps, alternating boundary `∂_k`, and augmentation `ε`.
* `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.tailStdSplitFrame`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.tailStabilizerSubgroup`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.tailStabilizerMulEquiv`:
  tail-ordered standard split `k`-frame `(e_{N-1}, …, e_{N-k})` whose stabilizer in `GL_N(R)` is
  canonically isomorphic to `GL_{N-k}(R)` via upper-left block stabilization `glStabilizeLe`.
* `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.facePermMatrix`:
  orthogonal permutation matrix in `GL_N(R)` mapping `tailStdSplitFrame k` to the `i`-th face of
  `tailStdSplitFrame (k + 1)` while centralizing `glStabilizeLe (N - k - 1 ≤ N)`.
* `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameRep`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameChainComplex`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameRepIsoInd`,
  `PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex.splitFrameRepIsoIndGL`:
  augmented `GL_N(R)`-equivariant chain complex in `Rep ℤ (GL (Fin N) R)` and orbit-stabilizer
  isomorphisms with induced representations.

## Main results

* `splitFrameFace_comp_succ` and `splitFrameBoundary_comp_boundary`: simplicial face identities and
  `∂_k ∘ ∂_{k+1} = 0` for all `k : ℕ` (including `ε ∘ ∂_1 = 0`).
* `exists_gl_splitFrameAct_eq_tailStdSplitFrame`: transitive `GL_N(R)`-action on
  `SplitUnimodularFrame k N R` whenever `k = 0 ∨ k + 2 ≤ N` and `Ring.HasStableRange 2 R`.
* `tailStabilizerSubgroup_eq_range_glStabilizeLe`: exact equality of the tail-frame stabilizer with
  the range of `glStabilizeLe (Nat.sub_le N k) R`.
* `splitFrameAct_facePermMatrix` and `facePermMatrix_comm_glStabilizeLe`: face transport and exact
  centralization of `GL_{N-k-1}(R)`.
* `splitFrame_rank_two_not_acyclic`: rank-`2` sharpness showing `ker(ε) ≠ range(∂_1)` over every
  nontrivial commutative ring `R`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17; *On a theorem of Vogtmann*, J. Pure Appl. Algebra **19** (1980), 107–129.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
* O. Randal-Williams and N. Wahl, *Homological stability for automorphism groups*, Invent. Math.
  **209** (2017), 501–602.
-/

public noncomputable section

open CategoryTheory Matrix
open PaperLib.Algebra.KTheory.HomologyStability (trivialGLRep)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame stdSplitFrame splitFrameAct splitFrameAct_one splitFrameAct_mul
    exists_slElementary_splitFrameAct_eq_stdSplitFrame splitFrameStabilizerSubgroup
    splitFrameStabilizerMulEquiv)
open scoped BigOperators MonoidAlgebra

namespace PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex

universe u

/-! ### 1. Ordered Split-Frame Simplices, Faces, and Simplicial Boundary -/

/-- Ordered `p`-simplex of the split unimodular frame complex in `R^N`, consisting of a
biorthogonal split unimodular `(p + 1)`-frame `((v_0, w_0), …, (v_p, w_p))`
(`\label{def:hs-sfc-simplex}`). -/
@[expose] def SplitFrameSimplex (R : Type u) [CommRing R] (N p : ℕ) : Type u :=
  SplitUnimodularFrame (p + 1) N R

/-- The empty `0`-frame in `R^N` (`\label{def:hs-sfc-simplex}`). -/
@[expose] def emptySplitFrame (N : ℕ) (R : Type u) [CommRing R] : SplitUnimodularFrame 0 N R where
  cols := Fin.elim0
  rows := Fin.elim0
  biorthogonal a := Fin.elim0 a

/-- `SplitUnimodularFrame 0 N R` has a unique element (`\label{def:hs-sfc-simplex}`). -/
theorem splitUnimodularFrame_zero_eq (N : ℕ) (R : Type u) [CommRing R]
    (u : SplitUnimodularFrame 0 N R) : u = emptySplitFrame N R := by
  ext a
  · exact Fin.elim0 a
  · exact Fin.elim0 a

/-- Simplicial face deletion `d_i : SplitUnimodularFrame (k + 1) N R → SplitUnimodularFrame k N R`
omitting slot `i : Fin (k + 1)` from both columns and dual rows
(`\label{def:hs-sfc-simplex}`). -/
@[expose] def splitFrameFace {k N : ℕ} {R : Type u} [CommRing R] (i : Fin (k + 1))
    (u : SplitUnimodularFrame (k + 1) N R) : SplitUnimodularFrame k N R where
  cols := u.cols ∘ i.succAbove
  rows := u.rows ∘ i.succAbove
  biorthogonal a b := by
    simpa only [Function.comp_apply, (Fin.strictMono_succAbove i).injective.eq_iff] using
      u.biorthogonal (i.succAbove a) (i.succAbove b)

/-- Columns of `splitFrameFace i u` (`\label{def:hs-sfc-simplex}`). -/
@[scoped simp]
theorem splitFrameFace_cols {k N : ℕ} {R : Type u} [CommRing R] (i : Fin (k + 1))
    (u : SplitUnimodularFrame (k + 1) N R) (a : Fin k) :
    (splitFrameFace i u).cols a = u.cols (i.succAbove a) :=
  rfl

/-- Dual rows of `splitFrameFace i u` (`\label{def:hs-sfc-simplex}`). -/
@[scoped simp]
theorem splitFrameFace_rows {k N : ℕ} {R : Type u} [CommRing R] (i : Fin (k + 1))
    (u : SplitUnimodularFrame (k + 1) N R) (a : Fin k) :
    (splitFrameFace i u).rows a = u.rows (i.succAbove a) :=
  rfl

/-- Simplicial face identity `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j` in `Fin (k + 1)`
(`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameFace_comp_succ {k N : ℕ} {R : Type u} [CommRing R] {i j : Fin (k + 1)}
    (hij : i ≤ j) (u : SplitUnimodularFrame (k + 2) N R) :
    splitFrameFace i (splitFrameFace j.succ u) =
      splitFrameFace j (splitFrameFace i.castSucc u) := by
  have hidx : ∀ a : Fin k,
      j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := fun a ↦ by
    refine Fin.ext ?_
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    by_cases ha1 : (a : ℕ) < (i : ℕ)
    · simp [ha1, show (a : ℕ) < (j : ℕ) + 1 by omega, show (a : ℕ) < (j : ℕ) by omega]
    · by_cases ha3 : (a : ℕ) < (j : ℕ)
      · simp [ha1, ha3, show (a : ℕ) + 1 < (j : ℕ) + 1 by omega]
      · simp [ha1, ha3, show ¬ (a : ℕ) + 1 < (j : ℕ) + 1 by omega,
          show ¬ (a : ℕ) + 1 < (i : ℕ) by omega]
  ext a m
  · exact congrFun (congrArg u.cols (hidx a)) m
  · exact congrFun (congrArg u.rows (hidx a)) m

/-- `GL_N(R)`-equivariance of simplicial face maps on split frames
(`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameFace_splitFrameAct {k N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (i : Fin (k + 1)) (u : SplitUnimodularFrame (k + 1) N R) :
    splitFrameFace i (splitFrameAct g u) = splitFrameAct g (splitFrameFace i u) :=
  rfl

/-- Alternating simplicial boundary map
`∂_k : ℤ[SplitUnimodularFrame (k + 1) N R] →ₗ[ℤ] ℤ[SplitUnimodularFrame k N R]`
(`\label{def:hs-sfc-boundary}`). -/
@[expose] def splitFrameBoundary (k N : ℕ) (R : Type u) [CommRing R] :
    (SplitUnimodularFrame (k + 1) N R →₀ ℤ) →ₗ[ℤ] (SplitUnimodularFrame k N R →₀ ℤ) :=
  Finsupp.lsum ℤ fun u ↦
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lsingle (splitFrameFace i u)

/-- Evaluation of `splitFrameBoundary` on a single generator (`\label{def:hs-sfc-boundary}`). -/
@[scoped simp]
theorem splitFrameBoundary_single {k N : ℕ} {R : Type u} [CommRing R]
    (u : SplitUnimodularFrame (k + 1) N R) (c : ℤ) :
    splitFrameBoundary k N R (Finsupp.single u c) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (splitFrameFace i u) c := by
  simp [splitFrameBoundary]

/-- Induced `GL_N(R)`-action on integral split-frame `k`-chains (`\label{def:hs-sfc-boundary}`). -/
@[expose] def splitFrameChainAct (k N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R) :
    (SplitUnimodularFrame k N R →₀ ℤ) →ₗ[ℤ] (SplitUnimodularFrame k N R →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (splitFrameAct g)

/-- Evaluation of `splitFrameChainAct` on a single generator (`\label{def:hs-sfc-boundary}`). -/
@[scoped simp]
theorem splitFrameChainAct_single (k N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (u : SplitUnimodularFrame k N R) (c : ℤ) :
    splitFrameChainAct k N g (Finsupp.single u c) = Finsupp.single (splitFrameAct g u) c := by
  simp [splitFrameChainAct]

/-- `splitFrameChainAct` preserves identity (`\label{def:hs-sfc-boundary}`). -/
theorem splitFrameChainAct_one (k N : ℕ) {R : Type u} [CommRing R] :
    splitFrameChainAct k N (1 : GL (Fin N) R) = LinearMap.id := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  simp [splitFrameChainAct, splitFrameAct_one]

/-- `splitFrameChainAct` preserves multiplication (`\label{def:hs-sfc-boundary}`). -/
theorem splitFrameChainAct_mul (k N : ℕ) {R : Type u} [CommRing R] (g h : GL (Fin N) R) :
    splitFrameChainAct k N (g * h) =
      (splitFrameChainAct k N g).comp (splitFrameChainAct k N h) := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  simp [splitFrameChainAct, splitFrameAct_mul]

/-- `splitFrameBoundary` is `GL_N(R)`-equivariant (`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameBoundary_chainAct (k N : ℕ) {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (z : SplitUnimodularFrame (k + 1) N R →₀ ℤ) :
    splitFrameBoundary k N R (splitFrameChainAct (k + 1) N g z) =
      splitFrameChainAct k N g (splitFrameBoundary k N R z) := by
  refine Finsupp.induction_linear z (by simp) (fun a b ha hb ↦ by simp [map_add, ha, hb])
    fun u c ↦ ?_
  simp [splitFrameChainAct, splitFrameBoundary_single, map_sum, splitFrameFace_splitFrameAct]

/-- **Chain Complex Identity `∂_k ∘ ∂_{k+1} = 0`** for all `k : ℕ` on split unimodular frames
(`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameBoundary_comp_boundary (k N : ℕ) (R : Type u) [CommRing R] :
    (splitFrameBoundary k N R).comp (splitFrameBoundary (k + 1) N R) = 0 := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, splitFrameBoundary_single, map_sum,
    LinearMap.map_smul, Finset.smul_sum, smul_smul, ← Fintype.sum_prod_type']
  let term : Fin (k + 2) × Fin (k + 1) → (SplitUnimodularFrame k N R →₀ ℤ) := fun p ↦
    ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      Finsupp.single (splitFrameFace p.2 (splitFrameFace p.1 u)) c
  change ∑ p ∈ (Finset.univ : Finset (Fin (k + 2) × Fin (k + 1))), term p = 0
  let invMap : Fin (k + 2) × Fin (k + 1) → Fin (k + 2) × Fin (k + 1) := fun p ↦
    if hp : (p.1 : ℕ) ≤ (p.2 : ℕ) then (p.2.succ, ⟨p.1, by omega⟩)
    else (p.2.castSucc, ⟨p.1 - 1, by omega⟩)
  refine Finset.sum_involution (fun p _ ↦ invMap p) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _) ?_
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte]
      let i' : Fin (k + 1) := ⟨p.1, by omega⟩
      change term p + ((-1 : ℤ) ^ ((p.2 : ℕ) + 1) * (-1 : ℤ) ^ (i' : ℕ)) •
        Finsupp.single (splitFrameFace i' (splitFrameFace p.2.succ u)) c = 0
      rw [splitFrameFace_comp_succ (hp : i' ≤ p.2) u, show i'.castSucc = p.1 from Fin.ext rfl]
      dsimp only [term]
      rw [← add_smul, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    · simp only [invMap, hp, ↓reduceDIte]
      let j' : Fin (k + 1) := ⟨p.1 - 1, by omega⟩
      have hj' : p.2 ≤ j' := Nat.le_sub_one_of_lt (Nat.lt_of_not_le hp)
      have hsucc : j'.succ = p.1 := Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))
      change term p + ((-1 : ℤ) ^ (p.2 : ℕ) * (-1 : ℤ) ^ (j' : ℕ)) •
        Finsupp.single (splitFrameFace j' (splitFrameFace p.2.castSucc u)) c = 0
      rw [← splitFrameFace_comp_succ hj' u, hsucc]
      dsimp only [term]
      rw [← add_smul, show (p.1 : ℕ) = (j' : ℕ) + 1 from
        (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ))).symm, pow_succ]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
  · intro p _ _ hfix
    have h1 := congrArg (fun q : Fin (k + 2) × Fin (k + 1) ↦ (q.1 : ℕ)) hfix
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ] at h1
      omega
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc] at h1
      omega
  · intro p _
    by_cases hp : (p.1 : ℕ) ≤ (p.2 : ℕ)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_succ,
        show ¬ (p.2 : ℕ) + 1 ≤ (p.1 : ℕ) by omega]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · simp only [invMap, hp, ↓reduceDIte, Fin.val_castSucc,
        show (p.2 : ℕ) ≤ (p.1 : ℕ) - 1 by omega]
      exact Prod.ext (Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ (p.1 : ℕ)))) (Fin.ext rfl)

/-- Augmentation `ε : ℤ[SplitUnimodularFrame 1 N R] →ₗ[ℤ] ℤ` summing generator coefficients
(`\label{def:hs-sfc-boundary}`). -/
@[expose] def splitFrameAugment (N : ℕ) (R : Type u) [CommRing R] :
    (SplitUnimodularFrame 1 N R →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (R := ℤ) fun _ ↦ LinearMap.id

/-- Evaluation of `splitFrameAugment` on a single generator (`\label{def:hs-sfc-boundary}`). -/
@[scoped simp]
theorem splitFrameAugment_single {N : ℕ} {R : Type u} [CommRing R]
    (u : SplitUnimodularFrame 1 N R) (c : ℤ) :
    splitFrameAugment N R (Finsupp.single u c) = c := by
  simp [splitFrameAugment]

/-- Coefficient-sum formula for `splitFrameAugment N R` (`\label{def:hs-sfc-boundary}`). -/
theorem splitFrameAugment_eq_sum {N : ℕ} {R : Type u} [CommRing R]
    (z : SplitUnimodularFrame 1 N R →₀ ℤ) :
    splitFrameAugment N R z = ∑ u ∈ z.support, z u := by
  simp [splitFrameAugment, Finsupp.lsum_apply, Finsupp.sum]

/-- Degree-zero linear equivalence `ℤ[SplitUnimodularFrame 0 N R] ≃ₗ[ℤ] ℤ`
(`\label{def:hs-sfc-boundary}`). -/
@[expose] def splitFrameZeroChainEquiv (N : ℕ) (R : Type u) [CommRing R] :
    (SplitUnimodularFrame 0 N R →₀ ℤ) ≃ₗ[ℤ] ℤ where
  toFun z := z (emptySplitFrame N R)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := Finsupp.single (emptySplitFrame N R) c
  left_inv z := Finsupp.ext fun u ↦ by
    rw [splitUnimodularFrame_zero_eq N R u, Finsupp.single_eq_same]
  right_inv c := Finsupp.single_eq_same

/-- `splitFrameAugment` equals `splitFrameZeroChainEquiv ∘ splitFrameBoundary 0`
(`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameAugment_eq_zeroEquiv_comp_boundary (N : ℕ) (R : Type u) [CommRing R] :
    splitFrameAugment N R =
      (splitFrameZeroChainEquiv N R).toLinearMap.comp (splitFrameBoundary 0 N R) := by
  refine Finsupp.lhom_ext fun u c ↦ ?_
  rw [LinearMap.comp_apply, splitFrameAugment_single, splitFrameBoundary_single,
    Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  change c = Finsupp.single (splitFrameFace 0 u) c (emptySplitFrame N R)
  rw [splitUnimodularFrame_zero_eq N R (splitFrameFace 0 u), Finsupp.single_eq_same]

/-- Augmentation annihilates `splitFrameBoundary 1 N R`: `ε ∘ ∂_1 = 0`
(`\label{thm:hs-sfc-boundary}`). -/
theorem splitFrameAugment_comp_boundary (N : ℕ) (R : Type u) [CommRing R] :
    (splitFrameAugment N R).comp (splitFrameBoundary 1 N R) = 0 := by
  rw [splitFrameAugment_eq_zeroEquiv_comp_boundary, LinearMap.comp_assoc,
    splitFrameBoundary_comp_boundary, LinearMap.comp_zero]

/-! ### 2. Tail-Ordered Standard Split Frames, Upper-Left Stabilizers, and Face Permutations -/

/-- Tail-ordered coordinate split `k`-frame `(e_{N-1}, e_{N-2}, …, e_{N-k})` in `R^N` (`k ≤ N`),
whose stabilizer in `GL_N(R)` is the upper-left block subgroup `glStabilizeLe (N - k ≤ N)`
(`\label{def:hs-sfc-tail-frame}`). -/
@[expose] def tailStdSplitFrame (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    SplitUnimodularFrame k N R where
  cols a := Pi.single ⟨N - 1 - a.val, by omega⟩ 1
  rows a := Pi.single ⟨N - 1 - a.val, by omega⟩ 1
  biorthogonal a b := by
    rw [Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩]
    · by_cases hab : a = b
      · subst hab
        simp
      · have hne : (⟨N - 1 - a.val, by omega⟩ : Fin N) ≠ ⟨N - 1 - b.val, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          exact hab (Fin.ext (by omega))
        simp [hab, hne]
    · intro m _ hm
      simp [Pi.single_eq_of_ne hm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private def permGL {N : ℕ} (R : Type u) [CommRing R] (σ : Equiv.Perm (Fin N)) : GL (Fin N) R where
  val := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  inv := Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm j) (fun m _ hm ↦ by
        simp only [Matrix.of_apply]
        have hne : m ≠ σ.symm j := hm
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Matrix.of_apply]
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ j) (fun m _ hm ↦ by
        simp only [Matrix.of_apply]
        have hne : m ≠ σ j := hm
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Matrix.of_apply, Equiv.symm_apply_apply]

private theorem permGL_mulVec_single {N : ℕ} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin N))
    (m : Fin N) :
    (permGL R σ).val *ᵥ (Pi.single m (1 : R) : Fin N → R) = Pi.single (σ m) 1 := by
  ext p
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [permGL, Pi.single_apply]

private theorem permGL_inv_transpose_mulVec_single {N : ℕ} {R : Type u} [CommRing R]
    (σ : Equiv.Perm (Fin N)) (m : Fin N) :
    ((permGL R σ)⁻¹).val.transpose *ᵥ (Pi.single m (1 : R) : Fin N → R) = Pi.single (σ m) 1 := by
  ext p
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one, Matrix.transpose_apply]
  change (permGL R σ).inv m p = (Pi.single (σ m) (1 : R) : Fin N → R) p
  simp only [permGL, Matrix.of_apply, Pi.single_apply]
  by_cases hp : p = σ m
  · subst hp
    simp
  · have hne : m ≠ σ.symm p := fun h ↦ hp (by rw [h, Equiv.apply_symm_apply])
    simp [hp, hne]

private theorem splitFrameAct_revPermGL {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N) :
    splitFrameAct (permGL R (Fin.revPerm (n := N))) (stdSplitFrame k N R hkn) =
      tailStdSplitFrame k N R hkn := by
  have hrev : ∀ a : Fin k, Fin.revPerm (Fin.castLE hkn a) = ⟨N - 1 - a.val, by omega⟩ := fun a ↦ by
    ext
    change (Fin.rev (Fin.castLE hkn a)).val = N - 1 - a.val
    rw [Fin.val_rev, Fin.val_castLE]
    have ha_lt := a.isLt
    omega
  ext a m
  · change ((permGL R Fin.revPerm).val *ᵥ (Pi.single (Fin.castLE hkn a) (1 : R))) m = _
    rw [permGL_mulVec_single, hrev a]
    rfl
  · change (((permGL R Fin.revPerm)⁻¹).val.transpose *ᵥ
        (Pi.single (Fin.castLE hkn a) (1 : R))) m = _
    rw [permGL_inv_transpose_mulVec_single, hrev a]
    rfl

/-- **Transitive `GL_N(R)`-Action on Tail-Ordered Split Frames**: over any commutative ring `R`
with `Ring.HasStableRange 2 R` and any `k, N : ℕ` satisfying `k = 0 ∨ k + 2 ≤ N`, `GL_N(R)` acts
transitively on `SplitUnimodularFrame k N R` (`\label{thm:hs-sfc-tail-stab}`). -/
theorem exists_gl_splitFrameAct_eq_tailStdSplitFrame {R : Type u} [CommRing R]
    [Ring.HasStableRange 2 R] {k N : ℕ} (hk : k = 0 ∨ k + 2 ≤ N)
    (u : SplitUnimodularFrame k N R) :
    ∃ g : GL (Fin N) R, splitFrameAct g u = tailStdSplitFrame k N R (by omega) := by
  rcases hk with rfl | hk2
  · refine ⟨1, ?_⟩
    rw [splitFrameAct_one, splitUnimodularFrame_zero_eq N R u,
      splitUnimodularFrame_zero_eq N R (tailStdSplitFrame 0 N R _)]
  · obtain ⟨s, -, hs⟩ := exists_slElementary_splitFrameAct_eq_stdSplitFrame hk2 u
    refine ⟨permGL R Fin.revPerm * s.toGL, ?_⟩
    rw [splitFrameAct_mul, hs, splitFrameAct_revPermGL (by omega)]

/-- Stabilizer subgroup in `GL (Fin N) R` of `tailStdSplitFrame k N R hkn`
(`\label{def:hs-sfc-tail-frame}`). -/
@[expose] def tailStabilizerSubgroup (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    Subgroup (GL (Fin N) R) where
  carrier := {g | splitFrameAct g (tailStdSplitFrame k N R hkn) = tailStdSplitFrame k N R hkn}
  one_mem' := splitFrameAct_one _
  mul_mem' {a b} ha hb := by
    change splitFrameAct (a * b) (tailStdSplitFrame k N R hkn) = tailStdSplitFrame k N R hkn
    rw [splitFrameAct_mul, hb, ha]
  inv_mem' {a} ha := by
    change splitFrameAct a⁻¹ (tailStdSplitFrame k N R hkn) = tailStdSplitFrame k N R hkn
    have h := congrArg (splitFrameAct a⁻¹) ha
    rw [← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one] at h
    exact h.symm

private theorem tailStab_entry_col {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g : GL (Fin N) R} (hg : g ∈ tailStabilizerSubgroup k N R hkn) (p : Fin N) (a : Fin k) :
    (g : Matrix (Fin N) (Fin N) R) p ⟨N - 1 - a.val, by omega⟩ =
      if p = ⟨N - 1 - a.val, by omega⟩ then 1 else 0 := by
  have hcol := congrArg (fun u : SplitUnimodularFrame k N R ↦ u.cols a p) hg
  change (g.val *ᵥ Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) p =
    (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) p at hcol
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hcol
  simpa [Pi.single_apply, eq_comm] using hcol

private theorem tailStab_entry_row {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g : GL (Fin N) R} (hg : g ∈ tailStabilizerSubgroup k N R hkn) (a : Fin k) (q : Fin N) :
    (g : Matrix (Fin N) (Fin N) R) ⟨N - 1 - a.val, by omega⟩ q =
      if (⟨N - 1 - a.val, by omega⟩ : Fin N) = q then 1 else 0 := by
  have hginv : g⁻¹ ∈ tailStabilizerSubgroup k N R hkn := inv_mem hg
  have hrow := congrArg (fun u : SplitUnimodularFrame k N R ↦ u.rows a q) hginv
  change (((g⁻¹)⁻¹).val.transpose *ᵥ Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) q =
    (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) q at hrow
  rw [inv_inv, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩
    (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hrow
  simpa [Matrix.transpose_apply, Pi.single_apply, eq_comm] using hrow

private theorem glStabilizeLe_mem_tailStabilizer {k N : ℕ} {R : Type u} [CommRing R]
    (hkn : k ≤ N) (h : GL (Fin (N - k)) R) :
    TauCeti.stabilizeGL R (Nat.sub_le N k) h ∈ tailStabilizerSubgroup k N R hkn := by
  change splitFrameAct (TauCeti.stabilizeGL R (Nat.sub_le N k) h) (tailStdSplitFrame k N R hkn) =
    tailStdSplitFrame k N R hkn
  ext a m
  · change ((TauCeti.stabilizeGL R (Nat.sub_le N k) h).val *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩
      (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), Pi.single_eq_same, mul_one]
    change (TauCeti.stabilizeGL R (Nat.sub_le N k) h : Matrix (Fin N) (Fin N) R) m
        ⟨N - 1 - a.val, by omega⟩ =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [TauCeti.coe_stabilizeGL_apply]
    have hnot : ¬ (N - 1 - a.val < N - k) := by omega
    simp [hnot, Matrix.one_apply, Pi.single_apply]
  · change (((TauCeti.stabilizeGL R (Nat.sub_le N k) h)⁻¹).val.transpose *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [← map_inv, Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨N - 1 - a.val, by omega⟩
      (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx])
      (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.transpose_apply, Pi.single_eq_same, mul_one]
    change (TauCeti.stabilizeGL R (Nat.sub_le N k) h⁻¹ : Matrix (Fin N) (Fin N) R)
        ⟨N - 1 - a.val, by omega⟩ m =
      (Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R) : Fin N → R) m
    rw [TauCeti.coe_stabilizeGL_apply]
    have hnot : ¬ (N - 1 - a.val < N - k) := by omega
    simp [hnot, Matrix.one_apply, Pi.single_apply, eq_comm]

private theorem tailStab_subblock_mul {k N : ℕ} {R : Type u} [CommRing R] {hkn : k ≤ N}
    {g₁ g₂ : GL (Fin N) R} (hg₁ : g₁ ∈ tailStabilizerSubgroup k N R hkn) :
    (Matrix.of fun i j : Fin (N - k) ↦
        (g₁ : Matrix (Fin N) (Fin N) R) (Fin.castLE (Nat.sub_le N k) i)
          (Fin.castLE (Nat.sub_le N k) j)) *
      (Matrix.of fun i j : Fin (N - k) ↦
        (g₂ : Matrix (Fin N) (Fin N) R) (Fin.castLE (Nat.sub_le N k) i)
          (Fin.castLE (Nat.sub_le N k) j)) =
      Matrix.of fun i j : Fin (N - k) ↦
        ((g₁ * g₂ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R)
          (Fin.castLE (Nat.sub_le N k) i) (Fin.castLE (Nat.sub_le N k) j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Units.val_mul]
  let emb : Fin (N - k) ↪ Fin N :=
    ⟨Fin.castLE (Nat.sub_le N k), Fin.castLE_injective (Nat.sub_le N k)⟩
  let f : Fin N → R := fun m ↦
    (g₁ : Matrix (Fin N) (Fin N) R) (Fin.castLE (Nat.sub_le N k) i) m *
      (g₂ : Matrix (Fin N) (Fin N) R) m (Fin.castLE (Nat.sub_le N k) j)
  change (∑ r : Fin (N - k), f (emb r)) = ∑ m : Fin N, f m
  rw [← Finset.sum_map Finset.univ emb f]
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not ↦ ?_
  dsimp only [f]
  by_cases hmk : m.val < N - k
  · exfalso
    exact hm_not (Finset.mem_map.mpr ⟨⟨m.val, hmk⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  · let a : Fin k := ⟨N - 1 - m.val, by omega⟩
    have hm_eq : m = ⟨N - 1 - a.val, by omega⟩ := Fin.ext (by
      dsimp only [a]
      omega)
    have hne : Fin.castLE (Nat.sub_le N k) i ≠ ⟨N - 1 - a.val, by omega⟩ :=
      Fin.ne_of_val_ne (by
        dsimp only [Fin.val_castLE, a]
        omega)
    rw [hm_eq, tailStab_entry_col hg₁ _ a]
    simp only [hne, ite_false, zero_mul]

/-- **Upper-Left Block Stabilizer Equality**: the stabilizer of `tailStdSplitFrame k N R hkn` in
`GL_N(R)` equals the exact range of `TauCeti.stabilizeGL R (Nat.sub_le N k)`
(`\label{thm:hs-sfc-tail-stab}`). -/
theorem tailStabilizerSubgroup_eq_range_glStabilizeLe (k N : ℕ) (R : Type u) [CommRing R]
    (hkn : k ≤ N) :
    tailStabilizerSubgroup k N R hkn = (TauCeti.stabilizeGL R (Nat.sub_le N k)).range := by
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · let h : GL (Fin (N - k)) R :=
      ⟨Matrix.of fun i j ↦
          (g : Matrix (Fin N) (Fin N) R) (Fin.castLE (Nat.sub_le N k) i)
            (Fin.castLE (Nat.sub_le N k) j),
        Matrix.of fun i j ↦
          ((g⁻¹ : GL (Fin N) R) : Matrix (Fin N) (Fin N) R) (Fin.castLE (Nat.sub_le N k) i)
            (Fin.castLE (Nat.sub_le N k) j),
        by
          rw [tailStab_subblock_mul hg, mul_inv_cancel]
          ext i j
          simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff],
        by
          rw [tailStab_subblock_mul (inv_mem hg), inv_mul_cancel]
          ext i j
          simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]⟩
    refine ⟨h, Units.ext (Matrix.ext fun p q ↦ ?_)⟩
    change (TauCeti.stabilizeGL R (Nat.sub_le N k) h : Matrix (Fin N) (Fin N) R) p q =
      (g : Matrix (Fin N) (Fin N) R) p q
    rw [TauCeti.coe_stabilizeGL_apply]
    by_cases hp : p.val < N - k
    · by_cases hq : q.val < N - k
      · simp only [hp, hq, and_self, ↓reduceDIte, h, Matrix.of_apply]
        have hp' : Fin.castLE (Nat.sub_le N k) ⟨p.val, hp⟩ = p := Fin.ext rfl
        have hq' : Fin.castLE (Nat.sub_le N k) ⟨q.val, hq⟩ = q := Fin.ext rfl
        rw [hp', hq']
      · simp only [hp, hq, and_false, ↓reduceDIte]
        let a : Fin k := ⟨N - 1 - q.val, by omega⟩
        have hq_eq : q = ⟨N - 1 - a.val, by omega⟩ := Fin.ext (by
          dsimp only [a]
          omega)
        have hne : p ≠ ⟨N - 1 - a.val, by omega⟩ :=
          Fin.ne_of_val_ne (by
            dsimp only [a]
            omega)
        rw [hq_eq, tailStab_entry_col hg p a]
        simp [hne]
    · simp only [hp, false_and, ↓reduceDIte]
      let a : Fin k := ⟨N - 1 - p.val, by omega⟩
      have hp_eq : p = ⟨N - 1 - a.val, by omega⟩ := Fin.ext (by
        dsimp only [a]
        omega)
      rw [hp_eq, tailStab_entry_row hg a q]
      simp [Matrix.one_apply]
  · rintro _ ⟨h, rfl⟩
    exact glStabilizeLe_mem_tailStabilizer hkn h

/-- Canonical multiplicative isomorphism between `tailStabilizerSubgroup k N R hkn` and
`GL (Fin (N - k)) R` whose inverse is `TauCeti.stabilizeGL R (Nat.sub_le N k)`
(`\label{def:hs-sfc-tail-frame}`). -/
def tailStabilizerMulEquiv (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    tailStabilizerSubgroup k N R hkn ≃* GL (Fin (N - k)) R :=
  ((MulEquiv.ofBijective
      ((TauCeti.stabilizeGL R (Nat.sub_le N k)).codRestrict (tailStabilizerSubgroup k N R hkn)
        (glStabilizeLe_mem_tailStabilizer hkn))
      ⟨fun _ _ h ↦ TauCeti.stabilizeGL_injective (Nat.sub_le N k) (congrArg Subtype.val h),
        fun ⟨g, hg⟩ ↦ by
          rw [tailStabilizerSubgroup_eq_range_glStabilizeLe] at hg
          obtain ⟨h, hh⟩ := hg
          exact ⟨h, Subtype.ext hh⟩⟩)).symm

/-- `tailStabilizerMulEquiv.symm` embeds into `GL (Fin N) R` as `TauCeti.stabilizeGL`
(`\label{thm:hs-sfc-tail-stab}`). -/
@[scoped simp]
theorem coe_tailStabilizerMulEquiv_symm {k N : ℕ} {R : Type u} [CommRing R] (hkn : k ≤ N)
    (h : GL (Fin (N - k)) R) :
    ((tailStabilizerMulEquiv k N R hkn).symm h : GL (Fin N) R) =
      TauCeti.stabilizeGL R (Nat.sub_le N k) h := by
  rfl

/-- Compatibility of `tailStabilizerSubgroup` with `splitFrameStabilizerSubgroup` via `revPerm`
(`\label{thm:hs-sfc-tail-stab}`). -/
theorem tailStabilizer_iso_splitFrameStabilizer (k N : ℕ) (R : Type u) [CommRing R] (hkn : k ≤ N) :
    Nonempty (tailStabilizerSubgroup k N R hkn ≃* splitFrameStabilizerSubgroup k N R hkn) :=
  ⟨(tailStabilizerMulEquiv k N R hkn).trans (splitFrameStabilizerMulEquiv k N R hkn).symm⟩

private def faceCyclePerm {k N : ℕ} (hk : k + 1 ≤ N) (i : Fin (k + 1)) : Equiv.Perm (Fin N) where
  toFun m :=
    if m.val = N - 1 - k then ⟨N - 1 - i.val, by omega⟩
    else if N - k ≤ m.val ∧ m.val ≤ N - 1 - i.val then ⟨m.val - 1, by omega⟩
    else m
  invFun m :=
    if h1 : m.val = N - 1 - i.val then ⟨N - 1 - k, by omega⟩
    else if h2 : N - 1 - k ≤ m.val ∧ m.val < N - 1 - i.val then ⟨m.val + 1, by omega⟩
    else m
  left_inv m := by
    have hi_lt := i.isLt
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals
      try dsimp only at *
      try omega
    all_goals
      apply Fin.ext
      dsimp only
      omega
  right_inv m := by
    have hi_lt := i.isLt
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals
      try dsimp only at *
      try omega
    all_goals
      apply Fin.ext
      dsimp only
      omega

private theorem faceCyclePerm_fix_lt {k N : ℕ} (hk : k + 1 ≤ N) (i : Fin (k + 1)) (m : Fin N)
    (hm : m.val < N - (k + 1)) : faceCyclePerm hk i m = m := by
  have hi_lt := i.isLt
  dsimp only [faceCyclePerm, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private theorem faceCyclePerm_apply_tail {k N : ℕ} (hk : k + 1 ≤ N) (i : Fin (k + 1))
    (a : Fin k) :
    faceCyclePerm hk i ⟨N - 1 - a.val, by omega⟩ =
      ⟨N - 1 - (i.succAbove a).val, by omega⟩ := by
  have ha_lt := a.isLt
  have hi_lt := i.isLt
  dsimp only [faceCyclePerm, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · omega
  · refine Fin.ext ?_
    have hge : ¬ a.val < i.val := by omega
    have hsucc : (i.succAbove a).val = a.val + 1 := by
      simp [Fin.succAbove, Fin.lt_def, hge]
    dsimp only
    omega
  · refine Fin.ext ?_
    have hlt : a.val < i.val := by omega
    have hsucc : (i.succAbove a).val = a.val := by
      simp [Fin.succAbove, Fin.lt_def, hlt]
    dsimp only
    omega

/-- Orthogonal permutation matrix `γ_i ∈ GL_N(R)` transporting `tailStdSplitFrame k N R` to the
`i`-th face `splitFrameFace i (tailStdSplitFrame (k + 1) N R)` while fixing the first
`N - (k + 1)` basis coordinates (`\label{def:hs-sfc-face-perm}`). -/
def facePermMatrix {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) : GL (Fin N) R :=
  permGL R (faceCyclePerm hk i)

/-- `facePermMatrix R hk i` sends `tailStdSplitFrame k N R` to the `i`-th face of
`tailStdSplitFrame (k + 1) N R` (`\label{thm:hs-sfc-face-perm}`). -/
theorem splitFrameAct_facePermMatrix {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) :
    splitFrameAct (facePermMatrix R hk i) (tailStdSplitFrame k N R (by omega)) =
      splitFrameFace i (tailStdSplitFrame (k + 1) N R hk) := by
  ext a m
  · change ((permGL R (faceCyclePerm hk i)).val *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - (i.succAbove a).val, by omega⟩ (1 : R) : Fin N → R) m
    rw [permGL_mulVec_single, faceCyclePerm_apply_tail]
  · change (((permGL R (faceCyclePerm hk i))⁻¹).val.transpose *ᵥ
        Pi.single ⟨N - 1 - a.val, by omega⟩ (1 : R)) m =
      (Pi.single ⟨N - 1 - (i.succAbove a).val, by omega⟩ (1 : R) : Fin N → R) m
    rw [permGL_inv_transpose_mulVec_single, faceCyclePerm_apply_tail]

/-- `facePermMatrix R hk i` commutes pointwise with `TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h`
for every `h ∈ GL (Fin (N - (k + 1))) R` (`\label{thm:hs-sfc-face-perm}`). -/
theorem facePermMatrix_comm_glStabilizeLe {k N : ℕ} (R : Type u) [CommRing R] (hk : k + 1 ≤ N)
    (i : Fin (k + 1)) (h : GL (Fin (N - (k + 1))) R) :
    facePermMatrix R hk i * TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h =
      TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h * facePermMatrix R hk i := by
  apply Units.ext
  ext p q
  change ((permGL R (faceCyclePerm hk i) *
      TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h).val) p q =
    ((TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h *
      permGL R (faceCyclePerm hk i)).val) p q
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
  let σ := faceCyclePerm hk i
  have hlhs : (∑ m : Fin N, (permGL R σ).val p m *
      (TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h : Matrix (Fin N) (Fin N) R) m q) =
      (TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h : Matrix (Fin N) (Fin N) R)
        (σ.symm p) q := by
    rw [Finset.sum_eq_single (σ.symm p)
      (fun m _ hm ↦ by
        simp only [permGL, Matrix.of_apply]
        have hne : p ≠ σ m := fun hp ↦ hm (by rw [hp, Equiv.symm_apply_apply])
        simp [hne])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [permGL]
  have hrhs : (∑ m : Fin N,
      (TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h : Matrix (Fin N) (Fin N) R) p m *
        (permGL R σ).val m q) =
      (TauCeti.stabilizeGL R (Nat.sub_le N (k + 1)) h : Matrix (Fin N) (Fin N) R)
        p (σ q) := by
    rw [Finset.sum_eq_single (σ q)
      (fun m _ hm ↦ by
        simp only [permGL, Matrix.of_apply]
        simp [hm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [permGL]
  rw [hlhs, hrhs, TauCeti.coe_stabilizeGL_apply, TauCeti.coe_stabilizeGL_apply]
  have hlt_iff : ∀ x : Fin N, (σ x).val < N - (k + 1) ↔ x.val < N - (k + 1) := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rwa [faceCyclePerm_fix_lt hk i x hx]⟩
    by_contra hge
    have hfix : σ ⟨(σ x).val, (σ x).isLt⟩ = ⟨(σ x).val, (σ x).isLt⟩ :=
      faceCyclePerm_fix_lt hk i (σ x) hx
    have heq : σ x = x := σ.injective hfix
    rw [heq] at hx
    exact hge hx
  have hsymm_fix : ∀ x : Fin N, x.val < N - (k + 1) → σ.symm x = x := fun x hx ↦
    (Equiv.symm_apply_eq σ).mpr (faceCyclePerm_fix_lt hk i x hx).symm
  have hsymm_lt : (σ.symm p).val < N - (k + 1) ↔ p.val < N - (k + 1) := by
    have h := hlt_iff (σ.symm p)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  by_cases hp : p.val < N - (k + 1)
  · by_cases hq : q.val < N - (k + 1)
    · have hp' : (σ.symm p).val < N - (k + 1) := hsymm_lt.mpr hp
      have hq' : (σ q).val < N - (k + 1) := (hlt_iff q).mpr hq
      simp only [hp, hq, hp', hq', and_self, ↓reduceDIte]
      have hpeq : σ.symm p = p := hsymm_fix p hp
      have hqeq : σ q = q := faceCyclePerm_fix_lt hk i q hq
      have hpeqv : (⟨(σ.symm p).val, hp'⟩ : Fin (N - (k + 1))) = ⟨p.val, hp⟩ :=
        Fin.ext (congrArg (fun x : Fin N ↦ x.val) hpeq)
      have hqeqv : (⟨q.val, hq⟩ : Fin (N - (k + 1))) = ⟨(σ q).val, hq'⟩ :=
        Fin.ext (congrArg (fun x : Fin N ↦ x.val) hqeq).symm
      rw [hpeqv, hqeqv]
    · have hp' : (σ.symm p).val < N - (k + 1) := hsymm_lt.mpr hp
      have hq' : ¬ (σ q).val < N - (k + 1) := mt (hlt_iff q).mp hq
      simp only [hp, hq, hp', hq', and_false, ↓reduceDIte, Matrix.one_apply]
      have hne1 : σ.symm p ≠ q := fun h ↦ hq (h ▸ hp')
      have hne2 : p ≠ σ q := fun h ↦ hq' (h ▸ hp)
      simp [hne1, hne2]
  · have hp' : ¬ (σ.symm p).val < N - (k + 1) := mt hsymm_lt.mp hp
    simp only [hp, hp', false_and, ↓reduceDIte, Matrix.one_apply]
    by_cases hpq : p = σ q
    · simp only [hpq, Equiv.symm_apply_apply, ↓reduceIte]
    · have hsq : σ.symm p ≠ q := fun h ↦ hpq ((Equiv.symm_apply_eq σ).mp h)
      simp only [hpq, hsq, ↓reduceIte]

/-! ### 3. Equivariant Chain Complex in `Rep ℤ (GL (Fin N) R)` and Induced-Module Identification -/

/-- `GL_N(R)`-representation on integral split `k`-frame chains `ℤ[SplitUnimodularFrame k N R]`
(`\label{def:hs-sfc-rep}`). -/
@[expose] def splitFrameRep (R : Type) [CommRing R] (N k : ℕ) : Rep ℤ (GL (Fin N) R) :=
  Rep.of
    { toFun := fun g ↦ splitFrameChainAct k N g
      map_one' := splitFrameChainAct_one k N
      map_mul' := splitFrameChainAct_mul k N }

/-- `GL_N(R)`-equivariant `i`-th face morphism `splitFrameRep R N (k + 1) ⟶ splitFrameRep R N k`
(`\label{def:hs-sfc-rep}`). -/
@[expose] def splitFrameFaceRep (R : Type) [CommRing R] (N k : ℕ) (i : Fin (k + 1)) :
    splitFrameRep R N (k + 1) ⟶ splitFrameRep R N k :=
  Rep.ofHom
    ⟨Finsupp.lmapDomain ℤ ℤ (splitFrameFace i), fun g ↦ by
      refine Finsupp.lhom_ext fun u c ↦ ?_
      change Finsupp.lmapDomain ℤ ℤ (splitFrameFace i)
          (splitFrameChainAct (k + 1) N g (Finsupp.single u c)) =
        splitFrameChainAct k N g (Finsupp.lmapDomain ℤ ℤ (splitFrameFace i) (Finsupp.single u c))
      simp [splitFrameChainAct, splitFrameFace_splitFrameAct]⟩

/-- `GL_N(R)`-equivariant boundary morphism `splitFrameRep R N (k + 1) ⟶ splitFrameRep R N k`
(`\label{def:hs-sfc-rep}`). -/
@[expose] def splitFrameBoundaryRep (R : Type) [CommRing R] (N k : ℕ) :
    splitFrameRep R N (k + 1) ⟶ splitFrameRep R N k :=
  Rep.ofHom ⟨splitFrameBoundary k N R, fun g ↦ LinearMap.ext (splitFrameBoundary_chainAct k N g)⟩

/-- `splitFrameBoundaryRep` is the alternating sum of `splitFrameFaceRep`
(`\label{def:hs-sfc-rep}`). -/
theorem splitFrameBoundaryRep_eq_sum_faceRep (R : Type) [CommRing R] (N k : ℕ) :
    splitFrameBoundaryRep R N k =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • splitFrameFaceRep R N k i := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
  change splitFrameBoundary k N R (Finsupp.single u c) =
    (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • splitFrameFaceRep R N k i).hom.toLinearMap
      (Finsupp.single u c)
  rw [splitFrameBoundary_single]
  let F : Finset (Fin (k + 1)) → (splitFrameRep R N (k + 1) ⟶ splitFrameRep R N k) :=
    fun s ↦ ∑ i ∈ s, (-1 : ℤ) ^ (i : ℕ) • splitFrameFaceRep R N k i
  have hsum : ∀ s : Finset (Fin (k + 1)),
      (F s).hom.toLinearMap =
        ∑ i ∈ s, (-1 : ℤ) ^ (i : ℕ) • (splitFrameFaceRep R N k i).hom.toLinearMap := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih =>
      have hF : F (insert a t) = (-1 : ℤ) ^ (a : ℕ) • splitFrameFaceRep R N k a + F t :=
        Finset.sum_insert ha
      rw [hF, Finset.sum_insert ha]
      change ((-1 : ℤ) ^ (a : ℕ) • (splitFrameFaceRep R N k a).hom.toLinearMap) +
        (F t).hom.toLinearMap = _
      rw [ih]
  change _ = (F Finset.univ).hom.toLinearMap (Finsupp.single u c)
  rw [hsum Finset.univ]
  have hval : (∑ i : Fin (k + 1),
        (-1 : ℤ) ^ (i : ℕ) • (splitFrameFaceRep R N k i).hom.toLinearMap) (Finsupp.single u c) =
      ∑ i : Fin (k + 1),
        ((-1 : ℤ) ^ (i : ℕ) • (splitFrameFaceRep R N k i).hom.toLinearMap) (Finsupp.single u c) :=
    LinearMap.sum_apply _ _ _
  rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (splitFrameFace i u) c =
    (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℤ ℤ (splitFrameFace i) (Finsupp.single u c)
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- **Augmented Equivariant Split-Frame Chain Complex** in `Rep ℤ (GL (Fin N) R)` with degree `0`
equal to `splitFrameRep R N 0 ≅ ℤ` and degree `p + 1` equal to `ℤ[SplitFrameSimplex R N p]`
(`\label{def:hs-sfc-rep}`). -/
@[expose] def splitFrameChainComplex (R : Type) [CommRing R] (N : ℕ) :
    ChainComplex (Rep ℤ (GL (Fin N) R)) ℕ :=
  ChainComplex.of (fun k ↦ splitFrameRep R N k) (fun k ↦ splitFrameBoundaryRep R N k) fun k ↦ by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
    change splitFrameBoundary k N R (splitFrameBoundary (k + 1) N R (Finsupp.single u c)) = 0
    rw [← LinearMap.comp_apply, splitFrameBoundary_comp_boundary]
    rfl

/-- Canonical `GL_N(R)`-representation isomorphism `splitFrameRep R N 0 ≅ Rep.trivial ℤ G ℤ`
(`\label{def:hs-sfc-rep}`). -/
@[expose] def splitFrameRepZeroIso (R : Type) [CommRing R] (N : ℕ) :
    splitFrameRep R N 0 ≅ trivialGLRep ℤ N R ℤ where
  hom := Rep.ofHom
    ⟨(splitFrameZeroChainEquiv N R).toLinearMap, fun g ↦ by
      refine Finsupp.lhom_ext fun u c ↦ ?_
      change splitFrameZeroChainEquiv N R (Finsupp.lmapDomain ℤ ℤ (splitFrameAct g)
          (Finsupp.single u c)) =
        splitFrameZeroChainEquiv N R (Finsupp.single u c)
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        splitUnimodularFrame_zero_eq N R (splitFrameAct g u),
        splitUnimodularFrame_zero_eq N R u]⟩
  inv := Rep.ofHom
    ⟨(splitFrameZeroChainEquiv N R).symm.toLinearMap, fun g ↦ by
      refine LinearMap.ext fun c ↦ ?_
      change Finsupp.single (emptySplitFrame N R) c =
        Finsupp.lmapDomain ℤ ℤ (splitFrameAct g) (Finsupp.single (emptySplitFrame N R) c)
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        splitUnimodularFrame_zero_eq N R (splitFrameAct g (emptySplitFrame N R))]⟩
  hom_inv_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
    exact (splitFrameZeroChainEquiv N R).left_inv (Finsupp.single u c)
  inv_hom_id := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun c ↦ ?_))
    exact (splitFrameZeroChainEquiv N R).right_inv c

private theorem indResHomEquiv_symm_mk {G H : Type} [Group G] [Group H] (φ : G →* H)
    (A : Rep ℤ G) (B : Rep ℤ H) (f : A ⟶ Rep.res φ B) (h : H) (a : A) :
    ((Rep.indResHomEquiv φ A B).symm f).hom (Representation.IndV.mk φ A.ρ h a) =
      B.ρ h⁻¹ (f.hom a) := by
  have h1 := Rep.hom_comm_apply ((Rep.indResHomEquiv φ A B).symm f) h⁻¹
    (Representation.IndV.mk φ A.ρ 1 a)
  rw [Representation.ind_mk, inv_inv, one_mul] at h1
  have h2 : ((Rep.indResHomEquiv φ A B).symm f).hom (Representation.IndV.mk φ A.ρ 1 a) =
      f.hom a :=
    congrArg (fun ψ : A ⟶ Rep.res φ B ↦ ψ.hom a) ((Rep.indResHomEquiv φ A B).apply_symm_apply f)
  rw [h1, h2]

/-- **Orbit-Stabilizer Induced Representation Isomorphism (Subgroup Form)**: whenever
`Ring.HasStableRange 2 R` and `k = 0 ∨ k + 2 ≤ N`, the `GL_N(R)`-module `splitFrameRep R N k` is
canonically isomorphic to `Ind_{Stab(tailStdSplitFrame k)}^{GL_N(R)} ℤ`
(`\label{thm:hs-sfc-induced}`). -/
def splitFrameRepIsoInd (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {k N : ℕ}
    (hk : k = 0 ∨ k + 2 ≤ N) :
    Rep.ind (tailStabilizerSubgroup k N R (by omega)).subtype
        (Rep.trivial ℤ (tailStabilizerSubgroup k N R (by omega)) ℤ) ≅
      splitFrameRep R N k := by
  let H := tailStabilizerSubgroup k N R (by omega)
  let e0 := tailStdSplitFrame k N R (by omega)
  let toFunRep : Rep.ind H.subtype (Rep.trivial ℤ H ℤ) ⟶ splitFrameRep R N k :=
    (Rep.indResHomEquiv H.subtype (Rep.trivial ℤ H ℤ) (splitFrameRep R N k)).symm
      (Rep.ofHom
        ⟨Finsupp.lsingle e0, fun s ↦ by
          refine LinearMap.ext fun c ↦ ?_
          change Finsupp.single e0 c =
            Finsupp.lmapDomain ℤ ℤ (splitFrameAct (s : GL (Fin N) R)) (Finsupp.single e0 c)
          rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, s.2]⟩)
  have hto_mk : ∀ (g : GL (Fin N) R) (c : ℤ),
      toFunRep.hom (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ g c) =
        Finsupp.single (splitFrameAct g⁻¹ e0) c := fun g c ↦ by
    rw [indResHomEquiv_symm_mk]
    change Finsupp.lmapDomain ℤ ℤ (splitFrameAct g⁻¹) (Finsupp.single e0 c) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let invMap : (SplitUnimodularFrame k N R →₀ ℤ) →ₗ[ℤ]
      Representation.IndV H.subtype (Rep.trivial ℤ H ℤ).ρ :=
    Finsupp.lsum ℤ fun u ↦
      Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ
        (Classical.choose (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u))
  have hinv_single : ∀ (u : SplitUnimodularFrame k N R) (c : ℤ),
      invMap (Finsupp.single u c) =
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ
          (Classical.choose (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)) c := fun u c ↦ by
    exact Finsupp.lsum_single _ _ u c
  have hinv_well : ∀ (u : SplitUnimodularFrame k N R) (g : GL (Fin N) R) (c : ℤ),
      splitFrameAct g u = e0 →
        Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ g c =
          invMap (Finsupp.single u c) := fun u g c hgu ↦ by
    let g₀ := Classical.choose (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
    have hg₀ : splitFrameAct g₀ u = e0 :=
      Classical.choose_spec (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
    have hmem : g * g₀⁻¹ ∈ H := by
      change splitFrameAct (g * g₀⁻¹) e0 = e0
      rw [← hg₀, ← splitFrameAct_mul, mul_assoc, inv_mul_cancel, mul_one, hgu, hg₀]
    let s : H := ⟨g * g₀⁻¹, hmem⟩
    have hgs : (s : GL (Fin N) R) * g₀ = g := by
      change g * g₀⁻¹ * g₀ = g
      group
    rw [hinv_single, ← hgs]
    have hcoinv := Representation.Coinvariants.mk_self_apply (ρ := Representation.tprod
      ((Representation.leftRegular ℤ (GL (Fin N) R)).comp H.subtype)
      (Rep.trivial ℤ H ℤ).ρ) s (MonoidAlgebra.single g₀ (1 : ℤ) ⊗ₜ[ℤ] c)
    simpa [Representation.IndV.mk, Representation.ofMulAction_single] using hcoinv
  let invRep : splitFrameRep R N k ⟶ Rep.ind H.subtype (Rep.trivial ℤ H ℤ) :=
    Rep.ofHom
      ⟨invMap, fun g ↦ by
        refine Finsupp.lhom_ext fun u c ↦ ?_
        let g₀ := Classical.choose (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
        have hg₀ : splitFrameAct g₀ u = e0 :=
          Classical.choose_spec (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
        change invMap (Finsupp.lmapDomain ℤ ℤ (splitFrameAct g) (Finsupp.single u c)) =
          (Rep.ind H.subtype (Rep.trivial ℤ H ℤ)).ρ g (invMap (Finsupp.single u c))
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [← hinv_well (splitFrameAct g u) (g₀ * g⁻¹) c (by
          rw [← splitFrameAct_mul, mul_assoc, inv_mul_cancel, mul_one, hg₀]), hinv_single]
        exact (Representation.ind_mk H.subtype (Rep.trivial ℤ H ℤ).ρ g g₀ c).symm⟩
  exact
    { hom := toFunRep
      inv := invRep
      hom_inv_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (Representation.IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun c ↦ ?_))
        change invMap (toFunRep.hom
          (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ g c)) = _
        rw [hto_mk]
        exact (hinv_well (splitFrameAct g⁻¹ e0) g c (by
          rw [← splitFrameAct_mul, mul_inv_cancel, splitFrameAct_one])).symm
      inv_hom_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (Finsupp.lhom_ext fun u c ↦ ?_))
        let g₀ := Classical.choose (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
        have hg₀ : splitFrameAct g₀ u = e0 :=
          Classical.choose_spec (exists_gl_splitFrameAct_eq_tailStdSplitFrame hk u)
        change toFunRep.hom (invMap (Finsupp.single u c)) = Finsupp.single u c
        rw [hinv_single, hto_mk, ← hg₀, ← splitFrameAct_mul, inv_mul_cancel, splitFrameAct_one] }

/-- Evaluation of `(splitFrameRepIsoInd R hk).hom` on `IndV.mk g c`
(`\label{thm:hs-sfc-induced}`). -/
theorem splitFrameRepIsoInd_hom_mk (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {k N : ℕ}
    (hk : k = 0 ∨ k + 2 ≤ N) (g : GL (Fin N) R) (c : ℤ) :
    (splitFrameRepIsoInd R hk).hom.hom
        (Representation.IndV.mk (tailStabilizerSubgroup k N R (by omega)).subtype
          (Rep.trivial ℤ (tailStabilizerSubgroup k N R (by omega)) ℤ).ρ g c) =
      Finsupp.single (splitFrameAct g⁻¹ (tailStdSplitFrame k N R (by omega))) c := by
  change ((Rep.indResHomEquiv _ _ _).symm _).hom _ = _
  rw [indResHomEquiv_symm_mk]
  change Finsupp.lmapDomain ℤ ℤ (splitFrameAct g⁻¹) (Finsupp.single _ c) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Evaluation of `(splitFrameRepIsoInd R hk).inv` on `Finsupp.single (g⁻¹ · tailStd) c`
(`\label{thm:hs-sfc-induced}`). -/
theorem splitFrameRepIsoInd_inv_single_act (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hk : k = 0 ∨ k + 2 ≤ N) (g : GL (Fin N) R) (c : ℤ) :
    (splitFrameRepIsoInd R hk).inv.hom
        (Finsupp.single (splitFrameAct g⁻¹ (tailStdSplitFrame k N R (by omega))) c) =
      Representation.IndV.mk (tailStabilizerSubgroup k N R (by omega)).subtype
        (Rep.trivial ℤ (tailStabilizerSubgroup k N R (by omega)) ℤ).ρ g c := by
  let H := tailStabilizerSubgroup k N R (by omega)
  let x : Rep.ind H.subtype (Rep.trivial ℤ H ℤ) :=
    Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ g c
  have h := congrArg (fun f : Rep.ind H.subtype (Rep.trivial ℤ H ℤ) ⟶
      Rep.ind H.subtype (Rep.trivial ℤ H ℤ) ↦ f.hom x) (splitFrameRepIsoInd R hk).hom_inv_id
  change (splitFrameRepIsoInd R hk).inv.hom ((splitFrameRepIsoInd R hk).hom.hom x) = x at h
  rw [splitFrameRepIsoInd_hom_mk] at h
  exact h

/-- **Orbit-Stabilizer Induced Representation Isomorphism (`GL_{N-k}(R)` Form)**:
`Ind_{GL_{N-k}(R)}^{GL_N(R)} ℤ ≅ splitFrameRep R N k` along `TauCeti.stabilizeGL R (Nat.sub_le N k)`
(`\label{thm:hs-sfc-induced}`). -/
def splitFrameRepIsoIndGL (R : Type) [CommRing R] [Ring.HasStableRange 2 R] {k N : ℕ}
    (hk : k = 0 ∨ k + 2 ≤ N) :
    Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ) ≅
      splitFrameRep R N k := by
  let H := tailStabilizerSubgroup k N R (by omega)
  let e : H ≃* GL (Fin (N - k)) R := tailStabilizerMulEquiv k N R (by omega)
  let homMap : Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ) ⟶
      Rep.ind H.subtype (Rep.trivial ℤ H ℤ) :=
    (Rep.indResHomEquiv (TauCeti.stabilizeGL R (Nat.sub_le N k))
      (trivialGLRep ℤ (N - k) R ℤ) (Rep.ind H.subtype (Rep.trivial ℤ H ℤ))).symm
      (Rep.ofHom
        ⟨Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1, fun h ↦ by
          refine LinearMap.ext fun c ↦ ?_
          change Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c =
            (Rep.ind H.subtype (Rep.trivial ℤ H ℤ)).ρ (TauCeti.stabilizeGL R (Nat.sub_le N k) h)
              (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c)
          rw [Representation.ind_mk, one_mul]
          have hcoinv := Representation.Coinvariants.mk_self_apply
            (ρ := Representation.tprod
              ((Representation.leftRegular ℤ (GL (Fin N) R)).comp H.subtype)
              (Rep.trivial ℤ H ℤ).ρ)
            (e.symm h) (MonoidAlgebra.single (TauCeti.stabilizeGL R (Nat.sub_le N k) h)⁻¹ (1 : ℤ)
              ⊗ₜ[ℤ] c)
          have he_coe : ((e.symm h : H) : GL (Fin N) R) =
              TauCeti.stabilizeGL R (Nat.sub_le N k) h :=
            coe_tailStabilizerMulEquiv_symm (by omega) h
          simpa [Representation.IndV.mk, Representation.ofMulAction_single, he_coe] using
            hcoinv⟩)
  let invMap : Rep.ind H.subtype (Rep.trivial ℤ H ℤ) ⟶
      Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ) :=
    (Rep.indResHomEquiv H.subtype (Rep.trivial ℤ H ℤ)
      (Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ))).symm
      (Rep.ofHom
        ⟨Representation.IndV.mk (TauCeti.stabilizeGL R (Nat.sub_le N k))
            (trivialGLRep ℤ (N - k) R ℤ).ρ 1, fun s ↦ by
          refine LinearMap.ext fun c ↦ ?_
          change Representation.IndV.mk (TauCeti.stabilizeGL R (Nat.sub_le N k))
              (trivialGLRep ℤ (N - k) R ℤ).ρ 1 c =
            (Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ)).ρ
              (s : GL (Fin N) R)
              (Representation.IndV.mk (TauCeti.stabilizeGL R (Nat.sub_le N k))
                (trivialGLRep ℤ (N - k) R ℤ).ρ 1 c)
          rw [Representation.ind_mk, one_mul]
          have hs_eq : TauCeti.stabilizeGL R (Nat.sub_le N k) (e s) = (s : GL (Fin N) R) := by
            rw [← coe_tailStabilizerMulEquiv_symm (by omega), e.symm_apply_apply]
          have hcoinv := Representation.Coinvariants.mk_self_apply
            (ρ := Representation.tprod
              ((Representation.leftRegular ℤ (GL (Fin N) R)).comp
                (TauCeti.stabilizeGL R (Nat.sub_le N k)))
              (trivialGLRep ℤ (N - k) R ℤ).ρ)
            (e s) (MonoidAlgebra.single (s : GL (Fin N) R)⁻¹ (1 : ℤ) ⊗ₜ[ℤ] c)
          simpa [Representation.IndV.mk, Representation.ofMulAction_single, hs_eq] using
            hcoinv⟩)
  let indEquiv :
      Rep.ind (TauCeti.stabilizeGL R (Nat.sub_le N k)) (trivialGLRep ℤ (N - k) R ℤ) ≅
        Rep.ind H.subtype (Rep.trivial ℤ H ℤ) :=
    { hom := homMap
      inv := invMap
      hom_inv_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (Representation.IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun c ↦ ?_))
        change invMap.hom (homMap.hom (Representation.IndV.mk _ _ g c)) =
          Representation.IndV.mk _ _ g c
        dsimp only [homMap]
        rw [indResHomEquiv_symm_mk]
        change invMap.hom (Representation.ind H.subtype (Rep.trivial ℤ H ℤ).ρ g⁻¹
          (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c)) = _
        rw [Representation.ind_mk, inv_inv, one_mul]
        dsimp only [invMap]
        rw [indResHomEquiv_symm_mk]
        change Representation.ind (TauCeti.stabilizeGL R (Nat.sub_le N k))
          (trivialGLRep ℤ (N - k) R ℤ).ρ g⁻¹
          (Representation.IndV.mk (TauCeti.stabilizeGL R (Nat.sub_le N k))
            (trivialGLRep ℤ (N - k) R ℤ).ρ 1 c) = _
        rw [Representation.ind_mk, inv_inv, one_mul]
      inv_hom_id := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (Representation.IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun c ↦ ?_))
        change homMap.hom (invMap.hom (Representation.IndV.mk _ _ g c)) =
          Representation.IndV.mk _ _ g c
        dsimp only [invMap]
        rw [indResHomEquiv_symm_mk]
        change homMap.hom (Representation.ind (TauCeti.stabilizeGL R (Nat.sub_le N k))
          (trivialGLRep ℤ (N - k) R ℤ).ρ g⁻¹
          (Representation.IndV.mk (TauCeti.stabilizeGL R (Nat.sub_le N k))
            (trivialGLRep ℤ (N - k) R ℤ).ρ 1 c)) = _
        rw [Representation.ind_mk, inv_inv, one_mul]
        dsimp only [homMap]
        rw [indResHomEquiv_symm_mk]
        change Representation.ind H.subtype (Rep.trivial ℤ H ℤ).ρ g⁻¹
          (Representation.IndV.mk H.subtype (Rep.trivial ℤ H ℤ).ρ 1 c) = _
        rw [Representation.ind_mk, inv_inv, one_mul] }
  exact indEquiv.trans (splitFrameRepIsoInd R hk)

/-- Under `splitFrameRepIsoInd`, the `i`-th face morphism `splitFrameFaceRep R N k i` sends the
canonical generator `⟦1 ⊗ c⟧` to `⟦(facePermMatrix R hk i)⁻¹ ⊗ c⟧`
(`\label{thm:hs-sfc-face-perm}`). -/
theorem splitFrameFaceRep_ind_generator (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hk : k + 3 ≤ N) (i : Fin (k + 1)) (c : ℤ) :
    ((splitFrameRepIsoInd R (Or.inr hk)).hom ≫ splitFrameFaceRep R N k i ≫
        (splitFrameRepIsoInd R (if hk0 : k = 0 then Or.inl hk0 else Or.inr (by omega))).inv).hom
        (Representation.IndV.mk (tailStabilizerSubgroup (k + 1) N R (by omega)).subtype
          (Rep.trivial ℤ (tailStabilizerSubgroup (k + 1) N R (by omega)) ℤ).ρ 1 c) =
      Representation.IndV.mk (tailStabilizerSubgroup k N R (by omega)).subtype
        (Rep.trivial ℤ (tailStabilizerSubgroup k N R (by omega)) ℤ).ρ
        (facePermMatrix R (by omega) i)⁻¹ c := by
  let hk' : k = 0 ∨ k + 2 ≤ N := if hk0 : k = 0 then Or.inl hk0 else Or.inr (by omega)
  have h1 := splitFrameRepIsoInd_hom_mk R (Or.inr hk) (1 : GL (Fin N) R) c
  rw [inv_one, splitFrameAct_one] at h1
  change (splitFrameRepIsoInd R hk').inv.hom
      ((splitFrameFaceRep R N k i).hom ((splitFrameRepIsoInd R (Or.inr hk)).hom.hom _)) = _
  rw [h1]
  have hface : (splitFrameFaceRep R N k i).hom
      (Finsupp.single (tailStdSplitFrame (k + 1) N R (by omega)) c) =
      Finsupp.single (splitFrameFace i (tailStdSplitFrame (k + 1) N R (by omega))) c := by
    change Finsupp.lmapDomain ℤ ℤ (splitFrameFace i) (Finsupp.single _ c) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [hface, ← splitFrameAct_facePermMatrix R (by omega) i,
    ← inv_inv (facePermMatrix R (by omega) i)]
  exact splitFrameRepIsoInd_inv_single_act R hk' (facePermMatrix R (by omega) i)⁻¹ c

/-! ### 4. Ground Producers and Rank-`2` Disconnectedness Sharpness -/

private def isCoordAlignedTwo {R : Type u} [CommRing R] (u : SplitUnimodularFrame 1 2 R) : Prop :=
  (u.cols 0 0 = 0 ∧ u.rows 0 0 = 0) ∨ (u.cols 0 1 = 0 ∧ u.rows 0 1 = 0)

private theorem isCoordAlignedTwo_face_iff {R : Type u} [CommRing R]
    (e : SplitUnimodularFrame 2 2 R) :
    isCoordAlignedTwo (splitFrameFace 0 e) ↔ isCoordAlignedTwo (splitFrameFace 1 e) := by
  have hdir : ∀ (a b : Fin 2), a ≠ b →
      ((e.cols a 0 = 0 ∧ e.rows a 0 = 0) ∨ (e.cols a 1 = 0 ∧ e.rows a 1 = 0)) →
      ((e.cols b 0 = 0 ∧ e.rows b 0 = 0) ∨ (e.cols b 1 = 0 ∧ e.rows b 1 = 0)) := fun a b hab h ↦ by
    have haa := e.biorthogonal a a
    have hab' := e.biorthogonal a b
    have hba' := e.biorthogonal b a
    simp only [Fin.sum_univ_two, ↓reduceIte, hab, hab.symm] at haa hab' hba'
    rcases h with ⟨hc0, hr0⟩ | ⟨hc1, hr1⟩
    · rw [hc0, hr0, mul_zero, zero_add] at haa
      rw [hr0, zero_mul, zero_add] at hab'
      rw [hc0, mul_zero, zero_add] at hba'
      refine Or.inr ⟨?_, ?_⟩
      · have := congrArg (fun x ↦ e.cols a 1 * x) hab'
        rw [mul_zero, ← mul_assoc, mul_comm (e.cols a 1), haa, one_mul] at this
        exact this
      · have := congrArg (fun x ↦ x * e.rows a 1) hba'
        rw [zero_mul, mul_assoc, mul_comm (e.cols a 1), haa, mul_one] at this
        exact this
    · rw [hc1, hr1, mul_zero, add_zero] at haa
      rw [hr1, zero_mul, add_zero] at hab'
      rw [hc1, mul_zero, add_zero] at hba'
      refine Or.inl ⟨?_, ?_⟩
      · have := congrArg (fun x ↦ e.cols a 0 * x) hab'
        rw [mul_zero, ← mul_assoc, mul_comm (e.cols a 0), haa, one_mul] at this
        exact this
      · have := congrArg (fun x ↦ x * e.rows a 0) hba'
        rw [zero_mul, mul_assoc, mul_comm (e.cols a 0), haa, mul_one] at this
        exact this
  refine ⟨fun h ↦ hdir 1 0 (by omega) ?_, fun h ↦ hdir 0 1 (by omega) ?_⟩
  · simpa [isCoordAlignedTwo, splitFrameFace] using h
  · simpa [isCoordAlignedTwo, splitFrameFace] using h

/-- **Rank-`2` Split-Frame Disconnectedness Sharpness**: over every nontrivial commutative ring `R`,
the rank-`2` split-frame complex is not `0`-acyclic (`ker(ε) ≠ range(∂_1)`), witnessing that the
stability threshold `N ≥ 3` for `H̃_0(S_•(R^N)) = 0` is sharp (`\label{prop:hs-sfc-sharpness}`). -/
theorem splitFrame_rank_two_not_acyclic (R : Type u) [CommRing R] [Nontrivial R] :
    LinearMap.ker (splitFrameAugment 2 R) ≠ LinearMap.range (splitFrameBoundary 1 2 R) := by
  classical
  let u₀ : SplitUnimodularFrame 1 2 R := stdSplitFrame 1 2 R (by omega)
  let u₁ : SplitUnimodularFrame 1 2 R :=
    { cols := fun _ ↦ ![1, 0]
      rows := fun _ ↦ ![1, 1]
      biorthogonal := fun a b ↦ by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
        simp [Fin.sum_univ_two] }
  let z : SplitUnimodularFrame 1 2 R →₀ ℤ := Finsupp.single u₀ 1 - Finsupp.single u₁ 1
  have hz_ker : z ∈ LinearMap.ker (splitFrameAugment 2 R) := by
    rw [LinearMap.mem_ker, map_sub, splitFrameAugment_single, splitFrameAugment_single, sub_self]
  let χ : (SplitUnimodularFrame 1 2 R →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.lsum ℤ fun u ↦ if isCoordAlignedTwo u then LinearMap.id else 0
  have hχ_bdry : χ.comp (splitFrameBoundary 1 2 R) = 0 := by
    refine Finsupp.lhom_ext fun e c ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, splitFrameBoundary_single, Fin.sum_univ_two,
      map_add, LinearMap.map_smul, LinearMap.map_smul]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, χ,
      Finsupp.lsum_single]
    have hiff := isCoordAlignedTwo_face_iff e
    by_cases h0 : isCoordAlignedTwo (splitFrameFace 0 e)
    · have h1 : isCoordAlignedTwo (splitFrameFace 1 e) := hiff.mp h0
      simp [h0, h1]
    · have h1 : ¬ isCoordAlignedTwo (splitFrameFace 1 e) := mt hiff.mpr h0
      simp [h0, h1]
  have h0_aligned : isCoordAlignedTwo u₀ := by
    refine Or.inr ⟨?_, ?_⟩
    · change (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) 1 = 0
      simp
    · change (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) 1 = 0
      simp
  have h1_not : ¬ isCoordAlignedTwo u₁ := by
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact one_ne_zero h
    · exact one_ne_zero h
  intro hEq
  rw [hEq] at hz_ker
  obtain ⟨y, hy⟩ := hz_ker
  have hχz0 : χ z = 0 := by
    rw [← hy, ← LinearMap.comp_apply, hχ_bdry, LinearMap.zero_apply]
  have hχz1 : χ z = 1 := by
    dsimp only [z]
    rw [map_sub]
    simp [χ, h0_aligned, h1_not]
  exact one_ne_zero (hχz1.symm.trans hχz0)

/-- Concrete ground and sharpness verification over `ℤ` and `ℚ` exercising `SplitFrameSimplex`,
`splitFrameBoundary_comp_boundary`, `tailStabilizerSubgroup_eq_range_glStabilizeLe`,
`splitFrameAct_facePermMatrix`, `splitFrameRepIsoIndGL`, and `splitFrame_rank_two_not_acyclic`
(`\label{prop:hs-sfc-sharpness}`). -/
theorem splitFrameComplex_ground_int_and_rat :
    LinearMap.ker (splitFrameAugment 2 ℤ) ≠ LinearMap.range (splitFrameBoundary 1 2 ℤ) ∧
      LinearMap.ker (splitFrameAugment 2 ℚ) ≠ LinearMap.range (splitFrameBoundary 1 2 ℚ) ∧
      splitFrameAugment 3 ℤ (Finsupp.single (tailStdSplitFrame 1 3 ℤ (by omega)) 1) = 1 ∧
      (splitFrameBoundary 0 3 ℤ
        (splitFrameBoundary 1 3 ℤ
          (Finsupp.single (tailStdSplitFrame 2 3 ℤ (by omega)) 1)) = 0) ∧
      IsEmpty (SplitFrameSimplex ℤ 1 1) := by
  refine ⟨splitFrame_rank_two_not_acyclic ℤ, splitFrame_rank_two_not_acyclic ℚ,
    splitFrameAugment_single _ 1, ?_, ⟨fun u ↦ ?_⟩⟩
  · rw [← LinearMap.comp_apply, splitFrameBoundary_comp_boundary]
    rfl
  · have h00 := u.biorthogonal 0 0
    have h01 := u.biorthogonal 0 1
    have h10 := u.biorthogonal 1 0
    have h11 := u.biorthogonal 1 1
    simp only [Fin.sum_univ_one, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_ne_self] at h00 h01
    simp only [Fin.sum_univ_one, ↓reduceIte, Fin.one_eq_zero_iff] at h10 h11
    have hmul : (u.rows 0 0 * u.cols 1 0) * (u.rows 1 0 * u.cols 0 0) =
        (u.rows 0 0 * u.cols 0 0) * (u.rows 1 0 * u.cols 1 0) := by ring
    rw [h01, h10, h00, h11] at hmul
    exact zero_ne_one hmul

end PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
