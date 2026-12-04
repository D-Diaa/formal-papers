/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.RootVectors
public import Mathlib.Algebra.Lie.SerreConstruction
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.Algebra.Lie.Presentation.Serre.Automorphism
public import TauCeti.Algebra.Lie.Subalgebra.LieSpan

import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import TauCeti.Algebra.Lie.Presentation.Serre.Basis
import TauCeti.Algebra.Lie.Presentation.Serre.RootWeight
import TauCeti.Algebra.Lie.Presentation.Serre.Word

/-!
# Positive Roots, Root-Vector Words, and Rank-One Vertex Subalgebras for Yangians

This file connects Drinfeld's presentation `Yangian A d` to the Serre-presented Lie algebra
`Matrix.ToLieAlgebra ℂ A` of a finite-type Cartan matrix `A`, defines positive roots `PosRoot A`,
admissible simple-root bracket decompositions `IsRootWord`, and the rank-one vertex subalgebras
`subalgebraYi A d i`.

Under standard Lean axioms it proves nonvanishing of all simple Serre generators (`serreE_ne_zero`),
existence of
raising and lowering simple-root bracket decompositions for every positive root
(`PosRoot.exists_isRootWord`), and finiteness of `PosRoot A` (`finite_posRoot`), without assuming
indecomposability of `A`.

## Main declarations

* `Yangian.listWeight`, `Yangian.rootEigenvalue`, `Yangian.lieRootSpace`, `Yangian.IsPosRoot`,
  `Yangian.PosRoot`, `Yangian.PosRoot.simple`: positive roots in `ι →₀ ℕ` via simultaneous Cartan
  eigenspaces of `Matrix.ToLieAlgebra ℂ A`.
* `Yangian.lieRootBracketPos`, `Yangian.lieRootBracketNeg`, `Yangian.IsRootWord`,
  `Yangian.serreE_ne_zero`, `Yangian.isRootWord_singleton`, `Yangian.PosRoot.exists_isRootWord`,
  `Yangian.IsRootWord.lieRootBracketNeg_ne_zero`, `Yangian.finite_posRoot`: iterated Lie root-vector
  words and standard Lean axioms root structure for finite-type Cartan matrices.
* `Yangian.subalgebraYi`, `Yangian.range_embedSl2_eq_subalgebraYi`: rank-one vertex subalgebra
  $Y_i \subseteq Y(\mathfrak{g})$.
-/

public section

namespace Yangian

open Matrix

/-! ### Positive Roots and Root-Vector Words in `Matrix.ToLieAlgebra ℂ A` -/

section RootDefinitions

variable {ι : Type*}

/-- Root-lattice multiplicity `∑_{a ∈ w} α_a` of a word `w : List ι` in `ι →₀ ℕ`. -/
noncomputable def listWeight [DecidableEq ι] : List ι → (ι →₀ ℕ)
  | [] => 0
  | i :: rest => Finsupp.single i 1 + listWeight rest

theorem listWeight_def [DecidableEq ι] (w : List ι) :
    listWeight w = w.foldr (fun i acc ↦ Finsupp.single i 1 + acc) 0 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [listWeight, ih]

@[simp] theorem listWeight_nil [DecidableEq ι] : listWeight ([] : List ι) = 0 := by rfl

@[simp] theorem listWeight_cons [DecidableEq ι] (i : ι) (rest : List ι) :
    listWeight (i :: rest) = Finsupp.single i 1 + listWeight rest := by rfl

theorem listWeight_singleton [DecidableEq ι] (i : ι) :
    listWeight [i] = Finsupp.single i 1 := by simp

theorem listWeight_append [DecidableEq ι] (u v : List ι) :
    listWeight (u ++ v) = listWeight u + listWeight v := by
  induction u with
  | nil => simp
  | cons i rest ih => rw [List.cons_append, listWeight_cons, listWeight_cons, ih, add_assoc]

@[simp] theorem listWeight_eq_zero_iff [DecidableEq ι] {w : List ι} :
    listWeight w = 0 ↔ w = [] := by
  cases w with
  | nil => simp
  | cons i rest =>
    simp only [listWeight_cons, reduceCtorEq, iff_false]
    intro h
    have hi := DFunLike.congr_fun h i
    simp at hi

/-- Integral Cartan pairing `⟨α, α_k^∨⟩ = ∑_j α_j A_{k j}` of `α : ι →₀ ℕ` against vertex `k`. -/
def rootEigenvalue (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) (k : ι) : ℤ :=
  α.sum fun j n ↦ (n : ℤ) * A k j

theorem rootEigenvalue_def (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) (k : ι) :
    rootEigenvalue A α k = α.sum fun j n ↦ (n : ℤ) * A k j := by rfl

@[simp] theorem rootEigenvalue_zero (A : Matrix ι ι ℤ) (k : ι) :
    rootEigenvalue A 0 k = 0 := by simp [rootEigenvalue]

theorem rootEigenvalue_add (A : Matrix ι ι ℤ) (α β : ι →₀ ℕ) (k : ι) :
    rootEigenvalue A (α + β) k = rootEigenvalue A α k + rootEigenvalue A β k := by
  rw [rootEigenvalue_def, rootEigenvalue_def, rootEigenvalue_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

@[simp] theorem rootEigenvalue_single (A : Matrix ι ι ℤ) (j : ι) (n : ℕ) (k : ι) :
    rootEigenvalue A (Finsupp.single j n) k = (n : ℤ) * A k j := by
  simp [rootEigenvalue]

theorem rootEigenvalue_listWeight [DecidableEq ι] (A : Matrix ι ι ℤ) (w : List ι) :
    rootEigenvalue A (listWeight w) = (w.map A.col).sum := by
  induction w with
  | nil => ext k; simp
  | cons i rest ih =>
    ext k
    rw [listWeight_cons, rootEigenvalue_add, rootEigenvalue_single, Nat.cast_one, one_mul,
      List.map_cons, List.sum_cons, Pi.add_apply, ih, Matrix.col_apply]

private theorem rootEigenvalue_eq_linearCombination (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) :
    rootEigenvalue A α =
      Finsupp.linearCombination ℤ A.col (α.mapRange Int.ofNat rfl) := by
  ext k
  rw [rootEigenvalue_def, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  change (α.sum fun j n ↦ (n : ℤ) * A k j) =
    (Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) k) (α.sum fun a b ↦ Int.ofNat b • A.col a)
  rw [map_finsuppSum]
  rfl

/-- Simultaneous Cartan root space `𝔤_α` in `Matrix.ToLieAlgebra ℂ A` associated to `α : ι →₀ ℕ`. -/
noncomputable def lieRootSpace [DecidableEq ι] (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) :
    Submodule ℂ (Matrix.ToLieAlgebra ℂ A) :=
  ⨅ k : ι, (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ A) (TauCeti.serreH ℂ A k)).eigenspace
    ((rootEigenvalue A α k : ℤ) : ℂ)

theorem lieRootSpace_def [DecidableEq ι] (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) :
    lieRootSpace A α =
      ⨅ k : ι, (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ A) (TauCeti.serreH ℂ A k)).eigenspace
        ((rootEigenvalue A α k : ℤ) : ℂ) := by rfl

theorem mem_lieRootSpace_iff [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ}
    {x : Matrix.ToLieAlgebra ℂ A} :
    x ∈ lieRootSpace A α ↔
      ∀ k : ι, ⁅TauCeti.serreH ℂ A k, x⁆ = ((rootEigenvalue A α k : ℤ) : ℂ) • x := by
  simp [lieRootSpace]

/-- Predicate that `α : ι →₀ ℕ` is a positive root of `Matrix.ToLieAlgebra ℂ A`: `α ≠ 0` and the
simultaneous Cartan eigenspace `lieRootSpace A α` is nontrivial. -/
def IsPosRoot [DecidableEq ι] (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) : Prop :=
  α ≠ 0 ∧ lieRootSpace A α ≠ ⊥

theorem isPosRoot_iff [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ} :
    IsPosRoot A α ↔ α ≠ 0 ∧ lieRootSpace A α ≠ ⊥ := by rfl

/-- The type `R⁺` of positive roots of `Matrix.ToLieAlgebra ℂ A`. -/
abbrev PosRoot [DecidableEq ι] (A : Matrix ι ι ℤ) : Type _ := {α : ι →₀ ℕ // IsPosRoot A α}

/-- Iterated raising Lie bracket `[E_{i₁}, [E_{i₂}, …, [E_{i_{p-1}}, E_{i_p}] … ]]` in
`Matrix.ToLieAlgebra ℂ A`, sending `[]` to `0`. -/
noncomputable def lieRootBracketPos [DecidableEq ι] (A : Matrix ι ι ℤ) :
    List ι → Matrix.ToLieAlgebra ℂ A
  | [] => 0
  | [i] => TauCeti.serreE ℂ A i
  | i :: j :: rest => ⁅TauCeti.serreE ℂ A i, lieRootBracketPos A (j :: rest)⁆

/-- Iterated lowering Lie bracket `[F_{i₁}, [F_{i₂}, …, [F_{i_{p-1}}, F_{i_p}] … ]]` in
`Matrix.ToLieAlgebra ℂ A`, sending `[]` to `0`. -/
noncomputable def lieRootBracketNeg [DecidableEq ι] (A : Matrix ι ι ℤ) :
    List ι → Matrix.ToLieAlgebra ℂ A
  | [] => 0
  | [i] => TauCeti.serreF ℂ A i
  | i :: j :: rest => ⁅TauCeti.serreF ℂ A i, lieRootBracketNeg A (j :: rest)⁆

@[simp] theorem lieRootBracketPos_nil [DecidableEq ι] (A : Matrix ι ι ℤ) :
    lieRootBracketPos A [] = 0 := by rfl

@[simp] theorem lieRootBracketPos_singleton [DecidableEq ι] (A : Matrix ι ι ℤ) (i : ι) :
    lieRootBracketPos A [i] = TauCeti.serreE ℂ A i := by rfl

@[simp] theorem lieRootBracketPos_cons_cons [DecidableEq ι] (A : Matrix ι ι ℤ)
    (i j : ι) (rest : List ι) :
    lieRootBracketPos A (i :: j :: rest) =
      ⁅TauCeti.serreE ℂ A i, lieRootBracketPos A (j :: rest)⁆ := by rfl

@[simp] theorem lieRootBracketNeg_nil [DecidableEq ι] (A : Matrix ι ι ℤ) :
    lieRootBracketNeg A [] = 0 := by rfl

@[simp] theorem lieRootBracketNeg_singleton [DecidableEq ι] (A : Matrix ι ι ℤ) (i : ι) :
    lieRootBracketNeg A [i] = TauCeti.serreF ℂ A i := by rfl

@[simp] theorem lieRootBracketNeg_cons_cons [DecidableEq ι] (A : Matrix ι ι ℤ)
    (i j : ι) (rest : List ι) :
    lieRootBracketNeg A (i :: j :: rest) =
      ⁅TauCeti.serreF ℂ A i, lieRootBracketNeg A (j :: rest)⁆ := by rfl

/-- Compatibility between `TauCeti.rightNormedBracket` and `lieRootBracketPos`. -/
theorem rightNormedBracket_serreE_eq [DecidableEq ι] (A : Matrix ι ι ℤ) (i : ι) (w : List ι) :
    TauCeti.rightNormedBracket (TauCeti.serreE ℂ A) i w = lieRootBracketPos A (w ++ [i]) := by
  induction w with
  | nil => simp
  | cons j rest ih =>
    rw [TauCeti.rightNormedBracket_cons, ih]
    cases rest with
    | nil => simp
    | cons k tail => simp

/-- The Chevalley involution of `Matrix.ToLieAlgebra ℂ A` maps `lieRootBracketPos A w` to
`(-1) ^ w.length • lieRootBracketNeg A w`. -/
theorem serreChevalleyInvolution_lieRootBracketPos [DecidableEq ι] (A : Matrix ι ι ℤ)
    (w : List ι) :
    TauCeti.serreChevalleyInvolution ℂ A (lieRootBracketPos A w) =
      (-1 : ℤ) ^ w.length • lieRootBracketNeg A w := by
  match w with
  | [] => simp
  | [i] => simp
  | i :: j :: rest =>
    rw [lieRootBracketPos_cons_cons, LieEquiv.map_lie, TauCeti.serreChevalleyInvolution_serreE,
      serreChevalleyInvolution_lieRootBracketPos A (j :: rest), neg_lie, lie_zsmul, ← neg_zsmul]
    simp only [List.length_cons, pow_succ', neg_one_mul, neg_neg, lieRootBracketNeg_cons_cons]

/-- Nonvanishing of `lieRootBracketPos A w` is equivalent to nonvanishing of
`lieRootBracketNeg A w`. -/
theorem lieRootBracketPos_ne_zero_iff_lieRootBracketNeg_ne_zero [DecidableEq ι]
    {A : Matrix ι ι ℤ} {w : List ι} :
    lieRootBracketPos A w ≠ 0 ↔ lieRootBracketNeg A w ≠ 0 := by
  refine ⟨fun h hneg ↦ h ?_, fun h hpos ↦ h ?_⟩
  · apply (TauCeti.serreChevalleyInvolution ℂ A).injective
    change TauCeti.serreChevalleyInvolution ℂ A (lieRootBracketPos A w) =
      TauCeti.serreChevalleyInvolution ℂ A 0
    rw [serreChevalleyInvolution_lieRootBracketPos, hneg, smul_zero, map_zero]
  · have himg := serreChevalleyInvolution_lieRootBracketPos A w
    rw [hpos, map_zero] at himg
    have hsmul : (-1 : ℤ) ^ w.length • ((-1 : ℤ) ^ w.length • lieRootBracketNeg A w) = 0 := by
      rw [← himg, smul_zero]
    rwa [smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul] at hsmul

/-- Every raising bracket word `lieRootBracketPos A w` lies in `lieRootSpace A (listWeight w)`. -/
theorem lieRootBracketPos_mem_lieRootSpace [DecidableEq ι] (A : Matrix ι ι ℤ) (w : List ι) :
    lieRootBracketPos A w ∈ lieRootSpace A (listWeight w) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, i, rfl⟩
  · simp
  · rw [List.concat_eq_append, ← rightNormedBracket_serreE_eq, lieRootSpace_def]
    have hsum : ((i :: u).map A.col).sum = rootEigenvalue A (listWeight (u ++ [i])) := by
      rw [rootEigenvalue_listWeight, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, add_comm]
    simpa [← hsum] using
      (TauCeti.isSerreSystem_serre ℂ A).rightNormedBracket_mem_iInf_eigenspace_ad i u

/-- Predicate that `w : List ι` is an admissible simple-root bracket word for `α`: its letter
multiplicity is `α` and `lieRootBracketPos A w ≠ 0` in `Matrix.ToLieAlgebra ℂ A`. -/
def IsRootWord [DecidableEq ι] (A : Matrix ι ι ℤ) (α : ι →₀ ℕ) (w : List ι) : Prop :=
  listWeight w = α ∧ lieRootBracketPos A w ≠ 0

theorem isRootWord_iff [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ} {w : List ι} :
    IsRootWord A α w ↔ listWeight w = α ∧ lieRootBracketPos A w ≠ 0 := by rfl

theorem IsRootWord.ne_nil [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ} {w : List ι}
    (hw : IsRootWord A α w) : w ≠ [] := by
  rintro rfl; exact hw.2 (lieRootBracketPos_nil A)

theorem IsRootWord.lieRootBracketNeg_ne_zero [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ}
    {w : List ι} (hw : IsRootWord A α w) : lieRootBracketNeg A w ≠ 0 :=
  lieRootBracketPos_ne_zero_iff_lieRootBracketNeg_ne_zero.mp hw.2

theorem IsRootWord.isPosRoot [DecidableEq ι] {A : Matrix ι ι ℤ} {α : ι →₀ ℕ} {w : List ι}
    (hw : IsRootWord A α w) : IsPosRoot A α := by
  refine ⟨?_, fun hbot ↦ hw.2 ?_⟩
  · rw [← hw.1, ne_eq, listWeight_eq_zero_iff]; exact hw.ne_nil
  · have hmem := lieRootBracketPos_mem_lieRootSpace A w
    rw [hw.1, hbot, Submodule.mem_bot] at hmem
    exact hmem

end RootDefinitions

/-! ### Root Structure for Finite-Type Cartan Matrices (under standard Lean axioms)-/

section FiniteCartanRoots

private theorem sum_dite_subtype {κ : Type*} [Fintype κ] {p : κ → Prop} [DecidablePred p]
    (g : {k : κ // p k} → ℤ) :
    (∑ k : κ, if hk : p k then g ⟨k, hk⟩ else 0) = ∑ w : {k : κ // p k}, g w := by
  have hsub : (∑ k : κ, if hk : p k then g ⟨k, hk⟩ else 0) =
      ∑ k ∈ Finset.univ.filter p, if hk : p k then g ⟨k, hk⟩ else 0 :=
    (Finset.sum_subset (Finset.filter_subset p Finset.univ) fun k _ hnot ↦ by
      have hk : ¬ p k := fun hp ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      simp [hk]).symm
  rw [hsub, Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ Finset.mem_filter_univ _)]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

private theorem isFiniteCartan_connSubmatrix (hA : A.IsFiniteCartan) (i : ι) [DecidablePred
    (Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i)] :
    let C := {j : ι // Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i j}
    (A.submatrix (Subtype.val : C → ι) Subtype.val).IsFiniteCartan := by
  intro C
  obtain ⟨d₀, hd₀, hpos⟩ := hA.exists_posDef
  refine
    { diag := fun u ↦ hA.diag u.1
      offDiag_nonpos := fun u v huv ↦ hA.offDiag_nonpos u.1 v.1 (Subtype.coe_ne_coe.mpr huv)
      zero_comm := fun u v ↦ hA.zero_comm u.1 v.1
      exists_posDef := ⟨fun u ↦ d₀ u.1, fun u ↦ hd₀ u.1, ?_⟩ }
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext u w
    have hh := hpos.isHermitian.apply u.1 w.1
    simpa [Matrix.diagonal_mul] using hh
  · let p : ι → Prop := Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i
    let vExt : ι → ℤ := fun j ↦ if hj : p j then v ⟨j, hj⟩ else 0
    have hvExt : vExt ≠ 0 := by
      intro h0
      apply hv; ext u
      have hu := congr_fun h0 u.1
      simpa [vExt, p, u.2] using hu
    have hdot := hpos.dotProduct_mulVec_pos hvExt
    have heq : star vExt ⬝ᵥ (Matrix.diagonal d₀ * A) *ᵥ vExt =
        star v ⬝ᵥ (Matrix.diagonal (fun u : C ↦ d₀ u.1) *
          A.submatrix Subtype.val Subtype.val) *ᵥ v := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.diagonal_mul, Matrix.submatrix_apply]
      have hinner : ∀ j : ι, (∑ k : ι, d₀ j * A j k * vExt k) =
          ∑ w : C, d₀ j * A j w.1 * v w := fun j ↦ by
        have hterm : ∀ k : ι, d₀ j * A j k * vExt k =
            if hk : p k then d₀ j * A j k * v ⟨k, hk⟩ else 0 := fun k ↦ by
          dsimp only [vExt]
          split_ifs <;> simp
        calc (∑ k : ι, d₀ j * A j k * vExt k)
            = ∑ k : ι, if hk : p k then d₀ j * A j k * v ⟨k, hk⟩ else 0 :=
                Finset.sum_congr rfl fun k _ ↦ hterm k
          _ = ∑ w : C, d₀ j * A j w.1 * v w :=
                sum_dite_subtype (fun w : C ↦ d₀ j * A j w.1 * v w)
      have houter : ∀ j : ι, vExt j * (∑ k : ι, d₀ j * A j k * vExt k) =
          if hj : p j then v ⟨j, hj⟩ * ∑ w : C, d₀ j * A j w.1 * v w else 0 := fun j ↦ by
        rw [hinner j]
        dsimp only [vExt]
        split_ifs <;> simp
      calc (∑ j : ι, vExt j * ∑ k : ι, d₀ j * A j k * vExt k)
          = ∑ j : ι, if hj : p j then v ⟨j, hj⟩ * ∑ w : C, d₀ j * A j w.1 * v w else 0 :=
              Finset.sum_congr rfl fun j _ ↦ houter j
        _ = ∑ u : C, v u * ∑ w : C, d₀ u.1 * A u.1 w.1 * v w :=
              sum_dite_subtype (fun u : C ↦ v u * ∑ w : C, d₀ u.1 * A u.1 w.1 * v w)
    rwa [← heq]

private theorem isIndecomposable_connSubmatrix_transpose (hA : A.IsFiniteCartan) (i : ι) :
    let C := {j : ι // Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i j}
    (A.submatrix (Subtype.val : C → ι) Subtype.val)ᵀ.IsIndecomposable := by
  intro C
  rw [Matrix.isIndecomposable_iff_reflTransGen]
  have hreach : ∀ (j : ι) (hj : Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i j),
      Relation.ReflTransGen
        (fun x y : C ↦ (A.submatrix Subtype.val Subtype.val)ᵀ x y ≠ 0)
        ⟨i, .refl⟩ ⟨j, hj⟩ := by
    intro j hj
    induction hj with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
      exact mt (hA.zero_comm c b).mp hbc
  have hsymm : ∀ {x y : C},
      Relation.ReflTransGen
        (fun a b : C ↦ (A.submatrix Subtype.val Subtype.val)ᵀ a b ≠ 0) x y →
      Relation.ReflTransGen
        (fun a b : C ↦ (A.submatrix Subtype.val Subtype.val)ᵀ a b ≠ 0) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply] at hbc ⊢
      exact mt (hA.zero_comm _ _).mp hbc
  intro u v
  exact (hsymm (hreach u.1 u.2)).trans (hreach v.1 v.2)

private theorem isSerreSystem_congr_matrix {κ L₀ : Type*} [LieRing L₀] [LieAlgebra ℂ L₀]
    {M₁ M₂ : Matrix κ κ ℤ} (hM : M₁ = M₂) {h e f : κ → L₀}
    (hs : TauCeti.IsSerreSystem ℂ M₁ h e f) : TauCeti.IsSerreSystem ℂ M₂ h e f :=
  hM ▸ hs

/-- Every simple raising generator `TauCeti.serreE ℂ A i` is nonzero for any finite-type Cartan
matrix `A` (without assuming `A` is indecomposable). -/
theorem serreE_ne_zero (hA : A.IsFiniteCartan) (i : ι) : TauCeti.serreE ℂ A i ≠ 0 := by
  classical
  let conn := Relation.ReflTransGen (fun x y ↦ A x y ≠ 0) i
  let C := {j : ι // conn j}
  have _ : Nonempty C := ⟨⟨i, .refl⟩⟩
  let AC : Matrix C C ℤ := A.submatrix Subtype.val Subtype.val
  have hAC : AC.IsFiniteCartan := isFiniteCartan_connSubmatrix hA i
  have hIndec : ACᵀ.IsIndecomposable := isIndecomposable_connSubmatrix_transpose hA i
  let P := hAC.transpose.toRootPairing ℂ
  have _ : P.IsIrreducible := hAC.transpose.isIrreducible_toRootPairing ℂ hIndec
  let _ : Fintype (hAC.transpose.toRealisation (hAC.transpose.isUnit_map ℂ).invertible).idx :=
    Fintype.ofFinite _
  let b := hAC.transpose.rootPairingBase ℂ
  let eC : C ≃ b.support := hAC.transpose.rootPairingBaseEquiv ℂ
  let L := RootPairing.GeckConstruction.lieAlgebra b
  let gb := RootPairing.GeckConstruction.basis b
  have hSerreB : TauCeti.IsSerreSystem ℂ b.cartanMatrixᵀ gb.h gb.e gb.f :=
    TauCeti.isSerreSystem_lieBasis gb
  have hMatEq : b.cartanMatrixᵀ.submatrix eC eC = AC := by
    have h1 := hAC.transpose.rootPairingBase_cartanMatrix_eq ℂ
    calc b.cartanMatrixᵀ.submatrix eC eC
        = (b.cartanMatrix.submatrix eC eC)ᵀ := by ext u v; rfl
      _ = ACᵀᵀ := congr_arg Matrix.transpose h1
      _ = AC := Matrix.transpose_transpose AC
  have hSerreC : TauCeti.IsSerreSystem ℂ AC (gb.h ∘ eC) (gb.e ∘ eC) (gb.f ∘ eC) :=
    isSerreSystem_congr_matrix hMatEq (hSerreB.submatrix eC.injective)
  let Hext : ι → L := fun j ↦ if hj : conn j then gb.h (eC ⟨j, hj⟩) else 0
  let Eext : ι → L := fun j ↦ if hj : conn j then gb.e (eC ⟨j, hj⟩) else 0
  let Fext : ι → L := fun j ↦ if hj : conn j then gb.f (eC ⟨j, hj⟩) else 0
  have hCross : ∀ {u v : ι}, conn u → ¬ conn v → A u v = 0 := fun {u v} hu hv ↦ by
    by_contra huv; exact hv (hu.tail huv)
  have hSerreExt : TauCeti.IsSerreSystem ℂ A Hext Eext Fext :=
    { lie_H_H := fun u v ↦ by
        dsimp only [Hext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.lie_H_H ⟨u, hu⟩ ⟨v, hv⟩
        all_goals simp [hu, hv]
      lie_E_F_self := fun u ↦ by
        dsimp only [Eext, Fext, Hext]
        by_cases hu : conn u
        · simp only [hu, ↓reduceDIte]
          exact hSerreC.lie_E_F_self ⟨u, hu⟩
        · simp [hu]
      lie_E_F_of_ne := fun u v huv ↦ by
        dsimp only [Eext, Fext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.lie_E_F_of_ne ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.coe_ne_coe.mp huv)
        all_goals simp [hu, hv]
      lie_H_E := fun u v ↦ by
        dsimp only [Hext, Eext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.lie_H_E ⟨u, hu⟩ ⟨v, hv⟩
        · simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte, zero_lie, (hA.zero_comm v u).mp (hCross hv hu),
            zero_smul]
        · simp [hu, hv]
      lie_H_F := fun u v ↦ by
        dsimp only [Hext, Fext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.lie_H_F ⟨u, hu⟩ ⟨v, hv⟩
        · simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte, zero_lie, (hA.zero_comm v u).mp (hCross hv hu),
            zero_smul, neg_zero]
        · simp [hu, hv]
      ad_pow_lie_E_E := fun u v ↦ by
        dsimp only [Eext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.ad_pow_lie_E_E ⟨u, hu⟩ ⟨v, hv⟩
        all_goals simp [hu, hv]
      ad_pow_lie_F_F := fun u v ↦ by
        dsimp only [Fext]
        by_cases hu : conn u <;> by_cases hv : conn v
        · simp only [hu, hv, ↓reduceDIte]
          exact hSerreC.ad_pow_lie_F_F ⟨u, hu⟩ ⟨v, hv⟩
        all_goals simp [hu, hv] }
  intro h0
  have himg := congr_arg (TauCeti.serreLift hSerreExt) h0
  rw [TauCeti.serreLift_serreE, map_zero] at himg
  have hi : conn i := .refl
  simp only [Eext, hi, ↓reduceDIte] at himg
  exact (gb.sl2 (eC ⟨i, hi⟩)).e_ne_zero himg

/-- Every singleton `[i]` is an admissible root word for the simple root `Finsupp.single i 1`. -/
theorem isRootWord_singleton (hA : A.IsFiniteCartan) (i : ι) :
    IsRootWord A (Finsupp.single i 1) [i] :=
  ⟨listWeight_singleton i, by simpa using serreE_ne_zero hA i⟩

/-- Every simple root `Finsupp.single i 1` is a positive root for a finite-type Cartan matrix. -/
theorem isPosRoot_single (hA : A.IsFiniteCartan) (i : ι) :
    IsPosRoot A (Finsupp.single i 1) :=
  (isRootWord_singleton hA i).isPosRoot

/-- The simple positive root `α_i ∈ R⁺` attached to vertex `i : ι`. -/
noncomputable def PosRoot.simple (hA : A.IsFiniteCartan) (i : ι) : PosRoot A :=
  ⟨Finsupp.single i 1, isPosRoot_single hA i⟩

@[simp] theorem PosRoot.coe_simple (hA : A.IsFiniteCartan) (i : ι) :
    (PosRoot.simple hA i : ι →₀ ℕ) = Finsupp.single i 1 := by rfl

theorem PosRoot.simple_injective (hA : A.IsFiniteCartan) :
    Function.Injective (PosRoot.simple hA) := fun i j hij ↦ by
  have h := congr_arg (fun α : PosRoot A ↦ (α : ι →₀ ℕ) i) hij
  by_contra hne
  simp [PosRoot.coe_simple, Finsupp.single_eq_of_ne hne] at h

private theorem linearIndependent_col_of_isFiniteCartan (hA : A.IsFiniteCartan) :
    LinearIndependent ℤ A.col := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let M : Matrix ι ι ℂ := A.map (Int.cast : ℤ → ℂ)
  let _ : Invertible M := (hA.isUnit_map ℂ).invertible
  have hmul : M *ᵥ (fun j ↦ (g j : ℂ)) = 0 := by
    ext k
    have hk := congr_fun hg k
    simp only [Finset.sum_apply, Pi.zero_apply, zsmul_eq_mul] at hk
    have hkc : ((∑ i : ι, g i * A k i : ℤ) : ℂ) = 0 := by
      have hk' : (∑ i : ι, g i * A k i) = 0 := hk
      rw [hk', Int.cast_zero]
    simpa [M, mulVec, dotProduct, mul_comm] using hkc
  have hg0 : (fun j ↦ (g j : ℂ)) = 0 := by
    calc (fun j ↦ (g j : ℂ)) = (⅟M * M) *ᵥ (fun j ↦ (g j : ℂ)) := by simp
      _ = ⅟M *ᵥ (M *ᵥ (fun j ↦ (g j : ℂ))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro j
  have hgj : (g j : ℂ) = ((0 : ℤ) : ℂ) := by simpa using congr_fun hg0 j
  exact Int.cast_injective hgj

private theorem rootEigenvalue_injective (hA : A.IsFiniteCartan) :
    Function.Injective (rootEigenvalue A) := fun α β h ↦ by
  rw [rootEigenvalue_eq_linearCombination, rootEigenvalue_eq_linearCombination] at h
  have hinj := (linearIndependent_col_of_isFiniteCartan hA).finsuppLinearCombination_injective h
  ext j
  have hj := DFunLike.congr_fun hinj j
  simpa using hj

/-- Every positive root `α : PosRoot A` of a finite-type Cartan matrix admits an admissible
simple-root bracket word `w : List ι` with `IsRootWord A α.1 w` (so both `lieRootBracketPos A w ≠ 0`
and `lieRootBracketNeg A w ≠ 0`). -/
theorem PosRoot.exists_isRootWord (hA : A.IsFiniteCartan) (α : PosRoot A) :
    ∃ w : List ι, IsRootWord A α.1 w := by
  have hcol := linearIndependent_col_of_isFiniteCartan hA
  have h0 : rootEigenvalue A α.1 ≠ 0 := fun hzero ↦
    α.2.1 (rootEigenvalue_injective hA (hzero.trans (funext (rootEigenvalue_zero A)).symm))
  have hneg : rootEigenvalue A α.1 ∉ AddSubsemigroup.closure (Set.range (-A.col)) := by
    intro hmem
    have hex : ∀ x ∈ AddSubsemigroup.closure (Set.range (-A.col)),
        ∃ n : ι →₀ ℤ, (∀ j, 0 ≤ n j) ∧ Finsupp.linearCombination ℤ (-A.col) n = x := by
      intro x hx
      refine AddSubsemigroup.closure_induction
        (p := fun x _ ↦
          ∃ n : ι →₀ ℤ, (∀ j, 0 ≤ n j) ∧ Finsupp.linearCombination ℤ (-A.col) n = x)
        ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩
        refine ⟨Finsupp.single j 1, fun k ↦ ?_, by simp⟩
        by_cases hk : j = k
        · subst hk; simp
        · simp [Finsupp.single_eq_of_ne (Ne.symm hk)]
      · rintro _ _ _ _ ⟨na, hna, rfl⟩ ⟨nb, hnb, rfl⟩
        exact ⟨na + nb, fun k ↦ add_nonneg (hna k) (hnb k), by rw [map_add]⟩
    obtain ⟨n, hn, hx⟩ := hex _ hmem
    have hneg_lc : Finsupp.linearCombination ℤ (-A.col) n =
        -Finsupp.linearCombination ℤ A.col n := by
      simp [Finsupp.linearCombination_apply]
    have hsum : Finsupp.linearCombination ℤ A.col ((α.1.mapRange Int.ofNat rfl) + n) = 0 := by
      rw [map_add, ← rootEigenvalue_eq_linearCombination, ← hx, hneg_lc, neg_add_cancel]
    have hzero := hcol.finsuppLinearCombination_injective (hsum.trans (map_zero _).symm)
    apply α.2.1; ext j
    have hj := DFunLike.congr_fun hzero j
    simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Int.ofNat_eq_natCast,
      Finsupp.zero_apply] at hj ⊢
    have hnj := hn j
    omega
  have hspan := TauCeti.iInf_eigenspace_ad_serreH_eq_span_rightNormedBracket A ℂ h0 hneg
  have hne := α.2.2
  rw [lieRootSpace_def, hspan] at hne
  by_contra! hall
  apply hne
  rw [Submodule.span_eq_bot]
  rintro _ ⟨⟨i, u⟩, hiu, rfl⟩
  dsimp only
  rw [rightNormedBracket_serreE_eq]
  have hw_sum : rootEigenvalue A (listWeight (u ++ [i])) = rootEigenvalue A α.1 := by
    rw [rootEigenvalue_listWeight]
    have hperm : ((u ++ [i]).map A.col).sum = ((i :: u).map A.col).sum := by
      simp [add_comm]
    exact hperm.trans hiu
  have hw_eq : listWeight (u ++ [i]) = α.1 := rootEigenvalue_injective hA hw_sum
  by_contra hnz
  exact hall (u ++ [i]) ⟨hw_eq, hnz⟩

/-- The type `PosRoot A` of positive roots of a finite-type Cartan matrix `A` is finite. -/
theorem finite_posRoot (hA : A.IsFiniteCartan) : Finite (PosRoot A) := by
  let P := hA.transpose.toRootPairing ℂ
  let b := hA.transpose.rootPairingBase ℂ
  let e : ι ≃ b.support := hA.transpose.rootPairingBaseEquiv ℂ
  have hMatEq : A.submatrix e.symm e.symm = b.cartanMatrixᵀ := by
    have h1 := hA.transpose.rootPairingBase_cartanMatrix_eq ℂ
    ext u v
    have huv := congr_fun (congr_fun h1 (e.symm v)) (e.symm u)
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply] at huv ⊢
    change b.cartanMatrix (e (e.symm v)) (e (e.symm u)) = A (e.symm u) (e.symm v) at huv
    rw [e.apply_symm_apply, e.apply_symm_apply] at huv
    exact huv.symm
  have hSerre : TauCeti.IsSerreSystem ℂ b.cartanMatrixᵀ
      (TauCeti.serreH ℂ A ∘ e.symm) (TauCeti.serreE ℂ A ∘ e.symm)
      (TauCeti.serreF ℂ A ∘ e.symm) :=
    isSerreSystem_congr_matrix hMatEq ((TauCeti.isSerreSystem_serre ℂ A).submatrix e.symm.injective)
  have hspan : LieSubalgebra.lieSpan ℂ (Matrix.ToLieAlgebra ℂ A)
      (Set.range (TauCeti.serreE ℂ A ∘ e.symm) ∪
        Set.range (TauCeti.serreF ℂ A ∘ e.symm)) = ⊤ := by
    rw [e.symm.surjective.range_comp, e.symm.surjective.range_comp]
    exact TauCeti.lieSpan_serreE_union_serreF_eq_top ℂ A
  have hmem : ∀ α : PosRoot A,
      (fun k : b.support ↦ rootEigenvalue A α.1 (e.symm k)) ∈
        Set.range (fun j ↦ fun k : b.support ↦ P.pairingIn ℤ j k) := fun α ↦ by
    by_contra hnot
    rw [Set.mem_range, not_exists] at hnot
    have h0 : (fun k : b.support ↦ rootEigenvalue A α.1 (e.symm k)) ≠ 0 := by
      intro hz
      have hz' : rootEigenvalue A α.1 = 0 := by
        ext k; simpa using congr_fun hz (e k)
      exact α.2.1 (rootEigenvalue_injective hA (hz'.trans (funext (rootEigenvalue_zero A)).symm))
    have hbot := hSerre.iInf_eigenspace_ad_eq_bot_of_ne_pairingIn hspan h0
      (fun j hj ↦ hnot j hj.symm)
    let f : ι → Submodule ℂ (Matrix.ToLieAlgebra ℂ A) := fun k ↦
      (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ A) (TauCeti.serreH ℂ A k)).eigenspace
        ((rootEigenvalue A α.1 k : ℤ) : ℂ)
    have hIso : (⨅ k : b.support, f (e.symm k)) = lieRootSpace A α.1 := by
      rw [lieRootSpace_def]
      exact le_antisymm
        (le_iInf fun k ↦ by simpa [f] using iInf_le (fun u : b.support ↦ f (e.symm u)) (e k))
        (le_iInf fun k ↦ iInf_le f (e.symm k))
    exact α.2.2 (hIso ▸ hbot)
  let S := Set.range (fun j ↦ fun k : b.support ↦ P.pairingIn ℤ j k)
  have hSfin : S.Finite := Set.finite_range _
  let _ : Finite S := hSfin.to_subtype
  refine Finite.of_injective
    (fun α : PosRoot A ↦ (⟨fun k ↦ rootEigenvalue A α.1 (e.symm k), hmem α⟩ : S)) ?_
  intro α β hαβ
  apply Subtype.ext
  apply rootEigenvalue_injective hA
  ext k
  have hk := congr_fun (Subtype.mk.inj hαβ) (e k)
  simpa using hk

end FiniteCartanRoots

/-! ### Rank-One Vertex Subalgebras `Y_i` -/

section SubalgebraYi

variable {ι : Type*}

/-- The rank-one subalgebra $Y_i \subseteq Y(\mathfrak{g})$ generated over $\mathbb{C}$ by
`hGen A d i r`, `xPos A d i r`, and `xNeg A d i r` (`r : ℕ`). -/
def subalgebraYi (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) : Subalgebra ℂ (Yangian A d) :=
  Algebra.adjoin ℂ (Set.range (hGen A d i) ∪ Set.range (xPos A d i) ∪ Set.range (xNeg A d i))

theorem subalgebraYi_def (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) :
    subalgebraYi A d i =
      Algebra.adjoin ℂ
        (Set.range (hGen A d i) ∪ Set.range (xPos A d i) ∪ Set.range (xNeg A d i)) := by rfl

theorem hGen_mem_subalgebraYi (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (r : ℕ) :
    hGen A d i r ∈ subalgebraYi A d i :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, rfl⟩))

theorem xPos_mem_subalgebraYi (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (r : ℕ) :
    xPos A d i r ∈ subalgebraYi A d i :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨r, rfl⟩))

theorem xNeg_mem_subalgebraYi (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (r : ℕ) :
    xNeg A d i r ∈ subalgebraYi A d i :=
  Algebra.subset_adjoin (Or.inr ⟨r, rfl⟩)

/-- The range of `embedSl2 A d i hAii hdi` coincides with `subalgebraYi A d i`. -/
theorem range_embedSl2_eq_subalgebraYi (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι)
    (hAii : A i i = 2) (hdi : d i ≠ 0) :
    (embedSl2 A d i hAii hdi).range = subalgebraYi A d i :=
  range_embedSl2_eq_adjoin A d i hAii hdi

end SubalgebraYi

end Yangian
