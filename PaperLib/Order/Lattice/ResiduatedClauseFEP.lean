/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.ResiduatedKnottedFEP

/-!
# Preservation of Equations and Analytic Structural Clauses in Partial-Subalgebra Frames

This module proves that the partial-subalgebra residuated frame `Frame.ofSubset A B` and its
pointed counterpart `PointedFrame.ofSubset A B h0` preserve equational properties and analytic
structural clauses, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Equational and relational preservation**: preservation of integrality
   (`Frame.ofSubset_isIntegral`), bottom `zeroPt` (`PointedFrame.ofSubset_zeroPt_le`),
   commutativity (`Frame.ofSubset_isComm`), knotted inequalities `x ^ n ≤ x ^ m`
   (`Frame.ofSubset_knotted`), and weak-commutativity identities (`Frame.ofSubset_weakComm`).
2. **Analytic structural clauses**: syntax and semantics of structural inequality clauses
   (`FrameClause`, `FrameClause.IsAnalytic`, `FrameClause.IsZeroFree`,
   `FrameClause.HoldsInPointed`, `FrameClause.HoldsInRL`, `FrameClause.HoldsPointwise`),
   pointwise validity in the disjunctive pointed hyperframe
   (`PointedFrame.ofSubset_holdsPointwise_of_analytic`), algebraic validity in both pointed and
   `0`-free Galois algebras (`PointedFrame.ofSubset_holdsClause_of_analytic` and
   `Frame.ofSubset_holdsClause_of_analytic`), and concrete positive and negative analyticity
   witnesses.

## Main definitions

* `ResiduatedLattice.FrameClause`: structural inequality clauses over a variable type `V`.
* `ResiduatedLattice.FrameClause.lhsVars`, `ResiduatedLattice.FrameClause.rhsVars`: lists of
  variable occurrences on the left- and right-hand sides of succedent atoms.
* `ResiduatedLattice.FrameClause.IsAnalytic`, `ResiduatedLattice.FrameClause.IsZeroFree`:
  analyticity (succedent linearity and antecedent-to-succedent variable inclusion) and `0`-freeness.
* `ResiduatedLattice.FrameClause.evalWord`, `ResiduatedLattice.FrameClause.evalAtomPointed`,
  `ResiduatedLattice.FrameClause.evalAtomRL`: monoid-word and atom evaluation.
* `ResiduatedLattice.FrameClause.HoldsInPointed`, `ResiduatedLattice.FrameClause.HoldsInRL`,
  `ResiduatedLattice.FrameClause.HoldsPointwise`: algebraic and pointwise hyperframe validity.

## Main results

* `ResiduatedLattice.Frame.ofSubset_isIntegral`,
  `ResiduatedLattice.PointedFrame.ofSubset_zeroPt_le`,
  `ResiduatedLattice.Frame.ofSubset_isComm`,
  `ResiduatedLattice.Frame.ofSubset_knotted`,
  `ResiduatedLattice.Frame.ofSubset_weakComm`: equational preservation in partial-subalgebra
  Galois algebras.
* `ResiduatedLattice.PointedFrame.ofSubset_holdsPointwise_of_analytic`: pointwise hyperframe
  preservation of analytic clauses.
* `ResiduatedLattice.PointedFrame.ofSubset_holdsClause_of_analytic`,
  `ResiduatedLattice.Frame.ofSubset_holdsClause_of_analytic`: algebraic preservation of analytic
  (and `0`-free analytic) clauses in pointed and unpointed partial-subalgebra Galois algebras.
* `ResiduatedLattice.not_isAnalytic_contractionClause`,
  `ResiduatedLattice.isAnalytic_mingleClause`: negative and positive analyticity witnesses.

## References

* W. J. Blok and C. J. van Alten, *The finite embeddability property for residuated lattices,
  pocrims and BCK-algebras*, Algebra Universalis **48** (2002), 253–271,
  doi:10.1007/s000120200000.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier,
  Amsterdam, 2007, doi:10.1016/s0049-237x(07)x8002-9.
* A. Ciabattoni, N. Galatos, and K. Terui, *Algebraic proof theory for substructural logics:
  Cut-elimination and completions*, Ann. Pure Appl. Logic **163** (2012), 266–290,
  doi:10.1016/j.apal.2011.09.003.
* N. Galatos and P. Jipsen, *Residuated frames with applications to decidability*,
  Trans. Amer. Math. Soc. **365** (2013), 1219–1249, doi:10.1090/s0002-9947-2012-05573-5.

## Tags

residuated lattice, residuated frame, finite embeddability property, analytic clause,
weak commutativity, knotted inequality
-/

public section

namespace ResiduatedLattice

section EquationPreservation

private theorem mem_galois_iff_rel_rightPolar {W W' : Type*} [Monoid W] {F : Frame W W'}
    {X : F.GaloisAlgebra} {w : W} :
    w ∈ X ↔ ∀ z ∈ F.rightPolar (X : Set W), F.rel w z := by
  have hcl : F.closure (X : Set W) = (X : Set W) := X.closure_eq
  change w ∈ (X : Set W) ↔ _
  conv_lhs => rw [← hcl]
  exact Frame.mem_closure_iff F

/-- Preservation of integrality in `(Frame.ofSubset A B).GaloisAlgebra`. -/
theorem Frame.ofSubset_isIntegral {A : Type*} [ResiduatedLattice A] (B : Set A)
    (hint : IsIntegral A) : IsIntegral (Frame.ofSubset A B).GaloisAlgebra := by
  intro X
  rw [Frame.GaloisAlgebra.le_iff]
  intro w _
  rw [SetLike.mem_coe, Frame.GaloisAlgebra.mem_one_iff, Frame.mem_closure_iff]
  intro z hz
  have h1 := (Frame.mem_rightPolar_iff _).mp hz 1 rfl
  rw [Frame.ofSubset_rel_iff] at h1 ⊢
  exact (mul_le_mul (mul_le_mul_left (hint (w : A)) _) le_rfl).trans h1

/-- Preservation of `∀ x, zeroPt ≤ x` (bottom `0`) in
`(PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra`. -/
theorem PointedFrame.ofSubset_zeroPt_le {A : Type*} [PaperLib.PointedResiduatedLattice A]
    (B : Set A) (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B)
    (hbot : ∀ x : A, PaperLib.PointedResiduatedLattice.zeroPt ≤ x) :
    ∀ X : (PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra,
      PaperLib.PointedResiduatedLattice.zeroPt ≤ X := by
  intro X
  rw [Frame.GaloisAlgebra.le_iff]
  intro w hw
  rw [SetLike.mem_coe, PointedFrame.mem_zeroPt_iff, PointedFrame.ofSubset_toFrame,
    PointedFrame.ofSubset_zeroElem, Frame.ofSubset_rel_iff] at hw
  simp only [OneMemClass.coe_one, one_mul, mul_one] at hw
  rw [SetLike.mem_coe, mem_galois_iff_rel_rightPolar]
  intro z _
  rw [PointedFrame.ofSubset_toFrame, Frame.ofSubset_rel_iff]
  have hu0 : (z.1 : A) * PaperLib.PointedResiduatedLattice.zeroPt ≤
      PaperLib.PointedResiduatedLattice.zeroPt :=
    le_ldiv_iff.mp (hbot _)
  have h0v : PaperLib.PointedResiduatedLattice.zeroPt * (z.2.2 : A) ≤
      PaperLib.PointedResiduatedLattice.zeroPt :=
    le_rdiv_iff.mp (hbot _)
  calc
    (z.1 : A) * (w : A) * (z.2.2 : A)
        ≤ (z.1 : A) * PaperLib.PointedResiduatedLattice.zeroPt * (z.2.2 : A) :=
      mul_le_mul (mul_le_mul_left hw _) le_rfl
    _ ≤ PaperLib.PointedResiduatedLattice.zeroPt * (z.2.2 : A) := mul_le_mul_right hu0 _
    _ ≤ PaperLib.PointedResiduatedLattice.zeroPt := h0v
    _ ≤ (z.2.1 : A) := hbot _

/-- Preservation of commutativity in `(Frame.ofSubset A B).GaloisAlgebra`. -/
theorem Frame.ofSubset_isComm {A : Type*} [ResiduatedLattice A] (B : Set A)
    (hcomm : IsComm A) : IsComm (Frame.ofSubset A B).GaloisAlgebra := by
  intro X Y
  apply SetLike.coe_injective
  simp only [Frame.GaloisAlgebra.coe_mul]
  congr 1
  ext w
  simp only [Frame.mem_setMul_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, Subtype.ext (hcomm (y : A) (x : A))⟩
  · rintro ⟨y, hy, x, hx, rfl⟩
    exact ⟨x, hx, y, hy, Subtype.ext (hcomm (x : A) (y : A))⟩

private def listSetMul {W : Type*} [Monoid W] : List (Set W) → Set W
  | [] => {1}
  | X :: Xs => Frame.setMul X (listSetMul Xs)

private theorem mem_listSetMul_iff {W : Type*} [Monoid W] :
    ∀ (Xs : List (Set W)) (w : W),
      w ∈ listSetMul Xs ↔ ∃ ws : List W, List.Forall₂ (· ∈ ·) ws Xs ∧ ws.prod = w
  | [], w => by
    simp only [listSetMul, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨[], .nil, rfl⟩
    · rintro ⟨ws, h, rfl⟩; cases h; rfl
  | X :: Xs, w => by
    simp only [listSetMul, Frame.mem_setMul_iff, mem_listSetMul_iff Xs]
    constructor
    · rintro ⟨x, hx, _, ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨x :: ws, .cons hx hws, rfl⟩
    · rintro ⟨ws, h, rfl⟩
      cases h with
      | cons hx hws => exact ⟨_, hx, _, ⟨_, hws, rfl⟩, rfl⟩

private theorem coe_list_prod_galois {W W' : Type*} [Monoid W] (F : Frame W W') :
    ∀ (Xs : List F.GaloisAlgebra),
      ((Xs.prod : F.GaloisAlgebra) : Set W) = F.closure (listSetMul (Xs.map SetLike.coe))
  | [] => by
    ext w
    simp [Frame.GaloisAlgebra.mem_one_iff, listSetMul]
  | X :: Xs => by
    simp only [List.prod_cons, Frame.GaloisAlgebra.coe_mul, List.map_cons, listSetMul]
    rw [coe_list_prod_galois F Xs]
    have hX : F.closure (X : Set W) = (X : Set W) := X.closure_eq
    calc
      F.closure (Frame.setMul (X : Set W) (F.closure (listSetMul (Xs.map SetLike.coe))))
          = F.closure (Frame.setMul (F.closure (X : Set W))
              (F.closure (listSetMul (Xs.map SetLike.coe)))) := by rw [hX]
      _ = F.closure (Frame.setMul (X : Set W) (listSetMul (Xs.map SetLike.coe))) :=
        F.closure_setMul_closure _ _

private theorem mem_list_prod_of_forall₂ {W W' : Type*} [Monoid W] {F : Frame W W'}
    {ws : List W} {Xs : List F.GaloisAlgebra} (h : List.Forall₂ (· ∈ ·) ws Xs) :
    ws.prod ∈ (Xs.prod : F.GaloisAlgebra) := by
  change ws.prod ∈ ((Xs.prod : F.GaloisAlgebra) : Set W)
  rw [coe_list_prod_galois F Xs]
  apply F.subset_closure
  rw [mem_listSetMul_iff]
  exact ⟨ws, List.forall₂_map_right_iff.mpr h, rfl⟩

private theorem list_prod_le_galois_iff {W W' : Type*} [Monoid W] {F : Frame W W'}
    {Xs : List F.GaloisAlgebra} {Y : F.GaloisAlgebra} :
    Xs.prod ≤ Y ↔ ∀ ws : List W, List.Forall₂ (· ∈ ·) ws Xs → ws.prod ∈ Y := by
  constructor
  · intro h ws hws
    exact h (mem_list_prod_of_forall₂ hws)
  · intro h
    rw [Frame.GaloisAlgebra.le_iff, coe_list_prod_galois F Xs]
    have hcl : F.closure (Y : Set W) = (Y : Set W) := Y.closure_eq
    rw [← hcl]
    refine F.closure_mono ?_
    intro w hw
    rw [mem_listSetMul_iff] at hw
    obtain ⟨ws, hws, rfl⟩ := hw
    exact h ws (List.forall₂_map_right_iff.mp hws)

private theorem ofFn_get_cast {α : Type*} {l : List α} {n : ℕ} (hlen : l.length = n) :
    List.ofFn (fun i : Fin n ↦ l.get (i.cast hlen.symm)) = l := by
  apply List.ext_get (by simp [hlen])
  intro k h1 h2
  simp

private theorem coe_ofFn_prod {A : Type*} [Monoid A] {B : Set A} {k : ℕ}
    (xs : Fin k → Submonoid.closure B) :
    ((List.ofFn xs).prod : A) = (List.ofFn fun j : Fin k ↦ (xs j : A)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Submonoid.coe_mul, ih, List.ofFn_succ, List.prod_cons]

private theorem list_ofFn_prod_le_pow {A : Type*} [ResiduatedLattice A] (s : A) :
    ∀ {k : ℕ} (f : Fin k → A), (∀ j, f j ≤ s) → (List.ofFn f).prod ≤ s ^ k
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact mul_le_mul (hf 0) (list_ofFn_prod_le_pow s (fun j ↦ f j.succ) (fun j ↦ hf j.succ))

private theorem list_ofFn_altProd_le {A : Type*} [ResiduatedLattice A] (s : A) :
    ∀ {r : ℕ} (ys : Fin r → A) (e : Fin (r + 1) → ℕ)
      (xs : ∀ i : Fin (r + 1), Fin (e i) → A), (∀ i j, xs i j ≤ s) →
      (List.ofFn (fun i : Fin (r + 1) ↦
        (List.ofFn (xs i)).prod * (if h : i.val < r then ys ⟨i.val, h⟩ else 1))).prod ≤
      altProd s ys e
  | 0, _, _, xs, hle => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Fin.val_zero, lt_self_iff_false, ↓reduceDIte, altProd_zero]
    exact list_ofFn_prod_le_pow s (xs 0) (hle 0)
  | _ + 1, ys, e, xs, hle => by
    rw [List.ofFn_succ, List.prod_cons, altProd_succ]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.val_succ,
      Nat.add_lt_add_iff_right]
    exact mul_le_mul
      (mul_le_mul_right (list_ofFn_prod_le_pow s (xs 0) (hle 0)) _)
      (list_ofFn_altProd_le s (fun i ↦ ys i.succ) (fun i ↦ e i.succ) (fun i ↦ xs i.succ)
        (fun i ↦ hle i.succ))

private theorem mul_finset_sup'_le {A : Type*} [ResiduatedLattice A] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → A) (a b c : A)
    (h : ∀ i ∈ s, a * f i * b ≤ c) : a * s.sup' hs f * b ≤ c := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    rw [Finset.sup'_cons hs, mul_sup, sup_mul]
    exact sup_le (h i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ h j (Finset.mem_cons_of_mem hj))

private theorem mul_pow_finset_sup'_le {A : Type*} [ResiduatedLattice A] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → A) :
    ∀ (k : ℕ) (a b c : A),
      (∀ g : Fin k → ι, (∀ j, g j ∈ s) → a * (List.ofFn (fun j ↦ f (g j))).prod * b ≤ c) →
      a * (s.sup' hs f) ^ k * b ≤ c
  | 0, a, b, c, h => by simpa using h Fin.elim0 (fun j ↦ Fin.elim0 j)
  | k + 1, a, b, c, h => by
    rw [pow_succ']
    have hassoc : a * (s.sup' hs f * (s.sup' hs f) ^ k) * b =
        a * s.sup' hs f * ((s.sup' hs f) ^ k * b) := by simp [mul_assoc]
    rw [hassoc]
    refine mul_finset_sup'_le s hs f a ((s.sup' hs f) ^ k * b) c fun i hi ↦ ?_
    rw [← mul_assoc]
    refine mul_pow_finset_sup'_le s hs f k (a * f i) b c fun g hg ↦ ?_
    have hstep := h (Fin.cons i g) (fun j ↦ Fin.cases hi hg j)
    simpa [List.ofFn_succ, mul_assoc] using hstep

private theorem mul_altProd_finset_sup'_le {A : Type*} [ResiduatedLattice A] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → A) :
    ∀ {r : ℕ} (ys : Fin r → A) (e : Fin (r + 1) → ℕ) (a b c : A),
      (∀ (gs : ∀ i : Fin (r + 1), Fin (e i) → ι),
        (∀ i j, gs i j ∈ s) →
        a * (List.ofFn (fun i : Fin (r + 1) ↦
          (List.ofFn (fun j ↦ f (gs i j))).prod *
            (if h : i.val < r then ys ⟨i.val, h⟩ else 1))).prod * b ≤ c) →
      a * altProd (s.sup' hs f) ys e * b ≤ c
  | 0, ys, e, a, b, c, h => by
    simp only [altProd_zero]
    refine mul_pow_finset_sup'_le s hs f (e 0) a b c fun g hg ↦ ?_
    let gs : ∀ i : Fin 1, Fin (e i) → ι := fun i ↦
      match i with
      | ⟨0, _⟩ => g
    have hgs : ∀ i j, gs i j ∈ s := fun ⟨0, _⟩ j ↦ hg j
    have h0 := h gs hgs
    simpa [gs, List.ofFn_succ] using h0
  | r + 1, ys, e, a, b, c, h => by
    simp only [altProd_succ]
    have hassoc1 : a * ((s.sup' hs f) ^ e 0 * ys 0 *
        altProd (s.sup' hs f) (fun i ↦ ys i.succ) (fun i ↦ e i.succ)) * b =
      a * (s.sup' hs f) ^ e 0 *
        (ys 0 * altProd (s.sup' hs f) (fun i ↦ ys i.succ) (fun i ↦ e i.succ) * b) := by
      simp [mul_assoc]
    rw [hassoc1]
    refine mul_pow_finset_sup'_le s hs f (e 0) a _ c fun g₀ hg₀ ↦ ?_
    have hassoc2 : a * (List.ofFn fun j ↦ f (g₀ j)).prod *
        (ys 0 * altProd (s.sup' hs f) (fun i ↦ ys i.succ) (fun i ↦ e i.succ) * b) =
      (a * ((List.ofFn fun j ↦ f (g₀ j)).prod * ys 0)) *
        altProd (s.sup' hs f) (fun i ↦ ys i.succ) (fun i ↦ e i.succ) * b := by
      simp [mul_assoc]
    rw [hassoc2]
    refine mul_altProd_finset_sup'_le s hs f (fun i ↦ ys i.succ) (fun i ↦ e i.succ)
      (a * ((List.ofFn fun j ↦ f (g₀ j)).prod * ys 0)) b c fun gs' hgs' ↦ ?_
    let gs : ∀ i : Fin (r + 2), Fin (e i) → ι := fun i ↦ Fin.cases g₀ gs' i
    have hgs : ∀ i j, gs i j ∈ s := fun i ↦ Fin.cases hg₀ hgs' i
    have hcall := h gs hgs
    simpa [gs, List.ofFn_succ, mul_assoc] using hcall

private theorem mem_pow_of_forall_mem {W W' : Type*} [Monoid W] {F : Frame W W'}
    {X : F.GaloisAlgebra} {k : ℕ} (ws : Fin k → W) (hws : ∀ j, ws j ∈ X) :
    (List.ofFn ws).prod ∈ (X ^ k : F.GaloisAlgebra) := by
  have hpow : X ^ k = (List.replicate k X).prod := by simp
  rw [hpow]
  have hfor : List.Forall₂ (· ∈ ·) (List.ofFn ws) (List.replicate k X) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_replicate]
    exact hws ⟨i, by simpa using h1⟩
  exact mem_list_prod_of_forall₂ hfor

/-- Preservation of knotted inequalities `x ^ n ≤ x ^ m` (`0 < n`) in
`(Frame.ofSubset A B).GaloisAlgebra`. -/
theorem Frame.ofSubset_knotted {A : Type*} [ResiduatedLattice A] (B : Set A)
    {n m : ℕ} (hn : 0 < n) (hkn : ∀ x : A, x ^ n ≤ x ^ m) :
    ∀ X : (Frame.ofSubset A B).GaloisAlgebra, X ^ n ≤ X ^ m := by
  intro X
  -- Step 1: reduce `X ^ n ≤ X ^ m` to testing every `n`-tuple `xs` of elements of `X`.
  have hpow : X ^ n = (List.replicate n X).prod := by simp
  rw [hpow, list_prod_le_galois_iff]
  intro ws hws
  have hlen : ws.length = n := by simpa using hws.length_eq
  let xs : Fin n → Submonoid.closure B := fun i ↦ ws.get (i.cast hlen.symm)
  have hxs_mem : ∀ i : Fin n, xs i ∈ X := by
    intro i
    have hget := (List.forall₂_iff_get.mp hws).2 i.val (by omega) (by simp)
    simpa [xs] using hget
  have hws_prod : (List.ofFn xs).prod = ws.prod := congrArg List.prod (ofFn_get_cast hlen)
  -- Step 2: form the finite join `s = ⋁ᵢ xs i` and lift `s ^ n ≤ s ^ m` across right polars.
  rw [mem_galois_iff_rel_rightPolar]
  intro z hz
  rw [Frame.ofSubset_rel_iff]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let s : A := Finset.univ.sup' hne fun i ↦ (xs i : A)
  have hws_le_sn : (ws.prod : A) ≤ s ^ n := by
    rw [← hws_prod, coe_ofFn_prod]
    exact list_ofFn_prod_le_pow s (fun i ↦ (xs i : A))
      fun i ↦ Finset.le_sup' (fun j ↦ (xs j : A)) (Finset.mem_univ i)
  have hsm_le : (z.1 : A) * s ^ m * (z.2.2 : A) ≤ (z.2.1 : A) := by
    refine mul_pow_finset_sup'_le Finset.univ hne (fun i ↦ (xs i : A)) m (z.1 : A) (z.2.2 : A)
      (z.2.1 : A) fun g _ ↦ ?_
    have hmem : (List.ofFn fun j ↦ xs (g j)).prod ∈ (X ^ m : (Frame.ofSubset A B).GaloisAlgebra) :=
      mem_pow_of_forall_mem (fun j ↦ xs (g j)) (fun j ↦ hxs_mem (g j))
    have hrel := (Frame.mem_rightPolar_iff _).mp hz _ hmem
    rw [Frame.ofSubset_rel_iff] at hrel
    rwa [← coe_ofFn_prod]
  calc
    (z.1 : A) * (ws.prod : A) * (z.2.2 : A)
        ≤ (z.1 : A) * s ^ n * (z.2.2 : A) := mul_le_mul (mul_le_mul_left hws_le_sn _) le_rfl
    _ ≤ (z.1 : A) * s ^ m * (z.2.2 : A) := mul_le_mul (mul_le_mul_left (hkn s) _) le_rfl
    _ ≤ (z.2.1 : A) := hsm_le

private def altList {α : Type*} (X : α) :
    ∀ {r : ℕ}, (Fin r → α) → (Fin (r + 1) → ℕ) → List α
  | 0, _, e => List.replicate (e 0) X
  | _ + 1, Ys, e =>
    List.replicate (e 0) X ++ Ys 0 :: altList X (fun i ↦ Ys i.succ) (fun i ↦ e i.succ)

private theorem altList_prod {M : Type*} [Monoid M] (X : M) :
    ∀ {r : ℕ} (Ys : Fin r → M) (e : Fin (r + 1) → ℕ),
      (altList X Ys e).prod = altProd X Ys e
  | 0, _, e => by simp [altList]
  | _ + 1, Ys, e => by
    simp [altList, altList_prod, mul_assoc]

private theorem mem_mul_galois {W W' : Type*} [Monoid W] {F : Frame W W'}
    {X Y : F.GaloisAlgebra} {x y : W} (hx : x ∈ X) (hy : y ∈ Y) :
    x * y ∈ X * Y := by
  change x * y ∈ ((X * Y : F.GaloisAlgebra) : Set W)
  rw [Frame.GaloisAlgebra.coe_mul]
  exact F.subset_closure _ (Frame.mem_setMul_iff.mpr ⟨x, hx, y, hy, rfl⟩)

private theorem altProd_mem_of_witness {W W' : Type*} [Monoid W] {F : Frame W W'}
    {X : F.GaloisAlgebra} :
    ∀ {r : ℕ} {Ys : Fin r → F.GaloisAlgebra} {e : Fin (r + 1) → ℕ}
      (ys : Fin r → W), (∀ i, ys i ∈ Ys i) →
      ∀ (xs : ∀ i : Fin (r + 1), Fin (e i) → W), (∀ i j, xs i j ∈ X) →
      (List.ofFn (fun i : Fin (r + 1) ↦
        (List.ofFn (xs i)).prod * (if h : i.val < r then ys ⟨i.val, h⟩ else 1))).prod ∈
      altProd X Ys e
  | 0, Ys, e, ys, _, xs, hxs => by
    simpa [List.ofFn_succ, altProd_zero] using mem_pow_of_forall_mem (xs 0) (hxs 0)
  | r + 1, Ys, e, ys, hys, xs, hxs => by
    rw [List.ofFn_succ, List.prod_cons, altProd_succ]
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.val_succ, Nat.add_lt_add_iff_right]
    have hhead : (List.ofFn (xs 0)).prod ∈ X ^ e 0 := mem_pow_of_forall_mem (xs 0) (hxs 0)
    have htail := altProd_mem_of_witness (F := F) (X := X) (Ys := fun i ↦ Ys i.succ)
      (e := fun i ↦ e i.succ) (fun i ↦ ys i.succ) (fun i ↦ hys i.succ)
      (fun i ↦ xs i.succ) (fun i ↦ hxs i.succ)
    exact mem_mul_galois (mem_mul_galois hhead (hys 0)) htail

private theorem forall₂_append_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {m₁ m₂ : List β}, List.Forall₂ R l (m₁ ++ m₂) →
      ∃ l₁ l₂, List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂ ∧ l = l₁ ++ l₂
  | l, [], _, h => ⟨[], l, .nil, h, rfl⟩
  | _, _ :: _, _, .cons hx hrest => by
    obtain ⟨l₁, l₂, h1, h2, rfl⟩ := forall₂_append_right hrest
    exact ⟨_ :: l₁, l₂, .cons hx h1, h2, rfl⟩

private theorem altProd_witness_extract {A : Type*} [ResiduatedLattice A] (B : Set A)
    (X : (Frame.ofSubset A B).GaloisAlgebra) :
    ∀ {r : ℕ} (Ys : Fin r → (Frame.ofSubset A B).GaloisAlgebra)
      (e : Fin (r + 1) → ℕ) (ws : List (Submonoid.closure B)),
      List.Forall₂ (· ∈ ·) ws (altList X Ys e) →
      ∃ (xs : ∀ i : Fin (r + 1), Fin (e i) → Submonoid.closure B)
        (ys : Fin r → Submonoid.closure B),
        (∀ i j, xs i j ∈ X) ∧ (∀ i, ys i ∈ Ys i) ∧
        (ws.prod : A) = (List.ofFn (fun i : Fin (r + 1) ↦
          (List.ofFn (fun j ↦ (xs i j : A))).prod *
            (if h : i.val < r then (ys ⟨i.val, h⟩ : A) else 1))).prod
  | 0, Ys, e, ws, hfor => by
    have hlen : ws.length = e 0 := by simpa [altList] using hfor.length_eq
    refine ⟨fun i ↦ match i with | ⟨0, _⟩ => fun j ↦ ws.get (j.cast hlen.symm), Fin.elim0, ?_,
      fun i ↦ Fin.elim0 i, ?_⟩
    · intro i j
      obtain rfl : i = 0 := Fin.eq_zero i
      have hget := (List.forall₂_iff_get.mp hfor).2 j.val (by omega) (by simp [altList])
      simpa [altList] using hget
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Fin.val_zero, lt_self_iff_false, ↓reduceDIte]
      rw [← coe_ofFn_prod, ofFn_get_cast hlen]
  | r + 1, Ys, e, ws, hfor => by
    simp only [altList] at hfor
    obtain ⟨w₁, w₂, hfor₁, hfor₂, rfl⟩ := forall₂_append_right hfor
    cases hfor₂ with
    | @cons y₀ _ w₃ _ hy₀ hfor₃ =>
      obtain ⟨xs', ys', hxs', hys', hprod'⟩ :=
        altProd_witness_extract B X (fun i ↦ Ys i.succ) (fun i ↦ e i.succ) w₃ hfor₃
      have hlen₁ : w₁.length = e 0 := by simpa using hfor₁.length_eq
      let x₀ : Fin (e 0) → Submonoid.closure B := fun j ↦ w₁.get (j.cast hlen₁.symm)
      have hx₀ : ∀ j, x₀ j ∈ X := by
        intro j
        have hget := (List.forall₂_iff_get.mp hfor₁).2 j.val (by omega) (by simp)
        simpa [x₀] using hget
      refine ⟨fun i ↦ Fin.cases x₀ xs' i, Fin.cons y₀ ys',
        fun i ↦ Fin.cases hx₀ hxs' i, fun i ↦ Fin.cases hy₀ hys' i, ?_⟩
      rw [List.prod_append, List.prod_cons, Submonoid.coe_mul, Submonoid.coe_mul]
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, Fin.cases_zero,
        Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cases_succ]
      rw [hprod', mul_assoc, ← coe_ofFn_prod]
      have hx₀_prod : List.ofFn x₀ = w₁ := ofFn_get_cast hlen₁
      rw [hx₀_prod]
      rfl

private theorem altProd_le_of_eq_in_A {A : Type*} [ResiduatedLattice A] (B : Set A)
    {r : ℕ} {e₁ e₂ : Fin (r + 1) → ℕ} (he₁ : ∃ i, 0 < e₁ i)
    (hid : ∀ (x : A) (ys : Fin r → A), altProd x ys e₁ ≤ altProd x ys e₂)
    (X : (Frame.ofSubset A B).GaloisAlgebra) (Ys : Fin r → (Frame.ofSubset A B).GaloisAlgebra) :
    altProd X Ys e₁ ≤ altProd X Ys e₂ := by
  -- Step 1: unpack an element `ws.prod` of `altProd X Ys e₁` into block witnesses `xs, ys`.
  rw [← altList_prod, list_prod_le_galois_iff]
  intro ws hws
  obtain ⟨xs, ys, hxs, hys, hprod⟩ := altProd_witness_extract B X Ys e₁ ws hws
  rw [mem_galois_iff_rel_rightPolar]
  intro z hz
  rw [Frame.ofSubset_rel_iff]
  -- Step 2: take the finite join `s` of all `xs i j` and bound `ws.prod ≤ altProd s ys e₁`.
  let idxType := Σ i : Fin (r + 1), Fin (e₁ i)
  have : Fintype idxType := inferInstance
  obtain ⟨i₀, hi₀⟩ := he₁
  have hne : (Finset.univ : Finset idxType).Nonempty := ⟨⟨i₀, ⟨0, hi₀⟩⟩, Finset.mem_univ _⟩
  let f : idxType → A := fun p ↦ (xs p.1 p.2 : A)
  let s : A := Finset.univ.sup' hne f
  have hle_alt : (ws.prod : A) ≤ altProd s (fun i ↦ (ys i : A)) e₁ := by
    rw [hprod]
    exact list_ofFn_altProd_le s (fun i ↦ (ys i : A)) e₁ (fun i j ↦ (xs i j : A))
      fun i j ↦ Finset.le_sup' f (Finset.mem_univ ⟨i, j⟩)
  -- Step 3: distribute `altProd s ys e₂` over the finite join `s` against `z ∈ (altProd X Ys e₂)▷`.
  have hle_rhs : (z.1 : A) * altProd s (fun i ↦ (ys i : A)) e₂ * (z.2.2 : A) ≤ (z.2.1 : A) := by
    refine mul_altProd_finset_sup'_le Finset.univ hne f (fun i ↦ (ys i : A)) e₂
      (z.1 : A) (z.2.2 : A) (z.2.1 : A) fun gs _ ↦ ?_
    let xs' : ∀ i : Fin (r + 1), Fin (e₂ i) → Submonoid.closure B :=
      fun i j ↦ xs (gs i j).1 (gs i j).2
    have hmem := altProd_mem_of_witness (F := Frame.ofSubset A B) (X := X) (Ys := Ys) (e := e₂)
      ys hys xs' (fun i j ↦ hxs (gs i j).1 (gs i j).2)
    have hrel := (Frame.mem_rightPolar_iff _).mp hz _ hmem
    rw [Frame.ofSubset_rel_iff] at hrel
    have hcoe : ((List.ofFn (fun i : Fin (r + 1) ↦
        (List.ofFn (xs' i)).prod * (if h : i.val < r then ys ⟨i.val, h⟩ else 1))).prod : A) =
        (List.ofFn (fun i : Fin (r + 1) ↦
          (List.ofFn (fun j ↦ f (gs i j))).prod *
            (if h : i.val < r then (ys ⟨i.val, h⟩ : A) else 1))).prod := by
      rw [coe_ofFn_prod]
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [Submonoid.coe_mul, coe_ofFn_prod]
      congr 1
      split_ifs <;> simp
    rwa [← hcoe]
  calc
    (z.1 : A) * (ws.prod : A) * (z.2.2 : A)
        ≤ (z.1 : A) * altProd s (fun i ↦ (ys i : A)) e₁ * (z.2.2 : A) :=
      mul_le_mul (mul_le_mul_left hle_alt _) le_rfl
    _ ≤ (z.1 : A) * altProd s (fun i ↦ (ys i : A)) e₂ * (z.2.2 : A) :=
      mul_le_mul (mul_le_mul_left (hid s (fun i ↦ (ys i : A))) _) le_rfl
    _ ≤ (z.2.1 : A) := hle_rhs

private theorem altProd_ones_one {M : Type*} [Monoid M] (x : M) :
    ∀ {r : ℕ}, altProd x (fun _ : Fin r ↦ (1 : M)) (fun _ ↦ 1) = x ^ (r + 1)
  | 0 => by simp
  | r + 1 => by simp [altProd_succ, altProd_ones_one, pow_succ']

private theorem altProd_zeros {M : Type*} [Monoid M] (x : M) :
    ∀ {r : ℕ}, altProd x (fun _ : Fin r ↦ (1 : M)) (fun _ ↦ 0) = 1
  | 0 => by simp
  | _ + 1 => by simp [altProd_zeros]

private theorem eq_one_of_pow_succ_eq_one {A : Type*} [ResiduatedLattice A] {r : ℕ}
    (hpow1 : ∀ x : A, x ^ (r + 1) = 1) (x : A) : x = 1 := by
  let y := x ⊔ 1
  have h1y : 1 ≤ y := le_sup_right
  have hy_pow : ∀ k : ℕ, y ≤ y ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc y = y * 1 := (mul_one y).symm
        _ ≤ y ^ (k + 1) * y := mul_le_mul ih h1y
  have hx1 : x ≤ 1 := le_sup_left.trans ((hy_pow r).trans (hpow1 y).le)
  have hx_pow : ∀ k : ℕ, x ^ (k + 1) ≤ x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc x ^ (k + 1) * x ≤ x * 1 := mul_le_mul ih hx1
        _ = x := mul_one x
  exact le_antisymm hx1 ((hpow1 x).symm.le.trans (hx_pow r))

/-- Preservation of weak-commutativity identities in `(Frame.ofSubset A B).GaloisAlgebra`. -/
theorem Frame.ofSubset_weakComm {A : Type*} [ResiduatedLattice A] (B : Set A)
    {r : ℕ} {exps : Fin (r + 1) → ℕ} (hwc : SatisfiesWeakCommId (M := A) r exps) :
    SatisfiesWeakCommId (M := (Frame.ofSubset A B).GaloisAlgebra) r exps := by
  rw [satisfiesWeakCommId_iff] at hwc ⊢
  intro X Ys
  by_cases hex : ∃ i : Fin (r + 1), 0 < exps i
  · -- Step 1: non-degenerate exponent vector; lift both inequalities via `altProd_le_of_eq_in_A`.
    apply le_antisymm
    · exact altProd_le_of_eq_in_A B ⟨0, Nat.zero_lt_one⟩ (fun x ys ↦ (hwc x ys).le) X Ys
    · exact altProd_le_of_eq_in_A B hex (fun x ys ↦ (hwc x ys).ge) X Ys
  · -- Step 2: degenerate case `exps ≡ 0` forces `x ^ (r + 1) = 1`, hence `A` is trivial.
    push Not at hex
    have hall0 : exps = fun _ ↦ 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hex i)
    have hpow1 : ∀ x : A, x ^ (r + 1) = 1 := by
      intro x
      have h := hwc x (fun _ ↦ 1)
      rwa [altProd_ones_one, hall0, altProd_zeros] at h
    have htriv : ∀ x : A, x = 1 := eq_one_of_pow_succ_eq_one hpow1
    apply SetLike.coe_injective
    have huniv : ∀ Z : (Frame.ofSubset A B).GaloisAlgebra,
        (Z : Set (Submonoid.closure B)) = Set.univ := by
      intro Z
      ext w
      simp only [Set.mem_univ, iff_true, SetLike.mem_coe, mem_galois_iff_rel_rightPolar]
      intro z _
      rw [Frame.ofSubset_rel_iff, htriv ((z.1 : A) * (w : A) * (z.2.2 : A)), htriv (z.2.1 : A)]
    rw [huniv, huniv]

end EquationPreservation

/-! ### Section 2: Analytic Structural Clauses and Preservation -/

section ClausePreservation

/-- A structural inequality clause
`t₁ ≤ u₁ ∧ … ∧ tₐ ≤ uₐ ⟹ tₐ₊₁ ≤ uₐ₊₁ ∨ … ∨ t_b ≤ u_b`
over a variable type `V`, where each left-hand side `tᵢ : List V` denotes a monoid product of
variables and each right-hand side `uᵢ : Option V` is either `none` (the constant `zeroPt`) or
`some v` (the variable `v`). -/
structure FrameClause (V : Type*) where
  /-- Antecedent inequalities `tᵢ ≤ uᵢ`. -/
  antecedent : List (List V × Option V)
  /-- Succedent inequalities `tⱼ ≤ uⱼ`. -/
  succedent : List (List V × Option V)

namespace FrameClause

variable {V : Type*}

/-- All variable occurrences on the left-hand sides of succedent inequalities. -/
def lhsVars (C : FrameClause V) : List V :=
  C.succedent.flatMap Prod.fst

/-- Definitional unfolding of `FrameClause.lhsVars`. -/
theorem lhsVars_def (C : FrameClause V) : C.lhsVars = C.succedent.flatMap Prod.fst := by
  rw [lhsVars]

/-- All variable occurrences on the right-hand sides of succedent inequalities. -/
def rhsVars (C : FrameClause V) : List V :=
  C.succedent.filterMap Prod.snd

/-- Definitional unfolding of `FrameClause.rhsVars`. -/
theorem rhsVars_def (C : FrameClause V) : C.rhsVars = C.succedent.filterMap Prod.snd := by
  rw [rhsVars]

/-- A clause `C` is *analytic* if every variable occurs at most once in the succedent
(linearity, separating left- and right-side variables) and every variable appearing on the
left (resp. right) of an antecedent inequality also appears on the left (resp. right) of the
succedent (inclusion). -/
def IsAnalytic (C : FrameClause V) : Prop :=
  (C.lhsVars ++ C.rhsVars).Nodup ∧
    ∀ a ∈ C.antecedent,
      (∀ v ∈ a.1, v ∈ C.lhsVars) ∧ (∀ v : V, a.2 = some v → v ∈ C.rhsVars)

/-- Definitional characterization of `FrameClause.IsAnalytic`. -/
@[simp]
theorem isAnalytic_iff (C : FrameClause V) :
    C.IsAnalytic ↔
      (C.lhsVars ++ C.rhsVars).Nodup ∧
        ∀ a ∈ C.antecedent,
          (∀ v ∈ a.1, v ∈ C.lhsVars) ∧ (∀ v : V, a.2 = some v → v ∈ C.rhsVars) := Iff.rfl

/-- A clause `C` is `0`-free if no inequality in its antecedent or succedent uses `none`
(`zeroPt`). -/
def IsZeroFree (C : FrameClause V) : Prop :=
  (∀ a ∈ C.antecedent, a.2.isSome) ∧ (∀ s ∈ C.succedent, s.2.isSome)

/-- Definitional characterization of `FrameClause.IsZeroFree`. -/
@[simp]
theorem isZeroFree_iff (C : FrameClause V) :
    C.IsZeroFree ↔
      (∀ a ∈ C.antecedent, a.2.isSome) ∧ (∀ s ∈ C.succedent, s.2.isSome) := Iff.rfl

/-- Monoid evaluation of a variable word `ws : List V` under valuation `ρ`. -/
def evalWord {M : Type*} [Monoid M] (ρ : V → M) (ws : List V) : M :=
  (ws.map ρ).prod

/-- Definitional unfolding of `FrameClause.evalWord`. -/
@[simp]
theorem evalWord_def {M : Type*} [Monoid M] (ρ : V → M) (ws : List V) :
    evalWord ρ ws = (ws.map ρ).prod := by
  rw [evalWord]

/-- Evaluation of a single inequality atom in a pointed residuated lattice `A`. -/
def evalAtomPointed {A : Type*} [PaperLib.PointedResiduatedLattice A] (ρ : V → A)
    (at_ : List V × Option V) : Prop :=
  evalWord ρ at_.1 ≤ at_.2.elim PaperLib.PointedResiduatedLattice.zeroPt ρ

/-- Definitional characterization of `FrameClause.evalAtomPointed`. -/
@[simp]
theorem evalAtomPointed_iff {A : Type*} [PaperLib.PointedResiduatedLattice A] (ρ : V → A)
    (at_ : List V × Option V) :
    evalAtomPointed ρ at_ ↔
      evalWord ρ at_.1 ≤ at_.2.elim PaperLib.PointedResiduatedLattice.zeroPt ρ :=
  Iff.rfl

/-- Validity of a clause `C` in a pointed residuated lattice `A`. -/
def HoldsInPointed (C : FrameClause V) (A : Type*) [PaperLib.PointedResiduatedLattice A] : Prop :=
  ∀ ρ : V → A, (∀ a ∈ C.antecedent, evalAtomPointed ρ a) →
    ∃ s ∈ C.succedent, evalAtomPointed ρ s

/-- Definitional characterization of `FrameClause.HoldsInPointed`. -/
@[simp]
theorem holdsInPointed_iff (C : FrameClause V) (A : Type*)
    [PaperLib.PointedResiduatedLattice A] :
    C.HoldsInPointed A ↔
      ∀ ρ : V → A, (∀ a ∈ C.antecedent, evalAtomPointed ρ a) →
        ∃ s ∈ C.succedent, evalAtomPointed ρ s := Iff.rfl

/-- Evaluation of a `0`-free inequality atom in a residuated lattice `A`. -/
def evalAtomRL {A : Type*} [ResiduatedLattice A] (ρ : V → A)
    (at_ : List V × Option V) : Prop :=
  ∃ v : V, at_.2 = some v ∧ evalWord ρ at_.1 ≤ ρ v

/-- Definitional characterization of `FrameClause.evalAtomRL`. -/
@[simp]
theorem evalAtomRL_iff {A : Type*} [ResiduatedLattice A] (ρ : V → A)
    (at_ : List V × Option V) :
    evalAtomRL ρ at_ ↔ ∃ v : V, at_.2 = some v ∧ evalWord ρ at_.1 ≤ ρ v := Iff.rfl

/-- Validity of a `0`-free clause `C` in a residuated lattice `A`. -/
def HoldsInRL (C : FrameClause V) (A : Type*) [ResiduatedLattice A] : Prop :=
  ∀ ρ : V → A, (∀ a ∈ C.antecedent, evalAtomRL ρ a) →
    ∃ s ∈ C.succedent, evalAtomRL ρ s

/-- Definitional characterization of `FrameClause.HoldsInRL`. -/
@[simp]
theorem holdsInRL_iff (C : FrameClause V) (A : Type*) [ResiduatedLattice A] :
    C.HoldsInRL A ↔
      ∀ ρ : V → A, (∀ a ∈ C.antecedent, evalAtomRL ρ a) →
        ∃ s ∈ C.succedent, evalAtomRL ρ s := Iff.rfl

/-- Pointwise hypersequent-rule validity of a clause `C` in a pointed residuated hyperframe `PH`. -/
def HoldsPointwise (C : FrameClause V) {W W' : Type*} [Monoid W]
    (PH : PointedHyperframe W W') : Prop :=
  ∀ (g : List (W × W')) (ρW : V → W) (ρW' : V → W'),
    (∀ a ∈ C.antecedent, PH.holds (g ++ [(evalWord ρW a.1, a.2.elim PH.zeroElem ρW')])) →
    PH.holds (g ++ C.succedent.map fun s ↦ (evalWord ρW s.1, s.2.elim PH.zeroElem ρW'))

/-- Definitional characterization of `FrameClause.HoldsPointwise`. -/
@[simp]
theorem holdsPointwise_iff (C : FrameClause V) {W W' : Type*} [Monoid W]
    (PH : PointedHyperframe W W') :
    C.HoldsPointwise PH ↔
      ∀ (g : List (W × W')) (ρW : V → W) (ρW' : V → W'),
        (∀ a ∈ C.antecedent, PH.holds (g ++ [(evalWord ρW a.1, a.2.elim PH.zeroElem ρW')])) →
        PH.holds (g ++ C.succedent.map fun s ↦ (evalWord ρW s.1, s.2.elim PH.zeroElem ρW')) :=
  Iff.rfl

end FrameClause

private theorem nodup_flatMap_eq_index {α β : Type*} {l : List α} {f : α → List β}
    (hnodup : (l.flatMap f).Nodup) {i j : Fin l.length} {k₁ : Fin (f (l.get i)).length}
    {k₂ : Fin (f (l.get j)).length} (heq : (f (l.get i)).get k₁ = (f (l.get j)).get k₂) :
    i = j ∧ k₁.val = k₂.val := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnodup
    obtain ⟨hn₁, hn₂, hdisj⟩ := hnodup
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨rfl, congrArg Fin.val ((List.Nodup.get_inj_iff hn₁).mp heq)⟩
      | succ j' =>
        exfalso
        have hmem1 : (f a).get k₁ ∈ f a := List.get_mem _ _
        have hmem2 : (f (t.get j')).get k₂ ∈ t.flatMap f :=
          List.mem_flatMap.mpr ⟨t.get j', List.get_mem _ _, List.get_mem _ _⟩
        exact hdisj _ hmem1 _ hmem2 heq
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        have hmem1 : (f a).get k₂ ∈ f a := List.get_mem _ _
        have hmem2 : (f (t.get i')).get k₁ ∈ t.flatMap f :=
          List.mem_flatMap.mpr ⟨t.get i', List.get_mem _ _, List.get_mem _ _⟩
        exact hdisj _ hmem1 _ hmem2 heq.symm
      | succ j' =>
        obtain ⟨hij, hk⟩ := ih hn₂ (i := i') (j := j') (k₁ := k₁) (k₂ := k₂) heq
        exact ⟨congrArg Fin.succ hij, hk⟩

private theorem nodup_filterMap_eq_index {α β : Type*} {l : List α} {f : α → Option β}
    (hnodup : (l.filterMap f).Nodup) {i j : Fin l.length} {v : β}
    (hi : f (l.get i) = some v) (hj : f (l.get j) = some v) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa] at hnodup
      cases i using Fin.cases with
      | zero => simp [hfa] at hi
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [hfa] at hj
        | succ j' => exact congrArg Fin.succ (ih hnodup hi hj)
    | some b =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons] at hnodup
      obtain ⟨hnotmem, hn'⟩ := hnodup
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          have hvb : b = v := Option.some.inj (hfa.symm.trans hi)
          subst hvb
          exact False.elim (hnotmem (List.mem_filterMap.mpr ⟨t.get j', List.get_mem _ _, hj⟩))
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hvb : b = v := Option.some.inj (hfa.symm.trans hj)
          subst hvb
          exact False.elim (hnotmem (List.mem_filterMap.mpr ⟨t.get i', List.get_mem _ _, hi⟩))
        | succ j' => exact congrArg Fin.succ (ih hn' hi hj)

/-- Pointwise hyperframe validity of any analytic clause in the disjunctive pointed hyperframe
of `PointedFrame.ofSubset A B h0`. -/
theorem PointedFrame.ofSubset_holdsPointwise_of_analytic {A : Type*}
    [PaperLib.PointedResiduatedLattice A] (B : Set A)
    (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) {V : Type*}
    {C : FrameClause V} (hana : C.IsAnalytic) (hA : C.HoldsInPointed A) :
    C.HoldsPointwise (PointedHyperframe.ofPointedFrame (PointedFrame.ofSubset A B h0)) := by
  classical
  let PF := PointedFrame.ofSubset A B h0
  let PH := PointedHyperframe.ofPointedFrame PF
  intro g ρW ρW' hant
  by_cases hg : PH.holds g
  · exact PH.ext_weakening g _ hg
  · -- Step 1: build a single valuation `ρ : V → A` using left/right variable disjointness.
    have hdisj : ∀ v ∈ C.lhsVars, v ∉ C.rhsVars := fun v hv hr ↦
      (List.nodup_append.mp hana.1).2.2 v hv v hr rfl
    let ρ : V → A := fun v ↦
      if v ∈ C.lhsVars then (ρW v : A)
      else ldiv ((ρW' v).1 : A) (rdiv ((ρW' v).2.1 : A) ((ρW' v).2.2 : A))
    have hevalWord : ∀ ws : List V, (∀ v ∈ ws, v ∈ C.lhsVars) →
        FrameClause.evalWord ρ ws = ((FrameClause.evalWord ρW ws : Submonoid.closure B) : A) := by
      intro ws hws
      simp only [FrameClause.evalWord_def]
      induction ws with
      | nil => simp
      | cons v t ih =>
        simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul]
        rw [ih (fun u hu ↦ hws u (List.mem_cons_of_mem _ hu))]
        congr 1
        simp [ρ, hws v List.mem_cons_self]
    have hrel_iff : ∀ (at_ : List V × Option V),
        (∀ v ∈ at_.1, v ∈ C.lhsVars) → (∀ v, at_.2 = some v → v ∈ C.rhsVars) →
        (PF.toFrame.rel (FrameClause.evalWord ρW at_.1) (at_.2.elim PF.zeroElem ρW') ↔
          FrameClause.evalAtomPointed ρ at_) := by
      intro at_ hl hr
      rw [FrameClause.evalAtomPointed_iff, hevalWord at_.1 hl]
      cases h2 : at_.2 with
      | none =>
        simp [PF, Frame.ofSubset_rel_iff]
      | some v =>
        have hnv : v ∉ C.lhsVars := fun hlv ↦ hdisj v hlv (hr v h2)
        simp only [Option.elim_some, PF, PointedFrame.ofSubset_toFrame, Frame.ofSubset_rel_iff,
          ρ, hnv, ↓reduceIte]
        rw [le_ldiv_iff, le_rdiv_iff]
    -- Step 2: verify every antecedent atom under `ρ` and transfer the resulting succedent atom.
    have hA_ant : ∀ a ∈ C.antecedent, FrameClause.evalAtomPointed ρ a := by
      intro a ha
      have hhold := hant a ha
      change (Hyperframe.ofFrame PF.toFrame).holds _ at hhold
      rw [Hyperframe.ofFrame_holds_iff] at hhold
      obtain ⟨p, hp, hrel⟩ := hhold
      rcases List.mem_append.mp hp with hpg | hps
      · exact False.elim (hg ((Hyperframe.ofFrame_holds_iff PF.toFrame g).mpr ⟨p, hpg, hrel⟩))
      · rw [List.mem_singleton] at hps
        subst hps
        exact (hrel_iff a (hana.2 a ha).1 (hana.2 a ha).2).mp hrel
    obtain ⟨s, hs, hsat⟩ := hA ρ hA_ant
    have hs_l : ∀ v ∈ s.1, v ∈ C.lhsVars := fun v hv ↦
      List.mem_flatMap.mpr ⟨s, hs, hv⟩
    have hs_r : ∀ v, s.2 = some v → v ∈ C.rhsVars := fun v hv ↦
      List.mem_filterMap.mpr ⟨s, hs, hv⟩
    have hrel_s := (hrel_iff s hs_l hs_r).mpr hsat
    change (Hyperframe.ofFrame PF.toFrame).holds _
    rw [Hyperframe.ofFrame_holds_iff]
    exact ⟨(FrameClause.evalWord ρW s.1, s.2.elim PF.zeroElem ρW'),
      List.mem_append_right g (List.mem_map_of_mem hs), hrel_s⟩

private theorem extract_succedent_witness {A : Type*} [ResiduatedLattice A] {B : Set A}
    {V : Type*} (σ : V → (Frame.ofSubset A B).GaloisAlgebra) (ws : List V)
    (Y : (Frame.ofSubset A B).GaloisAlgebra) (hns : ¬ (FrameClause.evalWord σ ws ≤ Y)) :
    ∃ (xs : Fin ws.length → Submonoid.closure B)
      (z : Submonoid.closure B × B × Submonoid.closure B),
      (∀ k, xs k ∈ σ (ws.get k)) ∧
      z ∈ (Frame.ofSubset A B).rightPolar (Y : Set _) ∧
      ¬ (Frame.ofSubset A B).rel (List.ofFn xs).prod z := by
  rw [FrameClause.evalWord_def, list_prod_le_galois_iff] at hns
  push Not at hns
  obtain ⟨ls, hls, hnotmem⟩ := hns
  have hlen : ls.length = ws.length := by simpa using hls.length_eq
  let xs : Fin ws.length → Submonoid.closure B := fun k ↦ ls.get (k.cast hlen.symm)
  have hxs_mem : ∀ k, xs k ∈ σ (ws.get k) := by
    intro k
    have hget := (List.forall₂_iff_get.mp hls).2 k.val (by omega) (by simp)
    simpa [xs] using hget
  have hprod_eq : (List.ofFn xs).prod = ls.prod := congrArg List.prod (ofFn_get_cast hlen)
  rw [mem_galois_iff_rel_rightPolar] at hnotmem
  push Not at hnotmem
  obtain ⟨z, hz, hnrel⟩ := hnotmem
  exact ⟨xs, z, hxs_mem, hz, hprod_eq.symm ▸ hnrel⟩

private theorem list_exists_submonoid_prod {A : Type*} [ResiduatedLattice A] {B : Set A}
    {V : Type*} (σ : V → (Frame.ofSubset A B).GaloisAlgebra) (ρ : V → A) :
    ∀ ws : List V, (∀ v ∈ ws, ∃ w : Submonoid.closure B, w ∈ σ v ∧ (w : A) = ρ v) →
      ∃ ls : List (Submonoid.closure B),
        List.Forall₂ (· ∈ ·) ls (ws.map σ) ∧ (ls.prod : A) = FrameClause.evalWord ρ ws
  | [], _ => ⟨[], .nil, by simp⟩
  | v :: t, hall => by
    obtain ⟨w, hw, hweq⟩ := hall v List.mem_cons_self
    obtain ⟨lt, hlt, hteq⟩ := list_exists_submonoid_prod σ ρ t
      fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)
    exact ⟨w :: lt, .cons hw hlt, by simp [hweq, hteq]⟩

private noncomputable def analyticVal {A : Type*} [ResiduatedLattice A] {B : Set A} {V : Type*}
    (C : FrameClause V)
    (xs : ∀ i : Fin C.succedent.length, Fin (C.succedent.get i).1.length → Submonoid.closure B)
    (z : Fin C.succedent.length → Submonoid.closure B × B × Submonoid.closure B) (v : V) : A := by
  classical
  exact if hv : ∃ (i : Fin C.succedent.length) (k : Fin (C.succedent.get i).1.length),
      (C.succedent.get i).1.get k = v then
    (xs hv.choose hv.choose_spec.choose : A)
  else if hr : ∃ i : Fin C.succedent.length, (C.succedent.get i).2 = some v then
    ldiv ((z hr.choose).1 : A) (rdiv ((z hr.choose).2.1 : A) ((z hr.choose).2.2 : A))
  else 1

private theorem analyticVal_lhs {A : Type*} [ResiduatedLattice A] {B : Set A} {V : Type*}
    {C : FrameClause V} (hana : C.IsAnalytic)
    (xs : ∀ i : Fin C.succedent.length, Fin (C.succedent.get i).1.length → Submonoid.closure B)
    (z : Fin C.succedent.length → Submonoid.closure B × B × Submonoid.closure B)
    (i : Fin C.succedent.length) (k : Fin (C.succedent.get i).1.length) :
    analyticVal C xs z ((C.succedent.get i).1.get k) = (xs i k : A) := by
  classical
  have hnodup_lhs : C.lhsVars.Nodup := (List.nodup_append.mp hana.1).1
  have hex : ∃ (i' : Fin C.succedent.length) (k' : Fin (C.succedent.get i').1.length),
      (C.succedent.get i').1.get k' = (C.succedent.get i).1.get k := ⟨i, k, rfl⟩
  simp only [analyticVal, hex, ↓reduceDIte]
  obtain ⟨hi, hk⟩ := nodup_flatMap_eq_index hnodup_lhs hex.choose_spec.choose_spec
  have haux : ∀ (i' : Fin C.succedent.length) (k' : Fin (C.succedent.get i').1.length),
      i' = i → k'.val = k.val → (xs i' k' : A) = (xs i k : A) := by
    rintro i' k' rfl hk'
    exact congrArg (fun j ↦ (xs i' j : A)) (Fin.ext hk')
  exact haux hex.choose hex.choose_spec.choose hi hk

private theorem analyticVal_rhs {A : Type*} [ResiduatedLattice A] {B : Set A} {V : Type*}
    {C : FrameClause V} (hana : C.IsAnalytic)
    (xs : ∀ i : Fin C.succedent.length, Fin (C.succedent.get i).1.length → Submonoid.closure B)
    (z : Fin C.succedent.length → Submonoid.closure B × B × Submonoid.closure B)
    (i : Fin C.succedent.length) (v : V) (hv : (C.succedent.get i).2 = some v) :
    analyticVal C xs z v = ldiv ((z i).1 : A) (rdiv ((z i).2.1 : A) ((z i).2.2 : A)) := by
  classical
  have hnodup_rhs : C.rhsVars.Nodup := (List.nodup_append.mp hana.1).2.1
  have hdisj : ∀ u ∈ C.lhsVars, u ∉ C.rhsVars := fun u hu hr ↦
    (List.nodup_append.mp hana.1).2.2 u hu u hr rfl
  have hvr : v ∈ C.rhsVars := List.mem_filterMap.mpr ⟨C.succedent.get i, List.get_mem _ _, hv⟩
  have hnhex : ¬ ∃ (i' : Fin C.succedent.length) (k' : Fin (C.succedent.get i').1.length),
      (C.succedent.get i').1.get k' = v := by
    rintro ⟨i', k', heq⟩
    have hvl : v ∈ C.lhsVars := List.mem_flatMap.mpr
      ⟨C.succedent.get i', List.get_mem _ _, heq ▸ List.get_mem _ _⟩
    exact hdisj v hvl hvr
  have hrex : ∃ i' : Fin C.succedent.length, (C.succedent.get i').2 = some v := ⟨i, hv⟩
  simp only [analyticVal, hnhex, ↓reduceDIte, hrex]
  rw [nodup_filterMap_eq_index hnodup_rhs hrex.choose_spec hv]

private theorem evalWord_analyticVal {A : Type*} [ResiduatedLattice A] {B : Set A} {V : Type*}
    {C : FrameClause V} (hana : C.IsAnalytic)
    (xs : ∀ i : Fin C.succedent.length, Fin (C.succedent.get i).1.length → Submonoid.closure B)
    (z : Fin C.succedent.length → Submonoid.closure B × B × Submonoid.closure B)
    (i : Fin C.succedent.length) :
    FrameClause.evalWord (analyticVal C xs z) (C.succedent.get i).1 =
      ((List.ofFn (xs i)).prod : A) := by
  rw [FrameClause.evalWord_def, coe_ofFn_prod]
  congr 1
  apply List.ext_get (by simp)
  intro k h1 h2
  have hk : k < (C.succedent.get i).1.length := by simpa using h1
  simpa [List.get_eq_getElem] using analyticVal_lhs hana xs z i ⟨k, hk⟩

private theorem antecedent_submonoid_prod {A : Type*} [ResiduatedLattice A] {B : Set A}
    {V : Type*} {C : FrameClause V} (hana : C.IsAnalytic)
    (σ : V → (Frame.ofSubset A B).GaloisAlgebra)
    (xs : ∀ i : Fin C.succedent.length, Fin (C.succedent.get i).1.length → Submonoid.closure B)
    (z : Fin C.succedent.length → Submonoid.closure B × B × Submonoid.closure B)
    (hxs : ∀ i k, xs i k ∈ σ ((C.succedent.get i).1.get k))
    {a : List V × Option V} (ha : a ∈ C.antecedent) :
    ∃ ls : List (Submonoid.closure B),
      ls.prod ∈ FrameClause.evalWord σ a.1 ∧
      (ls.prod : A) = FrameClause.evalWord (analyticVal C xs z) a.1 := by
  have hwa_ex : ∀ v ∈ a.1,
      ∃ w : Submonoid.closure B, w ∈ σ v ∧ (w : A) = analyticVal C xs z v := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := List.mem_flatMap.mp ((hana.2 a ha).1 v hv)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hvs
    exact ⟨xs i k, hxs i k, (analyticVal_lhs hana xs z i k).symm⟩
  obtain ⟨ls, hls, hprod_ls⟩ := list_exists_submonoid_prod σ (analyticVal C xs z) a.1 hwa_ex
  exact ⟨ls, mem_list_prod_of_forall₂ hls, hprod_ls⟩

/-- Algebraic preservation of any analytic clause in the Galois algebra of
`PointedFrame.ofSubset A B h0`. -/
theorem PointedFrame.ofSubset_holdsClause_of_analytic {A : Type*}
    [PaperLib.PointedResiduatedLattice A] (B : Set A)
    (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) {V : Type*}
    {C : FrameClause V} (hana : C.IsAnalytic) (hA : C.HoldsInPointed A) :
    C.HoldsInPointed (PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra := by
  classical
  let PF := PointedFrame.ofSubset A B h0
  let F := PF.toFrame
  intro σ hant
  by_contra hnone
  push Not at hnone
  -- Step 1: extract failing witnesses `(xs i, z i)` for every succedent atom `sᵢ`.
  have hfail : ∀ i : Fin C.succedent.length,
      ∃ (xs : Fin (C.succedent.get i).1.length → Submonoid.closure B)
        (z : Submonoid.closure B × B × Submonoid.closure B),
        (∀ k, xs k ∈ σ ((C.succedent.get i).1.get k)) ∧
        (∀ w : Submonoid.closure B,
          w ∈ (C.succedent.get i).2.elim
            (PaperLib.PointedResiduatedLattice.zeroPt : F.GaloisAlgebra) σ →
          F.rel w z) ∧
        ((C.succedent.get i).2 = none → z = PF.zeroElem) ∧
        ¬ F.rel (List.ofFn xs).prod z := by
    intro i
    set s := C.succedent.get i
    have hns : ¬ (FrameClause.evalWord σ s.1 ≤
        s.2.elim (PaperLib.PointedResiduatedLattice.zeroPt : F.GaloisAlgebra) σ) :=
      hnone s (List.get_mem _ _)
    cases h2 : s.2 with
    | none =>
      rw [h2, Option.elim_none] at hns
      obtain ⟨xs, z', hxs, hz', hnrel⟩ := extract_succedent_witness σ s.1
        (PaperLib.PointedResiduatedLattice.zeroPt : F.GaloisAlgebra) hns
      refine ⟨xs, PF.zeroElem, hxs, ?_, fun _ ↦ rfl, ?_⟩
      · intro w hw
        rw [Option.elim_none, PointedFrame.mem_zeroPt_iff] at hw
        exact hw
      · intro hrel0
        have hmem0 : (List.ofFn xs).prod ∈
            (PaperLib.PointedResiduatedLattice.zeroPt : F.GaloisAlgebra) :=
          (PointedFrame.mem_zeroPt_iff PF).mpr hrel0
        exact hnrel ((Frame.mem_rightPolar_iff _).mp hz' _ hmem0)
    | some v =>
      rw [h2, Option.elim_some] at hns
      obtain ⟨xs, z, hxs, hz, hnrel⟩ := extract_succedent_witness σ s.1 (σ v) hns
      refine ⟨xs, z, hxs, ?_, fun h ↦ by simp at h, hnrel⟩
      intro w hw
      rw [Option.elim_some] at hw
      exact (Frame.mem_rightPolar_iff _).mp hz w hw
  choose xs z hxs hz hz_none hnrel using hfail
  -- Step 2: check that the combined valuation `ρ = analyticVal C xs z` satisfies all antecedents.
  let ρ := analyticVal C xs z
  have hA_ant : ∀ a ∈ C.antecedent, FrameClause.evalAtomPointed ρ a := by
    intro a ha
    obtain ⟨ls, hmem_lhs, hprod_ls⟩ := antecedent_submonoid_prod hana σ xs z hxs ha
    have hmem_rhs : ls.prod ∈
        a.2.elim (PaperLib.PointedResiduatedLattice.zeroPt : F.GaloisAlgebra) σ :=
      hant a ha hmem_lhs
    rw [FrameClause.evalAtomPointed_iff, ← hprod_ls]
    cases h2 : a.2 with
    | none =>
      rw [h2, Option.elim_none] at hmem_rhs
      rw [PointedFrame.mem_zeroPt_iff, PointedFrame.ofSubset_toFrame,
        PointedFrame.ofSubset_zeroElem, Frame.ofSubset_rel_iff] at hmem_rhs
      simpa using hmem_rhs
    | some v =>
      rw [h2, Option.elim_some] at hmem_rhs
      have hvr : v ∈ C.rhsVars := (hana.2 a ha).2 v h2
      obtain ⟨s, hs, hvs⟩ := List.mem_filterMap.mp hvr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
      simp only [Option.elim_some, ρ]
      rw [analyticVal_rhs hana xs z i v hvs, le_ldiv_iff, le_rdiv_iff]
      have hzi := hz i ls.prod (by rw [hvs, Option.elim_some]; exact hmem_rhs)
      simpa [F, PF, Frame.ofSubset_rel_iff] using hzi
  -- Step 3: apply `hA ρ` to obtain a satisfied succedent atom, contradicting `hnrel i`.
  obtain ⟨s, hs, hsat⟩ := hA ρ hA_ant
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  rw [FrameClause.evalAtomPointed_iff, evalWord_analyticVal hana xs z i] at hsat
  cases h2 : (C.succedent.get i).2 with
  | none =>
    rw [h2, Option.elim_none] at hsat
    apply hnrel i
    rw [hz_none i h2]
    simpa [F, PF, Frame.ofSubset_rel_iff] using hsat
  | some v =>
    simp only [h2, Option.elim_some, ρ] at hsat
    rw [analyticVal_rhs hana xs z i v h2, le_ldiv_iff, le_rdiv_iff] at hsat
    exact hnrel i ((Frame.ofSubset_rel_iff B _ _).mpr hsat)

/-- Algebraic preservation of any `0`-free analytic clause in the Galois algebra of
`Frame.ofSubset A B` (without requiring a pointed constant `zeroPt`). -/
theorem Frame.ofSubset_holdsClause_of_analytic {A : Type*} [ResiduatedLattice A] (B : Set A)
    {V : Type*} {C : FrameClause V} (hana : C.IsAnalytic) (hzf : C.IsZeroFree)
    (hA : C.HoldsInRL A) :
    C.HoldsInRL (Frame.ofSubset A B).GaloisAlgebra := by
  classical
  let F := Frame.ofSubset A B
  intro σ hant
  by_contra hnone
  push Not at hnone
  -- Step 1: extract failing witnesses `(xs i, v_s i, z i)` for every `0`-free succedent atom.
  have hfail : ∀ i : Fin C.succedent.length,
      ∃ (xs : Fin (C.succedent.get i).1.length → Submonoid.closure B)
        (v : V) (z : Submonoid.closure B × B × Submonoid.closure B),
        (C.succedent.get i).2 = some v ∧
        (∀ k, xs k ∈ σ ((C.succedent.get i).1.get k)) ∧
        z ∈ F.rightPolar (σ v : Set _) ∧
        ¬ F.rel (List.ofFn xs).prod z := by
    intro i
    set s := C.succedent.get i
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hzf.2 s (List.get_mem _ _))
    have hns : ¬ (FrameClause.evalWord σ s.1 ≤ σ v) := fun hle ↦
      hnone s (List.get_mem _ _) ⟨v, hv, hle⟩
    obtain ⟨xs, z, hxs, hz, hnrel⟩ := extract_succedent_witness σ s.1 (σ v) hns
    exact ⟨xs, v, z, hv, hxs, hz, hnrel⟩
  choose xs v_s z hv_s hxs hz hnrel using hfail
  -- Step 2: check that `ρ = analyticVal C xs z` satisfies all antecedent atoms in `A`.
  let ρ := analyticVal C xs z
  have hA_ant : ∀ a ∈ C.antecedent, FrameClause.evalAtomRL ρ a := by
    intro a ha
    obtain ⟨v, hv, hle_σ⟩ := hant a ha
    obtain ⟨ls, hmem_lhs, hprod_ls⟩ := antecedent_submonoid_prod hana σ xs z hxs ha
    have hmem_rhs : ls.prod ∈ σ v := hle_σ hmem_lhs
    have hvr : v ∈ C.rhsVars := (hana.2 a ha).2 v hv
    obtain ⟨s, hs, hvs⟩ := List.mem_filterMap.mp hvr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
    refine ⟨v, hv, ?_⟩
    dsimp only [ρ]
    rw [← hprod_ls, analyticVal_rhs hana xs z i v hvs, le_ldiv_iff, le_rdiv_iff]
    have hv_eq : v_s i = v := Option.some.inj ((hv_s i).symm.trans hvs)
    have hrel : F.rel ls.prod (z i) :=
      (Frame.mem_rightPolar_iff _).mp (hv_eq ▸ hz i) ls.prod hmem_rhs
    exact (Frame.ofSubset_rel_iff B ls.prod (z i)).mp hrel
  -- Step 3: apply `hA ρ` to obtain a satisfied succedent atom, contradicting `hnrel i`.
  obtain ⟨s, hs, v, hv, hsat⟩ := hA ρ hA_ant
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  dsimp only [ρ] at hsat
  rw [evalWord_analyticVal hana xs z i, analyticVal_rhs hana xs z i v hv, le_ldiv_iff,
    le_rdiv_iff] at hsat
  exact hnrel i ((Frame.ofSubset_rel_iff B _ _).mpr hsat)

/-- Negative witness: the clause `x * x ≤ x` (`x² ≤ x`) is not analytic because `x`
occurs twice on the left-hand side of the succedent. -/
theorem not_isAnalytic_contractionClause :
    ¬ ({ antecedent := [], succedent := [([0, 0], some 0)] } : FrameClause ℕ).IsAnalytic := by
  simp [FrameClause.IsAnalytic, FrameClause.lhsVars, FrameClause.rhsVars]

/-- Positive witness: the mingle clause `x * y ≤ x ∨ x * y ≤ y` (linearized as
`x * y ≤ u ∨ z * w ≤ v` or simple `x ≤ y ∨ z ≤ w`) is analytic. -/
theorem isAnalytic_mingleClause :
    ({ antecedent := [], succedent := [([0, 1], some 2), ([3, 4], some 5)] } :
      FrameClause ℕ).IsAnalytic := by
  simp [FrameClause.IsAnalytic, FrameClause.lhsVars, FrameClause.rhsVars]

end ClausePreservation

end ResiduatedLattice
