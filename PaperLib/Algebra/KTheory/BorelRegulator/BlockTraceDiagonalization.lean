/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Partition Diagonalization of Iterated Alternating Trace Wedges

Building on `PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness`, this module
develops block-diagonal embeddings `embedMatBlock` and `blockTuple` for cycle-staircase tuples and
proves the unified block-partition diagonalization theorem `blockDiagonal_iterAltWedge`: evaluating
an iterated alternating trace wedge along a strictly increasing block partition `L'` on a
cycle-staircase block tuple along `L` vanishes whenever `L' ≠ L` and equals the product of the
individual block trace evaluations when `L' = L`.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
open PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.BlockTraceDiagonalization

/-- Sum of block sizes in a list of matrix block dimensions (`\label{def:br-btd-block}`). -/
@[expose] def listSum : List ℕ → ℕ
  | [] => 0
  | j :: rest => j + listSum rest

@[simp] theorem listSum_nil : listSum [] = 0 := rfl

@[simp] theorem listSum_cons (j : ℕ) (rest : List ℕ) :
    listSum (j :: rest) = j + listSum rest := rfl

/-- Block embedding of a $j \times j$ matrix into rows/columns `[off, off + j)` of an $N \times N$
matrix (`\label{def:br-btd-block}`). -/
@[expose] def embedMatBlock {K : Type*} [CommRing K] {j N : ℕ} (off : ℕ) (_hoff : off + j ≤ N)
    (M : Matrix (Fin j) (Fin j) K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun x y ↦
    if hx : off ≤ x.1 ∧ x.1 < off + j then
      if hy : off ≤ y.1 ∧ y.1 < off + j then M ⟨x.1 - off, by omega⟩ ⟨y.1 - off, by omega⟩
      else 0
    else 0

private theorem sum_dite_block {K : Type*} [AddCommMonoid K] {j N : ℕ}
    (off : ℕ) (hoff : off + j ≤ N) (f : Fin j → K) :
    (∑ z : Fin N, if h : off ≤ z.1 ∧ z.1 < off + j then f ⟨z.1 - off, by omega⟩ else 0) =
      ∑ w : Fin j, f w := by
  have hmem : ∀ z : Fin N, (if h : off ≤ z.1 ∧ z.1 < off + j then
      f ⟨z.1 - off, by omega⟩ else 0) ≠ 0 → off ≤ z.1 ∧ z.1 < off + j := fun z hz ↦
    by_contra fun h ↦ by simp only [h, ↓reduceDIte] at hz; exact hz rfl
  refine Finset.sum_bij_ne_zero (fun z _ hz ↦ ⟨z.1 - off, by have := hmem z hz; omega⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun z₁ _ hz₁ z₂ _ hz₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; dsimp only at hv
      have h1 := hmem z₁ hz₁; have h2 := hmem z₂ hz₂; omega))
    (fun w _ hw ↦ ⟨⟨off + w.1, by omega⟩, Finset.mem_univ _, by
      have h : off ≤ (⟨off + w.1, by omega⟩ : Fin N).1 ∧
          (⟨off + w.1, by omega⟩ : Fin N).1 < off + j := by dsimp only; omega
      simp only [h]; simpa using hw, Fin.ext (by simp)⟩)
    (fun z _ hz ↦ by have h := hmem z hz; simp [h])

theorem embedMatBlock_mul_same {K : Type*} [CommRing K] {j N : ℕ} (off : ℕ) (hoff : off + j ≤ N)
    (A B : Matrix (Fin j) (Fin j) K) :
    embedMatBlock off hoff A * embedMatBlock off hoff B = embedMatBlock off hoff (A * B) := by
  ext x y; simp only [Matrix.mul_apply, embedMatBlock, Matrix.of_apply]
  by_cases hx : off ≤ x.1 ∧ x.1 < off + j
  · by_cases hy : off ≤ y.1 ∧ y.1 < off + j
    · simp only [hx, hy]
      trans (∑ z : Fin N, if hz : off ≤ z.1 ∧ z.1 < off + j then
        A ⟨x.1 - off, by omega⟩ ⟨z.1 - off, by omega⟩ *
          B ⟨z.1 - off, by omega⟩ ⟨y.1 - off, by omega⟩ else 0)
      · exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp_all
      · exact sum_dite_block off hoff fun w ↦
          A ⟨x.1 - off, by omega⟩ w * B w ⟨y.1 - off, by omega⟩
    · simp only [hx, hy, ↓reduceDIte]
      exact Finset.sum_eq_zero fun z _ ↦ by split_ifs <;> simp_all
  · simp only [hx, ↓reduceDIte]
    exact Finset.sum_eq_zero fun z _ ↦ by split_ifs <;> simp_all

theorem embedMatBlock_trace {K : Type*} [CommRing K] {j N : ℕ} (off : ℕ) (hoff : off + j ≤ N)
    (A : Matrix (Fin j) (Fin j) K) : (embedMatBlock off hoff A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, embedMatBlock, Matrix.of_apply]
  trans (∑ z : Fin N, if h : off ≤ z.1 ∧ z.1 < off + j then
    A ⟨z.1 - off, by omega⟩ ⟨z.1 - off, by omega⟩ else 0)
  · exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> rfl
  · exact sum_dite_block off hoff fun w ↦ A w w

private theorem embedMatBlock_comp {K : Type*} [CommRing K] {j M N : ℕ}
    (off₁ off₂ : ℕ) (h₁ : off₁ + M ≤ N) (h₂ : off₂ + j ≤ M) (A : Matrix (Fin j) (Fin j) K) :
    embedMatBlock off₁ h₁ (embedMatBlock off₂ h₂ A) =
      embedMatBlock (off₁ + off₂) (by omega) A := by
  ext x y; simp only [embedMatBlock, Matrix.of_apply]
  by_cases hx : off₁ + off₂ ≤ x.1 ∧ x.1 < off₁ + off₂ + j
  · by_cases hy : off₁ + off₂ ≤ y.1 ∧ y.1 < off₁ + off₂ + j
    · have hx1 : off₁ ≤ x.1 ∧ x.1 < off₁ + M := by omega
      have hy1 : off₁ ≤ y.1 ∧ y.1 < off₁ + M := by omega
      have hx2 : off₂ ≤ x.1 - off₁ ∧ x.1 - off₁ < off₂ + j := by omega
      have hy2 : off₂ ≤ y.1 - off₁ ∧ y.1 - off₁ < off₂ + j := by omega
      simp only [hx, hy, hx1, hy1, hx2, hy2]
      exact congrArg₂ A (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · simp only [hx, hy, ↓reduceDIte]; split_ifs <;> first | rfl | omega
  · simp only [hx, ↓reduceDIte]; split_ifs <;> first | rfl | omega

theorem embedMatBlock_transpose {K : Type*} [CommRing K] {j N : ℕ} (off : ℕ) (hoff : off + j ≤ N)
    (A : Matrix (Fin j) (Fin j) K) :
    (embedMatBlock off hoff A)ᵀ = embedMatBlock off hoff Aᵀ := by
  ext x y; simp only [Matrix.transpose_apply, embedMatBlock, Matrix.of_apply]
  split_ifs <;> rfl

theorem alternatingTraceForm_embedMatBlock {K : Type*} [CommRing K] {j N d : ℕ} (hd : 1 ≤ d)
    (off : ℕ) (hoff : off + j ≤ N) (X : Fin d → Matrix (Fin j) (Fin j) K) :
    alternatingTraceForm K N d (fun t ↦ embedMatBlock off hoff (X t)) =
      alternatingTraceForm K j d X := by
  rw [alternatingTraceForm_apply, alternatingTraceForm_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  have hprod : ∀ (n : ℕ) (hn : 1 ≤ n) (Y : Fin n → Matrix (Fin j) (Fin j) K),
      orderedMatrixProd K N n (fun t ↦ embedMatBlock off hoff (Y t)) =
        embedMatBlock off hoff (orderedMatrixProd K j n Y) := by
    intro n hn Y; induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp
      · rw [orderedMatrixProd_succ, orderedMatrixProd_succ, ih hnpos, embedMatBlock_mul_same]
  rw [show (fun t ↦ embedMatBlock off hoff (X t)) ∘ σ =
      fun t ↦ embedMatBlock off hoff ((X ∘ σ) t) from rfl, hprod d hd, embedMatBlock_trace]

private theorem alternatingTraceForm_comm_eq_zero {K : Type*} [Field K] [CharZero K] {N d : ℕ}
    (hd : 2 ≤ d) (X : Fin d → Matrix (Fin N) (Fin N) K)
    (hdiag : ∀ t x y, X t x y ≠ 0 → x = y) :
    alternatingTraceForm K N d X = 0 := by
  have hlist : ∀ (n : ℕ) (Z : Fin n → Matrix (Fin N) (Fin N) K),
      (∀ t x y, Z t x y ≠ 0 → x = y) → ∀ x y, orderedMatrixProd K N n Z x y =
        if x = y then ∏ t : Fin n, Z t x x else 0 := by
    intro n; induction n with
    | zero => intro _ _ x y; simp [Matrix.one_apply]
    | succ n ih =>
      intro Z hZ x y; rw [orderedMatrixProd_succ, Matrix.mul_apply, Fin.prod_univ_succ]
      by_cases hxy : x = y
      · subst hxy; rw [Finset.sum_eq_single x]
        · simp only [ih (fun i ↦ Z i.succ) (fun i ↦ hZ i.succ), ↓reduceIte]
        · intro z _ hzx
          rw [show Z 0 x z = 0 from by_contra fun h ↦ hzx (hZ 0 x z h).symm, zero_mul]
        · intro habs; exact False.elim (habs (Finset.mem_univ x))
      · simp only [hxy, ↓reduceIte]; refine Finset.sum_eq_zero fun z _ ↦ ?_
        by_cases hxz : x = z
        · subst hxz
          simp only [ih (fun i ↦ Z i.succ) (fun i ↦ hZ i.succ), hxy, ↓reduceIte, mul_zero]
        · rw [show Z 0 x z = 0 from by_contra fun h ↦ hxz (hZ 0 x z h), zero_mul]
  have hprod_perm : ∀ σ : Equiv.Perm (Fin d),
      orderedMatrixProd K N d (X ∘ σ) = orderedMatrixProd K N d X := fun σ ↦ by
    ext x y; rw [hlist d (X ∘ σ) (fun t ↦ hdiag _), hlist d X hdiag]
    split_ifs
    · exact Equiv.prod_comp σ (fun t ↦ X t x x)
    · rfl
  let sw : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hsw : Equiv.Perm.sign sw = -1 :=
    Equiv.Perm.sign_swap (show (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ from by simp [Fin.ext_iff])
  have hneg : alternatingTraceForm K N d X = -alternatingTraceForm K N d X := by
    rw [alternatingTraceForm_apply, ← Finset.sum_neg_distrib]
    rw [← Equiv.sum_comp (Equiv.mulRight sw)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Equiv.coe_mulRight, map_mul, hsw, hprod_perm, Units.smul_def, mul_neg, mul_one,
      Units.val_neg, neg_smul]
  have h2 : (2 : K) * alternatingTraceForm K N d X = 0 := by
    calc (2 : K) * alternatingTraceForm K N d X
        = alternatingTraceForm K N d X + alternatingTraceForm K N d X := two_mul _
      _ = -alternatingTraceForm K N d X + alternatingTraceForm K N d X := congrArg (· + _) hneg
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem orderedMatrixProd_trace_eq_cycle_sum {K : Type*} [CommRing K] {N d : ℕ} (hd : 1 ≤ d)
    (Y : Fin d → Matrix (Fin N) (Fin N) K) :
    Matrix.trace (orderedMatrixProd K N d Y) =
      ∑ f : Fin d → Fin N, ∏ t : Fin d, Y t (f t) (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
  have hgen : ∀ (n : ℕ) (Z : Fin (n + 1) → Matrix (Fin N) (Fin N) K) (x y : Fin N),
      orderedMatrixProd K N (n + 1) Z x y = ∑ g : Fin n → Fin N,
        ∏ t : Fin (n + 1),
          Z t (Fin.cons (α := fun _ ↦ Fin N) x g t) (Fin.snoc (α := fun _ ↦ Fin N) g y t) := by
    intro n; induction n with
    | zero =>
      intro Z x y; rw [orderedMatrixProd_one, Fintype.sum_unique, Fin.prod_univ_one]
      simp [Fin.cons, Fin.snoc]
    | succ n ih =>
      intro Z x y; rw [orderedMatrixProd_succ, Matrix.mul_apply]
      let eC : Fin N × (Fin n → Fin N) ≃ (Fin (n + 1) → Fin N) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun g ↦ (g 0, Fin.tail g),
          fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext; simp), fun g ↦ Fin.cons_self_tail g⟩
      rw [← eC.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ih (fun i ↦ Z i.succ) z y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      change Z 0 x z * _ = ∏ t : Fin (n + 2),
        Z t (Fin.cons (α := fun _ ↦ Fin N) x (Fin.cons z g') t)
          (Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y t)
      rw [Fin.prod_univ_succ (f := fun t : Fin (n + 2) ↦
        Z t (Fin.cons (α := fun _ ↦ Fin N) x (Fin.cons z g') t)
          (Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y t))]
      refine congrArg₂ (· * ·) ?_ ?_
      · have h0 : Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y 0 = z := by simp [Fin.snoc]
        rw [Fin.cons_zero, h0]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        have h1 : Fin.cons (α := fun _ ↦ Fin N) x (Fin.cons z g') s.succ =
            Fin.cons (α := fun _ ↦ Fin N) z g' s := Fin.cons_succ _ _ _
        have h2 : Fin.snoc (α := fun _ ↦ Fin N) (Fin.cons z g') y s.succ =
            Fin.snoc (α := fun _ ↦ Fin N) g' y s := by
          simp only [Fin.snoc]; split_ifs with h1 h2
          · simp only [cast_eq, show s.succ.castLT h1 = (s.castLT h2).succ from Fin.ext rfl,
              Fin.cons_succ]
          · simp only [Fin.val_succ] at h1; omega
          · simp only [Fin.val_succ] at h1; omega
          · rfl
        rw [h1, h2]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Matrix.trace]; simp only [Matrix.diag_apply, hgen n Y]
  let eC : Fin N × (Fin n → Fin N) ≃ (Fin (n + 1) → Fin N) :=
    ⟨fun p ↦ Fin.cons p.1 p.2, fun g ↦ (g 0, Fin.tail g),
      fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext; simp), fun g ↦ Fin.cons_self_tail g⟩
  let F : Fin N × (Fin n → Fin N) → K := fun p ↦
    ∏ t : Fin (n + 1), Y t (Fin.cons (α := fun _ ↦ Fin N) p.1 p.2 t)
      (Fin.snoc (α := fun _ ↦ Fin N) p.2 p.1 t)
  calc ∑ i : Fin N, ∑ g : Fin n → Fin N, F (i, g)
      = ∑ p : Fin N × (Fin n → Fin N), F p := (Fintype.sum_prod_type F).symm
    _ = ∑ f : Fin (n + 1) → Fin N, F (eC.symm f) := (eC.symm.sum_comp F).symm
    _ = ∑ f : Fin (n + 1) → Fin N,
          ∏ t : Fin (n + 1), Y t (f t) (f ⟨(t.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩) := by
      refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
      have hc : Fin.cons (α := fun _ ↦ Fin N) (f 0) (Fin.tail f) t = f t :=
        congrFun (Fin.cons_self_tail f) t
      have hs : Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail f) (f 0) t =
          f ⟨(t.1 + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ := by
        simp only [Fin.snoc]; split_ifs with ht
        · simp only [cast_eq, Fin.tail]; congr 1; ext
          simp [Nat.mod_eq_of_lt (by omega : t.1 + 1 < n + 1)]
        · congr 1; ext; simp [show t.1 + 1 = n + 1 by omega]
      change Y t (Fin.cons (α := fun _ ↦ Fin N) (f 0) (Fin.tail f) t)
          (Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail f) (f 0) t) = _
      rw [hc, hs]

/-- Assemble a block-diagonal tuple of matrices on `Fin N` from a list `L` of block sizes
`j_a ≥ 2` with `listSum L ≤ N` and single-block tuples `B a` (`\label{def:br-btd-block}`). -/
@[expose] def blockTuple {K : Type*} [CommRing K] :
    ∀ {N : ℕ} (L : List ℕ), (∀ j ∈ L, 2 ≤ j) → listSum L ≤ N →
      (∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K) →
      Fin (listDeg (fun j ↦ 2 * j - 1) L) → Matrix (Fin N) (Fin N) K
  | _, [], _, _, _, t => Fin.elim0 t
  | N, j :: rest, hL2, hsum, B, t =>
    if ht : t.1 < 2 * j - 1 then
      let a0 : Fin (j :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
      have h0 : 0 + (j :: rest)[a0] ≤ N := by
        simp only [listSum_cons] at hsum; simp only [a0, Fin.getElem_fin, List.getElem_cons_zero]
        omega
      embedMatBlock 0 h0 (B a0 ⟨t.1, ht⟩)
    else
      have hsum_r : listSum rest ≤ N - j := by simp only [listSum_cons] at hsum; omega
      have hrest2 : ∀ k ∈ rest, 2 ≤ k := fun k hk ↦ hL2 k (List.mem_cons_of_mem _ hk)
      have ht' : t.1 - (2 * j - 1) < listDeg (fun j ↦ 2 * j - 1) rest := by
        have ht2 : t.1 < (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) rest := t.2
        omega
      embedMatBlock j (by simp only [listSum_cons] at hsum; omega)
        (blockTuple rest hrest2 hsum_r (fun a ↦ B a.succ) ⟨t.1 - (2 * j - 1), ht'⟩)

private def matOff (M : List ℕ) (a : ℕ) : ℕ := listSum (M.take a)

private def slotOff (M : List ℕ) (a : ℕ) : ℕ := listDeg (fun j ↦ 2 * j - 1) (M.take a)

private theorem matOff_zero (M : List ℕ) : matOff M 0 = 0 := rfl

private theorem matOff_succ_cons (j : ℕ) (rest : List ℕ) (a : ℕ) :
    matOff (j :: rest) (a + 1) = j + matOff rest a := rfl

private theorem slotOff_zero (M : List ℕ) : slotOff M 0 = 0 := rfl

private theorem slotOff_succ_cons (j : ℕ) (rest : List ℕ) (a : ℕ) :
    slotOff (j :: rest) (a + 1) = (2 * j - 1) + slotOff rest a := rfl

private theorem oddListDeg_nil : listDeg (fun j ↦ 2 * j - 1) [] = 0 := rfl

private theorem oddListDeg_cons (j : ℕ) (rest : List ℕ) :
    listDeg (fun j ↦ 2 * j - 1) (j :: rest) = (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) rest :=
  rfl

private theorem matOff_add_le (M : List ℕ) (a : Fin M.length) :
    matOff M a.1 + M[a] ≤ listSum M := by
  induction M with
  | nil => exact Fin.elim0 a
  | cons j rest ih =>
    rcases a with ⟨a, ha⟩; cases a with
    | zero => simp [matOff_zero, listSum_cons]
    | succ a =>
      have h := ih ⟨a, by simpa using ha⟩
      simp only [matOff_succ_cons, listSum_cons, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
      omega

private theorem slotOff_add_le (M : List ℕ) (a : Fin M.length) :
    slotOff M a.1 + (2 * M[a] - 1) ≤ listDeg (fun j ↦ 2 * j - 1) M := by
  induction M with
  | nil => exact Fin.elim0 a
  | cons j rest ih =>
    rcases a with ⟨a, ha⟩; cases a with
    | zero => simp [slotOff_zero, oddListDeg_cons]
    | succ a =>
      have h := ih ⟨a, by simpa using ha⟩
      simp only [slotOff_succ_cons, oddListDeg_cons, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢
      omega

private theorem slot_existsUnique (M : List ℕ) (t : Fin (listDeg (fun j ↦ 2 * j - 1) M)) :
    ∃! a : Fin M.length, slotOff M a.1 ≤ t.1 ∧ t.1 < slotOff M a.1 + (2 * M[a] - 1) := by
  induction M with
  | nil => exact Fin.elim0 t
  | cons j rest ih =>
    by_cases ht : t.1 < 2 * j - 1
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩,
        ⟨by simp [slotOff_zero], by simp [slotOff_zero, ht]⟩,
        fun ⟨a, ha⟩ ⟨h1, _⟩ ↦ ?_⟩
      cases a with
      | zero => rfl
      | succ a => simp only [slotOff_succ_cons] at h1; omega
    · have ht' : t.1 - (2 * j - 1) < listDeg (fun j ↦ 2 * j - 1) rest := by
        have ht2 : t.1 < (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) rest := t.2
        omega
      obtain ⟨a₀, ⟨h1, h2⟩, huniq⟩ := ih ⟨t.1 - (2 * j - 1), ht'⟩
      dsimp only at h1 h2
      refine ⟨a₀.succ,
        ⟨by simp only [Fin.val_succ, slotOff_succ_cons]; omega,
         by simp only [Fin.val_succ, slotOff_succ_cons, Fin.getElem_fin,
           List.getElem_cons_succ] at h1 h2 ⊢; omega⟩,
        fun ⟨a, ha⟩ ⟨ha1, ha2⟩ ↦ ?_⟩
      cases a with
      | zero => simp only [slotOff_zero, Fin.getElem_fin, List.getElem_cons_zero] at ha2; omega
      | succ a =>
        simp only [slotOff_succ_cons, Fin.getElem_fin, List.getElem_cons_succ] at ha1 ha2
        have hEq := huniq ⟨a, by simpa using ha⟩
          ⟨by dsimp only; omega, by simp only [Fin.getElem_fin]; omega⟩
        exact Fin.ext (congrArg (fun z : Fin rest.length ↦ z.1 + 1) hEq)

private theorem blockTuple_slot_eq {K : Type*} [CommRing K] {N : ℕ} (M : List ℕ)
    (hM2 : ∀ j ∈ M, 2 ≤ j) (hMs : listSum M ≤ N)
    (BM : ∀ a : Fin M.length, Fin (2 * M[a] - 1) → Matrix (Fin M[a]) (Fin M[a]) K)
    (a : Fin M.length) (s : Fin (2 * M[a] - 1)) :
    blockTuple M hM2 hMs BM ⟨slotOff M a.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le M a)⟩ =
      embedMatBlock (matOff M a.1) (le_trans (matOff_add_le M a) hMs) (BM a s) := by
  induction M generalizing N with
  | nil => exact Fin.elim0 a
  | cons j rest ih =>
    rcases a with ⟨a, ha⟩; cases a with
    | zero =>
      have hs : s.1 < 2 * j - 1 := s.2
      change blockTuple (j :: rest) hM2 hMs BM ⟨0 + s.1, _⟩ =
        embedMatBlock 0 _ (BM ⟨0, ha⟩ s)
      rw [blockTuple]
      have hs0 : 0 + s.1 < 2 * j - 1 := by omega
      simp only [hs0, ↓reduceDIte]
      congr 1; exact congrArg (BM ⟨0, ha⟩) (Fin.ext (Nat.zero_add s.1))
    | succ a =>
      have ha' : a < rest.length := by simpa using ha
      let a' : Fin rest.length := ⟨a, ha'⟩
      let aS : Fin (j :: rest).length := ⟨a + 1, ha⟩
      have hnot : ¬ (slotOff (j :: rest) (a + 1) + s.1 < 2 * j - 1) := by
        simp only [slotOff_succ_cons]; omega
      rw [blockTuple]; simp only [hnot, ↓reduceDIte]
      have hsub : slotOff (j :: rest) (a + 1) + s.1 - (2 * j - 1) = slotOff rest a + s.1 := by
        simp only [slotOff_succ_cons]; omega
      have hsum_r : listSum rest ≤ N - j := by simp only [listSum_cons] at hMs; omega
      have hs' : s.1 < 2 * rest[a'] - 1 := s.2
      have hrec := ih (fun k hk ↦ hM2 k (List.mem_cons_of_mem _ hk)) hsum_r (fun b ↦ BM b.succ)
        a' ⟨s.1, hs'⟩
      have hfin : (⟨slotOff (j :: rest) (a + 1) + s.1 - (2 * j - 1), by
          have hlt := lt_of_lt_of_le (by
              have : (j :: rest)[aS] = rest[a'] := rfl
              omega : slotOff (j :: rest) (a + 1) + s.1 <
                slotOff (j :: rest) (a + 1) + (2 * (j :: rest)[aS] - 1))
            (slotOff_add_le (j :: rest) aS)
          change slotOff (j :: rest) (a + 1) + s.1 <
            (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) rest at hlt
          omega⟩ : Fin (listDeg (fun j ↦ 2 * j - 1) rest)) =
          ⟨slotOff rest a'.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le rest a')⟩ :=
        Fin.ext hsub
      rw [hfin, hrec]
      exact embedMatBlock_comp j (matOff rest a) (by simp only [listSum_cons] at hMs; omega)
        (le_trans (matOff_add_le rest a') hsum_r) (BM a'.succ ⟨s.1, hs'⟩)

private theorem matOff_step (M : List ℕ) (a b : Fin M.length) (hlt : a.1 < b.1) :
    matOff M a.1 + M[a] ≤ matOff M b.1 := by
  induction M with
  | nil => exact Fin.elim0 a
  | cons j rest ih =>
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only at hlt
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => simp [matOff_zero, matOff_succ_cons]
      | succ a =>
        have h := ih ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ (by dsimp only; omega)
        simp only [matOff_succ_cons, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢; omega

private theorem matOff_disjoint (M : List ℕ) (a b : Fin M.length) (hab : a ≠ b) :
    matOff M a.1 + M[a] ≤ matOff M b.1 ∨ matOff M b.1 + M[b] ≤ matOff M a.1 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact Or.inl (matOff_step M a b h)
  · exact Or.inr (matOff_step M b a h)

private theorem slotOff_step (M : List ℕ) (a b : Fin M.length) (hlt : a.1 < b.1) :
    slotOff M a.1 + (2 * M[a] - 1) ≤ slotOff M b.1 := by
  induction M with
  | nil => exact Fin.elim0 a
  | cons j rest ih =>
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; dsimp only at hlt
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => simp [slotOff_zero, slotOff_succ_cons]
      | succ a =>
        have h := ih ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ (by dsimp only; omega)
        simp only [slotOff_succ_cons, Fin.getElem_fin, List.getElem_cons_succ] at h ⊢; omega

private theorem slotOff_disjoint (M : List ℕ) (b₁ b₂ : Fin M.length) (hne : b₁ ≠ b₂)
    (s₁ : Fin (2 * M[b₁] - 1)) (s₂ : Fin (2 * M[b₂] - 1)) :
    slotOff M b₁.1 + s₁.1 ≠ slotOff M b₂.1 + s₂.1 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := slotOff_step M b₁ b₂ h; omega
  · have := slotOff_step M b₂ b₁ h; omega

private theorem sum_oddDeg_eq_listDeg (M : List ℕ) :
    ∑ a : Fin M.length, (2 * M[a] - 1) = listDeg (fun j ↦ 2 * j - 1) M := by
  induction M with
  | nil => simp [oddListDeg_nil]
  | cons j r ih =>
    change ∑ a : Fin (r.length + 1), (2 * (j :: r)[a] - 1) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at ih ⊢
    rw [ih, oddListDeg_cons]

private theorem iterBlockProdML_odd_eq_prod {K : Type*} [CommRing K] {N : ℕ} (M : List ℕ)
    (w : Fin (listDeg (fun j ↦ 2 * j - 1) M) → Matrix (Fin N) (Fin N) K) :
    iterBlockProdML (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm K N (2 * j - 1)) M w =
      ∏ b : Fin M.length, alternatingTraceForm K N (2 * M[b] - 1)
        (fun s ↦ w ⟨slotOff M b.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le M b)⟩) := by
  induction M with
  | nil => rfl
  | cons j rest ih =>
    change alternatingTraceForm K N (2 * j - 1) (fun i ↦ w (Fin.castAdd _ i)) *
        iterBlockProdML (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm K N (2 * j - 1)) rest
          (fun k ↦ w (Fin.natAdd _ k)) =
      ∏ b : Fin (rest.length + 1), alternatingTraceForm K N (2 * (j :: rest)[b] - 1)
        (fun s ↦ w ⟨slotOff (j :: rest) b.1 + s.1, _⟩)
    rw [ih, Fin.prod_univ_succ]
    congr 1
    · congr 1; ext s; congr 1; apply Fin.ext; simp [slotOff_zero]
    · refine Finset.prod_congr rfl fun b _ ↦ congrArg _ (funext fun s ↦ congrArg w (Fin.ext ?_))
      simp [slotOff_succ_cons, Nat.add_assoc]

private theorem edge_parity_aux {m r v : ℕ} (hm : 2 ≤ m) (hr : r < m) (hv : v < m)
    {p q : Prop} [Decidable p] [Decidable q]
    (hp : p ↔ v = (r + 1) % m) (hq : q ↔ (v + 1) % m = (r + 1) % m) :
    ((if p then (1 : ℤ) else 0) - (if q then 1 else 0)) % 2 =
      if v = r ∨ v = (r + 1) % m then 1 else 0 := by
  have hmod_inj : (v + 1) % m = (r + 1) % m → v = r := fun h ↦ by
    by_cases h1 : v + 1 < m <;> by_cases h2 : r + 1 < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
    · rw [Nat.mod_eq_of_lt h1, show r + 1 = m by omega, Nat.mod_self] at h; omega
    · rw [show v + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · omega
  have hnext_ne : v ≠ (v + 1) % m := fun h ↦ by
    by_cases h1 : v + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [show v + 1 = m by omega, Nat.mod_self] at h; omega
  by_cases hc1 : v = (r + 1) % m
  · have hpt : p := hp.mpr hc1
    have hqf : ¬ q := fun hq' ↦ hnext_ne (hc1.trans (hq.mp hq').symm)
    simp only [hpt, hqf, hc1, ↓reduceIte, or_true]; decide
  · have hpf : ¬ p := fun hp' ↦ hc1 (hp.mp hp')
    by_cases hc2 : (v + 1) % m = (r + 1) % m
    · have hqt : q := hq.mpr hc2
      have hc3 : v = r := hmod_inj hc2
      simp only [hpf, hqt, hc3, ↓reduceIte, true_or]; decide
    · have hqf : ¬ q := fun hq' ↦ hc2 (hq.mp hq')
      have hc3 : v ≠ r := fun h ↦ hc2 (by rw [h])
      simp only [hpf, hqf, hc1, hc3, ↓reduceIte, or_self]; decide

private theorem cycleStaircase_term_parity {K : Type*} [Field K] {N q d : ℕ}
    (L : List ℕ) (hL2 : ∀ j ∈ L, 2 ≤ j) (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (hB : ∀ a : Fin L.length, IsCycleStaircase (hL2 L[a] (List.getElem_mem a.2)) (B a))
    (blkOf : Fin q → Fin L.length)
    (locOf : ∀ t : Fin q, Fin (2 * L[blkOf t] - 1))
    (V : Fin q → Matrix (Fin N) (Fin N) K)
    (hV_eq : ∀ t : Fin q, V t =
      embedMatBlock (matOff L (blkOf t).1) (le_trans (matOff_add_le L (blkOf t)) hsum)
        (B (blkOf t) (locOf t)))
    (hd : 2 ≤ d) (ι : Fin d → Fin q) (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin N)
    (a₀ : Fin L.length) (hsame_blk : ∀ t : Fin d, blkOf (ι t) = a₀)
    (hf_nz : ∀ t : Fin d, V (ι (σ t)) (f t)
      (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) ≠ 0)
    (hf_in : ∀ t : Fin d,
      (matOff L (blkOf (ι (σ t))).1 ≤ (f t).1 ∧
        (f t).1 < matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]) ∧
      (matOff L (blkOf (ι (σ t))).1 ≤ (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 ∧
        (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 <
          matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]))
    (r : Fin L[a₀]) (x : Fin N) (hx : x.1 = matOff L a₀.1 + (r.1 + 1) % L[a₀]) (t : Fin d) :
    ((if f t = x then (1 : ℤ) else 0) -
      (if f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ = x then 1 else 0)) % 2 =
      if (locOf (ι (σ t))).1 = r.1 ∨
        (locOf (ι (σ t))).1 = (r.1 + 1) % L[a₀] then 1 else 0 := by
  have hj_ge2 : 2 ≤ L[a₀] := hL2 L[a₀] (List.getElem_mem a₀.2)
  have h1 := (hf_in t).1; have h2 := (hf_in t).2
  have hnz : B (blkOf (ι (σ t))) (locOf (ι (σ t)))
      ⟨(f t).1 - matOff L (blkOf (ι (σ t))).1, by omega⟩
      ⟨(f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 - matOff L (blkOf (ι (σ t))).1, by omega⟩ ≠
      0 := by
    have h := hf_nz t; rw [hV_eq] at h
    simp only [embedMatBlock, Matrix.of_apply, h1, h2] at h; exact h
  have hba : blkOf (ι (σ t)) = a₀ := hsame_blk (σ t)
  have hLeq : L[blkOf (ι (σ t))] = L[a₀] := congrArg (fun a : Fin L.length ↦ L[a]) hba
  have hMoff : matOff L (blkOf (ι (σ t))).1 = matOff L a₀.1 :=
    congrArg (fun a : Fin L.length ↦ matOff L a.1) hba
  let nt : Fin d := ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
  change ((if f t = x then (1 : ℤ) else 0) - (if f nt = x then 1 else 0)) % 2 = _
  by_cases hloc : (locOf (ι (σ t))).1 < L[blkOf (ι (σ t))]
  · have hcs := (hB (blkOf (ι (σ t)))).1 (locOf (ι (σ t))) hloc _ _ hnz
    dsimp only at hcs
    have hmod_eq : ((locOf (ι (σ t))).1 + 1) % L[blkOf (ι (σ t))] =
        ((locOf (ι (σ t))).1 + 1) % L[a₀] := congrArg (((locOf (ι (σ t))).1 + 1) % ·) hLeq
    have hloc_eq : (locOf (ι (σ t))).1 < L[a₀] := by omega
    have hfx_iff : f t = x ↔ (f t).1 - matOff L a₀.1 = (r.1 + 1) % L[a₀] := by
      rw [Fin.ext_iff, hx]; omega
    have hfnx_iff : f nt = x ↔ (f nt).1 - matOff L a₀.1 = (r.1 + 1) % L[a₀] := by
      rw [Fin.ext_iff, hx]; dsimp only [nt]; omega
    rcases hcs with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · rw [hMoff] at he1 he2; rw [hmod_eq] at he2
      exact edge_parity_aux hj_ge2 r.2 hloc_eq
        (hfx_iff.trans (by rw [he1]))
        (hfnx_iff.trans (by rw [show nt = ⟨(t.1 + 1) % d, _⟩ from rfl, he2]))
    · rw [hMoff] at he1 he2; rw [hmod_eq] at he1
      have hpar := edge_parity_aux hj_ge2 r.2 hloc_eq
        (hfnx_iff.trans (by rw [show nt = ⟨(t.1 + 1) % d, _⟩ from rfl, he2]))
        (hfx_iff.trans (by rw [he1]))
      have hflip : ∀ a b : ℤ, (a - b) % 2 = (b - a) % 2 := fun a b ↦ by omega
      rw [hflip]; exact hpar
  · have hdiag := (hB (blkOf (ι (σ t)))).2 (locOf (ι (σ t))) (not_lt.mp hloc) _ _ hnz
    have hf_eq : f t = f nt := Fin.ext <| by
      have hv := congrArg Fin.val hdiag; dsimp only [nt] at hv ⊢; omega
    have hnot : ¬ ((locOf (ι (σ t))).1 = r.1 ∨ (locOf (ι (σ t))).1 = (r.1 + 1) % L[a₀]) := by
      have hlt1 := r.2; have hlt2 := Nat.mod_lt (r.1 + 1) (by omega : 0 < L[a₀]); omega
    rw [hf_eq, sub_self, Int.zero_emod]; simp only [hnot, ↓reduceIte]

private theorem cycleStaircase_edge_iff {K : Type*} [Field K] {N q d : ℕ}
    (L : List ℕ) (hL2 : ∀ j ∈ L, 2 ≤ j) (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (hB : ∀ a : Fin L.length, IsCycleStaircase (hL2 L[a] (List.getElem_mem a.2)) (B a))
    (blkOf : Fin q → Fin L.length)
    (hblkOf_spec : ∀ t : Fin q,
      slotOff L (blkOf t).1 ≤ t.1 ∧ t.1 < slotOff L (blkOf t).1 + (2 * L[blkOf t] - 1))
    (locOf : ∀ t : Fin q, Fin (2 * L[blkOf t] - 1))
    (hlocOf_val : ∀ t : Fin q, (locOf t).1 = t.1 - slotOff L (blkOf t).1)
    (V : Fin q → Matrix (Fin N) (Fin N) K)
    (hV_eq : ∀ t : Fin q, V t =
      embedMatBlock (matOff L (blkOf t).1) (le_trans (matOff_add_le L (blkOf t)) hsum)
        (B (blkOf t) (locOf t)))
    (hd : 2 ≤ d) (ι : Fin d → Fin q) (hι : Function.Injective ι)
    (σ : Equiv.Perm (Fin d)) (f : Fin d → Fin N) (a₀ : Fin L.length)
    (hsame_blk : ∀ t : Fin d, blkOf (ι t) = a₀)
    (hf_nz : ∀ t : Fin d, V (ι (σ t)) (f t)
      (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) ≠ 0)
    (hf_in : ∀ t : Fin d,
      (matOff L (blkOf (ι (σ t))).1 ≤ (f t).1 ∧
        (f t).1 < matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]) ∧
      (matOff L (blkOf (ι (σ t))).1 ≤ (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 ∧
        (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 <
          matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]))
    (r : Fin L[a₀]) :
    (∃ t : Fin d, (locOf (ι t)).1 = r.1) ↔
      (∃ t : Fin d, (locOf (ι t)).1 = (r.1 + 1) % L[a₀]) := by
  have hj_ge2 : 2 ≤ L[a₀] := hL2 L[a₀] (List.getElem_mem a₀.2)
  let next (t : Fin d) : Fin d := ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnext_bij : Function.Bijective next :=
    (Fintype.bijective_iff_injective_and_card next).mpr
    ⟨fun t₁ t₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp [next] at hv
      by_cases h1 : t₁.1 + 1 < d <;> by_cases h2 : t₂.1 + 1 < d
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt h1, show t₂.1 + 1 = d by omega, Nat.mod_self] at hv; omega
      · rw [show t₁.1 + 1 = d by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
      · exact Fin.ext (by omega), rfl⟩
  have hne_r : r.1 ≠ (r.1 + 1) % L[a₀] := fun h ↦ by
    by_cases h1 : r.1 + 1 < L[a₀]
    · rw [Nat.mod_eq_of_lt h1] at h; omega
    · rw [show r.1 + 1 = L[a₀] by omega, Nat.mod_self] at h; omega
  have hcnt : ∀ c : ℕ, (∑ t : Fin d, if (locOf (ι (σ t))).1 = c then (1 : ℤ) else 0) =
      if ∃ t : Fin d, (locOf (ι t)).1 = c then 1 else 0 := fun c ↦ by
    split_ifs with hex
    · obtain ⟨t₀, ht₀⟩ := hex
      rw [Finset.sum_eq_single (σ.symm t₀)]
      · rw [σ.apply_symm_apply]; simp [ht₀]
      · intro t _ hne_t; simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hEq; apply hne_t; apply σ.injective; rw [σ.apply_symm_apply]; apply hι
        have hblk_eq : blkOf (ι (σ t)) = blkOf (ι t₀) :=
          (hsame_blk (σ t)).trans (hsame_blk t₀).symm
        have ht1 := hblkOf_spec (ι (σ t)); have ht2 := hblkOf_spec (ι t₀)
        have hv1 := hlocOf_val (ι (σ t)); have hv2 := hlocOf_val (ι t₀)
        have hSoff : slotOff L (blkOf (ι (σ t))).1 = slotOff L (blkOf (ι t₀)).1 :=
          congrArg (fun a : Fin L.length ↦ slotOff L a.1) hblk_eq
        exact Fin.ext (by omega)
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    · exact Finset.sum_eq_zero fun t _ ↦ by
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hEq; exact hex ⟨σ t, hEq⟩
  let x : Fin N := ⟨matOff L a₀.1 + (r.1 + 1) % L[a₀],
    lt_of_lt_of_le (by have := Nat.mod_lt (r.1 + 1) (by omega : 0 < L[a₀]); omega)
      (le_trans (matOff_add_le L a₀) hsum)⟩
  have hsum0 : (∑ t : Fin d, ((if f t = x then (1 : ℤ) else 0) -
      (if f (next t) = x then 1 else 0))) = 0 := by
    have hcomp : (∑ t : Fin d, if f (next t) = x then (1 : ℤ) else 0) =
        ∑ t : Fin d, if f t = x then (1 : ℤ) else 0 :=
      Equiv.sum_comp (Equiv.ofBijective next hnext_bij) (fun t ↦ if f t = x then (1 : ℤ) else 0)
    rw [Finset.sum_sub_distrib, hcomp, sub_self]
  have hmod0 : (∑ t : Fin d, ((if f t = x then (1 : ℤ) else 0) -
      (if f (next t) = x then 1 else 0))) % 2 = 0 := by rw [hsum0]; rfl
  rw [Finset.sum_int_mod] at hmod0
  have hpar := cycleStaircase_term_parity L hL2 hsum B hB blkOf locOf V hV_eq hd ι σ f a₀
    hsame_blk hf_nz hf_in r x rfl
  dsimp only [next] at hmod0
  simp_rw [hpar] at hmod0
  have hsplit_sum : (∑ t : Fin d, if (locOf (ι (σ t))).1 = r.1 ∨
        (locOf (ι (σ t))).1 = (r.1 + 1) % L[a₀] then (1 : ℤ) else 0) =
      (∑ t : Fin d, if (locOf (ι (σ t))).1 = r.1 then (1 : ℤ) else 0) +
      (∑ t : Fin d, if (locOf (ι (σ t))).1 = (r.1 + 1) % L[a₀] then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : (locOf (ι (σ t))).1 = r.1 <;>
      by_cases h2 : (locOf (ι (σ t))).1 = (r.1 + 1) % L[a₀]
    · exact False.elim (hne_r (h1.symm.trans h2))
    · simp only [h1, hne_r, ↓reduceIte, true_or, add_zero]
    · simp only [h2, hne_r.symm, ↓reduceIte, or_true, zero_add]
    · simp only [h1, h2, ↓reduceIte, or_self, add_zero]
  rw [hsplit_sum, hcnt r.1, hcnt ((r.1 + 1) % L[a₀])] at hmod0
  by_cases h1 : ∃ t : Fin d, (locOf (ι t)).1 = r.1 <;>
    by_cases h2 : ∃ t : Fin d, (locOf (ι t)).1 = (r.1 + 1) % L[a₀]
  · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · simp only [h1, h2, ↓reduceIte, add_zero] at hmod0; norm_num at hmod0
  · simp only [h1, h2, ↓reduceIte, zero_add] at hmod0; norm_num at hmod0
  · exact ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩

private theorem cycleStaircase_subset_claims {K : Type*} [Field K] [CharZero K] {N q d : ℕ}
    (L : List ℕ) (hL2 : ∀ j ∈ L, 2 ≤ j) (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (hB : ∀ a : Fin L.length, IsCycleStaircase (hL2 L[a] (List.getElem_mem a.2)) (B a))
    (blkOf : Fin q → Fin L.length)
    (hblkOf_spec : ∀ t : Fin q,
      slotOff L (blkOf t).1 ≤ t.1 ∧ t.1 < slotOff L (blkOf t).1 + (2 * L[blkOf t] - 1))
    (locOf : ∀ t : Fin q, Fin (2 * L[blkOf t] - 1))
    (hlocOf_val : ∀ t : Fin q, (locOf t).1 = t.1 - slotOff L (blkOf t).1)
    (V : Fin q → Matrix (Fin N) (Fin N) K)
    (hV_eq : ∀ t : Fin q, V t =
      embedMatBlock (matOff L (blkOf t).1) (le_trans (matOff_add_le L (blkOf t)) hsum)
        (B (blkOf t) (locOf t)))
    (hd : 2 ≤ d) (ι : Fin d → Fin q) (hι : Function.Injective ι)
    (hne : alternatingTraceForm K N d (V ∘ ι) ≠ 0) :
    ∃ a₀ : Fin L.length, (∀ t : Fin d, blkOf (ι t) = a₀) ∧
      ∀ r : Fin L[a₀], ∃ t : Fin d, (locOf (ι t)).1 = r.1 := by
  have hne' := hne
  rw [alternatingTraceForm_apply] at hne'
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have htr_ne : Matrix.trace (orderedMatrixProd K N d ((V ∘ ι) ∘ σ)) ≠ 0 := fun h ↦ by
    rw [h, smul_zero] at hσ; exact hσ rfl
  rw [orderedMatrixProd_trace_eq_cycle_sum (by omega)] at htr_ne
  obtain ⟨f, _, hf_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr_ne
  have hf_nz : ∀ t : Fin d, V (ι (σ t)) (f t)
      (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) ≠ 0 := fun t h0 ↦
    hf_prod (Finset.prod_eq_zero (Finset.mem_univ t) h0)
  have hf_in : ∀ t : Fin d,
      (matOff L (blkOf (ι (σ t))).1 ≤ (f t).1 ∧
        (f t).1 < matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]) ∧
      (matOff L (blkOf (ι (σ t))).1 ≤ (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 ∧
        (f ⟨(t.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 <
          matOff L (blkOf (ι (σ t))).1 + L[blkOf (ι (σ t))]) := fun t ↦ by
    have h := hf_nz t; rw [hV_eq] at h
    simp only [embedMatBlock, Matrix.of_apply] at h
    split_ifs at h with h1 h2
    · exact ⟨h1, h2⟩
    · exact False.elim (h rfl)
    · exact False.elim (h rfl)
  let a₀ := blkOf (ι (σ ⟨0, by omega⟩))
  have hsame_blk_σ : ∀ k : ℕ, (hk : k < d) → blkOf (ι (σ ⟨k, hk⟩)) = a₀ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have h1 := (hf_in ⟨k, by omega⟩).2
      have h2 := (hf_in ⟨k + 1, hk⟩).1
      rw [show (⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k + 1, hk⟩ from
        Fin.ext (Nat.mod_eq_of_lt hk)] at h1
      have hM : matOff L (blkOf (ι (σ ⟨k, by omega⟩))).1 = matOff L a₀.1 :=
        congrArg (fun a : Fin L.length ↦ matOff L a.1) hprev
      have hL : L[blkOf (ι (σ ⟨k, by omega⟩))] = L[a₀] :=
        congrArg (fun a : Fin L.length ↦ L[a]) hprev
      by_contra hne_blk
      rcases matOff_disjoint L _ _ hne_blk with hle | hle <;> omega
  have hsame_blk : ∀ t : Fin d, blkOf (ι t) = a₀ := fun t ↦ by
    simpa using hsame_blk_σ (σ⁻¹ t).1 (σ⁻¹ t).2
  refine ⟨a₀, hsame_blk, ?_⟩
  have hj_ge2 : 2 ≤ L[a₀] := hL2 L[a₀] (List.getElem_mem a₀.2)
  have hhas_edge : ∃ t : Fin d, (locOf (ι t)).1 < L[a₀] := by
    by_contra hall; push Not at hall
    have hdiag : ∀ t x y, (V ∘ ι) t x y ≠ 0 → x = y := fun t x y hxy ↦ by
      change V (ι t) x y ≠ 0 at hxy; rw [hV_eq] at hxy
      simp only [embedMatBlock, Matrix.of_apply] at hxy
      split_ifs at hxy with hx hy
      · have hge := hall t
        have hLeq : L[blkOf (ι t)] = L[a₀] := congrArg (fun a : Fin L.length ↦ L[a]) (hsame_blk t)
        have hcs := (hB (blkOf (ι t))).2 (locOf (ι t)) (by omega) _ _ hxy
        have := congrArg Fin.val hcs; dsimp only at this; exact Fin.ext (by omega)
      · exact False.elim (hxy rfl)
      · exact False.elim (hxy rfl)
    exact hne (alternatingTraceForm_comm_eq_zero hd (V ∘ ι) hdiag)
  obtain ⟨t₀, ht₀⟩ := hhas_edge
  have hall_edges : ∀ k : ℕ, ∃ t : Fin d, (locOf (ι t)).1 = ((locOf (ι t₀)).1 + k) % L[a₀] := by
    intro k; induction k with
    | zero => exact ⟨t₀, by rw [Nat.add_zero, Nat.mod_eq_of_lt ht₀]⟩
    | succ k ih =>
      have hstep := (cycleStaircase_edge_iff L hL2 hsum B hB blkOf hblkOf_spec locOf hlocOf_val
        V hV_eq hd ι hι σ f a₀ hsame_blk hf_nz hf_in
        ⟨((locOf (ι t₀)).1 + k) % L[a₀], Nat.mod_lt _ (by omega)⟩).mp ih
      simpa [Nat.mod_add_mod, Nat.add_assoc] using hstep
  intro r
  have h := hall_edges ((r.1 + L[a₀] - (locOf (ι t₀)).1) % L[a₀])
  have hmod : ((locOf (ι t₀)).1 + (r.1 + L[a₀] - (locOf (ι t₀)).1) % L[a₀]) % L[a₀] = r.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show (locOf (ι t₀)).1 + (r.1 + L[a₀] - (locOf (ι t₀)).1) = r.1 + L[a₀] by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  rwa [hmod] at h

private theorem sign_sigmaCongrRight {L : List ℕ}
    (π : ∀ a : Fin L.length, Equiv.Perm (Fin (2 * L[a] - 1))) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight π) = ∏ a : Fin L.length, Equiv.Perm.sign (π a) := by
  let singleBlk (a : Fin L.length) (ρ : Equiv.Perm (Fin (2 * L[a] - 1))) :
      Equiv.Perm (Σ b : Fin L.length, Fin (2 * L[b] - 1)) :=
    Equiv.sigmaCongrRight fun b ↦ if h : b = a then h ▸ ρ else 1
  have hsingle_sign : ∀ a ρ, Equiv.Perm.sign (singleBlk a ρ) = Equiv.Perm.sign ρ := fun a ρ ↦ by
    let incl : Fin (2 * L[a] - 1) ↪ Σ b : Fin L.length, Fin (2 * L[b] - 1) :=
      ⟨fun s ↦ ⟨a, s⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
    have heq : singleBlk a ρ = Equiv.Perm.extendDomain ρ (Equiv.ofInjective incl incl.2) := by
      apply Equiv.ext; rintro ⟨b, s⟩
      by_cases hba : b = a
      · subst hba
        have h1 : singleBlk b ρ ⟨b, s⟩ = ⟨b, ρ s⟩ := by simp [singleBlk]
        rw [h1]
        exact (Equiv.Perm.extendDomain_apply_image ρ (Equiv.ofInjective incl incl.2) s).symm
      · have h1 : singleBlk a ρ ⟨b, s⟩ = ⟨b, s⟩ := by simp [singleBlk, hba]
        rw [h1]
        refine (Equiv.Perm.extendDomain_apply_not_subtype ρ
          (Equiv.ofInjective incl incl.2) ?_).symm
        rintro ⟨_, h⟩; exact hba (congrArg Sigma.fst h).symm
    rw [heq, Equiv.Perm.sign_extendDomain]
  have hprod_list : ∀ l : List (Fin L.length), l.Nodup →
      (l.map fun a ↦ singleBlk a (π a)).prod =
        Equiv.sigmaCongrRight fun b ↦ if b ∈ l then π b else 1 := by
    intro l; induction l with
    | nil =>
      intro _; apply Equiv.ext; rintro ⟨b, x⟩; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ih hnd.2]
      apply Equiv.ext; rintro ⟨b, x⟩
      simp only [Equiv.Perm.mul_apply, Equiv.sigmaCongrRight_apply, singleBlk, List.mem_cons]
      by_cases hba : b = a
      · subst hba; simp [hnd.1]
      · simp [hba]
  have hfull : Equiv.sigmaCongrRight π =
      ((List.finRange L.length).map fun a ↦ singleBlk a (π a)).prod := by
    rw [hprod_list _ (List.nodup_finRange _)]
    apply Equiv.ext; rintro ⟨b, x⟩; simp
  rw [hfull, map_list_prod, List.map_map]
  have hmap : (List.finRange L.length).map (Equiv.Perm.sign ∘ fun a ↦ singleBlk a (π a)) =
      (List.finRange L.length).map (fun a ↦ Equiv.Perm.sign (π a)) :=
    List.map_congr_left fun a _ ↦ hsingle_sign a (π a)
  rw [hmap, ← Fin.prod_univ_def]

private theorem prod_card_perm_eq_degFactProd (L : List ℕ) :
    (∏ a : Fin L.length, Fintype.card (Equiv.Perm (Fin (2 * L[a] - 1)))) =
      degFactProd (fun j ↦ 2 * j - 1) L := by
  simp_rw [Fintype.card_perm, Fintype.card_fin]
  induction L with
  | nil => rfl
  | cons j r ih =>
    change ∏ a : Fin (r.length + 1), (2 * (j :: r)[a] - 1).factorial = _
    rw [Fin.prod_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
      List.getElem_cons_succ] at ih ⊢
    rw [ih]; rfl

private theorem pairwise_lt_eq_of_bijective {L L' : List ℕ}
    (hL_pw : L.Pairwise (· < ·)) (hL'_pw : L'.Pairwise (· < ·))
    (aMap : Fin L'.length → Fin L.length) (haMap_surj : Function.Surjective aMap)
    (hval_eq : ∀ b : Fin L'.length, L'[b] = L[aMap b]) : L' = L := by
  have hperm : L'.Perm L := by
    refine (List.perm_ext_iff_of_nodup (hL'_pw.imp ne_of_lt) (hL_pw.imp ne_of_lt)).mpr fun x ↦ ?_
    constructor
    · intro hx; obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hx
      have hEq := hval_eq ⟨b, hb⟩; simp only [Fin.getElem_fin] at hEq
      rw [hEq]; exact List.getElem_mem _
    · intro hx; obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨b, hb⟩ := haMap_surj ⟨a, ha⟩
      have hEq := (hval_eq b).trans (congrArg (fun i : Fin L.length ↦ L[i]) hb)
      simp only [Fin.getElem_fin] at hEq
      rw [← hEq]; exact List.getElem_mem _
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (hL'_pw.imp le_of_lt) (hL_pw.imp le_of_lt)

private theorem getElem_eq_of_list_eq {L' L : List ℕ} (h : L' = L)
    (b : Fin L'.length) (hb : b.1 < L.length) :
    L'[b] = L[(⟨b.1, hb⟩ : Fin L.length)] := by subst h; rfl

private theorem surviving_perm_from_aMap {q : ℕ}
    (L L' : List ℕ) (hL_pw : L.Pairwise (· < ·)) (hL'_pw : L'.Pairwise (· < ·))
    (hL2 : ∀ j ∈ L, 2 ≤ j) (hL'2 : ∀ j ∈ L', 2 ≤ j)
    (hLq : listDeg (fun j ↦ 2 * j - 1) L = q) (hL'q : listDeg (fun j ↦ 2 * j - 1) L' = q)
    (blkOf : Fin q → Fin L.length)
    (hblkOf_spec : ∀ t : Fin q,
      slotOff L (blkOf t).1 ≤ t.1 ∧ t.1 < slotOff L (blkOf t).1 + (2 * L[blkOf t] - 1))
    (hblkOf_uniq : ∀ (t : Fin q) (a : Fin L.length),
      slotOff L a.1 ≤ t.1 ∧ t.1 < slotOff L a.1 + (2 * L[a] - 1) → a = blkOf t)
    (locOf : ∀ t : Fin q, Fin (2 * L[blkOf t] - 1))
    (hlocOf_val : ∀ t : Fin q, (locOf t).1 = t.1 - slotOff L (blkOf t).1)
    (σ : Equiv.Perm (Fin q)) (aMap : Fin L'.length → Fin L.length)
    (haMap_blk : ∀ (b : Fin L'.length) (s : Fin (2 * L'[b] - 1)),
      blkOf (σ (finCongr hL'q ⟨slotOff L' b.1 + s.1,
        lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩)) = aMap b)
    (haMap_edge : ∀ (b : Fin L'.length) (r : Fin L[aMap b]), ∃ s : Fin (2 * L'[b] - 1),
      (locOf (σ (finCongr hL'q ⟨slotOff L' b.1 + s.1,
        lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩))).1 = r.1) :
    L' = L ∧ ∀ t : Fin q, blkOf (σ t) = blkOf t := by
  let slot' (b : Fin L'.length) (s : Fin (2 * L'[b] - 1)) : Fin q :=
    finCongr hL'q ⟨slotOff L' b.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩
  have hblk : ∀ b s, blkOf (σ (slot' b s)) = aMap b := haMap_blk
  have hedge : ∀ b (r : Fin L[aMap b]), ∃ s, (locOf (σ (slot' b s))).1 = r.1 := haMap_edge
  have haMap_inj : Function.Injective aMap := fun b₁ b₂ h ↦ by
    by_contra hne
    have hj1 := hL2 L[aMap b₁] (List.getElem_mem (aMap b₁).2)
    have hj2 := hL2 L[aMap b₂] (List.getElem_mem (aMap b₂).2)
    obtain ⟨s₁, hs₁⟩ := hedge b₁ ⟨0, by omega⟩; obtain ⟨s₂, hs₂⟩ := hedge b₂ ⟨0, by omega⟩
    dsimp only at hs₁ hs₂
    have hsame_t : σ (slot' b₁ s₁) = σ (slot' b₂ s₂) := by
      have h1 := hblkOf_spec (σ (slot' b₁ s₁)); have h2 := hblkOf_spec (σ (slot' b₂ s₂))
      have hv1 := hlocOf_val (σ (slot' b₁ s₁)); have hv2 := hlocOf_val (σ (slot' b₂ s₂))
      have hS1 := congrArg (fun a : Fin L.length ↦ slotOff L a.1) ((hblk b₁ s₁).trans h)
      have hS2 := congrArg (fun a : Fin L.length ↦ slotOff L a.1) (hblk b₂ s₂)
      exact Fin.ext (by omega)
    exact slotOff_disjoint L' b₁ b₂ hne s₁ s₂
      (congrArg Fin.val ((finCongr hL'q).injective (σ.injective hsame_t)))
  have hslot_ex' : ∀ t : Fin q, ∃ b : Fin L'.length, ∃ s : Fin (2 * L'[b] - 1),
      t = slot' b s := fun t ↦ by
    obtain ⟨b, ⟨h1, h2⟩, _⟩ := slot_existsUnique L' (finCongr hL'q.symm t)
    simp only [finCongr_apply, Fin.val_cast] at h1 h2
    exact ⟨b, ⟨t.1 - slotOff L' b.1, by omega⟩,
      Fin.ext (by simp only [slot', finCongr_apply, Fin.val_cast]; omega)⟩
  have haMap_surj : Function.Surjective aMap := fun a ↦ by
    have hj := hL2 L[a] (List.getElem_mem a.2)
    let t_a : Fin q := finCongr hLq ⟨slotOff L a.1, lt_of_lt_of_le (by omega) (slotOff_add_le L a)⟩
    obtain ⟨b, s, hbs⟩ := hslot_ex' (σ.symm t_a)
    have hblk_ta : blkOf t_a = a :=
      (hblkOf_uniq t_a a ⟨by simp only [t_a, finCongr_apply, Fin.val_cast]; omega,
        by simp only [t_a, finCongr_apply, Fin.val_cast]; omega⟩).symm
    have h := hblk b s
    rw [← hbs, σ.apply_symm_apply, hblk_ta] at h; exact ⟨b, h.symm⟩
  let aEquiv : Fin L'.length ≃ Fin L.length := Equiv.ofBijective aMap ⟨haMap_inj, haMap_surj⟩
  have hdeg_le : ∀ b : Fin L'.length, 2 * L'[b] - 1 ≤ 2 * L[aMap b] - 1 := fun b ↦ by
    let f_b : Fin (2 * L'[b] - 1) → Fin (2 * L[aMap b] - 1) := fun s ↦
      ⟨(locOf (σ (slot' b s))).1, by
        have hLeq := congrArg (fun a : Fin L.length ↦ L[a]) (hblk b s)
        have hlt := (locOf (σ (slot' b s))).2; omega⟩
    have hf_inj : Function.Injective f_b := fun s₁ s₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [f_b] at hv
      have h1 := hblkOf_spec (σ (slot' b s₁)); have h2 := hblkOf_spec (σ (slot' b s₂))
      have hv1 := hlocOf_val (σ (slot' b s₁)); have hv2 := hlocOf_val (σ (slot' b s₂))
      have hS1 := congrArg (fun a : Fin L.length ↦ slotOff L a.1) (hblk b s₁)
      have hS2 := congrArg (fun a : Fin L.length ↦ slotOff L a.1) (hblk b s₂)
      have hEq : σ (slot' b s₁) = σ (slot' b s₂) := Fin.ext (by omega)
      have hidx := congrArg Fin.val ((finCongr hL'q).injective (σ.injective hEq))
      exact Fin.ext (by dsimp only [slot'] at hidx; omega)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f_b hf_inj
  have hdeg_eq : ∀ b : Fin L'.length, 2 * L'[b] - 1 = 2 * L[aMap b] - 1 := fun b ↦ by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun x _ ↦ hdeg_le x)
      ⟨b, Finset.mem_univ b, lt_of_le_of_ne (hdeg_le b) hne⟩
    have hsum_eq : (∑ i : Fin L'.length, (2 * L[aMap i] - 1)) =
        ∑ a : Fin L.length, (2 * L[a] - 1) := Fintype.sum_equiv aEquiv _ _ fun _ ↦ rfl
    rw [sum_oddDeg_eq_listDeg L', hsum_eq, sum_oddDeg_eq_listDeg L, hLq, hL'q] at hlt
    exact lt_irrefl _ hlt
  have hval_eq : ∀ b : Fin L'.length, L'[b] = L[aMap b] := fun b ↦ by
    have := hdeg_eq b; have h1 := hL'2 L'[b] (List.getElem_mem b.2)
    have h2 := hL2 L[aMap b] (List.getElem_mem (aMap b).2); omega
  have hL_eq : L' = L := pairwise_lt_eq_of_bijective hL_pw hL'_pw aMap haMap_surj hval_eq
  refine ⟨hL_eq, fun t ↦ ?_⟩
  obtain ⟨b, s, rfl⟩ := hslot_ex' t
  have hbL : b.1 < L.length := by rw [← hL_eq]; exact b.2
  let bL : Fin L.length := ⟨b.1, hbL⟩
  have hget : L'[b] = L[bL] := getElem_eq_of_list_eq hL_eq b hbL
  have ha_id : aMap b = bL := by
    by_contra hne
    have hval : L[bL] = L[aMap b] := hget.symm.trans (hval_eq b)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hval.symm
        (ne_of_lt (List.pairwise_iff_getElem.mp hL_pw (aMap b).1 bL.1 (aMap b).2 bL.2 hlt))
    · exact absurd hval
        (ne_of_lt (List.pairwise_iff_getElem.mp hL_pw bL.1 (aMap b).1 bL.2 (aMap b).2 hgt))
  have h1 : blkOf (σ (slot' b s)) = bL := (haMap_blk b s).trans ha_id
  have hslot_eq : slotOff L' b.1 = slotOff L bL.1 := congrArg (fun M ↦ slotOff M b.1) hL_eq
  have h2 : blkOf (slot' b s) = bL :=
    (hblkOf_uniq _ bL ⟨by simp only [slot', finCongr_apply, Fin.val_cast]; omega,
      by simp only [slot', finCongr_apply, Fin.val_cast]; have := s.2; omega⟩).symm
  exact h1.trans h2.symm

private theorem blockDiagonal_surviving_perm {K : Type*} [Field K] [CharZero K] {N q : ℕ}
    (L L' : List ℕ) (hL_pw : L.Pairwise (· < ·)) (hL'_pw : L'.Pairwise (· < ·))
    (hL2 : ∀ j ∈ L, 2 ≤ j) (hL'2 : ∀ j ∈ L', 2 ≤ j)
    (hLq : listDeg (fun j ↦ 2 * j - 1) L = q) (hL'q : listDeg (fun j ↦ 2 * j - 1) L' = q)
    (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (hB : ∀ a : Fin L.length, IsCycleStaircase (hL2 L[a] (List.getElem_mem a.2)) (B a))
    (blkOf : Fin q → Fin L.length)
    (hblkOf_spec : ∀ t : Fin q,
      slotOff L (blkOf t).1 ≤ t.1 ∧ t.1 < slotOff L (blkOf t).1 + (2 * L[blkOf t] - 1))
    (hblkOf_uniq : ∀ (t : Fin q) (a : Fin L.length),
      slotOff L a.1 ≤ t.1 ∧ t.1 < slotOff L a.1 + (2 * L[a] - 1) → a = blkOf t)
    (locOf : ∀ t : Fin q, Fin (2 * L[blkOf t] - 1))
    (hlocOf_val : ∀ t : Fin q, (locOf t).1 = t.1 - slotOff L (blkOf t).1)
    (V : Fin q → Matrix (Fin N) (Fin N) K)
    (hV_eq : ∀ t : Fin q, V t =
      embedMatBlock (matOff L (blkOf t).1) (le_trans (matOff_add_le L (blkOf t)) hsum)
        (B (blkOf t) (locOf t)))
    (σ : Equiv.Perm (Fin q))
    (hprod_ne : (∏ b : Fin L'.length, alternatingTraceForm K N (2 * L'[b] - 1)
      (fun s ↦ V (σ (finCongr hL'q ⟨slotOff L' b.1 + s.1,
        lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩)))) ≠ 0) :
    L' = L ∧ ∀ t : Fin q, blkOf (σ t) = blkOf t := by
  let slot' (b : Fin L'.length) (s : Fin (2 * L'[b] - 1)) : Fin q :=
    finCongr hL'q ⟨slotOff L' b.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩
  have hclaim_b : ∀ b : Fin L'.length, ∃ a₀ : Fin L.length,
      (∀ s : Fin (2 * L'[b] - 1), blkOf (σ (slot' b s)) = a₀) ∧
      ∀ r : Fin L[a₀], ∃ s : Fin (2 * L'[b] - 1), (locOf (σ (slot' b s))).1 = r.1 := fun b ↦
    cycleStaircase_subset_claims L hL2 hsum B hB blkOf hblkOf_spec locOf hlocOf_val V
      hV_eq (show 2 ≤ 2 * L'[b] - 1 by have := hL'2 L'[b] (List.getElem_mem b.2); omega)
      (fun s ↦ σ (slot' b s))
      (fun s₁ s₂ h ↦ Fin.ext (by
        have hv := congrArg Fin.val ((finCongr hL'q).injective (σ.injective h))
        dsimp only [slot'] at hv; omega))
      (fun h0 ↦ hprod_ne (Finset.prod_eq_zero (Finset.mem_univ b) h0))
  choose aMap haMap_blk haMap_edge using hclaim_b
  exact surviving_perm_from_aMap L L' hL_pw hL'_pw hL2 hL'2 hLq hL'q blkOf hblkOf_spec
    hblkOf_uniq locOf hlocOf_val σ aMap haMap_blk haMap_edge

private theorem blockDiagonal_sum_blk {K : Type*} [Field K] {N q : ℕ}
    (L : List ℕ) (hL2 : ∀ j ∈ L, 2 ≤ j) (hLq : listDeg (fun j ↦ 2 * j - 1) L = q)
    (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (blkOf : Fin q → Fin L.length)
    (hblkOf_spec : ∀ t : Fin q,
      slotOff L (blkOf t).1 ≤ t.1 ∧ t.1 < slotOff L (blkOf t).1 + (2 * L[blkOf t] - 1))
    (hblkOf_uniq : ∀ (t : Fin q) (a : Fin L.length),
      slotOff L a.1 ≤ t.1 ∧ t.1 < slotOff L a.1 + (2 * L[a] - 1) → a = blkOf t) :
    let V : Fin q → Matrix (Fin N) (Fin N) K := blockTuple L hL2 hsum B ∘ finCongr hLq.symm
    let slotL (b : Fin L.length) (s : Fin (2 * L[b] - 1)) : Fin q :=
      finCongr hLq ⟨slotOff L b.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le L b)⟩
    let S_blk : Finset (Equiv.Perm (Fin q)) :=
      Finset.univ.filter fun σ ↦ ∀ t : Fin q, blkOf (σ t) = blkOf t
    (∑ σ ∈ S_blk, ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ b : Fin L.length, alternatingTraceForm K N (2 * L[b] - 1)
          (fun s ↦ V (σ (slotL b s)))) =
      (degFactProd (fun j ↦ 2 * j - 1) L : K) *
        ∏ a : Fin L.length, alternatingTraceForm K L[a] (2 * L[a] - 1) (B a) := by
  intro V slotL S_blk
  let locOf (t : Fin q) : Fin (2 * L[blkOf t] - 1) :=
    ⟨t.1 - slotOff L (blkOf t).1, by have := hblkOf_spec t; omega⟩
  have hblk_slot : ∀ a s, blkOf (slotL a s) = a := fun a s ↦
    (hblkOf_uniq _ a ⟨by simp only [slotL, finCongr_apply, Fin.val_cast]; omega,
      by simp only [slotL, finCongr_apply, Fin.val_cast]; omega⟩).symm
  let eDom : (Σ a : Fin L.length, Fin (2 * L[a] - 1)) ≃ Fin q :=
    { toFun := fun p ↦ slotL p.1 p.2
      invFun := fun t ↦ ⟨blkOf t, locOf t⟩
      left_inv := fun ⟨a, s⟩ ↦ by
        have hb := hblk_slot a s
        exact Sigma.ext hb ((Fin.heq_ext_iff (congrArg (fun b : Fin L.length ↦ 2 * L[b] - 1)
          hb)).mpr (by
            dsimp only [locOf]; rw [hb]; simp only [slotL, finCongr_apply, Fin.val_cast]; omega))
      right_inv := fun t ↦ Fin.ext (by
        simp only [slotL, locOf, finCongr_apply, Fin.val_cast]
        have := (hblkOf_spec t).1; omega) }
  let mkBlk (π : ∀ a : Fin L.length, Equiv.Perm (Fin (2 * L[a] - 1))) : Equiv.Perm (Fin q) :=
    Equiv.permCongr eDom (Equiv.sigmaCongrRight π)
  have hmkBlk_mem : ∀ π, mkBlk π ∈ S_blk := fun π ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦ hblk_slot (blkOf t) (π (blkOf t) (locOf t))⟩
  have hmkBlk_inj : Function.Injective mkBlk := fun π₁ π₂ h ↦ funext fun a ↦ Equiv.ext fun s ↦ by
    have h1 := Equiv.congr_fun h (eDom ⟨a, s⟩)
    simp only [mkBlk, Equiv.permCongr_apply, eDom.symm_apply_apply,
      Equiv.sigmaCongrRight_apply] at h1
    exact eq_of_heq (Sigma.mk.inj (eDom.injective h1)).2
  have hmkBlk_surj : ∀ σ ∈ S_blk, ∃ π, mkBlk π = σ := fun σ hσ ↦ by
    let ρ := Equiv.permCongr eDom.symm σ
    have hfst : ∀ p : Σ a : Fin L.length, Fin (2 * L[a] - 1), (ρ p).1 = p.1 := fun ⟨a, s⟩ ↦ by
      change blkOf (σ (slotL a s)) = a
      rw [(Finset.mem_filter.mp hσ).2 _, hblk_slot a s]
    have hfst_inv : ∀ p : Σ a : Fin L.length, Fin (2 * L[a] - 1), (ρ.symm p).1 = p.1 := fun p ↦ by
      have h := hfst (ρ.symm p); rw [ρ.apply_symm_apply] at h; exact h.symm
    have hsig : ∀ {a : Fin L.length} {p : Σ b : Fin L.length, Fin (2 * L[b] - 1)} (h : p.1 = a),
        (⟨a, p.2.cast (congrArg (fun b : Fin L.length ↦ 2 * L[b] - 1) h)⟩ :
          Σ b : Fin L.length, Fin (2 * L[b] - 1)) = p := fun h ↦
      Sigma.ext h.symm ((Fin.heq_ext_iff (congrArg (fun b : Fin L.length ↦ 2 * L[b] - 1)
        h.symm)).mpr rfl)
    let π : ∀ a : Fin L.length, Equiv.Perm (Fin (2 * L[a] - 1)) := fun a ↦
      { toFun := fun s ↦ (ρ ⟨a, s⟩).2.cast (congrArg (fun b : Fin L.length ↦ 2 * L[b] - 1)
          (hfst ⟨a, s⟩))
        invFun := fun s ↦ (ρ.symm ⟨a, s⟩).2.cast (congrArg (fun b : Fin L.length ↦ 2 * L[b] - 1)
          (hfst_inv ⟨a, s⟩))
        left_inv := fun s ↦ Fin.ext (congrArg (fun p : Σ b, Fin (2 * L[b] - 1) ↦ p.2.1)
          ((congrArg ρ.symm (hsig (hfst ⟨a, s⟩))).trans (ρ.symm_apply_apply ⟨a, s⟩)))
        right_inv := fun s ↦ Fin.ext (congrArg (fun p : Σ b, Fin (2 * L[b] - 1) ↦ p.2.1)
          ((congrArg ρ (hsig (hfst_inv ⟨a, s⟩))).trans (ρ.apply_symm_apply ⟨a, s⟩))) }
    refine ⟨π, Equiv.ext fun t ↦ ?_⟩
    have hρ : Equiv.sigmaCongrRight π (eDom.symm t) = ρ (eDom.symm t) := by
      rcases eDom.symm t with ⟨a, s⟩; exact hsig (hfst ⟨a, s⟩)
    dsimp only [mkBlk, Equiv.permCongr_apply]; rw [hρ]; simp [ρ, Equiv.permCongr_apply]
  have hsum_blk : (∑ σ ∈ S_blk, ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ b : Fin L.length, alternatingTraceForm K N (2 * L[b] - 1)
          (fun s ↦ V (σ (slotL b s)))) =
      ∑ _π : ∀ a : Fin L.length, Equiv.Perm (Fin (2 * L[a] - 1)),
        ∏ a : Fin L.length, alternatingTraceForm K L[a] (2 * L[a] - 1) (B a) := by
    symm
    refine Finset.sum_bij (fun π _ ↦ mkBlk π) (fun π _ ↦ hmkBlk_mem π)
      (fun π₁ _ π₂ _ h ↦ hmkBlk_inj h) (fun σ hσ ↦ by
        obtain ⟨π, rfl⟩ := hmkBlk_surj σ hσ; exact ⟨π, Finset.mem_univ _, rfl⟩)
      (fun π _ ↦ ?_)
    rw [show Equiv.Perm.sign (mkBlk π) = ∏ a : Fin L.length, Equiv.Perm.sign (π a) by
        rw [Equiv.Perm.sign_permCongr, sign_sigmaCongrRight],
      show ((∏ a : Fin L.length, Equiv.Perm.sign (π a) : ℤˣ) : ℤ) =
        ∏ a : Fin L.length, (Equiv.Perm.sign (π a) : ℤ) from map_prod (Units.coeHom ℤ) _ _,
      Int.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hfn : (fun s : Fin (2 * L[a] - 1) ↦ V (mkBlk π (slotL a s))) = fun s ↦
        embedMatBlock (matOff L a.1) (le_trans (matOff_add_le L a) hsum) (B a (π a s)) := by
      funext s
      have hact : mkBlk π (slotL a s) = eDom ⟨a, π a s⟩ := by
        change mkBlk π (eDom ⟨a, s⟩) = eDom ⟨a, π a s⟩
        simp [mkBlk, Equiv.permCongr_apply]
      rw [hact]
      exact blockTuple_slot_eq L hL2 hsum B a (π a s)
    rw [hfn,
      alternatingTraceForm_embedMatBlock (by have := hL2 L[a] (List.getElem_mem a.2); omega),
      show (fun s ↦ B a (π a s)) = B a ∘ π a from rfl, AlternatingMap.map_perm, Units.smul_def,
      zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, Int.cast_one, one_mul]
  rw [hsum_blk, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    prod_card_perm_eq_degFactProd, nsmul_eq_mul]

/-- **Unified Block-Partition Diagonalization Theorem**: for strictly increasing lists `L, L'` of
block sizes $\ge 2$ with equal total degree `q` (`listDeg (fun j ↦ 2 * j - 1) L = q` and
`listDeg (fun j ↦ 2 * j - 1) L' = q`) and `listSum L ≤ N`, evaluating `iterAltWedge` along `L'` on
`blockTuple L` yields `0` whenever `L' ≠ L`, and equals $\prod_a \omega_{L_a, 2 L_a - 1}(B_a)$ when
`L' = L` (`\label{thm:br-btd-block-diag}`). -/
theorem blockDiagonal_iterAltWedge {K : Type*} [Field K] [CharZero K] {N q : ℕ}
    (L L' : List ℕ) (hL_pw : L.Pairwise (· < ·)) (hL'_pw : L'.Pairwise (· < ·))
    (hL2 : ∀ j ∈ L, 2 ≤ j) (hL'2 : ∀ j ∈ L', 2 ≤ j)
    (hLq : listDeg (fun j ↦ 2 * j - 1) L = q)
    (hL'q : listDeg (fun j ↦ 2 * j - 1) L' = q) (hsum : listSum L ≤ N)
    (B : ∀ a : Fin L.length, Fin (2 * L[a] - 1) → Matrix (Fin L[a]) (Fin L[a]) K)
    (hB : ∀ a : Fin L.length, IsCycleStaircase (hL2 L[a] (List.getElem_mem a.2)) (B a)) :
    let V : Fin q → Matrix (Fin N) (Fin N) K := blockTuple L hL2 hsum B ∘ finCongr hLq.symm
    let ω' := iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm K N (2 * j - 1)) L'
    (L' ≠ L → ω' (V ∘ finCongr hL'q) = 0) ∧
    (L' = L → ω' (V ∘ finCongr hL'q) =
      ∏ a : Fin L.length, alternatingTraceForm K L[a] (2 * L[a] - 1) (B a)) := by
  intro V ω'
  have hslot_ex : ∀ t : Fin q, ∃! a : Fin L.length,
      slotOff L a.1 ≤ t.1 ∧ t.1 < slotOff L a.1 + (2 * L[a] - 1) := fun t ↦
    slot_existsUnique L (finCongr hLq.symm t)
  choose blkOf hblkOf_spec hblkOf_uniq using hslot_ex
  let locOf (t : Fin q) : Fin (2 * L[blkOf t] - 1) :=
    ⟨t.1 - slotOff L (blkOf t).1, by have := hblkOf_spec t; omega⟩
  have hV_eq : ∀ t : Fin q, V t =
      embedMatBlock (matOff L (blkOf t).1) (le_trans (matOff_add_le L (blkOf t)) hsum)
        (B (blkOf t) (locOf t)) := fun t ↦ by
    have ht_eq : finCongr hLq.symm t = ⟨slotOff L (blkOf t).1 + (locOf t).1,
        lt_of_lt_of_le (by have := (locOf t).2; omega) (slotOff_add_le L (blkOf t))⟩ :=
      Fin.ext (by dsimp [locOf]; have := (hblkOf_spec t).1; omega)
    change blockTuple L hL2 hsum B (finCongr hLq.symm t) = _
    rw [ht_eq]; exact blockTuple_slot_eq L hL2 hsum B (blkOf t) (locOf t)
  have hfact_ne : (degFactProd (fun j ↦ 2 * j - 1) L' : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (degFactProd_pos _ L').ne'
  let slot' (b : Fin L'.length) (s : Fin (2 * L'[b] - 1)) : Fin q :=
    finCongr hL'q ⟨slotOff L' b.1 + s.1, lt_of_lt_of_le (by omega) (slotOff_add_le L' b)⟩
  have hexp : (degFactProd (fun j ↦ 2 * j - 1) L' : K) * ω' (V ∘ finCongr hL'q) =
      ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : K) *
        ∏ b : Fin L'.length, alternatingTraceForm K N (2 * L'[b] - 1)
          (fun s ↦ V (σ (slot' b s))) := by
    have halt := AlternatingMap.congr_fun
      (alternatization_iterBlockProdML (fun j ↦ 2 * j - 1)
        (fun j ↦ alternatingTraceForm K N (2 * j - 1)) L').symm (V ∘ finCongr hL'q)
    simp only [smul_apply, nsmul_eq_mul, MultilinearMap.alternatization_def, sum_apply,
      Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply, Function.comp_apply] at halt
    rw [halt, ← (Equiv.permCongr (finCongr hL'q).symm).sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change ((Equiv.Perm.sign (Equiv.permCongr (finCongr hL'q).symm σ) : ℤ) : K) * _ = _
    rw [Equiv.Perm.sign_permCongr, iterBlockProdML_odd_eq_prod L']
    refine congrArg _ (Finset.prod_congr rfl fun b _ ↦ congrArg _ (funext fun s ↦ ?_))
    simp [slot', Equiv.permCongr_apply]
  have hsurv := blockDiagonal_surviving_perm L L' hL_pw hL'_pw hL2 hL'2 hLq hL'q hsum B hB
    blkOf hblkOf_spec hblkOf_uniq locOf (fun _ ↦ rfl) V hV_eq
  constructor
  · intro hne; apply mul_left_cancel₀ hfact_ne; rw [mul_zero, hexp]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases h0 : (∏ b : Fin L'.length, alternatingTraceForm K N (2 * L'[b] - 1)
        (fun s ↦ V (σ (slot' b s)))) = 0
    · rw [h0, mul_zero]
    · exact False.elim (hne (hsurv σ h0).1)
  · intro hEq; subst L'; apply mul_left_cancel₀ hfact_ne; rw [hexp]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun σ : Equiv.Perm (Fin q) ↦ ∀ t : Fin q, blkOf (σ t) = blkOf t)
        Finset.univ) (fun σ _ hnot ↦ by
      by_cases h0 : (∏ b : Fin L.length, alternatingTraceForm K N (2 * L[b] - 1)
          (fun s ↦ V (σ (slot' b s)))) = 0
      · rw [h0, mul_zero]
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsurv σ h0).2⟩)))]
    exact blockDiagonal_sum_blk L hL2 hLq hsum B blkOf hblkOf_spec hblkOf_uniq

end PaperLib.Algebra.KTheory.BorelRegulator.BlockTraceDiagonalization
