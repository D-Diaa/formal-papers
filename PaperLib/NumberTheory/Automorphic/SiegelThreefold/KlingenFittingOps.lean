/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenMainBase

import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Higher and Zeroth Fitting Ideals over Commutative Rings and DVRs

Formalizes the foundational commutative-algebraic operations on higher and zeroth Fitting ideals
$\mathrm{Fitt}_{r}^{R}(M)$ over arbitrary commutative rings $R$ and discrete valuation rings
$\mathcal{O}$:

1. **Presentation Independence & Core Operations**:
   defines `fittIdealOfGen`, proves Fitting's Lemma (`fittIdeal_ofGen_eq`) via rank-one column
   perturbation, defines intrinsic `fittIdealHigher` and `fittIdealZero`, and proves monotonicity,
   isomorphism invariance, annihilator containment $\mathrm{Fitt}_{0}^{R}(M) \subseteq
   \mathrm{Ann}_{R}(M)$, cyclic quotient values, finite-presentation and square-resolution
   determinant formulas, exact quotient base-change compatibility
   $\mathrm{Fitt}_{r}^{R / I}(M / I M) = \mathrm{Fitt}_{r}^{R}(M) \bmod I$ (including
   non-zero-divisor quotients $M / f M$), ring-isomorphism transport, exact localization
   $\mathrm{Fitt}_{r}^{S^{-1} R}(S^{-1} M) = S^{-1} \mathrm{Fitt}_{r}^{R}(M)$, and product
   multiplicativity $\mathrm{Fitt}_{0}^{R}(M \times N) = \mathrm{Fitt}_{0}^{R}(M) \cdot
   \mathrm{Fitt}_{0}^{R}(N)$.
2. **Fitting Ideals over Discrete Valuation Rings $\mathcal{O}$**:
   proves direct-sum multiplicativity, the DVR length formula
   $\mathrm{Fitt}_{0}^{\mathcal{O}}(M) = (\varpi^{\mathrm{length}_{\mathcal{O}}(M)})$ for
   finitely generated torsion $\mathcal{O}$-modules, and exact multiplicativity in short exact
   sequences.
-/

open IsLocalRing IsDiscreteValuationRing
open scoped BigOperators DirectSum Pointwise Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Higher & Zeroth Fitting Ideals over Commutative Rings -/

section CommRingFitting

/-- Relation-minor ideal of a finite tuple $g : \mathrm{Fin}\, n \to M$: spanned by all
$(n - r) \times (n - r)$ minors of $(n - r) \times n$ matrices whose rows are $R$-linear relations
among $g$. -/
@[expose]
def fittIdealOfGen (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {n : ℕ} (g : Fin n → M) (r : ℕ) : Ideal R :=
  Ideal.span { d : R | ∃ (A : Matrix (Fin (n - r)) (Fin n) R) (c : Fin (n - r) → Fin n),
    (∀ i, ∑ j, A i j • g j = 0) ∧ d = (A.submatrix id c).det }

private lemma fittIdeal_mem_span_range {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {g : Fin n → M} {x : M} (hx : x ∈ Submodule.span R (Set.range g)) :
    ∃ a : Fin n → R, ∑ j, a j • g j = x := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simp [add_smul, Finset.sum_add_distrib, ha, hb]⟩)
    (fun r _ _ ⟨a, ha⟩ => ⟨r • a, by simp [mul_smul, ← Finset.smul_sum, ha]⟩) hx
  rintro _ ⟨j, rfl⟩
  classical
  exact ⟨fun l => if l = j then 1 else 0, by simp⟩

private lemma fittIdeal_det_eq_one_of_zero {R : Type*} [CommRing R] {k : ℕ} (hk : k = 0)
    (A : Matrix (Fin k) (Fin k) R) : A.det = 1 := by
  subst hk; exact Matrix.det_fin_zero

private lemma fittIdeal_det_updateCol_add {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (j : n) (u v : n → R) :
    (A.updateCol j (u + v)).det = (A.updateCol j u).det + (A.updateCol j v).det := by
  have htr : ∀ w : n → R, (A.updateCol j w)ᵀ = Aᵀ.updateRow j w := fun w => by
    ext a b; by_cases h : a = j
    · subst h; simp
    · simp [h]
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (A.updateCol j u),
    ← Matrix.det_transpose (A.updateCol j v), htr, htr, htr, Matrix.det_updateRow_add]

private lemma fittIdeal_det_updateCol_smul {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (j : n) (c : R) (u : n → R) :
    (A.updateCol j (c • u)).det = c * (A.updateCol j u).det := by
  have htr : ∀ w : n → R, (A.updateCol j w)ᵀ = Aᵀ.updateRow j w := fun w => by
    ext a b; by_cases h : a = j
    · subst h; simp
    · simp [h]
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (A.updateCol j u), htr, htr,
    Matrix.det_updateRow_smul]

private lemma fittIdeal_det_add_col_smul_mem {R : Type*} [CommRing R] {k : ℕ}
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (v s : Fin (k + 1) → R) :
    (Matrix.of fun i l => U i l + s l * v i).det ∈
      Ideal.span { d : R | ∃ (r₀ c₀ : Fin k → Fin (k + 1)), d = (U.submatrix r₀ c₀).det } := by
  let I : Ideal R :=
    Ideal.span { d : R | ∃ (r₀ c₀ : Fin k → Fin (k + 1)), d = (U.submatrix r₀ c₀).det }
  let M : Finset (Fin (k + 1)) → Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    fun S => Matrix.of fun i l => if l ∈ S then U i l + s l * v i else U i l
  have hcol_v : ∀ (l₀ : Fin (k + 1)) (T : Finset (Fin (k + 1))), l₀ ∉ T →
      ((M T).updateCol l₀ v).det = (U.updateCol l₀ v).det := fun l₀ T => by
    induction T using Finset.induction_on with
    | empty => intro _; congr 1
    | insert l₁ T' hl₁ ih =>
      intro hl₀
      have hl₁₀ : l₁ ≠ l₀ := fun h => hl₀ (h ▸ Finset.mem_insert_self l₁ T')
      have hl₀T' : l₀ ∉ T' := fun h => hl₀ (Finset.mem_insert_of_mem h)
      have heq : (M (insert l₁ T')).updateCol l₀ v =
          ((M T').updateCol l₀ v).updateCol l₁
            (fun i => ((M T').updateCol l₀ v) i l₁ + s l₁ • ((M T').updateCol l₀ v) i l₀) := by
        ext i j
        by_cases hj1 : j = l₁
        · subst hj1
          simp only [Matrix.updateCol_self, Matrix.updateCol_ne hl₁₀, M, Matrix.of_apply,
            Finset.mem_insert_self, ↓reduceIte, hl₁, smul_eq_mul]
        · by_cases hj0 : j = l₀
          · subst hj0; simp [Matrix.updateCol_ne (Ne.symm hl₁₀)]
          · simp [Matrix.updateCol_ne hj0, M, hj1]
      rw [heq, Matrix.det_updateCol_add_smul_self _ hl₁₀ (s l₁), ih hl₀T']
  have hU_v : ∀ l₀ : Fin (k + 1), (U.updateCol l₀ v).det ∈ I := fun l₀ => by
    rw [Matrix.det_succ_column _ l₀]
    refine Submodule.sum_mem I fun i _ => Ideal.mul_mem_left I _ (Ideal.subset_span ?_)
    refine ⟨i.succAbove, l₀.succAbove, ?_⟩
    congr 1; ext a b
    simp [Matrix.submatrix_apply, Fin.succAbove_ne l₀ b]
  have hmain : ∀ S : Finset (Fin (k + 1)), (M S).det ∈ I := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have hM0 : M ∅ = U := by ext i j; simp [M]
      rw [hM0, Matrix.det_succ_row_zero]
      exact Submodule.sum_mem I fun j _ =>
        Ideal.mul_mem_left I _ (Ideal.subset_span ⟨Fin.succ, j.succAbove, rfl⟩)
    | insert l₀ S' hl₀ ih =>
      have heq : M (insert l₀ S') = (M S').updateCol l₀ ((fun i => U i l₀) + s l₀ • v) := by
        ext i j
        by_cases hj : j = l₀
        · subst hj; simp [M, smul_eq_mul]
        · simp [M, hj]
      have hbase : (M S').updateCol l₀ (fun i => U i l₀) = M S' := by
        ext i j; by_cases hj : j = l₀
        · subst hj; simp [M, hl₀]
        · simp [Matrix.updateCol_ne hj]
      rw [heq, fittIdeal_det_updateCol_add, hbase, fittIdeal_det_updateCol_smul, hcol_v l₀ S' hl₀]
      exact Ideal.add_mem I ih (Ideal.mul_mem_left I _ (hU_v l₀))
  have huniv : M Finset.univ = Matrix.of fun i l => U i l + s l * v i := by
    ext i l; simp [M]
  exact huniv ▸ hmain Finset.univ

private lemma fittIdeal_ofGen_comp_equiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n m : ℕ} (g : Fin n → M) (e : Fin m ≃ Fin n) (r : ℕ) :
    fittIdealOfGen R (g ∘ e) r = fittIdealOfGen R g r := by
  have hnm : m = n := by simpa using Fintype.card_congr e
  subst hnm
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨A, c, hrel, rfl⟩
    refine Ideal.subset_span ⟨A.submatrix id e.symm, e ∘ c, fun i => ?_, ?_⟩
    · rw [← hrel i]
      exact (Equiv.sum_comp e (fun j => A i (e.symm j) • g j)).symm.trans
        (Finset.sum_congr rfl fun j _ => by simp)
    · congr 1; ext i j; simp
  · rintro _ ⟨A, c, hrel, rfl⟩
    refine Ideal.subset_span ⟨A.submatrix id e, e.symm ∘ c, fun i => ?_, ?_⟩
    · rw [← hrel i]; exact Equiv.sum_comp e (fun j => A i j • g j)
    · congr 1; ext i j; simp

private lemma fittIdeal_ofGen_cons_of_mem_span {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (g : Fin n → M) {x : M} (hx : x ∈ Submodule.span R (Set.range g))
    (r : ℕ) :
    fittIdealOfGen R (Fin.cons x g) r = fittIdealOfGen R g r := by
  by_cases hr : n < r
  · have h0 : n - r = 0 := Nat.sub_eq_zero_of_le (le_of_lt hr)
    have h1 : (n + 1) - r = 0 := Nat.sub_eq_zero_of_le hr
    have htop : ∀ {m : ℕ} (h : Fin m → M), m - r = 0 → fittIdealOfGen R h r = ⊤ := fun h hm => by
      refine (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ?_)
      exact ⟨0, fun i => (hm ▸ i).elim0, fun i => (hm ▸ i).elim0,
        (fittIdeal_det_eq_one_of_zero hm _).symm⟩
    rw [htop (Fin.cons x g) h1, htop g h0]
  · push Not at hr
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    obtain ⟨a, ha⟩ := fittIdeal_mem_span_range hx
    apply le_antisymm <;> refine Ideal.span_le.mpr ?_
    · rintro _ ⟨B, c', hrel, rfl⟩
      let k := n - r
      let e : Fin (k + 1) ≃ Fin (n + 1 - r) := finCongr hsub.symm
      let B' : Matrix (Fin (k + 1)) (Fin (n + 1)) R := B.submatrix e id
      let c0 : Fin (k + 1) → Fin (n + 1) := c' ∘ e
      have hdet_eq : (B.submatrix id c').det = (B'.submatrix id c0).det := by
        have h1 : B'.submatrix id c0 = (B.submatrix id c').submatrix e e := by
          ext i j; simp [B', c0]
        rw [h1, Matrix.det_submatrix_equiv_self]
      rw [hdet_eq]
      let C : Matrix (Fin (k + 1)) (Fin n) R :=
        Matrix.of fun i j => B' i j.succ + B' i 0 * a j
      have hC_rel : ∀ i : Fin (k + 1), ∑ j : Fin n, C i j • g j = 0 := fun i => by
        have hi := hrel (e i)
        rw [Fin.sum_univ_succ, Fin.cons_zero] at hi
        have hsum : ∑ j : Fin n, C i j • g j =
            (∑ j : Fin n, B' i j.succ • g j) + B' i 0 • (∑ j : Fin n, a j • g j) := by
          simp only [C, Matrix.of_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
            mul_smul]
        rw [hsum, ha, add_comm]; simpa [B'] using hi
      let U : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
        Matrix.of fun i l => Fin.cases (0 : R) (fun j => C i j) (c0 l)
      let s : Fin (k + 1) → R := fun l => Fin.cases (1 : R) (fun j => -a j) (c0 l)
      let v : Fin (k + 1) → R := fun i => B' i 0
      have hmat : B'.submatrix id c0 = Matrix.of fun i l => U i l + s l * v i := by
        ext i l
        cases h : c0 l using Fin.cases with
        | zero => simp [U, s, v, h]
        | succ j =>
          simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, U, s, v, C, h,
            Fin.cases_succ]
          ring
      rw [hmat]
      refine (Ideal.span_le.mpr ?_) (fittIdeal_det_add_col_smul_mem U v s)
      rintro _ ⟨r₀, c₁, rfl⟩
      by_cases hzero : ∃ l : Fin k, c0 (c₁ l) = 0
      · obtain ⟨l, hl⟩ := hzero
        have hcol0 : ∀ i : Fin k, (U.submatrix r₀ c₁) i l = 0 := fun i => by simp [U, hl]
        rw [Matrix.det_eq_zero_of_column_eq_zero l hcol0]; exact Ideal.zero_mem _
      · push Not at hzero
        let d : Fin k → Fin n := fun l => Fin.pred (c0 (c₁ l)) (hzero l)
        have hsub_eq : U.submatrix r₀ c₁ = (C.submatrix r₀ id).submatrix id d := by
          ext i l
          have hsucc : (d l).succ = c0 (c₁ l) := Fin.succ_pred _ (hzero l)
          simp only [Matrix.submatrix_apply, id_eq, U, Matrix.of_apply, ← hsucc, Fin.cases_succ]
        rw [hsub_eq]
        exact Ideal.subset_span ⟨C.submatrix r₀ id, d, fun i => hC_rel (r₀ i), rfl⟩
    · rintro _ ⟨A, c, hrel, rfl⟩
      let k := n - r
      let e : Fin (n + 1 - r) ≃ Fin (k + 1) := finCongr hsub
      let A0 : Matrix (Fin (k + 1)) (Fin (n + 1)) R :=
        Matrix.of fun i j => Fin.cases
          (Fin.cases (1 : R) (fun l => -a l) j)
          (fun i' => Fin.cases (0 : R) (fun l => A i' l) j) i
      let c0 : Fin (k + 1) → Fin (n + 1) := Fin.cons 0 (fun j => (c j).succ)
      refine Ideal.subset_span ⟨A0.submatrix e id, c0 ∘ e, fun i => ?_, ?_⟩
      · cases h : e i using Fin.cases with
        | zero =>
          rw [Fin.sum_univ_succ]; simp only [Matrix.submatrix_apply, id_eq, h, A0,
            Matrix.of_apply, Fin.cases_zero, Fin.cons_zero, one_smul, Fin.cases_succ,
            Fin.cons_succ, neg_smul, Finset.sum_neg_distrib, ha, add_neg_cancel]
        | succ i' =>
          rw [Fin.sum_univ_succ]; simp only [Matrix.submatrix_apply, id_eq, h, A0,
            Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, Fin.cons_zero, zero_smul, zero_add,
            Fin.cons_succ, hrel i']
      · have h1 : (A0.submatrix e id).submatrix id (c0 ∘ e) =
            (A0.submatrix id c0).submatrix e e := by ext i j; simp
        rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_succ_column_zero]
        have hsum : ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) * (A0.submatrix id c0) i 0 *
              ((A0.submatrix id c0).submatrix i.succAbove Fin.succ).det =
            (A.submatrix id c).det := by
          rw [Fin.sum_univ_succ]
          have h0 : (-1 : R) ^ ((0 : Fin (k + 1)) : ℕ) * (A0.submatrix id c0) 0 0 *
              ((A0.submatrix id c0).submatrix (0 : Fin (k + 1)).succAbove Fin.succ).det =
              (A.submatrix id c).det := by
            have hsub0 : (A0.submatrix id c0).submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
                A.submatrix id c := by ext i j; simp [A0, c0]
            rw [hsub0]; simp [A0, c0]
          have hrest : ∀ i : Fin k, (-1 : R) ^ ((i.succ : Fin (k + 1)) : ℕ) *
              (A0.submatrix id c0) i.succ 0 *
              ((A0.submatrix id c0).submatrix i.succ.succAbove Fin.succ).det = 0 := fun i => by
            simp [A0, c0]
          rw [h0, Finset.sum_eq_zero fun i _ => hrest i, add_zero]
        exact hsum.symm

private lemma fittIdeal_ofGen_append_of_mem_span {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n m : ℕ} (g : Fin n → M) (h : Fin m → M)
    (hh : ∀ j, h j ∈ Submodule.span R (Set.range g)) (r : ℕ) :
    fittIdealOfGen R (Fin.append h g) r = fittIdealOfGen R g r := by
  induction m with
  | zero =>
    let e : Fin (0 + n) ≃ Fin n := finCongr (zero_add n)
    have hcomp : Fin.append h g = g ∘ e := by ext i; simp [Fin.append, Fin.addCases, e]
    rw [hcomp, fittIdeal_ofGen_comp_equiv]
  | succ m' ih =>
    let h' : Fin m' → M := fun j => h j.succ
    let e : Fin ((m' + 1) + n) ≃ Fin ((m' + n) + 1) := finCongr (by omega)
    have hcomp : Fin.append h g = Fin.cons (h 0) (Fin.append h' g) ∘ e := by
      ext i; simp only [Function.comp_apply]
      cases he : e i using Fin.cases with
      | zero =>
        have hi0 : i = Fin.castAdd n (0 : Fin (m' + 1)) := Fin.ext (by
          have := congrArg Fin.val he; simpa [e] using this)
        rw [hi0, Fin.append_left, Fin.cons_zero]
      | succ i' =>
        simp only [Fin.cons_succ]
        have hi_val : i.1 = i'.1 + 1 := by
          have := congrArg Fin.val he; simpa [e] using this
        by_cases hlt : i'.1 < m'
        · have hi_eq : i = Fin.castAdd n (⟨i'.1, hlt⟩ : Fin m').succ := Fin.ext (by
            simp [hi_val])
          have hi'_eq : i' = Fin.castAdd n (⟨i'.1, hlt⟩ : Fin m') := Fin.ext rfl
          rw [congrArg (Fin.append h g) hi_eq, congrArg (Fin.append h' g) hi'_eq,
            Fin.append_left, Fin.append_left]
        · have hsub_lt : i'.1 - m' < n := by omega
          have hi_eq : i = Fin.natAdd (m' + 1) ⟨i'.1 - m', hsub_lt⟩ := Fin.ext (by
            simp only [Fin.val_natAdd]; omega)
          have hi'_eq : i' = Fin.natAdd m' ⟨i'.1 - m', hsub_lt⟩ := Fin.ext (by
            simp only [Fin.val_natAdd]; omega)
          rw [congrArg (Fin.append h g) hi_eq, congrArg (Fin.append h' g) hi'_eq,
            Fin.append_right, Fin.append_right]
    have hx_mem : h 0 ∈ Submodule.span R (Set.range (Fin.append h' g)) := by
      refine Submodule.span_mono ?_ (hh 0)
      rintro _ ⟨j, rfl⟩; exact ⟨Fin.natAdd m' j, by simp [Fin.append_right]⟩
    rw [hcomp, fittIdeal_ofGen_comp_equiv, fittIdeal_ofGen_cons_of_mem_span _ hx_mem,
      ih h' (fun j => hh j.succ)]

/-- **Fitting's Lemma (Presentation Independence)**: any two finite generating tuples of $M$
determine the exact same $r$-th Fitting ideal for every $r \in \mathbb{N}$. -/
theorem fittIdeal_ofGen_eq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n m : ℕ} {g : Fin n → M} {h : Fin m → M}
    (hg : Submodule.span R (Set.range g) = ⊤) (hh : Submodule.span R (Set.range h) = ⊤) (r : ℕ) :
    fittIdealOfGen R g r = fittIdealOfGen R h r := by
  have h1 : fittIdealOfGen R (Fin.append h g) r = fittIdealOfGen R g r :=
    fittIdeal_ofGen_append_of_mem_span g h (fun _ => hg.symm ▸ Submodule.mem_top) r
  have h2 : fittIdealOfGen R (Fin.append g h) r = fittIdealOfGen R h r :=
    fittIdeal_ofGen_append_of_mem_span h g (fun _ => hh.symm ▸ Submodule.mem_top) r
  let e : Fin (m + n) ≃ Fin (n + m) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n))).trans finSumFinEquiv
  have hcomp : Fin.append h g = Fin.append g h ∘ e := by
    ext i
    rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
    · simp [e, Fin.append_left, Fin.append_right]
    · simp [e, Fin.append_left, Fin.append_right]
  rw [← h1, hcomp, fittIdeal_ofGen_comp_equiv, h2]

/-- The intrinsic **$r$-th higher Fitting ideal** $\mathrm{Fitt}_{r}^{R}(M)$. -/
@[expose]
noncomputable def fittIdealHigher (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (r : ℕ) : Ideal R :=
  sSup { I : Ideal R | ∃ (n : ℕ) (g : Fin n → M),
    Submodule.span R (Set.range g) = ⊤ ∧ I = fittIdealOfGen R g r }

/-- The intrinsic **zeroth Fitting ideal** $\mathrm{Fitt}_{0}^{R}(M)$. -/
noncomputable abbrev fittIdealZero (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Ideal R :=
  fittIdealHigher R M 0

/-- Characterization of the zeroth Fitting ideal as the $0$-th higher Fitting ideal. -/
theorem fittIdeal_zero_eq_higher (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] :
    fittIdealZero R M = fittIdealHigher R M 0 :=
  rfl

/-- Any finite generating tuple computes $\mathrm{Fitt}_{r}^{R}(M)$. -/
theorem fittIdeal_higher_eq_ofGen {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} {g : Fin n → M} (hg : Submodule.span R (Set.range g) = ⊤) (r : ℕ) :
    fittIdealHigher R M r = fittIdealOfGen R g r :=
  le_antisymm (sSup_le fun _ ⟨_, _, hh, hI⟩ => hI ▸ (fittIdeal_ofGen_eq hh hg r).le)
    (le_sSup ⟨n, g, hg, rfl⟩)

/-- Every subsingleton module has trivial Fitting ideal $\mathrm{Fitt}_{r}^{R}(M) = \top$. -/
@[simp]
theorem fittIdeal_higher_subsingleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] (r : ℕ) :
    fittIdealHigher R M r = ⊤ := by
  have hg : Submodule.span R (Set.range (Fin.elim0 : Fin 0 → M)) = ⊤ :=
    eq_top_iff.mpr fun x _ => (Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _
  rw [fittIdeal_higher_eq_ofGen hg r]
  have h0 : (0 : ℕ) - r = 0 := Nat.zero_sub r
  refine (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ?_)
  exact ⟨0, fun i => (h0 ▸ i).elim0, fun i => (h0 ▸ i).elim0,
    (fittIdeal_det_eq_one_of_zero h0 _).symm⟩

/-- **Monotonicity of Higher Fitting Ideals**:
$r \le s \implies \mathrm{Fitt}_{r}^{R}(M) \subseteq \mathrm{Fitt}_{s}^{R}(M)$. -/
theorem fittIdeal_higher_mono {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {r s : ℕ} (hrs : r ≤ s) :
    fittIdealHigher R M r ≤ fittIdealHigher R M s := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  rw [fittIdeal_higher_eq_ofGen hg r, fittIdeal_higher_eq_ofGen hg s]
  have hstep : ∀ t : ℕ, fittIdealOfGen R g t ≤ fittIdealOfGen R g (t + 1) := fun t => by
    by_cases ht : n ≤ t
    · have h2 : n - (t + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      have htop : fittIdealOfGen R g (t + 1) = ⊤ := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span
        ⟨0, fun i => (h2 ▸ i).elim0, fun i => (h2 ▸ i).elim0,
          (fittIdeal_det_eq_one_of_zero h2 _).symm⟩)
      rw [htop]; exact le_top
    · push Not at ht
      have hsub : n - t = (n - (t + 1)) + 1 := by omega
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨A, c, hrel, rfl⟩
      let e : Fin ((n - (t + 1)) + 1) ≃ Fin (n - t) := finCongr hsub.symm
      have hdet : (A.submatrix id c).det = ((A.submatrix e id).submatrix id (c ∘ e)).det := by
        have h1 : (A.submatrix e id).submatrix id (c ∘ e) = (A.submatrix id c).submatrix e e := by
          ext i j; simp
        rw [h1, Matrix.det_submatrix_equiv_self]
      rw [hdet, Matrix.det_succ_row_zero]
      refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact ⟨(A.submatrix e id).submatrix Fin.succ id, (c ∘ e) ∘ j.succAbove,
        fun i => hrel (e i.succ), rfl⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs; clear hrs
  induction d with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (hstep (r + k))

/-- **Isomorphism Invariance**: $M \simeq_{R} N \implies \mathrm{Fitt}_{r}^{R}(M) =
\mathrm{Fitt}_{r}^{R}(N)$. -/
theorem fittIdeal_higher_equiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] (e : M ≃ₗ[R] N) (r : ℕ) :
    fittIdealHigher R M r = fittIdealHigher R N r := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hge : Submodule.span R (Set.range (e ∘ g)) = ⊤ := by
    rw [Set.range_comp]
    exact (Submodule.map_span e.toLinearMap _).symm.trans (by
      rw [hg, Submodule.map_top, LinearEquiv.range])
  rw [fittIdeal_higher_eq_ofGen hg r, fittIdeal_higher_eq_ofGen hge r]
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨A, c, hrel, rfl⟩
    exact Ideal.subset_span ⟨A, c, fun i => by
      have := congrArg e (hrel i); simpa [map_sum, map_smul] using this, rfl⟩
  · rintro _ ⟨A, c, hrel, rfl⟩
    exact Ideal.subset_span ⟨A, c, fun i => e.injective (by
      simpa [map_sum, map_smul] using hrel i), rfl⟩

/-- Isomorphism invariance of zeroth Fitting ideals. -/
theorem fittIdeal_zero_equiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] (e : M ≃ₗ[R] N) :
    fittIdealZero R M = fittIdealZero R N :=
  fittIdeal_higher_equiv e 0

/-- **Annihilator Containment**: $\mathrm{Fitt}_{0}^{R}(M) \subseteq \mathrm{Ann}_{R}(M)$. -/
theorem fittIdeal_zero_le_annihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    fittIdealZero R M ≤ Module.annihilator R M := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  rw [fittIdeal_zero_eq_higher, fittIdeal_higher_eq_ofGen hg 0]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨A, c, hrel, rfl⟩
  rw [SetLike.mem_coe, Module.mem_annihilator]
  have hkill_g : ∀ j : Fin n, (A.submatrix id c).det • g j = 0 := fun j => by
    by_cases hsurj : Function.Surjective c
    · have hbij : Function.Bijective c := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      let e : Fin (n - 0) ≃ Fin n := Equiv.ofBijective c hbij
      let B : Matrix (Fin n) (Fin n) R := A.submatrix e.symm id
      have hdet : (A.submatrix id c).det = B.det := by
        have h1 : A.submatrix id c = B.submatrix e e := by ext a b; simp [B, e]
        rw [h1, Matrix.det_submatrix_equiv_self]
      rw [hdet]
      have hBrel : ∀ i : Fin n, ∑ l : Fin n, B i l • g l = 0 := fun i => hrel (e.symm i)
      have hadj := congrArg (fun M => ∑ l, M j l • g l) (Matrix.adjugate_mul B)
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hadj
      rw [← hadj]
      simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by rw [← Finset.smul_sum, hBrel k, smul_zero]
    · have hnotinj : ¬Function.Injective c := fun hinj =>
        hsurj (Finite.injective_iff_surjective.mp hinj)
      obtain ⟨a, b, hab, hne⟩ : ∃ a b, c a = c b ∧ a ≠ b := by
        by_contra hall; push Not at hall; exact hnotinj hall
      have hdet0 : (A.submatrix id c).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
      rw [hdet0, zero_smul]
  intro x
  have hx : x ∈ Submodule.span R (Set.range g) := hg.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (smul_zero _)
    (fun y z _ _ hy hz => by rw [smul_add, hy, hz, add_zero])
    (fun r y _ hy => by rw [smul_comm, hy, smul_zero]) hx
  rintro _ ⟨j, rfl⟩; exact hkill_g j

/-- **Fitting Ideal of a Cyclic Quotient**: $\mathrm{Fitt}_{0}^{R}(R / I) = I$. -/
@[simp]
theorem fittIdeal_zero_quot_ideal {R : Type*} [CommRing R] (I : Ideal R) :
    fittIdealZero R (R ⧸ I) = I := by
  let g : Fin 1 → R ⧸ I := fun _ => Ideal.Quotient.mk I 1
  have hg : Submodule.span R (Set.range g) = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [show Ideal.Quotient.mk I r = r • g 0 by simp [g, Algebra.smul_def]]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  rw [fittIdeal_zero_eq_higher, fittIdeal_higher_eq_ofGen hg 0]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨A, c, hrel, rfl⟩
    have h0 := hrel 0
    simp only [Fin.sum_univ_one, g] at h0
    have hc : c 0 = 0 := Subsingleton.elim _ _
    rw [Matrix.det_fin_one, Matrix.submatrix_apply, id_eq, hc]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [Algebra.smul_def] using h0)
  · intro a ha
    refine Ideal.subset_span ⟨Matrix.of fun _ _ => a, id, fun _ => ?_, ?_⟩
    · simp only [Fin.sum_univ_one, Matrix.of_apply, g]
      rw [show a • Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I a by simp [Algebra.smul_def]]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    · rw [Matrix.det_fin_one]; rfl

/-- **Higher Fitting Ideals of a Cyclic Quotient**: for $1 \le r$,
$\mathrm{Fitt}_{r}^{R}(R / I) = \top$. -/
theorem fittIdeal_higher_quot_ideal {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ} (hr : 1 ≤ r) :
    fittIdealHigher R (R ⧸ I) r = ⊤ := by
  let g : Fin 1 → R ⧸ I := fun _ => Ideal.Quotient.mk I 1
  have hg : Submodule.span R (Set.range g) = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [show Ideal.Quotient.mk I r' = r' • g 0 by simp [g, Algebra.smul_def]]
    exact Submodule.smul_mem _ r' (Submodule.subset_span ⟨0, rfl⟩)
  rw [fittIdeal_higher_eq_ofGen hg r]
  have h0 : 1 - r = 0 := Nat.sub_eq_zero_of_le hr
  refine (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ?_)
  exact ⟨0, fun i => (h0 ▸ i).elim0, fun i => (h0 ▸ i).elim0,
    (fittIdeal_det_eq_one_of_zero h0 _).symm⟩

/-- **Finite Presentation Formula**: if the rows of $B \in M_{m \times n}(R)$ generate all
relations of a generating tuple $g : \mathrm{Fin}\, n \to M$, then $\mathrm{Fitt}_{r}^{R}(M)$ is
generated by the $(n - r) \times (n - r)$ minors of $B$. -/
theorem fittIdeal_of_presentation {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {m n : ℕ} {g : Fin n → M} (hg : Submodule.span R (Set.range g) = ⊤)
    (B : Matrix (Fin m) (Fin n) R) (hBrel : ∀ i, ∑ j, B i j • g j = 0)
    (hBgen : ∀ v : Fin n → R, (∑ j, v j • g j = 0) →
      ∃ u : Fin m → R, ∀ j, v j = ∑ i, u i * B i j) (r : ℕ) :
    fittIdealHigher R M r = Ideal.span { d : R | ∃ (row : Fin (n - r) → Fin m)
      (col : Fin (n - r) → Fin n), d = (B.submatrix row col).det } := by
  rw [fittIdeal_higher_eq_ofGen hg r]
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨A, col, hrel, rfl⟩
    choose U hU using fun i => hBgen (A i) (hrel i)
    let k := n - r
    let I : Ideal R := Ideal.span { d : R | ∃ (row : Fin k → Fin m) (col' : Fin k → Fin n),
      d = (B.submatrix row col').det }
    have hmul : ∀ (S : Finset (Fin k)) (C : Matrix (Fin k) (Fin k) R),
        (∀ i ∉ S, ∃ t : Fin m, ∀ l, C i l = B t (col l)) →
        (∀ i ∈ S, ∀ l, C i l = ∑ t : Fin m, U i t * B t (col l)) → C.det ∈ I := fun S => by
      induction S using Finset.induction_on with
      | empty =>
        intro C hC _
        choose row hrow using fun i => hC i (Finset.notMem_empty i)
        have heq : C = B.submatrix row col := by ext i l; exact hrow i l
        rw [heq]; exact Ideal.subset_span ⟨row, col, rfl⟩
      | insert i₀ S' hi₀ ih =>
        intro C hnot hin
        have hrow_i₀ : C i₀ = ∑ t : Fin m, U i₀ t • fun l => B t (col l) := by
          ext l; simp [hin i₀ (Finset.mem_insert_self i₀ S'), Finset.sum_apply]
        have hC_eq : C = C.updateRow i₀ (∑ t : Fin m, U i₀ t • fun l => B t (col l)) := by
          ext i l; by_cases hi : i = i₀
          · subst hi; rw [Matrix.updateRow_self, ← hrow_i₀]
          · rw [Matrix.updateRow_ne hi]
        have hdet_fsum : ∀ (u : Finset (Fin m)),
            (C.updateRow i₀ (∑ t ∈ u, U i₀ t • fun l => B t (col l))).det =
              ∑ t ∈ u, (C.updateRow i₀ (U i₀ t • fun l => B t (col l))).det := fun u => by
          induction u using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact Matrix.det_eq_zero_of_row_eq_zero i₀ (fun j => by simp)
          | insert t' s ht' ihs =>
            rw [Finset.sum_insert ht', Finset.sum_insert ht', Matrix.det_updateRow_add, ihs]
        rw [hC_eq, hdet_fsum Finset.univ]
        refine Submodule.sum_mem I fun t _ => ?_
        rw [Matrix.det_updateRow_smul]
        refine Ideal.mul_mem_left I _ (ih _ (fun i hi => ?_) (fun i hi l => ?_))
        · by_cases hi0 : i = i₀
          · subst hi0; exact ⟨t, fun l => by simp⟩
          · rw [Matrix.updateRow_ne hi0]
            exact hnot i fun hm => (Finset.mem_insert.mp hm).elim hi0 hi
        · have hi0 : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          rw [Matrix.updateRow_ne hi0]
          exact hin i (Finset.mem_insert_of_mem hi) l
    exact hmul Finset.univ (A.submatrix id col) (fun i hi => (hi (Finset.mem_univ i)).elim)
      (fun i _ l => hU i (col l))
  · rintro _ ⟨row, col, rfl⟩
    exact Ideal.subset_span ⟨B.submatrix row id, col, fun i => hBrel (row i), rfl⟩

/-- **Square Presentation Formula**: if $M$ has an $n \times n$ relation matrix $B$ generating all
relations among $n$ generators, then $\mathrm{Fitt}_{0}^{R}(M) = (\det B)$. -/
theorem fittIdeal_zero_of_square_presentation {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {g : Fin n → M} (hg : Submodule.span R (Set.range g) = ⊤)
    (B : Matrix (Fin n) (Fin n) R) (hBrel : ∀ i, ∑ j, B i j • g j = 0)
    (hBgen : ∀ v : Fin n → R, (∑ j, v j • g j = 0) →
      ∃ u : Fin n → R, ∀ j, v j = ∑ i, u i * B i j) :
    fittIdealZero R M = Ideal.span ({B.det} : Set R) := by
  rw [fittIdeal_zero_eq_higher, fittIdeal_of_presentation hg B hBrel hBgen 0]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨row, col, rfl⟩
    by_cases hr : Function.Injective row
    · by_cases hc : Function.Injective col
      · let er : Equiv.Perm (Fin n) :=
          Equiv.ofBijective row ⟨hr, Finite.injective_iff_surjective.mp hr⟩
        let ec : Equiv.Perm (Fin n) :=
          Equiv.ofBijective col ⟨hc, Finite.injective_iff_surjective.mp hc⟩
        have hsub : B.submatrix row col = (B.submatrix er id).submatrix id ec := rfl
        rw [hsub, Matrix.det_permute', Matrix.det_permute]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · obtain ⟨a, b, hab, hne⟩ : ∃ a b, col a = col b ∧ a ≠ b := by
          by_contra hall; push Not at hall; exact hc hall
        have hdet0 : (B.submatrix row col).det = 0 := by
          rw [← Matrix.det_transpose]
          exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
        rw [hdet0]; exact Ideal.zero_mem _
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, row a = row b ∧ a ≠ b := by
        by_contra hall; push Not at hall; exact hr hall
      have hdet0 : (B.submatrix row col).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
      rw [hdet0]; exact Ideal.zero_mem _
  · exact Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span ⟨id, id, by simp⟩)

/-- **Exact Base-Change Compatibility for Quotient Rings**:
for every ideal $I \subseteq R$ and finitely generated $R$-module $M$,
$\mathrm{Fitt}_{r}^{R / I}(M / I M) = \mathrm{Fitt}_{r}^{R}(M) \cdot (R / I)$. -/
theorem fittIdeal_baseChange_quot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) (r : ℕ) :
    fittIdealHigher (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) r =
      (fittIdealHigher R M r).map (Ideal.Quotient.mk I) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let N : Submodule R M := I • (⊤ : Submodule R M)
  let gbar : Fin n → M ⧸ N := fun j => Submodule.Quotient.mk (g j)
  have hgbar : Submodule.span (R ⧸ I) (Set.range gbar) = ⊤ := eq_top_iff.mpr fun y _ => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N y
    have hm : m ∈ Submodule.span R (Set.range g) := hg.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simpa [Submodule.Quotient.mk_add] using Submodule.add_mem _ ha hb)
      (fun s a _ ha => by
        have hsm : Submodule.Quotient.mk (s • a) =
            (Ideal.Quotient.mk I s) • (Submodule.Quotient.mk a : M ⧸ N) := rfl
        rw [hsm]; exact Submodule.smul_mem _ _ ha) hm
    rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
  have hmem_N : ∀ m ∈ N, ∃ a : Fin n → R, (∀ j, a j ∈ I) ∧ ∑ j, a j • g j = m := by
    intro m hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro c hc y _
      obtain ⟨d, hd⟩ := fittIdeal_mem_span_range (hg.symm ▸ Submodule.mem_top : y ∈ _)
      refine ⟨fun j => c * d j, fun j => Ideal.mul_mem_right _ I hc, ?_⟩
      rw [← hd, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => mul_smul c (d j) (g j)
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, fun j => Ideal.add_mem I (ha j) (hb j), by
        simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  rw [fittIdeal_higher_eq_ofGen hgbar r, fittIdeal_higher_eq_ofGen hg r, fittIdealOfGen,
    fittIdealOfGen, Ideal.map_span]
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨Abar, c, hrel, rfl⟩
    choose A0 hA0 using fun i j => Ideal.Quotient.mk_surjective (Abar i j)
    have hlift : ∀ i, ∃ a : Fin n → R, (∀ j, a j ∈ I) ∧
        ∑ j, (A0 i j - a j) • g j = 0 := fun i => by
      have hmem : ∑ j, A0 i j • g j ∈ N := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change N.mkQ (∑ j, A0 i j • g j) = 0
        have hsm : ∀ j, N.mkQ (A0 i j • g j) = Abar i j • gbar j := fun j => by
          rw [← hA0 i j]; rfl
        rw [map_sum]; simpa only [hsm] using hrel i
      obtain ⟨a, haI, hasum⟩ := hmem_N _ hmem
      exact ⟨a, haI, by simp [sub_smul, Finset.sum_sub_distrib, hasum]⟩
    choose a haI harel using hlift
    let A : Matrix (Fin (n - r)) (Fin n) R := Matrix.of fun i j => A0 i j - a i j
    have hmapA : A.map (Ideal.Quotient.mk I) = Abar := by
      ext i j; simp [A, hA0 i j, Ideal.Quotient.eq_zero_iff_mem.mpr (haI i j)]
    have hdet : (Abar.submatrix id c).det = Ideal.Quotient.mk I ((A.submatrix id c).det) := by
      have hsub : Abar.submatrix id c =
          (Ideal.Quotient.mk I).mapMatrix (A.submatrix id c) := by
        rw [← hmapA]; rfl
      rw [hsub]; exact (RingHom.map_det (Ideal.Quotient.mk I) (A.submatrix id c)).symm
    rw [hdet]
    exact Ideal.subset_span ⟨(A.submatrix id c).det, ⟨A, c, harel, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨A, c, hrel, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨A.map (Ideal.Quotient.mk I), c, fun i => ?_, ?_⟩
    · have h0 : N.mkQ (∑ j, A i j • g j) = (0 : M ⧸ N) := by rw [hrel i, map_zero]
      rw [map_sum] at h0; simpa [gbar] using h0
    · exact RingHom.map_det (Ideal.Quotient.mk I) (A.submatrix id c)

/-- Exact quotient base-change compatibility for zeroth Fitting ideals. -/
theorem fittIdeal_zero_baseChange_quot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) :
    fittIdealZero (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))) =
      (fittIdealZero R M).map (Ideal.Quotient.mk I) :=
  fittIdeal_baseChange_quot I 0

/-- **Exact Base-Change Compatibility Modulo a Non-Zero-Divisor $f \in R$**:
$\mathrm{Fitt}_{0}^{R/(f)}(M / f M) = \mathrm{Fitt}_{0}^{R}(M) \bmod (f)$. -/
theorem fittIdeal_baseChange_nonZeroDivisor {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] {f : R} (_hf : f ∈ nonZeroDivisors R) :
    fittIdealZero (R ⧸ Ideal.span ({f} : Set R))
      (M ⧸ (Ideal.span ({f} : Set R) • (⊤ : Submodule R M))) =
      (fittIdealZero R M).map (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) :=
  fittIdeal_zero_baseChange_quot (Ideal.span ({f} : Set R))

/-- **Ring-Isomorphism Transport of Zeroth Fitting Ideals**:
if $e : R \simeq S$ is a ring isomorphism compatible with $R$- and $S$-module structures on $M$,
then $\mathrm{Fitt}_{0}^{S}(M) = e(\mathrm{Fitt}_{0}^{R}(M))$. -/
theorem fittIdeal_zero_map_ringEquiv {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M]
    [Module R M] [Module S M] [Module.Finite R M] (e : R ≃+* S)
    (hsm : ∀ (r : R) (m : M), r • m = e r • m) :
    fittIdealZero S M = (fittIdealZero R M).map e.toRingHom := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hgS : Submodule.span S (Set.range g) = ⊤ := eq_top_iff.mpr fun m _ => by
    obtain ⟨a, ha⟩ := fittIdeal_mem_span_range (hg.symm ▸ Submodule.mem_top : m ∈ _)
    rw [← ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [fittIdeal_zero_eq_higher, fittIdeal_zero_eq_higher, fittIdeal_higher_eq_ofGen hgS 0,
    fittIdeal_higher_eq_ofGen hg 0, fittIdealOfGen, fittIdealOfGen, Ideal.map_span]
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨A, c, hrel, rfl⟩
    refine Ideal.subset_span ⟨((A.map e.symm.toRingHom).submatrix id c).det,
      ⟨A.map e.symm.toRingHom, c, fun i => ?_, rfl⟩, ?_⟩
    · simpa [hsm] using hrel i
    · have hsub : e.toRingHom.mapMatrix ((A.map e.symm.toRingHom).submatrix id c) =
          A.submatrix id c := by ext i j; simp
      rw [← hsub]; exact RingHom.map_det e.toRingHom _
  · rintro _ ⟨_, ⟨A, c, hrel, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨A.map e.toRingHom, c, fun i => ?_, ?_⟩
    · simpa [hsm] using hrel i
    · exact RingHom.map_det e.toRingHom (A.submatrix id c)

/-- **Exact Localization of Higher Fitting Ideals**:
$\mathrm{Fitt}_{r}^{S^{-1} R}(S^{-1} M) = S^{-1} \mathrm{Fitt}_{r}^{R}(M)$. -/
theorem fittIdeal_localized {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (S : Submonoid R) (r : ℕ) :
    fittIdealHigher (Localization S) (LocalizedModule S M) r =
      (fittIdealHigher R M r).map (algebraMap R (Localization S)) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let gS : Fin n → LocalizedModule S M := fun j => LocalizedModule.mk (g j) 1
  have hgS : Submodule.span (Localization S) (Set.range gS) = ⊤ := eq_top_iff.mpr fun z _ => by
    induction z using LocalizedModule.induction_on with | h m t =>
    have hm : m ∈ Submodule.span R (Set.range g) := hg.symm ▸ Submodule.mem_top
    have hmk1 : LocalizedModule.mk m 1 ∈ Submodule.span (Localization S) (Set.range gS) := by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        have hadd : LocalizedModule.mk (a + b) (1 : S) =
            LocalizedModule.mk a 1 + LocalizedModule.mk b 1 := by
          rw [LocalizedModule.mk_add_mk]; simp
        rw [hadd]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha => by
          have hsm : LocalizedModule.mk (c • a) (1 : S) =
              algebraMap R (Localization S) c • LocalizedModule.mk a 1 := by
            rw [algebraMap_smul, LocalizedModule.smul'_mk]
          rw [hsm]; exact Submodule.smul_mem _ _ ha) hm
      rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    have ht_eq : LocalizedModule.mk m t = Localization.mk 1 t • LocalizedModule.mk m 1 := by
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [ht_eq]; exact Submodule.smul_mem _ _ hmk1
  rw [fittIdeal_higher_eq_ofGen hgS r, fittIdeal_higher_eq_ofGen hg r, fittIdealOfGen,
    fittIdealOfGen, Ideal.map_span]
  apply le_antisymm <;> refine Ideal.span_le.mpr ?_
  · rintro _ ⟨AS, c, hrel, rfl⟩
    have hmk_surj : ∀ z : Localization S, ∃ (a : R) (u : S), Localization.mk a u = z := fun z =>
      Localization.induction_on z fun ⟨a, u⟩ => ⟨a, u, rfl⟩
    have hrow_clear : ∀ i : Fin (n - r), ∃ (u : S) (v : Fin n → R),
        (∀ j, AS i j = Localization.mk (v j) u) ∧ ∑ j, v j • g j = 0 := fun i => by
      choose num den hnd using fun j => hmk_surj (AS i j)
      let s0 : S := ∏ j : Fin n, den j
      let w : Fin n → R := fun j => num j * ((∏ l ∈ Finset.univ.erase j, den l : S) : R)
      have hAs : ∀ j, AS i j = Localization.mk (w j) s0 := fun j => by
        rw [← hnd j, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        have hprod : (den j : R) * ((∏ l ∈ Finset.univ.erase j, den l : S) : R) = (s0 : R) := by
          dsimp only [s0]; rw [← Submonoid.coe_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        simp only [OneMemClass.coe_one, one_mul, w]; rw [← hprod]; ring
      have hsum_mk : LocalizedModule.mk (∑ j, w j • g j) s0 = 0 := by
        have hgen : ∀ u : Finset (Fin n),
            LocalizedModule.mk (∑ j ∈ u, w j • g j) s0 =
              ∑ j ∈ u, Localization.mk (w j) s0 • gS j := fun u => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert a B ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, LocalizedModule.mk_smul_mk,
              mul_one, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            exact ⟨1, by simp [smul_add, mul_smul]⟩
        rw [hgen Finset.univ]; simpa only [← hAs] using hrel i
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hsum_mk
      obtain ⟨t, ht⟩ := hsum_mk
      simp only [one_smul, smul_zero, Submonoid.smul_def] at ht
      refine ⟨t * s0, fun j => (t : R) * w j, fun j => ?_, by
        simpa [Finset.smul_sum, mul_smul] using ht⟩
      rw [hAs j, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_assoc, mul_comm (t : R)]⟩
    choose u v huv hvrel using hrow_clear
    let A : Matrix (Fin (n - r)) (Fin n) R := Matrix.of v
    have hscale : AS.submatrix id c =
        Matrix.diagonal (fun i => Localization.mk 1 (u i)) *
          (algebraMap R (Localization S)).mapMatrix (A.submatrix id c) := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, RingHom.mapMatrix_apply,
        Matrix.map_apply, A, Matrix.of_apply, huv i (c j), ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, one_mul, mul_one]
    rw [hscale, Matrix.det_mul, ← RingHom.map_det]
    exact Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨(A.submatrix id c).det, ⟨A, c, hvrel, rfl⟩, rfl⟩)
  · rintro _ ⟨_, ⟨A, c, hrel, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨A.map (algebraMap R (Localization S)), c, fun i => ?_, ?_⟩
    · have hgen : ∀ u : Finset (Fin n),
          ∑ j ∈ u, algebraMap R (Localization S) (A i j) • gS j =
            LocalizedModule.mk (∑ j ∈ u, A i j • g j) (1 : S) := fun u => by
        induction u using Finset.induction_on with
        | empty => simp
        | insert a B ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, algebraMap_smul,
            LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk]; simp
      simp only [Matrix.map_apply, hgen Finset.univ, hrel i, LocalizedModule.zero_mk]
    · exact RingHom.map_det (algebraMap R (Localization S)) (A.submatrix id c)

/-- Exact localization of zeroth Fitting ideals. -/
theorem fittIdeal_zero_localized {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (S : Submonoid R) :
    fittIdealZero (Localization S) (LocalizedModule S M) =
      (fittIdealZero R M).map (algebraMap R (Localization S)) :=
  fittIdeal_localized S 0

/-- **Product Multiplicativity of Zeroth Fitting Ideals**:
$\mathrm{Fitt}_{0}^{R}(M \times N) = \mathrm{Fitt}_{0}^{R}(M) \cdot \mathrm{Fitt}_{0}^{R}(N)$. -/
theorem fittIdeal_zero_prod {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] :
    fittIdealZero R (M × N) = fittIdealZero R M * fittIdealZero R N := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨m, h, hh⟩ := Module.Finite.exists_fin (R := R) (M := N)
  let gh : Fin (n + m) → M × N := Fin.append (fun i => (g i, 0)) (fun j => (0, h j))
  have hgh : Submodule.span R (Set.range gh) = ⊤ := eq_top_iff.mpr fun ⟨x, y⟩ _ => by
    have hx : (x, (0 : N)) ∈ Submodule.span R (Set.range gh) := by
      obtain ⟨a, ha⟩ := fittIdeal_mem_span_range (hg.symm ▸ Submodule.mem_top : x ∈ _)
      have hsum : (x, (0 : N)) = ∑ i : Fin n, a i • gh (Fin.castAdd m i) := by
        rw [← ha]; apply Prod.ext <;> simp [gh, Prod.fst_sum, Prod.snd_sum]
      rw [hsum]; exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd m i, rfl⟩)
    have hy : ((0 : M), y) ∈ Submodule.span R (Set.range gh) := by
      obtain ⟨b, hb⟩ := fittIdeal_mem_span_range (hh.symm ▸ Submodule.mem_top : y ∈ _)
      have hsum : ((0 : M), y) = ∑ j : Fin m, b j • gh (Fin.natAdd n j) := by
        rw [← hb]; apply Prod.ext <;> simp [gh, Prod.fst_sum, Prod.snd_sum]
      rw [hsum]; exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd n j, rfl⟩)
    simpa using Submodule.add_mem _ hx hy
  rw [fittIdeal_zero_eq_higher, fittIdeal_zero_eq_higher, fittIdeal_zero_eq_higher,
    fittIdeal_higher_eq_ofGen hgh 0, fittIdeal_higher_eq_ofGen hg 0,
    fittIdeal_higher_eq_ofGen hh 0]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨C, c, hrel, rfl⟩
    by_cases hc : Function.Injective c
    · let ec : Equiv.Perm (Fin (n + m)) :=
        Equiv.ofBijective c ⟨hc, Finite.injective_iff_surjective.mp hc⟩
      have hdet_c : (C.submatrix id c).det = (Equiv.Perm.sign ec : R) * C.det :=
        Matrix.det_permute' ec C
      rw [hdet_c]; refine Ideal.mul_mem_left _ _ ?_
      have hrel1 : ∀ i : Fin (n + m), ∑ a : Fin n, C i (Fin.castAdd m a) • g a = 0 := fun i => by
        have h1 := congrArg Prod.fst (hrel i)
        rw [Fin.sum_univ_add, Prod.fst_add, Prod.fst_sum, Prod.fst_sum] at h1
        simpa [gh] using h1
      have hrel2 : ∀ i : Fin (n + m), ∑ b : Fin m, C i (Fin.natAdd n b) • h b = 0 := fun i => by
        have h2 := congrArg Prod.snd (hrel i)
        rw [Fin.sum_univ_add, Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at h2
        simpa [gh] using h2
      let rowL : Fin (n + m) → Fin (n + m) → R := fun i j => if j.1 < n then C i j else 0
      let rowR : Fin (n + m) → Fin (n + m) → R := fun i j => if j.1 < n then 0 else C i j
      have hsplit_det : ∀ (S : Finset (Fin (n + m))) (D : Matrix (Fin (n + m)) (Fin (n + m)) R),
          (∀ i ∉ S, D i = rowL i ∨ D i = rowR i) →
          (∀ i ∈ S, D i = rowL i + rowR i) →
          D.det ∈ fittIdealOfGen R g 0 * fittIdealOfGen R h 0 := fun S => by
        induction S using Finset.induction_on with
        | empty =>
          intro D hD _
          classical
          let T : Finset (Fin (n + m)) := Finset.univ.filter fun i => D i = rowL i
          have hTc : ∀ i ∉ T, D i = rowR i := fun i hi =>
            (hD i (Finset.notMem_empty i)).resolve_left (by simpa [T] using hi)
          have hT : ∀ i ∈ T, D i = rowL i := fun i hi => (Finset.mem_filter.mp hi).2
          by_cases hcard : T.card = n
          · let TS : Set (Fin (n + m)) := (T : Set (Fin (n + m)))
            have hcard1 : Fintype.card TS = n := by simpa [TS] using hcard
            have hcard2 : Fintype.card (TSᶜ : Set (Fin (n + m))) = m := by
              have h1 := Fintype.card_compl_set TS
              rw [Fintype.card_fin, hcard1] at h1; omega
            let e1 : Fin n ≃ TS := (Fintype.equivFinOfCardEq hcard1).symm
            let e2 : Fin m ≃ (TSᶜ : Set (Fin (n + m))) := (Fintype.equivFinOfCardEq hcard2).symm
            let eS : Fin n ⊕ Fin m ≃ Fin (n + m) :=
              (Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl TS)
            let er : Equiv.Perm (Fin (n + m)) := finSumFinEquiv.symm.trans eS
            have hDperm : (D.submatrix er id).det = (Equiv.Perm.sign er : R) * D.det :=
              Matrix.det_permute er D
            have hD_inv : D.det = (Equiv.Perm.sign er : R) * (D.submatrix er id).det := by
              rw [hDperm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
                Units.val_one, Int.cast_one, one_mul]
            rw [hD_inv]; refine Ideal.mul_mem_left _ _ ?_
            let P : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => C (e1 a).1 (Fin.castAdd m b)
            let Q : Matrix (Fin m) (Fin m) R := Matrix.of fun a b => C (e2 a).1 (Fin.natAdd n b)
            have hblock : (D.submatrix er id).submatrix finSumFinEquiv finSumFinEquiv =
                Matrix.fromBlocks P 0 0 Q := by
              ext (a | a) (b | b)
              · have ha : er (Fin.castAdd m a) = (e1 a).1 := by
                  change er (finSumFinEquiv (Sum.inl a)) = (e1 a).1; simp [er, eS]
                simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, id_eq, ha,
                  Matrix.fromBlocks_apply₁₁, P, Matrix.of_apply]
                exact (congrFun (hT (e1 a).1 (e1 a).2) (Fin.castAdd m b)).trans
                  (by simp [rowL, b.2])
              · have ha : er (Fin.castAdd m a) = (e1 a).1 := by
                  change er (finSumFinEquiv (Sum.inl a)) = (e1 a).1; simp [er, eS]
                simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left,
                  finSumFinEquiv_apply_right, id_eq, ha, Matrix.fromBlocks_apply₁₂,
                  Matrix.zero_apply]
                exact (congrFun (hT (e1 a).1 (e1 a).2) (Fin.natAdd n b)).trans (by simp [rowL])
              · have ha : er (Fin.natAdd n a) = (e2 a).1 := by
                  change er (finSumFinEquiv (Sum.inr a)) = (e2 a).1; simp [er, eS]
                have hnot : (e2 a).1 ∉ T := (e2 a).2
                simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right,
                  finSumFinEquiv_apply_left, id_eq, ha, Matrix.fromBlocks_apply₂₁,
                  Matrix.zero_apply]
                exact (congrFun (hTc (e2 a).1 hnot) (Fin.castAdd m b)).trans (by simp [rowR, b.2])
              · have ha : er (Fin.natAdd n a) = (e2 a).1 := by
                  change er (finSumFinEquiv (Sum.inr a)) = (e2 a).1; simp [er, eS]
                have hnot : (e2 a).1 ∉ T := (e2 a).2
                simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, id_eq, ha,
                  Matrix.fromBlocks_apply₂₂, Q, Matrix.of_apply]
                exact (congrFun (hTc (e2 a).1 hnot) (Fin.natAdd n b)).trans (by simp [rowR])
            have hdet_eq : (D.submatrix er id).det = P.det * Q.det := by
              rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock,
                Matrix.det_fromBlocks_zero₂₁]
            rw [hdet_eq]
            exact Ideal.mul_mem_mul
              (Ideal.subset_span ⟨P, id, fun a => hrel1 (e1 a).1, by simp⟩)
              (Ideal.subset_span ⟨Q, id, fun a => hrel2 (e2 a).1, by simp⟩)
          · have hD0 : D.det = 0 := by
              rw [Matrix.det_apply]
              refine Finset.sum_eq_zero fun σ _ => ?_
              suffices h0 : ∏ j : Fin (n + m), D (σ j) j = 0 by rw [h0, smul_zero]
              rcases lt_or_gt_of_ne hcard with hlt | hgt
              · have hex : ∃ a : Fin n, σ (Fin.castAdd m a) ∉ T := by
                  by_contra hall; push Not at hall
                  have hsub : Finset.univ.image (σ ∘ Fin.castAdd m) ⊆ T :=
                    Finset.image_subset_iff.mpr fun a _ => hall a
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injective _
                    (σ.injective.comp (Fin.castAdd_injective n m)), Finset.card_univ,
                    Fintype.card_fin] at hle
                  omega
                obtain ⟨a, ha⟩ := hex
                refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd m a)) ?_
                have hrow : D (σ (Fin.castAdd m a)) (Fin.castAdd m a) =
                    rowR (σ (Fin.castAdd m a)) (Fin.castAdd m a) :=
                  congrFun (hTc _ ha) _
                simp [hrow, rowR, a.2]
              · have hex : ∃ b : Fin m, σ (Fin.natAdd n b) ∈ T := by
                  by_contra hall; push Not at hall
                  have hsub : Finset.univ.image (σ ∘ Fin.natAdd n) ⊆ Tᶜ :=
                    Finset.image_subset_iff.mpr fun b _ => Finset.mem_compl.mpr (hall b)
                  have hle := Finset.card_le_card hsub
                  rw [Finset.card_image_of_injective _
                    (σ.injective.comp (Fin.natAdd_injective m n)), Finset.card_univ,
                    Fintype.card_fin] at hle
                  have hsum := Finset.card_add_card_compl T; rw [Fintype.card_fin] at hsum; omega
                obtain ⟨b, hb⟩ := hex
                refine Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n b)) ?_
                have hrow : D (σ (Fin.natAdd n b)) (Fin.natAdd n b) =
                    rowL (σ (Fin.natAdd n b)) (Fin.natAdd n b) :=
                  congrFun (hT _ hb) _
                simp [hrow, rowL]
            rw [hD0]; exact Ideal.zero_mem _
        | insert i₀ S' hi₀ ih =>
          intro D hnot hin
          have hDeq : D = D.updateRow i₀ (rowL i₀ + rowR i₀) := by
            ext i j; by_cases hi : i = i₀
            · rw [hi, Matrix.updateRow_self, hin i₀ (Finset.mem_insert_self i₀ S')]
            · rw [Matrix.updateRow_ne hi]
          rw [hDeq, Matrix.det_updateRow_add]
          refine Ideal.add_mem _ (ih _ (fun i hi => ?_) (fun i hi => ?_))
            (ih _ (fun i hi => ?_) (fun i hi => ?_))
          · by_cases hi0 : i = i₀
            · subst hi0; exact Or.inl (by simp)
            · rw [Matrix.updateRow_ne hi0]
              exact hnot i fun hm => (Finset.mem_insert.mp hm).elim hi0 hi
          · have hi0 : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
            rw [Matrix.updateRow_ne hi0]; exact hin i (Finset.mem_insert_of_mem hi)
          · by_cases hi0 : i = i₀
            · subst hi0; exact Or.inr (by simp)
            · rw [Matrix.updateRow_ne hi0]
              exact hnot i fun hm => (Finset.mem_insert.mp hm).elim hi0 hi
          · have hi0 : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
            rw [Matrix.updateRow_ne hi0]; exact hin i (Finset.mem_insert_of_mem hi)
      exact hsplit_det Finset.univ C (fun i hi => (hi (Finset.mem_univ i)).elim) (fun i _ => by
        ext j; simp only [Pi.add_apply, rowL, rowR]; split_ifs <;> simp)
    · obtain ⟨a, b, hab, hne⟩ : ∃ a b, c a = c b ∧ a ≠ b := by
        by_contra hall; push Not at hall; exact hc hall
      have hdet0 : (C.submatrix id c).det = 0 := by
        rw [← Matrix.det_transpose]
        exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
      rw [hdet0]; exact Ideal.zero_mem _
  · rw [fittIdealOfGen, fittIdealOfGen, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨A, cA, hrelA, rfl⟩, _, ⟨B, cB, hrelB, rfl⟩, rfl⟩
    let blk : Matrix (Fin (n + m)) (Fin (n + m)) R :=
      (Matrix.fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let c : Fin (n + m) → Fin (n + m) :=
      finSumFinEquiv ∘ Sum.map cA cB ∘ finSumFinEquiv.symm
    refine Ideal.subset_span ⟨blk, c, fun i => ?_, ?_⟩
    · rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
      · have h1 : ∀ x : Fin n, blk (finSumFinEquiv (Sum.inl a)) (Fin.castAdd m x) = A a x := by
          intro x; dsimp only [blk]
          have hx : finSumFinEquiv.symm (Fin.castAdd m x) = Sum.inl x :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          simp [hx]
        have h2 : ∀ y : Fin m, blk (finSumFinEquiv (Sum.inl a)) (Fin.natAdd n y) = 0 := by
          intro y; dsimp only [blk]
          have hy : finSumFinEquiv.symm (Fin.natAdd n y) = Sum.inr y :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          simp [hy]
        rw [Fin.sum_univ_add]
        simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero, gh, Fin.append_left]
        apply Prod.ext
        · simpa [Prod.fst_sum] using hrelA a
        · simp [Prod.snd_sum]
      · have h1 : ∀ x : Fin n, blk (finSumFinEquiv (Sum.inr b)) (Fin.castAdd m x) = 0 := by
          intro x; dsimp only [blk]
          have hx : finSumFinEquiv.symm (Fin.castAdd m x) = Sum.inl x :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          simp [hx]
        have h2 : ∀ y : Fin m, blk (finSumFinEquiv (Sum.inr b)) (Fin.natAdd n y) = B b y := by
          intro y; dsimp only [blk]
          have hy : finSumFinEquiv.symm (Fin.natAdd n y) = Sum.inr y :=
            finSumFinEquiv.symm_apply_eq.mpr rfl
          simp [hy]
        rw [Fin.sum_univ_add]
        simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add, gh, Fin.append_right]
        apply Prod.ext
        · simp [Prod.fst_sum]
        · simpa [Prod.snd_sum] using hrelB b
    · have hsub : (blk.submatrix id c).submatrix finSumFinEquiv finSumFinEquiv =
          Matrix.fromBlocks (A.submatrix id cA) 0 0 (B.submatrix id cB) := by
        ext (a | a) (b | b) <;> simp [blk, c]
      rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hsub, Matrix.det_fromBlocks_zero₂₁]

end CommRingFitting

/-! ### Section 2: Fitting Ideals over Discrete Valuation Rings $\mathcal{O}$ -/

section DVRFitting

private noncomputable def fittIdeal_directSum_succ_equiv {R : Type*} [CommRing R] {k : ℕ}
    (N : Fin (k + 1) → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    (⨁ j : Fin (k + 1), N j) ≃ₗ[R] N 0 × (⨁ j : Fin k, N j.succ) :=
  let ePi : (∀ j : Fin (k + 1), N j) ≃ₗ[R] N 0 × (∀ j : Fin k, N j.succ) :=
    { toFun := fun f => (f 0, fun j => f j.succ)
      invFun := fun ⟨x0, xs⟩ => Fin.cases x0 xs
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl) }
  ((DirectSum.linearEquivFunOnFintype R (Fin (k + 1)) N).trans ePi).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R (N 0))
      (DirectSum.linearEquivFunOnFintype R (Fin k) (fun j => N j.succ)).symm)

private lemma fittIdeal_length_directSum_fin {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (N : Fin k → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      Module.length R (⨁ j : Fin k, N j) = ∑ j : Fin k, Module.length R (N j) := by
  intro k; induction k with
  | zero =>
    intro N _ _
    have _ : Subsingleton (⨁ j : Fin 0, N j) := ⟨fun a b => DirectSum.ext fun j => j.elim0⟩
    simp [Module.length_eq_zero]
  | succ k ih =>
    intro N _ _
    rw [(fittIdeal_directSum_succ_equiv N).length_eq, Module.length_prod,
      ih (fun j => N j.succ), Fin.sum_univ_succ]

private lemma fittIdeal_length_directSum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.length R (⨁ i, M i) = ∑ i, Module.length R (M i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [(DirectSum.lequivCongrLeft R e).length_eq,
    ← Equiv.sum_comp e.symm (fun i => Module.length R (M i))]
  exact fittIdeal_length_directSum_fin (Fintype.card ι) (fun j => M (e.symm j))

private lemma fittIdeal_zero_directSum_fin {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (N : Fin k → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
      [∀ i, Module.Finite R (N i)],
      fittIdealZero R (⨁ j : Fin k, N j) = ∏ j : Fin k, fittIdealZero R (N j) := by
  intro k; induction k with
  | zero =>
    intro N _ _ _
    have _ : Subsingleton (⨁ j : Fin 0, N j) := ⟨fun a b => DirectSum.ext fun j => j.elim0⟩
    simp
  | succ k ih =>
    intro N _ _ _
    have _ : Module.Finite R (⨁ j : Fin (k + 1), N j) :=
      Module.Finite.equiv (DirectSum.linearEquivFunOnFintype R _ N).symm
    have _ : Module.Finite R (⨁ j : Fin k, N j.succ) :=
      Module.Finite.equiv (DirectSum.linearEquivFunOnFintype R _ (fun j : Fin k => N j.succ)).symm
    rw [fittIdeal_zero_equiv (fittIdeal_directSum_succ_equiv N), fittIdeal_zero_prod,
      ih (fun j => N j.succ), Fin.prod_univ_succ]

/-- **Direct-Sum Multiplicativity of Zeroth Fitting Ideals**:
$\mathrm{Fitt}_{0}^{R}(\bigoplus_{i} M_{i}) = \prod_{i} \mathrm{Fitt}_{0}^{R}(M_{i})$. -/
theorem fittIdeal_zero_directSum {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] :
    fittIdealZero R (⨁ i, M i) = ∏ i, fittIdealZero R (M i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eqv : (⨁ i, M i) ≃ₗ[R] (⨁ j : Fin (Fintype.card ι), M (e.symm j)) :=
    DirectSum.lequivCongrLeft R e
  have _ : Module.Finite R (⨁ i, M i) :=
    Module.Finite.equiv (DirectSum.linearEquivFunOnFintype R _ M).symm
  rw [fittIdeal_zero_equiv eqv, ← Equiv.prod_comp e.symm (fun i => fittIdealZero R (M i))]
  exact fittIdeal_zero_directSum_fin (Fintype.card ι) (fun j => M (e.symm j))

/-- **Fitting Ideal over a DVR Equals $\varpi^{\mathrm{length}_{\mathcal{O}}(M)}$**:
for every finitely generated torsion module $M$ over a discrete valuation ring $\mathcal{O}$ with
uniformizer $\varpi$,
$\mathrm{Fitt}_{0}^{\mathcal{O}}(M) = (\varpi^{\mathrm{length}_{\mathcal{O}}(M)})$. -/
theorem fittIdeal_dvr_eq_pow_length {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    (hT : Module.IsTorsion 𝒪 M) {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    fittIdealZero 𝒪 M = Ideal.span ({ϖ ^ (Module.length 𝒪 M).toNat} : Set 𝒪) := by
  obtain ⟨ι, _, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_directSum_of_isTorsion hT
  have hspan_eq : ∀ i : ι, (𝒪 ∙ p i ^ e i) = Ideal.span ({ϖ ^ e i} : Set 𝒪) := fun i => by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪 (hp i) hϖ
    simpa [Ideal.submodule_span_eq] using Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ e i, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  have hlen : Module.length 𝒪 M = ((∑ i : ι, e i : ℕ) : ℕ∞) := by
    rw [eqv.length_eq, fittIdeal_length_directSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Submodule.quotEquivOfEq _ _ (hspan_eq i)).length_eq,
      mainConjBase_dvr_length_quot_pow hϖ (e i)]
  have htoNat : (Module.length 𝒪 M).toNat = ∑ i : ι, e i := by rw [hlen, ENat.toNat_natCast]
  rw [htoNat, fittIdeal_zero_equiv eqv, fittIdeal_zero_directSum]
  have hprod : (∏ i : ι, fittIdealZero 𝒪 (𝒪 ⧸ (𝒪 ∙ p i ^ e i))) =
      ∏ i : ι, Ideal.span ({ϖ ^ e i} : Set 𝒪) := Finset.prod_congr rfl fun i _ => by
    rw [fittIdeal_zero_equiv (Submodule.quotEquivOfEq _ _ (hspan_eq i)), fittIdeal_zero_quot_ideal]
  rw [hprod]
  classical
  have hsp_prod : ∀ s : Finset ι,
      ∏ i ∈ s, Ideal.span ({ϖ ^ e i} : Set 𝒪) = Ideal.span ({ϖ ^ (∑ i ∈ s, e i)} : Set 𝒪) :=
    fun s => by
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        Ideal.span_singleton_mul_span_singleton, pow_add]
  exact hsp_prod Finset.univ

private lemma fittIdeal_dvr_length_ne_top {𝒪 N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup N] [Module 𝒪 N] [Module.Finite 𝒪 N]
    (hTN : Module.IsTorsion 𝒪 N) :
    Module.length 𝒪 N ≠ ⊤ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨ι, _, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_directSum_of_isTorsion hTN
  rw [eqv.length_eq, fittIdeal_length_directSum]
  have hterm : ∀ i : ι, Module.length 𝒪 (𝒪 ⧸ (𝒪 ∙ p i ^ e i)) ≠ ⊤ := fun i => by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪 (hp i) hϖ
    have heqI : (𝒪 ∙ p i ^ e i) = Ideal.span ({ϖ ^ e i} : Set 𝒪) := by
      simpa [Ideal.submodule_span_eq] using Ideal.span_singleton_eq_span_singleton.mpr
        ⟨u ^ e i, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
    rw [(Submodule.quotEquivOfEq _ _ heqI).length_eq, mainConjBase_dvr_length_quot_pow hϖ]
    exact ENat.natCast_ne_top _
  classical
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, Module.length 𝒪 (𝒪 ⧸ (𝒪 ∙ p i ^ e i)) ≠ ⊤ := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]; exact WithTop.add_ne_top.mpr ⟨hterm a, ih⟩
  exact hsum Finset.univ

/-- **Exact Multiplicativity of Zeroth Fitting Ideals over a DVR**:
in any short exact sequence $0 \to M' \to M \to M'' \to 0$ of finitely generated torsion
$\mathcal{O}$-modules,
$\mathrm{Fitt}_{0}^{\mathcal{O}}(M) = \mathrm{Fitt}_{0}^{\mathcal{O}}(M') \cdot
\mathrm{Fitt}_{0}^{\mathcal{O}}(M'')$. -/
theorem fittIdeal_dvr_mul_of_exact {𝒪 M' M M'' : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M'] [Module 𝒪 M'] [Module.Finite 𝒪 M']
    [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    [AddCommGroup M''] [Module 𝒪 M''] [Module.Finite 𝒪 M'']
    (hT' : Module.IsTorsion 𝒪 M') (hT : Module.IsTorsion 𝒪 M) (hT'' : Module.IsTorsion 𝒪 M'')
    (f : M' →ₗ[𝒪] M) (g : M →ₗ[𝒪] M'') (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) :
    fittIdealZero 𝒪 M = fittIdealZero 𝒪 M' * fittIdealZero 𝒪 M'' := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  rw [fittIdeal_dvr_eq_pow_length hT hϖ, fittIdeal_dvr_eq_pow_length hT' hϖ,
    fittIdeal_dvr_eq_pow_length hT'' hϖ, Ideal.span_singleton_mul_span_singleton, ← pow_add]
  have hlen := Module.length_eq_add_of_exact f g hf hg hex
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (fittIdeal_dvr_length_ne_top hT')
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (fittIdeal_dvr_length_ne_top hT'')
  rw [← ha, ← hb, ← Nat.cast_add] at hlen
  rw [hlen, ← ha, ← hb, ENat.toNat_natCast, ENat.toNat_natCast, ENat.toNat_natCast]

end DVRFitting

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
