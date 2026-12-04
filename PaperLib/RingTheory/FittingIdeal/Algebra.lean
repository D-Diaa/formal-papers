module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.FittingIdeal.Basic
import PaperLib.RingTheory.FittingIdeal.Projective
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Finite-Family Convolution, Algebra Quotient Shift, and Symmetric Intertwined Submatrices

This module develops three results connecting module Fitting ideals (`TauCeti.fittingIdeal`) and
submodule minor ideals (`Submodule.minorsIdeal`) to finite module families, finite commutative
algebras, and symmetric presentation matrices over arbitrary commutative rings:

1. **Subsingleton Fitting ideals and finite-family graded convolution**:
   Any subsingleton $R$-module $M$ satisfies $\mathrm{Fitt}_k(M) = \top$ in every degree $k$
   (`FittingIdeal.of_subsingleton`). For any finite nonempty index type $\iota$ and finite
   $R$-modules $(M_i)_{i \in \iota}$, the $k$-th Fitting ideal of $\prod_{i \in \iota} M_i$ and of
   $\bigoplus_{i \in \iota} M_i$ equals the supremum over multi-indices $j : \iota \to \mathbb{N}$
   with $\sum_{i \in \iota} j_i = k$ of $\prod_{i \in \iota} \mathrm{Fitt}_{j_i}(M_i)$
   (`FittingIdeal.pi`, `FittingIdeal.directSum`,
   `FittingIdeal.pi_eq_iSup`, `FittingIdeal.directSum_eq_iSup`).
2. **Pellikaan's algebra quotient Fitting shift**:
   For any commutative ring $R$ and module-finite commutative $R$-algebra $A$, quotienting $A$ by
   the $R$-submodule $R \cdot 1_A$ spanned by the multiplicative identity shifts all Fitting ideals
   downward by one degree: $\mathrm{Fitt}_{k + 1}^R(A) = \mathrm{Fitt}_k^R(A / R \cdot 1_A)$
   (`FittingIdeal.quotient_span_one`, `FittingIdeal.quotient_range_linearMap`).
3. **Mond–Pellikaan symmetric intertwined submatrix identity**:
   For any symmetric matrix $S \in M_{(q + 2) \times (q + 2)}(R)$ intertwined with matrices
   $M_k \in M_{(q + 2) \times (q + 2)}(R)$ ($k \in \mathrm{Fin}(q + 1)$) satisfying
   $M_k S = S M_k^{\mathsf{T}}$ and $(M_k)_{i, 0} = \delta_{i, k + 1}$, the ideal of $q \times q$
   minors of $S$ equals that of its bottom-right $(q + 1) \times (q + 1)$ principal submatrix
   (`Matrix.minorsIdeal_submatrix_succ_of_isSymm`), proved characteristic-freely over arbitrary
   commutative rings together with concrete witnesses and sharpness counterexamples over
   $\mathbb{Q}[X]$ (`FittingIdeal.quotient_span_one_ratPoly_witness`,
   `Matrix.minorsIdeal_submatrix_succ_diagonal_ratPoly_ne`).

## Main declarations

- `FittingIdeal.of_subsingleton`, `FittingIdeal.pi`,
  `FittingIdeal.directSum`, `FittingIdeal.pi_eq_iSup`,
  `FittingIdeal.directSum_eq_iSup`
- `FittingIdeal.quotient_span_one`, `FittingIdeal.quotient_range_linearMap`
- `Matrix.minorsIdeal_submatrix_succ_of_isSymm`
- `FittingIdeal.quotient_span_one_ratPoly_witness`,
  `Matrix.minorsIdeal_submatrix_succ_diagonal_ratPoly_ne`
-/

public section

noncomputable section

open Function LinearMap Module
open scoped DirectSum Polynomial

@[simp]
private lemma fin_cases_one {n : ℕ} {α : Sort*} (H0 : α) (Hs : Fin (n + 1) → α) :
    Fin.cases (motive := fun _ ↦ α) H0 Hs 1 = Hs 0 := by
  rw [← Fin.succ_zero_eq_one, Fin.cases_succ]

private lemma fin_cases_mk_one {n : ℕ} {α : Sort*} (H0 : α) (Hs : Fin (n + 1) → α) (h : 1 < n + 2) :
    Fin.cases (motive := fun _ ↦ α) H0 Hs ⟨1, h⟩ = Hs 0 := by
  rw [show (⟨1, h⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ by ext; simp, Fin.cases_succ]

@[simp]
private lemma fin_cases_mk_two {n : ℕ} {α : Sort*} (H0 : α) (Hs : Fin (n + 2) → α) (h : 2 < n + 3) :
    Fin.cases (motive := fun _ ↦ α) H0 Hs ⟨2, h⟩ = Hs ⟨1, by omega⟩ := rfl

@[simp]
private lemma fin_cases_mk_three {n : ℕ} {α : Sort*} (H0 : α) (Hs : Fin (n + 3) → α)
    (h : 3 < n + 4) : Fin.cases (motive := fun _ ↦ α) H0 Hs ⟨3, h⟩ = Hs ⟨2, by omega⟩ := rfl

/-! ### Finite-family graded convolution of Fitting ideals -/

namespace FittingIdeal

section FiniteConvolution

variable {R : Type*} [CommRing R]

/-- Every Fitting ideal of a subsingleton $R$-module is the unit ideal. -/
@[simp]
theorem of_subsingleton {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M]
    (k : ℕ) : TauCeti.fittingIdeal R M k = ⊤ :=
  eq_top_iff.2 <| (TauCeti.fittingIdeal_zero_eq_top_iff.2 inferInstance).symm.trans_le
    (TauCeti.fittingIdeal_monotone R M (Nat.zero_le k))

private lemma ideal_mul_finset_sup {α : Type*} (I : Ideal R) (s : Finset α) (f : α → Ideal R) :
    I * s.sup f = s.sup (fun a ↦ I * f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sup_insert, Submodule.mul_sup, ih, Finset.sup_insert]

private theorem fittingIdeal_fin_succ_pi :
    ∀ (r : ℕ) (M : Fin (r + 1) → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, Module.Finite R (M i)] (k : ℕ),
      TauCeti.fittingIdeal R (∀ i, M i) k =
        ((Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (k + 1)).filter
          (fun j : Fin (r + 1) → ℕ ↦ ∑ i, j i = k)).sup
          (fun j ↦ ∏ i : Fin (r + 1), TauCeti.fittingIdeal R (M i) (j i))
  | 0, M, _, _, _, k => by
    let E : (∀ i : Fin 1, M i) ≃ₗ[R] M 0 :=
      { toFun := fun f ↦ f 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun x i ↦ Fin.cases x finZeroElim i
        left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun j ↦ j.elim0) i
        right_inv := fun _ ↦ rfl }
    have hset : ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (k + 1)).filter
        (fun j : Fin 1 → ℕ ↦ ∑ i, j i = k)) = {fun _ : Fin 1 ↦ k} := by
      ext j
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h0⟩ ↦ funext fun i ↦ (Fin.eq_zero i).symm ▸ h0,
        fun h ↦ h ▸ ⟨fun _ ↦ Nat.lt_succ_self k, rfl⟩⟩
    rw [TauCeti.fittingIdeal_congr E k, hset, Finset.sup_singleton, Fin.prod_univ_one]
  | r + 1, M, _, _, _, k => by
    rw [TauCeti.fittingIdeal_congr (Fin.consLinearEquiv R M).symm k, TauCeti.fittingIdeal_prod]
    let S_succ := (Fintype.piFinset fun _ : Fin (r + 2) ↦ Finset.range (k + 1)).filter
      (fun j : Fin (r + 2) → ℕ ↦ ∑ i, j i = k)
    let prodFitt : (Fin (r + 2) → ℕ) → Ideal R :=
      fun j ↦ ∏ i : Fin (r + 2), TauCeti.fittingIdeal R (M i) (j i)
    change (Finset.antidiagonal k).sup
        (fun ab ↦ TauCeti.fittingIdeal R (M 0) ab.1 *
          TauCeti.fittingIdeal R (∀ i : Fin (r + 1), M i.succ) ab.2) = S_succ.sup prodFitt
    refine le_antisymm (Finset.sup_le fun ab hab ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
    · rw [Finset.mem_antidiagonal] at hab
      change TauCeti.fittingIdeal R (M 0) ab.1 *
        TauCeti.fittingIdeal R (∀ i : Fin (r + 1), M i.succ) ab.2 ≤ S_succ.sup prodFitt
      rw [fittingIdeal_fin_succ_pi r (fun i ↦ M i.succ) ab.2, ideal_mul_finset_sup]
      refine Finset.sup_le fun j' hj' ↦ ?_
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hj'
      let j : Fin (r + 2) → ℕ := Fin.cons ab.1 j'
      have hj_mem : j ∈ S_succ := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨?_, ?_⟩
        · intro x
          refine Fin.cases ?_ (fun i ↦ ?_) x
          · simp only [j, Fin.cons_zero, Finset.mem_range]; omega
          · have hi := Finset.mem_range.mp (hj'.1 i)
            simp only [j, Fin.cons_succ, Finset.mem_range]; omega
        · rw [Fin.sum_univ_succ]; simp only [j, Fin.cons_zero, Fin.cons_succ, hj'.2, hab]
      have hprod : TauCeti.fittingIdeal R (M 0) ab.1 *
          ∏ i : Fin (r + 1), TauCeti.fittingIdeal R (M i.succ) (j' i) = prodFitt j := by
        simp [prodFitt, j, Fin.prod_univ_succ]
      exact hprod ▸ Finset.le_sup (f := prodFitt) hj_mem
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
      let b : ℕ := ∑ i : Fin (r + 1), j i.succ
      have hab : (j 0, b) ∈ Finset.antidiagonal k := by
        rw [Finset.mem_antidiagonal, ← Fin.sum_univ_succ]; exact hj.2
      let j' : Fin (r + 1) → ℕ := fun i ↦ j i.succ
      have hj'_mem : j' ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (b + 1)).filter
          (fun x : Fin (r + 1) → ℕ ↦ ∑ i, x i = b) := by
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ Finset.mem_range.mpr ?_, rfl⟩
        have hle : j' i ≤ b :=
          Finset.single_le_sum (f := j') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hle_tail : (∏ i : Fin (r + 1), TauCeti.fittingIdeal R (M i.succ) (j' i)) ≤
          TauCeti.fittingIdeal R (∀ i : Fin (r + 1), M i.succ) b := by
        rw [fittingIdeal_fin_succ_pi r (fun i ↦ M i.succ) b]
        exact Finset.le_sup (f := fun x : Fin (r + 1) → ℕ ↦
          ∏ i : Fin (r + 1), TauCeti.fittingIdeal R (M i.succ) (x i)) hj'_mem
      have hprod : prodFitt j = TauCeti.fittingIdeal R (M 0) (j 0) *
          ∏ i : Fin (r + 1), TauCeti.fittingIdeal R (M i.succ) (j' i) := by
        simp [prodFitt, j', Fin.prod_univ_succ]
      rw [hprod]
      exact (Ideal.mul_mono_right hle_tail).trans
        (Finset.le_sup (f := fun ab : ℕ × ℕ ↦ TauCeti.fittingIdeal R (M 0) ab.1 *
          TauCeti.fittingIdeal R (∀ i : Fin (r + 1), M i.succ) ab.2) (b := (j 0, b)) hab)

/-- **Finite-family graded convolution of Fitting ideals (product form)**: for any finite nonempty
index type $\iota$, finitely generated $R$-modules $(M_i)_{i \in \iota}$, and $k \in \mathbb{N}$,
the $k$-th Fitting ideal of $\prod_{i \in \iota} M_i$ equals
$\sup_{\sum_{i \in \iota} j_i = k} \prod_{i \in \iota} \mathrm{Fitt}_{j_i}(M_i)$. -/
theorem pi {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (k : ℕ) :
    TauCeti.fittingIdeal R (∀ i, M i) k =
      ((Fintype.piFinset fun _ : ι ↦ Finset.range (k + 1)).filter
        (fun j : ι → ℕ ↦ ∑ i, j i = k)).sup
        (fun j ↦ ∏ i : ι, TauCeti.fittingIdeal R (M i) (j i)) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := ι)).ne'
  let e : Fin (r + 1) ≃ ι := (finCongr hr.symm).trans (Fintype.equivFin ι).symm
  rw [← TauCeti.fittingIdeal_congr (LinearEquiv.piCongrLeft R M e) k,
    fittingIdeal_fin_succ_pi r (fun a ↦ M (e a)) k]
  let S_fin := (Fintype.piFinset fun _ : Fin (r + 1) ↦ Finset.range (k + 1)).filter
    (fun j : Fin (r + 1) → ℕ ↦ ∑ a, j a = k)
  let S_ι := (Fintype.piFinset fun _ : ι ↦ Finset.range (k + 1)).filter
    (fun j : ι → ℕ ↦ ∑ i, j i = k)
  let f_fin : (Fin (r + 1) → ℕ) → Ideal R :=
    fun j ↦ ∏ a : Fin (r + 1), TauCeti.fittingIdeal R (M (e a)) (j a)
  let f_ι : (ι → ℕ) → Ideal R := fun j ↦ ∏ i : ι, TauCeti.fittingIdeal R (M i) (j i)
  change S_fin.sup f_fin = S_ι.sup f_ι
  refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun j hj ↦ ?_)
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
    have hj_ι : (fun i ↦ j (e.symm i)) ∈ S_ι := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i ↦ hj.1 (e.symm i), (e.symm.sum_comp j).trans hj.2⟩
    have hprod : f_fin j = f_ι (fun i ↦ j (e.symm i)) := by
      simpa only [f_fin, f_ι, Equiv.symm_apply_apply] using
        e.prod_comp (fun i ↦ TauCeti.fittingIdeal R (M i) (j (e.symm i)))
    exact hprod ▸ Finset.le_sup (f := f_ι) hj_ι
  · rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
    have hj_fin : (fun a ↦ j (e a)) ∈ S_fin := by
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun a ↦ hj.1 (e a), (e.sum_comp j).trans hj.2⟩
    have hprod : f_ι j = f_fin (fun a ↦ j (e a)) :=
      (e.prod_comp fun i ↦ TauCeti.fittingIdeal R (M i) (j i)).symm
    exact hprod ▸ Finset.le_sup (f := f_fin) hj_fin

/-- **Finite-family graded convolution of Fitting ideals (direct-sum form)**: for any finite
nonempty index type $\iota$, finitely generated $R$-modules $(M_i)_{i \in \iota}$, and
$k \in \mathbb{N}$, the $k$-th Fitting ideal of $\bigoplus_{i \in \iota} M_i$ equals
$\sup_{\sum_{i \in \iota} j_i = k} \prod_{i \in \iota} \mathrm{Fitt}_{j_i}(M_i)$. -/
theorem directSum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (k : ℕ) :
    TauCeti.fittingIdeal R (⨁ i, M i) k =
      ((Fintype.piFinset fun _ : ι ↦ Finset.range (k + 1)).filter
        (fun j : ι → ℕ ↦ ∑ i, j i = k)).sup
        (fun j ↦ ∏ i : ι, TauCeti.fittingIdeal R (M i) (j i)) := by
  rw [TauCeti.fittingIdeal_congr (DirectSum.linearEquivFunOnFintype R ι M) k, pi]

/-- Indexed supremum form of `FittingIdeal.pi` requiring no decidable equality on $\iota$.
-/
theorem pi_eq_iSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (k : ℕ) :
    TauCeti.fittingIdeal R (∀ i, M i) k =
      ⨆ j : {j : ι → ℕ // ∑ i, j i = k}, ∏ i : ι, TauCeti.fittingIdeal R (M i) (j.1 i) := by
  classical
  rw [pi]
  refine le_antisymm (Finset.sup_le fun j hj ↦ le_iSup
      (fun x : {j : ι → ℕ // ∑ i, j i = k} ↦ ∏ i : ι, TauCeti.fittingIdeal R (M i) (x.1 i))
      ⟨j, (Finset.mem_filter.mp hj).2⟩) (iSup_le fun ⟨j, hj⟩ ↦ ?_)
  refine Finset.le_sup (f := fun x : ι → ℕ ↦ ∏ i : ι, TauCeti.fittingIdeal R (M i) (x i)) ?_
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun i ↦ Finset.mem_range.mpr <|
    ((Finset.single_le_sum (f := j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      hj).trans_lt (Nat.lt_succ_self k), hj⟩

/-- Indexed supremum form of `FittingIdeal.directSum` requiring no decidable equality on
$\iota$. -/
theorem directSum_eq_iSup {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (k : ℕ) :
    TauCeti.fittingIdeal R (⨁ i, M i) k =
      ⨆ j : {j : ι → ℕ // ∑ i, j i = k}, ∏ i : ι, TauCeti.fittingIdeal R (M i) (j.1 i) := by
  classical
  rw [TauCeti.fittingIdeal_congr (DirectSum.linearEquivFunOnFintype R ι M) k,
    pi_eq_iSup]

end FiniteConvolution

end FittingIdeal

/-! ### Exterior-derivation determinant identities for bordered minor ideals -/

section ExteriorDerivationHelpers

private lemma det_updateRow_finset_sum {R α n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (V : Matrix n n R) (j : n) (s : Finset α) (f : α → n → R) :
    (V.updateRow j (fun b ↦ ∑ i ∈ s, f i b)).det = ∑ i ∈ s, (V.updateRow j (f i)).det := by
  classical
  have hind : (V.updateRow j (∑ i ∈ s, f i)).det = ∑ i ∈ s, (V.updateRow j (f i)).det := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero j fun k ↦ by simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]
  rwa [show (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, f i by ext b; simp]

private lemma sum_det_updateRow_sum_mul_eq_sum_det_updateCol {R α : Type*} [CommRing R]
    [Fintype α] {t : ℕ} (V : Matrix (Fin (t + 1)) (Fin (t + 1)) R)
    (γ : α → Fin (t + 1) → R) (y : α → Fin (t + 1) → R) :
    (∑ r : Fin (t + 1), (V.updateRow r (fun b ↦ ∑ i : α, γ i b * y i r)).det) =
      ∑ i : α, ∑ b : Fin (t + 1), γ i b * (V.updateCol b (y i)).det := by
  have hrow (r : Fin (t + 1)) :
      (V.updateRow r (fun b ↦ ∑ i : α, γ i b * y i r)).det =
        ∑ i : α, y i r * (V.updateRow r (γ i)).det := by
    rw [det_updateRow_finset_sum V r Finset.univ (fun i b ↦ γ i b * y i r)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun b ↦ γ i b * y i r) = y i r • γ i by ext b; simp [mul_comm],
      Matrix.det_updateRow_smul]
  simp_rw [hrow]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp (r : Fin (t + 1)) :
      y i r * (V.updateRow r (γ i)).det =
        ∑ b : Fin (t + 1), γ i b *
          ((-1 : R) ^ (r + b : ℕ) * y i r * (V.submatrix r.succAbove b.succAbove).det) := by
    rw [Matrix.det_succ_row (V.updateRow r (γ i)) r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.updateRow_self, show (V.updateRow r (γ i)).submatrix r.succAbove b.succAbove =
        V.submatrix r.succAbove b.succAbove by ext a c; simp]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [Matrix.det_succ_column (V.updateCol b (y i)) b]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.updateCol_self, show (V.updateCol b (y i)).submatrix r.succAbove b.succAbove =
      V.submatrix r.succAbove b.succAbove by ext a c; simp]

private lemma det_updateRow_mem_minorsIdeal {R ι : Type*} [CommRing R] {t : ℕ}
    (N : Submodule R (ι → R)) {v : Fin (t + 1) → ι → R} (hv : ∀ a, v a ∈ N)
    (d' : Fin (t + 1) → ι) (p : Fin (t + 1)) {y : ι → R} (hy : y ∈ N) :
    ((Matrix.of fun a b : Fin (t + 1) ↦ v a (d' b)).updateRow p (fun b ↦ y (d' b))).det ∈
      N.minorsIdeal (t + 1) := by
  classical
  have hrow : (Matrix.of fun a b : Fin (t + 1) ↦ v a (d' b)).updateRow p (fun b ↦ y (d' b)) =
      Matrix.of fun a b ↦
        (LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) (d' b)) (Function.update v p y a) := by
    ext a b; by_cases ha : a = p <;> simp [ha]
  rw [hrow]
  exact Submodule.det_mem_minorsIdeal
    (fun b ↦ LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) (d' b)) fun a ↦ by
      by_cases ha : a = p
      · subst ha; simpa using hy
      · simpa [ha] using hv a

private lemma sum_det_updateRow_intertwined_sub_det_mem {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (N : Submodule R (ι → R)) {t : ℕ}
    {v : Fin (t + 1) → ι → R} (hv : ∀ p, v p ∈ N)
    (v₀ : Fin (t + 1) → R) (d : Fin t → ι) {m₀ : ι} (hm₀ : ∀ j, d j ≠ m₀)
    (u : Fin (t + 1) → ι → R) (C : ι → ι → R)
    (hinter : ∀ p m, u p m = (if m = m₀ then v₀ p else 0) + ∑ i : ι, C i m * v p i) :
    (∑ p : Fin (t + 1),
      ((Matrix.of fun a b : Fin (t + 1) ↦ v a (Fin.cases m₀ d b)).updateRow p
        (fun b ↦ u p (Fin.cases m₀ d b))).det) -
      (Matrix.of fun p (b : Fin (t + 1)) ↦ Fin.cases (v₀ p) (fun j ↦ v p (d j)) b).det ∈
        N.minorsIdeal (t + 1) := by
  let d' : Fin (t + 1) → ι := Fin.cases m₀ d
  let V : Matrix (Fin (t + 1)) (Fin (t + 1)) R := Matrix.of fun a b ↦ v a (d' b)
  have hd'_iff (b : Fin (t + 1)) : d' b = m₀ ↔ b = 0 :=
    Fin.cases (by simp [d']) (fun j ↦ by simp [d', hm₀ j, Fin.succ_ne_zero]) b
  have hsplit (p : Fin (t + 1)) :
      (V.updateRow p (fun b ↦ u p (d' b))).det =
        (V.updateRow p (fun b ↦ (if b = (0 : Fin (t + 1)) then (1 : R) else 0) * v₀ p)).det +
        (V.updateRow p (fun b ↦ ∑ i : ι, C i (d' b) * v p i)).det := by
    rw [show (fun b ↦ u p (d' b)) =
        (fun b ↦ (if b = (0 : Fin (t + 1)) then (1 : R) else 0) * v₀ p) +
        (fun b ↦ ∑ i : ι, C i (d' b) * v p i) by ext b; simp [hinter p (d' b), hd'_iff b],
      Matrix.det_updateRow_add]
  change (∑ p : Fin (t + 1), (V.updateRow p (fun b ↦ u p (d' b))).det) - _ ∈ _
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ p : Fin (t + 1),
        (V.updateRow p (fun b ↦ (if b = (0 : Fin (t + 1)) then (1 : R) else 0) * v₀ p)).det) =
      (Matrix.of fun p (b : Fin (t + 1)) ↦ Fin.cases (v₀ p) (fun j ↦ v p (d j)) b).det := by
    have hunit := sum_det_updateRow_sum_mul_eq_sum_det_updateCol (α := Unit) V
      (fun _ b ↦ if b = (0 : Fin (t + 1)) then (1 : R) else 0) (fun _ p ↦ v₀ p)
    simp only [Fintype.univ_punit, Finset.sum_singleton] at hunit
    rw [hunit, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun j _ ↦ by simp [Fin.succ_ne_zero]), add_zero]
    simp only [↓reduceIte, one_mul]; congr 1; ext p b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> simp [V, d']
  rw [hfirst, add_sub_cancel_left,
    sum_det_updateRow_sum_mul_eq_sum_det_updateCol V (fun i b ↦ C i (d' b)) (fun i p ↦ v p i)]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun b _ ↦ Ideal.mul_mem_left _ _ ?_
  rw [show V.updateCol b (fun p ↦ v p i) = Matrix.of fun p b' ↦
      (LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) (Function.update d' b i b')) (v p) by
    ext p b'; by_cases hb : b' = b <;> simp [V, hb]]
  exact Submodule.det_mem_minorsIdeal
    (fun b' ↦ LinearMap.proj (R := R) (φ := fun _ : ι ↦ R) (Function.update d' b i b')) hv

private lemma det_cons_mem_minorsIdeal_of_intertwined {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (N : Submodule R (ι → R)) {t : ℕ}
    {v : Fin (t + 1) → ι → R} (hv : ∀ p, v p ∈ N)
    (v₀ : Fin (t + 1) → R) (d : Fin t → ι) {m₀ : ι} (hm₀ : ∀ j, d j ≠ m₀)
    {u : Fin (t + 1) → ι → R} (hu : ∀ p, u p ∈ N) (C : ι → ι → R)
    (hinter : ∀ p m, u p m = (if m = m₀ then v₀ p else 0) + ∑ i : ι, C i m * v p i) :
    (Matrix.of fun p (b : Fin (t + 1)) ↦ Fin.cases (v₀ p) (fun j ↦ v p (d j)) b).det ∈
      N.minorsIdeal (t + 1) := by
  have hsub := sum_det_updateRow_intertwined_sub_det_mem N hv v₀ d hm₀ u C hinter
  have hsum : (∑ p : Fin (t + 1),
      ((Matrix.of fun a b : Fin (t + 1) ↦ v a (Fin.cases m₀ d b)).updateRow p
        (fun b ↦ u p (Fin.cases m₀ d b))).det) ∈ N.minorsIdeal (t + 1) :=
    Submodule.sum_mem _ fun p _ ↦ det_updateRow_mem_minorsIdeal N hv (Fin.cases m₀ d) p (hu p)
  have hmem := (N.minorsIdeal (t + 1)).sub_mem hsum hsub
  rwa [sub_sub_cancel] at hmem

private lemma exists_swap_zero_and_pred {t n : ℕ} {f : Fin (t + 1) → Fin (n + 1)}
    (hf : Injective f) (hf0 : (0 : Fin (n + 1)) ∈ Set.range f) :
    ∃ (σ : Equiv.Perm (Fin (t + 1))) (d : Fin t → Fin n),
      Injective d ∧ f (σ 0) = 0 ∧ ∀ j : Fin t, (d j).succ = f (σ j.succ) := by
  obtain ⟨b₀, hb₀⟩ := hf0
  let σ : Equiv.Perm (Fin (t + 1)) := Equiv.swap 0 b₀
  have hfinj : Injective (f ∘ σ) := hf.comp σ.injective
  have hf0' : (f ∘ σ) 0 = 0 := by simp [σ, hb₀]
  let d : Fin t → Fin n := fun j ↦
    ((f ∘ σ) j.succ).pred (fun h0 ↦ Fin.succ_ne_zero j (hfinj (h0.trans hf0'.symm)))
  have hd_succ (j : Fin t) : (d j).succ = f (σ j.succ) := Fin.succ_pred _ _
  have hdinj : Injective d := fun j₁ j₂ hdj ↦ Fin.succ_inj.mp <| hfinj <| by
    dsimp only [Function.comp_apply]; rw [← hd_succ j₁, ← hd_succ j₂, hdj]
  exact ⟨σ, d, hdinj, hf0', hd_succ⟩

private lemma det_col_perm_eq {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (t + 1)) (Fin (t + 1)) R) (σ : Equiv.Perm (Fin (t + 1))) :
    A.det = ((Equiv.Perm.sign σ : ℤ) : R) * (A.submatrix _root_.id σ).det := by
  have hmat : (A.submatrix _root_.id σ).transpose = A.transpose.submatrix σ _root_.id := rfl
  have hdet' : (A.submatrix _root_.id σ).det = ((Equiv.Perm.sign σ : ℤ) : R) * A.det := by
    rw [← Matrix.det_transpose (A.submatrix _root_.id σ), hmat, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hdet', ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, Int.cast_one, one_mul]

end ExteriorDerivationHelpers

/-! ### Pellikaan's algebra quotient Fitting shift -/

namespace FittingIdeal

section AlgebraQuotientShift

/-- **Pellikaan's algebra quotient Fitting shift**: for any commutative ring $R$, module-finite
commutative $R$-algebra $A$, and $k \in \mathbb{N}$,
$\mathrm{Fitt}_{k + 1}^R(A) = \mathrm{Fitt}_k^R(A / R \cdot 1_A)$. -/
theorem quotient_span_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (k : ℕ) :
    TauCeti.fittingIdeal R A (k + 1) =
      TauCeti.fittingIdeal R (A ⧸ Submodule.span R {(1 : A)}) k := by
  nontriviality R
  classical
  let I₁ : Submodule R A := Submodule.span R {(1 : A)}
  have hmkQ_one : I₁.mkQ (1 : A) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton (1 : A))
  obtain ⟨q, πbar₀, hπbar₀⟩ := Module.Finite.exists_fin' R (A ⧸ I₁)
  choose g hg using fun i : Fin q ↦ Submodule.mkQ_surjective I₁ (πbar₀ (Pi.single i 1))
  let πbar : (Fin q → R) →ₗ[R] A ⧸ I₁ := Fintype.linearCombination R (fun i ↦ I₁.mkQ (g i))
  have hπbar_eq : πbar = πbar₀ := by
    apply LinearMap.ext; intro x
    conv_rhs =>
      rw [show x = ∑ i : Fin q, x i • Pi.single i (1 : R) by ext i; simp [Pi.single_apply]]
    simp [πbar, Fintype.linearCombination_apply, hg, map_sum, map_smul]
  have hπbar_surj : Surjective πbar := hπbar_eq.symm ▸ hπbar₀
  let π : (Fin (q + 1) → R) →ₗ[R] A := Fintype.linearCombination R (Fin.cases (1 : A) g)
  have hπ_apply (w : Fin (q + 1) → R) : π w = w 0 • (1 : A) + ∑ i : Fin q, w i.succ • g i := by
    simp [π, Fintype.linearCombination_apply, Fin.sum_univ_succ]
  have hπ_surj : Surjective π := fun a ↦ by
    obtain ⟨x, hx⟩ := hπbar_surj (I₁.mkQ a)
    have hdiff : a - ∑ i : Fin q, x i • g i ∈ I₁ := by
      rw [← Submodule.ker_mkQ I₁, LinearMap.mem_ker, map_sub,
        show I₁.mkQ (∑ i : Fin q, x i • g i) = πbar x by
          simp [πbar, Fintype.linearCombination_apply, map_sum, map_smul], hx, sub_self]
    obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp hdiff
    refine ⟨Fin.cons r₀ x, ?_⟩
    rw [hπ_apply]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hr₀, sub_add_cancel]
  let projSucc : (Fin (q + 1) → R) →ₗ[R] (Fin q → R) := LinearMap.funLeft R R Fin.succ
  have hker_bar : LinearMap.ker πbar = (LinearMap.ker π).map projSucc := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.mem_map]
    refine ⟨fun hx ↦ ?_, fun ⟨w, hw, hwx⟩ ↦ ?_⟩
    · have hmemI₁ : ∑ i : Fin q, x i • g i ∈ I₁ := by
        rw [← Submodule.ker_mkQ I₁, LinearMap.mem_ker, map_sum]
        simpa [πbar, Fintype.linearCombination_apply] using hx
      obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp hmemI₁
      refine ⟨Fin.cons (-r₀) x, ?_, by ext i; simp [projSucc, LinearMap.funLeft_apply]⟩
      rw [hπ_apply]; simp only [Fin.cons_zero, Fin.cons_succ, ← hr₀, neg_smul, neg_add_cancel]
    · subst hwx
      have h0 : I₁.mkQ (π w) = 0 := by rw [hw, map_zero]
      rw [hπ_apply, map_add, map_smul, hmkQ_one, smul_zero, zero_add, map_sum] at h0
      simpa [πbar, projSucc, Fintype.linearCombination_apply, LinearMap.funLeft_apply] using h0
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hπ_surj (k + 1),
    TauCeti.fittingIdeal_eq_minorsIdeal_ker hπbar_surj k,
    Module.finrank_fin_fun, Module.finrank_fin_fun, Nat.succ_sub_succ_eq_sub]
  refine le_antisymm ?_ (hker_bar ▸ Submodule.minorsIdeal_map_le projSucc (LinearMap.ker π) (q - k))
  rcases le_or_gt q k with hqk | hkq
  · simp [Nat.sub_eq_zero_of_le hqk]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hkq)
    have htq : t < q := by omega
    rw [ht, Submodule.minorsIdeal_pi_eq_span (LinearMap.ker π) (t + 1), Ideal.span_le]
    rintro _ ⟨v, c, hv, rfl⟩
    rw [SetLike.mem_coe]
    have hv_succ (a : Fin (t + 1)) : projSucc (v a) ∈ LinearMap.ker πbar :=
      hker_bar ▸ Submodule.mem_map_of_mem (hv a)
    by_cases hcinj : Injective c
    · by_cases hc0 : (0 : Fin (q + 1)) ∈ Set.range c
      · obtain ⟨σ, d, hdinj, hc0', hd_succ⟩ := exists_swap_zero_and_pred hcinj hc0
        rw [det_col_perm_eq (Matrix.of fun a b ↦ v a (c b)) σ]
        refine ((LinearMap.ker πbar).minorsIdeal (t + 1)).mul_mem_left _ ?_
        have hcard_lt : (Finset.univ.image d).card < (Finset.univ : Finset (Fin q)).card := by
          simpa [Finset.card_image_of_injective _ hdinj] using htq
        obtain ⟨m₀, -, hm₀_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        have hm₀ (j : Fin t) : d j ≠ m₀ := fun h ↦
          hm₀_img (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
        choose coeff hcoeff using fun i : Fin q ↦ hπ_surj (g m₀ * g i)
        let C : Fin q → Fin q → R := fun i m ↦ coeff i m.succ
        let u : (Fin (q + 1) → R) → (Fin q → R) := fun w m ↦
          (if m = m₀ then w 0 else 0) + ∑ i : Fin q, C i m * w i.succ
        have hu_ker {w : Fin (q + 1) → R} (hw : w ∈ LinearMap.ker π) :
            u w ∈ LinearMap.ker πbar := by
          rw [LinearMap.mem_ker]
          have hmul0 : g m₀ * π w = 0 := by rw [LinearMap.mem_ker.mp hw, mul_zero]
          rw [hπ_apply, mul_add, mul_smul_comm, mul_one, Finset.mul_sum] at hmul0
          have hstep (i : Fin q) : g m₀ * (w i.succ • g i) =
              w i.succ • (coeff i 0 • (1 : A) + ∑ m : Fin q, C i m • g m) := by
            rw [mul_smul_comm, ← hcoeff i, hπ_apply]
          simp_rw [hstep] at hmul0
          have hmk0 : I₁.mkQ (w 0 • g m₀ +
              ∑ i : Fin q, w i.succ • (coeff i 0 • (1 : A) + ∑ m : Fin q, C i m • g m)) = 0 := by
            rw [hmul0, map_zero]
          simp only [map_add, map_smul, hmkQ_one, smul_zero, zero_add, map_sum,
            Finset.smul_sum, smul_smul] at hmk0
          rw [Finset.sum_comm, show w 0 • I₁.mkQ (g m₀) =
              ∑ m : Fin q, (if m = m₀ then w 0 else 0) • I₁.mkQ (g m) by simp,
            ← Finset.sum_add_distrib] at hmk0
          simpa [πbar, u, Fintype.linearCombination_apply, add_smul, Finset.sum_smul,
            mul_comm] using hmk0
        have hmem := det_cons_mem_minorsIdeal_of_intertwined (LinearMap.ker πbar) hv_succ
          (fun a ↦ v a 0) d hm₀ (fun a ↦ hu_ker (hv a)) C (fun _ _ ↦ rfl)
        convert hmem using 2; ext a b
        exact Fin.cases (by simp [hc0'])
          (fun j ↦ by simp [projSucc, LinearMap.funLeft_apply, hd_succ j]) b
      · let d : Fin (t + 1) → Fin q := fun b ↦ (c b).pred (fun h0 ↦ hc0 ⟨b, h0⟩)
        have hmem := Submodule.det_mem_minorsIdeal
          (fun b : Fin (t + 1) ↦ LinearMap.proj (R := R) (φ := fun _ : Fin q ↦ R) (d b)) hv_succ
        convert hmem using 2; ext a b; simp [projSucc, LinearMap.funLeft_apply, d, Fin.succ_pred]
    · obtain ⟨b₁, b₂, hcb, hne⟩ := Function.not_injective_iff.mp hcinj
      rw [Matrix.det_zero_of_column_eq hne (fun a ↦ by simp [hcb])]; exact Submodule.zero_mem _

/-- **Pellikaan's algebra quotient Fitting shift (linear-map range form)**: for any commutative
ring $R$, module-finite commutative $R$-algebra $A$, and $k \in \mathbb{N}$,
$\mathrm{Fitt}_{k + 1}^R(A) = \mathrm{Fitt}_k^R(A / \mathrm{im}(\mathrm{algebraMap}_{R, A}))$. -/
theorem quotient_range_linearMap {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] (k : ℕ) :
    TauCeti.fittingIdeal R A (k + 1) =
      TauCeti.fittingIdeal R (A ⧸ LinearMap.range (Algebra.linearMap R A)) k := by
  have hsub : Submodule.span R {(1 : A)} = LinearMap.range (Algebra.linearMap R A) := by
    ext x; simp [Submodule.mem_span_singleton, Algebra.linearMap_apply, Algebra.smul_def]
  rw [quotient_span_one,
    TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ hsub) k]

end AlgebraQuotientShift

end FittingIdeal

/-! ### Mond–Pellikaan symmetric intertwined submatrix identity -/

namespace Matrix

section SymmetricIntertwined

private lemma exists_perm_comp_of_injective_of_mem_finset {α : Type*} {n : ℕ}
    {g₁ g₂ : Fin n → α} (hg₁ : Injective g₁) (hg₂ : Injective g₂) {s : Finset α}
    (hs : s.card = n) (h₁ : ∀ i, g₁ i ∈ s) (h₂ : ∀ i, g₂ i ∈ s) :
    ∃ τ : Equiv.Perm (Fin n), g₁ = g₂ ∘ τ := by
  let e₁ : Fin n ≃ s := Equiv.ofBijective (fun i : Fin n ↦ (⟨g₁ i, h₁ i⟩ : s)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ hg₁ (congrArg Subtype.val hij), by rw [Fintype.card_fin, Fintype.card_coe, hs]⟩
  let e₂ : Fin n ≃ s := Equiv.ofBijective (fun i : Fin n ↦ (⟨g₂ i, h₂ i⟩ : s)) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ hg₂ (congrArg Subtype.val hij), by rw [Fintype.card_fin, Fintype.card_coe, hs]⟩
  refine ⟨e₁.trans e₂.symm, funext fun i ↦ ?_⟩
  change g₁ i = (e₂ (e₂.symm (e₁ i))).1
  rw [e₂.apply_symm_apply]; rfl

private def tailFour (m : ℕ) : Fin m → Fin (m + 4) := fun z ↦ ⟨z.1 + 4, by omega⟩

private def cyclicSubmatrix {R : Type*} {m : ℕ} (T : Matrix (Fin (m + 4)) (Fin (m + 4)) R)
    (r₁ c₁ c₂ : Fin (m + 4)) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  T.submatrix (Fin.cases 0 (Fin.cases r₁ (tailFour m)))
    (Fin.cases c₁ (Fin.cases c₂ (tailFour m)))

/-- Three-term cyclic vanishing identity for $(m + 2) \times (m + 2)$ minors of any symmetric
$(m + 4) \times (m + 4)$ matrix over a commutative ring. -/
private theorem cyclic_det_sum_eq_zero_of_isSymm {R : Type*} [CommRing R] :
    ∀ (m : ℕ) {T : Matrix (Fin (m + 4)) (Fin (m + 4)) R}, T.IsSymm →
      (cyclicSubmatrix T ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).det +
      (cyclicSubmatrix T ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩).det +
      (cyclicSubmatrix T ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).det = 0
  | 0, T, hT => by
    have hsym (i j : Fin 4) : T i j = T j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT j) i
    dsimp only [cyclicSubmatrix]
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Fin.cases_zero, fin_cases_one]
    change (T 0 2 * T 1 3 - T 0 3 * T 1 2) + (T 0 3 * T 2 1 - T 0 1 * T 2 3) +
      (T 0 1 * T 3 2 - T 0 2 * T 3 1) = 0
    rw [hsym 2 1, hsym 3 2, hsym 3 1]; ring
  | m + 1, T, hT => by
    have hsym (i j : Fin (m + 5)) : T i j = T j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT j) i
    let i₁ : Fin (m + 5) := ⟨1, by omega⟩
    let i₂ : Fin (m + 5) := ⟨2, by omega⟩
    let i₃ : Fin (m + 5) := ⟨3, by omega⟩
    let minor1 (u v : Fin (m + 5)) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
      T.submatrix (Fin.cases u (tailFour (m + 1))) (Fin.cases v (tailFour (m + 1)))
    have hminor1_symm (u v : Fin (m + 5)) : (minor1 u v).det = (minor1 v u).det := by
      rw [← Matrix.det_transpose]; congr 1; ext a b
      refine Fin.cases ?_ (fun z ↦ ?_) a <;> refine Fin.cases ?_ (fun w ↦ ?_) b <;>
        simp [minor1, hsym]
    have hexp (r₁ c₁ c₂ : Fin (m + 5)) :
        (cyclicSubmatrix T r₁ c₁ c₂).det =
          T 0 c₁ * (minor1 r₁ c₂).det - T 0 c₂ * (minor1 r₁ c₁).det +
          ∑ z : Fin (m + 1), (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) *
            ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ z.succ.succ.succAbove).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : (-1 : R) ^ (0 : Fin (m + 3)).val * (cyclicSubmatrix T r₁ c₁ c₂) 0 0 *
          ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ (Fin.succAbove 0)).det =
          T 0 c₁ * (minor1 r₁ c₂).det := by
        rw [show (cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ (Fin.succAbove 0) = minor1 r₁ c₂
          by ext a b; simp [cyclicSubmatrix, minor1]]; simp [cyclicSubmatrix]
      have h1 : (-1 : R) ^ ((0 : Fin (m + 2)).succ : Fin (m + 3)).val *
          (cyclicSubmatrix T r₁ c₁ c₂) 0 (0 : Fin (m + 2)).succ *
          ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ
            ((0 : Fin (m + 2)).succ.succAbove)).det = -(T 0 c₂ * (minor1 r₁ c₁).det) := by
        rw [show (cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ
            ((0 : Fin (m + 2)).succ.succAbove) = minor1 r₁ c₁ by
          ext a b; refine Fin.cases ?_ (fun z ↦ ?_) b <;> simp [cyclicSubmatrix, minor1]]
        simp [cyclicSubmatrix]
      have htail : (∑ z : Fin (m + 1), (-1 : R) ^ z.succ.succ.val *
          (cyclicSubmatrix T r₁ c₁ c₂) 0 z.succ.succ *
          ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ z.succ.succ.succAbove).det) =
          ∑ z : Fin (m + 1), (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) *
            ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ z.succ.succ.succAbove).det :=
        Finset.sum_congr rfl fun z _ ↦ by
          rw [show (z.succ.succ : Fin (m + 3)).val = z.1 + 2 from rfl]; simp [cyclicSubmatrix]
      rw [h0, h1, htail]; ring
    change (cyclicSubmatrix T i₁ i₂ i₃).det + (cyclicSubmatrix T i₂ i₃ i₁).det +
      (cyclicSubmatrix T i₃ i₁ i₂).det = 0
    rw [hexp i₁ i₂ i₃, hexp i₂ i₃ i₁, hexp i₃ i₁ i₂]
    have hfront :
        (T 0 i₂ * (minor1 i₁ i₃).det - T 0 i₃ * (minor1 i₁ i₂).det) +
        (T 0 i₃ * (minor1 i₂ i₁).det - T 0 i₁ * (minor1 i₂ i₃).det) +
        (T 0 i₁ * (minor1 i₃ i₂).det - T 0 i₂ * (minor1 i₃ i₁).det) = 0 := by
      rw [hminor1_symm i₃ i₁, hminor1_symm i₂ i₁, hminor1_symm i₃ i₂]; ring
    have hz_zero (z : Fin (m + 1)) :
        ((cyclicSubmatrix T i₁ i₂ i₃).submatrix Fin.succ z.succ.succ.succAbove).det +
        ((cyclicSubmatrix T i₂ i₃ i₁).submatrix Fin.succ z.succ.succ.succAbove).det +
        ((cyclicSubmatrix T i₃ i₁ i₂).submatrix Fin.succ z.succ.succ.succAbove).det = 0 := by
      let emb : Fin (m + 4) → Fin (m + 5) :=
        Fin.cases (tailFour (m + 1) z) (Fin.cases i₁ (Fin.cases i₂ (Fin.cases i₃
          (fun w : Fin m ↦ tailFour (m + 1) (z.succAbove w)))))
      let Tz : Matrix (Fin (m + 4)) (Fin (m + 4)) R := T.submatrix emb emb
      have hTz : Tz.IsSymm := by ext x y; simp [Tz, hsym]
      let ρ : Equiv.Perm (Fin (m + 2)) := z.succ.cycleRange.symm
      have hperm_sub (r₁ c₁ c₂ : Fin (m + 5)) (r₁' c₁' c₂' : Fin (m + 4))
          (hr₁ : emb r₁' = r₁) (hc₁ : emb c₁' = c₁) (hc₂ : emb c₂' = c₂) :
          ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ z.succ.succ.succAbove).det =
            ((Equiv.Perm.sign ρ : ℤ) : R) * (cyclicSubmatrix Tz r₁' c₁' c₂').det := by
        have htail_eq (w : Fin m) : tailFour m w = w.succ.succ.succ.succ := by ext; simp [tailFour]
        have hmat : ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ
            z.succ.succ.succAbove).submatrix ρ _root_.id = cyclicSubmatrix Tz r₁' c₁' c₂' := by
          ext a b
          have hrow_a : Fin.cases r₁ (tailFour (m + 1)) (ρ a) =
              emb (Fin.cases 0 (Fin.cases r₁' (tailFour m)) a) := by
            refine Fin.cases (by simp [ρ, Fin.cycleRange_symm_zero, emb])
              (fun a₁ ↦ Fin.cases ?_ (fun w ↦ ?_) a₁) a
            · rw [show ρ (0 : Fin (m + 1)).succ = 0 by
                dsimp only [ρ]; rw [Fin.cycleRange_symm_succ]; simp]; simp [hr₁]
            · rw [show ρ w.succ.succ = (z.succAbove w).succ by
                dsimp only [ρ]; rw [Fin.cycleRange_symm_succ]; simp,
                Fin.cases_succ, Fin.cases_succ, Fin.cases_succ, htail_eq]; simp [emb]
          have hcol_b : Fin.cases c₁ (Fin.cases c₂ (tailFour (m + 1))) (z.succ.succ.succAbove b) =
              emb (Fin.cases c₁' (Fin.cases c₂' (tailFour m)) b) :=
            Fin.cases (by simp [hc₁]) (fun b₁ ↦ Fin.cases (by simp [hc₂])
              (fun w ↦ by rw [Fin.cases_succ, Fin.cases_succ, htail_eq]; simp [emb]) b₁) b
          simp only [cyclicSubmatrix, Matrix.submatrix_apply, _root_.id_eq]
          rw [Fin.cases_succ, hrow_a, hcol_b]; rfl
        have hdet_ρ := Matrix.det_permute ρ
          ((cyclicSubmatrix T r₁ c₁ c₂).submatrix Fin.succ z.succ.succ.succAbove)
        rw [hmat] at hdet_ρ; rw [hdet_ρ]
        symm
        rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, Int.cast_one, one_mul]
      have hj₁ : emb ⟨1, by omega⟩ = i₁ := by simp [emb]
      have hj₂ : emb ⟨2, by omega⟩ = i₂ := by simp [emb]
      have hj₃ : emb ⟨3, by omega⟩ = i₃ := by simp [emb]
      rw [hperm_sub i₁ i₂ i₃ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ hj₁ hj₂ hj₃,
          hperm_sub i₂ i₃ i₁ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩ hj₂ hj₃ hj₁,
          hperm_sub i₃ i₁ i₂ ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hj₃ hj₁ hj₂]
      linear_combination ((Equiv.Perm.sign ρ : ℤ) : R) * cyclic_det_sum_eq_zero_of_isSymm m hTz
    have hsum_tail :
        (∑ z : Fin (m + 1), (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) *
          ((cyclicSubmatrix T i₁ i₂ i₃).submatrix Fin.succ z.succ.succ.succAbove).det) +
        (∑ z : Fin (m + 1), (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) *
          ((cyclicSubmatrix T i₂ i₃ i₁).submatrix Fin.succ z.succ.succ.succAbove).det) +
        (∑ z : Fin (m + 1), (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) *
          ((cyclicSubmatrix T i₃ i₁ i₂).submatrix Fin.succ z.succ.succ.succAbove).det) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun z _ ↦ by
        linear_combination (-1 : R) ^ (z.1 + 2) * T 0 (tailFour (m + 1) z) * hz_zero z
    linear_combination hfront + hsum_tail

private lemma canonical_case2_minor_mem {R : Type*} [CommRing R] {m : ℕ}
    {T : Matrix (Fin (m + 4)) (Fin (m + 4)) R} (hT : T.IsSymm)
    (M : Fin (m + 3) → Matrix (Fin (m + 4)) (Fin (m + 4)) R)
    (hM_comm : ∀ k, M k * T = T * (M k)ᵀ)
    (hM_col0 : ∀ k i, M k i 0 = if i = k.succ then 1 else 0) :
    (cyclicSubmatrix T ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).det ∈
      (LinearMap.range (T.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal (m + 2) := by
  have hsym (i j : Fin (m + 4)) : T i j = T j i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT j) i
  let T'' : Matrix (Fin (m + 3)) (Fin (m + 3)) R := T.submatrix Fin.succ Fin.succ
  let N : Submodule R (Fin (m + 3) → R) := LinearMap.range T''.mulVecLin
  let tail3 : Fin m → Fin (m + 3) := fun z ↦ ⟨z.1 + 3, by omega⟩
  have htail_succ (z : Fin m) : (tail3 z).succ = tailFour m z := by ext; simp [tail3, tailFour]
  let d : Fin (m + 1) → Fin (m + 3) := Fin.cases ⟨1, by omega⟩ tail3
  let r : Fin (m + 2) → Fin (m + 3) :=
    Fin.cases ⟨2, by omega⟩ (Fin.cases (0 : Fin (m + 3)) tail3)
  have hm₀ (j : Fin (m + 1)) : d j ≠ 0 :=
    Fin.cases (by simp [d]) (fun z ↦ by simp [d, tail3, Fin.ext_iff]) j
  let v : Fin (m + 2) → Fin (m + 3) → R := fun a ↦ T''.col (r a)
  have hv (a : Fin (m + 2)) : v a ∈ N := ⟨Pi.single (r a) 1, by ext x; simp [T'', v]⟩
  let v₀ : Fin (m + 2) → R := fun a ↦ T 0 (r a).succ
  let C : Fin (m + 3) → Fin (m + 3) → R := fun l x ↦ M 0 x.succ l.succ
  let u : Fin (m + 2) → Fin (m + 3) → R := fun a x ↦
    (if x = (0 : Fin (m + 3)) then v₀ a else 0) + ∑ l : Fin (m + 3), C l x * v a l
  let w : Fin (m + 3) → R := fun x ↦ T x.succ 0
  let zvec : Fin (m + 2) → Fin (m + 3) → R := fun a ↦
    T''.mulVecLin (fun l ↦ M 0 (r a).succ l.succ)
  have hzvec (a : Fin (m + 2)) : zvec a ∈ N := LinearMap.mem_range_self _ _
  let idx1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
  have hu_eq (a : Fin (m + 2)) : u a = (if a = idx1 then w else 0) + zvec a := by
    have hra0 : r a = 0 ↔ a = idx1 :=
      Fin.cases (by simp [r, idx1, Fin.ext_iff])
        (fun a₁ ↦ Fin.cases (by simp [r, idx1]) (fun z ↦ by simp [r, tail3, idx1, Fin.ext_iff]) a₁)
        a
    ext x
    have hcomm := congr_fun (congr_fun (hM_comm 0) x.succ) (r a).succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hcomm
    rw [Fin.sum_univ_succ, eq_comm, Fin.sum_univ_succ, eq_comm] at hcomm
    simp only [hM_col0 0 x.succ, hM_col0 0 (r a).succ, Fin.succ_inj] at hcomm
    rw [show u a x = (if x = 0 then 1 else 0) * T 0 (r a).succ +
        ∑ l : Fin (m + 3), M 0 x.succ l.succ * T l.succ (r a).succ by simp [u, v₀, C, v, T''],
      hcomm]
    rcases eq_or_ne a idx1 with rfl | ha1
    · simp [hra0.mpr rfl, w, zvec, T'', Matrix.mulVec, dotProduct]
    · simp [ha1, mt hra0.mp ha1, w, zvec, T'', Matrix.mulVec, dotProduct]
  let d' : Fin (m + 2) → Fin (m + 3) := Fin.cases 0 d
  let V : Matrix (Fin (m + 2)) (Fin (m + 2)) R := Matrix.of fun a b ↦ v a (d' b)
  have hsub := sum_det_updateRow_intertwined_sub_det_mem N hv v₀ d hm₀ u C (fun _ _ ↦ rfl)
  change (∑ p : Fin (m + 2), (V.updateRow p (fun b ↦ u p (d' b))).det) - _ ∈ N.minorsIdeal (m + 2)
    at hsub
  have hsum_mod :
      (∑ p : Fin (m + 2), (V.updateRow p (fun b ↦ u p (d' b))).det) -
        (V.updateRow idx1 (fun b ↦ w (d' b))).det ∈ N.minorsIdeal (m + 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
    have hp1 : (V.updateRow idx1 (fun b ↦ u idx1 (d' b))).det =
        (V.updateRow idx1 (fun b ↦ w (d' b))).det +
        (V.updateRow idx1 (fun b ↦ zvec idx1 (d' b))).det := by
      rw [show (fun b ↦ u idx1 (d' b)) = (fun b ↦ w (d' b)) + (fun b ↦ zvec idx1 (d' b)) by
        ext b; simp [hu_eq idx1], Matrix.det_updateRow_add]
    rw [hp1, add_assoc, add_sub_cancel_left]
    refine add_mem (det_updateRow_mem_minorsIdeal N hv d' idx1 (hzvec idx1))
      (Submodule.sum_mem _ fun p hp ↦ ?_)
    rw [show (fun b ↦ u p (d' b)) = fun b ↦ zvec p (d' b) by
      ext b; simp [hu_eq p, Finset.ne_of_mem_erase hp]]
    exact det_updateRow_mem_minorsIdeal N hv d' p (hzvec p)
  have hD₁ : (Matrix.of fun p (b : Fin (m + 2)) ↦ Fin.cases (v₀ p) (fun j ↦ v p (d j)) b).det =
      (cyclicSubmatrix T ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩).det := by
    rw [← Matrix.det_transpose]; congr 1; ext b p
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z₁ ↦ ?_) j) b <;>
      refine Fin.cases ?_ (fun p₁ ↦ Fin.cases ?_ (fun z₂ ↦ ?_) p₁) p <;>
      simp only [cyclicSubmatrix, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
        Fin.cases_zero, Fin.cases_succ, v₀, v, T'', d, r, Matrix.col_apply, htail_succ] <;>
      rfl
  have hD₂ : (V.updateRow idx1 (fun b ↦ w (d' b))).det =
      -(cyclicSubmatrix T ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).det := by
    let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 idx1
    have h01 : (0 : Fin (m + 2)) ≠ idx1 := Fin.succ_ne_zero 0 |>.symm
    have hmat : V.updateRow idx1 (fun b ↦ w (d' b)) =
        (cyclicSubmatrix T ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).submatrix σ _root_.id := by
      ext a b
      refine Fin.cases ?_ (fun a₁ ↦ Fin.cases ?_ (fun z₁ ↦ ?_) a₁) a
      · rw [Matrix.updateRow_ne h01, Matrix.submatrix_apply, Equiv.swap_apply_left 0 idx1]
        refine Fin.cases ?_ (fun b₁ ↦ Fin.cases ?_ (fun z₂ ↦ ?_) b₁) b <;>
          simp only [V, d', d, r, v, T'', cyclicSubmatrix, Matrix.of_apply, Matrix.col_apply,
            Matrix.submatrix_apply, _root_.id_eq, idx1, Fin.cases_zero, Fin.cases_succ,
            htail_succ] <;> exact hsym _ _
      · change (V.updateRow idx1 (fun b ↦ w (d' b))) idx1 b = _
        rw [Matrix.updateRow_self, Matrix.submatrix_apply, Equiv.swap_apply_right 0 idx1]
        refine Fin.cases ?_ (fun b₁ ↦ Fin.cases ?_ (fun z₂ ↦ ?_) b₁) b <;>
          simp only [d', d, w, cyclicSubmatrix, Matrix.submatrix_apply, _root_.id_eq,
            Fin.cases_zero, Fin.cases_succ, htail_succ] <;> exact hsym _ _
      · have hne1 : z₁.succ.succ ≠ idx1 := Fin.succ_inj.not.mpr (Fin.succ_ne_zero z₁)
        rw [Matrix.updateRow_ne hne1, Matrix.submatrix_apply,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
        refine Fin.cases ?_ (fun b₁ ↦ Fin.cases ?_ (fun z₂ ↦ ?_) b₁) b <;>
          simp only [V, d', d, r, v, T'', cyclicSubmatrix, Matrix.of_apply, Matrix.col_apply,
            Matrix.submatrix_apply, _root_.id_eq, Fin.cases_zero, Fin.cases_succ, htail_succ] <;>
          exact hsym _ _
    rw [hmat, Matrix.det_permute, show ((Equiv.Perm.sign σ : ℤ) : R) = -1 by
      simp [σ, Equiv.Perm.sign_swap h01], neg_one_mul]
  have hdiff := (N.minorsIdeal (m + 2)).sub_mem hsub hsum_mod
  rw [hD₁, hD₂] at hdiff
  have hsum12 : -((cyclicSubmatrix T ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩).det +
      (cyclicSubmatrix T ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).det) ∈
        N.minorsIdeal (m + 2) := by convert hdiff using 1; ring
  have hD₀_eq : (cyclicSubmatrix T ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).det =
      -((cyclicSubmatrix T ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨1, by omega⟩).det +
        (cyclicSubmatrix T ⟨3, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩).det) := by
    linear_combination cyclic_det_sum_eq_zero_of_isSymm m hT
  rwa [hD₀_eq]

private lemma minorsIdeal_stepA {R : Type*} [CommRing R] {t : ℕ}
    {S : Matrix (Fin (t + 3)) (Fin (t + 3)) R}
    (M : Fin (t + 2) → Matrix (Fin (t + 3)) (Fin (t + 3)) R)
    (hM_comm : ∀ k, M k * S = S * (M k)ᵀ)
    (hM_col0 : ∀ k i, M k i 0 = if i = k.succ then 1 else 0) :
    (LinearMap.range S.mulVecLin).minorsIdeal (t + 1) ≤
      (LinearMap.range (S.submatrix Fin.succ _root_.id).mulVecLin).minorsIdeal (t + 1) := by
  classical
  let S' : Matrix (Fin (t + 2)) (Fin (t + 3)) R := S.submatrix Fin.succ _root_.id
  rw [S.minorsIdeal_range_eq_span_det_submatrix (t + 1), Ideal.span_le]
  rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only; rw [SetLike.mem_coe]
  by_cases hrinj : Injective r
  · by_cases hr0 : (0 : Fin (t + 3)) ∈ Set.range r
    · obtain ⟨σ, r', hr'_inj, hr0', hr'_succ⟩ := exists_swap_zero_and_pred hrinj hr0
      have hdet_perm : (S.submatrix r c).det =
          ((Equiv.Perm.sign σ : ℤ) : R) * (S.submatrix (r ∘ σ) c).det := by
        rw [← Matrix.det_transpose (S.submatrix r c), det_col_perm_eq _ σ,
          ← Matrix.det_transpose (S.submatrix (r ∘ σ) c)]; rfl
      rw [hdet_perm]
      refine ((LinearMap.range S'.mulVecLin).minorsIdeal (t + 1)).mul_mem_left _ ?_
      have hcard_lt : (Finset.univ.image r').card < (Finset.univ : Finset (Fin (t + 2))).card := by
        rw [Finset.card_image_of_injective _ hr'_inj, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨k₀, -, hk₀_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hk₀ (j : Fin t) : r' j ≠ k₀ := fun h ↦
        hk₀_img (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)
      let v : Fin (t + 1) → Fin (t + 2) → R := fun b ↦ S'.col (c b)
      have hv (b : Fin (t + 1)) : v b ∈ LinearMap.range S'.mulVecLin :=
        ⟨Pi.single (c b) 1, by ext x; simp [v]⟩
      let u : Fin (t + 1) → Fin (t + 2) → R := fun b ↦ S'.mulVecLin (fun x ↦ M k₀ (c b) x)
      have hinter (b : Fin (t + 1)) (m : Fin (t + 2)) :
          u b m = (if m = k₀ then S 0 (c b) else 0) +
            ∑ l : Fin (t + 2), M k₀ m.succ l.succ * v b l := by
        have hcomm := congr_fun (congr_fun (hM_comm k₀) m.succ) (c b)
        simp only [Matrix.mul_apply, Matrix.transpose_apply] at hcomm
        rw [Fin.sum_univ_succ] at hcomm
        simp only [hM_col0 k₀ m.succ, Fin.succ_inj] at hcomm
        simpa [u, v, S', Matrix.mulVec, dotProduct] using hcomm.symm
      have hmem := det_cons_mem_minorsIdeal_of_intertwined (LinearMap.range S'.mulVecLin)
        hv (fun b ↦ S 0 (c b)) r' hk₀ (fun _ ↦ LinearMap.mem_range_self _ _)
        (fun l m ↦ M k₀ m.succ l.succ) hinter
      rw [← Matrix.det_transpose (S.submatrix (r ∘ σ) c)]
      convert hmem using 2; ext b a
      exact Fin.cases (by simp [hr0']) (fun j ↦ by simp [v, S', hr'_succ j]) a
    · let r' : Fin (t + 1) → Fin (t + 2) := fun a ↦ (r a).pred (fun h0 ↦ hr0 ⟨a, h0⟩)
      rw [show S.submatrix r c = S'.submatrix r' c by ext a b; simp [S', r', Fin.succ_pred]]
      exact S'.det_submatrix_mem_minorsIdeal_range r' c
  · obtain ⟨a₁, a₂, hra, hne⟩ := Function.not_injective_iff.mp hrinj
    rw [Matrix.det_zero_of_row_eq hne (funext fun b ↦ by simp [hra])]; exact zero_mem _

private lemma stepB_case2_minor_mem {R : Type*} [CommRing R] {m : ℕ}
    {S : Matrix (Fin (m + 4)) (Fin (m + 4)) R} (hS : S.IsSymm)
    (M : Fin (m + 3) → Matrix (Fin (m + 4)) (Fin (m + 4)) R)
    (hM_comm : ∀ k, M k * S = S * (M k)ᵀ)
    (hM_col0 : ∀ k i, M k i 0 = if i = k.succ then 1 else 0)
    {d : Fin (m + 1) → Fin (m + 3)} (hdinj : Injective d)
    {r : Fin (m + 2) → Fin (m + 3)} (hrinj : Injective r)
    (hcover : ∀ k : Fin (m + 3), k ∈ Set.range d ∨ k ∈ Set.range r) :
    (S.submatrix (Fin.cases 0 (Fin.succ ∘ d)) (Fin.succ ∘ r)).det ∈
      (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal (m + 2) := by
  let S'' : Matrix (Fin (m + 3)) (Fin (m + 3)) R := S.submatrix Fin.succ Fin.succ
  let J : Ideal R := (LinearMap.range S''.mulVecLin).minorsIdeal (m + 2)
  have hsym (i j : Fin (m + 4)) : S i j = S j i := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS j) i
  let Dset : Finset (Fin (m + 3)) := Finset.univ.image d
  let Rset : Finset (Fin (m + 3)) := Finset.univ.image r
  have hDcard : Dset.card = m + 1 := by
    rw [Finset.card_image_of_injective _ hdinj, Finset.card_univ, Fintype.card_fin]
  have hRcard : Rset.card = m + 2 := by
    rw [Finset.card_image_of_injective _ hrinj, Finset.card_univ, Fintype.card_fin]
  have hunion : Dset ∪ Rset = Finset.univ := by
    ext k
    simp only [Dset, Rset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hcover k
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp
    (show Rsetᶜ.card = 1 by rw [Finset.card_compl, hRcard, Fintype.card_fin]; omega)
  have hx₀_notR : x₀ ∉ Rset := Finset.mem_compl.mp (hx₀ ▸ Finset.mem_singleton_self x₀)
  have hx₀_D : x₀ ∈ Dset :=
    (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x₀)).resolve_right hx₀_notR
  obtain ⟨x₁, x₂, hx₁₂, hDcompl⟩ := Finset.card_eq_two.mp
    (show Dsetᶜ.card = 2 by rw [Finset.card_compl, hDcard, Fintype.card_fin]; omega)
  have hx₁_notD : x₁ ∉ Dset := Finset.mem_compl.mp (hDcompl ▸ by simp)
  have hx₂_notD : x₂ ∉ Dset := Finset.mem_compl.mp (hDcompl ▸ by simp)
  have hx₁_R : x₁ ∈ Rset :=
    (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x₁)).resolve_left hx₁_notD
  have hx₂_R : x₂ ∈ Rset :=
    (Finset.mem_union.mp (hunion ▸ Finset.mem_univ x₂)).resolve_left hx₂_notD
  let Kset : Finset (Fin (m + 3)) := Dset ∩ Rset
  have hKcard : Kset.card = m := by
    have hcu := Finset.card_union_add_card_inter Dset Rset
    rw [hunion, Finset.card_univ, Fintype.card_fin, hDcard, hRcard] at hcu
    change m + 3 + Kset.card = (m + 1) + (m + 2) at hcu; omega
  let eK : Fin m ≃ Kset := (Finset.equivFinOfCardEq hKcard).symm
  let f₃ : Fin (m + 3) → Fin (m + 3) :=
    Fin.cases x₀ (Fin.cases x₁ (Fin.cases x₂ (fun z : Fin m ↦ (eK z).1)))
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ hx₁_notD (h ▸ hx₀_D)
  have hx₀₂ : x₀ ≠ x₂ := fun h ↦ hx₂_notD (h ▸ hx₀_D)
  have hx₀K (z : Fin m) : x₀ ≠ (eK z).1 := fun h ↦ hx₀_notR (h ▸ (Finset.mem_inter.mp (eK z).2).2)
  have hx₁K (z : Fin m) : x₁ ≠ (eK z).1 := fun h ↦ hx₁_notD (h ▸ (Finset.mem_inter.mp (eK z).2).1)
  have hx₂K (z : Fin m) : x₂ ≠ (eK z).1 := fun h ↦ hx₂_notD (h ▸ (Finset.mem_inter.mp (eK z).2).1)
  have hf₃_inj : Injective f₃ := fun i j ↦
    Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j₁ ↦ Fin.cases (fun h ↦ (hx₀₁ h).elim)
      (fun j₂ ↦ Fin.cases (fun h ↦ (hx₀₂ h).elim) (fun z₂ h ↦ (hx₀K z₂ h).elim) j₂) j₁) j)
      (fun i₁ ↦ Fin.cases (Fin.cases (fun h ↦ (hx₀₁ h.symm).elim) (fun j₁ ↦ Fin.cases (fun _ ↦ rfl)
        (fun j₂ ↦ Fin.cases (fun h ↦ (hx₁₂ h).elim) (fun z₂ h ↦ (hx₁K z₂ h).elim) j₂) j₁) j)
        (fun i₂ ↦ Fin.cases (Fin.cases (fun h ↦ (hx₀₂ h.symm).elim)
          (fun j₁ ↦ Fin.cases (fun h ↦ (hx₁₂ h.symm).elim)
            (fun j₂ ↦ Fin.cases (fun _ ↦ rfl) (fun z₂ h ↦ (hx₂K z₂ h).elim) j₂) j₁) j)
          (fun z₁ ↦ Fin.cases (fun h ↦ (hx₀K z₁ h.symm).elim)
            (fun j₁ ↦ Fin.cases (fun h ↦ (hx₁K z₁ h.symm).elim)
              (fun j₂ ↦ Fin.cases (fun h ↦ (hx₂K z₁ h.symm).elim) (fun z₂ h ↦ by
                simp only [f₃, Fin.cases_succ] at h
                exact congrArg (Fin.succ ∘ Fin.succ ∘ Fin.succ) (eK.injective (Subtype.ext h)))
              j₂) j₁) j) i₂) i₁) i
  let π₃ : Equiv.Perm (Fin (m + 3)) :=
    Equiv.ofBijective f₃ (Finite.injective_iff_bijective.mp hf₃_inj)
  let π₄ : Equiv.Perm (Fin (m + 4)) := Equiv.Perm.decomposeFin.symm (0, π₃)
  have hπ₄_zero : π₄ 0 = 0 := by simp [π₄]
  have hπ₄_succ (i : Fin (m + 3)) : π₄ i.succ = (π₃ i).succ := by simp [π₄]
  let T : Matrix (Fin (m + 4)) (Fin (m + 4)) R := S.submatrix π₄ π₄
  have hT_symm : T.IsSymm := by ext x y; simp [T, hsym]
  let M' : Fin (m + 3) → Matrix (Fin (m + 4)) (Fin (m + 4)) R := fun k ↦ (M (π₃ k)).submatrix π₄ π₄
  have hM'_comm (k : Fin (m + 3)) : M' k * T = T * (M' k)ᵀ := by
    change (M (π₃ k)).submatrix π₄ π₄ * S.submatrix π₄ π₄ =
      S.submatrix π₄ π₄ * ((M (π₃ k)).submatrix π₄ π₄)ᵀ
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hM_comm (π₃ k)]
  have hM'_col0 (k : Fin (m + 3)) (i : Fin (m + 4)) : M' k i 0 = if i = k.succ then 1 else 0 := by
    change M (π₃ k) (π₄ i) (π₄ 0) = if i = k.succ then 1 else 0
    rw [hπ₄_zero, hM_col0 (π₃ k) (π₄ i)]
    exact Fin.cases (by simp [hπ₄_zero, (Fin.succ_ne_zero _).symm])
      (fun j ↦ by simp [hπ₄_succ, π₃.injective.eq_iff]) i
  have hJ_eq : (LinearMap.range (T.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal (m + 2) =
      J := by
    dsimp only [J]
    rw [show T.submatrix Fin.succ Fin.succ = S''.submatrix π₃ π₃ by
        ext x y; simp [T, S'', hπ₄_succ],
      (S''.submatrix π₃ π₃).minorsIdeal_range_eq_span_det_submatrix (m + 2),
      S''.minorsIdeal_range_eq_span_det_submatrix (m + 2)]
    congr 1; ext Δ
    exact ⟨fun ⟨⟨f, g⟩, h⟩ ↦ ⟨(π₃ ∘ f, π₃ ∘ g), h⟩,
      fun ⟨⟨f, g⟩, h⟩ ↦ ⟨(π₃.symm ∘ f, π₃.symm ∘ g),
        by simpa [Matrix.submatrix_submatrix, Function.comp_def] using h⟩⟩
  have hcanon := hJ_eq ▸ canonical_case2_minor_mem hT_symm M' hM'_comm hM'_col0
  let tail3 : Fin m → Fin (m + 3) := fun z ↦ ⟨z.1 + 3, by omega⟩
  let d₀ : Fin (m + 1) → Fin (m + 3) := Fin.cases 0 tail3
  let r₀ : Fin (m + 2) → Fin (m + 3) :=
    Fin.cases ⟨1, by omega⟩ (Fin.cases ⟨2, by omega⟩ tail3)
  have hd₀_inj : Injective d₀ := fun i j ↦
    Fin.cases (Fin.cases (fun _ ↦ rfl) (fun _ h ↦ by simp [d₀, tail3, Fin.ext_iff] at h) j)
      (fun z₁ ↦ Fin.cases (fun h ↦ by simp [d₀, tail3, Fin.ext_iff] at h)
        (fun z₂ h ↦ by
          simp only [d₀, tail3, Fin.cases_succ, Fin.ext_iff] at h
          exact congrArg Fin.succ (Fin.ext (by omega))) j) i
  have hr₀_inj : Injective r₀ := fun i j ↦
    Fin.cases (Fin.cases (fun _ ↦ rfl) (fun j₁ ↦ Fin.cases
      (fun h ↦ by simp [r₀, Fin.ext_iff] at h)
      (fun _ h ↦ by simp [r₀, tail3, Fin.ext_iff] at h) j₁) j)
      (fun i₁ ↦ Fin.cases
        (Fin.cases (fun h ↦ by simp [r₀, Fin.ext_iff] at h) (fun j₁ ↦ Fin.cases
          (fun _ ↦ rfl) (fun _ h ↦ by simp [r₀, tail3, Fin.ext_iff] at h) j₁) j)
        (fun z₁ ↦ Fin.cases (fun h ↦ by simp [r₀, tail3, Fin.ext_iff] at h)
          (fun j₁ ↦ Fin.cases (fun h ↦ by simp [r₀, tail3, Fin.ext_iff] at h)
            (fun z₂ h ↦ by
              simp only [r₀, tail3, Fin.cases_succ, Fin.ext_iff] at h
              exact congrArg (Fin.succ ∘ Fin.succ) (Fin.ext (by omega))) j₁) j) i₁) i
  have hπ₃_tail (z : Fin m) : π₃ (tail3 z) = (eK z).1 := by
    rw [show tail3 z = z.succ.succ.succ by ext; simp [tail3]]; rfl
  obtain ⟨τd, hτd⟩ := exists_perm_comp_of_injective_of_mem_finset hdinj
    (π₃.injective.comp hd₀_inj) hDcard (fun i ↦ Finset.mem_image_of_mem d (Finset.mem_univ i))
    (Fin.cases (by simpa [d₀, π₃, f₃] using hx₀_D) fun z ↦ by
      change π₃ (tail3 z) ∈ Dset; rw [hπ₃_tail]; exact (Finset.mem_inter.mp (eK z).2).1)
  obtain ⟨τr, hτr⟩ := exists_perm_comp_of_injective_of_mem_finset hrinj
    (π₃.injective.comp hr₀_inj) hRcard (fun i ↦ Finset.mem_image_of_mem r (Finset.mem_univ i))
    (Fin.cases (by simpa [r₀, π₃, f₃] using hx₁_R)
      (Fin.cases (by simpa [r₀, π₃, f₃] using hx₂_R) fun z ↦ by
        change π₃ (tail3 z) ∈ Rset; rw [hπ₃_tail]; exact (Finset.mem_inter.mp (eK z).2).2))
  let σ_row : Equiv.Perm (Fin (m + 2)) := Equiv.Perm.decomposeFin.symm (0, τd)
  have hmat_rel :
      S.submatrix (Fin.cases 0 (Fin.succ ∘ d)) (Fin.succ ∘ r) =
        (((cyclicSubmatrix T ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).submatrix
          (τr.symm.trans σ_row) _root_.id).submatrix τr τr) := by
    ext a b
    have hrow_eq : Fin.cases (0 : Fin (m + 4)) (Fin.succ ∘ d) a =
        π₄ (Fin.cases 0 (Fin.cases ⟨1, by omega⟩ (tailFour m)) (σ_row a)) := by
      refine Fin.cases (by simp [σ_row, hπ₄_zero]) (fun j ↦ ?_) a
      have hdj : d j = π₃ (d₀ (τd j)) := congr_fun hτd j
      rw [Fin.cases_succ, Function.comp_apply, hdj, ← hπ₄_succ,
        show σ_row j.succ = (τd j).succ by simp [σ_row], Fin.cases_succ]; congr 1
      generalize τd j = y
      exact Fin.cases rfl (fun z ↦ by ext; simp [d₀, tail3, tailFour]) y
    have hcol_eq : (r b).succ =
        π₄ (Fin.cases ⟨2, by omega⟩ (Fin.cases ⟨3, by omega⟩ (tailFour m)) (τr b)) := by
      have hrb : r b = π₃ (r₀ (τr b)) := congr_fun hτr b
      rw [hrb, ← hπ₄_succ]; congr 1
      generalize τr b = y
      exact Fin.cases rfl (Fin.cases rfl fun z ↦ by ext; simp [r₀, tail3, tailFour]) y
    simp only [cyclicSubmatrix, T, Matrix.submatrix_apply, Equiv.trans_apply,
      _root_.id_eq, Equiv.symm_apply_apply, Function.comp_apply]
    rw [hrow_eq, hcol_eq]
  rw [hmat_rel, Matrix.det_submatrix_equiv_self τr, Matrix.det_permute]
  exact J.mul_mem_left _ hcanon

/-- **Mond–Pellikaan symmetric intertwined submatrix identity**: over any commutative ring $R$, if
$S \in M_{(q + 2) \times (q + 2)}(R)$ is symmetric and $M_k \in M_{(q + 2) \times (q + 2)}(R)$
($k \in \mathrm{Fin}(q + 1)$) satisfy $M_k S = S M_k^{\mathsf{T}}$ and
$(M_k)_{i, 0} = \delta_{i, k + 1}$, then the order-$q$ minor ideal of the column space of $S$
coincides with the order-$q$ minor ideal of its bottom-right $(q + 1) \times (q + 1)$ principal
submatrix $S.\mathrm{submatrix}(\mathrm{succ}, \mathrm{succ})$. -/
theorem minorsIdeal_submatrix_succ_of_isSymm {R : Type*} [CommRing R] {q : ℕ}
    {S : Matrix (Fin (q + 2)) (Fin (q + 2)) R} (hS : S.IsSymm)
    (M : Fin (q + 1) → Matrix (Fin (q + 2)) (Fin (q + 2)) R)
    (hM_comm : ∀ k, M k * S = S * (M k)ᵀ)
    (hM_col0 : ∀ k i, M k i 0 = if i = k.succ then 1 else 0) :
    (LinearMap.range S.mulVecLin).minorsIdeal q =
      (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal q := by
  classical
  let S'' : Matrix (Fin (q + 1)) (Fin (q + 1)) R := S.submatrix Fin.succ Fin.succ
  refine le_antisymm ?_ ?_
  · rcases q with _ | t
    · simp
    · refine (minorsIdeal_stepA M hM_comm hM_col0).trans ?_
      let S' : Matrix (Fin (t + 2)) (Fin (t + 3)) R := S.submatrix Fin.succ _root_.id
      let J : Ideal R := (LinearMap.range S''.mulVecLin).minorsIdeal (t + 1)
      have hsym (i j : Fin (t + 3)) : S i j = S j i := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS j) i
      change (LinearMap.range S'.mulVecLin).minorsIdeal (t + 1) ≤ J
      rw [S'.minorsIdeal_range_eq_span_det_submatrix (t + 1), Ideal.span_le]
      rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only; rw [SetLike.mem_coe]
      by_cases hrinj : Injective r
      · by_cases hcinj : Injective c
        · by_cases hc0 : (0 : Fin (t + 3)) ∈ Set.range c
          · obtain ⟨σ, d, hdinj, hc0', hd_succ⟩ := exists_swap_zero_and_pred hcinj hc0
            rw [det_col_perm_eq (S'.submatrix r c) σ]
            refine J.mul_mem_left _ ?_
            have hsym_minor : ((S'.submatrix r c).submatrix _root_.id σ).det =
                (S.submatrix (Fin.cases 0 (Fin.succ ∘ d)) (Fin.succ ∘ r)).det := by
              rw [← Matrix.det_transpose ((S'.submatrix r c).submatrix _root_.id σ)]
              congr 1; ext b a
              exact Fin.cases (by simp [S', hc0', hsym])
                (fun j ↦ by simp [S', ← hd_succ j, hsym]) b
            rw [hsym_minor]
            by_cases hCase1 : ∃ k : Fin (t + 2), k ∉ Set.range d ∧ k ∉ Set.range r
            · obtain ⟨k, hkd, hkr⟩ := hCase1
              have hk_d (j : Fin t) : d j ≠ k := fun h ↦ hkd ⟨j, h⟩
              have hk_r (a : Fin (t + 1)) : r a ≠ k := fun h ↦ hkr ⟨a, h⟩
              let v : Fin (t + 1) → Fin (t + 2) → R := fun a ↦ S''.col (r a)
              have hv (a : Fin (t + 1)) : v a ∈ LinearMap.range S''.mulVecLin :=
                ⟨Pi.single (r a) 1, by ext x; simp [v]⟩
              let u : Fin (t + 1) → Fin (t + 2) → R := fun a ↦
                S''.mulVecLin (fun l ↦ M k (r a).succ l.succ)
              have hinter (a : Fin (t + 1)) (m : Fin (t + 2)) :
                  u a m = (if m = k then S 0 (r a).succ else 0) +
                    ∑ l : Fin (t + 2), M k m.succ l.succ * v a l := by
                have hcomm := congr_fun (congr_fun (hM_comm k) m.succ) (r a).succ
                simp only [Matrix.mul_apply, Matrix.transpose_apply] at hcomm
                rw [Fin.sum_univ_succ, eq_comm, Fin.sum_univ_succ, eq_comm] at hcomm
                simp only [hM_col0 k m.succ, hM_col0 k (r a).succ, Fin.succ_inj, hk_r a,
                  ↓reduceIte, mul_zero, zero_add] at hcomm
                simpa [u, v, S'', Matrix.mulVec, dotProduct] using hcomm.symm
              have hmem := det_cons_mem_minorsIdeal_of_intertwined
                (LinearMap.range S''.mulVecLin) hv (fun a ↦ S 0 (r a).succ) d hk_d
                (fun _ ↦ LinearMap.mem_range_self _ _) (fun l m ↦ M k m.succ l.succ) hinter
              rw [← Matrix.det_transpose (S.submatrix (Fin.cases 0 (Fin.succ ∘ d)) (Fin.succ ∘ r))]
              convert hmem using 2; ext a b
              refine Fin.cases ?_ (fun j ↦ ?_) b <;> simp [v, S'']
            · push Not at hCase1
              have hcover (k : Fin (t + 2)) : k ∈ Set.range d ∨ k ∈ Set.range r :=
                if hk : k ∈ Set.range d then Or.inl hk else Or.inr (hCase1 k hk)
              have ht0 : t ≠ 0 := by
                rintro rfl
                have hle := Fintype.card_le_of_surjective r fun k ↦
                  (hcover k).resolve_left (by rintro ⟨j, -⟩; exact j.elim0)
                simp at hle
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
              exact stepB_case2_minor_mem hS M hM_comm hM_col0 hdinj hrinj hcover
          · let c' : Fin (t + 1) → Fin (t + 2) := fun b ↦ (c b).pred (fun h0 ↦ hc0 ⟨b, h0⟩)
            rw [show S'.submatrix r c = S''.submatrix r c' by
              ext a b; simp [S', S'', c', Fin.succ_pred]]
            exact S''.det_submatrix_mem_minorsIdeal_range r c'
        · obtain ⟨b₁, b₂, hcb, hne⟩ := Function.not_injective_iff.mp hcinj
          rw [Matrix.det_zero_of_column_eq hne (fun a ↦ by simp [hcb])]; exact zero_mem _
      · obtain ⟨a₁, a₂, hra, hne⟩ := Function.not_injective_iff.mp hrinj
        rw [Matrix.det_zero_of_row_eq hne (funext fun b ↦ by simp [hra])]; exact zero_mem _
  · rw [S''.minorsIdeal_range_eq_span_det_submatrix q, Ideal.span_le]
    rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only; rw [SetLike.mem_coe]
    exact S.det_submatrix_mem_minorsIdeal_range (Fin.succ ∘ r) (Fin.succ ∘ c)

end SymmetricIntertwined

end Matrix

/-! ### Concrete `[Nontrivial]` witnesses and sharpness counterexamples over `ℚ[X]` -/

namespace FittingIdeal

/-- Concrete `[Nontrivial]` witness for `FittingIdeal.quotient_span_one` over `ℚ[X]`:
for the finite commutative `ℚ[X]`-algebra `A = ℚ[X] × (ℚ[X] ⧸ (X))` (where `1_A = (1, 1)` embeds
diagonally), the Fitting chain `(⊥, (X), ⊤)` of `A` shifts to `((X), ⊤)` on `A ⧸ (ℚ[X] · 1_A)`,
with `(X)` a nontrivial proper ideal (`⊥ < (X) < ⊤`). -/
theorem quotient_span_one_ratPoly_witness :
    let A := ℚ[X] × (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])})
    TauCeti.fittingIdeal ℚ[X] A 0 = ⊥ ∧
    TauCeti.fittingIdeal ℚ[X] A 1 = Ideal.span {(Polynomial.X : ℚ[X])} ∧
    TauCeti.fittingIdeal ℚ[X] (A ⧸ Submodule.span ℚ[X] {(1 : A)}) 0 =
      Ideal.span {(Polynomial.X : ℚ[X])} ∧
    TauCeti.fittingIdeal ℚ[X] A 2 = ⊤ ∧
    TauCeti.fittingIdeal ℚ[X] (A ⧸ Submodule.span ℚ[X] {(1 : A)}) 1 = ⊤ ∧
    Ideal.span {(Polynomial.X : ℚ[X])} ≠ ⊥ ∧
    Ideal.span {(Polynomial.X : ℚ[X])} ≠ ⊤ := by
  dsimp only
  let Q := ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X])}
  let eSwap : (ℚ[X] × Q) ≃ₗ[ℚ[X]] (Q × ℚ[X]) := LinearEquiv.prodComm ℚ[X] ℚ[X] Q
  have hf0 : TauCeti.fittingIdeal ℚ[X] (ℚ[X] × Q) 0 = ⊥ := by
    rw [TauCeti.fittingIdeal_prod_zero,
      TauCeti.fittingIdeal_eq_bot_of_lt_finrank
        (by rw [Module.finrank_self]; exact Nat.zero_lt_one), Submodule.bot_mul]
  have hf1 : TauCeti.fittingIdeal ℚ[X] (ℚ[X] × Q) 1 = Ideal.span {(Polynomial.X : ℚ[X])} := by
    have hshift := TauCeti.fittingIdeal_prod_add_finrank ℚ[X] Q ℚ[X] 0
    rw [Module.finrank_self, Nat.zero_add] at hshift
    rw [TauCeti.fittingIdeal_congr eSwap 1, hshift, TauCeti.fittingIdeal_quotient_zero]
  have hf2 : TauCeti.fittingIdeal ℚ[X] (ℚ[X] × Q) 2 = ⊤ := by
    have hshift := TauCeti.fittingIdeal_prod_add_finrank ℚ[X] Q ℚ[X] 1
    rw [Module.finrank_self] at hshift
    rw [TauCeti.fittingIdeal_congr eSwap 2, hshift, TauCeti.fittingIdeal_quotient_succ]
  have hne_bot : Ideal.span {(Polynomial.X : ℚ[X])} ≠ ⊥ := Submodule.ne_bot_iff _ |>.mpr
    ⟨Polynomial.X, Ideal.mem_span_singleton_self _, Polynomial.X_ne_zero⟩
  have hne_top : Ideal.span {(Polynomial.X : ℚ[X])} ≠ ⊤ := fun htop ↦ by
    obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℚ[X]) ∈ _)
    have heval := congrArg (Polynomial.eval (0 : ℚ)) hp
    simp at heval
  exact ⟨hf0, hf1, (FittingIdeal.quotient_span_one 0).symm.trans hf1, hf2,
    (FittingIdeal.quotient_span_one 1).symm.trans hf2, hne_bot, hne_top⟩

end FittingIdeal

namespace Matrix

/-- Hypothesis-sharpness counterexample for `Matrix.minorsIdeal_submatrix_succ_of_isSymm` over
`ℚ[X]` when the intertwining hypothesis `∀ k, M k * S = S * (M k)ᵀ` is omitted: the symmetric
$3 \times 3$ matrix $S = \mathrm{diag}(X, 0, 0)$ and matrices $(M_k)_{i, j} = \delta_{i, k + 1}
\delta_{j, 0}$ satisfy `S.IsSymm` and `∀ k i, M k i 0 = if i = k.succ then 1 else 0`, yet
$I_1(S) = (X) \ne \bot = I_1(S.\mathrm{submatrix}(\mathrm{succ}, \mathrm{succ}))$, and consequently
no family $M'$ can intertwine $S$ with those initial columns. -/
theorem minorsIdeal_submatrix_succ_diagonal_ratPoly_ne :
    let S : Matrix (Fin 3) (Fin 3) ℚ[X] := Matrix.diagonal ![Polynomial.X, 0, 0]
    let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ[X] :=
      fun k ↦ Matrix.of fun i j ↦ if i = k.succ ∧ j = 0 then 1 else 0
    S.IsSymm ∧
    (∀ k i, M k i 0 = if i = k.succ then 1 else 0) ∧
    (LinearMap.range S.mulVecLin).minorsIdeal 1 = Ideal.span {(Polynomial.X : ℚ[X])} ∧
    (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal 1 = ⊥ ∧
    (LinearMap.range S.mulVecLin).minorsIdeal 1 ≠
      (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal 1 ∧
    ¬ ∃ M' : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ[X],
      (∀ k, M' k * S = S * (M' k)ᵀ) ∧
      (∀ k i, M' k i 0 = if i = k.succ then 1 else 0) := by
  dsimp only
  let S : Matrix (Fin 3) (Fin 3) ℚ[X] := Matrix.diagonal ![Polynomial.X, 0, 0]
  let M : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ[X] :=
    fun k ↦ Matrix.of fun i j ↦ if i = k.succ ∧ j = 0 then 1 else 0
  have hS : S.IsSymm := Matrix.diagonal_transpose _
  have hI_S : (LinearMap.range S.mulVecLin).minorsIdeal 1 =
      Ideal.span {(Polynomial.X : ℚ[X])} := by
    rw [S.minorsIdeal_range_eq_span_det_submatrix 1]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_singleton_le_iff_mem _ |>.mpr
      (Ideal.subset_span ⟨(fun _ ↦ 0, fun _ ↦ 0), by simp [S]⟩))
    rintro _ ⟨⟨r, c⟩, rfl⟩; dsimp only
    rw [SetLike.mem_coe, Matrix.det_fin_one, Matrix.submatrix_apply]
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, r 0 = i := ⟨r 0, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, c 0 = j := ⟨c 0, rfl⟩
    rw [hi, hj]; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_sub : S.submatrix Fin.succ Fin.succ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hI_sub : (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal 1 = ⊥ := by
    rw [hS_sub, Matrix.mulVecLin_zero, LinearMap.range_zero, Submodule.minorsIdeal_bot]
  have hne : (LinearMap.range S.mulVecLin).minorsIdeal 1 ≠
      (LinearMap.range (S.submatrix Fin.succ Fin.succ).mulVecLin).minorsIdeal 1 := by
    rw [hI_S, hI_sub, Submodule.ne_bot_iff]
    exact ⟨Polynomial.X, Ideal.mem_span_singleton_self _, Polynomial.X_ne_zero⟩
  exact ⟨hS, fun k i ↦ by simp, hI_S, hI_sub, hne,
    fun ⟨M', hcomm, hcol0⟩ ↦ hne (Matrix.minorsIdeal_submatrix_succ_of_isSymm hS M' hcomm hcol0)⟩

end Matrix

end
