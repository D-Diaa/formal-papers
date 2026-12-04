/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.Data.Int.NatPrime
import Mathlib.LinearAlgebra.Quotient.Pi
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Kernel
import TauCeti.RingTheory.FittingIdeal.Matrix

/-!
# Principal-Ideal-Domain Smith Normal Form, Reduction Nullity, and Inverse Denominator Ideals

This module establishes the general square Smith normal form over any principal ideal domain
(allowing singular matrices and zero invariant factors), computes the minor ideals of the column
space, all Fitting ideals of the cokernel, the explicit coordinate quotient decomposition of the
cokernel, and the cokernel annihilator from any two-sided unimodular diagonalization, proves
uniqueness of invariant factors up to associates over any integral domain, characterizes the
kernel dimension and rank of matrix reductions along ring homomorphisms into fields (specializing
to residue fields modulo irreducible elements of a principal ideal domain), and identifies the
ideal of scalars clearing the denominators of the fraction-field matrix inverse with the cokernel
annihilator and the top invariant factor ideal. All definitions and results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization`: explicit `R`-linear equivalence
  `((ι → R) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[R] ((i : ι) → R ⧸ Ideal.span {s i})` induced by any
  two-sided unimodular diagonalization `L * A * Q = diagonal s`.
* `PaperLib.Matrix.invDenomIdeal`: for a square matrix `A : Matrix ι ι R` and a commutative
  `R`-algebra `K`, the ideal of scalars `g : R` clearing all denominators of
  `(A.map (algebraMap R K))⁻¹`.

## Main results

* `PaperLib.Matrix.exists_smith_normal_form_of_isPrincipalIdealRing`,
  `PaperLib.Matrix.exists_smith_normal_form_of_equiv`,
  `PaperLib.Matrix.exists_smith_normal_form_fintype`: existence of unimodular transformations
  `L, Q` and a divisibility chain `s` with `L * A * Q = diagonal s` for any square matrix over a
  principal ideal domain.
* `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization_mk_apply`,
  `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization_symm_mk`,
  `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization_symm_single_mk`,
  `PaperLib.Matrix.annihilator_coker_eq_iInf_of_mul_mul_eq_diagonal`: coordinate evaluation and
  cokernel annihilator intersection formula for any unimodular diagonalization.
* `PaperLib.Matrix.minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.annihilator_coker_eq_span_last_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.associated_of_mul_mul_eq_diagonal`: minor ideals, Fitting ideals, top-factor
  cokernel annihilator, and uniqueness of invariant factors up to associates.
* `PaperLib.Matrix.finrank_ker_map_eq_card_filter_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.rank_map_eq_card_filter_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.card_filter_eq_zero_eq_sub_rank_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.rank_map_quotient_eq_card_not_dvd_of_mul_mul_eq_diagonal`: nullity and rank of
  matrix specializations into fields and residue fields `R ⧸ Ideal.span {φ}` at irreducibles `φ`.
* `PaperLib.Matrix.mem_invDenomIdeal_iff`, `PaperLib.Matrix.mem_invDenomIdeal_of_forall`,
  `PaperLib.Matrix.mul_inv_map_mem_range_of_mem_invDenomIdeal`,
  `PaperLib.Matrix.coe_invDenomIdeal`, `PaperLib.Matrix.det_mem_invDenomIdeal`,
  `PaperLib.Matrix.invDenomIdeal_eq_annihilator_coker_of_injective`,
  `PaperLib.Matrix.invDenomIdeal_eq_annihilator_coker`,
  `PaperLib.Matrix.forall_mul_inv_map_mem_range_iff_forall_dvd_of_injective`,
  `PaperLib.Matrix.forall_mul_inv_map_mem_range_iff_last_dvd_of_injective`,
  `PaperLib.Matrix.invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal_of_injective`,
  `PaperLib.Matrix.setOf_forall_mul_inv_map_mem_range_eq_span_last_of_injective`,
  `PaperLib.Matrix.forall_mul_inv_map_mem_range_iff_forall_dvd`,
  `PaperLib.Matrix.forall_mul_inv_map_mem_range_iff_last_dvd`,
  `PaperLib.Matrix.invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal`,
  `PaperLib.Matrix.setOf_forall_mul_inv_map_mem_range_eq_span_last`: inverse denominator-clearer
  ideal API, unconditional determinant clearing, and characterization via invariant-factor
  divisibility over fields with an injective algebra map (in particular, fraction fields).

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, `ISBN 978-0-387-95385-4`.
* C. C. MacDuffee, *The Theory of Matrices*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Vol. 2, Springer-Verlag, Berlin, 1933, `doi:10.1007/978-3-642-99234-6`,
  `ISBN 978-3-642-98421-1`.
* N. Bourbaki, *Algebra I: Chapters 1–3*, Elements of Mathematics, Springer-Verlag, Berlin,
  1998, `ISBN 3-540-64243-9`.

## Tags

Smith normal form, invariant factors, principal ideal domain, Fitting ideal, cokernel,
denominator ideal
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Square Smith normal form over principal ideal domains -/

section SmithNormalFormPID

private lemma exists_fin_two_diagonal_dvd {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a b : R) :
    ∃ (L Q : Matrix (Fin 2) (Fin 2) R) (g c : R),
      L.det = 1 ∧ Q.det = 1 ∧ g ∣ c ∧ g ∣ a ∧ g ∣ b ∧
        L * diagonal ![a, b] * Q = diagonal ![g, c] := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (Ideal.span ({a, b} : Set R))
  have ha_mem : a ∈ Submodule.span R ({g} : Set R) := hg ▸ Ideal.subset_span (by simp)
  have hb_mem : b ∈ Submodule.span R ({g} : Set R) := hg ▸ Ideal.subset_span (by simp)
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.mp ha_mem
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb_mem
  by_cases hg0 : g = 0
  · subst hg0
    simp only [zero_mul] at ha' hb'
    subst ha' hb'
    exact ⟨1, 1, 0, 0, det_one, det_one, dvd_rfl, dvd_rfl, dvd_rfl, by simp⟩
  · have hg_pair : g ∈ Ideal.span ({a, b} : Set R) := hg ▸ Ideal.mem_span_singleton_self g
    obtain ⟨u, v, huv0⟩ := Ideal.mem_span_pair.mp hg_pair
    have huv : u * a' + v * b' = 1 := by
      apply mul_left_cancel₀ hg0
      calc
        g * (u * a' + v * b') = u * (g * a') + v * (g * b') := by ring
        _ = u * a + v * b := by rw [← ha', ← hb']
        _ = g := huv0
        _ = g * 1 := (mul_one g).symm
    let L : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![-b' * v, 1 - b' * v]]
    let Q : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![u, -b'], ![v, a']]
    refine ⟨L, Q, g, g * a' * b', ?_, ?_, ⟨a' * b', by ring⟩, ⟨a', ha'⟩, ⟨b', hb'⟩, ?_⟩
    · simp only [L, det_fin_two_of]
      ring
    · simp only [Q, det_fin_two_of]
      linear_combination huv
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [L, Q, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, of_apply, cons_val_zero, cons_val_one, diagonal_apply_eq,
          diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero,
          ha', hb', mul_zero, add_zero, zero_add]
      · linear_combination g * huv
      · ring
      · linear_combination -g * b' * v * huv
      · ring

private def blockDiagEquiv {α β γ R : Type*} [Zero R] (e : α ⊕ β ≃ γ)
    (A : Matrix α α R) (B : Matrix β β R) : Matrix γ γ R :=
  (fromBlocks A 0 0 B).submatrix e.symm e.symm

private lemma blockDiagEquiv_det {α β γ R : Type*} [CommRing R]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (A : Matrix α α R) (B : Matrix β β R) :
    (blockDiagEquiv e A B).det = A.det * B.det := by
  rw [blockDiagEquiv, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

private lemma blockDiagEquiv_mul {α β γ R : Type*} [Semiring R]
    [Fintype α] [Fintype β] [Fintype γ] (e : α ⊕ β ≃ γ)
    (A₁ A₂ : Matrix α α R) (B₁ B₂ : Matrix β β R) :
    blockDiagEquiv e A₁ B₁ * blockDiagEquiv e A₂ B₂ =
      blockDiagEquiv e (A₁ * A₂) (B₁ * B₂) := by
  rw [blockDiagEquiv, blockDiagEquiv, blockDiagEquiv,
    submatrix_mul_equiv _ _ _ e.symm _, fromBlocks_multiply]
  simp

private lemma blockDiagEquiv_diagonal {α β γ R : Type*} [Zero R]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (d : γ → R) :
    diagonal d =
      blockDiagEquiv e (diagonal (fun i ↦ d (e (Sum.inl i))))
        (diagonal (fun j ↦ d (e (Sum.inr j)))) := by
  ext x y
  rw [blockDiagEquiv, submatrix_apply]
  obtain ⟨x | x, rfl⟩ := e.surjective x <;> obtain ⟨y | y, rfl⟩ := e.surjective y <;>
    simp [diagonal_apply, e.injective.eq_iff]

private def unitSumFinEquiv (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv x := by cases x <;> simp
  right_inv y := by refine Fin.cases ?_ ?_ y <;> simp

private def finTwoSumFinEquiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

@[simp]
private lemma finTwoSumFinEquiv_inl_zero (m : ℕ) : finTwoSumFinEquiv m (Sum.inl 0) = 0 := by
  ext
  simp [finTwoSumFinEquiv]

@[simp]
private lemma finTwoSumFinEquiv_inl_one (m : ℕ) : finTwoSumFinEquiv m (Sum.inl 1) = 1 := by
  ext
  simp [finTwoSumFinEquiv]

@[simp]
private lemma finTwoSumFinEquiv_inr (m : ℕ) (k : Fin m) :
    finTwoSumFinEquiv m (Sum.inr k) = k.succ.succ := by
  ext
  simp only [finTwoSumFinEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_succ]
  omega

private lemma exists_mul_mul_diagonal_eq_diagonal_chain {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ∀ (n : ℕ) (d : Fin n → R),
      ∃ (L Q : Matrix (Fin n) (Fin n) R) (s : Fin n → R),
        L.det = 1 ∧ Q.det = 1 ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) ∧
          L * diagonal d * Q = diagonal s
  | 0, d => ⟨1, 1, d, det_one, det_one, fun i ↦ Fin.elim0 i, by simp⟩
  | 1, d => ⟨1, 1, d, det_one, det_one, fun i j _ ↦ by rw [Subsingleton.elim i j], by simp⟩
  | m + 2, d => by
    -- Step 1: Apply the inductive hypothesis to the tail entries `d 1, ..., d (m + 1)`.
    let e₁ := unitSumFinEquiv (m + 1)
    obtain ⟨L₁, Q₁, t, hL₁, hQ₁, ht_chain, h₁⟩ :=
      exists_mul_mul_diagonal_eq_diagonal_chain (m + 1) (fun j ↦ d j.succ)
    let L₁' := blockDiagEquiv e₁ (1 : Matrix Unit Unit R) L₁
    let Q₁' := blockDiagEquiv e₁ (1 : Matrix Unit Unit R) Q₁
    have hL₁'_det : L₁'.det = 1 := by simp [L₁', blockDiagEquiv_det, hL₁]
    have hQ₁'_det : Q₁'.det = 1 := by simp [Q₁', blockDiagEquiv_det, hQ₁]
    let d₁ : Fin (m + 2) → R := Fin.cons (d 0) t
    have hstep₁ : L₁' * diagonal d * Q₁' = diagonal d₁ := by
      rw [blockDiagEquiv_diagonal e₁ d, blockDiagEquiv_diagonal e₁ d₁,
        blockDiagEquiv_mul, blockDiagEquiv_mul]
      refine congr_arg₂ (blockDiagEquiv e₁) ?_ ?_
      · simp [e₁, unitSumFinEquiv, d₁]
      · simpa [e₁, unitSumFinEquiv, d₁] using h₁
    -- Step 2: Reduce the leading `2 × 2` diagonal block `(d 0, t 0)` to `(g, c)`.
    let e₂ := finTwoSumFinEquiv m
    obtain ⟨L₂, Q₂, g, c, hL₂, hQ₂, hgc, _, hgt₀, h₂⟩ :=
      exists_fin_two_diagonal_dvd (d 0) (t 0)
    let L₂' := blockDiagEquiv e₂ L₂ (1 : Matrix (Fin m) (Fin m) R)
    let Q₂' := blockDiagEquiv e₂ Q₂ (1 : Matrix (Fin m) (Fin m) R)
    have hL₂'_det : L₂'.det = 1 := by simp [L₂', blockDiagEquiv_det, hL₂]
    have hQ₂'_det : Q₂'.det = 1 := by simp [Q₂', blockDiagEquiv_det, hQ₂]
    let w : Fin (m + 1) → R := Fin.cons c (fun k : Fin m ↦ t k.succ)
    let d₂ : Fin (m + 2) → R := Fin.cons g w
    have hstep₂ : L₂' * diagonal d₁ * Q₂' = diagonal d₂ := by
      rw [blockDiagEquiv_diagonal e₂ d₁, blockDiagEquiv_diagonal e₂ d₂,
        blockDiagEquiv_mul, blockDiagEquiv_mul]
      refine congr_arg₂ (blockDiagEquiv e₂) ?_ ?_
      · have hd₁_inl : (fun i : Fin 2 ↦ d₁ (e₂ (Sum.inl i))) = ![d 0, t 0] := by
          ext i
          fin_cases i <;> simp [e₂, d₁]
        have hd₂_inl : (fun i : Fin 2 ↦ d₂ (e₂ (Sum.inl i))) = ![g, c] := by
          ext i
          fin_cases i <;> simp [e₂, d₂, w]
        rw [hd₁_inl, hd₂_inl, h₂]
      · simp only [Matrix.one_mul, Matrix.mul_one]
        congr 1
        ext k
        simp [e₂, d₁, d₂, w]
    -- Step 3: Factor `g` out of `w = (c, t 1, ..., t m)` and recursively sort its cofactor.
    have hgw : ∀ j : Fin (m + 1), g ∣ w j := by
      refine Fin.cases hgc fun k ↦ ?_
      exact dvd_trans hgt₀ (ht_chain (Fin.zero_le k.succ))
    choose u hu using hgw
    obtain ⟨L₃, Q₃, s', hL₃, hQ₃, hs'_chain, h₃⟩ :=
      exists_mul_mul_diagonal_eq_diagonal_chain (m + 1) u
    have hw_diag : diagonal w = g • diagonal u := by
      rw [← Matrix.diagonal_smul]
      congr 1
      ext i
      simp [hu]
    have h₃_scaled : L₃ * diagonal w * Q₃ = diagonal (fun j ↦ g * s' j) := by
      rw [hw_diag, Matrix.mul_smul, Matrix.smul_mul, h₃, ← Matrix.diagonal_smul]
      rfl
    let L₃' := blockDiagEquiv e₁ (1 : Matrix Unit Unit R) L₃
    let Q₃' := blockDiagEquiv e₁ (1 : Matrix Unit Unit R) Q₃
    have hL₃'_det : L₃'.det = 1 := by simp [L₃', blockDiagEquiv_det, hL₃]
    have hQ₃'_det : Q₃'.det = 1 := by simp [Q₃', blockDiagEquiv_det, hQ₃]
    let s : Fin (m + 2) → R := Fin.cons g (fun j ↦ g * s' j)
    have hstep₃ : L₃' * diagonal d₂ * Q₃' = diagonal s := by
      rw [blockDiagEquiv_diagonal e₁ d₂, blockDiagEquiv_diagonal e₁ s,
        blockDiagEquiv_mul, blockDiagEquiv_mul]
      refine congr_arg₂ (blockDiagEquiv e₁) ?_ ?_
      · simp [e₁, unitSumFinEquiv, d₂, s]
      · simpa [e₁, unitSumFinEquiv, d₂, s] using h₃_scaled
    -- Step 4: Compose the three block transforms and verify the divisibility chain `s`.
    refine ⟨L₃' * L₂' * L₁', Q₁' * Q₂' * Q₃', s, ?_, ?_, ?_, ?_⟩
    · simp [det_mul, hL₃'_det, hL₂'_det, hL₁'_det]
    · simp [det_mul, hQ₁'_det, hQ₂'_det, hQ₃'_det]
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro _
          simp [s]
        · intro k _
          simp [s]
      · intro a
        refine Fin.cases ?_ ?_ j
        · intro hij
          exact False.elim (Nat.not_succ_le_zero a hij)
        · intro b hij
          have hab : a ≤ b := Fin.succ_le_succ_iff.mp hij
          simp only [s, Fin.cons_succ]
          exact mul_dvd_mul_left g (hs'_chain hab)
    · calc
        (L₃' * L₂' * L₁') * diagonal d * (Q₁' * Q₂' * Q₃') =
            L₃' * (L₂' * (L₁' * diagonal d * Q₁') * Q₂') * Q₃' := by
          simp only [Matrix.mul_assoc]
        _ = diagonal s := by rw [hstep₁, hstep₂, hstep₃]

/-- Every `n × n` matrix `A` over a principal ideal domain admits matrices `L` and `Q` of unit
determinant and a divisibility chain `s : Fin n → R` (`s i ∣ s j` for `i ≤ j`, allowing zero
entries) such that `L * A * Q = diagonal s`. -/
theorem exists_smith_normal_form_of_isPrincipalIdealRing {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    ∃ (L Q : Matrix (Fin n) (Fin n) R) (s : Fin n → R), IsUnit L.det ∧ IsUnit Q.det ∧
      (∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) ∧ L * A * Q = diagonal s := by
  obtain ⟨L₀, Q₀, d, hL₀, hQ₀, h₀⟩ := exists_mul_mul_eq_diagonal A
  obtain ⟨L₁, Q₁, s, hL₁, hQ₁, hs, h₁⟩ := exists_mul_mul_diagonal_eq_diagonal_chain n d
  refine ⟨L₁ * L₀, Q₀ * Q₁, s, ?_, ?_, hs, ?_⟩
  · rw [det_mul, hL₁, one_mul]
    exact hL₀
  · rw [det_mul, hQ₁, mul_one]
    exact hQ₀
  · calc
      (L₁ * L₀) * A * (Q₀ * Q₁) = L₁ * (L₀ * A * Q₀) * Q₁ := by simp only [Matrix.mul_assoc]
      _ = diagonal s := by rw [h₀, h₁]

/-- Smith normal form over a principal ideal domain along an explicit bijection `e : ι ≃ Fin n`. -/
theorem exists_smith_normal_form_of_equiv {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι R) :
    ∃ (L Q : Matrix ι ι R) (s : Fin n → R), IsUnit L.det ∧ IsUnit Q.det ∧
      (∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) ∧ L * A * Q = (diagonal s).submatrix e e := by
  obtain ⟨L₀, Q₀, s, hL₀, hQ₀, hs, h₀⟩ :=
    exists_smith_normal_form_of_isPrincipalIdealRing (A.submatrix e.symm e.symm)
  refine ⟨L₀.submatrix e e, Q₀.submatrix e e, s, ?_, ?_, hs, ?_⟩
  · rwa [det_submatrix_equiv_self]
  · rwa [det_submatrix_equiv_self]
  · have hA : A = (A.submatrix e.symm e.symm).submatrix e e := by
      ext i j
      simp
    conv_lhs => rw [hA]
    rw [submatrix_mul_equiv _ _ _ e _, submatrix_mul_equiv _ _ _ e _, h₀]

/-- Smith normal form for any finite-type indexed square matrix over a principal ideal domain. -/
theorem exists_smith_normal_form_fintype {R ι : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    ∃ (L Q : Matrix ι ι R) (s : Fin (Fintype.card ι) → R) (e : ι ≃ Fin (Fintype.card ι)),
      IsUnit L.det ∧ IsUnit Q.det ∧
        (∀ ⦃i j : Fin (Fintype.card ι)⦄, i ≤ j → s i ∣ s j) ∧
        L * A * Q = (diagonal s).submatrix e e := by
  let e := Fintype.equivFin ι
  obtain ⟨L, Q, s, hL, hQ, hs, h⟩ := exists_smith_normal_form_of_equiv e A
  exact ⟨L, Q, s, e, hL, hQ, hs, h⟩

end SmithNormalFormPID

/-! ### Minor ideals, Fitting ideals, cokernel decomposition, and uniqueness -/

section CokernelAndFitting

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

private noncomputable def mulVecLinearEquivOfIsUnitDet (L : Matrix ι ι R) (hL : IsUnit L.det) :
    (ι → R) ≃ₗ[R] (ι → R) where
  toFun := L.mulVecLin
  invFun := L⁻¹.mulVecLin
  map_add' := map_add L.mulVecLin
  map_smul' := map_smul L.mulVecLin
  left_inv x := by simp [mulVec_mulVec, nonsing_inv_mul L hL]
  right_inv x := by simp [mulVec_mulVec, mul_nonsing_inv L hL]

private lemma map_range_mulVecLin_eq_pi_span_of_mul_mul_eq_diagonal {A L Q : Matrix ι ι R}
    {s : ι → R} (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    (LinearMap.range A.mulVecLin).map (mulVecLinearEquivOfIsUnitDet L hL).toLinearMap =
      Submodule.pi Set.univ (fun i ↦ (Ideal.span {s i} : Submodule R R)) := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, forall_const,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ i
    change s i ∣ (L *ᵥ (A *ᵥ x)) i
    refine ⟨(Q⁻¹ *ᵥ x) i, ?_⟩
    have hLA : L *ᵥ (A *ᵥ x) = (diagonal s) *ᵥ (Q⁻¹ *ᵥ x) := by
      calc
        L *ᵥ (A *ᵥ x) = L *ᵥ (A *ᵥ ((Q * Q⁻¹) *ᵥ x)) := by rw [mul_nonsing_inv Q hQ, one_mulVec]
        _ = (L * A * Q) *ᵥ (Q⁻¹ *ᵥ x) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (diagonal s) *ᵥ (Q⁻¹ *ᵥ x) := by rw [h]
    rw [congrFun hLA i, mulVec_diagonal]
  · intro hy
    choose z hz using hy
    refine ⟨A *ᵥ (Q *ᵥ z), ⟨Q *ᵥ z, rfl⟩, ?_⟩
    change L *ᵥ (A *ᵥ (Q *ᵥ z)) = y
    have hLAQ : L *ᵥ (A *ᵥ (Q *ᵥ z)) = (diagonal s) *ᵥ z := by
      rw [← h]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hLAQ]
    ext i
    simpa [mulVec_diagonal] using (hz i).symm

/-- Explicit `R`-linear equivalence between the cokernel `(ι → R) ⧸ LinearMap.range A.mulVecLin`
and the product of cyclic quotients `(i : ι) → R ⧸ Ideal.span {s i}` induced by any two-sided
unit-determinant diagonalization `L * A * Q = diagonal s` (without assuming a divisibility
ordering on `s`). -/
noncomputable def cokerEquivPiQuotientOfDiagonalization (A L Q : Matrix ι ι R) (s : ι → R)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    ((ι → R) ⧸ LinearMap.range A.mulVecLin) ≃ₗ[R] ((i : ι) → R ⧸ Ideal.span {s i}) :=
  (Submodule.Quotient.equiv (LinearMap.range A.mulVecLin)
    (Submodule.pi Set.univ fun i ↦ (Ideal.span {s i} : Submodule R R))
    (mulVecLinearEquivOfIsUnitDet L hL)
    (map_range_mulVecLin_eq_pi_span_of_mul_mul_eq_diagonal hL hQ h)).trans
    (Submodule.quotientPi fun i ↦ (Ideal.span {s i} : Submodule R R))

/-- Coordinate evaluation of `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization` on coset
representatives. -/
@[simp, grind =]
theorem cokerEquivPiQuotientOfDiagonalization_mk_apply (A L Q : Matrix ι ι R) (s : ι → R)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) (x : ι → R) (i : ι) :
    cokerEquivPiQuotientOfDiagonalization A L Q s hL hQ h (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk (Ideal.span {s i}) ((L *ᵥ x) i) := by
  simp [cokerEquivPiQuotientOfDiagonalization, mulVecLinearEquivOfIsUnitDet]

/-- Explicit inverse evaluation of `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization` on
coordinate quotient representatives. -/
@[simp]
theorem cokerEquivPiQuotientOfDiagonalization_symm_mk (A L Q : Matrix ι ι R) (s : ι → R)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) (y : ι → R) :
    (cokerEquivPiQuotientOfDiagonalization A L Q s hL hQ h).symm
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {s i}) (y i)) =
      Submodule.Quotient.mk (L⁻¹ *ᵥ y) := by
  apply (cokerEquivPiQuotientOfDiagonalization A L Q s hL hQ h).injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  simp [mulVec_mulVec, mul_nonsing_inv L hL]

/-- Explicit inverse evaluation of `PaperLib.Matrix.cokerEquivPiQuotientOfDiagonalization` on
single-coordinate quotient generators. -/
@[simp, grind =]
theorem cokerEquivPiQuotientOfDiagonalization_symm_single_mk (A L Q : Matrix ι ι R) (s : ι → R)
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) (i : ι) (r : R) :
    (cokerEquivPiQuotientOfDiagonalization A L Q s hL hQ h).symm
      (Pi.single i (Ideal.Quotient.mk (Ideal.span {s i}) r)) =
      Submodule.Quotient.mk (L⁻¹ *ᵥ Pi.single i r) := by
  have hsingle : Pi.single i (Ideal.Quotient.mk (Ideal.span {s i}) r) =
      fun j ↦ Ideal.Quotient.mk (Ideal.span {s j}) ((Pi.single i r : ι → R) j) := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]
  rw [hsingle, cokerEquivPiQuotientOfDiagonalization_symm_mk]

/-- For any unimodular diagonalization `L * A * Q = diagonal s` over a commutative ring, the
annihilator of the cokernel `(ι → R) ⧸ LinearMap.range A.mulVecLin` is the intersection
`⨅ i, Ideal.span {s i}`. -/
theorem annihilator_coker_eq_iInf_of_mul_mul_eq_diagonal {A L Q : Matrix ι ι R} {s : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) =
      ⨅ i : ι, Ideal.span {s i} := by
  let e := cokerEquivPiQuotientOfDiagonalization A L Q s hL hQ h
  ext r
  simp only [Ideal.mem_iInf]
  rw [show r ∈ Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) ↔
      r ∈ Module.annihilator R ((i : ι) → R ⧸ Ideal.span {s i}) by
    simp only [Module.mem_annihilator]
    exact ⟨fun hr g ↦ e.symm.injective (by simp [map_smul, hr]),
      fun hr q ↦ e.injective (by simp [map_smul, hr])⟩]
  simp only [Module.mem_annihilator]
  constructor
  · intro hr i
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [Algebra.smul_def] using congrFun (hr (Pi.single i 1)) i
  · intro hr g
    ext i
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (g i)
    rw [Pi.smul_apply, ← hy, Pi.zero_apply]
    change Ideal.Quotient.mk (Ideal.span {s i}) (r * y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right y _ (hr i)

/-- If `L * A * Q = diagonal s` with `L, Q` of unit determinant and `s` a divisibility chain, then
for `k ≤ n` the `k`-th minor ideal of `LinearMap.range A.mulVecLin` is generated by the product of
the first `k` invariant factors. -/
theorem minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal {n : ℕ}
    {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R} (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s) {k : ℕ}
    (hk : k ≤ n) :
    (LinearMap.range A.mulVecLin).minorsIdeal k =
      Ideal.span {∏ j : Fin k, s (Fin.castLE hk j)} := by
  apply le_antisymm
  · rw [A.minorsIdeal_range_eq_span_det_submatrix k, Ideal.span_le]
    rintro _ ⟨⟨f, g⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact prod_dvd_det_submatrix_of_mul_mul_eq_diagonal hL hQ hs h hk f g
  · rw [Ideal.span_singleton_le_iff_mem]
    have hsub : ((diagonal s).submatrix (Fin.castLE hk) (Fin.castLE hk)).det =
        ∏ j : Fin k, s (Fin.castLE hk j) :=
      det_submatrix_diagonal s (Fin.castLE_injective hk)
    have hmem := (L * A * Q).det_submatrix_mem_minorsIdeal_range (Fin.castLE hk) (Fin.castLE hk)
    have hle : (LinearMap.range (L * A * Q).mulVecLin).minorsIdeal k ≤
        (LinearMap.range A.mulVecLin).minorsIdeal k := by
      have hmap : LinearMap.range (L * A * Q).mulVecLin =
          (LinearMap.range (A * Q).mulVecLin).map L.mulVecLin := by
        rw [Matrix.mul_assoc, mulVecLin_mul, LinearMap.range_comp]
      rw [hmap]
      refine (Submodule.minorsIdeal_map_le L.mulVecLin _ k).trans
        (Submodule.minorsIdeal_mono ?_ k)
      rw [mulVecLin_mul]
      exact LinearMap.range_comp_le_range Q.mulVecLin A.mulVecLin
    have hmem' := hle hmem
    rwa [h, hsub] at hmem'

/-- If `L * A * Q = diagonal s` with `L, Q` of unit determinant and `s` a divisibility chain, then
for every `k : ℕ` (including `n ≤ k`, where the empty product equals `1` and generates `⊤`) the
`k`-th Fitting ideal of the cokernel `(Fin n → R) ⧸ LinearMap.range A.mulVecLin` is generated by
the product of the first `n - k` invariant factors. -/
theorem fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal {n : ℕ}
    {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R} (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s) (k : ℕ) :
    TauCeti.fittingIdeal R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) k =
      Ideal.span {∏ j : Fin (n - k), s (Fin.castLE (Nat.sub_le n k) j)} := by
  nontriviality R
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective _) k, Submodule.ker_mkQ,
    Module.finrank_fin_fun]
  exact minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs h (Nat.sub_le n k)

/-- If `L * A * Q = diagonal s` with `L, Q` of unit determinant, `s` a divisibility chain, and
`0 < n`, then the annihilator of the cokernel `(Fin n → R) ⧸ LinearMap.range A.mulVecLin` is
generated by the last invariant factor `s ⟨n - 1, _⟩`. -/
theorem annihilator_coker_eq_span_last_of_mul_mul_eq_diagonal {n : ℕ}
    {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R} (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s) (hn : 0 < n) :
    Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin) =
      Ideal.span {s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} := by
  rw [annihilator_coker_eq_iInf_of_mul_mul_eq_diagonal hL hQ h]
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine le_antisymm (iInf_le _ lastIdx) (le_iInf fun i ↦ ?_)
  rw [Ideal.span_singleton_le_span_singleton]
  exact hs (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))

/-- Over an integral domain, the invariant factors in any two Smith normal forms of the same
square matrix `A` are pairwise associated. -/
theorem associated_of_mul_mul_eq_diagonal [IsDomain R] {n : ℕ}
    {A L₁ Q₁ L₂ Q₂ : Matrix (Fin n) (Fin n) R} {s t : Fin n → R}
    (hL₁ : IsUnit L₁.det) (hQ₁ : IsUnit Q₁.det) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j)
    (h₁ : L₁ * A * Q₁ = diagonal s)
    (hL₂ : IsUnit L₂.det) (hQ₂ : IsUnit Q₂.det) (ht : ∀ ⦃i j : Fin n⦄, i ≤ j → t i ∣ t j)
    (h₂ : L₂ * A * Q₂ = diagonal t) (i : Fin n) :
    Associated (s i) (t i) := by
  have hprod_assoc : ∀ (k : ℕ) (hk : k ≤ n),
      Associated (∏ j : Fin k, s (Fin.castLE hk j)) (∏ j : Fin k, t (Fin.castLE hk j)) := by
    intro k hk
    rw [← Ideal.span_singleton_eq_span_singleton,
      ← minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal hL₁ hQ₁ hs h₁ hk,
      ← minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal hL₂ hQ₂ ht h₂ hk]
  let k : ℕ := i
  have hk₁ : k + 1 ≤ n := i.isLt
  have hk₀ : k ≤ n := Nat.le_of_lt hk₁
  obtain ⟨u, hu⟩ := hprod_assoc k hk₀
  obtain ⟨v, hv⟩ := hprod_assoc (k + 1) hk₁
  have hcast_s : ∏ j : Fin (k + 1), s (Fin.castLE hk₁ j) =
      (∏ j : Fin k, s (Fin.castLE hk₀ j)) * s i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  have hcast_t : ∏ j : Fin (k + 1), t (Fin.castLE hk₁ j) =
      (∏ j : Fin k, t (Fin.castLE hk₀ j)) * t i := by
    rw [Fin.prod_univ_castSucc]
    rfl
  rw [hcast_s, hcast_t] at hv
  set Ps := ∏ j : Fin k, s (Fin.castLE hk₀ j)
  set Pt := ∏ j : Fin k, t (Fin.castLE hk₀ j)
  by_cases hPs : Ps = 0
  · have hPt : Pt = 0 := by rw [← hu, hPs, zero_mul]
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hPs
    obtain ⟨j', _, hj'⟩ := Finset.prod_eq_zero_iff.mp hPt
    have hsi : s i = 0 := zero_dvd_iff.mp (hj ▸ hs (Fin.le_of_lt j.isLt))
    have hti : t i = 0 := zero_dvd_iff.mp (hj' ▸ ht (Fin.le_of_lt j'.isLt))
    rw [hsi, hti]
  · have hcancel : s i * (v : R) = (u : R) * t i := by
      apply mul_left_cancel₀ hPs
      calc
        Ps * (s i * (v : R)) = (Ps * s i) * (v : R) := by ring
        _ = Pt * t i := hv
        _ = (Ps * (u : R)) * t i := by rw [← hu]
        _ = Ps * ((u : R) * t i) := by ring
    refine ⟨v * u⁻¹, ?_⟩
    calc
      s i * ↑(v * u⁻¹) = (s i * (v : R)) * ↑u⁻¹ := by rw [Units.val_mul, mul_assoc]
      _ = ((u : R) * t i) * ↑u⁻¹ := by rw [hcancel]
      _ = t i * ((u : R) * ↑u⁻¹) := by ring
      _ = t i := by rw [Units.mul_inv, mul_one]

end CokernelAndFitting

/-! ### Reduction nullity and rank along ring homomorphisms into fields -/

section ReductionRank

/-- Given a unimodular diagonalization `L * A * Q = diagonal s` over a commutative ring `R` and a
ring homomorphism `f : R →+* K` into a field `K`, the kernel dimension of `(A.map f).mulVecLin`
equals the number of indices `i` with `f (s i) = 0`. -/
theorem finrank_ker_map_eq_card_filter_of_mul_mul_eq_diagonal {R K ι : Type*} [CommRing R]
    [Field K] [Fintype ι] [DecidableEq ι] (f : R →+* K) {A L Q : Matrix ι ι R} {s : ι → R}
    [DecidablePred fun i : ι ↦ f (s i) = 0]
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    Module.finrank K (LinearMap.ker (A.map f).mulVecLin) =
      (Finset.univ.filter fun i : ι ↦ f (s i) = 0).card := by
  classical
  have hf_diag : (GeneralLinearGroup.map f (nonsingInvUnit L hL) : Matrix ι ι K) * A.map f *
      (GeneralLinearGroup.map f (nonsingInvUnit Q hQ) : Matrix ι ι K) = diagonal (f ∘ s) := by
    change (L.map f) * (A.map f) * (Q.map f) = diagonal (f ∘ s)
    simpa only [Matrix.map_mul, diagonal_map f.map_zero, Function.comp_def] using
      congrArg (fun M : Matrix ι ι R ↦ M.map f) h
  let e := kerEquivProdTorsionOfDiagonalization (A.map f)
    (GeneralLinearGroup.map f (nonsingInvUnit L hL))
    (GeneralLinearGroup.map f (nonsingInvUnit Q hQ))
    (f ∘ s) (by simpa using hf_diag) (RingHom.id K)
  have hsub : Subsingleton ((i : {i : ι // (f ∘ s) i ≠ 0}) →
      Submodule.torsionBy K K ((RingHom.id K) ((f ∘ s) i))) := by
    refine ⟨fun x y ↦ funext fun i ↦ Subtype.ext ?_⟩
    have hx : f (s i.1) * (x i : K) = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, RingHom.id_apply, Function.comp_apply,
        smul_eq_mul] using (x i).property
    have hy : f (s i.1) * (y i : K) = 0 := by
      simpa only [Submodule.mem_torsionBy_iff, RingHom.id_apply, Function.comp_apply,
        smul_eq_mul] using (y i).property
    have hx0 : (x i : K) = 0 := (mul_eq_zero.mp hx).resolve_left i.property
    have hy0 : (y i : K) = 0 := (mul_eq_zero.mp hy).resolve_left i.property
    rw [hx0, hy0]
  have hfin0 : Module.finrank K ((i : {i : ι // (f ∘ s) i ≠ 0}) →
      Submodule.torsionBy K K ((RingHom.id K) ((f ∘ s) i))) = 0 :=
    @Module.finrank_eq_zero_of_subsingleton K _ _ _ _ _ hsub
  have hid : (A.map f).map (RingHom.id K) = A.map f := by
    ext i j
    rfl
  rw [← hid, e.finrank_eq, Module.finrank_prod, hfin0, add_zero, Module.finrank_pi,
    Fintype.card_subtype]
  congr 1
  ext i
  simp

/-- Given a unimodular diagonalization `L * A * Q = diagonal s` over a commutative ring `R` and a
ring homomorphism `f : R →+* K` into a field `K`, the matrix rank of `A.map f` equals the number
of indices `i` with `f (s i) ≠ 0`. -/
theorem rank_map_eq_card_filter_of_mul_mul_eq_diagonal {R K ι : Type*} [CommRing R] [Field K]
    [Fintype ι] [DecidableEq ι] (f : R →+* K) {A L Q : Matrix ι ι R} {s : ι → R}
    [DecidablePred fun i : ι ↦ f (s i) ≠ 0]
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    (A.map f).rank = (Finset.univ.filter fun i : ι ↦ f (s i) ≠ 0).card := by
  classical
  have hker := finrank_ker_map_eq_card_filter_of_mul_mul_eq_diagonal f hL hQ h
  have hrn := LinearMap.finrank_range_add_finrank_ker (A.map f).mulVecLin
  rw [Module.finrank_pi_fintype K] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrn
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i : ι ↦ f (s i) = 0)
  rw [Finset.card_univ] at hpart
  have hrk : (A.map f).rank = Module.finrank K (LinearMap.range (A.map f).mulVecLin) := rfl
  have hnot : (Finset.univ.filter fun i : ι ↦ ¬ f (s i) = 0).card =
      (@Finset.filter ι (fun i : ι ↦ f (s i) ≠ 0) ‹_› Finset.univ).card := by
    congr 1
  omega

/-- For an `n × n` unimodular diagonalization `L * A * Q = diagonal s` and `f : R →+* K` into a
field `K`, the number of indices `i : Fin n` with `f (s i) = 0` equals `n - (A.map f).rank`. -/
theorem card_filter_eq_zero_eq_sub_rank_of_mul_mul_eq_diagonal {R K : Type*} [CommRing R]
    [Field K] {n : ℕ} (f : R →+* K) {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R}
    [DecidablePred fun i : Fin n ↦ f (s i) = 0]
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    (Finset.univ.filter fun i : Fin n ↦ f (s i) = 0).card = n - (A.map f).rank := by
  have hker := finrank_ker_map_eq_card_filter_of_mul_mul_eq_diagonal f hL hQ h
  have hrn := LinearMap.finrank_range_add_finrank_ker (A.map f).mulVecLin
  rw [Module.finrank_fin_fun K] at hrn
  have hrk : (A.map f).rank = Module.finrank K (LinearMap.range (A.map f).mulVecLin) := rfl
  omega

/-- Over a principal ideal ring `R`, at any irreducible element `φ : R` (so `R ⧸ Ideal.span {φ}`
is a field), the kernel dimension of the mod-`φ` reduction of `A` equals the number of diagonal
factors `s i` divisible by `φ`. -/
theorem finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal {R ι : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι]
    {A L Q : Matrix ι ι R} {s : ι → R} {φ : R} [DecidablePred fun i : ι ↦ φ ∣ s i]
    (hφ : Irreducible φ) (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    Module.finrank (R ⧸ Ideal.span {φ})
      (LinearMap.ker (A.map (Ideal.Quotient.mk (Ideal.span {φ}))).mulVecLin) =
      (Finset.univ.filter fun i : ι ↦ φ ∣ s i).card := by
  classical
  have hmax : (Ideal.span {φ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hφ
  let _ : Field (R ⧸ Ideal.span {φ}) := Ideal.Quotient.field (Ideal.span {φ})
  rw [finrank_ker_map_eq_card_filter_of_mul_mul_eq_diagonal
    (Ideal.Quotient.mk (Ideal.span {φ})) hL hQ h]
  congr 1
  ext i
  simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Over a principal ideal ring `R`, at any irreducible element `φ : R`, the rank of the mod-`φ`
reduction of `A` over `R ⧸ Ideal.span {φ}` equals the number of diagonal factors `s i` not
divisible by `φ`. -/
theorem rank_map_quotient_eq_card_not_dvd_of_mul_mul_eq_diagonal {R ι : Type*} [CommRing R]
    [IsPrincipalIdealRing R] [Fintype ι] [DecidableEq ι]
    {A L Q : Matrix ι ι R} {s : ι → R} {φ : R} [DecidablePred fun i : ι ↦ ¬ φ ∣ s i]
    (hφ : Irreducible φ) (hL : IsUnit L.det) (hQ : IsUnit Q.det) (h : L * A * Q = diagonal s) :
    (A.map (Ideal.Quotient.mk (Ideal.span {φ}))).rank =
      (Finset.univ.filter fun i : ι ↦ ¬ φ ∣ s i).card := by
  classical
  have hmax : (Ideal.span {φ}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hφ
  let _ : Field (R ⧸ Ideal.span {φ}) := Ideal.Quotient.field (Ideal.span {φ})
  rw [rank_map_eq_card_filter_of_mul_mul_eq_diagonal
    (Ideal.Quotient.mk (Ideal.span {φ})) hL hQ h]
  congr 1
  ext i
  simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

end ReductionRank

/-! ### Inverse denominator-clearer ideal and fraction-field characterization -/

section InverseDenominatorIdeal

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- For a square matrix `A : Matrix ι ι R` and a commutative `R`-algebra `K`, `A.invDenomIdeal K`
is the ideal of scalars `g : R` that clear all denominators of the nonsingular inverse
`(A.map (algebraMap R K))⁻¹`, i.e. such that every entry of
`algebraMap R K g • (A.map (algebraMap R K))⁻¹` belongs to `Set.range (algebraMap R K)`. -/
def invDenomIdeal (A : Matrix ι ι R) (K : Type*) [CommRing K] [Algebra R K] : Ideal R where
  carrier := {g : R | ∀ i j : ι,
    algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {a b} ha hb i j := by
    obtain ⟨ra, hra⟩ := ha i j
    obtain ⟨rb, hrb⟩ := hb i j
    exact ⟨ra + rb, by simp [add_mul, hra, hrb]⟩
  smul_mem' r {a} ha i j := by
    obtain ⟨ra, hra⟩ := ha i j
    exact ⟨r * ra, by
      simp only [smul_eq_mul, map_mul, mul_assoc]
      rw [hra]⟩

/-- Membership characterization for `PaperLib.Matrix.invDenomIdeal`. -/
@[grind =]
theorem mem_invDenomIdeal_iff (A : Matrix ι ι R) (K : Type*) [CommRing K] [Algebra R K] {g : R} :
    g ∈ invDenomIdeal A K ↔ ∀ i j : ι,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K) := by
  rfl

/-- Introduction rule for membership in `PaperLib.Matrix.invDenomIdeal`. -/
theorem mem_invDenomIdeal_of_forall {A : Matrix ι ι R} {K : Type*} [CommRing K] [Algebra R K]
    {g : R}
    (hg : ∀ i j : ι,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)) :
    g ∈ invDenomIdeal A K :=
  hg

/-- Entrywise denominator-clearing projection from membership in
`PaperLib.Matrix.invDenomIdeal`. -/
theorem mul_inv_map_mem_range_of_mem_invDenomIdeal {A : Matrix ι ι R} {K : Type*} [CommRing K]
    [Algebra R K] {g : R} (hg : g ∈ invDenomIdeal A K) (i j : ι) :
    algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K) :=
  hg i j

/-- Underlying set of `PaperLib.Matrix.invDenomIdeal`. -/
@[simp]
theorem coe_invDenomIdeal (A : Matrix ι ι R) (K : Type*) [CommRing K] [Algebra R K] :
    (invDenomIdeal A K : Set R) =
      {g : R | ∀ i j : ι,
        algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)} := by
  ext g
  rfl

/-- Unconditionally over any commutative ring `R` and any commutative `R`-algebra `K`, the
determinant `A.det` belongs to `PaperLib.Matrix.invDenomIdeal A K`. -/
theorem det_mem_invDenomIdeal (A : Matrix ι ι R) (K : Type*) [CommRing K] [Algebra R K] :
    A.det ∈ invDenomIdeal A K := by
  refine mem_invDenomIdeal_of_forall fun i j ↦ ?_
  let f : R →+* K := algebraMap R K
  by_cases hunit : IsUnit (A.map f).det
  · have hdet : f A.det = (A.map f).det := by
      simpa [RingHom.mapMatrix_apply] using f.map_det A
    have hinv : f A.det • (A.map f)⁻¹ = A.adjugate.map f := by
      rw [Matrix.nonsing_inv_apply _ hunit, smul_smul, hdet, IsUnit.mul_val_inv, one_smul]
      simpa [RingHom.mapMatrix_apply] using (f.map_adjugate A).symm
    exact ⟨A.adjugate i j, by
      have hentry := congrFun (congrFun hinv i) j
      simpa [f, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] using hentry.symm⟩
  · have hinv : (A.map f)⁻¹ = 0 := by
      rw [Matrix.inv_def, Ring.inverse_non_unit _ hunit, zero_smul]
    exact ⟨0, by simp [f, hinv]⟩

/-- Over a commutative ring `R` and any field `R`-algebra `K` with injective `algebraMap R K`, for
every square matrix `A` with `A.det ≠ 0`, the inverse denominator-clearer ideal
`PaperLib.Matrix.invDenomIdeal A K` equals the cokernel annihilator
`Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin)`. -/
theorem invDenomIdeal_eq_annihilator_coker_of_injective {K : Type*} [Field K] [Algebra R K]
    (hf : Function.Injective (algebraMap R K)) {A : Matrix ι ι R} (hA : A.det ≠ 0) :
    invDenomIdeal A K = Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) := by
  let f : R →+* K := algebraMap R K
  have hAdetK : IsUnit (A.map f).det := by
    apply Ne.isUnit
    change (f.mapMatrix A).det ≠ 0
    rw [← f.map_det]
    exact fun h0 ↦ hA (hf (h0.trans f.map_zero.symm))
  have hsmul_one : ∀ g : R, (g • (1 : Matrix ι ι R)).map f = f g • (1 : Matrix ι ι K) := by
    intro g
    ext a b
    by_cases hab : a = b <;> simp [hab]
  ext g
  rw [mem_invDenomIdeal_iff, Module.mem_annihilator]
  constructor
  -- Step 1: Forward inclusion (`invDenomIdeal A K ≤ annihilator`).
  · intro hg q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    choose B hB using fun i j ↦ hg i j
    have hBmap : (Matrix.of B).map f = f g • (A.map f)⁻¹ := by
      ext i j
      exact hB i j
    have hAB_map : (A * Matrix.of B).map f = (g • (1 : Matrix ι ι R)).map f := by
      rw [Matrix.map_mul, hBmap, Matrix.mul_smul, mul_nonsing_inv (A.map f) hAdetK, hsmul_one]
    have hAB : A * Matrix.of B = g • (1 : Matrix ι ι R) := by
      ext i j
      exact hf (congrFun (congrFun hAB_map i) j)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨Matrix.of B *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hAB, smul_mulVec, one_mulVec]
  -- Step 2: Reverse inclusion (`annihilator ≤ invDenomIdeal A K`).
  · intro hg i j
    have hcol : ∀ b : ι, ∃ c : ι → R, A *ᵥ c = g • Pi.single b (1 : R) := by
      intro b
      have hb := hg (Submodule.Quotient.mk (Pi.single b (1 : R)))
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hb
      exact hb
    choose c hc using hcol
    let B : Matrix ι ι R := Matrix.of fun a b ↦ c b a
    have hAB : A * B = g • (1 : Matrix ι ι R) := by
      ext a b
      simpa [B, Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using congrFun (hc b) a
    have hB_inv : B.map f = f g • (A.map f)⁻¹ := by
      have hmap := congrArg (fun M : Matrix ι ι R ↦ (A.map f)⁻¹ * M.map f) hAB
      rw [Matrix.map_mul, ← Matrix.mul_assoc, nonsing_inv_mul (A.map f) hAdetK, Matrix.one_mul,
        hsmul_one, Matrix.mul_smul, Matrix.mul_one] at hmap
      exact hmap
    exact ⟨B i j, congrFun (congrFun hB_inv i) j⟩

/-- Over a commutative ring `R` with fraction field `K`, for every square matrix `A` with
`A.det ≠ 0`, the inverse denominator-clearer ideal `PaperLib.Matrix.invDenomIdeal A K` coincides
with the cokernel annihilator `Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin)`. -/
theorem invDenomIdeal_eq_annihilator_coker {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {A : Matrix ι ι R} (hA : A.det ≠ 0) :
    invDenomIdeal A K = Module.annihilator R ((ι → R) ⧸ LinearMap.range A.mulVecLin) :=
  invDenomIdeal_eq_annihilator_coker_of_injective (IsFractionRing.injective R K) hA

section InjectiveFieldFin

variable {K : Type*} [Field K] [Algebra R K] {n : ℕ}
  {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R}

/-- Over a commutative ring `R` and any field `R`-algebra `K` with injective `algebraMap R K`,
given a unimodular diagonalization `L * A * Q = diagonal s` of a nonsingular matrix `A`
(`A.det ≠ 0`), a scalar `g : R` clears all denominators of `(A.map (algebraMap R K))⁻¹` if and
only if every diagonal factor `s i` divides `g`. -/
theorem forall_mul_inv_map_mem_range_iff_forall_dvd_of_injective
    (hf : Function.Injective (algebraMap R K)) (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (h : L * A * Q = diagonal s) (g : R) :
    (∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)) ↔
      ∀ i : Fin n, s i ∣ g := by
  rw [← mem_invDenomIdeal_iff A K, invDenomIdeal_eq_annihilator_coker_of_injective hf hA,
    annihilator_coker_eq_iInf_of_mul_mul_eq_diagonal hL hQ h, Ideal.mem_iInf]
  simp [Ideal.mem_span_singleton]

/-- Over a commutative ring `R` and any field `R`-algebra `K` with injective `algebraMap R K`,
under a divisibility chain `s`, `A.det ≠ 0`, and `0 < n`, `g : R` clears all denominators of
`(A.map (algebraMap R K))⁻¹` if and only if the top invariant factor `s ⟨n - 1, _⟩` divides `g`. -/
theorem forall_mul_inv_map_mem_range_iff_last_dvd_of_injective
    (hf : Function.Injective (algebraMap R K)) (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) (g : R) :
    (∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)) ↔
      s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∣ g := by
  rw [← mem_invDenomIdeal_iff A K, invDenomIdeal_eq_annihilator_coker_of_injective hf hA,
    annihilator_coker_eq_span_last_of_mul_mul_eq_diagonal hL hQ hs h hn, Ideal.mem_span_singleton]

/-- Over a commutative ring `R` and any field `R`-algebra `K` with injective `algebraMap R K`,
under a divisibility chain `s`, `A.det ≠ 0`, and `0 < n`, the inverse denominator-clearer ideal
`PaperLib.Matrix.invDenomIdeal A K` is generated by `s ⟨n - 1, _⟩`. -/
theorem invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal_of_injective
    (hf : Function.Injective (algebraMap R K)) (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) :
    invDenomIdeal A K = Ideal.span {s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} := by
  rw [invDenomIdeal_eq_annihilator_coker_of_injective hf hA,
    annihilator_coker_eq_span_last_of_mul_mul_eq_diagonal hL hQ hs h hn]

/-- Over a commutative ring `R` and any field `R`-algebra `K` with injective `algebraMap R K`,
set-level equality identifying `{g : R | ∀ i j, algebraMap R K g * (A.map _)⁻¹ i j ∈ range}`
with `(Ideal.span {s ⟨n - 1, _⟩} : Set R)` when `s` is a divisibility chain, `A.det ≠ 0`, and
`0 < n`. -/
theorem setOf_forall_mul_inv_map_mem_range_eq_span_last_of_injective
    (hf : Function.Injective (algebraMap R K)) (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) :
    {g : R | ∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)} =
      (Ideal.span {s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} : Set R) := by
  rw [← coe_invDenomIdeal A K,
    invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal_of_injective hf hL hQ hA hs h hn]

end InjectiveFieldFin

section FractionFin

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}
  {A L Q : Matrix (Fin n) (Fin n) R} {s : Fin n → R}

/-- Over a commutative ring `R` with fraction field `K`, given a unimodular diagonalization
`L * A * Q = diagonal s` of a nonsingular matrix `A` (`A.det ≠ 0`), a scalar `g : R` clears all
denominators of `(A.map (algebraMap R K))⁻¹` if and only if every diagonal factor `s i` divides
`g`. -/
theorem forall_mul_inv_map_mem_range_iff_forall_dvd (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (h : L * A * Q = diagonal s) (g : R) :
    (∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)) ↔
      ∀ i : Fin n, s i ∣ g :=
  forall_mul_inv_map_mem_range_iff_forall_dvd_of_injective
    (IsFractionRing.injective R K) hL hQ hA h g

/-- Under a divisibility chain `s` and `0 < n`, `g : R` clears all denominators of
`(A.map (algebraMap R K))⁻¹` over the fraction field `K` if and only if the top invariant factor
`s ⟨n - 1, _⟩` divides `g`. -/
theorem forall_mul_inv_map_mem_range_iff_last_dvd (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) (g : R) :
    (∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)) ↔
      s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∣ g :=
  forall_mul_inv_map_mem_range_iff_last_dvd_of_injective
    (IsFractionRing.injective R K) hL hQ hA hs h hn g

/-- Under a divisibility chain `s`, `A.det ≠ 0`, and `0 < n`, the inverse denominator-clearer
ideal `PaperLib.Matrix.invDenomIdeal A K` over the fraction field `K` is generated by
`s ⟨n - 1, _⟩`. -/
theorem invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) :
    invDenomIdeal A K = Ideal.span {s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} :=
  invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal_of_injective
    (IsFractionRing.injective R K) hL hQ hA hs h hn

/-- Set-level equality identifying `{g : R | ∀ i j, algebraMap R K g * (A.map _)⁻¹ i j ∈ range}`
with `(Ideal.span {s ⟨n - 1, _⟩} : Set R)` when `s` is a divisibility chain, `A.det ≠ 0`, and
`0 < n`. -/
theorem setOf_forall_mul_inv_map_mem_range_eq_span_last (hL : IsUnit L.det) (hQ : IsUnit Q.det)
    (hA : A.det ≠ 0) (hs : ∀ ⦃i j : Fin n⦄, i ≤ j → s i ∣ s j) (h : L * A * Q = diagonal s)
    (hn : 0 < n) :
    {g : R | ∀ i j : Fin n,
      algebraMap R K g * (A.map (algebraMap R K))⁻¹ i j ∈ Set.range (algebraMap R K)} =
      (Ideal.span {s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} : Set R) :=
  setOf_forall_mul_inv_map_mem_range_eq_span_last_of_injective
    (IsFractionRing.injective R K) hL hQ hA hs h hn

end FractionFin

end InverseDenominatorIdeal

/-! ### Concrete integer examples and hypothesis sharpness -/

section Examples

private lemma irreducible_int_of_natPrime {p : ℕ} (hp : Nat.Prime p) : Irreducible (p : ℤ) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h2 := hp.two_le
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  · by_contra! h
    have ha : a.natAbs ≠ 1 := fun ha1 ↦ h.1 (Int.isUnit_iff_natAbs_eq.mpr ha1)
    have hb : b.natAbs ≠ 1 := fun hb1 ↦ h.2 (Int.isUnit_iff_natAbs_eq.mpr hb1)
    exact Int.not_prime_of_int_mul ha hb hab.symm hp

-- Concrete `2 × 2` integer matrix `A = Matrix.of ![![0, 2], ![6, 3]]` whose diagonal entries
-- generate `(3) ≠ ⊤` while its Smith normal form is `diagonal ![1, 12]`, verifying the minor
-- ideal, Fitting ideals, mod-`2` / mod-`3` / mod-`5` reduction nullities, and `ℚ`-inverse
-- denominator clearing (`12 ∈ invDenomIdeal A ℚ` and `6 ∉ invDenomIdeal A ℚ`).
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 2], ![6, 3]]
    let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![-1, 1], ![3, -2]]
    let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 6]]
    let s : Fin 2 → ℤ := ![1, 12]
    IsUnit L.det ∧ IsUnit Q.det ∧ (∀ ⦃i j : Fin 2⦄, i ≤ j → s i ∣ s j) ∧
      L * A * Q = diagonal s ∧
      Ideal.span ({A 0 0, A 1 1} : Set ℤ) ≠ ⊤ ∧
      (LinearMap.range A.mulVecLin).minorsIdeal 1 = ⊤ ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) 0 = Ideal.span {12} ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) 1 = ⊤ ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) 2 = ⊤ ∧
      Module.finrank (ℤ ⧸ Ideal.span {(2 : ℤ)})
        (LinearMap.ker (A.map (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}))).mulVecLin) = 1 ∧
      Module.finrank (ℤ ⧸ Ideal.span {(3 : ℤ)})
        (LinearMap.ker (A.map (Ideal.Quotient.mk (Ideal.span {(3 : ℤ)}))).mulVecLin) = 1 ∧
      Module.finrank (ℤ ⧸ Ideal.span {(5 : ℤ)})
        (LinearMap.ker (A.map (Ideal.Quotient.mk (Ideal.span {(5 : ℤ)}))).mulVecLin) = 0 ∧
      invDenomIdeal A ℚ = Ideal.span {12} ∧
      (12 : ℤ) ∈ invDenomIdeal A ℚ ∧
      (6 : ℤ) ∉ invDenomIdeal A ℚ := by
  dsimp only
  have hL : IsUnit (Matrix.of ![![(-1 : ℤ), 1], ![3, -2]]).det := by
    rw [det_fin_two_of]
    norm_num
  have hQ : IsUnit (Matrix.of ![![(0 : ℤ), -1], ![1, 6]]).det := by
    rw [det_fin_two_of]
    norm_num
  have hs : ∀ ⦃i j : Fin 2⦄, i ≤ j → (![(1 : ℤ), 12] : Fin 2 → ℤ) i ∣ ![(1 : ℤ), 12] j := by
    decide
  have hsnf : Matrix.of ![![(-1 : ℤ), 1], ![3, -2]] * Matrix.of ![![(0 : ℤ), 2], ![6, 3]] *
      Matrix.of ![![(0 : ℤ), -1], ![1, 6]] = diagonal ![(1 : ℤ), 12] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA_det : (Matrix.of ![![(0 : ℤ), 2], ![6, 3]]).det ≠ 0 := by
    rw [det_fin_two_of]
    norm_num
  have hirr2 : Irreducible (2 : ℤ) := irreducible_int_of_natPrime (by decide)
  have hirr3 : Irreducible (3 : ℤ) := irreducible_int_of_natPrime (by decide)
  have hirr5 : Irreducible (5 : ℤ) := irreducible_int_of_natPrime (by decide)
  have hden : invDenomIdeal (Matrix.of ![![(0 : ℤ), 2], ![6, 3]]) ℚ = Ideal.span {12} := by
    rw [invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal hL hQ hA_det hs hsnf (by omega)]
    rfl
  refine ⟨hL, hQ, hs, hsnf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hden, ?_, ?_⟩
  · intro htop
    have h1 : (3 : ℤ) ∣ 1 :=
      Ideal.mem_span_singleton.mp (by simpa using (Ideal.eq_top_iff_one _).mp htop)
    norm_num at h1
  · rw [minorsIdeal_range_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf (by omega)]
    simp
  · rw [fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf 0]
    simp [Fin.prod_univ_two]
  · rw [fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf 1]
    simp
  · rw [fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf 2]
    simp
  · rw [finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal hirr2 hL hQ hsnf]
    decide
  · rw [finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal hirr3 hL hQ hsnf]
    decide
  · rw [finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal hirr5 hL hQ hsnf]
    decide
  · rw [hden]
    exact Ideal.mem_span_singleton_self 12
  · rw [hden, Ideal.mem_span_singleton]
    norm_num

-- Concrete `2 × 2` integer matrix `B = Matrix.of ![![2, 4], ![6, 4]]` with Smith normal form
-- `diagonal ![2, 8]`, witnessing strict containment `Fitt₀ = (16) ≠ (8) = Ann = invDenomIdeal B ℚ`
-- and mod-`2` reduction nullity `2`.
example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 4], ![6, 4]]
    let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![-3, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 2], ![0, -1]]
    let s : Fin 2 → ℤ := ![2, 8]
    IsUnit L.det ∧ IsUnit Q.det ∧ (∀ ⦃i j : Fin 2⦄, i ≤ j → s i ∣ s j) ∧
      L * B * Q = diagonal s ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) 0 = Ideal.span {16} ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) 1 = Ideal.span {2} ∧
      Module.annihilator ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) = Ideal.span {8} ∧
      TauCeti.fittingIdeal ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) 0 ≠
        Module.annihilator ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) ∧
      invDenomIdeal B ℚ = Ideal.span {8} ∧
      Module.finrank (ℤ ⧸ Ideal.span {(2 : ℤ)})
        (LinearMap.ker (B.map (Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}))).mulVecLin) = 2 := by
  dsimp only
  have hL : IsUnit (Matrix.of ![![(1 : ℤ), 0], ![-3, 1]]).det := by
    rw [det_fin_two_of]
    norm_num
  have hQ : IsUnit (Matrix.of ![![(1 : ℤ), 2], ![0, -1]]).det := by
    rw [det_fin_two_of]
    norm_num
  have hs : ∀ ⦃i j : Fin 2⦄, i ≤ j → (![(2 : ℤ), 8] : Fin 2 → ℤ) i ∣ ![(2 : ℤ), 8] j := by
    decide
  have hsnf : Matrix.of ![![(1 : ℤ), 0], ![-3, 1]] * Matrix.of ![![(2 : ℤ), 4], ![6, 4]] *
      Matrix.of ![![(1 : ℤ), 2], ![0, -1]] = diagonal ![(2 : ℤ), 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hB_det : (Matrix.of ![![(2 : ℤ), 4], ![6, 4]]).det ≠ 0 := by
    rw [det_fin_two_of]
    norm_num
  have hfitt0 : TauCeti.fittingIdeal ℤ
      ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.of ![![(2 : ℤ), 4], ![6, 4]]).mulVecLin) 0 =
      Ideal.span {16} := by
    rw [fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf 0]
    simp [Fin.prod_univ_two]
  have hann : Module.annihilator ℤ
      ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.of ![![(2 : ℤ), 4], ![6, 4]]).mulVecLin) =
      Ideal.span {8} := by
    rw [annihilator_coker_eq_span_last_of_mul_mul_eq_diagonal hL hQ hs hsnf (by omega)]
    rfl
  have hirr2 : Irreducible (2 : ℤ) := irreducible_int_of_natPrime (by decide)
  refine ⟨hL, hQ, hs, hsnf, hfitt0, ?_, hann, ?_, ?_, ?_⟩
  · rw [fittingIdeal_coker_eq_span_prod_of_mul_mul_eq_diagonal hL hQ hs hsnf 1]
    simp
  · rw [hfitt0, hann]
    intro heq
    have hmem : (8 : ℤ) ∈ Ideal.span {(16 : ℤ)} := heq ▸ Ideal.mem_span_singleton_self 8
    rw [Ideal.mem_span_singleton] at hmem
    norm_num at hmem
  · rw [invDenomIdeal_eq_span_last_of_mul_mul_eq_diagonal hL hQ hB_det hs hsnf (by omega)]
    rfl
  · rw [finrank_ker_map_quotient_eq_card_dvd_of_mul_mul_eq_diagonal hirr2 hL hQ hsnf]
    decide

-- Sharpness of the nonsingularity hypothesis `A.det ≠ 0` in
-- `PaperLib.Matrix.forall_mul_inv_map_mem_range_iff_forall_dvd`: for
-- `Z = (0 : Matrix (Fin 1) (Fin 1) ℤ)`, Mathlib's totalized nonsingular inverse gives
-- `(Z.map (algebraMap ℤ ℚ))⁻¹ = 0`, so `1 ∈ invDenomIdeal Z ℚ` whereas `¬ (0 : ℤ) ∣ 1`.
example :
    let Z : Matrix (Fin 1) (Fin 1) ℤ := 0
    Z.det = 0 ∧ 1 * Z * 1 = diagonal ![0] ∧
      (1 : ℤ) ∈ invDenomIdeal Z ℚ ∧ ¬ (0 : ℤ) ∣ 1 := by
  dsimp only
  refine ⟨by simp, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · rw [mem_invDenomIdeal_iff]
    intro i j
    fin_cases i
    fin_cases j
    exact ⟨0, by simp⟩

end Examples

end PaperLib.Matrix
