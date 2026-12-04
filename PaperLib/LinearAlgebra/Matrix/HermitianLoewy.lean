module

public import PaperLib.LinearAlgebra.Matrix.HermitianLoewyBase

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Hermitian Loewy Rigidity Theorem

This module proves the complex Hermitian Loewy theorem (Loewy 1986) under standard Lean axioms for
arbitrary
finite index types `ι`: if two complex Hermitian matrices `H₁, H₂ : Matrix ι ι ℂ` have identical
principal minors of all orders and `H₁` is `3`-connected (every bipartition `S ⊆ Finset.univ` with
`2 ≤ S.card ≤ Fintype.card ι - 2` has off-diagonal block rank at least `2`), then `H₂` is
diagonally unitarily conjugate either to `H₁` or to `H₁.map (starRingEnd ℂ)`.

The inductive step (`n ≥ 5`) follows Loewy's rank-one perturbation method: after normalizing
row `0` of `H₁` and `H₂` to the same real nonnegative vector `p`, the perturbed `(n - 1) × (n - 1)`
Hermitian matrices `Sₘ(t) = Hₘ[V', V'] - t · p pᵀ` have identical principal minors for every
`t : ℝ`, remain `3`-connected for all but finitely many `t : ℝ`, and therefore satisfy the
`(n - 1)` induction hypothesis on an infinite subset of `ℝ`. Matching entrywise and polynomial
identities across this infinite set forces every phase ratio `d_i(t) / d_j(t)` to be constant
on the support graph, yielding a single `t`-independent phase diagonal `d` witnessing
`H₂ = diagonal d * H₁ * (diagonal d)ᴴ` (or with `H₁.map (starRingEnd ℂ)`).

## Main declarations

* `Matrix.IsHermitian.exists_unitary_diagonal_conj_or_map_star_of_principalMinor_eq`
* `Matrix.hermitian_loewy_fin_three_conj_necessary_witness`
* `Matrix.hermitian_loewy_fin_four_reducible_sharpness_witness`
-/

@[expose] public section

open scoped Matrix ComplexConjugate Polynomial

namespace Matrix

section LoewyInduction

private lemma norm_eq_one_mul_star' {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

private lemma norm_eq_one_star_mul' {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, norm_eq_one_mul_star' hu]

private lemma diagonal_conj_apply' {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (A : Matrix ι ι ℂ) (i j : ι) :
    (diagonal d * A * (diagonal d)ᴴ) i j = d i * A i j * star (d j) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

private lemma isHermitian_diagonal_conj' {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (d : ι → ℂ) :
    (diagonal d * H * (diagonal d)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

private lemma isHermitian_map_conj' {ι : Type*} {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (H.map (starRingEnd ℂ)).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hH.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def] at hij ⊢
  exact congrArg (starRingEnd ℂ) hij

/-- Principal minors of `H[Fin.succ, Fin.succ] - t • p pᵀ` agree for all `t : ℝ` whenever
`H₁, H₂` are Hermitian with identical principal minors and matching real row `0`. -/
private lemma principalMinor_rankOne_perturb_eq {m : ℕ}
    {H₁ H₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hPM : ∀ S : Finset (Fin (m + 1)), H₁.principalMinor S = H₂.principalMinor S)
    (p : Fin m → ℝ)
    (hrow₁ : ∀ j : Fin m, H₁ 0 j.succ = (p j : ℂ))
    (hrow₂ : ∀ j : Fin m, H₂ 0 j.succ = (p j : ℂ))
    (t : ℝ) (K : Finset (Fin m)) :
    (H₁.submatrix Fin.succ Fin.succ +
        (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))).principalMinor K =
      (H₂.submatrix Fin.succ Fin.succ +
        (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))).principalMinor K := by
  let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  have hsub_pm : (H₁.submatrix Fin.succ Fin.succ).principalMinor K =
      (H₂.submatrix Fin.succ Fin.succ).principalMinor K := by
    change (H₁.submatrix succEmb succEmb).principalMinor K =
      (H₂.submatrix succEmb succEmb).principalMinor K
    rw [Matrix.principalMinor_submatrix H₁ succEmb K,
      Matrix.principalMinor_submatrix H₂ succEmb K, hPM]
  have hdiag0 : H₁ 0 0 = H₂ 0 0 := by simpa [Matrix.principalMinor_singleton] using hPM {0}
  have hcol₁ : ∀ j : Fin m, H₁ j.succ 0 = (p j : ℂ) := fun j ↦ by
    have h := congr_fun (congr_fun hH₁.eq j.succ) 0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    rw [← h, hrow₁ j, Complex.conj_ofReal]
  have hcol₂ : ∀ j : Fin m, H₂ j.succ 0 = (p j : ℂ) := fun j ↦ by
    have h := congr_fun (congr_fun hH₂.eq j.succ) 0
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
    rw [← h, hrow₂ j, Complex.conj_ofReal]
  let S₀ : Finset (Fin (m + 1)) := insert 0 (K.map succEmb)
  let e : Unit ⊕ K ≃ S₀ :=
    { toFun := fun x ↦ match x with
        | Sum.inl () => ⟨0, Finset.mem_insert_self 0 _⟩
        | Sum.inr j => ⟨j.1.succ, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩
      invFun := fun y ↦
        if hy : y.1 = 0 then Sum.inl ()
        else Sum.inr ⟨y.1.pred hy, by
          rcases Finset.mem_insert.mp y.2 with h0 | hmap
          · exact absurd h0 hy
          · rcases Finset.mem_map.mp hmap with ⟨j, hj, hjy⟩
            have : y.1.pred hy = j := by
              apply Fin.succ_injective m
              rw [Fin.succ_pred]
              exact hjy.symm
            rwa [this]⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨j, hj⟩
        · simp
        · simp [Fin.succ_ne_zero]
      right_inv := fun y ↦ by
        by_cases hy : y.1 = 0
        · ext; simp [hy]
        · ext; simp [hy] }
  have hborder_eq : ∀ H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (∀ j : Fin m, H 0 j.succ = (p j : ℂ)) →
      (∀ j : Fin m, H j.succ 0 = (p j : ℂ)) →
      H.principalMinor S₀ =
        H 0 0 * (H.submatrix Fin.succ Fin.succ).principalMinor K +
          (fromBlocks (0 : Matrix Unit Unit ℂ)
            (Matrix.of fun (_ : Unit) (j : K) ↦ (p j.1 : ℂ))
            (Matrix.of fun (i : K) (_ : Unit) ↦ (p i.1 : ℂ))
            ((H.submatrix Fin.succ Fin.succ).submatrix Subtype.val Subtype.val)).det := by
    intro H hr hc
    rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
    have hmat : (H.submatrix (Subtype.val : S₀ → Fin (m + 1)) Subtype.val).submatrix e e =
        fromBlocks (diagonal fun _ : Unit ↦ H 0 0)
          (Matrix.of fun (_ : Unit) (j : K) ↦ (p j.1 : ℂ))
          (Matrix.of fun (i : K) (_ : Unit) ↦ (p i.1 : ℂ))
          ((H.submatrix Fin.succ Fin.succ).submatrix Subtype.val Subtype.val) := by
      ext x y
      rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j
      · simp [e]
      · simp [e, hr j.1]
      · simp [e, hc i.1]
      · simp [e]
    rw [hmat, det_fromBlocks_unit_left, ← Matrix.principalMinor_def]
  have hb1 := hborder_eq H₁ hrow₁ hcol₁
  have hb2 := hborder_eq H₂ hrow₂ hcol₂
  have hzero_border_eq :
      (fromBlocks (0 : Matrix Unit Unit ℂ)
        (Matrix.of fun (_ : Unit) (j : K) ↦ (p j.1 : ℂ))
        (Matrix.of fun (i : K) (_ : Unit) ↦ (p i.1 : ℂ))
        ((H₁.submatrix Fin.succ Fin.succ).submatrix Subtype.val Subtype.val)).det =
      (fromBlocks (0 : Matrix Unit Unit ℂ)
        (Matrix.of fun (_ : Unit) (j : K) ↦ (p j.1 : ℂ))
        (Matrix.of fun (i : K) (_ : Unit) ↦ (p i.1 : ℂ))
        ((H₂.submatrix Fin.succ Fin.succ).submatrix Subtype.val Subtype.val)).det := by
    have hpmS := hPM S₀
    rw [hb1, hb2, hdiag0, hsub_pm] at hpmS
    exact add_left_cancel hpmS
  have hsub_add : ∀ H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      (H.submatrix Fin.succ Fin.succ +
          (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))).submatrix
        (Subtype.val : K → Fin m) Subtype.val =
      (H.submatrix Fin.succ Fin.succ).submatrix (Subtype.val : K → Fin m) Subtype.val +
        (-(t : ℂ)) • vecMulVec (fun i : K ↦ (p i.1 : ℂ)) (fun i : K ↦ (p i.1 : ℂ)) := by
    intro H; ext i j; simp [Matrix.vecMulVec_apply]
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def, hsub_add H₁, hsub_add H₂,
    det_add_smul_vecMulVec_fromBlocks, det_add_smul_vecMulVec_fromBlocks,
    ← Matrix.principalMinor_def,
    ← Matrix.principalMinor_def, hsub_pm, hzero_border_eq]

/-- For a fixed bipartition `L ⊆ Fin m` (`2 ≤ L.card ≤ m - 2`), at most one real `t` drops the
rank of the off-diagonal block `(H[Fin.succ, Fin.succ] - t • p pᵀ)[L, Lᶜ]` below `2`. -/
private lemma finite_bad_t_for_cut {m : ℕ} {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (p : Fin m → ℝ)
    (hrow : ∀ j : Fin m, H 0 j.succ = (p j : ℂ))
    (hcol : ∀ j : Fin m, H j.succ 0 = (p j : ℂ))
    (hConn : ∀ S : Finset (Fin (m + 1)),
      2 ≤ S.card → S.card ≤ m + 1 - 2 → 2 ≤ (offDiagBlock H S).rank)
    (L : Finset (Fin m)) (hL1 : 2 ≤ L.card) (hL2 : L.card ≤ m - 2) :
    {t : ℝ | (offDiagBlock
        (H.submatrix Fin.succ Fin.succ +
          (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))) L).rank < 2}.Finite := by
  let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  let A : Matrix L (Lᶜ : Finset (Fin m)) ℂ := (H.submatrix Fin.succ Fin.succ).offDiagBlock L
  let pL : L → ℂ := fun i ↦ (p i.1 : ℂ)
  let pR : (Lᶜ : Finset (Fin m)) → ℂ := fun j ↦ (p j.1 : ℂ)
  have hAt : ∀ t : ℝ,
      offDiagBlock
        (H.submatrix Fin.succ Fin.succ +
          (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))) L =
      A + (-(t : ℂ)) • vecMulVec pL pR := fun t ↦ by
    ext i j; simp [offDiagBlock_apply, A, pL, pR, Matrix.vecMulVec_apply]
  suffices hEx : ∃ (r : Fin 2 ↪ L) (c : Fin 2 ↪ (Lᶜ : Finset (Fin m))),
      ((A.submatrix r c).det ≠ 0) ∨
        (pL (r 0) * pR (c 1) * A (r 1) (c 0) + pL (r 1) * pR (c 0) * A (r 0) (c 1) -
          pL (r 0) * pR (c 0) * A (r 1) (c 1) - pL (r 1) * pR (c 1) * A (r 0) (c 0) ≠ 0) by
    obtain ⟨r, c, hnz⟩ := hEx
    let α : ℂ := (A.submatrix r c).det
    let β : ℂ := pL (r 0) * pR (c 1) * A (r 1) (c 0) + pL (r 1) * pR (c 0) * A (r 0) (c 1) -
      pL (r 0) * pR (c 0) * A (r 1) (c 1) - pL (r 1) * pR (c 1) * A (r 0) (c 0)
    have hdet_lin : ∀ t : ℝ,
        ((A + (-(t : ℂ)) • vecMulVec pL pR).submatrix r c).det = α + (t : ℂ) * β := fun t ↦ by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, α, β, Matrix.det_fin_two]
      ring
    have hsub : {t : ℝ | (offDiagBlock (H.submatrix Fin.succ Fin.succ +
          (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))) L).rank < 2} ⊆
        {t : ℝ | α + (t : ℂ) * β = 0} := by
      intro t ht
      rw [Set.mem_ofPred_eq, hAt t] at ht
      have hle : (A + (-(t : ℂ)) • vecMulVec pL pR).rank ≤ 1 := Nat.lt_succ_iff.mp ht
      rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hle
      have h0 := hle r c
      rwa [hdet_lin t] at h0
    refine Set.Finite.subset ?_ hsub
    by_cases hβ : β = 0
    · have hα : α ≠ 0 := hnz.resolve_right (not_not.mpr hβ)
      have hemp : {t : ℝ | α + (t : ℂ) * β = 0} = ∅ := by
        ext t; simp [hβ, hα]
      rw [hemp]; exact Set.finite_empty
    · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rw [Set.mem_ofPred_eq] at ht₁ ht₂
      have hdiff : ((t₁ : ℂ) - (t₂ : ℂ)) * β = 0 := by linear_combination ht₁ - ht₂
      have ht_eq : (t₁ : ℂ) = (t₂ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hβ)
      exact Complex.ofReal_injective ht_eq
  by_cases hA2 : 2 ≤ A.rank
  · have hnotle : ¬ A.rank ≤ 1 := by omega
    rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hnotle
    push Not at hnotle
    obtain ⟨r, c, hdet⟩ := hnotle
    exact ⟨r, c, Or.inl hdet⟩
  · have hAle1 : A.rank ≤ 1 := by omega
    let SL : Finset (Fin (m + 1)) := L.map succEmb
    have hSL_card : SL.card = L.card := Finset.card_map _
    have hconnL : 2 ≤ (offDiagBlock H SL).rank := hConn SL (by omega) (by omega)
    let SL0 : Finset (Fin (m + 1)) := insert 0 SL
    have h0_notMem : (0 : Fin (m + 1)) ∉ SL := by
      intro h; rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
    have hSL0_card : SL0.card = L.card + 1 := by
      rw [Finset.card_insert_of_notMem h0_notMem, hSL_card]
    have hconnL0 : 2 ≤ (offDiagBlock H SL0).rank := hConn SL0 (by omega) (by omega)
    obtain ⟨U, V, hA_eq⟩ := (Matrix.rank_le_iff_exists_eq_mul A 1).mp hAle1
    let u : L → ℂ := fun i ↦ U i 0
    let v : (Lᶜ : Finset (Fin m)) → ℂ := fun j ↦ V 0 j
    have hA_uv : ∀ i j, A i j = u i * v j := fun i j ↦ by
      have := congr_fun (congr_fun hA_eq i) j
      simpa [Matrix.mul_apply, u, v] using this
    have hL_indep : ∃ (r : Fin 2 ↪ L), pL (r 0) * u (r 1) - pL (r 1) * u (r 0) ≠ 0 := by
      by_contra hdep
      push Not at hdep
      have hle : (offDiagBlock H SL).rank ≤ 1 := by
        rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
        intro r' c'
        have hmem_succ : ∀ x : SL, ∃ i : L, i.1.succ = x.1 := fun x ↦ by
          rcases Finset.mem_map.mp x.2 with ⟨i, hi, hix⟩
          exact ⟨⟨i, hi⟩, hix⟩
        obtain ⟨i0, hi0⟩ := hmem_succ (r' 0)
        obtain ⟨i1, hi1⟩ := hmem_succ (r' 1)
        have hi01 : i0 ≠ i1 := fun h ↦ by
          have : r' 0 = r' 1 := Subtype.ext (by rw [← hi0, ← hi1, h])
          exact absurd (r'.injective this) (by decide)
        let rEmb : Fin 2 ↪ L := ⟨![i0, i1], by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hi01.symm]⟩
        have hpu0 : pL i0 * u i1 - pL i1 * u i0 = 0 := hdep rEmb
        have hcol_form : ∀ y : (SLᶜ : Finset (Fin (m + 1))),
            (H (r' 0).1 y.1 = pL i0 ∧ H (r' 1).1 y.1 = pL i1) ∨
            ∃ s : ℂ, H (r' 0).1 y.1 = u i0 * s ∧ H (r' 1).1 y.1 = u i1 * s := by
          intro y
          by_cases hy0 : y.1 = 0
          · left; rw [hy0, ← hi0, ← hi1, hcol i0.1, hcol i1.1]; exact ⟨rfl, rfl⟩
          · right
            let j0 : Fin m := y.1.pred hy0
            have hj0_succ : j0.succ = y.1 := Fin.succ_pred y.1 hy0
            have hj0_mem : j0 ∈ (Lᶜ : Finset (Fin m)) := by
              rw [Finset.mem_compl]
              intro hmem
              have : y.1 ∈ SL := Finset.mem_map.mpr ⟨j0, hmem, hj0_succ⟩
              exact Finset.mem_compl.mp y.2 this
            refine ⟨v ⟨j0, hj0_mem⟩, ?_, ?_⟩
            · rw [← hi0, ← hj0_succ]; exact hA_uv i0 ⟨j0, hj0_mem⟩
            · rw [← hi1, ← hj0_succ]; exact hA_uv i1 ⟨j0, hj0_mem⟩
        rw [Matrix.det_fin_two]
        change H (r' 0).1 (c' 0).1 * H (r' 1).1 (c' 1).1 -
          H (r' 0).1 (c' 1).1 * H (r' 1).1 (c' 0).1 = 0
        rcases hcol_form (c' 0) with ⟨a0, b0⟩ | ⟨s0, a0, b0⟩ <;>
          rcases hcol_form (c' 1) with ⟨a1, b1⟩ | ⟨s1, a1, b1⟩
        · rw [a0, b0, a1, b1]; ring
        · rw [a0, b0, a1, b1]; linear_combination s1 * hpu0
        · rw [a0, b0, a1, b1]; linear_combination -s0 * hpu0
        · rw [a0, b0, a1, b1]; ring
      omega
    have hR_indep : ∃ (c : Fin 2 ↪ (Lᶜ : Finset (Fin m))),
        pR (c 0) * v (c 1) - pR (c 1) * v (c 0) ≠ 0 := by
      by_contra hdep
      push Not at hdep
      have hle : (offDiagBlock H SL0).rank ≤ 1 := by
        rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
        intro r' c'
        have hmem_succ_R : ∀ y : (SL0ᶜ : Finset (Fin (m + 1))),
            ∃ j : (Lᶜ : Finset (Fin m)), j.1.succ = y.1 := fun y ↦ by
          have hy_not : y.1 ∉ SL0 := Finset.mem_compl.mp y.2
          have hy0 : y.1 ≠ 0 := fun h ↦ hy_not (by simp [SL0, h])
          refine ⟨⟨y.1.pred hy0, ?_⟩, Fin.succ_pred y.1 hy0⟩
          rw [Finset.mem_compl]
          intro hmem
          exact hy_not (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨y.1.pred hy0, hmem, Fin.succ_pred y.1 hy0⟩))
        obtain ⟨j0, hj0⟩ := hmem_succ_R (c' 0)
        obtain ⟨j1, hj1⟩ := hmem_succ_R (c' 1)
        have hj01 : j0 ≠ j1 := fun h ↦ by
          have : c' 0 = c' 1 := Subtype.ext (by rw [← hj0, ← hj1, h])
          exact absurd (c'.injective this) (by decide)
        let cEmb : Fin 2 ↪ (Lᶜ : Finset (Fin m)) := ⟨![j0, j1], by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hj01.symm]⟩
        have hpv0 : pR j0 * v j1 - pR j1 * v j0 = 0 := hdep cEmb
        have hrow_form : ∀ x : SL0,
            (H x.1 (c' 0).1 = pR j0 ∧ H x.1 (c' 1).1 = pR j1) ∨
            ∃ s : ℂ, H x.1 (c' 0).1 = s * v j0 ∧ H x.1 (c' 1).1 = s * v j1 := by
          intro x
          rcases Finset.mem_insert.mp x.2 with hx0 | hmap
          · left; rw [hx0, ← hj0, ← hj1, hrow j0.1, hrow j1.1]; exact ⟨rfl, rfl⟩
          · right
            rcases Finset.mem_map.mp hmap with ⟨i, hi, hix⟩
            refine ⟨u ⟨i, hi⟩, ?_, ?_⟩
            · rw [← hix, ← hj0]; exact hA_uv ⟨i, hi⟩ j0
            · rw [← hix, ← hj1]; exact hA_uv ⟨i, hi⟩ j1
        rw [Matrix.det_fin_two]
        change H (r' 0).1 (c' 0).1 * H (r' 1).1 (c' 1).1 -
          H (r' 0).1 (c' 1).1 * H (r' 1).1 (c' 0).1 = 0
        rcases hrow_form (r' 0) with ⟨a0, b0⟩ | ⟨s0, a0, b0⟩ <;>
          rcases hrow_form (r' 1) with ⟨a1, b1⟩ | ⟨s1, a1, b1⟩
        · rw [a0, b0, a1, b1]; ring
        · rw [a0, b0, a1, b1]; linear_combination s1 * hpv0
        · rw [a0, b0, a1, b1]; linear_combination -s0 * hpv0
        · rw [a0, b0, a1, b1]; ring
      omega
    obtain ⟨r, hr⟩ := hL_indep
    obtain ⟨c, hc⟩ := hR_indep
    refine ⟨r, c, Or.inr ?_⟩
    rw [hA_uv (r 1) (c 0), hA_uv (r 0) (c 1), hA_uv (r 1) (c 1), hA_uv (r 0) (c 0)]
    have hfac :
        pL (r 0) * pR (c 1) * (u (r 1) * v (c 0)) + pL (r 1) * pR (c 0) * (u (r 0) * v (c 1)) -
          pL (r 0) * pR (c 0) * (u (r 1) * v (c 1)) - pL (r 1) * pR (c 1) * (u (r 0) * v (c 0)) =
        -(pL (r 0) * u (r 1) - pL (r 1) * u (r 0)) * (pR (c 0) * v (c 1) - pR (c 1) * v (c 0)) := by
      ring
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr hr) hc

/-- A single entry norm identity `‖a₂ - t q‖ = ‖a₁ - t q‖` on an infinite real set `T` with
`q ≠ 0` forces `a₂ = a₁` or `a₂ = star a₁`. -/
private lemma eq_or_star_of_norm_shift_eq {a₁ a₂ : ℂ} {q : ℝ} (hq : q ≠ 0)
    (T : Set ℝ) (hT : T.Infinite)
    (hnorm : ∀ t ∈ T, ‖a₂ - (t : ℂ) * (q : ℂ)‖ = ‖a₁ - (t : ℂ) * (q : ℂ)‖) :
    a₂ = a₁ ∨ a₂ = star a₁ := by
  have hsq : ∀ t ∈ T, Complex.normSq (a₂ - (t : ℂ) * (q : ℂ)) =
      Complex.normSq (a₁ - (t : ℂ) * (q : ℂ)) := fun t ht ↦ by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm t ht]
  have hlin : ∀ t ∈ T,
      ((a₂.re ^ 2 + a₂.im ^ 2) - (a₁.re ^ 2 + a₁.im ^ 2)) -
        2 * q * (a₂.re - a₁.re) * t = 0 := fun t ht ↦ by
    have h := hsq t ht
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    linarith
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hT.nontrivial
  have hdiff : -2 * q * (a₂.re - a₁.re) * (t₁ - t₂) = 0 := by
    linear_combination hlin t₁ ht₁ - hlin t₂ ht₂
  have hre : a₂.re = a₁.re := by
    have h1 : -2 * q * (a₂.re - a₁.re) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
    have h2 : a₂.re - a₁.re = 0 :=
      (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hq)
    exact sub_eq_zero.mp h2
  have him_sq : a₂.im ^ 2 = a₁.im ^ 2 := by
    have h0 := hlin t₁ ht₁
    rw [hre] at h0
    linarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp him_sq).imp
    (fun h ↦ Complex.ext hre h) (fun h ↦ Complex.ext hre (by simp [RCLike.star_def, h]))

/-- Polynomial identity: if `c * (a - t q₁) * (star b - t q₂) = (star a - t q₁) * (b - t q₂)`
holds on an infinite real set `T` with `q₁ ≠ 0`, `q₂ ≠ 0`, and `a.im ≠ 0`, then `c = 1` and
`a / q₁ = b / q₂`. -/
private lemma eq_one_and_ratio_eq_of_conj_pair {a b c : ℂ} {q₁ q₂ : ℝ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (ha : a.im ≠ 0)
    (T : Set ℝ) (hT : T.Infinite)
    (heq : ∀ t ∈ T,
      c * (a - (t : ℂ) * (q₁ : ℂ)) * (star b - (t : ℂ) * (q₂ : ℂ)) =
      (star a - (t : ℂ) * (q₁ : ℂ)) * (b - (t : ℂ) * (q₂ : ℂ))) :
    c = 1 ∧ a / (q₁ : ℂ) = b / (q₂ : ℂ) := by
  have hq1c : (q₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₁
  have hq2c : (q₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₂
  let P : ℂ[X] :=
    Polynomial.C c * (Polynomial.C a - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
      (Polynomial.C (star b) - Polynomial.C (q₂ : ℂ) * Polynomial.X) -
    (Polynomial.C (star a) - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
      (Polynomial.C b - Polynomial.C (q₂ : ℂ) * Polynomial.X)
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hT.image (Complex.ofReal_injective.injOn)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change Polynomial.eval (t : ℂ) P = 0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := heq t ht
    linear_combination h
  have hpoly : P =
      Polynomial.C (c * a * star b - star a * b) +
      Polynomial.C (-(c * a * (q₂ : ℂ) + c * star b * (q₁ : ℂ)) +
        (star a * (q₂ : ℂ) + b * (q₁ : ℂ))) * Polynomial.X +
      Polynomial.C ((c - 1) * ((q₁ : ℂ) * (q₂ : ℂ))) * Polynomial.X ^ 2 := by
    simp only [P, map_add, map_sub, map_mul, map_neg, map_one]; ring
  have hc1 : c = 1 := by
    have hc2 := congrArg (fun f : ℂ[X] ↦ f.coeff 2) hP0
    rw [hpoly, Polynomial.coeff_zero] at hc2
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add] at hc2
    have hmul : (c - 1) * ((q₁ : ℂ) * (q₂ : ℂ)) = 0 := by simpa using hc2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hq1c hq2c))
  refine ⟨hc1, ?_⟩
  have heval := congrArg (Polynomial.eval (a / (q₁ : ℂ))) hP0
  simp only [P, hc1, map_one, one_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero, mul_div_cancel₀ _ hq1c, sub_self, zero_mul,
    zero_sub, neg_eq_zero] at heval
  have hne : star a - a ≠ 0 := by
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [RCLike.star_def, Complex.conj_im] at him
    exact ha (by linarith)
  have hb0 : b - (q₂ : ℂ) * (a / (q₁ : ℂ)) = 0 := (mul_eq_zero.mp heval).resolve_left hne
  have hb_eq : (q₂ : ℂ) * (a / (q₁ : ℂ)) = b := (sub_eq_zero.mp hb0).symm
  calc a / (q₁ : ℂ) = (q₂ : ℂ) * (a / (q₁ : ℂ)) / (q₂ : ℂ) := by rw [mul_div_cancel_left₀ _ hq2c]
    _ = b / (q₂ : ℂ) := by rw [hb_eq]

/-- A constant factor `c` cannot satisfy `c * (a - t q) = star a - t q` on an infinite real set
when `q ≠ 0` and `a.im ≠ 0`. -/
private lemma not_const_conj_shift {a c : ℂ} {q : ℝ} (hq : q ≠ 0) (ha : a.im ≠ 0)
    (T : Set ℝ) (hT : T.Infinite)
    (heq : ∀ t ∈ T, c * (a - (t : ℂ) * (q : ℂ)) = star a - (t : ℂ) * (q : ℂ)) : False := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hT.nontrivial
  have hdiff : (c - 1) * (-(t₁ : ℂ) + (t₂ : ℂ)) * (q : ℂ) = 0 := by
    linear_combination heq t₁ ht₁ - heq t₂ ht₂
  have hc1 : c = 1 := by
    have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    have ht0 : -(t₁ : ℂ) + (t₂ : ℂ) ≠ 0 := by
      intro h0
      have : (t₁ : ℂ) = (t₂ : ℂ) := by linear_combination -h0
      exact hne (Complex.ofReal_injective this)
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hq0)).resolve_right ht0)
  have h1 := heq t₁ ht₁
  rw [hc1, one_mul] at h1
  have ha_eq : a = star a := by linear_combination h1
  have him := congrArg Complex.im ha_eq
  simp only [RCLike.star_def, Complex.conj_im] at him
  exact ha (by linarith)

/-- Polynomial obstruction for `3` non-real roots being closed under complex conjugation. -/
private lemma no_three_factor_conj_match {a₁ a₂ a₃ : ℂ} {q₁ q₂ q₃ : ℝ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hq₃ : q₃ ≠ 0)
    (h1 : a₁.im ≠ 0) (h2 : a₂.im ≠ 0) (h3 : a₃.im ≠ 0)
    (T : Set ℝ) (hT : T.Infinite)
    (heq : ∀ t ∈ T,
      (star a₁ - (t : ℂ) * (q₁ : ℂ)) * (a₂ - (t : ℂ) * (q₂ : ℂ)) * (a₃ - (t : ℂ) * (q₃ : ℂ)) =
      (a₁ - (t : ℂ) * (q₁ : ℂ)) * (star a₂ - (t : ℂ) * (q₂ : ℂ)) *
        (star a₃ - (t : ℂ) * (q₃ : ℂ))) : False := by
  have hq1c : (q₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₁
  have hq2c : (q₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₂
  have hq3c : (q₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq₃
  let P : ℂ[X] :=
    (Polynomial.C (star a₁) - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
      (Polynomial.C a₂ - Polynomial.C (q₂ : ℂ) * Polynomial.X) *
      (Polynomial.C a₃ - Polynomial.C (q₃ : ℂ) * Polynomial.X) -
    (Polynomial.C a₁ - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
      (Polynomial.C (star a₂) - Polynomial.C (q₂ : ℂ) * Polynomial.X) *
      (Polynomial.C (star a₃) - Polynomial.C (q₃ : ℂ) * Polynomial.X)
  have hP0 : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hT.image (Complex.ofReal_injective.injOn)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    change Polynomial.eval (t : ℂ) P = 0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := heq t ht
    linear_combination h
  have heval : ∀ z : ℂ,
      (star a₁ - (q₁ : ℂ) * z) * (a₂ - (q₂ : ℂ) * z) * (a₃ - (q₃ : ℂ) * z) =
      (a₁ - (q₁ : ℂ) * z) * (star a₂ - (q₂ : ℂ) * z) * (star a₃ - (q₃ : ℂ) * z) := fun z ↦ by
    have h := congrArg (Polynomial.eval z) hP0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero] at h
    exact sub_eq_zero.mp h
  let w₁ : ℂ := a₁ / (q₁ : ℂ)
  let w₂ : ℂ := a₂ / (q₂ : ℂ)
  let w₃ : ℂ := a₃ / (q₃ : ℂ)
  have hstar_w : ∀ (a : ℂ) (q : ℝ), star (a / (q : ℂ)) = star a / (q : ℂ) := fun a q ↦ by
    simp only [RCLike.star_def, map_div₀, Complex.conj_ofReal]
  have hne_conj : ∀ {a : ℂ} {q : ℝ}, q ≠ 0 → a.im ≠ 0 → star (a / (q : ℂ)) ≠ a / (q : ℂ) := by
    intro a q hq ha heq'
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
    rw [hstar_w] at heq'
    have ha_eq : star a = a := by
      have := congrArg (· * (q : ℂ)) heq'
      simpa [div_mul_cancel₀ _ hqc] using this
    have him := congrArg Complex.im ha_eq
    simp only [RCLike.star_def, Complex.conj_im] at him
    exact ha (by linarith)
  have hw₁_ne : star w₁ ≠ w₁ := hne_conj hq₁ h1
  have hw₂_ne : star w₂ ≠ w₂ := hne_conj hq₂ h2
  have hw₃_ne : star w₃ ≠ w₃ := hne_conj hq₃ h3
  have hAt1 := heval (star w₁)
  have hL1 : star a₁ - (q₁ : ℂ) * star w₁ = 0 := by
    rw [hstar_w, mul_div_cancel₀ _ hq1c, sub_self]
  rw [hL1, zero_mul, zero_mul] at hAt1
  have hr1 : star w₁ = star w₂ ∨ star w₁ = star w₃ := by
    rcases mul_eq_zero.mp hAt1.symm with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exfalso; apply hw₁_ne
        have : (q₁ : ℂ) * star w₁ = a₁ := (sub_eq_zero.mp h1').symm
        calc star w₁ = (q₁ : ℂ) * star w₁ / (q₁ : ℂ) := by rw [mul_div_cancel_left₀ _ hq1c]
          _ = w₁ := by rw [this]
      · left
        have : (q₂ : ℂ) * star w₁ = star a₂ := (sub_eq_zero.mp h2').symm
        calc star w₁ = (q₂ : ℂ) * star w₁ / (q₂ : ℂ) := by rw [mul_div_cancel_left₀ _ hq2c]
          _ = star w₂ := by rw [this, hstar_w]
    · right
      have : (q₃ : ℂ) * star w₁ = star a₃ := (sub_eq_zero.mp h3').symm
      calc star w₁ = (q₃ : ℂ) * star w₁ / (q₃ : ℂ) := by rw [mul_div_cancel_left₀ _ hq3c]
        _ = star w₃ := by rw [this, hstar_w]
  have hsum : star w₁ + w₂ + w₃ = w₁ + star w₂ + star w₃ := by
    have hc2 := congrArg (fun f : ℂ[X] ↦ f.coeff 2) hP0
    have hcoeff : ∀ (x y z : ℂ),
        ((Polynomial.C x - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
          (Polynomial.C y - Polynomial.C (q₂ : ℂ) * Polynomial.X) *
          (Polynomial.C z - Polynomial.C (q₃ : ℂ) * Polynomial.X)).coeff 2 =
        x * (q₂ : ℂ) * (q₃ : ℂ) + y * (q₁ : ℂ) * (q₃ : ℂ) + z * (q₁ : ℂ) * (q₂ : ℂ) := by
      intro x y z
      have hpoly :
          (Polynomial.C x - Polynomial.C (q₁ : ℂ) * Polynomial.X) *
            (Polynomial.C y - Polynomial.C (q₂ : ℂ) * Polynomial.X) *
            (Polynomial.C z - Polynomial.C (q₃ : ℂ) * Polynomial.X) =
          Polynomial.C (x * y * z) +
            Polynomial.C (-(x * y * (q₃ : ℂ) + x * z * (q₂ : ℂ) + y * z * (q₁ : ℂ))) *
              Polynomial.X +
            Polynomial.C (x * (q₂ : ℂ) * (q₃ : ℂ) + y * (q₁ : ℂ) * (q₃ : ℂ) +
              z * (q₁ : ℂ) * (q₂ : ℂ)) * Polynomial.X ^ 2 +
            Polynomial.C (-((q₁ : ℂ) * (q₂ : ℂ) * (q₃ : ℂ))) * Polynomial.X ^ 3 := by
        simp only [map_add, map_mul, map_neg]; ring
      rw [hpoly]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow, OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]
      have h23 : (2 : ℕ) ≠ 3 := by decide
      simp [h23]
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero, hcoeff, hcoeff] at hc2
    have heq2 :
        star a₁ * (q₂ : ℂ) * (q₃ : ℂ) + a₂ * (q₁ : ℂ) * (q₃ : ℂ) + a₃ * (q₁ : ℂ) * (q₂ : ℂ) =
        a₁ * (q₂ : ℂ) * (q₃ : ℂ) + star a₂ * (q₁ : ℂ) * (q₃ : ℂ) + star a₃ * (q₁ : ℂ) * (q₂ : ℂ) :=
      sub_eq_zero.mp hc2
    have hq123 : (q₁ : ℂ) * (q₂ : ℂ) * (q₃ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero hq1c hq2c) hq3c
    apply mul_right_cancel₀ hq123
    have hL : (star w₁ + w₂ + w₃) * ((q₁ : ℂ) * (q₂ : ℂ) * (q₃ : ℂ)) =
        star a₁ * (q₂ : ℂ) * (q₃ : ℂ) + a₂ * (q₁ : ℂ) * (q₃ : ℂ) + a₃ * (q₁ : ℂ) * (q₂ : ℂ) := by
      rw [hstar_w]; simp only [w₂, w₃]; field_simp [hq1c, hq2c, hq3c]
    have hR : (w₁ + star w₂ + star w₃) * ((q₁ : ℂ) * (q₂ : ℂ) * (q₃ : ℂ)) =
        a₁ * (q₂ : ℂ) * (q₃ : ℂ) + star a₂ * (q₁ : ℂ) * (q₃ : ℂ) +
        star a₃ * (q₁ : ℂ) * (q₂ : ℂ) := by
      rw [hstar_w, hstar_w]; simp only [w₁]; field_simp [hq1c, hq2c, hq3c]
    rw [hL, hR, heq2]
  rcases hr1 with h12 | h13
  · have h12' : w₁ = w₂ := star_injective h12
    rw [h12'] at hsum
    exact hw₃_ne (by linear_combination -hsum)
  · have h13' : w₁ = w₃ := star_injective h13
    rw [h13'] at hsum
    exact hw₂_ne (by linear_combination -hsum)

/-- Core inductive extraction (`m + 1 ≥ 5`): if normalized Hermitian matrices `A, B` satisfy
`B[V', V'] - t • p pᵀ = D(t) * (A[V', V'] - t • p pᵀ) * D(t)ᴴ` on an infinite real set `T`, then
`B = D * A * Dᴴ` for a single `t`-independent unitary diagonal `D`. -/
private lemma loewy_step_from_infinite_conj {m : ℕ} (hm : 4 ≤ m)
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hPM : ∀ S : Finset (Fin (m + 1)), A.principalMinor S = B.principalMinor S)
    (hConn : ∀ S : Finset (Fin (m + 1)),
      2 ≤ S.card → S.card ≤ m + 1 - 2 → 2 ≤ (offDiagBlock A S).rank)
    (p : Fin m → ℝ)
    (hrowA : ∀ j : Fin m, A 0 j.succ = (p j : ℂ))
    (hrowB : ∀ j : Fin m, B 0 j.succ = (p j : ℂ))
    (T : Set ℝ) (hT : T.Infinite)
    (hConj : ∀ t ∈ T, ∃ d : Fin m → ℂ, (∀ i, ‖d i‖ = 1) ∧
      B.submatrix Fin.succ Fin.succ +
        (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ)) =
      diagonal d *
        (A.submatrix Fin.succ Fin.succ +
          (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))) *
        (diagonal d)ᴴ) :
    ∃ d : Fin (m + 1) → ℂ, (∀ i, ‖d i‖ = 1) ∧ B = diagonal d * A * (diagonal d)ᴴ := by
  have hdiag : ∀ i : Fin (m + 1), A i i = B i i := fun i ↦ by
    simpa [Matrix.principalMinor_singleton] using hPM {i}
  have hA_herm : ∀ i j, A j i = star (A i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq j) i).symm
  have hB_herm : ∀ i j, B j i = star (B i j) := fun i j ↦ by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hB.eq j) i).symm
  have hcolA : ∀ j : Fin m, A j.succ 0 = (p j : ℂ) := fun j ↦ by
    rw [hA_herm 0 j.succ, hrowA j, RCLike.star_def, Complex.conj_ofReal]
  have hcolB : ∀ j : Fin m, B j.succ 0 = (p j : ℂ) := fun j ↦ by
    rw [hB_herm 0 j.succ, hrowB j, RCLike.star_def, Complex.conj_ofReal]
  let dT : (t : ℝ) → t ∈ T → Fin m → ℂ := fun t ht ↦ Classical.choose (hConj t ht)
  have hdT_norm : ∀ (t : ℝ) (ht : t ∈ T) (i : Fin m), ‖dT t ht i‖ = 1 :=
    fun t ht ↦ (Classical.choose_spec (hConj t ht)).1
  have hdT_entry : ∀ (t : ℝ) (ht : t ∈ T) (i j : Fin m),
      B i.succ j.succ - (t : ℂ) * ((p i * p j : ℝ) : ℂ) =
        dT t ht i * star (dT t ht j) * (A i.succ j.succ - (t : ℂ) * ((p i * p j : ℝ) : ℂ)) := by
    intro t ht i j
    have hEq := congr_fun (congr_fun (Classical.choose_spec (hConj t ht)).2 i) j
    rw [diagonal_conj_apply'] at hEq
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, Complex.ofReal_mul] at hEq ⊢
    linear_combination hEq
  have hPos_dich : ∀ {i j : Fin m}, p i ≠ 0 → p j ≠ 0 →
      B i.succ j.succ = A i.succ j.succ ∨ B i.succ j.succ = star (A i.succ j.succ) := by
    intro i j hpi hpj
    apply eq_or_star_of_norm_shift_eq (mul_ne_zero hpi hpj) T hT
    intro t ht
    have h := hdT_entry t ht i j
    rw [h, norm_mul, norm_mul, hdT_norm t ht i, norm_star, hdT_norm t ht j, one_mul, one_mul]
  let badRoots : Set ℝ :=
    ⋃ i : Fin m, ⋃ j : Fin m,
      {t : ℝ | p i ≠ 0 ∧ p j ≠ 0 ∧ A i.succ j.succ - (t : ℂ) * ((p i * p j : ℝ) : ℂ) = 0}
  have hbad_fin : badRoots.Finite := by
    refine Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ ?_
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rcases ht₁ with ⟨hpi, hpj, h1⟩
    rcases ht₂ with ⟨_, _, h2⟩
    have hq : ((p i * p j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hpi hpj)
    have hdiff : ((t₂ : ℂ) - (t₁ : ℂ)) * ((p i * p j : ℝ) : ℂ) = 0 := by linear_combination h1 - h2
    have : (t₂ : ℂ) = (t₁ : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hq)
    exact (Complex.ofReal_injective this).symm
  let T' : Set ℝ := T \ badRoots
  have hT'_inf : T'.Infinite := hT.sdiff hbad_fin
  have hT'_sub : T' ⊆ T := Set.sdiff_subset
  have hT'_nz : ∀ t ∈ T', ∀ i j : Fin m, p i ≠ 0 → p j ≠ 0 →
      A i.succ j.succ - (t : ℂ) * ((p i * p j : ℝ) : ℂ) ≠ 0 := by
    intro t ht i j hpi hpj h0
    exact ht.2 (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hpi, hpj, h0⟩⟩)
  let sp : Fin m → Fin m → Prop := fun i j ↦
    ∃ c : ℂ, ∀ (t : ℝ) (ht : t ∈ T'),
      dT t (hT'_sub ht) i * star (dT t (hT'_sub ht) j) = c
  have hsp_refl : ∀ i, sp i i := fun i ↦
    ⟨1, fun t ht ↦ norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) i)⟩
  have hsp_symm : ∀ {i j}, sp i j → sp j i := by
    rintro i j ⟨c, hc⟩
    refine ⟨star c, fun t ht ↦ ?_⟩
    rw [← hc t ht, star_mul, star_star, mul_comm]
  have hsp_trans : ∀ {i j k}, sp i j → sp j k → sp i k := by
    rintro i j k ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁ * c₂, fun t ht ↦ ?_⟩
    calc dT t (hT'_sub ht) i * star (dT t (hT'_sub ht) k)
        = dT t (hT'_sub ht) i * (star (dT t (hT'_sub ht) j) * dT t (hT'_sub ht) j) *
            star (dT t (hT'_sub ht) k) := by
            rw [norm_eq_one_star_mul' (hdT_norm t (hT'_sub ht) j), mul_one]
      _ = (dT t (hT'_sub ht) i * star (dT t (hT'_sub ht) j)) *
            (dT t (hT'_sub ht) j * star (dT t (hT'_sub ht) k)) := by ring
      _ = c₁ * c₂ := by rw [hc₁ t ht, hc₂ t ht]
  have hsp_of_pzero : ∀ {i j : Fin m}, (p i = 0 ∨ p j = 0) → A i.succ j.succ ≠ 0 → sp i j := by
    intro i j hp0 hAnz
    have hpij : p i * p j = 0 := by rcases hp0 with h | h <;> simp [h]
    refine ⟨B i.succ j.succ / A i.succ j.succ, fun t ht ↦ ?_⟩
    have h := hdT_entry t (hT'_sub ht) i j
    rw [hpij, Complex.ofReal_zero, mul_zero, sub_zero, sub_zero] at h
    exact eq_div_of_mul_eq hAnz h.symm
  have hsp_of_pos_eq : ∀ {i j : Fin m}, p i ≠ 0 → p j ≠ 0 →
      B i.succ j.succ = A i.succ j.succ → sp i j := by
    intro i j hpi hpj hEq
    refine ⟨1, fun t ht ↦ ?_⟩
    have h := hdT_entry t (hT'_sub ht) i j
    rw [hEq] at h
    have hmul : (1 - dT t (hT'_sub ht) i * star (dT t (hT'_sub ht) j)) *
        (A i.succ j.succ - (t : ℂ) * ((p i * p j : ℝ) : ℂ)) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hT'_nz t ht i j hpi hpj))).symm
  have hnot_sp_of_pos_ne : ∀ {i j : Fin m}, p i ≠ 0 → p j ≠ 0 →
      B i.succ j.succ ≠ A i.succ j.succ → ¬ sp i j := by
    intro i j hpi hpj hne ⟨c, hc⟩
    have hst : B i.succ j.succ = star (A i.succ j.succ) := (hPos_dich hpi hpj).resolve_left hne
    have him : (A i.succ j.succ).im ≠ 0 := by
      intro h0; apply hne; rw [hst]
      exact Complex.ext (by simp [RCLike.star_def]) (by simp [RCLike.star_def, h0])
    refine not_const_conj_shift (c := c) (mul_ne_zero hpi hpj) him T' hT'_inf fun t ht ↦ ?_
    have h := hdT_entry t (hT'_sub ht) i j
    rw [hst, hc t ht] at h
    exact h.symm
  -- Step 1: Rule out any conjugated pair `(u₀, v₀)` in `P_+`, so `B[i,j] = A[i,j]` on `P_+ × P_+`.
  have hPos_eq : ∀ i j : Fin m, p i ≠ 0 → p j ≠ 0 → B i.succ j.succ = A i.succ j.succ := by
    by_contra hNotAll
    push Not at hNotAll
    obtain ⟨u₀, v₀, hpu₀, hpv₀, hne_uv⟩ := hNotAll
    have hstar_uv : B u₀.succ v₀.succ = star (A u₀.succ v₀.succ) :=
      (hPos_dich hpu₀ hpv₀).resolve_left hne_uv
    have him_uv : (A u₀.succ v₀.succ).im ≠ 0 := by
      intro him0; apply hne_uv; rw [hstar_uv]
      exact Complex.ext (by simp [RCLike.star_def]) (by simp [RCLike.star_def, him0])
    have hPos_bipart : ∀ w : Fin m, p w ≠ 0 → sp u₀ w ∨ sp v₀ w := by
      intro w hpw
      by_contra hneither
      push Not at hneither
      rcases hneither with ⟨hnu, hnv⟩
      have hne_uw : B u₀.succ w.succ ≠ A u₀.succ w.succ := fun h ↦ hnu (hsp_of_pos_eq hpu₀ hpw h)
      have hne_vw : B v₀.succ w.succ ≠ A v₀.succ w.succ := fun h ↦ hnv (hsp_of_pos_eq hpv₀ hpw h)
      have hst_uw : B u₀.succ w.succ = star (A u₀.succ w.succ) :=
        (hPos_dich hpu₀ hpw).resolve_left hne_uw
      have hst_vw : B v₀.succ w.succ = star (A v₀.succ w.succ) :=
        (hPos_dich hpv₀ hpw).resolve_left hne_vw
      have hst_wu : B w.succ u₀.succ = star (A w.succ u₀.succ) := by
        rw [hB_herm u₀.succ w.succ, hst_uw, hA_herm u₀.succ w.succ]
      have him_uw : (A u₀.succ w.succ).im ≠ 0 := by
        intro h0; apply hne_uw; rw [hst_uw]
        exact Complex.ext (by simp [RCLike.star_def]) (by simp [RCLike.star_def, h0])
      have him_vw : (A v₀.succ w.succ).im ≠ 0 := by
        intro h0; apply hne_vw; rw [hst_vw]
        exact Complex.ext (by simp [RCLike.star_def]) (by simp [RCLike.star_def, h0])
      have him_wu : (A w.succ u₀.succ).im ≠ 0 := by
        rw [hA_herm u₀.succ w.succ, RCLike.star_def, Complex.conj_im]; exact neg_ne_zero.mpr him_uw
      have h3 : ∀ t ∈ T',
          (star (A u₀.succ v₀.succ) - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
            (star (A v₀.succ w.succ) - (t : ℂ) * ((p v₀ * p w : ℝ) : ℂ)) *
            (star (A w.succ u₀.succ) - (t : ℂ) * ((p w * p u₀ : ℝ) : ℂ)) =
          (A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
            (A v₀.succ w.succ - (t : ℂ) * ((p v₀ * p w : ℝ) : ℂ)) *
            (A w.succ u₀.succ - (t : ℂ) * ((p w * p u₀ : ℝ) : ℂ)) := by
        intro t ht
        have h1 := hdT_entry t (hT'_sub ht) u₀ v₀
        have h2 := hdT_entry t (hT'_sub ht) v₀ w
        have h3' := hdT_entry t (hT'_sub ht) w u₀
        rw [hstar_uv] at h1; rw [hst_vw] at h2; rw [hst_wu] at h3'
        have hdu := norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) u₀)
        have hdv := norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) v₀)
        have hdw := norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) w)
        have hprod1 :
            (dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀)) *
              (dT t (hT'_sub ht) v₀ * star (dT t (hT'_sub ht) w)) *
              (dT t (hT'_sub ht) w * star (dT t (hT'_sub ht) u₀)) = 1 := by
          calc
            _ = (dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) u₀)) *
                  (dT t (hT'_sub ht) v₀ * star (dT t (hT'_sub ht) v₀)) *
                  (dT t (hT'_sub ht) w * star (dT t (hT'_sub ht) w)) := by ring
            _ = 1 := by rw [hdu, hdv, hdw, one_mul, one_mul]
        calc
          _ = ((dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀)) *
                (dT t (hT'_sub ht) v₀ * star (dT t (hT'_sub ht) w)) *
                (dT t (hT'_sub ht) w * star (dT t (hT'_sub ht) u₀))) *
              ((A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                (A v₀.succ w.succ - (t : ℂ) * ((p v₀ * p w : ℝ) : ℂ)) *
                (A w.succ u₀.succ - (t : ℂ) * ((p w * p u₀ : ℝ) : ℂ))) := by
                rw [h1, h2, h3']; ring
          _ = _ := by rw [hprod1, one_mul]
      refine no_three_factor_conj_match
        (a₁ := A u₀.succ v₀.succ) (a₂ := star (A v₀.succ w.succ)) (a₃ := star (A w.succ u₀.succ))
        (mul_ne_zero hpu₀ hpv₀) (mul_ne_zero hpv₀ hpw) (mul_ne_zero hpw hpu₀)
        him_uv (by rw [RCLike.star_def, Complex.conj_im]; exact neg_ne_zero.mpr him_vw)
        (by rw [RCLike.star_def, Complex.conj_im]; exact neg_ne_zero.mpr him_wu)
        T' hT'_inf fun t ht ↦ ?_
      simpa only [star_star] using h3 t ht
    classical
    let L : Finset (Fin m) := Finset.univ.filter fun i ↦ sp u₀ i
    have hu₀_L : u₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_refl u₀⟩
    have hv₀_notL : v₀ ∉ L := fun h ↦
      hnot_sp_of_pos_ne hpu₀ hpv₀ hne_uv (Finset.mem_filter.mp h).2
    let c₀ : ℂ := A u₀.succ v₀.succ / ((p u₀ * p v₀ : ℝ) : ℂ)
    have hCross_eq : ∀ (u v : Fin m), u ∈ L → v ∉ L →
        A u.succ v.succ = c₀ * ((p u : ℂ) * (p v : ℂ)) := by
      intro u v hu hv
      have hsp_u : sp u₀ u := (Finset.mem_filter.mp hu).2
      have hnot_sp_v : ¬ sp u₀ v := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hnot_sp_uv : ¬ sp u v := fun huv ↦ hnot_sp_v (hsp_trans hsp_u huv)
      by_cases hpu : p u = 0
      · have h0 : A u.succ v.succ = 0 := by
          by_contra hnz; exact hnot_sp_uv (hsp_of_pzero (Or.inl hpu) hnz)
        simp [h0, hpu]
      · by_cases hpv : p v = 0
        · have h0 : A u.succ v.succ = 0 := by
            by_contra hnz; exact hnot_sp_uv (hsp_of_pzero (Or.inr hpv) hnz)
          simp [h0, hpv]
        · have hsp_v0v : sp v₀ v := (hPos_bipart v hpv).resolve_left hnot_sp_v
          have hne_uv' : B u.succ v.succ ≠ A u.succ v.succ := fun h ↦
            hnot_sp_uv (hsp_of_pos_eq hpu hpv h)
          have hst_uv' : B u.succ v.succ = star (A u.succ v.succ) :=
            (hPos_dich hpu hpv).resolve_left hne_uv'
          obtain ⟨cu, hcu⟩ := hsp_u
          obtain ⟨cv, hcv⟩ := hsp_v0v
          have hpair : ∀ t ∈ T',
              (cu * star cv) *
                (A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                (star (A u.succ v.succ) - (t : ℂ) * ((p u * p v : ℝ) : ℂ)) =
              (star (A u₀.succ v₀.succ) - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                (A u.succ v.succ - (t : ℂ) * ((p u * p v : ℝ) : ℂ)) := by
            intro t ht
            have h1 := hdT_entry t (hT'_sub ht) u₀ v₀
            have h2 := hdT_entry t (hT'_sub ht) u v
            rw [hstar_uv] at h1; rw [hst_uv'] at h2
            have hcu_t := hcu t ht
            have hcv_t := hcv t ht
            have hdu := norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) u)
            have hdv := norm_eq_one_mul_star' (hdT_norm t (hT'_sub ht) v)
            have hrel : (cu * star cv) * (dT t (hT'_sub ht) u * star (dT t (hT'_sub ht) v)) =
                dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀) := by
              rw [← hcu_t, ← hcv_t, star_mul, star_star]
              calc
                (dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) u) *
                    (dT t (hT'_sub ht) v * star (dT t (hT'_sub ht) v₀))) *
                    (dT t (hT'_sub ht) u * star (dT t (hT'_sub ht) v))
                  = dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀) *
                      (dT t (hT'_sub ht) u * star (dT t (hT'_sub ht) u)) *
                      (dT t (hT'_sub ht) v * star (dT t (hT'_sub ht) v)) := by ring
                _ = dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀) := by
                      rw [hdu, hdv, mul_one, mul_one]
            calc
              (cu * star cv) *
                  (A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                  (star (A u.succ v.succ) - (t : ℂ) * ((p u * p v : ℝ) : ℂ))
                = ((cu * star cv) * (dT t (hT'_sub ht) u * star (dT t (hT'_sub ht) v))) *
                    (A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                    (A u.succ v.succ - (t : ℂ) * ((p u * p v : ℝ) : ℂ)) := by rw [h2]; ring
              _ = (dT t (hT'_sub ht) u₀ * star (dT t (hT'_sub ht) v₀) *
                    (A u₀.succ v₀.succ - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ))) *
                    (A u.succ v.succ - (t : ℂ) * ((p u * p v : ℝ) : ℂ)) := by rw [hrel]
              _ = (star (A u₀.succ v₀.succ) - (t : ℂ) * ((p u₀ * p v₀ : ℝ) : ℂ)) *
                    (A u.succ v.succ - (t : ℂ) * ((p u * p v : ℝ) : ℂ)) := by rw [← h1]
          have hrat := (eq_one_and_ratio_eq_of_conj_pair (mul_ne_zero hpu₀ hpv₀)
            (mul_ne_zero hpu hpv) him_uv T' hT'_inf hpair).2
          have hq : ((p u * p v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hpu hpv)
          have hmul := congrArg (· * ((p u * p v : ℝ) : ℂ)) hrat
          rw [div_mul_cancel₀ _ hq] at hmul
          rw [← hmul]; simp only [c₀, Complex.ofReal_mul]
    let succEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
    have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr ⟨u₀, hu₀_L⟩
    have hLc_pos : 1 ≤ (Lᶜ : Finset (Fin m)).card :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_compl.mpr hv₀_notL⟩
    have hL_sum : L.card + (Lᶜ : Finset (Fin m)).card = m := by
      simp
    by_cases hL2 : 2 ≤ L.card
    · let SL : Finset (Fin (m + 1)) := L.map succEmb
      have hSL_card : SL.card = L.card := Finset.card_map _
      have hconn := hConn SL (by omega) (by omega)
      have hle1 : (offDiagBlock A SL).rank ≤ 1 := by
        rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
        intro r c
        have hmemL : ∀ x : SL, ∃ u : Fin m, u ∈ L ∧ u.succ = x.1 := fun x ↦ by
          rcases Finset.mem_map.mp x.2 with ⟨u, hu, hux⟩; exact ⟨u, hu, hux⟩
        obtain ⟨u₁, hu₁L, hu₁⟩ := hmemL (r 0)
        obtain ⟨u₂, hu₂L, hu₂⟩ := hmemL (r 1)
        have hcol_prop : ∀ y : (SLᶜ : Finset (Fin (m + 1))), ∃ s : ℂ,
            A (r 0).1 y.1 = (p u₁ : ℂ) * s ∧ A (r 1).1 y.1 = (p u₂ : ℂ) * s := by
          intro y
          by_cases hy0 : y.1 = 0
          · refine ⟨1, ?_, ?_⟩
            · rw [hy0, ← hu₁, hcolA u₁, mul_one]
            · rw [hy0, ← hu₂, hcolA u₂, mul_one]
          · let v : Fin m := y.1.pred hy0
            have hv_succ : v.succ = y.1 := Fin.succ_pred y.1 hy0
            have hv_notL : v ∉ L := fun hmem ↦
              Finset.mem_compl.mp y.2 (Finset.mem_map.mpr ⟨v, hmem, hv_succ⟩)
            refine ⟨c₀ * (p v : ℂ), ?_, ?_⟩
            · rw [← hu₁, ← hv_succ, hCross_eq u₁ v hu₁L hv_notL]; ring
            · rw [← hu₂, ← hv_succ, hCross_eq u₂ v hu₂L hv_notL]; ring
        obtain ⟨s₀, ha0, hb0⟩ := hcol_prop (c 0)
        obtain ⟨s₁, ha1, hb1⟩ := hcol_prop (c 1)
        rw [Matrix.det_fin_two]
        change A (r 0).1 (c 0).1 * A (r 1).1 (c 1).1 - A (r 0).1 (c 1).1 * A (r 1).1 (c 0).1 = 0
        rw [ha0, hb0, ha1, hb1]; ring
      omega
    · let SL0 : Finset (Fin (m + 1)) := insert 0 (L.map succEmb)
      have h0_notMem : (0 : Fin (m + 1)) ∉ L.map succEmb := by
        intro h; rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      have hSL0_card : SL0.card = L.card + 1 := by
        rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_map]
      have hconn := hConn SL0 (by omega) (by omega)
      have hle1 : (offDiagBlock A SL0).rank ≤ 1 := by
        rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
        intro r c
        have hmemR : ∀ y : (SL0ᶜ : Finset (Fin (m + 1))), ∃ v : Fin m, v ∉ L ∧ v.succ = y.1 := by
          intro y
          have hy_not : y.1 ∉ SL0 := Finset.mem_compl.mp y.2
          have hy0 : y.1 ≠ 0 := fun h ↦ hy_not (by simp [SL0, h])
          refine ⟨y.1.pred hy0, fun hmem ↦ hy_not (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨_, hmem, Fin.succ_pred _ hy0⟩)), Fin.succ_pred _ hy0⟩
        obtain ⟨v₁, hv₁, hv₁s⟩ := hmemR (c 0)
        obtain ⟨v₂, hv₂, hv₂s⟩ := hmemR (c 1)
        have hrow_prop : ∀ x : SL0, ∃ s : ℂ,
            A x.1 (c 0).1 = s * (p v₁ : ℂ) ∧ A x.1 (c 1).1 = s * (p v₂ : ℂ) := by
          intro x
          rcases Finset.mem_insert.mp x.2 with hx0 | hmap
          · refine ⟨1, ?_, ?_⟩
            · rw [hx0, ← hv₁s, hrowA v₁, one_mul]
            · rw [hx0, ← hv₂s, hrowA v₂, one_mul]
          · rcases Finset.mem_map.mp hmap with ⟨u, huL, hus⟩
            have hus' : u.succ = x.1 := hus
            refine ⟨c₀ * (p u : ℂ), ?_, ?_⟩
            · rw [← hus', ← hv₁s, hCross_eq u v₁ huL hv₁]; ring
            · rw [← hus', ← hv₂s, hCross_eq u v₂ huL hv₂]; ring
        obtain ⟨s₀, ha0, hb0⟩ := hrow_prop (r 0)
        obtain ⟨s₁, ha1, hb1⟩ := hrow_prop (r 1)
        rw [Matrix.det_fin_two]
        change A (r 0).1 (c 0).1 * A (r 1).1 (c 1).1 - A (r 0).1 (c 1).1 * A (r 1).1 (c 0).1 = 0
        rw [ha0, hb0, ha1, hb1]; ring
      omega
  -- Step 2: Now every pair `i, j ∈ P_+` has `B i.succ j.succ = A i.succ j.succ`.
  obtain ⟨t₀, ht₀⟩ := hT'_inf.nonempty
  have hdeg0 : 2 ≤ (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≠ 0 ∧ A 0 j ≠ 0).card :=
    two_le_card_offDiag_ne_zero (by omega) hConn 0
  have hPpos_ne : ∃ i₀ : Fin m, p i₀ ≠ 0 := by
    have hne : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≠ 0 ∧ A 0 j ≠ 0).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    have hj' := Finset.mem_filter.mp hj
    refine ⟨j.pred hj'.2.1, fun hp0 ↦ hj'.2.2 ?_⟩
    have := hrowA (j.pred hj'.2.1)
    rw [Fin.succ_pred j hj'.2.1, hp0, Complex.ofReal_zero] at this
    exact this
  obtain ⟨i₀, hi₀⟩ := hPpos_ne
  let d : Fin (m + 1) → ℂ :=
    Fin.cases 1 (fun i ↦ dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) i₀))
  have hd_norm : ∀ i : Fin (m + 1), ‖d i‖ = 1 := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [d]
    · simp [d, hdT_norm t₀ (hT'_sub ht₀) j, hdT_norm t₀ (hT'_sub ht₀) i₀]
  refine ⟨d, hd_norm, ?_⟩
  have hd_pos_one : ∀ i : Fin m, p i ≠ 0 → d i.succ = 1 := fun i hpi ↦ by
    change dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) i₀) = 1
    have h := hdT_entry t₀ (hT'_sub ht₀) i i₀
    rw [hPos_eq i i₀ hpi hi₀] at h
    have hmul : (1 - dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) i₀)) *
        (A i.succ i₀.succ - (t₀ : ℂ) * ((p i * p i₀ : ℝ) : ℂ)) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hT'_nz t₀ ht₀ i i₀ hpi hi₀))).symm
  have hd_pair_eq : ∀ i j : Fin m,
      d i.succ * star (d j.succ) =
        dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) j) := fun i j ↦ by
    change (dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) i₀)) *
        star (dT t₀ (hT'_sub ht₀) j * star (dT t₀ (hT'_sub ht₀) i₀)) =
      dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) j)
    rw [star_mul, star_star]
    calc
      (dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) i₀)) *
          (dT t₀ (hT'_sub ht₀) i₀ * star (dT t₀ (hT'_sub ht₀) j))
        = dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) j) *
            (dT t₀ (hT'_sub ht₀) i₀ * star (dT t₀ (hT'_sub ht₀) i₀)) := by ring
      _ = dT t₀ (hT'_sub ht₀) i * star (dT t₀ (hT'_sub ht₀) j) := by
            rw [norm_eq_one_mul_star' (hdT_norm t₀ (hT'_sub ht₀) i₀), mul_one]
  ext i j
  rw [diagonal_conj_apply']
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · change B 0 0 = 1 * A 0 0 * star 1; simp [hdiag 0]
  · change B 0 j'.succ = 1 * A 0 j'.succ * star (d j'.succ)
    rw [hrowA j', hrowB j', one_mul]
    by_cases hpj : p j' = 0
    · simp [hpj]
    · rw [hd_pos_one j' hpj, star_one, mul_one]
  · change B i'.succ 0 = d i'.succ * A i'.succ 0 * star 1
    rw [hcolA i', hcolB i', star_one, mul_one]
    by_cases hpi : p i' = 0
    · simp [hpi]
    · rw [hd_pos_one i' hpi, one_mul]
  · by_cases hpi : p i' = 0
    · have h := hdT_entry t₀ (hT'_sub ht₀) i' j'
      rw [hpi, zero_mul, Complex.ofReal_zero, mul_zero, sub_zero, sub_zero,
        ← hd_pair_eq i' j'] at h
      linear_combination h
    · by_cases hpj : p j' = 0
      · have h := hdT_entry t₀ (hT'_sub ht₀) i' j'
        rw [hpj, mul_zero, Complex.ofReal_zero, mul_zero, sub_zero, sub_zero,
          ← hd_pair_eq i' j'] at h
        linear_combination h
      · rw [hPos_eq i' j' hpi hpj, hd_pos_one i' hpi, hd_pos_one j' hpj, one_mul, star_one, mul_one]

/-- Inductive step of the complex Hermitian Loewy theorem on `Fin n` for all `n`. -/
private lemma exists_unitary_diagonal_conj_or_map_star_fin :
    ∀ (n : ℕ) (H₁ H₂ : Matrix (Fin n) (Fin n) ℂ),
      H₁.IsHermitian → H₂.IsHermitian →
      (∀ S : Finset (Fin n), H₁.principalMinor S = H₂.principalMinor S) →
      (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n - 2 → 2 ≤ (offDiagBlock H₁ S).rank) →
      ∃ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) ∧
        (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
          H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  intro n
  induction n with
  | zero =>
    intro H₁ H₂ hH₁ hH₂ hPM _
    exact hH₁.exists_unitary_diagonal_conj_or_map_star_of_card_le_three hH₂ (by simp) hPM
  | succ m ih =>
    intro H₁ H₂ hH₁ hH₂ hPM hConn
    by_cases hm3 : m + 1 ≤ 3
    · exact hH₁.exists_unitary_diagonal_conj_or_map_star_of_card_le_three hH₂
        (by simpa using hm3) hPM
    · by_cases hm4 : m = 3
      · subst hm4
        exact hH₁.exists_unitary_diagonal_conj_or_map_star_fin_four hH₂ hPM hConn
      · have hm_ge4 : 4 ≤ m := by omega
        obtain ⟨u₁, hu₁, _, hnorm₁⟩ := exists_unitary_diagonal_normalize_row_zero H₁
        obtain ⟨u₂, hu₂, _, hnorm₂⟩ := exists_unitary_diagonal_normalize_row_zero H₂
        apply lift_unitary_diagonal_conj_or_map_star hu₁ hu₂
        set A := diagonal u₁ * H₁ * (diagonal u₁)ᴴ
        set B := diagonal u₂ * H₂ * (diagonal u₂)ᴴ
        have hA : A.IsHermitian := isHermitian_diagonal_conj' hH₁ u₁
        have hB : B.IsHermitian := isHermitian_diagonal_conj' hH₂ u₂
        have hPM_AB : ∀ S : Finset (Fin (m + 1)), A.principalMinor S = B.principalMinor S :=
          fun S ↦ by
            rw [principalMinor_diagonal_unitary_conj _ hu₁,
              principalMinor_diagonal_unitary_conj _ hu₂, hPM S]
        have hConn_A : ∀ S : Finset (Fin (m + 1)),
            2 ≤ S.card → S.card ≤ m + 1 - 2 → 2 ≤ (offDiagBlock A S).rank :=
          hConn_diagonal_conj hu₁ hConn
        let p : Fin m → ℝ := fun j ↦ ‖H₁ 0 j.succ‖
        have hrowA : ∀ j : Fin m, A 0 j.succ = (p j : ℂ) :=
          fun j ↦ hnorm₁ j.succ (Fin.succ_ne_zero j)
        have hrowB : ∀ j : Fin m, B 0 j.succ = (p j : ℂ) := fun j ↦ by
          have h2 := hnorm₂ j.succ (Fin.succ_ne_zero j)
          have h1 := hrowA j
          have hn := hA.norm_entry_eq_of_principalMinor_eq hB hPM_AB (Fin.succ_ne_zero j).symm
          rw [h1, h2, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)] at hn
          rw [h2, ← hn]
        have hcolA : ∀ j : Fin m, A j.succ 0 = (p j : ℂ) := fun j ↦ by
          have h := congr_fun (congr_fun hA.eq j.succ) 0
          simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
          rw [← h, hrowA j, Complex.conj_ofReal]
        let Smat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ → ℝ → Matrix (Fin m) (Fin m) ℂ :=
          fun M t ↦ M.submatrix Fin.succ Fin.succ +
            (-(t : ℂ)) • vecMulVec (fun i ↦ (p i : ℂ)) (fun i ↦ (p i : ℂ))
        have hS_herm : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ), M.IsHermitian →
            ∀ t : ℝ, (Smat M t).IsHermitian := fun M hM t ↦ by
          ext i j
          have hMij := congr_fun (congr_fun hM.eq i.succ) j.succ
          simp only [Smat, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.submatrix_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, star_add, star_mul,
            RCLike.star_def, map_neg, Complex.conj_ofReal] at hMij ⊢
          rw [hMij]; ring
        let badCuts : Set ℝ :=
          ⋃ (L : {L : Finset (Fin m) // 2 ≤ L.card ∧ L.card ≤ m - 2}),
            {t : ℝ | (offDiagBlock (Smat A t) L.1).rank < 2}
        have hbad_fin : badCuts.Finite := Set.finite_iUnion fun L ↦
          finite_bad_t_for_cut p hrowA hcolA hConn_A L.1 L.2.1 L.2.2
        let goodT : Set ℝ := Set.univ \ badCuts
        have hgood_inf : goodT.Infinite := Set.infinite_univ.sdiff hbad_fin
        let T₁ : Set ℝ := {t ∈ goodT | ∃ d : Fin m → ℂ, (∀ i, ‖d i‖ = 1) ∧
          Smat B t = diagonal d * Smat A t * (diagonal d)ᴴ}
        let T₂ : Set ℝ := {t ∈ goodT | ∃ d : Fin m → ℂ, (∀ i, ‖d i‖ = 1) ∧
          Smat B t = diagonal d * (Smat A t).map (starRingEnd ℂ) * (diagonal d)ᴴ}
        have hcover : goodT ⊆ T₁ ∪ T₂ := by
          intro t ht
          have hConn_t : ∀ L : Finset (Fin m), 2 ≤ L.card → L.card ≤ m - 2 →
              2 ≤ (offDiagBlock (Smat A t) L).rank := by
            intro L hL1 hL2
            by_contra hlt
            push Not at hlt
            exact ht.2 (Set.mem_iUnion.mpr ⟨⟨L, hL1, hL2⟩, hlt⟩)
          have hPM_t : ∀ K : Finset (Fin m),
              (Smat A t).principalMinor K = (Smat B t).principalMinor K :=
            fun K ↦ principalMinor_rankOne_perturb_eq hA hB hPM_AB p hrowA hrowB t K
          rcases ih (Smat A t) (Smat B t) (hS_herm A hA t) (hS_herm B hB t) hPM_t hConn_t with
            ⟨d, hd, hEq | hEq⟩
          · exact Or.inl ⟨ht, d, hd, hEq⟩
          · exact Or.inr ⟨ht, d, hd, hEq⟩
        have hU_inf : (T₁ ∪ T₂).Infinite := hgood_inf.mono hcover
        rcases Set.infinite_union.mp hU_inf with hT₁_inf | hT₂_inf
        · obtain ⟨d, hd, hEq⟩ := loewy_step_from_infinite_conj hm_ge4 hA hB hPM_AB hConn_A
            p hrowA hrowB T₁ hT₁_inf fun t ht ↦ ht.2
          exact ⟨d, hd, Or.inl hEq⟩
        · set A' := A.map (starRingEnd ℂ)
          have hA' : A'.IsHermitian := isHermitian_map_conj' hA
          have hPM_A'B : ∀ S : Finset (Fin (m + 1)), A'.principalMinor S = B.principalMinor S :=
            fun S ↦ (hA.principalMinor_map_conj S).trans (hPM_AB S)
          have hConn_A' : ∀ S : Finset (Fin (m + 1)),
              2 ≤ S.card → S.card ≤ m + 1 - 2 → 2 ≤ (offDiagBlock A' S).rank := by
            intro S hS1 hS2
            have hconnS := hConn_A S hS1 hS2
            by_contra hlt
            push Not at hlt
            have hle1 : (offDiagBlock A' S).rank ≤ 1 := Nat.lt_succ_iff.mp hlt
            have hle1_A : (offDiagBlock A S).rank ≤ 1 := by
              rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero] at hle1 ⊢
              intro r c
              have h0 := hle1 r c
              have hmap : (offDiagBlock A' S).submatrix r c =
                  ((offDiagBlock A S).submatrix r c).map (starRingEnd ℂ) := by
                ext x y; rfl
              rw [hmap] at h0
              have hdet_map : (((offDiagBlock A S).submatrix r c).map (starRingEnd ℂ)).det =
                  (starRingEnd ℂ) ((offDiagBlock A S).submatrix r c).det :=
                (RingHom.map_det (starRingEnd ℂ) ((offDiagBlock A S).submatrix r c)).symm
              rw [hdet_map] at h0
              exact (map_eq_zero (starRingEnd ℂ)).mp h0
            omega
          have hrowA' : ∀ j : Fin m, A' 0 j.succ = (p j : ℂ) := fun j ↦ by
            simp [A', Matrix.map_apply, hrowA j]
          have hS_conj : ∀ t : ℝ, Smat A' t = (Smat A t).map (starRingEnd ℂ) := fun t ↦ by
            ext i j
            simp [A', Smat, Matrix.map_apply, Matrix.vecMulVec_apply]
          obtain ⟨d, hd, hEq⟩ := loewy_step_from_infinite_conj hm_ge4 hA' hB hPM_A'B hConn_A'
            p hrowA' hrowB T₂ hT₂_inf fun t ht ↦ by
            change ∃ d, (∀ i, ‖d i‖ = 1) ∧ Smat B t = diagonal d * Smat A' t * (diagonal d)ᴴ
            rw [hS_conj t]; exact ht.2
          exact ⟨d, hd, Or.inr hEq⟩

/-- **Complex Hermitian Loewy Rigidity Theorem (Loewy 1986).** Let `H₁, H₂ : Matrix ι ι ℂ` be
Hermitian matrices on a finite index set `ι` with identical principal minors of all orders. If
`H₁` is `3`-connected—that is, every bipartition `S ⊆ Finset.univ` with
`2 ≤ S.card ≤ Fintype.card ι - 2` has off-diagonal block `H₁[S, Sᶜ]` of rank at least `2`—then
there exists a unit-modulus diagonal `d : ι → ℂ` (`∀ i, ‖d i‖ = 1`) such that either
`H₂ = diagonal d * H₁ * (diagonal d)ᴴ` or
`H₂ = diagonal d * H₁.map (starRingEnd ℂ) * (diagonal d)ᴴ`.
Note that the `3`-connectivity condition is vacuously satisfied whenever `Fintype.card ι ≤ 3`. -/
theorem IsHermitian.exists_unitary_diagonal_conj_or_map_star_of_principalMinor_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hPM : ∀ S : Finset ι, H₁.principalMinor S = H₂.principalMinor S)
    (hConn : ∀ S : Finset ι, 2 ≤ S.card → S.card ≤ Fintype.card ι - 2 →
      2 ≤ (offDiagBlock H₁ S).rank) :
    ∃ d : ι → ℂ, (∀ i, ‖d i‖ = 1) ∧
      (H₂ = diagonal d * H₁ * (diagonal d)ᴴ ∨
        H₂ = diagonal d * (H₁.map (starRingEnd ℂ)) * (diagonal d)ᴴ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let A₁ := H₁.submatrix e e
  let A₂ := H₂.submatrix e e
  have hA₁ : A₁.IsHermitian := by
    ext i j
    simpa [A₁, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₁.eq (e i)) (e j)
  have hA₂ : A₂.IsHermitian := by
    ext i j
    simpa [A₂, Matrix.conjTranspose_apply] using congr_fun (congr_fun hH₂.eq (e i)) (e j)
  have hPM' : ∀ S : Finset (Fin (Fintype.card ι)), A₁.principalMinor S = A₂.principalMinor S := by
    intro S
    change (H₁.submatrix e.toEmbedding e.toEmbedding).principalMinor S =
      (H₂.submatrix e.toEmbedding e.toEmbedding).principalMinor S
    rw [Matrix.principalMinor_submatrix H₁ e.toEmbedding S,
      Matrix.principalMinor_submatrix H₂ e.toEmbedding S, hPM]
  have hConn' : ∀ S : Finset (Fin (Fintype.card ι)),
      2 ≤ S.card → S.card ≤ Fintype.card ι - 2 → 2 ≤ (offDiagBlock A₁ S).rank := by
    intro S hS1 hS2
    let T : Finset ι := S.map e.toEmbedding
    have hTcard : T.card = S.card := Finset.card_map _
    have hrankT := hConn T (by omega) (by omega)
    let e1 : S ≃ T := S.equivMap e.toEmbedding
    let e2 : (Sᶜ : Finset (Fin (Fintype.card ι))) ≃ (Tᶜ : Finset ι) :=
      { toFun := fun x ↦ ⟨e x.1, by
          rw [Finset.mem_compl]
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩
          have := e.injective hyx
          subst this
          exact Finset.mem_compl.mp x.2 hy⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          rw [Finset.mem_compl]
          intro hmem
          exact Finset.mem_compl.mp y.2 (Finset.mem_map.mpr ⟨e.symm y.1, hmem, by simp⟩)⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun y ↦ Subtype.ext (by simp) }
    have hsub : offDiagBlock A₁ S = (offDiagBlock H₁ T).submatrix e1 e2 := by ext x y; rfl
    rw [hsub, Matrix.rank_submatrix]
    exact hrankT
  rcases exists_unitary_diagonal_conj_or_map_star_fin (Fintype.card ι) A₁ A₂ hA₁ hA₂ hPM' hConn'
    with ⟨d, hd, hEq | hEq⟩
  · refine ⟨d ∘ e.symm, fun i ↦ hd (e.symm i), Or.inl ?_⟩
    ext i j
    have hij := congr_fun (congr_fun hEq (e.symm i)) (e.symm j)
    simpa [A₁, A₂, diagonal_conj_apply'] using hij
  · refine ⟨d ∘ e.symm, fun i ↦ hd (e.symm i), Or.inr ?_⟩
    ext i j
    have hij := congr_fun (congr_fun hEq (e.symm i)) (e.symm j)
    simpa [A₁, A₂, diagonal_conj_apply', Matrix.map_apply] using hij

end LoewyInduction

/-! ### Sharpness witnesses for the complex Hermitian Loewy theorem -/

section LoewySharpnessWitnesses

private lemma three_cycle_diagonal_unitary_conj (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (H : Matrix (Fin 3) (Fin 3) ℂ) :
    (diagonal d * H * (diagonal d)ᴴ) 0 1 *
      (diagonal d * H * (diagonal d)ᴴ) 1 2 *
      (diagonal d * H * (diagonal d)ᴴ) 2 0 =
    H 0 1 * H 1 2 * H 2 0 := by
  have h0 : d 0 * star (d 0) = 1 := norm_eq_one_mul_star' (hd 0)
  have h1 : d 1 * star (d 1) = 1 := norm_eq_one_mul_star' (hd 1)
  have h2 : d 2 * star (d 2) = 1 := norm_eq_one_mul_star' (hd 2)
  simp only [diagonal_conj_apply']
  calc d 0 * H 0 1 * star (d 1) * (d 1 * H 1 2 * star (d 2)) * (d 2 * H 2 0 * star (d 0))
      = (d 0 * star (d 0)) * (d 1 * star (d 1)) * (d 2 * star (d 2)) *
          (H 0 1 * H 1 2 * H 2 0) := by ring
    _ = H 0 1 * H 1 2 * H 2 0 := by rw [h0, h1, h2]; ring

/-- Entrywise conjugation cannot be omitted from the complex Hermitian Loewy theorem: for the
Hermitian matrix `H` on `Fin 3` with off-diagonal entries `H 0 1 = 1`, `H 1 2 = 1`,
`H 0 2 = Complex.I`, `H` and `H.map (starRingEnd ℂ)` have identical principal minors of all
orders, yet `H.map (starRingEnd ℂ)` is not diagonally unitarily conjugate to `H` (since their
`3`-cycle products are `i` and `-i`). -/
theorem hermitian_loewy_fin_three_conj_necessary_witness :
    ∃ H : Matrix (Fin 3) (Fin 3) ℂ,
      H.IsHermitian ∧
      (∀ S : Finset (Fin 3), H.principalMinor S = (H.map (starRingEnd ℂ)).principalMinor S) ∧
      ¬ ∃ d : Fin 3 → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H.map (starRingEnd ℂ) = diagonal d * H * (diagonal d)ᴴ := by
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    !![0, 1, Complex.I; 1, 0, 1; -Complex.I, 1, 0]
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply]
  refine ⟨H, hH, fun S ↦ (hH.principalMinor_map_conj S).symm, ?_⟩
  rintro ⟨d, hd, hEq⟩
  have hcyc := three_cycle_diagonal_unitary_conj d hd H
  rw [← hEq] at hcyc
  have hL : (H.map (starRingEnd ℂ)) 0 1 * (H.map (starRingEnd ℂ)) 1 2 *
      (H.map (starRingEnd ℂ)) 2 0 = Complex.I := by
    simp [H, Matrix.map_apply]
  have hR : H 0 1 * H 1 2 * H 2 0 = -Complex.I := by
    simp [H]
  rw [hL, hR] at hcyc
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hcyc
  have : Complex.I = 0 := (mul_eq_zero.mp h2I).resolve_left two_ne_zero
  exact Complex.I_ne_zero this

/-- Sharpness of `3`-connectivity in the complex Hermitian Loewy theorem: there exist two
`4 × 4` Hermitian matrices `H₁, H₂` with identical principal minors of all orders (whose
`(2, 2)` cut `{0, 1}` has off-diagonal rank `1`) such that `H₂` is neither diagonally unitarily
conjugate to `H₁` nor to `H₁.map (starRingEnd ℂ)`. -/
theorem hermitian_loewy_fin_four_reducible_sharpness_witness :
    ∃ H₁ H₂ : Matrix (Fin 4) (Fin 4) ℂ,
      H₁.IsHermitian ∧ H₂.IsHermitian ∧
      (∀ S : Finset (Fin 4), H₁.principalMinor S = H₂.principalMinor S) ∧
      (¬ ∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧ H₂ = diagonal d * H₁ * (diagonal d)ᴴ) ∧
      (¬ ∃ d : Fin 4 → ℂ, (∀ i, ‖d i‖ = 1) ∧
        H₂ = diagonal d * H₁.map (starRingEnd ℂ) * (diagonal d)ᴴ) := by
  let A₁ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, 1, 1, 1;
       1, 0, Complex.I, Complex.I;
       1, -Complex.I, 0, Complex.I;
       1, -Complex.I, -Complex.I, 0]
  let A₂ : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, 1, 1, 1;
       1, 0, Complex.I, Complex.I;
       1, -Complex.I, 0, -Complex.I;
       1, -Complex.I, Complex.I, 0]
  have hA₁ : A₁.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, Matrix.conjTranspose_apply]
  have hA₂ : A₂.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.conjTranspose_apply]
  have hdet3_eq : ∀ (a b c : Fin 4), a < b → b < c →
      (A₁.submatrix ![a, b, c] ![a, b, c]).det =
        (A₂.submatrix ![a, b, c] ![a, b, c]).det := by
    intro a b c hab hbc
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first | contradiction | simp [A₁, A₂]
  have hdet4 : A₁.det = A₂.det := by
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      one_mul, neg_one_sq, Fin.succAbove_zero]
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
      Fin.val_one, Fin.val_two, hv3]
    simp [A₁, A₂]; ring
  have hPM : ∀ S : Finset (Fin 4), A₁.principalMinor S = A₂.principalMinor S := by
    intro S
    by_cases h4 : S.card = 4
    · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h4)
      subst hSu
      let eu : Fin 4 ≃ (Finset.univ : Finset (Fin 4)) :=
        { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
        ← Matrix.det_submatrix_equiv_self eu, ← Matrix.det_submatrix_equiv_self eu]
      exact hdet4
    · by_cases h3 : S.card = 3
      · let emb : Fin 3 ↪o Fin 4 := S.orderEmbOfFin h3
        let eS : Fin 3 ≃ S := (S.orderIsoOfFin h3).toEquiv
        rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
          ← Matrix.det_submatrix_equiv_self eS, ← Matrix.det_submatrix_equiv_self eS]
        have hsub : ∀ M : Matrix (Fin 4) (Fin 4) ℂ,
            (M.submatrix (Subtype.val : S → Fin 4) Subtype.val).submatrix eS eS =
              M.submatrix ![emb 0, emb 1, emb 2] ![emb 0, emb 1, emb 2] := fun M ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hsub A₁, hsub A₂]
        exact hdet3_eq (emb 0) (emb 1) (emb 2) (emb.strictMono (by decide))
          (emb.strictMono (by decide))
      · by_cases h2 : S.card = 2
        · let eS : Fin 2 ≃ S := (Fintype.equivFinOfCardEq (by simpa using h2)).symm
          rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
            ← Matrix.det_submatrix_equiv_self eS, ← Matrix.det_submatrix_equiv_self eS,
            Matrix.det_fin_two, Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply]
          have h01 : (eS 0).1 ≠ (eS 1).1 :=
            fun h ↦ absurd (eS.injective (Subtype.ext h)) (by decide)
          generalize (eS 0).1 = a at h01 ⊢
          generalize (eS 1).1 = b at h01 ⊢
          fin_cases a <;> fin_cases b <;> simp_all [A₁, A₂]
        · by_cases h1 : S.card = 1
          · let eS : Fin 1 ≃ S := (Fintype.equivFinOfCardEq (by simpa using h1)).symm
            rw [Matrix.principalMinor_def, Matrix.principalMinor_def,
              ← Matrix.det_submatrix_equiv_self eS, ← Matrix.det_submatrix_equiv_self eS,
              Matrix.det_fin_one, Matrix.det_fin_one]
            simp only [Matrix.submatrix_apply]
            generalize (eS 0).1 = a
            fin_cases a <;> simp [A₁, A₂]
          · have h0 : S.card = 0 := by
              have hle : S.card ≤ 4 := by
                simpa using Finset.card_le_univ S
              omega
            have hSe : S = ∅ := Finset.card_eq_zero.mp h0
            subst hSe
            simp [Matrix.principalMinor_def]
  have hcyc : ∀ (d : Fin 4 → ℂ), (∀ i, ‖d i‖ = 1) → ∀ (M : Matrix (Fin 4) (Fin 4) ℂ)
      (i j k : Fin 4),
      (diagonal d * M * (diagonal d)ᴴ) i j * (diagonal d * M * (diagonal d)ᴴ) j k *
        (diagonal d * M * (diagonal d)ᴴ) k i = M i j * M j k * M k i := by
    intro d hd M i j k
    have hi := norm_eq_one_mul_star' (hd i)
    have hj := norm_eq_one_mul_star' (hd j)
    have hk := norm_eq_one_mul_star' (hd k)
    simp only [diagonal_conj_apply']
    calc d i * M i j * star (d j) * (d j * M j k * star (d k)) * (d k * M k i * star (d i))
        = (d i * star (d i)) * (d j * star (d j)) * (d k * star (d k)) *
            (M i j * M j k * M k i) := by ring
      _ = M i j * M j k * M k i := by rw [hi, hj, hk]; ring
  refine ⟨A₁, A₂, hA₁, hA₂, hPM, ?_, ?_⟩
  · rintro ⟨d, hd, hEq⟩
    have hc := hcyc d hd A₁ 0 2 3
    rw [← hEq] at hc
    have hL : A₂ 0 2 * A₂ 2 3 * A₂ 3 0 = -Complex.I := by simp [A₂]
    have hR : A₁ 0 2 * A₁ 2 3 * A₁ 3 0 = Complex.I := by simp [A₁]
    rw [hL, hR] at hc
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hc
    exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)
  · rintro ⟨d, hd, hEq⟩
    have hc := hcyc d hd (A₁.map (starRingEnd ℂ)) 0 1 2
    rw [← hEq] at hc
    have hL : A₂ 0 1 * A₂ 1 2 * A₂ 2 0 = Complex.I := by simp [A₂]
    have hR : (A₁.map (starRingEnd ℂ)) 0 1 * (A₁.map (starRingEnd ℂ)) 1 2 *
        (A₁.map (starRingEnd ℂ)) 2 0 = -Complex.I := by simp [A₁, Matrix.map_apply]
    rw [hL, hR] at hc
    have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination hc
    exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

end LoewySharpnessWitnesses

end Matrix
