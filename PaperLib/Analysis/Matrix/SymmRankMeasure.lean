module

public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Haar Measure Zero for Low-Rank Symmetric Matrices and Subspace Perturbations

This module establishes the principal-submatrix Schur-complement parametrization of low-rank
symmetric matrices and proves that low-rank symmetric matrices enlarged by a low-dimensional linear
subspace have additive Haar measure zero.

## Main declarations

- `Matrix.IsSymm.exists_submatrix_isUnit_of_rank_eq`,
  `Matrix.eq_schurComplement_of_submatrix_isUnit`,
  `Matrix.IsSymm.eq_schurComplement_of_submatrix_isUnit`.
- `Matrix.SymmFrobenius.schurLift`, `Matrix.SymmFrobenius.rank_toMatrix_schurLift_eq`,
  `Matrix.SymmFrobenius.isOpen_isUnit_schurDomain`,
  `Matrix.SymmFrobenius.differentiableOn_schurLift`,
  `Matrix.SymmFrobenius.finrank_symmFrobenius`,
  `Matrix.SymmFrobenius.finrank_schurLift_domain`.
- `Matrix.SymmFrobenius.volume_rank_le_add_submodule_eq_zero`,
  `Matrix.SymmFrobenius.volume_rank_le_add_range_eq_zero`.
- Non-vacuity and sharpness witnesses on `Fin 2`:
  `Matrix.SymmFrobenius.addHaar_rank_le_one_fin_two_eq_zero`,
  `Matrix.SymmFrobenius.finrank_span_one_fin_two`,
  `Matrix.SymmFrobenius.exists_rank_le_one_sub_smul_one_fin_two`,
  `Matrix.SymmFrobenius.setOf_rank_le_one_add_span_one_fin_two_eq_univ`,
  `Matrix.SymmFrobenius.addHaar_rank_le_one_add_span_one_fin_two_ne_zero`.
-/

public section

namespace Matrix

section PrincipalSchur

variable {K : Type*} [Field K] {n : ℕ}

private lemma isUnit_of_rank_eq_card {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α K} (hB : B.rank = Fintype.card α) : IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hnot : ¬ Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit]
    intro hu
    exact ((Matrix.isUnit_iff_isUnit_det B).mp hu).ne_zero hdet
  exact hnot ((B.rank_eq_card_iff_mulVec_injective).mp hB)

private lemma exists_left_factor_of_submatrix_rank_eq {A : Matrix (Fin n) (Fin n) K}
    {I : Finset (Fin n)}
    (hR : (A.submatrix (fun i : I ↦ (i : Fin n)) id).rank = A.rank) :
    ∃ L : Matrix (Fin n) I K,
      A = L * A.submatrix (fun i : I ↦ (i : Fin n)) id := by
  let R : Matrix I (Fin n) K := A.submatrix (fun i : I ↦ (i : Fin n)) id
  have hspan_eq : Submodule.span K (Set.range R.row) = Submodule.span K (Set.range A.row) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(i : Fin n), rfl⟩
    · rw [← R.rank_eq_finrank_span_row, ← A.rank_eq_finrank_span_row, hR]
  have hrow : ∀ k : Fin n, ∃ l : I → K, A.row k = ∑ p : I, l p • R.row p := by
    intro k
    have hk : A.row k ∈ Submodule.span K (Set.range R.row) := by
      rw [hspan_eq]
      exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hk
    exact ⟨l, hl.symm⟩
  choose L hL using hrow
  refine ⟨Matrix.of L, ?_⟩
  ext k j
  simpa [Matrix.mul_apply, R] using congrFun (hL k) j

/-- Every symmetric matrix of rank `s` over a field has an invertible `s × s` principal
submatrix. -/
theorem IsSymm.exists_submatrix_isUnit_of_rank_eq {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) {s : ℕ} (hrank : A.rank = s) :
    ∃ I : Finset (Fin n), I.card = s ∧
      IsUnit (A.submatrix (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n))) := by
  obtain ⟨r, c, hrc⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hrank.symm)
  let I : Finset (Fin n) := Finset.univ.map r
  have hcard : I.card = s := by simp [I]
  let f : Fin s → I := fun i ↦ ⟨r i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ r.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact ⟨i, Subtype.ext hi⟩
  let e : Fin s ≃ I := Equiv.ofBijective f hf_bij
  let R : Matrix I (Fin n) K := A.submatrix (fun i : I ↦ (i : Fin n)) id
  have hR_rows : LinearIndependent K R.row := by
    have hsub_rows : LinearIndependent K (A.submatrix r c).row :=
      Matrix.linearIndependent_rows_of_det_ne_zero hrc
    have hcomp : (A.submatrix r c).row =
        fun i ↦ LinearMap.funLeft K K c (R.row (e i)) := by
      ext i j
      rfl
    rw [hcomp] at hsub_rows
    have hRe : LinearIndependent K (fun i : Fin s ↦ R.row (e i)) :=
      LinearIndependent.of_comp (LinearMap.funLeft K K c) hsub_rows
    exact (linearIndependent_equiv e).mp hRe
  have hR_rank : R.rank = I.card := by
    simpa [Fintype.card_coe] using hR_rows.rank_matrix
  obtain ⟨L, hALR⟩ := exists_left_factor_of_submatrix_rank_eq (by rw [hR_rank, hcard, hrank])
  let B : Matrix I I K := A.submatrix (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n))
  have hRT_eq : Rᵀ = L * B := by
    ext k q
    have h1 : Rᵀ k q = A k (q : Fin n) := by
      rw [Matrix.transpose_apply]
      exact hA.apply k (q : Fin n)
    have h2 : (L * B) k q = (L * R) k (q : Fin n) := by
      simp [Matrix.mul_apply, B, R]
    rw [h1, hALR, h2]
  have hB_rank : B.rank = Fintype.card I := by
    refine le_antisymm B.rank_le_card_width ?_
    calc Fintype.card I = I.card := Fintype.card_coe I
      _ = R.rank := hR_rank.symm
      _ = Rᵀ.rank := (Matrix.rank_transpose R).symm
      _ = (L * B).rank := by rw [hRT_eq]
      _ ≤ B.rank := Matrix.rank_mul_le_right L B
  exact ⟨I, hcard, isUnit_of_rank_eq_card hB_rank⟩

/-- General Schur-complement reconstruction off `I × I`: if `A.rank ≤ I.card` and the principal
submatrix `A_{II}` is invertible, then for all `i ∉ I` and `j ∉ I`,
`A i j = ∑ p : I, ∑ q : I, A i p * (A_{II}⁻¹ p q) * A q j`. -/
theorem eq_schurComplement_of_submatrix_isUnit {A : Matrix (Fin n) (Fin n) K} {I : Finset (Fin n)}
    (hrank : A.rank ≤ I.card)
    (hI : IsUnit (A.submatrix (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n))))
    {i j : Fin n} (hi : i ∉ I) (hj : j ∉ I) :
    A i j =
      ∑ p : I, ∑ q : I,
        A i (p : Fin n) *
          ((A.submatrix (fun a : I ↦ (a : Fin n)) (fun b : I ↦ (b : Fin n)))⁻¹ p q) *
          A (q : Fin n) j := by
  let B : Matrix I I K := A.submatrix (fun a : I ↦ (a : Fin n)) (fun b : I ↦ (b : Fin n))
  let r0 : I ⊕ Unit → Fin n := Sum.elim (fun a : I ↦ (a : Fin n)) (fun _ ↦ i)
  let c0 : I ⊕ Unit → Fin n := Sum.elim (fun a : I ↦ (a : Fin n)) (fun _ ↦ j)
  have hr0_inj : Function.Injective r0 := by
    rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · dsimp [r0] at h; exact False.elim (hi (h ▸ a.2))
    · dsimp [r0] at h; exact False.elim (hi (h.symm ▸ b.2))
    · rfl
  have hc0_inj : Function.Injective c0 := by
    rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · dsimp [c0] at h; exact False.elim (hj (h ▸ a.2))
    · dsimp [c0] at h; exact False.elim (hj (h.symm ▸ b.2))
    · rfl
  have hdet0 : (A.submatrix r0 c0).det = 0 := by
    let e' : I ⊕ Unit ≃ Fin (I.card + 1) :=
      Fintype.equivOfCardEq (by simp)
    have hminor :=
      (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hrank)
        ⟨r0 ∘ e'.symm, hr0_inj.comp e'.symm.injective⟩
        ⟨c0 ∘ e'.symm, hc0_inj.comp e'.symm.injective⟩
    change (A.submatrix (r0 ∘ e'.symm) (c0 ∘ e'.symm)).det = 0 at hminor
    have hsub : A.submatrix (r0 ∘ e'.symm) (c0 ∘ e'.symm) =
        (A.submatrix r0 c0).submatrix e'.symm e'.symm := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self] at hminor
    exact hminor
  let uCol : Matrix I Unit K := Matrix.of fun p _ ↦ A (p : Fin n) j
  let vRow : Matrix Unit I K := Matrix.of fun _ q ↦ A i (q : Fin n)
  let dBlk : Matrix Unit Unit K := Matrix.of fun _ _ ↦ A i j
  have hblocks : A.submatrix r0 c0 = Matrix.fromBlocks B uCol vRow dBlk := by
    ext (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) <;> rfl
  rw [hblocks] at hdet0
  let _ : Invertible B := hI.nonempty_invertible.some
  have hschur : (Matrix.fromBlocks B uCol vRow dBlk).det =
      B.det * (dBlk - vRow * ⅟B * uCol).det :=
    Matrix.det_fromBlocks₁₁ B uCol vRow dBlk
  rw [hschur] at hdet0
  have hBdet : B.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B).mp hI).ne_zero
  have hSdet : (dBlk - vRow * ⅟B * uCol).det = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left hBdet
  have hS00 : (dBlk - vRow * B⁻¹ * uCol) () () = 0 := by
    rw [invOf_eq_nonsing_inv] at hSdet
    simpa [Matrix.det_unique] using hSdet
  have hcalc : (vRow * B⁻¹ * uCol) () () =
      ∑ p : I, ∑ q : I, A i (p : Fin n) * (B⁻¹ p q) * A (q : Fin n) j := by
    simp only [Matrix.mul_apply, vRow, uCol, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [Matrix.sub_apply, hcalc, sub_eq_zero] at hS00
  exact hS00

/-- Symmetric Schur-complement reconstruction: if `A` is symmetric with `A.rank ≤ I.card` and
invertible principal submatrix `A_{II}`, then every entry of `A` is recovered by the Schur
formula `A i j = ∑ p : I, ∑ q : I, A i p * (A_{II}⁻¹ p q) * A q j`. -/
theorem IsSymm.eq_schurComplement_of_submatrix_isUnit {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) {I : Finset (Fin n)} (hrank : A.rank ≤ I.card)
    (hI : IsUnit (A.submatrix (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n))))
    (i j : Fin n) :
    A i j =
      ∑ p : I, ∑ q : I,
        A i (p : Fin n) *
          ((A.submatrix (fun a : I ↦ (a : Fin n)) (fun b : I ↦ (b : Fin n)))⁻¹ p q) *
          A (q : Fin n) j := by
  let B : Matrix I I K := A.submatrix (fun a : I ↦ (a : Fin n)) (fun b : I ↦ (b : Fin n))
  let R : Matrix I (Fin n) K := A.submatrix (fun a : I ↦ (a : Fin n)) id
  have hB_rank : B.rank = I.card := by
    simpa [Fintype.card_coe] using Matrix.rank_of_isUnit B hI
  have hR_rank : R.rank = I.card := by
    refine le_antisymm (by simpa [Fintype.card_coe] using R.rank_le_card_height) ?_
    have hle : B.rank ≤ R.rank := Matrix.rank_submatrix_le R id (fun b : I ↦ (b : Fin n))
    omega
  have hA_rank : A.rank = I.card := by
    have hle : B.rank ≤ A.rank := Matrix.rank_submatrix_le A _ _
    omega
  obtain ⟨L, hALR⟩ := exists_left_factor_of_submatrix_rank_eq (hR_rank.trans hA_rank.symm)
  have hRT_eq : Rᵀ = L * B := by
    ext k q
    have h1 : Rᵀ k q = A k (q : Fin n) := by
      rw [Matrix.transpose_apply]
      exact hA.apply k (q : Fin n)
    have h2 : (L * B) k q = (L * R) k (q : Fin n) := by
      simp [Matrix.mul_apply, B, R]
    rw [h1, hALR, h2]
  have hL_eq : L = Rᵀ * B⁻¹ := by
    have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hI
    calc L = L * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
      _ = (L * B) * B⁻¹ := (Matrix.mul_assoc L B B⁻¹).symm
      _ = Rᵀ * B⁻¹ := by rw [hRT_eq]
  have hA_recon : A = Rᵀ * B⁻¹ * R := by
    calc A = L * R := hALR
      _ = (Rᵀ * B⁻¹) * R := by rw [hL_eq]
  have hij := congrFun (congrFun hA_recon i) j
  rw [hij]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [R, B, Matrix.submatrix_apply, id_eq]
  rw [hA.apply i (p : Fin n)]

end PrincipalSchur

namespace SymmFrobenius

section SchurParam

variable {n : ℕ}

/-- Smooth Schur-complement lift reconstructing a symmetric `n × n` matrix from its invertible
principal block `B` on `I × I` and its off-diagonal border `C` on `I × Iᶜ`. -/
@[expose] noncomputable def schurLift (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) : SymmFrobenius (Fin n) :=
  ofIsSymm
    ((Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C)).submatrix
      (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm)
    (show ((Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C)).submatrix
        (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm).IsSymm by
      rw [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
        B.transpose_toMatrix, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, B.transpose_toMatrix,
        Matrix.transpose_transpose, Matrix.mul_assoc])

/-- Definitional formula for `Matrix.SymmFrobenius.schurLift`. -/
lemma schurLift_def (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) :
    schurLift I B C =
      ofIsSymm
        ((Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C)).submatrix
          (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm)
        (show ((Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C)).submatrix
            (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm).IsSymm by
          rw [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
            B.transpose_toMatrix, Matrix.transpose_transpose, Matrix.transpose_mul,
            Matrix.transpose_mul, Matrix.transpose_nonsing_inv, B.transpose_toMatrix,
            Matrix.transpose_transpose, Matrix.mul_assoc]) := rfl

/-- Underlying matrix of `Matrix.SymmFrobenius.schurLift I B C`. -/
@[simp, grind =] lemma toMatrix_schurLift (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) :
    (schurLift I B C).toMatrix =
      (Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C)).submatrix
        (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm := rfl

@[simp, grind =] lemma toMatrix_schurLift_mem_mem (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) {i j : Fin n} (hi : i ∈ I) (hj : j ∈ I) :
    (schurLift I B C).toMatrix i j = B.toMatrix ⟨i, hi⟩ ⟨j, hj⟩ := by simp [hi, hj]

@[simp, grind =] lemma toMatrix_schurLift_mem_notMem (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) {i j : Fin n} (hi : i ∈ I) (hj : j ∉ I) :
    (schurLift I B C).toMatrix i j = C ⟨i, hi⟩ ⟨j, hj⟩ := by simp [hi, hj]

@[simp, grind =] lemma toMatrix_schurLift_notMem_mem (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) {i j : Fin n} (hi : i ∉ I) (hj : j ∈ I) :
    (schurLift I B C).toMatrix i j = C ⟨j, hj⟩ ⟨i, hi⟩ := by simp [hi, hj]

@[simp, grind =] lemma toMatrix_schurLift_notMem_notMem (I : Finset (Fin n)) (B : SymmFrobenius I)
    (C : Matrix I {j : Fin n // j ∉ I} ℝ) {i j : Fin n} (hi : i ∉ I) (hj : j ∉ I) :
    (schurLift I B C).toMatrix i j =
      (Cᵀ * B.toMatrix⁻¹ * C) ⟨i, hi⟩ ⟨j, hj⟩ := by simp [hi, hj]

/-- When `B.toMatrix` is invertible, `schurLift I B C` has exact rank `I.card`. -/
theorem rank_toMatrix_schurLift_eq {I : Finset (Fin n)} {B : SymmFrobenius I}
    (hB : IsUnit B.toMatrix) (C : Matrix I {j : Fin n // j ∉ I} ℝ) :
    (schurLift I B C).toMatrix.rank = I.card := by
  have hle : (schurLift I B C).toMatrix.rank ≤ I.card := by
    let L : Matrix (I ⊕ {j : Fin n // j ∉ I}) I ℝ :=
      fun r c ↦ match r with | Sum.inl a => B.toMatrix a c | Sum.inr a => Cᵀ a c
    let R : Matrix I (I ⊕ {j : Fin n // j ∉ I}) ℝ :=
      fun r c ↦ match c with
        | Sum.inl b => (1 : Matrix I I ℝ) r b
        | Sum.inr b => (B.toMatrix⁻¹ * C) r b
    have hfac : Matrix.fromBlocks B.toMatrix C Cᵀ (Cᵀ * B.toMatrix⁻¹ * C) = L * R := by
      have hBdet : IsUnit B.toMatrix.det := (Matrix.isUnit_iff_isUnit_det B.toMatrix).mp hB
      have hmul : B.toMatrix * (B.toMatrix⁻¹ * C) = C := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B.toMatrix hBdet, Matrix.one_mul]
      ext x y
      rw [Matrix.mul_apply]
      dsimp only [L, R]
      rcases x with a | a <;> rcases y with b | b
      · simp [Matrix.one_apply]
      · simpa [Matrix.mul_apply] using (congrFun (congrFun hmul a) b).symm
      · simp [Matrix.one_apply]
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
    rw [toMatrix_schurLift, Matrix.rank_submatrix, hfac]
    exact (Matrix.rank_mul_le_left L R).trans
      (by simpa [Fintype.card_coe] using L.rank_le_card_width)
  have hge : I.card ≤ (schurLift I B C).toMatrix.rank := by
    have hsub : B.toMatrix =
        (schurLift I B C).toMatrix.submatrix
          (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n)) := by
      ext i j
      exact (toMatrix_schurLift_mem_mem I B C i.2 j.2).symm
    have hBrank : B.toMatrix.rank = I.card := by
      simpa [Fintype.card_coe] using Matrix.rank_of_isUnit B.toMatrix hB
    rw [← hBrank, hsub]
    exact Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

private noncomputable def symmProjLM :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] SymmFrobenius (Fin n) where
  toFun M := ofIsSymm ((1 / 2 : ℝ) • (M + Mᵀ)) (show ((1 / 2 : ℝ) • (M + Mᵀ)).IsSymm by
    ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring)
  map_add' M N := by
    rw [← ofIsSymm_add]; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
  map_smul' r M := by
    simp only [RingHom.id_apply]; rw [← ofIsSymm_smul]; congr 1; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

private noncomputable def schurLiftB (I : Finset (Fin n)) :
    SymmFrobenius I →ₗ[ℝ] SymmFrobenius (Fin n) where
  toFun B := ofIsSymm
    ((Matrix.fromBlocks B.toMatrix 0 0 0).submatrix
      (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm)
    (show ((Matrix.fromBlocks B.toMatrix 0 0 0).submatrix
        (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm).IsSymm by
      simp only [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
        B.transpose_toMatrix, Matrix.transpose_zero])
  map_add' B₁ B₂ := by
    rw [← ofIsSymm_add]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, toMatrix.map_add, Matrix.add_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp
  map_smul' r B := by
    simp only [RingHom.id_apply]; rw [← ofIsSymm_smul]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, map_smul, Matrix.smul_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp

private noncomputable def schurLiftC (I : Finset (Fin n)) :
    Matrix I {j : Fin n // j ∉ I} ℝ →ₗ[ℝ] SymmFrobenius (Fin n) where
  toFun C := ofIsSymm
    ((Matrix.fromBlocks 0 C Cᵀ 0).submatrix
      (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm)
    (show ((Matrix.fromBlocks 0 C Cᵀ 0).submatrix
        (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm).IsSymm by
      simp only [Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.transpose_transpose])
  map_add' C₁ C₂ := by
    rw [← ofIsSymm_add]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, Matrix.add_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp
  map_smul' r C := by
    simp only [RingHom.id_apply]; rw [← ofIsSymm_smul]; congr 1; ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp

private noncomputable def schurLiftD (I : Finset (Fin n)) :
    Matrix {j : Fin n // j ∉ I} {j : Fin n // j ∉ I} ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun D := (Matrix.fromBlocks 0 0 0 D).submatrix
    (Equiv.sumCompl (· ∈ I)).symm (Equiv.sumCompl (· ∈ I)).symm
  map_add' D₁ D₂ := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.add_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp
  map_smul' r D := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.smul_apply]
    rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
      rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b <;> simp

private lemma schurLift_eq_linear_decomp (I : Finset (Fin n))
    (B : SymmFrobenius I) (C : Matrix I {j : Fin n // j ∉ I} ℝ) :
    schurLift I B C =
      schurLiftB I B + (schurLiftC I C + symmProjLM (schurLiftD I (Cᵀ * B.toMatrix⁻¹ * C))) := by
  dsimp only [schurLift, schurLiftB, schurLiftC, symmProjLM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← ofIsSymm_add, ← ofIsSymm_add]
  congr 1; ext i j
  simp only [Matrix.add_apply, Matrix.submatrix_apply, schurLiftD, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.smul_apply, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    smul_eq_mul]
  rcases (Equiv.sumCompl (· ∈ I)).symm i with a | a <;>
    rcases (Equiv.sumCompl (· ∈ I)).symm j with b | b
  · simp
  · simp
  · simp
  · have ht : (Cᵀ * B.toMatrix⁻¹ * C)ᵀ = Cᵀ * B.toMatrix⁻¹ * C := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        B.transpose_toMatrix, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsymm : (Cᵀ * B.toMatrix⁻¹ * C) b a = (Cᵀ * B.toMatrix⁻¹ * C) a b :=
      (congrFun (congrFun ht b) a).symm
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Matrix.zero_apply, zero_add]
    rw [hsymm]; ring

section
open scoped Matrix.Norms.Frobenius

private noncomputable def matrixMulCLM {a b c : Type*} [Fintype a] [Fintype b] [Fintype c] :
    Matrix a b ℝ →L[ℝ] Matrix b c ℝ →L[ℝ] Matrix a c ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ X * Y
          map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
          map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
      map_add' := fun X₁ X₂ ↦ by ext Y i j; simp [Matrix.add_mul]
      map_smul' := fun r X ↦ by ext Y i j; simp [Matrix.smul_mul] }

/-- The domain `{ p : SymmFrobenius I × Matrix I Iᶜ ℝ | IsUnit p.1.toMatrix }` is open. -/
theorem isOpen_isUnit_schurDomain (I : Finset (Fin n)) :
    IsOpen { p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ | IsUnit p.1.toMatrix } := by
  change IsOpen ((fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦ p.1.toMatrix) ⁻¹'
    { X : Matrix I I ℝ | IsUnit X })
  exact Units.isOpen.preimage (continuous_toMatrix.comp continuous_fst)

/-- `Matrix.SymmFrobenius.schurLift` is differentiable on `{ p | IsUnit p.1.toMatrix }`. -/
theorem differentiableOn_schurLift (I : Finset (Fin n)) :
    DifferentiableOn ℝ
      (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦ schurLift I p.1 p.2)
      { p | IsUnit p.1.toMatrix } := by
  let S := { p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ | IsUnit p.1.toMatrix }
  let L₁ := LinearMap.toContinuousLinearMap (schurLiftB I)
  let L₂ := LinearMap.toContinuousLinearMap (schurLiftC I)
  let L₃ := LinearMap.toContinuousLinearMap (schurLiftD I)
  let symmProjCLM := LinearMap.toContinuousLinearMap (symmProjLM (n := n))
  let toMatL := LinearMap.toContinuousLinearMap (toMatrix (n := I))
  let trL : Matrix I {j : Fin n // j ∉ I} ℝ →L[ℝ] Matrix {j : Fin n // j ∉ I} I ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ Matrix.transpose_add _ _
        map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ }
  let mul₁ : Matrix {j : Fin n // j ∉ I} I ℝ →L[ℝ]
      Matrix I I ℝ →L[ℝ] Matrix {j : Fin n // j ∉ I} I ℝ := matrixMulCLM
  let mul₂ : Matrix {j : Fin n // j ∉ I} I ℝ →L[ℝ]
      Matrix I {j : Fin n // j ∉ I} ℝ →L[ℝ]
        Matrix {j : Fin n // j ∉ I} {j : Fin n // j ∉ I} ℝ := matrixMulCLM
  have h1 : Differentiable ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      L₁ p.1) := L₁.differentiable.comp differentiable_fst
  have h2 : Differentiable ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      L₂ p.2) := L₂.differentiable.comp differentiable_snd
  have htoMat : Differentiable ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      toMatL p.1) := toMatL.differentiable.comp differentiable_fst
  have hinv : DifferentiableOn ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      p.1.toMatrix⁻¹) S :=
    (htoMat.differentiableOn.inverse (fun _ hp ↦ hp)).congr fun p _ ↦
      Matrix.nonsing_inv_eq_ringInverse p.1.toMatrix
  have htr : DifferentiableOn ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      trL p.2) S := (trL.differentiable.comp differentiable_snd).differentiableOn
  have hmul1 : DifferentiableOn ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      p.2ᵀ * p.1.toMatrix⁻¹) S :=
    (mul₁.differentiable.comp_differentiableOn htr).clm_apply hinv
  have hmul2 : DifferentiableOn ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      p.2ᵀ * p.1.toMatrix⁻¹ * p.2) S :=
    (mul₂.differentiable.comp_differentiableOn hmul1).clm_apply
      differentiable_snd.differentiableOn
  have h3 : DifferentiableOn ℝ (fun p : SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ ↦
      symmProjCLM (L₃ (p.2ᵀ * p.1.toMatrix⁻¹ * p.2))) S :=
    symmProjCLM.differentiable.comp_differentiableOn
      (L₃.differentiable.comp_differentiableOn hmul2)
  refine (h1.differentiableOn.add (h2.differentiableOn.add h3)).congr fun p _ ↦ ?_
  exact schurLift_eq_linear_decomp I p.1 p.2

end

end SchurParam

section DimensionCount

/-- Dimension of `Matrix.SymmFrobenius α` over `ℝ`: `|α| * (|α| + 1) / 2`. -/
theorem finrank_symmFrobenius (α : Type*) [Fintype α] :
    Module.finrank ℝ (SymmFrobenius α) = Fintype.card α * (Fintype.card α + 1) / 2 := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let L : SymmFrobenius α ≃ₗ[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ) :=
    { toFun := fun X ↦ (ofIsSymm (X.toMatrix.submatrix e.symm e.symm) (by
        rw [Matrix.IsSymm, Matrix.transpose_submatrix, X.transpose_toMatrix])).toSubmodule
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun Y ↦ ofIsSymm
        ((Y : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ).submatrix e e) (by
          rw [Matrix.IsSymm, Matrix.transpose_submatrix, selfAdjoint.transpose_coe])
      left_inv := fun X ↦ by
        ext i j
        change (X.toMatrix.submatrix e.symm e.symm).submatrix e e i j = X.toMatrix i j
        simp [e]
      right_inv := fun Y ↦ by
        apply Subtype.ext
        ext i j
        change
          ((Y : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ).submatrix e e).submatrix
            e.symm e.symm i j =
          (Y : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ) i j
        simp [e] }
  rw [L.finrank_eq, TauCeti.finrank_symmetricMatrix]

private lemma card_notMem_finset {n : ℕ} (I : Finset (Fin n)) :
    Fintype.card {j : Fin n // j ∉ I} = n - I.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private lemma card_finset_le {n : ℕ} (I : Finset (Fin n)) : I.card ≤ n := by
  simpa [Fintype.card_fin] using Finset.card_le_univ I

private lemma two_dvd_mul_succ (a : ℕ) : 2 ∣ a * (a + 1) :=
  (Nat.even_mul_succ_self a).two_dvd

/-- Exact dimension identity for the Schur-complement parameter space:
`finrank ℝ (SymmFrobenius I × Matrix I Iᶜ ℝ) = n * (n + 1) / 2 - (n - s) * (n - s + 1) / 2`. -/
theorem finrank_schurLift_domain {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank ℝ (SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) =
      n * (n + 1) / 2 - (n - I.card) * (n - I.card + 1) / 2 := by
  rw [Module.finrank_prod, finrank_symmFrobenius, Module.finrank_matrix,
    Module.finrank_self, mul_one, Fintype.card_coe, card_notMem_finset]
  set s := I.card
  have hs : s ≤ n := card_finset_le I
  have hid : s * (s + 1) + 2 * (s * (n - s)) + (n - s) * (n - s + 1) = n * (n + 1) := by
    zify [hs]; ring
  have hle : (n - s) * (n - s + 1) / 2 ≤ n * (n + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le n s) (Nat.add_le_add_right (Nat.sub_le n s) 1))
  have h2a : 2 * (s * (s + 1) / 2) = s * (s + 1) := Nat.mul_div_cancel' (two_dvd_mul_succ s)
  have h2b : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (two_dvd_mul_succ n)
  have h2c : 2 * ((n - s) * (n - s + 1) / 2) = (n - s) * (n - s + 1) :=
    Nat.mul_div_cancel' (two_dvd_mul_succ (n - s))
  omega

end DimensionCount

section HaarMeasureZero

open MeasureTheory

open scoped Matrix.Norms.Frobenius

/-- For any `n, k : ℕ` and any linear subspace `W ≤ SymmFrobenius (Fin n)` of dimension
`Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`, the set of symmetric matrices within `W` of the
rank-`≤ k` cone has measure zero under every additive Haar measure on `SymmFrobenius (Fin n)`. -/
theorem volume_rank_le_add_submodule_eq_zero {n k : ℕ}
    (W : Submodule ℝ (SymmFrobenius (Fin n)))
    (hW : Module.finrank ℝ W < (n - k) * (n - k + 1) / 2)
    [MeasurableSpace (SymmFrobenius (Fin n))] [BorelSpace (SymmFrobenius (Fin n))]
    (ν : Measure (SymmFrobenius (Fin n))) [Measure.IsAddHaarMeasure ν] :
    ν { C : SymmFrobenius (Fin n) |
      ∃ A : SymmFrobenius (Fin n), A.toMatrix.rank ≤ k ∧ C - A ∈ W } = 0 := by
  have hk_lt_n : k < n := by
    by_contra hk
    have h0 : n - k = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hk)
    rw [h0] at hW
    simp at hW
  let param : ∀ I : Finset (Fin n),
      (SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) × W → SymmFrobenius (Fin n) :=
    fun I q ↦ schurLift I q.1.1 q.1.2 + (q.2 : SymmFrobenius (Fin n))
  let dom : ∀ I : Finset (Fin n),
      Set ((SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) × W) :=
    fun I ↦ { p | IsUnit p.1.toMatrix } ×ˢ (Set.univ : Set W)
  have hsub : { C : SymmFrobenius (Fin n) |
      ∃ A : SymmFrobenius (Fin n), A.toMatrix.rank ≤ k ∧ C - A ∈ W } ⊆
      ⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ k),
        param I '' dom I := by
    rintro C ⟨A, hArank, hCA⟩
    obtain ⟨I, hIcard, hIunit⟩ :=
      A.isSymm_toMatrix.exists_submatrix_isUnit_of_rank_eq rfl
    let B : SymmFrobenius I :=
      ofIsSymm (A.toMatrix.submatrix (fun i : I ↦ (i : Fin n)) (fun j : I ↦ (j : Fin n))) (by
        rw [Matrix.IsSymm, Matrix.transpose_submatrix, A.transpose_toMatrix])
    let M : Matrix I {j : Fin n // j ∉ I} ℝ :=
      A.toMatrix.submatrix (fun i : I ↦ (i : Fin n)) (fun j : {j : Fin n // j ∉ I} ↦ (j : Fin n))
    have hA_eq : schurLift I B M = A := by
      ext i j
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
      · simp [hi, hj, B]
      · simp [hi, hj, M]
      · simpa [hi, hj, M] using A.toMatrix_apply_comm j i
      · rw [toMatrix_schurLift_notMem_notMem I B M hi hj]
        have hsch := A.isSymm_toMatrix.eq_schurComplement_of_submatrix_isUnit
          (le_of_eq hIcard.symm) hIunit i j
        rw [hsch]
        simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, M, B,
          Matrix.submatrix_apply, toMatrix_ofIsSymm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rw [A.toMatrix_apply_comm (p : Fin n) i]
    refine Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ I, hIcard.symm ▸ hArank⟩,
        ((B, M), ⟨C - A, hCA⟩), ⟨hIunit, Set.mem_univ _⟩, ?_⟩⟩
    simp [param, hA_eq]
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun I hI ↦ ?_
  have hIk : I.card ≤ k := (Finset.mem_filter.mp hI).2
  have hdiff : DifferentiableOn ℝ (param I) (dom I) := by
    have h1 : DifferentiableOn ℝ
        (fun q : (SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) × W ↦
          schurLift I q.1.1 q.1.2) (dom I) :=
      (differentiableOn_schurLift I).comp differentiable_fst.differentiableOn
        fun _ hq ↦ hq.1
    have h2 : DifferentiableOn ℝ
        (fun q : (SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) × W ↦
          (q.2 : SymmFrobenius (Fin n))) (dom I) :=
      (W.subtypeL.differentiable.comp differentiable_snd).differentiableOn
    exact h1.add h2
  have hdim : Module.finrank ℝ ((SymmFrobenius I × Matrix I {j : Fin n // j ∉ I} ℝ) × W) <
      Module.finrank ℝ (SymmFrobenius (Fin n)) := by
    rw [Module.finrank_prod, finrank_schurLift_domain I, finrank_symmFrobenius, Fintype.card_fin]
    have hsub_le : (n - k) * (n - k + 1) / 2 ≤ (n - I.card) * (n - I.card + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le_sub_left hIk n)
        (Nat.add_le_add_right (Nat.sub_le_sub_left hIk n) 1))
    have hle_n : (n - I.card) * (n - I.card + 1) / 2 ≤ n * (n + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le n I.card)
        (Nat.add_le_add_right (Nat.sub_le n I.card) 1))
    omega
  exact hdiff.addHaar_image_eq_zero_of_finrank_lt_finrank ν hdim

/-- Linear-map corollary: if `L : V →ₗ[ℝ] SymmFrobenius (Fin n)` has
`Module.finrank ℝ (LinearMap.range L) < (n - k) * (n - k + 1) / 2`, then the set of symmetric
matrices admitting a rank-`≤ k` perturbation in `LinearMap.range L` has measure zero under every
additive Haar measure on `SymmFrobenius (Fin n)`. -/
theorem volume_rank_le_add_range_eq_zero {n k : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] SymmFrobenius (Fin n))
    (hL : Module.finrank ℝ (LinearMap.range L) < (n - k) * (n - k + 1) / 2)
    [MeasurableSpace (SymmFrobenius (Fin n))] [BorelSpace (SymmFrobenius (Fin n))]
    (ν : Measure (SymmFrobenius (Fin n))) [Measure.IsAddHaarMeasure ν] :
    ν { C : SymmFrobenius (Fin n) | ∃ y : V, (C - L y).toMatrix.rank ≤ k } = 0 := by
  have hsub : { C : SymmFrobenius (Fin n) | ∃ y : V, (C - L y).toMatrix.rank ≤ k } ⊆
      { C : SymmFrobenius (Fin n) |
        ∃ A : SymmFrobenius (Fin n), A.toMatrix.rank ≤ k ∧ C - A ∈ LinearMap.range L } := by
    rintro C ⟨y, hy⟩
    refine ⟨C - L y, hy, ?_⟩
    rw [sub_sub_cancel]
    exact ⟨y, rfl⟩
  exact measure_mono_null hsub
    (volume_rank_le_add_submodule_eq_zero (LinearMap.range L) hL ν)

end HaarMeasureZero

section Witnesses

open MeasureTheory

/-- Non-vacuity witness on `Fin 2` (`k = 1`, `W = ⊥`): singular `2 × 2` real symmetric matrices
have measure zero under every additive Haar measure on `SymmFrobenius (Fin 2)`. -/
theorem addHaar_rank_le_one_fin_two_eq_zero :
    ∀ {_ : MeasurableSpace (SymmFrobenius (Fin 2))}
      (ν : Measure (SymmFrobenius (Fin 2)))
      [BorelSpace (SymmFrobenius (Fin 2))] [Measure.IsAddHaarMeasure ν],
      ν { C : SymmFrobenius (Fin 2) | C.toMatrix.rank ≤ 1 } = 0 := by
  intro _ ν _ _
  have hW : Module.finrank ℝ (⊥ : Submodule ℝ (SymmFrobenius (Fin 2))) <
      (2 - 1) * (2 - 1 + 1) / 2 := by
    rw [finrank_bot]
    decide
  have hsub : { C : SymmFrobenius (Fin 2) | C.toMatrix.rank ≤ 1 } ⊆
      { C : SymmFrobenius (Fin 2) |
        ∃ A : SymmFrobenius (Fin 2), A.toMatrix.rank ≤ 1 ∧
          C - A ∈ (⊥ : Submodule ℝ (SymmFrobenius (Fin 2))) } := by
    intro C hC
    refine ⟨C, hC, ?_⟩
    rw [sub_self]
    exact Submodule.zero_mem _
  exact measure_mono_null hsub
    (volume_rank_le_add_submodule_eq_zero (⊥ : Submodule ℝ (SymmFrobenius (Fin 2))) hW ν)

/-- Dimension computation for the `Fin 2` identity-span sharpness witness:
`finrank ℝ (span ℝ {I₂}) = 1 = (2 - 1) * (2 - 1 + 1) / 2`. -/
theorem finrank_span_one_fin_two :
    Module.finrank ℝ
      (Submodule.span ℝ {ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one}) = 1 := by
  refine finrank_span_singleton ?_
  intro h0
  have h00 : (ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one).toMatrix 0 0 = 0 := by
    rw [h0, map_zero]
    rfl
  simp at h00

/-- Every `2 × 2` real symmetric matrix admits a real scalar `t` (an eigenvalue) for which
`(C - t • I₂).toMatrix.rank ≤ 1`. -/
theorem exists_rank_le_one_sub_smul_one_fin_two (C : SymmFrobenius (Fin 2)) :
    ∃ t : ℝ,
      (C - t • ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one).toMatrix.rank ≤ 1 := by
  let I₂ : SymmFrobenius (Fin 2) := ofIsSymm 1 Matrix.isSymm_one
  let hH := C.isHermitian_toMatrix
  let t : ℝ := hH.eigenvalues 0
  let v : Fin 2 → ℝ := ⇑(hH.eigenvectorBasis 0)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hH.eigenvectorBasis.orthonormal.ne_zero 0)
  have hv_mul : (C - t • I₂).toMatrix *ᵥ v = 0 := by
    simp only [I₂, map_sub, map_smul, toMatrix_ofIsSymm, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rw [show C.toMatrix *ᵥ v = t • v from hH.mulVec_eigenvectorBasis 0]
    exact sub_self (t • v)
  have hnot_inj : ¬ Function.Injective (C - t • I₂).toMatrix.mulVec := fun hinj ↦
    hv_ne (hinj (by rw [hv_mul, Matrix.mulVec_zero]))
  have hlt : (C - t • I₂).toMatrix.rank < 2 := by
    by_contra hge
    have hle := (C - t • I₂).toMatrix.rank_le_width
    have heq : (C - t • I₂).toMatrix.rank = Fintype.card (Fin 2) := by
      rw [Fintype.card_fin]; omega
    exact hnot_inj ((Matrix.rank_eq_card_iff_mulVec_injective _).mp heq)
  exact ⟨t, Nat.lt_succ_iff.mp hlt⟩

/-- For `W = span ℝ {I₂}` on `Fin 2`, every `C : SymmFrobenius (Fin 2)` lies in `rank ≤ 1 + W`. -/
theorem setOf_rank_le_one_add_span_one_fin_two_eq_univ :
    { C : SymmFrobenius (Fin 2) |
      ∃ A : SymmFrobenius (Fin 2), A.toMatrix.rank ≤ 1 ∧
        C - A ∈ Submodule.span ℝ
          {ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one} } = Set.univ := by
  refine Set.eq_univ_of_forall fun C ↦ ?_
  obtain ⟨t, ht⟩ := exists_rank_le_one_sub_smul_one_fin_two C
  refine ⟨C - t • ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one, ht, ?_⟩
  rw [sub_sub_cancel]
  exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))

/-- Sharpness witness on `Fin 2` (`k = 1`, `W = span ℝ {I₂}`, `finrank ℝ W = 1`): the locus
`{ C | ∃ A, A.toMatrix.rank ≤ 1 ∧ C - A ∈ W }` equals `Set.univ` and therefore has nonzero measure
under every additive Haar measure on `SymmFrobenius (Fin 2)` (independent of measurable structure,
and in particular on the Borel `σ`-algebra). -/
theorem addHaar_rank_le_one_add_span_one_fin_two_ne_zero :
    ∀ {_ : MeasurableSpace (SymmFrobenius (Fin 2))}
      (ν : Measure (SymmFrobenius (Fin 2))) [Measure.IsAddHaarMeasure ν],
      ν { C : SymmFrobenius (Fin 2) |
        ∃ A : SymmFrobenius (Fin 2), A.toMatrix.rank ≤ 1 ∧
          C - A ∈ Submodule.span ℝ
            {ofIsSymm (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isSymm_one} } ≠ 0 := by
  intro _ ν _
  rw [setOf_rank_le_one_add_span_one_fin_two_eq_univ]
  exact isOpen_univ.measure_ne_zero ν Set.univ_nonempty

end Witnesses

end SymmFrobenius

end Matrix
