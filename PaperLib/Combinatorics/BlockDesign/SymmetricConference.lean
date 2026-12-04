/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.BlockDesign.ConferenceMatrix
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Paley

/-!
# Symmetric Conference Matrices, Normalized Cores, and Spectral Bounds

This module extends `PaperLib.Matrix.IsSymmConferenceMatrix` over general rings `𝕜` and over `ℝ`
with algebraic projections, functoriality, Belevitch's `n ≡ 2 (mod 4)` order restriction,
normalized symmetric conference matrices and their `m × m` symmetric cores, real spectral radius
bounds and identities, and concrete positive and negative realizations including the `2 × 2`
symmetric conference matrix, the `6 × 6` Paley symmetric conference matrix reusing
`Matrix.paleyConferenceSign`, and non-existence of order-`4` symmetric conference matrices.

## Main declarations

- **Symmetric conference matrix API**: `Matrix.IsSymmConferenceMatrix.diag_eq_zero`,
  `Matrix.IsSymmConferenceMatrix.offDiag_pm_one`, `Matrix.IsSymmConferenceMatrix.mul_self_eq`,
  `Matrix.IsSymmConferenceMatrix.mul_transpose_eq`,
  `Matrix.IsSymmConferenceMatrix.transpose_mul_eq`, `Matrix.IsSymmConferenceMatrix.map`,
  `Matrix.IsSymmConferenceMatrix.reindex`, `Matrix.IsSymmConferenceMatrix.even_card`,
  `Matrix.IsSymmConferenceMatrix.card_mod_four_eq_two`.
- **Real spectrum**: `Matrix.IsSymmConferenceMatrix.mulVec_dotProduct_mulVec`,
  `Matrix.IsSymmConferenceMatrix.sq_eq_of_mulVec_eq_smul`,
  `Matrix.IsSymmConferenceMatrix.abs_eq_sqrt_of_mulVec_eq_smul`,
  `Matrix.IsSymmConferenceMatrix.eigenvalue_sq_eq`,
  `Matrix.IsSymmConferenceMatrix.abs_eigenvalue_eq_sqrt`,
  `Matrix.IsSymmConferenceMatrix.realSpectralRadius_eq`,
  `Matrix.IsSymmConferenceMatrix.realSpectralRadius_le`,
  `Matrix.IsSymmConferenceMatrix.realSpectralRadius_pos`.
- **Normalized conference matrices and cores**: `Matrix.IsNormalizedSymmConferenceMatrix`,
  `Matrix.isNormalizedSymmConferenceMatrix_def`, `Matrix.isNormalizedSymmConferenceMatrix_iff`,
  `Matrix.IsNormalizedSymmConferenceMatrix.col_zero_succ`, `Matrix.symmConferenceCore`,
  `Matrix.symmConferenceCore_def`, `Matrix.symmConferenceCore_apply`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_mulVec_one_eq_zero`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_mul_self_eq`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_dotProduct_mulVec_sq_le`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_abs_eigenvalue_le_sqrt`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_le`,
  `Matrix.IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_eq`.
- **Witnesses**: `Matrix.symmConferenceTwo`, `Matrix.paleySymmConferenceInt`,
  `Matrix.paleySymmConferenceReal`, `Matrix.not_isSymmConferenceMatrix_fin_four`.
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix (IsSymmConferenceMatrix isSymmConferenceMatrix_iff)

/-! ### 1. Symmetric Conference Matrices and Functoriality -/

section SymmConferenceDefinitions

variable {𝕜 n : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]

/-- Every diagonal entry of a symmetric conference matrix vanishes. -/
theorem IsSymmConferenceMatrix.diag_eq_zero {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C)
    (i : n) : C i i = 0 := by
  rw [isSymmConferenceMatrix_iff] at hC; exact hC.2.1 i

/-- Every off-diagonal entry of a symmetric conference matrix equals `1` or `-1`. -/
theorem IsSymmConferenceMatrix.offDiag_pm_one {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C)
    {i j : n} (hij : i ≠ j) : C i j = 1 ∨ C i j = -1 := by
  rw [isSymmConferenceMatrix_iff] at hC; exact hC.2.2.1 i j hij

/-- Square identity `C * C = ((Fintype.card n - 1 : ℕ) : 𝕜) • 1`. -/
theorem IsSymmConferenceMatrix.mul_self_eq {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C) :
    C * C = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  rw [isSymmConferenceMatrix_iff] at hC; exact hC.2.2.2

/-- Right conference orthogonality `C * Cᵀ = ((Fintype.card n - 1 : ℕ) : 𝕜) • 1`. -/
theorem IsSymmConferenceMatrix.mul_transpose_eq {C : Matrix n n 𝕜}
    (hC : IsSymmConferenceMatrix C) :
    C * Cᵀ = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  rw [hC.isSymm.eq, IsSymmConferenceMatrix.mul_self_eq hC]

/-- Left conference orthogonality `Cᵀ * C = ((Fintype.card n - 1 : ℕ) : 𝕜) • 1`. -/
theorem IsSymmConferenceMatrix.transpose_mul_eq {C : Matrix n n 𝕜}
    (hC : IsSymmConferenceMatrix C) :
    Cᵀ * C = ((Fintype.card n - 1 : ℕ) : 𝕜) • (1 : Matrix n n 𝕜) := by
  rw [hC.isSymm.eq, IsSymmConferenceMatrix.mul_self_eq hC]

/-- Every off-diagonal entry of a symmetric conference matrix squares to `1`. -/
theorem IsSymmConferenceMatrix.apply_sq_eq_one {C : Matrix n n 𝕜}
    (hC : IsSymmConferenceMatrix C) {i j : n} (hij : i ≠ j) : C i j ^ 2 = 1 := by
  rcases IsSymmConferenceMatrix.offDiag_pm_one hC hij with h | h <;> simp [h]

end SymmConferenceDefinitions

section SymmConferenceFunctoriality

/-- Pushing forward a symmetric conference matrix along a ring homomorphism `f : 𝕜 →+* 𝕜'`
preserves `PaperLib.Matrix.IsSymmConferenceMatrix`. -/
theorem IsSymmConferenceMatrix.map {𝕜 𝕜' n : Type*} [Ring 𝕜] [Ring 𝕜'] [Fintype n] [DecidableEq n]
    {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C) (f : 𝕜 →+* 𝕜') :
    IsSymmConferenceMatrix (C.map f) := by
  rw [isSymmConferenceMatrix_iff]
  refine ⟨hC.isSymm.map f, fun i ↦ by simp [IsSymmConferenceMatrix.diag_eq_zero hC i],
    fun i j hij ↦ ?_, ?_⟩
  · rcases IsSymmConferenceMatrix.offDiag_pm_one hC hij with h | h <;> simp [h]
  · ext i j
    have hf := congrArg f (congrFun (congrFun (IsSymmConferenceMatrix.mul_self_eq hC) i) j)
    rw [RingHom.map_matrix_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      map_mul, map_natCast] at hf
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs at hf ⊢ <;> simpa using hf

/-- Reindexing a symmetric conference matrix along a bijection `e : n ≃ m` preserves
`PaperLib.Matrix.IsSymmConferenceMatrix`. -/
theorem IsSymmConferenceMatrix.reindex {𝕜 n m : Type*} [Ring 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C) (e : n ≃ m) :
    IsSymmConferenceMatrix (C.reindex e e) := by
  rw [isSymmConferenceMatrix_iff]
  refine ⟨hC.isSymm.reindex e,
    fun i ↦ by simp [IsSymmConferenceMatrix.diag_eq_zero hC (e.symm i)], fun i j hij ↦ ?_, ?_⟩
  · simpa [reindex_apply] using IsSymmConferenceMatrix.offDiag_pm_one hC (e.symm.injective.ne hij)
  · rw [Fintype.card_congr e.symm, reindex_apply, submatrix_mul_equiv,
      IsSymmConferenceMatrix.mul_self_eq hC]
    ext i j; simp [Matrix.smul_apply, Matrix.one_apply]

/-- Any symmetric conference matrix of order `2 ≤ Fintype.card n` over a characteristic-zero ring
has even order. -/
theorem IsSymmConferenceMatrix.even_card {𝕜 n : Type*} [Ring 𝕜] [CharZero 𝕜] [Fintype n]
    [DecidableEq n] {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C)
    (hn : 2 ≤ Fintype.card n) : Even (Fintype.card n) := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide) hn)
  let S : Finset n := (Finset.univ.erase i).erase j
  let Spos : Finset n := S.filter fun k ↦ C i k * C j k = 1
  let Sneg : Finset n := S.filter fun k ↦ C i k * C j k = -1
  have hS_card : S.card = Fintype.card n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
    have h0 : ((1 : ℤ) : 𝕜) = ((-1 : ℤ) : 𝕜) := by
      simpa using (Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2
    have := Int.cast_injective (α := 𝕜) h0; omega
  have hunion : Spos ∪ Sneg = S := by
    ext k; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
    have hki : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    have hkj : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    rcases IsSymmConferenceMatrix.offDiag_pm_one hC hki with h1 | h1 <;>
      rcases IsSymmConferenceMatrix.offDiag_pm_one hC hkj with h2 | h2 <;>
      [exact Or.inl ⟨hk, by simp [h1, h2]⟩; exact Or.inr ⟨hk, by simp [h1, h2]⟩;
       exact Or.inr ⟨hk, by simp [h1, h2]⟩; exact Or.inl ⟨hk, by simp [h1, h2]⟩]
  have hsum_zero : ∑ k ∈ S, C i k * C j k = 0 := by
    have hmul := congrFun (congrFun (IsSymmConferenceMatrix.mul_transpose_eq hC) i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte,
      smul_zero] at hmul
    exact (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hkS
      rcases hkS with rfl | rfl <;> simp [IsSymmConferenceMatrix.diag_eq_zero hC]).trans hmul
  have hcount_eq : (Spos.card : 𝕜) = (Sneg.card : 𝕜) := by
    have hsplit : ∑ k ∈ S, C i k * C j k =
        ∑ k ∈ Spos, C i k * C j k + ∑ k ∈ Sneg, C i k * C j k := by
      rw [← hunion, Finset.sum_union hdisj]
    have hp : ∑ k ∈ Spos, C i k * C j k = (Spos.card : 𝕜) := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hq : ∑ k ∈ Sneg, C i k * C j k = -(Sneg.card : 𝕜) := by
      rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg_one]
    rw [hsum_zero, hp, hq] at hsplit
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsplit.symm)
  have hcards_eq : Spos.card = Sneg.card := Nat.cast_injective hcount_eq
  have htot : Spos.card + Sneg.card = Fintype.card n - 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
  exact ⟨Spos.card + 1, by omega⟩

/-- **Belevitch's necessary condition**: any symmetric conference matrix of order
`2 ≤ Fintype.card n` over a characteristic-zero ring satisfies `Fintype.card n % 4 = 2`. -/
theorem IsSymmConferenceMatrix.card_mod_four_eq_two {𝕜 n : Type*} [Ring 𝕜] [CharZero 𝕜]
    [Fintype n] [DecidableEq n] {C : Matrix n n 𝕜} (hC : IsSymmConferenceMatrix C)
    (hn : 2 ≤ Fintype.card n) : Fintype.card n % 4 = 2 := by
  classical
  set d := Fintype.card n
  by_cases hd2 : d = 2
  · omega
  · have hd3 : 3 ≤ d := by omega
    let C' : Matrix (Fin d) (Fin d) 𝕜 := C.reindex (Fintype.equivFin n) (Fintype.equivFin n)
    have hC' : IsSymmConferenceMatrix C' := IsSymmConferenceMatrix.reindex hC (Fintype.equivFin n)
    let M : Matrix (Fin d) (Fin d) ℤ :=
      Matrix.of fun i j ↦ if i = j then 0 else if C' i j = 1 then 1 else -1
    have hM_cast : ∀ i j : Fin d, (M i j : 𝕜) = C' i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [M, IsSymmConferenceMatrix.diag_eq_zero hC']
      · rcases IsSymmConferenceMatrix.offDiag_pm_one hC' hij with h | h
        · simp [M, hij, h]
        · have hne1 : (-1 : 𝕜) ≠ 1 := fun h0 ↦ by
            have := Int.cast_injective (α := 𝕜) (show ((-1 : ℤ) : 𝕜) = ((1 : ℤ) : 𝕜) by
              simpa using h0)
            omega
          simp [M, hij, h, hne1]
    have hM_diag : ∀ i : Fin d, M i i = 0 := fun i ↦ by simp [M]
    have hM_pm : ∀ {i j : Fin d}, i ≠ j → M i j = 1 ∨ M i j = -1 := fun {i j} hij ↦ by
      simp only [M, Matrix.of_apply, hij, ↓reduceIte]
      split_ifs <;> simp
    have hM_symm : ∀ i j : Fin d, M j i = M i j := fun i j ↦
      Int.cast_injective (α := 𝕜) (by rw [hM_cast, hM_cast, hC'.isSymm.apply])
    have hM_ortho : ∀ {i j : Fin d}, i ≠ j → ∑ k : Fin d, M i k * M j k = 0 := fun {i j} hij ↦ by
      apply Int.cast_injective (α := 𝕜)
      push_cast
      simp_rw [hM_cast]
      have hmul := congrFun (congrFun (IsSymmConferenceMatrix.mul_transpose_eq hC') i) j
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hij] using hmul
    let p₀ : Fin d := ⟨0, by omega⟩
    let p₁ : Fin d := ⟨1, by omega⟩
    let p₂ : Fin d := ⟨2, by omega⟩
    have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁]
    have hp02 : p₀ ≠ p₂ := by simp [p₀, p₂]
    have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
    let S : Finset (Fin d) := ((Finset.univ.erase p₀).erase p₁).erase p₂
    have hS_card : S.card = d - 3 := by
      have hm2 : p₂ ∈ (Finset.univ.erase p₀).erase p₁ := by
        simp [Finset.mem_erase, hp12.symm, hp02.symm]
      have hm1 : p₁ ∈ Finset.univ.erase p₀ := by simp [Finset.mem_erase, hp01.symm]
      rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
        Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_fin]
      omega
    have hS_mem : ∀ k : Fin d, k ∈ S ↔ k ≠ p₂ ∧ k ≠ p₁ ∧ k ≠ p₀ := fun k ↦ by
      simp [S, Finset.mem_erase]
    have hterm_dvd : ∀ k ∈ S,
        (4 : ℤ) ∣ M p₁ k * M p₂ k + M p₀ k * M p₁ k + M p₀ k * M p₂ k + 1 := by
      intro k hk
      obtain ⟨hk2, hk1, hk0⟩ := (hS_mem k).mp hk
      rcases hM_pm hk0.symm with h0 | h0 <;> rcases hM_pm hk1.symm with h1 | h1 <;>
        rcases hM_pm hk2.symm with h2 | h2 <;> rw [h0, h1, h2] <;> decide
    have hsum_dvd : (4 : ℤ) ∣
        ∑ k ∈ S, (M p₁ k * M p₂ k + M p₀ k * M p₁ k + M p₀ k * M p₂ k + 1) :=
      Finset.dvd_sum hterm_dvd
    have herase : ∀ f : Fin d → ℤ,
        ∑ k ∈ S, f k = (∑ k : Fin d, f k) - f p₀ - f p₁ - f p₂ := fun f ↦ by
      have hm2 : p₂ ∈ (Finset.univ.erase p₀).erase p₁ := by
        simp [Finset.mem_erase, hp12.symm, hp02.symm]
      have hm1 : p₁ ∈ Finset.univ.erase p₀ := by simp [Finset.mem_erase, hp01.symm]
      have h2 := Finset.add_sum_erase ((Finset.univ.erase p₀).erase p₁) f hm2
      have h1 := Finset.add_sum_erase (Finset.univ.erase p₀) f hm1
      have h0 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ p₀)
      change ∑ k ∈ ((Finset.univ.erase p₀).erase p₁).erase p₂, f k = _
      linarith
    have hs12 : ∑ k ∈ S, M p₁ k * M p₂ k = -M p₀ p₁ * M p₀ p₂ := by
      rw [herase, hM_ortho hp12, hM_diag p₁, hM_diag p₂, hM_symm p₀ p₁, hM_symm p₀ p₂]
      ring
    have hs01 : ∑ k ∈ S, M p₀ k * M p₁ k = -M p₀ p₂ * M p₁ p₂ := by
      rw [herase, hM_ortho hp01, hM_diag p₀, hM_diag p₁]
      ring
    have hs02 : ∑ k ∈ S, M p₀ k * M p₂ k = -M p₀ p₁ * M p₁ p₂ := by
      rw [herase, hM_ortho hp02, hM_diag p₀, hM_diag p₂, hM_symm p₁ p₂]
      ring
    have hd_sub : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := by omega
    have htot_eq : ∑ k ∈ S, (M p₁ k * M p₂ k + M p₀ k * M p₁ k + M p₀ k * M p₂ k + 1) =
        (-M p₀ p₁ * M p₀ p₂ - M p₀ p₂ * M p₁ p₂ - M p₀ p₁ * M p₁ p₂) + ((d : ℤ) - 3) := by
      simp only [Finset.sum_add_distrib, hs12, hs01, hs02, Finset.sum_const, hS_card,
        nsmul_eq_mul, mul_one, hd_sub]
      ring
    rw [htot_eq] at hsum_dvd
    have htriple : (4 : ℤ) ∣
        (-M p₀ p₁ * M p₀ p₂ - M p₀ p₂ * M p₁ p₂ - M p₀ p₁ * M p₁ p₂) - 1 := by
      rcases hM_pm hp01 with x | x <;> rcases hM_pm hp02 with y | y <;>
        rcases hM_pm hp12 with z | z <;> rw [x, y, z] <;> decide
    have hd_dvd : (4 : ℤ) ∣ (d : ℤ) - 2 := by
      have hdiff := dvd_sub hsum_dvd htriple
      convert hdiff using 1
      ring
    omega

end SymmConferenceFunctoriality

/-! ### 2. Real Spectrum and Spectral Radius of Symmetric Conference Matrices -/

section SymmConferenceSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n] {C : Matrix n n ℝ}

/-- Energy norm identity `(C *ᵥ v) ⬝ᵥ (C *ᵥ v) = (Fintype.card n - 1) * (v ⬝ᵥ v)`. -/
theorem IsSymmConferenceMatrix.mulVec_dotProduct_mulVec (hC : IsSymmConferenceMatrix C)
    (v : n → ℝ) :
    (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = ((Fintype.card n - 1 : ℕ) : ℝ) * (v ⬝ᵥ v) := by
  calc (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ v)) :=
        (dotProduct_transpose_mulVec C v (C *ᵥ v)).symm
    _ = v ⬝ᵥ ((C * C) *ᵥ v) := by rw [hC.isSymm.eq, mulVec_mulVec]
    _ = ((Fintype.card n - 1 : ℕ) : ℝ) * (v ⬝ᵥ v) := by
        rw [IsSymmConferenceMatrix.mul_self_eq hC, smul_mulVec, one_mulVec, dotProduct_smul,
          smul_eq_mul]

/-- Every real eigenvalue `r` of `C` satisfies `r ^ 2 = Fintype.card n - 1`. -/
theorem IsSymmConferenceMatrix.sq_eq_of_mulVec_eq_smul (hC : IsSymmConferenceMatrix C)
    {r : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heig : C *ᵥ v = r • v) :
    r ^ 2 = ((Fintype.card n - 1 : ℕ) : ℝ) := by
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
  have h1 := IsSymmConferenceMatrix.mulVec_dotProduct_mulVec hC v
  rw [heig, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h1
  exact mul_right_cancel₀ hv_pos.ne' h1

/-- Every real eigenvalue `r` of `C` has modulus `|r| = Real.sqrt (Fintype.card n - 1)`. -/
theorem IsSymmConferenceMatrix.abs_eq_sqrt_of_mulVec_eq_smul (hC : IsSymmConferenceMatrix C)
    {r : ℝ} {v : n → ℝ} (hv : v ≠ 0) (heig : C *ᵥ v = r • v) :
    |r| = Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs r, IsSymmConferenceMatrix.sq_eq_of_mulVec_eq_smul hC hv heig]

/-- Every Hermitian eigenvalue of `C` squares to `Fintype.card n - 1`. -/
theorem IsSymmConferenceMatrix.eigenvalue_sq_eq (hC : IsSymmConferenceMatrix C) (i : n) :
    (isHermitian_iff_isSymm.mpr hC.isSymm).eigenvalues i ^ 2 = ((Fintype.card n - 1 : ℕ) : ℝ) := by
  let hH := isHermitian_iff_isSymm.mpr hC.isSymm
  have hv : (⇑(hH.eigenvectorBasis i) : n → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  exact IsSymmConferenceMatrix.sq_eq_of_mulVec_eq_smul hC hv (hH.mulVec_eigenvectorBasis i)

/-- Every Hermitian eigenvalue of `C` has absolute value `Real.sqrt (Fintype.card n - 1)`. -/
theorem IsSymmConferenceMatrix.abs_eigenvalue_eq_sqrt (hC : IsSymmConferenceMatrix C) (i : n) :
    |(isHermitian_iff_isSymm.mpr hC.isSymm).eigenvalues i| =
      Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ) := by
  rw [← Real.sqrt_sq_eq_abs, IsSymmConferenceMatrix.eigenvalue_sq_eq hC i]

/-- Exact spectral radius identity `C.realSpectralRadius = Real.sqrt (Fintype.card n - 1)`. -/
theorem IsSymmConferenceMatrix.realSpectralRadius_eq (hC : IsSymmConferenceMatrix C) :
    C.realSpectralRadius = Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ) := by
  rcases isEmpty_or_nonempty n with hne | hne
  · rw [realSpectralRadius_isEmpty, Fintype.card_eq_zero]; norm_num
  · rw [hC.isSymm.realSpectralRadius_eq_max_abs_eigenvalues]
    simp_rw [IsSymmConferenceMatrix.abs_eigenvalue_eq_sqrt hC]
    obtain ⟨i₀⟩ := hne
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ ↦ Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ)) (Finset.mem_univ i₀))

/-- Spectral radius upper bound `C.realSpectralRadius ≤ Real.sqrt (Fintype.card n - 1)`. -/
theorem IsSymmConferenceMatrix.realSpectralRadius_le (hC : IsSymmConferenceMatrix C) :
    C.realSpectralRadius ≤ Real.sqrt ((Fintype.card n - 1 : ℕ) : ℝ) :=
  (IsSymmConferenceMatrix.realSpectralRadius_eq hC).le

/-- When `2 ≤ Fintype.card n`, the real spectral radius of `C` is strictly positive. -/
theorem IsSymmConferenceMatrix.realSpectralRadius_pos (hC : IsSymmConferenceMatrix C)
    (hn : 2 ≤ Fintype.card n) : 0 < C.realSpectralRadius := by
  rw [IsSymmConferenceMatrix.realSpectralRadius_eq hC, Real.sqrt_pos]
  exact Nat.cast_pos.mpr (by omega)

end SymmConferenceSpectrum

/-! ### 3. Normalized Symmetric Conference Matrices and Symmetric Cores -/

section NormalizedSymmConferenceCore

/-- A symmetric conference matrix `C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜` is **normalized**
if `∀ i : Fin m, C 0 i.succ = 1`. -/
def IsNormalizedSymmConferenceMatrix {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) : Prop :=
  IsSymmConferenceMatrix C ∧ ∀ i : Fin m, C 0 i.succ = 1

/-- Definitional equality unfolding `Matrix.IsNormalizedSymmConferenceMatrix`. -/
theorem isNormalizedSymmConferenceMatrix_def {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    IsNormalizedSymmConferenceMatrix C =
      (IsSymmConferenceMatrix C ∧ ∀ i : Fin m, C 0 i.succ = 1) := by rfl

/-- Characterization of `Matrix.IsNormalizedSymmConferenceMatrix`. -/
@[simp, grind =]
theorem isNormalizedSymmConferenceMatrix_iff {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    IsNormalizedSymmConferenceMatrix C ↔
      IsSymmConferenceMatrix C ∧ ∀ i : Fin m, C 0 i.succ = 1 := by
  rw [isNormalizedSymmConferenceMatrix_def]

/-- Extract the underlying `Matrix.IsSymmConferenceMatrix` witness. -/
theorem IsNormalizedSymmConferenceMatrix.isSymmConferenceMatrix {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C) :
    IsSymmConferenceMatrix C := by
  rw [isNormalizedSymmConferenceMatrix_iff] at hC; exact hC.1

/-- Every normalized symmetric conference matrix is symmetric. -/
theorem IsNormalizedSymmConferenceMatrix.isSymm {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C) :
    C.IsSymm := hC.isSymmConferenceMatrix.isSymm

/-- Every off-diagonal entry in row `0` of a normalized symmetric conference matrix equals `1`. -/
theorem IsNormalizedSymmConferenceMatrix.row_zero_succ {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C)
    (i : Fin m) : C 0 i.succ = 1 := by
  rw [isNormalizedSymmConferenceMatrix_iff] at hC; exact hC.2 i

/-- Every off-diagonal entry in column `0` of a normalized symmetric conference matrix equals
`1`. -/
theorem IsNormalizedSymmConferenceMatrix.col_zero_succ {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C)
    (i : Fin m) : C i.succ 0 = 1 :=
  (hC.isSymm.apply i.succ 0).symm.trans (hC.row_zero_succ i)

/-- Ring-homomorphism pushforward preserves `Matrix.IsNormalizedSymmConferenceMatrix`. -/
theorem IsNormalizedSymmConferenceMatrix.map {𝕜 𝕜' : Type*} [Ring 𝕜] [Ring 𝕜'] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C)
    (f : 𝕜 →+* 𝕜') : IsNormalizedSymmConferenceMatrix (C.map f) := by
  rw [isNormalizedSymmConferenceMatrix_iff]
  exact ⟨IsSymmConferenceMatrix.map hC.isSymmConferenceMatrix f,
    fun i ↦ by simp [hC.row_zero_succ i]⟩

/-- The `m × m` **symmetric conference core** obtained by deleting row `0` and column `0`. -/
def symmConferenceCore {𝕜 : Type*} {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  C.submatrix Fin.succ Fin.succ

/-- Definitional equality unfolding `Matrix.symmConferenceCore`. -/
theorem symmConferenceCore_def {𝕜 : Type*} {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) :
    symmConferenceCore C = C.submatrix Fin.succ Fin.succ := by rfl

/-- Entrywise evaluation of `Matrix.symmConferenceCore`. -/
@[simp, grind =]
theorem symmConferenceCore_apply {𝕜 : Type*} {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (i j : Fin m) :
    symmConferenceCore C i j = C i.succ j.succ := by rfl

/-- `Matrix.symmConferenceCore` commutes with entrywise map. -/
theorem symmConferenceCore_map {𝕜 𝕜' : Type*} {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (f : 𝕜 → 𝕜') :
    symmConferenceCore (C.map f) = (symmConferenceCore C).map f := by rfl

/-- The core of a symmetric conference matrix is symmetric. -/
theorem IsSymmConferenceMatrix.symmConferenceCore_isSymm {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsSymmConferenceMatrix C) :
    (symmConferenceCore C).IsSymm := by
  rw [symmConferenceCore_def]; exact hC.isSymm.submatrix Fin.succ

/-- The core of a symmetric conference matrix has zero diagonal. -/
theorem IsSymmConferenceMatrix.symmConferenceCore_diag_eq_zero {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsSymmConferenceMatrix C) (i : Fin m) :
    symmConferenceCore C i i = 0 := IsSymmConferenceMatrix.diag_eq_zero hC i.succ

/-- Every off-diagonal entry of the core of a symmetric conference matrix equals `1` or `-1`. -/
theorem IsSymmConferenceMatrix.symmConferenceCore_offDiag_pm_one {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsSymmConferenceMatrix C) {i j : Fin m}
    (hij : i ≠ j) : symmConferenceCore C i j = 1 ∨ symmConferenceCore C i j = -1 :=
  IsSymmConferenceMatrix.offDiag_pm_one hC (Fin.succ_inj.ne.mpr hij)

/-- The core of a normalized symmetric conference matrix is symmetric. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_isSymm {𝕜 : Type*} [Ring 𝕜] {m : ℕ}
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} (hC : IsNormalizedSymmConferenceMatrix C) :
    (symmConferenceCore C).IsSymm :=
  IsSymmConferenceMatrix.symmConferenceCore_isSymm hC.isSymmConferenceMatrix

/-- The core of a normalized symmetric conference matrix has zero diagonal. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_diag_eq_zero {𝕜 : Type*} [Ring 𝕜]
    {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) (i : Fin m) :
    symmConferenceCore C i i = 0 :=
  IsSymmConferenceMatrix.symmConferenceCore_diag_eq_zero hC.isSymmConferenceMatrix i

/-- Every off-diagonal entry of the core of a normalized symmetric conference matrix equals `1` or
`-1`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_offDiag_pm_one {𝕜 : Type*} [Ring 𝕜]
    {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) {i j : Fin m} (hij : i ≠ j) :
    symmConferenceCore C i j = 1 ∨ symmConferenceCore C i j = -1 :=
  IsSymmConferenceMatrix.symmConferenceCore_offDiag_pm_one hC.isSymmConferenceMatrix hij

/-- Every row sum of the core of a normalized symmetric conference matrix vanishes. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_row_sum_eq_zero {𝕜 : Type*} [Ring 𝕜]
    {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) (i : Fin m) :
    ∑ j : Fin m, symmConferenceCore C i j = 0 := by
  have hmul := congrFun (congrFun
    (IsSymmConferenceMatrix.mul_transpose_eq hC.isSymmConferenceMatrix) i.succ) 0
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte,
    smul_zero, Fin.sum_univ_succ, transpose_apply,
    IsSymmConferenceMatrix.diag_eq_zero hC.isSymmConferenceMatrix 0,
    mul_zero, zero_add] at hmul
  simpa [symmConferenceCore_apply, hC.row_zero_succ] using hmul

/-- The all-ones vector lies in the kernel of `symmConferenceCore C`: `H *ᵥ 1 = 0`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_mulVec_one_eq_zero {𝕜 : Type*}
    [Ring 𝕜] {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) :
    symmConferenceCore C *ᵥ (1 : Fin m → 𝕜) = 0 := by
  ext i; simp only [mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  exact hC.symmConferenceCore_row_sum_eq_zero i

/-- Entrywise square formula `(H * H) i j = (if i = j then (m : 𝕜) else 0) - 1`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_mul_self_apply {𝕜 : Type*} [Ring 𝕜]
    {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) (i j : Fin m) :
    (symmConferenceCore C * symmConferenceCore C) i j = (if i = j then (m : 𝕜) else 0) - 1 := by
  have hmul := congrFun (congrFun
    (IsSymmConferenceMatrix.mul_transpose_eq hC.isSymmConferenceMatrix) i.succ) j.succ
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.succ_inj, Fintype.card_fin,
    Nat.add_sub_cancel, smul_eq_mul, Fin.sum_univ_succ, transpose_apply, hC.col_zero_succ,
    mul_one] at hmul
  have hsum : ∑ k : Fin m, C i.succ k.succ * C j.succ k.succ =
      (symmConferenceCore C * symmConferenceCore C) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [symmConferenceCore_apply, symmConferenceCore_apply, hC.isSymm.apply j.succ k.succ]
  rw [hsum] at hmul
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one] at hmul ⊢; exact eq_sub_iff_add_eq'.mpr hmul
  · simp only [hij, ↓reduceIte, mul_zero] at hmul ⊢; exact eq_sub_iff_add_eq'.mpr hmul

/-- Matrix square identity `H * H = (m : 𝕜) • 1 - Matrix.of (fun _ _ ↦ 1)`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_mul_self_eq {𝕜 : Type*} [Ring 𝕜]
    {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hC : IsNormalizedSymmConferenceMatrix C) :
    symmConferenceCore C * symmConferenceCore C =
      (m : 𝕜) • (1 : Matrix (Fin m) (Fin m) 𝕜) - Matrix.of (fun _ _ ↦ 1) := by
  ext i j; rw [hC.symmConferenceCore_mul_self_apply i j]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

end NormalizedSymmConferenceCore

/-! ### 4. Real Spectral Bound for the Symmetric Conference Core -/

section CoreRealSpectrum

variable {m : ℕ} {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

/-- Quadratic norm contraction `(H *ᵥ v) ⬝ᵥ (H *ᵥ v) ≤ m * (v ⬝ᵥ v)`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_dotProduct_mulVec_sq_le
    (hC : IsNormalizedSymmConferenceMatrix C) (v : Fin m → ℝ) :
    (symmConferenceCore C *ᵥ v) ⬝ᵥ (symmConferenceCore C *ᵥ v) ≤ (m : ℝ) * (v ⬝ᵥ v) := by
  let H := symmConferenceCore C
  have hid : (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = (m : ℝ) * (v ⬝ᵥ v) - (∑ i : Fin m, v i) ^ 2 := by
    calc (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v)) :=
          (dotProduct_transpose_mulVec H v (H *ᵥ v)).symm
      _ = v ⬝ᵥ (((m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
          Matrix.of (fun _ _ ↦ (1 : ℝ))) *ᵥ v) := by
          rw [hC.symmConferenceCore_isSymm.eq, mulVec_mulVec, hC.symmConferenceCore_mul_self_eq]
      _ = (m : ℝ) * (v ⬝ᵥ v) - (∑ i : Fin m, v i) ^ 2 := by
          rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          congr 1; simp only [dotProduct, mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]
  linarith [sq_nonneg (∑ i : Fin m, v i)]

/-- Every real eigenvalue `r` of `symmConferenceCore C` satisfies `|r| ≤ Real.sqrt m`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_abs_le_sqrt_of_mulVec_eq_smul
    (hC : IsNormalizedSymmConferenceMatrix C) {r : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0)
    (heig : symmConferenceCore C *ᵥ v = r • v) : |r| ≤ Real.sqrt (m : ℝ) := by
  have hv_pos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
  have hle := hC.symmConferenceCore_dotProduct_mulVec_sq_le v
  rw [heig, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at hle
  rw [← Real.sqrt_sq_eq_abs r]
  exact Real.sqrt_le_sqrt (le_of_mul_le_mul_right hle hv_pos)

/-- Every Hermitian eigenvalue of `symmConferenceCore C` satisfies `|λ| ≤ Real.sqrt m`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_abs_eigenvalue_le_sqrt
    (hC : IsNormalizedSymmConferenceMatrix C) (i : Fin m) :
    |(isHermitian_iff_isSymm.mpr hC.symmConferenceCore_isSymm).eigenvalues i| ≤
      Real.sqrt (m : ℝ) := by
  let hH := isHermitian_iff_isSymm.mpr hC.symmConferenceCore_isSymm
  have hv : (⇑(hH.eigenvectorBasis i) : Fin m → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  exact hC.symmConferenceCore_abs_le_sqrt_of_mulVec_eq_smul hv (hH.mulVec_eigenvectorBasis i)

/-- Spectral radius bound `(symmConferenceCore C).realSpectralRadius ≤ Real.sqrt m`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_le
    (hC : IsNormalizedSymmConferenceMatrix C) :
    (symmConferenceCore C).realSpectralRadius ≤ Real.sqrt (m : ℝ) := by
  cases m with
  | zero => rw [realSpectralRadius_isEmpty]; norm_num
  | succ k =>
    rw [hC.symmConferenceCore_isSymm.realSpectralRadius_eq_max_abs_eigenvalues]
    exact Finset.sup'_le _ _ fun i _ ↦ hC.symmConferenceCore_abs_eigenvalue_le_sqrt i

/-- When `2 ≤ m`, `(symmConferenceCore C).realSpectralRadius = Real.sqrt m`. -/
theorem IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_eq
    (hC : IsNormalizedSymmConferenceMatrix C) (hm : 2 ≤ m) :
    (symmConferenceCore C).realSpectralRadius = Real.sqrt (m : ℝ) := by
  refine le_antisymm hC.symmConferenceCore_realSpectralRadius_le ?_
  let H := symmConferenceCore C
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let v : Fin m → ℝ := Pi.single i₀ 1 - Pi.single i₁ 1
  have hv_sum : ∑ k : Fin m, v k = 0 := by simp [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congrFun h0 i₀; simp [v, hi01] at h
  have hHHv : H *ᵥ (H *ᵥ v) = (m : ℝ) • v := by
    rw [mulVec_mulVec, hC.symmConferenceCore_mul_self_eq, sub_mulVec, smul_mulVec, one_mulVec]
    have hJv : (Matrix.of (fun _ _ ↦ (1 : ℝ)) : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = 0 := by
      ext k; simp [mulVec, dotProduct, hv_sum]
    rw [hJv, sub_zero]
  let s : ℝ := Real.sqrt (m : ℝ)
  let w₁ : Fin m → ℝ := H *ᵥ v + s • v
  let w₂ : Fin m → ℝ := H *ᵥ v - s • v
  have hsm : s * s = (m : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hw₁ : H *ᵥ w₁ = s • w₁ := by
    dsimp only [w₁]
    rw [mulVec_add, mulVec_smul, hHHv, smul_add, smul_smul, hsm]; abel
  have hw₂ : H *ᵥ w₂ = (-s) • w₂ := by
    dsimp only [w₂]
    rw [mulVec_sub, mulVec_smul, hHHv, neg_smul, smul_sub s (H *ᵥ v), smul_smul, hsm]; abel
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hne_or : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hdiff : w₁ - w₂ = (2 * s) • v := by simp only [w₁, w₂]; rw [mul_smul, two_smul]; abel
    rw [hboth.1, hboth.2, sub_zero] at hdiff
    exact hv_ne (funext fun k ↦ (mul_eq_zero.mp (by
      simpa using congrFun hdiff.symm k)).resolve_left (by positivity))
  rcases hne_or with hw₁_ne | hw₂_ne
  · simpa [s, abs_of_pos hs_pos] using abs_le_realSpectralRadius_of_mulVec_eq_smul hw₁_ne hw₁
  · simpa [s, abs_neg, abs_of_pos hs_pos] using
      abs_le_realSpectralRadius_of_mulVec_eq_smul hw₂_ne hw₂

end CoreRealSpectrum

/-! ### 5. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- The `2 × 2` real normalized symmetric conference matrix `[[0, 1], [1, 0]]`. -/
def symmConferenceTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1], ![1, 0]]

/-- Definitional unfolding of `Matrix.symmConferenceTwo`. -/
theorem symmConferenceTwo_def :
    symmConferenceTwo = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by rfl

/-- Entrywise formula for `Matrix.symmConferenceTwo`. -/
@[simp, grind =]
theorem symmConferenceTwo_apply (i j : Fin 2) :
    symmConferenceTwo i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [symmConferenceTwo_def]

/-- `Matrix.symmConferenceTwo` is a symmetric conference matrix. -/
theorem isSymmConferenceMatrix_symmConferenceTwo :
    IsSymmConferenceMatrix symmConferenceTwo := by
  rw [isSymmConferenceMatrix_iff]
  refine ⟨?_, fun i ↦ by simp, fun i j hij ↦ Or.inl (by simp [hij]), ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `Matrix.symmConferenceTwo` is a normalized symmetric conference matrix (`m = 1`). -/
theorem isNormalizedSymmConferenceMatrix_symmConferenceTwo :
    IsNormalizedSymmConferenceMatrix (m := 1) symmConferenceTwo := by
  rw [isNormalizedSymmConferenceMatrix_iff]
  exact ⟨isSymmConferenceMatrix_symmConferenceTwo, fun i ↦ by fin_cases i; simp⟩

/-- The `2 × 2` symmetric conference matrix has real spectral radius `1`. -/
theorem realSpectralRadius_symmConferenceTwo : symmConferenceTwo.realSpectralRadius = 1 := by
  rw [IsSymmConferenceMatrix.realSpectralRadius_eq isSymmConferenceMatrix_symmConferenceTwo,
    Fintype.card_fin]
  norm_num

/-- The `1 × 1` symmetric core of `Matrix.symmConferenceTwo` is the zero matrix. -/
theorem symmConferenceCore_symmConferenceTwo :
    symmConferenceCore (m := 1) symmConferenceTwo = 0 := by
  ext i j; fin_cases i; fin_cases j; simp

/-- The `1 × 1` core of `Matrix.symmConferenceTwo` has real spectral radius `0 < √1`. -/
theorem realSpectralRadius_symmConferenceCore_symmConferenceTwo :
    (symmConferenceCore (m := 1) symmConferenceTwo).realSpectralRadius = 0 := by
  rw [symmConferenceCore_symmConferenceTwo, realSpectralRadius_zero]

/-- The `6 × 6` normalized symmetric Paley conference matrix over `ℤ`. -/
def paleySymmConferenceInt : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ paleyConferenceSign i j

/-- Definitional unfolding of `Matrix.paleySymmConferenceInt`. -/
theorem paleySymmConferenceInt_def :
    paleySymmConferenceInt = Matrix.of fun i j ↦ paleyConferenceSign i j := by rfl

/-- Entrywise evaluation of `Matrix.paleySymmConferenceInt`. -/
@[simp, grind =]
theorem paleySymmConferenceInt_apply (i j : Fin 6) :
    paleySymmConferenceInt i j = paleyConferenceSign i j := by rfl

/-- `Matrix.paleySymmConferenceInt` is a symmetric conference matrix over `ℤ`. -/
theorem isSymmConferenceMatrix_paleySymmConferenceInt :
    IsSymmConferenceMatrix paleySymmConferenceInt := by
  have hsymm : ∀ i j : Fin 6, paleyConferenceSign j i = paleyConferenceSign i j := by decide
  have hoff : ∀ i j : Fin 6, i ≠ j →
      paleyConferenceSign i j = 1 ∨ paleyConferenceSign i j = -1 := by decide
  have hmul : ∀ i j : Fin 6,
      ∑ k : Fin 6, paleyConferenceSign i k * paleyConferenceSign j k =
        if i = j then 5 else 0 := by decide
  rw [isSymmConferenceMatrix_iff]
  refine ⟨by ext i j; simp [hsymm i j], fun i ↦ by simp, fun i j hij ↦ hoff i j hij, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, hsymm j _, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin] using
    hmul i j

/-- `Matrix.paleySymmConferenceInt` is a normalized symmetric conference matrix over `ℤ`. -/
theorem isNormalizedSymmConferenceMatrix_paleySymmConferenceInt :
    IsNormalizedSymmConferenceMatrix paleySymmConferenceInt := by
  have h0 : ∀ i : Fin 5, paleyConferenceSign 0 i.succ = 1 := by decide
  rw [isNormalizedSymmConferenceMatrix_iff]
  exact ⟨isSymmConferenceMatrix_paleySymmConferenceInt, fun i ↦ by simp [h0 i]⟩

/-- The `6 × 6` normalized symmetric Paley conference matrix over `ℝ`. -/
def paleySymmConferenceReal : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ (paleyConferenceSign i j : ℝ)

/-- Definitional unfolding of `Matrix.paleySymmConferenceReal`. -/
theorem paleySymmConferenceReal_def :
    paleySymmConferenceReal = Matrix.of fun i j ↦ (paleyConferenceSign i j : ℝ) := by rfl

/-- Entrywise evaluation of `Matrix.paleySymmConferenceReal`. -/
@[simp, grind =]
theorem paleySymmConferenceReal_apply (i j : Fin 6) :
    paleySymmConferenceReal i j = (paleyConferenceSign i j : ℝ) := by rfl

/-- `Matrix.paleySymmConferenceReal` equals `paleySymmConferenceInt.map (Int.castRingHom ℝ)`. -/
theorem paleySymmConferenceReal_eq_map :
    paleySymmConferenceReal = paleySymmConferenceInt.map (Int.castRingHom ℝ) := by
  ext i j; simp

/-- `Matrix.paleySymmConferenceReal` is a symmetric conference matrix over `ℝ`. -/
theorem isSymmConferenceMatrix_paleySymmConferenceReal :
    IsSymmConferenceMatrix paleySymmConferenceReal := by
  rw [paleySymmConferenceReal_eq_map]
  exact IsSymmConferenceMatrix.map isSymmConferenceMatrix_paleySymmConferenceInt
    (Int.castRingHom ℝ)

/-- `Matrix.paleySymmConferenceReal` is a normalized symmetric conference matrix over `ℝ`. -/
theorem isNormalizedSymmConferenceMatrix_paleySymmConferenceReal :
    IsNormalizedSymmConferenceMatrix paleySymmConferenceReal := by
  rw [paleySymmConferenceReal_eq_map]
  exact isNormalizedSymmConferenceMatrix_paleySymmConferenceInt.map (Int.castRingHom ℝ)

/-- `Matrix.paleySymmConferenceReal` has real spectral radius `Real.sqrt 5`. -/
theorem realSpectralRadius_paleySymmConferenceReal :
    paleySymmConferenceReal.realSpectralRadius = Real.sqrt 5 := by
  rw [IsSymmConferenceMatrix.realSpectralRadius_eq isSymmConferenceMatrix_paleySymmConferenceReal,
    Fintype.card_fin]
  norm_num

/-- The `5 × 5` core of `Matrix.paleySymmConferenceReal` has spectral radius `≤ Real.sqrt 5`. -/
theorem realSpectralRadius_symmConferenceCore_paleySymmConferenceReal_le :
    (symmConferenceCore paleySymmConferenceReal).realSpectralRadius ≤ Real.sqrt 5 := by
  simpa using IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_le
    isNormalizedSymmConferenceMatrix_paleySymmConferenceReal

/-- The `5 × 5` core of `Matrix.paleySymmConferenceReal` has spectral radius `Real.sqrt 5`. -/
theorem realSpectralRadius_symmConferenceCore_paleySymmConferenceReal :
    (symmConferenceCore paleySymmConferenceReal).realSpectralRadius = Real.sqrt 5 := by
  simpa using IsNormalizedSymmConferenceMatrix.symmConferenceCore_realSpectralRadius_eq
    isNormalizedSymmConferenceMatrix_paleySymmConferenceReal (by decide)

/-- Non-existence witness: no `4 × 4` real matrix is a symmetric conference matrix. -/
theorem not_isSymmConferenceMatrix_fin_four (C : Matrix (Fin 4) (Fin 4) ℝ) :
    ¬ IsSymmConferenceMatrix C := by
  intro h
  have hmod := IsSymmConferenceMatrix.card_mod_four_eq_two h (by simp)
  simp at hmod

end ConcreteWitnesses

end Matrix
