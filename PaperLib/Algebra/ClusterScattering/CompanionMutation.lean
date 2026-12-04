module

public import PaperLib.Algebra.ClusterScattering.RealRootPattern

/-!
# Seven's Companion $\varepsilon$-Mutation and Signed Companion Mutation Families

This module develops Seven's companion $\varepsilon$-mutation, proves that canonical real-root
`Y`-seed companions evolve by companion $\varepsilon$-mutation along every mutation step, and
establishes the arrow-sign exclusion and triangle sign identity for signed companion mutation
families on top of `PaperLib.Algebra.ClusterScattering.RealRootPattern`:

1. **Seven's companion $\varepsilon$-mutation**: defines `companionMutation` together with its
   diagonal, pivot-row, pivot-column, and off-pivot evaluation lemmas.
2. **Root-reflection step and companion $\varepsilon$-mutation for real-root `Y`-seeds**:
   establishes `cMatrix_append_singleton_eq_sub_smul_of_ne_of_isRealRootYSeedAt` and
   `canonicalYSeedCompanion_append_singleton_of_isRealRootYSeedAt`.
3. **Sign-compatible tuples and signed companion mutation families**: defines
   `IsSignCompatibleWithSigns`, proves the arrow-sign exclusion lemmas
   `IsSignCompatibleWithSigns.pos_iff_of_hasDiagramArrow` and
   `IsSignCompatibleWithSigns.not_both_pos_of_two_arrows`, introduces
   `IsSignedCompanionMutationFamily` and `IsReachableYSeedCompanionPair`, proves that every
   real-root `Y`-seed pattern yields a signed companion mutation family
   (`HasRealRootYSeedPattern.isSignedCompanionMutationFamily`), and deduces the family-level
   two-arrow sign exclusion (`IsSignedCompanionMutationFamily.not_both_pos_of_two_arrows`) and
   triangle sign identity (`IsSignedCompanionMutationFamily.triangle_sign_identity`).
4. **Nontrivial positive and negative witnesses**: constructs explicit type-$B_2$ positive and
   negative witnesses on `Fin 2`.

## Main declarations

- `PaperLib.Algebra.ClusterScattering.companionMutation`,
  `PaperLib.Algebra.ClusterScattering.companionMutation_apply`,
  `PaperLib.Algebra.ClusterScattering.companionMutation_apply_self`,
  `PaperLib.Algebra.ClusterScattering.companionMutation_apply_row_of_ne`,
  `PaperLib.Algebra.ClusterScattering.companionMutation_apply_col_of_ne`,
  `PaperLib.Algebra.ClusterScattering.companionMutation_apply_of_ne`
- `cMatrix_append_singleton_eq_sub_smul_of_ne_of_isRealRootYSeedAt`,
  `canonicalYSeedCompanion_append_singleton_of_isRealRootYSeedAt`
  (in `PaperLib.Algebra.ClusterScattering`)
- `PaperLib.Algebra.ClusterScattering.IsSignCompatibleWithSigns`,
  `PaperLib.Algebra.ClusterScattering.isSignCompatibleWithSigns_iff`,
  `PaperLib.Algebra.ClusterScattering.IsSignCompatibleCompanion.isSignCompatibleWithSigns`,
  `PaperLib.Algebra.ClusterScattering.IsSignCompatibleWithSigns.pos_iff_of_hasDiagramArrow`,
  `PaperLib.Algebra.ClusterScattering.IsSignCompatibleWithSigns.not_both_pos_of_two_arrows`
- `PaperLib.Algebra.ClusterScattering.IsSignedCompanionMutationFamily`,
  `PaperLib.Algebra.ClusterScattering.IsReachableYSeedCompanionPair`,
  `PaperLib.Algebra.ClusterScattering.isReachableYSeedCompanionPair_iff`,
  `PaperLib.Algebra.ClusterScattering.isReachableYSeedCompanionPair_word`,
  `PaperLib.Algebra.ClusterScattering.HasRealRootYSeedPattern.isSignedCompanionMutationFamily`,
  `PaperLib.Algebra.ClusterScattering.IsSignedCompanionMutationFamily.not_both_pos_of_two_arrows`,
  `PaperLib.Algebra.ClusterScattering.IsSignedCompanionMutationFamily.not_both_pos_of_mul_pos`,
  `PaperLib.Algebra.ClusterScattering.IsSignedCompanionMutationFamily.triangle_sign_identity`
- `PaperLib.Algebra.ClusterScattering.exists_nontrivial_isSignedCompanionMutationFamily_fin_two`,
  `PaperLib.Algebra.ClusterScattering.exists_not_isSignedCompanionMutationFamily_fin_two`
-/

public section

open Matrix TauCeti

namespace PaperLib.Algebra.ClusterScattering

/-! ### 1. Seven's Companion $\varepsilon$-Mutation -/

section CompanionMutation

variable {I : Type*} [DecidableEq I]

/-- Seven's companion $\varepsilon$-mutation of a quasi-Cartan companion `A` of an exchange matrix
`B` at vertex `k` with sign parameter `ε ∈ {1, -1}`. -/
@[expose]
def companionMutation (B A : Matrix I I ℤ) (k : I) (ε : ℤ) : Matrix I I ℤ :=
  Matrix.of fun i j ↦
    if i = j then 2
    else if i = k then ε * Int.sign (B k j) * A k j
    else if j = k then ε * Int.sign (B k i) * A i k
    else A i j - Int.sign (A i k * A k j) * (B i k * B k j)⁺

/-- Entrywise formula for `companionMutation B A k ε`. -/
@[simp, grind =]
theorem companionMutation_apply (B A : Matrix I I ℤ) (k : I) (ε : ℤ) (i j : I) :
    companionMutation B A k ε i j =
      if i = j then 2
      else if i = k then ε * Int.sign (B k j) * A k j
      else if j = k then ε * Int.sign (B k i) * A i k
      else A i j - Int.sign (A i k * A k j) * (B i k * B k j)⁺ := rfl

/-- Diagonal entries of `companionMutation` are equal to `2`. -/
theorem companionMutation_apply_self (B A : Matrix I I ℤ) (k : I) (ε : ℤ) (i : I) :
    companionMutation B A k ε i i = 2 := by
  simp

/-- Pivot-row formula for `companionMutation` away from the diagonal. -/
theorem companionMutation_apply_row_of_ne {B A : Matrix I I ℤ} {k j : I} {ε : ℤ}
    (hj : j ≠ k) :
    companionMutation B A k ε k j = ε * Int.sign (B k j) * A k j := by
  simp [hj.symm]

/-- Pivot-column formula for `companionMutation` away from the diagonal. -/
theorem companionMutation_apply_col_of_ne {B A : Matrix I I ℤ} {k i : I} {ε : ℤ}
    (hi : i ≠ k) :
    companionMutation B A k ε i k = ε * Int.sign (B k i) * A i k := by
  simp [hi]

/-- Off-pivot entrywise formula for `companionMutation`. -/
theorem companionMutation_apply_of_ne {B A : Matrix I I ℤ} {k i j : I} {ε : ℤ}
    (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    companionMutation B A k ε i j = A i j - Int.sign (A i k * A k j) * (B i k * B k j)⁺ := by
  simp [hij, hi, hj]

end CompanionMutation

/-! ### 2. Root-Reflection Step and Companion $\varepsilon$-Mutation for Real-Root `Y`-Seeds -/

section RealRootCompanionMutation

private theorem int_sign_mul_abs (x : ℤ) : Int.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hx, abs_of_pos hx, one_mul]

private theorem int_sign_mul_eq_one_of_pos {ε x : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : 0 < ε * x) : ε * Int.sign x = 1 := by
  rcases hε with rfl | rfl
  · rw [one_mul] at h ⊢; exact Int.sign_eq_one_of_pos h
  · have hx : x < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg hx]; rfl

private theorem int_sign_mul_eq_neg_one_of_neg {ε x : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : ε * x < 0) : ε * Int.sign x = -1 := by
  rcases hε with rfl | rfl
  · rw [one_mul] at h ⊢; exact Int.sign_eq_neg_one_of_neg h
  · have hx : 0 < x := by omega
    rw [Int.sign_eq_one_of_pos hx]; rfl

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- If mutating a real-root `Y`-seed at `k` changes the `i`-th `c`-vector, then the new `i`-th
`c`-vector is the reflection of the old one by `canonicalYSeedCompanion B₀ w k i • c_k`. -/
theorem cMatrix_append_singleton_eq_sub_smul_of_ne_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) {k i : I}
    (hne : (ySeedAtWord B₀ (w ++ [k])).cMatrix i ≠ (ySeedAtWord B₀ w).cMatrix i) :
    (ySeedAtWord B₀ (w ++ [k])).cMatrix i =
      (ySeedAtWord B₀ w).cMatrix i -
        canonicalYSeedCompanion B₀ w k i • (ySeedAtWord B₀ w).cMatrix k := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  obtain ⟨r, -, hr_act, hrk, hri⟩ :=
    exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt hw k
  have hr_i : r ((ySeedAtWord B₀ w).cMatrix i) =
      (ySeedAtWord B₀ w).cMatrix i -
        canonicalYSeedCompanion B₀ w k i • (ySeedAtWord B₀ w).cMatrix k :=
    hr_act _ _ (mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀ w k i).symm
  by_cases hik : i = k
  · subst hik; exact hrk.trans hr_i
  · rw [hri i hik] at hne ⊢
    split_ifs at hne ⊢ with hpos
    · exact hr_i
    · exact absurd rfl hne

private theorem canonicalYSeedCompanion_append_singleton_row_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) {k j : I}
    (hj : j ≠ k) :
    canonicalYSeedCompanion B₀ (w ++ [k]) k j =
      cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * Int.sign (matrixAtWord B₀ w k j) *
        canonicalYSeedCompanion B₀ w k j := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  have hQ : IsQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
    hw.isQuasiCartanCompanion
  have hε := cVectorSign_eq_one_or_neg_one ((ySeedAtWord B₀ w).cMatrix k)
  obtain ⟨r, hr_mem, _, hrk, hri⟩ :=
    exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt hw k
  have hC'_k : (ySeedAtWord B₀ (w ++ [k])).cMatrix k = -(ySeedAtWord B₀ w).cMatrix k := by
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  rcases lt_trichotomy
      (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j) 0 with
    hneg | hzero | hpos
  · have hC'_j : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = (ySeedAtWord B₀ w).cMatrix j := by
      rw [hri j hj]; simp only [not_lt.mpr hneg.le, ↓reduceIte]
    have hA' :
        canonicalYSeedCompanion B₀ (w ++ [k]) k j = -canonicalYSeedCompanion B₀ w k j := by
      apply mul_left_cancel₀ (hB₀.pos k).ne'
      rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hC'_k, hC'_j,
        cartanBilinForm_neg_left,
        ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, mul_neg]
    rw [hA', int_sign_mul_eq_neg_one_of_neg hε hneg, neg_one_mul]
  · have hBkj : matrixAtWord B₀ w k j = 0 := by
      rcases hε with h1 | h1 <;> rw [h1] at hzero <;> omega
    have hAkj : canonicalYSeedCompanion B₀ w k j = 0 :=
      abs_eq_zero.mp (by rw [hQ.abs_offDiag k j hj.symm, hBkj, abs_zero])
    have hC'_j : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = (ySeedAtWord B₀ w).cMatrix j := by
      rw [hri j hj]; simp only [hzero, lt_irrefl, ↓reduceIte]
    have hA' : canonicalYSeedCompanion B₀ (w ++ [k]) k j = 0 := by
      apply mul_left_cancel₀ (hB₀.pos k).ne'
      rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hC'_k, hC'_j,
        cartanBilinForm_neg_left,
        ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hAkj, mul_zero, neg_zero]
    rw [hA', hBkj, hAkj, mul_zero]
  · have hC'_j :
        (ySeedAtWord B₀ (w ++ [k])).cMatrix j = r ((ySeedAtWord B₀ w).cMatrix j) := by
      rw [hri j hj]; simp only [hpos, ↓reduceIte]
    have hA' :
        canonicalYSeedCompanion B₀ (w ++ [k]) k j = canonicalYSeedCompanion B₀ w k j := by
      apply mul_left_cancel₀ (hB₀.pos k).ne'
      rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hrk, hC'_j,
        cartanBilinForm_weylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
          hB₀.symmetrizes_cartanCounterpart hr_mem,
        ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
    rw [hA', int_sign_mul_eq_one_of_pos hε hpos, one_mul]

private theorem canonicalYSeedCompanion_append_singleton_off_pivot_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) {k i j : I}
    (hi : i ≠ k) (hj : j ≠ k) :
    canonicalYSeedCompanion B₀ (w ++ [k]) i j =
      canonicalYSeedCompanion B₀ w i j -
        Int.sign (canonicalYSeedCompanion B₀ w i k * canonicalYSeedCompanion B₀ w k j) *
          (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j)⁺ := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  have hQ : IsQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
    hw.isQuasiCartanCompanion
  have hB : (matrixAtWord B₀ w).IsSkewSymmetrizer d := hQ.isSkewSymmetrizer
  obtain ⟨r, hr_mem, hr_act, _, hri⟩ :=
    exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt hw k
  have hr_row : ∀ u : I, r ((ySeedAtWord B₀ w).cMatrix u) =
      (ySeedAtWord B₀ w).cMatrix u -
        canonicalYSeedCompanion B₀ w k u • (ySeedAtWord B₀ w).cMatrix k := fun u ↦
    hr_act _ _ (mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀ w k u).symm
  have hskew_prod : d i * (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j) =
      -d k * ((cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i) *
        (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j)) := by
    have hε2 := cVectorSign_mul_self ((ySeedAtWord B₀ w).cMatrix k)
    have hskew := hB.mul_apply i k
    linear_combination matrixAtWord B₀ w k j * hskew +
      d k * matrixAtWord B₀ w k i * matrixAtWord B₀ w k j * hε2
  have hprod_nonpos :
      0 ≤ (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i) *
          (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j) →
        matrixAtWord B₀ w i k * matrixAtWord B₀ w k j ≤ 0 := fun hnn ↦ by
    have hmul : d i * (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j) ≤ 0 := by
      rw [hskew_prod]; nlinarith [hB₀.pos k]
    nlinarith [hB₀.pos i]
  have hcorr_eq :
      (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i) *
          (cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j) ≤ 0 →
        Int.sign (canonicalYSeedCompanion B₀ w i k * canonicalYSeedCompanion B₀ w k j) *
            (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j)⁺ =
          canonicalYSeedCompanion B₀ w i k * canonicalYSeedCompanion B₀ w k j := fun hle ↦ by
    rcases hle.lt_or_eq with hlt | heq
    · have hBp : 0 < matrixAtWord B₀ w i k * matrixAtWord B₀ w k j := by
        have hmul : 0 < d i * (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j) := by
          rw [hskew_prod]; nlinarith [hB₀.pos k]
        nlinarith [hB₀.pos i]
      rw [posPart_eq_self.mpr hBp.le, ← abs_of_pos hBp, abs_mul,
        ← hQ.abs_offDiag i k hi, ← hQ.abs_offDiag k j (Ne.symm hj),
        ← abs_mul, int_sign_mul_abs]
    · have hB0 : matrixAtWord B₀ w i k * matrixAtWord B₀ w k j = 0 := by
        have hmul : d i * (matrixAtWord B₀ w i k * matrixAtWord B₀ w k j) = 0 := by
          rw [hskew_prod, heq, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_left (hB₀.pos i).ne'
      have hA0 : canonicalYSeedCompanion B₀ w i k * canonicalYSeedCompanion B₀ w k j = 0 := by
        rcases mul_eq_zero.mp hB0 with h1 | h2
        · have hAik : canonicalYSeedCompanion B₀ w i k = 0 :=
            abs_eq_zero.mp (by rw [hQ.abs_offDiag i k hi, h1, abs_zero])
          rw [hAik, zero_mul]
        · have hAkj : canonicalYSeedCompanion B₀ w k j = 0 :=
            abs_eq_zero.mp (by rw [hQ.abs_offDiag k j (Ne.symm hj), h2, abs_zero])
          rw [hAkj, mul_zero]
      rw [hB0, hA0, posPart_zero, mul_zero]
  by_cases hpi : 0 < cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i <;>
    by_cases hpj : 0 < cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j
  · have hCi : (ySeedAtWord B₀ (w ++ [k])).cMatrix i = r ((ySeedAtWord B₀ w).cMatrix i) := by
      rw [hri i hi]; simp only [hpi, ↓reduceIte]
    have hCj : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = r ((ySeedAtWord B₀ w).cMatrix j) := by
      rw [hri j hj]; simp only [hpj, ↓reduceIte]
    rw [posPart_eq_zero.mpr (hprod_nonpos (mul_pos hpi hpj).le), mul_zero, sub_zero]
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hCi, hCj,
      cartanBilinForm_weylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
        hB₀.symmetrizes_cartanCounterpart hr_mem,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
  · have hCi : (ySeedAtWord B₀ (w ++ [k])).cMatrix i = r ((ySeedAtWord B₀ w).cMatrix i) := by
      rw [hri i hi]; simp only [hpi, ↓reduceIte]
    have hCj : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = (ySeedAtWord B₀ w).cMatrix j := by
      rw [hri j hj]; simp only [hpj, ↓reduceIte]
    rw [hcorr_eq (mul_nonpos_of_nonneg_of_nonpos hpi.le (not_lt.mp hpj))]
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hCi, hCj, hr_row i,
      cartanBilinForm_sub_left, cartanBilinForm_smul_left,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
    linear_combination canonicalYSeedCompanion B₀ w k j * hQ.symmetrizes i k
  · have hCi : (ySeedAtWord B₀ (w ++ [k])).cMatrix i = (ySeedAtWord B₀ w).cMatrix i := by
      rw [hri i hi]; simp only [hpi, ↓reduceIte]
    have hCj : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = r ((ySeedAtWord B₀ w).cMatrix j) := by
      rw [hri j hj]; simp only [hpj, ↓reduceIte]
    rw [hcorr_eq (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpi) hpj.le)]
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hCi, hCj, hr_row j,
      cartanBilinForm_sub_right, cartanBilinForm_smul_right,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
    ring
  · have hCi : (ySeedAtWord B₀ (w ++ [k])).cMatrix i = (ySeedAtWord B₀ w).cMatrix i := by
      rw [hri i hi]; simp only [hpi, ↓reduceIte]
    have hCj : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = (ySeedAtWord B₀ w).cMatrix j := by
      rw [hri j hj]; simp only [hpj, ↓reduceIte]
    rw [posPart_eq_zero.mpr (hprod_nonpos (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hpi)
      (not_lt.mp hpj))), mul_zero, sub_zero]
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hCi, hCj,
      ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]

/-- Along any mutation step from a real-root `Y`-seed `IsRealRootYSeedAt B₀ d w`, the canonical
integer companion `canonicalYSeedCompanion` evolves by Seven's companion $\varepsilon$-mutation
with sign `ε = cVectorSign ((ySeedAtWord B₀ w).cMatrix k)`. -/
theorem canonicalYSeedCompanion_append_singleton_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) (k : I) :
    canonicalYSeedCompanion B₀ (w ++ [k]) =
      companionMutation (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) k
        (cVectorSign ((ySeedAtWord B₀ w).cMatrix k)) := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  have hQ : IsQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
    hw.isQuasiCartanCompanion
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [companionMutation_apply_self,
      canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt hw k i]
  by_cases hi : i = k
  · subst hi
    rw [companionMutation_apply_row_of_ne (Ne.symm hij)]
    exact canonicalYSeedCompanion_append_singleton_row_of_isRealRootYSeedAt hw (Ne.symm hij)
  by_cases hj : j = k
  · subst hj
    rw [companionMutation_apply_col_of_ne hi]
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [symmetrizes_canonicalYSeedCompanion hB₀ (w ++ [j]) i j,
      canonicalYSeedCompanion_append_singleton_row_of_isRealRootYSeedAt hw hi]
    linear_combination cVectorSign ((ySeedAtWord B₀ w).cMatrix j) *
      Int.sign (matrixAtWord B₀ w j i) * hQ.symmetrizes j i
  · rw [companionMutation_apply_of_ne hij hi hj]
    exact canonicalYSeedCompanion_append_singleton_off_pivot_of_isRealRootYSeedAt hw hi hj

end RealRootCompanionMutation

/-! ### 3. Sign-Compatible Tuples and Signed Companion Mutation Families -/

section SignCompatibleWithSigns

/-- A pair `(B, A)` is *sign-compatible with sign tuple `ε : I → ℤ`* if every `ε i` is `1` or
`-1` and for every `i ≠ j`, `A i j = -|B i j|` when `ε i = ε j` and `A i j = -ε i * B i j`
otherwise. -/
def IsSignCompatibleWithSigns {I : Type*} (B A : Matrix I I ℤ) (ε : I → ℤ) : Prop :=
  (∀ i : I, ε i = 1 ∨ ε i = -1) ∧
    ∀ i j : I, i ≠ j → A i j = if ε i = ε j then -|B i j| else -ε i * B i j

/-- Equivalence unfolding `IsSignCompatibleWithSigns B A ε`. -/
@[grind =]
theorem isSignCompatibleWithSigns_iff {I : Type*} {B A : Matrix I I ℤ} {ε : I → ℤ} :
    IsSignCompatibleWithSigns B A ε ↔
      (∀ i : I, ε i = 1 ∨ ε i = -1) ∧
        ∀ i j : I, i ≠ j → A i j = if ε i = ε j then -|B i j| else -ε i * B i j := Iff.rfl

/-- Every sign-compatible matrix triple `(A, B, C)` is sign-compatible with the tuple of tropical
signs `fun i ↦ cVectorSign (C i)`. -/
theorem IsSignCompatibleCompanion.isSignCompatibleWithSigns {I : Type*} [Fintype I]
    {A B C : Matrix I I ℤ} (h : IsSignCompatibleCompanion A B C) :
    IsSignCompatibleWithSigns B A (fun i ↦ cVectorSign (C i)) :=
  isSignCompatibleWithSigns_iff.mpr
    ⟨fun i ↦ cVectorSign_eq_one_or_neg_one (C i), isSignCompatibleCompanion_iff.mp h⟩

/-- Along a directed arrow `u → v` (`0 < B u v`) with `u ≠ v`, a sign-compatible companion entry
`A u v` is positive if and only if `ε u = -1` and `ε v = 1`. -/
theorem IsSignCompatibleWithSigns.pos_iff_of_hasDiagramArrow {I : Type*} {B A : Matrix I I ℤ}
    {ε : I → ℤ} (h : IsSignCompatibleWithSigns B A ε) {u v : I} (hne : u ≠ v)
    (harr : HasDiagramArrow B u v) : 0 < A u v ↔ ε u = -1 ∧ ε v = 1 := by
  have hBpos : 0 < B u v := (hasDiagramArrow_iff B u v).mp harr
  have ⟨hε, hcomp⟩ := isSignCompatibleWithSigns_iff.mp h
  rw [hcomp u v hne, abs_of_pos hBpos]
  rcases hε u with hu | hu <;> rcases hε v with hv | hv <;> simp [hu, hv] <;> omega

/-- **Arrow-sign exclusion**: for any sign-compatible pair `(B, A)` with sign tuple `ε`, two
composable arrows `u → k → w` (`u ≠ k`, `k ≠ w`) cannot both have positive companion entries
`0 < A u k` and `0 < A k w`. -/
theorem IsSignCompatibleWithSigns.not_both_pos_of_two_arrows {I : Type*} {B A : Matrix I I ℤ}
    {ε : I → ℤ} (h : IsSignCompatibleWithSigns B A ε) {u k w : I}
    (huk : u ≠ k) (hkw : k ≠ w)
    (h1 : HasDiagramArrow B u k) (h2 : HasDiagramArrow B k w) : ¬ (0 < A u k ∧ 0 < A k w) := by
  rintro ⟨hp1, hp2⟩
  have hk1 : ε k = 1 := ((h.pos_iff_of_hasDiagramArrow huk h1).mp hp1).2
  have hk2 : ε k = -1 := ((h.pos_iff_of_hasDiagramArrow hkw h2).mp hp2).1
  omega

end SignCompatibleWithSigns

section SignedCompanionMutationFamily

/-- A *signed companion mutation family* with skew-symmetrizer `d` is a collection `P` of pairs
`(B, A)` of exchange matrices and quasi-Cartan companions that are each sign-compatible with some
sign tuple `ε : I → ℤ` and closed under simultaneous matrix mutation and companion
`η`-mutation (`η ∈ {1, -1}`) at every vertex `k`. -/
@[mk_iff]
structure IsSignedCompanionMutationFamily {I : Type*} [DecidableEq I]
    (d : I → ℤ) (P : Matrix I I ℤ → Matrix I I ℤ → Prop) : Prop where
  /-- Every pair `(B, A)` in `P` consists of a `d`-skew-symmetrizable matrix and a quasi-Cartan
  companion. -/
  isQuasiCartanCompanion : ∀ {B A : Matrix I I ℤ}, P B A → IsQuasiCartanCompanion B A d
  /-- Every pair `(B, A)` in `P` is sign-compatible with some sign tuple `ε : I → ℤ`. -/
  exists_signCompatible :
    ∀ {B A : Matrix I I ℤ}, P B A → ∃ ε : I → ℤ, IsSignCompatibleWithSigns B A ε
  /-- For every `(B, A)` in `P` and every direction `k`, mutating `B` at `k` and mutating `A` by
  `companionMutation B A k η` for some `η ∈ {1, -1}` remains in `P`. -/
  mutate_mem : ∀ {B A : Matrix I I ℤ}, P B A → ∀ k : I,
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ P (squareMatrixMutation B k) (companionMutation B A k η)

/-- A pair `(B, A)` is a *reachable `Y`-seed companion pair* of `B₀` if it equals
`(matrixAtWord B₀ w, canonicalYSeedCompanion B₀ w)` for some mutation word `w : List I`. -/
def IsReachableYSeedCompanionPair {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ B A : Matrix I I ℤ) : Prop :=
  ∃ w : List I, B = matrixAtWord B₀ w ∧ A = canonicalYSeedCompanion B₀ w

/-- Equivalence unfolding `IsReachableYSeedCompanionPair B₀ B A`. -/
@[grind =]
theorem isReachableYSeedCompanionPair_iff {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ B A : Matrix I I ℤ} :
    IsReachableYSeedCompanionPair B₀ B A ↔
      ∃ w : List I, B = matrixAtWord B₀ w ∧ A = canonicalYSeedCompanion B₀ w := Iff.rfl

/-- Every word `w` witnesses `IsReachableYSeedCompanionPair` for its exchange matrix and canonical
companion. -/
theorem isReachableYSeedCompanionPair_word {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (w : List I) :
    IsReachableYSeedCompanionPair B₀ (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) :=
  ⟨w, rfl, rfl⟩

/-- Every real-root `Y`-seed pattern `(B₀, d)` induces a signed companion mutation family on its
reachable `(matrixAtWord B₀ w, canonicalYSeedCompanion B₀ w)` pairs. -/
theorem HasRealRootYSeedPattern.isSignedCompanionMutationFamily {I : Type*} [Fintype I]
    [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ} (h : HasRealRootYSeedPattern B₀ d) :
    IsSignedCompanionMutationFamily d (IsReachableYSeedCompanionPair B₀) where
  isQuasiCartanCompanion := by
    rintro B A hBA
    obtain ⟨w, rfl, rfl⟩ := isReachableYSeedCompanionPair_iff.mp hBA
    exact (hasRealRootYSeedPattern_iff.mp h w).isQuasiCartanCompanion
  exists_signCompatible := by
    rintro B A hBA
    obtain ⟨w, rfl, rfl⟩ := isReachableYSeedCompanionPair_iff.mp hBA
    exact ⟨fun i ↦ cVectorSign ((ySeedAtWord B₀ w).cMatrix i),
      IsSignCompatibleCompanion.isSignCompatibleWithSigns
        (hasRealRootYSeedPattern_iff.mp h w).isSignCompatibleCompanion⟩
  mutate_mem := by
    rintro B A hBA k
    obtain ⟨w, rfl, rfl⟩ := isReachableYSeedCompanionPair_iff.mp hBA
    refine ⟨cVectorSign ((ySeedAtWord B₀ w).cMatrix k), cVectorSign_eq_one_or_neg_one _,
      isReachableYSeedCompanionPair_iff.mpr ⟨w ++ [k], ?_, ?_⟩⟩
    · rw [matrixAtWord_append, matrixAtWord_singleton]
    · exact (canonicalYSeedCompanion_append_singleton_of_isRealRootYSeedAt
        (hasRealRootYSeedPattern_iff.mp h w) k).symm

/-- **Family-level arrow-sign exclusion**: in any pair `(B, A)` of a signed companion mutation
family, two composable directed arrows `u → k → w` cannot both satisfy `0 < A u k` and
`0 < A k w`. -/
theorem IsSignedCompanionMutationFamily.not_both_pos_of_two_arrows {I : Type*} [DecidableEq I]
    {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hBA : P B A)
    {u k w : I} (h1 : HasDiagramArrow B u k) (h2 : HasDiagramArrow B k w) :
    ¬ (0 < A u k ∧ 0 < A k w) := by
  have hB : B.IsSkewSymmetrizer d := (hP.isQuasiCartanCompanion hBA).isSkewSymmetrizer
  have huk : u ≠ k := by
    rintro rfl; have h0 := (hasDiagramArrow_iff B u u).mp h1; rw [hB.apply_self] at h0; omega
  have hkw : k ≠ w := by
    rintro rfl; have h0 := (hasDiagramArrow_iff B k k).mp h2; rw [hB.apply_self] at h0; omega
  obtain ⟨ε, hε⟩ := hP.exists_signCompatible hBA
  exact hε.not_both_pos_of_two_arrows huk hkw h1 h2

/-- **Symmetric arrow-sign exclusion**: in any pair `(B, A)` of a signed companion mutation family,
whenever `0 < B x k * B k y` (so `x → k → y` or `y → k → x`), the entries `A x k` and `A k y`
cannot both be positive. -/
theorem IsSignedCompanionMutationFamily.not_both_pos_of_mul_pos {I : Type*} [DecidableEq I]
    {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hBA : P B A)
    {x k y : I} (hm : 0 < B x k * B k y) : ¬ (0 < A x k ∧ 0 < A k y) := by
  have hQ := hP.isQuasiCartanCompanion hBA
  rcases mul_pos_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hP.not_both_pos_of_two_arrows hBA h1 h2
  · rintro ⟨hp1, hp2⟩
    exact hP.not_both_pos_of_two_arrows hBA
      (hQ.isSkewSymmetrizer.apply_pos_iff.mpr h2) (hQ.isSkewSymmetrizer.apply_pos_iff.mpr h1)
      ⟨hQ.apply_pos_iff.mpr hp2, hQ.apply_pos_iff.mpr hp1⟩

private theorem sq_eq_sq_of_abs_eq {x y : ℤ} (h : |x| = |y|) : x * x = y * y := by
  have hsq : |x| * |x| = |y| * |y| := by rw [h]
  simpa only [abs_mul_abs_self] using hsq

private theorem int_sign_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : Int.sign x * Int.sign x = 1 := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; rfl
  · exact absurd h hx
  · rw [Int.sign_eq_one_of_pos h]; rfl

/-- **Triangle sign identity**: in any pair `(B, A)` of a signed companion mutation family, for
pairwise distinct vertices `i, k, j` forming a directed path or anti-path `0 < B i k * B k j`
closed by a nonzero edge `B i j ≠ 0`, the companion edge signs satisfy
`Int.sign (A i j) * Int.sign (A i k) * Int.sign (A k j) = -Int.sign (B i j) * Int.sign (B i k)`. -/
theorem IsSignedCompanionMutationFamily.triangle_sign_identity {I : Type*} [DecidableEq I]
    {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hBA : P B A)
    {i k j : I} (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j)
    (hm : 0 < B i k * B k j) (hBij : B i j ≠ 0) :
    Int.sign (A i j) * Int.sign (A i k) * Int.sign (A k j) =
      -Int.sign (B i j) * Int.sign (B i k) := by
  have hQ : IsQuasiCartanCompanion B A d := hP.isQuasiCartanCompanion hBA
  obtain ⟨η, -, hBA'⟩ := hP.mutate_mem hBA k
  have hQ' : IsQuasiCartanCompanion (squareMatrixMutation B k) (companionMutation B A k η) d :=
    hP.isQuasiCartanCompanion hBA'
  have hBik_ne : B i k ≠ 0 := left_ne_zero_of_mul hm.ne'
  have hBkj_ne : B k j ≠ 0 := right_ne_zero_of_mul hm.ne'
  have hAik_ne : A i k ≠ 0 :=
    abs_ne_zero.mp (by rw [hQ.abs_offDiag i k hik]; exact abs_ne_zero.mpr hBik_ne)
  have hAkj_ne : A k j ≠ 0 :=
    abs_ne_zero.mp (by rw [hQ.abs_offDiag k j hkj]; exact abs_ne_zero.mpr hBkj_ne)
  have hB'_ij : squareMatrixMutation B k i j = B i j + Int.sign (B i k) * (B i k * B k j) := by
    rw [squareMatrixMutation_apply_of_ne hik hkj.symm]
    rcases mul_pos_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [posPart_eq_self.mpr h1.le, posPart_eq_self.mpr h2.le, negPart_eq_zero.mpr h1.le,
        negPart_eq_zero.mpr h2.le, Int.sign_eq_one_of_pos h1]; ring
    · rw [posPart_eq_zero.mpr h1.le, posPart_eq_zero.mpr h2.le, negPart_eq_neg.mpr h1.le,
        negPart_eq_neg.mpr h2.le, Int.sign_eq_neg_one_of_neg h1]; ring
  have hA'_ij : companionMutation B A k η i j =
      A i j - Int.sign (A i k * A k j) * (B i k * B k j) := by
    rw [companionMutation_apply_of_ne hij hik hkj.symm, posPart_eq_self.mpr hm.le]
  have hsq : A i j * A i j = B i j * B i j := sq_eq_sq_of_abs_eq (hQ.abs_offDiag i j hij)
  have hsq' : companionMutation B A k η i j * companionMutation B A k η i j =
      squareMatrixMutation B k i j * squareMatrixMutation B k i j :=
    sq_eq_sq_of_abs_eq (hQ'.abs_offDiag i j hij)
  rw [hA'_ij, hB'_ij] at hsq'
  have hsA2 : Int.sign (A i k * A k j) * Int.sign (A i k * A k j) = 1 :=
    int_sign_sq_of_ne_zero (mul_ne_zero hAik_ne hAkj_ne)
  have hsB2 : Int.sign (B i k) * Int.sign (B i k) = 1 := int_sign_sq_of_ne_zero hBik_ne
  have hlin : (A i j * Int.sign (A i k * A k j) + B i j * Int.sign (B i k)) *
      (2 * (B i k * B k j)) = 0 := by
    linear_combination -hsq' + hsq + (B i k * B k j) * (B i k * B k j) * (hsA2 - hsB2)
  have hcancel : A i j * (Int.sign (A i k) * Int.sign (A k j)) + B i j * Int.sign (B i k) = 0 := by
    rw [← Int.sign_mul]
    exact (mul_eq_zero.mp hlin).resolve_right (by omega)
  have hAij_eq : A i j = Int.sign (A i j) * |B i j| := by
    rw [← hQ.abs_offDiag i j hij, int_sign_mul_abs]
  have hBij_eq : B i j = Int.sign (B i j) * |B i j| := (int_sign_mul_abs (B i j)).symm
  have hmul_abs : |B i j| * (Int.sign (A i j) * Int.sign (A i k) * Int.sign (A k j)) =
      |B i j| * (-Int.sign (B i j) * Int.sign (B i k)) := by
    linear_combination hcancel - Int.sign (A i k) * Int.sign (A k j) * hAij_eq -
      Int.sign (B i k) * hBij_eq
  exact mul_left_cancel₀ (abs_pos.mpr hBij).ne' hmul_abs

end SignedCompanionMutationFamily

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private def b2CompanionWitnessMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0

/-- Nontrivial positive witness on `Fin 2` (type $B_2$): the reachable `Y`-seed companion pairs of
a nonzero skew-symmetrizable matrix form a nonempty signed companion mutation family. -/
theorem exists_nontrivial_isSignedCompanionMutationFamily_fin_two :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧ B₀.IsSkewSymmetrizer d ∧
        IsSignedCompanionMutationFamily d (IsReachableYSeedCompanionPair B₀) ∧
        IsReachableYSeedCompanionPair B₀ B₀ (cartanCounterpart B₀) := by
  have hB₀ : b2CompanionWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  have hne : b2CompanionWitnessMatrix ≠ 0 := fun h ↦ by
    have h01 : b2CompanionWitnessMatrix 0 1 = 0 := by rw [h]; rfl
    simp [b2CompanionWitnessMatrix] at h01
  refine ⟨b2CompanionWitnessMatrix, ![2, 1], hne, hB₀,
    HasRealRootYSeedPattern.isSignedCompanionMutationFamily
      (hasRealRootYSeedPattern_of_card_le_two (by decide) hB₀),
    isReachableYSeedCompanionPair_iff.mpr ⟨[], rfl, (canonicalYSeedCompanion_nil _).symm⟩⟩

/-- Nontrivial negative witness on `Fin 2`: a nonempty family of valid sign-compatible quasi-Cartan
companions of type $B_2$ that fails `IsSignedCompanionMutationFamily` because it is not closed
under mutation. -/
theorem exists_not_isSignedCompanionMutationFamily_fin_two :
    ∃ (d : Fin 2 → ℤ)
      (P : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ → Prop),
      (∃ B A, P B A) ∧
      (∀ B A, P B A → IsQuasiCartanCompanion B A d) ∧
      (∀ B A, P B A → ∃ ε : Fin 2 → ℤ, IsSignCompatibleWithSigns B A ε) ∧
      ¬ IsSignedCompanionMutationFamily d P := by
  have hB₀ : b2CompanionWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  let P : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ → Prop :=
    fun B A ↦ B = b2CompanionWitnessMatrix ∧ A = cartanCounterpart b2CompanionWitnessMatrix
  refine ⟨![2, 1], P,
    ⟨b2CompanionWitnessMatrix, cartanCounterpart b2CompanionWitnessMatrix, rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact isQuasiCartanCompanion_cartanCounterpart hB₀
  · rintro _ _ ⟨rfl, rfl⟩
    have hsc := isSignCompatibleCompanion_cartanCounterpart_one b2CompanionWitnessMatrix
    exact ⟨fun i ↦ cVectorSign ((1 : Matrix (Fin 2) (Fin 2) ℤ) i),
      IsSignCompatibleCompanion.isSignCompatibleWithSigns hsc⟩
  · intro hP
    obtain ⟨η, -, hmut⟩ := hP.mutate_mem ⟨rfl, rfl⟩ (0 : Fin 2)
    have h01 := congrFun (congrFun hmut.1 0) 1
    simp [squareMatrixMutation_apply_row, b2CompanionWitnessMatrix] at h01

end Witnesses

end PaperLib.Algebra.ClusterScattering
