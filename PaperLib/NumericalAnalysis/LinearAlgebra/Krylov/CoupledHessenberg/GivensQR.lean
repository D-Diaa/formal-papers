module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.CoupledHessenberg.BlockArnoldi

/-!
# Four-Step Signed Givens Elimination and Coupled Block-Hessenberg QR

This module develops four-step signed planar Givens QR elimination for coupled block-Hessenberg
matrices over any `RCLike` scalar field (`ℝ` or `ℂ`):

1. **Signed planar Givens transformations (`Matrix.givensReflection`)**: determinant-`-1` unitary
   `2 × 2` Givens transformations with real nonnegative target entry (genuine orthogonal
   reflections over `ℝ`).
2. **Four-step Givens elimination (`Matrix.fourGivensElim`)**: elimination of the coupled `4 × 2`
   block-Hessenberg column pair `[[r₁₁, r₁₂], [r₂₁, r₂₂], [0, h], [f, 0]]` into upper-trapezoidal
   form with nonnegative real diagonal entries using four determinant-`-1` unitary Givens steps on
   rows `(0, 1)`, `(0, 3)`, `(1, 2)`, `(1, 3)`, together with exact diagonal norm bounds
   (`‖f‖ ≤ RCLike.re (R 0 0)` and `‖h‖ ≤ RCLike.re (R 1 1)`).
3. **Inductive coupled block-Hessenberg QR (`Matrix.IsCoupledBlockHessenberg`)**: inductive QR
   factorization `M = Q * R` of `(2 * (k + 1)) × (2 * k)` coupled block-Hessenberg matrices
   (including `blockHessenberg H F + blockRegShift (k + 1) k lam mu`) and residual norm
   preservation `‖z - M y‖₂ = ‖Qᴴ z - R y‖₂`.

## Main declarations

- `Matrix.givensReflection`, `Matrix.givensReflection_def`,
  `Matrix.givensReflection_mem_unitaryGroup`, `Matrix.det_givensReflection`,
  `Matrix.givensReflection_mulVec`, `Matrix.givensReflection_mul`.
- `Matrix.fourGivensElim`, `Matrix.fourGivensElim_def`,
  `Matrix.fourGivensElim_fst_mem_unitaryGroup`, `Matrix.fourGivensElim_mul`,
  `Matrix.fourGivensElim_snd_isUpperTrapezoidal`, `Matrix.fourGivensElim_snd_diag_bounds`.
- `Matrix.IsCoupledBlockHessenberg`, `Matrix.isCoupledBlockHessenberg_def`,
  `Matrix.isCoupledBlockHessenberg_iff`, `Matrix.isCoupledBlockHessenberg_blockHessenberg_add`,
  `Matrix.exists_qr_of_isCoupledBlockHessenberg`, `Matrix.norm_sub_eq_of_qr_factorization`.
-/

public section

open scoped Matrix InnerProductSpace

namespace Matrix

section GivensReflection

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Signed planar Givens transformation `J₂ * G(0, 1, c(a, b), s(a, b)) ∈ U(2)` with determinant
`-1` sending `![a, b]` to `![√(‖a‖² + ‖b‖²), 0]`. Over `ℝ` (or whenever `RCLike.im a = 0`), this is
a Hermitian unitary reflection; over `ℂ` in general it is a determinant-`-1` unitary Givens
transformation. -/
@[expose]
noncomputable def givensReflection (a b : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.diagonal ![1, -1] * givensMatrix 0 1 (givensCos a b) (givensSin a b)

/-- Definitional expansion of `Matrix.givensReflection`. -/
theorem givensReflection_def (a b : 𝕜) :
    givensReflection a b =
      Matrix.diagonal ![1, -1] * givensMatrix 0 1 (givensCos a b) (givensSin a b) := rfl

private lemma diagonal_sign_mem_unitaryGroup {n : ℕ} (s : Fin n → 𝕜)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Matrix.diagonal s ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [Ne.symm hl])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rcases hs i with h | h <;> simp [conjTranspose_apply, h]
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : l = i
    · subst hli
      simp [Ne.symm hij]
    · simp [diagonal_apply, Ne.symm hli]

/-- Every `Matrix.givensReflection a b` belongs to `Matrix.unitaryGroup (Fin 2) 𝕜`. -/
theorem givensReflection_mem_unitaryGroup (a b : 𝕜) :
    givensReflection a b ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
  refine Submonoid.mul_mem _ (diagonal_sign_mem_unitaryGroup ![1, -1] fun i ↦ ?_)
    (givensMatrix_mem_unitaryGroup Fin.zero_ne_one (norm_sq_givensCos_add_norm_sq_givensSin a b))
  fin_cases i <;> simp

/-- Every `Matrix.givensReflection a b` has determinant `-1`. -/
theorem det_givensReflection (a b : 𝕜) : (givensReflection a b).det = -1 := by
  rw [givensReflection_def, det_mul, det_diagonal, Fin.prod_univ_two,
    det_givensMatrix Fin.zero_ne_one (norm_sq_givensCos_add_norm_sq_givensSin a b)]
  simp

/-- Action of `Matrix.givensReflection a b` on `![a, b]`: annihilates the second coordinate and
compresses the first to the nonnegative real norm `√(‖a‖² + ‖b‖²)`. -/
@[simp]
theorem givensReflection_mulVec (a b : 𝕜) :
    givensReflection a b *ᵥ ![a, b] = ![(Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜), 0] := by
  ext i
  rw [givensReflection_def, mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two, givensCos_mul_add_givensSin_mul]
  · have h := neg_star_givensSin_mul_add_star_givensCos_mul a b
    have h1 : star (givensSin a b) * a - star (givensCos a b) * b = 0 := by
      calc star (givensSin a b) * a - star (givensCos a b) * b
          = -(-star (givensSin a b) * a + star (givensCos a b) * b) := by ring
        _ = 0 := by rw [h, neg_zero]
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using h1

/-- Left multiplication by `Matrix.givensReflection a b` on any `2 × k` matrix whose first
column equals `(a, b)ᵀ`. -/
theorem givensReflection_mul {k : ℕ} (a b : 𝕜) (M : Matrix (Fin 2) (Fin k) 𝕜)
    (hk : 0 < k) (h0 : M 0 ⟨0, hk⟩ = a) (h1 : M 1 ⟨0, hk⟩ = b) :
    (givensReflection a b * M) 0 ⟨0, hk⟩ = (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) ∧
      (givensReflection a b * M) 1 ⟨0, hk⟩ = 0 := by
  have hcol : M.col ⟨0, hk⟩ = ![a, b] := by
    ext i; fin_cases i <;> simp [col_apply, h0, h1]
  have hmul : ∀ i : Fin 2, (givensReflection a b * M) i ⟨0, hk⟩ =
      (givensReflection a b *ᵥ M.col ⟨0, hk⟩) i := fun i ↦ by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmul 0, hmul 1, hcol, givensReflection_mulVec]
  simp

end GivensReflection

section FourGivensElim

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Elementary signed planar Givens transformation `J_q * G(p, q, c(a, b), s(a, b)) ∈ U(n)` acting
on rows `(p, q)` with target `(a, b)`. -/
@[expose, irreducible]
noncomputable def givensStep {n : ℕ} (p q : Fin n) (a b : 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.diagonal (fun i ↦ if i = q then -1 else 1) *
    givensMatrix p q (givensCos a b) (givensSin a b)

/-- Definitional expansion of `Matrix.givensStep`. -/
theorem givensStep_def {n : ℕ} (p q : Fin n) (a b : 𝕜) :
    givensStep p q a b =
      Matrix.diagonal (fun i ↦ if i = q then -1 else 1) *
        givensMatrix p q (givensCos a b) (givensSin a b) := by
  unfold givensStep; rfl

private lemma givensStep_mem_unitaryGroup {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a b : 𝕜) :
    givensStep p q a b ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  unfold givensStep
  exact Submonoid.mul_mem _
    (diagonal_sign_mem_unitaryGroup (fun i ↦ if i = q then -1 else 1) fun i ↦ by
      split_ifs <;> simp)
    (givensMatrix_mem_unitaryGroup hpq (norm_sq_givensCos_add_norm_sq_givensSin a b))

private lemma givensStep_mulVec_of_ne {n : ℕ} {p q i : Fin n} (hip : i ≠ p) (hiq : i ≠ q)
    (a b : 𝕜) (v : Fin n → 𝕜) :
    (givensStep p q a b *ᵥ v) i = v i := by
  unfold givensStep
  rw [← mulVec_mulVec, mulVec_diagonal]
  simp only [hiq, ↓reduceIte, one_mul]
  rw [mulVec, dotProduct, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [givensMatrix_apply_of_ne_row hip hiq]; simp [Ne.symm hj])
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem), givensMatrix_apply_of_ne_row hip hiq]
  simp

private lemma givensStep_mulVec_p {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (v : Fin n → 𝕜) :
    (givensStep p q (v p) (v q) *ᵥ v) p = (Real.sqrt (‖v p‖ ^ 2 + ‖v q‖ ^ 2) : 𝕜) := by
  unfold givensStep
  rw [← mulVec_mulVec, mulVec_diagonal]
  simp only [hpq, ↓reduceIte, one_mul]
  rw [mulVec, dotProduct, Finset.sum_eq_add p q hpq (fun j _ hjp ↦ by
    have : givensMatrix p q (givensCos (v p) (v q)) (givensSin (v p) (v q)) p j = 0 := by
      rw [givensMatrix_apply_of_ne_col hjp.1 hjp.2]; simp [Ne.symm hjp.1]
    rw [this, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [hpq, givensCos_mul_add_givensSin_mul]

private lemma givensStep_mulVec_q {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (v : Fin n → 𝕜) :
    (givensStep p q (v p) (v q) *ᵥ v) q = 0 := by
  unfold givensStep
  rw [← mulVec_mulVec, mulVec_diagonal]
  simp only [↓reduceIte, neg_mul, one_mul]
  rw [mulVec, dotProduct, Finset.sum_eq_add p q hpq (fun j _ hjp ↦ by
    have : givensMatrix p q (givensCos (v p) (v q)) (givensSin (v p) (v q)) q j = 0 := by
      rw [givensMatrix_apply_of_ne_col hjp.1 hjp.2]; simp [Ne.symm hjp.2]
    rw [this, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have h := neg_star_givensSin_mul_add_star_givensCos_mul (v p) (v q)
  rw [givensMatrix_apply_qp hpq, givensMatrix_apply_qq hpq]
  linear_combination -h

private lemma givensStep_mulVec_eq_self_of_zero {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (a b : 𝕜) {v : Fin n → 𝕜} (hp0 : v p = 0) (hq0 : v q = 0) :
    givensStep p q a b *ᵥ v = v := by
  ext i
  by_cases hip : i = p
  · rw [hip]
    unfold givensStep
    rw [← mulVec_mulVec, mulVec_diagonal]
    simp only [hpq, ↓reduceIte, one_mul]
    rw [mulVec, dotProduct, Finset.sum_eq_add p q hpq (fun j _ hjp ↦ by
      have : givensMatrix p q (givensCos a b) (givensSin a b) p j = 0 := by
        rw [givensMatrix_apply_of_ne_col hjp.1 hjp.2]; simp [Ne.symm hjp.1]
      rw [this, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h), hp0, hq0]
    simp
  · by_cases hiq : i = q
    · rw [hiq]
      unfold givensStep
      rw [← mulVec_mulVec, mulVec_diagonal]
      simp only [↓reduceIte, neg_mul, one_mul]
      rw [mulVec, dotProduct, Finset.sum_eq_add p q hpq (fun j _ hjp ↦ by
        have : givensMatrix p q (givensCos a b) (givensSin a b) q j = 0 := by
          rw [givensMatrix_apply_of_ne_col hjp.1 hjp.2]; simp [Ne.symm hjp.2]
        rw [this, zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h), hp0, hq0]
      simp
    · exact givensStep_mulVec_of_ne hip hiq a b v

/-- Four-step signed planar Givens QR elimination of the coupled `4 × 2` block-Hessenberg matrix
`Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]`, returning `(Q, R)` with `Q ∈ U(4)`,
upper-trapezoidal `R` with nonnegative real diagonal entries, and
`Q * R = Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]`. -/
@[expose]
noncomputable def fourGivensElim (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    Matrix (Fin 4) (Fin 4) 𝕜 × Matrix (Fin 4) (Fin 2) 𝕜 :=
  let M₀ : Matrix (Fin 4) (Fin 2) 𝕜 := Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]
  let G₁ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 1 r₁₁ r₂₁
  let M₁ := G₁ * M₀
  let G₂ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 3 (M₁ 0 0) (M₁ 3 0)
  let M₂ := G₂ * M₁
  let G₃ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 2 (M₂ 1 1) (M₂ 2 1)
  let M₃ := G₃ * M₂
  let G₄ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 3 (M₃ 1 1) (M₃ 3 1)
  let M₄ := G₄ * M₃
  ((G₄ * G₃ * G₂ * G₁)ᴴ, M₄)

/-- Definitional expansion of `Matrix.fourGivensElim` into four sequential signed Givens steps. -/
theorem fourGivensElim_def (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f =
      let M₀ : Matrix (Fin 4) (Fin 2) 𝕜 := Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]
      let G₁ := givensStep 0 1 r₁₁ r₂₁
      let M₁ := G₁ * M₀
      let G₂ := givensStep 0 3 (M₁ 0 0) (M₁ 3 0)
      let M₂ := G₂ * M₁
      let G₃ := givensStep 1 2 (M₂ 1 1) (M₂ 2 1)
      let M₃ := G₃ * M₂
      let G₄ := givensStep 1 3 (M₃ 1 1) (M₃ 3 1)
      let M₄ := G₄ * M₃
      ((G₄ * G₃ * G₂ * G₁)ᴴ, M₄) := rfl

/-- The `Q` factor of `Matrix.fourGivensElim` belongs to `Matrix.unitaryGroup (Fin 4) 𝕜`. -/
theorem fourGivensElim_fst_mem_unitaryGroup (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).1 ∈ Matrix.unitaryGroup (Fin 4) 𝕜 := by
  dsimp only [fourGivensElim]
  set M₀ : Matrix (Fin 4) (Fin 2) 𝕜 := Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]
  set G₁ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 1 r₁₁ r₂₁
  set M₁ := G₁ * M₀
  set G₂ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 3 (M₁ 0 0) (M₁ 3 0)
  set M₂ := G₂ * M₁
  set G₃ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 2 (M₂ 1 1) (M₂ 2 1)
  set M₃ := G₃ * M₂
  set G₄ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 3 (M₃ 1 1) (M₃ 3 1)
  have h₁ : G₁ ∈ Matrix.unitaryGroup (Fin 4) 𝕜 := givensStep_mem_unitaryGroup (by decide) r₁₁ r₂₁
  have h₂ : G₂ ∈ Matrix.unitaryGroup (Fin 4) 𝕜 :=
    givensStep_mem_unitaryGroup (by decide) (M₁ 0 0) (M₁ 3 0)
  have h₃ : G₃ ∈ Matrix.unitaryGroup (Fin 4) 𝕜 :=
    givensStep_mem_unitaryGroup (by decide) (M₂ 1 1) (M₂ 2 1)
  have h₄ : G₄ ∈ Matrix.unitaryGroup (Fin 4) 𝕜 :=
    givensStep_mem_unitaryGroup (by decide) (M₃ 1 1) (M₃ 3 1)
  rw [← star_eq_conjTranspose]
  exact Unitary.star_mem
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ h₄ h₃) h₂) h₁)

/-- Reconstruction identity for `Matrix.fourGivensElim`:
`Q * R = Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]`. -/
theorem fourGivensElim_mul (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).1 * (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).2 =
      Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]] := by
  have hQ := mem_unitaryGroup_iff.mp (fourGivensElim_fst_mem_unitaryGroup r₁₁ r₁₂ r₂₁ r₂₂ h f)
  rw [star_eq_conjTranspose] at hQ
  calc (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).1 * (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).2
      = ((fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).1 *
          ((fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).1)ᴴ) *
            Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]] := by
        simp only [fourGivensElim, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]] := by rw [hQ, Matrix.one_mul]

private lemma fourGivensElim_snd_details (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    let R := (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).2
    R.IsUpperTrapezoidal ∧
      RCLike.re (R 0 0) = Real.sqrt (‖r₁₁‖ ^ 2 + ‖r₂₁‖ ^ 2 + ‖f‖ ^ 2) ∧
      RCLike.im (R 0 0) = 0 ∧
      (0 ≤ RCLike.re (R 1 1) ∧ RCLike.im (R 1 1) = 0) ∧
      ‖h‖ ≤ RCLike.re (R 1 1) := by
  dsimp only [fourGivensElim]
  set M₀ : Matrix (Fin 4) (Fin 2) 𝕜 := Matrix.of ![![r₁₁, r₁₂], ![r₂₁, r₂₂], ![0, h], ![f, 0]]
  set G₁ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 1 r₁₁ r₂₁
  set M₁ := G₁ * M₀
  set G₂ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 0 3 (M₁ 0 0) (M₁ 3 0)
  set M₂ := G₂ * M₁
  set G₃ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 2 (M₂ 1 1) (M₂ 2 1)
  set M₃ := G₃ * M₂
  set G₄ : Matrix (Fin 4) (Fin 4) 𝕜 := givensStep 1 3 (M₃ 1 1) (M₃ 3 1)
  set M₄ := G₄ * M₃
  have hcol : ∀ (G : Matrix (Fin 4) (Fin 4) 𝕜) (M : Matrix (Fin 4) (Fin 2) 𝕜) (j : Fin 2)
      (i : Fin 4), (G * M) i j = (G *ᵥ M.col j) i := fun G M j i ↦ by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  have hM₁_mul : ∀ i j, M₁ i j = (G₁ *ᵥ M₀.col j) i := fun i j ↦ hcol G₁ M₀ j i
  have hM₂_mul : ∀ i j, M₂ i j = (G₂ *ᵥ M₁.col j) i := fun i j ↦ hcol G₂ M₁ j i
  have hM₃_mul : ∀ i j, M₃ i j = (G₃ *ᵥ M₂.col j) i := fun i j ↦ hcol G₃ M₂ j i
  have hM₄_mul : ∀ i j, M₄ i j = (G₄ *ᵥ M₃.col j) i := fun i j ↦ hcol G₄ M₃ j i
  have hM₁_00 : M₁ 0 0 = (Real.sqrt (‖r₁₁‖ ^ 2 + ‖r₂₁‖ ^ 2) : 𝕜) := by
    rw [hM₁_mul]; exact givensStep_mulVec_p (by decide) (M₀.col 0)
  have hM₁_10 : M₁ 1 0 = 0 := by
    rw [hM₁_mul]; exact givensStep_mulVec_q (by decide) (M₀.col 0)
  have hM₁_20 : M₁ 2 0 = 0 := by
    rw [hM₁_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; simp [M₀]
  have hM₁_30 : M₁ 3 0 = f := by
    rw [hM₁_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; simp [M₀]
  have hM₁_21 : M₁ 2 1 = h := by
    rw [hM₁_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; simp [M₀]
  have hM₂_00 : M₂ 0 0 = (Real.sqrt (‖M₁ 0 0‖ ^ 2 + ‖M₁ 3 0‖ ^ 2) : 𝕜) := by
    rw [hM₂_mul]; exact givensStep_mulVec_p (by decide) (M₁.col 0)
  have hM₂_10 : M₂ 1 0 = 0 := by
    rw [hM₂_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; exact hM₁_10
  have hM₂_20 : M₂ 2 0 = 0 := by
    rw [hM₂_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; exact hM₁_20
  have hM₂_30 : M₂ 3 0 = 0 := by
    rw [hM₂_mul]; exact givensStep_mulVec_q (by decide) (M₁.col 0)
  have hM₂_21 : M₂ 2 1 = h := by
    rw [hM₂_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; exact hM₁_21
  have hM₃_col0 : M₃.col 0 = M₂.col 0 := by
    ext i; rw [col_apply, hM₃_mul]
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    have h0 := givensStep_mulVec_eq_self_of_zero h12 (M₂ 1 1) (M₂ 2 1)
      (v := M₂.col 0) hM₂_10 hM₂_20
    exact congr_fun h0 i
  have hM₃_00 : M₃ 0 0 = M₂ 0 0 := congr_fun hM₃_col0 0
  have hM₃_10 : M₃ 1 0 = 0 := by simpa [col_apply] using (congr_fun hM₃_col0 1).trans hM₂_10
  have hM₃_20 : M₃ 2 0 = 0 := by simpa [col_apply] using (congr_fun hM₃_col0 2).trans hM₂_20
  have hM₃_30 : M₃ 3 0 = 0 := by simpa [col_apply] using (congr_fun hM₃_col0 3).trans hM₂_30
  have hM₃_11 : M₃ 1 1 = (Real.sqrt (‖M₂ 1 1‖ ^ 2 + ‖M₂ 2 1‖ ^ 2) : 𝕜) := by
    rw [hM₃_mul]; exact givensStep_mulVec_p (by decide) (M₂.col 1)
  have hM₃_21 : M₃ 2 1 = 0 := by
    rw [hM₃_mul]; exact givensStep_mulVec_q (by decide) (M₂.col 1)
  have hM₄_col0 : M₄.col 0 = M₃.col 0 := by
    ext i; rw [col_apply, hM₄_mul]
    have h13 : (1 : Fin 4) ≠ 3 := by decide
    have h0 := givensStep_mulVec_eq_self_of_zero h13 (M₃ 1 1) (M₃ 3 1)
      (v := M₃.col 0) hM₃_10 hM₃_30
    exact congr_fun h0 i
  have hM₄_00 : M₄ 0 0 = (Real.sqrt (‖r₁₁‖ ^ 2 + ‖r₂₁‖ ^ 2 + ‖f‖ ^ 2) : 𝕜) := by
    have hnorm1 : ‖M₁ 0 0‖ ^ 2 = ‖r₁₁‖ ^ 2 + ‖r₂₁‖ ^ 2 := by
      rw [hM₁_00, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (by positivity)]
    have h40 : M₄ 0 0 = M₃ 0 0 := congr_fun hM₄_col0 0
    rw [h40, hM₃_00, hM₂_00, hnorm1, hM₁_30]
  have hM₄_10 : M₄ 1 0 = 0 := (congr_fun hM₄_col0 1).trans hM₃_10
  have hM₄_20 : M₄ 2 0 = 0 := (congr_fun hM₄_col0 2).trans hM₃_20
  have hM₄_30 : M₄ 3 0 = 0 := (congr_fun hM₄_col0 3).trans hM₃_30
  have hM₄_11 : M₄ 1 1 = (Real.sqrt (‖M₃ 1 1‖ ^ 2 + ‖M₃ 3 1‖ ^ 2) : 𝕜) := by
    rw [hM₄_mul]; exact givensStep_mulVec_p (by decide) (M₃.col 1)
  have hM₄_21 : M₄ 2 1 = 0 := by
    rw [hM₄_mul, givensStep_mulVec_of_ne (by decide) (by decide)]; exact hM₃_21
  have hM₄_31 : M₄ 3 1 = 0 := by
    rw [hM₄_mul]; exact givensStep_mulVec_q (by decide) (M₃.col 1)
  refine ⟨isUpperTrapezoidal_iff.mpr fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases j
    · fin_cases i <;> simp at hij
      · exact hM₄_10
      · exact hM₄_20
      · exact hM₄_30
    · fin_cases i <;> simp at hij
      · exact hM₄_21
      · exact hM₄_31
  · rw [hM₄_00, RCLike.ofReal_re]
  · rw [hM₄_00, RCLike.ofReal_im]
  · rw [hM₄_11]; exact ⟨by simp [Real.sqrt_nonneg], by simp⟩
  · rw [hM₄_11, RCLike.ofReal_re]
    have hh1 : ‖h‖ ^ 2 ≤ ‖M₃ 1 1‖ ^ 2 := by
      rw [hM₃_11, RCLike.norm_ofReal, sq_abs, Real.sq_sqrt (by positivity), hM₂_21]
      linarith [sq_nonneg ‖M₂ 1 1‖]
    calc ‖h‖ = Real.sqrt (‖h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg h)).symm
      _ ≤ Real.sqrt (‖M₃ 1 1‖ ^ 2 + ‖M₃ 3 1‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖M₃ 3 1‖])

/-- The `R` factor of `Matrix.fourGivensElim` is upper-trapezoidal with nonnegative real diagonal
entries `R 0 0` and `R 1 1`. -/
theorem fourGivensElim_snd_isUpperTrapezoidal (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    let R := (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).2
    R.IsUpperTrapezoidal ∧
      (0 ≤ RCLike.re (R 0 0) ∧ RCLike.im (R 0 0) = 0) ∧
      (0 ≤ RCLike.re (R 1 1) ∧ RCLike.im (R 1 1) = 0) := by
  obtain ⟨htrap, hre0, him0, h1, -⟩ := fourGivensElim_snd_details r₁₁ r₁₂ r₂₁ r₂₂ h f
  exact ⟨htrap, ⟨by rw [hre0]; exact Real.sqrt_nonneg _, him0⟩, h1⟩

/-- Exact diagonal norm formula and entry lower bounds for `Matrix.fourGivensElim`:
`re (R 0 0) = √(‖r₁₁‖² + ‖r₂₁‖² + ‖f‖²)`, dominating `‖r₁₁‖`, `‖r₂₁‖`, `‖f‖`, while
`‖h‖ ≤ re (R 1 1)`. -/
theorem fourGivensElim_snd_diag_bounds (r₁₁ r₁₂ r₂₁ r₂₂ h f : 𝕜) :
    let R := (fourGivensElim r₁₁ r₁₂ r₂₁ r₂₂ h f).2
    RCLike.re (R 0 0) = Real.sqrt (‖r₁₁‖ ^ 2 + ‖r₂₁‖ ^ 2 + ‖f‖ ^ 2) ∧
      ‖r₁₁‖ ≤ RCLike.re (R 0 0) ∧ ‖r₂₁‖ ≤ RCLike.re (R 0 0) ∧
      ‖f‖ ≤ RCLike.re (R 0 0) ∧ ‖h‖ ≤ RCLike.re (R 1 1) := by
  obtain ⟨-, hre0, -, -, hh1⟩ := fourGivensElim_snd_details r₁₁ r₁₂ r₂₁ r₂₂ h f
  refine ⟨hre0, ?_, ?_, ?_, hh1⟩
  · rw [hre0]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg r₁₁)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖r₂₁‖, sq_nonneg ‖f‖])
  · rw [hre0]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg r₂₁)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖r₁₁‖, sq_nonneg ‖f‖])
  · rw [hre0]; conv_lhs => rw [← Real.sqrt_sq (norm_nonneg f)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖r₁₁‖, sq_nonneg ‖r₂₁‖])

end FourGivensElim

section CoupledBlockHessenbergQR

/-- A `(2 * (k + 1)) × (2 * k)` matrix `M` is *coupled block-Hessenberg* if it is `2`-block
upper-Hessenberg and the diagonal entries `(2j + 2, 2j)` and `(2j + 3, 2j + 1)` of every
subdiagonal `2 × 2` block vanish. -/
@[expose]
def IsCoupledBlockHessenberg {k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) R) : Prop :=
  M.IsBlockUpperHessenberg 2 ∧
    ∀ (i : Fin (2 * (k + 1))) (j : Fin (2 * k)),
      (i : ℕ) / 2 = (j : ℕ) / 2 + 1 → (i : ℕ) % 2 = (j : ℕ) % 2 → M i j = 0

/-- Definitional expansion of `Matrix.IsCoupledBlockHessenberg`. -/
theorem isCoupledBlockHessenberg_def {k : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) R) :
    M.IsCoupledBlockHessenberg ↔ M.IsBlockUpperHessenberg 2 ∧
      ∀ (i : Fin (2 * (k + 1))) (j : Fin (2 * k)),
        (i : ℕ) / 2 = (j : ℕ) / 2 + 1 → (i : ℕ) % 2 = (j : ℕ) % 2 → M i j = 0 := Iff.rfl

/-- Entrywise characterization of `Matrix.IsCoupledBlockHessenberg`. -/
theorem isCoupledBlockHessenberg_iff {k : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) R} :
    M.IsCoupledBlockHessenberg ↔ M.IsBlockUpperHessenberg 2 ∧
      ∀ (i : Fin (2 * (k + 1))) (j : Fin (2 * k)),
        (i : ℕ) / 2 = (j : ℕ) / 2 + 1 → (i : ℕ) % 2 = (j : ℕ) % 2 → M i j = 0 := Iff.rfl

/-- Every `blockHessenberg H F + blockRegShift (k + 1) k lam mu` obtained from rectangular
upper-Hessenberg `H, F` is coupled block-Hessenberg. -/
theorem isCoupledBlockHessenberg_blockHessenberg_add {k : ℕ} {R : Type*} [AddZeroClass R]
    (lam mu : R) {H F : Matrix (Fin (k + 1)) (Fin k) R}
    (hH : H.IsRectUpperHessenberg) (hF : F.IsRectUpperHessenberg) :
    (blockHessenberg H F + blockRegShift (k + 1) k lam mu).IsCoupledBlockHessenberg := by
  refine ⟨isBlockUpperHessenberg_two_blockHessenberg_add lam mu hH hF, fun r c hdiv hmod ↦ ?_⟩
  rw [Matrix.add_apply, blockHessenberg_apply, blockRegShift_apply]
  have hr_inl : ∀ i : Fin (k + 1), (paigeEquiv (k + 1)).symm r = Sum.inl i →
      (i : ℕ) = (r : ℕ) / 2 ∧ (r : ℕ) % 2 = 0 := fun i hi ↦ by
    have hr := (paigeEquiv (k + 1)).symm_apply_eq.mp hi; rw [hr]; simp
  have hr_inr : ∀ i : Fin (k + 1), (paigeEquiv (k + 1)).symm r = Sum.inr i →
      (i : ℕ) = (r : ℕ) / 2 ∧ (r : ℕ) % 2 = 1 := fun i hi ↦ by
    have hr := (paigeEquiv (k + 1)).symm_apply_eq.mp hi; rw [hr]; simp; omega
  have hc_inl : ∀ j : Fin k, (paigeEquiv k).symm c = Sum.inl j →
      (j : ℕ) = (c : ℕ) / 2 ∧ (c : ℕ) % 2 = 0 := fun j hj ↦ by
    have hc := (paigeEquiv k).symm_apply_eq.mp hj; rw [hc]; simp
  have hc_inr : ∀ j : Fin k, (paigeEquiv k).symm c = Sum.inr j →
      (j : ℕ) = (c : ℕ) / 2 ∧ (c : ℕ) % 2 = 1 := fun j hj ↦ by
    have hc := (paigeEquiv k).symm_apply_eq.mp hj; rw [hc]; simp; omega
  cases hr : (paigeEquiv (k + 1)).symm r with
  | inl i => cases hc : (paigeEquiv k).symm c with
    | inl j =>
      have hne : (i : ℕ) ≠ (j : ℕ) := by
        rw [(hr_inl i hr).1, (hc_inl j hc).1]; omega
      simp [hne]
    | inr j => exfalso; linarith [(hr_inl i hr).2, (hc_inr j hc).2]
  | inr i => cases hc : (paigeEquiv k).symm c with
    | inl j => exfalso; linarith [(hr_inr i hr).2, (hc_inl j hc).2]
    | inr j =>
      have hne : (i : ℕ) ≠ (j : ℕ) := by
        rw [(hr_inr i hr).1, (hc_inr j hc).1]; omega
      simp [hne]

private noncomputable def embedTopUnitary {a n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : Matrix (Fin a) (Fin a) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < a then
      if hj : (j : ℕ) < a then U ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma embedTopUnitary_mem_unitaryGroup {a n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (ha : a ≤ n)
    {U : Matrix (Fin a) (Fin a) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin a) 𝕜) :
    (embedTopUnitary U : Matrix (Fin n) (Fin n) 𝕜) ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  have hUU := mem_unitaryGroup_iff.mp hU
  rw [star_eq_conjTranspose] at hUU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext r s
  rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) < a <;> by_cases hs : (s : ℕ) < a
  · have hsum : (∑ l : Fin n, (embedTopUnitary U : Matrix (Fin n) (Fin n) 𝕜) r l *
        (embedTopUnitary U : Matrix (Fin n) (Fin n) 𝕜)ᴴ l s) =
        ∑ l : Fin a, U ⟨r, hr⟩ l * Uᴴ l ⟨s, hs⟩ := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun l : Fin n ↦ (l : ℕ) < a) Finset.univ)
        (fun l _ hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp [embedTopUnitary, hr, hl])]
      refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_filter.mp hl).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using h))
        (fun l _ ↦ ⟨⟨l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
        (fun l hl ↦ by
          have hl' : (l : ℕ) < a := (Finset.mem_filter.mp hl).2
          simp [embedTopUnitary, hr, hs, hl'])
    have hrs : r = s ↔ (⟨r, hr⟩ : Fin a) = ⟨s, hs⟩ := by simp [Fin.ext_iff]
    rw [hsum, ← Matrix.mul_apply, hUU]
    simp [Matrix.one_apply, hrs]
  · have hne : r ≠ s := fun e ↦ hs (e ▸ hr)
    simp only [Matrix.one_apply, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : (l : ℕ) < a
    · have hsl : s ≠ l := fun e ↦ hs (e ▸ hl)
      simp [embedTopUnitary, hr, hs, hl, hsl]
    · simp [embedTopUnitary, hr, hl]
  · have hne : r ≠ s := fun e ↦ hr (e ▸ hs)
    simp only [Matrix.one_apply, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : (l : ℕ) < a
    · have hrl : r ≠ l := fun e ↦ hr (e ▸ hl)
      simp [embedTopUnitary, hr, hs, hl, hrl]
    · simp [embedTopUnitary, hs, hl]
  · have hne : ∀ l : Fin n, (embedTopUnitary U : Matrix (Fin n) (Fin n) 𝕜) r l *
        (embedTopUnitary U : Matrix (Fin n) (Fin n) 𝕜)ᴴ l s =
        if l = r ∧ r = s then 1 else 0 := fun l ↦ by
      by_cases hl : (l : ℕ) < a
      · have hsl : s ≠ l := fun e ↦ hs (e ▸ hl)
        have hrl : r ≠ l := fun e ↦ hr (e ▸ hl)
        simp [embedTopUnitary, hs, hl, hsl, Ne.symm hrl]
      · by_cases hrl : r = l <;> by_cases hsl : s = l
        · simp [embedTopUnitary, hl, hrl, hsl]
        · simp [embedTopUnitary, hl, hrl, hsl, Ne.symm hsl]
        · simp [embedTopUnitary, hl, hrl, hsl, Ne.symm hrl]
        · simp [embedTopUnitary, hr, hs, hrl, Ne.symm hrl]
    rw [Finset.sum_congr rfl fun l _ ↦ hne l]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]

private noncomputable def embedBotUnitary {a b n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hab : a + b = n)
    (U : Matrix (Fin b) (Fin b) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : a ≤ (i : ℕ) then
      if hj : a ≤ (j : ℕ) then U ⟨i - a, by omega⟩ ⟨j - a, by omega⟩ else 0
    else if i = j then 1 else 0

private lemma embedBotUnitary_mem_unitaryGroup {a b n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hab : a + b = n)
    {U : Matrix (Fin b) (Fin b) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin b) 𝕜) :
    embedBotUnitary hab U ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  have hUU := mem_unitaryGroup_iff.mp hU
  rw [star_eq_conjTranspose] at hUU
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext r s
  rw [Matrix.mul_apply]
  by_cases hr : a ≤ (r : ℕ) <;> by_cases hs : a ≤ (s : ℕ)
  · have hsum : (∑ l : Fin n, embedBotUnitary hab U r l * (embedBotUnitary hab U)ᴴ l s) =
        ∑ l : Fin b, U ⟨r - a, by omega⟩ l * Uᴴ l ⟨s - a, by omega⟩ := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun l : Fin n ↦ a ≤ (l : ℕ)) Finset.univ)
        (fun l _ hl ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          simp [embedBotUnitary, hr, hl])]
      refine Finset.sum_bij (fun l hl ↦ ⟨l - a, by have := l.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun x hx y hy h ↦ Fin.ext (by
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun l _ ↦ ⟨⟨a + l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
        (fun l hl ↦ by
          have hl' : a ≤ (l : ℕ) := (Finset.mem_filter.mp hl).2
          simp [embedBotUnitary, hr, hs, hl'])
    have hrs : r = s ↔ (⟨r - a, by omega⟩ : Fin b) = ⟨s - a, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [hsum, ← Matrix.mul_apply, hUU]
    simp [Matrix.one_apply, hrs]
  · have hne : r ≠ s := fun e ↦ hs (e ▸ hr)
    simp only [Matrix.one_apply, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : a ≤ (l : ℕ)
    · have hsl : s ≠ l := fun e ↦ hs (e ▸ hl)
      simp [embedBotUnitary, hr, hs, hl, hsl]
    · simp [embedBotUnitary, hr, hl]
  · have hne : r ≠ s := fun e ↦ hr (e ▸ hs)
    simp only [Matrix.one_apply, hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : a ≤ (l : ℕ)
    · have hrl : r ≠ l := fun e ↦ hr (e ▸ hl)
      simp [embedBotUnitary, hr, hs, hl, hrl]
    · simp [embedBotUnitary, hs, hl]
  · have hne : ∀ l : Fin n, embedBotUnitary hab U r l * (embedBotUnitary hab U)ᴴ l s =
        if l = r ∧ r = s then 1 else 0 := fun l ↦ by
      by_cases hl : a ≤ (l : ℕ)
      · have hsl : s ≠ l := fun e ↦ hs (e ▸ hl)
        have hrl : r ≠ l := fun e ↦ hr (e ▸ hl)
        simp [embedBotUnitary, hs, hl, hsl, Ne.symm hrl]
      · by_cases hrl : r = l <;> by_cases hsl : s = l
        · simp [embedBotUnitary, hl, hrl, hsl]
        · simp [embedBotUnitary, hl, hrl, hsl, Ne.symm hsl]
        · simp [embedBotUnitary, hl, hrl, hsl, Ne.symm hrl]
        · simp [embedBotUnitary, hr, hs, hrl, Ne.symm hrl]
    rw [Finset.sum_congr rfl fun l _ ↦ hne l]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]

private lemma qr_m1_bot_prev_eq_zero {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜} (hM : M.IsCoupledBlockHessenberg)
    (Qp : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) 𝕜)
    {i : Fin (2 * (k + 2))} {j : Fin (2 * (k + 1))}
    (hj : (j : ℕ) < 2 * k) (hi : 2 * (k + 1) ≤ (i : ℕ)) :
    ((embedTopUnitary Qp : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜)ᴴ * M) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : (l : ℕ) < 2 * (k + 1)
  · simp [embedTopUnitary, hl, show ¬ (i : ℕ) < 2 * (k + 1) by omega]
  · rw [hM.1 l j (by omega), mul_zero]

private lemma qr_m1_top_prev_eq {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜)
    (Qp : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) 𝕜)
    (Rp : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜)
    (hQp_mem : Qp ∈ Matrix.unitaryGroup (Fin (2 * (k + 1))) 𝕜)
    (hMp_eq : M.submatrix (Fin.castLE (by omega : 2 * (k + 1) ≤ 2 * (k + 2)))
      (Fin.castLE (by omega : 2 * k ≤ 2 * (k + 1))) = Qp * Rp)
    (i : Fin (2 * (k + 1))) (j : Fin (2 * k)) :
    ((embedTopUnitary Qp : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜)ᴴ * M)
      ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Rp i j := by
  let Qp_ext : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜 := embedTopUnitary Qp
  let Mprev : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜 :=
    M.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
  have hQp_mul : Qpᴴ * Mprev = Rp := by
    dsimp only [Mprev]
    rw [hMp_eq, ← Matrix.mul_assoc]
    have h1 := mem_unitaryGroup_iff'.mp hQp_mem
    rw [star_eq_conjTranspose] at h1
    rw [h1, Matrix.one_mul]
  rw [← hQp_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun l : Fin (2 * (k + 2)) ↦ (l : ℕ) < 2 * (k + 1)) Finset.univ)
    (fun l _ hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hne : l ≠ ⟨i.1, by omega⟩ := fun e ↦ hl (e ▸ i.isLt)
      simp [embedTopUnitary, hl, hne])]
  refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_filter.mp hl).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ e ↦ Fin.ext (by simpa using e))
    (fun l _ ↦ ⟨⟨l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
    (fun l hl ↦ by
      have hl' : (l : ℕ) < 2 * (k + 1) := (Finset.mem_filter.mp hl).2
      have hMeq : M l ⟨j.1, by omega⟩ = Mprev ⟨l, hl'⟩ j := rfl
      rw [hMeq]
      simp [embedTopUnitary, i.isLt, hl'])

private lemma qr_m1_bot_eq {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜)
    (Qp : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) 𝕜)
    (i : Fin (2 * (k + 2))) (j : Fin (2 * (k + 1))) (hi : 2 * (k + 1) ≤ (i : ℕ)) :
    ((embedTopUnitary Qp : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜)ᴴ * M) i j =
      M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hl ↦ by
    by_cases hl' : (l : ℕ) < 2 * (k + 1)
    · simp [embedTopUnitary, hl', show ¬ (i : ℕ) < 2 * (k + 1) by omega]
    · simp [embedTopUnitary, hl', hl]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  simp [embedTopUnitary, show ¬ (i : ℕ) < 2 * (k + 1) by omega]

private lemma qr_succ_prev_eq {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M₁ : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜)
    (Q₄ : Matrix (Fin 4) (Fin 4) 𝕜)
    (Rp : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜)
    (hRp_trap : Rp.IsUpperTrapezoidal)
    (hM₁_bot_prev : ∀ (i : Fin (2 * (k + 2))) (j : Fin (2 * (k + 1))),
      (j : ℕ) < 2 * k → 2 * (k + 1) ≤ (i : ℕ) → M₁ i j = 0)
    (hM₁_top_prev : ∀ (i : Fin (2 * (k + 1))) (j : Fin (2 * k)),
      M₁ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = Rp i j)
    (i : Fin (2 * (k + 2))) (j : Fin (2 * (k + 1))) (hj : (j : ℕ) < 2 * k) :
    ((embedBotUnitary (by omega : 2 * k + 4 = 2 * (k + 2)) Q₄)ᴴ * M₁) i j =
      if hi : (i : ℕ) < 2 * (k + 1) then Rp ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 := by
  let Q₄_ext : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜 :=
    embedBotUnitary (by omega : 2 * k + 4 = 2 * (k + 2)) Q₄
  have hM₁_zero_bot : ∀ l : Fin (2 * (k + 2)), 2 * k ≤ (l : ℕ) → M₁ l j = 0 := fun l hl ↦ by
    by_cases hl' : (l : ℕ) < 2 * (k + 1)
    · rw [show l = ⟨(⟨l.1, hl'⟩ : Fin (2 * (k + 1))).1, by omega⟩ from rfl,
        show j = ⟨(⟨j.1, hj⟩ : Fin (2 * k)).1, by omega⟩ from rfl, hM₁_top_prev]
      exact isUpperTrapezoidal_iff.mp hRp_trap ⟨l.1, hl'⟩ ⟨j.1, hj⟩ (by dsimp; omega)
    · exact hM₁_bot_prev l j hj (by omega)
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * k
  · rw [Finset.sum_eq_single i (fun l _ hl ↦ by
      by_cases hlk : 2 * k ≤ (l : ℕ)
      · rw [hM₁_zero_bot l hlk, mul_zero]
      · simp [embedBotUnitary, hlk, hl])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    simp only [embedBotUnitary, conjTranspose_apply, Matrix.of_apply,
      show ¬ 2 * k ≤ (i : ℕ) by omega, ↓reduceDIte, ↓reduceIte, star_one, one_mul]
    have hi' : (i : ℕ) < 2 * (k + 1) := by omega
    simp only [hi', ↓reduceDIte]
    exact hM₁_top_prev ⟨i.1, hi'⟩ ⟨j.1, hj⟩
  · have hsum0 : (∑ l : Fin (2 * (k + 2)), Q₄_extᴴ i l * M₁ l j) = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hlk : 2 * k ≤ (l : ℕ)
      · rw [hM₁_zero_bot l hlk, mul_zero]
      · have hne : l ≠ i := fun e ↦ hlk (e ▸ show 2 * k ≤ (i : ℕ) by omega)
        simp [Q₄_ext, embedBotUnitary, hlk, hne]
    rw [hsum0]
    split_ifs with hi'
    · exact (isUpperTrapezoidal_iff.mp hRp_trap ⟨i.1, hi'⟩ ⟨j.1, hj⟩ (by dsimp; omega)).symm
    · rfl

private lemma qr_succ_bot_eq {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M₁ : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜)
    (h20 : M₁ ⟨2 * k + 2, by omega⟩ ⟨2 * k, by omega⟩ = 0)
    (h31 : M₁ ⟨2 * k + 3, by omega⟩ ⟨2 * k + 1, by omega⟩ = 0)
    (r : Fin 4) (c : Fin 2) :
    let i₀ : Fin (2 * (k + 2)) := ⟨2 * k, by omega⟩
    let i₁ : Fin (2 * (k + 2)) := ⟨2 * k + 1, by omega⟩
    let i₂ : Fin (2 * (k + 2)) := ⟨2 * k + 2, by omega⟩
    let i₃ : Fin (2 * (k + 2)) := ⟨2 * k + 3, by omega⟩
    let j₀ : Fin (2 * (k + 1)) := ⟨2 * k, by omega⟩
    let j₁ : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
    let qr₄ := fourGivensElim (M₁ i₀ j₀) (M₁ i₀ j₁) (M₁ i₁ j₀) (M₁ i₁ j₁) (M₁ i₂ j₁) (M₁ i₃ j₀)
    ((embedBotUnitary (by omega : 2 * k + 4 = 2 * (k + 2)) qr₄.1)ᴴ * M₁)
      ⟨2 * k + r.1, by omega⟩ ⟨2 * k + c.1, by omega⟩ = qr₄.2 r c := by
  intro i₀ i₁ i₂ i₃ j₀ j₁ qr₄
  let Q₄_ext : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜 :=
    embedBotUnitary (by omega : 2 * k + 4 = 2 * (k + 2)) qr₄.1
  have hQ₄_mem : qr₄.1 ∈ Matrix.unitaryGroup (Fin 4) 𝕜 :=
    fourGivensElim_fst_mem_unitaryGroup _ _ _ _ _ _
  have hQ₄_mul : qr₄.1ᴴ * Matrix.of ![![M₁ i₀ j₀, M₁ i₀ j₁], ![M₁ i₁ j₀, M₁ i₁ j₁],
      ![0, M₁ i₂ j₁], ![M₁ i₃ j₀, 0]] = qr₄.2 := by
    have h1 := mem_unitaryGroup_iff'.mp hQ₄_mem
    rw [star_eq_conjTranspose] at h1
    rw [← fourGivensElim_mul (M₁ i₀ j₀) (M₁ i₀ j₁) (M₁ i₁ j₀) (M₁ i₁ j₁) (M₁ i₂ j₁) (M₁ i₃ j₀),
      ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← hQ₄_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun l : Fin (2 * (k + 2)) ↦ 2 * k ≤ (l : ℕ)) Finset.univ)
    (fun l _ hl ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hne : l ≠ ⟨2 * k + r.1, by omega⟩ := fun e ↦ hl (by rw [e]; dsimp; omega)
      simp [embedBotUnitary, hl, hne])]
  refine Finset.sum_bij (fun l hl ↦ ⟨l - 2 * k, by have := l.isLt; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun x hx y hy e ↦ Fin.ext (by
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have := congrArg Fin.val e; dsimp at this; omega))
    (fun l _ ↦ ⟨⟨2 * k + l, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩)
    (fun l hl ↦ by
      have hl' : 2 * k ≤ (l : ℕ) := (Finset.mem_filter.mp hl).2
      have hQentry : Q₄_extᴴ ⟨2 * k + r.1, by omega⟩ l =
          qr₄.1ᴴ r ⟨l - 2 * k, by have := l.isLt; omega⟩ := by
        simp [Q₄_ext, embedBotUnitary, show 2 * k ≤ 2 * k + r.1 by omega, hl']
      rw [hQentry]; congr 1
      have hcj0 : (⟨2 * k + (0 : Fin 2).1, by omega⟩ : Fin (2 * (k + 1))) = j₀ := Fin.ext rfl
      have hcj1 : (⟨2 * k + (1 : Fin 2).1, by omega⟩ : Fin (2 * (k + 1))) = j₁ := Fin.ext rfl
      rcases show l.1 - 2 * k = 0 ∨ l.1 - 2 * k = 1 ∨ l.1 - 2 * k = 2 ∨ l.1 - 2 * k = 3 by
          have := l.isLt; omega with h0 | h1 | h2 | h3
      · have : l = i₀ := Fin.ext (by dsimp [i₀]; omega)
        rw [show (⟨(l : ℕ) - 2 * k, by have := l.isLt; omega⟩ : Fin 4) = 0 from Fin.ext h0]
        subst this; rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · rw [hcj0]; rfl
        · rw [hcj1]; rfl
      · have : l = i₁ := Fin.ext (by dsimp [i₁]; omega)
        rw [show (⟨(l : ℕ) - 2 * k, by have := l.isLt; omega⟩ : Fin 4) = 1 from Fin.ext h1]
        subst this; rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · rw [hcj0]; rfl
        · rw [hcj1]; rfl
      · have : l = i₂ := Fin.ext (by dsimp [i₂]; omega)
        rw [show (⟨(l : ℕ) - 2 * k, by have := l.isLt; omega⟩ : Fin 4) = 2 from Fin.ext h2]
        subst this; rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · rw [hcj0]; exact h20
        · rw [hcj1]; rfl
      · have : l = i₃ := Fin.ext (by dsimp [i₃]; omega)
        rw [show (⟨(l : ℕ) - 2 * k, by have := l.isLt; omega⟩ : Fin 4) = 3 from Fin.ext h3]
        subst this; rcases Fin.exists_fin_two.mp ⟨c, rfl⟩ with rfl | rfl
        · rw [hcj0]; rfl
        · rw [hcj1]; exact h31)

/-- **Inductive QR factorization of coupled block-Hessenberg matrices**: every
`(2 * (k + 1)) × (2 * k)` matrix satisfying `Matrix.IsCoupledBlockHessenberg` admits a unitary QR
factorization `M = Q * R` with `Q ∈ unitaryGroup (Fin (2 * (k + 1))) 𝕜`, upper-trapezoidal `R`,
and nonnegative real diagonal entries on `R`. -/
theorem exists_qr_of_isCoupledBlockHessenberg {k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜} (hM : M.IsCoupledBlockHessenberg) :
    ∃ (Q : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) 𝕜)
      (R : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜),
      Q ∈ Matrix.unitaryGroup (Fin (2 * (k + 1))) 𝕜 ∧
      R.IsUpperTrapezoidal ∧
      (∀ j : Fin (2 * k), 0 ≤ RCLike.re (R ⟨j.1, by omega⟩ j) ∧
        RCLike.im (R ⟨j.1, by omega⟩ j) = 0) ∧
      M = Q * R := by
  induction k with
  | zero =>
    exact ⟨1, M, Submonoid.one_mem _, isUpperTrapezoidal_iff.mpr fun _ j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, (Matrix.one_mul M).symm⟩
  | succ k ih =>
    let Mprev : Matrix (Fin (2 * (k + 1))) (Fin (2 * k)) 𝕜 :=
      M.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))
    have hMprev : Mprev.IsCoupledBlockHessenberg :=
      ⟨fun i j hij ↦ hM.1 _ _ (by simpa using hij),
       fun i j hd hm ↦ hM.2 _ _ (by simpa using hd) (by simpa using hm)⟩
    obtain ⟨Qp, Rp, hQp_mem, hRp_trap, hRp_diag, hMp_eq⟩ := ih hMprev
    let Qp_ext : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜 := embedTopUnitary Qp
    have hQp_ext : Qp_ext ∈ Matrix.unitaryGroup (Fin (2 * (k + 2))) 𝕜 :=
      embedTopUnitary_mem_unitaryGroup (by omega) hQp_mem
    let M₁ : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 1))) 𝕜 := Qp_extᴴ * M
    let i₀ : Fin (2 * (k + 2)) := ⟨2 * k, by omega⟩
    let i₁ : Fin (2 * (k + 2)) := ⟨2 * k + 1, by omega⟩
    let i₂ : Fin (2 * (k + 2)) := ⟨2 * k + 2, by omega⟩
    let i₃ : Fin (2 * (k + 2)) := ⟨2 * k + 3, by omega⟩
    let j₀ : Fin (2 * (k + 1)) := ⟨2 * k, by omega⟩
    let j₁ : Fin (2 * (k + 1)) := ⟨2 * k + 1, by omega⟩
    have h20 : M₁ i₂ j₀ = 0 := by
      dsimp only [M₁, Qp_ext]
      rw [qr_m1_bot_eq M Qp i₂ j₀ (by dsimp [i₂]; omega)]
      exact hM.2 i₂ j₀ (by dsimp [i₂, j₀]; omega) (by dsimp [i₂, j₀]; omega)
    have h31 : M₁ i₃ j₁ = 0 := by
      dsimp only [M₁, Qp_ext]
      rw [qr_m1_bot_eq M Qp i₃ j₁ (by dsimp [i₃]; omega)]
      exact hM.2 i₃ j₁ (by dsimp [i₃, j₁]; omega) (by dsimp [i₃, j₁]; omega)
    let qr₄ := fourGivensElim (M₁ i₀ j₀) (M₁ i₀ j₁) (M₁ i₁ j₀) (M₁ i₁ j₁) (M₁ i₂ j₁) (M₁ i₃ j₀)
    let Q₄ := qr₄.1
    let R₄ := qr₄.2
    let Q₄_ext : Matrix (Fin (2 * (k + 2))) (Fin (2 * (k + 2))) 𝕜 :=
      embedBotUnitary (by omega : 2 * k + 4 = 2 * (k + 2)) Q₄
    have hQ₄_ext : Q₄_ext ∈ Matrix.unitaryGroup (Fin (2 * (k + 2))) 𝕜 :=
      embedBotUnitary_mem_unitaryGroup (by omega) (fourGivensElim_fst_mem_unitaryGroup _ _ _ _ _ _)
    let Q := Qp_ext * Q₄_ext
    let R := Q₄_extᴴ * M₁
    have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin (2 * (k + 2))) 𝕜 :=
      Submonoid.mul_mem _ hQp_ext hQ₄_ext
    have hQR_eq : M = Q * R := by
      have hQp_u := mem_unitaryGroup_iff.mp hQp_ext
      have hQ₄_u := mem_unitaryGroup_iff.mp hQ₄_ext
      rw [star_eq_conjTranspose] at hQp_u hQ₄_u
      calc M = (Qp_ext * Qp_extᴴ) * M := by rw [hQp_u, Matrix.one_mul]
        _ = Qp_ext * (Q₄_ext * Q₄_extᴴ) * M₁ := by
            simp only [M₁, hQ₄_u, Matrix.mul_one, Matrix.mul_assoc]
        _ = Q * R := by simp only [Q, R, Matrix.mul_assoc]
    have hR_prev : ∀ (i : Fin (2 * (k + 2))) (j : Fin (2 * (k + 1))) (hj : (j : ℕ) < 2 * k),
        R i j = if hi : (i : ℕ) < 2 * (k + 1) then Rp ⟨i, hi⟩ ⟨j, hj⟩ else 0 :=
      qr_succ_prev_eq M₁ Q₄ Rp hRp_trap (fun i j hj hi ↦ qr_m1_bot_prev_eq_zero hM Qp hj hi)
        (qr_m1_top_prev_eq M Qp Rp hQp_mem hMp_eq)
    have hR_bot : ∀ (r : Fin 4) (c : Fin 2),
        R ⟨2 * k + r.1, by omega⟩ ⟨2 * k + c.1, by omega⟩ = R₄ r c :=
      qr_succ_bot_eq M₁ h20 h31
    obtain ⟨hR₄_trap, hR₄_00, hR₄_11⟩ :=
      fourGivensElim_snd_isUpperTrapezoidal (M₁ i₀ j₀) (M₁ i₀ j₁) (M₁ i₁ j₀) (M₁ i₁ j₁)
        (M₁ i₂ j₁) (M₁ i₃ j₀)
    refine ⟨Q, R, hQ_mem, isUpperTrapezoidal_iff.mpr fun i j hij ↦ ?_, ?_, hQR_eq⟩
    · by_cases hj : (j : ℕ) < 2 * k
      · rw [hR_prev i j hj]
        split_ifs with hi
        · exact isUpperTrapezoidal_iff.mp hRp_trap ⟨i, hi⟩ ⟨j, hj⟩ (by dsimp; omega)
        · rfl
      · have hi_eq : i = ⟨2 * k + (i - 2 * k), by omega⟩ := Fin.ext (by dsimp; omega)
        have hj_eq : j = ⟨2 * k + (j - 2 * k), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, hj_eq, hR_bot ⟨i - 2 * k, by omega⟩ ⟨j - 2 * k, by omega⟩]
        exact isUpperTrapezoidal_iff.mp hR₄_trap ⟨i - 2 * k, by omega⟩ ⟨j - 2 * k, by omega⟩
          (by dsimp; omega)
    · intro j
      by_cases hj : (j : ℕ) < 2 * k
      · have hjj := hR_prev ⟨j.1, by omega⟩ j hj
        simp only [show j.1 < 2 * (k + 1) by omega, ↓reduceDIte] at hjj
        rw [hjj]; exact hRp_diag ⟨j.1, hj⟩
      · rcases show (j : ℕ) - 2 * k = 0 ∨ (j : ℕ) - 2 * k = 1 by have := j.isLt; omega with
          h0 | h1
        · have heq : R ⟨j.1, by omega⟩ j =
              R ⟨2 * k + (0 : Fin 4).1, by omega⟩ ⟨2 * k + (0 : Fin 2).1, by omega⟩ := by
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          rw [heq, hR_bot 0 0]; exact hR₄_00
        · have heq : R ⟨j.1, by omega⟩ j =
              R ⟨2 * k + (1 : Fin 4).1, by omega⟩ ⟨2 * k + (1 : Fin 2).1, by omega⟩ := by
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          rw [heq, hR_bot 1 1]; exact hR₄_11

/-- QR residual norm preservation: whenever `M = Q * R` with `Q ∈ unitaryGroup (Fin m) 𝕜`,
`‖z - M *ᵥ y‖₂ = ‖Qᴴ *ᵥ z - R *ᵥ y‖₂`. -/
theorem norm_sub_eq_of_qr_factorization {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin m) (Fin n) 𝕜} {Q : Matrix (Fin m) (Fin m) 𝕜}
    {R : Matrix (Fin m) (Fin n) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin m) 𝕜)
    (hQR : M = Q * R) (z : Fin m → 𝕜) (y : Fin n → 𝕜) :
    ‖WithLp.toLp 2 (z - M *ᵥ y)‖ = ‖WithLp.toLp 2 (Qᴴ *ᵥ z - R *ᵥ y)‖ := by
  have hQu := mem_unitaryGroup_iff.mp hQ
  rw [star_eq_conjTranspose] at hQu
  have hvec : z - M *ᵥ y = Q *ᵥ (Qᴴ *ᵥ z - R *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hQu, one_mulVec, ← hQR]
  rw [hvec]
  exact IsUnitaryCols.norm_toLp_mulVec (IsUnitaryCols.of_mem_unitaryGroup hQ) (Qᴴ *ᵥ z - R *ᵥ y)

end CoupledBlockHessenbergQR

end Matrix
