module

public import PaperLib.Analysis.Spectral.EntrywiseEigenvectorPerturbationCore1

@[expose] public section

/-!
# Entrywise Eigenvector Perturbation: Leave-One-Out and `ℓ_{2→∞}` Expansion

Deterministic leave-one-out proximity bounds and first-order `ℓ_{2→∞}` entrywise eigenvector
perturbation expansions building on `EntrywiseEigenvectorPerturbationCore1`.
-/

namespace PaperLib.Analysis.Spectral.EntrywiseEigenvectorPerturbation

open scoped Matrix BigOperators RealInnerProductSpace

section LeaveOneOut

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Leave-one-out noise matrix `E^{(m)}` obtained by zeroing row `m` and column `m` of `E`. -/
def looPerturbation (E : Matrix ι ι ℝ) (m : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = m ∨ j = m then 0 else E i j

/-- Leave-one-out matrix `A^{(m)} = A⋆ + E^{(m)}`. -/
def looMatrix (Astar E : Matrix ι ι ℝ) (m : ι) : Matrix ι ι ℝ :=
  Astar + looPerturbation E m

/-- Residual `E - E^{(m)}` supported on row `m` and column `m` of `E`. -/
def looDiff (E : Matrix ι ι ℝ) (m : ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = m ∨ j = m then E i j else 0

omit [Fintype ι] in
lemma looPerturbation_add_looDiff (E : Matrix ι ι ℝ) (m : ι) :
    looPerturbation E m + looDiff E m = E := by
  ext i j
  by_cases h : i = m ∨ j = m <;> simp [looPerturbation, looDiff, h]

omit [Fintype ι] in
lemma sub_looMatrix_eq_looDiff (Astar E : Matrix ι ι ℝ) (m : ι) :
    (Astar + E) - looMatrix Astar E m = looDiff E m := by
  ext i j
  by_cases h : i = m ∨ j = m <;> simp [looMatrix, looPerturbation, looDiff, h]

omit [Fintype ι] in
lemma isHermitian_looPerturbation {E : Matrix ι ι ℝ} (hE : E.IsHermitian) (m : ι) :
    (looPerturbation E m).IsHermitian := by
  ext i j
  by_cases h : j = m ∨ i = m
  · have h' : i = m ∨ j = m := h.symm
    simp [looPerturbation, h, h']
  · have h' : ¬ (i = m ∨ j = m) := fun hx => h hx.symm
    have hEij : E j i = E i j := by
      have := congr_fun (congr_fun hE i) j
      simpa using this
    simp [looPerturbation, h, h', hEij]

omit [DecidableEq κ] in
/-- Frobenius bound on the leave-one-out perturbation action `(E - E^{(m)}) U^{(m)}`. -/
lemma frobNorm_looDiff_mul_le {E : Matrix ι ι ℝ} (hE : E.IsHermitian)
    (Um : Matrix ι κ ℝ) (m : ι) :
    frobNorm (looDiff E m * Um) ≤ rowNorm (E * Um) m + opNorm E * rowNorm Um m := by
  classical
  let Rm : Matrix ι ι ℝ := Matrix.of fun i j => if i = m then E i j else 0
  let Cm : Matrix ι ι ℝ := Matrix.of fun i j => if i ≠ m ∧ j = m then E i j else 0
  have hsplit : looDiff E m = Rm + Cm := by
    ext i j
    by_cases hi : i = m <;> by_cases hj : j = m <;> simp [looDiff, Rm, Cm, hi, hj]
  have hRm : frobNorm (Rm * Um) = rowNorm (E * Um) m := by
    rw [frobNorm, rowNorm]
    congr 1
    unfold frobNormSq
    rw [Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [Rm, Matrix.mul_apply]
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Rm, Matrix.mul_apply, hi]
    · intro hm
      exact (hm (Finset.mem_univ m)).elim
  have hCm_sq : frobNormSq (Cm * Um) ≤ (∑ i : ι, (E m i) ^ 2) * (∑ k : κ, (Um m k) ^ 2) := by
    rw [frobNormSq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hi : i = m
    · have hzero : (Cm * Um) i k = 0 := by simp [Cm, Matrix.mul_apply, hi]
      rw [hzero, zero_pow two_ne_zero]
      positivity
    · have hEim : E i m = E m i := by
        have := congr_fun (congr_fun hE m) i
        simpa using this
      have hmul : (Cm * Um) i k = E m i * Um m k := by
        rw [Matrix.mul_apply, Finset.sum_eq_single m]
        · simp [Cm, hi, hEim]
        · intro j _ hj
          simp [Cm, hj]
        · intro hm
          exact (hm (Finset.mem_univ m)).elim
      rw [hmul, mul_pow]
  have hCm : frobNorm (Cm * Um) ≤ opNorm E * rowNorm Um m := by
    calc
      frobNorm (Cm * Um) = Real.sqrt (frobNormSq (Cm * Um)) := rfl
      _ ≤ Real.sqrt ((∑ i : ι, (E m i) ^ 2) * (∑ k : κ, (Um m k) ^ 2)) :=
        Real.sqrt_le_sqrt hCm_sq
      _ = Real.sqrt (∑ i : ι, (E m i) ^ 2) * Real.sqrt (∑ k : κ, (Um m k) ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
      _ = rowNorm E m * rowNorm Um m := rfl
      _ ≤ opNorm E * rowNorm Um m :=
        mul_le_mul_of_nonneg_right (rowNorm_le_opNorm E m) (rowNorm_nonneg Um m)
  calc
    frobNorm (looDiff E m * Um)
        = frobNorm (Rm * Um + Cm * Um) := by rw [hsplit, Matrix.add_mul]
    _ ≤ frobNorm (Rm * Um) + frobNorm (Cm * Um) := frobNorm_add_le _ _
    _ ≤ rowNorm (E * Um) m + opNorm E * rowNorm Um m := add_le_add hRm.le hCm

/-- Row `m` coherence bound for the leave-one-out eigenvector matrix `U^{(m)}`: since row `m`
of `E^{(m)}` vanishes, `U^{(m)}_m` is controlled directly by `U⋆_m`. -/
lemma rowNorm_looEigenvector_le {Astar E : Matrix ι ι ℝ} {Ustar Um : Matrix ι κ ℝ}
    {Λstar Λm : κ → ℝ} {δm Lstar : ℝ} (m : ι)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hUm : IsOrthonormalCols Um)
    (hAmUm : looMatrix Astar E m * Um = Um * Matrix.diagonal Λm)
    (hδm : 0 < δm) (hΛm : ∀ j, δm ≤ |Λm j|)
    (hLstar : 0 ≤ Lstar) (hΛstar : ∀ j, |Λstar j| ≤ Lstar) :
    rowNorm Um m ≤ (Lstar / δm) * rowNorm Ustar m := by
  have hΛm_ne : ∀ j, Λm j ≠ 0 := fun j hj => by
    have := hΛm j
    rw [hj, abs_zero] at this
    linarith
  let Dinv : Matrix κ κ ℝ := Matrix.diagonal (fun j => (Λm j)⁻¹)
  let M : Matrix κ κ ℝ := Matrix.diagonal Λstar * (Ustarᵀ * Um) * Dinv
  have hrow : ∀ j, Um m j = (Ustar * M) m j := by
    intro j
    have h1 : (looMatrix Astar E m * Um) m j = (Um * Matrix.diagonal Λm) m j := by
      rw [hAmUm]
    have hloo : (looPerturbation E m * Um) m j = 0 := by
      simp [Matrix.mul_apply, looPerturbation]
    have h2 : (Astar * Um) m j = Um m j * Λm j := by
      rw [looMatrix, Matrix.add_mul, Matrix.add_apply, hloo, add_zero, Matrix.mul_diagonal] at h1
      exact h1
    have hUM : Ustar * M = Astar * Um * Dinv := by
      simp only [M, hAstar, Matrix.mul_assoc]
    rw [hUM, Matrix.mul_diagonal, h2, mul_inv_cancel_right₀ (hΛm_ne j)]
  have hrowNorm : rowNorm Um m = rowNorm (Ustar * M) m := by
    simp only [rowNorm, hrow]
  have hDstar : opNorm (Matrix.diagonal Λstar) ≤ Lstar :=
    opNorm_diagonal_le Λstar hLstar hΛstar
  have hDinv : opNorm Dinv ≤ δm⁻¹ := by
    apply opNorm_diagonal_le _ (inv_nonneg.mpr hδm.le)
    intro j
    rw [abs_inv]
    exact inv_anti₀ hδm (hΛm j)
  have hUtU : opNorm (Ustarᵀ * Um) ≤ 1 := by
    calc
      opNorm (Ustarᵀ * Um) ≤ opNorm Ustarᵀ * opNorm Um := opNorm_mul_le _ _
      _ = opNorm Ustar * opNorm Um := by rw [opNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul (opNorm_le_one_of_isOrthonormalCols hUstar)
          (opNorm_le_one_of_isOrthonormalCols hUm) (opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hM : opNorm M ≤ Lstar / δm := by
    calc
      opNorm M ≤ opNorm (Matrix.diagonal Λstar * (Ustarᵀ * Um)) * opNorm Dinv :=
        opNorm_mul_le _ _
      _ ≤ (opNorm (Matrix.diagonal Λstar) * opNorm (Ustarᵀ * Um)) * opNorm Dinv :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
      _ ≤ (Lstar * 1) * δm⁻¹ :=
        mul_le_mul
          (mul_le_mul hDstar hUtU (opNorm_nonneg _) hLstar)
          hDinv (opNorm_nonneg _) (mul_nonneg hLstar zero_le_one)
      _ = Lstar / δm := by rw [mul_one, div_eq_mul_inv]
  calc
    rowNorm Um m = rowNorm (Ustar * M) m := hrowNorm
    _ ≤ rowNorm Ustar m * opNorm M := rowNorm_mul_le_rowNorm_mul_opNorm Ustar M m
    _ ≤ rowNorm Ustar m * (Lstar / δm) :=
      mul_le_mul_of_nonneg_left hM (rowNorm_nonneg Ustar m)
    _ = (Lstar / δm) * rowNorm Ustar m := mul_comm _ _

/-- General two-eigensystem `sin Θ` perturbation bound for `A` and `A^{(m)}` when `A` has
complementary spectral norm at most `γ < δm`. -/
lemma sinTheta_twoEigensystem_le {A Am : Matrix ι ι ℝ} {U Um : Matrix ι κ ℝ}
    {Λ Λm : κ → ℝ} {δm γ : ℝ} (_hA : A.IsHermitian)
    (hU : IsOrthonormalCols U) (_hUm : IsOrthonormalCols Um)
    (hAU : A * U = U * Matrix.diagonal Λ) (hAmUm : Am * Um = Um * Matrix.diagonal Λm)
    (hγ0 : 0 ≤ γ) (hγ : opNorm ((1 - U * Uᵀ) * A * (1 - U * Uᵀ)) ≤ γ)
    (hΛm : ∀ j, δm ≤ |Λm j|) (hgap : γ < δm) :
    opNorm ((1 - U * Uᵀ) * Um) ≤ opNorm ((A - Am) * Um) / (δm - γ) ∧
    frobNorm ((1 - U * Uᵀ) * Um) ≤ frobNorm ((A - Am) * Um) / (δm - γ) := by
  have hδm : 0 < δm := lt_of_le_of_lt hγ0 hgap
  have hgap_pos : 0 < δm - γ := sub_pos.mpr hgap
  set P : Matrix ι ι ℝ := 1 - U * Uᵀ
  set D : Matrix κ κ ℝ := Matrix.diagonal (fun j => (Λm j)⁻¹)
  have hU' : Uᵀ * U = 1 := hU
  have hPP : P * P = P := by
    calc P * P = 1 - U * Uᵀ - U * Uᵀ + U * (Uᵀ * U) * Uᵀ := by
          simp only [P, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]
          abel
      _ = 1 - U * Uᵀ := by
          rw [hU', Matrix.mul_one]
          abel
  have hPU : P * U = 0 := by
    simp only [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU', Matrix.mul_one, sub_self]
  have hPAP : P * A * P = P * A := by
    calc P * A * P = P * A - P * (A * U) * Uᵀ := by
          simp [P, mul_sub, Matrix.mul_assoc]
      _ = P * A - (P * U) * Matrix.diagonal Λ * Uᵀ := by
          rw [hAU]
          simp [Matrix.mul_assoc]
      _ = P * A := by
          rw [hPU]
          simp
  have hΛmD : Matrix.diagonal Λm * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Λm i ≠ 0 := by
        intro h0
        have := hΛm i
        rw [h0, abs_zero] at this
        linarith
      simp [hne]
    · simp [hij]
  have hEq : P * Um = (P * A * P) * (P * Um) * D - P * ((A - Am) * Um) * D := by
    have h1 : P * Um * Matrix.diagonal Λm = (P * A * P) * (P * Um) - P * ((A - Am) * Um) := by
      have hsub : Am * Um = A * Um - (A - Am) * Um := by
        rw [Matrix.sub_mul, sub_sub_cancel]
      calc P * Um * Matrix.diagonal Λm
          = P * (Am * Um) := by rw [Matrix.mul_assoc, ← hAmUm]
        _ = P * (A * Um - (A - Am) * Um) := by rw [hsub]
        _ = P * A * Um - P * ((A - Am) * Um) := by rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = (P * A * P) * (P * Um) - P * ((A - Am) * Um) := by
            rw [← Matrix.mul_assoc (P * A * P) P Um, Matrix.mul_assoc (P * A) P P, hPP, hPAP]
    calc P * Um = P * Um * (Matrix.diagonal Λm * D) := by rw [hΛmD, Matrix.mul_one]
      _ = (P * Um * Matrix.diagonal Λm) * D := (Matrix.mul_assoc _ _ _).symm
      _ = ((P * A * P) * (P * Um) - P * ((A - Am) * Um)) * D := by rw [h1]
      _ = (P * A * P) * (P * Um) * D - P * ((A - Am) * Um) * D := Matrix.sub_mul _ _ _
  have hD : opNorm D ≤ δm⁻¹ := by
    apply opNorm_diagonal_le _ (inv_nonneg.mpr hδm.le)
    intro j
    rw [abs_inv]
    exact inv_anti₀ hδm (hΛm j)
  have hP : opNorm P ≤ 1 := opNorm_proj_compl_le_one hU
  constructor
  · have h1 : opNorm ((P * A * P) * (P * Um) * D) ≤ γ * opNorm (P * Um) * δm⁻¹ := by
      calc opNorm ((P * A * P) * (P * Um) * D)
          ≤ opNorm ((P * A * P) * (P * Um)) * opNorm D := opNorm_mul_le _ _
        _ ≤ (opNorm (P * A * P) * opNorm (P * Um)) * opNorm D :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (γ * opNorm (P * Um)) * δm⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hγ (opNorm_nonneg _)) hD
              (opNorm_nonneg _) (mul_nonneg hγ0 (opNorm_nonneg _))
    have h2 : opNorm (P * ((A - Am) * Um) * D) ≤ opNorm ((A - Am) * Um) * δm⁻¹ := by
      calc opNorm (P * ((A - Am) * Um) * D)
          ≤ opNorm (P * ((A - Am) * Um)) * opNorm D := opNorm_mul_le _ _
        _ ≤ (opNorm P * opNorm ((A - Am) * Um)) * opNorm D :=
            mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg _)
        _ ≤ (1 * opNorm ((A - Am) * Um)) * δm⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP (opNorm_nonneg _)) hD
              (opNorm_nonneg _) (mul_nonneg zero_le_one (opNorm_nonneg _))
        _ = opNorm ((A - Am) * Um) * δm⁻¹ := by rw [one_mul]
    have h3 : opNorm (P * Um) ≤ γ * opNorm (P * Um) * δm⁻¹ + opNorm ((A - Am) * Um) * δm⁻¹ := by
      calc opNorm (P * Um)
          = opNorm ((P * A * P) * (P * Um) * D - P * ((A - Am) * Um) * D) := by rw [← hEq]
        _ ≤ opNorm ((P * A * P) * (P * Um) * D) + opNorm (P * ((A - Am) * Um) * D) :=
            opNorm_sub_le _ _
        _ ≤ γ * opNorm (P * Um) * δm⁻¹ + opNorm ((A - Am) * Um) * δm⁻¹ := add_le_add h1 h2
    have h4 : δm * opNorm (P * Um) ≤ γ * opNorm (P * Um) + opNorm ((A - Am) * Um) := by
      have := mul_le_mul_of_nonneg_left h3 hδm.le
      have hne : δm ≠ 0 := hδm.ne'
      calc δm * opNorm (P * Um)
          ≤ δm * (γ * opNorm (P * Um) * δm⁻¹ + opNorm ((A - Am) * Um) * δm⁻¹) := this
        _ = γ * opNorm (P * Um) * (δm * δm⁻¹) + opNorm ((A - Am) * Um) * (δm * δm⁻¹) := by ring
        _ = γ * opNorm (P * Um) + opNorm ((A - Am) * Um) := by rw [mul_inv_cancel₀ hne]; ring
    rw [le_div_iff₀ hgap_pos]
    linarith
  · have h1 : frobNorm ((P * A * P) * (P * Um) * D) ≤ γ * frobNorm (P * Um) * δm⁻¹ := by
      calc frobNorm ((P * A * P) * (P * Um) * D)
          ≤ frobNorm ((P * A * P) * (P * Um)) * opNorm D := frobNorm_mul_le_frobNorm_mul_opNorm _ _
        _ ≤ (opNorm (P * A * P) * frobNorm (P * Um)) * opNorm D :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le_opNorm_mul_frobNorm _ _) (opNorm_nonneg _)
        _ ≤ (γ * frobNorm (P * Um)) * δm⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hγ (frobNorm_nonneg _)) hD
              (opNorm_nonneg _) (mul_nonneg hγ0 (frobNorm_nonneg _))
    have h2 : frobNorm (P * ((A - Am) * Um) * D) ≤ frobNorm ((A - Am) * Um) * δm⁻¹ := by
      calc frobNorm (P * ((A - Am) * Um) * D)
          ≤ frobNorm (P * ((A - Am) * Um)) * opNorm D := frobNorm_mul_le_frobNorm_mul_opNorm _ _
        _ ≤ (opNorm P * frobNorm ((A - Am) * Um)) * opNorm D :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le_opNorm_mul_frobNorm _ _) (opNorm_nonneg _)
        _ ≤ (1 * frobNorm ((A - Am) * Um)) * δm⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP (frobNorm_nonneg _)) hD
              (opNorm_nonneg _) (mul_nonneg zero_le_one (frobNorm_nonneg _))
        _ = frobNorm ((A - Am) * Um) * δm⁻¹ := by rw [one_mul]
    have h3 : frobNorm (P * Um) ≤ γ * frobNorm (P * Um) * δm⁻¹
        + frobNorm ((A - Am) * Um) * δm⁻¹ := by
      calc frobNorm (P * Um)
          = frobNorm ((P * A * P) * (P * Um) * D - P * ((A - Am) * Um) * D) := by rw [← hEq]
        _ ≤ frobNorm ((P * A * P) * (P * Um) * D) + frobNorm (P * ((A - Am) * Um) * D) :=
            frobNorm_sub_le _ _
        _ ≤ γ * frobNorm (P * Um) * δm⁻¹ + frobNorm ((A - Am) * Um) * δm⁻¹ := add_le_add h1 h2
    have h4 : δm * frobNorm (P * Um) ≤ γ * frobNorm (P * Um) + frobNorm ((A - Am) * Um) := by
      have := mul_le_mul_of_nonneg_left h3 hδm.le
      have hne : δm ≠ 0 := hδm.ne'
      calc δm * frobNorm (P * Um)
          ≤ δm * (γ * frobNorm (P * Um) * δm⁻¹ + frobNorm ((A - Am) * Um) * δm⁻¹) := this
        _ = γ * frobNorm (P * Um) * (δm * δm⁻¹) + frobNorm ((A - Am) * Um) * (δm * δm⁻¹) := by ring
        _ = γ * frobNorm (P * Um) + frobNorm ((A - Am) * Um) := by rw [mul_inv_cancel₀ hne]; ring
    rw [le_div_iff₀ hgap_pos]
    linarith

/-- **Deterministic Leave-One-Out Proximity Theorem.**
For `A = A⋆ + E` and the leave-one-out matrix `A^{(m)} = A⋆ + E^{(m)}`, given any orthogonal
alignment `O ∈ O(κ)`, there exists `O^{(m)} ∈ O(κ)` such that `U^{(m)} O^{(m)} - U O` (in both
operator and Frobenius norms) and `U^{(m)} (U^{(m)})ᵀ - U Uᵀ` are bounded by
`(‖(E U^{(m)})_m‖_2 + ‖E‖_op ‖U^{(m)}_m‖_2) / (δm - γ)`. -/
theorem leaveOneOut_proximity_bound {Astar E A : Matrix ι ι ℝ} {U Um : Matrix ι κ ℝ}
    {Λ Λm : κ → ℝ} {δm γ : ℝ} (m : ι)
    (hA : A = Astar + E) (hAherm : A.IsHermitian) (hE : E.IsHermitian)
    (hU : IsOrthonormalCols U) (hUm : IsOrthonormalCols Um)
    (hAU : A * U = U * Matrix.diagonal Λ)
    (hAmUm : looMatrix Astar E m * Um = Um * Matrix.diagonal Λm)
    (hγ0 : 0 ≤ γ) (hγ : opNorm ((1 - U * Uᵀ) * A * (1 - U * Uᵀ)) ≤ γ)
    (hΛm : ∀ j, δm ≤ |Λm j|) (hgap : γ < δm)
    {O : Matrix κ κ ℝ} (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    ∃ Om ∈ Matrix.orthogonalGroup κ ℝ,
      opNorm (Um * Om - U * O) ≤
        Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) ∧
      frobNorm (Um * Om - U * O) ≤
        Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) ∧
      opNorm (Um * Umᵀ - U * Uᵀ) ≤
        2 * Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) := by
  have hgap_pos : 0 < δm - γ := sub_pos.mpr hgap
  obtain ⟨hsinOp, hsinFrob⟩ :=
    sinTheta_twoEigensystem_le hAherm hU hUm hAU hAmUm hγ0 hγ hΛm hgap
  have hsub : A - looMatrix Astar E m = looDiff E m := by
    rw [hA, sub_looMatrix_eq_looDiff]
  rw [hsub] at hsinOp hsinFrob
  have hdiffFrob : frobNorm (looDiff E m * Um) ≤
      rowNorm (E * Um) m + opNorm E * rowNorm Um m :=
    frobNorm_looDiff_mul_le hE Um m
  have hdiffOp : opNorm (looDiff E m * Um) ≤
      rowNorm (E * Um) m + opNorm E * rowNorm Um m :=
    (opNorm_le_frobNorm _).trans hdiffFrob
  have hsinOp' : opNorm ((1 - U * Uᵀ) * Um) ≤
      (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) :=
    hsinOp.trans (div_le_div_of_nonneg_right hdiffOp hgap_pos.le)
  have hsinFrob' : frobNorm ((1 - U * Uᵀ) * Um) ≤
      (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) :=
    hsinFrob.trans (div_le_div_of_nonneg_right hdiffFrob hgap_pos.le)
  obtain ⟨Qm, hQm, hFrob, hOp, _, hProj⟩ := exists_orthogonal_subspace_bounds hUm hU
  have hQm_mul : Qm * Qmᵀ = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff] using hQm
  have hQm_mul' : Qmᵀ * Qm = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff'] using hQm
  have hQmT : Qmᵀ ∈ Matrix.orthogonalGroup κ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hQm_mul'
  have hOm : Qmᵀ * O ∈ Matrix.orthogonalGroup κ ℝ := mul_mem hQmT hO
  have halign : Um * (Qmᵀ * O) - U * O = (Um - U * Qm) * (Qmᵀ * O) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc U Qm (Qmᵀ * O), ← Matrix.mul_assoc Qm Qmᵀ O,
      hQm_mul, Matrix.one_mul]
  refine ⟨Qmᵀ * O, hOm, ?_, ?_, ?_⟩
  · rw [halign, opNorm_mul_orthogonal _ hOm]
    calc
      opNorm (Um - U * Qm) ≤ Real.sqrt 2 * opNorm ((1 - U * Uᵀ) * Um) := hOp
      _ ≤ Real.sqrt 2 * ((rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ)) :=
        mul_le_mul_of_nonneg_left hsinOp' (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) := by
        rw [mul_div_assoc]
  · rw [halign, frobNorm_mul_orthogonal _ hOm]
    calc
      frobNorm (Um - U * Qm) ≤ Real.sqrt 2 * frobNorm ((1 - U * Uᵀ) * Um) := hFrob
      _ ≤ Real.sqrt 2 * ((rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ)) :=
        mul_le_mul_of_nonneg_left hsinFrob' (Real.sqrt_nonneg 2)
      _ = Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) := by
        rw [mul_div_assoc]
  · calc
      opNorm (Um * Umᵀ - U * Uᵀ) ≤ 2 * Real.sqrt 2 * opNorm ((1 - U * Uᵀ) * Um) := hProj
      _ ≤ 2 * Real.sqrt 2 * ((rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ)) :=
        mul_le_mul_of_nonneg_left hsinOp' (by positivity)
      _ = 2 * Real.sqrt 2 * (rowNorm (E * Um) m + opNorm E * rowNorm Um m) / (δm - γ) := by
        rw [mul_div_assoc]

end LeaveOneOut

section EntrywiseExpansion

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- Exact algebraic first-order expansion identity for `U H - A U⋆ Λ⋆⁻¹` where `H = Uᵀ U⋆`. -/
lemma firstOrder_expansion_identity {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} (hA : A = Astar + E) (hAherm : A.IsHermitian)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hAU : A * U = U * Matrix.diagonal Λ)
    (hΛstar : ∀ j, Λstar j ≠ 0) :
    U * (Uᵀ * Ustar) - A * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹) =
      Ustar * Matrix.diagonal Λstar * ((Uᵀ * Ustar)ᵀ * (Uᵀ * Ustar) - 1) *
        Matrix.diagonal (fun j => (Λstar j)⁻¹)
      + E * (U * (Uᵀ * Ustar) - Ustar) * Matrix.diagonal (fun j => (Λstar j)⁻¹)
      - U * (Uᵀ * E * Ustar) * Matrix.diagonal (fun j => (Λstar j)⁻¹) := by
  have hD : Matrix.diagonal Λstar * Matrix.diagonal (fun j => (Λstar j)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun j => Λstar j * (Λstar j)⁻¹) = fun _ => (1 : ℝ) := by
      funext j
      exact mul_inv_cancel₀ (hΛstar j)
    rw [hfun, Matrix.diagonal_one]
  have hAt : Aᵀ = A := by
    ext i j
    simpa using congr_fun (congr_fun hAherm i) j
  have hUtA : Uᵀ * A = Matrix.diagonal Λ * Uᵀ := by
    calc
      Uᵀ * A = Uᵀ * Aᵀ := by rw [hAt]
      _ = (A * U)ᵀ := (Matrix.transpose_mul A U).symm
      _ = (U * Matrix.diagonal Λ)ᵀ := by rw [hAU]
      _ = Matrix.diagonal Λ * Uᵀ := by rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hAstarUstar : Astar * Ustar = Ustar * Matrix.diagonal Λstar := by
    rw [hAstar, Matrix.mul_assoc, hUstar, Matrix.mul_one]
  have hLH : Matrix.diagonal Λ * (Uᵀ * Ustar) =
      Uᵀ * Ustar * Matrix.diagonal Λstar + Uᵀ * E * Ustar := by
    calc
      Matrix.diagonal Λ * (Uᵀ * Ustar) = (Matrix.diagonal Λ * Uᵀ) * Ustar := by
        rw [Matrix.mul_assoc]
      _ = (Uᵀ * A) * Ustar := by rw [hUtA]
      _ = Uᵀ * (Astar * Ustar + E * Ustar) := by rw [hA, Matrix.mul_assoc, Matrix.add_mul]
      _ = Uᵀ * (Ustar * Matrix.diagonal Λstar) + Uᵀ * (E * Ustar) := by
        rw [hAstarUstar, Matrix.mul_add]
      _ = Uᵀ * Ustar * Matrix.diagonal Λstar + Uᵀ * E * Ustar := by
        simp only [Matrix.mul_assoc]
  have hAUH : A * (U * (Uᵀ * Ustar)) =
      U * (Uᵀ * Ustar) * Matrix.diagonal Λstar + U * (Uᵀ * E * Ustar) := by
    calc
      A * (U * (Uᵀ * Ustar)) = (A * U) * (Uᵀ * Ustar) := by rw [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal Λ * (Uᵀ * Ustar)) := by rw [hAU, Matrix.mul_assoc]
      _ = U * (Uᵀ * Ustar * Matrix.diagonal Λstar + Uᵀ * E * Ustar) := by rw [hLH]
      _ = U * (Uᵀ * Ustar) * Matrix.diagonal Λstar + U * (Uᵀ * E * Ustar) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc U (Uᵀ * Ustar) (Matrix.diagonal Λstar)]
  have hcore :
      U * (Uᵀ * Ustar) * Matrix.diagonal Λstar - A * Ustar =
        Ustar * Matrix.diagonal Λstar * ((Uᵀ * Ustar)ᵀ * (Uᵀ * Ustar) - 1)
        + E * (U * (Uᵀ * Ustar) - Ustar)
        - U * (Uᵀ * E * Ustar) := by
    have h1 : Ustar * Matrix.diagonal Λstar * ((Uᵀ * Ustar)ᵀ * (Uᵀ * Ustar) - 1) =
        Astar * (U * (Uᵀ * Ustar)) - Astar * Ustar := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
        hAstarUstar, hAstar]
      simp only [Matrix.mul_assoc]
    have h2 : E * (U * (Uᵀ * Ustar) - Ustar) = E * (U * (Uᵀ * Ustar)) - E * Ustar := by
      rw [Matrix.mul_sub]
    rw [h1, h2]
    have h3 : (Astar * (U * (Uᵀ * Ustar)) - Astar * Ustar) +
        (E * (U * (Uᵀ * Ustar)) - E * Ustar) =
        A * (U * (Uᵀ * Ustar)) - A * Ustar := by
      rw [hA, Matrix.add_mul, Matrix.add_mul]
      abel
    rw [h3, hAUH]
    abel
  have hcore' := congrArg (· * Matrix.diagonal (fun j => (Λstar j)⁻¹)) hcore
  simpa only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc, hD, Matrix.mul_one] using hcore'

/-- Row-wise leave-one-out decoupling of the noise residual `E (U H - U⋆)` at row `m`. -/
lemma rowNorm_noise_residual_le_via_loo (E : Matrix ι ι ℝ) {Ustar U Um : Matrix ι κ ℝ}
    (hUstar : IsOrthonormalCols Ustar) (hUm : IsOrthonormalCols Um) (m : ι) :
    rowNorm (E * (U * (Uᵀ * Ustar) - Ustar)) m ≤
      opNorm E * opNorm (U * Uᵀ - Um * Umᵀ) + rowNorm (E * Um) m + rowNorm (E * Ustar) m := by
  have heq : E * (U * (Uᵀ * Ustar) - Ustar) =
      E * (U * Uᵀ - Um * Umᵀ) * Ustar + (E * Um) * (Umᵀ * Ustar) - E * Ustar := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : rowNorm (E * (U * Uᵀ - Um * Umᵀ) * Ustar) m ≤
      opNorm E * opNorm (U * Uᵀ - Um * Umᵀ) := by
    calc
      rowNorm (E * (U * Uᵀ - Um * Umᵀ) * Ustar) m
          ≤ opNorm (E * (U * Uᵀ - Um * Umᵀ) * Ustar) := rowNorm_le_opNorm _ m
      _ ≤ opNorm (E * (U * Uᵀ - Um * Umᵀ)) * opNorm Ustar := opNorm_mul_le _ _
      _ ≤ (opNorm E * opNorm (U * Uᵀ - Um * Umᵀ)) * 1 :=
          mul_le_mul (opNorm_mul_le _ _) (opNorm_le_one_of_isOrthonormalCols hUstar)
            (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _))
      _ = opNorm E * opNorm (U * Uᵀ - Um * Umᵀ) := mul_one _
  have h2 : rowNorm ((E * Um) * (Umᵀ * Ustar)) m ≤ rowNorm (E * Um) m := by
    have hUmUstar : opNorm (Umᵀ * Ustar) ≤ 1 := by
      calc
        opNorm (Umᵀ * Ustar) ≤ opNorm Umᵀ * opNorm Ustar := opNorm_mul_le _ _
        _ = opNorm Um * opNorm Ustar := by rw [opNorm_transpose]
        _ ≤ 1 * 1 := mul_le_mul (opNorm_le_one_of_isOrthonormalCols hUm)
            (opNorm_le_one_of_isOrthonormalCols hUstar) (opNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      rowNorm ((E * Um) * (Umᵀ * Ustar)) m
          ≤ rowNorm (E * Um) m * opNorm (Umᵀ * Ustar) :=
          rowNorm_mul_le_rowNorm_mul_opNorm _ _ m
      _ ≤ rowNorm (E * Um) m * 1 :=
          mul_le_mul_of_nonneg_left hUmUstar (rowNorm_nonneg _ m)
      _ = rowNorm (E * Um) m := mul_one _
  rw [heq]
  have hsub := rowNorm_sub_le (E * (U * Uᵀ - Um * Umᵀ) * Ustar + (E * Um) * (Umᵀ * Ustar))
    (E * Ustar) m
  have hadd := rowNorm_add_le (E * (U * Uᵀ - Um * Umᵀ) * Ustar) ((E * Um) * (Umᵀ * Ustar)) m
  linarith

/-- Quadratic deviation of `Hᵀ H - 1` bounded by `2 ‖H - O‖_op`. -/
lemma opNorm_gram_sub_one_le (H : Matrix κ κ ℝ) {O : Matrix κ κ ℝ}
    (hH : opNorm H ≤ 1) (hO : O ∈ Matrix.orthogonalGroup κ ℝ) :
    opNorm (Hᵀ * H - 1) ≤ 2 * opNorm (H - O) := by
  have hO_orth : IsOrthonormalCols O := isOrthonormalCols_of_mem_orthogonalGroup hO
  have hO_norm : opNorm O ≤ 1 := opNorm_le_one_of_isOrthonormalCols hO_orth
  have hsplit : Hᵀ * H - 1 = (H - O)ᵀ * H + Oᵀ * (H - O) := by
    rw [Matrix.transpose_sub, sub_mul, mul_sub, show Oᵀ * O = 1 from hO_orth]
    abel
  calc
    opNorm (Hᵀ * H - 1) = opNorm ((H - O)ᵀ * H + Oᵀ * (H - O)) := by rw [hsplit]
    _ ≤ opNorm ((H - O)ᵀ * H) + opNorm (Oᵀ * (H - O)) := opNorm_add_le _ _
    _ ≤ opNorm (H - O)ᵀ * opNorm H + opNorm Oᵀ * opNorm (H - O) :=
      add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
    _ = opNorm (H - O) * opNorm H + opNorm O * opNorm (H - O) := by
      rw [opNorm_transpose, opNorm_transpose]
    _ ≤ opNorm (H - O) * 1 + 1 * opNorm (H - O) :=
      add_le_add
        (mul_le_mul_of_nonneg_left hH (opNorm_nonneg _))
        (mul_le_mul_of_nonneg_right hO_norm (opNorm_nonneg _))
    _ = 2 * opNorm (H - O) := by ring

/-- **First-Order Entrywise (`ℓ_{2→∞}`) Expansion Theorem.**
Under the low-rank signal-plus-noise model `A = A⋆ + E` with leave-one-out eigensystems
`(U^{(m)}, Λ^{(m)})`, there exists an orthogonal alignment `O ∈ O(κ)` bounding
`‖U O - A U⋆ Λ⋆⁻¹‖_{2→∞}` in terms of `‖E‖_op`, the eigengaps, coherence `‖U⋆‖_{2→∞}`,
`‖U‖_{2→∞}`, `max_m ‖(E U^{(m)})_m‖_2`, and `‖E U⋆‖_{2→∞}`. -/
theorem entrywise_firstOrder_expansion {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} {Um : ι → Matrix ι κ ℝ} {Λm : ι → κ → ℝ}
    {Δstar Lstar δ δm γ : ℝ}
    (hA : A = Astar + E) (hAherm : A.IsHermitian) (hE : E.IsHermitian)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ)
    (hΔstar : 0 < Δstar) (hΛstar_lo : ∀ j, Δstar ≤ |Λstar j|)
    (hLstar : 0 ≤ Lstar) (hΛstar_hi : ∀ j, |Λstar j| ≤ Lstar)
    (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|)
    (hγ0 : 0 ≤ γ) (hγ : opNorm ((1 - U * Uᵀ) * A * (1 - U * Uᵀ)) ≤ γ)
    (hδm : 0 < δm) (hgap : γ < δm)
    (hUm : ∀ m, IsOrthonormalCols (Um m))
    (hAmUm : ∀ m, looMatrix Astar E m * Um m = Um m * Matrix.diagonal (Λm m))
    (hΛm : ∀ m j, δm ≤ |Λm m j|) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      twoToInfNorm (U * O - A * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹)) ≤
        (2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
          + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) *
            twoToInfNorm Ustar
        + (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm U
        + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * (⨆ m : ι, rowNorm (E * Um m) m) / Δstar
        + twoToInfNorm (E * Ustar) / Δstar := by
  obtain ⟨O1, hO1, _, _, hO1_quad⟩ :=
    davisKahan_subspace_perturbation hA hAstar hUstar hU hAU hδ hΛ
  set O : Matrix κ κ ℝ := O1ᵀ
  have hO : O ∈ Matrix.orthogonalGroup κ ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hO1' : O1ᵀ * O1 = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hO1
    simpa [O] using hO1'
  refine ⟨O, hO, ?_⟩
  set H : Matrix κ κ ℝ := Uᵀ * Ustar
  set Dstar : Matrix κ κ ℝ := Matrix.diagonal Λstar
  set Dinv : Matrix κ κ ℝ := Matrix.diagonal (fun j => (Λstar j)⁻¹)
  set M : ℝ := ⨆ m : ι, rowNorm (E * Um m) m
  have hgap' : 0 < δm - γ := sub_pos.mpr hgap
  have hE_nn : 0 ≤ opNorm E := opNorm_nonneg E
  have hUstar_nn : 0 ≤ twoToInfNorm Ustar := twoToInfNorm_nonneg Ustar
  have hU_nn : 0 ≤ twoToInfNorm U := twoToInfNorm_nonneg U
  have hEUstar_nn : 0 ≤ twoToInfNorm (E * Ustar) := twoToInfNorm_nonneg (E * Ustar)
  have hM_nn : 0 ≤ M := Real.iSup_nonneg fun m => rowNorm_nonneg (E * Um m) m
  have hRHS_nn :
      0 ≤ (2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
            + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) *
              twoToInfNorm Ustar
          + (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm U
          + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * M / Δstar
          + twoToInfNorm (E * Ustar) / Δstar := by
    positivity
  have hΛstar_ne : ∀ j, Λstar j ≠ 0 := fun j hj => by
    have := hΛstar_lo j
    rw [hj, abs_zero] at this
    linarith
  have hDstar : opNorm Dstar ≤ Lstar :=
    opNorm_diagonal_le Λstar hLstar hΛstar_hi
  have hDinv : opNorm Dinv ≤ Δstar⁻¹ := by
    refine opNorm_diagonal_le (fun j => (Λstar j)⁻¹) (inv_nonneg.mpr hΔstar.le) fun j => ?_
    rw [abs_inv]
    exact inv_anti₀ hΔstar (hΛstar_lo j)
  have hU_op : opNorm U ≤ 1 := opNorm_le_one_of_isOrthonormalCols hU
  have hUstar_op : opNorm Ustar ≤ 1 := opNorm_le_one_of_isOrthonormalCols hUstar
  have hH_op : opNorm H ≤ 1 := by
    calc
      opNorm H ≤ opNorm Uᵀ * opNorm Ustar := opNorm_mul_le Uᵀ Ustar
      _ = opNorm U * opNorm Ustar := by rw [opNorm_transpose]
      _ ≤ 1 * 1 := mul_le_mul hU_op hUstar_op (opNorm_nonneg Ustar) zero_le_one
      _ = 1 := one_mul 1
  have hHO : opNorm (H - O) ≤ (opNorm E / δ) ^ 2 := by
    have hT : (H - O)ᵀ = Ustarᵀ * U - O1 := by
      simp [H, O, Matrix.transpose_sub, Matrix.transpose_mul]
    rw [← opNorm_transpose, hT]
    exact hO1_quad
  have hOH : opNorm (O - H) ≤ (opNorm E / δ) ^ 2 := by
    rw [← opNorm_neg, neg_sub]
    exact hHO
  have hGram : opNorm (Hᵀ * H - 1) ≤ 2 * (opNorm E / δ) ^ 2 :=
    (opNorm_gram_sub_one_le H hH_op hO).trans
      (mul_le_mul_of_nonneg_left hHO (by norm_num))
  have hUEU : opNorm (Uᵀ * E * Ustar) ≤ opNorm E := by
    calc
      opNorm (Uᵀ * E * Ustar) ≤ opNorm (Uᵀ * E) * opNorm Ustar := opNorm_mul_le _ _
      _ ≤ (opNorm Uᵀ * opNorm E) * opNorm Ustar :=
        mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg Ustar)
      _ = (opNorm U * opNorm E) * opNorm Ustar := by rw [opNorm_transpose]
      _ ≤ (1 * opNorm E) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hU_op hE_nn) hUstar_op
          (opNorm_nonneg Ustar) (mul_nonneg zero_le_one hE_nn)
      _ = opNorm E := by ring
  have hIdent :
      U * O - A * Ustar * Dinv =
        (Ustar * Dstar * (Hᵀ * H - 1) * Dinv
          + E * (U * H - Ustar) * Dinv
          - U * (Uᵀ * E * Ustar) * Dinv)
        + U * (O - H) := by
    have hFO := firstOrder_expansion_identity hA hAherm hAstar hUstar hAU hΛstar_ne
    calc
      U * O - A * Ustar * Dinv
          = (U * H - A * Ustar * Dinv) + U * (O - H) := by
            rw [Matrix.mul_sub]
            abel
      _ = (Ustar * Dstar * (Hᵀ * H - 1) * Dinv
            + E * (U * H - Ustar) * Dinv
            - U * (Uᵀ * E * Ustar) * Dinv)
          + U * (O - H) := by rw [hFO]
  rw [twoToInfNorm_le_iff _ hRHS_nn]
  intro m
  rw [hIdent]
  have hsplit :
      rowNorm ((Ustar * Dstar * (Hᵀ * H - 1) * Dinv
          + E * (U * H - Ustar) * Dinv
          - U * (Uᵀ * E * Ustar) * Dinv)
        + U * (O - H)) m ≤
      rowNorm (Ustar * Dstar * (Hᵀ * H - 1) * Dinv) m
        + rowNorm (E * (U * H - Ustar) * Dinv) m
        + rowNorm (U * (Uᵀ * E * Ustar) * Dinv) m
        + rowNorm (U * (O - H)) m := by
    have h1 := rowNorm_add_le
      (Ustar * Dstar * (Hᵀ * H - 1) * Dinv + E * (U * H - Ustar) * Dinv -
        U * (Uᵀ * E * Ustar) * Dinv)
      (U * (O - H)) m
    have h2 := rowNorm_sub_le
      (Ustar * Dstar * (Hᵀ * H - 1) * Dinv + E * (U * H - Ustar) * Dinv)
      (U * (Uᵀ * E * Ustar) * Dinv) m
    have h3 := rowNorm_add_le
      (Ustar * Dstar * (Hᵀ * H - 1) * Dinv)
      (E * (U * H - Ustar) * Dinv) m
    linarith
  have hT1 : rowNorm (Ustar * Dstar * (Hᵀ * H - 1) * Dinv) m ≤
      2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2 * twoToInfNorm Ustar := by
    calc
      rowNorm (Ustar * Dstar * (Hᵀ * H - 1) * Dinv) m
          ≤ rowNorm (Ustar * Dstar * (Hᵀ * H - 1)) m * opNorm Dinv :=
            rowNorm_mul_le_rowNorm_mul_opNorm _ _ m
      _ ≤ (rowNorm (Ustar * Dstar) m * opNorm (Hᵀ * H - 1)) * opNorm Dinv :=
            mul_le_mul_of_nonneg_right (rowNorm_mul_le_rowNorm_mul_opNorm _ _ m) (opNorm_nonneg _)
      _ ≤ ((rowNorm Ustar m * opNorm Dstar) * opNorm (Hᵀ * H - 1)) * opNorm Dinv :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (rowNorm_mul_le_rowNorm_mul_opNorm _ _ m) (opNorm_nonneg _))
              (opNorm_nonneg _)
      _ ≤ ((twoToInfNorm Ustar * Lstar) * (2 * (opNorm E / δ) ^ 2)) * Δstar⁻¹ := by
            refine mul_le_mul ?_ hDinv (opNorm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hGram (opNorm_nonneg _) (by positivity)
            exact mul_le_mul (rowNorm_le_twoToInfNorm Ustar m) hDstar (opNorm_nonneg _) hUstar_nn
      _ = 2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2 * twoToInfNorm Ustar := by
            ring
  have hT3 : rowNorm (U * (Uᵀ * E * Ustar) * Dinv) m ≤ (opNorm E / Δstar) * twoToInfNorm U := by
    calc
      rowNorm (U * (Uᵀ * E * Ustar) * Dinv) m
          ≤ rowNorm (U * (Uᵀ * E * Ustar)) m * opNorm Dinv :=
            rowNorm_mul_le_rowNorm_mul_opNorm _ _ m
      _ ≤ (rowNorm U m * opNorm (Uᵀ * E * Ustar)) * opNorm Dinv :=
            mul_le_mul_of_nonneg_right (rowNorm_mul_le_rowNorm_mul_opNorm _ _ m) (opNorm_nonneg _)
      _ ≤ (twoToInfNorm U * opNorm E) * Δstar⁻¹ := by
            refine mul_le_mul ?_ hDinv (opNorm_nonneg _) (mul_nonneg hU_nn hE_nn)
            exact mul_le_mul (rowNorm_le_twoToInfNorm U m) hUEU (opNorm_nonneg _) hU_nn
      _ = (opNorm E / Δstar) * twoToInfNorm U := by ring
  have hT4 : rowNorm (U * (O - H)) m ≤ (opNorm E / δ) ^ 2 * twoToInfNorm U := by
    calc
      rowNorm (U * (O - H)) m
          ≤ rowNorm U m * opNorm (O - H) := rowNorm_mul_le_rowNorm_mul_opNorm _ _ m
      _ ≤ twoToInfNorm U * (opNorm E / δ) ^ 2 :=
            mul_le_mul (rowNorm_le_twoToInfNorm U m) hOH (opNorm_nonneg _) hU_nn
      _ = (opNorm E / δ) ^ 2 * twoToInfNorm U := by ring
  have hT2 : rowNorm (E * (U * H - Ustar) * Dinv) m ≤
      (2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) * twoToInfNorm Ustar
      + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * M / Δstar
      + twoToInfNorm (E * Ustar) / Δstar := by
    have h1 := rowNorm_noise_residual_le_via_loo E (U := U) hUstar (hUm m) m
    obtain ⟨Om, _, _, _, hproj⟩ :=
      leaveOneOut_proximity_bound m hA hAherm hE hU (hUm m) hAU (hAmUm m) hγ0 hγ (hΛm m) hgap hO
    have hproj' : opNorm (U * Uᵀ - Um m * (Um m)ᵀ) ≤
        2 * Real.sqrt 2 * (rowNorm (E * Um m) m + opNorm E * rowNorm (Um m) m) / (δm - γ) := by
      rw [← opNorm_neg, neg_sub]
      exact hproj
    have hUm_row : rowNorm (Um m) m ≤ (Lstar / δm) * twoToInfNorm Ustar :=
      (rowNorm_looEigenvector_le m hAstar hUstar (hUm m) (hAmUm m) hδm
        (hΛm m) hLstar hΛstar_hi).trans
        (mul_le_mul_of_nonneg_left (rowNorm_le_twoToInfNorm Ustar m) (div_nonneg hLstar hδm.le))
    have hM_ge : rowNorm (E * Um m) m ≤ M :=
      le_ciSup (Set.finite_range fun k => rowNorm (E * Um k) k).bddAbove m
    have hEUstar_ge : rowNorm (E * Ustar) m ≤ twoToInfNorm (E * Ustar) :=
      rowNorm_le_twoToInfNorm (E * Ustar) m
    have hproj'' : opNorm (U * Uᵀ - Um m * (Um m)ᵀ) ≤
        2 * Real.sqrt 2 * (M + opNorm E * ((Lstar / δm) * twoToInfNorm Ustar)) / (δm - γ) := by
      refine hproj'.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (add_le_add hM_ge (mul_le_mul_of_nonneg_left hUm_row hE_nn))
          (by positivity))
        hgap'.le
    have hNoise : rowNorm (E * (U * H - Ustar)) m ≤
        opNorm E * (2 * Real.sqrt 2 * (M
            + opNorm E * ((Lstar / δm) * twoToInfNorm Ustar)) / (δm - γ))
        + M + twoToInfNorm (E * Ustar) := by
      calc
        rowNorm (E * (U * H - Ustar)) m
            ≤ opNorm E * opNorm (U * Uᵀ - Um m * (Um m)ᵀ) + rowNorm (E * Um m) m +
                rowNorm (E * Ustar) m := h1
        _ ≤ opNorm E * (2 * Real.sqrt 2 * (M + opNorm E * ((Lstar / δm) * twoToInfNorm Ustar)) /
              (δm - γ)) + M + twoToInfNorm (E * Ustar) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hproj'' hE_nn) hM_ge) hEUstar_ge
    calc
      rowNorm (E * (U * H - Ustar) * Dinv) m
          ≤ rowNorm (E * (U * H - Ustar)) m * opNorm Dinv :=
            rowNorm_mul_le_rowNorm_mul_opNorm _ _ m
      _ ≤ (opNorm E * (2 * Real.sqrt 2 * (M + opNorm E * ((Lstar / δm) * twoToInfNorm Ustar)) /
            (δm - γ)) + M + twoToInfNorm (E * Ustar)) * Δstar⁻¹ :=
            mul_le_mul hNoise hDinv (opNorm_nonneg _) (by positivity)
      _ = (2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) *
            twoToInfNorm Ustar
          + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * M / Δstar
          + twoToInfNorm (E * Ustar) / Δstar := by
            field_simp [hΔstar.ne', hgap'.ne']
            ring
  linarith

/-- **Entrywise (`ℓ_{2→∞}`) Eigenvector Perturbation Theorem.**
Direct corollary of `entrywise_firstOrder_expansion` bounding `‖U O - U⋆‖_{2→∞}` via the
decomposition `A U⋆ Λ⋆⁻¹ = U⋆ + E U⋆ Λ⋆⁻¹`. -/
theorem entrywise_eigenvector_perturbation {Astar E A : Matrix ι ι ℝ} {Ustar U : Matrix ι κ ℝ}
    {Λstar Λ : κ → ℝ} {Um : ι → Matrix ι κ ℝ} {Λm : ι → κ → ℝ}
    {Δstar Lstar δ δm γ : ℝ}
    (hA : A = Astar + E) (hAherm : A.IsHermitian) (hE : E.IsHermitian)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ)
    (hΔstar : 0 < Δstar) (hΛstar_lo : ∀ j, Δstar ≤ |Λstar j|)
    (hLstar : 0 ≤ Lstar) (hΛstar_hi : ∀ j, |Λstar j| ≤ Lstar)
    (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|)
    (hγ0 : 0 ≤ γ) (hγ : opNorm ((1 - U * Uᵀ) * A * (1 - U * Uᵀ)) ≤ γ)
    (hδm : 0 < δm) (hgap : γ < δm)
    (hUm : ∀ m, IsOrthonormalCols (Um m))
    (hAmUm : ∀ m, looMatrix Astar E m * Um m = Um m * Matrix.diagonal (Λm m))
    (hΛm : ∀ m j, δm ≤ |Λm m j|) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      twoToInfNorm (U * O - Ustar) ≤
        (2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
          + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) *
            twoToInfNorm Ustar
        + (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm U
        + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * (⨆ m : ι, rowNorm (E * Um m) m) / Δstar
        + 2 * twoToInfNorm (E * Ustar) / Δstar := by
  obtain ⟨O, hO, hO_bound⟩ := entrywise_firstOrder_expansion hA hAherm hE hAstar hUstar hU hAU
    hΔstar hΛstar_lo hLstar hΛstar_hi hδ hΛ hγ0 hγ hδm hgap hUm hAmUm hΛm
  refine ⟨O, hO, ?_⟩
  have hAUstar : A * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹) =
      Ustar + E * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹) := by
    have hΛstar_ne : ∀ j, Λstar j ≠ 0 := fun j =>
      abs_pos.mp (lt_of_lt_of_le hΔstar (hΛstar_lo j))
    rw [hA, Matrix.add_mul, Matrix.add_mul, hAstar]
    congr 1
    calc
      Ustar * Matrix.diagonal Λstar * Ustarᵀ * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹)
          = Ustar * Matrix.diagonal Λstar * (Ustarᵀ * Ustar) *
              Matrix.diagonal (fun j => (Λstar j)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = Ustar * (Matrix.diagonal Λstar * Matrix.diagonal (fun j => (Λstar j)⁻¹)) := by
            rw [hUstar, Matrix.mul_one, Matrix.mul_assoc]
      _ = Ustar * Matrix.diagonal (fun j => Λstar j * (Λstar j)⁻¹) := by
            rw [Matrix.diagonal_mul_diagonal]
      _ = Ustar * (1 : Matrix κ κ ℝ) := by
            congr 1
            rw [← Matrix.diagonal_one]
            congr 1
            ext j
            exact mul_inv_cancel₀ (hΛstar_ne j)
      _ = Ustar := Matrix.mul_one Ustar
  have hdecomp : U * O - Ustar =
      (U * O - A * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹)) +
        E * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹) := by
    rw [hAUstar]
    abel
  have hD : opNorm (Matrix.diagonal (fun j => (Λstar j)⁻¹)) ≤ Δstar⁻¹ := by
    apply opNorm_diagonal_le _ (inv_nonneg.mpr hΔstar.le)
    intro j
    rw [abs_inv]
    exact inv_anti₀ hΔstar (hΛstar_lo j)
  have hEUstar : twoToInfNorm (E * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹)) ≤
      twoToInfNorm (E * Ustar) / Δstar := by
    calc
      twoToInfNorm (E * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹))
          ≤ twoToInfNorm (E * Ustar) * opNorm (Matrix.diagonal (fun j => (Λstar j)⁻¹)) :=
            twoToInfNorm_mul_le _ _
      _ ≤ twoToInfNorm (E * Ustar) * Δstar⁻¹ :=
            mul_le_mul_of_nonneg_left hD (twoToInfNorm_nonneg _)
      _ = twoToInfNorm (E * Ustar) / Δstar := by rw [div_eq_mul_inv]
  have htri := twoToInfNorm_add_le
    (U * O - A * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹))
    (E * Ustar * Matrix.diagonal (fun j => (Λstar j)⁻¹))
  rw [← hdecomp] at htri
  have h2 : twoToInfNorm (E * Ustar) / Δstar + twoToInfNorm (E * Ustar) / Δstar =
      2 * twoToInfNorm (E * Ustar) / Δstar := by ring
  linarith

/-- **Bootstrapped Entrywise (`ℓ_{2→∞}`) Eigenvector Perturbation Theorem.**
Under the small-noise condition `‖E‖_op / Δ⋆ + (‖E‖_op / δ)² ≤ 1 / 2`, eliminates
`‖U‖_{2→∞}` from the right-hand side to obtain an explicit closed-form bound on
`‖U O - U⋆‖_{2→∞}` solely in terms of `‖U⋆‖_{2→∞}`, `max_m ‖(E U^{(m)})_m‖_2`, and
`‖E U⋆‖_{2→∞}`. -/
theorem entrywise_eigenvector_perturbation_bootstrap {Astar E A : Matrix ι ι ℝ}
    {Ustar U : Matrix ι κ ℝ} {Λstar Λ : κ → ℝ} {Um : ι → Matrix ι κ ℝ} {Λm : ι → κ → ℝ}
    {Δstar Lstar δ δm γ : ℝ}
    (hA : A = Astar + E) (hAherm : A.IsHermitian) (hE : E.IsHermitian)
    (hAstar : Astar = Ustar * Matrix.diagonal Λstar * Ustarᵀ)
    (hUstar : IsOrthonormalCols Ustar) (hU : IsOrthonormalCols U)
    (hAU : A * U = U * Matrix.diagonal Λ)
    (hΔstar : 0 < Δstar) (hΛstar_lo : ∀ j, Δstar ≤ |Λstar j|)
    (hLstar : 0 ≤ Lstar) (hΛstar_hi : ∀ j, |Λstar j| ≤ Lstar)
    (hδ : 0 < δ) (hΛ : ∀ j, δ ≤ |Λ j|)
    (hγ0 : 0 ≤ γ) (hγ : opNorm ((1 - U * Uᵀ) * A * (1 - U * Uᵀ)) ≤ γ)
    (hδm : 0 < δm) (hgap : γ < δm)
    (hUm : ∀ m, IsOrthonormalCols (Um m))
    (hAmUm : ∀ m, looMatrix Astar E m * Um m = Um m * Matrix.diagonal (Λm m))
    (hΛm : ∀ m j, δm ≤ |Λm m j|)
    (hsmall : opNorm E / Δstar + (opNorm E / δ) ^ 2 ≤ 1 / 2) :
    ∃ O ∈ Matrix.orthogonalGroup κ ℝ,
      twoToInfNorm (U * O - Ustar) ≤
        2 * ((2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
          + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))
          + opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar
        + (1 + 2 * Real.sqrt 2 * opNorm E / (δm - γ)) * (⨆ m : ι, rowNorm (E * Um m) m) / Δstar
        + 2 * twoToInfNorm (E * Ustar) / Δstar) := by
  obtain ⟨O, hO, hbound⟩ := entrywise_eigenvector_perturbation
    hA hAherm hE hAstar hUstar hU hAU hΔstar hΛstar_lo hLstar hΛstar_hi
    hδ hΛ hγ0 hγ hδm hgap hUm hAmUm hΛm
  refine ⟨O, hO, ?_⟩
  have hOOt : O * Oᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hO
  have hOt : IsOrthonormalCols Oᵀ := by
    simpa [IsOrthonormalCols] using hOOt
  have hU_le : twoToInfNorm U ≤ twoToInfNorm (U * O) := by
    calc
      twoToInfNorm U = twoToInfNorm ((U * O) * Oᵀ) := by
        rw [Matrix.mul_assoc, hOOt, Matrix.mul_one]
      _ ≤ twoToInfNorm (U * O) * opNorm Oᵀ := twoToInfNorm_mul_le (U * O) Oᵀ
      _ ≤ twoToInfNorm (U * O) * 1 :=
        mul_le_mul_of_nonneg_left (opNorm_le_one_of_isOrthonormalCols hOt) (twoToInfNorm_nonneg _)
      _ = twoToInfNorm (U * O) := mul_one _
  have hU_tri : twoToInfNorm U ≤ twoToInfNorm (U * O - Ustar) + twoToInfNorm Ustar :=
    hU_le.trans (by simpa [sub_add_cancel] using twoToInfNorm_add_le (U * O - Ustar) Ustar)
  have h1 : (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm U ≤
      (1 / 2) * twoToInfNorm (U * O - Ustar) +
        (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar := by
    have hc : 0 ≤ opNorm E / Δstar + (opNorm E / δ) ^ 2 := by
      have := opNorm_nonneg E
      positivity
    calc
      (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm U
          ≤ (opNorm E / Δstar + (opNorm E / δ) ^ 2) *
              (twoToInfNorm (U * O - Ustar) + twoToInfNorm Ustar) :=
            mul_le_mul_of_nonneg_left hU_tri hc
      _ = (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm (U * O - Ustar) +
            (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar := mul_add _ _ _
      _ ≤ (1 / 2) * twoToInfNorm (U * O - Ustar) +
            (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar :=
            add_le_add (mul_le_mul_of_nonneg_right hsmall (twoToInfNorm_nonneg _)) le_rfl
  have h2 :
      (2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
        + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))
        + opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar =
      (2 * (Lstar / Δstar) * (opNorm E / δ) ^ 2
        + 2 * Real.sqrt 2 * (opNorm E) ^ 2 * (Lstar / δm) / (Δstar * (δm - γ))) *
          twoToInfNorm Ustar
      + (opNorm E / Δstar + (opNorm E / δ) ^ 2) * twoToInfNorm Ustar := by
    ring
  linarith

end EntrywiseExpansion

end PaperLib.Analysis.Spectral.EntrywiseEigenvectorPerturbation
