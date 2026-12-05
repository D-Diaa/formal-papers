module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAlgebra

import PaperLib.Analysis.Matrix.SymmetricAdjoint

/-!
# Relative Spectra, Finsler $L^p$ Distances, and Toeplitz Trace Bounds on Hermitian Norms

Under standard Lean axioms, metric, spectral, order-theoretic, and convex-trace infrastructure on
positive definite
$n \times n$ complex Hermitian matrices: `relTransferMatrix`, `logRelEig`, normalized $L^p$ and
$L^\infty$ distances (`hermitianDist`, `hermitianSupDist`), frame geodesic rays
(`hermitianGeodesicRay`), unconditional $L^\infty$ and $L^p$ rooftop join inequalities,
Weyl–Loewner perturbation bounds, chordal ray convergence, Berezin–Toeplitz / Peierls–Bogoliubov
convex Jensen trace inequalities, and concrete non-commuting / non-diagonal $2 \times 2$ witnesses.

## Main declarations

* Spectrum & rays: `ComplexGeometricAnalysis.relTransferMatrix`,
  `ComplexGeometricAnalysis.posDef_relTransferMatrix`, `ComplexGeometricAnalysis.logRelEig`,
  `ComplexGeometricAnalysis.hermitianGeodesicRay`.
* Distances: `ComplexGeometricAnalysis.hermitianDist`, `ComplexGeometricAnalysis.hermitianSupDist`,
  `ComplexGeometricAnalysis.hermitianDist_eq_zero_iff`,
  `ComplexGeometricAnalysis.hermitianSupDist_eq_sSup_log_ratio`,
  `ComplexGeometricAnalysis.hermitianSupDist_triangle`,
  `ComplexGeometricAnalysis.hermitianDist_mono_exponent`,
  `ComplexGeometricAnalysis.tendsto_hermitianDist_atTop`.
* Rooftop, perturbation, & Toeplitz:
  `ComplexGeometricAnalysis.hermitianSupDist_le_max_of_sub_posSemidef`,
  `ComplexGeometricAnalysis.hermitianDist_rpow_le_add_of_sub_posSemidef`,
  `ComplexGeometricAnalysis.abs_hermitianDist_sub_le_of_loewner_bounds`,
  `ComplexGeometricAnalysis.tendsto_hermitianDist_div_atTop_of_supDist_bounded`,
  `ComplexGeometricAnalysis.sum_convex_eigenvalues_le_trace_sum`,
  `ComplexGeometricAnalysis.exists_strict_toeplitz_jensen_two`.
-/

@[expose] public section
noncomputable section
open Complex Filter Finset Matrix Set
open scoped ComplexConjugate ComplexOrder MatrixOrder Topology
namespace ComplexGeometricAnalysis
variable {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}

/-! ### Part 1: Relative Hermitian transfer matrix and logarithmic relative eigenvalues -/

/-- The symmetric **relative Hermitian transfer matrix** $A^{-1/2} B A^{-1/2}$. -/
def relTransferMatrix (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  TauCeti.MongeAmpere.posDefInvSqrt hA * B * TauCeti.MongeAmpere.posDefInvSqrt hA

theorem relTransferMatrix_def (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℂ) :
    relTransferMatrix hA B =
      TauCeti.MongeAmpere.posDefInvSqrt hA * B * TauCeti.MongeAmpere.posDefInvSqrt hA := rfl

@[simp, grind =] theorem relTransferMatrix_self (hA : A.PosDef) : relTransferMatrix hA A = 1 :=
  TauCeti.MongeAmpere.posDefInvSqrt_mul_self_mul hA

@[simp, grind =] theorem relTransferMatrix_sub (hA : A.PosDef) (B₁ B₂ : Matrix (Fin n) (Fin n) ℂ) :
    relTransferMatrix hA (B₁ - B₂) = relTransferMatrix hA B₁ - relTransferMatrix hA B₂ := by
  simp [relTransferMatrix_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =]
theorem relTransferMatrix_smul (hA : A.PosDef) (c : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    relTransferMatrix hA (c • B) = c • relTransferMatrix hA B := by simp [relTransferMatrix_def]

private theorem posSemidef_relTransferMatrix (hA : A.PosDef) (hB : B.PosSemidef) :
    (relTransferMatrix hA B).PosSemidef := by
  rw [relTransferMatrix_def]; nth_rw 1 [← (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hA).eq]
  exact hB.conjTranspose_mul_mul_same (TauCeti.MongeAmpere.posDefInvSqrt hA)

/-- If $A$ and $B$ are positive definite, then $A^{-1/2} B A^{-1/2}$ is positive definite. -/
theorem posDef_relTransferMatrix (hA : A.PosDef) (hB : B.PosDef) :
    (relTransferMatrix hA B).PosDef := by
  rw [relTransferMatrix_def]; nth_rw 1 [← (TauCeti.MongeAmpere.isHermitian_posDefInvSqrt hA).eq]
  exact hB.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_iff_isUnit.mpr (TauCeti.MongeAmpere.isUnit_posDefInvSqrt hA))

private theorem charpoly_relTransferMatrix (hA : A.PosDef) (B : Matrix (Fin n) (Fin n) ℂ) :
    (relTransferMatrix hA B).charpoly = (A⁻¹ * B).charpoly := by
  rw [relTransferMatrix_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    TauCeti.MongeAmpere.posDefInvSqrt_sq hA]

/-- **Logarithmic relative eigenvalues** $\frac{1}{2}\log\lambda_i(A^{-1/2} B A^{-1/2})$. -/
def logRelEig (hA : A.PosDef) (hB : B.PosDef) : Fin n → ℝ :=
  fun i ↦ (1 / 2 : ℝ) * Real.log ((posDef_relTransferMatrix hA hB).isHermitian.eigenvalues i)

theorem logRelEig_def (hA : A.PosDef) (hB : B.PosDef) : logRelEig hA hB =
    fun i ↦ (1 / 2 : ℝ) * Real.log ((posDef_relTransferMatrix hA hB).isHermitian.eigenvalues i) :=
  rfl

theorem logRelEig_apply (hA : A.PosDef) (hB : B.PosDef) (i : Fin n) : logRelEig hA hB i =
    (1 / 2 : ℝ) * Real.log ((posDef_relTransferMatrix hA hB).isHermitian.eigenvalues i) := rfl

private theorem multiset_eigenvalues_eq_of_charpoly_diagonal {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (d : Fin n → ℝ)
    (hchar : M.charpoly = (diagonal fun i ↦ (d i : ℂ)).charpoly) :
    Multiset.map hM.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
  have hr : M.charpoly.roots = Multiset.map (fun i ↦ (d i : ℂ)) Finset.univ.val := by
    rw [hchar, charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  simpa [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map Complex.re) (hM.roots_charpoly_eq_eigenvalues.symm.trans hr)

private theorem eigenvalues_eq_of_eq_smul_one {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    {c : ℝ} (hMc : M = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) (i : Fin n) :
    hM.eigenvalues i = c := by
  have hd : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = diagonal fun _ : Fin n ↦ (c : ℂ) := by
    ext j k; by_cases hjk : j = k <;> simp [hjk]
  have hms := multiset_eigenvalues_eq_of_charpoly_diagonal hM (fun _ ↦ c) (by rw [hMc, hd])
  obtain ⟨_, _, h⟩ := Multiset.mem_map.mp (hms ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  exact h.symm

@[simp, grind =] theorem logRelEig_self (hA : A.PosDef) (i : Fin n) : logRelEig hA hA i = 0 := by
  rw [logRelEig_apply, eigenvalues_eq_of_eq_smul_one _ (c := 1) (by simp) i, Real.log_one, mul_zero]

private theorem charpoly_conjTranspose_inv_mul {A B P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) :
    ((Pᴴ * A * P)⁻¹ * (Pᴴ * B * P)).charpoly = (A⁻¹ * B).charpoly := by
  have hPd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hPHd : IsUnit Pᴴ.det := det_conjTranspose P ▸ hPd.star
  calc ((Pᴴ * A * P)⁻¹ * (Pᴴ * B * P)).charpoly
      = ((P⁻¹ * A⁻¹ * ((Pᴴ)⁻¹ * Pᴴ) * B) * P).charpoly := by
        simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
    _ = ((P⁻¹ * (A⁻¹ * B)) * P).charpoly := by
        rw [nonsing_inv_mul Pᴴ hPHd, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (A⁻¹ * B).charpoly := by
        rw [charpoly_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv P hPd, Matrix.one_mul]

/-- Simultaneous congruence by any invertible matrix $P$ preserves `logRelEig`. -/
theorem logRelEig_conjTranspose_mul_mul {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hA : A.PosDef) (hB : B.PosDef) (hPA : (Pᴴ * A * P).PosDef) (hPB : (Pᴴ * B * P).PosDef) :
    logRelEig hPA hPB = logRelEig hA hB := by
  have heig : (posDef_relTransferMatrix hPA hPB).isHermitian.eigenvalues =
      (posDef_relTransferMatrix hA hB).isHermitian.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, charpoly_relTransferMatrix,
      charpoly_relTransferMatrix, charpoly_conjTranspose_inv_mul hP]
  ext i; rw [logRelEig_apply, logRelEig_apply, heig]

/-- Scaling $B = e^{2c} A$ sets every `logRelEig hA hB i` to $c$. -/
theorem logRelEig_smul_exp {c : ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hBA : B = (Real.exp (2 * c) : ℂ) • A) (i : Fin n) : logRelEig hA hB i = c := by
  have heig := eigenvalues_eq_of_eq_smul_one (posDef_relTransferMatrix hA hB).isHermitian
    (c := Real.exp (2 * c)) (by rw [hBA, relTransferMatrix_smul, relTransferMatrix_self]) i
  rw [logRelEig_apply, heig, Real.log_exp]; ring

/-! ### Part 2: Normalized $L^p$ and $L^\infty$ distances on positive definite matrices -/

/-- Normalized **Finsler $L^p$ distance**
$d_p(A, B) = \bigl(\frac{1}{n}\sum_{i=1}^n \lvert\mu_i(A, B)\rvert^p\bigr)^{1/p}$ ($0$ if $n = 0$
or $p \le 0$). -/
def hermitianDist (p : ℝ) (hA : A.PosDef) (hB : B.PosDef) : ℝ :=
  if n = 0 ∨ p ≤ 0 then 0 else ((∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ)) ^ p⁻¹

theorem hermitianDist_def (p : ℝ) (hA : A.PosDef) (hB : B.PosDef) : hermitianDist p hA hB =
    if n = 0 ∨ p ≤ 0 then 0 else ((∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ)) ^ p⁻¹ := rfl

/-- Active-regime formula for `hermitianDist` when $0 < n$ and $0 < p$. -/
theorem hermitianDist_of_pos (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianDist p hA hB = ((∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ)) ^ p⁻¹ := by
  rw [hermitianDist_def, ite_eq_right_iff.mpr fun h ↦
    (h.elim (fun h0 ↦ absurd (h0 ▸ hn) (Nat.lt_irrefl 0)) (not_lt_of_ge · hp)).elim]

@[simp, grind =] theorem hermitianDist_of_nonpos {p : ℝ} (hp : p ≤ 0)
    (hA : A.PosDef) (hB : B.PosDef) : hermitianDist p hA hB = 0 := by simp [hermitianDist_def, hp]

@[simp, grind =] theorem hermitianDist_zero_dim (p : ℝ) {A B : Matrix (Fin 0) (Fin 0) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : hermitianDist p hA hB = 0 := by simp [hermitianDist_def]

private theorem hermitianDist_rpow (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    (hA : A.PosDef) (hB : B.PosDef) :
    (hermitianDist p hA hB) ^ p = (∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ) := by
  rw [hermitianDist_of_pos hn hp,
    ← Real.rpow_mul (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Nat.cast_nonneg n)), inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- **$L^\infty$ multiplicative-gap distance** $d_\infty(A, B) = \max_i \lvert\mu_i(A, B)\rvert$. -/
def hermitianSupDist (hA : A.PosDef) (hB : B.PosDef) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |logRelEig hA hB i|)
  else 0

theorem hermitianSupDist_def (hA : A.PosDef) (hB : B.PosDef) : hermitianSupDist hA hB =
    if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |logRelEig hA hB i|)
    else 0 := rfl

/-- Active-regime formula for `hermitianSupDist` when $0 < n$. -/
theorem hermitianSupDist_of_pos (hn : 0 < n) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianSupDist hA hB =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |logRelEig hA hB i|) := by
  simp [hermitianSupDist_def, hn]

@[simp, grind =] theorem hermitianSupDist_zero_dim {A B : Matrix (Fin 0) (Fin 0) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) : hermitianSupDist hA hB = 0 := by simp [hermitianSupDist_def]

private theorem abs_logRelEig_le_hermitianSupDist (hA : A.PosDef) (hB : B.PosDef) (i : Fin n) :
    |logRelEig hA hB i| ≤ hermitianSupDist hA hB := by
  rw [hermitianSupDist_of_pos (Nat.zero_lt_of_lt i.isLt)]
  exact Finset.le_sup' (fun j ↦ |logRelEig hA hB j|) (Finset.mem_univ i)

private theorem hermitianSupDist_le_iff (hA : A.PosDef) (hB : B.PosDef) {c : ℝ} (hc : 0 ≤ c) :
    hermitianSupDist hA hB ≤ c ↔ ∀ i : Fin n, |logRelEig hA hB i| ≤ c := by
  by_cases hn : 0 < n
  · refine ⟨fun h i ↦ (abs_logRelEig_le_hermitianSupDist hA hB i).trans h, fun h ↦ ?_⟩
    rw [hermitianSupDist_of_pos hn]; exact Finset.sup'_le _ _ fun i _ ↦ h i
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp [hc]

/-- `hermitianDist` is nonnegative for all $p \in \mathbb{R}$. -/
theorem hermitianDist_nonneg (p : ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    0 ≤ hermitianDist p hA hB := by
  rw [hermitianDist_def]; split_ifs; · exact le_rfl
  exact Real.rpow_nonneg (div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg n)) _

@[simp, grind =] theorem hermitianDist_self (p : ℝ) (hA : A.PosDef) :
    hermitianDist p hA hA = 0 := by
  rw [hermitianDist_def]; split_ifs with h; · rfl
  push Not at h; simp [Real.zero_rpow h.2.ne', Real.zero_rpow (inv_pos.mpr h.2).ne']

/-- `hermitianSupDist` is nonnegative. -/
theorem hermitianSupDist_nonneg (hA : A.PosDef) (hB : B.PosDef) : 0 ≤ hermitianSupDist hA hB := by
  by_cases hn : 0 < n
  · exact (abs_nonneg _).trans (abs_logRelEig_le_hermitianSupDist hA hB ⟨0, hn⟩)
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp

@[simp, grind =] theorem hermitianSupDist_self (hA : A.PosDef) : hermitianSupDist hA hA = 0 :=
  le_antisymm ((hermitianSupDist_le_iff hA hA le_rfl).mpr fun _ ↦ by simp)
    (hermitianSupDist_nonneg hA hA)

/-- Congruence invariance of `hermitianDist`. -/
theorem hermitianDist_conjTranspose_mul_mul (p : ℝ) {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hA : A.PosDef) (hB : B.PosDef) (hPA : (Pᴴ * A * P).PosDef) (hPB : (Pᴴ * B * P).PosDef) :
    hermitianDist p hPA hPB = hermitianDist p hA hB := by
  simp only [hermitianDist_def, logRelEig_conjTranspose_mul_mul hP hA hB hPA hPB]

/-- Congruence invariance of `hermitianSupDist`. -/
theorem hermitianSupDist_conjTranspose_mul_mul {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (hA : A.PosDef) (hB : B.PosDef) (hPA : (Pᴴ * A * P).PosDef) (hPB : (Pᴴ * B * P).PosDef) :
    hermitianSupDist hPA hPB = hermitianSupDist hA hB := by
  simp only [hermitianSupDist_def, logRelEig_conjTranspose_mul_mul hP hA hB hPA hPB]

private theorem sum_eq_of_multiset_map_eq {α : Type*} (f g : Fin n → α) (φ : α → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∑ i : Fin n, φ (f i) = ∑ i : Fin n, φ (g i) := by
  simpa only [Finset.sum, Multiset.map_map, Function.comp_def] using
    congrArg (fun m ↦ (m.map φ).sum) h

private theorem sup'_eq_of_multiset_map_eq {α : Type*} (hn : 0 < n) (f g : Fin n → α) (φ : α → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ φ (f i)) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ φ (g i)) := by
  have hle (u v : Fin n → α)
      (huv : Multiset.map u Finset.univ.val = Multiset.map v Finset.univ.val) :
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ φ (u i)) ≤
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ φ (v i)) :=
    Finset.sup'_le _ _ fun i _ ↦ by
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (huv ▸ Multiset.mem_map_of_mem u (Finset.mem_univ i))
      exact hj ▸ Finset.le_sup' (fun k ↦ φ (v k)) (Finset.mem_univ j)
  exact le_antisymm (hle f g h) (hle g f h.symm)

private theorem inv_diagonal_of_pos {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal fun i ↦ (d i : ℂ))⁻¹ = diagonal fun i ↦ (((d i)⁻¹ : ℝ) : ℂ) :=
  Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    exact mod_cast mul_inv_cancel₀ (hd i).ne'

private theorem multiset_eigenvalues_relTransferMatrix_of_diag {P : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℝ} (hA : A.PosDef) (hB : B.PosDef) (hP : IsUnit P) (ha : ∀ i, 0 < a i)
    (hPA : Pᴴ * A * P = diagonal fun i ↦ (a i : ℂ))
    (hPB : Pᴴ * B * P = diagonal fun i ↦ (b i : ℂ)) :
    Multiset.map (posDef_relTransferMatrix hA hB).isHermitian.eigenvalues Finset.univ.val =
      Multiset.map (fun i ↦ b i / a i) Finset.univ.val := by
  apply multiset_eigenvalues_eq_of_charpoly_diagonal
  rw [charpoly_relTransferMatrix, ← charpoly_conjTranspose_inv_mul hP, hPA, hPB,
    inv_diagonal_of_pos ha, diagonal_mul_diagonal]; congr 2; ext i; push_cast; ring

/-- **Simultaneous-diagonal evaluation of `hermitianDist`** for an invertible congruence frame. -/
theorem hermitianDist_eq_of_conjTranspose_mul_eq_diagonal (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    {P : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hP : IsUnit P) (ha : ∀ i, 0 < a i) (hPA : Pᴴ * A * P = diagonal fun i ↦ (a i : ℂ))
    (hPB : Pᴴ * B * P = diagonal fun i ↦ (b i : ℂ)) : hermitianDist p hA hB =
      ((∑ i : Fin n, |(1 / 2 : ℝ) * Real.log (b i / a i)| ^ p) / (n : ℝ)) ^ p⁻¹ := by
  rw [hermitianDist_of_pos hn hp]; simp only [logRelEig_apply,
    sum_eq_of_multiset_map_eq _ _ (fun x ↦ |(1 / 2 : ℝ) * Real.log x| ^ p)
      (multiset_eigenvalues_relTransferMatrix_of_diag hA hB hP ha hPA hPB)]

/-- **Simultaneous-diagonal evaluation of `hermitianSupDist`** for an invertible frame. -/
theorem hermitianSupDist_eq_of_conjTranspose_mul_eq_diagonal (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hP : IsUnit P) (ha : ∀ i, 0 < a i) (hPA : Pᴴ * A * P = diagonal fun i ↦ (a i : ℂ))
    (hPB : Pᴴ * B * P = diagonal fun i ↦ (b i : ℂ)) : hermitianSupDist hA hB =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ |(1 / 2 : ℝ) * Real.log (b i / a i)|) := by
  rw [hermitianSupDist_of_pos hn]
  exact sup'_eq_of_multiset_map_eq hn _ _ (fun x ↦ |(1 / 2 : ℝ) * Real.log x|)
    (multiset_eigenvalues_relTransferMatrix_of_diag hA hB hP ha hPA hPB)

/-- Conformal scaling law for `hermitianDist`: when $B = e^{2c} A$, $d_p(A, B) = \lvert c\rvert$. -/
theorem hermitianDist_smul_exp (hn : 0 < n) {p : ℝ} (hp : 0 < p) {c : ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : B = (Real.exp (2 * c) : ℂ) • A) :
    hermitianDist p hA hB = |c| := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; rw [hermitianDist_of_pos hn hp]
  simp only [logRelEig_smul_exp hA hB hBA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hn_ne, ← Real.rpow_mul (abs_nonneg c),
    mul_inv_cancel₀ hp.ne', Real.rpow_one]

private theorem multiset_abs_logRelEig_comm (hA : A.PosDef) (hB : B.PosDef) :
    Multiset.map (fun i ↦ |logRelEig hA hB i|) Finset.univ.val =
      Multiset.map (fun i ↦ |logRelEig hB hA i|) Finset.univ.val := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ :=
    TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  have hPA' : Pᴴ * A * P = diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℂ) := by simpa using hPA
  have h₁ := congrArg (Multiset.map fun x : ℝ ↦ |(1 / 2 : ℝ) * Real.log x|)
    (multiset_eigenvalues_relTransferMatrix_of_diag hA hB hP (fun _ ↦ zero_lt_one) hPA' hPB)
  have h₂ := congrArg (Multiset.map fun x : ℝ ↦ |(1 / 2 : ℝ) * Real.log x|)
    (multiset_eigenvalues_relTransferMatrix_of_diag hB hA hP hμ hPB hPA')
  simp only [Multiset.map_map, Function.comp_def] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm); congr 1; ext i
  rw [div_one, Real.log_div one_ne_zero (hμ i).ne', Real.log_one, zero_sub, mul_neg, abs_neg]

/-- **Symmetry of `hermitianDist`**: $d_p(A, B) = d_p(B, A)$. -/
theorem hermitianDist_comm (p : ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianDist p hA hB = hermitianDist p hB hA := by
  simp only [hermitianDist_def,
    sum_eq_of_multiset_map_eq _ _ (· ^ p) (multiset_abs_logRelEig_comm hA hB)]

/-- **Symmetry of `hermitianSupDist`**: $d_\infty(A, B) = d_\infty(B, A)$. -/
theorem hermitianSupDist_comm (hA : A.PosDef) (hB : B.PosDef) :
    hermitianSupDist hA hB = hermitianSupDist hB hA := by
  by_cases hn : 0 < n
  · rw [hermitianSupDist_of_pos hn, hermitianSupDist_of_pos hn]
    exact sup'_eq_of_multiset_map_eq hn _ _ id (multiset_abs_logRelEig_comm hA hB)
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp

private theorem eq_of_forall_logRelEig_eq_zero (hA : A.PosDef) (hB : B.PosDef)
    (h0 : ∀ i : Fin n, logRelEig hA hB i = 0) : A = B := by
  obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ :=
    TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
  have hms := multiset_eigenvalues_relTransferMatrix_of_diag hA hB hP (fun _ ↦ zero_lt_one)
    (by simpa using hPA) hPB
  have hμ1 (i : Fin n) : μ i = 1 := by
    obtain ⟨j, _, hj⟩ :=
      Multiset.mem_map.mp (hms.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    have hlog : Real.log (μ i) = 0 := by
      have hj0 := h0 j; rw [logRelEig_apply, hj, div_one] at hj0; linarith
    exact ((Real.log_eq_zero.mp hlog).resolve_left (hμ i).ne').resolve_right (by linarith [hμ i])
  have hPH : IsUnit Pᴴ :=
    (isUnit_iff_isUnit_det _).mpr (det_conjTranspose P ▸ ((isUnit_iff_isUnit_det P).mp hP).star)
  have hPB1 : Pᴴ * B * P = 1 := by simpa [hμ1, ← diagonal_one] using hPB
  exact hPH.mul_left_cancel (hP.mul_right_cancel (hPA.trans hPB1.symm))

/-- **Identity of indiscernibles for `hermitianDist`**: for $p > 0$, $d_p(A, B) = 0 \iff A = B$. -/
theorem hermitianDist_eq_zero_iff {p : ℝ} (hp : 0 < p) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianDist p hA hB = 0 ↔ A = B := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hermitianDist_self p hA⟩; by_cases hn : 0 < n
  · have hrpow : (hermitianDist p hA hB) ^ p = 0 := by rw [h0, Real.zero_rpow hp.ne']
    rw [hermitianDist_rpow hn hp, div_eq_zero_iff] at hrpow
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).mp
      (hrpow.resolve_right (Nat.cast_ne_zero.mpr hn.ne'))
    refine eq_of_forall_logRelEig_eq_zero hA hB fun i ↦ ?_
    by_contra hne; exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) p).ne' (hsum i (Finset.mem_univ i))
  · obtain rfl := Nat.eq_zero_of_not_pos hn; exact Matrix.ext fun i ↦ i.elim0

/-- **Identity of indiscernibles for `hermitianSupDist`**: $d_\infty(A, B) = 0 \iff A = B$. -/
theorem hermitianSupDist_eq_zero_iff (hA : A.PosDef) (hB : B.PosDef) :
    hermitianSupDist hA hB = 0 ↔ A = B :=
  ⟨fun h0 ↦ eq_of_forall_logRelEig_eq_zero hA hB fun i ↦ abs_eq_zero.mp
    (le_antisymm (((hermitianSupDist_le_iff hA hB le_rfl).mp h0.le) i) (abs_nonneg _)),
    fun h ↦ h ▸ hermitianSupDist_self hA⟩

private theorem star_dotProduct_mulVec_conj (M P : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    star (P *ᵥ w) ⬝ᵥ M *ᵥ (P *ᵥ w) = star w ⬝ᵥ (Pᴴ * M * P) *ᵥ w := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec]

private theorem re_quadForm_diagonal (d : Fin n → ℝ) (w : Fin n → ℂ) :
    (star w ⬝ᵥ diagonal (fun i ↦ (d i : ℂ)) *ᵥ w).re = ∑ i : Fin n, d i * ‖w i‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show star (w i) * ((d i : ℂ) * w i) = (d i : ℂ) * (w i * star (w i)) by ring,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem re_quadForm_diagonal_single (d : Fin n → ℝ) (i : Fin n) :
    (star (Pi.single i (1 : ℂ)) ⬝ᵥ diagonal (fun j ↦ (d j : ℂ)) *ᵥ Pi.single i 1).re = d i := by
  rw [re_quadForm_diagonal, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- **Quadratic form characterization of `hermitianSupDist`** ($c \ge 0$). -/
theorem hermitianSupDist_le_iff_quadForm_bounds (hA : A.PosDef) (hB : B.PosDef) {c : ℝ}
    (hc : 0 ≤ c) : hermitianSupDist hA hB ≤ c ↔ ∀ v : Fin n → ℂ,
      Real.exp (-2 * c) * (star v ⬝ᵥ A *ᵥ v).re ≤ (star v ⬝ᵥ B *ᵥ v).re ∧
        (star v ⬝ᵥ B *ᵥ v).re ≤ Real.exp (2 * c) * (star v ⬝ᵥ A *ᵥ v).re := by
  by_cases hn : 0 < n
  · obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ :=
      TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
    have hPA' : Pᴴ * A * P = diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℂ) := by simpa using hPA
    let g : Fin n → ℝ := fun i ↦ |(1 / 2 : ℝ) * Real.log (μ i / 1)|
    rw [hermitianSupDist_eq_of_conjTranspose_mul_eq_diagonal hn hA hB hP (fun _ ↦ zero_lt_one)
      hPA' hPB]
    refine ⟨fun h v ↦ ?_, fun h ↦ Finset.sup'_le ⟨⟨0, hn⟩, Finset.mem_univ _⟩ g fun i _ ↦ ?_⟩
    · obtain ⟨w, rfl⟩ : ∃ w, v = P *ᵥ w :=
        ⟨P⁻¹ *ᵥ v, by simp [mulVec_mulVec, mul_nonsing_inv P ((isUnit_iff_isUnit_det P).mp hP)]⟩
      rw [star_dotProduct_mulVec_conj, star_dotProduct_mulVec_conj, hPA', hPB,
        re_quadForm_diagonal, re_quadForm_diagonal, Finset.mul_sum, Finset.mul_sum]
      simp only [one_mul]
      have hb (i : Fin n) : Real.exp (-2 * c) ≤ μ i ∧ μ i ≤ Real.exp (2 * c) := by
        obtain ⟨h1, h2⟩ := abs_le.mp ((Finset.le_sup' g (Finset.mem_univ i)).trans h)
        rw [div_one] at h1 h2; rw [← Real.exp_log (hμ i)]
        exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
      exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb i).1 (sq_nonneg _),
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb i).2 (sq_nonneg _)⟩
    · obtain ⟨hlo, hhi⟩ := h (P *ᵥ Pi.single i 1)
      rw [star_dotProduct_mulVec_conj, star_dotProduct_mulVec_conj, hPA', hPB,
        re_quadForm_diagonal_single, re_quadForm_diagonal_single, mul_one,
        ← Real.exp_log (hμ i)] at hlo hhi
      dsimp only [g]; rw [div_one]
      exact abs_le.mpr ⟨by linarith [Real.exp_le_exp.mp hlo], by linarith [Real.exp_le_exp.mp hhi]⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    refine ⟨fun _ v ↦ ?_, fun _ ↦ by simp [hc]⟩
    have hv : v = 0 := Subsingleton.elim v 0; subst hv; simp

/-- **Two-sided quadratic form bounds from `hermitianSupDist`**. -/
theorem quadForm_bounds_of_hermitianSupDist (hA : A.PosDef) (hB : B.PosDef) (v : Fin n → ℂ) :
    Real.exp (-2 * hermitianSupDist hA hB) * (star v ⬝ᵥ A *ᵥ v).re ≤ (star v ⬝ᵥ B *ᵥ v).re ∧
      (star v ⬝ᵥ B *ᵥ v).re ≤ Real.exp (2 * hermitianSupDist hA hB) * (star v ⬝ᵥ A *ᵥ v).re :=
  (hermitianSupDist_le_iff_quadForm_bounds hA hB (hermitianSupDist_nonneg hA hB)).mp le_rfl v

/-- **Variational norm-ratio formula for `hermitianSupDist`** when $0 < n$. -/
theorem hermitianSupDist_eq_sSup_log_ratio (hn : 0 < n) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianSupDist hA hB = sSup {r : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧
      r = |Real.log (Real.sqrt (star v ⬝ᵥ B *ᵥ v).re / Real.sqrt (star v ⬝ᵥ A *ᵥ v).re)|} := by
  let S : Set ℝ := {r : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧
    r = |Real.log (Real.sqrt (star v ⬝ᵥ B *ᵥ v).re / Real.sqrt (star v ⬝ᵥ A *ᵥ v).re)|}
  let d := hermitianSupDist hA hB; have hub : ∀ r ∈ S, r ≤ d := by
    rintro r ⟨v, hv, rfl⟩; have hAv : 0 < (star v ⬝ᵥ A *ᵥ v).re := hA.re_dotProduct_pos hv
    have hBv : 0 < (star v ⬝ᵥ B *ᵥ v).re := hB.re_dotProduct_pos hv
    obtain ⟨hlo, hhi⟩ := quadForm_bounds_of_hermitianSupDist hA hB v
    rw [← Real.sqrt_div hBv.le, Real.sqrt_eq_rpow, Real.log_rpow (div_pos hBv hAv)]
    have hlo' := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hAv).mpr hlo)
    have hhi' := Real.log_le_log (div_pos hBv hAv) ((div_le_iff₀ hAv).mpr hhi)
    rw [Real.log_exp] at hlo' hhi'; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmem : d ∈ S := by
    obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ :=
      TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
    have hPA' : Pᴴ * A * P = diagonal fun _ : Fin n ↦ ((1 : ℝ) : ℂ) := by simpa using hPA
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i ↦ |(1 / 2 : ℝ) * Real.log (μ i / 1)|)
    have he_ne : (Pi.single i₀ 1 : Fin n → ℂ) ≠ 0 := fun h ↦ by simpa using congrFun h i₀
    refine ⟨P *ᵥ Pi.single i₀ 1,
      fun h ↦ he_ne ((mulVec_injective_iff_isUnit.mpr hP) (by simpa using h)), ?_⟩
    rw [star_dotProduct_mulVec_conj, star_dotProduct_mulVec_conj, hPA', hPB,
      re_quadForm_diagonal_single, re_quadForm_diagonal_single, Real.sqrt_one, div_one,
      Real.sqrt_eq_rpow, Real.log_rpow (hμ i₀)]
    simpa [d, hermitianSupDist_eq_of_conjTranspose_mul_eq_diagonal hn hA hB hP
      (fun _ ↦ zero_lt_one) hPA' hPB, div_one] using hi₀
  exact (IsLUB.csSup_eq ⟨hub, fun _ hb ↦ hb hmem⟩ ⟨d, hmem⟩).symm

/-- **Triangle inequality for `hermitianSupDist`**. -/
theorem hermitianSupDist_triangle (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef) :
    hermitianSupDist hA hC ≤ hermitianSupDist hA hB + hermitianSupDist hB hC := by
  let d₁ := hermitianSupDist hA hB; let d₂ := hermitianSupDist hB hC
  rw [hermitianSupDist_le_iff_quadForm_bounds hA hC
    (add_nonneg (hermitianSupDist_nonneg hA hB) (hermitianSupDist_nonneg hB hC))]; intro v
  obtain ⟨hlo₁, hhi₁⟩ := quadForm_bounds_of_hermitianSupDist hA hB v
  obtain ⟨hlo₂, hhi₂⟩ := quadForm_bounds_of_hermitianSupDist hB hC v; refine ⟨?_, ?_⟩
  · rw [show -2 * (d₁ + d₂) = -2 * d₂ + -2 * d₁ by ring, Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlo₁ (Real.exp_nonneg _)).trans hlo₂
  · rw [show 2 * (d₁ + d₂) = 2 * d₂ + 2 * d₁ by ring, Real.exp_add, mul_assoc]
    exact hhi₂.trans (mul_le_mul_of_nonneg_left hhi₁ (Real.exp_nonneg _))

private theorem rpow_sum_div_le_of_forall_le {f : Fin n → ℝ} {c p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hc : 0 ≤ c) (hf : ∀ i : Fin n, |f i| ≤ c) :
    ((∑ i : Fin n, |f i| ^ p) / (n : ℝ)) ^ p⁻¹ ≤ c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (∑ i : Fin n, |f i| ^ p) / (n : ℝ) ≤ c ^ p := by
    rw [div_le_iff₀ hn_pos]
    refine (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hf i) hp.le).trans ?_
    simp [nsmul_eq_mul, mul_comm]
  exact (Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hn_pos.le)
    hdiv (inv_nonneg.mpr hp.le)).trans_eq
      (by rw [← Real.rpow_mul hc, mul_inv_cancel₀ hp.ne', Real.rpow_one])

/-- **`hermitianDist` is bounded above by `hermitianSupDist`** for every $p \in \mathbb{R}$. -/
theorem hermitianDist_le_hermitianSupDist (p : ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    hermitianDist p hA hB ≤ hermitianSupDist hA hB := by
  by_cases h : n = 0 ∨ p ≤ 0
  · simp only [hermitianDist_def, h, ↓reduceIte]; exact hermitianSupDist_nonneg hA hB
  · push Not at h; rw [hermitianDist_of_pos (Nat.pos_of_ne_zero h.1) h.2]
    exact rpow_sum_div_le_of_forall_le (Nat.pos_of_ne_zero h.1) h.2 (hermitianSupDist_nonneg hA hB)
      (abs_logRelEig_le_hermitianSupDist hA hB)

/-- **Power-mean monotonicity of `hermitianDist`** for $1 \le p \le q$. -/
theorem hermitianDist_mono_exponent {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hA : A.PosDef) (hB : B.PosDef) : hermitianDist p hA hB ≤ hermitianDist q hA hB := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hq_pos : 0 < q := hp_pos.trans_le hpq
  by_cases hn : 0 < n
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hjensen := (convexOn_rpow ((one_le_div hp_pos).mpr hpq)).map_sum_le
      (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹)
      (p := fun i : Fin n ↦ |logRelEig hA hB i| ^ p)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [hn_pos.ne'])
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hpow_eq (i : Fin n) : (|logRelEig hA hB i| ^ p) ^ (q / p) = |logRelEig hA hB i| ^ q := by
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_pos.ne']
    simp only [smul_eq_mul, hpow_eq] at hjensen
    rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div, inv_mul_eq_div] at hjensen
    have hbase_p : 0 ≤ (∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hn_pos.le
    rw [hermitianDist_of_pos hn hp_pos, hermitianDist_of_pos hn hq_pos,
      show ((∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ)) ^ p⁻¹ =
        (((∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ)) ^ (q / p)) ^ q⁻¹ by
        rw [← Real.rpow_mul hbase_p, show (q / p) * q⁻¹ = p⁻¹ by field_simp]]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hbase_p _) hjensen (inv_nonneg.mpr hq_pos.le)
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp

/-- **Asymptotic convergence $d_p(A, B) \to d_\infty(A, B)$ as $p \to +\infty$**. -/
theorem tendsto_hermitianDist_atTop (hA : A.PosDef) (hB : B.PosDef) :
    Tendsto (fun p ↦ hermitianDist p hA hB) atTop (𝓝 (hermitianSupDist hA hB)) := by
  by_cases hn : 0 < n
  · let d := hermitianSupDist hA hB
    have hd_nn := hermitianSupDist_nonneg hA hB; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |logRelEig hA hB i|)
    have hd_eq : |logRelEig hA hB i₀| = d := by simpa [d, hermitianSupDist_of_pos hn] using hi₀.symm
    have hlo_lim : Tendsto (fun p : ℝ ↦ d * ((n : ℝ)⁻¹) ^ p⁻¹) atTop (𝓝 d) := by
      have h1 := (Real.continuousAt_const_rpow (inv_ne_zero hn_pos.ne')).tendsto.comp
        tendsto_inv_atTop_zero
      rw [Real.rpow_zero] at h1; simpa using h1.const_mul d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_
      (Eventually.of_forall fun p ↦ hermitianDist_le_hermitianSupDist p hA hB)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hdiv : d ^ p * (n : ℝ)⁻¹ ≤ (∑ i : Fin n, |logRelEig hA hB i| ^ p) / (n : ℝ) := by
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (hd_eq ▸ Finset.single_le_sum
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀)) hn_pos.le
    rw [hermitianDist_of_pos hn hp, show d * ((n : ℝ)⁻¹) ^ p⁻¹ = (d ^ p * (n : ℝ)⁻¹) ^ p⁻¹ by
      rw [Real.mul_rpow (Real.rpow_nonneg hd_nn p) (inv_nonneg.mpr hn_pos.le),
        ← Real.rpow_mul hd_nn, mul_inv_cancel₀ hp.ne', Real.rpow_one]]
    exact Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hd_nn p) (inv_nonneg.mpr hn_pos.le)) hdiv (inv_nonneg.mpr hp.le)
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    simp only [hermitianDist_zero_dim, hermitianSupDist_zero_dim]; exact tendsto_const_nhds

/-! ### Part 3: Geodesic rays associated to invertible frames and real weights -/

/-- **Hermitian geodesic ray** $H_t(P, w) = (P^{-1})^{\mathrm{H}} \mathrm{diag}(e^{-2 t w_i})
P^{-1}$. -/
def hermitianGeodesicRay (P : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ := (P⁻¹)ᴴ * diagonal (fun i ↦ (Real.exp (-2 * t * w i) : ℂ)) * P⁻¹

theorem hermitianGeodesicRay_def (P : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (t : ℝ) :
    hermitianGeodesicRay P w t =
      (P⁻¹)ᴴ * diagonal (fun i ↦ (Real.exp (-2 * t * w i) : ℂ)) * P⁻¹ := rfl

@[simp, grind =] theorem hermitianGeodesicRay_zero (P : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) :
    hermitianGeodesicRay P w 0 = (P⁻¹)ᴴ * P⁻¹ := by simp [hermitianGeodesicRay_def]

/-- Congruence of `hermitianGeodesicRay P w t` by an invertible frame $P$. -/
@[simp, grind =] theorem conjTranspose_mul_hermitianGeodesicRay_mul {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P) (w : Fin n → ℝ) (t : ℝ) :
    Pᴴ * hermitianGeodesicRay P w t * P = diagonal fun i ↦ (Real.exp (-2 * t * w i) : ℂ) := by
  have hPd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP; have hPH_mul : Pᴴ * (P⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul P hPd, conjTranspose_one]
  calc Pᴴ * hermitianGeodesicRay P w t * P
      = (Pᴴ * (P⁻¹)ᴴ) * diagonal (fun i ↦ (Real.exp (-2 * t * w i) : ℂ)) * (P⁻¹ * P) := by
        simp only [hermitianGeodesicRay_def, Matrix.mul_assoc]
    _ = diagonal fun i ↦ (Real.exp (-2 * t * w i) : ℂ) := by
        rw [hPH_mul, nonsing_inv_mul P hPd, Matrix.one_mul, Matrix.mul_one]

private theorem posDef_diagonal_of_pos {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal fun i ↦ (d i : ℂ)).PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ Complex.pos_iff.mpr ⟨by simpa using hd i, by simp⟩

/-- Every point on `hermitianGeodesicRay P w t` for an invertible frame $P$ is positive definite. -/
theorem posDef_hermitianGeodesicRay {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (w : Fin n → ℝ) (t : ℝ) : (hermitianGeodesicRay P w t).PosDef := by
  have hPinv : IsUnit P⁻¹ := (isUnit_iff_isUnit_det _).mpr
    (det_nonsing_inv P ▸ ((isUnit_iff_isUnit_det P).mp hP).ringInverse)
  exact (posDef_diagonal_of_pos fun i ↦ Real.exp_pos (-2 * t * w i)).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hPinv)

private theorem abs_half_log_exp_div (t a b : ℝ) :
    |(1 / 2 : ℝ) * Real.log (Real.exp (-2 * t * b) / Real.exp (-2 * t * a))| = |t| * |a - b| := by
  rw [← Real.exp_sub, Real.log_exp,
    show (1 / 2 : ℝ) * (-2 * t * b - -2 * t * a) = t * (a - b) by ring, abs_mul]

/-- **Exact $L^p$ distance between two geodesic rays in the same invertible frame**. -/
theorem hermitianDist_geodesicRay_same_frame (hn : 0 < n) {p : ℝ} (hp : 0 < p)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (w₁ w₂ : Fin n → ℝ) (t : ℝ) :
    hermitianDist p (posDef_hermitianGeodesicRay hP w₁ t) (posDef_hermitianGeodesicRay hP w₂ t) =
      |t| * ((∑ i : Fin n, |w₁ i - w₂ i| ^ p) / (n : ℝ)) ^ p⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [hermitianDist_eq_of_conjTranspose_mul_eq_diagonal hn hp
    (posDef_hermitianGeodesicRay hP w₁ t) (posDef_hermitianGeodesicRay hP w₂ t) hP
    (fun i ↦ Real.exp_pos (-2 * t * w₁ i)) (conjTranspose_mul_hermitianGeodesicRay_mul hP w₁ t)
    (conjTranspose_mul_hermitianGeodesicRay_mul hP w₂ t)]
  simp only [abs_half_log_exp_div, Real.mul_rpow (abs_nonneg t) (abs_nonneg _), ← Finset.mul_sum,
    mul_div_assoc]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg t) p)
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hn_pos.le),
    ← Real.rpow_mul (abs_nonneg t), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- **Exact $L^\infty$ distance between two geodesic rays in the same invertible frame**. -/
theorem hermitianSupDist_geodesicRay_same_frame (hn : 0 < n)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (w₁ w₂ : Fin n → ℝ) (t : ℝ) :
    hermitianSupDist (posDef_hermitianGeodesicRay hP w₁ t) (posDef_hermitianGeodesicRay hP w₂ t) =
      |t| * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |w₁ i - w₂ i|) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [hermitianSupDist_eq_of_conjTranspose_mul_eq_diagonal hn
    (posDef_hermitianGeodesicRay hP w₁ t) (posDef_hermitianGeodesicRay hP w₂ t) hP
    (fun i ↦ Real.exp_pos (-2 * t * w₁ i)) (conjTranspose_mul_hermitianGeodesicRay_mul hP w₁ t)
    (conjTranspose_mul_hermitianGeodesicRay_mul hP w₂ t)]; simp only [abs_half_log_exp_div]
  refine le_antisymm (Finset.sup'_le hne _ fun i _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |w₁ j - w₂ j|) (Finset.mem_univ i))
      (abs_nonneg t)) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |w₁ j - w₂ j|)
  exact hi₀ ▸ Finset.le_sup' (fun j ↦ |t| * |w₁ j - w₂ j|) (Finset.mem_univ i₀)

/-! ### Part 4: Weyl eigenvalue monotonicity, rooftop join inequalities, and perturbation bounds -/

/-- **Unconditional $L^\infty$ rooftop join inequality** when $A \le C$ and $B \le C$. -/
theorem hermitianSupDist_le_max_of_sub_posSemidef (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hAC : (C - A).PosSemidef) (hBC : (C - B).PosSemidef) :
    hermitianSupDist hA hB ≤ max (hermitianSupDist hA hC) (hermitianSupDist hB hC) := by
  let m := max (hermitianSupDist hA hC) (hermitianSupDist hB hC)
  have hm_nn : 0 ≤ m := le_max_of_le_left (hermitianSupDist_nonneg hA hC)
  have hmAC := (hermitianSupDist_le_iff_quadForm_bounds hA hC hm_nn).mp (le_max_left _ _)
  have hmBC := (hermitianSupDist_le_iff_quadForm_bounds hB hC hm_nn).mp (le_max_right _ _)
  rw [hermitianSupDist_le_iff_quadForm_bounds hA hB hm_nn]; intro v
  have hleC {X : Matrix (Fin n) (Fin n) ℂ} (hXC : (C - X).PosSemidef) :
      (star v ⬝ᵥ X *ᵥ v).re ≤ (star v ⬝ᵥ C *ᵥ v).re := by
    have h := hXC.re_dotProduct_nonneg v
    simp only [sub_mulVec, dotProduct_sub, RCLike.re_eq_complex_re, Complex.sub_re] at h; linarith
  refine ⟨?_, (hleC hBC).trans (hmAC v).2⟩
  exact (mul_le_mul_of_nonneg_left ((hleC hAC).trans (hmBC v).2) (Real.exp_nonneg _)).trans_eq
    (by rw [← mul_assoc, ← Real.exp_add, show -2 * m + 2 * m = 0 by ring, Real.exp_zero, one_mul])

private theorem mul_eigenvalues_le_of_posSemidef {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) {r : ℝ} (hr : 0 ≤ r)
    (hpsd : (M₂ - (r : ℂ) • M₁).PosSemidef) (i : Fin n) :
    r * hM₁.eigenvalues i ≤ hM₂.eigenvalues i := by
  have hsm : (r : ℂ) • M₁ = r • M₁ := by ext; simp [Complex.real_smul]
  have hrM₁ : (r • M₁).IsHermitian := hM₁.smul (IsSelfAdjoint.all r)
  have hpsd' : (M₂ - r • M₁).PosSemidef := hsm ▸ hpsd
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
  let j : Fin (Fintype.card (Fin n)) :=
    ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩
  have hsum_eq : (hrM₁.add hpsd'.isHermitian).eigenvalues = hM₂.eigenvalues := by
    rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, add_sub_cancel]
  calc r * hM₁.eigenvalues i
      = hrM₁.eigenvalues₀ k := (Matrix.eigenvalues₀_smul_of_nonneg hM₁ hr k).symm
    _ ≤ hrM₁.eigenvalues₀ k + hpsd'.isHermitian.eigenvalues₀ j :=
        le_add_of_nonneg_right (hpsd'.eigenvalues₀_nonneg j)
    _ ≤ (hrM₁.add hpsd'.isHermitian).eigenvalues₀ k :=
        hrM₁.le_eigenvalues₀_add hpsd'.isHermitian (by dsimp [j]; have := k.isLt; omega)
    _ = hM₂.eigenvalues i := congrFun hsum_eq i

/-- **Unconditional $L^p$ rooftop join inequality** ($p > 0$, $A \le C$, $B \le C$). -/
theorem hermitianDist_rpow_le_add_of_sub_posSemidef {p : ℝ} (hp : 0 < p)
    (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosDef)
    (hAC : (C - A).PosSemidef) (hBC : (C - B).PosSemidef) :
    (hermitianDist p hA hB) ^ p ≤ (hermitianDist p hA hC) ^ p + (hermitianDist p hB hC) ^ p := by
  by_cases hn : 0 < n
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨P, μ, hP, hμ, hPA, hPB⟩ :=
      TauCeti.MongeAmpere.exists_unit_conjTranspose_mul_eq_one_diagonal hA hB
    let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (μ i : ℂ)
    let M : Matrix (Fin n) (Fin n) ℂ := Pᴴ * C * P
    have hM : M.PosDef := hC.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hP)
    have hPA_pos : (Pᴴ * A * P).PosDef :=
      hPA ▸ (diagonal_one (n := Fin n) (α := ℂ) ▸ posDef_diagonal_of_pos fun _ ↦ zero_lt_one)
    have hPB_pos : (Pᴴ * B * P).PosDef := hPB ▸ posDef_diagonal_of_pos hμ
    rw [← hermitianDist_conjTranspose_mul_mul p hP hA hC hPA_pos hM,
      ← hermitianDist_conjTranspose_mul_mul p hP hB hC hPB_pos hM]
    have hdAB : (hermitianDist p hA hB) ^ p =
        (∑ i : Fin n, |(1 / 2 : ℝ) * Real.log (μ i)| ^ p) / (n : ℝ) := by
      rw [hermitianDist_rpow hn hp hA hB]; simp only [logRelEig_apply,
        sum_eq_of_multiset_map_eq _ _ (fun x ↦ |(1 / 2 : ℝ) * Real.log x| ^ p)
          (multiset_eigenvalues_relTransferMatrix_of_diag hA hB hP (fun _ ↦ zero_lt_one)
            (by simpa using hPA) hPB), div_one]
    let posLog : ℝ → ℝ := fun x ↦ (max 0 ((1 / 2 : ℝ) * Real.log x)) ^ p
    have hdom {d : Fin n → ℝ} {N : Matrix (Fin n) (Fin n) ℂ} (hd : ∀ i, 0 < d i) (hN : N.PosDef)
        (hpsd : (N - diagonal fun i ↦ (d i : ℂ)).PosSemidef) : ∑ i : Fin n, posLog (d i) ≤
          ∑ i : Fin n, |(1 / 2 : ℝ) * Real.log (hN.isHermitian.eigenvalues i)| ^ p := by
      have hD₀ := posDef_diagonal_of_pos hd; rw [← sum_eq_of_multiset_map_eq _ _ posLog
        (multiset_eigenvalues_eq_of_charpoly_diagonal hD₀.isHermitian d rfl)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle_i : hD₀.isHermitian.eigenvalues i ≤ hN.isHermitian.eigenvalues i := by
        simpa using mul_eigenvalues_le_of_posSemidef hD₀.isHermitian hN.isHermitian zero_le_one
          (by simpa using hpsd) i
      exact Real.rpow_le_rpow (le_max_left _ _) (max_le (abs_nonneg _)
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (hD₀.eigenvalues_pos i) hle_i)
          (by norm_num)).trans (le_abs_self _))) hp.le
    have hsplit (i : Fin n) :
        |(1 / 2 : ℝ) * Real.log (μ i)| ^ p = posLog (μ i) + posLog ((μ i)⁻¹) := by
      dsimp only [posLog]; rw [Real.log_inv, mul_neg]
      rcases le_total 0 ((1 / 2 : ℝ) * Real.log (μ i)) with h | h
      · rw [abs_of_nonneg h, max_eq_right h, max_eq_left (neg_nonpos.mpr h),
          Real.zero_rpow hp.ne', add_zero]
      · rw [abs_of_nonpos h, max_eq_left h, max_eq_right (neg_nonneg.mpr h),
          Real.zero_rpow hp.ne', zero_add]
    have hsum₁ : ∑ i : Fin n, posLog (μ i) ≤ ∑ i : Fin n, |logRelEig hPA_pos hM i| ^ p := by
      have heig_M : (posDef_relTransferMatrix hPA_pos hM).isHermitian.eigenvalues =
          hM.isHermitian.eigenvalues := by
        rw [IsHermitian.eigenvalues_eq_eigenvalues_iff, charpoly_relTransferMatrix]; simp [hPA]
      simp_rw [logRelEig_apply, heig_M]; exact hdom hμ hM (by
        rw [show M - D = Pᴴ * (C - B) * P by simp [M, D, ← hPB, Matrix.mul_sub, Matrix.sub_mul]]
        exact hBC.conjTranspose_mul_mul_same P)
    have hsum₂ : ∑ i : Fin n, posLog ((μ i)⁻¹) ≤ ∑ i : Fin n, |logRelEig hPB_pos hM i| ^ p := by
      have hM1 : (M - 1).PosSemidef := by
        rw [show M - 1 = Pᴴ * (C - A) * P by simp [M, ← hPA, Matrix.mul_sub, Matrix.sub_mul]]
        exact hAC.conjTranspose_mul_mul_same P
      exact hdom (fun i ↦ inv_pos.mpr (hμ i)) (posDef_relTransferMatrix hPB_pos hM) (by
        rw [show (diagonal fun i ↦ (((μ i)⁻¹ : ℝ) : ℂ)) = relTransferMatrix hPB_pos 1 by
          rw [relTransferMatrix_def, Matrix.mul_one, TauCeti.MongeAmpere.posDefInvSqrt_sq, hPB,
            inv_diagonal_of_pos hμ], ← relTransferMatrix_sub]
        exact posSemidef_relTransferMatrix hPB_pos hM1)
    rw [hdAB, hermitianDist_rpow hn hp hPA_pos hM, hermitianDist_rpow hn hp hPB_pos hM, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    simp_rw [hsplit, Finset.sum_add_distrib]; exact add_le_add hsum₁ hsum₂
  · obtain rfl := Nat.eq_zero_of_not_pos hn; simp [Real.zero_rpow hp.ne']

/-- **Weyl–Loewner perturbation bound for `hermitianDist`** ($0 < n$, $1 \le p$, $0 \le c$). -/
theorem abs_hermitianDist_sub_le_of_loewner_bounds (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB : B.PosDef)
    (hlo : (A₂ - (Real.exp (-2 * c) : ℂ) • A₁).PosSemidef)
    (hhi : ((Real.exp (2 * c) : ℂ) • A₁ - A₂).PosSemidef) :
    |hermitianDist p hA₁ hB - hermitianDist p hA₂ hB| ≤ c := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let T₁ := posDef_relTransferMatrix hB hA₁; let T₂ := posDef_relTransferMatrix hB hA₂
  have hT_lo :
      (relTransferMatrix hB A₂ - (Real.exp (-2 * c) : ℂ) • relTransferMatrix hB A₁).PosSemidef := by
    rw [← relTransferMatrix_smul, ← relTransferMatrix_sub]
    exact posSemidef_relTransferMatrix hB hlo
  have hT_hi :
      (relTransferMatrix hB A₁ - (Real.exp (-2 * c) : ℂ) • relTransferMatrix hB A₂).PosSemidef := by
    have hsc : A₁ - (Real.exp (-2 * c) : ℂ) • A₂ =
        (Real.exp (-2 * c) : ℂ) • ((Real.exp (2 * c) : ℂ) • A₁ - A₂) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]; norm_num
    rw [← relTransferMatrix_smul, ← relTransferMatrix_sub, hsc, relTransferMatrix_smul]
    exact (posSemidef_relTransferMatrix hB hhi).smul
      (Complex.nonneg_iff.mpr ⟨Real.exp_nonneg _, rfl⟩)
  let u₁ := logRelEig hB hA₁; let u₂ := logRelEig hB hA₂
  have heig_diff (i : Fin n) : |u₁ i - u₂ i| ≤ c := by
    have hlog₁ := Real.log_le_log (mul_pos (Real.exp_pos _) (T₁.eigenvalues_pos i))
      (mul_eigenvalues_le_of_posSemidef T₁.isHermitian T₂.isHermitian (Real.exp_nonneg _) hT_lo i)
    have hlog₂ := Real.log_le_log (mul_pos (Real.exp_pos _) (T₂.eigenvalues_pos i))
      (mul_eigenvalues_le_of_posSemidef T₂.isHermitian T₁.isHermitian (Real.exp_nonneg _) hT_hi i)
    rw [Real.log_mul (Real.exp_pos _).ne' (T₁.eigenvalues_pos i).ne', Real.log_exp] at hlog₁
    rw [Real.log_mul (Real.exp_pos _).ne' (T₂.eigenvalues_pos i).ne', Real.log_exp] at hlog₂
    dsimp only [u₁, u₂]; rw [logRelEig_apply, logRelEig_apply, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdiv (f : Fin n → ℝ) : ((∑ i : Fin n, |f i| ^ p) / (n : ℝ)) ^ p⁻¹ =
      (∑ i : Fin n, |f i| ^ p) ^ p⁻¹ / (n : ℝ) ^ p⁻¹ :=
    Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hn_pos.le _
  have hlp (f g : Fin n → ℝ) (hfg : ∀ i : Fin n, |f i - g i| ≤ c) :
      ((∑ i : Fin n, |f i| ^ p) / (n : ℝ)) ^ p⁻¹ -
        ((∑ i : Fin n, |g i| ^ p) / (n : ℝ)) ^ p⁻¹ ≤ c := by
    have hm := Real.Lp_add_le (Finset.univ : Finset (Fin n)) g (fun i ↦ f i - g i) hp
    simp only [add_sub_cancel, one_div] at hm; rw [hdiv, hdiv, ← sub_div]
    exact (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)).trans
      (hdiv _ ▸ rpow_sum_div_le_of_forall_le hn hp_pos hc hfg)
  rw [hermitianDist_comm p hA₁ hB, hermitianDist_comm p hA₂ hB,
    hermitianDist_of_pos hn hp_pos hB hA₁, hermitianDist_of_pos hn hp_pos hB hA₂, abs_sub_le_iff]
  exact ⟨hlp u₁ u₂ heig_diff, hlp u₂ u₁ fun i ↦ abs_sub_comm (u₁ i) (u₂ i) ▸ heig_diff i⟩

private theorem isHermitian_real_smul {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

private theorem posSemidef_of_isHermitian_re_nonneg {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hre : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M *ᵥ v).re) : M.PosSemidef :=
  posSemidef_iff_dotProduct_mulVec.mpr
    ⟨hM, fun v ↦ Complex.nonneg_iff.mpr ⟨hre v, (hM.im_star_dotProduct_mulVec_self v).symm⟩⟩

/-- **`hermitianSupDist` Lipschitz bound for `hermitianDist`** ($0 < n$, $1 \le p$). -/
theorem abs_hermitianDist_sub_le_hermitianSupDist (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {A₁ A₂ B : Matrix (Fin n) (Fin n) ℂ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB : B.PosDef) :
    |hermitianDist p hA₁ hB - hermitianDist p hA₂ hB| ≤ hermitianSupDist hA₁ hA₂ := by
  let d := hermitianSupDist hA₁ hA₂
  refine abs_hermitianDist_sub_le_of_loewner_bounds hn hp (hermitianSupDist_nonneg hA₁ hA₂)
    hA₁ hA₂ hB
    (posSemidef_of_isHermitian_re_nonneg
      (hA₂.isHermitian.sub (isHermitian_real_smul hA₁.isHermitian (Real.exp (-2 * d)))) fun v ↦ ?_)
    (posSemidef_of_isHermitian_re_nonneg
      ((isHermitian_real_smul hA₁.isHermitian (Real.exp (2 * d))).sub hA₂.isHermitian) fun v ↦ ?_)
    <;> simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · linarith [(quadForm_bounds_of_hermitianSupDist hA₁ hA₂ v).1]
  · linarith [(quadForm_bounds_of_hermitianSupDist hA₁ hA₂ v).2]

/-- **General chordal ray convergence for `hermitianDist`** under bounded `hermitianSupDist`. -/
theorem tendsto_hermitianDist_div_atTop_of_supDist_bounded (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (w₁ w₂ : Fin n → ℝ)
    {H₁ H₂ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH₁ : ∀ t, (H₁ t).PosDef) (hH₂ : ∀ t, (H₂ t).PosDef)
    {C₁ C₂ : ℝ}
    (hbd₁ : ∀ᶠ t in atTop, hermitianSupDist (posDef_hermitianGeodesicRay hP w₁ t) (hH₁ t) ≤ C₁)
    (hbd₂ : ∀ᶠ t in atTop, hermitianSupDist (posDef_hermitianGeodesicRay hP w₂ t) (hH₂ t) ≤ C₂) :
    Tendsto (fun t ↦ hermitianDist p (hH₁ t) (hH₂ t) / t) atTop
      (𝓝 (((∑ i : Fin n, |w₁ i - w₂ i| ^ p) / (n : ℝ)) ^ p⁻¹)) := by
  let L := ((∑ i : Fin n, |w₁ i - w₂ i| ^ p) / (n : ℝ)) ^ p⁻¹
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (C₁ + C₂))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbd₁, hbd₂] with t ht hb₁ hb₂
  have hd1 := (abs_hermitianDist_sub_le_hermitianSupDist hn hp (hH₁ t)
    (posDef_hermitianGeodesicRay hP w₁ t) (hH₂ t)).trans (hermitianSupDist_comm _ _ ▸ hb₁)
  have hd2 := (abs_hermitianDist_sub_le_hermitianSupDist hn hp (hH₂ t)
    (posDef_hermitianGeodesicRay hP w₂ t) (posDef_hermitianGeodesicRay hP w₁ t)).trans
    (hermitianSupDist_comm _ _ ▸ hb₂)
  rw [hermitianDist_comm p (hH₂ t) (posDef_hermitianGeodesicRay hP w₁ t),
    hermitianDist_comm p (posDef_hermitianGeodesicRay hP w₂ t)
      (posDef_hermitianGeodesicRay hP w₁ t),
    hermitianDist_geodesicRay_same_frame hn (zero_lt_one.trans_le hp) hP w₁ w₂ t,
    abs_of_pos ht] at hd2
  have habs : |hermitianDist p (hH₁ t) (hH₂ t) - t * L| ≤ C₁ + C₂ :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hd1).1, (abs_le.mp hd2).1],
      by linarith [(abs_le.mp hd1).2, (abs_le.mp hd2).2]⟩
  rw [Real.norm_eq_abs, show hermitianDist p (hH₁ t) (hH₂ t) / t - L =
    (hermitianDist p (hH₁ t) (hH₂ t) - t * L) / t by field_simp, abs_div, abs_of_pos ht,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right habs ht.le

/-! ### Part 5: Berezin–Toeplitz / Peierls–Bogoliubov Jensen trace inequality -/

section ToeplitzJensen
variable {ι : Type*}
/-- A finite real-weighted sum $\sum_{x \in s} f(x) P_x$ of positive semidefinite matrices is
Hermitian. -/
theorem isHermitian_sum_real_smul (s : Finset ι) (P : ι → Matrix (Fin n) (Fin n) ℂ)
    (hP : ∀ x ∈ s, (P x).PosSemidef) (f : ι → ℝ) : (∑ x ∈ s, (f x : ℂ) • P x).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun x hx ↦ isHermitian_real_smul (hP x hx).isHermitian (f x)

private theorem conj_eigenvectorUnitary_diag {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsHermitian)
    (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (star (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * M *
      (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i i =
        star ⇑(hT.eigenvectorBasis i) ⬝ᵥ M *ᵥ ⇑(hT.eigenvectorBasis i) := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  change (star U * M * U) i i = _
  simp only [Matrix.mul_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hUs : (star U) i j = star (⇑(hT.eigenvectorBasis i) j) := by
    rw [star_eq_conjTranspose, conjTranspose_apply]
    exact congrArg star (IsHermitian.eigenvectorUnitary_apply hT j i)
  have hUk : U k i = ⇑(hT.eigenvectorBasis i) k := IsHermitian.eigenvectorUnitary_apply hT k i
  rw [hUs, hUk, Pi.star_apply, mul_assoc]

/-- **Berezin–Toeplitz / Peierls–Bogoliubov convex Jensen trace inequality**. -/
theorem sum_convex_eigenvalues_le_trace_sum {s : Finset ι} {P : ι → Matrix (Fin n) (Fin n) ℂ}
    {f : ι → ℝ} {I : Set ℝ} {Φ : ℝ → ℝ} (hP : ∀ x ∈ s, (P x).PosSemidef)
    (hsumP : ∑ x ∈ s, P x = 1) (hT : (∑ x ∈ s, (f x : ℂ) • P x).IsHermitian)
    (hΦ : ConvexOn ℝ I Φ) (hf : ∀ x ∈ s, f x ∈ I) :
    ∑ i : Fin n, Φ (hT.eigenvalues i) ≤ ∑ x ∈ s, ((P x).trace).re * Φ (f x) := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hT.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  let u : Fin n → (Fin n → ℂ) := fun i ↦ ⇑(hT.eigenvectorBasis i)
  let w : Fin n → ι → ℝ := fun i x ↦ (star (u i) ⬝ᵥ P x *ᵥ u i).re
  have hw_sum (i : Fin n) : ∑ x ∈ s, w i x = 1 := by
    simp only [w, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hsumP, u,
      ← conj_eigenvectorUnitary_diag hT 1 i, Matrix.mul_one]
    change ((star U * U) i i).re = 1; rw [hSU, one_apply_eq, Complex.one_re]
  have hjensen_i (i : Fin n) : Φ (hT.eigenvalues i) ≤ ∑ x ∈ s, w i x * Φ (f x) := by
    have heig_eq : hT.eigenvalues i = ∑ x ∈ s, w i x • f x := by
      rw [hT.eigenvalues_eq i]
      simp only [u, w, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        RCLike.re_eq_complex_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [heig_eq]
    exact hΦ.map_sum_le (fun x hx ↦ (hP x hx).re_dotProduct_nonneg (u i)) (hw_sum i) hf
  have hcol_sum (x : ι) : ∑ i : Fin n, w i x = ((P x).trace).re := by
    have htr : ∑ i : Fin n, star (u i) ⬝ᵥ P x *ᵥ u i = (P x).trace := by
      simp only [u, ← conj_eigenvectorUnitary_diag hT (P x)]
      change (star U * P x * U).trace = (P x).trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    simp only [w, ← Complex.re_sum, htr]
  refine (Finset.sum_le_sum fun i _ ↦ hjensen_i i).trans_eq ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hcol_sum x]

/-- **$L^p$ Berezin–Toeplitz trace inequality** ($1 \le p$, $f \ge 0$ on $s$). -/
theorem sum_rpow_eigenvalues_le_trace_sum {s : Finset ι} {P : ι → Matrix (Fin n) (Fin n) ℂ}
    {f : ι → ℝ} {p : ℝ} (hp : 1 ≤ p) (hP : ∀ x ∈ s, (P x).PosSemidef) (hsumP : ∑ x ∈ s, P x = 1)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hT : (∑ x ∈ s, (f x : ℂ) • P x).IsHermitian) :
    ∑ i : Fin n, (hT.eigenvalues i) ^ p ≤ ∑ x ∈ s, ((P x).trace).re * (f x) ^ p :=
  sum_convex_eigenvalues_le_trace_sum hP hsumP hT (convexOn_rpow hp) hf

/-- **Exponential Peierls–Bogoliubov trace inequality** ($\Phi(t) = e^t$). -/
theorem sum_exp_eigenvalues_le_trace_sum {s : Finset ι} {P : ι → Matrix (Fin n) (Fin n) ℂ}
    (f : ι → ℝ) (hP : ∀ x ∈ s, (P x).PosSemidef) (hsumP : ∑ x ∈ s, P x = 1)
    (hT : (∑ x ∈ s, (f x : ℂ) • P x).IsHermitian) :
    ∑ i : Fin n, Real.exp (hT.eigenvalues i) ≤ ∑ x ∈ s, ((P x).trace).re * Real.exp (f x) :=
  sum_convex_eigenvalues_le_trace_sum hP hsumP hT convexOn_exp (fun _ _ ↦ Set.mem_univ _)
end ToeplitzJensen

/-! ### Part 6: Concrete `[Nontrivial]` witnesses on `Matrix (Fin 2) (Fin 2) ℂ` -/

private def witnessFrame : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0

private def witnessGram : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0

private theorem isUnit_witnessFrame : IsUnit witnessFrame :=
  (isUnit_iff_isUnit_det _).mpr (by simp [witnessFrame, det_fin_two])

private theorem posDef_witnessGram_conj {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) :
    (witnessGramᴴ * diagonal (fun i ↦ (d i : ℂ)) * witnessGram).PosDef :=
  (posDef_diagonal_of_pos hd).conjTranspose_mul_mul_same <| mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (by simp [witnessGram, det_fin_two]))

/-- First positive definite $2 \times 2$ witness matrix `[[1, 1], [1, 2]]`. -/
def hermitianWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 1

theorem hermitianWitnessA_def :
    hermitianWitnessA = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 1 := rfl

@[simp, grind =] theorem hermitianWitnessA_apply (i j : Fin 2) :
    hermitianWitnessA i j = if i = 1 ∧ j = 1 then 2 else 1 := rfl

/-- Second positive definite $2 \times 2$ witness matrix with `logRelEig` spectrum $\{1, -2\}$. -/
def hermitianWitnessB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then ((Real.exp 2 + Real.exp (-4) : ℝ) : ℂ) else (Real.exp 2 : ℂ)

theorem hermitianWitnessB_def : hermitianWitnessB = Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then ((Real.exp 2 + Real.exp (-4) : ℝ) : ℂ) else (Real.exp 2 : ℂ) := rfl

@[simp, grind =] theorem hermitianWitnessB_apply (i j : Fin 2) : hermitianWitnessB i j =
    if i = 1 ∧ j = 1 then ((Real.exp 2 + Real.exp (-4) : ℝ) : ℂ) else (Real.exp 2 : ℂ) := rfl

private theorem witness_frame_diag :
    witnessFrameᴴ * hermitianWitnessA * witnessFrame = diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) ∧
      witnessFrameᴴ * hermitianWitnessB * witnessFrame =
        diagonal fun i : Fin 2 ↦ ((if i = 0 then Real.exp 2 else Real.exp (-4) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [witnessFrame, Matrix.mul_apply, Fin.sum_univ_two]

/-- `hermitianWitnessA` is positive definite. -/
theorem posDef_hermitianWitnessA : hermitianWitnessA.PosDef := by
  have heq : hermitianWitnessA =
      witnessGramᴴ * diagonal (fun _ : Fin 2 ↦ ((1 : ℝ) : ℂ)) * witnessGram := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [witnessGram, Matrix.mul_apply, Fin.sum_univ_two]
  exact heq ▸ posDef_witnessGram_conj fun _ ↦ zero_lt_one

/-- `hermitianWitnessB` is positive definite. -/
theorem posDef_hermitianWitnessB : hermitianWitnessB.PosDef := by
  have heq : hermitianWitnessB = witnessGramᴴ *
      diagonal (fun i : Fin 2 ↦ ((if i = 0 then Real.exp 2 else Real.exp (-4) : ℝ) : ℂ)) *
      witnessGram := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessGram, Matrix.mul_apply, Fin.sum_univ_two]
  exact heq ▸ posDef_witnessGram_conj fun i ↦ by fin_cases i <;> exact Real.exp_pos _

/-- `hermitianWitnessA` and `hermitianWitnessB` do not commute. -/
theorem hermitianWitnessA_mul_ne_comm :
    hermitianWitnessA * hermitianWitnessB ≠ hermitianWitnessB * hermitianWitnessA := by
  intro hcomm; have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).re) hcomm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, hermitianWitnessA_apply,
    hermitianWitnessB_apply, ↓reduceIte, zero_ne_one, and_self, false_and, one_mul, mul_one,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, mul_zero, sub_zero] at h01
  linarith [Real.exp_lt_exp.mpr (by norm_num : (-4 : ℝ) < 2)]

/-- Exact $L^\infty$ distance between the non-commuting $2 \times 2$ witnesses. -/
theorem hermitianSupDist_hermitianWitness :
    hermitianSupDist posDef_hermitianWitnessA posDef_hermitianWitnessB = 2 := by
  obtain ⟨hPA, hPB⟩ := witness_frame_diag
  rw [hermitianSupDist_eq_of_conjTranspose_mul_eq_diagonal (by norm_num)
    posDef_hermitianWitnessA posDef_hermitianWitnessB isUnit_witnessFrame (fun _ ↦ zero_lt_one)
    hPA hPB]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num [Real.log_exp])
    (le_trans (by norm_num [Real.log_exp]) (Finset.le_sup' (fun i : Fin 2 ↦
      |(1 / 2 : ℝ) * Real.log ((if i = 0 then Real.exp 2 else Real.exp (-4)) / 1)|)
      (Finset.mem_univ 1)))

/-- Exact $L^1$ distance between the non-commuting $2 \times 2$ witnesses. -/
theorem hermitianDist_one_hermitianWitness :
    hermitianDist 1 posDef_hermitianWitnessA posDef_hermitianWitnessB = 3 / 2 := by
  obtain ⟨hPA, hPB⟩ := witness_frame_diag
  rw [hermitianDist_eq_of_conjTranspose_mul_eq_diagonal (by norm_num) zero_lt_one
    posDef_hermitianWitnessA posDef_hermitianWitnessB isUnit_witnessFrame (fun _ ↦ zero_lt_one)
    hPA hPB, Fin.sum_univ_two]; norm_num [Real.log_exp]

/-- Non-diagonal $2 \times 2$ positive semidefinite resolution of the identity on `Fin 2`. -/
def toeplitzWitnessProj (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ)
  else Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else (-1 / 4 : ℂ)

theorem toeplitzWitnessProj_def (k : Fin 2) : toeplitzWitnessProj k =
    if k = 0 then Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ)
    else Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℂ) else (-1 / 4 : ℂ) := rfl

@[simp, grind =] theorem toeplitzWitnessProj_apply (k i j : Fin 2) : toeplitzWitnessProj k i j =
    if k = 0 then (if i = j then (1 / 2 : ℂ) else (1 / 4 : ℂ))
    else (if i = j then (1 / 2 : ℂ) else (-1 / 4 : ℂ)) := by fin_cases k <;> rfl

/-- **Concrete $2 \times 2$ Berezin–Toeplitz witness** with strict Jensen inequality $10 < 16$. -/
theorem exists_strict_toeplitz_jensen_two :
    (∀ x : Fin 2, (toeplitzWitnessProj x).PosSemidef) ∧ (∑ x : Fin 2, toeplitzWitnessProj x = 1) ∧
      ∃ (f : Fin 2 → ℝ) (hT : (∑ x : Fin 2, (f x : ℂ) • toeplitzWitnessProj x).IsHermitian),
        (∀ x : Fin 2, 0 ≤ f x) ∧ ∑ i : Fin 2, (hT.eigenvalues i) ^ (2 : ℝ) = 10 ∧
          ∑ x : Fin 2, ((toeplitzWitnessProj x).trace).re * (f x) ^ (2 : ℝ) = 16 := by
  have hpsd (x : Fin 2) : (toeplitzWitnessProj x).PosSemidef := by
    have hh : (toeplitzWitnessProj x).IsHermitian := by
      ext i j; fin_cases x <;> fin_cases i <;> fin_cases j <;> norm_num
    refine posSemidef_of_isHermitian_re_nonneg hh fun v ↦ ?_; fin_cases x <;>
      simp only [Fin.isValue, dotProduct, mulVec, Fin.sum_univ_two, toeplitzWitnessProj_apply,
        Pi.star_apply, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im] <;> norm_num <;>
      nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im, sq_nonneg (v 1).re, sq_nonneg (v 1).im,
        sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im),
        sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im)]
  have hsum : ∑ x : Fin 2, toeplitzWitnessProj x = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]
  let f : Fin 2 → ℝ := fun x ↦ if x = 0 then 0 else 4
  let T : Matrix (Fin 2) (Fin 2) ℂ := ∑ x : Fin 2, (f x : ℂ) • toeplitzWitnessProj x
  have hT : T.IsHermitian :=
    isHermitian_sum_real_smul Finset.univ toeplitzWitnessProj (fun x _ ↦ hpsd x) f
  have hTeq : T = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, f, Fin.sum_univ_two]
  have hchar : T.charpoly =
      (diagonal fun i : Fin 2 ↦ ((if i = 0 then 3 else 1 : ℝ) : ℂ)).charpoly := by
    simp [hTeq, Matrix.charpoly, Matrix.charmatrix, det_fin_two, map_ofNat]; ring
  have hlhs : ∑ i : Fin 2, (hT.eigenvalues i) ^ (2 : ℝ) = 10 := by
    rw [sum_eq_of_multiset_map_eq _ _ (fun x ↦ x ^ (2 : ℝ))
      (multiset_eigenvalues_eq_of_charpoly_diagonal hT _ hchar), Fin.sum_univ_two]; norm_num
  have hrhs : ∑ x : Fin 2, ((toeplitzWitnessProj x).trace).re * (f x) ^ (2 : ℝ) = 16 := by
    simp only [f, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.trace,
      Matrix.diag, toeplitzWitnessProj_apply]; norm_num
  exact ⟨hpsd, hsum, f, hT, fun x ↦ by fin_cases x <;> simp [f], hlhs, hrhs⟩
end ComplexGeometricAnalysis
