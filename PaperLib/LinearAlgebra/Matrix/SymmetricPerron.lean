module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
public import TauCeti.Probability.Kernel.Matrix.Invariance

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Symmetric Perron–Frobenius Theory and Doob Markovization

Spectral and variational theory for real symmetric (Hermitian) nonnegative matrices built on
`Matrix.perronRoot`, together with the canonical L2-normalized nonnegative Perron eigenvector
`Matrix.perronVec`, the Doob `h`-transform Markovization `Matrix.doobStochastic`, its reversible
stationary distribution `Matrix.doobStationaryVec`, and concrete `Fin 2` witnesses.

## Main declarations

* Eigenvalue & Rayleigh bounds: `IsHermitian.abs_eigenvalues_le_perronRoot`,
  `IsHermitian.eigenvalues_le_perronRoot`, `IsHermitian.exists_eigenvalues_eq_perronRoot`,
  `IsHermitian.perronRoot_eq_sup'_eigenvalues`, `IsHermitian.eigenvalues₀_zero_eq_perronRoot`,
  `IsHermitian.abs_dotProduct_mulVec_le_perronRoot_mul_dotProduct`,
  `IsHermitian.dotProduct_mulVec_le_perronRoot_mul_dotProduct`,
  `IsHermitian.mulVec_eq_perronRoot_smul_iff_dotProduct_mulVec_eq`.
* Canonical unit Perron vector: `exists_unit_perronVec`, `perronVec`, `perronVec_nonneg`,
  `perronVec_pos`, `perronVec_ne_zero`, `perronVec_dotProduct_self`, `mulVec_perronVec`,
  `vecMul_perronVec`, `eq_smul_perronVec_of_mulVec_eq`, `eigenvalue_eq_perronRoot_of_nonneg`,
  `eq_perronVec_of_mulVec_eq_of_nonneg_norm`, `abs_eigenvalue_lt_perronRoot_of_ne`, and
  `IsHermitian` Rayleigh-equality and strict spectral-gap corollaries.
* Doob `h`-transform: `doobStochastic`, `doobStationaryVec`, `doobRowStochastic`,
  `isProbDist_doobStationaryVec`, `isStochasticMatrix_doobStochastic`,
  `doobStationaryVec_mul_doobStochastic_comm`, `isSymm_diagonal_mul_doobStochastic`,
  `isStationaryMeasure_doobStochastic_doobStationaryVec`, `isReversible_toKernel_doobRowStochastic`,
  `invariant_toKernel_doobRowStochastic`, `doobStochastic_eq_conj`, `pow_doobStochastic`,
  `isIrreducible_doobStochastic_iff`, `isPrimitive_doobStochastic_iff`, `perronRoot_doobStochastic`,
  `doobStochastic_mulVec_eq_iff`, and `diagonal_sqrt` symmetrization / reconstruction identities.
* Witnesses: `symmPrimWitness`, `symmPrimWitnessVec`, `asymPrimWitness`, `swapWitness`, and
  non-vacuity / sharpness lemmas.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Matrix

/-! ### 1. Eigenvalue and Rayleigh-quotient characterizations -/

section Rayleigh
variable {n : Type*} [Fintype n] {A : Matrix n n ℝ}

private lemma eigenvectorBasis_ne_zero [DecidableEq n] (hA : A.IsHermitian) (i : n) :
    (⇑(hA.eigenvectorBasis i) : n → ℝ) ≠ 0 := fun h ↦ by
  have h1 := hA.eigenvectorBasis.orthonormal.1 i
  have h0 : hA.eigenvectorBasis i = 0 := by ext k; exact congrFun h k
  simp [h0] at h1

private lemma dotProduct_self_pos_of_apply_ne_zero {α : n → ℝ} {i : n} (hi : α i ≠ 0) :
    0 < α ⬝ᵥ α :=
  lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (α j)) (Finset.mem_univ i))

private lemma map_ofReal_mulVec_eq_smul {v : n → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = μ • v) :
    let z : n → ℂ := fun i ↦ (v i : ℂ)
    z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = (μ : ℂ) • z := by
  refine ⟨fun h ↦ hv0 <| funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i),
    funext fun i ↦ ?_⟩
  have hi := congrFun heig i
  simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  exact_mod_cast hi

private lemma abs_le_perronRoot_of_mulVec_eq_smul {v : n → ℝ} {μ : ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : |μ| ≤ perronRoot A := by
  classical
  obtain ⟨hz, hAz⟩ := map_ofReal_mulVec_eq_smul hv0 heig
  have hmem : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz, hAz⟩
  have hle : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞))
      (μ : ℂ) hmem
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ENNReal.coe_nnreal_eq,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle

/-- Every eigenvalue of a real Hermitian matrix has absolute value at most `perronRoot A`. -/
theorem IsHermitian.abs_eigenvalues_le_perronRoot [DecidableEq n] (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ perronRoot A :=
  abs_le_perronRoot_of_mulVec_eq_smul (eigenvectorBasis_ne_zero hA i) (hA.mulVec_eigenvectorBasis i)

/-- Every eigenvalue of a real Hermitian matrix is at most `perronRoot A`. -/
theorem IsHermitian.eigenvalues_le_perronRoot [DecidableEq n] (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ perronRoot A := (le_abs_self _).trans (hA.abs_eigenvalues_le_perronRoot i)

/-- Every entrywise nonnegative real Hermitian matrix on a nonempty finite type attains
`perronRoot A` as one of its eigenvalues. -/
theorem IsHermitian.exists_eigenvalues_eq_perronRoot [DecidableEq n] [Nonempty n]
    (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) :
    ∃ i : n, hA.eigenvalues i = perronRoot A := by
  obtain ⟨r, hr, hspec, v, _, hv0, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hnn
  have hr_eq : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  have hmem : r ∈ spectrum ℝ A := mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hAv⟩
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem; exact ⟨i, hi.trans hr_eq.symm⟩

/-- For an entrywise nonnegative real Hermitian matrix on a nonempty finite index type,
`perronRoot A` equals the maximum of `hA.eigenvalues`. -/
theorem IsHermitian.perronRoot_eq_sup'_eigenvalues [DecidableEq n] [Nonempty n]
    (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) :
    perronRoot A = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ hA.eigenvalues_le_perronRoot i)
  obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_perronRoot hnn
  exact hi ▸ Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

/-- For an entrywise nonnegative real Hermitian matrix on a nonempty finite index type, the largest
ordered eigenvalue `hA.eigenvalues₀ 0` equals `perronRoot A`. -/
theorem IsHermitian.eigenvalues₀_zero_eq_perronRoot [DecidableEq n] [Nonempty n]
    (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) :
    hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = perronRoot A := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine le_antisymm ?_ ?_
  · have h0 : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        hA.eigenvalues (e ⟨0, Fintype.card_pos⟩) := by simp [IsHermitian.eigenvalues, e]
    exact h0 ▸ hA.eigenvalues_le_perronRoot _
  · obtain ⟨i, hi⟩ := hA.exists_eigenvalues_eq_perronRoot hnn
    rw [← hi, IsHermitian.eigenvalues]; exact hA.eigenvalues₀_antitone (Fin.zero_le _)

private lemma dotProduct_eq_sum_repr_sq [DecidableEq n] (hA : A.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ x = ∑ i : n, (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  set u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : ⟪u, u⟫ = x ⬝ᵥ x := by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  have hparseval := hA.eigenvectorBasis.sum_sq_norm_inner_right u
  simp_rw [← hA.eigenvectorBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
  rw [← hinner, real_inner_self_eq_norm_sq, ← hparseval]

private lemma sum_repr_eigenvectorBasis [DecidableEq n] (hA : A.IsHermitian) (x : n → ℝ) :
    x = ∑ i : n, hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i •
      (⇑(hA.eigenvectorBasis i) : n → ℝ) := by
  ext k; simpa using congrArg (fun v : EuclideanSpace ℝ n ↦ v k)
    (hA.eigenvectorBasis.sum_repr (WithLp.toLp 2 x)).symm

private lemma mulVec_eq_sum_repr_eigenvalues [DecidableEq n] (hA : A.IsHermitian) (x : n → ℝ) :
    A *ᵥ x = ∑ i : n, (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i * hA.eigenvalues i) •
      (⇑(hA.eigenvectorBasis i) : n → ℝ) := by
  conv_lhs => rw [sum_repr_eigenvectorBasis hA x]
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]

private lemma dotProduct_mulVec_eq_sum_eigenvalues [DecidableEq n] (hA : A.IsHermitian)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) =
      ∑ i : n, hA.eigenvalues i * (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  set b := hA.eigenvectorBasis; set u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hAx : WithLp.toLp 2 (A *ᵥ x) = ∑ i : n, (b.repr u i * hA.eigenvalues i) • b i := by
    ext k; simp [mulVec_eq_sum_repr_eigenvalues hA x, b, u]
  have hinner : ⟪u, WithLp.toLp 2 (A *ᵥ x)⟫ = x ⬝ᵥ (A *ᵥ x) := by
    simp [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← hinner]; conv_lhs => rw [← b.sum_repr u, hAx]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [b.orthonormal.1 i]; ring
  · intro j _ hji; simp [b.orthonormal.2 hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- For any real Hermitian matrix `A` and vector `x`,
`|x ⬝ᵥ (A *ᵥ x)| ≤ perronRoot A * (x ⬝ᵥ x)`. -/
theorem IsHermitian.abs_dotProduct_mulVec_le_perronRoot_mul_dotProduct (hA : A.IsHermitian)
    (x : n → ℝ) : |x ⬝ᵥ (A *ᵥ x)| ≤ perronRoot A * (x ⬝ᵥ x) := by
  classical
  set c : n → ℝ := fun i ↦ hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i
  rw [dotProduct_mulVec_eq_sum_eigenvalues hA x, dotProduct_eq_sum_repr_sq hA x, Finset.mul_sum]
  calc |∑ i : n, hA.eigenvalues i * c i ^ 2|
      ≤ ∑ i : n, |hA.eigenvalues i * c i ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : n, |hA.eigenvalues i| * c i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (c i))]
    _ ≤ ∑ i : n, perronRoot A * c i ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hA.abs_eigenvalues_le_perronRoot i) (sq_nonneg _)

/-- Rayleigh-quotient upper bound for any real Hermitian matrix:
`x ⬝ᵥ (A *ᵥ x) ≤ perronRoot A * (x ⬝ᵥ x)`. -/
theorem IsHermitian.dotProduct_mulVec_le_perronRoot_mul_dotProduct (hA : A.IsHermitian)
    (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ perronRoot A * (x ⬝ᵥ x) :=
  (le_abs_self _).trans (hA.abs_dotProduct_mulVec_le_perronRoot_mul_dotProduct x)

/-- Equality in the Rayleigh-quotient bound holds for a real Hermitian matrix `A` iff `x` is a
(possibly zero) eigenvector for `perronRoot A`. -/
theorem IsHermitian.mulVec_eq_perronRoot_smul_iff_dotProduct_mulVec_eq (hA : A.IsHermitian)
    (x : n → ℝ) :
    A *ᵥ x = perronRoot A • x ↔ x ⬝ᵥ (A *ᵥ x) = perronRoot A * (x ⬝ᵥ x) := by
  classical
  refine ⟨fun hx ↦ by rw [hx, dotProduct_smul, smul_eq_mul], fun heq ↦ ?_⟩
  set b := hA.eigenvectorBasis; set u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hdiff : ∑ i : n, (perronRoot A - hA.eigenvalues i) * (b.repr u i) ^ 2 = 0 := by
    have hsum : ∑ i : n, (perronRoot A - hA.eigenvalues i) * (b.repr u i) ^ 2 =
        perronRoot A * (x ⬝ᵥ x) - x ⬝ᵥ (A *ᵥ x) := by
      rw [dotProduct_eq_sum_repr_sq hA x, dotProduct_mulVec_eq_sum_eigenvalues hA x,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, heq, sub_self]
  have hnn : ∀ i ∈ (Finset.univ : Finset n),
      0 ≤ (perronRoot A - hA.eigenvalues i) * (b.repr u i) ^ 2 := fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hA.eigenvalues_le_perronRoot i)) (sq_nonneg _)
  have hterm (i : n) : b.repr u i * hA.eigenvalues i = perronRoot A * b.repr u i := by
    rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i))
      with hlam | hc
    · rw [sub_eq_zero.mp hlam, mul_comm]
    · simp [sq_eq_zero_iff.mp hc]
  rw [mulVec_eq_sum_repr_eigenvalues hA x]
  calc ∑ i : n, (b.repr u i * hA.eigenvalues i) • (⇑(b i) : n → ℝ)
      = ∑ i : n, (perronRoot A * b.repr u i) • (⇑(b i) : n → ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]
    _ = perronRoot A • ∑ i : n, b.repr u i • (⇑(b i) : n → ℝ) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm
    _ = perronRoot A • x := by rw [← sum_repr_eigenvectorBasis hA x]

end Rayleigh

/-! ### 2. Canonical unit nonnegative Perron vector and simplicity -/

section PerronVec
variable {n : Type*} [Fintype n]

/-- Existence of a strictly positive L2-unit right Perron eigenvector for an irreducible real
matrix on a nonempty finite index type. -/
theorem exists_unit_perronVec [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    ∃ v : n → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧ A *ᵥ v = perronRoot A • v := by
  obtain ⟨r, hr, u, hu, hAu⟩ := hA.exists_mulVec_eq_smul
  have hr_eq : perronRoot A = r := perronRoot_eq_of_isIrreducible_mulVec hA hr.le hu hAu
  have hdot : 0 < u ⬝ᵥ u :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu i) (hu i)) Finset.univ_nonempty
  set s := Real.sqrt (u ⬝ᵥ u); have hs : 0 < s := Real.sqrt_pos.mpr hdot
  refine ⟨s⁻¹ • u, fun i ↦ mul_pos (inv_pos.mpr hs) (hu i), ?_, by
    rw [mulVec_smul, hAu, smul_comm, hr_eq]⟩
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsne : s ≠ 0 := hs.ne'; field_simp; exact (Real.sq_sqrt hdot.le).symm

/-- The canonical L2-unit strictly positive right Perron eigenvector of an irreducible real matrix
`A` on a nonempty finite index type, and `0` otherwise. -/
noncomputable def perronVec (A : Matrix n n ℝ) : n → ℝ :=
  @dite _ (Nonempty n ∧ A.IsIrreducible) (Classical.propDecidable _)
    (fun h ↦ (@exists_unit_perronVec n _ h.1 A h.2).choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Matrix.perronVec`. -/
theorem perronVec_def (A : Matrix n n ℝ) :
    perronVec A = @dite _ (Nonempty n ∧ A.IsIrreducible) (Classical.propDecidable _)
      (fun h ↦ (@exists_unit_perronVec n _ h.1 A h.2).choose) (fun _ ↦ 0) := rfl

/-- When `A` is not irreducible, `perronVec A` defaults to `0`. -/
theorem perronVec_of_not_isIrreducible {A : Matrix n n ℝ} (hA : ¬ A.IsIrreducible) :
    perronVec A = 0 := by rw [perronVec_def, dite_eq_right (fun h ↦ absurd h.2 hA)]

/-- When `A` is irreducible, every coordinate of `perronVec A` is strictly positive. -/
theorem perronVec_pos {A : Matrix n n ℝ} (hA : A.IsIrreducible) (i : n) : 0 < perronVec A i := by
  have hne : Nonempty n := ⟨i⟩; rw [perronVec_def, dite_eq_left ⟨hne, hA⟩]
  exact (exists_unit_perronVec hA).choose_spec.1 i

/-- Every coordinate of `perronVec A` is nonnegative for any matrix `A`. -/
theorem perronVec_nonneg (A : Matrix n n ℝ) (i : n) : 0 ≤ perronVec A i := by
  by_cases hA : A.IsIrreducible
  · exact (perronVec_pos hA i).le
  · simp [perronVec_of_not_isIrreducible hA]

/-- For an irreducible matrix on a nonempty finite index type, `perronVec A` is nonzero. -/
theorem perronVec_ne_zero [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    perronVec A ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact fun h ↦ (perronVec_pos hA i₀).ne' (congrFun h i₀)

/-- For an irreducible matrix on a nonempty finite index type, `perronVec A` has unit L2 norm. -/
@[simp] theorem perronVec_dotProduct_self [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    perronVec A ⬝ᵥ perronVec A = 1 := by
  rw [perronVec_def, dite_eq_left ⟨‹Nonempty n›, hA⟩]
  exact (exists_unit_perronVec hA).choose_spec.2.1

/-- `perronVec A` is a right eigenvector for `perronRoot A` when `A` is irreducible. -/
theorem mulVec_perronVec {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    A *ᵥ perronVec A = perronRoot A • perronVec A := by
  rcases isEmpty_or_nonempty n with _ | hN
  · exact funext isEmptyElim
  · rw [perronVec_def, dite_eq_left ⟨hN, hA⟩]; exact (exists_unit_perronVec hA).choose_spec.2.2

/-- For a symmetric irreducible matrix `A`, `perronVec A` is also a left Perron eigenvector. -/
theorem vecMul_perronVec {A : Matrix n n ℝ} (hA : A.IsIrreducible) (hAs : A.IsSymm) :
    perronVec A ᵥ* A = perronRoot A • perronVec A := by
  rw [← mulVec_transpose, hAs.eq, mulVec_perronVec hA]

/-- Simplicity of the Perron eigenspace: every eigenvector of an irreducible matrix `A` for
`perronRoot A` is a scalar multiple of `perronVec A`. -/
theorem eq_smul_perronVec_of_mulVec_eq {A : Matrix n n ℝ} (hA : A.IsIrreducible) {v : n → ℝ}
    (hv : A *ᵥ v = perronRoot A • v) : ∃ c : ℝ, v = c • perronVec A := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact ⟨0, funext isEmptyElim⟩
  · exact hA.exists_eq_smul_of_mulVec_eq_smul (perronVec_pos hA) (mulVec_perronVec hA) hv

/-- Every nonzero nonnegative eigenvector of an irreducible matrix `A` has eigenvalue
`perronRoot A`. -/
theorem eigenvalue_eq_perronRoot_of_nonneg {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} {μ : ℝ} (hv_nn : 0 ≤ v) (hv0 : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    μ = perronRoot A :=
  hA.eq_of_mulVec_eq_smul_of_nonneg (perronVec_pos hA) (mulVec_perronVec hA) hv_nn hv0 heig

/-- Uniqueness of `perronVec A`: any nonnegative eigenvector of an irreducible matrix `A` with
unit L2 norm equals `perronVec A`. -/
theorem eq_perronVec_of_mulVec_eq_of_nonneg_norm {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} {μ : ℝ} (hv_nn : 0 ≤ v) (hv_norm : v ⬝ᵥ v = 1)
    (heig : A *ᵥ v = μ • v) : v = perronVec A := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv_norm
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv0; have : Nonempty n := ⟨i₀⟩
  obtain ⟨c, hc_pos, rfl⟩ := hA.exists_pos_eq_smul_of_mulVec_eq_smul
    (perronVec_pos hA) (mulVec_perronVec hA) hv_nn hv0 heig
  have hc_sq : c ^ 2 = 1 := by
    simpa [smul_dotProduct, dotProduct_smul, smul_eq_mul, perronVec_dotProduct_self hA, sq]
      using hv_norm
  rw [show c = 1 by nlinarith, one_smul]

/-- For an irreducible real Hermitian matrix, equality in the Rayleigh bound holds iff `x` is a
scalar multiple of `perronVec A`. -/
theorem IsHermitian.dotProduct_mulVec_eq_perronRoot_iff_exists_smul {A : Matrix n n ℝ}
    (hH : A.IsHermitian) (hA : A.IsIrreducible) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = perronRoot A * (x ⬝ᵥ x) ↔ ∃ c : ℝ, x = c • perronVec A := by
  rw [← hH.mulVec_eq_perronRoot_smul_iff_dotProduct_mulVec_eq x]
  refine ⟨eq_smul_perronVec_of_mulVec_eq hA, fun ⟨c, hx⟩ ↦ ?_⟩
  rw [hx, mulVec_smul, mulVec_perronVec hA, smul_comm]

section SpectralGap
variable [DecidableEq n] {A : Matrix n n ℝ}

/-- For an irreducible real Hermitian matrix, every ordered eigenvalue after index `0` is strictly
smaller than `perronRoot A`. -/
theorem IsHermitian.eigenvalues₀_lt_perronRoot_of_isIrreducible (hH : A.IsHermitian)
    (hA : A.IsIrreducible) {k : Fin (Fintype.card n)} (hk : 0 < k.val) :
    hH.eigenvalues₀ k < perronRoot A := by
  have : Nonempty n := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hle : hH.eigenvalues₀ k ≤ perronRoot A := by
    have hk_eq : hH.eigenvalues₀ k = hH.eigenvalues (e k) := by simp [IsHermitian.eigenvalues, e]
    exact hk_eq ▸ hH.eigenvalues_le_perronRoot _
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h0_eq : hH.eigenvalues (e ⟨0, Fintype.card_pos⟩) = perronRoot A := by
    simpa [IsHermitian.eigenvalues, e] using hH.eigenvalues₀_zero_eq_perronRoot hA.nonneg
  have hk_eq : hH.eigenvalues (e k) = perronRoot A := by
    simpa [IsHermitian.eigenvalues, e] using heq
  obtain ⟨c₀, hc₀⟩ := eq_smul_perronVec_of_mulVec_eq hA
    (h0_eq ▸ hH.mulVec_eigenvectorBasis (e ⟨0, Fintype.card_pos⟩))
  obtain ⟨c₁, hc₁⟩ := eq_smul_perronVec_of_mulVec_eq hA
    (hk_eq ▸ hH.mulVec_eigenvectorBasis (e k))
  have hkne : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)) ≠ k :=
    fun h ↦ hk.ne' (congrArg Fin.val h).symm
  have hdot : (⇑(hH.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)) : n → ℝ) ⬝ᵥ
      ⇑(hH.eigenvectorBasis (e k)) = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      hH.eigenvectorBasis.orthonormal.2 (e.injective.ne hkne)
  have hc01 : c₀ * c₁ = 0 := by
    rw [hc₀, hc₁, smul_dotProduct, dotProduct_smul, perronVec_dotProduct_self hA] at hdot
    simpa [smul_eq_mul] using hdot
  rcases mul_eq_zero.mp hc01 with rfl | rfl
  · exact eigenvectorBasis_ne_zero hH (e ⟨0, Fintype.card_pos⟩) (by simpa using hc₀)
  · exact eigenvectorBasis_ne_zero hH (e k) (by simpa using hc₁)

/-- Every real eigenvalue `μ ≠ perronRoot A` of a primitive matrix `A` satisfies
`|μ| < perronRoot A`. -/
theorem abs_eigenvalue_lt_perronRoot_of_ne (hA : A.IsPrimitive) {v : n → ℝ} {μ : ℝ}
    (hv0 : v ≠ 0) (heig : A *ᵥ v = μ • v) (hμ : μ ≠ perronRoot A) :
    |μ| < perronRoot A := by
  obtain ⟨hz, hAz⟩ := map_ofReal_mulVec_eq_smul hv0 heig
  have hne : (μ : ℂ) ≠ (perronRoot A : ℂ) := by exact_mod_cast hμ
  simpa [Complex.norm_real, Real.norm_eq_abs] using hA.norm_lt_of_mulVec_eq_smul
    (perronVec_pos hA.isIrreducible) (mulVec_perronVec hA.isIrreducible) hz hAz hne

/-- Every eigenvalue of a primitive real Hermitian matrix distinct from `perronRoot A` has
absolute value strictly less than `perronRoot A`. -/
theorem IsHermitian.abs_eigenvalues_lt_perronRoot_of_ne (hH : A.IsHermitian) (hA : A.IsPrimitive)
    {i : n} (hi : hH.eigenvalues i ≠ perronRoot A) : |hH.eigenvalues i| < perronRoot A :=
  abs_eigenvalue_lt_perronRoot_of_ne hA (eigenvectorBasis_ne_zero hH i)
    (hH.mulVec_eigenvectorBasis i) hi

/-- Every ordered eigenvalue after index `0` of a primitive real Hermitian matrix satisfies
`|hH.eigenvalues₀ k| < perronRoot A`. -/
theorem IsHermitian.abs_eigenvalues₀_lt_perronRoot_of_isPrimitive (hH : A.IsHermitian)
    (hA : A.IsPrimitive) {k : Fin (Fintype.card n)} (hk : 0 < k.val) :
    |hH.eigenvalues₀ k| < perronRoot A := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hk_eq : hH.eigenvalues₀ k = hH.eigenvalues (e k) := by simp [IsHermitian.eigenvalues, e]
  exact hk_eq ▸ hH.abs_eigenvalues_lt_perronRoot_of_ne hA
    (hk_eq ▸ (hH.eigenvalues₀_lt_perronRoot_of_isIrreducible hA.isIrreducible hk).ne)

end SpectralGap
end PerronVec

/-! ### 3. Doob `h`-transform and reversible Markovization -/

section Doob
variable {n : Type*}

/-- The Doob `h`-transform matrix `(P_{ij}) = (α_j / (r * α_i)) * A_{ij}` induced by an
eigenvector `α` and eigenvalue `r`. -/
noncomputable def doobStochastic (A : Matrix n n ℝ) (α : n → ℝ) (r : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (α j / (r * α i)) * A i j

theorem doobStochastic_def (A : Matrix n n ℝ) (α : n → ℝ) (r : ℝ) :
    doobStochastic A α r = Matrix.of fun i j ↦ (α j / (r * α i)) * A i j := rfl

@[simp, grind =]
theorem doobStochastic_apply (A : Matrix n n ℝ) (α : n → ℝ) (r : ℝ) (i j : n) :
    doobStochastic A α r i j = (α j / (r * α i)) * A i j := rfl

/-- Entrywise nonnegativity of `doobStochastic A α r`. -/
theorem doobStochastic_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {α : n → ℝ}
    (hα : ∀ i, 0 ≤ α i) {r : ℝ} (hr : 0 ≤ r) (i j : n) :
    0 ≤ doobStochastic A α r i j :=
  mul_nonneg (div_nonneg (hα j) (mul_nonneg hr (hα i))) (hA i j)

/-- Entrywise strict positivity `0 < doobStochastic A α r i j ↔ 0 < A i j` for `α, r > 0`. -/
@[grind =]
theorem doobStochastic_pos_iff (A : Matrix n n ℝ) {α : n → ℝ} (hα : ∀ i, 0 < α i)
    {r : ℝ} (hr : 0 < r) (i j : n) : 0 < doobStochastic A α r i j ↔ 0 < A i j :=
  mul_pos_iff_of_pos_left (div_pos (hα j) (mul_pos hr (hα i)))

private lemma isIrreducible_of_pos_iff {A B : Matrix n n ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j ↔ 0 < B i j) (hA : A.IsIrreducible) : B.IsIrreducible := by
  refine ⟨hB, fun i j ↦ ?_⟩
  let _ : Quiver n := A.toQuiver
  have hmap : ∀ {x y : n} (p : Quiver.Path x y),
      ∃ q : @Quiver.Path n B.toQuiver x y, @Quiver.Path.length n B.toQuiver x y q = p.length := by
    intro x y p; induction p with
    | nil => exact ⟨@Quiver.Path.nil n B.toQuiver x, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons n B.toQuiver x b c q' (PLift.up ((hpos b c).mp e.down)),
        by simpa only [Quiver.Path.length_cons] using congrArg Nat.succ hq'⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  obtain ⟨q, hq⟩ := hmap p; exact ⟨q, hq.symm ▸ hp⟩

/-- For an entrywise nonnegative matrix `A`, `doobStochastic A α r` is irreducible iff `A` is. -/
theorem isIrreducible_doobStochastic_iff {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) :
    (doobStochastic A α r).IsIrreducible ↔ A.IsIrreducible :=
  ⟨isIrreducible_of_pos_iff hA (doobStochastic_pos_iff A hα hr),
    isIrreducible_of_pos_iff (doobStochastic_nonneg hA (fun k ↦ (hα k).le) hr.le)
      (fun i j ↦ (doobStochastic_pos_iff A hα hr i j).symm)⟩

/-- Doob Markovization preserves irreducibility. -/
theorem isIrreducible_doobStochastic {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) :
    (doobStochastic A α r).IsIrreducible :=
  (isIrreducible_doobStochastic_iff hA.nonneg hα hr).mpr hA

section FiniteDoob
variable [Fintype n]

/-- Squared-amplitude stationary probability distribution `π_i = α_i ^ 2 / (α ⬝ᵥ α)`. -/
noncomputable def doobStationaryVec (α : n → ℝ) : n → ℝ :=
  fun i ↦ α i ^ 2 / (α ⬝ᵥ α)

theorem doobStationaryVec_def (α : n → ℝ) :
    doobStationaryVec α = fun i ↦ α i ^ 2 / (α ⬝ᵥ α) := rfl

@[simp, grind =] theorem doobStationaryVec_apply (α : n → ℝ) (i : n) :
    doobStationaryVec α i = α i ^ 2 / (α ⬝ᵥ α) := rfl

/-- For a unit-norm vector `α` (`α ⬝ᵥ α = 1`), `doobStationaryVec α i = α i ^ 2`. -/
theorem doobStationaryVec_apply_of_dotProduct_eq_one {α : n → ℝ} (hα : α ⬝ᵥ α = 1)
    (i : n) : doobStationaryVec α i = α i ^ 2 := by simp [doobStationaryVec_apply, hα]

/-- Every entry of `doobStationaryVec α` is nonnegative. -/
theorem doobStationaryVec_nonneg (α : n → ℝ) (i : n) : 0 ≤ doobStationaryVec α i :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (α j))

/-- A coordinate of `doobStationaryVec α` is strictly positive iff `α i ≠ 0`. -/
@[grind =] theorem doobStationaryVec_pos_iff (α : n → ℝ) (i : n) :
    0 < doobStationaryVec α i ↔ α i ≠ 0 :=
  ⟨fun h h0 ↦ by simp [doobStationaryVec_apply, h0] at h,
    fun hi ↦ div_pos (sq_pos_of_ne_zero hi) (dotProduct_self_pos_of_apply_ne_zero hi)⟩

/-- Strict positivity of `doobStationaryVec α i` when `α i ≠ 0`. -/
theorem doobStationaryVec_pos {α : n → ℝ} {i : n} (hα : α i ≠ 0) :
    0 < doobStationaryVec α i := (doobStationaryVec_pos_iff α i).mpr hα

/-- For any nonzero vector `α`, the coordinates of `doobStationaryVec α` sum to `1`. -/
theorem sum_doobStationaryVec_eq_one {α : n → ℝ} (hα : α ≠ 0) :
    ∑ i : n, doobStationaryVec α i = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  have hsum : ∑ i : n, α i ^ 2 = α ⬝ᵥ α := Finset.sum_congr rfl fun i _ ↦ sq (α i)
  simp only [doobStationaryVec_apply, ← Finset.sum_div, hsum,
    div_self (dotProduct_self_pos_of_apply_ne_zero hi₀).ne']

/-- For any nonzero vector `α`, `doobStationaryVec α` is a finite probability distribution. -/
theorem isProbDist_doobStationaryVec {α : n → ℝ} (hα : α ≠ 0) :
    IsProbDist (doobStationaryVec α) :=
  ⟨doobStationaryVec_nonneg α, sum_doobStationaryVec_eq_one hα⟩

/-- Every row of `doobStochastic A α r` sums to `1` when `A *ᵥ α = r • α`, `r ≠ 0`, and
`α` is nowhere zero. -/
theorem sum_doobStochastic_eq_one {A : Matrix n n ℝ} {α : n → ℝ} (hα : ∀ i, α i ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (heig : A *ᵥ α = r • α) (i : n) :
    ∑ j : n, doobStochastic A α r i j = 1 := by
  have hi : ∑ j : n, A i j * α j = r * α i := by
    simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun heig i
  have hrew : ∑ j : n, doobStochastic A α r i j = (∑ j : n, A i j * α j) / (r * α i) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by rw [doobStochastic_apply]; ring
  rw [hrew, hi, div_self (mul_ne_zero hr (hα i))]

/-- When `A` is entrywise nonnegative and `A *ᵥ α = r • α` with `r > 0` and `α > 0`,
`doobStochastic A α r` is a row-stochastic matrix. -/
theorem isStochasticMatrix_doobStochastic {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    IsStochasticMatrix (doobStochastic A α r) :=
  ⟨doobStochastic_nonneg hA (fun i ↦ (hα i).le) hr.le,
    sum_doobStochastic_eq_one (fun i ↦ (hα i).ne') hr.ne' heig⟩

/-- Detailed balance for `doobStochastic A α r` with respect to `doobStationaryVec α` when `A`
is symmetric. -/
theorem doobStationaryVec_mul_doobStochastic_comm {A : Matrix n n ℝ} (hAs : A.IsSymm)
    {α : n → ℝ} (hα : ∀ i, α i ≠ 0) {r : ℝ} (hr : r ≠ 0) (i j : n) :
    doobStationaryVec α i * doobStochastic A α r i j =
      doobStationaryVec α j * doobStochastic A α r j i := by
  have hdot : α ⬝ᵥ α ≠ 0 := (dotProduct_self_pos_of_apply_ne_zero (hα i)).ne'
  have hsym : A i j = A j i := by simpa using hAs.apply j i
  simp only [doobStationaryVec_apply, doobStochastic_apply, hsym]
  have hi := hα i; have hj := hα j; field_simp

/-- Stationarity of `doobStationaryVec α` for `doobStochastic A α r` when `A` is symmetric and
`A *ᵥ α = r • α`. -/
theorem isStationaryMeasure_doobStochastic_doobStationaryVec {A : Matrix n n ℝ}
    (hAs : A.IsSymm) {α : n → ℝ} (hα : ∀ i, α i ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (heig : A *ᵥ α = r • α) :
    IsStationaryMeasure (doobStochastic A α r) (doobStationaryVec α) := by
  ext j; simp only [vecMul, dotProduct]
  calc ∑ i : n, doobStationaryVec α i * doobStochastic A α r i j
      = ∑ i : n, doobStationaryVec α j * doobStochastic A α r j i :=
        Finset.sum_congr rfl fun i _ ↦ doobStationaryVec_mul_doobStochastic_comm hAs hα hr i j
    _ = doobStationaryVec α j * ∑ i : n, doobStochastic A α r j i := (Finset.mul_sum _ _ _).symm
    _ = doobStationaryVec α j := by rw [sum_doobStochastic_eq_one hα hr heig j, mul_one]

/-- The Perron root of `doobStochastic A α r` is `1` when `A` is irreducible and
`A *ᵥ α = r • α` with `α > 0`, `r > 0`. -/
theorem perronRoot_doobStochastic [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    perronRoot (doobStochastic A α r) = 1 := by
  refine perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_doobStochastic hA hα hr)
    zero_le_one (fun _ ↦ zero_lt_one) (funext fun i ↦ ?_)
  simpa [mulVec, dotProduct] using sum_doobStochastic_eq_one (fun k ↦ (hα k).ne') hr.ne' heig i

/-- Eigenvector bijection under diagonal similarity: `v` is an eigenvector of
`doobStochastic A α r` for `μ` iff `i ↦ α i * v i` is an eigenvector of `A` for `r * μ`. -/
theorem doobStochastic_mulVec_eq_iff (A : Matrix n n ℝ) {α : n → ℝ} (hα : ∀ i, α i ≠ 0)
    {r : ℝ} (hr : r ≠ 0) (v : n → ℝ) (μ : ℝ) :
    doobStochastic A α r *ᵥ v = μ • v ↔
      A *ᵥ (fun i ↦ α i * v i) = (r * μ) • (fun i ↦ α i * v i) := by
  have hrow (i : n) :
      (doobStochastic A α r *ᵥ v) i = (A *ᵥ (fun j ↦ α j * v j)) i / (r * α i) := by
    simp only [mulVec, dotProduct, doobStochastic_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [funext_iff, funext_iff]; refine forall_congr' fun i ↦ ?_
  rw [hrow i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    div_eq_iff (mul_ne_zero hr (hα i))]
  constructor <;> intro h <;> linarith

section DecidableDoob
variable [DecidableEq n]

/-- Symmetry of `diagonal (doobStationaryVec α) * doobStochastic A α r` when `A` is symmetric. -/
theorem isSymm_diagonal_mul_doobStochastic {A : Matrix n n ℝ} (hAs : A.IsSymm)
    {α : n → ℝ} (hα : ∀ i, α i ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    (diagonal (doobStationaryVec α) * doobStochastic A α r).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; simp only [diagonal_mul]
  exact doobStationaryVec_mul_doobStochastic_comm hAs hα hr j i

/-- The `ℝ≥0`-valued row-stochastic matrix associated with `doobStochastic A α r`. -/
noncomputable def doobRowStochastic {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    rowStochastic ℝ≥0 n :=
  ⟨Matrix.of fun i j ↦ ⟨doobStochastic A α r i j,
      doobStochastic_nonneg hA (fun k ↦ (hα k).le) hr.le i j⟩, by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun i ↦ NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum, NNReal.coe_one]
    exact sum_doobStochastic_eq_one (fun k ↦ (hα k).ne') hr.ne' heig i⟩

theorem doobRowStochastic_def {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    (doobRowStochastic hA hα hr heig).val = Matrix.of fun i j ↦ ⟨doobStochastic A α r i j,
      doobStochastic_nonneg hA (fun k ↦ (hα k).le) hr.le i j⟩ := rfl

@[simp, grind =]
theorem doobRowStochastic_val_apply {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α)
    (i j : n) :
    ((doobRowStochastic hA hα hr heig).val i j : ℝ) = doobStochastic A α r i j := rfl

/-- Kernel-level reversibility bridge: for symmetric nonnegative `A` with positive eigenvector `α`
and eigenvalue `r > 0`, the Markov kernel of `doobRowStochastic` is reversible with respect to
the probability measure of `doobStationaryVec α`. -/
theorem isReversible_toKernel_doobRowStochastic [Nonempty n]
    [MeasurableSpace n] [MeasurableSingletonClass n] {A : Matrix n n ℝ}
    (hAs : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) {α : n → ℝ} (hα : ∀ i, 0 < α i)
    {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    (rowStochastic.toKernel (doobRowStochastic hA hα hr heig)).IsReversible
      (isProbDist_doobStationaryVec (α := α) fun h ↦
        Nonempty.elim ‹_› fun i ↦ (hα i).ne' (congrFun h i)).toPMF.toMeasure := by
  have hα_ne : α ≠ 0 := fun h ↦ Nonempty.elim ‹_› fun i ↦ (hα i).ne' (congrFun h i)
  set hprob := isProbDist_doobStationaryVec hα_ne
  rw [rowStochastic.isReversible_toKernel_toMeasure_iff_isSymm_diagonal_mul, Matrix.IsSymm.ext_iff]
  intro i j; apply NNReal.coe_injective
  simp only [diagonal_mul, NNReal.coe_mul, doobRowStochastic_val_apply]
  have hcoe (k : n) : ((hprob.toPMF k).toNNReal : ℝ) = doobStationaryVec α k :=
    hprob.toReal_toPMF_apply k
  rw [hcoe i, hcoe j]
  exact doobStationaryVec_mul_doobStochastic_comm hAs (fun k ↦ (hα k).ne') hr.ne' j i

/-- Kernel-level stationarity of `doobStationaryVec α` under `rowStochastic.toKernel`. -/
theorem invariant_toKernel_doobRowStochastic [Nonempty n]
    [MeasurableSpace n] [MeasurableSingletonClass n] {A : Matrix n n ℝ}
    (hAs : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) {α : n → ℝ} (hα : ∀ i, 0 < α i)
    {r : ℝ} (hr : 0 < r) (heig : A *ᵥ α = r • α) :
    (rowStochastic.toKernel (doobRowStochastic hA hα hr heig)).Invariant
      (isProbDist_doobStationaryVec (α := α) fun h ↦
        Nonempty.elim ‹_› fun i ↦ (hα i).ne' (congrFun h i)).toPMF.toMeasure :=
  (isReversible_toKernel_doobRowStochastic hAs hA hα hr heig).invariant

/-- Diagonal similarity `doobStochastic A α r = r⁻¹ • (D_α⁻¹ * A * D_α)`. -/
theorem doobStochastic_eq_conj (A : Matrix n n ℝ) (α : n → ℝ) (r : ℝ) :
    doobStochastic A α r = r⁻¹ • (diagonal (fun i ↦ (α i)⁻¹) * A * diagonal α) := by
  ext i j
  change (α j / (r * α i)) * A i j =
    r⁻¹ * ((diagonal (fun i ↦ (α i)⁻¹) * A * diagonal α) i j)
  rw [mul_diagonal, diagonal_mul, div_eq_mul_inv, mul_inv]; ring

/-- Matrix-power conjugation for `doobStochastic A α r`. -/
theorem pow_doobStochastic (A : Matrix n n ℝ) {α : n → ℝ} (hα : ∀ i, α i ≠ 0) (r : ℝ)
    (k : ℕ) : doobStochastic A α r ^ k =
      (r ^ k)⁻¹ • (diagonal (fun i ↦ (α i)⁻¹) * A ^ k * diagonal α) := by
  induction k with
  | zero =>
    ext i j; simp only [pow_zero, inv_one, one_smul, mul_one, Matrix.one_apply, mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hα i)]
    · simp [hij]
  | succ k ih =>
    rw [pow_succ, ih, doobStochastic_eq_conj, smul_mul_smul_comm]
    have hdiag : diagonal α * diagonal (fun i ↦ (α i)⁻¹) = (1 : Matrix n n ℝ) := by
      ext i j; simp only [diagonal_mul_diagonal, Matrix.one_apply, diagonal_apply]
      split_ifs with hij
      · subst hij; exact mul_inv_cancel₀ (hα i)
      · rfl
    have hmul : diagonal (fun i ↦ (α i)⁻¹) * A ^ k * diagonal α *
          (diagonal (fun i ↦ (α i)⁻¹) * A * diagonal α) =
        diagonal (fun i ↦ (α i)⁻¹) * A ^ (k + 1) * diagonal α := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal α), hdiag, Matrix.one_mul, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [hmul]; congr 1; rw [pow_succ, mul_inv]

/-- Entrywise power formula for `doobStochastic A α r ^ k`. -/
theorem pow_doobStochastic_apply (A : Matrix n n ℝ) {α : n → ℝ} (hα : ∀ i, α i ≠ 0)
    (r : ℝ) (k : ℕ) (i j : n) :
    (doobStochastic A α r ^ k) i j = (α j / (r ^ k * α i)) * (A ^ k) i j := by
  rw [pow_doobStochastic A hα r k]
  change (r ^ k)⁻¹ * ((diagonal (fun i ↦ (α i)⁻¹) * A ^ k * diagonal α) i j) = _
  rw [mul_diagonal, diagonal_mul, div_eq_mul_inv, mul_inv]; ring

/-- For an entrywise nonnegative matrix `A`, `doobStochastic A α r` is primitive iff `A` is. -/
theorem isPrimitive_doobStochastic_iff {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) :
    (doobStochastic A α r).IsPrimitive ↔ A.IsPrimitive := by
  have hP := doobStochastic_nonneg hA (fun k ↦ (hα k).le) hr.le
  rw [isPrimitive_iff, isPrimitive_iff]
  refine ⟨fun ⟨_, k, hk, hpos⟩ ↦ ⟨hA, k, hk, fun i j ↦ ?_⟩,
    fun ⟨_, k, hk, hpos⟩ ↦ ⟨hP, k, hk, fun i j ↦ ?_⟩⟩
  · have h := hpos i j; rw [pow_doobStochastic_apply A (fun l ↦ (hα l).ne') r k i j] at h
    exact (mul_pos_iff_of_pos_left (div_pos (hα j) (mul_pos (pow_pos hr k) (hα i)))).mp h
  · rw [pow_doobStochastic_apply A (fun l ↦ (hα l).ne') r k i j]
    exact mul_pos (div_pos (hα j) (mul_pos (pow_pos hr k) (hα i))) (hpos i j)

/-- Doob Markovization preserves primitivity. -/
theorem isPrimitive_doobStochastic {A : Matrix n n ℝ} (hA : A.IsPrimitive)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : 0 < r) :
    (doobStochastic A α r).IsPrimitive :=
  (isPrimitive_doobStochastic_iff hA.nonneg hα hr).mpr hA

/-- Symmetrization `D_π^{1/2} * P * D_π^{-1/2} = r⁻¹ • A` for `π = doobStationaryVec α`. -/
theorem diagonal_sqrt_mul_doobStochastic_mul_inv (A : Matrix n n ℝ) {α : n → ℝ}
    (hα : ∀ i, 0 < α i) {r : ℝ} (hr : r ≠ 0) :
    diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i)) * doobStochastic A α r *
        diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹) = r⁻¹ • A := by
  ext i j
  have hdot := dotProduct_self_pos_of_apply_ne_zero (hα i).ne'
  have hsqrt (k : n) : Real.sqrt (doobStationaryVec α k) = α k / Real.sqrt (α ⬝ᵥ α) := by
    rw [doobStationaryVec_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hα k).le]
  have hs : Real.sqrt (α ⬝ᵥ α) ≠ 0 := (Real.sqrt_pos.mpr hdot).ne'
  have hi : α i ≠ 0 := (hα i).ne'; have hj : α j ≠ 0 := (hα j).ne'
  change (diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i)) * doobStochastic A α r *
      diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹)) i j = r⁻¹ * A i j
  simp only [mul_diagonal, diagonal_mul, doobStochastic_apply, hsqrt]; field_simp

/-- Reverse reconstruction `A = r • (D_π^{1/2} * P * D_π^{-1/2})`. -/
theorem eq_smul_diagonal_sqrt_mul_doobStochastic_mul_inv (A : Matrix n n ℝ) {α : n → ℝ}
    (hα : ∀ i, 0 < α i) {r : ℝ} (hr : r ≠ 0) :
    A = r • (diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i)) * doobStochastic A α r *
        diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹)) := by
  rw [diagonal_sqrt_mul_doobStochastic_mul_inv A hα hr, smul_smul, mul_inv_cancel₀ hr, one_smul]

/-- For symmetric `A`, the time-reversal conjugation `D_π * P * D_π⁻¹` equals `Pᵀ`. -/
theorem diagonal_mul_doobStochastic_mul_inv_eq_transpose {A : Matrix n n ℝ} (hAs : A.IsSymm)
    {α : n → ℝ} (hα : ∀ i, α i ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    diagonal (doobStationaryVec α) * doobStochastic A α r *
        diagonal (fun i ↦ (doobStationaryVec α i)⁻¹) = (doobStochastic A α r)ᵀ := by
  ext i j; simp only [mul_diagonal, diagonal_mul, transpose_apply]
  rw [doobStationaryVec_mul_doobStochastic_comm hAs hα hr i j, mul_right_comm,
    mul_inv_cancel₀ (doobStationaryVec_pos (hα j)).ne', one_mul]

/-- Reverse reconstruction via time-reversal `P̂ = D_π * P * D_π⁻¹`. -/
theorem eq_smul_diagonal_inv_sqrt_mul_rev_mul_sqrt (A : Matrix n n ℝ) {α : n → ℝ}
    (hα : ∀ i, 0 < α i) {r : ℝ} (hr : r ≠ 0) :
    let P := doobStochastic A α r
    let Phat :=
      diagonal (doobStationaryVec α) * P * diagonal (fun i ↦ (doobStationaryVec α i)⁻¹)
    A = r • (diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹) * Phat *
        diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i))) := by
  dsimp only
  conv_lhs => rw [eq_smul_diagonal_sqrt_mul_doobStochastic_mul_inv A hα hr]
  congr 1; ext i j; simp only [mul_diagonal, diagonal_mul]
  have hpi := doobStationaryVec_pos (hα i).ne'; have hpj := doobStationaryVec_pos (hα j).ne'
  set pi := doobStationaryVec α i; set pj := doobStationaryVec α j
  have hsi : Real.sqrt pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsj : Real.sqrt pj ≠ 0 := (Real.sqrt_pos.mpr hpj).ne'
  have hpne : pj ≠ 0 := hpj.ne'
  field_simp; rw [Real.sq_sqrt hpi.le, Real.sq_sqrt hpj.le]; ring

/-- Reverse reconstruction via `Pᵀ` when `A` is symmetric. -/
theorem eq_smul_diagonal_inv_sqrt_mul_transpose_mul_sqrt {A : Matrix n n ℝ} (hAs : A.IsSymm)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : r ≠ 0) :
    A = r • (diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹) *
        (doobStochastic A α r)ᵀ * diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i))) := by
  rw [← diagonal_mul_doobStochastic_mul_inv_eq_transpose hAs (fun i ↦ (hα i).ne') hr]
  exact eq_smul_diagonal_inv_sqrt_mul_rev_mul_sqrt A hα hr

/-- When `A` is symmetric, the symmetrized matrix `D_π^{1/2} * P * D_π^{-1/2}` is symmetric. -/
theorem isSymm_diagonal_sqrt_mul_doobStochastic_mul_inv {A : Matrix n n ℝ} (hAs : A.IsSymm)
    {α : n → ℝ} (hα : ∀ i, 0 < α i) {r : ℝ} (hr : r ≠ 0) :
    (diagonal (fun i ↦ Real.sqrt (doobStationaryVec α i)) * doobStochastic A α r *
        diagonal (fun i ↦ (Real.sqrt (doobStationaryVec α i))⁻¹)).IsSymm := by
  rw [diagonal_sqrt_mul_doobStochastic_mul_inv A hα hr]; exact hAs.smul r⁻¹

end DecidableDoob
end FiniteDoob
end Doob

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `Fin 2` witness `[[2, 2], [2, 5]]`: symmetric, strictly positive, primitive, with
integer eigenvalues `6` and `1` and non-uniform Perron eigenvector `(1, 2)`. -/
def symmPrimWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 2 else if j = 0 then 2 else 5

/-- Positive eigenvector `(1, 2)` of `symmPrimWitness` for Perron root `6`. -/
def symmPrimWitnessVec : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2

/-- `symmPrimWitness` is symmetric. -/
theorem isSymm_symmPrimWitness : symmPrimWitness.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [symmPrimWitness]

/-- Every entry of `symmPrimWitness` is strictly positive. -/
theorem symmPrimWitness_pos (i j : Fin 2) : 0 < symmPrimWitness i j := by
  fin_cases i <;> fin_cases j <;> simp [symmPrimWitness]

/-- `symmPrimWitness` is primitive (with exponent `1`). -/
theorem isPrimitive_symmPrimWitness : symmPrimWitness.IsPrimitive :=
  ⟨fun i j ↦ (symmPrimWitness_pos i j).le, 1, Nat.zero_lt_one,
    fun i j ↦ by simpa using symmPrimWitness_pos i j⟩

/-- Eigenvector identity `symmPrimWitness *ᵥ (1, 2) = 6 • (1, 2)`. -/
theorem mulVec_symmPrimWitness :
    symmPrimWitness *ᵥ symmPrimWitnessVec = (6 : ℝ) • symmPrimWitnessVec := by
  ext i; fin_cases i <;>
    simp [symmPrimWitness, symmPrimWitnessVec, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- `perronRoot symmPrimWitness = 6`. -/
theorem perronRoot_symmPrimWitness : perronRoot symmPrimWitness = 6 :=
  perronRoot_eq_of_isIrreducible_mulVec isPrimitive_symmPrimWitness.isIrreducible
    (by norm_num) (fun i ↦ by fin_cases i <;> simp [symmPrimWitnessVec]) mulVec_symmPrimWitness

/-- The Doob Markovization of `symmPrimWitness` is row-stochastic, primitive, non-symmetric, and
has stationary distribution `(1/5, 4/5)`. -/
theorem isStochasticMatrix_doobStochastic_symmPrimWitness :
    IsStochasticMatrix (doobStochastic symmPrimWitness symmPrimWitnessVec 6) ∧
      IsProbDist (doobStationaryVec symmPrimWitnessVec) ∧
      IsStationaryMeasure (doobStochastic symmPrimWitness symmPrimWitnessVec 6)
        (doobStationaryVec symmPrimWitnessVec) ∧
      (doobStochastic symmPrimWitness symmPrimWitnessVec 6).IsPrimitive ∧
      ¬ (doobStochastic symmPrimWitness symmPrimWitnessVec 6).IsSymm := by
  have hα : ∀ i : Fin 2, 0 < symmPrimWitnessVec i := fun i ↦ by
    fin_cases i <;> simp [symmPrimWitnessVec]
  have hα_ne : symmPrimWitnessVec ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp [symmPrimWitnessVec] at this
  refine ⟨isStochasticMatrix_doobStochastic (fun i j ↦ (symmPrimWitness_pos i j).le) hα
      (by norm_num) mulVec_symmPrimWitness, isProbDist_doobStationaryVec hα_ne,
    isStationaryMeasure_doobStochastic_doobStationaryVec isSymm_symmPrimWitness
      (fun i ↦ (hα i).ne') (by norm_num) mulVec_symmPrimWitness,
    isPrimitive_doobStochastic isPrimitive_symmPrimWitness hα (by norm_num), fun hsym ↦ ?_⟩
  have h01 := hsym.apply 0 1
  simp [doobStochastic_apply, symmPrimWitness, symmPrimWitnessVec] at h01; norm_num at h01

/-- Kernel reversibility witness on `Fin 2` via `doobRowStochastic`. -/
theorem isReversible_toKernel_symmPrimWitness :
    let hα : ∀ i : Fin 2, 0 < symmPrimWitnessVec i := fun i ↦ by
      fin_cases i <;> simp [symmPrimWitnessVec]
    let M := doobRowStochastic (fun i j ↦ (symmPrimWitness_pos i j).le) hα
      (by norm_num : (0 : ℝ) < 6) mulVec_symmPrimWitness
    (rowStochastic.toKernel M).IsReversible
      ((isProbDist_doobStationaryVec (α := symmPrimWitnessVec) fun h ↦ by
        have := congrFun h 0; simp [symmPrimWitnessVec] at this).toPMF.toMeasure) :=
  isReversible_toKernel_doobRowStochastic isSymm_symmPrimWitness
    (fun i j ↦ (symmPrimWitness_pos i j).le)
    (fun i ↦ by fin_cases i <;> simp [symmPrimWitnessVec]) (by norm_num) mulVec_symmPrimWitness

/-- Negative symmetry witness `[[1, 2], [1, 1]]`: primitive yet not symmetric. -/
def asymPrimWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1

/-- `asymPrimWitness` is primitive yet not symmetric. -/
theorem not_isSymm_asymPrimWitness : asymPrimWitness.IsPrimitive ∧ ¬ asymPrimWitness.IsSymm := by
  refine ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [asymPrimWitness],
    1, Nat.zero_lt_one,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [asymPrimWitness]⟩, fun h ↦ ?_⟩
  have h01 := h.apply 0 1; simp [asymPrimWitness] at h01

/-- Negative primitivity witness `[[0, 1], [1, 0]]`: symmetric and irreducible, not primitive. -/
def swapWitness : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma swapWitness_sq : swapWitness ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, swapWitness, Fin.sum_univ_two]

/-- `swapWitness` is symmetric and irreducible. -/
theorem isIrreducible_swapWitness : swapWitness.IsSymm ∧ swapWitness.IsIrreducible := by
  have hnn : ∀ i j, 0 ≤ swapWitness i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [swapWitness]
  refine ⟨Matrix.IsSymm.ext_iff.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [swapWitness],
    (isIrreducible_iff_exists_pow_pos hnn).mpr fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact ⟨2, by omega, by rw [swapWitness_sq]; simp⟩
  · exact ⟨1, by omega, by simp [swapWitness, hij]⟩

/-- `swapWitness` is not primitive: every positive power has a zero entry. -/
theorem not_isPrimitive_swapWitness : ¬ swapWitness.IsPrimitive := by
  intro ⟨_, k, _, hpos⟩
  have hpow (m : ℕ) : swapWitness ^ (2 * m) = 1 ∧ swapWitness ^ (2 * m + 1) = swapWitness := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : swapWitness ^ (2 * (m + 1)) = 1 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih.1, one_mul, swapWitness_sq]
      exact ⟨h1, by rw [pow_succ, h1, one_mul]⟩
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h01 := hpos 0 1; rw [(hpow m).1] at h01; simp at h01
  · have h00 := hpos 0 0; rw [(hpow m).2] at h00; simp [swapWitness] at h00

/-- Nonnegativity sharpness witness: `-1 : Matrix (Fin 2) (Fin 2) ℝ` is Hermitian with
`perronRoot (-1) = 1`, while all eigenvalues equal `-1`, so `perronRoot ≠ sup' eigenvalues`. -/
theorem perronRoot_neg_one_fin_two_ne_sup'_eigenvalues :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian),
      perronRoot A ≠ Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr <|
    Matrix.IsSymm.ext_iff.mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨A, hA, ?_⟩
  have hge : 1 ≤ perronRoot A := by
    let v : Fin 2 → ℝ := fun _ ↦ 1
    have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
    have heig : A *ᵥ v = (-1 : ℝ) • v := by ext i; simp [A, v, neg_mulVec, one_mulVec]
    simpa using abs_le_perronRoot_of_mulVec_eq_smul hv0 heig
  have hsup : Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues ≤ -1 :=
    Finset.sup'_le _ _ fun i _ ↦ by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (eigenvectorBasis_ne_zero hA i)
      have hkeq := congrFun (hA.mulVec_eigenvectorBasis i) k
      simp only [A, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hkeq
      exact le_of_eq (mul_right_cancel₀ hk (by linarith))
  linarith

end Witnesses
end Matrix
