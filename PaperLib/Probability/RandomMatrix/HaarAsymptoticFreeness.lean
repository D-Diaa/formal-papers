module

public import PaperLib.Probability.FreeConvolution.Multiplicative
public import PaperLib.Probability.RandomMatrix.UnitaryHaar
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Probability.RandomMatrix.HaarConjugateVariance
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Asymptotic Multiplicative Freeness of Haar-Conjugated Positive Semidefinite Matrices

Voiculescu's asymptotic freeness theorem for Haar-distributed unitary random matrices in its
multiplicative positive-semidefinite spectral-measure form (Voiculescu 1998; Collins 2003;
Collins and Śniady 2006; Mingo and Speicher 2017): when independent Haar unitary matrices
`U_k ∈ U(d_k)` (`d_k → ∞`) conjugate uniformly bounded deterministic positive semidefinite matrices
`D_k` with limiting spectral law `ν` against uniformly bounded positive semidefinite random matrices
`A_k` whose empirical spectral measures converge in probability to `μ`, the empirical spectral
measure of `A_k^{1/2} U_k D_k U_kᴴ A_k^{1/2}` converges in probability to the free multiplicative
convolution `μ ⊠ ν` (`ProbabilityTheory.freeMultConv`).

## Main definitions

None.

## Main results

* `PaperLib.Matrix.isHermitian_of_isStarProjection`,
  `PaperLib.Matrix.posSemidef_of_isStarProjection`,
  `PaperLib.Matrix.cfc_sqrt_of_isStarProjection`,
  `PaperLib.Matrix.norm_toEuclideanCLM_le_one_of_isStarProjection`,
  `PaperLib.Matrix.norm_toEuclideanCLM_unitary_le_one`,
  `PaperLib.Matrix.PosSemidef.conj_mul`, `PaperLib.Matrix.PosSemidef.sqrt_mul_conj`,
  `PaperLib.Matrix.PosSemidef.sqrt_mul_conj_inv`,
  `PaperLib.Matrix.PosSemidef.proj_mul_conj`,
  `PaperLib.Matrix.PosSemidef.proj_mul_conj_inv`,
  `PaperLib.Matrix.spectralMeasure_of_isStarProjection`: matrix, operator-norm, and projection
  spectral-measure lemmas.
* `PaperLib.ProbabilityTheory.haar_conj_tendstoSpectralMeasureInProb_freeMultConv`: unconditional
  theorem for in-probability empirical spectral convergence to `freeMultConv μ ν`, proved via
  unitary Weingarten asymptotics, geodesic triple sums, and second-moment variance decay under
  standard Lean axioms.
* `PaperLib.ProbabilityTheory.haar_inv_conj_tendstoSpectralMeasureInProb_freeMultConv`,
  `PaperLib.ProbabilityTheory.proj_haar_conj_tendstoSpectralMeasureInProb_freeMultConv`,
  `PaperLib.ProbabilityTheory.proj_haar_inv_conj_tendstoSpectralMeasureInProb_freeMultConv`:
  corollaries for inverse-Haar conjugation and star-projection compressions.
* `PaperLib.ProbabilityTheory.haar_conj_one_tendstoSpectralMeasureInProb`,
  `PaperLib.ProbabilityTheory.haar_conj_zero_tendstoSpectralMeasureInProb`,
  `PaperLib.ProbabilityTheory.exists_not_tendstoSpectralMeasureInProb_without_indep`:
  identity/zero base cases and sharpness counterexample dropping `IndepFun`.

## References

* D. Voiculescu, *A strengthened asymptotic freeness result for random matrices with applications to
  free entropy*, Invent. Math. 132 (1998), 189–227.
* B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the
  Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. 2003 (2003), no. 17,
  953–982.
* B. Collins and P. Śniady, *Integration with respect to the Haar measure on unitary, orthogonal
  and symplectic group*, Comm. Math. Phys. 264 (2006), no. 3, 773–795.
* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Inst. Monogr. 35,
  Springer (2017), Chapter 4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal Matrix MatrixOrder NNReal
open PaperLib.Equiv.Perm (ReflectionOrder toReflectionOrder)

namespace PaperLib.Matrix

/-! ### Positive-semidefinite sandwiches, operator-norm bounds, and projection spectral laws -/

section MatrixPrelims

open _root_.Matrix

variable {n : Type*} [Fintype n]

/-- Every star projection `P : Matrix n n ℂ` is Hermitian (`Pᴴ = P`). -/
theorem isHermitian_of_isStarProjection {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    P.IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose]
  exact hP.isSelfAdjoint.star_eq

/-- Every star projection `P : Matrix n n ℂ` is positive semidefinite. -/
theorem posSemidef_of_isStarProjection {P : Matrix n n ℂ}
    (hP : IsStarProjection P) : P.PosSemidef := by
  have h1 : P = Pᴴ * P := by
    rw [(isHermitian_of_isStarProjection hP).eq, hP.isIdempotentElem.eq]
  rw [h1]
  exact posSemidef_conjTranspose_mul_self P

/-- The continuous-functional-calculus square root of a star projection `P : Matrix n n ℂ` equals
`P` itself. -/
theorem cfc_sqrt_of_isStarProjection {P : Matrix n n ℂ}
    (hP : IsStarProjection P) : (let _ := Classical.decEq n; CFC.sqrt P) = P := by
  classical
  have hnn : 0 ≤ P := (posSemidef_of_isStarProjection hP).nonneg
  exact (CFC.sqrt_eq_iff P P hnn hnn).mpr hP.isIdempotentElem.eq

/-- Every star projection `P : Matrix n n ℂ` has Euclidean `ℓ²` operator norm at most `1`. -/
theorem norm_toEuclideanCLM_le_one_of_isStarProjection [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsStarProjection P) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) P‖ ≤ 1 := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanCLM (𝕜 := ℂ) P
  have hstar : star T = T := by
    dsimp only [T]
    rw [← map_star, hP.isSelfAdjoint.star_eq]
  have hidem : T * T = T := by
    dsimp only [T]
    rw [← map_mul, hP.isIdempotentElem.eq]
  have hsq : ‖T‖ = ‖T‖ * ‖T‖ := by
    have h := CStarRing.norm_star_mul_self (x := T)
    rwa [hstar, hidem] at h
  have h01 : ‖T‖ * (‖T‖ - 1) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp h01 with h0 | h1
  · linarith
  · linarith

/-- Every unitary matrix `U : Matrix.unitaryGroup n ℂ` has Euclidean `ℓ²` operator norm at most
`1`. -/
theorem norm_toEuclideanCLM_unitary_le_one [DecidableEq n] (U : Matrix.unitaryGroup n ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix n n ℂ)‖ ≤ 1 := by
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix n n ℂ)
  have hU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.mp U.2
  have hTT : star T * T = 1 := by
    dsimp only [T]
    rw [← map_star, ← map_mul, hU, map_one]
  have hsq : ‖T‖ * ‖T‖ = ‖(1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ := by
    rw [← CStarRing.norm_star_mul_self, hTT]
  have hone : ‖(1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg T]

/-- Conjugating a positive semidefinite matrix `A` as `X * A * Xᴴ` preserves positive
semidefiniteness. -/
theorem PosSemidef.conj_mul {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (X : Matrix n n ℂ) : (X * A * Xᴴ).PosSemidef := by
  classical
  have hh : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hfac : (CFC.sqrt A * Xᴴ)ᴴ * (CFC.sqrt A * Xᴴ) = X * A * Xᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hh.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A) Xᴴ, CFC.sqrt_mul_sqrt_self A hA.nonneg,
      Matrix.mul_assoc]
  rw [← hfac]
  exact posSemidef_conjTranspose_mul_self (CFC.sqrt A * Xᴴ)

/-- For any positive semidefinite matrix `D` and arbitrary complex matrices `M, X : Matrix n n ℂ`,
the Hermitian sandwich `CFC.sqrt M * X * D * Xᴴ * CFC.sqrt M` is positive semidefinite. -/
theorem PosSemidef.sqrt_mul_conj {D : Matrix n n ℂ}
    (hD : D.PosSemidef) (M X : Matrix n n ℂ) :
    let _ := Classical.decEq n
    (CFC.sqrt M * X * D * Xᴴ * CFC.sqrt M).PosSemidef := by
  classical
  have hhM : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have h := PosSemidef.conj_mul (PosSemidef.conj_mul hD X) (CFC.sqrt M)
  rwa [hhM.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h

/-- Inverse-conjugate variant of `PaperLib.Matrix.PosSemidef.sqrt_mul_conj`: for positive
semidefinite `D`, `CFC.sqrt M * Xᴴ * D * X * CFC.sqrt M` is positive semidefinite. -/
theorem PosSemidef.sqrt_mul_conj_inv {D : Matrix n n ℂ}
    (hD : D.PosSemidef) (M X : Matrix n n ℂ) :
    let _ := Classical.decEq n
    (CFC.sqrt M * Xᴴ * D * X * CFC.sqrt M).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using PosSemidef.sqrt_mul_conj hD M Xᴴ

/-- Compressing `X * A * Xᴴ` by a star projection `D` yields a positive semidefinite matrix
`D * X * A * Xᴴ * D`. -/
theorem PosSemidef.proj_mul_conj {D A : Matrix n n ℂ}
    (hD : IsStarProjection D) (hA : A.PosSemidef) (X : Matrix n n ℂ) :
    (D * X * A * Xᴴ * D).PosSemidef := by
  have h := PosSemidef.conj_mul hA (D * X)
  rwa [conjTranspose_mul, (isHermitian_of_isStarProjection hD).eq, ← Matrix.mul_assoc] at h

/-- Inverse-conjugate variant of `PaperLib.Matrix.PosSemidef.proj_mul_conj` for
`D * Xᴴ * A * X * D`. -/
theorem PosSemidef.proj_mul_conj_inv {D A : Matrix n n ℂ}
    (hD : IsStarProjection D) (hA : A.PosSemidef) (X : Matrix n n ℂ) :
    (D * Xᴴ * A * X * D).PosSemidef := by
  simpa only [conjTranspose_conjTranspose] using PosSemidef.proj_mul_conj hD hA Xᴴ

private lemma eigenvalues_zero_or_one_of_isStarProjection [DecidableEq n] {P : Matrix n n ℂ}
    (hP : IsStarProjection P) (i : n) :
    (isHermitian_of_isStarProjection hP).eigenvalues i = 0 ∨
      (isHermitian_of_isStarProjection hP).eigenvalues i = 1 := by
  let hH := isHermitian_of_isStarProjection hP
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ hH.eigenvalues)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : P = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hPU : P * U = U * D := by
    calc
      P * U = (U * D * star U) * U := by conv_lhs => rw [hspec]
      _ = U * D * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = U * D := by rw [hUU, mul_one]
  have hP2U : P * P * U = U * (D * D) := by
    rw [Matrix.mul_assoc, hPU, ← Matrix.mul_assoc, hPU, Matrix.mul_assoc]
  rw [hP.isIdempotentElem.eq] at hP2U
  have hDD : D * D = D := by
    simpa [← Matrix.mul_assoc, hUU] using congrArg (star U * ·) (hP2U.symm.trans hPU)
  have hii := congrArg (fun M : Matrix n n ℂ ↦ M i i) hDD
  simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply] at hii
  have hii_real : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast hii
  have h01 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination hii_real
  exact (mul_eq_zero.mp h01).imp id sub_eq_zero.mp

/-- The empirical spectral measure of any star projection `P : Matrix n n ℂ` on a nonempty finite
index type `n` equals `ProbabilityTheory.bernoulliProjMeasure (P.rank / Fintype.card n)`. -/
theorem spectralMeasure_of_isStarProjection [DecidableEq n] [Nonempty n] {P : Matrix n n ℂ}
    (hP : IsStarProjection P) :
    (P.spectralMeasure (isHermitian_of_isStarProjection hP) : Measure ℝ) =
      bernoulliProjMeasure ((P.rank : ℝ) / Fintype.card n) := by
  let hH := isHermitian_of_isStarProjection hP
  ext s hs
  rw [spectralMeasure_apply P hH hs, bernoulliProjMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
  have hterm : ∀ i : n,
      (s.indicator (1 : ℝ → ℝ≥0∞) (hH.eigenvalues i)) =
        if hH.eigenvalues i ≠ 0 then s.indicator 1 1 else s.indicator 1 0 := fun i ↦ by
    rcases eigenvalues_zero_or_one_of_isStarProjection hP i with h | h <;> simp [h]
  simp_rw [hterm]
  classical
  let S₁ : Finset n := Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0
  let S₀ : Finset n := Finset.univ.filter fun i ↦ ¬ hH.eigenvalues i ≠ 0
  have hcard₁ : S₁.card = P.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hcard_sum : S₁.card + S₀.card = Fintype.card n := by
    dsimp only [S₁, S₀]
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
      Finset.sum_filter_add_sum_filter_not, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one]
  have hcard₀ : S₀.card = Fintype.card n - P.rank := by omega
  have hle : P.rank ≤ Fintype.card n := by omega
  have hsplit : (∑ i : n, if hH.eigenvalues i ≠ 0 then s.indicator (1 : ℝ → ℝ≥0∞) 1
      else s.indicator 1 0) =
      (Fintype.card n - P.rank : ℕ) • s.indicator 1 0 + P.rank • s.indicator 1 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hH.eigenvalues i ≠ 0)]
    have h1 : (∑ i ∈ S₁, if hH.eigenvalues i ≠ 0 then s.indicator (1 : ℝ → ℝ≥0∞) 1
        else s.indicator 1 0) = P.rank • s.indicator 1 1 := by
      have hcongr : (∑ i ∈ S₁, if hH.eigenvalues i ≠ 0 then s.indicator (1 : ℝ → ℝ≥0∞) 1
          else s.indicator 1 0) = ∑ _i ∈ S₁, s.indicator 1 1 :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, hcard₁]
    have h0 : (∑ i ∈ S₀, if hH.eigenvalues i ≠ 0 then s.indicator (1 : ℝ → ℝ≥0∞) 1
        else s.indicator 1 0) = (Fintype.card n - P.rank : ℕ) • s.indicator 1 0 := by
      have hcongr : (∑ i ∈ S₀, if hH.eigenvalues i ≠ 0 then s.indicator (1 : ℝ → ℝ≥0∞) 1
          else s.indicator 1 0) = ∑ _i ∈ S₀, s.indicator 1 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hiz : hH.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [hiz]
      rw [hcongr, Finset.sum_const, hcard₀]
    change (∑ i ∈ S₁, _) + (∑ i ∈ S₀, _) = _
    rw [h1, h0, add_comm]
  rw [hsplit, mul_add, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  have hNpos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp1 : ENNReal.ofReal ((P.rank : ℝ) / Fintype.card n) =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ * (P.rank : ℝ≥0∞) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
      ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hp0 : ENNReal.ofReal (1 - (P.rank : ℝ) / Fintype.card n) =
      ((Fintype.card n : ℕ) : ℝ≥0∞)⁻¹ * ((Fintype.card n - P.rank : ℕ) : ℝ≥0∞) := by
    have hsub : 1 - (P.rank : ℝ) / Fintype.card n =
        (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n - P.rank : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; field_simp [hNpos.ne']
    rw [hsub, ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hp0, hp1]

end MatrixPrelims

end PaperLib.Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Asymptotic multiplicative freeness for Haar unitary conjugates -/

private lemma support_subset_Icc_of_compl_Icc_eq_zero {ν : Measure ℝ} {R : ℝ}
    (hcompl : ν (Set.Icc 0 R)ᶜ = 0) : ν.support ⊆ Set.Icc 0 R := by
  refine support_subset_Icc_of_measure_Ioo_eq_zero ?_ ?_
  · intro a b _ hb
    exact measure_mono_null
      (show Set.Ioo a b ⊆ (Set.Icc 0 R)ᶜ from fun x hx hmem ↦ by linarith [hx.2, hmem.1])
      hcompl
  · intro a b ha _
    exact measure_mono_null
      (show Set.Ioo a b ⊆ (Set.Icc 0 R)ᶜ from fun x hx hmem ↦ by linarith [hx.1, hmem.2])
      hcompl

private lemma isClosed_posSemidef (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} := by
  rw [show {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ x : Fin n → ℂ, {M | 0 ≤ star x ⬝ᵥ M *ᵥ x} by
    ext M; simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun x ↦ ?_)
  have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℂ ↦ star x ⬝ᵥ M *ᵥ x := by
    simp_rw [dotProduct, Matrix.mulVec]; fun_prop
  have hcl : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
    rw [show {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} by
      ext z; simp [Complex.nonneg_iff, eq_comm]]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  exact hcl.preimage hc

private lemma continuous_toEuclideanCLM (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) : Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] _).toAlgEquiv
    |>.toLinearMap.continuous_of_finiteDimensional

private lemma measurableSet_psdBall (n : ℕ) (R : ℝ) :
    MeasurableSet {M : Matrix (Fin n) (Fin n) ℂ |
      M.PosSemidef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ R} := by
  have hcl : IsClosed {M : Matrix (Fin n) (Fin n) ℂ |
      M.PosSemidef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ R} :=
    (isClosed_posSemidef n).inter
      (isClosed_le (continuous_norm.comp (continuous_toEuclideanCLM n)) continuous_const)
  exact hcl.measurableSet

private lemma tendstoInProb_norm_const {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {E : Type*} [NormedAddCommGroup E]
    {c : ℕ → E} {a : E} (hc : Tendsto c atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {_ω | ε ≤ ‖c k - a‖}) atTop (𝓝 0) := by
  intro ε hε
  have hev : ∀ᶠ k in atTop, P k {_ω : Ω k | ε ≤ ‖c k - a‖} = 0 := by
    filter_upwards [Metric.tendsto_nhds.mp hc ε hε] with k hk
    rw [dist_eq_norm] at hk
    have hemp : {_ω : Ω k | ε ≤ ‖c k - a‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hk h
    simp [hemp]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendstoInProb_norm_add {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {E : Type*} [NormedAddCommGroup E]
    {X Y : ∀ k, Ω k → E} {a b : E}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖X k ω - a‖}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖Y k ω - b‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P k {ω | ε ≤ ‖(X k ω + Y k ω) - (a + b)‖}) atTop (𝓝 0) := by
  intro ε hε
  have hsum : Tendsto
      (fun k ↦ P k {ω | ε / 2 ≤ ‖X k ω - a‖} + P k {ω | ε / 2 ≤ ‖Y k ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hsub : {ω : Ω k | ε ≤ ‖(X k ω + Y k ω) - (a + b)‖} ⊆
      {ω : Ω k | ε / 2 ≤ ‖X k ω - a‖} ∪ {ω : Ω k | ε / 2 ≤ ‖Y k ω - b‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    have htri : ‖(X k ω + Y k ω) - (a + b)‖ ≤ ‖X k ω - a‖ + ‖Y k ω - b‖ := by
      rw [show (X k ω + Y k ω) - (a + b) = (X k ω - a) + (Y k ω - b) by abel]
      exact norm_add_le _ _
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInProb_norm_mul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)}
    {X Y : ∀ k, Ω k → ℂ} {a b : ℂ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖X k ω - a‖}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖Y k ω - b‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P k {ω | ε ≤ ‖X k ω * Y k ω - a * b‖}) atTop (𝓝 0) := by
  intro ε hε
  let δ₁ : ℝ := min 1 (ε / (2 * (‖b‖ + 1)))
  let δ₂ : ℝ := ε / (2 * (‖a‖ + 1))
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂ : 0 < δ₂ := by positivity
  have hsum : Tendsto
      (fun k ↦ P k {ω | δ₁ ≤ ‖X k ω - a‖} + P k {ω | δ₂ ≤ ‖Y k ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX δ₁ hδ₁).add (hY δ₂ hδ₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun k ↦ ?_)
  have hsub : {ω : Ω k | ε ≤ ‖X k ω * Y k ω - a * b‖} ⊆
      {ω : Ω k | δ₁ ≤ ‖X k ω - a‖} ∪ {ω : Ω k | δ₂ ≤ ‖Y k ω - b‖} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω
    have hX1 : ‖X k ω - a‖ ≤ 1 := hnot.1.le.trans (min_le_left _ _)
    have hX2 : ‖X k ω - a‖ ≤ ε / (2 * (‖b‖ + 1)) := hnot.1.le.trans (min_le_right _ _)
    have hX_bd : ‖X k ω‖ ≤ ‖a‖ + 1 := by
      calc ‖X k ω‖ = ‖(X k ω - a) + a‖ := by ring_nf
        _ ≤ ‖X k ω - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ 1 + ‖a‖ := by linarith
        _ = ‖a‖ + 1 := add_comm _ _
    have ht1 : ‖X k ω‖ * ‖Y k ω - b‖ < ε / 2 := by
      calc ‖X k ω‖ * ‖Y k ω - b‖
          ≤ (‖a‖ + 1) * ‖Y k ω - b‖ := mul_le_mul_of_nonneg_right hX_bd (norm_nonneg _)
        _ < (‖a‖ + 1) * δ₂ := mul_lt_mul_of_pos_left hnot.2 (by positivity)
        _ = ε / 2 := by dsimp only [δ₂]; field_simp [show ‖a‖ + 1 ≠ 0 by positivity]
    have ht2 : ‖X k ω - a‖ * ‖b‖ ≤ ε / 2 := by
      have hdiv : ‖b‖ / (‖b‖ + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      calc ‖X k ω - a‖ * ‖b‖
          ≤ (ε / (2 * (‖b‖ + 1))) * ‖b‖ := mul_le_mul_of_nonneg_right hX2 (norm_nonneg _)
        _ = (ε / 2) * (‖b‖ / (‖b‖ + 1)) := by field_simp [show ‖b‖ + 1 ≠ 0 by positivity]
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ε / 2 := mul_one _
    have htri : ‖X k ω * Y k ω - a * b‖ ≤ ‖X k ω‖ * ‖Y k ω - b‖ + ‖X k ω - a‖ * ‖b‖ := by
      rw [show X k ω * Y k ω - a * b = X k ω * (Y k ω - b) + (X k ω - a) * b by ring]
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInProb_finsetSum {ι : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (X : ι → ∀ k, Ω k → E) (a : ι → E)
    (hX : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖X i k ω - a i‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P k {ω | ε ≤ ‖∑ i ∈ s, X i k ω - ∑ i ∈ s, a i‖}) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp only [Finset.sum_empty, sub_self, norm_zero]
    have hemp : ∀ k, {_ω : Ω k | ε ≤ (0 : ℝ)} = ∅ := fun k ↦
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε h
    simp only [hemp, measure_empty, tendsto_const_nhds]
  | @insert i s hi ih =>
    intro ε hε
    simp only [Finset.sum_insert hi]
    exact tendstoInProb_norm_add (hX i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)) ε hε

private lemma tendstoInProb_multisetProd {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} (m : Multiset ℕ)
    (X : ℕ → ∀ k, Ω k → ℂ) (a : ℕ → ℂ)
    (hX : ∀ c ∈ m, ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ P k {ω | ε ≤ ‖X c k ω - a c‖}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P k {ω | ε ≤ ‖(m.map fun c ↦ X c k ω).prod - (m.map a).prod‖})
        atTop (𝓝 0) := by
  induction m using Multiset.induction_on with
  | empty =>
    intro ε hε
    simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, norm_zero]
    have hemp : ∀ k, {_ω : Ω k | ε ≤ (0 : ℝ)} = ∅ := fun k ↦
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε h
    simp only [hemp, measure_empty, tendsto_const_nhds]
  | @cons c s ih =>
    intro ε hε
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact tendstoInProb_norm_mul (hX c (Multiset.mem_cons_self c s))
      (ih fun d hd ↦ hX d (Multiset.mem_cons_of_mem hd)) ε hε

/-- **Voiculescu's Asymptotic Multiplicative Freeness for Haar-Conjugated Positive Semidefinite
Matrices.**
(Voiculescu 1998, *Invent. Math.* 132, 189–227; Collins 2003, *Int. Math. Res. Not.* 2003,
no. 17, 953–982; Collins and Śniady 2006, *Commun. Math. Phys.* 264, no. 3, 773–795; Mingo and
Speicher 2017, *Free Probability and Random Matrices*, Springer, Chapter 4.)

Let `(Ω_k, P_k)` be probability spaces, let `d_k → ∞` be positive matrix dimensions, let
`D_k ∈ M_{d_k}(ℂ)` be uniformly operator-norm bounded deterministic positive semidefinite matrices
whose empirical spectral measures converge weakly to a compactly supported probability measure `ν`
on `[0, ∞)`, let `A_k : Ω_k → M_{d_k}(ℂ)` be measurable, almost surely uniformly operator-norm
bounded positive semidefinite random matrices whose empirical spectral measures converge in
probability to a compactly supported probability measure `μ` on `[0, ∞)`, and let
`U_k : Ω_k → U(d_k)` be Haar-distributed unitary random matrices with `A_k` and `U_k` independent
under `P_k` for each `k`. Then the empirical spectral measure of
`A_k^{1/2} U_k D_k U_kᴴ A_k^{1/2}` converges in probability to the free multiplicative convolution
`freeMultConv μ ν`. -/
theorem haar_conj_tendstoSpectralMeasureInProb_freeMultConv
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → ℕ} [∀ k, NeZero (d k)] (hd : Tendsto d atTop atTop)
    {D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ} (hD : ∀ k, (D k).PosSemidef)
    (hD_bdd : ∃ C : ℝ, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D k)‖ ≤ C)
    {ν : ProbabilityMeasure ℝ} (hν : IsCompactNonnegProbMeasure (ν : Measure ℝ))
    (hD_lim : Tendsto (fun k ↦ (D k).spectralMeasure (hD k).isHermitian) atTop (𝓝 ν))
    {A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA_meas : ∀ k, Measurable (A k)) (hA : ∀ k ω, (A k ω).PosSemidef)
    (hA_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂P k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ C)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (hA_lim : TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ)
    {U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ}
    (hU_law : ∀ k, HasLaw (U k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k))
    (hIndep : ∀ k, IndepFun (A k) (U k) (P k)) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
          (PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (ν : Measure ℝ), isProbabilityMeasure_freeMultConv hμ hν⟩ := by
  classical
  obtain ⟨C_D, hCD⟩ := hD_bdd
  obtain ⟨C_A, hCA⟩ := hA_bdd
  let R_D : ℝ := max C_D 0
  let R_A : ℝ := max C_A 0
  have hRD : 0 ≤ R_D := le_max_right _ _
  have hRA : 0 ≤ R_A := le_max_right _ _
  let R : ℝ := R_A * R_D
  have hR : 0 ≤ R := mul_nonneg hRA hRD
  have hD_le : ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D k)‖ ≤ R_D := fun k ↦
    (hCD k).trans (le_max_left _ _)
  have hA_ae : ∀ k, ∀ᵐ ω ∂P k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ R_A := fun k ↦
    (hCA k).mono fun ω hω ↦ hω.trans (le_max_left _ _)
  have hD_supp : ∀ k, ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) (Set.Icc 0 R_D)ᶜ = 0 :=
    fun k ↦ PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef (hD k) hRD
      (hD_le k)
  have hA_supp : ∀ k, ∀ᵐ ω ∂P k,
      ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ) (Set.Icc 0 R_A)ᶜ = 0 := fun k ↦
    (hA_ae k).mono fun ω hω ↦
      PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef (hA k ω) hRA hω
  let Ξ : ∀ k, Ω k → ProbabilityMeasure ℝ := fun k ω ↦
    (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
      (PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω)
        (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian
  have hΞ_supp : ∀ k, ∀ᵐ ω ∂P k, ((Ξ k ω : Measure ℝ) (Set.Icc 0 R)ᶜ) = 0 := fun k ↦
    (hA_ae k).mono fun ω hω ↦
      PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef
        (PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω) _) hR
        (PaperLib.ProbabilityTheory.norm_toEuclideanCLM_sqrt_mul_conj_le (hA k ω) hRA hRD hω
          (hD_le k) (U k ω))
  have hν_compl : (ν : Measure ℝ) (Set.Icc 0 R_D)ᶜ = 0 :=
    PaperLib.ProbabilityTheory.measure_compl_Icc_eq_zero_of_tendsto hRD
      (Filter.Eventually.of_forall hD_supp) hD_lim
  have hμ_compl : (μ : Measure ℝ) (Set.Icc 0 R_A)ᶜ = 0 :=
    PaperLib.ProbabilityTheory.measure_compl_Icc_eq_zero_of_tendstoSpectralMeasureInProb
      (Filter.Eventually.of_forall fun _ ↦ inferInstance) hRA
      (Filter.Eventually.of_forall hA_supp) hA_lim
  have hconv_compl : (freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)) (Set.Icc 0 R)ᶜ = 0 :=
    freeMultConv_compl_Icc_eq_zero hμ hν hRA hRD
      (support_subset_Icc_of_compl_Icc_eq_zero hμ_compl)
      (support_subset_Icc_of_compl_Icc_eq_zero hν_compl)
  refine PaperLib.ProbabilityTheory.tendstoSpectralMeasureInProb_of_tendstoInProb_integral_pow
    hR (Filter.Eventually.of_forall hΞ_supp) hconv_compl fun p ε hε ↦ ?_
  change Tendsto (fun k ↦ P k {ω | ε ≤ |∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) -
    ∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)|}) atTop (𝓝 0)
  by_cases hp : p = 0
  · subst hp
    have : IsProbabilityMeasure (freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)) :=
      isProbabilityMeasure_freeMultConv hμ hν
    have hemp : ∀ k, {ω : Ω k | ε ≤ |∫ x : ℝ, x ^ 0 ∂(Ξ k ω : Measure ℝ) -
        ∫ x : ℝ, x ^ 0 ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)|} = ∅ := fun k ↦ by
      simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self, abs_zero]
      exact Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε h
    simp only [hemp, measure_empty, tendsto_const_nhds]
  let instLFO : LocallyFiniteOrder (ReflectionOrder (Fin p)) :=
    Fintype.toLocallyFiniteOrder
  have hΞ_mom : ∀ k ω,
      ((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ) =
        (d k : ℂ)⁻¹ *
          PaperLib.ProbabilityTheory.altTrace (A k ω) ((U k ω).1 * D k * (U k ω).1ᴴ)
            (finRotate p) := fun k ω ↦ by
    let B := CFC.sqrt (A k ω) * (U k ω).1 * D k * (U k ω).1ᴴ * CFC.sqrt (A k ω)
    have hB_psd : B.PosSemidef :=
      PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω) (U k ω).1
    have horb : TauCeti.orbitCount (finRotate p) = 1 := by
      rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    have hd_ne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d k))
    have hpt : PaperLib.ProbabilityTheory.permTrace B (finRotate p) =
        (d k : ℂ) * ((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ) := by
      have h1 := PaperLib.ProbabilityTheory.permTrace_eq_pow_mul_permProdMoment
        hB_psd.isHermitian (finRotate p)
      rwa [Fintype.card_fin, horb, pow_one,
        PaperLib.ProbabilityTheory.permProdMoment_finRotate _ hp] at h1
    have htr : PaperLib.ProbabilityTheory.altTrace (A k ω) ((U k ω).1 * D k * (U k ω).1ᴴ)
        (finRotate p) = (B ^ p).trace := by
      rw [PaperLib.ProbabilityTheory.altTrace_finRotate _ _ hp,
        ← PaperLib.ProbabilityTheory.trace_sqrt_mul_conj_pow (hA k ω) (U k ω) hp]
    rw [htr, ← PaperLib.ProbabilityTheory.permTrace_finRotate B hp, hpt, ← mul_assoc,
      inv_mul_cancel₀ hd_ne, one_mul]
  have hlim_mom :
      ((∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ) : ℝ) : ℂ) =
        PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
          (ν : Measure ℝ) :=
    (PaperLib.ProbabilityTheory.geodesicTripleSum_finRotate_eq_integral_pow_freeMultConv
      hμ hν p).symm
  have hgeo_lim : ∀ η : ℝ, 0 < η →
      Tendsto (fun k ↦ P k {ω | η ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
        ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
        ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
        PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
          (ν : Measure ℝ)‖}) atTop (𝓝 0) := by
    have hpow_A : ∀ m : ℕ, ∀ η : ℝ, 0 < η →
        Tendsto (fun k ↦ P k {ω | η ≤ ‖((∫ x : ℝ, x ^ m ∂((A k ω).spectralMeasure
          (hA k ω).isHermitian : Measure ℝ) : ℝ) : ℂ) -
          ((∫ x : ℝ, x ^ m ∂(μ : Measure ℝ) : ℝ) : ℂ)‖}) atTop (𝓝 0) := by
      intro m η hη
      have hsub :=
        PaperLib.ProbabilityTheory.tendstoInProb_integral_pow_of_tendstoSpectralMeasureInProb
          hRA (Filter.Eventually.of_forall hA_supp) hμ_compl hA_lim m η hη
      refine hsub.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hpow_D : ∀ m : ℕ, Tendsto (fun k ↦ ((∫ x : ℝ, x ^ m ∂((D k).spectralMeasure
        (hD k).isHermitian : Measure ℝ) : ℝ) : ℂ)) atTop
        (𝓝 ((∫ x : ℝ, x ^ m ∂(ν : Measure ℝ) : ℝ) : ℂ)) := fun m ↦
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (PaperLib.ProbabilityTheory.tendsto_integral_pow_of_tendsto_of_support_subset hRD
          (Filter.Eventually.of_forall hD_supp) hν_compl hD_lim m)
    have hofReal_prod : ∀ m : Multiset ℝ,
        ((m.prod : ℝ) : ℂ) = (m.map fun r : ℝ ↦ (r : ℂ)).prod := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a s ih => simp [ih]
    let F : (Equiv.Perm (Fin p) × Equiv.Perm (Fin p)) × Equiv.Perm (Fin p) → ∀ k, Ω k → ℂ :=
      fun t k ω ↦
        if t.1.1 * t.1.2 * t.2 = finRotate p ∧
            PaperLib.Perm.cayleyLength t.1.1 + PaperLib.Perm.cayleyLength t.1.2 +
              PaperLib.Perm.cayleyLength t.2 = PaperLib.Perm.cayleyLength (finRotate p) then
          ((PaperLib.ProbabilityTheory.permProdMoment
            ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ) t.1.1 : ℝ) : ℂ) *
            IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
              (toReflectionOrder t.1.2) *
            ((PaperLib.ProbabilityTheory.permProdMoment
              ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) t.2 : ℝ) : ℂ)
        else 0
    let G : (Equiv.Perm (Fin p) × Equiv.Perm (Fin p)) × Equiv.Perm (Fin p) → ℂ := fun t ↦
      if t.1.1 * t.1.2 * t.2 = finRotate p ∧
          PaperLib.Perm.cayleyLength t.1.1 + PaperLib.Perm.cayleyLength t.1.2 +
            PaperLib.Perm.cayleyLength t.2 = PaperLib.Perm.cayleyLength (finRotate p) then
        ((PaperLib.ProbabilityTheory.permProdMoment (μ : Measure ℝ) t.1.1 : ℝ) : ℂ) *
          IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
            (toReflectionOrder t.1.2) *
          ((PaperLib.ProbabilityTheory.permProdMoment (ν : Measure ℝ) t.2 : ℝ) : ℂ)
      else 0
    have hF_sum : ∀ k ω,
        PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
          ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
          ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) =
          ∑ t ∈ (Finset.univ : Finset ((Equiv.Perm (Fin p) × Equiv.Perm (Fin p)) ×
            Equiv.Perm (Fin p))), F t k ω := fun k ω ↦ by
      rw [PaperLib.ProbabilityTheory.geodesicTripleSum_def, ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type']
    have hG_sum :
        PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
          (ν : Measure ℝ) =
          ∑ t ∈ (Finset.univ : Finset ((Equiv.Perm (Fin p) × Equiv.Perm (Fin p)) ×
            Equiv.Perm (Fin p))), G t := by
      rw [PaperLib.ProbabilityTheory.geodesicTripleSum_def, ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type']
    have hterm_lim : ∀ t ∈ (Finset.univ : Finset ((Equiv.Perm (Fin p) × Equiv.Perm (Fin p)) ×
        Equiv.Perm (Fin p))), ∀ η : ℝ, 0 < η →
        Tendsto (fun k ↦ P k {ω | η ≤ ‖F t k ω - G t‖}) atTop (𝓝 0) := by
      rintro ⟨⟨π₁, π₂⟩, π₃⟩ _ η hη
      dsimp only [F, G]
      by_cases hc : π₁ * π₂ * π₃ = finRotate p ∧
          PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
            PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength (finRotate p)
      · simp only [hc, and_self, ↓reduceIte]
        have hA_perm : ∀ η : ℝ, 0 < η →
            Tendsto (fun k ↦ P k {ω | η ≤ ‖((PaperLib.ProbabilityTheory.permProdMoment
              ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) -
              ((PaperLib.ProbabilityTheory.permProdMoment (μ : Measure ℝ) π₁ : ℝ) : ℂ)‖})
              atTop (𝓝 0) := by
          have heqA : ∀ k ω, ((PaperLib.ProbabilityTheory.permProdMoment
              ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ) π₁ : ℝ) : ℂ) =
              (π₁.fullCycleType.map fun c ↦ ((∫ x : ℝ, x ^ c ∂((A k ω).spectralMeasure
                (hA k ω).isHermitian : Measure ℝ) : ℝ) : ℂ)).prod := fun k ω ↦ by
            rw [PaperLib.ProbabilityTheory.permProdMoment_def, hofReal_prod, Multiset.map_map]
            rfl
          have heqμ : ((PaperLib.ProbabilityTheory.permProdMoment
              (μ : Measure ℝ) π₁ : ℝ) : ℂ) =
              (π₁.fullCycleType.map fun c ↦ ((∫ x : ℝ, x ^ c ∂(μ : Measure ℝ) : ℝ) : ℂ)).prod := by
            rw [PaperLib.ProbabilityTheory.permProdMoment_def, hofReal_prod, Multiset.map_map]
            rfl
          simp_rw [heqA, heqμ]
          exact tendstoInProb_multisetProd π₁.fullCycleType
            (fun c k ω ↦ ((∫ x : ℝ, x ^ c ∂((A k ω).spectralMeasure
              (hA k ω).isHermitian : Measure ℝ) : ℝ) : ℂ))
            (fun c ↦ ((∫ x : ℝ, x ^ c ∂(μ : Measure ℝ) : ℝ) : ℂ))
            (fun c _ ↦ hpow_A c)
        have hD_perm : Tendsto (fun k ↦ ((PaperLib.ProbabilityTheory.permProdMoment
            ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) π₃ : ℝ) : ℂ)) atTop
            (𝓝 ((PaperLib.ProbabilityTheory.permProdMoment (ν : Measure ℝ) π₃ : ℝ) : ℂ)) := by
          have heqD : ∀ k, ((PaperLib.ProbabilityTheory.permProdMoment
              ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) π₃ : ℝ) : ℂ) =
              (π₃.fullCycleType.map fun c ↦ ((∫ x : ℝ, x ^ c ∂((D k).spectralMeasure
                (hD k).isHermitian : Measure ℝ) : ℝ) : ℂ)).prod := fun k ↦ by
            rw [PaperLib.ProbabilityTheory.permProdMoment_def, hofReal_prod, Multiset.map_map]
            rfl
          have heqν : ((PaperLib.ProbabilityTheory.permProdMoment
              (ν : Measure ℝ) π₃ : ℝ) : ℂ) =
              (π₃.fullCycleType.map fun c ↦ ((∫ x : ℝ, x ^ c ∂(ν : Measure ℝ) : ℝ) : ℂ)).prod := by
            rw [PaperLib.ProbabilityTheory.permProdMoment_def, hofReal_prod, Multiset.map_map]
            rfl
          rw [heqν]
          simp_rw [heqD]
          have hind : ∀ m : Multiset ℕ,
              Tendsto (fun k ↦ (m.map fun c ↦ ((∫ x : ℝ, x ^ c ∂((D k).spectralMeasure
                (hD k).isHermitian : Measure ℝ) : ℝ) : ℂ)).prod) atTop
                (𝓝 (m.map fun c ↦ ((∫ x : ℝ, x ^ c ∂(ν : Measure ℝ) : ℝ) : ℂ)).prod) := by
            intro m
            induction m using Multiset.induction_on with
            | empty => simp
            | @cons c s ih =>
              simp only [Multiset.map_cons, Multiset.prod_cons]
              exact (hpow_D c).mul ih
          exact hind π₃.fullCycleType
        have hmu_const := tendstoInProb_norm_const (P := P) (Ω := Ω) tendsto_const_nhds
          (a := IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
            (toReflectionOrder π₂))
        have hD_inProb := tendstoInProb_norm_const (P := P) (Ω := Ω) hD_perm
        exact tendstoInProb_norm_mul (tendstoInProb_norm_mul hA_perm hmu_const) hD_inProb η hη
      · simp only [hc, ↓reduceIte, sub_zero, norm_zero]
        have hemp : ∀ k, {_ω : Ω k | η ≤ (0 : ℝ)} = ∅ := fun k ↦
          Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hη h
        simp only [hemp, measure_empty, tendsto_const_nhds]
    intro η hη
    simpa only [hF_sum, hG_sum] using tendstoInProb_finsetSum Finset.univ F G hterm_lim η hη
  obtain ⟨N, δ, hδ_lim, hδ_bd⟩ :=
    PaperLib.ProbabilityTheory.exists_uniform_haar_conj_moment_variance_bound p hp
  let C_g : ℝ := ∑ π₁ : Equiv.Perm (Fin p), ∑ π₂ : Equiv.Perm (Fin p), ∑ π₃ : Equiv.Perm (Fin p),
    if π₁ * π₂ * π₃ = finRotate p ∧
        PaperLib.Perm.cayleyLength π₁ + PaperLib.Perm.cayleyLength π₂ +
          PaperLib.Perm.cayleyLength π₃ = PaperLib.Perm.cayleyLength (finRotate p) then
      ‖IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
        (toReflectionOrder π₂)‖
    else 0
  let K : ∀ k, Set (Matrix (Fin (d k)) (Fin (d k)) ℂ) :=
    fun k ↦ {M | M.PosSemidef ∧ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ ≤ R_A}
  let Φ : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ → ℝ :=
    fun k z ↦
      if z.1 ∈ K k then
        ‖(d k : ℂ)⁻¹ *
            PaperLib.ProbabilityTheory.altTrace z.1 (z.2.1 * D k * z.2.1ᴴ) (finRotate p) -
          PaperLib.ProbabilityTheory.altTraceGeodesicApprox (finRotate p) z.1 (D k)‖ ^ 2
      else 0
  have hΦ_nonneg : ∀ k z, 0 ≤ Φ k z := fun k z ↦ by dsimp only [Φ]; split_ifs <;> positivity
  have hΦ_meas : ∀ k, Measurable (Φ k) := fun k ↦ by
    have hM_meas : ∀ a b : Fin (d k),
        Measurable fun z : Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
          z.1 a b := fun a b ↦
      (Continuous.matrix_elem continuous_id a b).measurable.comp measurable_fst
    have hU_meas : ∀ a b : Fin (d k),
        Measurable fun z : Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
          z.2.1 a b := fun a b ↦
      (Continuous.matrix_elem continuous_subtype_val a b).measurable.comp measurable_snd
    have hB_meas : ∀ b c : Fin (d k),
        Measurable fun z : Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
          (z.2.1 * D k * z.2.1ᴴ) b c := fun b c ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        (Finset.measurable_sum Finset.univ fun m _ ↦
          (hU_meas b m).mul measurable_const).mul
            (Complex.continuous_conj.measurable.comp (hU_meas c l))
    have halt_meas : Measurable fun z :
        Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
        PaperLib.ProbabilityTheory.altTrace z.1 (z.2.1 * D k * z.2.1ᴴ) (finRotate p) := by
      simp_rw [PaperLib.ProbabilityTheory.altTrace_def]
      exact Finset.measurable_sum Finset.univ fun a _ ↦
        Finset.measurable_sum Finset.univ fun b _ ↦
          Finset.measurable_prod Finset.univ fun r _ ↦
            (hM_meas (a r) (b r)).mul (hB_meas (b r) (a (finRotate p r)))
    have happrox_meas : Measurable fun z :
        Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
        PaperLib.ProbabilityTheory.altTraceGeodesicApprox (finRotate p) z.1 (D k) :=
      (PaperLib.ProbabilityTheory.continuous_altTraceGeodesicApprox (finRotate p)
        (D k)).measurable.comp measurable_fst
    have hnorm_sq : Measurable fun w : ℂ ↦ ‖w‖ ^ 2 :=
      (continuous_norm.pow 2).measurable
    have hg_meas : Measurable fun z :
        Matrix (Fin (d k)) (Fin (d k)) ℂ × Matrix.unitaryGroup (Fin (d k)) ℂ ↦
        ‖(d k : ℂ)⁻¹ *
            PaperLib.ProbabilityTheory.altTrace z.1 (z.2.1 * D k * z.2.1ᴴ) (finRotate p) -
          PaperLib.ProbabilityTheory.altTraceGeodesicApprox (finRotate p) z.1 (D k)‖ ^ 2 :=
      hnorm_sq.comp ((halt_meas.const_mul _).sub happrox_meas)
    exact Measurable.ite ((measurableSet_psdBall (d k) R_A).preimage measurable_fst)
      hg_meas measurable_const
  have hΦ_bdd : ∀ k z, ‖Φ k z‖ ≤ (R ^ p + C_g * (R_A ^ p * R_D ^ p)) ^ 2 := fun k ⟨M, W⟩ ↦ by
    have hC_nn : 0 ≤ C_g := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    dsimp only [Φ]
    split_ifs with hM
    · rcases hM with ⟨hM_psd, hMA⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      let B := CFC.sqrt M * W.1 * D k * W.1ᴴ * CFC.sqrt M
      have hB_psd : B.PosSemidef :=
        PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) M W.1
      have hB_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ R :=
        PaperLib.ProbabilityTheory.norm_toEuclideanCLM_sqrt_mul_conj_le hM_psd hRA hRD hMA
          (hD_le k) W
      have hB_supp : (B.spectralMeasure hB_psd.isHermitian : Measure ℝ) (Set.Icc 0 R)ᶜ = 0 :=
        PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef hB_psd hR hB_le
      have horb : TauCeti.orbitCount (finRotate p) = 1 := by
        rw [TauCeti.orbitCount_finRotate, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      have hd_ne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d k))
      have hB_eq : (d k : ℂ)⁻¹ *
          PaperLib.ProbabilityTheory.altTrace M (W.1 * D k * W.1ᴴ) (finRotate p) =
          ((PaperLib.ProbabilityTheory.permProdMoment
            (B.spectralMeasure hB_psd.isHermitian : Measure ℝ) (finRotate p) : ℝ) : ℂ) := by
        rw [PaperLib.ProbabilityTheory.altTrace_finRotate _ _ hp,
          ← PaperLib.ProbabilityTheory.trace_sqrt_mul_conj_pow hM_psd W hp,
          ← PaperLib.ProbabilityTheory.permTrace_finRotate B hp,
          PaperLib.ProbabilityTheory.permTrace_eq_pow_mul_permProdMoment hB_psd.isHermitian
            (finRotate p),
          Fintype.card_fin, horb, pow_one, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
      have h1_bd : ‖(d k : ℂ)⁻¹ *
          PaperLib.ProbabilityTheory.altTrace M (W.1 * D k * W.1ᴴ) (finRotate p)‖ ≤ R ^ p := by
        rw [hB_eq, Complex.norm_real, Real.norm_eq_abs]
        simpa only [Fintype.card_fin] using
          PaperLib.ProbabilityTheory.abs_permProdMoment_le hR (ae_iff.mpr hB_supp) (finRotate p)
      have hM_supp : (M.spectralMeasure hM_psd.isHermitian : Measure ℝ) (Set.Icc 0 R_A)ᶜ = 0 :=
        PaperLib.ProbabilityTheory.spectralMeasure_compl_Icc_eq_zero_of_posSemidef hM_psd hRA hMA
      have h2_bd :
          ‖PaperLib.ProbabilityTheory.altTraceGeodesicApprox (finRotate p) M (D k)‖ ≤
            C_g * (R_A ^ p * R_D ^ p) := by
        rw [PaperLib.ProbabilityTheory.altTraceGeodesicApprox_eq_geodesicTripleSum
            (finRotate p) hM_psd.isHermitian (hD k).isHermitian,
          PaperLib.ProbabilityTheory.geodesicTripleSum_def]
        dsimp only [C_g]
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₁ _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₂ _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π₃ _ ↦ ?_)
        split_ifs
        · have ha : ‖((PaperLib.ProbabilityTheory.permProdMoment
              (M.spectralMeasure hM_psd.isHermitian : Measure ℝ) π₁ : ℝ) : ℂ)‖ ≤ R_A ^ p := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            simpa only [Fintype.card_fin] using
              PaperLib.ProbabilityTheory.abs_permProdMoment_le hRA (ae_iff.mpr hM_supp) π₁
          have hdk : ‖((PaperLib.ProbabilityTheory.permProdMoment
              ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) π₃ : ℝ) : ℂ)‖ ≤ R_D ^ p := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            simpa only [Fintype.card_fin] using
              PaperLib.ProbabilityTheory.abs_permProdMoment_le hRD (ae_iff.mpr (hD_supp k)) π₃
          rw [norm_mul, norm_mul]
          calc _ ≤ R_A ^ p * ‖IncidenceAlgebra.mu ℂ (⊥ : ReflectionOrder (Fin p))
                  (toReflectionOrder π₂)‖ * R_D ^ p := by gcongr
            _ = _ := by ring
        · simp
      have hsum_bd : ‖(d k : ℂ)⁻¹ *
          PaperLib.ProbabilityTheory.altTrace M (W.1 * D k * W.1ᴴ) (finRotate p) -
          PaperLib.ProbabilityTheory.altTraceGeodesicApprox (finRotate p) M (D k)‖ ≤
          R ^ p + C_g * (R_A ^ p * R_D ^ p) :=
        (norm_sub_le _ _).trans (add_le_add h1_bd h2_bd)
      exact pow_le_pow_left₀ (norm_nonneg _) hsum_bd 2
    · rw [norm_zero]
      exact sq_nonneg _
  have hvar_inProb :
      Tendsto (fun k ↦ P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)}) atTop (𝓝 0) := by
    let δ' : ℕ → ℝ := fun n ↦ max (δ n) 0
    have hδ'_lim : Tendsto δ' atTop (𝓝 0) := by
      simpa only [max_self] using hδ_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
    have hδ'_d : Tendsto (fun k ↦ δ' (d k)) atTop (𝓝 0) := hδ'_lim.comp hd
    have hbound_ev : ∀ᶠ k in atTop,
        (P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)}).toReal ≤
          (δ' (d k) * (R_A ^ p * R_D ^ p) ^ 2) / (ε / 2) ^ 2 := by
      filter_upwards [hd (Ici_mem_atTop N)] with k hkN
      let μ_A : Measure (Matrix (Fin (d k)) (Fin (d k)) ℂ) := (P k).map (A k)
      let μ_U : Measure (Matrix.unitaryGroup (Fin (d k)) ℂ) := Matrix.unitaryHaarMeasure (Fin (d k))
      have : IsProbabilityMeasure μ_A :=
        ⟨by rw [Measure.map_apply (hA_meas k) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hprod_law : (P k).map (fun ω ↦ (A k ω, U k ω)) = μ_A.prod μ_U := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hA_meas k).aemeasurable
          (hU_law k).aemeasurable).mp (hIndep k), (hU_law k).map_eq]
      have hΦ_int_prod : Integrable (Φ k) (μ_A.prod μ_U) :=
        Integrable.of_bound (hΦ_meas k).aestronglyMeasurable
          ((R ^ p + C_g * (R_A ^ p * R_D ^ p)) ^ 2) (ae_of_all _ (hΦ_bdd k))
      have hΦ_int_P : Integrable (fun ω ↦ Φ k (A k ω, U k ω)) (P k) := by
        have hmap : Integrable (Φ k) ((P k).map (fun ω ↦ (A k ω, U k ω))) := by
          rwa [hprod_law]
        exact (integrable_map_measure (hΦ_meas k).aestronglyMeasurable
          ((hA_meas k).aemeasurable.prodMk (hU_law k).aemeasurable)).mp hmap
      have hint_eq : ∫ ω, Φ k (A k ω, U k ω) ∂P k =
          ∫ M, (∫ W, Φ k (M, W) ∂μ_U) ∂μ_A := by
        rw [← integral_map ((hA_meas k).aemeasurable.prodMk (hU_law k).aemeasurable)
          (hΦ_meas k).aestronglyMeasurable, hprod_law, integral_prod _ hΦ_int_prod]
      have hinner : ∀ M : Matrix (Fin (d k)) (Fin (d k)) ℂ,
          ∫ W, Φ k (M, W) ∂μ_U ≤ δ' (d k) * (R_A ^ p * R_D ^ p) ^ 2 := fun M ↦ by
        by_cases hM : M ∈ K k
        · rcases hM with ⟨hM_psd, hMA⟩
          have hpt : ∀ W : Matrix.unitaryGroup (Fin (d k)) ℂ,
              Φ k (M, W) =
                ‖(d k : ℂ)⁻¹ * ((CFC.sqrt M * W.1 * D k * W.1ᴴ * CFC.sqrt M) ^ p).trace -
                  PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
                    (M.spectralMeasure hM_psd.isHermitian : Measure ℝ)
                    ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ)‖ ^ 2 := fun W ↦ by
            have hM_mem : M ∈ K k := ⟨hM_psd, hMA⟩
            dsimp only [Φ]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hM_mem h,
              PaperLib.ProbabilityTheory.altTrace_finRotate _ _ hp,
              ← PaperLib.ProbabilityTheory.trace_sqrt_mul_conj_pow hM_psd W hp,
              PaperLib.ProbabilityTheory.altTraceGeodesicApprox_eq_geodesicTripleSum
                (finRotate p) hM_psd.isHermitian (hD k).isHermitian]
          simp_rw [hpt]
          exact (hδ_bd (d k) hkN hM_psd (hD k) hRA hRD hMA (hD_le k)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        · have hpt : ∀ W, Φ k (M, W) = 0 := fun W ↦ by
            dsimp only [Φ]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hM
          simp_rw [hpt, integral_zero]
          exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
      have hint_le : ∫ ω, Φ k (A k ω, U k ω) ∂P k ≤ δ' (d k) * (R_A ^ p * R_D ^ p) ^ 2 := by
        rw [hint_eq]
        calc ∫ M, (∫ W, Φ k (M, W) ∂μ_U) ∂μ_A
            ≤ ∫ _M : Matrix (Fin (d k)) (Fin (d k)) ℂ,
                δ' (d k) * (R_A ^ p * R_D ^ p) ^ 2 ∂μ_A :=
              integral_mono hΦ_int_prod.integral_prod_left (integrable_const _) hinner
          _ = δ' (d k) * (R_A ^ p * R_D ^ p) ^ 2 := by
              rw [integral_const, probReal_univ, one_smul]
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ hΦ_nonneg k (A k ω, U k ω)) hΦ_int_P ((ε / 2) ^ 2)
      have hpos : 0 < (ε / 2) ^ 2 := by positivity
      exact (le_div_iff₀' hpos).mpr (hmarkov.trans hint_le)
    have htoReal : Tendsto (fun k ↦ (P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)}).toReal)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hbound_ev
      simpa using (hδ'_d.mul_const ((R_A ^ p * R_D ^ p) ^ 2)).div_const ((ε / 2) ^ 2)
    have hofReal :
        Tendsto (fun k ↦ ENNReal.ofReal
          (P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)}).toReal) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htoReal
    exact hofReal.congr (fun k ↦ ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hcomb : Tendsto (fun k ↦ P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)} +
      P k {ω | ε / 2 ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
        ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
        ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
        PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
          (ν : Measure ℝ)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using hvar_inProb.add (hgeo_lim (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomb
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun k ↦ ?_)
  let S_bad : Set (Ω k) := {ω | ¬ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ R_A}
  have hS_bad : P k S_bad = 0 := ae_iff.mp (hA_ae k)
  have hsub :
      {ω : Ω k | ε ≤ |∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) -
        ∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)|} ⊆
        S_bad ∪ ({ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)} ∪
          {ω | ε / 2 ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
            ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
            ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
            PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
              (ν : Measure ℝ)‖}) := fun ω hω ↦ by
    by_cases hωA : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ R_A
    · right
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hω_mem : A k ω ∈ K k := ⟨hA k ω, hωA⟩
      have hΦ_eq : Φ k (A k ω, U k ω) =
          ‖((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ) -
            PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
              ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
              ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ)‖ ^ 2 := by
        dsimp only [Φ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hω_mem h, hΞ_mom k ω,
          PaperLib.ProbabilityTheory.altTraceGeodesicApprox_eq_geodesicTripleSum (finRotate p)
            (hA k ω).isHermitian (hD k).isHermitian]
      have h1_lt : ‖((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ) -
          PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
            ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
            ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ)‖ < ε / 2 := by
        by_contra hge
        push Not at hge
        have hsq : (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω) := by
          rw [hΦ_eq]
          exact pow_le_pow_left₀ (by positivity) hge 2
        exact not_le_of_gt hnot.1 hsq
      have hdiff_eq :
          |∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) -
              ∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)| =
            ‖((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ) -
              PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
                (ν : Measure ℝ)‖ := by
        rw [← hlim_mom, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        ((∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) : ℝ) : ℂ)
        (PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
          ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
          ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ))
        (PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
          (ν : Measure ℝ))
      rw [← hdiff_eq] at htri
      have hω' : ε ≤ |∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) -
          ∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)| := hω
      linarith [hω', h1_lt, htri, hnot.2]
    · exact Or.inl hωA
  calc
    P k {ω | ε ≤ |∫ x : ℝ, x ^ p ∂(Ξ k ω : Measure ℝ) -
        ∫ x : ℝ, x ^ p ∂freeMultConv (μ : Measure ℝ) (ν : Measure ℝ)|}
        ≤ P k (S_bad ∪ ({ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)} ∪
            {ω | ε / 2 ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
              ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
              ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
              PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
                (ν : Measure ℝ)‖})) := measure_mono hsub
    _ ≤ P k S_bad + P k ({ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)} ∪
          {ω | ε / 2 ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
            ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
            ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
            PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
              (ν : Measure ℝ)‖}) := measure_union_le _ _
    _ ≤ P k {ω | (ε / 2) ^ 2 ≤ Φ k (A k ω, U k ω)} +
          P k {ω | ε / 2 ≤ ‖PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p)
            ((A k ω).spectralMeasure (hA k ω).isHermitian : Measure ℝ)
            ((D k).spectralMeasure (hD k).isHermitian : Measure ℝ) -
            PaperLib.ProbabilityTheory.geodesicTripleSum (finRotate p) (μ : Measure ℝ)
              (ν : Measure ℝ)‖} := by
          rw [hS_bad, zero_add]
          exact measure_union_le _ _

/-! ### Corollaries: inverse-Haar conjugation and projection compressions -/

/-- **Inverse-Haar conjugation corollary**: under the hypotheses of
`haar_conj_tendstoSpectralMeasureInProb_freeMultConv`, replacing `U_k D_k U_kᴴ` by `U_kᴴ D_k U_k`
yields the same limiting free multiplicative convolution `freeMultConv μ ν`. -/
theorem haar_inv_conj_tendstoSpectralMeasureInProb_freeMultConv
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → ℕ} [∀ k, NeZero (d k)] (hd : Tendsto d atTop atTop)
    {D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ} (hD : ∀ k, (D k).PosSemidef)
    (hD_bdd : ∃ C : ℝ, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D k)‖ ≤ C)
    {ν : ProbabilityMeasure ℝ} (hν : IsCompactNonnegProbMeasure (ν : Measure ℝ))
    (hD_lim : Tendsto (fun k ↦ (D k).spectralMeasure (hD k).isHermitian) atTop (𝓝 ν))
    {A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA_meas : ∀ k, Measurable (A k)) (hA : ∀ k ω, (A k ω).PosSemidef)
    (hA_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂P k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ C)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (hA_lim : TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ)
    {U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ}
    (hU_law : ∀ k, HasLaw (U k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k))
    (hIndep : ∀ k, IndepFun (A k) (U k) (P k)) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * D k *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * CFC.sqrt (A k ω)).spectralMeasure
          (PaperLib.Matrix.PosSemidef.sqrt_mul_conj_inv (hD k) (A k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (ν : Measure ℝ),
        isProbabilityMeasure_freeMultConv hμ hν⟩ := by
  let U' : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ := fun k ω ↦ (U k ω)⁻¹
  have hU'_law : ∀ k, HasLaw (U' k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k) := fun k ↦
    Matrix.measurePreserving_inv_unitaryHaarMeasure.fun_comp_hasLaw (hU_law k)
  have hIndep' : ∀ k, IndepFun (A k) (U' k) (P k) := fun k ↦
    (hIndep k).comp measurable_id measurable_inv
  have hmain := haar_conj_tendstoSpectralMeasureInProb_freeMultConv P hd hD hD_bdd hν hD_lim
    hA_meas hA hA_bdd hμ hA_lim hU'_law hIndep'
  refine hmain.congr (Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_)
  have hinv : ((U' k ω : Matrix.unitaryGroup (Fin (d k)) ℂ) : Matrix (Fin (d k)) (Fin (d k)) ℂ) =
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ := rfl
  exact Matrix.spectralMeasure_eq_of_charpoly_eq _ _
    (by simp only [hinv, Matrix.conjTranspose_conjTranspose])

/-- **Projected Haar conjugation (`D_k U_k A_k U_kᴴ D_k`)**: when `D_k` is a deterministic
sequence of star projections whose empirical spectral measures converge to `ν`, the compressed
random matrix `D_k U_k A_k U_kᴴ D_k` has empirical spectral measure converging in probability to
`freeMultConv μ ν`. -/
theorem proj_haar_conj_tendstoSpectralMeasureInProb_freeMultConv
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → ℕ} [∀ k, NeZero (d k)] (hd : Tendsto d atTop atTop)
    {D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ} (hD_proj : ∀ k, IsStarProjection (D k))
    {ν : ProbabilityMeasure ℝ} (hν : IsCompactNonnegProbMeasure (ν : Measure ℝ))
    (hD_lim : Tendsto (fun k ↦ (D k).spectralMeasure
      (PaperLib.Matrix.isHermitian_of_isStarProjection (hD_proj k))) atTop (𝓝 ν))
    {A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA_meas : ∀ k, Measurable (A k)) (hA : ∀ k ω, (A k ω).PosSemidef)
    (hA_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂P k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ C)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (hA_lim : TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ)
    {U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ}
    (hU_law : ∀ k, HasLaw (U k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k))
    (hIndep : ∀ k, IndepFun (A k) (U k) (P k)) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (D k * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * A k ω *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * D k).spectralMeasure
          (PaperLib.Matrix.PosSemidef.proj_mul_conj (hD_proj k) (hA k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (ν : Measure ℝ),
        isProbabilityMeasure_freeMultConv hμ hν⟩ := by
  have hD : ∀ k, (D k).PosSemidef := fun k ↦
    PaperLib.Matrix.posSemidef_of_isStarProjection (hD_proj k)
  have hD_bdd : ∃ C : ℝ, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D k)‖ ≤ C :=
    ⟨1, fun k ↦ PaperLib.Matrix.norm_toEuclideanCLM_le_one_of_isStarProjection (hD_proj k)⟩
  have hmain := haar_inv_conj_tendstoSpectralMeasureInProb_freeMultConv P hd hD hD_bdd hν hD_lim
    hA_meas hA hA_bdd hμ hA_lim hU_law hIndep
  refine hmain.congr (Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_)
  set W : Matrix (Fin (d k)) (Fin (d k)) ℂ := (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)
  set S : Matrix (Fin (d k)) (Fin (d k)) ℂ := CFC.sqrt (A k ω)
  let Z : Matrix (Fin (d k)) (Fin (d k)) ℂ := D k * W * S
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A k ω))).isHermitian
  have hSS : S * S = A k ω := CFC.sqrt_mul_sqrt_self (A k ω) (hA k ω).nonneg
  have hD_herm : (D k)ᴴ = D k := (PaperLib.Matrix.isHermitian_of_isStarProjection (hD_proj k)).eq
  have hDD : D k * D k = D k := (hD_proj k).isIdempotentElem.eq
  have hZZ1 : Zᴴ * Z = S * Wᴴ * D k * W * S := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hD_herm]
    calc
      S * (Wᴴ * D k) * (D k * W * S)
        = S * Wᴴ * (D k * D k) * W * S := by simp only [Matrix.mul_assoc]
      _ = S * Wᴴ * D k * W * S := by rw [hDD]
  have hZZ2 : Z * Zᴴ = D k * W * A k ω * Wᴴ * D k := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS_herm.eq, hD_herm]
    calc
      D k * W * S * (S * (Wᴴ * D k))
        = D k * W * (S * S) * Wᴴ * D k := by simp only [Matrix.mul_assoc]
      _ = D k * W * A k ω * Wᴴ * D k := by rw [hSS]
  apply Subtype.ext
  have hgram := Matrix.spectralMeasure_conjTranspose_mul_self Z le_rfl
  have hcard_pos : (Fintype.card (Fin (d k)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ENNReal.div_self hcard_pos (ENNReal.natCast_ne_top _), one_smul, tsub_self, zero_smul,
    add_zero] at hgram
  have h1 : ((S * Wᴴ * D k * W * S).spectralMeasure
      (PaperLib.Matrix.PosSemidef.sqrt_mul_conj_inv (hD k) (A k ω) W).isHermitian :
        Measure ℝ) =
      ((Zᴴ * Z).spectralMeasure (Matrix.isHermitian_conjTranspose_mul_self Z) : Measure ℝ) :=
    congrArg Subtype.val (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (by rw [hZZ1]))
  have h2 : ((Z * Zᴴ).spectralMeasure (Matrix.isHermitian_mul_conjTranspose_self Z) : Measure ℝ) =
      ((D k * W * A k ω * Wᴴ * D k).spectralMeasure
        (PaperLib.Matrix.PosSemidef.proj_mul_conj (hD_proj k) (hA k ω) W).isHermitian :
          Measure ℝ) :=
    congrArg Subtype.val (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (by rw [hZZ2]))
  exact h1.trans (hgram.trans h2)

/-- **Projected inverse-Haar conjugation (`D_k U_kᴴ A_k U_k D_k`)**: counterpart of
`proj_haar_conj_tendstoSpectralMeasureInProb_freeMultConv` for `U_kᴴ A_k U_k`. -/
theorem proj_haar_inv_conj_tendstoSpectralMeasureInProb_freeMultConv
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → ℕ} [∀ k, NeZero (d k)] (hd : Tendsto d atTop atTop)
    {D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ} (hD_proj : ∀ k, IsStarProjection (D k))
    {ν : ProbabilityMeasure ℝ} (hν : IsCompactNonnegProbMeasure (ν : Measure ℝ))
    (hD_lim : Tendsto (fun k ↦ (D k).spectralMeasure
      (PaperLib.Matrix.isHermitian_of_isStarProjection (hD_proj k))) atTop (𝓝 ν))
    {A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ}
    (hA_meas : ∀ k, Measurable (A k)) (hA : ∀ k ω, (A k ω).PosSemidef)
    (hA_bdd : ∃ C : ℝ, ∀ k, ∀ᵐ ω ∂P k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ C)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (hA_lim : TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ)
    {U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ}
    (hU_law : ∀ k, HasLaw (U k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k))
    (hIndep : ∀ k, IndepFun (A k) (U k) (P k)) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (D k * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * A k ω *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k).spectralMeasure
          (PaperLib.Matrix.PosSemidef.proj_mul_conj_inv (hD_proj k) (hA k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (ν : Measure ℝ),
        isProbabilityMeasure_freeMultConv hμ hν⟩ := by
  let U' : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ := fun k ω ↦ (U k ω)⁻¹
  have hU'_law : ∀ k, HasLaw (U' k) (Matrix.unitaryHaarMeasure (Fin (d k))) (P k) := fun k ↦
    Matrix.measurePreserving_inv_unitaryHaarMeasure.fun_comp_hasLaw (hU_law k)
  have hIndep' : ∀ k, IndepFun (A k) (U' k) (P k) := fun k ↦
    (hIndep k).comp measurable_id measurable_inv
  have hmain := proj_haar_conj_tendstoSpectralMeasureInProb_freeMultConv P hd hD_proj hν hD_lim
    hA_meas hA hA_bdd hμ hA_lim hU'_law hIndep'
  refine hmain.congr (Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_)
  have hinv : ((U' k ω : Matrix.unitaryGroup (Fin (d k)) ℂ) : Matrix (Fin (d k)) (Fin (d k)) ℂ) =
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ := rfl
  exact Matrix.spectralMeasure_eq_of_charpoly_eq _ _
    (by simp only [hinv, Matrix.conjTranspose_conjTranspose])

/-! ### Base cases and hypothesis-sharpness counterexample -/

/-- **Identity base case (`D_k = 1`, `ν = δ_1`)**: for `D_k = 1` and ANY unitary family `U_k`
(even without Haar law, independence, norm bounds, or `d_k → ∞`), the empirical spectral measure of
`A_k^{1/2} U_k 1 U_kᴴ A_k^{1/2}` converges in probability to
`freeMultConv μ (Measure.dirac 1) = μ`. -/
theorem haar_conj_one_tendstoSpectralMeasureInProb
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    {d : ℕ → ℕ} [∀ k, NeZero (d k)]
    {A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ} (hA : ∀ k ω, (A k ω).PosSemidef)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (hA_lim : TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ)
    (U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * 1 *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
          (PaperLib.Matrix.PosSemidef.sqrt_mul_conj Matrix.PosSemidef.one (A k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (Measure.dirac 1),
        isProbabilityMeasure_freeMultConv hμ isCompactNonnegProbMeasure_dirac_one⟩ := by
  have hlim_eq : (⟨freeMultConv (μ : Measure ℝ) (Measure.dirac 1),
      isProbabilityMeasure_freeMultConv hμ isCompactNonnegProbMeasure_dirac_one⟩ :
        ProbabilityMeasure ℝ) = μ :=
    Subtype.ext (freeMultConv_dirac_one hμ)
  rw [hlim_eq]
  refine hA_lim.congr (Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_)
  have hUU : (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) *
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U k ω).2
  have hmat : CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * 1 *
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω) = A k ω := by
    rw [mul_one, Matrix.mul_assoc (CFC.sqrt (A k ω)), hUU, mul_one,
      CFC.sqrt_mul_sqrt_self (A k ω) (hA k ω).nonneg]
  exact (Matrix.spectralMeasure_eq_of_charpoly_eq _ _ (by rw [hmat])).symm

/-- **Unconditional zero base case (`D_k = 0`, `ν = δ_0`)**: proved strictly under standard Lean
axioms, when `D_k = 0` on probability spaces `(Ω_k, P_k)`, the empirical spectral measure of
`A_k^{1/2} U_k 0 U_kᴴ A_k^{1/2}` is identically `δ_0 = freeMultConv μ (Measure.dirac 0)`. -/
theorem haar_conj_zero_tendstoSpectralMeasureInProb
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {d : ℕ → ℕ} [∀ k, NeZero (d k)]
    (A : ∀ k, Ω k → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    {μ : ProbabilityMeasure ℝ} (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
    (U : ∀ k, Ω k → Matrix.unitaryGroup (Fin (d k)) ℂ) :
    TendstoSpectralMeasureInProb atTop P
      (fun k ω ↦
        (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * 0 *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
          (PaperLib.Matrix.PosSemidef.sqrt_mul_conj Matrix.PosSemidef.zero (A k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      ⟨freeMultConv (μ : Measure ℝ) (Measure.dirac 0),
        isProbabilityMeasure_freeMultConv hμ (isCompactNonnegProbMeasure_dirac le_rfl)⟩ := by
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hlim_eq : (⟨freeMultConv (μ : Measure ℝ) (Measure.dirac 0),
      isProbabilityMeasure_freeMultConv hμ (isCompactNonnegProbMeasure_dirac le_rfl)⟩ :
        ProbabilityMeasure ℝ) = δ₀ :=
    Subtype.ext (freeMultConv_dirac_zero hμ)
  rw [hlim_eq]
  have hconst : TendstoSpectralMeasureInProb atTop P (fun _ _ ↦ δ₀) δ₀ :=
    (tendstoSpectralMeasureInProb_const P (fun _ ↦ δ₀) δ₀).mpr tendsto_const_nhds
  refine hconst.congr (Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun ω ↦ ?_)
  apply Subtype.ext
  have hzero_mat : CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * 0 *
      (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω) = 0 := by simp
  have hsp0 : ((0 : Matrix (Fin (d k)) (Fin (d k)) ℂ).spectralMeasure
      Matrix.isHermitian_zero : Measure ℝ) = Measure.dirac 0 := by
    simpa [bernoulliProjMeasure_def] using
      PaperLib.Matrix.spectralMeasure_of_isStarProjection
        (IsStarProjection.zero (Matrix (Fin (d k)) (Fin (d k)) ℂ))
  have hcongr := congrArg Subtype.val
    (Matrix.spectralMeasure_eq_of_charpoly_eq
      ((PaperLib.Matrix.PosSemidef.sqrt_mul_conj Matrix.PosSemidef.zero (A k ω)
        (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
      Matrix.isHermitian_zero (by rw [hzero_mat]))
  exact hsp0.symm.trans hcongr.symm

private def halfRankProj (k : ℕ) : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℂ :=
  Matrix.diagonal fun i : Fin (2 * (k + 1)) ↦ if i.1 < k + 1 then 1 else 0

private lemma isStarProjection_halfRankProj (k : ℕ) : IsStarProjection (halfRankProj k) := by
  refine ⟨?_, ?_⟩
  · simp only [halfRankProj, IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i.1 < k + 1 <;> simp [hi]
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [halfRankProj]
    · simp [halfRankProj, Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma isStarProjection_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) (U : Matrix.unitaryGroup n ℂ) :
    IsStarProjection ((U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ) := by
  have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hPstar : Pᴴ = P := (PaperLib.Matrix.isHermitian_of_isStarProjection hP).eq
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    calc
      (U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ *
          ((U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * P *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) * P * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (P * P) * (U : Matrix n n ℂ)ᴴ := by
          simp only [hUU, mul_one, Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ := by
          rw [hP.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    simp [Matrix.conjTranspose_mul, hPstar, Matrix.mul_assoc]

private lemma trace_eq_rank_of_isStarProjection' {n : Type*} [Fintype n]
    {P : Matrix n n ℂ} (hP : IsStarProjection P) : P.trace = (P.rank : ℂ) := by
  classical
  let hH := PaperLib.Matrix.isHermitian_of_isStarProjection hP
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs]
  have hsum : (∑ i : n, (hH.eigenvalues i : ℂ)) =
      ∑ i : n, if hH.eigenvalues i ≠ 0 then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases PaperLib.Matrix.eigenvalues_zero_or_one_of_isStarProjection hP i with h | h <;>
        simp [h]
  change (∑ i : n, (hH.eigenvalues i : ℂ)) = _
  rw [hsum, Finset.sum_boole]; congr 1; rw [Fintype.card_subtype]

private lemma rank_halfRankProj (k : ℕ) : (halfRankProj k).rank = k + 1 := by
  have htr1 : (halfRankProj k).trace = ((halfRankProj k).rank : ℂ) :=
    trace_eq_rank_of_isStarProjection' (isStarProjection_halfRankProj k)
  have htr2 : (halfRankProj k).trace = ((k + 1 : ℕ) : ℂ) := by
    simp only [halfRankProj, Matrix.trace_diagonal, Finset.sum_boole]
    congr 1
    let emb : Fin (k + 1) ↪ Fin (2 * (k + 1)) :=
      ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hfilter : (Finset.univ.filter fun i : Fin (2 * (k + 1)) ↦ i.1 < k + 1) =
        Finset.univ.map emb := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact Nat.cast_injective (htr1.symm.trans htr2)

/-- **Sharpness of the independence hypothesis `IndepFun` (proved under standard Lean axioms)**:
there exist dimensions `d_k = 2 (k + 1) → ∞`, deterministic projections `D_k`, measurable bounded
positive semidefinite random matrices `A_k`, and Haar-distributed unitary matrices `U_k` on
`Matrix.unitaryHaarMeasure (Fin (d_k))` satisfying ALL hypotheses of
`haar_conj_tendstoSpectralMeasureInProb_freeMultConv` *except* `IndepFun (A_k) (U_k)`, for which
the empirical spectral measure of `A_k^{1/2} U_k D_k U_kᴴ A_k^{1/2}` fails to converge in
probability to `freeMultConv μ ν`. -/
theorem exists_not_tendstoSpectralMeasureInProb_without_indep :
    ∃ (d : ℕ → ℕ) (_ : ∀ k, NeZero (d k))
      (D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) (hD : ∀ k, (D k).PosSemidef)
      (ν : ProbabilityMeasure ℝ) (hν : IsCompactNonnegProbMeasure (ν : Measure ℝ))
      (A : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ → Matrix (Fin (d k)) (Fin (d k)) ℂ)
      (hA : ∀ k ω, (A k ω).PosSemidef)
      (μ : ProbabilityMeasure ℝ) (hμ : IsCompactNonnegProbMeasure (μ : Measure ℝ))
      (U : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ → Matrix.unitaryGroup (Fin (d k)) ℂ),
      Tendsto d atTop atTop ∧
      (∃ C : ℝ, ∀ k, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D k)‖ ≤ C) ∧
      Tendsto (fun k ↦ (D k).spectralMeasure (hD k).isHermitian) atTop (𝓝 ν) ∧
      (∀ k, Measurable (A k)) ∧
      (∃ C : ℝ, ∀ k, ∀ᵐ ω ∂Matrix.unitaryHaarMeasure (Fin (d k)),
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A k ω)‖ ≤ C) ∧
      TendstoSpectralMeasureInProb atTop (fun k ↦ Matrix.unitaryHaarMeasure (Fin (d k)))
        (fun k ω ↦ (A k ω).spectralMeasure (hA k ω).isHermitian) μ ∧
      (∀ k, HasLaw (U k) (Matrix.unitaryHaarMeasure (Fin (d k)))
        (Matrix.unitaryHaarMeasure (Fin (d k)))) ∧
      ¬ TendstoSpectralMeasureInProb atTop (fun k ↦ Matrix.unitaryHaarMeasure (Fin (d k)))
          (fun k ω ↦
            (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
              (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
              (PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω)
                (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian)
          ⟨freeMultConv (μ : Measure ℝ) (ν : Measure ℝ),
            isProbabilityMeasure_freeMultConv hμ hν⟩ := by
  let d : ℕ → ℕ := fun k ↦ 2 * (k + 1)
  have hd_ne : ∀ k, NeZero (d k) := fun k ↦ ⟨by dsimp [d]; omega⟩
  let D : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ := halfRankProj
  have hD_proj : ∀ k, IsStarProjection (D k) := isStarProjection_halfRankProj
  have hD : ∀ k, (D k).PosSemidef := fun k ↦
    PaperLib.Matrix.posSemidef_of_isStarProjection (hD_proj k)
  have hbern_cnp : IsCompactNonnegProbMeasure (bernoulliProjMeasure (1 / 2)) :=
    (isCompactNonnegProbMeasure_bernoulliProjMeasure (by norm_num) (by norm_num)).1
  let ν : ProbabilityMeasure ℝ := ⟨bernoulliProjMeasure (1 / 2), hbern_cnp.isProbabilityMeasure⟩
  let A : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ → Matrix (Fin (d k)) (Fin (d k)) ℂ :=
    fun k ω ↦ (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
      (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ
  have hA_proj : ∀ k ω, IsStarProjection (A k ω) :=
    fun k ω ↦ isStarProjection_unitary_conj (hD_proj k) ω
  have hA : ∀ k ω, (A k ω).PosSemidef :=
    fun k ω ↦ PaperLib.Matrix.posSemidef_of_isStarProjection (hA_proj k ω)
  let U : ∀ k, Matrix.unitaryGroup (Fin (d k)) ℂ → Matrix.unitaryGroup (Fin (d k)) ℂ :=
    fun _ ↦ id
  have hD_sp : ∀ k, (D k).spectralMeasure (hD k).isHermitian = ν := fun k ↦ by
    apply Subtype.ext
    have hsp := PaperLib.Matrix.spectralMeasure_of_isStarProjection (hD_proj k)
    have hr : ((D k).rank : ℝ) / Fintype.card (Fin (d k)) = 1 / 2 := by
      rw [rank_halfRankProj k, Fintype.card_fin]
      dsimp only [d]; push_cast
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    exact hsp.trans (by rw [hr])
  have hA_sp : ∀ k ω, (A k ω).spectralMeasure (hA k ω).isHermitian = ν := fun k ω ↦ by
    apply Subtype.ext
    have hsp := PaperLib.Matrix.spectralMeasure_of_isStarProjection (hA_proj k ω)
    have hrank : (A k ω).rank = k + 1 := by
      have htrA := trace_eq_rank_of_isStarProjection' (hA_proj k ω)
      have hUU : (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ *
          (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp ω.2
      have htrD : (A k ω).trace = (D k).trace := by
        dsimp only [A]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]
      rw [htrD, trace_eq_rank_of_isStarProjection' (hD_proj k), rank_halfRankProj k] at htrA
      exact Nat.cast_injective htrA.symm
    have hr : ((A k ω).rank : ℝ) / Fintype.card (Fin (d k)) = 1 / 2 := by
      rw [hrank, Fintype.card_fin]
      dsimp only [d]; push_cast
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    exact hsp.trans (by rw [hr])
  refine ⟨d, hd_ne, D, hD, ν, hbern_cnp, A, hA, ν, hbern_cnp, U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by dsimp [d]; omega⟩
  · exact ⟨1, fun k ↦ PaperLib.Matrix.norm_toEuclideanCLM_le_one_of_isStarProjection (hD_proj k)⟩
  · simp_rw [hD_sp]; exact tendsto_const_nhds
  · intro k
    exact ((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.matrix_conjTranspose).measurable
  · exact ⟨1, fun k ↦ ae_of_all _ fun ω ↦
      PaperLib.Matrix.norm_toEuclideanCLM_le_one_of_isStarProjection (hA_proj k ω)⟩
  · simp_rw [hA_sp]
    exact (tendstoSpectralMeasureInProb_const _ (fun _ ↦ ν) ν).mpr tendsto_const_nhds
  · intro k; exact HasLaw.id
  · intro hbad
    have hprod_eq : ∀ k ω,
        CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω) = A k ω := fun k ω ↦ by
      rw [PaperLib.Matrix.cfc_sqrt_of_isStarProjection (hA_proj k ω)]
      dsimp only [U, id]
      have h1 : A k ω * (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
          (ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ = A k ω * A k ω := by
        dsimp only [A]; simp only [Matrix.mul_assoc]
      rw [h1, (hA_proj k ω).isIdempotentElem.eq, (hA_proj k ω).isIdempotentElem.eq]
    have hconst_sp : ∀ k ω,
        (CFC.sqrt (A k ω) * (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ) * D k *
          (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)ᴴ * CFC.sqrt (A k ω)).spectralMeasure
          (PaperLib.Matrix.PosSemidef.sqrt_mul_conj (hD k) (A k ω)
            (U k ω : Matrix (Fin (d k)) (Fin (d k)) ℂ)).isHermitian = ν := fun k ω ↦ by
      rw [Matrix.spectralMeasure_eq_of_charpoly_eq _ (hA k ω).isHermitian (by rw [hprod_eq k ω])]
      exact hA_sp k ω
    simp_rw [hconst_sp] at hbad
    have htend := (tendstoSpectralMeasureInProb_const _ (fun _ ↦ ν)
      ⟨freeMultConv (ν : Measure ℝ) (ν : Measure ℝ),
        isProbabilityMeasure_freeMultConv hbern_cnp hbern_cnp⟩).mp hbad
    have heq_prob : ν = ⟨freeMultConv (ν : Measure ℝ) (ν : Measure ℝ),
        isProbabilityMeasure_freeMultConv hbern_cnp hbern_cnp⟩ :=
      tendsto_nhds_unique tendsto_const_nhds htend
    have heq_meas : bernoulliProjMeasure (1 / 2) =
        freeMultConv (bernoulliProjMeasure (1 / 2)) (bernoulliProjMeasure (1 / 2)) :=
      congrArg Subtype.val heq_prob
    have hint := congrArg (fun m : Measure ℝ ↦ ∫ x : ℝ, x ∂m) heq_meas
    rw [integral_id_freeMultConv hbern_cnp hbern_cnp,
      integral_id_bernoulliProjMeasure (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hint
    norm_num at hint

end PaperLib.ProbabilityTheory
