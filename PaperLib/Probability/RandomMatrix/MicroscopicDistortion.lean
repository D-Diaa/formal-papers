/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicUndercrowding
public import PaperLib.Probability.RandomMatrix.OvercrowdingTail

/-!
# Unconditional Microscopic Spectral Distortion Moment Theorem

Unifying `PaperLib.Probability.RandomMatrix.MicroscopicUndercrowding` (unconditional dyadic
backward-induction undercrowding, unconditional bulk inverse-singular-value $p$-th moments, and
overcrowding-parameterized spectral distortion bounds) with
`PaperLib.Probability.RandomMatrix.OvercrowdingTail` (unconditional no-gaps delocalization
singular-value overcrowding tails), this module proves under standard Lean axioms:

1. **Unconditional spectral distortion $p$-th moment bound**
   (`ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le_uncond`):
   for every $B > 0$ and $p > 0$, there exists $C_p > 0$ (depending only on $B$ and $p$,
   independent of $n$) such that for every $A \sim \mathrm{Sym}_n(\mu)$ with $\mu \in \Gamma_B$,
   $(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$ is integrable and
   $\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p] \le C_p$.
2. **Deterministic invertible lower bound and `[Nontrivial]` witnesses**:
   * `Matrix.log_two_le_spectralDistortionNorm_inv_div`:
     $\log 2 \le \|M^{-1}\|_\ast / \sigma_0(M^{-1})$ for every invertible $n \times n$ real matrix
     ($n \ge 1$).
   * `ProbabilityTheory.rademacher_symm_distortion_moment_witness` and
     `ProbabilityTheory.gaussian_symm_distortion_moment_witness`: active `[Nontrivial]` Rademacher
     and Gaussian product-measure witnesses (including strict positive expectation lower bound
     $0 < (\log 2)^p \le \mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p]$).
   * `ProbabilityTheory.zero_entry_law_distortion_zero`: Dirac-at-zero sharpness witness showing
     collapse of the spectral distortion ratio when unit variance fails.

## Main declarations

* `ProbabilityTheory.HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le_uncond`
* `Matrix.log_two_le_spectralDistortionNorm_inv_div`
* `ProbabilityTheory.rademacher_symm_distortion_moment_witness`
* `ProbabilityTheory.gaussian_symm_distortion_moment_witness`
* `ProbabilityTheory.zero_entry_law_distortion_zero`
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace Matrix

/-- For every invertible $n \times n$ real matrix $M$ with $n \ge 1$, the normalized inverse
spectral distortion satisfies $\log 2 \le \|M^{-1}\|_\ast / \sigma_0(M^{-1})$. -/
theorem log_two_le_spectralDistortionNorm_inv_div {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    Real.log 2 ≤ M⁻¹.spectralDistortionNorm / (M⁻¹).toEuclideanLin.singularValues 0 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hpos : 0 < (M⁻¹).toEuclideanLin.singularValues 0 := by
    let i₀ : Fin n := ⟨0, hn⟩
    rw [show (0 : ℕ) = (i₀ : ℕ) from rfl, Matrix.singularValues_inv_apply hM i₀, inv_pos]
    refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp (fun x y hxy ↦ ?_)
      (i₀.rev : ℕ) (by rw [finrank_euclideanSpace_fin]; exact i₀.rev.isLt)
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ M⁻¹ *ᵥ v.ofLp) hxy
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hm
    exact WithLp.ofLp_injective 2 hm
  exact (le_div_iff₀ hpos).mpr (Matrix.log_two_mul_singularValues_zero_le_spectralDistortionNorm
    hn M⁻¹)

end Matrix

namespace ProbabilityTheory

open MeasureTheory TauCeti.Probability

/-- **Unconditional spectral distortion $p$-th moment bound**: for every $B > 0$ and $p > 0$,
there exists $C_p > 0$ (depending only on $B$ and $p$, independent of $n$) such that for every
$A \sim \mathrm{Sym}_n(\mu)$ with $\mu \in \Gamma_B$,
$(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$ is integrable and
$\mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p] \le C_p$. -/
theorem HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le_uncond {B p : ℝ}
    (hB : 0 < B) (hp : 0 < p) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
      {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      Integrable (fun ω ↦ ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p) P ∧
      ∫ ω, ((A ω)⁻¹.spectralDistortionNorm /
        ((A ω)⁻¹).toEuclideanLin.singularValues 0) ^ p ∂P ≤ C_p := by
  obtain ⟨C_ov, hC_ov, c_ov, hc_ov, hov⟩ := HasSymmEntryLaw.measureReal_singularValues_sub_le_uncond
    hB
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le
    (B := B) hp hC_ov hC_ov hc_ov
  exact ⟨C_p, hC_p, fun hA hμ ↦ hbd hA hμ fun _ hk1 hkn ↦ hov hA hμ hk1 hkn⟩

/-- Active `[Nontrivial]` Rademacher product-space witness (`B = 1`) for the unconditional spectral
distortion moment theorem across all dimensions $n$, together with strict positive expectation lower
bound $0 < (\log 2)^p \le \mathbb{E}[(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p]$ at $n = 1$. -/
theorem rademacher_symm_distortion_moment_witness {p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0,
      (∀ n : ℕ,
        let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ rademacherMeasure
        Integrable (fun u ↦ (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
          ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p)) P ∧
        ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
          ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P ≤ C_p) ∧
      (let UT := {ij : Fin 1 × Fin 1 // ij.1 ≤ ij.2}
       let P := Measure.pi fun _ : UT ↦ rademacherMeasure
       Nontrivial (UT → ℝ) ∧ 0 < (Real.log 2) ^ p ∧
         (Real.log 2) ^ p ≤ ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
           ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P) := by
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le_uncond
    (B := 1) one_pos hp
  refine ⟨C_p, hC_p, fun n ↦ hbd (hasSymmEntryLaw_symmMatrixOfUpperTri_pi rademacherMeasure)
    isSubgaussianUnitVar_rademacherMeasure, ?_⟩
  let UT := {ij : Fin 1 × Fin 1 // ij.1 ≤ ij.2}
  let P : Measure (UT → ℝ) := Measure.pi fun _ : UT ↦ rademacherMeasure
  have hnt : Nontrivial (UT → ℝ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    zero_ne_one (congrFun h ⟨(0, 0), le_rfl⟩)⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA1 := hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := 1) rademacherMeasure
  have hint1 := (hbd hA1 isSubgaussianUnitVar_rademacherMeasure).1
  have hae : ∀ᵐ u ∂P, (Real.log 2) ^ p ≤ (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
      ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hA1.hasLaw 0 0).map_eq] with u hu
    have hunit : IsUnit (symmMatrixOfUpperTri u) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
      rcases hu with h1 | h1 <;> · rw [h1]; simp
    exact Real.rpow_le_rpow hlog2.le
      (Matrix.log_two_le_spectralDistortionNorm_inv_div le_rfl hunit) hp.le
  refine ⟨hnt, Real.rpow_pos_of_pos hlog2 p, ?_⟩
  have hle := integral_mono_ae (integrable_const ((Real.log 2) ^ p)) hint1 hae
  simpa [Measure.real, measure_univ] using hle

/-- Active `[Nontrivial]` standard Gaussian product-space witness (`B = 2`) for the unconditional
spectral distortion moment theorem across all dimensions $n$. -/
theorem gaussian_symm_distortion_moment_witness {p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ n : ℕ,
      let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ gaussianReal 0 1
      Integrable (fun u ↦ (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
        ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p)) P ∧
      ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
        ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p, hbd⟩ := HasSymmEntryLaw.integral_spectralDistortionNorm_inv_rpow_le_uncond
    (B := 2) two_pos hp
  exact ⟨C_p, hC_p, fun _ ↦ hbd (hasSymmEntryLaw_symmMatrixOfUpperTri_pi (gaussianReal 0 1))
    isSubgaussianUnitVar_gaussianReal_zero_one⟩

/-- **Unit-variance sharpness witness**: for `μ = Measure.dirac 0` and $n \ge 1$, the symmetric
product ensemble satisfies `HasSymmEntryLaw`, centered expectation $\int x\,d\mu = 0$, and
`IsSubgaussianMomentBounded id μ 1` (failing only $\int x^2\,d\mu = 1$ in `IsSubgaussianUnitVar`),
while `Ring.inverse` totalization collapses $(\|A^{-1}\|_\ast / \sigma_0(A^{-1}))^p$ almost surely
to $0 < (\log 2)^p$ in contrast to `Matrix.log_two_le_spectralDistortionNorm_inv_div`. -/
theorem zero_entry_law_distortion_zero {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
    let P := Measure.pi fun _ : UT ↦ (Measure.dirac (0 : ℝ))
    Nontrivial (UT → ℝ) ∧
      HasSymmEntryLaw symmMatrixOfUpperTri (Measure.dirac (0 : ℝ)) P ∧
      IsSubgaussianMomentBounded id (Measure.dirac (0 : ℝ)) 1 ∧
      (∀ B : ℝ, ¬ IsSubgaussianUnitVar id (Measure.dirac (0 : ℝ)) B) ∧
      ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
        ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P = 0 ∧
      ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
        ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P <
        (Real.log 2) ^ p := by
  intro UT P
  have : IsProbabilityMeasure P := inferInstance
  let i₀ : Fin n := ⟨0, hn⟩
  have hnt : Nontrivial (UT → ℝ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    zero_ne_one (congrFun h ⟨(i₀, i₀), le_rfl⟩)⟩
  have hae_dirac : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), x = 0 := by
    rw [Filter.Eventually, mem_ae_iff]; simp
  have hmom : IsSubgaussianMomentBounded id (Measure.dirac (0 : ℝ)) 1 := by
    rw [isSubgaussianMomentBounded_iff]
    refine ⟨zero_le_one, fun q hq ↦ ⟨MemLp.of_bound measurable_id.aestronglyMeasurable 0
      (hae_dirac.mono fun x hx ↦ by simp [hx]), ?_⟩⟩
    have hq_pos : 0 < q := lt_of_lt_of_le one_pos hq
    simp only [id_eq, integral_dirac, abs_zero, Real.zero_rpow hq_pos.ne',
      Real.zero_rpow (one_div_ne_zero hq_pos.ne')]
    positivity
  have hnot_uv (B : ℝ) : ¬ IsSubgaussianUnitVar id (Measure.dirac (0 : ℝ)) B := by
    intro huv; have h2 := huv.integral_sq_eq_one; simp at h2
  let E0 : Set (UT → ℝ) := Set.univ.pi fun _ : UT ↦ ({0} : Set ℝ)
  have hE0_meas : MeasurableSet E0 := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hE0_one : P E0 = 1 := by
    rw [Measure.pi_pi]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hae_zero : ∀ᵐ u ∂P, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
      ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) = 0 := by
    have hE0_ae : ∀ᵐ u ∂P, u ∈ E0 := by
      rw [Filter.Eventually, mem_ae_iff]
      exact (prob_compl_eq_zero_iff hE0_meas).mpr hE0_one
    filter_upwards [hE0_ae] with u hu
    have hu0 : symmMatrixOfUpperTri u = 0 := by
      ext i j; by_cases hij : i ≤ j
      · rw [symmMatrixOfUpperTri_apply_of_le u hij, Matrix.zero_apply]
        exact Set.mem_singleton_iff.mp (hu ⟨(i, j), hij⟩ trivial)
      · have hji : j ≤ i := le_of_not_ge hij
        rw [← (isSymm_symmMatrixOfUpperTri u).apply i j, symmMatrixOfUpperTri_apply_of_le u hji,
          Matrix.zero_apply]
        exact Set.mem_singleton_iff.mp (hu ⟨(j, i), hji⟩ trivial)
    rw [hu0]; simp [Real.zero_rpow hp.ne']
  have hint0 : ∫ u, (((symmMatrixOfUpperTri u)⁻¹.spectralDistortionNorm /
      ((symmMatrixOfUpperTri u)⁻¹).toEuclideanLin.singularValues 0) ^ p) ∂P = 0 :=
    integral_eq_zero_of_ae hae_zero
  exact ⟨hnt, hasSymmEntryLaw_symmMatrixOfUpperTri_pi (Measure.dirac 0), hmom, hnot_uv, hint0,
    hint0 ▸ Real.rpow_pos_of_pos (Real.log_pos one_lt_two) p⟩

end ProbabilityTheory
