/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import PaperLib.NumericalAnalysis.LinearAlgebra.EigenPerturbation.BauerFikeBrauerOstrowski
public import PaperLib.NumericalAnalysis.LinearAlgebra.EigenPerturbation.SpijkerArcLength
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Matrix Pseudospectra, Numerical-Range Inclusion, and Kreiss Matrix Theorem

This module develops Trefethen–Embree $\varepsilon$-pseudospectra and discrete-time Kreiss
stability theory for complex square matrices $A \in M_{\iota \times \iota}(\mathbb{C})$ under the
Euclidean $\ell^2$ operator norm $\|\cdot\|_{2 \to 2}$:

1. **Open $\varepsilon$-pseudospectrum and 4-way equivalence**:
   - `epsPseudospectrum A ε`: the open $\varepsilon$-pseudospectrum $\Lambda_\varepsilon(A)$.
   - `mem_epsPseudospectrum_tfae`: equivalence on `[Nonempty ι]` for `ε > 0` of
     (a) `z ∈ epsPseudospectrum A ε`,
     (b) `z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖`,
     (c) `∃ E, ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E)` (with explicit rank-at-most-one realization
         `exists_rank_le_one_mem_spectrum_of_mem_epsPseudospectrum`),
     (d) `∃ u, ‖u‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin u‖ < ε`, and
     (e) `(z • 1 - A).minSingularValue < ε`.
2. **Normal ball equality and numerical-range outer inclusion**:
   - `epsPseudospectrum_eq_biUnion_ball_of_isStarNormal` and
     `epsPseudospectrum_eq_spectrum_add_ball_of_isStarNormal`: exact identity
     $\Lambda_\varepsilon(A) = \sigma(A) + B(0, \varepsilon)$ for normal matrices.
   - `epsPseudospectrum_subset_numericalRange_thickening`: outer inclusion
     $\Lambda_\varepsilon(A) \subseteq W(A) + B(0, \varepsilon)$ bridging
     `PaperLib.Analysis.InnerProductSpace.NumericalRange`.
3. **Pseudospectral abscissa/radius transient-growth bounds and discrete Kreiss constant**:
   - `continuous_pseudospectralAbscissa_div_le_of_forall_norm_exp_le`: continuous-time transient
     growth lower bound on $\sup_{t \ge 0} \|e^{t A}\|_2$.
   - `epsPseudospectralRadius`, `kreissConstant`, `kreiss_lower_power_norm_bound`: Neumann-series
     discrete resolvent bound giving $\mathcal{K}(A) \le \sup_{k \ge 0} \|A^k\|_2$ and
     $(\rho_\varepsilon(A) - 1) / \varepsilon \le \mathcal{K}(A)$.
4. **Kreiss Matrix Theorem**:
   - `kreiss_upper_spijker_power_bound` and `kreiss_matrix_theorem_sandwich`: combining Cauchy's
     integral formula, integration by parts on $|z| = 1 + 1/k$, and Spijker's lemma
     (`spijker_rational_arc_length_le`) to prove the full two-sided discrete-stability sandwich
     $\mathcal{K}(A) \le \sup_{k \ge 0} \|A^k\|_2 \le e \, |\iota| \, \mathcal{K}(A)$.

## Main declarations

- `NumericalAnalysis.EigenPerturbation.epsPseudospectrum`,
  `NumericalAnalysis.EigenPerturbation.mem_epsPseudospectrum_tfae`,
  `NumericalAnalysis.EigenPerturbation.exists_rank_le_one_mem_spectrum_of_mem_epsPseudospectrum`.
- `NumericalAnalysis.EigenPerturbation.epsPseudospectrum_eq_biUnion_ball_of_isStarNormal`,
  `NumericalAnalysis.EigenPerturbation.epsPseudospectrum_eq_spectrum_add_ball_of_isStarNormal`,
  `NumericalAnalysis.EigenPerturbation.epsPseudospectrum_subset_numericalRange_thickening`.
- `NumericalAnalysis.EigenPerturbation.epsPseudospectralRadius`,
  `NumericalAnalysis.EigenPerturbation.kreissConstant`,
  `NumericalAnalysis.EigenPerturbation.kreiss_lower_power_norm_bound`,
  `NumericalAnalysis.EigenPerturbation.kreiss_upper_spijker_power_bound`,
  `NumericalAnalysis.EigenPerturbation.kreiss_matrix_theorem_sandwich`.
-/

public section

open Filter Matrix MeasureTheory Polynomial Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Pointwise Topology

namespace NumericalAnalysis.EigenPerturbation

/-! ### Open $\varepsilon$-Pseudospectrum and Four-Way Equivalence -/

section PseudospectrumCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The open $\varepsilon$-pseudospectrum $\Lambda_\varepsilon(A)$ of a complex square matrix
`A : Matrix ι ι ℂ` with respect to the Euclidean $\ell^2$ operator norm, returning `∅` for
`ε ≤ 0`. -/
def epsPseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) : Set ℂ :=
  A.pseudospectrum ε

/-- Definitional expansion of `epsPseudospectrum`. -/
lemma epsPseudospectrum_def (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectrum A ε = {z : ℂ | 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖)} := by
  rw [epsPseudospectrum, Matrix.pseudospectrum_def]

@[simp, grind =]
lemma mem_epsPseudospectrum_iff {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} :
    z ∈ epsPseudospectrum A ε ↔ 0 < ε ∧ (z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖) := by
  rw [epsPseudospectrum, Matrix.mem_pseudospectrum_iff]

@[simp]
lemma epsPseudospectrum_of_nonpos (A : Matrix ι ι ℂ) {ε : ℝ} (hε : ε ≤ 0) :
    epsPseudospectrum A ε = ∅ :=
  A.pseudospectrum_of_nonpos hε

@[simp]
lemma epsPseudospectrum_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectrum A ε = ∅ :=
  A.pseudospectrum_of_isEmpty ε

lemma spectrum_subset_epsPseudospectrum (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ A ⊆ epsPseudospectrum A ε :=
  A.spectrum_subset_pseudospectrum hε

lemma epsPseudospectrum_mono (A : Matrix ι ι ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsPseudospectrum A ε₁ ⊆ epsPseudospectrum A ε₂ :=
  A.pseudospectrum_mono hε

@[simp]
lemma epsPseudospectrum_conj_unitary (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectrum ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) ε =
      epsPseudospectrum A ε :=
  A.pseudospectrum_conj_unitary U ε

private lemma exists_norm_one_norm_apply_eq_minSingularValue [Nonempty ι] (B : Matrix ι ι ℂ) :
    ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖B.toEuclideanLin u‖ = B.minSingularValue := by
  have hlt : Fintype.card ι - 1 < Module.finrank ℂ (EuclideanSpace ℂ ι) := by
    rw [finrank_euclideanSpace]
    exact Nat.sub_lt Fintype.card_pos one_pos
  have heig :=
    LinearMap.hasEigenvalue_adjoint_comp_self_sq_singularValues (T := B.toEuclideanLin) hlt
  obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℂ ι := ((‖v‖ : ℂ)⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hu_eig : (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) u =
      ((B.minSingularValue ^ 2 : ℝ) : ℂ) • u := by
    have hmsv : B.minSingularValue =
        LinearMap.singularValues B.toEuclideanLin (Fintype.card ι - 1) := by
      rw [Matrix.minSingularValue_def]
    rw [hmsv]
    dsimp only [u]
    rw [map_smul, hv_mem, smul_comm]
    push_cast
    rfl
  have hsq : ‖B.toEuclideanLin u‖ ^ 2 = B.minSingularValue ^ 2 := by
    have hinner : ⟪u, (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) u⟫_ℂ =
        ((B.minSingularValue ^ 2 : ℝ) : ℂ) := by
      rw [hu_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    have hinner2 : ⟪u, (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) u⟫_ℂ =
        ((‖B.toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp
    exact_mod_cast hinner2.symm.trans hinner
  refine ⟨u, hu_norm, (sq_eq_sq₀ (norm_nonneg _) B.minSingularValue_nonneg).mp hsq⟩

/-- Explicit rank-at-most-one perturbation realization of pseudospectral membership:
if `z ∈ epsPseudospectrum A ε`, then there exists a matrix `E` with `E.rank ≤ 1`, `‖E‖ < ε`, and
`z ∈ spectrum ℂ (A + E)`. -/
theorem exists_rank_le_one_mem_spectrum_of_mem_epsPseudospectrum {A : Matrix ι ι ℂ} {ε : ℝ}
    {z : ℂ} (hz : z ∈ epsPseudospectrum A ε) :
    ∃ E : Matrix ι ι ℂ, E.rank ≤ 1 ∧ ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E) := by
  obtain ⟨_, u, hu_norm, hu_lt⟩ := (Matrix.mem_pseudospectrum_iff_exists_norm_one).mp hz
  let w : EuclideanSpace ℂ ι := (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u
  let R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := InnerProductSpace.rankOne ℂ w u
  let E : Matrix ι ι ℂ := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm R
  have hER : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) E = R :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).apply_symm_apply R
  have hE_norm : ‖E‖ < ε := by
    rw [Matrix.cstar_norm_def, hER]
    have hR : ‖R‖ = ‖w‖ * ‖u‖ := InnerProductSpace.norm_rankOne w u
    rw [hR, hu_norm, mul_one]
    exact hu_lt
  have hE_rank : E.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
    have hsub : LinearMap.range E.toEuclideanLin ≤ Submodule.span ℂ ({w} : Set _) := by
      rintro _ ⟨x, rfl⟩
      have hx : E.toEuclideanLin x = ⟪u, x⟫_ℂ • w := by
        rw [← Matrix.toEuclideanCLM_apply, hER]
        simp [R, InnerProductSpace.rankOne_apply]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hsub).trans
      ((finrank_span_le_card ({w} : Set (EuclideanSpace ℂ ι))).trans (by simp))
  have hEu : E.toEuclideanLin u = w := by
    rw [← Matrix.toEuclideanCLM_apply, hER]
    simp [R, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu_norm]
  have hspec : z ∈ spectrum ℂ (A + E) := by
    rw [← Matrix.spectrum_toLpLin 2]
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    have hker : (z • (1 : Module.End ℂ (EuclideanSpace ℂ ι)) - (A + E).toEuclideanLin) u = 0 := by
      have hsub : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u =
          z • u - A.toEuclideanLin u := by
        simp
      change z • u - (A + E).toEuclideanLin u = 0
      rw [map_add, LinearMap.add_apply, hEu]
      change z • u - (A.toEuclideanLin u + (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u) = 0
      rw [hsub]
      abel
    have hu0 : u = 0 := by
      obtain ⟨g, hg⟩ := hunit
      have h1 := congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ ι) ↦ f u) g.inv_mul
      rw [hg] at h1
      change (↑(g⁻¹) : Module.End ℂ (EuclideanSpace ℂ ι))
        ((z • (1 : Module.End ℂ (EuclideanSpace ℂ ι)) - (A + E).toEuclideanLin) u) = u at h1
      rw [hker, map_zero] at h1
      exact h1.symm
    rw [hu0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  exact ⟨E, hE_rank, hE_norm, hspec⟩

/-- **Trefethen–Embree 4-way equivalence for $\varepsilon$-pseudospectra**:
on a nonempty finite index type `ι` with `0 < ε`, membership `z ∈ epsPseudospectrum A ε` is
equivalent to each of:
1. the resolvent-norm condition `z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖`,
2. spectral perturbation `∃ E, ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E)`,
3. pseudoeigenvector existence `∃ u, ‖u‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin u‖ < ε`, and
4. smallest singular-value threshold `(z • 1 - A).minSingularValue < ε`. -/
theorem mem_epsPseudospectrum_tfae [Nonempty ι] (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    List.TFAE [
      z ∈ epsPseudospectrum A ε,
      z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • 1 - A)⁻¹‖,
      ∃ E : Matrix ι ι ℂ, ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E),
      ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ‖(z • 1 - A).toEuclideanLin u‖ < ε,
      (z • 1 - A).minSingularValue < ε
    ] := by
  tfae_have 1 ↔ 2 := by
    rw [mem_epsPseudospectrum_iff]
    exact and_iff_right hε
  tfae_have 1 ↔ 3 := by
    rw [epsPseudospectrum, Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
  tfae_have 1 ↔ 4 := by
    rw [epsPseudospectrum, Matrix.mem_pseudospectrum_iff_exists_norm_one]
    exact and_iff_right hε
  tfae_have 4 ↔ 5 := by
    constructor
    · rintro ⟨u, hu_norm, hu_lt⟩
      have hle := Matrix.minSingularValue_mul_norm_le (z • 1 - A) u
      rw [hu_norm, mul_one] at hle
      exact hle.trans_lt hu_lt
    · intro hlt
      obtain ⟨u, hu_norm, hu_eq⟩ := exists_norm_one_norm_apply_eq_minSingularValue (z • 1 - A)
      exact ⟨u, hu_norm, hu_eq.trans_lt hlt⟩
  tfae_finish

end PseudospectrumCore

/-! ### Normal Ball Equality and Numerical-Range Outer Inclusion -/

section NormalAndNumericalRange

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For every complex matrix `A` and every `ε : ℝ`, the `ε`-neighborhood of the spectrum is
contained in `epsPseudospectrum A ε`. -/
theorem biUnion_ball_spectrum_subset_epsPseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    (⋃ lam ∈ spectrum ℂ A, Metric.ball lam ε) ⊆ epsPseudospectrum A ε := by
  intro z hz
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hz
  obtain ⟨lam, hlam, hlt⟩ := hz
  rw [epsPseudospectrum, Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
  refine ⟨(z - lam) • (1 : Matrix ι ι ℂ), ?_, ?_⟩
  · calc
      ‖(z - lam) • (1 : Matrix ι ι ℂ)‖ = ‖z - lam‖ * ‖(1 : Matrix ι ι ℂ)‖ := norm_smul _ _
      _ ≤ ‖z - lam‖ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)
      _ = ‖z - lam‖ := mul_one _
      _ < ε := hlt
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam ⊢
    have heq : z • (1 : Matrix ι ι ℂ) - (A + (z - lam) • 1) = lam • 1 - A := by
      rw [sub_smul]
      abel
    rwa [heq]

/-- **Normal-matrix pseudospectrum equality (ball union form)**: for a normal complex matrix
`A : Matrix ι ι ℂ` (`[IsStarNormal A]`) and `ε : ℝ`,
`epsPseudospectrum A ε = ⋃ λ ∈ spectrum ℂ A, Metric.ball λ ε`. -/
theorem epsPseudospectrum_eq_biUnion_ball_of_isStarNormal (A : Matrix ι ι ℂ) [IsStarNormal A]
    (ε : ℝ) :
    epsPseudospectrum A ε = ⋃ lam ∈ spectrum ℂ A, Metric.ball lam ε := by
  refine subset_antisymm ?_ (biUnion_ball_spectrum_subset_epsPseudospectrum A ε)
  intro z hz
  obtain ⟨E, hE_lt, hz_spec⟩ := (Matrix.mem_pseudospectrum_iff_exists_add_spectrum).mp hz
  obtain ⟨lam, hlam, hdist⟩ := bauer_fike_normal_l2 E hz_spec
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
  exact ⟨lam, hlam, hdist.trans_lt hE_lt⟩

/-- **Normal-matrix pseudospectrum equality (Minkowski sum form)**: for a normal complex matrix
`A : Matrix ι ι ℂ` (`[IsStarNormal A]`) and `ε : ℝ`,
`epsPseudospectrum A ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε`. -/
theorem epsPseudospectrum_eq_spectrum_add_ball_of_isStarNormal (A : Matrix ι ι ℂ) [IsStarNormal A]
    (ε : ℝ) :
    epsPseudospectrum A ε = spectrum ℂ A + Metric.ball (0 : ℂ) ε := by
  rw [epsPseudospectrum_eq_biUnion_ball_of_isStarNormal A ε]
  ext z
  simp only [Set.mem_iUnion, Set.mem_add, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨lam, hlam, hlt⟩
    exact ⟨lam, hlam, z - lam, hlt, by ring⟩
  · rintro ⟨lam, hlam, w, hw, rfl⟩
    exact ⟨lam, hlam, by simpa using hw⟩

/-- **Numerical-range outer inclusion for pseudospectra**: for every complex square matrix
`A : Matrix ι ι ℂ` and every `ε : ℝ`, `epsPseudospectrum A ε` is contained in the open
`ε`-thickening `⋃ w ∈ W(A), Metric.ball w ε` of the numerical range of `toEuclideanCLM A`. -/
theorem epsPseudospectrum_subset_numericalRange_thickening (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectrum A ε ⊆
      ⋃ w ∈ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).numericalRange, Metric.ball w ε := by
  intro z hz
  obtain ⟨_, u, hu_norm, hu_lt⟩ := (Matrix.mem_pseudospectrum_iff_exists_norm_one).mp hz
  let w : ℂ := ⟪u, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A u⟫_ℂ
  have hw_mem : w ∈ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).numericalRange :=
    ContinuousLinearMap.inner_apply_self_mem_numericalRange _ hu_norm
  have hdiff : z - w = ⟪u, (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u⟫_ℂ := by
    have hsub : (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u =
        z • u - Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A u := by
      rw [Matrix.toEuclideanCLM_apply]
      simp
    rw [hsub, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp [w]
  have hnorm_lt : ‖z - w‖ < ε := by
    rw [hdiff]
    calc
      ‖⟪u, (z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u⟫_ℂ‖
          ≤ ‖u‖ * ‖(z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u‖ := norm_inner_le_norm _ _
      _ = ‖(z • (1 : Matrix ι ι ℂ) - A).toEuclideanLin u‖ := by rw [hu_norm, one_mul]
      _ < ε := hu_lt
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
  exact ⟨w, hw_mem, hnorm_lt⟩

/-- Minkowski-sum form of the numerical-range outer inclusion:
`epsPseudospectrum A ε ⊆ W(A) + Metric.ball 0 ε`. -/
theorem epsPseudospectrum_subset_numericalRange_add_ball (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectrum A ε ⊆
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).numericalRange + Metric.ball (0 : ℂ) ε := by
  intro z hz
  have hmem := epsPseudospectrum_subset_numericalRange_thickening A ε hz
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hmem
  obtain ⟨w, hw, hlt⟩ := hmem
  exact ⟨w, hw, z - w, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, by ring⟩

end NormalAndNumericalRange

/-! ### Pseudospectral Abscissa/Radius Transient Growth and Discrete Kreiss Lower Bound -/

section TransientGrowthAndKreissLower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous-time pseudospectral abscissa transient-growth lower bound:
if `‖exp (t • A)‖ ≤ M` for all `t ≥ 0` (with `0 ≤ M`), then `A.pseudospectralAbscissa ε / ε ≤ M`
for every `ε > 0` and `A.kreissConst ≤ M`. -/
theorem continuous_pseudospectralAbscissa_div_le_of_forall_norm_exp_le (A : Matrix ι ι ℂ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ M) :
    (∀ ε : ℝ, 0 < ε → A.pseudospectralAbscissa ε / ε ≤ M) ∧ A.kreissConst ≤ M := by
  have hlap := A.l2_opNorm_inv_sub_le_of_forall_norm_exp_le hM
  exact ⟨(A.forall_pseudospectralAbscissa_div_le_iff hM0).mpr hlap,
    A.kreissConst_le_of_forall_norm_exp_le hM⟩

/-- The **$\varepsilon$-pseudospectral radius** $\rho_\varepsilon(A) = \sup\{|z| : z \in
\Lambda_\varepsilon(A)\}$ of `A : Matrix ι ι ℂ`. -/
noncomputable def epsPseudospectralRadius (A : Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  sSup (norm '' epsPseudospectrum A ε)

/-- Definitional expansion of `epsPseudospectralRadius`. -/
lemma epsPseudospectralRadius_def (A : Matrix ι ι ℂ) (ε : ℝ) :
    epsPseudospectralRadius A ε = sSup (norm '' epsPseudospectrum A ε) := by rfl

lemma epsPseudospectralRadius_nonneg (A : Matrix ι ι ℂ) (ε : ℝ) :
    0 ≤ epsPseudospectralRadius A ε :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

lemma bddAbove_norm_image_epsPseudospectrum (A : Matrix ι ι ℂ) (ε : ℝ) :
    BddAbove (norm '' epsPseudospectrum A ε) :=
  ⟨‖A‖ + ε, by rintro _ ⟨z, hz, rfl⟩; exact Matrix.norm_le_of_mem_pseudospectrum hz⟩

lemma norm_le_epsPseudospectralRadius {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ}
    (hz : z ∈ epsPseudospectrum A ε) :
    ‖z‖ ≤ epsPseudospectralRadius A ε :=
  le_csSup (bddAbove_norm_image_epsPseudospectrum A ε) ⟨z, hz, rfl⟩

/-- The **discrete-time Kreiss constant**
$\mathcal{K}(A) = \sup_{|z| > 1} (|z| - 1) \|(z I - A)^{-1}\|_2$ of `A : Matrix ι ι ℂ`. -/
noncomputable def kreissConstant (A : Matrix ι ι ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})

/-- Definitional expansion of `kreissConstant`. -/
lemma kreissConstant_def (A : Matrix ι ι ℂ) :
    kreissConstant A =
      sSup ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) := by
  rfl

lemma kreissConstant_nonneg (A : Matrix ι ι ℂ) : 0 ≤ kreissConstant A :=
  Real.sSup_nonneg <| by
    rintro _ ⟨z, hz, rfl⟩
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt hz)) (norm_nonneg _)

@[simp]
lemma kreissConstant_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) : kreissConstant A = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (kreissConstant_nonneg A)
  rintro _ ⟨z, -, rfl⟩
  have h0 : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 0 := Subsingleton.elim _ _
  simp [h0]

lemma le_kreissConstant_of_bddAbove (A : Matrix ι ι ℂ)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}))
    {z : ℂ} (hz : 1 < ‖z‖) :
    (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ kreissConstant A :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- On a nonempty index type, any matrix with bounded discrete Kreiss quotient satisfies
`1 ≤ kreissConstant A`. -/
theorem one_le_kreissConstant_of_bddAbove [Nonempty ι] (A : Matrix ι ι ℂ)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})) :
    1 ≤ kreissConstant A := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := 1 - kreissConstant A
  have hδ : 0 < δ := sub_pos.mpr hlt
  set R : ℝ := max (‖A‖ + 2) ((1 + ‖A‖) / δ + 1)
  have hR1 : 1 < R := by
    have : 1 < ‖A‖ + 2 := by linarith [norm_nonneg A]
    exact this.trans_le (le_max_left _ _)
  have hR_gt_A : ‖A‖ < R := by
    have : ‖A‖ < ‖A‖ + 2 := by linarith
    exact this.trans_le (le_max_left _ _)
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  let z : ℂ := (R : ℂ)
  have hz_norm : ‖z‖ = R := by simp [z, abs_of_pos hR_pos]
  have hz_gt : 1 < ‖z‖ := by rwa [hz_norm]
  have hinv_norm : 1 / (R + ‖A‖) ≤ ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      have hne : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz_gt
        linarith
      have hfac : z • (1 : Matrix ι ι ℂ) - A =
          (z • (1 : Matrix ι ι ℂ)) * (1 - z⁻¹ • A) := by
        rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [hfac]
      have hz_unit : IsUnit (z • (1 : Matrix ι ι ℂ)) := by
        simpa [Algebra.algebraMap_eq_smul_one] using
          (isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ (Matrix ι ι ℂ))
      have hlt1 : ‖z⁻¹ • A‖ < 1 := by
        rw [norm_smul, norm_inv, hz_norm, inv_mul_lt_iff₀ hR_pos, mul_one]
        exact hR_gt_A
      exact hz_unit.mul (isUnit_one_sub_of_norm_lt_one hlt1)
    have hmul : (z • (1 : Matrix ι ι ℂ) - A) * (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have h1 : (1 : ℝ) ≤ ‖z • (1 : Matrix ι ι ℂ) - A‖ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by
      calc
        (1 : ℝ) = ‖(1 : Matrix ι ι ℂ)‖ := by
          rw [← lpOpNorm_two_eq_l2_opNorm, Matrix.lpOpNorm_one]
        _ = ‖(z • (1 : Matrix ι ι ℂ) - A) * (z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by rw [hmul]
        _ ≤ ‖z • (1 : Matrix ι ι ℂ) - A‖ * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
    have htri : ‖z • (1 : Matrix ι ι ℂ) - A‖ ≤ R + ‖A‖ := by
      calc
        ‖z • (1 : Matrix ι ι ℂ) - A‖ ≤ ‖z • (1 : Matrix ι ι ℂ)‖ + ‖A‖ := norm_sub_le _ _
        _ = ‖z‖ * ‖(1 : Matrix ι ι ℂ)‖ + ‖A‖ := by rw [norm_smul]
        _ ≤ R * 1 + ‖A‖ := by
          rw [hz_norm]
          gcongr
          exact Matrix.l2_opNorm_one_le
        _ = R + ‖A‖ := by ring
    have hRA_pos : 0 < R + ‖A‖ := by linarith [norm_nonneg A]
    rw [div_le_iff₀ hRA_pos]
    nlinarith [norm_nonneg (z • (1 : Matrix ι ι ℂ) - A)⁻¹]
  have hleK := le_kreissConstant_of_bddAbove A hbdd hz_gt
  rw [hz_norm] at hleK
  have hRA_pos : 0 < R + ‖A‖ := by linarith [norm_nonneg A]
  have h1 : (R - 1) / (R + ‖A‖) ≤ kreissConstant A := by
    calc
      (R - 1) / (R + ‖A‖) = (R - 1) * (1 / (R + ‖A‖)) := by ring
      _ ≤ (R - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
        mul_le_mul_of_nonneg_left hinv_norm (by linarith)
      _ ≤ kreissConstant A := hleK
  have hR_big : (1 + ‖A‖) / δ < R := by
    have : (1 + ‖A‖) / δ < (1 + ‖A‖) / δ + 1 := by linarith
    exact this.trans_le (le_max_right _ _)
  have hmul_big : 1 + ‖A‖ < δ * R := by
    rwa [div_lt_iff₀ hδ, mul_comm] at hR_big
  have h2 : R - 1 ≤ kreissConstant A * (R + ‖A‖) := (div_le_iff₀ hRA_pos).mp h1
  have hK_nonneg : 0 ≤ kreissConstant A := kreissConstant_nonneg A
  nlinarith [norm_nonneg A]

private lemma neumann_resolvent_of_pow_le (A : Matrix ι ι ℂ) {M : ℝ}
    (hpow : ∀ k : ℕ, ‖A ^ k‖ ≤ M) {z : ℂ} (hz : 1 < ‖z‖) :
    Summable (fun k : ℕ ↦ (z ^ (k + 1))⁻¹ • A ^ k) ∧
      IsUnit (z • (1 : Matrix ι ι ℂ) - A) ∧
      (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = ∑' k : ℕ, (z ^ (k + 1))⁻¹ • A ^ k ∧
      ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M / (‖z‖ - 1) := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hq_nonneg : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hz_pos.le
  have hq_lt : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hgeom : Summable (fun k : ℕ ↦ (M * ‖z‖⁻¹) * (‖z‖⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left (M * ‖z‖⁻¹)
  have hterm_le (k : ℕ) : ‖(z ^ (k + 1))⁻¹ • A ^ k‖ ≤ (M * ‖z‖⁻¹) * (‖z‖⁻¹) ^ k := by
    rw [norm_smul, norm_inv, norm_pow, pow_succ, mul_inv]
    calc
      (‖z‖ ^ k)⁻¹ * ‖z‖⁻¹ * ‖A ^ k‖ ≤ (‖z‖ ^ k)⁻¹ * ‖z‖⁻¹ * M :=
        mul_le_mul_of_nonneg_left (hpow k) (by positivity)
      _ = (M * ‖z‖⁻¹) * (‖z‖⁻¹) ^ k := by rw [inv_pow]; ring
  have hsummable : Summable (fun k : ℕ ↦ (z ^ (k + 1))⁻¹ • A ^ k) :=
    Summable.of_norm_bounded hgeom hterm_le
  set S : Matrix ι ι ℂ := ∑' k : ℕ, (z ^ (k + 1))⁻¹ • A ^ k
  have htend_part :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (z ^ (k + 1))⁻¹ • A ^ k) atTop (𝓝 S) :=
    hsummable.hasSum.tendsto_sum_nat
  have htend_mul :
      Tendsto (fun N : ℕ ↦ (z • (1 : Matrix ι ι ℂ) - A) *
        ∑ k ∈ Finset.range N, (z ^ (k + 1))⁻¹ • A ^ k)
        atTop (𝓝 ((z • (1 : Matrix ι ι ℂ) - A) * S)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend_part
  have htele (N : ℕ) :
      (z • (1 : Matrix ι ι ℂ) - A) * ∑ k ∈ Finset.range N, (z ^ (k + 1))⁻¹ • A ^ k =
        (1 : Matrix ι ι ℂ) - (z ^ N)⁻¹ • A ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih]
      have hterm :
          (z • (1 : Matrix ι ι ℂ) - A) * ((z ^ (N + 1))⁻¹ • A ^ N) =
            (z ^ N)⁻¹ • A ^ N - (z ^ (N + 1))⁻¹ • A ^ (N + 1) := by
        rw [Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          Matrix.mul_smul, pow_succ' A N]
        have hzmul : z * (z ^ (N + 1))⁻¹ = (z ^ N)⁻¹ := by
          have hzpow_ne : z ^ N ≠ 0 := pow_ne_zero N hz_ne
          rw [pow_succ']
          field_simp [hz_ne, hzpow_ne]
        rw [mul_comm, hzmul]
      rw [hterm]
      abel
  have htend_zero : Tendsto (fun N : ℕ ↦ (z ^ N)⁻¹ • A ^ N) atTop (𝓝 (0 : Matrix ι ι ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul M)
    rw [norm_smul, norm_inv, norm_pow, ← inv_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hpow N) (by positivity)
  have htend_one :
      Tendsto (fun N : ℕ ↦ (1 : Matrix ι ι ℂ) - (z ^ N)⁻¹ • A ^ N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub htend_zero
  have hmul_eq : (z • (1 : Matrix ι ι ℂ) - A) * S = 1 :=
    tendsto_nhds_unique htend_mul (by simpa only [htele] using htend_one)
  have hdet_mul : (z • (1 : Matrix ι ι ℂ) - A).det * S.det = 1 := by
    rw [← Matrix.det_mul, hmul_eq, Matrix.det_one]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul))
  have hinv_eq : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ = S :=
    Matrix.inv_eq_right_inv hmul_eq
  have hnorm_S : ‖S‖ ≤ M / (‖z‖ - 1) := by
    have h1 := norm_tsum_le_tsum_norm hsummable.norm
    have h2 : ∑' k : ℕ, ‖(z ^ (k + 1))⁻¹ • A ^ k‖ ≤ ∑' k : ℕ, (M * ‖z‖⁻¹) * (‖z‖⁻¹) ^ k :=
      hsummable.norm.tsum_le_tsum hterm_le hgeom
    have hsum_val : ∑' k : ℕ, (M * ‖z‖⁻¹) * (‖z‖⁻¹) ^ k = M / (‖z‖ - 1) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt]
      have hne1 : ‖z‖ - 1 ≠ 0 := sub_ne_zero.mpr hz.ne'
      field_simp [hz_pos.ne', hne1]
    exact h1.trans (h2.trans_eq hsum_val)
  exact ⟨hsummable, hunit, hinv_eq, hinv_eq ▸ hnorm_S⟩

/-- **Kreiss discrete-time lower power-norm bound**: if `‖A ^ k‖ ≤ M` for all `k : ℕ` (with
`0 ≤ M`), then the spectrum of `A` lies in the closed unit disc, the Kreiss resolvent quotient is
bounded above on `{|z| > 1}`, and `kreissConstant A ≤ M`. -/
theorem kreiss_lower_power_norm_bound (A : Matrix ι ι ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hpow : ∀ k : ℕ, ‖A ^ k‖ ≤ M) :
    spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      BddAbove ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) ∧
      kreissConstant A ≤ M := by
  have hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hunit := (neumann_resolvent_of_pow_le A hpow hgt).2.1
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
    exact hz hunit
  have hpt : ∀ z : ℂ, 1 < ‖z‖ → (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ M := by
    intro z hz
    have hle := (neumann_resolvent_of_pow_le A hpow hz).2.2.2
    have hpos : 0 < ‖z‖ - 1 := sub_pos.mpr hz
    calc
      (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤ (‖z‖ - 1) * (M / (‖z‖ - 1)) :=
        mul_le_mul_of_nonneg_left hle hpos.le
      _ = M := mul_div_cancel₀ M hpos.ne'
  have hbdd :
      BddAbove
        ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}) :=
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩
  have hK : kreissConstant A ≤ M := Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz) hM0
  exact ⟨hspec, hbdd, hK⟩

/-- Discrete pseudospectral-radius lower bound by the Kreiss constant:
if `spectrum ℂ A ⊆ Metric.closedBall 0 1` and the Kreiss resolvent quotient is bounded above, then
`(epsPseudospectralRadius A ε - 1) / ε ≤ kreissConstant A` for every `ε > 0`. -/
theorem epsPseudospectralRadius_sub_one_div_le_kreissConstant (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}))
    {ε : ℝ} (hε : 0 < ε) :
    (epsPseudospectralRadius A ε - 1) / ε ≤ kreissConstant A := by
  rw [div_le_iff₀ hε, sub_le_iff_le_add]
  refine Real.sSup_le ?_ (by linarith [mul_nonneg (kreissConstant_nonneg A) hε.le])
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith [mul_nonneg (kreissConstant_nonneg A) hε.le]
  · push Not at hz1
    have hnot : z ∉ spectrum ℂ A := fun hs ↦
      hz1.not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hs)
    have hres : ε⁻¹ < ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖ :=
      ((mem_epsPseudospectrum_iff.mp hz).2).resolve_left hnot
    have hleK := le_kreissConstant_of_bddAbove A hbdd hz1
    have hmul : (‖z‖ - 1) * ε⁻¹ ≤ kreissConstant A :=
      (mul_le_mul_of_nonneg_left hres.le (sub_nonneg.mpr hz1.le)).trans hleK
    have hmul' := mul_le_mul_of_nonneg_right hmul hε.le
    rw [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one] at hmul'
    linarith

end TransientGrowthAndKreissLower

/-! ### Cauchy Integral Formula and Kreiss Matrix Theorem -/

section KreissUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma natDegree_det_le_of_entry_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ[X]) (hB : ∀ i j, (B i j).natDegree ≤ 1) :
    B.det.natDegree ≤ Fintype.card m := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i : m, (B (σ i) i).natDegree ≤ ∑ _i : m, 1 := Finset.sum_le_sum fun i _ ↦ hB (σ i) i
    _ = Fintype.card m := by simp

private lemma mapMatrix_charmatrix (A : Matrix ι ι ℂ) (z : ℂ) :
    (Polynomial.evalRingHom z).mapMatrix A.charmatrix = z • (1 : Matrix ι ι ℂ) - A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma exists_rational_rep_resolvent_inner (A : Matrix ι ι ℂ)
    (y x : EuclideanSpace ℂ ι) :
    ∃ p q : ℂ[X],
      p.natDegree ≤ Fintype.card ι ∧
      q.natDegree ≤ Fintype.card ι ∧
      (∀ z : ℂ, q.eval z = (z • (1 : Matrix ι ι ℂ) - A).det) ∧
      ∀ z : ℂ, z ∉ spectrum ℂ A →
        ⟪y, (z • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin x⟫_ℂ = p.eval z / q.eval z := by
  let q : ℂ[X] := A.charmatrix.det
  let adj : Matrix ι ι ℂ[X] := A.charmatrix.adjugate
  let p : ℂ[X] := ∑ i : ι, ∑ j : ι, Polynomial.C (star (y i) * x j) * adj i j
  have hM_deg (i j : ι) : (A.charmatrix i j).natDegree ≤ 1 := by
    rw [Matrix.charmatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, Polynomial.natDegree_neg,
        Polynomial.natDegree_C]
      exact Nat.zero_le 1
  have hq_deg : q.natDegree ≤ Fintype.card ι :=
    natDegree_det_le_of_entry_le_one A.charmatrix hM_deg
  have hadj_deg (i j : ι) : (adj i j).natDegree ≤ Fintype.card ι := by
    change (A.charmatrix.adjugate i j).natDegree ≤ Fintype.card ι
    rw [Matrix.adjugate_apply]
    refine natDegree_det_le_of_entry_le_one (A.charmatrix.updateRow j (Pi.single i 1)) fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj
      rw [Matrix.updateRow_self]
      by_cases hci : c = i
      · subst hci; simp
      · simp [Pi.single_eq_of_ne hci]
    · rw [Matrix.updateRow_ne hrj]
      exact hM_deg r c
  have hp_deg : p.natDegree ≤ Fintype.card ι := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hadj_deg i j)
  have hq_eval (z : ℂ) : q.eval z = (z • (1 : Matrix ι ι ℂ) - A).det := by
    rw [← mapMatrix_charmatrix A z, ← RingHom.map_det]
    rfl
  refine ⟨p, q, hp_deg, hq_deg, hq_eval, fun z hz ↦ ?_⟩
  have hadj_eval (i j : ι) :
      (adj i j).eval z = (z • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    have hmap_adj : (Polynomial.evalRingHom z).mapMatrix adj =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_charmatrix A z]
    exact congrFun (congrFun hmap_adj i) j
  have hinv_entry (i j : ι) :
      (z • (1 : Matrix ι ι ℂ) - A)⁻¹ i j =
        (z • (1 : Matrix ι ι ℂ) - A).adjugate i j / (z • (1 : Matrix ι ι ℂ) - A).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  have hp_eval : p.eval z =
      ∑ i : ι, ∑ j : ι, star (y i) * x j * (z • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    change (Polynomial.evalRingHom z) p = _
    simp only [p, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hadj_eval]
  rw [hq_eval z, hp_eval, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    Matrix.mulVec, Pi.star_apply, hinv_entry]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma differentiableOn_resolvent_compl_spectrum (A : Matrix ι ι ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - A)⁻¹) (spectrum ℂ A)ᶜ := by
  intro z hz
  have hq_eval (w : ℂ) : A.charmatrix.det.eval w = (w • (1 : Matrix ι ι ℂ) - A).det := by
    rw [← mapMatrix_charmatrix A w, ← RingHom.map_det]
    rfl
  have hadj_eval (i j : ι) (w : ℂ) :
      (A.charmatrix.adjugate i j).eval w = (w • (1 : Matrix ι ι ℂ) - A).adjugate i j := by
    have hmap : (Polynomial.evalRingHom w).mapMatrix A.charmatrix.adjugate =
        (w • (1 : Matrix ι ι ℂ) - A).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_charmatrix A w]
    exact congrFun (congrFun hmap i) j
  have hq_ne : A.charmatrix.det.eval z ≠ 0 := by
    rw [hq_eval z]
    have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
      simpa [Set.mem_compl_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have h_entry_diff (i j : ι) :
      DifferentiableAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) z := by
    have hrat : (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) =
        fun w : ℂ ↦ (A.charmatrix.adjugate i j).eval w / A.charmatrix.det.eval w := by
      ext w
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul,
        hq_eval w, hadj_eval i j w]
    rw [hrat]
    exact ((A.charmatrix.adjugate i j).hasDerivAt z).differentiableAt.div
      (A.charmatrix.det.hasDerivAt z).differentiableAt hq_ne
  have hdecomp :
      (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        fun w : ℂ ↦ ∑ i : ι, ∑ j : ι,
          ((w • (1 : Matrix ι ι ℂ) - A)⁻¹ i j) • Matrix.single i j (1 : ℂ) := by
    ext w a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb
        simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hdiff_at : DifferentiableAt ℂ (fun w : ℂ ↦ (w • (1 : Matrix ι ι ℂ) - A)⁻¹) z := by
    rw [hdecomp]
    refine DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ ?_
    exact (h_entry_diff i j).smul_const (Matrix.single i j (1 : ℂ))
  exact hdiff_at.differentiableWithinAt

private lemma circleIntegral_pow_smul_resolvent (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1) {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) = A ^ k := by
  let R : ℝ := max r (‖A‖ + 2)
  have hrR : r ≤ R := le_max_left _ _
  have hRA : ‖A‖ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR_pos : 0 < R := (zero_lt_one.trans hr).trans_le hrR
  have hdeform :
      (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        ∮ z in C((0 : ℂ), R), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
    refine circleIntegral_eq_of_differentiableOn_annulus (zero_lt_one.trans hr) hrR
      (spectrum.isClosed A).isOpen_compl ?_ ?_
    · intro z hz1 _ hmem
      have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
      linarith
    · exact (differentiableOn_id.pow k).smul (differentiableOn_resolvent_compl_spectrum A)
  rw [hdeform]
  let partialSum : ℕ → ℂ → Matrix ι ι ℂ :=
    fun N z ↦ ∑ m ∈ Finset.range N, (z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m
  have hterm_eq (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
      z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹ =
        ∑' m : ℕ, (z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m := by
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz_norm ▸ hR_pos)
    have hpow_le (m : ℕ) : ‖(z⁻¹ • A) ^ m‖ ≤ (‖A‖ / R) ^ m := by
      calc
        ‖(z⁻¹ • A) ^ m‖ ≤ ‖z⁻¹ • A‖ ^ m := by
          induction m with
          | zero => simp [Matrix.l2_opNorm_one_le]
          | succ m ih =>
            rw [pow_succ, pow_succ]
            exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        _ = (‖A‖ / R) ^ m := by
          rw [norm_smul, norm_inv, hz_norm, div_eq_inv_mul]
    have hgeom : Summable (fun m : ℕ ↦ (‖A‖ / R) ^ m) :=
      summable_geometric_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le)
        ((div_lt_one hR_pos).mpr hRA)
    have hsum1 : Summable (fun m : ℕ ↦ (z⁻¹ • A) ^ m) :=
      Summable.of_norm_bounded hgeom hpow_le
    have hmul_S : (1 - z⁻¹ • A) * (∑' m : ℕ, (z⁻¹ • A) ^ m) = 1 := by
      have htend :
          Tendsto (fun N ↦ (1 - z⁻¹ • A) * ∑ m ∈ Finset.range N, (z⁻¹ • A) ^ m) atTop
            (𝓝 ((1 - z⁻¹ • A) * ∑' m : ℕ, (z⁻¹ • A) ^ m)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.comp
          hsum1.hasSum.tendsto_sum_nat
      have htele (N : ℕ) :
          (1 - z⁻¹ • A) * ∑ m ∈ Finset.range N, (z⁻¹ • A) ^ m = 1 - (z⁻¹ • A) ^ N := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul,
            ← pow_succ']
          abel
      have h0 : Tendsto (fun N ↦ (z⁻¹ • A) ^ N) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow_le
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le)
            ((div_lt_one hR_pos).mpr hRA))
      exact tendsto_nhds_unique htend (by simpa [htele] using tendsto_const_nhds.sub h0)
    have hinv_eq : (z • (1 : Matrix ι ι ℂ) - A)⁻¹ =
        z⁻¹ • ∑' m : ℕ, (z⁻¹ • A) ^ m := by
      refine Matrix.inv_eq_right_inv ?_
      have hfac : z • (1 : Matrix ι ι ℂ) - A = z • (1 - z⁻¹ • A) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
      rw [hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
        hmul_S]
    rw [hinv_eq, smul_smul, ← tsum_const_smul'' (z ^ k * z⁻¹)]
    refine tsum_congr fun m ↦ ?_
    rw [smul_pow, smul_smul]
    congr 1
    rw [zpow_sub₀ hz_ne, zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast, zpow_one, inv_pow]
    ring
  have hunif :
      TendstoUniformlyOn partialSum (fun z ↦ z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) atTop
        (Metric.sphere (0 : ℂ) R) := by
    have hq_lt : ‖A‖ / R < 1 := (div_lt_one hR_pos).mpr hRA
    have hbound_m (m : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
        ‖(z ^ ((k : ℤ) - (m : ℤ) - 1)) • A ^ m‖ ≤ R ^ k / R * (‖A‖ / R) ^ m := by
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hApow : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
        induction m with
        | zero => simpa using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)
        | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))
      rw [norm_smul, norm_zpow, hz_norm, zpow_sub₀ hR_pos.ne', zpow_sub₀ hR_pos.ne',
        zpow_natCast, zpow_natCast, zpow_one]
      calc
        R ^ k / R ^ m / R * ‖A ^ m‖ ≤ R ^ k / R ^ m / R * ‖A‖ ^ m :=
          mul_le_mul_of_nonneg_left hApow (by positivity)
        _ = R ^ k / R * (‖A‖ / R) ^ m := by rw [div_pow]; ring
    have hsumm : Summable (fun m : ℕ ↦ R ^ k / R * (‖A‖ / R) ^ m) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg A) hR_pos.le) hq_lt).mul_left _
    have htend := tendstoUniformlyOn_tsum_nat hsumm hbound_m
    refine htend.congr_right fun z hz ↦ (hterm_eq z hz).symm
  have hcont_N (N : ℕ) : ContinuousOn (partialSum N) (Metric.sphere (0 : ℂ) R) := by
    induction N with
    | zero => simpa [partialSum] using continuousOn_const
    | succ N ih =>
      have heq : partialSum (N + 1) =
          fun z ↦ partialSum N z + (z ^ ((k : ℤ) - (N : ℤ) - 1)) • A ^ N := by
        ext z
        simp only [partialSum, Finset.sum_range_succ]
      rw [heq]
      refine ih.add ((continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl ?_).smul continuousOn_const)
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact norm_pos_iff.mp (hz_norm ▸ hR_pos)
  have htend_int :=
    hunif.tendsto_circleIntegral_of_continuousOn hR_pos.le (Filter.Eventually.of_forall hcont_N)
  have hval_N (N : ℕ) (hN : k < N) :
      (∮ z in C((0 : ℂ), R), partialSum N z) = (2 * Real.pi * Complex.I : ℂ) • A ^ k := by
    have hint_m (m : ℕ) :
        CircleIntegrable (fun z : ℂ ↦ z ^ ((k : ℤ) - (m : ℤ) - 1) • A ^ m) 0 R := by
      refine ContinuousOn.circleIntegrable hR_pos.le ?_
      refine (continuousOn_id.zpow₀ _ fun z hz ↦ Or.inl ?_).smul continuousOn_const
      have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      exact norm_pos_iff.mp (hz_norm ▸ hR_pos)
    have hsum_ci :
        (∮ z in C((0 : ℂ), R), partialSum N z) =
          ∑ m ∈ Finset.range N, ∮ z in C((0 : ℂ), R),
            z ^ ((k : ℤ) - (m : ℤ) - 1) • A ^ m :=
      circleIntegral.integral_fun_sum (fun m _ ↦ hint_m m)
    rw [hsum_ci, Finset.sum_eq_single k]
    · have hexp : ((k : ℤ) - (k : ℤ) - 1) = -1 := by omega
      simp only [hexp, _root_.zpow_neg_one]
      rw [circleIntegral.integral_smul_const]
      simpa using congrArg (· • A ^ k) (circleIntegral.integral_sub_center_inv (0 : ℂ) hR_pos.ne')
    · intro m _ hmk
      rw [circleIntegral.integral_smul_const]
      have hne : ((k : ℤ) - (m : ℤ) - 1) ≠ -1 := by omega
      have h0 := circleIntegral.integral_sub_zpow_of_ne hne (0 : ℂ) (0 : ℂ) R
      simp only [sub_zero] at h0
      rw [h0, zero_smul]
    · intro hk_not
      exact absurd (Finset.mem_range.mpr hN) hk_not
  have heq_int :
      (∮ z in C((0 : ℂ), R), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        (2 * Real.pi * Complex.I : ℂ) • A ^ k := by
    refine tendsto_nhds_unique htend_int ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    exact (hval_N N hN).symm
  rw [heq_int, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Kreiss Matrix Theorem (Spijker 1991 upper bound)**:
if `spectrum ℂ A ⊆ Metric.closedBall 0 1` and the discrete Kreiss resolvent quotient
`(|z| - 1) * ‖(z I - A)⁻¹‖` is bounded above on `{|z| > 1}`, then for every `k : ℕ`,
`‖A ^ k‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A`. -/
theorem kreiss_upper_spijker_power_bound (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖}))
    (k : ℕ) :
    ‖A ^ k‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by
  by_cases hempty : IsEmpty ι
  · rw [Subsingleton.elim (A ^ k) 0, norm_zero]
    simp [Fintype.card_eq_zero]
  · have hnonempty : Nonempty ι := not_isEmpty_iff.mp hempty
    have hK_ge1 : 1 ≤ kreissConstant A := one_le_kreissConstant_of_bddAbove A hbdd
    have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by
      simp [Real.one_le_exp zero_le_one]
    rcases eq_or_ne k 0 with rfl | hk_ne
    · rw [pow_zero]
      calc
        ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        _ = 1 * 1 * 1 := by ring
        _ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by gcongr
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
      let r : ℝ := 1 + 1 / (k : ℝ)
      have hr1 : 1 < r := by
        simp only [r]
        linarith [one_div_pos.mpr hk_pos]
      have hr_pos : 0 < r := zero_lt_one.trans hr1
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      by_cases hAkx : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x = 0
      · rw [hAkx, norm_zero]
        positivity
      · have hx_ne : x ≠ 0 := fun h0 ↦ hAkx (by simp [h0])
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
        let u : EuclideanSpace ℂ ι := ((‖x‖ : ℂ)⁻¹) • x
        have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        let v : EuclideanSpace ℂ ι := (A ^ k).toEuclideanLin u
        have hv_ne : v ≠ 0 := by
          intro hv0
          apply hAkx
          rw [Matrix.toEuclideanCLM_apply]
          have hxu : x = (‖x‖ : ℂ) • u := by
            simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
          conv_lhs => rw [hxu]
          rw [map_smul]
          change (‖x‖ : ℂ) • v = 0
          rw [hv0, smul_zero]
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        let y : EuclideanSpace ℂ ι := ((‖v‖ : ℂ)⁻¹) • v
        have hy_norm : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hv_pos.ne']
        have hnorm_eq : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x‖ =
            ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖ * ‖x‖ := by
          have hinner : ⟪y, v⟫_ℂ = (‖v‖ : ℂ) := by
            simp only [y, inner_smul_left, inner_self_eq_norm_sq_to_K,
              RCLike.ofReal_eq_complex_ofReal, map_inv₀, Complex.conj_ofReal]
            field_simp [Complex.ofReal_ne_zero.mpr hv_pos.ne']
          have hv_scale : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A ^ k)) x‖ = ‖v‖ * ‖x‖ := by
            rw [Matrix.toEuclideanCLM_apply]
            have hxu : x = (‖x‖ : ℂ) • u := by
              simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
            conv_lhs => rw [hxu]
            rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
            ring
          rw [hv_scale, show (A ^ k).toEuclideanLin u = v from rfl, hinner, Complex.norm_real,
            Real.norm_eq_abs, abs_norm]
        rw [hnorm_eq]
        refine mul_le_mul_of_nonneg_right ?_ hx_pos.le
        let f : ℂ → ℂ := fun z ↦ ⟪y, (z • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u⟫_ℂ
        let L : Matrix ι ι ℂ →L[ℂ] ℂ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun B ↦ ⟪y, B.toEuclideanLin u⟫_ℂ
              map_add' := fun B₁ B₂ ↦ by simp [map_add, inner_add_right]
              map_smul' := fun c B ↦ by simp [map_smul, inner_smul_right] }
        have hL_apply (B : Matrix ι ι ℂ) : L B = ⟪y, B.toEuclideanLin u⟫_ℂ := rfl
        have hf_eq (z : ℂ) : f z = L ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) := rfl
        have hcauchy :
            ⟪y, (A ^ k).toEuclideanLin u⟫_ℂ =
              (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C((0 : ℂ), r), z ^ k * f z := by
          have hM := congrArg L (circleIntegral_pow_smul_resolvent A hspec hr1 k)
          rw [map_smul] at hM
          have hint :
              CircleIntegrable (fun z : ℂ ↦ z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) 0 r := by
            refine ContinuousOn.circleIntegrable hr_pos.le ?_
            refine (continuousOn_id.pow k).smul ?_
            refine (differentiableOn_resolvent_compl_spectrum A).continuousOn.mono
              fun z hz hmem ↦ ?_
            have hle : ‖z‖ ≤ 1 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
            have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            linarith
          have hcomm :
              L (∮ z in C((0 : ℂ), r), z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
                ∮ z in C((0 : ℂ), r), L (z ^ k • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) := by
            simp only [circleIntegral]
            rw [← L.intervalIntegral_comp_comm hint.out]
            congr 1
            ext θ
            simp
          rw [hcomm, hL_apply] at hM
          simpa only [smul_eq_mul, map_smul, hf_eq] using hM.symm
        have hf_diff : DifferentiableOn ℂ f (spectrum ℂ A)ᶜ := by
          have : f = fun z ↦ L ((z • (1 : Matrix ι ι ℂ) - A)⁻¹) := funext hf_eq
          rw [this]
          exact L.differentiable.comp_differentiableOn (differentiableOn_resolvent_compl_spectrum A)
        have hopen_compl : IsOpen (spectrum ℂ A)ᶜ := (spectrum.isClosed A).isOpen_compl
        have hsphere_compl : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ∈ (spectrum ℂ A)ᶜ := by
          intro z hz hmem
          have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
          have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          linarith
        have hibp :
            (∮ z in C((0 : ℂ), r), z ^ k * f z) =
              -((k + 1 : ℂ)⁻¹) * (∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z) := by
          have hzero :=
            circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr_pos.le
              (f := fun z : ℂ ↦ (z ^ (k + 1) / (k + 1 : ℂ)) * f z)
              (f' := fun z : ℂ ↦ z ^ k * f z + (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z)
              (fun z hz ↦ by
                have hda : HasDerivAt f (deriv f z) z :=
                  (hf_diff.differentiableAt (hopen_compl.mem_nhds (hsphere_compl z hz))).hasDerivAt
                have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (k + 1) / (k + 1 : ℂ)) (z ^ k) z := by
                  have h1 := (hasDerivAt_pow (k + 1) z).div_const ((k + 1 : ℂ))
                  have hne : ((k + 1 : ℂ)) ≠ 0 := Nat.cast_add_one_ne_zero k
                  convert h1 using 1
                  push_cast
                  field_simp [hne]
                exact (hpow.mul hda).hasDerivWithinAt)
          have hint1 : CircleIntegrable (fun z : ℂ ↦ z ^ k * f z) 0 r :=
            ((continuousOn_id.pow k).mul
              (hf_diff.continuousOn.mono hsphere_compl)).circleIntegrable hr_pos.le
          have hint2 :
              CircleIntegrable (fun z : ℂ ↦ (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z) 0 r :=
            (((continuousOn_id.pow (k + 1)).div_const _).mul
              (((hf_diff.analyticOnNhd hopen_compl).deriv.continuousOn).mono
                hsphere_compl)).circleIntegrable hr_pos.le
          rw [circleIntegral.integral_add hint1 hint2] at hzero
          have hpull :
              (∮ z in C((0 : ℂ), r), (z ^ (k + 1) / (k + 1 : ℂ)) * deriv f z) =
                ((k + 1 : ℂ)⁻¹) * (∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z) := by
            rw [← circleIntegral.integral_const_mul]
            refine circleIntegral.integral_congr hr_pos.le fun z _ ↦ ?_
            ring
          rw [hpull] at hzero
          linear_combination hzero
        obtain ⟨p, q, hp_deg, hq_deg, hq_eval, hrat⟩ :=
          exists_rational_rep_resolvent_inner A y u
        have hq_ne (θ : ℝ) : q.eval (circleMap 0 r θ) ≠ 0 := by
          rw [hq_eval]
          have hnot : circleMap 0 r θ ∉ spectrum ℂ A :=
            hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)
          have hunit : IsUnit (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A) := by
            simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hnot
          exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
        have hf_bound (θ : ℝ) :
            ‖p.eval (circleMap 0 r θ) / q.eval (circleMap 0 r θ)‖ ≤
              kreissConstant A / (r - 1) := by
          have hnot : circleMap 0 r θ ∉ spectrum ℂ A :=
            hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)
          rw [← hrat _ hnot]
          have hnorm_cm : ‖circleMap 0 r θ‖ = r := by
            rw [norm_circleMap_zero, abs_of_pos hr_pos]
          have hres_le : ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ ≤
              kreissConstant A / (r - 1) := by
            have hK_le := le_kreissConstant_of_bddAbove A hbdd (hnorm_cm ▸ hr1)
            rw [hnorm_cm] at hK_le
            exact (le_div_iff₀' (sub_pos.mpr hr1)).mpr hK_le
          calc
            ‖⟪y, (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u⟫_ℂ‖
                ≤ ‖y‖ * ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹.toEuclideanLin u‖ :=
              norm_inner_le_norm _ _
            _ ≤ 1 * (‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ * ‖u‖) := by
              rw [hy_norm, ← Matrix.toEuclideanCLM_apply]
              gcongr
              simpa [Matrix.l2_opNorm_toEuclideanCLM] using
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                  (circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹).le_opNorm u
            _ = ‖(circleMap 0 r θ • (1 : Matrix ι ι ℂ) - A)⁻¹‖ := by rw [hu_norm]; ring
            _ ≤ kreissConstant A / (r - 1) := hres_le
        have hspijker :=
          spijker_rational_arc_length_le hp_deg hq_deg hr_pos
            (div_nonneg (kreissConstant_nonneg A) (sub_pos.mpr hr1).le) hq_ne hf_bound
        have hderiv_match (θ : ℝ) :
            ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (k + 1) * deriv f (circleMap 0 r θ))‖ =
              r ^ (k + 1) *
                ‖deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ := by
          have hchain_d :
              HasDerivAt (fun t : ℝ ↦ f (circleMap 0 r t))
                (deriv f (circleMap 0 r θ) * deriv (circleMap 0 r) θ) θ := by
            have hda : HasDerivAt f (deriv f (circleMap 0 r θ)) (circleMap 0 r θ) :=
              (hf_diff.differentiableAt (hopen_compl.mem_nhds
                (hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le θ)))).hasDerivAt
            have hcm : HasDerivAt (circleMap 0 r) (deriv (circleMap 0 r) θ) θ :=
              (hasDerivAt_circleMap 0 r θ).congr_deriv (deriv_circleMap 0 r θ).symm
            exact (hda.scomp θ hcm).congr_deriv (by simp [smul_eq_mul, mul_comm])
          have hfeq_rat : (fun t : ℝ ↦ f (circleMap 0 r t)) =
              fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t) :=
            funext fun t ↦ hrat _ (hsphere_compl _ (circleMap_mem_sphere 0 hr_pos.le t))
          have hd_eq :
              deriv (fun t : ℝ ↦ p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ =
                deriv f (circleMap 0 r θ) * deriv (circleMap 0 r) θ := by
            rw [← hfeq_rat]
            exact hchain_d.deriv
          rw [hd_eq, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_circleMap_zero,
            abs_of_pos hr_pos]
          ring
        have hnorm_ibp :
            ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖ ≤
              (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                (Fintype.card ι : ℝ) * kreissConstant A := by
          rw [hcauchy, hibp, norm_mul, norm_mul, norm_inv, norm_neg, norm_inv]
          have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
            simp [abs_of_pos Real.pi_pos]
          have hk1_norm : ‖((k + 1 : ℂ))‖ = (k + 1 : ℝ) := by
            rw [show ((k + 1 : ℂ)) = (((k + 1 : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by positivity)]
          rw [hpi_norm, hk1_norm]
          have hint_le :
              ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖ ≤
                r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                  (kreissConstant A / (r - 1))) := by
            calc
              ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖
                  ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
                      ‖deriv (circleMap 0 r) θ •
                        ((circleMap 0 r θ) ^ (k + 1) * deriv f (circleMap 0 r θ))‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by positivity)
              _ = r ^ (k + 1) * ∫ θ in (0 : ℝ)..2 * Real.pi,
                    ‖deriv (fun t : ℝ ↦
                      p.eval (circleMap 0 r t) / q.eval (circleMap 0 r t)) θ‖ := by
                simp_rw [hderiv_match]
                rw [intervalIntegral.integral_const_mul]
              _ ≤ r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                    (kreissConstant A / (r - 1))) :=
                mul_le_mul_of_nonneg_left hspijker (pow_nonneg hr_pos.le _)
          calc
            (2 * Real.pi)⁻¹ * ((k + 1 : ℝ)⁻¹ * ‖∮ z in C((0 : ℂ), r), z ^ (k + 1) * deriv f z‖)
                ≤ (2 * Real.pi)⁻¹ * ((k + 1 : ℝ)⁻¹ *
                    (r ^ (k + 1) * (2 * Real.pi * (Fintype.card ι : ℝ) *
                      (kreissConstant A / (r - 1))))) := by
              gcongr
            _ = (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                  (Fintype.card ι : ℝ) * kreissConstant A := by
              have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
              have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
              have hr1_ne : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
              field_simp [hpi_ne, hk1_ne, hr1_ne]
        have hfactor_le : r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1)) ≤ Real.exp 1 := by
          have hsimp : r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1)) = (1 + 1 / (k : ℝ)) ^ k := by
            have hr_eq : r = (k + 1 : ℝ) / (k : ℝ) := by
              simp only [r]
              field_simp [hk_pos.ne']
            have hr1_eq : r - 1 = 1 / (k : ℝ) := by simp [r]
            rw [pow_succ, hr1_eq]
            conv_lhs => rw [hr_eq]
            have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hk_pos.ne', hk1_ne]
          rw [hsimp]
          calc
            (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
            _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
        calc
          ‖⟪y, (A ^ k).toEuclideanLin u⟫_ℂ‖
              ≤ (r ^ (k + 1) / ((k + 1 : ℝ) * (r - 1))) *
                  (Fintype.card ι : ℝ) * kreissConstant A := hnorm_ibp
          _ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by
            gcongr

/-- **Kreiss Matrix Theorem (two-sided discrete-stability sandwich)**:
under the Kreiss resolvent condition (`spectrum ℂ A ⊆ closedBall 0 1` and bounded Kreiss resolvent
quotient), the power norms `‖A ^ k‖` are uniformly bounded and satisfy
`kreissConstant A ≤ sup_{k ≥ 0} ‖A ^ k‖ ≤ Real.exp 1 * |ι| * kreissConstant A`. -/
theorem kreiss_matrix_theorem_sandwich (A : Matrix ι ι ℂ)
    (hspec : spectrum ℂ A ⊆ Metric.closedBall (0 : ℂ) 1)
    (hbdd : BddAbove
      ((fun z : ℂ ↦ (‖z‖ - 1) * ‖(z • (1 : Matrix ι ι ℂ) - A)⁻¹‖) '' {z : ℂ | 1 < ‖z‖})) :
    BddAbove (Set.range fun k : ℕ ↦ ‖A ^ k‖) ∧
      kreissConstant A ≤ sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) ∧
      sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) ≤
        Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A := by
  have hpow_le : ∀ k : ℕ, ‖A ^ k‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A :=
    kreiss_upper_spijker_power_bound A hspec hbdd
  have hbdd_pow : BddAbove (Set.range fun k : ℕ ↦ ‖A ^ k‖) :=
    ⟨Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A,
      by rintro _ ⟨k, rfl⟩; exact hpow_le k⟩
  have hsup_nonneg : 0 ≤ sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) :=
    Real.sSup_nonneg (by rintro _ ⟨k, rfl⟩; exact norm_nonneg _)
  have hpow_le_sup (k : ℕ) : ‖A ^ k‖ ≤ sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) :=
    le_csSup hbdd_pow ⟨k, rfl⟩
  have hlower : kreissConstant A ≤ sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) :=
    (kreiss_lower_power_norm_bound A hsup_nonneg hpow_le_sup).2.2
  have hbound_nonneg : 0 ≤ Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg 1) (Nat.cast_nonneg _)) (kreissConstant_nonneg A)
  have hupper : sSup (Set.range fun k : ℕ ↦ ‖A ^ k‖) ≤
      Real.exp 1 * (Fintype.card ι : ℝ) * kreissConstant A :=
    Real.sSup_le (by rintro _ ⟨k, rfl⟩; exact hpow_le k) hbound_nonneg
  exact ⟨hbdd_pow, hlower, hupper⟩

end KreissUpperBound

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete witness on the `2 × 2` identity matrix showing that the Kreiss lower bound
`1 ≤ kreissConstant 1 ≤ 1` is sharp (`kreissConstant (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1`). -/
theorem kreissConstant_one_fin_two_witness :
    kreissConstant (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have hpow : ∀ k : ℕ, ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) ^ k‖ ≤ 1 := by
    intro k
    rw [one_pow]
    exact Matrix.l2_opNorm_one_le
  have hlow := kreiss_lower_power_norm_bound (1 : Matrix (Fin 2) (Fin 2) ℂ) zero_le_one hpow
  exact le_antisymm hlow.2.2 (one_le_kreissConstant_of_bddAbove _ hlow.2.1)

/-- Non-normal `2 × 2` Jordan nilpotent witness `J = !![0, 1; 0, 0]`: `0` is its unique
eigenvalue, yet for `ε = 1 / 4` the point `z = 1 / 3` satisfies `‖z - 0‖ > ε` while
`z ∈ epsPseudospectrum J ε` (demonstrating strict enlargement beyond `spectrum + ball 0 ε` for
non-normal matrices). -/
theorem jordan_shift_pseudospectrum_strict_enlargement_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    spectrum ℂ J = {0} ∧
      (1 / 3 : ℂ) ∈ epsPseudospectrum J (1 / 4) ∧
      (1 / 3 : ℂ) ∉ spectrum ℂ J + Metric.ball (0 : ℂ) (1 / 4) := by
  intro J
  have hspec : spectrum ℂ J = {0} := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, Set.mem_singleton_iff, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J,
      Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_false, and_true,
      ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, mul_eq_zero, or_self]
  refine ⟨hspec, ?_, ?_⟩
  · rw [epsPseudospectrum, Matrix.mem_pseudospectrum_iff_exists_norm_one]
    refine ⟨by norm_num, ?_⟩
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3, 1]
    have hv_norm_sq : ‖v‖ ^ 2 = 10 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two]
      norm_num
    have hv_pos : 0 < ‖v‖ := by
      have hsq : 0 < ‖v‖ ^ 2 := by linarith
      exact lt_of_le_of_ne (norm_nonneg v) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
    let u : EuclideanSpace ℂ (Fin 2) := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hact_sq : ‖((1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).toEuclideanLin v‖ ^ 2 =
        1 / 9 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, J, v, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hact_u : ‖((1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).toEuclideanLin u‖ ^ 2 =
        1 / 90 := by
      rw [show u = ((‖v‖ : ℂ)⁻¹) • v from rfl, map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_norm, mul_pow, inv_pow, hv_norm_sq, hact_sq]
      norm_num
    refine ⟨u, hu_norm, ?_⟩
    have hsq_lt :
        ‖((1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).toEuclideanLin u‖ ^ 2 <
          (1 / 4 : ℝ) ^ 2 := by
      rw [hact_u]; norm_num
    nlinarith [norm_nonneg (((1 / 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).toEuclideanLin u)]
  · rw [hspec]
    rintro ⟨a, ha, b, hb, hab⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp only [zero_add] at hab
    rw [hab, Metric.mem_ball, dist_zero_right] at hb
    norm_num at hb

end Witnesses

end NumericalAnalysis.EigenPerturbation
