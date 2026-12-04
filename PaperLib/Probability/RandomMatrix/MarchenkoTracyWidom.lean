/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.EdgeUniversality
public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import PaperLib.Probability.RandomMatrix.PasturRate
import PaperLib.Probability.RandomMatrix.SemicircleLaw
import PaperLib.Probability.RandomMatrixUniversality.BulkUniversality
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof

/-!
# Wigner Semicircle, Marchenko–Pastur ESD/Stieltjes, Determinantal Kernels, and Tracy–Widom Laws

Unified random-matrix foundation under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) bridging `TauCeti.Probability` and `PaperLib`:

1. **Wigner Semicircle Bridge
   (`PaperLib.Probability.RandomMatrix.wigner_semicircle_resolvent_fixedPoint`,
   `PaperLib.Probability.RandomMatrix.wigner_semicircle_stieltjes_and_esd_bridge`)**:
   Stieltjes resolvent quadratic fixed-point characterization on `ℂ⁺`, quantitative
   $O((n + 1)^{-1/2})$ expected Stieltjes convergence rate (`TauCeti.Probability.semicircleReal`),
   and almost-sure weak empirical spectral measure convergence for Wigner matrices.
2. **Marchenko–Pastur Sample-Covariance Stieltjes & ESD Convergence
   (`PaperLib.Probability.RandomMatrix.marchenkoPastur_stieltjes_and_moments_bridge`,
   `PaperLib.Probability.RandomMatrix.tendsto_integral_resolventTransform_sampleCovariance`,
   `PaperLib.Probability.RandomMatrix.sampleCovariance_tendsto_ae_marchenkoPastur`)**:
   equivalence between `ProbabilityTheory.marchenkoPasturMeasure` and
   `TauCeti.Probability.marchenkoPastur`, Stieltjes quadratic equation above the upper edge, first
   two moments, expected resolvent convergence, and almost-sure weak ESD convergence of isotropic
   sample covariance matrices `Matrix.sampleCovariance` to `marchenkoPasturMeasure c` (and the
   `TauCeti` carrier).
3. **GUE/GOE Determinantal Sine/Airy Kernels and Tracy–Widom Edge Scaling
   (`PaperLib.Probability.RandomMatrix.gue_goe_sine_kernel_bulk_universality`,
   `PaperLib.Probability.RandomMatrix.airyKernel_wronskian_and_shift_bridge`,
   `PaperLib.Probability.RandomMatrix.goe_gue_tracy_widom_edge_universality`)**:
   positive-semidefiniteness, `[0, 1]` correlation bounds, and quadratic level repulsion of
   `sineKernelMatrix`, bulk sine-kernel $k$-point correlation convergence for GUE and complex
   Hermitian asymptotic generalized Wigner ensembles, $2 \times 2$ GOE/GUE gap laws, Airy
   Wronskian and shift-integral identities for `airyKernel`, and $N^{2/3}(\lambda_1 - 2)$
   convergence to `tracyWidomGOECdf` (`F₁`) and `tracyWidomGUECdf` (`F₂`) at both upper and lower
   edges.

Inline `example` blocks also verify positive realizations (Rademacher Wigner rate, nested
Rademacher Marchenko–Pastur array, $2 \times 2$ GOE/GUE edge expectations, Airy diagonal
positivity) and sharpness counterexamples (`γ = -1`, uniform diagonal bulk failure, and heavy-tailed
$\alpha \in (2, 4)$ Pareto fourth-moment failure).

## Main results

* `PaperLib.Probability.RandomMatrix.wigner_semicircle_resolvent_fixedPoint`,
  `PaperLib.Probability.RandomMatrix.wigner_semicircle_stieltjes_and_esd_bridge`.
* `PaperLib.Probability.RandomMatrix.marchenkoPastur_stieltjes_and_moments_bridge`,
  `PaperLib.Probability.RandomMatrix.tendsto_integral_resolventTransform_sampleCovariance`,
  `PaperLib.Probability.RandomMatrix.sampleCovariance_tendsto_ae_marchenkoPastur`.
* `PaperLib.Probability.RandomMatrix.gue_goe_sine_kernel_bulk_universality`,
  `PaperLib.Probability.RandomMatrix.airyKernel_wronskian_and_shift_bridge`,
  `PaperLib.Probability.RandomMatrix.goe_gue_tracy_widom_edge_universality`.

## References

* V. A. Marchenko and L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*
  (1967), Mat. Sb 72, 507--536, doi:10.1070/sm1967v001n04abeh001994, MR208649.
* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices* (2010),
  Cambridge Studies in Advanced Mathematics 118, Chapters 2 & 3, doi:10.1017/cbo9780511801334, ISBN
  978-0-521-19452-5.
* Z. D. Bai and J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices* (2010),
  Springer, Chapters 3 & 4, doi:10.1007/978-1-4419-0661-8, ISBN 978-1-4419-0660-1.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace PaperLib.Probability.RandomMatrix

/-! ### 1. Wigner Semicircle Resolvent and Empirical Spectral Measure Bridge -/

section WignerSemicircleBridge

/-- **Wigner Semicircle Resolvent Fixed-Point Characterization**: for `a : ℝ`, `v : ℝ≥0`, and
`z : ℂ` with `0 < z.im`, `w = resolventTransform (TauCeti.Probability.semicircleReal a v) z`
is uniquely characterized by `0 < w.im` and `(v : ℂ) * (w * w) + (z - a) * w + 1 = 0`,
with explicit value `((√5 - 1) / 2 : ℝ) * I` at `(a, v, z) = (0, 1, I)`. -/
theorem wigner_semicircle_resolvent_fixedPoint (a : ℝ) (v : ℝ≥0) {z : ℂ} (hz : 0 < z.im) :
    (∀ w : ℂ, w = resolventTransform (TauCeti.Probability.semicircleReal a v) z ↔
      0 < w.im ∧ (v : ℂ) * (w * w) + (z - a) * w + 1 = 0) ∧
    resolventTransform (TauCeti.Probability.semicircleReal 0 1) I = ((√5 - 1) / 2 : ℝ) * I :=
  ⟨fun _ ↦ TauCeti.Probability.eq_resolventTransform_semicircleReal_iff hz,
    TauCeti.Probability.resolventTransform_semicircleReal_zero_one_I⟩

/-- **Wigner Semicircle Stieltjes Rate and Almost-Sure ESD Bridge**: for any Wigner array
`(ξ, η)` with independent centered entries, off-diagonal variance `v`, bounded fourth moments
`M₄`, and bounded diagonal second moments `M₂`, the expected Stieltjes transform converges at
rate $O((n + 1)^{-1/2})$ to `resolventTransform (TauCeti.Probability.semicircleReal 0 v) z`,
and the empirical spectral measures converge weakly almost surely to
`TauCeti.Probability.semicircleReal 0 v`. -/
theorem wigner_semicircle_stieltjes_and_esd_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ≥0} {M2 M4 : ℝ}
    {ξ : TauCeti.StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) :
    (∀ (n : ℕ) (z : ℂ), 0 < z.im →
      ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
            (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
          resolventTransform (TauCeti.Probability.semicircleReal 0 v) z‖ ≤
        (‖z‖ + (v : ℝ) / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
          (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦
        (wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)))
      atTop (𝓝 ⟨TauCeti.Probability.semicircleReal 0 v, inferInstance⟩)) :=
  ⟨fun n _ hz ↦
      PaperLib.Probability.norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
        hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz,
    TauCeti.Probability.ae_tendsto_spectralMeasure_wignerMatrix
      hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2⟩

end WignerSemicircleBridge

/-! ### 2. Marchenko–Pastur Sample-Covariance Stieltjes and ESD Convergence -/

section MarchenkoPasturBridge

/-- **Marchenko–Pastur Law, Stieltjes Equation, and Moments Bridge**: for `γ : ℝ≥0`,
`marchenkoPasturMeasure γ` coincides with `TauCeti.Probability.marchenkoPastur γ`, satisfies the
Stieltjes quadratic fixed-point equation `γ * z * m^2 + (z + γ - 1) * m + 1 = 0` above the
upper edge `(1 + √γ)^2`, has first moment `1`, and has second moment `1 + γ`. -/
theorem marchenkoPastur_stieltjes_and_moments_bridge (γ : ℝ≥0) :
    marchenkoPasturMeasure γ = TauCeti.Probability.marchenkoPastur γ ∧
    (∀ z : ℝ, marchenkoPasturUpperEdge γ < z →
      resolventTransform (marchenkoPasturMeasure γ) z = marchenkoPasturStieltjes γ z ∧
      (γ : ℝ) * z * (marchenkoPasturStieltjes γ z) ^ 2 +
        (z + (γ : ℝ) - 1) * marchenkoPasturStieltjes γ z + 1 = 0) ∧
    (∫ x, x ∂marchenkoPasturMeasure γ = 1) ∧
    (∫ x, x ^ 2 ∂marchenkoPasturMeasure γ = 1 + (γ : ℝ)) :=
  ⟨marchenkoPasturMeasure_coe_nnreal γ,
    fun _ hz ↦ ⟨resolventTransform_marchenkoPasturMeasure_eq γ.2 hz,
      marchenkoPasturStieltjes_quad_eq γ.2 hz⟩,
    integral_id_marchenkoPasturMeasure γ.2,
    integral_sq_marchenkoPasturMeasure γ.2⟩

private lemma spectralMeasure_one_eq_dirac_one (p : ℕ) [Nonempty (Fin p)] :
    (1 : Matrix (Fin p) (Fin p) ℝ).spectralMeasure
        (Matrix.isHermitian_one (n := Fin p) (α := ℝ)) =
      ⟨Measure.dirac 1, inferInstance⟩ := by
  let h1 : (1 : Matrix (Fin p) (Fin p) ℝ).IsHermitian := Matrix.isHermitian_one
  ext s hs
  rw [ProbabilityMeasure.coe_mk, Matrix.spectralMeasure_apply _ h1 hs, Measure.dirac_apply' _ hs]
  have heig : ∀ i : Fin p, h1.eigenvalues i = (1 : ℝ) := fun i ↦ by
    have hmem := h1.eigenvalues_mem_spectrum_real i
    rwa [spectrum.one_eq, Set.mem_singleton_iff] at hmem
  simp_rw [heig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

private lemma tendsto_spectralMeasure_one_dirac_one (p : ℕ → ℕ) [∀ k, Nonempty (Fin (p k))] :
    Tendsto (fun k ↦ (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).spectralMeasure
        (Matrix.isHermitian_one (n := Fin (p k)) (α := ℝ)))
      atTop (𝓝 ⟨Measure.dirac 1, inferInstance⟩) := by
  simp_rw [spectralMeasure_one_eq_dirac_one]
  exact tendsto_const_nhds

private lemma spectralMeasure_anisotropic_one_eq {p n : ℕ} [Nonempty (Fin p)]
    (Z : Matrix (Fin p) (Fin n) ℝ) :
    (Matrix.anisotropicSampleCovariance (1 : Matrix (Fin p) (Fin p) ℝ) Z).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance 1 Z) =
      (Matrix.sampleCovariance Z).spectralMeasure (Matrix.isHermitian_sampleCovariance Z) :=
  Matrix.spectralMeasure_eq_of_charpoly_eq _ _
    ((Matrix.charpoly_anisotropicSampleCovariance_eq_mul Matrix.PosSemidef.one Z).trans
      (by rw [one_mul]))

private lemma generalizedMarchenkoPasturMeasure_dirac_one {c : ℝ} (hc : 0 < c) :
    generalizedMarchenkoPasturMeasure c (Measure.dirac 1) = marchenkoPasturMeasure c := by
  rw [generalizedMarchenkoPasturMeasure_dirac hc zero_le_one,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id from funext one_mul, Measure.map_id]

/-- **Expected Stieltjes Transform Convergence for Isotropic Sample Covariance Matrices**:
along any `IsMarchenkoPasturSchedule p n c` with `p k / n k → c > 0` and standardized independent
entries with uniformly bounded fourth moments `M₄`, at every `z ∈ ℂ⁺` the expected empirical
Stieltjes transform of `Matrix.sampleCovariance (Z k ω)` converges to
`resolventTransform (marchenkoPasturMeasure c) z`. -/
theorem tendsto_integral_resolventTransform_sampleCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hM₄ : 0 < M₄)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄)
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto
      (fun k ↦ ∫ ω,
        resolventTransform ((Matrix.sampleCovariance (Z k ω)).spectralMeasure
            (Matrix.isHermitian_sampleCovariance (Z k ω)) : Measure ℝ) z ∂P)
      atTop (𝓝 (resolventTransform (marchenkoPasturMeasure c) z)) := by
  have ht := tendsto_integral_resolventTransform_anisotropicSampleCovariance
    hS hM₄ (isCompactNonnegProbMeasure_dirac zero_le_one) zero_le_one
    (Filter.Eventually.of_forall fun _ ↦ norm_one.le) (fun _ ↦ Matrix.PosSemidef.one)
    (tendsto_spectralMeasure_one_dirac_one p) hZ hz
  rw [generalizedMarchenkoPasturMeasure_dirac_one hS.aspectRatio_pos] at ht
  refine ht.congr fun k ↦ integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  rw [spectralMeasure_anisotropic_one_eq]

/-- **Almost-Sure Marchenko–Pastur Empirical Spectral Distribution Convergence**: under the
hypotheses of `tendsto_integral_resolventTransform_sampleCovariance` and Borel–Cantelli
summability `Summable (fun k ↦ ((n k : ℝ) ^ 2)⁻¹)`, the empirical spectral measures of
`Matrix.sampleCovariance (Z k ω)` converge weakly `P`-a.s. to `marchenkoPasturMeasure c`
(equivalently `TauCeti.Probability.marchenkoPastur ⟨c, hS.aspectRatio_pos.le⟩`). -/
theorem sampleCovariance_tendsto_ae_marchenkoPastur
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (Matrix.sampleCovariance (Z k ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (Z k ω)))
      atTop
      (𝓝 ⟨marchenkoPasturMeasure c,
        isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩) := by
  have hae := anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
    hS hsum hM₄ (isCompactNonnegProbMeasure_dirac zero_le_one) zero_le_one
    (Filter.Eventually.of_forall fun _ ↦ norm_one.le) (fun _ ↦ Matrix.PosSemidef.one)
    (tendsto_spectralMeasure_one_dirac_one p) hZ
  filter_upwards [hae] with ω hω
  have hsub : (⟨generalizedMarchenkoPasturMeasure c (Measure.dirac 1),
      (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos
        (isCompactNonnegProbMeasure_dirac zero_le_one)).isProbabilityMeasure⟩ :
        ProbabilityMeasure ℝ) =
      ⟨marchenkoPasturMeasure c,
        isProbabilityMeasure_marchenkoPasturMeasure hS.aspectRatio_pos.le⟩ :=
    Subtype.ext (generalizedMarchenkoPasturMeasure_dirac_one hS.aspectRatio_pos)
  rw [hsub] at hω
  exact hω.congr fun k ↦ spectralMeasure_anisotropic_one_eq (Z k ω)

end MarchenkoPasturBridge

/-! ### 3. GUE/GOE Determinantal Sine/Airy Kernels and Tracy–Widom Edge Scaling -/

section DeterminantalSineAiryTracyWidom

/-- **Determinantal Sine-Kernel Structure and GUE/GOE Bulk Universality**:
1. For any configuration `x : Fin k → ℝ`, `sineKernelMatrix k x` is Hermitian and positive
   semidefinite, with `sineKernelCorrelation k x = det (sineKernelMatrix k x) ∈ [0, 1]` and
   quadratic level repulsion `sineKernelCorrelation 2 ![x₀, x₀ + r] = (π² / 3) r² + O(r⁴)`.
2. For GUE (`gaussianEnsemble 2`) and complex Hermitian asymptotic generalized Wigner matrices
   with uniform subexponential entry tails, expected rescaled $k$-point empirical correlations at
   bulk energies `E ∈ (-2, 2)` converge to the Dyson sine-kernel determinantal limit, while
   $2 \times 2$ GOE and GUE level spacings follow exact Rayleigh and Maxwell–Boltzmann laws. -/
theorem gue_goe_sine_kernel_bulk_universality :
    (∀ (k : ℕ) (x : Fin k → ℝ), (sineKernelMatrix k x).PosSemidef ∧
      sineKernelCorrelation k x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x₀ : ℝ, (fun r : ℝ ↦ sineKernelCorrelation 2 ![x₀, x₀ + r] - Real.pi ^ 2 / 3 * r ^ 2)
      =O[𝓝 (0 : ℝ)] (fun r : ℝ ↦ r ^ 4)) ∧
    (∀ {E : ℝ}, E ∈ Ioo (-2 : ℝ) 2 → ∀ {k : ℕ}, 1 ≤ k →
      ∀ {O : (Fin k → ℝ) → ℝ}, Continuous O → HasCompactSupport O →
        Tendsto (fun n : ℕ ↦ ∫ g, empiricalCorrelationSum (gaussianEnsemble 2 (n + 1) g)
          (isHermitian_gaussianEnsemble 2 (n + 1) g) k E (stdSemicircleDensity E) O
          ∂(gaussianMatrixMeasure (n + 1)))
          atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x))) ∧
    (∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
      {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
      {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
      (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
      (∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B) →
      ∀ {E : ℝ}, E ∈ Ioo (-2 : ℝ) 2 → ∀ {k : ℕ}, 1 ≤ k →
      ∀ {O : (Fin k → ℝ) → ℝ}, Continuous O → HasCompactSupport O →
        Tendsto (fun n : ℕ ↦ ∫ ω, empiricalCorrelationSum (H (n + 1) ω)
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω) k E (stdSemicircleDensity E) O
          ∂(P (n + 1)))
          atTop (nhds (∫ x : Fin k → ℝ, O x * sineKernelCorrelation k x))) ∧
    (∀ r : ℝ, 0 ≤ r →
      (gaussianMatrixMeasure 2).real
        {g | (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 -
          (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 1 ≤ r} =
        1 - Real.exp (-(r ^ 2 / 4))) ∧
    (∀ r : ℝ, 0 ≤ r →
      (gaussianMatrixMeasure 2).real
        {g | (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 -
          (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 1 ≤ r} =
        Real.sqrt (2 / Real.pi) * ∫ ρ in (0 : ℝ)..r, ρ ^ 2 * Real.exp (-(ρ ^ 2 / 2))) :=
  ⟨fun k x ↦ ⟨posSemidef_sineKernelMatrix k x, sineKernelCorrelation_nonneg k x,
      sineKernelCorrelation_le_one k x⟩,
    sineKernelCorrelation_two_isBigO_pow_four,
    fun {E} hE {k} hk _ hOc hOs ↦
      gue_bulk_sine_kernel_universality (E := E) hE (k := k) hk hOc hOs,
    bulk_sine_kernel_universality,
    fun _ hr ↦ goe_two_gap_rayleigh_cdf hr,
    fun _ hr ↦ gue_two_gap_maxwell_boltzmann_cdf hr⟩

/-- **Airy Kernel Wronskian, Continuity, and Reproducing Shift-Integral Bridge**:
the Airy Wronskian satisfies `W(Ai, Bi)(z) = π⁻¹`, `airyKernel` is jointly continuous on `ℂ × ℂ`
and real-valued on `ℝ × ℝ`, and for all `x, y, L : ℝ`,
`Re(K_Ai(x, y)) - Re(K_Ai(x + L, y + L)) = ∫_{0}^{L} Ai(x + t) Ai(y + t) dt`. -/
theorem airyKernel_wronskian_and_shift_bridge :
    (∀ z : ℂ, airyWronskian TauCeti.airyAi TauCeti.airyBi z = (Real.pi : ℂ)⁻¹) ∧
    Continuous (Function.uncurry airyKernel) ∧
    (∀ x y : ℝ, (airyKernel (x : ℂ) (y : ℂ)).im = 0) ∧
    (∀ x y L : ℝ, (airyKernel (x : ℂ) (y : ℂ)).re -
      (airyKernel ((x + L : ℝ) : ℂ) ((y + L : ℝ) : ℂ)).re =
      ∫ t in (0 : ℝ)..L, Real.airyAi (x + t) * Real.airyAi (y + t)) :=
  ⟨airyWronskian_airyAi_airyBi, continuous_uncurry_airyKernel, im_airyKernel_ofReal,
    re_airyKernel_ofReal_sub_shift_eq_intervalIntegral⟩

/-- **GOE (`TW₁`) and GUE (`TW₂`) Tracy–Widom Edge Scaling and Universality**:
1. Unrescaled `GOE(n + 1)` and `GUE(n + 1)` largest eigenvalues satisfy
   `((n + 1)^{2/3}) (λ₁ - 2) ⇒ tracyWidomGOECdf` and `tracyWidomGUECdf`.
2. More generally, any real symmetric (`β = 1`) or complex Hermitian (`β = 2`) asymptotic
   generalized Wigner ensemble with uniform `(4 + ε)`-th moments converges under $N^{2/3}$ edge
   rescaling to `tracyWidomGOECdf` or `tracyWidomGUECdf` at both upper and lower spectral edges. -/
theorem goe_gue_tracy_widom_edge_universality :
    (∀ s : ℝ, Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGOECdf s))) ∧
    (∀ s : ℝ, Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure (n + 1)).real
        {g | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_gaussianEnsemble 2 (n + 1) g).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
      atTop (nhds (tracyWidomGUECdf s))) ∧
    (∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
      {c₁ c₂ c₃ ε M : ℝ}, 0 < ε → 0 < M →
      ∀ (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
      (∀ N, 0 < N → IsRealSymmetricEnsemble (H N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) →
      ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
        atTop (nhds (tracyWidomGOECdf s))) ∧
    (∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
      {c₁ c₂ c₃ ε M : ℝ}, 0 < ε → 0 < M →
      ∀ (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
      (∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) →
      ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
        atTop (nhds (tracyWidomGUECdf s))) ∧
    (∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
      {c₁ c₂ c₃ ε M : ℝ}, 0 < ε → 0 < M →
      ∀ (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
      (∀ N, 0 < N → IsRealSymmetricEnsemble (H N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) →
      ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
        atTop (nhds (tracyWidomGOECdf s))) ∧
    (∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
      {c₁ c₂ c₃ ε M : ℝ}, 0 < ε → 0 < M →
      ∀ (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
      (∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (ENNReal.ofReal (4 + ε)) (P N)) →
      (∀ N, 0 < N → ∀ i j : Fin N,
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H N ω i j‖ ^ (4 + ε) ∂(P N) ≤ M) →
      ∀ s : ℝ, Tendsto (fun n : ℕ ↦ (P (n + 1)).real {ω | ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
        (-((hW (n + 1) (Nat.succ_pos n)).isHermitian ω).eigenvalues₀ ⟨n, by simp⟩ - 2) ≤ s})
        atTop (nhds (tracyWidomGUECdf s))) :=
  ⟨goe_tracy_widom_edge_law, gue_tracy_widom_edge_law,
    tracy_widom_goe_edge_universality,
    tracy_widom_gue_edge_universality,
    fun {_} [_] P [_] H ↦ tracy_widom_goe_lower_edge_universality P H,
    fun {_} [_] P [_] H ↦ tracy_widom_gue_lower_edge_universality P H⟩

end DeterminantalSineAiryTracyWidom

/-! ### 4. Litmus Witnesses and Sharpness Counterexamples -/

section RandomMatrixWitnesses

-- Positive witness checks: Rademacher Wigner rate, nested Rademacher MP, 2x2 GOE/GUE, Airy diag.
example :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ : TauCeti.StrictUpper → Ω → ℂ)
      (η : ℕ → Ω → ℝ),
      iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P ∧
      ∀ (n : ℕ) (z : ℂ), 0 < z.im →
        ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
              (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
            resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
          (‖z‖ + 1 / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
            (1 + (Real.sqrt 2 + 3 + Real.sqrt 2) / z.im)) ∧
    (∀ᵐ ω ∂rademacherArrayMeasure, Tendsto
      (fun k ↦ (Matrix.sampleCovariance
          (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2) ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance _))
      atTop
      (𝓝 ⟨marchenkoPasturMeasure 1, isProbabilityMeasure_marchenkoPasturMeasure zero_le_one⟩)) ∧
    ((0 : ℝ) < ∫ g, (isHermitian_gaussianEnsemble 1 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2 ∧
      (0 : ℝ) < ∫ g, (isHermitian_gaussianEnsemble 2 2 g).eigenvalues₀ 0 ∂gaussianMatrixMeasure 2) ∧
    (∀ x : ℝ, x ≤ 0 → 0 < (airyKernel (x : ℂ) (x : ℂ)).re) := by
  let ν : Measure Bool := (2 : ℝ≥0)⁻¹ • Measure.dirac true + (2 : ℝ≥0)⁻¹ • Measure.dirac false
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.coe_inv, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure ((TauCeti.StrictUpper ⊕ ℕ) → Bool) := Measure.infinitePi fun _ ↦ ν
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : TauCeti.StrictUpper → ((TauCeti.StrictUpper ⊕ ℕ) → Bool) → ℂ :=
    fun ij ω ↦ (rad (ω (Sum.inl ij)) : ℂ)
  let η : ℕ → ((TauCeti.StrictUpper ⊕ ℕ) → Bool) → ℝ := fun i ω ↦ rad (ω (Sum.inr i))
  have hrad_c : Measurable fun b : Bool ↦ (rad b : ℂ) := measurable_of_finite _
  have hindep : iIndepFun (fun k : TauCeti.StrictUpper ⊕ ℕ ↦
      Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (iIndepFun_infinitePi (P := fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ ν)
      (X := fun _ (b : Bool) ↦ (rad b : ℂ)) fun _ ↦ hrad_c).congr
      fun k ↦ .of_forall fun _ ↦ by cases k <;> rfl
  have hξ_norm (ij) (ω) : ‖ξ ij ω‖ = 1 := by dsimp only [ξ, rad]; cases ω (Sum.inl ij) <;> simp
  have hη_sq (i) (ω) : η i ω ^ 2 = 1 := by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num
  have hξ_mem (ij : TauCeti.StrictUpper) : MemLp (ξ ij) 4 P := MemLp.of_bound
    (hrad_c.comp (measurable_pi_apply (Sum.inl ij))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (hξ_norm ij ω).le)
  have hη_mem (i : ℕ) : MemLp (η i) 2 P := MemLp.of_bound
    ((measurable_of_finite rad).comp (measurable_pi_apply (Sum.inr i))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num)
  have hξ_mean (ij : TauCeti.StrictUpper) : ∫ ω, ξ ij ω ∂P = 0 := by
    have hmp :=
      measurePreserving_eval_infinitePi (fun _ : TauCeti.StrictUpper ⊕ ℕ ↦ ν) (Sum.inl ij)
    have hmap := integral_map (μ := P) hmp.measurable.aemeasurable hrad_c.aestronglyMeasurable
    rw [hmp.map_eq, integral_add_measure Integrable.of_finite Integrable.of_finite] at hmap
    simpa [ξ, ν, rad] using hmap.symm
  let _ : Nonempty (TauCeti.StrictUpper ⊕ ℕ) := ⟨Sum.inr 0⟩
  have hξ_var (ij : TauCeti.StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ) := by
    simp [hξ_norm]
  have hrate (n : ℕ) (z : ℂ) (hz : 0 < z.im) :
      ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
            (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
          resolventTransform (TauCeti.Probability.semicircleReal 0 1) z‖ ≤
        (‖z‖ + 1 / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
          (1 + (Real.sqrt 2 + 3 + Real.sqrt 2) / z.im) := by
    simpa using
      PaperLib.Probability.norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
        (v := 1) zero_le_one zero_le_one hindep hξ_mem hξ_mean hξ_var (fun ij ↦ by simp [hξ_norm])
        hη_mem (fun i ↦ by simp [hη_sq]) n hz
  have hS : IsMarchenkoPasturSchedule (fun k ↦ k + 2) (fun k ↦ k + 2) 1 :=
    isMarchenkoPasturSchedule_add_two
  have hZ : ∀ k, IsStandardizedFourthMomentMatrix
      (nestedMatrixSlice rademacherNestedArray (k + 2) (k + 2)) rademacherArrayMeasure 1 :=
    fun k ↦
      IsStandardizedFourthMomentIIDArray.isStandardizedFourthMomentMatrix_nestedMatrixSlice
        isStandardizedFourthMomentIIDArray_rademacherNestedArray (k + 2) (k + 2)
  have hmp := sampleCovariance_tendsto_ae_marchenkoPastur hS summable_inv_sq_add_two zero_lt_one hZ
  exact ⟨⟨(TauCeti.StrictUpper ⊕ ℕ) → Bool, inferInstance, inferInstance, P, inferInstance,
      ξ, η, hindep, hrate⟩,
    hmp, ⟨goe_two_largest_eigenvalue_mean_pos, gue_two_largest_eigenvalue_mean_pos⟩,
    fun _ hx ↦ re_airyKernel_diag_pos_of_nonpos hx⟩

-- Sharpness counterexamples: γ = -1 MP failure, uniform diagonal bulk, Pareto α ∈ (2, 4) edge.
example :
    ¬ IsProbabilityMeasure (marchenkoPasturMeasure (-1)) ∧
    (∃ O : (Fin 1 → ℝ) → ℝ, Continuous O ∧ HasCompactSupport O ∧
      ¬ Tendsto (fun n : ℕ ↦ ∫ x, empiricalCorrelationSum (uniformDiagonalMatrix (n + 1) x)
          (isHermitian_uniformDiagonalMatrix (n + 1) x) 1 0 (stdSemicircleDensity 0) O
          ∂uniformDiagonalMeasure (n + 1))
        atTop (nhds (∫ y : Fin 1 → ℝ, O y * sineKernelCorrelation 1 y))) ∧
    (∀ α : ℝ, α ∈ Set.Ioo (2 : ℝ) 4 →
      (∀ N : ℕ, 2 ≤ N → IsGeneralizedWignerMatrix (hollowSymmMatrix N) (hollowSymmMeasure α N) 1 2 ∧
        IsRealSymmetricEnsemble (hollowSymmMatrix N)) ∧
      ¬ Integrable (fun y : ℝ ↦ |y| ^ 4) (symmParetoMeasure α) ∧
      (∀ s : ℝ, Tendsto (fun n : ℕ ↦ (hollowSymmMeasure α (n + 2)).real
        {x | ((n + 2 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((isHermitian_hollowSymmMatrix (n + 2) x).eigenvalues₀ ⟨0, by simp⟩ - 2) ≤ s})
        atTop (nhds 0))) :=
  ⟨not_isProbabilityMeasure_marchenkoPasturMeasure_neg_one,
    uniform_diagonal_bulk_universality_failure,
    fun _ hα ↦ ⟨(heavy_tailed_pareto_real_edge_failure hα).1,
      (heavy_tailed_pareto_real_edge_failure hα).2.1,
      (heavy_tailed_pareto_real_edge_failure hα).2.2.2.1⟩⟩

end RandomMatrixWitnesses

end PaperLib.Probability.RandomMatrix
