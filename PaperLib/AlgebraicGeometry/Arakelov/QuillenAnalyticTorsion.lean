/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.GradedLine
public import PaperLib.AlgebraicGeometry.Arakelov.SpectralZeta
public import PaperLib.AlgebraicGeometry.Arakelov.DolbeaultTorsion
public import PaperLib.AlgebraicGeometry.RiemannRoch.CurveDeterminant
public import PaperLib.AlgebraicGeometry.Arakelov.QuillenMetric
public import PaperLib.AlgebraicGeometry.Arakelov.DeterminantLineBundle

/-!
# Synthesis: Holomorphic Analytic Torsion, Quillen Determinants, Anomaly, and Mumford's `13 λ₁`

This module unifies heat-trace spectral zeta regularization (`SpectralZeta`), Hermitian Dolbeault
Laplacians and Ray–Singer holomorphic analytic torsion (`DolbeaultTorsion`), Knudsen–Mumford graded
Picard and curve-cohomology determinants with Deligne pairings (`GradedLine`,
`DeterminantLineBundle`), Quillen determinant metrics (`QuillenMetric`), and vector-bundle
determinant degrees on curves (`CurveDeterminant`), following D. Quillen (*Funct. Anal. Appl.*
**19** (1985), 31–34) and J.-M. Bismut, H. Gillet, and C. Soulé (*Comm. Math. Phys.* **115** (1988),
Parts I–III):

1. **Heat-Trace Torsion & Determinant Factorization**: `dolbeaultHeatTorsion`,
   `dolbeaultQuillenNorm`, `dolbeaultQuillenNormSq`, `dolbeaultQuillenLogShift`, and
   `dolbeaultQuillenGradedNorm`, proving the alternating `zetaRegDet` product formula and Quillen's
   Riemann-surface (`d = 1`) Cauchy–Riemann determinant identities.
2. **Mellin–Kähler Conformal Anomaly, Betti Cancellation & Serre–Hodge Parity**: end-to-end scaling,
   degree-weighted Betti-jump cancellation, two-fiber jump invariance, bundle rescaling, and parity.
3. **Finite-Spectrum & Supersymmetric Bridge**: closed-form `finiteSpectrumHeat` norms,
   supersymmetric telescoping, `GL_n(ℂ)` matrix cochain unit norm, and `jumpingComplexHeat`.
4. **Curve Determinant, Pluricanonical `13 λ₁` Law & Arithmetic Chow**: curve determinant
   Riemann–Roch, `pluricanonicalCurveEuler`, and `pluricanonicalProjectiveQuillenClass` (`13 λ₁`).
5. **Joint Non-Vacuity Witness & Sharpness**: simultaneous witness (`ℙ¹_ℚ`, `GradedPic ℤ[√-5]`,
   `ℂ² → ℂ³ → ℂ¹`, `shiftedWeylPoleHeat`, `GL_2(ℂ)`, `ProjectiveArithChowRing 2`) and sharpness of
   Weyl-pole subtraction and the `-1/2` Quillen exponent (`wrongSignQuillenNorm`).
6. **Knudsen–Mumford–Deligne Curve Determinant & Quillen Graded Metric Bridge**: unifies
   `curveGradedCohomologyDet`, `schemeGradedBundleDet`, and `curveTwistGradedDetMap`
   with `dolbeaultQuillenGradedNorm` and `quillenBundleScaleClass` on regular proper curves.

## Main declarations

- `AlgebraicGeometry.Arakelov.dolbeaultHeatTorsion`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNorm`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenLogShift`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenGradedNorm`.
- `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq_eq_prod_zetaRegDet`,
  `AlgebraicGeometry.Arakelov.dolbeaultHeatTorsion_curve`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq_curve`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq_curve_isospectral`.
- `AlgebraicGeometry.Arakelov.dolbeaultHeatTorsion_scale`,
  `AlgebraicGeometry.Arakelov.dolbeaultKahlerScale_betti_cancellation`,
  `AlgebraicGeometry.Arakelov.dolbeaultKahlerScale_jump_invariance`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq_bundleScale`,
  `AlgebraicGeometry.Arakelov.dolbeaultHeatTorsion_dual`.
- `AlgebraicGeometry.Arakelov.dolbeaultQuillenNormSq_finiteSpectrum`,
  `AlgebraicGeometry.Arakelov.dolbeaultHeatTorsion_supersymmetric_finiteSpectrum`,
  `AlgebraicGeometry.Arakelov.dolbeaultQuillenNorm_matrix_cochain_eq_one`,
  `AlgebraicGeometry.Arakelov.contDiff_dolbeaultQuillenNorm_jumpingComplexHeat`.
- `AlgebraicGeometry.Arakelov.curve_eulerChar_eq_det_eulerDeg_add_rank_mul_one_sub_genus`,
  `AlgebraicGeometry.Arakelov.pluricanonicalCurveEuler`,
  `AlgebraicGeometry.Arakelov.pluricanonicalProjectiveQuillenClass`,
  `AlgebraicGeometry.Arakelov.pluricanonicalProjectiveQuillenClass_two_eq_thirteen_smul_zero`.
- `AlgebraicGeometry.Arakelov.quillenAnalyticTorsion_joint_witness`,
  `AlgebraicGeometry.Arakelov.wrongSignQuillenNorm`,
  `AlgebraicGeometry.Arakelov.not_continuousAt_wrongSignQuillenNorm_jumpingComplex_zero`,
  `AlgebraicGeometry.Arakelov.continuousAt_exp_mul_jumpingComplex_zero_iff`.
- `AlgebraicGeometry.Arakelov.dolbeaultQuillenGradedNorm_curveGradedCohomologyDet_riemannRoch`,
  `AlgebraicGeometry.Arakelov.curveGradedCohomologyDet_and_dolbeaultQuillenGradedNorm_shortExact`,
  `AlgebraicGeometry.Arakelov.projectiveLine_delignePairing_and_quillenGradedNorm_witness`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Matrix Topology

namespace AlgebraicGeometry.Arakelov

/-! ### 1. Heat-Trace Holomorphic Analytic Torsion and Zeta-Regularized Determinant Factorization -/

section HeatTorsionAndDeterminantProduct

/-- **End-to-End Heat-Trace Holomorphic Analytic Torsion**: composes `raySingerTorsion d` with the
regularized spectral zeta derivatives `realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q)` across
Dolbeault degrees `0 ≤ q ≤ d`. -/
noncomputable def dolbeaultHeatTorsion (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) : ℝ :=
  raySingerTorsion d (fun q ↦ realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q))
/-- Definitional unfolding of `dolbeaultHeatTorsion`. -/
theorem dolbeaultHeatTorsion_def (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) :
    dolbeaultHeatTorsion d θ c_neg1 c_0 =
      raySingerTorsion d (fun q ↦ realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q)) := rfl
/-- Over a point (`d = 0`), `dolbeaultHeatTorsion` vanishes identically. -/
@[simp, grind =] theorem dolbeaultHeatTorsion_zero_dim (θ : Fin 1 → ℝ → ℝ)
    (c_neg1 c_0 : Fin 1 → ℝ) : dolbeaultHeatTorsion 0 θ c_neg1 c_0 = 0 := by
  rw [dolbeaultHeatTorsion_def, raySingerTorsion_zero_dim]
/-- On identically vanishing heat traces with zero poles, `dolbeaultHeatTorsion` vanishes. -/
@[simp, grind =] theorem dolbeaultHeatTorsion_zero_heat (d : ℕ) :
    dolbeaultHeatTorsion d 0 0 0 = 0 := by
  rw [dolbeaultHeatTorsion_def]
  have hzero : (fun q : Fin (d + 1) ↦
      realHeatZetaDerivZero ((0 : Fin (d + 1) → ℝ → ℝ) q)
        ((0 : Fin (d + 1) → ℝ) q) ((0 : Fin (d + 1) → ℝ) q)) = 0 :=
    funext fun _ ↦ realHeatZetaDerivZero_zero
  rw [hzero, raySingerTorsion_zero]
/-- `realHeatZetaDerivZero` depends on `θ` only through its restriction to `(0, ∞)`. -/
theorem realHeatZetaDerivZero_congr_Ioi {θ₁ θ₂ : ℝ → ℝ} (h : EqOn θ₁ θ₂ (Ioi 0))
    (c_neg1 c_0 : ℝ) :
    realHeatZetaDerivZero θ₁ c_neg1 c_0 = realHeatZetaDerivZero θ₂ c_neg1 c_0 := by
  rw [realHeatZetaDerivZero_def, realHeatZetaDerivZero_def,
    heatZetaDerivZero_congr_Ioi (fun _ ht ↦ congrArg Complex.ofReal (h ht))]
/-- `zetaRegDet` depends on `θ` only through its restriction to `(0, ∞)`. -/
theorem zetaRegDet_congr_Ioi {θ₁ θ₂ : ℝ → ℝ} (h : EqOn θ₁ θ₂ (Ioi 0)) (c_neg1 c_0 : ℝ) :
    zetaRegDet θ₁ c_neg1 c_0 = zetaRegDet θ₂ c_neg1 c_0 := by
  rw [zetaRegDet_def, zetaRegDet_def, realHeatZetaDerivZero_congr_Ioi h]
/-- `dolbeaultHeatTorsion` depends on each `θ q` only through `(0, ∞)`. -/
theorem dolbeaultHeatTorsion_congr_Ioi {d : ℕ} {θ₁ θ₂ : Fin (d + 1) → ℝ → ℝ}
    (h : ∀ q, EqOn (θ₁ q) (θ₂ q) (Ioi 0)) (c_neg1 c_0 : Fin (d + 1) → ℝ) :
    dolbeaultHeatTorsion d θ₁ c_neg1 c_0 = dolbeaultHeatTorsion d θ₂ c_neg1 c_0 := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def]
  exact congrArg (raySingerTorsion d)
    (funext fun q ↦ realHeatZetaDerivZero_congr_Ioi (h q) (c_neg1 q) (c_0 q))
/-- Simultaneous negation of `(θ, c_neg1, c_0)` negates `dolbeaultHeatTorsion`. -/
@[simp, grind =] theorem dolbeaultHeatTorsion_neg (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) :
    dolbeaultHeatTorsion d (-θ) (-c_neg1) (-c_0) = -dolbeaultHeatTorsion d θ c_neg1 c_0 := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def]
  have hneg : (fun q : Fin (d + 1) ↦
      realHeatZetaDerivZero ((-θ) q) ((-c_neg1) q) ((-c_0) q)) =
        (-1 : ℝ) • (fun q ↦ realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q)) := by
    ext q
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
    exact realHeatZetaDerivZero_neg (θ q) (c_neg1 q) (c_0 q)
  rw [hneg, raySingerTorsion_smul, neg_one_mul]
/-- Unconditional real scalar homogeneity of `dolbeaultHeatTorsion`. -/
theorem dolbeaultHeatTorsion_const_mul (d : ℕ) (r : ℝ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) :
    dolbeaultHeatTorsion d (fun q t ↦ r * θ q t) (fun q ↦ r * c_neg1 q) (fun q ↦ r * c_0 q) =
      r * dolbeaultHeatTorsion d θ c_neg1 c_0 := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def]
  have hmul : (fun q : Fin (d + 1) ↦
      realHeatZetaDerivZero (fun t ↦ r * θ q t) (r * c_neg1 q) (r * c_0 q)) =
        r • (fun q ↦ realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q)) :=
    funext fun q ↦ realHeatZetaDerivZero_const_mul r (θ q) (c_neg1 q) (c_0 q)
  rw [hmul, raySingerTorsion_smul]
/-- **Additivity of `dolbeaultHeatTorsion` under Orthogonal Heat-Trace Direct Sums**. -/
theorem dolbeaultHeatTorsion_add {d : ℕ} {θ₁ θ₂ : Fin (d + 1) → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : Fin (d + 1) → ℝ}
    (h10 : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₁ q t - t⁻¹ * a₁ q - b₁ q)) (Ioc 0 1))
    (h1t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ q t) (Ioi 1))
    (h20 : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₂ q t - t⁻¹ * a₂ q - b₂ q)) (Ioc 0 1))
    (h2t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ q t) (Ioi 1)) :
    dolbeaultHeatTorsion d (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) =
      dolbeaultHeatTorsion d θ₁ a₁ b₁ + dolbeaultHeatTorsion d θ₂ a₂ b₂ := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def,
    ← raySingerTorsion_add]
  exact congrArg (raySingerTorsion d)
    (funext fun q ↦ realHeatZetaDerivZero_add (h10 q) (h1t q) (h20 q) (h2t q))
/-- **End-to-End Dolbeault Quillen Norm** `exp(-T/2) · ν` built from `dolbeaultHeatTorsion`. -/
noncomputable def dolbeaultQuillenNorm (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) : ℝ :=
  quillenNorm (dolbeaultHeatTorsion d θ c_neg1 c_0) ν
/-- Definitional unfolding of `dolbeaultQuillenNorm`. -/
theorem dolbeaultQuillenNorm_def (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    dolbeaultQuillenNorm d θ c_neg1 c_0 ν = quillenNorm (dolbeaultHeatTorsion d θ c_neg1 c_0) ν :=
  rfl
/-- **End-to-End Squared Dolbeault Quillen Norm** `exp(-T) · ν²`. -/
noncomputable def dolbeaultQuillenNormSq (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) : ℝ :=
  quillenNormSq (dolbeaultHeatTorsion d θ c_neg1 c_0) ν
/-- Definitional unfolding of `dolbeaultQuillenNormSq`. -/
theorem dolbeaultQuillenNormSq_def (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    dolbeaultQuillenNormSq d θ c_neg1 c_0 ν =
      quillenNormSq (dolbeaultHeatTorsion d θ c_neg1 c_0) ν := rfl
/-- **End-to-End Dolbeault Quillen Logarithmic Metric Shift** `log (dolbeaultQuillenNormSq ...)`. -/
noncomputable def dolbeaultQuillenLogShift (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) : ℝ :=
  quillenLogShift (dolbeaultHeatTorsion d θ c_neg1 c_0) ν
/-- Definitional unfolding of `dolbeaultQuillenLogShift`. -/
theorem dolbeaultQuillenLogShift_def (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    dolbeaultQuillenLogShift d θ c_neg1 c_0 ν =
      quillenLogShift (dolbeaultHeatTorsion d θ c_neg1 c_0) ν := rfl
/-- **End-to-End Graded Dolbeault Quillen Norm** in `HermitianGradedNorm`. -/
noncomputable def dolbeaultQuillenGradedNorm (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) (χ : ℤ) : HermitianGradedNorm :=
  quillenGradedNorm (dolbeaultHeatTorsion d θ c_neg1 c_0) ν χ
/-- Definitional unfolding of `dolbeaultQuillenGradedNorm`. -/
theorem dolbeaultQuillenGradedNorm_def (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) (χ : ℤ) :
    dolbeaultQuillenGradedNorm d θ c_neg1 c_0 ν χ =
      quillenGradedNorm (dolbeaultHeatTorsion d θ c_neg1 c_0) ν χ := rfl
/-- Squaring `dolbeaultQuillenNorm` recovers `dolbeaultQuillenNormSq`. -/
@[simp, grind =] theorem dolbeaultQuillenNorm_sq (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    (dolbeaultQuillenNorm d θ c_neg1 c_0 ν) ^ 2 = dolbeaultQuillenNormSq d θ c_neg1 c_0 ν := by
  rw [dolbeaultQuillenNorm_def, dolbeaultQuillenNormSq_def, quillenNorm_sq_eq_quillenNormSq]
/-- On vanishing heat traces, `dolbeaultQuillenNorm` reduces to `ν`. -/
@[simp] theorem dolbeaultQuillenNorm_zero_heat (d : ℕ) (ν : ℝ) :
    dolbeaultQuillenNorm d 0 0 0 ν = ν := by
  rw [dolbeaultQuillenNorm_def, dolbeaultHeatTorsion_zero_heat, quillenNorm_zero]
/-- On vanishing heat traces, `dolbeaultQuillenNormSq` reduces to `ν ^ 2`. -/
@[simp] theorem dolbeaultQuillenNormSq_zero_heat (d : ℕ) (ν : ℝ) :
    dolbeaultQuillenNormSq d 0 0 0 ν = ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_def, dolbeaultHeatTorsion_zero_heat, quillenNormSq_zero]
/-- Strict positivity of `dolbeaultQuillenNorm` whenever `0 < ν`. -/
theorem dolbeaultQuillenNorm_pos {d : ℕ} (θ : Fin (d + 1) → ℝ → ℝ) (c_neg1 c_0 : Fin (d + 1) → ℝ)
    {ν : ℝ} (hν : 0 < ν) : 0 < dolbeaultQuillenNorm d θ c_neg1 c_0 ν := by
  rw [dolbeaultQuillenNorm_def]
  exact quillenNorm_pos hν
/-- Decomposition `dolbeaultQuillenLogShift = -dolbeaultHeatTorsion + 2 * log ν` for `0 < ν`. -/
theorem dolbeaultQuillenLogShift_of_pos {d : ℕ} (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) {ν : ℝ} (hν : 0 < ν) :
    dolbeaultQuillenLogShift d θ c_neg1 c_0 ν =
      -dolbeaultHeatTorsion d θ c_neg1 c_0 + 2 * Real.log ν := by
  rw [dolbeaultQuillenLogShift_def, quillenLogShift_of_pos hν]
/-- Underlying `logScale` of `dolbeaultQuillenGradedNorm`. -/
@[simp] theorem dolbeaultQuillenGradedNorm_logScale (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) (χ : ℤ) :
    (dolbeaultQuillenGradedNorm d θ c_neg1 c_0 ν χ).logScale =
      -dolbeaultQuillenLogShift d θ c_neg1 c_0 ν := by
  rw [dolbeaultQuillenGradedNorm_def, dolbeaultQuillenLogShift_def, quillenGradedNorm_logScale]
/-- Underlying Euler-characteristic `rankDeg` of `dolbeaultQuillenGradedNorm`. -/
@[simp] theorem dolbeaultQuillenGradedNorm_rankDeg (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) (χ : ℤ) :
    (dolbeaultQuillenGradedNorm d θ c_neg1 c_0 ν χ).rankDeg = χ := by
  rw [dolbeaultQuillenGradedNorm_def, quillenGradedNorm_rankDeg]
/-- On zero heat traces with unit `L²`-norm and `χ = 0`, `dolbeaultQuillenGradedNorm` is `1`. -/
@[simp] theorem dolbeaultQuillenGradedNorm_zero_heat (d : ℕ) :
    dolbeaultQuillenGradedNorm d 0 0 0 1 0 = 1 := by
  rw [dolbeaultQuillenGradedNorm_def, dolbeaultHeatTorsion_zero_heat,
    quillenGradedNorm_zero_one_zero]
/-- `normFactor` of `dolbeaultQuillenGradedNorm` recovers `dolbeaultQuillenNorm` for `0 < ν`. -/
theorem normFactor_dolbeaultQuillenGradedNorm {d : ℕ} (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) {ν : ℝ} (hν : 0 < ν) (χ : ℤ) :
    (dolbeaultQuillenGradedNorm d θ c_neg1 c_0 ν χ).normFactor =
      dolbeaultQuillenNorm d θ c_neg1 c_0 ν := by
  rw [dolbeaultQuillenGradedNorm_def, dolbeaultQuillenNorm_def, normFactor_quillenGradedNorm hν]
/-- **Orthogonal Sum Multiplicativity of `dolbeaultQuillenNorm` and `dolbeaultQuillenGradedNorm`**.
-/
theorem dolbeaultQuillenGradedNorm_add_mul {d : ℕ} {θ₁ θ₂ : Fin (d + 1) → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : Fin (d + 1) → ℝ} {ν₁ ν₂ : ℝ} (hν₁ : ν₁ ≠ 0) (hν₂ : ν₂ ≠ 0) (χ₁ χ₂ : ℤ)
    (h10 : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₁ q t - t⁻¹ * a₁ q - b₁ q)) (Ioc 0 1))
    (h1t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ q t) (Ioi 1))
    (h20 : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ₂ q t - t⁻¹ * a₂ q - b₂ q)) (Ioc 0 1))
    (h2t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ q t) (Ioi 1)) :
    dolbeaultQuillenNorm d (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) (ν₁ * ν₂) =
        dolbeaultQuillenNorm d θ₁ a₁ b₁ ν₁ * dolbeaultQuillenNorm d θ₂ a₂ b₂ ν₂ ∧
      dolbeaultQuillenGradedNorm d (θ₁ + θ₂) (a₁ + a₂) (b₁ + b₂) (ν₁ * ν₂) (χ₁ + χ₂) =
        dolbeaultQuillenGradedNorm d θ₁ a₁ b₁ ν₁ χ₁ *
          dolbeaultQuillenGradedNorm d θ₂ a₂ b₂ ν₂ χ₂ := by
  refine ⟨?_, ?_⟩
  · rw [dolbeaultQuillenNorm_def, dolbeaultQuillenNorm_def, dolbeaultQuillenNorm_def,
      dolbeaultHeatTorsion_add h10 h1t h20 h2t, quillenNorm_add_mul]
  · rw [dolbeaultQuillenGradedNorm_def, dolbeaultQuillenGradedNorm_def,
      dolbeaultQuillenGradedNorm_def, dolbeaultHeatTorsion_add h10 h1t h20 h2t,
      quillenGradedNorm_add_mul hν₁ hν₂]
/-- **Zeta-Regularized Determinant Product Theorem (`Real.rpow` Form)**: for every complex
dimension `d`, `dolbeaultQuillenNormSq` factors unconditionally into the alternating degree-weighted
product of `zetaRegDet (θ q) (c_neg1 q) (c_0 q)` times `ν ^ 2`. -/
theorem dolbeaultQuillenNormSq_eq_prod_zetaRegDet_rpow (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    dolbeaultQuillenNormSq d θ c_neg1 c_0 ν =
      (∏ q : Fin (d + 1),
        (zetaRegDet (θ q) (c_neg1 q) (c_0 q)) ^ ((-1 : ℝ) ^ (q : ℕ) * (q : ℝ))) * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_def, quillenNormSq_def, dolbeaultHeatTorsion_def,
    raySingerTorsion_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Real.rpow_def_of_pos (zetaRegDet_pos (θ q) (c_neg1 q) (c_0 q)), log_zetaRegDet]
  congr 1
  ring
/-- **Zeta-Regularized Determinant Product Theorem (`zpow` Form)**: integer-exponent product
factorization `‖·‖_Q² = (∏_{q=0}^d (det'_ζ θ_q)^{(-1)^q · q}) · ν²`. -/
theorem dolbeaultQuillenNormSq_eq_prod_zetaRegDet (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    dolbeaultQuillenNormSq d θ c_neg1 c_0 ν =
      (∏ q : Fin (d + 1),
        (zetaRegDet (θ q) (c_neg1 q) (c_0 q)) ^ ((-1 : ℤ) ^ (q : ℕ) * (q : ℤ))) * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_eq_prod_zetaRegDet_rpow]
  congr 1
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← Real.rpow_intCast]
  congr 1
  push_cast
  rfl
/-- **Riemann Surface Holomorphic Analytic Torsion (`d = 1`, Quillen 1985)**: on a complex curve,
`dolbeaultHeatTorsion 1` equals `-realHeatZetaDerivZero (θ 1) (c_neg1 1) (c_0 1)`. -/
@[simp, grind =] theorem dolbeaultHeatTorsion_curve (θ : Fin 2 → ℝ → ℝ)
    (c_neg1 c_0 : Fin 2 → ℝ) :
    dolbeaultHeatTorsion 1 θ c_neg1 c_0 = -realHeatZetaDerivZero (θ 1) (c_neg1 1) (c_0 1) := by
  rw [dolbeaultHeatTorsion_def, raySingerTorsion_one]
/-- **Riemann Surface Logarithm-of-Determinant Identity (`d = 1`, Quillen 1985)**:
`dolbeaultHeatTorsion 1 θ c_neg1 c_0 = log det'_ζ(θ_1, c_{-1,1}, c_{0,1})`. -/
theorem dolbeaultHeatTorsion_curve_eq_log_zetaRegDet (θ : Fin 2 → ℝ → ℝ)
    (c_neg1 c_0 : Fin 2 → ℝ) :
    dolbeaultHeatTorsion 1 θ c_neg1 c_0 = Real.log (zetaRegDet (θ 1) (c_neg1 1) (c_0 1)) := by
  rw [dolbeaultHeatTorsion_curve, log_zetaRegDet]
/-- **Quillen's Cauchy–Riemann Determinant Metric Formula (`d = 1`, 1985)**: on a Riemann surface,
`‖·‖_Q² = (det'_ζ Box_{0,1})⁻¹ · ‖·‖_{L²}²`. -/
theorem dolbeaultQuillenNormSq_curve (θ : Fin 2 → ℝ → ℝ) (c_neg1 c_0 : Fin 2 → ℝ) (ν : ℝ) :
    dolbeaultQuillenNormSq 1 θ c_neg1 c_0 ν =
      (zetaRegDet (θ 1) (c_neg1 1) (c_0 1))⁻¹ * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_def, quillenNormSq_def, dolbeaultHeatTorsion_curve, neg_neg,
    zetaRegDet_def, ← Real.exp_neg, neg_neg]
/-- **Isospectral Quillen Curve Determinant Formula (Quillen 1985)**: under positive-mode Hodge
isospectrality between `(0, 0)` and `(0, 1)`-Laplacians, `dolbeaultHeatTorsion 1 =
log det'_ζ(Box_{0,0})` and `dolbeaultQuillenNormSq 1 = (det'_ζ Box_{0,0})⁻¹ · ν²`. -/
theorem dolbeaultQuillenNormSq_curve_isospectral {θ : Fin 2 → ℝ → ℝ} {c_neg1 c_0 : Fin 2 → ℝ}
    (hθ : EqOn (θ 0) (θ 1) (Ioi 0)) (hc1 : c_neg1 0 = c_neg1 1) (hc0 : c_0 0 = c_0 1) (ν : ℝ) :
    dolbeaultQuillenNormSq 1 θ c_neg1 c_0 ν =
      (zetaRegDet (θ 0) (c_neg1 0) (c_0 0))⁻¹ * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_curve, ← zetaRegDet_congr_Ioi hθ, hc1, hc0]
/-- Complex surface (`d = 2`) determinant ratio formula
`dolbeaultQuillenNormSq 2 = (det'_ζ θ_1)⁻¹ * (det'_ζ θ_2)² * ν²`. -/
theorem dolbeaultQuillenNormSq_surface (θ : Fin 3 → ℝ → ℝ) (c_neg1 c_0 : Fin 3 → ℝ) (ν : ℝ) :
    dolbeaultQuillenNormSq 2 θ c_neg1 c_0 ν =
      (zetaRegDet (θ 1) (c_neg1 1) (c_0 1))⁻¹ *
        (zetaRegDet (θ 2) (c_neg1 2) (c_0 2)) ^ 2 * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_def, quillenNormSq_def, dolbeaultHeatTorsion_def,
    raySingerTorsion_two, zetaRegDet_def, zetaRegDet_def]
  have hexp : -(-realHeatZetaDerivZero (θ 1) (c_neg1 1) (c_0 1) +
      2 * realHeatZetaDerivZero (θ 2) (c_neg1 2) (c_0 2)) =
        realHeatZetaDerivZero (θ 1) (c_neg1 1) (c_0 1) +
          ((2 : ℕ) : ℝ) * (-realHeatZetaDerivZero (θ 2) (c_neg1 2) (c_0 2)) := by
    push_cast
    ring
  rw [hexp, Real.exp_add, Real.exp_nat_mul, ← Real.exp_neg, neg_neg]

end HeatTorsionAndDeterminantProduct

/-! ### 2. Mellin–Kähler Conformal Anomaly, Betti Cancellation, and Serre–Hodge Parity -/

section AnomalyBettiCancellationAndDuality

/-- **End-to-End Mellin–Kähler Operator Scaling Anomaly**: for `0 < c`, dilating `t ↦ θ q (c * t)`
shifts `dolbeaultHeatTorsion` by `-Real.log c * raySingerTorsion d c_0`. -/
theorem dolbeaultHeatTorsion_scale {d : ℕ} {c : ℝ} (hc : 0 < c) {θ : Fin (d + 1) → ℝ → ℝ}
    {c_neg1 c_0 : Fin (d + 1) → ℝ}
    (h0_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - c_0 q)) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1)) :
    dolbeaultHeatTorsion d (fun q t ↦ θ q (c * t)) (fun q ↦ c⁻¹ * c_neg1 q) c_0 =
      dolbeaultHeatTorsion d θ c_neg1 c_0 - Real.log c * raySingerTorsion d c_0 := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def]
  have hsc : (fun q : Fin (d + 1) ↦
      realHeatZetaDerivZero (fun t ↦ θ q (c * t)) (c⁻¹ * c_neg1 q) (c_0 q)) =
        (fun q ↦ realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q)) + (-Real.log c) • c_0 := by
    ext q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [realHeatZetaDerivZero_scale hc (h0_int q) (htop_int q)]
    ring
  rw [hsc, raySingerTorsion_add, raySingerTorsion_smul, neg_mul, ← sub_eq_add_neg]
/-- **Conformal Kähler Metric Scaling (`g^{TX} ↦ c g^{TX}`)**: for `0 < c`, `t ↦ θ q (c⁻¹ * t)`
scales `dolbeaultQuillenNormSq` by `c ^ (-raySingerTorsion d c_0)`. -/
theorem dolbeaultQuillenNormSq_scale_inv {d : ℕ} {c : ℝ} (hc : 0 < c)
    {θ : Fin (d + 1) → ℝ → ℝ} {c_neg1 c_0 : Fin (d + 1) → ℝ} (ν : ℝ)
    (h0_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - c_0 q)) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1)) :
    dolbeaultHeatTorsion d (fun q t ↦ θ q (c⁻¹ * t)) (fun q ↦ c * c_neg1 q) c_0 =
        dolbeaultHeatTorsion d θ c_neg1 c_0 + Real.log c * raySingerTorsion d c_0 ∧
      dolbeaultQuillenNormSq d (fun q t ↦ θ q (c⁻¹ * t)) (fun q ↦ c * c_neg1 q) c_0 ν =
        c ^ (-raySingerTorsion d c_0) * dolbeaultQuillenNormSq d θ c_neg1 c_0 ν := by
  have hinv_inv : (fun q : Fin (d + 1) ↦ c * c_neg1 q) = fun q ↦ (c⁻¹)⁻¹ * c_neg1 q :=
    funext fun _ ↦ (inv_inv c).symm ▸ rfl
  have htor : dolbeaultHeatTorsion d (fun q t ↦ θ q (c⁻¹ * t)) (fun q ↦ c * c_neg1 q) c_0 =
      dolbeaultHeatTorsion d θ c_neg1 c_0 + Real.log c * raySingerTorsion d c_0 := by
    rw [hinv_inv, dolbeaultHeatTorsion_scale (inv_pos.mpr hc) h0_int htop_int, Real.log_inv,
      neg_mul, sub_neg_eq_add]
  refine ⟨htor, ?_⟩
  rw [dolbeaultQuillenNormSq_def, dolbeaultQuillenNormSq_def, quillenNormSq_def,
    quillenNormSq_def, htor, Real.rpow_def_of_pos hc,
    show -(dolbeaultHeatTorsion d θ c_neg1 c_0 + Real.log c * raySingerTorsion d c_0) =
      Real.log c * (-raySingerTorsion d c_0) + -dolbeaultHeatTorsion d θ c_neg1 c_0 by ring,
    Real.exp_add, mul_assoc]
/-- **End-to-End Heat-Trace Kähler Betti-Jump Cancellation**: when `c_0 q = a q - (h q : ℝ)`, all
degree-weighted Betti numbers `(-1)^q * q * h q` cancel identically. -/
theorem dolbeaultKahlerScale_betti_cancellation {d : ℕ} {c : ℝ} (hc : 0 < c)
    {θ : Fin (d + 1) → ℝ → ℝ} {c_neg1 a : Fin (d + 1) → ℝ} (h : Fin (d + 1) → ℕ)
    (h0_int : ∀ q, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - (a q - (h q : ℝ)))) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1)) :
    -(dolbeaultHeatTorsion d (fun q t ↦ θ q (c * t)) (fun q ↦ c⁻¹ * c_neg1 q)
          (fun q ↦ a q - (h q : ℝ)) -
        dolbeaultHeatTorsion d θ c_neg1 (fun q ↦ a q - (h q : ℝ))) +
        kahlerHarmonicL2LogShift d h c =
      Real.log c * ((∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * a q) -
        (d : ℝ) * (bettiEulerChar d h : ℝ)) := by
  have hneg : -(dolbeaultHeatTorsion d (fun q t ↦ θ q (c * t)) (fun q ↦ c⁻¹ * c_neg1 q)
          (fun q ↦ a q - (h q : ℝ)) -
        dolbeaultHeatTorsion d θ c_neg1 (fun q ↦ a q - (h q : ℝ))) =
      kahlerTorsionNegShift d a h c := by
    rw [dolbeaultHeatTorsion_scale hc h0_int htop_int, kahlerTorsionNegShift_def,
      raySingerTorsion_def]
    ring
  rw [hneg, kahlerRescaling_betti_cancellation, cast_bettiEulerChar_real]
/-- **Unconditional Fiberwise `(0, q)`-Form Betti Cancellation**: subtracting the `(0, q)` harmonic
shift yields `-Real.log c * ∑ q, (-1)^q * q * a q` completely independent of `h`. -/
theorem dolbeaultKahlerScale_pure_betti_cancellation {d : ℕ} {c : ℝ} (hc : 0 < c)
    {θ : Fin (d + 1) → ℝ → ℝ} {c_neg1 a : Fin (d + 1) → ℝ} (h : Fin (d + 1) → ℕ)
    (h0_int : ∀ q, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - (a q - (h q : ℝ)))) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1)) :
    -(dolbeaultHeatTorsion d (fun q t ↦ θ q (c⁻¹ * t)) (fun q ↦ c * c_neg1 q)
          (fun q ↦ a q - (h q : ℝ)) -
        dolbeaultHeatTorsion d θ c_neg1 (fun q ↦ a q - (h q : ℝ))) -
        Real.log c * (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (h q : ℝ)) =
      -Real.log c * ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * a q := by
  rw [(dolbeaultQuillenNormSq_scale_inv hc 1 h0_int htop_int).1, raySingerTorsion_def]
  have hlin : (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (a q - (h q : ℝ))) =
      (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * a q) -
        ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (h q : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]
  ring
/-- **Two-Fiber End-to-End Cohomology-Jump Invariance**: any two fibers sharing local constants `a`
and `bettiEulerChar d h₁ = bettiEulerChar d h₂` have identical Kähler-rescaling anomalies. -/
theorem dolbeaultKahlerScale_jump_invariance {d : ℕ} {c : ℝ} (hc : 0 < c)
    {θ₁ θ₂ : Fin (d + 1) → ℝ → ℝ} {c_neg1₁ c_neg1₂ a : Fin (d + 1) → ℝ}
    {h₁ h₂ : Fin (d + 1) → ℕ} (hχ : bettiEulerChar d h₁ = bettiEulerChar d h₂)
    (h10 : ∀ q, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (θ₁ q t - t⁻¹ * c_neg1₁ q - (a q - (h₁ q : ℝ)))) (Ioc 0 1))
    (h1t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₁ q t) (Ioi 1))
    (h20 : ∀ q, IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (θ₂ q t - t⁻¹ * c_neg1₂ q - (a q - (h₂ q : ℝ)))) (Ioc 0 1))
    (h2t : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ₂ q t) (Ioi 1)) :
    -(dolbeaultHeatTorsion d (fun q t ↦ θ₁ q (c * t)) (fun q ↦ c⁻¹ * c_neg1₁ q)
          (fun q ↦ a q - (h₁ q : ℝ)) -
        dolbeaultHeatTorsion d θ₁ c_neg1₁ (fun q ↦ a q - (h₁ q : ℝ))) +
        kahlerHarmonicL2LogShift d h₁ c =
      -(dolbeaultHeatTorsion d (fun q t ↦ θ₂ q (c * t)) (fun q ↦ c⁻¹ * c_neg1₂ q)
            (fun q ↦ a q - (h₂ q : ℝ)) -
          dolbeaultHeatTorsion d θ₂ c_neg1₂ (fun q ↦ a q - (h₂ q : ℝ))) +
        kahlerHarmonicL2LogShift d h₂ c := by
  rw [dolbeaultKahlerScale_betti_cancellation hc h₁ h10 h1t,
    dolbeaultKahlerScale_betti_cancellation hc h₂ h20 h2t, hχ]
/-- **Bundle Hermitian Metric Rescaling (`h^E ↦ c h^E`)**: multiplies `dolbeaultQuillenNormSq` by
`c ^ (bettiEulerChar d h)`. -/
theorem dolbeaultQuillenNormSq_bundleScale {d : ℕ} {c : ℝ} (hc : 0 < c) (θ : Fin (d + 1) → ℝ → ℝ)
    (c_neg1 c_0 : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) (ν : ℝ) :
    dolbeaultQuillenNormSq d θ c_neg1 c_0
        ((∏ q : Fin (d + 1), (c ^ ((h q : ℝ) / 2)) ^ ((-1 : ℤ) ^ (q : ℕ))) * ν) =
      c ^ (bettiEulerChar d h) * dolbeaultQuillenNormSq d θ c_neg1 c_0 ν := by
  rw [dolbeaultQuillenNormSq_def, dolbeaultQuillenNormSq_def, quillenNormSq_def,
    quillenNormSq_def, mul_pow, prod_harmonic_norm_scale_sq hc d h, Real.rpow_intCast]
  ring
/-- **Analytic McKean–Singer Zeta-Supertrace Vanishing Theorem**: if the positive-mode heat
supertrace `∑ q, (-1)^q * θ q t` vanishes on `(0, ∞)` and `∑ q, (-1)^q * c_{-1,q} = 0`,
`∑ q, (-1)^q * c_{0,q} = 0`, then `∑ q, (-1)^q * realHeatZetaDerivZero (θ q) ... = 0`. -/
theorem sum_alternating_realHeatZetaDerivZero_eq_zero {d : ℕ}
    {θ : Fin (d + 1) → ℝ → ℝ} {c_neg1 c_0 : Fin (d + 1) → ℝ}
    (h0_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - c_0 q)) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1))
    (hms_θ : ∀ t ∈ Ioi (0 : ℝ), ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * θ q t = 0)
    (hms_c1 : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * c_neg1 q = 0)
    (hms_c0 : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * c_0 q = 0) :
    ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) *
      realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q) = 0 := by
  have hterm : ∀ q : Fin (d + 1),
      (-1 : ℝ) ^ (q : ℕ) * realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q) =
        realHeatZetaDerivZero (fun t ↦ (-1 : ℝ) ^ (q : ℕ) * θ q t)
          ((-1 : ℝ) ^ (q : ℕ) * c_neg1 q) ((-1 : ℝ) ^ (q : ℕ) * c_0 q) :=
    fun q ↦ (realHeatZetaDerivZero_const_mul ((-1 : ℝ) ^ (q : ℕ)) (θ q) (c_neg1 q) (c_0 q)).symm
  have h0_s : ∀ q ∈ (Finset.univ : Finset (Fin (d + 1))), IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * ((-1 : ℝ) ^ (q : ℕ) * θ q t -
        t⁻¹ * ((-1 : ℝ) ^ (q : ℕ) * c_neg1 q) - (-1 : ℝ) ^ (q : ℕ) * c_0 q)) (Ioc 0 1) := by
    intro q _
    refine IntegrableOn.congr_fun ((h0_int q).const_mul ((-1 : ℝ) ^ (q : ℕ)))
      (fun t _ ↦ ?_) measurableSet_Ioc
    ring
  have htop_s : ∀ q ∈ (Finset.univ : Finset (Fin (d + 1))),
      IntegrableOn (fun t : ℝ ↦ t⁻¹ * ((-1 : ℝ) ^ (q : ℕ) * θ q t)) (Ioi 1) := by
    intro q _
    refine IntegrableOn.congr_fun ((htop_int q).const_mul ((-1 : ℝ) ^ (q : ℕ)))
      (fun t _ ↦ ?_) measurableSet_Ioi
    ring
  simp_rw [hterm]
  rw [← realHeatZetaDerivZero_sum (Finset.univ : Finset (Fin (d + 1)))
    (fun q t ↦ (-1 : ℝ) ^ (q : ℕ) * θ q t)
    (fun q ↦ (-1 : ℝ) ^ (q : ℕ) * c_neg1 q) (fun q ↦ (-1 : ℝ) ^ (q : ℕ) * c_0 q) h0_s htop_s,
    hms_c1, hms_c0, realHeatZetaDerivZero_congr_Ioi (θ₂ := 0) (fun t ht ↦ hms_θ t ht),
    realHeatZetaDerivZero_zero]
/-- **Serre–Hodge Dual Heat-Trace Parity Theorem**: under McKean–Singer zeta-supertrace vanishing,
reversing Dolbeault degrees `q ↦ d - q` (`Fin.rev`) multiplies `dolbeaultHeatTorsion` by
`(-1)^(d + 1)`. -/
theorem dolbeaultHeatTorsion_dual {d : ℕ} {θ : Fin (d + 1) → ℝ → ℝ}
    {c_neg1 c_0 : Fin (d + 1) → ℝ}
    (hms : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) *
      realHeatZetaDerivZero (θ q) (c_neg1 q) (c_0 q) = 0) :
    dolbeaultHeatTorsion d (fun q ↦ θ (Fin.rev q)) (fun q ↦ c_neg1 (Fin.rev q))
        (fun q ↦ c_0 (Fin.rev q)) =
      (-1 : ℝ) ^ (d + 1) * dolbeaultHeatTorsion d θ c_neg1 c_0 := by
  rw [dolbeaultHeatTorsion_def, dolbeaultHeatTorsion_def]
  exact raySingerTorsion_dualZetaProfile_of_supertrace_eq_zero d hms
/-- **End-to-End Pointwise McKean–Singer to Serre–Hodge Parity**: pointwise cancellation of the
alternating positive-mode heat trace on `(0, ∞)` implies Serre–Hodge parity of
`dolbeaultHeatTorsion`. -/
theorem dolbeaultHeatTorsion_dual_of_mckeanSinger {d : ℕ}
    {θ : Fin (d + 1) → ℝ → ℝ} {c_neg1 c_0 : Fin (d + 1) → ℝ}
    (h0_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θ q t - t⁻¹ * c_neg1 q - c_0 q)) (Ioc 0 1))
    (htop_int : ∀ q, IntegrableOn (fun t : ℝ ↦ t⁻¹ * θ q t) (Ioi 1))
    (hms_θ : ∀ t ∈ Ioi (0 : ℝ), ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * θ q t = 0)
    (hms_c1 : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * c_neg1 q = 0)
    (hms_c0 : ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * c_0 q = 0) :
    dolbeaultHeatTorsion d (fun q ↦ θ (Fin.rev q)) (fun q ↦ c_neg1 (Fin.rev q))
        (fun q ↦ c_0 (Fin.rev q)) =
      (-1 : ℝ) ^ (d + 1) * dolbeaultHeatTorsion d θ c_neg1 c_0 :=
  dolbeaultHeatTorsion_dual
    (sum_alternating_realHeatZetaDerivZero_eq_zero h0_int htop_int hms_θ hms_c1 hms_c0)

end AnomalyBettiCancellationAndDuality

/-! ### 3. Finite-Spectrum Cochain Cancellation and Supersymmetric Dolbeault Bridge -/

section FiniteSpectrumAndMatrixCochain

/-- **Closed-Form Finite-Spectrum Holomorphic Analytic Torsion**: for positive eigenvalue families
`Λ q : Fin (m q) → ℝ` (`0 < Λ q i`), `dolbeaultHeatTorsion` evaluates unconditionally to
`-∑_{q=0}^d (-1)^q q ∑_{i} log(Λ_{q,i})`. -/
theorem dolbeaultHeatTorsion_finiteSpectrum {d : ℕ} (m : Fin (d + 1) → ℕ)
    {Λ : (q : Fin (d + 1)) → Fin (m q) → ℝ} (hΛ : ∀ q i, 0 < Λ q i) :
    dolbeaultHeatTorsion d (fun q ↦ finiteSpectrumHeat (m q) (Λ q)) 0 (fun q ↦ (m q : ℝ)) =
      -∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * ∑ i : Fin (m q), Real.log (Λ q i) := by
  rw [dolbeaultHeatTorsion_def, raySingerTorsion_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Pi.zero_apply, realHeatZetaDerivZero_finiteSpectrum (hΛ q)]
  ring
/-- **Closed-Form Finite-Spectrum Squared Quillen Norm**: evaluates `dolbeaultQuillenNormSq` on
`finiteSpectrumHeat` families to `(∏_q (∏_i Λ_{q,i})^{(-1)^q q}) · ν²`. -/
theorem dolbeaultQuillenNormSq_finiteSpectrum {d : ℕ} (m : Fin (d + 1) → ℕ)
    {Λ : (q : Fin (d + 1)) → Fin (m q) → ℝ} (hΛ : ∀ q i, 0 < Λ q i) (ν : ℝ) :
    dolbeaultQuillenNormSq d (fun q ↦ finiteSpectrumHeat (m q) (Λ q)) 0 (fun q ↦ (m q : ℝ)) ν =
      (∏ q : Fin (d + 1), (∏ i : Fin (m q), Λ q i) ^ ((-1 : ℤ) ^ (q : ℕ) * (q : ℤ))) * ν ^ 2 := by
  rw [dolbeaultQuillenNormSq_eq_prod_zetaRegDet]
  congr 1
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Pi.zero_apply, zetaRegDet_finiteSpectrum (hΛ q)]

private lemma integrableOn_finiteSpectrumHeat_Ioc {n : ℕ} {Λ : Fin n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * (finiteSpectrumHeat n Λ t - t⁻¹ * 0 - (n : ℝ))) (Ioc 0 1) := by
  induction n with
  | zero =>
    have hcongr : EqOn
        (fun t : ℝ ↦ t⁻¹ * (finiteSpectrumHeat 0 Λ t - t⁻¹ * 0 - ((0 : ℕ) : ℝ))) 0 (Ioc 0 1) := by
      intro t _
      dsimp only
      rw [finiteSpectrumHeat_apply]
      simp
    exact integrableOn_zero.congr_fun hcongr.symm measurableSet_Ioc
  | succ k ih =>
    refine ((ih fun i ↦ hΛ i.castSucc).add
      (integrableOn_singleModeHeat_Ioc (hΛ (Fin.last k)))).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioc
    simp only [Pi.add_apply, finiteSpectrumHeat_apply, Fin.sum_univ_castSucc,
      singleModeHeat_apply, Nat.cast_add, Nat.cast_one]
    ring

private lemma integrableOn_finiteSpectrumHeat_Ioi {n : ℕ} {Λ : Fin n → ℝ}
    (hΛ : ∀ i, 0 < Λ i) :
    IntegrableOn (fun t : ℝ ↦ t⁻¹ * finiteSpectrumHeat n Λ t) (Ioi 1) := by
  induction n with
  | zero =>
    have hcongr : EqOn (fun t : ℝ ↦ t⁻¹ * finiteSpectrumHeat 0 Λ t) 0 (Ioi 1) := by
      intro t _
      dsimp only
      rw [finiteSpectrumHeat_apply]
      simp
    exact integrableOn_zero.congr_fun hcongr.symm measurableSet_Ioi
  | succ k ih =>
    refine ((ih fun i ↦ hΛ i.castSucc).add
      (integrableOn_singleModeHeat_Ioi (hΛ (Fin.last k)))).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply, finiteSpectrumHeat_apply, Fin.sum_univ_castSucc, singleModeHeat_apply]
    ring
/-- **Supersymmetric Finite-Spectrum Number-Operator Telescoping**: when positive coclosed spectra
`μ j : Fin (k j) → ℝ` (`0 < μ j i`) in degrees `0 ≤ j < d` pair supersymmetrically across adjacent
Dolbeault degrees via `supersymmetricModeProfile`, `dolbeaultHeatTorsion` telescopes to
`∑_{j=0}^{d-1} (-1)^j ∑_i log(μ_{j,i})`. -/
theorem dolbeaultHeatTorsion_supersymmetric_finiteSpectrum {d : ℕ} (k : Fin d → ℕ)
    {μ : (j : Fin d) → Fin (k j) → ℝ} (hμ : ∀ j i, 0 < μ j i) :
    dolbeaultHeatTorsion d
        (fun q t ↦ supersymmetricModeProfile d (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q)
        0 (supersymmetricModeProfile d (fun j ↦ (k j : ℝ))) =
      ∑ j : Fin d, (-1 : ℝ) ^ (j : ℕ) * ∑ i : Fin (k j), Real.log (μ j i) := by
  have hzeta : (fun q : Fin (d + 1) ↦
      realHeatZetaDerivZero
        (fun t ↦ supersymmetricModeProfile d (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q)
        0 (supersymmetricModeProfile d (fun j ↦ (k j : ℝ)) q)) =
      supersymmetricModeProfile d (fun j ↦ -∑ i : Fin (k j), Real.log (μ j i)) := by
    ext q
    simp only [supersymmetricModeProfile_def]
    let θL : ℝ → ℝ := Fin.lastCases (fun _ ↦ 0) (fun j t ↦ finiteSpectrumHeat (k j) (μ j) t) q
    let cL : ℝ := Fin.lastCases 0 (fun j ↦ (k j : ℝ)) q
    let θR : ℝ → ℝ := Fin.cases (fun _ ↦ 0) (fun j t ↦ finiteSpectrumHeat (k j) (μ j) t) q
    let cR : ℝ := Fin.cases 0 (fun j ↦ (k j : ℝ)) q
    have hL : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θL t - t⁻¹ * 0 - cL)) (Ioc 0 1) ∧
        IntegrableOn (fun t : ℝ ↦ t⁻¹ * θL t) (Ioi 1) ∧
        realHeatZetaDerivZero θL 0 cL =
          Fin.lastCases 0 (fun j ↦ -∑ i : Fin (k j), Real.log (μ j i)) q := by
      rcases Fin.eq_castSucc_or_eq_last q with ⟨j, rfl⟩ | rfl
      · simp only [θL, cL, Fin.lastCases_castSucc]
        exact ⟨integrableOn_finiteSpectrumHeat_Ioc (hμ j),
          integrableOn_finiteSpectrumHeat_Ioi (hμ j), realHeatZetaDerivZero_finiteSpectrum (hμ j)⟩
      · simp only [θL, cL, Fin.lastCases_last]
        exact ⟨by simp, by simp, realHeatZetaDerivZero_zero⟩
    have hR : IntegrableOn (fun t : ℝ ↦ t⁻¹ * (θR t - t⁻¹ * 0 - cR)) (Ioc 0 1) ∧
        IntegrableOn (fun t : ℝ ↦ t⁻¹ * θR t) (Ioi 1) ∧
        realHeatZetaDerivZero θR 0 cR =
          Fin.cases 0 (fun j ↦ -∑ i : Fin (k j), Real.log (μ j i)) q := by
      rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
      · simp only [θR, cR, Fin.cases_zero]
        exact ⟨by simp, by simp, realHeatZetaDerivZero_zero⟩
      · simp only [θR, cR, Fin.cases_succ]
        exact ⟨integrableOn_finiteSpectrumHeat_Ioc (hμ j),
          integrableOn_finiteSpectrumHeat_Ioi (hμ j), realHeatZetaDerivZero_finiteSpectrum (hμ j)⟩
    have hfn : (fun t : ℝ ↦ Fin.lastCases 0 (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q +
        Fin.cases 0 (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q) = θL + θR := by
      ext t
      change Fin.lastCases 0 (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q +
        Fin.cases 0 (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q = θL t + θR t
      refine congrArg₂ (· + ·) ?_ ?_
      · rcases Fin.eq_castSucc_or_eq_last q with ⟨j, rfl⟩ | rfl
        · simp [θL]
        · simp [θL]
      · rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨j, rfl⟩
        · simp [θR]
        · simp [θR]
    rw [hfn]
    nth_rw 1 [show (0 : ℝ) = 0 + 0 from (add_zero 0).symm]
    rw [realHeatZetaDerivZero_add hL.1 hL.2.1 hR.1 hR.2.1, hL.2.2, hR.2.2]
  rw [dolbeaultHeatTorsion_def]
  change raySingerTorsion d (fun q ↦
      realHeatZetaDerivZero
        (fun t ↦ supersymmetricModeProfile d (fun j ↦ finiteSpectrumHeat (k j) (μ j) t) q)
        0 (supersymmetricModeProfile d (fun j ↦ (k j : ℝ)) q)) = _
  rw [hzeta, raySingerTorsion_supersymmetricModeProfile]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ]
  ring
/-- **Hermitian Dolbeault Eigenmode Pair Unit-Norm Bridge**: for any formally adjoint complex
`(d₀, d₀Adj, d₁, d₁Adj)` with `d₁ ∘ d₀ = 0` and any nonzero `bottomDolbeaultLaplacian` eigenmode
`u` of eigenvalue `μ > 0`, `d₀ u` is a nonzero `hodgeDolbeaultLaplacian` eigenmode of the same
eigenvalue `μ` and the paired `singleModeHeat μ` Quillen norm of `‖d₀ u‖ / ‖u‖` equals `1`. -/
theorem dolbeaultQuillenNorm_bottomEigenmode_eq_one
    {E₀ E₁ E₂ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    {d₀ : E₀ →ₗ[ℂ] E₁} {d₀Adj : E₁ →ₗ[ℂ] E₀} {d₁ : E₁ →ₗ[ℂ] E₂} (d₁Adj : E₂ →ₗ[ℂ] E₁)
    (hd₀ : ∀ x y, inner ℂ (d₀ x) y = inner ℂ x (d₀Adj y)) (hcomp : d₁.comp d₀ = 0)
    {μ : ℝ} (hμ : 0 < μ) {u : E₀} (hu_ne : u ≠ 0)
    (hu : bottomDolbeaultLaplacian d₀ d₀Adj u = (μ : ℂ) • u) :
    d₀ u ≠ 0 ∧
      hodgeDolbeaultLaplacian d₀ d₀Adj d₁ d₁Adj (d₀ u) = (μ : ℂ) • d₀ u ∧
      dolbeaultHeatTorsion 1 ![singleModeHeat μ, singleModeHeat μ] ![0, 0] ![1, 1] =
        Real.log μ ∧
      dolbeaultQuillenNorm 1 ![singleModeHeat μ, singleModeHeat μ] ![0, 0] ![1, 1]
        (‖d₀ u‖ / ‖u‖) = 1 := by
  have hs := positiveEigenmode_supersymmetry_bottom d₁Adj hd₀ hcomp hμ hu_ne hu
  have hratio : ‖d₀ u‖ / ‖u‖ = Real.sqrt μ := by
    rw [norm_apply_of_bottom_eigenmode hd₀ hμ.le hu,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu_ne)]
  have htor : dolbeaultHeatTorsion 1 ![singleModeHeat μ, singleModeHeat μ] ![0, 0] ![1, 1] =
      Real.log μ := by
    rw [dolbeaultHeatTorsion_curve]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [realHeatZetaDerivZero_singleMode hμ, neg_neg]
  refine ⟨hs.1, hs.2.1, htor, ?_⟩
  rw [dolbeaultQuillenNorm_def, htor, hratio, quillenNorm_def,
    show Real.log μ = Real.log ((Real.sqrt μ) ^ 2) by rw [Real.sq_sqrt hμ.le]]
  exact exp_neg_log_sq_div_two_mul (Real.sqrt_pos.mpr hμ)
/-- **Acyclic Matrix Cochain Heat-Trace Torsion Formula**: for an `n × n` complex matrix `A` whose
Gram operator `Aᴴ * A` has positive eigenvalues `Λ : Fin n → ℝ` (`∏ i, Λ i = ‖A.det‖ ^ 2`), the
paired finite-spectrum `dolbeaultHeatTorsion` equals `log (‖A.det‖ ^ 2)`. -/
theorem dolbeaultHeatTorsion_matrix_cochain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i) (hprod : ∏ i : Fin n, Λ i = ‖A.det‖ ^ 2) :
    dolbeaultHeatTorsion 1 ![finiteSpectrumHeat n Λ, finiteSpectrumHeat n Λ]
        ![0, 0] ![(n : ℝ), (n : ℝ)] =
      Real.log (‖A.det‖ ^ 2) := by
  rw [dolbeaultHeatTorsion_curve_eq_log_zetaRegDet]
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [zetaRegDet_finiteSpectrum hΛ, hprod]
/-- **Acyclic Matrix Cochain Heat-Trace Unit-Norm Theorem (Bismut–Gillet–Soulé Part I, §1e)**:
for `A : Matrix (Fin n) (Fin n) ℂ` with `IsUnit A.det` and positive singular-value squares `Λ`
satisfying `∏ i, Λ i = ‖A.det‖ ^ 2`, the end-to-end heat-trace Quillen norm of `‖A.det‖` equals
`1` identically! -/
theorem dolbeaultQuillenNorm_matrix_cochain_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i)
    (hprod : ∏ i : Fin n, Λ i = ‖A.det‖ ^ 2) :
    dolbeaultQuillenNorm 1 ![finiteSpectrumHeat n Λ, finiteSpectrumHeat n Λ]
        ![0, 0] ![(n : ℝ), (n : ℝ)] ‖A.det‖ = 1 := by
  rw [dolbeaultQuillenNorm_def, dolbeaultHeatTorsion_matrix_cochain A hΛ hprod]
  exact quillenNorm_matrix_det_eq_one A hA
/-- Squared norm and `HermitianGradedNorm` packaging of the acyclic `GL_n(ℂ)` matrix cochain
cancellation (`dolbeaultQuillenNormSq = 1`, `dolbeaultQuillenGradedNorm = 1`). -/
theorem dolbeaultQuillenGradedNorm_matrix_cochain_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) {Λ : Fin n → ℝ} (hΛ : ∀ i, 0 < Λ i)
    (hprod : ∏ i : Fin n, Λ i = ‖A.det‖ ^ 2) :
    dolbeaultQuillenNormSq 1 ![finiteSpectrumHeat n Λ, finiteSpectrumHeat n Λ]
        ![0, 0] ![(n : ℝ), (n : ℝ)] ‖A.det‖ = 1 ∧
      dolbeaultQuillenGradedNorm 1 ![finiteSpectrumHeat n Λ, finiteSpectrumHeat n Λ]
        ![0, 0] ![(n : ℝ), (n : ℝ)] ‖A.det‖ 0 = 1 := by
  have hsq : dolbeaultQuillenNormSq 1 ![finiteSpectrumHeat n Λ, finiteSpectrumHeat n Λ]
      ![0, 0] ![(n : ℝ), (n : ℝ)] ‖A.det‖ = 1 := by
    rw [← dolbeaultQuillenNorm_sq, dolbeaultQuillenNorm_matrix_cochain_eq_one A hA hΛ hprod,
      one_pow]
  refine ⟨hsq, ?_⟩
  ext
  · rw [dolbeaultQuillenGradedNorm_logScale, dolbeaultQuillenLogShift_def, quillenLogShift_def,
      ← dolbeaultQuillenNormSq_def, hsq, Real.log_one, neg_zero, HermitianGradedNorm.one_logScale]
  · rfl
/-- Positive-mode heat-trace family of the `1`-parameter cohomology-jumping complex `ℂ →[·α] ℂ`. -/
noncomputable def jumpingComplexHeat (α : ℂ) : Fin 2 → ℝ → ℝ :=
  if α = 0 then 0 else ![singleModeHeat (‖α‖ ^ 2), singleModeHeat (‖α‖ ^ 2)]
/-- Definitional unfolding of `jumpingComplexHeat`. -/
theorem jumpingComplexHeat_def (α : ℂ) :
    jumpingComplexHeat α =
      if α = 0 then 0 else ![singleModeHeat (‖α‖ ^ 2), singleModeHeat (‖α‖ ^ 2)] := rfl
/-- Small-`t` constant-term count of `jumpingComplexHeat α` (`0` at `α = 0`, `![1, 1]` else). -/
noncomputable def jumpingComplexConstTerm (α : ℂ) : Fin 2 → ℝ :=
  if α = 0 then 0 else ![1, 1]
/-- Definitional unfolding of `jumpingComplexConstTerm`. -/
theorem jumpingComplexConstTerm_def (α : ℂ) :
    jumpingComplexConstTerm α = if α = 0 then 0 else ![1, 1] := rfl
/-- **Exact Heat-Trace Realization of `jumpingAnalyticTorsion`**: for every `α ∈ ℂ`,
`dolbeaultHeatTorsion 1` of `jumpingComplexHeat α` equals `jumpingAnalyticTorsion α`. -/
theorem dolbeaultHeatTorsion_jumpingComplexHeat (α : ℂ) :
    dolbeaultHeatTorsion 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α) =
      jumpingAnalyticTorsion α := by
  by_cases hα : α = 0
  · subst hα
    simp only [jumpingComplexHeat_def, jumpingComplexConstTerm_def, ↓reduceIte,
      dolbeaultHeatTorsion_zero_heat, jumpingAnalyticTorsion_zero]
  · have hpos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    simp only [jumpingComplexHeat_def, jumpingComplexConstTerm_def, hα, ↓reduceIte,
      dolbeaultHeatTorsion_curve, jumpingAnalyticTorsion_of_ne_zero hα, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    rw [realHeatZetaDerivZero_singleMode hpos, neg_neg]
/-- **End-to-End `C^∞` Smoothness of `dolbeaultQuillenNorm` Across the Cohomology Jump**. -/
theorem contDiff_dolbeaultQuillenNorm_jumpingComplexHeat :
    (∀ α : ℂ, dolbeaultQuillenNorm 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α)
        (jumpingHarmonicL2Norm α) = 1) ∧
      ContDiff ℝ ⊤ (fun z : ℂ ↦
        dolbeaultQuillenNorm 1 (jumpingComplexHeat z) 0 (jumpingComplexConstTerm z)
          (jumpingHarmonicL2Norm z)) := by
  have heval : ∀ α : ℂ,
      dolbeaultQuillenNorm 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α)
        (jumpingHarmonicL2Norm α) = 1 := fun α ↦ by
    rw [dolbeaultQuillenNorm_def, dolbeaultHeatTorsion_jumpingComplexHeat,
      quillenNorm_jumpingComplex_eq_one]
  refine ⟨heval, ?_⟩
  rw [funext heval]
  exact contDiff_const

end FiniteSpectrumAndMatrixCochain

/-! ### 4. BGS Curve Determinant, Pluricanonical `13 λ₁` Mumford Law, and Arithmetic Chow -/

section CurveDeterminantAndMumfordSynthesis

open CategoryTheory AlgebraicGeometry

/-- **Algebraic Curve Vector-Bundle Riemann–Roch Formula**: on a nonempty scheme `C` over a field
`K` whose global functions are constants (`Surjective (baseRingToGlobalSections K C)`), every
constant-rank `r` finite locally free sheaf `E` satisfies `χ(C, E) = deg_K(E) + r · (1 - g(C))`. -/
theorem curve_eulerChar_eq_deg_add_rank_mul_one_sub_genus (K : Type*) [Field K]
    {C : Scheme} [C.Over (Spec (.of K))] [Nonempty C]
    [FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1)]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections K C))
    {r : ℕ} (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank C r) :
    Scheme.Modules.eulerCharBelow K C E.obj.obj 2 =
      E.vectorBundleDegree K + (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  have hdeg := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_def K E
  have htriv := TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K hφ
  rw [htriv] at hdeg
  linarith
/-- **Curve Determinant Riemann–Roch Synthesis (`CurveDeterminant` Bridge)**: on a regular proper
integral curve `C` over `K` with `Γ(C, 𝒪_C) = K`, the Euler characteristic of any rank-`r` vector
bundle `E` is governed by its determinant line bundle `det E` and genus `g(C)`:
`χ(C, E) = eulerDegree_K(det E) + r · (1 - g(C))`. -/
theorem curve_eulerChar_eq_det_eulerDeg_add_rank_mul_one_sub_genus (K : Type*) [Field K]
    {C : Scheme} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint C,
      IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [FiniteDimensional K (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1)]
    (hφ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections K C))
    {r : ℕ} (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank C r) :
    Scheme.Modules.eulerCharBelow K C E.obj.obj 2 =
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant C r).obj E).eulerDegree K +
        (r : ℤ) * (1 - (C.genus K : ℤ)) := by
  rw [curve_eulerChar_eq_deg_add_rank_mul_one_sub_genus K hφ E,
    TauCeti.AlgebraicGeometry.vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver K E]
/-- Unconditional specialization on `projectiveLine K` (`g = 0`): for any rank-`r` vector bundle
`E` on `ℙ¹_K`, `χ(ℙ¹_K, E) = eulerDegree_K(det E) + r`. -/
theorem projectiveLine_eulerChar_eq_det_eulerDeg_add_rank (K : Type*) [Field K] {r : ℕ}
    (E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
      (TauCeti.AlgebraicGeometry.projectiveLine K) r) :
    Scheme.Modules.eulerCharBelow K (TauCeti.AlgebraicGeometry.projectiveLine K) E.obj.obj 2 =
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
        (TauCeti.AlgebraicGeometry.projectiveLine K) r).obj E).eulerDegree K + (r : ℤ) := by
  have hfd1 := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver K
    (X := TauCeti.AlgebraicGeometry.projectiveLine K) 1
  have hrr := curve_eulerChar_eq_det_eulerDeg_add_rank_mul_one_sub_genus K
    (TauCeti.AlgebraicGeometry.projectiveLine.bijective_baseRingToGlobalSections K).surjective E
  rw [TauCeti.AlgebraicGeometry.projectiveLine.genus_eq_zero K, Nat.cast_zero, sub_zero,
    mul_one] at hrr
  exact hrr
/-- Compatibility of `gradedKnudsenMumfordPic` (`GradedLine`) with `bettiEulerChar 1` and
cohomological shift `[1]` on `dolbeaultQuillenGradedNorm`. -/
theorem gradedKnudsenMumfordPic_and_quillenGradedNorm_swap {R : Type*} [CommRing R]
    (r₀ r₁ : ℕ) (P₀ P₁ : Type*) [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀]
    [Module.Projective R P₀] [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁]
    [Module.Projective R P₁]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (d : ℕ) (θ : Fin (d + 1) → ℝ → ℝ) (c_neg1 c_0 : Fin (d + 1) → ℝ) (ν : ℝ) :
    (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁).rankDeg = bettiEulerChar 1 ![r₀, r₁] ∧
      gradedKnudsenMumfordPic R r₁ r₀ P₁ P₀ hr₁ hr₀ =
        (gradedKnudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁)⁻¹ ∧
      dolbeaultQuillenGradedNorm d (-θ) (-c_neg1) (-c_0) ν⁻¹ (-bettiEulerChar 1 ![r₀, r₁]) =
        (dolbeaultQuillenGradedNorm d θ c_neg1 c_0 ν (bettiEulerChar 1 ![r₀, r₁]))⁻¹ := by
  refine ⟨?_, gradedKnudsenMumfordPic_swap R r₀ r₁ P₀ P₁ hr₀ hr₁, ?_⟩
  · rw [rankDeg_gradedKnudsenMumfordPic, bettiEulerChar_curve]
    rfl
  · rw [dolbeaultQuillenGradedNorm_def, dolbeaultQuillenGradedNorm_def,
      dolbeaultHeatTorsion_neg, quillenGradedNorm_neg_inv]
/-- **Pluricanonical Curve Euler Characteristic** `χ(C, ω_C^{⊗ n}) = (2n - 1)(g - 1) ∈ ℤ`. -/
def pluricanonicalCurveEuler (g n : ℤ) : ℤ := (2 * n - 1) * (g - 1)
/-- Definitional unfolding of `pluricanonicalCurveEuler`. -/
theorem pluricanonicalCurveEuler_def (g n : ℤ) :
    pluricanonicalCurveEuler g n = (2 * n - 1) * (g - 1) := rfl
/-- Riemann–Roch decomposition `χ(C, ω_C^{⊗ n}) = n(2g - 2) + (1 - g)`. -/
theorem pluricanonicalCurveEuler_eq_riemannRoch (g n : ℤ) :
    pluricanonicalCurveEuler g n = n * (2 * g - 2) + (1 - g) := by
  rw [pluricanonicalCurveEuler_def]
  ring
@[simp, grind =] theorem pluricanonicalCurveEuler_zero_right (g : ℤ) :
    pluricanonicalCurveEuler g 0 = 1 - g := by
  rw [pluricanonicalCurveEuler_def]
  ring
@[simp, grind =] theorem pluricanonicalCurveEuler_one_right (g : ℤ) :
    pluricanonicalCurveEuler g 1 = g - 1 := by
  rw [pluricanonicalCurveEuler_def]
  ring
/-- At `n = 2` (quadratic differentials on `ℳ_g`), `pluricanonicalCurveEuler g 2 = 3 * (g - 1)`. -/
@[simp, grind =] theorem pluricanonicalCurveEuler_two_right (g : ℤ) :
    pluricanonicalCurveEuler g 2 = 3 * (g - 1) := by
  rw [pluricanonicalCurveEuler_def]
  ring
/-- **Serre Duality Anti-Symmetry**: `χ(C, ω_C^{⊗ (1 - n)}) = -χ(C, ω_C^{⊗ n})`. -/
theorem pluricanonicalCurveEuler_one_sub (g n : ℤ) :
    pluricanonicalCurveEuler g (1 - n) = -pluricanonicalCurveEuler g n := by
  rw [pluricanonicalCurveEuler_def, pluricanonicalCurveEuler_def]
  ring
/-- **Serre Duality Dichotomy**: `1 - n` negates `pluricanonicalCurveEuler` while fixing
`mumfordExponent`. -/
theorem pluricanonical_serre_duality_dichotomy (g n : ℤ) :
    pluricanonicalCurveEuler g (1 - n) = -pluricanonicalCurveEuler g n ∧
      mumfordExponent (1 - n) = mumfordExponent n :=
  ⟨pluricanonicalCurveEuler_one_sub g n, mumfordExponent_one_sub n⟩
/-- Extraction of `pluricanonicalCurveEuler g n` from `[X¹] quillenCurveCharacteristicSeries n`. -/
theorem pluricanonicalCurveEuler_eq_coeff_one_characteristicSeries (g n : ℤ) :
    (pluricanonicalCurveEuler g n : ℚ) =
      -(2 * (g : ℚ) - 2) * PowerSeries.coeff 1 (quillenCurveCharacteristicSeries n) := by
  rw [coeff_one_quillenCurveCharacteristicSeries, pluricanonicalCurveEuler_def]
  push_cast
  ring
/-- **BGS / Mumford Pluricanonical Step Difference**: `mumfordExponent (n + 1) - μ(n) = 12 * n`. -/
theorem mumfordExponent_add_one_sub (n : ℤ) :
    mumfordExponent (n + 1) - mumfordExponent n = 12 * n := by
  rw [mumfordExponent_def, mumfordExponent_def]
  ring
/-- Integer-power homogeneity of `quillenLogShift` for `k : ℤ` and `0 < ν`. -/
theorem quillenLogShift_zpow (k : ℤ) (T : ℝ) {ν : ℝ} (hν : 0 < ν) :
    quillenLogShift ((k : ℝ) * T) (ν ^ k) = (k : ℝ) * quillenLogShift T ν := by
  rw [quillenLogShift_of_pos (zpow_pos hν k), quillenLogShift_of_pos hν, Real.log_zpow]
  ring
/-- **Pluricanonical Projective Quillen Class** `m • λ_n` in `ProjectiveArithChowRing d`. -/
noncomputable def pluricanonicalProjectiveQuillenClass (d : ℕ) (n m : ℤ) (T ν : ℝ) :
    ProjectiveArithChowRing d :=
  m • projectiveQuillenDetClass d n ((mumfordExponent n : ℝ) * T) (ν ^ mumfordExponent n)
/-- Definitional unfolding of `pluricanonicalProjectiveQuillenClass`. -/
theorem pluricanonicalProjectiveQuillenClass_def (d : ℕ) (n m : ℤ) (T ν : ℝ) :
    pluricanonicalProjectiveQuillenClass d n m T ν =
      m • projectiveQuillenDetClass d n ((mumfordExponent n : ℝ) * T) (ν ^ mumfordExponent n) := rfl
/-- At `n = 0`, `pluricanonicalProjectiveQuillenClass` equals `m • projectiveQuillenDetClass`. -/
@[simp] theorem pluricanonicalProjectiveQuillenClass_zero (d : ℕ) (m : ℤ) (T ν : ℝ) :
    pluricanonicalProjectiveQuillenClass d 0 m T ν = m • projectiveQuillenDetClass d 0 T ν := by
  rw [pluricanonicalProjectiveQuillenClass_def, mumfordExponent_zero, Int.cast_one, one_mul,
    zpow_one]
/-- **Universal Pluricanonical Multiple Identity** (`0 < ν`): `λ_n = mumfordExponent n • λ_0`. -/
theorem pluricanonicalProjectiveQuillenClass_eq_mumford_smul (d : ℕ) (n m : ℤ) (T : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    pluricanonicalProjectiveQuillenClass d n m T ν =
      mumfordExponent n • pluricanonicalProjectiveQuillenClass d 0 m T ν := by
  rw [pluricanonicalProjectiveQuillenClass_def, pluricanonicalProjectiveQuillenClass_zero,
    smul_comm (mumfordExponent n) m, projectiveQuillenDetClass_def, projectiveQuillenDetClass_def,
    mumfordExponent_zero, Int.cast_one, quillenLogShift_zpow (mumfordExponent n) T hν]
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℝ (mumfordExponent n), smul_add, smul_smul, constMetric_eq_smul,
    constMetric_eq_smul, smul_smul]
  congr 2
  · ring
  · ring
/-- **Mumford's `13 λ₁` Arithmetic Chow Theorem** (`0 < ν`): `λ_2 = 13 • λ_0`. -/
theorem pluricanonicalProjectiveQuillenClass_two_eq_thirteen_smul_zero (d : ℕ) (m : ℤ) (T : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    pluricanonicalProjectiveQuillenClass d 2 m T ν =
      (13 : ℤ) • pluricanonicalProjectiveQuillenClass d 0 m T ν := by
  rw [pluricanonicalProjectiveQuillenClass_eq_mumford_smul d 2 m T hν, mumfordExponent_two]
/-- **Unconditional Serre Duality Invariance of `pluricanonicalProjectiveQuillenClass`**. -/
theorem pluricanonicalProjectiveQuillenClass_one_sub (d : ℕ) (n m : ℤ) (T ν : ℝ) :
    pluricanonicalProjectiveQuillenClass d (1 - n) m T ν =
      pluricanonicalProjectiveQuillenClass d n m T ν := by
  rw [pluricanonicalProjectiveQuillenClass_def, pluricanonicalProjectiveQuillenClass_def,
    projectiveQuillenDetClass_def, projectiveQuillenDetClass_def, mumfordExponent_one_sub]
/-- **Pluricanonical `12 n` Step Difference in `ProjectiveArithChowRing d`** (`0 < ν`). -/
theorem pluricanonicalProjectiveQuillenClass_add_one_sub (d : ℕ) (n m : ℤ) (T : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    pluricanonicalProjectiveQuillenClass d (n + 1) m T ν -
        pluricanonicalProjectiveQuillenClass d n m T ν =
      (12 * n) • pluricanonicalProjectiveQuillenClass d 0 m T ν := by
  rw [pluricanonicalProjectiveQuillenClass_eq_mumford_smul d (n + 1) m T hν,
    pluricanonicalProjectiveQuillenClass_eq_mumford_smul d n m T hν, ← sub_smul,
    mumfordExponent_add_one_sub]
/-- Complex volume of `pluricanonicalProjectiveQuillenClass 2 n m T ν` is `(m * μ(n)) / 12`. -/
theorem complexVol_pluricanonicalProjectiveQuillenClass_two (n m : ℤ) (T ν : ℝ) :
    complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
        (pluricanonicalProjectiveQuillenClass 2 n m T ν) =
      ((m : ℝ) * (mumfordExponent n : ℝ)) / 12 := by
  rw [pluricanonicalProjectiveQuillenClass_def, complexVol_def,
    ← Int.cast_smul_eq_zsmul ℝ m, map_smul, projectiveChern_projectiveQuillenDetClass]
  simp only [Nat.reduceSub, pow_one, map_smul, smul_eq_mul]
  have h1 := truncatedComplexInt_hyperplane_pow (n := 2) (by norm_num)
  simp only [Nat.reduceSub, pow_one] at h1
  rw [h1]
  ring
/-- **Mumford's `13 λ₁` Differential-Form Surface Curvature Relation** (`n = 2` vs `n = 0`). -/
theorem quillenSurfaceCurvature_pluricanonical_two_eq_thirteen_mul_zero
    {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (x : Ω) :
    quillenSurfaceCurvature 1 x (-((2 : ℤ) : ℝ) • x) ((((2 : ℤ) : ℝ) ^ 2 / 2) • x ^ 2) =
      (13 : ℤ) •
        quillenSurfaceCurvature 1 x (-((0 : ℤ) : ℝ) • x) ((((0 : ℤ) : ℝ) ^ 2 / 2) • x ^ 2) := by
  rw [quillenSurfaceCurvature_pluricanonical 2 x, quillenSurfaceCurvature_pluricanonical 0 x,
    mumfordExponent_two, mumfordExponent_zero, ← Int.cast_smul_eq_zsmul ℝ (13 : ℤ), smul_smul]
  norm_num

end CurveDeterminantAndMumfordSynthesis

/-! ### 5. Concrete Joint Non-Vacuity Witness and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Explicit evaluation of `dolbeaultHeatTorsion 2` and `dolbeaultQuillenNormSq 2` on the
supersymmetrically paired positive spectrum `{4, 9}` of the Euclidean Dolbeault complex
`ℂ² →[witnessDolbeaultD0] ℂ³ →[witnessDolbeaultD1] ℂ¹`. -/
theorem witnessDolbeault_heatTorsion_and_quillenNormSq :
    dolbeaultHeatTorsion 2
        ![singleModeHeat 4, finiteSpectrumHeat 2 ![4, 9], singleModeHeat 9]
        ![0, 0, 0] ![1, 2, 1] = Real.log 4 - Real.log 9 ∧
      dolbeaultQuillenNormSq 2
        ![singleModeHeat 4, finiteSpectrumHeat 2 ![4, 9], singleModeHeat 9]
        ![0, 0, 0] ![1, 2, 1] 1 = 9 / 4 := by
  have h9 : (0 : ℝ) < 9 := by norm_num
  have h49 : ∀ i : Fin 2, 0 < (![(4 : ℝ), 9] i) := fun i ↦ by
    fin_cases i
    · norm_num
    · norm_num
  have hm2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · rw [dolbeaultHeatTorsion_def, raySingerTorsion_two]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hm2, realHeatZetaDerivZero_finiteSpectrum h49, realHeatZetaDerivZero_singleMode h9,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [dolbeaultQuillenNormSq_surface]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hm2, zetaRegDet_finiteSpectrum h49, zetaRegDet_singleMode h9, Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
/-- **Joint Non-Vacuity Synthesis Witness (`0` Custom Axioms)**: simultaneously inhabits `ℙ¹_ℚ`,
`GradedPic ℤ[√-5]`, `(witnessDolbeaultD0, witnessDolbeaultD1)`, `shiftedWeylPoleHeat`, `GL_2(ℂ)`,
and Mumford's `13 λ₁` class in `ProjectiveArithChowRing 2`. -/
theorem quillenAnalyticTorsion_joint_witness (α : ℂ) :
    let E_P1 := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.biprodLine
      (TauCeti.AlgebraicGeometry.projectiveLine.twistingInvertibleSheaf ℚ 2)
      (TauCeti.AlgebraicGeometry.projectiveLine.twistingInvertibleSheaf ℚ (-1))
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 3]
    (Nontrivial (TauCeti.AlgebraicGeometry.projectiveLine ℚ) ∧
      AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℚ
        (TauCeti.AlgebraicGeometry.projectiveLine ℚ) E_P1.obj.obj 2 = 3 ∧
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
        (TauCeti.AlgebraicGeometry.projectiveLine ℚ) 2).obj E_P1).eulerDegree ℚ = 1) ∧
    gradedKnudsenMumfordPic (Zsqrtd (-5)) 1 1 Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal (congrFun Module.rankAtStalk_self) ≠ 1 ∧
    (witnessDolbeaultD1.comp witnessDolbeaultD0 = 0 ∧
      dolbeaultQuillenNormSq 2
        ![singleModeHeat 4, finiteSpectrumHeat 2 ![4, 9], singleModeHeat 9]
        ![0, 0, 0] ![1, 2, 1] 1 = 9 / 4) ∧
    dolbeaultQuillenNormSq 1 ![singleModeHeat 1, shiftedWeylPoleHeat] ![0, 1] ![1, 1] 1 =
      (Real.exp 1)⁻¹ ∧
    dolbeaultQuillenNorm 1 ![finiteSpectrumHeat 2 ![4, 9], finiteSpectrumHeat 2 ![4, 9]]
        ![0, 0] ![(2 : ℝ), 2] ‖A₂.det‖ = 1 ∧
    (pluricanonicalProjectiveQuillenClass 2 2 1
        (dolbeaultHeatTorsion 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α))
        (jumpingHarmonicL2Norm α) =
      (13 : ℤ) • pluricanonicalProjectiveQuillenClass 2 0 1 0 1 ∧
      complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
        (pluricanonicalProjectiveQuillenClass 2 2 1 0 1) = 13 / 12) := by
  intro E_P1 A₂
  have hrel := TauCeti.AlgebraicGeometry.relativeDimensionLE_one_of_isCurveOver ℚ
    (X := TauCeti.AlgebraicGeometry.projectiveLine ℚ)
  have hfd0 := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver ℚ
    (X := TauCeti.AlgebraicGeometry.projectiveLine ℚ) 0
  have hfd1 := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_trivial_of_isCurveOver ℚ
    (X := TauCeti.AlgebraicGeometry.projectiveLine ℚ) 1
  have hnt := TauCeti.AlgebraicGeometry.projectiveLine.exists_mumfordStability_witnesses.1
  have hdeg_E : E_P1.vectorBundleDegree ℚ = 1 := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprodLine,
      TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingInvertibleSheaf,
      TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingInvertibleSheaf]
    norm_num
  have hdet_E : ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant
      (TauCeti.AlgebraicGeometry.projectiveLine ℚ) 2).obj E_P1).eulerDegree ℚ = 1 := by
    rw [← TauCeti.AlgebraicGeometry.vectorBundleDegree_eq_eulerDegree_determinant_of_isCurveOver
      ℚ E_P1, hdeg_E]
  have hχ_E : AlgebraicGeometry.Scheme.Modules.eulerCharBelow ℚ
      (TauCeti.AlgebraicGeometry.projectiveLine ℚ) E_P1.obj.obj 2 = 3 := by
    rw [projectiveLine_eulerChar_eq_det_eulerDeg_add_rank ℚ E_P1, hdet_E]
    norm_num
  have hdet_A₂ : A₂.det = 6 := by
    simp only [A₂, Matrix.det_diagonal, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hA₂_unit : IsUnit A₂.det := by
    rw [hdet_A₂]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have h49_pos : ∀ i : Fin 2, 0 < (![(4 : ℝ), 9] i) := fun i ↦ by
    fin_cases i
    · norm_num
    · norm_num
  have h49_prod : (∏ i : Fin 2, ![(4 : ℝ), 9] i) = ‖A₂.det‖ ^ 2 := by
    rw [Fin.prod_univ_two, hdet_A₂]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hweyl : dolbeaultQuillenNormSq 1 ![singleModeHeat 1, shiftedWeylPoleHeat]
      ![0, 1] ![1, 1] 1 = (Real.exp 1)⁻¹ := by
    rw [dolbeaultQuillenNormSq_curve]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, one_pow, mul_one,
      zetaRegDet_shiftedWeylPoleHeat]
  have hmum : pluricanonicalProjectiveQuillenClass 2 2 1
      (dolbeaultHeatTorsion 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α))
      (jumpingHarmonicL2Norm α) =
      (13 : ℤ) • pluricanonicalProjectiveQuillenClass 2 0 1 0 1 := by
    rw [dolbeaultHeatTorsion_jumpingComplexHeat,
      pluricanonicalProjectiveQuillenClass_two_eq_thirteen_smul_zero 2 1 _
        (jumpingHarmonicL2Norm_pos α),
      pluricanonicalProjectiveQuillenClass_zero, pluricanonicalProjectiveQuillenClass_zero,
      one_smul, one_smul, projectiveQuillenDetClass_def, projectiveQuillenDetClass_def,
      quillenLogShift_jumpingComplex_eq_zero, quillenLogShift_zero_one]
  have hvol : complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
      (pluricanonicalProjectiveQuillenClass 2 2 1 0 1) = 13 / 12 := by
    rw [complexVol_pluricanonicalProjectiveQuillenClass_two, mumfordExponent_two]
    norm_num
  exact ⟨⟨hnt, hχ_E, hdet_E⟩, gradedKnudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one,
    ⟨witnessDolbeault_comp_eq_zero, witnessDolbeault_heatTorsion_and_quillenNormSq.2⟩, hweyl,
    dolbeaultQuillenNorm_matrix_cochain_eq_one A₂ hA₂_unit h49_pos h49_prod, ⟨hmum, hvol⟩⟩
/-- **Sharpness Counterexample 1 (Unregularized Mellin Divergence & Conformal Anomaly)**:
omitting the Seeley–DeWitt `t⁻¹` pole or `c_0 = 1` constant term makes the Mellin torsion integrand
diverge on `(0, 1]`, whereas subtracting `(1, 1)` yields finite torsion `1` and conformal shift
`2` at `c = exp 1`. -/
theorem unregularized_mellin_divergence_and_anomaly_sharpness :
    ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹ * weylPoleHeat t) (Ioc 0 1) ∧
      ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹ * (shiftedWeylPoleHeat t - t⁻¹)) (Ioc 0 1) ∧
      dolbeaultHeatTorsion 1 ![0, shiftedWeylPoleHeat] ![0, 1] ![0, 1] = 1 ∧
      dolbeaultHeatTorsion 1 ![0, fun t ↦ shiftedWeylPoleHeat (Real.exp 1 * t)]
        ![0, (Real.exp 1)⁻¹] ![0, 1] = 2 := by
  have h1 : ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹ * weylPoleHeat t) (Ioc 0 1) := by
    rw [weylPoleHeat_def]
    exact not_integrableOn_inv_mul_weylPoleHeat_Ioc
  have h2 : ¬ IntegrableOn (fun t : ℝ ↦ t⁻¹ * (shiftedWeylPoleHeat t - t⁻¹)) (Ioc 0 1) := by
    rw [shiftedWeylPoleHeat_def]
    exact not_integrableOn_inv_mul_shiftedWeylPoleHeat_sub_pole_Ioc
  have h3 : dolbeaultHeatTorsion 1 ![0, shiftedWeylPoleHeat] ![0, 1] ![0, 1] = 1 := by
    rw [dolbeaultHeatTorsion_curve]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      realHeatZetaDerivZero_shiftedWeylPoleHeat, neg_neg]
  have h0_s : IntegrableOn
      (fun t : ℝ ↦ t⁻¹ * (shiftedWeylPoleHeat t - t⁻¹ * 1 - 1)) (Ioc 0 1) := by
    refine (integrableOn_weylPoleHeat_Ioc.add
      (integrableOn_singleModeHeat_Ioc zero_lt_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    simp only [Pi.add_apply, shiftedWeylPoleHeat_apply, weylPoleHeat_apply, singleModeHeat_apply,
      neg_one_mul]
    ring
  have htop_s : IntegrableOn (fun t : ℝ ↦ t⁻¹ * shiftedWeylPoleHeat t) (Ioi 1) := by
    refine (integrableOn_weylPoleHeat_Ioi.add
      (integrableOn_singleModeHeat_Ioi zero_lt_one)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply, shiftedWeylPoleHeat_apply, weylPoleHeat_apply, singleModeHeat_apply,
      neg_one_mul]
    ring
  have h4 : dolbeaultHeatTorsion 1 ![0, fun t ↦ shiftedWeylPoleHeat (Real.exp 1 * t)]
      ![0, (Real.exp 1)⁻¹] ![0, 1] = 2 := by
    rw [dolbeaultHeatTorsion_curve]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ * 1 from (mul_one _).symm,
      realHeatZetaDerivZero_scale (Real.exp_pos 1) h0_s htop_s,
      realHeatZetaDerivZero_shiftedWeylPoleHeat, Real.log_exp]
    ring
  exact ⟨h1, h2, h3, h4⟩
/-- **Wrong-Sign Quillen Factor** `exp(+T / 2) · ν`, flipping `-T / 2` to `+T / 2`. -/
noncomputable def wrongSignQuillenNorm (torsion l2Norm : ℝ) : ℝ := Real.exp (torsion / 2) * l2Norm
/-- Definitional unfolding of `wrongSignQuillenNorm`. -/
theorem wrongSignQuillenNorm_def (torsion l2Norm : ℝ) :
    wrongSignQuillenNorm torsion l2Norm = Real.exp (torsion / 2) * l2Norm := rfl
/-- At `α = 0`, `wrongSignQuillenNorm` on `ℂ →[·α] ℂ` equals `1`. -/
theorem wrongSignQuillenNorm_jumpingComplex_zero :
    wrongSignQuillenNorm (jumpingAnalyticTorsion 0) (jumpingHarmonicL2Norm 0) = 1 := by
  rw [wrongSignQuillenNorm_def, jumpingAnalyticTorsion_zero, jumpingHarmonicL2Norm_zero, zero_div,
    Real.exp_zero, mul_one]
/-- For `α ≠ 0`, `wrongSignQuillenNorm` equals `‖α‖ ^ 2` rather than `1`. -/
theorem wrongSignQuillenNorm_jumpingComplex_of_ne_zero {α : ℂ} (hα : α ≠ 0) :
    wrongSignQuillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) = ‖α‖ ^ 2 := by
  rw [wrongSignQuillenNorm_def, jumpingAnalyticTorsion_of_ne_zero hα,
    jumpingHarmonicL2Norm_of_ne_zero hα, Real.log_pow, Nat.cast_ofNat,
    show 2 * Real.log ‖α‖ / 2 = Real.log ‖α‖ by ring, Real.exp_log (norm_pos_iff.mpr hα), sq]

private lemma exp_mul_log_sq_mul_pos {κ r : ℝ} (hr : 0 < r) :
    Real.exp (κ * Real.log (r ^ 2)) * r = Real.exp ((2 * κ + 1) * Real.log r) := by
  calc Real.exp (κ * Real.log (r ^ 2)) * r
      = Real.exp (κ * (2 * Real.log r)) * Real.exp (Real.log r) := by
          rw [Real.log_pow, Nat.cast_ofNat, Real.exp_log hr]
    _ = Real.exp ((2 * κ + 1) * Real.log r) := by
          rw [← Real.exp_add]
          congr 1
          ring
/-- **Sharpness Counterexample 2 (Uniqueness of Quillen's `-1 / 2` Torsion Exponent)**:
for *any* real exponent `κ ∈ ℝ`, `α ↦ exp(κ · jumpingAnalyticTorsion α) · jumpingHarmonicL2Norm α`
is continuous at the cohomology jump `α = 0` **if and only if** `κ = -1 / 2`! -/
theorem continuousAt_exp_mul_jumpingComplex_zero_iff (κ : ℝ) :
    ContinuousAt
        (fun α : ℂ ↦ Real.exp (κ * jumpingAnalyticTorsion α) * jumpingHarmonicL2Norm α) 0 ↔
      κ = -1 / 2 := by
  refine ⟨fun hcont ↦ ?_, fun hκ ↦ ?_⟩
  · by_contra hne
    have hp_ne : 2 * κ + 1 ≠ 0 := fun h0 ↦ hne (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
    rcases lt_trichotomy (2 * κ + 1) 0 with hp_neg | hp_zero | hp_pos
    · set r : ℝ := min (δ / 2) (Real.exp (2 / (2 * κ + 1)))
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (Real.exp_pos _)
      have hc_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm : ‖((r : ℝ) : ℂ)‖ = r :=
        (Complex.norm_real r).trans (Real.norm_of_nonneg hr_pos.le)
      have hlog_le : Real.log r ≤ 2 / (2 * κ + 1) := by
        have hm := Real.log_le_log hr_pos (min_le_right (δ / 2) (Real.exp (2 / (2 * κ + 1))))
        rwa [Real.log_exp] at hm
      have hprod_ge : 2 ≤ (2 * κ + 1) * Real.log r := by
        linarith [mul_le_mul_of_nonpos_left hlog_le hp_neg.le, mul_div_cancel₀ 2 hp_ne]
      have hval := hδ (x := ((r : ℝ) : ℂ)) (by
        rw [dist_zero_right, hnorm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      simp only [jumpingAnalyticTorsion_of_ne_zero hc_ne, jumpingHarmonicL2Norm_of_ne_zero hc_ne,
        jumpingAnalyticTorsion_zero, jumpingHarmonicL2Norm_zero, mul_zero, Real.exp_zero, mul_one,
        hnorm, exp_mul_log_sq_mul_pos hr_pos] at hval
      have hge3 : 3 ≤ Real.exp ((2 * κ + 1) * Real.log r) := by
        linarith [Real.add_one_le_exp ((2 * κ + 1) * Real.log r)]
      rw [Real.dist_eq, abs_of_pos (by linarith)] at hval
      linarith
    · exact hp_ne hp_zero
    · set r : ℝ := min (δ / 2) (Real.exp (-2 / (2 * κ + 1)))
      have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (Real.exp_pos _)
      have hc_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm : ‖((r : ℝ) : ℂ)‖ = r :=
        (Complex.norm_real r).trans (Real.norm_of_nonneg hr_pos.le)
      have hlog_le : Real.log r ≤ -2 / (2 * κ + 1) := by
        have hm := Real.log_le_log hr_pos (min_le_right (δ / 2) (Real.exp (-2 / (2 * κ + 1))))
        rwa [Real.log_exp] at hm
      have hprod_le : (2 * κ + 1) * Real.log r ≤ -2 := by
        linarith [mul_le_mul_of_nonneg_left hlog_le hp_pos.le, mul_div_cancel₀ (-2) hp_ne]
      have hval := hδ (x := ((r : ℝ) : ℂ)) (by
        rw [dist_zero_right, hnorm]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
      simp only [jumpingAnalyticTorsion_of_ne_zero hc_ne, jumpingHarmonicL2Norm_of_ne_zero hc_ne,
        jumpingAnalyticTorsion_zero, jumpingHarmonicL2Norm_zero, mul_zero, Real.exp_zero, mul_one,
        hnorm, exp_mul_log_sq_mul_pos hr_pos] at hval
      have hle_exp : Real.exp ((2 * κ + 1) * Real.log r) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr hprod_le
      have hexp2_lt : Real.exp (-2) ≤ 1 / 3 := by
        rw [Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
        exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hval
      linarith
  · subst hκ
    have heq : (fun α : ℂ ↦
        Real.exp (-1 / 2 * jumpingAnalyticTorsion α) * jumpingHarmonicL2Norm α) =
          fun α : ℂ ↦ quillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) := by
      ext α
      rw [quillenNorm_def]
      congr 2
      ring
    rw [heq]
    exact continuous_quillenNorm_jumpingComplex.continuousAt
/-- **Wrong Torsion Sign Discontinuity Theorem**: flipping `exp(-T/2)` to `exp(+T/2)`
(`wrongSignQuillenNorm`) destroys continuity at `α = 0` on both `jumpingAnalyticTorsion` and its
end-to-end `dolbeaultHeatTorsion` realization! -/
theorem not_continuousAt_wrongSignQuillenNorm_jumpingComplex_zero :
    ¬ ContinuousAt
        (fun α : ℂ ↦ wrongSignQuillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α))
        0 ∧
      ¬ ContinuousAt
        (fun α : ℂ ↦ wrongSignQuillenNorm
          (dolbeaultHeatTorsion 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α))
          (jumpingHarmonicL2Norm α)) 0 := by
  have hbad : ¬ ContinuousAt
      (fun α : ℂ ↦ wrongSignQuillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α))
      0 := by
    have hfn : (fun α : ℂ ↦
        wrongSignQuillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α)) =
          fun α : ℂ ↦ Real.exp ((1 / 2 : ℝ) * jumpingAnalyticTorsion α) *
            jumpingHarmonicL2Norm α := by
      ext α
      rw [wrongSignQuillenNorm_def]
      congr 2
      ring
    rw [hfn, continuousAt_exp_mul_jumpingComplex_zero_iff]
    norm_num
  refine ⟨hbad, ?_⟩
  have heq : (fun α : ℂ ↦ wrongSignQuillenNorm
      (dolbeaultHeatTorsion 1 (jumpingComplexHeat α) 0 (jumpingComplexConstTerm α))
      (jumpingHarmonicL2Norm α)) =
        fun α : ℂ ↦ wrongSignQuillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) :=
    funext fun α ↦ by rw [dolbeaultHeatTorsion_jumpingComplexHeat]
  rwa [heq]

end WitnessesAndSharpness

/-! ### 6. Knudsen–Mumford–Deligne Curve Determinant and Quillen Graded Metric Bridge -/

section CurveGradedDeterminantAndDeligneBridge

universe u

open CategoryTheory _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

/-- **Atiyah–Weil Graded Metric Degree and Bundle Rescaling Bridge**: on a regular proper curve
`C / K` (`K` integrally closed in `K(C)`), the degree of `dolbeaultQuillenGradedNorm` indexed by
`(curveGradedCohomologyDet K E).rankDeg` equals `deg_K(det^ℤ_C(E).lineClass) + r(1 - g(C))`, and
governs the archimedean `quillenBundleScaleClass` shift. -/
theorem dolbeaultQuillenGradedNorm_curveGradedCohomologyDet_riemannRoch
    (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [IsIntegrallyClosedIn K C.functionField] {r : ℕ} (E : FixedRank C r)
    (θ : Fin 2 → ℝ → ℝ) (c_neg1 c_0 : Fin 2 → ℝ) (ν c : ℝ)
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (x : R) :
    (dolbeaultQuillenGradedNorm 1 θ c_neg1 c_0 ν
        (curveGradedCohomologyDet K E).rankDeg).rankDeg =
        LineBundleClass.eulerDegree K (schemeGradedBundleDet C r E).lineClass +
          (r : ℤ) * (1 - (C.genus K : ℤ)) ∧
      quillenBundleScaleClass pureArchClosed (curveGradedCohomologyDet K E).rankDeg c x =
        x + constMetric pureArchClosed
          (-((LineBundleClass.eulerDegree K
              (schemeGradedBundleDet C r E).lineClass +
                (r : ℤ) * (1 - (C.genus K : ℤ)) : ℤ) : ℝ) * Real.log c) := by
  have hrr : (curveGradedCohomologyDet K E).rankDeg =
      LineBundleClass.eulerDegree K (schemeGradedBundleDet C r E).lineClass +
        (r : ℤ) * (1 - (C.genus K : ℤ)) := by
    rw [rankDeg_curveGradedCohomologyDet_eq_of_schemeGradedBundleDet,
      rankDeg_schemeGradedBundleDet]
  refine ⟨?_, ?_⟩
  · rw [dolbeaultQuillenGradedNorm_rankDeg, hrr]
  · rw [quillenBundleScaleClass_def, hrr]

/-- **Simultaneous Curve Short-Exact Multiplicativity and Deligne Fiber Vanishing**: along any
short exact sequence `0 → E₁ → E₂ → E₃ → 0` on `C / K` with additive Dolbeault heat torsions and
multiplicative harmonic norms `ν₁, ν₃ ≠ 0`, both `curveGradedCohomologyDet` and
`dolbeaultQuillenGradedNorm` multiply while Deligne's fiber pairing vanishes identically. -/
theorem curveGradedCohomologyDet_and_dolbeaultQuillenGradedNorm_shortExact
    (K : Type u) [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))] [C.IsCurveOver K]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    {r₁ r₂ r₃ : ℕ} {E₁ : FixedRank C r₁} {E₂ : FixedRank C r₂} {E₃ : FixedRank C r₃}
    {f : E₁.obj.obj ⟶ E₂.obj.obj} {g : E₂.obj.obj ⟶ E₃.obj.obj} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact)
    {θ₁ θ₂ θ₃ : Fin 2 → ℝ → ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ : Fin 2 → ℝ} {ν₁ ν₃ : ℝ}
    (hν₁ : ν₁ ≠ 0) (hν₃ : ν₃ ≠ 0)
    (hT : dolbeaultHeatTorsion 1 θ₂ a₂ b₂ =
      dolbeaultHeatTorsion 1 θ₁ a₁ b₁ + dolbeaultHeatTorsion 1 θ₃ a₃ b₃)
    (L₁ L₂ : LineBundleClass C) :
    curveGradedCohomologyDet K E₂ =
        curveGradedCohomologyDet K E₁ * curveGradedCohomologyDet K E₃ ∧
      dolbeaultQuillenGradedNorm 1 θ₂ a₂ b₂ (ν₁ * ν₃) (curveGradedCohomologyDet K E₂).rankDeg =
        dolbeaultQuillenGradedNorm 1 θ₁ a₁ b₁ ν₁ (curveGradedCohomologyDet K E₁).rankDeg *
          dolbeaultQuillenGradedNorm 1 θ₃ a₃ b₃ ν₃ (curveGradedCohomologyDet K E₃).rankDeg ∧
      delignePairingOfDet (curveTwistGradedDetMap K E₂) L₁ L₂ = 1 := by
  have hdet := curveGradedCohomologyDet_shortExact K hS
  have hdeg : (curveGradedCohomologyDet K E₂).rankDeg =
      (curveGradedCohomologyDet K E₁).rankDeg + (curveGradedCohomologyDet K E₃).rankDeg := by
    rw [hdet, GradedPic.rankDeg_mul]
  refine ⟨hdet, ?_, delignePairingOfDet_curveTwistGradedDetMap_eq_one K E₂ L₁ L₂⟩
  rw [dolbeaultQuillenGradedNorm_def, dolbeaultQuillenGradedNorm_def,
    dolbeaultQuillenGradedNorm_def, hT, hdeg, quillenGradedNorm_add_mul hν₁ hν₃]

/-- **Concrete `ℙ¹_ℚ` Deligne–Quillen Witness**: simultaneous non-vacuous evaluation of
`curveGradedCohomologyDet`, `delignePairingOfDet (relativeCurveDetMult 0)`, and
`dolbeaultQuillenGradedNorm` with single-mode eigenvalues `(4, 9)` and `ν = 1`. -/
theorem projectiveLine_delignePairing_and_quillenGradedNorm_witness :
    curveGradedCohomologyDet ℚ (FixedRank.free (projectiveLine ℚ) 2) = ⟨1, 2⟩ ∧
      delignePairingOfDet (relativeCurveDetMult 0)
          (Multiplicative.ofAdd (2, 1)) (Multiplicative.ofAdd (-1, 1)) =
        Multiplicative.ofAdd 1 ∧
      (dolbeaultQuillenGradedNorm 1 ![singleModeHeat 4, singleModeHeat 9] ![0, 0] ![1, 1] 1
          (curveGradedCohomologyDet ℚ
            (FixedRank.free (projectiveLine ℚ) 2)).rankDeg).normSqFactor = 1 / 9 ∧
      (dolbeaultQuillenGradedNorm 1 ![singleModeHeat 4, singleModeHeat 9] ![0, 0] ![1, 1] 1
          (curveGradedCohomologyDet ℚ
            (FixedRank.free (projectiveLine ℚ) 2)).rankDeg).rankDeg = 2 := by
  have hdet := curveGradedCohomologyDet_projectiveLine_free ℚ 2
  refine ⟨hdet, ?_, ?_, ?_⟩
  · rw [delignePairingOfDet_relativeCurveDetMult]
    norm_num
  · rw [dolbeaultQuillenGradedNorm_def, normSqFactor_quillenGradedNorm one_ne_zero,
      ← dolbeaultQuillenNormSq_def, dolbeaultQuillenNormSq_curve]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [zetaRegDet_singleMode (by norm_num)]
    norm_num
  · rw [dolbeaultQuillenGradedNorm_rankDeg, hdet]
    norm_num

end CurveGradedDeterminantAndDeligneBridge

end AlgebraicGeometry.Arakelov
