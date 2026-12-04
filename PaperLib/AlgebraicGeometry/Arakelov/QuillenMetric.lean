/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticChowRing
public import PaperLib.AlgebraicGeometry.Arakelov.CharacteristicSeries

/-!
# Quillen Metrics on Determinant Lines, Cohomology Jumps, and Anomaly Calculus

Let $\pi : X \to S$ be a proper smooth Kähler morphism of complex manifolds and $(E, h^E)$ be a
holomorphic Hermitian vector bundle on $X$. On each fiber $X_s$, Hodge theory endows the
cohomological determinant line
$\lambda(E)_s = \det H^\bullet(X_s, E_s) = \bigotimes_{q=0}^d (\det H^q(X_s, E_s))^{(-1)^q}$
with a naive harmonic $L^2$-norm $\|\cdot\|_{L^2}$. When individual cohomology dimensions
$h^q(X_s, E_s)$ jump across a locus in $S$, the harmonic $L^2$-norm jumps discontinuously even
though the Knudsen–Mumford determinant line bundle $\lambda(E)$ extends canonically across $S$.

Following Quillen (*Funct. Anal. Appl.* 19 (1985), 31–34) and Bismut–Gillet–Soulé (*Comm. Math.
Phys.* 115 (1988), Part I, §§1d–1f), multiplying $\|\cdot\|_{L^2}$ by $\exp(-T / 2)$, where
$T = \sum_{q=0}^d (-1)^q q\,\zeta'_{\Box_{0,q}}(0)$ is the Ray–Singer holomorphic analytic torsion,
produces the **Quillen metric** $\|\cdot\|_Q := e^{-T/2}\|\cdot\|_{L^2}$. The spectral contribution
of small positive eigenvalues approaching zero cancels the cohomological jump of the harmonic
projection, yielding a smooth metric whose first Chern form satisfies the Bismut–Gillet–Soulé
Riemann–Roch curvature formula and Mumford's $6n^2 - 6n + 1$ pluricanonical anomaly law on curves.

## Main declarations

- `AlgebraicGeometry.Arakelov.quillenNorm`, `AlgebraicGeometry.Arakelov.quillenNormSq`,
  `AlgebraicGeometry.Arakelov.quillenLogShift`, `AlgebraicGeometry.Arakelov.HermitianGradedNorm`,
  `AlgebraicGeometry.Arakelov.quillenGradedNorm`: Quillen norm $e^{-T/2}\nu$, squared norm
  $e^{-T}\nu^2$, logarithmic metric shift, graded Hermitian determinant metric group, tensor
  multiplicativity, dual inversion, and exact-sequence Bott–Chern metric defect.
- `AlgebraicGeometry.Arakelov.jumpingHarmonicL2Norm`,
  `AlgebraicGeometry.Arakelov.jumpingAnalyticTorsion`,
  `AlgebraicGeometry.Arakelov.not_continuousAt_jumpingHarmonicL2Norm_zero`,
  `AlgebraicGeometry.Arakelov.not_continuousAt_jumpingAnalyticTorsion_zero`,
  `AlgebraicGeometry.Arakelov.quillenNorm_jumpingComplex_eq_one`,
  `AlgebraicGeometry.Arakelov.contDiff_quillenNorm_jumpingComplex`,
  `AlgebraicGeometry.Arakelov.exp_neg_log_norm_det_sq_mul_norm_det`: Bismut–Gillet–Soulé model
  complex $\mathbb{C} \xrightarrow{\cdot \alpha} \mathbb{C}$ proving raw $L^2$ discontinuity at
  $\alpha = 0$, unconditional Quillen smoothness ($C^\infty$) across the cohomology jump, and the
  nonsingular $n \times n$ matrix generalization on $\mathrm{GL}_n(\mathbb{C})$.
- `AlgebraicGeometry.Arakelov.bettiEulerChar`,
  `AlgebraicGeometry.Arakelov.quillenBundleScaleClass`,
  `AlgebraicGeometry.Arakelov.arithVol_quillenBundleScaleClass`,
  `AlgebraicGeometry.Arakelov.kahlerTorsionNegShift`,
  `AlgebraicGeometry.Arakelov.kahlerHarmonicL2LogShift`,
  `AlgebraicGeometry.Arakelov.kahlerRescaling_betti_cancellation`,
  `AlgebraicGeometry.Arakelov.kahlerRescaling_jump_invariance`: fiberwise Hermitian metric scaling
  ($\|\cdot\|_{Q, c h}^2 = c^{\chi}\|\cdot\|_{Q, h}^2$ and Arakelov volume shift) and Kähler metric
  scaling ($g^{TX} \mapsto c^{-1} g^{TX}$) proving exact cancellation of all individual Betti
  numbers $h^q$.
- `AlgebraicGeometry.Arakelov.quillenCurveCharacteristicSeries`,
  `AlgebraicGeometry.Arakelov.mumfordExponent`,
  `AlgebraicGeometry.Arakelov.coeff_two_quillenCurveCharacteristicSeries`,
  `AlgebraicGeometry.Arakelov.quillenCurveCharacteristicSeries_one_sub`,
  `AlgebraicGeometry.Arakelov.quillenSurfaceCurvature`,
  `AlgebraicGeometry.Arakelov.projectiveQuillenDetClass`: twisted curve generating series
  $\mathrm{Td}(X)\,e^{-nX}$, degree-$0, 1, 2$ evaluations, Serre duality symmetry, Mumford's
  $6n^2 - 6n + 1$ pluricanonical ratio ($13/12$ at $n = 2$), bridges to `PowerSeries.invTodd`,
  `AlgebraicGeometry.bottChernUnivToddSeries`, and `AlgebraicGeometry.gilletSouleRSeries`, and
  concrete realizations in `ProjectiveArithChowRing`.
-/

@[expose] public section

open scoped Nat PowerSeries Matrix

namespace AlgebraicGeometry.Arakelov

private theorem projArithChowSMulCommInst (n : ℕ) :
    SMulCommClass ℝ (ProjectiveArithChowRing n) (ProjectiveArithChowRing n) :=
  let _ : Module ℝ (Polynomial ℝ) := inferInstance
  let _ : SMulCommClass ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : IsScalarTower ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : Module ℝ (TruncatedFormRing n) := inferInstance
  let _ : SMulCommClass ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  let _ : IsScalarTower ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  ⟨fun r x y ↦ TrivSqZeroExt.ext (mul_smul_comm r x.fst y.fst).symm (by
    change r • (x.fst * y.snd + x.snd * y.fst) = x.fst * (r • y.snd) + x.snd * (r • y.fst)
    rw [smul_add, mul_smul_comm, mul_smul_comm])⟩

private theorem projArithChowScalarTowerInst (n : ℕ) :
    IsScalarTower ℝ (ProjectiveArithChowRing n) (ProjectiveArithChowRing n) :=
  let _ : Module ℝ (Polynomial ℝ) := inferInstance
  let _ : SMulCommClass ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : IsScalarTower ℝ (Polynomial ℝ) (Polynomial ℝ) := inferInstance
  let _ : Module ℝ (TruncatedFormRing n) := inferInstance
  let _ : SMulCommClass ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  let _ : IsScalarTower ℝ (TruncatedFormRing n) (TruncatedFormRing n) := inferInstance
  ⟨fun r x y ↦ TrivSqZeroExt.ext (smul_mul_assoc r x.fst y.fst) (by
    change (r • x.fst) * y.snd + (r • x.snd) * y.fst = r • (x.fst * y.snd + x.snd * y.fst)
    rw [smul_add, smul_mul_assoc, smul_mul_assoc])⟩

attribute [local instance] projArithChowSMulCommInst projArithChowScalarTowerInst


/-! ### Part 1: Quillen Metric, Log-Metric Calculus, and Graded Hermitian Determinant Metrics -/

section QuillenNormCalculus

/-- The **Quillen norm** $\|\cdot\|_Q := \exp(-T / 2) \cdot \nu$ on a determinant line, combining
Ray–Singer analytic torsion `torsion` ($T$) with the harmonic $L^2$-norm `l2Norm` ($\nu$). -/
noncomputable def quillenNorm (torsion : ℝ) (l2Norm : ℝ) : ℝ :=
  Real.exp (-torsion / 2) * l2Norm

/-- Definitional unfolding of `quillenNorm`. -/
theorem quillenNorm_def (torsion l2Norm : ℝ) :
    quillenNorm torsion l2Norm = Real.exp (-torsion / 2) * l2Norm := rfl

/-- The **squared Quillen norm** $\|\cdot\|_Q^2 := \exp(-T) \cdot \nu^2$. -/
noncomputable def quillenNormSq (torsion : ℝ) (l2Norm : ℝ) : ℝ :=
  Real.exp (-torsion) * l2Norm ^ 2

/-- Definitional unfolding of `quillenNormSq`. -/
theorem quillenNormSq_def (torsion l2Norm : ℝ) :
    quillenNormSq torsion l2Norm = Real.exp (-torsion) * l2Norm ^ 2 := rfl

/-- The **Quillen logarithmic metric shift** $\log \|\cdot\|_Q^2 = \log(\exp(-T) \cdot \nu^2)$. -/
noncomputable def quillenLogShift (torsion : ℝ) (l2Norm : ℝ) : ℝ :=
  Real.log (quillenNormSq torsion l2Norm)

/-- Definitional unfolding of `quillenLogShift`. -/
theorem quillenLogShift_def (torsion l2Norm : ℝ) :
    quillenLogShift torsion l2Norm = Real.log (quillenNormSq torsion l2Norm) := rfl

/-- Squaring `quillenNorm T ν` yields `quillenNormSq T ν`. -/
@[simp, grind =]
theorem quillenNorm_sq_eq_quillenNormSq (T ν : ℝ) :
    (quillenNorm T ν) ^ 2 = quillenNormSq T ν := by
  rw [quillenNorm_def, quillenNormSq_def, mul_pow, ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * (-T / 2) = -T := by
    push_cast
    ring
  rw [hexp]

/-- When the analytic torsion vanishes, `quillenNorm 0 ν` reduces to the harmonic $L^2$-norm `ν`. -/
@[simp, grind =]
theorem quillenNorm_zero (ν : ℝ) : quillenNorm 0 ν = ν := by simp [quillenNorm_def]

/-- When the analytic torsion vanishes, `quillenNormSq 0 ν` reduces to `ν ^ 2`. -/
@[simp, grind =] theorem quillenNormSq_zero (ν : ℝ) : quillenNormSq 0 ν = ν ^ 2 := by
  simp [quillenNormSq_def]

/-- At zero $L^2$-norm, `quillenNorm T 0 = 0`. -/
@[simp, grind =] theorem quillenNorm_zero_right (T : ℝ) : quillenNorm T 0 = 0 := by
  simp [quillenNorm_def]

/-- At zero $L^2$-norm, `quillenNormSq T 0 = 0`. -/
@[simp, grind =] theorem quillenNormSq_zero_right (T : ℝ) : quillenNormSq T 0 = 0 := by
  simp [quillenNormSq_def]

/-- At unit $L^2$-norm and zero torsion, `quillenLogShift 0 1 = 0`. -/
@[grind =] theorem quillenLogShift_zero_one : quillenLogShift 0 1 = 0 := by
  simp [quillenLogShift_def]

/-- At unit $L^2$-norm, `quillenLogShift T 1 = -T`. -/
@[simp] theorem quillenLogShift_one_right (T : ℝ) : quillenLogShift T 1 = -T := by
  simp [quillenLogShift_def, quillenNormSq_def]

/-- Positivity of `quillenNorm T ν` whenever `0 < ν`. -/
theorem quillenNorm_pos {T ν : ℝ} (hν : 0 < ν) : 0 < quillenNorm T ν := mul_pos (Real.exp_pos _) hν
/-- Nonnegativity of `quillenNorm T ν` whenever `0 ≤ ν`. -/
theorem quillenNorm_nonneg {T ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ quillenNorm T ν :=
  mul_nonneg (Real.exp_pos _).le hν
/-- Nonvanishing of `quillenNorm T ν` whenever `ν ≠ 0`. -/
theorem quillenNorm_ne_zero {T ν : ℝ} (hν : ν ≠ 0) : quillenNorm T ν ≠ 0 :=
  mul_ne_zero (Real.exp_ne_zero _) hν
/-- Positivity of `quillenNormSq T ν` whenever `ν ≠ 0`. -/
theorem quillenNormSq_pos {T ν : ℝ} (hν : ν ≠ 0) : 0 < quillenNormSq T ν :=
  mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hν)
/-- Unconditional nonnegativity of `quillenNormSq T ν`. -/
theorem quillenNormSq_nonneg (T ν : ℝ) : 0 ≤ quillenNormSq T ν :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg ν)

/-- Absolute value compatibility `|quillenNorm T ν| = quillenNorm T |ν|`. -/
theorem abs_quillenNorm (T ν : ℝ) : |quillenNorm T ν| = quillenNorm T |ν| := by
  rw [quillenNorm_def, quillenNorm_def, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- **Tensor-product multiplicativity of `quillenNorm`**: under graded tensor products, analytic
torsions add and $L^2$-norms multiply, so Quillen norms multiply. -/
theorem quillenNorm_add_mul (T₁ T₂ ν₁ ν₂ : ℝ) :
    quillenNorm (T₁ + T₂) (ν₁ * ν₂) = quillenNorm T₁ ν₁ * quillenNorm T₂ ν₂ := by
  rw [quillenNorm_def, quillenNorm_def, quillenNorm_def]
  have hexp : -(T₁ + T₂) / 2 = -T₁ / 2 + -T₂ / 2 := by ring
  rw [hexp, Real.exp_add]
  ring

/-- **Tensor-product multiplicativity of `quillenNormSq`**. -/
theorem quillenNormSq_add_mul (T₁ T₂ ν₁ ν₂ : ℝ) :
    quillenNormSq (T₁ + T₂) (ν₁ * ν₂) = quillenNormSq T₁ ν₁ * quillenNormSq T₂ ν₂ := by
  rw [← quillenNorm_sq_eq_quillenNormSq, ← quillenNorm_sq_eq_quillenNormSq,
    ← quillenNorm_sq_eq_quillenNormSq, quillenNorm_add_mul, mul_pow]

/-- **Dual-line inversion of `quillenNorm`**: dualizing negates analytic torsion and inverts the
$L^2$-norm, inverting the Quillen norm. -/
theorem quillenNorm_neg_inv (T ν : ℝ) : quillenNorm (-T) ν⁻¹ = (quillenNorm T ν)⁻¹ := by
  rw [quillenNorm_def, quillenNorm_def, neg_neg, mul_inv]
  have hexp : T / 2 = -(-T / 2) := by ring
  rw [hexp, Real.exp_neg]

/-- **Dual-line inversion of `quillenNormSq`**. -/
theorem quillenNormSq_neg_inv (T ν : ℝ) : quillenNormSq (-T) ν⁻¹ = (quillenNormSq T ν)⁻¹ := by
  rw [← quillenNorm_sq_eq_quillenNormSq, ← quillenNorm_sq_eq_quillenNormSq,
    quillenNorm_neg_inv, inv_pow]

/-- Quotient compatibility of `quillenNorm` under torsion subtraction and $L^2$-norm division. -/
theorem quillenNorm_sub_div (T₁ T₂ ν₁ ν₂ : ℝ) :
    quillenNorm (T₁ - T₂) (ν₁ / ν₂) = quillenNorm T₁ ν₁ / quillenNorm T₂ ν₂ := by
  rw [sub_eq_add_neg, div_eq_mul_inv, quillenNorm_add_mul, quillenNorm_neg_inv, ← div_eq_mul_inv]

/-- Quotient compatibility of `quillenNormSq` under torsion subtraction and $L^2$-norm division. -/
theorem quillenNormSq_sub_div (T₁ T₂ ν₁ ν₂ : ℝ) :
    quillenNormSq (T₁ - T₂) (ν₁ / ν₂) = quillenNormSq T₁ ν₁ / quillenNormSq T₂ ν₂ := by
  rw [sub_eq_add_neg, div_eq_mul_inv, quillenNormSq_add_mul, quillenNormSq_neg_inv,
    ← div_eq_mul_inv]

/-- Explicit decomposition `quillenLogShift T ν = -T + log (ν ^ 2)` when `ν ≠ 0`. -/
theorem quillenLogShift_eq_neg_add_log_sq {T ν : ℝ} (hν : ν ≠ 0) :
    quillenLogShift T ν = -T + Real.log (ν ^ 2) := by
  rw [quillenLogShift_def, quillenNormSq_def,
    Real.log_mul (Real.exp_ne_zero _) (pow_ne_zero 2 hν), Real.log_exp]

/-- Explicit decomposition `quillenLogShift T ν = -T + 2 * log ν` when `0 < ν`. -/
theorem quillenLogShift_of_pos {T ν : ℝ} (hν : 0 < ν) :
    quillenLogShift T ν = -T + 2 * Real.log ν := by
  rw [quillenLogShift_eq_neg_add_log_sq hν.ne', Real.log_pow, Nat.cast_ofNat]

/-- Exponentiating `quillenLogShift T ν` recovers `quillenNormSq T ν` when `ν ≠ 0`. -/
theorem exp_quillenLogShift {T ν : ℝ} (hν : ν ≠ 0) :
    Real.exp (quillenLogShift T ν) = quillenNormSq T ν :=
  Real.exp_log (quillenNormSq_pos hν)

/-- Additivity of `quillenLogShift` under tensor products when `ν₁ ≠ 0` and `ν₂ ≠ 0`. -/
theorem quillenLogShift_add_mul {T₁ T₂ ν₁ ν₂ : ℝ} (h₁ : ν₁ ≠ 0) (h₂ : ν₂ ≠ 0) :
    quillenLogShift (T₁ + T₂) (ν₁ * ν₂) = quillenLogShift T₁ ν₁ + quillenLogShift T₂ ν₂ := by
  rw [quillenLogShift_def, quillenNormSq_add_mul,
    Real.log_mul (quillenNormSq_pos h₁).ne' (quillenNormSq_pos h₂).ne',
    ← quillenLogShift_def, ← quillenLogShift_def]

/-- Unconditional negation of `quillenLogShift` under dualization `(T, ν) ↦ (-T, ν⁻¹)`. -/
theorem quillenLogShift_neg_inv (T ν : ℝ) : quillenLogShift (-T) ν⁻¹ = -quillenLogShift T ν := by
  rw [quillenLogShift_def, quillenNormSq_neg_inv, Real.log_inv, ← quillenLogShift_def]

/-- **Exact-sequence Bott–Chern Quillen metric defect**: for a short exact sequence
$0 \to E_1 \to E_2 \to E_3 \to 0$ with torsions $T_1, T, T_3$ and positive harmonic norms
$\nu_1, \nu_2, \nu_3 > 0$, the logarithmic squared-Quillen-norm ratio splits into
$(T_1 + T_3 - T) + 2 \log(\nu_2 / (\nu_1 \nu_3))$. -/
theorem log_quillenNormSq_div_exact {T₁ T T₃ ν₁ ν₂ ν₃ : ℝ}
    (h₁ : 0 < ν₁) (h₂ : 0 < ν₂) (h₃ : 0 < ν₃) :
    Real.log (quillenNormSq T ν₂ / quillenNormSq (T₁ + T₃) (ν₁ * ν₃)) =
      (T₁ + T₃ - T) + 2 * Real.log (ν₂ / (ν₁ * ν₃)) := by
  have h₁₃ : 0 < ν₁ * ν₃ := mul_pos h₁ h₃
  rw [Real.log_div (quillenNormSq_pos h₂.ne').ne' (quillenNormSq_pos h₁₃.ne').ne',
    ← quillenLogShift_def, ← quillenLogShift_def,
    quillenLogShift_of_pos h₂, quillenLogShift_of_pos h₁₃, Real.log_div h₂.ne' h₁₃.ne']
  ring

/-- Identification of the exact-sequence Bott–Chern metric defect with the alternating sum of
`quillenLogShift` terms when $\nu_1, \nu_2, \nu_3 > 0$. -/
theorem log_quillenNormSq_div_eq_quillenLogShift {T₁ T T₃ ν₁ ν₂ ν₃ : ℝ}
    (h₁ : 0 < ν₁) (h₂ : 0 < ν₂) (h₃ : 0 < ν₃) :
    Real.log (quillenNormSq T ν₂ / quillenNormSq (T₁ + T₃) (ν₁ * ν₃)) =
      quillenLogShift T ν₂ - (quillenLogShift T₁ ν₁ + quillenLogShift T₃ ν₃) := by
  have h₁₃ : ν₁ * ν₃ ≠ 0 := mul_ne_zero h₁.ne' h₃.ne'
  rw [Real.log_div (quillenNormSq_pos h₂.ne').ne' (quillenNormSq_pos h₁₃).ne',
    ← quillenLogShift_def, ← quillenLogShift_def, quillenLogShift_add_mul h₁.ne' h₃.ne']

/-- When $\nu_2 = \nu_1 \cdot \nu_3$ (isometric Knudsen–Mumford cohomology isomorphism), the
Bott–Chern Quillen metric defect equals purely the analytic torsion anomaly $T_1 + T_3 - T$. -/
theorem log_quillenNormSq_div_of_mul_eq {T₁ T T₃ ν₁ ν₃ : ℝ} (h₁ : 0 < ν₁) (h₃ : 0 < ν₃) :
    Real.log (quillenNormSq T (ν₁ * ν₃) / quillenNormSq (T₁ + T₃) (ν₁ * ν₃)) = T₁ + T₃ - T := by
  rw [log_quillenNormSq_div_exact h₁ (mul_pos h₁ h₃) h₃,
    div_self (mul_pos h₁ h₃).ne', Real.log_one, mul_zero, add_zero]

/-- A **graded Hermitian determinant norm** `(logScale, rankDeg)`, modeling a Hermitian metric
$\|\cdot\|^2 = \exp(-\text{logScale}) \|\cdot\|_0^2$ on a graded determinant line of Euler
characteristic parity `rankDeg : ℤ` (matching the sign convention of `constMetric`). -/
@[ext]
structure HermitianGradedNorm where
  /-- Logarithmic metric shift $\rho$ such that $\|\cdot\|^2 = e^{-\rho} \|\cdot\|_0^2$. -/
  logScale : ℝ
  /-- Graded Euler-characteristic rank parity in `ℤ`. -/
  rankDeg : ℤ

instance : One HermitianGradedNorm := ⟨⟨0, 0⟩⟩
instance : Mul HermitianGradedNorm :=
  ⟨fun a b ↦ ⟨a.logScale + b.logScale, a.rankDeg + b.rankDeg⟩⟩
instance : Inv HermitianGradedNorm := ⟨fun a ↦ ⟨-a.logScale, -a.rankDeg⟩⟩
instance : Div HermitianGradedNorm :=
  ⟨fun a b ↦ ⟨a.logScale - b.logScale, a.rankDeg - b.rankDeg⟩⟩

@[simp] theorem HermitianGradedNorm.one_logScale : (1 : HermitianGradedNorm).logScale = 0 := rfl
@[simp] theorem HermitianGradedNorm.one_rankDeg : (1 : HermitianGradedNorm).rankDeg = 0 := rfl
@[simp] theorem HermitianGradedNorm.mul_logScale (a b : HermitianGradedNorm) :
    (a * b).logScale = a.logScale + b.logScale := rfl
@[simp] theorem HermitianGradedNorm.mul_rankDeg (a b : HermitianGradedNorm) :
    (a * b).rankDeg = a.rankDeg + b.rankDeg := rfl
@[simp] theorem HermitianGradedNorm.inv_logScale (a : HermitianGradedNorm) :
    a⁻¹.logScale = -a.logScale := rfl
@[simp] theorem HermitianGradedNorm.inv_rankDeg (a : HermitianGradedNorm) :
    a⁻¹.rankDeg = -a.rankDeg := rfl

/-- `HermitianGradedNorm` forms a commutative group under graded tensor product and dualization. -/
instance : CommGroup HermitianGradedNorm where
  mul_assoc a b c := HermitianGradedNorm.ext (add_assoc _ _ _) (add_assoc _ _ _)
  one_mul a := HermitianGradedNorm.ext (zero_add _) (zero_add _)
  mul_one a := HermitianGradedNorm.ext (add_zero _) (add_zero _)
  inv_mul_cancel a := HermitianGradedNorm.ext (neg_add_cancel _) (neg_add_cancel _)
  div_eq_mul_inv a b := HermitianGradedNorm.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_comm a b := HermitianGradedNorm.ext (add_comm _ _) (add_comm _ _)

/-- Positive norm scaling factor $\exp(-\rho / 2)$ attached to `m : HermitianGradedNorm`. -/
noncomputable def HermitianGradedNorm.normFactor (m : HermitianGradedNorm) : ℝ :=
  Real.exp (-m.logScale / 2)

/-- Squared norm scaling factor $\exp(-\rho)$ attached to `m : HermitianGradedNorm`. -/
noncomputable def HermitianGradedNorm.normSqFactor (m : HermitianGradedNorm) : ℝ :=
  Real.exp (-m.logScale)

@[simp] theorem HermitianGradedNorm.normFactor_one : HermitianGradedNorm.normFactor 1 = 1 := by
  simp [HermitianGradedNorm.normFactor]

@[simp] theorem HermitianGradedNorm.normSqFactor_one : HermitianGradedNorm.normSqFactor 1 = 1 := by
  simp [HermitianGradedNorm.normSqFactor]

theorem HermitianGradedNorm.normFactor_pos (m : HermitianGradedNorm) : 0 < m.normFactor :=
  Real.exp_pos _

theorem HermitianGradedNorm.normFactor_sq (m : HermitianGradedNorm) :
    m.normFactor ^ 2 = m.normSqFactor := by
  rw [HermitianGradedNorm.normFactor, HermitianGradedNorm.normSqFactor, ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * (-m.logScale / 2) = -m.logScale := by
    push_cast
    ring
  rw [hexp]

theorem HermitianGradedNorm.normFactor_mul (a b : HermitianGradedNorm) :
    (a * b).normFactor = a.normFactor * b.normFactor := by
  rw [HermitianGradedNorm.normFactor, HermitianGradedNorm.normFactor,
    HermitianGradedNorm.normFactor, HermitianGradedNorm.mul_logScale]
  have hexp : -(a.logScale + b.logScale) / 2 = -a.logScale / 2 + -b.logScale / 2 := by ring
  rw [hexp, Real.exp_add]

theorem HermitianGradedNorm.normSqFactor_mul (a b : HermitianGradedNorm) :
    (a * b).normSqFactor = a.normSqFactor * b.normSqFactor := by
  rw [← normFactor_sq, ← normFactor_sq, ← normFactor_sq, normFactor_mul, mul_pow]

theorem HermitianGradedNorm.normFactor_inv (a : HermitianGradedNorm) :
    a⁻¹.normFactor = a.normFactor⁻¹ := by
  rw [HermitianGradedNorm.normFactor, HermitianGradedNorm.normFactor,
    HermitianGradedNorm.inv_logScale, neg_neg, ← Real.exp_neg]
  have hexp : a.logScale / 2 = -(-a.logScale / 2) := by ring
  rw [hexp]

/-- The **graded Quillen determinant metric** packaged in `HermitianGradedNorm` with logarithmic
scale `-quillenLogShift T ν` and Euler characteristic `χ : ℤ`. -/
noncomputable def quillenGradedNorm (torsion l2Norm : ℝ) (χ : ℤ) : HermitianGradedNorm :=
  ⟨-quillenLogShift torsion l2Norm, χ⟩

@[simp] theorem quillenGradedNorm_logScale (T ν : ℝ) (χ : ℤ) :
    (quillenGradedNorm T ν χ).logScale = -quillenLogShift T ν := rfl

@[simp] theorem quillenGradedNorm_rankDeg (T ν : ℝ) (χ : ℤ) :
    (quillenGradedNorm T ν χ).rankDeg = χ := rfl

@[simp] theorem quillenGradedNorm_zero_one_zero : quillenGradedNorm 0 1 0 = 1 :=
  HermitianGradedNorm.ext (by simp) rfl

theorem normSqFactor_quillenGradedNorm {T ν : ℝ} (hν : ν ≠ 0) (χ : ℤ) :
    (quillenGradedNorm T ν χ).normSqFactor = quillenNormSq T ν := by
  rw [HermitianGradedNorm.normSqFactor, quillenGradedNorm_logScale, neg_neg,
    exp_quillenLogShift hν]

theorem normFactor_quillenGradedNorm {T ν : ℝ} (hν : 0 < ν) (χ : ℤ) :
    (quillenGradedNorm T ν χ).normFactor = quillenNorm T ν := by
  have hsq : (quillenGradedNorm T ν χ).normFactor ^ 2 = (quillenNorm T ν) ^ 2 := by
    rw [HermitianGradedNorm.normFactor_sq, normSqFactor_quillenGradedNorm hν.ne',
      quillenNorm_sq_eq_quillenNormSq]
  exact (sq_eq_sq₀ (HermitianGradedNorm.normFactor_pos _).le (quillenNorm_pos hν).le).mp hsq

theorem quillenGradedNorm_add_mul {T₁ T₂ ν₁ ν₂ : ℝ} (h₁ : ν₁ ≠ 0) (h₂ : ν₂ ≠ 0) (χ₁ χ₂ : ℤ) :
    quillenGradedNorm (T₁ + T₂) (ν₁ * ν₂) (χ₁ + χ₂) =
      quillenGradedNorm T₁ ν₁ χ₁ * quillenGradedNorm T₂ ν₂ χ₂ := by
  ext
  · rw [HermitianGradedNorm.mul_logScale, quillenGradedNorm_logScale, quillenGradedNorm_logScale,
      quillenGradedNorm_logScale, quillenLogShift_add_mul h₁ h₂]
    ring
  · rfl

theorem quillenGradedNorm_neg_inv (T ν : ℝ) (χ : ℤ) :
    quillenGradedNorm (-T) ν⁻¹ (-χ) = (quillenGradedNorm T ν χ)⁻¹ :=
  HermitianGradedNorm.ext (by simp [quillenLogShift_neg_inv]) rfl

end QuillenNormCalculus

/-! ### Part 2: Smoothness Across Jumping Cohomology vs. Raw $L^2$ Discontinuity -/

section JumpingCohomologySmoothness

/-- Harmonic $L^2$-norm of the canonical nonvanishing determinant generator $s_0 = e_0 \otimes
e_1^*$ for the $1$-parameter model complex $E^\bullet(\alpha) : \mathbb{C} \xrightarrow{\cdot
\alpha} \mathbb{C}$ ($\alpha \in \mathbb{C}$) of Bismut–Gillet–Soulé (Part I, §1e): at
$\alpha = 0$, $H^0 = \mathbb{C} e_0$ and $H^1 = \mathbb{C} e_1$ have unit norm $1$, whereas for
$\alpha \neq 0$, $H^0 = H^1 = 0$ and the Knudsen–Mumford isomorphism maps $s_0 \mapsto \alpha$ of
norm $\|\alpha\|$. -/
noncomputable def jumpingHarmonicL2Norm (α : ℂ) : ℝ :=
  if α = 0 then 1 else ‖α‖

/-- Definitional unfolding of `jumpingHarmonicL2Norm`. -/
theorem jumpingHarmonicL2Norm_def (α : ℂ) :
    jumpingHarmonicL2Norm α = if α = 0 then 1 else ‖α‖ := rfl

/-- Model Ray–Singer holomorphic analytic torsion $T(\alpha)$ of the $1$-parameter complex
$\mathbb{C} \xrightarrow{\cdot \alpha} \mathbb{C}$: for $\alpha = 0$, $\Box_{0,1}(0) = 0$ has no
positive spectrum so $T(0) = 0$, whereas for $\alpha \neq 0$, $\Box_{0,1}(\alpha) = \|\alpha\|^2$
has $\zeta'(0) = -\log(\|\alpha\|^2)$ and $T(\alpha) = -\zeta'_1(0) = \log(\|\alpha\|^2)$. -/
noncomputable def jumpingAnalyticTorsion (α : ℂ) : ℝ :=
  if α = 0 then 0 else Real.log (‖α‖ ^ 2)

/-- Definitional unfolding of `jumpingAnalyticTorsion`. -/
theorem jumpingAnalyticTorsion_def (α : ℂ) :
    jumpingAnalyticTorsion α = if α = 0 then 0 else Real.log (‖α‖ ^ 2) := rfl

@[simp, grind =] theorem jumpingHarmonicL2Norm_zero : jumpingHarmonicL2Norm 0 = 1 := by
  simp [jumpingHarmonicL2Norm_def]

theorem jumpingHarmonicL2Norm_of_ne_zero {α : ℂ} (hα : α ≠ 0) : jumpingHarmonicL2Norm α = ‖α‖ := by
  simp [jumpingHarmonicL2Norm_def, hα]

@[simp] theorem jumpingHarmonicL2Norm_one : jumpingHarmonicL2Norm 1 = 1 := by
  simp [jumpingHarmonicL2Norm_def]

/-- Positivity of `jumpingHarmonicL2Norm α` for every `α : ℂ`. -/
theorem jumpingHarmonicL2Norm_pos (α : ℂ) : 0 < jumpingHarmonicL2Norm α := by
  rw [jumpingHarmonicL2Norm_def]
  split_ifs with hα
  · exact zero_lt_one
  · exact norm_pos_iff.mpr hα

@[simp, grind =] theorem jumpingAnalyticTorsion_zero : jumpingAnalyticTorsion 0 = 0 := by
  simp [jumpingAnalyticTorsion_def]

theorem jumpingAnalyticTorsion_of_ne_zero {α : ℂ} (hα : α ≠ 0) :
    jumpingAnalyticTorsion α = Real.log (‖α‖ ^ 2) := by simp [jumpingAnalyticTorsion_def, hα]

@[simp] theorem jumpingAnalyticTorsion_one : jumpingAnalyticTorsion 1 = 0 := by
  simp [jumpingAnalyticTorsion_def]

/-- **Sharpness Counterexample (Raw $L^2$ Metric Discontinuity)**: the naive harmonic $L^2$-norm
`jumpingHarmonicL2Norm` is **not continuous** at $\alpha = 0$, because $\|\alpha\| \to 0 \neq 1$ as
$\alpha \to 0$ along $\mathbb{C} \setminus \{0\}$ where $h^0$ and $h^1$ jump from $0$ to $1$. -/
theorem not_continuousAt_jumpingHarmonicL2Norm_zero : ¬ ContinuousAt jumpingHarmonicL2Norm 0 := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  set r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_le_half : r ≤ 1 / 2 := min_le_right _ _
  have hc_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hnorm : ‖((r : ℝ) : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hval := hδ (by rwa [dist_zero_right, hnorm] : dist ((r : ℝ) : ℂ) 0 < δ)
  rw [jumpingHarmonicL2Norm_of_ne_zero hc_ne, jumpingHarmonicL2Norm_zero, hnorm,
    Real.dist_eq, abs_of_neg (by linarith)] at hval
  linarith

/-- Consequently, `jumpingHarmonicL2Norm` is not globally continuous on `ℂ`. -/
theorem not_continuous_jumpingHarmonicL2Norm : ¬ Continuous jumpingHarmonicL2Norm := fun h ↦
  not_continuousAt_jumpingHarmonicL2Norm_zero h.continuousAt

/-- The Ray–Singer analytic torsion `jumpingAnalyticTorsion` is also **not continuous** at
$\alpha = 0$ on its own, diverging logarithmically as $\alpha \to 0$ along
$\mathbb{C} \setminus \{0\}$. -/
theorem not_continuousAt_jumpingAnalyticTorsion_zero :
    ¬ ContinuousAt jumpingAnalyticTorsion 0 := by
  intro hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set r : ℝ := min (δ / 2) (Real.exp (-1))
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (Real.exp_pos _)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hr_le_exp : r ≤ Real.exp (-1) := min_le_right _ _
  have hc_ne : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hnorm : ‖((r : ℝ) : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hlog_le : Real.log r ≤ -1 := by
    have hmono := Real.log_le_log hr_pos hr_le_exp
    rwa [Real.log_exp] at hmono
  have hlog_sq : Real.log (r ^ 2) ≤ -2 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  have hval := hδ (by rwa [dist_zero_right, hnorm] : dist ((r : ℝ) : ℂ) 0 < δ)
  rw [jumpingAnalyticTorsion_of_ne_zero hc_ne, jumpingAnalyticTorsion_zero, hnorm,
    Real.dist_eq, sub_zero, abs_of_neg (by linarith)] at hval
  linarith

/-- Positive real cancellation identity $\exp(-\log(\nu^2) / 2) \cdot \nu = 1$ for any `0 < ν`. -/
theorem exp_neg_log_sq_div_two_mul {ν : ℝ} (hν : 0 < ν) :
    Real.exp (-Real.log (ν ^ 2) / 2) * ν = 1 := by
  rw [Real.log_pow, Nat.cast_ofNat]
  have hhalf : -(2 * Real.log ν) / 2 = -Real.log ν := by ring
  rw [hhalf, Real.exp_neg, Real.exp_log hν, inv_mul_cancel₀ hν.ne']

/-- **Quillen Metric Jump-Cancellation Identity**: for **every** $\alpha \in \mathbb{C}$ (including
the cohomology-jump point $\alpha = 0$), the Quillen norm of $s_0$ equals $1$ identically. -/
@[simp, grind =]
theorem quillenNorm_jumpingComplex_eq_one (α : ℂ) :
    quillenNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) = 1 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [jumpingAnalyticTorsion_of_ne_zero hα, jumpingHarmonicL2Norm_of_ne_zero hα, quillenNorm_def]
    exact exp_neg_log_sq_div_two_mul (norm_pos_iff.mpr hα)

/-- Squared Quillen norm across the cohomology-jumping family equals `1` for every `α : ℂ`. -/
@[simp, grind =]
theorem quillenNormSq_jumpingComplex_eq_one (α : ℂ) :
    quillenNormSq (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) = 1 := by
  rw [← quillenNorm_sq_eq_quillenNormSq, quillenNorm_jumpingComplex_eq_one, one_pow]

/-- Logarithmic Quillen shift across the cohomology-jumping family vanishes for every `α : ℂ`. -/
@[simp, grind =]
theorem quillenLogShift_jumpingComplex_eq_zero (α : ℂ) :
    quillenLogShift (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) = 0 := by
  rw [quillenLogShift_def, quillenNormSq_jumpingComplex_eq_one, Real.log_one]

/-- Packaged `quillenGradedNorm` across the jumping family equals the identity `1` everywhere. -/
@[simp]
theorem quillenGradedNorm_jumpingComplex (α : ℂ) :
    quillenGradedNorm (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) 0 = 1 :=
  HermitianGradedNorm.ext (by simp) rfl

/-- **Bismut–Gillet–Soulé Cohomology-Jump Smoothness Theorem**: although neither
`jumpingHarmonicL2Norm` nor `jumpingAnalyticTorsion` is continuous at $0$, their Quillen
combination $z \mapsto \mathrm{quillenNorm}(T(z), \|s_0\|_{L^2(z)})$ is `ContDiff ℝ ⊤` ($C^\infty$
smooth) across the entire complex plane $\mathbb{C}$. -/
theorem contDiff_quillenNorm_jumpingComplex :
    ContDiff ℝ ⊤ (fun z : ℂ ↦
      quillenNorm (jumpingAnalyticTorsion z) (jumpingHarmonicL2Norm z)) := by
  have heq : (fun z : ℂ ↦ quillenNorm (jumpingAnalyticTorsion z) (jumpingHarmonicL2Norm z)) =
      fun _ : ℂ ↦ (1 : ℝ) := funext quillenNorm_jumpingComplex_eq_one
  rw [heq]
  exact contDiff_const

/-- Continuity of the Quillen norm across the cohomology jump at `0`. -/
theorem continuous_quillenNorm_jumpingComplex :
    Continuous (fun z : ℂ ↦ quillenNorm (jumpingAnalyticTorsion z) (jumpingHarmonicL2Norm z)) :=
  contDiff_quillenNorm_jumpingComplex.continuous

/-- Hermitian Gram determinant identity $\det(A^{\mathrm{H}} A) = \|\det A\|^2$ in $\mathbb{C}$ for
any $n \times n$ complex matrix $A$, linking $\Box_{0,1} = A^* A$ to $\|\det A\|$. -/
theorem det_conjTranspose_mul_self_eq_norm_det_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.det (Aᴴ * A) = ((‖Matrix.det A‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
    Complex.ofReal_pow]

/-- **Nonsingular $n \times n$ Matrix Quillen Cancellation**: for any $A \in M_n(\mathbb{C})$ with
`IsUnit A.det`, $\exp(-\log(\|\det A\|^2) / 2) \cdot \|\det A\| = 1$. -/
theorem exp_neg_log_norm_det_sq_mul_norm_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    Real.exp (-Real.log (‖Matrix.det A‖ ^ 2) / 2) * ‖Matrix.det A‖ = 1 :=
  exp_neg_log_sq_div_two_mul (norm_pos_iff.mpr hA.ne_zero)

/-- `quillenNorm` formulation of nonsingular $n \times n$ matrix Quillen cancellation. -/
theorem quillenNorm_matrix_det_eq_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) :
    quillenNorm (Real.log (‖Matrix.det A‖ ^ 2)) ‖Matrix.det A‖ = 1 :=
  exp_neg_log_norm_det_sq_mul_norm_det A hA

/-- Unconditional identity-matrix witness for $n \times n$ matrix Quillen cancellation. -/
theorem quillenNorm_matrix_one_det (n : ℕ) :
    quillenNorm (Real.log (‖Matrix.det (1 : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2))
      ‖Matrix.det (1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1 :=
  quillenNorm_matrix_det_eq_one 1 (by simp)

end JumpingCohomologySmoothness

/-! ### Part 3: Fiberwise & Kähler Metric Rescaling Anomalies and Exact Betti Cancellation -/

section MetricRescalingAnomalies

/-- Alternating Euler characteristic $\chi = \sum_{q=0}^d (-1)^q h^q \in \mathbb{Z}$ of a graded
Betti profile `h : Fin (d + 1) → ℕ`. -/
def bettiEulerChar (d : ℕ) (h : Fin (d + 1) → ℕ) : ℤ :=
  ∑ q : Fin (d + 1), (-1 : ℤ) ^ (q : ℕ) * (h q : ℤ)

/-- Definitional unfolding of `bettiEulerChar`. -/
theorem bettiEulerChar_def (d : ℕ) (h : Fin (d + 1) → ℕ) :
    bettiEulerChar d h = ∑ q : Fin (d + 1), (-1 : ℤ) ^ (q : ℕ) * (h q : ℤ) := rfl

@[simp] theorem bettiEulerChar_zero_dim (h : Fin 1 → ℕ) : bettiEulerChar 0 h = (h 0 : ℤ) := by
  simp [bettiEulerChar_def]

@[simp] theorem bettiEulerChar_curve (h : Fin 2 → ℕ) :
    bettiEulerChar 1 h = (h 0 : ℤ) - (h 1 : ℤ) := by
  rw [bettiEulerChar_def, Fin.sum_univ_two]
  simp
  ring

@[simp] theorem bettiEulerChar_const_zero (d : ℕ) : bettiEulerChar d (fun _ ↦ 0) = 0 := by
  simp [bettiEulerChar_def]

/-- Real cast of `bettiEulerChar d h` as an alternating `ℝ`-valued sum. -/
theorem cast_bettiEulerChar_real (d : ℕ) (h : Fin (d + 1) → ℕ) :
    ((bettiEulerChar d h : ℤ) : ℝ) = ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (h q : ℝ) := by
  rw [bettiEulerChar_def]
  push_cast
  rfl

/-- **Fiberwise Hermitian Metric Scaling of Harmonic Determinant Norms**: when $h^E \mapsto c h^E$
($0 < c$) scales the harmonic norm in each degree $q$ by $c^{h^q / 2}$, the alternating graded
product squared equals $c^{\chi(X, E)}$. -/
theorem prod_harmonic_norm_scale_sq {c : ℝ} (hc : 0 < c) (d : ℕ) (h : Fin (d + 1) → ℕ) :
    (∏ q : Fin (d + 1), (c ^ ((h q : ℝ) / 2)) ^ ((-1 : ℤ) ^ (q : ℕ))) ^ 2 =
      c ^ ((bettiEulerChar d h : ℤ) : ℝ) := by
  have hterm : ∀ q : Fin (d + 1),
      ((c ^ ((h q : ℝ) / 2)) ^ ((-1 : ℤ) ^ (q : ℕ))) ^ 2 =
        c ^ ((-1 : ℝ) ^ (q : ℕ) * (h q : ℝ)) := by
    intro q
    rw [← Real.rpow_intCast (c ^ ((h q : ℝ) / 2)), ← Real.rpow_mul hc.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le]
    congr 1
    push_cast
    ring
  rw [← Finset.prod_pow, Finset.prod_congr rfl (fun q _ ↦ hterm q),
    ← Real.rpow_sum_of_pos hc, cast_bettiEulerChar_real]

/-- **Fiberwise Bundle Metric Scaling of `quillenNorm`**: scaling the $L^2$-norm by $c^{\chi / 2}$
($0 < c$) while $T$ is unchanged scales `quillenNorm` by $c^{\chi / 2}$. -/
theorem quillenNorm_bundle_scale {c : ℝ} (_hc : 0 < c) (χ : ℤ) (T ν : ℝ) :
    quillenNorm T (c ^ ((χ : ℝ) / 2) * ν) = c ^ ((χ : ℝ) / 2) * quillenNorm T ν := by
  rw [quillenNorm_def, quillenNorm_def]
  ring

/-- **Fiberwise Bundle Metric Scaling of `quillenNormSq`**: under $h^E \mapsto c h^E$ ($0 < c$),
`quillenNormSq` scales by $c^{\chi}$. -/
theorem quillenNormSq_bundle_scale {c : ℝ} (hc : 0 < c) (χ : ℤ) (T ν : ℝ) :
    quillenNormSq T (c ^ ((χ : ℝ) / 2) * ν) = c ^ (χ : ℝ) * quillenNormSq T ν := by
  rw [← quillenNorm_sq_eq_quillenNormSq, ← quillenNorm_sq_eq_quillenNormSq,
    quillenNorm_bundle_scale hc, mul_pow, ← Real.rpow_natCast (c ^ ((χ : ℝ) / 2)) 2,
    ← Real.rpow_mul hc.le]
  congr 2
  push_cast
  ring

/-- Integer-power (`zpow`) form of `quillenNormSq_bundle_scale`. -/
theorem quillenNormSq_bundle_scale_zpow {c : ℝ} (hc : 0 < c) (χ : ℤ) (T ν : ℝ) :
    quillenNormSq T (c ^ ((χ : ℝ) / 2) * ν) = c ^ χ * quillenNormSq T ν := by
  rw [quillenNormSq_bundle_scale hc, Real.rpow_intCast]

/-- Under $h^E \mapsto c h^E$ ($0 < c$, $\nu \neq 0$), `quillenLogShift` shifts additively by
$\chi \log c$. -/
theorem quillenLogShift_bundle_scale {c : ℝ} (hc : 0 < c) (χ : ℤ) {T ν : ℝ} (hν : ν ≠ 0) :
    quillenLogShift T (c ^ ((χ : ℝ) / 2) * ν) = quillenLogShift T ν + (χ : ℝ) * Real.log c := by
  rw [quillenLogShift_def, quillenNormSq_bundle_scale hc,
    Real.log_mul (Real.rpow_pos_of_pos hc _).ne' (quillenNormSq_pos hν).ne',
    Real.log_rpow hc, ← quillenLogShift_def, add_comm]

/-- Arakelov arithmetic divisor class obtained after rescaling a bundle's fiberwise Hermitian metric
by `c > 0`: an arithmetic class `x` shifts by `constMetric pureArchClosed (-(χ : ℝ) * Real.log c)`.
-/
noncomputable def quillenBundleScaleClass
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (χ : ℤ) (c : ℝ) (x : R) : R :=
  x + constMetric pureArchClosed (-(χ : ℝ) * Real.log c)

/-- Definitional unfolding of `quillenBundleScaleClass`. -/
theorem quillenBundleScaleClass_def
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (χ : ℤ) (c : ℝ) (x : R) :
    quillenBundleScaleClass pureArchClosed χ c x =
      x + constMetric pureArchClosed (-(χ : ℝ) * Real.log c) := rfl

@[simp] theorem quillenBundleScaleClass_one
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (χ : ℤ) (x : R) :
    quillenBundleScaleClass pureArchClosed χ 1 x = x := by simp [quillenBundleScaleClass_def]

@[simp] theorem quillenBundleScaleClass_zero_euler
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (c : ℝ) (x : R) :
    quillenBundleScaleClass pureArchClosed 0 c x = x := by simp [quillenBundleScaleClass_def]

/-- Multiplicative functoriality of `quillenBundleScaleClass` for `0 < c₁` and `0 < c₂`. -/
theorem quillenBundleScaleClass_mul
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    (pureArchClosed : Ω →ₗ[ℝ] R) (χ : ℤ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (x : R) :
    quillenBundleScaleClass pureArchClosed χ (c₁ * c₂) x =
      quillenBundleScaleClass pureArchClosed χ c₂
        (quillenBundleScaleClass pureArchClosed χ c₁ x) := by
  rw [quillenBundleScaleClass_def, quillenBundleScaleClass_def, quillenBundleScaleClass_def,
    add_assoc, ← constMetric_add, Real.log_mul hc₁.ne' hc₂.ne']
  congr 2
  ring

/-- Rescaling the fiberwise Hermitian metric preserves the first Chern form in any
`IsArithmeticChowRing`. -/
@[scoped simp] theorem chern_quillenBundleScaleClass
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed] (χ : ℤ) (c : ℝ) (x : R) :
    chern (quillenBundleScaleClass pureArchClosed χ c x) = chern x :=
  chern_add_constMetric (dim := dim) (arithDeg := arithDeg) (complexInt := complexInt) x _

/-- **Arithmetic Volume Shift under Fiberwise Quillen Metric Scaling**: in any
`IsArithmeticChowRing`, rescaling $h^E \mapsto c h^E$ shifts `arithVol arithDeg n x` (`1 ≤ n`) by
`-(n : ℝ) * (χ : ℝ) * Real.log c * complexVol chern complexInt n x`. -/
theorem arithVol_quillenBundleScaleClass
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]
    {n : ℕ} (hn : 1 ≤ n) (χ : ℤ) (c : ℝ) (x : R) :
    arithVol arithDeg n (quillenBundleScaleClass pureArchClosed χ c x) =
      arithVol arithDeg n x -
        (n : ℝ) * (χ : ℝ) * Real.log c * complexVol chern complexInt n x := by
  rw [quillenBundleScaleClass_def,
    arithVol_add_constMetric (dim := dim) (chern := chern) (complexInt := complexInt) hn]
  ring

/-- Shift of `-T` under Kähler metric rescaling $g^{TX} \mapsto c^{-1} g^{TX}$ ($\Box_{0,q} \mapsto
c \Box_{0,q}$), in terms of local heat coefficients `a` and Betti numbers `h`. -/
noncomputable def kahlerTorsionNegShift
    (d : ℕ) (a : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) (c : ℝ) : ℝ :=
  Real.log c * ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (a q - (h q : ℝ))

/-- Definitional unfolding of `kahlerTorsionNegShift`. -/
theorem kahlerTorsionNegShift_def
    (d : ℕ) (a : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) (c : ℝ) :
    kahlerTorsionNegShift d a h c =
      Real.log c * ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (a q - (h q : ℝ)) := rfl

/-- Shift of $\log \|\cdot\|_{L^2, \det H^\bullet}^2$ under Kähler metric rescaling
$g^{TX} \mapsto c^{-1} g^{TX}$ in complex dimension `d`. -/
noncomputable def kahlerHarmonicL2LogShift (d : ℕ) (h : Fin (d + 1) → ℕ) (c : ℝ) : ℝ :=
  Real.log c * ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * ((q : ℝ) - (d : ℝ)) * (h q : ℝ)

/-- Definitional unfolding of `kahlerHarmonicL2LogShift`. -/
theorem kahlerHarmonicL2LogShift_def (d : ℕ) (h : Fin (d + 1) → ℕ) (c : ℝ) :
    kahlerHarmonicL2LogShift d h c =
      Real.log c * ∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * ((q : ℝ) - (d : ℝ)) * (h q : ℝ) := rfl

@[simp] theorem kahlerTorsionNegShift_one (d : ℕ) (a : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) :
    kahlerTorsionNegShift d a h 1 = 0 := by simp [kahlerTorsionNegShift_def]

@[simp] theorem kahlerHarmonicL2LogShift_one (d : ℕ) (h : Fin (d + 1) → ℕ) :
    kahlerHarmonicL2LogShift d h 1 = 0 := by simp [kahlerHarmonicL2LogShift_def]

/-- Curve specialization (`d = 1`) of `kahlerTorsionNegShift`. -/
theorem kahlerTorsionNegShift_curve (a : Fin 2 → ℝ) (h : Fin 2 → ℕ) (c : ℝ) :
    kahlerTorsionNegShift 1 a h c = -Real.log c * (a 1 - (h 1 : ℝ)) := by
  rw [kahlerTorsionNegShift_def, Fin.sum_univ_two]
  simp
  ring

/-- Curve specialization (`d = 1`) of `kahlerHarmonicL2LogShift`: depends only on `-h 0`. -/
theorem kahlerHarmonicL2LogShift_curve (h : Fin 2 → ℕ) (c : ℝ) :
    kahlerHarmonicL2LogShift 1 h c = -Real.log c * (h 0 : ℝ) := by
  rw [kahlerHarmonicL2LogShift_def, Fin.sum_univ_two]
  simp

/-- **Exact Betti-Number Cancellation Theorem under Kähler Metric Rescaling**: all individual
degree-weighted Betti terms `(-1)^q * q * h q` cancel identically between `-T` and `log ‖·‖_{L²}²`,
leaving only the local heat-kernel term minus `d * χ(X, E)`. -/
theorem kahlerRescaling_betti_cancellation
    (d : ℕ) (a : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) (c : ℝ) :
    kahlerTorsionNegShift d a h c + kahlerHarmonicL2LogShift d h c =
      Real.log c * ((∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * a q) -
        (d : ℝ) * (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (h q : ℝ))) := by
  rw [kahlerTorsionNegShift_def, kahlerHarmonicL2LogShift_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Unfolded sum form of **Exact Betti Cancellation** in terms of `bettiEulerChar d h`. -/
theorem kahlerRescaling_betti_cancellation_euler
    (d : ℕ) (a : Fin (d + 1) → ℝ) (h : Fin (d + 1) → ℕ) (c : ℝ) :
    Real.log c * (∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * (a q - (h q : ℝ))) +
        Real.log c * (∑ q : Fin (d + 1),
          (-1 : ℝ) ^ (q : ℕ) * ((q : ℝ) - (d : ℝ)) * (h q : ℝ)) =
      Real.log c * ((∑ q : Fin (d + 1), (-1 : ℝ) ^ (q : ℕ) * (q : ℝ) * a q) -
        (d : ℝ) * (bettiEulerChar d h : ℝ)) := by
  rw [← kahlerTorsionNegShift_def, ← kahlerHarmonicL2LogShift_def,
    kahlerRescaling_betti_cancellation, cast_bettiEulerChar_real]

/-- **Cohomology-Jump Invariance of Kähler Rescaling**: if two Betti profiles `h₁, h₂` share the
same Euler characteristic `bettiEulerChar d h₁ = bettiEulerChar d h₂`, their combined Quillen
Kähler-rescaling shift is identical even when individual Betti numbers jump. -/
theorem kahlerRescaling_jump_invariance
    (d : ℕ) (a : Fin (d + 1) → ℝ) {h₁ h₂ : Fin (d + 1) → ℕ}
    (hχ : bettiEulerChar d h₁ = bettiEulerChar d h₂) (c : ℝ) :
    kahlerTorsionNegShift d a h₁ c + kahlerHarmonicL2LogShift d h₁ c =
      kahlerTorsionNegShift d a h₂ c + kahlerHarmonicL2LogShift d h₂ c := by
  rw [kahlerRescaling_betti_cancellation, kahlerRescaling_betti_cancellation,
    ← cast_bettiEulerChar_real, ← cast_bettiEulerChar_real, hχ]

/-- **Sharpness Witness for Betti Cancellation**: on a curve (`d = 1`) at $c = e$, the Betti
profiles `![0, 0]` and `![1, 1]` have equal Euler characteristic $\chi = 0$, yet their individual
harmonic $L^2$ shifts differ (`0 ≠ -1`) while their combined Quillen shifts agree (`-a 1`). -/
theorem kahlerHarmonicL2LogShift_jump_sharpness (a : Fin 2 → ℝ) :
    bettiEulerChar 1 ![0, 0] = bettiEulerChar 1 ![1, 1] ∧
      kahlerHarmonicL2LogShift 1 ![0, 0] (Real.exp 1) ≠
        kahlerHarmonicL2LogShift 1 ![1, 1] (Real.exp 1) ∧
      kahlerTorsionNegShift 1 a ![0, 0] (Real.exp 1) +
          kahlerHarmonicL2LogShift 1 ![0, 0] (Real.exp 1) =
        kahlerTorsionNegShift 1 a ![1, 1] (Real.exp 1) +
          kahlerHarmonicL2LogShift 1 ![1, 1] (Real.exp 1) := by
  have hχ : bettiEulerChar 1 ![0, 0] = bettiEulerChar 1 ![1, 1] := by simp
  refine ⟨hχ, ?_, kahlerRescaling_jump_invariance 1 a hχ (Real.exp 1)⟩
  rw [kahlerHarmonicL2LogShift_curve, kahlerHarmonicL2LogShift_curve, Real.log_exp]
  norm_num

end MetricRescalingAnomalies

/-! ### Part 4: Bismut–Gillet–Soulé Curvature Power Series & Mumford's $13\lambda_1$ Calculus -/

section CurvaturePowerSeries

/-- The **twisted curve Riemann–Roch–Quillen characteristic power series**
$\mathcal{Q}_n(X) := \mathrm{Td}(X) \cdot \exp(-n X) \in \mathbb{Q}[\![X]\!]$, representing
$\mathrm{Td}(T_{X/S})\,\mathrm{ch}(\omega_{X/S}^{\otimes n})$ where $c_1(\omega_{X/S}) = -X$. -/
noncomputable def quillenCurveCharacteristicSeries (n : ℤ) : ℚ⟦X⟧ :=
  bernoulli'PowerSeries ℚ * PowerSeries.rescale (-n : ℚ) (PowerSeries.exp ℚ)

/-- Definitional unfolding of `quillenCurveCharacteristicSeries`. -/
theorem quillenCurveCharacteristicSeries_def (n : ℤ) :
    quillenCurveCharacteristicSeries n =
      bernoulli'PowerSeries ℚ * PowerSeries.rescale (-n : ℚ) (PowerSeries.exp ℚ) := rfl

/-- **Mumford's pluricanonical determinant exponent** $6 n^2 - 6 n + 1 \in \mathbb{Z}$, governing
$\det R\pi_*(\omega_{X/S}^{\otimes n}) \simeq \lambda_1^{\otimes (6n^2 - 6n + 1)}$ on
$\mathcal{M}_g$. -/
def mumfordExponent (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

/-- Definitional unfolding of `mumfordExponent`. -/
theorem mumfordExponent_def (n : ℤ) : mumfordExponent n = 6 * n ^ 2 - 6 * n + 1 := rfl

/-- At `n = 0` ($\mathcal{O}_X$), `quillenCurveCharacteristicSeries 0` reduces to the Todd series
`bernoulli'PowerSeries ℚ`. -/
@[simp] theorem quillenCurveCharacteristicSeries_zero :
    quillenCurveCharacteristicSeries 0 = bernoulli'PowerSeries ℚ := by
  rw [quillenCurveCharacteristicSeries_def, Int.cast_zero, neg_zero, PowerSeries.rescale_zero,
    RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Multiplying `quillenCurveCharacteristicSeries n` by `PowerSeries.invTodd ℚ` cancels the Todd
factor and recovers $\exp(-n X)$. -/
theorem invTodd_mul_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.invTodd ℚ * quillenCurveCharacteristicSeries n =
      PowerSeries.rescale (-n : ℚ) (PowerSeries.exp ℚ) := by
  rw [quillenCurveCharacteristicSeries_def, ← mul_assoc, PowerSeries.invTodd_mul_todd, one_mul]

/-- Adjacent-twist difference identity $\mathcal{Q}_n(X) - \mathcal{Q}_{n+1}(X) = X \cdot e^{-n X}$.
-/
theorem quillenCurveCharacteristicSeries_sub_succ (n : ℤ) :
    quillenCurveCharacteristicSeries n - quillenCurveCharacteristicSeries (n + 1) =
      PowerSeries.X * PowerSeries.rescale (-n : ℚ) (PowerSeries.exp ℚ) := by
  have hcast : (-(n + 1 : ℤ) : ℚ) = (-n : ℚ) + (-1 : ℚ) := by
    push_cast
    ring
  rw [quillenCurveCharacteristicSeries_def, quillenCurveCharacteristicSeries_def, hcast,
    ← PowerSeries.exp_mul_exp_eq_exp_add]
  linear_combination PowerSeries.rescale (-n : ℚ) (PowerSeries.exp ℚ) *
    TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ

/-- **Serre Duality Power-Series Identity**: $\mathcal{Q}_{1 - n}(X) = \mathcal{Q}_n(-X)$ in
$\mathbb{Q}[\![X]\!]$, reflecting $R\pi_*(\omega_{X/S}^{\otimes (1-n)}) \simeq
(R\pi_*(\omega_{X/S}^{\otimes n}))^\vee[-1]$ on relative curves. -/
theorem quillenCurveCharacteristicSeries_one_sub (n : ℤ) :
    quillenCurveCharacteristicSeries (1 - n) =
      PowerSeries.rescale (-1 : ℚ) (quillenCurveCharacteristicSeries n) := by
  have hTd1 : bernoulli'PowerSeries ℚ * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (-1 : ℚ) (bernoulli'PowerSeries ℚ) := by
    have hpos := TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ
    have hneg := congrArg (PowerSeries.rescale (-1 : ℚ)) hpos
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_rescale, mul_neg_one, neg_neg,
      PowerSeries.rescale_one, RingHom.id_apply, PowerSeries.rescale_neg_one_X] at hneg
    have hunit := PowerSeries.rescale_exp_mul_rescale_neg_exp (1 : ℚ)
    rw [PowerSeries.rescale_one, RingHom.id_apply] at hunit
    refine PowerSeries.mul_X_cancel ?_
    linear_combination bernoulli'PowerSeries ℚ *
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * hneg +
      bernoulli'PowerSeries ℚ * PowerSeries.rescale (-1 : ℚ) (bernoulli'PowerSeries ℚ) * hunit +
      PowerSeries.rescale (-1 : ℚ) (bernoulli'PowerSeries ℚ) * hpos
  have hcast : (-(1 - n : ℤ) : ℚ) = (-1 : ℚ) + (n : ℚ) := by
    push_cast
    ring
  have hnn : (-n : ℚ) * (-1 : ℚ) = (n : ℚ) := by ring
  rw [quillenCurveCharacteristicSeries_def, quillenCurveCharacteristicSeries_def, map_mul,
    PowerSeries.rescale_rescale, hcast, ← PowerSeries.exp_mul_exp_eq_exp_add, ← mul_assoc,
    hTd1, hnn]

/-- **Degree-`0` evaluation**: $[X^0]\bigl(\mathrm{Td}(X) e^{-nX}\bigr) = 1$. -/
@[simp, grind =]
theorem coeff_zero_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.coeff 0 (quillenCurveCharacteristicSeries n) = 1 := by
  rw [quillenCurveCharacteristicSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    TauCeti.constantCoeff_bernoulli'PowerSeries, PowerSeries.constantCoeff_rescale,
    PowerSeries.constantCoeff_exp, mul_one]

/-- Constant coefficient of `quillenCurveCharacteristicSeries n` equals `1`. -/
@[simp] theorem constantCoeff_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.constantCoeff (quillenCurveCharacteristicSeries n) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_quillenCurveCharacteristicSeries]

/-- **Degree-`1` evaluation (Riemann–Roch curve slope)**:
$[X^1]\bigl(\mathrm{Td}(X) e^{-nX}\bigr) = (1 - 2n) / 2$. -/
@[simp, grind =]
theorem coeff_one_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.coeff 1 (quillenCurveCharacteristicSeries n) = (1 - 2 * (n : ℚ)) / 2 := by
  rw [quillenCurveCharacteristicSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_bernoulli'PowerSeries, TauCeti.coeff_one_bernoulli'PowerSeries,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial]
  ring

/-- **Degree-`2` evaluation (Bismut–Gillet–Soulé / Quillen–Mumford Curvature Coefficient)**:
$[X^2]\bigl(\mathrm{Td}(X) e^{-nX}\bigr) = (6 n^2 - 6 n + 1) / 12$. -/
@[simp, grind =]
theorem coeff_two_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries n) =
      (6 * (n : ℚ) ^ 2 - 6 * (n : ℚ) + 1) / 12 := by
  rw [quillenCurveCharacteristicSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_bernoulli'PowerSeries, TauCeti.coeff_one_bernoulli'PowerSeries,
    TauCeti.coeff_two_bernoulli'PowerSeries, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial]
  ring

/-- **Degree-`3` evaluation**: $[X^3]\bigl(\mathrm{Td}(X) e^{-nX}\bigr) = -n(n - 1)(2n - 1) / 12$,
vanishing at both $n = 0$ and $n = 1$. -/
@[simp] theorem coeff_three_quillenCurveCharacteristicSeries (n : ℤ) :
    PowerSeries.coeff 3 (quillenCurveCharacteristicSeries n) =
      -(n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 12 := by
  rw [quillenCurveCharacteristicSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.reduceSub, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_bernoulli'PowerSeries, TauCeti.coeff_one_bernoulli'PowerSeries,
    TauCeti.coeff_two_bernoulli'PowerSeries, TauCeti.coeff_three_bernoulli'PowerSeries,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply,
    Nat.factorial]
  ring

/-- Identification of the degree-$2$ Quillen–Mumford coefficient with `mumfordExponent n / 12`. -/
theorem coeff_two_quillenCurveCharacteristicSeries_eq_mumford (n : ℤ) :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries n) = (mumfordExponent n : ℚ) / 12 := by
  rw [coeff_two_quillenCurveCharacteristicSeries, mumfordExponent_def]
  push_cast
  rfl

@[simp, grind =] theorem mumfordExponent_zero : mumfordExponent 0 = 1 := by
  norm_num [mumfordExponent_def]
@[simp, grind =] theorem mumfordExponent_one : mumfordExponent 1 = 1 := by
  norm_num [mumfordExponent_def]

/-- **Mumford's $13\lambda_1$ Exponent** at $n = 2$ (quadratic differentials on $\mathcal{M}_g$):
$6 \cdot 2^2 - 6 \cdot 2 + 1 = 13$. -/
@[simp, grind =] theorem mumfordExponent_two : mumfordExponent 2 = 13 := by
  norm_num [mumfordExponent_def]
@[simp] theorem mumfordExponent_three : mumfordExponent 3 = 37 := by norm_num [mumfordExponent_def]

/-- Serre duality symmetry `mumfordExponent (1 - n) = mumfordExponent n`. -/
theorem mumfordExponent_one_sub (n : ℤ) : mumfordExponent (1 - n) = mumfordExponent n := by
  rw [mumfordExponent_def, mumfordExponent_def]
  ring

/-- **Explicit $n = 0$ Hodge Bundle Curvature (`1 / 12`)**: Quillen–Polyakov central-charge
coefficient $c_1(\lambda_1, \|\cdot\|_Q) = \frac{1}{12} \pi_*(c_1(T_{X/S})^2)$. -/
theorem coeff_two_quillenCurveCharacteristicSeries_zero :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries 0) = 1 / 12 := by
  rw [coeff_two_quillenCurveCharacteristicSeries]
  norm_num

/-- **Explicit $n = 1$ Canonical Bundle Curvature (`1 / 12`)**: Serre duality symmetry for
$\omega_{X/S}$. -/
theorem coeff_two_quillenCurveCharacteristicSeries_one :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries 1) = 1 / 12 := by
  rw [coeff_two_quillenCurveCharacteristicSeries]
  norm_num

/-- **Explicit $n = 2$ Quadratic-Differential Curvature (`13 / 12`)**: Mumford's celebrated
isomorphism $\lambda_2 \simeq \lambda_1^{\otimes 13}$ on $\mathcal{M}_g$. -/
theorem coeff_two_quillenCurveCharacteristicSeries_two :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries 2) = 13 / 12 := by
  rw [coeff_two_quillenCurveCharacteristicSeries]
  norm_num

/-- **Universal Pluricanonical Ratio Identity**: dividing $[X^2](\mathrm{Td}(X) e^{-nX})$ by
$[X^2](\mathrm{Td}(X)) = 1/12$ yields `mumfordExponent n = 6n² - 6n + 1` for every `n : ℤ`. -/
theorem coeff_two_quillenCurveCharacteristicSeries_div_todd (n : ℤ) :
    PowerSeries.coeff 2 (quillenCurveCharacteristicSeries n) /
        PowerSeries.coeff 2 (bernoulli'PowerSeries ℚ) =
      (mumfordExponent n : ℚ) := by
  rw [coeff_two_quillenCurveCharacteristicSeries_eq_mumford,
    TauCeti.coeff_two_bernoulli'PowerSeries, Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- Exact `ℤ`-divisibility `12 ∣ (6 * n ^ 2 - 6 * n)` for every integer `n : ℤ`. -/
theorem twelve_dvd_six_mul_sq_sub_six_mul (n : ℤ) : (12 : ℤ) ∣ (6 * n ^ 2 - 6 * n) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 - k, by ring⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩

/-- For every `n : ℤ`, Mumford's pluricanonical exponent `6 * n ^ 2 - 6 * n + 1` is **odd**. -/
theorem odd_mumfordExponent (n : ℤ) : Odd (mumfordExponent n) := by
  refine ⟨3 * n ^ 2 - 3 * n, ?_⟩
  rw [mumfordExponent_def]
  ring

/-- Strict positivity `1 ≤ mumfordExponent n` for every `n : ℤ`. -/
theorem one_le_mumfordExponent (n : ℤ) : 1 ≤ mumfordExponent n := by
  have hsq : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with hn | hn
    · exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have heq : mumfordExponent n = 6 * (n * (n - 1)) + 1 := by
    rw [mumfordExponent_def]
    ring
  omega

theorem mumfordExponent_pos (n : ℤ) : 0 < mumfordExponent n :=
  lt_of_lt_of_le zero_lt_one (one_le_mumfordExponent n)

/-- **Bridge to `bottChernUnivToddSeries` and `bernoulli'PowerSeries`**: the linear coefficient of
the universal Bott–Chern Todd series equals `-1 / 12`, exact opposite to `[X²](Td) = +1 / 12`. -/
theorem coeff_one_bottChernUnivToddSeries_add_coeff_two_todd :
    PowerSeries.coeff 1 (AlgebraicGeometry.bottChernUnivToddSeries ℚ) +
      PowerSeries.coeff 2 (bernoulli'PowerSeries ℚ) = 0 := by
  rw [AlgebraicGeometry.coeff_bottChernUnivToddSeries, TauCeti.coeff_two_bernoulli'PowerSeries,
    Algebra.algebraMap_self, RingHom.id_apply, bernoulli_two]
  have hh1 : harmonic 1 = (1 : ℚ) := by simp
  rw [hh1]
  norm_num [Nat.factorial]

/-- **Bridge to `gilletSouleRSeries` and `PowerSeries.invTodd` on $\mathbb{P}^1$ (`g = 2`)**: the
degree-`1` arithmetic Riemann–Roch torsion integral coefficient of `-invTodd ℝ * gilletSouleRSeries`
evaluates to `-(2 * ζ'(-1) + ζ(-1))`. -/
theorem coeff_one_neg_invTodd_mul_gilletSouleRSeries_eq :
    PowerSeries.coeff 1 (-PowerSeries.invTodd ℝ * AlgebraicGeometry.gilletSouleRSeries) =
      -(2 * (deriv riemannZeta (-1 : ℂ)).re + (riemannZeta (-1 : ℂ)).re) := by
  have hgs := AlgebraicGeometry.factorial_mul_coeff_neg_invTodd_mul_gilletSouleRSeries 2
  have h1 : (-(2 * (0 : ℕ) + 1 : ℂ)) = (-1 : ℂ) := by norm_num
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp
  simp only [Nat.reduceSub, Nat.reduceDiv, Finset.sum_range_one, mul_zero, zero_add,
    Nat.choose_one_right, Nat.factorial_two, Nat.cast_ofNat] at hgs
  rw [h1, hh1, mul_one] at hgs
  linarith

end CurvaturePowerSeries

/-! ### Part 5: Bismut–Gillet–Soulé First Chern Form & Projective Arakelov Chow Realization -/

section ArakelovCurvatureAndProjectiveModel

/-- Degree-$2$ **Bismut–Gillet–Soulé Riemann-surface Quillen curvature polynomial**
$\bigl[\mathrm{Td}(x) \cdot \mathrm{ch}(E)\bigr]_{\deg 2} = \frac{r}{12} x^2 + \frac{1}{2} x c_1 +
\mathrm{ch}_2$ in any commutative `ℝ`-algebra `Ω` of differential forms. -/
noncomputable def quillenSurfaceCurvature
    {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (r : ℝ) (x c₁ ch₂ : Ω) : Ω :=
  (r / 12 : ℝ) • x ^ 2 + (1 / 2 : ℝ) • (x * c₁) + ch₂

/-- Definitional unfolding of `quillenSurfaceCurvature`. -/
theorem quillenSurfaceCurvature_def
    {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (r : ℝ) (x c₁ ch₂ : Ω) :
    quillenSurfaceCurvature r x c₁ ch₂ =
      (r / 12 : ℝ) • x ^ 2 + (1 / 2 : ℝ) • (x * c₁) + ch₂ := rfl

@[simp] theorem quillenSurfaceCurvature_zero {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (x : Ω) :
    quillenSurfaceCurvature 0 x 0 0 = 0 := by simp [quillenSurfaceCurvature_def]

/-- **Short-Exact Additivity of Bismut–Gillet–Soulé Surface Curvature**. -/
theorem quillenSurfaceCurvature_add
    {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (r₁ r₂ : ℝ) (x c₁ c₂ ch₂₁ ch₂₂ : Ω) :
    quillenSurfaceCurvature (r₁ + r₂) x (c₁ + c₂) (ch₂₁ + ch₂₂) =
      quillenSurfaceCurvature r₁ x c₁ ch₂₁ + quillenSurfaceCurvature r₂ x c₂ ch₂₂ := by
  simp only [quillenSurfaceCurvature_def, Algebra.smul_def]
  have h12 : algebraMap ℝ Ω ((r₁ + r₂) / 12) =
      algebraMap ℝ Ω (r₁ / 12) + algebraMap ℝ Ω (r₂ / 12) := by
    rw [← map_add]
    congr 1
    ring
  rw [h12]
  ring

/-- **Pluricanonical Specialization of `quillenSurfaceCurvature`**: for
$E = \omega_{X/S}^{\otimes n}$ of rank $r = 1$ with $c_1 = -n x$ and $\mathrm{ch}_2 =
\frac{n^2}{2} x^2$, the degree-$2$ curvature evaluates to `((mumfordExponent n : ℝ) / 12) • x ^ 2`.
-/
theorem quillenSurfaceCurvature_pluricanonical
    {Ω : Type*} [CommRing Ω] [Algebra ℝ Ω] (n : ℤ) (x : Ω) :
    quillenSurfaceCurvature 1 x (-(n : ℝ) • x) (((n : ℝ) ^ 2 / 2) • x ^ 2) =
      ((mumfordExponent n : ℝ) / 12) • x ^ 2 := by
  have hscal : algebraMap ℝ Ω ((mumfordExponent n : ℝ) / 12) =
      algebraMap ℝ Ω (1 / 12) + algebraMap ℝ Ω (1 / 2) * algebraMap ℝ Ω (-(n : ℝ)) +
        algebraMap ℝ Ω ((n : ℝ) ^ 2 / 2) := by
    rw [mumfordExponent_def, ← map_mul, ← map_add, ← map_add]
    congr 1
    push_cast
    ring
  simp only [quillenSurfaceCurvature_def, Algebra.smul_def, map_neg] at hscal ⊢
  rw [hscal]
  ring

/-- **Bott–Chern Secondary Anomaly Law in `IsArithmeticChowRing`**: if $q_2 - (q_1 + q_3) =
\mathrm{pureArchClosed}(\widetilde{\mathrm{tdCh}})$, then first Chern forms remain strictly additive
(`chern q₂ = chern q₁ + chern q₃`) while `arithDeg` evaluates to `complexInt tdChernDefect`. -/
theorem chern_and_arithDeg_of_bottChern_anomaly
    {R Ω : Type*} [CommRing R] [Algebra ℝ R] [CommRing Ω] [Algebra ℝ Ω]
    {dim : ℕ} {arithDeg : R →ₗ[ℝ] ℝ} {chern : R →ₐ[ℝ] Ω}
    {complexInt : Ω →ₗ[ℝ] ℝ} {pureArchClosed : Ω →ₗ[ℝ] R}
    [IsArithmeticChowRing dim arithDeg chern complexInt pureArchClosed]
    {q₁ q₂ q₃ : R} {tdChernDefect : Ω}
    (hanom : q₂ - (q₁ + q₃) = pureArchClosed tdChernDefect) :
    chern q₂ = chern q₁ + chern q₃ ∧
      arithDeg q₂ - (arithDeg q₁ + arithDeg q₃) = complexInt tdChernDefect := by
  have hch := congrArg chern hanom
  rw [map_sub, map_add,
    IsArithmeticChowRing.chern_pureArchClosed_apply (dim := dim) (arithDeg := arithDeg)
      (complexInt := complexInt)] at hch
  have hdeg := congrArg arithDeg hanom
  rw [map_sub, map_add,
    IsArithmeticChowRing.arithDeg_pureArchClosed_apply (dim := dim) (chern := chern)] at hdeg
  exact ⟨sub_eq_zero.mp hch, hdeg⟩

/-- Concrete **Quillen pluricanonical determinant class** in `ProjectiveArithChowRing d`: pairs
`((mumfordExponent m : ℝ) / 12) • H` with `constMetric ... (-quillenLogShift T ν)`. -/
noncomputable def projectiveQuillenDetClass
    (d : ℕ) (m : ℤ) (torsion l2Norm : ℝ) : ProjectiveArithChowRing d :=
  ((mumfordExponent m : ℝ) / 12) • TrivSqZeroExt.inl (truncatedHyperplane d) +
    constMetric (projectivePureArchClosed d) (-quillenLogShift torsion l2Norm)

/-- Definitional unfolding of `projectiveQuillenDetClass`. -/
theorem projectiveQuillenDetClass_def (d : ℕ) (m : ℤ) (torsion l2Norm : ℝ) :
    projectiveQuillenDetClass d m torsion l2Norm =
      ((mumfordExponent m : ℝ) / 12) • TrivSqZeroExt.inl (truncatedHyperplane d) +
        constMetric (projectivePureArchClosed d) (-quillenLogShift torsion l2Norm) := rfl

/-- First Chern form of `projectiveQuillenDetClass d m T ν` equals
`((mumfordExponent m : ℝ) / 12) • truncatedHyperplane d`, independent of `(T, ν)`. -/
@[grind =] theorem projectiveChern_projectiveQuillenDetClass (d : ℕ) (m : ℤ) (T ν : ℝ) :
    projectiveChern d (projectiveQuillenDetClass d m T ν) =
      ((mumfordExponent m : ℝ) / 12) • truncatedHyperplane d := by
  have hInst := isArithmeticChowRing_projective d 0
  rw [projectiveQuillenDetClass_def, @chern_add_constMetric _ _ _ _ _ _ d _ _ _ _ hInst,
    map_smul, projectiveChern_apply, TrivSqZeroExt.fst_inl]

/-- Complex volume of `projectiveQuillenDetClass 2 m T ν` on an arithmetic surface (`d = 2`) equals
`(mumfordExponent m : ℝ) / 12`. -/
@[simp] theorem complexVol_projectiveQuillenDetClass_two (m : ℤ) (T ν : ℝ) :
    complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
        (projectiveQuillenDetClass 2 m T ν) = (mumfordExponent m : ℝ) / 12 := by
  rw [complexVol_def, projectiveChern_projectiveQuillenDetClass]
  simp only [Nat.reduceSub, pow_one, map_smul, smul_eq_mul]
  have h1 := truncatedComplexInt_hyperplane_pow (n := 2) (by norm_num)
  simp only [Nat.reduceSub, pow_one] at h1
  rw [h1, mul_one]

/-- Arithmetic volume of `projectiveQuillenDetClass 2 m T ν` (`c₀ = 0`) equals
`-((mumfordExponent m : ℝ) / 6) * quillenLogShift T ν`. -/
theorem arithVol_projectiveQuillenDetClass_two (m : ℤ) (T ν : ℝ) :
    arithVol (projectiveArithDeg 2 0) 2 (projectiveQuillenDetClass 2 m T ν) =
      -((mumfordExponent m : ℝ) / 6) * quillenLogShift T ν := by
  have hInst := isArithmeticChowRing_projective 2 0
  have h0 : projectiveQuillenDetClass 2 m 0 1 =
      ((mumfordExponent m : ℝ) / 12) • TrivSqZeroExt.inl (truncatedHyperplane 2) := by
    simp [projectiveQuillenDetClass_def]
  have hshift := @arithVol_add_constMetric _ _ _ _ _ _ 2 _ _ _ _ hInst 2 (by norm_num)
    (projectiveQuillenDetClass 2 m 0 1) (-quillenLogShift T ν)
  have hinl_sq : (TrivSqZeroExt.inl (truncatedHyperplane 2) : ProjectiveArithChowRing 2) ^ 2 =
      0 := by rw [← TrivSqZeroExt.inlHom_apply, ← map_pow, truncatedHyperplane_pow_self, map_zero]
  have hvol0 : arithVol (projectiveArithDeg 2 0) 2 (projectiveQuillenDetClass 2 m 0 1) = 0 := by
    rw [h0, arithVol_def, smul_pow, hinl_sq, smul_zero, map_zero]
  rw [projectiveQuillenDetClass_def, ← h0, hshift, hvol0, complexVol_projectiveQuillenDetClass_two]
  ring

/-- Concrete witness on `ProjectiveArithChowRing 2` at $m = 2$ (Mumford's $13\lambda_1$ class):
complex volume equals `13 / 12`, and across `(jumpingAnalyticTorsion α, jumpingHarmonicL2Norm α)`,
`projectiveQuillenDetClass 2 2` is completely independent of `α : ℂ`. -/
theorem projectiveQuillenDetClass_mumford_jumping_witness (α : ℂ) :
    complexVol (projectiveChern 2) (truncatedComplexInt 2) 2
        (projectiveQuillenDetClass 2 2
          (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α)) = 13 / 12 ∧
      projectiveQuillenDetClass 2 2
          (jumpingAnalyticTorsion α) (jumpingHarmonicL2Norm α) =
        projectiveQuillenDetClass 2 2 0 1 ∧
      arithVol (projectiveArithDeg 2 0) 2
        (quillenBundleScaleClass (projectivePureArchClosed 2) 3 (Real.exp 2)
          (projectiveHyperplaneClass 2 1)) = -10 := by
  have hInst := isArithmeticChowRing_projective 2 0
  refine ⟨?_, ?_, ?_⟩
  · rw [complexVol_projectiveQuillenDetClass_two]
    norm_num
  · simp [projectiveQuillenDetClass_def]
  · rw [@arithVol_quillenBundleScaleClass _ _ _ _ _ _ 2 _ _ _ _ hInst 2 (by norm_num),
      arithVol_projectiveHyperplaneClass (by norm_num) 0 1,
      complexVol_projectiveHyperplaneClass (by norm_num) 1, Real.log_exp]
    norm_num

end ArakelovCurvatureAndProjectiveModel

end AlgebraicGeometry.Arakelov
