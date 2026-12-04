module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Bombieri–Vinogradov Bilinear Scale Assembly, Variance Bridge, and the $x^{1/2}$ Barrier

Formalizes the analytic assembly of the Bombieri–Vinogradov theorem following H. Davenport,
*Multiplicative Number Theory*, 3rd ed., GTM 74, Springer (2000), Ch. 28, §§4–5, building on
R. C. Vaughan (*C. R. Acad. Sci. Paris Sér. A* **285** (1977), A981–A983; Davenport Ch. 24):
1. **Davenport's Three-Regime Hyperbola Bound**: $\mathcal{B}(D, M, K) \le x/D + x/\sqrt{U} +
   x/\sqrt{V} + D\sqrt{x}$ via exact radical dominance $\sqrt{a + b^2} \le \sqrt{a} + b$.
2. **Dyadic Conductor and Bilinear Scale Summation**: finite geometric summation over
   $D_j = Q_0 2^j \le Q$ and $M_i = U 2^i$, plus logarithmic step-count bounds.
3. **Explicit Parameter Optimization ($B = A + L + 1$)**: closed-form constants $C, C' > 0$
   bounding Type II, Type I, and small-$x$ envelopes by $O_{A, L}(x (\log x)^{-A})$ for all
   $x \ge 3$ and $0 < Q \le x^{1/2}(\log x)^{-B}$.
4. **Barban–Davenport–Halberstam $L^2$ Variance Bridge**: $L^1$–$L^\infty$ interpolation to
   $\sum_{q \le Q} \varphi(q) E(q)^2 \le 2 C x^2 (\log x)^{-(A-1)}$, dual Cauchy–Schwarz, and
   the elementary Chebyshev progression bound for $\psi(N; q, a)$.
5. **Sanity Evaluations, Witnesses, and Sharpness**: concrete values ($B(2, 5) = 8$,
   $\mathcal{B}(1, 1, 1) = 2$, $\mathcal{B}(2, 4, 4) = 16$, $\mathcal{B}(3, 16, 16) = 400/3$),
   non-vacuity witnesses, and unconditional failures above $D = \sqrt{x}$, at $U = 1$, and for
   $\psi(N; q, 1)$ over $N < q \le 2N$ ($\ge N / 2$).

## Main declarations

In `namespace NumberTheory.SieveMethods.VaughanDispersion.BombieriVinogradovAssembly`:
- `davenportBoxFactor`, `sqrt_add_sq_mul_sqrt_add_sq_le`, `davenportBoxFactor_le_unscaled`,
  `davenportBoxFactor_le_three_regime`
- `dyadicConductorSum`, `dyadicConductorSum_le_majorant`, `sum_davenportBoxFactor_dyadic_le`,
  `dyadicBilinearScaleSum`, `dyadicBilinearScaleSum_le`
- `bvExponent`, `bvConductorCutoff`, `bvScaleCutoff`, `typeIIEnvelope_at_bvParams_le`,
  `typeIRemainderEnvelope_at_bvParams_le`, `bombieriVinogradov_parameter_optimization`
- `weightedModulusVariance`, `bdh_variance_le_of_l1_dispersion`,
  `l1_dispersion_sq_le_totient_harmonic_mul_bdh_variance`, `chebyshevPsiProg`,
  `chebyshevPsiProg_le_elementary`
- `mul_sqrt_le_davenportBoxFactor_diag`, `not_exists_polylog_saving_above_sqrt_barrier`,
  `le_davenportBoxFactor_unit_left`, `not_exists_polylog_saving_at_unit_cutoff`,
  `half_mul_le_sum_Ioc_chebyshevPsiProg_one_error`,
  `not_exists_polylog_progression_bound_at_two_mul`
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.BombieriVinogradovAssembly

open Finset Real

/-! ### Section 1: Davenport's Bilinear Kernel Envelope & Three-Regime Hyperbola Bound -/

/-- Davenport's single-box, single-conductor-shell Large Sieve bilinear envelope factor
`(1 / D) * √(M + D^2) * √(K + D^2) * √(M * K)` (Davenport, *Multiplicative Number Theory*,
3rd ed., Ch. 28, §4, p. 164). -/
noncomputable def davenportBoxFactor (D M K : ℝ) : ℝ :=
  (1 / D) * Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) * Real.sqrt (M * K)

/-- Definitional unfolding of `davenportBoxFactor`. -/
theorem davenportBoxFactor_def (D M K : ℝ) :
    davenportBoxFactor D M K =
      (1 / D) * Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) * Real.sqrt (M * K) := rfl

/-- At `D = 0`, `davenportBoxFactor 0 M K` vanishes. -/
@[simp] theorem davenportBoxFactor_zero_left (M K : ℝ) : davenportBoxFactor 0 M K = 0 := by
  simp [davenportBoxFactor_def]

/-- At `M = 0`, `davenportBoxFactor D 0 K` vanishes. -/
@[simp] theorem davenportBoxFactor_zero_mid (D K : ℝ) : davenportBoxFactor D 0 K = 0 := by
  simp [davenportBoxFactor_def]

/-- At `K = 0`, `davenportBoxFactor D M 0` vanishes. -/
@[simp] theorem davenportBoxFactor_zero_right (D M : ℝ) : davenportBoxFactor D M 0 = 0 := by
  simp [davenportBoxFactor_def]

/-- `davenportBoxFactor D M K` is symmetric in `M` and `K`. -/
theorem davenportBoxFactor_symm (D M K : ℝ) :
    davenportBoxFactor D M K = davenportBoxFactor D K M := by
  rw [davenportBoxFactor_def, davenportBoxFactor_def, mul_comm M K]
  ring

/-- `davenportBoxFactor D M K` is nonnegative whenever `D ≥ 0`. -/
theorem davenportBoxFactor_nonneg {D M K : ℝ} (hD : 0 ≤ D) : 0 ≤ davenportBoxFactor D M K := by
  rw [davenportBoxFactor_def]
  positivity

/-- `davenportBoxFactor D M K` is strictly positive when `D, M, K > 0`. -/
theorem davenportBoxFactor_pos {D M K : ℝ} (hD : 0 < D) (hM : 0 < M) (hK : 0 < K) :
    0 < davenportBoxFactor D M K := by
  rw [davenportBoxFactor_def]
  have hMK : 0 < M * K := mul_pos hM hK
  positivity

/-- General $L^2$-norm weighted multiplicative Large Sieve shell envelope. -/
noncomputable def davenportWeightedShell (D M K normAlphaSq normBetaSq : ℝ) : ℝ :=
  (1 / D) * Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) *
    Real.sqrt normAlphaSq * Real.sqrt normBetaSq

/-- Definitional unfolding of `davenportWeightedShell`. -/
theorem davenportWeightedShell_def (D M K normAlphaSq normBetaSq : ℝ) :
    davenportWeightedShell D M K normAlphaSq normBetaSq =
      (1 / D) * Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) *
        Real.sqrt normAlphaSq * Real.sqrt normBetaSq := rfl

/-- At `D = 0`, `davenportWeightedShell` vanishes. -/
@[simp] theorem davenportWeightedShell_zero_left (M K normAlphaSq normBetaSq : ℝ) :
    davenportWeightedShell 0 M K normAlphaSq normBetaSq = 0 := by simp [davenportWeightedShell_def]

/-- Reduction from `davenportWeightedShell` to `davenportBoxFactor` under coefficient $L^2$ bounds
`normAlphaSq ≤ Cα * M` and `normBetaSq ≤ Cβ * K`. -/
theorem davenportWeightedShell_le_boxFactor {D M K normAlphaSq normBetaSq Cα Cβ : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hα : normAlphaSq ≤ Cα * M) (hβ : normBetaSq ≤ Cβ * K) :
    davenportWeightedShell D M K normAlphaSq normBetaSq ≤
      Real.sqrt (Cα * Cβ) * davenportBoxFactor D M K := by
  rw [davenportWeightedShell_def, davenportBoxFactor_def]
  set P : ℝ := (1 / D) * Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2)
  have hP : 0 ≤ P := by positivity
  have hprod : Real.sqrt normAlphaSq * Real.sqrt normBetaSq ≤
      Real.sqrt (Cα * M) * Real.sqrt (Cβ * K) :=
    mul_le_mul (Real.sqrt_le_sqrt hα) (Real.sqrt_le_sqrt hβ)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hident : Real.sqrt (Cα * M) * Real.sqrt (Cβ * K) =
      Real.sqrt (Cα * Cβ) * Real.sqrt (M * K) := by
    rw [Real.sqrt_mul hCα M, Real.sqrt_mul hCβ K, Real.sqrt_mul hCα Cβ, Real.sqrt_mul hM K]
    ring
  calc
    P * Real.sqrt normAlphaSq * Real.sqrt normBetaSq
        = P * (Real.sqrt normAlphaSq * Real.sqrt normBetaSq) := by ring
    _ ≤ P * (Real.sqrt (Cα * M) * Real.sqrt (Cβ * K)) := mul_le_mul_of_nonneg_left hprod hP
    _ = Real.sqrt (Cα * Cβ) * (P * Real.sqrt (M * K)) := by
        rw [hident]
        ring

/-- Elementary subadditivity of the Euclidean radical: for `a, b ≥ 0`, `√(a + b^2) ≤ √a + b`. -/
theorem sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b ^ 2) ≤ Real.sqrt a + b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (Real.sqrt a + b) ^ 2 = a + 2 * Real.sqrt a * b + b ^ 2 := by
    calc
      (Real.sqrt a + b) ^ 2 = Real.sqrt a ^ 2 + 2 * Real.sqrt a * b + b ^ 2 := by ring
      _ = a + 2 * Real.sqrt a * b + b ^ 2 := by rw [Real.sq_sqrt ha]
  linarith [ (by positivity : 0 ≤ 2 * Real.sqrt a * b) ]

/-- **Davenport's Bilinear Radical Dominance Inequality** (Davenport Ch. 28, §4):
for all `D, M, K ≥ 0`, `√(M + D^2) * √(K + D^2) ≤ √(M * K) + D * (√M + √K) + D^2`. -/
theorem sqrt_add_sq_mul_sqrt_add_sq_le {D M K : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) ≤
      Real.sqrt (M * K) + D * (Real.sqrt M + Real.sqrt K) + D ^ 2 := by
  have hmul : Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2) ≤
      (Real.sqrt M + D) * (Real.sqrt K + D) :=
    mul_le_mul (sqrt_add_sq_le hM hD) (sqrt_add_sq_le hK hD)
      (Real.sqrt_nonneg _) (by positivity)
  have hexpand : (Real.sqrt M + D) * (Real.sqrt K + D) =
      Real.sqrt (M * K) + D * (Real.sqrt M + Real.sqrt K) + D ^ 2 := by
    rw [Real.sqrt_mul hM K]
    ring
  linarith

/-- **Davenport's Exact Unscaled Four-Term Bound**: for `D > 0` and `M, K ≥ 0`,
`davenportBoxFactor D M K ≤ (M * K) / D + M * √K + K * √M + D * √(M * K)`. -/
theorem davenportBoxFactor_le_unscaled {D M K : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) (hK : 0 ≤ K) :
    davenportBoxFactor D M K ≤
      (M * K) / D + M * Real.sqrt K + K * Real.sqrt M + D * Real.sqrt (M * K) := by
  have hD0 : D ≠ 0 := hD.ne'
  set W : ℝ := (1 / D) * Real.sqrt (M * K)
  have hstep : davenportBoxFactor D M K ≤
      W * (Real.sqrt (M * K) + D * (Real.sqrt M + Real.sqrt K) + D ^ 2) := by
    have hbox : davenportBoxFactor D M K =
        W * (Real.sqrt (M + D ^ 2) * Real.sqrt (K + D ^ 2)) := by
      rw [davenportBoxFactor_def]
      ring
    rw [hbox]
    exact mul_le_mul_of_nonneg_left (sqrt_add_sq_mul_sqrt_add_sq_le hD.le hM hK) (by positivity)
  have h1 : W * Real.sqrt (M * K) = (M * K) / D := by
    dsimp only [W]
    rw [mul_assoc, Real.mul_self_sqrt (mul_nonneg hM hK), one_div_mul_eq_div]
  have h2 : W * (D * (Real.sqrt M + Real.sqrt K)) = M * Real.sqrt K + K * Real.sqrt M := by
    dsimp only [W]
    have hWD : (1 / D) * Real.sqrt (M * K) * (D * (Real.sqrt M + Real.sqrt K)) =
        Real.sqrt (M * K) * (Real.sqrt M + Real.sqrt K) := by field_simp [hD0]
    rw [hWD, Real.sqrt_mul hM K]
    calc
      Real.sqrt M * Real.sqrt K * (Real.sqrt M + Real.sqrt K)
          = (Real.sqrt M * Real.sqrt M) * Real.sqrt K +
              (Real.sqrt K * Real.sqrt K) * Real.sqrt M := by ring
      _ = M * Real.sqrt K + K * Real.sqrt M := by
          rw [Real.mul_self_sqrt hM, Real.mul_self_sqrt hK]
  have h3 : W * D ^ 2 = D * Real.sqrt (M * K) := by
    dsimp only [W]
    field_simp [hD0]
  have hrhs : W * (Real.sqrt (M * K) + D * (Real.sqrt M + Real.sqrt K) + D ^ 2) =
      (M * K) / D + M * Real.sqrt K + K * Real.sqrt M + D * Real.sqrt (M * K) := by
    calc
      W * (Real.sqrt (M * K) + D * (Real.sqrt M + Real.sqrt K) + D ^ 2)
          = W * Real.sqrt (M * K) + W * (D * (Real.sqrt M + Real.sqrt K)) + W * D ^ 2 := by ring
      _ = (M * K) / D + M * Real.sqrt K + K * Real.sqrt M + D * Real.sqrt (M * K) := by
          rw [h1, h2, h3]
          ring
  linarith

/-- Hyperbolic cross-scale majorization: for `0 < U ≤ M`, `0 ≤ K`, and `M * K ≤ x`,
`K * √M ≤ x / √U`. -/
theorem cross_scale_mul_sqrt_le {M K x U : ℝ}
    (hU : 0 < U) (hUM : U ≤ M) (hK : 0 ≤ K) (hMK : M * K ≤ x) :
    K * Real.sqrt M ≤ x / Real.sqrt U := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hU)]
  have hM_nonneg : 0 ≤ M := le_trans hU.le hUM
  calc
    K * Real.sqrt M * Real.sqrt U ≤ K * Real.sqrt M * Real.sqrt M :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUM) (mul_nonneg hK (Real.sqrt_nonneg M))
    _ = M * K := by rw [mul_assoc, Real.mul_self_sqrt hM_nonneg, mul_comm]
    _ ≤ x := hMK

/-- **Davenport's Exact Three-Regime Hyperbola Bound** (Davenport Ch. 28, §4, p. 164):
for all `D, U, V > 0` with `U ≤ M`, `V ≤ K`, and `M * K ≤ x`,
`davenportBoxFactor D M K ≤ x / D + x / √U + x / √V + D * √x`. -/
theorem davenportBoxFactor_le_three_regime {D M K x U V : ℝ}
    (hD : 0 < D) (hU : 0 < U) (hV : 0 < V)
    (hUM : U ≤ M) (hVK : V ≤ K) (hMK : M * K ≤ x) :
    davenportBoxFactor D M K ≤
      x / D + x / Real.sqrt U + x / Real.sqrt V + D * Real.sqrt x := by
  have hM : 0 ≤ M := le_trans hU.le hUM
  have hK : 0 ≤ K := le_trans hV.le hVK
  have hunscaled := davenportBoxFactor_le_unscaled hD hM hK
  have h1 : (M * K) / D ≤ x / D := div_le_div_of_nonneg_right hMK hD.le
  have hKM : K * M ≤ x := by linarith [mul_comm M K]
  have h2 : M * Real.sqrt K ≤ x / Real.sqrt V := cross_scale_mul_sqrt_le hV hVK hM hKM
  have h3 : K * Real.sqrt M ≤ x / Real.sqrt U := cross_scale_mul_sqrt_le hU hUM hK hMK
  have h4 : D * Real.sqrt (M * K) ≤ D * Real.sqrt x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMK) hD.le
  linarith

/-! ### Section 2: Dyadic Summation Over Conductors `Q₀ 2^j ≤ Q` and Scales `U 2^i` -/

/-- Exact finite geometric series identity for `2^{-j}` over `j ∈ Finset.range J`. -/
theorem sum_inv_two_pow_eq (J : ℕ) :
    ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The finite dyadic reciprocal geometric sum `∑_{j=0}^{J-1} 1 / 2^j` is at most `2`. -/
theorem sum_one_div_two_pow_le_two (J : ℕ) :
    ∑ j ∈ Finset.range J, (1 / (2 : ℝ) ^ j) ≤ 2 := by
  have hconv : (∑ j ∈ Finset.range J, (1 / (2 : ℝ) ^ j)) =
      ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) :=
    Finset.sum_congr rfl fun j _ ↦ (one_div_pow (2 : ℝ) j).symm
  rw [hconv, sum_inv_two_pow_eq]
  linarith [ (by positivity : 0 ≤ (1 / 2 : ℝ) ^ J) ]

/-- Summing `x / (Q₀ * 2^j)` across `j ∈ Finset.range J` is bounded by `2 * (x / Q₀)`. -/
theorem sum_div_dyadic_conductor_le {Q₀ x : ℝ} (hQ₀ : 0 < Q₀) (hx : 0 ≤ x) (J : ℕ) :
    ∑ j ∈ Finset.range J, x / (Q₀ * (2 : ℝ) ^ j) ≤ 2 * (x / Q₀) := by
  have hfactor : (∑ j ∈ Finset.range J, x / (Q₀ * (2 : ℝ) ^ j)) =
      (x / Q₀) * ∑ j ∈ Finset.range J, (1 / (2 : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_div_mul_one_div _ _ _
  rw [hfactor]
  nlinarith [div_nonneg hx hQ₀.le, sum_one_div_two_pow_le_two J]

/-- Exact finite geometric series identity `∑_{j=0}^{J-1} 2^j = 2^J - 1` in `ℝ`. -/
theorem sum_two_pow_eq (J : ℕ) :
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = (2 : ℝ) ^ J - 1 := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- When `J ≥ 1` and `Q₀ * 2^{J - 1} ≤ Q`, `∑_{j=0}^{J-1} Q₀ * 2^j ≤ 2 * Q`. -/
theorem sum_dyadic_conductor_le_of_last_le {Q₀ Q : ℝ} (hQ₀ : 0 ≤ Q₀)
    {J : ℕ} (hJ : 1 ≤ J) (htop : Q₀ * (2 : ℝ) ^ (J - 1) ≤ Q) :
    ∑ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ 2 * Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  rw [Nat.succ_sub_one] at htop
  rw [← Finset.mul_sum, sum_two_pow_eq, pow_succ]
  linarith

/-- Summing `Q₀ * 2^j` over `j ∈ Finset.range J` when every shell satisfies `Q₀ * 2^j ≤ Q` yields
`∑_{j=0}^{J-1} Q₀ * 2^j ≤ 2 * Q`. -/
theorem sum_dyadic_conductor_le {Q₀ Q : ℝ} (hQ₀ : 0 ≤ Q₀) (hQ : 0 ≤ Q)
    {J : ℕ} (hJ : ∀ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ Q) :
    ∑ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ 2 * Q := by
  rcases Nat.eq_zero_or_pos J with rfl | hpos
  · simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  · exact sum_dyadic_conductor_le_of_last_le hQ₀ hpos
      (hJ (J - 1) (Finset.mem_range.mpr (Nat.sub_lt hpos zero_lt_one)))

/-- Sum of `davenportBoxFactor (Q₀ * 2^j) M K` across `J` dyadic conductor shells. -/
noncomputable def dyadicConductorSum (Q₀ M K : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, davenportBoxFactor (Q₀ * (2 : ℝ) ^ j) M K

/-- Definitional unfolding of `dyadicConductorSum`. -/
theorem dyadicConductorSum_def (Q₀ M K : ℝ) (J : ℕ) :
    dyadicConductorSum Q₀ M K J =
      ∑ j ∈ Finset.range J, davenportBoxFactor (Q₀ * (2 : ℝ) ^ j) M K := rfl

/-- Over `0` dyadic shells, `dyadicConductorSum` vanishes. -/
@[simp] theorem dyadicConductorSum_zero (Q₀ M K : ℝ) : dyadicConductorSum Q₀ M K 0 = 0 := by
  simp [dyadicConductorSum_def]

/-- One-step recurrence for `dyadicConductorSum` on `J + 1` shells. -/
theorem dyadicConductorSum_succ (Q₀ M K : ℝ) (J : ℕ) :
    dyadicConductorSum Q₀ M K (J + 1) =
      dyadicConductorSum Q₀ M K J + davenportBoxFactor (Q₀ * (2 : ℝ) ^ J) M K := by
  rw [dyadicConductorSum_def, dyadicConductorSum_def, Finset.sum_range_succ]

/-- `dyadicConductorSum Q₀ M K J` is nonnegative for `Q₀ ≥ 0`. -/
theorem dyadicConductorSum_nonneg {Q₀ M K : ℝ} (hQ₀ : 0 ≤ Q₀) (J : ℕ) :
    0 ≤ dyadicConductorSum Q₀ M K J := by
  rw [dyadicConductorSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ davenportBoxFactor_nonneg (by positivity)

/-- Davenport's three-regime dyadic conductor majorant. -/
noncomputable def dyadicConductorMajorant (Q₀ Q x U V : ℝ) (J : ℕ) : ℝ :=
  2 * (x / Q₀) + (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) + 2 * Q * Real.sqrt x

/-- Definitional unfolding of `dyadicConductorMajorant`. -/
theorem dyadicConductorMajorant_def (Q₀ Q x U V : ℝ) (J : ℕ) :
    dyadicConductorMajorant Q₀ Q x U V J =
      2 * (x / Q₀) + (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) + 2 * Q * Real.sqrt x := rfl

/-- At `J = 0` dyadic steps, the middle term of `dyadicConductorMajorant` vanishes. -/
@[simp] theorem dyadicConductorMajorant_zero_steps (Q₀ Q x U V : ℝ) :
    dyadicConductorMajorant Q₀ Q x U V 0 = 2 * (x / Q₀) + 2 * Q * Real.sqrt x := by
  simp [dyadicConductorMajorant_def]

/-- **Dyadic Conductor Shell Summation Bound** (Davenport Ch. 28, §4):
summing `davenportBoxFactor (Q₀ * 2^j) M K` across `j ∈ Finset.range J` with `Q₀ * 2^j ≤ Q`,
`U ≤ M`, `V ≤ K`, and `M * K ≤ x` is bounded by `dyadicConductorMajorant Q₀ Q x U V J`. -/
theorem dyadicConductorSum_le_majorant {Q₀ Q M K x U V : ℝ} {J : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : 0 ≤ Q) (hU : 0 < U) (hV : 0 < V)
    (hUM : U ≤ M) (hVK : V ≤ K) (hMK : M * K ≤ x)
    (hJ : ∀ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ Q) :
    dyadicConductorSum Q₀ M K J ≤ dyadicConductorMajorant Q₀ Q x U V J := by
  rw [dyadicConductorSum_def, dyadicConductorMajorant_def]
  have hx : 0 ≤ x := le_trans (mul_nonneg (le_trans hU.le hUM) (le_trans hV.le hVK)) hMK
  have hterm : ∀ j ∈ Finset.range J,
      davenportBoxFactor (Q₀ * (2 : ℝ) ^ j) M K ≤
        x / (Q₀ * (2 : ℝ) ^ j) + (x / Real.sqrt U + x / Real.sqrt V) +
          (Q₀ * (2 : ℝ) ^ j) * Real.sqrt x := by
    intro j _
    have hDj : 0 < Q₀ * (2 : ℝ) ^ j := by positivity
    linarith [davenportBoxFactor_le_three_regime hDj hU hV hUM hVK hMK]
  have hsum_le := Finset.sum_le_sum hterm
  have hsplit : (∑ j ∈ Finset.range J,
      (x / (Q₀ * (2 : ℝ) ^ j) + (x / Real.sqrt U + x / Real.sqrt V) +
        (Q₀ * (2 : ℝ) ^ j) * Real.sqrt x)) =
      (∑ j ∈ Finset.range J, x / (Q₀ * (2 : ℝ) ^ j)) +
        (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) +
        (∑ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j) * Real.sqrt x := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_mul]
  have hlow := sum_div_dyadic_conductor_le hQ₀ hx J
  have hhigh := mul_le_mul_of_nonneg_right
    (sum_dyadic_conductor_le hQ₀.le hQ hJ) (Real.sqrt_nonneg x)
  linarith

/-- Explicit expanded form of `dyadicConductorSum_le_majorant` directly on `Finset.range J`. -/
theorem sum_davenportBoxFactor_dyadic_le {Q₀ Q M K x U V : ℝ} {J : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : 0 ≤ Q) (hU : 0 < U) (hV : 0 < V)
    (hUM : U ≤ M) (hVK : V ≤ K) (hMK : M * K ≤ x)
    (hJ : ∀ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ Q) :
    ∑ j ∈ Finset.range J, davenportBoxFactor (Q₀ * (2 : ℝ) ^ j) M K ≤
      2 * (x / Q₀) + (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) + 2 * Q * Real.sqrt x := by
  simpa only [dyadicConductorSum_def, dyadicConductorMajorant_def] using
    dyadicConductorSum_le_majorant hQ₀ hQ hU hV hUM hVK hMK hJ

/-- Double dyadic sum over `I` bilinear scale shells `M_i = U * 2^i` (`0 ≤ i < I`) and `J`
conductor shells `D_j = Q₀ * 2^j` (`0 ≤ j < J`). -/
noncomputable def dyadicBilinearScaleSum (Q₀ U : ℝ) (K : ℕ → ℝ) (I J : ℕ) : ℝ :=
  ∑ i ∈ Finset.range I, dyadicConductorSum Q₀ (U * (2 : ℝ) ^ i) (K i) J

/-- Definitional unfolding of `dyadicBilinearScaleSum`. -/
theorem dyadicBilinearScaleSum_def (Q₀ U : ℝ) (K : ℕ → ℝ) (I J : ℕ) :
    dyadicBilinearScaleSum Q₀ U K I J =
      ∑ i ∈ Finset.range I, dyadicConductorSum Q₀ (U * (2 : ℝ) ^ i) (K i) J := rfl

/-- Over `0` bilinear scale shells, `dyadicBilinearScaleSum` vanishes. -/
@[simp] theorem dyadicBilinearScaleSum_zero_left (Q₀ U : ℝ) (K : ℕ → ℝ) (J : ℕ) :
    dyadicBilinearScaleSum Q₀ U K 0 J = 0 := by simp [dyadicBilinearScaleSum_def]

/-- Over `0` conductor shells, `dyadicBilinearScaleSum` vanishes. -/
@[simp] theorem dyadicBilinearScaleSum_zero_right (Q₀ U : ℝ) (K : ℕ → ℝ) (I : ℕ) :
    dyadicBilinearScaleSum Q₀ U K I 0 = 0 := by simp [dyadicBilinearScaleSum_def]

/-- **Double Dyadic Scale-and-Conductor Summation Bound**: summing over `0 ≤ i < I` with
`M_i = U * 2^i`, `V ≤ K i`, and `(U * 2^i) * K i ≤ x` multiplies the conductor majorant by `I`. -/
theorem dyadicBilinearScaleSum_le {Q₀ Q x U V : ℝ} {K : ℕ → ℝ} {I J : ℕ}
    (hQ₀ : 0 < Q₀) (hQ : 0 ≤ Q) (hU : 0 < U) (hV : 0 < V)
    (hVK : ∀ i ∈ Finset.range I, V ≤ K i)
    (hMK : ∀ i ∈ Finset.range I, (U * (2 : ℝ) ^ i) * K i ≤ x)
    (hJ : ∀ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ Q) :
    dyadicBilinearScaleSum Q₀ U K I J ≤
      (I : ℝ) * (2 * (x / Q₀) + (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) +
        2 * Q * Real.sqrt x) := by
  rw [dyadicBilinearScaleSum_def]
  have hstep : ∀ i ∈ Finset.range I,
      dyadicConductorSum Q₀ (U * (2 : ℝ) ^ i) (K i) J ≤
        dyadicConductorMajorant Q₀ Q x U V J := fun i hi ↦
    dyadicConductorSum_le_majorant hQ₀ hQ hU hV
      (le_mul_of_one_le_right hU.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      (hVK i hi) (hMK i hi) hJ
  calc
    ∑ i ∈ Finset.range I, dyadicConductorSum Q₀ (U * (2 : ℝ) ^ i) (K i) J
        ≤ ∑ _i ∈ Finset.range I, dyadicConductorMajorant Q₀ Q x U V J := Finset.sum_le_sum hstep
    _ = (I : ℝ) * (2 * (x / Q₀) + (J : ℝ) * (x / Real.sqrt U + x / Real.sqrt V) +
          2 * Q * Real.sqrt x) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dyadicConductorMajorant_def]

/-- Logarithmic bound on any dyadic step index `k`: if `1 ≤ S` and `S * 2^k ≤ X`,
then `(k : ℝ) ≤ 2 * log X`. -/
theorem dyadic_step_bound_of_pow_le {S X : ℝ} {k : ℕ}
    (hS : 1 ≤ S) (hk : S * (2 : ℝ) ^ k ≤ X) :
    (k : ℝ) ≤ 2 * Real.log X := by
  have hpow_pos : 0 < (2 : ℝ) ^ k := by positivity
  have h2k_le : (2 : ℝ) ^ k ≤ X := by
    calc
      (2 : ℝ) ^ k = 1 * (2 : ℝ) ^ k := (one_mul _).symm
      _ ≤ S * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hS hpow_pos.le
      _ ≤ X := hk
  have hlog_le : Real.log ((2 : ℝ) ^ k) ≤ Real.log X := Real.log_le_log hpow_pos h2k_le
  rw [Real.log_pow] at hlog_le
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) k]

/-! ### Section 3: Explicit Bombieri–Vinogradov Parameter Balancing (`B = A + L + 1`) -/

/-- For every `x ≥ 3`, `1 < log x` since `exp 1 < 3 ≤ x`. -/
theorem one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith : 0 < x)]
  exact lt_of_lt_of_le Real.exp_one_lt_three hx

/-- Elementary fractional-power majorant: for `x > 0` and `K ≥ 1`,
`log x ≤ (2 * K) * x ^ (1 / (2 * K))`. -/
theorem log_le_two_mul_rpow_inv {x : ℝ} (hx : 0 < x) {K : ℕ} (hK : 1 ≤ K) :
    Real.log x ≤ (2 * (K : ℝ)) * x ^ (1 / (2 * (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set r : ℝ := 1 / (2 * (K : ℝ))
  have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx r)
  rw [Real.log_rpow hx r] at hsub
  have hr_le : r * Real.log x ≤ x ^ r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 2 * (K : ℝ))
  have hcancel : 2 * (K : ℝ) * (r * Real.log x) = Real.log x := by
    dsimp only [r]
    field_simp [hK_pos.ne']
  linarith

/-- Explicit integer-power polylogarithmic bound: for `x ≥ 1` and `K ≥ 1`,
`(log x)^K ≤ (2 * K)^K * √x`. -/
theorem pow_log_le_mul_sqrt {x : ℝ} (hx : 1 ≤ x) {K : ℕ} (hK : 1 ≤ K) :
    Real.log x ^ K ≤ (2 * (K : ℝ)) ^ K * Real.sqrt x := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow := pow_le_pow_left₀ (Real.log_nonneg hx) (log_le_two_mul_rpow_inv hx_pos hK) K
  rw [mul_pow] at hpow
  have hK_ne : (K : ℝ) ≠ 0 := (by exact_mod_cast hK : (0 : ℝ) < (K : ℝ)).ne'
  have hrpow_K : (x ^ (1 / (2 * (K : ℝ)))) ^ K = Real.sqrt x := by
    rw [← Real.rpow_natCast (x ^ (1 / (2 * (K : ℝ)))) K, ← Real.rpow_mul hx_pos.le]
    have hexp : 1 / (2 * (K : ℝ)) * (K : ℝ) = 1 / 2 := by field_simp [hK_ne]
    rw [hexp, ← Real.sqrt_eq_rpow]
  rwa [hrpow_K] at hpow

/-- Explicit closed-form constant `(2 * max 1 ⌈p⌉₊) ^ (max 1 ⌈p⌉₊)` majorizing `(log x)^p / √x`
uniformly across all `x ≥ 3`. -/
noncomputable def polylogSqrtConst (p : ℝ) : ℝ :=
  (2 * ((max 1 ⌈p⌉₊ : ℕ) : ℝ)) ^ max 1 ⌈p⌉₊

/-- Definitional unfolding of `polylogSqrtConst`. -/
theorem polylogSqrtConst_def (p : ℝ) :
    polylogSqrtConst p = (2 * ((max 1 ⌈p⌉₊ : ℕ) : ℝ)) ^ max 1 ⌈p⌉₊ := rfl

/-- `polylogSqrtConst p` is strictly positive for every `p : ℝ`. -/
theorem polylogSqrtConst_pos (p : ℝ) : 0 < polylogSqrtConst p := by
  rw [polylogSqrtConst_def]
  have hmR : (0 : ℝ) < ((max 1 ⌈p⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 ⌈p⌉₊
  positivity

/-- `1 ≤ polylogSqrtConst p` for every `p : ℝ`. -/
theorem one_le_polylogSqrtConst (p : ℝ) : 1 ≤ polylogSqrtConst p := by
  rw [polylogSqrtConst_def]
  have hmR : (1 : ℝ) ≤ ((max 1 ⌈p⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 ⌈p⌉₊
  exact one_le_pow₀ (by linarith)

/-- Uniform explicit domination `(log x)^p ≤ polylogSqrtConst p * √x` for all `x ≥ 3`. -/
theorem rpow_log_le_polylogSqrtConst_mul_sqrt {x : ℝ} (hx : 3 ≤ x) (p : ℝ) :
    Real.log x ^ p ≤ polylogSqrtConst p * Real.sqrt x := by
  set K : ℕ := max 1 ⌈p⌉₊
  have hpK : p ≤ (K : ℝ) := le_trans (Nat.le_ceil p) (by exact_mod_cast le_max_right 1 ⌈p⌉₊)
  have hmono := Real.rpow_le_rpow_of_exponent_le (one_lt_log_of_three_le hx).le hpK
  rw [Real.rpow_natCast] at hmono
  exact le_trans hmono (pow_log_le_mul_sqrt (by linarith) (le_max_left 1 ⌈p⌉₊))

/-- Explicit Bombieri–Vinogradov exponent law `B(A, L) = A + L + 1` (Davenport Ch. 28, §5). -/
def bvExponent (A L : ℝ) : ℝ := A + L + 1

/-- Definitional unfolding of `bvExponent`. -/
theorem bvExponent_def (A L : ℝ) : bvExponent A L = A + L + 1 := rfl

/-- At `A = 0, L = 0`, `bvExponent 0 0 = 1`. -/
@[simp] theorem bvExponent_zero_zero : bvExponent 0 0 = 1 := by norm_num [bvExponent_def]

/-- Whenever `A ≥ 0` and `L ≥ 0`, `1 ≤ bvExponent A L`. -/
theorem one_le_bvExponent {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) : 1 ≤ bvExponent A L := by
  rw [bvExponent_def]
  linarith [add_nonneg hA hL]

/-- Small-conductor Siegel–Walfisz cutoff `Q₀(x; A, L) = (log x)^{A + L + 1}`. -/
noncomputable def bvConductorCutoff (x A L : ℝ) : ℝ := Real.log x ^ (A + L + 1)

/-- Definitional unfolding of `bvConductorCutoff`. -/
theorem bvConductorCutoff_def (x A L : ℝ) :
    bvConductorCutoff x A L = Real.log x ^ (A + L + 1) := rfl

/-- At `x = exp 1`, `bvConductorCutoff (exp 1) A L = 1`. -/
@[simp] theorem bvConductorCutoff_exp_one (A L : ℝ) : bvConductorCutoff (Real.exp 1) A L = 1 := by
  rw [bvConductorCutoff_def, Real.log_exp, Real.one_rpow]

/-- Vaughan bilinear partition cutoff `U(x; A, L) = V(x; A, L) = (log x)^{2A + 2L + 2}`. -/
noncomputable def bvScaleCutoff (x A L : ℝ) : ℝ := Real.log x ^ (2 * A + 2 * L + 2)

/-- Definitional unfolding of `bvScaleCutoff`. -/
theorem bvScaleCutoff_def (x A L : ℝ) :
    bvScaleCutoff x A L = Real.log x ^ (2 * A + 2 * L + 2) := rfl

/-- At `x = exp 1`, `bvScaleCutoff (exp 1) A L = 1`. -/
@[simp] theorem bvScaleCutoff_exp_one (A L : ℝ) : bvScaleCutoff (Real.exp 1) A L = 1 := by
  rw [bvScaleCutoff_def, Real.log_exp, Real.one_rpow]

/-- Exact square-root coupling: for `x ≥ 3`, `√(bvScaleCutoff x A L) = bvConductorCutoff x A L`. -/
theorem sqrt_bvScaleCutoff_eq {x : ℝ} (hx : 3 ≤ x) (A L : ℝ) :
    Real.sqrt (bvScaleCutoff x A L) = bvConductorCutoff x A L := by
  rw [bvScaleCutoff_def, bvConductorCutoff_def]
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  rw [show 2 * A + 2 * L + 2 = (A + L + 1) * 2 by ring, Real.rpow_mul hlog_pos.le, Real.rpow_two]
  exact Real.sqrt_sq (Real.rpow_pos_of_pos hlog_pos (A + L + 1)).le

/-- Medium/large-conductor Type II bilinear dispersion envelope weighted by `(log x)^L`. -/
noncomputable def typeIIEnvelope (x Q Q₀ U V L : ℝ) : ℝ :=
  Real.log x ^ L *
    (2 * (x / Q₀) + Real.log x * (x / Real.sqrt U + x / Real.sqrt V) + 2 * Q * Real.sqrt x)

/-- Definitional unfolding of `typeIIEnvelope`. -/
theorem typeIIEnvelope_def (x Q Q₀ U V L : ℝ) :
    typeIIEnvelope x Q Q₀ U V L = Real.log x ^ L *
      (2 * (x / Q₀) + Real.log x * (x / Real.sqrt U + x / Real.sqrt V) + 2 * Q * Real.sqrt x) :=
  rfl

/-- Type I Vaughan remainder envelope `Q * U * V * (log x)^2` summed across `q ≤ Q`. -/
noncomputable def typeIRemainderEnvelope (x Q U V : ℝ) : ℝ := Q * U * V * Real.log x ^ 2

/-- Definitional unfolding of `typeIRemainderEnvelope`. -/
theorem typeIRemainderEnvelope_def (x Q U V : ℝ) :
    typeIRemainderEnvelope x Q U V = Q * U * V * Real.log x ^ 2 := rfl

/-- At `Q = 0`, `typeIRemainderEnvelope` vanishes. -/
@[simp] theorem typeIRemainderEnvelope_zero_Q (x U V : ℝ) :
    typeIRemainderEnvelope x 0 U V = 0 := by simp [typeIRemainderEnvelope_def]

/-- Piecewise global Bombieri–Vinogradov assembly majorant combining the Vaughan Type II + Type I
envelope on `U * V * Q ≤ x` with the trivial bound `x * (log x)^2` on `x < U * V * Q`. -/
noncomputable def bvPiecewiseAssembly (x Q A L : ℝ) : ℝ :=
  if bvScaleCutoff x A L * bvScaleCutoff x A L * Q ≤ x then
    typeIIEnvelope x Q (bvConductorCutoff x A L)
        (bvScaleCutoff x A L) (bvScaleCutoff x A L) L +
      typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L)
  else
    x * Real.log x ^ 2

/-- Definitional unfolding of `bvPiecewiseAssembly`. -/
theorem bvPiecewiseAssembly_def (x Q A L : ℝ) :
    bvPiecewiseAssembly x Q A L =
      if bvScaleCutoff x A L * bvScaleCutoff x A L * Q ≤ x then
        typeIIEnvelope x Q (bvConductorCutoff x A L)
            (bvScaleCutoff x A L) (bvScaleCutoff x A L) L +
          typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L)
      else x * Real.log x ^ 2 := rfl

private lemma rpow_mul_div_rpow_add {y z a b : ℝ} (hy : 0 < y) :
    y ^ a * (z / y ^ (a + b)) = z / y ^ b := by
  rw [Real.rpow_add hy a b]
  field_simp [(Real.rpow_pos_of_pos hy a).ne']

/-- **Type II Parameter-Balancing Bound**: at `Q₀ = bvConductorCutoff x A L`,
`U = V = bvScaleCutoff x A L`, and `B = bvExponent A L = A + L + 1`, for all `x ≥ 3` and
`Q ≤ √x / (log x)^B`, `typeIIEnvelope x Q Q₀ U U L ≤ 6 * x / (log x)^A`. -/
theorem typeIIEnvelope_at_bvParams_le {x Q A L : ℝ}
    (hx : 3 ≤ x) (hQ : Q ≤ Real.sqrt x / Real.log x ^ bvExponent A L) :
    typeIIEnvelope x Q (bvConductorCutoff x A L)
        (bvScaleCutoff x A L) (bvScaleCutoff x A L) L ≤ 6 * x / Real.log x ^ A := by
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one hlog1
  have hlogL_pos : 0 < Real.log x ^ L := Real.rpow_pos_of_pos hlog_pos L
  rw [typeIIEnvelope_def, sqrt_bvScaleCutoff_eq hx A L, bvConductorCutoff_def]
  have hdiv_step : 2 * x / Real.log x ^ (A + 1) ≤ 2 * x / Real.log x ^ A :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlog_pos A)
      (Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith))
  have hexp1 : A + L + 1 = L + (A + 1) := by ring
  have ht1 : Real.log x ^ L * (2 * (x / Real.log x ^ (A + L + 1))) ≤
      2 * x / Real.log x ^ A := by
    have heq : Real.log x ^ L * (2 * (x / Real.log x ^ (A + L + 1))) =
        2 * x / Real.log x ^ (A + 1) := by
      calc
        Real.log x ^ L * (2 * (x / Real.log x ^ (A + L + 1)))
            = Real.log x ^ L * ((2 * x) / Real.log x ^ (L + (A + 1))) := by
                rw [hexp1]
                ring
        _ = 2 * x / Real.log x ^ (A + 1) := rpow_mul_div_rpow_add hlog_pos
    linarith
  have ht2 : Real.log x ^ L *
      (Real.log x * (x / Real.log x ^ (A + L + 1) + x / Real.log x ^ (A + L + 1))) =
      2 * x / Real.log x ^ A := by
    have hexp2 : A + L + 1 = (L + 1) + A := by ring
    calc
      Real.log x ^ L *
          (Real.log x * (x / Real.log x ^ (A + L + 1) + x / Real.log x ^ (A + L + 1)))
          = (Real.log x ^ L * Real.log x) * (2 * x / Real.log x ^ ((L + 1) + A)) := by
              rw [hexp2]
              ring
      _ = 2 * x / Real.log x ^ A := by
          rw [← Real.rpow_add_one hlog_pos.ne' L]
          exact rpow_mul_div_rpow_add hlog_pos
  have ht3 : Real.log x ^ L * (2 * Q * Real.sqrt x) ≤ 2 * x / Real.log x ^ A := by
    have hQ_step : 2 * Q * Real.sqrt x ≤
        2 * (Real.sqrt x / Real.log x ^ bvExponent A L) * Real.sqrt x := by
      nlinarith [Real.sqrt_nonneg x]
    have hsq_eq : 2 * (Real.sqrt x / Real.log x ^ bvExponent A L) * Real.sqrt x =
        2 * x / Real.log x ^ (A + L + 1) := by
      rw [bvExponent_def]
      calc
        2 * (Real.sqrt x / Real.log x ^ (A + L + 1)) * Real.sqrt x
            = 2 * (Real.sqrt x * Real.sqrt x) / Real.log x ^ (A + L + 1) := by ring
        _ = 2 * x / Real.log x ^ (A + L + 1) := by rw [Real.mul_self_sqrt hx_pos.le]
    have hmul_L := mul_le_mul_of_nonneg_left (by linarith :
        2 * Q * Real.sqrt x ≤ 2 * x / Real.log x ^ (A + L + 1)) hlogL_pos.le
    have hcancel_L : Real.log x ^ L * (2 * x / Real.log x ^ (A + L + 1)) =
        2 * x / Real.log x ^ (A + 1) := by
      rw [hexp1]
      exact rpow_mul_div_rpow_add hlog_pos
    linarith
  have hdist : Real.log x ^ L *
      (2 * (x / Real.log x ^ (A + L + 1)) +
        Real.log x * (x / Real.log x ^ (A + L + 1) + x / Real.log x ^ (A + L + 1)) +
        2 * Q * Real.sqrt x) =
      Real.log x ^ L * (2 * (x / Real.log x ^ (A + L + 1))) +
        Real.log x ^ L *
          (Real.log x * (x / Real.log x ^ (A + L + 1) + x / Real.log x ^ (A + L + 1))) +
        Real.log x ^ L * (2 * Q * Real.sqrt x) := by ring
  have hsum6 : 2 * x / Real.log x ^ A + 2 * x / Real.log x ^ A + 2 * x / Real.log x ^ A =
      6 * x / Real.log x ^ A := by ring
  linarith

/-- **Type I Remainder Parameter-Balancing Bound**: for `x ≥ 3` and `Q ≤ √x / (log x)^B`,
`typeIRemainderEnvelope x Q U U ≤ polylogSqrtConst (4 * A + 3 * L + 5) * x / (log x)^A`. -/
theorem typeIRemainderEnvelope_at_bvParams_le {x Q A L : ℝ}
    (hx : 3 ≤ x) (hQ : Q ≤ Real.sqrt x / Real.log x ^ bvExponent A L) :
    typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L) ≤
      polylogSqrtConst (4 * A + 3 * L + 5) * x / Real.log x ^ A := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  rw [typeIRemainderEnvelope_def, bvScaleCutoff_def]
  rw [bvExponent_def] at hQ
  set U : ℝ := Real.log x ^ (2 * A + 2 * L + 2)
  have hU_pos : 0 < U := Real.rpow_pos_of_pos hlog_pos _
  have hstep1 : Q * U * U * Real.log x ^ 2 ≤
      (Real.sqrt x / Real.log x ^ (A + L + 1)) * (U * U * Real.log x ^ 2) := by
    linarith [mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ U * U * Real.log x ^ 2)]
  have hlog_combine : U * U * Real.log x ^ 2 = Real.log x ^ (4 * A + 4 * L + 6) := by
    dsimp only [U]
    rw [← Real.rpow_two (Real.log x), ← Real.rpow_add hlog_pos, ← Real.rpow_add hlog_pos]
    congr 1
    ring
  have hexp_split : Real.log x ^ (4 * A + 4 * L + 6) =
      Real.log x ^ (A + L + 1) * Real.log x ^ (4 * A + 3 * L + 5) / Real.log x ^ A := by
    have hlogA_ne : Real.log x ^ A ≠ 0 := (Real.rpow_pos_of_pos hlog_pos A).ne'
    rw [← Real.rpow_add hlog_pos (A + L + 1) (4 * A + 3 * L + 5),
      show (A + L + 1) + (4 * A + 3 * L + 5) = (4 * A + 4 * L + 6) + A by ring,
      Real.rpow_add hlog_pos (4 * A + 4 * L + 6) A]
    field_simp [hlogA_ne]
  have halg : (Real.sqrt x / Real.log x ^ (A + L + 1)) * (U * U * Real.log x ^ 2) =
      Real.sqrt x * Real.log x ^ (4 * A + 3 * L + 5) / Real.log x ^ A := by
    rw [hlog_combine, hexp_split]
    field_simp [(Real.rpow_pos_of_pos hlog_pos (A + L + 1)).ne']
  have hnum : Real.sqrt x * Real.log x ^ (4 * A + 3 * L + 5) ≤
      polylogSqrtConst (4 * A + 3 * L + 5) * x := by
    calc
      Real.sqrt x * Real.log x ^ (4 * A + 3 * L + 5)
          ≤ Real.sqrt x * (polylogSqrtConst (4 * A + 3 * L + 5) * Real.sqrt x) :=
            mul_le_mul_of_nonneg_left
              (rpow_log_le_polylogSqrtConst_mul_sqrt hx (4 * A + 3 * L + 5)) (Real.sqrt_nonneg x)
      _ = polylogSqrtConst (4 * A + 3 * L + 5) * x := by
            rw [mul_left_comm, Real.mul_self_sqrt hx_pos.le]
  linarith [div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hlog_pos A).le]

/-- **Compact Small-`x` Regime Trivial Progression Bound**: for `A ≥ 0`, `x ≥ 3`,
`Q ≤ √x / (log x)^B`, and `x ≤ U^2 * Q`, `log x ≤ polylogSqrtConst (3 * A + 3 * L + 4)` and
`x * (log x)^2 ≤ polylogSqrtConst (3 * A + 3 * L + 4) ^ (A + 2) * x / (log x)^A`. -/
theorem small_x_trivial_progression_le {x Q A L : ℝ}
    (hA : 0 ≤ A) (hx : 3 ≤ x)
    (hQ : Q ≤ Real.sqrt x / Real.log x ^ bvExponent A L)
    (hsmall : x ≤ bvScaleCutoff x A L * bvScaleCutoff x A L * Q) :
    Real.log x ≤ polylogSqrtConst (3 * A + 3 * L + 4) ∧
      x * Real.log x ^ 2 ≤
        polylogSqrtConst (3 * A + 3 * L + 4) ^ (A + 2) * x / Real.log x ^ A := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  set U : ℝ := bvScaleCutoff x A L
  have hUU_pos : 0 < U * U := by
    dsimp only [U]
    rw [bvScaleCutoff_def]
    positivity
  have hx_upper := le_trans hsmall (mul_le_mul_of_nonneg_left hQ hUU_pos.le)
  have hUU_div : U * U * (Real.sqrt x / Real.log x ^ bvExponent A L) =
      Real.sqrt x * Real.log x ^ (3 * A + 3 * L + 3) := by
    dsimp only [U]
    rw [bvScaleCutoff_def, bvExponent_def, ← Real.rpow_add hlog_pos,
      show 2 * A + 2 * L + 2 + (2 * A + 2 * L + 2) = (A + L + 1) + (3 * A + 3 * L + 3) by ring,
      Real.rpow_add hlog_pos]
    field_simp [(Real.rpow_pos_of_pos hlog_pos (A + L + 1)).ne']
  rw [hUU_div] at hx_upper
  have hsqrt_le : Real.sqrt x ≤ Real.log x ^ (3 * A + 3 * L + 3) :=
    le_of_mul_le_mul_left ((Real.mul_self_sqrt hx_pos.le).trans_le hx_upper)
      (Real.sqrt_pos.mpr hx_pos)
  set M : ℝ := polylogSqrtConst (3 * A + 3 * L + 4)
  have hlog_step : Real.log x ^ (3 * A + 3 * L + 3) * Real.log x ≤
      M * Real.log x ^ (3 * A + 3 * L + 3) := by
    calc
      Real.log x ^ (3 * A + 3 * L + 3) * Real.log x
          = Real.log x ^ (3 * A + 3 * L + 4) := by
              rw [show 3 * A + 3 * L + 4 = (3 * A + 3 * L + 3) + 1 by ring,
                Real.rpow_add_one hlog_pos.ne']
      _ ≤ M * Real.sqrt x := rpow_log_le_polylogSqrtConst_mul_sqrt hx (3 * A + 3 * L + 4)
      _ ≤ M * Real.log x ^ (3 * A + 3 * L + 3) :=
          mul_le_mul_of_nonneg_left hsqrt_le (polylogSqrtConst_pos _).le
  have hlog_le_M : Real.log x ≤ M :=
    le_of_mul_le_mul_right (by linarith :
      Real.log x * Real.log x ^ (3 * A + 3 * L + 3) ≤ M * Real.log x ^ (3 * A + 3 * L + 3))
      (Real.rpow_pos_of_pos hlog_pos _)
  refine ⟨hlog_le_M, ?_⟩
  have hlogA2 := Real.rpow_le_rpow hlog_pos.le hlog_le_M (by linarith : 0 ≤ A + 2)
  have hident : x * Real.log x ^ 2 = x * Real.log x ^ (A + 2) / Real.log x ^ A := by
    rw [Real.rpow_add hlog_pos A 2, Real.rpow_ofNat]
    field_simp [(Real.rpow_pos_of_pos hlog_pos A).ne']
  rw [hident]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_le_mul_of_nonneg_left hlogA2 hx_pos.le])
    (Real.rpow_pos_of_pos hlog_pos A).le

/-- **Complete Bombieri–Vinogradov Parameter-Optimization Theorem** (Davenport Ch. 28, §5):
for every `A ≥ 0` and `L ≥ 0`, setting `B = bvExponent A L = A + L + 1`, there exist explicit
constants `C, C' > 0` with `1 ≤ B` such that for all `x ≥ 3` and `0 < Q ≤ √x / (log x)^B`, both
the Type II and Type I envelopes and the global piecewise assembly are `O(x / (log x)^A)`. -/
theorem bombieriVinogradov_parameter_optimization {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ 1 ≤ bvExponent A L ∧
      ∀ {x Q : ℝ}, 3 ≤ x → 0 < Q → Q ≤ Real.sqrt x / Real.log x ^ bvExponent A L →
        0 < typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L) ∧
        Q < Real.sqrt x ∧
        typeIIEnvelope x Q (bvConductorCutoff x A L)
            (bvScaleCutoff x A L) (bvScaleCutoff x A L) L ≤
          C * x / Real.log x ^ A ∧
        typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L) ≤
          C' * x / Real.log x ^ A ∧
        bvPiecewiseAssembly x Q A L ≤ C * x / Real.log x ^ A := by
  set C' : ℝ := polylogSqrtConst (4 * A + 3 * L + 5)
  set C_small : ℝ := polylogSqrtConst (3 * A + 3 * L + 4) ^ (A + 2)
  set C : ℝ := max (6 + C') C_small
  have hC'_pos : 0 < C' := polylogSqrtConst_pos _
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith : 0 < 6 + C') (le_max_left _ _)
  have hB1 : 1 ≤ bvExponent A L := one_le_bvExponent hA hL
  refine ⟨C, C', hC_pos, hC'_pos, hB1, ?_⟩
  intro x Q hx hQ0 hQ
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one hlog1
  have hlogA_pos : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hT1_pos : 0 < typeIRemainderEnvelope x Q (bvScaleCutoff x A L) (bvScaleCutoff x A L) := by
    rw [typeIRemainderEnvelope_def, bvScaleCutoff_def]
    have hU_pos : 0 < Real.log x ^ (2 * A + 2 * L + 2) := Real.rpow_pos_of_pos hlog_pos _
    positivity
  have hQ_lt_sqrt : Q < Real.sqrt x :=
    lt_of_le_of_lt hQ (div_lt_self (Real.sqrt_pos.mpr hx_pos)
      (Real.one_lt_rpow hlog1 (lt_of_lt_of_le zero_lt_one hB1)))
  have hT2_base := typeIIEnvelope_at_bvParams_le hx hQ
  have hT1 := typeIRemainderEnvelope_at_bvParams_le hx hQ
  have h6_le_C : 6 ≤ C := by linarith [le_max_left (6 + C') C_small]
  have hT2 := le_trans hT2_base (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h6_le_C hx_pos.le) hlogA_pos.le)
  have hpiece : bvPiecewiseAssembly x Q A L ≤ C * x / Real.log x ^ A := by
    rw [bvPiecewiseAssembly_def]
    split_ifs with hreg
    · have heq : 6 * x / Real.log x ^ A + C' * x / Real.log x ^ A =
          (6 + C') * x / Real.log x ^ A := by ring
      have hadd : 6 * x / Real.log x ^ A + C' * x / Real.log x ^ A ≤ C * x / Real.log x ^ A := by
        rw [heq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) hlogA_pos.le
      linarith
    · exact le_trans (small_x_trivial_progression_le hA hx hQ (le_of_not_ge hreg)).2
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le) hlogA_pos.le)
  exact ⟨hT1_pos, hQ_lt_sqrt, hT2, hT1, hpiece⟩

/-! ### Section 4: Cauchy–Schwarz & $L^1$–$L^\infty$ Bridge to Barban–Davenport–Halberstam -/

/-- Weighted Barban–Davenport–Halberstam modulus variance `∑_{1 ≤ q ≤ Q} φ(q) * (maxError q)^2`. -/
def weightedModulusVariance (maxError : ℕ → ℝ) (Q : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ^ 2

/-- Definitional unfolding of `weightedModulusVariance`. -/
theorem weightedModulusVariance_def (maxError : ℕ → ℝ) (Q : ℕ) :
    weightedModulusVariance maxError Q =
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ^ 2 := rfl

/-- At modulus bound `Q = 0`, `weightedModulusVariance` vanishes. -/
@[simp] theorem weightedModulusVariance_zero (maxError : ℕ → ℝ) :
    weightedModulusVariance maxError 0 = 0 := by simp [weightedModulusVariance_def]

/-- `weightedModulusVariance` is always nonnegative. -/
theorem weightedModulusVariance_nonneg (maxError : ℕ → ℝ) (Q : ℕ) :
    0 ≤ weightedModulusVariance maxError Q :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma weightedModulusVariance_le_of_pointwise {maxError : ℕ → ℝ} {Q : ℕ} {x C A : ℝ}
    (hx : 3 ≤ x) (hnonneg : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ maxError q)
    (hpt : ∀ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ≤ 2 * x * Real.log x)
    (hl1 : ∑ q ∈ Finset.Icc 1 Q, maxError q ≤ C * x / Real.log x ^ A) :
    weightedModulusVariance maxError Q ≤ (2 * C) * x ^ 2 / Real.log x ^ (A - 1) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  rw [weightedModulusVariance_def]
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      (q.totient : ℝ) * maxError q ^ 2 ≤ (2 * x * Real.log x) * maxError q := fun q hq ↦ by
    calc
      (q.totient : ℝ) * maxError q ^ 2 = ((q.totient : ℝ) * maxError q) * maxError q := by ring
      _ ≤ (2 * x * Real.log x) * maxError q :=
          mul_le_mul_of_nonneg_right (hpt q hq) (hnonneg q hq)
  have hsum_le : ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ^ 2 ≤
      (2 * x * Real.log x) * (C * x / Real.log x ^ A) := by
    calc
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 Q, (2 * x * Real.log x) * maxError q := Finset.sum_le_sum hterm
      _ = (2 * x * Real.log x) * ∑ q ∈ Finset.Icc 1 Q, maxError q := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * x * Real.log x) * (C * x / Real.log x ^ A) :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
  have hexp_eq : (2 * x * Real.log x) * (C * x / Real.log x ^ A) =
      (2 * C) * x ^ 2 / Real.log x ^ (A - 1) := by
    have hA_split : Real.log x ^ A = Real.log x ^ (A - 1) * Real.log x := by
      have ha : A = (A - 1) + 1 := by ring
      conv_lhs => rw [ha]
      exact Real.rpow_add_one hlog_pos.ne' (A - 1)
    rw [hA_split]
    field_simp [hlog_pos.ne', (Real.rpow_pos_of_pos hlog_pos (A - 1)).ne']
  linarith

/-- Pointwise modulus-weighted upper bound: for `1 ≤ q ≤ Q`, `x ≥ 3`, `(Q : ℝ) ≤ x`, and
`maxError q ≤ x / φ(q) + log x`, we have `φ(q) * maxError q ≤ 2 * x * log x`. -/
theorem totient_mul_maxError_le {maxError : ℕ → ℝ} {q Q : ℕ} {x : ℝ}
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q) (hx : 3 ≤ x) (hQx : (Q : ℝ) ≤ x)
    (herr : maxError q ≤ x / (q.totient : ℝ) + Real.log x) :
    (q.totient : ℝ) * maxError q ≤ 2 * x * Real.log x := by
  have hphiR_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (lt_of_lt_of_le zero_lt_one hq1)
  have hphi_le_x : (q.totient : ℝ) ≤ x :=
    le_trans (by exact_mod_cast le_trans (Nat.totient_le q) hqQ) hQx
  have hlog1 : 1 ≤ Real.log x := (one_lt_log_of_three_le hx).le
  have hmul := mul_le_mul_of_nonneg_left herr hphiR_pos.le
  have hexpand : (q.totient : ℝ) * (x / (q.totient : ℝ) + Real.log x) =
      x + (q.totient : ℝ) * Real.log x := by field_simp [hphiR_pos.ne']
  have hx_le_xlog : x ≤ x * Real.log x := le_mul_of_one_le_right (by linarith) hlog1
  have hphi_log : (q.totient : ℝ) * Real.log x ≤ x * Real.log x :=
    mul_le_mul_of_nonneg_right hphi_le_x (le_trans zero_le_one hlog1)
  linarith

/-- **$L^1$–$L^\infty$ Bridge to Barban–Davenport–Halberstam Weighted $L^2$ Variance**:
whenever `x ≥ 3`, `(Q : ℝ) ≤ x`, `0 ≤ maxError q ≤ x / φ(q) + log x` for `1 ≤ q ≤ Q`, and
`∑_{1 ≤ q ≤ Q} maxError q ≤ C * x / (log x)^A`, we have
`weightedModulusVariance maxError Q ≤ (2 * C) * x^2 / (log x)^{A - 1}`. -/
theorem bdh_variance_le_of_l1_dispersion {maxError : ℕ → ℝ} {Q : ℕ} {x C A : ℝ}
    (hx : 3 ≤ x) (hQx : (Q : ℝ) ≤ x)
    (hnonneg : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ maxError q)
    (herr : ∀ q ∈ Finset.Icc 1 Q, maxError q ≤ x / (q.totient : ℝ) + Real.log x)
    (hl1 : ∑ q ∈ Finset.Icc 1 Q, maxError q ≤ C * x / Real.log x ^ A) :
    weightedModulusVariance maxError Q ≤ (2 * C) * x ^ 2 / Real.log x ^ (A - 1) := by
  refine weightedModulusVariance_le_of_pointwise hx hnonneg (fun q hq ↦ ?_) hl1
  have hm := Finset.mem_Icc.mp hq
  exact totient_mul_maxError_le hm.1 hm.2 hx hQx (herr q hq)

/-- Companion weighted $L^2$ variance bound under `maxError q ≤ (x / φ(q) + 1) * log x` across
`(Q : ℝ) ≤ √x` (`x ≥ 3`). -/
theorem bdh_variance_le_of_chebyshev_bound {maxError : ℕ → ℝ} {Q : ℕ} {x C A : ℝ}
    (hx : 3 ≤ x) (hQsqrt : (Q : ℝ) ≤ Real.sqrt x)
    (hnonneg : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ maxError q)
    (herr : ∀ q ∈ Finset.Icc 1 Q, maxError q ≤ (x / (q.totient : ℝ) + 1) * Real.log x)
    (hl1 : ∑ q ∈ Finset.Icc 1 Q, maxError q ≤ C * x / Real.log x ^ A) :
    weightedModulusVariance maxError Q ≤ (2 * C) * x ^ 2 / Real.log x ^ (A - 1) := by
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hQx : (Q : ℝ) ≤ x := le_trans hQsqrt hsqrt_le_x
  have hlog_pos : 0 < Real.log x := lt_trans zero_lt_one (one_lt_log_of_three_le hx)
  refine weightedModulusVariance_le_of_pointwise hx hnonneg (fun q hq ↦ ?_) hl1
  have hm := Finset.mem_Icc.mp hq
  have hphiR_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (lt_of_lt_of_le zero_lt_one hm.1)
  have hphi_le_x : (q.totient : ℝ) ≤ x :=
    le_trans (by exact_mod_cast le_trans (Nat.totient_le q) hm.2) hQx
  have hmul := mul_le_mul_of_nonneg_left (herr q hq) hphiR_pos.le
  have hexpand : (q.totient : ℝ) * ((x / (q.totient : ℝ) + 1) * Real.log x) =
      (x + (q.totient : ℝ)) * Real.log x := by field_simp [hphiR_pos.ne']
  linarith [mul_le_mul_of_nonneg_right (by linarith : x + (q.totient : ℝ) ≤ 2 * x) hlog_pos.le]

/-- **Dual Cauchy–Schwarz Bridge ($L^2$ Variance $\implies$ $L^1$ Dispersion)**:
`(∑_{1 ≤ q ≤ Q} maxError q)^2 ≤ (∑_{1 ≤ q ≤ Q} 1 / φ(q)) * weightedModulusVariance maxError Q`. -/
theorem l1_dispersion_sq_le_totient_harmonic_mul_bdh_variance (maxError : ℕ → ℝ) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, maxError q) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ)) * weightedModulusVariance maxError Q := by
  rw [weightedModulusVariance_def]
  set f : ℕ → ℝ := fun q ↦ 1 / Real.sqrt (q.totient : ℝ)
  set g : ℕ → ℝ := fun q ↦ Real.sqrt (q.totient : ℝ) * maxError q
  have hlhs : (∑ q ∈ Finset.Icc 1 Q, maxError q) = ∑ q ∈ Finset.Icc 1 Q, f q * g q := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hq).1)
    have hsqrt_ne : Real.sqrt (q.totient : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
    dsimp only [f, g]
    field_simp [hsqrt_ne]
  have hf_sq : (∑ q ∈ Finset.Icc 1 Q, f q ^ 2) = ∑ q ∈ Finset.Icc 1 Q, 1 / (q.totient : ℝ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [f]
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg q.totient)]
  have hg_sq : (∑ q ∈ Finset.Icc 1 Q, g q ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) * maxError q ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q.totient)]
  rw [hlhs, ← hf_sq, ← hg_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q) f g

/-- Chebyshev's prime-power progression sum `ψ(N; q, a) = ∑_{1 ≤ n ≤ N, n ≡ a (mod q)} Λ(n)`. -/
noncomputable def chebyshevPsiProg (N q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n

/-- Definitional unfolding of `chebyshevPsiProg`. -/
theorem chebyshevPsiProg_def (N q a : ℕ) :
    chebyshevPsiProg N q a =
      ∑ n ∈ Finset.Icc 1 N with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n := rfl

/-- At `N = 0`, `chebyshevPsiProg 0 q a = 0`. -/
@[simp] theorem chebyshevPsiProg_zero_left (q a : ℕ) : chebyshevPsiProg 0 q a = 0 := by
  simp [chebyshevPsiProg_def]

/-- `chebyshevPsiProg N q a` is always nonnegative. -/
theorem chebyshevPsiProg_nonneg (N q a : ℕ) : 0 ≤ chebyshevPsiProg N q a :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

private lemma card_Icc_modEq_le (N q a : ℕ) :
    (#{n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : ℕ) ≤ N / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | _hq_pos
  · have hsub : ({n ∈ Finset.Icc 1 N | n ≡ a [MOD 0]} : Finset ℕ) ⊆ {a} := fun n hn ↦ by
      have hmod : n % 0 = a % 0 := (Finset.mem_filter.mp hn).2
      rw [Nat.mod_zero, Nat.mod_zero] at hmod
      exact Finset.mem_singleton.mpr hmod
    exact le_trans (Finset.card_le_card hsub) (by simp)
  · set S : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ n ≡ a [MOD q])
    have hmaps : ∀ n ∈ S, n / q ∈ Finset.range (N / q + 1) := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2))
    have hinj : Set.InjOn (fun n : ℕ ↦ n / q) (S : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      have hdiv' : n₁ / q = n₂ / q := hdiv
      have hm₁ : n₁ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      have hm₂ : n₂ % q = a % q := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      have hmod : n₁ % q = n₂ % q := hm₁.trans hm₂.symm
      calc
        n₁ = q * (n₁ / q) + n₁ % q := (Nat.div_add_mod n₁ q).symm
        _ = q * (n₂ / q) + n₂ % q := by rw [hdiv', hmod]
        _ = n₂ := Nat.div_add_mod n₂ q
    simpa only [Finset.card_range] using
      Finset.card_le_card_of_injOn (fun n : ℕ ↦ n / q) hmaps hinj

/-- **Elementary Chebyshev Progression Upper Bound**: for all `N ≥ 1` and `q, a : ℕ`,
`ψ(N; q, a) ≤ ((N : ℝ) / q + 1) * log N`. -/
theorem chebyshevPsiProg_le_elementary {N : ℕ} (hN : 1 ≤ N) (q a : ℕ) :
    chebyshevPsiProg N q a ≤ ((N : ℝ) / (q : ℝ) + 1) * Real.log (N : ℝ) := by
  rw [chebyshevPsiProg_def]
  have hpt : ∀ n ∈ ({n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : Finset ℕ),
      ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := fun n hn ↦ by
    have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_Icc.1
    exact le_trans ArithmeticFunction.vonMangoldt_le_log
      (Real.log_le_log hn_pos (by exact_mod_cast hn_Icc.2))
  have hsum_le : (∑ n ∈ Finset.Icc 1 N with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n) ≤
      (#{n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : ℝ) * Real.log (N : ℝ) := by
    calc
      (∑ n ∈ Finset.Icc 1 N with n ≡ a [MOD q], ArithmeticFunction.vonMangoldt n)
          ≤ ∑ _n ∈ ({n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : Finset ℕ), Real.log (N : ℝ) :=
            Finset.sum_le_sum hpt
      _ = (#{n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : ℝ) * Real.log (N : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcardR : (#{n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : ℝ) ≤ (N : ℝ) / (q : ℝ) + 1 := by
    have hnat : (#{n ∈ Finset.Icc 1 N | n ≡ a [MOD q]} : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
      exact_mod_cast card_Icc_modEq_le N q a
    rw [Nat.cast_add, Nat.cast_one] at hnat
    linarith [Nat.cast_div_le (m := N) (n := q) (α := ℝ)]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hcardR hlogN)

/-! ### Section 5: Small-Parameter Sanity Checks, Witnesses, & Sharpness Counterexamples -/

/-- Concrete evaluation of `bvExponent`: at `A = 2` and `L = 5`, `B(2, 5) = 8`. -/
theorem bvExponent_two_five : bvExponent 2 5 = 8 := by norm_num [bvExponent_def]

/-- Unit-parameter evaluation: `davenportBoxFactor 1 1 1 = 2 < 4`. -/
theorem davenportBoxFactor_one_one_one :
    davenportBoxFactor 1 1 1 = 2 ∧
      davenportBoxFactor 1 1 1 <
        (1 : ℝ) / 1 + 1 / Real.sqrt 1 + 1 / Real.sqrt 1 + 1 * Real.sqrt 1 := by
  have hval : davenportBoxFactor 1 1 1 = 2 := by
    rw [davenportBoxFactor_def, div_one, one_mul, mul_one, Real.sqrt_one, mul_one,
      show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    exact Real.mul_self_sqrt (by norm_num)
  refine ⟨hval, ?_⟩
  rw [hval, Real.sqrt_one]
  norm_num

/-- Concrete dyadic evaluation at `D = 2, M = 4, K = 4` (`x = 16`):
`davenportBoxFactor 2 4 4 = 16`, while Davenport's three-regime bound equals `32`. -/
theorem davenportBoxFactor_two_four_four :
    davenportBoxFactor 2 4 4 = 16 ∧
      (16 : ℝ) / 2 + 16 / Real.sqrt 4 + 16 / Real.sqrt 4 + 2 * Real.sqrt 16 = 32 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [davenportBoxFactor_def, mul_assoc (1 / (2 : ℝ)), show (4 : ℝ) + 2 ^ 2 = 8 by norm_num,
      Real.mul_self_sqrt (by norm_num), show (4 : ℝ) * 4 = 16 by norm_num, hsqrt16]
    norm_num
  · rw [hsqrt4, hsqrt16]
    norm_num

/-- Concrete Pythagorean evaluation: `davenportBoxFactor 3 16 16 = 400 / 3`. -/
theorem davenportBoxFactor_three_sixteen_sixteen : davenportBoxFactor 3 16 16 = 400 / 3 := by
  rw [davenportBoxFactor_def, show (16 : ℝ) + 3 ^ 2 = 5 ^ 2 by norm_num,
    show (16 : ℝ) * 16 = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num

/-- Simultaneous non-vacuity witness for Davenport's three-regime bound, dyadic conductor
summation, and Bombieri–Vinogradov parameter optimization at `A = 2, L = 5` (`B = 8`). -/
theorem exists_valid_bv_assembly_witness :
    ∃ (x Q Q₀ M K U V : ℝ) (J : ℕ),
      3 ≤ x ∧ 0 < Q ∧ Q ≤ Real.sqrt x / Real.log x ^ bvExponent 2 5 ∧
      0 < Q₀ ∧ 0 < U ∧ 0 < V ∧ U ≤ M ∧ V ≤ K ∧ M * K ≤ x ∧ 1 ≤ J ∧
      (∀ j ∈ Finset.range J, Q₀ * (2 : ℝ) ^ j ≤ Q) ∧
      0 < dyadicConductorSum Q₀ M K J ∧
      dyadicConductorSum Q₀ M K J ≤ dyadicConductorMajorant Q₀ Q x U V J := by
  set x : ℝ := Real.exp 20
  have hx3 : 3 ≤ x := by
    have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 20)]
  set Q : ℝ := Real.sqrt x / Real.log x ^ bvExponent 2 5
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    rw [Real.log_exp 20, bvExponent_two_five]
    have hexp_pos : 0 < x := Real.exp_pos 20
    positivity
  have hshells : ∀ j ∈ Finset.range 2, Q / 2 * (2 : ℝ) ^ j ≤ Q := by
    intro j hj
    fin_cases hj
    · linarith [pow_zero (2 : ℝ)]
    · linarith [pow_one (2 : ℝ)]
  refine ⟨x, Q, Q / 2, 1, 1, 1, 1, 2, hx3, hQ_pos, le_rfl, by positivity, zero_lt_one,
    zero_lt_one, le_rfl, le_rfl, by linarith, by omega, hshells, ?_,
    dyadicConductorSum_le_majorant (by positivity) hQ_pos.le zero_lt_one zero_lt_one
      le_rfl le_rfl (by linarith) hshells⟩
  rw [dyadicConductorSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  linarith [davenportBoxFactor_pos (by positivity : 0 < Q / 2 * (2 : ℝ) ^ 0)
    zero_lt_one zero_lt_one,
    davenportBoxFactor_pos (by positivity : 0 < Q / 2 * (2 : ℝ) ^ 1) zero_lt_one zero_lt_one]

/-- **Sharpness Counterexample 1a ($x^{1/2}$ Barrier)**: for `D > 0` and `x : ℝ`,
`davenportBoxFactor D (√x) (√x) ≥ D * √x`. -/
theorem mul_sqrt_le_davenportBoxFactor_diag {D : ℝ} (hD : 0 < D) (x : ℝ) :
    D * Real.sqrt x ≤ davenportBoxFactor D (Real.sqrt x) (Real.sqrt x) := by
  rw [davenportBoxFactor_def]
  have hsq_x : Real.sqrt (Real.sqrt x * Real.sqrt x) = Real.sqrt x :=
    Real.sqrt_mul_self (Real.sqrt_nonneg x)
  have hD_le : D ≤ Real.sqrt (Real.sqrt x + D ^ 2) :=
    (Real.sqrt_sq hD.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg x]))
  have hprod_le : D ^ 2 ≤ Real.sqrt (Real.sqrt x + D ^ 2) * Real.sqrt (Real.sqrt x + D ^ 2) :=
    (sq D).trans_le (mul_le_mul hD_le hD_le hD.le (Real.sqrt_nonneg _))
  have hD0 : D ≠ 0 := hD.ne'
  calc
    D * Real.sqrt x = (1 / D) * D ^ 2 * Real.sqrt x := by field_simp [hD0]
    _ ≤ (1 / D) * (Real.sqrt (Real.sqrt x + D ^ 2) * Real.sqrt (Real.sqrt x + D ^ 2)) *
          Real.sqrt x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (Real.sqrt_nonneg x)
    _ = (1 / D) * Real.sqrt (Real.sqrt x + D ^ 2) * Real.sqrt (Real.sqrt x + D ^ 2) *
          Real.sqrt (Real.sqrt x * Real.sqrt x) := by
        rw [hsq_x]
        ring

/-- **Sharpness Counterexample 1b**: for `x ≥ 1` and `D > √x`,
`davenportBoxFactor D (√x) (√x) > x`. -/
theorem lt_davenportBoxFactor_diag_of_sqrt_lt {D x : ℝ} (hx : 1 ≤ x) (hD : Real.sqrt x < D) :
    x < davenportBoxFactor D (Real.sqrt x) (Real.sqrt x) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hx_lt : x < D * Real.sqrt x :=
    (Real.mul_self_sqrt hx_pos.le).symm.trans_lt (mul_lt_mul_of_pos_right hD hsqrt_pos)
  exact lt_of_lt_of_le hx_lt (mul_sqrt_le_davenportBoxFactor_diag (lt_trans hsqrt_pos hD) x)

/-- **Sharpness Counterexample 1c**: for `A ≥ 0` and `θ > 1 / 2`, no `C > 0` bounds
`davenportBoxFactor (x ^ θ) (√x) (√x)` by `C * x / (log x)^A` across all `x ≥ 3`. -/
theorem not_exists_polylog_saving_above_sqrt_barrier {A θ : ℝ}
    (hA : 0 ≤ A) (hθ : 1 / 2 < θ) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      davenportBoxFactor (x ^ θ) (Real.sqrt x) (Real.sqrt x) ≤ C * x / Real.log x ^ A := by
  rintro ⟨C, hC_pos, hbound⟩
  set δ : ℝ := θ - 1 / 2
  have hδ : 0 < δ := sub_pos.mpr hθ
  set x₀ : ℝ := max 3 ((C + 1) ^ (1 / δ))
  have hx3 : 3 ≤ x₀ := le_max_left _ _
  have hx_pos : 0 < x₀ := by linarith
  have hlow := mul_sqrt_le_davenportBoxFactor_diag (Real.rpow_pos_of_pos hx_pos θ) x₀
  have hup := hbound x₀ hx3
  have hrhs_le : C * x₀ / Real.log x₀ ^ A ≤ C * x₀ :=
    div_le_self (mul_nonneg hC_pos.le hx_pos.le)
      (Real.one_le_rpow (one_lt_log_of_three_le hx3).le hA)
  have hlhs_eq : x₀ ^ θ * Real.sqrt x₀ = x₀ ^ δ * x₀ := by
    have hexp : θ + 1 / 2 = δ + 1 := by
      dsimp only [δ]
      ring
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos, hexp, Real.rpow_add_one hx_pos.ne']
  have hδ_le_C : x₀ ^ δ ≤ C := le_of_mul_le_mul_right (by linarith : x₀ ^ δ * x₀ ≤ C * x₀) hx_pos
  have hC1_pos : 0 < C + 1 := add_pos hC_pos zero_lt_one
  have hδ_ge : C + 1 ≤ x₀ ^ δ := by
    calc
      C + 1 = ((C + 1) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul hC1_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ x₀ ^ δ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hδ.le
  linarith

/-- **Sharpness Counterexample 2a**: for `D > 0` and `x > 0`, `x < davenportBoxFactor D 1 x`. -/
theorem lt_davenportBoxFactor_unit_left {D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    x < davenportBoxFactor D 1 x := by
  rw [davenportBoxFactor_def, one_mul]
  have h1D : D < Real.sqrt (1 + D ^ 2) :=
    (Real.sqrt_sq hD.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg D) (by linarith))
  have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hprod : D * Real.sqrt x < Real.sqrt (1 + D ^ 2) * Real.sqrt (x + D ^ 2) :=
    (mul_lt_mul_of_pos_right h1D hsqrtx_pos).trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [sq_nonneg D]))
        (Real.sqrt_nonneg _))
  have hD0 : D ≠ 0 := hD.ne'
  have hx_eq : x = (1 / D) * (D * Real.sqrt x) * Real.sqrt x := by
    calc
      x = (1 / D * D) * (Real.sqrt x * Real.sqrt x) := by
          rw [Real.mul_self_sqrt hx.le]
          field_simp [hD0]
      _ = (1 / D) * (D * Real.sqrt x) * Real.sqrt x := by ring
  calc
    x = (1 / D) * (D * Real.sqrt x) * Real.sqrt x := hx_eq
    _ < (1 / D) * (Real.sqrt (1 + D ^ 2) * Real.sqrt (x + D ^ 2)) * Real.sqrt x :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod (by positivity)) hsqrtx_pos
    _ = (1 / D) * Real.sqrt (1 + D ^ 2) * Real.sqrt (x + D ^ 2) * Real.sqrt x := by ring

/-- **Sharpness Counterexample 2b (Degenerate `U = 1` Cutoff Failure)**:
at `M = 1, K = x` (`x ≥ 0`), for every `D > 0`, `davenportBoxFactor D 1 x ≥ x`. -/
theorem le_davenportBoxFactor_unit_left {D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    x ≤ davenportBoxFactor D 1 x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · exact (lt_davenportBoxFactor_unit_left hD hx_pos).le

private lemma rpow_log_ge_of_exp_le {M A x : ℝ} (hM : 0 < M) (hA : 0 < A)
    (hexp : Real.exp (M ^ (1 / A)) ≤ x) : M ≤ Real.log x ^ A := by
  have hlog_ge : M ^ (1 / A) ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp)
  calc
    M = (M ^ (1 / A)) ^ A := by
        rw [← Real.rpow_mul hM.le, one_div_mul_cancel hA.ne', Real.rpow_one]
    _ ≤ Real.log x ^ A := Real.rpow_le_rpow (by positivity) hlog_ge hA.le

/-- **Sharpness Counterexample 2c (Refutation of Polylogarithmic Saving at `U = 1`)**:
for every `A > 0`, no constant `C > 0` can bound `davenportBoxFactor D 1 x` by
`C * x / (log x)^A` across `x ≥ 3` (even for one `D > 0` at each `x`). -/
theorem not_exists_polylog_saving_at_unit_cutoff {A : ℝ} (hA : 0 < A) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∃ D : ℝ, 0 < D ∧
      davenportBoxFactor D 1 x ≤ C * x / Real.log x ^ A := by
  rintro ⟨C, hC_pos, hbound⟩
  set x₀ : ℝ := max 3 (Real.exp ((C + 1) ^ (1 / A)))
  have hx3 : 3 ≤ x₀ := le_max_left _ _
  have hx_pos : 0 < x₀ := by linarith
  obtain ⟨D, hD_pos, hle⟩ := hbound x₀ hx3
  have hC1_pos : 0 < C + 1 := add_pos hC_pos zero_lt_one
  have hlogA_ge : C + 1 ≤ Real.log x₀ ^ A := rpow_log_ge_of_exp_le hC1_pos hA (le_max_right _ _)
  have hlogA_pos : 0 < Real.log x₀ ^ A := lt_of_lt_of_le hC1_pos hlogA_ge
  have hx_div : x₀ * Real.log x₀ ^ A ≤ C * x₀ :=
    (le_div_iff₀ hlogA_pos).mp (le_trans (le_davenportBoxFactor_unit_left hD_pos hx_pos.le) hle)
  have hlogA_le_C : Real.log x₀ ^ A ≤ C :=
    le_of_mul_le_mul_right (by linarith : Real.log x₀ ^ A * x₀ ≤ C * x₀) hx_pos
  linarith

/-- **Sharpness Counterexample 3a (Vanishing of `ψ(N; q, 1)` for Moduli `q > N`)**:
whenever `q > N`, `chebyshevPsiProg N q 1 = 0`. -/
theorem chebyshevPsiProg_one_eq_zero_of_lt {N q : ℕ} (hq : N < q) :
    chebyshevPsiProg N q 1 = 0 := by
  rw [chebyshevPsiProg_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn_mem := Finset.mem_filter.mp hn
  have hn_Icc := Finset.mem_Icc.mp hn_mem.1
  have hn_lt_q : n < q := lt_of_le_of_lt hn_Icc.2 hq
  have hm : n % q = 1 % q := hn_mem.2
  rw [Nat.mod_eq_of_lt hn_lt_q, Nat.mod_eq_of_lt (lt_of_le_of_lt hn_Icc.1 hn_lt_q)] at hm
  rw [hm, ArithmeticFunction.vonMangoldt_apply_one]

/-- Exact progression discrepancy for `a = 1` when `q > N`:
`|ψ(N; q, 1) - N / φ(q)| = N / φ(q)`. -/
theorem chebyshevPsiProg_one_error_eq_of_lt {N q : ℕ} (hq : N < q) :
    |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| = (N : ℝ) / (q.totient : ℝ) := by
  rw [chebyshevPsiProg_one_eq_zero_of_lt hq, zero_sub, abs_neg]
  exact abs_of_nonneg (by positivity)

/-- Pointwise lower bound `1 / 2` on `|ψ(N; q, 1) - N / φ(q)|` for `q ∈ Finset.Ioc N (2 * N)`. -/
theorem half_le_chebyshevPsiProg_one_error_of_mem_Ioc {N q : ℕ}
    (hN : 1 ≤ N) (hq : q ∈ Finset.Ioc N (2 * N)) :
    (1 / 2 : ℝ) ≤ |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| := by
  have hq_bounds := Finset.mem_Ioc.mp hq
  rw [chebyshevPsiProg_one_error_eq_of_lt hq_bounds.1]
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (lt_of_le_of_lt (Nat.zero_le N) hq_bounds.1)
  have hphi_le_2N : (q.totient : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast le_trans (Nat.totient_le q) hq_bounds.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv := div_le_div_of_nonneg_left hN_pos.le hphi_pos hphi_le_2N
  have hhalf : (N : ℝ) / (2 * (N : ℝ)) = 1 / 2 := by field_simp [hN_pos.ne']
  linarith

/-- **Sharpness Counterexample 3b (Unconditional `Q = 2 N` Dyadic Progression Failure)**:
for every `N ≥ 1`, `∑_{q ∈ Ioc N (2 * N)} |ψ(N; q, 1) - N / φ(q)| ≥ N / 2`. -/
theorem half_mul_le_sum_Ioc_chebyshevPsiProg_one_error {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) / 2 ≤
      ∑ q ∈ Finset.Ioc N (2 * N), |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| := by
  have hcard : #(Finset.Ioc N (2 * N)) = N := by
    rw [Nat.card_Ioc]
    omega
  calc
    (N : ℝ) / 2 = ∑ _q ∈ Finset.Ioc N (2 * N), (1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring
    _ ≤ ∑ q ∈ Finset.Ioc N (2 * N), |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| :=
        Finset.sum_le_sum fun _ hq ↦ half_le_chebyshevPsiProg_one_error_of_mem_Ioc hN hq

/-- Full-range modulus corollary at `Q = 2 N`: for every `N ≥ 1`,
`∑_{1 ≤ q ≤ 2 N} |ψ(N; q, 1) - N / φ(q)| ≥ N / 2`. -/
theorem half_mul_le_sum_Icc_two_mul_chebyshevPsiProg_one_error {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) / 2 ≤
      ∑ q ∈ Finset.Icc 1 (2 * N), |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| := by
  have hsub : Finset.Ioc N (2 * N) ⊆ Finset.Icc 1 (2 * N) := fun q hq ↦
    Finset.mem_Icc.mpr ⟨le_trans hN (Finset.mem_Ioc.mp hq).1.le, (Finset.mem_Ioc.mp hq).2⟩
  exact le_trans (half_mul_le_sum_Ioc_chebyshevPsiProg_one_error hN)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _)

/-- **Sharpness Counterexample 3c (Unconditional Refutation of Saving at `Q = 2 N`)**: for `A > 0`,
no `C > 0` bounds `∑_{1 ≤ q ≤ 2 N} |ψ(N; q, 1) - N / φ(q)|` by `C * N / (log N)^A` (`N ≥ 3`). -/
theorem not_exists_polylog_progression_bound_at_two_mul {A : ℝ} (hA : 0 < A) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      ∑ q ∈ Finset.Icc 1 (2 * N),
        |chebyshevPsiProg N q 1 - (N : ℝ) / (q.totient : ℝ)| ≤
          C * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  rintro ⟨C, hC_pos, hbound⟩
  set L₀ : ℝ := (2 * C + 1) ^ (1 / A)
  set N₀ : ℕ := max 3 (⌈Real.exp L₀⌉₊ + 1)
  have hN3 : 3 ≤ N₀ := le_max_left _ _
  have hNR_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
  have hexp_le_N : Real.exp L₀ ≤ (N₀ : ℝ) := by
    have hnatR : ((⌈Real.exp L₀⌉₊ + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast le_max_right 3 (⌈Real.exp L₀⌉₊ + 1)
    rw [Nat.cast_add, Nat.cast_one] at hnatR
    linarith [Nat.le_ceil (Real.exp L₀)]
  have h2C1_pos : 0 < 2 * C + 1 := by linarith
  have hlogA_ge : 2 * C + 1 ≤ Real.log (N₀ : ℝ) ^ A :=
    rpow_log_ge_of_exp_le h2C1_pos hA hexp_le_N
  have hlogA_pos : 0 < Real.log (N₀ : ℝ) ^ A := lt_of_lt_of_le h2C1_pos hlogA_ge
  have hlow := half_mul_le_sum_Icc_two_mul_chebyshevPsiProg_one_error (by omega : 1 ≤ N₀)
  have hineq : ((N₀ : ℝ) / 2) * Real.log (N₀ : ℝ) ^ A ≤ C * (N₀ : ℝ) :=
    (le_div_iff₀ hlogA_pos).mp (le_trans hlow (hbound N₀ hN3))
  have hlogA_le_2C : Real.log (N₀ : ℝ) ^ A ≤ 2 * C :=
    le_of_mul_le_mul_right (by linarith : Real.log (N₀ : ℝ) ^ A * (N₀ : ℝ) ≤ (2 * C) * (N₀ : ℝ))
      hNR_pos
  linarith

end NumberTheory.SieveMethods.VaughanDispersion.BombieriVinogradovAssembly
