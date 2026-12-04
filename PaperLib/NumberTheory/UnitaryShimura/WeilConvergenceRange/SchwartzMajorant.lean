module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.Compact

/-!
# Factorizable Schwartz–Bruhat Majorants, Compact-Orbit Envelopes, and Weil Dilation Covariance

Analytic foundations for absolute convergence and moderate growth of adelic unitary theta series
(Weil, *Acta Math.* **113** (1965), §§1–9; Ichino, *Amer. J. Math.* **126** (2004), §1; Yamana,
*Compos. Math.* **150** (2014), §2):

1. **Archimedean rapid-decay profiles, lattice-coset indicators, and factorizable envelopes**:
   Euclidean Gaussian profiles `archGaussian`, Schwartz polynomial-decay constants
   `schwartzPolyBound`, fractional lattices `fractionalLattice`, coset indicators
   `latticeCosetIndicator`, and `FactorizableBruhatEnvelope` with Lebesgue integrability,
   summability over `Fin d → ℤ` and `Fin d → ℚ`, and closure under sums, nonnegative scalars, and
   tensor products across `d₁ + d₂`.
2. **Uniform majorization over compact isometric orbits**: continuity, `K`-invariance, pointwise
   majorization, radial upper-bound preservation, and Schwartz rapid-decay promotion of
   `compactOrbitSup`.
3. **Schrödinger-model Weil action under Siegel Levi dilations and unitary isometries**: scalar,
   rank-`n` diagonal, and joint Levi–unitary actions `weilLeviAction`, `weilMultiLeviAction`, and
   `weilLeviUnitaryAction`, functoriality, Jacobian `L²` scaling, exact `L²`-unitarity when
   `d = 2 * m`, and radial majorant covariance (`integral_weilLevi_radial_majorant`).
4. **Hermitian-space unitary invariance, concrete non-vacuity witnesses, and sharpness**:
   invariance of `hermitianGaussianProfile` under `K`-linear Hermitian isometries, concrete unit-
   mass Gaussian witnesses in dimensions `2` and `4` plus damped Hermite–Gaussian envelopes, and
   the sharpness counterexample over `{a : ℝ // 0 < a}` whose Gaussian orbit supremum equals `1`
   everywhere and fails to be Lebesgue integrable on `ℝ`.

## Main declarations

* `UnitaryShimura.SchwartzMajorant.archGaussian`,
  `UnitaryShimura.SchwartzMajorant.schwartzPolyBound`,
  `UnitaryShimura.SchwartzMajorant.integrable_archGaussian`,
  `UnitaryShimura.SchwartzMajorant.integral_archGaussian`,
  `UnitaryShimura.SchwartzMajorant.norm_mul_one_add_norm_sq_pow_le`.
* `UnitaryShimura.SchwartzMajorant.fractionalLattice`,
  `UnitaryShimura.SchwartzMajorant.latticeCosetIndicator`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.integrable_arch`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.summable_evalIntLattice`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.summable_evalGlobal`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.add`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.nonnegSmul`,
  `UnitaryShimura.SchwartzMajorant.FactorizableBruhatEnvelope.tensor`.
* `UnitaryShimura.SchwartzMajorant.compactOrbitSup`,
  `UnitaryShimura.SchwartzMajorant.continuous_compactOrbitSup`,
  `UnitaryShimura.SchwartzMajorant.compactOrbitSup_smul`,
  `UnitaryShimura.SchwartzMajorant.compactOrbitSup_le_of_radial`,
  `UnitaryShimura.SchwartzMajorant.schwartzOrbitBruhatEnvelope`.
* `UnitaryShimura.SchwartzMajorant.weilLeviAction`,
  `UnitaryShimura.SchwartzMajorant.weilMultiLeviAction`,
  `UnitaryShimura.SchwartzMajorant.weilLeviUnitaryAction`,
  `UnitaryShimura.SchwartzMajorant.integral_norm_sq_weilLeviAction`,
  `UnitaryShimura.SchwartzMajorant.integral_norm_sq_weilLeviUnitaryAction`,
  `UnitaryShimura.SchwartzMajorant.integral_weilLevi_radial_majorant`.
* `UnitaryShimura.SchwartzMajorant.hermitianGaussianProfile`,
  `UnitaryShimura.SchwartzMajorant.stdGaussianEnvelopeDim2`,
  `UnitaryShimura.SchwartzMajorant.stdGaussianEnvelopeDim4`,
  `UnitaryShimura.SchwartzMajorant.dampedGaussianBruhatEnvelope`,
  `UnitaryShimura.SchwartzMajorant.sSup_posDilation_gaussian_eq_one`,
  `UnitaryShimura.SchwartzMajorant.not_integrable_sSup_posDilation_gaussian`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real SchwartzMap Topology

namespace UnitaryShimura.SchwartzMajorant

/-! ### 1. Archimedean Rapid-Decay Profiles and Schwartz Polynomial Bounds -/

/-- The archimedean Gaussian profile `x ↦ exp(-b ‖x‖²)` on `EuclideanSpace ℝ (Fin d)`
(`\label{def:us-arch-gaussian}`). -/
def archGaussian (d : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-b * ‖x‖ ^ 2)

@[simp]
theorem archGaussian_zero (d : ℕ) (b : ℝ) : archGaussian d b 0 = 1 := by
  simp [archGaussian]

theorem archGaussian_pos (d : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < archGaussian d b x :=
  Real.exp_pos _

theorem archGaussian_nonneg (d : ℕ) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ archGaussian d b x :=
  (archGaussian_pos d b x).le

theorem continuous_archGaussian (d : ℕ) (b : ℝ) : Continuous (archGaussian d b) := by
  unfold archGaussian
  fun_prop

theorem archGaussian_eq_of_norm_eq {d : ℕ} {b : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ‖x‖ = ‖y‖) : archGaussian d b x = archGaussian d b y := by
  simp [archGaussian, hxy]

/-- Canonical `k`-th Schwartz polynomial-decay constant
`2 ^ (2 * k) * sup_{m ≤ (2 * k, 0)} p_{m.1, m.2}(f)` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`
(`\label{def:us-arch-gaussian}`). -/
def schwartzPolyBound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : ℕ) : ℝ :=
  2 ^ (2 * k) *
    ((Finset.Iic (2 * k, 0)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)) f

theorem schwartzPolyBound_nonneg {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : ℕ) :
    0 ≤ schwartzPolyBound f k := by
  unfold schwartzPolyBound
  exact mul_nonneg (by positivity) (apply_nonneg _ f)

/-- For `b > 0`, `archGaussian d b` is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)`
(`\label{prop:us-gaussian-schwartz-decay}`). -/
theorem integrable_archGaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (archGaussian d b) volume := by
  have hc : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin d) hc 0 0
  have hre := Complex.reCLM.integrable_comp hint
  refine hre.congr (Eventually.of_forall fun x ↦ ?_)
  change (Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 +
    0 * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) x : ℂ))).re = Real.exp (-b * ‖x‖ ^ 2)
  have hexp : -(b : ℂ) * (‖x‖ : ℂ) ^ 2 +
      0 * (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) x : ℂ) = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Exact multidimensional Gaussian integral `∫ exp(-b ‖x‖²) dx = (π / b) ^ (d / 2)` for `b > 0`
(`\label{prop:us-gaussian-schwartz-decay}`). -/
theorem integral_archGaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫ x : EuclideanSpace ℝ (Fin d), archGaussian d b x = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb
  rwa [finrank_euclideanSpace_fin] at h

/-- Rapid polynomial decay of any Schwartz function:
`‖f x‖ * (1 + ‖x‖ ^ 2) ^ k ≤ schwartzPolyBound f k`
(`\label{prop:us-gaussian-schwartz-decay}`). -/
theorem norm_mul_one_add_norm_sq_pow_le {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖f x‖ * (1 + ‖x‖ ^ 2) ^ k ≤ schwartzPolyBound f k := by
  have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have hpow : (1 + ‖x‖ ^ 2) ^ k ≤ (1 + ‖x‖) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 k
  have hsch := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 * k, 0))
    (k := 2 * k) (n := 0) le_rfl le_rfl f x
  rw [norm_iteratedFDeriv_zero] at hsch
  calc
    ‖f x‖ * (1 + ‖x‖ ^ 2) ^ k ≤ ‖f x‖ * (1 + ‖x‖) ^ (2 * k) :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = (1 + ‖x‖) ^ (2 * k) * ‖f x‖ := mul_comm _ _
    _ ≤ schwartzPolyBound f k := hsch

/-- Pointwise radial inverse-polynomial majorization of a Schwartz function
(`\label{prop:us-gaussian-schwartz-decay}`). -/
theorem norm_le_schwartzPolyBound_mul_inv {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖f x‖ ≤ schwartzPolyBound f k * ((1 + ‖x‖ ^ 2) ^ k)⁻¹ :=
  (le_mul_inv_iff₀ (by positivity)).mpr (norm_mul_one_add_norm_sq_pow_le f k x)

/-! ### 2. Non-Archimedean Lattice-Coset Indicators and Factorizable Envelopes -/

/-- The fractional lattice `Λ_{d, M} = {v ∈ ℚ^d | ∀ i, ∃ z : ℤ, M * v i = z}`
(`\label{def:us-lattice-coset-indicator}`). -/
def fractionalLattice (d M : ℕ) : Set (Fin d → ℚ) :=
  {v : Fin d → ℚ | ∀ i : Fin d, ∃ z : ℤ, (M : ℚ) * v i = z}

@[simp]
theorem zero_mem_fractionalLattice (d M : ℕ) : (0 : Fin d → ℚ) ∈ fractionalLattice d M :=
  fun _ ↦ ⟨0, by simp⟩

theorem intCast_mem_fractionalLattice (d : ℕ) {M : ℕ} (m : Fin d → ℤ) :
    (fun i : Fin d ↦ (m i : ℚ)) ∈ fractionalLattice d M := by
  intro i
  refine ⟨(M : ℤ) * m i, ?_⟩
  push_cast
  rfl

theorem fractionalLattice_mono_mul_left (d M₁ M₂ : ℕ) :
    fractionalLattice d M₁ ⊆ fractionalLattice d (M₁ * M₂) := by
  intro v hv i
  obtain ⟨z, hz⟩ := hv i
  refine ⟨(M₂ : ℤ) * z, ?_⟩
  push_cast
  linear_combination (M₂ : ℚ) * hz

theorem fractionalLattice_mono_mul_right (d M₁ M₂ : ℕ) :
    fractionalLattice d M₂ ⊆ fractionalLattice d (M₁ * M₂) := by
  intro v hv i
  obtain ⟨z, hz⟩ := hv i
  refine ⟨(M₁ : ℤ) * z, ?_⟩
  push_cast
  linear_combination (M₁ : ℚ) * hz

/-- Indicator on `Fin d → ℚ` of the lattice coset `ξ₀ + N • Λ_{d, M}`
(`\label{def:us-lattice-coset-indicator}`). -/
def latticeCosetIndicator (d M N : ℕ) (ξ₀ : Fin d → ℚ) : (Fin d → ℚ) → ℝ :=
  Set.indicator {v : Fin d → ℚ | ∃ u ∈ fractionalLattice d M, v - ξ₀ = (N : ℚ) • u} 1

@[simp]
theorem latticeCosetIndicator_self (d M N : ℕ) (ξ₀ : Fin d → ℚ) :
    latticeCosetIndicator d M N ξ₀ ξ₀ = 1 := by
  apply Set.indicator_of_mem
  exact ⟨0, zero_mem_fractionalLattice d M, by simp⟩

theorem latticeCosetIndicator_nonneg (d M N : ℕ) (ξ₀ v : Fin d → ℚ) :
    0 ≤ latticeCosetIndicator d M N ξ₀ v :=
  Set.indicator_apply_nonneg fun _ ↦ zero_le_one

theorem latticeCosetIndicator_le_one (d M N : ℕ) (ξ₀ v : Fin d → ℚ) :
    latticeCosetIndicator d M N ξ₀ v ≤ 1 := by
  unfold latticeCosetIndicator
  by_cases hv : v ∈ {w : Fin d → ℚ | ∃ u ∈ fractionalLattice d M, w - ξ₀ = (N : ℚ) • u}
  · rw [Set.indicator_of_mem hv]
    exact le_rfl
  · rw [Set.indicator_of_notMem hv]
    exact zero_le_one

theorem latticeCosetIndicator_eq_zero_of_notMem {d M N : ℕ} {ξ₀ v : Fin d → ℚ}
    (hξ : ξ₀ ∈ fractionalLattice d M) (hv : v ∉ fractionalLattice d M) :
    latticeCosetIndicator d M N ξ₀ v = 0 := by
  apply Set.indicator_of_notMem
  rintro ⟨u, hu, huv⟩
  apply hv
  intro i
  obtain ⟨z₀, hz₀⟩ := hξ i
  obtain ⟨z₁, hz₁⟩ := hu i
  have hsub : v i - ξ₀ i = (N : ℚ) * u i := congrFun huv i
  have hvi : v i = ξ₀ i + (N : ℚ) * u i := by linarith
  refine ⟨z₀ + (N : ℤ) * z₁, ?_⟩
  push_cast
  rw [hvi]
  linear_combination hz₀ + (N : ℚ) * hz₁

/-- Coordinatewise real inclusion `ℚ^d → EuclideanSpace ℝ (Fin d)`
(`\label{def:us-factorizable-envelope}`). -/
def ratToEuclidean {d : ℕ} (v : Fin d → ℚ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ (v i : ℝ))

@[simp]
theorem ratToEuclidean_apply {d : ℕ} (v : Fin d → ℚ) (i : Fin d) :
    (ratToEuclidean v).ofLp i = (v i : ℝ) :=
  rfl

/-- A factorizable Schwartz–Bruhat majorant envelope in dimension `d`, pairing a nonnegative
continuous archimedean rapid-decay profile on `EuclideanSpace ℝ (Fin d)` with a nonnegative
bounded fractional-lattice-supported non-archimedean profile on `Fin d → ℚ`
(`\label{def:us-factorizable-envelope}`). -/
@[ext]
structure FactorizableBruhatEnvelope (d : ℕ) where
  /-- Archimedean rapid-decay profile on `EuclideanSpace ℝ (Fin d)`. -/
  arch : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Non-archimedean Bruhat majorant profile restricted to `Fin d → ℚ`. -/
  nonarch : (Fin d → ℚ) → ℝ
  /-- Nonnegativity of the archimedean profile. -/
  arch_nonneg : ∀ x, 0 ≤ arch x
  /-- Continuity of the archimedean profile. -/
  arch_continuous : Continuous arch
  /-- Rapid polynomial decay of all orders on `EuclideanSpace ℝ (Fin d)`. -/
  arch_rapid_decay : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, arch x * (1 + ‖x‖ ^ 2) ^ k ≤ C
  /-- Nonnegativity of the non-archimedean profile. -/
  nonarch_nonneg : ∀ v, 0 ≤ nonarch v
  /-- Uniform boundedness and support inside a fractional lattice `Λ_{d, M}` (`M > 0`). -/
  nonarch_supported : ∃ (M : ℕ) (B : ℝ), 0 < M ∧ 0 ≤ B ∧
    ∀ v : Fin d → ℚ, nonarch v ≤ B ∧ (v ∉ fractionalLattice d M → nonarch v = 0)

namespace FactorizableBruhatEnvelope

/-- Predicate expressing that the archimedean profile depends only on the Euclidean norm
(`\label{def:us-factorizable-envelope}`). -/
def IsRadial {d : ℕ} (E : FactorizableBruhatEnvelope d) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → E.arch x = E.arch y

/-- Global diagonal evaluation `E.arch (ratToEuclidean v) * E.nonarch v` on `Fin d → ℚ`
(`\label{def:us-factorizable-envelope}`). -/
def evalGlobal {d : ℕ} (E : FactorizableBruhatEnvelope d) (v : Fin d → ℚ) : ℝ :=
  E.arch (ratToEuclidean v) * E.nonarch v

/-- Integer-lattice evaluation `m ↦ E.evalGlobal (m : Fin d → ℚ)` on `Fin d → ℤ`
(`\label{def:us-factorizable-envelope}`). -/
def evalIntLattice {d : ℕ} (E : FactorizableBruhatEnvelope d) (m : Fin d → ℤ) : ℝ :=
  E.evalGlobal (fun i : Fin d ↦ (m i : ℚ))

theorem evalGlobal_nonneg {d : ℕ} (E : FactorizableBruhatEnvelope d) (v : Fin d → ℚ) :
    0 ≤ E.evalGlobal v :=
  mul_nonneg (E.arch_nonneg _) (E.nonarch_nonneg _)

theorem evalIntLattice_nonneg {d : ℕ} (E : FactorizableBruhatEnvelope d) (m : Fin d → ℤ) :
    0 ≤ E.evalIntLattice m :=
  E.evalGlobal_nonneg _

/-- Lebesgue integrability of `E.arch` on `EuclideanSpace ℝ (Fin d)`
(`\label{thm:us-envelope-integrable-summable}`). -/
theorem integrable_arch {d : ℕ} (E : FactorizableBruhatEnvelope d) :
    Integrable E.arch volume := by
  let p : ℕ := (volume : Measure (EuclideanSpace ℝ (Fin d))).integrablePower
  obtain ⟨C₁, _, hC₁⟩ := E.arch_rapid_decay 0
  obtain ⟨C₂, _, hC₂⟩ := E.arch_rapid_decay p
  have hb₁ : ∀ x : EuclideanSpace ℝ (Fin d), ‖E.arch x‖ ≤ C₁ := fun x ↦ by
    rw [Real.norm_of_nonneg (E.arch_nonneg x)]
    simpa using hC₁ x
  have hb₂ : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (0 + p) * ‖E.arch x‖ ≤ C₂ := fun x ↦ by
    rw [zero_add, Real.norm_of_nonneg (E.arch_nonneg x)]
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ p :=
      pow_le_pow_left₀ (norm_nonneg x) (by nlinarith [sq_nonneg (‖x‖ - 1)]) p
    calc
      ‖x‖ ^ p * E.arch x ≤ (1 + ‖x‖ ^ 2) ^ p * E.arch x :=
        mul_le_mul_of_nonneg_right hpow (E.arch_nonneg x)
      _ = E.arch x * (1 + ‖x‖ ^ 2) ^ p := mul_comm _ _
      _ ≤ C₂ := hC₂ x
  have hint := integrable_of_le_of_pow_mul_le (μ := volume) (k := 0) hb₁ hb₂
    E.arch_continuous.aestronglyMeasurable
  exact hint.congr (Eventually.of_forall fun x ↦ by simp [Real.norm_of_nonneg (E.arch_nonneg x)])

private lemma summable_inv_one_add_div_sq {M : ℕ} (hM : 0 < M) :
    Summable (fun z : ℤ ↦ (1 + ((z : ℝ) / (M : ℝ)) ^ 2)⁻¹) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hnat : Summable (fun n : ℕ ↦ (1 + ((n : ℝ) / (M : ℝ)) ^ 2)⁻¹) := by
    have hp2 : Summable (fun n : ℕ ↦ (M : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left ((M : ℝ) ^ 2)
    rw [← summable_nat_add_iff 1] at hp2 ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hp2
    have hden : ((n + 1 : ℕ) : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤
        1 + (((n + 1 : ℕ) : ℝ) / (M : ℝ)) ^ 2 := by
      rw [div_pow]
      linarith
    have hinv := inv_anti₀ (by positivity : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 / (M : ℝ) ^ 2) hden
    rwa [inv_div] at hinv
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, hnat.congr fun n ↦ by simp [neg_div]⟩

private lemma summable_prod_int_of_nonneg (d : ℕ) {g : ℤ → ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hg : Summable g) :
    Summable (fun m : Fin d → ℤ ↦ ∏ i : Fin d, g (m i)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) ↦ g p.1 * ∏ i : Fin d, g (p.2 i)) :=
      hg.mul_of_nonneg ih hg0 (fun m ↦ Finset.prod_nonneg fun i _ ↦ hg0 (m i))
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    rw [← e.summable_iff]
    refine hprod.congr fun p ↦ ?_
    change g p.1 * ∏ i : Fin d, g (p.2 i) =
      ∏ i : Fin (d + 1), g (@Fin.cons d (fun _ ↦ ℤ) p.1 p.2 i)
    rw [Fin.prod_univ_succ]
    rfl

private lemma prod_one_add_coord_sq_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∏ i : Fin d, (1 + (x.ofLp i) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ d := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)), 1 + (x.ofLp i) ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
    intro i _
    have hsq : (x.ofLp i) ^ 2 ≤ ∑ j : Fin d, (x.ofLp j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.ofLp j)) (Finset.mem_univ i)
    have hnorm : ‖x‖ ^ 2 = ∑ j : Fin d, (x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    linarith
  have hprod : ∀ s : Finset (Fin d),
      ∏ i ∈ s, (1 + (x.ofLp i) ^ 2) ≤ ∏ _i ∈ s, (1 + ‖x‖ ^ 2) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (hcoord a (Finset.mem_univ a)) ih
        (Finset.prod_nonneg fun i _ ↦ by positivity) (by positivity)
  calc
    ∏ i : Fin d, (1 + (x.ofLp i) ^ 2) ≤ ∏ _i : Fin d, (1 + ‖x‖ ^ 2) := hprod Finset.univ
    _ = (1 + ‖x‖ ^ 2) ^ d := by simp

/-- Global summability of `E.evalGlobal` over the entire rational vector space `Fin d → ℚ`
(`\label{thm:us-envelope-integrable-summable}`). -/
theorem summable_evalGlobal {d : ℕ} (E : FactorizableBruhatEnvelope d) :
    Summable E.evalGlobal := by
  obtain ⟨M, B, hM, _, hsupp⟩ := E.nonarch_supported
  obtain ⟨C, hC, hdec⟩ := E.arch_rapid_decay d
  let σM : (Fin d → ℤ) → (Fin d → ℚ) := fun m i ↦ (m i : ℚ) / (M : ℚ)
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hinj : Function.Injective σM := fun m₁ m₂ hm ↦ by
    ext i
    exact Int.cast_injective ((div_left_inj₀ hM_ne).mp (congrFun hm i))
  have hvanish : ∀ v ∉ Set.range σM, E.evalGlobal v = 0 := by
    intro v hv
    have hv_not : v ∉ fractionalLattice d M := by
      intro hmem
      change ∀ i : Fin d, ∃ z : ℤ, (M : ℚ) * v i = z at hmem
      choose m hm using hmem
      apply hv
      refine ⟨m, ?_⟩
      ext i
      dsimp [σM]
      rw [← hm i, mul_div_cancel_left₀ _ hM_ne]
    rw [evalGlobal, (hsupp v).2 hv_not, mul_zero]
  rw [← hinj.summable_iff hvanish]
  have hmaj : Summable (fun m : Fin d → ℤ ↦
      B * C * ∏ i : Fin d, (1 + ((m i : ℝ) / (M : ℝ)) ^ 2)⁻¹) :=
    (summable_prod_int_of_nonneg d (fun _ ↦ by positivity)
      (summable_inv_one_add_div_sq hM)).mul_left (B * C)
  refine Summable.of_nonneg_of_le (fun m ↦ E.evalGlobal_nonneg (σM m)) (fun m ↦ ?_) hmaj
  have harch_le : E.arch (ratToEuclidean (σM m)) ≤
      C * ∏ i : Fin d, (1 + ((m i : ℝ) / (M : ℝ)) ^ 2)⁻¹ := by
    have hpos_prod : 0 < ∏ i : Fin d, (1 + ((ratToEuclidean (σM m)).ofLp i) ^ 2) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hinv_le := inv_anti₀ hpos_prod (prod_one_add_coord_sq_le (ratToEuclidean (σM m)))
    have h1 : E.arch (ratToEuclidean (σM m)) ≤
        C * ((1 + ‖ratToEuclidean (σM m)‖ ^ 2) ^ d)⁻¹ :=
      (le_mul_inv_iff₀ (by positivity)).mpr (hdec (ratToEuclidean (σM m)))
    calc
      E.arch (ratToEuclidean (σM m)) ≤
          C * ((1 + ‖ratToEuclidean (σM m)‖ ^ 2) ^ d)⁻¹ := h1
      _ ≤ C * (∏ i : Fin d, (1 + ((ratToEuclidean (σM m)).ofLp i) ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le hC
      _ = C * ∏ i : Fin d, (1 + ((m i : ℝ) / (M : ℝ)) ^ 2)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [ratToEuclidean, σM]
  calc
    E.evalGlobal (σM m) = E.arch (ratToEuclidean (σM m)) * E.nonarch (σM m) := rfl
    _ ≤ (C * ∏ i : Fin d, (1 + ((m i : ℝ) / (M : ℝ)) ^ 2)⁻¹) * B :=
        mul_le_mul harch_le (hsupp (σM m)).1 (E.nonarch_nonneg _) (by positivity)
    _ = B * C * ∏ i : Fin d, (1 + ((m i : ℝ) / (M : ℝ)) ^ 2)⁻¹ := by ring

/-- Summability of `E.evalIntLattice` over the integer lattice `Fin d → ℤ`
(`\label{thm:us-envelope-integrable-summable}`). -/
theorem summable_evalIntLattice {d : ℕ} (E : FactorizableBruhatEnvelope d) :
    Summable E.evalIntLattice := by
  refine E.summable_evalGlobal.comp_injective fun m₁ m₂ hm ↦ ?_
  ext i
  exact Int.cast_injective (congrFun hm i)

/-- Pointwise sum of two factorizable Schwartz–Bruhat envelopes in dimension `d`
(`\label{prop:us-envelope-closure}`). -/
def add {d : ℕ} (E₁ E₂ : FactorizableBruhatEnvelope d) : FactorizableBruhatEnvelope d where
  arch x := E₁.arch x + E₂.arch x
  nonarch v := E₁.nonarch v + E₂.nonarch v
  arch_nonneg x := add_nonneg (E₁.arch_nonneg x) (E₂.arch_nonneg x)
  arch_continuous := E₁.arch_continuous.add E₂.arch_continuous
  arch_rapid_decay k := by
    obtain ⟨C₁, hC₁, hd₁⟩ := E₁.arch_rapid_decay k
    obtain ⟨C₂, hC₂, hd₂⟩ := E₂.arch_rapid_decay k
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    rw [add_mul]
    exact add_le_add (hd₁ x) (hd₂ x)
  nonarch_nonneg v := add_nonneg (E₁.nonarch_nonneg v) (E₂.nonarch_nonneg v)
  nonarch_supported := by
    obtain ⟨M₁, B₁, hM₁, hB₁, hs₁⟩ := E₁.nonarch_supported
    obtain ⟨M₂, B₂, hM₂, hB₂, hs₂⟩ := E₂.nonarch_supported
    refine ⟨M₁ * M₂, B₁ + B₂, Nat.mul_pos hM₁ hM₂, add_nonneg hB₁ hB₂, fun v ↦ ?_⟩
    refine ⟨add_le_add (hs₁ v).1 (hs₂ v).1, fun hv ↦ ?_⟩
    have hv₁ := fun h ↦ hv (fractionalLattice_mono_mul_left d M₁ M₂ h)
    have hv₂ := fun h ↦ hv (fractionalLattice_mono_mul_right d M₁ M₂ h)
    rw [(hs₁ v).2 hv₁, (hs₂ v).2 hv₂, add_zero]

@[simp]
theorem add_arch {d : ℕ} (E₁ E₂ : FactorizableBruhatEnvelope d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (E₁.add E₂).arch x = E₁.arch x + E₂.arch x :=
  rfl

/-- Nonnegative scalar multiple `c • E` scaling the archimedean profile by `c ≥ 0`
(`\label{prop:us-envelope-closure}`). -/
def nonnegSmul {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (E : FactorizableBruhatEnvelope d) :
    FactorizableBruhatEnvelope d where
  arch x := c * E.arch x
  nonarch := E.nonarch
  arch_nonneg x := mul_nonneg hc (E.arch_nonneg x)
  arch_continuous := continuous_const.mul E.arch_continuous
  arch_rapid_decay k := by
    obtain ⟨C, hC, hd⟩ := E.arch_rapid_decay k
    refine ⟨c * C, mul_nonneg hc hC, fun x ↦ ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd x) hc
  nonarch_nonneg := E.nonarch_nonneg
  nonarch_supported := E.nonarch_supported

@[simp]
theorem evalGlobal_nonnegSmul {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (E : FactorizableBruhatEnvelope d)
    (v : Fin d → ℚ) :
    (E.nonnegSmul c hc).evalGlobal v = c * E.evalGlobal v := by
  simp [evalGlobal, nonnegSmul, mul_assoc]

/-- Left Euclidean block projection onto `EuclideanSpace ℝ (Fin d₁)`. -/
def projLeftEuclidean {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    EuclideanSpace ℝ (Fin d₁) :=
  WithLp.toLp 2 (fun i : Fin d₁ ↦ x.ofLp (Fin.castAdd d₂ i))

/-- Right Euclidean block projection onto `EuclideanSpace ℝ (Fin d₂)`. -/
def projRightEuclidean {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 (fun j : Fin d₂ ↦ x.ofLp (Fin.natAdd d₁ j))

theorem continuous_projLeftEuclidean (d₁ d₂ : ℕ) :
    Continuous (projLeftEuclidean (d₁ := d₁) (d₂ := d₂)) := by
  unfold projLeftEuclidean
  fun_prop

theorem continuous_projRightEuclidean (d₁ d₂ : ℕ) :
    Continuous (projRightEuclidean (d₁ := d₁) (d₂ := d₂)) := by
  unfold projRightEuclidean
  fun_prop

private lemma norm_sq_eq_projLeft_add_projRight {d₁ d₂ : ℕ}
    (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ‖x‖ ^ 2 = ‖projLeftEuclidean x‖ ^ 2 + ‖projRightEuclidean x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, projLeftEuclidean, projRightEuclidean]
  exact Fin.sum_univ_add (fun k : Fin (d₁ + d₂) ↦ ‖x.ofLp k‖ ^ 2)

/-- Tensor product `E₁ ⊗ E₂` of factorizable Schwartz–Bruhat envelopes across `d₁ + d₂`
(`\label{prop:us-envelope-closure}`). -/
def tensor {d₁ d₂ : ℕ} (E₁ : FactorizableBruhatEnvelope d₁)
    (E₂ : FactorizableBruhatEnvelope d₂) : FactorizableBruhatEnvelope (d₁ + d₂) where
  arch x := E₁.arch (projLeftEuclidean x) * E₂.arch (projRightEuclidean x)
  nonarch v := E₁.nonarch (fun i ↦ v (Fin.castAdd d₂ i)) *
    E₂.nonarch (fun j ↦ v (Fin.natAdd d₁ j))
  arch_nonneg x := mul_nonneg (E₁.arch_nonneg _) (E₂.arch_nonneg _)
  arch_continuous := (E₁.arch_continuous.comp (continuous_projLeftEuclidean d₁ d₂)).mul
    (E₂.arch_continuous.comp (continuous_projRightEuclidean d₁ d₂))
  arch_rapid_decay k := by
    obtain ⟨C₁, hC₁, hd₁⟩ := E₁.arch_rapid_decay k
    obtain ⟨C₂, hC₂, hd₂⟩ := E₂.arch_rapid_decay k
    refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun x ↦ ?_⟩
    have hsplit : 1 + ‖x‖ ^ 2 ≤
        (1 + ‖projLeftEuclidean x‖ ^ 2) * (1 + ‖projRightEuclidean x‖ ^ 2) := by
      rw [norm_sq_eq_projLeft_add_projRight x]
      nlinarith [sq_nonneg ‖projLeftEuclidean x‖, sq_nonneg ‖projRightEuclidean x‖]
    have hpow : (1 + ‖x‖ ^ 2) ^ k ≤
        (1 + ‖projLeftEuclidean x‖ ^ 2) ^ k * (1 + ‖projRightEuclidean x‖ ^ 2) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsplit k
    calc
      E₁.arch (projLeftEuclidean x) * E₂.arch (projRightEuclidean x) * (1 + ‖x‖ ^ 2) ^ k
        ≤ E₁.arch (projLeftEuclidean x) * E₂.arch (projRightEuclidean x) *
            ((1 + ‖projLeftEuclidean x‖ ^ 2) ^ k *
              (1 + ‖projRightEuclidean x‖ ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (E₁.arch_nonneg _) (E₂.arch_nonneg _))
      _ = (E₁.arch (projLeftEuclidean x) * (1 + ‖projLeftEuclidean x‖ ^ 2) ^ k) *
            (E₂.arch (projRightEuclidean x) * (1 + ‖projRightEuclidean x‖ ^ 2) ^ k) := by ring
      _ ≤ C₁ * C₂ :=
          mul_le_mul (hd₁ _) (hd₂ _) (mul_nonneg (E₂.arch_nonneg _) (by positivity)) hC₁
  nonarch_nonneg v := mul_nonneg (E₁.nonarch_nonneg _) (E₂.nonarch_nonneg _)
  nonarch_supported := by
    obtain ⟨M₁, B₁, hM₁, hB₁, hs₁⟩ := E₁.nonarch_supported
    obtain ⟨M₂, B₂, hM₂, hB₂, hs₂⟩ := E₂.nonarch_supported
    refine ⟨M₁ * M₂, B₁ * B₂, Nat.mul_pos hM₁ hM₂, mul_nonneg hB₁ hB₂, fun v ↦ ?_⟩
    let v₁ : Fin d₁ → ℚ := fun i ↦ v (Fin.castAdd d₂ i)
    let v₂ : Fin d₂ → ℚ := fun j ↦ v (Fin.natAdd d₁ j)
    refine ⟨mul_le_mul (hs₁ v₁).1 (hs₂ v₂).1 (E₂.nonarch_nonneg v₂) hB₁, fun hv ↦ ?_⟩
    by_cases hv₁ : v₁ ∈ fractionalLattice d₁ M₁
    · have hv₂ : v₂ ∉ fractionalLattice d₂ M₂ := fun hv₂_mem ↦ hv fun k ↦
        Fin.addCases (fun i ↦ fractionalLattice_mono_mul_left d₁ M₁ M₂ hv₁ i)
          (fun j ↦ fractionalLattice_mono_mul_right d₂ M₁ M₂ hv₂_mem j) k
      rw [(hs₂ v₂).2 hv₂, mul_zero]
    · rw [(hs₁ v₁).2 hv₁, zero_mul]

/-- Tensor product factorization of global evaluation across `d₁ + d₂`
(`\label{prop:us-envelope-closure}`). -/
@[simp]
theorem evalGlobal_tensor {d₁ d₂ : ℕ} (E₁ : FactorizableBruhatEnvelope d₁)
    (E₂ : FactorizableBruhatEnvelope d₂) (v : Fin (d₁ + d₂) → ℚ) :
    (E₁.tensor E₂).evalGlobal v =
      E₁.evalGlobal (fun i ↦ v (Fin.castAdd d₂ i)) *
        E₂.evalGlobal (fun j ↦ v (Fin.natAdd d₁ j)) := by
  have hl : projLeftEuclidean (ratToEuclidean v) =
      ratToEuclidean (fun i ↦ v (Fin.castAdd d₂ i)) := rfl
  have hr : projRightEuclidean (ratToEuclidean v) =
      ratToEuclidean (fun j ↦ v (Fin.natAdd d₁ j)) := rfl
  simp only [evalGlobal, tensor, hl, hr]
  ring

end FactorizableBruhatEnvelope

/-! ### 3. Uniform Majorization Over Compact Isometric Orbits -/

/-- The `K`-orbit supremum envelope `x ↦ sSup ((fun k : K ↦ ‖φ (k • x)‖) '' Set.univ)`
(`\label{def:us-compact-orbit-sup}`). -/
def compactOrbitSup (K : Type*) {E F : Type*} [SMul K E] [Norm F] (φ : E → F) (x : E) : ℝ :=
  sSup ((fun k : K ↦ ‖φ (k • x)‖) '' Set.univ)

@[simp]
theorem compactOrbitSup_zero (K : Type*) [Nonempty K] {E F : Type*} [SMul K E]
    [SeminormedAddCommGroup F] (x : E) :
    compactOrbitSup K (0 : E → F) x = 0 := by
  unfold compactOrbitSup
  have himg : ((fun _ : K ↦ ‖(0 : F)‖) '' (Set.univ : Set K)) = {0} := by simp
  change sSup ((fun _ : K ↦ ‖(0 : F)‖) '' Set.univ) = 0
  rw [himg, csSup_singleton]

/-- Continuity of `compactOrbitSup K φ` for a compact space `K` acting continuously
(`\label{thm:us-compact-orbit-properties}`). -/
theorem continuous_compactOrbitSup (K : Type*) [TopologicalSpace K] [CompactSpace K]
    {E F : Type*} [TopologicalSpace E] [SMul K E] [ContinuousSMul K E]
    [SeminormedAddCommGroup F] {φ : E → F} (hφ : Continuous φ) :
    Continuous (compactOrbitSup K φ) := by
  unfold compactOrbitSup
  refine isCompact_univ.continuous_sSup ?_
  change Continuous (fun p : E × K ↦ ‖φ (p.2 • p.1)‖)
  exact continuous_norm.comp (hφ.comp (continuous_snd.smul continuous_fst))

/-- Pointwise orbit majorization `‖φ (k • x)‖ ≤ compactOrbitSup K φ x`
(`\label{thm:us-compact-orbit-properties}`). -/
theorem norm_smul_le_compactOrbitSup {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace E] [SMul K E] [ContinuousSMul K E] [SeminormedAddCommGroup F]
    {φ : E → F} (hφ : Continuous φ) (k : K) (x : E) :
    ‖φ (k • x)‖ ≤ compactOrbitSup K φ x := by
  have hcont : Continuous (fun g : K ↦ ‖φ (g • x)‖) :=
    continuous_norm.comp (hφ.comp (continuous_id.smul continuous_const))
  exact le_csSup (isCompact_univ.image hcont).bddAbove (Set.mem_image_of_mem _ (Set.mem_univ k))

/-- Nonnegativity of `compactOrbitSup K φ x` when `K` is nonempty and compact
(`\label{thm:us-compact-orbit-properties}`). -/
theorem compactOrbitSup_nonneg (K : Type*) [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {E F : Type*} [TopologicalSpace E] [SMul K E] [ContinuousSMul K E]
    [SeminormedAddCommGroup F] {φ : E → F} (hφ : Continuous φ) (x : E) :
    0 ≤ compactOrbitSup K φ x := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  exact (norm_nonneg (φ (k₀ • x))).trans (norm_smul_le_compactOrbitSup hφ k₀ x)

/-- Exact `K`-invariance `compactOrbitSup K φ (g • x) = compactOrbitSup K φ x` for a group `K`
(`\label{thm:us-compact-orbit-properties}`). -/
@[simp]
theorem compactOrbitSup_smul (K : Type*) [Group K] {E F : Type*} [MulAction K E] [Norm F]
    (φ : E → F) (g : K) (x : E) :
    compactOrbitSup K φ (g • x) = compactOrbitSup K φ x := by
  unfold compactOrbitSup
  congr 1
  ext y
  constructor
  · rintro ⟨k, _, rfl⟩
    refine ⟨k * g, Set.mem_univ _, ?_⟩
    change ‖φ ((k * g) • x)‖ = ‖φ (k • (g • x))‖
    rw [mul_smul]
  · rintro ⟨k, _, rfl⟩
    refine ⟨k * g⁻¹, Set.mem_univ _, ?_⟩
    change ‖φ ((k * g⁻¹) • (g • x))‖ = ‖φ (k • x)‖
    rw [mul_smul, inv_smul_smul]

/-- Preservation of any radial upper bound `R` under `compactOrbitSup` for an isometric action
(`\label{thm:us-compact-orbit-properties}`). -/
theorem compactOrbitSup_le_of_radial (K : Type*) [Nonempty K] {E F : Type*}
    [SeminormedAddCommGroup E] [SMul K E] [SeminormedAddCommGroup F]
    (h_iso : ∀ (k : K) (x : E), ‖k • x‖ = ‖x‖) {φ : E → F} {R : E → ℝ}
    (h_rad : ∀ x y : E, ‖x‖ = ‖y‖ → R x = R y) (h_bound : ∀ x : E, ‖φ x‖ ≤ R x) (x : E) :
    compactOrbitSup K φ x ≤ R x := by
  unfold compactOrbitSup
  refine csSup_le (Set.univ_nonempty.image _) ?_
  rintro _ ⟨k, _, rfl⟩
  calc
    ‖φ (k • x)‖ ≤ R (k • x) := h_bound (k • x)
    _ = R x := h_rad (k • x) x (h_iso k x)

/-- Uniform Schwartz rapid-decay bound for `compactOrbitSup K φ` over an isometric compact orbit
(`\label{cor:us-schwartz-compact-orbit-envelope}`). -/
theorem compactOrbitSup_schwartz_rapid_decay (K : Type*) [Nonempty K] {d : ℕ}
    [SMul K (EuclideanSpace ℝ (Fin d))]
    (h_iso : ∀ (k : K) (x : EuclideanSpace ℝ (Fin d)), ‖k • x‖ = ‖x‖)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k_deg : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    compactOrbitSup K φ x * (1 + ‖x‖ ^ 2) ^ k_deg ≤ schwartzPolyBound φ k_deg := by
  have hle : compactOrbitSup K φ x ≤
      schwartzPolyBound φ k_deg * ((1 + ‖x‖ ^ 2) ^ k_deg)⁻¹ :=
    compactOrbitSup_le_of_radial K h_iso (fun _ _ huv ↦ by simp [huv])
      (norm_le_schwartzPolyBound_mul_inv φ k_deg) x
  exact (le_mul_inv_iff₀ (by positivity)).mp hle

/-- Canonical `K`-invariant factorizable Schwartz–Bruhat envelope associated to a Schwartz
function `φ` under a continuous norm-preserving action of a nonempty compact group `K`
(`\label{cor:us-schwartz-compact-orbit-envelope}`). -/
def schwartzOrbitBruhatEnvelope (K : Type*) [Group K] [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {d : ℕ} [MulAction K (EuclideanSpace ℝ (Fin d))]
    [ContinuousSMul K (EuclideanSpace ℝ (Fin d))]
    (h_iso : ∀ (k : K) (x : EuclideanSpace ℝ (Fin d)), ‖k • x‖ = ‖x‖)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {M : ℕ} (hM : 0 < M) (N : ℕ) {ξ₀ : Fin d → ℚ}
    (hξ₀ : ξ₀ ∈ fractionalLattice d M) : FactorizableBruhatEnvelope d where
  arch := compactOrbitSup K φ
  nonarch := latticeCosetIndicator d M N ξ₀
  arch_nonneg := compactOrbitSup_nonneg K φ.continuous
  arch_continuous := continuous_compactOrbitSup K φ.continuous
  arch_rapid_decay k :=
    ⟨schwartzPolyBound φ k, schwartzPolyBound_nonneg φ k,
      compactOrbitSup_schwartz_rapid_decay K h_iso φ k⟩
  nonarch_nonneg := latticeCosetIndicator_nonneg d M N ξ₀
  nonarch_supported :=
    ⟨M, 1, hM, zero_le_one, fun v ↦
      ⟨latticeCosetIndicator_le_one d M N ξ₀ v,
        latticeCosetIndicator_eq_zero_of_notMem hξ₀⟩⟩

/-- Uniform majorization of `‖φ (g • x)‖` by `schwartzOrbitBruhatEnvelope`
(`\label{cor:us-schwartz-compact-orbit-envelope}`). -/
theorem norm_smul_le_schwartzOrbitBruhatEnvelope (K : Type*) [Group K] [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] {d : ℕ} [MulAction K (EuclideanSpace ℝ (Fin d))]
    [ContinuousSMul K (EuclideanSpace ℝ (Fin d))]
    (h_iso : ∀ (k : K) (x : EuclideanSpace ℝ (Fin d)), ‖k • x‖ = ‖x‖)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {M : ℕ} (hM : 0 < M) (N : ℕ) {ξ₀ : Fin d → ℚ}
    (hξ₀ : ξ₀ ∈ fractionalLattice d M) (g : K) (x : EuclideanSpace ℝ (Fin d)) :
    ‖φ (g • x)‖ ≤ (schwartzOrbitBruhatEnvelope K h_iso φ hM N hξ₀).arch x :=
  norm_smul_le_compactOrbitSup φ.continuous g x

/-! ### 4. Schrödinger-Model Weil Action Under Siegel Levi Dilations and Unitary Isometries -/

/-- Scalar Siegel Levi Schrödinger action `(ω_m(a) φ)(x) = a^m * φ(a • x)` on `(Fin d → ℝ) → ℂ`
(`\label{def:us-weil-levi-action}`). -/
def weilLeviAction {d : ℕ} (m : ℕ) (a : ℝ) (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (a : ℂ) ^ m * φ (a • x)

/-- Rank-`n` diagonal Siegel Levi Schrödinger action `(∏ j, a_j^m) * Φ(fun j i ↦ a_j * x j i)`
(`\label{def:us-weil-levi-action}`). -/
def weilMultiLeviAction {n d₀ : ℕ} (m : ℕ) (a : Fin n → ℝ)
    (Φ : (Fin n → Fin d₀ → ℝ) → ℂ) (x : Fin n → Fin d₀ → ℝ) : ℂ :=
  (∏ j : Fin n, (a j : ℂ) ^ m) * Φ (fun j i ↦ a j * x j i)

/-- Joint Levi–unitary Schrödinger action `(ω_m(a, u) ψ)(x) = a^m * ψ(u⁻¹ (a • x))` on
`EuclideanSpace ℝ (Fin d)` (`\label{def:us-weil-levi-action}`). -/
def weilLeviUnitaryAction {d : ℕ} (m : ℕ) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (a : ℂ) ^ m * ψ (u.symm (a • x))

/-- Identity functoriality `weilLeviAction m 1 φ = φ` (`\label{prop:us-weil-levi-functorial}`). -/
@[simp]
theorem weilLeviAction_one {d : ℕ} (m : ℕ) (φ : (Fin d → ℝ) → ℂ) :
    weilLeviAction m 1 φ = φ := by
  ext x
  simp [weilLeviAction]

@[simp]
theorem weilLeviAction_zero_fn {d : ℕ} (m : ℕ) (a : ℝ) :
    weilLeviAction m a (0 : (Fin d → ℝ) → ℂ) = 0 := by
  ext x
  simp [weilLeviAction]

/-- Multiplicativity `weilLeviAction m (a * b) φ = weilLeviAction m a (weilLeviAction m b φ)`
(`\label{prop:us-weil-levi-functorial}`). -/
theorem weilLeviAction_mul {d : ℕ} (m : ℕ) (a b : ℝ) (φ : (Fin d → ℝ) → ℂ) :
    weilLeviAction m (a * b) φ = weilLeviAction m a (weilLeviAction m b φ) := by
  ext x
  simp only [weilLeviAction]
  have hsmul : b • (a • x) = (a * b) • x := by rw [smul_smul, mul_comm]
  rw [hsmul]
  push_cast
  rw [mul_pow, mul_assoc]

/-- Identity law for the rank-`n` diagonal Siegel Levi action
(`\label{prop:us-weil-levi-functorial}`). -/
@[simp]
theorem weilMultiLeviAction_one {n d₀ : ℕ} (m : ℕ) (Φ : (Fin n → Fin d₀ → ℝ) → ℂ) :
    weilMultiLeviAction m 1 Φ = Φ := by
  ext x
  simp [weilMultiLeviAction]

/-- Multiplicativity of the rank-`n` diagonal Siegel Levi action
(`\label{prop:us-weil-levi-functorial}`). -/
theorem weilMultiLeviAction_mul {n d₀ : ℕ} (m : ℕ) (a b : Fin n → ℝ)
    (Φ : (Fin n → Fin d₀ → ℝ) → ℂ) :
    weilMultiLeviAction m (a * b) Φ =
      weilMultiLeviAction m a (weilMultiLeviAction m b Φ) := by
  ext x
  simp only [weilMultiLeviAction, Pi.mul_apply]
  have harg : (fun j i ↦ b j * (a j * x j i)) = (fun j i ↦ (a j * b j) * x j i) := by
    ext j i
    ring
  rw [harg, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  rw [mul_pow]

/-- Identity law `weilLeviUnitaryAction m 1 (.refl ℝ _) ψ = ψ`
(`\label{prop:us-weil-levi-functorial}`). -/
@[simp]
theorem weilLeviUnitaryAction_one {d : ℕ} (m : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    weilLeviUnitaryAction m 1 (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) ψ = ψ := by
  ext x
  simp [weilLeviUnitaryAction]
  rfl

private lemma integral_comp_smul_fin {d : ℕ} {a : ℝ} (ha : 0 < a) (g : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, g (a • x) = (a ^ d)⁻¹ * ∫ x : Fin d → ℝ, g x := by
  have hemb : MeasurableEmbedding (fun x : Fin d → ℝ ↦ a • x) :=
    (Homeomorph.smul (Units.mk0 a ha.ne')).measurableEmbedding
  rw [← hemb.integral_map, Measure.map_addHaar_smul volume ha.ne']
  rw [Module.finrank_fin_fun ℝ, abs_inv, abs_pow, abs_of_pos ha]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma integral_comp_smul_euclidean {d : ℕ} {a : ℝ} (ha : 0 < a)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), g (a • x) =
      (a ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), g x := by
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin d) ↦ a • x) :=
    (Homeomorph.smul (Units.mk0 a ha.ne')).measurableEmbedding
  rw [← hemb.integral_map, Measure.map_addHaar_smul volume ha.ne']
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_pos ha]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- General Jacobian `L²` scaling of `weilLeviAction` on `Fin d → ℝ` for `a > 0`
(`\label{thm:us-weil-levi-unitarity}`). -/
theorem integral_norm_sq_weilLeviAction_general {d : ℕ} (m : ℕ) {a : ℝ} (ha : 0 < a)
    (φ : (Fin d → ℝ) → ℂ) :
    ∫ x : Fin d → ℝ, ‖weilLeviAction m a φ x‖ ^ 2 =
      a ^ (2 * m) * (a ^ d)⁻¹ * ∫ x : Fin d → ℝ, ‖φ x‖ ^ 2 := by
  have hpt : (fun x : Fin d → ℝ ↦ ‖weilLeviAction m a φ x‖ ^ 2) =
      (fun x : Fin d → ℝ ↦ a ^ (2 * m) * ‖φ (a • x)‖ ^ 2) := by
    ext x
    simp only [weilLeviAction, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    ring
  rw [hpt, integral_const_mul, integral_comp_smul_fin ha (fun y ↦ ‖φ y‖ ^ 2), mul_assoc]

/-- Exact `L²`-unitarity of the Schrödinger Siegel Levi action when `d = 2 * m` and `a > 0`,
via exact cancellation `a ^ (2 * m) * (a ^ (2 * m))⁻¹ = 1`
(`\label{thm:us-weil-levi-unitarity}`). -/
theorem integral_norm_sq_weilLeviAction (m : ℕ) {a : ℝ} (ha : 0 < a)
    (φ : (Fin (2 * m) → ℝ) → ℂ) :
    ∫ x : Fin (2 * m) → ℝ, ‖weilLeviAction m a φ x‖ ^ 2 =
      ∫ x : Fin (2 * m) → ℝ, ‖φ x‖ ^ 2 := by
  rw [integral_norm_sq_weilLeviAction_general m ha φ]
  rw [mul_inv_cancel₀ (pow_ne_zero (2 * m) ha.ne'), one_mul]

/-- Exact `L²`-unitarity of the joint Levi–unitary action `weilLeviUnitaryAction` on
`EuclideanSpace ℝ (Fin (2 * m))` for `a > 0` (`\label{thm:us-weil-levi-unitarity}`). -/
theorem integral_norm_sq_weilLeviUnitaryAction (m : ℕ) {a : ℝ} (ha : 0 < a)
    (u : EuclideanSpace ℝ (Fin (2 * m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)))
    (ψ : EuclideanSpace ℝ (Fin (2 * m)) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin (2 * m)), ‖weilLeviUnitaryAction m a u ψ x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin (2 * m)), ‖ψ x‖ ^ 2 := by
  have hpt : (fun x : EuclideanSpace ℝ (Fin (2 * m)) ↦ ‖weilLeviUnitaryAction m a u ψ x‖ ^ 2) =
      (fun x ↦ a ^ (2 * m) * ‖ψ (u.symm (a • x))‖ ^ 2) := by
    ext x
    simp only [weilLeviUnitaryAction, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ha.le]
    ring
  rw [hpt, integral_const_mul, integral_comp_smul_euclidean ha (fun z ↦ ‖ψ (u.symm z)‖ ^ 2)]
  have hu := u.symm.measurePreserving.integral_comp u.symm.toHomeomorph.measurableEmbedding
    (fun y ↦ ‖ψ y‖ ^ 2)
  change ∫ z : EuclideanSpace ℝ (Fin (2 * m)), ‖ψ (u.symm z)‖ ^ 2 =
    ∫ y : EuclideanSpace ℝ (Fin (2 * m)), ‖ψ y‖ ^ 2 at hu
  rw [hu, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * m) ha.ne'), one_mul]

/-- Pointwise radial majorant covariance under the joint Levi–unitary Weil action
(`\label{thm:us-weil-levi-unitarity}`). -/
theorem norm_weilLeviUnitaryAction_le_of_radial {d : ℕ} (m : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (u : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    (h_rad : ∀ x y : EuclideanSpace ℝ (Fin d), ‖x‖ = ‖y‖ → R x = R y)
    (h_maj : ∀ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ≤ R x)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖weilLeviUnitaryAction m a u ψ x‖ ≤ a ^ m * R (a • x) := by
  simp only [weilLeviUnitaryAction, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha m)
  exact (h_maj _).trans_eq (h_rad _ _ (u.symm.norm_map (a • x)))

/-- Exact `L¹` Jacobian scaling of a covarying Levi-dilated majorant `x ↦ a^m * R (a • x)`
(`\label{thm:us-weil-levi-unitarity}`). -/
theorem integral_weilLevi_radial_majorant {d : ℕ} (m : ℕ) {a : ℝ} (ha : 0 < a)
    (R : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), a ^ m * R (a • x) =
      a ^ m * (a ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), R x := by
  rw [integral_const_mul, integral_comp_smul_euclidean ha R, ← mul_assoc]

/-! ### 5. Hermitian-Space Unitary Invariance, Concrete Witnesses, and Sharpness -/

/-- Archimedean Gaussian profile `v ↦ exp(-b * (H.quadForm v : ℝ))` attached to the induced
rational quadratic form `H.quadForm` of a Hermitian space `(V, H)` over `(K, σ)`
(`\label{prop:us-hermitian-quad-invariance}`). -/
def hermitianGaussianProfile {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (b : ℝ) (v : V) : ℝ :=
  Real.exp (-b * (H.quadForm v : ℝ))

@[simp]
theorem hermitianGaussianProfile_zero {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (b : ℝ) :
    hermitianGaussianProfile H b 0 = 1 := by
  simp [hermitianGaussianProfile, HermitianSpace.quadForm_apply]

/-- Unitary invariance of `hermitianGaussianProfile` under any `K`-linear Hermitian isometry
(`\label{prop:us-hermitian-quad-invariance}`). -/
theorem hermitianGaussianProfile_isometry_invariant {K : Type*} [Field K] [Algebra ℚ K]
    {σ : K ≃ₐ[ℚ] K} {V : Type*} [AddCommGroup V] [Module K V] [Module ℚ V]
    [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) (b : ℝ) (f : V ≃ₗ[K] V)
    (hf : ∀ x y : V, H.form (f x) (f y) = H.form x y) (v : V) :
    hermitianGaussianProfile H b (f v) = hermitianGaussianProfile H b v := by
  simp [hermitianGaussianProfile, HermitianSpace.quadForm_apply, hf v v]

theorem archGaussian_rapid_decay {d : ℕ} {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      archGaussian d b x * (1 + ‖x‖ ^ 2) ^ k ≤ C := by
  let B₀ : ℝ := max 1 b⁻¹
  have hB₀_pos : 0 < B₀ := lt_max_of_lt_left zero_lt_one
  refine ⟨2 ^ k * (k.factorial : ℝ) * B₀ ^ k, by positivity, fun x ↦ ?_⟩
  have hterm_le : ∀ j : ℕ, j ≤ k →
      ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) ≤ (k.factorial : ℝ) * B₀ ^ k := by
    intro j hj
    have hfac_le : (j.factorial : ℝ) ≤ (k.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hj)
    have hpow_le := Real.pow_div_factorial_le_exp (b * ‖x‖ ^ 2) (by positivity) j
    have hj_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
    have hmul_exp : (b * ‖x‖ ^ 2) ^ j * Real.exp (-b * ‖x‖ ^ 2) ≤ (j.factorial : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg (-b * ‖x‖ ^ 2))
      have hsum : b * ‖x‖ ^ 2 + -b * ‖x‖ ^ 2 = 0 := by ring
      rw [← Real.exp_add, hsum, Real.exp_zero, div_mul_eq_mul_div] at h1
      exact (div_le_one hj_pos).mp h1
    have hb_pow : ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) ≤
        (b⁻¹) ^ j * (j.factorial : ℝ) := by
      have hrew : (b * ‖x‖ ^ 2) ^ j = b ^ j * ‖x‖ ^ (2 * j) := by rw [mul_pow, ← pow_mul]
      have hbp : 0 < b ^ j := pow_pos hb j
      calc
        ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) =
            (b⁻¹) ^ j * ((b * ‖x‖ ^ 2) ^ j * Real.exp (-b * ‖x‖ ^ 2)) := by
          rw [hrew, inv_pow]
          field_simp [hbp.ne']
        _ ≤ (b⁻¹) ^ j * (j.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hmul_exp (by positivity)
    have hB_pow : (b⁻¹) ^ j ≤ B₀ ^ k :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 b⁻¹) j).trans
        (pow_le_pow_right₀ (le_max_left 1 b⁻¹) hj)
    calc
      ‖x‖ ^ (2 * j) * Real.exp (-b * ‖x‖ ^ 2) ≤ (b⁻¹) ^ j * (j.factorial : ℝ) := hb_pow
      _ ≤ B₀ ^ k * (k.factorial : ℝ) :=
          mul_le_mul hB_pow hfac_le (by positivity) (by positivity)
      _ = (k.factorial : ℝ) * B₀ ^ k := mul_comm _ _
  have h1_max : (1 + ‖x‖ ^ 2) ^ k ≤ 2 ^ k * max 1 (‖x‖ ^ (2 * k)) := by
    rcases le_total ‖x‖ 1 with hx1 | hx1
    · have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      calc
        (1 + ‖x‖ ^ 2) ^ k ≤ (1 + 1) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * 1 := by ring
        _ ≤ 2 ^ k * max 1 (‖x‖ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hxsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      calc
        (1 + ‖x‖ ^ 2) ^ k ≤ (2 * ‖x‖ ^ 2) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖x‖ ^ (2 * k) := by rw [mul_pow, ← pow_mul]
        _ ≤ 2 ^ k * max 1 (‖x‖ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hmax_exp : max 1 (‖x‖ ^ (2 * k)) * archGaussian d b x ≤
      (k.factorial : ℝ) * B₀ ^ k := by
    rcases le_total 1 (‖x‖ ^ (2 * k)) with hmx | hmx
    · rw [max_eq_right hmx]
      exact hterm_le k le_rfl
    · rw [max_eq_left hmx, one_mul]
      have h0 := hterm_le 0 (Nat.zero_le k)
      rw [mul_zero, pow_zero, one_mul] at h0
      exact h0
  calc
    archGaussian d b x * (1 + ‖x‖ ^ 2) ^ k
      ≤ archGaussian d b x * (2 ^ k * max 1 (‖x‖ ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left h1_max (archGaussian_nonneg d b x)
    _ = 2 ^ k * (max 1 (‖x‖ ^ (2 * k)) * archGaussian d b x) := by ring
    _ ≤ 2 ^ k * ((k.factorial : ℝ) * B₀ ^ k) :=
        mul_le_mul_of_nonneg_left hmax_exp (by positivity)
    _ = 2 ^ k * (k.factorial : ℝ) * B₀ ^ k := by ring

/-- Concrete Gaussian factorizable Schwartz–Bruhat envelope pairing `archGaussian d b` (`b > 0`)
with `latticeCosetIndicator d M N ξ₀` (`\label{ex:us-gaussian-witnesses}`). -/
def gaussianBruhatEnvelope (d : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 0 < M) (N : ℕ)
    {ξ₀ : Fin d → ℚ} (hξ₀ : ξ₀ ∈ fractionalLattice d M) :
    FactorizableBruhatEnvelope d where
  arch := archGaussian d b
  nonarch := latticeCosetIndicator d M N ξ₀
  arch_nonneg := archGaussian_nonneg d b
  arch_continuous := continuous_archGaussian d b
  arch_rapid_decay := archGaussian_rapid_decay hb
  nonarch_nonneg := latticeCosetIndicator_nonneg d M N ξ₀
  nonarch_supported :=
    ⟨M, 1, hM, zero_le_one, fun v ↦
      ⟨latticeCosetIndicator_le_one d M N ξ₀ v,
        latticeCosetIndicator_eq_zero_of_notMem hξ₀⟩⟩

theorem isRadial_gaussianBruhatEnvelope (d : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 0 < M)
    (N : ℕ) {ξ₀ : Fin d → ℚ} (hξ₀ : ξ₀ ∈ fractionalLattice d M) :
    (gaussianBruhatEnvelope d hb hM N hξ₀).IsRadial :=
  fun _ _ hxy ↦ archGaussian_eq_of_norm_eq hxy

/-- Standard unit-mass Gaussian factorizable envelope `x ↦ exp(-π ‖x‖²)` on `ℝ²` (`d = 2`)
paired with the standard integer lattice indicator (`\label{ex:us-gaussian-witnesses}`). -/
def stdGaussianEnvelopeDim2 : FactorizableBruhatEnvelope 2 :=
  gaussianBruhatEnvelope 2 Real.pi_pos Nat.one_pos 1 (zero_mem_fractionalLattice 2 1)

/-- Standard unit-mass Gaussian factorizable envelope `x ↦ exp(-π ‖x‖²)` on `ℝ⁴` (`d = 4`)
paired with the standard integer lattice indicator (`\label{ex:us-gaussian-witnesses}`). -/
def stdGaussianEnvelopeDim4 : FactorizableBruhatEnvelope 4 :=
  gaussianBruhatEnvelope 4 Real.pi_pos Nat.one_pos 1 (zero_mem_fractionalLattice 4 1)

theorem isRadial_stdGaussianEnvelopeDim2 : stdGaussianEnvelopeDim2.IsRadial :=
  isRadial_gaussianBruhatEnvelope 2 Real.pi_pos Nat.one_pos 1 (zero_mem_fractionalLattice 2 1)

theorem isRadial_stdGaussianEnvelopeDim4 : stdGaussianEnvelopeDim4.IsRadial :=
  isRadial_gaussianBruhatEnvelope 4 Real.pi_pos Nat.one_pos 1 (zero_mem_fractionalLattice 4 1)

/-- Unit archimedean mass `∫ stdGaussianEnvelopeDim2.arch = 1` on `ℝ²`
(`\label{ex:us-gaussian-witnesses}`). -/
@[simp]
theorem integral_arch_stdGaussianEnvelopeDim2 :
    ∫ x : EuclideanSpace ℝ (Fin 2), stdGaussianEnvelopeDim2.arch x = 1 := by
  change ∫ x : EuclideanSpace ℝ (Fin 2), archGaussian 2 Real.pi x = 1
  rw [integral_archGaussian Real.pi_pos, div_self Real.pi_ne_zero, Real.one_rpow]

/-- Unit archimedean mass `∫ stdGaussianEnvelopeDim4.arch = 1` on `ℝ⁴`
(`\label{ex:us-gaussian-witnesses}`). -/
@[simp]
theorem integral_arch_stdGaussianEnvelopeDim4 :
    ∫ x : EuclideanSpace ℝ (Fin 4), stdGaussianEnvelopeDim4.arch x = 1 := by
  change ∫ x : EuclideanSpace ℝ (Fin 4), archGaussian 4 Real.pi x = 1
  rw [integral_archGaussian Real.pi_pos, div_self Real.pi_ne_zero, Real.one_rpow]

/-- Rational-damped Hermite–Gaussian factorizable envelope
`x ↦ (1 + ‖x‖²)⁻¹ * exp(-b ‖x‖²)` (`b > 0`) (`\label{ex:us-gaussian-witnesses}`). -/
def dampedGaussianBruhatEnvelope (d : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 0 < M) (N : ℕ)
    {ξ₀ : Fin d → ℚ} (hξ₀ : ξ₀ ∈ fractionalLattice d M) :
    FactorizableBruhatEnvelope d where
  arch x := (1 + ‖x‖ ^ 2)⁻¹ * archGaussian d b x
  nonarch := latticeCosetIndicator d M N ξ₀
  arch_nonneg x := mul_nonneg (by positivity) (archGaussian_nonneg d b x)
  arch_continuous :=
    (Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)).mul (continuous_archGaussian d b)
  arch_rapid_decay k := by
    obtain ⟨C, hC, hd⟩ := archGaussian_rapid_decay (d := d) hb k
    refine ⟨C, hC, fun x ↦ ?_⟩
    have hinv_le : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
    calc
      (1 + ‖x‖ ^ 2)⁻¹ * archGaussian d b x * (1 + ‖x‖ ^ 2) ^ k
        ≤ 1 * archGaussian d b x * (1 + ‖x‖ ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_le (archGaussian_nonneg d b x)) (by positivity)
      _ = archGaussian d b x * (1 + ‖x‖ ^ 2) ^ k := by ring
      _ ≤ C := hd x
  nonarch_nonneg := latticeCosetIndicator_nonneg d M N ξ₀
  nonarch_supported :=
    ⟨M, 1, hM, zero_le_one, fun v ↦
      ⟨latticeCosetIndicator_le_one d M N ξ₀ v,
        latticeCosetIndicator_eq_zero_of_notMem hξ₀⟩⟩

theorem isRadial_dampedGaussianBruhatEnvelope (d : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ}
    (hM : 0 < M) (N : ℕ) {ξ₀ : Fin d → ℚ} (hξ₀ : ξ₀ ∈ fractionalLattice d M) :
    (dampedGaussianBruhatEnvelope d hb hM N hξ₀).IsRadial := by
  intro x y hxy
  simp [dampedGaussianBruhatEnvelope, archGaussian_eq_of_norm_eq hxy, hxy]

theorem dampedGaussian_arch_le_gaussian (d : ℕ) {b : ℝ} (hb : 0 < b) {M : ℕ} (hM : 0 < M)
    (N : ℕ) {ξ₀ : Fin d → ℚ} (hξ₀ : ξ₀ ∈ fractionalLattice d M)
    (x : EuclideanSpace ℝ (Fin d)) :
    (dampedGaussianBruhatEnvelope d hb hM N hξ₀).arch x ≤
      (gaussianBruhatEnvelope d hb hM N hξ₀).arch x := by
  change (1 + ‖x‖ ^ 2)⁻¹ * archGaussian d b x ≤ archGaussian d b x
  have hinv_le : (1 + ‖x‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])
  simpa using mul_le_mul_of_nonneg_right hinv_le (archGaussian_nonneg d b x)

/-! ### 6. Sharpness Counterexample Over the Non-Compact Positive Dilation Group -/

/-- Over the non-compact multiplicative dilation group `{a : ℝ // 0 < a}`, the orbit supremum
of the standard Gaussian `t ↦ exp(-π t²)` equals `1` at every point `x : ℝ`
(`\label{thm:us-noncompact-dilation-sharpness}`). -/
theorem sSup_posDilation_gaussian_eq_one (x : ℝ) :
    sSup {Real.exp (-Real.pi * (a.1 * x) ^ 2) | a : {a : ℝ // 0 < a}} = 1 := by
  set S : Set ℝ := {Real.exp (-Real.pi * (a.1 * x) ^ 2) | a : {a : ℝ // 0 < a}}
  have hne : S.Nonempty := ⟨Real.exp (-Real.pi * ((1 : ℝ) * x) ^ 2), ⟨⟨1, zero_lt_one⟩, rfl⟩⟩
  have hle_one : ∀ y ∈ S, y ≤ 1 := by
    rintro y ⟨a, rfl⟩
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos.le, sq_nonneg (a.1 * x)]
  have hbdd : BddAbove S := ⟨1, hle_one⟩
  apply le_antisymm (csSup_le hne hle_one)
  have hseq_le : ∀ n : ℕ,
      Real.exp (-Real.pi * ((1 / ((n : ℝ) + 1)) * x) ^ 2) ≤ sSup S := fun n ↦
    le_csSup hbdd ⟨⟨1 / ((n : ℝ) + 1), by positivity⟩, rfl⟩
  have htend : Tendsto (fun n : ℕ ↦
      Real.exp (-Real.pi * ((1 / ((n : ℝ) + 1)) * x) ^ 2)) atTop (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (-Real.pi * (t * x) ^ 2)) := by fun_prop
    have hc := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : -Real.pi * ((0 : ℝ) * x) ^ 2 = 0 := by ring
    rw [h0, Real.exp_zero] at hc
    exact hc
  exact le_of_tendsto' htend hseq_le

/-- The constant function `x ↦ (1 : ℝ)` is not Lebesgue integrable on `ℝ`
(`\label{thm:us-noncompact-dilation-sharpness}`). -/
theorem not_integrable_const_one_real : ¬ Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  rw [integrable_const_iff]
  rintro (h1 | hfin)
  · exact one_ne_zero h1
  · have hlt : (volume : Measure ℝ) Set.univ < ⊤ := measure_lt_top volume Set.univ
    rw [Real.volume_univ] at hlt
    exact lt_irrefl ⊤ hlt

/-- Sharpness of compactness in Weil's uniform majorant lemma: the `{a : ℝ // 0 < a}`-dilation
supremum of the Gaussian `t ↦ exp(-π t²)` is not Lebesgue integrable on `ℝ`
(`\label{thm:us-noncompact-dilation-sharpness}`). -/
theorem not_integrable_sSup_posDilation_gaussian :
    ¬ Integrable (fun x : ℝ ↦
      sSup {Real.exp (-Real.pi * (a.1 * x) ^ 2) | a : {a : ℝ // 0 < a}}) volume := by
  have hfn : (fun x : ℝ ↦
      sSup {Real.exp (-Real.pi * (a.1 * x) ^ 2) | a : {a : ℝ // 0 < a}}) =
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    funext sSup_posDilation_gaussian_eq_one
  rw [hfn]
  exact not_integrable_const_one_real

end UnitaryShimura.SchwartzMajorant
