module

public import PaperLib.Analysis.SeipSamplingInterpolation.SamplingSufficiency
public import Mathlib.Algebra.Module.ZLattice.Covolume

import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice

/-!
# Planar Lattice Sampling, Interpolation, and Covolume Dichotomy in Bargmann–Fock Space

Combining planar lattice Beurling densities (`PlanarLattice`), critical Nyquist–Beurling necessity
and uniqueness (`CriticalDensity`), and quantitative Delone sampling and Schur interpolation
sufficiency (`SamplingSufficiency`), this module establishes:
1. **Square-lattice phase regimes** on `(Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)`:
   - Subcritical (`√(π / α) < ‖a‖`): non-sampling, and infinite interpolating sets whenever
     `√(18 / α) ≤ ‖a‖`.
   - Supercritical (`0 < ‖a‖ < √(π / α)`): uniqueness, non-interpolation, and infinite sampling sets
     below the explicit scale `deloneSamplingRadius α 2 / 2 > 0`.
2. **General `ZLattice` covolume dichotomy** for any full `ℤ`-lattice `L : Submodule ℤ ℂ`
   (`[DiscreteTopology L] [IsZLattice ℝ L]`): non-sampling when `π / α < ZLattice.covolume L`,
   uniqueness and non-interpolation when `ZLattice.covolume L < π / α`, and the Beurling-density
   necessary condition `ZLattice.covolume L = π / α` for coherent-state Riesz bases.

## Main declarations

- Scaled Gaussian square-lattice phase regimes (`Complex`):
  `not_isSamplingSet_bargmannFock_span_int_I_mul`,
  `isInterpolatingSet_bargmannFock_span_int_I_mul`,
  `infinite_and_exists_isInterpolatingSet_bargmannFock_span_int_I_mul`,
  `eq_zero_of_mapsTo_zero_span_int_I_mul`,
  `not_isInterpolatingSet_bargmannFock_span_int_I_mul`,
  `isSamplingSet_bargmannFock_span_int_I_mul_of_norm_le`,
  `exists_scale_isSamplingSet_bargmannFock_span_int_I_mul`.
- General `ZLattice` covolume dichotomy (`Complex`):
  `not_isSamplingSet_bargmannFock_zLattice`, `eq_zero_of_mapsTo_zero_zLattice`,
  `not_isInterpolatingSet_bargmannFock_zLattice`,
  `covolume_eq_pi_div_of_isRieszBasis_zLattice`.
-/

public noncomputable section

open MeasureTheory Metric Set
open scoped Real

namespace Complex

/-! ### 1. Square-Lattice Phase Regimes -/

section SquareLatticeRegimes

variable {α : ℝ} [hα : Fact (0 < α)]

/-- **Subcritical non-sampling**: when `√(π / α) < ‖a‖`, the scaled Gaussian lattice
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is not an `(A, B)`-sampling set for
`BargmannFockSpace α` for any `A, B : ℝ`. -/
theorem not_isSamplingSet_bargmannFock_span_int_I_mul {a : ℂ}
    (ha : Real.sqrt (Real.pi / α) < ‖a‖) (A B : ℝ) :
    ¬ RKHS.IsSamplingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) A B := by
  have hpos : 0 < α := hα.out
  have hsqrt_pos : 0 < Real.sqrt (π / α) := Real.sqrt_pos.mpr (by positivity)
  have ha_pos : 0 < ‖a‖ := hsqrt_pos.trans ha
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  intro hs
  have hle := div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs
  rw [lowerBeurlingDensity_span_int_I_mul ha_ne, inv_pow] at hle
  have hsq : π / α < ‖a‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ ha hsqrt_pos.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hlt : (‖a‖ ^ 2)⁻¹ < α / π := by
    have hinv := inv_strictAnti₀ (by positivity : 0 < π / α) hsq
    rwa [inv_div] at hinv
  exact hlt.not_ge hle

/-- **Quantitative subcritical square-lattice interpolation**: when `√(18 / α) ≤ ‖a‖`, the scaled
Gaussian lattice `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is an explicit
`(√(1 - fockSchurRatio α ‖a‖))⁻¹`-interpolating set for `BargmannFockSpace α`. -/
theorem isInterpolatingSet_bargmannFock_span_int_I_mul {a : ℂ} (ha : Real.sqrt (18 / α) ≤ ‖a‖) :
    RKHS.IsInterpolatingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ)
      ((Real.sqrt (1 - fockSchurRatio α ‖a‖))⁻¹) := by
  have hpos : 0 < α := hα.out
  have hsqrt_pos : 0 < Real.sqrt (18 / α) := Real.sqrt_pos.mpr (by positivity)
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (hsqrt_pos.trans_le ha).ne'
  have h18 : 18 ≤ α * ‖a‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ hsqrt_pos.le ha 2
    rw [Real.sq_sqrt (by positivity), div_le_iff₀ hpos, mul_comm] at hsq
    exact hsq
  exact isInterpolatingSet_bargmannFock_of_eighteen_le h18
    (isUniformlyDiscreteWith_span_int_I_mul ha_ne)

/-- For `√(18 / α) ≤ ‖a‖`, the scaled Gaussian lattice is infinite and an interpolating set for
`BargmannFockSpace α`. -/
theorem infinite_and_exists_isInterpolatingSet_bargmannFock_span_int_I_mul {a : ℂ}
    (ha : Real.sqrt (18 / α) ≤ ‖a‖) :
    (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ).Infinite ∧
      ∃ M : ℝ, RKHS.IsInterpolatingSet (BargmannFockSpace α)
        (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) M := by
  have hpos : 0 < α := hα.out
  have ha_pos : 0 < ‖a‖ := (Real.sqrt_pos.mpr (by positivity)).trans_le ha
  exact ⟨infinite_span_int_I_mul (norm_ne_zero_iff.mp ha_pos.ne'), _,
    isInterpolatingSet_bargmannFock_span_int_I_mul ha⟩

private lemma div_pi_lt_inv_norm_sq_of_lt_sqrt {α : ℝ} (hα : 0 < α) {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < Real.sqrt (Real.pi / α)) : α / Real.pi < ‖a‖⁻¹ ^ 2 := by
  have hsq : ‖a‖ ^ 2 < π / α := by
    have h1 := pow_lt_pow_left₀ ha ha₀.le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hinv := inv_strictAnti₀ (sq_pos_of_pos ha₀) hsq
  rwa [inv_div, ← inv_pow] at hinv

/-- **Supercritical uniqueness**: when `0 < ‖a‖ < √(π / α)`, any `f : BargmannFockSpace α`
vanishing on `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is identically zero. -/
theorem eq_zero_of_mapsTo_zero_span_int_I_mul {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < Real.sqrt (Real.pi / α)) {f : BargmannFockSpace α}
    (hf : ∀ z ∈ (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ), f z = 0) : f = 0 := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha₀.ne'
  refine eq_zero_of_div_pi_lt_lowerBeurlingDensity (hasBoundedDiskCounts_span_int_I_mul ha_ne) ?_ hf
  rw [lowerBeurlingDensity_span_int_I_mul ha_ne]
  exact div_pi_lt_inv_norm_sq_of_lt_sqrt hα.out ha₀ ha

/-- **Supercritical non-interpolation**: when `0 < ‖a‖ < √(π / α)`, the scaled Gaussian lattice
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is not an `M`-interpolating set for
`BargmannFockSpace α` for any `M : ℝ`. -/
theorem not_isInterpolatingSet_bargmannFock_span_int_I_mul {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ < Real.sqrt (Real.pi / α)) (M : ℝ) :
    ¬ RKHS.IsInterpolatingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) M := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha₀.ne'
  intro hi
  have hle := upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock hi
  rw [upperBeurlingDensity_span_int_I_mul ha_ne] at hle
  exact (div_pi_lt_inv_norm_sq_of_lt_sqrt hα.out ha₀ ha).not_ge hle

/-- **Explicit supercritical square-lattice sampling**: if `0 < ‖a‖ ≤ deloneSamplingRadius α 2 / 2`,
`Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is an `(A, B)`-sampling set for
`BargmannFockSpace α`. -/
theorem isSamplingSet_bargmannFock_span_int_I_mul_of_norm_le {a : ℂ} (ha₀ : 0 < ‖a‖)
    (ha : ‖a‖ ≤ deloneSamplingRadius α 2 / 2) :
    ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) A B := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha₀.ne'
  have hsep : Metric.IsUniformlyDiscreteWith ((2 * ‖a‖) / 2)
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) := by
    rw [mul_div_cancel_left₀ ‖a‖ two_ne_zero]
    exact isUniformlyDiscreteWith_span_int_I_mul ha_ne
  exact isSamplingSet_bargmannFock_of_isCover one_le_two (by positivity : 0 < 2 * ‖a‖)
    (by linarith) hsep (isCover_span_int_I_mul ha_ne)

/-- **Existential supercritical square-lattice sampling**: there exists `a₀ > 0` such that for all
`a : ℂ` with `0 < ‖a‖ ≤ a₀`, `Submodule.span ℤ ({a, Complex.I * a} : Set ℂ)` is an infinite
sampling set for `BargmannFockSpace α`. -/
theorem exists_scale_isSamplingSet_bargmannFock_span_int_I_mul :
    ∃ a₀ > 0, ∀ a : ℂ, 0 < ‖a‖ → ‖a‖ ≤ a₀ →
      (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ).Infinite ∧
        ∃ A B : ℝ, RKHS.IsSamplingSet (BargmannFockSpace α)
          (Submodule.span ℤ ({a, Complex.I * a} : Set ℂ) : Set ℂ) A B :=
  ⟨deloneSamplingRadius α 2 / 2, half_pos (deloneSamplingRadius_pos hα.out zero_lt_two),
    fun _ ha₀ ha ↦ ⟨infinite_span_int_I_mul (norm_ne_zero_iff.mp ha₀.ne'),
      isSamplingSet_bargmannFock_span_int_I_mul_of_norm_le ha₀ ha⟩⟩

end SquareLatticeRegimes

/-! ### 2. General `ZLattice` Covolume Dichotomy -/

section ZLatticeDichotomy

variable {α : ℝ} [hα : Fact (0 < α)] (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A full `ℤ`-lattice `L : Submodule ℤ ℂ` with `π / α < ZLattice.covolume L` cannot be a sampling
set for `BargmannFockSpace α`. -/
theorem not_isSamplingSet_bargmannFock_zLattice (hcov : Real.pi / α < ZLattice.covolume L)
    (A B : ℝ) : ¬ RKHS.IsSamplingSet (BargmannFockSpace α) (L : Set ℂ) A B := by
  have hpos : 0 < α := hα.out
  intro hs
  have hle := div_pi_le_lowerBeurlingDensity_of_isSamplingSet_bargmannFock hs
  rw [lowerBeurlingDensity_zLattice L] at hle
  have hinv := inv_strictAnti₀ (by positivity : 0 < π / α) hcov
  rw [inv_div] at hinv
  exact hinv.not_ge hle

/-- Every full `ℤ`-lattice `L : Submodule ℤ ℂ` with `ZLattice.covolume L < π / α` is a uniqueness
set for `BargmannFockSpace α`. -/
theorem eq_zero_of_mapsTo_zero_zLattice (hcov : ZLattice.covolume L < Real.pi / α)
    {f : BargmannFockSpace α} (hf : ∀ z ∈ (L : Set ℂ), f z = 0) : f = 0 := by
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hinv := inv_strictAnti₀ hcov_pos hcov
  rw [inv_div] at hinv
  refine eq_zero_of_div_pi_lt_lowerBeurlingDensity (hasBoundedDiskCounts_zLattice L) ?_ hf
  rwa [lowerBeurlingDensity_zLattice L]

/-- A full `ℤ`-lattice `L : Submodule ℤ ℂ` with `ZLattice.covolume L < π / α` cannot be an
interpolating set for `BargmannFockSpace α`. -/
theorem not_isInterpolatingSet_bargmannFock_zLattice (hcov : ZLattice.covolume L < Real.pi / α)
    (M : ℝ) : ¬ RKHS.IsInterpolatingSet (BargmannFockSpace α) (L : Set ℂ) M := by
  have hcov_pos : 0 < ZLattice.covolume L := ZLattice.covolume_pos L volume
  have hinv := inv_strictAnti₀ hcov_pos hcov
  rw [inv_div] at hinv
  intro hi
  have hle := upperBeurlingDensity_le_div_pi_of_isInterpolatingSet_bargmannFock hi
  rw [upperBeurlingDensity_zLattice L] at hle
  exact hinv.not_ge hle

/-- **Critical lattice covolume necessary condition**: if `(fockNormKernel α x)_{x ∈ L}` forms a
Riesz basis of `BargmannFockSpace α` for a full `ℤ`-lattice `L : Submodule ℤ ℂ`, then
`ZLattice.covolume L = π / α`.

This is the Beurling-density necessary condition obtained by pinching upper and lower densities;
the full Lyubarskii–Seip / Balian–Low phenomenon excludes lattice Riesz bases even at the critical
covolume `ZLattice.covolume L = π / α`. -/
theorem covolume_eq_pi_div_of_isRieszBasis_zLattice {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis ℂ (fun x : (L : Set ℂ) ↦ fockNormKernel α x) A B) :
    ZLattice.covolume L = Real.pi / α := by
  have hd := (beurlingDensity_eq_div_pi_of_isRieszBasis_fockNormKernel hb).1
  rw [lowerBeurlingDensity_zLattice L, ← inv_div] at hd
  exact inv_injective hd

end ZLatticeDichotomy

end Complex
