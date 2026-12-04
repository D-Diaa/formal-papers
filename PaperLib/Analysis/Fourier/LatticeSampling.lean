module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Shifted-Box Fourier Expansions, Lattice Counting, and Sampling Bounds

Orthonormal Fourier expansions with shifted frequencies on symmetric cubes `(-R, R)^d`,
shift-uniform lattice counting and dyadic tail estimates, and quantitative weighted lattice
sampling inequalities for compactly supported functions in `H^s(ℝ^d)` (`s > d / 2`) and
`L^{m, 1}(ℝ^d)` (`m > d`).

## Main declarations

* Shifted-box basis & Parseval: `FourierSampling.cubeDomain`, `FourierSampling.shiftedFreq`,
  `FourierSampling.shiftedFreqSq`, `FourierSampling.shiftedChar`, `FourierSampling.shiftedCoeff`,
  `FourierSampling.integral_shiftedChar_mul_star_shiftedChar`,
  `FourierSampling.hasSum_norm_sq_shiftedCoeff`,
  `FourierSampling.tsum_norm_sq_shiftedCoeff_eq_integral`,
  `FourierSampling.ae_eq_tsum_shiftedCoeff_of_summable`,
  `FourierSampling.eLpNorm_infty_le_tsum_shiftedCoeff`.
* Lattice counting & tails: `FourierSampling.card_shiftedFreq_le_bound`,
  `FourierSampling.tsum_rpow_neg_shiftedFreq_le`,
  `FourierSampling.exists_tsum_one_add_shiftedFreqSq_rpow_neg_le`,
  `FourierSampling.summable_one_add_shiftedFreqSq_rpow_neg`.
* Sampling & `d = 3` witness: `FourierSampling.toBoxFun`,
  `FourierSampling.cubeBall_subset_cubeDomain`, `FourierSampling.MemFourierWeightedL1`,
  `FourierSampling.fourierWeightedL1Norm`, `FourierSampling.exists_latticeSampling_sobolev_bound`,
  `FourierSampling.exists_latticeSampling_fourierL1_bound`, `FourierSampling.bumpSample3`,
  `FourierSampling.shiftedCoeff_bumpSample3_ne_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

namespace FourierSampling

/-! ### 1. Shifted-Box Geometry, Characters, and Parseval Theory -/

section ShiftedBasis

/-- The open symmetric cube `(-R, R)^d` in `Fin d → ℝ`. -/
def cubeDomain (d : ℕ) (R : ℝ) : Set (Fin d → ℝ) :=
  PeriodicBox.boxDomain (fun _ ↦ -R) (fun _ ↦ R)

theorem cubeDomain_def (d : ℕ) (R : ℝ) :
    cubeDomain d R = PeriodicBox.boxDomain (fun _ ↦ -R) (fun _ ↦ R) := by rfl

@[simp] theorem mem_cubeDomain {d : ℕ} {R : ℝ} {x : Fin d → ℝ} :
    x ∈ cubeDomain d R ↔ ∀ j, -R < x j ∧ x j < R := by simp [cubeDomain_def]

/-- The open symmetric cube `cubeDomain d R` is measurable. -/
theorem measurableSet_cubeDomain (d : ℕ) (R : ℝ) : MeasurableSet (cubeDomain d R) :=
  PeriodicBox.measurableSet_boxDomain _ _

/-- The open symmetric cube `cubeDomain d R` is open. -/
theorem isOpen_cubeDomain (d : ℕ) (R : ℝ) : IsOpen (cubeDomain d R) :=
  PeriodicBox.isOpen_boxDomain _ _

/-- When `0 < R`, the Lebesgue measure of `cubeDomain d R` is `(2 * R) ^ d`. -/
theorem volume_cubeDomain {d : ℕ} {R : ℝ} (hR : 0 < R) :
    volume (cubeDomain d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [cubeDomain_def, PeriodicBox.volume_boxDomain (fun _ ↦ by linarith)]
  congr 1; simp [two_mul, sub_neg_eq_add]

/-- The `j`-th shifted angular frequency `π / R * (k j + σ j)` on `(-R, R)^d`. -/
def shiftedFreq {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) : ℝ :=
  Real.pi / R * ((k j : ℝ) + σ j)

theorem shiftedFreq_def {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) (j : Fin d) :
    shiftedFreq R σ k j = Real.pi / R * ((k j : ℝ) + σ j) := by rfl

/-- Squared Euclidean norm `∑ j, shiftedFreq R σ k j ^ 2` of the shifted frequency vector. -/
def shiftedFreqSq {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d, shiftedFreq R σ k j ^ 2

theorem shiftedFreqSq_def {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) :
    shiftedFreqSq R σ k = ∑ j : Fin d, shiftedFreq R σ k j ^ 2 := by rfl

/-- `shiftedFreqSq R σ k` is nonnegative. -/
theorem shiftedFreqSq_nonneg {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) :
    0 ≤ shiftedFreqSq R σ k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The `L²`-normalized shifted Fourier character on `(-R, R)^d`. -/
def shiftedChar {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((∑ j : Fin d, shiftedFreq R σ k j * x j : ℝ) : ℂ))

theorem shiftedChar_def {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
    shiftedChar R σ k x = (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((∑ j : Fin d, shiftedFreq R σ k j * x j : ℝ) : ℂ)) := by rfl

/-- Each shifted character `shiftedChar R σ k` is continuous on `Fin d → ℝ`. -/
theorem continuous_shiftedChar {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) :
    Continuous (shiftedChar R σ k) :=
  continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ
      fun j _ ↦ continuous_const.mul (continuous_apply j)))))

/-- When `0 < R`, `‖shiftedChar R σ k x‖ = (2 * R) ^ (-(d : ℝ) / 2)`. -/
@[simp] theorem norm_shiftedChar {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    (k : Fin d → ℤ) (x : Fin d → ℝ) : ‖shiftedChar R σ k x‖ = (2 * R) ^ (-(d : ℝ) / 2) := by
  rw [shiftedChar_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The `k`-th shifted Fourier coefficient of `f` on `cubeDomain d R`. -/
def shiftedCoeff {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x in cubeDomain d R, f x * starRingEnd ℂ (shiftedChar R σ k x)

theorem shiftedCoeff_def {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    shiftedCoeff R σ f k =
      ∫ x in cubeDomain d R, f x * starRingEnd ℂ (shiftedChar R σ k x) := by rfl

private lemma finiteMeasure_cubeDomain {d : ℕ} {R : ℝ} (hR : 0 < R) :
    IsFiniteMeasure (volume.restrict (cubeDomain d R)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cubeDomain hR]; exact ENNReal.ofReal_lt_top⟩

private theorem shiftedCoeff_sub {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubeDomain d R)))
    (hg : MemLp g 2 (volume.restrict (cubeDomain d R))) (k : Fin d → ℤ) :
    shiftedCoeff R σ (f - g) k = shiftedCoeff R σ f k - shiftedCoeff R σ g k := by
  have := finiteMeasure_cubeDomain (d := d) hR
  have hcb (h : (Fin d → ℝ) → ℂ) (hh : MemLp h 2 (volume.restrict (cubeDomain d R))) :
      Integrable (fun x ↦ h x * starRingEnd ℂ (shiftedChar R σ k x))
        (volume.restrict (cubeDomain d R)) := by
    have h1 := hh.integrable one_le_two
    refine (h1.norm.const_mul ((2 * R) ^ (-(d : ℝ) / 2))).mono' (h1.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp (continuous_shiftedChar R σ k)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_conj, norm_shiftedChar hR, mul_comm])
  rw [shiftedCoeff_def, shiftedCoeff_def, shiftedCoeff_def, ← integral_sub (hcb f hf) (hcb g hg)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sub_mul])

private def modPhase {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (x : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j : Fin d, (Real.pi / R * σ j) * x j : ℝ) : ℂ))

private def phaseConst {d : ℕ} (R : ℝ) (k : Fin d → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((∑ j : Fin d, (Real.pi / R * (k j : ℝ)) * R : ℝ) : ℂ))

private theorem norm_modPhase {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (x : Fin d → ℝ) :
    ‖modPhase R σ x‖ = 1 := by rw [modPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem norm_phaseConst {d : ℕ} (R : ℝ) (k : Fin d → ℤ) : ‖phaseConst R k‖ = 1 := by
  rw [phaseConst, show -Complex.I * ((∑ j : Fin d, (Real.pi / R * (k j : ℝ)) * R : ℝ) : ℂ) =
      ((-(∑ j : Fin d, (Real.pi / R * (k j : ℝ)) * R : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private theorem boxVol_cube {d : ℕ} {R : ℝ} (hR : 0 < R) :
    PeriodicBox.boxVol (fun _ : Fin d ↦ R - -R) = (2 * R) ^ d := by
  rw [PeriodicBox.boxVol_eq_prod (fun _ ↦ by linarith)]; simp [two_mul, sub_neg_eq_add]

private theorem boxChar_cube_eq {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    (k : Fin d → ℤ) (x : Fin d → ℝ) :
    shiftedChar R σ k x = (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      phaseConst R k * modPhase R σ x * PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k x := by
  have hfreq (j : Fin d) :
      PeriodicBox.freq (fun _ : Fin d ↦ R - -R) k j = Real.pi / R * (k j : ℝ) := by
    rw [PeriodicBox.freq_of_pos (by linarith : 0 < R - -R)]; ring
  rw [shiftedChar_def, phaseConst, modPhase, PeriodicBox.boxChar_def]
  simp_rw [hfreq, sub_neg_eq_add]
  rw [mul_assoc (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ), mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  have hsum : (∑ j : Fin d, shiftedFreq R σ k j * x j) =
      -(∑ j : Fin d, Real.pi / R * (k j : ℝ) * R) + ((∑ j : Fin d, Real.pi / R * σ j * x j) +
        ∑ j : Fin d, Real.pi / R * (k j : ℝ) * (x j + R)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [shiftedFreq_def]; ring
  rw [show ((∑ j : Fin d, shiftedFreq R σ k j * x j : ℝ) : ℂ) =
      -((∑ j : Fin d, Real.pi / R * (k j : ℝ) * R : ℝ) : ℂ) +
        (((∑ j : Fin d, Real.pi / R * σ j * x j : ℝ) : ℂ) +
          ((∑ j : Fin d, Real.pi / R * (k j : ℝ) * (x j + R) : ℝ) : ℂ)) from
    by exact_mod_cast hsum]; ring

private theorem shiftedCoeff_eq_boxFourierCoeff {d : ℕ} {R : ℝ} (hR : 0 < R)
    (σ : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (k : Fin d → ℤ) :
    shiftedCoeff R σ f k = (((2 * R : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      starRingEnd ℂ (phaseConst R k) * PeriodicBox.boxFourierCoeff (fun _ ↦ -R) (fun _ ↦ R)
        (fun x ↦ f x * starRingEnd ℂ (modPhase R σ x)) k := by
  have h2R : 0 < 2 * R := by linarith
  have hpowC : (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * R : ℝ) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * (((2 * R) ^ d : ℝ) : ℂ)⁻¹ := by
    exact_mod_cast (show (2 * R) ^ (-(d : ℝ) / 2) = (2 * R) ^ ((d : ℝ) / 2) * ((2 * R) ^ d)⁻¹
      by rw [← Real.rpow_natCast (2 * R) d, ← Real.rpow_neg h2R.le, ← Real.rpow_add h2R]
         congr 1; ring)
  rw [shiftedCoeff_def, PeriodicBox.boxFourierCoeff_def, cubeDomain_def, boxVol_cube hR]
  have hint : (∫ x in PeriodicBox.boxDomain (fun _ ↦ -R) (fun _ ↦ R),
        f x * starRingEnd ℂ (shiftedChar R σ k x)) =
      (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ (phaseConst R k) *
        ∫ x in PeriodicBox.boxDomain (fun _ ↦ -R) (fun _ ↦ R),
          (f x * starRingEnd ℂ (modPhase R σ x)) *
            starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k x) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [boxChar_cube_eq hR σ k x]; simp only [map_mul, Complex.conj_ofReal]; ring
  rw [hint, hpowC]; push_cast; ring

private lemma boxFourierCoeff_boxChar_cube {d : ℕ} {R : ℝ} (hR : 0 < R) (k m : Fin d → ℤ) :
    PeriodicBox.boxFourierCoeff (fun _ ↦ -R) (fun _ ↦ R)
      (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k) m = if m = k then 1 else 0 := by
  have hab : ∀ _j : Fin d, (-R : ℝ) < R := fun _ ↦ by linarith
  let u := PeriodicBox.single (fun _ : Fin d ↦ R - -R) 0 k 1
  have hu : PeriodicBox.boxFourierCoeff (fun _ ↦ -R) (fun _ ↦ R)
      (PeriodicBox.toL2 (fun _ ↦ -R) (fun _ ↦ R) hab u) m = if m = k then 1 else 0 := by
    rw [PeriodicBox.boxFourierCoeff_toL2, PeriodicBox.single_coeff]
  rw [← hu, PeriodicBox.boxFourierCoeff_def, PeriodicBox.boxFourierCoeff_def]; congr 1
  refine integral_congr_ae ((PeriodicBox.toL2_single _ _ hab k 1).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, one_mul]

/-- Orthonormality of the shifted Fourier characters on `cubeDomain d R`. -/
theorem integral_shiftedChar_mul_star_shiftedChar {d : ℕ} {R : ℝ} (hR : 0 < R)
    (σ : Fin d → ℝ) (k m : Fin d → ℤ) :
    ∫ x in cubeDomain d R, shiftedChar R σ k x * starRingEnd ℂ (shiftedChar R σ m x) =
      if m = k then 1 else 0 := by
  have hmod (x : Fin d → ℝ) : modPhase R σ x * starRingEnd ℂ (modPhase R σ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_modPhase, one_pow, Complex.ofReal_one]
  have hne : (((2 * R) ^ d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (by linarith : 0 < 2 * R) d).ne'
  have hbox_int : ∫ x in cubeDomain d R,
      PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k x *
        starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) m x) =
      (((2 * R) ^ d : ℝ) : ℂ) * (if m = k then 1 else 0) := by
    rw [← boxFourierCoeff_boxChar_cube hR k m, PeriodicBox.boxFourierCoeff_def, cubeDomain_def,
      boxVol_cube hR, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hint :
      (∫ x in cubeDomain d R, shiftedChar R σ k x * starRingEnd ℂ (shiftedChar R σ m x)) =
        ((((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ 2 * phaseConst R k *
          starRingEnd ℂ (phaseConst R m)) *
          ∫ x in cubeDomain d R, PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k x *
            starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) m x) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [boxChar_cube_eq hR σ k x, boxChar_cube_eq hR σ m x]
    simp only [map_mul, Complex.conj_ofReal]
    calc _ = (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ 2 * phaseConst R k *
          starRingEnd ℂ (phaseConst R m) * (modPhase R σ x * starRingEnd ℂ (modPhase R σ x)) *
          (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) k x *
            starRingEnd ℂ (PeriodicBox.boxChar (fun _ ↦ -R) (fun _ ↦ R) m x)) := by ring
      _ = _ := by rw [hmod x, mul_one]
  rw [hint, hbox_int]
  split_ifs with hmk
  · subst hmk
    have hpc : phaseConst R m * starRingEnd ℂ (phaseConst R m) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phaseConst, one_pow, Complex.ofReal_one]
    have hpowC : (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ 2 * (((2 * R) ^ d : ℝ) : ℂ) = 1 := by
      have h2R : 0 < 2 * R := by linarith
      exact_mod_cast (show ((2 * R : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 * (2 * R) ^ d = 1 by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h2R.le, ← Real.rpow_natCast (2 * R) d,
          ← Real.rpow_add h2R]; simp)
    calc _ = ((((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) ^ 2 * (((2 * R) ^ d : ℝ) : ℂ)) *
          (phaseConst R m * starRingEnd ℂ (phaseConst R m)) := by ring
      _ = 1 := by rw [hpowC, hpc, mul_one]
  · simp

/-- Parseval's `HasSum` identity for shifted Fourier coefficients on `cubeDomain d R`. -/
theorem hasSum_norm_sq_shiftedCoeff {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubeDomain d R))) :
    HasSum (fun k ↦ ‖shiftedCoeff R σ f k‖ ^ 2) (∫ x in cubeDomain d R, ‖f x‖ ^ 2) := by
  have hab : ∀ _j : Fin d, (-R : ℝ) < R := fun _ ↦ by linarith
  let g : (Fin d → ℝ) → ℂ := fun x ↦ f x * starRingEnd ℂ (modPhase R σ x)
  have hcm : Continuous (modPhase R σ) := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ
      fun j _ ↦ continuous_const.mul (continuous_apply j))))
  have hg : MemLp g 2 (volume.restrict (PeriodicBox.boxDomain (fun _ ↦ -R) (fun _ ↦ R))) := by
    rw [← cubeDomain_def]
    refine hf.norm.mono' (hf.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp hcm).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    simp only [g, norm_mul, Complex.norm_conj, norm_modPhase, mul_one, le_rfl]
  let u := (PeriodicBox.toL2 (fun _ ↦ -R) (fun _ ↦ R) hab).symm (hg.toLp g)
  have hnorm_u : ‖u‖ ^ 2 = ∫ x in cubeDomain d R, ‖f x‖ ^ 2 := by
    rw [(PeriodicBox.toL2 (fun _ ↦ -R) (fun _ ↦ R) hab).symm.norm_map _,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (hg.toLp g), L2.inner_def,
      ← integral_re (L2.integrable_inner _ _), cubeDomain_def]
    refine integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ ?_)
    simp only [hx, g, inner_self_eq_norm_sq (𝕜 := ℂ), norm_mul, Complex.norm_conj, norm_modPhase,
      mul_one]
  have hterm (k : Fin d → ℤ) :
      PeriodicBox.boxVol (fun _ : Fin d ↦ R - -R) *
        (1 + PeriodicBox.freqSq (fun _ ↦ R - -R) k) ^ (0 : ℝ) * ‖u.coeff k‖ ^ 2 =
        ‖shiftedCoeff R σ f k‖ ^ 2 := by
    have hu_coeff : u.coeff k = PeriodicBox.boxFourierCoeff (fun _ ↦ -R) (fun _ ↦ R) g k := by
      rw [PeriodicBox.toL2_symm_coeff, PeriodicBox.boxFourierCoeff_def,
        PeriodicBox.boxFourierCoeff_def]
      congr 1; exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hshift : ‖shiftedCoeff R σ f k‖ =
        (2 * R) ^ ((d : ℝ) / 2) * ‖PeriodicBox.boxFourierCoeff (fun _ ↦ -R) (fun _ ↦ R) g k‖ := by
      rw [shiftedCoeff_eq_boxFourierCoeff hR σ f k, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_conj,
        norm_phaseConst, mul_one]
    have hpow : (2 * R) ^ d = ((2 * R) ^ ((d : ℝ) / 2)) ^ 2 := by
      have h2R : 0 < 2 * R := by linarith
      rw [← Real.rpow_natCast (2 * R) d, ← Real.rpow_natCast ((2 * R) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul h2R.le]; congr 1; ring
    rw [Real.rpow_zero, mul_one, hu_coeff, boxVol_cube hR, hpow, hshift, mul_pow]
  exact (hnorm_u ▸ PeriodicBox.hasSum_norm_sq u).congr_fun fun k ↦ (hterm k).symm

/-- Parseval's identity for shifted Fourier coefficients on `cubeDomain d R`. -/
theorem tsum_norm_sq_shiftedCoeff_eq_integral {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubeDomain d R))) :
    ∑' k : Fin d → ℤ, ‖shiftedCoeff R σ f k‖ ^ 2 = ∫ x in cubeDomain d R, ‖f x‖ ^ 2 :=
  (hasSum_norm_sq_shiftedCoeff hR σ hf).tsum_eq

private lemma norm_tsum_shiftedCoeff_mul_char_le {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hs : Summable fun k ↦ ‖shiftedCoeff R σ f k‖) (x : Fin d → ℝ) :
    ‖∑' k : Fin d → ℤ, shiftedCoeff R σ f k * shiftedChar R σ k x‖ ≤
      (2 * R) ^ (-(d : ℝ) / 2) * ∑' k : Fin d → ℤ, ‖shiftedCoeff R σ f k‖ := by
  have hc_sum := hs.mul_left ((2 * R) ^ (-(d : ℝ) / 2))
  have hterm (k : Fin d → ℤ) : ‖shiftedCoeff R σ f k * shiftedChar R σ k x‖ ≤
      (2 * R) ^ (-(d : ℝ) / 2) * ‖shiftedCoeff R σ f k‖ := by
    rw [norm_mul, norm_shiftedChar hR, mul_comm]
  refine (norm_tsum_le_tsum_norm (hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans ?_
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm (hc_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hc_sum

/-- Almost-everywhere Fourier inversion on `cubeDomain d R` when `shiftedCoeff` is in `ℓ¹`. -/
theorem ae_eq_tsum_shiftedCoeff_of_summable {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubeDomain d R)))
    (hs : Summable fun k ↦ ‖shiftedCoeff R σ f k‖) :
    ∀ᵐ x ∂volume.restrict (cubeDomain d R),
      f x = ∑' k : Fin d → ℤ, shiftedCoeff R σ f k * shiftedChar R σ k x := by
  have := finiteMeasure_cubeDomain (d := d) hR
  let g : (Fin d → ℝ) → ℂ := fun x ↦ ∑' k : Fin d → ℤ, shiftedCoeff R σ f k * shiftedChar R σ k x
  have hg_cont : Continuous g := continuous_tsum
    (fun k ↦ continuous_const.mul (continuous_shiftedChar R σ k)) (hs.mul_left _)
    fun k x ↦ by
      change ‖shiftedCoeff R σ f k * shiftedChar R σ k x‖ ≤ _
      rw [norm_mul, norm_shiftedChar hR, mul_comm]
  have hg2 : MemLp g 2 (volume.restrict (cubeDomain d R)) :=
    MemLp.of_bound hg_cont.aestronglyMeasurable
      ((2 * R) ^ (-(d : ℝ) / 2) * ∑' k, ‖shiftedCoeff R σ f k‖)
      (Eventually.of_forall (norm_tsum_shiftedCoeff_mul_char_le hR σ hs))
  have hcoeff_g (m : Fin d → ℤ) : shiftedCoeff R σ g m = shiftedCoeff R σ f m := by
    let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ :=
      fun k x ↦ shiftedCoeff R σ f k * shiftedChar R σ k x * starRingEnd ℂ (shiftedChar R σ m x)
    have hF_int (k : Fin d → ℤ) : Integrable (F k) (volume.restrict (cubeDomain d R)) :=
      Integrable.of_bound ((continuous_const.mul (continuous_shiftedChar R σ k)).mul
          (Complex.continuous_conj.comp (continuous_shiftedChar R σ m))).aestronglyMeasurable
        ((2 * R) ^ (-(d : ℝ) / 2) * (2 * R) ^ (-(d : ℝ) / 2) * ‖shiftedCoeff R σ f k‖)
        (Eventually.of_forall fun x ↦ by
          simp only [F, norm_mul, Complex.norm_conj, norm_shiftedChar hR]; ring_nf; rfl)
    have hF_sum : Summable fun k ↦ ∫ x in cubeDomain d R, ‖F k x‖ := by
      have hconst (k : Fin d → ℤ) : ∫ x in cubeDomain d R, ‖F k x‖ =
          (2 * R) ^ (-(d : ℝ) / 2) * (2 * R) ^ (-(d : ℝ) / 2) * ‖shiftedCoeff R σ f k‖ *
            (volume.restrict (cubeDomain d R)).real Set.univ := by
        have hfx (x : Fin d → ℝ) : ‖F k x‖ =
            (2 * R) ^ (-(d : ℝ) / 2) * (2 * R) ^ (-(d : ℝ) / 2) * ‖shiftedCoeff R σ f k‖ := by
          simp only [F, norm_mul, Complex.norm_conj, norm_shiftedChar hR]; ring
        simp_rw [hfx, integral_const, smul_eq_mul, mul_comm]
      simpa only [hconst] using ((hs.mul_left _).mul_right _)
    rw [shiftedCoeff_def, show (fun x ↦ g x * starRingEnd ℂ (shiftedChar R σ m x)) =
        fun x ↦ ∑' k, F k x from funext fun x ↦ by rw [← tsum_mul_right],
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm (k : Fin d → ℤ) :
        (∫ x in cubeDomain d R, F k x) = shiftedCoeff R σ f k * if m = k then 1 else 0 := by
      rw [show (∫ x in cubeDomain d R, F k x) = shiftedCoeff R σ f k * ∫ x in cubeDomain d R,
          shiftedChar R σ k x * starRingEnd ℂ (shiftedChar R σ m x) by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [F, mul_assoc]),
        integral_shiftedChar_mul_star_shiftedChar hR σ k m]
    rw [tsum_congr hterm, tsum_eq_single m (fun k hk ↦ by simp [Ne.symm hk])]; simp
  have hzero : ∫ x in cubeDomain d R, ‖(f - g) x‖ ^ 2 = 0 := by
    rw [← tsum_norm_sq_shiftedCoeff_eq_integral hR σ (hf.sub hg2)]
    simp [shiftedCoeff_sub hR σ hf hg2, hcoeff_g]
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hf.sub hg2).norm.integrable_sq).1 hzero] with x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx))

/-- Pointwise `L^∞` bound on `S ⊆ cubeDomain d R` from `∑' k, ‖shiftedCoeff R σ f k‖`. -/
theorem eLpNorm_infty_le_tsum_shiftedCoeff {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℂ} (hf : MemLp f 2 (volume.restrict (cubeDomain d R)))
    (hs : Summable fun k ↦ ‖shiftedCoeff R σ f k‖) {S : Set (Fin d → ℝ)}
    (hS : S ⊆ cubeDomain d R) :
    eLpNorm f ∞ (volume.restrict S) ≤
      ENNReal.ofReal ((2 * R) ^ (-(d : ℝ) / 2) * ∑' k : Fin d → ℤ, ‖shiftedCoeff R σ f k‖) := by
  refine (eLpNorm_mono_measure f (Measure.restrict_mono hS le_rfl)).trans ?_
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_bound ((ae_eq_tsum_shiftedCoeff_of_summable hR σ hf hs).mono
    fun x hx ↦ ?_)
  rw [hx]; exact norm_tsum_shiftedCoeff_mul_char_le hR σ hs x

end ShiftedBasis

/-! ### 2. Uniform Lattice Counting and Dyadic Tail Estimates -/

section LatticeCounting

private lemma one_add_shiftedFreqSq_pos {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) :
    0 < 1 + shiftedFreqSq R σ k := by linarith [shiftedFreqSq_nonneg R σ k]

/-- Uniform finite lattice-ball counting bound on `Fin d → ℤ`, independent of the shift `σ`. -/
theorem card_shiftedFreq_le_bound {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ (σ : Fin d → ℝ) {η : ℝ}, 1 ≤ η →
      ∃ F : Finset (Fin d → ℤ),
        (∀ k, shiftedFreqSq R σ k ≤ η ^ 2 → k ∈ F) ∧ (F.card : ℝ) ≤ C * η ^ d := by
  let C : ℝ := (2 * (R / Real.pi) + 3) ^ d
  refine ⟨C, pow_pos (by positivity) d, fun σ {η} hη ↦ ?_⟩
  let M : ℤ := ⌊(R / Real.pi) * η + 1⌋
  have hM_nonneg : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
  let F : Finset (Fin d → ℤ) := Fintype.piFinset fun j ↦ Finset.Icc (-M - ⌊σ j⌋) (M - ⌊σ j⌋)
  refine ⟨F, fun k hk ↦ Fintype.mem_piFinset.2 fun j ↦ Finset.mem_Icc.2 ?_, ?_⟩
  · have hsq : shiftedFreq R σ k j ^ 2 ≤ η ^ 2 :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (shiftedFreq R σ k i))
        (Finset.mem_univ j)).trans hk
    have habs : |shiftedFreq R σ k j| ≤ η := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ η)]; exact sq_le_sq.1 hsq
    have hdist : |(k j : ℝ) + σ j| ≤ (R / Real.pi) * η := by
      rw [shiftedFreq_def, abs_mul, abs_of_pos (div_pos Real.pi_pos hR)] at habs
      calc |(k j : ℝ) + σ j| = (R / Real.pi) * ((Real.pi / R) * |(k j : ℝ) + σ j|) := by
            field_simp [hR.ne', Real.pi_ne_zero]
        _ ≤ (R / Real.pi) * η := mul_le_mul_of_nonneg_left habs (by positivity)
    have hfl : |σ j - (⌊σ j⌋ : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 (Int.floor_le (σ j)))]
      exact (sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one (σ j))).le
    have hshift : |((k j : ℝ) + (⌊σ j⌋ : ℝ))| ≤ (R / Real.pi) * η + 1 := by
      rw [show (k j : ℝ) + (⌊σ j⌋ : ℝ) = ((k j : ℝ) + σ j) - (σ j - (⌊σ j⌋ : ℝ)) by ring]
      exact (abs_sub _ _).trans (add_le_add hdist hfl)
    have hhi : k j + ⌊σ j⌋ ≤ M := Int.le_floor.2 (by push_cast; exact (le_abs_self _).trans hshift)
    have hlo : -(k j + ⌊σ j⌋) ≤ M :=
      Int.le_floor.2 (by push_cast; exact (neg_le_abs _).trans hshift)
    constructor <;> linarith
  · have hcard : F.card = ((2 * M + 1).toNat) ^ d := by
      rw [Fintype.card_piFinset]
      calc ∏ j : Fin d, (Finset.Icc (-M - ⌊σ j⌋) (M - ⌊σ j⌋)).card =
            ∏ _j : Fin d, (2 * M + 1).toNat := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [Int.card_Icc]; congr 1; ring
        _ = ((2 * M + 1).toNat) ^ d := by simp
    have hcast : ((2 * M + 1).toNat : ℝ) ≤ (2 * (R / Real.pi) + 3) * η := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
      push_cast; nlinarith [Int.floor_le ((R / Real.pi) * η + 1)]
    rw [hcard, Nat.cast_pow, show C * η ^ d = ((2 * (R / Real.pi) + 3) * η) ^ d by
      simp [C, mul_pow]]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcast d

private lemma sum_shell_rpow_neg_le {d : ℕ} {R s C₀ : ℝ} (hs : (d : ℝ) / 2 < s)
    (hC₀pos : 0 < C₀)
    (hC₀ : ∀ (σ : Fin d → ℝ) {η : ℝ}, 1 ≤ η → ∃ F : Finset (Fin d → ℤ),
      (∀ k, shiftedFreqSq R σ k ≤ η ^ 2 → k ∈ F) ∧ (F.card : ℝ) ≤ C₀ * η ^ d)
    (σ : Fin d → ℝ) {η : ℝ} (hη : 1 ≤ η) (S : Finset (Fin d → ℤ))
    (hS : ∀ k ∈ S, η < Real.sqrt (shiftedFreqSq R σ k)) :
    ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
      (C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s))) * η ^ (-(2 * s - d)) := by
  classical
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hη0 : 0 < η := by linarith
  have hbase_lt : (2 : ℝ) ^ ((d : ℝ) - 2 * s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s) := sub_pos.2 hbase_lt
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ k ∈ S, Real.sqrt (shiftedFreqSq R σ k) ≤ (2 : ℝ) ^ J * η := by
    by_cases hSne : S.Nonempty
    · obtain ⟨J, hMJ⟩ := pow_unbounded_of_one_lt
        ((S.sup' hSne fun k ↦ Real.sqrt (shiftedFreqSq R σ k)) / η) one_lt_two
      exact ⟨J, fun k hk ↦ (Finset.le_sup' (fun k ↦ Real.sqrt (shiftedFreqSq R σ k)) hk).trans
        ((div_lt_iff₀ hη0).1 hMJ).le⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; exact ⟨0, fun k hk ↦ by simp [hSne] at hk⟩
  let shell (j : ℕ) : Finset (Fin d → ℤ) := S.filter fun k ↦
    (2 : ℝ) ^ j * η < Real.sqrt (shiftedFreqSq R σ k) ∧
      Real.sqrt (shiftedFreqSq R σ k) ≤ (2 : ℝ) ^ (j + 1) * η
  have hcov : S ⊆ (Finset.range J).biUnion shell := fun k hk ↦ by
    have hnat : ∀ N : ℕ, Real.sqrt (shiftedFreqSq R σ k) ≤ (2 : ℝ) ^ N * η →
        ∃ j < N, (2 : ℝ) ^ j * η < Real.sqrt (shiftedFreqSq R σ k) ∧
          Real.sqrt (shiftedFreqSq R σ k) ≤ (2 : ℝ) ^ (j + 1) * η := fun N ↦ by
      induction N with
      | zero => intro h0; simp only [pow_zero, one_mul] at h0; exfalso; linarith [hS k hk]
      | succ N ih =>
        intro hN; by_cases hmid : Real.sqrt (shiftedFreqSq R σ k) ≤ (2 : ℝ) ^ N * η
        · obtain ⟨j, hj, h1, h2⟩ := ih hmid; exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
        · push Not at hmid; exact ⟨N, Nat.lt_succ_self N, hmid, hN⟩
    obtain ⟨j, hj, h1, h2⟩ := hnat J (hJ k hk)
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_filter.2 ⟨hk, h1, h2⟩⟩
  have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint shell := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro k hki hkj
    have hi := (Finset.mem_filter.1 hki).2; have hj := (Finset.mem_filter.1 hkj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hlt
      linarith [hi.2, hj.1, mul_le_mul_of_nonneg_right hpow hη0.le]
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ one_le_two hlt
      linarith [hj.2, hi.1, mul_le_mul_of_nonneg_right hpow hη0.le]
  have hshell_le (j : ℕ) : ∑ k ∈ shell j, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
      (C₀ * (2 : ℝ) ^ d) * η ^ (-(2 * s - d)) * ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ j := by
    obtain ⟨F, hFin, hFcard⟩ := hC₀ σ (η := (2 : ℝ) ^ (j + 1) * η)
      (by have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ one_le_two; nlinarith)
    have hsub : shell j ⊆ F := fun k hk ↦ hFin k (by
      rw [← Real.sq_sqrt (shiftedFreqSq_nonneg R σ k)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Finset.mem_filter.1 hk).2.2 2)
    have hterm (k : Fin d → ℤ) (hk : k ∈ shell j) :
        (1 + shiftedFreqSq R σ k) ^ (-s) ≤ ((2 : ℝ) ^ j * η) ^ (-2 * s) := by
      have hlow : 0 < (2 : ℝ) ^ j * η := by positivity
      have hsq : ((2 : ℝ) ^ j * η) ^ 2 ≤ 1 + shiftedFreqSq R σ k := by
        have hsq0 : ((2 : ℝ) ^ j * η) ^ 2 ≤ shiftedFreqSq R σ k := by
          rw [← Real.le_sqrt (by positivity) (shiftedFreqSq_nonneg R σ k)]
          exact (Finset.mem_filter.1 hk).2.1.le
        linarith
      refine (Real.rpow_le_rpow_of_nonpos (pow_pos hlow 2) hsq (neg_nonpos.2 hs0)).trans_eq ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ j * η) 2, ← Real.rpow_mul hlow.le]; congr 1; ring
    have hcard_le : ((shell j).card : ℝ) ≤ C₀ * ((2 : ℝ) ^ (j + 1) * η) ^ d :=
      (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hFcard
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc ∑ k ∈ shell j, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
          ((shell j).card : ℝ) * ((2 : ℝ) ^ j * η) ^ (-2 * s) := by
          simpa using Finset.sum_le_sum hterm
      _ ≤ (C₀ * ((2 : ℝ) ^ (j + 1) * η) ^ d) * ((2 : ℝ) ^ j * η) ^ (-2 * s) := by gcongr
      _ = (C₀ * (2 : ℝ) ^ d) * (η ^ (d : ℝ) * η ^ (-2 * s)) *
            ((2 : ℝ) ^ ((j : ℝ) * (d : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (-2 * s))) := by
          rw [mul_pow, pow_succ, mul_pow, Real.rpow_natCast η d,
            ← Real.rpow_natCast ((2 : ℝ) ^ j) d, Real.mul_rpow h2j.le hη0.le,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two]
          ring
      _ = (C₀ * (2 : ℝ) ^ d) * η ^ (-(2 * s - d)) * ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ j := by
          rw [← Real.rpow_add hη0, ← Real.rpow_add zero_lt_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) j, ← Real.rpow_mul zero_le_two]
          congr 2 <;> congr 1 <;> ring
  have hsum_le : ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
      ∑ j ∈ Finset.range J, ∑ k ∈ shell j, (1 + shiftedFreqSq R σ k) ^ (-s) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov
      fun k _ _ ↦ Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _).trans_eq
      (Finset.sum_biUnion hdisj)
  have hgeom : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ j ≤
      (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s))⁻¹ := by
    have h2 : (((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ J - 1) / ((2 : ℝ) ^ ((d : ℝ) - 2 * s) - 1) =
        (1 - ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ J) / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [geom_sum_eq hbase_lt.ne J, h2, div_eq_mul_inv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 (pow_nonneg (Real.rpow_nonneg zero_le_two _) J)) (inv_nonneg.2 hden_pos.le)
  have hpre : 0 ≤ (C₀ * (2 : ℝ) ^ d) * η ^ (-(2 * s - d)) :=
    mul_nonneg (mul_nonneg hC₀pos.le (by positivity)) (Real.rpow_nonneg hη0.le _)
  calc ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
        (C₀ * (2 : ℝ) ^ d) * η ^ (-(2 * s - d)) *
          ∑ j ∈ Finset.range J, ((2 : ℝ) ^ ((d : ℝ) - 2 * s)) ^ j := by
        rw [Finset.mul_sum]; exact hsum_le.trans (Finset.sum_le_sum fun j _ ↦ hshell_le j)
    _ ≤ (C₀ * (2 : ℝ) ^ d) * η ^ (-(2 * s - d)) * (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s))⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom hpre
    _ = (C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s))) * η ^ (-(2 * s - d)) := by
        rw [div_eq_mul_inv]; ring

/-- Uniform dyadic tail sum bound on `{k : Fin d → ℤ // η < Real.sqrt (shiftedFreqSq R σ k)}`
for `s > d / 2` and `η ≥ 1`, independent of the frequency shift `σ`. -/
theorem tsum_rpow_neg_shiftedFreq_le {d : ℕ} {R s : ℝ} (hR : 0 < R) (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ (σ : Fin d → ℝ) {η : ℝ}, 1 ≤ η →
      ∑' k : {k : Fin d → ℤ // η < Real.sqrt (shiftedFreqSq R σ k)},
        (1 + shiftedFreqSq R σ k.1) ^ (-s) ≤ C * η ^ (-(2 * s - d)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := card_shiftedFreq_le_bound (d := d) hR
  have hden_pos : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s)),
    div_pos (mul_pos hC₀pos (by positivity)) hden_pos, fun σ {η} hη ↦
    Real.tsum_le_of_sum_le (fun k ↦ Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k.1).le _)
      fun U ↦ ?_⟩
  let S : Finset (Fin d → ℤ) := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : ∀ k ∈ S, η < Real.sqrt (shiftedFreqSq R σ k) := fun k hk ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hk; exact u.2
  rw [show ∑ k ∈ U, (1 + shiftedFreqSq R σ k.1) ^ (-s) =
      ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (-s) by rw [Finset.sum_map]; rfl]
  exact sum_shell_rpow_neg_le hs hC₀pos hC₀ σ hη S hS

private lemma sum_filter_one_add_rpow_neg_le {d : ℕ} {R s C₀ : ℝ} (hs : (d : ℝ) / 2 < s)
    (hC₀pos : 0 < C₀)
    (hC₀ : ∀ (σ : Fin d → ℝ) {η : ℝ}, 1 ≤ η → ∃ F : Finset (Fin d → ℤ),
      (∀ k, shiftedFreqSq R σ k ≤ η ^ 2 → k ∈ F) ∧ (F.card : ℝ) ≤ C₀ * η ^ d)
    (σ : Fin d → ℝ) (S : Finset (Fin d → ℤ)) :
    ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
      C₀ + C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s)) := by
  classical
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let S_le := S.filter fun k ↦ Real.sqrt (shiftedFreqSq R σ k) ≤ 1
  let S_gt := S.filter fun k ↦ ¬ Real.sqrt (shiftedFreqSq R σ k) ≤ 1
  obtain ⟨F, hFin, hFcard⟩ := hC₀ σ (η := 1) le_rfl
  have hle_sum : ∑ k ∈ S_le, (1 + shiftedFreqSq R σ k) ^ (-s) ≤ C₀ := by
    have hsub : S_le ⊆ F := fun k hk ↦ hFin k (by
      rw [one_pow, ← Real.sq_sqrt (shiftedFreqSq_nonneg R σ k)]
      exact pow_le_one₀ (Real.sqrt_nonneg _) (Finset.mem_filter.1 hk).2)
    calc ∑ k ∈ S_le, (1 + shiftedFreqSq R σ k) ^ (-s) ≤ ∑ _k ∈ S_le, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
            (le_add_of_nonneg_right (shiftedFreqSq_nonneg R σ k)) (neg_nonpos.2 hs0)
      _ = (S_le.card : ℝ) := by simp
      _ ≤ C₀ := by simpa using (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hFcard
  have hgt_sum : ∑ k ∈ S_gt, (1 + shiftedFreqSq R σ k) ^ (-s) ≤
      C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s)) := by
    simpa using sum_shell_rpow_neg_le hs hC₀pos hC₀ σ le_rfl S_gt
      fun k hk ↦ lt_of_not_ge (Finset.mem_filter.1 hk).2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ Real.sqrt (shiftedFreqSq R σ k) ≤ 1)]
  exact add_le_add hle_sum hgt_sum

/-- Uniform upper bound on `∑' k, (1 + shiftedFreqSq R σ k) ^ (-s)` for `s > d / 2`. -/
theorem exists_tsum_one_add_shiftedFreqSq_rpow_neg_le {d : ℕ} {R s : ℝ} (hR : 0 < R)
    (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ σ : Fin d → ℝ, ∑' k : Fin d → ℤ, (1 + shiftedFreqSq R σ k) ^ (-s) ≤ C := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := card_shiftedFreq_le_bound (d := d) hR
  have hden_pos : 0 < 1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  refine ⟨C₀ + C₀ * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ ((d : ℝ) - 2 * s)),
    add_pos hC₀pos (div_pos (mul_pos hC₀pos (by positivity)) hden_pos), fun σ ↦
    Real.tsum_le_of_sum_le (fun k ↦ Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _)
      (sum_filter_one_add_rpow_neg_le hs hC₀pos hC₀ σ)⟩

/-- Summability of `(1 + shiftedFreqSq R σ k) ^ (-s)` over `Fin d → ℤ` for `s > d / 2`. -/
theorem summable_one_add_shiftedFreqSq_rpow_neg {d : ℕ} {R : ℝ} (hR : 0 < R)
    (σ : Fin d → ℝ) {s : ℝ} (hs : (d : ℝ) / 2 < s) :
    Summable fun k : Fin d → ℤ ↦ (1 + shiftedFreqSq R σ k) ^ (-s) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := card_shiftedFreq_le_bound (d := d) hR
  exact summable_of_sum_le (fun k ↦ Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _)
    (sum_filter_one_add_rpow_neg_le hs hC₀pos hC₀ σ)

end LatticeCounting

/-! ### 3. Bandlimited Lattice Sampling on `EuclideanSpace ℝ (Fin d)` -/

section LatticeSampling

/-- Pullback of a function on `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ`. -/
def toBoxFun {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) : (Fin d → ℝ) → ℂ :=
  f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem toBoxFun_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    toBoxFun f = f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm := by rfl

@[simp] theorem toBoxFun_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : Fin d → ℝ) :
    toBoxFun f x = f ((EuclideanSpace.equiv (Fin d) ℝ).symm x) := by rfl

/-- When `r < R`, the closed Euclidean ball of radius `r` maps inside `cubeDomain d R`. -/
theorem cubeBall_subset_cubeDomain {d : ℕ} {r R : ℝ} (hR : r < R) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' cubeDomain d R := by
  intro x hx; rw [Set.mem_preimage, mem_cubeDomain]; intro j
  exact abs_lt.1 (((PiLp.norm_apply_le x j).trans (mem_closedBall_zero_iff.1 hx)).trans_lt hR)

/-- Fourier-weighted `L^1` regularity class `L^{m, 1}(ℝ^d)` on `EuclideanSpace ℝ (Fin d)`. -/
def MemFourierWeightedL1 {d : ℕ} (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  MemLp f 2 volume ∧
    (∃ hf2 : MemLp f 2 volume,
      𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
        (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) ∧
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖) volume

theorem memFourierWeightedL1_def {d : ℕ} (m : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemFourierWeightedL1 m f v =
      (MemLp f 2 volume ∧
        (∃ hf2 : MemLp f 2 volume,
          𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
            (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) ∧
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖) volume) := by rfl

/-- The Fourier-weighted `L^1` norm `∫ ξ, (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖`. -/
def fourierWeightedL1Norm {d : ℕ} (m : ℝ)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖

theorem fourierWeightedL1Norm_def {d : ℕ} (m : ℝ)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    fourierWeightedL1Norm m v =
      ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖ := by rfl

/-- `fourierWeightedL1Norm m v` is nonnegative. -/
theorem fourierWeightedL1Norm_nonneg {d : ℕ} (m : ℝ)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ fourierWeightedL1Norm m v :=
  integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

private def latticePoint {d : ℕ} (R : ℝ) (σ : Fin d → ℝ) (k : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun j ↦ ((k j : ℝ) + σ j) / (2 * R)

private def boxCutoffBump {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := r
  rOut := (r + R) / 2
  rIn_pos := hr
  rIn_lt_rOut := by linarith

private def boxCutoffSchwartz {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((boxCutoffBump hr hR).hasCompactSupport.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (boxCutoffBump hr hR).contDiff)

private theorem shiftedCoeff_eq_integral_fourier_bump {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r < R) (σ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf2 : MemLp f 2 volume)
    (hsupp : ∀ x, x ∉ Metric.closedBall 0 r → f x = 0)
    (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hv : 𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
      (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))
    (k : Fin d → ℤ) :
    shiftedCoeff R σ (toBoxFun f) k = (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        𝓕 (boxCutoffSchwartz (d := d) hr hR : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
          (latticePoint R σ k - ξ) * v ξ := by
  have hRpos : 0 < R := hr.trans hR
  let E := EuclideanSpace ℝ (Fin d)
  let χ : 𝓢(E, ℂ) := boxCutoffSchwartz hr hR
  let η := latticePoint R σ k
  let eη : E → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, η⟫) * Complex.I)
  have heη_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) eη := Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((innerSL ℝ (E := E)).flip η).contDiff)).mul contDiff_const)
  let φ : 𝓢(E, ℂ) :=
    ((boxCutoffBump hr hR).hasCompactSupport.comp_left rfl).mul_right.toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp ((boxCutoffBump hr hR).contDiff (n := ⊤))).mul
        heη_smooth)
  have hfourInv (ξ : E) : (𝓕⁻ φ) ξ = 𝓕 χ (η - ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hinner : 2 * Real.pi * ⟪x, ξ⟫ + -2 * Real.pi * ⟪x, η⟫ = -2 * Real.pi * ⟪x, η - ξ⟫ := by
      rw [inner_sub_right]; ring
    simp only [smul_eq_mul]; change _ * (χ x * eη x) = _
    rw [mul_comm (χ x) (eη x), ← mul_assoc, ← Complex.exp_add]
    congr 2
    calc ↑(2 * Real.pi * ⟪x, ξ⟫) * Complex.I + ↑(-2 * Real.pi * ⟪x, η⟫) * Complex.I =
          ↑(2 * Real.pi * ⟪x, ξ⟫ + -2 * Real.pi * ⟪x, η⟫) * Complex.I := by push_cast; ring
      _ = ↑(-2 * Real.pi * ⟪x, η - ξ⟫) * Complex.I := by rw [hinner]
  have hdist_eq : ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) φ =
      ∫ ξ : E, 𝓕 χ (η - ξ) * v ξ := by
    have h1 : ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) φ =
        (𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(E, ℂ))) (𝓕⁻ φ) := by
      rw [TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq]
    rw [h1, hv, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [smul_eq_mul, hfourInv ξ]
  have hchar_eq (x : E) :
      starRingEnd ℂ (shiftedChar R σ k (EuclideanSpace.equiv (Fin d) ℝ x)) =
        (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * eη x := by
    rw [shiftedChar_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
    have hinner : 2 * Real.pi * ⟪x, η⟫ =
        ∑ j : Fin d, shiftedFreq R σ k j * (EuclideanSpace.equiv (Fin d) ℝ x j) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : η j = ((k j : ℝ) + σ j) / (2 * R) := rfl
      have hij : ⟪x j, η j⟫_ℝ = x j * η j := by simp [mul_comm]
      rw [hij, hj, shiftedFreq_def]; change 2 * Real.pi * (x j * _) = _ * x j
      field_simp [hRpos.ne']
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [show ((∑ j : Fin d, shiftedFreq R σ k j *
        (EuclideanSpace.equiv (Fin d) ℝ x j) : ℝ) : ℂ) = ↑(2 * Real.pi * ⟪x, η⟫) from
      by exact_mod_cast hinner.symm]
    push_cast; ring
  have hint_compl : shiftedCoeff R σ (toBoxFun f) k =
      ∫ y : Fin d → ℝ, toBoxFun f y * starRingEnd ℂ (shiftedChar R σ k y) := by
    rw [shiftedCoeff_def]; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hy_ball : (EuclideanSpace.equiv (Fin d) ℝ).symm y ∉ Metric.closedBall 0 r := fun hmem ↦
      hy (by simpa using cubeBall_subset_cubeDomain hR hmem)
    rw [toBoxFun_apply, hsupp _ hy_ball, zero_mul]
  have hint_E : (∫ y : Fin d → ℝ, toBoxFun f y * starRingEnd ℂ (shiftedChar R σ k y)) =
      ∫ x : E, f x * starRingEnd ℂ (shiftedChar R σ k (EuclideanSpace.equiv (Fin d) ℝ x)) := by
    simpa [toBoxFun_apply] using ((PiLp.volume_preserving_ofLp (Fin d)).integral_comp'
      (f := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.toMeasurableEquiv)
      fun y : Fin d → ℝ ↦ toBoxFun f y * starRingEnd ℂ (shiftedChar R σ k y)).symm
  have hpair :
      (∫ x : E, f x * starRingEnd ℂ (shiftedChar R σ k (EuclideanSpace.equiv (Fin d) ℝ x))) =
      (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) φ := by
    rw [Lp.toTemperedDistribution_apply, ← integral_const_mul]
    refine integral_congr_ae (hf2.coeFn_toLp.mono fun x hx ↦ ?_)
    have hχf : χ x * f x = f x := by
      by_cases hxb : x ∈ Metric.closedBall 0 r
      · simp [χ, boxCutoffSchwartz, (boxCutoffBump hr hR).one_of_mem_closedBall hxb]
      · rw [hsupp x hxb, mul_zero]
    dsimp only at *; rw [hx, smul_eq_mul, hchar_eq x]
    change f x * ((((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * eη x) = _ * ((χ x * eη x) * f x)
    calc f x * ((((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * eη x) =
          (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (eη x * f x) := by ring
      _ = (((2 * R : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * (χ x * eη x * f x) := by
          rw [mul_right_comm (χ x) (eη x) (f x), hχf]; ring
  rw [hint_compl, hint_E, hpair, hdist_eq]

private lemma one_add_shiftedFreqSq_eq {d : ℕ} {R : ℝ} (hR : 0 < R) (σ : Fin d → ℝ)
    (k : Fin d → ℤ) :
    1 + shiftedFreqSq R σ k = 1 + (2 * Real.pi) ^ 2 * ‖latticePoint R σ k‖ ^ 2 := by
  have hnorm_sq : ‖latticePoint R σ k‖ ^ 2 =
      ∑ j : Fin d, (((k j : ℝ) + σ j) / (2 * R)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [hnorm_sq, Finset.mul_sum, shiftedFreqSq_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [shiftedFreq_def]; field_simp [hR.ne']

private lemma kernel_rpow_neg_le_shifted {d : ℕ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (σ : Fin d → ℝ) (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) ≤
      (2 * Real.pi) ^ (2 * t) *
        (1 + shiftedFreqSq R (fun j ↦ σ j - 2 * R * ξ j) k) ^ (-t) := by
  have hpt : latticePoint R (fun j ↦ σ j - 2 * R * ξ j) k = latticePoint R σ k - ξ := by
    ext j; change ((k j : ℝ) + (σ j - 2 * R * ξ j)) / (2 * R) = ((k j : ℝ) + σ j) / (2 * R) - ξ j
    field_simp [hR.ne']; ring
  have hsq_nn : 0 ≤ shiftedFreqSq R (fun j ↦ σ j - 2 * R * ξ j) k := shiftedFreqSq_nonneg _ _ _
  have hlow : (2 * Real.pi) ^ (-2 : ℝ) * (1 + shiftedFreqSq R (fun j ↦ σ j - 2 * R * ξ j) k) ≤
      1 + ‖latticePoint R σ k - ξ‖ ^ 2 := by
    rw [one_add_shiftedFreqSq_eq hR, hpt, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast,
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 2)]
    have h2pi : 1 ≤ (2 * Real.pi) ^ 2 := by
      have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    nlinarith [norm_nonneg (latticePoint R σ k - ξ)]
  refine (Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (by linarith)) hlow
    (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul (by positivity)]
  congr 2; ring

private lemma kernel_mul_integrable {d : ℕ} {R t : ℝ} (ht : 0 ≤ t) (σ : Fin d → ℝ)
    (k : Fin d → ℤ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hg_int : Integrable g volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) * g ξ) volume := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) :=
    (continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2)).rpow_const fun ξ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖latticePoint R σ k - ξ‖ ^ 2).ne'
  refine hg_int.mono' (hc.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hK1 : (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖latticePoint R σ k - ξ‖])
      (neg_nonpos.2 ht)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (hg_nn ξ))]
  exact mul_le_of_le_one_left (hg_nn ξ) hK1

private lemma shiftedCoeff_weighted_pointwise_bound {d : ℕ} {r R p : ℝ} (hr : 0 < r)
    (hR : r < R) (hp : 0 ≤ p) :
    ∃ C > 0, ∀ (σ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf2 : MemLp f 2 volume)
      (_hsupp : ∀ x, x ∉ Metric.closedBall 0 r → f x = 0)
      (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (_hv : 𝓕 ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
        (v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)))
      (k : Fin d → ℤ),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) *
          ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖)) volume →
      (1 + shiftedFreqSq R σ k) ^ (p / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
        C * ∫ ξ : EuclideanSpace ℝ (Fin d),
          (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) *
            ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖) := by
  have hRpos : 0 < R := hr.trans hR
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 (boxCutoffSchwartz (d := d) hr hR)
  let t : ℝ := ((d : ℝ) + 2) / 2
  let M : ℝ := p + (d : ℝ) + 2
  let S : ℝ := (Finset.Iic (⌈M⌉₊ + 0, 0)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) Ψ
  let Cψ : ℝ := max (2 ^ ⌈M⌉₊ * S) 1
  have hCψ (z : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖z‖ ^ 2) ^ (p / 2) * ‖Ψ z‖ ≤ Cψ * (1 + ‖z‖ ^ 2) ^ (-t) := by
    have hdec := SchwartzMap.one_add_norm_smul_sq_rpow_mul_norm_le (𝕜 := ℝ) (1 : ℝ) M 0 Ψ z
    simp only [one_smul, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, abs_one, max_self,
      one_pow, one_mul, add_zero] at hdec
    have hsplit : (1 + ‖z‖ ^ 2) ^ (p / 2) = (1 + ‖z‖ ^ 2) ^ (M / 2) * (1 + ‖z‖ ^ 2) ^ (-t) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; dsimp [M, t]; ring
    calc (1 + ‖z‖ ^ 2) ^ (p / 2) * ‖Ψ z‖ =
          ((1 + ‖z‖ ^ 2) ^ (M / 2) * ‖Ψ z‖) * (1 + ‖z‖ ^ 2) ^ (-t) := by rw [hsplit]; ring
      _ ≤ (2 ^ ⌈M⌉₊ * S) * (1 + ‖z‖ ^ 2) ^ (-t) :=
          mul_le_mul_of_nonneg_right hdec (Real.rpow_nonneg (by positivity) _)
      _ ≤ Cψ * (1 + ‖z‖ ^ 2) ^ (-t) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  let C := (2 * R) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ p * (2 : ℝ) ^ (p / 2) * Cψ
  refine ⟨C, by positivity, fun σ f hf2 hsupp v hv k hint2 ↦ ?_⟩
  have hnorm_coeff : ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
      (2 * R) ^ (-(d : ℝ) / 2) *
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖ := by
    rw [shiftedCoeff_eq_integral_fourier_bump hr hR σ f hf2 hsupp v hv k, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_)
      (Real.rpow_nonneg (by positivity) _)
    simp_rw [norm_mul]; rfl
  have hfreq_le : (1 + shiftedFreqSq R σ k) ^ (p / 2) ≤
      (2 * Real.pi) ^ p * (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2) := by
    have h2pi : 1 ≤ (2 * Real.pi) ^ 2 := by
      have : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have h1 : 1 + shiftedFreqSq R σ k ≤ (2 * Real.pi) ^ 2 * (1 + ‖latticePoint R σ k‖ ^ 2) := by
      rw [one_add_shiftedFreqSq_eq hRpos]; nlinarith [norm_nonneg (latticePoint R σ k)]
    refine (Real.rpow_le_rpow (one_add_shiftedFreqSq_pos R σ k).le h1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * Real.pi) 2,
      ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hpoint (ξ : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2) * (‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖) ≤
        (2 : ℝ) ^ (p / 2) * Cψ *
          ((1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) * ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖)) := by
    have hsq : 1 + ‖latticePoint R σ k‖ ^ 2 ≤
        2 * (1 + ‖latticePoint R σ k - ξ‖ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      have htri : ‖latticePoint R σ k‖ ≤ ‖latticePoint R σ k - ξ‖ + ‖ξ‖ := by
        simpa using norm_add_le (latticePoint R σ k - ξ) ξ
      have h1 : ‖latticePoint R σ k‖ ^ 2 ≤ (‖latticePoint R σ k - ξ‖ + ‖ξ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖latticePoint R σ k - ξ‖ - ‖ξ‖), sq_nonneg ‖latticePoint R σ k - ξ‖,
        sq_nonneg ‖ξ‖]
    have hpeetre : (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2) ≤
        (2 : ℝ) ^ (p / 2) * (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (p / 2) *
          (1 + ‖ξ‖ ^ 2) ^ (p / 2) := by
      refine (Real.rpow_le_rpow (by positivity) hsq (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hdec := hCψ (latticePoint R σ k - ξ)
    calc (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2) * (‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖) ≤
          ((2 : ℝ) ^ (p / 2) * (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (p / 2) *
              (1 + ‖ξ‖ ^ 2) ^ (p / 2)) * (‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖) := by gcongr
      _ = (2 : ℝ) ^ (p / 2) * ((1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (p / 2) *
              ‖Ψ (latticePoint R σ k - ξ)‖) * ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖) := by ring
      _ ≤ (2 : ℝ) ^ (p / 2) * (Cψ * (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t)) *
            ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖) := by gcongr
      _ = _ := by ring
  calc (1 + shiftedFreqSq R σ k) ^ (p / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
        ((2 * Real.pi) ^ p * (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2)) *
          ((2 * R) ^ (-(d : ℝ) / 2) *
            ∫ ξ : EuclideanSpace ℝ (Fin d), ‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖) :=
        mul_le_mul hfreq_le hnorm_coeff (norm_nonneg _) (by positivity)
    _ = ((2 * R) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ p) *
          ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2) *
            (‖Ψ (latticePoint R σ k - ξ)‖ * ‖v ξ‖) := by
        rw [integral_const_mul ((1 + ‖latticePoint R σ k‖ ^ 2) ^ (p / 2))]; ring
    _ ≤ ((2 * R) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ p) *
          ∫ ξ : EuclideanSpace ℝ (Fin d), (2 : ℝ) ^ (p / 2) * Cψ *
            ((1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) * ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖)) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
          by positivity) (hint2.const_mul _) (Eventually.of_forall hpoint)) (by positivity)
    _ = C * ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) *
          ((1 + ‖ξ‖ ^ 2) ^ (p / 2) * ‖v ξ‖) := by rw [integral_const_mul]; dsimp [C]; ring

private lemma sum_kernel_mul_integrable_le {d : ℕ} {R C_lat : ℝ} (hR : 0 < R)
    (hClat : ∀ τ : Fin d → ℝ,
      ∑' k : Fin d → ℤ, (1 + shiftedFreqSq R τ k) ^ (-(((d : ℝ) + 2) / 2)) ≤ C_lat)
    (σ : Fin d → ℝ) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hg_int : Integrable g volume) (S : Finset (Fin d → ℤ)) :
    ∑ k ∈ S, ∫ ξ : EuclideanSpace ℝ (Fin d),
        (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-(((d : ℝ) + 2) / 2)) * g ξ ≤
      (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat * ∫ ξ : EuclideanSpace ℝ (Fin d), g ξ := by
  let t : ℝ := ((d : ℝ) + 2) / 2
  have htpos : 0 < t := by positivity
  let K (k : Fin d → ℤ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t)
  have hK_int (k : Fin d → ℤ) : Integrable (fun ξ ↦ K k ξ * g ξ) volume :=
    kernel_mul_integrable htpos.le σ k hg_nn hg_int
  have hsum_int : Integrable (fun ξ ↦ (∑ k ∈ S, K k ξ) * g ξ) volume ∧
      ∑ k ∈ S, ∫ ξ, K k ξ * g ξ = ∫ ξ, (∑ k ∈ S, K k ξ) * g ξ := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha, add_mul]
      exact ⟨(hK_int a).add ih.1, by rw [integral_add (hK_int a) ih.1, ih.2]⟩
  have hsum_lat (ξ : EuclideanSpace ℝ (Fin d)) :
      ∑ k ∈ S, K k ξ ≤ (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat := by
    have h1 : ∑ k ∈ S, K k ξ ≤ (2 * Real.pi) ^ (2 * t) *
        ∑ k ∈ S, (1 + shiftedFreqSq R (fun j ↦ σ j - 2 * R * ξ j) k) ^ (-t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ kernel_rpow_neg_le_shifted hR htpos σ k ξ
    have h2 : ∑ k ∈ S, (1 + shiftedFreqSq R (fun j ↦ σ j - 2 * R * ξ j) k) ^ (-t) ≤ C_lat :=
      ((summable_one_add_shiftedFreqSq_rpow_neg hR _ (by dsimp [t]; linarith)).sum_le_tsum S
        fun k _ ↦ Real.rpow_nonneg (one_add_shiftedFreqSq_pos R _ k).le _).trans (hClat _)
    simpa [show 2 * t = (d : ℝ) + 2 by dsimp [t]; ring] using
      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _))
  calc ∑ k ∈ S, ∫ ξ, K k ξ * g ξ = ∫ ξ, (∑ k ∈ S, K k ξ) * g ξ := hsum_int.2
    _ ≤ ∫ ξ, ((2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat) * g ξ :=
        integral_mono_of_nonneg (Eventually.of_forall fun ξ ↦
          mul_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (by positivity) _) (hg_nn ξ))
          (hg_int.const_mul _)
          (Eventually.of_forall fun ξ ↦ mul_le_mul_of_nonneg_right (hsum_lat ξ) (hg_nn ξ))
    _ = (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat * ∫ ξ, g ξ := integral_const_mul _ _

/-- Quantitative lattice sampling inequality in Bessel-potential Sobolev spaces `H^s(ℝ^d)`
(`s > d / 2`) for functions supported in `closedBall 0 r` (`0 < r < R`), uniformly in `σ`. -/
theorem exists_latticeSampling_sobolev_bound {d : ℕ} {r R s : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : (d : ℝ) / 2 < s) :
    ∃ C > 0, ∀ (σ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ) (hf2 : MemLp f 2 volume),
      (∀ x, x ∉ Metric.closedBall 0 r → f x = 0) →
      ∀ (hmem : TemperedDistribution.MemSobolev s 2
        ((hf2.toLp f : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))),
        Summable (fun k : Fin d → ℤ ↦
          (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2) ∧
        ∑' k : Fin d → ℤ,
          (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 ≤
            C * ‖hmem.toBesselPotentialSpace‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let t : ℝ := ((d : ℝ) + 2) / 2
  have htpos : 0 < t := by positivity
  have hRpos : 0 < R := hr.trans hR
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hdt : (Module.finrank ℝ E : ℝ) < 2 * t := by
    rw [finrank_euclideanSpace_fin]; dsimp [t]; linarith
  have ha0 : MemLp (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-t / 2)) 2 volume :=
    TauCeti.memLp_rpow_neg_one_add_norm_sq volume hdt
  let I_K : ℝ := ∫ z : E, (1 + ‖z‖ ^ 2) ^ (-t)
  obtain ⟨C₁, hC₁pos, hC₁⟩ := shiftedCoeff_weighted_pointwise_bound (d := d) hr hR hs0
  obtain ⟨C_lat, _, hClat⟩ :=
    exists_tsum_one_add_shiftedFreqSq_rpow_neg_le (d := d) hRpos (show (d : ℝ) / 2 < t by
      dsimp [t]; linarith)
  let C := max 1 (C₁ ^ 2 * I_K * (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat)
  refine ⟨C, by positivity, fun σ f hf2 hsupp hmem ↦ ?_⟩
  have hds : (Module.finrank ℝ E : ℝ) < 2 * s := by rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨v, hv⟩ := hmem.fourier_memL1 hds
  have hw2_c := hmem.memLp_one_add_norm_sq_rpow_smul hv
  have hnorm_w := hmem.eLpNorm_one_add_norm_sq_rpow_smul_eq_enorm_toBesselPotentialSpace hv
  let w : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖v ξ‖
  have hw_nn (ξ : E) : 0 ≤ w ξ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
  have hw_eq_norm (ξ : E) : ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ‖ = w ξ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hw2 : MemLp w 2 volume := by simpa only [w, ← hw_eq_norm] using hw2_c.norm
  have hw_sq_int : ∫ ξ : E, w ξ ^ 2 = ‖hmem.toBesselPotentialSpace‖ ^ 2 := by
    have hw_el : eLpNorm w 2 volume = ‖hmem.toBesselPotentialSpace‖ₑ := by
      rw [show w = fun ξ ↦ ‖(1 + ‖ξ‖ ^ 2) ^ (s / 2) • v ξ‖ from funext fun ξ ↦ (hw_eq_norm ξ).symm,
        eLpNorm_norm _ hw2_c.aestronglyMeasurable, hnorm_w]
    have hnorm_W : ‖hw2.toLp w‖ = ‖hmem.toBesselPotentialSpace‖ := by
      rw [Lp.norm_toLp, hw_el, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
    rw [← hnorm_W, ← real_inner_self_eq_norm_sq (hw2.toLp w), L2.inner_def]
    refine integral_congr_ae (hw2.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  let K (k : Fin d → ℤ) (ξ : E) : ℝ := (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t)
  have hterm_le (k : Fin d → ℤ) :
      (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 ≤
        C₁ ^ 2 * I_K * ∫ ξ : E, K k ξ * w ξ ^ 2 := by
    let a : E → ℝ := fun ξ ↦ (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t / 2)
    have ha : MemLp a 2 volume :=
      ha0.comp_measurePreserving (Measure.measurePreserving_sub_left volume (latticePoint R σ k))
    have ha_sq (ξ : E) : a ξ ^ 2 = K k ξ := by
      dsimp [a, K]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have ha_int : ∫ ξ : E, a ξ ^ 2 = I_K := by
      simp_rw [ha_sq]; exact integral_sub_left_eq_self (fun z : E ↦ (1 + ‖z‖ ^ 2) ^ (-t)) volume _
    let b : E → ℝ := fun ξ ↦ a ξ * w ξ
    have hb : MemLp b 2 volume := by
      refine hw2.mono' (ha.aestronglyMeasurable.mul hw2.aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ ?_)
      have ha_le1 : a ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [sq_nonneg ‖latticePoint R σ k - ξ‖])
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 htpos.le) zero_le_two)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (hw_nn ξ)]
      exact mul_le_of_le_one_left (hw_nn ξ) ha_le1
    have hab_eq (ξ : E) : a ξ * b ξ = K k ξ * w ξ := by
      dsimp [b]; rw [← mul_assoc, ← pow_two (a ξ), ha_sq]
    have hcs : (∫ ξ : E, K k ξ * w ξ) ^ 2 ≤ I_K * ∫ ξ : E, K k ξ * w ξ ^ 2 := by
      have h0 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
      simp_rw [hab_eq] at h0; rw [ha_int] at h0; simpa only [b, mul_pow, ha_sq] using h0
    have hpt := hC₁ σ f hf2 hsupp v hv k ((ha.integrable_mul hb).congr
      (Eventually.of_forall fun ξ ↦ hab_eq ξ))
    have hLHS : (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 =
        ((1 + shiftedFreqSq R σ k) ^ (s / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + shiftedFreqSq R σ k) ^ (s / 2)) 2,
        ← Real.rpow_mul (one_add_shiftedFreqSq_pos R σ k).le,
        show s / 2 * ((2 : ℕ) : ℝ) = s by norm_num]
    rw [hLHS]
    calc ((1 + shiftedFreqSq R σ k) ^ (s / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖) ^ 2 ≤
          (C₁ * ∫ ξ : E, K k ξ * w ξ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _)
          (norm_nonneg _)) hpt 2
      _ = C₁ ^ 2 * (∫ ξ : E, K k ξ * w ξ) ^ 2 := by ring
      _ ≤ C₁ ^ 2 * (I_K * ∫ ξ : E, K k ξ * w ξ ^ 2) := by gcongr
      _ = C₁ ^ 2 * I_K * ∫ ξ : E, K k ξ * w ξ ^ 2 := by ring
  have hfin_bound (S : Finset (Fin d → ℤ)) :
      ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 ≤
        C * ‖hmem.toBesselPotentialSpace‖ ^ 2 := by
    calc ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 ≤
          C₁ ^ 2 * I_K * ∑ k ∈ S, ∫ ξ : E, K k ξ * w ξ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ ≤ C₁ ^ 2 * I_K * ((2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat * ∫ ξ : E, w ξ ^ 2) := by
          gcongr; exact sum_kernel_mul_integrable_le hRpos hClat σ (fun _ ↦ sq_nonneg _)
            hw2.integrable_sq S
      _ = (C₁ ^ 2 * I_K * (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat) *
            ‖hmem.toBesselPotentialSpace‖ ^ 2 := by rw [hw_sq_int]; ring
      _ ≤ C * ‖hmem.toBesselPotentialSpace‖ ^ 2 := by gcongr; exact le_max_right _ _
  have hnn_term (k : Fin d → ℤ) :
      0 ≤ (1 + shiftedFreqSq R σ k) ^ s * ‖shiftedCoeff R σ (toBoxFun f) k‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _) (sq_nonneg _)
  exact ⟨summable_of_sum_le hnn_term hfin_bound, Real.tsum_le_of_sum_le hnn_term hfin_bound⟩

/-- Quantitative lattice sampling inequality in Fourier-weighted `L^{m, 1}(ℝ^d)` (`m > d`)
for functions supported in `closedBall 0 r` (`0 < r < R`), uniformly in the shift `σ`. -/
theorem exists_latticeSampling_fourierL1_bound {d : ℕ} {r R m : ℝ} (hr : 0 < r) (hR : r < R)
    (hm : (d : ℝ) < m) :
    ∃ C > 0, ∀ (σ : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      (∀ x, x ∉ Metric.closedBall 0 r → f x = 0) → MemFourierWeightedL1 m f v →
      Summable (fun k : Fin d → ℤ ↦
        (1 + shiftedFreqSq R σ k) ^ (m / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖) ∧
      ∑' k : Fin d → ℤ,
        (1 + shiftedFreqSq R σ k) ^ (m / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
          C * fourierWeightedL1Norm m v := by
  let E := EuclideanSpace ℝ (Fin d)
  let t : ℝ := ((d : ℝ) + 2) / 2
  have htpos : 0 < t := by positivity
  have hRpos : 0 < R := hr.trans hR
  have hm0 : 0 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨C₁, hC₁pos, hC₁⟩ := shiftedCoeff_weighted_pointwise_bound (d := d) hr hR hm0
  obtain ⟨C_lat, _, hClat⟩ :=
    exists_tsum_one_add_shiftedFreqSq_rpow_neg_le (d := d) hRpos (show (d : ℝ) / 2 < t by
      dsimp [t]; linarith)
  let C := max 1 (C₁ * (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat)
  refine ⟨C, by positivity, fun σ f v hsupp ⟨_, ⟨hf2, hv⟩, hint_v⟩ ↦ ?_⟩
  let w : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖
  have hw_nn (ξ : E) : 0 ≤ w ξ := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
  have hfin_bound (S : Finset (Fin d → ℤ)) :
      ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (m / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
        C * fourierWeightedL1Norm m v := by
    calc ∑ k ∈ S, (1 + shiftedFreqSq R σ k) ^ (m / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ ≤
          C₁ * ∑ k ∈ S, ∫ ξ : E, (1 + ‖latticePoint R σ k - ξ‖ ^ 2) ^ (-t) * w ξ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k _ ↦
            hC₁ σ f hf2 hsupp v hv k (kernel_mul_integrable htpos.le σ k hw_nn hint_v)
      _ ≤ C₁ * ((2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat * ∫ ξ : E, w ξ) := by
          gcongr; exact sum_kernel_mul_integrable_le hRpos hClat σ hw_nn hint_v S
      _ = (C₁ * (2 * Real.pi) ^ ((d : ℝ) + 2) * C_lat) * fourierWeightedL1Norm m v := by
          rw [← fourierWeightedL1Norm_def]; ring
      _ ≤ C * fourierWeightedL1Norm m v :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (fourierWeightedL1Norm_nonneg m v)
  have hnn_term (k : Fin d → ℤ) :
      0 ≤ (1 + shiftedFreqSq R σ k) ^ (m / 2) * ‖shiftedCoeff R σ (toBoxFun f) k‖ :=
    mul_nonneg (Real.rpow_nonneg (one_add_shiftedFreqSq_pos R σ k).le _) (norm_nonneg _)
  exact ⟨summable_of_sum_le hnn_term hfin_bound, Real.tsum_le_of_sum_le hnn_term hfin_bound⟩

private def bump3 : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bumpSample3Schwartz : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  (bump3.hasCompactSupport.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump3.contDiff)

/-- Smooth compactly supported non-vacuity test bump in `d = 3`, supported in `ball 0 (1 / 2)`. -/
def bumpSample3 (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ((bump3 x : ℝ) : ℂ)

/-- `bumpSample3` vanishes outside `Metric.closedBall 0 1`. -/
theorem bumpSample3_support (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∉ Metric.closedBall 0 1) :
    bumpSample3 x = 0 := by
  have hdist : bump3.rOut ≤ dist x 0 := by
    rw [mem_closedBall_zero_iff, not_le] at hx
    change (1 / 2 : ℝ) ≤ dist x 0; rw [dist_zero_right]; linarith
  simp [bumpSample3, bump3.zero_of_le_dist hdist]

/-- `bumpSample3` belongs to `L²(ℝ³)`. -/
theorem bumpSample3_memLp : MemLp bumpSample3 2 volume :=
  bumpSample3Schwartz.memLp 2 volume

/-- `bumpSample3` belongs to `H^s(ℝ³)` for every Sobolev regularity `s : ℝ`. -/
theorem bumpSample3_memSobolev (s : ℝ) (hf2 : MemLp bumpSample3 2 volume) :
    TemperedDistribution.MemSobolev s 2
      ((hf2.toLp bumpSample3 : Lp ℂ 2 volume) : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) := by
  have hlp : hf2.toLp bumpSample3 = bumpSample3Schwartz.toLp 2 volume :=
    (HasCompactSupport.toSchwartzMap_toLp (bump3.hasCompactSupport.comp_left rfl)
      (Complex.ofRealCLM.contDiff.comp bump3.contDiff) hf2).symm
  rw [hlp, Lp.toTemperedDistribution_toLp_eq]
  exact bumpSample3Schwartz.memSobolev

/-- `bumpSample3` belongs to `L^{m, 1}(ℝ³)` for every `m : ℝ`. -/
theorem bumpSample3_memFourierWeightedL1 (m : ℝ) :
    ∃ v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      MemFourierWeightedL1 m bumpSample3 v := by
  let S := bumpSample3Schwartz
  let v : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := (𝓕 S).toLp 1 volume
  refine ⟨v, bumpSample3_memLp, ⟨bumpSample3_memLp, ?_⟩, ?_⟩
  · have hlp : bumpSample3_memLp.toLp bumpSample3 = S.toLp 2 volume :=
      (HasCompactSupport.toSchwartzMap_toLp (bump3.hasCompactSupport.comp_left rfl)
        (Complex.ofRealCLM.contDiff.comp bump3.contDiff) bumpSample3_memLp).symm
    rw [hlp, Lp.toTemperedDistribution_toLp_eq]
    change 𝓕 (S : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) = (v : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    rw [TemperedDistribution.fourier_toTemperedDistributionCLM_eq]; dsimp [v]
    rw [Lp.toTemperedDistribution_toLp_eq]
  · refine (SchwartzMap.integrable_one_add_norm_sq_rpow_mul_norm (m / 2) (𝓕 S)).congr ?_
    filter_upwards [(𝓕 S).coeFn_toLp 1 volume] with ξ hξ
    change (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖(𝓕 S) ξ‖ = (1 + ‖ξ‖ ^ 2) ^ (m / 2) * ‖v ξ‖; rw [hξ]

/-- Non-vacuity: the `0`-th shifted Fourier coefficient of `bumpSample3` on `(-2, 2)³` with
frequency shift `σ ≡ 1 / 2` is nonzero. -/
theorem shiftedCoeff_bumpSample3_ne_zero :
    shiftedCoeff (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) (toBoxFun bumpSample3) 0 ≠ 0 := by
  let σ : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let g : (Fin 3 → ℝ) → ℂ := fun x ↦
    toBoxFun bumpSample3 x * starRingEnd ℂ (shiftedChar (2 : ℝ) σ 0 x)
  have := finiteMeasure_cubeDomain (d := 3) (by norm_num : (0 : ℝ) < 2)
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp ((bump3.contDiff (n := (⊤ : ℕ∞))).continuous.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous)).mul
      (Complex.continuous_conj.comp (continuous_shiftedChar (2 : ℝ) σ 0))
  have hg_int : IntegrableOn g (cubeDomain 3 2) volume := by
    refine Integrable.of_bound hg_cont.aestronglyMeasurable ((2 * 2 : ℝ) ^ (-(3 : ℝ) / 2))
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_conj, norm_shiftedChar (by norm_num : (0 : ℝ) < 2)]
    change ‖((bump3 _ : ℝ) : ℂ)‖ * _ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg bump3.nonneg]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) bump3.le_one
  have hre_eq (x : Fin 3 → ℝ) : (g x).re = bump3 ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) *
      ((2 * 2 : ℝ) ^ (-(3 : ℝ) / 2) * Real.cos (∑ j : Fin 3, (Real.pi / 4) * x j)) := by
    have hfreq (j : Fin 3) : shiftedFreq (2 : ℝ) σ 0 j = Real.pi / 4 := by
      rw [shiftedFreq_def]; dsimp [σ]; ring
    dsimp [g, toBoxFun, bumpSample3]; rw [shiftedChar_def]
    simp_rw [hfreq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      show -Complex.I * ((∑ j : Fin 3, (Real.pi / 4) * x j : ℝ) : ℂ) =
        ((-(∑ j : Fin 3, (Real.pi / 4) * x j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_assoc]
    congr 2
  have hpos_of_mem {x : Fin 3 → ℝ}
      (hx : (EuclideanSpace.equiv (Fin 3) ℝ).symm x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (1 / 2)) : 0 < (g x).re := by
    rw [hre_eq]; refine mul_pos (bump3.pos_of_mem_ball hx) (mul_pos (by positivity) ?_)
    refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
    have hbd (j : Fin 3) : |x j| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)
        j).trans_lt (by simpa [mem_ball_zero_iff] using hx)
    calc |∑ j : Fin 3, (Real.pi / 4) * x j| ≤ ∑ j : Fin 3, |(Real.pi / 4) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 3, (Real.pi / 4) * |x j| := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]
      _ < ∑ _j : Fin 3, (Real.pi / 4) * (1 / 2) := Finset.sum_lt_sum_of_nonempty
          Finset.univ_nonempty fun j _ ↦ mul_lt_mul_of_pos_left (hbd j) (by positivity)
      _ < Real.pi / 2 := by simp; linarith [Real.pi_pos]
  have hnn (x : Fin 3 → ℝ) : 0 ≤ (g x).re := by
    by_cases hx : (EuclideanSpace.equiv (Fin 3) ℝ).symm x ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2)
    · exact (hpos_of_mem hx).le
    · rw [hre_eq]
      have hdist : bump3.rOut ≤ dist ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) 0 := by
        rw [Metric.mem_ball, not_lt] at hx; exact hx
      rw [bump3.zero_of_le_dist hdist, zero_mul]
  have hre_pos : 0 < (shiftedCoeff (2 : ℝ) σ (toBoxFun bumpSample3) 0).re := by
    rw [shiftedCoeff_def, ← RCLike.re_to_complex, ← integral_re hg_int]
    simp_rw [RCLike.re_to_complex]
    refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hnn) hg_int.re).2 ?_
    let U : Set (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ⁻¹' Metric.ball 0 (1 / 2)
    have hU_sub : U ⊆ Function.support (fun x ↦ (g x).re) ∩ cubeDomain 3 2 := by
      intro x hx; dsimp [U] at hx; refine ⟨(hpos_of_mem hx).ne', ?_⟩
      have hcb : (EuclideanSpace.equiv (Fin 3) ℝ).symm x ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
        rw [mem_closedBall_zero_iff]
        exact (by simpa [mem_ball_zero_iff] using hx : ‖_‖ < 1 / 2).le.trans (by norm_num)
      simpa using cubeBall_subset_cubeDomain (by norm_num : (1 : ℝ) < 2) hcb
    exact ((Metric.isOpen_ball.preimage
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous).measure_pos volume
      ⟨0, by simp⟩).trans_le (measure_mono hU_sub)
  intro h0; rw [h0, Complex.zero_re] at hre_pos; exact hre_pos.false

end LatticeSampling

end FourierSampling
