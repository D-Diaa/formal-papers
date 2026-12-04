module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.RestrictionRKHS
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Periodic-Box Bridges and Schur–Peetre Sampling Estimates for Fractional Sobolev Spaces

Provides the coordinate-transfer, smooth box-cutoff, Schur–Peetre Fourier sampling/synthesis, and
cutoff trigonometric-polynomial estimates bridging `PaperLib.RealFracSobolev E s` and
`PeriodicBox.PeriodicBoxSobolev L s`, used to prove sharp Kolmogorov-number asymptotics on
bounded domains.

## Main declarations

* Coordinate & lattice bridge: `TauCeti.RealFracSobolevOn.coordEquiv`,
  `TauCeti.RealFracSobolevOn.latticeFreq`, `TauCeti.RealFracSobolevOn.exists_box_cutoff`,
  `TauCeti.RealFracSobolevOn.boxFourierCoeff_cutoff_eq`.
* Schur–Peetre Fourier bridges:
  `TauCeti.RealFracSobolevOn.exists_integral_jb_mul_sum_fourier_le`,
  `TauCeti.RealFracSobolevOn.exists_tsum_jb_mul_fourier_sample_le`,
  `TauCeti.RealFracSobolevOn.exists_integral_jb_mul_fourier_cutoff_trig_poly_le`,
  `TauCeti.RealFracSobolevOn.exists_norm_cutoff_trig_poly_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti

namespace RealFracSobolevOn

section BridgeHelpers

/-! ### 1. Coordinate Transfer, Lattice Frequencies, and Schur–Peetre Bridges -/

section CoordGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate linear equivalence `E ≃ₗ[ℝ] (Fin d → ℝ)` induced by an orthonormal basis
`b`. -/
def coordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) : E ≃ₗ[ℝ] (Fin d → ℝ) :=
  b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))

@[simp]
theorem coordEquiv_apply {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (x : E) (j : Fin d) :
    coordEquiv b x j = ⟪b j, x⟫_ℝ := by
  simp [coordEquiv, OrthonormalBasis.repr_apply_apply]

theorem norm_sq_eq_sum_coordEquiv_sq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ j : Fin d, (coordEquiv b x j) ^ 2 := by
  have h := b.repr.norm_map x
  rw [← h, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, coordEquiv_apply, OrthonormalBasis.repr_apply_apply]

theorem inner_eq_sum_coordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (x y : E) :
    ⟪x, y⟫_ℝ = ∑ j : Fin d, coordEquiv b x j * coordEquiv b y j := by
  have h := b.repr.inner_map_map x y
  rw [← h, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, coordEquiv_apply, coordEquiv_apply, mul_comm]
  exact congrArg₂ (· * ·) (b.repr_apply_apply x j) (b.repr_apply_apply y j)

theorem continuous_coordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    Continuous (coordEquiv b) :=
  continuous_pi fun j ↦ by
    simpa only [coordEquiv_apply] using
      (continuous_const (y := b j)).inner continuous_id'

theorem continuous_coordEquiv_symm {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    Continuous (coordEquiv b).symm :=
  b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)

/-- Lattice frequency vector `ξ_k = ∑ j, (k j / safeLen (L j)) • b j` in `E`. -/
def latticeFreq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    (k : Fin d → ℤ) : E :=
  ∑ j : Fin d, ((k j : ℝ) / PeriodicBox.safeLen (L j)) • b j

theorem latticeFreq_def {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    (k : Fin d → ℤ) :
    latticeFreq b L k = ∑ j : Fin d, ((k j : ℝ) / PeriodicBox.safeLen (L j)) • b j := by rfl

@[simp]
theorem latticeFreq_zero {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ) :
    latticeFreq b L 0 = 0 := by
  simp [latticeFreq_def]

@[grind =]
theorem coordEquiv_latticeFreq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    (k : Fin d → ℤ) (j : Fin d) :
    coordEquiv b (latticeFreq b L k) j = (k j : ℝ) / PeriodicBox.safeLen (L j) := by
  rw [coordEquiv_apply, latticeFreq, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem inner_latticeFreq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    (k : Fin d → ℤ) (x : E) :
    ⟪latticeFreq b L k, x⟫_ℝ =
      ∑ j : Fin d, (k j : ℝ) / PeriodicBox.safeLen (L j) * coordEquiv b x j := by
  rw [inner_eq_sum_coordEquiv b]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordEquiv_latticeFreq]

theorem two_pi_sq_mul_norm_sq_latticeFreq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (L : Fin d → ℝ) (k : Fin d → ℤ) :
    (2 * π) ^ 2 * ‖latticeFreq b L k‖ ^ 2 = PeriodicBox.freqSq L k := by
  rw [norm_sq_eq_sum_coordEquiv_sq b, Finset.mul_sum, PeriodicBox.freqSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordEquiv_latticeFreq, PeriodicBox.freq_def]
  ring

theorem one_add_norm_sq_latticeFreq_le {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (L : Fin d → ℝ) (k : Fin d → ℤ) :
    1 + ‖latticeFreq b L k‖ ^ 2 ≤ 1 + PeriodicBox.freqSq L k := by
  rw [← two_pi_sq_mul_norm_sq_latticeFreq b L k]
  have h2pi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg ‖latticeFreq b L k‖]

theorem one_add_freqSq_le_mul_latticeFreq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (L : Fin d → ℝ) (k : Fin d → ℤ) :
    1 + PeriodicBox.freqSq L k ≤ (2 * π) ^ 2 * (1 + ‖latticeFreq b L k‖ ^ 2) := by
  rw [← two_pi_sq_mul_norm_sq_latticeFreq b L k]
  have h2pi : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  nlinarith [sq_nonneg ‖latticeFreq b L k‖]

/-- Uniformly bounded shifted lattice sum `∑' k, (1 + ‖ξ_k - η‖^2) ^ (-(d / 2 + 1))`. -/
private lemma exists_tsum_one_add_norm_sub_rpow_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ η : E,
      Summable (fun k : Fin d → ℤ ↦
        (1 + ‖latticeFreq b L k - η‖ ^ 2) ^ (-((d : ℝ) / 2 + 1))) ∧
      (∑' k : Fin d → ℤ,
        (1 + ‖latticeFreq b L k - η‖ ^ 2) ^ (-((d : ℝ) / 2 + 1))) ≤ M := by
  set α : ℝ := (d : ℝ) / 2 + 1
  have hα_pos : 0 < α := by positivity
  have hα_gt : (d : ℝ) / 2 < α := by dsimp [α]; linarith
  have hsum0 : Summable fun k : Fin d → ℤ ↦ (1 + PeriodicBox.freqSq L k) ^ (-α) :=
    PeriodicBox.summable_inv_one_add_freqSq_rpow L hα_gt
  set Rsq : ℝ := ∑ j : Fin d, (PeriodicBox.safeLen (L j))⁻¹ ^ 2
  have hRsq : 0 ≤ Rsq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set C₀ : ℝ := (2 * (1 + Rsq)) ^ α * ((2 * π) ^ 2) ^ α
  have hC₀_pos : 0 < C₀ := by positivity
  set M : ℝ := C₀ * (∑' k : Fin d → ℤ, (1 + PeriodicBox.freqSq L k) ^ (-α)) + 1
  have htsum_nn : 0 ≤ ∑' k : Fin d → ℤ, (1 + PeriodicBox.freqSq L k) ^ (-α) :=
    tsum_nonneg fun k ↦ Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg L k]) _
  refine ⟨M, by positivity, fun η ↦ ?_⟩
  let m : Fin d → ℤ := fun j ↦ ⌊coordEquiv b η j * PeriodicBox.safeLen (L j)⌋
  have hshift_le (k : Fin d → ℤ) :
      (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ (-α) ≤
        C₀ * (1 + PeriodicBox.freqSq L k) ^ (-α) := by
    have hrem : ‖latticeFreq b L m - η‖ ^ 2 ≤ Rsq := by
      rw [norm_sq_eq_sum_coordEquiv_sq b]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [map_sub, Pi.sub_apply, coordEquiv_latticeFreq]
      have hLj : 0 < PeriodicBox.safeLen (L j) := PeriodicBox.safeLen_pos (L j)
      have hfl1 : (m j : ℝ) ≤ coordEquiv b η j * PeriodicBox.safeLen (L j) := Int.floor_le _
      have hfl2 : coordEquiv b η j * PeriodicBox.safeLen (L j) - 1 < (m j : ℝ) := by
        linarith [Int.lt_floor_add_one (coordEquiv b η j * PeriodicBox.safeLen (L j))]
      have habs : |(m j : ℝ) / PeriodicBox.safeLen (L j) - coordEquiv b η j| ≤
          (PeriodicBox.safeLen (L j))⁻¹ := by
        rw [abs_le]
        constructor
        · have h1 : coordEquiv b η j - (PeriodicBox.safeLen (L j))⁻¹ <
              (m j : ℝ) / PeriodicBox.safeLen (L j) := by
            rw [lt_div_iff₀ hLj, sub_mul, inv_mul_cancel₀ hLj.ne']; exact hfl2
          linarith
        · have h2 : (m j : ℝ) / PeriodicBox.safeLen (L j) ≤ coordEquiv b η j :=
            (div_le_iff₀ hLj).mpr hfl1
          linarith [inv_pos.mpr hLj]
      have hsq := sq_le_sq.mpr (habs.trans_eq (abs_of_pos (inv_pos.mpr hLj)).symm)
      simpa using hsq
    have hadd : latticeFreq b L (k + m) - η = latticeFreq b L k + (latticeFreq b L m - η) := by
      apply (coordEquiv b).injective; ext j
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, coordEquiv_latticeFreq, Int.cast_add]
      ring
    have hpeetre := TauCeti.one_add_norm_sq_rpow_le_mul_sub (2 * α)
      (latticeFreq b L k) (-(latticeFreq b L m - η))
    rw [sub_neg_eq_add, ← hadd, norm_neg, abs_of_pos (by positivity : 0 < 2 * α)] at hpeetre
    have hsimp : (2 * α) / 2 = α := by ring
    rw [hsimp] at hpeetre
    have h1 : (1 + ‖latticeFreq b L k‖ ^ 2) ^ α ≤
        (2 * (1 + Rsq)) ^ α * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α := by
      have hrm : (1 + ‖latticeFreq b L m - η‖ ^ 2) ^ α ≤ (1 + Rsq) ^ α :=
        Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le
      calc (1 + ‖latticeFreq b L k‖ ^ 2) ^ α
          ≤ 2 ^ α * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α *
              (1 + ‖latticeFreq b L m - η‖ ^ 2) ^ α := hpeetre
        _ ≤ 2 ^ α * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α * (1 + Rsq) ^ α := by
            gcongr
        _ = (2 * (1 + Rsq)) ^ α * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α := by
            rw [Real.mul_rpow zero_le_two (by positivity)]; ring
    have h2 : (1 + PeriodicBox.freqSq L k) ^ α ≤
        C₀ * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α := by
      calc (1 + PeriodicBox.freqSq L k) ^ α
          ≤ ((2 * π) ^ 2 * (1 + ‖latticeFreq b L k‖ ^ 2)) ^ α :=
            Real.rpow_le_rpow (by linarith [PeriodicBox.freqSq_nonneg L k])
              (one_add_freqSq_le_mul_latticeFreq b L k) hα_pos.le
        _ = ((2 * π) ^ 2) ^ α * (1 + ‖latticeFreq b L k‖ ^ 2) ^ α :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ ((2 * π) ^ 2) ^ α *
              ((2 * (1 + Rsq)) ^ α * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α) := by
            gcongr
        _ = C₀ * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α := by dsimp [C₀]; ring
    have hpos_l : 0 < (1 + PeriodicBox.freqSq L k) ^ α :=
      Real.rpow_pos_of_pos (by linarith [PeriodicBox.freqSq_nonneg L k]) α
    have hpos_r : 0 < (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α :=
      Real.rpow_pos_of_pos (by positivity) α
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith [PeriodicBox.freqSq_nonneg L k]),
      inv_le_iff_one_le_mul₀ hpos_r]
    calc (1 : ℝ) = (1 + PeriodicBox.freqSq L k) ^ α * ((1 + PeriodicBox.freqSq L k) ^ α)⁻¹ :=
          (mul_inv_cancel₀ hpos_l.ne').symm
      _ ≤ (C₀ * (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α) *
            ((1 + PeriodicBox.freqSq L k) ^ α)⁻¹ := by gcongr
      _ = C₀ * ((1 + PeriodicBox.freqSq L k) ^ α)⁻¹ *
            (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ α := by ring
  have hsum_shift : Summable fun k : Fin d → ℤ ↦
      (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ (-α) :=
    Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (by positivity) _)
      hshift_le (hsum0.mul_left C₀)
  have hsum_orig : Summable fun k : Fin d → ℤ ↦
      (1 + ‖latticeFreq b L k - η‖ ^ 2) ^ (-α) :=
    (Equiv.addRight m).summable_iff.mp hsum_shift
  refine ⟨hsum_orig, ?_⟩
  rw [← (Equiv.addRight m).tsum_eq]
  calc ∑' k : Fin d → ℤ, (1 + ‖latticeFreq b L (k + m) - η‖ ^ 2) ^ (-α)
      ≤ ∑' k : Fin d → ℤ, C₀ * (1 + PeriodicBox.freqSq L k) ^ (-α) :=
        hsum_shift.tsum_le_tsum hshift_le (hsum0.mul_left C₀)
    _ = C₀ * ∑' k : Fin d → ℤ, (1 + PeriodicBox.freqSq L k) ^ (-α) := tsum_mul_left
    _ ≤ M := by dsimp [M]; linarith

end CoordGeometry

section MeasureAndSchur

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `coordEquiv b` is volume-preserving. -/
theorem measurePreserving_coordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (coordEquiv b) volume volume :=
  (PiLp.volume_preserving_ofLp (Fin d)).comp b.measurePreserving_repr

/-- `(coordEquiv b).symm` is volume-preserving. -/
theorem measurePreserving_coordEquiv_symm {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) :
    MeasurePreserving (coordEquiv b).symm volume volume :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))

private lemma rpow_half_sq {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : (a ^ (t / 2)) ^ 2 = a ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_jb_rpow (r : ℝ) : Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ r) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))

private lemma integrable_sum_finset {ι : Type*} (F : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ k ∈ F, Integrable (f k) volume) :
    Integrable (fun ξ : E ↦ ∑ k ∈ F, f k ξ) volume := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : Integrable (f k) volume := hf k (Finset.mem_insert_self k s)
      have h2 : Integrable (fun ξ : E ↦ ∑ i ∈ s, f i ξ) volume :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr (.of_forall fun ξ ↦ ?_)
      simp [Finset.sum_insert hk]

private lemma integral_sum_finset {ι : Type*} (F : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ k ∈ F, Integrable (f k) volume) :
    (∫ ξ : E, ∑ k ∈ F, f k ξ) = ∑ k ∈ F, ∫ ξ : E, f k ξ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
      have h1 : Integrable (f k) volume := hf k (Finset.mem_insert_self k s)
      have h2 : Integrable (fun ξ : E ↦ ∑ i ∈ s, f i ξ) volume :=
        integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hk]
      rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Rapid decay of the Fourier transform of a smooth compactly supported complex function in
Japanese-bracket form:
`(1 + ‖ζ‖^2)^(β / 2) * ‖𝓕 φ ζ‖ ≤ C * (1 + ‖ζ‖^2)^(-(d / 2 + 1))`. -/
private lemma exists_fourier_jb_decay {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ζ : E,
      (1 + ‖ζ‖ ^ 2) ^ (β / 2) * ‖𝓕 φ ζ‖ ≤
        C * (1 + ‖ζ‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) / 2 + 1)) := by
  set d : ℕ := Module.finrank ℝ E
  set N : ℕ := Nat.ceil (max 0 β + (d : ℝ) + 2)
  have hN : max 0 β + (d : ℝ) + 2 ≤ (N : ℝ) := Nat.le_ceil _
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hφ hφs N
  set C : ℝ := max C₀ 0 + 1
  refine ⟨C, by positivity, fun ζ ↦ ?_⟩
  have hjb : (1 + ‖ζ‖ ^ 2) ^ (β / 2 + ((d : ℝ) / 2 + 1)) ≤ (1 + ‖ζ‖) ^ N := by
    have hle1 : 1 + ‖ζ‖ ^ 2 ≤ (1 + ‖ζ‖) ^ 2 := by nlinarith [norm_nonneg ζ]
    have hexp_nn : 0 ≤ max 0 β / 2 + ((d : ℝ) / 2 + 1) := by positivity
    calc (1 + ‖ζ‖ ^ 2) ^ (β / 2 + ((d : ℝ) / 2 + 1))
        ≤ (1 + ‖ζ‖ ^ 2) ^ (max 0 β / 2 + ((d : ℝ) / 2 + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖])
            (by linarith [le_max_right (0 : ℝ) β])
      _ ≤ ((1 + ‖ζ‖) ^ 2) ^ (max 0 β / 2 + ((d : ℝ) / 2 + 1)) :=
          Real.rpow_le_rpow (by positivity) hle1 hexp_nn
      _ = (1 + ‖ζ‖) ^ (max 0 β + (d : ℝ) + 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
      _ ≤ (1 + ‖ζ‖) ^ (N : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ζ]) hN
      _ = (1 + ‖ζ‖) ^ N := Real.rpow_natCast _ _
  have hpos : 0 < (1 + ‖ζ‖ ^ 2) ^ ((d : ℝ) / 2 + 1) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc (1 + ‖ζ‖ ^ 2) ^ (β / 2) * ‖𝓕 φ ζ‖ * (1 + ‖ζ‖ ^ 2) ^ ((d : ℝ) / 2 + 1)
      = ((1 + ‖ζ‖ ^ 2) ^ (β / 2) * (1 + ‖ζ‖ ^ 2) ^ ((d : ℝ) / 2 + 1)) *
          ‖𝓕 φ ζ‖ := by ring
    _ = (1 + ‖ζ‖ ^ 2) ^ (β / 2 + ((d : ℝ) / 2 + 1)) * ‖𝓕 φ ζ‖ := by
        rw [← Real.rpow_add (by positivity)]
    _ ≤ (1 + ‖ζ‖) ^ N * ‖𝓕 φ ζ‖ := by gcongr
    _ ≤ C₀ := hC₀ ζ
    _ ≤ C := by dsimp [C]; linarith [le_max_left C₀ 0]

/-- Fourier shift identity for multiplying a function by a complex character
`x ↦ exp(2 π i ⟪ξ₀, x⟫)`. -/
private lemma fourier_mul_exp (φ : E → ℂ) (ξ₀ ξ : E) :
    𝓕 (fun x : E ↦ φ x * Complex.exp (2 * π * I * (⟪ξ₀, x⟫_ℝ : ℂ))) ξ =
      𝓕 φ (ξ - ξ₀) := by
  simp only [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [mul_comm (φ x), ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, real_inner_comm ξ₀ x]
  push_cast
  ring

/-- Integrability of `(1 + ‖ξ‖^2) ^ (-(d / 2 + 1))` on a `d`-dimensional space `E`. -/
private lemma integrable_jb_neg_half_add_one :
    Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ (-((Module.finrank ℝ E : ℝ) / 2 + 1)))
      volume := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) / 2 + 1
  have hα : 0 < α := by positivity
  have hint := (integrable_one_add_norm (E := E) (μ := volume)
    (r := (Module.finrank ℝ E : ℝ) + 2) (by linarith)).const_mul ((2 : ℝ) ^ α)
  refine hint.mono' (continuous_jb_rpow (-α)).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have h2 : (1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2) ≤
      2 ^ α * (1 + ‖ξ‖ ^ 2) ^ α := by
    calc (1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2)
        = ((1 + ‖ξ‖) ^ 2) ^ α := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; dsimp [α]; ring
      _ ≤ (2 * (1 + ‖ξ‖ ^ 2)) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
      _ = 2 ^ α * (1 + ‖ξ‖ ^ 2) ^ α := Real.mul_rpow zero_le_two (by positivity)
  have hp1 : 0 < (1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2) := by positivity
  have hp2 : 0 < (1 + ‖ξ‖ ^ 2) ^ α := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_le_iff_one_le_mul₀ hp2]
  calc (1 : ℝ) = (1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2) *
          ((1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2))⁻¹ :=
        (mul_inv_cancel₀ hp1.ne').symm
    _ ≤ (2 ^ α * (1 + ‖ξ‖ ^ 2) ^ α) *
          ((1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2))⁻¹ := by gcongr
    _ = 2 ^ α * ((1 + ‖ξ‖) ^ ((Module.finrank ℝ E : ℝ) + 2))⁻¹ *
          (1 + ‖ξ‖ ^ 2) ^ α := by ring

/-- Elementary integral Cauchy–Schwarz inequality `(∫ g * h)² ≤ (∫ g²) * (∫ h²)` on
`E`. -/
private lemma sq_integral_mul_le {g h : E → ℝ} (hg2 : Integrable (fun x ↦ g x ^ 2) volume)
    (hh2 : Integrable (fun x ↦ h x ^ 2) volume) (hgh : Integrable (fun x ↦ g x * h x) volume) :
    (∫ x, g x * h x) ^ 2 ≤ (∫ x, g x ^ 2) * (∫ x, h x ^ 2) := by
  set A : ℝ := ∫ x, g x ^ 2
  set B : ℝ := ∫ x, g x * h x
  set C : ℝ := ∫ x, h x ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnonneg : 0 ≤ ∫ x, (t * g x - h x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (t * g x - h x) ^ 2) =
        fun x ↦ (t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + h x ^ 2 := by ext x; ring
    have heq : ∫ x, (t * g x - h x) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      rw [hrew, integral_add (f := fun x ↦ t ^ 2 * g x ^ 2 - 2 * t * (g x * h x))
        (g := fun x ↦ h x ^ 2) ((hg2.const_mul _).sub (hgh.const_mul _)) hh2,
        integral_sub (hg2.const_mul _) (hgh.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  by_cases hA : A = 0
  · by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := by intro h0; rw [h0, hA] at hlt; norm_num at hlt
    have h1 := hq ((C + 1) / (2 * B))
    rw [hA, mul_zero, zero_sub] at h1
    have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have h1 := hq (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hApos.le h1
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- **Discrete-to-continuous Schur–Peetre bridge**: for any real order `t : ℝ` (positive, zero,
or negative) and smooth compactly supported window `φ : E → ℂ`, finite linear combinations of
modulated windows `∑_{k ∈ F} c_k (φ · e_{ξ_k})` satisfy the weighted `H^t` estimate
`∫ (1 + ‖ξ‖²)^t ‖∑ c_k 𝓕φ(ξ - ξ_k)‖² dξ ≤ C² ∑ (1 + ‖ξ_k‖²)^t ‖c_k‖²`. -/
theorem exists_integral_jb_mul_sum_fourier_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      Integrable (fun ξ : E ↦
        (1 + ‖ξ‖ ^ 2) ^ t *
          ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2) volume ∧
      (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t *
          ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2) ≤
        C ^ 2 * ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
  have hd : Module.finrank ℝ E = d := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b.toBasis
  set α : ℝ := (d : ℝ) / 2 + 1
  let K : E → ℝ := fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (-α)
  have hK_nn (ζ : E) : 0 ≤ K ζ := Real.rpow_nonneg (by positivity) _
  have hK_int : Integrable K volume := by
    simpa [K, α, hd] using integrable_jb_neg_half_add_one (E := E)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_fourier_jb_decay hφ hφs |t|
  obtain ⟨M_lat, hM_pos, hM⟩ := exists_tsum_one_add_norm_sub_rpow_le b L
  set I_K : ℝ := ∫ ζ : E, K ζ
  have hIK_nn : 0 ≤ I_K := integral_nonneg hK_nn
  set C : ℝ := (2 : ℝ) ^ (|t| / 2) * C₁ * Real.sqrt (M_lat * (I_K + 1))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun F c ↦ ?_⟩
  have hdom_int : Integrable (fun ξ : E ↦
      ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat *
        ∑ k ∈ F, K (ξ - latticeFreq b L k) *
          ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2))
      volume := by
    refine Integrable.const_mul ?_ _
    refine integrable_sum_finset F fun k _ ↦ ?_
    exact (hK_int.comp_sub_right (latticeFreq b L k)).mul_const _
  have hpt (ξ : E) :
      (1 + ‖ξ‖ ^ 2) ^ t * ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2 ≤
        ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat *
          ∑ k ∈ F, K (ξ - latticeFreq b L k) *
            ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2) := by
    have htri :
        (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ≤
        ((2 : ℝ) ^ (|t| / 2) * C₁) *
          ∑ k ∈ F, K (ξ - latticeFreq b L k) *
            ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖) := by
      calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖
          ≤ (1 + ‖ξ‖ ^ 2) ^ (t / 2) *
              ∑ k ∈ F, ‖c k * 𝓕 φ (ξ - latticeFreq b L k)‖ := by
            gcongr; exact norm_sum_le _ _
        _ = ∑ k ∈ F,
              (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ (ξ - latticeFreq b L k)‖ *
                ‖c k‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul]; ring
        _ ≤ ∑ k ∈ F, ((2 : ℝ) ^ (|t| / 2) * C₁) *
              (K (ξ - latticeFreq b L k) *
                ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hP := TauCeti.one_add_norm_sq_rpow_le_mul_sub t ξ (latticeFreq b L k)
            have hD : (1 + ‖ξ - latticeFreq b L k‖ ^ 2) ^ (|t| / 2) *
                ‖𝓕 φ (ξ - latticeFreq b L k)‖ ≤ C₁ * K (ξ - latticeFreq b L k) := by
              simpa [K, α, hd] using hC₁ (ξ - latticeFreq b L k)
            calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) * ‖𝓕 φ (ξ - latticeFreq b L k)‖ * ‖c k‖
                ≤ (2 ^ (|t| / 2) * (1 + ‖ξ - latticeFreq b L k‖ ^ 2) ^ (|t| / 2) *
                    (1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2)) *
                    ‖𝓕 φ (ξ - latticeFreq b L k)‖ * ‖c k‖ := by gcongr
              _ = 2 ^ (|t| / 2) * ((1 + ‖ξ - latticeFreq b L k‖ ^ 2) ^ (|t| / 2) *
                    ‖𝓕 φ (ξ - latticeFreq b L k)‖) *
                    ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖) := by ring
              _ ≤ 2 ^ (|t| / 2) * (C₁ * K (ξ - latticeFreq b L k)) *
                    ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖) := by gcongr
              _ = ((2 : ℝ) ^ (|t| / 2) * C₁) *
                    (K (ξ - latticeFreq b L k) *
                      ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖)) := by ring
        _ = ((2 : ℝ) ^ (|t| / 2) * C₁) *
              ∑ k ∈ F, K (ξ - latticeFreq b L k) *
                ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖) := by rw [Finset.mul_sum]
    have hcs : (∑ k ∈ F, K (ξ - latticeFreq b L k) *
          ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖)) ^ 2 ≤
        (∑ k ∈ F, K (ξ - latticeFreq b L k)) *
          (∑ k ∈ F, K (ξ - latticeFreq b L k) *
            ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun k ↦ Real.sqrt (K (ξ - latticeFreq b L k)))
        (fun k ↦ Real.sqrt (K (ξ - latticeFreq b L k)) *
          ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖))
      refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (hK_nn _)]
      · congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hK_nn _)
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hK_nn _), mul_pow, rpow_half_sq (by positivity)]
    have hrow : ∑ k ∈ F, K (ξ - latticeFreq b L k) ≤ M_lat := by
      have hrew :
          ∑ k ∈ F, K (ξ - latticeFreq b L k) = ∑ k ∈ F, K (latticeFreq b L k - ξ) :=
        Finset.sum_congr rfl fun k _ ↦ by simp [K, norm_sub_rev]
      rw [hrew]
      exact ((hM ξ).1.sum_le_tsum F fun _ _ ↦ hK_nn _).trans (hM ξ).2
    have hsq_lhs : (1 + ‖ξ‖ ^ 2) ^ t *
          ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2 =
        ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖) ^ 2 := by
      rw [mul_pow, rpow_half_sq (by positivity)]
    rw [hsq_lhs]
    calc ((1 + ‖ξ‖ ^ 2) ^ (t / 2) *
          ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖) ^ 2
        ≤ (((2 : ℝ) ^ (|t| / 2) * C₁) *
            ∑ k ∈ F, K (ξ - latticeFreq b L k) *
              ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) htri 2
      _ = ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 *
            (∑ k ∈ F, K (ξ - latticeFreq b L k) *
              ((1 + ‖latticeFreq b L k‖ ^ 2) ^ (t / 2) * ‖c k‖)) ^ 2 := mul_pow _ _ 2
      _ ≤ ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 *
            ((∑ k ∈ F, K (ξ - latticeFreq b L k)) *
              (∑ k ∈ F, K (ξ - latticeFreq b L k) *
                ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2))) := by gcongr
      _ ≤ ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 *
            (M_lat * ∑ k ∈ F, K (ξ - latticeFreq b L k) *
              ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2)) := by gcongr
      _ = ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat *
            ∑ k ∈ F, K (ξ - latticeFreq b L k) *
              ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2) := by ring
  have hcont_F : Continuous (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ t * ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2) := by
    have hφ_int : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφs
    have hF_cont : Continuous (𝓕 φ) := hφ_int.continuous_fourier
    have hsum_cont : Continuous
        (fun ξ : E ↦ ∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)) := by
      clear hdom_int hpt
      induction F using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons k s hk ih =>
          simp_rw [Finset.sum_cons]
          exact (continuous_const.mul (hF_cont.comp (continuous_id.sub continuous_const))).add ih
    exact (continuous_jb_rpow t).mul (hsum_cont.norm.pow 2)
  have hint_lhs : Integrable (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ t *
        ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2) volume :=
    hdom_int.mono' hcont_F.aestronglyMeasurable (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ)
  refine ⟨hint_lhs, ?_⟩
  have hCsq : C ^ 2 = ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * (M_lat * (I_K + 1)) := by
    dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hint_sum_eq : (∫ ξ : E, ∑ k ∈ F,
      K (ξ - latticeFreq b L k) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2)) =
      ∑ k ∈ F, ∫ ξ : E,
        K (ξ - latticeFreq b L k) * ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2) :=
    integral_sum_finset F fun k _ ↦
      (hK_int.comp_sub_right (latticeFreq b L k)).mul_const _
  calc ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t *
        ‖∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k)‖ ^ 2
      ≤ ∫ ξ : E, ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat *
          ∑ k ∈ F, K (ξ - latticeFreq b L k) *
            ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2) :=
        integral_mono hint_lhs hdom_int hpt
    _ = ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat *
          ∑ k ∈ F, (∫ ξ : E, K (ξ - latticeFreq b L k)) *
            ((1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2) := by
        rw [integral_const_mul, hint_sum_eq]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
    _ = ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat * I_K *
          ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
        have htr (k : Fin d → ℤ) : ∫ ξ : E, K (ξ - latticeFreq b L k) = I_K :=
          integral_sub_right_eq_self K (latticeFreq b L k)
        simp_rw [htr, ← Finset.mul_sum]; ring
    _ ≤ C ^ 2 * ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
        rw [hCsq]
        have hsum_nn : 0 ≤ ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hcoeff : ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat * I_K ≤
            ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * (M_lat * (I_K + 1)) := by
          have : 0 ≤ ((2 : ℝ) ^ (|t| / 2) * C₁) ^ 2 * M_lat := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoeff hsum_nn

/-- Plancherel convolution formula for sampling the Fourier transform of `χ * f` at `ξ₀`:
`𝓕 (χ · f)(ξ₀) = ∫ η, 𝓕 χ (ξ₀ - η) * f.fourierLp η`. -/
private lemma fourier_mul_realFracSobolev_eq_integral {s : ℝ} {χ : E → ℂ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχs : HasCompactSupport χ)
    (f : RealFracSobolev E s) (ξ₀ : E) :
    𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξ₀ =
      ∫ η : E, 𝓕 χ (ξ₀ - η) * f.fourierLp η := by
  let ψ : E → ℂ :=
    fun x ↦ starRingEnd ℂ (χ x) * Complex.exp (2 * π * I * (⟪ξ₀, x⟫_ℝ : ℂ))
  have hψ_cont : Continuous ψ :=
    (Complex.continuous_conj.comp hχ.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  have hψ_supp : HasCompactSupport ψ :=
    (hχs.comp_left (map_zero (starRingEnd ℂ))).mul_right
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  have hψ_m2 : MemLp ψ 2 volume := hψ_cont.memLp_of_hasCompactSupport hψ_supp
  have hplan := (Lp.fourierTransformₗᵢ E ℂ).inner_map_map
    (hψ_m2.toLp ψ) (Complex.ofRealCLM.compLp f.toLp)
  have hlhs : ⟪hψ_m2.toLp ψ, Complex.ofRealCLM.compLp f.toLp⟫_ℂ =
      𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξ₀ := by
    rw [L2.inner_def, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hψ_m2.coeFn_toLp, Complex.ofRealCLM.coeFn_compLp f.toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply', Circle.smul_def, smul_eq_mul]
    simp only [ψ, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.ofRealCLM_apply]
    have hexp : starRingEnd ℂ (Complex.exp (2 * π * I * (⟪ξ₀, x⟫_ℝ : ℂ))) =
        Complex.exp (-2 * π * I * (⟪x, ξ₀⟫_ℝ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, real_inner_comm ξ₀ x]
      ring
    rw [hexp, Real.fourierChar_apply]
    push_cast
    rw [show -2 * (π : ℂ) * I * (⟪x, ξ₀⟫_ℝ : ℂ) =
      (2 * (π : ℂ) * -(⟪x, ξ₀⟫_ℝ : ℂ)) * I by ring]
    ring
  have hrhs : ⟪(Lp.fourierTransformₗᵢ E ℂ) (hψ_m2.toLp ψ),
        (Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp f.toLp)⟫_ℂ =
      ∫ η : E, 𝓕 χ (ξ₀ - η) * f.fourierLp η := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_int.coeFn_fourier_toLp hψ_m2] with η hη
    have hft_eq : (Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp f.toLp) =
        f.fourierLp :=
      f.fourierLp_def.symm
    rw [hft_eq, RCLike.inner_apply']
    change starRingEnd ℂ ((𝓕 (hψ_m2.toLp ψ) : Lp ℂ 2 (volume : Measure E)) η) *
      f.fourierLp η = _
    rw [hη]
    congr 1
    have hshift : 𝓕 ψ η = 𝓕 (fun x ↦ starRingEnd ℂ (χ x)) (η - ξ₀) :=
      fourier_mul_exp (fun x ↦ starRingEnd ℂ (χ x)) ξ₀ η
    rw [hshift, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp only [Circle.smul_def, smul_eq_mul, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_I, Complex.conj_ofReal, inner_sub_right]
    push_cast
    ring
  rw [← hlhs, ← hplan, hrhs]

/-- **Continuous-to-discrete Schur–Peetre sampling bridge**: for `s : ℝ` and smooth compactly
supported `χ : E → ℂ`, the sampled Fourier values `a_k = 𝓕 (χ · f)(ξ_k)` satisfy
`∑' k, (1 + ‖ξ_k‖²)^s ‖a_k‖² ≤ C² ‖f.toBessel‖²`. -/
theorem exists_tsum_jb_mul_fourier_sample_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    {χ : E → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : HasCompactSupport χ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : RealFracSobolev E s,
      Summable (fun k : Fin d → ℤ ↦
        (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
          ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2) ∧
      (∑' k : Fin d → ℤ,
        (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
          ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2) ≤
        C ^ 2 * ‖f.toBessel‖ ^ 2 := by
  have hd : Module.finrank ℝ E = d := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b.toBasis
  set α : ℝ := (d : ℝ) / 2 + 1
  let K : E → ℝ := fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (-α)
  have hK_nn (ζ : E) : 0 ≤ K ζ := Real.rpow_nonneg (by positivity) _
  have hK_cont : Continuous K := continuous_jb_rpow (-α)
  have hK_int : Integrable K volume := by
    simpa [K, α, hd] using integrable_jb_neg_half_add_one (E := E)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_fourier_jb_decay hχ hχs |s|
  obtain ⟨M_lat, hM_pos, hM⟩ := exists_tsum_one_add_norm_sub_rpow_le b L
  set I_K : ℝ := ∫ ζ : E, K ζ
  have hIK_nn : 0 ≤ I_K := integral_nonneg hK_nn
  set C : ℝ := (2 : ℝ) ^ (|s| / 2) * C₁ * Real.sqrt (M_lat * (I_K + 1))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have hbes_int : Integrable (fun η : E ↦ (1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)
      volume := by
    refine ((Lp.memLp (𝓕 f.toBessel.toLp)).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr ?_
    filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae f] with η hη
    rw [hη, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, rpow_half_sq (by positivity)]
  have hbes_eq : ‖f.toBessel‖ ^ 2 =
      ∫ η : E, (1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2 := by
    have hnorm_sq : ‖(𝓕 f.toBessel.toLp : Lp ℂ 2 (volume : Measure E))‖ ^ 2 =
        ∫ η : E, ‖(𝓕 f.toBessel.toLp : Lp ℂ 2 (volume : Measure E)) η‖ ^ 2 := by
      have hre := congrArg Complex.re
        (L2.inner_def (𝓕 f.toBessel.toLp) (𝓕 f.toBessel.toLp))
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
        RCLike.re_eq_complex_re] at hre
      rw [hre, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      simp [← Complex.ofReal_pow]
    rw [← BesselPotentialSpace.norm_fourier_toLp_eq, hnorm_sq]
    refine integral_congr_ae ?_
    filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae f] with η hη
    rw [hη, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, rpow_half_sq (by positivity)]
  have hK_le_one (ζ : E) : K ζ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ζ‖])
      (by dsimp [α]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hmode (k : Fin d → ℤ) :
      (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
        ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2 ≤
      ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K *
        ∫ η : E, K (latticeFreq b L k - η) *
          ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
    set ξk := latticeFreq b L k
    have hKsub_cont : Continuous fun η : E ↦ K (ξk - η) :=
      hK_cont.comp (continuous_const.sub continuous_id)
    have hKsub_int : Integrable (fun η : E ↦ K (ξk - η)) volume := hK_int.comp_sub_left ξk
    have hKh_int :
        Integrable
          (fun η : E ↦ K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2))
          volume := by
      refine hbes_int.mono' (hKsub_cont.aestronglyMeasurable.mul hbes_int.aestronglyMeasurable)
        (.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (hK_le_one _)
    have hgh_int : Integrable (fun η : E ↦
        K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) volume := by
      refine (hKsub_int.add hKh_int).mono' ?_ (.of_forall fun η ↦ ?_)
      · exact hKsub_cont.aestronglyMeasurable.mul
          ((continuous_jb_rpow (s / 2)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable f.fourierLp).norm)
      · rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (by positivity))]
        change K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) ≤
          K (ξk - η) + K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)
        have hsq : ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) ^ 2 =
            (1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2 := by
          rw [mul_pow, rpow_half_sq (by positivity)]
        nlinarith [hK_nn (ξk - η),
          sq_nonneg ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖ - 1)]
    have hnorm_le :
        (1 + ‖ξk‖ ^ 2) ^ (s / 2) * ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξk‖ ≤
        ((2 : ℝ) ^ (|s| / 2) * C₁) *
          ∫ η : E, K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) := by
      rw [fourier_mul_realFracSobolev_eq_integral hχ hχs f ξk, ← integral_const_mul]
      have h1 :
          (1 + ‖ξk‖ ^ 2) ^ (s / 2) * ‖∫ η : E, 𝓕 χ (ξk - η) * f.fourierLp η‖ ≤
          ∫ η : E, (1 + ‖ξk‖ ^ 2) ^ (s / 2) * ‖𝓕 χ (ξk - η) *
            f.fourierLp η‖ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      have hpt_η (η : E) :
          (1 + ‖ξk‖ ^ 2) ^ (s / 2) * ‖𝓕 χ (ξk - η) * f.fourierLp η‖ ≤
          ((2 : ℝ) ^ (|s| / 2) * C₁) *
            (K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) := by
        rw [norm_mul]
        have hP := TauCeti.one_add_norm_sq_rpow_le_mul_sub s ξk η
        have hD : (1 + ‖ξk - η‖ ^ 2) ^ (|s| / 2) * ‖𝓕 χ (ξk - η)‖ ≤
            C₁ * K (ξk - η) := by
          simpa [K, α, hd] using hC₁ (ξk - η)
        calc (1 + ‖ξk‖ ^ 2) ^ (s / 2) * (‖𝓕 χ (ξk - η)‖ * ‖f.fourierLp η‖)
            ≤ (2 ^ (|s| / 2) * (1 + ‖ξk - η‖ ^ 2) ^ (|s| / 2) *
                (1 + ‖η‖ ^ 2) ^ (s / 2)) *
                (‖𝓕 χ (ξk - η)‖ * ‖f.fourierLp η‖) := by gcongr
          _ = 2 ^ (|s| / 2) * ((1 + ‖ξk - η‖ ^ 2) ^ (|s| / 2) * ‖𝓕 χ (ξk - η)‖) *
                ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) := by ring
          _ ≤ 2 ^ (|s| / 2) * (C₁ * K (ξk - η)) *
                ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) := by gcongr
          _ = ((2 : ℝ) ^ (|s| / 2) * C₁) *
                (K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) := by ring
      refine h1.trans (integral_mono ?_ (hgh_int.const_mul _) hpt_η)
      refine (hgh_int.const_mul ((2 : ℝ) ^ (|s| / 2) * C₁)).mono' ?_ (.of_forall fun η ↦ ?_)
      · have hF_cont : Continuous (𝓕 χ) :=
          (hχ.continuous.integrable_of_hasCompactSupport hχs).continuous_fourier
        exact aestronglyMeasurable_const.mul
          (((hF_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable f.fourierLp)).norm)
      · rw [Real.norm_of_nonneg (by positivity)]; exact hpt_η η
    have hcs := sq_integral_mul_le
      (g := fun η : E ↦ Real.sqrt (K (ξk - η)))
      (h := fun η : E ↦
        Real.sqrt (K (ξk - η)) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖))
      (hKsub_int.congr (.of_forall fun η ↦ (Real.sq_sqrt (hK_nn _)).symm))
      (hKh_int.congr (.of_forall fun η ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hK_nn _), mul_pow, rpow_half_sq (by positivity)]))
      (hgh_int.congr (.of_forall fun η ↦ by
        dsimp only; rw [← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (hK_nn _)]))
    have hcs' :
        (∫ η : E, K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) ^ 2 ≤
        I_K * ∫ η : E, K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
      have hl : (fun η : E ↦ Real.sqrt (K (ξk - η)) *
          (Real.sqrt (K (ξk - η)) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖))) =
          fun η ↦ K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖) := by
        ext η; rw [← mul_assoc (Real.sqrt _), Real.mul_self_sqrt (hK_nn _)]
      have hr1 : ∫ η : E, Real.sqrt (K (ξk - η)) ^ 2 = I_K := by
        simp_rw [Real.sq_sqrt (hK_nn _)]
        exact integral_sub_left_eq_self K volume ξk
      have hr2 : (fun η : E ↦ (Real.sqrt (K (ξk - η)) *
            ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) ^ 2) =
          fun η ↦ K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
        ext η; rw [mul_pow, Real.sq_sqrt (hK_nn _), mul_pow, rpow_half_sq (by positivity)]
      rw [hl, hr1, hr2] at hcs; exact hcs
    have hsq_lhs :
        (1 + ‖ξk‖ ^ 2) ^ s * ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξk‖ ^ 2 =
        ((1 + ‖ξk‖ ^ 2) ^ (s / 2) *
          ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξk‖) ^ 2 := by
      rw [mul_pow, rpow_half_sq (by positivity)]
    rw [hsq_lhs]
    calc ((1 + ‖ξk‖ ^ 2) ^ (s / 2) *
          ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) ξk‖) ^ 2
        ≤ (((2 : ℝ) ^ (|s| / 2) * C₁) *
            ∫ η : E, K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm_le 2
      _ = ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 *
            (∫ η : E, K (ξk - η) *
              ((1 + ‖η‖ ^ 2) ^ (s / 2) * ‖f.fourierLp η‖)) ^ 2 :=
          mul_pow _ _ 2
      _ ≤ ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 *
            (I_K * ∫ η : E, K (ξk - η) *
              ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)) := by gcongr
      _ = ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K *
            ∫ η : E, K (ξk - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
          ring
  have hfin (F : Finset (Fin d → ℤ)) :
      ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
        ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2 ≤
      C ^ 2 * ‖f.toBessel‖ ^ 2 := by
    have hKh_int (k : Fin d → ℤ) : Integrable
        (fun η : E ↦
          K (latticeFreq b L k - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2))
        volume := by
      refine hbes_int.mono'
        ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hbes_int.aestronglyMeasurable)
        (.of_forall fun η ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_nn _) (by positivity))]
      exact mul_le_of_le_one_left (by positivity) (hK_le_one _)
    have hCsq : C ^ 2 = ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * (M_lat * (I_K + 1)) := by
      dsimp [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hint_sum : Integrable (fun η : E ↦
        (∑ k ∈ F, K (latticeFreq b L k - η)) *
          ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)) volume :=
      (integrable_sum_finset F fun k _ ↦ hKh_int k).congr
        (.of_forall fun η ↦ by dsimp only; rw [Finset.sum_mul])
    have hint_sum_eq : (∑ k ∈ F, ∫ η : E,
        K (latticeFreq b L k - η) * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)) =
        ∫ η : E, (∑ k ∈ F, K (latticeFreq b L k - η)) *
          ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
      rw [← integral_sum_finset F fun k _ ↦ hKh_int k]
      exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; rw [Finset.sum_mul])
    have hint_mono_le : (∫ η : E, (∑ k ∈ F, K (latticeFreq b L k - η)) *
          ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2)) ≤
        ∫ η : E, M_lat * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) :=
      integral_mono hint_sum (hbes_int.const_mul M_lat) fun η ↦
        mul_le_mul_of_nonneg_right
          (((hM η).1.sum_le_tsum F fun _ _ ↦ hK_nn _).trans (hM η).2) (by positivity)
    calc ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ s *
            ‖𝓕 (fun x : E ↦ χ x * (f.toLp x : ℂ)) (latticeFreq b L k)‖ ^ 2
        ≤ ∑ k ∈ F, ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K *
            ∫ η : E, K (latticeFreq b L k - η) *
              ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hmode k
      _ = ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K *
            ∫ η : E, (∑ k ∈ F, K (latticeFreq b L k - η)) *
              ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) := by
          rw [← Finset.mul_sum, hint_sum_eq]
      _ ≤ ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K *
            ∫ η : E, M_lat * ((1 + ‖η‖ ^ 2) ^ s * ‖f.fourierLp η‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hint_mono_le (by positivity)
      _ = ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K * M_lat * ‖f.toBessel‖ ^ 2 := by
          rw [integral_const_mul, hbes_eq]; ring
      _ ≤ C ^ 2 * ‖f.toBessel‖ ^ 2 := by
          rw [hCsq]
          have hcoeff : ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * I_K * M_lat ≤
              ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * (M_lat * (I_K + 1)) := by
            have h0 : 0 ≤ ((2 : ℝ) ^ (|s| / 2) * C₁) ^ 2 * M_lat := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hsum := summable_of_sum_le (fun _ ↦ by positivity) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end MeasureAndSchur

/-! ### 2. Smooth Box Cutoffs and Cutoff Trigonometric-Polynomial Estimates -/

section BoxCutoffBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Product-of-bumps smooth cutoff equal to `1` on the closed inner box `∏ [c j, d j]` and
supported inside the open outer box `∏ (a j, b j)` via coordinate equivalence `coordEquiv b`. -/
theorem exists_box_cutoff {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (a b' c d' : Fin d → ℝ) (hca : ∀ j, a j < c j) (hcd : ∀ j, c j ≤ d' j)
    (hdb : ∀ j, d' j < b' j) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, (∀ j, c j ≤ coordEquiv b x j ∧ coordEquiv b x j ≤ d' j) → χ x = 1) ∧
      (∀ x, χ x ≠ 0 → coordEquiv b x ∈ PeriodicBox.boxDomain a b') := by
  let mid : Fin d → ℝ := fun j ↦ (c j + d' j) / 2
  let rIn : Fin d → ℝ := fun j ↦ (d' j - c j) / 2 + min (c j - a j) (b' j - d' j) / 4
  let rOut : Fin d → ℝ := fun j ↦ (d' j - c j) / 2 + min (c j - a j) (b' j - d' j) / 2
  have hδ (j : Fin d) : 0 < min (c j - a j) (b' j - d' j) :=
    lt_min (sub_pos.mpr (hca j)) (sub_pos.mpr (hdb j))
  let bump (j : Fin d) : ContDiffBump (mid j) :=
    { rIn := rIn j
      rOut := rOut j
      rIn_pos := by dsimp [rIn]; linarith [hcd j, hδ j]
      rIn_lt_rOut := by dsimp [rIn, rOut]; linarith [hδ j] }
  let χ : E → ℝ := fun x ↦ ∏ j : Fin d, bump j (coordEquiv b x j)
  have hcoord_cd (j : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ coordEquiv b x j) := by
    have hlin : (fun x : E ↦ coordEquiv b x j) = innerSL ℝ (b j) := by
      ext x; simp [coordEquiv_apply]
    rw [hlin]; exact (innerSL ℝ (b j)).contDiff
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := by
    have hprod (S : Finset (Fin d)) :
        ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ ∏ j ∈ S, bump j (coordEquiv b x j)) := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using contDiff_const
      | insert j s hj ih =>
          have heq : (fun x : E ↦ ∏ i ∈ insert j s, bump i (coordEquiv b x i)) =
              fun x ↦ bump j (coordEquiv b x j) * ∏ i ∈ s, bump i (coordEquiv b x i) := by
            ext x; exact Finset.prod_insert hj
          rw [heq]
          exact ((bump j).contDiff.comp (hcoord_cd j)).mul ih
    exact hprod Finset.univ
  have hχ_supp (x : E) (hx : χ x ≠ 0) : coordEquiv b x ∈ PeriodicBox.boxDomain a b' := by
    rw [PeriodicBox.mem_boxDomain]
    intro j
    have hbj : bump j (coordEquiv b x j) ≠ 0 := by
      intro h0; exact hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hmem : coordEquiv b x j ∈ Metric.ball (mid j) (rOut j) := by
      rw [← (bump j).support_eq]; exact hbj
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    have hm1 : min (c j - a j) (b' j - d' j) ≤ c j - a j := min_le_left _ _
    have hm2 : min (c j - a j) (b' j - d' j) ≤ b' j - d' j := min_le_right _ _
    dsimp [mid, rOut] at hmem
    constructor <;> linarith [hca j, hdb j, hm1, hm2, hδ j]
  have hχ_cs : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := (coordEquiv b).symm ''
      (Set.univ.pi fun j ↦ Set.Icc (a j) (b' j))) ?_ ?_
    · exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_coordEquiv_symm b)
    · intro x hx
      have hdom := hχ_supp x hx
      rw [PeriodicBox.mem_boxDomain] at hdom
      exact ⟨coordEquiv b x, fun j _ ↦ ⟨(hdom j).1.le, (hdom j).2.le⟩,
        (coordEquiv b).symm_apply_apply x⟩
  refine ⟨χ, hχ_cd, hχ_cs, fun x ↦ ?_, fun x hx ↦ ?_, hχ_supp⟩
  · refine ⟨Finset.prod_nonneg fun j _ ↦ (bump j).nonneg, ?_⟩
    have hprod_le (S : Finset (Fin d)) : ∏ j ∈ S, bump j (coordEquiv b x j) ≤ 1 := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
          rw [Finset.prod_insert hj]
          have hj_nn : 0 ≤ bump j (coordEquiv b x j) := (bump j).nonneg
          exact (mul_le_mul_of_nonneg_left ih hj_nn).trans
            ((mul_one _).trans_le (bump j).le_one)
    exact hprod_le Finset.univ
  · refine Finset.prod_eq_one fun j _ ↦ (bump j).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp [bump, mid, rIn]
    constructor <;> linarith [(hx j).1, (hx j).2, hδ j]

/-- Relation between `PeriodicBox.boxChar` pulled back by `coordEquiv b` and the Euclidean
character `exp(2 π i ⟪ξ_k, x⟫)`. -/
theorem boxChar_coordEquiv_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j) (k : Fin d → ℤ) (x : E) :
    PeriodicBox.boxChar a b' k (coordEquiv b x) =
      Complex.exp (-(2 * π * I * ((∑ j, (k j : ℝ) / (b' j - a j) * a j : ℝ) : ℂ))) *
        Complex.exp (2 * π * I * (⟪latticeFreq b (fun j ↦ b' j - a j) k, x⟫_ℝ : ℂ)) := by
  rw [PeriodicBox.boxChar_def, ← Complex.exp_add]
  congr 1
  rw [inner_latticeFreq]
  have hsum : (∑ j : Fin d, PeriodicBox.freq (fun i ↦ b' i - a i) k j *
        (coordEquiv b x j - a j)) =
      2 * π * (∑ j : Fin d, (k j : ℝ) / PeriodicBox.safeLen (b' j - a j) * coordEquiv b x j) -
      2 * π * (∑ j : Fin d, (k j : ℝ) / (b' j - a j) * a j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hLj : 0 < b' j - a j := sub_pos.mpr (hab j)
    rw [PeriodicBox.freq_of_pos hLj, PeriodicBox.safeLen_of_pos hLj]
    ring
  rw [hsum]
  push_cast
  ring

/-- Unit-modulus phase factor linking `boxChar a b' k (coordEquiv b x)` and
`exp(2 π i ⟪ξ_k, x⟫)`. -/
def boxPhase {d : ℕ} (a b' : Fin d → ℝ) (k : Fin d → ℤ) : ℂ :=
  Complex.exp (-(2 * π * I * ((∑ j, (k j : ℝ) / (b' j - a j) * a j : ℝ) : ℂ)))

theorem boxPhase_def {d : ℕ} (a b' : Fin d → ℝ) (k : Fin d → ℤ) :
    boxPhase a b' k =
      Complex.exp
        (-(2 * π * I * ((∑ j, (k j : ℝ) / (b' j - a j) * a j : ℝ) : ℂ))) := by rfl

@[simp]
theorem boxPhase_zero {d : ℕ} (a b' : Fin d → ℝ) : boxPhase a b' 0 = 1 := by
  simp [boxPhase_def]

@[simp]
theorem norm_boxPhase {d : ℕ} (a b' : Fin d → ℝ) (k : Fin d → ℤ) :
    ‖boxPhase a b' k‖ = 1 := by
  dsimp [boxPhase]
  rw [show -(2 * (π : ℂ) * I * ((∑ j, (k j : ℝ) / (b' j - a j) * a j : ℝ) : ℂ)) =
      ((-(2 * π * ∑ j, (k j : ℝ) / (b' j - a j) * a j) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Relating `boxFourierCoeff` of `(χ · f) ∘ (coordEquiv b).symm` to the global Fourier
transform `𝓕 (χ · f)(ξ_k)` when `χ` is supported in
`coordEquiv b ⁻¹' (boxDomain a b')`. -/
theorem boxFourierCoeff_cutoff_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j) {χ : E → ℝ}
    (hχ_supp : ∀ x, χ x ≠ 0 → coordEquiv b x ∈ PeriodicBox.boxDomain a b')
    (g : E → ℝ) (k : Fin d → ℤ) :
    PeriodicBox.boxFourierCoeff a b'
        (fun y ↦ ((χ ((coordEquiv b).symm y) * g ((coordEquiv b).symm y) : ℝ) : ℂ)) k =
      ((PeriodicBox.boxVol (fun j ↦ b' j - a j) : ℝ) : ℂ)⁻¹ *
        starRingEnd ℂ (boxPhase a b' k) *
          𝓕 (fun x : E ↦ (χ x : ℂ) * (g x : ℂ))
            (latticeFreq b (fun j ↦ b' j - a j) k) := by
  rw [PeriodicBox.boxFourierCoeff_def, mul_assoc]
  congr 1
  let F : E → ℂ := fun x ↦
    (χ x : ℂ) * (g x : ℂ) * starRingEnd ℂ (PeriodicBox.boxChar a b' k (coordEquiv b x))
  have hmp := measurePreserving_coordEquiv_symm b
  have hbox_eq : ∫ y in PeriodicBox.boxDomain a b',
      ((χ ((coordEquiv b).symm y) * g ((coordEquiv b).symm y) : ℝ) : ℂ) *
        starRingEnd ℂ (PeriodicBox.boxChar a b' k y) =
      ∫ y : Fin d → ℝ,
        ((χ ((coordEquiv b).symm y) * g ((coordEquiv b).symm y) : ℝ) : ℂ) *
          starRingEnd ℂ (PeriodicBox.boxChar a b' k y) := by
    rw [← integral_indicator (PeriodicBox.measurableSet_boxDomain a b')]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ PeriodicBox.boxDomain a b'
    · simp [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hχ0 : χ ((coordEquiv b).symm y) = 0 := by
        by_contra hne
        have := hχ_supp ((coordEquiv b).symm y) hne
        rw [(coordEquiv b).apply_symm_apply] at this
        exact hy this
      simp [hχ0]
  rw [hbox_eq]
  have hchg : (∫ y : Fin d → ℝ,
      ((χ ((coordEquiv b).symm y) * g ((coordEquiv b).symm y) : ℝ) : ℂ) *
        starRingEnd ℂ (PeriodicBox.boxChar a b' k y)) =
      ∫ x : E, F x := by
    have hF_comp : (fun y ↦ F ((coordEquiv b).symm y)) = fun y ↦
        ((χ ((coordEquiv b).symm y) * g ((coordEquiv b).symm y) : ℝ) : ℂ) *
          starRingEnd ℂ (PeriodicBox.boxChar a b' k y) := by
      ext y; simp [F, (coordEquiv b).apply_symm_apply]
    rw [← hF_comp]
    let e : (Fin d → ℝ) ≃ₜ E :=
      { toEquiv := (coordEquiv b).symm.toEquiv
        continuous_toFun := continuous_coordEquiv_symm b
        continuous_invFun := continuous_coordEquiv b }
    exact hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding F
  rw [hchg, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [F]
  rw [boxChar_coordEquiv_eq b hab k x, map_mul]
  simp only [boxPhase, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  have hexp : starRingEnd ℂ
        (Complex.exp (2 * π * I * (⟪latticeFreq b (fun j ↦ b' j - a j) k, x⟫_ℝ : ℂ))) =
      Complex.exp ((2 * π * -⟪x, latticeFreq b (fun j ↦ b' j - a j) k⟫_ℝ : ℝ) * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, real_inner_comm]
    push_cast; ring
  rw [hexp]
  ring

/-- Linearity of `𝓕` on finite sums of modulated compactly supported smooth functions. -/
theorem fourier_sum_modulated {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E) (L : Fin d → ℝ)
    {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφs : HasCompactSupport φ)
    (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (ξ : E) :
    𝓕 (fun x : E ↦ ∑ k ∈ F, c k * (φ x *
        Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))) ξ =
      ∑ k ∈ F, c k * 𝓕 φ (ξ - latticeFreq b L k) := by
  classical
  have hterm_int (k : Fin d → ℤ) : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) •
      (c k * (φ x * Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))))
      volume := by
    have hcont : Continuous fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) •
        (c k * (φ x * Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))) := by
      have hch : Continuous fun x : E ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : Circle) :=
        Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg
      exact hch.smul (continuous_const.mul (hφ.continuous.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))))
    have hcs : HasCompactSupport fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) •
        (c k * (φ x * Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))) := by
      refine hφs.mono fun x hx ↦ ?_
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h0; exact hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsum_int : ∀ S : Finset (Fin d → ℤ), Integrable (fun x : E ↦
      𝐞 (-⟪x, ξ⟫_ℝ) •
      ∑ k ∈ S, c k * (φ x * Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ))))
      volume := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
        refine ((hterm_int k).add ih).congr (.of_forall fun x ↦ ?_)
        simp [Finset.sum_insert hk, smul_add]
  induction F using Finset.induction_on with
  | empty => simp [Real.fourier_eq]
  | insert k s hk ih =>
      simp only [Real.fourier_eq] at ih ⊢
      have hrew : (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ∑ i ∈ insert k s, c i *
            (φ x * Complex.exp (2 * π * I * (⟪latticeFreq b L i, x⟫_ℝ : ℂ)))) =
          (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c k * (φ x *
              Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))) +
            𝐞 (-⟪x, ξ⟫_ℝ) • ∑ i ∈ s, c i * (φ x *
              Complex.exp (2 * π * I * (⟪latticeFreq b L i, x⟫_ℝ : ℂ)))) := by
        ext x; simp [Finset.sum_insert hk, smul_add]
      rw [hrew, integral_add (hterm_int k) (hsum_int s), ih, Finset.sum_insert hk]
      congr 1
      rw [show (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (c k * (φ x *
            Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ))))) =
          fun x : E ↦ c k * (𝐞 (-⟪x, ξ⟫_ℝ) • (φ x *
            Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)))) by
        ext x; simp [Circle.smul_def, smul_eq_mul]; ring]
      rw [integral_const_mul, ← Real.fourier_eq, fourier_mul_exp, Real.fourier_eq]

/-- Weighted `H^t(E)` Fourier estimate (for any real order `t : ℝ`, positive or negative) on a
smoothly cut-off real trigonometric polynomial
`g(x) = φ(x) * Re(∑_{k ∈ F} c_k * boxChar a b' k (coordEquiv b x))`. -/
theorem exists_integral_jb_mul_fourier_cutoff_trig_poly_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : HasCompactSupport φ) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      let g : E → ℝ := fun x ↦
        φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
      ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
        Integrable (fun ξ : E ↦
          (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2) volume ∧
        (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2) ≤
          C ^ 2 * ∑ k ∈ F,
            (1 + ‖latticeFreq b (fun j ↦ b' j - a j) k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
  set L : Fin d → ℝ := fun j ↦ b' j - a j
  have hφC_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (φ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφ
  have hφC_cs : HasCompactSupport (fun x : E ↦ (φ x : ℂ)) :=
    hφs.comp_left Complex.ofReal_zero
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_jb_mul_sum_fourier_le b L hφC_cd hφC_cs t
  refine ⟨C, hC_pos, fun F c ↦ ?_⟩
  dsimp only
  have hchar_cd (k : Fin d → ℤ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ PeriodicBox.boxChar a b' k (coordEquiv b x)) := by
    have heq : (fun x : E ↦ PeriodicBox.boxChar a b' k (coordEquiv b x)) =
        fun x ↦ boxPhase a b' k *
          Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ)) := by
      ext x; exact boxChar_coordEquiv_eq b hab k x
    rw [heq]
    refine contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul ?_))
    exact Complex.ofRealCLM.contDiff.comp (innerSL ℝ (latticeFreq b L k)).contDiff
  have hsum_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E ↦ ∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (hchar_cd k)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E ↦ φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re) :=
    hφ.mul (Complex.reCLM.contDiff.comp hsum_cd)
  have hg_cs : HasCompactSupport
      (fun x : E ↦ φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re) :=
    hφs.mul_right
  refine ⟨hg_cd, hg_cs, ?_⟩
  let g : E → ℝ := fun x ↦
    φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
  let g₁ : E → ℂ := fun x ↦
    (φ x : ℂ) * ∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)
  let g₂ : E → ℂ := fun x ↦
    (φ x : ℂ) * ∑ k ∈ F,
      starRingEnd ℂ (c k) * PeriodicBox.boxChar a b' (-k) (coordEquiv b x)
  let d₁ : (Fin d → ℤ) → ℂ := fun k ↦ c k * boxPhase a b' k
  have hg₁_eq : g₁ = fun x : E ↦ ∑ k ∈ F,
      d₁ k * ((φ x : ℂ) *
        Complex.exp (2 * π * I * (⟪latticeFreq b L k, x⟫_ℝ : ℂ))) := by
    ext x; dsimp only [g₁, d₁]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [boxChar_coordEquiv_eq b hab k x]; dsimp only [boxPhase]; ring
  have hg₂_eq : g₂ = fun x : E ↦ starRingEnd ℂ (g₁ x) := by
    ext x; dsimp only [g₁, g₂]
    simp [map_mul, map_sum, PeriodicBox.starRingEnd_boxChar]
  have hFg₁ (ξ : E) :
      𝓕 g₁ ξ = ∑ k ∈ F,
        d₁ k * 𝓕 (fun x : E ↦ (φ x : ℂ)) (ξ - latticeFreq b L k) :=
    hg₁_eq ▸ fourier_sum_modulated b L hφC_cd hφC_cs F d₁ ξ
  have hFg₂ (ξ : E) : 𝓕 g₂ ξ = starRingEnd ℂ (𝓕 g₁ (-ξ)) := by
    rw [hg₂_eq, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 2
    simp only [Complex.conj_I, Complex.conj_ofReal, inner_neg_right, neg_neg]
    push_cast; ring
  have hg_int : Integrable (fun x : E ↦ (g x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp hg_cd.continuous).integrable_of_hasCompactSupport
      (hg_cs.comp_left Complex.ofReal_zero)
  have hFg_eq (ξ : E) :
      𝓕 (fun x : E ↦ (g x : ℂ)) ξ = (1 / 2 : ℂ) * (𝓕 g₁ ξ + 𝓕 g₂ ξ) := by
    have hpt (x : E) : (g x : ℂ) = (1 / 2 : ℂ) * (g₁ x + g₂ x) := by
      rw [hg₂_eq]; dsimp only [g, g₁]
      have hre : ((∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re : ℂ) =
          (1 / 2 : ℂ) * ((∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)) +
            starRingEnd ℂ (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x))) := by
        rw [Complex.add_conj]; push_cast; ring
      rw [Complex.ofReal_mul, hre, map_mul, Complex.conj_ofReal]; ring
    simp only [Real.fourier_eq]
    have h1 : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • g₁ x) volume :=
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        (hφC_cd.continuous.mul hsum_cd.continuous)).integrable_of_hasCompactSupport
        (hφC_cs.mono fun x hx ↦ by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; exact hx (by simp [h0]))
    have h2 : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • g₂ x) volume :=
      ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        (hg₂_eq ▸ Complex.continuous_conj.comp
          (hφC_cd.continuous.mul hsum_cd.continuous))).integrable_of_hasCompactSupport
        (hφC_cs.mono fun x hx ↦ by
          simp only [Function.mem_support, ne_eq] at hx ⊢
          intro h0; exact hx (by dsimp only [g₂]; simp [h0]))
    have hrew : (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (g x : ℂ)) =
        fun x : E ↦
          (1 / 2 : ℂ) *
            (𝐞 (-⟪x, ξ⟫_ℝ) • g₁ x + 𝐞 (-⟪x, ξ⟫_ℝ) • g₂ x) := by
      ext x; rw [hpt x]; simp [Circle.smul_def, smul_eq_mul]; ring
    rw [hrew, integral_const_mul, integral_add h1 h2]
  have hI₁ := hC F d₁
  have hI₁_int : Integrable (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2) volume := by
    simpa only [← hFg₁] using hI₁.1
  have hI₂_int : Integrable (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₂ ξ‖ ^ 2) volume := by
    have hcomp := hI₁_int.comp_neg
    refine hcomp.congr (.of_forall fun ξ ↦ ?_)
    simp [hFg₂]
  have hI₂_eq : (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₂ ξ‖ ^ 2) =
      ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2 := by
    rw [← integral_neg_eq_self (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp [hFg₂]
  have hpt (ξ : E) : (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2 +
        (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₂ ξ‖ ^ 2) := by
    rw [hFg_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have htri : ‖𝓕 g₁ ξ + 𝓕 g₂ ξ‖ ^ 2 ≤
        2 * ‖𝓕 g₁ ξ‖ ^ 2 + 2 * ‖𝓕 g₂ ξ‖ ^ 2 := by
      nlinarith [norm_add_le (𝓕 g₁ ξ) (𝓕 g₂ ξ),
        sq_nonneg (‖𝓕 g₁ ξ‖ - ‖𝓕 g₂ ξ‖),
        norm_nonneg (𝓕 g₁ ξ + 𝓕 g₂ ξ)]
    have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ t := Real.rpow_nonneg (by positivity) _
    nlinarith
  have hint_g : Integrable (fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2)
      volume := by
    refine ((hI₁_int.add hI₂_int).const_mul (1 / 2 : ℝ)).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (continuous_jb_rpow t).aestronglyMeasurable.mul
        (hg_int.continuous_fourier.norm.pow 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ
  refine ⟨hint_g, ?_⟩
  have hsum_eq : ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖d₁ k‖ ^ 2 =
      ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd1 : ‖d₁ k‖ = ‖c k‖ := by simp [d₁, norm_boxPhase]
    rw [hd1]
  calc ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2
      ≤ ∫ ξ : E, (1 / 2 : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2 +
          (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₂ ξ‖ ^ 2) :=
        integral_mono hint_g ((hI₁_int.add hI₂_int).const_mul _) hpt
    _ = (1 / 2 : ℝ) * ((∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2) +
          (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₂ ξ‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hI₁_int hI₂_int]
    _ = ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t * ‖𝓕 g₁ ξ‖ ^ 2 := by rw [hI₂_eq]; ring
    _ ≤ C ^ 2 * ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖d₁ k‖ ^ 2 := by
        simpa only [← hFg₁] using hI₁.2
    _ = C ^ 2 * ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ t * ‖c k‖ ^ 2 := by
        rw [hsum_eq]

/-- Upper `RealFracSobolev E r` norm bound (`0 ≤ r`) for a finite real trigonometric polynomial
multiplied by a smooth real cutoff `φ`:
`g(x) = φ(x) * Re(∑_{k ∈ F} c_k * boxChar a b' k (coordEquiv b x))`. -/
theorem exists_norm_cutoff_trig_poly_le {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ E) {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφs : HasCompactSupport φ)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      let L : Fin d → ℝ := fun j ↦ b' j - a j
      let g : E → ℝ := fun x ↦
        φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
      ∃ hg_cd : ContDiff ℝ (⊤ : ℕ∞) g, ∃ hg_cs : HasCompactSupport g,
        ‖RealFracSobolev.ofCompactSupport (s := r) hg_cd hg_cs‖ ^ 2 ≤
          C ^ 2 * ∑ k ∈ F, (1 + PeriodicBox.freqSq L k) ^ r * ‖c k‖ ^ 2 := by
  set L : Fin d → ℝ := fun j ↦ b' j - a j
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_integral_jb_mul_fourier_cutoff_trig_poly_le b hab hφ hφs r
  set C_bes : ℝ := Real.sqrt (1 + (2 * π) ^ (2 * r))
  set C : ℝ := C_bes * C₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun F c ↦ ?_⟩
  dsimp only
  obtain ⟨hg_cd, hg_cs, -, hint_le⟩ := hC₀ F c
  refine ⟨hg_cd, hg_cs, ?_⟩
  let g : E → ℝ := fun x ↦
    φ x * (∑ k ∈ F, c k * PeriodicBox.boxChar a b' k (coordEquiv b x)).re
  let u : RealFracSobolev E r := RealFracSobolev.ofCompactSupport (s := r) hg_cd hg_cs
  have hg_int : Integrable (fun x : E ↦ (g x : ℂ)) volume :=
    (Complex.ofRealCLM.continuous.comp hg_cd.continuous).integrable_of_hasCompactSupport
      (hg_cs.comp_left Complex.ofReal_zero)
  have hg_m2 : MemLp (fun x : E ↦ (g x : ℂ)) 2 volume :=
    (Complex.ofRealCLM.continuous.comp hg_cd.continuous).memLp_of_hasCompactSupport
      (hg_cs.comp_left Complex.ofReal_zero)
  have hu_ae : (u.fourierLp : E → ℂ) =ᵐ[volume] 𝓕 (fun x : E ↦ (g x : ℂ)) := by
    have hcomp : Complex.ofRealCLM.compLp u.toLp = hg_m2.toLp _ := Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u.toLp,
        RealFracSobolev.ofCompactSupport_toLp_ae (s := r) hg_cd hg_cs,
        hg_m2.coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3]; rfl
    rw [RealFracSobolev.fourierLp_def, hcomp]
    exact hg_int.coeFn_fourier_toLp hg_m2
  have hbes_sq :
      ‖u.toBessel‖ ^ 2 =
        ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2 := by
    have hnorm_sq : ‖(𝓕 u.toBessel.toLp : Lp ℂ 2 (volume : Measure E))‖ ^ 2 =
        ∫ ξ : E, ‖(𝓕 u.toBessel.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
      have hre := congrArg Complex.re
        (L2.inner_def (𝓕 u.toBessel.toLp) (𝓕 u.toBessel.toLp))
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re] at hre
      rw [hre, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [← Complex.ofReal_pow]
    rw [← BesselPotentialSpace.norm_fourier_toLp_eq, hnorm_sq]
    refine integral_congr_ae ?_
    filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae u, hu_ae] with ξ h1 h2
    rw [h1, h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, rpow_half_sq (by positivity)]
  have hsum_le : ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ r * ‖c k‖ ^ 2 ≤
      ∑ k ∈ F, (1 + PeriodicBox.freqSq L k) ^ r * ‖c k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (one_add_norm_sq_latticeFreq_le b L k) hr) (sq_nonneg _)
  have hnorm_u : ‖u‖ ≤ C_bes * ‖u.toBessel‖ := RealFracSobolev.norm_le_norm_toBessel hr u
  calc ‖u‖ ^ 2 ≤ (C_bes * ‖u.toBessel‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
    _ = C_bes ^ 2 * ‖u.toBessel‖ ^ 2 := mul_pow _ _ 2
    _ = C_bes ^ 2 *
          ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ r * ‖𝓕 (fun x : E ↦ (g x : ℂ)) ξ‖ ^ 2 := by
        rw [hbes_sq]
    _ ≤ C_bes ^ 2 *
          (C₀ ^ 2 * ∑ k ∈ F, (1 + ‖latticeFreq b L k‖ ^ 2) ^ r * ‖c k‖ ^ 2) := by
        gcongr
    _ ≤ C_bes ^ 2 *
          (C₀ ^ 2 * ∑ k ∈ F, (1 + PeriodicBox.freqSq L k) ^ r * ‖c k‖ ^ 2) := by
        gcongr
    _ = C ^ 2 * ∑ k ∈ F, (1 + PeriodicBox.freqSq L k) ^ r * ‖c k‖ ^ 2 := by dsimp [C]; ring

end BoxCutoffBridge

end BridgeHelpers

end RealFracSobolevOn

end TauCeti
