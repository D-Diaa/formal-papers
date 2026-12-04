module

public import PaperLib.Analysis.FunctionalSpaces.BeppoLevi
public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Geometry.Riemannian.NashSobolevPde

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier

/-!
# Planar Beppo–Levi Continuous Representatives

Continuous representatives of 2D Beppo–Levi distributions `u ∈ BL_2(E, ℂ)` (`finrank ℝ E = 2`)
via Fourier low/high frequency decomposition and their real-valued refinement:

* `MeasureTheory.memLp_two_and_integral_sq_le_of_dyadic_bound`: dyadic 2D `L²` annulus criterion.
* `MeasureTheory.beppoLeviLowMultiplier`, `MeasureTheory.beppoLeviHighMultiplier`: smooth
  low-frequency cutoff and bounded `L²` high-frequency inverse-Laplacian multiplier.
* `MeasureTheory.beppoLeviLowFreq`, `MeasureTheory.beppoLeviHighFreq`,
  `MeasureTheory.beppoLeviRep`: smooth mollification, `L¹`-Fourier-inverse high-frequency part,
  and continuous representative uniquely determined pointwise for continuous distributions.
* `MeasureTheory.beppoLeviRealRep`: real-valued continuous representative for real tempered
  distributions `u` satisfying `TauCeti.IsRealDistr u`.
-/

public section
noncomputable section

namespace MeasureTheory

open FourierTransform Metric Set TemperedDistribution TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal
  Real SchwartzMap Topology

/-! ### 1. Dyadic 2D `L²` Annulus Estimate -/

section Dyadic2D

private lemma exists_nat_pow_lt_le_of_gt {R x : ℝ} (hR : 0 < R) (hx : R < x) :
    ∃ k : ℕ, (2 : ℝ) ^ k * R < x ∧ x ≤ (2 : ℝ) ^ (k + 1) * R := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / R) (by norm_num : (1 : ℝ) < 2)
  have hle : x ≤ (2 : ℝ) ^ n * R := ((div_lt_iff₀ hR).1 hn).le
  clear hn
  induction n with
  | zero => linarith [show (2 : ℝ) ^ 0 * R = R by norm_num]
  | succ m ih =>
    by_cases hm : x ≤ (2 : ℝ) ^ m * R
    · exact ih hm
    · exact ⟨m, lt_of_not_ge hm, hle⟩

private def dyadicShell {E : Type*} [NormedAddCommGroup E] (R : ℝ) : ℕ → Set E
  | 0 => closedBall (0 : E) R
  | k + 1 => closedBall (0 : E) ((2 : ℝ) ^ (k + 1) * R) \ closedBall (0 : E) ((2 : ℝ) ^ k * R)

private lemma measurableSet_dyadicShell {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (R : ℝ) : ∀ n : ℕ, MeasurableSet (dyadicShell (E := E) R n)
  | 0 => measurableSet_closedBall
  | _ + 1 => measurableSet_closedBall.diff measurableSet_closedBall

private lemma pairwise_disjoint_dyadicShell {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    (hR : 0 < R) : Pairwise (Function.onFun Disjoint (dyadicShell (E := E) R)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_left]; intro ξ hξi hξj
  cases j with
  | zero => exact absurd hlt (Nat.not_lt_zero i)
  | succ k =>
    have hle : (2 : ℝ) ^ i * R ≤ (2 : ℝ) ^ k * R :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hR.le
    have hξi_le : ‖ξ‖ ≤ (2 : ℝ) ^ i * R := by
      cases i with
      | zero => simpa [dyadicShell] using mem_closedBall_zero_iff.1 hξi
      | succ m => simpa [dyadicShell] using mem_closedBall_zero_iff.1 hξi.1
    linarith [not_le.1 (mt mem_closedBall_zero_iff.2 hξj.2)]

private lemma iUnion_dyadicShell {E : Type*} [NormedAddCommGroup E] {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, dyadicShell (E := E) R n) = Set.univ := by
  refine Set.eq_univ_of_forall fun ξ ↦ ?_
  by_cases hle : ‖ξ‖ ≤ R
  · exact Set.mem_iUnion.2 ⟨0, mem_closedBall_zero_iff.2 hle⟩
  · obtain ⟨k, hlt, hle'⟩ := exists_nat_pow_lt_le_of_gt hR (lt_of_not_ge hle)
    exact Set.mem_iUnion.2 ⟨k + 1, mem_closedBall_zero_iff.2 hle', mt mem_closedBall_zero_iff.1
      (not_le.2 hlt)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_closedBall_finrank_two (hdim : Module.finrank ℝ E = 2) {r : ℝ}
    (hr : 0 ≤ r) :
    (volume : Measure E) (closedBall (0 : E) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hdim2 : Module.finrank ℝ E = 2 * 1 := by omega
  rw [InnerProductSpace.volume_closedBall_of_dim_even hdim2, hdim2]
  simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr]

private lemma volume_dyadicShell_succ (hdim : Module.finrank ℝ E = 2) {R : ℝ} (hR : 0 < R)
    (k : ℕ) :
    (volume : Measure E) (dyadicShell (E := E) R (k + 1)) =
      ENNReal.ofReal (3 * Real.pi * R ^ 2 * (4 : ℝ) ^ k) := by
  have hsub : closedBall (0 : E) ((2 : ℝ) ^ k * R) ⊆ closedBall (0 : E) ((2 : ℝ) ^ (k + 1) * R) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) hR.le)
  have hfin : (volume : Measure E) (closedBall (0 : E) ((2 : ℝ) ^ k * R)) ≠ ⊤ := by
    rw [volume_closedBall_finrank_two hdim (by positivity)]; exact ENNReal.ofReal_ne_top
  rw [dyadicShell, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet hfin,
    volume_closedBall_finrank_two hdim (by positivity),
    volume_closedBall_finrank_two hdim (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k from pow_succ' 2 k, mul_assoc, mul_pow, mul_pow,
    h4]
  ring

/-- **Dyadic two-dimensional `L²` annulus criterion**: on a 2D real inner product space `E`, if a
measurable function `f : E → ℂ` satisfies `‖f ξ‖ ≤ A` on `closedBall 0 R` and
`‖f ξ‖ ≤ B * (‖ξ‖ ^ 2)⁻¹` outside `closedBall 0 R` (`R > 0`, `B ≥ 0`), then `f ∈ L²(E; ℂ)` and
`∫ ξ, ‖f ξ‖ ^ 2 ≤ π * R ^ 2 * A ^ 2 + 4 * π * (R ^ 2)⁻¹ * B ^ 2`. -/
theorem memLp_two_and_integral_sq_le_of_dyadic_bound
    (hdim : Module.finrank ℝ E = 2) {f : E → ℂ} (hf : AEStronglyMeasurable f (volume : Measure E))
    {R A B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hin : ∀ ξ ∈ closedBall (0 : E) R, ‖f ξ‖ ≤ A)
    (hout : ∀ ξ ∉ closedBall (0 : E) R, ‖f ξ‖ ≤ B * (‖ξ‖ ^ 2)⁻¹) :
    MemLp f 2 (volume : Measure E) ∧
      ∫ ξ : E, ‖f ξ‖ ^ 2 ≤ Real.pi * R ^ 2 * A ^ 2 + 4 * Real.pi * (R ^ 2)⁻¹ * B ^ 2 := by
  have hS0 : ∫⁻ ξ in dyadicShell R 0, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * A ^ 2) := by
    refine (setLIntegral_mono' (measurableSet_dyadicShell R 0)
      (g := fun _ ↦ ENNReal.ofReal (A ^ 2)) fun ξ hξ ↦ ?_).trans_eq ?_
    · rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hin ξ hξ) 2)
    · rw [setLIntegral_const, dyadicShell, volume_closedBall_finrank_two hdim hR.le,
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hSk (k : ℕ) : ∫⁻ ξ in dyadicShell R (k + 1), ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (3 * Real.pi * (R ^ 2)⁻¹ * B ^ 2 * (4 : ℝ)⁻¹ ^ k) := by
    let bnd : ℝ := B ^ 2 * (R ^ 4)⁻¹ * ((16 : ℝ)⁻¹) ^ k
    refine (setLIntegral_mono' (measurableSet_dyadicShell R (k + 1))
      (g := fun _ ↦ ENNReal.ofReal bnd) fun ξ hξ ↦ ?_).trans_eq ?_
    · have hgt : (2 : ℝ) ^ k * R < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hξ.2)
      have hnout : ξ ∉ closedBall (0 : E) R := fun hm ↦ by
        have h1 : R ≤ (2 : ℝ) ^ k * R := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
        linarith [mem_closedBall_zero_iff.1 hm]
      have hpow2 : (2 : ℝ) ^ (2 * k) * R ^ 2 < ‖ξ‖ ^ 2 := by
        have hsq := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
        rwa [mul_pow, ← pow_mul, mul_comm k 2] at hsq
      have hle : ‖f ξ‖ ≤ B * ((2 : ℝ) ^ (2 * k) * R ^ 2)⁻¹ :=
        (hout ξ hnout).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow2.le) hB)
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_)
      rw [mul_pow, inv_pow, mul_pow, ← pow_mul, ← pow_mul, mul_inv,
        show 2 * k * 2 = 4 * k by ring, pow_mul, show (2 : ℝ) ^ 4 = 16 by norm_num, ← inv_pow]
      dsimp [bnd]; ring
    · rw [setLIntegral_const, volume_dyadicShell_succ hdim hR k, mul_comm,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp [bnd]; have hRne : R ≠ 0 := hR.ne'
      rw [show (16 : ℝ)⁻¹ ^ k = ((4 : ℝ)⁻¹ ^ k) * ((4 : ℝ)⁻¹ ^ k) by
        rw [← mul_pow]; congr 1; norm_num]
      field_simp [hRne]; rw [mul_right_comm, ← mul_pow]; norm_num
  have hsum : (∑' k : ℕ, ENNReal.ofReal (3 * Real.pi * (R ^ 2)⁻¹ * B ^ 2 * (4 : ℝ)⁻¹ ^ k)) =
      ENNReal.ofReal (4 * Real.pi * (R ^ 2)⁻¹ * B ^ 2) := by
    let c : ℝ := 3 * Real.pi * (R ^ 2)⁻¹ * B ^ 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [c]; positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1; dsimp [c]; norm_num; ring
  have htot : ∫⁻ ξ : E, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * A ^ 2 + 4 * Real.pi * (R ^ 2)⁻¹ * B ^ 2) := by
    calc ∫⁻ ξ : E, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ ξ in ⋃ n : ℕ, dyadicShell R n, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [iUnion_dyadicShell hR, Measure.restrict_univ]
      _ = ∑' n : ℕ, ∫⁻ ξ in dyadicShell R n, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume :=
          lintegral_iUnion (measurableSet_dyadicShell R) (pairwise_disjoint_dyadicShell hR) _
      _ = (∫⁻ ξ in dyadicShell R 0, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume) +
            ∑' k : ℕ, ∫⁻ ξ in dyadicShell R (k + 1), ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume :=
          tsum_eq_zero_add' CompleteLattice.summable
      _ ≤ ENNReal.ofReal (Real.pi * R ^ 2 * A ^ 2) +
            ∑' k : ℕ, ENNReal.ofReal (3 * Real.pi * (R ^ 2)⁻¹ * B ^ 2 * (4 : ℝ)⁻¹ ^ k) :=
          add_le_add hS0 (tsum_le_tsum hSk)
      _ = ENNReal.ofReal (Real.pi * R ^ 2 * A ^ 2 + 4 * Real.pi * (R ^ 2)⁻¹ * B ^ 2) := by
          rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmem : MemLp f 2 (volume : Measure E) := by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (htot.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hmem, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  have hint_sq : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume := by
    simpa using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact (lintegral_congr fun ξ ↦ by
    rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]).trans_le htot

end Dyadic2D

/-! ### 2. Canonical Mollifier and Frequency Multipliers -/

section Multipliers

private lemma fourierChar_coe_eq (t : ℝ) :
    (𝐞 t : ℂ) = Complex.exp (↑(2 * Real.pi * t) * Complex.I) := Real.fourierChar_apply t

private lemma fourierChar_smul_eq (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (↑(2 * Real.pi * t) * Complex.I) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def blBump : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def blMollifierTest : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨(blBump (E := E)).normed (volume : Measure E), (blBump (E := E)).contDiff_normed,
    (blBump (E := E)).hasCompactSupport_normed, by simp⟩

private def blMollifierSchwartz : 𝓢(E, ℂ) := TestFunction.toSchwartzCLM (blMollifierTest (E := E))

private lemma blMollifierSchwartz_apply (x : E) :
    blMollifierSchwartz (E := E) x = ((blBump (E := E)).normed (volume : Measure E) x : ℂ) := rfl

/-- The low-frequency smooth cutoff multiplier `𝓕 ρ₀`, where `ρ₀` is the normalized radial
bump function on `E`. -/
def beppoLeviLowMultiplier (ξ : E) : ℂ := 𝓕 (blMollifierSchwartz (E := E)) ξ

/-- Radial symmetry (`ξ ↦ -ξ` invariance) of `beppoLeviLowMultiplier`. -/
theorem beppoLeviLowMultiplier_neg (ξ : E) :
    beppoLeviLowMultiplier (-ξ) = beppoLeviLowMultiplier ξ := by
  simp only [beppoLeviLowMultiplier, SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [← integral_neg_eq_self]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp [blMollifierSchwartz_apply, (blBump (E := E)).normed_neg])

/-- `beppoLeviLowMultiplier` takes purely real values (`im = 0`). -/
theorem beppoLeviLowMultiplier_im_eq_zero (ξ : E) : (beppoLeviLowMultiplier ξ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply]
  have hstar : star (beppoLeviLowMultiplier ξ) = beppoLeviLowMultiplier (-ξ) := by
    simp only [beppoLeviLowMultiplier, SchwartzMap.fourier_coe, Real.fourier_eq]
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [fourierChar_smul_eq, fourierChar_smul_eq, map_mul, blMollifierSchwartz_apply,
      Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right, neg_neg]
    push_cast; ring
  exact hstar.trans (beppoLeviLowMultiplier_neg ξ)

/-- Self-conjugacy of `beppoLeviLowMultiplier`. -/
theorem star_beppoLeviLowMultiplier (ξ : E) :
    star (beppoLeviLowMultiplier ξ) = beppoLeviLowMultiplier ξ :=
  Complex.conj_eq_iff_im.2 (beppoLeviLowMultiplier_im_eq_zero ξ)

/-- Value of `beppoLeviLowMultiplier` at the origin (`beppoLeviLowMultiplier 0 = 1`). -/
@[simp]
theorem beppoLeviLowMultiplier_zero : beppoLeviLowMultiplier (0 : E) = 1 := by
  simp only [beppoLeviLowMultiplier, SchwartzMap.fourier_coe, Real.fourier_eq, inner_zero_right,
    neg_zero, AddChar.map_zero_eq_one, one_smul]
  simp_rw [blMollifierSchwartz_apply, integral_complex_ofReal,
    (blBump (E := E)).integral_normed, Complex.ofReal_one]

/-- Pointwise bound `‖beppoLeviLowMultiplier ξ‖ ≤ 1`. -/
theorem norm_beppoLeviLowMultiplier_le_one (ξ : E) : ‖beppoLeviLowMultiplier ξ‖ ≤ 1 := by
  refine (Real.norm_fourier_le_integral_norm _ ξ).trans_eq ?_
  have hnorm : (fun x : E ↦ ‖blMollifierSchwartz (E := E) x‖) =
      (blBump (E := E)).normed (volume : Measure E) := funext fun x ↦ by
    rw [blMollifierSchwartz_apply, Complex.norm_real,
      Real.norm_of_nonneg ((blBump (E := E)).nonneg_normed x)]
  rw [hnorm, (blBump (E := E)).integral_normed]

/-- `beppoLeviLowMultiplier` belongs to `L²(E; ℂ)`. -/
theorem memLp_beppoLeviLowMultiplier_two :
    MemLp (beppoLeviLowMultiplier : E → ℂ) 2 (volume : Measure E) :=
  (𝓕 (blMollifierSchwartz (E := E))).memLp 2 (volume : Measure E)

/-- Continuity of `beppoLeviLowMultiplier`. -/
@[fun_prop]
theorem continuous_beppoLeviLowMultiplier : Continuous (beppoLeviLowMultiplier : E → ℂ) :=
  (𝓕 (blMollifierSchwartz (E := E))).continuous

private lemma contDiff_beppoLeviLowMultiplier : ContDiff ℝ ∞ (beppoLeviLowMultiplier : E → ℂ) :=
  (𝓕 (blMollifierSchwartz (E := E))).smooth ⊤

private lemma fderiv_beppoLeviLowMultiplier_zero :
    fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) 0 = 0 := by
  ext v
  have hd := contDiff_beppoLeviLowMultiplier.differentiable (by simp) (0 : E)
  have h0 : HasFDerivAt (beppoLeviLowMultiplier : E → ℂ)
      (fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) 0) (-0) := by
    simpa only [neg_zero] using hd.hasFDerivAt
  have hcomp : HasFDerivAt (fun ξ : E ↦ beppoLeviLowMultiplier (-ξ))
      ((fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) 0).comp (-ContinuousLinearMap.id ℝ E)) 0 :=
    h0.comp (0 : E) (-ContinuousLinearMap.id ℝ E).hasFDerivAt
  rw [show (fun ξ : E ↦ beppoLeviLowMultiplier (-ξ)) = beppoLeviLowMultiplier from
    funext beppoLeviLowMultiplier_neg] at hcomp
  have hv := congrArg (fun L : E →L[ℝ] ℂ ↦ L v) (hd.hasFDerivAt.unique hcomp)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at hv
  rw [zero_apply]; exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination hv)

private lemma exists_norm_one_sub_beppoLeviLowMultiplier_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ ξ ∈ closedBall (0 : E) 1, ‖1 - beppoLeviLowMultiplier ξ‖ ≤ C₀ * ‖ξ‖ ^ 2 := by
  have hs := contDiff_beppoLeviLowMultiplier (E := E)
  have hs1 : ContDiff ℝ ∞ (fderiv ℝ (beppoLeviLowMultiplier : E → ℂ)) := hs.fderiv_right (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hs1.continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ξ hξ ↦ ?_⟩
  have hM' : ∀ η ∈ closedBall (0 : E) 1, ‖fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) η‖ ≤
      max M 0 * ‖η‖ := fun η hη ↦ by
    simpa [fderiv_beppoLeviLowMultiplier_zero] using
      (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le (C := max M 0)
        (fun x _ ↦ hs1.differentiable (by simp) x)
        (fun x hx ↦ le_trans (le_trans (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm)
          (hM x hx)) (le_max_left _ _)) (mem_closedBall_self zero_le_one) hη
  let γ : ℝ → ℂ := fun t ↦ beppoLeviLowMultiplier (t • ξ)
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ
      (fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) (t • ξ) ξ) t := fun t _ ↦
    (hs.differentiable (by simp) (t • ξ)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const ξ)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv
    (((hs1.continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).intervalIntegrable 0 1)
  dsimp only [γ] at hint; rw [one_smul, zero_smul, beppoLeviLowMultiplier_zero] at hint
  rw [norm_sub_rev, ← hint]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0 * ‖ξ‖ ^ 2)
    fun t ht ↦ ?_).trans_eq (by simp)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have htle : ‖t • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht01.1]
    exact (mul_le_mul ht01.2 (mem_closedBall_zero_iff.1 hξ) (norm_nonneg ξ) zero_le_one).trans_eq
      (one_mul 1)
  calc ‖fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) (t • ξ) ξ‖
      ≤ ‖fderiv ℝ (beppoLeviLowMultiplier : E → ℂ) (t • ξ)‖ * ‖ξ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (max M 0 * ‖t • ξ‖) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (hM' _ (mem_closedBall_zero_iff.2 htle)) (norm_nonneg ξ)
    _ = max M 0 * (t * ‖ξ‖ ^ 2) := by rw [norm_smul, Real.norm_of_nonneg ht01.1]; ring
    _ ≤ max M 0 * (1 * ‖ξ‖ ^ 2) := by gcongr; exact ht01.2
    _ = max M 0 * ‖ξ‖ ^ 2 := by ring

/-- High-frequency inverse-Laplacian multiplier `(1 - 𝓕 ρ₀ ξ) / (-(2π ‖ξ‖)²)` (vanishing at `0`).
-/
def beppoLeviHighMultiplier (ξ : E) : ℂ :=
  (1 - beppoLeviLowMultiplier ξ) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ)

/-- Definitional equality for `MeasureTheory.beppoLeviHighMultiplier`. -/
theorem beppoLeviHighMultiplier_def (ξ : E) : beppoLeviHighMultiplier ξ =
    (1 - beppoLeviLowMultiplier ξ) / (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) := by rfl

/-- Value of `beppoLeviHighMultiplier` at the origin (`beppoLeviHighMultiplier 0 = 0`). -/
theorem beppoLeviHighMultiplier_zero : beppoLeviHighMultiplier (0 : E) = 0 := by
  simp [beppoLeviHighMultiplier]

/-- Frequency partition of unity
`beppoLeviLowMultiplier ξ - (2π ‖ξ‖)² beppoLeviHighMultiplier ξ = 1` for all `ξ ≠ 0`. -/
theorem beppoLeviLowMultiplier_add_mul_highMultiplier {ξ : E} (hξ : ξ ≠ 0) :
    beppoLeviLowMultiplier ξ + (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) *
      beppoLeviHighMultiplier ξ = 1 := by
  have hden : (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero
      Real.pi_ne_zero) (norm_ne_zero_iff.2 hξ)))
  rw [beppoLeviHighMultiplier, mul_div_cancel₀ _ hden]; ring

/-- Borel measurability of `beppoLeviHighMultiplier`. -/
@[fun_prop]
theorem measurable_beppoLeviHighMultiplier : Measurable (beppoLeviHighMultiplier : E → ℂ) := by
  unfold beppoLeviHighMultiplier
  have hcont := continuous_beppoLeviLowMultiplier (E := E)
  fun_prop

private lemma norm_one_sub_beppoLeviLowMultiplier_le_two (ξ : E) :
    ‖1 - beppoLeviLowMultiplier ξ‖ ≤ 2 := by
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  linarith [norm_sub_le (1 : ℂ) (beppoLeviLowMultiplier ξ), norm_beppoLeviLowMultiplier_le_one ξ]

/-- Uniform pointwise boundedness of `beppoLeviHighMultiplier` on `E`. -/
theorem exists_norm_beppoLeviHighMultiplier_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E, ‖beppoLeviHighMultiplier ξ‖ ≤ C := by
  obtain ⟨C₀, _, hnear⟩ := exists_norm_one_sub_beppoLeviLowMultiplier_le (E := E)
  refine ⟨max (C₀ / (2 * Real.pi) ^ 2) (2 / (2 * Real.pi) ^ 2),
    le_max_of_le_left (by positivity), fun ξ ↦ ?_⟩
  by_cases hξ0 : ξ = 0
  · subst hξ0; rw [beppoLeviHighMultiplier_zero, norm_zero]; positivity
  by_cases hball : ξ ∈ closedBall (0 : E) 1
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    rw [beppoLeviHighMultiplier, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact ((div_le_div_of_nonneg_right (hnear ξ hball) (by positivity)).trans_eq
      (mul_div_mul_right _ _ (pow_ne_zero 2 hnorm_pos.ne'))).trans (le_max_left _ _)
  · have hgt : 1 < ‖ξ‖ := not_le.1 (mt mem_closedBall_zero_iff.2 hball)
    rw [beppoLeviHighMultiplier, norm_div, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hden : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hgt.le)
    exact ((div_le_div_of_nonneg_right (norm_one_sub_beppoLeviLowMultiplier_le_two ξ)
      (by positivity)).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)).trans
        (le_max_right _ _)

/-- `beppoLeviHighMultiplier` belongs to `L^∞(E; ℂ)`. -/
theorem memLp_beppoLeviHighMultiplier_top :
    MemLp (beppoLeviHighMultiplier : E → ℂ) ∞ (volume : Measure E) :=
  let ⟨C, _, hC⟩ := exists_norm_beppoLeviHighMultiplier_le (E := E)
  memLp_top_of_bound measurable_beppoLeviHighMultiplier.aestronglyMeasurable C (.of_forall hC)

/-- When `Module.finrank ℝ E = 2`, `beppoLeviHighMultiplier` belongs to `L²(E; ℂ)`. -/
theorem memLp_beppoLeviHighMultiplier_of_finrank_two (hdim : Module.finrank ℝ E = 2) :
    MemLp (beppoLeviHighMultiplier : E → ℂ) 2 (volume : Measure E) := by
  obtain ⟨C₀, _, hC₀_le⟩ := exists_norm_beppoLeviHighMultiplier_le (E := E)
  refine (memLp_two_and_integral_sq_le_of_dyadic_bound hdim
    measurable_beppoLeviHighMultiplier.aestronglyMeasurable zero_lt_one
    (by positivity : 0 ≤ 2 / (2 * Real.pi) ^ 2) (fun ξ _ ↦ hC₀_le ξ) fun ξ _ ↦ ?_).1
  rw [beppoLeviHighMultiplier, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _), mul_pow, div_eq_mul_inv, mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_one_sub_beppoLeviLowMultiplier_le_two ξ) (by positivity)

end Multipliers

/-! ### 3. Fourier Low/High Split and Continuous Representative `beppoLeviRep` -/

section Representative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma locInt_of_cont {f : E → ℂ} (hf : Continuous f) :
    LocallyIntegrableOn f ((⊤ : Opens E) : Set E) volume :=
  hf.continuousOn.locallyIntegrableOn MeasurableSet.univ

/-- Smooth low-frequency regularization `x ↦ u(ρ₀(· - x))` of a tempered distribution `u`. -/
def beppoLeviLowFreq (u : 𝓢'(E, ℂ)) (x : E) : ℂ :=
  (TemperedDistribution.toDistributionLM u).translatePairing (blMollifierTest (E := E)) x

/-- Smoothness (`C^∞`) of the low-frequency component `beppoLeviLowFreq u`. -/
theorem beppoLeviLowFreq_contDiff (u : 𝓢'(E, ℂ)) :
    ContDiff ℝ ∞ (beppoLeviLowFreq u) := by
  change ContDiff ℝ ∞ fun x : E ↦
    (TemperedDistribution.toDistributionLM u).translatePairing (blMollifierTest (E := E)) x
  rw [← contDiffOn_univ]
  exact ((TemperedDistribution.toDistributionLM u).contDiffOn_translatePairing
    (blMollifierTest (E := E))).mono fun _ _ _ _ ↦ trivial

private lemma fourier_translate_blMollifierTest (x ξ : E)
    (ρx : 𝓓((⊤ : Opens E), ℝ)) (hρx : ∀ y, ρx y = blMollifierTest (E := E) (y - x)) :
    𝓕 (TestFunction.toSchwartzCLM ρx) ξ = 𝐞 (-⟪x, ξ⟫_ℝ) • beppoLeviLowMultiplier ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, beppoLeviLowMultiplier, SchwartzMap.fourier_coe,
    Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_const_mul,
    show (fun y : E ↦ 𝐞 (-⟪y, ξ⟫_ℝ) • (TestFunction.toSchwartzCLM ρx y : ℂ)) =
      fun y : E ↦ 𝐞 (-⟪y, ξ⟫_ℝ) • (blMollifierSchwartz (E := E) (y - x) : ℂ) from funext fun y ↦ by
        simp [hρx, blMollifierTest, blMollifierSchwartz_apply],
    ← integral_add_right_eq_self _ x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, fourierChar_smul_eq, fourierChar_smul_eq, fourierChar_coe_eq]
  simp only [inner_add_left, neg_add, mul_add, Complex.ofReal_add, add_mul]
  rw [Complex.exp_add]; ring

private lemma integral_toSchwartzCLM_smul_eq_inner (ρ : 𝓓((⊤ : Opens E), ℝ))
    (g : Lp ℂ 2 (volume : Measure E)) :
    ∫ y : E, (TestFunction.toSchwartzCLM ρ) y • g y =
      ⟪(TestFunction.toSchwartzCLM ρ).toLp 2 (volume : Measure E), g⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae (((TestFunction.toSchwartzCLM ρ).coeFn_toLp 2 volume).mono
    fun y hy ↦ ?_)
  dsimp only
  rw [hy, RCLike.inner_apply', TestFunction.toSchwartzCLM_apply, Complex.conj_ofReal, smul_eq_mul]

/-- Exact Fourier representation of the second directional derivatives of `beppoLeviLowFreq u`. -/
theorem beppoLeviLowFreq_lineDerivOp_two {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (v w x : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (beppoLeviLowFreq u) y w) x v =
      ∫ ξ : E, 𝐞 ⟪x, ξ⟫_ℝ • (beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol v w ξ) •
        (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hfd1 : (fun y ↦ fderiv ℝ (beppoLeviLowFreq u) y w) =
      fun y ↦ (∂_{w} (TemperedDistribution.toDistributionLM u)).translatePairing
        (blMollifierTest (E := E)) y :=
    funext fun y ↦ Distribution.fderiv_translatePairing_apply _ _ (fun _ _ ↦ trivial) w
  rw [hfd1, Distribution.fderiv_translatePairing_apply _ _ (fun _ _ ↦ trivial) v,
    ← TemperedDistribution.toDistributionLM_lineDerivOp,
    ← TemperedDistribution.toDistributionLM_lineDerivOp,
    show ∂_{v} (∂_{w} u) = ∂^{![v, w]} u from by
      rw [LineDeriv.iteratedLineDerivOp_succ_left]; simp [Fin.tail_def],
    ← toTemperedDistribution_beppoLeviDirectionalLp hu ![v, w]]
  let ρx : 𝓓((⊤ : Opens E), ℝ) := TauCeti.translateTestFunction (h := x) (V := (⊤ : Opens E))
    (Omega := (⊤ : Opens E)) (fun _ _ ↦ trivial) (blMollifierTest (E := E))
  have hρx : ∀ y, ρx y = blMollifierTest (E := E) (y - x) := fun y ↦
    TauCeti.translateTestFunction_apply _ _ y
  rw [Distribution.translatePairing_eq _ hρx, TemperedDistribution.toDistributionLM_apply,
    Lp.toTemperedDistribution_apply, integral_toSchwartzCLM_smul_eq_inner, ← Lp.inner_fourier_eq,
    beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM hu v w, Lp.fourier_fourierMultiplierCLM,
    L2.inner_def, SchwartzMap.toLp_fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 (TestFunction.toSchwartzCLM ρx)).coeFn_toLp 2 volume,
    Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp v w) (𝓕 (beppoLeviLaplacianLp hu)),
    TauCeti.coeFn_hessianSymbolLp v w] with ξ hφ hsmul hsym
  rw [hφ, hsmul, Pi.smul_apply', hsym, RCLike.inner_apply',
    fourier_translate_blMollifierTest x ξ ρx hρx, fourierChar_smul_eq, fourierChar_smul_eq,
    map_mul, show starRingEnd ℂ (beppoLeviLowMultiplier ξ) = beppoLeviLowMultiplier ξ from
      star_beppoLeviLowMultiplier ξ, ← Complex.exp_conj]
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; simp only [mul_neg, neg_mul, neg_neg]; ring

/-- Continuous high-frequency Fourier-inverse component `g_hi` of `u ∈ BL_2(E, ℂ)`. -/
def beppoLeviHighFreq {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (x : E) : ℂ :=
  𝓕⁻ (fun ξ : E ↦ beppoLeviHighMultiplier ξ •
    (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ) x

/-- Pointwise inverse-Fourier formula for `beppoLeviHighFreq`. -/
theorem beppoLeviHighFreq_eq_fourierInv {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (x : E) :
    beppoLeviHighFreq hu x = 𝓕⁻ (fun ξ : E ↦ beppoLeviHighMultiplier ξ •
      (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ) x := by
  rfl

/-- Integrability of the inverse-Fourier integrand defining `beppoLeviHighFreq` in dimension `2`. -/
theorem integrable_beppoLeviHighFreq_integrand (hdim : Module.finrank ℝ E = 2)
    {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) :
    Integrable (fun ξ : E ↦ beppoLeviHighMultiplier ξ •
      (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ) (volume : Measure E) :=
  memLp_one_iff_integrable.1 <| (memLp_beppoLeviHighMultiplier_of_finrank_two hdim).smul
    (Lp.memLp (𝓕 (beppoLeviLaplacianLp hu)))

/-- Continuity of the high-frequency component `beppoLeviHighFreq hu` in dimension `2`. -/
theorem continuous_beppoLeviHighFreq (hdim : Module.finrank ℝ E = 2) {u : 𝓢'(E, ℂ)}
    (hu : IsBeppoLevi 2 u) : Continuous (beppoLeviHighFreq hu) := by
  change Continuous (𝓕⁻ fun ξ : E ↦ beppoLeviHighMultiplier ξ •
    (𝓕 (beppoLeviLaplacianLp hu) : Lp ℂ 2 (volume : Measure E)) ξ)
  exact (integrable_beppoLeviHighFreq_integrand hdim hu).continuous_fourierInv

private lemma integral_smul_fourierInv (φ : 𝓢(E, ℂ)) {h : E → ℂ} (hh : Integrable h) :
    ∫ x : E, φ x • 𝓕⁻ h x = ∫ ξ : E, 𝓕⁻ φ ξ • h ξ := by
  have hflip : (-innerₗ E).flip = -innerₗ E :=
    LinearMap.ext₂ fun x y ↦ by simp [real_inner_comm]
  have hL : Continuous fun p : E × E ↦ (-innerₗ E) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]; fun_prop
  have hsw := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    (φ.integrable (μ := volume)) hh
  rw [hflip] at hsw
  simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg]
    at hsw
  have hF : ∀ ψ : E → ℂ, 𝓕⁻ ψ = fun w ↦ ∫ v, 𝐞 ⟪v, w⟫_ℝ • ψ v := fun ψ ↦
    funext (Real.fourierInv_eq ψ)
  simp_rw [SchwartzMap.fourierInv_coe, hF]
  exact hsw.symm

private lemma integrable_fourierInv_smul (φ : 𝓢(E, ℂ)) {h : E → ℂ} (hh : Integrable h) :
    Integrable (fun ξ : E ↦ 𝓕⁻ φ ξ • h ξ) := by
  refine (hh.smul_bdd ((SchwartzMap.seminorm ℝ 0 0) (𝓕 φ))
    (𝓕⁻ φ).continuous.aestronglyMeasurable (.of_forall fun ξ ↦ ?_)).congr
    (.of_forall fun ξ ↦ by simp only [Pi.mul_apply, smul_eq_mul, mul_comm])
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg]
  exact (𝓕 φ).norm_le_seminorm ℝ (-ξ)

private lemma integral_ofFun_smul_lineDerivOp (g : E → ℂ) (hg : ContDiff ℝ ∞ g) (v : E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x : E, (∂_{v} φ) x • g x = -∫ x : E, φ x • fderiv ℝ g x v := by
  let B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).comp Complex.ofRealCLM
  have hcs1 : HasCompactSupport (fun x : E ↦ fderiv ℝ (φ : E → ℝ) x v) := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      fun x hx ↦ tsupport_fderiv_subset ℝ (subset_tsupport _ fun h0 ↦ ?_)
    exact hx (by change (fderiv ℝ (φ : E → ℝ) x) v = 0; rw [h0]; simp)
  have mkInt : ∀ {a : E → ℝ} {b : E → ℂ}, HasCompactSupport a → Continuous a → Continuous b →
      Integrable (fun x : E ↦ B (a x) (b x)) volume := fun hcs ha hb ↦
    ((B.continuous.comp ha).clm_apply hb).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0]))
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume) (B := B)
    (mkInt hcs1 ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const) hg.continuous)
    (mkInt φ.hasCompactSupport φ.continuous ((hg.continuous_fderiv (by simp)).clm_apply
      continuous_const))
    (mkInt φ.hasCompactSupport φ.continuous hg.continuous)
    (fun x _ ↦ φ.contDiff.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
  have hibp' := congrArg Neg.neg hibp.symm; rw [neg_neg] at hibp'
  have hL : ∫ x : E, (∂_{v} φ) x • g x = ∫ x : E, B (fderiv ℝ (fun y ↦ φ y) x v) (g x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [B, Complex.real_smul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv])
  rw [hL, hibp']
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ by simp [B, Complex.real_smul]))

private lemma fourierInv_lineDerivOp_two_mul_high (φ : 𝓢(E, ℂ)) (v w ξ : E) :
    𝓕⁻ (∂_{w} (∂_{v} φ)) ξ * beppoLeviHighMultiplier ξ =
      𝓕⁻ φ ξ * ((1 - beppoLeviLowMultiplier ξ) * TauCeti.hessianSymbol v w ξ) := by
  rw [SchwartzMap.fourierInv_apply_eq_fourier_neg,
    SchwartzMap.fourier_lineDerivOp_lineDerivOp_apply,
    ← SchwartzMap.fourierInv_apply_eq_fourier_neg, inner_neg_left, inner_neg_left, neg_mul_neg]
  by_cases hξ : ξ = 0
  · subst hξ; simp [beppoLeviHighMultiplier_zero]
  · rw [beppoLeviHighMultiplier, TauCeti.hessianSymbol_apply]
    have hden : (-((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero
        Real.pi_ne_zero) (norm_ne_zero_iff.2 hξ)))
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hnx : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    push_cast; field_simp [hden, hpi, hnx]

private lemma lineDerivOp_two_ofFun_low_add_high (hdim : Module.finrank ℝ E = 2)
    {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (v w : E) :
    ∂_{v} (∂_{w} (Distribution.ofFun (⊤ : Opens E)
        (beppoLeviLowFreq u + beppoLeviHighFreq hu) volume ⊤)) =
      ∂_{v} (∂_{w} (TemperedDistribution.toDistributionLM u)) := by
  have hloc_lo := locInt_of_cont (beppoLeviLowFreq_contDiff u).continuous
  have hloc_hi := locInt_of_cont (continuous_beppoLeviHighFreq hdim hu)
  rw [Distribution.ofFun_add hloc_lo hloc_hi, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_add]
  ext φ
  let φS : 𝓢(E, ℂ) := TestFunction.toSchwartzCLM φ
  let W : Lp ℂ 2 (volume : Measure E) := beppoLeviLaplacianLp hu
  have hhi_int := integrable_beppoLeviHighFreq_integrand hdim hu
  have hlo_2 :
      MemLp (fun ξ : E ↦ beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol v w ξ) 2 volume :=
    memLp_beppoLeviLowMultiplier_two.mul (TauCeti.memLp_hessianSymbol v w volume)
  have hlo_int : Integrable (fun ξ : E ↦
      (beppoLeviLowMultiplier ξ * TauCeti.hessianSymbol v w ξ) • (𝓕 W : Lp ℂ 2 volume) ξ) :=
    memLp_one_iff_integrable.1 (hlo_2.smul (Lp.memLp (𝓕 W)))
  have hterm_lo : (∂_{v} (∂_{w} (Distribution.ofFun (⊤ : Opens E) (beppoLeviLowFreq u)
      volume ⊤))) φ = ∫ ξ : E, 𝓕⁻ φS ξ • (beppoLeviLowMultiplier ξ *
        TauCeti.hessianSymbol v w ξ) • (𝓕 W : Lp ℂ 2 volume) ξ := by
    simp only [Distribution.lineDerivOp_apply_apply, map_neg, neg_neg]
    rw [Distribution.ofFun_apply hloc_lo, integral_ofFun_smul_lineDerivOp (beppoLeviLowFreq u)
      (beppoLeviLowFreq_contDiff u) w (∂_{v} φ), integral_ofFun_smul_lineDerivOp _
      (((beppoLeviLowFreq_contDiff u).fderiv_right (by simp)).clm_apply contDiff_const) v φ,
      neg_neg]
    rw [show (fun x : E ↦ φ x • fderiv ℝ (fun y ↦ fderiv ℝ (beppoLeviLowFreq u) y w) x v) =
        fun x : E ↦ φS x • 𝓕⁻ (fun ξ : E ↦ (beppoLeviLowMultiplier ξ *
          TauCeti.hessianSymbol v w ξ) • (𝓕 W : Lp ℂ 2 volume) ξ) x from funext fun x ↦ by
        rw [beppoLeviLowFreq_lineDerivOp_two hu v w x, Real.fourierInv_eq]
        simp_rw [real_inner_comm _ x]; rfl]
    exact integral_smul_fourierInv φS hlo_int
  let F_hi (ξ : E) : ℂ := 𝓕⁻ φS ξ • ((1 - beppoLeviLowMultiplier ξ) *
    TauCeti.hessianSymbol v w ξ) • (𝓕 W : Lp ℂ 2 volume) ξ
  have hhi_int' : Integrable F_hi := by
    refine (integrable_fourierInv_smul (∂_{w} (∂_{v} φS)) hhi_int).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [W, F_hi]; simp only [smul_eq_mul, ← mul_assoc]
    rw [fourierInv_lineDerivOp_two_mul_high]; ring
  have hterm_hi : (∂_{v} (∂_{w} (Distribution.ofFun (⊤ : Opens E) (beppoLeviHighFreq hu)
      volume ⊤))) φ = ∫ ξ : E, F_hi ξ := by
    simp only [Distribution.lineDerivOp_apply_apply, map_neg, neg_neg]
    rw [Distribution.ofFun_apply hloc_hi]
    have hfn : (fun x : E ↦ (∂_{w} (∂_{v} φ)) x • beppoLeviHighFreq hu x) =
        fun x : E ↦ (∂_{w} (∂_{v} φS)) x • 𝓕⁻ (fun ξ : E ↦ beppoLeviHighMultiplier ξ •
          (𝓕 W : Lp ℂ 2 volume) ξ) x := funext fun x ↦ by
      change ((∂_{w} (∂_{v} φ)) x : ℂ) * beppoLeviHighFreq hu x = _
      simp only [φS, ← TestFunction.toSchwartzCLM_lineDerivOp, TestFunction.toSchwartzCLM_apply,
        beppoLeviHighFreq, smul_eq_mul]; rfl
    rw [hfn, integral_smul_fourierInv (∂_{w} (∂_{v} φS)) hhi_int]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [W, F_hi]; simp only [smul_eq_mul, ← mul_assoc]
    rw [fourierInv_lineDerivOp_two_mul_high]; ring
  have hstar_φ : ∀ ξ : E, star (𝓕 φS ξ) = 𝓕⁻ φS ξ := fun ξ ↦ by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourier_eq, Real.fourierInv_eq,
      Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [fourierChar_smul_eq, fourierChar_smul_eq, map_mul, ← Complex.exp_conj,
      Complex.conj_eq_iff_im.2 (rfl : (φS x).im = 0)]
    congr 2; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hrhs : (∂_{v} (∂_{w} (TemperedDistribution.toDistributionLM u))) φ =
      ∫ ξ : E, 𝓕⁻ φS ξ • TauCeti.hessianSymbol v w ξ • (𝓕 W : Lp ℂ 2 volume) ξ := by
    rw [← TemperedDistribution.toDistributionLM_lineDerivOp,
      ← TemperedDistribution.toDistributionLM_lineDerivOp,
      show ∂_{v} (∂_{w} u) = ∂^{![v, w]} u from by
        rw [LineDeriv.iteratedLineDerivOp_succ_left]; simp [Fin.tail_def],
      ← toTemperedDistribution_beppoLeviDirectionalLp hu ![v, w],
      TemperedDistribution.toDistributionLM_apply, Lp.toTemperedDistribution_apply,
      integral_toSchwartzCLM_smul_eq_inner, ← Lp.inner_fourier_eq,
      beppoLeviDirectionalLp_two_eq_fourierMultiplierCLM hu v w, Lp.fourier_fourierMultiplierCLM,
      L2.inner_def, SchwartzMap.toLp_fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 φS).coeFn_toLp 2 volume,
      Lp.coeFn_lpSMul (r := 2) (TauCeti.hessianSymbolLp v w) (𝓕 W),
      TauCeti.coeFn_hessianSymbolLp v w] with ξ hφ hsm hsy
    rw [hφ, hsm, Pi.smul_apply', hsy, RCLike.inner_apply', starRingEnd_apply, hstar_φ ξ,
      smul_eq_mul, smul_eq_mul]
  change (∂_{v} (∂_{w} (Distribution.ofFun ⊤ (beppoLeviLowFreq u) volume ⊤))) φ +
    (∂_{v} (∂_{w} (Distribution.ofFun ⊤ (beppoLeviHighFreq hu) volume ⊤))) φ = _
  rw [hterm_lo, hterm_hi, ← integral_add (integrable_fourierInv_smul φS hlo_int) hhi_int', hrhs]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp only [F_hi, smul_eq_mul]; ring)

private def beppoLeviDiffDist {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) :
    𝓓'((⊤ : Opens E), ℂ) :=
  TemperedDistribution.toDistributionLM u -
    Distribution.ofFun (⊤ : Opens E) (beppoLeviLowFreq u + beppoLeviHighFreq hu) volume ⊤

private lemma existsUnique_lineDerivOp_diffDist (hdim : Module.finrank ℝ E = 2)
    {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) (w : E) :
    ∃! c : ℂ, ∂_{w} (beppoLeviDiffDist hu) =
      Distribution.ofFun (⊤ : Opens E) (fun _ ↦ c) volume ⊤ := by
  refine Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero _ volume
    (convex_univ.isConnected Set.univ_nonempty) fun v ↦ ?_
  rw [beppoLeviDiffDist]
  simp_rw [Distribution.lineDerivOp_eq_lineDerivCLM, map_sub,
    ← Distribution.lineDerivOp_eq_lineDerivCLM]
  rw [lineDerivOp_two_ofFun_low_add_high hdim hu v w, sub_self]

private def blAffineLinear (hdim : Module.finrank ℝ E = 2) {u : 𝓢'(E, ℂ)}
    (hu : IsBeppoLevi 2 u) : E →L[ℝ] ℂ :=
  let hc (z : E) := Classical.choose_spec (existsUnique_lineDerivOp_diffDist hdim hu z).exists
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ Classical.choose (existsUnique_lineDerivOp_diffDist hdim hu w).exists
      map_add' := fun w₁ w₂ ↦ by
        refine (existsUnique_lineDerivOp_diffDist hdim hu (w₁ + w₂)).unique (hc (w₁ + w₂)) ?_
        ext φ
        have h1' := congrArg (fun T : 𝓓'((⊤ : Opens E), ℂ) ↦ T φ) (hc w₁)
        have h2' := congrArg (fun T : 𝓓'((⊤ : Opens E), ℂ) ↦ T φ) (hc w₂)
        rw [LineDeriv.lineDerivOp_left_add, add_apply, h1', h2', ← add_apply,
          ← Distribution.ofFun_add (locallyIntegrableOn_const _) (locallyIntegrableOn_const _)]
        rfl
      map_smul' := fun r w ↦ by
        refine (existsUnique_lineDerivOp_diffDist hdim hu (r • w)).unique (hc (r • w)) ?_
        ext φ
        have hw' := congrArg (fun T : 𝓓'((⊤ : Opens E), ℂ) ↦ T φ) (hc w)
        rw [LineDeriv.lineDerivOp_left_smul]
        change r • (∂_{w} (beppoLeviDiffDist hu)) φ = _
        rw [hw', Distribution.ofFun_apply (locallyIntegrableOn_const _),
          Distribution.ofFun_apply (locallyIntegrableOn_const _), ← integral_smul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ smul_comm _ _ _) }

private lemma lineDerivOp_ofFun_clm (L : E →L[ℝ] ℂ) (w : E) :
    ∂_{w} (Distribution.ofFun (⊤ : Opens E) L volume ⊤) =
      Distribution.ofFun (⊤ : Opens E) (fun _ ↦ L w) volume ⊤ := by
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, map_neg,
    Distribution.ofFun_apply (locInt_of_cont L.continuous),
    Distribution.ofFun_apply (locallyIntegrableOn_const _),
    integral_ofFun_smul_lineDerivOp L L.contDiff w φ, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [L.hasFDerivAt.fderiv])

private lemma existsUnique_const_diffDist (hdim : Module.finrank ℝ E = 2)
    {u : 𝓢'(E, ℂ)} (hu : IsBeppoLevi 2 u) :
    ∃! c : ℂ, beppoLeviDiffDist hu -
        Distribution.ofFun (⊤ : Opens E) (blAffineLinear hdim hu) volume ⊤ =
      Distribution.ofFun (⊤ : Opens E) (fun _ ↦ c) volume ⊤ := by
  refine Distribution.existsUnique_eq_ofFun_const_of_forall_lineDerivOp_eq_zero _ volume
    (convex_univ.isConnected Set.univ_nonempty) fun w ↦ ?_
  simp_rw [Distribution.lineDerivOp_eq_lineDerivCLM, map_sub,
    ← Distribution.lineDerivOp_eq_lineDerivCLM]
  rw [lineDerivOp_ofFun_clm]
  exact sub_eq_zero.2 (Classical.choose_spec (existsUnique_lineDerivOp_diffDist hdim hu w).exists)

private def blAffineConst (hdim : Module.finrank ℝ E = 2) {u : 𝓢'(E, ℂ)}
    (hu : IsBeppoLevi 2 u) : ℂ :=
  Classical.choose (existsUnique_const_diffDist hdim hu).exists

/-- The canonical continuous representative of a 2D Beppo–Levi distribution `u ∈ BL_2(E, ℂ)`. -/
def beppoLeviRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2) (hu : IsBeppoLevi 2 u)
    (x : E) : ℂ :=
  beppoLeviLowFreq u x + beppoLeviHighFreq hu x + blAffineLinear hdim hu x + blAffineConst hdim hu

/-- Decomposition of `beppoLeviRep` as low-frequency plus high-frequency plus a continuous
real-affine function `L x + c₀`. -/
theorem beppoLeviRep_eq_low_add_high_add_affine {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) :
    ∃ (L : E →L[ℝ] ℂ) (c₀ : ℂ), ∀ x : E,
      beppoLeviRep hdim hu x = beppoLeviLowFreq u x + beppoLeviHighFreq hu x + L x + c₀ :=
  ⟨blAffineLinear hdim hu, blAffineConst hdim hu, fun _ ↦ by rw [beppoLeviRep]⟩

/-- Continuity of the canonical representative `beppoLeviRep hdim hu`. -/
theorem continuous_beppoLeviRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) : Continuous (beppoLeviRep hdim hu) :=
  (((beppoLeviLowFreq_contDiff u).continuous.add (continuous_beppoLeviHighFreq hdim hu)).add
    (blAffineLinear hdim hu).continuous).add continuous_const

/-- `beppoLeviRep hdim hu` represents `u` in `𝓓'((⊤ : Opens E), ℂ)`. -/
theorem toDistributionLM_eq_ofFun_beppoLeviRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) :
    TemperedDistribution.toDistributionLM u =
      Distribution.ofFun (⊤ : Opens E) (beppoLeviRep hdim hu) volume ⊤ := by
  have hc₀ : beppoLeviDiffDist hu -
      Distribution.ofFun (⊤ : Opens E) (blAffineLinear hdim hu) volume ⊤ =
      Distribution.ofFun (⊤ : Opens E) (fun _ ↦ blAffineConst hdim hu) volume ⊤ :=
    Classical.choose_spec (existsUnique_const_diffDist hdim hu).exists
  have h1 : TemperedDistribution.toDistributionLM u =
      Distribution.ofFun (⊤ : Opens E) (beppoLeviLowFreq u + beppoLeviHighFreq hu) volume ⊤ +
        Distribution.ofFun (⊤ : Opens E) (blAffineLinear hdim hu) volume ⊤ +
        Distribution.ofFun (⊤ : Opens E) (fun _ ↦ blAffineConst hdim hu) volume ⊤ := by
    have hsum := eq_add_of_sub_eq hc₀; rw [beppoLeviDiffDist, sub_eq_iff_eq_add] at hsum
    rw [hsum]; abel
  have hloc₀ := locInt_of_cont ((beppoLeviLowFreq_contDiff u).continuous.add
    (continuous_beppoLeviHighFreq hdim hu))
  have hlocL := locInt_of_cont (blAffineLinear hdim hu).continuous
  rw [h1, ← Distribution.ofFun_add hloc₀ hlocL,
    ← Distribution.ofFun_add (hloc₀.add hlocL) (locallyIntegrableOn_const _)]
  rfl

/-- Any continuous function representing `u` in `𝓓'((⊤ : Opens E), ℂ)` agrees pointwise with
`beppoLeviRep hdim hu`. -/
theorem beppoLeviRep_eq_of_continuous {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) {f : E → ℂ} (hf : Continuous f)
    (huf : TemperedDistribution.toDistributionLM u =
      Distribution.ofFun (⊤ : Opens E) f volume ⊤) (x : E) :
    beppoLeviRep hdim hu x = f x := by
  have hae : beppoLeviRep hdim hu =ᵐ[volume] f := by
    simpa [Measure.restrict_univ] using Distribution.ofFun_injective
      (locInt_of_cont (continuous_beppoLeviRep hdim hu)) (locInt_of_cont hf)
      ((toDistributionLM_eq_ofFun_beppoLeviRep hdim hu).symm.trans huf)
  exact congrFun (((continuous_beppoLeviRep hdim hu).ae_eq_iff_eq volume hf).1 hae) x

/-- Pointwise additivity of `beppoLeviRep` in `u ∈ BL_2(E, ℂ)`. -/
theorem beppoLeviRep_add {u v : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) (x : E) :
    beppoLeviRep hdim (hu.add hv) x = beppoLeviRep hdim hu x + beppoLeviRep hdim hv x := by
  refine beppoLeviRep_eq_of_continuous hdim (hu.add hv)
    ((continuous_beppoLeviRep hdim hu).add (continuous_beppoLeviRep hdim hv)) ?_ x
  rw [map_add, toDistributionLM_eq_ofFun_beppoLeviRep hdim hu,
    toDistributionLM_eq_ofFun_beppoLeviRep hdim hv, ← Distribution.ofFun_add
      (locInt_of_cont (continuous_beppoLeviRep hdim hu))
      (locInt_of_cont (continuous_beppoLeviRep hdim hv))]

/-- Pointwise negation compatibility of `beppoLeviRep`. -/
theorem beppoLeviRep_neg {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (x : E) :
    beppoLeviRep hdim hu.neg x = -beppoLeviRep hdim hu x := by
  refine beppoLeviRep_eq_of_continuous hdim hu.neg (continuous_beppoLeviRep hdim hu).neg ?_ x
  rw [map_neg, toDistributionLM_eq_ofFun_beppoLeviRep hdim hu, ← Distribution.ofFun_neg]

/-- Pointwise subtraction compatibility of `beppoLeviRep`. -/
theorem beppoLeviRep_sub {u v : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) (x : E) :
    beppoLeviRep hdim (hu.sub hv) x = beppoLeviRep hdim hu x - beppoLeviRep hdim hv x := by
  refine beppoLeviRep_eq_of_continuous hdim (hu.sub hv)
    ((continuous_beppoLeviRep hdim hu).sub (continuous_beppoLeviRep hdim hv)) ?_ x
  rw [map_sub, toDistributionLM_eq_ofFun_beppoLeviRep hdim hu,
    toDistributionLM_eq_ofFun_beppoLeviRep hdim hv, sub_eq_add_neg, ← Distribution.ofFun_neg,
    ← Distribution.ofFun_add (locInt_of_cont (continuous_beppoLeviRep hdim hu))
      (locInt_of_cont (continuous_beppoLeviRep hdim hv).neg)]
  rfl

/-- Pointwise `ℂ`-homogeneity of `beppoLeviRep`. -/
theorem beppoLeviRep_smul (c : ℂ) {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (x : E) :
    beppoLeviRep hdim (hu.smul c) x = c * beppoLeviRep hdim hu x := by
  refine beppoLeviRep_eq_of_continuous hdim (hu.smul c)
    (continuous_const.mul (continuous_beppoLeviRep hdim hu)) ?_ x
  ext φ; rw [map_smul]
  change c • (TemperedDistribution.toDistributionLM u) φ =
    (Distribution.ofFun (⊤ : Opens E) (fun y ↦ c * beppoLeviRep hdim hu y) volume ⊤) φ
  have hc_cont : Continuous (fun y : E ↦ c * beppoLeviRep hdim hu y) :=
    continuous_const.mul (continuous_beppoLeviRep hdim hu)
  rw [toDistributionLM_eq_ofFun_beppoLeviRep hdim hu,
    Distribution.ofFun_apply (locInt_of_cont (continuous_beppoLeviRep hdim hu)),
    Distribution.ofFun_apply (locInt_of_cont hc_cont), ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Complex.real_smul]; ring)

end Representative

/-! ### 4. Real-Valued Refinement -/

section RealRepresentative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `u ∈ BL_2(E, ℂ)` is a real tempered distribution, `beppoLeviRep hdim hu` is purely real
everywhere (`im = 0`). -/
theorem beppoLeviRep_im_eq_zero_of_isRealDistr {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hreal : TauCeti.IsRealDistr u) (x : E) :
    (beppoLeviRep hdim hu x).im = 0 := by
  let χ : ContDiffBump x := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ_tg : (χ : E → ℝ).HasTemperateGrowth := χ.hasCompactSupport.hasTemperateGrowth χ.contDiff
  let F : E → ℂ := fun y ↦ (χ y : ℂ) * beppoLeviRep hdim hu y
  have hF_cont : Continuous F :=
    (Complex.continuous_ofReal.comp χ.continuous).mul (continuous_beppoLeviRep hdim hu)
  have hF_mem : MemLp F 2 (volume : Measure E) := hF_cont.memLp_of_hasCompactSupport
    ((χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)
  let FLp : Lp ℂ 2 (volume : Measure E) := hF_mem.toLp F
  have hmult : TemperedDistribution.smulLeftCLM ℂ (fun y : E ↦ (χ y : ℂ)) u =
      (FLp : 𝓢'(E, ℂ)) := by
    refine TemperedDistribution.toDistributionLM_injective ?_; ext φ
    rw [TemperedDistribution.toDistributionLM_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      ← TestFunction.toSchwartzCLM_smulLeftCLM hχ_tg φ,
      ← TemperedDistribution.toDistributionLM_apply, toDistributionLM_eq_ofFun_beppoLeviRep hdim hu,
      Distribution.ofFun_apply (locInt_of_cont (continuous_beppoLeviRep hdim hu)),
      TemperedDistribution.toDistributionLM_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hF_mem.coeFn_toLp.mono fun y hy ↦ ?_); dsimp only
    rw [hy, TestFunction.toSchwartzCLM_apply, TestFunction.smulLeftCLM_apply]
    simp only [F, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]; ring
  have him_ae : ∀ᵐ y ∂(volume : Measure E), (F y).im = 0 := by
    filter_upwards [(TauCeti.isRealDistr_toTemperedDistribution_iff FLp).1
      (hmult ▸ hreal.smulLeftCLM_ofReal hχ_tg), hF_mem.coeFn_toLp] with y hy hFlp
    rwa [← hFlp]
  have him_eq : (fun y : E ↦ (F y).im) = fun _ ↦ (0 : ℝ) :=
    ((Complex.continuous_im.comp hF_cont).ae_eq_iff_eq volume continuous_const).1 him_ae
  simpa [F, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)] using congrFun him_eq x

/-- The canonical real-valued continuous representative `(beppoLeviRep hdim hu x).re` for
real-valued distributions `u ∈ BL_2(E, ℂ)`. -/
def beppoLeviRealRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2) (hu : IsBeppoLevi 2 u)
    (x : E) : ℝ :=
  (beppoLeviRep hdim hu x).re

/-- Definitional equality for `MeasureTheory.beppoLeviRealRep`. -/
theorem beppoLeviRealRep_def {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2) (hu : IsBeppoLevi 2 u)
    (x : E) : beppoLeviRealRep hdim hu x = (beppoLeviRep hdim hu x).re := by rfl

/-- Continuity of the real representative `beppoLeviRealRep hdim hu`. -/
theorem continuous_beppoLeviRealRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) : Continuous (beppoLeviRealRep hdim hu) :=
  Complex.continuous_re.comp (continuous_beppoLeviRep hdim hu)

/-- For any real distribution `u ∈ BL_2(E, ℂ)`, coercing `beppoLeviRealRep hdim hu x` to `ℂ`
recovers `beppoLeviRep hdim hu x`. -/
theorem ofReal_beppoLeviRealRep {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hreal : TauCeti.IsRealDistr u) (x : E) :
    (beppoLeviRealRep hdim hu x : ℂ) = beppoLeviRep hdim hu x :=
  Complex.ext rfl (by simp [beppoLeviRep_im_eq_zero_of_isRealDistr hdim hu hreal x])

/-- Any continuous function `f : E → ℝ` representing `u` in `𝓓'((⊤ : Opens E), ℂ)` agrees
pointwise with `beppoLeviRealRep hdim hu`. -/
theorem beppoLeviRealRep_eq_of_continuous {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) {f : E → ℝ} (hf : Continuous f)
    (huf : TemperedDistribution.toDistributionLM u =
      Distribution.ofFun (⊤ : Opens E) (fun y ↦ (f y : ℂ)) volume ⊤) (x : E) :
    beppoLeviRealRep hdim hu x = f x := by
  simp [beppoLeviRealRep,
    beppoLeviRep_eq_of_continuous hdim hu (Complex.continuous_ofReal.comp hf) huf x]

/-- Pointwise subtraction compatibility of `beppoLeviRealRep`. -/
theorem beppoLeviRealRep_sub {u v : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) (x : E) :
    beppoLeviRealRep hdim (hu.sub hv) x =
      beppoLeviRealRep hdim hu x - beppoLeviRealRep hdim hv x := by
  simp [beppoLeviRealRep, beppoLeviRep_sub hdim hu hv x]

/-- Pointwise additivity of `beppoLeviRealRep`. -/
theorem beppoLeviRealRep_add {u v : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (hv : IsBeppoLevi 2 v) (x : E) :
    beppoLeviRealRep hdim (hu.add hv) x =
      beppoLeviRealRep hdim hu x + beppoLeviRealRep hdim hv x := by
  simp [beppoLeviRealRep, beppoLeviRep_add hdim hu hv x]

/-- Pointwise `ℝ`-homogeneity of `beppoLeviRealRep`. -/
theorem beppoLeviRealRep_smul (c : ℝ) {u : 𝓢'(E, ℂ)} (hdim : Module.finrank ℝ E = 2)
    (hu : IsBeppoLevi 2 u) (x : E) :
    beppoLeviRealRep hdim (hu.smul (c : ℂ)) x = c * beppoLeviRealRep hdim hu x := by
  simp [beppoLeviRealRep, beppoLeviRep_smul (c : ℂ) hdim hu x]

end RealRepresentative

end MeasureTheory

end
