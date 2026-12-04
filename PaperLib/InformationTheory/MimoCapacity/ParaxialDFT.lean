module

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Paraxial Phase-Modulated DFT Channels and Spatial Selectivity

Paraxial phase-modulated discrete Fourier transform (DFT) channel matrices
$$H_{m,n} = c \exp\!\bigl(i(\alpha m^2 + \beta m n + \gamma n^2)\bigr)$$
modelling line-of-sight MIMO arrays with quadratic wavefront curvature and linear spatial phase
progression, Rayleigh-spacing unitarity ($H H^* = \|c\|^2 N I_N$ at $\beta = \pm 2\pi / N$), flat
Gram eigenvalue spectra, exact waterfilling capacity $N \log_2(1 + \mathrm{snr}\,\|c\|^2)$,
eigenvalue and capacity scaling laws under complex scalar multiplication, strict uniqueness of the
equal-gain maximizer in the high-SNR regime $\mathrm{snr}\,\bar{g} \ge 4$, and strict spatial
selectivity showing that mismatched half-Rayleigh spacing $\beta_{\mathrm{mis}} = \pi / N$ incurs
strictly lower capacity than Rayleigh-spaced arrays for all $N \ge 2$.

## Main declarations

- Paraxial phase-modulated DFT matrix and Gram kernel:
  `InformationTheory.paraxialPhaseMatrix`, `InformationTheory.paraxialPhaseMatrix_def`,
  `InformationTheory.paraxialPhaseMatrix_apply`, `InformationTheory.paraxialPhaseMatrix_smul`,
  `InformationTheory.paraxialPhaseMatrix_mul_conjTranspose_apply`,
  `InformationTheory.sum_exp_I_mul_eq_zero`.
- Rayleigh-spacing unitarity and capacity:
  `InformationTheory.paraxialPhaseMatrix_mul_conjTranspose_eq_smul`,
  `InformationTheory.gramEigenvalues_paraxialPhaseMatrix`,
  `InformationTheory.trace_paraxialPhaseMatrix_mul_conjTranspose`,
  `InformationTheory.waterfillCapacity_const`,
  `InformationTheory.mimoWaterfillCapacity_paraxialPhaseMatrix`,
  `InformationTheory.mimoWaterfillCapacity_paraxialPhaseMatrix_eq_upperBound`.
- Rescaling laws, high-SNR equal-gain uniqueness, and spatial selectivity:
  `InformationTheory.gramEigenvalues_smul`, `InformationTheory.waterfillCapacity_smul`,
  `InformationTheory.mimoWaterfillCapacity_smul`,
  `InformationTheory.waterfillCapacity_le_of_sum_eq`,
  `InformationTheory.waterfillCapacity_eq_iff_of_high_snr`,
  `InformationTheory.mimoWaterfillCapacity_eq_iff_of_high_snr`,
  `InformationTheory.paraxialPhaseMatrix_mismatched_mul_conjTranspose_ne_zero`,
  `InformationTheory.not_forall_gramEigenvalues_paraxialPhaseMatrix_mismatched`,
  `InformationTheory.mimoWaterfillCapacity_paraxialPhaseMatrix_mismatched_lt`.

## References

- F. Bohagen, P. Orten, and G. E. Oien, *Design of optimal high-rank line-of-sight MIMO
  channels*, IEEE Transactions on Wireless Communications 6 (2007), no. 4, 1420–1425.
- I. E. Telatar, *Capacity of multi-antenna Gaussian channels*, European Transactions on
  Telecommunications 10 (1999), no. 6, 585–595.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace InformationTheory

/-! ### Section 1: Paraxial Phase-Modulated DFT Matrix and Orthogonality -/

section ParaxialMatrix

/-- Paraxial phase-modulated discrete Fourier transform (DFT) matrix of size `N × N` with complex
amplitude `c` and quadratic-bilinear phase parameters `(α, β, γ)`. -/
def paraxialPhaseMatrix (N : ℕ) (c : ℂ) (α β γ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (m n : Fin N) ↦
    c * Complex.exp
      (Complex.I * ((α * (m : ℝ) ^ 2 + β * (m : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ))

/-- Definitional unfolding of `paraxialPhaseMatrix`. -/
lemma paraxialPhaseMatrix_def (N : ℕ) (c : ℂ) (α β γ : ℝ) :
    paraxialPhaseMatrix N c α β γ =
      Matrix.of fun (m n : Fin N) ↦
        c * Complex.exp
          (Complex.I *
            ((α * (m : ℝ) ^ 2 + β * (m : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) :=
  rfl

/-- Pointwise entry evaluation of `paraxialPhaseMatrix`. -/
@[simp, grind =] theorem paraxialPhaseMatrix_apply (N : ℕ) (c : ℂ) (α β γ : ℝ) (m n : Fin N) :
    paraxialPhaseMatrix N c α β γ m n =
      c * Complex.exp
        (Complex.I *
          ((α * (m : ℝ) ^ 2 + β * (m : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) :=
  rfl

/-- Scaling the complex amplitude `c` by `s` scales `paraxialPhaseMatrix N c α β γ` by `s`. -/
theorem paraxialPhaseMatrix_smul (N : ℕ) (s c : ℂ) (α β γ : ℝ) :
    paraxialPhaseMatrix N (s * c) α β γ = s • paraxialPhaseMatrix N c α β γ := by
  ext m n
  simp [mul_assoc]

/-- Entry `(i, j)` of `H * Hᴴ` for `H = paraxialPhaseMatrix N c α β γ`, factoring out `‖c‖ ^ 2`
and the quadratic chirp `exp(i α (i² - j²))` from the finite Fourier kernel sum. -/
theorem paraxialPhaseMatrix_mul_conjTranspose_apply (N : ℕ) (c : ℂ) (α β γ : ℝ)
    (i j : Fin N) :
    (paraxialPhaseMatrix N c α β γ * (paraxialPhaseMatrix N c α β γ)ᴴ) i j =
      ((‖c‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) : ℝ) : ℂ)) *
        ∑ n : Fin N, Complex.exp (Complex.I * ((β * ((i : ℝ) - (j : ℝ)) * (n : ℝ) : ℝ) : ℂ)) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ n : Fin N,
      paraxialPhaseMatrix N c α β γ i n * (paraxialPhaseMatrix N c α β γ)ᴴ n j =
        ((‖c‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((α * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((β * ((i : ℝ) - (j : ℝ)) * (n : ℝ) : ℝ) : ℂ)) := by
    intro n
    rw [Matrix.conjTranspose_apply, paraxialPhaseMatrix_apply, paraxialPhaseMatrix_apply]
    simp only [star_mul, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hexp :
        Complex.exp
            (Complex.I *
              ((α * (i : ℝ) ^ 2 + β * (i : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-Complex.I *
              ((α * (j : ℝ) ^ 2 + β * (j : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((α * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I * ((β * ((i : ℝ) - (j : ℝ)) * (n : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      c * Complex.exp
            (Complex.I *
              ((α * (i : ℝ) ^ 2 + β * (i : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) *
          (Complex.exp
            (-Complex.I *
              ((α * (j : ℝ) ^ 2 + β * (j : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) *
            starRingEnd ℂ c)
        = (c * starRingEnd ℂ c) *
            (Complex.exp
              (Complex.I *
                ((α * (i : ℝ) ^ 2 + β * (i : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ)) *
            Complex.exp
              (-Complex.I *
                ((α * (j : ℝ) ^ 2 + β * (j : ℝ) * (n : ℝ) + γ * (n : ℝ) ^ 2 : ℝ) : ℂ))) := by
          ring
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((α * ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I * ((β * ((i : ℝ) - (j : ℝ)) * (n : ℝ) : ℝ) : ℂ)) := by
          rw [hc, hexp, ← mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Finite geometric root-of-unity orthogonality: for `N ≥ 1` and `θ : ℝ` satisfying
`Complex.exp (Complex.I * θ) ≠ 1` and `Complex.exp (Complex.I * (N * θ)) = 1`, the exponential
sum `∑ n : Fin N, Complex.exp (Complex.I * (n * θ))` vanishes. -/
theorem sum_exp_I_mul_eq_zero {N : ℕ} (_hN : 1 ≤ N) {θ : ℝ}
    (hθ1 : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1)
    (hθN : Complex.exp (Complex.I * (((N : ℝ) * θ : ℝ) : ℂ)) = 1) :
    ∑ n : Fin N, Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) = 0 := by
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hpow : ∀ n : ℕ, Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) = z ^ n := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow, Fin.sum_univ_eq_sum_range]
  have hgeom := geom_sum_mul z N
  have hzN : z ^ N = 1 := by rw [← hpow N, hθN]
  rw [hzN, sub_self, mul_eq_zero] at hgeom
  exact hgeom.resolve_right (sub_ne_zero.mpr hθ1)

end ParaxialMatrix

/-! ### Section 2: Rayleigh Spacing Unitarity, Flat Gram Spectrum, and Capacity -/

section RayleighSpacing

private lemma int_sub_eq_mul_imp_eq {N : ℕ} (a b : Fin N) (k : ℤ)
    (h : (a : ℤ) - (b : ℤ) = k * (N : ℤ)) : a = b := by
  have ha0 : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a.1
  have haN : (a : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr a.2
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b.1
  have hbN : (b : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr b.2
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hle : k * (N : ℤ) ≤ (-1) * (N : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg N)
    omega
  · simp only [zero_mul] at h
    exact Fin.ext (by omega)
  · have hle : (1 : ℤ) * (N : ℤ) ≤ k * (N : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg N)
    omega

/-- Rayleigh-spacing unitarity: for `N ≥ 1` and `β = ± 2π / N`, the paraxial phase-modulated
DFT matrix `H = paraxialPhaseMatrix N c α β γ` satisfies `H * Hᴴ = (‖c‖ ^ 2 * N) • 1`. -/
theorem paraxialPhaseMatrix_mul_conjTranspose_eq_smul {N : ℕ} (hN : 1 ≤ N) (c : ℂ)
    (α β γ : ℝ) (hβ : β = 2 * Real.pi / (N : ℝ) ∨ β = -(2 * Real.pi / (N : ℝ))) :
    paraxialPhaseMatrix N c α β γ * (paraxialPhaseMatrix N c α β γ)ᴴ =
      (((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) • 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [paraxialPhaseMatrix_mul_conjTranspose_apply]
    simp [mul_comm]
  · simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte, smul_zero]
    rw [paraxialPhaseMatrix_mul_conjTranspose_apply]
    set θ : ℝ := β * ((i : ℝ) - (j : ℝ))
    have hsum_eq :
        (∑ n : Fin N, Complex.exp (Complex.I * ((β * ((i : ℝ) - (j : ℝ)) * (n : ℝ) : ℝ) : ℂ))) =
          ∑ n : Fin N, Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      congr 3
      ring
    have hθN : Complex.exp (Complex.I * (((N : ℝ) * θ : ℝ) : ℂ)) = 1 := by
      rcases hβ with rfl | rfl
      · have harg :
            Complex.I *
              (((N : ℝ) * (2 * Real.pi / (N : ℝ) * ((i : ℝ) - (j : ℝ))) : ℝ) : ℂ) =
              (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      · have harg :
            Complex.I *
              (((N : ℝ) * (-(2 * Real.pi / (N : ℝ)) * ((i : ℝ) - (j : ℝ))) : ℝ) : ℂ) =
              (((j : ℤ) - (i : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hθ1 : Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have him : θ = (k : ℝ) * (2 * Real.pi) := by
        have h := congrArg Complex.im hk
        simpa [mul_comm] using h
      rcases hβ with rfl | rfl
      · have hreal : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) = ((k * (N : ℤ) : ℤ) : ℝ) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          have hmul : (2 * Real.pi / (N : ℝ)) * ((i : ℝ) - (j : ℝ)) = (k : ℝ) * (2 * Real.pi) :=
            him
          push_cast
          calc
            (i : ℝ) - (j : ℝ) = ((N : ℝ) / (2 * Real.pi)) *
                ((2 * Real.pi / (N : ℝ)) * ((i : ℝ) - (j : ℝ))) := by field_simp
            _ = ((N : ℝ) / (2 * Real.pi)) * ((k : ℝ) * (2 * Real.pi)) := by rw [hmul]
            _ = (k : ℝ) * (N : ℝ) := by field_simp
        exact hij (int_sub_eq_mul_imp_eq i j k (Int.cast_injective hreal))
      · have hreal : (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) = ((k * (N : ℤ) : ℤ) : ℝ) := by
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          have hmul : -(2 * Real.pi / (N : ℝ)) * ((i : ℝ) - (j : ℝ)) = (k : ℝ) * (2 * Real.pi) :=
            him
          push_cast
          calc
            (j : ℝ) - (i : ℝ) = ((N : ℝ) / (2 * Real.pi)) *
                (-(2 * Real.pi / (N : ℝ)) * ((i : ℝ) - (j : ℝ))) := by field_simp; ring
            _ = ((N : ℝ) / (2 * Real.pi)) * ((k : ℝ) * (2 * Real.pi)) := by rw [hmul]
            _ = (k : ℝ) * (N : ℝ) := by field_simp
        exact Ne.symm hij (int_sub_eq_mul_imp_eq j i k (Int.cast_injective hreal))
    rw [hsum_eq, sum_exp_I_mul_eq_zero hN hθ1 hθN, mul_zero]

/-- Flat Gram eigenvalue spectrum: for `N ≥ 1` and `β = ± 2π / N`, every Gram eigenvalue of
`paraxialPhaseMatrix N c α β γ` equals `‖c‖ ^ 2 * N`. -/
theorem gramEigenvalues_paraxialPhaseMatrix {N : ℕ} (hN : 1 ≤ N) (c : ℂ) (α β γ : ℝ)
    (hβ : β = 2 * Real.pi / (N : ℝ) ∨ β = -(2 * Real.pi / (N : ℝ))) (i : Fin N) :
    gramEigenvalues (paraxialPhaseMatrix N c α β γ) i = ‖c‖ ^ 2 * (N : ℝ) :=
  gramEigenvalues_eq_const_of_mul_conjTranspose_eq_smul
    (paraxialPhaseMatrix N c α β γ) (by positivity)
    (paraxialPhaseMatrix_mul_conjTranspose_eq_smul hN c α β γ hβ) i

/-- Total Frobenius trace identity: for all `N : ℕ`, `c : ℂ`, and arbitrary phase parameters
`(α, β, γ)`, `(H * Hᴴ).trace.re` equals `‖c‖ ^ 2 * N ^ 2`. -/
theorem trace_paraxialPhaseMatrix_mul_conjTranspose (N : ℕ) (c : ℂ) (α β γ : ℝ) :
    (paraxialPhaseMatrix N c α β γ * (paraxialPhaseMatrix N c α β γ)ᴴ).trace.re =
      ‖c‖ ^ 2 * (N : ℝ) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hdiag : ∀ i : Fin N,
      (paraxialPhaseMatrix N c α β γ * (paraxialPhaseMatrix N c α β γ)ᴴ) i i =
        ((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) := by
    intro i
    rw [paraxialPhaseMatrix_mul_conjTranspose_apply]
    simp [mul_comm]
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Waterfilling capacity of a constant channel gain profile `fun _ : Fin N ↦ a` (`N ≥ 1`,
`0 ≤ a`, `0 ≤ snr`) equals `N * log₂(1 + snr * a / N)`. -/
theorem waterfillCapacity_const {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a)
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    waterfillCapacity (fun _ : Fin N ↦ a) snr =
      (N : ℝ) * Real.logb 2 (1 + snr * a / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hsnr with rfl | hsnr_pos
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [waterfillCapacity_def, waterfillLevel_eq_zero_of_nonpos_gains (fun _ ↦ le_rfl) snr]
      simp
    · set ν : ℝ := snr / (N : ℝ) + a⁻¹
      have hpow : waterfillPower ν a = snr / (N : ℝ) := by
        simp only [waterfillPower_apply, ha_pos, ↓reduceIte, ν, add_sub_cancel_right]
        exact max_eq_left (div_pos hsnr_pos hN_pos).le
      have htot : waterfillTotalPower (fun _ : Fin N ↦ a) ν = snr := by
        rw [waterfillTotalPower_def]
        simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ snr hN_pos.ne'
      have hlev : waterfillLevel (fun _ : Fin N ↦ a) snr = ν :=
        waterfillLevel_unique _ hsnr_pos htot
      rw [waterfillCapacity_def, hlev]
      simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 2
      ring

/-- Exact MIMO waterfilling capacity of a Rayleigh-spaced paraxial DFT channel (`N ≥ 1`,
`β = ± 2π / N`, `c ≠ 0`, `0 ≤ snr`):
`mimoWaterfillCapacity (paraxialPhaseMatrix N c α β γ) snr = N * log₂(1 + snr * ‖c‖ ^ 2)`. -/
theorem mimoWaterfillCapacity_paraxialPhaseMatrix {N : ℕ} (hN : 1 ≤ N) (c : ℂ) (_hc : c ≠ 0)
    (α β γ : ℝ) (hβ : β = 2 * Real.pi / (N : ℝ) ∨ β = -(2 * Real.pi / (N : ℝ)))
    {snr : ℝ} (hsnr : 0 ≤ snr) :
    mimoWaterfillCapacity (paraxialPhaseMatrix N c α β γ) snr =
      (N : ℝ) * Real.logb 2 (1 + snr * ‖c‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mimoWaterfillCapacity_def]
  have hgram : gramEigenvalues (paraxialPhaseMatrix N c α β γ) =
      fun _ : Fin N ↦ ‖c‖ ^ 2 * (N : ℝ) :=
    funext (gramEigenvalues_paraxialPhaseMatrix hN c α β γ hβ)
  rw [hgram, waterfillCapacity_const hN (by positivity) hsnr]
  congr 2
  field_simp

/-- When `‖c‖ = 1` and `snr ≥ 4`, the Rayleigh-spaced paraxial DFT channel achieves the sharp
cardinality–power upper bound `mimoCapacityUpperBound N snr`. -/
theorem mimoWaterfillCapacity_paraxialPhaseMatrix_eq_upperBound {N : ℕ} (hN : 1 ≤ N) (c : ℂ)
    (hc : ‖c‖ = 1) (α β γ : ℝ)
    (hβ : β = 2 * Real.pi / (N : ℝ) ∨ β = -(2 * Real.pi / (N : ℝ)))
    {snr : ℝ} (hsnr : 4 ≤ snr) :
    mimoWaterfillCapacity (paraxialPhaseMatrix N c α β γ) snr =
      mimoCapacityUpperBound N snr := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  rw [mimoWaterfillCapacity_paraxialPhaseMatrix hN c hc0 α β γ hβ (by linarith), hc, one_pow,
    mul_one, mimoCapacityUpperBound_eq_of_high_snr hN hsnr]

end RayleighSpacing

/-! ### Section 3: Rescaling Laws, High-SNR Uniqueness, and Spatial Selectivity -/

section SpatialSelectivity

/-- Scaling a complex `N × N` channel matrix `H` by `s : ℂ` multiplies every Gram eigenvalue by
`‖s‖ ^ 2`. -/
theorem gramEigenvalues_smul {N : ℕ} (s : ℂ) (H : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    gramEigenvalues (s • H) i = ‖s‖ ^ 2 * gramEigenvalues H i := by
  let A : Matrix (Fin N) (Fin N) ℂ := H * Hᴴ
  let B : Matrix (Fin N) (Fin N) ℂ := (s • H) * (s • H)ᴴ
  let hA := (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian
  let hB := (Matrix.posSemidef_self_mul_conjTranspose (s • H)).isHermitian
  set c : ℝ := ‖s‖ ^ 2
  have hc_nonneg : 0 ≤ c := sq_nonneg ‖s‖
  have hB_eq : B = ((c : ℝ) : ℂ) • A := by
    simp only [B, A, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, c]
  have hspecB : B = Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ)
      hA.eigenvectorUnitary
      (Matrix.diagonal (fun k : Fin N ↦ ((c * hA.eigenvalues k : ℝ) : ℂ))) := by
    have hspecA : A = Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ)
        hA.eigenvectorUnitary (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
      hA.spectral_theorem
    rw [hB_eq, hspecA, ← map_smul]
    congr 1
    ext k l
    by_cases hkl : k = l <;> simp [hkl, mul_comm]
  have hcharB : B.charpoly =
      ∏ k : Fin N, (Polynomial.X - Polynomial.C ((c * hA.eigenvalues k : ℝ) : ℂ)) := by
    rw [hspecB, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul, Matrix.charpoly_diagonal]
  have hrootsB : B.charpoly.roots =
      Multiset.map (fun j ↦ ((c * hA.eigenvalues₀ j : ℝ) : ℂ)) Finset.univ.val := by
    rw [hcharB, Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have h1 :
        Multiset.map (fun k : Fin N ↦ ((c * hA.eigenvalues k : ℝ) : ℂ)) Finset.univ.val =
          Multiset.map (fun z : ℂ ↦ ((c : ℝ) : ℂ) * z)
            (Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun k _ ↦ ?_
      simp [Function.comp_def]
    rw [h1, ← hA.roots_charpoly_eq_eigenvalues, hA.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    simp [Function.comp_def]
  have hanti : Antitone (fun j ↦ c * hA.eigenvalues₀ j) :=
    fun j₁ j₂ hj ↦ mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hj) hc_nonneg
  have hsort :
      (B.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun j ↦ c * hA.eigenvalues₀ j) := by
    rw [hrootsB, Multiset.map_map, Fin.univ_val_map, Multiset.coe_sort]
    simp only [Function.comp_def]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  have heig0 : hB.eigenvalues₀ = fun j ↦ c * hA.eigenvalues₀ j :=
    List.ofFn_inj.mp (hB.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  rw [gramEigenvalues_apply, gramEigenvalues_apply]
  exact congrFun heig0 _

/-- Scaling all channel gains `g` by `a ≥ 0` is equivalent to scaling the SNR budget by `a`. -/
theorem waterfillCapacity_smul {N : ℕ} (g : Fin N → ℝ) {a : ℝ} (ha : 0 ≤ a) (snr : ℝ) :
    waterfillCapacity (fun i ↦ a * g i) snr = waterfillCapacity g (a * snr) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul]
    rw [waterfillCapacity_of_nonpos g le_rfl, waterfillCapacity_def,
      waterfillLevel_eq_zero_of_nonpos_gains (fun _ ↦ le_rfl) snr]
    simp
  · rcases le_or_gt snr 0 with hsnr | hsnr_pos
    · rw [waterfillCapacity_of_nonpos _ hsnr,
        waterfillCapacity_of_nonpos _ (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hsnr)]
    · by_cases hg : ∃ i, 0 < g i
      · have hasnr_pos : 0 < a * snr := mul_pos ha_pos hsnr_pos
        let μ : ℝ := waterfillLevel g (a * snr)
        have hμ_tot : waterfillTotalPower g μ = a * snr :=
          waterfillTotalPower_waterfillLevel g hg hasnr_pos
        have hpow_eq : ∀ i : Fin N,
            waterfillPower (a⁻¹ * μ) (a * g i) = a⁻¹ * waterfillPower μ (g i) := by
          intro i
          by_cases hgi : 0 < g i
          · have hagi : 0 < a * g i := mul_pos ha_pos hgi
            simp only [waterfillPower_apply, hagi, ↓reduceIte, hgi]
            rw [mul_inv, ← mul_sub, mul_max_of_nonneg _ _ (inv_pos.mpr ha_pos).le, mul_zero]
          · push Not at hgi
            rw [waterfillPower_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hgi),
              waterfillPower_eq_zero_of_nonpos hgi, mul_zero]
        have htot_eq : waterfillTotalPower (fun i ↦ a * g i) (a⁻¹ * μ) = snr := by
          rw [waterfillTotalPower_def]
          simp_rw [hpow_eq, ← Finset.mul_sum, ← waterfillTotalPower_def, hμ_tot,
            inv_mul_cancel_left₀ ha_pos.ne']
        have hlev_eq : waterfillLevel (fun i ↦ a * g i) snr = a⁻¹ * μ :=
          waterfillLevel_unique _ hsnr_pos htot_eq
        rw [waterfillCapacity_def, waterfillCapacity_def, hlev_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpow_eq i]
        congr 2
        dsimp only [μ]
        field_simp
      · push Not at hg
        have hag : ∀ i, a * g i ≤ 0 := fun i ↦ mul_nonpos_of_nonneg_of_nonpos ha_pos.le (hg i)
        rw [waterfillCapacity_def, waterfillCapacity_def,
          waterfillLevel_eq_zero_of_nonpos_gains hag snr,
          waterfillLevel_eq_zero_of_nonpos_gains hg (a * snr)]
        simp only [waterfillPower_of_nonpos_level le_rfl, zero_mul, add_zero, Real.logb_one]

/-- Scaling a complex `N × N` channel matrix `H` by `s : ℂ` is equivalent to scaling the SNR
budget by `‖s‖ ^ 2`. -/
theorem mimoWaterfillCapacity_smul {N : ℕ} (s : ℂ) (H : Matrix (Fin N) (Fin N) ℂ) (snr : ℝ) :
    mimoWaterfillCapacity (s • H) snr = mimoWaterfillCapacity H (‖s‖ ^ 2 * snr) := by
  rw [mimoWaterfillCapacity_def, mimoWaterfillCapacity_def]
  have hgram : gramEigenvalues (s • H) = fun i ↦ ‖s‖ ^ 2 * gramEigenvalues H i :=
    funext (gramEigenvalues_smul s H)
  rw [hgram, waterfillCapacity_smul (gramEigenvalues H) (sq_nonneg ‖s‖) snr]

private lemma mul_one_add_sq_eq (a b : ℝ) :
    (1 + a ^ 2) * (1 + b ^ 2) = (a * b - 1) ^ 2 + (a + b) ^ 2 := by ring

private lemma two_point_log_one_add_sq_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = a + b ∧
      Real.log (1 + a ^ 2) + Real.log (1 + b ^ 2) <
        Real.log (1 + u ^ 2) + Real.log (1 + v ^ 2) := by
  have ha1 : 0 < 1 + a ^ 2 := by positivity
  have hb1 : 0 < 1 + b ^ 2 := by positivity
  have hprod_lt : 4 * (a * b) < (a + b) ^ 2 := by
    have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    linarith
  have hab_pos : 0 < a * b := mul_pos ha hb
  by_cases hs : (a + b) ^ 2 ≤ 8
  · refine ⟨a + b, 0, (add_pos ha hb).le, le_rfl, add_zero _, ?_⟩
    have hu1 : 0 < 1 + (a + b) ^ 2 := by positivity
    have hv1 : 0 < 1 + (0 : ℝ) ^ 2 := by positivity
    rw [← Real.log_mul ha1.ne' hb1.ne', ← Real.log_mul hu1.ne' hv1.ne']
    refine Real.log_lt_log (mul_pos ha1 hb1) ?_
    rw [mul_one_add_sq_eq, mul_one_add_sq_eq, mul_zero, add_zero]
    have habs : |a * b - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : (a * b - 1) ^ 2 < 1 ^ 2 := sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith
  · push Not at hs
    let m : ℝ := (a + b) / 2
    have hm_nonneg : 0 ≤ m := div_nonneg (add_pos ha hb).le zero_le_two
    refine ⟨m, m, hm_nonneg, hm_nonneg, add_halves (a + b), ?_⟩
    have hm1 : 0 < 1 + m ^ 2 := by positivity
    rw [← Real.log_mul ha1.ne' hb1.ne', ← Real.log_mul hm1.ne' hm1.ne']
    refine Real.log_lt_log (mul_pos ha1 hb1) ?_
    rw [mul_one_add_sq_eq, mul_one_add_sq_eq, add_halves (a + b),
      show m * m = (a + b) ^ 2 / 4 by ring]
    have habs : |a * b - 1| < (a + b) ^ 2 / 4 - 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq_lt : (a * b - 1) ^ 2 < ((a + b) ^ 2 / 4 - 1) ^ 2 :=
      sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith

private lemma sum_two_coord_update {N : ℕ} (y : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j)
    (u v : ℝ) (f : ℝ → ℝ) :
    let y' : Fin N → ℝ := fun k ↦ if k = i then u else if k = j then v else y k
    ∑ k : Fin N, f (y' k) =
      f u + f v + ∑ k ∈ (Finset.univ.erase i).erase j, f (y k) := by
  intro y'
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f (y' k)) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ f (y' k)) hj_mem]
  have hy'i : y' i = u := by simp [y']
  have hy'j : y' j = v := by simp [y', hij.symm]
  rw [hy'i, hy'j, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  simp [y', hki, hkj]

private lemma coord_update_self {N : ℕ} (y : Fin N → ℝ) (i j : Fin N) :
    (fun k ↦ if k = i then y i else if k = j then y j else y k) = y := by
  ext k; split_ifs with h1 h2
  · exact h1.symm ▸ rfl
  · exact h2.symm ▸ rfl
  · rfl

private lemma hasDerivAt_log_sub_two_mul_div (u : ℝ) (hu : 0 < 1 + u) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - 2 * x / (1 + x))
      ((u - 1) / (1 + u) ^ 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) (0 + 1) u :=
    (hasDerivAt_const u 1).add (hasDerivAt_id u)
  have hdiv : HasDerivAt (fun x : ℝ ↦ 2 * x / (1 + x))
      ((2 * 1 * (1 + u) - 2 * u * (0 + 1)) / (1 + u) ^ 2) u :=
    ((hasDerivAt_id u).const_mul 2).div h1 hu.ne'
  refine ((h1.log hu.ne').sub hdiv).congr_deriv ?_
  field_simp; ring

private lemma log_sub_two_mul_div_pos_of_four_lt {u : ℝ} (hu : 4 < u) :
    0 < Real.log (1 + u) - 2 * u / (1 + u) := by
  let h : ℝ → ℝ := fun x ↦ Real.log (1 + x) - 2 * x / (1 + x)
  have hexp : Real.exp 8 ≤ (5 : ℝ) ^ 5 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 8
        ≤ (30 / 11 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 8
      _ ≤ (5 : ℝ) ^ 5 := by norm_num
  have hlog5 : (8 : ℝ) / 5 ≤ Real.log 5 := by
    have hlog := Real.log_le_log (Real.exp_pos 8) hexp
    rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith
  have hh4 : 0 ≤ h 4 := by dsimp only [h]; norm_num; linarith
  have hcont : ContinuousOn h (Set.Icc 4 u) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ by linarith [(Set.mem_Icc.mp hx).1]
    · exact ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
        (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ by linarith [(Set.mem_Icc.mp hx).1]
  have hderiv : ∀ x ∈ Set.Ioo 4 u, HasDerivAt h ((x - 1) / (1 + x) ^ 2) x :=
    fun x hx ↦ hasDerivAt_log_sub_two_mul_div x (by linarith [(Set.mem_Ioo.mp hx).1])
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope h (fun x ↦ (x - 1) / (1 + x) ^ 2) hu hcont hderiv
  have hslope_pos : 0 < (h u - h 4) / (u - 4) := by
    rw [← hslope]
    exact div_pos (by linarith [(Set.mem_Ioo.mp hc).1])
      (sq_pos_of_pos (by linarith [(Set.mem_Ioo.mp hc).1]))
  have hu4 : 0 < u - 4 := sub_pos.mpr hu
  have hlt : h 4 < h u := sub_pos.mp ((div_pos_iff_of_pos_right hu4).mp hslope_pos)
  exact hh4.trans_lt hlt

private lemma branch_lt_full_of_high_snr {N ρ : ℕ} (hρ1 : 1 ≤ ρ) (hρN : ρ < N)
    {snr : ℝ} (hsnr : 4 ≤ snr) :
    (ρ : ℝ) * Real.log (1 + snr * (N : ℝ) ^ 2 / (ρ : ℝ) ^ 2) <
      (N : ℝ) * Real.log (1 + snr) := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hρ1.trans hρN.le)
  have hρN_real : (ρ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hρN
  let A : ℝ := snr * (N : ℝ) ^ 2
  let f : ℝ → ℝ := fun r ↦ r * Real.log (1 + A * (r ^ 2)⁻¹)
  have hf_cont : ContinuousOn f (Set.Icc (ρ : ℝ) (N : ℝ)) := by
    refine ContinuousOn.mul continuousOn_id (ContinuousOn.log ?_ fun r hr ↦ ?_)
    · exact ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const
        (ContinuousOn.inv₀ (continuousOn_pow 2) fun r hr ↦
          pow_ne_zero 2 (hρ_pos.trans_le (Set.mem_Icc.mp hr).1).ne'))
    · have hr_pos : 0 < r := hρ_pos.trans_le (Set.mem_Icc.mp hr).1
      have hpos : 0 < 1 + A * (r ^ 2)⁻¹ := by positivity
      exact hpos.ne'
  have hf_deriv : ∀ r ∈ Set.Ioo (ρ : ℝ) (N : ℝ),
      HasDerivAt f (Real.log (1 + A / r ^ 2) - 2 * (A / r ^ 2) / (1 + A / r ^ 2)) r := by
    intro r hr
    have hr_pos : 0 < r := hρ_pos.trans (Set.mem_Ioo.mp hr).1
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + A * (x ^ 2)⁻¹)
        (0 + A * (-(2 * r ^ 1) / (r ^ 2) ^ 2)) r :=
      (hasDerivAt_const r 1).add (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_pos.ne')).const_mul A)
    have harg_pos : 0 < 1 + A * (r ^ 2)⁻¹ := by positivity
    refine ((hasDerivAt_id r).mul (h1.log harg_pos.ne')).congr_deriv ?_
    have harg_div_pos : 0 < 1 + A / r ^ 2 := by positivity
    simp only [id_eq]; rw [div_eq_mul_inv]; field_simp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
    (fun r ↦ Real.log (1 + A / r ^ 2) - 2 * (A / r ^ 2) / (1 + A / r ^ 2))
    hρN_real hf_cont hf_deriv
  have hc_pos : 0 < c := hρ_pos.trans (Set.mem_Ioo.mp hc).1
  have hc_lt : c < (N : ℝ) := (Set.mem_Ioo.mp hc).2
  have hu_gt : 4 < A / c ^ 2 := by
    have hsq_lt : c ^ 2 < (N : ℝ) ^ 2 := sq_lt_sq' (by linarith) hc_lt
    have hsnr_pos : 0 < snr := by linarith
    calc
      (4 : ℝ) ≤ snr := hsnr
      _ = A / (N : ℝ) ^ 2 := by simp only [A]; field_simp
      _ < A / c ^ 2 :=
        div_lt_div_of_pos_left (mul_pos hsnr_pos (sq_pos_of_pos hN_pos))
          (sq_pos_of_pos hc_pos) hsq_lt
  have hslope_pos : 0 < (f (N : ℝ) - f (ρ : ℝ)) / ((N : ℝ) - (ρ : ℝ)) := by
    rw [← hslope]
    exact log_sub_two_mul_div_pos_of_four_lt hu_gt
  have hf_lt : f (ρ : ℝ) < f (N : ℝ) :=
    sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hρN_real)).mp hslope_pos)
  have hfρ : f (ρ : ℝ) = (ρ : ℝ) * Real.log (1 + snr * (N : ℝ) ^ 2 / (ρ : ℝ) ^ 2) := by
    simp only [f, A]; congr 2
  have hfN : f (N : ℝ) = (N : ℝ) * Real.log (1 + snr) := by
    simp only [f, A]; congr 2; field_simp
  rwa [hfρ, hfN] at hf_lt

private lemma sum_log_one_add_sq_le_of_sum_le {N : ℕ} (hN : 1 ≤ N) {z : Fin N → ℝ}
    (hz : ∀ i, 0 ≤ z i) {snr : ℝ} (hsnr : 4 ≤ snr)
    (hz_sum : ∑ i : Fin N, z i ≤ (N : ℝ) * Real.sqrt snr) :
    ∑ i : Fin N, Real.log (1 + z i ^ 2) ≤ (N : ℝ) * Real.log (1 + snr) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsnr_pos : 0 < snr := by linarith
  by_cases hpos : 0 < ∑ i : Fin N, z i
  · obtain ⟨ρ, hρ_mem, hbranch⟩ := sum_log_one_add_sq_le_branch hN hz hpos
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hρ_mem).1
    have hsq_le : (∑ i : Fin N, z i) ^ 2 ≤ snr * (N : ℝ) ^ 2 := by
      have hsum_nonneg : 0 ≤ ∑ i : Fin N, z i := Finset.sum_nonneg fun i _ ↦ hz i
      have h1 := sq_le_sq' (by linarith) hz_sum
      have h2 : ((N : ℝ) * Real.sqrt snr) ^ 2 = snr * (N : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsnr_pos.le, mul_comm]
      linarith
    have harg_le : 1 + (∑ i : Fin N, z i) ^ 2 / (ρ : ℝ) ^ 2 ≤
        1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)) := by
      rw [show (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ)) =
        snr * (N : ℝ) ^ 2 / (ρ : ℝ) ^ 2 by ring]
      exact add_le_add_right (div_le_div_of_nonneg_right hsq_le (sq_nonneg _)) 1
    have hlog_le : (ρ : ℝ) * Real.log (1 + (∑ i : Fin N, z i) ^ 2 / (ρ : ℝ) ^ 2) ≤
        (ρ : ℝ) * Real.log (1 + (snr / (ρ : ℝ)) * ((N : ℝ) ^ 2 / (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) harg_le) hρ_pos.le
    have hcap_le :
        (∑ i : Fin N, Real.log (1 + z i ^ 2)) / Real.log 2 ≤ mimoCapacityBranch N ρ snr := by
      rw [mimoCapacityBranch_def, Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hbranch.trans hlog_le) (Real.log_pos one_lt_two).le
    have hub : mimoCapacityBranch N ρ snr ≤ (N : ℝ) * Real.logb 2 (1 + snr) := by
      rw [← mimoCapacityUpperBound_eq_of_high_snr hN hsnr, mimoCapacityUpperBound_def]
      split_ifs
      exact Finset.le_sup' (fun r ↦ mimoCapacityBranch N r snr) hρ_mem
    have hdiv_le :
        (∑ i : Fin N, Real.log (1 + z i ^ 2)) / Real.log 2 ≤
          ((N : ℝ) * Real.log (1 + snr)) / Real.log 2 := by
      rw [mul_div_assoc, ← Real.logb]
      exact hcap_le.trans hub
    exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mp hdiv_le
  · have hsum0 : ∑ i : Fin N, z i = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun i _ ↦ hz i)
    have hz0 : ∀ i : Fin N, z i = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hz j).mp hsum0 i (Finset.mem_univ i)
    have hzero : ∑ i : Fin N, Real.log (1 + z i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hz0 i]; simp
    rw [hzero]
    exact mul_nonneg hN_pos.le (Real.log_nonneg (by linarith))

private lemma sum_log_one_add_sq_eq_iff_of_high_snr {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ}
    (hx : ∀ i, 0 ≤ x i) {snr : ℝ} (hsnr : 4 ≤ snr)
    (hx_sum : ∑ i : Fin N, x i ≤ (N : ℝ) * Real.sqrt snr)
    (hlog : ∑ i : Fin N, Real.log (1 + x i ^ 2) = (N : ℝ) * Real.log (1 + snr)) :
    ∀ i : Fin N, x i = Real.sqrt snr := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsnr_pos : 0 < snr := by linarith
  have hx_eq : ∀ i j : Fin N, 0 < x i → 0 < x j → x i = x j := by
    intro i j hxi hxj
    by_contra hij_val
    have hij : i ≠ j := fun h ↦ hij_val (h ▸ rfl)
    obtain ⟨u, v, hu, hv, huv, hlog_lt⟩ := two_point_log_one_add_sq_lt hxi hxj hij_val
    let x' : Fin N → ℝ := fun k ↦ if k = i then u else if k = j then v else x k
    have hx'1 : ∀ k, 0 ≤ x' k := fun k ↦ by
      by_cases hki : k = i
      · simp [x', hki, hu]
      · by_cases hkj : k = j
        · subst hkj; simp [x', hij.symm, hv]
        · simp [x', hki, hkj, hx k]
    have hx'2 : ∑ k : Fin N, x' k = ∑ k : Fin N, x k := by
      have h1 := sum_two_coord_update x hij u v id
      have h2 := sum_two_coord_update x hij (x i) (x j) id
      simp only [id_eq, coord_update_self] at h1 h2
      linarith [huv]
    have hFx_lt : ∑ k : Fin N, Real.log (1 + x k ^ 2) <
        ∑ k : Fin N, Real.log (1 + x' k ^ 2) := by
      have h1 := sum_two_coord_update x hij u v (fun t ↦ Real.log (1 + t ^ 2))
      have h2 := sum_two_coord_update x hij (x i) (x j) (fun t ↦ Real.log (1 + t ^ 2))
      rw [coord_update_self] at h2
      linarith [hlog_lt]
    have hle := sum_log_one_add_sq_le_of_sum_le hN hx'1 hsnr (hx'2.le.trans hx_sum)
    linarith
  let A : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < x i)
  have hA_ne : A.Nonempty := by
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hx0 : ∀ i : Fin N, x i = 0 := fun i ↦ le_antisymm (not_lt.mp fun hpos ↦ by
      have hmem : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hA_empty] at hmem
      exact Finset.notMem_empty i hmem) (hx i)
    have hsum0 : ∑ i : Fin N, Real.log (1 + x i ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hx0 i]; simp
    have hrhs_pos : 0 < (N : ℝ) * Real.log (1 + snr) :=
      mul_pos hN_pos (Real.log_pos (by linarith))
    linarith
  obtain ⟨i₀, hi₀⟩ := hA_ne
  set c : ℝ := x i₀
  have hc_pos : 0 < c := (Finset.mem_filter.mp hi₀).2
  have hx_val : ∀ i : Fin N, x i = if i ∈ A then c else 0 := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact hx_eq i i₀ (Finset.mem_filter.mp hi).2 hc_pos
    · simp only [hi, ↓reduceIte]
      exact le_antisymm (not_lt.mp fun hpos ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (hx i)
  have hρ1 : 1 ≤ A.card := Finset.Nonempty.card_pos ⟨i₀, hi₀⟩
  have hρN : A.card ≤ N := (A.card_le_univ).trans_eq (Fintype.card_fin N)
  have hρ_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hρ1
  have hsum_eq : ∑ i : Fin N, x i = (A.card : ℝ) * c := by
    simp_rw [hx_val, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hlog_A :
      ∑ i : Fin N, Real.log (1 + x i ^ 2) = (A.card : ℝ) * Real.log (1 + c ^ 2) := by
    simp_rw [hx_val]
    have hterm : ∀ i : Fin N,
        Real.log (1 + (if i ∈ A then c else 0) ^ 2) =
          if i ∈ A then Real.log (1 + c ^ 2) else 0 := fun i ↦ by split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : A.card = N := by
    by_contra hne
    have hlt : A.card < N := lt_of_le_of_ne hρN hne
    have hc_sq_le : c ^ 2 ≤ snr * (N : ℝ) ^ 2 / (A.card : ℝ) ^ 2 := by
      have hc_le : c ≤ (N : ℝ) * Real.sqrt snr / (A.card : ℝ) :=
        (le_div_iff₀ hρ_pos).mpr (by rw [mul_comm]; exact hsum_eq ▸ hx_sum)
      have hsq := sq_le_sq' (by linarith) hc_le
      have hrhs_eq : ((N : ℝ) * Real.sqrt snr / (A.card : ℝ)) ^ 2 =
          snr * (N : ℝ) ^ 2 / (A.card : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hsnr_pos.le, mul_comm snr]
      linarith
    have hle_branch :
        (A.card : ℝ) * Real.log (1 + c ^ 2) ≤
          (A.card : ℝ) * Real.log (1 + snr * (N : ℝ) ^ 2 / (A.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (add_le_add_right hc_sq_le 1)) hρ_pos.le
    have hlt_full := branch_lt_full_of_high_snr hρ1 hlt hsnr
    linarith
  have hA_univ : A = Finset.univ :=
    Finset.eq_univ_of_card A (hcard_eq.trans (Fintype.card_fin N).symm)
  have hx_const : ∀ i : Fin N, x i = c := fun i ↦ by
    simp only [hx_val i, hA_univ, Finset.mem_univ, ↓reduceIte]
  have hlog_c : Real.log (1 + c ^ 2) = Real.log (1 + snr) := by
    have h1 : (N : ℝ) * Real.log (1 + c ^ 2) = (N : ℝ) * Real.log (1 + snr) := by
      rw [hlog_A, hcard_eq] at hlog
      exact hlog
    exact mul_left_cancel₀ hN_pos.ne' h1
  have hc_sq : c ^ 2 = snr := by
    have h1c : 1 + c ^ 2 = 1 + snr :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog_c
    linarith
  have hc_eq : c = Real.sqrt snr := by
    rw [← hc_sq, Real.sqrt_sq hc_pos.le]
  intro i
  rw [hx_const i, hc_eq]

/-- High-SNR upper bound for arbitrary nonnegative gain profiles `g : Fin N → ℝ` with
`∑ i, g i = S > 0` and `4 ≤ snr * (S / N ^ 2)`:
`waterfillCapacity g snr ≤ N * log₂(1 + snr * S / N ^ 2)`. -/
theorem waterfillCapacity_le_of_sum_eq {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ}
    (hg : ∀ i, 0 ≤ g i) {S : ℝ} (hS : 0 < S) (hg_sum : ∑ i : Fin N, g i = S)
    {snr : ℝ} (hsnr : 4 ≤ snr * (S / (N : ℝ) ^ 2)) :
    waterfillCapacity g snr ≤ (N : ℝ) * Real.logb 2 (1 + snr * S / (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ) ^ 2 / S
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos hN_pos) hS
  set snr' : ℝ := snr * (S / (N : ℝ) ^ 2)
  have hsnr'_nonneg : 0 ≤ snr' := by linarith
  have hasnr' : a * snr' = snr := by
    simp only [a, snr']
    field_simp
  let g' : Fin N → ℝ := fun i ↦ a * g i
  have hg' : ∀ i, 0 ≤ g' i := fun i ↦ mul_nonneg ha_pos.le (hg i)
  have hg'_sum : ∑ i : Fin N, g' i ≤ (N : ℝ) ^ 2 := by
    have heq : ∑ i : Fin N, g' i = (N : ℝ) ^ 2 := by
      simp only [g', ← Finset.mul_sum, hg_sum, a]
      exact div_mul_cancel₀ ((N : ℝ) ^ 2) hS.ne'
    exact heq.le
  calc
    waterfillCapacity g snr
      = waterfillCapacity g' snr' := by
          rw [waterfillCapacity_smul g ha_pos.le snr', hasnr']
    _ ≤ mimoCapacityUpperBound N snr' :=
          waterfillCapacity_le_upperBound hN hg' hg'_sum hsnr'_nonneg
    _ = (N : ℝ) * Real.logb 2 (1 + snr') :=
          mimoCapacityUpperBound_eq_of_high_snr hN hsnr
    _ = (N : ℝ) * Real.logb 2 (1 + snr * S / (N : ℝ) ^ 2) := by
          simp only [snr', mul_div_assoc]

/-- Strict uniqueness of the equal-gain maximizer in the high-SNR regime: for `N ≥ 1`,
`∀ i, 0 ≤ g i`, `∑ i, g i = S` with `S > 0`, and `4 ≤ snr * (S / N ^ 2)`,
`waterfillCapacity g snr = N * log₂(1 + snr * S / N ^ 2)` if and only if
`∀ i, g i = S / N`. -/
theorem waterfillCapacity_eq_iff_of_high_snr {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ}
    (hg : ∀ i, 0 ≤ g i) {S : ℝ} (hS : 0 < S) (hg_sum : ∑ i : Fin N, g i = S)
    {snr : ℝ} (hsnr : 4 ≤ snr * (S / (N : ℝ) ^ 2)) :
    waterfillCapacity g snr = (N : ℝ) * Real.logb 2 (1 + snr * S / (N : ℝ) ^ 2) ↔
      ∀ i : Fin N, g i = S / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set a : ℝ := (N : ℝ) ^ 2 / S
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos hN_pos) hS
  set snr' : ℝ := snr * (S / (N : ℝ) ^ 2)
  have hsnr'_pos : 0 < snr' := by linarith
  have hasnr' : a * snr' = snr := by
    simp only [a, snr']
    field_simp
  let g' : Fin N → ℝ := fun i ↦ a * g i
  have hg' : ∀ i, 0 ≤ g' i := fun i ↦ mul_nonneg ha_pos.le (hg i)
  have hg'_sum : ∑ i : Fin N, g' i = (N : ℝ) ^ 2 := by
    simp only [g', ← Finset.mul_sum, hg_sum, a]
    exact div_mul_cancel₀ ((N : ℝ) ^ 2) hS.ne'
  have hcap_eq : waterfillCapacity g snr = waterfillCapacity g' snr' := by
    rw [waterfillCapacity_smul g ha_pos.le snr', hasnr']
  constructor
  · intro hcap
    rw [hcap_eq] at hcap
    have hg'_pos : ∃ i, 0 < g' i := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ i : Fin N, g' i = 0 :=
        le_antisymm (Finset.sum_nonpos fun i _ ↦ hnone i) (Finset.sum_nonneg fun i _ ↦ hg' i)
      have hNsq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
      linarith
    set ν : ℝ := waterfillLevel g' snr'
    let p : Fin N → ℝ := fun i ↦ waterfillPower ν (g' i)
    have hp : ∀ i, 0 ≤ p i := fun i ↦ waterfillPower_nonneg ν (g' i)
    have hp_sum : ∑ i : Fin N, p i = snr' :=
      waterfillTotalPower_waterfillLevel g' hg'_pos hsnr'_pos
    let x : Fin N → ℝ := fun i ↦ Real.sqrt (p i * g' i)
    have hx : ∀ i, 0 ≤ x i := fun i ↦ Real.sqrt_nonneg _
    have hx_sq : ∀ i, x i ^ 2 = p i * g' i := fun i ↦ Real.sq_sqrt (mul_nonneg (hp i) (hg' i))
    have hx_sum : ∑ i : Fin N, x i ≤ (N : ℝ) * Real.sqrt snr' := by
      have hcs : (∑ i : Fin N, x i) ^ 2 ≤ (∑ i : Fin N, p i) * (∑ i : Fin N, g' i) := by
        have hprod : (∑ i : Fin N, x i) ^ 2 =
            (∑ i : Fin N, Real.sqrt (p i) * Real.sqrt (g' i)) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ Real.sqrt_mul (hp i) (g' i)
        rw [hprod]
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i ↦ Real.sqrt (p i)) (fun i ↦ Real.sqrt (g' i))
        have hp_sq : ∑ i : Fin N, Real.sqrt (p i) ^ 2 = ∑ i : Fin N, p i :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hp i)
        have hg_sq : ∑ i : Fin N, Real.sqrt (g' i) ^ 2 = ∑ i : Fin N, g' i :=
          Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hg' i)
        rwa [hp_sq, hg_sq] at hcs'
      rw [hp_sum, hg'_sum] at hcs
      have hrhs : snr' * (N : ℝ) ^ 2 = ((N : ℝ) * Real.sqrt snr') ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsnr'_pos.le, mul_comm]
      rw [hrhs] at hcs
      exact le_of_sq_le_sq hcs (mul_nonneg hN_pos.le (Real.sqrt_nonneg snr'))
    have hlog_eq : ∑ i : Fin N, Real.log (1 + x i ^ 2) = (N : ℝ) * Real.log (1 + snr') := by
      rw [waterfillCapacity_def] at hcap
      have hx_sq' : ∀ i : Fin N,
          waterfillPower (waterfillLevel g' snr') (g' i) * g' i = x i ^ 2 :=
        fun i ↦ (hx_sq i).symm
      simp_rw [hx_sq', Real.logb, ← Finset.sum_div] at hcap
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hcap' : (∑ i : Fin N, Real.log (1 + x i ^ 2)) / Real.log 2 =
          ((N : ℝ) * Real.log (1 + snr')) / Real.log 2 := by
        rw [mul_div_assoc]
        convert hcap using 3
        simp only [snr', mul_div_assoc]
      exact (div_left_inj₀ hlog2).mp hcap'
    have hx_eq : ∀ i : Fin N, x i = Real.sqrt snr' :=
      sum_log_one_add_sq_eq_iff_of_high_snr hN hx hsnr hx_sum hlog_eq
    have hprod_eq : ∀ i : Fin N, p i * g' i = snr' := fun i ↦ by
      rw [← hx_sq i, hx_eq i, Real.sq_sqrt hsnr'_pos.le]
    have hg'_val : ∀ i : Fin N, g' i = (snr' + 1) / ν := by
      intro i
      have hpos_prod : 0 < p i * g' i := (hprod_eq i).symm ▸ hsnr'_pos
      have hpi_pos : 0 < p i := pos_of_mul_pos_left hpos_prod (hg' i)
      have hgi_pos : 0 < g' i := pos_of_mul_pos_right hpos_prod (hp i)
      obtain ⟨_, hinv_lt⟩ := waterfillPower_pos_iff.mp hpi_pos
      have hpi_eq : p i = ν - (g' i)⁻¹ := by
        simp only [p, waterfillPower_apply, hgi_pos, ↓reduceIte,
          max_eq_left (sub_pos.mpr hinv_lt).le]
      have hmul : ν * g' i = snr' + 1 := by
        have h1 : (ν - (g' i)⁻¹) * g' i = snr' := hpi_eq ▸ hprod_eq i
        rw [sub_mul, inv_mul_cancel₀ hgi_pos.ne'] at h1
        linarith
      have hν_ne : ν ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        linarith
      exact eq_div_of_mul_eq hν_ne (mul_comm ν (g' i) ▸ hmul)
    have hsum_val : (N : ℝ) * ((snr' + 1) / ν) = (N : ℝ) ^ 2 := by
      have h1 : ∑ i : Fin N, g' i = (N : ℝ) * ((snr' + 1) / ν) := by
        simp_rw [hg'_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact h1.symm.trans hg'_sum
    have hval_N : (snr' + 1) / ν = (N : ℝ) := by
      apply mul_left_cancel₀ hN_pos.ne'
      rw [hsum_val, sq]
    intro i
    have hgi' : g' i = (N : ℝ) := (hg'_val i).trans hval_N
    have hmul : ((N : ℝ) ^ 2 / S) * g i = (N : ℝ) := hgi'
    calc
      g i = (S / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / S) * g i) := by field_simp
      _ = (S / (N : ℝ) ^ 2) * (N : ℝ) := by rw [hmul]
      _ = S / (N : ℝ) := by field_simp
  · intro hg_const
    have hg'_const : g' = fun _ : Fin N ↦ (N : ℝ) := by
      funext i
      change a * g i = (N : ℝ)
      rw [hg_const i]
      simp only [a]
      field_simp
    rw [hcap_eq, hg'_const, waterfillCapacity_const hN hN_pos.le hsnr'_pos.le]
    congr 2
    simp only [snr']
    field_simp

/-- High-SNR equality characterization for complex `N × N` MIMO channels: if `N ≥ 1`,
`(H * Hᴴ).trace.re = S > 0`, and `4 ≤ snr * (S / N ^ 2)`, then
`mimoWaterfillCapacity H snr = N * log₂(1 + snr * S / N ^ 2)` if and only if
`∀ i, gramEigenvalues H i = S / N`. -/
theorem mimoWaterfillCapacity_eq_iff_of_high_snr {N : ℕ} (hN : 1 ≤ N)
    (H : Matrix (Fin N) (Fin N) ℂ) {S : ℝ} (hS : 0 < S)
    (hH : (H * Hᴴ).trace.re = S) {snr : ℝ} (hsnr : 4 ≤ snr * (S / (N : ℝ) ^ 2)) :
    mimoWaterfillCapacity H snr = (N : ℝ) * Real.logb 2 (1 + snr * S / (N : ℝ) ^ 2) ↔
      ∀ i : Fin N, gramEigenvalues H i = S / (N : ℝ) := by
  rw [mimoWaterfillCapacity_def]
  exact waterfillCapacity_eq_iff_of_high_snr hN (gramEigenvalues_nonneg H) hS
    ((sum_gramEigenvalues_eq_trace H).trans hH) hsnr

/-- Mismatched half-Rayleigh spacing `β_mis = π / N` (`N ≥ 2`, `c ≠ 0`) produces a nonzero
off-diagonal `(0, 1)` entry in `H_mis * H_misᴴ`. -/
theorem paraxialPhaseMatrix_mismatched_mul_conjTranspose_ne_zero {N : ℕ} (hN : 2 ≤ N)
    (c : ℂ) (hc : c ≠ 0) (α γ : ℝ) :
    (paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ *
      (paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ)ᴴ)
        ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [paraxialPhaseMatrix_mul_conjTranspose_apply]
  have hc_ne : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hexp_ne :
      Complex.exp
          (Complex.I *
            ((α * (((⟨0, by omega⟩ : Fin N) : ℝ) ^ 2 -
              ((⟨1, by omega⟩ : Fin N) : ℝ) ^ 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hsum_ne :
      (∑ n : Fin N,
        Complex.exp
          (Complex.I *
            (((Real.pi / (N : ℝ)) * (((⟨0, by omega⟩ : Fin N) : ℝ) -
              ((⟨1, by omega⟩ : Fin N) : ℝ)) * (n : ℝ) : ℝ) : ℂ))) ≠ 0 := by
    intro hzero
    have him := congrArg Complex.im hzero
    have him_eq :
        (∑ n : Fin N,
          Complex.exp
            (Complex.I *
              (((Real.pi / (N : ℝ)) * (((⟨0, by omega⟩ : Fin N) : ℝ) -
                ((⟨1, by omega⟩ : Fin N) : ℝ)) * (n : ℝ) : ℝ) : ℂ))).im =
          -∑ n : Fin N, Real.sin ((n : ℝ) * Real.pi / (N : ℝ)) := by
      rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have harg :
          Complex.I *
              (((Real.pi / (N : ℝ)) * (((⟨0, by omega⟩ : Fin N) : ℝ) -
                ((⟨1, by omega⟩ : Fin N) : ℝ)) * (n : ℝ) : ℝ) : ℂ) =
            (((-((n : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      have hcos :
          Complex.cos (((-((n : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ)) =
            (Real.cos (-((n : ℝ) * Real.pi / (N : ℝ))) : ℂ) :=
        (Complex.ofReal_cos _).symm
      have hsin :
          Complex.sin (((-((n : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ)) =
            (Real.sin (-((n : ℝ) * Real.pi / (N : ℝ))) : ℂ) :=
        (Complex.ofReal_sin _).symm
      rw [harg, Complex.exp_mul_I, hcos, hsin, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp only [mul_one, mul_zero, add_zero, zero_add, Real.sin_neg]
    have hsin_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ Real.sin ((n : ℝ) * Real.pi / (N : ℝ)) := by
      intro n _
      refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      have hn_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr n.2.le
      rw [div_le_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (((⟨1, by omega⟩ : Fin N) : ℝ) * Real.pi / (N : ℝ)) := by
      have hN_gt_one : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr (by omega)
      have hlt_pi : ((⟨1, by omega⟩ : Fin N) : ℝ) * Real.pi / (N : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hN_pos]
        simp only [Nat.cast_one, one_mul]
        exact (lt_mul_iff_one_lt_right Real.pi_pos).mpr hN_gt_one
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi
    have hsum_pos : 0 < ∑ n : Fin N, Real.sin ((n : ℝ) * Real.pi / (N : ℝ)) :=
      Finset.sum_pos' hsin_nonneg ⟨⟨1, by omega⟩, Finset.mem_univ _, hsin_pos⟩
    rw [him_eq, Complex.zero_im] at him
    linarith
  exact mul_ne_zero (mul_ne_zero hc_ne hexp_ne) hsum_ne

/-- A mismatched half-Rayleigh paraxial DFT matrix (`N ≥ 2`, `c ≠ 0`) cannot have all Gram
eigenvalues equal to `‖c‖ ^ 2 * N`. -/
theorem not_forall_gramEigenvalues_paraxialPhaseMatrix_mismatched {N : ℕ} (hN : 2 ≤ N)
    (c : ℂ) (hc : c ≠ 0) (α γ : ℝ) :
    ¬ ∀ i : Fin N,
      gramEigenvalues (paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ) i =
        ‖c‖ ^ 2 * (N : ℝ) := by
  intro hall
  let H := paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ
  let hA := (Matrix.posSemidef_self_mul_conjTranspose H).isHermitian
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      (((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hi : hA.eigenvalues i = ‖c‖ ^ 2 * (N : ℝ) := by
        simpa [H, gramEigenvalues_apply] using hall i
      simp [hi]
    · simp [hij]
  have hgram_eq : H * Hᴴ = (((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) • 1) := by
    calc
      H * Hᴴ = Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ)
          hA.eigenvectorUnitary (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
        hA.spectral_theorem
      _ = Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ)
          hA.eigenvectorUnitary
          ((((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
        rw [hdiag]
      _ = (((‖c‖ ^ 2 * (N : ℝ) : ℝ) : ℂ) • 1) := by
        rw [map_smul, map_one]
  have h01 : (H * Hᴴ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
    rw [hgram_eq]
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [hne]
  exact paraxialPhaseMatrix_mismatched_mul_conjTranspose_ne_zero hN c hc α γ h01

/-- Strict spatial selectivity in the high-SNR regime: for `N ≥ 2`, `c ≠ 0`, and
`4 ≤ snr * ‖c‖ ^ 2`, a mismatched half-Rayleigh paraxial DFT channel (`β_mis = π / N`) achieves
strictly lower MIMO waterfilling capacity than any Rayleigh-spaced channel (`β' = ± 2π / N`). -/
theorem mimoWaterfillCapacity_paraxialPhaseMatrix_mismatched_lt {N : ℕ} (hN : 2 ≤ N)
    (c : ℂ) (hc : c ≠ 0) (α γ α' β' γ' : ℝ)
    (hβ' : β' = 2 * Real.pi / (N : ℝ) ∨ β' = -(2 * Real.pi / (N : ℝ)))
    {snr : ℝ} (hsnr : 4 ≤ snr * ‖c‖ ^ 2) :
    mimoWaterfillCapacity (paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ) snr <
      mimoWaterfillCapacity (paraxialPhaseMatrix N c α' β' γ') snr := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hsnr_nonneg : 0 ≤ snr := by
    by_contra hlt
    push Not at hlt
    have hmul_nonpos : snr * ‖c‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le hc_pos.le
    linarith
  let Hmis := paraxialPhaseMatrix N c α (Real.pi / (N : ℝ)) γ
  let Hopt := paraxialPhaseMatrix N c α' β' γ'
  set S : ℝ := ‖c‖ ^ 2 * (N : ℝ) ^ 2
  have hS_pos : 0 < S := mul_pos hc_pos (sq_pos_of_pos hN_pos)
  have htrace : (Hmis * Hmisᴴ).trace.re = S :=
    trace_paraxialPhaseMatrix_mul_conjTranspose N c α (Real.pi / (N : ℝ)) γ
  have hsnr' : 4 ≤ snr * (S / (N : ℝ) ^ 2) := by
    have heq : snr * (S / (N : ℝ) ^ 2) = snr * ‖c‖ ^ 2 := by
      simp only [S]
      field_simp
    rwa [heq]
  have hopt_cap : mimoWaterfillCapacity Hopt snr = (N : ℝ) * Real.logb 2 (1 + snr * ‖c‖ ^ 2) :=
    mimoWaterfillCapacity_paraxialPhaseMatrix hN1 c hc α' β' γ' hβ' hsnr_nonneg
  have hrhs_eq : (N : ℝ) * Real.logb 2 (1 + snr * S / (N : ℝ) ^ 2) =
      mimoWaterfillCapacity Hopt snr := by
    rw [hopt_cap]
    congr 2
    simp only [S]
    field_simp
  have hle : mimoWaterfillCapacity Hmis snr ≤ mimoWaterfillCapacity Hopt snr := by
    rw [← hrhs_eq, mimoWaterfillCapacity_def]
    exact waterfillCapacity_le_of_sum_eq hN1 (gramEigenvalues_nonneg Hmis) hS_pos
      ((sum_gramEigenvalues_eq_trace Hmis).trans htrace) hsnr'
  refine lt_of_le_of_ne hle ?_
  intro heq
  rw [← hrhs_eq] at heq
  have hall := (mimoWaterfillCapacity_eq_iff_of_high_snr hN1 Hmis hS_pos htrace hsnr').mp heq
  have hall' : ∀ i : Fin N, gramEigenvalues Hmis i = ‖c‖ ^ 2 * (N : ℝ) := fun i ↦ by
    rw [hall i]
    simp only [S]
    field_simp
  exact not_forall_gramEigenvalues_paraxialPhaseMatrix_mismatched hN c hc α γ hall'

end SpatialSelectivity

end InformationTheory
