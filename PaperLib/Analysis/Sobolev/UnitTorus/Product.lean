module

public import PaperLib.Analysis.Sobolev.UnitTorus.Duality
public import TauCeti.Analysis.Fourier.Torus.Smooth

import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Runst–Sickel Periodic Sobolev Products, Smooth Multipliers, and `L²` Compatibility

This module develops bilinear multiplication on the real periodic Bessel-potential Sobolev scale
`UnitAddTorus.ToroidalSobolev n s`:

1. **Signed Peetre inequality and smooth multipliers**: for all `n : ℕ` and `s : ℝ`, the signed
   Peetre estimate `besselWeight_add_le_abs` and rapid Fourier decay of smooth functions yield
   `mulSmooth n s hφ : ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s`.
2. **Runst–Sickel periodic Sobolev bilinear products**: for `1 ≤ n`, `s₁ ≤ s₂`, and `0 < s₁ + s₂`,
   frequency-comparison decomposition and dyadic shell counting construct `sobolevMulSub`
   (`s₂ < n / 2`, target `s₁ + s₂ - n / 2`), `sobolevMulSuper` (`n / 2 < s₂`, target `s₁`), and
   the commutative Banach algebra product `sobolevAlgebraMul` (`n / 2 < s`).
3. **Pointwise `L²` compatibility**: Parseval's identity proves `mFourierCoeff_toL2_mul`, and
   Fourier uniqueness identifies `sobolevMulSub`, `sobolevMulSuper`, and `mulSmooth` with
   almost-everywhere pointwise multiplication under `toL2` for nonnegative regularity indices.

All results are proved under standard Lean axioms.

## Main declarations

* Smooth multipliers: `UnitAddTorus.besselWeight_add_le_abs`,
  `UnitAddTorus.summable_besselWeight_mul_norm_mFourierCoeff`,
  `UnitAddTorus.summable_mulSmooth_coeff`, `UnitAddTorus.mulSmooth`, `UnitAddTorus.mulSmooth_def`,
  `UnitAddTorus.mulSmooth_coeff`, `UnitAddTorus.norm_mulSmooth_le`,
  `UnitAddTorus.mulSmooth_inclusion_comm`.
* Runst–Sickel products: `UnitAddTorus.summable_conv_coeff`,
  `UnitAddTorus.tsum_coeff_mul_sub_comm`, `UnitAddTorus.summable_sobolevMulSub_coeff`,
  `UnitAddTorus.sobolevMulSub`, `UnitAddTorus.sobolevMulSub_def`,
  `UnitAddTorus.sobolevMulSub_coeff`, `UnitAddTorus.exists_norm_sobolevMulSub_le`,
  `UnitAddTorus.summable_sobolevMulSuper_coeff`, `UnitAddTorus.sobolevMulSuper`,
  `UnitAddTorus.sobolevMulSuper_def`, `UnitAddTorus.sobolevMulSuper_coeff`,
  `UnitAddTorus.exists_norm_sobolevMulSuper_le`, `UnitAddTorus.sobolevAlgebraMul`,
  `UnitAddTorus.sobolevAlgebraMul_def`, `UnitAddTorus.sobolevAlgebraMul_coeff`,
  `UnitAddTorus.sobolevAlgebraMul_comm`.
* `L²` compatibility: `UnitAddTorus.hasSum_mFourierCoeff_toL2_mul`,
  `UnitAddTorus.mFourierCoeff_toL2_mul`, `UnitAddTorus.toL2_eq_mul_ae_of_coeff_eq`,
  `UnitAddTorus.toL2_inclusion_sobolevMulSub`, `UnitAddTorus.toL2_inclusion_sobolevMulSuper`,
  `UnitAddTorus.toL2_mulSmooth_zero`, `UnitAddTorus.toL2_inclusion_mulSmooth`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace UnitAddTorus

private theorem besselWeight_mul_neg {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ * besselWeight (-s) ξ = 1 := by
  rw [← besselWeight_add, add_neg_cancel, besselWeight_zero_left]

/-! ### 1. Signed Peetre Inequality and Smooth Periodic Multipliers -/

section SmoothMultiplier

variable {n : ℕ}

/-- **Signed Peetre inequality** for Bessel frequency weights: for every `s : ℝ` and
`ξ, η : Fin n → ℤ`,
`besselWeight s (ξ + η) ≤ 2 ^ (|s| / 2) * besselWeight |s| ξ * besselWeight s η`. -/
theorem besselWeight_add_le_abs (s : ℝ) (ξ η : Fin n → ℤ) :
    besselWeight s (ξ + η) ≤ (2 : ℝ) ^ (|s| / 2) * besselWeight |s| ξ * besselWeight s η := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs]; exact besselWeight_add_le hs ξ η
  · push Not at hs; rw [abs_of_neg hs]
    have h1 := besselWeight_add_le (neg_nonneg.mpr hs.le) (ξ + η) (-ξ)
    rw [add_neg_cancel_comm, besselWeight_neg_right] at h1
    have hmul := mul_le_mul_of_nonneg_left h1
      (mul_pos (besselWeight_pos s (ξ + η)) (besselWeight_pos s η)).le
    calc besselWeight s (ξ + η)
        = besselWeight s (ξ + η) * besselWeight s η * besselWeight (-s) η := by
            rw [mul_assoc, besselWeight_mul_neg s η, mul_one]
      _ ≤ besselWeight s (ξ + η) * besselWeight s η *
            ((2 : ℝ) ^ (-s / 2) * besselWeight (-s) (ξ + η) * besselWeight (-s) ξ) := hmul
      _ = (2 : ℝ) ^ (-s / 2) * besselWeight (-s) ξ * besselWeight s η *
            (besselWeight s (ξ + η) * besselWeight (-s) (ξ + η)) := by ring
      _ = (2 : ℝ) ^ (-s / 2) * besselWeight (-s) ξ * besselWeight s η := by
            rw [besselWeight_mul_neg s (ξ + η), mul_one]

private theorem rhoWeight_le_one_add_mul_norm (ξ : Fin n → ℤ) :
    rhoWeight ξ ≤ 1 + (n : ℝ) * ‖ξ‖ := by
  have hsq : waveNormSq ξ ≤ (n : ℝ) * ‖ξ‖ ^ 2 := by
    rw [waveNormSq_def]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (show ∑ _ : Fin n, ‖ξ‖ ^ 2 = (n : ℝ) * ‖ξ‖ ^ 2 by simp)
    rw [← sq_abs (ξ j : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Int.norm_eq_abs] using norm_le_pi_norm ξ j) 2
  rw [rhoWeight_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [waveNormSq_def]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖ξ‖, norm_nonneg ξ]

/-- For any real-valued smooth function `φ` on `UnitAddTorus (Fin n)` and any `r : ℝ`, the
Bessel-weighted Fourier coefficients `ξ ↦ besselWeight r ξ * ‖mFourierCoeff φ ξ‖` are summable. -/
theorem summable_besselWeight_mul_norm_mFourierCoeff {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (r : ℝ) :
    Summable fun ξ : Fin n → ℤ ↦
      besselWeight r ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖ := by
  let N : ℕ := Nat.ceil (max r 0)
  refine Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (besselWeight_nonneg r ξ) (norm_nonneg _))
    (fun ξ ↦ ?_)
    (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hφ (Nat.cast_nonneg n) N)
  rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [besselWeight_eq_rhoWeight_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le (one_le_rhoWeight ξ)
    ((le_max_left r 0).trans (Nat.le_ceil _))).trans ((Real.rpow_natCast _ N).trans_le
      (pow_le_pow_left₀ (rhoWeight_nonneg ξ) (rhoWeight_le_one_add_mul_norm ξ) N))

private theorem hermitian_mFourierCoeff_ofReal_fn (φ : UnitAddTorus (Fin n) → ℝ)
    (ξ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) (-ξ) =
      starRingEnd ℂ (UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  congr 1 with z; simp [smul_eq_mul, mFourier_neg]

private theorem summable_young_l1_l2 {K a : (Fin n → ℤ) → ℝ} (hK0 : ∀ ξ, 0 ≤ K ξ)
    (ha0 : ∀ η, 0 ≤ a η) (hK : Summable K) (ha : Summable fun η ↦ a η ^ 2) (ζ : Fin n → ℤ) :
    Summable fun ξ ↦ K ξ * a (ζ - ξ) :=
  Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (hK0 ξ) (ha0 _))
    (fun ξ ↦ mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (ha.le_tsum (ζ - ξ) fun x _ ↦ sq_nonneg (a x))) (hK0 ξ))
    (hK.mul_right _)

private theorem young_l1_l2_sq_sum_le {K a : (Fin n → ℤ) → ℝ} (hK0 : ∀ ξ, 0 ≤ K ξ)
    (ha0 : ∀ η, 0 ≤ a η) (hK : Summable K) (ha : Summable fun η ↦ a η ^ 2)
    (S : Finset (Fin n → ℤ)) :
    ∑ ζ ∈ S, (∑' ξ, K ξ * a (ζ - ξ)) ^ 2 ≤ (∑' ξ, K ξ) ^ 2 * ∑' η, a η ^ 2 := by
  have hKsq (ζ : Fin n → ℤ) : Summable fun ξ ↦ K ξ * a (ζ - ξ) ^ 2 :=
    Summable.of_nonneg_of_le (fun ξ ↦ mul_nonneg (hK0 ξ) (sq_nonneg _))
      (fun ξ ↦ mul_le_mul_of_nonneg_left (ha.le_tsum (ζ - ξ) fun x _ ↦ sq_nonneg (a x)) (hK0 ξ))
      (hK.mul_right _)
  have hstep (ζ : Fin n → ℤ) :
      (∑' ξ, K ξ * a (ζ - ξ)) ^ 2 ≤ (∑' ξ, K ξ) * ∑' ξ, K ξ * a (ζ - ξ) ^ 2 := by
    have hfin (F : Finset (Fin n → ℤ)) : ∑ ξ ∈ F, K ξ * a (ζ - ξ) ≤
        Real.sqrt (∑' ξ, K ξ) * Real.sqrt (∑' ξ, K ξ * a (ζ - ξ) ^ 2) := by
      rw [Finset.sum_congr rfl fun ξ _ ↦ show K ξ * a (ζ - ξ) =
        Real.sqrt (K ξ) * (Real.sqrt (K ξ) * a (ζ - ξ)) by
          rw [← mul_assoc, Real.mul_self_sqrt (hK0 ξ)]]
      refine (Real.sum_mul_le_sqrt_mul_sqrt F _ _).trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      · rw [Finset.sum_congr rfl fun ξ _ ↦ Real.sq_sqrt (hK0 ξ)]
        exact hK.sum_le_tsum F fun x _ ↦ hK0 x
      · rw [Finset.sum_congr rfl fun ξ _ ↦ by rw [mul_pow, Real.sq_sqrt (hK0 ξ)]]
        exact (hKsq ζ).sum_le_tsum F fun x _ ↦ mul_nonneg (hK0 x) (sq_nonneg _)
    have htsum := Real.tsum_le_of_sum_le (fun ξ ↦ mul_nonneg (hK0 ξ) (ha0 _)) hfin
    exact (pow_le_pow_left₀ (tsum_nonneg fun ξ ↦ mul_nonneg (hK0 ξ) (ha0 _)) htsum 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (tsum_nonneg hK0),
            Real.sq_sqrt (tsum_nonneg fun ξ ↦ mul_nonneg (hK0 ξ) (sq_nonneg _))])
  have hinner (ξ : Fin n → ℤ) : ∑ ζ ∈ S, a (ζ - ξ) ^ 2 ≤ ∑' η, a η ^ 2 := by
    rw [← Finset.sum_image (f := fun η ↦ a η ^ 2) fun _ _ _ _ h ↦ sub_left_injective h]
    exact ha.sum_le_tsum _ fun x _ ↦ sq_nonneg (a x)
  have hS : Summable fun ξ ↦ K ξ * ∑ ζ ∈ S, a (ζ - ξ) ^ 2 :=
    Summable.of_nonneg_of_le
      (fun ξ ↦ mul_nonneg (hK0 ξ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun ξ ↦ mul_le_mul_of_nonneg_left (hinner ξ) (hK0 ξ)) (hK.mul_right _)
  calc ∑ ζ ∈ S, (∑' ξ, K ξ * a (ζ - ξ)) ^ 2
      ≤ (∑' ξ, K ξ) * ∑' ξ, K ξ * ∑ ζ ∈ S, a (ζ - ξ) ^ 2 := by
        refine (Finset.sum_le_sum fun ζ _ ↦ hstep ζ).trans_eq ?_
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun ζ _ ↦ hKsq ζ)]
        congr 2 with ξ; rw [Finset.mul_sum]
    _ ≤ (∑' ξ, K ξ) * ∑' ξ, K ξ * (∑' η, a η ^ 2) := mul_le_mul_of_nonneg_left
          (hS.tsum_le_tsum (fun ξ ↦ mul_le_mul_of_nonneg_left (hinner ξ) (hK0 ξ))
            (hK.mul_right _)) (tsum_nonneg hK0)
    _ = (∑' ξ, K ξ) ^ 2 * ∑' η, a η ^ 2 := by rw [tsum_mul_right]; ring

private theorem peetre_mulSmooth_term (s : ℝ) (φ : UnitAddTorus (Fin n) → ℝ)
    (u : ToroidalSobolev n s) (ζ ξ : Fin n → ℤ) :
    besselWeight s ζ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ)‖ ≤
      ((2 : ℝ) ^ (|s| / 2) * besselWeight |s| ξ *
        ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖) *
        (besselWeight s (ζ - ξ) * ‖u.coeff (ζ - ξ)‖) := by
  rw [norm_mul]; have hp := besselWeight_add_le_abs s ξ (ζ - ξ); rw [add_sub_cancel] at hp
  exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq (by ring)

/-- For any real-valued smooth `φ` on `UnitAddTorus (Fin n)` and `u : ToroidalSobolev n s`,
the Fourier convolution series defining `φ * u` is absolutely summable at every wavevector `ζ`. -/
theorem summable_mulSmooth_coeff {s : ℝ} {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) (ζ : Fin n → ℤ) :
    Summable fun ξ : Fin n → ℤ ↦
      UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ) := by
  have hK : Summable fun ξ ↦ (2 : ℝ) ^ (|s| / 2) * besselWeight |s| ξ *
      ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖ := by
    simpa only [mul_assoc] using
      (summable_besselWeight_mul_norm_mFourierCoeff hφ |s|).mul_left ((2 : ℝ) ^ (|s| / 2))
  have hsum := summable_young_l1_l2
    (fun ξ ↦ mul_nonneg (mul_nonneg (by positivity) (besselWeight_nonneg |s| ξ)) (norm_nonneg _))
    (fun η ↦ mul_nonneg (besselWeight_nonneg s η) (norm_nonneg _)) hK
    (hasSum_sq_besselWeight_mul_norm_coeff u).summable ζ
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
    (hsum.mul_left (besselWeight s ζ)⁻¹))
  rw [le_inv_mul_iff₀ (besselWeight_pos s ζ)]; exact peetre_mulSmooth_term s φ u ζ ξ

private theorem mulSmooth_memℓp_and_norm_le {s : ℝ} {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) :
    let c : (Fin n → ℤ) → ℂ := fun ζ ↦
      ∑' ξ : Fin n → ℤ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ)
    let C : ℝ := (2 : ℝ) ^ (|s| / 2) *
      ∑' ξ : Fin n → ℤ, besselWeight |s| ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖
    Memℓp (fun ζ ↦ besselWeight s ζ • c ζ) 2 ∧
      ∑' ζ : Fin n → ℤ, (besselWeight s ζ * ‖c ζ‖) ^ 2 ≤ (C * ‖u‖) ^ 2 := by
  intro c C
  let K (ξ : Fin n → ℤ) : ℝ := (2 : ℝ) ^ (|s| / 2) * besselWeight |s| ξ *
    ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖
  let a (η : Fin n → ℤ) : ℝ := besselWeight s η * ‖u.coeff η‖
  have hK0 (ξ : Fin n → ℤ) : 0 ≤ K ξ :=
    mul_nonneg (mul_nonneg (by positivity) (besselWeight_nonneg |s| ξ)) (norm_nonneg _)
  have ha0 (η : Fin n → ℤ) : 0 ≤ a η := mul_nonneg (besselWeight_nonneg s η) (norm_nonneg _)
  have hK : Summable K := by
    simpa only [K, mul_assoc] using
      (summable_besselWeight_mul_norm_mFourierCoeff hφ |s|).mul_left ((2 : ℝ) ^ (|s| / 2))
  have ha : Summable fun η ↦ a η ^ 2 := (hasSum_sq_besselWeight_mul_norm_coeff u).summable
  have hpt (ζ : Fin n → ℤ) : besselWeight s ζ * ‖c ζ‖ ≤ ∑' ξ, K ξ * a (ζ - ξ) := by
    refine (mul_le_mul_of_nonneg_left
      (norm_tsum_le_tsum_norm (summable_mulSmooth_coeff hφ u ζ).norm)
      (besselWeight_nonneg s ζ)).trans ?_
    rw [← tsum_mul_left]
    exact ((summable_mulSmooth_coeff hφ u ζ).norm.mul_left _).tsum_le_tsum
      (fun ξ ↦ peetre_mulSmooth_term s φ u ζ ξ) (summable_young_l1_l2 hK0 ha0 hK ha ζ)
  have hfin (S : Finset (Fin n → ℤ)) :
      ∑ ζ ∈ S, (besselWeight s ζ * ‖c ζ‖) ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    refine (Finset.sum_le_sum fun ζ _ ↦ pow_le_pow_left₀
      (mul_nonneg (besselWeight_nonneg s ζ) (norm_nonneg _)) (hpt ζ) 2).trans
      ((young_l1_l2_sq_sum_le hK0 ha0 hK ha S).trans_eq ?_)
    have hKsum : ∑' ξ, K ξ = C := by simp only [K, C, mul_assoc, tsum_mul_left]
    rw [hKsum, (hasSum_sq_besselWeight_mul_norm_coeff u).tsum_eq]; ring
  refine ⟨?_, Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_besselWeight] using
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin

end SmoothMultiplier

section SmoothMultiplierDef

private def mulSmoothElem {n : ℕ} {s : ℝ} {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) : ToroidalSobolev n s where
  coeff ζ := ∑' ξ : Fin n → ℤ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ)
  hermitian ζ := by
    have hconj := (Complex.conjCLE.toContinuousLinearMap.hasSum
      (summable_mulSmooth_coeff hφ u ζ).hasSum).tsum_eq
    change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) _
    rw [← hconj, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]; congr 1 with ξ
    rw [Equiv.neg_apply, hermitian_mFourierCoeff_ofReal_fn, show -ζ - -ξ = -(ζ - ξ) by abel,
      u.hermitian]
    simp [map_mul]
  memℓp := (mulSmooth_memℓp_and_norm_le hφ u).1

private theorem norm_mulSmoothElem_le {n : ℕ} {s : ℝ} {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) :
    ‖mulSmoothElem hφ u‖ ≤ ((2 : ℝ) ^ (|s| / 2) * ∑' ξ : Fin n → ℤ,
      besselWeight |s| ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖) * ‖u‖ := by
  let C : ℝ := (2 : ℝ) ^ (|s| / 2) * ∑' ξ : Fin n → ℤ,
    besselWeight |s| ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (tsum_nonneg fun ξ ↦ mul_nonneg (besselWeight_nonneg |s| ξ) (norm_nonneg _))
  have hsq : ‖mulSmoothElem hφ u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [← (hasSum_sq_besselWeight_mul_norm_coeff (mulSmoothElem hφ u)).tsum_eq]
    exact (mulSmooth_memℓp_and_norm_le hφ u).2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Multiplication by a smooth real-valued periodic function `φ` on `UnitAddTorus (Fin n)` as a
continuous real-linear operator `ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s`. -/
def mulSmooth (n : ℕ) (s : ℝ) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) :
    ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s :=
  LinearMap.mkContinuous
    { toFun := mulSmoothElem hφ
      map_add' := fun u v ↦ by
        ext ζ; change (∑' ξ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ *
          (u.coeff (ζ - ξ) + v.coeff (ζ - ξ))) = _
        simp_rw [mul_add]
        exact (summable_mulSmooth_coeff hφ u ζ).tsum_add (summable_mulSmooth_coeff hφ v ζ)
      map_smul' := fun r u ↦ by
        ext ζ; change (∑' ξ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ *
          ((r : ℂ) * u.coeff (ζ - ξ))) = _
        simp_rw [mul_left_comm _ (r : ℂ)]; exact tsum_mul_left }
    ((2 : ℝ) ^ (|s| / 2) * ∑' ξ : Fin n → ℤ,
      besselWeight |s| ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖)
    (norm_mulSmoothElem_le hφ)

/-- Definitional Fourier coefficient formula for `mulSmooth`. -/
theorem mulSmooth_def (n : ℕ) (s : ℝ) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) (ζ : Fin n → ℤ) :
    (mulSmooth n s hφ u).coeff ζ =
      ∑' ξ : Fin n → ℤ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ) := by
  rfl

/-- Fourier coefficient formula for multiplication by a smooth periodic function `φ`. -/
@[simp, grind =] theorem mulSmooth_coeff (n : ℕ) (s : ℝ) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) (ζ : Fin n → ℤ) :
    (mulSmooth n s hφ u).coeff ζ =
      ∑' ξ : Fin n → ℤ, UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ * u.coeff (ζ - ξ) := by
  rfl

/-- Explicit operator norm bound for `mulSmooth n s hφ`. -/
theorem norm_mulSmooth_le (n : ℕ) (s : ℝ) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) :
    ‖mulSmooth n s hφ u‖ ≤ ((2 : ℝ) ^ (|s| / 2) * ∑' ξ : Fin n → ℤ,
      besselWeight |s| ξ * ‖UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ‖) * ‖u‖ :=
  norm_mulSmoothElem_le hφ u

/-- `mulSmooth` commutes with the regularity inclusion `inclusion`. -/
theorem mulSmooth_inclusion_comm {n : ℕ} {t s : ℝ} (hts : t ≤ s) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) :
    inclusion hts (mulSmooth n s hφ u) = mulSmooth n t hφ (inclusion hts u) := by ext ζ; simp

end SmoothMultiplierDef

/-! ### 2. Runst–Sickel Periodic Sobolev Bilinear Product Theorems -/

section RunstSickel

private def dyadicShell (n k : ℕ) : Finset (Fin n → ℤ) :=
  let M : ℤ := (2 : ℤ) ^ (k + 1)
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M).filter fun ξ ↦
    (2 : ℝ) ^ k ≤ rhoWeight ξ ∧ rhoWeight ξ < (2 : ℝ) ^ (k + 1)

private theorem mem_dyadicShell {n k : ℕ} {ξ : Fin n → ℤ} :
    ξ ∈ dyadicShell n k ↔ (2 : ℝ) ^ k ≤ rhoWeight ξ ∧ rhoWeight ξ < (2 : ℝ) ^ (k + 1) := by
  simp only [dyadicShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro ⟨_, hlt⟩ j
  have hj : (ξ j : ℝ) ^ 2 ≤ waveNormSq ξ := by
    rw [waveNormSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i : ℝ)) (Finset.mem_univ j)
  have h1 : waveNormSq ξ < rhoWeight ξ ^ 2 := by
    rw [rhoWeight_def, Real.sq_sqrt (by linarith [waveNormSq_nonneg ξ])]; linarith
  have hsq : |(ξ j : ℝ)| ^ 2 < ((2 : ℝ) ^ (k + 1)) ^ 2 := by
    rw [sq_abs]
    exact (hj.trans_lt h1).trans (pow_lt_pow_left₀ hlt (rhoWeight_nonneg ξ) two_ne_zero)
  have habs : |(ξ j : ℝ)| < (2 : ℝ) ^ (k + 1) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hcast : ((2 : ℤ) ^ (k + 1) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
  exact ⟨by exact_mod_cast (by linarith [neg_le_abs (ξ j : ℝ), hcast] :
      (-((2 : ℤ) ^ (k + 1)) : ℝ) ≤ (ξ j : ℝ)),
    by exact_mod_cast (by linarith [le_abs_self (ξ j : ℝ), hcast] :
      (ξ j : ℝ) ≤ ((2 : ℤ) ^ (k + 1) : ℝ))⟩

private theorem exists_mem_dyadicShell {n : ℕ} (ξ : Fin n → ℤ) :
    ∃ k : ℕ, ξ ∈ dyadicShell n k := by
  let k : ℕ := Nat.log 2 (Nat.floor (rhoWeight ξ))
  have h1 : 1 ≤ Nat.floor (rhoWeight ξ) := Nat.le_floor (by simpa using one_le_rhoWeight ξ)
  exact ⟨k, mem_dyadicShell.mpr
    ⟨(by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
        (2 : ℝ) ^ k ≤ (Nat.floor (rhoWeight ξ) : ℝ)).trans (Nat.floor_le (rhoWeight_nonneg ξ)),
     (Nat.lt_floor_add_one (rhoWeight ξ)).trans_le
       (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _)⟩⟩

private theorem dyadicShell_disjoint {n j k : ℕ} (hjk : j ≠ k) :
    Disjoint (dyadicShell n j) (dyadicShell n k) := by
  rw [Finset.disjoint_left]; intro ξ hj hk
  obtain ⟨hj1, hj2⟩ := mem_dyadicShell.mp hj; obtain ⟨hk1, hk2⟩ := mem_dyadicShell.mp hk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    linarith
  · have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    linarith

private theorem card_dyadicShell_le (n k : ℕ) :
    ((dyadicShell n k).card : ℝ) ≤ (5 : ℝ) ^ n * (2 : ℝ) ^ (k * n) := by
  let M : ℤ := (2 : ℤ) ^ (k + 1)
  have hcard : (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M) M).card =
      (2 * 2 ^ (k + 1) + 1) ^ n := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin, M]; congr 1
    rw [show (2 : ℤ) ^ (k + 1) + 1 - -(2 : ℤ) ^ (k + 1) = (2 * 2 ^ (k + 1) + 1 : ℕ) by
      push_cast; ring, Int.toNat_natCast]
  have hnat : ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ≤ 5 * (2 : ℝ) ^ k := by
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  exact (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq hcard :
    ((dyadicShell n k).card : ℝ) ≤ ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ^ n).trans
    ((pow_le_pow_left₀ (by positivity) hnat n).trans_eq (by rw [mul_pow, ← pow_mul]))

private theorem sum_filter_rhoWeight_le_shells {n : ℕ} (E : Finset (Fin n → ℤ)) (R r : ℝ) :
    ∑ x ∈ E.filter (fun x ↦ rhoWeight x ≤ 2 * R), rhoWeight x ^ r ≤
      (5 : ℝ) ^ n * (2 : ℝ) ^ |r| *
        ∑ j ∈ Finset.range (Nat.log 2 (Nat.floor R) + 2),
          (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) + r)) := by
  let k : ℕ := Nat.log 2 (Nat.floor R)
  have hk_hi : R < (2 : ℝ) ^ (k + 1) :=
    (Nat.lt_floor_add_one R).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) _)
  have hsub : E.filter (fun x ↦ rhoWeight x ≤ 2 * R) ⊆
      (Finset.range (k + 2)).biUnion (dyadicShell n) := fun x hx ↦ by
    obtain ⟨j, hj⟩ := exists_mem_dyadicShell x
    obtain ⟨hj_lo, _⟩ := mem_dyadicShell.mp hj
    have hlt : (2 : ℝ) ^ j < (2 : ℝ) ^ (k + 2) := by
      rw [pow_succ']; linarith [(Finset.mem_filter.mp hx).2]
    have hj_lt : j < k + 2 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) hlt
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, hj⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 2)) : Set ℕ) (dyadicShell n) :=
    fun _ _ _ _ hne ↦ dyadicShell_disjoint hne
  have hshell (j : ℕ) : ∑ x ∈ dyadicShell n j, rhoWeight x ^ r ≤
      (5 : ℝ) ^ n * (2 : ℝ) ^ |r| * (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) + r)) := by
    have hx (x : Fin n → ℤ) (hx : x ∈ dyadicShell n j) :
        rhoWeight x ^ r ≤ (2 : ℝ) ^ |r| * (2 : ℝ) ^ ((j : ℝ) * r) := by
      obtain ⟨hlo, hhi⟩ := mem_dyadicShell.mp hx
      by_cases hr : 0 ≤ r
      · rw [abs_of_nonneg hr]
        refine (Real.rpow_le_rpow (rhoWeight_nonneg x) hhi.le hr).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      · push Not at hr; rw [abs_of_neg hr]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-r) :=
          Real.one_le_rpow (by norm_num) (neg_nonneg.mpr hr.le)
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlo hr.le).trans ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((j : ℝ) * r)]
    calc ∑ x ∈ dyadicShell n j, rhoWeight x ^ r
        ≤ (dyadicShell n j).card * ((2 : ℝ) ^ |r| * (2 : ℝ) ^ ((j : ℝ) * r)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hx
      _ ≤ ((5 : ℝ) ^ n * (2 : ℝ) ^ (j * n)) * ((2 : ℝ) ^ |r| * (2 : ℝ) ^ ((j : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right (card_dyadicShell_le n j) (by positivity)
      _ = _ := by
          have hp : (2 : ℝ) ^ (j * n) * (2 : ℝ) ^ ((j : ℝ) * r) =
              (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) + r)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
          rw [← hp]; ring
  calc _ ≤ ∑ x ∈ (Finset.range (k + 2)).biUnion (dyadicShell n), rhoWeight x ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦
            Real.rpow_nonneg (rhoWeight_nonneg x) r
    _ = ∑ j ∈ Finset.range (k + 2), ∑ x ∈ dyadicShell n j, rhoWeight x ^ r :=
          Finset.sum_biUnion hdisj
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hshell j

private theorem geom_sum_le_of_pos {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∑ d ∈ Finset.range N, (2 : ℝ) ^ (-(d : ℝ) * δ) ≤ (1 - (2 : ℝ) ^ (-δ))⁻¹ := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-δ) := by positivity
  have hr1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)
  have hpow (d : ℕ) : (2 : ℝ) ^ (-(d : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  simp_rw [hpow]; rw [← (hasSum_geometric_of_lt_one hr0 hr1).tsum_eq]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun d _ ↦ pow_nonneg hr0 d

private theorem ball_rhoWeight_rpow_pos {n : ℕ} {r β : ℝ} (hpos : 0 < (n : ℝ) + r)
    (hle : (n : ℝ) + r ≤ β) :
    ∃ C > 0, ∀ (E : Finset (Fin n → ℤ)) (R : ℝ), 1 ≤ R →
      R ^ (-β) * (∑ x ∈ E.filter (fun x ↦ rhoWeight x ≤ 2 * R), rhoWeight x ^ r) ≤ C := by
  let γ : ℝ := (n : ℝ) + r
  have hr1 : (2 : ℝ) ^ (-γ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hpos)
  let C : ℝ := (5 : ℝ) ^ n * (2 : ℝ) ^ |r| * (2 : ℝ) ^ γ * (1 - (2 : ℝ) ^ (-γ))⁻¹
  refine ⟨C, by positivity, fun E R hR ↦ ?_⟩
  let k : ℕ := Nat.log 2 (Nat.floor R)
  have hfl : 1 ≤ Nat.floor R := Nat.le_floor (by simpa using hR)
  have hk_lo : (2 : ℝ) ^ k ≤ R := (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) :
    (2 : ℝ) ^ k ≤ (Nat.floor R : ℝ)).trans (Nat.floor_le (by positivity))
  have href : ∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ ((j : ℝ) * γ) =
      (2 : ℝ) ^ (((k : ℝ) + 1) * γ) * ∑ d ∈ Finset.range (k + 2), (2 : ℝ) ^ (-(d : ℝ) * γ) := by
    rw [← Finset.sum_range_reflect (fun j ↦ (2 : ℝ) ^ ((j : ℝ) * γ)) (k + 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : d ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [show k + 2 - 1 - d = k + 1 - d from rfl, Nat.cast_sub hd_le,
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hpowR : (2 : ℝ) ^ (((k : ℝ) + 1) * γ) ≤ (2 : ℝ) ^ γ * R ^ β := by
    rw [show (2 : ℝ) ^ (((k : ℝ) + 1) * γ) = (2 : ℝ) ^ γ * ((2 : ℝ) ^ k) ^ γ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hk_lo hpos.le).trans
      (Real.rpow_le_rpow_of_exponent_le hR hle)) (by positivity)
  have hgeom : ∑ j ∈ Finset.range (k + 2), (2 : ℝ) ^ ((j : ℝ) * γ) ≤
      (2 : ℝ) ^ γ * R ^ β * (1 - (2 : ℝ) ^ (-γ))⁻¹ := by
    rw [href]
    exact (mul_le_mul hpowR (geom_sum_le_of_pos hpos (k + 2))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
  calc R ^ (-β) * (∑ x ∈ E.filter (fun x ↦ rhoWeight x ≤ 2 * R), rhoWeight x ^ r)
      ≤ R ^ (-β) * ((5 : ℝ) ^ n * (2 : ℝ) ^ |r| *
          ((2 : ℝ) ^ γ * R ^ β * (1 - (2 : ℝ) ^ (-γ))⁻¹)) :=
        mul_le_mul_of_nonneg_left ((sum_filter_rhoWeight_le_shells E R r).trans
          (mul_le_mul_of_nonneg_left hgeom (by positivity))) (Real.rpow_nonneg (by positivity) _)
    _ = C * (R ^ (-β) * R ^ β) := by dsimp only [C]; ring
    _ = C := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hR), neg_add_cancel, Real.rpow_zero, mul_one]

private theorem ball_rhoWeight_rpow_sum_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (h : ((0 < (n : ℝ) + α) ∧ (n : ℝ) + α ≤ β) ∨ (0 ≤ β ∧ (n : ℝ) + α < β)) :
    ∃ C > 0, ∀ (E : Finset (Fin n → ℤ)) (R : ℝ), 1 ≤ R →
      R ^ (-β) * (∑ x ∈ E.filter (fun x ↦ rhoWeight x ≤ 2 * R), rhoWeight x ^ α) ≤ C := by
  by_cases hna : 0 ≤ (n : ℝ) + α
  · obtain ⟨r, har, hpos, hle⟩ : ∃ r : ℝ, α ≤ r ∧ 0 < (n : ℝ) + r ∧ (n : ℝ) + r ≤ β := by
      rcases h with ⟨hp, hle⟩ | ⟨_, hlt⟩
      · exact ⟨α, le_rfl, hp, hle⟩
      · exact ⟨α + (β - ((n : ℝ) + α)) / 2, by linarith, by linarith, by linarith⟩
    obtain ⟨C, hC0, hC⟩ := ball_rhoWeight_rpow_pos hpos hle
    exact ⟨C, hC0, fun E R hR ↦ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow_of_exponent_le (one_le_rhoWeight x) har)
      (Real.rpow_nonneg (by positivity) _)).trans (hC E R hR)⟩
  · push Not at hna
    have hβ : 0 ≤ β := by rcases h with ⟨hp, _⟩ | ⟨hβ, _⟩ <;> linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hα_neg : α < 0 := by linarith
    let δ : ℝ := -((n : ℝ) + α)
    have hδ : 0 < δ := neg_pos.mpr hna
    have hr1 : (2 : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ)
    let C : ℝ := (5 : ℝ) ^ n * (2 : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-δ))⁻¹
    refine ⟨C, by positivity, fun E R hR ↦ ?_⟩
    have hsum : ∑ x ∈ E.filter (fun x ↦ rhoWeight x ≤ 2 * R), rhoWeight x ^ α ≤ C := by
      refine (sum_filter_rhoWeight_le_shells E R α).trans ?_
      rw [abs_of_neg hα_neg]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcongr : ∑ j ∈ Finset.range (Nat.log 2 (Nat.floor R) + 2),
          (2 : ℝ) ^ ((j : ℝ) * ((n : ℝ) + α)) =
          ∑ j ∈ Finset.range (Nat.log 2 (Nat.floor R) + 2), (2 : ℝ) ^ (-(j : ℝ) * δ) :=
        Finset.sum_congr rfl fun j _ ↦ by congr 1; dsimp only [δ]; ring
      rw [hcongr]; exact geom_sum_le_of_pos hδ _
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hR (neg_nonpos.mpr hβ)) hsum
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (rhoWeight_nonneg x) α) zero_le_one).trans_eq
      (one_mul C)

private theorem rpow_le_of_comparable {x y c : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (hlo : y ≤ c * x) (hhi : x ≤ c * y) (r : ℝ) : x ^ r ≤ c ^ |r| * y ^ r := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, ← Real.mul_rpow hc0.le hy.le]; exact Real.rpow_le_rpow hx.le hhi hr
  · push Not at hr; rw [abs_of_neg hr]
    have h1 : y ^ (-r) ≤ c ^ (-r) * x ^ (-r) := by
      rw [← Real.mul_rpow hc0.le hx.le]; exact Real.rpow_le_rpow hy.le hlo (neg_nonneg.mpr hr.le)
    have hxinv : x ^ r * x ^ (-r) = 1 := by
      rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
    have hyinv : y ^ r * y ^ (-r) = 1 := by
      rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
    calc x ^ r = x ^ r * y ^ r * y ^ (-r) := by rw [mul_assoc, hyinv, mul_one]
      _ ≤ x ^ r * y ^ r * (c ^ (-r) * x ^ (-r)) := mul_le_mul_of_nonneg_left h1
            (mul_nonneg (Real.rpow_nonneg hx.le r) (Real.rpow_nonneg hy.le r))
      _ = c ^ (-r) * y ^ r * (x ^ r * x ^ (-r)) := by ring
      _ = c ^ (-r) * y ^ r := by rw [hxinv, mul_one]

private theorem pairing_one_le {n : ℕ} {W : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    {a b d : (Fin n → ℤ) → ℝ} (ha : Summable fun ξ ↦ a ξ ^ 2) (hb : Summable fun η ↦ b η ^ 2)
    (hd : Summable fun ζ ↦ d ζ ^ 2) (S F : Finset (Fin n → ℤ))
    (P : (Fin n → ℤ) → (Fin n → ℤ) → Prop) [DecidableRel P] {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ ζ ∈ S, ∑ ξ ∈ F.filter (fun ξ ↦ P ζ ξ), W ζ ξ ^ 2 ≤ M ^ 2) :
    ∑ ζ ∈ S, ∑ ξ ∈ F, (if P ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) ≤
      M * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) * Real.sqrt (∑' ζ, d ζ ^ 2) := by
  have hrew : ∑ ζ ∈ S, ∑ ξ ∈ F, (if P ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) =
      ∑ p ∈ S ×ˢ F, ((if P p.1 p.2 then W p.1 p.2 else 0) * d p.1) * (a p.2 * b (p.1 - p.2)) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> ring
  have h1 : ∑ p ∈ S ×ˢ F, ((if P p.1 p.2 then W p.1 p.2 else 0) * d p.1) ^ 2 ≤
      M ^ 2 * ∑' ζ, d ζ ^ 2 := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum fun ζ hζ ↦ ?_).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hd.sum_le_tsum S fun _ _ ↦ sq_nonneg _) (sq_nonneg M))
    have hflt : ∑ ξ ∈ F, ((if P ζ ξ then W ζ ξ else 0) * d ζ) ^ 2 =
        (∑ ξ ∈ F.filter (fun ξ ↦ P ζ ξ), W ζ ξ ^ 2) * d ζ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ξ _ ↦ by split_ifs <;> ring
    rw [hflt]; exact mul_le_mul_of_nonneg_right (hrow ζ hζ) (sq_nonneg _)
  have h2 : ∑ p ∈ S ×ˢ F, (a p.2 * b (p.1 - p.2)) ^ 2 ≤ (∑' ξ, a ξ ^ 2) * ∑' η, b η ^ 2 := by
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_sum fun ξ _ ↦ ?_).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ha.sum_le_tsum F fun _ _ ↦ sq_nonneg _)
        (tsum_nonneg fun _ ↦ sq_nonneg _))
    rw [Finset.sum_congr rfl fun ζ _ ↦ mul_pow (a ξ) (b (ζ - ξ)) 2, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← Finset.sum_image (f := fun η ↦ b η ^ 2) fun _ _ _ _ h ↦ sub_left_injective h]
    exact hb.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  rw [hrew]
  refine (Real.sum_mul_le_sqrt_mul_sqrt (S ×ˢ F) _ _).trans ((mul_le_mul (Real.sqrt_le_sqrt h1)
    (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM,
    Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]; ring

private theorem pairing_three_le {n : ℕ} {W : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
    {a b d : (Fin n → ℤ) → ℝ} (ha : Summable fun ξ ↦ a ξ ^ 2) (hb : Summable fun η ↦ b η ^ 2)
    (hd : Summable fun ζ ↦ d ζ ^ 2) (S F : Finset (Fin n → ℤ))
    (P : (Fin n → ℤ) → (Fin n → ℤ) → Prop) [DecidableRel P] {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ ξ ∈ F, ∑ ζ ∈ S.filter (fun ζ ↦ P ζ ξ), W ζ ξ ^ 2 ≤ M ^ 2) :
    ∑ ζ ∈ S, ∑ ξ ∈ F, (if P ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) ≤
      M * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) * Real.sqrt (∑' ζ, d ζ ^ 2) := by
  have hb' : Summable fun η ↦ b (-η) ^ 2 := (Equiv.neg (Fin n → ℤ)).summable_iff.mpr hb
  have hbsum : (∑' η, b (-η) ^ 2) = ∑' η, b η ^ 2 :=
    (Equiv.neg (Fin n → ℤ)).tsum_eq (fun η ↦ b η ^ 2)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ξ _ ↦ Finset.sum_congr rfl fun ζ _ ↦ show
    (if P ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) =
      if P ζ ξ then W ζ ξ * d ζ * b (-(ξ - ζ)) * a ξ else 0 by rw [neg_sub]; split_ifs <;> ring]
  exact (pairing_one_le (W := fun ξ ζ ↦ W ζ ξ) (b := fun η ↦ b (-η)) hd hb' ha F S
    (fun ξ ζ ↦ P ζ ξ) hM hcol).trans_eq (by rw [hbsum]; ring)

private theorem exists_runst_sickel_const {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ t : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hreg : (s₂ < (n : ℝ) / 2 ∧ t = s₁ + s₂ - (n : ℝ) / 2) ∨
      ((n : ℝ) / 2 < s₂ ∧ t = s₁)) :
    ∃ C > 0, ∀ (a b d : (Fin n → ℤ) → ℝ),
      (∀ ξ, 0 ≤ a ξ) → (∀ η, 0 ≤ b η) → (∀ ζ, 0 ≤ d ζ) →
      Summable (fun ξ ↦ a ξ ^ 2) → Summable (fun η ↦ b η ^ 2) → Summable (fun ζ ↦ d ζ ^ 2) →
      ∀ (S F : Finset (Fin n → ℤ)),
        ∑ ζ ∈ S, ∑ ξ ∈ F,
          besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹ *
            a ξ * b (ζ - ξ) * d ζ ≤
          C * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) *
            Real.sqrt (∑' ζ, d ζ ^ 2) := by
  classical
  obtain ⟨B₁, hB₁0, hB₁⟩ := ball_rhoWeight_rpow_sum_le (α := -2 * s₁) (β := 2 * (s₂ - t)) hn
    (by rcases hreg with ⟨hsub, rfl⟩ | ⟨hsup, rfl⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨B₂, hB₂0, hB₂⟩ := ball_rhoWeight_rpow_sum_le (α := -2 * s₂) (β := 2 * (s₁ - t)) hn
    (by rcases hreg with ⟨hsub, rfl⟩ | ⟨hsup, rfl⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨B₃, hB₃0, hB₃⟩ := ball_rhoWeight_rpow_sum_le (α := 2 * t) (β := 2 * (s₁ + s₂)) hn
    (by rcases hreg with ⟨_, rfl⟩ | ⟨hsup, rfl⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
  let M₁ : ℝ := Real.sqrt ((2 : ℝ) ^ |-2 * s₂| * B₁)
  let M₂ : ℝ := Real.sqrt ((2 : ℝ) ^ |-2 * s₁| * B₂)
  let M₃ : ℝ := Real.sqrt ((3 : ℝ) ^ |-2 * s₂| * B₃)
  refine ⟨M₁ + M₂ + M₃, add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (mul_pos (by positivity) hB₁0))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
  intro a b d ha0 hb0 hd0 ha hb hd S F
  let W (ζ ξ : Fin n → ℤ) : ℝ :=
    besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹
  have hW0 (ζ ξ : Fin n → ℤ) : 0 ≤ W ζ ξ :=
    mul_nonneg (mul_nonneg (besselWeight_nonneg t ζ) (inv_nonneg.mpr (besselWeight_nonneg s₁ ξ)))
      (inv_nonneg.mpr (besselWeight_nonneg s₂ (ζ - ξ)))
  have hWsq (ζ ξ : Fin n → ℤ) : W ζ ξ ^ 2 =
      rhoWeight ζ ^ (2 * t) * rhoWeight ξ ^ (-2 * s₁) * rhoWeight (ζ - ξ) ^ (-2 * s₂) := by
    have hsq {x : Fin n → ℤ} (r : ℝ) : besselWeight r x ^ 2 = rhoWeight x ^ (2 * r) := by
      rw [besselWeight_eq_rhoWeight_rpow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (rhoWeight_nonneg x)]; congr 1; push_cast; ring
    have hinv {x : Fin n → ℤ} (r : ℝ) : (besselWeight r x)⁻¹ ^ 2 = rhoWeight x ^ (-2 * r) := by
      rw [inv_eq_of_mul_eq_one_right (besselWeight_mul_neg r x), hsq (-r)]; congr 1; ring
    dsimp only [W]; rw [mul_pow, mul_pow, hsq t, hinv s₁, hinv s₂]
  have htri1 (ζ ξ : Fin n → ℤ) : rhoWeight ζ ≤ rhoWeight ξ + rhoWeight (ζ - ξ) := by
    simpa [add_sub_cancel] using rhoWeight_add_le ξ (ζ - ξ)
  have htri2 (ζ ξ : Fin n → ℤ) : rhoWeight (ζ - ξ) ≤ rhoWeight ζ + rhoWeight ξ := by
    simpa [sub_eq_add_neg, rhoWeight_neg] using rhoWeight_add_le ζ (-ξ)
  have htri3 (ζ ξ : Fin n → ℤ) : rhoWeight ξ ≤ rhoWeight ζ + rhoWeight (ζ - ξ) := by
    have h := rhoWeight_add_le ζ (-(ζ - ξ))
    rwa [show ζ + -(ζ - ξ) = ξ by abel, rhoWeight_neg] at h
  let P₁ (ζ ξ : Fin n → ℤ) : Prop := 2 * rhoWeight ξ < rhoWeight ζ
  let P₂ (ζ ξ : Fin n → ℤ) : Prop := 2 * rhoWeight (ζ - ξ) < rhoWeight ζ
  let P₃ (ζ ξ : Fin n → ℤ) : Prop :=
    rhoWeight ζ ≤ 2 * rhoWeight ξ ∧ rhoWeight ζ ≤ 2 * rhoWeight (ζ - ξ)
  have hR1 : ∑ ζ ∈ S, ∑ ξ ∈ F, (if P₁ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) ≤
      M₁ * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) * Real.sqrt (∑' ζ, d ζ ^ 2) := by
    refine pairing_one_le ha hb hd S F P₁ (Real.sqrt_nonneg _) fun ζ _ ↦ ?_
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hB₁0.le)]
    have hterm (ξ : Fin n → ℤ) (hξ : ξ ∈ F.filter (fun ξ ↦ P₁ ζ ξ)) :
        W ζ ξ ^ 2 ≤ (2 : ℝ) ^ |-2 * s₂| * rhoWeight ζ ^ (-(2 * (s₂ - t))) *
          rhoWeight ξ ^ (-2 * s₁) := by
      have hp1 : 2 * rhoWeight ξ < rhoWeight ζ := (Finset.mem_filter.mp hξ).2
      have hcmp := rpow_le_of_comparable (c := 2) (by norm_num)
        (zero_lt_one.trans_le (one_le_rhoWeight (ζ - ξ)))
        (zero_lt_one.trans_le (one_le_rhoWeight ζ))
        (by linarith [htri1 ζ ξ]) (by linarith [htri2 ζ ξ, one_le_rhoWeight ζ]) (-2 * s₂)
      rw [hWsq ζ ξ]
      refine (mul_le_mul_of_nonneg_left hcmp (mul_nonneg (Real.rpow_nonneg (rhoWeight_nonneg ζ) _)
        (Real.rpow_nonneg (rhoWeight_nonneg ξ) _))).trans_eq ?_
      rw [show -(2 * (s₂ - t)) = 2 * t + -2 * s₂ by ring,
        Real.rpow_add (zero_lt_one.trans_le (one_le_rhoWeight ζ))]; ring
    have hsub : F.filter (fun ξ ↦ P₁ ζ ξ) ⊆ F.filter (fun ξ ↦ rhoWeight ξ ≤ 2 * rhoWeight ζ) :=
      fun ξ hξ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hξ).1, by
        have : 2 * rhoWeight ξ < rhoWeight ζ := (Finset.mem_filter.mp hξ).2
        linarith [one_le_rhoWeight ξ, one_le_rhoWeight ζ]⟩
    refine ((Finset.sum_le_sum hterm).trans ?_).trans
      (mul_le_mul_of_nonneg_left (hB₁ F (rhoWeight ζ) (one_le_rhoWeight ζ)) (by positivity))
    rw [← mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ ↦ Real.rpow_nonneg (rhoWeight_nonneg x) _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (rhoWeight_nonneg ζ) _))
  have hR2 : ∑ ζ ∈ S, ∑ ξ ∈ F, (if P₂ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) ≤
      M₂ * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) * Real.sqrt (∑' ζ, d ζ ^ 2) := by
    refine pairing_one_le ha hb hd S F P₂ (Real.sqrt_nonneg _) fun ζ _ ↦ ?_
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hB₂0.le)]
    have hterm (ξ : Fin n → ℤ) (hξ : ξ ∈ F.filter (fun ξ ↦ P₂ ζ ξ)) :
        W ζ ξ ^ 2 ≤ (2 : ℝ) ^ |-2 * s₁| * rhoWeight ζ ^ (-(2 * (s₁ - t))) *
          rhoWeight (ζ - ξ) ^ (-2 * s₂) := by
      have hp2 : 2 * rhoWeight (ζ - ξ) < rhoWeight ζ := (Finset.mem_filter.mp hξ).2
      have hcmp := rpow_le_of_comparable (c := 2) (by norm_num)
        (zero_lt_one.trans_le (one_le_rhoWeight ξ)) (zero_lt_one.trans_le (one_le_rhoWeight ζ))
        (by linarith [htri1 ζ ξ]) (by linarith [htri3 ζ ξ, one_le_rhoWeight ζ]) (-2 * s₁)
      rw [hWsq ζ ξ]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg (rhoWeight_nonneg ζ) _))
        (Real.rpow_nonneg (rhoWeight_nonneg (ζ - ξ)) _)).trans_eq ?_
      rw [show -(2 * (s₁ - t)) = 2 * t + -2 * s₁ by ring,
        Real.rpow_add (zero_lt_one.trans_le (one_le_rhoWeight ζ))]; ring
    let Eη : Finset (Fin n → ℤ) := F.image (fun ξ ↦ ζ - ξ)
    have himg : ∑ ξ ∈ F.filter (fun ξ ↦ P₂ ζ ξ), rhoWeight (ζ - ξ) ^ (-2 * s₂) ≤
        ∑ η ∈ Eη.filter (fun η ↦ rhoWeight η ≤ 2 * rhoWeight ζ), rhoWeight η ^ (-2 * s₂) := by
      rw [← Finset.sum_image (f := fun η ↦ rhoWeight η ^ (-2 * s₂))
        fun _ _ _ _ h ↦ sub_right_injective h]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun η hη ↦ ?_)
        fun x _ _ ↦ Real.rpow_nonneg (rhoWeight_nonneg x) _
      obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hη
      obtain ⟨hξF, hp2⟩ := Finset.mem_filter.mp hξ
      have hp2' : 2 * rhoWeight (ζ - ξ) < rhoWeight ζ := hp2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hξF,
        by linarith [one_le_rhoWeight (ζ - ξ), one_le_rhoWeight ζ]⟩
    refine ((Finset.sum_le_sum hterm).trans ?_).trans
      (mul_le_mul_of_nonneg_left (hB₂ Eη (rhoWeight ζ) (one_le_rhoWeight ζ)) (by positivity))
    rw [← mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left himg
      (mul_nonneg (by positivity) (Real.rpow_nonneg (rhoWeight_nonneg ζ) _))
  have hR3 : ∑ ζ ∈ S, ∑ ξ ∈ F, (if P₃ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) ≤
      M₃ * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) * Real.sqrt (∑' ζ, d ζ ^ 2) := by
    refine pairing_three_le ha hb hd S F P₃ (Real.sqrt_nonneg _) fun ξ _ ↦ ?_
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hB₃0.le)]
    have hterm (ζ : Fin n → ℤ) (hζ : ζ ∈ S.filter (fun ζ ↦ P₃ ζ ξ)) :
        W ζ ξ ^ 2 ≤ (3 : ℝ) ^ |-2 * s₂| * rhoWeight ξ ^ (-(2 * (s₁ + s₂))) *
          rhoWeight ζ ^ (2 * t) := by
      obtain ⟨_, hp3a, hp3b⟩ := Finset.mem_filter.mp hζ
      have hcmp := rpow_le_of_comparable (c := 3) (by norm_num)
        (zero_lt_one.trans_le (one_le_rhoWeight (ζ - ξ)))
        (zero_lt_one.trans_le (one_le_rhoWeight ξ))
        (by linarith [htri3 ζ ξ]) (by linarith [htri2 ζ ξ]) (-2 * s₂)
      rw [hWsq ζ ξ]
      refine (mul_le_mul_of_nonneg_left hcmp (mul_nonneg (Real.rpow_nonneg (rhoWeight_nonneg ζ) _)
        (Real.rpow_nonneg (rhoWeight_nonneg ξ) _))).trans_eq ?_
      rw [show -(2 * (s₁ + s₂)) = -2 * s₁ + -2 * s₂ by ring,
        Real.rpow_add (zero_lt_one.trans_le (one_le_rhoWeight ξ))]; ring
    have hsub : S.filter (fun ζ ↦ P₃ ζ ξ) ⊆ S.filter (fun ζ ↦ rhoWeight ζ ≤ 2 * rhoWeight ξ) :=
      fun ζ hζ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hζ).1, (Finset.mem_filter.mp hζ).2.1⟩
    refine ((Finset.sum_le_sum hterm).trans ?_).trans
      (mul_le_mul_of_nonneg_left (hB₃ S (rhoWeight ξ) (one_le_rhoWeight ξ)) (by positivity))
    rw [← mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x _ _ ↦ Real.rpow_nonneg (rhoWeight_nonneg x) _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (rhoWeight_nonneg ξ) _))
  have hcover : ∑ ζ ∈ S, ∑ ξ ∈ F, W ζ ξ * a ξ * b (ζ - ξ) * d ζ ≤
      (∑ ζ ∈ S, ∑ ξ ∈ F, if P₁ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) +
      (∑ ζ ∈ S, ∑ ξ ∈ F, if P₂ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) +
      (∑ ζ ∈ S, ∑ ξ ∈ F, if P₃ ζ ξ then W ζ ξ * a ξ * b (ζ - ξ) * d ζ else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ζ _ ↦ Finset.sum_le_sum fun ξ _ ↦ ?_
    have h0 := mul_nonneg (mul_nonneg (mul_nonneg (hW0 ζ ξ) (ha0 ξ)) (hb0 (ζ - ξ))) (hd0 ζ)
    by_cases hp1 : P₁ ζ ξ
    · split_ifs <;> linarith
    · by_cases hp2 : P₂ ζ ξ
      · split_ifs <;> linarith
      · have hp3 : P₃ ζ ξ := ⟨by dsimp only [P₁] at hp1; linarith,
          by dsimp only [P₂] at hp2; linarith⟩
        split_ifs; linarith
  exact hcover.trans ((add_le_add (add_le_add hR1 hR2) hR3).trans_eq (by ring))

/-- Whenever `0 ≤ s₁ + s₂`, the Fourier convolution series `ξ ↦ u.coeff ξ * v.coeff (ζ - ξ)` of
`u : ToroidalSobolev n s₁` and `v : ToroidalSobolev n s₂` is absolutely summable at every `ζ`. -/
theorem summable_conv_coeff {n : ℕ} {s₁ s₂ : ℝ} (hpos : 0 ≤ s₁ + s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    Summable fun ξ : Fin n → ℤ ↦ u.coeff ξ * v.coeff (ζ - ξ) := by
  let a (ξ : Fin n → ℤ) : ℝ := besselWeight s₁ ξ * ‖u.coeff ξ‖
  let b (η : Fin n → ℤ) : ℝ := besselWeight s₂ η * ‖v.coeff η‖
  have ha : Summable fun ξ ↦ a ξ ^ 2 := (hasSum_sq_besselWeight_mul_norm_coeff u).summable
  have hb : Summable fun ξ ↦ b (ζ - ξ) ^ 2 :=
    (Equiv.subLeft ζ).summable_iff.mpr (hasSum_sq_besselWeight_mul_norm_coeff v).summable
  have hab : Summable fun ξ ↦ a ξ * b (ζ - ξ) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _)))
      (fun ξ ↦ by linarith [sq_nonneg (a ξ - b (ζ - ξ))]) ((ha.add hb).mul_left (1 / 2 : ℝ))
  let M : ℝ := (2 : ℝ) ^ (|s₂| / 2) * besselWeight |s₂| ζ
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_)
    (hab.mul_left M))
  rw [norm_mul]
  have hp := besselWeight_add_le_abs (-s₂) ζ (-ξ)
  rw [← sub_eq_add_neg, abs_neg, besselWeight_neg_right] at hp
  have hw2 : besselWeight (-s₁) ξ * besselWeight (-s₂) (ζ - ξ) ≤ M := by
    refine (mul_le_mul_of_nonneg_left hp (besselWeight_nonneg _ _)).trans ?_
    rw [mul_left_comm, ← besselWeight_add, show -s₁ + -s₂ = -(s₁ + s₂) by ring]
    refine (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by positivity) (besselWeight_nonneg _ _))).trans_eq (mul_one M)
    rw [besselWeight_eq_rhoWeight_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_rhoWeight ξ) (by linarith)
  have hid : ‖u.coeff ξ‖ * ‖v.coeff (ζ - ξ)‖ =
      (besselWeight (-s₁) ξ * besselWeight (-s₂) (ζ - ξ)) * (a ξ * b (ζ - ξ)) := by
    calc ‖u.coeff ξ‖ * ‖v.coeff (ζ - ξ)‖
        = (besselWeight s₁ ξ * besselWeight (-s₁) ξ) * ‖u.coeff ξ‖ *
            ((besselWeight s₂ (ζ - ξ) * besselWeight (-s₂) (ζ - ξ)) * ‖v.coeff (ζ - ξ)‖) := by
              rw [besselWeight_mul_neg, besselWeight_mul_neg, one_mul, one_mul]
      _ = _ := by simp only [a, b]; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_right hw2
    (mul_nonneg (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
      (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _)))

/-- Symmetry of the Fourier convolution series under swapping the two factors. -/
theorem tsum_coeff_mul_sub_comm {n : ℕ} {s₁ s₂ : ℝ}
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    (∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ)) =
      ∑' η : Fin n → ℤ, v.coeff η * u.coeff (ζ - η) := by
  rw [← (Equiv.subLeft ζ).tsum_eq]; congr 1 with η; simp [sub_sub_cancel, mul_comm]

private theorem sobolevMulCore_memℓp_and_norm {n : ℕ} {s₁ s₂ t C : ℝ} (hpos : 0 < s₁ + s₂)
    (hC0 : 0 < C) (hC : ∀ (a b d : (Fin n → ℤ) → ℝ),
      (∀ ξ, 0 ≤ a ξ) → (∀ η, 0 ≤ b η) → (∀ ζ, 0 ≤ d ζ) →
      Summable (fun ξ ↦ a ξ ^ 2) → Summable (fun η ↦ b η ^ 2) → Summable (fun ζ ↦ d ζ ^ 2) →
      ∀ (S F : Finset (Fin n → ℤ)),
        ∑ ζ ∈ S, ∑ ξ ∈ F,
          besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹ *
            a ξ * b (ζ - ξ) * d ζ ≤
          C * Real.sqrt (∑' ξ, a ξ ^ 2) * Real.sqrt (∑' η, b η ^ 2) *
            Real.sqrt (∑' ζ, d ζ ^ 2))
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) :
    let c : (Fin n → ℤ) → ℂ := fun ζ ↦ ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ)
    Memℓp (fun ζ ↦ besselWeight t ζ • c ζ) 2 ∧
      ∑' ζ : Fin n → ℤ, (besselWeight t ζ * ‖c ζ‖) ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
  intro c
  let a (ξ : Fin n → ℤ) : ℝ := besselWeight s₁ ξ * ‖u.coeff ξ‖
  let b (η : Fin n → ℤ) : ℝ := besselWeight s₂ η * ‖v.coeff η‖
  have ha : Summable fun ξ ↦ a ξ ^ 2 := (hasSum_sq_besselWeight_mul_norm_coeff u).summable
  have hb : Summable fun η ↦ b η ^ 2 := (hasSum_sq_besselWeight_mul_norm_coeff v).summable
  have hNa : Real.sqrt (∑' ξ, a ξ ^ 2) = ‖u‖ := by
    rw [(hasSum_sq_besselWeight_mul_norm_coeff u).tsum_eq, Real.sqrt_sq (norm_nonneg u)]
  have hNb : Real.sqrt (∑' η, b η ^ 2) = ‖v‖ := by
    rw [(hasSum_sq_besselWeight_mul_norm_coeff v).tsum_eq, Real.sqrt_sq (norm_nonneg v)]
  have hfin (S : Finset (Fin n → ℤ)) :
      ∑ ζ ∈ S, (besselWeight t ζ * ‖c ζ‖) ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
    let d (ζ : Fin n → ℤ) : ℝ := if ζ ∈ S then besselWeight t ζ * ‖c ζ‖ else 0
    have hd0 (ζ : Fin n → ℤ) : 0 ≤ d ζ := by
      dsimp only [d]; split_ifs
      · exact mul_nonneg (besselWeight_nonneg t ζ) (norm_nonneg _)
      · rfl
    have hd_hasSum : HasSum (fun ζ ↦ d ζ ^ 2) (∑ ζ ∈ S, d ζ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun ζ hζ ↦ by simp [d, hζ]
    let R : ℝ := Real.sqrt (∑ ζ ∈ S, (besselWeight t ζ * ‖c ζ‖) ^ 2)
    have hNd : Real.sqrt (∑' ζ, d ζ ^ 2) = R := by
      rw [hd_hasSum.tsum_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun ζ hζ ↦ by simp [d, hζ])
    have hterm_eq (ζ ξ : Fin n → ℤ) :
        besselWeight t ζ * ‖u.coeff ξ * v.coeff (ζ - ξ)‖ * d ζ =
          besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹ *
            a ξ * b (ζ - ξ) * d ζ := by
      rw [norm_mul]
      have h1 := inv_mul_cancel₀ (besselWeight_pos s₁ ξ).ne'
      have h2 := inv_mul_cancel₀ (besselWeight_pos s₂ (ζ - ξ)).ne'
      dsimp only [a, b]
      calc besselWeight t ζ * (‖u.coeff ξ‖ * ‖v.coeff (ζ - ξ)‖) * d ζ
          = besselWeight t ζ * (((besselWeight s₁ ξ)⁻¹ * besselWeight s₁ ξ) * ‖u.coeff ξ‖ *
              (((besselWeight s₂ (ζ - ξ))⁻¹ * besselWeight s₂ (ζ - ξ)) * ‖v.coeff (ζ - ξ)‖)) *
              d ζ := by rw [h1, h2, one_mul, one_mul]
        _ = _ := by ring
    have hS_le : ∑ ζ ∈ S, (besselWeight t ζ * ‖c ζ‖) ^ 2 ≤ C * ‖u‖ * ‖v‖ * R := by
      have hζ_le (ζ : Fin n → ℤ) (hζ : ζ ∈ S) :
          (besselWeight t ζ * ‖c ζ‖) ^ 2 ≤
            ∑' ξ, besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹ *
              a ξ * b (ζ - ξ) * d ζ := by
        have hdζ : d ζ = besselWeight t ζ * ‖c ζ‖ := ite_eq_left_iff.mpr fun h ↦ absurd hζ h
        rw [show (besselWeight t ζ * ‖c ζ‖) ^ 2 = besselWeight t ζ * ‖c ζ‖ * d ζ by rw [sq, hdζ]]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (norm_tsum_le_tsum_norm (summable_conv_coeff hpos.le u v ζ).norm)
          (besselWeight_nonneg t ζ)) (hd0 ζ)).trans_eq ?_
        rw [← tsum_mul_left, ← tsum_mul_right]; exact tsum_congr fun ξ ↦ hterm_eq ζ ξ
      have hsum_ζ (ζ : Fin n → ℤ) : Summable fun ξ ↦
          besselWeight t ζ * (besselWeight s₁ ξ)⁻¹ * (besselWeight s₂ (ζ - ξ))⁻¹ *
            a ξ * b (ζ - ξ) * d ζ := by
        simp_rw [← hterm_eq]
        exact ((summable_conv_coeff hpos.le u v ζ).norm.mul_left _).mul_right _
      refine (Finset.sum_le_sum hζ_le).trans ?_
      rw [← Summable.tsum_finsetSum fun ζ _ ↦ hsum_ζ ζ]
      refine Real.tsum_le_of_sum_le (fun ξ ↦ Finset.sum_nonneg fun ζ _ ↦ by
        rw [← hterm_eq]
        exact mul_nonneg (mul_nonneg (besselWeight_nonneg t ζ) (norm_nonneg _)) (hd0 ζ))
        fun F ↦ ?_
      rw [Finset.sum_comm]
      exact (hC a b d (fun _ ↦ mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
        (fun _ ↦ mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _)) hd0
        ha hb hd_hasSum.summable S F).trans_eq (by rw [hNa, hNb, hNd])
    have hR_le : R ≤ C * ‖u‖ * ‖v‖ := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ ζ ∈ S, (besselWeight t ζ * ‖c ζ‖) ^ 2)) with
        hR0 | hRpos
      · dsimp only [R]; rw [← hR0]; positivity
      · refine le_of_mul_le_mul_right ?_ hRpos
        rwa [← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le 2
  refine ⟨?_, Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) hfin⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_besselWeight] using
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin

private def sobolevMulCore {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ t : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂)
    (hreg : (s₂ < (n : ℝ) / 2 ∧ t = s₁ + s₂ - (n : ℝ) / 2) ∨ ((n : ℝ) / 2 < s₂ ∧ t = s₁)) :
    ToroidalSobolev n s₁ →L[ℝ] ToroidalSobolev n s₂ →L[ℝ] ToroidalSobolev n t :=
  let hEx := exists_runst_sickel_const hn hs₁₂ hpos hreg
  let C : ℝ := hEx.choose
  have hC0 : 0 < C := hEx.choose_spec.1
  have hC := hEx.choose_spec.2
  let mkElem (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) : ToroidalSobolev n t :=
    { coeff := fun ζ ↦ ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ)
      hermitian := fun ζ ↦ by
        have hconj := (Complex.conjCLE.toContinuousLinearMap.hasSum
          (summable_conv_coeff hpos.le u v ζ).hasSum).tsum_eq
        change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) _
        rw [← hconj, ← (Equiv.neg (Fin n → ℤ)).tsum_eq]; congr 1 with ξ
        rw [Equiv.neg_apply, u.hermitian, show -ζ - -ξ = -(ζ - ξ) by abel, v.hermitian]
        simp [map_mul]
      memℓp := (sobolevMulCore_memℓp_and_norm hpos hC0 hC u v).1 }
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ mkElem
      (fun u₁ u₂ v ↦ by
        ext ζ; change (∑' ξ, (u₁.coeff ξ + u₂.coeff ξ) * v.coeff (ζ - ξ)) = _
        simp_rw [add_mul]
        exact (summable_conv_coeff hpos.le u₁ v ζ).tsum_add (summable_conv_coeff hpos.le u₂ v ζ))
      (fun r u v ↦ by
        ext ζ; change (∑' ξ, ((r : ℂ) * u.coeff ξ) * v.coeff (ζ - ξ)) = _
        simp_rw [mul_assoc]; exact tsum_mul_left)
      (fun u v₁ v₂ ↦ by
        ext ζ; change (∑' ξ, u.coeff ξ * (v₁.coeff (ζ - ξ) + v₂.coeff (ζ - ξ))) = _
        simp_rw [mul_add]
        exact (summable_conv_coeff hpos.le u v₁ ζ).tsum_add (summable_conv_coeff hpos.le u v₂ ζ))
      (fun r u v ↦ by
        ext ζ; change (∑' ξ, u.coeff ξ * ((r : ℂ) * v.coeff (ζ - ξ))) = _
        simp_rw [mul_left_comm _ (r : ℂ)]; exact tsum_mul_left))
    C fun u v ↦ by
      have hsq : ‖mkElem u v‖ ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
        rw [← (hasSum_sq_besselWeight_mul_norm_coeff (mkElem u v)).tsum_eq]
        exact (sobolevMulCore_memℓp_and_norm hpos hC0 hC u v).2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (mul_nonneg hC0.le (norm_nonneg _)) (norm_nonneg _)) two_ne_zero).1 hsq

/-- Summability of the Fourier convolution series in the subcritical Runst–Sickel regime. -/
theorem summable_sobolevMulSub_coeff {n : ℕ} {s₁ s₂ : ℝ} (hpos : 0 < s₁ + s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    Summable fun ξ : Fin n → ℤ ↦ u.coeff ξ * v.coeff (ζ - ξ) :=
  summable_conv_coeff hpos.le u v ζ

/-- **Subcritical Runst–Sickel periodic Sobolev bilinear product** (`1 ≤ n`, `s₁ ≤ s₂`,
`0 < s₁ + s₂`, `s₂ < n / 2`): continuous bilinear multiplication
`ToroidalSobolev n s₁ →L[ℝ] ToroidalSobolev n s₂ →L[ℝ] ToroidalSobolev n (s₁ + s₂ - n / 2)`. -/
def sobolevMulSub {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hpos : 0 < s₁ + s₂)
    (hsub : s₂ < (n : ℝ) / 2) :
    ToroidalSobolev n s₁ →L[ℝ] ToroidalSobolev n s₂ →L[ℝ]
      ToroidalSobolev n (s₁ + s₂ - (n : ℝ) / 2) :=
  sobolevMulCore hn hs₁₂ hpos (Or.inl ⟨hsub, rfl⟩)

/-- Definitional Fourier coefficient formula for `sobolevMulSub`. -/
theorem sobolevMulSub_def {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hpos : 0 < s₁ + s₂)
    (hsub : s₂ < (n : ℝ) / 2) (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂)
    (ζ : Fin n → ℤ) :
    (sobolevMulSub hn hs₁₂ hpos hsub u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Fourier convolution coefficient formula for `sobolevMulSub`. -/
@[simp, grind =] theorem sobolevMulSub_coeff {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsub : s₂ < (n : ℝ) / 2)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    (sobolevMulSub hn hs₁₂ hpos hsub u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Uniform bilinear norm bound for `sobolevMulSub`. -/
theorem exists_norm_sobolevMulSub_le {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsub : s₂ < (n : ℝ) / 2) :
    ∃ C > 0, ∀ (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂),
      ‖sobolevMulSub hn hs₁₂ hpos hsub u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨‖sobolevMulSub hn hs₁₂ hpos hsub‖ + 1, by positivity, fun u v ↦
    ((sobolevMulSub hn hs₁₂ hpos hsub).le_opNorm₂ u v).trans
      (by nlinarith [norm_nonneg u, norm_nonneg v])⟩

/-- Summability of the Fourier convolution series in the supercritical Runst–Sickel regime. -/
theorem summable_sobolevMulSuper_coeff {n : ℕ} {s₁ s₂ : ℝ} (hpos : 0 < s₁ + s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    Summable fun ξ : Fin n → ℤ ↦ u.coeff ξ * v.coeff (ζ - ξ) :=
  summable_conv_coeff hpos.le u v ζ

/-- **Supercritical Runst–Sickel periodic Sobolev bilinear product** (`1 ≤ n`, `s₁ ≤ s₂`,
`0 < s₁ + s₂`, `n / 2 < s₂`): continuous bilinear multiplication
`ToroidalSobolev n s₁ →L[ℝ] ToroidalSobolev n s₂ →L[ℝ] ToroidalSobolev n s₁`. -/
def sobolevMulSuper {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hpos : 0 < s₁ + s₂)
    (hsup : (n : ℝ) / 2 < s₂) :
    ToroidalSobolev n s₁ →L[ℝ] ToroidalSobolev n s₂ →L[ℝ] ToroidalSobolev n s₁ :=
  sobolevMulCore hn hs₁₂ hpos (Or.inr ⟨hsup, rfl⟩)

/-- Definitional Fourier coefficient formula for `sobolevMulSuper`. -/
theorem sobolevMulSuper_def {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsup : (n : ℝ) / 2 < s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    (sobolevMulSuper hn hs₁₂ hpos hsup u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Fourier convolution coefficient formula for `sobolevMulSuper`. -/
@[simp, grind =] theorem sobolevMulSuper_coeff {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsup : (n : ℝ) / 2 < s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) (ζ : Fin n → ℤ) :
    (sobolevMulSuper hn hs₁₂ hpos hsup u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Uniform bilinear norm bound for `sobolevMulSuper`. -/
theorem exists_norm_sobolevMulSuper_le {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsup : (n : ℝ) / 2 < s₂) :
    ∃ C > 0, ∀ (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂),
      ‖sobolevMulSuper hn hs₁₂ hpos hsup u v‖ ≤ C * ‖u‖ * ‖v‖ :=
  ⟨‖sobolevMulSuper hn hs₁₂ hpos hsup‖ + 1, by positivity, fun u v ↦
    ((sobolevMulSuper hn hs₁₂ hpos hsup).le_opNorm₂ u v).trans
      (by nlinarith [norm_nonneg u, norm_nonneg v])⟩

/-- **Periodic Sobolev Banach algebra product** for `1 ≤ n` and `(n : ℝ) / 2 < s`: continuous
commutative bilinear multiplication on `ToroidalSobolev n s`. -/
def sobolevAlgebraMul {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) / 2 < s) :
    ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s →L[ℝ] ToroidalSobolev n s :=
  sobolevMulSuper hn le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs

/-- Definitional Fourier coefficient formula for `sobolevAlgebraMul`. -/
theorem sobolevAlgebraMul_def {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (u v : ToroidalSobolev n s) (ζ : Fin n → ℤ) :
    (sobolevAlgebraMul hn hs u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Fourier convolution coefficient formula for `sobolevAlgebraMul`. -/
@[simp, grind =] theorem sobolevAlgebraMul_coeff {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : (n : ℝ) / 2 < s) (u v : ToroidalSobolev n s) (ζ : Fin n → ℤ) :
    (sobolevAlgebraMul hn hs u v).coeff ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) := by rfl

/-- Commutativity of `sobolevAlgebraMul`. -/
theorem sobolevAlgebraMul_comm {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) / 2 < s)
    (u v : ToroidalSobolev n s) :
    sobolevAlgebraMul hn hs u v = sobolevAlgebraMul hn hs v u := by
  ext ζ; simp [tsum_coeff_mul_sub_comm u v ζ]

end RunstSickel

/-! ### 3. Pointwise `L²` Multiplication Compatibility -/

section L2Product

/-- For `u, v : ToroidalSobolev n 0`, the Fourier convolution series
`ξ ↦ u.coeff ξ * v.coeff (ζ - ξ)` sums to the `ζ`-th Fourier coefficient of
`toL2 n u * toL2 n v`. -/
theorem hasSum_mFourierCoeff_toL2_mul {n : ℕ} (u v : ToroidalSobolev n 0) (ζ : Fin n → ℤ) :
    HasSum (fun ξ : Fin n → ℤ ↦ u.coeff ξ * v.coeff (ζ - ξ))
      (UnitAddTorus.mFourierCoeff (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) ζ) := by
  let μ_pi : Measure (UnitAddTorus (Fin n)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hμ : (volume : Measure (UnitAddTorus (Fin n))) = μ_pi :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hu : MemLp (fun z ↦ (toL2 n u z : ℂ)) 2 μ_pi := hμ ▸
    (Lp.memLp (Complex.ofRealCLM.compLpL 2 volume (toL2 n u))).ae_eq
      (Complex.ofRealCLM.coeFn_compLpL (toL2 n u))
  have hv : MemLp (fun z ↦ (toL2 n v z : ℂ)) 2 μ_pi := hμ ▸
    (Lp.memLp (Complex.ofRealCLM.compLpL 2 volume (toL2 n v))).ae_eq
      (Complex.ofRealCLM.coeFn_compLpL (toL2 n v))
  have hg : MemLp (fun z ↦ UnitAddTorus.mFourier (-ζ) z * (toL2 n v z : ℂ)) 2 μ_pi :=
    ((UnitAddTorus.mFourier (-ζ)).continuous.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) μ_pi).mul hv
  let F : Lp ℂ 2 μ_pi := hu.toLp _
  let G : Lp ℂ 2 μ_pi := hg.toLp _
  have hF_ae : (F : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume] fun z ↦ (toL2 n u z : ℂ) :=
    hu.coeFn_toLp.filter_mono (le_of_eq (congrArg ae hμ))
  have hG_ae : (G : UnitAddTorus (Fin n) → ℂ) =ᵐ[volume]
      fun z ↦ UnitAddTorus.mFourier (-ζ) z * (toL2 n v z : ℂ) :=
    hg.coeFn_toLp.filter_mono (le_of_eq (congrArg ae hμ))
  have hF_coeff (ξ : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F ξ = u.coeff ξ := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← mFourierCoeff_toL2 n u ξ,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hF_ae.mono fun z hz ↦ by simp [hz])
  have hG_coeff (ξ : Fin n → ℤ) : UnitAddTorus.mFourierCoeff G (-ξ) = v.coeff (ζ - ξ) := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← mFourierCoeff_toL2 n v (ζ - ξ),
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hG_ae.mono fun z hz ↦ by
      simp only [smul_eq_mul, hz, ← mul_assoc, ← UnitAddTorus.mFourier_add,
        show - -ξ + -ζ = -(ζ - ξ) by abel])
  have hint : ∫ z, starRingEnd ℂ (F z) * G z ∂μ_pi =
      UnitAddTorus.mFourierCoeff (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) ζ := by
    rw [show ∫ z, starRingEnd ℂ (F z) * G z ∂μ_pi = ∫ z, starRingEnd ℂ (F z) * G z ∂volume by
      rw [hμ], TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    filter_upwards [hF_ae, hG_ae] with z hFz hGz
    simp only [hFz, hGz, Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_mul]; ring
  have hparseval : HasSum (fun ξ ↦ starRingEnd ℂ (UnitAddTorus.mFourierCoeff F ξ) *
      UnitAddTorus.mFourierCoeff G ξ) (∫ z, starRingEnd ℂ (F z) * G z ∂μ_pi) :=
    UnitAddTorus.hasSum_prod_mFourierCoeff F G
  rw [hint, ← (Equiv.neg (Fin n → ℤ)).hasSum_iff] at hparseval
  refine hparseval.congr_fun fun ξ ↦ ?_
  dsimp only [Function.comp_def]
  rw [Equiv.neg_apply, hF_coeff (-ξ), hG_coeff ξ, u.hermitian ξ, Complex.conj_conj]

/-- Convolution formula for the Fourier coefficients of `toL2 n u * toL2 n v`. -/
theorem mFourierCoeff_toL2_mul {n : ℕ} (u v : ToroidalSobolev n 0) (ζ : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) ζ =
      ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ) :=
  (hasSum_mFourierCoeff_toL2_mul u v ζ).tsum_eq.symm

private theorem ae_eq_zero_of_forall_mFourierCoeff_eq_zero {n : ℕ} {f : UnitAddTorus (Fin n) → ℝ}
    (hf : Integrable f (volume : Measure (UnitAddTorus (Fin n))))
    (h : ∀ ξ : Fin n → ℤ, UnitAddTorus.mFourierCoeff (fun z ↦ (f z : ℂ)) ξ = 0) :
    f =ᵐ[volume] 0 := by
  let fc : UnitAddTorus (Fin n) → ℂ := fun z ↦ (f z : ℂ)
  have hfc : Integrable fc volume := Complex.ofRealCLM.integrable_comp hf
  have hint (ψ : C(UnitAddTorus (Fin n), ℂ)) : Integrable (fun z ↦ ψ z • fc z) volume :=
    hfc.bdd_smul ‖ψ‖ ψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ContinuousMap.norm_coe_le_norm ψ z)
  let Lc : C(UnitAddTorus (Fin n), ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ z, ψ z • fc z
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [ContinuousMap.add_apply, add_smul]; exact integral_add (hint ψ₁) (hint ψ₂)
      map_smul' := fun c ψ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
    (∫ z, ‖fc z‖) fun ψ ↦ (norm_integral_le_of_norm_le (hfc.norm.const_mul ‖ψ‖)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ z) (norm_nonneg _))
      ).trans_eq (by rw [integral_const_mul, mul_comm])
  have hLc (ψ : C(UnitAddTorus (Fin n), ℂ)) : Lc ψ = ∫ z, ψ z • fc z := rfl
  have hspan : Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin n))) ≤
      LinearMap.ker Lc.toLinearMap :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun ξ ↦ LinearMap.mem_ker.2 <| by
      change ∫ z, UnitAddTorus.mFourier ξ z • fc z = 0
      simpa [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using h (-ξ)
  have htop := Submodule.topologicalClosure_minimal _ hspan Lc.isClosed_ker
  rw [UnitAddTorus.span_mFourier_closure_eq_top, top_le_iff] at htop
  refine hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let ψ : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hψ0 : ∫ z, ψ z • fc z = 0 := by
    rw [← hLc]; exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
  have hcast : ((∫ z, φ z • f z : ℝ) : ℂ) = ∫ z, ψ z • fc z := by
    simp_rw [ψ, fc, ContinuousMap.coe_mk, smul_eq_mul, ← Complex.ofReal_mul]
    exact integral_ofReal.symm
  exact Complex.ofReal_eq_zero.mp (hcast.trans hψ0)

/-- If `w : ToroidalSobolev n 0` has Fourier coefficients given by the convolution of `u` and `v`,
then `toL2 n w` agrees almost everywhere with the pointwise product `toL2 n u * toL2 n v`. -/
theorem toL2_eq_mul_ae_of_coeff_eq {n : ℕ} (u v w : ToroidalSobolev n 0)
    (hw : ∀ ζ : Fin n → ℤ, w.coeff ζ = ∑' ξ : Fin n → ℤ, u.coeff ξ * v.coeff (ζ - ξ)) :
    (toL2 n w : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] fun z ↦ toL2 n u z * toL2 n v z := by
  have hw_int : Integrable (toL2 n w) volume := (Lp.memLp (toL2 n w)).integrable one_le_two
  have huv_int : Integrable (fun z ↦ toL2 n u z * toL2 n v z) volume :=
    (Lp.memLp (toL2 n u)).integrable_mul (Lp.memLp (toL2 n v))
  have hwc : Integrable (fun z ↦ (toL2 n w z : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hw_int
  have huvc : Integrable (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp huv_int
  have hdiff := ae_eq_zero_of_forall_mFourierCoeff_eq_zero (hw_int.sub huv_int) fun ζ ↦ by
    have hsub : (fun z : UnitAddTorus (Fin n) ↦
        ((((toL2 n w : UnitAddTorus (Fin n) → ℝ) -
          fun z ↦ toL2 n u z * toL2 n v z) z : ℝ) : ℂ)) =
        (fun z ↦ (toL2 n w z : ℂ)) + -(fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) := by
      ext z; simp [sub_eq_add_neg]
    rw [hsub, UnitAddTorus.mFourierCoeff_add hwc huvc.neg]
    have hneg : UnitAddTorus.mFourierCoeff
        (-(fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ))) ζ =
        -UnitAddTorus.mFourierCoeff (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) ζ := by
      simpa using UnitAddTorus.mFourierCoeff_smul (-1 : ℂ)
        (fun z ↦ ((toL2 n u z * toL2 n v z : ℝ) : ℂ)) ζ
    rw [hneg, mFourierCoeff_toL2, mFourierCoeff_toL2_mul, hw ζ, add_neg_cancel]
  filter_upwards [hdiff] with z hz; exact sub_eq_zero.mp hz

/-- Almost-everywhere compatibility of `sobolevMulSub` with pointwise multiplication in `L²`
when `0 ≤ s₁`, `0 ≤ s₂`, and `0 ≤ s₁ + s₂ - n / 2`. -/
theorem toL2_inclusion_sobolevMulSub {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsub : s₂ < (n : ℝ) / 2) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (ht : 0 ≤ s₁ + s₂ - (n : ℝ) / 2) (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) :
    (toL2 n (inclusion ht (sobolevMulSub hn hs₁₂ hpos hsub u v)) :
        UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ toL2 n (inclusion hs₁ u) z * toL2 n (inclusion hs₂ v) z :=
  toL2_eq_mul_ae_of_coeff_eq (inclusion hs₁ u) (inclusion hs₂ v)
    (inclusion ht (sobolevMulSub hn hs₁₂ hpos hsub u v)) fun ζ ↦ by simp

/-- Almost-everywhere compatibility of `sobolevMulSuper` with pointwise multiplication in `L²`
when `0 ≤ s₁` and `0 ≤ s₂`. -/
theorem toL2_inclusion_sobolevMulSuper {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
    (hpos : 0 < s₁ + s₂) (hsup : (n : ℝ) / 2 < s₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (u : ToroidalSobolev n s₁) (v : ToroidalSobolev n s₂) :
    (toL2 n (inclusion hs₁ (sobolevMulSuper hn hs₁₂ hpos hsup u v)) :
        UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ toL2 n (inclusion hs₁ u) z * toL2 n (inclusion hs₂ v) z :=
  toL2_eq_mul_ae_of_coeff_eq (inclusion hs₁ u) (inclusion hs₂ v)
    (inclusion hs₁ (sobolevMulSuper hn hs₁₂ hpos hsup u v)) fun ζ ↦ by simp

/-- On `ToroidalSobolev n 0`, `mulSmooth` coincides with almost-everywhere pointwise
multiplication by `φ` under `toL2`. -/
theorem toL2_mulSmooth_zero (n : ℕ) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (w : ToroidalSobolev n 0) :
    (toL2 n (mulSmooth n 0 hφ w) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ φ z * toL2 n w z := by
  have hφ_cont : Continuous φ := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.comp (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hφ)
  let φC : C(UnitAddTorus (Fin n), ℝ) := ⟨φ, hφ_cont⟩
  let φL2 : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n))) := φC.toLp 2 volume ℝ
  have hφ_ae : (φL2 : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume] φ :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume φC
  let uφ : ToroidalSobolev n 0 := (toL2 n).symm φL2
  have huφ_coeff (ξ : Fin n → ℤ) :
      uφ.coeff ξ = UnitAddTorus.mFourierCoeff (fun z ↦ (φ z : ℂ)) ξ := by
    rw [toL2_symm_coeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    exact integral_congr_ae (hφ_ae.mono fun z hz ↦ by simp [hz])
  have hprod := toL2_eq_mul_ae_of_coeff_eq uφ w (mulSmooth n 0 hφ w) fun ζ ↦ by simp [huφ_coeff]
  have htoL2_uφ : toL2 n uφ = φL2 := (toL2 n).apply_symm_apply φL2
  filter_upwards [hprod, hφ_ae] with z hz1 hz2; rw [hz1, htoL2_uφ, hz2]

/-- Almost-everywhere compatibility of `mulSmooth` with pointwise multiplication in `L²`
for `0 ≤ s`. -/
theorem toL2_inclusion_mulSmooth {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {φ : UnitAddTorus (Fin n) → ℝ}
    (hφ : (fun z ↦ (φ z : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (u : ToroidalSobolev n s) :
    (toL2 n (inclusion hs (mulSmooth n s hφ u)) : UnitAddTorus (Fin n) → ℝ) =ᵐ[volume]
      fun z ↦ φ z * toL2 n (inclusion hs u) z := by
  rw [mulSmooth_inclusion_comm hs hφ u]; exact toL2_mulSmooth_zero n hφ (inclusion hs u)

end L2Product

end UnitAddTorus
