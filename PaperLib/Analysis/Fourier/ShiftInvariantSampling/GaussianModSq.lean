module

public import PaperLib.Analysis.Fourier.ShiftInvariantSampling.GaussianSpace

/-!
# Modulus-Squared Closure and Hermite Derivative Identity in Gaussian Shift-Invariant Spaces

Integer convolution coefficients for `|f|^2` in `V^∞_{β, λ}`, polynomial-growth and `ℓ^∞(ℤ)`
preservation, modulus-squared closure into `V^∞_{β/2, 2λ}`, the Fourier involution product
identity, and the Hermite derivative-squared identity.

## Main declarations

* `PaperLib.Real.seqConvInt`: convolution of `ℤ`-indexed complex sequences.
* `PaperLib.Real.gaussianModSqCoeff`: Gaussian-weighted convolution coefficients for `|f|^2`.
* `PaperLib.Real.hasPolyGrowthSeq_gaussianModSqCoeff`,
  `PaperLib.Real.memℓp_infty_gaussianModSqCoeff`: growth and `ℓ^∞(ℤ)` preservation for
  `gaussianModSqCoeff`.
* `PaperLib.Real.norm_sq_gaussianShiftSeries_eq`, `PaperLib.Real.norm_sq_gaussianShiftSeries_mem`:
  modulus-squared identity and membership in `V^∞_{β/2, 2λ}`.
* `PaperLib.Real.norm_sq_deriv_gaussianShiftSeries_div`,
  `PaperLib.Real.norm_sq_deriv_gaussianShiftSeries_div_real`: Hermite derivative-squared
  identity.
* `PaperLib.Complex.gaussianFourierEntire_gaussianModSqCoeff`: Fourier involution product
  identity `R(z) = C(z) C^♮(z)`.

## References

* K. Gröchenig, J. L. Romero, and J. Stöckler, *Sampling theorems for shift-invariant spaces,
  Gabor frames, and totally positive functions*, Invent. Math. **211** (2018), no. 3,
  1119–1148, `doi:10.1007/s00222-017-0760-2`.
* G. Ascensi, Y. Lyubarskii, and K. Seip, *Phase space distribution of Gabor expansions*,
  Appl. Comput. Harmon. Anal. **26** (2009), no. 2, 277–282, `doi:10.1016/j.acha.2008.07.005`.
* K. Gröchenig, *Foundations of Time–Frequency Analysis*, Applied and Numerical Harmonic
  Analysis, Birkhäuser, 2001, `doi:10.1007/978-1-4612-0003-1`.
-/

public section

open scoped Topology ENNReal

namespace PaperLib.Real

open _root_.Complex _root_.Real Filter Set

/-- Convolution of two `ℤ`-indexed complex sequences: `(a * b)(m) = ∑' k, a k * b (m - k)`. -/
noncomputable def seqConvInt (a b : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑' k : ℤ, a k * b (m - k)

theorem seqConvInt_def (a b : ℤ → ℂ) (m : ℤ) :
    seqConvInt a b m = ∑' k : ℤ, a k * b (m - k) := by rfl

/-- Coefficient sequence for `|gaussianShiftSeries β lam c|^2` in `V^∞_{β/2, 2λ}`. -/
noncomputable def gaussianModSqCoeff (β lam : ℝ) (c : ℤ → ℂ) (m : ℤ) : ℂ :=
  seqConvInt
    (fun k ↦ c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ))
    (fun k ↦ starRingEnd ℂ (c k) * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) m *
    ((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ)

theorem gaussianModSqCoeff_def (β lam : ℝ) (c : ℤ → ℂ) (m : ℤ) :
    gaussianModSqCoeff β lam c m =
      seqConvInt
        (fun k ↦ c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ))
        (fun k ↦ starRingEnd ℂ (c k) * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) m *
        ((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ) := by rfl

private lemma gaussian_conv_exp_identity (a : ℝ) (m k : ℤ) :
    -a * (k : ℝ) ^ 2 + (-a * ((m - k : ℤ) : ℝ) ^ 2) + a * (m : ℝ) ^ 2 / 2 =
      -(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2 := by
  push_cast
  ring

private lemma summable_exp_neg_sub_two_mul (a : ℝ) (ha : 0 < a) (m : ℤ) :
    Summable fun k : ℤ ↦ Real.exp (-a * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
  have h := PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq two_ne_zero ha 0 (m : ℝ)
  simpa using h

private lemma summable_exp_neg_sub_two_mul_le (a : ℝ) (m : ℤ) :
    ∑' k : ℤ, Real.exp (-a * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) ≤
      (∑' k : ℤ, Real.exp (-4 * a * (k : ℝ) ^ 2)) +
        ∑' k : ℤ, Real.exp (-a * (1 - 2 * (k : ℝ)) ^ 2) := by
  rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have h_eq : (fun k : ℤ ↦ Real.exp (-a * (((2 * r : ℤ) : ℝ) - 2 * (k : ℝ)) ^ 2)) =
        fun k : ℤ ↦ Real.exp (-4 * a * ((r - k : ℤ) : ℝ) ^ 2) := by
      ext k; congr 1; push_cast; ring
    rw [h_eq]
    have hshift : (∑' k : ℤ, Real.exp (-4 * a * ((r - k : ℤ) : ℝ) ^ 2)) =
        ∑' j : ℤ, Real.exp (-4 * a * (j : ℝ) ^ 2) :=
      (Equiv.subLeft r).tsum_eq fun j ↦ Real.exp (-4 * a * (j : ℝ) ^ 2)
    rw [hshift]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  · have h_eq : (fun k : ℤ ↦ Real.exp (-a * (((2 * r + 1 : ℤ) : ℝ) - 2 * (k : ℝ)) ^ 2)) =
        fun k : ℤ ↦ Real.exp (-a * (1 - 2 * ((k - r : ℤ) : ℝ)) ^ 2) := by
      ext k; congr 1; push_cast; ring
    rw [h_eq]
    have hshift : (∑' k : ℤ, Real.exp (-a * (1 - 2 * ((k - r : ℤ) : ℝ)) ^ 2)) =
        ∑' j : ℤ, Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2) :=
      (Equiv.subRight r).tsum_eq fun j ↦ Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)
    rw [hshift]
    exact le_add_of_nonneg_left (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

private lemma summable_gaussianModSqCoeff_terms {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (m : ℤ) :
    Summable fun k : ℤ ↦
      ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
        (starRingEnd ℂ (c (m - k)) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖ := by
  obtain ⟨C, hC, N, hbound⟩ := PaperLib.Complex.hasPolyGrowthSeq_iff.1 hc
  let a : ℝ := lam * β ^ 2
  have ha : 0 < a := mul_pos hlam (sq_pos_of_pos hβ)
  have hdom :=
    (PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq
      two_ne_zero (half_pos ha) (2 * N) (m : ℝ)).mul_left
      (C ^ 2 * Real.exp (-a * (m : ℝ) ^ 2 / 2) * (1 + |(m : ℝ)|) ^ N)
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hnorm_mk : ‖c (m - k)‖ ≤ C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N := by
    have habs : |((m - k : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(k : ℝ)| := by push_cast; exact abs_sub _ _
    exact (hbound (m - k)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) N) hC)
  have hpol : (1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N ≤
      (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N) := by
    have hkm : 1 + |(m : ℝ)| + |(k : ℝ)| ≤ (1 + |(m : ℝ)|) * (1 + |(k : ℝ)|) := by
      nlinarith [abs_nonneg (m : ℝ), abs_nonneg (k : ℝ)]
    have hkm_pow : (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N ≤
        (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkm N
    calc (1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N
        ≤ (1 + |(k : ℝ)|) ^ N * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ N) := by gcongr
      _ = (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N) := by rw [two_mul, pow_add]; ring
  have hexp_eq : Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) =
      Real.exp (-a * (m : ℝ) ^ 2 / 2) * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
    Complex.norm_conj]
  calc ‖c k‖ * Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) *
        (‖c (m - k)‖ * Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2))
      = (‖c k‖ * ‖c (m - k)‖) *
          (Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2)) := by
        have ha1 : -lam * β ^ 2 = -a := by dsimp [a]; ring
        rw [ha1]; ring
    _ ≤ (C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N)) *
          (Real.exp (-a * (m : ℝ) ^ 2 / 2) *
            Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2)) := by
          rw [hexp_eq]
          exact mul_le_mul (mul_le_mul (hbound k) hnorm_mk (norm_nonneg _)
            (mul_nonneg hC (by positivity))) le_rfl (by positivity) (by positivity)
    _ ≤ (C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N))) *
          (Real.exp (-a * (m : ℝ) ^ 2 / 2) *
            Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2)) := by
          have hsq : C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N) ≤
              C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N)) := by
            calc C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N)
                = C ^ 2 * ((1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N) := by ring
              _ ≤ C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N)) := by gcongr
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = C ^ 2 * Real.exp (-a * (m : ℝ) ^ 2 / 2) * (1 + |(m : ℝ)|) ^ N *
          ((1 + |(k : ℝ)|) ^ (2 * N) * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2)) := by
        ring

private lemma tsum_one_add_abs_pow_mul_exp_neg_sub_two_mul_le (a : ℝ) (ha : 0 < a) (N : ℕ)
    (m : ℤ) :
    ∑' k : ℤ, (1 + |(k : ℝ)|) ^ (2 * N) * Real.exp (-a * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) ≤
      (1 + |(m : ℝ)|) ^ (2 * N) *
        ((∑' j : ℤ, (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)) +
          ∑' j : ℤ, (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)) := by
  have hS0 : Summable fun j : ℤ ↦
      (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2) := by
    simpa [mul_assoc] using
      PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq
        one_ne_zero (by positivity : 0 < 4 * a) (2 * N) 0
  have hS1 : Summable fun j : ℤ ↦
      (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2) :=
    PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq two_ne_zero ha (2 * N) 1
  let K0 : ℝ := ∑' j : ℤ, (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)
  let K1 : ℝ := ∑' j : ℤ, (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)
  have hK0_nn : 0 ≤ K0 := tsum_nonneg fun _ ↦ by positivity
  have hK1_nn : 0 ≤ K1 := tsum_nonneg fun _ ↦ by positivity
  let g : ℤ → ℝ := fun k ↦
    (1 + |(k : ℝ)|) ^ (2 * N) * Real.exp (-a * ((m : ℝ) - 2 * (k : ℝ)) ^ 2)
  have hg_sum : Summable g :=
    PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq two_ne_zero ha (2 * N) (m : ℝ)
  have hbound_shift : ∀ r j : ℤ,
      (1 + |((r - j : ℤ) : ℝ)|) ^ (2 * N) ≤
        (1 + |(r : ℝ)|) ^ (2 * N) * (1 + |(j : ℝ)|) ^ (2 * N) := by
    intro r j
    have h1 : 1 + |((r - j : ℤ) : ℝ)| ≤ (1 + |(r : ℝ)|) * (1 + |(j : ℝ)|) := by
      have habs : |((r - j : ℤ) : ℝ)| ≤ |(r : ℝ)| + |(j : ℝ)| := by push_cast; exact abs_sub _ _
      nlinarith [abs_nonneg (r : ℝ), abs_nonneg (j : ℝ)]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hr_le : 1 + |(r : ℝ)| ≤ 1 + |((2 * r : ℤ) : ℝ)| := by
      have h1 : |(r : ℝ)| ≤ |((2 * r : ℤ) : ℝ)| := by
        rw [Int.cast_mul, abs_mul, Int.cast_ofNat, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg (r : ℝ)]
      linarith
    have heven : ∀ j : ℤ, g (r - j) =
        (1 + |((r - j : ℤ) : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2) := by
      intro j; dsimp [g]; congr 2; push_cast; ring
    have hsum_even : ∑' k : ℤ, g k = ∑' j : ℤ, g (r - j) := ((Equiv.subLeft r).tsum_eq g).symm
    have h_le : ∀ j : ℤ, g (r - j) ≤ (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) *
        ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)) := by
      intro j; rw [heven j]
      calc (1 + |((r - j : ℤ) : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)
          ≤ ((1 + |(r : ℝ)|) ^ (2 * N) * (1 + |(j : ℝ)|) ^ (2 * N)) *
              Real.exp (-4 * a * (j : ℝ) ^ 2) := by gcongr; exact hbound_shift r j
        _ ≤ ((1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) * (1 + |(j : ℝ)|) ^ (2 * N)) *
              Real.exp (-4 * a * (j : ℝ) ^ 2) := by gcongr
        _ = (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) *
              ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)) := by ring
    have hsum_lhs : Summable fun j : ℤ ↦ g (r - j) := (Equiv.subLeft r).summable_iff.2 hg_sum
    change ∑' k : ℤ, g k ≤ (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) * (K0 + K1)
    rw [hsum_even]
    calc _ ≤ ∑' j : ℤ, (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) *
            ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * a * (j : ℝ) ^ 2)) :=
          hsum_lhs.tsum_le_tsum h_le (hS0.mul_left _)
      _ = (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) * K0 := tsum_mul_left
      _ ≤ (1 + |((2 * r : ℤ) : ℝ)|) ^ (2 * N) * (K0 + K1) := by
          gcongr; exact le_add_of_nonneg_right hK1_nn
  · have hr_le : 1 + |(r : ℝ)| ≤ 1 + |((2 * r + 1 : ℤ) : ℝ)| := by
      have h1 : |(r : ℝ)| ≤ |((2 * r + 1 : ℤ) : ℝ)| := by
        push_cast
        rcases le_or_gt r 0 with hr | hr
        · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
          rcases eq_or_lt_of_le hr' with h0 | hneg
          · simp [h0]
          · have hr1 : r ≤ -1 := Int.le_sub_one_of_lt (by exact_mod_cast hneg)
            have hr_real : (r : ℝ) ≤ -1 := by exact_mod_cast hr1
            rw [abs_of_neg hneg, abs_of_neg (by linarith)]; linarith
        · have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
          rw [abs_of_pos hr', abs_of_pos (by linarith)]; linarith
      linarith
    have hodd : ∀ j : ℤ, g (j + r) =
        (1 + |((r - (-j) : ℤ) : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2) := by
      intro j; dsimp [g]; rw [show j + r = r - (-j) by ring]; congr 2; push_cast; ring
    have hsum_odd : ∑' k : ℤ, g k = ∑' j : ℤ, g (j + r) := ((Equiv.addRight r).tsum_eq g).symm
    have h_le : ∀ j : ℤ, g (j + r) ≤ (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) *
        ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)) := by
      intro j; rw [hodd j]
      have hadd := hbound_shift r (-j); simp only [Int.cast_neg, abs_neg] at hadd
      calc (1 + |((r - (-j) : ℤ) : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)
          ≤ ((1 + |(r : ℝ)|) ^ (2 * N) * (1 + |(j : ℝ)|) ^ (2 * N)) *
              Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2) := by gcongr
        _ ≤ ((1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) * (1 + |(j : ℝ)|) ^ (2 * N)) *
              Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2) := by gcongr
        _ = (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) *
              ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)) := by ring
    have hsum_lhs : Summable fun j : ℤ ↦ g (j + r) := (Equiv.addRight r).summable_iff.2 hg_sum
    change ∑' k : ℤ, g k ≤ (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) * (K0 + K1)
    rw [hsum_odd]
    calc _ ≤ ∑' j : ℤ, (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) *
            ((1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-a * (1 - 2 * (j : ℝ)) ^ 2)) :=
          hsum_lhs.tsum_le_tsum h_le (hS1.mul_left _)
      _ = (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) * K1 := tsum_mul_left
      _ ≤ (1 + |((2 * r + 1 : ℤ) : ℝ)|) ^ (2 * N) * (K0 + K1) := by
          gcongr; exact le_add_of_nonneg_left hK0_nn

/-- `gaussianModSqCoeff β lam c` inherits polynomial growth from `c`. -/
theorem hasPolyGrowthSeq_gaussianModSqCoeff {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) :
    PaperLib.Complex.HasPolyGrowthSeq (gaussianModSqCoeff β lam c) := by
  rcases PaperLib.Complex.hasPolyGrowthSeq_iff.1 hc with ⟨C, hC, N, hbound⟩
  let a : ℝ := lam * β ^ 2
  have ha : 0 < a := mul_pos hlam (sq_pos_of_pos hβ)
  let K0 : ℝ := ∑' j : ℤ, (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-4 * (a / 2) * (j : ℝ) ^ 2)
  let K1 : ℝ := ∑' j : ℤ,
    (1 + |(j : ℝ)|) ^ (2 * N) * Real.exp (-(a / 2) * (1 - 2 * (j : ℝ)) ^ 2)
  let M : ℝ := C ^ 2 * (K0 + K1)
  have hMK : M = C ^ 2 * (K0 + K1) := rfl
  refine PaperLib.Complex.hasPolyGrowthSeq_iff.2 ⟨M, by positivity, 3 * N, fun m ↦ ?_⟩
  have hterm_summable := summable_gaussianModSqCoeff_terms hβ hlam hc m
  have hexp_pos : 0 ≤ Real.exp (a * (m : ℝ) ^ 2 / 2) := (Real.exp_pos _).le
  let g : ℤ → ℝ := fun k ↦
    (1 + |(k : ℝ)|) ^ (2 * N) * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2)
  have hg_sum : Summable g :=
    PaperLib.Complex.summable_one_add_abs_pow_mul_exp_neg_sub_sq
      two_ne_zero (half_pos ha) (2 * N) (m : ℝ)
  have hterm_le : ∀ k : ℤ,
      ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
        (starRingEnd ℂ (c (m - k)) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖ *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) ≤
        C ^ 2 * (1 + |(m : ℝ)|) ^ N * g k := by
    intro k
    have hnorm_mk : ‖c (m - k)‖ ≤ C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N := by
      have habs : |((m - k : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(k : ℝ)| := by push_cast; exact abs_sub _ _
      exact (hbound (m - k)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) N) hC)
    have hpol : (1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N ≤
        (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N) := by
      have hkm : 1 + |(m : ℝ)| + |(k : ℝ)| ≤ (1 + |(m : ℝ)|) * (1 + |(k : ℝ)|) := by
        nlinarith [abs_nonneg (m : ℝ), abs_nonneg (k : ℝ)]
      have hkm_pow : (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N ≤
          (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkm N
      calc (1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N
          ≤ (1 + |(k : ℝ)|) ^ N * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ N) := by gcongr
        _ = (1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N) := by rw [two_mul, pow_add]; ring
    have hexp_eq : Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) *
        Real.exp (a * (m : ℝ) ^ 2 / 2) =
        Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, gaussian_conv_exp_identity]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
      Complex.norm_conj]
    calc ‖c k‖ * Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) *
          (‖c (m - k)‖ * Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2)) *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2)
        = (‖c k‖ * ‖c (m - k)‖) *
            (Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) *
              Real.exp (a * (m : ℝ) ^ 2 / 2)) := by
          have ha1 : -lam * β ^ 2 = -a := by dsimp [a]; ring
          have ha2 : lam * β ^ 2 = a := rfl
          rw [ha1, ha2]; ring
      _ ≤ (C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N)) *
            Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
          rw [hexp_eq]
          exact mul_le_mul (mul_le_mul (hbound k) hnorm_mk (norm_nonneg _)
            (mul_nonneg hC (by positivity))) le_rfl (by positivity) (by positivity)
      _ ≤ (C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N))) *
            Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
          have hsq : C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N) ≤
              C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N)) := by
            calc C * (1 + |(k : ℝ)|) ^ N * (C * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N)
                = C ^ 2 * ((1 + |(k : ℝ)|) ^ N * (1 + |(m : ℝ)| + |(k : ℝ)|) ^ N) := by ring
              _ ≤ C ^ 2 * ((1 + |(m : ℝ)|) ^ N * (1 + |(k : ℝ)|) ^ (2 * N)) := by gcongr
          exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = C ^ 2 * (1 + |(m : ℝ)|) ^ N * g k := by dsimp [g]; ring
  have hg_tsum_le : ∑' k : ℤ, g k ≤ (1 + |(m : ℝ)|) ^ (2 * N) * (K0 + K1) :=
    tsum_one_add_abs_pow_mul_exp_neg_sub_two_mul_le (a / 2) (half_pos ha) N m
  have hm_pow : (1 + |(m : ℝ)|) ^ N * (1 + |(m : ℝ)|) ^ (2 * N) =
      (1 + |(m : ℝ)|) ^ (3 * N) := by
    rw [← pow_add, show N + 2 * N = 3 * N by ring]
  rw [gaussianModSqCoeff_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos]
  calc ‖seqConvInt (fun k ↦ c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ))
          (fun k ↦ starRingEnd ℂ (c k) *
            ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) m‖ *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2)
      ≤ (∑' k : ℤ,
          ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
            (starRingEnd ℂ (c (m - k)) *
              ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖) *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) := by
        gcongr; exact norm_tsum_le_tsum_norm hterm_summable
    _ = ∑' k : ℤ,
          ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
            (starRingEnd ℂ (c (m - k)) *
              ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖ *
            Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) := tsum_mul_right.symm
    _ ≤ ∑' k : ℤ, C ^ 2 * (1 + |(m : ℝ)|) ^ N * g k :=
        (hterm_summable.mul_right _).tsum_le_tsum hterm_le (hg_sum.mul_left _)
    _ = C ^ 2 * (1 + |(m : ℝ)|) ^ N * ∑' k : ℤ, g k := tsum_mul_left
    _ ≤ C ^ 2 * (1 + |(m : ℝ)|) ^ N * ((1 + |(m : ℝ)|) ^ (2 * N) * (K0 + K1)) := by gcongr
    _ = M * (1 + |(m : ℝ)|) ^ (3 * N) := by rw [hMK, ← hm_pow]; ring

/-- If `c ∈ ℓ^∞(ℤ)`, then `gaussianModSqCoeff β lam c ∈ ℓ^∞(ℤ)`. -/
theorem memℓp_infty_gaussianModSqCoeff {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : Memℓp c ∞) :
    Memℓp (gaussianModSqCoeff β lam c) ∞ := by
  let clp : lp (fun _ : ℤ ↦ ℂ) ∞ := ⟨c, hc⟩
  have hbound : ∀ k : ℤ, ‖c k‖ ≤ ‖clp‖ := fun k ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero clp k
  let a : ℝ := lam * β ^ 2
  have ha : 0 < a := mul_pos hlam (sq_pos_of_pos hβ)
  let B : ℝ := (∑' k : ℤ, Real.exp (-4 * (a / 2) * (k : ℝ) ^ 2)) +
    ∑' k : ℤ, Real.exp (-(a / 2) * (1 - 2 * (k : ℝ)) ^ 2)
  refine memℓp_infty ⟨‖clp‖ ^ 2 * B, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hterm_summable :=
    summable_gaussianModSqCoeff_terms hβ hlam
      (PaperLib.Complex.HasPolyGrowthSeq.of_memℓp_infty hc) m
  have hexp_pos : 0 ≤ Real.exp (a * (m : ℝ) ^ 2 / 2) := (Real.exp_pos _).le
  have hterm_le : ∀ k : ℤ,
      ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
        (starRingEnd ℂ (c (m - k)) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖ *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) ≤
        ‖clp‖ ^ 2 * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
    intro k
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _),
      Complex.norm_conj]
    have hexp_eq : Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) *
        Real.exp (a * (m : ℝ) ^ 2 / 2) =
        Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, gaussian_conv_exp_identity]
    calc ‖c k‖ * Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) *
          (‖c (m - k)‖ * Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2)) *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2)
        = (‖c k‖ * ‖c (m - k)‖) *
            (Real.exp (-a * (k : ℝ) ^ 2) * Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) *
              Real.exp (a * (m : ℝ) ^ 2 / 2)) := by
          have ha1 : -lam * β ^ 2 = -a := by dsimp [a]; ring
          have ha2 : lam * β ^ 2 = a := rfl
          rw [ha1, ha2]; ring
      _ ≤ (‖clp‖ * ‖clp‖) * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by
          rw [hexp_eq]
          exact mul_le_mul (mul_le_mul (hbound k) (hbound (m - k)) (norm_nonneg _)
            (norm_nonneg _)) le_rfl (by positivity) (by positivity)
      _ = ‖clp‖ ^ 2 * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := by simp only [sq]
  have hsum_exp : Summable fun k : ℤ ↦ Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) :=
    summable_exp_neg_sub_two_mul (a / 2) (half_pos ha) m
  change ‖gaussianModSqCoeff β lam c m‖ ≤ ‖clp‖ ^ 2 * B
  rw [gaussianModSqCoeff_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos]
  calc ‖seqConvInt (fun k ↦ c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ))
          (fun k ↦ starRingEnd ℂ (c k) *
            ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) m‖ *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2)
      ≤ (∑' k : ℤ,
          ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
            (starRingEnd ℂ (c (m - k)) *
              ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖) *
          Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) := by
        gcongr; exact norm_tsum_le_tsum_norm hterm_summable
    _ = ∑' k : ℤ,
          ‖(c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
            (starRingEnd ℂ (c (m - k)) *
              ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))‖ *
            Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) := tsum_mul_right.symm
    _ ≤ ∑' k : ℤ, ‖clp‖ ^ 2 * Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) :=
        (hterm_summable.mul_right _).tsum_le_tsum hterm_le (hsum_exp.mul_left _)
    _ = ‖clp‖ ^ 2 * ∑' k : ℤ, Real.exp (-(a / 2) * ((m : ℝ) - 2 * (k : ℝ)) ^ 2) := tsum_mul_left
    _ ≤ ‖clp‖ ^ 2 * B := by gcongr; exact summable_exp_neg_sub_two_mul_le (a / 2) m

private def cauchyProdEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

lemma tsum_mul_tsum_eq_tsum_seqConvInt {u v : ℤ → ℂ}
    (hu : Summable fun k ↦ ‖u k‖) (hv : Summable fun j ↦ ‖v j‖) :
    (∑' k : ℤ, u k) * (∑' j : ℤ, v j) = ∑' m : ℤ, ∑' k : ℤ, u k * v (m - k) := by
  have huv : Summable fun p : ℤ × ℤ ↦ u p.1 * v p.2 := summable_mul_of_summable_norm hu hv
  have huv_e : Summable fun q : ℤ × ℤ ↦ u q.2 * v (q.1 - q.2) := by
    simpa [Function.comp_def, cauchyProdEquiv] using cauchyProdEquiv.symm.summable_iff.2 huv
  rw [tsum_mul_tsum_of_summable_norm hu hv, ← cauchyProdEquiv.symm.tsum_eq]
  change ∑' q : ℤ × ℤ, u q.2 * v (q.1 - q.2) = _
  rw [huv_e.tsum_prod]

private lemma tsum_cross_mul_eq_tsum_int {u v : ℤ → ℂ}
    (hu : Summable fun k ↦ ‖u k‖) (hv : Summable fun j ↦ ‖v j‖)
    (hku : Summable fun k : ℤ ↦ ‖(k : ℂ) * u k‖)
    (hjv : Summable fun j : ℤ ↦ ‖(j : ℂ) * v j‖) :
    (∑' k : ℤ, (k : ℂ) * u k) * (∑' j : ℤ, v j) +
        (∑' j : ℤ, (j : ℂ) * v j) * (∑' k : ℤ, u k) =
      ∑' n : ℤ, ∑' k : ℤ, (n : ℂ) * (u k * v (n - k)) := by
  have hp1 : Summable fun p : ℤ × ℤ ↦ ((p.1 : ℂ) * u p.1) * v p.2 :=
    summable_mul_of_summable_norm hku hv
  have hp2 : Summable fun p : ℤ × ℤ ↦ u p.1 * ((p.2 : ℂ) * v p.2) :=
    summable_mul_of_summable_norm hu hjv
  have hp_sum : Summable fun p : ℤ × ℤ ↦ ((p.1 : ℂ) + (p.2 : ℂ)) * (u p.1 * v p.2) :=
    (hp1.add hp2).congr fun p ↦ by ring
  have hp_e : Summable fun q : ℤ × ℤ ↦ (q.1 : ℂ) * (u q.2 * v (q.1 - q.2)) := by
    have h := cauchyProdEquiv.symm.summable_iff.2 hp_sum
    refine h.congr fun q ↦ ?_
    dsimp [cauchyProdEquiv]; push_cast; ring
  rw [tsum_mul_tsum_of_summable_norm hku hv, mul_comm (∑' j : ℤ, (j : ℂ) * v j),
    tsum_mul_tsum_of_summable_norm hu hjv, ← hp1.tsum_add hp2]
  have hsum_eq :
      (∑' p : ℤ × ℤ, (((p.1 : ℂ) * u p.1) * v p.2 + u p.1 * ((p.2 : ℂ) * v p.2))) =
        ∑' p : ℤ × ℤ, ((p.1 : ℂ) + (p.2 : ℂ)) * (u p.1 * v p.2) :=
    tsum_congr fun p ↦ by ring
  rw [hsum_eq, ← cauchyProdEquiv.symm.tsum_eq]
  have hsum_e :
      (∑' q : ℤ × ℤ,
          (((cauchyProdEquiv.symm q).1 : ℂ) + ((cauchyProdEquiv.symm q).2 : ℂ)) *
            (u (cauchyProdEquiv.symm q).1 * v (cauchyProdEquiv.symm q).2)) =
        ∑' q : ℤ × ℤ, (q.1 : ℂ) * (u q.2 * v (q.1 - q.2)) := by
    refine tsum_congr fun q ↦ ?_
    dsimp [cauchyProdEquiv]; push_cast; ring
  rw [hsum_e, hp_e.tsum_prod]

/-- Bilinear product expansion
`gaussianShiftSeries β lam c₁ x * conj (gaussianShiftSeries β lam c₂ x)`
expressed in `V^∞_{β/2, 2λ}`. -/
private lemma gaussianShiftSeries_mul_conj_eq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c₁ c₂ : ℤ → ℂ} (hc₁ : PaperLib.Complex.HasPolyGrowthSeq c₁)
    (hc₂ : PaperLib.Complex.HasPolyGrowthSeq c₂) (x : ℝ) :
    gaussianShiftSeries β lam c₁ x * starRingEnd ℂ (gaussianShiftSeries β lam c₂ x) =
      gaussianShiftSeries (β / 2) (2 * lam)
        (fun m ↦ seqConvInt
          (fun k ↦ c₁ k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ))
          (fun k ↦ starRingEnd ℂ (c₂ k) * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) m *
            ((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ)) x := by
  let u : ℤ → ℂ := fun k ↦ c₁ k * ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ)
  let v : ℤ → ℂ := fun j ↦
    starRingEnd ℂ (c₂ j) * ((Real.exp (-lam * (x - β * (j : ℝ)) ^ 2) : ℝ) : ℂ)
  have hu : Summable fun k ↦ ‖u k‖ := summable_norm_gaussianShiftSeries hβ hlam hc₁ x
  have hv : Summable fun j ↦ ‖v j‖ := summable_norm_gaussianShiftSeries hβ hlam hc₂.conj x
  rw [conj_gaussianShiftSeries, gaussianShiftSeries_def, gaussianShiftSeries_def]
  change (∑' k : ℤ, u k) * (∑' j : ℤ, v j) = _
  rw [tsum_mul_tsum_eq_tsum_seqConvInt hu hv, gaussianShiftSeries_def]
  refine tsum_congr fun m ↦ ?_
  have hterm : ∀ k : ℤ, u k * v (m - k) =
      ((c₁ k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
        (starRingEnd ℂ (c₂ (m - k)) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))) *
        (((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
          ((Real.exp (-(2 * lam) * (x - β / 2 * (m : ℝ)) ^ 2) : ℝ) : ℂ)) := by
    intro k
    dsimp [u, v]
    have hexp : ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
          ((Real.exp (-lam * (x - β * ((m - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
          (((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
            ((Real.exp (-(2 * lam) * (x - β / 2 * (m : ℝ)) ^ 2) : ℝ) : ℂ)) := by
      simp only [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; push_cast; ring
    calc c₁ k * ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (c₂ (m - k)) *
            ((Real.exp (-lam * (x - β * ((m - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ))
        = c₁ k * starRingEnd ℂ (c₂ (m - k)) *
            (((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
              ((Real.exp (-lam * (x - β * ((m - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hexp]; ring
  simp_rw [hterm, tsum_mul_right, seqConvInt_def]
  ring

/-- **Modulus-squared identity**: for `0 < β`, `0 < lam`, and polynomial-growth `c`,
`|f(x)| ^ 2 = gaussianShiftSeries (β / 2) (2 * lam) (gaussianModSqCoeff β lam c) x`. -/
theorem norm_sq_gaussianShiftSeries_eq {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (x : ℝ) :
    ((‖gaussianShiftSeries β lam c x‖ ^ 2 : ℝ) : ℂ) =
      gaussianShiftSeries (β / 2) (2 * lam) (gaussianModSqCoeff β lam c) x := by
  have hnorm : ((‖gaussianShiftSeries β lam c x‖ ^ 2 : ℝ) : ℂ) =
      gaussianShiftSeries β lam c x * starRingEnd ℂ (gaussianShiftSeries β lam c x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, gaussianShiftSeries_mul_conj_eq hβ hlam hc hc x]
  rfl

/-- **Modulus-squared closure in `V^∞`**: if `0 < β`, `0 < lam`, and `c ∈ ℓ^∞(ℤ)`, then
`x ↦ ‖gaussianShiftSeries β lam c x‖ ^ 2` belongs to `gaussianShiftSpace (β / 2) (2 * lam)`. -/
theorem norm_sq_gaussianShiftSeries_mem {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : Memℓp c ∞) :
    (fun x ↦ ((‖gaussianShiftSeries β lam c x‖ ^ 2 : ℝ) : ℂ)) ∈
      gaussianShiftSpace (β / 2) (2 * lam) := by
  refine mem_gaussianShiftSpace_iff.2
    ⟨gaussianModSqCoeff β lam c, memℓp_infty_gaussianModSqCoeff hβ hlam hc, funext fun x ↦ ?_⟩
  exact norm_sq_gaussianShiftSeries_eq hβ hlam
    (PaperLib.Complex.HasPolyGrowthSeq.of_memℓp_infty hc) x

/-- **Hermite derivative-squared identity** (complex-valued form):
for `0 < β`, `0 < lam`, and polynomial-growth `c`, expresses `‖f'(x)‖^2 / (4λ^2)` in terms of
`‖f(x)‖^2`, `‖ω(x)‖^2` (with coefficients `k c_k`), and a Gaussian shift series with coefficients
`n * gaussianModSqCoeff β lam c n`. -/
theorem norm_sq_deriv_gaussianShiftSeries_div {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (x : ℝ) :
    ((‖deriv (gaussianShiftSeries β lam c) x‖ ^ 2 / (4 * lam ^ 2) : ℝ) : ℂ) =
      ((x ^ 2 * ‖gaussianShiftSeries β lam c x‖ ^ 2 +
        β ^ 2 * ‖gaussianShiftSeries β lam (fun k ↦ (k : ℂ) * c k) x‖ ^ 2 : ℝ) : ℂ) -
        ((β * x : ℝ) : ℂ) *
          gaussianShiftSeries (β / 2) (2 * lam)
            (fun n ↦ (n : ℂ) * gaussianModSqCoeff β lam c n) x := by
  let f := gaussianShiftSeries β lam c x
  let ω := gaussianShiftSeries β lam (fun k ↦ (k : ℂ) * c k) x
  have hderiv : deriv (gaussianShiftSeries β lam c) x =
      ((2 * lam : ℝ) : ℂ) * ((β : ℂ) * ω - (x : ℂ) * f) :=
    deriv_gaussianShiftSeries hβ hlam hc x
  have hnorm_deriv : ‖deriv (gaussianShiftSeries β lam c) x‖ ^ 2 / (4 * lam ^ 2) =
      ‖(β : ℂ) * ω - (x : ℂ) * f‖ ^ 2 := by
    have h4 : (4 : ℝ) * lam ^ 2 ≠ 0 := by positivity
    have h2 : (2 * lam) ^ 2 = 4 * lam ^ 2 := by ring
    rw [hderiv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, h2]
    exact mul_div_cancel_left₀ _ h4
  have hnorm_sub : ((‖(β : ℂ) * ω - (x : ℂ) * f‖ ^ 2 : ℝ) : ℂ) =
      ((x ^ 2 * ‖f‖ ^ 2 + β ^ 2 * ‖ω‖ ^ 2 : ℝ) : ℂ) -
        ((β * x : ℝ) : ℂ) * (ω * starRingEnd ℂ f + starRingEnd ℂ ω * f) := by
    have hs : ((‖(β : ℂ) * ω - (x : ℂ) * f‖ ^ 2 : ℝ) : ℂ) =
        ((β : ℂ) * ω - (x : ℂ) * f) * starRingEnd ℂ ((β : ℂ) * ω - (x : ℂ) * f) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hf : ((‖f‖ ^ 2 : ℝ) : ℂ) = f * starRingEnd ℂ f := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hω : ((‖ω‖ ^ 2 : ℝ) : ℂ) = ω * starRingEnd ℂ ω := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hs]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hf, hω]
    push_cast
    ring
  have hcross : ω * starRingEnd ℂ f + starRingEnd ℂ ω * f =
      gaussianShiftSeries (β / 2) (2 * lam)
        (fun n ↦ (n : ℂ) * gaussianModSqCoeff β lam c n) x := by
    let u : ℤ → ℂ := fun k ↦ c k * ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ)
    let v : ℤ → ℂ := fun j ↦
      starRingEnd ℂ (c j) * ((Real.exp (-lam * (x - β * (j : ℝ)) ^ 2) : ℝ) : ℂ)
    have hu_sum : Summable fun k ↦ ‖u k‖ := summable_norm_gaussianShiftSeries hβ hlam hc x
    have hv_sum : Summable fun j ↦ ‖v j‖ := summable_norm_gaussianShiftSeries hβ hlam hc.conj x
    have hku_sum : Summable fun k : ℤ ↦ ‖(k : ℂ) * u k‖ := by
      have h := summable_norm_gaussianShiftSeries hβ hlam hc.mul_intCast x
      refine h.congr fun k ↦ ?_
      dsimp [u]; rw [mul_assoc]
    have hjv_sum : Summable fun j : ℤ ↦ ‖(j : ℂ) * v j‖ := by
      have h := summable_norm_gaussianShiftSeries hβ hlam hc.mul_intCast.conj x
      refine h.congr fun j ↦ ?_
      dsimp [v]; simp only [map_mul, map_intCast]; rw [mul_assoc]
    have hω_eq : ω = ∑' k : ℤ, (k : ℂ) * u k := by
      simp only [ω, gaussianShiftSeries_def, u, mul_assoc]
    have hf_conj : starRingEnd ℂ f = ∑' j : ℤ, v j := by
      rw [conj_gaussianShiftSeries, gaussianShiftSeries_def]
    have hf_eq : f = ∑' k : ℤ, u k := gaussianShiftSeries_def β lam c x
    have hω_conj : starRingEnd ℂ ω = ∑' j : ℤ, (j : ℂ) * v j := by
      rw [conj_gaussianShiftSeries]
      simp only [gaussianShiftSeries_def, map_mul, map_intCast, v, mul_assoc]
    rw [hω_conj, hω_eq, hf_conj, hf_eq,
      tsum_cross_mul_eq_tsum_int hu_sum hv_sum hku_sum hjv_sum, gaussianShiftSeries_def]
    refine tsum_congr fun n ↦ ?_
    have hterm : ∀ k : ℤ, (n : ℂ) * (u k * v (n - k)) =
        ((n : ℂ) * ((c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
          (starRingEnd ℂ (c (n - k)) *
            ((Real.exp (-lam * β ^ 2 * ((n - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ)))) *
          (((Real.exp (lam * β ^ 2 * (n : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
            ((Real.exp (-(2 * lam) * (x - β / 2 * (n : ℝ)) ^ 2) : ℝ) : ℂ)) := by
      intro k
      dsimp [u, v]
      have hexp : ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
            ((Real.exp (-lam * (x - β * ((n - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ) =
          ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) *
            ((Real.exp (-lam * β ^ 2 * ((n - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
            (((Real.exp (lam * β ^ 2 * (n : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
              ((Real.exp (-(2 * lam) * (x - β / 2 * (n : ℝ)) ^ 2) : ℝ) : ℂ)) := by
        simp only [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2; push_cast; ring
      calc (n : ℂ) * (c k * ((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
            (starRingEnd ℂ (c (n - k)) *
              ((Real.exp (-lam * (x - β * ((n - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ)))
          = (n : ℂ) * (c k * starRingEnd ℂ (c (n - k)) *
              (((Real.exp (-lam * (x - β * (k : ℝ)) ^ 2) : ℝ) : ℂ) *
                ((Real.exp (-lam * (x - β * ((n - k : ℤ) : ℝ)) ^ 2) : ℝ) : ℂ))) := by ring
        _ = _ := by rw [hexp]; ring
    simp_rw [hterm, tsum_mul_right, tsum_mul_left, gaussianModSqCoeff_def, seqConvInt_def]
    ring
  rw [hnorm_deriv, hnorm_sub, hcross]

/-- **Hermite derivative-squared identity** (real-valued form):
for `0 < β`, `0 < lam`, and polynomial-growth `c`, gives `‖f'(x)‖^2 / (4λ^2)` as a real
number. -/
theorem norm_sq_deriv_gaussianShiftSeries_div_real {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : PaperLib.Complex.HasPolyGrowthSeq c) (x : ℝ) :
    ‖deriv (gaussianShiftSeries β lam c) x‖ ^ 2 / (4 * lam ^ 2) =
      x ^ 2 * ‖gaussianShiftSeries β lam c x‖ ^ 2 +
        β ^ 2 * ‖gaussianShiftSeries β lam (fun k ↦ (k : ℂ) * c k) x‖ ^ 2 -
        (β * x) *
          (gaussianShiftSeries (β / 2) (2 * lam)
            (fun n ↦ (n : ℂ) * gaussianModSqCoeff β lam c n) x).re := by
  have h := congrArg Complex.re (norm_sq_deriv_gaussianShiftSeries_div hβ hlam hc x)
  simpa only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

end PaperLib.Real

namespace PaperLib.Complex

open _root_.Complex _root_.Real Filter Set

private lemma summable_norm_gaussianFourierEntire {γ : ℝ} (hγ : 0 < γ)
    {c : ℤ → ℂ} (hc : HasPolyGrowthSeq c) (z : ℂ) :
    Summable fun k : ℤ ↦
      ‖c k * ((Real.exp (-γ * (k : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)‖ := by
  obtain ⟨C, hC, N, hbound⟩ := hasPolyGrowthSeq_iff.1 hc
  have hsum_base : Summable fun k : ℤ ↦
      (1 + |(k : ℝ)|) ^ N * Real.exp (-(γ / 2) * (k : ℝ) ^ 2) := by
    simpa using summable_one_add_abs_pow_mul_exp_neg_sub_sq one_ne_zero (half_pos hγ) N 0
  refine (hsum_base.mul_left (C * Real.exp (2 * Real.pi ^ 2 * z.im ^ 2 / γ))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z).re =
      -(2 * Real.pi * (k : ℝ) * z.im) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * z * Complex.I := by push_cast; ring
    rw [h1, Complex.mul_I_re, Complex.im_ofReal_mul]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
    Complex.norm_exp, hre, mul_assoc, ← Real.exp_add]
  have h2 : -γ * (k : ℝ) ^ 2 + -(2 * Real.pi * (k : ℝ) * z.im) ≤
      2 * Real.pi ^ 2 * z.im ^ 2 / γ + -(γ / 2) * (k : ℝ) ^ 2 := by
    have hsq : 0 ≤ (γ / 2) * ((k : ℝ) + 2 * Real.pi * z.im / γ) ^ 2 := by positivity
    have heq : 2 * Real.pi ^ 2 * z.im ^ 2 / γ -
        (γ / 2) * ((k : ℝ) + 2 * Real.pi * z.im / γ) ^ 2 + -(γ / 2) * (k : ℝ) ^ 2 =
        -γ * (k : ℝ) ^ 2 + -(2 * Real.pi * (k : ℝ) * z.im) := by
      field_simp [hγ.ne']; ring
    linarith
  have hexp : Real.exp (-γ * (k : ℝ) ^ 2 + -(2 * Real.pi * (k : ℝ) * z.im)) ≤
      Real.exp (2 * Real.pi ^ 2 * z.im ^ 2 / γ) * Real.exp (-(γ / 2) * (k : ℝ) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 h2
  calc ‖c k‖ * Real.exp (-γ * (k : ℝ) ^ 2 + -(2 * Real.pi * (k : ℝ) * z.im))
      ≤ (C * (1 + |(k : ℝ)|) ^ N) *
          (Real.exp (2 * Real.pi ^ 2 * z.im ^ 2 / γ) * Real.exp (-(γ / 2) * (k : ℝ) ^ 2)) :=
        mul_le_mul (hbound k) hexp (Real.exp_nonneg _) (mul_nonneg hC (by positivity))
    _ = _ := by ring

/-- **Fourier product identity** (`(3.4)`): for `0 < β`, `0 < lam`, and polynomial-growth `c`,
`gaussianFourierEntire (lam * β ^ 2 / 2) (gaussianModSqCoeff β lam c) z =
 gaussianFourierEntire (lam * β ^ 2) c z *
   starRingEnd ℂ (gaussianFourierEntire (lam * β ^ 2) c (-starRingEnd ℂ z))`. -/
theorem gaussianFourierEntire_gaussianModSqCoeff {β lam : ℝ} (hβ : 0 < β) (hlam : 0 < lam)
    {c : ℤ → ℂ} (hc : HasPolyGrowthSeq c) (z : ℂ) :
    gaussianFourierEntire (lam * β ^ 2 / 2) (PaperLib.Real.gaussianModSqCoeff β lam c) z =
      gaussianFourierEntire (lam * β ^ 2) c z *
        starRingEnd ℂ (gaussianFourierEntire (lam * β ^ 2) c (-starRingEnd ℂ z)) := by
  let a : ℝ := lam * β ^ 2
  have ha : 0 < a := mul_pos hlam (sq_pos_of_pos hβ)
  rw [conj_gaussianFourierEntire_neg_conj]
  let u : ℤ → ℂ := fun k ↦
    c k * ((Real.exp (-a * (k : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z)
  let v : ℤ → ℂ := fun j ↦
    starRingEnd ℂ (c j) * ((Real.exp (-a * (j : ℝ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)
  have hu_norm : Summable fun k ↦ ‖u k‖ := summable_norm_gaussianFourierEntire ha hc z
  have hv_norm : Summable fun j ↦ ‖v j‖ := summable_norm_gaussianFourierEntire ha hc.conj z
  have h_a : lam * β ^ 2 = a := rfl
  rw [h_a]
  have hu_eq : gaussianFourierEntire a c z = ∑' k : ℤ, u k := gaussianFourierEntire_def a c z
  have hv_eq : gaussianFourierEntire a (fun k ↦ starRingEnd ℂ (c k)) z = ∑' j : ℤ, v j :=
    gaussianFourierEntire_def a _ z
  rw [hu_eq, hv_eq, PaperLib.Real.tsum_mul_tsum_eq_tsum_seqConvInt hu_norm hv_norm,
    gaussianFourierEntire_def]
  refine tsum_congr fun m ↦ ?_
  have hexp_cancel : ((Real.exp (a * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
      ((Real.exp (-(a / 2) * (m : ℝ) ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have : a * (m : ℝ) ^ 2 / 2 + -(a / 2) * (m : ℝ) ^ 2 = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one]
  have hterm : ∀ k : ℤ, u k * v (m - k) =
      ((c k * ((Real.exp (-a * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
        (starRingEnd ℂ (c (m - k)) *
          ((Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * z) := by
    intro k
    dsimp [u, v]
    have hexp_z : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) *
        Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * z) =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c k * ((Real.exp (-a * (k : ℝ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) *
          (starRingEnd ℂ (c (m - k)) * ((Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * z))
        = (c k * ((Real.exp (-a * (k : ℝ) ^ 2) : ℝ) : ℂ)) *
            (starRingEnd ℂ (c (m - k)) * ((Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * z) *
              Complex.exp (2 * Real.pi * Complex.I * ((m - k : ℤ) : ℂ) * z)) := by ring
      _ = _ := by rw [hexp_z]
  simp_rw [hterm, tsum_mul_right, PaperLib.Real.gaussianModSqCoeff_def,
    PaperLib.Real.seqConvInt_def]
  have ha1 : -(lam * β ^ 2 / 2) = -(a / 2) := rfl
  have ha2 : -lam * β ^ 2 = -a := by dsimp [a]; ring
  have ha3 : lam * β ^ 2 * (m : ℝ) ^ 2 / 2 = a * (m : ℝ) ^ 2 / 2 := rfl
  have h1 :
      (∑' k : ℤ, c k * ((Real.exp (-lam * β ^ 2 * (k : ℝ) ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (c (m - k)) *
          ((Real.exp (-lam * β ^ 2 * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ))) *
        ((Real.exp (lam * β ^ 2 * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ) *
        ((Real.exp (-(lam * β ^ 2 / 2) * (m : ℝ) ^ 2) : ℝ) : ℂ) =
      ∑' k : ℤ, c k * ((Real.exp (-a * (k : ℝ) ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ (c (m - k)) * ((Real.exp (-a * ((m - k : ℤ) : ℝ) ^ 2) : ℝ) : ℂ)) := by
    rw [ha1, ha2, ha3, mul_assoc _ ((Real.exp (a * (m : ℝ) ^ 2 / 2) : ℝ) : ℂ), hexp_cancel,
      mul_one]
  exact congrArg (· * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * z)) h1

end PaperLib.Complex
