module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.SpectralEstimation

import TauCeti.Analysis.Fourier.Monomial

/-!
# Irregularly Spaced Spatial Periodograms: Definitions, Bounds, and Aliasing

This module develops the deterministic continuous-frequency spectral theory of spatial observations
at arbitrary Euclidean coordinates `loc : ι → d → ℝ` (`[Fintype d]`, `[Fintype ι]`):

1. **Irregularly spaced spatial DFT, periodogram, and off-diagonal de-biased estimator**:
   for complex weights `w : ι → ℂ` with energy `ProbabilityTheory.irregularWeightEnergy w` and
   observations `Y : ι → ℂ`, we define `ProbabilityTheory.irregularSpatialDFT`,
   `ProbabilityTheory.irregularSpatialPeriodogram`, and the shot-noise-corrected off-diagonal pair
   estimator `ProbabilityTheory.offDiagIrregularPeriodogram` (whose complex off-diagonal sum has
   zero imaginary part).
2. **Analytic bounds and the integer-lattice aliasing dichotomy**:
   `irregularSpatialPeriodogram` expands as a normalized Hermitian double sum, satisfies the uniform
   weight-free Cauchy–Schwarz bound `≤ ∑ j, ‖Y j‖ ^ 2`, and splits at unit weights
   (`0 < Fintype.card ι`) into diagonal sample energy plus `(card ι - 1)` times
   `offDiagIrregularPeriodogram`. Integer-lattice coordinates yield `ℤ^d`-periodicity and specialize
   on `∏ i, {0, …, N i - 1}` to `UnitAddTorus.mPeriodogram`, whereas half-integer two-point
   locations break `ℤ^d`-periodicity whenever `[Nonempty d]`.

## Main declarations

* `ProbabilityTheory.irregularWeightEnergy`, `ProbabilityTheory.irregularSpatialDFT`,
  `ProbabilityTheory.irregularSpatialPeriodogram`, `ProbabilityTheory.offDiagIrregularPeriodogram`,
  `ProbabilityTheory.offDiagIrregularSum_im_eq_zero`,
  `ProbabilityTheory.offDiagIrregularPeriodogram_eq_re_sum`
* `ProbabilityTheory.ofReal_irregularSpatialPeriodogram_eq_sum`,
  `ProbabilityTheory.irregularSpatialPeriodogram_le_sum_norm_sq`,
  `ProbabilityTheory.irregularSpatialPeriodogram_const_one_eq_add_offDiag`
* `ProbabilityTheory.irregularSpatialPeriodogram_add_intCast`,
  `ProbabilityTheory.irregularSpatialPeriodogram_piFinset_eq_mPeriodogram`,
  `ProbabilityTheory.exists_irregularSpatialPeriodogram_not_intPeriodic`
-/

public section

noncomputable section

open ComplexConjugate

namespace ProbabilityTheory

/-! ### Internal exponential and combinatorics helpers -/

private lemma norm_cexp_neg_two_pi_I_sum {d : Type*} [Fintype d] (u η : d → ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ) =
      ((-2 * Real.pi * ∑ i : d, u i * η i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_cexp_neg_two_pi_I_sum {d : Type*} [Fintype d] (u η : d → ℝ) :
    conj (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (u i : ℂ) * (η i : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum]; ring

private lemma neg_two_pi_I_sum_neg_sub {d : Type*} [Fintype d] (u v η : d → ℝ) :
    -2 * Real.pi * Complex.I * ∑ i : d, ((v i - u i : ℝ) : ℂ) * (η i : ℂ) =
      2 * Real.pi * Complex.I * ∑ i : d, ((u i - v i : ℝ) : ℂ) * (η i : ℂ) := by
  have hs : (∑ i : d, ((v i - u i : ℝ) : ℂ) * (η i : ℂ)) =
      -(∑ i : d, ((u i - v i : ℝ) : ℂ) * (η i : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hs]; ring

private lemma offDiagFilter_eq_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι] :
    {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2} =
      (Finset.univ : Finset ι).offDiag := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_offDiag]

/-! ### 1. Irregularly spaced spatial DFT, periodogram, and off-diagonal estimator -/

section Definitions

variable {d ι : Type*} [Fintype d] [Fintype ι]

/-- Weight `ℓ²` energy `W₂(w) = ∑ j : ι, ‖w j‖ ^ 2` of complex observation weights `w : ι → ℂ`. -/
def irregularWeightEnergy (w : ι → ℂ) : ℝ := ∑ j : ι, ‖w j‖ ^ 2

/-- Definitional unfolding of `irregularWeightEnergy`. -/
theorem irregularWeightEnergy_def (w : ι → ℂ) :
    irregularWeightEnergy w = ∑ j : ι, ‖w j‖ ^ 2 := by rfl

/-- The weight `ℓ²` energy `irregularWeightEnergy w` is always nonnegative. -/
theorem irregularWeightEnergy_nonneg (w : ι → ℂ) : 0 ≤ irregularWeightEnergy w :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖w j‖

/-- `irregularWeightEnergy w` vanishes if and only if `w = 0`. -/
theorem irregularWeightEnergy_eq_zero_iff {w : ι → ℂ} :
    irregularWeightEnergy w = 0 ↔ w = 0 := by
  rw [irregularWeightEnergy_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖),
    funext_iff]
  simp

/-- `irregularWeightEnergy w` is strictly positive if and only if `w ≠ 0`. -/
theorem irregularWeightEnergy_pos_iff {w : ι → ℂ} :
    0 < irregularWeightEnergy w ↔ w ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (irregularWeightEnergy_nonneg w), ne_comm, ne_eq,
    irregularWeightEnergy_eq_zero_iff]

/-- The zero weight function has zero `ℓ²` energy. -/
@[simp, grind =]
theorem irregularWeightEnergy_zero : irregularWeightEnergy (0 : ι → ℂ) = 0 := by
  simp [irregularWeightEnergy_def]

/-- Constant unit weights have `ℓ²` energy equal to the cardinality `Fintype.card ι`. -/
@[simp, grind =]
theorem irregularWeightEnergy_const_one :
    irregularWeightEnergy (fun _ : ι ↦ (1 : ℂ)) = (Fintype.card ι : ℝ) := by
  simp [irregularWeightEnergy_def]

/-- **Weighted irregular spatial discrete Fourier transform** of observations `Y : ι → ℂ` at
Euclidean locations `loc : ι → d → ℝ` with weights `w : ι → ℂ` and frequency `ω : d → ℝ`,
normalized by `(Real.sqrt (irregularWeightEnergy w))⁻¹` (`= 0` when `irregularWeightEnergy w = 0`).
-/
def irregularSpatialDFT (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) : ℂ :=
  ((Real.sqrt (irregularWeightEnergy w))⁻¹ : ℂ) *
    ∑ j : ι, w j * Y j *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ))

/-- Definitional unfolding of `irregularSpatialDFT`. -/
theorem irregularSpatialDFT_def (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialDFT loc w Y ω =
      ((Real.sqrt (irregularWeightEnergy w))⁻¹ : ℂ) *
        ∑ j : ι, w j * Y j *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ)) := by rfl

/-- When `irregularWeightEnergy w = 0`, `irregularSpatialDFT loc w Y` vanishes identically. -/
theorem irregularSpatialDFT_of_energy_eq_zero (loc : ι → d → ℝ) {w : ι → ℂ}
    (hw : irregularWeightEnergy w = 0) (Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialDFT loc w Y ω = 0 := by simp [irregularSpatialDFT_def, hw]

/-- `irregularSpatialDFT` vanishes identically for zero weights. -/
@[simp, grind =]
theorem irregularSpatialDFT_zero_weight (loc : ι → d → ℝ) (Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialDFT loc 0 Y ω = 0 :=
  irregularSpatialDFT_of_energy_eq_zero loc irregularWeightEnergy_zero Y ω

/-- `irregularSpatialDFT` vanishes identically for zero observations. -/
@[simp, grind =]
theorem irregularSpatialDFT_zero_obs (loc : ι → d → ℝ) (w : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialDFT loc w 0 ω = 0 := by simp [irregularSpatialDFT_def]

/-- `irregularSpatialDFT loc w Y` is continuous on Euclidean frequency space `d → ℝ`. -/
@[fun_prop]
theorem continuous_irregularSpatialDFT (loc : ι → d → ℝ) (w Y : ι → ℂ) :
    Continuous (irregularSpatialDFT loc w Y) := by
  rw [funext (irregularSpatialDFT_def loc w Y)]; fun_prop

/-- **Irregularly spaced spatial periodogram** of observations `Y : ι → ℂ` at locations
`loc : ι → d → ℝ` with weights `w : ι → ℂ` and Euclidean frequency `ω : d → ℝ`, taking value `0`
when `irregularWeightEnergy w = 0`. -/
def irregularSpatialPeriodogram (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) : ℝ :=
  (irregularWeightEnergy w)⁻¹ *
    ‖∑ j : ι, w j * Y j *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ))‖ ^ 2

/-- Definitional unfolding of `irregularSpatialPeriodogram`. -/
theorem irregularSpatialPeriodogram_def (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc w Y ω =
      (irregularWeightEnergy w)⁻¹ *
        ‖∑ j : ι, w j * Y j *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ))‖ ^ 2 := by rfl

/-- The irregular spatial periodogram equals the squared modulus of `irregularSpatialDFT`. -/
theorem irregularSpatialPeriodogram_eq_norm_dft_sq (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc w Y ω = ‖irregularSpatialDFT loc w Y ω‖ ^ 2 := by
  rw [irregularSpatialPeriodogram_def, irregularSpatialDFT_def, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (irregularWeightEnergy_nonneg w)]

/-- The irregular spatial periodogram is everywhere nonnegative. -/
theorem irregularSpatialPeriodogram_nonneg (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    0 ≤ irregularSpatialPeriodogram loc w Y ω := by
  rw [irregularSpatialPeriodogram_eq_norm_dft_sq]; exact sq_nonneg _

/-- When `irregularWeightEnergy w = 0`, `irregularSpatialPeriodogram loc w Y` vanishes identically.
-/
theorem irregularSpatialPeriodogram_of_energy_eq_zero (loc : ι → d → ℝ) {w : ι → ℂ}
    (hw : irregularWeightEnergy w = 0) (Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc w Y ω = 0 := by simp [irregularSpatialPeriodogram_def, hw]

/-- `irregularSpatialPeriodogram` vanishes identically for zero weights. -/
@[simp, grind =]
theorem irregularSpatialPeriodogram_zero_weight (loc : ι → d → ℝ) (Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc 0 Y ω = 0 :=
  irregularSpatialPeriodogram_of_energy_eq_zero loc irregularWeightEnergy_zero Y ω

/-- `irregularSpatialPeriodogram` vanishes identically for zero observations. -/
@[simp, grind =]
theorem irregularSpatialPeriodogram_zero_obs (loc : ι → d → ℝ) (w : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc w 0 ω = 0 := by simp [irregularSpatialPeriodogram_def]

/-- `irregularSpatialPeriodogram loc w Y` is continuous on Euclidean frequency space `d → ℝ`. -/
@[fun_prop]
theorem continuous_irregularSpatialPeriodogram (loc : ι → d → ℝ) (w Y : ι → ℂ) :
    Continuous (irregularSpatialPeriodogram loc w Y) := by
  rw [funext (irregularSpatialPeriodogram_def loc w Y)]; fun_prop

/-- **Off-diagonal (shot-noise-corrected) irregular spatial periodogram** of observations
`Y : ι → ℂ` at locations `loc : ι → d → ℝ` and frequency `ω : d → ℝ`, averaging
`Re(Y_j conj(Y_l) exp(-2πi ⟨loc_j - loc_l, ω⟩))` over distinct ordered pairs when
`2 ≤ Fintype.card ι` and returning `0` when `Fintype.card ι ≤ 1`. -/
def offDiagIrregularPeriodogram (loc : ι → d → ℝ) (Y : ι → ℂ) (ω : d → ℝ) : ℝ := by
  classical
  exact if 2 ≤ Fintype.card ι then
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
      ∑ p ∈ {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2},
        (Y p.1 * conj (Y p.2) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : d, ((loc p.1 i - loc p.2 i : ℝ) : ℂ) * (ω i : ℂ))).re
  else 0

/-- Definitional unfolding of `offDiagIrregularPeriodogram` for any `[DecidableEq ι]`. -/
theorem offDiagIrregularPeriodogram_def [DecidableEq ι] (loc : ι → d → ℝ) (Y : ι → ℂ)
    (ω : d → ℝ) :
    offDiagIrregularPeriodogram loc Y ω =
      if 2 ≤ Fintype.card ι then
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
          ∑ p ∈ {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2},
            (Y p.1 * conj (Y p.2) *
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : d, ((loc p.1 i - loc p.2 i : ℝ) : ℂ) * (ω i : ℂ))).re
      else 0 := by
  dsimp only [offDiagIrregularPeriodogram]
  congr 2; congr 1; ext p; simp

/-- When `Fintype.card ι < 2`, `offDiagIrregularPeriodogram` vanishes identically. -/
theorem offDiagIrregularPeriodogram_of_card_lt_two (loc : ι → d → ℝ) (Y : ι → ℂ) (ω : d → ℝ)
    (hcard : Fintype.card ι < 2) :
    offDiagIrregularPeriodogram loc Y ω = 0 := by
  classical
  rw [offDiagIrregularPeriodogram_def, ite_eq_right (not_le.mpr hcard)]

/-- `offDiagIrregularPeriodogram` vanishes identically for zero observations. -/
@[simp, grind =]
theorem offDiagIrregularPeriodogram_zero_obs (loc : ι → d → ℝ) (ω : d → ℝ) :
    offDiagIrregularPeriodogram loc 0 ω = 0 := by
  classical
  rw [offDiagIrregularPeriodogram_def]; split_ifs <;> simp

/-- `offDiagIrregularPeriodogram loc Y` is continuous on Euclidean frequency space `d → ℝ`. -/
@[fun_prop]
theorem continuous_offDiagIrregularPeriodogram (loc : ι → d → ℝ) (Y : ι → ℂ) :
    Continuous (offDiagIrregularPeriodogram loc Y) := by
  classical
  rw [funext (offDiagIrregularPeriodogram_def loc Y)]
  by_cases hcard : 2 ≤ Fintype.card ι <;> simp only [hcard, ↓reduceIte]
  · fun_prop
  · exact continuous_const

/-- Because swapping `(j, l) ↔ (l, j)` conjugates each summand, the complex off-diagonal sum
`∑_{j ≠ l} Y_j conj(Y_l) exp(-2πi ⟨loc_j - loc_l, ω⟩)` has zero imaginary part. -/
theorem offDiagIrregularSum_im_eq_zero [DecidableEq ι] (loc : ι → d → ℝ) (Y : ι → ℂ)
    (ω : d → ℝ) :
    (∑ p ∈ {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2},
      Y p.1 * conj (Y p.2) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : d, ((loc p.1 i - loc p.2 i : ℝ) : ℂ) * (ω i : ℂ))).im = 0 := by
  set S := {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2}
  refine Complex.conj_eq_iff_im.mp ?_
  rw [map_sum]
  refine Finset.sum_nbij Prod.swap ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_ ?_
  · intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact hp.symm
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact hp.symm
  · intro p _
    have hc := conj_cexp_neg_two_pi_I_sum (loc p.1 - loc p.2) ω
    simp only [Pi.sub_apply] at hc
    rw [map_mul, map_mul, Complex.conj_conj, hc,
      ← neg_two_pi_I_sum_neg_sub (loc p.1) (loc p.2) ω]
    simp only [Prod.fst_swap, Prod.snd_swap]; ring

/-- For `2 ≤ Fintype.card ι`, `offDiagIrregularPeriodogram` equals `(n (n - 1))⁻¹` times the
complex off-diagonal sum (whose imaginary part vanishes by `offDiagIrregularSum_im_eq_zero`). -/
theorem offDiagIrregularPeriodogram_eq_re_sum [DecidableEq ι] (loc : ι → d → ℝ) (Y : ι → ℂ)
    (ω : d → ℝ) (hcard : 2 ≤ Fintype.card ι) :
    (offDiagIrregularPeriodogram loc Y ω : ℂ) =
      (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ : ℂ) *
        ∑ p ∈ {p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) | p.1 ≠ p.2},
          Y p.1 * conj (Y p.2) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : d, ((loc p.1 i - loc p.2 i : ℝ) : ℂ) * (ω i : ℂ)) := by
  rw [offDiagIrregularPeriodogram_def, ite_eq_left hcard, Complex.ofReal_mul]
  congr 1
  · push_cast; rfl
  · rw [← Complex.re_sum]
    exact Complex.ext rfl (offDiagIrregularSum_im_eq_zero loc Y ω).symm

end Definitions

/-! ### 2. Analytic bounds and the integer-lattice aliasing dichotomy -/

section BoundsAndAliasing

variable {d ι : Type*} [Fintype d] [Fintype ι]

/-- **Pairwise Hermitian double-sum expansion** of `irregularSpatialPeriodogram`. -/
theorem ofReal_irregularSpatialPeriodogram_eq_sum (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    (irregularSpatialPeriodogram loc w Y ω : ℂ) =
      ((irregularWeightEnergy w)⁻¹ : ℂ) *
        ∑ j : ι, ∑ l : ι,
          w j * conj (w l) * (Y j * conj (Y l)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : d, ((loc j i - loc l i : ℝ) : ℂ) * (ω i : ℂ)) := by
  rw [irregularSpatialPeriodogram_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_mul, conj_cexp_neg_two_pi_I_sum (loc l) ω]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : d, (loc l i : ℂ) * (ω i : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : d, ((loc j i - loc l i : ℝ) : ℂ) * (ω i : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; ring
  linear_combination w j * conj (w l) * (Y j * conj (Y l)) * hexp

/-- **Uniform Cauchy–Schwarz `ℓ²` upper bound**: unconditionally in the weights `w : ι → ℂ`,
`irregularSpatialPeriodogram loc w Y ω ≤ ∑ j : ι, ‖Y j‖ ^ 2`. -/
theorem irregularSpatialPeriodogram_le_sum_norm_sq (loc : ι → d → ℝ) (w Y : ι → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram loc w Y ω ≤ ∑ j : ι, ‖Y j‖ ^ 2 := by
  rcases (irregularWeightEnergy_nonneg w).eq_or_lt with hw0 | hwpos
  · rw [irregularSpatialPeriodogram_of_energy_eq_zero loc hw0.symm]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖Y j‖
  · rw [irregularSpatialPeriodogram_def]
    have hnorm : ‖∑ j : ι, w j * Y j *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ))‖ ≤
        ∑ j : ι, ‖w j‖ * ‖Y j‖ :=
      (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
        rw [norm_mul, norm_mul, norm_cexp_neg_two_pi_I_sum (loc j) ω, mul_one]
    have hsq : ‖∑ j : ι, w j * Y j *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (loc j i : ℂ) * (ω i : ℂ))‖ ^ 2 ≤
        irregularWeightEnergy w * ∑ j : ι, ‖Y j‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖w j‖) (fun j ↦ ‖Y j‖))
    exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hwpos.le)).trans_eq
      (inv_mul_cancel_left₀ hwpos.ne' _)

/-- **Diagonal plus off-diagonal decomposition**: for any nonempty finite index set `ι`
(`0 < Fintype.card ι`, covering both `card ι = 1` and `2 ≤ card ι`), the unit-weight irregular
periodogram splits into the sample second moment plus `(card ι - 1)` times
`offDiagIrregularPeriodogram`. -/
theorem irregularSpatialPeriodogram_const_one_eq_add_offDiag (loc : ι → d → ℝ) (Y : ι → ℂ)
    (ω : d → ℝ) (hcard : 0 < Fintype.card ι) :
    irregularSpatialPeriodogram loc (fun _ ↦ 1) Y ω =
      (Fintype.card ι : ℝ)⁻¹ * (∑ j : ι, ‖Y j‖ ^ 2) +
        ((Fintype.card ι : ℝ) - 1) * offDiagIrregularPeriodogram loc Y ω := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  let term : ι × ι → ℝ := fun p ↦
    (Y p.1 * conj (Y p.2) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : d, ((loc p.1 i - loc p.2 i : ℝ) : ℂ) * (ω i : ℂ))).re
  have hexpand : irregularSpatialPeriodogram loc (fun _ ↦ 1) Y ω =
      (Fintype.card ι : ℝ)⁻¹ *
        ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), term p := by
    have hc := ofReal_irregularSpatialPeriodogram_eq_sum loc (fun _ ↦ 1) Y ω
    rw [irregularWeightEnergy_const_one, ← Complex.ofReal_inv] at hc
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_sum] at hre
    simp_rw [Complex.re_sum, map_one, one_mul] at hre
    rw [hre, ← Finset.sum_product']
  have hsplit : ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), term p =
      (∑ p ∈ (Finset.univ : Finset ι).diag, term p) +
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, term p := by
    rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have hdiag : (∑ p ∈ (Finset.univ : Finset ι).diag, term p) = ∑ j : ι, ‖Y j‖ ^ 2 := by
    rw [Finset.diag, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term, Function.Embedding.coeFn_mk, Function.diag]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, mul_one, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hexpand, hsplit, hdiag, mul_add]; congr 1
  by_cases hcard2 : 2 ≤ Fintype.card ι
  · rw [offDiagIrregularPeriodogram_def, ite_eq_left hcard2, offDiagFilter_eq_offDiag]
    have hsub_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard2; linarith
    change (Fintype.card ι : ℝ)⁻¹ * ∑ p ∈ (Finset.univ : Finset ι).offDiag, term p =
      ((Fintype.card ι : ℝ) - 1) *
        (((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))⁻¹ *
          ∑ p ∈ (Finset.univ : Finset ι).offDiag, term p)
    field_simp [hcard_pos.ne', hsub_ne]
  · have hcard1 : Fintype.card ι = 1 := by omega
    have hemp : (Finset.univ : Finset ι).offDiag = ∅ := by
      simp [← Finset.card_eq_zero, hcard1]
    rw [hemp, Finset.sum_empty, mul_zero, hcard1, Nat.cast_one, sub_self, zero_mul]

/-- **Integer-lattice aliasing**: when all observation locations `loc j i = (L j i : ℝ)` lie on the
integer lattice `L : ι → d → ℤ`, `irregularSpatialPeriodogram` is invariant under every integer
frequency shift `m : d → ℤ`. -/
theorem irregularSpatialPeriodogram_add_intCast {L : ι → d → ℤ} (w Y : ι → ℂ) (ω : d → ℝ)
    (m : d → ℤ) :
    irregularSpatialPeriodogram (fun j i ↦ (L j i : ℝ)) w Y (ω + fun i ↦ (m i : ℝ)) =
      irregularSpatialPeriodogram (fun j i ↦ (L j i : ℝ)) w Y ω := by
  have hexp_shift (j : ι) :
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i : d, ((L j i : ℝ) : ℂ) * (((ω + fun i ↦ (m i : ℝ)) i : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, ((L j i : ℝ) : ℂ) * (ω i : ℂ)) := by
    set a : ℂ := ∑ i : d, ((L j i : ℝ) : ℂ) * (ω i : ℂ)
    set k : ℤ := ∑ i : d, L j i * m i
    have hsum_eq : (∑ i : d, ((L j i : ℝ) : ℂ) * (((ω + fun i ↦ (m i : ℝ)) i : ℝ) : ℂ)) =
        a + (k : ℂ) := by
      simp only [a, k, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast, mul_add,
        Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (a + (k : ℂ)) =
        -2 * (Real.pi : ℂ) * Complex.I * a + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Int.cast_neg]; ring
    rw [hsum_eq, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [irregularSpatialPeriodogram_def, irregularSpatialPeriodogram_def]; congr 3
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hexp_shift j]

/-- **Rectangular lattice periodogram bridge**: on the rectangular grid
`Fintype.piFinset (fun i ↦ Finset.range (N i))` with integer grid coordinates and unit weights,
`irregularSpatialPeriodogram` coincides with `PaperLib.UnitAddTorus.mPeriodogram` evaluated at the
quotient frequency `fun i ↦ (ω i : UnitAddCircle)`. -/
theorem irregularSpatialPeriodogram_piFinset_eq_mPeriodogram [DecidableEq d] (N : d → ℕ)
    (X : (d → ℤ) → ℂ) (ω : d → ℝ) :
    irregularSpatialPeriodogram
      (ι := Fintype.piFinset fun i : d ↦ Finset.range (N i))
      (fun m i ↦ ((m.1 i : ℕ) : ℝ)) (fun _ ↦ 1) (fun m ↦ X (fun i ↦ (m.1 i : ℤ))) ω =
      PaperLib.UnitAddTorus.mPeriodogram N X (fun i ↦ (ω i : UnitAddCircle)) := by
  rw [irregularSpatialPeriodogram_def, PaperLib.UnitAddTorus.mPeriodogram_def]
  set grid : Finset (d → ℕ) := Fintype.piFinset fun i : d ↦ Finset.range (N i)
  have henergy : irregularWeightEnergy (fun _ : grid ↦ (1 : ℂ)) = ∏ i : d, (N i : ℝ) := by
    rw [irregularWeightEnergy_const_one, Fintype.card_coe, Fintype.card_piFinset]
    simp [Nat.cast_prod]
  rw [henergy]; congr 2
  have hsum : (∑ m : grid,
      (1 : ℂ) * X (fun i ↦ (m.1 i : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (((m.1 i : ℕ) : ℝ) : ℂ) * (ω i : ℂ))) =
      ∑ m ∈ grid, X (fun i ↦ (m i : ℤ)) *
        UnitAddTorus.mFourier (-(fun i ↦ (m i : ℤ))) (fun i ↦ (ω i : UnitAddCircle)) := by
    rw [Finset.univ_eq_attach, grid.sum_attach (fun m ↦
      (1 : ℂ) * X (fun i ↦ (m i : ℤ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : d, (((m i : ℕ) : ℝ) : ℂ) * (ω i : ℂ)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_mul, TauCeti.UnitAddTorus.mFourier_coe_apply]; congr 2
    simp only [Pi.neg_apply, Int.cast_neg, Int.cast_natCast, Complex.ofReal_natCast, neg_mul,
      Finset.sum_neg_distrib]; ring
  rw [hsum]

/-- **Non-lattice de-aliasing witness**: whenever `d` is nonempty, there exist two spatial
locations `loc : Fin 2 → d → ℝ`, unit observations `Y : Fin 2 → ℂ`, and an integer frequency shift
`m : d → ℤ` such that
`irregularSpatialPeriodogram loc 1 Y m ≠ irregularSpatialPeriodogram loc 1 Y 0`. -/
theorem exists_irregularSpatialPeriodogram_not_intPeriodic [Nonempty d] :
    ∃ (loc : Fin 2 → d → ℝ) (Y : Fin 2 → ℂ) (m : d → ℤ),
      irregularSpatialPeriodogram loc (fun _ ↦ 1) Y (fun i ↦ (m i : ℝ)) ≠
        irregularSpatialPeriodogram loc (fun _ ↦ 1) Y 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let loc : Fin 2 → d → ℝ := ![0, Pi.single i₀ (1 / 2 : ℝ)]
  let Y : Fin 2 → ℂ := ![1, 1]
  let m : d → ℤ := Pi.single i₀ 1
  refine ⟨loc, Y, m, ?_⟩
  have henergy : irregularWeightEnergy (fun _ : Fin 2 ↦ (1 : ℂ)) = 2 := by
    simp [irregularWeightEnergy_const_one]
  have h0 : irregularSpatialPeriodogram loc (fun _ ↦ 1) Y 0 = 2 := by
    rw [irregularSpatialPeriodogram_def, henergy, Fin.sum_univ_two]
    simp only [loc, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero, mul_one]; norm_num
  have hm : irregularSpatialPeriodogram loc (fun _ ↦ 1) Y (fun i ↦ (m i : ℝ)) = 0 := by
    rw [irregularSpatialPeriodogram_def, henergy, Fin.sum_univ_two]
    have hsum0 : (∑ i : d, (loc 0 i : ℂ) * ((m i : ℝ) : ℂ)) = 0 := by simp [loc]
    have hsum1 : (∑ i : d, (loc 1 i : ℂ) * ((m i : ℝ) : ℂ)) = (2⁻¹ : ℂ) := by
      rw [Finset.sum_eq_single i₀]
      · simp [loc, m]
      · intro i _ hi; simp [loc, m, hi]
      · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
    have hexp1 : Complex.exp (-2 * Real.pi * Complex.I * (2⁻¹ : ℂ)) = -1 := by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (2⁻¹ : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hsum0, hsum1, mul_zero,
      Complex.exp_zero, hexp1]; norm_num
  rw [hm, h0]; norm_num

end BoundsAndAliasing

end ProbabilityTheory
