/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.UnitCirclePolynomials
public import Mathlib.Data.Matrix.Basic

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Semi-Infinite Toeplitz Moment Matrices and Cholesky–Szegő Inversion

Semi-infinite Toeplitz moment matrices `PaperLib.Matrix.toeplitzMoment`, the lower-upper
Cholesky–Szegő inverse matrix `PaperLib.Matrix.choleskySzegoInverse` built from the reciprocal
Szegő outer Taylor coefficients `PaperLib.Complex.invSzegoCoeff`, Hermitian symmetry, diagonal and
OPUC coefficient expansions, Szegő–Baxter diagonal asymptotics, the generating-kernel identity on
`B(0, 1) × B(0, 1)`, and two-sided infinite matrix inversion `T(φ) R(φ) = I` and `R(φ) T(φ) = I`
for square-integrable Szegő weights with integrable reciprocal.

## Main definitions

- `PaperLib.Matrix.toeplitzMoment`, `PaperLib.Matrix.choleskySzegoInverse`.

## Main results

- `PaperLib.Matrix.toeplitzMoment_conjTranspose`,
  `PaperLib.Matrix.choleskySzegoInverse_conjTranspose`,
  `PaperLib.Matrix.choleskySzegoInverse_zero_zero`,
  `PaperLib.Matrix.choleskySzegoInverse_zero_zero_eq_exp`,
  `PaperLib.Matrix.choleskySzegoInverse_eq_tsum_opuc_coeff`,
  `PaperLib.Matrix.tendsto_choleskySzegoInverse_add_left`.
- `PaperLib.Matrix.hasSum_choleskySzegoInverse_mul_pow`,
  `PaperLib.Matrix.hasSum_toeplitzMoment_mul_choleskySzegoInverse`,
  `PaperLib.Matrix.hasSum_choleskySzegoInverse_mul_toeplitzMoment`.

## References

- Albrecht Böttcher and Bernd Silbermann, *Analysis of Toeplitz Operators*, Springer (2006),
  DOI `10.1007/3-540-32436-4`.
- Glen Baxter, *A norm inequality for a 'finite-section' Wiener–Hopf equation*, Illinois J. Math.
  7 (1963), 97–103, DOI `10.1215/ijm/1255637484`.
- Thomas Kailath, Augusto Vieira, and Martin Morf, *Inverses of Toeplitz Operators, Innovations,
  and Orthogonal Polynomials*, SIAM Review 20 (1978), 106–119, DOI `10.1137/1020006`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal

namespace PaperLib
open PaperLib.MeasureTheory

namespace Matrix
open _root_.Matrix

/-! ### Private Hardy-space and Fourier-series helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma measurePreserving_equivIoc_unit :
    MeasurePreserving (fun s : UnitAddCircle ↦ (AddCircle.equivIoc 1 0 s : ℝ))
      volume (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  simpa only [Function.comp_def, zero_add] using
    (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc 1 (a := 0))

private lemma summable_norm_invSzegoCoeff_mul_of_lt_one {φ : ℝ → ℝ}
    (hlog : IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ ‖Complex.invSzegoCoeff φ n * z ^ n‖ := by
  set r : ℝ := ‖z‖
  set R : ℝ := (r + 1) / 2
  have hr0 : 0 ≤ r := norm_nonneg z
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hnormR : ‖(R : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hR0.le]; exact hR1
  obtain ⟨C, hC⟩ := (Complex.hasSum_invSzegoCoeff hlog hnormR).summable.tendsto_cofinite_zero.norm
    |>.bddAbove_range_of_cofinite
  have hgeom : Summable fun n : ℕ ↦ C * (r / R) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hr0 hR0.le)
      ((div_lt_one hR0).mpr (by dsimp [R]; linarith))).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  have hCn : ‖Complex.invSzegoCoeff φ n‖ * R ^ n ≤ C := by
    have h1 : ‖Complex.invSzegoCoeff φ n * (R : ℂ) ^ n‖ ≤ C := hC ⟨n, rfl⟩
    rwa [norm_mul, norm_pow, Complex.norm_of_nonneg hR0.le] at h1
  rw [norm_mul, norm_pow, show ‖Complex.invSzegoCoeff φ n‖ * r ^ n =
    (‖Complex.invSzegoCoeff φ n‖ * R ^ n) * (r / R) ^ n by
    rw [div_pow r R n, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hR0.ne')]]
  exact mul_le_mul_of_nonneg_right hCn (pow_nonneg (div_nonneg hr0 hR0.le) n)

private def choleskyTripleEquiv :
    (Σ p : ℕ × ℕ, Fin (min p.1 p.2 + 1)) ≃ ℕ × ℕ × ℕ where
  toFun s := (s.1.1 - s.2.1, s.1.2 - s.2.1, s.2.1)
  invFun q := ⟨(q.1 + q.2.2, q.2.1 + q.2.2), ⟨q.2.2, Nat.lt_succ_of_le
    (le_min (Nat.le_add_left q.2.2 q.1) (Nat.le_add_left q.2.2 q.2.1))⟩⟩
  left_inv := by
    rintro ⟨⟨j, k⟩, ⟨m, hm⟩⟩
    have hmj : m ≤ j := (Nat.lt_succ_iff.mp hm).trans (min_le_left j k)
    have hmk : m ≤ k := (Nat.lt_succ_iff.mp hm).trans (min_le_right j k)
    refine Sigma.ext (Prod.ext (Nat.sub_add_cancel hmj) (Nat.sub_add_cancel hmk)) ?_
    exact (Fin.heq_ext_iff (by simp [Nat.sub_add_cancel hmj, Nat.sub_add_cancel hmk])).mpr rfl
  right_inv := by
    rintro ⟨a, b, m⟩
    ext <;> simp

private lemma fourierCoeff_unit_eq_integral (ψ : UnitAddCircle → ℂ) (k : ℤ) :
    fourierCoeff ψ k = ∫ s : UnitAddCircle, fourier (T := 1) (-k) s • ψ s ∂μT := by
  simp only [fourierCoeff]

private lemma tsum_int_ofNat_eq_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (f : ℤ → α) (N : ℕ) (hneg : ∀ m : ℤ, m < 0 → f m = 0)
    (hgt : ∀ r : ℕ, N < r → f (r : ℤ) = 0) :
    ∑' m : ℤ, f m = ∑ r ∈ Finset.range (N + 1), f (r : ℤ) := by
  rw [tsum_eq_sum (s := (Finset.range (N + 1)).image Int.ofNat)]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)]
    rfl
  · intro m hm
    rcases lt_or_ge m 0 with hm0 | hm0
    · exact hneg m hm0
    · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      refine hgt r ?_
      by_contra hle
      exact hm (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩)

private lemma ae_szegoHardy_mul_inv_eq_one {φ : ℝ → ℝ} (hφ : IsSzegoWeight φ)
    (hinv : IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ s : UnitAddCircle ∂μT,
      (szegoHardy φ hφ : L2T) s * (szegoHardy (fun t ↦ (φ t)⁻¹) (hφ.inv hinv) : L2T) s = 1 := by
  let f : HardySpace := szegoHardy φ hφ
  let g : HardySpace := szegoHardy (fun t ↦ (φ t)⁻¹) (hφ.inv hinv)
  let ffn : UnitAddCircle → ℂ := (f : L2T)
  let gfn : UnitAddCircle → ℂ := (g : L2T)
  have hf2 : MemLp ffn 2 μT := Lp.memLp _
  have hg2 : MemLp gfn 2 μT := Lp.memLp _
  have hfg_int : Integrable (ffn * gfn) μT := hf2.integrable_mul hg2
  refine hfg_int.ae_eq_of_forall_fourierCoeff_eq (integrable_const (1 : ℂ)) fun n ↦ ?_
  have hconv := hf2.hasSum_fourierCoeff_mul hg2 n
  have h1 : fourierCoeff (fun _ : UnitAddCircle ↦ (1 : ℂ)) n = if n = 0 then 1 else 0 := by
    have h0 : (fourierLp (T := 1) 2 0 : UnitAddCircle → ℂ) =ᵐ[μT]
        fun _ : UnitAddCircle ↦ (1 : ℂ) := by
      filter_upwards [coeFn_fourierLp (T := 1) 2 0] with s hs
      rw [hs, fourier_zero]
    rw [← fourierCoeff_congr_ae h0]
    exact TauCeti.fourierCoeff_fourierLp (T := 1) 2 0 n
  rw [h1, ← hconv.tsum_eq]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hn)]
    have hz : HasSum (fun _ : ℤ ↦ (0 : ℂ)) 0 := hasSum_zero
    rw [← hz.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rcases lt_or_ge m 0 with hm | hm
    · rw [f.fourierCoeff_eq_zero hm, zero_mul]
    · rw [g.fourierCoeff_eq_zero (by omega), mul_zero]
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [tsum_int_ofNat_eq_sum _ N (fun m hm ↦ by rw [f.fourierCoeff_eq_zero hm, zero_mul])
      (fun r hr ↦ by rw [g.fourierCoeff_eq_zero (by omega), mul_zero])]
    have hsum : (∑ r ∈ Finset.range (N + 1),
        fourierCoeff ffn (r : ℤ) * fourierCoeff gfn ((N : ℤ) - (r : ℤ))) =
        ∑ r ∈ Finset.range (N + 1), Complex.szegoCoeff φ r * Complex.invSzegoCoeff φ (N - r) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show ((N : ℤ) - (r : ℤ)) = ((N - r : ℕ) : ℤ) by omega,
        fourierCoeff_szegoHardy_nat, fourierCoeff_szegoHardy_nat, Complex.szegoCoeff_inv_eq]
    rw [hsum, Complex.sum_range_szegoCoeff_mul_invSzegoCoeff hφ.integrableOn_log N]
    split_ifs with hN0 hN0' <;> simp at * <;> omega

/-! ### Semi-infinite Toeplitz moment matrix and Cholesky–Szegő inverse matrix -/

/-- The semi-infinite Toeplitz moment matrix `T(φ) : Matrix ℕ ℕ ℂ` associated to `φ : ℝ → ℝ`, with
entries `T_{j, k}(φ) = ∫ t in 0..1, exp(-2π i (j - k) t) φ(t)`. -/
def toeplitzMoment (φ : ℝ → ℝ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun (j k : ℕ) ↦
    ∫ t in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) - (k : ℤ)) * t) * (φ t : ℂ)

/-- Explicit matrix formula for `Matrix.toeplitzMoment`. -/
theorem toeplitzMoment_def (φ : ℝ → ℝ) :
    toeplitzMoment φ = Matrix.of fun (j k : ℕ) ↦
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) - (k : ℤ)) * t) * (φ t : ℂ) := (rfl)

@[simp, grind =]
theorem toeplitzMoment_apply (φ : ℝ → ℝ) (j k : ℕ) :
    toeplitzMoment φ j k =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) - (k : ℤ)) * t) * (φ t : ℂ) := (rfl)

/-- For every real-valued weight `φ : ℝ → ℝ`, `Matrix.toeplitzMoment φ` is Hermitian:
`(toeplitzMoment φ)ᴴ = toeplitzMoment φ`. -/
theorem toeplitzMoment_conjTranspose (φ : ℝ → ℝ) :
    (toeplitzMoment φ)ᴴ = toeplitzMoment φ := by
  ext j k
  simp only [conjTranspose_apply, Complex.star_def, toeplitzMoment_apply,
    ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sub,
    map_intCast]
  push_cast; ring

/-- The semi-infinite Cholesky–Szegő inverse matrix `R(φ) : Matrix ℕ ℕ ℂ` of `φ : ℝ → ℝ`, given by
`R_{j, k}(φ) = ∑_{m=0}^{min(j, k)} d_{j - m}(φ) \overline{d_{k - m}(φ)}` where
`d_n(φ) = Complex.invSzegoCoeff φ n`. -/
def choleskySzegoInverse (φ : ℝ → ℝ) : Matrix ℕ ℕ ℂ :=
  Matrix.of fun (j k : ℕ) ↦
    ∑ m ∈ Finset.range (min j k + 1),
      Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m))

/-- Explicit matrix formula for `Matrix.choleskySzegoInverse`. -/
theorem choleskySzegoInverse_def (φ : ℝ → ℝ) :
    choleskySzegoInverse φ = Matrix.of fun (j k : ℕ) ↦
      ∑ m ∈ Finset.range (min j k + 1),
        Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m)) := (rfl)

@[simp, grind =]
theorem choleskySzegoInverse_apply (φ : ℝ → ℝ) (j k : ℕ) :
    choleskySzegoInverse φ j k =
      ∑ m ∈ Finset.range (min j k + 1),
        Complex.invSzegoCoeff φ (j - m) * starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m)) := (rfl)

/-- For every weight `φ : ℝ → ℝ`, `Matrix.choleskySzegoInverse φ` is Hermitian:
`(choleskySzegoInverse φ)ᴴ = choleskySzegoInverse φ`. -/
theorem choleskySzegoInverse_conjTranspose (φ : ℝ → ℝ) :
    (choleskySzegoInverse φ)ᴴ = choleskySzegoInverse φ := by
  ext j k
  simp only [conjTranspose_apply, Complex.star_def, choleskySzegoInverse_apply, map_sum, map_mul,
    starRingEnd_self_apply, Nat.min_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Top-left entry of `Matrix.choleskySzegoInverse`: `R_{0, 0}(φ) = ‖ψ_φ(0)‖^2`. -/
theorem choleskySzegoInverse_zero_zero (φ : ℝ → ℝ) :
    choleskySzegoInverse φ 0 0 = (‖Complex.invSzegoOuter φ 0‖ ^ 2 : ℝ) := by
  simp only [choleskySzegoInverse_apply, min_self, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.sub_zero, Complex.invSzegoCoeff_zero, Complex.mul_conj',
    Complex.ofReal_pow]

/-- Szegő prediction-error formula for the top-left entry of `Matrix.choleskySzegoInverse`:
`R_{0, 0}(φ) = exp(-∫ t in 0..1, log φ(t))`. -/
theorem choleskySzegoInverse_zero_zero_eq_exp (φ : ℝ → ℝ) :
    choleskySzegoInverse φ 0 0 = (Real.exp (-∫ t in (0 : ℝ)..1, Real.log (φ t)) : ℂ) := by
  rw [choleskySzegoInverse_zero_zero, Complex.norm_invSzegoOuter_zero_sq]

/-- Expansion of `Matrix.choleskySzegoInverse φ` in terms of any unit-circle orthonormal
polynomial sequence `Q` for a Szegő weight `φ`:
`R_{j, k}(φ) = ∑_{n=0}^∞ ([z^j] Q_n) \overline{([z^k] Q_n)}`. -/
theorem choleskySzegoInverse_eq_tsum_opuc_coeff {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ) {Q : ℕ → Polynomial ℂ}
    (hQ : Polynomial.IsUnitCircleOrthonormal φ Q) (j k : ℕ) :
    choleskySzegoInverse φ j k = ∑' n : ℕ, (Q n).coeff j * starRingEnd ℂ ((Q n).coeff k) :=
  (Polynomial.hasSum_coeff_mul_conj_coeff_of_isUnitCircleOrthonormal hφ hQ j k).tsum_eq.symm

/-- Szegő–Baxter diagonal asymptotics for `Matrix.choleskySzegoInverse`: when `φ` is a Szegő
weight with `(φ ·)⁻¹ ∈ L¹([0, 1])`, for every `n : ℕ`,
`R_{k + n, k}(φ) → ∫ t in 0..1, exp(-2π i n t) φ(t)⁻¹` as `k → ∞`. -/
theorem tendsto_choleskySzegoInverse_add_left {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ)
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    Tendsto (fun k : ℕ ↦ choleskySzegoInverse φ (k + n) k) atTop
      (𝓝 (∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * t) * ((φ t)⁻¹ : ℂ))) := by
  have hpart (k : ℕ) : choleskySzegoInverse φ (k + n) k =
      ∑ m ∈ Finset.range (k + 1),
        starRingEnd ℂ (Complex.invSzegoCoeff φ m) * Complex.invSzegoCoeff φ (n + m) := by
    rw [choleskySzegoInverse_apply, Nat.min_eq_right (Nat.le_add_right k n),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [show k + n - (k + 1 - 1 - m) = n + m by omega,
      show k - (k + 1 - 1 - m) = m by omega, mul_comm]
  simp_rw [hpart]
  exact (Complex.hasSum_conj_invSzegoCoeff_mul hφ hinv n).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)

/-! ### Generating kernel on `B(0, 1) × B(0, 1)` -/

/-- Bivariate generating-kernel identity for `Matrix.choleskySzegoInverse`: when
`log ∘ φ ∈ L¹([0, 1])` and `z, w ∈ B(0, 1)`,
`∑_{(j, k) ∈ ℕ × ℕ} R_{j, k}(φ) z^j \overline{w}^k =`
`ψ_φ(z) \overline{ψ_φ(w)} / (1 - z \overline{w})`. -/
theorem hasSum_choleskySzegoInverse_mul_pow {φ : ℝ → ℝ}
    (hlog : MeasureTheory.IntegrableOn (fun t ↦ Real.log (φ t)) (Set.Icc (0 : ℝ) 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun p : ℕ × ℕ ↦ choleskySzegoInverse φ p.1 p.2 * z ^ p.1 * starRingEnd ℂ w ^ p.2)
      ((Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - z * starRingEnd ℂ w)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzw1 : ‖z * starRingEnd ℂ w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w]
  let f₁ : ℕ → ℂ := fun a ↦ Complex.invSzegoCoeff φ a * z ^ a
  let f₂ : ℕ → ℂ := fun b ↦ starRingEnd ℂ (Complex.invSzegoCoeff φ b) * starRingEnd ℂ w ^ b
  let f₃ : ℕ → ℂ := fun m ↦ (z * starRingEnd ℂ w) ^ m
  have hs₁ : HasSum f₁ (Complex.invSzegoOuter φ z) := Complex.hasSum_invSzegoCoeff hlog hz1
  have hs₂ : HasSum f₂ (starRingEnd ℂ (Complex.invSzegoOuter φ w)) := by
    have h := (Complex.hasSum_invSzegoCoeff hlog hw1).mapL Complex.conjCLE.toContinuousLinearMap
    exact h.congr_fun fun b ↦ by simp [f₂]
  have hs₃ : HasSum f₃ ((1 - z * starRingEnd ℂ w)⁻¹) := hasSum_geometric_of_norm_lt_one hzw1
  have hsum₂ : Summable fun b ↦ ‖f₂ b‖ := by
    simpa [f₂] using summable_norm_invSzegoCoeff_mul_of_lt_one hlog hw1
  have hsum₃ : Summable fun m ↦ ‖f₃ m‖ := by
    simpa [f₃, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hzw1
  have hsum₂₃ : Summable fun q : ℕ × ℕ ↦ ‖f₂ q.1 * f₃ q.2‖ := by
    simpa only [norm_mul] using hsum₂.mul_of_nonneg hsum₃ (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)
  have hs₂₃ : HasSum (fun q : ℕ × ℕ ↦ f₂ q.1 * f₃ q.2)
      (starRingEnd ℂ (Complex.invSzegoOuter φ w) * (1 - z * starRingEnd ℂ w)⁻¹) :=
    hs₂.mul hs₃ hsum₂₃.of_norm
  have hsum₁₂₃ : Summable fun q : ℕ × ℕ × ℕ ↦ ‖f₁ q.1 * (f₂ q.2.1 * f₃ q.2.2)‖ := by
    simpa only [norm_mul, f₁] using
      (summable_norm_invSzegoCoeff_mul_of_lt_one hlog hz1).mul_of_nonneg hsum₂₃
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hs₁₂₃ : HasSum (fun q : ℕ × ℕ × ℕ ↦ f₁ q.1 * (f₂ q.2.1 * f₃ q.2.2))
      ((Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - z * starRingEnd ℂ w)) := by
    simpa only [div_eq_mul_inv, mul_assoc] using hs₁.mul hs₂₃ hsum₁₂₃.of_norm
  have hsig : HasSum (fun s : Σ p : ℕ × ℕ, Fin (min p.1 p.2 + 1) ↦
      f₁ (s.1.1 - s.2.1) * (f₂ (s.1.2 - s.2.1) * f₃ s.2.1))
      ((Complex.invSzegoOuter φ z * starRingEnd ℂ (Complex.invSzegoOuter φ w)) /
        (1 - z * starRingEnd ℂ w)) :=
    (choleskyTripleEquiv.hasSum_iff).mpr hs₁₂₃
  refine hsig.sigma fun p ↦ ?_
  convert hasSum_fintype fun m : Fin (min p.1 p.2 + 1) ↦
    f₁ (p.1 - m.1) * (f₂ (p.2 - m.1) * f₃ m.1) using 1
  rw [Finset.sum_fin_eq_sum_range, choleskySzegoInverse_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmp : m ≤ min p.1 p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmj : m ≤ p.1 := hmp.trans (min_le_left _ _)
  have hmk : m ≤ p.2 := hmp.trans (min_le_right _ _)
  split_ifs with h
  · dsimp only [f₁, f₂, f₃]
    have hz_pow : z ^ p.1 = z ^ (p.1 - m) * z ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmj]
    have hw_pow : starRingEnd ℂ w ^ p.2 = starRingEnd ℂ w ^ (p.2 - m) * starRingEnd ℂ w ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmk]
    rw [mul_pow, hz_pow, hw_pow]
    ring
  · exact absurd (Finset.mem_range.mp hm) h

/-! ### Two-sided infinite matrix inversion -/

private lemma hasSum_toeplitzMoment_mul_invSzegoCoeff {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ)
    (hφ2 : MeasureTheory.MemLp φ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1)) (j m : ℕ) :
    HasSum (fun ℓ : ℕ ↦
        toeplitzMoment φ j ℓ * (if m ≤ ℓ then Complex.invSzegoCoeff φ (ℓ - m) else 0))
      (if j ≤ m then starRingEnd ℂ (Complex.szegoCoeff φ (m - j)) else 0) := by
  let f : HardySpace := szegoHardy φ hφ
  let g : HardySpace := szegoHardy (fun t ↦ (φ t)⁻¹) (hφ.inv hinv)
  let vm : HardySpace := (hardyShift ^ m) g
  let ffn : UnitAddCircle → ℂ := (f : L2T)
  let vmfn : UnitAddCircle → ℂ := (vm : L2T)
  let Φ : UnitAddCircle → ℂ := fun s ↦ (φ (AddCircle.equivIoc 1 0 s) : ℂ)
  have hΦ2 : MemLp Φ 2 μT := by
    have hφ_ioc : MemLp φ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hφ2.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hcomp : MemLp (fun s : UnitAddCircle ↦ φ (AddCircle.equivIoc 1 0 s)) 2 μT := by
      rw [← haar_vol]
      exact hφ_ioc.comp_measurePreserving measurePreserving_equivIoc_unit
    exact hcomp.ofReal
  have hvm_coeff (r : ℤ) : fourierCoeff vmfn r =
      if (m : ℤ) ≤ r then Complex.invSzegoCoeff φ (r - m).toNat else 0 := by
    rcases lt_or_ge r 0 with hr0 | hr0
    · rw [vm.fourierCoeff_eq_zero hr0, ite_eq_right_iff.mpr (by omega)]
    · obtain ⟨ℓ, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      dsimp only [vmfn, vm]
      rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply, fourierCoeff_fourierLp_smul]
      split_ifs with hmℓ
      · rw [show ((ℓ : ℤ) - (m : ℤ)).toNat = ℓ - m by omega,
          show ((ℓ : ℤ) - (m : ℤ)) = ((ℓ - m : ℕ) : ℤ) by omega,
          fourierCoeff_szegoHardy_nat, Complex.szegoCoeff_inv_eq]
      · exact g.fourierCoeff_eq_zero (by omega)
  have hΦ_coeff (k : ℤ) : fourierCoeff Φ k =
      ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * t) * (φ t : ℂ) := by
    rw [fourierCoeff_unit_eq_integral, ← haar_vol]
    have hpre := (AddCircle.intervalIntegral_preimage 1 0 fun s : UnitAddCircle ↦
      fourier (T := 1) (-k) s • Φ s).symm
    rw [hpre, zero_add]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at ht
    dsimp only [Φ]
    rw [AddCircle.equivIoc_coe_eq (by simpa only [zero_add] using ht), smul_eq_mul,
      fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 2; push_cast; ring
  have hprod_ae : Φ * vmfn =ᵐ[μT] fun s : UnitAddCircle ↦
      fourier (T := 1) (m : ℤ) s * starRingEnd ℂ (ffn s) := by
    have hvm_ae : vmfn =ᵐ[μT] fun s : UnitAddCircle ↦
        fourier (T := 1) (m : ℤ) s * (g : L2T) s := by
      dsimp only [vmfn, vm]
      rw [hardyShift_pow, coe_toeplitz_fourierLp_natCast_apply]
      exact TauCeti.coeFn_fourierLp_smul (T := 1) (m : ℤ) (g : L2T)
    filter_upwards [hvm_ae, ae_norm_szegoHardy_sq hφ,
      ae_szegoHardy_mul_inv_eq_one hφ hinv] with s h1 h4 h5
    rw [Pi.mul_apply, h1]
    dsimp only [Φ, ffn]
    rw [← h4, Complex.ofReal_pow, ← Complex.mul_conj']
    calc ((f : L2T) s * starRingEnd ℂ ((f : L2T) s)) * (fourier (T := 1) (m : ℤ) s * (g : L2T) s)
        = fourier (T := 1) (m : ℤ) s * starRingEnd ℂ ((f : L2T) s) *
            ((f : L2T) s * (g : L2T) s) := by ring
      _ = fourier (T := 1) (m : ℤ) s * starRingEnd ℂ ((f : L2T) s) := by rw [h5, mul_one]
  have hlhs : fourierCoeff (Φ * vmfn) (j : ℤ) =
      if j ≤ m then starRingEnd ℂ (Complex.szegoCoeff φ (m - j)) else 0 := by
    rw [fourierCoeff_congr_ae hprod_ae, fourierCoeff_unit_eq_integral]
    have hconj_int : (∫ s : UnitAddCircle,
        fourier (T := 1) (-(j : ℤ)) s •
          (fourier (T := 1) (m : ℤ) s * starRingEnd ℂ (ffn s)) ∂μT) =
        starRingEnd ℂ (∫ s : UnitAddCircle,
          fourier (T := 1) (-((m : ℤ) - (j : ℤ))) s • ffn s ∂μT) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, neg_neg, ← mul_assoc, ← fourier_add]
      congr 2; ring_nf
    rw [hconj_int, ← fourierCoeff_unit_eq_integral]
    split_ifs with hjm
    · rw [show ((m : ℤ) - (j : ℤ)) = ((m - j : ℕ) : ℤ) by omega, fourierCoeff_szegoHardy_nat]
    · rw [f.fourierCoeff_eq_zero (by omega), map_zero]
  have hconv := (Equiv.subLeft (j : ℤ)).hasSum_iff.mpr
    (hΦ2.hasSum_fourierCoeff_mul (Lp.memLp (vm : L2T)) (j : ℤ))
  have hconv' : HasSum (fun r : ℤ ↦ fourierCoeff Φ ((j : ℤ) - r) * fourierCoeff vmfn r)
      (if j ≤ m then starRingEnd ℂ (Complex.szegoCoeff φ (m - j)) else 0) := by
    rw [← hlhs]
    refine hconv.congr_fun fun r ↦ ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]; rfl
  have hnat := ((Int.ofNat_injective).hasSum_iff fun r hr ↦ ?_).mpr hconv'
  · refine hnat.congr_fun fun ℓ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Int.ofNat_eq_natCast, hΦ_coeff, hvm_coeff, toeplitzMoment_apply, Int.cast_sub]
    simp only [Nat.cast_le]
    split_ifs with hmℓ
    · rw [show ((ℓ : ℤ) - (m : ℤ)).toNat = ℓ - m by omega]
    · rfl
  · rcases lt_or_ge r 0 with hr0 | hr0
    · rw [hvm_coeff r, ite_eq_right_iff.mpr (by omega), mul_zero]
    · obtain ⟨ℓ, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
      exact absurd ⟨ℓ, rfl⟩ hr

/-- Right matrix inversion `T(φ) R(φ) = I` for `Matrix.toeplitzMoment` and
`Matrix.choleskySzegoInverse`: when `φ` is a square-integrable Szegő weight with
`(φ ·)⁻¹ ∈ L¹([0, 1])`, for all `j k : ℕ`,
`∑_{ℓ=0}^∞ T_{j, ℓ}(φ) R_{ℓ, k}(φ) = δ_{j, k}`. -/
theorem hasSum_toeplitzMoment_mul_choleskySzegoInverse {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ)
    (hφ2 : MeasureTheory.MemLp φ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1))
    (j k : ℕ) :
    HasSum (fun ℓ : ℕ ↦ toeplitzMoment φ j ℓ * choleskySzegoInverse φ ℓ k)
      (if j = k then 1 else 0) := by
  have hsum := hasSum_sum fun m (_ : m ∈ Finset.range (k + 1)) ↦
    (hasSum_toeplitzMoment_mul_invSzegoCoeff hφ hφ2 hinv j m).mul_right
      (starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m)))
  have hcongr : ∀ ℓ : ℕ,
      (∑ m ∈ Finset.range (k + 1),
        (toeplitzMoment φ j ℓ * (if m ≤ ℓ then Complex.invSzegoCoeff φ (ℓ - m) else 0)) *
          starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m))) =
      toeplitzMoment φ j ℓ * choleskySzegoInverse φ ℓ k := by
    intro ℓ
    rw [choleskySzegoInverse_apply, Finset.mul_sum,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right ℓ k)))]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hml : m ≤ ℓ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (min_le_left ℓ k)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hml h]; ring
    · intro m hm hnot
      have hml : ¬ m ≤ ℓ := fun h ↦ hnot (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_min h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hml, mul_zero, zero_mul]
  have hval : (∑ m ∈ Finset.range (k + 1),
      (if j ≤ m then starRingEnd ℂ (Complex.szegoCoeff φ (m - j)) else 0) *
        starRingEnd ℂ (Complex.invSzegoCoeff φ (k - m))) =
      if j = k then 1 else 0 := by
    rcases lt_or_ge k j with hkj | hjk
    · rw [ite_eq_right_iff.mpr (by omega)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [ite_eq_right_iff.mpr (by omega), zero_mul]
    · simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter,
        show (Finset.range (k + 1)).filter (fun m ↦ j ≤ m) = Finset.Ico j (k + 1) by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range]
      have hre : (∑ r ∈ Finset.range (k + 1 - j),
          starRingEnd ℂ (Complex.szegoCoeff φ (j + r - j)) *
            starRingEnd ℂ (Complex.invSzegoCoeff φ (k - (j + r)))) =
          starRingEnd ℂ (∑ r ∈ Finset.range (k - j + 1),
            Complex.szegoCoeff φ r * Complex.invSzegoCoeff φ (k - j - r)) := by
        rw [show k + 1 - j = k - j + 1 by omega, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Nat.add_sub_cancel_left, show k - (j + r) = k - j - r by omega, map_mul]
      rw [hre, Complex.sum_range_szegoCoeff_mul_invSzegoCoeff hφ.integrableOn_log (k - j)]
      split_ifs with h1 h2 h2 <;> simp at * <;> omega
  rw [hval] at hsum
  exact hsum.congr_fun fun ℓ ↦ (hcongr ℓ).symm

/-- Left matrix inversion `R(φ) T(φ) = I` for `Matrix.choleskySzegoInverse` and
`Matrix.toeplitzMoment`: when `φ` is a square-integrable Szegő weight with
`(φ ·)⁻¹ ∈ L¹([0, 1])`, for all `j k : ℕ`,
`∑_{ℓ=0}^∞ R_{j, ℓ}(φ) T_{ℓ, k}(φ) = δ_{j, k}`. -/
theorem hasSum_choleskySzegoInverse_mul_toeplitzMoment {φ : ℝ → ℝ}
    (hφ : MeasureTheory.IsSzegoWeight φ)
    (hφ2 : MeasureTheory.MemLp φ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hinv : MeasureTheory.IntegrableOn (fun t ↦ (φ t)⁻¹) (Set.Icc (0 : ℝ) 1))
    (j k : ℕ) :
    HasSum (fun ℓ : ℕ ↦ choleskySzegoInverse φ j ℓ * toeplitzMoment φ ℓ k)
      (if j = k then 1 else 0) := by
  have h := (hasSum_toeplitzMoment_mul_choleskySzegoInverse hφ hφ2 hinv k j).mapL
    Complex.conjCLE.toContinuousLinearMap
  have hcongr : ∀ ℓ : ℕ,
      Complex.conjCLE.toContinuousLinearMap (toeplitzMoment φ k ℓ * choleskySzegoInverse φ ℓ j) =
        choleskySzegoInverse φ j ℓ * toeplitzMoment φ ℓ k := by
    intro ℓ
    have hT : starRingEnd ℂ (toeplitzMoment φ k ℓ) = toeplitzMoment φ ℓ k := by
      simpa [conjTranspose_apply, Complex.star_def] using
        congrFun (congrFun (toeplitzMoment_conjTranspose φ) ℓ) k
    have hR : starRingEnd ℂ (choleskySzegoInverse φ ℓ j) = choleskySzegoInverse φ j ℓ := by
      simpa [conjTranspose_apply, Complex.star_def] using
        congrFun (congrFun (choleskySzegoInverse_conjTranspose φ) j) ℓ
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, hT, hR, mul_comm]
  have hval : Complex.conjCLE.toContinuousLinearMap (if k = j then (1 : ℂ) else 0) =
      if j = k then 1 else 0 := by
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    split_ifs with h1 h2 h2 <;> simp at * <;> omega
  rw [hval] at h
  exact h.congr_fun fun ℓ ↦ (hcongr ℓ).symm

end Matrix

end PaperLib
