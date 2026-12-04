module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Midpoint Collocation and Toeplitz Conditioning of the Finite Hilbert Operator

This module develops the uniform midpoint collocation discretization of `(I - i H_s) u = b` on
`(-s, s)`:

* **Midpoint collocation nodes**: `Complex.midpointNode s J j = -s + (j + 1 / 2) * (2 * s / J)`,
  their interior inclusion in `Set.Ioo (-s) s`, uniform spacing, strict monotonicity, and
  scale-invariant quadrature ratio `(2 * s / J) / (x_j - x_ℓ) = (j - ℓ)⁻¹`.
* **Scale-free collocation matrix**: `Matrix.finiteHilbertCollocation J` with entries `1` on the
  diagonal and `-I / (π * (j - ℓ))` off the diagonal.
* **Exact sawtooth Toeplitz quadratic-form representation**:
  `star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u) =
    (2 * π²)⁻¹ * ∫ θ in 0..(2 * π), θ * ‖∑ j, u_j e^{-i j θ}‖²`.
* **Spectral enclosure, positive definiteness, unique solvability, and polynomial conditioning**:
  Hermitian symmetry, strict positive definiteness of both `finiteHilbertCollocation J` and
  `2 • 1 - finiteHilbertCollocation J`, invertibility, nonzero determinant, unique solvability of
  `finiteHilbertCollocation J *ᵥ u = b`, Rayleigh bounds `(2 * J)⁻¹ ‖u‖₂² ≤ Re(uᴴ A_J u) ≤ 2 ‖u‖₂²`
  for `1 ≤ J`, inverse stability `‖u‖₂ ≤ 2 * J * ‖b‖₂`, and the `J = 2` benchmark evaluation.

## Main declarations

* `Complex.midpointNode`, `Complex.midpointNode_mem_Ioo`,
  `Complex.midpointNode_sub_midpointNode`, `Complex.step_div_midpointNode_sub`
* `Matrix.finiteHilbertCollocation`, `Matrix.dotProduct_mulVec_finiteHilbertCollocation`,
  `Matrix.integral_norm_trigPoly_sq`
* `Matrix.isHermitian_finiteHilbertCollocation`, `Matrix.posDef_finiteHilbertCollocation`,
  `Matrix.posDef_two_smul_one_sub_finiteHilbertCollocation`
* `Matrix.isUnit_finiteHilbertCollocation`, `Matrix.det_finiteHilbertCollocation_ne_zero`,
  `Matrix.existsUnique_mulVec_finiteHilbertCollocation`
* `Matrix.le_re_dotProduct_mulVec_finiteHilbertCollocation`,
  `Matrix.re_dotProduct_mulVec_finiteHilbertCollocation_le`,
  `Matrix.sqrt_sum_norm_sq_le_of_mulVec_finiteHilbertCollocation`,
  `Matrix.finiteHilbertCollocation_two_ne_one_and_det`
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ComplexOrder Matrix Real

/-! ### Uniform midpoint collocation nodes -/

namespace Complex

/-- The `j`-th uniform midpoint collocation node `-s + (j + 1 / 2) * (2 * s / J)` on `(-s, s)`. -/
def midpointNode (s : ℝ) (J : ℕ) (j : Fin J) : ℝ :=
  -s + ((j : ℝ) + 1 / 2) * (2 * s / J)

/-- Definitional formula for `Complex.midpointNode`. -/
theorem midpointNode_def (s : ℝ) (J : ℕ) (j : Fin J) :
    midpointNode s J j = -s + ((j : ℝ) + 1 / 2) * (2 * s / J) := by rfl

/-- Pairwise node spacing `midpointNode s J j - midpointNode s J ℓ = (j - ℓ) * (2 * s / J)`. -/
theorem midpointNode_sub_midpointNode (s : ℝ) {J : ℕ} (j ℓ : Fin J) :
    midpointNode s J j - midpointNode s J ℓ = ((j : ℝ) - (ℓ : ℝ)) * (2 * s / J) := by
  simp only [midpointNode]
  ring

/-- For `0 < s`, every midpoint collocation node lies strictly inside `Set.Ioo (-s) s`. -/
theorem midpointNode_mem_Ioo {s : ℝ} (hs : 0 < s) {J : ℕ} (j : Fin J) :
    midpointNode s J j ∈ Ioo (-s) s := by
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le j.1).trans_lt j.2)
  have hstep_pos : 0 < 2 * s / (J : ℝ) := by positivity
  have hj_lo : 0 < (j : ℝ) + 1 / 2 := by positivity
  have hj_hi : (j : ℝ) + 1 / 2 < (J : ℝ) := by
    have hj1 : (j : ℝ) + 1 ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    linarith
  rw [midpointNode_def, mem_Ioo]
  refine ⟨by linarith [mul_pos hj_lo hstep_pos], ?_⟩
  calc -s + ((j : ℝ) + 1 / 2) * (2 * s / (J : ℝ))
      < -s + (J : ℝ) * (2 * s / (J : ℝ)) := by gcongr
    _ = s := by field_simp [hJ_pos.ne']; ring

/-- For `0 < s`, `j ↦ midpointNode s J j` is strictly increasing. -/
theorem strictMono_midpointNode {s : ℝ} (hs : 0 < s) (J : ℕ) :
    StrictMono (midpointNode s J) := by
  intro j ℓ hjℓ
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le j.1).trans_lt j.2)
  have hstep_pos : 0 < 2 * s / (J : ℝ) := by positivity
  have hdiff_pos : 0 < (ℓ : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hjℓ)
  have hsub := midpointNode_sub_midpointNode s ℓ j
  linarith [mul_pos hdiff_pos hstep_pos]

/-- Distinct midpoint nodes are separated when `0 < s`. -/
theorem midpointNode_sub_ne_zero {s : ℝ} (hs : 0 < s) {J : ℕ} {j ℓ : Fin J} (hjℓ : j ≠ ℓ) :
    midpointNode s J j - midpointNode s J ℓ ≠ 0 :=
  sub_ne_zero.mpr ((strictMono_midpointNode hs J).injective.ne hjℓ)

/-- Scale-invariant ratio `(2 * s / J) / (midpointNode s J j - midpointNode s J ℓ) = (j - ℓ)⁻¹`
for `0 < s`. -/
theorem step_div_midpointNode_sub {s : ℝ} (hs : 0 < s) {J : ℕ} (j ℓ : Fin J) :
    (2 * s / (J : ℝ)) / (midpointNode s J j - midpointNode s J ℓ) =
      ((j : ℝ) - (ℓ : ℝ))⁻¹ := by
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le j.1).trans_lt j.2)
  rw [midpointNode_sub_midpointNode]
  field_simp [hs.ne', hJ_pos.ne']

end Complex

/-! ### Finite Hilbert collocation matrix and Toeplitz quadratic form -/

namespace Matrix

/-- The `J × J` scale-free midpoint collocation matrix of `I - i H_s`, with diagonal `1` and
off-diagonal entries `-I / (π * (j - ℓ))`. -/
def finiteHilbertCollocation (J : ℕ) : Matrix (Fin J) (Fin J) ℂ :=
  Matrix.of fun j ℓ : Fin J ↦ if j = ℓ then 1 else -Complex.I / (Real.pi * ((j : ℂ) - (ℓ : ℂ)))

/-- Definitional formula for `Matrix.finiteHilbertCollocation`. -/
theorem finiteHilbertCollocation_def (J : ℕ) :
    finiteHilbertCollocation J =
      Matrix.of fun j ℓ : Fin J ↦
        if j = ℓ then 1 else -Complex.I / (Real.pi * ((j : ℂ) - (ℓ : ℂ))) := by rfl

/-- Entrywise formula for `Matrix.finiteHilbertCollocation`. -/
theorem finiteHilbertCollocation_apply {J : ℕ} (j ℓ : Fin J) :
    finiteHilbertCollocation J j ℓ =
      if j = ℓ then 1 else -Complex.I / (Real.pi * ((j : ℂ) - (ℓ : ℂ))) := by rfl

/-- Diagonal entries of `Matrix.finiteHilbertCollocation` equal `1`. -/
@[simp, grind =]
theorem finiteHilbertCollocation_apply_self {J : ℕ} (j : Fin J) :
    finiteHilbertCollocation J j j = 1 := by
  simp [finiteHilbertCollocation_apply]

/-- Off-diagonal entries of `Matrix.finiteHilbertCollocation` equal `-I / (π * (j - ℓ))`. -/
theorem finiteHilbertCollocation_apply_of_ne {J : ℕ} {j ℓ : Fin J} (hjℓ : j ≠ ℓ) :
    finiteHilbertCollocation J j ℓ = -Complex.I / (Real.pi * ((j : ℂ) - (ℓ : ℂ))) := by
  simp [finiteHilbertCollocation_apply, hjℓ]

/-- Off-diagonal entries of `Matrix.finiteHilbertCollocation` match the midpoint quadrature weights
`-(i / π) * ((2 * s / J) / (x_j - x_ℓ))` for every `0 < s`. -/
theorem finiteHilbertCollocation_apply_of_ne_eq_midpointNode {s : ℝ} (hs : 0 < s) {J : ℕ}
    {j ℓ : Fin J} (hjℓ : j ≠ ℓ) :
    finiteHilbertCollocation J j ℓ =
      (-Complex.I / (Real.pi : ℂ)) *
        (((2 * s / (J : ℝ)) / (Complex.midpointNode s J j - Complex.midpointNode s J ℓ) : ℝ) :
          ℂ) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub_ne : (j : ℂ) - (ℓ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hjℓ (Fin.ext (Nat.cast_injective h))
  rw [finiteHilbertCollocation_apply_of_ne hjℓ, Complex.step_div_midpointNode_sub hs j ℓ,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
  field_simp [hpi_ne, hsub_ne]

private lemma hasDerivAt_ofReal_id (θ : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hslope : (t⁻¹ : ℝ) • (((θ + t : ℝ) : ℂ) - (θ : ℂ)) = 1 := by
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, add_sub_cancel_left,
      inv_mul_cancel₀ ht_c]
  rw [hslope, dist_self]
  exact hε

private lemma exp_two_pi_mul_I_int (k : ℤ) :
    Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi : ℂ)) = 1 := by
  have h : Complex.I * (k : ℂ) * (2 * Real.pi : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma integral_exp_int_zero_two_pi (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * θ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [Complex.ofReal_mul]
  · have hck : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * t) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * θ)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (hasDerivAt_ofReal_id θ).const_mul (Complex.I * (k : ℂ))
      exact (hlin.cexp.div_const (Complex.I * (k : ℂ))).congr_deriv
        (mul_div_cancel_right₀ _ hck)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * θ))
        |>.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Complex.ofReal_mul,
      Complex.ofReal_ofNat, exp_two_pi_mul_I_int k, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]

private lemma integral_mul_exp_int_zero_two_pi (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (θ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)) =
      if k = 0 then ((2 * Real.pi ^ 2 : ℝ) : ℂ)
      else -(2 * Real.pi : ℂ) * Complex.I / (k : ℂ) := by
  split_ifs with hk
  · subst hk
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ ((t : ℂ) * (t : ℂ)) / 2) ((θ : ℂ) * 1) θ := by
      intro θ _
      exact (((hasDerivAt_ofReal_id θ).mul (hasDerivAt_ofReal_id θ)).div_const 2).congr_deriv
        (by ring)
    have hcongr : (fun θ : ℝ ↦ (θ : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * θ)) =
        fun θ : ℝ ↦ (θ : ℂ) * 1 := by ext θ; simp
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ (θ : ℂ) * 1).intervalIntegrable _ _)]
    push_cast
    ring
  · have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hck : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hk_ne
    let F : ℝ → ℂ := fun t ↦
      ((t : ℂ) / (Complex.I * (k : ℂ)) + 1 / (k : ℂ) ^ 2) *
        Complex.exp (Complex.I * (k : ℂ) * t)
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F ((θ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / (Complex.I * (k : ℂ)) + 1 / (k : ℂ) ^ 2)
          (1 / (Complex.I * (k : ℂ))) θ := by
        simpa using ((hasDerivAt_ofReal_id θ).div_const (Complex.I * (k : ℂ))).add_const
          (1 / (k : ℂ) ^ 2)
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (k : ℂ) * (t : ℂ))
          (Complex.I * (k : ℂ)) θ := by
        simpa using (hasDerivAt_ofReal_id θ).const_mul (Complex.I * (k : ℂ))
      have h2 := hlin.cexp
      refine (h1.mul h2).congr_deriv ?_
      have cancel_ik : 1 / (Complex.I * (k : ℂ)) + (1 / (k : ℂ) ^ 2) * (Complex.I * (k : ℂ)) =
          0 := by
        field_simp [hck, hk_ne]
        simp [Complex.I_sq]
      calc 1 / (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * θ) +
            ((θ : ℂ) / (Complex.I * (k : ℂ)) + 1 / (k : ℂ) ^ 2) *
              (Complex.exp (Complex.I * (k : ℂ) * θ) * (Complex.I * (k : ℂ)))
          = (((θ : ℂ) / (Complex.I * (k : ℂ))) * (Complex.I * (k : ℂ)) +
              (1 / (Complex.I * (k : ℂ)) + (1 / (k : ℂ) ^ 2) * (Complex.I * (k : ℂ)))) *
              Complex.exp (Complex.I * (k : ℂ) * θ) := by ring
        _ = (θ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) := by
            rw [cancel_ik, add_zero, div_mul_cancel₀ _ hck]
    have hint : IntervalIntegrable
        (fun θ : ℝ ↦ (θ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ (θ : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ))
        |>.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp only [F, Complex.ofReal_mul, Complex.ofReal_ofNat, exp_two_pi_mul_I_int k,
      Complex.ofReal_zero, zero_div, zero_add, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hck, hk_ne]
    simp [Complex.I_sq]

private lemma norm_sq_trigPoly_eq_sum (J : ℕ) (u : Fin J → ℂ) (θ : ℝ) :
    ((‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin J, ∑ ℓ : Fin J,
        star (u j) * u ℓ * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ) := by
  let P : ℂ := ∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)
  have hnorm : ((‖P‖ ^ 2 : ℝ) : ℂ) = star P * P := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  change ((‖P‖ ^ 2 : ℝ) : ℂ) = _
  rw [hnorm]
  simp only [P, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hconj_exp : star (Complex.exp (-Complex.I * (j : ℂ) * θ)) =
      Complex.exp (Complex.I * (j : ℂ) * θ) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [star_mul', hconj_exp]
  have hexp_mul : Complex.exp (Complex.I * (j : ℂ) * θ) * Complex.exp (-Complex.I * (ℓ : ℂ) * θ) =
      Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (star (u j) * Complex.exp (Complex.I * (j : ℂ) * θ)) *
        (u ℓ * Complex.exp (-Complex.I * (ℓ : ℂ) * θ))
      = star (u j) * u ℓ *
          (Complex.exp (Complex.I * (j : ℂ) * θ) * Complex.exp (-Complex.I * (ℓ : ℂ) * θ)) := by
        ring
    _ = star (u j) * u ℓ * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ) := by
        rw [hexp_mul]

private lemma intervalIntegral_finset_sum_zero_two_pi {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, f i θ) =
      ∑ i ∈ s, ∫ θ in (0 : ℝ)..(2 * Real.pi), f i θ := by
  classical
  have hcont_sum : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) →
      Continuous (fun θ : ℝ ↦ ∑ i ∈ t, f i θ) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a t ha iht =>
      have hfun : (fun θ : ℝ ↦ ∑ i ∈ insert a t, f i θ) =
          fun θ : ℝ ↦ f a θ + ∑ i ∈ t, f i θ := by ext θ; exact Finset.sum_insert ha
      rw [hfun]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcont_s := hcont_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun θ : ℝ ↦ ∑ i ∈ insert a s, f i θ) =
        fun θ : ℝ ↦ f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [hadd, intervalIntegral.integral_add
      ((hf a (Finset.mem_insert_self a s)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      (hcont_s.intervalIntegrable (μ := volume) 0 (2 * Real.pi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Parseval's identity on `[0, 2π]` for the collocation trigonometric polynomial
`θ ↦ ∑ j : Fin J, u j * exp (-i j θ)`. -/
theorem integral_norm_trigPoly_sq (J : ℕ) (u : Fin J → ℂ) :
    (2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2) =
      ∑ j : Fin J, ‖u j‖ ^ 2 := by
  suffices hC : (((2 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2) : ℝ) : ℂ) =
      ((∑ j : Fin J, ‖u j‖ ^ 2 : ℝ) : ℂ) from Complex.ofReal_injective hC
  have hcont : Continuous fun θ : ℝ ↦
      ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 := by fun_prop
  have hcast : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))).symm
  rw [Complex.ofReal_mul, Complex.ofReal_inv, hcast]
  simp_rw [norm_sq_trigPoly_eq_sum]
  rw [intervalIntegral_finset_sum_zero_two_pi Finset.univ fun j _ ↦ by fun_prop]
  have hinner : ∀ j : Fin J,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ ℓ : Fin J,
        star (u j) * u ℓ * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ)) =
      ∑ ℓ : Fin J, star (u j) * u ℓ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ) := fun j ↦ by
    rw [intervalIntegral_finset_sum_zero_two_pi Finset.univ fun ℓ _ ↦ by fun_prop]
    exact Finset.sum_congr rfl fun ℓ _ ↦ intervalIntegral.integral_const_mul _ _
  simp_rw [hinner, integral_exp_int_zero_two_pi]
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · simp only [sub_self, ↓reduceIte]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hnsq : star (u j) * u j = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, hnsq]
    field_simp [h2pi_ne]
  · intro ℓ _ hℓj
    have hsub_ne : (j : ℤ) - (ℓ : ℤ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hℓj (Fin.ext (Int.ofNat.inj h).symm)
    simp [hsub_ne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- **Exact sawtooth Toeplitz quadratic-form representation** of `Matrix.finiteHilbertCollocation`:
`star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u) =
  (2 * π²)⁻¹ * ∫ θ in 0..(2 * π), θ * ‖∑ j : Fin J, u j * exp (-I * j * θ)‖ ^ 2`. -/
theorem dotProduct_mulVec_finiteHilbertCollocation (J : ℕ) (u : Fin J → ℂ) :
    star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u) =
      (((2 * Real.pi ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          θ * ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
  have hcont : Continuous fun θ : ℝ ↦
      θ * ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 := by fun_prop
  have hcast_int : ((∫ θ in (0 : ℝ)..(2 * Real.pi),
      θ * ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (θ : ℂ) * ((‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := (Complex.ofRealCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))).symm
    exact h1.trans (intervalIntegral.integral_congr fun θ _ ↦ by simp)
  rw [Complex.ofReal_mul, Complex.ofReal_inv, hcast_int]
  simp_rw [norm_sq_trigPoly_eq_sum, Finset.mul_sum]
  rw [intervalIntegral_finset_sum_zero_two_pi Finset.univ fun j _ ↦ by fun_prop]
  have hinner : ∀ j : Fin J,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ ℓ : Fin J,
        (θ : ℂ) * (star (u j) * u ℓ *
          Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ))) =
      ∑ ℓ : Fin J, star (u j) * u ℓ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (θ : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ) := fun j ↦ by
    rw [intervalIntegral_finset_sum_zero_two_pi Finset.univ fun ℓ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hcomm : (fun θ : ℝ ↦ (θ : ℂ) *
        (star (u j) * u ℓ * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ))) =
        fun θ : ℝ ↦ (star (u j) * u ℓ) *
          ((θ : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (ℓ : ℤ) : ℤ) : ℂ) * θ)) := by
      ext θ; ring
    rw [hcomm, intervalIntegral.integral_const_mul]
  simp_rw [hinner, integral_mul_exp_int_zero_two_pi]
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.star_apply, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hjℓ : j = ℓ
  · subst hjℓ
    simp only [finiteHilbertCollocation_apply_self, sub_self, ↓reduceIte, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    field_simp [hpi_ne]
  · have hsub_ne : (j : ℤ) - (ℓ : ℤ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hjℓ (Fin.ext (Int.ofNat.inj h))
    have hsub_ne_c : (j : ℂ) - (ℓ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hjℓ (Fin.ext (Nat.cast_injective h))
    rw [finiteHilbertCollocation_apply_of_ne hjℓ]
    simp only [hsub_ne, ↓reduceIte]
    push_cast
    field_simp [hpi_ne, hsub_ne_c]

/-! ### Hermitian symmetry, Rayleigh bounds, positive definiteness, and inverse stability -/

/-- `Matrix.finiteHilbertCollocation J` is Hermitian for every `J : ℕ`. -/
theorem isHermitian_finiteHilbertCollocation (J : ℕ) :
    (finiteHilbertCollocation J).IsHermitian := by
  ext j ℓ
  rw [conjTranspose_apply]
  by_cases hjℓ : j = ℓ
  · subst hjℓ; simp
  · have hℓj : ℓ ≠ j := Ne.symm hjℓ
    rw [finiteHilbertCollocation_apply_of_ne hℓj, finiteHilbertCollocation_apply_of_ne hjℓ,
      Complex.star_def, map_div₀, map_neg, Complex.conj_I, neg_neg, map_mul, Complex.conj_ofReal,
      map_sub, Complex.conj_natCast, Complex.conj_natCast]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsub_ne : (j : ℂ) - (ℓ : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hjℓ (Fin.ext (Nat.cast_injective h))
    have hsub_ne' : (ℓ : ℂ) - (j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hℓj (Fin.ext (Nat.cast_injective h))
    field_simp [hpi_ne, hsub_ne, hsub_ne']
    ring

private lemma norm_trigPoly_sq_le (J : ℕ) (u : Fin J → ℂ) (θ : ℝ) :
    ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 ≤
      (J : ℝ) * ∑ j : Fin J, ‖u j‖ ^ 2 := by
  have h1 : ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ≤
      ∑ j : Fin J, (1 : ℝ) * ‖u j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-Complex.I * (j : ℂ) * (θ : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one, one_mul]
  calc ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2
      ≤ (∑ j : Fin J, (1 : ℝ) * ‖u j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ _ : Fin J, (1 : ℝ) ^ 2) * ∑ j : Fin J, ‖u j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖u j‖)
    _ = (J : ℝ) * ∑ j : Fin J, ‖u j‖ ^ 2 := by simp

/-- Upper Rayleigh bound `(star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u)).re ≤ 2 * ∑ j, ‖u j‖ ^ 2`. -/
theorem re_dotProduct_mulVec_finiteHilbertCollocation_le (J : ℕ) (u : Fin J → ℂ) :
    (star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u)).re ≤ 2 * ∑ j : Fin J, ‖u j‖ ^ 2 := by
  rw [dotProduct_mulVec_finiteHilbertCollocation, Complex.ofReal_re]
  let g : ℝ → ℝ := fun θ ↦ ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hle : (∫ θ in (0 : ℝ)..(2 * Real.pi), θ * g θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * g θ := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((continuous_id.mul hg_cont).intervalIntegrable _ _)
      ((continuous_const.mul hg_cont).intervalIntegrable _ _) fun θ hθ ↦ ?_
    exact mul_le_mul_of_nonneg_right hθ.2 (sq_nonneg _)
  calc (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), θ * g θ
      ≤ (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * g θ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
        rw [intervalIntegral.integral_const_mul]
        field_simp [Real.pi_ne_zero]
    _ = 2 * ∑ j : Fin J, ‖u j‖ ^ 2 := by rw [integral_norm_trigPoly_sq]

/-- Sharp polynomial lower Rayleigh bound for `1 ≤ J`:
`(2 * J)⁻¹ * ∑ j, ‖u j‖ ^ 2 ≤ (star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u)).re`. -/
theorem le_re_dotProduct_mulVec_finiteHilbertCollocation {J : ℕ} (hJ : 1 ≤ J) (u : Fin J → ℂ) :
    (2 * (J : ℝ))⁻¹ * (∑ j : Fin J, ‖u j‖ ^ 2) ≤
      (star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u)).re := by
  rw [dotProduct_mulVec_finiteHilbertCollocation, Complex.ofReal_re]
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  let E : ℝ := ∑ j : Fin J, ‖u j‖ ^ 2
  let g : ℝ → ℝ := fun θ ↦ ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  let δ : ℝ := Real.pi / (J : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hJ_pos
  have hδ_le_2pi : δ ≤ 2 * Real.pi := by
    have hle_pi : Real.pi / (J : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le hJ_ge
    linarith [Real.pi_pos]
  have htotal : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 2 * Real.pi * E := by
    have hp : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = E :=
      integral_norm_trigPoly_sq J u
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
          field_simp [Real.pi_ne_zero]
      _ = 2 * Real.pi * E := by rw [hp]
  have hhead : (∫ θ in (0 : ℝ)..δ, g θ) ≤ Real.pi * E := by
    calc (∫ θ in (0 : ℝ)..δ, g θ)
        ≤ ∫ _ in (0 : ℝ)..δ, (J : ℝ) * E :=
          intervalIntegral.integral_mono_on hδ_pos.le (hg_cont.intervalIntegrable _ _)
            intervalIntegrable_const fun θ _ ↦ norm_trigPoly_sq_le J u θ
      _ = δ * ((J : ℝ) * E) := by simp; ring
      _ = Real.pi * E := by dsimp [δ]; field_simp [hJ_pos.ne']
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := δ) (c := 2 * Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)
  have htail : Real.pi * E ≤ ∫ θ in δ..(2 * Real.pi), g θ := by linarith
  have hsplit_w := intervalIntegral.integral_add_adjacent_intervals
    (f := fun θ : ℝ ↦ θ * g θ) (a := (0 : ℝ)) (b := δ) (c := 2 * Real.pi)
    ((continuous_id.mul hg_cont).intervalIntegrable (μ := volume) _ _)
    ((continuous_id.mul hg_cont).intervalIntegrable (μ := volume) _ _)
  have hhead_w_nn : 0 ≤ ∫ θ in (0 : ℝ)..δ, θ * g θ :=
    intervalIntegral.integral_nonneg hδ_pos.le fun θ hθ ↦ mul_nonneg hθ.1 (sq_nonneg _)
  have htail_w : δ * (Real.pi * E) ≤ ∫ θ in δ..(2 * Real.pi), θ * g θ := by
    calc δ * (Real.pi * E)
        ≤ δ * ∫ θ in δ..(2 * Real.pi), g θ := mul_le_mul_of_nonneg_left htail hδ_pos.le
      _ = ∫ θ in δ..(2 * Real.pi), δ * g θ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ θ in δ..(2 * Real.pi), θ * g θ :=
          intervalIntegral.integral_mono_on hδ_le_2pi
            ((continuous_const.mul hg_cont).intervalIntegrable (μ := volume) _ _)
            ((continuous_id.mul hg_cont).intervalIntegrable (μ := volume) _ _) fun θ hθ ↦
              mul_le_mul_of_nonneg_right hθ.1 (sq_nonneg _)
  have hfull_w : δ * (Real.pi * E) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), θ * g θ := by
    linarith [hsplit_w]
  calc (2 * (J : ℝ))⁻¹ * E
      = (2 * Real.pi ^ 2)⁻¹ * (δ * (Real.pi * E)) := by
        dsimp [δ]; field_simp [Real.pi_ne_zero, hJ_pos.ne']
    _ ≤ (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), θ * g θ :=
        mul_le_mul_of_nonneg_left hfull_w (by positivity)

private lemma dotProduct_two_smul_one_sub_finiteHilbertCollocation (J : ℕ) (u : Fin J → ℂ) :
    star u ⬝ᵥ ((2 • (1 : Matrix (Fin J) (Fin J) ℂ) - finiteHilbertCollocation J) *ᵥ u) =
      (((2 * Real.pi ^ 2)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.pi - θ) *
            ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
  let g : ℝ → ℝ := fun θ ↦ ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  have h2u : star u ⬝ᵥ ((2 • (1 : Matrix (Fin J) (Fin J) ℂ)) *ᵥ u) =
      ((2 * ∑ j : Fin J, ‖u j‖ ^ 2 : ℝ) : ℂ) := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sum]
    congr 1
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hparseval : 2 * ∑ j : Fin J, ‖u j‖ ^ 2 =
      (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi) * g θ := by
    rw [intervalIntegral.integral_const_mul, ← integral_norm_trigPoly_sq J u]
    change 2 * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = _
    field_simp [Real.pi_ne_zero]
  rw [sub_mulVec, dotProduct_sub, h2u, dotProduct_mulVec_finiteHilbertCollocation,
    ← Complex.ofReal_sub, hparseval, ← mul_sub]
  congr 1
  congr 1
  have hsub := intervalIntegral.integral_sub
    (f := fun θ : ℝ ↦ (2 * Real.pi) * g θ) (g := fun θ : ℝ ↦ θ * g θ)
    ((continuous_const.mul hg_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    ((continuous_id.mul hg_cont).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  exact hsub.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ by dsimp [g]; ring)

private lemma le_re_dotProduct_two_smul_one_sub_finiteHilbertCollocation {J : ℕ} (hJ : 1 ≤ J)
    (u : Fin J → ℂ) :
    (2 * (J : ℝ))⁻¹ * (∑ j : Fin J, ‖u j‖ ^ 2) ≤
      (star u ⬝ᵥ ((2 • (1 : Matrix (Fin J) (Fin J) ℂ) - finiteHilbertCollocation J) *ᵥ u)).re := by
  rw [dotProduct_two_smul_one_sub_finiteHilbertCollocation, Complex.ofReal_re]
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  let E : ℝ := ∑ j : Fin J, ‖u j‖ ^ 2
  let g : ℝ → ℝ := fun θ ↦ ‖∑ j : Fin J, u j * Complex.exp (-Complex.I * (j : ℂ) * θ)‖ ^ 2
  have hg_cont : Continuous g := by fun_prop
  let δ : ℝ := Real.pi / (J : ℝ)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hJ_pos
  have hδ_le_pi : δ ≤ Real.pi := div_le_self Real.pi_pos.le hJ_ge
  let c : ℝ := 2 * Real.pi - δ
  have hc_nn : 0 ≤ c := by dsimp [c]; linarith [Real.pi_pos]
  have hc_le : c ≤ 2 * Real.pi := by dsimp [c]; linarith
  have htotal : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 2 * Real.pi * E := by
    have hp : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = E :=
      integral_norm_trigPoly_sq J u
    calc (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ)
        = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) := by
          field_simp [Real.pi_ne_zero]
      _ = 2 * Real.pi * E := by rw [hp]
  have htail : (∫ θ in c..(2 * Real.pi), g θ) ≤ Real.pi * E := by
    calc (∫ θ in c..(2 * Real.pi), g θ)
        ≤ ∫ _ in c..(2 * Real.pi), (J : ℝ) * E :=
          intervalIntegral.integral_mono_on hc_le (hg_cont.intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const fun θ _ ↦ norm_trigPoly_sq_le J u θ
      _ = (2 * Real.pi - c) * ((J : ℝ) * E) := by simp; ring
      _ = Real.pi * E := by dsimp [c, δ]; field_simp [hJ_pos.ne']; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := c) (c := 2 * Real.pi)
    (hg_cont.intervalIntegrable (μ := volume) _ _) (hg_cont.intervalIntegrable (μ := volume) _ _)
  have hhead : Real.pi * E ≤ ∫ θ in (0 : ℝ)..c, g θ := by linarith
  have hw_cont : Continuous (fun θ : ℝ ↦ (2 * Real.pi - θ) * g θ) :=
    (continuous_const.sub continuous_id).mul hg_cont
  have hsplit_w := intervalIntegral.integral_add_adjacent_intervals
    (f := fun θ : ℝ ↦ (2 * Real.pi - θ) * g θ) (a := (0 : ℝ)) (b := c) (c := 2 * Real.pi)
    (hw_cont.intervalIntegrable (μ := volume) _ _) (hw_cont.intervalIntegrable (μ := volume) _ _)
  have htail_w_nn : 0 ≤ ∫ θ in c..(2 * Real.pi), (2 * Real.pi - θ) * g θ :=
    intervalIntegral.integral_nonneg hc_le fun θ hθ ↦
      mul_nonneg (sub_nonneg.mpr hθ.2) (sq_nonneg _)
  have hhead_w : δ * (Real.pi * E) ≤ ∫ θ in (0 : ℝ)..c, (2 * Real.pi - θ) * g θ := by
    calc δ * (Real.pi * E)
        ≤ δ * ∫ θ in (0 : ℝ)..c, g θ := mul_le_mul_of_nonneg_left hhead hδ_pos.le
      _ = ∫ θ in (0 : ℝ)..c, δ * g θ := (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ θ in (0 : ℝ)..c, (2 * Real.pi - θ) * g θ :=
          intervalIntegral.integral_mono_on hc_nn
            ((continuous_const.mul hg_cont).intervalIntegrable (μ := volume) _ _)
            (hw_cont.intervalIntegrable (μ := volume) _ _) fun θ hθ ↦
              mul_le_mul_of_nonneg_right (by dsimp [c] at hθ; linarith [hθ.2]) (sq_nonneg _)
  have hfull_w : δ * (Real.pi * E) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - θ) * g θ := by
    linarith [hsplit_w]
  calc (2 * (J : ℝ))⁻¹ * E
      = (2 * Real.pi ^ 2)⁻¹ * (δ * (Real.pi * E)) := by
        dsimp [δ]; field_simp [Real.pi_ne_zero, hJ_pos.ne']
    _ ≤ (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - θ) * g θ :=
        mul_le_mul_of_nonneg_left hfull_w (by positivity)

/-- `Matrix.finiteHilbertCollocation J` is strictly positive definite for every `J : ℕ`. -/
theorem posDef_finiteHilbertCollocation (J : ℕ) :
    (finiteHilbertCollocation J).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_finiteHilbertCollocation J) fun u hu ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  have hJ : 1 ≤ J := Nat.succ_le_of_lt ((Nat.zero_le j₀.1).trans_lt j₀.2)
  have hsum_pos : 0 < ∑ j : Fin J, ‖u j‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
  have hre_pos : 0 < (star u ⬝ᵥ (finiteHilbertCollocation J *ᵥ u)).re :=
    (mul_pos (by positivity) hsum_pos).trans_le
      (le_re_dotProduct_mulVec_finiteHilbertCollocation hJ u)
  rw [dotProduct_mulVec_finiteHilbertCollocation] at hre_pos ⊢
  rw [Complex.ofReal_re] at hre_pos
  exact RCLike.ofReal_pos.mpr hre_pos

/-- `2 • 1 - Matrix.finiteHilbertCollocation J` is strictly positive definite for every `J : ℕ`. -/
theorem posDef_two_smul_one_sub_finiteHilbertCollocation (J : ℕ) :
    (2 • (1 : Matrix (Fin J) (Fin J) ℂ) - finiteHilbertCollocation J).PosDef := by
  have hherm : (2 • (1 : Matrix (Fin J) (Fin J) ℂ) - finiteHilbertCollocation J).IsHermitian := by
    rw [two_nsmul]
    exact (isHermitian_one.add isHermitian_one).sub (isHermitian_finiteHilbertCollocation J)
  refine PosDef.of_dotProduct_mulVec_pos hherm fun u hu ↦ ?_
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu
  have hJ : 1 ≤ J := Nat.succ_le_of_lt ((Nat.zero_le j₀.1).trans_lt j₀.2)
  have hsum_pos : 0 < ∑ j : Fin J, ‖u j‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
  have hre_pos : 0 <
      (star u ⬝ᵥ ((2 • (1 : Matrix (Fin J) (Fin J) ℂ) - finiteHilbertCollocation J) *ᵥ u)).re :=
    (mul_pos (by positivity) hsum_pos).trans_le
      (le_re_dotProduct_two_smul_one_sub_finiteHilbertCollocation hJ u)
  rw [dotProduct_two_smul_one_sub_finiteHilbertCollocation] at hre_pos ⊢
  rw [Complex.ofReal_re] at hre_pos
  exact RCLike.ofReal_pos.mpr hre_pos

/-- `Matrix.finiteHilbertCollocation J` is invertible for every `J : ℕ`. -/
theorem isUnit_finiteHilbertCollocation (J : ℕ) :
    IsUnit (finiteHilbertCollocation J) :=
  (posDef_finiteHilbertCollocation J).isUnit

/-- The determinant of `Matrix.finiteHilbertCollocation J` is nonzero for every `J : ℕ`. -/
theorem det_finiteHilbertCollocation_ne_zero (J : ℕ) :
    (finiteHilbertCollocation J).det ≠ 0 :=
  (posDef_finiteHilbertCollocation J).det_pos.ne'

/-- For every `J : ℕ` and right-hand side `b : Fin J → ℂ`, the collocation linear system
`finiteHilbertCollocation J *ᵥ u = b` has a unique solution `u`. -/
theorem existsUnique_mulVec_finiteHilbertCollocation (J : ℕ) (b : Fin J → ℂ) :
    ∃! u : Fin J → ℂ, finiteHilbertCollocation J *ᵥ u = b := by
  have hdet : IsUnit (finiteHilbertCollocation J).det :=
    isUnit_iff_ne_zero.mpr (det_finiteHilbertCollocation_ne_zero J)
  refine ⟨(finiteHilbertCollocation J)⁻¹ *ᵥ b, mulVec_nonsing_inv_mulVec hdet b, fun u hu ↦ ?_⟩
  rw [← hu, nonsing_inv_mulVec_mulVec hdet]
where
  mulVec_nonsing_inv_mulVec {A : Matrix (Fin J) (Fin J) ℂ} (h : IsUnit A.det) (v : Fin J → ℂ) :
      A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv A h, one_mulVec]
  nonsing_inv_mulVec_mulVec {A : Matrix (Fin J) (Fin J) ℂ} (h : IsUnit A.det) (v : Fin J → ℂ) :
      A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul A h, one_mulVec]

/-- Polynomial inverse stability bound: for `1 ≤ J` and `finiteHilbertCollocation J *ᵥ u = b`,
`√(∑ j, ‖u j‖ ^ 2) ≤ 2 * J * √(∑ j, ‖b j‖ ^ 2)`. -/
theorem sqrt_sum_norm_sq_le_of_mulVec_finiteHilbertCollocation {J : ℕ} (hJ : 1 ≤ J)
    {u b : Fin J → ℂ} (hub : finiteHilbertCollocation J *ᵥ u = b) :
    Real.sqrt (∑ j : Fin J, ‖u j‖ ^ 2) ≤ 2 * (J : ℝ) * Real.sqrt (∑ j : Fin J, ‖b j‖ ^ 2) := by
  let U : ℝ := Real.sqrt (∑ j : Fin J, ‖u j‖ ^ 2)
  let B : ℝ := Real.sqrt (∑ j : Fin J, ‖b j‖ ^ 2)
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hJ_pos : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  change U ≤ 2 * (J : ℝ) * B
  rcases hU_nn.eq_or_lt with hU0 | hU_pos
  · rw [← hU0]; positivity
  · have hUsq : U ^ 2 = ∑ j : Fin J, ‖u j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hlow := le_re_dotProduct_mulVec_finiteHilbertCollocation hJ u
    rw [hub, ← hUsq] at hlow
    have hcs : (star u ⬝ᵥ b).re ≤ U * B := by
      have h1 : (star u ⬝ᵥ b).re ≤ ∑ j : Fin J, ‖u j‖ * ‖b j‖ := by
        calc (star u ⬝ᵥ b).re ≤ ‖star u ⬝ᵥ b‖ := Complex.re_le_norm _
          _ ≤ ∑ j : Fin J, ‖star (u j) * b j‖ := norm_sum_le _ _
          _ = ∑ j : Fin J, ‖u j‖ * ‖b j‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_star]
      have h2 : ∑ j : Fin J, ‖u j‖ * ‖b j‖ ≤ U * B := by
        have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖u j‖) (fun j ↦ ‖b j‖)
        have hsum_nn : 0 ≤ ∑ j : Fin J, ‖u j‖ * ‖b j‖ :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      exact h1.trans h2
    have hineq : (2 * (J : ℝ))⁻¹ * U ^ 2 ≤ U * B := hlow.trans hcs
    have hmul : U * U ≤ (2 * (J : ℝ) * B) * U := by
      have h2J : 0 < 2 * (J : ℝ) := by positivity
      have h' := mul_le_mul_of_nonneg_left hineq h2J.le
      rw [← mul_assoc, mul_inv_cancel₀ h2J.ne', one_mul, sq] at h'
      linarith
    exact le_of_mul_le_mul_right hmul hU_pos

/-- Concrete `J = 2` benchmark witness: `finiteHilbertCollocation 2 ≠ 1` and
`det (finiteHilbertCollocation 2) = 1 - π⁻² > 0`. -/
theorem finiteHilbertCollocation_two_ne_one_and_det :
    finiteHilbertCollocation 2 ≠ 1 ∧
      (finiteHilbertCollocation 2).det = ((1 - Real.pi⁻¹ ^ 2 : ℝ) : ℂ) ∧
      0 < 1 - Real.pi⁻¹ ^ 2 := by
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have h01 := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
    rw [finiteHilbertCollocation_apply_of_ne (by decide), Matrix.one_apply_ne (by decide)] at h01
    have hnum : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    have hden : (Real.pi : ℂ) * (((0 : Fin 2) : ℂ) - ((1 : Fin 2) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) ?_
      norm_num
    exact div_ne_zero hnum hden h01
  · rw [Matrix.det_fin_two, finiteHilbertCollocation_apply_self,
      finiteHilbertCollocation_apply_self,
      finiteHilbertCollocation_apply_of_ne (by decide : (0 : Fin 2) ≠ 1),
      finiteHilbertCollocation_apply_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    push_cast
    field_simp [hpi_ne]
    simp only [Complex.I_sq]
    ring
  · have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hinv_lt : Real.pi⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi_gt
    have hsq_lt : Real.pi⁻¹ ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr Real.pi_pos.le) two_ne_zero
    linarith

end Matrix

end
