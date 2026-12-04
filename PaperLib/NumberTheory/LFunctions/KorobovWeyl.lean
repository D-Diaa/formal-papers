module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.VinogradovMeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Units

/-!
# Korobov Bilinear Double Weyl Sum Bound and Reciprocal-Distance Estimates

Establishes the bilinear double Weyl sum inequality via the elementary Linnik–Karatsuba–Vinogradov
mean value theorem (`RiemannZeta.vinogradovCount_le`, `RiemannZeta.vinogradovCount_shift_le`),
together with the classical reciprocal-fractional-part bound against rational approximations and
its multi-coordinate product specialization.

## Main declarations

* `Real.minInvDist`, `Real.minInvDist_def`, `Real.minInvDist_nonneg`, `Real.minInvDist_le_left`,
  `Real.minInvDist_le_inv`: clamped reciprocal-distance kernel `min V (1 / (2 * Real.distInt α))`.
* `DirichletCharacter.norm_sum_exp_Icc_le`: geometric-sum bound
  `‖∑_{|v| ≤ V} e(α v)‖ ≤ Real.minInvDist (2 * V + 1) α`.
* `DirichletCharacter.bilinearWeylSum`, `DirichletCharacter.bilinearWeylSum_def`,
  `DirichletCharacter.bilinearWeylSum_zero_left`, `DirichletCharacter.bilinearWeylSum_zero_right`:
  bilinear double Weyl sum
  `∑ x < X, ∑ y < Y, exp (2 * π * I * ∑ j : Fin K, θ j * (x * y) ^ (j + 1))`.
* `DirichletCharacter.norm_bilinearWeylSum_pow_le`: Korobov bilinear double Weyl sum bound in
  terms of `RiemannZeta.vinogradovCount s K X`, `RiemannZeta.vinogradovCount s K Y`, and the
  product of reciprocal-distance sums.
* `DirichletCharacter.sum_minInvDist_le_of_rat_approx`: reciprocal-distance sum bound
  `∑_{|u| ≤ U} Real.minInvDist V (θ * u) ≤ (2 * U / q + 3) * (3 * V + 2 * q * (1 + log q))`
  for `|θ - a / q| ≤ 1 / (4 * q * V)`.
* `DirichletCharacter.norm_bilinearWeylSum_pow_le_of_good_set`: explicit saving bound from a subset
  `J ⊆ Fin K` of coordinates with simultaneous rational approximations and `r = C_r * K`.
-/

@[expose] public section

open Complex Real Finset
open scoped ComplexConjugate

namespace Real

/-! ### Section 1: Clamped Reciprocal-Distance Kernel and Geometric Sum Bound -/

/-- Clamped reciprocal-distance kernel $\min\bigl(V, (2\|\alpha\|)^{-1}\bigr)$, returning $V$
when $\|\alpha\| = \mathrm{distInt}(\alpha) = 0$. -/
noncomputable def minInvDist (V : ℝ) (α : ℝ) : ℝ :=
  if distInt α = 0 then V else min V (1 / (2 * distInt α))

/-- Definitional expansion of `Real.minInvDist`. -/
theorem minInvDist_def (V : ℝ) (α : ℝ) :
    minInvDist V α = if distInt α = 0 then V else min V (1 / (2 * distInt α)) :=
  rfl

/-- `Real.minInvDist V α` is nonnegative whenever `0 ≤ V`. -/
theorem minInvDist_nonneg {V : ℝ} (hV : 0 ≤ V) (α : ℝ) : 0 ≤ minInvDist V α := by
  unfold minInvDist
  split_ifs with h0
  · exact hV
  · exact le_min hV (by have := distInt_nonneg α; positivity)

/-- `Real.minInvDist V α` is bounded above by the trivial cap `V`. -/
theorem minInvDist_le_left {V : ℝ} (α : ℝ) : minInvDist V α ≤ V := by
  unfold minInvDist
  split_ifs with h0
  · exact le_rfl
  · exact min_le_left _ _

/-- When `Real.distInt α ≠ 0`, `Real.minInvDist V α ≤ 1 / (2 * Real.distInt α)`. -/
theorem minInvDist_le_inv {V : ℝ} {α : ℝ} (h0 : distInt α ≠ 0) :
    minInvDist V α ≤ 1 / (2 * distInt α) := by
  simp [minInvDist, h0]

end Real

namespace DirichletCharacter

/-- Elementary geometric-sum bound: for `V : ℕ` and `α : ℝ`,
`‖∑ v ∈ Finset.Icc (-V : ℤ) V, exp (2 * π * I * α * v)‖ ≤ minInvDist (2 * V + 1) α`. -/
theorem norm_sum_exp_Icc_le (V : ℕ) (α : ℝ) :
    ‖∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
        Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))‖ ≤
      minInvDist (2 * (V : ℝ) + 1) α := by
  rw [Real.minInvDist_def]
  have htriv :
      ‖∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
          Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))‖ ≤ 2 * (V : ℝ) + 1 := by
    calc _ ≤ ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
            ‖Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [show 2 * π * I * (α : ℂ) * (v : ℂ) = ((2 * π * α * (v : ℝ) : ℝ) : ℂ) * I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      _ = ((Finset.Icc (-(V : ℤ)) (V : ℤ)).card : ℝ) := by simp
      _ = 2 * (V : ℝ) + 1 := by
          rw [Int.card_Icc]
          have h1 : ((V : ℤ) + 1 - -(V : ℤ)).toNat = 2 * V + 1 := by omega
          rw [h1]; push_cast; ring
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hd_pos : 0 < distInt α := lt_of_le_of_ne (distInt_nonneg α) (Ne.symm h0)
    have hd_half : distInt α ≤ 1 / 2 := distInt_le_half α
    set z : ℂ := Complex.exp (2 * π * I * (α : ℂ))
    have hsum_eq :
        (∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
          Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))) * (z - 1) =
        Complex.exp (2 * π * I * (α : ℂ) * ((V + 1 : ℤ) : ℂ)) -
          Complex.exp (2 * π * I * (α : ℂ) * (-(V : ℤ) : ℂ)) := by
      rw [Finset.sum_mul]
      have hterm : ∀ v : ℤ,
          Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ)) * (z - 1) =
            Complex.exp (2 * π * I * (α : ℂ) * ((v + 1 : ℤ) : ℂ)) -
              Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ)) := fun v ↦ by
        dsimp only [z]
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      have hreidx :
          ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
              (Complex.exp (2 * π * I * (α : ℂ) * ((v + 1 : ℤ) : ℂ)) -
                Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))) =
          ∑ k ∈ Finset.range (2 * V + 1),
              (Complex.exp (2 * π * I * (α : ℂ) * ((-(V : ℤ) + (k + 1 : ℕ) : ℤ) : ℂ)) -
                Complex.exp (2 * π * I * (α : ℂ) * ((-(V : ℤ) + (k : ℕ) : ℤ) : ℂ))) := by
        refine Finset.sum_bij (fun v _ ↦ (v + (V : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro v hv; rcases Finset.mem_Icc.mp hv with ⟨h1, h2⟩; rw [Finset.mem_range]; omega
        · intro v₁ hv₁ v₂ hv₂ h
          rcases Finset.mem_Icc.mp hv₁ with ⟨h1, _⟩
          rcases Finset.mem_Icc.mp hv₂ with ⟨h2, _⟩
          omega
        · intro k hk
          refine ⟨-(V : ℤ) + (k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩
        · intro v hv
          rcases Finset.mem_Icc.mp hv with ⟨h1, _⟩
          have hv' : -(V : ℤ) + ((v + (V : ℤ)).toNat : ℤ) = v := by omega
          have hv'' : -(V : ℤ) + (((v + (V : ℤ)).toNat + 1 : ℕ) : ℤ) = v + 1 := by omega
          rw [hv', hv'']
      rw [hreidx, Finset.sum_range_sub (fun k : ℕ ↦
        Complex.exp (2 * π * I * (α : ℂ) * ((-(V : ℤ) + (k : ℕ) : ℤ) : ℂ)))]
      simp only [Nat.cast_zero, add_zero]
      have htop : (-(V : ℤ) + ((2 * V + 1 : ℕ) : ℤ)) = (V : ℤ) + 1 := by omega
      rw [htop]
      push_cast; rfl
    have hnorm_sub : 4 * distInt α ≤ ‖z - 1‖ := by
      set δ : ℝ := α - round α
      have hδ_abs : |δ| = distInt α := (Real.distInt_def α).symm
      have hδ_le : |δ| ≤ 1 / 2 := hδ_abs ▸ hd_half
      have hz_δ : z = Complex.exp (2 * π * I * (δ : ℂ)) := by
        dsimp only [z, δ]
        have h1 : 2 * π * I * (α : ℂ) =
            2 * π * I * ((α - round α : ℝ) : ℂ) + (round α : ℂ) * (2 * π * I) := by
          push_cast; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hnorm_eq : ‖z - 1‖ = 2 * |Real.sin (π * δ)| := by
        have he : Complex.exp (2 * π * I * (δ : ℂ)) =
            (Real.cos (2 * π * δ) : ℂ) + (Real.sin (2 * π * δ) : ℂ) * I := by
          rw [show 2 * π * I * (δ : ℂ) = ((2 * π * δ : ℝ) : ℂ) * I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hsq : ‖z - 1‖ ^ 2 = (2 * |Real.sin (π * δ)|) ^ 2 := by
          rw [hz_δ, he, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
            one_re, one_im, I_re, I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
          have hcos2 : Real.cos (2 * π * δ) = 1 - 2 * Real.sin (π * δ) ^ 2 := by
            have h := Real.cos_two_mul' (π * δ)
            rw [show 2 * (π * δ) = 2 * π * δ by ring] at h
            linarith [Real.sin_sq_add_cos_sq (π * δ)]
          have hsin2 : Real.sin (2 * π * δ) = 2 * Real.sin (π * δ) * Real.cos (π * δ) := by
            have h := Real.sin_two_mul (π * δ)
            rwa [show 2 * (π * δ) = 2 * π * δ by ring] at h
          have hsc := Real.sin_sq_add_cos_sq (π * δ)
          rw [hcos2, hsin2, mul_pow, sq_abs]
          nlinarith
        nlinarith [norm_nonneg (z - 1), abs_nonneg (Real.sin (π * δ))]
      rw [hnorm_eq]
      have hsin_ge : 2 * |δ| ≤ |Real.sin (π * δ)| := by
        have hpi_le : π * |δ| ≤ π / 2 := by nlinarith [Real.pi_pos]
        have h1 : 2 / π * (π * |δ|) ≤ Real.sin (π * |δ|) :=
          Real.mul_le_sin (by positivity) hpi_le
        have h2 : 2 / π * (π * |δ|) = 2 * |δ| := by field_simp [Real.pi_ne_zero]
        have h3 : Real.sin (π * |δ|) = |Real.sin (π * δ)| := by
          rcases le_or_gt 0 δ with h | h
          · rw [abs_of_nonneg h] at hpi_le ⊢
            exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by linarith [Real.pi_pos]))).symm
          · rw [abs_of_neg h] at hpi_le ⊢
            have hneg_nn : 0 ≤ -δ := by linarith
            have hsin_nn : 0 ≤ Real.sin (π * (-δ)) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
            rw [mul_neg, Real.sin_neg] at hsin_nn ⊢
            exact (abs_of_nonpos (by linarith)).symm
        linarith
      rw [← hδ_abs]; linarith
    have hnum_le :
        ‖Complex.exp (2 * π * I * (α : ℂ) * ((V + 1 : ℤ) : ℂ)) -
          Complex.exp (2 * π * I * (α : ℂ) * (-(V : ℤ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hn1 : ‖Complex.exp (2 * π * I * (α : ℂ) * ((V + 1 : ℤ) : ℂ))‖ = 1 := by
        rw [show 2 * π * I * (α : ℂ) * ((V + 1 : ℤ) : ℂ) =
          ((2 * π * α * ((V + 1 : ℤ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (2 * π * I * (α : ℂ) * (-(V : ℤ) : ℂ))‖ = 1 := by
        rw [show 2 * π * I * (α : ℂ) * (-(V : ℤ) : ℂ) =
          ((2 * π * α * (-(V : ℤ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      linarith
    have hmul_le : ‖∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
        Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))‖ * (4 * distInt α) ≤ 2 := by
      calc _ ≤ ‖∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
              Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))‖ * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg _)
        _ = ‖(∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
              Complex.exp (2 * π * I * (α : ℂ) * (v : ℂ))) * (z - 1)‖ := (norm_mul _ _).symm
        _ ≤ 2 := by rw [hsum_eq]; exact hnum_le
    rw [le_div_iff₀ (by positivity)]
    linarith

/-! ### Section 2: Korobov Bilinear Double Weyl Sum Bound -/

/-- Weighted Jensen / power-mean inequality for `n ≥ 1`:
`(∑ i ∈ s, w i * z i) ^ n ≤ (∑ i ∈ s, w i) ^ (n - 1) * ∑ i ∈ s, w i * z i ^ n`. -/
private lemma weighted_pow_sum_le {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i) {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ s, w i * z i) ^ n ≤ (∑ i ∈ s, w i) ^ (n - 1) * ∑ i ∈ s, w i * z i ^ n := by
  set W : ℝ := ∑ i ∈ s, w i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
  · have hwi0 : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
    have h1 : ∑ i ∈ s, w i * z i = 0 := Finset.sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_mul]
    rw [h1, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hW_nn _) (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi)
      (pow_nonneg (hz i hi) n))
  · have hmean := Real.pow_arith_mean_le_arith_mean_pow s (fun i ↦ w i / W) z
      (fun i hi ↦ div_nonneg (hw i hi) hWpos.le)
      (by rw [← Finset.sum_div, div_self hWpos.ne']) hz n
    have hL : (∑ i ∈ s, (w i / W) * z i) ^ n = (∑ i ∈ s, w i * z i) ^ n / W ^ n := by
      rw [← div_pow]; congr 1
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hR : ∑ i ∈ s, (w i / W) * z i ^ n = (∑ i ∈ s, w i * z i ^ n) / W := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hL, hR, div_le_div_iff₀ (pow_pos hWpos n) hWpos] at hmean
    have hW_eq : W ^ n = W ^ (n - 1) * W := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hW_eq] at hmean
    exact le_of_mul_le_mul_right (by linarith :
      (∑ i ∈ s, w i * z i) ^ n * W ≤ (W ^ (n - 1) * ∑ i ∈ s, w i * z i ^ n) * W) hWpos

/-- Bilinear double Weyl sum
`∑ x ∈ range X, ∑ y ∈ range Y, exp (2 * π * I * ∑ j : Fin K, θ j * (x * y) ^ (j + 1))`. -/
noncomputable def bilinearWeylSum (K X Y : ℕ) (θ : Fin K → ℝ) : ℂ :=
  ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
    Complex.exp (2 * π * I *
      ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))

/-- Definitional expansion of `DirichletCharacter.bilinearWeylSum`. -/
theorem bilinearWeylSum_def (K X Y : ℕ) (θ : Fin K → ℝ) :
    bilinearWeylSum K X Y θ =
      ∑ x ∈ Finset.range X, ∑ y ∈ Finset.range Y,
        Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) := rfl

/-- `bilinearWeylSum` vanishes when `X = 0`. -/
@[simp]
theorem bilinearWeylSum_zero_left (K Y : ℕ) (θ : Fin K → ℝ) :
    bilinearWeylSum K 0 Y θ = 0 := by simp [bilinearWeylSum]

/-- `bilinearWeylSum` vanishes when `Y = 0`. -/
@[simp]
theorem bilinearWeylSum_zero_right (K X : ℕ) (θ : Fin K → ℝ) :
    bilinearWeylSum K X 0 θ = 0 := by simp [bilinearWeylSum]

/-- Integer `s`-tuple box `{0, ..., Z - 1}^s` used in the Korobov power-sum expansion. -/
private def korobovTupleBox (s Z : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ : Fin s ↦ (Finset.range Z).image (Nat.cast : ℕ → ℤ)

/-- Power-sum vector `j ↦ ∑ i, (x i)^(j + 1)` on `s`-tuples. -/
private def korobovPowerSum {s K : ℕ} (x : Fin s → ℤ) (j : Fin K) : ℤ :=
  ∑ i : Fin s, (x i) ^ ((j : ℕ) + 1)

/-- Symmetric box `∏_{j < K} [-s Z^(j+1), s Z^(j+1)]` of power-sum differences. -/
private def korobovDiffBox (s K Z : ℕ) : Finset (Fin K → ℤ) :=
  Fintype.piFinset fun j : Fin K ↦
    Finset.Icc (-((s * Z ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * Z ^ ((j : ℕ) + 1) : ℕ) : ℤ)

/-- Representation count of `v : Fin K → ℤ` as a difference of `s`-fold power sums in `[0, Z)`. -/
private def korobovRepCount (s K Z : ℕ) (v : Fin K → ℤ) : ℕ :=
  ((korobovTupleBox s Z ×ˢ korobovTupleBox s Z).filter
    fun p ↦ ∀ j : Fin K, korobovPowerSum p.1 j - korobovPowerSum p.2 j = v j).card

/-- Single-variable Weyl sum `∑_{x < X} e(∑_j θ_j v_j x^(j + 1))` arising after Hölder in `x`. -/
private noncomputable def korobovInnerWeyl {K : ℕ} (X : ℕ) (θ : Fin K → ℝ) (v : Fin K → ℤ) : ℂ :=
  ∑ x ∈ Finset.range X,
    Complex.exp (2 * π * I * ((∑ j : Fin K, θ j * (v j : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ))

private lemma korobovPowerSum_sub_mem_Icc {s K Z : ℕ}
    {p : (Fin s → ℤ) × (Fin s → ℤ)}
    (hp : p ∈ korobovTupleBox s Z ×ˢ korobovTupleBox s Z) (j : Fin K) :
    korobovPowerSum p.1 j - korobovPowerSum p.2 j ∈
      Finset.Icc (-((s * Z ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * Z ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
  have hbd : ∀ z ∈ korobovTupleBox s Z,
      (0 : ℤ) ≤ korobovPowerSum z j ∧ korobovPowerSum z j ≤ ((s * Z ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    intro z hz
    have hterm : ∀ i : Fin s, (0 : ℤ) ≤ (z i) ^ ((j : ℕ) + 1) ∧
        (z i) ^ ((j : ℕ) + 1) ≤ ((Z ^ ((j : ℕ) + 1) : ℕ) : ℤ) := fun i ↦ by
      rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hz i) with ⟨n, hn, hzn⟩
      rw [← hzn]
      exact ⟨by positivity, by exact_mod_cast Nat.pow_le_pow_left (Finset.mem_range.mp hn).le _⟩
    exact ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1,
      (Finset.sum_le_sum fun i _ ↦ (hterm i).2).trans_eq (by simp)⟩
  have hb1 := hbd p.1 h1
  have hb2 := hbd p.2 h2
  exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩

/-- First Hölder step in `x` with exponent `2 * s`, expanding `|S_x|^(2s)` over `BY × BY` and
fibering by power-sum differences `v ∈ korobovDiffBox s K Y`. -/
private lemma norm_bilinearWeylSum_pow_two_mul_le {K X Y s : ℕ} (hs : 1 ≤ s) (θ : Fin K → ℝ) :
    ‖bilinearWeylSum K X Y θ‖ ^ (2 * s) ≤
      (X : ℝ) ^ (2 * s - 1) * ∑ v ∈ korobovDiffBox s K Y,
        (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖ := by
  classical
  have hpow_le : ‖bilinearWeylSum K X Y θ‖ ^ (2 * s) ≤
      (X : ℝ) ^ (2 * s - 1) *
        ∑ x ∈ Finset.range X,
          ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
            ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^ (2 * s) := by
    have h1 : ‖bilinearWeylSum K X Y θ‖ ≤ ∑ x ∈ Finset.range X,
        ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ :=
      norm_sum_le _ _
    have h2 := pow_sum_le_card_mul_sum_pow (s := Finset.range X)
      (f := fun x ↦ ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖)
      (fun _ _ ↦ norm_nonneg _) (2 * s - 1)
    rw [Nat.sub_add_cancel (by omega), Finset.card_range] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * s)).trans h2
  have hinner_eq : ∀ x : ℕ,
      ((‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^
            (2 * s) : ℝ) : ℂ) =
        ∑ p ∈ korobovTupleBox s Y ×ˢ korobovTupleBox s Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) *
            (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) := by
    intro x
    set Sx : ℂ := ∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
      ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))
    have hpow_s : Sx ^ s = ∑ y ∈ korobovTupleBox s Y, Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ j * (korobovPowerSum y j : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) := by
      have hSx : Sx = ∑ y ∈ (Finset.range Y).image (Nat.cast : ℕ → ℤ),
          Complex.exp (2 * π * I *
            ((∑ j : Fin K,
              θ j * (y : ℝ) ^ ((j : ℕ) + 1) * (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        congr 3; refine Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Int.cast_natCast]; ring
      rw [hSx, korobovTupleBox, Finset.sum_pow']
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Complex.exp_sum]; congr 1
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]; congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [korobovPowerSum, Int.cast_sum, Int.cast_pow, Finset.mul_sum, Finset.sum_mul]
    have hconj : conj (Sx ^ s) = ∑ y ∈ korobovTupleBox s Y, Complex.exp (-(2 * π * I *
        ((∑ j : Fin K, θ j * (korobovPowerSum y j : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ))) := by
      rw [hpow_s, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    have hnorm : ((‖Sx‖ ^ (2 * s) : ℝ) : ℂ) = Sx ^ s * conj (Sx ^ s) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
        show s * 2 = 2 * s by ring, Complex.ofReal_pow]
    rw [hnorm, hconj, hpow_s, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    rw [← sub_eq_add_neg, ← mul_sub, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hsum_x_eq :
      ((∑ x ∈ Finset.range X,
          ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
            ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^
              (2 * s) : ℝ) : ℂ) =
      ∑ v ∈ korobovDiffBox s K Y, (korobovRepCount s K Y v : ℂ) * korobovInnerWeyl X θ v := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun x _ ↦ hinner_eq x, Finset.sum_comm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := korobovTupleBox s Y ×ˢ korobovTupleBox s Y) (t := korobovDiffBox s K Y)
      (g := fun p : (Fin s → ℤ) × (Fin s → ℤ) ↦ fun j : Fin K ↦
        korobovPowerSum p.1 j - korobovPowerSum p.2 j)
      (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ korobovPowerSum_sub_mem_Icc hp j)
      (fun p ↦ ∑ x ∈ Finset.range X, Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ j * ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) *
          (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : ∀ p ∈ (korobovTupleBox s Y ×ˢ korobovTupleBox s Y).filter
        (fun p ↦ (fun j : Fin K ↦ korobovPowerSum p.1 j - korobovPowerSum p.2 j) = v),
        (∑ x ∈ Finset.range X, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) *
            (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ))) = korobovInnerWeyl X θ v := by
      intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 3; refine Finset.sum_congr rfl fun j _ ↦ by rw [congrFun heq j]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast; unfold korobovRepCount; congr 1; ext p
    simp only [Finset.mem_filter, funext_iff]
  have hnn : 0 ≤ ∑ x ∈ Finset.range X,
      ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^ (2 * s) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_x_le :
      ∑ x ∈ Finset.range X,
        ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^ (2 * s) ≤
      ∑ v ∈ korobovDiffBox s K Y, (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖ := by
    calc _ = ‖((∑ x ∈ Finset.range X,
            ‖∑ y ∈ Finset.range Y, Complex.exp (2 * π * I *
              ((∑ j : Fin K, θ j * ((x : ℝ) * (y : ℝ)) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^
                (2 * s) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ v ∈ korobovDiffBox s K Y,
            (korobovRepCount s K Y v : ℂ) * korobovInnerWeyl X θ v‖ := by rw [hsum_x_eq]
      _ ≤ ∑ v ∈ korobovDiffBox s K Y,
            ‖(korobovRepCount s K Y v : ℂ) * korobovInnerWeyl X θ v‖ := norm_sum_le _ _
      _ = ∑ v ∈ korobovDiffBox s K Y,
            (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖ :=
          Finset.sum_congr rfl fun v _ ↦ by rw [norm_mul, Complex.norm_natCast]
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hsum_x_le (by positivity))

/-- Expansion and geometric-sum bound for `∑_{v ∈ korobovDiffBox s K Y} ‖W(v)‖^(2s)`. -/
private lemma sum_korobovInnerWeyl_pow_le (K X Y s : ℕ) (θ : Fin K → ℝ) :
    ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) ≤
      (RiemannZeta.vinogradovCount s K X : ℝ) *
        ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) := by
  classical
  have hW_exp : ∀ v : Fin K → ℤ,
      ((‖korobovInnerWeyl X θ v‖ ^ (2 * s) : ℝ) : ℂ) =
        ∑ p ∈ korobovTupleBox s X ×ˢ korobovTupleBox s X, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * (v j : ℝ) *
            ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) : ℝ) : ℂ)) := by
    intro v
    have hpow_s : (korobovInnerWeyl X θ v) ^ s = ∑ x ∈ korobovTupleBox s X,
        Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * (v j : ℝ) * (korobovPowerSum x j : ℝ) : ℝ) : ℂ)) := by
      have hWv : korobovInnerWeyl X θ v = ∑ x ∈ (Finset.range X).image (Nat.cast : ℕ → ℤ),
          Complex.exp (2 * π * I *
            ((∑ j : Fin K, θ j * (v j : ℝ) * (x : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ)) := by
        rw [korobovInnerWeyl, Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]
        refine Finset.sum_congr rfl fun x _ ↦ by simp
      rw [hWv, korobovTupleBox, Finset.sum_pow']
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.exp_sum]; congr 1
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]; congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [korobovPowerSum, Int.cast_sum, Int.cast_pow, Finset.mul_sum]
    have hconj : conj ((korobovInnerWeyl X θ v) ^ s) = ∑ x ∈ korobovTupleBox s X,
        Complex.exp (-(2 * π * I *
          ((∑ j : Fin K, θ j * (v j : ℝ) * (korobovPowerSum x j : ℝ) : ℝ) : ℂ))) := by
      rw [hpow_s, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    have hnorm : ((‖korobovInnerWeyl X θ v‖ ^ (2 * s) : ℝ) : ℂ) =
        (korobovInnerWeyl X θ v) ^ s * conj ((korobovInnerWeyl X θ v) ^ s) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
        show s * 2 = 2 * s by ring, Complex.ofReal_pow]
    rw [hnorm, hconj, hpow_s, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [← Complex.exp_add]; congr 1
    rw [← sub_eq_add_neg, ← mul_sub, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hsum_v_eq :
      ((∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ u ∈ korobovDiffBox s K X, (korobovRepCount s K X u : ℂ) *
        ∏ j : Fin K, ∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ)) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun v _ ↦ hW_exp v, Finset.sum_comm]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := korobovTupleBox s X ×ˢ korobovTupleBox s X) (t := korobovDiffBox s K X)
      (g := fun p : (Fin s → ℤ) × (Fin s → ℤ) ↦ fun j : Fin K ↦
        korobovPowerSum p.1 j - korobovPowerSum p.2 j)
      (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ korobovPowerSum_sub_mem_Icc hp j)
      (fun p ↦ ∑ v ∈ korobovDiffBox s K Y, Complex.exp (2 * π * I *
        ((∑ j : Fin K, θ j * (v j : ℝ) *
          ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) : ℝ) : ℂ)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod_v :
        ∑ v ∈ korobovDiffBox s K Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * (v j : ℝ) * (u j : ℝ) : ℝ) : ℂ)) =
        ∏ j : Fin K, ∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ)) := by
      rw [korobovDiffBox, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Complex.exp_sum]; congr 1
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hconst : ∀ p ∈ (korobovTupleBox s X ×ˢ korobovTupleBox s X).filter
        (fun p ↦ (fun j : Fin K ↦ korobovPowerSum p.1 j - korobovPowerSum p.2 j) = u),
        (∑ v ∈ korobovDiffBox s K Y, Complex.exp (2 * π * I *
          ((∑ j : Fin K, θ j * (v j : ℝ) *
            ((korobovPowerSum p.1 j - korobovPowerSum p.2 j : ℤ) : ℝ) : ℝ) : ℂ))) =
        ∏ j : Fin K, ∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ)) := by
      intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [← hprod_v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 3; refine Finset.sum_congr rfl fun j _ ↦ by rw [congrFun heq j]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast; unfold korobovRepCount; congr 1; ext p
    simp only [Finset.mem_filter, funext_iff]
  have hrX_le : ∀ u : Fin K → ℤ,
      (korobovRepCount s K X u : ℝ) ≤ (RiemannZeta.vinogradovCount s K X : ℝ) := fun u ↦ by
    exact_mod_cast (show korobovRepCount s K X u ≤ RiemannZeta.vinogradovCount s K X by
      convert RiemannZeta.vinogradovCount_shift_le s K X u using 1
      unfold korobovRepCount korobovTupleBox korobovPowerSum
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
  have hnn : 0 ≤ ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  calc ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s)
      = ‖((∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖∑ u ∈ korobovDiffBox s K X, (korobovRepCount s K X u : ℂ) *
          ∏ j : Fin K, ∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
              ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ))‖ := by
          rw [hsum_v_eq]
    _ ≤ ∑ u ∈ korobovDiffBox s K X, (korobovRepCount s K X u : ℝ) *
          ∏ j : Fin K, ‖∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
              ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ))‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
          rw [norm_mul, Complex.norm_natCast, norm_prod]
    _ ≤ ∑ u ∈ korobovDiffBox s K X, (RiemannZeta.vinogradovCount s K X : ℝ) *
          ∏ j : Fin K, minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1)
            (θ j * (u j : ℝ)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          have hprod_u :
              ∏ j : Fin K, ‖∑ v ∈ Finset.Icc (-((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ))
                  ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℤ),
                Complex.exp (2 * π * I * ((θ j * (u j : ℝ) : ℝ) : ℂ) * (v : ℂ))‖ ≤
              ∏ j : Fin K, minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1)
                (θ j * (u j : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦
              norm_sum_exp_Icc_le (s * Y ^ ((j : ℕ) + 1)) (θ j * (u j : ℝ))
          exact mul_le_mul (hrX_le u) hprod_u
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
    _ = (RiemannZeta.vinogradovCount s K X : ℝ) *
          ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
              ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) := by
          rw [← Finset.mul_sum, korobovDiffBox, Finset.prod_univ_sum]

/-- **Korobov bilinear Weyl sum inequality**: for `s ≥ 1` and `θ : Fin K → ℝ`,
`‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2)` is bounded by
`(X * Y) ^ (4 * s ^ 2 - 2 * s) * J_{s,K}(X) * J_{s,K}(Y)` times
`∏ j : Fin K, ∑_{|u| ≤ s X^(j+1)} minInvDist (2 * s * Y^(j+1) + 1) (θ j * u)`. -/
theorem norm_bilinearWeylSum_pow_le {K X Y s : ℕ} (hs : 1 ≤ s) (θ : Fin K → ℝ) :
    ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2) ≤
      ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) *
        (RiemannZeta.vinogradovCount s K X : ℝ) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
        ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
            ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
          minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) := by
  classical
  have hstep1 := norm_bilinearWeylSum_pow_two_mul_le (K := K) (X := X) (Y := Y) hs θ
  have hsum_rY : ∑ v ∈ korobovDiffBox s K Y, (korobovRepCount s K Y v : ℝ) =
      (Y : ℝ) ^ (2 * s) := by
    have hnat : ∑ v ∈ korobovDiffBox s K Y, korobovRepCount s K Y v =
        (korobovTupleBox s Y ×ˢ korobovTupleBox s Y).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := korobovTupleBox s Y ×ˢ korobovTupleBox s Y) (t := korobovDiffBox s K Y)
        (f := fun p : (Fin s → ℤ) × (Fin s → ℤ) ↦ fun j : Fin K ↦
          korobovPowerSum p.1 j - korobovPowerSum p.2 j)
        (fun p hp ↦ Fintype.mem_piFinset.mpr fun j ↦ korobovPowerSum_sub_mem_Icc hp j)
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      unfold korobovRepCount; congr 1; ext p; simp only [Finset.mem_filter, funext_iff]
    have hcard : (korobovTupleBox s Y ×ˢ korobovTupleBox s Y).card = Y ^ (2 * s) := by
      rw [korobovTupleBox, Finset.card_product, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range,
        ← pow_add, two_mul]
    exact_mod_cast hnat.trans hcard
  have hrY_le : ∀ v : Fin K → ℤ, korobovRepCount s K Y v ≤ RiemannZeta.vinogradovCount s K Y :=
    fun v ↦ by
      convert RiemannZeta.vinogradovCount_shift_le s K Y v using 1
      unfold korobovRepCount korobovTupleBox korobovPowerSum
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hstep2 :
      (∑ v ∈ korobovDiffBox s K Y,
          (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖) ^ (2 * s) ≤
        ((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
          ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) := by
    have hholder := weighted_pow_sum_le (korobovDiffBox s K Y)
      (fun v ↦ (korobovRepCount s K Y v : ℝ)) (fun v ↦ ‖korobovInnerWeyl X θ v‖)
      (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ norm_nonneg _) (by omega : 1 ≤ 2 * s)
    rw [hsum_rY] at hholder
    calc _ ≤ ((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ∑ v ∈ korobovDiffBox s K Y,
              (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖ ^ (2 * s) := hholder
      _ ≤ ((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) *
            ∑ v ∈ korobovDiffBox s K Y,
              (RiemannZeta.vinogradovCount s K Y : ℝ) * ‖korobovInnerWeyl X θ v‖ ^ (2 * s) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hrY_le v)) (by positivity)
      _ = ((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
            ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s) := by
          rw [← Finset.mul_sum, mul_assoc]
  have hstep3 := sum_korobovInnerWeyl_pow_le K X Y s θ
  have hexp_eq : (2 * s - 1) * (2 * s) = 4 * s ^ 2 - 2 * s := by
    have h1 : 2 * s ≤ 4 * s ^ 2 := by nlinarith
    have h2 : (2 * s - 1) * (2 * s) + 2 * s = 4 * s ^ 2 := by
      have := Nat.sub_add_cancel (show 1 ≤ 2 * s by omega)
      nlinarith
    omega
  have hXY_eq : ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) * ((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) =
      ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) := by
    rw [← pow_mul, ← pow_mul, mul_comm (2 * s) (2 * s - 1), hexp_eq, mul_pow]
  calc ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2)
      = (‖bilinearWeylSum K X Y θ‖ ^ (2 * s)) ^ (2 * s) := by
          rw [← pow_mul]; congr 1; ring
    _ ≤ ((X : ℝ) ^ (2 * s - 1) * ∑ v ∈ korobovDiffBox s K Y,
          (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖) ^ (2 * s) :=
          pow_le_pow_left₀ (by positivity) hstep1 (2 * s)
    _ = ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (∑ v ∈ korobovDiffBox s K Y,
            (korobovRepCount s K Y v : ℝ) * ‖korobovInnerWeyl X θ v‖) ^ (2 * s) :=
          mul_pow _ _ _
    _ ≤ ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
            ∑ v ∈ korobovDiffBox s K Y, ‖korobovInnerWeyl X θ v‖ ^ (2 * s)) := by gcongr
    _ ≤ ((X : ℝ) ^ (2 * s - 1)) ^ (2 * s) *
          (((Y : ℝ) ^ (2 * s)) ^ (2 * s - 1) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
            ((RiemannZeta.vinogradovCount s K X : ℝ) *
              ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
                  ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
                minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)))) := by
          gcongr
    _ = ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) *
          (RiemannZeta.vinogradovCount s K X : ℝ) * (RiemannZeta.vinogradovCount s K Y : ℝ) *
          ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
              ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) := by
          rw [← hXY_eq]; ring

/-! ### Section 3: Reciprocal-Distance Sum Bound against Rational Approximations -/

/-- Trivial bound for the reciprocal-distance sum:
`∑ u ∈ Icc (-U) U, minInvDist V (θ * u) ≤ (2 * U + 1) * V`. -/
theorem sum_minInvDist_le_triv (U : ℕ) (V : ℝ) (θ : ℝ) :
    ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), minInvDist V (θ * (u : ℝ)) ≤
      (2 * (U : ℝ) + 1) * V := by
  calc _ ≤ ∑ _u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), V :=
        Finset.sum_le_sum fun _ _ ↦ minInvDist_le_left _
    _ = ((Finset.Icc (-(U : ℤ)) (U : ℤ)).card : ℝ) * V := by simp
    _ = (2 * (U : ℝ) + 1) * V := by
        rw [Int.card_Icc]
        have h1 : ((U : ℤ) + 1 - -(U : ℤ)).toNat = 2 * U + 1 := by omega
        rw [h1]; push_cast; ring

/-- Harmonic-number bound `∑_{m=1}^n 1 / m ≤ 1 + log (max n 1)`. -/
private lemma sum_Icc_one_div_le_one_add_log (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (max (n : ℝ) 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · simp
    · have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hm2 : (1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
      rw [max_eq_left hm1] at ih; rw [max_eq_left hm2]
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
        have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        rw [← Real.log_div hpos.ne' hpos1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hpos1)
        refine (le_of_eq ?_).trans h1; push_cast; field_simp; ring
      linarith

/-- Sum of the clamped residue bound over `c ∈ Finset.range q`. -/
private lemma sum_range_ite_min_le {q : ℕ} {V : ℝ} (hq : 1 ≤ q) (hV : 0 ≤ V) :
    ∑ c ∈ Finset.range q,
        (if min c (q - c) ≤ 1 then V else (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) ≤
      3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S₁ := (Finset.range q).filter fun c ↦ min c (q - c) ≤ 1
  let S₂ := (Finset.range q).filter fun c ↦ ¬ (min c (q - c) ≤ 1)
  have hsplit :
      ∑ c ∈ Finset.range q,
          (if min c (q - c) ≤ 1 then V else (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) =
        (∑ _c ∈ S₁, V) + ∑ c ∈ S₂, (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) := by
    rw [Finset.sum_ite]
  rw [hsplit]
  have hS₁_card : S₁.card ≤ 3 := by
    have hsub : S₁ ⊆ ({0, 1, q - 1} : Finset ℕ) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcr, hmin⟩
      have hcq : c < q := Finset.mem_range.mp hcr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (by
      calc ({0, 1, q - 1} : Finset ℕ).card ≤ ({1, q - 1} : Finset ℕ).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({q - 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have hpart1 : ∑ _c ∈ S₁, V ≤ 3 * V := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS₁_card) hV
  let S₂L := S₂.filter fun c ↦ c ≤ q / 2
  let S₂R := S₂.filter fun c ↦ ¬ (c ≤ q / 2)
  have hS₂_eq : ∑ c ∈ S₂, (q : ℝ) / ((min c (q - c) : ℕ) : ℝ) =
      (∑ c ∈ S₂L, (q : ℝ) / (c : ℝ)) + ∑ c ∈ S₂R, (q : ℝ) / ((q - c : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun c ↦ c ≤ q / 2)]
    congr 1
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have h1 : c ≤ q / 2 := (Finset.mem_filter.mp hc).2
      rw [min_eq_left (by omega)]
    · refine Finset.sum_congr rfl fun c hc ↦ ?_
      have h1 : ¬ (c ≤ q / 2) := (Finset.mem_filter.mp hc).2
      rw [min_eq_right (by omega)]
  have hS₂L_le : ∑ c ∈ S₂L, (q : ℝ) / (c : ℝ) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hsub : S₂L ⊆ Finset.Icc 1 q := fun c hc ↦ by
      have hcS₂ := (Finset.mem_filter.mp hc).1
      have hcr := (Finset.mem_filter.mp hcS₂).1
      have hmin := (Finset.mem_filter.mp hcS₂).2
      have hcq : c < q := Finset.mem_range.mp hcr
      exact Finset.mem_Icc.mpr ⟨by omega, hcq.le⟩
    calc ∑ c ∈ S₂L, (q : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ Finset.Icc 1 q, (q : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (q : ℝ) * ∑ c ∈ Finset.Icc 1 q, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ (q : ℝ) * (1 + Real.log (max (q : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_one_add_log q) hq_pos.le
      _ = (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          rw [max_eq_left (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
  have hS₂R_le : ∑ c ∈ S₂R, (q : ℝ) / ((q - c : ℕ) : ℝ) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hinj : Set.InjOn (fun c : ℕ ↦ q - c) (S₂R : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ h
      have h1 : c₁ < q := Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hc₁).1).1
      have h2 : c₂ < q := Finset.mem_range.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hc₂).1).1
      dsimp only at h; omega
    have hsub : S₂R.image (fun c ↦ q - c) ⊆ Finset.Icc 1 q := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
      have hcS₂ := (Finset.mem_filter.mp hc).1
      have hcr := (Finset.mem_filter.mp hcS₂).1
      have hmin := (Finset.mem_filter.mp hcS₂).2
      have hcq : c < q := Finset.mem_range.mp hcr
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le q c⟩
    calc ∑ c ∈ S₂R, (q : ℝ) / ((q - c : ℕ) : ℝ)
        = ∑ m ∈ S₂R.image (fun c ↦ q - c), (q : ℝ) / (m : ℝ) :=
          (Finset.sum_image (f := fun m : ℕ ↦ (q : ℝ) / (m : ℝ)) hinj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 q, (q : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (q : ℝ) * ∑ m ∈ Finset.Icc 1 q, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ (q : ℝ) * (1 + Real.log (max (q : ℝ) 1)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_div_le_one_add_log q) hq_pos.le
      _ = (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          rw [max_eq_left (by exact_mod_cast hq : (1 : ℝ) ≤ q)]
  linarith

/-- Single-block bound of length `q` for the reciprocal-distance sum under a rational approximation
`|θ - a / q| ≤ 1 / (4 * q * V)`. -/
private lemma sum_range_minInvDist_shift_le {q : ℕ} {a : ℤ} {θ V : ℝ}
    (hq : 1 ≤ q) (hV : 1 ≤ V) (hcop : Int.gcd a (q : ℤ) = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (4 * (q : ℝ) * V)) (k : ℤ) :
    ∑ r ∈ Finset.range q, minInvDist V (θ * ((k + (r : ℤ) : ℤ) : ℝ)) ≤
      3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have : NeZero q := ⟨by omega⟩
  have ha_unit : IsUnit (a : ZMod q) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact hcop
  set β : ℝ := θ * (k : ℝ) - (a : ℝ) * (k : ℝ) / (q : ℝ)
  set b₀ : ℤ := round ((q : ℝ) * β)
  have hb₀ : |(q : ℝ) * β - (b₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
  set ψ : ℕ → ℕ := fun r ↦ ((((a * (k + (r : ℤ)) + b₀ : ℤ) : ZMod q))).val
  have hψ_lt : ∀ r ∈ Finset.range q, ψ r ∈ Finset.range q := fun r _ ↦
    Finset.mem_range.mpr (ZMod.val_lt _)
  have hψ_inj : Set.InjOn ψ (Finset.range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 : (((a * (k + (r₁ : ℤ)) + b₀ : ℤ) : ZMod q)) =
        (((a * (k + (r₂ : ℤ)) + b₀ : ℤ) : ZMod q)) := by
      rw [← ZMod.natCast_zmod_val ((a * (k + (r₁ : ℤ)) + b₀ : ℤ) : ZMod q),
        ← ZMod.natCast_zmod_val ((a * (k + (r₂ : ℤ)) + b₀ : ℤ) : ZMod q)]
      exact congrArg (Nat.cast : ℕ → ZMod q) heq
    push_cast at h1
    have h4 : (r₁ : ZMod q) = (r₂ : ZMod q) :=
      add_left_cancel (ha_unit.mul_left_cancel (add_right_cancel h1))
    have hv := congrArg ZMod.val h4
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at hv
  have hterm_bd : ∀ r ∈ Finset.range q,
      minInvDist V (θ * ((k + (r : ℤ) : ℤ) : ℝ)) ≤
        if min (ψ r) (q - ψ r) ≤ 1 then V else (q : ℝ) / ((min (ψ r) (q - ψ r) : ℕ) : ℝ) := by
    intro r hr
    have hrq : r < q := Finset.mem_range.mp hr
    split_ifs with hm1
    · exact minInvDist_le_left _
    · push Not at hm1
      set c : ℕ := ψ r
      set m : ℕ := min c (q - c)
      have hm2 : 2 ≤ m := hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      by_cases hqV : (q : ℝ) / (m : ℝ) ≥ V
      · exact (minInvDist_le_left _).trans hqV
      · push Not at hqV
        have hmod_int : ∃ t : ℤ, (a * (k + (r : ℤ)) + b₀) = (c : ℤ) + (q : ℤ) * t := by
          have hz : (((a * (k + (r : ℤ)) + b₀ - (c : ℤ) : ℤ) : ZMod q)) = 0 := by
            rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
          rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz with ⟨t, ht⟩
          exact ⟨t, by linarith⟩
        rcases hmod_int with ⟨t, ht⟩
        have hdecomp : θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ) - (c : ℝ) / (q : ℝ) =
            ((q : ℝ) * β - (b₀ : ℝ)) / (q : ℝ) + (θ - (a : ℝ) / (q : ℝ)) * (r : ℝ) := by
          have ht_r : (a : ℝ) * ((k : ℝ) + (r : ℝ)) + (b₀ : ℝ) =
              (c : ℝ) + (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
          dsimp only [β]; push_cast; field_simp [hq_pos.ne']; linarith
        have herr1 : |((q : ℝ) * β - (b₀ : ℝ)) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_div, abs_of_pos hq_pos, div_le_div_iff₀ hq_pos (by positivity)]; nlinarith
        have herr2 : |(θ - (a : ℝ) / (q : ℝ)) * (r : ℝ)| ≤ (m : ℝ) / (4 * (q : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
          have hr_le : (r : ℝ) ≤ q := by exact_mod_cast hrq.le
          have h1 : 1 / (4 * V) ≤ (m : ℝ) / (4 * (q : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := (div_lt_iff₀ hm_pos).mp hqV; linarith
          calc |θ - (a : ℝ) / (q : ℝ)| * (r : ℝ)
              ≤ (1 / (4 * (q : ℝ) * V)) * (q : ℝ) := by gcongr
            _ = 1 / (4 * V) := by field_simp [hq_pos.ne']
            _ ≤ (m : ℝ) / (4 * (q : ℝ)) := h1
        have herr : |θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ) - (c : ℝ) / (q : ℝ)| ≤
            1 / (2 * (q : ℝ)) + (m : ℝ) / (4 * (q : ℝ)) := by
          rw [hdecomp]; exact (abs_add_le _ _).trans (add_le_add herr1 herr2)
        have hdist_c : (m : ℝ) / (q : ℝ) ≤ distInt ((c : ℝ) / (q : ℝ)) := by
          rw [Real.distInt_def]
          set z : ℤ := round ((c : ℝ) / (q : ℝ))
          have hc_lt : c < q := ZMod.val_lt _
          by_cases hz0 : z ≤ 0
          · have hz_le : (z : ℝ) ≤ 0 := by exact_mod_cast hz0
            have h1 : (m : ℝ) / (q : ℝ) ≤ (c : ℝ) / (q : ℝ) := by
              gcongr; exact_mod_cast min_le_left c (q - c)
            have h2 : (c : ℝ) / (q : ℝ) ≤ (c : ℝ) / (q : ℝ) - (z : ℝ) := by linarith
            exact h1.trans (h2.trans (le_abs_self _))
          · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
            have h1 : (m : ℝ) / (q : ℝ) ≤ ((q - c : ℕ) : ℝ) / (q : ℝ) := by
              gcongr; exact_mod_cast min_le_right c (q - c)
            have h2 : ((q - c : ℕ) : ℝ) / (q : ℝ) = 1 - (c : ℝ) / (q : ℝ) := by
              rw [Nat.cast_sub hc_lt.le]; field_simp [hq_pos.ne']
            have h3 : 1 - (c : ℝ) / (q : ℝ) ≤ (z : ℝ) - (c : ℝ) / (q : ℝ) := by linarith
            rw [abs_sub_comm]
            exact h1.trans (h2.le.trans (h3.trans (le_abs_self _)))
        have hdist_ge : (m : ℝ) / (2 * (q : ℝ)) ≤ distInt (θ * ((k + (r : ℤ) : ℤ) : ℝ)) := by
          have htri : distInt ((c : ℝ) / (q : ℝ)) ≤
              distInt (θ * ((k + (r : ℤ) : ℤ) : ℝ)) +
                (1 / (2 * (q : ℝ)) + (m : ℝ) / (4 * (q : ℝ))) := by
            have h1 : distInt ((c : ℝ) / (q : ℝ)) ≤
                distInt ((c : ℝ) / (q : ℝ) - (θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ))) +
                  distInt (θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ)) := by
              simpa only [sub_zero] using
                Real.distInt_sub_le ((c : ℝ) / (q : ℝ)) (θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ)) 0
            have h2 : distInt ((c : ℝ) / (q : ℝ) - (θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ))) ≤
                |θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ) - (c : ℝ) / (q : ℝ)| := by
              rw [Real.distInt_sub_comm]
              simpa only [Int.cast_zero, sub_zero] using
                Real.distInt_le_abs_sub_int
                  (θ * ((k + (r : ℤ) : ℤ) : ℝ) - (t : ℝ) - (c : ℝ) / (q : ℝ)) 0
            rw [Real.distInt_sub_intCast] at h1
            linarith
          have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          have hsub : (m : ℝ) / (2 * (q : ℝ)) + (1 / (2 * (q : ℝ)) + (m : ℝ) / (4 * (q : ℝ))) ≤
              (m : ℝ) / (q : ℝ) := by
            have hcomb : (m : ℝ) / (2 * (q : ℝ)) + (1 / (2 * (q : ℝ)) + (m : ℝ) / (4 * (q : ℝ))) =
                (3 * (m : ℝ) + 2) / (4 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
            rw [hcomb, div_le_div_iff₀ (by positivity) hq_pos]; nlinarith
          linarith
        have hd_pos : 0 < distInt (θ * ((k + (r : ℤ) : ℤ) : ℝ)) :=
          lt_of_lt_of_le (by positivity) hdist_ge
        refine (minInvDist_le_inv hd_pos.ne').trans ?_
        rw [div_le_div_iff₀ (by positivity) hm_pos]
        have hmul : (m : ℝ) / (q : ℝ) ≤ 2 * distInt (θ * ((k + (r : ℤ) : ℤ) : ℝ)) := by
          have : 2 * ((m : ℝ) / (2 * (q : ℝ))) = (m : ℝ) / (q : ℝ) := by field_simp [hq_pos.ne']
          linarith
        have hmul' := mul_le_mul_of_nonneg_left hmul hq_pos.le
        rw [mul_div_cancel₀ _ hq_pos.ne'] at hmul'; linarith
  have him_eq : (Finset.range q).image ψ = Finset.range q :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hψ_lt)
      (by rw [Finset.card_image_of_injOn hψ_inj])
  calc ∑ r ∈ Finset.range q, minInvDist V (θ * ((k + (r : ℤ) : ℤ) : ℝ))
      ≤ ∑ r ∈ Finset.range q,
          (if min (ψ r) (q - ψ r) ≤ 1 then V else (q : ℝ) / ((min (ψ r) (q - ψ r) : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm_bd
    _ = ∑ c ∈ (Finset.range q).image ψ,
          (if min c (q - c) ≤ 1 then V else (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) :=
        (Finset.sum_image (f := fun c : ℕ ↦
          if min c (q - c) ≤ 1 then V else (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) hψ_inj).symm
    _ = ∑ c ∈ Finset.range q,
          (if min c (q - c) ≤ 1 then V else (q : ℝ) / ((min c (q - c) : ℕ) : ℝ)) := by
        rw [him_eq]
    _ ≤ 3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := sum_range_ite_min_le hq (by linarith)

/-- **Reciprocal-distance sum bound against a rational approximation**:
if `|θ - a / q| ≤ 1 / (4 * q * V)` with `q ≥ 1`, `Int.gcd a q = 1`, and `V ≥ 1`, then
`∑ u ∈ Icc (-U : ℤ) U, minInvDist V (θ * u) ≤ (2 * U / q + 3) * (3 * V + 2 * q * (1 + log q))`.
-/
theorem sum_minInvDist_le_of_rat_approx {U q : ℕ} {a : ℤ} {θ V : ℝ}
    (hq : 1 ≤ q) (hV : 1 ≤ V) (hcop : Int.gcd a (q : ℤ) = 1)
    (happrox : |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / (4 * (q : ℝ) * V)) :
    ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), minInvDist V (θ * (u : ℝ)) ≤
      (2 * ((U : ℝ) / (q : ℝ)) + 3) * (3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
  set M : ℕ := (2 * U) / q + 1
  let block : ℕ → Finset ℤ := fun b ↦
    (Finset.range q).image fun r : ℕ ↦ -(U : ℤ) + (b : ℤ) * (q : ℤ) + (r : ℤ)
  have hcover : Finset.Icc (-(U : ℤ)) (U : ℤ) ⊆ (Finset.range M).biUnion block := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, hu2⟩
    set t : ℕ := (u + (U : ℤ)).toNat
    have ht_le : t ≤ 2 * U := by omega
    have hb_lt : t / q < M := by
      dsimp only [M]; exact Nat.lt_succ_of_le (Nat.div_le_div_right ht_le)
    refine Finset.mem_biUnion.mpr ⟨t / q, Finset.mem_range.mpr hb_lt,
      Finset.mem_image.mpr ⟨t % q, Finset.mem_range.mpr (Nat.mod_lt t hq), ?_⟩⟩
    have hdiv := Nat.div_add_mod t q
    have hdiv_z : ((t / q : ℕ) : ℤ) * (q : ℤ) + ((t % q : ℕ) : ℤ) = (t : ℤ) := by
      have : t / q * q + t % q = t := by linarith
      exact_mod_cast this
    omega
  have hdisj : ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint block := by
    intro b₁ _ b₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨r₁, hr₁, h1⟩
    rcases Finset.mem_image.mp hu₂ with ⟨r₂, hr₂, h2⟩
    have hr₁' : r₁ < q := Finset.mem_range.mp hr₁
    have hr₂' : r₂ < q := Finset.mem_range.mp hr₂
    have heq : (b₁ : ℤ) * (q : ℤ) + (r₁ : ℤ) = (b₂ : ℤ) * (q : ℤ) + (r₂ : ℤ) := by linarith
    have heq_nat : b₁ * q + r₁ = b₂ * q + r₂ := by exact_mod_cast heq
    have hb_eq : b₁ = b₂ := by
      have hdiv1 : (b₁ * q + r₁) / q = b₁ := by
        rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hr₁', add_zero]
      have hdiv2 : (b₂ * q + r₂) / q = b₂ := by
        rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hr₂', add_zero]
      rw [← hdiv1, ← hdiv2, heq_nat]
    exact hne hb_eq
  have hM_le : (M : ℝ) ≤ 2 * ((U : ℝ) / (q : ℝ)) + 3 := by
    have hdiv_le : (((2 * U) / q : ℕ) : ℝ) ≤ ((2 * U : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
    dsimp only [M]; push_cast at hdiv_le ⊢
    have : 2 * (U : ℝ) / (q : ℝ) = 2 * ((U : ℝ) / (q : ℝ)) := by ring
    linarith
  have hB_nn : 0 ≤ 3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  calc ∑ u ∈ Finset.Icc (-(U : ℤ)) (U : ℤ), minInvDist V (θ * (u : ℝ))
      ≤ ∑ u ∈ (Finset.range M).biUnion block, minInvDist V (θ * (u : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ minInvDist_nonneg (by linarith) _
    _ = ∑ b ∈ Finset.range M, ∑ u ∈ block b, minInvDist V (θ * (u : ℝ)) :=
        Finset.sum_biUnion hdisj
    _ = ∑ b ∈ Finset.range M,
          ∑ r ∈ Finset.range q,
            minInvDist V (θ * ((-(U : ℤ) + (b : ℤ) * (q : ℤ) + (r : ℤ) : ℤ) : ℝ)) := by
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_image fun _ _ _ _ h ↦ by omega
    _ ≤ ∑ _b ∈ Finset.range M, (3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        Finset.sum_le_sum fun b _ ↦
          sum_range_minInvDist_shift_le hq hV hcop happrox (-(U : ℤ) + (b : ℤ) * (q : ℤ))
    _ = (M : ℝ) * (3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * ((U : ℝ) / (q : ℝ)) + 3) * (3 * V + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hM_le hB_nn

/-! ### Section 4: Multi-Coordinate Korobov Saving Theorem -/

/-- **Multi-coordinate Korobov bilinear saving bound**:
given `K ≥ 2`, `X, Y ≥ 1`, `r : ℕ`, `s = 2 * K ^ 2 + r * K`, a subset `J : Finset (Fin K)` of
"good" coordinates, and a uniform saving factor `Δ > 0` such that for every `j ∈ J`,
`∑_{|u| ≤ s * X^(j+1)} minInvDist (2 * s * Y^(j+1) + 1) (θ j * u) ≤ Δ * (9 * s^2 * (X * Y)^(j+1))`,
we have
`‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2) ≤ (X * Y) ^ (4 * s ^ 2) *
  (4 * s) ^ (4 * K ^ 3 + 8 * r * s) * (9 * s ^ 2) ^ K *
  (X * Y) ^ (K * (K + 1) / 2 * (1 - 1 / K) ^ r) * Δ ^ J.card`.
-/
theorem norm_bilinearWeylSum_pow_le_of_good_set {K X Y r : ℕ} (hK : 2 ≤ K)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (θ : Fin K → ℝ) (J : Finset (Fin K)) {Δ : ℝ}
    (hgood : ∀ j ∈ J,
      ∑ u ∈ Finset.Icc (-(((2 * K ^ 2 + r * K) * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          (((2 * K ^ 2 + r * K) * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        minInvDist (2 * (((2 * K ^ 2 + r * K) * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1)
          (θ j * (u : ℝ)) ≤
        Δ * (9 * ((2 * K ^ 2 + r * K : ℕ) : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1))) :
    let s : ℕ := 2 * K ^ 2 + r * K
    ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2) ≤
      ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2) *
        (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K *
        ((X : ℝ) * (Y : ℝ)) ^ ((K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r) *
        Δ ^ J.card := by
  intro s
  have hs : 1 ≤ s := by dsimp only [s]; nlinarith
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hYpos : (0 : ℝ) < Y := Nat.cast_pos.mpr hY
  have hXYpos : (0 : ℝ) < (X : ℝ) * (Y : ℝ) := mul_pos hXpos hYpos
  have hbase := norm_bilinearWeylSum_pow_le (K := K) (X := X) (Y := Y) hs θ
  have hvmvX := RiemannZeta.vinogradovCount_le hK r hX
  have hvmvY := RiemannZeta.vinogradovCount_le hK r hY
  have hs_cast : (s : ℝ) = 2 * (K : ℝ) ^ 2 + (r : ℝ) * (K : ℝ) := by
    dsimp only [s]; push_cast; ring
  -- Bound the product over `j : Fin K` using `hgood` on `J` and the trivial bound on `Jᶜ`.
  have htriv_j : ∀ j : Fin K,
      ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) ≤
      9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1) := by
    intro j
    have h1 := sum_minInvDist_le_triv (s * X ^ ((j : ℕ) + 1))
      (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j)
    refine h1.trans ?_
    have hSX : (1 : ℝ) ≤ ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hs (pow_pos hX _)
    have hSY : (1 : ℝ) ≤ ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos hs (pow_pos hY _)
    have hA : 2 * ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1 ≤
        3 * ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ) := by linarith
    have hB : 2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1 ≤
        3 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) := by linarith
    calc (2 * ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) *
            (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1)
        ≤ (3 * ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℝ)) *
            (3 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ)) := by gcongr
      _ = 9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1) := by
            push_cast; rw [mul_pow]; ring
  have hprod_le :
      ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
          ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) ≤
      (9 * (s : ℝ) ^ 2) ^ K * ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2) * Δ ^ J.card := by
    have hsum_idx : ∑ j : Fin K, ((j : ℕ) + 1) = K * (K + 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i + 1), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Finset.sum_range_id]
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self K))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self K))
      have h3 : K * (K - 1) + 2 * K = K * (K + 1) := by
        rcases K with _ | K <;> [omega; (simp only [Nat.add_sub_cancel]; ring)]
      omega
    calc _ ≤ ∏ j : Fin K,
            ((if j ∈ J then Δ else 1) *
              (9 * (s : ℝ) ^ 2 * ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1))) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ minInvDist_nonneg (by positivity) _)
            fun j _ ↦ ?_
          split_ifs with hj
          · exact hgood j hj
          · rw [one_mul]; exact htriv_j j
      _ = (∏ j : Fin K, if j ∈ J then Δ else 1) *
            (∏ _j : Fin K, (9 * (s : ℝ) ^ 2)) *
            (∏ j : Fin K, ((X : ℝ) * (Y : ℝ)) ^ ((j : ℕ) + 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
      _ = Δ ^ J.card * (9 * (s : ℝ) ^ 2) ^ K * ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            show Finset.univ.filter (fun j : Fin K ↦ j ∈ J) = J by ext j; simp,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, hsum_idx]
      _ = (9 * (s : ℝ) ^ 2) ^ K * ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2) * Δ ^ J.card := by
          ring
  -- Combine `J_{s,K}(X) * J_{s,K}(Y)` with `(X * Y)^(4 s^2 - 2 s)` and `(X * Y)^(K(K+1)/2)`.
  set E : ℝ := (2 * (s : ℝ)) - (K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - (1 - 1 / (K : ℝ)) ^ r)
  have hvmv_prod :
      (RiemannZeta.vinogradovCount s K X : ℝ) * (RiemannZeta.vinogradovCount s K Y : ℝ) ≤
        (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * ((X : ℝ) * (Y : ℝ)) ^ E := by
    have hX' : (RiemannZeta.vinogradovCount s K X : ℝ) ≤
        (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) * (X : ℝ) ^ E := by
      simpa only [s, E, hs_cast] using hvmvX
    have hY' : (RiemannZeta.vinogradovCount s K Y : ℝ) ≤
        (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) * (Y : ℝ) ^ E := by
      simpa only [s, E, hs_cast] using hvmvY
    calc _ ≤ ((4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) * (X : ℝ) ^ E) *
            ((4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) * (Y : ℝ) ^ E) :=
          mul_le_mul hX' hY' (Nat.cast_nonneg _) (by positivity)
      _ = ((4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s) * (4 * (s : ℝ)) ^ (2 * K ^ 3 + 4 * r * s)) *
            ((X : ℝ) ^ E * (Y : ℝ) ^ E) := by ring
      _ = (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * ((X : ℝ) * (Y : ℝ)) ^ E := by
          rw [← pow_add, show (2 * K ^ 3 + 4 * r * s) + (2 * K ^ 3 + 4 * r * s) =
            4 * K ^ 3 + 8 * r * s by ring, Real.mul_rpow hXpos.le hYpos.le]
  have hhalf_eq : ((K * (K + 1) / 2 : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
    have h1 : (2 : ℝ) * ((K * (K + 1) / 2 : ℕ) : ℝ) = ((K * (K + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self K))
    push_cast at h1; linarith
  have hXY_pow :
      ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) * ((X : ℝ) * (Y : ℝ)) ^ E *
          ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2) =
        ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2) *
          ((X : ℝ) * (Y : ℝ)) ^ ((K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r) := by
    rw [← Real.rpow_natCast ((X : ℝ) * (Y : ℝ)) (4 * s ^ 2 - 2 * s),
      ← Real.rpow_natCast ((X : ℝ) * (Y : ℝ)) (K * (K + 1) / 2),
      ← Real.rpow_natCast ((X : ℝ) * (Y : ℝ)) (4 * s ^ 2),
      ← Real.rpow_add hXYpos, ← Real.rpow_add hXYpos, ← Real.rpow_add hXYpos]
    congr 1
    have h4s_ge : 2 * s ≤ 4 * s ^ 2 := by nlinarith
    rw [Nat.cast_sub h4s_ge, hhalf_eq]
    dsimp only [E]; push_cast; ring
  calc ‖bilinearWeylSum K X Y θ‖ ^ (4 * s ^ 2)
      ≤ ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) *
          ((RiemannZeta.vinogradovCount s K X : ℝ) * (RiemannZeta.vinogradovCount s K Y : ℝ)) *
          ∏ j : Fin K, ∑ u ∈ Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
              ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ),
            minInvDist (2 * ((s * Y ^ ((j : ℕ) + 1) : ℕ) : ℝ) + 1) (θ j * (u : ℝ)) := by
        simpa only [mul_assoc] using hbase
    _ ≤ ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) *
          ((4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * ((X : ℝ) * (Y : ℝ)) ^ E) *
          ((9 * (s : ℝ) ^ 2) ^ K * ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2) * Δ ^ J.card) := by
        have h1 := mul_le_mul hvmv_prod hprod_le
          (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            minInvDist_nonneg (by positivity) _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity :
          0 ≤ ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s))
        linarith
    _ = (((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2 - 2 * s) * ((X : ℝ) * (Y : ℝ)) ^ E *
            ((X : ℝ) * (Y : ℝ)) ^ (K * (K + 1) / 2)) *
          (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K * Δ ^ J.card := by
        ring
    _ = ((X : ℝ) * (Y : ℝ)) ^ (4 * s ^ 2) *
          (4 * (s : ℝ)) ^ (4 * K ^ 3 + 8 * r * s) * (9 * (s : ℝ) ^ 2) ^ K *
          ((X : ℝ) * (Y : ℝ)) ^ ((K : ℝ) * ((K : ℝ) + 1) / 2 * (1 - 1 / (K : ℝ)) ^ r) *
          Δ ^ J.card := by
        rw [hXY_pow]; ring

end DirichletCharacter
