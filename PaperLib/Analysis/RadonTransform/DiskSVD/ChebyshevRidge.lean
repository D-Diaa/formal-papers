module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.RadonTransform.DiskSVD.Transform
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.MvPolynomial.CircleZonal
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Chebyshev-II Orthogonality and Ridge Plane-Wave Radon Transform

This module establishes $L^2(w)$ and $L^2(\nu_1)$ orthogonality for Chebyshev polynomials of the
second kind $U_k$, proves their expansion into first-kind Chebyshev polynomials $T_j$, evaluates
the circle Funk–Hecke integral for $U_k$, and computes the exact unit-disk Radon transform of
Chebyshev-II ridge plane waves $x \mapsto U_k(\langle x, \xi \rangle)$.

## Main declarations

- `MeasureTheory.integral_radonDiskWeight_mul_chebyshevU`,
  `MeasureTheory.integral_radonDiskWeight_mul_chebyshevU_radonWeightMeasure1D`,
  `MeasureTheory.memLp_radonDiskWeight_mul_chebyshevU`,
  `MeasureTheory.chebyshevUExpansionCoeff`, `MeasureTheory.chebyshevUExpansionCoeff_def`,
  `MeasureTheory.chebyshevUExpansionCoeff_apply`, `MeasureTheory.chebyshevU_eq_sum_chebyshevT`.
- `MeasureTheory.integral_eval_chebyshevU_inner_mul_harmonic_toSphere`,
  `MeasureTheory.radonDiskFun_eval_chebyshevU_inner`.
-/

@[expose] public section

namespace MeasureTheory

open InnerProductSpace Real
open scoped ENNReal NNReal InnerProductSpace InnerProduct

private lemma integral_cos_int_mul_zero_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * θ) = if n = 0 then Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [intervalIntegral.integral_comp_mul_left Real.cos hnr, mul_zero, integral_cos,
      Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero]

section ChebyshevUAndExpansion

/-- $L^2(w)$ orthogonality of Chebyshev polynomials of the second kind on $[-1, 1]$ with respect
to `radonDiskWeight s = √(1 - s ^ 2)`:
$\int_{-1}^1 \sqrt{1 - s^2}\,U_j(s)\,U_k(s)\,ds = \frac{\pi}{2}\delta_{jk}$. -/
theorem integral_radonDiskWeight_mul_chebyshevU (j k : ℕ) :
    ∫ s in (-1 : ℝ)..1, radonDiskWeight s *
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s =
      if j = k then Real.pi / 2 else 0 := by
  let f : ℝ → ℝ := fun s ↦ (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s
  have h1 : ∫ s in (-1 : ℝ)..1, radonDiskWeight s *
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s =
      ∫ s in (-1 : ℝ)..1, f s * Real.sqrt (1 - s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    dsimp only [f]
    rw [radonDiskWeight_apply, Real.sqrt_inv]
    by_cases h0 : 1 - s ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < Real.sqrt (1 - s ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne hnn (Ne.symm h0))
      calc Real.sqrt (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s
        _ = (Real.sqrt (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) * (Real.sqrt (1 - s ^ 2))⁻¹) *
              (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s := by
            field_simp [hpos.ne']
        _ = (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s * (Real.sqrt (1 - s ^ 2))⁻¹ := by
            rw [Real.mul_self_sqrt hnn]; ring
  rw [h1, ← Polynomial.Chebyshev.integral_measureT f,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  have htrig : (fun θ : ℝ ↦ f (Real.cos θ)) = fun θ ↦
      (1 / 2 : ℝ) * (Real.cos (((j : ℤ) - k : ℤ) * θ) -
        Real.cos (((j + k + 2 : ℕ) : ℤ) * θ)) := by
    ext θ
    dsimp only [f]
    have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ * Real.sin θ := by
      linear_combination -(Real.sin_sq_add_cos_sq θ)
    rw [hsq]
    have hU : (Real.sin θ * Real.sin θ) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) *
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) =
        ((Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) * Real.sin θ) *
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) := by ring
    rw [hU, Polynomial.Chebyshev.U_real_cos, Polynomial.Chebyshev.U_real_cos]
    push_cast
    rw [show (((j : ℝ) - k) * θ) = ((j : ℝ) + 1) * θ - ((k : ℝ) + 1) * θ by ring,
      show (((j : ℝ) + k + 2) * θ) = ((j : ℝ) + 1) * θ + ((k : ℝ) + 1) * θ by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hc1 : Continuous (fun θ : ℝ ↦ Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * θ)) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * θ)) := by fun_prop
  rw [htrig, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    integral_cos_int_mul_zero_pi, integral_cos_int_mul_zero_pi]
  by_cases hjk : j = k
  · subst hjk
    have hne : ((j + j + 2 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [↓reduceIte, sub_self]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    ring
  · have hne2 : (j : ℤ) - k ≠ 0 := by omega
    have hne3 : (j : ℤ) + k + 2 ≠ 0 := by omega
    simp [hjk, hne2, hne3]

/-- Orthonormality of $s \mapsto w(s) U_j(s)$ in $L^2(\nu_1)$ (`radonWeightMeasure1D`):
$\int (w U_j)(w U_k)\,d\nu_1 = \frac{\pi}{2}\delta_{jk}$. -/
theorem integral_radonDiskWeight_mul_chebyshevU_radonWeightMeasure1D (j k : ℕ) :
    ∫ s : ℝ, (radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s) *
        (radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s)
        ∂radonWeightMeasure1D =
      if j = k then Real.pi / 2 else 0 := by
  rw [integral_radonWeightMeasure1D_eq_intervalIntegral]
  have hcongr : ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) •
        ((radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s) *
          (radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s)) =
      ∫ s in (-1 : ℝ)..1, radonDiskWeight s *
        (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    rw [smul_eq_mul, radonDiskWeight_apply]
    by_cases hs0 : 1 - s ^ 2 = 0
    · simp [hs0]
    · have h0 : 0 < 1 - s ^ 2 := lt_of_le_of_ne (by nlinarith [hs.1, hs.2]) (Ne.symm hs0)
      have hpos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h0
      have hrp : (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - s ^ 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg h0.le]
      rw [hrp]
      calc (Real.sqrt (1 - s ^ 2))⁻¹ *
            ((Real.sqrt (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s) *
              (Real.sqrt (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s))
        _ = ((Real.sqrt (1 - s ^ 2))⁻¹ * Real.sqrt (1 - s ^ 2)) *
              Real.sqrt (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s := by ring
        _ = Real.sqrt (1 - s ^ 2) * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s *
              (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s := by
            rw [inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hcongr, integral_radonDiskWeight_mul_chebyshevU]

/-- Each weighted Chebyshev-II profile $s \mapsto w(s) U_j(s)$ lies in $L^2(\nu_1)$
(`radonWeightMeasure1D`). -/
theorem memLp_radonDiskWeight_mul_chebyshevU (j : ℕ) :
    MemLp (fun s : ℝ ↦ radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s)
      2 radonWeightMeasure1D := by
  let g : ℝ → ℝ := fun s ↦ radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval s
  have hg_cont : Continuous g :=
    continuous_radonDiskWeight.mul (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  refine MemLp.of_bound hg_cont.aestronglyMeasurable C ?_
  have hae : ∀ᵐ s ∂radonWeightMeasure1D, s ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; exact radonWeightMeasure1D_compl_Icc
  exact hae.mono fun s hs ↦ hC s hs

/-- Coefficients $c_{k, j} \in \{0, 1, 2\}$ in the expansion of $U_k$ into first-kind Chebyshev
polynomials $T_j$: $1$ when $j = 0 \le k$ with $k$ even, $2$ when $1 \le j \le k$ with $k - j$
even, and $0$ otherwise. -/
noncomputable def chebyshevUExpansionCoeff (k j : ℕ) : ℝ :=
  if j ≤ k ∧ Even (k - j) then (if j = 0 then 1 else 2) else 0

/-- Function-level unfolding of `MeasureTheory.chebyshevUExpansionCoeff`. -/
lemma chebyshevUExpansionCoeff_def :
    chebyshevUExpansionCoeff = fun k j : ℕ ↦
      if j ≤ k ∧ Even (k - j) then (if j = 0 then (1 : ℝ) else 2) else 0 := rfl

/-- Pointwise evaluation of `MeasureTheory.chebyshevUExpansionCoeff`. -/
@[simp, grind =]
theorem chebyshevUExpansionCoeff_apply (k j : ℕ) :
    chebyshevUExpansionCoeff k j =
      if j ≤ k ∧ Even (k - j) then (if j = 0 then 1 else 2) else 0 := rfl

/-- First-kind Chebyshev expansion of $U_k$:
$U_k = \sum_{j = 0}^k c_{k, j} T_j$ in $\mathbb{R}[X]$. -/
theorem chebyshevU_eq_sum_chebyshevT (k : ℕ) :
    Polynomial.Chebyshev.U ℝ (k : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (chebyshevUExpansionCoeff k j) * Polynomial.Chebyshev.T ℝ (j : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [chebyshevUExpansionCoeff_apply]
  | one =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [chebyshevUExpansionCoeff_apply, map_ofNat]
  | more k ih _ =>
    push_cast
    rw [Polynomial.Chebyshev.U_eq_two_mul_T_add_U ℝ (k : ℤ), ih]
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcoeff_top : chebyshevUExpansionCoeff (k + 2) (k + 2) = 2 := by
      simp [chebyshevUExpansionCoeff_apply]
    have hcoeff_mid : chebyshevUExpansionCoeff (k + 2) (k + 1) = 0 := by
      have hnot : ¬ (k + 1 ≤ k + 2 ∧ Even (k + 2 - (k + 1))) := by
        intro ⟨_, h⟩
        rw [show k + 2 - (k + 1) = 1 by omega] at h
        exact absurd h (by decide)
      rw [chebyshevUExpansionCoeff_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
    have hsum_congr : ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (chebyshevUExpansionCoeff (k + 2) j) * Polynomial.Chebyshev.T ℝ (j : ℤ) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C (chebyshevUExpansionCoeff k j) * Polynomial.Chebyshev.T ℝ (j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk2 : j ≤ k + 2 := by omega
      have hev : Even (k + 2 - j) ↔ Even (k - j) := by
        rw [show k + 2 - j = (k - j) + 2 by omega]
        simp [Nat.even_add]
      simp [chebyshevUExpansionCoeff_apply, hjk, hjk2, hev]
    rw [hsum_congr, hcoeff_top, hcoeff_mid, map_zero, zero_mul, add_zero, map_ofNat]
    norm_cast
    rw [add_comm]

end ChebyshevUAndExpansion

section RidgeRadonTransform

/-- Circle Funk–Hecke integral for Chebyshev polynomials of the second kind: for any degree-$d$
planar spherical harmonic $Y \in \mathcal{Y}_d(\mathbb{S}^1)$ and $\xi \in \mathbb{S}^1$,
$\int_{\mathbb{S}^1} U_k(\langle \xi, \omega \rangle) Y(\omega)\,d\sigma(\omega) = 2\pi Y(\xi)$
when $d \le k$ and $2 \mid (k - d)$, and $0$ otherwise. -/
theorem integral_eval_chebyshevU_inner_mul_harmonic_toSphere (k d : ℕ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 2) d)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪ξ.1, ω.1⟫_ℝ * Y ω
        ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      if d ≤ k ∧ Even (k - d) then (2 * Real.pi) * Y ξ else 0 := by
  have hfh := MvPolynomial.integral_toSphere_funkHecke_fin_two ξ
    (g := fun t : ℝ ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t)
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.continuousOn ⟨Y, hY⟩
  change ∫ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪ξ.1, ω.1⟫_ℝ * Y ω
      ∂Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
    (2 * ∫ θ in (0 : ℝ)..Real.pi,
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ)) * Y ξ at hfh
  rw [hfh]
  have hexp : (fun θ : ℝ ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ)) =
      fun θ ↦ ∑ j ∈ Finset.range (k + 1), chebyshevUExpansionCoeff k j *
        ((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ)) := by
    ext θ
    rw [chebyshevU_eq_sum_chebyshevT k, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ Finset.range (k + 1), IntervalIntegrable
      (fun θ : ℝ ↦ chebyshevUExpansionCoeff k j *
        ((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ)))
      volume 0 Real.pi := fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hexp, intervalIntegral.integral_finsetSum hint]
  have hsum : (∑ j ∈ Finset.range (k + 1), ∫ θ in (0 : ℝ)..Real.pi,
      chebyshevUExpansionCoeff k j *
        ((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ))) =
      if d ≤ k ∧ Even (k - d) then Real.pi else 0 := by
    have hterm : ∀ j ∈ Finset.range (k + 1), (∫ θ in (0 : ℝ)..Real.pi,
        chebyshevUExpansionCoeff k j *
          ((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (Real.cos θ) *
            (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval (Real.cos θ))) =
        if j = d then chebyshevUExpansionCoeff k d *
          (if d = 0 then Real.pi else Real.pi / 2) else 0 := fun j _ ↦ by
      rw [intervalIntegral.integral_const_mul, MvPolynomial.integral_chebyshevT_cos_mul_eq]
      by_cases hjd : j = d
      · subst hjd; simp
      · simp [hjd]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    by_cases hadm : d ≤ k ∧ Even (k - d)
    · by_cases hd0 : d = 0
      · rw [chebyshevUExpansionCoeff_apply]
        simp only [hd0, tsub_zero, ↓reduceIte]
        have hev0 : Even k := by simpa [hd0] using hadm.2
        simp [hev0]
      · simp only [chebyshevUExpansionCoeff_apply, hadm.1, hadm.2, and_self, ↓reduceIte, hd0]
        exact mul_div_cancel₀ Real.pi two_ne_zero
    · by_cases hdk : d ≤ k
      · have hne : ¬ Even (k - d) := fun h ↦ hadm ⟨hdk, h⟩
        simp [hdk, hne, chebyshevUExpansionCoeff_apply]
      · simp [hdk]
  rw [hsum]
  split_ifs
  · simp
  · simp

private lemma sq_inner_add_sq_inner_perpUnit2
    (ω ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ⟪ω.1, ξ.1⟫_ℝ ^ 2 + ⟪perpUnit2 ω.1, ξ.1⟫_ℝ ^ 2 = 1 := by
  have hω : ω.1.ofLp 0 ^ 2 + ω.1.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖ω.1‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h1
  have hξ : ξ.1.ofLp 0 ^ 2 + ξ.1.ofLp 1 ^ 2 = 1 := by
    have h1 : ‖ξ.1‖ ^ 2 = 1 := by simp [norm_eq_of_mem_sphere]
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h1
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fin.sum_univ_two, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  linear_combination (ξ.1.ofLp 0 ^ 2 + ξ.1.ofLp 1 ^ 2) * hω + hξ

/-- Unit-disk Radon transform of a Chebyshev-II ridge wave $x \mapsto U_k(\langle x, \xi \rangle)$
for $s \in (-1, 1)$:
$(R_{\mathbb{D}} (U_k(\langle \cdot, \xi \rangle)))(\omega, s) =
\frac{2}{k + 1} \sqrt{1 - s^2}\,U_k(s)\,U_k(\langle \omega, \xi \rangle)$. -/
theorem radonDiskFun_eval_chebyshevU_inner (k : ℕ)
    (ξ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    radonDiskFun (fun x ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪x, ξ.1⟫_ℝ) ω s =
      (2 / ((k : ℝ) + 1)) * radonDiskWeight s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval ⟪ω.1, ξ.1⟫_ℝ := by
  rw [radonDiskFun_eq_intervalIntegral _ ω hs]
  let α : ℝ := ⟪ω.1, ξ.1⟫_ℝ
  let β : ℝ := ⟪perpUnit2 ω.1, ξ.1⟫_ℝ
  let L : ℝ := Real.sqrt (1 - s ^ 2)
  have hαβ : α ^ 2 + β ^ 2 = 1 := sq_inner_add_sq_inner_perpUnit2 ω ξ
  have hinner : ∀ t : ℝ, ⟪s • ω.1 + t • perpUnit2 ω.1, ξ.1⟫_ℝ = s * α + t * β := fun t ↦ by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  simp_rw [hinner]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hβ : β = 0
  · have hαsq : α ^ 2 = 1 := by nlinarith [hαβ, hβ]
    have hα : α = 1 ∨ α = -1 := sq_eq_one_iff.mp hαsq
    simp_rw [hβ, mul_zero, add_zero, intervalIntegral.integral_const, sub_neg_eq_add,
      ← two_mul, smul_eq_mul]
    change (2 * L) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (s * α) =
      (2 / ((k : ℝ) + 1)) * radonDiskWeight s * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval α
    rw [radonDiskWeight_apply]
    dsimp only [L]
    rcases hα with h1 | hm1
    · rw [h1, mul_one, Polynomial.Chebyshev.U_eval_one]
      push_cast
      field_simp [hkpos.ne']
    · rw [hm1, mul_neg_one, Polynomial.Chebyshev.U_eval_neg,
        Polynomial.Chebyshev.U_eval_neg_one, Int.coe_negOnePow, Int.natAbs_natCast]
      push_cast
      field_simp [hkpos.ne']
  · let F : ℝ → ℝ := fun t ↦
      (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (s * α + t * β) /
        (((k : ℝ) + 1) * β)
    have hderiv : ∀ t ∈ Set.uIcc (-L) L, HasDerivAt F
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (s * α + t * β)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ s * α + x * β) β t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const β).const_add (s * α)
      have hpoly := (Polynomial.hasDerivAt
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) (s * α + t * β)).comp t hlin
      rw [Polynomial.Chebyshev.T_derivative_eq_U] at hpoly
      have hev : ((((k + 1 : ℕ) : ℤ) : Polynomial ℝ) *
            Polynomial.Chebyshev.U ℝ (((k + 1 : ℕ) : ℤ) - 1)).eval (s * α + t * β) * β =
          (((k : ℝ) + 1) * β) *
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (s * α + t * β) := by
        rw [Polynomial.eval_mul, Polynomial.eval_intCast,
          show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
        push_cast
        ring
      have hdiv := hpoly.div_const (((k : ℝ) + 1) * β)
      rw [hev, mul_div_cancel_left₀ _ (mul_ne_zero hkpos.ne' hβ)] at hdiv
      exact hdiv
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (s * α + t * β))
        volume (-L) L := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨WithLp.toLp 2 ![α, β], by
        rw [Metric.mem_sphere, dist_zero_right]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simpa [Real.norm_eq_abs, sq_abs] using hαβ⟩
    obtain ⟨a, ha⟩ := TauCeti.circleSphereHomeomorph.surjective u
    induction a using QuotientAddGroup.induction_on with | H θ =>
    have hcosθ : Real.cos θ = α := by
      have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1.ofLp 0) ha
      simpa [TauCeti.circleSphereHomeomorph_coe, u] using h0
    have hsinθ : Real.sin θ = β := by
      have h1 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ v.1.ofLp 1) ha
      simpa [TauCeti.circleSphereHomeomorph_coe, u] using h1
    let φ : ℝ := Real.arccos s
    have hs_abs : -1 ≤ s ∧ s ≤ 1 := ⟨hs.1.le, hs.2.le⟩
    have hcosφ : Real.cos φ = s := Real.cos_arccos hs_abs.1 hs_abs.2
    have hsinφ : Real.sin φ = L := Real.sin_arccos s
    have hplus : s * α + L * β = Real.cos (φ - θ) := by
      rw [← hcosφ, ← hsinφ, ← hcosθ, ← hsinθ, Real.cos_sub]
    have hminus : s * α + (-L) * β = Real.cos (φ + θ) := by
      rw [← hcosφ, ← hsinφ, ← hcosθ, ← hsinθ, Real.cos_add]; ring
    dsimp only [F]
    rw [← sub_div, hplus, hminus, Polynomial.Chebyshev.T_real_cos,
      Polynomial.Chebyshev.T_real_cos]
    have hdiff : Real.cos ((((k + 1 : ℕ) : ℤ) : ℝ) * (φ - θ)) -
          Real.cos ((((k + 1 : ℕ) : ℤ) : ℝ) * (φ + θ)) =
        2 * (Real.sin ((((k : ℤ) + 1 : ℝ)) * φ) *
          Real.sin ((((k : ℤ) + 1 : ℝ)) * θ)) := by
      push_cast
      rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
      ring
    rw [hdiff, ← Polynomial.Chebyshev.U_real_cos φ (k : ℤ),
      ← Polynomial.Chebyshev.U_real_cos θ (k : ℤ), hcosφ, hsinφ, hcosθ, hsinθ]
    change (2 * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s * L *
          ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval α * β))) / (((k : ℝ) + 1) * β) =
      (2 / ((k : ℝ) + 1)) * radonDiskWeight s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval s *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval α
    rw [radonDiskWeight_apply]
    dsimp only [L]
    field_simp [hkpos.ne', hβ]

end RidgeRadonTransform

end MeasureTheory
