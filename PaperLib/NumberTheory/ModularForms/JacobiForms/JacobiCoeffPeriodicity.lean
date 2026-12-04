module

public import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiTheta
public import PaperLib.NumberTheory.ModularForms.JacobiForms.JacobiFourierCoeff

import all PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiForm
import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiEquiv
import PaperLib.NumberTheory.ClassFieldHecke.WeakJacobiGenerators
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Eichler–Zagier Fourier Coefficient Periodicity and Index-One Vanishing

This module formalizes Eichler–Zagier Theorem 2.2 (Eichler–Zagier 1985, Ch. I, §2):
analytic elliptic-periodicity and exponential $\ell^1$ bounds for the Fourier coefficients
$c(n, r)$ of every weak Jacobi form $\varphi \in J_{k, m}^{\mathrm{wk}}$, determination of
$c(n, r)$ by $(4 n m - r^2,\, r \bmod 2m)$ for $m > 0$, pure discriminant dependence and
odd-weight vanishing at index $m = 1$, index-$1$ holomorphic and cusp criteria with explicit
non-zero Jacobi cusp forms $\varphi_{10, 1} = \Delta \cdot \varphi_{-2, 1}$ and
$\varphi_{12, 1} = \Delta \cdot \varphi_{0, 1}$, and higher-index sharpness witnesses at
$m = 4$ and $m = 2$.

## Main declarations

- `JacobiForm.IsEllipticPeriodicCoeff`, `JacobiForm.isEllipticPeriodicCoeff_zero`,
  `JacobiForm.weakJacobiCoeff_l1_bound`,
  `JacobiForm.IsHolomorphicJacobiForm.exists_hasJacobiSeries`,
  `JacobiForm.weakJacobiCoeff_eq_zero_of_shift_neg`,
  `JacobiForm.isEllipticPeriodicCoeff_of_isWeakJacobiForm`: analytic proof of elliptic
  periodicity and negative-shift vanishing for weak Jacobi Fourier coefficients.
- `JacobiForm.IsEllipticPeriodicCoeff.eq_of_jacobiDisc_eq`,
  `JacobiForm.IsEllipticPeriodicCoeff.eq_of_jacobiDisc_eq_even`: Eichler–Zagier Theorem 2.2
  discriminant and residue-class determination.
- `JacobiForm.two_dvd_sub_of_jacobiDisc_one_eq`,
  `JacobiForm.IsEllipticPeriodicCoeff.eq_of_jacobiDisc_one_eq`,
  `JacobiForm.IsEllipticPeriodicCoeff.eq_zero_of_odd_index_one`,
  `JacobiForm.eq_zero_of_odd_isWeakJacobiForm_one`,
  `JacobiForm.eq_zero_of_odd_isHolomorphicJacobiForm_one`: index-$1$ pure discriminant
  theorem and odd-weight vanishing.
- `JacobiForm.isHolomorphicJacobiForm_one_iff`, `JacobiForm.isJacobiCuspForm_one_iff`,
  `JacobiForm.isJacobiCuspForm_of_weak_index_one`, `JacobiForm.jacobiPhiTenOne`,
  `JacobiForm.jacobiPhiTwelveOne`, `JacobiForm.sharpModFourCoeff`,
  `JacobiForm.oddIndexTwoCoeff`: index-$1$ cusp criteria, explicit cusp forms, and
  higher-index sharpness counterexamples.
-/

@[expose] public noncomputable section

open Complex Filter Finset MeasureTheory Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace JacobiForm

/-! ### 1. Eichler–Zagier Theorem 2.2: Analytic Coefficient Periodicity and Bounds -/

/-- Elliptic-periodic Fourier coefficient table of weight $k \in \mathbb{Z}$ and index
$m \in \mathbb{N}$ (`\label{def:elliptic-periodic-coeff}`). -/
def IsEllipticPeriodicCoeff (k : ℤ) (m : ℕ) (c : ℕ → ℤ → ℂ) : Prop :=
  (∀ (n : ℕ) (r : ℤ), c n (-r) = (-1 : ℂ) ^ k * c n r) ∧
    ∀ (n n' : ℕ) (r r' lam : ℤ),
      r' = r + 2 * (m : ℤ) * lam →
      (n' : ℤ) = (n : ℤ) + lam * r + (m : ℤ) * lam ^ 2 →
      c n' r' = c n r

/-- The identically zero coefficient table is elliptic-periodic for every $(k, m)$
(`\label{def:elliptic-periodic-coeff}`). -/
theorem isEllipticPeriodicCoeff_zero (k : ℤ) (m : ℕ) :
    IsEllipticPeriodicCoeff k m 0 := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ rfl⟩
  simp

private lemma exists_bound_summable {ι : Type*} {u : ι → ℂ} (hu : Summable u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ι, ‖u i‖ ≤ K := by
  have ht := hu.tendsto_cofinite_zero.norm
  rw [norm_zero] at ht
  have hev : ∀ᶠ i : ι in cofinite, ‖u i‖ ≤ 1 :=
    (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  rw [Filter.eventually_cofinite] at hev
  let S : Finset ι := hev.toFinset
  refine ⟨1 + ∑ i ∈ S, ‖u i‖, by positivity, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · linarith [Finset.single_le_sum (f := fun j ↦ ‖u j‖) (fun _ _ ↦ norm_nonneg _) hi]
  · have hnot : ¬ (¬ ‖u i‖ ≤ 1) := by simpa [S, Set.Finite.mem_toFinset] using hi
    push Not at hnot
    linarith [Finset.sum_nonneg (s := S) (f := fun j ↦ ‖u j‖) fun _ _ ↦ norm_nonneg _]

private lemma exp_neg_half_pi_lt_one : Real.exp (-(π / 2)) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])

private lemma exp_neg_pi_lt_half_aux : Real.exp (-π) < 1 / 2 := by
  have he : (2 : ℝ) < Real.exp π := by
    linarith [Real.add_one_le_exp π, Real.two_le_pi]
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos π) (by norm_num)).mpr (by linarith)

private lemma norm_tprod_one_sub_ge_of_geom {q w : ℂ} {r W : ℝ}
    (hr0 : 0 ≤ r) (hrW : r * W ≤ 1 / 2) (hr1 : r < 1) (hW0 : 0 ≤ W)
    (hq : ‖q‖ ≤ r) (hw : ‖w‖ ≤ W) :
    Real.exp (-2 * (r * W / (1 - r))) ≤ ‖∏' k : ℕ, (1 - q ^ (k + 1) * w)‖ := by
  let u : ℕ → ℂ := fun k ↦ -(q ^ (k + 1) * w)
  have hu_bd : ∀ k : ℕ, ‖u k‖ ≤ (r * W) * r ^ k := by
    intro k
    simp only [u, norm_neg, norm_mul, norm_pow, pow_succ']
    have hqk : ‖q‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg _) hq k
    calc ‖q‖ * ‖q‖ ^ k * ‖w‖
        ≤ r * r ^ k * W := by
          refine mul_le_mul (mul_le_mul hq hqk (by positivity) hr0) hw (norm_nonneg _) ?_
          positivity
      _ = (r * W) * r ^ k := by ring
  have hg : Summable fun k : ℕ ↦ (r * W) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (r * W)
  have hsum : Summable fun k : ℕ ↦ ‖u k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_bd hg
  have hM : ∑' k : ℕ, ‖u k‖ ≤ (r * W) / (1 - r) := by
    calc ∑' k : ℕ, ‖u k‖ ≤ ∑' k : ℕ, (r * W) * r ^ k := hsum.tsum_le_tsum hu_bd hg
      _ = (r * W) / (1 - r) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hm : Multipliable fun k : ℕ ↦ 1 + u k := multipliable_one_add_of_summable hsum
  have hlow : ∀ k : ℕ, Real.exp (-2 * ‖u k‖) ≤ ‖1 + u k‖ := by
    intro k
    have hk : ‖u k‖ ≤ 1 / 2 :=
      (hu_bd k).trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1.le)
        (mul_nonneg hr0 hW0)).trans (by linarith))
    have h1 : 1 - ‖u k‖ ≤ ‖1 + u k‖ := by
      simpa [sub_neg_eq_add, norm_neg, norm_one] using norm_sub_norm_le (1 : ℂ) (-u k)
    have h2 : Real.exp (-2 * ‖u k‖) ≤ 1 - ‖u k‖ := by
      have hexp : 1 + 2 * ‖u k‖ ≤ Real.exp (2 * ‖u k‖) := by
        linarith [Real.add_one_le_exp (2 * ‖u k‖)]
      have hprod : 1 ≤ (1 - ‖u k‖) * Real.exp (2 * ‖u k‖) :=
        (by nlinarith [norm_nonneg (u k)] : 1 ≤ (1 - ‖u k‖) * (1 + 2 * ‖u k‖)).trans
          (mul_le_mul_of_nonneg_left hexp (by linarith))
      rw [show -2 * ‖u k‖ = -(2 * ‖u k‖) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (hprod.trans_eq (mul_comm _ _))
    exact h2.trans h1
  have hgoal := ge_of_tendsto (hm.hasProd.tendsto_prod_nat).norm
    (Filter.Eventually.of_forall fun N ↦
      calc Real.exp (-2 * ((r * W) / (1 - r)))
          ≤ Real.exp (-2 * ∑ k ∈ Finset.range N, ‖u k‖) := Real.exp_le_exp.mpr (by
            have hle := (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hM
            linarith)
        _ = ∏ k ∈ Finset.range N, Real.exp (-2 * ‖u k‖) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ k ∈ Finset.range N, ‖1 + u k‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦ hlow k
        _ = ‖∏ k ∈ Finset.range N, (1 + u k)‖ := (norm_prod _ _).symm)
  simpa only [u, sub_eq_add_neg] using hgoal

private lemma continuous_on_line_pos_min {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g {τ : ℂ | 0 < τ.im})
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g ((t : ℂ) + I) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ ‖g ((t : ℂ) + I)‖ := by
  have hline : Continuous fun t : ℝ ↦ (t : ℂ) + I := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖g ((t : ℂ) + I)‖) (Set.Icc (0 : ℝ) 1) :=
    (hg.continuousOn.comp hline.continuousOn fun t _ ↦ by simp).norm
  have hne_set : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne_set hcont
  exact ⟨‖g ((t₀ : ℂ) + I)‖, norm_pos_iff.mpr (hne t₀ ht₀), fun t ht ↦ hmin ht⟩

private lemma jacobiPhiNegTwo_im_one_upper :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ (t x y : ℝ), |y| ≤ 3 / 4 →
      ‖TauCeti.jacobiPhiNegTwo ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ B₁ := by
  set r : ℝ := Real.exp (-2 * π) with hr_def
  set W : ℝ := Real.exp (3 * π / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 :=
    (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]) : r < Real.exp (-π)).trans
      (exp_neg_pi_lt_half_aux.trans (by norm_num))
  have hW_pos : 0 < W := Real.exp_pos _
  have hr_le_half : r * 1 ≤ 1 / 2 := by
    rw [mul_one]
    exact (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]) : r < Real.exp (-π)).le.trans
      exp_neg_pi_lt_half_aux.le
  set Elow : ℝ := Real.exp (-2 * (r / (1 - r)))
  set Ptop : ℝ := Real.exp (r * W / (1 - r))
  refine ⟨W * ((1 + W) * Ptop * Ptop) ^ 2 / Elow ^ 4, by positivity, fun t x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + I, by simp⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hqn : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = r := by
    simp only [Function.Periodic.qParam, Complex.norm_exp, τ, hr_def]
    congr 1
    simp [Complex.mul_re]
  have hq_lt : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
    rw [hqn]
    exact hr_lt1
  have hy_abs := abs_le.mp hy
  have hw1 : ‖exp (2 * π * I * z)‖ ≤ W := by
    rw [Complex.norm_exp, show (2 * π * I * z).re = -2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.1, Real.pi_pos])
  have hw2 : ‖(exp (2 * π * I * z))⁻¹‖ ≤ W := by
    rw [← Complex.exp_neg, Complex.norm_exp,
      show (-(2 * π * I * z)).re = 2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.2, Real.pi_pos])
  have hw_pre : ‖exp (-2 * π * I * z)‖ ≤ W := by
    rw [show -2 * π * I * z = -(2 * π * I * z) by ring]
    simpa [Complex.exp_neg] using hw2
  have h1w : ‖1 - exp (2 * π * I * z)‖ ≤ 1 + W := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hp1 : ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * exp (2 * π * I * z))‖ ≤ Ptop := by
    refine (TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt _).trans (Real.exp_le_exp.mpr ?_)
    rw [hqn]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 hr_pos.le) (by linarith)
  have hp2 :
      ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * (exp (2 * π * I * z))⁻¹)‖ ≤ Ptop := by
    refine (TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt _).trans (Real.exp_le_exp.mpr ?_)
    rw [hqn]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hr_pos.le) (by linarith)
  have hden : Elow ≤ ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ := by
    simpa only [mul_one] using norm_tprod_one_sub_ge_of_geom hr_pos.le hr_le_half hr_lt1
      zero_le_one hqn.le norm_one.le
  have htheta : ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ ≤
      (1 + W) * Ptop * Ptop := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq_lt, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1w hp1 (norm_nonneg _) (by positivity)) hp2
      (norm_nonneg _) (by positivity)
  rw [TauCeti.jacobiPhiNegTwo_def, norm_div, norm_mul, norm_pow, norm_pow]
  have hnum : ‖exp (-2 * π * I * z)‖ *
      ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ ^ 2 ≤
      W * ((1 + W) * Ptop * Ptop) ^ 2 :=
    mul_le_mul hw_pre (pow_le_pow_left₀ (norm_nonneg _) htheta 2) (by positivity) hW_pos.le
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le hden 4)

private lemma jacobiPhiZero_im_quarter_upper :
    ∃ B₂ : ℝ, 0 ≤ B₂ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| ≤ 1 / 4 →
      ‖TauCeti.jacobiPhiZero ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ B₂ := by
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := jacobiPhiNegTwo_im_one_upper
  have hne_half : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.jacobiPhiNegTwo (UpperHalfPlane.ofComplex ((t : ℂ) + I)) (1 / 2) ≠ 0 := by
    intro t _ h0
    have hof : UpperHalfPlane.ofComplex ((t : ℂ) + I) = ⟨(t : ℂ) + I, by simp⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)
    rw [hof] at h0
    obtain ⟨a, b, hab⟩ := (TauCeti.jacobiPhiNegTwo_eq_zero_iff _ _).mp h0
    have him := congrArg Complex.im hab
    simp only [one_div, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, Complex.add_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at him
    have ha0 : a = 0 := by
      have him' : (0 : ℝ) = (a : ℝ) * 1 := by simpa using him
      rw [mul_one] at him'
      exact_mod_cast him'.symm
    subst ha0
    have hre := congrArg Complex.re hab
    have hb2 : (1 : ℝ) = 2 * (b : ℝ) := by
      have h12 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
      simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
      linarith
    have hbZ : (1 : ℤ) = 2 * b := by exact_mod_cast hb2
    omega
  have hne_tau_k : ∀ (k : ℤ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.jacobiPhiNegTwo (UpperHalfPlane.ofComplex ((t : ℂ) + I))
        ((1 / 2 : ℂ) * ((t : ℂ) + I) + (k : ℂ) / 2) ≠ 0 := by
    intro k t _ h0
    have hof : UpperHalfPlane.ofComplex ((t : ℂ) + I) = ⟨(t : ℂ) + I, by simp⟩ :=
      UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)
    rw [hof] at h0
    obtain ⟨a, b, hab⟩ := (TauCeti.jacobiPhiNegTwo_eq_zero_iff _ _).mp h0
    have him := congrArg Complex.im hab
    have him' : (1 / 2 : ℝ) = (a : ℝ) := by
      simp [Complex.add_im, Complex.mul_im] at him
      linarith
    have haZ : (1 : ℤ) = 2 * a := by
      exact_mod_cast (by linarith : (1 : ℝ) = 2 * (a : ℝ))
    omega
  obtain ⟨δ₂, hδ₂, hlow₂⟩ := continuous_on_line_pos_min
    (TauCeti.differentiableOn_jacobiPhiNegTwo_tau (1 / 2)) hne_half
  obtain ⟨δ₃, hδ₃, hlow₃⟩ := continuous_on_line_pos_min
    (TauCeti.differentiableOn_jacobiPhiNegTwo_line (1 / 2) (1 / 2)) (by
      intro t ht
      simpa [add_div] using hne_tau_k 1 t ht)
  obtain ⟨δ₄, hδ₄, hlow₄⟩ := continuous_on_line_pos_min
    (TauCeti.differentiableOn_jacobiPhiNegTwo_line (1 / 2) 0) (by
      intro t ht
      simpa using hne_tau_k 0 t ht)
  set W₀ : ℝ := Real.exp (π / 2)
  have hW₀_pos : 0 < W₀ := Real.exp_pos _
  refine ⟨4 * (B₁ / δ₂ + W₀ * B₁ / δ₃ + W₀ * B₁ / δ₄), by positivity, fun t ht x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + I, by simp⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hof : UpperHalfPlane.ofComplex ((t : ℂ) + I) = τ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)
  have hy_abs := abs_le.mp hy
  have hw : ‖exp (2 * π * I * z)‖ ≤ W₀ := by
    rw [Complex.norm_exp, show (2 * π * I * z).re = -2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.1, Real.pi_pos])
  have h1 : ‖TauCeti.jacobiPhiNegTwo τ (z + 1 / 2)‖ ≤ B₁ := by
    have hz1 : z + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
      simp [z]
      ring
    rw [hz1]
    exact hB₁ t (x + 1 / 2) y (hy.trans (by norm_num))
  have h2 : ‖TauCeti.jacobiPhiNegTwo τ (z + ((τ : ℂ) + 1) / 2)‖ ≤ B₁ := by
    have hz2 : z + ((τ : ℂ) + 1) / 2 =
        ((x + (t + 1) / 2 : ℝ) : ℂ) + ((y + 1 / 2 : ℝ) : ℂ) * I := by
      simp [z, τ]
      ring
    rw [hz2]
    exact hB₁ t (x + (t + 1) / 2) (y + 1 / 2) (abs_le.mpr ⟨by linarith [hy_abs.1],
      by linarith [hy_abs.2]⟩)
  have h3 : ‖TauCeti.jacobiPhiNegTwo τ (z + (τ : ℂ) / 2)‖ ≤ B₁ := by
    have hz3 : z + (τ : ℂ) / 2 = ((x + t / 2 : ℝ) : ℂ) + ((y + 1 / 2 : ℝ) : ℂ) * I := by
      simp [z, τ]
      ring
    rw [hz3]
    exact hB₁ t (x + t / 2) (y + 1 / 2) (abs_le.mpr ⟨by linarith [hy_abs.1],
      by linarith [hy_abs.2]⟩)
  have hd₂ : δ₂ ≤ ‖TauCeti.jacobiPhiNegTwo τ (1 / 2)‖ := by
    simpa only [hof] using hlow₂ t ht
  have hd₃ : δ₃ ≤ ‖TauCeti.jacobiPhiNegTwo τ (((τ : ℂ) + 1) / 2)‖ := by
    have harg : (1 / 2 : ℂ) * ((t : ℂ) + I) + (1 / 2 : ℂ) = ((τ : ℂ) + 1) / 2 := by
      simp [τ]
      ring
    simpa only [hof, harg] using hlow₃ t ht
  have hd₄ : δ₄ ≤ ‖TauCeti.jacobiPhiNegTwo τ ((τ : ℂ) / 2)‖ := by
    have harg : (1 / 2 : ℂ) * ((t : ℂ) + I) + 0 = (τ : ℂ) / 2 := by
      simp [τ]
      ring
    simpa only [hof, harg] using hlow₄ t ht
  rw [TauCeti.jacobiPhiZero_def, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_div]
    exact div_le_div₀ hB₁_nn h1 hδ₂ hd₂
  · rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hw h2 (norm_nonneg _) hW₀_pos.le) hδ₃ hd₃
  · rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul hw h3 (norm_nonneg _) hW₀_pos.le) hδ₄ hd₄

private lemma weakJacobiZero_im_quarter_bounded {m : ℕ} (Ψ : TauCeti.weakJacobiSubmodule m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| ≤ 1 / 4 →
      ‖Ψ.1 ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let g := TauCeti.weakJacobiEquiv m Ψ
  have hline : Continuous fun t : ℝ ↦ (t : ℂ) + I := by fun_prop
  have hg_bd : ∀ j : Fin (m + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g j ⟨(t : ℂ) + I, by simp⟩‖ ≤ Cj := by
    intro j
    have hcont : Continuous fun t : ℝ ↦ g j ⟨(t : ℂ) + I, by simp⟩ := by
      have hcomp := (UpperHalfPlane.mdifferentiable_iff.mp (g j).holo').continuousOn.comp_continuous
        hline fun t ↦ by simp
      refine hcomp.congr fun t ↦ ?_
      exact congrArg (g j) (UpperHalfPlane.ext
        (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp))))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun t ht ↦ (hC t ht).trans (le_max_left _ _)⟩
  choose Cg hCg0 hCg using hg_bd
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := jacobiPhiNegTwo_im_one_upper
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := jacobiPhiZero_im_quarter_upper
  refine ⟨∑ j : Fin (m + 1), Cg j * B₁ ^ (j : ℕ) * B₂ ^ (m - (j : ℕ)),
    Finset.sum_nonneg fun j _ ↦ by
      have := hCg0 j
      positivity,
    fun t ht x y hy ↦ ?_⟩
  have hdecomp : Ψ.1 = (TauCeti.eichlerZagierMap m g).1 := by
    change Ψ.1 = (TauCeti.eichlerZagierMap m (TauCeti.weakJacobiEquiv m Ψ)).1
    rw [TauCeti.eichlerZagierMap_weakJacobiEquiv]
  rw [hdecomp, TauCeti.eichlerZagierMap_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hb₁ := hB₁ t x y (hy.trans (by norm_num))
  have hb₂ := hB₂ t ht x y hy
  exact mul_le_mul
    (mul_le_mul (hCg j t ht) (pow_le_pow_left₀ (norm_nonneg _) hb₁ (j : ℕ))
      (by positivity) (hCg0 j))
    (pow_le_pow_left₀ (norm_nonneg _) hb₂ (m - (j : ℕ)))
    (by positivity) (mul_nonneg (hCg0 j) (by positivity))

private lemma jacobiPhiNegTwo_im_quarter_lower :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (t x y : ℝ), |y| = 1 / 4 →
      δ₁ ≤ ‖TauCeti.jacobiPhiNegTwo ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ := by
  set r : ℝ := Real.exp (-2 * π) with hr_def
  set W : ℝ := Real.exp (π / 2) with hW_def
  set wmin : ℝ := Real.exp (-(π / 2)) with hwmin_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hW_pos : 0 < W := Real.exp_pos _
  have hwmin_pos : 0 < wmin := Real.exp_pos _
  have hr_lt1 : r < 1 :=
    (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]) : r < Real.exp (-π)).trans
      (exp_neg_pi_lt_half_aux.trans (by norm_num))
  have hrW_half : r * W ≤ 1 / 2 := by
    have heq : r * W = Real.exp (-(3 * π / 2)) := by
      simp only [hr_def, hW_def, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]) :
      Real.exp (-(3 * π / 2)) < Real.exp (-π)).le.trans exp_neg_pi_lt_half_aux.le
  set gap : ℝ := 1 - wmin
  have hgap_pos : 0 < gap := sub_pos.mpr exp_neg_half_pi_lt_one
  set Plow : ℝ := Real.exp (-2 * (r * W / (1 - r)))
  set Etop : ℝ := Real.exp (r / (1 - r))
  refine ⟨wmin * (gap * Plow * Plow) ^ 2 / Etop ^ 4, by positivity, fun t x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + I, by simp⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hqn : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ = r := by
    simp only [Function.Periodic.qParam, Complex.norm_exp, τ, hr_def]
    congr 1
    simp [Complex.mul_re]
  have hq_lt : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
    rw [hqn]
    exact hr_lt1
  have hy_abs := abs_le.mp hy.le
  have hw1 : ‖exp (2 * π * I * z)‖ ≤ W := by
    rw [Complex.norm_exp, show (2 * π * I * z).re = -2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.1, Real.pi_pos])
  have hw2 : ‖(exp (2 * π * I * z))⁻¹‖ ≤ W := by
    rw [← Complex.exp_neg, Complex.norm_exp,
      show (-(2 * π * I * z)).re = 2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.2, Real.pi_pos])
  have hw_pre : wmin ≤ ‖exp (-2 * π * I * z)‖ := by
    rw [Complex.norm_exp, show (-2 * π * I * z).re = 2 * π * y by simp [z, Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [hy_abs.1, Real.pi_pos])
  have h1w : gap ≤ ‖1 - exp (2 * π * I * z)‖ := by
    have hnorm_w : ‖exp (2 * π * I * z)‖ = Real.exp (-2 * π * y) := by
      rw [Complex.norm_exp]
      congr 1
      simp [z, Complex.mul_re]
    rcases abs_cases y with ⟨hy_eq, _⟩ | ⟨hy_eq, _⟩
    · have hy_val : y = 1 / 4 := by linarith
      have h1 : 1 - ‖exp (2 * π * I * z)‖ ≤ ‖1 - exp (2 * π * I * z)‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (exp (2 * π * I * z))
      have heq_w : ‖exp (2 * π * I * z)‖ = wmin := by
        rw [hnorm_w, hy_val, hwmin_def]
        congr 1
        ring
      linarith
    · have hy_val : y = -(1 / 4) := by linarith
      have h1 : ‖exp (2 * π * I * z)‖ - 1 ≤ ‖exp (2 * π * I * z) - 1‖ := by
        simpa using norm_sub_norm_le (exp (2 * π * I * z)) (1 : ℂ)
      rw [norm_sub_rev] at h1
      have heq_w : ‖exp (2 * π * I * z)‖ = W := by
        rw [hnorm_w, hy_val, hW_def]
        congr 1
        ring
      have hW_gt : 1 + gap ≤ W := by
        have hmul : wmin * W = 1 := by
          simp only [hwmin_def, hW_def, ← Real.exp_add]
          norm_num
        have hwmin_lt1 : wmin < 1 := exp_neg_half_pi_lt_one
        nlinarith
      linarith
  have hp1 : Plow ≤ ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * exp (2 * π * I * z))‖ :=
    norm_tprod_one_sub_ge_of_geom hr_pos.le hrW_half hr_lt1 hW_pos.le hqn.le hw1
  have hp2 :
      Plow ≤ ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * (exp (2 * π * I * z))⁻¹)‖ :=
    norm_tprod_one_sub_ge_of_geom hr_pos.le hrW_half hr_lt1 hW_pos.le hqn.le hw2
  have hden : ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ ≤ Etop := by
    simpa only [mul_one, norm_one, hqn] using TauCeti.norm_tprod_one_sub_pow_mul_le hq_lt (1 : ℂ)
  have htheta : gap * Plow * Plow ≤
      ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq_lt, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1w hp1 (by positivity) (norm_nonneg _)) hp2
      (by positivity) (by positivity)
  rw [TauCeti.jacobiPhiNegTwo_def, norm_div, norm_mul, norm_pow, norm_pow]
  have hnum : wmin * (gap * Plow * Plow) ^ 2 ≤
      ‖exp (-2 * π * I * z)‖ *
        ‖TauCeti.qTheta (𝕢 (1 : ℝ) (τ : ℂ)) (exp (2 * π * I * z))‖ ^ 2 :=
    mul_le_mul hw_pre (pow_le_pow_left₀ (by positivity) htheta 2) (by positivity)
      (norm_nonneg _)
  have hden_pos : 0 < ‖∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1))‖ ^ 4 :=
    pow_pos (norm_pos_iff.mpr (TauCeti.tprod_one_sub_pow_ne_zero hq_lt)) 4
  exact div_le_div₀ (by positivity) hnum hden_pos
    (pow_le_pow_left₀ (norm_nonneg _) hden 4)

private lemma weakJacobiForm_im_quarter_bounded {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ), |y| = 1 / 4 →
      ‖φ ⟨(t : ℂ) + I, by simp⟩ ((x : ℂ) + (y : ℂ) * I)‖ ≤ M := by
  let u : ℕ := (-k).toNat
  let B : ℕ := (k + 6 * (u : ℤ)).toNat
  have hwt : 2 * k + (u : ℤ) * 12 + (B : ℤ) * (-2 : ℤ) = 0 := by
    simp only [u, B]
    omega
  have hφ2 : TauCeti.IsWeakJacobiForm (2 * k) (2 * m) (fun τ z ↦ φ τ z * φ τ z) := by
    have h := isWeakJacobiForm_mul hφ hφ
    rwa [show k + k = 2 * k by ring, show m + m = 2 * m by ring] at h
  have hΔ : TauCeti.IsWeakJacobiForm 12 0 (fun τ _ ↦ ModularForm.discriminant τ) :=
    isHolomorphicJacobiForm_discriminant.isWeakJacobiForm
  have hΔu : TauCeti.IsWeakJacobiForm ((u : ℤ) * 12) (u * 0)
      (fun τ z ↦ (fun ξ _ ↦ ModularForm.discriminant ξ) τ z ^ u) :=
    isWeakJacobiForm_pow hΔ u
  have hNegB : TauCeti.IsWeakJacobiForm ((B : ℤ) * (-2)) (B * 1)
      (fun τ z ↦ TauCeti.jacobiPhiNegTwo τ z ^ B) :=
    isWeakJacobiForm_pow isWeakJacobiForm_jacobiPhiNegTwo B
  have hP := isWeakJacobiForm_mul hΔu hNegB
  simp only [mul_zero, zero_add, mul_one] at hP
  let Ψfun : ℍ → ℂ → ℂ := fun τ z ↦
    (φ τ z * φ τ z) * (ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B)
  have hΨ_wk : TauCeti.IsWeakJacobiForm 0 (2 * m + B) Ψfun := by
    have h := isWeakJacobiForm_mul hφ2 hP
    rw [show 2 * k + ((u : ℤ) * 12 + (B : ℤ) * (-2)) = 0 by linear_combination hwt] at h
    exact h
  let Ψ : TauCeti.weakJacobiSubmodule (2 * m + B) :=
    ⟨Ψfun, TauCeti.mem_weakJacobiSubmodule_iff.mpr
      ((TauCeti.isWeakJacobiForm_zero_iff (2 * m + B) Ψfun).mp hΨ_wk)⟩
  obtain ⟨MΨ, _, hMΨ⟩ := weakJacobiZero_im_quarter_bounded Ψ
  obtain ⟨δ₁, hδ₁, hlow₁⟩ := jacobiPhiNegTwo_im_quarter_lower
  obtain ⟨δΔ, hδΔ, hlowΔ⟩ := continuous_on_line_pos_min
    (UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo')
    (fun t _ ↦ by
      have hof : UpperHalfPlane.ofComplex ((t : ℂ) + I) = ⟨(t : ℂ) + I, by simp⟩ :=
        UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)
      change CuspForm.discriminant (UpperHalfPlane.ofComplex ((t : ℂ) + I)) ≠ 0
      rw [hof, CuspForm.coe_discriminant]
      exact ModularForm.discriminant_ne_zero _)
  set den : ℝ := δΔ ^ u * δ₁ ^ B
  have hden_pos : 0 < den := by positivity
  refine ⟨Real.sqrt (MΨ / den), Real.sqrt_nonneg _, fun t ht x y hy ↦ ?_⟩
  let τ : ℍ := ⟨(t : ℂ) + I, by simp⟩
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hof : UpperHalfPlane.ofComplex ((t : ℂ) + I) = τ :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simp)
  have hdΔ : δΔ ≤ ‖ModularForm.discriminant τ‖ := by
    have h := hlowΔ t ht
    change δΔ ≤ ‖CuspForm.discriminant (UpperHalfPlane.ofComplex ((t : ℂ) + I))‖ at h
    rwa [hof, CuspForm.coe_discriminant] at h
  have hd₁ : δ₁ ≤ ‖TauCeti.jacobiPhiNegTwo τ z‖ := hlow₁ t x y hy
  have hP_low : den ≤ ‖ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ hδΔ.le hdΔ u) (pow_le_pow_left₀ hδ₁.le hd₁ B)
      (by positivity) (by positivity)
  have hΨ_up : ‖Ψfun τ z‖ ≤ MΨ := hMΨ t ht x y hy.le
  have hsq_le : ‖φ τ z‖ ^ 2 ≤ MΨ / den := by
    rw [le_div_iff₀ hden_pos]
    calc ‖φ τ z‖ ^ 2 * den
        ≤ ‖φ τ z‖ ^ 2 * ‖ModularForm.discriminant τ ^ u * TauCeti.jacobiPhiNegTwo τ z ^ B‖ :=
          mul_le_mul_of_nonneg_left hP_low (sq_nonneg _)
      _ = ‖Ψfun τ z‖ := by simp only [Ψfun, norm_mul, sq]
      _ ≤ MΨ := hΨ_up
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq_le

/-- Exponential $\ell^1$ bound on the Fourier coefficients of every weak Jacobi form
(`\label{thm:eichler-zagier-2-2}`). -/
theorem weakJacobiCoeff_l1_bound {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      (∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖) ∧
      (∀ n : ℕ, ∑' l : ℤ, ‖c n l‖ ≤ C * R ^ n) := by
  obtain ⟨f, hf, hq⟩ := hc
  have hf_int : ∀ (n : ℕ) (z : ℂ),
      f n z * Real.exp (-2 * π * (n : ℝ)) =
        ∫ t in (0 : ℝ)..1, φ ⟨(t : ℂ) + I, by simp⟩ z *
          exp (-2 * π * I * (n : ℂ) * (t : ℂ)) := by
    intro n z
    let τhalf : ℍ := ⟨(1 / 2 : ℝ) * I, by simp⟩
    have hqhalf : ‖𝕢 (1 : ℝ) (τhalf : ℂ)‖ = Real.exp (-π) := by
      simp only [Function.Periodic.qParam, Complex.norm_exp, τhalf]
      congr 1
      simp [Complex.mul_re]
      ring
    obtain ⟨K, _, hKbd⟩ := exists_bound_summable (hq τhalf z).summable
    set μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let G : ℕ → ℝ → ℂ := fun j t ↦
      (f j z * 𝕢 (1 : ℝ) ((t : ℂ) + I) ^ j) * exp (-2 * π * I * (n : ℂ) * (t : ℂ))
    have hG_int : ∀ j : ℕ, Integrable (G j) μ := by
      intro j
      have hcont : Continuous (G j) := by
        dsimp only [G, Function.Periodic.qParam]
        fun_prop
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hq_norm : ∀ t : ℝ, ‖𝕢 (1 : ℝ) ((t : ℂ) + I)‖ = Real.exp (-2 * π) := by
      intro t
      simp only [Function.Periodic.qParam, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have hG_bd : ∀ (j : ℕ) (t : ℝ), ‖G j t‖ ≤ K * (Real.exp (-π)) ^ j := by
      intro j t
      simp only [G, norm_mul, norm_pow, hq_norm]
      have hexp1 : ‖exp (-2 * π * I * (n : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      rw [hexp1, mul_one, show Real.exp (-2 * π) = Real.exp (-π) * Real.exp (-π) by
        rw [← Real.exp_add]
        congr 1
        ring, mul_pow, ← mul_assoc]
      have hj := hKbd j
      rw [norm_mul, norm_pow, hqhalf] at hj
      exact mul_le_mul_of_nonneg_right hj (by positivity)
    have hG_sum : Summable fun j : ℕ ↦ ∫ t, ‖G j t‖ ∂μ := by
      have hlt1 : Real.exp (-π) < 1 :=
        exp_neg_pi_lt_half_aux.trans (by norm_num : (1 / 2 : ℝ) < 1)
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun j ↦ ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left K)
      calc ∫ t, ‖G j t‖ ∂μ ≤ ∫ _t, K * (Real.exp (-π)) ^ j ∂μ :=
            integral_mono (hG_int j).norm (integrable_const _) (hG_bd j)
        _ = K * (Real.exp (-π)) ^ j := by simp [μ, Measure.real, Real.volume_Ioc]
    have hG_pt : ∀ t : ℝ, ∑' j : ℕ, G j t =
        φ ⟨(t : ℂ) + I, by simp⟩ z * exp (-2 * π * I * (n : ℂ) * (t : ℂ)) :=
      fun t ↦ ((hq ⟨(t : ℂ) + I, by simp⟩ z).mul_right _).tsum_eq
    have hG_term : ∀ j : ℕ, ∫ t, G j t ∂μ =
        if j = n then f n z * Real.exp (-2 * π * (n : ℝ)) else 0 := by
      intro j
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hre : ∀ t : ℝ, G j t = (f j z * (Real.exp (-2 * π * (j : ℝ)) : ℂ)) *
          exp (2 * π * I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        intro t
        calc G j t
            = f j z * (exp ((j : ℂ) * (2 * π * I * ((t : ℂ) + I))) *
                exp (-2 * π * I * (n : ℂ) * (t : ℂ))) := by
              simp only [G, Function.Periodic.qParam, Complex.ofReal_one, div_one,
                ← Complex.exp_nat_mul]
              ring_nf
          _ = f j z * (exp ((-2 * π * (j : ℝ) : ℝ) : ℂ) *
                exp (2 * π * I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 2
              push_cast
              linear_combination 2 * π * (j : ℂ) * Complex.I_sq
          _ = (f j z * (Real.exp (-2 * π * (j : ℝ)) : ℂ)) *
                exp (2 * π * I * (((j : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
              rw [Complex.ofReal_exp]
              ring
      simp_rw [hre]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_unit]
      by_cases hjn : j = n
      · subst hjn
        simp
      · have hne : (j : ℤ) - (n : ℤ) ≠ 0 := by omega
        simp only [hjn, hne, ite_false, mul_zero]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h1 := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    simp_rw [hG_term, hG_pt] at h1
    rw [tsum_ite_eq] at h1
    exact h1
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := weakJacobiForm_im_quarter_bounded hφ
  have hf_bd : ∀ (n : ℕ) (x y : ℝ), |y| = 1 / 4 →
      ‖f n ((x : ℂ) + (y : ℂ) * I)‖ ≤ M₁ * (Real.exp (2 * π)) ^ n := by
    intro n x y hy
    have h1 := congrArg norm (hf_int n ((x : ℂ) + (y : ℂ) * I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hint_le : ‖f n ((x : ℂ) + (y : ℂ) * I)‖ * Real.exp (-2 * π * (n : ℝ)) ≤ M₁ := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁) fun t ht ↦ ?_).trans_eq
        (by norm_num)
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp,
        show (-2 * π * I * (n : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
      exact hM₁ t ⟨ht.1.le, ht.2⟩ x y hy
    have hexp_inv : (Real.exp (-2 * π * (n : ℝ)))⁻¹ = (Real.exp (2 * π)) ^ n := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * (n : ℝ))).ne' ‖f n _‖]
    exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  have hsum_geomZ : Summable fun l : ℤ ↦ (Real.exp (-(π / 2))) ^ l.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa only [Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le exp_neg_half_pi_lt_one,
      by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
        summable_geometric_of_lt_one (Real.exp_pos _).le exp_neg_half_pi_lt_one⟩
  have hc_decay : ∀ (n : ℕ) (l : ℤ),
      ‖c n l‖ ≤ M₁ * (Real.exp (2 * π)) ^ n * (Real.exp (-(π / 2))) ^ l.natAbs := by
    intro n l
    let y : ℝ := if 0 ≤ l then -(1 / 4) else 1 / 4
    have hy_eq : |y| = 1 / 4 := by
      simp only [y]
      split_ifs
      · norm_num
      · norm_num
    have h1 := congrArg norm (zFourier_coeff_integral (hf n) l y)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have hint_le : ‖c n l‖ * Real.exp (-2 * π * (l : ℝ) * y) ≤
        M₁ * (Real.exp (2 * π)) ^ n := by
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M₁ * (Real.exp (2 * π)) ^ n) fun x _ ↦ ?_).trans_eq (by norm_num)
      rw [norm_mul, Complex.norm_exp,
        show (-2 * π * I * (l : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re],
        Real.exp_zero, mul_one]
      exact hf_bd n x y hy_eq
    have hexp_inv : (Real.exp (-2 * π * (l : ℝ) * y))⁻¹ =
        (Real.exp (-(π / 2))) ^ l.natAbs := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1
      simp only [y]
      split_ifs with hl
      · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hl]
        ring
      · rw [← Int.cast_natCast, show (l.natAbs : ℤ) = -l by omega, Int.cast_neg]
        ring
    rw [← hexp_inv, ← mul_inv_cancel_right₀ (Real.exp_pos (-2 * π * (l : ℝ) * y)).ne' ‖c n l‖]
    exact mul_le_mul_of_nonneg_right hint_le (by positivity)
  let Sgeom : ℝ := ∑' l : ℤ, (Real.exp (-(π / 2))) ^ l.natAbs
  have hsn : ∀ n : ℕ, Summable fun l : ℤ ↦ ‖c n l‖ := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hc_decay n) (hsum_geomZ.mul_left _)
  refine ⟨M₁ * Sgeom, Real.exp (2 * π),
    mul_nonneg hM₁_nn (tsum_nonneg fun _ ↦ by positivity),
    Real.one_le_exp (by positivity), hsn, fun n ↦ ?_⟩
  calc ∑' l : ℤ, ‖c n l‖
      ≤ ∑' l : ℤ, (M₁ * (Real.exp (2 * π)) ^ n) * (Real.exp (-(π / 2))) ^ l.natAbs :=
        (hsn n).tsum_le_tsum (hc_decay n) (hsum_geomZ.mul_left _)
    _ = M₁ * Sgeom * (Real.exp (2 * π)) ^ n := by
        rw [tsum_mul_left]
        ring

/-- Every holomorphic Jacobi form admits a finite-support exponentially bounded Jacobi series
(`\label{thm:eichler-zagier-2-2}`). -/
theorem IsHolomorphicJacobiForm.exists_hasJacobiSeries {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (hφ : IsHolomorphicJacobiForm k m φ) :
    ∃ c : ℕ → ℤ → ℂ, TauCeti.HasJacobiSeries φ c := by
  obtain ⟨hwk, c, hc, hsupp⟩ := hφ
  obtain ⟨C, R, hC, hR, hcsum, hcbd⟩ := weakJacobiCoeff_l1_bound hwk hc
  obtain ⟨f, hf, hq⟩ := hc
  let B : ℕ → ℕ := fun n ↦ 2 * n * m
  have hB : ∀ (n : ℕ) (l : ℤ), B n < l.natAbs → c n l = 0 := by
    intro n l hl
    apply hsupp n l
    have hge : 2 * (n : ℤ) * (m : ℤ) + 1 ≤ (l.natAbs : ℤ) := by
      have hgeN : 2 * n * m + 1 ≤ l.natAbs := hl
      exact_mod_cast hgeN
    have hl_sq : (l.natAbs : ℤ) ^ 2 = l ^ 2 := by
      have hcases : (l.natAbs : ℤ) = l ∨ (l.natAbs : ℤ) = -l := by omega
      rcases hcases with h | h
      · rw [h]
      · rw [h]
        ring
    have hsq : (2 * (n : ℤ) * (m : ℤ) + 1) ^ 2 ≤ l ^ 2 := by
      rw [← hl_sq]
      exact pow_le_pow_left₀ (by positivity) hge 2
    have hnn : 0 ≤ (n : ℤ) * (m : ℤ) := by positivity
    nlinarith
  refine ⟨c, ⟨B, hB, C, R, hC, hR, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · exact ((hcsum n).sum_le_tsum _ fun _ _ ↦ norm_nonneg _).trans (hcbd n)
  · refine (hq τ z).congr_fun fun n ↦ ?_
    rw [(hf n z).tsum_eq]

private lemma weakJacobiCoeff_shift_core {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (lam r : ℤ) :
    let r' : ℤ := r + 2 * (m : ℤ) * lam
    let d : ℤ := lam * r + (m : ℤ) * lam ^ 2
    (∀ n : ℕ, (n : ℤ) + d < 0 → c n r = 0) ∧
    (∀ (n n' : ℕ), (n' : ℤ) = (n : ℤ) + d → c n' r' = c n r) := by
  intro r' d
  obtain ⟨C, R, hC, hR, hcsum, hcbd_sum⟩ := weakJacobiCoeff_l1_bound hφ hc
  have hcbd : ∀ (l : ℤ) (n : ℕ), ‖c n l‖ ≤ C * R ^ n := fun l n ↦
    ((hcsum n).le_tsum l fun _ _ ↦ norm_nonneg _).trans (hcbd_sum n)
  have hcontour : ∀ τ : ℍ, R * ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 →
      ∑' n : ℕ, c n r * 𝕢 (1 : ℝ) (τ : ℂ) ^ n =
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-d) * ∑' n : ℕ, c n r' * 𝕢 (1 : ℝ) (τ : ℂ) ^ n := by
    intro τ hτ
    have hR0 : 0 ≤ R := by linarith
    rw [← integral_weakJacobi_tsum hc hR0 hcsum hcbd_sum r τ hτ,
      ← integral_weakJacobi_tsum hc hR0 hcsum hcbd_sum r' τ hτ]
    let g : ℂ → ℂ := fun z ↦ φ τ z * exp (-2 * π * I * (r : ℂ) * z)
    have hg_diff : Differentiable ℂ g := (hφ.2.1 τ).mul (by fun_prop)
    have hg_per : ∀ z : ℂ, g (z + 1) = g z := by
      intro z
      have h1 := hφ.2.2.2.1 0 1 τ z
      simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, zero_pow two_ne_zero,
        mul_zero, Complex.exp_zero, one_mul] at h1
      simp only [g, h1, mul_add, mul_one, Complex.exp_add]
      have hexp : exp (-2 * π * I * (r : ℂ)) = 1 := by
        rw [show -2 * π * I * (r : ℂ) = ((-r : ℤ) : ℂ) * (2 * π * I) by
          push_cast
          ring, exp_int_mul_two_pi_mul_I]
      rw [hexp, mul_one]
    rw [← integral_periodic_shift_entire hg_diff hg_per ((lam : ℂ) * (τ : ℂ))]
    have hshift : ∀ x : ℝ, g ((x : ℂ) + (lam : ℂ) * (τ : ℂ)) =
        𝕢 (1 : ℝ) (τ : ℂ) ^ (-d) * (φ τ (x : ℂ) * exp (-2 * π * I * (r' : ℂ) * (x : ℂ))) := by
      intro x
      have hell := hφ.2.2.2.1 lam 0 τ (x : ℂ)
      simp only [Int.cast_zero, add_zero] at hell
      simp only [g, hell, Function.Periodic.qParam, Complex.ofReal_one, div_one,
        ← Complex.exp_int_mul]
      calc exp (-2 * π * I * (m : ℂ) * ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (x : ℂ))) *
              φ τ (x : ℂ) * exp (-2 * π * I * (r : ℂ) * ((x : ℂ) + (lam : ℂ) * (τ : ℂ)))
          = φ τ (x : ℂ) * (exp (-2 * π * I * (m : ℂ) *
                ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * (x : ℂ))) *
              exp (-2 * π * I * (r : ℂ) * ((x : ℂ) + (lam : ℂ) * (τ : ℂ)))) := by ring
        _ = φ τ (x : ℂ) * (exp (((-d : ℤ) : ℂ) * (2 * π * I * (τ : ℂ))) *
              exp (-2 * π * I * (r' : ℂ) * (x : ℂ))) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            simp only [d, r']
            push_cast
            ring
        _ = exp (((-d : ℤ) : ℂ) * (2 * π * I * (τ : ℂ))) *
              (φ τ (x : ℂ) * exp (-2 * π * I * (r' : ℂ) * (x : ℂ))) := by ring
    simp_rw [hshift, intervalIntegral.integral_const_mul]
  rcases le_or_gt 0 d with hd0 | hd0
  · set dN : ℕ := d.toNat
    have hd_eq : d = (dN : ℤ) := by omega
    have ⟨_, hsh⟩ := shifted_qSeries_eq_of_eq hC hR (hcbd r') (hcbd r) dN fun τ hτ ↦ by
      have hqne := Function.Periodic.qParam_ne_zero (h := (1 : ℝ)) (τ : ℂ)
      have h1 := congrArg (fun t ↦ 𝕢 (1 : ℝ) (τ : ℂ) ^ dN * t) (hcontour τ hτ)
      rw [hd_eq, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero dN hqne),
        one_mul] at h1
      exact h1.symm
    exact ⟨fun n hlt ↦ by omega, fun n n' hnn' ↦ by
      rw [show n' = n + dN by omega]
      exact hsh n⟩
  · set j : ℕ := (-d).toNat
    have hdj : d = -(j : ℤ) := by omega
    have ⟨hzero, hsh⟩ := shifted_qSeries_eq_of_eq hC hR (hcbd r) (hcbd r') j fun τ hτ ↦ by
      simpa [hdj, neg_neg, zpow_natCast] using hcontour τ hτ
    exact ⟨fun n hlt ↦ hzero n (by omega), fun n n' hnn' ↦ by
      rw [show n = n' + j by omega]
      exact (hsh n').symm⟩

/-- Negative elliptic-shift vanishing for weak Jacobi Fourier coefficients: if
$n + \lambda r + m \lambda^2 < 0$, then $c(n, r) = 0$ (`\label{thm:eichler-zagier-2-2}`). -/
theorem weakJacobiCoeff_eq_zero_of_shift_neg {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    {n : ℕ} {r lam : ℤ} (hlt : (n : ℤ) + (lam * r + (m : ℤ) * lam ^ 2) < 0) :
    c n r = 0 :=
  (weakJacobiCoeff_shift_core hφ hc lam r).1 n hlt

/-- Analytic proof of Eichler–Zagier elliptic periodicity: every weak Jacobi Fourier expansion
of $\varphi \in J_{k, m}^{\mathrm{wk}}$ satisfies `IsEllipticPeriodicCoeff k m c`
(`\label{thm:eichler-zagier-2-2}`). -/
theorem isEllipticPeriodicCoeff_of_isWeakJacobiForm {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    {c : ℕ → ℤ → ℂ}
    (hφ : TauCeti.IsWeakJacobiForm k m φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    IsEllipticPeriodicCoeff k m c := by
  refine ⟨fun n r ↦ ?_, fun n n' r r' lam hr' hn' ↦ ?_⟩
  · obtain ⟨f, hf, hq⟩ := hc
    have hexp_neg : TauCeti.IsWeakJacobiExpansion (fun τ z ↦ φ τ (-z))
        (fun j l ↦ c j (-l)) := by
      refine ⟨fun j z ↦ f j (-z), ?_, fun τ z ↦ hq τ (-z)⟩
      intro j z
      have h1 := (Equiv.neg ℤ).hasSum_iff.mpr (hf j (-z))
      refine h1.congr_fun fun l ↦ ?_
      simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
      congr 2
      ring
    have hexp_par : TauCeti.IsWeakJacobiExpansion (fun τ z ↦ (-1 : ℂ) ^ k * φ τ z)
        (fun j l ↦ (-1 : ℂ) ^ k * c j l) := by
      refine ⟨fun j z ↦ (-1 : ℂ) ^ k * f j z, ?_, ?_⟩
      · intro j z
        simpa [mul_assoc] using (hf j z).mul_left ((-1 : ℂ) ^ k)
      · intro τ z
        simpa [mul_assoc] using (hq τ z).mul_left ((-1 : ℂ) ^ k)
    have hfn_eq : (fun τ z ↦ φ τ (-z)) = fun τ z ↦ (-1 : ℂ) ^ k * φ τ z :=
      funext fun τ ↦ funext fun z ↦ isWeakJacobiForm_neg_z hφ τ z
    rw [hfn_eq] at hexp_neg
    exact congrFun (congrFun (hexp_neg.unique hexp_par) n) r
  · rw [hr']
    exact (weakJacobiCoeff_shift_core hφ hc lam r).2 n n' (by linear_combination hn')

/-- Eichler–Zagier Theorem 2.2 (discriminant and residue-class invariance): for $m > 0$ and
`IsEllipticPeriodicCoeff k m c`, equality $\Delta_m(n, r) = \Delta_m(n', r')$ together with
$2m \mid (r' - r)$ forces $c(n', r') = c(n, r)$ (`\label{thm:eichler-zagier-2-2}`). -/
theorem IsEllipticPeriodicCoeff.eq_of_jacobiDisc_eq {k : ℤ} {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hm : 0 < m) (hc : IsEllipticPeriodicCoeff k m c) {n n' : ℕ} {r r' : ℤ}
    (hD : jacobiDisc m n r = jacobiDisc m n' r') (hdvd : (2 * (m : ℤ)) ∣ (r' - r)) :
    c n' r' = c n r := by
  obtain ⟨lam, hlam⟩ := hdvd
  have hr' : r' = r + 2 * (m : ℤ) * lam := by linear_combination hlam
  have hshift := jacobiDiscInt_elliptic_shift (m : ℤ) (n : ℤ) r lam
  rw [← hr'] at hshift
  have heq : 4 * ((n : ℤ) + lam * r + (m : ℤ) * lam ^ 2) * (m : ℤ) - r' ^ 2 =
      4 * (n' : ℤ) * (m : ℤ) - r' ^ 2 := by
    calc 4 * ((n : ℤ) + lam * r + (m : ℤ) * lam ^ 2) * (m : ℤ) - r' ^ 2
        = jacobiDiscInt (m : ℤ) ((n : ℤ) + lam * r + (m : ℤ) * lam ^ 2) r' := rfl
      _ = jacobiDiscInt (m : ℤ) (n : ℤ) r := hshift
      _ = jacobiDisc m n r := rfl
      _ = jacobiDisc m n' r' := hD
      _ = 4 * (n' : ℤ) * (m : ℤ) - r' ^ 2 := rfl
  have h4m : 4 * (m : ℤ) ≠ 0 := by omega
  have hdiff : (4 * (m : ℤ)) * ((n' : ℤ) - ((n : ℤ) + lam * r + (m : ℤ) * lam ^ 2)) = 0 := by
    linear_combination -heq
  have hn' : (n' : ℤ) = (n : ℤ) + lam * r + (m : ℤ) * lam ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h4m)
  exact hc.2 n n' r r' lam hr' hn'

/-- Even-weight refinement of Eichler–Zagier Theorem 2.2: for $m > 0$ and `Even k`,
$\Delta_m(n, r) = \Delta_m(n', r')$ and $(2m \mid (r' - r) \lor 2m \mid (r' + r))$ imply
$c(n', r') = c(n, r)$ (`\label{thm:eichler-zagier-2-2}`). -/
theorem IsEllipticPeriodicCoeff.eq_of_jacobiDisc_eq_even {k : ℤ} {m : ℕ} {c : ℕ → ℤ → ℂ}
    (hm : 0 < m) (hk : Even k) (hc : IsEllipticPeriodicCoeff k m c) {n n' : ℕ} {r r' : ℤ}
    (hD : jacobiDisc m n r = jacobiDisc m n' r')
    (hdvd : (2 * (m : ℤ)) ∣ (r' - r) ∨ (2 * (m : ℤ)) ∣ (r' + r)) :
    c n' r' = c n r := by
  rcases hdvd with hsub | hadd
  · exact hc.eq_of_jacobiDisc_eq hm hD hsub
  · have hD_neg : jacobiDisc m n (-r) = jacobiDisc m n' r' := by
      rwa [jacobiDisc_neg]
    have hsub_neg : (2 * (m : ℤ)) ∣ (r' - (-r)) := by
      rwa [sub_neg_eq_add]
    have h1 := hc.eq_of_jacobiDisc_eq hm hD_neg hsub_neg
    obtain ⟨j, rfl⟩ := hk
    have hpow : (-1 : ℂ) ^ (j + j) = 1 := by
      rw [← two_mul, zpow_mul]
      norm_num
    rw [h1, hc.1 n r, hpow, one_mul]

/-! ### 2. Index-$1$ Pure Discriminant Theorem, Odd-Weight Vanishing, Cusp Forms & Sharpness -/

/-- At index $m = 1$, equality $\Delta_1(n, r) = \Delta_1(n', r')$ automatically forces
$2 \mid (r' - r)$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem two_dvd_sub_of_jacobiDisc_one_eq {n n' : ℕ} {r r' : ℤ}
    (hD : jacobiDisc 1 n r = jacobiDisc 1 n' r') :
    (2 : ℤ) ∣ (r' - r) := by
  simp only [jacobiDisc_def, Nat.cast_one, mul_one] at hD
  rcases Int.even_or_odd r with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rcases Int.even_or_odd r' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨b - a, by ring⟩
    · exfalso
      have hmod : (4 * (n : ℤ) - (a + a) ^ 2) % 4 =
          (4 * (n' : ℤ) - (2 * b + 1) ^ 2) % 4 := congrArg (· % 4) hD
      have h1 : 4 * (n : ℤ) - (a + a) ^ 2 = 4 * ((n : ℤ) - a ^ 2) := by ring
      have h2 : 4 * (n' : ℤ) - (2 * b + 1) ^ 2 = 4 * ((n' : ℤ) - b ^ 2 - b) - 1 := by ring
      rw [h1, h2] at hmod
      omega
  · rcases Int.even_or_odd r' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exfalso
      have hmod : (4 * (n : ℤ) - (2 * a + 1) ^ 2) % 4 =
          (4 * (n' : ℤ) - (b + b) ^ 2) % 4 := congrArg (· % 4) hD
      have h1 : 4 * (n : ℤ) - (2 * a + 1) ^ 2 = 4 * ((n : ℤ) - a ^ 2 - a) - 1 := by ring
      have h2 : 4 * (n' : ℤ) - (b + b) ^ 2 = 4 * ((n' : ℤ) - b ^ 2) := by ring
      rw [h1, h2] at hmod
      omega
    · exact ⟨b - a, by ring⟩

/-- Index-$1$ pure discriminant theorem: for `IsEllipticPeriodicCoeff k 1 c`, $c(n, r)$ depends
solely on $4n - r^2$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem IsEllipticPeriodicCoeff.eq_of_jacobiDisc_one_eq {k : ℤ} {c : ℕ → ℤ → ℂ}
    (hc : IsEllipticPeriodicCoeff k 1 c) {n n' : ℕ} {r r' : ℤ}
    (hD : jacobiDisc 1 n r = jacobiDisc 1 n' r') :
    c n' r' = c n r := by
  have hdvd : (2 * ((1 : ℕ) : ℤ)) ∣ (r' - r) := by
    simpa using two_dvd_sub_of_jacobiDisc_one_eq hD
  exact hc.eq_of_jacobiDisc_eq Nat.one_pos hD hdvd

/-- Odd-weight vanishing for index-$1$ elliptic-periodic coefficient tables
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem IsEllipticPeriodicCoeff.eq_zero_of_odd_index_one {k : ℤ} {c : ℕ → ℤ → ℂ}
    (hk : Odd k) (hc : IsEllipticPeriodicCoeff k 1 c) :
    c = 0 := by
  funext n r
  simp only [Pi.zero_apply]
  have heq : c n (-r) = c n r :=
    hc.eq_of_jacobiDisc_one_eq (jacobiDisc_neg 1 n r).symm
  obtain ⟨j, rfl⟩ := hk
  have hpow : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  have hpar := hc.1 n r
  rw [heq, hpow, neg_one_mul] at hpar
  linear_combination hpar / 2

/-- Every odd-weight index-$1$ weak Jacobi form vanishes identically
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem eq_zero_of_odd_isWeakJacobiForm_one {k : ℤ} {φ : ℍ → ℂ → ℂ}
    (hk : Odd k) (hφ : TauCeti.IsWeakJacobiForm k 1 φ) :
    φ = 0 := by
  obtain ⟨c, hc⟩ := hφ.2.2.2.2
  have hc0 : c = 0 :=
    (isEllipticPeriodicCoeff_of_isWeakJacobiForm hφ hc).eq_zero_of_odd_index_one hk
  subst hc0
  obtain ⟨f, hf, hq⟩ := hc
  have hf0 : ∀ (n : ℕ) (z : ℂ), f n z = 0 := by
    intro n z
    exact (hf n z).unique (by simp [hasSum_zero])
  funext τ z
  exact (hq τ z).unique (by simp [hf0, hasSum_zero])

/-- Every odd-weight index-$1$ holomorphic Jacobi form vanishes identically
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem eq_zero_of_odd_isHolomorphicJacobiForm_one {k : ℤ} {φ : ℍ → ℂ → ℂ}
    (hk : Odd k) (hφ : IsHolomorphicJacobiForm k 1 φ) :
    φ = 0 :=
  eq_zero_of_odd_isWeakJacobiForm_one hk hφ.isWeakJacobiForm

private lemma index_one_nonpos_disc_cases {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hwk : TauCeti.IsWeakJacobiForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    {n : ℕ} {r : ℤ} (hle : 4 * (n : ℤ) * ((1 : ℕ) : ℤ) ≤ r ^ 2) :
    c n r = 0 ∨ (∃ r₀ : ℤ, (r₀ = 0 ∨ r₀ = 1) ∧ 4 * (n : ℤ) - r ^ 2 = -(r₀ ^ 2) ∧
      c n r = c 0 r₀) := by
  have hper := isEllipticPeriodicCoeff_of_isWeakJacobiForm hwk hc
  let r₀ : ℤ := r % 2
  let μ : ℤ := -(r / 2)
  have hr₀_cases : r₀ = 0 ∨ r₀ = 1 := by
    have h0 : 0 ≤ r₀ := Int.emod_nonneg r (by norm_num)
    have h1 : r₀ < 2 := Int.emod_lt_of_pos r (by norm_num)
    omega
  have hr_decomp : r₀ = r + 2 * ((1 : ℕ) : ℤ) * μ := by
    dsimp only [r₀, μ]
    omega
  let N : ℤ := (n : ℤ) + μ * r + ((1 : ℕ) : ℤ) * μ ^ 2
  have hdisc : 4 * N - r₀ ^ 2 = 4 * (n : ℤ) - r ^ 2 := by
    dsimp only [N]
    rw [hr_decomp]
    push_cast
    ring
  have hr₀_sq : r₀ ^ 2 ≤ 1 := by
    rcases hr₀_cases with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  have hN_le : N ≤ 0 := by
    simp only [Nat.cast_one, mul_one] at hle
    omega
  rcases lt_or_eq_of_le hN_le with hN_lt | hN_eq
  · left
    exact weakJacobiCoeff_eq_zero_of_shift_neg hwk hc (lam := μ) (by
      dsimp only [N] at hN_lt
      linarith)
  · right
    have hshift := hper.2 n 0 r r₀ μ hr_decomp (by
      simp only [Nat.cast_zero]
      exact hN_eq.symm)
    refine ⟨r₀, hr₀_cases, ?_, hshift.symm⟩
    rw [← hdisc, hN_eq]
    ring

/-- Index-$1$ holomorphic criterion: $\varphi \in J_{k, 1}^{\mathrm{wk}}$ with coefficients $c$
lies in $J_{k, 1}$ iff $c(0, r) = 0$ for all $r \neq 0$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isHolomorphicJacobiForm_one_iff {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hwk : TauCeti.IsWeakJacobiForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    IsHolomorphicJacobiForm k 1 φ ↔ ∀ r : ℤ, r ≠ 0 → c 0 r = 0 := by
  refine ⟨fun ⟨_, c', hc', hsupp⟩ r hr ↦ ?_, fun h0 ↦ ⟨hwk, c, hc, fun n r hlt ↦ ?_⟩⟩
  · have hcc' := hc.unique hc'
    subst hcc'
    apply hsupp 0 r
    have hr_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    push_cast
    linarith
  · rcases index_one_nonpos_disc_cases hwk hc hlt.le with hc0 | ⟨r₀, _, hdisc, heq⟩
    · exact hc0
    · rw [heq]
      apply h0 r₀
      intro hr0
      rw [hr0] at hdisc
      simp only [Nat.cast_one, mul_one] at hlt
      omega

/-- Index-$1$ cusp criterion: $\varphi \in J_{k, 1}^{\mathrm{wk}}$ with coefficients $c$ lies in
$J_{k, 1}^{\mathrm{cusp}}$ iff $c(0, r) = 0$ for all $r \in \mathbb{Z}$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isJacobiCuspForm_one_iff {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hwk : TauCeti.IsWeakJacobiForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c) :
    IsJacobiCuspForm k 1 φ ↔ ∀ r : ℤ, c 0 r = 0 := by
  refine ⟨fun ⟨_, c', hc', hcusp⟩ r ↦ ?_, fun h0 ↦ ⟨hwk, c, hc, fun n r hle ↦ ?_⟩⟩
  · have hcc' := hc.unique hc'
    subst hcc'
    apply hcusp 0 r
    push_cast
    nlinarith [sq_nonneg r]
  · rcases index_one_nonpos_disc_cases hwk hc hle with hc0 | ⟨r₀, _, _, heq⟩
    · exact hc0
    · rw [heq]
      exact h0 r₀

/-- Sufficient criterion producing an index-$1$ Jacobi cusp form from $q^0$-vanishing
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isJacobiCuspForm_of_weak_index_one {k : ℤ} {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (hwk : TauCeti.IsWeakJacobiForm k 1 φ) (hc : TauCeti.IsWeakJacobiExpansion φ c)
    (h0 : ∀ r : ℤ, c 0 r = 0) :
    IsJacobiCuspForm k 1 φ :=
  (isJacobiCuspForm_one_iff hwk hc).mpr h0

/-- Eichler–Zagier weight-$10$, index-$1$ Jacobi cusp form
$\varphi_{10, 1}(\tau, z) = \Delta(\tau)\,\varphi_{-2, 1}(\tau, z)$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
def jacobiPhiTenOne (τ : ℍ) (z : ℂ) : ℂ :=
  ModularForm.discriminant τ * TauCeti.jacobiPhiNegTwo τ z

/-- Pointwise evaluation of `jacobiPhiTenOne`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem jacobiPhiTenOne_apply (τ : ℍ) (z : ℂ) :
    jacobiPhiTenOne τ z = ModularForm.discriminant τ * TauCeti.jacobiPhiNegTwo τ z :=
  rfl

/-- Eichler–Zagier weight-$12$, index-$1$ Jacobi cusp form
$\varphi_{12, 1}(\tau, z) = \Delta(\tau)\,\varphi_{0, 1}(\tau, z)$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
def jacobiPhiTwelveOne (τ : ℍ) (z : ℂ) : ℂ :=
  ModularForm.discriminant τ * TauCeti.jacobiPhiZero τ z

/-- Pointwise evaluation of `jacobiPhiTwelveOne`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem jacobiPhiTwelveOne_apply (τ : ℍ) (z : ℂ) :
    jacobiPhiTwelveOne τ z = ModularForm.discriminant τ * TauCeti.jacobiPhiZero τ z :=
  rfl

/-- Specialization $\varphi_{12, 1}(\tau, 0) = 12\,\Delta(\tau)$ along $z = 0$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem jacobiPhiTwelveOne_zero (τ : ℍ) :
    jacobiPhiTwelveOne τ 0 = 12 * ModularForm.discriminant τ := by
  rw [jacobiPhiTwelveOne_apply, TauCeti.jacobiPhiZero_zero, mul_comm]

/-- $\varphi_{10, 1} = \Delta \cdot \varphi_{-2, 1}$ is a Jacobi cusp form in
$J_{10, 1}^{\mathrm{cusp}}$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isJacobiCuspForm_phiTenOne :
    IsJacobiCuspForm 10 1 jacobiPhiTenOne := by
  obtain ⟨a, ha0, hΔexp⟩ := exists_isWeakJacobiExpansion_discriminant
  obtain ⟨c₂, hc₂⟩ := TauCeti.exists_hasJacobiSeries_jacobiPhiNegTwo
  have hwk : TauCeti.IsWeakJacobiForm 10 1 jacobiPhiTenOne :=
    isWeakJacobiForm_mul isHolomorphicJacobiForm_discriminant.isWeakJacobiForm
      isWeakJacobiForm_jacobiPhiNegTwo
  have hexp := isWeakJacobiExpansion_mul hΔexp hc₂.isWeakJacobiExpansion
  refine isJacobiCuspForm_of_weak_index_one hwk hexp fun r ↦ ?_
  simp [ha0]

/-- $\varphi_{10, 1}$ is a holomorphic Jacobi form in $J_{10, 1}$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isHolomorphicJacobiForm_phiTenOne :
    IsHolomorphicJacobiForm 10 1 jacobiPhiTenOne :=
  isJacobiCuspForm_phiTenOne.isHolomorphicJacobiForm

/-- Membership of $\varphi_{10, 1}$ in `jacobiCuspSubmodule 10 1`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem phiTenOne_mem_jacobiCuspSubmodule :
    jacobiPhiTenOne ∈ jacobiCuspSubmodule 10 1 := by
  rw [mem_jacobiCuspSubmodule_iff]
  exact isJacobiCuspForm_phiTenOne

/-- $\varphi_{10, 1}$ is non-zero (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem jacobiPhiTenOne_ne_zero : jacobiPhiTenOne ≠ 0 := by
  intro h0
  have hval := congrFun (congrFun h0 UpperHalfPlane.I) (1 / 2 : ℂ)
  simp only [jacobiPhiTenOne_apply, Pi.zero_apply] at hval
  have hΔ : ModularForm.discriminant UpperHalfPlane.I ≠ 0 :=
    ModularForm.discriminant_ne_zero UpperHalfPlane.I
  have hphi : TauCeti.jacobiPhiNegTwo UpperHalfPlane.I (1 / 2) ≠ 0 := by
    intro hp
    obtain ⟨a, b, hab⟩ := (TauCeti.jacobiPhiNegTwo_eq_zero_iff UpperHalfPlane.I (1 / 2)).mp hp
    have him := congrArg Complex.im hab
    have ha0 : a = 0 := by
      have him' : (0 : ℝ) = (a : ℝ) * 1 := by
        simpa [one_div, Complex.inv_im, Complex.add_im, Complex.mul_im] using him
      rw [mul_one] at him'
      exact_mod_cast him'.symm
    subst ha0
    have hre := congrArg Complex.re hab
    have hb2 : (1 : ℝ) = 2 * (b : ℝ) := by
      have h12 : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
      simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re] at hre
      linarith
    have hbZ : (1 : ℤ) = 2 * b := by exact_mod_cast hb2
    omega
  exact mul_ne_zero hΔ hphi hval

/-- $\varphi_{12, 1} = \Delta \cdot \varphi_{0, 1}$ is a Jacobi cusp form in
$J_{12, 1}^{\mathrm{cusp}}$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isJacobiCuspForm_phiTwelveOne :
    IsJacobiCuspForm 12 1 jacobiPhiTwelveOne := by
  obtain ⟨a, ha0, hΔexp⟩ := exists_isWeakJacobiExpansion_discriminant
  obtain ⟨c₂, hc₂⟩ := TauCeti.exists_hasJacobiSeries_jacobiPhiZero
  have hphi0 : TauCeti.IsWeakJacobiForm 0 1 TauCeti.jacobiPhiZero :=
    (TauCeti.isWeakJacobiForm_zero_iff 1 TauCeti.jacobiPhiZero).mpr
      TauCeti.isWeakJacobiFormZero_jacobiPhiZero
  have hwk : TauCeti.IsWeakJacobiForm 12 1 jacobiPhiTwelveOne :=
    isWeakJacobiForm_mul isHolomorphicJacobiForm_discriminant.isWeakJacobiForm hphi0
  have hexp := isWeakJacobiExpansion_mul hΔexp hc₂.isWeakJacobiExpansion
  refine isJacobiCuspForm_of_weak_index_one hwk hexp fun r ↦ ?_
  simp [ha0]

/-- Membership of $\varphi_{12, 1}$ in `jacobiCuspSubmodule 12 1`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem phiTwelveOne_mem_jacobiCuspSubmodule :
    jacobiPhiTwelveOne ∈ jacobiCuspSubmodule 12 1 := by
  rw [mem_jacobiCuspSubmodule_iff]
  exact isJacobiCuspForm_phiTwelveOne

/-- $\varphi_{12, 1}$ is non-zero (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem jacobiPhiTwelveOne_ne_zero : jacobiPhiTwelveOne ≠ 0 := by
  intro h0
  have hval := congrFun (congrFun h0 UpperHalfPlane.I) 0
  rw [jacobiPhiTwelveOne_zero, Pi.zero_apply] at hval
  exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero UpperHalfPlane.I) hval

/-- Explicit index-$4$ elliptic-periodic coefficient witness demonstrating sharpness of the
residue hypothesis $2m \mid (r' - r)$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
def sharpModFourCoeff (n : ℕ) (r : ℤ) : ℂ :=
  if jacobiDisc 4 n r = 16 ∧ (8 : ℤ) ∣ r then 1 else 0

/-- Evaluation `sharpModFourCoeff 1 0 = 1` (`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem sharpModFourCoeff_one_zero : sharpModFourCoeff 1 0 = 1 := by
  simp [sharpModFourCoeff, jacobiDisc_def]

/-- Evaluation `sharpModFourCoeff 2 4 = 0` (`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem sharpModFourCoeff_two_four : sharpModFourCoeff 2 4 = 0 := by
  simp [sharpModFourCoeff, jacobiDisc_def]

/-- `sharpModFourCoeff` satisfies `IsEllipticPeriodicCoeff (2 * j) 4` for every $j \in \mathbb{Z}$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isEllipticPeriodicCoeff_sharpModFour (j : ℤ) :
    IsEllipticPeriodicCoeff (2 * j) 4 sharpModFourCoeff := by
  refine ⟨fun n r ↦ ?_, fun n n' r r' lam hr' hn' ↦ ?_⟩
  · have hpow : (-1 : ℂ) ^ (2 * j) = 1 := by
      rw [zpow_mul]
      norm_num
    rw [hpow, one_mul]
    simp only [sharpModFourCoeff, jacobiDisc_neg, dvd_neg]
  · have hD := jacobiDisc_elliptic_shift (m := 4) hr' hn'
    have hdvd : ((8 : ℤ) ∣ r') ↔ ((8 : ℤ) ∣ r) := by
      have heq : r' = r + 8 * lam := by linear_combination hr'
      rw [heq]
      exact ⟨fun h ↦ (Int.dvd_add_left (dvd_mul_right 8 lam)).mp h,
        fun h ↦ dvd_add h (dvd_mul_right 8 lam)⟩
    simp only [sharpModFourCoeff, hD, hdvd]

/-- Sharpness of the congruence condition in Eichler–Zagier Theorem 2.2 at index $m = 4$:
$\Delta_4(1, 0) = 16 = \Delta_4(2, 4)$, yet `sharpModFourCoeff 1 0 ≠ sharpModFourCoeff 2 4`
because $8 \nmid (4 - 0)$ (`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem sharpModFourCoeff_one_zero_ne_two_four :
    jacobiDisc 4 1 0 = jacobiDisc 4 2 4 ∧
      ¬ ((2 * ((4 : ℕ) : ℤ)) ∣ ((4 : ℤ) - 0)) ∧
      sharpModFourCoeff 1 0 ≠ sharpModFourCoeff 2 4 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [sharpModFourCoeff_one_zero, sharpModFourCoeff_two_four]
  exact one_ne_zero

/-- Explicit odd-weight ($k = 1$), index-$2$ elliptic-periodic coefficient table showing that
odd-weight vanishing fails as soon as $m \ge 2$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
def oddIndexTwoCoeff : ℕ → ℤ → ℂ :=
  fun _ r ↦ if r % 4 = 1 then 1 else if r % 4 = 3 then -1 else 0

/-- Evaluation `oddIndexTwoCoeff n 1 = 1` (`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem oddIndexTwoCoeff_apply_one (n : ℕ) : oddIndexTwoCoeff n 1 = 1 := by
  simp [oddIndexTwoCoeff]

/-- Evaluation `oddIndexTwoCoeff n (-1) = -1`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
@[simp]
theorem oddIndexTwoCoeff_apply_neg_one (n : ℕ) : oddIndexTwoCoeff n (-1) = -1 := by
  have h1 : ((-1 : ℤ) % 4) = 3 := by decide
  simp [oddIndexTwoCoeff, h1]

/-- `oddIndexTwoCoeff` is elliptic-periodic of odd weight $k = 1$ and index $m = 2$
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem isEllipticPeriodicCoeff_oddIndexTwo :
    IsEllipticPeriodicCoeff 1 2 oddIndexTwoCoeff := by
  refine ⟨fun n r ↦ ?_, fun n n' r r' lam hr' _ ↦ ?_⟩
  · rw [zpow_one, neg_one_mul]
    simp only [oddIndexTwoCoeff]
    have hmod_bounds : 0 ≤ r % 4 ∧ r % 4 < 4 :=
      ⟨Int.emod_nonneg r (by norm_num), Int.emod_lt_of_pos r (by norm_num)⟩
    have hcases : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hn0 : (-r) % 4 = 0 := by omega
      simp [h0, hn0]
    · have hn1 : (-r) % 4 = 3 := by omega
      simp [h1, hn1]
    · have hn2 : (-r) % 4 = 2 := by omega
      simp [h2, hn2]
    · have hn3 : (-r) % 4 = 1 := by omega
      simp [h3, hn3]
  · have hmod : r' % 4 = r % 4 := by
      have heq : r' = r + 4 * lam := by
        simp only [Nat.cast_ofNat] at hr'
        linear_combination hr'
      rw [heq, Int.add_mul_emod_self_left]
    simp only [oddIndexTwoCoeff, hmod]

/-- Sharpness of odd-weight vanishing and sign congruence at index $m = 2$:
$\Delta_2(1, 1) = 7 = \Delta_2(1, -1)$, yet `oddIndexTwoCoeff 1 1 ≠ oddIndexTwoCoeff 1 (-1)`
(`\label{cor:index-one-vanishing-and-sharpness}`). -/
theorem oddIndexTwoCoeff_one_ne_neg_one :
    jacobiDisc 2 1 1 = jacobiDisc 2 1 (-1) ∧
      oddIndexTwoCoeff 1 1 ≠ oddIndexTwoCoeff 1 (-1) := by
  refine ⟨by decide, ?_⟩
  rw [oddIndexTwoCoeff_apply_one, oddIndexTwoCoeff_apply_neg_one]
  norm_num

end JacobiForm
