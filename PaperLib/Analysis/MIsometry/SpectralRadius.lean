module

public import PaperLib.Analysis.MIsometry.Basic
public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Spectral Radius, Norm Collapse, and Non-Normaloidity of $m$-Isometries

This module develops the binomial power expansion, asymptotic orbit behavior, spectral-radius
rigidity, and normaloid obstruction for $m$-isometries on Hilbert spaces, together with a
finite-dimensional `3`-isometry separation witness.

1. **Binomial power expansion and norm-squared formula** (over any `[RCLike 𝕜]`): for any bounded
   operator `T : H →L[𝕜] H`, `(T.adjoint ^ n) ∘L (T ^ n)` expands as
   `∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect j T`. When `T` is an $m$-isometry,
   this expansion truncates at `m` and yields the polynomial norm-squared representation
   `‖(T ^ n) x‖ ^ 2 = ∑ j ∈ Finset.range m, (n.choose j : ℝ) * RCLike.re ⟪aglerDefect j T x, x⟫_𝕜`.
2. **Norm-boundedness collapse and orbit divergence** (over any `[RCLike 𝕜]`): any norm-contractive
   (`‖T‖ ≤ 1`) $m$-isometry is an `Isometry`, whereas any non-isometric $m$-isometry admits a
   vector `x : H` whose orbit norms squared `‖(T ^ n) x‖ ^ 2` diverge to `+∞`.
3. **Agler–Stankus spectral-radius theorem, non-normaloidity, and non-scalability** (over `ℂ`):
   every $m$-isometry on a nontrivial complex Hilbert space has `spectralRadius ℂ T = 1`. It
   follows that no non-isometric $m$-isometry is normaloid and that no positive scalar multiple
   `α • T` with `α ≠ 1` can remain an $m'$-isometry.
4. **Finite-dimensional separation witness**: `ContinuousLinearMap.threeIsometry2Op` is an explicit
   nilpotent perturbation of the identity on `EuclideanSpace ℂ (Fin 2)` that is a `3`-isometry
   without being a `2`-isometry, an isometry, or normaloid.

## Main declarations

* `ContinuousLinearMap.adjoint_pow_comp_pow_eq_sum_aglerDefect`: exact binomial expansion of
  `(T.adjoint ^ n) ∘L (T ^ n)` in terms of `aglerDefect j T`.
* `ContinuousLinearMap.IsMIsometry.adjoint_pow_comp_pow_eq_sum`: truncated binomial expansion of
  `(T.adjoint ^ n) ∘L (T ^ n)` for an $m$-isometry `T`.
* `ContinuousLinearMap.IsMIsometry.norm_pow_apply_sq_eq_sum`: binomial norm-squared expansion for
  `‖(T ^ n) x‖ ^ 2`.
* `ContinuousLinearMap.IsMIsometry.isometry_of_norm_le_one`: every $m$-isometry with `‖T‖ ≤ 1` is
  an `Isometry`.
* `ContinuousLinearMap.exists_tendsto_norm_sq_atTop_of_isMIsometry_not_isometry`: orbit divergence
  for non-isometric $m$-isometries.
* `ContinuousLinearMap.spectralRadius_eq_one_of_isMIsometry`: `spectralRadius ℂ T = 1` for every
  $m$-isometry on a nontrivial complex Hilbert space.
* `ContinuousLinearMap.IsMIsometry.not_isNormaloid_of_not_isometry`: no non-isometric $m$-isometry
  is normaloid.
* `ContinuousLinearMap.IsMIsometry.eq_one_of_smul`: non-scalability of $m$-isometries.
* `ContinuousLinearMap.threeIsometry2Op`, `ContinuousLinearMap.threeIsometry2Op_def`,
  `ContinuousLinearMap.threeIsometry2Op_apply`,
  `ContinuousLinearMap.isMIsometry_three_threeIsometry2Op`,
  `ContinuousLinearMap.not_isMIsometry_two_threeIsometry2Op`,
  `ContinuousLinearMap.not_isometry_threeIsometry2Op`,
  `ContinuousLinearMap.not_isNormaloid_threeIsometry2Op`: finite-dimensional `3`-isometry
  witness on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology Polynomial

namespace ContinuousLinearMap

private lemma subsingleton_of_isMIsometry_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H} (h : IsMIsometry 0 T) :
    Subsingleton H := by
  have h10 : (1 : H →L[𝕜] H) = 0 := by simpa [isMIsometry_iff, aglerDefect_zero] using h
  refine subsingleton_iff.mpr fun x y ↦ ?_
  have hx : x = 0 := by simpa using congrArg (fun f : H →L[𝕜] H ↦ f x) h10
  have hy : y = 0 := by simpa using congrArg (fun f : H →L[𝕜] H ↦ f y) h10
  exact hx.trans hy.symm

private lemma tendsto_eval_atTop_of_nonneg_of_natDegree_pos {P : ℝ[X]}
    (hdeg : 0 < P.natDegree) (hnn : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ P.eval (n : ℝ)) atTop atTop := by
  have hdeg' : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hlc : 0 ≤ P.leadingCoeff := by
    by_contra hlt
    push Not at hlt
    have htend := ((-P).tendsto_atTop_of_leadingCoeff_nonneg (by simpa using hdeg')
      (by simp [hlt.le])).comp tendsto_natCast_atTop_atTop
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop 0).exists_forall_of_atTop
    have hneg := hN N le_rfl
    simp only [Function.comp_def, Polynomial.eval_neg] at hneg
    linarith [hnn N]
  exact (P.tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc).comp tendsto_natCast_atTop_atTop

/-! ### Section 1: Binomial Power Expansion, Norm Collapse, and Orbit Divergence -/

section BinomialAndCollapse

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Exact binomial expansion of `(T.adjoint ^ n) ∘L (T ^ n)` in terms of the Agler–Stankus
defect operators `aglerDefect j T`. -/
theorem adjoint_pow_comp_pow_eq_sum_aglerDefect (T : H →L[𝕜] H) (n : ℕ) :
    (T.adjoint ^ n) ∘L (T ^ n) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect j T := by
  induction n with
  | zero =>
      rw [pow_zero, pow_zero, ← mul_def, one_mul, Finset.range_one, Finset.sum_singleton,
        Nat.choose_self, Nat.cast_one, one_zsmul, aglerDefect_zero]
  | succ n ih =>
      have hstep : (T.adjoint ^ (n + 1)) ∘L (T ^ (n + 1)) =
          T.adjoint ∘L ((T.adjoint ^ n) ∘L (T ^ n)) ∘L T := by
        simp only [← mul_def, pow_succ' T.adjoint n, pow_succ T n, mul_assoc]
      have hdef : ∀ j : ℕ, T.adjoint ∘L aglerDefect j T ∘L T =
          aglerDefect j T + aglerDefect (j + 1) T := fun j ↦ by
        rw [aglerDefect_succ]; abel
      rw [hstep, ih]
      simp only [← mul_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      have hshift :
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℤ) • (T.adjoint * (aglerDefect j T * T)) =
          (∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect j T) +
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect (j + 1) T := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : T.adjoint * (aglerDefect j T * T) = aglerDefect j T + aglerDefect (j + 1) T := by
          simpa only [mul_def] using hdef j
        rw [hj, smul_add]
      rw [hshift]
      symm
      rw [Finset.sum_range_succ']
      have hpas :
          ∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ℤ) • aglerDefect (j + 1) T =
          (∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect (j + 1) T) +
            ∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℤ) • aglerDefect (j + 1) T := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_smul]
      rw [hpas]
      have hsplit :
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) • aglerDefect j T =
          (∑ j ∈ Finset.range (n + 1), (n.choose (j + 1) : ℤ) • aglerDefect (j + 1) T) +
            ((n + 1).choose 0 : ℤ) • aglerDefect 0 T := by
        nth_rw 1 [Finset.sum_range_succ']
        rw [Finset.sum_range_succ (fun j ↦ (n.choose (j + 1) : ℤ) • aglerDefect (j + 1) T) n,
          Nat.choose_succ_self, Nat.cast_zero, zero_zsmul, add_zero,
          Nat.choose_zero_right, Nat.choose_zero_right]
      rw [hsplit]; abel

/-- Truncated binomial expansion of `(T.adjoint ^ n) ∘L (T ^ n)` for an $m$-isometry `T`. -/
theorem IsMIsometry.adjoint_pow_comp_pow_eq_sum {m : ℕ} {T : H →L[𝕜] H} (hT : IsMIsometry m T)
    (n : ℕ) :
    (T.adjoint ^ n) ∘L (T ^ n) =
      ∑ j ∈ Finset.range m, (n.choose j : ℤ) • aglerDefect j T := by
  rw [adjoint_pow_comp_pow_eq_sum_aglerDefect]
  rcases le_or_gt (n + 1) m with hnm | hmn
  · refine Finset.sum_subset (Finset.range_mono hnm) fun j hj hj' ↦ ?_
    rw [Finset.mem_range] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_zsmul]
  · symm
    refine Finset.sum_subset (Finset.range_mono hmn.le) fun j hj hj' ↦ ?_
    rw [Finset.mem_range, not_lt] at hj'
    have h0 : aglerDefect j T = 0 := (isMIsometry_iff j T).mp (hT.mono hj')
    rw [h0, smul_zero]

/-- Binomial norm-squared expansion `‖(T ^ n) x‖ ^ 2` for an $m$-isometry `T` over `[RCLike 𝕜]`. -/
theorem IsMIsometry.norm_pow_apply_sq_eq_sum {m : ℕ} {T : H →L[𝕜] H} (hT : IsMIsometry m T)
    (n : ℕ) (x : H) :
    ‖(T ^ n) x‖ ^ 2 =
      ∑ j ∈ Finset.range m, (n.choose j : ℝ) * RCLike.re ⟪aglerDefect j T x, x⟫_𝕜 := by
  have h1 : RCLike.re ⟪((T.adjoint ^ n) ∘L (T ^ n)) x, x⟫_𝕜 = ‖(T ^ n) x‖ ^ 2 := by
    rw [comp_apply, ← adjoint_pow, adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [← h1, hT.adjoint_pow_comp_pow_eq_sum n, sum_apply, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, ← Int.cast_smul_eq_zsmul 𝕜, inner_smul_left, ← RCLike.ofReal_intCast,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, Int.cast_natCast]

/-- Any $m$-isometry `T` satisfying `‖T‖ ≤ 1` collapses to an `Isometry`. -/
theorem IsMIsometry.isometry_of_norm_le_one {m : ℕ} {T : H →L[𝕜] H} (hT : IsMIsometry m T)
    (hnorm : ‖T‖ ≤ 1) : Isometry T := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton H := subsingleton_of_isMIsometry_zero hT
    exact AddMonoidHomClass.isometry_of_norm T fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, norm_zero]
  · rw [← isMIsometry_one_iff_isometry]
    refine (isMIsometry_iff_exists_polynomial le_rfl T).mpr fun x ↦ ?_
    obtain ⟨P, _, hPeval⟩ := (isMIsometry_iff_exists_polynomial hm T).mp hT x
    have hbdd : ∀ n : ℕ, P.eval (n : ℝ) ≤ ‖x‖ ^ 2 := fun n ↦ by
      rw [hPeval n]
      refine pow_le_pow_left₀ (norm_nonneg _)
        (((T ^ n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) ?_)) 2
      rcases eq_or_ne n 0 with rfl | hn
      · rw [pow_zero]; exact opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      · exact (norm_pow_le' T (by omega)).trans (pow_le_one₀ (norm_nonneg T) hnorm)
    have hdeg0 : P.natDegree = 0 := by
      by_contra hpos
      have htend := tendsto_eval_atTop_of_nonneg_of_natDegree_pos
        (Nat.pos_of_ne_zero hpos) fun n ↦ by rw [hPeval n]; exact sq_nonneg _
      obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (‖x‖ ^ 2)).exists_forall_of_atTop
      exact not_lt_of_ge (hbdd N) (hN N le_rfl)
    exact ⟨Polynomial.C (P.coeff 0), by simp, fun n ↦ by
      rw [← Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hPeval n]⟩

/-- Every non-isometric $m$-isometry admits a vector `x : H` with `‖(T ^ n) x‖ ^ 2 → +∞`. -/
theorem exists_tendsto_norm_sq_atTop_of_isMIsometry_not_isometry {m : ℕ} {T : H →L[𝕜] H}
    (hT : IsMIsometry m T) (hnot : ¬ Isometry T) :
    ∃ x : H, Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) atTop atTop := by
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : Subsingleton H := subsingleton_of_isMIsometry_zero hT
    exact hnot (AddMonoidHomClass.isometry_of_norm T fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, norm_zero])
  have hex : ∃ x : H, ‖T x‖ ^ 2 ≠ ‖x‖ ^ 2 := by
    by_contra hall
    push Not at hall
    apply hnot
    refine AddMonoidHomClass.isometry_of_norm T fun x ↦ ?_
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hall x)
  obtain ⟨x, hx⟩ := hex
  obtain ⟨P, _, hPeval⟩ := (isMIsometry_iff_exists_polynomial hm T).mp hT x
  have hdeg_pos : 0 < P.natDegree := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    apply hx
    have h0' := hPeval 0
    have h1' := hPeval 1
    rw [hPC, Polynomial.eval_C] at h0' h1'
    simp only [pow_zero, one_apply_eq_self] at h0'
    simp only [pow_one] at h1'
    exact h1'.symm.trans h0'
  refine ⟨x, ?_⟩
  simp_rw [← hPeval]
  exact tendsto_eval_atTop_of_nonneg_of_natDegree_pos hdeg_pos fun n ↦ by
    rw [hPeval n]; exact sq_nonneg _

end BinomialAndCollapse

/-! ### Section 2: Spectral Radius, Non-Normaloidity, and Non-Scalability -/

section SpectralRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma tendsto_norm_pow_one_div_toReal (T : H →L[ℂ] H) :
    Tendsto (fun n : ℕ ↦ ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ T).toReal) := by
  have hspec_ne_top : spectralRadius ℂ T ≠ ⊤ :=
    ((spectralRadius_le_nnNorm T).trans_lt ENNReal.coe_lt_top).ne
  have hto := (ENNReal.tendsto_toReal hspec_ne_top).comp
    (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius T)
  refine hto.congr fun n ↦ ?_
  change ((‖T ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))).toReal = ‖T ^ n‖ ^ (1 / (n : ℝ))
  rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnNorm]

/-- **Agler–Stankus spectral-radius theorem**: every $m$-isometry on a nontrivial complex Hilbert
space has spectral radius `1`. -/
theorem spectralRadius_eq_one_of_isMIsometry [Nontrivial H] {m : ℕ} {T : H →L[ℂ] H}
    (hT : IsMIsometry m T) : spectralRadius ℂ T = 1 := by
  have hm : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : Subsingleton H := subsingleton_of_isMIsometry_zero hT
    exact false_of_nontrivial_of_subsingleton H
  have hspec_ne_top : spectralRadius ℂ T ≠ ⊤ :=
    ((spectralRadius_le_nnNorm T).trans_lt ENNReal.coe_lt_top).ne
  have hlim := tendsto_norm_pow_one_div_toReal T
  have hle_one : spectralRadius ℂ T ≤ 1 := by
    let C : ℝ := ∑ j ∈ Finset.range m, ‖aglerDefect j T‖
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpow_le : ∀ n : ℕ, 1 ≤ n → ‖T ^ n‖ ^ 2 ≤ (C + 1) * (n : ℝ) ^ m := fun n hn ↦ by
      have hsq : ‖T ^ n‖ ^ 2 = ‖(T.adjoint ^ n) ∘L (T ^ n)‖ := by
        rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self (T ^ n), adjoint_pow]
      rw [hsq, hT.adjoint_pow_comp_pow_eq_sum n]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range m,
          ‖(n.choose j : ℤ) • aglerDefect j T‖ ≤ ‖aglerDefect j T‖ * (n : ℝ) ^ m := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [← Int.cast_smul_eq_zsmul ℂ, norm_smul, Int.cast_natCast, Complex.norm_natCast,
          mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hch : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        exact hch.trans (pow_le_pow_right₀ (by exact_mod_cast hn) hj.le)
      calc ∑ j ∈ Finset.range m, ‖(n.choose j : ℤ) • aglerDefect j T‖
          ≤ ∑ j ∈ Finset.range m, ‖aglerDefect j T‖ * (n : ℝ) ^ m := Finset.sum_le_sum hterm
        _ = C * (n : ℝ) ^ m := by rw [← Finset.sum_mul]
        _ ≤ (C + 1) * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hroot_le : ∀ n : ℕ, 1 ≤ n →
        ‖T ^ n‖ ^ (1 / (n : ℝ)) ≤
          (Real.sqrt (C + 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ ((m : ℝ) / 2) := by
      intro n hn
      have hsqrt_le : ‖T ^ n‖ ≤ Real.sqrt (C + 1) * (n : ℝ) ^ ((m : ℝ) / 2) := by
        have hsq : ‖T ^ n‖ ^ 2 ≤ (Real.sqrt (C + 1) * (n : ℝ) ^ ((m : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((n : ℝ) ^ ((m : ℝ) / 2)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg n),
            show ((m : ℝ) / 2) * (2 : ℕ) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
          exact hpow_le n hn
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      calc ‖T ^ n‖ ^ (1 / (n : ℝ))
          ≤ (Real.sqrt (C + 1) * (n : ℝ) ^ ((m : ℝ) / 2)) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow (norm_nonneg _) hsqrt_le (by positivity)
        _ = (Real.sqrt (C + 1)) ^ (1 / (n : ℝ)) *
              ((n : ℝ) ^ ((m : ℝ) / 2)) ^ (1 / (n : ℝ)) :=
            Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)
        _ = (Real.sqrt (C + 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ ((m : ℝ) / 2) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_mul (Nat.cast_nonneg n),
              mul_comm ((m : ℝ) / 2) _]
    have h1 : Tendsto (fun n : ℕ ↦ (Real.sqrt (C + 1)) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
      have hc : Real.sqrt (C + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hc0 := (Real.continuousAt_const_rpow hc).tendsto.comp h0
      rw [Real.rpow_zero] at hc0
      exact hc0
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ))) ^ ((m : ℝ) / 2)) atTop (𝓝 1) := by
      have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
        _root_.tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
      have hn2 := hn1.rpow_const (p := (m : ℝ) / 2) (Or.inl one_ne_zero)
      rw [Real.one_rpow] at hn2
      exact hn2
    have hprod : Tendsto (fun n : ℕ ↦
        (Real.sqrt (C + 1)) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ ((m : ℝ) / 2))
        atTop (𝓝 1) := by
      simpa only [mul_one] using h1.mul h2
    have htoReal : (spectralRadius ℂ T).toReal ≤ 1 :=
      le_of_tendsto_of_tendsto' hlim hprod fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact hroot_le n (Nat.pos_of_ne_zero hn)
    calc spectralRadius ℂ T = ENNReal.ofReal (spectralRadius ℂ T).toReal :=
          (ENNReal.ofReal_toReal hspec_ne_top).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal htoReal
      _ = 1 := ENNReal.ofReal_one
  have hone_le : 1 ≤ spectralRadius ℂ T := by
    by_contra hlt
    push Not at hlt
    have htoReal_lt : (spectralRadius ℂ T).toReal < 1 :=
      ((ENNReal.toReal_lt_toReal hspec_ne_top ENNReal.one_ne_top).mpr hlt).trans_eq
        ENNReal.toReal_one
    set r : ℝ := ((spectralRadius ℂ T).toReal + 1) / 2
    have h0le : 0 ≤ (spectralRadius ℂ T).toReal := ENNReal.toReal_nonneg
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr_gt : (spectralRadius ℂ T).toReal < r := by dsimp only [r]; linarith
    have hev : ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ^ (1 / (n : ℝ)) < r :=
      hlim.eventually (gt_mem_nhds hr_gt)
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hpow_lt : ∀ n ≥ max N 1, ‖(T ^ n) x‖ ^ 2 ≤ (r ^ 2) ^ n * ‖x‖ ^ 2 := fun n hn ↦ by
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hTn : ‖T ^ n‖ < r ^ n := by
        have h1 := Real.rpow_lt_rpow (by positivity) (hN n hnN) hn_pos
        rwa [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h1
      have hsq : ‖(T ^ n) x‖ ^ 2 ≤ (r ^ n * ‖x‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact ((T ^ n).le_opNorm x).trans (mul_le_mul_of_nonneg_right hTn.le (norm_nonneg x))
      calc ‖(T ^ n) x‖ ^ 2 ≤ (r ^ n * ‖x‖) ^ 2 := hsq
        _ = (r ^ 2) ^ n * ‖x‖ ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
    have hzero : Tendsto (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) atTop (𝓝 0) := by
      have hr2_lim : Tendsto (fun n : ℕ ↦ (r ^ 2) ^ n * ‖x‖ ^ 2) atTop (𝓝 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)
        simpa only [zero_mul] using h1.mul_const (‖x‖ ^ 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_atTop.mpr ⟨max N 1, hpow_lt⟩) hr2_lim
    obtain ⟨P, _, hPeval⟩ := (isMIsometry_iff_exists_polynomial hm T).mp hT x
    have hP0 : P.eval 0 = ‖x‖ ^ 2 := by simpa using hPeval 0
    rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg_pos
    · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc : P.coeff 0 = ‖x‖ ^ 2 := by rw [hPC, Polynomial.eval_C] at hP0; exact hP0
      have hev_eq : (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ 2) = fun _ ↦ ‖x‖ ^ 2 := by
        ext n; rw [← hPeval n, hPC, Polynomial.eval_C, hc]
      rw [hev_eq] at hzero
      have hx0 : ‖x‖ ^ 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
      exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))
    · have htend := tendsto_eval_atTop_of_nonneg_of_natDegree_pos hdeg_pos fun n ↦ by
        rw [hPeval n]; exact sq_nonneg _
      have hzero' : Tendsto (fun n : ℕ ↦ P.eval (n : ℝ)) atTop (𝓝 0) := by
        simpa only [hPeval] using hzero
      obtain ⟨K, hK1⟩ := (htend.eventually_gt_atTop 1).exists_forall_of_atTop
      obtain ⟨L, hL1⟩ := (hzero'.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
      have h1lt : 1 < P.eval ((max K L : ℕ) : ℝ) := hK1 (max K L) (le_max_left _ _)
      have hlt1 : P.eval ((max K L : ℕ) : ℝ) < 1 := hL1 (max K L) (le_max_right _ _)
      linarith
  exact le_antisymm hle_one hone_le

/-- No non-isometric $m$-isometry on a complex Hilbert space is normaloid. -/
theorem IsMIsometry.not_isNormaloid_of_not_isometry {m : ℕ} {T : H →L[ℂ] H}
    (hT : IsMIsometry m T) (hnot : ¬ Isometry T) : ¬ T.IsNormaloid := by
  intro hN
  have : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnot (AddMonoidHomClass.isometry_of_norm T fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, norm_zero])
  have hrad := spectralRadius_eq_one_of_isMIsometry hT
  have hnn : (‖T‖₊ : ℝ≥0∞) = 1 :=
    ((isNormaloid_iff_spectralRadius_eq_nnnorm T).mp hN).symm.trans hrad
  have h1 : ‖T‖₊ = 1 := ENNReal.coe_inj.mp hnn
  have hle : ‖T‖ ≤ 1 := by
    simpa [coe_nnNorm] using (congrArg NNReal.toReal h1).le
  exact hnot (hT.isometry_of_norm_le_one hle)

/-- Non-scalability of $m$-isometries on nontrivial complex Hilbert spaces: if both `T` and
`(α : ℂ) • T` are $m$-isometries (possibly of different orders) with `0 ≤ α`, then `α = 1`. -/
theorem IsMIsometry.eq_one_of_smul [Nontrivial H] {m m' : ℕ} {T : H →L[ℂ] H}
    (hT : IsMIsometry m T) {α : ℝ} (hα : 0 ≤ α) (hαT : IsMIsometry m' ((α : ℂ) • T)) :
    α = 1 := by
  have h1 := spectralRadius_eq_one_of_isMIsometry hT
  have h2 := spectralRadius_eq_one_of_isMIsometry hαT
  have hsmul : spectralRadius ℂ ((α : ℂ) • T) = ENNReal.ofReal α * spectralRadius ℂ T := by
    have hev : (fun n : ℕ ↦ ‖((α : ℂ) • T) ^ n‖ ^ (1 / (n : ℝ))) =ᶠ[atTop]
        fun n : ℕ ↦ α * ‖T ^ n‖ ^ (1 / (n : ℝ)) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      change ‖((α : ℂ) • T) ^ n‖ ^ (1 / (n : ℝ)) = α * ‖T ^ n‖ ^ (1 / (n : ℝ))
      rw [smul_pow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα,
        Real.mul_rpow (pow_nonneg hα n) (norm_nonneg _), ← Real.rpow_natCast α n,
        ← Real.rpow_mul hα, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hspec1 : spectralRadius ℂ T ≠ ⊤ :=
      ((spectralRadius_le_nnNorm T).trans_lt ENNReal.coe_lt_top).ne
    have hspec2 : spectralRadius ℂ ((α : ℂ) • T) ≠ ⊤ :=
      ((spectralRadius_le_nnNorm _).trans_lt ENNReal.coe_lt_top).ne
    have hl1 := tendsto_norm_pow_one_div_toReal T
    have hl2 := tendsto_norm_pow_one_div_toReal ((α : ℂ) • T)
    have heq_real : (spectralRadius ℂ ((α : ℂ) • T)).toReal = α * (spectralRadius ℂ T).toReal :=
      tendsto_nhds_unique (hl2.congr' hev) (hl1.const_mul α)
    calc spectralRadius ℂ ((α : ℂ) • T)
        = ENNReal.ofReal (spectralRadius ℂ ((α : ℂ) • T)).toReal :=
          (ENNReal.ofReal_toReal hspec2).symm
      _ = ENNReal.ofReal (α * (spectralRadius ℂ T).toReal) := by rw [heq_real]
      _ = ENNReal.ofReal α * ENNReal.ofReal (spectralRadius ℂ T).toReal := ENNReal.ofReal_mul hα
      _ = ENNReal.ofReal α * spectralRadius ℂ T := by rw [ENNReal.ofReal_toReal hspec1]
  rw [h1, h2, mul_one] at hsmul
  have hto := congrArg ENNReal.toReal hsmul
  simpa [ENNReal.toReal_ofReal hα] using hto.symm

end SpectralRadius

/-! ### Section 3: Finite-Dimensional `3`-Isometry Separation Witness -/

section Witnesses

/-- Concrete non-isometric `3`-isometry on `EuclideanSpace ℂ (Fin 2)`: the Jordan block
`1 + ⟨e₁, ·⟩ e₀`. -/
noncomputable def threeIsometry2Op :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  1 + (innerSL ℂ (EuclideanSpace.single 1 (1 : ℂ))).smulRight (EuclideanSpace.single 0 (1 : ℂ))

/-- Definitional unfolding lemma for `ContinuousLinearMap.threeIsometry2Op`. -/
theorem threeIsometry2Op_def :
    threeIsometry2Op =
      1 + (innerSL ℂ (EuclideanSpace.single 1 (1 : ℂ))).smulRight
        (EuclideanSpace.single 0 (1 : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `ContinuousLinearMap.threeIsometry2Op`. -/
@[simp]
theorem threeIsometry2Op_apply (x : EuclideanSpace ℂ (Fin 2)) :
    threeIsometry2Op x = x + x 1 • EuclideanSpace.single 0 (1 : ℂ) := by
  change x + ⟪EuclideanSpace.single 1 (1 : ℂ), x⟫_ℂ • EuclideanSpace.single 0 (1 : ℂ) = _
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma threeIsometry2Op_pow_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin 2)) :
    (threeIsometry2Op ^ n) x =
      x + (n : ℂ) • (innerSL ℂ (EuclideanSpace.single 1 (1 : ℂ))).smulRight
        (EuclideanSpace.single 0 (1 : ℂ)) x := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (innerSL ℂ e1).smulRight e0
  have he10 : ⟪e1, e0⟫_ℂ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left]
  have hS2 : S * S = 0 := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change S (S y) = 0
    simp only [S, smulRight_apply, innerSL_apply_apply, inner_smul_right, he10, mul_zero,
      zero_smul]
  have hpow : threeIsometry2Op ^ n = 1 + (n : ℂ) • S := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc threeIsometry2Op ^ (n + 1) = (threeIsometry2Op ^ n) * (1 + S) := by
            rw [pow_succ]; rfl
        _ = (1 + (n : ℂ) • S) * (1 + S) := by rw [ih]
        _ = 1 + (n : ℂ) • S + S + (n : ℂ) • (S * S) := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc]
            abel
        _ = 1 + ((n + 1 : ℕ) : ℂ) • S := by
            rw [hS2, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel
  rw [hpow, add_apply, smul_apply]
  rfl

/-- `threeIsometry2Op` is a `3`-isometry on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isMIsometry_three_threeIsometry2Op : IsMIsometry 3 threeIsometry2Op := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (innerSL ℂ e1).smulRight e0
  refine (isMIsometry_iff_exists_polynomial (by omega) threeIsometry2Op).mpr fun x ↦ ?_
  let p : ℝ[X] :=
    Polynomial.C (‖x‖ ^ 2) + Polynomial.C (2 * (⟪x, S x⟫_ℂ).re) * Polynomial.X +
      Polynomial.C (‖S x‖ ^ 2) * Polynomial.X ^ 2
  refine ⟨p, ?_, fun n ↦ ?_⟩
  · have h0 : (Polynomial.C (‖x‖ ^ 2) : ℝ[X]).natDegree < 3 := by simp
    have h1 : (Polynomial.C (2 * (⟪x, S x⟫_ℂ).re) * Polynomial.X : ℝ[X]).natDegree < 3 :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
    have h2 : (Polynomial.C (‖S x‖ ^ 2) * Polynomial.X ^ 2 : ℝ[X]).natDegree < 3 :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
    exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt h0 h1)) h2)
  · rw [threeIsometry2Op_pow_apply]
    change p.eval (n : ℝ) = ‖x + (n : ℂ) • S x‖ ^ 2
    rw [norm_add_sq (𝕜 := ℂ) x ((n : ℂ) • S x), inner_smul_right, RCLike.re_eq_complex_re,
      Complex.mul_re]
    simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, norm_smul,
      Complex.norm_natCast, mul_pow, p, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
    ring

/-- `threeIsometry2Op` is not a `2`-isometry on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isMIsometry_two_threeIsometry2Op : ¬ IsMIsometry 2 threeIsometry2Op := by
  intro h2
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have hpow : ∀ n : ℕ, ‖(threeIsometry2Op ^ n) e1‖ ^ 2 = 1 + (n : ℝ) ^ 2 := fun n ↦ by
    rw [threeIsometry2Op_pow_apply]
    have hSe1 : ((innerSL ℂ e1).smulRight e0) e1 = e0 := by
      simp [e0, e1]
    have horth : ⟪e1, (n : ℂ) • e0⟫_ℂ = 0 := by
      simp [e0, e1, inner_smul_right, EuclideanSpace.inner_single_left]
    rw [hSe1, norm_add_sq (𝕜 := ℂ), horth]
    simp [e0, e1, norm_smul]
  have hlin := h2.norm_sq_pow_two e1 2
  have h0 : ‖e1‖ ^ 2 = 1 := by
    simpa only [pow_zero, one_apply_eq_self, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] using hpow 0
  have h1 : ‖threeIsometry2Op e1‖ ^ 2 = 2 := by
    simpa only [pow_one, Nat.cast_one, one_pow, one_add_one_eq_two] using hpow 1
  have h2sq : ‖(threeIsometry2Op ^ 2) e1‖ ^ 2 = 5 := by
    simpa only [Nat.cast_ofNat] using (hpow 2).trans (by norm_num)
  rw [h2sq, h0, h1] at hlin
  norm_num at hlin

/-- `threeIsometry2Op` is not an `Isometry`. -/
theorem not_isometry_threeIsometry2Op : ¬ Isometry threeIsometry2Op := fun h1 ↦
  not_isMIsometry_two_threeIsometry2Op
    (((isMIsometry_one_iff_isometry threeIsometry2Op).mpr h1).mono (by omega))

/-- `threeIsometry2Op` is not normaloid. -/
theorem not_isNormaloid_threeIsometry2Op : ¬ threeIsometry2Op.IsNormaloid :=
  isMIsometry_three_threeIsometry2Op.not_isNormaloid_of_not_isometry not_isometry_threeIsometry2Op

end Witnesses

end ContinuousLinearMap
