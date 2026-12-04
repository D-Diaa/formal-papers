module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BharaliPoly

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Circular Average and Harmonic Lines for Bivariate Mixed Polynomials

Defines the discrete circular average `circAvgPoly k Q` of a pluriharmonic-free `2 * k`-homogeneous
`BivarMixedPoly` over the `2 * k`-th roots of unity (`primRoot2k k`), proves it is PSH,
nonnegative, circularly homogeneous (`u (ζ • z) = ‖ζ‖ ^ (2 * k) * u z`), and establishes the
harmonic-line equivalence: for `v ≠ 0`, `IsHarmonicOnComplexLine 2 P v ↔ u v = 0 ↔
∀ ζ, P (ζ • v) = 0`.
-/

@[expose] public section

open Filter Metric Set
open scoped BigOperators ComplexConjugate ContDiff Topology

namespace Complex

/-! ### Section 3: Discrete circular average `u` and harmonic-line characterization -/

section CircularAverage

/-- Diagonal `(k, k)`-bihomogeneous part of `Q : BivarMixedPoly`, keeping only monomials
with `a.1 + a.2.2.1 = k` and `a.2.1 + a.2.2.2 = k`. -/
noncomputable def circAvgPoly (k : ℕ) (Q : BivarMixedPoly) : BivarMixedPoly :=
  Q.filter fun a ↦ a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k

theorem circAvgPoly_apply (k : ℕ) (Q : BivarMixedPoly) (a : ℕ × ℕ × ℕ × ℕ) :
    circAvgPoly k Q a = if a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k then Q a else 0 := by
  simp [circAvgPoly, Finsupp.filter_apply]

/-- Primitive `(2 * k)`-th root of unity `ω = exp (2π i / (2k))`. -/
noncomputable def primRoot2k (k : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (2 * k : ℝ)) * I)

theorem norm_primRoot2k (k : ℕ) : ‖primRoot2k k‖ = 1 := by
  simpa [primRoot2k, mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (2 * k : ℝ))

theorem primRoot2k_pow_eq_exp (k j : ℕ) :
    primRoot2k k ^ j = Complex.exp ((((j : ℝ) * (2 * Real.pi / (2 * k : ℝ))) : ℂ) * I) := by
  rw [primRoot2k, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

theorem primRoot2k_pow_two_mul {k : ℕ} (hk : 1 ≤ k) : primRoot2k k ^ (2 * k) = 1 := by
  rw [primRoot2k_pow_eq_exp]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert Complex.exp_two_pi_mul_I using 2
  push_cast; field_simp [hk_ne]

/-- Geometric sum over `N`-th roots of unity: for `1 ≤ N` and `|d| < N`,
`∑ n < N, exp (d * (2π / N) * i) ^ n = if d = 0 then N else 0`. -/
theorem geom_sum_exp_root {N : ℕ} (hN : 1 ≤ N) (d : ℤ) (hd : |d| < (N : ℤ)) :
    (∑ n ∈ Finset.range N,
      Complex.exp ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ n) =
      if d = 0 then (N : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [ite_eq_right hd0]
    set r : ℂ := Complex.exp ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I)
    have hr_ne : r ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi : (q : ℂ) * (2 * Real.pi * I) = (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by
        push_cast; ring
      have him := congrArg Complex.im (hq.trans hpi)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero] at him
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
      have hdiv : (d : ℝ) / (N : ℝ) = (q : ℝ) :=
        mul_right_cancel₀ hpi_ne (by
          have : (d : ℝ) / (N : ℝ) * (2 * Real.pi) = (d : ℝ) * (2 * Real.pi / (N : ℝ)) := by ring
          linarith)
      have hdz : d = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hdiv
      rcases eq_or_ne q 0 with rfl | hq0
      · simp only [zero_mul] at hdz; exact hd0 hdz
      · have habs : (N : ℤ) ≤ |d| := by
          rw [hdz, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (N : ℤ))]
          have := Int.one_le_abs hq0
          nlinarith
        omega
    rw [geom_sum_eq hr_ne]
    have hrN : r ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (N : ℂ) * ((((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) =
          (d : ℂ) * (2 * Real.pi * I) := by
        push_cast; field_simp [hN_ne]
      rw [heq, Complex.exp_eq_one_iff]
      exact ⟨d, rfl⟩
    rw [hrN, sub_self, zero_div]

/-- For a `C²` real function `F : ℝ → ℝ`, its derivative `deriv F` is `C¹`. -/
theorem contDiff_deriv_of_two {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (deriv F) := by
  have heq : deriv F = fun t ↦ fderiv ℝ F t 1 := funext fun _ ↦ rfl
  rw [heq]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

/-- Second directional derivative via `fderiv` matches `iteratedDeriv 2` along the line. -/
theorem fderiv_fderiv_eq_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z v : E) :
    fderiv ℝ (fderiv ℝ g) z v v = iteratedDeriv 2 (fun t : ℝ ↦ g (z + t • v)) 0 := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ g (z + s • v)) (fderiv ℝ g (z + t • v) v) t :=
    fun t ↦ (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (z + s • v) v)
      (fderiv ℝ (fderiv ℝ g) z v v) 0 := by
    have hfd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) z).hasFDerivAt
    have hev : HasFDerivAt (fun x ↦ fderiv ℝ g x v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hfd
    rw [show z = z + (0 : ℝ) • v by simp] at hev
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, zero_smul, add_zero] using hev.comp_hasDerivAt 0 (hγ 0)
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s : ℝ ↦ g (z + s • v)) =
      fun t ↦ fderiv ℝ g (z + t • v) v from funext fun t ↦ (h1 t).deriv,
    h2.deriv]

private lemma geom_sum_primRoot2k {k : ℕ} (hk : 1 ≤ k) (m : ℤ) (hm : |m| < 2 * k) :
    (∑ j ∈ Finset.range (2 * k), (primRoot2k k ^ m) ^ j) =
      if m = 0 then (2 * k : ℂ) else 0 := by
  have harg : primRoot2k k ^ m =
      Complex.exp ((((m : ℝ) * (2 * Real.pi / ((2 * k : ℕ) : ℝ)) : ℝ) : ℂ) * I) := by
    rw [primRoot2k, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [harg]
  simpa using geom_sum_exp_root (N := 2 * k) (by omega) m (by exact_mod_cast hm)

/-- Exact discrete circular average identity: the average of `hermitianPart Q (ω^j • z)` over
`j ∈ Finset.range (2 * k)` equals `hermitianPart (circAvgPoly k Q) z`. -/
theorem hermitianPart_circAvgPoly_eq_avg {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (circAvgPoly k Q) z =
      (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (primRoot2k k ^ j • z) := by
  have hcmplx : mixedPolyEval (circAvgPoly k Q) z =
      ((1 / (2 * k : ℝ) : ℂ)) * ∑ j ∈ Finset.range (2 * k),
        mixedPolyEval Q (primRoot2k k ^ j • z) := by
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mixedPolyEval_def, Finsupp.sum]
    have hsum_eval : ∑ j ∈ Finset.range (2 * k), mixedPolyEval Q (primRoot2k k ^ j • z) =
        ∑ a ∈ Q.support, (∑ j ∈ Finset.range (2 * k),
          (primRoot2k k ^ ((a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ))) ^ j) *
          (Q a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
            z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) := by
      simp_rw [mixedPolyEval_def, Finsupp.sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hω_ne : primRoot2k k ≠ 0 := by
        intro h0; have := norm_primRoot2k k; rw [h0, norm_zero] at this; norm_num at this
      have hconj_ω : conj (primRoot2k k) = (primRoot2k k)⁻¹ := by
        have hm : primRoot2k k * conj (primRoot2k k) = 1 := by
          rw [Complex.mul_conj', norm_primRoot2k]; norm_num
        exact mul_left_cancel₀ hω_ne (hm.trans (mul_inv_cancel₀ hω_ne).symm)
      have hterm : (primRoot2k k ^ j • z).ofLp 0 = primRoot2k k ^ j * z.ofLp 0 := by simp
      have hterm1 : (primRoot2k k ^ j • z).ofLp 1 = primRoot2k k ^ j * z.ofLp 1 := by simp
      simp only [hterm, hterm1, map_mul, map_pow, hconj_ω, mul_pow]
      have hzpow : (primRoot2k k ^ ((a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ))) ^ j =
          (primRoot2k k ^ j) ^ a.1 * ((primRoot2k k)⁻¹ ^ j) ^ a.2.1 *
            (primRoot2k k ^ j) ^ a.2.2.1 * ((primRoot2k k)⁻¹ ^ j) ^ a.2.2.2 := by
        have hcast1 : ((a.1 : ℤ) + (a.2.2.1 : ℤ)) = ((a.1 + a.2.2.1 : ℕ) : ℤ) := by
          push_cast; rfl
        have hcast2 : ((a.2.1 : ℤ) + (a.2.2.2 : ℤ)) = ((a.2.1 + a.2.2.2 : ℕ) : ℤ) := by
          push_cast; rfl
        rw [zpow_sub₀ hω_ne, hcast1, hcast2, zpow_natCast, zpow_natCast, div_pow, inv_pow,
          inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [show (a.1 + a.2.2.1) * j = j * a.1 + j * a.2.2.1 by ring,
          show (a.2.1 + a.2.2.2) * j = j * a.2.1 + j * a.2.2.2 by ring, pow_add, pow_add]
        field_simp [pow_ne_zero _ hω_ne]
      rw [hzpow]; ring
    rw [hsum_eval]
    have hdiag : ∑ a ∈ Q.support,
        (∑ j ∈ Finset.range (2 * k),
          (primRoot2k k ^ ((a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ))) ^ j) *
          (Q a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
            z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) =
        (2 * k : ℂ) * ∑ a ∈ (circAvgPoly k Q).support,
          (circAvgPoly k Q a) * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
            z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2 := by
      have hsupp : (circAvgPoly k Q).support =
          Q.support.filter fun a ↦ a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k := by
        ext a
        simp only [Finsupp.mem_support_iff, Finset.mem_filter, circAvgPoly_apply]
        split_ifs with h <;> simp [h]
      rw [hsupp, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdeg := hQ_deg a ha
      have hpf := hQ_pf a ha
      have habs : |(a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ)| < 2 * k := by
        rw [abs_lt]; constructor <;> omega
      rw [geom_sum_primRoot2k hk _ habs]
      have hiff : (a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ) = 0 ↔
          a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k := by omega
      by_cases hcond : a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k
      · simp only [hiff.mpr hcond, hcond.1, hcond.2, and_self, circAvgPoly_apply, ite_true]
      · simp only [show ¬ ((a.1 + a.2.2.1 : ℤ) - (a.2.1 + a.2.2.2 : ℤ) = 0) from
          fun h ↦ hcond (hiff.mp h), hcond, ite_false, zero_mul]
    rw [hdiag]
    have hmul : ((1 / (2 * k : ℝ) : ℂ)) * (2 * k : ℂ) = 1 := by
      push_cast; field_simp [hk_ne]
    rw [← mul_assoc, hmul, one_mul]
  have hre := congrArg Complex.re hcmplx
  rw [show ((1 / (2 * k : ℝ) : ℂ)) = (((1 / (2 * k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum] at hre
  exact hre

/-- Bihomogeneity of `hermitianPart (circAvgPoly k Q)`: scaling by any `ζ : ℂ` scales by
`‖ζ‖ ^ (2 * k)`. -/
theorem hermitianPart_circAvgPoly_smul (k : ℕ) (Q : BivarMixedPoly) (ζ : ℂ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    hermitianPart (circAvgPoly k Q) (ζ • z) =
      ‖ζ‖ ^ (2 * k) * hermitianPart (circAvgPoly k Q) z := by
  have hcmplx : mixedPolyEval (circAvgPoly k Q) (ζ • z) =
      ((‖ζ‖ ^ (2 * k) : ℝ) : ℂ) * mixedPolyEval (circAvgPoly k Q) z := by
    rw [mixedPolyEval_def, mixedPolyEval_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hcond : a.1 + a.2.2.1 = k ∧ a.2.1 + a.2.2.2 = k := by
      rw [Finsupp.mem_support_iff, circAvgPoly_apply] at ha
      by_contra h
      exact ha (by simp [h])
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_pow]
    have hpow : ζ ^ a.1 * conj ζ ^ a.2.1 * ζ ^ a.2.2.1 * conj ζ ^ a.2.2.2 =
        ((‖ζ‖ ^ (2 * k) : ℝ) : ℂ) := by
      calc ζ ^ a.1 * conj ζ ^ a.2.1 * ζ ^ a.2.2.1 * conj ζ ^ a.2.2.2
          = (ζ ^ a.1 * ζ ^ a.2.2.1) * (conj ζ ^ a.2.1 * conj ζ ^ a.2.2.2) := by ring
        _ = ζ ^ (a.1 + a.2.2.1) * conj ζ ^ (a.2.1 + a.2.2.2) := by rw [pow_add, pow_add]
        _ = ζ ^ k * conj ζ ^ k := by rw [hcond.1, hcond.2]
        _ = (ζ * conj ζ) ^ k := by rw [mul_pow]
        _ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) ^ k := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ((‖ζ‖ ^ (2 * k) : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, ← pow_mul]
    calc circAvgPoly k Q a * (ζ ^ a.1 * z.ofLp 0 ^ a.1) *
          (conj ζ ^ a.2.1 * conj (z.ofLp 0) ^ a.2.1) *
          (ζ ^ a.2.2.1 * z.ofLp 1 ^ a.2.2.1) *
          (conj ζ ^ a.2.2.2 * conj (z.ofLp 1) ^ a.2.2.2)
        = (ζ ^ a.1 * conj ζ ^ a.2.1 * ζ ^ a.2.2.1 * conj ζ ^ a.2.2.2) *
            (circAvgPoly k Q a * z.ofLp 0 ^ a.1 * conj (z.ofLp 0) ^ a.2.1 *
              z.ofLp 1 ^ a.2.2.1 * conj (z.ofLp 1) ^ a.2.2.2) := by ring
      _ = _ := by rw [hpow]
  rw [hermitianPart_apply, hermitianPart_apply, hcmplx, Complex.re_ofReal_mul]

/-- The circular average `u = hermitianPart (circAvgPoly k Q)` is plurisubharmonic on `ℂ²`. -/
theorem isPlurisubharmonicOn_circAvgPoly {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ) :
    IsPlurisubharmonicOn (fun z ↦ (hermitianPart (circAvgPoly k Q) z : EReal)) univ := by
  have hrot : ∀ j : ℕ, IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin 2) ↦ (hermitianPart Q (primRoot2k k ^ j • z) : EReal))
      univ := fun j ↦
    (hQ_psh.comp_continuousLinearMap
      (primRoot2k k ^ j • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))).mono
      (subset_univ _)
  have hsum : ∀ s : Finset ℕ, IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin 2) ↦
        ((∑ j ∈ s, hermitianPart Q (primRoot2k k ^ j • z) : ℝ) : EReal)) univ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using isPlurisubharmonicOn_coe_const (V := EuclideanSpace ℂ (Fin 2)) 0 univ
    | cons a s ha ih =>
      exact ((hrot a).add ih).congr fun z _ ↦ by
        dsimp only [Pi.add_apply]
        rw [Finset.sum_cons, EReal.coe_add]
  have hpos : 0 ≤ (1 / (2 * k : ℝ)) := by positivity
  exact ((hsum (Finset.range (2 * k))).const_mul hpos).congr fun z _ ↦ by
    dsimp only
    rw [hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg z, ← EReal.coe_mul]

/-- The circular average `u = hermitianPart (circAvgPoly k Q)` is nonnegative everywhere. -/
theorem hermitianPart_circAvgPoly_nonneg {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (z : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ hermitianPart (circAvgPoly k Q) z := by
  have hu_psh := isPlurisubharmonicOn_circAvgPoly hk hQ_pf hQ_deg hQ_psh
  have hu0 : hermitianPart (circAvgPoly k Q) 0 = 0 := by
    have h := hermitianPart_circAvgPoly_smul k Q 0 z
    rw [zero_smul, norm_zero, zero_pow (by omega : 2 * k ≠ 0), zero_mul] at h
    exact h
  have havg := hu_psh.le_circleAverage_of_pos (continuous_hermitianPart _).continuousOn
    (mem_univ 0) (v := z) zero_lt_one (subset_univ _)
  have hconst : Real.circleAverage (fun ζ : ℂ ↦ hermitianPart (circAvgPoly k Q) (0 + ζ • z)) 0 1 =
      hermitianPart (circAvgPoly k Q) z := by
    have heq : EqOn (fun ζ : ℂ ↦ hermitianPart (circAvgPoly k Q) (0 + ζ • z))
        (fun _ ↦ hermitianPart (circAvgPoly k Q) z) (sphere (0 : ℂ) |1|) := by
      intro ζ hζ
      dsimp only
      rw [abs_one] at hζ
      rw [zero_add, hermitianPart_circAvgPoly_smul, mem_sphere_zero_iff_norm.mp hζ, one_pow,
        one_mul]
    rw [Real.circleAverage_congr_sphere heq, Real.circleAverage_const]
  rw [hu0, hconst] at havg
  exact havg

/-- Circle average of `ζ ↦ hermitianPart Q (ζ • v)` over the unit circle equals `u v`. -/
theorem circleAverage_hermitianPart_eq_circAvgPoly {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (v : EuclideanSpace ℂ (Fin 2)) :
    Real.circleAverage (fun ζ : ℂ ↦ hermitianPart Q (ζ • v)) 0 1 =
      hermitianPart (circAvgPoly k Q) v := by
  have hrot : ∀ j : ℕ,
      Real.circleAverage (fun ζ : ℂ ↦ hermitianPart Q (ζ • (primRoot2k k ^ j • v))) 0 1 =
        Real.circleAverage (fun ζ : ℂ ↦ hermitianPart Q (ζ • v)) 0 1 := by
    intro j
    rw [Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul, circleMap, zero_add, one_mul, Complex.ofReal_one]
    have hα : primRoot2k k ^ j =
        Complex.exp ((((j : ℝ) * (2 * Real.pi / (2 * k : ℝ))) : ℝ) * I) := by
      rw [primRoot2k_pow_eq_exp]; push_cast; rfl
    set φ : ℝ := (j : ℝ) * (2 * Real.pi / (2 * k : ℝ))
    have hfun : ∀ θ : ℝ, Complex.exp (↑θ * I) • (primRoot2k k ^ j • v) =
        Complex.exp (↑(θ + φ) * I) • v := fun θ ↦ by
      rw [smul_smul, hα, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hfun]
    have hper : Function.Periodic
        (fun θ : ℝ ↦ hermitianPart Q (Complex.exp (↑θ * I) • v)) (2 * Real.pi) := by
      intro θ
      dsimp only
      have hexp : Complex.exp (↑(θ + 2 * Real.pi) * I) = Complex.exp (↑θ * I) := by
        rw [show ↑(θ + 2 * Real.pi) * I = ↑θ * I + 2 * Real.pi * I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
    have hint := hper.intervalIntegral_add_eq (t := φ) (s := 0)
    have h0 : ∫ θ in (0 : ℝ)..2 * Real.pi,
        hermitianPart Q (Complex.exp (↑(θ + φ) * I) • v) =
        ∫ θ in φ..φ + 2 * Real.pi,
          hermitianPart Q (Complex.exp (↑θ * I) • v) := by
      simpa [add_comm] using
        intervalIntegral.integral_comp_add_right
          (fun θ : ℝ ↦ hermitianPart Q (Complex.exp (↑θ * I) • v)) φ (a := 0) (b := 2 * Real.pi)
    rw [h0, hint]
    simp
  have havg_sum : Real.circleAverage (fun ζ : ℂ ↦
      (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (ζ • (primRoot2k k ^ j • v))) 0 1 =
      Real.circleAverage (fun ζ : ℂ ↦ hermitianPart Q (ζ • v)) 0 1 := by
    change Real.circleAverage (fun ζ : ℂ ↦
      (1 / (2 * k : ℝ)) • ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (ζ • (primRoot2k k ^ j • v))) 0 1 = _
    rw [Real.circleAverage_fun_smul (a := (1 / (2 * k : ℝ)))]
    have hci : ∀ j ∈ Finset.range (2 * k),
        CircleIntegrable (fun ζ : ℂ ↦ hermitianPart Q (ζ • (primRoot2k k ^ j • v))) 0 1 :=
      fun j _ ↦ ((continuous_hermitianPart Q).comp
        (continuous_id.smul continuous_const)).continuousOn.circleIntegrable'
    have hpi : (fun ζ : ℂ ↦ ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (ζ • (primRoot2k k ^ j • v))) =
        ∑ j ∈ Finset.range (2 * k), fun ζ : ℂ ↦ hermitianPart Q (ζ • (primRoot2k k ^ j • v)) := by
      ext ζ; simp only [Finset.sum_apply]
    rw [hpi, Real.circleAverage_sum hci]
    simp_rw [hrot]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
    have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
    push_cast; field_simp
  have hinner : ∀ ζ : ℂ,
      (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (ζ • (primRoot2k k ^ j • v)) =
      hermitianPart (circAvgPoly k Q) (ζ • v) := fun ζ ↦ by
    rw [hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg (ζ • v)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm]
  rw [← havg_sum]
  have hcongr : EqOn (fun ζ : ℂ ↦ (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
        hermitianPart Q (ζ • (primRoot2k k ^ j • v)))
      (fun _ ↦ hermitianPart (circAvgPoly k Q) v) (sphere (0 : ℂ) |1|) := by
    intro ζ hζ
    dsimp only
    rw [abs_one] at hζ
    rw [hinner ζ, hermitianPart_circAvgPoly_smul, mem_sphere_zero_iff_norm.mp hζ, one_pow, one_mul]
  rw [Real.circleAverage_congr_sphere hcongr, Real.circleAverage_const]

/-- Exact trigonometric/harmonic line equivalence: a nonzero direction `v` is a harmonic complex
line of `P = hermitianPart Q` if and only if `u v = 0`, if and only if `P (ζ • v) = 0` for all
`ζ : ℂ`. -/
theorem isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    IsHarmonicOnComplexLine 2 (hermitianPart Q) v ↔
      hermitianPart (circAvgPoly k Q) v = 0 := by
  constructor
  · intro hharm
    have hca := hharm.circleAverage_eq (continuous_hermitianPart Q) 0 zero_lt_one
    simp only [zero_add, zero_smul, hQ_pf.hermitianPart_zero] at hca
    rw [circleAverage_hermitianPart_eq_circAvgPoly hk hQ_pf hQ_deg v] at hca
    exact hca
  · intro hu0
    have hQ_sm : ContDiff ℝ ∞ (hermitianPart Q) := contDiff_hermitianPart Q
    have hQ_c2 : ContDiff ℝ 2 (hermitianPart Q) := hQ_sm.of_le (by simp)
    have hP_nn : ∀ (z w : EuclideanSpace ℂ (Fin 2)),
        0 ≤ (TauCeti.leviForm (hermitianPart Q) z w w).re := fun z w ↦
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hQ_c2.contDiffOn).1
        hQ_psh z (mem_univ z) w
    have hline_sm : ∀ j : ℕ, ContDiff ℝ 2 (fun ζ : ℂ ↦
        hermitianPart Q (primRoot2k k ^ j • (ζ • v))) := fun j ↦ by
      let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (primRoot2k k ^ j • v)
      have hcomp : (fun ζ : ℂ ↦ hermitianPart Q (primRoot2k k ^ j • (ζ • v))) =
          hermitianPart Q ∘ L := funext fun ζ ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, L]
        rw [smul_comm]
      rw [hcomp]
      exact hQ_c2.comp (L.restrictScalars ℝ).contDiff
    have hline_nn : ∀ j : ℕ, ∀ ζ : ℂ,
        0 ≤ (TauCeti.leviForm
          (fun ξ : ℂ ↦ hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ 1 1).re := by
      intro j ζ
      let L : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (primRoot2k k ^ j • v)
      have hcomp : (fun ξ : ℂ ↦ hermitianPart Q (primRoot2k k ^ j • (ξ • v))) =
          hermitianPart Q ∘ L := funext fun ξ ↦ by
        simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, L]
        rw [smul_comm]
      rw [hcomp, TauCeti.leviForm_comp_apply (g := L) hQ_c2.contDiffAt L.contDiff.contDiffAt,
        L.fderiv]
      exact hP_nn _ _
    have hsum_zero : ∀ ζ : ℂ,
        (1 / (2 * k : ℝ)) * ∑ j ∈ Finset.range (2 * k),
          hermitianPart Q (primRoot2k k ^ j • (ζ • v)) = 0 := fun ζ ↦ by
      rw [← hermitianPart_circAvgPoly_eq_avg hk hQ_pf hQ_deg (ζ • v),
        hermitianPart_circAvgPoly_smul, hu0, mul_zero]
    have hL_sum_zero : ∀ ζ : ℂ,
        (∑ j ∈ Finset.range (2 * k),
          (TauCeti.leviForm (fun ξ : ℂ ↦
            hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ 1 1).re) = 0 := by
      intro ζ
      have heq0 : (fun ξ : ℂ ↦ ∑ j ∈ Finset.range (2 * k),
          hermitianPart Q (primRoot2k k ^ j • (ξ • v))) = 0 := by
        ext ξ
        have h := hsum_zero ξ
        have hne : (1 / (2 * k : ℝ)) ≠ 0 := by positivity
        exact mul_left_cancel₀ hne (by simpa using h)
      have hL0 : (TauCeti.leviForm (fun ξ : ℂ ↦ ∑ j ∈ Finset.range (2 * k),
          hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ 1 1).re = 0 := by
        rw [heq0]; simp
      have hadd : ∀ s : Finset ℕ,
          (TauCeti.leviForm (fun ξ : ℂ ↦ ∑ j ∈ s,
            hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ 1 1).re =
          ∑ j ∈ s, (TauCeti.leviForm (fun ξ : ℂ ↦
            hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ 1 1).re := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          have h1 : ContDiffAt ℝ 2 (fun ξ : ℂ ↦ hermitianPart Q (primRoot2k k ^ a • (ξ • v))) ζ :=
            (hline_sm a).contDiffAt
          have h2 : ContDiffAt ℝ 2 (fun ξ : ℂ ↦ ∑ j ∈ s,
              hermitianPart Q (primRoot2k k ^ j • (ξ • v))) ζ :=
            ContDiffAt.sum fun j _ ↦ (hline_sm j).contDiffAt
          have hf : (fun ξ : ℂ ↦ ∑ j ∈ Finset.cons a s ha,
              hermitianPart Q (primRoot2k k ^ j • (ξ • v))) =
              (fun ξ ↦ hermitianPart Q (primRoot2k k ^ a • (ξ • v))) +
              (fun ξ ↦ ∑ j ∈ s, hermitianPart Q (primRoot2k k ^ j • (ξ • v))) := by
            ext ξ; exact Finset.sum_cons ha
          rw [hf, TauCeti.leviForm_add h1 h2, LinearMap.add_apply, LinearMap.add_apply,
            Complex.add_re, ih, Finset.sum_cons]
      rw [← hadd, hL0]
    have hL0_zero : ∀ ζ : ℂ,
        (TauCeti.leviForm (fun ξ : ℂ ↦ hermitianPart Q (ξ • v)) ζ 1 1).re = 0 := by
      intro ζ
      have hmem : (0 : ℕ) ∈ Finset.range (2 * k) := Finset.mem_range.mpr (by omega)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hline_nn j ζ).mp
        (hL_sum_zero ζ) 0 hmem
      simpa using hterm
    have hline_all : ∀ ζ w : ℂ,
        (TauCeti.leviForm (fun ξ : ℂ ↦ hermitianPart Q (ξ • v)) ζ w w).re = 0 := by
      intro ζ w
      conv_lhs => rw [show w = w • (1 : ℂ) by simp]
      rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        hL0_zero ζ, mul_zero]
    have hsm0 : ContDiff ℝ 2 (fun ξ : ℂ ↦ hermitianPart Q (ξ • v)) := by
      simpa using hline_sm 0
    refine ⟨hv,
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hsm0.contDiffOn).2
        fun ζ _ w ↦ (hline_all ζ w).ge,
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hsm0.neg.contDiffOn).2
        fun ζ _ w ↦ ?_⟩
    change 0 ≤ (TauCeti.leviForm (-(fun ξ : ℂ ↦ hermitianPart Q (ξ • v))) ζ w w).re
    rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re,
      hline_all ζ w, neg_zero]

/-- On a harmonic complex line `ℂ • v`, a pluriharmonic-free homogeneous `hermitianPart Q`
vanishes identically: `∀ ζ, hermitianPart Q (ζ • v) = 0`. -/
theorem hermitianPart_smul_eq_zero_of_isHarmonic {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    {v : EuclideanSpace ℂ (Fin 2)} (hharm : IsHarmonicOnComplexLine 2 (hermitianPart Q) v) :
    ∀ ζ : ℂ, hermitianPart Q (ζ • v) = 0 := by
  let Qs := symmetrizeBivarPoly Q
  have hQs_pf : IsPluriharmonicFreeBivarPoly Qs := symmetrizeBivarPoly_isPluriharmonicFree hQ_pf
  have hQs_deg : ∀ a ∈ Qs.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k :=
    symmetrizeBivarPoly_support_deg hQ_deg
  -- Write `f(ζ) = P(ζ • v) = ∑_{j=1}^{2k-1} c_j ζ^j conj(ζ)^{2k-j}` where `f` is harmonic.
  let c : ℕ → ℂ := fun j ↦
    ∑ a ∈ Qs.support.filter (fun a ↦ a.1 + a.2.2.1 = j),
      Qs a * v.ofLp 0 ^ a.1 * conj (v.ofLp 0) ^ a.2.1 *
        v.ofLp 1 ^ a.2.2.1 * conj (v.ofLp 1) ^ a.2.2.2
  have hf_eq : ∀ ζ : ℂ, ((hermitianPart Q (ζ • v) : ℝ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 (2 * k), c j * ζ ^ j * conj ζ ^ (2 * k - j) := by
    intro ζ
    rw [← mixedPolyEval_symmetrize, mixedPolyEval_def, Finsupp.sum]
    have hmap : ∀ a ∈ Qs.support, a.1 + a.2.2.1 ∈ Finset.Ico 1 (2 * k) := fun a ha ↦ by
      have h1 := hQs_pf a ha
      have h2 := hQs_deg a ha
      rw [Finset.mem_Ico]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have haQ : a ∈ Qs.support := (Finset.mem_filter.mp ha).1
    have hj : a.1 + a.2.2.1 = j := (Finset.mem_filter.mp ha).2
    have hdeg := hQs_deg a haQ
    have hanti : a.2.1 + a.2.2.2 = 2 * k - j := by omega
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul, mul_pow]
    calc Qs a * (ζ ^ a.1 * v.ofLp 0 ^ a.1) * (conj ζ ^ a.2.1 * conj (v.ofLp 0) ^ a.2.1) *
          (ζ ^ a.2.2.1 * v.ofLp 1 ^ a.2.2.1) * (conj ζ ^ a.2.2.2 * conj (v.ofLp 1) ^ a.2.2.2)
        = (Qs a * v.ofLp 0 ^ a.1 * conj (v.ofLp 0) ^ a.2.1 *
            v.ofLp 1 ^ a.2.2.1 * conj (v.ofLp 1) ^ a.2.2.2) *
          (ζ ^ a.1 * ζ ^ a.2.2.1) * (conj ζ ^ a.2.1 * conj ζ ^ a.2.2.2) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hj, hanti]
  -- Evaluate on the unit circle `e^{iθ}`: `F(θ) := P(e^{iθ} • v)` satisfies `F'' + (2k)^2 F = 0`,
  -- so `∫_0^{2π} (F'' + (2k)^2 F) e^{-i m θ} = 0` gives `((2k)^2 - m^2) c_j = 0`, hence `c_j = 0`!
  have hc_zero : ∀ j ∈ Finset.Ico 1 (2 * k), c j = 0 := by
    let F : ℝ → ℝ := fun θ ↦ hermitianPart Q (Complex.exp (↑θ * I) • v)
    have hF_c2 : ContDiff ℝ 2 F :=
      ((contDiff_hermitianPart Q).of_le (by simp)).comp
        ((Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).smul
          contDiff_const)
    -- Show `deriv (deriv F) θ + (2k)^2 * F θ = 0` via harmonicity of `ζ ↦ P(ζ • v)`.
    have hode : ∀ θ : ℝ, deriv (deriv F) θ + (2 * k : ℝ) ^ 2 * F θ = 0 := by
      intro θ
      let f : ℂ → ℝ := fun ζ ↦ hermitianPart Q (ζ • v)
      have hf_sm : ContDiff ℝ 2 f :=
        ((contDiff_hermitianPart Q).of_le (by simp)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v).restrictScalars ℝ).contDiff
      have hL0 : ∀ ζ : ℂ, (TauCeti.leviForm f ζ 1 1).re = 0 := fun ζ ↦ by
        have h1 := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hf_sm.contDiffOn).1
          hharm.2.1 ζ (mem_univ ζ) 1
        have h2 := (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
          hf_sm.neg.contDiffOn).1 hharm.2.2 ζ (mem_univ ζ) 1
        have hneg : (TauCeti.leviForm (-f) ζ 1 1).re = -(TauCeti.leviForm f ζ 1 1).re := by
          rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re]
        change 0 ≤ (TauCeti.leviForm (-f) ζ 1 1).re at h2
        linarith
      -- Pull back along `z ↦ f (exp z)`: holomorphic `exp`, so `Δ (f ∘ exp) = 0`!
      let g : ℂ → ℝ := fun z ↦ f (Complex.exp z)
      have hg_eq : ∀ z : ℂ, g z = Real.exp (2 * k * z.re) * F z.im := fun z ↦ by
        dsimp only [g, f, F]
        have hexp : Complex.exp z = ((Real.exp z.re : ℝ) : ℂ) * Complex.exp (↑z.im * I) := by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [Complex.exp_add, Complex.ofReal_exp]
        rw [hexp, mul_smul, Complex.coe_smul]
        have hhom := isRealHomogeneous_hermitianPart_even hQ_deg (Real.exp z.re)
          (Real.exp_pos _).le (Complex.exp (↑z.im * I) • v)
        rw [hhom, show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
          ← Real.exp_nat_mul]
      have hg_c2 : ContDiff ℝ 2 g :=
        hf_sm.comp ((Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ)
      have hg_L0 : (TauCeti.leviForm g (↑θ * I) 1 1).re = 0 := by
        have hcomp : g = f ∘ Complex.exp := rfl
        rw [hcomp, TauCeti.leviForm_comp_apply (g := Complex.exp) hf_sm.contDiffAt
          Complex.contDiff_exp.contDiffAt]
        set w : ℂ := fderiv ℂ Complex.exp (↑θ * I) 1
        conv_lhs => rw [show w = w • (1 : ℂ) by simp]
        rw [LinearMap.map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.re_ofReal_mul, hL0, mul_zero]
      -- Compute `(leviForm g (iθ) 1 1).re = (1/4) * (d²/dx² g(x+iθ)|_0 + d²/dy² g(i(θ+y))|_0)`.
      have hgx : (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) =
          fun x : ℝ ↦ Real.exp (2 * k * x) * F θ := by
        ext x; rw [hg_eq]; simp
      have hgy : (fun y : ℝ ↦ g (↑(θ + y) * I)) = fun y : ℝ ↦ F (θ + y) := by
        ext y; rw [hg_eq]; simp
      have hdx2 : iteratedDeriv 2 (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) 0 =
          (2 * k : ℝ) ^ 2 * F θ := by
        rw [hgx]
        have h1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (2 * k * t) * F θ)
            (2 * k * Real.exp (2 * k * x) * F θ) x := fun x ↦ by
          have hd := ((hasDerivAt_id' x).const_mul (2 * (k : ℝ))).exp.mul_const (F θ)
          convert hd using 1; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ 2 * k * Real.exp (2 * k * t) * F θ)
            ((2 * k : ℝ) ^ 2 * Real.exp (2 * k * 0) * F θ) 0 := by
          have hd := ((((hasDerivAt_id' (0 : ℝ)).const_mul (2 * (k : ℝ))).exp).const_mul
            (2 * (k : ℝ))).mul_const (F θ)
          convert hd using 1; ring
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hdf : deriv (fun t : ℝ ↦ Real.exp (2 * k * t) * F θ) =
            fun t ↦ 2 * k * Real.exp (2 * k * t) * F θ := funext fun x ↦ (h1 x).deriv
        rw [hdf, h2.deriv]; simp
      have hdy2 : iteratedDeriv 2 (fun y : ℝ ↦ g (↑(θ + y) * I)) 0 = deriv (deriv F) θ := by
        rw [hgy, iteratedDeriv_succ, iteratedDeriv_one]
        have h1 : deriv (fun y : ℝ ↦ F (θ + y)) = fun y ↦ deriv F (θ + y) := by
          ext y
          simpa [add_comm] using deriv_comp_const_add F θ y
        rw [h1]
        simpa [add_comm] using deriv_comp_const_add (deriv F) θ 0
      -- Express `4 * (leviForm g z 1 1).re` as sum of second directional derivatives.
      have h4 : 4 * (TauCeti.leviForm g (↑θ * I) 1 1).re =
          iteratedDeriv 2 (fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I)) 0 +
            iteratedDeriv 2 (fun y : ℝ ↦ g (↑(θ + y) * I)) 0 := by
        have hre := TauCeti.re_leviForm_apply g (↑θ * I) 1 1
        have hx_eq : (fun t : ℝ ↦ g (↑θ * I + t • (1 : ℂ))) =
            fun x : ℝ ↦ g ((x : ℂ) + ↑θ * I) := by
          ext x; congr 1; simp [Complex.real_smul, add_comm]
        have hy_eq : (fun t : ℝ ↦ g (↑θ * I + t • I)) =
            fun y : ℝ ↦ g (↑(θ + y) * I) := by
          ext y; congr 1; simp [Complex.real_smul]; ring
        rw [← hx_eq, ← hy_eq, ← fderiv_fderiv_eq_iteratedDeriv hg_c2 (↑θ * I) 1,
          ← fderiv_fderiv_eq_iteratedDeriv hg_c2 (↑θ * I) I]
        have hI : (Complex.I • (1 : ℂ)) = I := by simp
        rw [hre, hI]; ring
      rw [hg_L0, mul_zero, hdx2, hdy2] at h4
      linarith
    -- Now compute the `2π`-periodic complex Fourier coefficient of `F'' + (2k)^2 F = 0`!
    intro j hj
    have hj_lo : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_hi : j < 2 * k := (Finset.mem_Ico.mp hj).2
    let m : ℤ := (2 * j : ℤ) - (2 * k : ℤ)
    have hFc : ∀ θ : ℝ, ((F θ : ℝ) : ℂ) =
        ∑ l ∈ Finset.Ico 1 (2 * k),
          c l * Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * θ : ℝ) : ℂ) * I) := by
      intro θ
      dsimp only [F]
      rw [hf_eq (Complex.exp (↑θ * I))]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hconj : conj (Complex.exp (↑θ * I)) = Complex.exp (-(↑θ * I)) := by
        rw [← Complex.exp_conj]; simp
      rw [hconj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      congr 2
      have hll : l ≤ 2 * k := (Finset.mem_Ico.mp hl).2.le
      push_cast [Nat.cast_sub hll]
      ring
    -- Use `F'' + (2k)^2 F = 0` explicitly via second derivative of the finite exponential sum.
    have hlin_deriv : ∀ (μ t : ℝ),
        HasDerivAt (fun s : ℝ ↦ (((μ * s : ℝ) : ℂ) * I)) ((μ : ℂ) * I) t := fun μ t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((μ * s : ℝ) : ℂ)) (μ : ℂ) t := by
        have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).const_mul μ)
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, mul_one, id_eq] using hd
      exact h1.mul_const I
    have hd2 : ∀ θ : ℝ,
        deriv (deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ))) θ =
          ∑ l ∈ Finset.Ico 1 (2 * k),
            c l * (-((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2) *
              Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * θ : ℝ) : ℂ) * I) := by
      have hd_term : ∀ (l : ℕ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ c l *
              Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * s : ℝ) : ℂ) * I))
            (c l * (((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) * I) *
              Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * t : ℝ) : ℂ) * I)) t := by
        intro l t
        have := ((hlin_deriv (2 * (l : ℝ) - 2 * (k : ℝ)) t).cexp).const_mul (c l)
        convert this using 1; ring
      have hd1 : deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ)) = fun t : ℝ ↦
          ∑ l ∈ Finset.Ico 1 (2 * k),
            c l * (((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) * I) *
              Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * t : ℝ) : ℂ) * I) := by
        ext t
        rw [show (fun s : ℝ ↦ ((F s : ℝ) : ℂ)) = fun s : ℝ ↦
            ∑ l ∈ Finset.Ico 1 (2 * k),
              c l * Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * s : ℝ) : ℂ) * I) from funext hFc]
        exact (HasDerivAt.fun_sum fun l _ ↦ hd_term l t).deriv
      intro θ
      rw [hd1]
      refine (HasDerivAt.fun_sum fun l _ ↦ ?_).deriv
      set μ : ℝ := 2 * (l : ℝ) - 2 * (k : ℝ)
      have := ((hlin_deriv μ θ).cexp).const_mul (c l * ((μ : ℂ) * I))
      convert this using 1; ring_nf; simp [I_sq]
    have hsum0 : ∀ θ : ℝ,
        ∑ l ∈ Finset.Ico 1 (2 * k),
          (c l * ((2 * (k : ℂ)) ^ 2 - ((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2)) *
            Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) * θ : ℝ) : ℂ) * I) = 0 := by
      intro θ
      have hreal : deriv (deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ))) θ +
          (2 * (k : ℂ)) ^ 2 * ((F θ : ℝ) : ℂ) = 0 := by
        have hd_ofR : deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ)) = fun t ↦ ((deriv F t : ℝ) : ℂ) := by
          ext t
          have h1 : HasDerivAt F (deriv F t) t :=
            (hF_c2.differentiable (by norm_num) t).hasDerivAt
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).deriv
        have hd2_ofR : deriv (deriv (fun t : ℝ ↦ ((F t : ℝ) : ℂ))) θ =
            ((deriv (deriv F) θ : ℝ) : ℂ) := by
          rw [hd_ofR]
          have h1 : HasDerivAt (deriv F) (deriv (deriv F) θ) θ :=
            ((contDiff_deriv_of_two hF_c2).differentiable (by norm_num) θ).hasDerivAt
          exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ h1).deriv
        rw [hd2_ofR]
        have hode' := congrArg (fun r : ℝ ↦ (r : ℂ)) (hode θ)
        simpa using hode'
      rw [hd2 θ, hFc θ, Finset.mul_sum, ← Finset.sum_add_distrib] at hreal
      convert hreal using 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    -- Extract the `j`-th mode by discrete sum over `4 * k` roots of unity!
    let N : ℕ := 4 * k
    have havg : ∑ n ∈ Finset.range N,
        (∑ l ∈ Finset.Ico 1 (2 * k),
          (c l * ((2 * (k : ℂ)) ^ 2 - ((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2)) *
            Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) *
              ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I)) *
          Complex.exp (-(((m : ℝ) * ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [hsum0 ((n : ℝ) * (2 * Real.pi / (N : ℝ))), zero_mul]
    have hswap : ∑ l ∈ Finset.Ico 1 (2 * k),
        (c l * ((2 * (k : ℂ)) ^ 2 - ((2 * (l : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2)) *
          (∑ n ∈ Finset.range N,
            Complex.exp (((((2 * (l : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) *
              (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ n) = 0 := by
      rw [← havg]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      have hexp : Complex.exp ((((2 * (l : ℝ) - 2 * (k : ℝ)) *
            ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) *
          Complex.exp (-(((m : ℝ) * ((n : ℝ) * (2 * Real.pi / (N : ℝ))) : ℝ) : ℂ) * I) =
          Complex.exp ((n : ℂ) *
            (((((2 * (l : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) *
              (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [m]
        push_cast; ring
      rw [← hexp]; ring
    have hgeom : ∀ l ∈ Finset.Ico 1 (2 * k),
        (∑ n ∈ Finset.range N,
          Complex.exp (((((2 * (l : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ) *
            (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * I) ^ n) = if l = j then (N : ℂ) else 0 := by
      intro l hl
      have hl1 := (Finset.mem_Ico.mp hl).1
      have hl2 := (Finset.mem_Ico.mp hl).2
      have habs : |(2 * (l : ℤ) - 2 * (j : ℤ) : ℤ)| < (N : ℤ) := by
        rw [abs_lt]; dsimp only [N]; constructor <;> omega
      rw [geom_sum_exp_root (by omega : 1 ≤ N) (2 * (l : ℤ) - 2 * (j : ℤ)) habs]
      have hiff : (2 * (l : ℤ) - 2 * (j : ℤ) : ℤ) = 0 ↔ l = j := by omega
      by_cases hlj : l = j
      · simp [hlj]
      · simp [show ¬ ((2 * (l : ℤ) - 2 * (j : ℤ) : ℤ) = 0) from fun h ↦ hlj (hiff.mp h), hlj]
    rw [Finset.sum_eq_single j] at hswap
    · rw [hgeom j hj, ite_eq_left rfl] at hswap
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : (2 * (k : ℂ)) ^ 2 - ((2 * (j : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2 ≠ 0 := by
        have hreal : (2 * (k : ℝ)) ^ 2 - (2 * (j : ℝ) - 2 * (k : ℝ)) ^ 2 > 0 := by
          have : (2 * (k : ℝ)) ^ 2 - (2 * (j : ℝ) - 2 * (k : ℝ)) ^ 2 =
              4 * (j : ℝ) * (2 * (k : ℝ) - (j : ℝ)) := by ring
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          have hrem_pos : (0 : ℝ) < 2 * (k : ℝ) - (j : ℝ) := by
            have : (j : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hj_hi
            linarith
          nlinarith
        intro h0
        have heq : (2 * (k : ℂ)) ^ 2 - ((2 * (j : ℝ) - 2 * (k : ℝ) : ℝ) : ℂ) ^ 2 =
            (((2 * (k : ℝ)) ^ 2 - (2 * (j : ℝ) - 2 * (k : ℝ)) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [heq] at h0
        have := Complex.ofReal_eq_zero.mp h0
        linarith
      have h1 := (mul_eq_zero.mp hswap).resolve_right hN_ne
      exact (mul_eq_zero.mp h1).resolve_right hfac_ne
    · intro l hl hlj
      rw [hgeom l hl, ite_eq_right hlj, mul_zero]
    · intro hnot; exact absurd hj hnot
  intro ζ
  have h0 := hf_eq ζ
  have hs0 : ∑ j ∈ Finset.Ico 1 (2 * k), c j * ζ ^ j * conj ζ ^ (2 * k - j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hc_zero j hj, zero_mul, zero_mul]
  rw [hs0] at h0
  exact Complex.ofReal_injective h0

/-- If `hermitianPart Q` admits no homogeneous holomorphic harmonic level curve, then its circular
average `u = hermitianPart (circAvgPoly k Q)` is strictly positive at some point of `ℂ²`. -/
theorem exists_pos_circAvgPoly_of_no_curve {k : ℕ} (hk : 1 ≤ k) {Q : BivarMixedPoly}
    (hQ_pf : IsPluriharmonicFreeBivarPoly Q)
    (hQ_deg : ∀ a ∈ Q.support, a.1 + a.2.1 + a.2.2.1 + a.2.2.2 = 2 * k)
    (hQ_psh : IsPlurisubharmonicOn (fun z ↦ (hermitianPart Q z : EReal)) univ)
    (hQ_nc : ¬ HasHomogeneousHolomorphicHarmonicCurve (hermitianPart Q)) :
    ∃ z₀ : EuclideanSpace ℂ (Fin 2), 0 < hermitianPart (circAvgPoly k Q) z₀ := by
  by_contra h
  push Not at h
  have hu0 : ∀ z, hermitianPart (circAvgPoly k Q) z = 0 := fun z ↦
    le_antisymm (h z) (hermitianPart_circAvgPoly_nonneg hk hQ_pf hQ_deg hQ_psh z)
  have hP0 : ∀ z, hermitianPart Q z = 0 := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact hQ_pf.hermitianPart_zero
    · have hharm := (isHarmonicOnComplexLine_iff_circAvgPoly_eq_zero hk hQ_pf hQ_deg hQ_psh hz).2
        (hu0 z)
      simpa using hermitianPart_smul_eq_zero_of_isHarmonic hk hQ_pf hQ_deg hharm 1
  apply hQ_nc
  let ψ : ℂ → EuclideanSpace ℂ (Fin 2) :=
    fun ζ ↦ EuclideanSpace.single 0 1 + ζ • EuclideanSpace.single 1 1
  refine ⟨1, EuclideanSpace.proj (𝕜 := ℂ) 0, univ, ψ, le_rfl,
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable, fun _ _ ↦ by simp,
    isOpen_univ, fun _ _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const),
    ⟨0, mem_univ 0, ?_⟩, fun _ _ ↦ by simp [ψ], ?_⟩
  · have hd := (hasDerivAt_const (0 : ℂ) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).add
      ((hasDerivAt_id (0 : ℂ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)))
    change HasDerivAt ψ _ 0 at hd
    rw [hd.deriv, zero_add, one_smul]
    intro h0; have h1 := congrArg (fun x ↦ x.ofLp 1) h0; simp at h1
  · rw [show hermitianPart Q ∘ ψ = fun _ ↦ (0 : ℝ) from funext fun ζ ↦ hP0 (ψ ζ)]
    exact InnerProductSpace.harmonicOnNhd_const 0

end CircularAverage

end Complex
