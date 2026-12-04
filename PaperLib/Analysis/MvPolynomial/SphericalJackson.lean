module

public import PaperLib.Analysis.MvPolynomial.SphericalBooleanMean

import PaperLib.Analysis.MvPolynomial.GegenbauerBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ditzian–Jackson Polynomial Approximation on the Sphere

Building on `PaperLib.Analysis.MvPolynomial.SphericalBooleanMean` and
`PaperLib.Analysis.MvPolynomial.GegenbauerBounds`, we prove the **Ditzian–Jackson polynomial
approximation estimate** (`norm_sub_sphereDeLaValleePoussinLp_le`) on
$L^p(\mathbb{S}^{n-1})$ (`3 ≤ n`, `1 ≤ p ≤ ∞`, `1 ≤ r`):
there exist constants $\Lambda > 0$ and $C > 0$ depending only on $(n, r)$ such that for every
$1 \le p \le \infty$, $t \in (0, \pi]$, and $N \ge \Lambda / t$ (`1 ≤ N`),
$$\|f - V_N f\|_{L^p(\mathbb{S}^{n-1})} \le C \, \omega^{2r}(f, t)_p.$$

The proof uses dyadic decomposition $I - V_M = \sum_{k=0}^\infty (V_{2^{k+1} M} - V_{2^k M})$
composed with iterated Boolean spherical means $B_{r, t'}^{n+1}$, bounding each dyadic block via
a cap/complement split (Cauchy–Schwarz + Parseval + Bernstein Gegenbauer decay inside the cap
of radius $2(n+1)r t'$; geodesic cap localization + Gegenbauer kernel localization outside) and
identifying the operator-norm series with $B_{r, t'}^{n+1}(I - V_M)$ via harmonic projections.

## Main declarations

* `MvPolynomial.norm_sub_sphereDeLaValleePoussinLp_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability Filter Polynomial
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Dyadic wavelet cutoff and elementary inequalities -/

section Helpers

/-- Dyadic wavelet cutoff $\psi(u) = \eta(u / 2) - \eta(u)$, supported in $[1, 4]$. -/
private def sphereDyadicCutoff (u : ℝ) : ℝ :=
  sphereSmoothCutoff (u / 2) - sphereSmoothCutoff u

private lemma sphereDyadicCutoff_contDiff (k : ℕ∞) : ContDiff ℝ k sphereDyadicCutoff :=
  ((sphereSmoothCutoff_contDiff k).comp (contDiff_id.div_const 2)).sub
    (sphereSmoothCutoff_contDiff k)

private lemma sphereDyadicCutoff_eq_zero_of_le_one {u : ℝ} (hu : u ≤ 1) :
    sphereDyadicCutoff u = 0 := by
  dsimp only [sphereDyadicCutoff]
  rw [sphereSmoothCutoff_eq_one_of_le_one (by linarith),
    sphereSmoothCutoff_eq_one_of_le_one hu, sub_self]

private lemma sphereDyadicCutoff_eq_zero_of_four_le {u : ℝ} (hu : 4 ≤ u) :
    sphereDyadicCutoff u = 0 := by
  dsimp only [sphereDyadicCutoff]
  rw [sphereSmoothCutoff_eq_zero_of_two_le (by linarith),
    sphereSmoothCutoff_eq_zero_of_two_le (by linarith), sub_self]

private lemma abs_sphereDyadicCutoff_le_one (u : ℝ) : |sphereDyadicCutoff u| ≤ 1 := by
  dsimp only [sphereDyadicCutoff]
  rw [abs_le]
  constructor <;> linarith [sphereSmoothCutoff_nonneg (u / 2), sphereSmoothCutoff_le_one (u / 2),
    sphereSmoothCutoff_nonneg u, sphereSmoothCutoff_le_one u]

private lemma abs_one_sub_one_sub_pow_le {u : ℝ} (hu : |u| ≤ 1) (r : ℕ) :
    |1 - (1 - u) ^ r| ≤ (2 : ℝ) ^ r * |u| := by
  have h1u : |1 - u| ≤ 2 := by
    rw [abs_le]
    have h := abs_le.mp hu
    constructor <;> linarith
  have hgeom : 1 - (1 - u) ^ r = u * ∑ i ∈ Finset.range r, (1 - u) ^ i := by
    have := geom_sum_mul (1 - u) r
    linarith
  rw [hgeom, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg u)
  calc |∑ i ∈ Finset.range r, (1 - u) ^ i|
      ≤ ∑ i ∈ Finset.range r, |(1 - u) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range r, (2 : ℝ) ^ i := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1u i
    _ ≤ (2 : ℝ) ^ r := by
        have h := geom_sum_mul (2 : ℝ) r
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r]

private lemma sq_abs_boolean_multiplier_le {n j r : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    (1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r) ^ 2 ≤
      ((2 : ℝ) ^ r * (sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2))) ^ 2 *
        (((j : ℝ) * t) ^ (n - 2))⁻¹ := by
  have hle1 : |(sphericalLegendrePoly n j).eval (Real.cos t)| ≤ 1 :=
    abs_eval_sphericalLegendrePoly_le_one hn j ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have hdec := abs_eval_sphericalLegendrePoly_cos_le_rpow_theta hn hj ht
  have hμ : |1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r| ≤
      (2 : ℝ) ^ r * (sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2)) *
        ((j : ℝ) * t) ^ (-(((n : ℝ) - 2) / 2)) := by
    calc |1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r|
        ≤ (2 : ℝ) ^ r * |(sphericalLegendrePoly n j).eval (Real.cos t)| :=
          abs_one_sub_one_sub_pow_le hle1 r
      _ ≤ (2 : ℝ) ^ r * (sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2) *
            ((j : ℝ) * t) ^ (-(((n : ℝ) - 2) / 2))) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by ring
  have hjt_pos : 0 < (j : ℝ) * t := mul_pos (Nat.cast_pos.mpr (by omega)) ht.1
  have hrpow_sq : (((j : ℝ) * t) ^ (-(((n : ℝ) - 2) / 2))) ^ 2 = (((j : ℝ) * t) ^ (n - 2))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hjt_pos.le,
      show -(((n : ℝ) - 2) / 2) * ((2 : ℕ) : ℝ) = -((n - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring,
      Real.rpow_neg hjt_pos.le, Real.rpow_natCast]
  calc (1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r) ^ 2
      = |1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r| ^ 2 := (sq_abs _).symm
    _ ≤ ((2 : ℝ) ^ r * (sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2)) *
          ((j : ℝ) * t) ^ (-(((n : ℝ) - 2) / 2))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hμ 2
    _ = ((2 : ℝ) ^ r * (sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2))) ^ 2 *
          (((j : ℝ) * t) ^ (n - 2))⁻¹ := by rw [mul_pow, hrpow_sq]

private lemma le_sqrt_mul_of_forall_amgm {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ A : ℝ, 0 < A → w ≤ (A * u + A⁻¹ * v) / 2) :
    w ≤ Real.sqrt (u * v) := by
  by_cases huv : 0 < u ∧ 0 < v
  · have hA : 0 < Real.sqrt (v / u) := Real.sqrt_pos.mpr (div_pos huv.2 huv.1)
    refine (h (Real.sqrt (v / u)) hA).trans_eq ?_
    rw [Real.sqrt_div hv, inv_div]
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr huv.1
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr huv.2
    rw [Real.sqrt_mul hu]
    have hu_eq : u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu).symm
    have hv_eq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv).symm
    field_simp [hsu.ne', hsv.ne']
    nlinarith [hu_eq, hv_eq]
  · have hzero : u = 0 ∨ v = 0 := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · exact Or.inr rfl
        · exact absurd ⟨hu', hv'⟩ huv
    rcases hzero with rfl | rfl
    · rw [zero_mul, Real.sqrt_zero]
      by_contra hlt; push Not at hlt
      have hA : 0 < (v + 1) / w := div_pos (by linarith) hlt
      have h1 := h ((v + 1) / w) hA
      rw [mul_zero, zero_add, inv_div] at h1
      have h2 : w / (v + 1) * v ≤ w := by
        calc w / (v + 1) * v = w * (v / (v + 1)) := by ring
          _ ≤ w * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (by linarith) (by linarith)) hlt.le
          _ = w := mul_one w
      linarith
    · rw [mul_zero, Real.sqrt_zero]
      by_contra hlt; push Not at hlt
      have hA : 0 < w / (u + 1) := div_pos hlt (by linarith)
      have h1 := h (w / (u + 1)) hA
      rw [mul_zero, add_zero] at h1
      have h2 : w / (u + 1) * u ≤ w := by
        calc w / (u + 1) * u = w * (u / (u + 1)) := by ring
          _ ≤ w * 1 := mul_le_mul_of_nonneg_left
              (div_le_one_of_le₀ (by linarith) (by linarith)) hlt.le
          _ = w := mul_one w
      linarith

private lemma zonalHarmonic_apply_self_nonneg {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (ξ : 𝕊 n) :
    0 ≤ (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [zonalHarmonic_apply_self]
  exact Nat.cast_nonneg _

private lemma zonalHarmonic_apply_self_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (ξ : 𝕊 n) :
    (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ ≤
      (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * ((j : ℝ) + 1) ^ (n - 2) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < ((n : ℝ) - 2) / 2 := by linarith
  rw [zonalHarmonic_fin_apply hn j ξ ξ, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ,
    one_pow]
  have hC1 := eval_one_gegenbauerPoly_le_rpow hlam j
  have h2lam1 : 2 * (((n : ℝ) - 2) / 2) - 1 = (n : ℝ) - 3 := by ring
  rw [h2lam1, max_eq_left (by linarith : (0 : ℝ) ≤ (n : ℝ) - 3),
    show (n : ℝ) - 3 = ((n - 3 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; push_cast; ring,
    Real.rpow_natCast] at hC1
  have hcoeff : (2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) ≤ (2 + (n : ℝ)) * ((j : ℝ) + 1) := by
    have hnum : 2 * (j : ℝ) + (n : ℝ) - 2 ≤ (2 + (n : ℝ)) * ((j : ℝ) + 1) := by nlinarith
    exact (div_le_self (by linarith) (by linarith)).trans hnum
  have hge0 : 0 ≤ (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1 :=
    (eval_one_gegenbauerPoly_pos hlam j).le
  calc (2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2) *
          (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval 1
      ≤ ((2 + (n : ℝ)) * ((j : ℝ) + 1)) *
          (Real.exp (((n - 3 : ℕ) : ℝ)) * ((j : ℝ) + 1) ^ (n - 3)) :=
        mul_le_mul hcoeff hC1 hge0 (by positivity)
    _ = (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * ((j : ℝ) + 1) ^ (n - 2) := by
        rw [Nat.cast_sub hn, show n - 2 = (n - 3) + 1 by omega, pow_succ]
        push_cast; ring

end Helpers

/-! ### Section 2: Cap and complement estimates for dyadic Boolean blocks -/

section DyadicBlock

/-- Parseval identity for a finite zonal harmonic kernel `H`. -/
private lemma integral_sq_finsetSum_zonalHarmonic {n : ℕ} (hn : 3 ≤ n) (M : ℕ) (a : ℕ → ℝ)
    (ξ : 𝕊 n) :
    let H : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range M,
      a j * ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
        (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval s
    ∫ y : 𝕊 n, (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2 ∂uniformSphereMeasure (𝔼 n) =
      ∑ j ∈ Finset.range M, (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ := by
  intro H
  have hH_zonal (y : 𝕊 n) : H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ =
      ∑ j ∈ Finset.range M, a j * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) y := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zonalHarmonic_fin_apply hn j ξ y]; ring
  have hsq (y : 𝕊 n) : (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2 =
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        (a j * a k) * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y) := by
    rw [sq, hH_zonal y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hsq]
  have hint_outer (j : ℕ) : Integrable (fun y : 𝕊 n ↦ ∑ k ∈ Finset.range M,
      (a j * a k) * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y))
      (uniformSphereMeasure (𝔼 n)) := by
    have hc : Continuous fun y : 𝕊 n ↦ ∑ k ∈ Finset.range M,
        (a j * a k) * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_inner (j k : ℕ) : Integrable (fun y : 𝕊 n ↦
      (a j * a k) * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y))
      (uniformSphereMeasure (𝔼 n)) := by
    have hc : Continuous fun y : 𝕊 n ↦
        (a j * a k) * ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y) := by
      fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ ↦ hint_outer j]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint_inner j k]
  have hinner (k : ℕ) :
      ∫ y : 𝕊 n, (a j * a k) *
          ((zonalHarmonic j ξ : C(𝕊 n, ℝ)) y * (zonalHarmonic k ξ : C(𝕊 n, ℝ)) y)
        ∂uniformSphereMeasure (𝔼 n) =
      if j = k then (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ else 0 := by
    rw [integral_const_mul, integral_zonalHarmonic_mul_zonalHarmonic j k ξ]
    by_cases hjk : j = k
    · subst hjk; simp [sq]
    · simp [hjk]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq (Finset.range M) j
    (fun _ ↦ (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ), ite_eq_left hj]

/-- Cauchy–Schwarz on a measurable cap for a continuous zonal profile. -/
private lemma setIntegral_abs_le_sqrt_mul_L2 {n : ℕ} {cap : Set (𝕊 n)}
    (hcap_meas : MeasurableSet cap) (ξ : 𝕊 n) {H : ℝ → ℝ} (hH_cont : Continuous H) :
    ∫ y in cap, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) ≤
      Real.sqrt ((uniformSphereMeasure (𝔼 n)).real cap *
        ∫ y : 𝕊 n, (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2 ∂uniformSphereMeasure (𝔼 n)) := by
  have hH_int : Integrable (fun y : 𝕊 n ↦ |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫|)
      (uniformSphereMeasure (𝔼 n)) :=
    (hH_cont.abs.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hH2_int : Integrable (fun y : 𝕊 n ↦ (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2)
      (uniformSphereMeasure (𝔼 n)) :=
    ((hH_cont.pow 2).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine le_sqrt_mul_of_forall_amgm ENNReal.toReal_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) fun A hA ↦ ?_
  have hpt (y : 𝕊 n) : cap.indicator (fun z ↦ |H ⟪(ξ : 𝔼 n), (z : 𝔼 n)⟫|) y ≤
      (A * cap.indicator (1 : (𝕊 n) → ℝ) y + A⁻¹ * (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2) / 2 := by
    by_cases hy : y ∈ cap
    · simp only [indicator_of_mem hy, Pi.one_apply, mul_one]
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
      have hsq0 : 0 ≤ (Real.sqrt A - |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| / Real.sqrt A) ^ 2 := sq_nonneg _
      rw [sub_sq, div_pow, Real.sq_sqrt hA.le, sq_abs] at hsq0
      have hmid : 2 * Real.sqrt A * (|H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| / Real.sqrt A) =
          2 * |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| := by field_simp [hsA.ne']
      rw [hmid, div_eq_inv_mul] at hsq0
      linarith
    · simp only [indicator_of_notMem hy, mul_zero, zero_add]
      positivity
  rw [← integral_indicator hcap_meas]
  have hint1 : Integrable (fun y : 𝕊 n ↦ A * cap.indicator (1 : (𝕊 n) → ℝ) y)
      (uniformSphereMeasure (𝔼 n)) := ((integrable_const (1 : ℝ)).indicator hcap_meas).const_mul A
  have hint2 : Integrable (fun y : 𝕊 n ↦ A⁻¹ * (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2)
      (uniformSphereMeasure (𝔼 n)) := hH2_int.const_mul A⁻¹
  have hint_sum : Integrable (fun y : 𝕊 n ↦
      (A * cap.indicator (1 : (𝕊 n) → ℝ) y + A⁻¹ * (H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2) / 2)
      (uniformSphereMeasure (𝔼 n)) := (hint1.add hint2).div_const 2
  refine (integral_mono (hH_int.indicator hcap_meas) hint_sum hpt).trans_eq ?_
  rw [integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_indicator_one hcap_meas]

/-- The finite zonal kernel for `B_{r, t}^L ∘ (V_{2K} - V_K)` on `𝕊 n`. -/
private def dyadicBooleanKernel (n r L K : ℕ) (t s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (4 * K + 1),
    ((1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r) ^ L *
        sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) *
      ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
      (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval s

private lemma continuous_dyadicBooleanKernel (n r L K : ℕ) (t : ℝ) :
    Continuous (dyadicBooleanKernel n r L K t) := by
  unfold dyadicBooleanKernel; fun_prop

/-- Interior cap $L^1$ bound for `dyadicBooleanKernel`. -/
private lemma dyadic_cap_integral_le {n r : ℕ} (hn : 3 ≤ n) {c_cap : ℝ} (hc_cap_pos : 0 < c_cap)
    (hcap : ∀ (ξ : 𝕊 n) {s : ℝ}, s ∈ Icc (0 : ℝ) Real.pi →
      (uniformSphereMeasure (𝔼 n)).real (closedSphericalCap (ξ : 𝔼 n) (Real.cos s)) ≤
        c_cap * s ^ (n - 1))
    (K : ℕ) (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) (hKt : 1 ≤ (K : ℝ) * t) :
    let L : ℕ := n + 1
    let ξ : 𝕊 n := northPoleS (by omega)
    let r₀ : ℝ := min (2 * (L : ℝ) * (r : ℝ) * t) Real.pi
    let C_μ : ℝ := (2 : ℝ) ^ r * (sphericalLegendreDecayConst n *
        (Real.pi / 2) ^ (((n : ℝ) - 2) / 2))
    let C_dim : ℝ := (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * (5 : ℝ) ^ (n - 2)
    ∫ y in closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀),
        |dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) ≤
      Real.sqrt (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * (5 * (C_μ ^ 2) ^ L * C_dim)) /
        ((K : ℝ) * t) := by
  intro L ξ r₀ C_μ C_dim
  let μ : ℕ → ℝ := fun j ↦ 1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r
  let a : ℕ → ℝ := fun j ↦ (μ j) ^ L * sphereDyadicCutoff ((j : ℝ) / (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : 0 < t := ht.1
  have hCμ_pos : 0 < C_μ := by
    have := sphericalLegendreDecayConst_pos hn; dsimp only [C_μ]; positivity
  have hCdim_pos : 0 < C_dim := by dsimp only [C_dim]; positivity
  have hr₀_mem : r₀ ∈ Icc (0 : ℝ) Real.pi :=
    ⟨le_min (by positivity) Real.pi_pos.le, min_le_right _ _⟩
  have hL2_le : ∫ y : 𝕊 n, (dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2
      ∂uniformSphereMeasure (𝔼 n) ≤
      (5 * (C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 1) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
    change ∫ y : 𝕊 n, (∑ j ∈ Finset.range (4 * K + 1),
        a j * ((2 * (j : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
          (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2
        ∂uniformSphereMeasure (𝔼 n) ≤ _
    rw [integral_sq_finsetSum_zonalHarmonic hn (4 * K + 1) a ξ]
    have hterm : ∀ j ∈ Finset.range (4 * K + 1),
        (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ ≤
          ((C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 2) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
      intro j hj
      by_cases hjK : j ≤ K
      · have hle1 : (j : ℝ) / (K : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hjK) hKpos.le
        have ha0 : a j = 0 := by
          dsimp only [a]; rw [sphereDyadicCutoff_eq_zero_of_le_one hle1, mul_zero]
        rw [ha0, zero_pow two_ne_zero, zero_mul]
        positivity
      · have hj1 : 1 ≤ j := by omega
        have hKlej : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show K ≤ j by omega)
        have hμ2 : (μ j) ^ 2 ≤ C_μ ^ 2 * (((K : ℝ) * t) ^ (n - 2))⁻¹ := by
          refine (sq_abs_boolean_multiplier_le hn hj1 ht).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C_μ)
          exact inv_anti₀ (pow_pos (mul_pos hKpos htpos) _)
            (pow_le_pow_left₀ (mul_nonneg hKpos.le htpos.le)
              (mul_le_mul_of_nonneg_right hKlej htpos.le) _)
        have hψ2 : (sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sphereDyadicCutoff_le_one _) 2).trans_eq
            (one_pow 2)
        have ha2 : (a j) ^ 2 ≤ (C_μ ^ 2) ^ L * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
          calc (a j) ^ 2 = ((μ j) ^ 2) ^ L * (sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) ^ 2 := by
                dsimp only [a]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm L 2]
            _ ≤ ((μ j) ^ 2) ^ L * 1 := mul_le_mul_of_nonneg_left hψ2 (by positivity)
            _ = ((μ j) ^ 2) ^ L := mul_one _
            _ ≤ (C_μ ^ 2 * (((K : ℝ) * t) ^ (n - 2))⁻¹) ^ L :=
                pow_le_pow_left₀ (sq_nonneg _) hμ2 L
            _ = (C_μ ^ 2) ^ L * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
                rw [mul_pow, inv_pow, ← pow_mul ((K : ℝ) * t) (n - 2) L, mul_comm (n - 2) L]
        have hdim_j : (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ ≤ C_dim * (K : ℝ) ^ (n - 2) := by
          refine (zonalHarmonic_apply_self_le hn j ξ).trans ?_
          have hj4K : (j : ℝ) + 1 ≤ 5 * (K : ℝ) := by
            have hle4K : j ≤ 4 * K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hcast : (j : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hle4K
            have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            linarith
          calc (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * ((j : ℝ) + 1) ^ (n - 2)
              ≤ (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * (5 * (K : ℝ)) ^ (n - 2) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hj4K _) (by positivity)
            _ = C_dim * (K : ℝ) ^ (n - 2) := by dsimp only [C_dim]; rw [mul_pow]; ring
        calc (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ
            ≤ ((C_μ ^ 2) ^ L * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹) * (C_dim * (K : ℝ) ^ (n - 2)) :=
              mul_le_mul ha2 hdim_j (zonalHarmonic_apply_self_nonneg hn j ξ) (by positivity)
          _ = ((C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 2) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
              ring
    calc ∑ j ∈ Finset.range (4 * K + 1), (a j) ^ 2 * (zonalHarmonic j ξ : C(𝕊 n, ℝ)) ξ
        ≤ ∑ _j ∈ Finset.range (4 * K + 1),
            ((C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 2) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((4 * K + 1 : ℕ) : ℝ) *
            (((C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 2) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (5 * (K : ℝ)) *
            (((C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 2) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          push_cast; linarith
      _ = (5 * (C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 1) *
            (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ := by
          rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
  have hcap_le : (uniformSphereMeasure (𝔼 n)).real
      (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)) ≤
      c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * t ^ (n - 1) := by
    calc (uniformSphereMeasure (𝔼 n)).real (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀))
        ≤ c_cap * r₀ ^ (n - 1) := hcap ξ hr₀_mem
      _ ≤ c_cap * (2 * (L : ℝ) * (r : ℝ) * t) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hr₀_mem.1 (min_le_left _ _) _) hc_cap_pos.le
      _ = c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * t ^ (n - 1) := by rw [mul_pow]; ring
  have hexp_ge : (n - 1) + 2 ≤ L * (n - 2) := by
    dsimp only [L]
    have h1 : 1 ≤ n - 2 := by omega
    calc (n - 1) + 2 = (n + 1) * 1 := by omega
      _ ≤ (n + 1) * (n - 2) := Nat.mul_le_mul_left _ h1
  have hpow_le : (K : ℝ) ^ (n - 1) * t ^ (n - 1) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹ ≤
      (((K : ℝ) * t) ^ 2)⁻¹ := by
    rw [← mul_pow]
    have hge2 : ((K : ℝ) * t) ^ ((n - 1) + 2) ≤ ((K : ℝ) * t) ^ (L * (n - 2)) :=
      pow_le_pow_right₀ hKt hexp_ge
    rw [pow_add] at hge2
    rw [mul_inv_le_iff₀ (pow_pos (mul_pos hKpos htpos) _)]
    calc ((K : ℝ) * t) ^ (n - 1)
        = (((K : ℝ) * t) ^ 2)⁻¹ * (((K : ℝ) * t) ^ (n - 1) * ((K : ℝ) * t) ^ 2) := by
          field_simp [(pow_pos (mul_pos hKpos htpos) 2).ne']
      _ ≤ (((K : ℝ) * t) ^ 2)⁻¹ * ((K : ℝ) * t) ^ (L * (n - 2)) :=
          mul_le_mul_of_nonneg_left hge2 (by positivity)
  have hprod_le : (uniformSphereMeasure (𝔼 n)).real
      (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)) *
      ∫ y : 𝕊 n, (dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2
        ∂uniformSphereMeasure (𝔼 n) ≤
      (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * (5 * (C_μ ^ 2) ^ L * C_dim)) /
        ((K : ℝ) * t) ^ 2 := by
    calc (uniformSphereMeasure (𝔼 n)).real (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)) *
            ∫ y : 𝕊 n, (dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2
              ∂uniformSphereMeasure (𝔼 n)
        ≤ (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * t ^ (n - 1)) *
            ((5 * (C_μ ^ 2) ^ L * C_dim) * (K : ℝ) ^ (n - 1) *
              (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹) :=
          mul_le_mul hcap_le hL2_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * (5 * (C_μ ^ 2) ^ L * C_dim)) *
            ((K : ℝ) ^ (n - 1) * t ^ (n - 1) * (((K : ℝ) * t) ^ (L * (n - 2)))⁻¹) := by ring
      _ ≤ (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * (5 * (C_μ ^ 2) ^ L * C_dim)) *
            (((K : ℝ) * t) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by rw [div_eq_mul_inv]
  calc ∫ y in closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀),
          |dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n)
      ≤ Real.sqrt ((uniformSphereMeasure (𝔼 n)).real
          (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)) *
          ∫ y : 𝕊 n, (dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫) ^ 2
            ∂uniformSphereMeasure (𝔼 n)) :=
        setIntegral_abs_le_sqrt_mul_L2
          (isClosed_closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)).measurableSet ξ
          (continuous_dyadicBooleanKernel n r L K t)
    _ ≤ Real.sqrt ((c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) *
          (5 * (C_μ ^ 2) ^ L * C_dim)) / ((K : ℝ) * t) ^ 2) := Real.sqrt_le_sqrt hprod_le
    _ = Real.sqrt (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) * (5 * (C_μ ^ 2) ^ L * C_dim)) /
          ((K : ℝ) * t) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq (mul_pos hKpos htpos).le]

/-- Exterior cap-complement $L^1$ bound for `dyadicBooleanKernel`. -/
private lemma dyadic_compl_integral_le {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    {C_loc C_tail : ℝ} (hCloc_pos : 0 < C_loc) (hCtail_pos : 0 < C_tail)
    (hloc : ∀ N : ℕ, 1 ≤ N → ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      |∑' j : ℕ, (2 * (j : ℝ) + 2 * (((n : ℝ) - 2) / 2)) *
          sphereDyadicCutoff ((j : ℝ) / (N : ℝ)) *
          (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval (Real.cos θ)| ≤
        C_loc * (N : ℝ) ^ (2 * (((n : ℝ) - 2) / 2) + 1) / (1 + (N : ℝ) * θ) ^ (n + 1))
    (htail : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) Real.pi,
      ∫ θ in s..Real.pi, θ ^ (n - 2) / (1 + (N : ℝ) * θ) ^ ((n : ℝ) + 1) ≤
        C_tail * (N : ℝ) ^ (-((n : ℝ) - 1)) /
          (1 + (N : ℝ) * s) ^ (((n : ℝ) + 1) - ((n : ℝ) - 1)))
    (K : ℕ) (hK : 1 ≤ K) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    let L : ℕ := n + 1
    let ξ : 𝕊 n := northPoleS (by omega)
    let r₀ : ℝ := min (2 * (L : ℝ) * (r : ℝ) * t) Real.pi
    ∫ y in (closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀))ᶜ,
        |dyadicBooleanKernel n r L K t ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) ≤
      (sphereZonalNormConst n *
        (((2 : ℝ) ^ r) ^ L * (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1) * C_tail)) /
        ((K : ℝ) * t) := by
  intro L ξ r₀
  set H : ℝ → ℝ := dyadicBooleanKernel n r L K t
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : 0 < t := ht.1
  have hnorm_pos : 0 < sphereZonalNormConst n := sphereZonalNormConst_pos (by omega)
  have hH_cont : Continuous H := continuous_dyadicBooleanKernel n r L K t
  have hr₀_mem : r₀ ∈ Icc (0 : ℝ) Real.pi :=
    ⟨le_min (by positivity) Real.pi_pos.le, min_le_right _ _⟩
  let cap : Set (𝕊 n) := closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)
  have hcap_meas : MeasurableSet cap :=
    (isClosed_closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)).measurableSet
  by_cases hpi : Real.pi ≤ 2 * (L : ℝ) * (r : ℝ) * t
  · have hr₀_pi : r₀ = Real.pi := min_eq_right hpi
    have hcap_univ : cap = Set.univ := by
      ext y
      simp only [cap, hr₀_pi, mem_closedSphericalCap, Real.cos_pi, mem_univ, iff_true]
      exact (inner_mem_Icc_of_mem_sphere y ξ).1
    change ∫ y in capᶜ, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) ≤ _
    rw [hcap_univ, compl_univ, Measure.restrict_empty, integral_zero_measure]
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    positivity
  · push Not at hpi
    have hr₀_eq : r₀ = 2 * (L : ℝ) * (r : ℝ) * t := min_eq_left hpi.le
    let M_ext : ℝ := ((2 : ℝ) ^ r) ^ L * (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1)
    have hMext_pos : 0 < M_ext := by
      have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      dsimp only [M_ext]; positivity
    have hH_ext : ∀ θ ∈ Icc r₀ Real.pi,
        |H (Real.cos θ)| ≤ M_ext * (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * θ) ^ (n + 1) := by
      intro θ hθ
      have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hr₀_mem.1.trans hθ.1, hθ.2⟩
      have := nontrivial_euclideanSpace_of_one_le (by omega : 1 ≤ n - 1)
      let e1 : 𝕊 (n - 1) := northPoleS (by omega)
      let y : 𝕊 n := geodesicPoint hn1 θ ξ e1
      have hxy : ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ = Real.cos θ := inner_geodesicPoint hn1 θ ξ e1
      have harccos_xy : Real.arccos ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ = θ := by
        rw [hxy, Real.arccos_cos hθ_mem.1 hθ_mem.2]
      let F_y : (𝕊 n) → ℝ := fun z ↦
        ∑ j ∈ Finset.range (4 * K + 1),
          sphereDyadicCutoff ((j : ℝ) / (K : ℝ)) * (zonalHarmonic j y : C(𝕊 n, ℝ)) z
      have hFy_cont : Continuous F_y :=
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (zonalHarmonic j y : C(𝕊 n, ℝ)).continuous
      have hH_eq_iter : H (Real.cos θ) = (sphericalBooleanMeanFun n r t)^[L] F_y ξ := by
        rw [iterate_sphericalBooleanMeanFun_finsetSum_zonalHarmonic hn r L t (4 * K + 1)
          (fun j ↦ sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) y ξ]
        dsimp only [H, dyadicBooleanKernel]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zonalHarmonic_fin_apply hn j y ξ, real_inner_comm (ξ : 𝔼 n) (y : 𝔼 n), hxy]; ring
      have hFy_bd : ∀ z : 𝕊 n, θ / 2 ≤ Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ →
          |F_y z| ≤ (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1) *
            (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * θ) ^ (n + 1) := by
        intro z hz
        set α : ℝ := Real.arccos ⟪(z : 𝔼 n), (y : 𝔼 n)⟫
        have hα_mem : α ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        have hcosα : Real.cos α = ⟪(z : 𝔼 n), (y : 𝔼 n)⟫ :=
          Real.cos_arccos (inner_mem_Icc_of_mem_sphere z y).1
            (inner_mem_Icc_of_mem_sphere z y).2
        have hFy_eq : F_y z = (1 / ((n : ℝ) - 2)) *
            ∑' j : ℕ, (2 * (j : ℝ) + 2 * (((n : ℝ) - 2) / 2)) *
              sphereDyadicCutoff ((j : ℝ) / (K : ℝ)) *
              (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval (Real.cos α) := by
          have hceil4 : Nat.ceil (max (4 : ℝ) 0 * (K : ℝ)) = 4 * K := by
            rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 4),
              show (4 : ℝ) * (K : ℝ) = ((4 * K : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
          have hzk_sum := zonalKernel_eq_sum (d := n) (B := 4)
            (fun _ hu ↦ sphereDyadicCutoff_eq_zero_of_four_le hu) hK (Real.cos α)
          rw [hceil4] at hzk_sum
          have h1 : F_y z = zonalKernel n sphereDyadicCutoff K (Real.cos α) := by
            rw [hzk_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zonalHarmonic_fin_apply hn j y z, real_inner_comm (z : 𝔼 n) (y : 𝔼 n), hcosα]; ring
          rw [h1, zonalKernel_def, ← tsum_mul_left]
          exact tsum_congr fun j ↦ by ring
        have hden_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        rw [hFy_eq, abs_mul, abs_of_pos (one_div_pos.mpr hden_pos)]
        have hloc_α := hloc K hK α hα_mem
        rw [show 2 * (((n : ℝ) - 2) / 2) + 1 = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub hn1]; push_cast; ring, Real.rpow_natCast] at hloc_α
        have h1Kθ : 0 < 1 + (K : ℝ) * θ := by nlinarith [hθ_mem.1]
        have hpow_denom : ((1 + (K : ℝ) * θ) / 2) ^ (n + 1) ≤ (1 + (K : ℝ) * α) ^ (n + 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) (n + 1)
        calc (1 / ((n : ℝ) - 2)) *
              |∑' j : ℕ, (2 * (j : ℝ) + 2 * (((n : ℝ) - 2) / 2)) *
                sphereDyadicCutoff ((j : ℝ) / (K : ℝ)) *
                (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) j).eval (Real.cos α)|
            ≤ (1 / ((n : ℝ) - 2)) * (C_loc * (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * α) ^ (n + 1)) :=
              mul_le_mul_of_nonneg_left hloc_α (by positivity)
          _ ≤ (1 / ((n : ℝ) - 2)) *
                (C_loc * (K : ℝ) ^ (n - 1) / ((1 + (K : ℝ) * θ) / 2) ^ (n + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_denom
          _ = (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1) *
                (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * θ) ^ (n + 1) := by
              rw [div_pow]; field_simp [hden_pos.ne', h1Kθ.ne']
      rw [hH_eq_iter]
      have hdist : θ / 2 + (L : ℝ) * (r : ℝ) * |t| ≤ Real.arccos ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ := by
        rw [harccos_xy, abs_of_pos htpos]
        have : r₀ ≤ θ := hθ.1
        rw [hr₀_eq] at this; linarith
      have hMnn : 0 ≤ (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1) *
          (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * θ) ^ (n + 1) := by
        have hden_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        have hθnn : 0 ≤ θ := hθ_mem.1
        positivity
      refine (abs_iterate_sphericalBooleanMeanFun_le_of_compl_cap (by omega) r L t
        (R := θ / 2) hMnn hFy_cont y hFy_bd hdist).trans_eq ?_
      dsimp only [M_ext]; ring
    have hcompl_eq : ∫ y in capᶜ, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) =
        sphereZonalNormConst n *
          ∫ θ in r₀..Real.pi, |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2) := by
      rw [← integral_indicator hcap_meas.compl]
      have hind_eq : capᶜ.indicator (fun y : 𝕊 n ↦ |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫|) =
          fun y : 𝕊 n ↦ (Iio (Real.cos r₀)).indicator (fun s ↦ |H s|)
            ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ := by
        funext y
        by_cases hy : y ∈ capᶜ
        · have hlt : ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ < Real.cos r₀ := by
            rw [mem_compl_iff, mem_closedSphericalCap, real_inner_comm] at hy
            exact lt_of_not_ge hy
          rw [indicator_of_mem hy, indicator_of_mem hlt]
        · have hge : ¬(⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫ < Real.cos r₀) := by
            rw [mem_compl_iff, not_not, mem_closedSphericalCap, real_inner_comm] at hy
            exact not_lt.mpr hy
          rw [indicator_of_notMem hy, indicator_of_notMem hge]
      rw [hind_eq, integral_zonal_uniformSphereMeasure (by omega) ξ
        (hH_cont.abs.measurable.indicator measurableSet_Iio).aestronglyMeasurable]
      congr 1
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le hr₀_mem.2]
      have hcongr : ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
          (Iio (Real.cos r₀)).indicator (fun s ↦ |H s|) (Real.cos θ) * (Real.sin θ) ^ (n - 2) =
          (Ioi r₀).indicator (fun θ ↦ |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2)) θ := by
        intro θ hθ
        by_cases hgt : r₀ < θ
        · have hlt : Real.cos θ < Real.cos r₀ :=
            Real.strictAntiOn_cos hr₀_mem ⟨hθ.1.le, hθ.2⟩ hgt
          rw [indicator_of_mem hlt, indicator_of_mem hgt]
        · have hle : ¬(Real.cos θ < Real.cos r₀) := by
            rw [not_lt]
            exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ.2⟩ hr₀_mem (le_of_not_gt hgt)
          rw [indicator_of_notMem hle, zero_mul, indicator_of_notMem hgt]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        setIntegral_indicator measurableSet_Ioi,
        show Ioc (0 : ℝ) Real.pi ∩ Ioi r₀ = Ioc r₀ Real.pi from
          Set.ext fun θ ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩,
            fun h ↦ ⟨⟨hr₀_mem.1.trans_lt h.1, h.2⟩, h.1⟩⟩]
    change ∫ y in capᶜ, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) ≤ _
    rw [hcompl_eq]
    have hint_mono : ∫ θ in r₀..Real.pi, |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2) ≤
        (M_ext * (K : ℝ) ^ (n - 1)) *
          ∫ θ in r₀..Real.pi, θ ^ (n - 2) / (1 + (K : ℝ) * θ) ^ (n + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hr₀_mem.2
        (((hH_cont.abs.comp Real.continuous_cos).mul
          (Real.continuous_sin.pow (n - 2))).intervalIntegrable r₀ Real.pi)
        ((ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hr₀_mem.2]
          exact (continuous_pow (n - 2)).continuousOn.div (by fun_prop) fun θ hθ ↦
            pow_ne_zero (n + 1)
              (by linarith [mul_nonneg hKpos.le (hr₀_mem.1.trans hθ.1)]))).const_mul _)
        fun θ hθ ↦ ?_
      have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨hr₀_mem.1.trans hθ.1, hθ.2⟩
      have hsin_le : (Real.sin θ) ^ (n - 2) ≤ θ ^ (n - 2) :=
        pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_mem.2)
          (Real.sin_le hθ_mem.1) (n - 2)
      calc |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2)
          ≤ (M_ext * (K : ℝ) ^ (n - 1) / (1 + (K : ℝ) * θ) ^ (n + 1)) * θ ^ (n - 2) :=
            mul_le_mul (hH_ext θ hθ) hsin_le
              (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_mem.2) _)
              (by positivity [hθ_mem.1])
        _ = M_ext * (K : ℝ) ^ (n - 1) * (θ ^ (n - 2) / (1 + (K : ℝ) * θ) ^ (n + 1)) := by ring
    have htail_r0 : ∫ θ in r₀..Real.pi, θ ^ (n - 2) / (1 + (K : ℝ) * θ) ^ (n + 1) ≤
        C_tail * (K : ℝ) ^ (-((n : ℝ) - 1)) / (1 + (K : ℝ) * r₀) ^ 2 := by
      have h0 := htail K hK r₀ hr₀_mem
      have hcast_n1 : ((n : ℝ) + 1) - ((n : ℝ) - 1) = (2 : ℝ) := by ring
      rw [hcast_n1, Real.rpow_ofNat] at h0
      refine h0.trans_eq' ?_
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hK_cancel : (K : ℝ) ^ (n - 1) * (K : ℝ) ^ (-((n : ℝ) - 1)) = 1 := by
      rw [← Real.rpow_natCast (K : ℝ) (n - 1), ← Real.rpow_add hKpos,
        Nat.cast_sub hn1, Nat.cast_one, add_neg_cancel, Real.rpow_zero]
    have h1Kr₀ : (K : ℝ) * t ≤ (1 + (K : ℝ) * r₀) ^ 2 := by
      have htr₀ : t ≤ r₀ := by
        rw [hr₀_eq]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ n + 1)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hLr : (1 : ℝ) ≤ 2 * (L : ℝ) * (r : ℝ) := by nlinarith
        nlinarith
      have hKr₀_nn : 0 ≤ (K : ℝ) * r₀ := mul_nonneg hKpos.le hr₀_mem.1
      have h1 : (K : ℝ) * t ≤ 1 + (K : ℝ) * r₀ := by nlinarith
      have h2 : 1 + (K : ℝ) * r₀ ≤ (1 + (K : ℝ) * r₀) ^ 2 := by nlinarith
      exact h1.trans h2
    calc sphereZonalNormConst n *
            ∫ θ in r₀..Real.pi, |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2)
        ≤ sphereZonalNormConst n * ((M_ext * (K : ℝ) ^ (n - 1)) *
            (C_tail * (K : ℝ) ^ (-((n : ℝ) - 1)) / (1 + (K : ℝ) * r₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hint_mono.trans (mul_le_mul_of_nonneg_left htail_r0 (by positivity)))
            hnorm_pos.le
      _ = (sphereZonalNormConst n * (M_ext * C_tail)) / (1 + (K : ℝ) * r₀) ^ 2 := by
          have hmul : sphereZonalNormConst n * (M_ext * (K : ℝ) ^ (n - 1) *
              (C_tail * (K : ℝ) ^ (-((n : ℝ) - 1)) / (1 + (K : ℝ) * r₀) ^ 2)) =
              (sphereZonalNormConst n * (M_ext * C_tail) / (1 + (K : ℝ) * r₀) ^ 2) *
                ((K : ℝ) ^ (n - 1) * (K : ℝ) ^ (-((n : ℝ) - 1))) := by ring
          rw [hmul, hK_cancel, mul_one]
      _ ≤ (sphereZonalNormConst n * (M_ext * C_tail)) / ((K : ℝ) * t) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hKpos htpos) h1Kr₀

/-- Identification of `B_{r, t}^L ∘ (V_{2K} - V_K)` with a finite Gegenbauer zonal convolution. -/
private lemma boolean_pow_comp_dyadic_eq_zonalConvLp {n r L : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 3 ≤ n) (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    ((sphericalBooleanMeanLp n p hn r t) ^ L).comp
      (sphereDeLaValleePoussinLp n p hn (2 * K) (by omega) -
        sphereDeLaValleePoussinLp n p hn K hK) =
      (sphereSurfaceArea n)⁻¹ •
        zonalConvLp n p (by omega) (dyadicBooleanKernel n r L K t)
          (continuous_dyadicBooleanKernel n r L K t).continuousOn := by
  let μ : ℕ → ℝ := fun j ↦ 1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r
  let a : ℕ → ℝ := fun j ↦ (μ j) ^ L * sphereDyadicCutoff ((j : ℝ) / (K : ℝ))
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ContinuousLinearMap.ext fun f ↦ sub_eq_zero.mp <|
    eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  rw [map_sub, ContinuousLinearMap.comp_apply, sub_apply,
    zonalProjectionLp_sphericalBooleanMeanLp_pow, map_sub,
    zonalProjectionLp_sphereDeLaValleePoussinLp, zonalProjectionLp_sphereDeLaValleePoussinLp,
    ← sub_smul, smul_smul]
  have hproj := zonalProjectionLp_zonalConvLp_finsetSum (p := p) hn (4 * K + 1) a j f
  change ((μ j) ^ L *
      (sphereSmoothCutoff ((j : ℝ) / ((2 * K : ℕ) : ℝ)) -
        sphereSmoothCutoff ((j : ℝ) / (K : ℝ)))) • zonalProjectionLp n p hn j f -
    zonalProjectionLp n p hn j
      (((sphereSurfaceArea n)⁻¹ • zonalConvLp n p (by omega)
        (fun s ↦ ∑ k ∈ Finset.range (4 * K + 1),
          a k * ((2 * (k : ℝ) + (n : ℝ) - 2) / ((n : ℝ) - 2)) *
            (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval s)
        (by fun_prop : Continuous _).continuousOn) f) = 0
  rw [hproj]
  have hdiv : (j : ℝ) / ((2 * K : ℕ) : ℝ) = ((j : ℝ) / (K : ℝ)) / 2 := by push_cast; ring
  by_cases hj : j < 4 * K + 1
  · rw [ite_eq_left hj, hdiv]
    change ((μ j) ^ L * sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) • _ -
      ((μ j) ^ L * sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) • _ = 0
    exact sub_self _
  · have hge4 : (4 : ℝ) ≤ (j : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      have hcast : ((4 * K : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 4 * K ≤ j by omega)
      push_cast at hcast; linarith
    have hψ0 : sphereDyadicCutoff ((j : ℝ) / (K : ℝ)) = 0 :=
      sphereDyadicCutoff_eq_zero_of_four_le hge4
    rw [ite_eq_right hj, zero_smul, sub_zero, hdiv]
    change ((μ j) ^ L * sphereDyadicCutoff ((j : ℝ) / (K : ℝ))) •
      zonalProjectionLp n p hn j f = 0
    rw [hψ0, mul_zero, zero_smul]

/-- **Dyadic block operator norm decay**: for `3 ≤ n` and `1 ≤ r`, there exists `C > 0`
depending only on `(n, r)` such that for every `1 ≤ p ≤ ∞`, `K ≥ 1`, and `t ∈ (0, π / 2]`
with `1 ≤ K * t`,
`‖B_{r, t} ^ (n + 1) ∘ (V_{2K} - V_K)‖ ≤ C / (K * t)`. -/
private lemma opNorm_sphericalBooleanMeanLp_pow_comp_dyadic_le {n r : ℕ} (hn : 3 ≤ n)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℕ) (hK : 1 ≤ K) {t : ℝ},
      t ∈ Ioc (0 : ℝ) (Real.pi / 2) → 1 ≤ (K : ℝ) * t →
      ‖((sphericalBooleanMeanLp n p hn r t) ^ (n + 1)).comp
        (sphereDeLaValleePoussinLp n p hn (2 * K) (by omega) -
          sphereDeLaValleePoussinLp n p hn K hK)‖ ≤ C / ((K : ℝ) * t) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam : 0 < ((n : ℝ) - 2) / 2 := by linarith
  have harea_pos : 0 < sphereSurfaceArea n := sphereSurfaceArea_pos hn1
  let L : ℕ := n + 1
  obtain ⟨_, _, c_cap, hc_cap_pos, hcap⟩ :=
    uniformSphereMeasure_real_closedSphericalCap_bounds (d := n) (by omega)
  obtain ⟨C_loc, hCloc_pos, hloc⟩ :=
    abs_tsum_gegenbauerPoly_scaling_le (lam := ((n : ℝ) - 2) / 2) (δ := 1 / 2) (B := 4)
      (c₀ := 0) hlam (by norm_num) (by norm_num) (n + 1)
      (sphereDyadicCutoff_contDiff _)
      (fun _ hu ↦ sphereDyadicCutoff_eq_zero_of_le_one (by linarith [hu.2]))
      (fun _ hu ↦ sphereDyadicCutoff_eq_zero_of_four_le hu)
  obtain ⟨C_tail, hCtail_pos, htail⟩ :=
    integral_rpow_div_one_add_mul_le_tail (d := n) (by omega) (α := (n : ℝ) + 1) (by linarith)
  let C_μ : ℝ := (2 : ℝ) ^ r * (sphericalLegendreDecayConst n *
      (Real.pi / 2) ^ (((n : ℝ) - 2) / 2))
  let C_dim : ℝ := (2 + (n : ℝ)) * Real.exp ((n : ℝ) - 3) * (5 : ℝ) ^ (n - 2)
  let C_in : ℝ := Real.sqrt (c_cap * (2 * (L : ℝ) * (r : ℝ)) ^ (n - 1) *
      (5 * (C_μ ^ 2) ^ L * C_dim))
  let C_out : ℝ := sphereZonalNormConst n *
      (((2 : ℝ) ^ r) ^ L * (C_loc / ((n : ℝ) - 2)) * (2 : ℝ) ^ (n + 1) * C_tail)
  have hCin_nn : 0 ≤ C_in := Real.sqrt_nonneg _
  have hCout_nn : 0 ≤ C_out := by
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have := sphereZonalNormConst_pos (d := n) (by omega)
    dsimp only [C_out]; positivity
  refine ⟨C_in + C_out + 1, by linarith, fun p _ K hK t ht hKt ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : 0 < t := ht.1
  let ξ : 𝕊 n := northPoleS hn1
  set H : ℝ → ℝ := dyadicBooleanKernel n r L K t
  have hH_cont : Continuous H := continuous_dyadicBooleanKernel n r L K t
  have hop_eq := boolean_pow_comp_dyadic_eq_zonalConvLp (p := p) (r := r) (L := L) hn K hK t
  have hschur : ‖((sphericalBooleanMeanLp n p hn r t) ^ L).comp
      (sphereDeLaValleePoussinLp n p hn (2 * K) (by omega) -
        sphereDeLaValleePoussinLp n p hn K hK)‖ ≤
      ∫ y : 𝕊 n, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) := by
    rw [hop_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr harea_pos)]
    calc (sphereSurfaceArea n)⁻¹ * ‖zonalConvLp n p (by omega) H hH_cont.continuousOn‖
        ≤ (sphereSurfaceArea n)⁻¹ * (sphereSurfaceArea (n - 1) *
            ∫ θ in (0 : ℝ)..Real.pi, |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left (opNorm_zonalConvLp_le (by omega) _) (inv_pos.mpr harea_pos).le
      _ = sphereZonalNormConst n *
            ∫ θ in (0 : ℝ)..Real.pi, |H (Real.cos θ)| * (Real.sin θ) ^ (n - 2) := by
          rw [sphereZonalNormConst_eq_div_sphereSurfaceArea (by omega), div_eq_inv_mul, mul_assoc]
      _ = ∫ y : 𝕊 n, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) :=
          (integral_zonal_uniformSphereMeasure (by omega) ξ hH_cont.abs.aestronglyMeasurable).symm
  let r₀ : ℝ := min (2 * (L : ℝ) * (r : ℝ) * t) Real.pi
  let cap : Set (𝕊 n) := closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)
  have hcap_meas : MeasurableSet cap :=
    (isClosed_closedSphericalCap (ξ : 𝔼 n) (Real.cos r₀)).measurableSet
  have hH_int : Integrable (fun y : 𝕊 n ↦ |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫|)
      (uniformSphereMeasure (𝔼 n)) :=
    (hH_cont.abs.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ y : 𝕊 n, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) =
      (∫ y in cap, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n)) +
      (∫ y in capᶜ, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n)) :=
    (integral_add_compl hcap_meas hH_int).symm
  have h1 := dyadic_cap_integral_le (r := r) hn hc_cap_pos (fun x _ hs ↦ (hcap x hs).2) K hK ht hKt
  have h2 := dyadic_compl_integral_le hn hr hCloc_pos hCtail_pos hloc htail K hK ht
  calc ‖((sphericalBooleanMeanLp n p hn r t) ^ L).comp
          (sphereDeLaValleePoussinLp n p hn (2 * K) (by omega) -
            sphereDeLaValleePoussinLp n p hn K hK)‖
      ≤ ∫ y : 𝕊 n, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n) := hschur
    _ = (∫ y in cap, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n)) +
          (∫ y in capᶜ, |H ⟪(ξ : 𝔼 n), (y : 𝔼 n)⟫| ∂uniformSphereMeasure (𝔼 n)) := hsplit
    _ ≤ C_in / ((K : ℝ) * t) + C_out / ((K : ℝ) * t) := add_le_add h1 h2
    _ = (C_in + C_out) / ((K : ℝ) * t) := (add_div _ _ _).symm
    _ ≤ (C_in + C_out + 1) / ((K : ℝ) * t) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hKpos htpos).le

end DyadicBlock

/-! ### Section 3: Operator-norm telescoping and Ditzian–Jackson estimate -/

section DitzianJackson

private lemma two_pow_mul_pos {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : 1 ≤ 2 ^ k * M :=
  Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero k two_ne_zero) (by omega))

/-- Dyadic Boolean block applied to `f`: `u k = B_{r, t}^{n+1} (V_{2^{k+1} M} f - V_{2^k M} f)`. -/
private def dyadicBooleanBlock {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (M : ℕ) (hM : 1 ≤ M) (t : ℝ) (f : Lp ℝ p (σₛ n)) (k : ℕ) : Lp ℝ p (σₛ n) :=
  ((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
    (sphereDeLaValleePoussinLp n p hn (2 * (2 ^ k * M))
        (by have := two_pow_mul_pos hM k; omega) f -
      sphereDeLaValleePoussinLp n p hn (2 ^ k * M) (two_pow_mul_pos hM k) f)

/-- Harmonic-projection telescoping for the pointwise dyadic series in `Lp`. -/
private lemma tsum_dyadicBooleanBlock_eq {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 3 ≤ n)
    (M : ℕ) (hM : 1 ≤ M) (t : ℝ) (f : Lp ℝ p (σₛ n))
    (hsum : Summable (dyadicBooleanBlock (r := r) hn M hM t f)) :
    ∑' k : ℕ, dyadicBooleanBlock (r := r) hn M hM t f k =
      ((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
        (f - sphereDeLaValleePoussinLp n p hn M hM f) := by
  refine sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hn fun j ↦ ?_
  set Pj : Lp ℝ p (σₛ n) →L[ℝ] Lp ℝ p (σₛ n) := zonalProjectionLp n p hn j
  set c : ℝ := (1 - (1 - (sphericalLegendrePoly n j).eval (Real.cos t)) ^ r) ^ (n + 1)
  set v : Lp ℝ p (σₛ n) := Pj f
  set g : ℕ → Lp ℝ p (σₛ n) := fun k ↦
    c • (sphereSmoothCutoff ((j : ℝ) / ((2 ^ k * M : ℕ) : ℝ)) • v)
  have hmap : HasSum (fun k : ℕ ↦ Pj (dyadicBooleanBlock (r := r) hn M hM t f k))
      (Pj (∑' k : ℕ, dyadicBooleanBlock (r := r) hn M hM t f k)) :=
    hsum.hasSum.map Pj Pj.continuous
  have hterm_eq : ∀ k : ℕ,
      Pj (dyadicBooleanBlock (r := r) hn M hM t f k) = g (k + 1) - g k := fun k ↦ by
    have hpow_eq : ((2 * (2 ^ k * M) : ℕ) : ℝ) = ((2 ^ (k + 1) * M : ℕ) : ℝ) := by
      push_cast; ring
    have h1 := zonalProjectionLp_sphericalBooleanMeanLp_pow (p := p) (j := j) hn r (n + 1) t
      (sphereDeLaValleePoussinLp n p hn (2 * (2 ^ k * M))
          (by have := two_pow_mul_pos hM k; omega) f -
        sphereDeLaValleePoussinLp n p hn (2 ^ k * M) (two_pow_mul_pos hM k) f)
    have h2 := zonalProjectionLp_sphereDeLaValleePoussinLp (p := p) hn (2 * (2 ^ k * M))
      (by have := two_pow_mul_pos hM k; omega) j f
    have h3 := zonalProjectionLp_sphereDeLaValleePoussinLp (p := p) hn (2 ^ k * M)
      (two_pow_mul_pos hM k) j f
    change Pj (((sphericalBooleanMeanLp n p hn r t) ^ (n + 1)) _) = _
    rw [h1, map_sub, h2, h3, smul_sub, hpow_eq]
  have hvan : ∀ k ∉ Finset.range (j + 1),
      Pj (dyadicBooleanBlock (r := r) hn M hM t f k) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hjk : j ≤ 2 ^ k * M := by
      have h2k : k < 2 ^ k := Nat.lt_two_pow_self
      exact (show j ≤ 2 ^ k by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have h1 : (j : ℝ) / ((2 ^ k * M : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hjk) (Nat.cast_nonneg _)
    have h2 : (j : ℝ) / ((2 ^ (k + 1) * M : ℕ) : ℝ) ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast hjk.trans
        (by rw [pow_succ', mul_assoc]; exact Nat.le_mul_of_pos_left _ two_pos)
    rw [hterm_eq k]
    change c • (sphereSmoothCutoff _ • v) - c • (sphereSmoothCutoff _ • v) = 0
    rw [sphereSmoothCutoff_eq_one_of_le_one h2, sphereSmoothCutoff_eq_one_of_le_one h1, sub_self]
  have hsum_val : Pj (∑' k : ℕ, dyadicBooleanBlock (r := r) hn M hM t f k) = g (j + 1) - g 0 := by
    rw [← hmap.tsum_eq, tsum_eq_sum hvan]
    simp_rw [hterm_eq]
    exact Finset.sum_range_sub g (j + 1)
  have htop : (j : ℝ) / ((2 ^ (j + 1) * M : ℕ) : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have h1 : j < 2 ^ (j + 1) := (Nat.lt_succ_self j).trans Nat.lt_two_pow_self
    exact_mod_cast h1.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hrhs : Pj (((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
        (f - sphereDeLaValleePoussinLp n p hn M hM f)) = g (j + 1) - g 0 := by
    have hgtop : g (j + 1) = c • v := by
      change c • (sphereSmoothCutoff _ • v) = c • v
      rw [sphereSmoothCutoff_eq_one_of_le_one htop, one_smul]
    have hg0 : g 0 = c • (sphereSmoothCutoff ((j : ℝ) / (M : ℝ)) • v) := by
      change c • (sphereSmoothCutoff ((j : ℝ) / ((2 ^ 0 * M : ℕ) : ℝ)) • v) = _
      rw [pow_zero, one_mul]
    have hB : Pj (((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
        (f - sphereDeLaValleePoussinLp n p hn M hM f)) =
        c • Pj (f - sphereDeLaValleePoussinLp n p hn M hM f) :=
      zonalProjectionLp_sphericalBooleanMeanLp_pow (p := p) (j := j) hn r (n + 1) t
        (f - sphereDeLaValleePoussinLp n p hn M hM f)
    have hV : Pj (sphereDeLaValleePoussinLp n p hn M hM f) =
        sphereSmoothCutoff ((j : ℝ) / (M : ℝ)) • v :=
      zonalProjectionLp_sphereDeLaValleePoussinLp (p := p) hn M hM j f
    calc Pj (((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
            (f - sphereDeLaValleePoussinLp n p hn M hM f))
        = c • Pj (f - sphereDeLaValleePoussinLp n p hn M hM f) := hB
      _ = c • (v - sphereSmoothCutoff ((j : ℝ) / (M : ℝ)) • v) :=
            congr_arg (c • ·) ((map_sub Pj f _).trans (congr_arg (v - ·) hV))
      _ = c • v - c • (sphereSmoothCutoff ((j : ℝ) / (M : ℝ)) • v) := smul_sub _ _ _
      _ = g (j + 1) - g 0 := congr_arg₂ (· - ·) hgtop.symm hg0.symm
  rw [map_sub, hsum_val, hrhs, sub_self]

/-- **Dyadic telescoping contraction**: for `3 ≤ n` and `1 ≤ r`, there exists `Λ₀ ≥ 1`
depending only on `(n, r)` such that for every `1 ≤ p ≤ ∞`, `t ∈ (0, π / 2]`, `M ≥ Λ₀ / t`
(`1 ≤ M`), and `f : Lp ℝ p (σₛ n)`,
`‖B_{r, t} ^ (n + 1) (f - V_M f)‖ ≤ (1 / 2) * ‖f‖`. -/
private lemma norm_sphericalBooleanMeanLp_pow_sub_le {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    ∃ Λ₀ ≥ (1 : ℝ), ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : ℕ) (hM : 1 ≤ M) {t : ℝ},
      t ∈ Ioc (0 : ℝ) (Real.pi / 2) → Λ₀ / t ≤ (M : ℝ) →
      ∀ f : Lp ℝ p (σₛ n),
        ‖((sphericalBooleanMeanLp n p hn r t) ^ (n + 1))
          (f - sphereDeLaValleePoussinLp n p hn M hM f)‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
  obtain ⟨C, hCpos, hdyad⟩ := opNorm_sphericalBooleanMeanLp_pow_comp_dyadic_le hn hr
  refine ⟨max 1 (4 * C), le_max_left _ _, fun p _ M hM t ht hM_ge f ↦ ?_⟩
  have htpos : 0 < t := ht.1
  have hMt : max 1 (4 * C) ≤ (M : ℝ) * t := (div_le_iff₀ htpos).mp hM_ge
  have hMt1 : 1 ≤ (M : ℝ) * t := (le_max_left _ _).trans hMt
  have hu_norm : ∀ k : ℕ,
      ‖dyadicBooleanBlock (r := r) hn M hM t f k‖ ≤
        (C / ((M : ℝ) * t) * ‖f‖) * ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hk_ge : 1 ≤ ((2 ^ k * M : ℕ) : ℝ) * t := by
      push_cast
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hbd := hdyad p (2 ^ k * M) (two_pow_mul_pos hM k) ht hk_ge
    have happly : ‖dyadicBooleanBlock (r := r) hn M hM t f k‖ ≤
        C / (((2 ^ k * M : ℕ) : ℝ) * t) * ‖f‖ := by
      change ‖(((sphericalBooleanMeanLp n p hn r t) ^ (n + 1)).comp
        (sphereDeLaValleePoussinLp n p hn (2 * (2 ^ k * M)) _ -
          sphereDeLaValleePoussinLp n p hn (2 ^ k * M) _)) f‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ f).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg f))
    refine happly.trans_eq ?_
    push_cast
    rw [one_div_pow]
    field_simp [(mul_pos (Nat.cast_pos.mpr (by omega : 0 < M)) htpos).ne',
      (pow_pos (two_pos : (0 : ℝ) < 2) k).ne']
  have hgeom_sum : HasSum (fun k : ℕ ↦ (C / ((M : ℝ) * t) * ‖f‖) * ((1 / 2 : ℝ) ^ k))
      ((C / ((M : ℝ) * t) * ‖f‖) * 2) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
    exact h.mul_left _
  have hu_summable : Summable (dyadicBooleanBlock (r := r) hn M hM t f) :=
    Summable.of_norm_bounded hgeom_sum.summable hu_norm
  rw [← tsum_dyadicBooleanBlock_eq hn M hM t f hu_summable]
  calc ‖∑' k : ℕ, dyadicBooleanBlock (r := r) hn M hM t f k‖
      ≤ (C / ((M : ℝ) * t) * ‖f‖) * 2 := tsum_of_norm_bounded hgeom_sum hu_norm
    _ ≤ (1 / 2 : ℝ) * ‖f‖ := by
        have h4C : 4 * C ≤ (M : ℝ) * t := (le_max_right _ _).trans hMt
        have hcoeff : C / ((M : ℝ) * t) * 2 ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) htpos)]
          linarith
        calc (C / ((M : ℝ) * t) * ‖f‖) * 2 = (C / ((M : ℝ) * t) * 2) * ‖f‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖f‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg f)

/-- **Ditzian–Jackson polynomial approximation estimate on $\mathbb{S}^{n-1}$**:
for every `3 ≤ n` and `1 ≤ r`, there exist `Λ > 0` and `C > 0` depending only on `(n, r)`
such that for every `1 ≤ p ≤ ∞`, `t ∈ (0, π]`, `1 ≤ N` with `Λ / t ≤ N`, and
`f : Lp ℝ p (σₛ n)`,
$$\|f - V_N f\|_{L^p(\mathbb{S}^{n-1})} \le C \, \omega^{2r}(f, t)_p.$$ -/
theorem norm_sub_sphereDeLaValleePoussinLp_le {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) :
    ∃ Λ > 0, ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) (hN : 1 ≤ N) {t : ℝ},
      t ∈ Ioc (0 : ℝ) Real.pi → Λ / t ≤ (N : ℝ) →
      ∀ f : Lp ℝ p (σₛ n),
        ‖f - sphereDeLaValleePoussinLp n p hn N hN f‖ ≤
          C * sphericalModulusOfSmoothness n p hn r f t := by
  obtain ⟨Λ₀, hΛ₀_ge, hcontr⟩ := norm_sphericalBooleanMeanLp_pow_sub_le hn hr
  obtain ⟨C_V, hCV_pos, hCV⟩ := exists_opNorm_sphereDeLaValleePoussinLp_le hn
  let C_rem : ℝ := ((n + 1 : ℕ) : ℝ) * (1 + (2 : ℝ) ^ r) ^ (n + 1)
  refine ⟨2 * (2 * Λ₀ + 4), by linarith, 2 * (1 + C_V) * C_rem, by positivity,
    fun p _ N hN t ht hN_ge f ↦ ?_⟩
  set t' : ℝ := t / 2
  have ht'_pos : 0 < t' := half_pos ht.1
  have ht'_le_half_pi : t' ≤ Real.pi / 2 := div_le_div_of_nonneg_right ht.2 zero_le_two
  have ht'_mem : t' ∈ Ioc (0 : ℝ) (Real.pi / 2) := ⟨ht'_pos, ht'_le_half_pi⟩
  have ht'_le_t : t' ≤ t := half_le_self ht.1.le
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hN_ge' : (2 * Λ₀ + 4) / t' ≤ (N : ℝ) := by
    have : 2 * (2 * Λ₀ + 4) / t = (2 * Λ₀ + 4) / t' := by dsimp only [t']; ring
    linarith
  let M : ℕ := N / 2
  have h2MN : 2 * M ≤ N := Nat.mul_div_le N 2
  have hN_sub1 : (N : ℝ) - 1 ≤ 2 * (M : ℝ) := by
    have hdiv : N ≤ 2 * M + 1 := by dsimp only [M]; omega
    have hcast : (N : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at hcast; linarith
  have hM_ge : Λ₀ / t' ≤ (M : ℝ) := by
    have h2t' : (1 : ℝ) ≤ 4 / t' := by
      rw [le_div_iff₀ ht'_pos]; linarith [ht'_mem.2, hpi4]
    have hN_ge'' : 2 * (Λ₀ / t') + 1 ≤ (N : ℝ) := by
      have : (2 * Λ₀ + 4) / t' = 2 * (Λ₀ / t') + 4 / t' := by ring
      linarith
    linarith
  have hM1 : 1 ≤ M := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      have h1 : (2 : ℝ) ≤ (2 * Λ₀ + 4) / t' := by
        rw [le_div_iff₀ ht'_pos]; linarith [ht'_mem.2, hpi4]
      exact h1.trans hN_ge'
    have hN2' : 2 ≤ N := by exact_mod_cast hN2
    dsimp only [M]; omega
  set g : Lp ℝ p (σₛ n) := f - sphereDeLaValleePoussinLp n p hn N hN f
  set B := sphericalBooleanMeanLp n p hn r t'
  have hVMg : sphereDeLaValleePoussinLp n p hn M hM1 g = 0 :=
    sphereDeLaValleePoussinLp_comp_sub_eq_zero hn hM1 hN h2MN f
  have hBg_le : ‖(B ^ (n + 1)) g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
    have hsub : g - sphereDeLaValleePoussinLp n p hn M hM1 g = g := by rw [hVMg, sub_zero]
    simpa only [hsub] using hcontr p M hM1 ht'_mem hM_ge g
  have hcomm_VB : (sphereDeLaValleePoussinLp n p hn N hN) ((B ^ (n + 1)) f) =
      (B ^ (n + 1)) (sphereDeLaValleePoussinLp n p hn N hN f) := by
    have hc : Commute (sphereDeLaValleePoussinLp n p hn N hN) (B ^ (n + 1)) :=
      (commute_sphericalBooleanMeanLp_sphereDeLaValleePoussinLp hn r t' N hN).symm.pow_right _
    exact DFunLike.congr_fun hc.eq f
  have hdecomp : g =
      ((f - (B ^ (n + 1)) f) - sphereDeLaValleePoussinLp n p hn N hN (f - (B ^ (n + 1)) f)) +
        (B ^ (n + 1)) g := by
    dsimp only [g]
    rw [map_sub, map_sub, hcomm_VB]
    abel
  have hIV_le : ∀ u : Lp ℝ p (σₛ n),
      ‖u - sphereDeLaValleePoussinLp n p hn N hN u‖ ≤ (1 + C_V) * ‖u‖ := fun u ↦ by
    calc ‖u - sphereDeLaValleePoussinLp n p hn N hN u‖
        ≤ ‖u‖ + ‖sphereDeLaValleePoussinLp n p hn N hN u‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + C_V * ‖u‖ :=
          add_le_add_right ((ContinuousLinearMap.le_opNorm _ u).trans
            (mul_le_mul_of_nonneg_right (hCV p N hN) (norm_nonneg u))) _
      _ = (1 + C_V) * ‖u‖ := by ring
  have hrem_le : ‖f - (B ^ (n + 1)) f‖ ≤
      C_rem * sphericalModulusOfSmoothness n p hn r f t := by
    calc ‖f - (B ^ (n + 1)) f‖
        ≤ C_rem * ‖sphericalDiffOp n p hn r t' f‖ :=
          norm_sub_sphericalBooleanMeanLp_pow_le hn r (n + 1) t' f
      _ ≤ C_rem * sphericalModulusOfSmoothness n p hn r f t :=
          mul_le_mul_of_nonneg_left
            (le_sphericalModulusOfSmoothness hn r f ⟨ht'_pos, ht'_le_t⟩) (by positivity)
  have htri : ‖g‖ ≤ (1 + C_V) * (C_rem * sphericalModulusOfSmoothness n p hn r f t) +
      (1 / 2 : ℝ) * ‖g‖ := by
    calc ‖g‖ = ‖((f - (B ^ (n + 1)) f) -
              sphereDeLaValleePoussinLp n p hn N hN (f - (B ^ (n + 1)) f)) +
            (B ^ (n + 1)) g‖ := by rw [← hdecomp]
      _ ≤ ‖(f - (B ^ (n + 1)) f) -
              sphereDeLaValleePoussinLp n p hn N hN (f - (B ^ (n + 1)) f)‖ +
            ‖(B ^ (n + 1)) g‖ := norm_add_le _ _
      _ ≤ (1 + C_V) * ‖f - (B ^ (n + 1)) f‖ + (1 / 2 : ℝ) * ‖g‖ :=
          add_le_add (hIV_le _) hBg_le
      _ ≤ (1 + C_V) * (C_rem * sphericalModulusOfSmoothness n p hn r f t) + (1 / 2 : ℝ) * ‖g‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_left hrem_le (by positivity)) _
  linarith

end DitzianJackson

end MvPolynomial
