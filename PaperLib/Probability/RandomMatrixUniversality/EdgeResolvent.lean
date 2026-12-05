module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Edge Resolvent Integral, `C^5` Cutoff, Poisson Sandwich, and Exact FTC Derivatives

Deterministic spectral and analytic tools for soft-edge universality of Hermitian matrices:
1. `edgeResolventInt A E₁ E₂ η = (1 / π) ∫_{E₁}^{E₂} Im Tr (A - (E + iη) I)⁻¹ dE`, its exact
   `arctan` spectral representation, and nonnegativity for `E₁ ≤ E₂`.
2. Explicit degree-11 polynomial spline `twEdgeCut₁ : ℝ → ℝ` (`1` on `(-∞, 1/3]`, `0` on
   `[2/3, ∞)`, antitone, `ContDiff ℝ 5`, uniformly bounded derivatives up to order 5).
3. Deterministic Poisson sandwich relating `twEdgeCut₁ (edgeResolventInt A E₁ E₂ η)` to the
   largest eigenvalue `hA.eigenvalues₀ ⟨0, by simp [hN]⟩` (lower and upper bounds).
4. Exact FTC derivative identities: `t ↦ edgeResolventInt (A + t • B) E₁ E₂ η` is `C^∞` and for
   all `k ≥ 1`, its `k`-th derivative equals
   `((-1)^k (k - 1)! / π) Im Tr ((B G(E₂))^k - (B G(E₁))^k)`.
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ContDiff

namespace ProbabilityTheory

/-! ### 1. `edgeResolventInt` and exact `arctan` spectral identity -/

/-- Normalized Poisson-smoothed spectral count over `[E₁, E₂]` at resolution `η`:
`(1 / π) ∫_{E₁}^{E₂} Im Tr (A - (E + iη) I)⁻¹ dE`. -/
def edgeResolventInt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ E in E₁..E₂, (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im

/-- Definitional expansion of `edgeResolventInt`. -/
theorem edgeResolventInt_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E₁ E₂ η : ℝ) :
    edgeResolventInt A E₁ E₂ η =
      (1 / Real.pi) * ∫ E in E₁..E₂, (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im := (rfl)

section ResolventArctan

private lemma im_inv_sub_complex (lam E η : ℝ) :
    (((lam : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im = η / ((E - lam) ^ 2 + η ^ 2) := by
  have hsub : (lam : ℂ) - (⟨E, η⟩ : ℂ) = ⟨lam - E, -η⟩ := by apply Complex.ext <;> simp
  rw [hsub, Complex.inv_im, Complex.normSq_apply]; dsimp only; ring

private lemma trace_im_resolvent_eq_sum_eigenvalues₀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E η : ℝ} (hη : 0 < η) :
    (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im =
      ∑ k : Fin (Fintype.card (Fin N)), η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2) := by
  have hnotmem : (⟨E, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by change (⟨E, η⟩ : ℂ).im ≠ 0; exact hη.ne')
  rw [hA.trace_inv_sub_smul_one hnotmem, Complex.im_sum]
  change (∑ j : Fin N, (((hA.eigenvalues j : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im) = _
  simp_rw [im_inv_sub_complex]
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    (fun k : Fin (Fintype.card (Fin N)) ↦ η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2))

private lemma hasDerivAt_arctan_div (lam η E : ℝ) (hη : 0 < η) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - lam) / η))
      (η / ((E - lam) ^ 2 + η ^ 2)) E := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (x - lam) / η) (1 / η) E :=
    ((hasDerivAt_id E).sub_const lam).div_const η
  refine ((Real.hasDerivAt_arctan ((E - lam) / η)).comp E hlin).congr_deriv ?_
  have hden : (E - lam) ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp [hη.ne', hden]; ring

end ResolventArctan

/-- **Exact `arctan` formula** for `edgeResolventInt` of a Hermitian matrix. -/
theorem edgeResolventInt_eq_sum_arctan {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    edgeResolventInt A E₁ E₂ η =
      ∑ k : Fin (Fintype.card (Fin N)), (1 / Real.pi) *
        (Real.arctan ((E₂ - hA.eigenvalues₀ k) / η) -
          Real.arctan ((E₁ - hA.eigenvalues₀ k) / η)) := by
  rw [edgeResolventInt_def]
  simp_rw [trace_im_resolvent_eq_sum_eigenvalues₀ hA hη]
  have hint (k : Fin (Fintype.card (Fin N))) :
      IntervalIntegrable (fun E : ℝ ↦ η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)) volume E₁ E₂ :=
    (Continuous.div continuous_const
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun E ↦ (by positivity : (E - hA.eigenvalues₀ k) ^ 2 + η ^ 2 ≠ 0)).intervalIntegrable E₁ E₂
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ hint k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun E _ ↦ hasDerivAt_arctan_div (hA.eigenvalues₀ k) η E hη) (hint k)

/-- Nonnegativity of `edgeResolventInt A E₁ E₂ η` when `E₁ ≤ E₂` and `0 < η`. -/
theorem edgeResolventInt_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E₁ E₂ η : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) :
    0 ≤ edgeResolventInt A E₁ E₂ η := by
  rw [edgeResolventInt_eq_sum_arctan hA E₁ E₂ hη]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ?_
  exact sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))

/-! ### 2. Explicit degree-11 polynomial spline `C^5` cutoff `twEdgeCut₁` -/

/-- Explicit `C^5` monotone cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`, constructed
via a degree-11 Hermite spline on `[1/3, 2/3]`. -/
def twEdgeCut₁ (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then 1
  else if x < 2 / 3 then
    let u := 3 * x - 1
    1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11
  else 0

/-- Definitional expansion of `twEdgeCut₁`. -/
theorem twEdgeCut_def₁ (x : ℝ) : twEdgeCut₁ x =
    if x ≤ 1 / 3 then 1
    else if x < 2 / 3 then
      let u := 3 * x - 1
      1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11
    else 0 := (rfl)

section CutoffSpline

private def edgeSpline (u : ℝ) : ℝ :=
  1 - 462 * u ^ 6 + 1980 * u ^ 7 - 3465 * u ^ 8 + 3080 * u ^ 9 - 1386 * u ^ 10 + 252 * u ^ 11

private def edgeSplineD : ℕ → ℝ → ℝ
  | 0, u => edgeSpline u
  | 1, u => -2772 * u ^ 5 * (1 - u) ^ 5
  | 2, u => -13860 * u ^ 4 * (1 - u) ^ 4 * (1 - 2 * u)
  | 3, u => -55440 * u ^ 3 * (1 - u) ^ 3 * (1 - 9 / 2 * u + 9 / 2 * u ^ 2)
  | 4, u => -166320 * u ^ 2 * (1 - u) ^ 2 * (1 - 8 * u + 18 * u ^ 2 - 12 * u ^ 3)
  | 5, u => -332640 * u * (1 - u) * (1 - 14 * u + 56 * u ^ 2 - 84 * u ^ 3 + 42 * u ^ 4)
  | _ + 6, _ => 0

private lemma edgeSplineD_zero_val :
    edgeSplineD 0 0 = 1 ∧ edgeSplineD 0 1 = 0 ∧
    (∀ k, 1 ≤ k → k ≤ 5 → edgeSplineD k 0 = 0 ∧ edgeSplineD k 1 = 0) := by
  refine ⟨by simp [edgeSplineD, edgeSpline], by norm_num [edgeSplineD, edgeSpline], ?_⟩
  intro k hk1 hk5
  interval_cases k <;> norm_num [edgeSplineD]

private lemma hasDerivAt_edgeSplineD {k : ℕ} (hk : k < 5) (u : ℝ) :
    HasDerivAt (edgeSplineD k) (edgeSplineD (k + 1) u) u := by
  interval_cases k
  · dsimp only [edgeSplineD, edgeSpline]
    have h := ((((((hasDerivAt_const u (1 : ℝ)).sub
        ((hasDerivAt_pow 6 u).const_mul 462)).add
        ((hasDerivAt_pow 7 u).const_mul 1980)).sub
        ((hasDerivAt_pow 8 u).const_mul 3465)).add
        ((hasDerivAt_pow 9 u).const_mul 3080)).sub
        ((hasDerivAt_pow 10 u).const_mul 1386)).add
        ((hasDerivAt_pow 11 u).const_mul 252)
    exact h.congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -2772 * x ^ 5) (-2772 * (5 * u ^ 4)) u :=
      (hasDerivAt_pow 5 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 5) (5 * (1 - u) ^ 4 * (-1)) u :=
      ((hasDerivAt_pow 5 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -13860 * x ^ 4) (-13860 * (4 * u ^ 3)) u :=
      (hasDerivAt_pow 4 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 4) (4 * (1 - u) ^ 3 * (-1)) u :=
      ((hasDerivAt_pow 4 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) u :=
      (((hasDerivAt_id u).const_mul 2).const_sub (1 : ℝ)).congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -13860 * x ^ 4 * (1 - x) ^ 4)
        ((-13860 * (4 * u ^ 3)) * (1 - u) ^ 4 + (-13860 * u ^ 4) * (4 * (1 - u) ^ 3 * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -55440 * x ^ 3) (-55440 * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul _
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u :=
      ((hasDerivAt_pow 3 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 9 / 2 * x + 9 / 2 * x ^ 2)
        (-9 / 2 + 9 * u) u := by
      have := (((hasDerivAt_id u).const_mul (9 / 2)).const_sub (1 : ℝ)).add
        ((hasDerivAt_pow 2 u).const_mul (9 / 2))
      exact this.congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -55440 * x ^ 3 * (1 - x) ^ 3)
        ((-55440 * (3 * u ^ 2)) * (1 - u) ^ 3 + (-55440 * u ^ 3) * (3 * (1 - u) ^ 2 * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)
  · dsimp only [edgeSplineD]
    have h1 : HasDerivAt (fun x : ℝ ↦ -166320 * x ^ 2) (-166320 * (2 * u)) u :=
      (hasDerivAt_pow 2 u).const_mul (-166320 : ℝ) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - u) * (-1)) u :=
      ((hasDerivAt_pow 2 (1 - u)).comp u ((hasDerivAt_id u).const_sub (1 : ℝ))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 - 8 * x + 18 * x ^ 2 - 12 * x ^ 3)
        (-8 + 36 * u - 36 * u ^ 2) u := by
      have := ((((hasDerivAt_id u).const_mul 8).const_sub (1 : ℝ)).add
        ((hasDerivAt_pow 2 u).const_mul 18)).sub ((hasDerivAt_pow 3 u).const_mul 12)
      exact this.congr_deriv (by ring)
    have h12 : HasDerivAt (fun x : ℝ ↦ -166320 * x ^ 2 * (1 - x) ^ 2)
        ((-166320 * (2 * u)) * (1 - u) ^ 2 + (-166320 * u ^ 2) * (2 * (1 - u) * (-1))) u :=
      h1.mul h2
    exact (h12.mul h3).congr_deriv (by ring)

private lemma continuous_edgeSplineD : ∀ k : ℕ, Continuous (edgeSplineD k)
  | 0 => by unfold edgeSplineD edgeSpline; fun_prop
  | 1 => by unfold edgeSplineD; fun_prop
  | 2 => by unfold edgeSplineD; fun_prop
  | 3 => by unfold edgeSplineD; fun_prop
  | 4 => by unfold edgeSplineD; fun_prop
  | 5 => by unfold edgeSplineD; fun_prop
  | _ + 6 => by unfold edgeSplineD; exact continuous_const

private def edgeCutoffD (k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (if k = 0 then 1 else 0)
  else if x < 2 / 3 then (3 : ℝ) ^ k * edgeSplineD k (3 * x - 1)
  else 0

private lemma edgeCutoff_eq_edgeCutoffD : twEdgeCut₁ = edgeCutoffD 0 := by
  funext x
  by_cases h1 : x ≤ 1 / 3
  · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_left h1, ite_eq_left h1, ite_eq_left rfl]
  · by_cases h2 : x < 2 / 3
    · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_right h1, ite_eq_right h1, ite_eq_left h2,
        ite_eq_left h2, pow_zero, one_mul]; rfl
    · rw [twEdgeCut_def₁, edgeCutoffD, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2,
        ite_eq_right h2]

private lemma edgeCutoffD_eq_left {k : ℕ} {x : ℝ} (hx : x ≤ 1 / 3) :
    edgeCutoffD k x = if k = 0 then 1 else 0 := by
  rw [edgeCutoffD, ite_eq_left hx]

private lemma edgeCutoffD_eq_mid {k : ℕ} (hk : k ≤ 5) {x : ℝ}
    (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    edgeCutoffD k x = (3 : ℝ) ^ k * edgeSplineD k (3 * x - 1) := by
  rcases eq_or_lt_of_le hx1 with rfl | hgt1
  · rw [edgeCutoffD, ite_eq_left le_rfl]
    rw [show 3 * ((1 : ℝ) / 3) - 1 = 0 by ring]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp [edgeSplineD_zero_val.1]
    · simp [hpos.ne', (edgeSplineD_zero_val.2.2 k hpos hk).1]
  · rcases eq_or_lt_of_le hx2 with rfl | hlt2
    · rw [edgeCutoffD, ite_eq_right (by norm_num : ¬ ((2 : ℝ) / 3 ≤ 1 / 3)),
        ite_eq_right (lt_irrefl _)]
      rw [show 3 * ((2 : ℝ) / 3) - 1 = 1 by ring]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [edgeSplineD_zero_val.2.1]
      · simp [(edgeSplineD_zero_val.2.2 k hpos hk).2]
    · rw [edgeCutoffD, ite_eq_right (not_le.mpr hgt1), ite_eq_left hlt2]

private lemma edgeCutoffD_eq_right {k : ℕ} {x : ℝ} (hx : 2 / 3 ≤ x) :
    edgeCutoffD k x = 0 := by
  rw [edgeCutoffD, ite_eq_right (by linarith), ite_eq_right (not_lt.mpr hx)]

private lemma hasDerivAt_edgeCutoffD {k : ℕ} (hk : k < 5) (x : ℝ) :
    HasDerivAt (edgeCutoffD k) (edgeCutoffD (k + 1) x) x := by
  have hk5 : k ≤ 5 := hk.le
  have hmid_all (y : ℝ) : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ k * edgeSplineD k (3 * t - 1))
      ((3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * y - 1)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t - 1) 3 y := by
      simpa using ((hasDerivAt_id y).const_mul 3).sub_const 1
    exact (((hasDerivAt_edgeSplineD hk (3 * y - 1)).comp y hlin).const_mul
      ((3 : ℝ) ^ k)).congr_deriv (by rw [pow_succ]; ring)
  rcases lt_trichotomy x (1 / 3) with hlt1 | rfl | hgt1
  · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun _ ↦ if k = 0 then (1 : ℝ) else 0 := by
      filter_upwards [Iic_mem_nhds hlt1] with t ht; exact edgeCutoffD_eq_left ht
    rw [edgeCutoffD_eq_left hlt1.le, ite_eq_right (Nat.succ_ne_zero k)]
    exact (hasDerivAt_const x _).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (edgeCutoffD k) 0 (Iic (1 / 3 : ℝ)) (1 / 3) :=
      (hasDerivAt_const (1 / 3 : ℝ) _).hasDerivWithinAt.congr
        (fun t ht ↦ edgeCutoffD_eq_left ht) (edgeCutoffD_eq_left le_rfl)
    have hright : HasDerivWithinAt (edgeCutoffD k) 0 (Ici (1 / 3 : ℝ)) (1 / 3) := by
      have hIcc : HasDerivWithinAt (edgeCutoffD k) 0 (Icc (1 / 3 : ℝ) (2 / 3)) (1 / 3) := by
        have hval : (3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * (1 / 3 : ℝ) - 1) = 0 := by
          rw [show 3 * ((1 : ℝ) / 3) - 1 = 0 by ring,
            (edgeSplineD_zero_val.2.2 (k + 1) (Nat.succ_pos k) (by omega)).1, mul_zero]
        refine (hval ▸ (hmid_all (1 / 3)).hasDerivWithinAt).congr
          (fun t ht ↦ edgeCutoffD_eq_mid hk5 ht.1 ht.2)
          (edgeCutoffD_eq_mid hk5 le_rfl (by norm_num))
      exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    rwa [edgeCutoffD_eq_left le_rfl, ite_eq_right (Nat.succ_ne_zero k)]
  · rcases lt_trichotomy x (2 / 3) with hlt2 | rfl | hgt2
    · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun t ↦ (3 : ℝ) ^ k * edgeSplineD k (3 * t - 1) := by
        filter_upwards [Icc_mem_nhds hgt1 hlt2] with t ht; exact edgeCutoffD_eq_mid hk5 ht.1 ht.2
      rw [edgeCutoffD_eq_mid (by omega) hgt1.le hlt2.le]
      exact (hmid_all x).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt (edgeCutoffD k) 0 (Iic (2 / 3 : ℝ)) (2 / 3) := by
        have hIcc : HasDerivWithinAt (edgeCutoffD k) 0 (Icc (1 / 3 : ℝ) (2 / 3)) (2 / 3) := by
          have hval : (3 : ℝ) ^ (k + 1) * edgeSplineD (k + 1) (3 * (2 / 3 : ℝ) - 1) = 0 := by
            rw [show 3 * ((2 : ℝ) / 3) - 1 = 1 by ring,
              (edgeSplineD_zero_val.2.2 (k + 1) (Nat.succ_pos k) (by omega)).2, mul_zero]
          refine (hval ▸ (hmid_all (2 / 3)).hasDerivWithinAt).congr
            (fun t ht ↦ edgeCutoffD_eq_mid hk5 ht.1 ht.2)
            (edgeCutoffD_eq_mid hk5 (by norm_num) le_rfl)
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      have hright : HasDerivWithinAt (edgeCutoffD k) 0 (Ici (2 / 3 : ℝ)) (2 / 3) :=
        (hasDerivAt_const (2 / 3 : ℝ) 0).hasDerivWithinAt.congr
          (fun t ht ↦ edgeCutoffD_eq_right ht) (edgeCutoffD_eq_right le_rfl)
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rwa [edgeCutoffD_eq_right le_rfl]
    · have hev : edgeCutoffD k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ici_mem_nhds hgt2] with t ht; exact edgeCutoffD_eq_right ht
      rw [edgeCutoffD_eq_right hgt2.le]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev

private lemma continuous_edgeCutoffD {k : ℕ} (hk : k ≤ 5) : Continuous (edgeCutoffD k) := by
  by_cases hlt : k < 5
  · exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_edgeCutoffD hlt x).continuousAt
  · have hk5 : k = 5 := by omega
    subst hk5
    rw [continuous_iff_continuousAt]; intro x
    have hcont_mid : Continuous fun t : ℝ ↦ (3 : ℝ) ^ 5 * edgeSplineD 5 (3 * t - 1) :=
      continuous_const.mul ((continuous_edgeSplineD 5).comp (by fun_prop))
    rcases lt_trichotomy x (1 / 3) with hlt1 | rfl | hgt1
    · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iic (1 / 3), Iic_mem_nhds hlt1, fun t ht ↦ (edgeCutoffD_eq_left ht).symm⟩)
    · have hl : ContinuousWithinAt (edgeCutoffD 5) (Iic (1 / 3 : ℝ)) (1 / 3) :=
        continuousWithinAt_const.congr (fun t ht ↦ edgeCutoffD_eq_left ht)
          (edgeCutoffD_eq_left le_rfl)
      have hr : ContinuousWithinAt (edgeCutoffD 5) (Ici (1 / 3 : ℝ)) (1 / 3) := by
        have hIcc : ContinuousWithinAt (edgeCutoffD 5) (Icc (1 / 3 : ℝ) (2 / 3)) (1 / 3) :=
          hcont_mid.continuousWithinAt.congr (fun t ht ↦ edgeCutoffD_eq_mid le_rfl ht.1 ht.2)
            (edgeCutoffD_eq_mid le_rfl le_rfl (by norm_num))
        exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
    · rcases lt_trichotomy x (2 / 3) with hlt2 | rfl | hgt2
      · exact hcont_mid.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Icc (1 / 3) (2 / 3), Icc_mem_nhds hgt1 hlt2,
            fun t ht ↦ (edgeCutoffD_eq_mid le_rfl ht.1 ht.2).symm⟩)
      · have hl : ContinuousWithinAt (edgeCutoffD 5) (Iic (2 / 3 : ℝ)) (2 / 3) := by
          have hIcc : ContinuousWithinAt (edgeCutoffD 5) (Icc (1 / 3 : ℝ) (2 / 3)) (2 / 3) :=
            hcont_mid.continuousWithinAt.congr (fun t ht ↦ edgeCutoffD_eq_mid le_rfl ht.1 ht.2)
              (edgeCutoffD_eq_mid le_rfl (by norm_num) le_rfl)
          exact hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num : (1 / 3 : ℝ) < 2 / 3))
        have hr : ContinuousWithinAt (edgeCutoffD 5) (Ici (2 / 3 : ℝ)) (2 / 3) :=
          continuousWithinAt_const.congr (fun t ht ↦ edgeCutoffD_eq_right ht)
            (edgeCutoffD_eq_right le_rfl)
        have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
      · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ici (2 / 3), Ici_mem_nhds hgt2, fun t ht ↦ (edgeCutoffD_eq_right ht).symm⟩)

private lemma iteratedDeriv_edgeCutoffD : ∀ {k : ℕ}, k ≤ 5 →
    iteratedDeriv k (edgeCutoffD 0) = edgeCutoffD k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [iteratedDeriv_succ, iteratedDeriv_edgeCutoffD (by omega)]
    funext x; exact (hasDerivAt_edgeCutoffD (by omega) x).deriv

end CutoffSpline

/-- `twEdgeCut₁ x = 1` for all `x ≤ 1 / 3`. -/
private lemma edgeCutoff_of_le {x : ℝ} (hx : x ≤ 1 / 3) : twEdgeCut₁ x = 1 := by
  rw [edgeCutoff_eq_edgeCutoffD, edgeCutoffD_eq_left hx]; rfl

/-- `twEdgeCut₁ x = 0` for all `x ≥ 2 / 3`. -/
@[simp] theorem edgeCutoff_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : twEdgeCut₁ x = 0 := by
  rw [edgeCutoff_eq_edgeCutoffD, edgeCutoffD_eq_right hx]

/-- `twEdgeCut₁ 0 = 1`. -/
@[simp] theorem twEdgeCut_zero₁ : twEdgeCut₁ 0 = 1 := edgeCutoff_of_le (by norm_num)

/-- `twEdgeCut₁ 1 = 0`. -/
@[simp] theorem twEdgeCut_one₁ : twEdgeCut₁ 1 = 0 := edgeCutoff_of_ge (by norm_num)

/-- `twEdgeCut₁` is antitone on `ℝ`. -/
theorem tw_anti_edgeCut₁ : Antitone twEdgeCut₁ := by
  rw [edgeCutoff_eq_edgeCutoffD]
  refine antitone_of_deriv_nonpos
    (fun x ↦ (hasDerivAt_edgeCutoffD (k := 0) (by omega) x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_edgeCutoffD (k := 0) (by omega) x).deriv]
  by_cases h1 : x ≤ 1 / 3
  · rw [edgeCutoffD_eq_left h1]; norm_num
  · by_cases h2 : x ≤ 2 / 3
    · rw [edgeCutoffD_eq_mid (by omega) (le_of_not_ge h1) h2]
      dsimp only [edgeSplineD]
      have hu0 : 0 ≤ 3 * x - 1 := by linarith
      have hu1 : 0 ≤ 1 - (3 * x - 1) := by linarith
      have hprod : 0 ≤ (3 * x - 1) ^ 5 * (1 - (3 * x - 1)) ^ 5 := by positivity
      rw [pow_one]; nlinarith
    · rw [edgeCutoffD_eq_right (le_of_not_ge h2)]

/-- `0 ≤ twEdgeCut₁ x ≤ 1` for all `x : ℝ`. -/
theorem edgeCutoff_bounds (x : ℝ) : 0 ≤ twEdgeCut₁ x ∧ twEdgeCut₁ x ≤ 1 := by
  constructor
  · by_cases h : x ≤ 2 / 3
    · exact (edgeCutoff_of_ge le_rfl).symm.le.trans (tw_anti_edgeCut₁ h)
    · rw [edgeCutoff_of_ge (le_of_not_ge h)]
  · by_cases h : 1 / 3 ≤ x
    · exact (tw_anti_edgeCut₁ h).trans (edgeCutoff_of_le le_rfl).le
    · rw [edgeCutoff_of_le (le_of_not_ge h)]

/-- `twEdgeCut₁` is `C^5` on `ℝ`. -/
theorem tw_cd_edgeCut₁ : ContDiff ℝ 5 twEdgeCut₁ := by
  have hrec : ∀ m : ℕ, m ≤ 5 → ContDiff ℝ (5 - m : ℕ) (edgeCutoffD m) := by
    intro m hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero =>
      have hm5 : m = 5 := by omega
      subst hm5; simpa [contDiff_zero] using continuous_edgeCutoffD le_rfl
    | succ d ih =>
      have hsub : 5 - m = (5 - (m + 1)) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_edgeCutoffD (by omega) x).differentiableAt, ?_, ?_⟩
      · simp
      · have hder : deriv (edgeCutoffD m) = edgeCutoffD (m + 1) :=
          funext fun x ↦ (hasDerivAt_edgeCutoffD (by omega) x).deriv
        rw [hder]; exact ih (m + 1) (by omega) (by omega)
  rw [edgeCutoff_eq_edgeCutoffD]
  exact hrec 0 (Nat.zero_le 5)

/-- Uniform bound on `|iteratedDeriv k twEdgeCut₁ x|` for all `k ≤ 5` and all `x : ℝ`. -/
theorem tw_ex_bd_iterDeriv_edgeCut₁ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k twEdgeCut₁ x| ≤ C := by
  have hbd_each (k : ℕ) (hk : k ≤ 5) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ x : ℝ, |edgeCutoffD k x| ≤ Ck := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3)).exists_bound_of_continuousOn
      (continuous_edgeCutoffD hk).continuousOn
    refine ⟨max 1 M, le_trans zero_le_one (le_max_left _ _), fun x ↦ ?_⟩
    by_cases h1 : x ≤ 1 / 3
    · rw [edgeCutoffD_eq_left h1]; split_ifs <;> simp
    · by_cases h2 : x ≤ 2 / 3
      · have hmx : |edgeCutoffD k x| ≤ M := by
          simpa [Real.norm_eq_abs] using hM x ⟨le_of_not_ge h1, h2⟩
        exact hmx.trans (le_max_right _ _)
      · rw [edgeCutoffD_eq_right (le_of_not_ge h2), abs_zero]
        exact le_trans zero_le_one (le_max_left _ _)
  choose Ck hCk_nn hCk using fun k : Fin 6 ↦ hbd_each k.1 (Nat.lt_succ_iff.mp k.2)
  let C : ℝ := ∑ k : Fin 6, Ck k
  refine ⟨C, Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun k hk x ↦ ?_⟩
  rw [edgeCutoff_eq_edgeCutoffD, congr_fun (iteratedDeriv_edgeCutoffD hk) x]
  exact (hCk ⟨k, Nat.lt_succ_of_le hk⟩ x).trans
    (Finset.single_le_sum (f := Ck) (fun i _ ↦ hCk_nn i)
      (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin 6)))

/-! ### 3. Deterministic Poisson sandwich for the largest eigenvalue -/

/-- **Poisson sandwich lower bound**: for Hermitian `A` and `4 η ≤ l₁`,
if `λ_max(A) ≤ E₂ - l₁`, then `twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤ 1_{λ_max ≤ E₁ + l₁}`. -/
theorem edgeCutoff_edgeResolventInt_le_of_eig_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (h4η : 4 * η ≤ l₁)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₂ - l₁) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤
      if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then 1 else 0 := by
  let idx0 : Fin (Fintype.card (Fin N)) := ⟨0, by simp [hN]⟩
  by_cases hle : hA.eigenvalues₀ idx0 ≤ E₁ + l₁
  · rw [ite_eq_left hle]; exact (edgeCutoff_bounds _).2
  · rw [ite_eq_right hle]
    push Not at hle
    have hE12 : E₁ ≤ E₂ := by linarith
    have hge_two_thirds : (2 : ℝ) / 3 ≤ edgeResolventInt A E₁ E₂ η := by
      rw [edgeResolventInt_eq_sum_arctan hA E₁ E₂ hη]
      have hterm_nn (k : Fin (Fintype.card (Fin N))) : 0 ≤ (1 / Real.pi) *
          (Real.arctan ((E₂ - hA.eigenvalues₀ k) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ k) / η)) :=
        mul_nonneg (by positivity)
          (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le)))
      have hsingle := Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ idx0)
      have hhi : (4 : ℝ) ≤ (E₂ - hA.eigenvalues₀ idx0) / η := by
        rw [le_div_iff₀ hη]; linarith
      have hlo : (E₁ - hA.eigenvalues₀ idx0) / η ≤ -4 := by
        rw [div_le_iff₀ hη]; linarith
      have hsqrt3 : Real.sqrt 3 ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hpi3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
        rw [← Real.tan_pi_div_three, Real.arctan_tan (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])]
      have harctan_hi : Real.pi / 3 ≤ Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) :=
        hpi3 ▸ Real.arctan_mono (hsqrt3.trans hhi)
      have harctan_lo : Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) ≤ -(Real.pi / 3) := by
        have h1 : Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) ≤ Real.arctan (-4) :=
          Real.arctan_mono hlo
        rw [Real.arctan_neg] at h1
        have h4 : Real.pi / 3 ≤ Real.arctan 4 := hpi3 ▸ Real.arctan_mono hsqrt3
        linarith
      have h23 : (2 : ℝ) / 3 ≤ (1 / Real.pi) *
          (Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η)) := by
        have hdiff : 2 * Real.pi / 3 ≤ Real.arctan ((E₂ - hA.eigenvalues₀ idx0) / η) -
            Real.arctan ((E₁ - hA.eigenvalues₀ idx0) / η) := by linarith
        calc (2 : ℝ) / 3 = (1 / Real.pi) * (2 * Real.pi / 3) := by
              field_simp [Real.pi_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
      exact h23.trans hsingle
    rw [edgeCutoff_of_ge hge_two_thirds]

/-- Unconditional Poisson sandwich lower bound:
`twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤ 1_{λ_max ≤ E₁ + l₁} + 1_{E₂ - l₁ < λ_max}`. -/
theorem edgeCutoff_edgeResolventInt_le_indicator_add {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (h4η : 4 * η ≤ l₁) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) ≤
      (if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then (1 : ℝ) else 0) +
      (if E₂ - l₁ < hA.eigenvalues₀ ⟨0, by simp [hN]⟩ then 1 else 0) := by
  by_cases hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₂ - l₁
  · rw [ite_eq_right (not_lt.mpr hmax), add_zero]
    exact edgeCutoff_edgeResolventInt_le_of_eig_le hN hA hη h4η hmax
  · have hgt : E₂ - l₁ < hA.eigenvalues₀ ⟨0, by simp [hN]⟩ := lt_of_not_ge hmax
    rw [ite_eq_left hgt]
    have hnn : (0 : ℝ) ≤ if hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ + l₁ then 1 else 0 := by
      split_ifs <;> norm_num
    linarith [(edgeCutoff_bounds (edgeResolventInt A E₁ E₂ η)).2]

/-- **Poisson sandwich upper bound**: if `λ_max(A) ≤ E₁ - l₁` and `E₁ ≤ E₂`, then
`edgeResolventInt A E₁ E₂ η ≤ (2 / π) ((E₂ - E₁) η / l₁) Im Tr (A - (E₁ + i l₁) I)⁻¹`. -/
theorem edgeResolventInt_le_of_eig_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (hl₁ : 0 < l₁) (hE : E₁ ≤ E₂)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁) :
    edgeResolventInt A E₁ E₂ η ≤
      (2 / Real.pi) * ((E₂ - E₁) * η / l₁) *
        (((A - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im := by
  rw [edgeResolventInt_def]
  simp_rw [trace_im_resolvent_eq_sum_eigenvalues₀ hA hη,
    trace_im_resolvent_eq_sum_eigenvalues₀ hA hl₁]
  have hpt (E : ℝ) (hE1 : E₁ ≤ E) :
      (∑ k : Fin (Fintype.card (Fin N)), η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)) ≤
        2 * (η / l₁) *
          ∑ k : Fin (Fintype.card (Fin N)), l₁ / ((E₁ - hA.eigenvalues₀ k) ^ 2 + l₁ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : hA.eigenvalues₀ k ≤ E₁ - l₁ :=
      (hA.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le k.1))).trans hmax
    have hd1 : l₁ ≤ E₁ - hA.eigenvalues₀ k := by linarith
    have hd2 : E₁ - hA.eigenvalues₀ k ≤ E - hA.eigenvalues₀ k := by linarith
    have hsq1 : l₁ ^ 2 ≤ (E₁ - hA.eigenvalues₀ k) ^ 2 := pow_le_pow_left₀ hl₁.le hd1 2
    have hsq2 : (E₁ - hA.eigenvalues₀ k) ^ 2 ≤ (E - hA.eigenvalues₀ k) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hd2 2
    have hden_le : (E₁ - hA.eigenvalues₀ k) ^ 2 + l₁ ^ 2 ≤
        2 * ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2) := by nlinarith [sq_nonneg η]
    have h1 : η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2) ≤
        2 * η / ((E₁ - hA.eigenvalues₀ k) ^ 2 + l₁ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact h1.trans_eq (by field_simp [hl₁.ne'])
  have hint : IntervalIntegrable
      (fun E : ℝ ↦ ∑ k : Fin (Fintype.card (Fin N)),
        η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)) volume E₁ E₂ := by
    have hsum : IntervalIntegrable
        (∑ k : Fin (Fintype.card (Fin N)),
          fun E : ℝ ↦ η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)) volume E₁ E₂ :=
      IntervalIntegrable.sum Finset.univ fun k _ ↦
        (Continuous.div continuous_const
          (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun E ↦ (by positivity : (E - hA.eigenvalues₀ k) ^ 2 + η ^ 2 ≠ 0)).intervalIntegrable
            E₁ E₂
    have heq : (∑ k : Fin (Fintype.card (Fin N)),
          fun E : ℝ ↦ η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)) =
        fun E : ℝ ↦ ∑ k : Fin (Fintype.card (Fin N)),
          η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2) :=
      funext fun E ↦ Finset.sum_apply E Finset.univ _
    exact heq ▸ hsum
  have hmono := intervalIntegral.integral_mono_on hE hint intervalIntegrable_const
    fun E hEm ↦ hpt E hEm.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc (1 / Real.pi) * ∫ E in E₁..E₂,
        ∑ k : Fin (Fintype.card (Fin N)), η / ((E - hA.eigenvalues₀ k) ^ 2 + η ^ 2)
      ≤ (1 / Real.pi) * ((E₂ - E₁) * (2 * (η / l₁) *
          ∑ k : Fin (Fintype.card (Fin N)), l₁ / ((E₁ - hA.eigenvalues₀ k) ^ 2 + l₁ ^ 2))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 / Real.pi) * ((E₂ - E₁) * η / l₁) *
          ∑ k : Fin (Fintype.card (Fin N)), l₁ / ((E₁ - hA.eigenvalues₀ k) ^ 2 + l₁ ^ 2) := by
        ring

/-- Cutoff consequence of the upper Poisson sandwich: if `λ_max(A) ≤ E₁ - l₁` and the resolvent
bound is `≤ 1 / 3`, then `twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) = 1`. -/
theorem edgeCutoff_edgeResolventInt_eq_one_of_le {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l₁ : ℝ}
    (hη : 0 < η) (hl₁ : 0 < l₁) (hE : E₁ ≤ E₂)
    (hmax : hA.eigenvalues₀ ⟨0, by simp [hN]⟩ ≤ E₁ - l₁)
    (hle : (2 / Real.pi) * ((E₂ - E₁) * η / l₁) *
      (((A - (⟨E₁, l₁⟩ : ℂ) • 1)⁻¹).trace).im ≤ 1 / 3) :
    twEdgeCut₁ (edgeResolventInt A E₁ E₂ η) = 1 :=
  edgeCutoff_of_le ((edgeResolventInt_le_of_eig_le hN hA hη hl₁ hE hmax).trans hle)

/-! ### 4. Exact FTC derivative identities for `edgeResolventInt` -/

section ResolventDerivatives

private local instance matrixComplexNormedAlgebraReal (N : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal

private def traceImCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap

private lemma traceImCLM_apply {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    traceImCLM N X = (X.trace).im := rfl

private lemma isHermitian_add_smul_real {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (A + t • B).IsHermitian :=
  hA.add (hB.smul (by simp [IsSelfAdjoint]))

private lemma hasDerivAt_resolvent_E {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (M - (⟨x, η⟩ : ℂ) • 1)⁻¹)
      ((M - (⟨E, η⟩ : ℂ) • 1)⁻¹ * (M - (⟨E, η⟩ : ℂ) • 1)⁻¹) E := by
  have hneg1 : (-(1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := Matrix.isHermitian_one.neg
  have hz : ((⟨0, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  have h := hM.hasDerivAt_inv_add_smul_sub_smul_one hneg1 E hz
  have hpt (x : ℝ) : M + x • (-(1 : Matrix (Fin N) (Fin N) ℂ)) - (⟨0, η⟩ : ℂ) • 1 =
      M - (⟨x, η⟩ : ℂ) • 1 := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, Complex.real_smul, smul_eq_mul]
    split_ifs <;> apply Complex.ext <;> simp [sub_eq_add_neg]
  have hfun : (fun x : ℝ ↦ (M + x • (-(1 : Matrix (Fin N) (Fin N) ℂ)) -
      (⟨0, η⟩ : ℂ) • 1)⁻¹) = fun x : ℝ ↦ (M - (⟨x, η⟩ : ℂ) • 1)⁻¹ :=
    funext fun x ↦ by rw [hpt x]
  rw [hfun, hpt E] at h
  exact h.congr_deriv (by simp)

private lemma hasDerivAt_mul_resolvent_pow {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ (r : ℕ) (t : ℝ),
      HasDerivAt (fun u : ℝ ↦ (B * Matrix.perturbedResolvent A B z u) ^ (r + 1))
        (-((r + 1 : ℕ) : ℝ) • ((B * Matrix.perturbedResolvent A B z t) ^ (r + 2))) t
  | 0, t => by
    have hL : HasDerivAt (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B z u)
        (B * (-(Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t))) t :=
      (hasDerivAt_const t B).mul (Matrix.hasDerivAt_perturbedResolvent hA hB hz t) |>.congr_deriv
        (by simp)
    simpa [pow_one, pow_two, mul_assoc] using hL
  | r + 1, t => by
    have h1 := hasDerivAt_mul_resolvent_pow hA hB hz r t
    have h2 : HasDerivAt (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B z u)
        (-((B * Matrix.perturbedResolvent A B z t) ^ 2)) t := by
      simpa [pow_one, pow_two] using hasDerivAt_mul_resolvent_pow hA hB hz 0 t
    have hmul : HasDerivAt (fun u : ℝ ↦ (B * Matrix.perturbedResolvent A B z u) ^ (r + 1) *
        (B * Matrix.perturbedResolvent A B z u))
        (-((r + 1 : ℕ) : ℝ) • (B * Matrix.perturbedResolvent A B z t) ^ (r + 2) *
          (B * Matrix.perturbedResolvent A B z t) +
        (B * Matrix.perturbedResolvent A B z t) ^ (r + 1) *
          (-((B * Matrix.perturbedResolvent A B z t) ^ 2))) t := h1.mul h2
    have hfun : (fun u : ℝ ↦ (B * Matrix.perturbedResolvent A B z u) ^ (r + 1) *
        (B * Matrix.perturbedResolvent A B z u)) =
        fun u : ℝ ↦ (B * Matrix.perturbedResolvent A B z u) ^ (r + 2) :=
      funext fun u ↦ (pow_succ _ (r + 1)).symm
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    set M := B * Matrix.perturbedResolvent A B z t
    rw [Matrix.smul_mul, Matrix.mul_neg, ← pow_succ, ← pow_add, show r + 1 + 2 = r + 3 by omega]
    calc -((r + 1 : ℕ) : ℝ) • M ^ (r + 3) + -(M ^ (r + 3))
        = (-((r + 1 : ℕ) : ℝ)) • M ^ (r + 3) + (-1 : ℝ) • M ^ (r + 3) := by
          rw [neg_smul, neg_smul, one_smul]
      _ = (-((r + 1 : ℕ) : ℝ) + (-1 : ℝ)) • M ^ (r + 3) := (add_smul _ _ _).symm
      _ = (-((r + 1 + 1 : ℕ) : ℝ)) • M ^ (r + 3) := by congr 1; push_cast; ring

private lemma iteratedDeriv_mul_resolvent {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B z u) t =
        ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
          ((B * Matrix.perturbedResolvent A B z t) ^ (m + 1))
  | 0, t => by simp
  | m + 1, t => by
    rw [iteratedDeriv_succ,
      show iteratedDeriv m (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B z u) =
        fun u : ℝ ↦ ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
          ((B * Matrix.perturbedResolvent A B z u) ^ (m + 1)) from
        funext fun u ↦ iteratedDeriv_mul_resolvent hA hB hz m u]
    have hd : HasDerivAt (fun u : ℝ ↦ ((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
        (B * Matrix.perturbedResolvent A B z u) ^ (m + 1))
        (((-1 : ℝ) ^ m * (m.factorial : ℝ)) •
          (-((m + 1 : ℕ) : ℝ) • (B * Matrix.perturbedResolvent A B z t) ^ (m + 2))) t :=
      (hasDerivAt_mul_resolvent_pow hA hB hz m t).const_smul ((-1 : ℝ) ^ m * (m.factorial : ℝ))
    rw [hd.deriv, smul_smul]
    congr 1; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

private lemma contDiff_mul_resolvent {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ ∞ (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B z u) :=
  contDiff_const.mul (Matrix.contDiff_perturbedResolvent hA hB hz)

end ResolventDerivatives

/-- **First derivative (FTC) identity** for `edgeResolventInt` along a Hermitian line
`u ↦ A + u • B`:
`d/dt edgeResolventInt (A + t • B) E₁ E₂ η = (-1 / π) Im Tr (B G(E₂) - B G(E₁))`. -/
theorem hasDerivAt_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η)
      ((-1 / Real.pi) *
        (((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) -
          (B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹)).trace).im) t := by
  let F : ℝ → ℝ → ℝ := fun u E ↦ (((A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im
  let F' : ℝ → ℝ → ℝ := fun u E ↦
    (-((A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B * (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im
  have hF_cont (u : ℝ) : Continuous (F u) := by
    have hM := isHermitian_add_smul_real hA hB u
    exact (traceImCLM N).continuous.comp
      (continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_resolvent_E hM hη E).continuousAt)
  have hF'_cont (u : ℝ) : Continuous (F' u) := by
    have hM := isHermitian_add_smul_real hA hB u
    have hR : Continuous fun E : ℝ ↦ (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ :=
      continuous_iff_continuousAt.mpr fun E ↦ (hasDerivAt_resolvent_E hM hη E).continuousAt
    have hc : Continuous fun E : ℝ ↦
        traceImCLM N (-((A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B *
          (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹)) :=
      (traceImCLM N).continuous.comp (((hR.mul continuous_const).mul hR).neg)
    simpa only [F', traceImCLM_apply, Matrix.trace_neg] using hc
  have hF_deriv (u E : ℝ) : HasDerivAt (fun s : ℝ ↦ F s E) (F' u E) u := by
    have hz : ((⟨E, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
    have hR := Matrix.hasDerivAt_perturbedResolvent hA hB hz u
    have htr := (traceImCLM N).hasFDerivAt.comp_hasDerivAt u hR
    have heq : (traceImCLM N ∘ Matrix.perturbedResolvent A B ⟨E, η⟩) = fun s : ℝ ↦ F s E :=
      funext fun s ↦ by simp [F, traceImCLM_apply, Matrix.perturbedResolvent_def]
    rw [heq] at htr
    simpa only [F', Matrix.perturbedResolvent_def, traceImCLM_apply, Matrix.trace_neg] using htr
  have hbound (u E : ℝ) : ‖F' u E‖ ≤ (N : ℝ) * ‖B‖ * η⁻¹ ^ 2 := by
    have hM := isHermitian_add_smul_real hA hB u
    have hz : RCLike.im (⟨E, η⟩ : ℂ) ≠ 0 := by simp [hη.ne']
    have hR_le : ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖ ≤ η⁻¹ := by
      simpa [abs_of_pos hη] using hM.l2_opNorm_inv_sub_smul_one_le hz
    have hprod_le :
        ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B * (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖ ≤
          ‖B‖ * η⁻¹ ^ 2 := by
      calc ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B * (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖
          ≤ ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B‖ * ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖ :=
            norm_mul_le _ _
        _ ≤ (‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖ * ‖B‖) * ‖(A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (η⁻¹ * ‖B‖) * η⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hR_le (norm_nonneg _)) hR_le (norm_nonneg _)
              (by positivity)
        _ = ‖B‖ * η⁻¹ ^ 2 := by ring
    dsimp only [F']
    rw [Real.norm_eq_abs, Complex.neg_im, abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin N, ‖((A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B *
            (A + u • B - (⟨E, η⟩ : ℂ) • 1)⁻¹) i i‖
        ≤ ∑ _i : Fin N, (‖B‖ * η⁻¹ ^ 2) := Finset.sum_le_sum fun i _ ↦
          (Matrix.norm_apply_le_l2_opNorm _ i i).trans hprod_le
      _ = (N : ℝ) * ‖B‖ * η⁻¹ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hint_diff : HasDerivAt (fun u : ℝ ↦ ∫ E in E₁..E₂, F u E) (∫ E in E₁..E₂, F' t E) t :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ ↦ (N : ℝ) * ‖B‖ * η⁻¹ ^ 2)
      (Metric.ball_mem_nhds t zero_lt_one)
      (.of_forall fun u ↦ (hF_cont u).aestronglyMeasurable)
      ((hF_cont t).intervalIntegrable E₁ E₂)
      (hF'_cont t).aestronglyMeasurable
      (.of_forall fun E _ u _ ↦ hbound u E)
      intervalIntegrable_const
      (.of_forall fun E _ u _ ↦ hF_deriv u E)).2
  have hFTC : ∫ E in E₁..E₂, F' t E =
      -(((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) -
        (B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹)).trace).im := by
    have hM := isHermitian_add_smul_real hA hB t
    have hanti (E : ℝ) :
        HasDerivAt (fun x : ℝ ↦ -(((B * (A + t • B - (⟨x, η⟩ : ℂ) • 1)⁻¹).trace).im))
          (F' t E) E := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(B * (A + t • B - (⟨x, η⟩ : ℂ) • 1)⁻¹))
          (-(B * ((A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹))) E :=
        (((hasDerivAt_const E B).mul (hasDerivAt_resolvent_E hM hη E)).congr_deriv (by simp)).neg
      have h2 := (traceImCLM N).hasFDerivAt.comp_hasDerivAt E h1
      have heq : (traceImCLM N ∘ fun x : ℝ ↦ -(B * (A + t • B - (⟨x, η⟩ : ℂ) • 1)⁻¹)) =
          fun x : ℝ ↦ -(((B * (A + t • B - (⟨x, η⟩ : ℂ) • 1)⁻¹).trace).im) :=
        funext fun x ↦ by simp [traceImCLM_apply]
      rw [heq] at h2
      have htr_cyc : (B * ((A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ *
            (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹)).trace =
          ((A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ * B * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simpa only [F', traceImCLM_apply, Matrix.trace_neg, Complex.neg_im, htr_cyc] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E _ ↦ hanti E)
      ((hF'_cont t).intervalIntegrable E₁ E₂), Matrix.trace_sub, Complex.sub_im]; ring
  have hsc := hint_diff.const_mul (1 / Real.pi)
  rw [hFTC] at hsc
  exact hsc.congr_deriv (by ring)

/-- `t ↦ edgeResolventInt (A + t • B) E₁ E₂ η` is `C^∞` on `ℝ` for Hermitian `A, B` and `η > 0`. -/
theorem contDiff_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeResolventInt (A + t • B) E₁ E₂ η) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_edgeResolventInt hA hB E₁ E₂ hη t).differentiableAt, ?_⟩
  have hder : deriv (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η) =
      fun t : ℝ ↦ (-1 / Real.pi) *
        traceImCLM N (B * Matrix.perturbedResolvent A B ⟨E₂, η⟩ t -
          B * Matrix.perturbedResolvent A B ⟨E₁, η⟩ t) := by
    funext t
    rw [(hasDerivAt_edgeResolventInt hA hB E₁ E₂ hη t).deriv, traceImCLM_apply]
    simp [Matrix.perturbedResolvent_def]
  rw [hder]
  have hz1 : ((⟨E₁, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  have hz2 : ((⟨E₂, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  exact contDiff_const.mul ((traceImCLM N).contDiff.comp
    ((contDiff_mul_resolvent hA hB hz2).sub (contDiff_mul_resolvent hA hB hz1)))

/-- **Exact `k`-th derivative formula (`k ≥ 1`)** for `edgeResolventInt (A + u • B) E₁ E₂ η`:
`iteratedDeriv k (fun u ↦ edgeResolventInt (A + u • B) E₁ E₂ η) t =
  ((-1)^k (k - 1)! / π) Im Tr ((B G(E₂))^k - (B G(E₁))^k)`. -/
theorem iteratedDeriv_edgeResolventInt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η) t =
      ((-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) / Real.pi) *
        (((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ k -
          (B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hz1 : ((⟨E₁, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  have hz2 : ((⟨E₂, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ := (-1 / Real.pi) • traceImCLM N
  have hder : deriv (fun u : ℝ ↦ edgeResolventInt (A + u • B) E₁ E₂ η) =
      fun u : ℝ ↦ L (B * Matrix.perturbedResolvent A B ⟨E₂, η⟩ u -
        B * Matrix.perturbedResolvent A B ⟨E₁, η⟩ u) := by
    funext u
    rw [(hasDerivAt_edgeResolventInt hA hB E₁ E₂ hη u).deriv]
    simp [L, traceImCLM_apply, Matrix.perturbedResolvent_def]
  rw [iteratedDeriv_succ', hder]
  have hL_comm : ∀ (r : ℕ) (f : ℝ → Matrix (Fin N) (Fin N) ℂ), ContDiff ℝ ∞ f → ∀ x : ℝ,
      iteratedDeriv r (fun u : ℝ ↦ L (f u)) x = L (iteratedDeriv r f x) := by
    intro r
    induction r with
    | zero => intro f _ x; simp
    | succ r ih =>
      intro f hf x
      rw [iteratedDeriv_succ, show iteratedDeriv r (fun u ↦ L (f u)) =
        fun u ↦ L (iteratedDeriv r f u) from funext fun u ↦ ih f hf u, iteratedDeriv_succ]
      have hdiff_r : DifferentiableAt ℝ (iteratedDeriv r f) x :=
        (hf.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))) x
      exact (L.hasFDerivAt.comp_hasDerivAt x hdiff_r.hasDerivAt).deriv
  have hsub_cont : ContDiff ℝ ∞ (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B ⟨E₂, η⟩ u -
      B * Matrix.perturbedResolvent A B ⟨E₁, η⟩ u) :=
    (contDiff_mul_resolvent hA hB hz2).sub (contDiff_mul_resolvent hA hB hz1)
  have hm_le : (m : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsub_comm : iteratedDeriv m (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B ⟨E₂, η⟩ u -
        B * Matrix.perturbedResolvent A B ⟨E₁, η⟩ u) t =
      iteratedDeriv m (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B ⟨E₂, η⟩ u) t -
        iteratedDeriv m (fun u : ℝ ↦ B * Matrix.perturbedResolvent A B ⟨E₁, η⟩ u) t :=
    iteratedDeriv_sub ((contDiff_mul_resolvent hA hB hz2).of_le hm_le |>.contDiffAt)
      ((contDiff_mul_resolvent hA hB hz1).of_le hm_le |>.contDiffAt)
  rw [hL_comm m _ hsub_cont t, hsub_comm, iteratedDeriv_mul_resolvent hA hB hz2 m t,
    iteratedDeriv_mul_resolvent hA hB hz1 m t, ← smul_sub, L.map_smul]
  simp only [L, smul_apply, traceImCLM_apply, smul_eq_mul, Matrix.perturbedResolvent_def,
    Nat.succ_sub_one, pow_succ]
  ring

end ProbabilityTheory
