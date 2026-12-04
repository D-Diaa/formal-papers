module

public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Edge Spectral Counting Observable and Leave-One-Out Derivatives

Deterministic smooth edge-counting machinery for Lindeberg Green-function comparison at the
spectral edge:

* `gueEdgeCut`: smooth `[0, 1]`-valued transition equal to `1` on `(-∞, 1/3]` and `0` on
  `[2/3, ∞)`, with uniformly bounded derivatives of all orders.
* `smoothedCount`: normalized Poisson-smoothed eigenvalue count
  `(1 / π) ∫_{E₁}^{E₂} Im Tr (A - (x + i η) • 1)⁻¹ dx` on an interval `[E₁, E₂]` at scale `η > 0`,
  together with its exact `arctan` spectral sum, upper/lower sandwich bounds against `λ_max(A)`,
  and the exact leave-one-out difference identity `smoothedCount A - smoothedCount A⁽ⁱ⁾`.
* Perturbation derivatives of `t ↦ smoothedCount (A + t • B) E₁ E₂ η` collapsing the energy
  integral via the fundamental theorem of calculus to boundary evaluations at `E₁ + i η` and
  `E₂ + i η`, explicit `2 × 2` traces for elementary Hermitian perturbations, and Woodbury
  uniform bounds along rank-2 perturbations.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Matrix Topology

namespace ProbabilityTheory

/-! ### Smooth `[0, 1]` cutoff function on `[1/3, 2/3]` -/

/-- Smooth nonincreasing cutoff equal to `1` on `(-∞, 1/3]` and `0` on `[2/3, ∞)`. -/
def gueEdgeCut (x : ℝ) : ℝ := Real.smoothTransition (2 - 3 * x)

/-- Definitional expansion of `ProbabilityTheory.gueEdgeCut`. -/
theorem edgeCutoff_def (x : ℝ) : gueEdgeCut x = Real.smoothTransition (2 - 3 * x) := (rfl)

/-- `gueEdgeCut` is `C^∞` on `ℝ`. -/
theorem contDiff_gueEdgeCut : ContDiff ℝ ∞ gueEdgeCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- `gueEdgeCut` takes values in `[0, 1]`. -/
theorem edgeCutoff_mem_Icc (x : ℝ) : gueEdgeCut x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- `gueEdgeCut x = 1` whenever `x ≤ 1 / 3`. -/
theorem edgeCutoff_eq_one {x : ℝ} (hx : x ≤ 1 / 3) : gueEdgeCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `gueEdgeCut x = 0` whenever `2 / 3 ≤ x`. -/
theorem edgeCutoff_eq_zero {x : ℝ} (hx : 2 / 3 ≤ x) : gueEdgeCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- `gueEdgeCut` is antitone on `ℝ`. -/
theorem antitone_gueEdgeCut : Antitone gueEdgeCut := fun _ _ hxy ↦
  Real.smoothTransition.monotone (by linarith)

/-- For every order `k ≥ 1`, `iteratedDeriv k gueEdgeCut` vanishes outside `[1/3, 2/3]`. -/
theorem iteratedDeriv_edgeCutoff_eq_zero_of_notMem {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / 3 : ℝ) (2 / 3)) : iteratedDeriv k gueEdgeCut x = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · have hev : gueEdgeCut =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      exact edgeCutoff_eq_one hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk)]
  · have hev : gueEdgeCut =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      exact edgeCutoff_eq_zero hy.le
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    simp [Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hk)]

/-- Every derivative of `gueEdgeCut` is uniformly bounded on `ℝ`. -/
theorem exists_bound_iterDeriv_gueEdgeCut (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv k gueEdgeCut x| ≤ C := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, zero_le_one, fun x ↦ ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (edgeCutoff_mem_Icc x).1]
    exact (edgeCutoff_mem_Icc x).2
  · have hcont : Continuous (fun x ↦ |iteratedDeriv k gueEdgeCut x|) :=
      (contDiff_gueEdgeCut.continuous_iteratedDeriv k (by simp)).abs
    obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)) hcont.continuousOn
    refine ⟨|iteratedDeriv k gueEdgeCut x₀|, abs_nonneg _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)
    · exact hx₀ hx
    · rw [iteratedDeriv_edgeCutoff_eq_zero_of_notMem (Nat.one_le_iff_ne_zero.mpr hk) hx, abs_zero]
      exact abs_nonneg _

/-! ### Poisson-smoothed spectral counting function -/

/-- Normalized Poisson-smoothed spectral count of a complex matrix `A` on `[E₁, E₂]` at `η`. -/
def smoothedCount {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E₁ E₂ η : ℝ) : ℝ :=
  (Real.pi)⁻¹ * ∫ x in E₁..E₂, ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im

/-- Definitional expansion of `ProbabilityTheory.smoothedCount`. -/
theorem smoothedCount_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (E₁ E₂ η : ℝ) :
    smoothedCount A E₁ E₂ η =
      (Real.pi)⁻¹ * ∫ x in E₁..E₂, ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im := (rfl)

private lemma im_inv_real_sub_complex (lam x η : ℝ) :
    (((lam : ℂ) - ((x : ℂ) + (η : ℂ) * I))⁻¹).im = η / ((x - lam) ^ 2 + η ^ 2) := by
  have h1 : (lam : ℂ) - ((x : ℂ) + (η : ℂ) * I) = ((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, Complex.inv_im]
  have hre : (((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I).re = lam - x := by simp
  have him : (((lam - x : ℝ) : ℂ) + ((-η : ℝ) : ℂ) * I).im = -η := by simp
  rw [Complex.normSq_apply, hre, him]
  ring

private lemma hasDerivAt_arctan_sub_div (lam η : ℝ) (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ Real.arctan ((t - lam) / η)) (η / ((x - lam) ^ 2 + η ^ 2)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - lam) / η) (1 / η) x :=
    ((hasDerivAt_id x).sub_const lam).div_const η
  have hcomp := (Real.hasDerivAt_arctan ((x - lam) / η)).comp x hlin
  have hpos : (x - lam) ^ 2 + η ^ 2 ≠ 0 := by
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - lam)]
  have hval : 1 / (1 + ((x - lam) / η) ^ 2) * (1 / η) = η / ((x - lam) ^ 2 + η ^ 2) := by
    field_simp [hη, hpos]; ring
  simpa only [Function.comp_def, hval] using hcomp

private lemma integral_poisson_kernel (lam E₁ E₂ η : ℝ) (hη : η ≠ 0) :
    ∫ x in E₁..E₂, η / ((x - lam) ^ 2 + η ^ 2) =
      Real.arctan ((E₂ - lam) / η) - Real.arctan ((E₁ - lam) / η) := by
  have hcont : Continuous (fun x : ℝ ↦ η / ((x - lam) ^ 2 + η ^ 2)) := by
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - lam)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_arctan_sub_div lam η hη x) (hcont.intervalIntegrable E₁ E₂)

/-- Exact spectral-sum formula for `smoothedCount` of a Hermitian matrix. -/
theorem smoothedCount_eq_sum_arctan {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    smoothedCount A E₁ E₂ η =
      (Real.pi)⁻¹ * ∑ k : n,
        (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
          Real.arctan ((E₁ - hA.eigenvalues k) / η)) := by
  rw [smoothedCount_def]
  congr 1
  have hintegrand (x : ℝ) :
      ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im =
        ∑ k : n, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) := by
    have hz : ((x : ℂ) + (η : ℂ) * I) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simp [hη])
    rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ im_inv_real_sub_complex (hA.eigenvalues k) x η
  simp_rw [hintegrand]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ integral_poisson_kernel (hA.eigenvalues k) E₁ E₂ η hη
  · intro k _
    refine (continuous_const.div (by fun_prop) fun x ↦ ?_).intervalIntegrable _ _
    have : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    nlinarith [sq_nonneg (x - hA.eigenvalues k)]

/-- `smoothedCount` is nonnegative for any Hermitian matrix when `E₁ ≤ E₂` and `0 < η`. -/
theorem smoothedCount_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η : ℝ} (hE : E₁ ≤ E₂) (hη : 0 < η) :
    0 ≤ smoothedCount A E₁ E₂ η := by
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne']
  refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Finset.sum_nonneg fun k _ ↦ ?_)
  exact sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))

private lemma arctan_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
  have hcont : Continuous (fun t : ℝ ↦ 1 / (1 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦ by
      have : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
  have h1 : Real.arctan u - Real.arctan 0 = ∫ t in (0 : ℝ)..u, 1 / (1 + t ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_arctan t)
      (hcont.intervalIntegrable 0 u)).symm
  rw [Real.arctan_zero, sub_zero] at h1
  rw [h1]
  calc ∫ t in (0 : ℝ)..u, 1 / (1 + t ^ 2)
      ≤ ∫ _t in (0 : ℝ)..u, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hu (hcont.intervalIntegrable 0 u)
          intervalIntegrable_const fun t _ ↦ ?_
        rw [one_div]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    _ = u := by simp

private lemma arctan_ge_half_pi_sub_inv {t : ℝ} (ht : 0 < t) :
    Real.pi / 2 - t⁻¹ ≤ Real.arctan t := by
  have hinv := Real.arctan_inv_of_pos ht
  have hle := arctan_le_self_of_nonneg (inv_nonneg.mpr ht.le)
  linarith

/-- Lower bound: if some eigenvalue lies in `[E₁ + l, E₂ - l]`, then
`smoothedCount A E₁ E₂ η ≥ 1 - (2 / π) * (η / l)`. -/
theorem smoothedCount_ge_of_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η l : ℝ} (hη : 0 < η) (hl : 0 < l)
    (hmem : ∃ k : n, E₁ + l ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ E₂ - l) :
    1 - (2 / Real.pi) * (η / l) ≤ smoothedCount A E₁ E₂ η := by
  rcases hmem with ⟨k₀, hk₁, hk₂⟩
  have hE : E₁ ≤ E₂ := by linarith
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne']
  have hterm_nonneg (k : n) :
      0 ≤ Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η) :=
    sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))
  have hsingle : Real.arctan ((E₂ - hA.eigenvalues k₀) / η) -
      Real.arctan ((E₁ - hA.eigenvalues k₀) / η) ≤
      ∑ k : n, (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
        Real.arctan ((E₁ - hA.eigenvalues k) / η)) :=
    Finset.single_le_sum (fun k _ ↦ hterm_nonneg k) (Finset.mem_univ k₀)
  have hpos : 0 < l / η := div_pos hl hη
  have h1 : Real.arctan (l / η) ≤ Real.arctan ((E₂ - hA.eigenvalues k₀) / η) :=
    Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
  have h2 : Real.arctan ((E₁ - hA.eigenvalues k₀) / η) ≤ Real.arctan (-(l / η)) :=
    Real.arctan_mono (by rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hη.le)
  rw [Real.arctan_neg] at h2
  have h3 : Real.pi / 2 - η / l ≤ Real.arctan (l / η) := by
    simpa [inv_div] using arctan_ge_half_pi_sub_inv hpos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul : (Real.pi)⁻¹ * (Real.pi - 2 * (η / l)) ≤
      (Real.pi)⁻¹ * ∑ k : n, (Real.arctan ((E₂ - hA.eigenvalues k) / η) -
        Real.arctan ((E₁ - hA.eigenvalues k) / η)) := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le)
    linarith
  have hsimp : (Real.pi)⁻¹ * (Real.pi - 2 * (η / l)) = 1 - (2 / Real.pi) * (η / l) := by
    field_simp [hpi.ne']
  linarith

/-- Upper bound: if every eigenvalue satisfies `λ_k ≤ E₁ - l` (`0 < l ≤ w`), then `smoothedCount`
is controlled by the single resolvent trace evaluation `Im Tr (A - (E₁ + i w) • 1)⁻¹`. -/
theorem smoothedCount_le_of_all_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E₁ E₂ η l w : ℝ}
    (hE : E₁ ≤ E₂) (hη : 0 < η) (hl : 0 < l) (hlw : l ≤ w)
    (hall : ∀ k : n, hA.eigenvalues k ≤ E₁ - l) :
    smoothedCount A E₁ E₂ η ≤
      (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
        ((A - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹.trace).im := by
  have hw : 0 < w := lt_of_lt_of_le hl hlw
  have hz : ((E₁ : ℂ) + (w : ℂ) * I) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simp [hw.ne'])
  have htr : ((A - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹.trace).im =
      ∑ k : n, w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2) := by
    rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ im_inv_real_sub_complex (hA.eigenvalues k) E₁ w
  rw [smoothedCount_eq_sum_arctan hA E₁ E₂ hη.ne', htr]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hterm (k : n) :
      Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η) ≤
        2 * (η * w / l + η * (E₂ - E₁) / w) * (w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2)) := by
    set d := E₁ - hA.eigenvalues k
    have hd_ge : l ≤ d := by linarith [hall k]
    have hd_pos : 0 < d := lt_of_lt_of_le hl hd_ge
    have hden_pos : 0 < d ^ 2 + w ^ 2 := by positivity
    by_cases hdw : d < w
    · have h1 : Real.arctan ((E₂ - hA.eigenvalues k) / η) < Real.pi / 2 :=
        Real.arctan_lt_pi_div_two _
      have h2 : Real.pi / 2 - η / d ≤ Real.arctan (d / η) := by
        simpa [inv_div] using arctan_ge_half_pi_sub_inv (div_pos hd_pos hη)
      have h3 : Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan (d / η) ≤ η / l := by
        have : η / d ≤ η / l := div_le_div_of_nonneg_left hη.le hl hd_ge
        linarith
      have h4 : (2 * w)⁻¹ ≤ w / (d ^ 2 + w ^ 2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
      have h5 : η / l ≤ 2 * (η * w / l) * (w / (d ^ 2 + w ^ 2)) := by
        have hmul : 2 * (η * w / l) * (2 * w)⁻¹ = η / l := by field_simp [hw.ne', hl.ne']
        have hnonneg : 0 ≤ 2 * (η * w / l) := by positivity
        linarith [mul_le_mul_of_nonneg_left h4 hnonneg]
      have h6 : 0 ≤ 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) := by
        have : 0 ≤ E₂ - E₁ := sub_nonneg.mpr hE
        positivity
      linarith
    · push Not at hdw
      have hInt : Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan (d / η) =
          ∫ x in E₁..E₂, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) :=
        (integral_poisson_kernel (hA.eigenvalues k) E₁ E₂ η hη.ne').symm
      have hbound : ∫ x in E₁..E₂, η / ((x - hA.eigenvalues k) ^ 2 + η ^ 2) ≤
          ∫ _x in E₁..E₂, η / d ^ 2 := by
        refine intervalIntegral.integral_mono_on hE ?_ intervalIntegrable_const fun x hx ↦ ?_
        · refine (continuous_const.div (by fun_prop) fun y ↦ ?_).intervalIntegrable _ _
          have : 0 < η ^ 2 := sq_pos_of_ne_zero hη.ne'
          nlinarith [sq_nonneg (y - hA.eigenvalues k)]
        · refine div_le_div_of_nonneg_left hη.le (sq_pos_of_ne_zero hd_pos.ne') ?_
          have hxd : d ≤ x - hA.eigenvalues k := by linarith [hx.1]
          nlinarith [sq_nonneg η]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      have hdw_sq : d ^ 2 + w ^ 2 ≤ 2 * d ^ 2 := by nlinarith
      have h4 : (2 * d ^ 2)⁻¹ ≤ (d ^ 2 + w ^ 2)⁻¹ := inv_anti₀ hden_pos hdw_sq
      have h5 : (E₂ - E₁) * (η / d ^ 2) ≤ 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) := by
        have heq1 : (E₂ - E₁) * (η / d ^ 2) = 2 * (η * (E₂ - E₁)) * (2 * d ^ 2)⁻¹ := by
          field_simp [hd_pos.ne']
        have heq2 : 2 * (η * (E₂ - E₁) / w) * (w / (d ^ 2 + w ^ 2)) =
            2 * (η * (E₂ - E₁)) * (d ^ 2 + w ^ 2)⁻¹ := by
          field_simp [hw.ne', hden_pos.ne']
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left h4 (by nlinarith [hE, hη])
      have h6 : 0 ≤ 2 * (η * w / l) * (w / (d ^ 2 + w ^ 2)) := by positivity
      linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  rw [← Finset.mul_sum] at hsum
  calc (Real.pi)⁻¹ * ∑ k : n,
        (Real.arctan ((E₂ - hA.eigenvalues k) / η) - Real.arctan ((E₁ - hA.eigenvalues k) / η))
      ≤ (Real.pi)⁻¹ * (2 * (η * w / l + η * (E₂ - E₁) / w) *
          ∑ k : n, w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpi.le)
    _ = (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
          ∑ k : n, w / ((E₁ - hA.eigenvalues k) ^ 2 + w ^ 2) := by ring

/-- Relation between `eigenvalues₀ ⟨0, _⟩` (largest eigenvalue) and `∀ k, eigenvalues k ≤ c`. -/
theorem eigenvalues₀_zero_le_iff {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (c : ℝ) :
    hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ c ↔ ∀ k : Fin N, hA.eigenvalues k ≤ c := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  constructor
  · intro h k
    have hle : hA.eigenvalues₀ (e.symm k) ≤ hA.eigenvalues₀ ⟨0, by simpa using hN⟩ :=
      hA.eigenvalues₀_antitone (Nat.zero_le _)
    simpa [Matrix.IsHermitian.eigenvalues, e] using hle.trans h
  · intro h
    simpa [Matrix.IsHermitian.eigenvalues, e] using h (e ⟨0, by simpa using hN⟩)

/-- Sandwich lower bound: if `λ_max(A) ≤ E₁ - l` and the Poisson-tail quantity is `≤ 1/3`,
then `gueEdgeCut (smoothedCount A E₁ E₂ η) = 1`. -/
theorem edgeCutoff_smoothedCount_eq_one {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l w : ℝ}
    (hE : E₁ ≤ E₂) (hη : 0 < η) (hl : 0 < l) (hlw : l ≤ w)
    (hmax : hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₁ - l)
    (htail : (2 / Real.pi) * (η * w / l + η * (E₂ - E₁) / w) *
      ((A - ((E₁ : ℂ) + (w : ℂ) * I) • 1)⁻¹.trace).im ≤ 1 / 3) :
    gueEdgeCut (smoothedCount A E₁ E₂ η) = 1 := by
  refine edgeCutoff_eq_one ?_
  exact (smoothedCount_le_of_all_le hA hE hη hl hlw
    ((eigenvalues₀_zero_le_iff hN hA (E₁ - l)).mp hmax)).trans htail

/-- Sandwich upper bound: if `E₁ + l ≤ λ_max(A) ≤ E₂ - l` and `(2 / π) * (η / l) ≤ 1/3`,
then `gueEdgeCut (smoothedCount A E₁ E₂ η) = 0`. -/
theorem edgeCutoff_smoothedCount_eq_zero {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ E₂ η l : ℝ}
    (hη : 0 < η) (hl : 0 < l)
    (hlow : E₁ + l ≤ hA.eigenvalues₀ ⟨0, by simpa using hN⟩)
    (hhigh : hA.eigenvalues₀ ⟨0, by simpa using hN⟩ ≤ E₂ - l)
    (hscale : (2 / Real.pi) * (η / l) ≤ 1 / 3) :
    gueEdgeCut (smoothedCount A E₁ E₂ η) = 0 := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have hmem : ∃ k : Fin N, E₁ + l ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ E₂ - l :=
    ⟨e ⟨0, by simpa using hN⟩, by simpa [Matrix.IsHermitian.eigenvalues, e] using ⟨hlow, hhigh⟩⟩
  refine edgeCutoff_eq_zero ?_
  have hge := smoothedCount_ge_of_mem_Icc hA hη hl hmem
  linarith

/-! ### Exact leave-one-out identity for `smoothedCount` -/

private lemma isHermitian_add_real_smul {m : Type*} {A B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : (A + t • B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hA.eq]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  have := congrFun (congrFun hB.eq i) j
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrArg ((t : ℂ) * ·) this

private lemma resolvent_real_eq_perturbed {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℂ) (η x : ℝ) :
    (B - ((x : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹ =
      Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x := by
  rw [Matrix.perturbedResolvent_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.real_smul]; ring
  · simp [hij]

section MatrixCalculus

open scoped Matrix.Norms.L2Operator

/-- The real normed algebra structure on complex square matrices induced by the `L^2` operator norm.
-/
local instance instNormedAlgebraRealMatrixComplex (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

private lemma hasDerivAt_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹)
      ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ * (B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) x := by
  have h0 : HasDerivAt (fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) t)
      (-(Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x * (-1) *
        Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x)) x :=
    Matrix.hasDerivAt_perturbedResolvent hB Matrix.isHermitian_one.neg (by simp [hη]) x
  have heq : (fun t : ℝ ↦ (B - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹) =
      fun t : ℝ ↦ Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) t :=
    funext fun t ↦ resolvent_real_eq_perturbed B η t
  rw [heq, resolvent_real_eq_perturbed B η x]
  simpa using h0

private lemma continuous_im_trace_resolvent_real {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) := by
  have h1 := (Matrix.contDiff_perturbedResolvent hB Matrix.isHermitian_one.neg
    (z := (η : ℂ) * I) (by simp [hη])).continuous
  have h2 : (fun x : ℝ ↦ ((B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) =
      fun x : ℝ ↦ (Matrix.perturbedResolvent B (-1) ((η : ℂ) * I) x).trace.im :=
    funext fun x ↦ by rw [resolvent_real_eq_perturbed]
  rw [h2]
  exact Complex.continuous_im.comp
    ((Matrix.traceLinearMap m ℂ ℂ).toContinuousLinearMap.continuous.comp h1)

private lemma hasDerivAt_neg_inv_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {η : ℝ} (hη : η ≠ 0) (i : n) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -((A - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹)
      (1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        ((((A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
          ((A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) -
            ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ i} ↦ A a i)) x := by
  let M : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  let v : {a // a ≠ i} → ℂ := fun a ↦ A a i
  have hM : M.IsHermitian := hA.submatrix Subtype.val
  have hfun : (fun t : ℝ ↦ -((A - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹) =
      fun t : ℝ ↦ ((t : ℂ) + (η : ℂ) * I) - A i i +
        star v ⬝ᵥ ((M - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ v) := by
    funext t
    have hz : RCLike.im ((t : ℂ) + (η : ℂ) * I) ≠ 0 := by simp [hη]
    rw [hA.inv_inv_sub_smul_one_apply_self hz i]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) + (η : ℂ) * I) - A i i) (1 : ℂ) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((η : ℂ) * I)).sub_const (A i i)
  have hres := hasDerivAt_resolvent_real hM hη x
  let L : Matrix {a // a ≠ i} {a // a ≠ i} ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun X ↦ star v ⬝ᵥ (X *ᵥ v)
      map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r X ↦ by
        simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  have hquad : HasDerivAt (fun t : ℝ ↦ star v ⬝ᵥ ((M - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ v))
      (star v ⬝ᵥ (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
        (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ v)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hres
  exact hlin.add hquad

private lemma hasDerivAt_arctan_div_of_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (him : 0 < (f x).im) :
    HasDerivAt (fun t ↦ Real.arctan ((f t).re / (f t).im)) (-(f' / f x).im) x := by
  have hre : HasDerivAt (fun t ↦ (f t).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have himd : HasDerivAt (fun t ↦ (f t).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hdiv : HasDerivAt (fun t ↦ (f t).re / (f t).im)
      ((f'.re * (f x).im - (f x).re * f'.im) / (f x).im ^ 2) x := hre.div himd him.ne'
  have hcomp := (Real.hasDerivAt_arctan ((f x).re / (f x).im)).comp x hdiv
  have hns_pos : 0 < (f x).re ^ 2 + (f x).im ^ 2 := by nlinarith [sq_nonneg (f x).re]
  have hval : 1 / (1 + ((f x).re / (f x).im) ^ 2) *
      ((f'.re * (f x).im - (f x).re * f'.im) / (f x).im ^ 2) = -(f' / f x).im := by
    rw [Complex.div_im, Complex.normSq_apply]
    field_simp [him.ne', hns_pos.ne']
    ring
  simpa only [Function.comp_def, hval] using hcomp

private lemma neg_inv_re_div_im (g : ℂ) (hg : g.im ≠ 0) :
    (-g⁻¹).re / (-g⁻¹).im = -(g.re / g.im) := by
  have hns : Complex.normSq g ≠ 0 := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg g.re, sq_pos_of_ne_zero hg]
  rw [Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im]
  field_simp [hg, hns]

/-- Exact Cauchy-interlacing leave-one-out formula for `smoothedCount`:
`smoothedCount A E₁ E₂ η - smoothedCount A⁽ⁱ⁾ E₁ E₂ η` equals the normalized change in
`arctan (-G_{ii}(x + i η).re / G_{ii}(x + i η).im)` from `E₁` to `E₂`. -/
theorem smoothedCount_sub_minor_eq_arctan {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n) :
    smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η =
      (Real.pi)⁻¹ *
        (Real.arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
            ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) -
          Real.arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
            ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)) := by
  let M : Matrix {a // a ≠ i} {a // a ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  have hM : M.IsHermitian := hA.submatrix Subtype.val
  rw [smoothedCount_def, smoothedCount_def, ← mul_sub]
  congr 1
  have hcontA := continuous_im_trace_resolvent_real hA hη.ne'
  have hcontM := continuous_im_trace_resolvent_real hM hη.ne'
  rw [← intervalIntegral.integral_sub (hcontA.intervalIntegrable E₁ E₂)
    (hcontM.intervalIntegrable E₁ E₂)]
  let f : ℝ → ℂ := fun x ↦ -((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹
  have hf_im (x : ℝ) : 0 < (f x).im := by
    have h1 := hA.im_neg_inv_inv_sub_smul_one_apply_self (z := (x : ℂ) + (η : ℂ) * I)
      (by simp [hη.ne']) i
    change 0 < (-((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i)⁻¹).im
    rw [h1]
    have hsum : 0 ≤ ∑ j : {a // a ≠ i},
        ‖((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *ᵥ fun a : {a // a ≠ i} ↦ A a i) j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add]
    nlinarith
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ Real.arctan ((f t).re / (f t).im))
      (((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im -
        ((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im) x := by
    have hfd := hasDerivAt_neg_inv_diag hA hη.ne' i x
    have ha := hasDerivAt_arctan_div_of_complex hfd (hf_im x)
    have htr := hA.trace_inv_sub_smul_one_sub_minor (z := (x : ℂ) + (η : ℂ) * I)
      (by simp [hη.ne']) i
    have hquot :
        -((1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
            (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
              (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
              fun a : {a // a ≠ i} ↦ A a i)) / f x) =
        (A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace - (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace := by
      rw [htr]
      dsimp only [f]
      rw [div_neg, neg_neg, div_inv_eq_mul, mul_comm]
    have him_eq : -((1 + star (fun a : {a // a ≠ i} ↦ A a i) ⬝ᵥ
        (((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
          (M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ i} ↦ A a i)) / f x).im =
        ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im -
          ((M - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im := by
      rw [← Complex.neg_im, hquot, Complex.sub_im]
    rwa [him_eq] at ha
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hderiv x) ((hcontA.sub hcontM).intervalIntegrable E₁ E₂)
  rw [hftc]
  have hre_div (x : ℝ) :
      (f x).re / (f x).im =
        -((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
          ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im := by
    have him := hA.im_inv_sub_smul_one_apply_self_pos (z := (x : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
    exact (neg_inv_re_div_im ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i) him.ne').trans
      (neg_div _ _).symm
  rw [hre_div E₂, hre_div E₁]

/-- Universal rank-one interlacing bound: `|smoothedCount A - smoothedCount A⁽ⁱ⁾| ≤ 1`. -/
theorem abs_smoothedCount_sub_minor_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n) :
    |smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η| ≤ 1 := by
  rw [smoothedCount_sub_minor_eq_arctan hA E₁ E₂ hη i, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have h1 := Real.arctan_lt_pi_div_two (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h2 := Real.neg_pi_div_two_lt_arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h3 := Real.arctan_lt_pi_div_two (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have h4 := Real.neg_pi_div_two_lt_arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
    ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)
  have habs : |Real.arctan (-((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
      ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) -
    Real.arctan (-((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re /
      ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im)| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.pi)⁻¹ * _ ≤ (Real.pi)⁻¹ * Real.pi :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr Real.pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'

/-- Sharp edge leave-one-out bound: when `Re G_{ii}(E₁ + i η) ≤ -1/2` and
`Re G_{ii}(E₂ + i η) ≤ -1/2`, the leave-one-out difference is bounded by
`(2 / π) * (Im G_{ii}(E₁ + i η) + Im G_{ii}(E₂ + i η))`. -/
theorem abs_smoothedCount_sub_minor_le_of_re_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (i : n)
    (hre₁ : ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(1 / 2))
    (hre₂ : ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(1 / 2)) :
    |smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η| ≤
      (2 / Real.pi) * (((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im +
        ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) := by
  rw [smoothedCount_sub_minor_eq_arctan hA E₁ E₂ hη i, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  set g₁ := (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  set g₂ := (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  have him₁ : 0 < g₁.im := by
    simpa [g₁] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have him₂ : 0 < g₂.im := by
    simpa [g₂] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have hpos₁ : 0 < -g₁.re / g₁.im := div_pos (by linarith) him₁
  have hpos₂ : 0 < -g₂.re / g₂.im := div_pos (by linarith) him₂
  have hb₁ : Real.pi / 2 - 2 * g₁.im ≤ Real.arctan (-g₁.re / g₁.im) := by
    have h0 := arctan_ge_half_pi_sub_inv hpos₁
    have hinv : (-g₁.re / g₁.im)⁻¹ ≤ 2 * g₁.im := by
      rw [inv_div, div_le_iff₀ (by linarith : 0 < -g₁.re)]; nlinarith
    linarith
  have hb₂ : Real.pi / 2 - 2 * g₂.im ≤ Real.arctan (-g₂.re / g₂.im) := by
    have h0 := arctan_ge_half_pi_sub_inv hpos₂
    have hinv : (-g₂.re / g₂.im)⁻¹ ≤ 2 * g₂.im := by
      rw [inv_div, div_le_iff₀ (by linarith : 0 < -g₂.re)]; nlinarith
    linarith
  have hu₁ : Real.arctan (-g₁.re / g₁.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hu₂ : Real.arctan (-g₂.re / g₂.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hdiff : |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)| ≤
      2 * (g₁.im + g₂.im) := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.pi)⁻¹ * |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)|
      ≤ (Real.pi)⁻¹ * (2 * (g₁.im + g₂.im)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)
    _ = (2 / Real.pi) * (g₁.im + g₂.im) := by ring

/-! ### Perturbation derivatives of `t ↦ smoothedCount (A + t • B) E₁ E₂ η` -/

private lemma continuous_perturbedResolvent_2d {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun p : ℝ × ℝ ↦ Matrix.perturbedResolvent A B ((p.2 : ℂ) + (η : ℂ) * I) p.1) := by
  let g : ℝ × ℝ → Matrix n n ℂ :=
    fun q ↦ A + q.1 • B - ((q.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix n n ℂ)
  have hg : Continuous g := by fun_prop
  have heq : (fun q : ℝ × ℝ ↦ Matrix.perturbedResolvent A B ((q.2 : ℂ) + (η : ℂ) * I) q.1) =
      Ring.inverse ∘ g := by
    funext q
    rw [Function.comp_apply, Matrix.perturbedResolvent_def, Matrix.nonsing_inv_eq_ringInverse]
  rw [heq, continuous_iff_continuousAt]
  intro p
  have hAt : (A + p.1 • B).IsHermitian := isHermitian_add_real_smul hA hB p.1
  obtain ⟨u, hu⟩ := hAt.isUnit_sub_smul_one_of_im_ne_zero (z := (p.2 : ℂ) + (η : ℂ) * I)
    (by simp [hη])
  have hu' : (u : Matrix n n ℂ) = g p := hu
  have hinv : ContinuousAt (Ring.inverse : Matrix n n ℂ → Matrix n n ℂ) (g p) :=
    hu' ▸ (contDiffAt_ringInverse ℝ u (n := 0)).continuousAt
  exact hinv.comp hg.continuousAt

private lemma ftc_x_perturbedResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (u : ℝ) :
    ∫ x in E₁..E₂,
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im =
      -((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) u).trace.im -
        (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) u).trace.im) := by
  have hAt : (A + u • B).IsHermitian := isHermitian_add_real_smul hA hB u
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ (B * X).trace.im
      map_add' := fun X Y ↦ by simp [mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have hderiv_x (x : ℝ) :
      HasDerivAt
        (fun y : ℝ ↦ (B * Matrix.perturbedResolvent A B ((y : ℂ) + (η : ℂ) * I) u).trace.im)
        ((Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace.im) x := by
    have hres := hasDerivAt_resolvent_real hAt hη x
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hres
    have hfun : (L.toContinuousLinearMap ∘
        fun y : ℝ ↦ (A + u • B - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹) =
        fun y : ℝ ↦ (B * Matrix.perturbedResolvent A B ((y : ℂ) + (η : ℂ) * I) u).trace.im := by
      funext y; change (B * (A + u • B - ((y : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace.im = _
      rw [Matrix.perturbedResolvent_def]
    have hval : L.toContinuousLinearMap ((A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
        (A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹) =
        (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace.im := by
      change (B * ((A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ *
        (A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹)).trace.im = _
      congr 1
      rw [Matrix.perturbedResolvent_def, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rwa [hfun, hval] at hcomp
  have hcr : Continuous (fun x : ℝ ↦ Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u) :=
    (continuous_perturbedResolvent_2d hA hB hη).comp (continuous_const.prodMk continuous_id)
  have hcont_x : Continuous (fun x : ℝ ↦
      (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace.im) :=
    Complex.continuous_im.comp
      ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hcr.mul continuous_const).mul hcr))
  simp_rw [Complex.neg_im]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_x x)
      (hcont_x.intervalIntegrable E₁ E₂)]

private lemma ftc_u_perturbedResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {η : ℝ} (hη : η ≠ 0)
    (x s : ℝ) :
    ((A + s • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im -
      ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹.trace).im =
    ∫ u in (0 : ℝ)..s,
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im := by
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ X.trace.im
      map_add' := fun X Y ↦ by simp [Matrix.trace_add]
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have hdu (u : ℝ) :
      HasDerivAt (fun r : ℝ ↦ (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) r).trace.im)
        ((-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im) u := by
    have hres := Matrix.hasDerivAt_perturbedResolvent hA hB (z := (x : ℂ) + (η : ℂ) * I)
      (by simp [hη]) u
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u hres
    have hfun : (L.toContinuousLinearMap ∘ Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I)) =
        fun r : ℝ ↦ (Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) r).trace.im := rfl
    have hval : L.toContinuousLinearMap
        (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u)) =
        (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
          Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im := by
      change (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u)).trace.im = _
      rw [Matrix.trace_neg]
    rwa [hfun, hval] at hcomp
  have hcr : Continuous (fun u : ℝ ↦ Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u) :=
    (continuous_perturbedResolvent_2d hA hB hη).comp (continuous_id.prodMk continuous_const)
  have hcu : Continuous (fun u : ℝ ↦
      (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
        Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im) :=
    Complex.continuous_im.comp
      (((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hcr.mul continuous_const).mul hcr)).neg)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdu u)
    (hcu.intervalIntegrable 0 s)
  rw [h0]
  simp [Matrix.perturbedResolvent_def]

/-- Exact first derivative of `t ↦ smoothedCount (A + t • B) E₁ E₂ η`:
the energy integral over `[E₁, E₂]` collapses via FTC to boundary resolvent evaluations. -/
theorem hasDerivAt_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η)
      (-(Real.pi)⁻¹ *
        ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) t).trace.im -
          (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) t).trace.im)) t := by
  have hinv_cont := continuous_perturbedResolvent_2d hA hB hη
  have hcont_2d : Continuous (fun p : ℝ × ℝ ↦
      (-(Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * I) p.2 * B *
        Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * I) p.2).trace).im) := by
    have hinv_swap : Continuous (fun p : ℝ × ℝ ↦
        Matrix.perturbedResolvent A B ((p.1 : ℂ) + (η : ℂ) * I) p.2) :=
      hinv_cont.comp continuous_swap
    exact Complex.continuous_im.comp
      (((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        ((hinv_swap.mul continuous_const).mul hinv_swap)).neg)
  have hdiff_s (s : ℝ) :
      smoothedCount (A + s • B) E₁ E₂ η - smoothedCount A E₁ E₂ η =
        -(Real.pi)⁻¹ * ∫ u in (0 : ℝ)..s,
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) u).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) u).trace.im) := by
    have hcontA := continuous_im_trace_resolvent_real hA hη
    have hcontAs := continuous_im_trace_resolvent_real (isHermitian_add_real_smul hA hB s) hη
    have hswap :
        ∫ x in E₁..E₂, ∫ u in (0 : ℝ)..s,
          (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
            Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im =
        ∫ u in (0 : ℝ)..s, ∫ x in E₁..E₂,
          (-(Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u * B *
            Matrix.perturbedResolvent A B ((x : ℂ) + (η : ℂ) * I) u).trace).im := by
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      exact (hcont_2d.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [smoothedCount_def, smoothedCount_def, ← mul_sub,
      ← intervalIntegral.integral_sub (hcontAs.intervalIntegrable E₁ E₂)
        (hcontA.intervalIntegrable E₁ E₂)]
    simp_rw [ftc_u_perturbedResolvent hA hB hη _ s]
    rw [hswap]
    simp_rw [ftc_x_perturbedResolvent hA hB E₁ E₂ hη, intervalIntegral.integral_neg]
    ring
  have hcont_g : Continuous (fun u : ℝ ↦
      ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) u).trace.im -
        (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) u).trace.im)) := by
    have h1 := (Matrix.contDiff_perturbedResolvent hA hB (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simp [hη])).continuous
    have h2 := (Matrix.contDiff_perturbedResolvent hA hB (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simp [hη])).continuous
    exact (Complex.continuous_im.comp
      ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
        (continuous_const.mul h1))).sub
      (Complex.continuous_im.comp
        ((Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.continuous.comp
          (continuous_const.mul h2)))
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
    (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
  have hfun : (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
      fun s : ℝ ↦ smoothedCount A E₁ E₂ η + -(Real.pi)⁻¹ *
        ∫ u in (0 : ℝ)..s,
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) u).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) u).trace.im) := by
    funext s; linarith [hdiff_s s]
  rw [hfun]
  simpa using (hftc.const_mul (-(Real.pi)⁻¹)).const_add (smoothedCount A E₁ E₂ η)

private lemma hasDerivAt_trace_pow_mul_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((B * Matrix.perturbedResolvent A B z s) ^ (k + 1)).trace)
      (-((k + 1 : ℂ) * ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)).trace)) t := by
  have hres := Matrix.hasDerivAt_perturbedResolvent hA hB hz t
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun X ↦ B * X
      map_add' := fun X Y ↦ mul_add B X Y
      map_smul' := fun r X ↦ by simp }
  have hmul : HasDerivAt (fun s : ℝ ↦ B * Matrix.perturbedResolvent A B z s)
      (-(B * Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t)) t := by
    have hcomp := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hres
    have hfun : (L.toContinuousLinearMap ∘ Matrix.perturbedResolvent A B z) =
        fun s : ℝ ↦ B * Matrix.perturbedResolvent A B z s := rfl
    have hval : L.toContinuousLinearMap
        (-(Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t)) =
        -(B * Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t) := by
      change B * -(Matrix.perturbedResolvent A B z t * B * Matrix.perturbedResolvent A B z t) = _
      simp [Matrix.mul_assoc]
    rwa [hfun, hval] at hcomp
  have hpow : ∀ m : ℕ, HasDerivAt (fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1))
      (-((m + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (m + 2)))) t := by
    intro m
    induction m with
    | zero =>
      simpa [pow_one, pow_two, Matrix.mul_assoc] using hmul
    | succ m ih =>
      have hprod := HasDerivAt.fun_mul ih hmul
      have hfun : (fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1 + 1)) =
          fun s ↦ (B * Matrix.perturbedResolvent A B z s) ^ (m + 1) *
            (B * Matrix.perturbedResolvent A B z s) :=
        funext fun s ↦ pow_succ _ _
      rw [hfun]
      set X := B * Matrix.perturbedResolvent A B z t
      have hval :
          -((m + 1 : ℂ) • X ^ (m + 2)) * X +
              X ^ (m + 1) * -(B * Matrix.perturbedResolvent A B z t * B *
                Matrix.perturbedResolvent A B z t) =
            -((m + 1 + 1 : ℂ) • X ^ (m + 3)) := by
        have hX2 : -(B * Matrix.perturbedResolvent A B z t * B *
            Matrix.perturbedResolvent A B z t) = -(X * X) := by
          simp [X, Matrix.mul_assoc]
        rw [hX2]
        have hpow_step : X ^ (m + 2) * X = X ^ (m + 3) := (pow_succ X (m + 2)).symm
        have hpow_step2 : X ^ (m + 1) * (X * X) = X ^ (m + 3) := by
          rw [← Matrix.mul_assoc, ← pow_succ, ← pow_succ]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, hpow_step, hpow_step2]
        module
      have heq : (m + 1 + 2 : ℕ) = m + 3 := rfl
      rw [heq]
      exact hprod.congr_deriv (by simpa only [X, Nat.cast_add, Nat.cast_one] using hval)
  let T : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r X ↦ by simp [Complex.real_smul] }
  have htr := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hpow k)
  have hfun : (T.toContinuousLinearMap ∘
      fun s : ℝ ↦ (B * Matrix.perturbedResolvent A B z s) ^ (k + 1)) =
      fun s : ℝ ↦ ((B * Matrix.perturbedResolvent A B z s) ^ (k + 1)).trace := rfl
  have hval : T.toContinuousLinearMap
      (-((k + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)))) =
      -((k + 1 : ℂ) * ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)).trace) := by
    change (-((k + 1 : ℂ) • ((B * Matrix.perturbedResolvent A B z t) ^ (k + 2)))).trace = _
    rw [Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  rwa [hfun, hval] at htr

/-- Exact higher derivative formula for `t ↦ smoothedCount (A + t • B) E₁ E₂ η` (`k ≥ 1`). -/
theorem iteratedDeriv_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv (k + 1) (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) t =
      ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
        (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) t) ^ (k + 1)).trace.im -
          ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) t) ^ (k + 1)).trace.im) := by
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_one]
    have h1 := (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).deriv
    rw [h1]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (k + 1) (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
        fun s ↦ ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) s) ^ (k + 1)).trace.im -
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) s) ^ (k + 1)).trace.im) :=
      funext ih
    rw [hfun]
    have hd₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_trace_pow_mul_perturbed hA hB (z := (E₂ : ℂ) + (η : ℂ) * I) (by simp [hη]) k t)
    have hd₁ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_trace_pow_mul_perturbed hA hB (z := (E₁ : ℂ) + (η : ℂ) * I) (by simp [hη]) k t)
    have hd : HasDerivAt
        (fun s ↦ ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          (((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) s) ^ (k + 1)).trace.im -
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) s) ^ (k + 1)).trace.im))
        (((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi) *
          ((-((k + 1 : ℂ) *
            ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) t) ^ (k + 2)).trace)).im -
          (-((k + 1 : ℂ) *
            ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) t) ^ (k + 2)).trace)).im))
        t :=
      (hd₂.sub hd₁).const_mul ((-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi)
    rw [hd.deriv]
    simp only [Complex.neg_im,
      show ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).im = c * z.im from fun c z ↦ by simp,
      show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- Smoothness (`C^∞`) of `t ↦ smoothedCount (A + t • B) E₁ E₂ η`. -/
theorem contDiff_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) := by
  rw [contDiff_infty]
  intro m
  cases m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun t ↦
      (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).differentiableAt
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η) =
        fun t ↦ -(Real.pi)⁻¹ *
          ((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) t).trace.im -
            (B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) t).trace.im) :=
      funext fun t ↦ (hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη t).deriv
    rw [hderiv]
    have hc₂ := Matrix.contDiff_perturbedResolvent hA hB (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simp [hη])
    have hc₁ := Matrix.contDiff_perturbedResolvent hA hB (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simp [hη])
    let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun X ↦ (B * X).trace.im
        map_add' := fun X Y ↦ by simp [mul_add, Matrix.trace_add]
        map_smul' := fun r X ↦ by simp [Complex.real_smul] }
    exact contDiff_const.mul
      ((L.toContinuousLinearMap.contDiff.comp (hc₂.of_le (by simp))).sub
        (L.toContinuousLinearMap.contDiff.comp (hc₁.of_le (by simp))))

end MatrixCalculus

/-! ### Explicit traces of powers of elementary Hermitian perturbations times a matrix -/

private lemma single_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n) (c : ℂ) (G : Matrix n n ℂ) (i j : n) :
    (Matrix.single a b c * G) i j = if i = a then c * G b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i = a
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro k _ hkb; simp [Matrix.single, Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Matrix.single, Ne.symm hi]

/-- `Tr ((symmElementary a a * G) ^ k) = (G a a) ^ k` for every `k ≥ 1`. -/
theorem trace_pow_symmElementary_self_mul {n : Type*} [Fintype n] [DecidableEq n]
    (a : n) (G : Matrix n n ℂ) (k : ℕ) :
    ((Matrix.symmElementary a a * G) ^ (k + 1)).trace = (G a a) ^ (k + 1) := by
  have hpow : ∀ m : ℕ, ∀ i j : n,
      ((Matrix.symmElementary a a * G) ^ (m + 1)) i j =
        if i = a then (G a a) ^ m * G a j else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_one, Matrix.symmElementary_self, single_mul_apply]
      simp
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      by_cases hi : i = a
      · subst hi
        simp only [↓reduceIte]
        have hsum : ∀ x : n,
            ((Matrix.symmElementary i i * G) ^ (m + 1)) i x *
              (Matrix.symmElementary i i * G) x j =
            if x = i then (G i i) ^ m * G i i * G i j else 0 := by
          intro x
          rw [ih i x, Matrix.symmElementary_self, single_mul_apply]
          by_cases hx : x = i
          · subst hx; simp [mul_assoc]
          · simp [hx]
        simp_rw [hsum]
        rw [Finset.sum_eq_single i]
        · simp [pow_succ]
        · intro x _ hxi; simp [hxi]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ by rw [ih i x]; simp [hi]
  rw [Matrix.trace, Finset.sum_eq_single a]
  · change ((Matrix.symmElementary a a * G) ^ (k + 1)) a a = (G a a) ^ (k + 1)
    rw [hpow k a a]; simp [pow_succ]
  · intro x _ hxa
    change ((Matrix.symmElementary a a * G) ^ (k + 1)) x x = 0
    rw [hpow k x x]; simp [hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Explicit `2 × 2` block trace formulas for `symmElementary a b * G` (`a ≠ b`) at orders `1..4`.
-/
theorem trace_symmElementary_mul_orders {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) (G : Matrix n n ℂ) :
    (Matrix.symmElementary a b * G).trace = G b a + G a b ∧
    ((Matrix.symmElementary a b * G) ^ 2).trace =
      G b a ^ 2 + G a b ^ 2 + 2 * G a a * G b b ∧
    ((Matrix.symmElementary a b * G) ^ 3).trace =
      G b a ^ 3 + G a b ^ 3 + 3 * G a a * G b b * (G b a + G a b) ∧
    ((Matrix.symmElementary a b * G) ^ 4).trace =
      G b a ^ 4 + G a b ^ 4 + 4 * G a a * G b b * (G b a ^ 2 + G a b ^ 2 + G b a * G a b) +
        2 * G a a ^ 2 * G b b ^ 2 := by
  set X := Matrix.symmElementary a b * G
  have hX (i j : n) : X i j = (if i = a then G b j else 0) + (if i = b then G a j else 0) := by
    simp [X, Matrix.symmElementary_of_ne hab, add_mul, single_mul_apply]
  have hXa (j : n) : X a j = G b j := by simp [hX a j, hab]
  have hXb (j : n) : X b j = G a j := by simp [hX b j, hab.symm]
  have hXo {i : n} (ha : i ≠ a) (hb : i ≠ b) (j : n) : X i j = 0 := by simp [hX i j, ha, hb]
  have hsum_ab (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
      ∑ i : n, f i = f a + f b := by
    have hsub : ({a, b} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair hab]
  have hmul_ab (Y : Matrix n n ℂ) (i j : n) :
      (Y * X) i j = Y i a * G b j + Y i b * G a j := by
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by rw [hXo hka hkb, mul_zero]), hXa, hXb]
  have htr_left (Y : Matrix n n ℂ) (hYo : ∀ i, i ≠ a → i ≠ b → ∀ j, Y i j = 0) :
      Y.trace = Y a a + Y b b :=
    hsum_ab _ (fun k hka hkb ↦ hYo k hka hkb k)
  have hX2_eq : X ^ 2 = X * X := pow_two X
  have hX3_eq : X ^ 3 = (X ^ 2) * X := pow_succ X 2
  have hX4_eq : X ^ 4 = (X ^ 3) * X := pow_succ X 3
  have hX2_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 2) i j = 0 := by
    rw [hX2_eq, hmul_ab, hXo ha hb, hXo ha hb]; ring
  have hX3_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 3) i j = 0 := by
    rw [hX3_eq, hmul_ab, hX2_o i ha hb, hX2_o i ha hb]; ring
  have hX4_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 4) i j = 0 := by
    rw [hX4_eq, hmul_ab, hX3_o i ha hb, hX3_o i ha hb]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr_left X (fun i ha hb j ↦ hXo ha hb j), hXa, hXb]
  · rw [htr_left (X ^ 2) hX2_o, hX2_eq, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring
  · rw [htr_left (X ^ 3) hX3_o, hX3_eq, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring
  · rw [htr_left (X ^ 4) hX4_o, hX4_eq, hmul_ab, hmul_ab,
      hX3_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring

/-- Explicit `2 × 2` block trace formulas for `skewHermitianElementary a b * G` (`a ≠ b`)
at orders `1..4`. -/
theorem trace_skewHermitianElementary_mul_orders {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) (G : Matrix n n ℂ) :
    (Matrix.skewHermitianElementary a b * G).trace = I * (G b a - G a b) ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 2).trace =
      -(G b a ^ 2 + G a b ^ 2) + 2 * G a a * G b b ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 3).trace =
      I * (-(G b a ^ 3 - G a b ^ 3) + 3 * G a a * G b b * (G b a - G a b)) ∧
    ((Matrix.skewHermitianElementary a b * G) ^ 4).trace =
      G b a ^ 4 + G a b ^ 4 + 4 * G a a * G b b * (-(G b a ^ 2) - G a b ^ 2 + G b a * G a b) +
        2 * G a a ^ 2 * G b b ^ 2 := by
  set X := Matrix.skewHermitianElementary a b * G
  have hX (i j : n) :
      X i j = I * ((if i = a then G b j else 0) - (if i = b then G a j else 0)) := by
    simp [X, Matrix.skewHermitianElementary_of_ne hab, sub_mul, single_mul_apply]
  have hXa (j : n) : X a j = I * G b j := by simp [hX a j, hab]
  have hXb (j : n) : X b j = -(I * G a j) := by simp [hX b j, hab.symm]
  have hXo {i : n} (ha : i ≠ a) (hb : i ≠ b) (j : n) : X i j = 0 := by simp [hX i j, ha, hb]
  have hsum_ab (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
      ∑ i : n, f i = f a + f b := by
    have hsub : ({a, b} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair hab]
  have hmul_ab (Y : Matrix n n ℂ) (i j : n) :
      (Y * X) i j = Y i a * (I * G b j) + Y i b * (-(I * G a j)) := by
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by rw [hXo hka hkb, mul_zero]), hXa, hXb]
  have htr_left (Y : Matrix n n ℂ) (hYo : ∀ i, i ≠ a → i ≠ b → ∀ j, Y i j = 0) :
      Y.trace = Y a a + Y b b :=
    hsum_ab _ (fun k hka hkb ↦ hYo k hka hkb k)
  have hX2_eq : X ^ 2 = X * X := pow_two X
  have hX3_eq : X ^ 3 = (X ^ 2) * X := pow_succ X 2
  have hX4_eq : X ^ 4 = (X ^ 3) * X := pow_succ X 3
  have hX2_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 2) i j = 0 := by
    rw [hX2_eq, hmul_ab, hXo ha hb, hXo ha hb]; ring
  have hX3_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 3) i j = 0 := by
    rw [hX3_eq, hmul_ab, hX2_o i ha hb, hX2_o i ha hb]; ring
  have hX4_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 4) i j = 0 := by
    rw [hX4_eq, hmul_ab, hX3_o i ha hb, hX3_o i ha hb]; ring
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, hI3]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htr_left X (fun i ha hb j ↦ hXo ha hb j), hXa, hXb]; ring
  · rw [htr_left (X ^ 2) hX2_o, hX2_eq, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 2 + G a b ^ 2 - 2 * G a a * G b b) * hI2
  · rw [htr_left (X ^ 3) hX3_o, hX3_eq, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 3 - G a b ^ 3 - 3 * G a a * G b b * (G b a - G a b)) * hI3
  · rw [htr_left (X ^ 4) hX4_o, hX4_eq, hmul_ab, hmul_ab,
      hX3_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]
    linear_combination (G b a ^ 4 + G a b ^ 4 -
      4 * G a a * G b b * (G b a ^ 2 + G a b ^ 2 - G b a * G a b) +
      2 * G a a ^ 2 * G b b ^ 2) * hI4

/-! ### Woodbury `2 × 2` stability and trace bounds for elementary perturbations -/

private lemma perturbedResolvent_second_identity {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    (t : ℝ) :
    Matrix.perturbedResolvent A B z t =
      Matrix.perturbedResolvent A B z 0 -
        (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B * Matrix.perturbedResolvent A B z t) := by
  have hAt : (A + t • B).IsHermitian := isHermitian_add_real_smul hA hB t
  have hu0 : IsUnit (A - z • 1) := hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hut : IsUnit (A + t • B - z • 1) :=
    hAt.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
  have hmul0 : Matrix.perturbedResolvent A B z 0 * (A - z • 1) = 1 := by
    rw [Matrix.perturbedResolvent_def, zero_smul, add_zero]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu0)
  have hmult : (A + t • B - z • 1) * Matrix.perturbedResolvent A B z t = 1 := by
    rw [Matrix.perturbedResolvent_def]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hut)
  have htB : t • B = (t : ℂ) • B := by ext i j; simp [Complex.real_smul]
  calc Matrix.perturbedResolvent A B z t
      = 1 * Matrix.perturbedResolvent A B z t := (Matrix.one_mul _).symm
    _ = Matrix.perturbedResolvent A B z 0 * (A - z • 1) * Matrix.perturbedResolvent A B z t := by
          rw [hmul0]
    _ = Matrix.perturbedResolvent A B z 0 * ((A + t • B - z • 1) - (t : ℂ) • B) *
          Matrix.perturbedResolvent A B z t := by congr 2; rw [htB]; abel
    _ = Matrix.perturbedResolvent A B z 0 *
          ((A + t • B - z • 1) * Matrix.perturbedResolvent A B z t) -
          (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B *
            Matrix.perturbedResolvent A B z t) := by
          simp [mul_sub, sub_mul, Matrix.mul_assoc]
    _ = Matrix.perturbedResolvent A B z 0 -
          (t : ℂ) • (Matrix.perturbedResolvent A B z 0 * B *
            Matrix.perturbedResolvent A B z t) := by
          rw [hmult, Matrix.mul_one]

/-- For any elementary perturbation supported on `{a, b}` with entries of norm `≤ 1`, if
`|t| ≤ 1 / 16` and `max_{i,j ∈ {a,b}} ‖G(0) i j‖ ≤ 2`, then the perturbed `2 × 2` block stays
bounded by `4`. -/
theorem norm_perturbedResolvent_block_le_of_elementary {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0)
    (hG0 : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖Matrix.perturbedResolvent A B z 0 i j‖ ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖Matrix.perturbedResolvent A B z t i j‖ ≤ 4 := by
  set G0 := Matrix.perturbedResolvent A B z 0
  set Gt := Matrix.perturbedResolvent A B z t
  have hres : Gt = G0 - (t : ℂ) • (G0 * B * Gt) :=
    perturbedResolvent_second_identity hA hB hz t
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  set M : ℝ := S.sup' ⟨a, by simp [S]⟩ fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Gt i j‖
  have hM_ge (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖Gt i j‖ ≤ M :=
    (Finset.le_sup' (fun j ↦ ‖Gt i j‖) hj).trans
      (Finset.le_sup' (fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Gt i j‖) hi)
  have hM_nonneg : 0 ≤ M := (norm_nonneg (Gt a a)).trans (hM_ge a (by simp [S]) a (by simp [S]))
  have hstep (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖Gt i j‖ ≤ 2 + |t| * (8 * M) := by
    have hentry := congrFun (congrFun hres i) j
    rw [hentry]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (hG0 i hi j hj) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hrow : ∑ k : n, G0 i k * (B * Gt) k j = ∑ k ∈ S, G0 i k * (B * Gt) k j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
      have hBk : (B * Gt) k j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hBkl : B k l = 0
          · simp [hBkl]
          · exfalso; have := (hBsupp k l hBkl).1
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
            exact hk this
      rw [hBk, mul_zero]
    rw [hrow]
    refine (norm_sum_le S _).trans ?_
    calc ∑ k ∈ S, ‖G0 i k * (B * Gt) k j‖
        ≤ ∑ _k ∈ S, (2 * (2 * M)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul]
          refine mul_le_mul (hG0 i hi k hk) ?_ (norm_nonneg _) (by positivity)
          rw [Matrix.mul_apply]
          have hcol : ∑ l : n, B k l * Gt l j = ∑ l ∈ S, B k l * Gt l j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
            by_cases hBkl : B k l = 0
            · simp [hBkl]
            · exfalso; have := (hBsupp k l hBkl).2
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
              exact hl this
          rw [hcol]
          refine (norm_sum_le S _).trans ?_
          calc ∑ l ∈ S, ‖B k l * Gt l j‖
              ≤ ∑ _l ∈ S, M := Finset.sum_le_sum fun l hl ↦ by
                rw [norm_mul]
                exact (mul_le_mul (hBnorm k l) (hM_ge l hl j hj) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul])
            _ = (S.card : ℝ) * M := by simp
            _ ≤ 2 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM_nonneg
      _ = (S.card : ℝ) * (2 * (2 * M)) := by simp
      _ ≤ 2 * (2 * (2 * M)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 8 * M := by ring
  have hM_le : M ≤ 2 + |t| * (8 * M) := by
    refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun j hj ↦ hstep i hi j hj
  have hM4 : M ≤ 4 := by nlinarith
  intro i hi j hj
  exact (hM_ge i hi j hj).trans hM4

/-- Exact Sherman-Morrison imaginary-part bound for diagonal perturbation `symmElementary a a`:
when `‖G(0) a a‖ ≤ 2` and `|t| ≤ 1 / 4`, `‖G(t) a a‖ ≤ 4` and
`(G(t) a a).im ≤ 4 * (G(0) a a).im`. -/
theorem diag_perturbedResolvent_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (a : n) {z : ℂ} (hz : 0 < z.im)
    (hG0 : ‖Matrix.perturbedResolvent A (Matrix.symmElementary a a) z 0 a a‖ ≤ 2)
    {t : ℝ} (ht : |t| ≤ 1 / 4) :
    ‖Matrix.perturbedResolvent A (Matrix.symmElementary a a) z t a a‖ ≤ 4 ∧
      (Matrix.perturbedResolvent A (Matrix.symmElementary a a) z t a a).im ≤
        4 * (Matrix.perturbedResolvent A (Matrix.symmElementary a a) z 0 a a).im := by
  set B := Matrix.symmElementary a a
  set G0 := Matrix.perturbedResolvent A B z 0
  set Gt := Matrix.perturbedResolvent A B z t
  have hres : Gt = G0 - (t : ℂ) • (G0 * B * Gt) :=
    perturbedResolvent_second_identity hA (Matrix.isHermitian_symmElementary a a) hz.ne' t
  have hsm : (1 + (t : ℂ) * G0 a a) * Gt a a = G0 a a := by
    have h1 := congrFun (congrFun hres a) a
    have hmid : (G0 * B * Gt) a a = G0 a a * Gt a a := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [B, Matrix.symmElementary_self]
      · intro k _ hka; simp [B, Matrix.symmElementary_self, hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmid] at h1
    linear_combination h1
  have hden_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (t : ℂ) * G0 a a‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * G0 a a))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    nlinarith [abs_nonneg t, norm_nonneg (G0 a a)]
  have hden_ne : (1 : ℂ) + (t : ℂ) * G0 a a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; linarith
  have hGt_eq : Gt a a = G0 a a / (1 + (t : ℂ) * G0 a a) := by
    rw [eq_div_iff hden_ne, mul_comm]; exact hsm
  refine ⟨?_, ?_⟩
  · rw [hGt_eq, norm_div]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [hGt_eq, Complex.div_im, ← sub_div]
    have hre : (1 + (t : ℂ) * G0 a a).re = 1 + t * (G0 a a).re := by simp
    have him : (1 + (t : ℂ) * G0 a a).im = t * (G0 a a).im := by simp
    have hnum : (G0 a a).im * (1 + (t : ℂ) * G0 a a).re -
        (G0 a a).re * (1 + (t : ℂ) * G0 a a).im = (G0 a a).im := by
      rw [hre, him]; ring
    rw [hnum]
    have hns : (1 / 4 : ℝ) ≤ Complex.normSq (1 + (t : ℂ) * G0 a a) := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith
    have him0_pos : 0 < (G0 a a).im := by
      have hG0_eq : G0 = (A - z • 1)⁻¹ := by simp [G0, Matrix.perturbedResolvent_def]
      rw [hG0_eq]
      exact hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) a
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Trace bound `‖((B * G) ^ k).trace‖ ≤ 2 * (4 * R) ^ k` when `B` is supported on `{a, b}` with
entries of norm `≤ 1` and `G` has entries on `{a, b}` bounded by `R`. -/
theorem norm_trace_pow_elementary_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (B G : Matrix n n ℂ) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖G i j‖ ≤ R) (k : ℕ) :
    ‖((B * G) ^ (k + 1)).trace‖ ≤ 2 * (4 * R) ^ (k + 1) := by
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  have hBG_supp (i j : n) (hi : i ∉ S) : (B * G) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi (hBsupp i l hBil).1
  have hBG_norm (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖(B * G) i j‖ ≤ 2 * R := by
    rw [Matrix.mul_apply]
    have hsum : ∑ l : n, B i l * G l j = ∑ l ∈ S, B i l * G l j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        exact hl (hBsupp i l hBil).2
    rw [hsum]
    refine (norm_sum_le S _).trans ?_
    calc ∑ l ∈ S, ‖B i l * G l j‖
        ≤ ∑ _l ∈ S, R := Finset.sum_le_sum fun l hl ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hBnorm i l) (hG l hl j hj) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      _ = (S.card : ℝ) * R := by simp
      _ ≤ 2 * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hR
  have hpow : ∀ m : ℕ,
      (∀ i j : n, i ∉ S → ((B * G) ^ (m + 1)) i j = 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, ‖((B * G) ^ (m + 1)) i j‖ ≤ (4 * R) ^ m * (2 * R)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i j hi ↦ by simpa [pow_one] using hBG_supp i j hi,
        fun i hi j hj ↦ by simpa [pow_one] using hBG_norm i hi j hj⟩
    | succ m ih =>
      refine ⟨fun i j hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [ih.1 i l hi, zero_mul]
      · rw [pow_succ, Matrix.mul_apply]
        have hsum : ∑ l : n, ((B * G) ^ (m + 1)) i l * (B * G) l j =
            ∑ l ∈ S, ((B * G) ^ (m + 1)) i l * (B * G) l j := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
          rw [hBG_supp l j hl, mul_zero]
        rw [hsum]
        refine (norm_sum_le S _).trans ?_
        calc ∑ l ∈ S, ‖((B * G) ^ (m + 1)) i l * (B * G) l j‖
            ≤ ∑ _l ∈ S, ((4 * R) ^ m * (2 * R) * (2 * R)) := Finset.sum_le_sum fun l hl ↦ by
              rw [norm_mul]
              exact mul_le_mul (ih.2 i hi l hl) (hBG_norm l hl j hj) (norm_nonneg _) (by positivity)
          _ = (S.card : ℝ) * ((4 * R) ^ m * (2 * R) * (2 * R)) := by simp
          _ ≤ 2 * ((4 * R) ^ m * (2 * R) * (2 * R)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (4 * R) ^ (m + 1) * (2 * R) := by rw [pow_succ]; ring
  have htr : ((B * G) ^ (k + 1)).trace = ∑ i ∈ S, ((B * G) ^ (k + 1)) i i := by
    rw [Matrix.trace]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (hpow k).1 i i hi).symm
  rw [htr]
  refine (norm_sum_le S _).trans ?_
  calc ∑ i ∈ S, ‖((B * G) ^ (k + 1)) i i‖
      ≤ ∑ _i ∈ S, ((4 * R) ^ k * (2 * R)) := Finset.sum_le_sum fun i hi ↦ (hpow k).2 i hi i hi
    _ = (S.card : ℝ) * ((4 * R) ^ k * (2 * R)) := by simp
    _ ≤ 2 * ((4 * R) ^ k * (2 * R)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 2 * (4 * R) ^ (k + 1) := by
        rw [pow_succ]
        have : 0 ≤ (4 * R) ^ k := by positivity
        nlinarith

end ProbabilityTheory
end
end
