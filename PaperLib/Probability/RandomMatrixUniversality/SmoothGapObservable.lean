module

public import PaperLib.Probability.RandomMatrixUniversality.BeyRigidity
public import PaperLib.Probability.RandomMatrixUniversality.GaussianDivisible
public import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smooth Resolvent Gap Observables and Rank-2 Perturbation Derivatives

Approximates the microscopic bulk gap tuple `bulkGapTuple` of an `N × N` Hermitian matrix by a
`C^∞` resolvent functional `smoothGapTuple` built from the integrated Stieltjes transform
`smoothEigCount` and a compactly supported `ContDiffBump` cutoff, and establishes:

1. **Exact gap integral identity**: `λ_j - λ_i = ∫_a^b 1_{i+1 ≤ N(x) ≤ j} dx` (valid even with
   degenerate eigenvalues).
2. **Smooth counting approximation & resolvent entry bounds**: via an elementary `[d, 2d]`
   comparison, `|smoothEigCount A η x - eigCount A hA x| < 1/4` away from `[λ_k - ℓ, λ_k + ℓ]`,
   and `‖(A - (x + i η) • 1)⁻¹ u v‖ ≤ 4 (η₀ / η) + 10 log (10 / η₀)`.
3. **Exact FTC `k`-th derivatives and rank-2 Woodbury transfer**: for `V = hermitianDir p`,
   `iteratedDeriv k (s ↦ smoothEigCount (A + s • V) η x)` collapses via FTC to a difference of
   `((R * V)^k).trace` terms bounded by `(2 M)^k`, yielding explicit `k`-th derivative bounds on
   `s ↦ O (smoothGapTuple (A + s • V) ...)` for any `O ∈ C_c^∞(ℝ^m)`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Ascending eigenvalues, bulk gap tuple, and exact gap integral identity -/

section GapIntegral

/-- Ascending `k`-th eigenvalue `λ_0 ≤ λ_1 ≤ … ≤ λ_{N-1}` of an `N × N` Hermitian matrix. -/
@[expose] def eigAsc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : Fin N) : ℝ :=
  hA.eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm)

/-- Definitional expansion of `eigAsc`. -/
@[simp] theorem eigAsc_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : Fin N) : eigAsc A hA k = hA.eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm) := (rfl)

/-- `eigAsc A hA` is monotone nondecreasing on `Fin N`. -/
theorem monotone_eigAsc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) :
    Monotone (eigAsc A hA) := fun _ _ hab ↦
  hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab)

/-- Rescaled `m`-tuple of microscopic bulk gaps starting at index `i`, matching
`dysonBulkGapTuple`. -/
@[expose] def bulkGapTuple {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (i : Fin N) (m : ℕ) : Fin m → ℝ :=
  fun r ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
    (if h : i.val + (r.val + 1) < N then eigAsc A hA ⟨i.val + (r.val + 1), h⟩ - eigAsc A hA i
      else 0)

/-- Eigenvalue counting function `N(x) = #{k : Fin N | eigAsc A hA k ≤ x}`. -/
def eigCount {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin N ↦ eigAsc A hA k ≤ x).card

/-- `eigCount` equals the cardinality of `{k : Fin N | hA.eigenvalues k ≤ x}`. -/
theorem eigCount_eq_card_eigenvalues {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (x : ℝ) :
    eigCount A hA x = (Finset.univ.filter fun k : Fin N ↦ hA.eigenvalues k ≤ x).card := by
  let e1 : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
  let e2 : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  have h1 : eigCount A hA x =
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ x).card := by
    refine Finset.card_bij (fun k _ ↦ e1 k) ?_ (fun _ _ _ _ h ↦ e1.injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro j hj
      refine ⟨e1.symm j, ?_, e1.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      change hA.eigenvalues₀ (e1 (e1.symm j)) ≤ x; rwa [e1.apply_symm_apply]
  have h2 : (Finset.univ.filter fun k : Fin N ↦ hA.eigenvalues k ≤ x).card =
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ x).card := by
    refine Finset.card_bij (fun k _ ↦ e2 k) ?_ (fun _ _ _ _ h ↦ e2.injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · intro j hj
      refine ⟨e2.symm j, ?_, e2.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      change hA.eigenvalues₀ (e2 (e2.symm j)) ≤ x; rwa [e2.apply_symm_apply]
  exact h1.trans h2.symm

/-- Exact set identity `{x | i + 1 ≤ eigCount x ≤ j} = [λ_i, λ_j)` (valid even with ties). -/
theorem setOf_eigCount_between_eq_Ico {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (i j : Fin N) :
    {x : ℝ | i.val + 1 ≤ eigCount A hA x ∧ eigCount A hA x ≤ j.val} =
      Set.Ico (eigAsc A hA i) (eigAsc A hA j) := by
  have hmono := monotone_eigAsc A hA
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor
  · rintro ⟨hlo, hhi⟩; constructor
    · by_contra hlt; push Not at hlt
      have hsub : (Finset.univ.filter fun k : Fin N ↦ eigAsc A hA k ≤ x) ⊆ Finset.Iio i := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
        by_contra hge; push Not at hge
        exact (hlt.trans_le (hmono hge)).not_ge hk
      have hc : eigCount A hA x ≤ i.val := (Finset.card_le_card hsub).trans (by simp)
      omega
    · by_contra hge; push Not at hge
      have hsup : Finset.Iic j ⊆ (Finset.univ.filter fun k : Fin N ↦ eigAsc A hA k ≤ x) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hk ⊢
        exact (hmono hk).trans hge
      have hc : j.val + 1 ≤ eigCount A hA x :=
        (by simp : (Finset.Iic j).card = j.val + 1) ▸ Finset.card_le_card hsup
      omega
  · rintro ⟨hlo, hhi⟩; constructor
    · have hsup : Finset.Iic i ⊆ (Finset.univ.filter fun k : Fin N ↦ eigAsc A hA k ≤ x) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hk ⊢
        exact (hmono hk).trans hlo
      exact (by simp : (Finset.Iic i).card = i.val + 1) ▸ Finset.card_le_card hsup
    · have hsub : (Finset.univ.filter fun k : Fin N ↦ eigAsc A hA k ≤ x) ⊆ Finset.Iio j := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
        by_contra hge; push Not at hge
        exact (hhi.trans_le (hmono hge)).not_ge hk
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Exact gap integral identity: whenever `a ≤ λ_i ≤ λ_j ≤ b`,
`λ_j - λ_i = ∫ x in a..b, 1_{i+1 ≤ eigCount x ≤ j} dx`. -/
theorem eigAsc_sub_eq_integral_indicator {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) {i j : Fin N} (hij : i ≤ j) {a b : ℝ}
    (ha : a ≤ eigAsc A hA i) (hb : eigAsc A hA j ≤ b) :
    eigAsc A hA j - eigAsc A hA i =
      ∫ x in a..b,
        Set.indicator {x : ℝ | i.val + 1 ≤ eigCount A hA x ∧ eigCount A hA x ≤ j.val}
          (fun _ ↦ (1 : ℝ)) x := by
  have hle : eigAsc A hA i ≤ eigAsc A hA j := monotone_eigAsc A hA hij
  rw [setOf_eigCount_between_eq_Ico A hA i j, intervalIntegral.integral_of_le (by linarith),
    integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico (eigAsc A hA i) (eigAsc A hA j) ∩ Set.Ioc a b =
      if a = eigAsc A hA i then Set.Ioo (eigAsc A hA i) (eigAsc A hA j)
      else Set.Ico (eigAsc A hA i) (eigAsc A hA j) := by
    split_ifs with heq
    · subst heq; ext x; simp only [mem_inter_iff, mem_Ico, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, ⟨h1, h2.le.trans hb⟩⟩⟩
    · have ha' : a < eigAsc A hA i := lt_of_le_of_ne ha heq
      ext x; simp only [mem_inter_iff, mem_Ico, mem_Ioc]
      exact ⟨fun h ↦ h.1,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨ha'.trans_le h1, h2.le.trans hb⟩⟩⟩
  rw [hinter]
  split_ifs
  · rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  · rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

end GapIntegral

/-! ### Section 2: Smoothed counting function `smoothEigCount` and resolvent bounds -/

section SmoothCounting

/-- Imaginary part of `((λ : ℂ) - (x + i y))⁻¹` equals `y / ((x - λ)^2 + y^2)`. -/
private lemma im_inv_ofReal_sub_mk (lam x y : ℝ) :
    ((RCLike.ofReal lam - (⟨x, y⟩ : ℂ))⁻¹).im = y / ((x - lam) ^ 2 + y ^ 2) := by
  have h : (RCLike.ofReal lam - (⟨x, y⟩ : ℂ)) = ⟨lam - x, -y⟩ := by
    apply Complex.ext <;> simp
  rw [h, Complex.inv_im, Complex.normSq_apply]; dsimp only; ring

/-- Smoothed eigenvalue counting function obtained by integrating `(1 / π) Im Tr G(u + i η)`
from `-4` to `x`. -/
@[expose] def smoothEigCount {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (η x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ u in (-4 : ℝ)..x, ((A - (⟨u, η⟩ : ℂ) • 1)⁻¹.trace).im

/-- Exact `arctan` spectral identity for `smoothEigCount A η x` when `0 < η`. -/
theorem smoothEigCount_eq_sum_arctan {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    {η : ℝ} (hη : 0 < η) (x : ℝ) :
    smoothEigCount A η x =
      (1 / Real.pi) * ∑ k : Fin N,
        (Real.arctan ((x - hA.eigenvalues k) / η) -
          Real.arctan ((-4 - hA.eigenvalues k) / η)) := by
  unfold smoothEigCount; congr 1
  have htr : ∀ w : ℝ, ((A - (⟨w, η⟩ : ℂ) • 1)⁻¹.trace).im =
      ∑ k : Fin N, η / ((w - hA.eigenvalues k) ^ 2 + η ^ 2) := fun w ↦ by
    have hz : (⟨w, η⟩ : ℂ) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simpa using hη.ne')
    rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ ↦ im_inv_ofReal_sub_mk (hA.eigenvalues k) w η
  simp_rw [htr]
  have hc (k : Fin N) : Continuous fun w : ℝ ↦ η / ((w - hA.eigenvalues k) ^ 2 + η ^ 2) :=
    continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const)
      fun w ↦ by positivity
  have hterm (k : Fin N) :
      ∫ w in (-4 : ℝ)..x, η / ((w - hA.eigenvalues k) ^ 2 + η ^ 2) =
        Real.arctan ((x - hA.eigenvalues k) / η) -
          Real.arctan ((-4 - hA.eigenvalues k) / η) := by
    have hd : ∀ w ∈ Set.uIcc (-4 : ℝ) x,
        HasDerivAt (fun t ↦ Real.arctan ((t - hA.eigenvalues k) / η))
          (η / ((w - hA.eigenvalues k) ^ 2 + η ^ 2)) w := fun w _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t - hA.eigenvalues k) / η) (1 / η) w :=
        ((hasDerivAt_id w).sub_const (hA.eigenvalues k)).div_const η
      have hcomp := (Real.hasDerivAt_arctan ((w - hA.eigenvalues k) / η)).comp w hlin
      refine hcomp.congr_deriv ?_
      have hpos : (w - hA.eigenvalues k) ^ 2 + η ^ 2 ≠ 0 := by positivity
      have hden : 1 + ((w - hA.eigenvalues k) / η) ^ 2 ≠ 0 := by positivity
      field_simp [hη.ne', hpos, hden]; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc k).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hc k).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun k _ ↦ hterm k

/-- Elementary `[d, 2d]` comparison: for `0 < η₀` and `d ∈ [η₀, 5]`,
`1 / d ≤ 5 * ∫ y in η₀..10, 1 / (d^2 + y^2) dy`. -/
theorem inv_le_five_mul_integral_inv_sq_add {η₀ d : ℝ} (hη₀ : 0 < η₀) (hd_lo : η₀ ≤ d)
    (hd_hi : d ≤ 5) :
    1 / d ≤ 5 * ∫ y in η₀..10, 1 / (d ^ 2 + y ^ 2) := by
  have hd_pos : 0 < d := lt_of_lt_of_le hη₀ hd_lo
  have hc : Continuous fun y : ℝ ↦ 1 / (d ^ 2 + y ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun y ↦ by positivity
  have h1 : (1 / (5 * d ^ 2)) * (2 * d - d) ≤ ∫ y in d..(2 * d), 1 / (d ^ 2 + y ^ 2) := by
    have hconst := intervalIntegral.integral_mono_on (μ := volume) (a := d) (b := 2 * d)
      (f := fun _ : ℝ ↦ 1 / (5 * d ^ 2)) (g := fun y : ℝ ↦ 1 / (d ^ 2 + y ^ 2))
      (by linarith) (continuous_const.intervalIntegrable d (2 * d))
      (hc.intervalIntegrable d (2 * d)) fun y hy ↦ by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : y ^ 2 ≤ (2 * d) ^ 2 := by nlinarith [hy.1, hy.2]
        nlinarith
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (2 * d - d)] using hconst
  have h2 : ∫ y in d..(2 * d), 1 / (d ^ 2 + y ^ 2) ≤ ∫ y in η₀..10, 1 / (d ^ 2 + y ^ 2) := by
    have hsub1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable η₀ d) (hc.intervalIntegrable d (2 * d))
    have hsub2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable η₀ (2 * d)) (hc.intervalIntegrable (2 * d) 10)
    have hnn1 : 0 ≤ ∫ y in η₀..d, 1 / (d ^ 2 + y ^ 2) :=
      intervalIntegral.integral_nonneg hd_lo fun y _ ↦ by positivity
    have hnn2 : 0 ≤ ∫ y in (2 * d)..10, 1 / (d ^ 2 + y ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ by positivity
    linarith
  have hsimp : 5 * ((1 / (5 * d ^ 2)) * (2 * d - d)) = 1 / d := by field_simp [hd_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 5)]

/-- Pointwise approximation bound for `smoothEigCount A η x - eigCount A hA x` away from
eigenvalues, given `Im Tr G(x + i y) ≤ 2 N` for `y ∈ [η₀, 10]`. -/
theorem abs_smoothEigCount_sub_eigCount_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) {η η₀ ℓ x : ℝ}
    (hη : 0 < η) (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (hx : |x| ≤ 2) (hspec : ∀ k : Fin N, |hA.eigenvalues k| ≤ 3)
    (hsep : ∀ k : Fin N, ℓ ≤ |x - hA.eigenvalues k|)
    (hIm : ∀ y ∈ Set.Icc η₀ 10, ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ)) :
    |smoothEigCount A η x - (eigCount A hA x : ℝ)| ≤
      4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) := by
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hℓ hℓ_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have him_le (y : ℝ) (hy : y ∈ Set.Icc η₀ 10) :
      ∑ k : Fin N, y / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) ≤ 2 * (N : ℝ) := by
    have hz : (⟨x, y⟩ : ℂ) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simpa using (lt_of_lt_of_le hη₀ hy.1).ne')
    have hsum : ∑ k : Fin N, y / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) =
        ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im := by
      rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (im_inv_ofReal_sub_mk (hA.eigenvalues k) x y).symm
    exact hsum ▸ hIm y hy
  have hcnt_sum : (eigCount A hA x : ℝ) =
      ∑ k : Fin N, if hA.eigenvalues k ≤ x then (1 : ℝ) else 0 := by
    rw [eigCount_eq_card_eigenvalues A hA x, Finset.sum_boole]
  have hrew_diff : (1 / Real.pi) * ∑ k : Fin N, (Real.arctan ((x - hA.eigenvalues k) / η) -
        Real.arctan ((-4 - hA.eigenvalues k) / η)) -
      ∑ k : Fin N, (if hA.eigenvalues k ≤ x then (1 : ℝ) else 0) =
      (1 / Real.pi) * ∑ k : Fin N,
        ((Real.arctan ((x - hA.eigenvalues k) / η) -
            (if hA.eigenvalues k ≤ x then Real.pi / 2 else -(Real.pi / 2))) -
          (Real.arctan ((-4 - hA.eigenvalues k) / η) + Real.pi / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> field_simp [hpi.ne'] <;> ring
  rw [smoothEigCount_eq_sum_arctan A hA hη x, hcnt_sum, hrew_diff,
    abs_mul, abs_of_pos (one_div_pos.mpr hpi), one_div_mul_eq_div]
  have hterm_le (k : Fin N) :
      |(Real.arctan ((x - hA.eigenvalues k) / η) -
          (if hA.eigenvalues k ≤ x then Real.pi / 2 else -(Real.pi / 2))) -
        (Real.arctan ((-4 - hA.eigenvalues k) / η) + Real.pi / 2)| ≤
      η / |x - hA.eigenvalues k| + η := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hd_pos : 0 < |x - hA.eigenvalues k| := lt_of_lt_of_le hℓ (hsep k)
      split_ifs with hle
      · have hx_pos : 0 < x - hA.eigenvalues k := by
          rwa [abs_of_nonneg (by linarith)] at hd_pos
        have h1 := Real.arctan_inv_of_pos (div_pos hx_pos hη)
        have hat := Real.arctan_lt_pi_div_two ((x - hA.eigenvalues k) / η)
        rw [abs_sub_comm, abs_of_nonneg (by linarith), ← h1, inv_div, abs_of_nonneg hx_pos.le]
        exact (Real.arctan_lt_self (div_pos hη hx_pos)).le
      · have hpos : 0 < (hA.eigenvalues k - x) / η := div_pos (by linarith) hη
        have h1 := Real.arctan_inv_of_pos hpos
        have hneg_at : Real.arctan ((x - hA.eigenvalues k) / η) =
            -Real.arctan ((hA.eigenvalues k - x) / η) := by
          rw [show (x - hA.eigenvalues k) / η = -((hA.eigenvalues k - x) / η) by ring,
            Real.arctan_neg]
        have hnn : 0 ≤ Real.arctan (η / (hA.eigenvalues k - x)) :=
          Real.arctan_nonneg.mpr (div_nonneg hη.le (by linarith))
        rw [sub_neg_eq_add, hneg_at, show -Real.arctan ((hA.eigenvalues k - x) / η) + Real.pi / 2 =
            Real.arctan (((hA.eigenvalues k - x) / η)⁻¹) by linarith, inv_div,
          abs_of_nonneg hnn, abs_of_neg (by linarith), neg_sub]
        exact (Real.arctan_lt_self (div_pos hη (by linarith))).le
    · have h4 : 1 ≤ hA.eigenvalues k + 4 := by linarith [(abs_le.mp (hspec k)).1]
      have h1 := Real.arctan_inv_of_pos (div_pos (by linarith : 0 < hA.eigenvalues k + 4) hη)
      have hneg_at : Real.arctan ((-4 - hA.eigenvalues k) / η) =
          -Real.arctan ((hA.eigenvalues k + 4) / η) := by
        rw [show (-4 - hA.eigenvalues k) / η = -((hA.eigenvalues k + 4) / η) by ring,
          Real.arctan_neg]
      have hnn : 0 ≤ Real.arctan (η / (hA.eigenvalues k + 4)) :=
        Real.arctan_nonneg.mpr (div_nonneg hη.le (by linarith))
      rw [hneg_at, show -Real.arctan ((hA.eigenvalues k + 4) / η) + Real.pi / 2 =
          Real.arctan (((hA.eigenvalues k + 4) / η)⁻¹) by linarith, inv_div,
        abs_of_nonneg hnn]
      exact (Real.arctan_lt_self (div_pos hη (by linarith))).le.trans (div_le_self hη.le h4)
  have hsum_abs : |∑ k : Fin N,
        ((Real.arctan ((x - hA.eigenvalues k) / η) -
            (if hA.eigenvalues k ≤ x then Real.pi / 2 else -(Real.pi / 2))) -
          (Real.arctan ((-4 - hA.eigenvalues k) / η) + Real.pi / 2))| ≤
      (N : ℝ) * η + η * ∑ k : Fin N, 1 / |x - hA.eigenvalues k| := by
    calc _ ≤ ∑ k : Fin N, (η / |x - hA.eigenvalues k| + η) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_le k)
      _ = (N : ℝ) * η + η * ∑ k : Fin N, 1 / |x - hA.eigenvalues k| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.mul_sum]; ring_nf
  have hrec_each (k : Fin N) :
      1 / |x - hA.eigenvalues k| ≤
        (2 * η₀ / ℓ) * (η₀ / ((x - hA.eigenvalues k) ^ 2 + η₀ ^ 2)) +
          5 * ∫ y in η₀..10, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) := by
    set d := |x - hA.eigenvalues k|
    have hd_sq : (x - hA.eigenvalues k) ^ 2 = d ^ 2 := (sq_abs _).symm
    rw [hd_sq]
    have hnn_int : 0 ≤ 5 * ∫ y in η₀..10, 1 / (d ^ 2 + y ^ 2) :=
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
    have hnn_near : 0 ≤ (2 * η₀ / ℓ) * (η₀ / (d ^ 2 + η₀ ^ 2)) := by positivity
    by_cases hd : d < η₀
    · have h1 : 1 / d ≤ (2 * η₀ / ℓ) * (η₀ / (d ^ 2 + η₀ ^ 2)) := by
        have hden : d ^ 2 + η₀ ^ 2 ≤ 2 * η₀ ^ 2 := by
          nlinarith [abs_nonneg (x - hA.eigenvalues k)]
        have h2 : 1 / (2 * η₀) ≤ η₀ / (d ^ 2 + η₀ ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        calc 1 / d ≤ 1 / ℓ := one_div_le_one_div_of_le hℓ (hsep k)
          _ = (2 * η₀ / ℓ) * (1 / (2 * η₀)) := by field_simp [hη₀.ne', hℓ.ne']
          _ ≤ (2 * η₀ / ℓ) * (η₀ / (d ^ 2 + η₀ ^ 2)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · push Not at hd
      have hd_hi : d ≤ 5 := by
        dsimp only [d]; exact (abs_sub _ _).trans (by linarith [hspec k])
      linarith [inv_le_five_mul_integral_inv_sq_add hη₀ hd hd_hi]
  have hsum_rec : ∑ k : Fin N, 1 / |x - hA.eigenvalues k| ≤
      4 * (N : ℝ) * η₀ / ℓ + 10 * (N : ℝ) * Real.log (10 / η₀) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hrec_each k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hnear : (2 * η₀ / ℓ) * ∑ k : Fin N, η₀ / ((x - hA.eigenvalues k) ^ 2 + η₀ ^ 2) ≤
        4 * (N : ℝ) * η₀ / ℓ := by
      have h2 := him_le η₀ ⟨le_rfl, by linarith⟩
      calc _ ≤ (2 * η₀ / ℓ) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (N : ℝ) * η₀ / ℓ := by ring
    have hc_k (k : Fin N) : ContinuousOn (fun y : ℝ ↦ 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2))
        (Set.Icc η₀ 10) :=
      continuousOn_const.div (continuousOn_const.add (continuous_id.pow 2).continuousOn)
        fun y hy ↦ by have : 0 < y := lt_of_lt_of_le hη₀ hy.1; positivity
    have hfar : 5 * ∑ k : Fin N, ∫ y in η₀..10, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) ≤
        10 * (N : ℝ) * Real.log (10 / η₀) := by
      rw [← intervalIntegral.integral_finsetSum fun k _ ↦
        ((hc_k k).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable]
      have hg_int : IntervalIntegrable (fun y : ℝ ↦ (2 * (N : ℝ)) * y⁻¹) volume η₀ 10 :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact (lt_of_lt_of_le hη₀ hy.1).ne')).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun y : ℝ ↦ (2 * (N : ℝ)) * y⁻¹) (by linarith : η₀ ≤ 10)
        ((continuousOn_finsetSum _ fun k _ ↦ hc_k k).mono
          (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable hg_int
        fun y hy ↦ by
          have hy_pos : 0 < y := lt_of_lt_of_le hη₀ hy.1
          have h2 := him_le y hy
          have hrew : ∑ k : Fin N, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) =
              y⁻¹ * ∑ k : Fin N, y / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hy_pos.ne']
          rw [hrew, mul_comm (2 * (N : ℝ))]
          exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hy_pos.le)
      have hint_inv : ∫ y in η₀..10, (2 * (N : ℝ)) * y⁻¹ =
          2 * (N : ℝ) * Real.log (10 / η₀) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hη₀ (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left (hmono.trans_eq hint_inv) (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_rec hη.le
  have hNη_le : (N : ℝ) * η ≤ (N : ℝ) * η₀ * (η / ℓ) := by
    have h1 : (1 : ℝ) ≤ η₀ / ℓ := (one_le_div hℓ).mpr hℓ_le
    calc (N : ℝ) * η = (N : ℝ) * η * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * η * (η₀ / ℓ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (N : ℝ) * η₀ * (η / ℓ) := by ring
  have hlog_nn : 0 ≤ Real.log (10 / η₀) :=
    Real.log_nonneg ((one_le_div hη₀).mpr (by linarith))
  have hnum : |∑ k : Fin N,
        ((Real.arctan ((x - hA.eigenvalues k) / η) -
            (if hA.eigenvalues k ≤ x then Real.pi / 2 else -(Real.pi / 2))) -
          (Real.arctan ((-4 - hA.eigenvalues k) / η) + Real.pi / 2))| ≤
      Real.pi * (4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀)) := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have htot : (N : ℝ) * η + η * (4 * (N : ℝ) * η₀ / ℓ + 10 * (N : ℝ) * Real.log (10 / η₀)) ≤
        5 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) := by
      have heq : η * (4 * (N : ℝ) * η₀ / ℓ + 10 * (N : ℝ) * Real.log (10 / η₀)) =
          4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) := by ring
      linarith
    have hnn1 : 0 ≤ (N : ℝ) * η₀ * (η / ℓ) := by positivity
    have hnn2 : 0 ≤ (N : ℝ) * η * Real.log (10 / η₀) := by positivity
    nlinarith
  exact (div_le_iff₀ hpi).mpr (by linarith)

/-- Entrywise bulk resolvent bound at scale `η ≤ η₀`: if `Im G(x + i y)_{uu} ≤ 2` for all
`y ∈ [η₀, 10]` and all eigenvalues lie in `[-3, 3]`, then
`‖(A - (x + i η) • 1)⁻¹ u v‖ ≤ 4 (η₀ / η) + 10 log (10 / η₀)`. -/
theorem norm_resolvent_apply_le_of_diag_im_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) {η η₀ x : ℝ}
    (hη : 0 < η) (hη_le : η ≤ η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (hx : |x| ≤ 2) (hspec : ∀ k : Fin N, |hA.eigenvalues k| ≤ 3)
    (hIm : ∀ u : Fin N, ∀ y ∈ Set.Icc η₀ 10, ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹ u u).im ≤ 2)
    (u v : Fin N) :
    ‖(A - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ 4 * (η₀ / η) + 10 * Real.log (10 / η₀) := by
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hη hη_le
  set U : Matrix (Fin N) (Fin N) ℂ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hdiag_im (w : Fin N) (y : ℝ) (hy : 0 < y) :
      ∑ k : Fin N, ‖U w k‖ ^ 2 * (y / ((x - hA.eigenvalues k) ^ 2 + y ^ 2)) =
        ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹ w w).im := by
    have hz : (⟨x, y⟩ : ℂ) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simpa using hy.ne')
    rw [hA.inv_sub_smul_one_apply hz w w, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : U w k * (RCLike.ofReal (hA.eigenvalues k) - (⟨x, y⟩ : ℂ))⁻¹ * star (U w k) =
        ((‖U w k‖ ^ 2 : ℝ) : ℂ) * (RCLike.ofReal (hA.eigenvalues k) - (⟨x, y⟩ : ℂ))⁻¹ := by
      rw [mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.im_ofReal_mul, im_inv_ofReal_sub_mk]
  have hsum_w (w : Fin N) :
      ∑ k : Fin N, ‖U w k‖ ^ 2 * ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖ ≤
        4 * (η₀ / η) + 10 * Real.log (10 / η₀) := by
    have hpt (k : Fin N) :
        ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖ ≤
          (2 * η₀ / η) * (η₀ / ((x - hA.eigenvalues k) ^ 2 + η₀ ^ 2)) +
            5 * ∫ y in η₀..10, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2) := by
      set d := |x - hA.eigenvalues k|
      have hnorm : ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖ =
          (Real.sqrt (d ^ 2 + η ^ 2))⁻¹ := by
        rw [norm_inv]; congr 1
        have hsub : (RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ)) =
            ⟨hA.eigenvalues k - x, -η⟩ := by apply Complex.ext <;> simp
        rw [hsub, Complex.norm_def, Complex.normSq_apply]; dsimp only
        congr 1; rw [show (hA.eigenvalues k - x) * (hA.eigenvalues k - x) + -η * -η =
          (x - hA.eigenvalues k) ^ 2 + η ^ 2 by ring, sq_abs]
      rw [hnorm, show (x - hA.eigenvalues k) ^ 2 = d ^ 2 from (sq_abs _).symm]
      have hnn_int : 0 ≤ 5 * ∫ y in η₀..10, 1 / (d ^ 2 + y ^ 2) :=
        mul_nonneg (by norm_num)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
      have hnn_near : 0 ≤ (2 * η₀ / η) * (η₀ / (d ^ 2 + η₀ ^ 2)) := by positivity
      by_cases hd : d < η₀
      · have h1 : (Real.sqrt (d ^ 2 + η ^ 2))⁻¹ ≤ η⁻¹ := by
          refine inv_anti₀ hη ?_
          calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
            _ ≤ Real.sqrt (d ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        have h2 : 1 / (2 * η₀) ≤ η₀ / (d ^ 2 + η₀ ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (x - hA.eigenvalues k)]
        have h3 : η⁻¹ ≤ (2 * η₀ / η) * (η₀ / (d ^ 2 + η₀ ^ 2)) := by
          calc η⁻¹ = (2 * η₀ / η) * (1 / (2 * η₀)) := by field_simp [hη₀.ne', hη.ne']
            _ ≤ (2 * η₀ / η) * (η₀ / (d ^ 2 + η₀ ^ 2)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      · push Not at hd
        have hd_pos : 0 < d := lt_of_lt_of_le hη₀ hd
        have hd_hi : d ≤ 5 := (abs_sub _ _).trans (by linarith [hspec k])
        have h1 : (Real.sqrt (d ^ 2 + η ^ 2))⁻¹ ≤ 1 / d := by
          rw [one_div]; refine inv_anti₀ hd_pos ?_
          calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_pos.le).symm
            _ ≤ Real.sqrt (d ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        linarith [inv_le_five_mul_integral_inv_sq_add hη₀ hd hd_hi]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hpt k) (sq_nonneg ‖U w k‖)
    simp_rw [mul_add, ← mul_assoc] at h1
    rw [Finset.sum_add_distrib] at h1
    have hnear : ∑ k : Fin N, ‖U w k‖ ^ 2 * (2 * η₀ / η) *
        (η₀ / ((x - hA.eigenvalues k) ^ 2 + η₀ ^ 2)) ≤ 4 * (η₀ / η) := by
      have hrew : ∑ k : Fin N, ‖U w k‖ ^ 2 * (2 * η₀ / η) *
          (η₀ / ((x - hA.eigenvalues k) ^ 2 + η₀ ^ 2)) =
          (2 * η₀ / η) * ((A - (⟨x, η₀⟩ : ℂ) • 1)⁻¹ w w).im := by
        rw [← hdiag_im w η₀ hη₀, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew]
      have hbd := mul_le_mul_of_nonneg_left (hIm w η₀ ⟨le_rfl, by linarith⟩)
        (by positivity : 0 ≤ 2 * η₀ / η)
      linarith [show (2 * η₀ / η) * 2 = 4 * (η₀ / η) by ring]
    have hc_k (k : Fin N) : ContinuousOn
        (fun y : ℝ ↦ ‖U w k‖ ^ 2 * (1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2))) (Set.Icc η₀ 10) :=
      continuousOn_const.mul (continuousOn_const.div
        (continuousOn_const.add (continuous_id.pow 2).continuousOn)
        fun y hy ↦ by have : 0 < y := lt_of_lt_of_le hη₀ hy.1; positivity)
    have hfar : ∑ k : Fin N, ‖U w k‖ ^ 2 * 5 *
        (∫ y in η₀..10, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2)) ≤
        10 * Real.log (10 / η₀) := by
      have hrew : ∑ k : Fin N, ‖U w k‖ ^ 2 * 5 *
          (∫ y in η₀..10, 1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2)) =
          5 * ∫ y in η₀..10,
            ∑ k : Fin N, ‖U w k‖ ^ 2 * (1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2)) := by
        rw [intervalIntegral.integral_finsetSum fun k _ ↦
          ((hc_k k).mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
      rw [hrew]
      have hg_int : IntervalIntegrable (fun y : ℝ ↦ (2 : ℝ) * y⁻¹) volume η₀ 10 :=
        (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact (lt_of_lt_of_le hη₀ hy.1).ne')).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (μ := volume)
        (g := fun y : ℝ ↦ (2 : ℝ) * y⁻¹) (by linarith : η₀ ≤ 10)
        ((continuousOn_finsetSum _ fun k _ ↦ hc_k k).mono
          (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable hg_int
        fun y hy ↦ by
          have hy_pos : 0 < y := lt_of_lt_of_le hη₀ hy.1
          have h2 : ∑ k : Fin N, ‖U w k‖ ^ 2 * (1 / ((x - hA.eigenvalues k) ^ 2 + y ^ 2)) =
              y⁻¹ * ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹ w w).im := by
            rw [← hdiag_im w y hy_pos, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by field_simp [hy_pos.ne']
          rw [h2, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (hIm w y hy) (inv_nonneg.mpr hy_pos.le)
      have hint_inv : ∫ y in η₀..10, (2 : ℝ) * y⁻¹ = 2 * Real.log (10 / η₀) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hη₀ (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left (hmono.trans_eq hint_inv) (by norm_num : (0 : ℝ) ≤ 5)]
    linarith
  have hz : (⟨x, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa using hη.ne')
  rw [hA.inv_sub_smul_one_apply hz u v]
  calc ‖∑ k : Fin N, U u k * (RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹ * star (U v k)‖
      ≤ ∑ k : Fin N,
          ‖U u k * (RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹ * star (U v k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin N, ((1 / 2) * (‖U u k‖ ^ 2 + ‖U v k‖ ^ 2)) *
          ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖U u k‖ - ‖U v k‖)])
          (norm_nonneg _)
    _ = (1 / 2) * (∑ k : Fin N, ‖U u k‖ ^ 2 *
            ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖) +
          (1 / 2) * (∑ k : Fin N, ‖U v k‖ ^ 2 *
            ‖(RCLike.ofReal (hA.eigenvalues k) - (⟨x, η⟩ : ℂ))⁻¹‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 4 * (η₀ / η) + 10 * Real.log (10 / η₀) := by linarith [hsum_w u, hsum_w v]

/-- Far-left anchor resolvent bound: if every eigenvalue lies in `[-3, 3]` and `0 < η`,
every entry of `(A - (-4 + i η) • 1)⁻¹` has norm at most `1`. -/
theorem norm_resolvent_neg_four_le_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) {η : ℝ} (hη : 0 < η) (hspec : ∀ k : Fin N, |hA.eigenvalues k| ≤ 3)
    (u v : Fin N) :
    ‖(A - (⟨-4, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  refine (Matrix.norm_apply_le_l2_opNorm _ u v).trans ?_
  have hz : (⟨-4, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa using hη.ne')
  rw [hA.l2_opNorm_inv_sub_smul_one hz, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k; rw [norm_inv]
  have h1 : (1 : ℝ) ≤ ‖(hA.eigenvalues k : ℂ) - (⟨-4, η⟩ : ℂ)‖ := by
    have hre : 1 ≤ |((hA.eigenvalues k : ℂ) - (⟨-4, η⟩ : ℂ)).re| := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_of_nonneg (by linarith [(abs_le.mp (hspec k)).1])]
      linarith [(abs_le.mp (hspec k)).1]
    exact hre.trans (Complex.abs_re_le_norm _)
  exact inv_le_one_of_one_le₀ h1

end SmoothCounting

/-! ### Section 3: Smooth gap observable `smoothGapTuple` and approximation error -/

section SmoothGapObservable

/-- Compactly supported smooth bump centered at `0` with inner radius `r / 2 + 1 / 4` and outer
radius `r / 2 + 3 / 4`. -/
def gapCountBump (r : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨(r : ℝ) / 2 + 1 / 4, (r : ℝ) / 2 + 3 / 4, by positivity, by linarith⟩

/-- Shifted smooth cutoff `χ_{i, r}(u)` equal to `1` on `[i + 3/4, i + r + 5/4]` and `0` outside
`(i + 1/4, i + r + 7/4)`. -/
def gapCountCutoff (i r : ℕ) (u : ℝ) : ℝ :=
  gapCountBump r (u - ((i : ℝ) + 1 + (r : ℝ) / 2))

/-- `gapCountCutoff i r` is `C^∞` on `ℝ`. -/
theorem contDiff_gapCountCutoff (i r : ℕ) : ContDiff ℝ ∞ (gapCountCutoff i r) :=
  (gapCountBump r).contDiff.comp (contDiff_id.sub contDiff_const)

/-- `gapCountCutoff i r u ∈ [0, 1]` for all `u : ℝ`. -/
theorem gapCountCutoff_mem_Icc (i r : ℕ) (u : ℝ) :
    0 ≤ gapCountCutoff i r u ∧ gapCountCutoff i r u ≤ 1 :=
  ⟨(gapCountBump r).nonneg, (gapCountBump r).le_one⟩

/-- If `|u - (n : ℝ)| < 1/4` for `n : ℕ`, then `gapCountCutoff i r u` equals the exact indicator
`1_{i + 1 ≤ n ≤ i + r + 1}`. -/
theorem gapCountCutoff_eq_indicator_of_abs_sub_lt {i r n : ℕ} {u : ℝ}
    (h : |u - (n : ℝ)| < 1 / 4) :
    gapCountCutoff i r u = if i + 1 ≤ n ∧ n ≤ i + r + 1 then 1 else 0 := by
  unfold gapCountCutoff
  set c : ℝ := (i : ℝ) + 1 + (r : ℝ) / 2
  split_ifs with hmem
  · refine (gapCountBump r).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hlo : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmem.1
    have hhi : (n : ℝ) ≤ (i : ℝ) + (r : ℝ) + 1 := by exact_mod_cast hmem.2
    have habs_n : |(n : ℝ) - c| ≤ (r : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [c]; linarith,
      by dsimp only [c]; linarith⟩
    have htri : |u - c| ≤ |u - (n : ℝ)| + |(n : ℝ) - c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (u - (n : ℝ)) ((n : ℝ) - c)
    change |u - c| ≤ (r : ℝ) / 2 + 1 / 4; linarith
  · have hnot : u - c ∉ Function.support (gapCountBump r) := by
      rw [(gapCountBump r).support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
      change (r : ℝ) / 2 + 3 / 4 ≤ |u - c|
      have htri : |(n : ℝ) - c| ≤ |u - c| + |u - (n : ℝ)| := by
        have := abs_add_le (u - c) ((n : ℝ) - u)
        rw [abs_sub_comm (n : ℝ) u] at this
        simpa only [show (u - c) + ((n : ℝ) - u) = (n : ℝ) - c by ring] using this
      have hn_out : (r : ℝ) / 2 + 1 ≤ |(n : ℝ) - c| := by
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        rcases lt_or_ge n (i + 1) with hlt | hge
        · have : (n : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hlt
          rw [abs_of_nonpos (by dsimp only [c]; linarith)]; dsimp only [c]; linarith
        · have hgt : i + r + 1 < n := by omega
          have : (i : ℝ) + (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by dsimp only [c]; linarith)]; dsimp only [c]; linarith
      linarith
    exact Function.notMem_support.mp hnot

/-- Uniform bound on all derivatives `≤ k` of `gapCountCutoff i r` over all `i : ℕ`, `r < m`,
and `u : ℝ`. -/
theorem exists_bound_iteratedFDeriv_gapCountCutoff (m k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (i : ℕ) (r : Fin m) (j : ℕ), j ≤ k → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ j (gapCountCutoff i r.val) x‖ ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, le_rfl, fun _ r ↦ Fin.elim0 r⟩
  have hsingle (r : Fin m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ k, ∀ v : ℝ,
      ‖iteratedFDeriv ℝ j (gapCountBump r.val) v‖ ≤ C :=
    (gapCountBump r.val).hasCompactSupport.exists_bound_iteratedFDeriv
      (gapCountBump r.val).contDiff k
  choose Cr hCr using hsingle
  refine ⟨max 1 (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ Cr), le_max_left _ _, ?_⟩
  intro i r j hj x
  set ctr : ℝ := (i : ℝ) + 1 + (r.val : ℝ) / 2
  have heq : gapCountCutoff i r.val = fun y ↦ gapCountBump r.val (y - ctr) := by
    funext y; rfl
  rw [heq, iteratedFDeriv_comp_sub]
  exact ((hCr r).2 j hj (x - ctr)).trans
    ((Finset.le_sup' Cr (Finset.mem_univ r)).trans (le_max_right _ _))

/-- Smooth resolvent approximation of `bulkGapTuple A hA i m` on `[a, b]` at resolution `η`:
coordinate `r` is `N · ρ_sc(γ_i) · ∫_a^b gapCountCutoff i r (smoothEigCount A η x) dx`. -/
@[expose] def smoothGapTuple {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) (m : ℕ)
    (a b η : ℝ) : Fin m → ℝ :=
  fun r ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
    ∫ x in a..b, gapCountCutoff i.val r.val (smoothEigCount A η x)

/-- Deterministic approximation error between `bulkGapTuple` and `smoothGapTuple`: whenever
`[a, b] ⊆ [-2, 2]` contains `[λ_i, λ_{i+m}]`, all eigenvalues lie in `[-3, 3]`,
`Im Tr G(x + i y) ≤ 2 N` on `[a, b] × [η₀, 10]`, and the counting error budget is `< 1/4`,
we have `‖bulkGapTuple - smoothGapTuple‖ ≤ 8 N^2 · max η₀ (b - a + 2 ℓ) · ℓ`. -/
theorem norm_bulkGapTuple_sub_smoothGapTuple_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (i : Fin N) (m : ℕ)
    (hm_lt : i.val + m < N) {a b η ℓ η₀ : ℝ}
    (hab : a ≤ b) (ha2 : |a| ≤ 2) (hb2 : |b| ≤ 2)
    (ha_le : a ≤ eigAsc A hA i) (hb_ge : eigAsc A hA ⟨i.val + m, hm_lt⟩ ≤ b)
    (hη : 0 < η) (hℓ : 0 < ℓ) (hℓ_le : ℓ ≤ η₀) (hη₀_le : η₀ ≤ 1 / 2)
    (hspec : ∀ k : Fin N, |hA.eigenvalues k| ≤ 3)
    (hIm : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc η₀ 10,
      ((A - (⟨x, y⟩ : ℂ) • 1)⁻¹.trace).im ≤ 2 * (N : ℝ))
    (herr : 4 * (N : ℝ) * η₀ * (η / ℓ) + 10 * (N : ℝ) * η * Real.log (10 / η₀) < 1 / 4) :
    ‖bulkGapTuple A hA i m - smoothGapTuple A i m a b η‖ ≤
      8 * (N : ℝ) ^ 2 * max η₀ (b - a + 2 * ℓ) * ℓ := by
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hℓ hℓ_le
  set y₀ : ℝ := max η₀ (b - a + 2 * ℓ)
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le hη₀ (le_max_left _ _)
  have hy₀_mem : y₀ ∈ Set.Icc η₀ 10 := by
    refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
    have ha_lo := (abs_le.mp ha2).1
    have hb_hi := (abs_le.mp hb2).2
    linarith
  set x₀ : ℝ := (a + b) / 2
  have hx₀_mem : x₀ ∈ Set.Icc a b :=
    ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  set Sab : Finset (Fin N) :=
    Finset.univ.filter fun k : Fin N ↦ a - ℓ ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ b + ℓ
  -- Bound the number of eigenvalues in `[a - ℓ, b + ℓ]` using `Im Tr G(x₀ + i y₀) ≤ 2 N`.
  have hSab_card : (Sab.card : ℝ) ≤ 4 * (N : ℝ) * y₀ := by
    have hz : (⟨x₀, y₀⟩ : ℂ) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by simpa using hy₀_pos.ne')
    have htr : ((A - (⟨x₀, y₀⟩ : ℂ) • 1)⁻¹.trace).im =
        ∑ k : Fin N, y₀ / ((x₀ - hA.eigenvalues k) ^ 2 + y₀ ^ 2) := by
      rw [hA.trace_inv_sub_smul_one hz, Complex.im_sum]
      exact Finset.sum_congr rfl fun k _ ↦ im_inv_ofReal_sub_mk (hA.eigenvalues k) x₀ y₀
    have hsum_ge : (Sab.card : ℝ) * (1 / (2 * y₀)) ≤
        ∑ k : Fin N, y₀ / ((x₀ - hA.eigenvalues k) ^ 2 + y₀ ^ 2) := by
      calc (Sab.card : ℝ) * (1 / (2 * y₀))
          = ∑ _k ∈ Sab, (1 / (2 * y₀)) := by simp
        _ ≤ ∑ k ∈ Sab, y₀ / ((x₀ - hA.eigenvalues k) ^ 2 + y₀ ^ 2) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Sab, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hdist1 : |x₀ - hA.eigenvalues k| ≤ (b - a) / 2 + ℓ :=
              abs_le.mpr ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
            have hdist : |x₀ - hA.eigenvalues k| ≤ y₀ :=
              hdist1.trans
                ((by linarith : (b - a) / 2 + ℓ ≤ b - a + 2 * ℓ).trans (le_max_right _ _))
            have hsq : (x₀ - hA.eigenvalues k) ^ 2 ≤ y₀ ^ 2 := by
              rw [← sq_abs (x₀ - hA.eigenvalues k)]
              exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ ≤ ∑ k : Fin N, y₀ / ((x₀ - hA.eigenvalues k) ^ 2 + y₀ ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ by positivity
    have him := hIm x₀ hx₀_mem y₀ hy₀_mem
    rw [htr] at him
    have hle : (Sab.card : ℝ) * (1 / (2 * y₀)) ≤ 2 * (N : ℝ) := hsum_ge.trans him
    have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 2 * y₀)
    have hsimp : (Sab.card : ℝ) * (1 / (2 * y₀)) * (2 * y₀) = (Sab.card : ℝ) := by
      field_simp [hy₀_pos.ne']
    linarith
  set Bad : Set ℝ := ⋃ k ∈ Sab, Set.Icc (hA.eigenvalues k - ℓ) (hA.eigenvalues k + ℓ)
  have hBad_meas : MeasurableSet Bad :=
    Finset.measurableSet_biUnion Sab fun _ _ ↦ measurableSet_Icc
  have hBad_vol : volume Bad ≤ ENNReal.ofReal (8 * (N : ℝ) * y₀ * ℓ) := by
    calc volume Bad
        ≤ ∑ k ∈ Sab, volume (Set.Icc (hA.eigenvalues k - ℓ) (hA.eigenvalues k + ℓ)) :=
          measure_biUnion_finset_le Sab _
      _ = ∑ _k ∈ Sab, ENNReal.ofReal (2 * ℓ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = (Sab.card : ENNReal) * ENNReal.ofReal (2 * ℓ) := by simp
      _ = ENNReal.ofReal ((Sab.card : ℝ) * (2 * ℓ)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (8 * (N : ℝ) * y₀ * ℓ) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  have hBad_real : volume.real (Bad ∩ Set.Ioc a b) ≤ 8 * (N : ℝ) * y₀ * ℓ := by
    have hle : volume (Bad ∩ Set.Ioc a b) ≤ ENNReal.ofReal (8 * (N : ℝ) * y₀ * ℓ) :=
      (measure_mono Set.inter_subset_left).trans hBad_vol
    have hfin : ENNReal.ofReal (8 * (N : ℝ) * y₀ * ℓ) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc volume.real (Bad ∩ Set.Ioc a b)
        = (volume (Bad ∩ Set.Ioc a b)).toReal := rfl
      _ ≤ (ENNReal.ofReal (8 * (N : ℝ) * y₀ * ℓ)).toReal :=
          ENNReal.toReal_mono hfin hle
      _ = 8 * (N : ℝ) * y₀ * ℓ := ENNReal.toReal_ofReal (by positivity)
  have hsmooth_cont : Continuous (smoothEigCount A η) := by
    have heq : smoothEigCount A η = fun x ↦ (1 / Real.pi) * ∑ k : Fin N,
        (Real.arctan ((x - hA.eigenvalues k) / η) -
          Real.arctan ((-4 - hA.eigenvalues k) / η)) :=
      funext (smoothEigCount_eq_sum_arctan A hA hη)
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      (Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const η)).sub
        continuous_const)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  have hr_lt : i.val + (r.val + 1) < N := by omega
  set j : Fin N := ⟨i.val + (r.val + 1), hr_lt⟩
  have hij : i ≤ j := Fin.mk_le_mk.mpr (by omega)
  have hj_le : eigAsc A hA j ≤ b :=
    (monotone_eigAsc A hA (Fin.mk_le_mk.mpr (show i.val + (r.val + 1) ≤ i.val + m by omega))).trans
      hb_ge
  set S : Set ℝ := {x : ℝ | i.val + 1 ≤ eigCount A hA x ∧ eigCount A hA x ≤ j.val}
  have hS_eq : S = Set.Ico (eigAsc A hA i) (eigAsc A hA j) :=
    setOf_eigCount_between_eq_Ico A hA i j
  have hS_meas : MeasurableSet S := hS_eq ▸ measurableSet_Ico
  have hI1 : IntegrableOn (Set.indicator S (fun _ ↦ (1 : ℝ))) (Set.Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS_meas
  have hI2 : IntegrableOn (fun x ↦ gapCountCutoff i.val r.val (smoothEigCount A η x))
      (Set.Ioc a b) volume :=
    (((contDiff_gapCountCutoff i.val r.val).continuous.comp
      hsmooth_cont).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hdiff_r : (bulkGapTuple A hA i m - smoothGapTuple A i m a b η) r =
      (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        ∫ x in Set.Ioc a b,
          (Set.indicator S (fun _ ↦ (1 : ℝ)) x -
            gapCountCutoff i.val r.val (smoothEigCount A η x)) := by
    simp only [Pi.sub_apply, bulkGapTuple, smoothGapTuple, hr_lt, ↓reduceDIte]
    rw [← mul_sub, eigAsc_sub_eq_integral_indicator A hA hij ha_le hj_le,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      ← integral_sub hI1 hI2]
  rw [hdiff_r, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (stdSemicircleDensity_nonneg _))]
  have hρ_le : stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 :=
    (stdSemicircleDensity_le_inv_pi _).trans
      (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
  have hint_le : |∫ x in Set.Ioc a b,
      (Set.indicator S (fun _ ↦ (1 : ℝ)) x -
        gapCountCutoff i.val r.val (smoothEigCount A η x))| ≤ 8 * (N : ℝ) * y₀ * ℓ := by
    have hIBad : IntegrableOn (Set.indicator Bad (fun _ ↦ (1 : ℝ))) (Set.Ioc a b) volume :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hBad_meas
    calc |∫ x in Set.Ioc a b,
            (Set.indicator S (fun _ ↦ (1 : ℝ)) x -
              gapCountCutoff i.val r.val (smoothEigCount A η x))|
        ≤ ∫ x in Set.Ioc a b,
            ‖Set.indicator S (fun _ ↦ (1 : ℝ)) x -
              gapCountCutoff i.val r.val (smoothEigCount A η x)‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun x ↦ Set.indicator S (fun _ ↦ (1 : ℝ)) x -
              gapCountCutoff i.val r.val (smoothEigCount A η x))
      _ ≤ ∫ x in Set.Ioc a b, Set.indicator Bad (fun _ ↦ (1 : ℝ)) x := by
          refine setIntegral_mono_on (hI1.sub hI2).norm hIBad measurableSet_Ioc fun x hx ↦ ?_
          have hx_icc : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hx
          rw [Real.norm_eq_abs]
          by_cases hxBad : x ∈ Bad
          · rw [Set.indicator_of_mem hxBad]
            have hcut := gapCountCutoff_mem_Icc i.val r.val (smoothEigCount A η x)
            have hind : 0 ≤ Set.indicator S (fun _ ↦ (1 : ℝ)) x ∧
                Set.indicator S (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
              by_cases hs : x ∈ S <;> simp [hs]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · rw [Set.indicator_of_notMem hxBad]
            have hx2 : |x| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp ha2).1, hx_icc.1],
              by linarith [(abs_le.mp hb2).2, hx_icc.2]⟩
            have hsep : ∀ k : Fin N, ℓ ≤ |x - hA.eigenvalues k| := fun k ↦ by
              by_cases hk : k ∈ Sab
              · have hnot : x ∉ Set.Icc (hA.eigenvalues k - ℓ) (hA.eigenvalues k + ℓ) :=
                  fun hmem ↦ hxBad (Set.mem_biUnion hk hmem)
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
                rcases hnot with h1 | h2
                · rw [abs_of_neg (by linarith)]; linarith
                · rw [abs_of_pos (by linarith)]; linarith
              · simp only [Sab, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_and_or, not_le] at hk
                rcases hk with h1 | h2
                · rw [abs_of_pos (by linarith [hx_icc.1])]; linarith [hx_icc.1]
                · rw [abs_of_neg (by linarith [hx_icc.2])]; linarith [hx_icc.2]
            have hcnt := (abs_smoothEigCount_sub_eigCount_le A hA hη hℓ hℓ_le hη₀_le hx2 hspec
              hsep (hIm x hx_icc)).trans_lt herr
            have heq := gapCountCutoff_eq_indicator_of_abs_sub_lt (i := i.val) (r := r.val) hcnt
            have hind_eq : Set.indicator S (fun _ ↦ (1 : ℝ)) x =
                if i.val + 1 ≤ eigCount A hA x ∧ eigCount A hA x ≤ i.val + r.val + 1
                then 1 else 0 := by
              by_cases hs : i.val + 1 ≤ eigCount A hA x ∧ eigCount A hA x ≤ i.val + r.val + 1
              · have hxs : x ∈ S := by simpa [S, j, add_assoc] using hs
                rw [Set.indicator_of_mem hxs]; simp [hs]
              · have hxs : x ∉ S := fun h ↦ hs (by simpa [S, j, add_assoc] using h)
                rw [Set.indicator_of_notMem hxs]
                exact (ite_eq_right_iff.mpr fun h ↦ (hs h).elim).symm
            rw [heq, hind_eq, sub_self, abs_zero]
      _ = volume.real (Bad ∩ Set.Ioc a b) := by
          rw [integral_indicator hBad_meas, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Measure.restrict_apply hBad_meas]; rfl
      _ ≤ 8 * (N : ℝ) * y₀ * ℓ := hBad_real
  calc (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        |∫ x in Set.Ioc a b, (Set.indicator S (fun _ ↦ (1 : ℝ)) x -
          gapCountCutoff i.val r.val (smoothEigCount A η x))|
      ≤ (N : ℝ) * 1 * (8 * (N : ℝ) * y₀ * ℓ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg N)) hint_le (abs_nonneg _)
          (by positivity)
    _ = 8 * (N : ℝ) ^ 2 * y₀ * ℓ := by ring

end SmoothGapObservable

/-! ### Section 4: Rank-2 trace/Woodbury bounds and `O ∘ smoothGapTuple` derivatives -/

section Rank2Derivatives

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_add_real_smul {N : ℕ} {A V : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hV : V.IsHermitian) (s : ℝ) : (A + s • V).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hV.eq]
  simp

private def matrixTraceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.trace
      map_add' := fun _ _ ↦ Matrix.trace_add _ _
      map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }

private lemma matrixTraceCLM_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    matrixTraceCLM N M = M.trace := rfl

private def matrixMulRightCLM {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * V
      map_add' := fun A B ↦ Matrix.add_mul A B V
      map_smul' := fun r M ↦ by simp }

private lemma matrixMulRightCLM_apply {N : ℕ} (V M : Matrix (Fin N) (Fin N) ℂ) :
    matrixMulRightCLM V M = M * V := rfl

/-- `R * hermitianDir p` vanishes outside columns `{p.1, p.2}` and has entrywise norm at most `M`
whenever every entry of `R` has norm at most `M`. -/
private lemma mul_hermitianDir_apply_bounds {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N × Fin N) {M : ℝ} (hM : 0 ≤ M) (hR : ∀ u v : Fin N, ‖R u v‖ ≤ M) :
    (∀ u v : Fin N, v ≠ p.1 → v ≠ p.2 → (R * hermitianDir p) u v = 0) ∧
      (∀ u v : Fin N, ‖(R * hermitianDir p) u v‖ ≤ M) := by
  constructor
  · intro u v hv1 hv2
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [hermitianDir_apply_eq_zero_of_ne p (fun h ↦ hv2 (congrArg Prod.snd h))
      (fun h ↦ hv1 (congrArg Prod.snd h)), mul_zero]
  · intro u v
    rw [Matrix.mul_apply]
    let w0 : Fin N := if v = p.1 then p.2 else p.1
    have hsum : ∑ w : Fin N, R u w * hermitianDir p w v = R u w0 * hermitianDir p w0 v := by
      refine Finset.sum_eq_single w0 (fun w _ hne ↦ ?_) (by simp)
      have h1 : (w, v) ≠ p := fun h ↦ by
        rcases eq_or_ne v p.1 with hv | hv
        · have hp : p.1 = p.2 := hv.symm.trans (congrArg Prod.snd h)
          have hw : w = p.1 := congrArg Prod.fst h
          exact hne (by simp only [w0, hv, ↓reduceIte, hw, hp])
        · exact hne (by simp only [w0, hv, ↓reduceIte]; exact congrArg Prod.fst h)
      have h2 : (w, v) ≠ p.swap := fun h ↦ by
        have hv : v = p.1 := congrArg Prod.snd h
        have hw : w = p.2 := congrArg Prod.fst h
        exact hne (by simp only [w0, hv, ↓reduceIte, hw])
      rw [hermitianDir_apply_eq_zero_of_ne p h1 h2, mul_zero]
    rw [hsum, norm_mul]
    calc ‖R u w0‖ * ‖hermitianDir p w0 v‖ ≤ M * 1 :=
          mul_le_mul (hR u w0) (norm_hermitianDir_apply_le_one p w0 v) (norm_nonneg _) hM
      _ = M := mul_one M

/-- Rank-2 trace norm bound: if every entry of `R` has norm `≤ M` (`0 ≤ M`), then for every
`k ≥ 1`, `‖((R * hermitianDir p) ^ k).trace‖ ≤ (2 * M) ^ k`. -/
theorem norm_resolvent_mul_hermitianDir_pow_trace_le {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (p : Fin N × Fin N) {M : ℝ} (hM : 0 ≤ M) (hR : ∀ u v : Fin N, ‖R u v‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖((R * hermitianDir p) ^ k).trace‖ ≤ (2 * M) ^ k := by
  have hbase := mul_hermitianDir_apply_bounds R p hM hR
  have hpow : ∀ n : ℕ,
      (∀ u v : Fin N, v ≠ p.1 → v ≠ p.2 → ((R * hermitianDir p) ^ (n + 1)) u v = 0) ∧
        (∀ u v : Fin N, ‖((R * hermitianDir p) ^ (n + 1)) u v‖ ≤ 2 ^ n * M ^ (n + 1)) := by
    intro n; induction n with
    | zero => simpa only [zero_add, pow_zero, one_mul, pow_one] using hbase
    | succ n ih =>
      constructor
      · intro u v hv1 hv2
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun w _ ↦ by rw [hbase.1 w v hv1 hv2, mul_zero]
      · intro u v
        rw [pow_succ, Matrix.mul_apply]
        set S : Finset (Fin N) := {p.1, p.2}
        have hsum : ∑ w : Fin N, ((R * hermitianDir p) ^ (n + 1)) u w *
              (R * hermitianDir p) w v =
            ∑ w ∈ S, ((R * hermitianDir p) ^ (n + 1)) u w * (R * hermitianDir p) w v := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun w _ hw ↦ ?_).symm
          have hw1 : w ≠ p.1 := fun h ↦ hw (by simp [S, h])
          have hw2 : w ≠ p.2 := fun h ↦ hw (by simp [S, h])
          rw [ih.1 u w hw1 hw2, zero_mul]
        rw [hsum]
        have hcard : (S.card : ℝ) ≤ 2 := by
          exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
        calc ‖∑ w ∈ S, ((R * hermitianDir p) ^ (n + 1)) u w * (R * hermitianDir p) w v‖
            ≤ ∑ w ∈ S, ‖((R * hermitianDir p) ^ (n + 1)) u w * (R * hermitianDir p) w v‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _w ∈ S, (2 ^ n * M ^ (n + 1)) * M := Finset.sum_le_sum fun w _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (ih.2 u w) (hbase.2 w v) (norm_nonneg _) (by positivity)
          _ = (S.card : ℝ) * ((2 ^ n * M ^ (n + 1)) * M) := by simp
          _ ≤ 2 * ((2 ^ n * M ^ (n + 1)) * M) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 ^ (n + 1) * M ^ (n + 2) := by ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Matrix.trace, Matrix.diag_apply]
  set S : Finset (Fin N) := {p.1, p.2}
  have hsum : ∑ u : Fin N, ((R * hermitianDir p) ^ (n + 1)) u u =
      ∑ u ∈ S, ((R * hermitianDir p) ^ (n + 1)) u u := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_).symm
    exact (hpow n).1 u u (fun h ↦ hu (by simp [S, h])) (fun h ↦ hu (by simp [S, h]))
  rw [hsum]
  have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
  calc ‖∑ u ∈ S, ((R * hermitianDir p) ^ (n + 1)) u u‖
      ≤ ∑ u ∈ S, ‖((R * hermitianDir p) ^ (n + 1)) u u‖ := norm_sum_le _ _
    _ ≤ ∑ _u ∈ S, 2 ^ n * M ^ (n + 1) := Finset.sum_le_sum fun u _ ↦ (hpow n).2 u u
    _ = (S.card : ℝ) * (2 ^ n * M ^ (n + 1)) := by simp
    _ ≤ 2 * (2 ^ n * M ^ (n + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * M) ^ (n + 1) := by rw [mul_pow]; ring

/-- Rank-2 Woodbury entrywise transfer: if `‖(A - z • 1)⁻¹ u v‖ ≤ M` for all `u, v` and
`4 |s| M ≤ 1`, then `‖(A + s • hermitianDir p - z • 1)⁻¹ u v‖ ≤ 2 M` for all `u, v`. -/
theorem norm_perturbedResolvent_apply_le_of_woodbury {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (p : Fin N × Fin N)
    {z : ℂ} (hz : z.im ≠ 0) {M s : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ u v : Fin N, ‖(A - z • 1)⁻¹ u v‖ ≤ M) (hs : 4 * |s| * M ≤ 1)
    (u v : Fin N) :
    ‖(A + s • hermitianDir p - z • 1)⁻¹ u v‖ ≤ 2 * M := by
  set R0 : Matrix (Fin N) (Fin N) ℂ := (A - z • 1)⁻¹
  set Rs : Matrix (Fin N) (Fin N) ℂ := (A + s • hermitianDir p - z • 1)⁻¹
  set V : Matrix (Fin N) (Fin N) ℂ := hermitianDir p
  have hAs : (A + s • V).IsHermitian :=
    isHermitian_add_real_smul hA (isHermitian_hermitianDir p) s
  have hU0 : IsUnit (A - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hUs : IsUnit (A + s • V - z • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hAs.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hres : Rs = R0 - (s : ℂ) • ((R0 * V) * Rs) := by
    have hmul0 : R0 * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hU0
    have hmuls : (A + s • V - z • 1) * Rs = 1 := Matrix.mul_nonsing_inv _ hUs
    have hdiff : (A + s • V - z • 1) - (A - z • 1) = (s : ℂ) • V := by
      ext a b; simp [Complex.real_smul]
    have hid : R0 - Rs = (s : ℂ) • ((R0 * V) * Rs) := by
      calc R0 - Rs = R0 * ((A + s • V - z • 1) * Rs) - (R0 * (A - z • 1)) * Rs := by
            rw [hmuls, hmul0, mul_one, one_mul]
        _ = (R0 * (A + s • V - z • 1) - R0 * (A - z • 1)) * Rs := by
            rw [← Matrix.mul_assoc R0, ← Matrix.sub_mul]
        _ = R0 * ((A + s • V - z • 1) - (A - z • 1)) * Rs := by rw [← Matrix.mul_sub]
        _ = R0 * ((s : ℂ) • V) * Rs := by rw [hdiff]
        _ = (s : ℂ) • ((R0 * V) * Rs) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    exact eq_sub_of_add_eq (by rw [add_comm, ← hid, sub_add_cancel])
  have hRV := mul_hermitianDir_apply_bounds R0 p hM h0
  set Kv : ℝ := max ‖Rs p.1 v‖ ‖Rs p.2 v‖
  have hKv_nn : 0 ≤ Kv := le_trans (norm_nonneg _) (le_max_left _ _)
  have hstep (w : Fin N) : ‖Rs w v‖ ≤ M + (1 / 2) * Kv := by
    have hent : Rs w v = R0 w v - (s : ℂ) * ((R0 * V) * Rs) w v := by
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun hres w) v
    set S : Finset (Fin N) := {p.1, p.2}
    have hsum : ((R0 * V) * Rs) w v = ∑ q ∈ S, (R0 * V) w q * Rs q v := by
      rw [Matrix.mul_apply]
      refine (Finset.sum_subset (Finset.subset_univ S) fun q _ hq ↦ ?_).symm
      rw [hRV.1 w q (fun h ↦ hq (by simp [S, h])) (fun h ↦ hq (by simp [S, h])), zero_mul]
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
    have hterm : ‖((R0 * V) * Rs) w v‖ ≤ 2 * M * Kv := by
      rw [hsum]
      calc ‖∑ q ∈ S, (R0 * V) w q * Rs q v‖
          ≤ ∑ q ∈ S, ‖(R0 * V) w q * Rs q v‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ S, M * Kv := Finset.sum_le_sum fun q hq ↦ by
            rw [norm_mul]
            have hRq : ‖Rs q v‖ ≤ Kv := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl
              · exact le_max_left _ _
              · exact le_max_right _ _
            exact mul_le_mul (hRV.2 w q) hRq (norm_nonneg _) hM
        _ = (S.card : ℝ) * (M * Kv) := by simp
        _ ≤ 2 * (M * Kv) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * M * Kv := by ring
    calc ‖Rs w v‖ = ‖R0 w v - (s : ℂ) * ((R0 * V) * Rs) w v‖ := by rw [hent]
      _ ≤ ‖R0 w v‖ + ‖(s : ℂ) * ((R0 * V) * Rs) w v‖ := norm_sub_le _ _
      _ ≤ M + |s| * (2 * M * Kv) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (h0 w v) (mul_le_mul_of_nonneg_left hterm (abs_nonneg s))
      _ ≤ M + (1 / 2) * Kv := by nlinarith
  have hKv_le : Kv ≤ 2 * M := by linarith [max_le (hstep p.1) (hstep p.2)]
  exact (hstep u).trans (by linarith)

/-- Partial derivative in the first argument preserves joint `C^∞` regularity. -/
private lemma contDiff_deriv_fst {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry fun s x ↦ deriv (fun y ↦ f y x) s) := by
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q ((1 : ℝ), (0 : ℝ))) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) q ((1 : ℝ), (0 : ℝ))) =
      Function.uncurry fun s x ↦ deriv (fun y ↦ f y x) s := by
    funext ⟨s, x⟩
    have hd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (s, x)) (s, x) :=
      (hf.differentiable (by simp) (s, x)).hasFDerivAt
    have hpath : HasDerivAt (fun y : ℝ ↦ (y, x)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact (hd.comp_hasDerivAt s hpath).deriv.symm
  exact heq ▸ h1

/-- Differentiation under the interval integral for jointly `C^∞` integrands. -/
private lemma deriv_intervalIntegral_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a b s : ℝ) :
    deriv (fun y ↦ ∫ x in a..b, f y x) s = ∫ x in a..b, deriv (fun y ↦ f y x) s := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Set.uIcc a b) :=
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := s) (u := Set.univ) Filter.univ_mem hF
  have hderiv : deriv (fun y ↦ ∫ x in a..b, f y x) s =
      (∫ x in a..b, fderiv ℝ (fun y ↦ f y x) s) (1 : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv, hfd.fderiv]
  rw [hderiv]
  have hcomp : (fun x : ℝ ↦ fderiv ℝ (fun y ↦ f y x) s) =
      fun x ↦ (fderiv ℝ (Function.uncurry f) (s, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    funext x
    have hd := (hf.differentiable (by simp) (s, x)).hasFDerivAt
    have hpath : HasFDerivAt (fun y : ℝ ↦ (y, x)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
      (hasFDerivAt_id s).prodMk (hasFDerivAt_const x s)
    exact (hd.comp s hpath).fderiv
  have hc : Continuous (fun x : ℝ ↦ fderiv ℝ (fun y ↦ f y x) s) := by
    rw [hcomp]
    have hc0 : Continuous (fun x : ℝ ↦ fderiv ℝ (Function.uncurry f) (s, x)) :=
      ((hf.fderiv_right (m := ∞) (by simp)).continuous).comp
        (continuous_const.prodMk continuous_id)
    exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp hc0
  change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (∫ x in a..b, fderiv ℝ (fun y ↦ f y x) s) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hc.intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun x _ ↦ rfl

/-- Iterated differentiation under the interval integral for jointly `C^∞` integrands. -/
private lemma iteratedDeriv_intervalIntegral_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a b : ℝ) :
    ∀ (k : ℕ) (s : ℝ),
      iteratedDeriv k (fun y ↦ ∫ x in a..b, f y x) s =
        ∫ x in a..b, iteratedDeriv k (fun y ↦ f y x) s
  | 0, s => by simp
  | k + 1, s => by
    rw [iteratedDeriv_succ']
    have hfun : deriv (fun y ↦ ∫ x in a..b, f y x) =
        fun y ↦ ∫ x in a..b, deriv (fun z ↦ f z x) y :=
      funext fun y ↦ deriv_intervalIntegral_of_contDiff hf a b y
    rw [hfun, iteratedDeriv_intervalIntegral_of_contDiff (contDiff_deriv_fst hf) a b k s]
    simp_rw [← iteratedDeriv_succ']

/-- Joint `C^∞` smoothness of `(s, x) ↦ (A + s • V - (x + i η) • 1)⁻¹` for `η > 0`. -/
private lemma contDiff_perturbedResolvent_joint {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (A + q.1 • V - (⟨q.2, η⟩ : ℂ) • 1)⁻¹) := by
  rw [contDiff_iff_contDiffAt]; rintro ⟨s0, x0⟩
  have hz : RCLike.im (⟨x0, η⟩ : ℂ) ≠ 0 := by simpa using hη.ne'
  obtain ⟨unit0, hunit0⟩ :=
    (isHermitian_add_real_smul hA hV s0).isUnit_sub_smul_one_of_im_ne_zero (z := ⟨x0, η⟩) hz
  have hlin : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ A + q.1 • V - (⟨q.2, η⟩ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
      (s0, x0) := by
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ A + q.1 • V) :=
      contDiff_const.add (contDiff_fst.smul contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (⟨q.2, η⟩ : ℂ)) := by
      have heq : (fun q : ℝ × ℝ ↦ (⟨q.2, η⟩ : ℂ)) =
          fun q ↦ (Complex.ofRealCLM q.2) + (⟨0, η⟩ : ℂ) := by
        funext q; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.comp contDiff_snd).add contDiff_const
    exact (h1.sub (h2.smul contDiff_const)).contDiffAt
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (A + s0 • V - (⟨x0, η⟩ : ℂ) • 1) :=
    hunit0 ▸ contDiffAt_ringInverse ℝ unit0
  have heq : (Ring.inverse ∘ fun q : ℝ × ℝ ↦ A + q.1 • V - (⟨q.2, η⟩ : ℂ) • 1) =
      fun q : ℝ × ℝ ↦ (A + q.1 • V - (⟨q.2, η⟩ : ℂ) • 1)⁻¹ := by
    funext q; simp only [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
  exact heq ▸ hinv.comp (s0, x0) hlin

/-- Joint `C^∞` smoothness of `(s, x) ↦ smoothEigCount (A + s • V) η x` for `η > 0`. -/
theorem contDiff_smoothEigCount_perturbed_joint {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ smoothEigCount (A + q.1 • V) η q.2) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ ((A + q.1 • V - (⟨q.2, η⟩ : ℂ) • 1)⁻¹.trace).im
  have hg : ContDiff ℝ ∞ g :=
    (Complex.imCLM.comp (matrixTraceCLM N)).contDiff.comp
      (contDiff_perturbedResolvent_joint A V hA hV hη)
  have hrew : (fun q : ℝ × ℝ ↦ smoothEigCount (A + q.1 • V) η q.2) =
      fun q : ℝ × ℝ ↦ (1 / Real.pi) * ((q.2 + 4) *
        ∫ τ in (0 : ℝ)..1, g (q.1, -4 + τ * (q.2 + 4))) := by
    funext ⟨s, x⟩; unfold smoothEigCount; congr 1
    have h1 := intervalIntegral.smul_integral_comp_mul_right
      (f := fun y ↦ g (s, -4 + y)) (a := (0 : ℝ)) (b := (1 : ℝ)) (x + 4)
    have h2 := intervalIntegral.integral_comp_add_left (f := fun y ↦ g (s, y))
      (a := (0 : ℝ) * (x + 4)) (b := (1 : ℝ) * (x + 4)) (-4 : ℝ)
    simp only [smul_eq_mul, zero_mul, one_mul] at h1 h2
    rw [h1, h2]; congr 1 <;> ring
  rw [hrew]
  have hcomp : ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ ↦ g (r.1.1, -4 + r.2 * (r.1.2 + 4))) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).add contDiff_const))))
  exact contDiff_const.mul ((contDiff_snd.add contDiff_const).mul hcomp.parametric_intervalIntegral)

/-- Exact first derivative of `s ↦ smoothEigCount (A + s • V) η x` via FTC:
`(d/ds) smoothEigCount (A + s • V) η x = (1 / π) Im (Tr (R(s, -4) V) - Tr (R(s, x) V))`. -/
theorem deriv_smoothEigCount_perturbed {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    {η : ℝ} (hη : 0 < η) (x s : ℝ) :
    deriv (fun y ↦ smoothEigCount (A + y • V) η x) s =
      (1 / Real.pi) *
        ((((A + s • V - (⟨-4, η⟩ : ℂ) • 1)⁻¹ * V).trace) -
          (((A + s • V - (⟨x, η⟩ : ℂ) • 1)⁻¹ * V).trace)).im := by
  let g : ℝ → ℝ → ℝ := fun y w ↦ ((A + y • V - (⟨w, η⟩ : ℂ) • 1)⁻¹.trace).im
  have hg_cd : ContDiff ℝ ∞ (Function.uncurry g) :=
    (Complex.imCLM.comp (matrixTraceCLM N)).contDiff.comp
      (contDiff_perturbedResolvent_joint A V hA hV hη)
  have hfun : (fun y ↦ smoothEigCount (A + y • V) η x) =
      fun y ↦ (1 / Real.pi) * ∫ w in (-4 : ℝ)..x, g y w := funext fun _ ↦ rfl
  rw [hfun, deriv_const_mul_field, deriv_intervalIntegral_of_contDiff hg_cd (-4) x s]
  congr 1
  set As : Matrix (Fin N) (Fin N) ℂ := A + s • V
  have hAs : As.IsHermitian := isHermitian_add_real_smul hA hV s
  have hneg1 : (-1 : Matrix (Fin N) (Fin N) ℂ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_one]
  let L : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
    (-Complex.imCLM).comp ((matrixTraceCLM N).comp (matrixMulRightCLM V))
  set F : ℝ → ℝ := fun w ↦ -(((As - (⟨w, η⟩ : ℂ) • 1)⁻¹ * V).trace).im
  have hF_deriv (w : ℝ) : HasDerivAt F (deriv (fun y ↦ g y w) s) w := by
    have hzw : (⟨w, η⟩ : ℂ).im ≠ 0 := by simpa using hη.ne'
    have hd_s : HasDerivAt (fun y ↦ g y w)
        (-(((As - (⟨w, η⟩ : ℂ) • 1)⁻¹ * V * (As - (⟨w, η⟩ : ℂ) • 1)⁻¹).trace).im) s := by
      have hdR := Matrix.hasDerivAt_perturbedResolvent hA hV hzw s
      have hdTr := (Complex.imCLM.comp (matrixTraceCLM N)).hasFDerivAt.comp_hasDerivAt s hdR
      refine (hdTr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, matrixTraceCLM_apply,
          Complex.imCLM_apply, Matrix.perturbedResolvent_def, g]
      · simp only [ContinuousLinearMap.comp_apply, matrixTraceCLM_apply, Complex.imCLM_apply,
          Matrix.trace_neg, Complex.neg_im, Matrix.perturbedResolvent_def, As]
    rw [hd_s.deriv]
    have hz0 : (⟨0, η⟩ : ℂ).im ≠ 0 := by simpa using hη.ne'
    have hR_eq : ∀ w' : ℝ,
        Matrix.perturbedResolvent As (-1) ⟨0, η⟩ w' = (As - (⟨w', η⟩ : ℂ) • 1)⁻¹ := fun w' ↦ by
      rw [Matrix.perturbedResolvent_def]; congr 1
      ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
      constructor <;> ring
    have hdF0 := L.hasFDerivAt.comp_hasDerivAt w
      (Matrix.hasDerivAt_perturbedResolvent hAs hneg1 hz0 w)
    have hFeq : ∀ w' : ℝ, F w' = (L ∘ Matrix.perturbedResolvent As (-1) ⟨0, η⟩) w' := fun w' ↦ by
      simp only [Function.comp_apply, L, ContinuousLinearMap.comp_apply, neg_apply,
        matrixTraceCLM_apply, matrixMulRightCLM_apply, Complex.imCLM_apply, hR_eq w', F]
    have hdF1 : HasDerivAt F (L (-(Matrix.perturbedResolvent As (-1) ⟨0, η⟩ w * (-1) *
        Matrix.perturbedResolvent As (-1) ⟨0, η⟩ w))) w :=
      hdF0.congr_of_eventuallyEq (Filter.Eventually.of_forall hFeq)
    refine hdF1.congr_deriv ?_
    simp only [L, ContinuousLinearMap.comp_apply, neg_apply, matrixTraceCLM_apply,
      matrixMulRightCLM_apply, Complex.imCLM_apply, hR_eq w]
    set R := (As - (⟨w, η⟩ : ℂ) • 1)⁻¹
    have hsimp : -(R * (-1) * R) * V = R * R * V := by
      simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_neg]
    rw [hsimp, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  have hcont_d : Continuous (fun w ↦ deriv (fun y ↦ g y w) s) := by
    have hp : Continuous (fun w : ℝ ↦ (s, w)) := continuous_const.prodMk continuous_id
    have hc := (contDiff_deriv_fst hg_cd).continuous.comp hp
    have heq : ((Function.uncurry fun s' w' ↦ deriv (fun y ↦ g y w') s') ∘
        fun w : ℝ ↦ (s, w)) = fun w ↦ deriv (fun y ↦ g y w) s := by
      funext w; simp only [Function.comp_apply, Function.uncurry_apply_pair]
    exact heq ▸ hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ hF_deriv w)
    (hcont_d.intervalIntegrable (-4) x)]
  dsimp only [F, As]; rw [Complex.sub_im, neg_sub_neg]

/-- Helper derivative `(d/ds) ((R(s) * V) ^ (j + 1)) = -(j + 1) • ((R(s) * V) ^ (j + 2))`. -/
private lemma hasDerivAt_perturbedResolvent_mul_pow {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ (j : ℕ) (s : ℝ),
      HasDerivAt (fun y ↦ (Matrix.perturbedResolvent A V z y * V) ^ (j + 1))
        (-((j + 1 : ℂ) • ((Matrix.perturbedResolvent A V z s * V) ^ (j + 2)))) s
  | 0, s => by
    have hd := (Matrix.hasDerivAt_perturbedResolvent hA hV hz s).mul_const V
    simpa only [zero_add, pow_one, pow_two, Nat.cast_zero, one_smul, Matrix.neg_mul,
      Matrix.mul_assoc] using hd
  | j + 1, s => by
    let P := fun y ↦ Matrix.perturbedResolvent A V z y * V
    have h1 := hasDerivAt_perturbedResolvent_mul_pow A V hA hV hz j s
    have h2 := hasDerivAt_perturbedResolvent_mul_pow A V hA hV hz 0 s
    simp only [zero_add, Nat.cast_zero, one_smul] at h2
    have hprod := HasDerivAt.fun_mul h1 h2
    have hfn : (fun y ↦ P y ^ (j + 1) * P y ^ 1) = fun y ↦ P y ^ (j + 2) := by
      funext y; rw [pow_one, ← pow_succ]
    rw [hfn] at hprod
    refine hprod.congr_deriv ?_
    have ha : (-((j + 1 : ℂ) • P s ^ (j + 2))) * P s ^ 1 =
        -((j + 1 : ℂ) • P s ^ (j + 3)) := by
      rw [pow_one, Matrix.neg_mul, Matrix.smul_mul, ← pow_succ]
    have hb : P s ^ (j + 1) * (-(P s ^ 2)) = -((1 : ℂ) • P s ^ (j + 3)) := by
      rw [one_smul, Matrix.mul_neg, ← pow_add, show j + 1 + 2 = j + 3 by omega]
    change (-((j + 1 : ℂ) • P s ^ (j + 2))) * P s ^ 1 + P s ^ (j + 1) * (-(P s ^ 2)) =
      -((↑(j + 1) + 1 : ℂ) • P s ^ (j + 3))
    rw [ha, hb, ← neg_add, ← add_smul]; norm_cast

/-- Exact `k`-th derivative formula (`k = j + 1 ≥ 1`) for `s ↦ smoothEigCount (A + s • V) η x`. -/
theorem iteratedDeriv_smoothEigCount_perturbed {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    {η : ℝ} (hη : 0 < η) (x : ℝ) :
    ∀ (j : ℕ) (s : ℝ),
      iteratedDeriv (j + 1) (fun y ↦ smoothEigCount (A + y • V) η x) s =
        (1 / Real.pi) * (-1 : ℝ) ^ j * (j.factorial : ℝ) *
          ((((A + s • V - (⟨-4, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 1)).trace -
            (((A + s • V - (⟨x, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 1)).trace).im
  | 0, s => by
    simpa only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, pow_one,
      iteratedDeriv_one] using deriv_smoothEigCount_perturbed A V hA hV hη x s
  | j + 1, s => by
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv (j + 1) (fun y ↦ smoothEigCount (A + y • V) η x) =
        fun y ↦ ((1 / Real.pi) * (-1 : ℝ) ^ j * (j.factorial : ℝ)) *
          ((((Matrix.perturbedResolvent A V ⟨-4, η⟩ y * V) ^ (j + 1)).trace -
            ((Matrix.perturbedResolvent A V ⟨x, η⟩ y * V) ^ (j + 1)).trace).im) := by
      funext y
      simp only [iteratedDeriv_smoothEigCount_perturbed A V hA hV hη x j y,
        Matrix.perturbedResolvent_def]
    rw [hfn, deriv_const_mul_field]
    have hz4 : (⟨-4, η⟩ : ℂ).im ≠ 0 := by simpa using hη.ne'
    have hzx : (⟨x, η⟩ : ℂ).im ≠ 0 := by simpa using hη.ne'
    have hd4 := hasDerivAt_perturbedResolvent_mul_pow A V hA hV hz4 j s
    have hdx := hasDerivAt_perturbedResolvent_mul_pow A V hA hV hzx j s
    have hd0 := (Complex.imCLM.comp (matrixTraceCLM N)).hasFDerivAt.comp_hasDerivAt s (hd4.sub hdx)
    have hd : HasDerivAt
        (fun y ↦ (((Matrix.perturbedResolvent A V ⟨-4, η⟩ y * V) ^ (j + 1)).trace -
          ((Matrix.perturbedResolvent A V ⟨x, η⟩ y * V) ^ (j + 1)).trace).im)
        (-(((j + 1 : ℕ) : ℝ)) *
          ((((A + s • V - (⟨-4, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace -
            (((A + s • V - (⟨x, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace).im) s := by
      refine (hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply,
          matrixTraceCLM_apply, Complex.imCLM_apply, Matrix.trace_sub]
      · simp only [ContinuousLinearMap.comp_apply, matrixTraceCLM_apply, Complex.imCLM_apply,
          Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, Matrix.perturbedResolvent_def,
          smul_eq_mul]
        have h1 : -((↑j + 1 : ℂ) * (((A + s • V - (⟨-4, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace) -
            -((↑j + 1 : ℂ) * (((A + s • V - (⟨x, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace) =
            -((((j + 1 : ℕ) : ℝ) : ℂ) *
              ((((A + s • V - (⟨-4, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace -
                (((A + s • V - (⟨x, η⟩ : ℂ) • 1)⁻¹ * V) ^ (j + 2)).trace)) := by push_cast; ring
        rw [h1, Complex.neg_im, Complex.im_ofReal_mul, neg_mul]
    rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

/-- Smoothness of the perturbed smooth gap tuple `s ↦ smoothGapTuple (A + s • V) i m a b η`. -/
theorem contDiff_smoothGapTuple_perturbed {N : ℕ}
    (A V : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    (i : Fin N) (m : ℕ) {a b η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ smoothGapTuple (A + s • V) i m a b η) := by
  rw [contDiff_pi]; intro r; unfold smoothGapTuple
  exact contDiff_const.mul
    (((contDiff_gapCountCutoff i.val r.val).comp
      (contDiff_smoothEigCount_perturbed_joint A V hA hV hη)).parametric_intervalIntegral)

end Rank2Derivatives

section SmoothGapDerivBounds

/-- Helper bound on `|iteratedDeriv j (y ↦ gapCountCutoff i r (smoothEigCount (A + y • V) η x)) s|`
for `V = hermitianDir p`. -/
private lemma abs_iteratedDeriv_gapCountCutoff_smoothEigCount_le {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (p : Fin N × Fin N)
    {η M Cχ s x : ℝ} (hη : 0 < η) (hM_nn : 0 ≤ M)
    (hRx : ∀ u v : Fin N, ‖(A + s • hermitianDir p - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M)
    (hR4 : ∀ u v : Fin N, ‖(A + s • hermitianDir p - (⟨-4, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M)
    {i r j n : ℕ} (hjn : j ≤ n)
    (hCχ : ∀ q ≤ j, ∀ v : ℝ, ‖iteratedFDeriv ℝ q (gapCountCutoff i r) v‖ ≤ Cχ) :
    |iteratedDeriv j (fun y ↦ gapCountCutoff i r (smoothEigCount (A + y • hermitianDir p) η x)) s| ≤
      (j.factorial : ℝ) * Cχ * (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j := by
  have hcnt_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ smoothEigCount (A + y • hermitianDir p) η x) := by
    have hp : ContDiff ℝ ∞ (fun y : ℝ ↦ (y, x)) := contDiff_id.prodMk contDiff_const
    have hc := (contDiff_smoothEigCount_perturbed_joint A (hermitianDir p) hA
      (isHermitian_hermitianDir p) hη).comp hp
    have heq : ((fun q : ℝ × ℝ ↦ smoothEigCount (A + q.1 • hermitianDir p) η q.2) ∘
        fun y : ℝ ↦ (y, x)) = fun y : ℝ ↦ smoothEigCount (A + y • hermitianDir p) η x := by
      funext y; simp only [Function.comp_apply]
    exact heq ▸ hc
  have hcnt_bd : ∀ q : ℕ, 1 ≤ q → q ≤ j →
      ‖iteratedFDeriv ℝ q (fun y : ℝ ↦ smoothEigCount (A + y • hermitianDir p) η x) s‖ ≤
        (2 * ((max 1 n : ℕ) : ℝ) * M) ^ q := by
    intro q hq1 hqj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq1
    rw [iteratedDeriv_smoothEigCount_perturbed A (hermitianDir p) hA
      (isHermitian_hermitianDir p) hη x d s]
    have htr4 := norm_resolvent_mul_hermitianDir_pow_trace_le
      (A + s • hermitianDir p - (⟨-4, η⟩ : ℂ) • 1)⁻¹ p hM_nn hR4 (Nat.succ_le_succ (Nat.zero_le d))
    have htrx := norm_resolvent_mul_hermitianDir_pow_trace_le
      (A + s • hermitianDir p - (⟨x, η⟩ : ℂ) • 1)⁻¹ p hM_nn hRx (Nat.succ_le_succ (Nat.zero_le d))
    set z4 : ℂ := (((A + s • hermitianDir p - (⟨-4, η⟩ : ℂ) • 1)⁻¹ *
      hermitianDir p) ^ (d + 1)).trace
    set zx : ℂ := (((A + s • hermitianDir p - (⟨x, η⟩ : ℂ) • 1)⁻¹ *
      hermitianDir p) ^ (d + 1)).trace
    have him_le : |(z4 - zx).im| ≤ 2 * (2 * M) ^ (d + 1) := by
      refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
      calc ‖z4‖ + ‖zx‖ ≤ (2 * M) ^ (d + 1) + (2 * M) ^ (d + 1) := add_le_add htr4 htrx
        _ = 2 * (2 * M) ^ (d + 1) := (two_mul _).symm
    have hfac_le : (d.factorial : ℝ) ≤ ((max 1 n : ℕ) : ℝ) ^ (d + 1) := by
      have h1 : d.factorial ≤ (max 1 n) ^ d :=
        (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left (by omega) d)
      exact_mod_cast h1.trans (Nat.pow_le_pow_right (le_max_left 1 n) (Nat.le_succ d))
    have hpi2 : (1 / Real.pi) * 2 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    calc |(1 / Real.pi) * (-1 : ℝ) ^ d * (d.factorial : ℝ) * (z4 - zx).im|
        = (1 / Real.pi) * (d.factorial : ℝ) * |(z4 - zx).im| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos),
            abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (1 / Real.pi) * (d.factorial : ℝ) * (2 * (2 * M) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left him_le (by positivity)
      _ = ((1 / Real.pi) * 2) * (d.factorial : ℝ) * (2 * M) ^ (d + 1) := by ring
      _ ≤ 1 * ((max 1 n : ℕ) : ℝ) ^ (d + 1) * (2 * M) ^ (d + 1) :=
          mul_le_mul (mul_le_mul hpi2 hfac_le (Nat.cast_nonneg _) zero_le_one) le_rfl
            (by positivity) (by positivity)
      _ = (2 * ((max 1 n : ℕ) : ℝ) * M) ^ (d + 1) := by rw [one_mul, ← mul_pow]; ring
  have hcomp := norm_iteratedFDeriv_comp_le (contDiff_gapCountCutoff i r) hcnt_cd
    (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞) s (fun q hq ↦ hCχ q hq _) hcnt_bd
  simpa only [Function.comp_def, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    using hcomp

/-- Uniform `k`-th derivative bound for `s ↦ O (smoothGapTuple (A + s • hermitianDir p) i m a b η)`:
for any `O ∈ C_c^∞(ℝ^m)` and order `n`, there exists `C(O, m, n) ≥ 0` independent of
`(N, A, i, p, a, b, η, M, s)` such that whenever the resolvent entries at `s` are bounded by
`M ≥ 1` on `[a, b]` and at `-4`, every `k ≤ n` satisfies
`|iteratedDeriv k (s ↦ O (smoothGapTuple ...)) s| ≤ C · (max 1 (N(b-a)) · M)^k`. -/
theorem exists_bound_iteratedDeriv_comp_smoothGapTuple (m n : ℕ)
    (O : (Fin m → ℝ) → ℝ) (hO_smooth : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian →
        ∀ (i : Fin N) (p : Fin N × Fin N) {a b η M s : ℝ},
        a ≤ b → 0 < η → 1 ≤ M →
        (∀ x ∈ Set.Icc a b, ∀ u v : Fin N,
          ‖(A + s • hermitianDir p - (⟨x, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M) →
        (∀ u v : Fin N, ‖(A + s • hermitianDir p - (⟨-4, η⟩ : ℂ) • 1)⁻¹ u v‖ ≤ M) →
        ∀ k ≤ n,
          |iteratedDeriv k (fun y ↦ O (smoothGapTuple (A + y • hermitianDir p) i m a b η)) s| ≤
            C * (max 1 ((N : ℝ) * (b - a)) * M) ^ k := by
  obtain ⟨CO, hCO_nn, hCO⟩ := hO_supp.exists_bound_iteratedFDeriv hO_smooth n
  obtain ⟨Cχ, hCχ_one, hCχ⟩ := exists_bound_iteratedFDeriv_gapCountCutoff m n
  set K : ℝ := 2 * ((max 1 n : ℕ) : ℝ) ^ 2 * Cχ
  have hK_one : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ ((max 1 n : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 n
    have h2 : (1 : ℝ) ≤ ((max 1 n : ℕ) : ℝ) ^ 2 := by nlinarith
    dsimp only [K]; nlinarith
  refine ⟨(n.factorial : ℝ) * CO * K ^ n, by positivity, ?_⟩
  intro N A hA i p a b η M s hab hη hM hR_ab hR_4 k hk
  have hM_nn : 0 ≤ M := by linarith
  set V : Matrix (Fin N) (Fin N) ℂ := hermitianDir p
  have hV : V.IsHermitian := isHermitian_hermitianDir p
  set L : ℝ := max 1 ((N : ℝ) * (b - a))
  have hL_one : 1 ≤ L := le_max_left _ _
  set D : ℝ := K * (L * M)
  have hD_nn : 0 ≤ D := by positivity
  have hgap_cd : ContDiff ℝ ∞ (fun y : ℝ ↦ smoothGapTuple (A + y • V) i m a b η) :=
    contDiff_smoothGapTuple_perturbed A V hA hV i m hη
  have hgap_bound : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ‖iteratedFDeriv ℝ j (fun y : ℝ ↦ smoothGapTuple (A + y • V) i m a b η) s‖ ≤ D ^ j := by
    intro j hj1 hjk
    have hjn : j ≤ n := hjk.trans hk
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, pi_norm_le_iff_of_nonneg (pow_nonneg hD_nn j)]
    intro r
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).iteratedDeriv_comp_left
        (hgap_cd.contDiffAt (x := s)) (i := j) (by exact_mod_cast le_top)
    have hcoord : iteratedDeriv j (fun y ↦ smoothGapTuple (A + y • V) i m a b η) s r =
        iteratedDeriv j (fun y ↦ smoothGapTuple (A + y • V) i m a b η r) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hproj.symm
    rw [hcoord, Real.norm_eq_abs]
    let f : ℝ → ℝ → ℝ := fun y x ↦ gapCountCutoff i.val r.val (smoothEigCount (A + y • V) η x)
    have hf_cd : ContDiff ℝ ∞ (Function.uncurry f) :=
      (contDiff_gapCountCutoff i.val r.val).comp
        (contDiff_smoothEigCount_perturbed_joint A V hA hV hη)
    have hsm_eq : (fun y : ℝ ↦ smoothGapTuple (A + y • V) i m a b η r) =
        fun y ↦ ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)) *
          ∫ x in a..b, f y x := funext fun _ ↦ rfl
    rw [hsm_eq, iteratedDeriv_const_mul_field,
      iteratedDeriv_intervalIntegral_of_contDiff hf_cd a b j s, abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (stdSemicircleDensity_nonneg _))]
    have hρ_le : stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 :=
      (stdSemicircleDensity_le_inv_pi _).trans
        (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
    have hint_le : |∫ x in a..b, iteratedDeriv j (fun y ↦ f y x) s| ≤
        (b - a) * ((j.factorial : ℝ) * Cχ * (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := (j.factorial : ℝ) * Cχ * (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j)
        (f := fun x ↦ iteratedDeriv j (fun y ↦ f y x) s)
        fun x hx ↦ by
          rw [Set.uIoc_of_le hab] at hx
          simpa only [Real.norm_eq_abs] using
            abs_iteratedDeriv_gapCountCutoff_smoothEigCount_le A hA p hη hM_nn
              (hR_ab x (Set.Ioc_subset_Icc_self hx)) hR_4 hjn
              (fun q hq ↦ hCχ i.val r q (hq.trans hjn))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm (b - a)] using h1
    have hjfac_le : (j.factorial : ℝ) ≤ ((max 1 n : ℕ) : ℝ) ^ j := by
      exact_mod_cast (Nat.factorial_le_pow j).trans
        (Nat.pow_le_pow_left (hjn.trans (le_max_right 1 n)) j)
    have hL_pow : (N : ℝ) * (b - a) ≤ L ^ j :=
      (le_max_right 1 ((N : ℝ) * (b - a))).trans (le_self_pow₀ hL_one (by omega))
    have hCχ_pow : Cχ ≤ Cχ ^ j := le_self_pow₀ hCχ_one (by omega)
    calc (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          |∫ x in a..b, iteratedDeriv j (fun y ↦ f y x) s|
        ≤ (N : ℝ) * 1 * ((b - a) * ((j.factorial : ℝ) * Cχ *
            (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg N)) hint_le
            (abs_nonneg _) (by positivity)
      _ = ((N : ℝ) * (b - a)) * (j.factorial : ℝ) * Cχ *
            (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j := by ring
      _ ≤ L ^ j * ((max 1 n : ℕ) : ℝ) ^ j * Cχ ^ j *
            (2 * ((max 1 n : ℕ) : ℝ) * M) ^ j := by gcongr
      _ = D ^ j := by dsimp only [D, K]; rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
  have hcompO := norm_iteratedFDeriv_comp_le hO_smooth hgap_cd
    (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ ∞) s
    (fun j hj ↦ hCO j (hj.trans hk) _) hgap_bound
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hcompO
  have hkfac : (k.factorial : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hk
  have hK_pow : K ^ k ≤ K ^ n := pow_le_pow_right₀ hK_one hk
  calc |iteratedDeriv k (fun y ↦ O (smoothGapTuple (A + y • V) i m a b η)) s|
      ≤ (k.factorial : ℝ) * CO * D ^ k := hcompO
    _ = (k.factorial : ℝ) * CO * K ^ k * (L * M) ^ k := by dsimp only [D]; rw [mul_pow]; ring
    _ ≤ (n.factorial : ℝ) * CO * K ^ n * (L * M) ^ k := by gcongr

end SmoothGapDerivBounds

end ProbabilityTheory

end


