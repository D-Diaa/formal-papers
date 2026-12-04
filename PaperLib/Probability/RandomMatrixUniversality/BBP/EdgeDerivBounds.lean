module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeCumulantExpansion
public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeResolventFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Higher-Order Edge Derivative Bounds

This module supplies the deterministic higher-order single-entry derivative estimates used by the
trigonometric Green function comparison proof of unspiked Tracy--Widom edge universality
(`EdgeGreenComparison`):

* Linearized resolvent off-diagonal row/column expansions
  `Matrix.linearizedResolvent_inr_inl_eq_sum` and `Matrix.linearizedResolvent_inl_inr_eq_sum`.
* Exact Faà di Bruno identities for `iteratedDeriv k (F ∘ Y)` (`k = 1, 2, 3, 4, 5`).
* Sharp local bounds on `Y⁽ᵏ⁾` (`k = 1, 2, 3, 4`) and `(bbpECutoff ∘ Y)⁽ᵏ⁾` (`k = 3, 4, 5`),
  including the explicit `k = 3` leading-term isolation for third-cumulant cancellation and
  universal global `k = 5` derivative bounds.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace Matrix

/-! ### Off-diagonal linearized resolvent identities -/

section OffDiagonalIdentities

variable {p n : ℕ}

/-- Exact off-diagonal identity `G_{μ i}(w) = ∑_j conj(X_{j μ}) G_{j i}(w)` from `(L G)_{μ i} = 0`.
-/
theorem linearizedResolvent_inr_inl_eq_sum (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ}
    (hw : w.im ≠ 0) (μ : Fin n) (i : Fin p) :
    linearizedResolvent X w (Sum.inr μ) (Sum.inl i) =
      ∑ j : Fin p, conj (X j μ) * linearizedResolvent X w (Sum.inl j) (Sum.inl i) := by
  have hm := congrFun (congrFun (linearizedMatrix_mul_linearizedResolvent X hw) (Sum.inr μ))
    (Sum.inl i)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_ne (by simp)] at hm
  have h1 : (∑ j : Fin p, linearizedMatrix X w (Sum.inr μ) (Sum.inl j) *
      linearizedResolvent X w (Sum.inl j) (Sum.inl i)) =
      ∑ j : Fin p, conj (X j μ) * linearizedResolvent X w (Sum.inl j) (Sum.inl i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
      Complex.star_def]
  have h2 : (∑ ν : Fin n, linearizedMatrix X w (Sum.inr μ) (Sum.inr ν) *
      linearizedResolvent X w (Sum.inr ν) (Sum.inl i)) =
      -linearizedResolvent X w (Sum.inr μ) (Sum.inl i) := by
    have hterm : ∀ ν : Fin n, linearizedMatrix X w (Sum.inr μ) (Sum.inr ν) *
        linearizedResolvent X w (Sum.inr ν) (Sum.inl i) =
        if ν = μ then -linearizedResolvent X w (Sum.inr ν) (Sum.inl i) else 0 := fun ν ↦ by
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
      by_cases h : μ = ν
      · rw [ite_eq_left h, ite_eq_left h.symm]; ring
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2] at hm
  exact eq_of_sub_eq_zero (by linear_combination -hm)

/-- Exact off-diagonal identity `G_{i μ}(w) = ∑_j G_{i j}(w) X_{j μ}` from `(G L)_{i μ} = 0`. -/
theorem linearizedResolvent_inl_inr_eq_sum (X : Matrix (Fin p) (Fin n) ℂ) {w : ℂ}
    (hw : w.im ≠ 0) (i : Fin p) (μ : Fin n) :
    linearizedResolvent X w (Sum.inl i) (Sum.inr μ) =
      ∑ j : Fin p, linearizedResolvent X w (Sum.inl i) (Sum.inl j) * X j μ := by
  have hm := congrFun (congrFun (linearizedResolvent_mul_linearizedMatrix X hw) (Sum.inl i))
    (Sum.inr μ)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply_ne (by simp)] at hm
  have h1 : (∑ j : Fin p, linearizedResolvent X w (Sum.inl i) (Sum.inl j) *
      linearizedMatrix X w (Sum.inl j) (Sum.inr μ)) =
      ∑ j : Fin p, linearizedResolvent X w (Sum.inl i) (Sum.inl j) * X j μ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [linearizedMatrix_def, Matrix.fromBlocks_apply₁₂]
  have h2 : (∑ ν : Fin n, linearizedResolvent X w (Sum.inl i) (Sum.inr ν) *
      linearizedMatrix X w (Sum.inr ν) (Sum.inr μ)) =
      -linearizedResolvent X w (Sum.inl i) (Sum.inr μ) := by
    have hterm : ∀ ν : Fin n, linearizedResolvent X w (Sum.inl i) (Sum.inr ν) *
        linearizedMatrix X w (Sum.inr ν) (Sum.inr μ) =
        if ν = μ then -linearizedResolvent X w (Sum.inl i) (Sum.inr ν) else 0 := fun ν ↦ by
      rw [linearizedMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply]
      by_cases h : ν = μ
      · simp [h]
      · simp [h]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2] at hm
  exact eq_of_sub_eq_zero (by linear_combination -hm)

end OffDiagonalIdentities

end Matrix

namespace ProbabilityTheory

/-! ### Exact Faà di Bruno identities for orders `1` through `5` -/

section FaaDiBruno

private lemma contDiff_iteratedDeriv_nat {f : ℝ → ℝ} :
    ∀ (k m : ℕ), ContDiff ℝ (m + k : ℕ) f → ContDiff ℝ (m : ℕ) (iteratedDeriv k f) := by
  intro k
  induction k with
  | zero =>
    intro m hf
    simpa only [iteratedDeriv_zero, Nat.add_zero] using hf
  | succ r ih =>
    intro m hf
    have h1 : ContDiff ℝ ((m + 1 : ℕ) + r : ℕ) f := by
      have : (m + 1) + r = m + (r + 1) := by omega
      rwa [this]
    have hr := ih (m + 1) h1
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hr
    have heq : iteratedDeriv (r + 1) f = deriv (iteratedDeriv r f) := iteratedDeriv_succ
    rw [heq]
    exact hr.2.2

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} {k n : ℕ} (hk : k + 1 ≤ n)
    (hf : ContDiff ℝ (n : ℕ) f) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hle : ContDiff ℝ ((1 + k : ℕ) : WithTop ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show 1 + k ≤ n by omega))
  have h1 : ContDiff ℝ (1 : ℕ) (iteratedDeriv k f) := contDiff_iteratedDeriv_nat k 1 hle
  rw [Nat.cast_one, contDiff_one_iff_deriv] at h1
  rw [iteratedDeriv_succ]
  exact (h1.1 x).hasDerivAt

private lemma hasDerivAt_iteratedDeriv_comp_of_contDiff {F Y : ℝ → ℝ} {k n : ℕ} (hk : k + 1 ≤ n)
    (hF : ContDiff ℝ (n : ℕ) F) (hY : ContDiff ℝ (1 : ℕ) Y) (x : ℝ) :
    HasDerivAt (fun t ↦ iteratedDeriv k F (Y t))
      (iteratedDeriv (k + 1) F (Y x) * iteratedDeriv 1 Y x) x := by
  have h1 := hasDerivAt_iteratedDeriv_of_contDiff hk hF (Y x)
  have h2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 0) (n := 1) le_rfl hY x
  simpa only [Function.comp_def, iteratedDeriv_zero] using h1.comp x h2

/-- First-order Faà di Bruno formula `(F ∘ Y)' = (F' ∘ Y) Y'`. -/
theorem iteratedDeriv_comp_one {F Y : ℝ → ℝ} (hF : ContDiff ℝ (1 : ℕ) F)
    (hY : ContDiff ℝ (1 : ℕ) Y) (s : ℝ) :
    iteratedDeriv 1 (F ∘ Y) s = iteratedDeriv 1 F (Y s) * iteratedDeriv 1 Y s := by
  rw [iteratedDeriv_one]
  exact (hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 0) (n := 1) le_rfl hF hY s).deriv

/-- Second-order Faà di Bruno formula `(F ∘ Y)'' = (F'' ∘ Y) (Y')² + (F' ∘ Y) Y''`. -/
theorem iteratedDeriv_comp_two {F Y : ℝ → ℝ} (hF : ContDiff ℝ (2 : ℕ) F)
    (hY : ContDiff ℝ (2 : ℕ) Y) (s : ℝ) :
    iteratedDeriv 2 (F ∘ Y) s =
      iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s ^ 2 +
        iteratedDeriv 1 F (Y s) * iteratedDeriv 2 Y s := by
  have hF1 : ContDiff ℝ (1 : ℕ) F := hF.of_le (by norm_num)
  have hY1 : ContDiff ℝ (1 : ℕ) Y := hY.of_le (by norm_num)
  have hprev : iteratedDeriv 1 (F ∘ Y) = fun t ↦ iteratedDeriv 1 F (Y t) * iteratedDeriv 1 Y t :=
    funext fun t ↦ iteratedDeriv_comp_one hF1 hY1 t
  rw [iteratedDeriv_succ, hprev]
  have hd := (hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 1) (n := 2) le_rfl hF hY1 s).mul
    (hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (n := 2) le_rfl hY s)
  have hdeq : deriv (fun t ↦ iteratedDeriv 1 F (Y t) * iteratedDeriv 1 Y t) s = _ := hd.deriv
  rw [hdeq]; ring

/-- Third-order Faà di Bruno formula. -/
theorem iteratedDeriv_comp_three {F Y : ℝ → ℝ} (hF : ContDiff ℝ (3 : ℕ) F)
    (hY : ContDiff ℝ (3 : ℕ) Y) (s : ℝ) :
    iteratedDeriv 3 (F ∘ Y) s =
      iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 3 +
        3 * iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 2 Y s +
        iteratedDeriv 1 F (Y s) * iteratedDeriv 3 Y s := by
  have hF2 : ContDiff ℝ (2 : ℕ) F := hF.of_le (by norm_num)
  have hY2 : ContDiff ℝ (2 : ℕ) Y := hY.of_le (by norm_num)
  have hY1 : ContDiff ℝ (1 : ℕ) Y := hY.of_le (by norm_num)
  have hprev : iteratedDeriv 2 (F ∘ Y) = fun t ↦
      iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t ^ 2 +
        iteratedDeriv 1 F (Y t) * iteratedDeriv 2 Y t :=
    funext fun t ↦ iteratedDeriv_comp_two hF2 hY2 t
  rw [iteratedDeriv_succ, hprev]
  have hdY1 := hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (n := 3) (by omega) hY s
  have hdY2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) (n := 3) le_rfl hY s
  have hdF1 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 1) (n := 3) (by omega) hF hY1 s
  have hdF2 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 2) (n := 3) le_rfl hF hY1 s
  have h1 := hdF2.mul (hdY1.pow 2)
  have h2 := hdF1.mul hdY2
  have hdeq : deriv (fun t ↦ iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t ^ 2 +
      iteratedDeriv 1 F (Y t) * iteratedDeriv 2 Y t) s = _ := (h1.add h2).deriv
  rw [hdeq]; simp only [Pi.pow_apply, Nat.cast_ofNat]; ring

/-- Fourth-order Faà di Bruno formula. -/
theorem iteratedDeriv_comp_four {F Y : ℝ → ℝ} (hF : ContDiff ℝ (4 : ℕ) F)
    (hY : ContDiff ℝ (4 : ℕ) Y) (s : ℝ) :
    iteratedDeriv 4 (F ∘ Y) s =
      iteratedDeriv 4 F (Y s) * iteratedDeriv 1 Y s ^ 4 +
        6 * iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 * iteratedDeriv 2 Y s +
        3 * iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s ^ 2 +
        4 * iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 3 Y s +
        iteratedDeriv 1 F (Y s) * iteratedDeriv 4 Y s := by
  have hF3 : ContDiff ℝ (3 : ℕ) F := hF.of_le (by norm_num)
  have hY3 : ContDiff ℝ (3 : ℕ) Y := hY.of_le (by norm_num)
  have hY1 : ContDiff ℝ (1 : ℕ) Y := hY.of_le (by norm_num)
  have hprev : iteratedDeriv 3 (F ∘ Y) = fun t ↦
      iteratedDeriv 3 F (Y t) * iteratedDeriv 1 Y t ^ 3 +
        3 * iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * iteratedDeriv 2 Y t +
        iteratedDeriv 1 F (Y t) * iteratedDeriv 3 Y t :=
    funext fun t ↦ iteratedDeriv_comp_three hF3 hY3 t
  rw [iteratedDeriv_succ, hprev]
  have hdY1 := hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (n := 4) (by omega) hY s
  have hdY2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) (n := 4) (by omega) hY s
  have hdY3 := hasDerivAt_iteratedDeriv_of_contDiff (k := 3) (n := 4) le_rfl hY s
  have hdF1 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 1) (n := 4) (by omega) hF hY1 s
  have hdF2 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 2) (n := 4) (by omega) hF hY1 s
  have hdF3 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 3) (n := 4) le_rfl hF hY1 s
  have h1 := hdF3.mul (hdY1.pow 3)
  have h2 := ((hdF2.const_mul 3).mul hdY1).mul hdY2
  have h3 := hdF1.mul hdY3
  have hdeq : deriv (fun t ↦ iteratedDeriv 3 F (Y t) * iteratedDeriv 1 Y t ^ 3 +
      3 * iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * iteratedDeriv 2 Y t +
      iteratedDeriv 1 F (Y t) * iteratedDeriv 3 Y t) s = _ := ((h1.add h2).add h3).deriv
  rw [hdeq]; simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]; ring

/-- Fifth-order Faà di Bruno formula. -/
theorem iteratedDeriv_comp_five {F Y : ℝ → ℝ} (hF : ContDiff ℝ (5 : ℕ) F)
    (hY : ContDiff ℝ (5 : ℕ) Y) (s : ℝ) :
    iteratedDeriv 5 (F ∘ Y) s =
      iteratedDeriv 5 F (Y s) * iteratedDeriv 1 Y s ^ 5 +
        10 * iteratedDeriv 4 F (Y s) * iteratedDeriv 1 Y s ^ 3 * iteratedDeriv 2 Y s +
        15 * iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 2 Y s ^ 2 +
        10 * iteratedDeriv 3 F (Y s) * iteratedDeriv 1 Y s ^ 2 * iteratedDeriv 3 Y s +
        10 * iteratedDeriv 2 F (Y s) * iteratedDeriv 2 Y s * iteratedDeriv 3 Y s +
        5 * iteratedDeriv 2 F (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 4 Y s +
        iteratedDeriv 1 F (Y s) * iteratedDeriv 5 Y s := by
  have hF4 : ContDiff ℝ (4 : ℕ) F := hF.of_le (by norm_num)
  have hY4 : ContDiff ℝ (4 : ℕ) Y := hY.of_le (by norm_num)
  have hY1 : ContDiff ℝ (1 : ℕ) Y := hY.of_le (by norm_num)
  have hprev : iteratedDeriv 4 (F ∘ Y) = fun t ↦
      iteratedDeriv 4 F (Y t) * iteratedDeriv 1 Y t ^ 4 +
        6 * iteratedDeriv 3 F (Y t) * iteratedDeriv 1 Y t ^ 2 * iteratedDeriv 2 Y t +
        3 * iteratedDeriv 2 F (Y t) * iteratedDeriv 2 Y t ^ 2 +
        4 * iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * iteratedDeriv 3 Y t +
        iteratedDeriv 1 F (Y t) * iteratedDeriv 4 Y t :=
    funext fun t ↦ iteratedDeriv_comp_four hF4 hY4 t
  rw [iteratedDeriv_succ, hprev]
  have hdY1 := hasDerivAt_iteratedDeriv_of_contDiff (k := 1) (n := 5) (by omega) hY s
  have hdY2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) (n := 5) (by omega) hY s
  have hdY3 := hasDerivAt_iteratedDeriv_of_contDiff (k := 3) (n := 5) (by omega) hY s
  have hdY4 := hasDerivAt_iteratedDeriv_of_contDiff (k := 4) (n := 5) le_rfl hY s
  have hdF1 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 1) (n := 5) (by omega) hF hY1 s
  have hdF2 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 2) (n := 5) (by omega) hF hY1 s
  have hdF3 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 3) (n := 5) (by omega) hF hY1 s
  have hdF4 := hasDerivAt_iteratedDeriv_comp_of_contDiff (k := 4) (n := 5) le_rfl hF hY1 s
  have h1 := hdF4.mul (hdY1.pow 4)
  have h2 := ((hdF3.const_mul 6).mul (hdY1.pow 2)).mul hdY2
  have h3 := (hdF2.const_mul 3).mul (hdY2.pow 2)
  have h4 := ((hdF2.const_mul 4).mul hdY1).mul hdY3
  have h5 := hdF1.mul hdY4
  have hdeq : deriv (fun t ↦ iteratedDeriv 4 F (Y t) * iteratedDeriv 1 Y t ^ 4 +
      6 * iteratedDeriv 3 F (Y t) * iteratedDeriv 1 Y t ^ 2 * iteratedDeriv 2 Y t +
      3 * iteratedDeriv 2 F (Y t) * iteratedDeriv 2 Y t ^ 2 +
      4 * iteratedDeriv 2 F (Y t) * iteratedDeriv 1 Y t * iteratedDeriv 3 Y t +
      iteratedDeriv 1 F (Y t) * iteratedDeriv 4 Y t) s = _ :=
    ((((h1.add h2).add h3).add h4).add h5).deriv
  rw [hdeq]; simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]; ring

end FaaDiBruno

/-! ### Sharp `Y⁽ᵏ⁾` and `(bbpECutoff ∘ Y)⁽ᵏ⁾` bounds -/

section EdgeDerivativeBounds

variable {p n : ℕ}

private lemma abs_im_mul_le {a b : ℂ} {C Ψ : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hai : |a.im| ≤ Ψ) (hbi : |b.im| ≤ Ψ) (hC : 0 ≤ C) :
    |(a * b).im| ≤ 2 * C * Ψ := by
  rw [Complex.mul_im]
  have h1 : |a.re * b.im| ≤ C * Ψ := by
    rw [abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm a).trans ha) hbi (abs_nonneg _) hC
  have h2 : |a.im * b.re| ≤ Ψ * C := by
    rw [abs_mul]
    exact mul_le_mul hai ((Complex.abs_re_le_norm b).trans hb) (abs_nonneg _)
      (le_trans (abs_nonneg _) hai)
  linarith [abs_add_le (a.re * b.im) (a.im * b.re)]

/-- Sharp first-derivative bound `|Y'(s)| ≤ 2 * Ψ` from off-diagonal resolvent bounds `≤ Ψ`. -/
theorem abs_iteratedDeriv_one_resolventEdgeIntegral_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) {E₁ E₂ η Ψ : ℝ} (hη : 0 < η) (hΨ : 0 ≤ Ψ)
    (s : ℝ)
    (hoff₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
        ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
        ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ)
    (hoff₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
        ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
        ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ) :
    |iteratedDeriv 1 (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      2 * Ψ := by
  rw [Matrix.iteratedDeriv_resolventEdgeIntegral X i₀ μ₀ u hη 1 le_rfl s]
  simp only [pow_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, neg_div]
  rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos Real.pi_pos]
  have htr : ∀ {w : ℂ},
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
        (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ →
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
        (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ →
      ‖(Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w).trace‖ ≤
        2 * Ψ := fun {w} h1 h2 ↦ by
    rw [Matrix.trace_entryPerturbProd_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]
    linarith
  have him : |((Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₂ : ℂ) + (η : ℂ) * I)).trace -
      (Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₁ : ℂ) + (η : ℂ) * I)).trace).im| ≤ 4 * Ψ := by
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    linarith [htr hoff₂.1 hoff₂.2, htr hoff₁.1 hoff₁.2]
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc 1 / Real.pi * |_| ≤ 1 / Real.pi * (4 * Ψ) :=
        mul_le_mul_of_nonneg_left him (by positivity)
    _ ≤ 1 / 2 * (4 * Ψ) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hpi) (by positivity)
    _ = 2 * Ψ := by ring

private lemma trace_entryPerturbProd_two_im_le (M : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {w : ℂ} {C Ψ : ℝ} (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C)
    (ha : ‖Matrix.linearizedResolvent M w (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C)
    (hd : ‖Matrix.linearizedResolvent M w (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C)
    (hb : ‖Matrix.linearizedResolvent M w (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ)
    (hc : ‖Matrix.linearizedResolvent M w (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ)
    (hai : |(Matrix.linearizedResolvent M w (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ)
    (hdi : |(Matrix.linearizedResolvent M w (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    |((Matrix.entryPerturbProd M i₀ μ₀ u w ^ 2).trace).im| ≤ 6 * C * Ψ := by
  rw [Matrix.trace_entryPerturbProd_two _ _ _ hu', Complex.add_im, Complex.add_im]
  set a := Matrix.linearizedResolvent M w (Sum.inl i₀) (Sum.inl i₀)
  set b := Matrix.linearizedResolvent M w (Sum.inl i₀) (Sum.inr μ₀)
  set c := Matrix.linearizedResolvent M w (Sum.inr μ₀) (Sum.inl i₀)
  set d := Matrix.linearizedResolvent M w (Sum.inr μ₀) (Sum.inr μ₀)
  have h1 : |(2 * a * d).im| ≤ 4 * C * Ψ := by
    have heq : (2 * a * d).im = 2 * (a * d).im := by
      rw [mul_assoc, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_im_mul_le ha hd hai hdi (by linarith)]
  have h2 : |(u ^ 2 * c ^ 2).im| ≤ C * Ψ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, hu, one_pow, one_mul]
    calc ‖c‖ ^ 2 ≤ Ψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = Ψ * Ψ := sq Ψ
      _ ≤ C * Ψ := mul_le_mul_of_nonneg_right hΨC hΨ
  have h3 : |(conj u ^ 2 * b ^ 2).im| ≤ C * Ψ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hu, one_pow, one_mul]
    calc ‖b‖ ^ 2 ≤ Ψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = Ψ * Ψ := sq Ψ
      _ ≤ C * Ψ := mul_le_mul_of_nonneg_right hΨC hΨ
  linarith [abs_add_le ((2 * a * d).im + (u ^ 2 * c ^ 2).im) (conj u ^ 2 * b ^ 2).im,
    abs_add_le (2 * a * d).im (u ^ 2 * c ^ 2).im]

/-- Sharp second-derivative bound `|Y''(s)| ≤ 12 * C * Ψ` from diagonal bounds `≤ C` and
off-diagonal / imaginary-part bounds `≤ Ψ` (`0 ≤ Ψ ≤ C`, `1 ≤ C`). -/
theorem abs_iteratedDeriv_two_resolventEdgeIntegral_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C Ψ : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (s : ℝ)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    |iteratedDeriv 2 (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      12 * C * Ψ := by
  rw [Matrix.iteratedDeriv_resolventEdgeIntegral X i₀ μ₀ u hη 2 (by omega) s]
  have hcoeff : (-1 : ℝ) ^ 2 * ((2 - 1).factorial : ℝ) / Real.pi = 1 / Real.pi := by norm_num
  rw [hcoeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have him : |((Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₂ : ℂ) + (η : ℂ) * I) ^ 2).trace -
      (Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₁ : ℂ) + (η : ℂ) * I) ^ 2).trace).im| ≤ 12 * C * Ψ := by
    rw [Complex.sub_im]
    have hb2 := trace_entryPerturbProd_two_im_le _ i₀ μ₀ hu hu' hC hΨ hΨC
      h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2
    have hb1 := trace_entryPerturbProd_two_im_le _ i₀ μ₀ hu hu' hC hΨ hΨC
      h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2
    exact (abs_sub _ _).trans (by linarith)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc 1 / Real.pi * |_| ≤ 1 / Real.pi * (12 * C * Ψ) :=
        mul_le_mul_of_nonneg_left him (by positivity)
    _ ≤ 1 / 1 * (12 * C * Ψ) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le zero_lt_one hpi) (by positivity)
    _ = 12 * C * Ψ := by ring

/-- Leading-term isolation for `Y'''(s)` modulo `O(C * Ψ^2)` when diagonal entries approximate
deterministic values `m₁, m₂` to accuracy `Ψ`. -/
theorem abs_iteratedDeriv_three_resolventEdgeIntegral_sub_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C Ψ : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (s : ℝ)
    (m₁₁ m₂₁ m₁₂ m₂₂ : ℂ)
    (hm₁ : ‖m₁₁‖ ≤ C ∧ ‖m₂₁‖ ≤ C) (hm₂ : ‖m₁₂‖ ≤ C ∧ ‖m₂₂‖ ≤ C)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀) - m₁₁‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀) - m₂₁‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀) - m₁₂‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀) - m₂₂‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ) :
    let Xs := Matrix.singleEntryUpdate X i₀ μ₀ u s
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    |iteratedDeriv 3 (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s +
      (6 / Real.pi) *
        (m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
          m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))).im| ≤
      28 * C * Ψ ^ 2 := by
  intro Xs w₁ w₂
  rw [Matrix.iteratedDeriv_resolventEdgeIntegral X i₀ μ₀ u hη 3 (by omega) s]
  have hcoeff : (-1 : ℝ) ^ 3 * ((3 - 1).factorial : ℝ) / Real.pi = -(2 / Real.pi) := by
    norm_num [Nat.factorial]; ring
  rw [hcoeff]
  have hsingle : ∀ {w m₁ m₂ : ℂ}, ‖m₁‖ ≤ C →
      ‖Matrix.linearizedResolvent Xs w (Sum.inl i₀) (Sum.inl i₀) - m₁‖ ≤ Ψ →
      ‖Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inr μ₀) - m₂‖ ≤ Ψ →
      ‖Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C →
      ‖Matrix.linearizedResolvent Xs w (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ →
      ‖Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ →
      ‖(Matrix.entryPerturbProd Xs i₀ μ₀ u w ^ 3).trace -
        3 * m₁ * m₂ * (u * Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inl i₀) +
          conj u * Matrix.linearizedResolvent Xs w (Sum.inl i₀) (Sum.inr μ₀))‖ ≤
        14 * C * Ψ ^ 2 := fun {w m₁ m₂} hm1 ha hd hdn hb hc ↦ by
    rw [Matrix.trace_entryPerturbProd_three _ _ _ hu']
    set a := Matrix.linearizedResolvent Xs w (Sum.inl i₀) (Sum.inl i₀)
    set b := Matrix.linearizedResolvent Xs w (Sum.inl i₀) (Sum.inr μ₀)
    set c := Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inl i₀)
    set d := Matrix.linearizedResolvent Xs w (Sum.inr μ₀) (Sum.inr μ₀)
    have hsplit : 3 * a * d * (u * c + conj u * b) + u ^ 3 * c ^ 3 + conj u ^ 3 * b ^ 3 -
        3 * m₁ * m₂ * (u * c + conj u * b) =
        3 * ((a - m₁) * d + m₁ * (d - m₂)) * (u * c + conj u * b) +
          (u ^ 3 * c ^ 3 + conj u ^ 3 * b ^ 3) := by ring
    rw [hsplit]
    have hdiff : ‖(a - m₁) * d + m₁ * (d - m₂)‖ ≤ 2 * C * Ψ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 := mul_le_mul ha hdn (norm_nonneg _) hΨ
      have h2 := mul_le_mul hm1 hd (norm_nonneg _) (by linarith)
      linarith
    have hlin : ‖u * c + conj u * b‖ ≤ 2 * Ψ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hu, RCLike.norm_conj, hu, one_mul, one_mul]; linarith
    have hterm1 : ‖3 * ((a - m₁) * d + m₁ * (d - m₂)) * (u * c + conj u * b)‖ ≤
        12 * C * Ψ ^ 2 := by
      rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      have hm := mul_le_mul hdiff hlin (norm_nonneg _) (by positivity)
      nlinarith
    have hterm2 : ‖u ^ 3 * c ^ 3 + conj u ^ 3 * b ^ 3‖ ≤ 2 * C * Ψ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, hu, RCLike.norm_conj, hu,
        one_pow, one_mul, one_mul]
      have hc3 : ‖c‖ ^ 3 ≤ C * Ψ ^ 2 := by
        calc ‖c‖ ^ 3 ≤ Ψ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hc 3
          _ = Ψ * Ψ ^ 2 := by ring
          _ ≤ C * Ψ ^ 2 := mul_le_mul_of_nonneg_right hΨC (sq_nonneg _)
      have hb3 : ‖b‖ ^ 3 ≤ C * Ψ ^ 2 := by
        calc ‖b‖ ^ 3 ≤ Ψ ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hb 3
          _ = Ψ * Ψ ^ 2 := by ring
          _ ≤ C * Ψ ^ 2 := mul_le_mul_of_nonneg_right hΨC (sq_nonneg _)
      linarith
    linarith [norm_add_le (3 * ((a - m₁) * d + m₁ * (d - m₂)) * (u * c + conj u * b))
      (u ^ 3 * c ^ 3 + conj u ^ 3 * b ^ 3)]
  set R₂ := (Matrix.entryPerturbProd Xs i₀ μ₀ u w₂ ^ 3).trace -
      3 * m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀))
  set R₁ := (Matrix.entryPerturbProd Xs i₀ μ₀ u w₁ ^ 3).trace -
      3 * m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))
  have hcombine : -(2 / Real.pi) *
        ((Matrix.entryPerturbProd Xs i₀ μ₀ u w₂ ^ 3).trace -
          (Matrix.entryPerturbProd Xs i₀ μ₀ u w₁ ^ 3).trace).im +
      (6 / Real.pi) *
        (m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
          m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))).im =
      -(2 / Real.pi) * (R₂ - R₁).im := by
    have hmul3 : ∀ z : ℂ, (3 * z).im = 3 * z.im := fun z ↦ by
      rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    simp only [R₂, R₁, Complex.sub_im, mul_assoc, hmul3]
    ring
  rw [hcombine, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have hR : |(R₂ - R₁).im| ≤ 28 * C * Ψ ^ 2 := by
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have hb2 := hsingle hm₂.1 h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2
    have hb1 := hsingle hm₁.1 h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2
    linarith
  have h2pi : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  calc (2 / Real.pi) * |(R₂ - R₁).im|
      ≤ 1 * (28 * C * Ψ ^ 2) := mul_le_mul h2pi hR (abs_nonneg _) zero_le_one
    _ = 28 * C * Ψ ^ 2 := one_mul _

/-- Sharp fourth-derivative bound `|Y⁽⁴⁾(s)| ≤ 100 * C^3 * Ψ`. -/
theorem abs_iteratedDeriv_four_resolventEdgeIntegral_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C Ψ : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (s : ℝ)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    |iteratedDeriv 4 (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      100 * C ^ 3 * Ψ := by
  rw [Matrix.iteratedDeriv_resolventEdgeIntegral X i₀ μ₀ u hη 4 (by omega) s]
  have hcoeff : (-1 : ℝ) ^ 4 * ((4 - 1).factorial : ℝ) / Real.pi = 6 / Real.pi := by
    norm_num [Nat.factorial]
  rw [hcoeff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / Real.pi)]
  have htr : ∀ {w : ℂ},
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C →
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C →
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ →
      ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ →
      |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ →
      |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
          (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ →
      |((Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u w ^ 4).trace).im|
        ≤ 22 * C ^ 3 * Ψ := fun {w} ha hd hb hc hai hdi ↦ by
    rw [Matrix.trace_entryPerturbProd_four _ _ _ hu']
    set a := Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
      (Sum.inl i₀) (Sum.inl i₀)
    set b := Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
      (Sum.inl i₀) (Sum.inr μ₀)
    set c := Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
      (Sum.inr μ₀) (Sum.inl i₀)
    set d := Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
      (Sum.inr μ₀) (Sum.inr μ₀)
    have had : ‖a * d‖ ≤ C ^ 2 := by
      rw [norm_mul, sq]; exact mul_le_mul ha hd (norm_nonneg _) (by linarith)
    have had_im : |(a * d).im| ≤ 2 * C * Ψ := abs_im_mul_le ha hd hai hdi (by linarith)
    have h1 : |(2 * (a * d) ^ 2).im| ≤ 8 * C ^ 3 * Ψ := by
      have heq : (2 * (a * d) ^ 2).im = 4 * (a * d).re * (a * d).im := by
        rw [sq, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.mul_im]
        ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hre : |(a * d).re| ≤ C ^ 2 := (Complex.abs_re_le_norm _).trans had
      have hm := mul_le_mul hre had_im (abs_nonneg _) (by positivity)
      nlinarith
    have h2 : |(4 * a * d * (u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2)).im| ≤
        12 * C ^ 3 * Ψ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have hmid : ‖u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2‖ ≤ 3 * C * Ψ := by
        have hΨ2 : Ψ ^ 2 ≤ C * Ψ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΨC hΨ
        have t1 : ‖u ^ 2 * c ^ 2‖ ≤ C * Ψ := by
          rw [norm_mul, norm_pow, norm_pow, hu, one_pow, one_mul]
          exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans hΨ2
        have t2 : ‖b * c‖ ≤ C * Ψ := by
          rw [norm_mul]
          exact (mul_le_mul hb hc (norm_nonneg _) hΨ).trans (by rwa [← sq])
        have t3 : ‖conj u ^ 2 * b ^ 2‖ ≤ C * Ψ := by
          rw [norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hu, one_pow, one_mul]
          exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans hΨ2
        linarith [norm_add_le (u ^ 2 * c ^ 2 + b * c) (conj u ^ 2 * b ^ 2),
          norm_add_le (u ^ 2 * c ^ 2) (b * c)]
      have hm1 := mul_le_mul ha hd (norm_nonneg _) (by linarith)
      have hm2 := mul_le_mul hm1 hmid (norm_nonneg _) (by positivity)
      nlinarith
    have h3 : |(u ^ 4 * c ^ 4 + conj u ^ 4 * b ^ 4).im| ≤ 2 * C ^ 3 * Ψ := by
      refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, hu, RCLike.norm_conj, hu,
        one_pow, one_mul, one_mul]
      have hΨ4 : Ψ ^ 4 ≤ C ^ 3 * Ψ := by
        have h3p : Ψ ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hΨ hΨC 3
        calc Ψ ^ 4 = Ψ ^ 3 * Ψ := by ring
          _ ≤ C ^ 3 * Ψ := mul_le_mul_of_nonneg_right h3p hΨ
      have hc4 : ‖c‖ ^ 4 ≤ C ^ 3 * Ψ := (pow_le_pow_left₀ (norm_nonneg _) hc 4).trans hΨ4
      have hb4 : ‖b‖ ^ 4 ≤ C ^ 3 * Ψ := (pow_le_pow_left₀ (norm_nonneg _) hb 4).trans hΨ4
      linarith
    have hrew : (2 * (a * d) ^ 2 + 4 * a * d * (u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2) +
        u ^ 4 * c ^ 4 + conj u ^ 4 * b ^ 4).im =
        (2 * (a * d) ^ 2).im + (4 * a * d * (u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2)).im +
          (u ^ 4 * c ^ 4 + conj u ^ 4 * b ^ 4).im := by
      simp only [Complex.add_im]; ring
    rw [hrew]
    linarith [abs_add_le ((2 * (a * d) ^ 2).im +
        (4 * a * d * (u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2)).im)
        (u ^ 4 * c ^ 4 + conj u ^ 4 * b ^ 4).im,
      abs_add_le (2 * (a * d) ^ 2).im
        (4 * a * d * (u ^ 2 * c ^ 2 + b * c + conj u ^ 2 * b ^ 2)).im]
  have him : |((Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₂ : ℂ) + (η : ℂ) * I) ^ 4).trace -
      (Matrix.entryPerturbProd (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀ u
        ((E₁ : ℂ) + (η : ℂ) * I) ^ 4).trace).im| ≤ 44 * C ^ 3 * Ψ := by
    rw [Complex.sub_im]
    have hb2 := htr h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2.1 h₂.2.2.2.2.2
    have hb1 := htr h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2.1 h₁.2.2.2.2.2
    exact (abs_sub _ _).trans (by linarith)
  have h6pi : 6 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  calc (6 / Real.pi) * |_| ≤ 2 * (44 * C ^ 3 * Ψ) :=
        mul_le_mul h6pi him (abs_nonneg _) (by norm_num)
    _ ≤ 100 * C ^ 3 * Ψ := by nlinarith [pow_nonneg (show 0 ≤ C by linarith) 3]

/-- Sharp leading-term isolation for `(bbpECutoff ∘ Y)'''(s)` modulo `O(CF * C^2 * Ψ^2)`. -/
theorem abs_iteratedDeriv_three_edgeCutoff_comp_sub_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C Ψ CF : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (hCF : 0 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) (s : ℝ)
    (m₁₁ m₂₁ m₁₂ m₂₂ : ℂ)
    (hm₁ : ‖m₁₁‖ ≤ C ∧ ‖m₂₁‖ ≤ C) (hm₂ : ‖m₁₂‖ ≤ C ∧ ‖m₂₂‖ ≤ C)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀) - m₁₁‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀) - m₂₁‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀) - m₁₂‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀) - m₂₂‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    let Y : ℝ → ℝ := fun t ↦
      Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η
    let Xs := Matrix.singleEntryUpdate X i₀ μ₀ u s
    let w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
    let w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
    |iteratedDeriv 3 (bbpECutoff ∘ Y) s +
      (6 / Real.pi) * deriv bbpECutoff (Y s) *
        (m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
          m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
            conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))).im| ≤
      110 * CF * C ^ 2 * Ψ ^ 2 := by
  intro Y Xs w₁ w₂
  have hY3 : ContDiff ℝ (3 : ℕ) Y := Matrix.contDiff_resolventEdgeIntegral X i₀ μ₀ u hη 3
  have hF3 : ContDiff ℝ (3 : ℕ) bbpECutoff := bbp_cd_eCut
  rw [iteratedDeriv_comp_three hF3 hY3 s,
    show iteratedDeriv 1 bbpECutoff (Y s) = deriv bbpECutoff (Y s) from
      congrFun iteratedDeriv_one (Y s)]
  set L : ℝ := (6 / Real.pi) *
    (m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
      m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
        conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))).im
  have hrew : iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 3 +
      3 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 2 Y s +
      deriv bbpECutoff (Y s) * iteratedDeriv 3 Y s + deriv bbpECutoff (Y s) * L =
      (iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 3 +
        3 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 1 Y s * iteratedDeriv 2 Y s) +
      deriv bbpECutoff (Y s) * (iteratedDeriv 3 Y s + L) := by ring
  have hLrew : (6 / Real.pi) * deriv bbpECutoff (Y s) *
      (m₁₂ * m₂₂ * (u * Matrix.linearizedResolvent Xs w₂ (Sum.inr μ₀) (Sum.inl i₀) +
          conj u * Matrix.linearizedResolvent Xs w₂ (Sum.inl i₀) (Sum.inr μ₀)) -
        m₁₁ * m₂₁ * (u * Matrix.linearizedResolvent Xs w₁ (Sum.inr μ₀) (Sum.inl i₀) +
          conj u * Matrix.linearizedResolvent Xs w₁ (Sum.inl i₀) (Sum.inr μ₀))).im =
      deriv bbpECutoff (Y s) * L := by simp only [L]; ring
  rw [hLrew, hrew]
  have hy1 : |iteratedDeriv 1 Y s| ≤ 2 * Ψ :=
    abs_iteratedDeriv_one_resolventEdgeIntegral_le X i₀ μ₀ hu hη hΨ s
      ⟨h₁.2.2.2.2.1, h₁.2.2.2.2.2.1⟩ ⟨h₂.2.2.2.2.1, h₂.2.2.2.2.2.1⟩
  have hy2 : |iteratedDeriv 2 Y s| ≤ 12 * C * Ψ :=
    abs_iteratedDeriv_two_resolventEdgeIntegral_le X i₀ μ₀ hu hu' hη hC hΨ hΨC s
      ⟨h₁.1, h₁.2.1, h₁.2.2.2.2.1, h₁.2.2.2.2.2.1, h₁.2.2.2.2.2.2.1, h₁.2.2.2.2.2.2.2⟩
      ⟨h₂.1, h₂.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2.1, h₂.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.2⟩
  have hy3 : |iteratedDeriv 3 Y s + L| ≤ 28 * C * Ψ ^ 2 :=
    abs_iteratedDeriv_three_resolventEdgeIntegral_sub_le X i₀ μ₀ hu hu' hη hC hΨ hΨC s
      m₁₁ m₂₁ m₁₂ m₂₂ hm₁ hm₂
      ⟨h₁.2.2.1, h₁.2.2.2.1, h₁.2.1, h₁.2.2.2.2.1, h₁.2.2.2.2.2.1⟩
      ⟨h₂.2.2.1, h₂.2.2.2.1, h₂.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2.1⟩
  have hf1 : |deriv bbpECutoff (Y s)| ≤ CF := by
    rw [← iteratedDeriv_one]; exact hF 1 (by omega) _
  have hf2 : |iteratedDeriv 2 bbpECutoff (Y s)| ≤ CF := hF 2 (by omega) _
  have hf3 : |iteratedDeriv 3 bbpECutoff (Y s)| ≤ CF := hF 3 (by omega) _
  have ht1 : |iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 3| ≤
      8 * CF * C ^ 2 * Ψ ^ 2 := by
    rw [abs_mul, abs_pow]
    have hpow : |iteratedDeriv 1 Y s| ^ 3 ≤ 8 * Ψ ^ 3 := by
      calc |iteratedDeriv 1 Y s| ^ 3 ≤ (2 * Ψ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy1 3
        _ = 8 * Ψ ^ 3 := by ring
    have hΨ3 : Ψ ^ 3 ≤ C ^ 2 * Ψ ^ 2 := by
      have h1 : Ψ ≤ C ^ 2 := hΨC.trans (by nlinarith)
      calc Ψ ^ 3 = Ψ * Ψ ^ 2 := by ring
        _ ≤ C ^ 2 * Ψ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hpow' : |iteratedDeriv 1 Y s| ^ 3 ≤ 8 * C ^ 2 * Ψ ^ 2 := by linarith
    have hm := mul_le_mul hf3 hpow' (pow_nonneg (abs_nonneg _) 3) hCF
    linarith
  have ht2 : |3 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 1 Y s *
      iteratedDeriv 2 Y s| ≤ 72 * CF * C ^ 2 * Ψ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hm1 := mul_le_mul hf2 hy1 (abs_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy2 (abs_nonneg _) (by positivity)
    have hC1 : C ≤ C ^ 2 := by nlinarith
    have h3 : 3 * (CF * (2 * Ψ) * (12 * C * Ψ)) = 72 * CF * C * Ψ ^ 2 := by ring
    have h4 : 72 * CF * C * Ψ ^ 2 ≤ 72 * CF * C ^ 2 * Ψ ^ 2 := by
      calc 72 * CF * C * Ψ ^ 2 = (72 * CF * Ψ ^ 2) * C := by ring
        _ ≤ (72 * CF * Ψ ^ 2) * C ^ 2 := mul_le_mul_of_nonneg_left hC1 (by positivity)
        _ = 72 * CF * C ^ 2 * Ψ ^ 2 := by ring
    linarith
  have ht3 : |deriv bbpECutoff (Y s) * (iteratedDeriv 3 Y s + L)| ≤
      28 * CF * C ^ 2 * Ψ ^ 2 := by
    rw [abs_mul]
    have hm := mul_le_mul hf1 hy3 (abs_nonneg _) hCF
    have hC1 : C ≤ C ^ 2 := by nlinarith
    have h4 : 28 * CF * C * Ψ ^ 2 ≤ 28 * CF * C ^ 2 * Ψ ^ 2 := by
      calc 28 * CF * C * Ψ ^ 2 = (28 * CF * Ψ ^ 2) * C := by ring
        _ ≤ (28 * CF * Ψ ^ 2) * C ^ 2 := mul_le_mul_of_nonneg_left hC1 (by positivity)
        _ = 28 * CF * C ^ 2 * Ψ ^ 2 := by ring
    linarith
  have hnn : 0 ≤ CF * C ^ 2 * Ψ ^ 2 := by positivity
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

/-- Sharp fourth-derivative bound `|(bbpECutoff ∘ Y)⁽⁴⁾(s)| ≤ 2000 * CF * C^3 * Ψ`. -/
theorem abs_iteratedDeriv_four_edgeCutoff_comp_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) (hu' : u * conj u = 1)
    {E₁ E₂ η C Ψ CF : ℝ} (hη : 0 < η) (hC : 1 ≤ C) (hΨ : 0 ≤ Ψ) (hΨC : Ψ ≤ C) (hCF : 0 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) (s : ℝ)
    (h₁ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₁ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ)
    (h₂ : ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ ∧
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inl i₀) (Sum.inl i₀)).im| ≤ Ψ ∧
        |(Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s)
          ((E₂ : ℂ) + (η : ℂ) * I) (Sum.inr μ₀) (Sum.inr μ₀)).im| ≤ Ψ) :
    |iteratedDeriv 4 (bbpECutoff ∘ fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      2000 * CF * C ^ 3 * Ψ := by
  set Y : ℝ → ℝ := fun t ↦
    Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η
  rw [iteratedDeriv_comp_four bbp_cd_eCut
    (Matrix.contDiff_resolventEdgeIntegral X i₀ μ₀ u hη 4) s]
  have hy1 : |iteratedDeriv 1 Y s| ≤ 2 * Ψ :=
    abs_iteratedDeriv_one_resolventEdgeIntegral_le X i₀ μ₀ hu hη hΨ s
      ⟨h₁.2.2.1, h₁.2.2.2.1⟩ ⟨h₂.2.2.1, h₂.2.2.2.1⟩
  have hy2 : |iteratedDeriv 2 Y s| ≤ 12 * C * Ψ :=
    abs_iteratedDeriv_two_resolventEdgeIntegral_le X i₀ μ₀ hu hu' hη hC hΨ hΨC s h₁ h₂
  have hy3 : |iteratedDeriv 3 Y s| ≤ 32 * C ^ 3 := by
    have hB : ∀ {w : ℂ},
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
            (Sum.inl i₀) (Sum.inl i₀)‖ ≤ C →
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
            (Sum.inr μ₀) (Sum.inr μ₀)‖ ≤ C →
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
            (Sum.inl i₀) (Sum.inr μ₀)‖ ≤ Ψ →
        ‖Matrix.linearizedResolvent (Matrix.singleEntryUpdate X i₀ μ₀ u s) w
            (Sum.inr μ₀) (Sum.inl i₀)‖ ≤ Ψ →
        ∀ a b : Fin 2, ‖Matrix.resolventBlock2x2 (Matrix.singleEntryUpdate X i₀ μ₀ u s)
            i₀ μ₀ w a b‖ ≤ C := fun ha hd hb hc a b ↦ by
      rw [Matrix.resolventBlock2x2_def]
      fin_cases a <;> fin_cases b <;> simp [ha, hd, hb.trans hΨC, hc.trans hΨC]
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      (k := 3) (by omega) s (hB h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2.1)
      (hB h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h32 : ((3 - 1).factorial : ℝ) * (2 : ℝ) ^ (3 + 1) * C ^ 3 / Real.pi ≤ 32 * C ^ 3 := by
      have hnum : ((3 - 1).factorial : ℝ) * (2 : ℝ) ^ (3 + 1) = 32 := by norm_num [Nat.factorial]
      rw [hnum, div_le_iff₀ Real.pi_pos]
      nlinarith [pow_nonneg (show 0 ≤ C by linarith) 3]
    exact hb.trans h32
  have hy4 : |iteratedDeriv 4 Y s| ≤ 100 * C ^ 3 * Ψ :=
    abs_iteratedDeriv_four_resolventEdgeIntegral_le X i₀ μ₀ hu hu' hη hC hΨ hΨC s h₁ h₂
  have hΨ2 : Ψ ^ 2 ≤ C * Ψ := by rw [sq]; exact mul_le_mul_of_nonneg_right hΨC hΨ
  have hΨ3 : Ψ ^ 3 ≤ C ^ 2 * Ψ := by
    calc Ψ ^ 3 = Ψ ^ 2 * Ψ := by ring
      _ ≤ C ^ 2 * Ψ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΨ hΨC 2) hΨ
  have hΨ4 : Ψ ^ 4 ≤ C ^ 3 * Ψ := by
    calc Ψ ^ 4 = Ψ ^ 3 * Ψ := by ring
      _ ≤ C ^ 3 * Ψ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΨ hΨC 3) hΨ
  have hC1 : C ≤ C ^ 3 := by nlinarith [sq_nonneg (C - 1)]
  have hC2 : C ^ 2 ≤ C ^ 3 := by nlinarith [sq_nonneg C]
  have ht1 : |iteratedDeriv 4 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 4| ≤
      16 * CF * C ^ 3 * Ψ := by
    rw [abs_mul, abs_pow]
    have hp : |iteratedDeriv 1 Y s| ^ 4 ≤ 16 * C ^ 3 * Ψ := by
      calc |iteratedDeriv 1 Y s| ^ 4 ≤ (2 * Ψ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy1 4
        _ = 16 * Ψ ^ 4 := by ring
        _ ≤ 16 * (C ^ 3 * Ψ) := by linarith
        _ = 16 * C ^ 3 * Ψ := by ring
    have hm := mul_le_mul (hF 4 (by omega) (Y s)) hp (pow_nonneg (abs_nonneg _) 4) hCF
    linarith
  have ht2 : |6 * iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 2 *
      iteratedDeriv 2 Y s| ≤ 288 * CF * C ^ 3 * Ψ := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hp : |iteratedDeriv 1 Y s| ^ 2 ≤ 4 * Ψ ^ 2 := by
      calc |iteratedDeriv 1 Y s| ^ 2 ≤ (2 * Ψ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
        _ = 4 * Ψ ^ 2 := by ring
    have hm1 := mul_le_mul (hF 3 (by omega) (Y s)) hp (sq_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy2 (abs_nonneg _) (by positivity)
    have h288 : 6 * (CF * (4 * Ψ ^ 2) * (12 * C * Ψ)) = 288 * CF * C * Ψ ^ 3 := by ring
    have hle : 288 * CF * C * Ψ ^ 3 ≤ 288 * CF * C ^ 3 * Ψ := by
      calc 288 * CF * C * Ψ ^ 3 = (288 * CF * C) * Ψ ^ 3 := by ring
        _ ≤ (288 * CF * C) * (C ^ 2 * Ψ) := mul_le_mul_of_nonneg_left hΨ3 (by positivity)
        _ = 288 * CF * C ^ 3 * Ψ := by ring
    linarith
  have ht3 : |3 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 2 Y s ^ 2| ≤
      432 * CF * C ^ 3 * Ψ := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hp : |iteratedDeriv 2 Y s| ^ 2 ≤ 144 * C ^ 3 * Ψ := by
      calc |iteratedDeriv 2 Y s| ^ 2 ≤ (12 * C * Ψ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy2 2
        _ = (144 * C ^ 2) * Ψ ^ 2 := by ring
        _ ≤ (144 * C ^ 2) * (C * Ψ) := mul_le_mul_of_nonneg_left hΨ2 (by positivity)
        _ = 144 * C ^ 3 * Ψ := by ring
    have hm := mul_le_mul (hF 2 (by omega) (Y s)) hp (sq_nonneg _) hCF
    linarith
  have ht4 : |4 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 1 Y s *
      iteratedDeriv 3 Y s| ≤ 256 * CF * C ^ 3 * Ψ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hm1 := mul_le_mul (hF 2 (by omega) (Y s)) hy1 (abs_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy3 (abs_nonneg _) (by positivity)
    linarith
  have ht5 : |iteratedDeriv 1 bbpECutoff (Y s) * iteratedDeriv 4 Y s| ≤
      100 * CF * C ^ 3 * Ψ := by
    rw [abs_mul]
    have hm := mul_le_mul (hF 1 (by omega) (Y s)) hy4 (abs_nonneg _) hCF
    linarith
  have htri : ∀ a b c d e : ℝ,
      |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e ↦ by
    linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
      abs_add_le (a + b) c, abs_add_le a b]
  have hnn : 0 ≤ CF * C ^ 3 * Ψ := by positivity
  exact (htri _ _ _ _ _).trans (by linarith)

/-- Universal (local or global) fifth-derivative bound `|(bbpECutoff ∘ Y)⁽⁵⁾(s)| ≤ 10^6 CF M^5`
from `‖B(s, w₁)‖_max ≤ M` and `‖B(s, w₂)‖_max ≤ M` (`1 ≤ M`). -/
theorem abs_iteratedDeriv_five_edgeCutoff_comp_le (X : Matrix (Fin p) (Fin n) ℂ)
    (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ} (hu : ‖u‖ = 1) {E₁ E₂ η M CF : ℝ} (hη : 0 < η)
    (hM : 1 ≤ M) (hCF : 0 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) (s : ℝ)
    (hB₁ : ∀ a b : Fin 2, ‖Matrix.resolventBlock2x2 (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀
      ((E₁ : ℂ) + (η : ℂ) * I) a b‖ ≤ M)
    (hB₂ : ∀ a b : Fin 2, ‖Matrix.resolventBlock2x2 (Matrix.singleEntryUpdate X i₀ μ₀ u s) i₀ μ₀
      ((E₂ : ℂ) + (η : ℂ) * I) a b‖ ≤ M) :
    |iteratedDeriv 5 (bbpECutoff ∘ fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η) s| ≤
      (10 : ℝ) ^ 6 * CF * M ^ 5 := by
  set Y : ℝ → ℝ := fun t ↦
    Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate X i₀ μ₀ u t) E₁ E₂ η
  rw [iteratedDeriv_comp_five bbp_cd_eCut
    (Matrix.contDiff_resolventEdgeIntegral X i₀ μ₀ u hη 5) s]
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hYk : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → |iteratedDeriv k Y s| ≤ 1536 * M ^ k := fun k hk1 hk5 ↦ by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      hk1 s hB₁ hB₂
    have hfac : ((k - 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) ≤ 1536 := by
      interval_cases k <;> norm_num [Nat.factorial]
    have hdiv : ((k - 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) * M ^ k / Real.pi ≤ 1536 * M ^ k := by
      rw [div_le_iff₀ Real.pi_pos]
      have hMnn : 0 ≤ M ^ k := by positivity
      have h1 : ((k - 1).factorial : ℝ) * (2 : ℝ) ^ (k + 1) * M ^ k ≤ 1536 * M ^ k :=
        mul_le_mul_of_nonneg_right hfac hMnn
      nlinarith
    exact hb.trans hdiv
  have hy1 : |iteratedDeriv 1 Y s| ≤ 4 * M := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      (k := 1) le_rfl s hB₁ hB₂
    have h1 : ((1 - 1).factorial : ℝ) * (2 : ℝ) ^ (1 + 1) * M ^ 1 / Real.pi ≤ 4 * M := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]; nlinarith
    exact hb.trans h1
  have hy2 : |iteratedDeriv 2 Y s| ≤ 8 * M ^ 2 := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      (k := 2) (by omega) s hB₁ hB₂
    have h1 : ((2 - 1).factorial : ℝ) * (2 : ℝ) ^ (2 + 1) * M ^ 2 / Real.pi ≤ 8 * M ^ 2 := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]; nlinarith [sq_nonneg M]
    exact hb.trans h1
  have hy3 : |iteratedDeriv 3 Y s| ≤ 32 * M ^ 3 := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      (k := 3) (by omega) s hB₁ hB₂
    have h1 : ((3 - 1).factorial : ℝ) * (2 : ℝ) ^ (3 + 1) * M ^ 3 / Real.pi ≤ 32 * M ^ 3 := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]
      nlinarith [pow_nonneg (show 0 ≤ M by linarith) 3]
    exact hb.trans h1
  have hy4 : |iteratedDeriv 4 Y s| ≤ 192 * M ^ 4 := by
    have hb := Matrix.abs_iteratedDeriv_resolventEdgeIntegral_le X i₀ μ₀ hu hη (by linarith)
      (k := 4) (by omega) s hB₁ hB₂
    have h1 : ((4 - 1).factorial : ℝ) * (2 : ℝ) ^ (4 + 1) * M ^ 4 / Real.pi ≤ 192 * M ^ 4 := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]
      nlinarith [pow_nonneg (show 0 ≤ M by linarith) 4]
    exact hb.trans h1
  have hy5 : |iteratedDeriv 5 Y s| ≤ 1536 * M ^ 5 := hYk 5 (by omega) le_rfl
  have h1 : |iteratedDeriv 5 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 5| ≤ 1024 * CF * M ^ 5 := by
    rw [abs_mul, abs_pow]
    have hp : |iteratedDeriv 1 Y s| ^ 5 ≤ 1024 * M ^ 5 := by
      calc |iteratedDeriv 1 Y s| ^ 5 ≤ (4 * M) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hy1 5
        _ = 1024 * M ^ 5 := by ring
    have := mul_le_mul (hF 5 le_rfl (Y s)) hp (pow_nonneg (abs_nonneg _) 5) hCF; linarith
  have h2 : |10 * iteratedDeriv 4 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 3 *
      iteratedDeriv 2 Y s| ≤ 5120 * CF * M ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hp : |iteratedDeriv 1 Y s| ^ 3 ≤ 64 * M ^ 3 := by
      calc |iteratedDeriv 1 Y s| ^ 3 ≤ (4 * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy1 3
        _ = 64 * M ^ 3 := by ring
    have hm1 := mul_le_mul (hF 4 (by omega) (Y s)) hp (pow_nonneg (abs_nonneg _) 3) hCF
    have hm2 := mul_le_mul hm1 hy2 (abs_nonneg _) (by positivity)
    linarith
  have h3 : |15 * iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s *
      iteratedDeriv 2 Y s ^ 2| ≤ 3840 * CF * M ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 15)]
    have hp : |iteratedDeriv 2 Y s| ^ 2 ≤ 64 * M ^ 4 := by
      calc |iteratedDeriv 2 Y s| ^ 2 ≤ (8 * M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy2 2
        _ = 64 * M ^ 4 := by ring
    have hm1 := mul_le_mul (hF 3 (by omega) (Y s)) hy1 (abs_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hp (sq_nonneg _) (by positivity)
    linarith
  have h4 : |10 * iteratedDeriv 3 bbpECutoff (Y s) * iteratedDeriv 1 Y s ^ 2 *
      iteratedDeriv 3 Y s| ≤ 5120 * CF * M ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hp : |iteratedDeriv 1 Y s| ^ 2 ≤ 16 * M ^ 2 := by
      calc |iteratedDeriv 1 Y s| ^ 2 ≤ (4 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
        _ = 16 * M ^ 2 := by ring
    have hm1 := mul_le_mul (hF 3 (by omega) (Y s)) hp (sq_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy3 (abs_nonneg _) (by positivity)
    linarith
  have h5 : |10 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 2 Y s *
      iteratedDeriv 3 Y s| ≤ 2560 * CF * M ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hm1 := mul_le_mul (hF 2 (by omega) (Y s)) hy2 (abs_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy3 (abs_nonneg _) (by positivity)
    linarith
  have h6 : |5 * iteratedDeriv 2 bbpECutoff (Y s) * iteratedDeriv 1 Y s *
      iteratedDeriv 4 Y s| ≤ 3840 * CF * M ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hm1 := mul_le_mul (hF 2 (by omega) (Y s)) hy1 (abs_nonneg _) hCF
    have hm2 := mul_le_mul hm1 hy4 (abs_nonneg _) (by positivity)
    linarith
  have h7 : |iteratedDeriv 1 bbpECutoff (Y s) * iteratedDeriv 5 Y s| ≤ 1536 * CF * M ^ 5 := by
    rw [abs_mul]
    have hm := mul_le_mul (hF 1 (by omega) (Y s)) hy5 (abs_nonneg _) hCF; linarith
  have htri : ∀ a b c d e f g : ℝ,
      |a + b + c + d + e + f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| :=
    fun a b c d e f g ↦ by
      linarith [abs_add_le (a + b + c + d + e + f) g, abs_add_le (a + b + c + d + e) f,
        abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d, abs_add_le (a + b) c,
        abs_add_le a b]
  have hnn : 0 ≤ CF * M ^ 5 := by positivity
  exact (htri _ _ _ _ _ _ _).trans (by linarith)

end EdgeDerivativeBounds

end ProbabilityTheory
