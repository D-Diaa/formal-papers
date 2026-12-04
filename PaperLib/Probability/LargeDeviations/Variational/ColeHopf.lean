module

public import PaperLib.Probability.LargeDeviations.Variational.HeatSemigroup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cole–Hopf HJB Equation and Uniform Space-Time Regularity

This module develops the Cole–Hopf transformation
$V_\psi(s, x) = -\log (P_s \psi)(x)$ of the finite-dimensional Gaussian heat semigroup
`PaperLib.heatSemigroup` for strictly positive bounded measurable functions
$0 < a \le \psi \le b$:

1. **Exact derivatives and HJB PDE**: `PaperLib.coleHopfPotential`, `PaperLib.coleHopfGrad`,
   `PaperLib.coleHopfHess`, `PaperLib.coleHopfTimeDeriv`, `PaperLib.coleHopf_hjb_pde`,
   `PaperLib.hasDerivAt_coleHopfPotential_dir`, `PaperLib.hasDerivAt_coleHopfPotential_time`, and
   `PaperLib.hasDerivAt_coleHopfGrad_dir`.
2. **Uniform regularity and second-order space-time Taylor bound**:
   `PaperLib.coleHopf_uniform_regularity`, giving constants `(K, L, C₃)` depending only on
   `(m, δ, S, a, b)` for uniform gradient, Lipschitz, Hessian, time-derivative, and second-order
   Taylor remainder estimates on `[δ, S] × (Fin m → ℝ)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, vol. 19,
  AMS, Providence, RI, 2010, §4.4.1 (Cole–Hopf transformation).
* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib

/-! ### 1. Cole–Hopf Definitions and HJB Equation -/

/-- Cole–Hopf potential `V_ψ(s, x) = -log (P_s ψ)(x)`. -/
noncomputable def coleHopfPotential (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) : ℝ :=
  -Real.log (heatSemigroup m ψ s x)

lemma coleHopfPotential_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    coleHopfPotential m ψ s x = -Real.log (heatSemigroup m ψ s x) := by rfl

@[simp]
lemma coleHopfPotential_const {m : ℕ} {c s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    coleHopfPotential m (fun _ ↦ c) s x = -Real.log c := by
  rw [coleHopfPotential_def, heatSemigroup_eq_integral_gaussianPi hs]
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 ⟨s, hs.le⟩) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨s, hs.le⟩
  simp only [integral_const, probReal_univ, one_smul]

/-- Spatial gradient `∂_{x_k} V_ψ(s, x)` of the Cole–Hopf potential. -/
noncomputable def coleHopfGrad (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ)
    (k : Fin m) : ℝ :=
  -(heatWeighted m ψ (fun t y ↦ y k / t) s x) / heatSemigroup m ψ s x

lemma coleHopfGrad_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) (k : Fin m) :
    coleHopfGrad m ψ s x k =
      -(heatWeighted m ψ (fun t y ↦ y k / t) s x) / heatSemigroup m ψ s x := by rfl

/-- Spatial Hessian `∂_{x_i x_j}^2 V_ψ(s, x)` of the Cole–Hopf potential. -/
noncomputable def coleHopfHess (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ)
    (i j : Fin m) : ℝ :=
  -(heatWeighted m ψ (fun t y ↦ y i * y j / t ^ 2 - if i = j then 1 / t else 0) s x) /
      heatSemigroup m ψ s x +
    coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j

lemma coleHopfHess_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) (i j : Fin m) :
    coleHopfHess m ψ s x i j =
      -(heatWeighted m ψ (fun t y ↦ y i * y j / t ^ 2 - if i = j then 1 / t else 0) s x) /
          heatSemigroup m ψ s x +
        coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j := by rfl

/-- Time derivative `∂_s V_ψ(s, x)` of the Cole–Hopf potential. -/
noncomputable def coleHopfTimeDeriv (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ)
    (x : Fin m → ℝ) : ℝ :=
  -(heatWeighted m ψ (fun t y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) s x) /
    heatSemigroup m ψ s x

lemma coleHopfTimeDeriv_def (m : ℕ) (ψ : (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) :
    coleHopfTimeDeriv m ψ s x =
      -(heatWeighted m ψ (fun t y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) s x) /
        heatSemigroup m ψ s x := by rfl

private lemma abs_le_max_of_Icc {a b u : ℝ} (h : a ≤ u ∧ u ≤ b) : |u| ≤ max |a| |b| := by
  rw [abs_le]
  exact ⟨by linarith [h.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [h.2, le_abs_self b, le_max_right |a| |b|]⟩

private lemma abs_le_one_add_sum_pow_one {m : ℕ} (y : Fin m → ℝ) (k : Fin m) :
    |y k| ≤ 1 + ∑ j : Fin m, |y j| ^ 1 := by
  have h := Finset.single_le_sum (f := fun j : Fin m ↦ |y j| ^ 1)
    (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  simp only [pow_one] at h ⊢
  linarith

private lemma abs_mul_le_sum_sq {m : ℕ} (y : Fin m → ℝ) (i j : Fin m) :
    |y i * y j| ≤ ∑ k : Fin m, |y k| ^ 2 := by
  rw [abs_mul]
  have hi := Finset.single_le_sum (f := fun k : Fin m ↦ |y k| ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun k : Fin m ↦ |y k| ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have ham : |y i| * |y j| ≤ (|y i| ^ 2 + |y j| ^ 2) / 2 := by
    nlinarith [sq_nonneg (|y i| - |y j|)]
  linarith

private lemma abs_pow_le_higher {u : ℝ} {p q : ℕ} (hpq : p ≤ q) :
    |u| ^ p ≤ |u| ^ q + 1 := by
  rcases le_total |u| 1 with hle | hle
  · linarith [pow_le_one₀ (abs_nonneg u) hle (n := p), pow_nonneg (abs_nonneg u) q]
  · linarith [pow_le_pow_right₀ hle hpq]

private lemma sum_pow_le_higher {m : ℕ} (y : Fin m → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    1 + ∑ j : Fin m, |y j| ^ p ≤ (m + 1 : ℝ) * (1 + ∑ j : Fin m, |y j| ^ q) := by
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ abs_pow_le_higher (u := y j) hpq
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have hnn : 0 ≤ ∑ j : Fin m, |y j| ^ q := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma abs_mul3_le_sum_cube {m : ℕ} (y : Fin m → ℝ) (i j k : Fin m) :
    |y i| * |y j| * |y k| ≤ ∑ l : Fin m, |y l| ^ 3 := by
  have hi := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have hk := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
    (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  set M := max (max |y i| |y j|) |y k|
  have hMi : |y i| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMj : |y j| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMk : |y k| ≤ M := le_max_right _ _
  have hMnn : 0 ≤ M := (abs_nonneg _).trans hMi
  have hprod : |y i| * |y j| * |y k| ≤ M ^ 3 := by
    have h1 : |y i| * |y j| ≤ M * M := mul_le_mul hMi hMj (abs_nonneg _) hMnn
    have h2 : |y i| * |y j| * |y k| ≤ (M * M) * M :=
      mul_le_mul h1 hMk (abs_nonneg _) (mul_nonneg hMnn hMnn)
    linarith [show (M * M) * M = M ^ 3 by ring]
  have hM3 : M ^ 3 ≤ ∑ l : Fin m, |y l| ^ 3 := by
    rcases le_total (max |y i| |y j|) |y k| with h1 | h1
    · have hEq : M = |y k| := max_eq_right h1
      rw [hEq]; exact hk
    · have hEq : M = max |y i| |y j| := max_eq_left h1
      rw [hEq]
      rcases le_total |y i| |y j| with h2 | h2
      · rw [max_eq_right h2]; exact hj
      · rw [max_eq_left h2]; exact hi
  exact hprod.trans hM3

private lemma abs_sq_mul_sq_le_sum_pow4 {m : ℕ} (y : Fin m → ℝ) (i j : Fin m) :
    |y i| ^ 2 * |y j| ^ 2 ≤ ∑ l : Fin m, |y l| ^ 4 := by
  have hi := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 4)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 4)
    (fun _ _ ↦ by positivity) (Finset.mem_univ j)
  have ham : |y i| ^ 2 * |y j| ^ 2 ≤ (|y i| ^ 4 + |y j| ^ 4) / 2 := by
    nlinarith [sq_nonneg (|y i| ^ 2 - |y j| ^ 2)]
  linarith

/-- **Cole–Hopf HJB PDE**: `∂_s V_ψ = (1/2) Δ_x V_ψ - (1/2) ‖∇_x V_ψ‖²`. -/
theorem coleHopf_hjb_pde {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ} (ha : 0 < a)
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    coleHopfTimeDeriv m ψ s x =
      (1 / 2 : ℝ) * (∑ k : Fin m, coleHopfHess m ψ s x k k) -
        (1 / 2 : ℝ) * (∑ k : Fin m, (coleHopfGrad m ψ s x k) ^ 2) := by
  have hB : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hψ_abs : ∀ w, |ψ w| ≤ max |a| |b| := fun w ↦ abs_le_max_of_Icc (hψ_bdd w)
  have hint_k (k : Fin m) : Integrable (fun w : Fin m → ℝ ↦
      ψ w * ((w - x) k ^ 2 / s ^ 2 - 1 / s) * heatKernel m s (w - x)) := by
    have hdom := (integrable_dom_poly (b := 1 / (4 * s)) (by positivity) 2 x).const_mul
      (max |a| |b| * max (1 / s ^ 2) (1 / s) *
        ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m)
    have hmeas : AEStronglyMeasurable (fun w : Fin m → ℝ ↦
        ψ w * ((w - x) k ^ 2 / s ^ 2 - 1 / s) * heatKernel m s (w - x)) volume := by
      have hsub : Measurable (fun w : Fin m → ℝ ↦ w - x) := measurable_id.sub measurable_const
      have hm1 : Measurable (fun w : Fin m → ℝ ↦ (w - x) k ^ 2 / s ^ 2 - 1 / s) :=
        ((((measurable_pi_apply k).comp hsub).pow_const 2).div_const _).sub measurable_const
      exact (hψ_meas.mul hm1.aestronglyMeasurable).mul
        ((measurable_heatKernel hs).comp hsub).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
    have hk := heatKernel_le_dom hs (by linarith : s / 2 ≤ s) le_rfl (x := x) (x₀ := x) (w := w)
      (fun _ ↦ by simp)
    have hp : |(w - x) k ^ 2 / s ^ 2 - 1 / s| ≤
        max (1 / s ^ 2) (1 / s) * (1 + ∑ j : Fin m, |w j - x j| ^ 2) := by
      have h1 : |(w - x) k ^ 2 / s ^ 2 - 1 / s| ≤ |w k - x k| ^ 2 / s ^ 2 + 1 / s := by
        calc |(w - x) k ^ 2 / s ^ 2 - 1 / s|
            ≤ |(w - x) k ^ 2 / s ^ 2| + |1 / s| := abs_sub _ _
          _ = |w k - x k| ^ 2 / s ^ 2 + 1 / s := by
              rw [abs_div, abs_div, abs_pow, abs_pow, abs_one, abs_of_pos hs]; rfl
      have h2 : |w k - x k| ^ 2 ≤ ∑ j : Fin m, |w j - x j| ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin m ↦ |w j - x j| ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have h3 : |w k - x k| ^ 2 / s ^ 2 ≤
          max (1 / s ^ 2) (1 / s) * ∑ j : Fin m, |w j - x j| ^ 2 := by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul (le_max_left _ _) h2 (sq_nonneg _) (by positivity)
      have h4 : 1 / s ≤ max (1 / s ^ 2) (1 / s) * 1 := by
        rw [mul_one]; exact le_max_right _ _
      linarith
    have h1 := mul_le_mul (hψ_abs w) hp (abs_nonneg _) hB
    calc |ψ w| * |(w - x) k ^ 2 / s ^ 2 - 1 / s| * heatKernel m s (w - x)
        ≤ (max |a| |b| * (max (1 / s ^ 2) (1 / s) * (1 + ∑ j : Fin m, |w j - x j| ^ 2))) *
            (((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m *
              ∏ j : Fin m, Real.exp (-(1 / (4 * s)) * (w j - x j) ^ 2)) :=
          mul_le_mul h1 hk (heatKernel_nonneg hs _) (by positivity)
      _ = _ := by ring
  have hsum_eq : heatWeighted m ψ
      (fun t y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)) s x =
      (1 / 2 : ℝ) * ∑ k : Fin m, heatWeighted m ψ
        (fun t y ↦ y k * y k / t ^ 2 - 1 / t) s x := by
    simp_rw [heatWeighted_def]
    have heq : (fun w : Fin m → ℝ ↦
        ψ w * ((1 / 2 : ℝ) * ∑ k : Fin m, ((w - x) k ^ 2 / s ^ 2 - 1 / s)) *
          heatKernel m s (w - x)) =
        fun w : Fin m → ℝ ↦ (1 / 2 : ℝ) *
          ∑ k : Fin m, (ψ w * ((w - x) k ^ 2 / s ^ 2 - 1 / s) * heatKernel m s (w - x)) := by
      ext w
      calc ψ w * ((1 / 2 : ℝ) * ∑ k : Fin m, ((w - x) k ^ 2 / s ^ 2 - 1 / s)) *
              heatKernel m s (w - x)
          = (1 / 2 : ℝ) * ((∑ k : Fin m, ((w - x) k ^ 2 / s ^ 2 - 1 / s)) *
              (ψ w * heatKernel m s (w - x))) := by ring
        _ = (1 / 2 : ℝ) * ∑ k : Fin m,
              ((w - x) k ^ 2 / s ^ 2 - 1 / s) * (ψ w * heatKernel m s (w - x)) := by
            rw [Finset.sum_mul]
        _ = (1 / 2 : ℝ) * ∑ k : Fin m,
              (ψ w * ((w - x) k ^ 2 / s ^ 2 - 1 / s) * heatKernel m s (w - x)) := by
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext w; ring
  rw [coleHopfTimeDeriv_def]
  simp only [coleHopfHess_def, ↓reduceIte]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, hsum_eq]
  have hneg : ∑ k : Fin m, -heatWeighted m ψ (fun t y ↦ y k * y k / t ^ 2 - 1 / t) s x =
      -(∑ k : Fin m, heatWeighted m ψ (fun t y ↦ y k * y k / t ^ 2 - 1 / t) s x) :=
    Finset.sum_neg_distrib _
  rw [hneg]
  simp only [sq]
  ring

/-! ### 2. Exact First and Second Derivatives of `coleHopfPotential` -/

private lemma hasDerivAt_heatSemigroup_dir {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {s : ℝ} (hs : 0 < s) (x v : Fin m → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ heatSemigroup m ψ s (x + t • v))
      (∑ k : Fin m, heatWeighted m ψ (fun u y ↦ y k / u) s (x + t₀ • v) * v k) t₀ := by
  have h1 := hasDerivAt_heatWeighted_dir hψ_meas hB hψ_bdd hs x v t₀
    (P := fun _ _ ↦ 1) (dP := fun _ _ ↦ 0) measurable_const measurable_const
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) (A := 1) (r := 0) zero_le_one
    (fun y ↦ by simp) (fun y ↦ by simp only [abs_zero, zero_add, pow_one, one_mul]; positivity)
  have heq_lhs : (fun t : ℝ ↦ heatWeighted m ψ (fun _ _ ↦ 1) s (x + t • v)) =
      fun t : ℝ ↦ heatSemigroup m ψ s (x + t • v) := by
    ext t; simp [heatWeighted_def, heatSemigroup_def]
  rw [heq_lhs] at h1
  convert h1 using 1
  simp_rw [heatWeighted_def]
  have hint (k : Fin m) : Integrable (fun w : Fin m → ℝ ↦
      ψ w * ((w - (x + t₀ • v)) k / s) * heatKernel m s (w - (x + t₀ • v)) * v k) := by
    have hdom := (integrable_dom_poly (b := 1 / (4 * s)) (by positivity) 1 (x + t₀ • v)).const_mul
      (B * (|v k| / s) * ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m)
    have hsub : Measurable (fun w : Fin m → ℝ ↦ w - (x + t₀ • v)) :=
      measurable_id.sub measurable_const
    have hmeas : AEStronglyMeasurable (fun w : Fin m → ℝ ↦
        ψ w * ((w - (x + t₀ • v)) k / s) * heatKernel m s (w - (x + t₀ • v)) * v k) volume :=
      ((hψ_meas.mul (((measurable_pi_apply k).comp hsub).div_const s).aestronglyMeasurable).mul
        ((measurable_heatKernel hs).comp hsub).aestronglyMeasurable).mul aestronglyMeasurable_const
    refine Integrable.mono' hdom hmeas (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hs,
      abs_of_nonneg (heatKernel_nonneg hs _)]
    have hk := heatKernel_le_dom hs (by linarith : s / 2 ≤ s) le_rfl (x := x + t₀ • v)
      (x₀ := x + t₀ • v) (w := w) (fun _ ↦ by simp)
    have hsingle : |w k - (x + t₀ • v) k| ≤ 1 + ∑ j : Fin m, |w j - (x + t₀ • v) j| ^ 1 :=
      abs_le_one_add_sum_pow_one (w - (x + t₀ • v)) k
    have h1' := mul_le_mul (hψ_bdd w)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsingle hs.le) (abs_nonneg (v k)))
      (by positivity) hB
    have hprod := mul_le_mul h1' hk (heatKernel_nonneg hs _) (by positivity)
    calc |ψ w| * (|(w - (x + t₀ • v)) k| / s) * heatKernel m s (w - (x + t₀ • v)) * |v k|
        = |ψ w| * (|w k - (x + t₀ • v) k| / s * |v k|) * heatKernel m s (w - (x + t₀ • v)) := by
          simp only [Pi.sub_apply]; ring
      _ ≤ _ := hprod
      _ = _ := by ring
  have hsum_int : ∫ w : Fin m → ℝ,
      ∑ k : Fin m, ψ w * ((w - (x + t₀ • v)) k / s) * heatKernel m s (w - (x + t₀ • v)) * v k =
      ∑ k : Fin m, (∫ w : Fin m → ℝ,
        ψ w * ((w - (x + t₀ • v)) k / s) * heatKernel m s (w - (x + t₀ • v))) * v k := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
    refine Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  rw [← hsum_int]
  congr 1; ext w
  rw [zero_add, mul_one, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_heatSemigroup_time {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (x : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ heatSemigroup m ψ t x)
      (heatWeighted m ψ
        (fun u y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)) s₀ x) s₀ := by
  have h1 := hasDerivAt_heatWeighted_time hψ_meas hB hψ_bdd hs₀ x
    (P := fun _ _ ↦ 1) (dP := fun _ _ ↦ 0) (fun _ _ ↦ measurable_const) measurable_const
    (fun t _ _ ↦ hasDerivAt_const t (1 : ℝ)) (A := 1) (r := 0) zero_le_one
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp only [abs_zero]; positivity)
  have heq_lhs : (fun t : ℝ ↦ heatWeighted m ψ (fun _ _ ↦ 1) t x) =
      fun t : ℝ ↦ heatSemigroup m ψ t x := by
    ext t; simp [heatWeighted_def, heatSemigroup_def]
  rw [heq_lhs] at h1
  convert h1 using 1
  simp_rw [heatWeighted_def]; congr 1; ext w; ring

private lemma hasDerivAt_heatGrad_dir {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {B : ℝ} (hB : 0 ≤ B) (hψ_bdd : ∀ w, |ψ w| ≤ B)
    {s : ℝ} (hs : 0 < s) (x v : Fin m → ℝ) (t₀ : ℝ) (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ heatWeighted m ψ (fun u y ↦ y i / u) s (x + t • v))
      (∑ j : Fin m, heatWeighted m ψ
        (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0) s (x + t₀ • v) * v j) t₀ := by
  have hA : 0 ≤ max (1 / s) (|v i| / s) := by positivity
  have hPm : Measurable (fun y : Fin m → ℝ ↦ y i / s) := by fun_prop
  have h1 := hasDerivAt_heatWeighted_dir hψ_meas hB hψ_bdd hs x v t₀
    (P := fun u y ↦ y i / u) (dP := fun u _ ↦ -v i / u) hPm measurable_const
    (fun t w ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ (w i - (x i + r * v i)) / s) (-v i / s) t := by
        have hm : HasDerivAt (fun r : ℝ ↦ r * v i) (v i) t := by
          simpa using (hasDerivAt_id t).mul_const (v i)
        have hsub := (hasDerivAt_const t (w i)).sub ((hasDerivAt_const t (x i)).add hm)
        convert hsub.div_const s using 1; ring
      simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlin)
    (A := max (1 / s) (|v i| / s)) (r := 1) hA
    (fun y ↦ by
      rw [abs_div, abs_of_pos hs, div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul (le_max_left _ _) (abs_le_one_add_sum_pow_one y i) (abs_nonneg _) hA)
    (fun y ↦ by
      rw [abs_div, abs_neg, abs_of_pos hs]
      have h1' : (1 : ℝ) ≤ 1 + ∑ j : Fin m, |y j| ^ 2 := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ sq_nonneg |y j|]
      calc |v i| / s = (|v i| / s) * 1 := (mul_one _).symm
        _ ≤ max (1 / s) (|v i| / s) * (1 + ∑ j : Fin m, |y j| ^ 2) :=
            mul_le_mul (le_max_right _ _) h1' zero_le_one hA)
  convert h1 using 1
  simp_rw [heatWeighted_def]
  have hint (j : Fin m) : Integrable (fun w : Fin m → ℝ ↦
      ψ w * ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
        if i = j then 1 / s else 0) * heatKernel m s (w - (x + t₀ • v)) * v j) := by
    let x₀ := x + t₀ • v
    have hdom := (integrable_dom_poly (b := 1 / (4 * s)) (by positivity) 2 x₀).const_mul
      (B * (max (1 / s ^ 2) (1 / s) * |v j|) *
        ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (1 / s)) ^ m)
    have hsub : Measurable (fun w : Fin m → ℝ ↦ w - x₀) := measurable_id.sub measurable_const
    have hm1 : Measurable (fun w : Fin m → ℝ ↦
        (w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0) :=
      ((((measurable_pi_apply i).comp hsub).mul
        ((measurable_pi_apply j).comp hsub)).div_const _).sub measurable_const
    have hmeas : AEStronglyMeasurable (fun w : Fin m → ℝ ↦
        ψ w * ((w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0) *
          heatKernel m s (w - x₀) * v j) volume :=
      ((hψ_meas.mul hm1.aestronglyMeasurable).mul
        ((measurable_heatKernel hs).comp hsub).aestronglyMeasurable).mul aestronglyMeasurable_const
    refine Integrable.mono' hdom hmeas (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
    have hk := heatKernel_le_dom hs (by linarith : s / 2 ≤ s) le_rfl (x := x₀) (x₀ := x₀) (w := w)
      (fun _ ↦ by simp)
    have hp : |(w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0| ≤
        max (1 / s ^ 2) (1 / s) * (1 + ∑ k : Fin m, |w k - x₀ k| ^ 2) := by
      have habs : |(w - x₀) i * (w - x₀) j| ≤ ∑ k : Fin m, |w k - x₀ k| ^ 2 :=
        abs_mul_le_sum_sq (w - x₀) i j
      have h1' : |(w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0| ≤
          |(w - x₀) i * (w - x₀) j| / s ^ 2 + 1 / s := by
        calc _ ≤ |(w - x₀) i * (w - x₀) j / s ^ 2| + |if i = j then 1 / s else 0| := abs_sub _ _
          _ ≤ |(w - x₀) i * (w - x₀) j| / s ^ 2 + 1 / s := by
              rw [abs_div, abs_pow, abs_of_pos hs]
              refine add_le_add le_rfl ?_
              split_ifs <;> simp [abs_of_pos hs, hs.le]
      have h2' : |(w - x₀) i * (w - x₀) j| / s ^ 2 ≤
          max (1 / s ^ 2) (1 / s) * ∑ k : Fin m, |w k - x₀ k| ^ 2 := by
        rw [div_eq_mul_inv, mul_comm, ← one_div]
        exact mul_le_mul (le_max_left _ _) habs (abs_nonneg _) (by positivity)
      have h3' : 1 / s ≤ max (1 / s ^ 2) (1 / s) * 1 := by rw [mul_one]; exact le_max_right _ _
      linarith
    have h1' := mul_le_mul (hψ_bdd w) (mul_le_mul_of_nonneg_right hp (abs_nonneg (v j)))
      (by positivity) hB
    have hprod := mul_le_mul h1' hk (heatKernel_nonneg hs _) (by positivity)
    calc |ψ w| * |(w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0| *
            heatKernel m s (w - x₀) * |v j|
        = |ψ w| * (|(w - x₀) i * (w - x₀) j / s ^ 2 - if i = j then 1 / s else 0| * |v j|) *
            heatKernel m s (w - x₀) := by ring
      _ ≤ _ := hprod
      _ = _ := by ring
  have hsum_int : ∫ w : Fin m → ℝ, ∑ j : Fin m,
      ψ w * ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
        if i = j then 1 / s else 0) * heatKernel m s (w - (x + t₀ • v)) * v j =
      ∑ j : Fin m, (∫ w : Fin m → ℝ,
        ψ w * ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
          if i = j then 1 / s else 0) * heatKernel m s (w - (x + t₀ • v))) * v j := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
    refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  rw [← hsum_int]
  congr 1; ext w
  have hinner : ∑ j : Fin m,
      ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
        if i = j then 1 / s else 0) * v j =
      -v i / s + (∑ j : Fin m, ((w - (x + t₀ • v)) j / s) * v j) *
        ((w - (x + t₀ • v)) i / s) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_mul]
    have hite : ∑ j : Fin m, (if i = j then 1 / s else 0) * v j = v i / s := by
      rw [Finset.sum_eq_single i]
      · simp [div_eq_mul_inv, mul_comm]
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hite]
    have hmain : ∑ j : Fin m, (w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 * v j =
        ∑ j : Fin m, (w - (x + t₀ • v)) j / s * v j * ((w - (x + t₀ • v)) i / s) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmain]; ring
  calc ∑ j : Fin m, ψ w * ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
          if i = j then 1 / s else 0) * heatKernel m s (w - (x + t₀ • v)) * v j
      = ψ w * (∑ j : Fin m, ((w - (x + t₀ • v)) i * (w - (x + t₀ • v)) j / s ^ 2 -
          if i = j then 1 / s else 0) * v j) * heatKernel m s (w - (x + t₀ • v)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by rw [hinner]

/-- Exact spatial directional derivative of `coleHopfPotential`. -/
theorem hasDerivAt_coleHopfPotential_dir {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ} (ha : 0 < a)
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s : ℝ} (hs : 0 < s) (x v : Fin m → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ coleHopfPotential m ψ s (x + t • v))
      (∑ k : Fin m, coleHopfGrad m ψ s (x + t₀ • v) k * v k) t₀ := by
  have hB : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hψ_abs : ∀ w, |ψ w| ≤ max |a| |b| := fun w ↦ abs_le_max_of_Icc (hψ_bdd w)
  have hU_pos : 0 < heatSemigroup m ψ s (x + t₀ • v) :=
    lt_of_lt_of_le ha (heatSemigroup_bounds hψ_meas hψ_bdd hs _).1
  have hU_d := hasDerivAt_heatSemigroup_dir hψ_meas hB hψ_abs hs x v t₀
  have hlog : HasDerivAt (fun t : ℝ ↦ coleHopfPotential m ψ s (x + t • v))
      (-((∑ k : Fin m, heatWeighted m ψ (fun u y ↦ y k / u) s (x + t₀ • v) * v k) /
        heatSemigroup m ψ s (x + t₀ • v))) t₀ :=
    (hU_d.log hU_pos.ne').neg
  convert hlog using 1
  simp_rw [coleHopfGrad_def, div_mul_eq_mul_div, ← Finset.sum_div, neg_mul,
    Finset.sum_neg_distrib, neg_div]

/-- Exact variance-time derivative of `coleHopfPotential`. -/
theorem hasDerivAt_coleHopfPotential_time {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ} (ha : 0 < a)
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s₀ : ℝ} (hs₀ : 0 < s₀) (x : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ coleHopfPotential m ψ t x) (coleHopfTimeDeriv m ψ s₀ x) s₀ := by
  have hB : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hψ_abs : ∀ w, |ψ w| ≤ max |a| |b| := fun w ↦ abs_le_max_of_Icc (hψ_bdd w)
  have hU_pos : 0 < heatSemigroup m ψ s₀ x :=
    lt_of_lt_of_le ha (heatSemigroup_bounds hψ_meas hψ_bdd hs₀ x).1
  have hU_d := hasDerivAt_heatSemigroup_time hψ_meas hB hψ_abs hs₀ x
  have hlog : HasDerivAt (fun t : ℝ ↦ coleHopfPotential m ψ t x)
      (-(heatWeighted m ψ (fun u y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u))
        s₀ x / heatSemigroup m ψ s₀ x)) s₀ :=
    (hU_d.log hU_pos.ne').neg
  convert hlog using 1
  rw [coleHopfTimeDeriv_def, neg_div]

/-- Exact spatial directional derivative of `coleHopfGrad`. -/
theorem hasDerivAt_coleHopfGrad_dir {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ} (ha : 0 < a)
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s : ℝ} (hs : 0 < s) (x v : Fin m → ℝ) (t₀ : ℝ)
    (i : Fin m) :
    HasDerivAt (fun t : ℝ ↦ coleHopfGrad m ψ s (x + t • v) i)
      (∑ j : Fin m, coleHopfHess m ψ s (x + t₀ • v) i j * v j) t₀ := by
  have hB : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have hψ_abs : ∀ w, |ψ w| ≤ max |a| |b| := fun w ↦ abs_le_max_of_Icc (hψ_bdd w)
  have hU_pos : 0 < heatSemigroup m ψ s (x + t₀ • v) :=
    lt_of_lt_of_le ha (heatSemigroup_bounds hψ_meas hψ_bdd hs _).1
  have hU_d := hasDerivAt_heatSemigroup_dir hψ_meas hB hψ_abs hs x v t₀
  have hG_d := (hasDerivAt_heatGrad_dir hψ_meas hB hψ_abs hs x v t₀ i).neg
  have hdiv : HasDerivAt (fun t : ℝ ↦ coleHopfGrad m ψ s (x + t • v) i)
      ((-(∑ j : Fin m, heatWeighted m ψ
          (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0) s (x + t₀ • v) * v j) *
          heatSemigroup m ψ s (x + t₀ • v) -
        (-heatWeighted m ψ (fun u y ↦ y i / u) s (x + t₀ • v)) *
          (∑ j : Fin m, heatWeighted m ψ (fun u y ↦ y j / u) s (x + t₀ • v) * v j)) /
        (heatSemigroup m ψ s (x + t₀ • v)) ^ 2) t₀ :=
    hG_d.div hU_d hU_pos.ne'
  convert hdiv using 1
  simp_rw [coleHopfHess_def, coleHopfGrad_def]
  set U := heatSemigroup m ψ s (x + t₀ • v)
  set Gi := heatWeighted m ψ (fun u y ↦ y i / u) s (x + t₀ • v)
  have hU_ne : U ≠ 0 := hU_pos.ne'
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have hterm1 : ∑ j : Fin m,
      -(heatWeighted m ψ (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0)
        s (x + t₀ • v)) / U * v j =
      -(∑ j : Fin m, heatWeighted m ψ
        (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0) s (x + t₀ • v) * v j) / U := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, neg_mul, Finset.sum_neg_distrib]
  have hterm2 : ∑ j : Fin m,
      (-Gi / U * (-heatWeighted m ψ (fun u y ↦ y j / u) s (x + t₀ • v) / U)) * v j =
      (Gi * ∑ j : Fin m, heatWeighted m ψ (fun u y ↦ y j / u) s (x + t₀ • v) * v j) / U ^ 2 := by
    simp_rw [div_mul_div_comm, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm1, hterm2]
  field_simp [hU_ne]
  ring

/-! ### 3. Modular Uniform Higher-Derivative and Taylor Remainder Bounds -/

private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {c d M : ℝ}
    (hf : ∀ t ∈ uIcc c d, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ uIcc c d, |f' t| ≤ M) :
    |f d - f c| ≤ M * |d - c| := by
  rcases eq_or_ne c d with rfl | hne
  · simp
  · have hlt : min c d < max c d := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, h]
      · simp [min_eq_right h.le, max_eq_left h.le, h]
    have hcont : ContinuousOn f (Icc (min c d) (max c d)) :=
      fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (Ioo (min c d) (max c d)) :=
      fun t ht ↦ (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hderiv : deriv f ξ = f' ξ := (hf ξ (Ioo_subset_Icc_self hξ)).deriv
    rw [hderiv] at hslope
    have hdiff_ne : max c d - min c d ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : f (max c d) - f (min c d) = f' ξ * (max c d - min c d) := by
      field_simp [hdiff_ne] at hslope; linarith
    have habs_sub : |f d - f c| = |f (max c d) - f (min c d)| := by
      rcases le_total c d with h | h
      · simp [max_eq_right h, min_eq_left h]
      · rw [max_eq_left h, min_eq_right h, abs_sub_comm]
    have habs_cd : |d - c| = max c d - min c d := by
      rcases le_total c d with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h, min_eq_left h]
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h, min_eq_right h]; ring
    rw [habs_sub, hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt), ← habs_cd]
    exact mul_le_mul_of_nonneg_right (hb ξ (Ioo_subset_Icc_self hξ)) (abs_nonneg _)

private lemma abs_sum_sq_div_sub_inv_le {m : ℕ} {u c : ℝ} (hc : 0 < c) (hcu : c ≤ u)
    (y : Fin m → ℝ) :
    |∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)| ≤
      (1 / c ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / c) := by
  have hu : 0 < u := lt_of_lt_of_le hc hcu
  calc _ ≤ ∑ k : Fin m, (|y k| ^ 2 / u ^ 2 + 1 / u) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          calc |(y k) ^ 2 / u ^ 2 - 1 / u| ≤ |(y k) ^ 2 / u ^ 2| + |1 / u| := abs_sub _ _
            _ = |y k| ^ 2 / u ^ 2 + 1 / u := by
                rw [abs_div, abs_div, abs_pow, abs_pow, abs_one, abs_of_pos hu])
    _ = (∑ k : Fin m, |y k| ^ 2) / u ^ 2 + (m : ℝ) * (1 / u) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (∑ k : Fin m, |y k| ^ 2) / c ^ 2 + (m : ℝ) * (1 / c) :=
        add_le_add
          (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            (pow_le_pow_left₀ hc.le hcu 2))
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one hc hcu)
            (Nat.cast_nonneg m))
    _ = _ := by ring

private lemma abs_sum_deriv_sq_div_le {m : ℕ} {u c : ℝ} (hc : 0 < c) (hcu : c ≤ u)
    (y : Fin m → ℝ) :
    |∑ k : Fin m, (-2 * (y k) ^ 2 / u ^ 3 + 1 / u ^ 2)| ≤
      (2 / c ^ 3) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / c ^ 2) := by
  have hu : 0 < u := lt_of_lt_of_le hc hcu
  calc _ ≤ ∑ k : Fin m, (2 * |y k| ^ 2 / u ^ 3 + 1 / u ^ 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          calc |-2 * (y k) ^ 2 / u ^ 3 + 1 / u ^ 2|
              ≤ |-2 * (y k) ^ 2 / u ^ 3| + |1 / u ^ 2| := abs_add_le _ _
            _ = 2 * |y k| ^ 2 / u ^ 3 + 1 / u ^ 2 := by
                rw [abs_div, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_pow, abs_pow, abs_pow, abs_one, abs_of_pos hu])
    _ = 2 * (∑ k : Fin m, |y k| ^ 2) / u ^ 3 + (m : ℝ) * (1 / u ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 * (∑ k : Fin m, |y k| ^ 2) / c ^ 3 + (m : ℝ) * (1 / c ^ 2) :=
        add_le_add
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ hc.le hcu 3))
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hc.le hcu 2))
            (Nat.cast_nonneg m))
    _ = _ := by ring

/-- Uniform bound on `∂_t heatWeighted(y_k / t)`. -/
private lemma hasDerivAt_heatGrad_time_bound {m : ℕ} {δ S B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_abs : ∀ w, |ψ w| ≤ B)
    {t : ℝ} (ht : t ∈ Icc δ S) (x : Fin m → ℝ) (k : Fin m) :
    ∃ g' : ℝ, HasDerivAt (fun u : ℝ ↦ heatWeighted m ψ (fun r y ↦ y k / r) u x) g' t ∧
      |g'| ≤ B * ((1 / δ ^ 2 + (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2)) *
        (m + 1 : ℝ)) *
        ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        ∫ z : Fin m → ℝ, (1 + ∑ l : Fin m, |z l| ^ 3) *
          ∏ l : Fin m, Real.exp (-(1 / (4 * S)) * (z l) ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hδ ht.1
  have hd_meas : Measurable (fun y : Fin m → ℝ ↦ -(y k / t ^ 2)) := by fun_prop
  have hA : 0 ≤ max (2 / t) (4 / t ^ 2) := by positivity
  have hd := hasDerivAt_heatWeighted_time hψ_meas hB hψ_abs ht_pos x
    (P := fun r y ↦ y k / r) (dP := fun r y ↦ -(y k / r ^ 2))
    (fun r _ ↦ by fun_prop) hd_meas
    (fun u hu y ↦ by
      have hinv := ((hasDerivAt_id u).inv hu.ne').const_mul (y k)
      have hfn : (fun r : ℝ ↦ y k * r⁻¹) = fun r : ℝ ↦ y k / r := by
        ext r; rw [div_eq_mul_inv]
      change HasDerivAt (fun r : ℝ ↦ y k * r⁻¹) _ u at hinv
      rw [hfn] at hinv
      convert hinv using 1; simp only [id_eq]; ring)
    (A := max (2 / t) (4 / t ^ 2)) (r := 1) hA
    (fun u hu y ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le (half_pos ht_pos) hu.1
      rw [abs_div, abs_of_pos hu_pos]
      calc |y k| / u ≤ |y k| / (t / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (half_pos ht_pos) hu.1
        _ = (2 / t) * |y k| := by ring
        _ ≤ max (2 / t) (4 / t ^ 2) * (1 + ∑ j : Fin m, |y j| ^ 1) :=
            mul_le_mul (le_max_left _ _) (abs_le_one_add_sum_pow_one y k) (abs_nonneg _) hA)
    (fun u hu y ↦ by
      have hu_pos : 0 < u := lt_of_lt_of_le (half_pos ht_pos) hu.1
      rw [abs_neg, abs_div, abs_pow, abs_of_pos hu_pos]
      have h1 : |y k| ≤ 1 + ∑ j : Fin m, |y j| ^ 3 := by
        have h := Finset.single_le_sum (f := fun j : Fin m ↦ |y j| ^ 3)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k)
        have hp : |y k| ≤ |y k| ^ 3 + 1 := by
          simpa using abs_pow_le_higher (u := y k) (p := 1) (q := 3) (by omega)
        linarith
      calc |y k| / u ^ 2 ≤ |y k| / (t / 2) ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (pow_le_pow_left₀ (half_pos ht_pos).le hu.1 2)
        _ = (4 / t ^ 2) * |y k| := by ring
        _ ≤ max (2 / t) (4 / t ^ 2) * (1 + ∑ j : Fin m, |y j| ^ 3) :=
            mul_le_mul (le_max_right _ _) h1 (abs_nonneg _) hA)
  refine ⟨_, hd, ?_⟩
  let A_st : ℝ := (1 / δ ^ 2 + (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2)) * (m + 1 : ℝ)
  refine abs_heatWeighted_le hB hψ_abs (A := A_st) (r := 3) (by dsimp only [A_st]; positivity) hδ
    (fun u hu y ↦ ?_) ht x
  have hu_pos : 0 < u := lt_of_lt_of_le hδ hu.1
  have h1 : |-(y k / u ^ 2)| ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
    rw [abs_neg, abs_div, abs_pow, abs_of_pos hu_pos]
    have hle : |y k| ≤ 1 + ∑ l : Fin m, |y l| ^ 3 := by
      have h := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
        (fun _ _ ↦ by positivity) (Finset.mem_univ k)
      linarith [show |y k| ≤ |y k| ^ 3 + 1 by
        simpa using abs_pow_le_higher (u := y k) (p := 1) (q := 3) (by omega)]
    calc |y k| / u ^ 2 ≤ |y k| / δ ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (pow_le_pow_left₀ hδ.le hu.1 2)
      _ = (1 / δ ^ 2) * |y k| := by ring
      _ ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have h2 : |((1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)) * (y k / u)| ≤
      (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_of_pos hu_pos]
    have hsum : |∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)| * (|y k| / u) ≤
        ∑ j : Fin m, (|y j| ^ 2 * |y k| / u ^ 3 + |y k| / u ^ 2) := by
      calc _ ≤ (∑ j : Fin m, (|y j| ^ 2 / u ^ 2 + 1 / u)) * (|y k| / u) := by
            refine mul_le_mul_of_nonneg_right
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
              (by positivity)
            calc |(y j) ^ 2 / u ^ 2 - 1 / u| ≤ |(y j) ^ 2 / u ^ 2| + |1 / u| := abs_sub _ _
              _ = |y j| ^ 2 / u ^ 2 + 1 / u := by
                  rw [abs_div, abs_div, abs_pow, abs_pow, abs_one, abs_of_pos hu_pos]
        _ = ∑ j : Fin m, ((|y j| ^ 2 / u ^ 2 + 1 / u) * (|y k| / u)) := Finset.sum_mul _ _ _
        _ = ∑ j : Fin m, (|y j| ^ 2 * |y k| / u ^ 3 + |y k| / u ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm (j : Fin m) : |y j| ^ 2 * |y k| / u ^ 3 + |y k| / u ^ 2 ≤
        (1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
      have hc : |y j| ^ 2 * |y k| ≤ ∑ l : Fin m, |y l| ^ 3 := by
        simpa [sq] using abs_mul3_le_sum_cube y j j k
      have hk1 : |y k| ≤ 1 + ∑ l : Fin m, |y l| ^ 3 := by
        have h := Finset.single_le_sum (f := fun l : Fin m ↦ |y l| ^ 3)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k)
        linarith [show |y k| ≤ |y k| ^ 3 + 1 by
          simpa using abs_pow_le_higher (u := y k) (p := 1) (q := 3) (by omega)]
      have ht1 : |y j| ^ 2 * |y k| / u ^ 3 ≤ (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
        calc |y j| ^ 2 * |y k| / u ^ 3 ≤ |y j| ^ 2 * |y k| / δ ^ 3 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_left₀ hδ.le hu.1 3)
          _ = (1 / δ ^ 3) * (|y j| ^ 2 * |y k|) := by ring
          _ ≤ (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 3) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have ht2 : |y k| / u ^ 2 ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
        calc |y k| / u ^ 2 ≤ |y k| / δ ^ 2 :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
                (pow_le_pow_left₀ hδ.le hu.1 2)
          _ = (1 / δ ^ 2) * |y k| := by ring
          _ ≤ (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) :=
              mul_le_mul_of_nonneg_left hk1 (by positivity)
      linarith
    have hsum2 := hsum.trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum2
    have hnn : 0 ≤ 1 + ∑ l : Fin m, |y l| ^ 3 := by positivity
    calc (1 / 2 : ℝ) * |∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)| * (|y k| / u)
        = (1 / 2 : ℝ) * (|∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)| * (|y k| / u)) := by ring
      _ ≤ (1 / 2 : ℝ) * ((m : ℝ) * ((1 / δ ^ 3 + 1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3))) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 3) := by
          ring
  have htot := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfac : 1 / δ ^ 2 + (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2) ≤ A_st := by
    dsimp only [A_st]
    nlinarith [show 0 ≤ 1 / δ ^ 2 + (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2) by positivity]
  have hnn : 0 ≤ 1 + ∑ l : Fin m, |y l| ^ 3 := by positivity
  nlinarith

/-- Uniform bound on `∂_t heatWeighted((1/2) ∑_k (y_k^2 / t^2 - 1 / t))`. -/
private lemma hasDerivAt_heatTime_time_bound {m : ℕ} {δ S B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) (hψ_abs : ∀ w, |ψ w| ≤ B)
    {t : ℝ} (ht : t ∈ Icc δ S) (x : Fin m → ℝ) :
    ∃ q' : ℝ, HasDerivAt
        (fun u : ℝ ↦ heatWeighted m ψ
          (fun r y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / r ^ 2 - 1 / r)) u x) q' t ∧
      |q'| ≤ B * ((m + 1 : ℝ) ^ 2 * (1 / δ ^ 4 + 2 / δ ^ 3 + 1 / δ ^ 2)) *
        ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m *
        ∫ z : Fin m → ℝ, (1 + ∑ l : Fin m, |z l| ^ 4) *
          ∏ l : Fin m, Real.exp (-(1 / (4 * S)) * (z l) ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le hδ ht.1
  let P : ℝ → (Fin m → ℝ) → ℝ := fun r y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / r ^ 2 - 1 / r)
  let dP : ℝ → (Fin m → ℝ) → ℝ :=
    fun r y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, (-2 * (y k) ^ 2 / r ^ 3 + 1 / r ^ 2)
  have hPm (r : ℝ) (_ : r > 0) : Measurable (P r) := by dsimp only [P]; fun_prop
  have hdPm : Measurable (dP t) := by dsimp only [dP]; fun_prop
  let A_loc : ℝ := (m + 1 : ℝ) ^ 2 * (8 / t ^ 3 + 4 / t ^ 2 + 2 / t)
  have hA_loc : 0 ≤ A_loc := by dsimp only [A_loc]; positivity
  have hm_le : (m : ℝ) ≤ (m + 1 : ℝ) := by linarith
  have hm1_ge : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1_sq : (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by nlinarith [hm1_ge]
  have hd := hasDerivAt_heatWeighted_time hψ_meas hB hψ_abs ht_pos x (P := P) (dP := dP)
    hPm hdPm
    (fun u hu y ↦ by
      have hterm (k : Fin m) : HasDerivAt (fun r : ℝ ↦ (y k) ^ 2 / r ^ 2 - 1 / r)
          (-2 * (y k) ^ 2 / u ^ 3 + 1 / u ^ 2) u := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (y k) ^ 2 / r ^ 2) (-2 * (y k) ^ 2 / u ^ 3) u := by
          have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by
            simpa using hasDerivAt_pow 2 u
          have hi := (hp.inv (by positivity : u ^ 2 ≠ 0)).const_mul ((y k) ^ 2)
          have hfn : (fun r : ℝ ↦ (y k) ^ 2 * (r ^ 2)⁻¹) = fun r : ℝ ↦ (y k) ^ 2 / r ^ 2 := by
            ext r; rw [div_eq_mul_inv]
          change HasDerivAt (fun r : ℝ ↦ (y k) ^ 2 * (r ^ 2)⁻¹) _ u at hi
          rw [hfn] at hi
          convert hi using 1; field_simp [hu.ne']
        have h2 : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / u ^ 2)) u := by
          have hi := (hasDerivAt_id u).inv hu.ne'
          have hfn : (fun r : ℝ ↦ r⁻¹) = fun r : ℝ ↦ 1 / r := by ext r; rw [one_div]
          change HasDerivAt (fun r : ℝ ↦ r⁻¹) _ u at hi
          rw [hfn] at hi
          convert hi using 1; simp only [id_eq]; ring
        convert h1.sub h2 using 1; ring
      exact (HasDerivAt.fun_sum fun k _ ↦ hterm k).const_mul (1 / 2 : ℝ))
    (A := A_loc) (r := 2) hA_loc
    (fun u hu y ↦ by
      dsimp only [P]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := abs_sum_sq_div_sub_inv_le (half_pos ht_pos) hu.1 y
      have h2 : (1 / 2 : ℝ) * ((1 / (t / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) +
          (m : ℝ) * (1 / (t / 2))) ≤ A_loc * (1 + ∑ k : Fin m, |y k| ^ 2) := by
        have hS : 0 ≤ ∑ k : Fin m, |y k| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1' : 2 / t ^ 2 ≤ A_loc := by
          dsimp only [A_loc]
          calc 2 / t ^ 2 ≤ 1 * (8 / t ^ 3 + 4 / t ^ 2 + 2 / t) := by
                rw [one_mul]; linarith [show 0 ≤ 8 / t ^ 3 by positivity,
                  show 0 ≤ 2 / t ^ 2 by positivity, show 0 ≤ 2 / t by positivity,
                  show 4 / t ^ 2 = 2 * (2 / t ^ 2) by ring]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hm1_ge.trans hm1_sq) (by positivity)
        have h2' : (m : ℝ) / t ≤ A_loc := by
          dsimp only [A_loc]
          calc (m : ℝ) / t = (m : ℝ) * (1 / t) := by ring
            _ ≤ (m + 1 : ℝ) ^ 2 * (8 / t ^ 3 + 4 / t ^ 2 + 2 / t) :=
                mul_le_mul (hm_le.trans hm1_sq)
                  (by linarith [show 0 ≤ 8 / t ^ 3 by positivity, show 0 ≤ 4 / t ^ 2 by positivity,
                    show 0 ≤ 1 / t by positivity, show 2 / t = 2 * (1 / t) by ring])
                  (by positivity) (by positivity)
        calc (1 / 2 : ℝ) * ((1 / (t / 2) ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / (t / 2)))
            = (2 / t ^ 2) * (∑ k : Fin m, |y k| ^ 2) + ((m : ℝ) / t) * 1 := by ring
          _ ≤ A_loc * (∑ k : Fin m, |y k| ^ 2) + A_loc * 1 :=
              add_le_add (mul_le_mul_of_nonneg_right h1' hS)
                (mul_le_mul_of_nonneg_right h2' zero_le_one)
          _ = A_loc * (1 + ∑ k : Fin m, |y k| ^ 2) := by ring
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
    (fun u hu y ↦ by
      dsimp only [dP]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 := abs_sum_deriv_sq_div_le (half_pos ht_pos) hu.1 y
      have hsq : ∑ k : Fin m, |y k| ^ 2 ≤ (m + 1 : ℝ) * (1 + ∑ k : Fin m, |y k| ^ 4) := by
        linarith [sum_pow_le_higher y (p := 2) (q := 4) (by omega)]
      have hS4 : 0 ≤ 1 + ∑ k : Fin m, |y k| ^ 4 := by positivity
      have h2 : (1 / 2 : ℝ) * ((2 / (t / 2) ^ 3) * (∑ k : Fin m, |y k| ^ 2) +
          (m : ℝ) * (1 / (t / 2) ^ 2)) ≤ A_loc * (1 + ∑ k : Fin m, |y k| ^ 4) := by
        have hS4_ge' : (1 : ℝ) ≤ 1 + ∑ k : Fin m, |y k| ^ 4 := by
          linarith [show 0 ≤ ∑ k : Fin m, |y k| ^ 4 by positivity]
        calc (1 / 2 : ℝ) * ((2 / (t / 2) ^ 3) * (∑ k : Fin m, |y k| ^ 2) +
              (m : ℝ) * (1 / (t / 2) ^ 2))
            = (8 / t ^ 3) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (2 / t ^ 2) * 1 := by ring
          _ ≤ (8 / t ^ 3) * ((m + 1 : ℝ) * (1 + ∑ k : Fin m, |y k| ^ 4)) +
              (m : ℝ) * (2 / t ^ 2) * (1 + ∑ k : Fin m, |y k| ^ 4) :=
              add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
                (mul_le_mul_of_nonneg_left hS4_ge' (by positivity))
          _ = ((m + 1 : ℝ) * (8 / t ^ 3) + (m : ℝ) * (2 / t ^ 2)) *
              (1 + ∑ k : Fin m, |y k| ^ 4) := by ring
          _ ≤ A_loc * (1 + ∑ k : Fin m, |y k| ^ 4) := by
              refine mul_le_mul_of_nonneg_right ?_ hS4
              dsimp only [A_loc]
              calc (m + 1 : ℝ) * (8 / t ^ 3) + (m : ℝ) * (2 / t ^ 2)
                  ≤ (m + 1 : ℝ) ^ 2 * (8 / t ^ 3) + (m + 1 : ℝ) ^ 2 * (4 / t ^ 2) :=
                    add_le_add (mul_le_mul_of_nonneg_right hm1_sq (by positivity))
                      (mul_le_mul (hm_le.trans hm1_sq)
                        (by linarith [show 0 ≤ 2 / t ^ 2 by positivity,
                          show 4 / t ^ 2 = 2 * (2 / t ^ 2) by ring])
                        (by positivity) (by positivity))
                _ ≤ (m + 1 : ℝ) ^ 2 * (8 / t ^ 3 + 4 / t ^ 2 + 2 / t) := by
                    linarith [show 0 ≤ (m + 1 : ℝ) ^ 2 * (2 / t) by positivity]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
  refine ⟨_, hd, ?_⟩
  let A_tt : ℝ := (m + 1 : ℝ) ^ 2 * (1 / δ ^ 4 + 2 / δ ^ 3 + 1 / δ ^ 2)
  refine abs_heatWeighted_le hB hψ_abs (A := A_tt) (r := 4) (by dsimp only [A_tt]; positivity) hδ
    (fun u hu y ↦ ?_) ht x
  have hS4 : 0 ≤ 1 + ∑ l : Fin m, |y l| ^ 4 := by positivity
  have hS4_ge : (1 : ℝ) ≤ 1 + ∑ l : Fin m, |y l| ^ 4 := by
    linarith [show 0 ≤ ∑ l : Fin m, |y l| ^ 4 by positivity]
  have hsq : ∑ k : Fin m, |y k| ^ 2 ≤ (m + 1 : ℝ) * (1 + ∑ l : Fin m, |y l| ^ 4) := by
    linarith [sum_pow_le_higher y (p := 2) (q := 4) (by omega)]
  have h1 : |dP u y| ≤ (m + 1 : ℝ) ^ 2 * (1 / δ ^ 3 + (1 / 2 : ℝ) / δ ^ 2) *
      (1 + ∑ l : Fin m, |y l| ^ 4) := by
    dsimp only [dP]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum := abs_sum_deriv_sq_div_le hδ hu.1 y
    calc (1 / 2 : ℝ) * |∑ k : Fin m, (-2 * (y k) ^ 2 / u ^ 3 + 1 / u ^ 2)|
        ≤ (1 / 2 : ℝ) * ((2 / δ ^ 3) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / δ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / δ ^ 3) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * ((1 / 2 : ℝ) / δ ^ 2) * 1 := by ring
      _ ≤ (1 / δ ^ 3) * ((m + 1 : ℝ) * (1 + ∑ l : Fin m, |y l| ^ 4)) +
          (m : ℝ) * ((1 / 2 : ℝ) / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 4) :=
          add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
            (mul_le_mul_of_nonneg_left hS4_ge (by positivity))
      _ = ((m + 1 : ℝ) * (1 / δ ^ 3) + (m : ℝ) * ((1 / 2 : ℝ) / δ ^ 2)) *
          (1 + ∑ l : Fin m, |y l| ^ 4) := by ring
      _ ≤ (m + 1 : ℝ) ^ 2 * (1 / δ ^ 3 + (1 / 2 : ℝ) / δ ^ 2) *
          (1 + ∑ l : Fin m, |y l| ^ 4) := by
          refine mul_le_mul_of_nonneg_right ?_ hS4
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hm1_sq (by positivity))
            (mul_le_mul_of_nonneg_right (hm_le.trans hm1_sq) (by positivity))
  have h2 : |((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)) * P u y| ≤
      (m + 1 : ℝ) ^ 2 * (1 / δ ^ 4 + 1 / δ ^ 3 + (1 / 2 : ℝ) / δ ^ 2) *
        (1 + ∑ l : Fin m, |y l| ^ 4) := by
    dsimp only [P]
    have hP_le : |(1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)| ≤
        (1 / 2 : ℝ) * ((1 / δ ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / δ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_sum_sq_div_sub_inv_le hδ hu.1 y) (by positivity)
    have hsq2 : (∑ k : Fin m, |y k| ^ 2) ^ 2 ≤ (m : ℝ) ^ 2 * (1 + ∑ l : Fin m, |y l| ^ 4) := by
      have hprod : (∑ i : Fin m, |y i| ^ 2) * (∑ j : Fin m, |y j| ^ 2) ≤
          ∑ i : Fin m, ∑ j : Fin m, (1 + ∑ l : Fin m, |y l| ^ 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ by linarith [abs_sq_mul_sq_le_sum_pow4 y i j]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprod
      nlinarith [sq_nonneg (∑ k : Fin m, |y k| ^ 2)]
    rw [abs_mul]
    have hmul := mul_le_mul hP_le hP_le (abs_nonneg _) (by positivity)
    have ht1 : (1 / δ ^ 4) * (∑ k : Fin m, |y k| ^ 2) ^ 2 ≤
        (m + 1 : ℝ) ^ 2 * (1 / δ ^ 4) * (1 + ∑ l : Fin m, |y l| ^ 4) := by
      have hm2 : (m : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2
      calc (1 / δ ^ 4) * (∑ k : Fin m, |y k| ^ 2) ^ 2
          ≤ (1 / δ ^ 4) * ((m : ℝ) ^ 2 * (1 + ∑ l : Fin m, |y l| ^ 4)) :=
            mul_le_mul_of_nonneg_left hsq2 (by positivity)
        _ = (m : ℝ) ^ 2 * ((1 / δ ^ 4) * (1 + ∑ l : Fin m, |y l| ^ 4)) := by ring
        _ ≤ (m + 1 : ℝ) ^ 2 * ((1 / δ ^ 4) * (1 + ∑ l : Fin m, |y l| ^ 4)) :=
            mul_le_mul_of_nonneg_right hm2 (by positivity)
        _ = _ := by ring
    have ht2 : 2 * (m : ℝ) * (1 / δ ^ 3) * (∑ k : Fin m, |y k| ^ 2) ≤
        2 * (m + 1 : ℝ) ^ 2 * (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 4) := by
      have hmm : (m : ℝ) * (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hm_le (by positivity)
      calc 2 * (m : ℝ) * (1 / δ ^ 3) * (∑ k : Fin m, |y k| ^ 2)
          ≤ 2 * (m : ℝ) * (1 / δ ^ 3) * ((m + 1 : ℝ) * (1 + ∑ l : Fin m, |y l| ^ 4)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (m : ℝ) * (m + 1 : ℝ) * (2 * (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 4)) := by ring
        _ ≤ (m + 1 : ℝ) ^ 2 * (2 * (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 4)) :=
            mul_le_mul_of_nonneg_right hmm (by positivity)
        _ = _ := by ring
    have ht3 : (m : ℝ) ^ 2 * (1 / δ ^ 2) ≤
        (m + 1 : ℝ) ^ 2 * (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 4) := by
      calc (m : ℝ) ^ 2 * (1 / δ ^ 2) = (m : ℝ) ^ 2 * (1 / δ ^ 2) * 1 := by ring
        _ ≤ (m + 1 : ℝ) ^ 2 * (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2)
              (by positivity)) hS4_ge zero_le_one (by positivity)
    calc _ ≤ (1 / 2 : ℝ) * ((1 / δ ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / δ)) *
            ((1 / 2 : ℝ) * ((1 / δ ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) * (1 / δ))) := hmul
      _ = (1 / 4 : ℝ) * ((1 / δ ^ 4) * (∑ k : Fin m, |y k| ^ 2) ^ 2 +
            2 * (m : ℝ) * (1 / δ ^ 3) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) ^ 2 * (1 / δ ^ 2)) := by
          ring
      _ ≤ (1 / 4 : ℝ) * ((m + 1 : ℝ) ^ 2 * (1 / δ ^ 4) * (1 + ∑ l : Fin m, |y l| ^ 4) +
            2 * (m + 1 : ℝ) ^ 2 * (1 / δ ^ 3) * (1 + ∑ l : Fin m, |y l| ^ 4) +
            (m + 1 : ℝ) ^ 2 * (1 / δ ^ 2) * (1 + ∑ l : Fin m, |y l| ^ 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) (by positivity)
      _ ≤ _ := by
          have hcoeff : (1 / 4 : ℝ) * (1 / δ ^ 4 + 2 / δ ^ 3 + 1 / δ ^ 2) ≤
              1 / δ ^ 4 + 1 / δ ^ 3 + (1 / 2 : ℝ) / δ ^ 2 := by
            have hhalf : (1 / 2 : ℝ) / δ ^ 2 = (1 / 2 : ℝ) * (1 / δ ^ 2) := by ring
            have h23 : 2 / δ ^ 3 = 2 * (1 / δ ^ 3) := by ring
            linarith [show 0 ≤ 1 / δ ^ 4 by positivity, show 0 ≤ 1 / δ ^ 3 by positivity,
              show 0 ≤ 1 / δ ^ 2 by positivity]
          calc _ = (m + 1 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (1 / δ ^ 4 + 2 / δ ^ 3 + 1 / δ ^ 2)) *
                  (1 + ∑ l : Fin m, |y l| ^ 4) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hS4
  calc _ ≤ |dP u y| + |((1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)) * P u y| :=
        abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = A_tt * (1 + ∑ l : Fin m, |y l| ^ 4) := by dsimp only [A_tt]; ring

/-- Spatial second-order Taylor remainder bound for `coleHopfPotential`, given uniform
spatial Hessian Lipschitz constant `L_hx`. -/
private lemma coleHopf_taylor_space {m : ℕ} {ψ : (Fin m → ℝ) → ℝ}
    (hψ_meas : AEStronglyMeasurable ψ volume) {a b : ℝ} (ha : 0 < a)
    (hψ_bdd : ∀ w, a ≤ ψ w ∧ ψ w ≤ b) {s : ℝ} (hs : 0 < s) {L_hx : ℝ} (hL_hx : 0 ≤ L_hx)
    (hHess_lip : ∀ x y : Fin m → ℝ, ∀ i j : Fin m,
      |coleHopfHess m ψ s x i j - coleHopfHess m ψ s y i j| ≤ L_hx * ∑ k : Fin m, |x k - y k|)
    (x Δx : Fin m → ℝ) :
    |coleHopfPotential m ψ s (x + Δx) - coleHopfPotential m ψ s x -
      (∑ k : Fin m, coleHopfGrad m ψ s x k * Δx k) -
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, coleHopfHess m ψ s x i j * Δx i * Δx j)| ≤
      L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := by
  let g (t : ℝ) : ℝ := coleHopfPotential m ψ s (x + t • Δx)
  let g1 (t : ℝ) : ℝ := ∑ k : Fin m, coleHopfGrad m ψ s (x + t • Δx) k * Δx k
  let g2 (t : ℝ) : ℝ := ∑ i : Fin m, ∑ j : Fin m, coleHopfHess m ψ s (x + t • Δx) i j * Δx i * Δx j
  let r (t : ℝ) : ℝ := g t - g 0 - g1 0 * t - (1 / 2 : ℝ) * g2 0 * t ^ 2
  let r1 (t : ℝ) : ℝ := g1 t - g1 0 - g2 0 * t
  let r2 (t : ℝ) : ℝ := g2 t - g2 0
  have hg_d (t : ℝ) : HasDerivAt g (g1 t) t :=
    hasDerivAt_coleHopfPotential_dir hψ_meas ha hψ_bdd hs x Δx t
  have hg1_d (t : ℝ) : HasDerivAt g1 (g2 t) t := by
    have hterm (i : Fin m) : HasDerivAt (fun u : ℝ ↦ coleHopfGrad m ψ s (x + u • Δx) i * Δx i)
        ((∑ j : Fin m, coleHopfHess m ψ s (x + t • Δx) i j * Δx j) * Δx i) t :=
      (hasDerivAt_coleHopfGrad_dir hψ_meas ha hψ_bdd hs x Δx t i).mul_const (Δx i)
    convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hr_d (t : ℝ) : HasDerivAt r (r1 t) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ g1 0 * u) (g1 0) t := by
      simpa using (hasDerivAt_id t).const_mul (g1 0)
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * g2 0 * u ^ 2) (g2 0 * t) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hp.const_mul ((1 / 2 : ℝ) * g2 0) using 1; ring
    convert (((hg_d t).sub_const (g 0)).sub h1).sub h2 using 1
  have hr1_d (t : ℝ) : HasDerivAt r1 (r2 t) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ g2 0 * u) (g2 0) t := by
      simpa using (hasDerivAt_id t).const_mul (g2 0)
    convert ((hg1_d t).sub_const (g1 0)).sub h1 using 1
  have hr2_bdd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |r2 t| ≤ L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := by
    have hdiff : r2 t = ∑ i : Fin m, ∑ j : Fin m,
        (coleHopfHess m ψ s (x + t • Δx) i j - coleHopfHess m ψ s x i j) * Δx i * Δx j := by
      dsimp only [r2, g2]
      rw [zero_smul, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]
    have hdist : ∑ k : Fin m, |(x + t • Δx) k - x k| ≤ ∑ k : Fin m, |Δx k| := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg (Δx k)]
    calc |∑ i : Fin m, ∑ j : Fin m,
            (coleHopfHess m ψ s (x + t • Δx) i j - coleHopfHess m ψ s x i j) * Δx i * Δx j|
        ≤ ∑ i : Fin m, ∑ j : Fin m,
            |coleHopfHess m ψ s (x + t • Δx) i j - coleHopfHess m ψ s x i j| * |Δx i| * |Δx j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
      _ ≤ ∑ i : Fin m, ∑ j : Fin m,
            (L_hx * ∑ k : Fin m, |Δx k|) * |Δx i| * |Δx j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hlip := (hHess_lip (x + t • Δx) x i j).trans (mul_le_mul_of_nonneg_left hdist hL_hx)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlip (abs_nonneg _)) (abs_nonneg _)
      _ = L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := by
          have hfactor : ∑ i : Fin m, ∑ j : Fin m,
              (L_hx * ∑ k : Fin m, |Δx k|) * |Δx i| * |Δx j| =
              (L_hx * ∑ k : Fin m, |Δx k|) * (∑ i : Fin m, |Δx i|) * (∑ j : Fin m, |Δx j|) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
          rw [hfactor]; ring
  have hr1_bdd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      |r1 t| ≤ L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := by
    rw [uIcc_of_le zero_le_one] at ht
    have hmv := abs_sub_le_of_hasDerivAt_bound (f := r1) (f' := r2) (c := 0) (d := t)
      (M := L_hx * (∑ k : Fin m, |Δx k|) ^ 3)
      (fun u _ ↦ hr1_d u)
      (fun u hu ↦ by
        rw [uIcc_of_le ht.1] at hu
        exact hr2_bdd u ⟨hu.1, hu.2.trans ht.2⟩)
    have hr1_0 : r1 0 = 0 := by simp [r1]
    rw [hr1_0, sub_zero, sub_zero, abs_of_nonneg ht.1] at hmv
    have hnn : 0 ≤ L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := by
      have : 0 ≤ ∑ k : Fin m, |Δx k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    nlinarith [ht.2]
  have hmv2 := abs_sub_le_of_hasDerivAt_bound (f := r) (f' := r1) (c := 0) (d := 1)
    (M := L_hx * (∑ k : Fin m, |Δx k|) ^ 3) (fun u _ ↦ hr_d u) hr1_bdd
  have hr0 : r 0 = 0 := by simp [r]
  rw [hr0, sub_zero, sub_zero, abs_one, mul_one] at hmv2
  simpa [r, g, g1, g2] using hmv2

/-- **Uniform regularity and second-order space-time Taylor bound for the Cole–Hopf potential**:
for any `m : ℕ`, `0 < δ ≤ S`, and `0 < a ≤ b`, there exist constants `K, L, C₃ ≥ 0` depending
only on `(m, δ, S, a, b)` such that for every `AEStronglyMeasurable` function `ψ` with
`a ≤ ψ ≤ b`, `coleHopfPotential m ψ` satisfies uniform gradient, spatial/time Lipschitz,
Hessian, time-derivative, and second-order space-time Taylor remainder bounds on
`[δ, S] × (Fin m → ℝ)`. -/
theorem coleHopf_uniform_regularity (m : ℕ) {δ S a b : ℝ}
    (hδ : 0 < δ) (_hδS : δ ≤ S) (ha : 0 < a) (hab : a ≤ b) :
    ∃ (K L C₃ : ℝ), 0 ≤ K ∧ 0 ≤ L ∧ 0 ≤ C₃ ∧
      ∀ (ψ : (Fin m → ℝ) → ℝ), AEStronglyMeasurable ψ volume → (∀ w, a ≤ ψ w ∧ ψ w ≤ b) →
        (∀ s ∈ Icc δ S, ∀ x : Fin m → ℝ, ∀ k : Fin m, |coleHopfGrad m ψ s x k| ≤ K) ∧
        (∀ s ∈ Icc δ S, ∀ x y : Fin m → ℝ, ∀ k : Fin m,
          |coleHopfGrad m ψ s x k - coleHopfGrad m ψ s y k| ≤ L * (∑ i : Fin m, |x i - y i|)) ∧
        (∀ s ∈ Icc δ S, ∀ s' ∈ Icc δ S, ∀ x : Fin m → ℝ, ∀ k : Fin m,
          |coleHopfGrad m ψ s' x k - coleHopfGrad m ψ s x k| ≤ L * |s' - s|) ∧
        (∀ s ∈ Icc δ S, ∀ x : Fin m → ℝ, ∀ i j : Fin m, |coleHopfHess m ψ s x i j| ≤ L) ∧
        (∀ s ∈ Icc δ S, ∀ x : Fin m → ℝ, |coleHopfTimeDeriv m ψ s x| ≤ L) ∧
        (∀ s ∈ Icc δ S, ∀ s' ∈ Icc δ S, ∀ x Δx : Fin m → ℝ,
          |coleHopfPotential m ψ s' (x + Δx) - coleHopfPotential m ψ s x -
            coleHopfTimeDeriv m ψ s x * (s' - s) -
            (∑ k : Fin m, coleHopfGrad m ψ s x k * Δx k) -
            (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, coleHopfHess m ψ s x i j * Δx i * Δx j)| ≤
            C₃ * (|s' - s| ^ 2 + |s' - s| * (∑ k : Fin m, |Δx k|) +
              (∑ k : Fin m, |Δx k|) ^ 3)) := by
  have _ := hab
  let B : ℝ := max |a| |b|
  have hB : 0 ≤ B := le_trans (abs_nonneg a) (le_max_left _ _)
  let E_m : ℝ := ((Real.sqrt (Real.pi * δ))⁻¹ * Real.exp (1 / δ)) ^ m
  have hEm : 0 ≤ E_m := by dsimp only [E_m]; positivity
  let J (r : ℕ) : ℝ := ∫ z : Fin m → ℝ, (1 + ∑ k : Fin m, |z k| ^ r) *
    ∏ k : Fin m, Real.exp (-(1 / (4 * S)) * (z k) ^ 2)
  have hJ_nn (r : ℕ) : 0 ≤ J r := integral_nonneg fun z ↦ by positivity
  let M₁ : ℝ := B * (1 / δ) * E_m * J 1
  let M₂ : ℝ := B * max (1 / δ ^ 2) (1 / δ) * E_m * J 2
  let M_t : ℝ := B * ((1 / 2 : ℝ) * (1 / δ ^ 2 + (m : ℝ) / δ)) * E_m * J 2
  let M₃ : ℝ := B * (3 * (1 / δ ^ 3 + 1 / δ ^ 2)) * E_m * J 3
  let M_st : ℝ := B * ((1 / δ ^ 2 + (1 / 2 : ℝ) * ((m : ℝ) / δ ^ 3 + (m : ℝ) / δ ^ 2)) *
    (m + 1 : ℝ)) * E_m * J 3
  let M_tt : ℝ := B * ((m + 1 : ℝ) ^ 2 * (1 / δ ^ 4 + 2 / δ ^ 3 + 1 / δ ^ 2)) * E_m * J 4
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hMt : 0 ≤ M_t := by dsimp only [M_t]; positivity
  have hM₃ : 0 ≤ M₃ := by dsimp only [M₃]; positivity
  have hMst : 0 ≤ M_st := by dsimp only [M_st]; positivity
  have hMtt : 0 ≤ M_tt := by dsimp only [M_tt]; positivity
  let K : ℝ := M₁ / a
  let L_hess : ℝ := M₂ / a + K ^ 2
  let L_gt : ℝ := M_st / a + M₁ * M_t / a ^ 2
  let L_td : ℝ := M_t / a
  let L : ℝ := max (max L_hess L_gt) L_td
  let L_ts : ℝ := M_tt / a + M_t ^ 2 / a ^ 2
  let L_hx : ℝ := M₃ / a + M₂ * M₁ / a ^ 2 + 2 * K * L_hess
  let L_tx : ℝ := (1 / 2 : ℝ) * (m : ℝ) * (L_hx + 2 * K * L_hess)
  let C₃ : ℝ := max (max L_ts L_tx) L_hx
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL_hess : 0 ≤ L_hess := by dsimp only [L_hess]; positivity
  have hL : 0 ≤ L := by dsimp only [L, L_hess, L_gt, L_td]; positivity
  have hL_hx : 0 ≤ L_hx := by dsimp only [L_hx]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃, L_ts, L_tx, L_hx]; positivity
  refine ⟨K, L, C₃, hK, hL, hC₃, fun ψ hψ_meas hψ_bdd ↦ ?_⟩
  have hψ_abs : ∀ w, |ψ w| ≤ B := fun w ↦ abs_le_max_of_Icc (hψ_bdd w)
  have hU_ge (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) : a ≤ heatSemigroup m ψ s x :=
    (heatSemigroup_bounds hψ_meas hψ_bdd (lt_of_lt_of_le hδ hs.1) x).1
  have hW1 (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) (k : Fin m) :
      |heatWeighted m ψ (fun u y ↦ y k / u) s x| ≤ M₁ := by
    refine abs_heatWeighted_le hB hψ_abs (A := 1 / δ) (r := 1) (by positivity) hδ
      (fun t ht y ↦ ?_) hs x
    have ht_pos : 0 < t := lt_of_lt_of_le hδ ht.1
    rw [abs_div, abs_of_pos ht_pos]
    calc |y k| / t ≤ |y k| / δ := div_le_div_of_nonneg_left (abs_nonneg _) hδ ht.1
      _ = (1 / δ) * |y k| := by ring
      _ ≤ (1 / δ) * (1 + ∑ j : Fin m, |y j| ^ 1) :=
          mul_le_mul_of_nonneg_left (abs_le_one_add_sum_pow_one y k) (by positivity)
  have hW2 (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) (i j : Fin m) :
      |heatWeighted m ψ (fun u y ↦ y i * y j / u ^ 2 - if i = j then 1 / u else 0) s x| ≤ M₂ := by
    refine abs_heatWeighted_le hB hψ_abs (A := max (1 / δ ^ 2) (1 / δ)) (r := 2) (by positivity)
      hδ (fun t ht y ↦ ?_) hs x
    have ht_pos : 0 < t := lt_of_lt_of_le hδ ht.1
    have h1' : |y i * y j / t ^ 2 - if i = j then 1 / t else 0| ≤ |y i * y j| / t ^ 2 + 1 / t := by
      calc _ ≤ |y i * y j / t ^ 2| + |if i = j then 1 / t else 0| := abs_sub _ _
        _ ≤ |y i * y j| / t ^ 2 + 1 / t := by
            rw [abs_div, abs_pow, abs_of_pos ht_pos]
            refine add_le_add le_rfl ?_
            split_ifs <;> simp [abs_of_pos ht_pos, ht_pos.le]
    have h2' : |y i * y j| / t ^ 2 ≤ max (1 / δ ^ 2) (1 / δ) * ∑ k : Fin m, |y k| ^ 2 := by
      calc |y i * y j| / t ^ 2 ≤ |y i * y j| / δ ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (pow_le_pow_left₀ hδ.le ht.1 2)
        _ = (1 / δ ^ 2) * |y i * y j| := by ring
        _ ≤ max (1 / δ ^ 2) (1 / δ) * ∑ k : Fin m, |y k| ^ 2 :=
            mul_le_mul (le_max_left _ _) (abs_mul_le_sum_sq y i j) (abs_nonneg _) (by positivity)
    have h3' : 1 / t ≤ max (1 / δ ^ 2) (1 / δ) * 1 := by
      rw [mul_one]
      exact (div_le_div_of_nonneg_left zero_le_one hδ ht.1).trans (le_max_right _ _)
    linarith
  have hWt (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) :
      |heatWeighted m ψ (fun u y ↦ (1 / 2 : ℝ) * ∑ k : Fin m, ((y k) ^ 2 / u ^ 2 - 1 / u)) s x| ≤
        M_t := by
    refine abs_heatWeighted_le hB hψ_abs (A := (1 / 2 : ℝ) * (1 / δ ^ 2 + (m : ℝ) / δ)) (r := 2)
      (by positivity) hδ (fun t ht y ↦ ?_) hs x
    have ht_pos : 0 < t := lt_of_lt_of_le hδ ht.1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |∑ k : Fin m, ((y k) ^ 2 / t ^ 2 - 1 / t)| ≤
        (1 / δ ^ 2) * (∑ k : Fin m, |y k| ^ 2) + (m : ℝ) / δ := by
      calc _ ≤ ∑ k : Fin m, (|y k| ^ 2 / t ^ 2 + 1 / t) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
              calc |(y k) ^ 2 / t ^ 2 - 1 / t| ≤ |(y k) ^ 2 / t ^ 2| + |1 / t| := abs_sub _ _
                _ = |y k| ^ 2 / t ^ 2 + 1 / t := by
                    rw [abs_div, abs_div, abs_pow, abs_pow, abs_one, abs_of_pos ht_pos])
        _ = (∑ k : Fin m, |y k| ^ 2) / t ^ 2 + (m : ℝ) / t := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one_div]
        _ ≤ (∑ k : Fin m, |y k| ^ 2) / δ ^ 2 + (m : ℝ) / δ :=
            add_le_add
              (div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
                (pow_le_pow_left₀ hδ.le ht.1 2))
              (div_le_div_of_nonneg_left (Nat.cast_nonneg m) hδ ht.1)
        _ = _ := by ring
    have hnn : 0 ≤ ∑ k : Fin m, |y k| ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hδ2 : 0 ≤ 1 / δ ^ 2 := by positivity
    have hmd : 0 ≤ (m : ℝ) / δ := by positivity
    nlinarith
  have hGrad_bdd (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) (k : Fin m) :
      |coleHopfGrad m ψ s x k| ≤ K := by
    rw [coleHopfGrad_def, abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le ha (hU_ge s hs x))]
    exact div_le_div₀ hM₁ (hW1 s hs x k) ha (hU_ge s hs x)
  have hHess_bdd (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) (i j : Fin m) :
      |coleHopfHess m ψ s x i j| ≤ L_hess := by
    rw [coleHopfHess_def]
    calc _ ≤ |-(heatWeighted m ψ (fun t y ↦ y i * y j / t ^ 2 - if i = j then 1 / t else 0) s x) /
              heatSemigroup m ψ s x| + |coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j| :=
            abs_add_le _ _
      _ ≤ M₂ / a + K ^ 2 := by
            refine add_le_add ?_ ?_
            · rw [abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le ha (hU_ge s hs x))]
              exact div_le_div₀ hM₂ (hW2 s hs x i j) ha (hU_ge s hs x)
            · rw [abs_mul, sq]
              exact mul_le_mul (hGrad_bdd s hs x i) (hGrad_bdd s hs x j) (abs_nonneg _) hK
  have hTd_bdd (s : ℝ) (hs : s ∈ Icc δ S) (x : Fin m → ℝ) :
      |coleHopfTimeDeriv m ψ s x| ≤ L_td := by
    rw [coleHopfTimeDeriv_def, abs_div, abs_neg, abs_of_pos (lt_of_lt_of_le ha (hU_ge s hs x))]
    exact div_le_div₀ hMt (hWt s hs x) ha (hU_ge s hs x)
  have hGrad_lip_x (s : ℝ) (hs : s ∈ Icc δ S) (x y : Fin m → ℝ) (k : Fin m) :
      |coleHopfGrad m ψ s x k - coleHopfGrad m ψ s y k| ≤ L_hess * ∑ i : Fin m, |x i - y i| := by
    have hs_pos : 0 < s := lt_of_lt_of_le hδ hs.1
    let v : Fin m → ℝ := x - y
    have hmv := abs_sub_le_of_hasDerivAt_bound
      (f := fun t : ℝ ↦ coleHopfGrad m ψ s (y + t • v) k)
      (f' := fun t : ℝ ↦ ∑ j : Fin m, coleHopfHess m ψ s (y + t • v) k j * v j)
      (c := 0) (d := 1) (M := L_hess * ∑ i : Fin m, |v i|)
      (fun t _ ↦ hasDerivAt_coleHopfGrad_dir hψ_meas ha hψ_bdd hs_pos y v t k)
      (fun t _ ↦ by
        calc |∑ j : Fin m, coleHopfHess m ψ s (y + t • v) k j * v j|
            ≤ ∑ j : Fin m, |coleHopfHess m ψ s (y + t • v) k j * v j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, L_hess * |v j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hHess_bdd s hs _ k j) (abs_nonneg _)
          _ = L_hess * ∑ j : Fin m, |v j| := (Finset.mul_sum _ _ _).symm)
    simpa [v] using hmv
  have hGrad_lip_t (s : ℝ) (hs : s ∈ Icc δ S) (s' : ℝ) (hs' : s' ∈ Icc δ S) (x : Fin m → ℝ)
      (k : Fin m) : |coleHopfGrad m ψ s' x k - coleHopfGrad m ψ s x k| ≤ L_gt * |s' - s| := by
    have hsub : uIcc s s' ⊆ Icc δ S := uIcc_subset_Icc hs hs'
    have hex (t : ℝ) (ht : t ∈ uIcc s s') :
        ∃ d : ℝ, HasDerivAt (fun u : ℝ ↦ coleHopfGrad m ψ u x k) d t ∧ |d| ≤ L_gt := by
      have ht' : t ∈ Icc δ S := hsub ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ ht'.1
      obtain ⟨g', hg'_d, hg'_b⟩ := hasDerivAt_heatGrad_time_bound hδ hB hψ_meas hψ_abs ht' x k
      have hU_ge' : a ≤ heatSemigroup m ψ t x := hU_ge t ht' x
      have hU_pos : 0 < heatSemigroup m ψ t x := lt_of_lt_of_le ha hU_ge'
      have hU_d := hasDerivAt_heatSemigroup_time hψ_meas hB hψ_abs ht_pos x
      have hdiv : HasDerivAt (fun u : ℝ ↦ coleHopfGrad m ψ u x k)
          ((-g' * heatSemigroup m ψ t x -
            (-heatWeighted m ψ (fun r y ↦ y k / r) t x) *
              heatWeighted m ψ (fun u y ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u))
                t x) / (heatSemigroup m ψ t x) ^ 2) t :=
        hg'_d.neg.div hU_d hU_pos.ne'
      refine ⟨_, hdiv, ?_⟩
      set U := heatSemigroup m ψ t x
      set G := heatWeighted m ψ (fun r y ↦ y k / r) t x
      set Ut := heatWeighted m ψ
        (fun u y ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)) t x
      have h1 : |(-g' * U - -G * Ut) / U ^ 2| ≤ |g'| / U + |G| * |Ut| / U ^ 2 := by
        rw [abs_div, abs_pow, abs_of_pos hU_pos]
        have hnum : |-g' * U - -G * Ut| ≤ |g'| * U + |G| * |Ut| := by
          calc |-g' * U - -G * Ut| = |-(g' * U) + G * Ut| := by ring_nf
            _ ≤ |-(g' * U)| + |G * Ut| := abs_add_le _ _
            _ = |g'| * U + |G| * |Ut| := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hU_pos]
        calc |-g' * U - -G * Ut| / U ^ 2 ≤ (|g'| * U + |G| * |Ut|) / U ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = |g'| / U + |G| * |Ut| / U ^ 2 := by field_simp [hU_pos.ne']
      have h2 : |g'| / U ≤ M_st / a := div_le_div₀ hMst hg'_b ha hU_ge'
      have h3 : |G| * |Ut| / U ^ 2 ≤ M₁ * M_t / a ^ 2 :=
        div_le_div₀ (mul_nonneg hM₁ hMt)
          (mul_le_mul (hW1 t ht' x k) (hWt t ht' x) (abs_nonneg _) hM₁)
          (by positivity) (pow_le_pow_left₀ ha.le hU_ge' 2)
      dsimp only [L_gt]; linarith
    classical
    let derivFn (t : ℝ) : ℝ := if ht : t ∈ uIcc s s' then (hex t ht).choose else 0
    refine abs_sub_le_of_hasDerivAt_bound (f := fun u : ℝ ↦ coleHopfGrad m ψ u x k)
      (f' := derivFn) (c := s) (d := s') (M := L_gt) ?_ ?_
    · intro t ht; dsimp only [derivFn]; rw [dite_eq_left ht]; exact (hex t ht).choose_spec.1
    · intro t ht; dsimp only [derivFn]; rw [dite_eq_left ht]; exact (hex t ht).choose_spec.2
  have hHess_lip_x (s : ℝ) (hs : s ∈ Icc δ S) (x y : Fin m → ℝ) (i j : Fin m) :
      |coleHopfHess m ψ s x i j - coleHopfHess m ψ s y i j| ≤
        L_hx * ∑ k : Fin m, |x k - y k| := by
    have hs_pos : 0 < s := lt_of_lt_of_le hδ hs.1
    let v : Fin m → ℝ := x - y
    have hV_nn : 0 ≤ ∑ k : Fin m, |v k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hterm1 : |(-(heatWeighted m ψ (fun u w ↦ w i * w j / u ^ 2 - if i = j then 1 / u else 0)
        s x) / heatSemigroup m ψ s x) -
        (-(heatWeighted m ψ (fun u w ↦ w i * w j / u ^ 2 - if i = j then 1 / u else 0)
          s y) / heatSemigroup m ψ s y)| ≤
        (M₃ / a + M₂ * M₁ / a ^ 2) * ∑ k : Fin m, |v k| := by
      let W (t : ℝ) := heatWeighted m ψ
        (fun u w ↦ w i * w j / u ^ 2 - if i = j then 1 / u else 0) s (y + t • v)
      let U (t : ℝ) := heatSemigroup m ψ s (y + t • v)
      have hex (t : ℝ) : ∃ d : ℝ, HasDerivAt (fun r : ℝ ↦ -W r / U r) d t ∧
          |d| ≤ (M₃ / a + M₂ * M₁ / a ^ 2) * ∑ k : Fin m, |v k| := by
        obtain ⟨h', hh'_d, hh'_b⟩ := hasDerivAt_heatHess_dir_bound hδ hB hψ_meas hψ_abs hs y v t i j
        have hU_ge' : a ≤ U t := hU_ge s hs (y + t • v)
        have hU_pos : 0 < U t := lt_of_lt_of_le ha hU_ge'
        have hU_d := hasDerivAt_heatSemigroup_dir hψ_meas hB hψ_abs hs_pos y v t
        have hdiv : HasDerivAt (fun r : ℝ ↦ -W r / U r)
            ((-h' * U t - (-W t) *
              (∑ k : Fin m, heatWeighted m ψ (fun u w ↦ w k / u) s (y + t • v) * v k)) /
              (U t) ^ 2) t :=
          hh'_d.neg.div hU_d hU_pos.ne'
        refine ⟨_, hdiv, ?_⟩
        set S_v := ∑ k : Fin m, heatWeighted m ψ (fun u w ↦ w k / u) s (y + t • v) * v k
        have hSv : |S_v| ≤ M₁ * ∑ k : Fin m, |v k| := by
          calc |S_v| ≤ ∑ k : Fin m, |heatWeighted m ψ (fun u w ↦ w k / u) s (y + t • v) * v k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin m, M₁ * |v k| := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hW1 s hs _ k) (abs_nonneg _)
            _ = M₁ * ∑ k : Fin m, |v k| := (Finset.mul_sum _ _ _).symm
        have h1 : |(-h' * U t - -W t * S_v) / (U t) ^ 2| ≤
            |h'| / U t + |W t| * |S_v| / (U t) ^ 2 := by
          rw [abs_div, abs_pow, abs_of_pos hU_pos]
          have hnum : |-h' * U t - -W t * S_v| ≤ |h'| * U t + |W t| * |S_v| := by
            calc |-h' * U t - -W t * S_v| = |-(h' * U t) + W t * S_v| := by ring_nf
              _ ≤ |-(h' * U t)| + |W t * S_v| := abs_add_le _ _
              _ = |h'| * U t + |W t| * |S_v| := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hU_pos]
          calc |-h' * U t - -W t * S_v| / (U t) ^ 2 ≤
                (|h'| * U t + |W t| * |S_v|) / (U t) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
            _ = |h'| / U t + |W t| * |S_v| / (U t) ^ 2 := by field_simp [hU_pos.ne']
        have h2 : |h'| / U t ≤ (M₃ / a) * ∑ k : Fin m, |v k| := by
          rw [div_mul_eq_mul_div]
          exact div_le_div₀ (mul_nonneg hM₃ hV_nn) hh'_b ha hU_ge'
        have h3 : |W t| * |S_v| / (U t) ^ 2 ≤ (M₂ * M₁ / a ^ 2) * ∑ k : Fin m, |v k| := by
          rw [div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity)
            (by
              have hm := mul_le_mul (hW2 s hs (y + t • v) i j) hSv (abs_nonneg _) hM₂
              simpa only [mul_assoc] using hm)
            (by positivity) (pow_le_pow_left₀ ha.le hU_ge' 2)
        linarith
      have hmv := abs_sub_le_of_hasDerivAt_bound (f := fun r : ℝ ↦ -W r / U r)
        (f' := fun r ↦ (hex r).choose) (c := 0) (d := 1)
        (M := (M₃ / a + M₂ * M₁ / a ^ 2) * ∑ k : Fin m, |v k|)
        (fun r _ ↦ (hex r).choose_spec.1) (fun r _ ↦ (hex r).choose_spec.2)
      simpa [W, U, v] using hmv
    have hterm2 : |coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j -
        coleHopfGrad m ψ s y i * coleHopfGrad m ψ s y j| ≤
        2 * K * L_hess * ∑ k : Fin m, |v k| := by
      have hsplit : coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j -
          coleHopfGrad m ψ s y i * coleHopfGrad m ψ s y j =
          (coleHopfGrad m ψ s x i - coleHopfGrad m ψ s y i) * coleHopfGrad m ψ s x j +
            coleHopfGrad m ψ s y i * (coleHopfGrad m ψ s x j - coleHopfGrad m ψ s y j) := by ring
      rw [hsplit]
      calc _ ≤ |(coleHopfGrad m ψ s x i - coleHopfGrad m ψ s y i) * coleHopfGrad m ψ s x j| +
            |coleHopfGrad m ψ s y i * (coleHopfGrad m ψ s x j - coleHopfGrad m ψ s y j)| :=
            abs_add_le _ _
        _ = |coleHopfGrad m ψ s x i - coleHopfGrad m ψ s y i| * |coleHopfGrad m ψ s x j| +
            |coleHopfGrad m ψ s y i| * |coleHopfGrad m ψ s x j - coleHopfGrad m ψ s y j| := by
            rw [abs_mul, abs_mul]
        _ ≤ (L_hess * ∑ k : Fin m, |v k|) * K + K * (L_hess * ∑ k : Fin m, |v k|) :=
            add_le_add
              (mul_le_mul (hGrad_lip_x s hs x y i) (hGrad_bdd s hs x j) (abs_nonneg _)
                (mul_nonneg hL_hess hV_nn))
              (mul_le_mul (hGrad_bdd s hs y i) (hGrad_lip_x s hs x y j) (abs_nonneg _) hK)
        _ = 2 * K * L_hess * ∑ k : Fin m, |v k| := by ring
    rw [coleHopfHess_def, coleHopfHess_def]
    have hsplit : (-(heatWeighted m ψ (fun t w ↦ w i * w j / t ^ 2 - if i = j then 1 / t else 0)
        s x) / heatSemigroup m ψ s x + coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j) -
        (-(heatWeighted m ψ (fun t w ↦ w i * w j / t ^ 2 - if i = j then 1 / t else 0) s y) /
          heatSemigroup m ψ s y + coleHopfGrad m ψ s y i * coleHopfGrad m ψ s y j) =
        (-(heatWeighted m ψ (fun t w ↦ w i * w j / t ^ 2 - if i = j then 1 / t else 0) s x) /
            heatSemigroup m ψ s x -
          -(heatWeighted m ψ (fun t w ↦ w i * w j / t ^ 2 - if i = j then 1 / t else 0) s y) /
            heatSemigroup m ψ s y) +
        (coleHopfGrad m ψ s x i * coleHopfGrad m ψ s x j -
          coleHopfGrad m ψ s y i * coleHopfGrad m ψ s y j) := by ring
    rw [hsplit]
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (M₃ / a + M₂ * M₁ / a ^ 2) * ∑ k : Fin m, |v k| +
            2 * K * L_hess * ∑ k : Fin m, |v k| := add_le_add hterm1 hterm2
      _ = L_hx * ∑ k : Fin m, |x k - y k| := by
          dsimp only [L_hx, v]; simp only [Pi.sub_apply]; ring
  have hTd_lip_x (s : ℝ) (hs : s ∈ Icc δ S) (x y : Fin m → ℝ) :
      |coleHopfTimeDeriv m ψ s x - coleHopfTimeDeriv m ψ s y| ≤
        L_tx * ∑ k : Fin m, |x k - y k| := by
    have hs_pos : 0 < s := lt_of_lt_of_le hδ hs.1
    rw [coleHopf_hjb_pde hψ_meas ha hψ_bdd hs_pos x, coleHopf_hjb_pde hψ_meas ha hψ_bdd hs_pos y]
    have hsum_d : ((1 / 2 : ℝ) * (∑ k : Fin m, coleHopfHess m ψ s x k k) -
          (1 / 2 : ℝ) * (∑ k : Fin m, (coleHopfGrad m ψ s x k) ^ 2)) -
        ((1 / 2 : ℝ) * (∑ k : Fin m, coleHopfHess m ψ s y k k) -
          (1 / 2 : ℝ) * (∑ k : Fin m, (coleHopfGrad m ψ s y k) ^ 2)) =
        (1 / 2 : ℝ) * ∑ k : Fin m,
          ((coleHopfHess m ψ s x k k - coleHopfHess m ψ s y k k) -
            ((coleHopfGrad m ψ s x k) ^ 2 - (coleHopfGrad m ψ s y k) ^ 2)) := by
      simp_rw [Finset.sum_sub_distrib]; ring
    rw [hsum_d, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hV_nn : 0 ≤ ∑ l : Fin m, |x l - y l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hterm (k : Fin m) :
        |(coleHopfHess m ψ s x k k - coleHopfHess m ψ s y k k) -
          ((coleHopfGrad m ψ s x k) ^ 2 - (coleHopfGrad m ψ s y k) ^ 2)| ≤
        (L_hx + 2 * K * L_hess) * ∑ l : Fin m, |x l - y l| := by
      have hsq : |(coleHopfGrad m ψ s x k) ^ 2 - (coleHopfGrad m ψ s y k) ^ 2| ≤
          2 * K * L_hess * ∑ l : Fin m, |x l - y l| := by
        have hfac : (coleHopfGrad m ψ s x k) ^ 2 - (coleHopfGrad m ψ s y k) ^ 2 =
            (coleHopfGrad m ψ s x k - coleHopfGrad m ψ s y k) *
              (coleHopfGrad m ψ s x k + coleHopfGrad m ψ s y k) := by ring
        rw [hfac, abs_mul]
        have hsum_k : |coleHopfGrad m ψ s x k + coleHopfGrad m ψ s y k| ≤ 2 * K := by
          calc _ ≤ |coleHopfGrad m ψ s x k| + |coleHopfGrad m ψ s y k| := abs_add_le _ _
            _ ≤ K + K := add_le_add (hGrad_bdd s hs x k) (hGrad_bdd s hs y k)
            _ = 2 * K := by ring
        calc _ ≤ (L_hess * ∑ l : Fin m, |x l - y l|) * (2 * K) :=
              mul_le_mul (hGrad_lip_x s hs x y k) hsum_k (abs_nonneg _)
                (mul_nonneg hL_hess hV_nn)
          _ = 2 * K * L_hess * ∑ l : Fin m, |x l - y l| := by ring
      calc _ ≤ |coleHopfHess m ψ s x k k - coleHopfHess m ψ s y k k| +
            |(coleHopfGrad m ψ s x k) ^ 2 - (coleHopfGrad m ψ s y k) ^ 2| := abs_sub _ _
        _ ≤ L_hx * ∑ l : Fin m, |x l - y l| + 2 * K * L_hess * ∑ l : Fin m, |x l - y l| :=
            add_le_add (hHess_lip_x s hs x y k k) hsq
        _ = (L_hx + 2 * K * L_hess) * ∑ l : Fin m, |x l - y l| := by ring
    calc (1 / 2 : ℝ) * |∑ k : Fin m, _|
        ≤ (1 / 2 : ℝ) * ∑ k : Fin m, ((L_hx + 2 * K * L_hess) * ∑ l : Fin m, |x l - y l|) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hterm k)) (by positivity)
      _ = L_tx * ∑ l : Fin m, |x l - y l| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [L_tx]; ring
  have hTd_lip_t (s : ℝ) (hs : s ∈ Icc δ S) (s' : ℝ) (hs' : s' ∈ Icc δ S) (x : Fin m → ℝ) :
      |coleHopfTimeDeriv m ψ s' x - coleHopfTimeDeriv m ψ s x| ≤ L_ts * |s' - s| := by
    have hsub : uIcc s s' ⊆ Icc δ S := uIcc_subset_Icc hs hs'
    have hex (t : ℝ) (ht : t ∈ uIcc s s') :
        ∃ d : ℝ, HasDerivAt (fun u : ℝ ↦ coleHopfTimeDeriv m ψ u x) d t ∧ |d| ≤ L_ts := by
      have ht' : t ∈ Icc δ S := hsub ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ ht'.1
      obtain ⟨q', hq'_d, hq'_b⟩ := hasDerivAt_heatTime_time_bound hδ hB hψ_meas hψ_abs ht' x
      have hU_ge' : a ≤ heatSemigroup m ψ t x := hU_ge t ht' x
      have hU_pos : 0 < heatSemigroup m ψ t x := lt_of_lt_of_le ha hU_ge'
      have hU_d := hasDerivAt_heatSemigroup_time hψ_meas hB hψ_abs ht_pos x
      have hdiv : HasDerivAt (fun u : ℝ ↦ coleHopfTimeDeriv m ψ u x)
          ((-q' * heatSemigroup m ψ t x -
            (-heatWeighted m ψ (fun r y ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / r ^ 2 - 1 / r))
              t x) *
              heatWeighted m ψ (fun u y ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u))
                t x) / (heatSemigroup m ψ t x) ^ 2) t :=
        hq'_d.neg.div hU_d hU_pos.ne'
      refine ⟨_, hdiv, ?_⟩
      set U := heatSemigroup m ψ t x
      set Ut := heatWeighted m ψ
        (fun u y ↦ (1 / 2 : ℝ) * ∑ j : Fin m, ((y j) ^ 2 / u ^ 2 - 1 / u)) t x
      have h1 : |(-q' * U - -Ut * Ut) / U ^ 2| ≤ |q'| / U + |Ut| ^ 2 / U ^ 2 := by
        rw [abs_div, abs_pow, abs_of_pos hU_pos]
        have hnum : |-q' * U - -Ut * Ut| ≤ |q'| * U + |Ut| ^ 2 := by
          calc |-q' * U - -Ut * Ut| = |-(q' * U) + Ut * Ut| := by ring_nf
            _ ≤ |-(q' * U)| + |Ut * Ut| := abs_add_le _ _
            _ = |q'| * U + |Ut| ^ 2 := by rw [abs_neg, abs_mul, abs_mul, abs_of_pos hU_pos, sq]
        calc |-q' * U - -Ut * Ut| / U ^ 2 ≤ (|q'| * U + |Ut| ^ 2) / U ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = |q'| / U + |Ut| ^ 2 / U ^ 2 := by field_simp [hU_pos.ne']
      have h2 : |q'| / U ≤ M_tt / a := div_le_div₀ hMtt hq'_b ha hU_ge'
      have h3 : |Ut| ^ 2 / U ^ 2 ≤ M_t ^ 2 / a ^ 2 :=
        div_le_div₀ (sq_nonneg M_t) (pow_le_pow_left₀ (abs_nonneg _) (hWt t ht' x) 2)
          (by positivity) (pow_le_pow_left₀ ha.le hU_ge' 2)
      dsimp only [L_ts]; linarith
    classical
    let derivFn (t : ℝ) : ℝ := if ht : t ∈ uIcc s s' then (hex t ht).choose else 0
    refine abs_sub_le_of_hasDerivAt_bound (f := fun u : ℝ ↦ coleHopfTimeDeriv m ψ u x)
      (f' := derivFn) (c := s) (d := s') (M := L_ts) ?_ ?_
    · intro t ht; dsimp only [derivFn]; rw [dite_eq_left ht]; exact (hex t ht).choose_spec.1
    · intro t ht; dsimp only [derivFn]; rw [dite_eq_left ht]; exact (hex t ht).choose_spec.2
  refine ⟨hGrad_bdd, fun s hs x y k ↦ (hGrad_lip_x s hs x y k).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)),
    fun s hs s' hs' x k ↦ (hGrad_lip_t s hs s' hs' x k).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _)),
    fun s hs x i j ↦ (hHess_bdd s hs x i j).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun s hs x ↦ (hTd_bdd s hs x).trans (le_max_right _ _),
    fun s hs s' hs' x Δx ↦ ?_⟩
  -- Split space-time Taylor remainder into time remainder + spatial remainder
  have hsub : uIcc s s' ⊆ Icc δ S := uIcc_subset_Icc hs hs'
  have htime : |coleHopfPotential m ψ s' (x + Δx) - coleHopfPotential m ψ s (x + Δx) -
      coleHopfTimeDeriv m ψ s x * (s' - s)| ≤
      L_ts * |s' - s| ^ 2 + L_tx * |s' - s| * ∑ k : Fin m, |Δx k| := by
    have hmv := abs_sub_le_of_hasDerivAt_bound
      (f := fun t : ℝ ↦ coleHopfPotential m ψ t (x + Δx) - coleHopfTimeDeriv m ψ s x * (t - s))
      (f' := fun t : ℝ ↦ coleHopfTimeDeriv m ψ t (x + Δx) - coleHopfTimeDeriv m ψ s x)
      (c := s) (d := s') (M := L_ts * |s' - s| + L_tx * ∑ k : Fin m, |Δx k|)
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le hδ (hsub ht).1
        have hd1 := hasDerivAt_coleHopfPotential_time hψ_meas ha hψ_bdd ht_pos (x + Δx)
        have hd2 : HasDerivAt (fun u : ℝ ↦ coleHopfTimeDeriv m ψ s x * (u - s))
            (coleHopfTimeDeriv m ψ s x) t := by
          simpa using ((hasDerivAt_id t).sub_const s).const_mul (coleHopfTimeDeriv m ψ s x)
        exact hd1.sub hd2)
      (fun t ht ↦ by
        have ht' : t ∈ Icc δ S := hsub ht
        have hts : |t - s| ≤ |s' - s| := by
          rcases le_total s s' with hle | hle
          · rw [uIcc_of_le hle] at ht
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [ht.2]
          · rw [uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [ht.1]
        have hdx : ∑ k : Fin m, |(x + Δx) k - x k| = ∑ k : Fin m, |Δx k| :=
          Finset.sum_congr rfl fun k _ ↦ by simp
        calc |coleHopfTimeDeriv m ψ t (x + Δx) - coleHopfTimeDeriv m ψ s x|
            = |(coleHopfTimeDeriv m ψ t (x + Δx) - coleHopfTimeDeriv m ψ s (x + Δx)) +
                (coleHopfTimeDeriv m ψ s (x + Δx) - coleHopfTimeDeriv m ψ s x)| := by ring_nf
          _ ≤ |coleHopfTimeDeriv m ψ t (x + Δx) - coleHopfTimeDeriv m ψ s (x + Δx)| +
                |coleHopfTimeDeriv m ψ s (x + Δx) - coleHopfTimeDeriv m ψ s x| := abs_add_le _ _
          _ ≤ L_ts * |t - s| + L_tx * ∑ k : Fin m, |(x + Δx) k - x k| :=
              add_le_add (hTd_lip_t s hs t ht' (x + Δx)) (hTd_lip_x s hs (x + Δx) x)
          _ ≤ L_ts * |s' - s| + L_tx * ∑ k : Fin m, |Δx k| := by
              rw [hdx]
              exact add_le_add (mul_le_mul_of_nonneg_left hts (by dsimp only [L_ts]; positivity))
                le_rfl)
    calc |coleHopfPotential m ψ s' (x + Δx) - coleHopfPotential m ψ s (x + Δx) -
            coleHopfTimeDeriv m ψ s x * (s' - s)|
        = |(coleHopfPotential m ψ s' (x + Δx) - coleHopfTimeDeriv m ψ s x * (s' - s)) -
            (coleHopfPotential m ψ s (x + Δx) - coleHopfTimeDeriv m ψ s x * (s - s))| := by
          ring_nf
      _ ≤ (L_ts * |s' - s| + L_tx * ∑ k : Fin m, |Δx k|) * |s' - s| := hmv
      _ = L_ts * |s' - s| ^ 2 + L_tx * |s' - s| * ∑ k : Fin m, |Δx k| := by ring
  have hspace := coleHopf_taylor_space hψ_meas ha hψ_bdd (lt_of_lt_of_le hδ hs.1) hL_hx
    (hHess_lip_x s hs) x Δx
  have hsplit : coleHopfPotential m ψ s' (x + Δx) - coleHopfPotential m ψ s x -
      coleHopfTimeDeriv m ψ s x * (s' - s) -
      (∑ k : Fin m, coleHopfGrad m ψ s x k * Δx k) -
      (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, coleHopfHess m ψ s x i j * Δx i * Δx j) =
      (coleHopfPotential m ψ s' (x + Δx) - coleHopfPotential m ψ s (x + Δx) -
        coleHopfTimeDeriv m ψ s x * (s' - s)) +
      (coleHopfPotential m ψ s (x + Δx) - coleHopfPotential m ψ s x -
        (∑ k : Fin m, coleHopfGrad m ψ s x k * Δx k) -
        (1 / 2 : ℝ) * (∑ i : Fin m, ∑ j : Fin m, coleHopfHess m ψ s x i j * Δx i * Δx j)) := by
    ring
  rw [hsplit]
  have hts_le : L_ts ≤ C₃ := (le_max_left _ _).trans (le_max_left _ _)
  have htx_le : L_tx ≤ C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hhx_le : L_hx ≤ C₃ := le_max_right _ _
  have hdx_nn : 0 ≤ ∑ k : Fin m, |Δx k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ (L_ts * |s' - s| ^ 2 + L_tx * |s' - s| * ∑ k : Fin m, |Δx k|) +
          L_hx * (∑ k : Fin m, |Δx k|) ^ 3 := add_le_add htime hspace
    _ ≤ C₃ * |s' - s| ^ 2 + C₃ * |s' - s| * ∑ k : Fin m, |Δx k| +
          C₃ * (∑ k : Fin m, |Δx k|) ^ 3 := by
        nlinarith [sq_nonneg |s' - s|, mul_nonneg (abs_nonneg (s' - s)) hdx_nn,
          pow_nonneg hdx_nn 3]
    _ = _ := by ring

end PaperLib
