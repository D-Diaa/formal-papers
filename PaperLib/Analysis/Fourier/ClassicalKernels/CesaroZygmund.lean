module

public import PaperLib.Analysis.Fourier.OrthogonalSeries.Cesaro
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Binomial

/-!
# Real-Order Cesàro Kernels and Zygmund Asymptotic Bounds

This module develops the one-dimensional real-order Cesàro summability kernels
$$K_n^{(\alpha)}(u) = \frac{1}{A_n^{(\alpha)}} \sum_{k=0}^n A_{n-k}^{(\alpha - 1)} D_k(u)$$
on $\mathbb{R}$, together with their cosine expansions, $L^1$ normalizations on $[-\pi, \pi]$
and $[0, \pi]$, uniform supremum bounds for positive and negative orders $\gamma > -1$ (including
sharpness of the constant $2$ for $-1 < \gamma \le -1/2$), Zygmund's main asymptotic term
$\varphi_n^{(\gamma)}(u)$ with $O((n+1)^{-1} \sin^{-2}(u/2))$ and $O((n+1)^{-1} u^{-2})$
remainder bounds for $-1 < \gamma < 0$, and half-period oscillation and pointwise estimates for
the associated trigonometric weights $w_{\cos}$ and $w_{\sin}$.

All proofs use standard Lean axioms.

## Main declarations

* `PaperLib.CesaroZygmund.cesaroCoeff_neg_of_lt_zero`,
  `PaperLib.CesaroZygmund.cesaroCoeff_abs_antitone`,
  `PaperLib.CesaroZygmund.cesaroCoeff_pred_div`,
  `PaperLib.CesaroZygmund.sum_cesaroCoeff_sub_one`,
  `PaperLib.CesaroZygmund.cesaroCoeff_rpow_bounds`: auxiliary sign, antitonicity, ratio,
  partial-sum, and two-sided power bounds for `PaperLib.Real.cesaroCoeff`.
* `PaperLib.CesaroZygmund.dirichletKernel1D`, `PaperLib.CesaroZygmund.dirichletKernel1D_def`,
  `PaperLib.CesaroZygmund.dirichletKernel1D_zero`, `PaperLib.CesaroZygmund.dirichletKernel1D_even`,
  `PaperLib.CesaroZygmund.continuous_dirichletKernel1D`,
  `PaperLib.CesaroZygmund.dirichletKernel1D_periodic`,
  `PaperLib.CesaroZygmund.two_mul_sin_mul_dirichletKernel1D`,
  `PaperLib.CesaroZygmund.dirichletKernel1D_eq_sin_div`: the half-normalized $2\pi$-periodic
  Dirichlet kernel $D_n$ and closed sine-ratio form.
* `PaperLib.CesaroZygmund.cesaroKernel`, `PaperLib.CesaroZygmund.cesaroKernel_def`,
  `PaperLib.CesaroZygmund.continuous_cesaroKernel`, `PaperLib.CesaroZygmund.cesaroKernel_cos_sum`,
  `PaperLib.CesaroZygmund.cesaroKernel_even`, `PaperLib.CesaroZygmund.cesaroKernel_periodic`,
  `PaperLib.CesaroZygmund.cesaroKernel_eval_zero`, `PaperLib.CesaroZygmund.abs_cesaroKernel_le_pos`,
  `PaperLib.CesaroZygmund.abs_cesaroKernel_le_neg`,
  `PaperLib.CesaroZygmund.not_abs_cesaroKernel_le_two_mul_of_neg`,
  `PaperLib.CesaroZygmund.integral_cesaroKernel`,
  `PaperLib.CesaroZygmund.integral_cesaroKernel_half`: the real-order Cesàro kernel
  $K_n^{(\alpha)}$, uniform bounds, threshold refutation at $u = 0$, and integral normalizations.
* `PaperLib.CesaroZygmund.zygmundPhi`, `PaperLib.CesaroZygmund.zygmundPhi_def`,
  `PaperLib.CesaroZygmund.cesaroKernel_sub_zygmundPhi_le`,
  `PaperLib.CesaroZygmund.cesaroKernel_sub_zygmundPhi_le_div_sq`: Zygmund's leading asymptotic term
  $\varphi_n^{(\gamma)}$ and quantitative remainder bounds on $(0, \pi]$.
* `PaperLib.CesaroZygmund.wCos`, `PaperLib.CesaroZygmund.wCos_def`, `PaperLib.CesaroZygmund.wSin`,
  `PaperLib.CesaroZygmund.wSin_def`, `PaperLib.CesaroZygmund.zygmundPhi_neg_eq`,
  `PaperLib.CesaroZygmund.abs_wCos_halfPeriod_sub_le`,
  `PaperLib.CesaroZygmund.abs_wSin_halfPeriod_sub_le`, `PaperLib.CesaroZygmund.abs_wCos_le`,
  `PaperLib.CesaroZygmund.abs_wSin_le`: oscillatory decomposition of $\varphi_n^{(-\beta)}$ and
  half-period variation and pointwise bounds for $0 < \beta < 1$.
-/

public section

namespace PaperLib.CesaroZygmund
open MeasureTheory Set Filter
open scoped _root_.Real Interval Topology

/-! ### Section 1: Auxiliary Cesàro coefficient lemmas -/

/-- For `-1 < γ < 0` and `k ≥ 1`, `PaperLib.Real.cesaroCoeff (γ - 1) k < 0`. -/
theorem cesaroCoeff_neg_of_lt_zero {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0)
    {k : ℕ} (hk : 1 ≤ k) : PaperLib.Real.cesaroCoeff (γ - 1) k < 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp [hγ0]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, PaperLib.Real.cesaroCoeff_succ]
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (ih (Nat.le_add_left 1 m)) ?_)
      (by positivity)
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- For `-1 < γ < 0`, `|PaperLib.Real.cesaroCoeff (γ - 1) k|` is antitone on `k ≥ 1`. -/
theorem cesaroCoeff_abs_antitone {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) :
    |PaperLib.Real.cesaroCoeff (γ - 1) k| ≤ |PaperLib.Real.cesaroCoeff (γ - 1) j| := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hjk ih =>
    refine le_trans ?_ ih
    rw [PaperLib.Real.cesaroCoeff_succ, abs_div, abs_mul]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hj hjk
    rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) + 1 + (γ - 1)), abs_of_pos hk_pos,
      div_le_iff₀ hk_pos]
    nlinarith [abs_nonneg (PaperLib.Real.cesaroCoeff (γ - 1) k)]

/-- Ratio identity connecting `PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)` and
`PaperLib.Real.cesaroCoeff γ n` for `γ > -1`. -/
theorem cesaroCoeff_pred_div {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    PaperLib.Real.cesaroCoeff (γ - 1) (n + 1) / PaperLib.Real.cesaroCoeff γ n = γ / (n + 1) := by
  have h1 := PaperLib.Real.cesaroCoeff_succ (γ - 1) n
  have h2 := PaperLib.Real.one_add_mul_cesaroCoeff_add_one (γ - 1) n
  rw [sub_add_cancel] at h2
  have hc : PaperLib.Real.cesaroCoeff γ n ≠ 0 := PaperLib.Real.cesaroCoeff_ne_zero hγ n
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [h1]; field_simp [hc, hn]; linarith

/-- Partial sum identity:
`∑ k ∈ Finset.range (n + 1), PaperLib.Real.cesaroCoeff (α - 1) k =`
`PaperLib.Real.cesaroCoeff α n`. -/
theorem sum_cesaroCoeff_sub_one (α : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), PaperLib.Real.cesaroCoeff (α - 1) k =
      PaperLib.Real.cesaroCoeff α n := by
  simpa only [sub_add_cancel] using PaperLib.Real.sum_cesaroCoeff_range_succ (α - 1) n

/-- Two-sided power bounds `c₁ * n ^ α ≤ PaperLib.Real.cesaroCoeff α n ≤ c₂ * n ^ α`
for `α > -1` and `n ≥ 1`. -/
theorem cesaroCoeff_rpow_bounds {α : ℝ} (hα : -1 < α) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * (n : ℝ) ^ α ≤ PaperLib.Real.cesaroCoeff α n ∧
        PaperLib.Real.cesaroCoeff α n ≤ c₂ * (n : ℝ) ^ α := by
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ :=
    PaperLib.Real.exists_pos_mul_rpow_lt_cesaroCoeff_of_neg_one_lt hα
  exact ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ⟨(h n hn).1.le, (h n hn).2.le⟩⟩

private lemma cesaroCoeff_eq_ringChoose (α : ℝ) (k : ℕ) :
    PaperLib.Real.cesaroCoeff α k = Ring.choose (α + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdp : ((k + 1).factorial : ℝ) * Ring.choose (α + ↑(k + 1)) (k + 1) =
        ((k : ℝ) + 1 + α) * ((k.factorial : ℝ) * Ring.choose (α + k) k) := by
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
        ← Ring.descPochhammer_eq_factorial_smul_choose, descPochhammer_succ_left,
        Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_comp,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one]
      push_cast; ring_nf
    rw [PaperLib.Real.cesaroCoeff_succ, ih, Nat.factorial_succ, Nat.cast_mul] at *
    have hdp' : ((k : ℝ) + 1) * Ring.choose (α + ↑(k + 1)) (k + 1) =
        ((k : ℝ) + 1 + α) * Ring.choose (α + ↑k) k := by
      refine mul_left_cancel₀
        (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial : ℝ) ≠ 0) ?_
      push_cast at hdp ⊢; linear_combination hdp
    exact ((eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr
      (by linear_combination hdp')).symm

/-! ### Section 2: 1D Dirichlet and Cesàro kernels -/

/-- One-dimensional half-normalized Dirichlet kernel
`D_n(u) = 1 / 2 + ∑ k ∈ Finset.Icc 1 n, cos (k * u)`. -/
noncomputable def dirichletKernel1D (n : ℕ) (u : ℝ) : ℝ :=
  1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * u)

/-- Equational specification of `dirichletKernel1D`. -/
theorem dirichletKernel1D_def (n : ℕ) (u : ℝ) :
    dirichletKernel1D n u = 1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * u) := by rfl

@[simp]
theorem dirichletKernel1D_zero (u : ℝ) : dirichletKernel1D 0 u = 1 / 2 := by
  simp [dirichletKernel1D_def]

@[simp]
theorem dirichletKernel1D_even (n : ℕ) (u : ℝ) :
    dirichletKernel1D n (-u) = dirichletKernel1D n u := by
  simp [dirichletKernel1D_def]

/-- Continuity of `dirichletKernel1D n`. -/
theorem continuous_dirichletKernel1D (n : ℕ) : Continuous (dirichletKernel1D n) := by
  unfold dirichletKernel1D; fun_prop

/-- The one-dimensional Dirichlet kernel is `2π`-periodic. -/
theorem dirichletKernel1D_periodic (n : ℕ) :
    Function.Periodic (dirichletKernel1D n) (2 * π) := fun u ↦ by
  simp only [dirichletKernel1D_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_add, ← Real.cos_add_nat_mul_two_pi (k * u) k]

/-- Trigonometric product identity `2 * sin (u / 2) * D_n(u) = sin ((n + 1 / 2) * u)`. -/
theorem two_mul_sin_mul_dirichletKernel1D (n : ℕ) (u : ℝ) :
    2 * Real.sin (u / 2) * dirichletKernel1D n u = Real.sin ((n + 1 / 2) * u) := by
  induction n with
  | zero => rw [dirichletKernel1D_zero]; ring_nf
  | succ n ih =>
    rw [dirichletKernel1D_def, Finset.sum_Icc_succ_top (Nat.succ_pos n),
      show 1 / 2 + ((∑ k ∈ Finset.Icc 1 n, Real.cos (↑k * u)) + Real.cos (↑(n + 1) * u)) =
        dirichletKernel1D n u + Real.cos (↑(n + 1) * u) by rw [dirichletKernel1D_def]; ring,
      mul_add, ih, show 2 * Real.sin (u / 2) * Real.cos (↑(n + 1) * u) =
        Real.sin ((↑(n + 1) + 1 / 2) * u) - Real.sin ((↑n + 1 / 2) * u) from by
        rw [show (↑(n + 1) + 1 / 2) * u = ↑(n + 1) * u + u / 2 by push_cast; ring,
          show (↑n + 1 / 2) * u = ↑(n + 1) * u - u / 2 by push_cast; ring,
          Real.sin_add, Real.sin_sub]; ring]
    linarith

/-- Closed trigonometric form of the Dirichlet kernel whenever `sin (u / 2) ≠ 0`. -/
theorem dirichletKernel1D_eq_sin_div {u : ℝ} (hu : Real.sin (u / 2) ≠ 0) (n : ℕ) :
    dirichletKernel1D n u = Real.sin ((n + 1 / 2) * u) / (2 * Real.sin (u / 2)) :=
  (eq_div_iff (mul_ne_zero two_ne_zero hu)).mpr
    (by rw [mul_comm, two_mul_sin_mul_dirichletKernel1D])

/-- One-dimensional Cesàro `(C; α)` kernel
`K_n^α(u) = (PaperLib.Real.cesaroCoeff α n)⁻¹`
`∑_{k=0}^n PaperLib.Real.cesaroCoeff (α - 1) (n - k) D_k(u)`. -/
noncomputable def cesaroKernel (α : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (PaperLib.Real.cesaroCoeff α n)⁻¹ *
    ∑ k ∈ Finset.range (n + 1),
      PaperLib.Real.cesaroCoeff (α - 1) (n - k) * dirichletKernel1D k u

/-- Equational specification of `cesaroKernel`. -/
theorem cesaroKernel_def (α : ℝ) (n : ℕ) (u : ℝ) :
    cesaroKernel α n u = (PaperLib.Real.cesaroCoeff α n)⁻¹ *
      ∑ k ∈ Finset.range (n + 1),
        PaperLib.Real.cesaroCoeff (α - 1) (n - k) * dirichletKernel1D k u := by rfl

/-- Continuity of `cesaroKernel α n`. -/
theorem continuous_cesaroKernel (α : ℝ) (n : ℕ) : Continuous (cesaroKernel α n) := by
  unfold cesaroKernel dirichletKernel1D; fun_prop

/-- Cosine sum expansion of the Cesàro kernel for `α > -1`. -/
theorem cesaroKernel_cos_sum {α : ℝ} (hα : -1 < α) (n : ℕ) (u : ℝ) :
    cesaroKernel α n u = 1 / 2 +
      ∑ j ∈ Finset.Icc 1 n,
        (PaperLib.Real.cesaroCoeff α (n - j) / PaperLib.Real.cesaroCoeff α n) *
          Real.cos (j * u) := by
  have hcos : (∑ k ∈ Finset.range (n + 1),
        PaperLib.Real.cesaroCoeff (α - 1) (n - k) * ∑ j ∈ Finset.Icc 1 k, Real.cos (↑j * u)) =
      ∑ j ∈ Finset.Icc 1 n, PaperLib.Real.cesaroCoeff α (n - j) * Real.cos (↑j * u) := by
    rw [Finset.sum_congr rfl fun k hk ↦ show
        PaperLib.Real.cesaroCoeff (α - 1) (n - k) * ∑ j ∈ Finset.Icc 1 k, Real.cos (↑j * u) =
        ∑ j ∈ Finset.Icc 1 n,
          if j ≤ k then
            PaperLib.Real.cesaroCoeff (α - 1) (n - k) * Real.cos (↑j * u)
          else 0 from by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega) fun _ _ ↦ rfl,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := (Finset.mem_Icc.mp hj).2
    have href := Finset.sum_Ico_reflect (fun r ↦ PaperLib.Real.cesaroCoeff (α - 1) r) j
      (m := n + 1) (n := n) le_rfl
    simp only [Nat.sub_self] at href
    rw [show ∑ k ∈ Finset.range (n + 1),
          (if j ≤ k then
            PaperLib.Real.cesaroCoeff (α - 1) (n - k) * Real.cos (↑j * u)
          else 0) =
        (∑ k ∈ Finset.Ico j (n + 1), PaperLib.Real.cesaroCoeff (α - 1) (n - k)) *
          Real.cos (↑j * u) from by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul]
        congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
      href, show n + 1 - j = n - j + 1 by omega, Nat.Ico_zero_eq_range,
      sum_cesaroCoeff_sub_one]
  rw [cesaroKernel_def]; simp_rw [dirichletKernel1D_def, mul_add, Finset.sum_add_distrib]
  rw [show ∑ k ∈ Finset.range (n + 1), PaperLib.Real.cesaroCoeff (α - 1) (n - k) * (1 / 2 : ℝ) =
      1 / 2 * PaperLib.Real.cesaroCoeff α n from by
    have href := Finset.sum_range_reflect (fun r ↦ PaperLib.Real.cesaroCoeff (α - 1) r) (n + 1)
    simp only [Nat.add_sub_cancel] at href
    rw [← Finset.sum_mul, mul_comm, href, sum_cesaroCoeff_sub_one],
    hcos, mul_add, Finset.mul_sum]
  have hc_ne := PaperLib.Real.cesaroCoeff_ne_zero hα n
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem cesaroKernel_even (α : ℝ) (n : ℕ) (u : ℝ) :
    cesaroKernel α n (-u) = cesaroKernel α n u := by
  simp [cesaroKernel_def]

/-- The Cesàro kernel is `2π`-periodic in `u`. -/
theorem cesaroKernel_periodic (α : ℝ) (n : ℕ) :
    Function.Periodic (cesaroKernel α n) (2 * π) := fun u ↦ by
  simp only [cesaroKernel_def]; congr 2; ext k; rw [dirichletKernel1D_periodic k u]

private lemma cesaroCoeff_add_one_div_succ {γ : ℝ} (hγ : -1 < γ) (m : ℕ) :
    PaperLib.Real.cesaroCoeff (γ + 1) m / PaperLib.Real.cesaroCoeff γ (m + 1) =
      (m + 1) / (1 + γ) := by
  have h1 := PaperLib.Real.one_add_mul_cesaroCoeff_add_one γ m
  have h2 := PaperLib.Real.cesaroCoeff_succ γ m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hc1 : PaperLib.Real.cesaroCoeff γ (m + 1) ≠ 0 :=
    PaperLib.Real.cesaroCoeff_ne_zero hγ (m + 1)
  rw [div_eq_div_iff hc1 h1γ.ne', h2]
  field_simp [hm1.ne']
  linear_combination h1

/-- Evaluation of the Cesàro kernel at `u = 0` for `γ > -1`. -/
theorem cesaroKernel_eval_zero {γ : ℝ} (hγ : -1 < γ) (n : ℕ) :
    cesaroKernel γ n 0 = n / (1 + γ) + 1 / 2 := by
  rw [cesaroKernel_cos_sum hγ n 0]; simp only [mul_zero, Real.cos_zero, mul_one]
  cases n with
  | zero => simp
  | succ m =>
    have href := Finset.sum_Ico_reflect (fun r ↦ PaperLib.Real.cesaroCoeff γ r) 1
      (m := m + 2) (n := m + 1) le_rfl
    simp only [Nat.sub_self, show m + 1 + 1 - 1 = m + 1 by omega,
      Nat.Ico_zero_eq_range] at href
    rw [show ∑ j ∈ Finset.Icc 1 (m + 1),
          PaperLib.Real.cesaroCoeff γ (m + 1 - j) / PaperLib.Real.cesaroCoeff γ (m + 1) =
        PaperLib.Real.cesaroCoeff (γ + 1) m / PaperLib.Real.cesaroCoeff γ (m + 1) from by
      rw [← Finset.sum_div, ← Finset.Ico_add_one_right_eq_Icc,
        show m + 1 + 1 = m + 2 by omega, href, PaperLib.Real.sum_cesaroCoeff_range_succ],
      cesaroCoeff_add_one_div_succ hγ m]
    push_cast; ring

/-- Positive-order uniform bound: for `γ > 0` and `n ≥ 1`, `|K_n^γ(u)| ≤ 2 * n`. -/
theorem abs_cesaroKernel_le_pos {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    |cesaroKernel γ n u| ≤ 2 * n := by
  have hγ1 : -1 < γ := by linarith
  rw [cesaroKernel_cos_sum hγ1 n u]
  have hsum : |∑ j ∈ Finset.Icc 1 n,
      (PaperLib.Real.cesaroCoeff γ (n - j) / PaperLib.Real.cesaroCoeff γ n) *
        Real.cos (↑j * u)| ≤ (n : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ show
      |(PaperLib.Real.cesaroCoeff γ (n - j) / PaperLib.Real.cesaroCoeff γ n) *
          Real.cos (↑j * u)| ≤ (1 : ℝ) by
      rw [abs_mul, abs_of_pos
        (div_pos (PaperLib.Real.cesaroCoeff_pos hγ1 _) (PaperLib.Real.cesaroCoeff_pos hγ1 _))]
      have hle1 := (div_le_one (PaperLib.Real.cesaroCoeff_pos hγ1 n)).mpr
        (PaperLib.Real.cesaroCoeff_mono hγ.le (Nat.sub_le n j))
      nlinarith [Real.abs_cos_le_one (↑j * u), abs_nonneg (Real.cos (↑j * u))]).trans_eq
      (by simp))
  linarith [abs_add_le (1 / 2 : ℝ) (∑ j ∈ Finset.Icc 1 n,
    (PaperLib.Real.cesaroCoeff γ (n - j) / PaperLib.Real.cesaroCoeff γ n) * Real.cos (↑j * u)),
    show (1 : ℝ) ≤ n from by exact_mod_cast hn,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]

/-- Uniform bound for `γ > -1` and `n ≥ 1`:
`|K_n^γ(u)| ≤ (1 / (1 + γ) + 1 / 2) * n`. -/
theorem abs_cesaroKernel_le_neg {γ : ℝ} (hγ1 : -1 < γ) {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    |cesaroKernel γ n u| ≤ (1 / (1 + γ) + 1 / 2) * n := by
  have hle_zero : |cesaroKernel γ n u| ≤ cesaroKernel γ n 0 := by
    rw [cesaroKernel_cos_sum hγ1 n u, cesaroKernel_cos_sum hγ1 n 0]
    refine (abs_add_le _ _).trans ?_
    rw [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_pos
        (div_pos (PaperLib.Real.cesaroCoeff_pos hγ1 _) (PaperLib.Real.cesaroCoeff_pos hγ1 _)),
      mul_zero, Real.cos_zero, mul_one]
    exact mul_le_of_le_one_right (div_pos (PaperLib.Real.cesaroCoeff_pos hγ1 _)
      (PaperLib.Real.cesaroCoeff_pos hγ1 _)).le (Real.abs_cos_le_one _)
  rw [cesaroKernel_eval_zero hγ1 n] at hle_zero
  exact hle_zero.trans (by
    rw [add_mul, one_div_mul_eq_div]; linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])

/-- Refutation of the uniform constant `2` for negative orders `-1 < γ ≤ -1 / 2` at `u = 0`. -/
theorem not_abs_cesaroKernel_le_two_mul_of_neg {γ : ℝ} (hγ1 : -1 < γ) (hγ2 : γ ≤ -1 / 2)
    {n : ℕ} (hn : 1 ≤ n) : ¬ |cesaroKernel γ n 0| ≤ 2 * n := by
  rw [cesaroKernel_eval_zero hγ1 n]
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1γ : 0 < 1 + γ := by linarith
  have hdiv : 2 * (n : ℝ) ≤ n / (1 + γ) := by rw [le_div_iff₀ h1γ]; nlinarith [hn_ge1]
  rw [abs_of_nonneg (by positivity)]; linarith

private lemma integral_cesaroKernel_aux {α : ℝ} (hα : -1 < α) (n : ℕ) (a b : ℝ)
    (hcos : ∀ j : ℕ, 1 ≤ j → ∫ u in a..b, Real.cos ((j : ℝ) * u) = 0) :
    ∫ u in a..b, cesaroKernel α n u = (b - a) / 2 := by
  simp_rw [cesaroKernel_cos_sum hα n]
  have hint : ∀ j ∈ Finset.Icc 1 n, IntervalIntegrable
      (fun u : ℝ ↦
        (PaperLib.Real.cesaroCoeff α (n - j) / PaperLib.Real.cesaroCoeff α n) *
          Real.cos (↑j * u))
      volume a b := fun j _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
      (PaperLib.Real.cesaroCoeff α (n - j) / PaperLib.Real.cesaroCoeff α n) *
        Real.cos (↑j * u)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun u : ℝ ↦
      ∑ j ∈ Finset.Icc 1 n,
        (PaperLib.Real.cesaroCoeff α (n - j) / PaperLib.Real.cesaroCoeff α n) *
          Real.cos (↑j * u))
      (continuous_const.intervalIntegrable a b) ((IntervalIntegrable.sum (Finset.Icc 1 n)
        hint).congr_ae (ae_of_all _ fun u ↦ by simp only [Finset.sum_apply])),
    intervalIntegral.integral_const, intervalIntegral.integral_finsetSum hint,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [intervalIntegral.integral_const_mul, hcos j (Finset.mem_Icc.mp hj).1, mul_zero],
    add_zero, smul_eq_mul]; ring

private lemma integral_cos_nat_mul_pi {a : ℝ} (ha : a = -π ∨ a = 0) {j : ℕ} (hj : 1 ≤ j) :
    ∫ u in a..π, Real.cos ((j : ℝ) * u) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left Real.cos (by positivity : (j : ℝ) ≠ 0)
    (a := a) (b := π)
  have hs : Real.sin ((j : ℝ) * π) = 0 := by simp
  rcases ha with rfl | rfl <;> (rw [integral_cos] at h; simp only [hs, mul_neg, Real.sin_neg,
    mul_zero, Real.sin_zero, neg_zero, sub_zero, smul_zero] at h; exact h)

/-- Normalization of the Cesàro kernel on `[-π, π]` for `α > -1`. -/
theorem integral_cesaroKernel {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (1 / π) * ∫ u in (-π)..π, cesaroKernel α n u = 1 := by
  rw [integral_cesaroKernel_aux hα n (-π) π fun j hj ↦ integral_cos_nat_mul_pi (Or.inl rfl) hj]
  field_simp; ring

/-- Half-interval normalization of the Cesàro kernel on `[0, π]` for `α > -1`. -/
theorem integral_cesaroKernel_half {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (2 / π) * ∫ u in (0 : ℝ)..π, cesaroKernel α n u = 1 := by
  rw [integral_cesaroKernel_aux hα n 0 π fun j hj ↦ integral_cos_nat_mul_pi (Or.inr rfl) hj]
  field_simp; ring

/-! ### Section 3: Zygmund asymptotic approximation and remainder bounds -/

/-- Zygmund leading asymptotic term `φ_n^α(u)` for the Cesàro kernel `K_n^α(u)`. -/
noncomputable def zygmundPhi (α : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.sin ((n + 1 / 2 + α / 2) * u - α * π / 2) /
    (PaperLib.Real.cesaroCoeff α n * (2 * Real.sin (u / 2)) ^ (1 + α))

/-- Equational specification of `zygmundPhi`. -/
theorem zygmundPhi_def (α : ℝ) (n : ℕ) (u : ℝ) :
    zygmundPhi α n u = Real.sin ((n + 1 / 2 + α / 2) * u - α * π / 2) /
      (PaperLib.Real.cesaroCoeff α n * (2 * Real.sin (u / 2)) ^ (1 + α)) := by rfl

private lemma one_sub_exp_neg_I_mul {u : ℝ} :
    (1 : ℂ) - Complex.exp (-(Complex.I * u)) =
      ((2 * Real.sin (u / 2) : ℝ) : ℂ) * Complex.exp (((π / 2 - u / 2 : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Real.cos_pi_div_two_sub]
    have h1 := Real.cos_two_mul' (u / 2); have h2 := Real.sin_sq_add_cos_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1; linarith
  · simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg,
      Real.sin_pi_div_two_sub]
    linarith [show Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) by
      simpa [show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)]

private lemma zygmundPhi_eq_im_cpow {γ : ℝ} (hγ1 : -1 < γ) (n : ℕ) {u : ℝ}
    (hu0 : 0 < u) (huπ : u ≤ π) :
    zygmundPhi γ n u = (Complex.exp (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I) /
        ((1 : ℂ) - Complex.exp (-(Complex.I * u))) ^ (γ : ℂ)).im /
        (PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2))) := by
  have hs_pos : 0 < 2 * Real.sin (u / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  set s : ℝ := 2 * Real.sin (u / 2); set θ : ℝ := π / 2 - u / 2
  have hw : (1 : ℂ) - Complex.exp (-(Complex.I * u)) =
      Complex.exp ((Real.log s : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [one_sub_exp_neg_I_mul, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs_pos]
  have hlog : Complex.log ((1 : ℂ) - Complex.exp (-(Complex.I * u))) =
      (Real.log s : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hw]; refine Complex.log_exp ?_ ?_ <;> simp only [Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero,
      zero_add, θ] <;> linarith [Real.pi_pos, hu0, huπ]
  have hcpow : ((1 : ℂ) - Complex.exp (-(Complex.I * u))) ^ (γ : ℂ) =
      ((s ^ γ : ℝ) : ℂ) * Complex.exp (((γ * θ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (hw ▸ Complex.exp_ne_zero _), hlog, add_mul, Complex.exp_add,
      Real.rpow_def_of_pos hs_pos, Complex.ofReal_exp]
    congr 2 <;> (try simp only [θ]) <;> push_cast <;> ring
  rw [show Complex.exp (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I) /
        ((1 : ℂ) - Complex.exp (-(Complex.I * u))) ^ (γ : ℂ) =
      ((s ^ (-γ) : ℝ) : ℂ) * Complex.exp (((((n : ℝ) + 1 / 2 + γ / 2) * u -
        γ * π / 2 : ℝ) : ℂ) * Complex.I) from by
      rw [hcpow, div_eq_mul_inv, mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hs_pos.le,
        ← Complex.exp_neg, mul_comm (((s ^ (-γ) : ℝ) : ℂ)), ← mul_assoc, ← Complex.exp_add,
        mul_comm (Complex.exp _)]; congr 2; simp only [θ]; push_cast; ring,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, zygmundPhi_def, Real.rpow_add hs_pos, Real.rpow_one,
    Real.rpow_neg hs_pos.le]
  field_simp [(PaperLib.Real.cesaroCoeff_pos hγ1 n).ne', (Real.rpow_pos_of_pos hs_pos γ).ne']

private lemma abel_sum_Ico_bound {b : ℕ → ℝ} {z : ℂ} {B : ℝ} (n : ℕ)
    (hb_pos : ∀ k, n + 1 ≤ k → 0 ≤ b k) (hb_anti : ∀ k, n + 1 ≤ k → b (k + 1) ≤ b k)
    (hz_bound : ∀ m, ‖∑ k ∈ Finset.Ico (n + 1) m, z ^ k‖ ≤ B) (m : ℕ) :
    ‖∑ k ∈ Finset.Ico (n + 1) (n + 1 + m), (b k : ℂ) * z ^ k‖ ≤ b (n + 1) * B := by
  let S : ℕ → ℂ := fun m' ↦ ∑ k ∈ Finset.Ico (n + 1) m', z ^ k
  have hid : ∀ m' : ℕ, ∑ k ∈ Finset.Ico (n + 1) (n + 1 + m'), (b k : ℂ) * z ^ k =
      (b (n + m') : ℂ) * S (n + 1 + m') +
        ∑ k ∈ Finset.Ico (n + 1) (n + m'), ((b k - b (k + 1) : ℝ) : ℂ) * S (k + 1) := fun m' ↦ by
    induction m' with
    | zero => simp [S]
    | succ m' ih =>
      rw [show n + 1 + (m' + 1) = (n + 1 + m') + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        ih]
      cases m' with
      | zero => simp [S]
      | succ m'' =>
        rw [show n + (m'' + 1 + 1) = n + (m'' + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
          show z ^ (n + 1 + (m'' + 1)) = S (n + 1 + (m'' + 1) + 1) - S (n + 1 + (m'' + 1)) from by
            simp only [S]; rw [Finset.sum_Ico_succ_top (by omega), add_sub_cancel_left],
          show n + (m'' + 1) + 1 = n + m'' + 2 by omega,
          show n + 1 + (m'' + 1) = n + m'' + 2 by omega]; push_cast; ring
  cases m with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg (hb_pos (n + 1) le_rfl) ((norm_nonneg (S 0)).trans (hz_bound 0))
  | succ m' =>
    rw [hid (m' + 1)]
    have h1 : ‖(b (n + (m' + 1)) : ℂ) * S (n + 1 + (m' + 1))‖ ≤ b (n + m' + 1) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_pos _ (by omega)),
        show n + (m' + 1) = n + m' + 1 by omega]
      exact mul_le_mul_of_nonneg_left (hz_bound _) (hb_pos _ (by omega))
    have h2 : ‖∑ k ∈ Finset.Ico (n + 1) (n + (m' + 1)),
        ((b k - b (k + 1) : ℝ) : ℂ) * S (k + 1)‖ ≤
        ∑ k ∈ Finset.Ico (n + 1) (n + (m' + 1)), (b k - b (k + 1)) * B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
        have hk_ge := (Finset.mem_Ico.mp hk).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hb_anti k hk_ge))]
        exact mul_le_mul_of_nonneg_left (hz_bound _) (sub_nonneg.mpr (hb_anti k hk_ge)))
    have htel := Finset.sum_Ico_sub (fun k ↦ -b k) (show n + 1 ≤ n + m' + 1 by omega)
    simp only [neg_sub_neg] at htel
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [← Finset.sum_mul, show n + (m' + 1) = n + m' + 1 by omega, htel]; ring

private lemma cpow_sub_partial_sum_radial_bound {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) (n : ℕ)
    {u : ℝ} (hu0 : 0 < u) (huπ : u ≤ π) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖(1 : ℂ) / ((1 : ℂ) - (r : ℂ) * Complex.exp (-(Complex.I * u))) ^ (γ : ℂ) -
      ∑ k ∈ Finset.range (n + 1),
        (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) *
          ((r : ℂ) * Complex.exp (-(Complex.I * u))) ^ k‖ ≤
    |PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)| / Real.sin (u / 2) := by
  have hsin_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set z : ℂ := Complex.exp (-(Complex.I * u))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hz_partial : ∀ m : ℕ,
      ‖∑ k ∈ Finset.Ico (n + 1) m, z ^ k‖ ≤ 1 / Real.sin (u / 2) := fun m ↦ by
    rcases le_or_gt m (n + 1) with hm | hm
    · rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty, norm_zero]; positivity
    · have htel : ((1 : ℂ) - z) * ∑ k ∈ Finset.Ico (n + 1) m, z ^ k = z ^ (n + 1) - z ^ m := by
        rw [Finset.mul_sum]; have hs := Finset.sum_Ico_sub (fun k ↦ -z ^ k) hm.le
        simp only [neg_sub_neg] at hs
        rw [Finset.sum_congr rfl (fun k _ ↦ by rw [sub_mul, one_mul, ← pow_succ']), ← hs]
      have h1z : ‖(1 : ℂ) - z‖ = 2 * Real.sin (u / 2) := by
        rw [one_sub_exp_neg_I_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hprod : (2 * Real.sin (u / 2)) * ‖∑ k ∈ Finset.Ico (n + 1) m, z ^ k‖ ≤ 2 := by
        rw [← h1z, ← norm_mul, htel]
        exact (norm_sub_le _ _).trans_eq (by simp only [norm_pow, hz_norm, one_pow]; norm_num)
      rw [le_div_iff₀ hsin_pos]; linarith
  have hxr_eball : (r : ℂ) * z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, hz_norm, mul_one]; exact hr.2
  have hhas : HasSum
      (fun k : ℕ ↦ (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k)
      (1 / (1 - (r : ℂ) * z) ^ (γ : ℂ)) := by
    simpa only [zero_add] using ((Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero
      (γ : ℂ)).hasSum hxr_eball).congr_fun fun k ↦ by
        simp only [FormalMultilinearSeries.ofScalars, smul_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn,
          Finset.prod_const, Finset.card_fin]
        rw [show Ring.choose ((γ : ℂ) + ↑k - 1) k = (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) by
          rw [cesaroCoeff_eq_ringChoose (γ - 1) k, Complex.ofReal_choose]; congr 1; push_cast; ring]
  have hlim : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico (n + 1) (n + 1 + m),
        (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k) atTop
      (𝓝 (1 / (1 - (r : ℂ) * z) ^ (γ : ℂ) -
        ∑ k ∈ Finset.range (n + 1),
          (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k)) :=
    ((hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat (n + 1))).sub_const _).congr fun m ↦ by
      dsimp only [Function.comp_def]; rw [add_comm m (n + 1)]
      have hcon := Finset.sum_Ico_consecutive
        (fun k ↦ (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k)
        (Nat.zero_le (n + 1)) (by omega : n + 1 ≤ n + 1 + m)
      simp only [Nat.Ico_zero_eq_range] at hcon; exact (eq_sub_of_add_eq' hcon).symm
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun m ↦ ?_)
  let b : ℕ → ℝ := fun k ↦ -PaperLib.Real.cesaroCoeff (γ - 1) k * r ^ k
  rw [show ∑ k ∈ Finset.Ico (n + 1) (n + 1 + m),
        (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k =
      -∑ k ∈ Finset.Ico (n + 1) (n + 1 + m), (b k : ℂ) * z ^ k from by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [b, mul_pow, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring,
    norm_neg]
  refine (abel_sum_Ico_bound n (fun k hk ↦ mul_nonneg (neg_nonneg.mpr
      (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega)).le) (pow_nonneg hr.1.le k))
    (fun k hk ↦ mul_le_mul (by
        have := cesaroCoeff_abs_antitone hγ1 hγ0 (by omega) (Nat.le_succ k)
        rwa [abs_of_neg (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega)),
          abs_of_neg (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega))] at this)
      (pow_le_pow_of_le_one hr.1.le hr.2.le (Nat.le_succ k)) (pow_nonneg hr.1.le (k + 1))
      (neg_nonneg.mpr (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega)).le)) hz_partial m).trans ?_
  rw [mul_one_div, div_le_div_iff_of_pos_right hsin_pos]
  simp only [abs_of_neg (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega : 1 ≤ n + 1))]
  exact mul_le_of_le_one_right (neg_nonneg.mpr (cesaroCoeff_neg_of_lt_zero hγ1 hγ0 (by omega)).le)
    (pow_le_one₀ hr.1.le hr.2.le)

private lemma cesaroKernel_mul_sin_eq_im {γ : ℝ} (hγ1 : -1 < γ) (n : ℕ) (u : ℝ) :
    (Complex.exp (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I) *
        ∑ k ∈ Finset.range (n + 1),
          (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * Complex.exp (-(Complex.I * u)) ^ k).im =
    PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2)) * cesaroKernel γ n u := by
  rw [Finset.mul_sum, Complex.im_sum, Finset.sum_congr rfl fun k hk ↦ show
      (Complex.exp (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I) *
        ((PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * Complex.exp (-(Complex.I * u)) ^ k)).im =
      PaperLib.Real.cesaroCoeff (γ - 1) k * Real.sin (((n - k : ℕ) + 1 / 2) * u) from by
    rw [← Complex.exp_nat_mul, show (k : ℂ) * -(Complex.I * u) = -((k : ℂ) * u * Complex.I) by
        ring, mul_left_comm, ← Complex.exp_add,
      show (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I + -((k : ℂ) * u * Complex.I)) =
        ((((((n - k : ℕ) : ℝ) + 1 / 2) * u : ℝ) : ℂ)) * Complex.I by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im],
    (Finset.sum_range_reflect (fun k ↦
      PaperLib.Real.cesaroCoeff (γ - 1) k *
        Real.sin (((n - k : ℕ) + 1 / 2) * u)) (n + 1)).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by
        rw [show n + 1 - 1 - j = n - j by omega,
          Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])]
  simp_rw [← two_mul_sin_mul_dirichletKernel1D]
  rw [Finset.sum_congr rfl (fun j _ ↦ show
    PaperLib.Real.cesaroCoeff (γ - 1) (n - j) * (2 * Real.sin (u / 2) * dirichletKernel1D j u) =
    2 * Real.sin (u / 2) *
      (PaperLib.Real.cesaroCoeff (γ - 1) (n - j) * dirichletKernel1D j u) by ring),
    ← Finset.mul_sum, cesaroKernel_def]
  field_simp [PaperLib.Real.cesaroCoeff_ne_zero hγ1 n]

/-- Zygmund remainder bound:
`|K_n^γ(u) - φ_n^γ(u)| ≤ |γ| / (2 * (n + 1) * sin (u / 2) ^ 2)` for `-1 < γ < 0` and
`0 < u ≤ π`. -/
theorem cesaroKernel_sub_zygmundPhi_le {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) (n : ℕ)
    {u : ℝ} (hu0 : 0 < u) (huπ : u ≤ π) :
    |cesaroKernel γ n u - zygmundPhi γ n u| ≤
      |γ| / (2 * ((n : ℝ) + 1) * Real.sin (u / 2) ^ 2) := by
  have hsin_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set z : ℂ := Complex.exp (-(Complex.I * u))
  have h1z_slit : (1 : ℂ) - z ∈ Complex.slitPlane := by
    left; rw [one_sub_exp_neg_I_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two_sub]; nlinarith [sq_pos_of_pos hsin_pos]
  have hcont : ContinuousAt (fun r : ℝ ↦ ‖(1 : ℂ) / ((1 : ℂ) - (r : ℂ) * z) ^ (γ : ℂ) -
      ∑ k ∈ Finset.range (n + 1),
        (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * ((r : ℂ) * z) ^ k‖) 1 :=
    ContinuousAt.norm (.sub (.div continuousAt_const ((continuousAt_const.sub
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).cpow continuousAt_const
      (by simpa using h1z_slit)) (by simp [Complex.slitPlane_ne_zero h1z_slit])) (by fun_prop))
  have htail_one : ‖(1 : ℂ) / ((1 : ℂ) - z) ^ (γ : ℂ) -
        ∑ k ∈ Finset.range (n + 1), (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * z ^ k‖ ≤
      |PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)| / Real.sin (u / 2) :=
    le_of_tendsto (by simpa only [Complex.ofReal_one, one_mul] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
        fun r hr ↦ cpow_sub_partial_sum_radial_bound hγ1 hγ0 n hu0 huπ hr)
  have hden_pos : 0 < PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2)) :=
    mul_pos (PaperLib.Real.cesaroCoeff_pos hγ1 n) (by positivity)
  have him_le : |PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2)) *
      (cesaroKernel γ n u - zygmundPhi γ n u)| ≤
      |PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)| / Real.sin (u / 2) := by
    rw [show PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2)) *
        (cesaroKernel γ n u - zygmundPhi γ n u) =
        -(Complex.exp (((((n : ℝ) + 1 / 2) * u : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) / ((1 : ℂ) - z) ^ (γ : ℂ) -
            ∑ k ∈ Finset.range (n + 1),
              (PaperLib.Real.cesaroCoeff (γ - 1) k : ℂ) * z ^ k)).im from by
        rw [mul_sub, ← cesaroKernel_mul_sin_eq_im hγ1 n u, zygmundPhi_eq_im_cpow hγ1 n hu0 huπ,
          mul_div_cancel₀ _ hden_pos.ne']
        simp only [mul_sub, Complex.sub_im, one_div]
        rw [mul_comm (Complex.exp _), ← div_eq_mul_inv]; ring, abs_neg]
    exact (Complex.abs_im_le_norm _).trans (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact htail_one)
  rw [abs_mul, abs_of_pos hden_pos] at him_le
  refine ((le_div_iff₀' hden_pos).mpr him_le).trans_eq ?_
  have hdiv := congrArg abs (cesaroCoeff_pred_div hγ1 n)
  rw [abs_div, abs_of_pos (PaperLib.Real.cesaroCoeff_pos hγ1 n), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hdiv
  rw [show |PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)| / Real.sin (u / 2) /
        (PaperLib.Real.cesaroCoeff γ n * (2 * Real.sin (u / 2))) =
      (|PaperLib.Real.cesaroCoeff (γ - 1) (n + 1)| / PaperLib.Real.cesaroCoeff γ n) /
        (2 * Real.sin (u / 2) ^ 2) by ring,
    hdiv, div_div, mul_comm ((n : ℝ) + 1) (2 * Real.sin (u / 2) ^ 2)]; ring

/-- Zygmund remainder bound in inverse-square form:
`|K_n^γ(u) - φ_n^γ(u)| ≤ |γ| * π ^ 2 / (2 * (n + 1) * u ^ 2)` on `(0, π]`. -/
theorem cesaroKernel_sub_zygmundPhi_le_div_sq {γ : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) (n : ℕ)
    {u : ℝ} (hu0 : 0 < u) (huπ : u ≤ π) :
    |cesaroKernel γ n u - zygmundPhi γ n u| ≤
      |γ| * π ^ 2 / (2 * ((n : ℝ) + 1) * u ^ 2) := by
  refine (cesaroKernel_sub_zygmundPhi_le hγ1 hγ0 n hu0 huπ).trans ?_
  have hsin_ge : u / π ≤ Real.sin (u / 2) := by
    linarith [Real.mul_le_sin (x := u / 2) (by linarith) (by linarith),
      show 2 / π * (u / 2) = u / π by field_simp]
  have hpi := Real.pi_pos
  have hsq : u ^ 2 / π ^ 2 ≤ Real.sin (u / 2) ^ 2 := by
    rw [← div_pow]; exact sq_le_sq' (by linarith [div_nonneg hu0.le hpi.le]) hsin_ge
  refine (div_le_div_of_nonneg_left (abs_nonneg γ)
    (by positivity : 0 < 2 * ((n : ℝ) + 1) * (u ^ 2 / π ^ 2)) (by gcongr)).trans_eq ?_
  field_simp

/-! ### Section 4: Trigonometric weights and half-period oscillation bounds -/

/-- Cosine-coefficient weight
`wCos β t = cos (((1 - β) / 2) * t + β * π / 2) / sin (t / 2) ^ (1 - β)`. -/
noncomputable def wCos (β t : ℝ) : ℝ :=
  Real.cos (((1 - β) / 2) * t + β * π / 2) / (Real.sin (t / 2)) ^ (1 - β)

/-- Equational specification of `wCos`. -/
theorem wCos_def (β t : ℝ) :
    wCos β t = Real.cos (((1 - β) / 2) * t + β * π / 2) / (Real.sin (t / 2)) ^ (1 - β) := by rfl

/-- Sine-coefficient weight
`wSin β t = sin (((1 - β) / 2) * t + β * π / 2) / sin (t / 2) ^ (1 - β)`. -/
noncomputable def wSin (β t : ℝ) : ℝ :=
  Real.sin (((1 - β) / 2) * t + β * π / 2) / (Real.sin (t / 2)) ^ (1 - β)

/-- Equational specification of `wSin`. -/
theorem wSin_def (β t : ℝ) :
    wSin β t = Real.sin (((1 - β) / 2) * t + β * π / 2) / (Real.sin (t / 2)) ^ (1 - β) := by rfl

/-- Trigonometric expansion of `zygmundPhi (-β) n t` in terms of `wCos β t` and `wSin β t`. -/
theorem zygmundPhi_neg_eq {β : ℝ} (hβ1 : β < 1) (n : ℕ) {t : ℝ} (ht0 : 0 < t) (htπ : t ≤ π) :
    zygmundPhi (-β) n t = (PaperLib.Real.cesaroCoeff (-β) n * (2 : ℝ) ^ (1 - β))⁻¹ *
      (wCos β t * Real.sin (n * t) + wSin β t * Real.cos (n * t)) := by
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [zygmundPhi_def, wCos_def, wSin_def,
    show ((n : ℝ) + 1 / 2 + (-β) / 2) * t - (-β) * π / 2 =
      (n : ℝ) * t + (((1 - β) / 2) * t + β * π / 2) by ring,
    Real.sin_add, show 1 + (-β) = 1 - β by ring, Real.mul_rpow (by positivity) hsin_pos.le]
  field_simp [PaperLib.Real.cesaroCoeff_ne_zero (by linarith : -1 < -β) n,
    (Real.rpow_pos_of_pos two_pos (1 - β)).ne',
    (Real.rpow_pos_of_pos hsin_pos (1 - β)).ne']

private lemma sin_half_ge_div_of_mem {n i : ℕ} (hn : 2 ≤ n) (hi : 1 ≤ i) (hni : 2 * i + 1 ≤ n)
    {x : ℝ} (hx1 : 2 * (i : ℝ) * π / n ≤ x) (hx2 : x ≤ (2 * (i : ℝ) + 2) * π / n) :
    (i : ℝ) / n ≤ Real.sin (x / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rcases le_or_gt x π with hxπ | hxπ
  · have h1 : (i : ℝ) / n ≤ x / π := (div_le_div_iff₀ hn_pos Real.pi_pos).mpr
      (by nlinarith [(div_le_iff₀ hn_pos).mp hx1, Real.pi_pos])
    have hx_nn : 0 ≤ x := le_trans (by positivity) hx1
    linarith [Real.mul_le_sin (x := x / 2) (by positivity) (by linarith),
      show 2 / π * (x / 2) = x / π by field_simp]
  · have hni_r : 2 * (i : ℝ) + 1 ≤ n := by exact_mod_cast hni
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hx_top : x ≤ 3 * π / 2 := by
      have h1 : (2 * (i : ℝ) + 2) * π / n ≤ ((n : ℝ) + 1) * π / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
          hn_pos.le
      have h2 : ((n : ℝ) + 1) * π / n ≤ 3 * π / 2 := by
        rw [div_le_div_iff₀ hn_pos two_pos]; nlinarith [Real.pi_pos]
      linarith
    have hhalf : 1 / 2 ≤ Real.sin (x / 2) := by
      rw [← Real.sin_pi_sub (x / 2)]
      linarith [Real.mul_le_sin (x := π - x / 2) (by linarith [Real.pi_pos]) (by linarith),
        show (1 / 2 : ℝ) = 2 / π * (π / 4) by field_simp; ring,
        show 2 / π * (π / 4) ≤ 2 / π * (π - x / 2) by gcongr; linarith]
    have hin_le : (i : ℝ) / n ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos two_pos]; linarith
    linarith

private lemma trig_div_sin_rpow_halfPeriod_sub_le {g g' : ℝ → ℝ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hg_deriv : ∀ x, HasDerivAt g (g' x) x)
    (hg'_bound : ∀ x, |g' x| ≤ (1 - β) / 2) (hg_bound : ∀ x, |g x| ≤ 1) :
    ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) (π / n),
      |g (t + 2 * i * π / n) / Real.sin ((t + 2 * i * π / n) / 2) ^ (1 - β) -
        g (t + (2 * i + 1) * π / n) / Real.sin ((t + (2 * i + 1) * π / n) / 2) ^ (1 - β)| ≤
      π * (n : ℝ) ^ (1 - β) / (i : ℝ) ^ (2 - β) := by
  intro n hn i hi hni t ht
  have hn_pos : (0 : ℝ) < n := by positivity
  have hi_pos : (0 : ℝ) < i := by positivity
  set a : ℝ := t + 2 * i * π / n; set b : ℝ := t + (2 * i + 1) * π / n
  have hab : a ≤ b := by
    have : 2 * (i : ℝ) * π / n ≤ (2 * i + 1) * π / n := by gcongr; linarith
    dsimp only [a, b]; linarith
  have hsin_ge : ∀ x ∈ Icc a b, (i : ℝ) / n ≤ Real.sin (x / 2) := fun x hx ↦
    sin_half_ge_div_of_mem hn hi hni (by have := hx.1; dsimp only [a] at this; linarith [ht.1])
      (by have := hx.2; dsimp only [b] at this; linarith [ht.2,
        show (2 * (i : ℝ) + 1) * π / n + π / n = (2 * (i : ℝ) + 2) * π / n by ring])
  let f : ℝ → ℝ := fun x ↦ g x / Real.sin (x / 2) ^ (1 - β)
  let f' : ℝ → ℝ := fun x ↦ (g' x * Real.sin (x / 2) ^ (1 - β) -
      g x * ((1 - β) * (1 / 2 * Real.cos (x / 2)) * Real.sin (x / 2) ^ (1 - β - 1))) /
      (Real.sin (x / 2) ^ (1 - β)) ^ 2
  have hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x := fun x hx ↦ by
    have hsin_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le (div_pos hi_pos hn_pos) (hsin_ge x hx)
    have hc : (fun y : ℝ ↦ Real.sin (y / 2)) = Real.sin ∘ (fun y : ℝ ↦ y / 2) := rfl
    have hs_deriv : HasDerivAt (fun y : ℝ ↦ Real.sin (y / 2)) (1 / 2 * Real.cos (x / 2)) x := by
      rw [hc]
      exact ((Real.hasDerivAt_sin (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).congr_deriv
        (by ring)
    exact (((hg_deriv x).div (hs_deriv.rpow_const (p := 1 - β) (Or.inl hsin_pos.ne'))
      (Real.rpow_pos_of_pos hsin_pos _).ne').congr_deriv
      (by simp only [f']; ring)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico a b, ‖f' x‖ ≤ (n : ℝ) ^ (2 - β) / (i : ℝ) ^ (2 - β) := fun x hx ↦ by
    set s : ℝ := Real.sin (x / 2)
    have hsin_ge_x := hsin_ge x (Ico_subset_Icc_self hx)
    have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hi_pos hn_pos) hsin_ge_x
    have hf'_rw : f' x = g' x * s ^ (-(1 - β)) -
        g x * ((1 - β) / 2 * Real.cos (x / 2)) * s ^ (-(2 - β)) := by
      simp only [f', s]; rw [sub_div, mul_div_assoc,
        show s ^ (1 - β) / (s ^ (1 - β)) ^ 2 = s ^ (-(1 - β)) by
          rw [sq, div_mul_cancel_left₀ (Real.rpow_pos_of_pos hs_pos _).ne',
            Real.rpow_neg hs_pos.le],
        show g x * ((1 - β) * (1 / 2 * Real.cos (x / 2)) * s ^ (1 - β - 1)) /
            (s ^ (1 - β)) ^ 2 =
          g x * ((1 - β) / 2 * Real.cos (x / 2)) * (s ^ (1 - β - 1) / (s ^ (1 - β)) ^ 2) by
          ring,
        show s ^ (1 - β - 1) / (s ^ (1 - β)) ^ 2 = s ^ (-(2 - β)) by
          rw [← Real.rpow_natCast (s ^ (1 - β)) 2, ← Real.rpow_mul hs_pos.le,
            ← Real.rpow_sub hs_pos]; congr 1; ring]
    have h1 : |g' x * s ^ (-(1 - β))| ≤ (1 - β) / 2 * s ^ (-(2 - β)) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
      exact mul_le_mul (hg'_bound x) (Real.rpow_le_rpow_of_exponent_ge hs_pos (Real.sin_le_one _)
        (by linarith)) (Real.rpow_pos_of_pos hs_pos _).le (by linarith)
    have h2 : |g x * ((1 - β) / 2 * Real.cos (x / 2)) * s ^ (-(2 - β))| ≤
        (1 - β) / 2 * s ^ (-(2 - β)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos _),
        abs_of_nonneg (by linarith : 0 ≤ (1 - β) / 2)]
      exact mul_le_mul_of_nonneg_right (by
        calc |g x| * ((1 - β) / 2 * |Real.cos (x / 2)|) ≤ 1 * ((1 - β) / 2 * 1) := by
              gcongr; exacts [hg_bound x, Real.abs_cos_le_one _]
          _ = (1 - β) / 2 := by ring) (Real.rpow_pos_of_pos hs_pos _).le
    have hs_inv_le : s ^ (-(2 - β)) ≤ (n : ℝ) ^ (2 - β) / (i : ℝ) ^ (2 - β) := by
      rw [Real.rpow_neg hs_pos.le, ← Real.div_rpow hn_pos.le hi_pos.le, ← Real.inv_rpow hs_pos.le]
      refine Real.rpow_le_rpow (inv_nonneg.mpr hs_pos.le) ?_ (by linarith)
      rw [inv_eq_one_div, div_le_div_iff₀ hs_pos hi_pos]
      change (i : ℝ) / n ≤ s at hsin_ge_x
      simpa [div_eq_mul_inv] using ((div_le_iff₀ hn_pos).mp hsin_ge_x).trans_eq (mul_comm _ _)
    rw [Real.norm_eq_abs, hf'_rw]; have := (abs_sub _ _).trans (add_le_add h1 h2)
    have hle1 : (1 - β) * s ^ (-(2 - β)) ≤ 1 * s ^ (-(2 - β)) := by gcongr; linarith
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_sub_comm, show b - a = π / n by simp only [a, b]; ring] at hmvt
  refine hmvt.trans_eq ?_
  have hpow : (n : ℝ) ^ (2 - β) = (n : ℝ) ^ (1 - β) * n := by
    rw [show (2 - β : ℝ) = (1 - β) + 1 by ring, Real.rpow_add hn_pos, Real.rpow_one]
  rw [hpow]; have hne1 := hn_pos.ne'; have hne2 := (Real.rpow_pos_of_pos hi_pos (2 - β)).ne'
  field_simp

private lemma trig_div_sin_rpow_le {g : ℝ → ℝ} {β : ℝ} (hβ1 : β < 1) (hg_bound : ∀ x, |g x| ≤ 1) :
    ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) (π / n),
      |g (t + 2 * i * π / n) / Real.sin ((t + 2 * i * π / n) / 2) ^ (1 - β)| ≤
        ((n : ℝ) / i) ^ (1 - β) := by
  intro n hn i hi hni t ht
  have hn_pos : (0 : ℝ) < n := by positivity
  have hi_pos : (0 : ℝ) < i := by positivity
  set a : ℝ := t + 2 * i * π / n
  have hsin_ge : (i : ℝ) / n ≤ Real.sin (a / 2) :=
    sin_half_ge_div_of_mem hn hi hni (by dsimp only [a]; linarith [ht.1])
      (by have hle : (2 * (i : ℝ) + 1) * π / n ≤ (2 * i + 2) * π / n := by gcongr; linarith
          dsimp only [a]
          linarith [ht.2, show 2 * (i : ℝ) * π / n + π / n = (2 * (i : ℝ) + 1) * π / n by ring])
  have hsin_pos : 0 < Real.sin (a / 2) := lt_of_lt_of_le (div_pos hi_pos hn_pos) hsin_ge
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hsin_pos _),
    div_le_iff₀ (Real.rpow_pos_of_pos hsin_pos _)]
  calc |g a| ≤ 1 := hg_bound a
    _ = ((n : ℝ) / i) ^ (1 - β) * ((i : ℝ) / n) ^ (1 - β) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          div_mul_div_cancel₀ hi_pos.ne', div_self hn_pos.ne', Real.one_rpow]
    _ ≤ ((n : ℝ) / i) ^ (1 - β) * Real.sin (a / 2) ^ (1 - β) := by gcongr

/-- Half-period oscillation bound for `wCos β` when `0 < β < 1`. -/
theorem abs_wCos_halfPeriod_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n →
      ∀ t ∈ Icc (0 : ℝ) (π / n),
        |wCos β (t + 2 * i * π / n) - wCos β (t + (2 * i + 1) * π / n)| ≤
          C * (n : ℝ) ^ (1 - β) / (i : ℝ) ^ (2 - β) :=
  ⟨π, Real.pi_pos, fun n hn i hi hni t ht ↦ by
    simp only [wCos_def]
    exact trig_div_sin_rpow_halfPeriod_sub_le hβ0 hβ1
      (g := fun x ↦ Real.cos (((1 - β) / 2) * x + β * π / 2))
      (g' := fun x ↦ -((1 - β) / 2) * Real.sin (((1 - β) / 2) * x + β * π / 2))
      (fun x ↦ ((Real.hasDerivAt_cos _).comp x (((hasDerivAt_id' x).const_mul
        ((1 - β) / 2)).add_const (β * π / 2))).congr_deriv (by ring))
      (fun x ↦ by
        rw [abs_mul, abs_neg, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _))
      (fun x ↦ Real.abs_cos_le_one _) n hn i hi hni t ht⟩

/-- Half-period oscillation bound for `wSin β` when `0 < β < 1`. -/
theorem abs_wSin_halfPeriod_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n →
      ∀ t ∈ Icc (0 : ℝ) (π / n),
        |wSin β (t + 2 * i * π / n) - wSin β (t + (2 * i + 1) * π / n)| ≤
          C * (n : ℝ) ^ (1 - β) / (i : ℝ) ^ (2 - β) :=
  ⟨π, Real.pi_pos, fun n hn i hi hni t ht ↦ by
    simp only [wSin_def]
    exact trig_div_sin_rpow_halfPeriod_sub_le hβ0 hβ1
      (g := fun x ↦ Real.sin (((1 - β) / 2) * x + β * π / 2))
      (g' := fun x ↦ ((1 - β) / 2) * Real.cos (((1 - β) / 2) * x + β * π / 2))
      (fun x ↦ ((Real.hasDerivAt_sin _).comp x (((hasDerivAt_id' x).const_mul
        ((1 - β) / 2)).add_const (β * π / 2))).congr_deriv (by ring))
      (fun x ↦ by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_right (by linarith) (Real.abs_cos_le_one _))
      (fun x ↦ Real.abs_sin_le_one _) n hn i hi hni t ht⟩

/-- Pointwise bound on `wCos β` on `[2iπ/n, (2i+1)π/n]` for `β < 1`. -/
theorem abs_wCos_le {β : ℝ} (hβ1 : β < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n →
      ∀ t ∈ Icc (0 : ℝ) (π / n),
        |wCos β (t + 2 * i * π / n)| ≤ C * ((n : ℝ) / i) ^ (1 - β) :=
  ⟨1, one_pos, fun n hn i hi hni t ht ↦ by
    rw [one_mul, wCos_def]
    exact trig_div_sin_rpow_le hβ1 (fun _ ↦ Real.abs_cos_le_one _) n hn i hi hni t ht⟩

/-- Pointwise bound on `wSin β` on `[2iπ/n, (2i+1)π/n]` for `β < 1`. -/
theorem abs_wSin_le {β : ℝ} (hβ1 : β < 1) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i + 1 ≤ n →
      ∀ t ∈ Icc (0 : ℝ) (π / n),
        |wSin β (t + 2 * i * π / n)| ≤ C * ((n : ℝ) / i) ^ (1 - β) :=
  ⟨1, one_pos, fun n hn i hi hni t ht ↦ by
    rw [one_mul, wSin_def]
    exact trig_div_sin_rpow_le hβ1 (fun _ ↦ Real.abs_sin_le_one _) n hn i hi hni t ht⟩

end PaperLib.CesaroZygmund
