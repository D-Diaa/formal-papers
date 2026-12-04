module

public import PaperLib.NumberTheory.Pretentious.Convergence
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville

import PaperLib.NumberTheory.Multiplicative.Pretentious.AdditiveShortInterval
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillReduction
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillTheorem
import PaperLib.NumberTheory.Multiplicative.Pretentious.MultiplicativeEntropyDecrement
import PaperLib.NumberTheory.Sieve.PrimeModulusEquidistribution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Duality

/-!
# Tao's Logarithmically Averaged Two-Point Correlation Theorem and Elliott–Klurman–Tao

Unconditional proof of **Tao's logarithmically averaged two-point correlation theorem**
(Terence Tao (2016), *Forum of Mathematics, Pi* **4**, Theorem 1.3), together with its
**Elliott–Klurman–Tao pretentiousness criteria** and base-case and sharpness theorems under
standard Lean axioms:

1. **Tao's two-point correlation theorem** (`Pretentious.tao_two_point_correlation`):
   for every $\varepsilon > 0$ and shift $h \ge 1$, there exist $A > 0$ and $x_0 \ge 2$ such that
   every $1$-bounded multiplicative function `f : ArithmeticFunction ℂ` with
   $\mathbb{D}(f, \chi(\cdot)(\cdot)^{it}; x) \ge A$ for all moduli $1 \le q \le A$, characters
   $\chi \pmod q$, and $|t| \le Ax$ satisfies
   $\|\sum_{1 \le n \le x} f(n)\overline{f(n+h)} / n\| \le \varepsilon \log x$ for $x \ge x_0$.
2. **Elliott–Klurman–Tao pretentiousness criteria**:
   `Pretentious.exists_primitive_isPretentious_of_exists_logCorrelation` (bounded shift range
   $h \in [1, H]$) and `Pretentious.exists_primitive_isPretentious_of_logCorrelation` (fixed shift
   $h \ge 1$).
3. **Unmarked base-case and sharpness theorems (standard Lean axioms only)**:
   * `Pretentious.logCorrelationSum_one_eq_zero`: vanishing at `1 : ArithmeticFunction ℂ`.
   * `Pretentious.exists_isCompletelyMultiplicative_distance_ge_and_norm_logCorrelationSum_le`:
     joint non-vacuity of all hypotheses and the conclusion of `tao_two_point_correlation` via
     the indicator of powers of $2$.
   * `Pretentious.log_le_norm_logCorrelationSum_zeta` and
     `Pretentious.not_norm_logCorrelationSum_zeta_le`: sharpness of the pretentious distance lower
     bound via `ArithmeticFunction.zeta`.
   * `Pretentious.liouville_distance_ge_and_log_le_norm_logCorrelationSum_zero`: sharpness of the
     nonzero-shift hypothesis $h \ge 1$ via `ArithmeticFunction.liouville` at $h = 0$.

## Main declarations

* `Pretentious.tao_two_point_correlation`
* `Pretentious.exists_primitive_isPretentious_of_exists_logCorrelation`
* `Pretentious.exists_primitive_isPretentious_of_logCorrelation`
* `Pretentious.logCorrelationSum_one_eq_zero`
* `Pretentious.exists_isCompletelyMultiplicative_distance_ge_and_norm_logCorrelationSum_le`
* `Pretentious.log_le_norm_logCorrelationSum_zeta`
* `Pretentious.not_norm_logCorrelationSum_zeta_le`
* `Pretentious.liouville_distance_ge_and_log_le_norm_logCorrelationSum_zero`
-/

public section

open Complex Real Filter Finset
open scoped BigOperators Topology

namespace Pretentious

/-! ### 1. Tao's two-point correlation theorem and Elliott–Klurman–Tao corollaries -/

section TaoTwoPointCorrelation

/-- **Tao's Logarithmically Averaged Two-Point Correlation Theorem** (Terence Tao (2016),
*The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*,
*Forum of Mathematics, Pi* **4**, Theorem 1.3): for every `ε > 0` and integer shift `h ≥ 1`,
there exist `A > 0` and `x₀ ≥ 2` such that for every `1`-bounded multiplicative function
`f : ArithmeticFunction ℂ` and every real `x ≥ x₀`, if
$\mathbb{D}(f, \chi(\cdot)(\cdot)^{it}; x) \ge A$ holds for all moduli $1 \le q \le A$, all
Dirichlet characters $\chi$ modulo $q$, and all $t \in \mathbb{R}$ with $|t| \le A x$, then
$\left\|\sum_{1 \le n \le x} \frac{f(n) \overline{f(n + h)}}{n}\right\| \le \varepsilon \log x$.
-/
theorem tao_two_point_correlation :
    ∀ (ε : ℝ), 0 < ε → ∀ (h : ℕ), 1 ≤ h →
      ∃ A : ℝ, 0 < A ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative → (∀ n : ℕ, ‖f n‖ ≤ 1) →
          ∀ (x : ℝ), x₀ ≤ x →
            (∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ A →
              ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
                A ≤ distance f (dirichletTwist χ t) x) →
            ‖logCorrelationSum f h x‖ ≤ ε * Real.log x := by
  intro ε hε h hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  obtain ⟨Q, D, M_sub, H₀_add, η_mr, C_X, hQ1, hD1, hM_sub1, hH₀_add2, hη_mr, hCX12, hadd⟩ :=
    PaperLib.Pretentious.exists_primeShift_L2_le_of_shortInterval_bound
      ((ε / 32) ^ 2) h (by positivity) hh
  obtain ⟨B_mr, H₀_mr, X₀_mr, hB_mr2, hH₀_mr4, hX₀_mr100, hmr⟩ :=
    PaperLib.Pretentious.exists_sum_shortIntervalAvg_sq_le_of_distance_ge η_mr hη_mr
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hM_pos : (0 : ℝ) < (M_sub : ℝ) := Nat.cast_pos.mpr hM_sub1
  set H_min : ℕ := max H₀_add (⌈H₀_mr * (M_sub : ℝ) * (D : ℝ) / (3 * (h : ℝ))⌉₊ + 2)
  have hH_min2 : 2 ≤ H_min := hH₀_add2.trans (le_max_left _ _)
  obtain ⟨H_max, hH_le, η, hη0, hη14, x₀_ent, hx₀_ent2, hent⟩ :=
    PaperLib.Pretentious.exists_scale_logCorrelationSum_le_dyadic_primeShift
      ε hε h H_min hh hH_min2
  have hlog_2η_nn : 0 ≤ Real.log (2 / η) :=
    Real.log_nonneg ((one_le_div hη0).mpr (by linarith))
  set A : ℝ := max (max (Q : ℝ) (2 * B_mr))
    (Real.sqrt (B_mr ^ 2 + 2 * (Real.log (2 / η) + 45)) + 1)
  have hA_pos : 0 < A := by
    have h1 : 4 ≤ 2 * B_mr := by linarith
    have h2 : 2 * B_mr ≤ A := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  set R₀ : ℝ := max (max ((D : ℝ) * X₀_mr) ((D : ℝ) ^ 2))
    (max (C_X * (H_max : ℝ) * (h : ℝ)) (12 * (H_max : ℝ) * (h : ℝ)))
  have hR₀_pos : 0 < R₀ := by
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
    have h1 : 100 ≤ (D : ℝ) * X₀_mr := by nlinarith
    have h2 : (D : ℝ) * X₀_mr ≤ R₀ := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  set x₀ : ℝ := max x₀_ent (R₀ ^ (1 / η))
  have hx₀_ge2 : 2 ≤ x₀ := hx₀_ent2.trans (le_max_left _ _)
  refine ⟨A, hA_pos, x₀, hx₀_ge2, fun f hf_mul hf_bd x hx hdist ↦ ?_⟩
  have hx_ent : x₀_ent ≤ x := (le_max_left _ _).trans hx
  have hx_ge2 : 2 ≤ x := hx₀_ge2.trans hx
  have hx_pos : 0 < x := by linarith
  have hR₀_le_xη : R₀ ≤ x ^ η := by
    have h1 : R₀ ^ (1 / η) ≤ x := (le_max_right _ _).trans hx
    have h2 := Real.rpow_le_rpow (by positivity) h1 hη0.le
    rw [← Real.rpow_mul hR₀_pos.le, one_div_mul_cancel hη0.ne', Real.rpow_one] at h2
    exact h2
  rcases hent f hf_mul hf_bd x hx_ent with hdirect | ⟨H, hH_mem, _, himp⟩
  · exact hdirect
  refine himp fun X hX_lo hX_hi ↦ ?_
  have hH_min_le : H_min ≤ H := (Finset.mem_Icc.mp hH_mem).1
  have hH_le_max : H ≤ H_max := (Finset.mem_Icc.mp hH_mem).2
  have hH_add : H₀_add ≤ H := (le_max_left _ _).trans hH_min_le
  have hH_le_maxR : (H : ℝ) ≤ (H_max : ℝ) := Nat.cast_le.mpr hH_le_max
  have hR₀_le_X : R₀ ≤ X := hR₀_le_xη.trans hX_lo
  have hCX_X : C_X * (H : ℝ) * (h : ℝ) ≤ X := by
    have h1 : C_X * (H : ℝ) * (h : ℝ) ≤ C_X * (H_max : ℝ) * (h : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le_maxR (by linarith)) hh_pos.le
    exact h1.trans (((le_max_left _ _).trans (le_max_right _ _)).trans hR₀_le_X)
  refine hadd f hf_mul hf_bd H X hH_add hCX_X fun q χ d Y hq1 hqQ hd1 hdD hY_lo hY_hi ↦ ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_leD : (d : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hdD
  have hX_DX0 : (D : ℝ) * X₀_mr ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hR₀_le_X
  have hY_ge_X0 : X₀_mr ≤ Y := by
    have h1 : X₀_mr ≤ X / (D : ℝ) := (le_div_iff₀ hD_pos).mpr (by linarith)
    exact (h1.trans (div_le_div_of_nonneg_left (by linarith) hd_pos hd_leD)).trans hY_lo
  have hY_pos : 0 < Y := by linarith
  set L_d : ℝ := ((3 * H * h : ℕ) : ℝ) / (M_sub : ℝ) / (d : ℝ)
  have hLd_ge_H0 : H₀_mr ≤ L_d := by
    have h1 : H₀_mr * (M_sub : ℝ) * (D : ℝ) / (3 * (h : ℝ)) ≤ (H : ℝ) := by
      have hceil : H₀_mr * (M_sub : ℝ) * (D : ℝ) / (3 * (h : ℝ)) ≤
          (⌈H₀_mr * (M_sub : ℝ) * (D : ℝ) / (3 * (h : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : ⌈H₀_mr * (M_sub : ℝ) * (D : ℝ) / (3 * (h : ℝ))⌉₊ ≤ H := by
        have := (le_max_right H₀_add _).trans hH_min_le; omega
      exact hceil.trans (Nat.cast_le.mpr hnat)
    have h2 : H₀_mr * (M_sub : ℝ) * (D : ℝ) ≤ 3 * (H : ℝ) * (h : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (h : ℝ))).mp h1; linarith
    have h3 : H₀_mr * (M_sub : ℝ) * (d : ℝ) ≤ H₀_mr * (M_sub : ℝ) * (D : ℝ) :=
      mul_le_mul_of_nonneg_left hd_leD (by positivity)
    dsimp only [L_d]
    rw [div_div, le_div_iff₀ (mul_pos hM_pos hd_pos), show ((3 * H * h : ℕ) : ℝ) =
      3 * (H : ℝ) * (h : ℝ) by push_cast; ring]
    linarith
  have hLd_le_Y4 : L_d ≤ Y / 4 := by
    have h12 : 12 * (H : ℝ) * (h : ℝ) ≤ X :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le_maxR (by norm_num))
        hh_pos.le).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hR₀_le_X)
    have hM1 : (1 : ℝ) ≤ (M_sub : ℝ) := Nat.one_le_cast.mpr hM_sub1
    have h3Hh_le : ((3 * H * h : ℕ) : ℝ) / (M_sub : ℝ) ≤ X / 4 := by
      rw [show ((3 * H * h : ℕ) : ℝ) = 3 * (H : ℝ) * (h : ℝ) by push_cast; ring]
      exact (div_le_self (by positivity) hM1).trans (by linarith)
    calc L_d = ((3 * H * h : ℕ) : ℝ) / (M_sub : ℝ) / (d : ℝ) := rfl
      _ ≤ (X / 4) / (d : ℝ) := div_le_div_of_nonneg_right h3Hh_le hd_pos.le
      _ = (X / (d : ℝ)) / 4 := by rw [div_div, mul_comm 4 (d : ℝ), ← div_div]
      _ ≤ Y / 4 := div_le_div_of_nonneg_right hY_lo (by norm_num)
  refine hmr (PaperLib.Pretentious.arithTwist f χ)
    (PaperLib.Pretentious.isMultiplicative_arithTwist hf_mul χ)
    (PaperLib.Pretentious.norm_arithTwist_le_one hf_bd χ) Y L_d hY_ge_X0 hLd_ge_H0 hLd_le_Y4 ?_
  intro t ht
  rw [PaperLib.Pretentious.distance_arithTwist_archTwist_eq]
  have hqA : (q : ℝ) ≤ A :=
    (Nat.cast_le.mpr hqQ).trans ((le_max_left _ _).trans (le_max_left _ _))
  have htA : |t| ≤ A * x := by
    have hY_2x : Y ≤ 2 * x := hY_hi.trans ((div_le_self (by linarith) hd_ge1).trans (by linarith))
    have h2B_A : 2 * B_mr ≤ A := (le_max_right _ _).trans (le_max_left _ _)
    have h1 : B_mr * Y ≤ B_mr * (2 * x) := mul_le_mul_of_nonneg_left hY_2x (by linarith)
    have h2 : B_mr * (2 * x) ≤ A * x := by nlinarith
    exact ht.trans (h1.trans h2)
  have hdist_x : A ≤ distance f (dirichletTwist χ⁻¹ t) x := hdist q hq1 hqA χ⁻¹ t htA
  have htw_bd : ∀ n : ℕ, ‖dirichletTwist χ⁻¹ t n‖ ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [dirichletTwist_apply_of_ne_zero _ _ hn0, norm_mul,
        show ‖(n : ℂ) ^ (Complex.I * (t : ℂ))‖ = 1 by
          simpa [archTwist_apply_of_ne_zero _ hn0] using norm_archTwist_of_ne_zero t hn0,
        mul_one]
      exact χ⁻¹.norm_le_one _
  rcases le_total x Y with hxy | hyx
  · have hmono : distance f (dirichletTwist χ⁻¹ t) x ≤ distance f (dirichletTwist χ⁻¹ t) Y := by
      rw [distance_def, distance_def, distanceOn_def, distanceOn_def]
      exact Real.sqrt_le_sqrt (distanceSqOn_mono le_rfl hxy
        (fun p _ ↦ hf_bd p) (fun p _ ↦ htw_bd p))
    have hBA : B_mr ≤ A :=
      (by linarith : B_mr ≤ 2 * B_mr).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hBA.trans (hdist_x.trans hmono)
  · have hshift := PaperLib.Pretentious.distanceSq_le_add_of_le hf_bd htw_bd
      (by linarith : 2 ≤ Y) hyx
    have hlog_ratio : Real.log x / Real.log Y ≤ 2 / η := by
      have hD2_le : (D : ℝ) ^ 2 ≤ x ^ η :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hR₀_le_xη
      have hD_le_x : (D : ℝ) ≤ x ^ (η / 2) := by
        have h1 := Real.rpow_le_rpow (by positivity) hD2_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (D : ℝ) 2, ← Real.rpow_mul hD_pos.le,
          ← Real.rpow_mul hx_pos.le] at h1
        norm_num at h1
        rwa [show η * (1 / 2) = η / 2 by ring] at h1
      have hxη2_le_Y : x ^ (η / 2) ≤ Y := by
        have h1 : x ^ (η / 2) ≤ x ^ η / (D : ℝ) := by
          rw [le_div_iff₀ hD_pos]
          calc x ^ (η / 2) * (D : ℝ)
              ≤ x ^ (η / 2) * x ^ (η / 2) := mul_le_mul_of_nonneg_left hD_le_x (by positivity)
            _ = x ^ η := by rw [← Real.rpow_add hx_pos]; congr 1; ring
        have h2 : x ^ η / (D : ℝ) ≤ X / (d : ℝ) :=
          (div_le_div_of_nonneg_right hX_lo hD_pos.le).trans
            (div_le_div_of_nonneg_left (by linarith) hd_pos hd_leD)
        exact (h1.trans h2).trans hY_lo
      have hlogY_ge : (η / 2) * Real.log x ≤ Real.log Y := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hxη2_le_Y
        rwa [Real.log_rpow hx_pos] at h1
      have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
      rw [div_le_div_iff₀ hlogY_pos hη0]; linarith
    have hlog_le : Real.log (Real.log x / Real.log Y) ≤ Real.log (2 / η) :=
      Real.log_le_log (div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))) hlog_ratio
    have hA_sq : B_mr ^ 2 + 2 * (Real.log (2 / η) + 45) ≤ A ^ 2 := by
      have h1 : Real.sqrt (B_mr ^ 2 + 2 * (Real.log (2 / η) + 45)) ≤ A :=
        (by linarith : Real.sqrt (B_mr ^ 2 + 2 * (Real.log (2 / η) + 45)) ≤
          Real.sqrt (B_mr ^ 2 + 2 * (Real.log (2 / η) + 45)) + 1).trans (le_max_right _ _)
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hdist_sq : A ^ 2 ≤ distanceSq f (dirichletTwist χ⁻¹ t) x := by
      rw [distanceSq_def, ← sq_distanceOn (fun p _ ↦ hf_bd p) (fun p _ ↦ htw_bd p)]
      exact pow_le_pow_left₀ hA_pos.le hdist_x 2
    have hsq_Y : B_mr ^ 2 ≤ distanceSq f (dirichletTwist χ⁻¹ t) Y := by linarith
    rw [distance_def, distanceOn_def, ← distanceSq_def]
    exact Real.le_sqrt_of_sq_le hsq_Y

/-- **Uniform-range Elliott–Klurman–Tao pretentiousness criterion**: if a `1`-bounded
multiplicative arithmetic function `f : ArithmeticFunction ℂ` satisfies that for all $x \ge X_0$
there exists a shift $h \in [1, H]$ ($H \ge 1$) with
$c \log x \le \left\|\sum_{1 \le n \le x} \frac{f(n)\overline{f(n+h)}}{n}\right\|$, then $f$ is
pretentious to a primitive twisted Dirichlet character $\chi(n) n^{it}$. -/
theorem exists_primitive_isPretentious_of_exists_logCorrelation
    {f : ArithmeticFunction ℂ} (hf_mul : f.IsMultiplicative) (hf_bd : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {H : ℕ} (hH : 1 ≤ H) {c : ℝ} (hc : 0 < c) {X₀ : ℝ} (hX₀ : 2 ≤ X₀)
    (hcorr : ∀ x : ℝ, X₀ ≤ x →
      ∃ h ∈ Finset.Icc 1 H, c * Real.log x ≤ ‖logCorrelationSum f h x‖) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
      χ.IsPrimitive ∧ IsPretentious f (dirichletTwist χ t) := by
  classical
  have htao_h : ∀ h ∈ Finset.Icc 1 H,
      ∃ A : ℝ, 0 < A ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          (∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ A →
            ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
              A ≤ distance f (dirichletTwist χ t) x) →
          ‖logCorrelationSum f h x‖ ≤ (c / 2) * Real.log x := fun h hh ↦ by
    obtain ⟨A, hA, x₀, hx₀, hbound⟩ :=
      tao_two_point_correlation (c / 2) (half_pos hc) h (Finset.mem_Icc.mp hh).1
    exact ⟨A, hA, x₀, hx₀, fun x hx hall ↦ hbound f hf_mul hf_bd x hx hall⟩
  let A_of : ℕ → ℝ := fun h ↦ if hh : h ∈ Finset.Icc 1 H then (htao_h h hh).choose else 1
  let x₀_of : ℕ → ℝ := fun h ↦
    if hh : h ∈ Finset.Icc 1 H then (htao_h h hh).choose_spec.2.choose else 2
  have hne : (Finset.Icc 1 H).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hH⟩⟩
  let A_max : ℝ := (Finset.Icc 1 H).sup' hne A_of
  let X_max : ℝ := max X₀ ((Finset.Icc 1 H).sup' hne x₀_of)
  have hA_max_pos : 0 < A_max := by
    have h1mem : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hH⟩
    have h1pos : 0 < A_of 1 := by
      dsimp only [A_of]; rw [dite_eq_left h1mem]; exact (htao_h 1 h1mem).choose_spec.1
    exact h1pos.trans_le (Finset.le_sup' A_of h1mem)
  have hX_max_ge2 : 2 ≤ X_max := hX₀.trans (le_max_left _ _)
  let x : ℕ → ℝ := fun n ↦ X_max + (n : ℝ)
  have hstep : ∀ n : ℕ, ∃ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      χ.IsPrimitive ∧ (q : ℝ) ≤ A_max ∧ |t| ≤ A_max * x n ∧
        distance f (dirichletTwist χ t) (x n) ≤ Real.sqrt 2 * A_max := fun n ↦ by
    have hxn_ge2 : 2 ≤ x n := by
      dsimp only [x]; linarith [hX_max_ge2, Nat.cast_nonneg (α := ℝ) n]
    have hxn_X₀ : X₀ ≤ x n :=
      (le_max_left X₀ _).trans (by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨h, hh, hlarge⟩ := hcorr (x n) hxn_X₀
    have hAh_le : A_of h ≤ A_max := Finset.le_sup' A_of hh
    have hx₀h_le : x₀_of h ≤ x n :=
      ((Finset.le_sup' x₀_of hh).trans (le_max_right X₀ _)).trans
        (by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hspec := (htao_h h hh).choose_spec.2.choose_spec.2
    have hnot : ¬ ‖logCorrelationSum f h (x n)‖ ≤ (c / 2) * Real.log (x n) := by
      linarith [mul_lt_mul_of_pos_right (half_lt_self hc) (Real.log_pos (by linarith : 1 < x n))]
    have hAh_eq : A_of h = (htao_h h hh).choose := dite_eq_left hh
    have hx₀h_eq : x₀_of h = (htao_h h hh).choose_spec.2.choose := dite_eq_left hh
    have hex : ¬ (∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (htao_h h hh).choose →
        ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ (htao_h h hh).choose * x n →
          (htao_h h hh).choose ≤ distance f (dirichletTwist χ t) (x n)) :=
      fun hall ↦ hnot (hspec (x n) (hx₀h_eq ▸ hx₀h_le) hall)
    push Not at hex
    obtain ⟨q, hq1, hqA, χ, t, htA, hdistA⟩ := hex
    rw [← hAh_eq] at hqA htA hdistA
    refine ⟨χ.conductor, χ.primitiveCharacter, t, χ.primitiveCharacter_isPrimitive,
      ((Nat.cast_le.mpr (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)).trans hqA).trans hAh_le,
      htA.trans (mul_le_mul_of_nonneg_right hAh_le (by linarith)), ?_⟩
    exact (distanceOn_dirichletTwist_primitiveCharacter_le χ t (fun p _ ↦ hf_bd p)).trans
      (mul_le_mul_of_nonneg_left (hdistA.le.trans hAh_le) (Real.sqrt_nonneg _))
  let q : ℕ → ℕ := fun n ↦ (hstep n).choose
  let χ : (n : ℕ) → DirichletCharacter ℂ (q n) := fun n ↦ (hstep n).choose_spec.choose
  let t : ℕ → ℝ := fun n ↦ (hstep n).choose_spec.choose_spec.choose
  have hspec := fun n ↦ (hstep n).choose_spec.choose_spec.choose_spec
  let M : ℝ := max 1 (Real.sqrt 2 * A_max)
  have hA_le_M : A_max ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (by nlinarith : A_max ≤ Real.sqrt 2 * A_max).trans (le_max_right _ _)
  exact exists_primitive_isPretentious_of_bounded_distance hf_bd (M := M) (a := 1)
    (le_max_left _ _) zero_le_one
    (fun n ↦ by linarith [hX_max_ge2, Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by push_cast; linarith)
    (fun n ↦ by
      have h1 : 2 ≤ X_max + (n : ℝ) := by linarith [hX_max_ge2, Nat.cast_nonneg (α := ℝ) n]
      push_cast; nlinarith)
    (tendsto_atTop_add_const_left atTop X_max tendsto_natCast_atTop_atTop)
    (fun n ↦ (hspec n).1) (fun n ↦ (hspec n).2.1.trans hA_le_M)
    (fun n ↦ by
      rw [Real.rpow_one]
      exact (hspec n).2.2.1.trans
        (mul_le_mul_of_nonneg_right hA_le_M (by linarith [hX_max_ge2, Nat.cast_nonneg (α := ℝ) n])))
    (fun n ↦ (hspec n).2.2.2.trans (le_max_right _ _))

/-- **Fixed-shift Elliott–Klurman–Tao pretentiousness criterion**: if a `1`-bounded multiplicative
arithmetic function `f : ArithmeticFunction ℂ` satisfies
$c \log x \le \left\|\sum_{1 \le n \le x} \frac{f(n)\overline{f(n+h)}}{n}\right\|$ at a fixed shift
$h \ge 1$ for all sufficiently large $x$, then $f$ is pretentious to a primitive twisted Dirichlet
character $\chi(n) n^{it}$. -/
theorem exists_primitive_isPretentious_of_logCorrelation
    {f : ArithmeticFunction ℂ} (hf_mul : f.IsMultiplicative) (hf_bd : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {h : ℕ} (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hcorr : ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ ‖logCorrelationSum f h x‖) :
    ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
      χ.IsPrimitive ∧ IsPretentious f (dirichletTwist χ t) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hcorr
  exact exists_primitive_isPretentious_of_exists_logCorrelation hf_mul hf_bd hh hc
    (le_max_right X₁ 2) fun x hx ↦
      ⟨h, Finset.mem_Icc.mpr ⟨hh, le_rfl⟩, hX₁ x ((le_max_left X₁ 2).trans hx)⟩

end TaoTwoPointCorrelation

/-! ### 2. Unconditional base-case and sharpness theorems -/

section BaseCaseAndSharpness

private lemma primesInRange_zero_eq_primesLE {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = Nat.primesLE ⌊x⌋₊ := by
  ext p; rw [mem_primesInRange, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, _, hpx⟩ ↦ ⟨(Nat.le_floor_iff hx).mpr hpx, hp⟩,
    fun ⟨hpx, hp⟩ ↦ ⟨hp, Nat.cast_pos.mpr hp.pos, (Nat.le_floor_iff hx).mp hpx⟩⟩

private lemma primesInRange_zero_eq_filter_Icc {x : ℝ} (hx : 0 ≤ x) :
    primesInRange 0 x = (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  rw [primesInRange_zero_eq_primesLE hx, Nat.primesLE_eq_filter_Icc_one]

private lemma le_log_log_of_exp_exp_le {A x : ℝ} (h : Real.exp (Real.exp A) ≤ x) :
    A ≤ Real.log (Real.log x) := by
  have h1 : Real.exp A ≤ Real.log x :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)

private lemma log_le_norm_sum_one_div {f : ℕ → ℂ}
    (hf : ∀ n : ℕ, 1 ≤ n → f n * starRingEnd ℂ (f n) = 1) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ ‖logCorrelationSum f 0 x‖ := by
  have hsum : logCorrelationSum f 0 x = ((harmonic ⌊x⌋₊ : ℝ) : ℂ) := by
    rw [logCorrelationSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [add_zero, hf n (Finset.mem_Icc.mp hn).1, Rat.cast_inv, Rat.cast_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast, one_div]
  have hharm_nn : 0 ≤ (harmonic ⌊x⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun n _ ↦ by rw [Rat.cast_inv]; positivity
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hharm_nn]
  exact log_le_harmonic_floor x (by linarith)

/-- **Base case 1 (Dirichlet identity)**: for every nonzero shift `h ≥ 1` and every real `x`, the
logarithmic two-point correlation sum of `1 : ArithmeticFunction ℂ` vanishes identically. -/
theorem logCorrelationSum_one_eq_zero {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    logCorrelationSum (1 : ArithmeticFunction ℂ) h x = 0 := by
  rw [logCorrelationSum_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [ArithmeticFunction.one_apply_ne (by omega : n + h ≠ 1), map_zero, mul_zero, zero_div]

private noncomputable def powTwoIndicator : ArithmeticFunction ℂ where
  toFun n := if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2 then 1 else 0
  map_zero' := by simp

private lemma isCompletelyMultiplicative_powTwoIndicator :
    powTwoIndicator.IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [powTwoIndicator],
    ?_⟩
  intro m n hm hn
  have hiff : (m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p = 2) ↔
      (m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2) ∧ (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2) := by
    simp only [mul_ne_zero_iff, hm, hn, ne_eq, not_false_eq_true, and_self, true_and,
      Nat.primeFactors_mul hm hn, Finset.mem_union, or_imp, forall_and]
  change (if m * n ≠ 0 ∧ ∀ p ∈ (m * n).primeFactors, p = 2 then (1 : ℂ) else 0) =
    (if m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2 then 1 else 0) *
      (if n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2 then 1 else 0)
  by_cases h1 : m ≠ 0 ∧ ∀ p ∈ m.primeFactors, p = 2 <;>
    by_cases h2 : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2
  · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
  · rw [ite_eq_right (fun h ↦ h2 (hiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_left h2, zero_mul]
  · rw [ite_eq_right (fun h ↦ h1 (hiff.mp h).1), ite_eq_right h1, ite_eq_right h2, zero_mul]

private lemma eq_pow_two_of_primeFactors_subset_two {n : ℕ} (hn0 : n ≠ 0)
    (hpf : ∀ p ∈ n.primeFactors, p = 2) : n = 2 ^ (n.factorization 2) := by
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod] at hprod
  by_cases h2 : 2 ∈ n.factorization.support
  · have hsup : n.factorization.support = {2} := by
      ext p; rw [Nat.support_factorization, Finset.mem_singleton]
      exact ⟨hpf p, fun hp ↦ hp ▸ (Nat.support_factorization n ▸ h2)⟩
    conv_lhs => rw [← hprod, hsup, Finset.prod_singleton]
  · have hsup : n.factorization.support = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp2 : p = 2 := hpf p (Nat.support_factorization n ▸ hp)
      exact h2 (hp2 ▸ hp)
    have hf0 : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
    conv_lhs => rw [← hprod, hsup, Finset.prod_empty]
    rw [hf0, pow_zero]

private lemma norm_powTwoIndicator_le_one (n : ℕ) : ‖powTwoIndicator n‖ ≤ 1 := by
  dsimp only [powTwoIndicator, ArithmeticFunction.coe_mk]
  split_ifs <;> simp

private lemma le_shift_of_powTwoIndicator_mul_ne_zero {n h : ℕ} (hh : 1 ≤ h)
    (hprod : powTwoIndicator n * starRingEnd ℂ (powTwoIndicator (n + h)) ≠ 0) : n ≤ h := by
  have hn0 : powTwoIndicator n ≠ 0 := left_ne_zero_of_mul hprod
  have hnh0 : powTwoIndicator (n + h) ≠ 0 := fun hz ↦ hprod (by simp [hz])
  have hn_pf : n ≠ 0 ∧ ∀ p ∈ n.primeFactors, p = 2 := by
    by_contra hcon
    exact hn0
      (by dsimp only [powTwoIndicator, ArithmeticFunction.coe_mk]; rw [ite_eq_right]; exact hcon)
  have hnh_pf : n + h ≠ 0 ∧ ∀ p ∈ (n + h).primeFactors, p = 2 := by
    by_contra hcon
    exact hnh0
      (by dsimp only [powTwoIndicator, ArithmeticFunction.coe_mk]; rw [ite_eq_right]; exact hcon)
  obtain ⟨a, ha⟩ : ∃ a, n = 2 ^ a := ⟨_, eq_pow_two_of_primeFactors_subset_two hn_pf.1 hn_pf.2⟩
  obtain ⟨b, hb⟩ : ∃ b, n + h = 2 ^ b :=
    ⟨_, eq_pow_two_of_primeFactors_subset_two hnh_pf.1 hnh_pf.2⟩
  have hab : a < b := by
    by_contra hle; push Not at hle
    have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hdvd_nh : n ∣ n + h := by
    rw [hb, ha]; exact Nat.pow_dvd_pow 2 hab.le
  exact Nat.le_of_dvd hh ((Nat.dvd_add_right dvd_rfl).mp hdvd_nh)

/-- **Joint non-vacuity and base case 2**: the completely multiplicative indicator of powers of $2$
is $1$-bounded, satisfies the uniform pretentious distance lower bound `A ≤ distance f (χ n^{it}) x`
for every `A > 0` and sufficiently large `x ≥ x₀` (uniformly in `q, χ, t`), and simultaneously
satisfies `‖logCorrelationSum f h x‖ ≤ ε * Real.log x` for every `ε > 0` and `h ≥ 1`. -/
theorem exists_isCompletelyMultiplicative_distance_ge_and_norm_logCorrelationSum_le :
    ∃ f : ArithmeticFunction ℂ, f.IsCompletelyMultiplicative ∧ (∀ n : ℕ, ‖f n‖ ≤ 1) ∧
      ∀ (ε A : ℝ), 0 < ε → 0 < A → ∀ (h : ℕ), 1 ≤ h →
        ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ (x : ℝ), x₀ ≤ x →
          (∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ A →
            ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
              A ≤ distance f (dirichletTwist χ t) x) ∧
          ‖logCorrelationSum f h x‖ ≤ ε * Real.log x := by
  refine ⟨powTwoIndicator, isCompletelyMultiplicative_powTwoIndicator,
    norm_powTwoIndicator_le_one, fun ε A hε hA h hh ↦ ?_⟩
  let S_h : ℝ := ∑ n ∈ Finset.Icc 1 h, (1 : ℝ) / n
  let x₀ : ℝ := max (Real.exp (Real.exp (A ^ 2 + 24))) (max (Real.exp (S_h / ε)) 2)
  have hx₀2 : 2 ≤ x₀ := (le_max_right _ 2).trans (le_max_right _ _)
  refine ⟨x₀, hx₀2, fun x hx ↦ ⟨fun q _ _ χ t _ ↦ ?_, ?_⟩⟩
  · have hxp : Real.exp (Real.exp (A ^ 2 + 24)) ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := hx₀2.trans hx
    have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hx2)).1
    have hll : A ^ 2 + 24 ≤ Real.log (Real.log x) := le_log_log_of_exp_exp_le hxp
    have hdsq_ge : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - 1 / 2 ≤
        distanceSq powTwoIndicator (dirichletTwist χ t) x := by
      rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_primesLE (by linarith)]
      suffices hle : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤
          (1 / 2 : ℝ) + ∑ p ∈ Nat.primesLE ⌊x⌋₊,
            (1 - (powTwoIndicator p * starRingEnd ℂ (dirichletTwist χ t p)).re) / (p : ℝ) by
        linarith
      by_cases h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊
      · rw [← Finset.add_sum_erase _ _ h2mem, ← Finset.add_sum_erase _ _ h2mem, ← add_assoc]
        have hterm2 : (1 : ℝ) / (2 : ℕ) ≤ 1 / 2 +
            (1 - (powTwoIndicator 2 * starRingEnd ℂ (dirichletTwist χ t 2)).re) / (2 : ℕ) := by
          have hnn : 0 ≤ 1 - (powTwoIndicator 2 * starRingEnd ℂ (dirichletTwist χ t 2)).re := by
            refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
            rw [norm_mul, Complex.norm_conj]
            exact (mul_le_mul (norm_powTwoIndicator_le_one 2) (norm_dirichletTwist_le_one χ t 2)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
          push_cast; linarith
        refine add_le_add hterm2 (Finset.sum_le_sum fun p hp ↦ ?_)
        have hp_mem := Finset.mem_erase.mp hp
        have hprime : p.Prime := (Nat.mem_primesLE.mp hp_mem.2).2
        have hfp0 : powTwoIndicator p = 0 := by
          dsimp only [powTwoIndicator, ArithmeticFunction.coe_mk]
          rw [ite_eq_right]
          rintro ⟨_, hall⟩
          exact hp_mem.1 (hall p (Nat.mem_primeFactors.mpr ⟨hprime, dvd_rfl, hprime.ne_zero⟩))
        rw [hfp0, zero_mul, Complex.zero_re, sub_zero]
      · have hsum_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤
            ∑ p ∈ Nat.primesLE ⌊x⌋₊,
              (1 - (powTwoIndicator p * starRingEnd ℂ (dirichletTwist χ t p)).re) / (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp2 : p ≠ 2 := fun h ↦ h2mem (h ▸ hp)
          have hprime : p.Prime := (Nat.mem_primesLE.mp hp).2
          have hfp0 : powTwoIndicator p = 0 := by
            dsimp only [powTwoIndicator, ArithmeticFunction.coe_mk]
            rw [ite_eq_right]
            rintro ⟨_, hall⟩
            exact hp2 (hall p (Nat.mem_primeFactors.mpr ⟨hprime, dvd_rfl, hprime.ne_zero⟩))
          rw [hfp0, zero_mul, Complex.zero_re, sub_zero]
        linarith
    have hA2_le : A ^ 2 ≤ distanceSq powTwoIndicator (dirichletTwist χ t) x := by linarith
    rw [distance_def, distanceOn_def, ← distanceSq_def, ← Real.sqrt_sq hA.le]
    exact Real.sqrt_le_sqrt hA2_le
  · have hbound_x : ‖logCorrelationSum powTwoIndicator h x‖ ≤ S_h := by
      rw [logCorrelationSum_def]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ‖powTwoIndicator n * starRingEnd ℂ (powTwoIndicator (n + h)) / (n : ℂ)‖ ≤
            if n ≤ h then (1 : ℝ) / n else 0 := fun n hn ↦ by
        split_ifs with hnh
        · rw [norm_div, Complex.norm_natCast]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (norm_powTwoIndicator_le_one n)
            (norm_powTwoIndicator_le_one (n + h)) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul 1)
        · have hz : powTwoIndicator n * starRingEnd ℂ (powTwoIndicator (n + h)) = 0 := by
            by_contra hne
            exact hnh (le_shift_of_powTwoIndicator_mul_ne_zero hh hne)
          rw [hz, zero_div, norm_zero]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1.1, hn.2⟩
    have hx_exp : Real.exp (S_h / ε) ≤ x := (le_max_left _ 2).trans ((le_max_right _ _).trans hx)
    have hlog : S_h ≤ ε * Real.log x := by
      have h1 : S_h / ε ≤ Real.log x :=
        (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hx_exp)
      exact (div_le_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _)
    exact hbound_x.trans hlog

/-- **Sharpness 1 (lower bound on zeta correlation)**: for every shift `h : ℕ` and every `x ≥ 1`,
the logarithmic two-point correlation of `ArithmeticFunction.zeta` is at least `Real.log x`. -/
theorem log_le_norm_logCorrelationSum_zeta (h : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ ‖logCorrelationSum (ArithmeticFunction.zeta : ArithmeticFunction ℂ) h x‖ := by
  have hsum : logCorrelationSum (ArithmeticFunction.zeta : ArithmeticFunction ℂ) h x =
      ((harmonic ⌊x⌋₊ : ℝ) : ℂ) := by
    rw [logCorrelationSum_def, harmonic_eq_sum_Icc, Rat.cast_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hzeta1 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n = 1 := by
      rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega : n ≠ 0),
        Nat.cast_one]
    have hzeta2 : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (n + h) = 1 := by
      rw [ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply_ne (by omega : n + h ≠ 0), Nat.cast_one]
    rw [hzeta1, hzeta2, map_one, mul_one, Rat.cast_inv, Rat.cast_natCast,
      Complex.ofReal_inv, Complex.ofReal_natCast, one_div]
  have hharm_nn : 0 ≤ (harmonic ⌊x⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    exact Finset.sum_nonneg fun n _ ↦ by rw [Rat.cast_inv]; positivity
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hharm_nn]
  exact log_le_harmonic_floor x (by linarith)

/-- **Sharpness 1 (dropping the pretentious distance hypothesis)**: `ArithmeticFunction.zeta`
is completely multiplicative and `1`-bounded, yet for every shift `h : ℕ` and every `ε < 1`,
`‖logCorrelationSum ArithmeticFunction.zeta h x‖ ≤ ε * Real.log x` fails for all `x ≥ 2`. -/
theorem not_norm_logCorrelationSum_zeta_le (h : ℕ) {ε : ℝ} (hε : ε < 1) {x : ℝ} (hx : 2 ≤ x) :
    ¬ ‖logCorrelationSum (ArithmeticFunction.zeta : ArithmeticFunction ℂ) h x‖ ≤ ε * Real.log x :=
  not_le_of_gt <|
    (mul_lt_of_lt_one_left (Real.log_pos (by linarith)) hε).trans_le
      (log_le_norm_logCorrelationSum_zeta h (by linarith))

private lemma liouville_cast_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n =
      (-1 : ℂ) ^ ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.liouville_apply hn]
  push_cast; rfl

private lemma liouville_cast_norm_le_one (n : ℕ) :
    ‖(ArithmeticFunction.liouville : ArithmeticFunction ℂ) n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [liouville_cast_apply_of_ne_zero hn, norm_pow, norm_neg, norm_one, one_pow]

private lemma liouville_cast_apply_prime {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) p = -1 := by
  rw [liouville_cast_apply_of_ne_zero hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
    pow_one]

private lemma liouville_cast_mul_conj_self {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n *
      starRingEnd ℂ ((ArithmeticFunction.liouville : ArithmeticFunction ℂ) n) = 1 := by
  have hnorm : ‖(ArithmeticFunction.liouville : ArithmeticFunction ℂ) n‖ = 1 := by
    rw [liouville_cast_apply_of_ne_zero (by omega), norm_pow, norm_neg, norm_one, one_pow]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]

private lemma exists_uniform_log_norm_LFunction_lower (Q : ℕ) [NeZero Q] :
    ∃ m_Q : ℝ, ∀ (ψ : DirichletCharacter ℂ Q), ψ ≠ 1 →
      ∀ {σ : ℝ}, σ ∈ Set.Icc (1 : ℝ) 2 → m_Q ≤ Real.log ‖ψ.LFunction (σ : ℂ)‖ := by
  classical
  have hpsi : ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 →
      ∃ m : ℝ, ∀ {σ : ℝ}, σ ∈ Set.Icc (1 : ℝ) 2 → m ≤ Real.log ‖ψ.LFunction (σ : ℂ)‖ := by
    intro ψ hψ
    have hcont : Continuous (fun σ : ℝ ↦ ‖ψ.LFunction (σ : ℂ)‖) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.norm.comp
        Complex.continuous_ofReal
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2))
        hcont.continuousOn
    have hpos : 0 < ‖ψ.LFunction (σ₀ : ℂ)‖ := norm_pos_iff.mpr <|
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inl hψ)
        (by simpa using hσ₀_mem.1)
    refine ⟨Real.log ‖ψ.LFunction (σ₀ : ℂ)‖, fun {σ} hσ ↦ Real.log_le_log hpos ?_⟩
    exact hσ₀_min hσ
  let f_min : DirichletCharacter ℂ Q → ℝ := fun ψ ↦ if h : ψ ≠ 1 then (hpsi ψ h).choose else 0
  let : Fintype (DirichletCharacter ℂ Q) := Fintype.ofFinite (DirichletCharacter ℂ Q)
  refine ⟨-(∑ ψ : DirichletCharacter ℂ Q, |f_min ψ|), fun ψ hψ {σ} hσ ↦ ?_⟩
  have hle_single : -(∑ φ : DirichletCharacter ℂ Q, |f_min φ|) ≤ f_min ψ := by
    have habs : |f_min ψ| ≤ ∑ φ : DirichletCharacter ℂ Q, |f_min φ| :=
      Finset.single_le_sum (fun φ _ ↦ abs_nonneg (f_min φ)) (Finset.mem_univ ψ)
    linarith [(abs_le.mp habs).1]
  have hmin_le : f_min ψ ≤ Real.log ‖ψ.LFunction (σ : ℂ)‖ := by
    dsimp only [f_min]; rw [dite_eq_left hψ]; exact (hpsi ψ hψ).choose_spec hσ
  exact hle_single.trans hmin_le

private lemma distanceSq_liouville_dirichletTwist_zero_ge {Q : ℕ} [NeZero Q] {m_Q C₀ : ℝ}
    (hm_Q : ∀ (ψ : DirichletCharacter ℂ Q), ψ ≠ 1 →
      ∀ {σ : ℝ}, σ ∈ Set.Icc (1 : ℝ) 2 → m_Q ≤ Real.log ‖ψ.LFunction (σ : ℂ)‖)
    (hL : ∀ (ψ : DirichletCharacter ℂ Q) (t : ℝ) {x : ℝ}, 3 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * t))).re / (p : ℝ)) -
        Real.log ‖ψ.LFunction (1 + 1 / Real.log x + Complex.I * t)‖| ≤ C₀)
    (ψ : DirichletCharacter ℂ Q) {x : ℝ} (hx : max 3 (Real.exp 1) ≤ x) :
    Real.log (Real.log x) - 23 - |m_Q - C₀| ≤
      distanceSq (ArithmeticFunction.liouville : ArithmeticFunction ℂ) (dirichletTwist ψ 0) x := by
  have hx3 : 3 ≤ x := (le_max_left 3 _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx_exp : Real.exp 1 ≤ x := (le_max_right 3 _).trans hx
  have hmertens := (abs_le.mp (Nat.abs_sum_primesLE_one_div_sub_log_log_le hx2)).1
  have hdist_eq : distanceSq (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
        (dirichletTwist ψ 0) x =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) +
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (ψ (p : ZMod Q)).re / (p : ℝ) := by
    rw [distanceSq_def, distanceSqOn_def, primesInRange_zero_eq_filter_Icc (by linarith),
      Nat.primesLE_eq_filter_Icc_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    rw [liouville_cast_apply_prime hprime, dirichletTwist_apply_of_ne_zero ψ 0 hprime.ne_zero,
      Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one, neg_one_mul,
      Complex.neg_re, Complex.conj_re, sub_neg_eq_add, add_div]
  have hsum_re : m_Q - C₀ ≤
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (ψ (p : ZMod Q)).re / (p : ℝ) ∨
      0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (ψ (p : ZMod Q)).re / (p : ℝ) := by
    by_cases hψ : ψ = 1
    · right
      subst hψ
      refine Finset.sum_nonneg fun p hp ↦ div_nonneg ?_ (Nat.cast_nonneg p)
      by_cases hu : IsUnit (p : ZMod Q)
      · rw [MulChar.one_apply hu, Complex.one_re]; exact zero_le_one
      · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ Q) hu, Complex.zero_re]
    · left
      have hlogx_ge1 : 1 ≤ Real.log x :=
        (Real.log_exp 1).symm.trans_le (Real.log_le_log (by positivity) hx_exp)
      have hσ_mem : 1 + 1 / Real.log x ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨by linarith [show 0 < 1 / Real.log x by positivity],
          by linarith [div_le_one_of_le₀ hlogx_ge1 (by positivity)]⟩
      have hL0 := (abs_le.mp (hL ψ 0 hx3)).1
      have hsimp_sum :
          (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
            (ψ (p : ZMod Q) * (p : ℂ) ^ (-(Complex.I * ((0 : ℝ) : ℂ)))).re / (p : ℝ)) =
            ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (ψ (p : ZMod Q)).re / (p : ℝ) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp
      have hsimp_s :
          (1 + 1 / (Real.log x : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) =
            ((1 + 1 / Real.log x : ℝ) : ℂ) := by simp
      rw [hsimp_sum, hsimp_s] at hL0
      linarith [hm_Q ψ hψ hσ_mem]
  rcases hsum_re with h1 | h2
  · linarith [neg_abs_le (m_Q - C₀)]
  · linarith [abs_nonneg (m_Q - C₀)]

private lemma distanceSq_dirichletTwist_zero_sub_t_le {Q : ℕ} [NeZero Q]
    (ψ : DirichletCharacter ℂ Q) (t x : ℝ) :
    distanceSq (dirichletTwist ψ t) (dirichletTwist ψ 0) x ≤
      distanceSq (fun _ ↦ 1) (archTwist (-t)) x + ∑ p ∈ Q.primeFactors, (1 : ℝ) / p := by
  suffices hsub : distanceSq (dirichletTwist ψ t) (dirichletTwist ψ 0) x -
      distanceSq (fun _ ↦ 1) (archTwist (-t)) x ≤ ∑ p ∈ Q.primeFactors, (1 : ℝ) / p by linarith
  rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def, ← Finset.sum_sub_distrib]
  refine le_trans ?_
    (Finset.sum_le_sum_of_subset_of_nonneg (s := (primesInRange 0 x).filter (· ∣ Q))
      (fun p hp ↦ Nat.mem_primeFactors.mpr
        ⟨(mem_primesInRange.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_filter.mp hp).2, NeZero.ne Q⟩)
      (fun _ _ _ ↦ by positivity))
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hprime : p.Prime := (mem_primesInRange.mp hp).1
  split_ifs with hpQ
  · have hnonunit : ¬ IsUnit (p : ZMod Q) := by
      rw [ZMod.isUnit_iff_coprime, hprime.coprime_iff_not_dvd]; exact not_not.mpr hpQ
    rw [dirichletTwist_apply_of_ne_zero ψ t hprime.ne_zero,
      dirichletTwist_apply_of_ne_zero ψ 0 hprime.ne_zero, MulChar.map_nonunit ψ hnonunit]
    simp only [zero_mul, map_zero, Complex.zero_re, sub_zero]
    have hre : (1 * starRingEnd ℂ (archTwist (-t) p)).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [one_mul, Complex.norm_conj]
      exact norm_archTwist_le_one _ p
    have hnn : 0 ≤ (1 - (1 * starRingEnd ℂ (archTwist (-t) p)).re) / (p : ℝ) :=
      div_nonneg (sub_nonneg.mpr hre) (Nat.cast_nonneg p)
    linarith
  · have hu : IsUnit (p : ZMod Q) :=
      (ZMod.isUnit_iff_coprime p Q).mpr (hprime.coprime_iff_not_dvd.mpr hpQ)
    have hnorm : ‖ψ (p : ZMod Q)‖ = 1 := by
      simpa only [IsUnit.unit_spec] using ψ.unit_norm_eq_one hu.unit
    have hmul_conj : ψ (p : ZMod Q) * starRingEnd ℂ (ψ (p : ZMod Q)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
    have hprod : dirichletTwist ψ t p * starRingEnd ℂ (dirichletTwist ψ 0 p) =
        1 * starRingEnd ℂ (archTwist (-t) p) := by
      rw [dirichletTwist_apply_of_ne_zero ψ t hprime.ne_zero,
        dirichletTwist_apply_of_ne_zero ψ 0 hprime.ne_zero,
        Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one,
        ← archTwist_apply_of_ne_zero t hprime.ne_zero, star_archTwist, neg_neg, one_mul]
      calc (ψ (p : ZMod Q) * archTwist t p) * starRingEnd ℂ (ψ (p : ZMod Q))
          = (ψ (p : ZMod Q) * starRingEnd ℂ (ψ (p : ZMod Q))) * archTwist t p := by ring
        _ = archTwist t p := by rw [hmul_conj, one_mul]
    rw [hprod, sub_self]

/-- **Sharpness 2 (dropping the nonzero-shift hypothesis `1 ≤ h`)**: Liouville's function
$\lambda = (\mathrm{ArithmeticFunction.liouville} : \mathrm{ArithmeticFunction}\ \mathbb{C})$ is
completely multiplicative and $1$-bounded, satisfies the uniform pretentious distance lower bound
$\mathbb{D}(\lambda, \chi(\cdot)(\cdot)^{it}; x) \ge A$ for every `A > 0` and all sufficiently
large `x`, yet at `h = 0` satisfies
$\log x \le \|\mathrm{logCorrelationSum}\ \lambda\ 0\ x\|$ for all `x ≥ 2`, falsifying the
`ε * Real.log x` upper bound for every `ε < 1`. -/
theorem liouville_distance_ge_and_log_le_norm_logCorrelationSum_zero :
    (ArithmeticFunction.liouville : ArithmeticFunction ℂ).IsCompletelyMultiplicative ∧
      (∀ n : ℕ, ‖(ArithmeticFunction.liouville : ArithmeticFunction ℂ) n‖ ≤ 1) ∧
      (∀ A : ℝ, 0 < A → ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ A →
          ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ A * x →
            A ≤ distance (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
              (dirichletTwist χ t) x) ∧
      (∀ x : ℝ, 2 ≤ x →
        Real.log x ≤ ‖logCorrelationSum
          (ArithmeticFunction.liouville : ArithmeticFunction ℂ) 0 x‖) := by
  refine ⟨ArithmeticFunction.isCompletelyMultiplicative_liouville.intCast,
    liouville_cast_norm_le_one, fun A hA ↦ ?_,
    fun x hx ↦ log_le_norm_sum_one_div (fun n hn ↦ liouville_cast_mul_conj_self hn) (by linarith)⟩
  let Q : ℕ := Nat.factorial (max 1 ⌊A⌋₊)
  have : NeZero Q := ⟨(Nat.factorial_pos _).ne'⟩
  let S₀ : ℝ := ∑ p ∈ Q.primeFactors, (1 : ℝ) / p
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨X_rep, hX_rep, C_rep, _, hrep⟩ :=
    exists_eq_one_and_abs_le_div_log_of_distance_dirichletTwist_le (Q := Q)
      (R := Real.sqrt ((2 * A) ^ 2 + S₀)) (B := max 1 (2 * A)) (a := 1)
      (le_max_left _ _) zero_le_one
  obtain ⟨C₂, hC₂, hupper⟩ := exists_distanceSq_one_archTwist_le
  obtain ⟨C₀, _, hL⟩ := exists_abs_sum_primes_re_sub_log_norm_LFunction_le
  obtain ⟨m_Q, hm_Q⟩ := exists_uniform_log_norm_LFunction_lower Q
  let R₁ : ℝ := Real.sqrt (A ^ 2 + S₀) + Real.sqrt (C₂ * (C_rep / 2) ^ 2 + S₀)
  let x₀ : ℝ := max (max X_rep (Real.exp 1)) (Real.exp (Real.exp (23 + |m_Q - C₀| + R₁ ^ 2 + 1)))
  have hx₀3 : 3 ≤ x₀ := hX_rep.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨x₀, by linarith, fun x hx q hq1 hqA χ t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hq_dvd : q ∣ Q :=
    Nat.dvd_factorial hq1 (((Nat.le_floor_iff hA.le).mpr hqA).trans (le_max_right _ _))
  let ψ₀ : DirichletCharacter ℂ Q := DirichletCharacter.changeLevel hq_dvd χ
  have h_sq_1 : distance (fun _ ↦ 1) (dirichletTwist (χ ^ 2) (2 * t)) x ≤ 2 * A := by
    have hmul := distanceOn_mul_le (y := 0) (x := x)
      (f₁ := (ArithmeticFunction.liouville : ArithmeticFunction ℂ))
      (f₂ := (ArithmeticFunction.liouville : ArithmeticFunction ℂ))
      (g₁ := dirichletTwist χ t) (g₂ := dirichletTwist χ t)
      (fun p _ ↦ liouville_cast_norm_le_one p) (fun p _ ↦ liouville_cast_norm_le_one p)
      (fun p _ ↦ norm_dirichletTwist_le_one χ t p) (fun p _ ↦ norm_dirichletTwist_le_one χ t p)
    have heq : distance (fun _ ↦ 1) (dirichletTwist (χ ^ 2) (2 * t)) x =
        distanceOn (fun n ↦ (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n *
            (ArithmeticFunction.liouville : ArithmeticFunction ℂ) n)
          (fun n ↦ dirichletTwist χ t n * dirichletTwist χ t n) 0 x := by
      rw [distance_def, distanceOn_def, distanceOn_def, distanceSqOn_def, distanceSqOn_def]
      congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hprime : p.Prime := (mem_primesInRange.mp hp).1
      rw [liouville_cast_apply_prime hprime, show (-1 : ℂ) * -1 = 1 by norm_num,
        dirichletTwist_apply_of_ne_zero (χ ^ 2) (2 * t) hprime.ne_zero,
        dirichletTwist_apply_of_ne_zero χ t hprime.ne_zero,
        ← archTwist_apply_of_ne_zero t hprime.ne_zero,
        ← archTwist_apply_of_ne_zero (2 * t) hprime.ne_zero,
        show (2 : ℝ) * t = t + t by ring, archTwist_add, sq, MulChar.mul_apply]
      ring_nf
    rw [heq]
    have hlt' : distanceOn (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
        (dirichletTwist χ t) 0 x < A := hlt
    exact hmul.trans (by linarith)
  have h_sq_ψ : distance (fun _ ↦ 1) (dirichletTwist (ψ₀ ^ 2) (2 * t)) x ≤
      Real.sqrt ((2 * A) ^ 2 + S₀) := by
    have hcl : ψ₀ ^ 2 = DirichletCharacter.changeLevel hq_dvd (χ ^ 2) := (map_pow _ χ 2).symm
    have hsub := (abs_le.mp (distanceSqOn_dirichletTwist_changeLevel_sub_le (NeZero.ne Q) hq_dvd
      (χ ^ 2) (2 * t) (f := fun _ ↦ 1) (y := 0) (x := x) fun _ _ ↦ by simp)).2
    rw [← distanceSq_def, ← distanceSq_def] at hsub
    have hdsq1 : distanceSq (fun _ ↦ 1) (dirichletTwist (χ ^ 2) (2 * t)) x ≤ (2 * A) ^ 2 := by
      rw [distanceSq_def, ← sq_distanceOn (fun _ _ ↦ by simp)
        (fun p _ ↦ norm_dirichletTwist_le_one (χ ^ 2) (2 * t) p)]
      exact pow_le_pow_left₀ (distance_nonneg _ _ _) h_sq_1 2
    rw [distance_def, distanceOn_def, ← distanceSq_def, hcl]
    exact Real.sqrt_le_sqrt (by dsimp only [S₀]; linarith)
  have hrep_res := hrep (ψ₀ ^ 2) (2 * t) ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
    (by
      rw [Real.rpow_one]
      have h2t : |2 * t| ≤ (2 * A) * x := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact h2t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
    h_sq_ψ
  have hx3 : 3 ≤ x := hx₀3.trans hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have ht_le : |t| ≤ (C_rep / 2) / Real.log x := by
    have h1 := hrep_res.2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [show C_rep / Real.log x / 2 = (C_rep / 2) / Real.log x by ring]
  have hdist_ψ₀t : distance (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
      (dirichletTwist ψ₀ t) x ≤ Real.sqrt (A ^ 2 + S₀) := by
    have hsub := (abs_le.mp (distanceSqOn_dirichletTwist_changeLevel_sub_le (NeZero.ne Q) hq_dvd
      χ t (f := (ArithmeticFunction.liouville : ArithmeticFunction ℂ)) (y := 0) (x := x)
      fun p _ ↦ liouville_cast_norm_le_one p)).2
    rw [← distanceSq_def, ← distanceSq_def] at hsub
    have hdsq_A : distanceSq (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
        (dirichletTwist χ t) x ≤ A ^ 2 := by
      rw [distanceSq_def, ← sq_distanceOn (fun p _ ↦ liouville_cast_norm_le_one p)
        (fun p _ ↦ norm_dirichletTwist_le_one χ t p)]
      exact pow_le_pow_left₀ (distance_nonneg _ _ _) hlt.le 2
    rw [distance_def, distanceOn_def, ← distanceSq_def]
    exact Real.sqrt_le_sqrt (by dsimp only [ψ₀, S₀]; linarith)
  have hdist_t0 : distance (dirichletTwist ψ₀ t) (dirichletTwist ψ₀ 0) x ≤
      Real.sqrt (C₂ * (C_rep / 2) ^ 2 + S₀) := by
    have harch : distanceSq (fun _ ↦ 1) (archTwist (-t)) x ≤ C₂ * (C_rep / 2) ^ 2 := by
      have hsq : ((-t) * Real.log x) ^ 2 ≤ (C_rep / 2) ^ 2 := by
        rw [show ((-t) * Real.log x) ^ 2 = (|t| * Real.log x) ^ 2 by
          rw [mul_pow, mul_pow, neg_sq, sq_abs]]
        exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hlogx_pos).mp ht_le) 2
      exact (hupper (-t) (by linarith)).trans (mul_le_mul_of_nonneg_left hsq hC₂)
    rw [distance_def, distanceOn_def, ← distanceSq_def]
    exact Real.sqrt_le_sqrt ((distanceSq_dirichletTwist_zero_sub_t_le ψ₀ t x).trans (by
      dsimp only [S₀]; linarith))
  have htri : distance (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
      (dirichletTwist ψ₀ 0) x ≤ R₁ := by
    have htr := distance_triangle
      (f := (ArithmeticFunction.liouville : ArithmeticFunction ℂ))
      (g := dirichletTwist ψ₀ t) (h := dirichletTwist ψ₀ 0) (x := x)
      (fun p _ ↦ liouville_cast_norm_le_one p)
      (fun p _ ↦ norm_dirichletTwist_le_one ψ₀ t p)
      (fun p _ ↦ norm_dirichletTwist_le_one ψ₀ 0 p)
    exact htr.trans (add_le_add hdist_ψ₀t hdist_t0)
  have hdsq_upp : distanceSq (ArithmeticFunction.liouville : ArithmeticFunction ℂ)
      (dirichletTwist ψ₀ 0) x ≤ R₁ ^ 2 := by
    rw [distanceSq_def, ← sq_distanceOn (fun p _ ↦ liouville_cast_norm_le_one p)
      (fun p _ ↦ norm_dirichletTwist_le_one ψ₀ 0 p)]
    exact pow_le_pow_left₀ (distance_nonneg _ _ _) htri 2
  have hx_exp : max 3 (Real.exp 1) ≤ x :=
    max_le hx3 (((le_max_right X_rep (Real.exp 1)).trans (le_max_left _ _)).trans hx)
  have hdsq_low := distanceSq_liouville_dirichletTwist_zero_ge hm_Q (fun φ s {y} hy ↦ hL φ s hy) ψ₀
    hx_exp
  have hll := le_log_log_of_exp_exp_le ((le_max_right _ _).trans hx)
  linarith

end BaseCaseAndSharpness

end Pretentious
