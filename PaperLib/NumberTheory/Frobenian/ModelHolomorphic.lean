module

public import PaperLib.NumberTheory.Frobenian.FactorHolomorphic
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphic Factorization and Borel–Carathéodory Bounds for Model L-Functions

This module establishes the analytic continuation, zero-free star-convex logarithm, and
Borel–Carathéodory polynomial growth bounds for the Brauer–Hecke complex-power model Dirichlet
series `L(s, NumberTheory.rayClassModelArith L)` attached to a finite list
`L : List NumberTheory.RayClassPowerFactor`, assembling the single-factor holomorphic logarithms
from `PaperLib.NumberTheory.Frobenian.FactorHolomorphic`:

* **Model pole exponent and Selberg–Delange leading constant (`NumberTheory.rayClassModelExponent`,
  `NumberTheory.rayClassModelLeadingConst`)**: records the net pole exponent
  $w = \sum_{\chi_F = 1} c_F$ and the Selberg–Delange leading constant
  $\Gamma(w)^{-1} \exp(\sum_F c_F \ell_F(1))$ built from `NumberTheory.factorLogAtOne`.
* **Star-convex holomorphic factorization (`NumberTheory.exists_model_holomorphic_factor`)**:
  constructs a single holomorphic function $H_0$ on an open zero-free neighborhood of
  $\mathrm{Re}(s) \ge 1$ (including a closed disk $\overline{B}(1, \rho_0)$) such that
  $L(s, F_L) = H_0(s) (s - 1)^{-w}$ on $\mathrm{Re}(s) > 1$ and $\|H_0(s)\| \le C_L T^{M_L}$ on
  $1 - \eta_L(2T)/2 \le \mathrm{Re}(s) \le 2$, $|\mathrm{Im}(s)| \le T$.

## Main declarations

- `NumberTheory.rayClassModelExponent`
- `NumberTheory.rayClassModelExponent_def`
- `NumberTheory.rayClassModelExponent_nil`
- `NumberTheory.rayClassModelExponent_cons`
- `NumberTheory.rayClassModelLeadingConst`
- `NumberTheory.rayClassModelLeadingConst_def`
- `NumberTheory.exists_model_holomorphic_factor`
-/

public noncomputable section

open Complex Set

namespace NumberTheory

/-! ### Model Pole Exponent and Selberg–Delange Leading Constant -/

/-- The net logarithmic-singularity exponent $w = \sum_{\chi_F = 1} c_F$ of `L`. -/
@[expose] def rayClassModelExponent (L : List RayClassPowerFactor) : ℂ :=
  (L.map fun F ↦ @ite ℂ (F.char.character = 1) (Classical.propDecidable _) F.exponent 0).sum

/-- Definitional formula for `NumberTheory.rayClassModelExponent`. -/
theorem rayClassModelExponent_def (L : List RayClassPowerFactor) :
    rayClassModelExponent L =
      (L.map fun F ↦ @ite ℂ (F.char.character = 1) (Classical.propDecidable _) F.exponent 0).sum :=
  rfl

/-- On the empty list, `rayClassModelExponent [] = 0`. -/
@[simp]
theorem rayClassModelExponent_nil : rayClassModelExponent [] = 0 := rfl

/-- On a cons list, `rayClassModelExponent (F :: L)` adds `F.exponent` iff
`F.char.character = 1`. -/
@[simp]
theorem rayClassModelExponent_cons (F : RayClassPowerFactor) (L : List RayClassPowerFactor) :
    rayClassModelExponent (F :: L) =
      (@ite ℂ (F.char.character = 1) (Classical.propDecidable _) F.exponent 0) +
        rayClassModelExponent L :=
  rfl

/-- The Selberg–Delange leading constant $\Gamma(w)^{-1} \exp(\sum_F c_F \ell_F(1))$ of `L`. -/
@[expose] def rayClassModelLeadingConst (L : List RayClassPowerFactor) : ℂ :=
  (Complex.Gamma (rayClassModelExponent L))⁻¹ *
    Complex.exp (L.map fun F ↦ F.exponent * factorLogAtOne F).sum

/-- Definitional formula for `NumberTheory.rayClassModelLeadingConst`. -/
theorem rayClassModelLeadingConst_def (L : List RayClassPowerFactor) :
    rayClassModelLeadingConst L =
      (Complex.Gamma (rayClassModelExponent L))⁻¹ *
        Complex.exp (L.map fun F ↦ F.exponent * factorLogAtOne F).sum :=
  rfl

/-! ### List-Level Holomorphic Factorization for `rayClassModelArith` -/

/-- **Holomorphic factorization and Borel–Carathéodory growth for `rayClassModelArith`**: for
every list `L : List RayClassPowerFactor`, there exist an analytic function `H₀ : ℂ → ℂ` and
positive constants `ρ₀, c_L, C_L, M_L` (`ρ₀ ≤ 1 / 4`, `1 ≤ M_L`) such that:
1. `H₀` is analytic on `Metric.closedBall 1 ρ₀` with
   `H₀ 1 = exp (∑ F ← L, F.exponent * factorLogAtOne F)`;
2. for every `T ≥ 2`, letting `η = min (ρ₀ / 2) (c_L / log (2 * T + 3))`, `H₀` is holomorphic on
   `{s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T}`;
3. for every `s : ℂ` with `1 < s.re`,
   `LSeries (rayClassModelArith L) s = H₀ s * (s - 1) ^ (-rayClassModelExponent L)`;
4. for every `T ≥ 2` and `s : ℂ` with `1 - η / 2 ≤ s.re ≤ 2` and `|s.im| ≤ T`,
   `‖H₀ s‖ ≤ C_L * T ^ M_L`. -/
theorem exists_model_holomorphic_factor (L : List RayClassPowerFactor) :
    ∃ (H₀ : ℂ → ℂ) (ρ₀ c_L C_L M_L : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ 1 / 4 ∧ 0 < c_L ∧ 0 < C_L ∧ 1 ≤ M_L ∧
      AnalyticOnNhd ℂ H₀ (Metric.closedBall 1 ρ₀) ∧
      H₀ 1 = Complex.exp (L.map fun F ↦ F.exponent * factorLogAtOne F).sum ∧
      (∀ s : ℂ, 1 < s.re →
        LSeries (rayClassModelArith L ·) s =
          H₀ s * (s - 1) ^ (-rayClassModelExponent L)) ∧
      (∀ T : ℝ, 2 ≤ T →
        let η := min (ρ₀ / 2) (c_L / Real.log (2 * T + 3))
        DifferentiableOn ℂ H₀ {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T} ∧
        ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          ‖H₀ s‖ ≤ C_L * T ^ M_L) := by
  classical
  choose h_F δ_F c_F C_F hδ_pos hδ_le hc_pos hC_pos hh_diff hh_dir hh_one hh_bd using
    exists_factor_holomorphic_log
  let ρ₀ : ℝ := (1 / 2) * (L.map fun F ↦ min (δ_F F) (c_F F / Real.log 4)).foldr min (1 / 4)
  let c_L : ℝ := (L.map c_F).foldr min 1
  let A_L : ℝ := (L.map fun F ↦ ‖F.exponent‖ * C_F F).sum
  let M_L : ℝ := A_L + 1
  let C_L : ℝ := (3 : ℝ) ^ A_L
  let H₀ : ℂ → ℂ := fun s ↦ Complex.exp (L.map fun F ↦ F.exponent * h_F F s).sum
  have hfold_min_pos :
      ∀ (xs : List ℝ) (d : ℝ), 0 < d → (∀ x ∈ xs, 0 < x) → 0 < xs.foldr min d := by
    intro xs d hd hxs
    induction xs with
    | nil => exact hd
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact lt_min (hxs x (by simp)) (ih fun y hy ↦ hxs y (by simp [hy]))
  have hfold_min_le_init : ∀ (xs : List ℝ) (d : ℝ), xs.foldr min d ≤ d := by
    intro xs d
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => simp only [List.foldr_cons]; exact (min_le_right _ _).trans ih
  have hfold_min_mem : ∀ (xs : List ℝ) (d x : ℝ), x ∈ xs → xs.foldr min d ≤ x := by
    intro xs d x hx
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hx')
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp only [ρ₀]
    refine mul_pos (by norm_num) (hfold_min_pos _ (1 / 4) (by norm_num) fun x hx ↦ ?_)
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hx
    exact lt_min (hδ_pos F) (div_pos (hc_pos F) (Real.log_pos (by norm_num)))
  have hρ₀_le : ρ₀ ≤ 1 / 4 := by
    dsimp only [ρ₀]
    have := hfold_min_le_init (L.map fun F ↦ min (δ_F F) (c_F F / Real.log 4)) (1 / 4)
    linarith
  have hcL_pos : 0 < c_L := by
    refine hfold_min_pos _ 1 zero_lt_one fun x hx ↦ ?_
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hx
    exact hc_pos F
  have hAL_nonneg : 0 ≤ A_L := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨F, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (norm_nonneg _) (hC_pos F).le
  have hCL_pos : 0 < C_L := Real.rpow_pos_of_pos (by norm_num) A_L
  have hML_ge1 : 1 ≤ M_L := by dsimp only [M_L]; linarith
  have hmem_Ω_ball : ∀ F ∈ L, ∀ s ∈ Metric.closedBall (1 : ℂ) ρ₀,
      s ∈ {z : ℂ | 1 - min (δ_F F) (c_F F / Real.log (|z.im| + 3)) < z.re} := by
    intro F hFL s hs
    simp only [Metric.mem_closedBall, dist_eq_norm] at hs
    simp only [mem_ofPred_eq]
    have him_le : |s.im| ≤ ρ₀ := by
      simpa using (Complex.abs_im_le_norm (s - 1)).trans hs
    have hre_ge : 1 - ρ₀ ≤ s.re := by
      have := Complex.abs_re_le_norm (s - 1)
      have := (abs_le.mp (this.trans hs)).1
      simp only [sub_re, one_re] at this
      linarith
    have hlog4 : Real.log (|s.im| + 3) ≤ Real.log 4 :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hmin_le : min (δ_F F) (c_F F / Real.log 4) ≤
        min (δ_F F) (c_F F / Real.log (|s.im| + 3)) :=
      min_le_min_left (δ_F F) (div_le_div_of_nonneg_left (hc_pos F).le
        (Real.log_pos (by linarith [abs_nonneg s.im])) hlog4)
    have hfold_le : 2 * ρ₀ ≤ min (δ_F F) (c_F F / Real.log 4) := by
      have := hfold_min_mem (L.map fun G ↦ min (δ_F G) (c_F G / Real.log 4)) (1 / 4)
        (min (δ_F F) (c_F F / Real.log 4)) (List.mem_map.mpr ⟨F, hFL, rfl⟩)
      dsimp only [ρ₀]
      linarith
    linarith
  have hΩ_open : ∀ F : RayClassPowerFactor,
      IsOpen {z : ℂ | 1 - min (δ_F F) (c_F F / Real.log (|z.im| + 3)) < z.re} := by
    intro F
    refine isOpen_lt ?_ Complex.continuous_re
    refine continuous_const.sub (continuous_const.min (Continuous.div continuous_const ?_ ?_))
    · exact Real.continuousOn_log.comp_continuous
        ((continuous_abs.comp Complex.continuous_im).add continuous_const)
        fun s ↦ ne_of_gt (by linarith [abs_nonneg s.im])
    · exact fun s ↦ (Real.log_pos (by linarith [abs_nonneg s.im])).ne'
  have hsum_analytic : ∀ (M : List RayClassPowerFactor) (U : Set ℂ), IsOpen U →
      (∀ F ∈ M, DifferentiableOn ℂ (h_F F) U) →
      AnalyticOnNhd ℂ (fun s ↦ Complex.exp (M.map fun F ↦ F.exponent * h_F F s).sum) U := by
    intro M U hUo hM
    have hdiff : DifferentiableOn ℂ (fun s ↦ (M.map fun F ↦ F.exponent * h_F F s).sum) U := by
      induction M with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact differentiableOn_const 0
      | cons F M ih =>
        have h1 : DifferentiableOn ℂ (fun s ↦ F.exponent * h_F F s) U :=
          (hM F (by simp)).const_mul F.exponent
        have h2 := ih fun G hG ↦ hM G (by simp [hG])
        intro s hs
        simp only [List.map_cons, List.sum_cons]
        exact (h1 s hs).add (h2 s hs)
    exact fun s hs ↦ (hdiff.analyticAt (hUo.mem_nhds hs)).cexp
  refine ⟨H₀, ρ₀, c_L, C_L, M_L, hρ₀_pos, hρ₀_le, hcL_pos, hCL_pos, hML_ge1, ?_, ?_, ?_, ?_⟩
  · intro s hs
    let Ω_all : Set ℂ :=
      ⋂ F ∈ L, {z : ℂ | 1 - min (δ_F F) (c_F F / Real.log (|z.im| + 3)) < z.re}
    have hΩall_open : IsOpen Ω_all := by
      have hset :
          Ω_all =
            ⋂ F ∈ L.toFinset,
              {z : ℂ | 1 - min (δ_F F) (c_F F / Real.log (|z.im| + 3)) < z.re} := by
        ext z
        simp [Ω_all]
      rw [hset]
      exact isOpen_biInter_finset fun F _ ↦ hΩ_open F
    have hs_mem : s ∈ Ω_all := mem_iInter₂.mpr fun F hF ↦ hmem_Ω_ball F hF s hs
    refine hsum_analytic L Ω_all hΩall_open (fun F hF ↦ (hh_diff F).mono ?_) s hs_mem
    exact iInter₂_subset F hF
  · dsimp only [H₀]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun F _ ↦ ?_)
    rw [← hh_one F]
  · intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at hs
    rw [LSeries_rayClassModelArith_eq_exp L hs]
    dsimp only [H₀]
    rw [Complex.cpow_def_of_ne_zero (sub_ne_zero.mpr hs1), ← Complex.exp_add]
    congr 1
    have hsum_eq : ∀ M : List RayClassPowerFactor,
        (M.map fun F ↦ F.exponent * factorEulerLog F s).sum +
          rayClassModelExponent M * Complex.log (s - 1) =
          (M.map fun F ↦ F.exponent * h_F F s).sum := by
      intro M
      induction M with
      | nil => simp
      | cons F M ih =>
        simp only [List.map_cons, List.sum_cons, rayClassModelExponent_cons]
        rw [hh_dir F s hs]
        have hstep : F.exponent * factorEulerLog F s +
            (@ite ℂ (F.char.character = 1) (Classical.propDecidable _) F.exponent 0) *
              Complex.log (s - 1) =
            F.exponent * (factorEulerLog F s +
              (@ite ℂ (F.char.character = 1) (Classical.propDecidable _)
                (Complex.log (s - 1)) 0)) := by
          split_ifs <;> ring
        linear_combination ih + hstep
    linear_combination hsum_eq L
  · intro T hT
    extract_lets η
    have hη_le : ∀ F ∈ L, η ≤ min (δ_F F) (c_F F / Real.log (2 * T + 3)) := by
      intro F hF
      have h1 : ρ₀ / 2 ≤ δ_F F := by
        have hmem := hfold_min_mem (L.map fun G ↦ min (δ_F G) (c_F G / Real.log 4)) (1 / 4)
          (min (δ_F F) (c_F F / Real.log 4)) (List.mem_map.mpr ⟨F, hF, rfl⟩)
        have hmin := min_le_left (δ_F F) (c_F F / Real.log 4)
        dsimp only [ρ₀] at hρ₀_pos ⊢
        linarith [hδ_pos F, hρ₀_pos]
      have h2 : c_L / Real.log (2 * T + 3) ≤ c_F F / Real.log (2 * T + 3) :=
        div_le_div_of_nonneg_right
          (hfold_min_mem (L.map c_F) 1 (c_F F) (List.mem_map.mpr ⟨F, hF, rfl⟩))
          (Real.log_nonneg (by linarith))
      exact min_le_min h1 h2
    refine ⟨?_, fun s hs_lo hs_hi him_T ↦ ?_⟩
    · let U_T : Set ℂ := {s : ℂ | 1 - η < s.re ∧ |s.im| < 2 * T}
      have hUT_open : IsOpen U_T :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      refine (hsum_analytic L U_T hUT_open fun F hF ↦ (hh_diff F).mono ?_).differentiableOn
      intro s hs
      simp only [U_T, mem_ofPred_eq] at hs
      simp only [mem_ofPred_eq]
      have hlog_le : Real.log (|s.im| + 3) ≤ Real.log (2 * T + 3) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
      have hmin_le : min (δ_F F) (c_F F / Real.log (2 * T + 3)) ≤
          min (δ_F F) (c_F F / Real.log (|s.im| + 3)) :=
        min_le_min_left (δ_F F) (div_le_div_of_nonneg_left (hc_pos F).le
          (Real.log_pos (by linarith [abs_nonneg s.im])) hlog_le)
      linarith [hη_le F hF]
    · dsimp only [H₀]
      rw [Complex.norm_exp]
      have hre_le : (L.map fun F ↦ F.exponent * h_F F s).sum.re ≤ A_L * Real.log (T + 3) := by
        calc
          (L.map fun F ↦ F.exponent * h_F F s).sum.re
            ≤ ‖(L.map fun F ↦ F.exponent * h_F F s).sum‖ := Complex.re_le_norm _
          _ ≤ (L.map fun F ↦ ‖F.exponent * h_F F s‖).sum := by
              have hnorm_list : ∀ M : List RayClassPowerFactor,
                  ‖(M.map fun F ↦ F.exponent * h_F F s).sum‖ ≤
                    (M.map fun F ↦ ‖F.exponent * h_F F s‖).sum := by
                intro M
                induction M with
                | nil => simp
                | cons F M ih =>
                  simp only [List.map_cons, List.sum_cons]
                  exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
              exact hnorm_list L
          _ ≤ (L.map fun F ↦ ‖F.exponent‖ * (C_F F * Real.log (T + 3))).sum := by
              have hlist_le : ∀ M : List RayClassPowerFactor,
                  (∀ F ∈ M,
                    ‖F.exponent * h_F F s‖ ≤ ‖F.exponent‖ * (C_F F * Real.log (T + 3))) →
                  (M.map fun F ↦ ‖F.exponent * h_F F s‖).sum ≤
                    (M.map fun F ↦ ‖F.exponent‖ * (C_F F * Real.log (T + 3))).sum := by
                intro M hsub
                induction M with
                | nil => simp
                | cons F M ih =>
                  simp only [List.map_cons, List.sum_cons]
                  exact add_le_add (hsub F (by simp)) (ih fun G hG ↦ hsub G (by simp [hG]))
              exact hlist_le L fun F hF ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (hh_bd F T hT s (by linarith [hη_le F hF]) hs_hi him_T) (norm_nonneg _)
          _ = A_L * Real.log (T + 3) := by
              dsimp only [A_L]
              have hlist_mul : ∀ M : List RayClassPowerFactor,
                  (M.map fun F ↦ ‖F.exponent‖ * (C_F F * Real.log (T + 3))).sum =
                    (M.map fun F ↦ ‖F.exponent‖ * C_F F).sum * Real.log (T + 3) := by
                intro M
                induction M with
                | nil => simp
                | cons F M ih =>
                  simp only [List.map_cons, List.sum_cons]
                  linarith [show ‖F.exponent‖ * (C_F F * Real.log (T + 3)) =
                    (‖F.exponent‖ * C_F F) * Real.log (T + 3) by ring]
              exact hlist_mul L
      calc
        Real.exp ((L.map fun F ↦ F.exponent * h_F F s).sum.re)
          ≤ Real.exp (A_L * Real.log (T + 3)) := Real.exp_le_exp.mpr hre_le
        _ = (T + 3) ^ A_L := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]
        _ ≤ (3 * T) ^ A_L := Real.rpow_le_rpow (by linarith) (by linarith) hAL_nonneg
        _ = C_L * T ^ A_L := by
            dsimp only [C_L]
            exact Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ C_L * T ^ M_L := by
            refine mul_le_mul_of_nonneg_left ?_ hCL_pos.le
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [M_L]; linarith)

end NumberTheory
