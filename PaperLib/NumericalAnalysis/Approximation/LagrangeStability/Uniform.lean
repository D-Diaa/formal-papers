module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Uniform-Grid Lebesgue Stability and Banach-Valued Lagrange Error Bounds

Quantitative Lebesgue stability and $L^\infty$ / $L^2$ Banach-valued interpolation error bounds for
univariate Lagrange interpolation:

1. **Affine scaling invariance of `Lagrange.lebesgueSum` and `Lagrange.lebesgueConstant`**:
   invariance under `τ ↦ t₀ + dt * τ` (`dt ≠ 0`) and on `[a, b]` (`a < b`), bridging
   `Lagrange.lebesgueSum` (`Quadrature.LagrangeInterpolation`) with `Lagrange.lebesgueFunction`
   and `Lagrange.lebesgueConstant` (`Approximation.Lagrange`).
2. **Uniform-grid Lebesgue stability**: exact binomial domination `|ℓ_j(τ)| ≤ Nat.choose m j` for
   `Quadrature.equidistantUnitNodes m`, yielding the uniform-grid Lebesgue constant bound `2 ^ m`
   independent of interval endpoints and mesh size, operator-norm stability for
   `Lagrange.nodalProjector`, and nodal-supremum and $\ell^2$ stability for
   `Lagrange.nodalReconstruct`.
3. **Banach-valued $L^\infty$, $L^2([a, b])$, and $L^2$-derivative Lagrange error bounds**:
   integrated $L^2([a, b])$ Cauchy–Rolle bounds (`O((b - a)^{2M+3})` and `O(h^{2m+3})`), Taylor
   polynomial reproduction by `Lagrange.nodalReconstruct`, and Cauchy–Schwarz Taylor integral
   remainder error estimates (`O((b - a)^{2M+1} ∫ ‖f^{(M+1)}‖^2)`) together with nodal domination
   inequalities.

## Main declarations

* `Lagrange.lebesgueSum_affine`, `Lagrange.lebesgueSum_affine_eval`,
  `Lagrange.lebesgueSum_Icc_of_unit`, `Lagrange.lebesgueSum_Icc_of_unit_eval`,
  `Lagrange.lebesgueFunction_eq_lebesgueSum`, `Lagrange.lebesgueConstant_le_of_lebesgueSum_le`,
  `Lagrange.lebesgueSum_le_lebesgueConstant`, `Lagrange.lebesgueConstant_affine`.
* `Lagrange.abs_eval_basis_equidistantUnitNodes_le`,
  `Lagrange.lebesgueSum_equidistantUnitNodes_le`,
  `Lagrange.lebesgueConstant_equidistantUnitNodes_le`,
  `Lagrange.lebesgueSum_affine_equidistantUnitNodes_le`, `Lagrange.lebesgueSum_uniformGrid_le`,
  `Lagrange.lebesgueConstant_uniformGrid_le`, `Lagrange.norm_nodalProjector_le`,
  `Lagrange.norm_nodalProjector_uniformGrid_le`, `Lagrange.continuous_nodalReconstruct`,
  `Lagrange.norm_nodalReconstruct_le_lebesgueSum_mul_sup'`,
  `Lagrange.norm_nodalReconstruct_equidistantUnitNodes_le`,
  `Lagrange.norm_nodalReconstruct_uniformGrid_le`,
  `Lagrange.norm_nodalReconstruct_sq_le_lebesgueSum_sq_mul_sum`.
* `Lagrange.norm_sub_nodalReconstruct_sq_le_pow`,
  `Lagrange.integral_norm_sub_nodalReconstruct_sq_le`,
  `Lagrange.integral_norm_sub_nodalReconstruct_uniform_sq_le`,
  `Lagrange.nodalReconstruct_taylorWithinEval`,
  `Lagrange.norm_sub_taylorWithinEval_sq_le_integral_sq`,
  `Lagrange.norm_sub_nodalReconstruct_sq_le_integral_deriv_sq`,
  `Lagrange.norm_sq_le_nodalReconstruct_integral_deriv_sq`,
  `Lagrange.integral_norm_sub_nodalReconstruct_sq_le_integral_deriv_sq`.
-/

@[expose] public section

open MeasureTheory
open scoped Polynomial

namespace Lagrange

/-! ### 1. Affine scaling invariance of `Lagrange.lebesgueSum` and `Lagrange.lebesgueConstant` -/

section AffineLebesgue

/-- Affine scaling invariance of `Lagrange.lebesgueSum` under `τ ↦ t₀ + dt * τ` for `dt ≠ 0`. -/
theorem lebesgueSum_affine {M : ℕ} (ξ : Fin (M + 1) → ℝ) {t₀ dt : ℝ} (hdt : dt ≠ 0) (τ : ℝ) :
    lebesgueSum (fun k ↦ t₀ + dt * ξ k) (t₀ + dt * τ) = lebesgueSum ξ τ := by
  simp_rw [lebesgueSum_apply, eval_basis_affine hdt]

/-- Affine pullback evaluation of `Lagrange.lebesgueSum` at arbitrary `t : ℝ` for `dt ≠ 0`. -/
theorem lebesgueSum_affine_eval {M : ℕ} (ξ : Fin (M + 1) → ℝ) {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (t : ℝ) :
    lebesgueSum (fun k ↦ t₀ + dt * ξ k) t = lebesgueSum ξ ((t - t₀) / dt) := by
  have ht : t₀ + dt * ((t - t₀) / dt) = t := by field_simp [hdt]; ring
  conv_lhs => rw [← ht]
  exact lebesgueSum_affine ξ hdt ((t - t₀) / dt)

/-- Affine scaling invariance of `Lagrange.lebesgueSum` from `[0, 1]` to `[a, b]` when `a < b`. -/
theorem lebesgueSum_Icc_of_unit {M : ℕ} (ξ : Fin (M + 1) → ℝ) {a b : ℝ} (hab : a < b) (τ : ℝ) :
    lebesgueSum (fun k ↦ a + (b - a) * ξ k) (a + (b - a) * τ) = lebesgueSum ξ τ :=
  lebesgueSum_affine ξ (sub_pos.mpr hab).ne' τ

/-- Pullback evaluation of `Lagrange.lebesgueSum` on `[a, b]` (`a < b`) in terms of `[0, 1]`. -/
theorem lebesgueSum_Icc_of_unit_eval {M : ℕ} (ξ : Fin (M + 1) → ℝ) {a b : ℝ} (hab : a < b)
    (t : ℝ) :
    lebesgueSum (fun k ↦ a + (b - a) * ξ k) t = lebesgueSum ξ ((t - a) / (b - a)) :=
  lebesgueSum_affine_eval ξ (sub_pos.mpr hab).ne' t

/-- Pointwise identification of `Lagrange.lebesgueFunction` with `Lagrange.lebesgueSum`. -/
theorem lebesgueFunction_eq_lebesgueSum (a b : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (t : Set.Icc a b) :
    lebesgueFunction a b x t = lebesgueSum x t.1 := by
  rw [lebesgueFunction_apply, lebesgueSum_apply]

/-- Bounding `Lagrange.lebesgueSum` uniformly on `Set.Icc a b` bounds `Lagrange.lebesgueConstant`.
-/
theorem lebesgueConstant_le_of_lebesgueSum_le {a b M : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hM : 0 ≤ M) (h : ∀ t ∈ Set.Icc a b, lebesgueSum x t ≤ M) :
    lebesgueConstant a b x ≤ M := by
  rw [lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ hM).mpr fun t ↦ ?_
  rw [lebesgueFunction_eq_lebesgueSum, Real.norm_eq_abs, abs_of_nonneg (lebesgueSum_nonneg x t.1)]
  exact h t.1 t.2

/-- Every point `t ∈ Set.Icc a b` satisfies
`Lagrange.lebesgueSum x t ≤ Lagrange.lebesgueConstant a b x`. -/
theorem lebesgueSum_le_lebesgueConstant {a b : ℝ} {n : ℕ} (x : Fin (n + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    lebesgueSum x t ≤ lebesgueConstant a b x := by
  rw [← lebesgueFunction_eq_lebesgueSum a b x ⟨t, ht⟩]
  refine (le_abs_self _).trans ?_
  simpa [Real.norm_eq_abs, lebesgueConstant_def] using
    ContinuousMap.norm_coe_le_norm (lebesgueFunction a b x) ⟨t, ht⟩

/-- Affine invariance of `Lagrange.lebesgueConstant` from `[0, 1]` to `[a, b]` when `a < b`. -/
theorem lebesgueConstant_affine {a b : ℝ} (hab : a < b) {n : ℕ} (ξ : Fin (n + 1) → ℝ) :
    lebesgueConstant a b (fun k ↦ a + (b - a) * ξ k) = lebesgueConstant 0 1 ξ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine le_antisymm ?_ ?_
  · refine lebesgueConstant_le_of_lebesgueSum_le (lebesgueConstant_nonneg 0 1 ξ) fun t ht ↦ ?_
    rw [lebesgueSum_Icc_of_unit_eval ξ hab t]
    have hunit : (t - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (by linarith [ht.2])⟩
    exact lebesgueSum_le_lebesgueConstant ξ hunit
  · refine lebesgueConstant_le_of_lebesgueSum_le (lebesgueConstant_nonneg a b _) fun τ hτ ↦ ?_
    rw [← lebesgueSum_Icc_of_unit ξ hab τ]
    have hIcc : a + (b - a) * τ ∈ Set.Icc a b :=
      ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    exact lebesgueSum_le_lebesgueConstant _ hIcc

end AffineLebesgue

/-! ### 2. Uniform-grid Lebesgue stability and nodal-projector bounds -/

section UniformLebesgue

private lemma factorial_mul_factorial_le_factorial_add_sub_one :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a.factorial * b.factorial ≤ (a + b - 1).factorial := by
  intro a b ha hb
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction b' with
  | zero => simp
  | succ b' ih =>
    have h1 : a.factorial * (b' + 1).factorial ≤ (a + b').factorial := ih (by omega)
    have hle : b' + 2 ≤ a + b' + 1 := by omega
    calc a.factorial * (b' + 1 + 1).factorial
        = (b' + 2) * (a.factorial * (b' + 1).factorial) := by rw [Nat.factorial_succ]; ring
      _ ≤ (a + b' + 1) * (a + b').factorial := Nat.mul_le_mul hle h1
      _ = (a + (b' + 1 + 1) - 1).factorial := by
        rw [show a + (b' + 1 + 1) - 1 = (a + b') + 1 by omega, Nat.factorial_succ]

private lemma prod_filter_le_factorial {m r : ℕ} (hr : r < m) (S : Finset (Fin (m + 1)))
    (hS : S ⊆ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val ≤ r)) :
    (∏ k ∈ S, (r + 1 - k.val : ℝ)) ≤ ((r + 1).factorial : ℝ) := by
  let T := Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val ≤ r)
  have h1 : (∏ k ∈ S, (r + 1 - k.val : ℝ)) ≤ ∏ k ∈ T, (r + 1 - k.val : ℝ) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hS (fun k hk ↦ ?_) (fun k hk _ ↦ ?_)
    · have hk' := (Finset.mem_filter.mp (hS hk)).2
      have : (k.val : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk'
      linarith
    · have hk' := (Finset.mem_filter.mp hk).2
      have : (k.val : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hk'
      linarith
  have hT : (∏ k ∈ T, (r + 1 - k.val : ℝ)) = ((r + 1).factorial : ℝ) := by
    let f : Fin (m + 1) → ℕ := fun k ↦ r - k.val
    have hinj : Set.InjOn f T := fun i hi j hj hij ↦ Fin.ext (by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp [f] at hij; omega)
    have himg : T.image f = Finset.range (r + 1) := by
      ext t
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, f]
      refine ⟨?_, fun ht ↦ ?_⟩
      · rintro ⟨k, hk, rfl⟩; omega
      · refine ⟨⟨r - t, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    have hcast : ∀ k ∈ T, ((r + 1 - k.val : ℝ)) = (((f k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
      have hk' := (Finset.mem_filter.mp hk).2
      have hnat : r + 1 - k.val = f k + 1 := by dsimp [f]; omega
      have hreal : (r : ℝ) + 1 - (k.val : ℝ) = ((r + 1 - k.val : ℕ) : ℝ) := by
        push_cast [show k.val ≤ r + 1 by omega]
        ring
      rw [hreal, hnat]
    rw [Finset.prod_congr rfl hcast]
    rw [← Finset.prod_image (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) hinj, himg]
    have hnat : (∏ t ∈ Finset.range (r + 1), (t + 1 : ℕ)) = (r + 1).factorial :=
      Finset.prod_range_add_one_eq_factorial (r + 1)
    exact_mod_cast hnat
  exact h1.trans_eq hT

private lemma prod_filter_gt_le_factorial {m r : ℕ} (hr : r < m) (S : Finset (Fin (m + 1)))
    (hS : S ⊆ Finset.univ.filter (fun k : Fin (m + 1) ↦ r < k.val)) :
    (∏ k ∈ S, ((k.val : ℝ) - r)) ≤ ((m - r).factorial : ℝ) := by
  let T := Finset.univ.filter (fun k : Fin (m + 1) ↦ r < k.val)
  have h1 : (∏ k ∈ S, ((k.val : ℝ) - r)) ≤ ∏ k ∈ T, ((k.val : ℝ) - r) := by
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hS (fun k hk ↦ ?_) (fun k hk _ ↦ ?_)
    · have hk' : r + 1 ≤ k.val := (Finset.mem_filter.mp (hS hk)).2
      have : (r : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hk'
      linarith
    · have hk' : r + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
      have : (r : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hk'
      linarith
  have hT : (∏ k ∈ T, ((k.val : ℝ) - r)) = ((m - r).factorial : ℝ) := by
    let f : Fin (m + 1) → ℕ := fun k ↦ k.val - (r + 1)
    have hinj : Set.InjOn f T := fun i hi j hj hij ↦ Fin.ext (by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp [f] at hij; omega)
    have himg : T.image f = Finset.range (m - r) := by
      ext t
      simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, f]
      refine ⟨?_, fun ht ↦ ?_⟩
      · rintro ⟨k, hk, rfl⟩; have hk_le := Nat.le_of_lt_succ k.isLt; omega
      · refine ⟨⟨t + r + 1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    have hcast : ∀ k ∈ T, ((k.val : ℝ) - r) = (((f k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
      have hk' : r + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
      have hnat : k.val - r = f k + 1 := by dsimp [f]; omega
      have : (k.val : ℝ) - (r : ℝ) = ((k.val - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [this, hnat]
    rw [Finset.prod_congr rfl hcast]
    rw [← Finset.prod_image (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) hinj, himg]
    have hnat : (∏ t ∈ Finset.range (m - r), (t + 1 : ℕ)) = (m - r).factorial :=
      Finset.prod_range_add_one_eq_factorial (m - r)
    exact_mod_cast hnat
  exact h1.trans_eq hT

private lemma prod_erase_abs_sub_le_factorial {m : ℕ} (j : Fin (m + 1)) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) m) :
    (∏ k ∈ Finset.univ.erase j, |u - (k : ℝ)|) ≤ (m.factorial : ℝ) := by
  rcases eq_or_lt_of_le hu.2 with rfl | hum
  · by_cases hjm : j.val = m
    · have hj_eq : j = Fin.last m := Fin.ext hjm
      rw [hj_eq]
      let f : Fin (m + 1) → ℕ := fun k ↦ m - 1 - k.val
      have hinj : Set.InjOn f (Finset.univ.erase (Fin.last m)) := fun a ha b hb hab ↦ Fin.ext (by
        have ha' : a.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt)
          (fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h))
        have hb' : b.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt)
          (fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h))
        dsimp [f] at hab; omega)
      have himg : (Finset.univ.erase (Fin.last m)).image f = Finset.range m := by
        ext t
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_range, f]
        refine ⟨?_, fun ht ↦ ?_⟩
        · rintro ⟨k, hk, rfl⟩
          have hk' : k.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
            (fun h ↦ hk (Fin.ext h))
          omega
        · refine ⟨⟨m - 1 - t, by omega⟩, fun h ↦ ?_, by dsimp; omega⟩
          have := congrArg Fin.val h; simp at this; omega
      have hcast : ∀ k ∈ Finset.univ.erase (Fin.last m),
          |(m : ℝ) - (k : ℝ)| = (((f k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
        have hk' : k.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
          (fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h))
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk'.le))]
        have hnat : m - k.val = f k + 1 := by dsimp [f]; omega
        rw [← Nat.cast_sub hk'.le, hnat]
      rw [Finset.prod_congr rfl hcast,
        ← Finset.prod_image (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) hinj, himg]
      have hnat : (∏ t ∈ Finset.range m, (t + 1 : ℕ)) = m.factorial :=
        Finset.prod_range_add_one_eq_factorial m
      exact_mod_cast hnat.le
    · have hm_mem : (Fin.last m : Fin (m + 1)) ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨fun h ↦ hjm (congrArg Fin.val h).symm, Finset.mem_univ _⟩
      have hzero : ∏ k ∈ Finset.univ.erase j, |(m : ℝ) - (k : ℝ)| = 0 :=
        Finset.prod_eq_zero hm_mem (by simp)
      rw [hzero]
      exact Nat.cast_nonneg _
  · set r : ℕ := Nat.floor u
    have hr_le : (r : ℝ) ≤ u := Nat.floor_le hu.1
    have hu_lt : u < (r : ℝ) + 1 := Nat.lt_floor_add_one u
    have hrm : r < m := by
      by_contra hnot
      have hm_le : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (not_lt.mp hnot)
      linarith
    let S₁ := (Finset.univ.erase j).filter (fun k : Fin (m + 1) ↦ k.val ≤ r)
    let S₂ := (Finset.univ.erase j).filter (fun k : Fin (m + 1) ↦ r < k.val)
    have hunion : Finset.univ.erase j = S₁ ∪ S₂ := by
      ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      rcases le_or_gt k.val r with hk | hk <;> simp [hk]
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦
      not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hp1 : ∏ k ∈ S₁, |u - (k : ℝ)| ≤ ((r + 1).factorial : ℝ) := by
      have hle : ∀ k ∈ S₁, |u - (k : ℝ)| ≤ (r + 1 - k.val : ℝ) := fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hk_le_u : (k.val : ℝ) ≤ u := (Nat.cast_le.mpr hk').trans hr_le
        rw [abs_of_nonneg (sub_nonneg.mpr hk_le_u)]
        linarith
      calc ∏ k ∈ S₁, |u - (k : ℝ)|
          ≤ ∏ k ∈ S₁, (r + 1 - k.val : ℝ) := by
            gcongr with k hk; exact hle k hk
        _ ≤ ((r + 1).factorial : ℝ) := prod_filter_le_factorial hrm S₁
            (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hp2 : ∏ k ∈ S₂, |u - (k : ℝ)| ≤ ((m - r).factorial : ℝ) := by
      have hle : ∀ k ∈ S₂, |u - (k : ℝ)| ≤ ((k.val : ℝ) - r) := fun k hk ↦ by
        have hk' : r + 1 ≤ k.val := (Finset.mem_filter.mp hk).2
        have hu_le_k : u ≤ (k.val : ℝ) := hu_lt.le.trans (by exact_mod_cast hk')
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu_le_k)]
        linarith
      calc ∏ k ∈ S₂, |u - (k : ℝ)|
          ≤ ∏ k ∈ S₂, ((k.val : ℝ) - r) := by
            gcongr with k hk; exact hle k hk
        _ ≤ ((m - r).factorial : ℝ) := prod_filter_gt_le_factorial hrm S₂
            (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have hfac : ((r + 1).factorial : ℝ) * ((m - r).factorial : ℝ) ≤ (m.factorial : ℝ) := by
      have hnat := factorial_mul_factorial_le_factorial_add_sub_one (r + 1) (m - r)
        (by omega) (by omega)
      rw [show (r + 1) + (m - r) - 1 = m by omega] at hnat
      exact_mod_cast hnat
    rw [hunion, Finset.prod_union hdisj]
    calc (∏ k ∈ S₁, |u - (k : ℝ)|) * ∏ k ∈ S₂, |u - (k : ℝ)|
        ≤ ((r + 1).factorial : ℝ) * ((m - r).factorial : ℝ) :=
          mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ ≤ (m.factorial : ℝ) := hfac

private lemma prod_erase_nat_abs_sub_eq_factorial {m : ℕ} (j : Fin (m + 1)) :
    (∏ k ∈ Finset.univ.erase j, |(j : ℝ) - (k : ℝ)|) =
      ((j.val).factorial : ℝ) * ((m - j.val).factorial : ℝ) := by
  let S₁ := (Finset.univ.erase j).filter (fun k : Fin (m + 1) ↦ k < j)
  let S₂ := (Finset.univ.erase j).filter (fun k : Fin (m + 1) ↦ j < k)
  have hunion : Finset.univ.erase j = S₁ ∪ S₂ := by
    ext k
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    exact ⟨fun h ↦ (ne_iff_lt_or_gt.mp h).imp (fun hlt ↦ ⟨h, hlt⟩) (fun hgt ↦ ⟨h, hgt⟩),
      by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hp1 : ∏ k ∈ S₁, |(j : ℝ) - (k : ℝ)| = ((j.val).factorial : ℝ) := by
    let f : Fin (m + 1) → ℕ := fun k ↦ j.val - 1 - k.val
    have hinj : Set.InjOn f S₁ := fun a ha b hb hab ↦ Fin.ext (by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp [f] at hab; omega)
    have himg : S₁.image f = Finset.range j.val := by
      ext t
      simp only [S₁, Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_range, f]
      refine ⟨?_, fun ht ↦ ?_⟩
      · rintro ⟨k, ⟨⟨_, _⟩, hkj⟩, rfl⟩; have : k.val < j.val := hkj; omega
      · refine ⟨⟨j.val - 1 - t, by omega⟩, ⟨⟨Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)),
          trivial⟩, Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp; omega⟩
    have hcast : ∀ k ∈ S₁, |(j : ℝ) - (k : ℝ)| = (((f k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
      have hk' : k.val < j.val := (Finset.mem_filter.mp hk).2
      change |(j.val : ℝ) - (k.val : ℝ)| = _
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk'.le))]
      have hnat : j.val - k.val = f k + 1 := by dsimp [f]; omega
      rw [← Nat.cast_sub hk'.le, hnat]
    rw [Finset.prod_congr rfl hcast,
      ← Finset.prod_image (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) hinj, himg]
    have hnat : (∏ t ∈ Finset.range j.val, (t + 1 : ℕ)) = (j.val).factorial :=
      Finset.prod_range_add_one_eq_factorial j.val
    exact_mod_cast hnat
  have hp2 : ∏ k ∈ S₂, |(j : ℝ) - (k : ℝ)| = ((m - j.val).factorial : ℝ) := by
    let f : Fin (m + 1) → ℕ := fun k ↦ k.val - j.val - 1
    have hinj : Set.InjOn f S₂ := fun a ha b hb hab ↦ Fin.ext (by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp [f] at hab; omega)
    have himg : S₂.image f = Finset.range (m - j.val) := by
      ext t
      simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_range, f]
      refine ⟨?_, fun ht ↦ ?_⟩
      · rintro ⟨k, ⟨⟨_, _⟩, hjk⟩, rfl⟩
        have hk_le := Nat.le_of_lt_succ k.isLt
        have hjk' : j.val < k.val := hjk
        omega
      · refine ⟨⟨j.val + 1 + t, by omega⟩, ⟨⟨Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega)),
          trivial⟩, Fin.mk_lt_mk.mpr (by omega)⟩, by dsimp; omega⟩
    have hcast : ∀ k ∈ S₂, |(j : ℝ) - (k : ℝ)| = (((f k + 1 : ℕ) : ℝ)) := fun k hk ↦ by
      have hk' : j.val < k.val := (Finset.mem_filter.mp hk).2
      change |(j.val : ℝ) - (k.val : ℝ)| = _
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk'.le))]
      have hnat : k.val - j.val = f k + 1 := by dsimp [f]; omega
      rw [← Nat.cast_sub hk'.le, hnat]
    rw [Finset.prod_congr rfl hcast,
      ← Finset.prod_image (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ)) hinj, himg]
    have hnat : (∏ t ∈ Finset.range (m - j.val), (t + 1 : ℕ)) = (m - j.val).factorial :=
      Finset.prod_range_add_one_eq_factorial (m - j.val)
    exact_mod_cast hnat
  rw [hunion, Finset.prod_union hdisj, hp1, hp2]

/-- Binomial bound on individual equidistant Lagrange basis polynomials on `[0, 1]`:
`|(Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes m) j).eval τ| ≤ m.choose j`. -/
theorem abs_eval_basis_equidistantUnitNodes_le (m : ℕ) (j : Fin (m + 1)) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes m) j).eval τ| ≤
      (m.choose j.val : ℝ) := by
  cases m with
  | zero =>
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp [Lagrange.basis]
  | succ m' =>
    have hm_ne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
    have hm0 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have hbasis_term : ∀ k ∈ Finset.univ.erase j,
        |(Lagrange.basisDivisor (Quadrature.equidistantUnitNodes (m' + 1) j)
            (Quadrature.equidistantUnitNodes (m' + 1) k)).eval τ| =
          |((m' + 1 : ℕ) : ℝ) * τ - (k : ℝ)| / |(j : ℝ) - (k : ℝ)| := fun k hk ↦ by
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hjk_ne : (j : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hkj.symm (Fin.ext (by
        exact_mod_cast h))
      simp only [Lagrange.basisDivisor, Quadrature.equidistantUnitNodes_apply, hm_ne, ↓reduceIte,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      have hEq : ((j : ℝ) / ((m' + 1 : ℕ) : ℝ) - (k : ℝ) / ((m' + 1 : ℕ) : ℝ))⁻¹ *
            (τ - (k : ℝ) / ((m' + 1 : ℕ) : ℝ)) =
          (((m' + 1 : ℕ) : ℝ) * τ - (k : ℝ)) / ((j : ℝ) - (k : ℝ)) := by
        field_simp [hm0, hjk_ne]
      rw [hEq, abs_div]
    have hprod_eval :
        |(Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes (m' + 1)) j).eval τ| =
          (∏ k ∈ Finset.univ.erase j, |((m' + 1 : ℕ) : ℝ) * τ - (k : ℝ)|) /
            ((j.val.factorial : ℝ) * ((m' + 1 - j.val).factorial : ℝ)) := by
      rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod,
        Finset.prod_congr rfl hbasis_term, Finset.prod_div_distrib,
        prod_erase_nat_abs_sub_eq_factorial j]
    rw [hprod_eval, Nat.cast_choose ℝ (Nat.le_of_lt_succ j.isLt)]
    have hu_mem : ((m' + 1 : ℕ) : ℝ) * τ ∈ Set.Icc (0 : ℝ) (m' + 1 : ℕ) :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hτ.1, mul_le_of_le_one_right (Nat.cast_nonneg _) hτ.2⟩
    have hden_pos : (0 : ℝ) < (j.val.factorial : ℝ) * ((m' + 1 - j.val).factorial : ℝ) := by
      positivity
    exact div_le_div_of_nonneg_right (prod_erase_abs_sub_le_factorial j hu_mem) hden_pos.le

/-- **Uniform-grid Lebesgue sum bound on `[0, 1]`**:
`Lagrange.lebesgueSum (Quadrature.equidistantUnitNodes m) τ ≤ 2 ^ m` for every `τ ∈ [0, 1]`. -/
theorem lebesgueSum_equidistantUnitNodes_le (m : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    lebesgueSum (Quadrature.equidistantUnitNodes m) τ ≤ (2 : ℝ) ^ m := by
  rw [lebesgueSum_apply]
  calc ∑ j : Fin (m + 1),
        |(Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes m) j).eval τ|
      ≤ ∑ j : Fin (m + 1), (m.choose j.val : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ abs_eval_basis_equidistantUnitNodes_le m j hτ
    _ = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) :=
        (Fin.sum_univ_eq_sum_range (fun j ↦ (m.choose j : ℝ)) (m + 1))
    _ = (2 : ℝ) ^ m := by exact_mod_cast Nat.sum_range_choose m

/-- The Lebesgue constant of `(m + 1)` equidistant nodes on `[0, 1]` is at most `2 ^ m`. -/
theorem lebesgueConstant_equidistantUnitNodes_le (m : ℕ) :
    lebesgueConstant 0 1 (Quadrature.equidistantUnitNodes m) ≤ (2 : ℝ) ^ m :=
  lebesgueConstant_le_of_lebesgueSum_le (by positivity) fun _ hτ ↦
    lebesgueSum_equidistantUnitNodes_le m hτ

/-- Affine uniform-grid Lebesgue sum bound on `[t₀, t₀ + dt]` (`0 < dt`). -/
theorem lebesgueSum_affine_equidistantUnitNodes_le (m : ℕ) {t₀ dt : ℝ} (hdt : 0 < dt)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ (t₀ + dt)) :
    lebesgueSum (fun j ↦ t₀ + dt * Quadrature.equidistantUnitNodes m j) t ≤ (2 : ℝ) ^ m := by
  rw [lebesgueSum_affine_eval _ hdt.ne' t]
  have hunit : (t - t₀) / dt ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hdt.le, (div_le_one hdt).mpr (by linarith [ht.2])⟩
  exact lebesgueSum_equidistantUnitNodes_le m hunit

/-- Uniform-grid Lebesgue sum bound on `[a, b]` (`a < b`) for `1 ≤ m`:
`Lagrange.lebesgueSum (fun j ↦ a + j * ((b - a) / m)) t ≤ 2 ^ m` for every `t ∈ [a, b]`. -/
theorem lebesgueSum_uniformGrid_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    lebesgueSum (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) t ≤ (2 : ℝ) ^ m := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hEq : (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) =
      fun j : Fin (m + 1) ↦ a + (b - a) * Quadrature.equidistantUnitNodes m j := by
    ext j
    simp only [Quadrature.equidistantUnitNodes_apply, hm0, ↓reduceIte]
    ring
  rw [hEq]
  exact lebesgueSum_affine_equidistantUnitNodes_le m (sub_pos.mpr hab)
    ⟨ht.1, by simpa only [add_sub_cancel] using ht.2⟩

/-- Uniform-grid Lebesgue constant bound on `[a, b]` (`a < b`, `1 ≤ m`):
`Lagrange.lebesgueConstant a b (fun j ↦ a + j * ((b - a) / m)) ≤ 2 ^ m`. -/
theorem lebesgueConstant_uniformGrid_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b) :
    lebesgueConstant a b (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) ≤
      (2 : ℝ) ^ m :=
  lebesgueConstant_le_of_lebesgueSum_le (by positivity) fun _ ht ↦
    lebesgueSum_uniformGrid_le hm hab ht

/-- Uniform-norm stability of `Lagrange.nodalProjector` on `C(Set.Icc a b, ℝ)`. -/
theorem norm_nodalProjector_le {a b : ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc a b) (hinj : Function.Injective x) (f : C(Set.Icc a b, ℝ)) :
    ‖nodalProjector a b x hx f‖ ≤ lebesgueConstant a b x * ‖f‖ := by
  rw [← norm_nodalProjector_eq_lebesgueConstant hx hinj]
  exact (nodalProjector a b x hx).le_opNorm f

/-- Uniform-grid `2 ^ m` operator-norm stability of `Lagrange.nodalProjector` on `C(Set.Icc a b, ℝ)`
for `1 ≤ m` and `a < b`. -/
theorem norm_nodalProjector_uniformGrid_le {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (hab : a < b)
    (hx : ∀ j : Fin (m + 1), a + (j : ℝ) * ((b - a) / (m : ℝ)) ∈ Set.Icc a b)
    (f : C(Set.Icc a b, ℝ)) :
    ‖nodalProjector a b (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) hx f‖ ≤
      (2 : ℝ) ^ m * ‖f‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hinj : Function.Injective (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) :=
    fun i j hij ↦ Fin.ext (by
      have h1 : (i : ℝ) * ((b - a) / (m : ℝ)) = (j : ℝ) * ((b - a) / (m : ℝ)) := by linarith
      have h2 : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ (div_pos hba hm_pos).ne' h1
      exact_mod_cast h2)
  exact (norm_nodalProjector_le hx hinj f).trans
    (mul_le_mul_of_nonneg_right (lebesgueConstant_uniformGrid_le hm hab) (norm_nonneg f))

/-- Continuity of `Lagrange.nodalReconstruct ξ v` on `ℝ` in any real normed space `E`. -/
theorem continuous_nodalReconstruct {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E) :
    Continuous (nodalReconstruct ξ v) :=
  (contDiff_nodalReconstruct ξ v 0).continuous

/-- Nodal-supremum stability of `Lagrange.nodalReconstruct` in any real normed space `E`. -/
theorem norm_nodalReconstruct_le_lebesgueSum_mul_sup' {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E)
    (t : ℝ) :
    ‖nodalReconstruct ξ v t‖ ≤
      lebesgueSum ξ t * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) := by
  calc ‖nodalReconstruct ξ v t‖
      ≤ ∑ j : Fin (M + 1), ‖(Lagrange.basis Finset.univ ξ j).eval t • v j‖ := norm_sum_le _ _
    _ = ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) := by
          gcongr with j
          exact Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ j)
    _ = lebesgueSum ξ t * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) := by
          rw [← Finset.sum_mul, lebesgueSum_apply]

/-- Uniform `2 ^ m` nodal-supremum stability of `Lagrange.nodalReconstruct` at
`Quadrature.equidistantUnitNodes m` on `[0, 1]`. -/
theorem norm_nodalReconstruct_equidistantUnitNodes_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Fin (m + 1) → E)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ‖nodalReconstruct (Quadrature.equidistantUnitNodes m) v τ‖ ≤
      (2 : ℝ) ^ m * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) :=
  (norm_nodalReconstruct_le_lebesgueSum_mul_sup' _ v τ).trans
    (mul_le_mul_of_nonneg_right (lebesgueSum_equidistantUnitNodes_le m hτ)
      (le_trans (norm_nonneg (v 0)) (Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ 0))))

/-- Uniform `2 ^ m` nodal-supremum stability of `Lagrange.nodalReconstruct` on a uniform grid
in `[a, b]` (`a < b`, `1 ≤ m`). -/
theorem norm_nodalReconstruct_uniformGrid_le {m : ℕ} (hm : 1 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) (v : Fin (m + 1) → E)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖nodalReconstruct (fun j : Fin (m + 1) ↦ a + (j : ℝ) * ((b - a) / (m : ℝ))) v t‖ ≤
      (2 : ℝ) ^ m * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖v j‖) :=
  (norm_nodalReconstruct_le_lebesgueSum_mul_sup' _ v t).trans
    (mul_le_mul_of_nonneg_right (lebesgueSum_uniformGrid_le hm hab ht)
      (le_trans (norm_nonneg (v 0)) (Finset.le_sup' (fun j ↦ ‖v j‖) (Finset.mem_univ 0))))

/-- Squared `ℓ²`-nodal stability bound for `Lagrange.nodalReconstruct`:
`‖nodalReconstruct ξ v t‖ ^ 2 ≤ lebesgueSum ξ t ^ 2 * ∑ j, ‖v j‖ ^ 2`. -/
theorem norm_nodalReconstruct_sq_le_lebesgueSum_sq_mul_sum {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ξ : Fin (M + 1) → ℝ) (v : Fin (M + 1) → E)
    (t : ℝ) :
    ‖nodalReconstruct ξ v t‖ ^ 2 ≤ lebesgueSum ξ t ^ 2 * ∑ j : Fin (M + 1), ‖v j‖ ^ 2 := by
  have h1 : ‖nodalReconstruct ξ v t‖ ≤
      ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ := by
    calc ‖nodalReconstruct ξ v t‖
        ≤ ∑ j : Fin (M + 1), ‖(Lagrange.basis Finset.univ ξ j).eval t • v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖nodalReconstruct ξ v t‖ ^ 2 ≤
      (∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin (M + 1)))
    (f := fun j ↦ |(Lagrange.basis Finset.univ ξ j).eval t|)
    (g := fun j ↦ |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ ^ 2)
    (r := fun j ↦ |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ by positivity)
    (fun j _ ↦ by rw [show (|(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖) ^ 2 =
      |(Lagrange.basis Finset.univ ξ j).eval t| *
        (|(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ ^ 2) by ring])
  have hterm : ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ ^ 2 ≤
      lebesgueSum ξ t * ∑ j : Fin (M + 1), ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [lebesgueSum_apply]
    exact Finset.single_le_sum (f := fun k ↦ |(Lagrange.basis Finset.univ ξ k).eval t|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  calc ‖nodalReconstruct ξ v t‖ ^ 2
      ≤ lebesgueSum ξ t *
          ∑ j : Fin (M + 1), |(Lagrange.basis Finset.univ ξ j).eval t| * ‖v j‖ ^ 2 :=
        hsq.trans (by simpa only [lebesgueSum_apply] using hcs)
    _ ≤ lebesgueSum ξ t * (lebesgueSum ξ t * ∑ j : Fin (M + 1), ‖v j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hterm (lebesgueSum_nonneg ξ t)
    _ = lebesgueSum ξ t ^ 2 * ∑ j : Fin (M + 1), ‖v j‖ ^ 2 := by ring

end UniformLebesgue

/-! ### 3. Banach-valued $L^\infty$, $L^2([a, b])$, and $L^2$-derivative Lagrange error bounds -/

section ErrorBounds

private lemma sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b)
    (hg : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  set A : ℝ := ∫ t in a..b, f t ^ 2
  set B : ℝ := ∫ t in a..b, f t * g t
  set C : ℝ := ∫ t in a..b, g t ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := fun c ↦ by
    have hnn : 0 ≤ ∫ t in a..b, (c * f t - g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (c * f t - g t) ^ 2) =
        fun t ↦ c ^ 2 * f t ^ 2 - 2 * c * (f t * g t) + g t ^ 2 := funext fun t ↦ by ring
    rw [hexp, intervalIntegral.integral_add ((hf.const_mul (c ^ 2)).sub (hfg.const_mul (2 * c))) hg,
      intervalIntegral.integral_sub (hf.const_mul (c ^ 2)) (hfg.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      have hA_zero : A = 0 := hA0.symm
      rw [hA_zero, mul_zero, zero_sub] at h1
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0]
    norm_num
  · have hdisc := hquad (B / A)
    have hEq : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hEq, sub_nonneg, div_le_iff₀ hApos] at hdisc
    linarith

/-- Pointwise squared Cauchy–Rolle Lagrange interpolation error bound on `[a, b]`. -/
theorem norm_sub_nodalReconstruct_sq_le_pow {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) s‖ ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
      B ^ 2 / ((M + 1).factorial : ℝ) ^ 2 * (b - a) ^ (2 * M + 2) := by
  have h1 := norm_sub_nodalReconstruct_le_pow hab hξ hξ_mem hf hB ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine hsq.trans_eq ?_
  rw [mul_pow, div_pow, ← pow_mul, show (M + 1) * 2 = 2 * M + 2 by ring]

/-- Integrated $L^2([a, b])$ Cauchy–Rolle Lagrange interpolation error bound:
`∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
  B ^ 2 / (M + 1)! ^ 2 * (b - a) ^ (2 * M + 3)`. -/
theorem integral_norm_sub_nodalReconstruct_sq_le {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b B : ℝ} (hab : a < b) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b))
    (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) s‖ ≤ B) :
    ∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
      B ^ 2 / ((M + 1).factorial : ℝ) ^ 2 * (b - a) ^ (2 * M + 3) := by
  set C : ℝ := B ^ 2 / ((M + 1).factorial : ℝ) ^ 2 * (b - a) ^ (2 * M + 2)
  have hint_err : IntervalIntegrable
      (fun t ↦ ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2) volume a b :=
    ((hf.continuousOn.sub (continuous_nodalReconstruct ξ _).continuousOn).norm.pow 2
      ).intervalIntegrable_of_Icc hab.le
  have hmono := intervalIntegral.integral_mono_on hab.le hint_err intervalIntegrable_const
    fun t ht ↦ norm_sub_nodalReconstruct_sq_le_pow hab hξ hξ_mem hf hB ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc ∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2
      ≤ (b - a) * C := hmono
    _ = B ^ 2 / ((M + 1).factorial : ℝ) ^ 2 * (b - a) ^ (2 * M + 3) := by
        simp only [C, pow_succ]; ring

/-- Uniform-grid $L^2([t₀, t₀ + m * h])$ Cauchy–Rolle Lagrange interpolation error bound (`1 ≤ m`,
`0 < h`). -/
theorem integral_norm_sub_nodalReconstruct_uniform_sq_le {m : ℕ} (hm : 1 ≤ m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ h B : ℝ} (hh : 0 < h)
    {f : ℝ → E} (hf : ContDiffOn ℝ (m + 1) f (Set.Icc t₀ (t₀ + m * h)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + m * h),
      ‖iteratedDerivWithin (m + 1) f (Set.Icc t₀ (t₀ + m * h)) s‖ ≤ B) :
    ∫ t in t₀..(t₀ + m * h),
        ‖f t - nodalReconstruct (fun j : Fin (m + 1) ↦ t₀ + (j : ℝ) * h)
          (fun j ↦ f (t₀ + (j : ℝ) * h)) t‖ ^ 2 ≤
      B ^ 2 * ((m : ℝ) ^ (2 * m + 3) / ((m + 1).factorial : ℝ) ^ 2) * h ^ (2 * m + 3) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hab : t₀ < t₀ + (m : ℝ) * h := by linarith [mul_pos hm_pos hh]
  have hinj : Function.Injective (fun j : Fin (m + 1) ↦ t₀ + (j : ℝ) * h) := fun i j hij ↦
    Fin.ext (by
      have h1 : (i : ℝ) * h = (j : ℝ) * h := by linarith
      exact_mod_cast mul_right_cancel₀ hh.ne' h1)
  have hmem : ∀ j : Fin (m + 1), t₀ + (j : ℝ) * h ∈ Set.Icc t₀ (t₀ + (m : ℝ) * h) := fun j ↦
    ⟨by nlinarith [show (0 : ℝ) ≤ (j.val : ℝ) from Nat.cast_nonneg j.val],
     by nlinarith [show (j.val : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)]⟩
  have hbase := integral_norm_sub_nodalReconstruct_sq_le hab hinj hmem hf hB
  refine hbase.trans_eq ?_
  rw [add_sub_cancel_left, mul_pow]
  ring

/-- Polynomial reproduction of Taylor polynomials by `Lagrange.nodalReconstruct` at injective
nodes `ξ : Fin (M + 1) → ℝ`. -/
theorem nodalReconstruct_taylorWithinEval {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ)
    (f : ℝ → E) (S : Set ℝ) (s₀ t : ℝ) :
    nodalReconstruct ξ (fun j ↦ taylorWithinEval f M S s₀ (ξ j)) t =
      taylorWithinEval f M S s₀ t := by
  simp_rw [taylor_within_apply, nodalReconstruct_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  let pk : ℝ[X] := Polynomial.C ((k.factorial : ℝ)⁻¹) * (Polynomial.X - Polynomial.C s₀) ^ k
  have hpk_deg : pk.natDegree ≤ M := (Polynomial.natDegree_C_mul_le _ _).trans (by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpk_eval : ∀ x : ℝ, pk.eval x = (k.factorial : ℝ)⁻¹ * (x - s₀) ^ k := fun x ↦ by simp [pk]
  have hrecon := nodalReconstruct_eval_poly hξ hpk_deg t
  simp_rw [nodalReconstruct_apply, hpk_eval, smul_eq_mul] at hrecon
  calc ∑ j : Fin (M + 1), ((Lagrange.basis Finset.univ ξ j).eval t *
          ((k.factorial : ℝ)⁻¹ * (ξ j - s₀) ^ k)) • iteratedDerivWithin k f S s₀
      = (∑ j : Fin (M + 1), (Lagrange.basis Finset.univ ξ j).eval t *
          ((k.factorial : ℝ)⁻¹ * (ξ j - s₀) ^ k)) • iteratedDerivWithin k f S s₀ := by
        rw [Finset.sum_smul]
    _ = ((k.factorial : ℝ)⁻¹ * (t - s₀) ^ k) • iteratedDerivWithin k f S s₀ := by rw [hrecon]

/-- **Taylor integral-remainder $L^2$-derivative bound**: for `a < b` and `f ∈ C^{M+1}([a, b]; E)`
in a real Banach space `E`, the squared Taylor remainder at `s ∈ [a, b]` satisfies
`‖f s - taylorWithinEval f M (Set.Icc a b) a s‖ ^ 2 ≤
  (b - a) ^ (2 * M + 1) / ((2 * M + 1) * (M !) ^ 2) *
    ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2`. -/
theorem norm_sub_taylorWithinEval_sq_le_integral_sq {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ‖f s - taylorWithinEval f M (Set.Icc a b) a s‖ ^ 2 ≤
      (b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2) *
        ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
  have hf_deriv_cont : ContinuousOn (fun u ↦ ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖)
      (Set.Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).norm
  have hf_sq_int : IntervalIntegrable
      (fun u ↦ ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2) volume a b :=
    (hf_deriv_cont.pow 2).intervalIntegrable_of_Icc hab.le
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · rw [taylorWithinEval_self, sub_self, norm_zero, zero_pow two_ne_zero]
    have hint_nn : 0 ≤ ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    positivity
  · have hsub : Set.Icc a s ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hs.2
    have hu_as : Set.uIcc a s = Set.Icc a s := Set.uIcc_of_le has.le
    have hf_as : ContDiffOn ℝ (M + 1 : ℕ) f (Set.uIcc a s) := by
      rw [hu_as]; exact hf.mono hsub
    have hderiv_sub : ∀ k ≤ M + 1, ∀ u ∈ Set.Icc a s,
        iteratedDerivWithin k f (Set.Icc a s) u = iteratedDerivWithin k f (Set.Icc a b) u :=
      fun k hk u hu ↦ congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc has) (uniqueDiffOn_Icc hab)
          (hf.of_le (by exact_mod_cast hk)) hu)
    have htaylor_eq : taylorWithinEval f M (Set.Icc a b) a s =
        taylorWithinEval f M (Set.uIcc a s) a s := by
      rw [taylor_within_apply, taylor_within_apply, hu_as]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ M + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ M)
      rw [hderiv_sub k hk_le a (Set.left_mem_Icc.mpr has.le)]
    have hrem := taylor_integral_remainder hf_as
    rw [← htaylor_eq] at hrem
    have hcongr_int : ∫ u in a..s,
        ((s - u) ^ M / (M.factorial : ℝ)) • iteratedDerivWithin (M + 1) f (Set.uIcc a s) u =
        ∫ u in a..s,
          ((s - u) ^ M / (M.factorial : ℝ)) • iteratedDerivWithin (M + 1) f (Set.Icc a b) u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [hu_as] at hu ⊢
      rw [hderiv_sub (M + 1) le_rfl u hu]
    rw [hrem, hcongr_int]
    have hnorm_le : ‖∫ u in a..s,
        ((s - u) ^ M / (M.factorial : ℝ)) • iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ≤
        ∫ u in a..s, ((s - u) ^ M / (M.factorial : ℝ)) *
          ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm has.le).trans_eq ?_
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le has.le] at hu
      have hfac_nn : 0 ≤ (s - u) ^ M / (M.factorial : ℝ) :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac_nn]
    have hk_cont : Continuous fun u : ℝ ↦ (s - u) ^ M / (M.factorial : ℝ) := by fun_prop
    have hf_cont_as : ContinuousOn (fun u ↦ ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖)
        (Set.Icc a s) := hf_deriv_cont.mono hsub
    have hcs := sq_intervalIntegral_mul_le has.le
      ((hk_cont.pow 2).intervalIntegrable a s)
      ((hf_cont_as.pow 2).intervalIntegrable_of_Icc has.le)
      ((hk_cont.continuousOn.mul hf_cont_as).intervalIntegrable_of_Icc has.le)
    have hk_int : ∫ u in a..s, ((s - u) ^ M / (M.factorial : ℝ)) ^ 2 =
        (s - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2) := by
      have hpow_rew : (fun u : ℝ ↦ ((s - u) ^ M / (M.factorial : ℝ)) ^ 2) =
          fun u : ℝ ↦ ((M.factorial : ℝ) ^ 2)⁻¹ * (s - u) ^ (2 * M) := funext fun u ↦ by
        rw [div_pow, ← pow_mul, mul_comm M 2, div_eq_inv_mul]
      rw [hpow_rew, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ (2 * M)) s, sub_self,
        integral_pow]
      have hsub_zero : ((s - a) ^ (2 * M + 1) - (0 : ℝ) ^ (2 * M + 1)) / ((2 * M : ℕ) + 1 : ℝ) =
          (s - a) ^ (2 * M + 1) / (2 * M + 1 : ℝ) := by
        rw [zero_pow (Nat.succ_ne_zero _), sub_zero]
        push_cast; ring
      rw [hsub_zero]
      have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      field_simp [hfac_ne]
    have hf_int_le : ∫ u in a..s, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 ≤
        ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl has.le hs.2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hf_sq_int
    have hpow_le : (s - a) ^ (2 * M + 1) ≤ (b - a) ^ (2 * M + 1) :=
      pow_le_pow_left₀ (sub_nonneg.mpr has.le) (sub_le_sub_right hs.2 a) _
    calc ‖∫ u in a..s,
            ((s - u) ^ M / (M.factorial : ℝ)) • iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2
        ≤ (∫ u in a..s, ((s - u) ^ M / (M.factorial : ℝ)) *
            ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ (∫ u in a..s, ((s - u) ^ M / (M.factorial : ℝ)) ^ 2) *
            ∫ u in a..s, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := hcs
      _ = ((s - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
            ∫ u in a..s, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by rw [hk_int]
      _ ≤ ((b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
            ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
          gcongr
          exact intervalIntegral.integral_nonneg has.le fun _ _ ↦ sq_nonneg _

/-- **Pointwise $L^2$-derivative Lagrange interpolation error bound**: for `a < b`, injective nodes
`ξ` in `[a, b]`, and `f ∈ C^{M+1}([a, b]; E)` in a real Banach space `E`,
`‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
  (1 + lebesgueSum ξ t) ^ 2 * (b - a) ^ (2 * M + 1) / ((2 * M + 1) * (M !) ^ 2) *
    ∫ u in a..b, ‖f^{(M+1)}(u)‖ ^ 2`. -/
theorem norm_sub_nodalReconstruct_sq_le_integral_deriv_sq {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
      (1 + lebesgueSum ξ t) ^ 2 *
        ((b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
        ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
  let P : ℝ → E := fun s ↦ taylorWithinEval f M (Set.Icc a b) a s
  let R : ℝ → E := fun s ↦ f s - P s
  set K : ℝ := (b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2) *
    ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2
  have hK_nn : 0 ≤ K := by
    have hint_nn : 0 ≤ ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    positivity
  have hR_le : ∀ s ∈ Set.Icc a b, ‖R s‖ ≤ Real.sqrt K := fun s hs ↦
    Real.le_sqrt_of_sq_le (norm_sub_taylorWithinEval_sq_le_integral_sq hab hf hs)
  have hsplit : f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t =
      R t - nodalReconstruct ξ (fun j ↦ R (ξ j)) t := by
    have hP_rep := nodalReconstruct_taylorWithinEval hξ f (Set.Icc a b) a t
    have hsub : nodalReconstruct ξ (fun j ↦ f (ξ j)) t - nodalReconstruct ξ (fun j ↦ P (ξ j)) t =
        nodalReconstruct ξ (fun j ↦ R (ξ j)) t := by
      simp only [nodalReconstruct_apply, ← Finset.sum_sub_distrib, ← smul_sub, R]
    rw [← hsub, hP_rep]
    simp only [R]; abel
  have hnorm : ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ≤
      (1 + lebesgueSum ξ t) * Real.sqrt K := by
    rw [hsplit]
    have hrec : ‖nodalReconstruct ξ (fun j ↦ R (ξ j)) t‖ ≤ lebesgueSum ξ t * Real.sqrt K := by
      refine (norm_nodalReconstruct_le_lebesgueSum_mul_sup' ξ (fun j ↦ R (ξ j)) t).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (lebesgueSum_nonneg ξ t)
      exact Finset.sup'_le _ _ fun j _ ↦ hR_le (ξ j) (hξ_mem j)
    calc ‖R t - nodalReconstruct ξ (fun j ↦ R (ξ j)) t‖
        ≤ ‖R t‖ + ‖nodalReconstruct ξ (fun j ↦ R (ξ j)) t‖ := norm_sub_le _ _
      _ ≤ Real.sqrt K + lebesgueSum ξ t * Real.sqrt K := add_le_add (hR_le t ht) hrec
      _ = (1 + lebesgueSum ξ t) * Real.sqrt K := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt hK_nn] at hsq
  refine hsq.trans_eq ?_
  simp only [K]; ring

/-- **Nodal domination inequality with $L^2$-derivative remainder**: for `a < b`, injective nodes
`ξ` in `[a, b]`, and `f ∈ C^{M+1}([a, b]; E)`,
`‖f t‖ ^ 2 ≤ 2 * lebesgueSum ξ t ^ 2 * ∑ j, ‖f (ξ j)‖ ^ 2 +
  2 * (1 + lebesgueSum ξ t) ^ 2 * (b - a) ^ (2 * M + 1) / ((2 * M + 1) * (M !) ^ 2) *
    ∫ u in a..b, ‖f^{(M+1)}(u)‖ ^ 2`. -/
theorem norm_sq_le_nodalReconstruct_integral_deriv_sq {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖f t‖ ^ 2 ≤
      2 * lebesgueSum ξ t ^ 2 * ∑ j : Fin (M + 1), ‖f (ξ j)‖ ^ 2 +
        2 * (1 + lebesgueSum ξ t) ^ 2 *
          ((b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
          ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
  set I : E := nodalReconstruct ξ (fun j ↦ f (ξ j)) t
  have htri : ‖f t‖ ≤ ‖I‖ + ‖f t - I‖ := by
    calc ‖f t‖ = ‖I + (f t - I)‖ := by rw [add_sub_cancel]
      _ ≤ ‖I‖ + ‖f t - I‖ := norm_add_le _ _
  have hsq : ‖f t‖ ^ 2 ≤ 2 * ‖I‖ ^ 2 + 2 * ‖f t - I‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖I‖ - ‖f t - I‖)]
  have hI := norm_nodalReconstruct_sq_le_lebesgueSum_sq_mul_sum ξ (fun j ↦ f (ξ j)) t
  have hR := norm_sub_nodalReconstruct_sq_le_integral_deriv_sq hab hξ hξ_mem hf ht
  linarith

/-- **Integrated $L^2([a, b])$ Taylor-Sobolev Lagrange error bound**: if `lebesgueSum ξ t ≤ Λ` on
`[a, b]`, then
`∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
  (1 + Λ) ^ 2 * (b - a) ^ (2 * M + 2) / ((2 * M + 1) * (M !) ^ 2) *
    ∫ u in a..b, ‖f^{(M+1)}(u)‖ ^ 2`. -/
theorem integral_norm_sub_nodalReconstruct_sq_le_integral_deriv_sq {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b Λ : ℝ} (hab : a < b)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc a b)
    (hΛ : ∀ t ∈ Set.Icc a b, lebesgueSum ξ t ≤ Λ)
    {f : ℝ → E} (hf : ContDiffOn ℝ (M + 1) f (Set.Icc a b)) :
    ∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2 ≤
      (1 + Λ) ^ 2 * ((b - a) ^ (2 * M + 2) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
        ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
  set C : ℝ := (1 + Λ) ^ 2 *
    ((b - a) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
    ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2
  have hint_err : IntervalIntegrable
      (fun t ↦ ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2) volume a b :=
    ((hf.continuousOn.sub (continuous_nodalReconstruct ξ _).continuousOn).norm.pow 2
      ).intervalIntegrable_of_Icc hab.le
  have hint_nn : 0 ≤ ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hmono := intervalIntegral.integral_mono_on (g := fun _ ↦ C) hab.le hint_err
    intervalIntegrable_const fun t ht ↦ by
      refine (norm_sub_nodalReconstruct_sq_le_integral_deriv_sq hab hξ hξ_mem hf ht).trans ?_
      dsimp only [C]
      gcongr
      · linarith [lebesgueSum_nonneg ξ t]
      · exact hΛ t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc ∫ t in a..b, ‖f t - nodalReconstruct ξ (fun j ↦ f (ξ j)) t‖ ^ 2
      ≤ (b - a) * C := hmono
    _ = (1 + Λ) ^ 2 * ((b - a) ^ (2 * M + 2) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
          ∫ u in a..b, ‖iteratedDerivWithin (M + 1) f (Set.Icc a b) u‖ ^ 2 := by
        simp only [C, pow_succ]; ring

end ErrorBounds

end Lagrange
