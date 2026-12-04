module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Normed.Module.DualitySet

import PaperLib.Optimization.MetricRegularity.ScaledProduct
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Phelps' Parallel Hyperplane Lemma and the Bishop–Phelps Theorem

This module proves Phelps' parallel hyperplane lemma
(`NormedSpace.norm_sub_le_two_mul_of_slice_subset`), its sharpness on `ℓ^∞₂`
(`NormedSpace.norm_sub_eq_two_mul_pi_fin_two`), and the Bishop–Phelps theorem on norm-density of
support functionals (`NormedSpace.exists_mem_dualitySet_sphere_norm_sub_lt` and
`NormedSpace.sphere_subset_closure_iUnion_dualitySet`) under standard Lean axioms.

Given two unit-norm continuous real-linear functionals `f, g : StrongDual ℝ E` on a real
seminormed space `E` such that the unit-ball slice `{x ∈ Metric.closedBall 0 1 | ε < f x}` is
contained in the open half-space `{x | 0 < g x}` for some `ε > 0`, Phelps' lemma bounds their
operator-norm distance by `‖f - g‖ ≤ 2 * ε`. The factor `2` is sharp on `Fin 2 → ℝ` equipped with
the supremum norm for every `0 < ε < 1`.

Combining Phelps' lemma with Ekeland's variational principle on the intersection of the closed
unit ball with a Bishop–Phelps cone and the geometric Hahn–Banach separation theorem yields the
Bishop–Phelps theorem: in any real Banach space `E`, the union of normalized duality sets
`⋃ x ∈ Metric.sphere (0 : E) 1, TauCeti.dualitySet ℝ x` is norm-dense in the dual unit sphere
`Metric.sphere (0 : StrongDual ℝ E) 1`.

## Main declarations

* `NormedSpace.norm_sub_le_two_mul_of_slice_subset`: Phelps' parallel hyperplane lemma
  `‖f - g‖ ≤ 2 * ε` for unit functionals `f, g` when `{x ∈ closedBall 0 1 | ε < f x} ⊆ {0 < g}`.
* `NormedSpace.norm_sub_eq_two_mul_pi_fin_two`: sharpness witness `‖f - g‖ = 2 * ε` on
  `Fin 2 → ℝ` with the supremum norm for `0 < ε < 1`.
* `NormedSpace.exists_mem_dualitySet_sphere_norm_sub_lt`: quantitative Bishop–Phelps approximation
  by a unit support functional `g ∈ TauCeti.dualitySet ℝ x₀` with `‖x₀‖ = 1`.
* `NormedSpace.sphere_subset_closure_iUnion_dualitySet`: density of norm-attaining unit
  functionals `⋃ x ∈ Metric.sphere (0 : E) 1, TauCeti.dualitySet ℝ x` in the dual unit sphere.
-/

public section

open Filter Set
open scoped Topology

namespace NormedSpace

/-! ### Phelps' parallel hyperplane lemma and sharpness -/

private lemma exists_mem_closedBall_lt_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ‖f‖) :
    ∃ y ∈ Metric.closedBall (0 : E) 1, r < f y := by
  have hex : ∃ w : E, r * ‖w‖ < ‖f w‖ := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hr (ContinuousLinearMap.opNorm_le_bound f hr₀ hall)
  obtain ⟨w, hw⟩ := hex
  have hw_pos : 0 < ‖w‖ := by
    by_contra hle
    have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
    have hfw0 : ‖f w‖ ≤ 0 := by
      calc
        ‖f w‖ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
        _ = 0 := by rw [hw0, mul_zero]
    rw [hw0, mul_zero] at hw
    linarith
  let u : E := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hfu_gt : r < |f u| := by
    have h1 : ‖w‖ * r < ‖f w‖ := by linarith
    have h2 : r < ‖w‖⁻¹ * ‖f w‖ := by
      rw [← inv_mul_cancel_left₀ hw_pos.ne' r]
      exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hw_pos)
    simpa [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), Real.norm_eq_abs] using h2
  rcases lt_abs.mp hfu_gt with hpos | hneg
  · exact ⟨u, by simp [Metric.mem_closedBall, hu_norm], hpos⟩
  · refine ⟨-u, ?_, by simpa using hneg⟩
    simp [Metric.mem_closedBall, hu_norm]

private lemma exists_smul_eq_sub_of_ker_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g k : StrongDual ℝ E} (hg : g ≠ 0)
    (hker : ∀ x : E, g x = 0 → k x = 0) :
    ∃ t : ℝ, k = t • g := by
  have hz : ∃ z : E, g z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (ContinuousLinearMap.ext hall)
  obtain ⟨z, hgz⟩ := hz
  refine ⟨k z / g z, ContinuousLinearMap.ext fun x ↦ ?_⟩
  let w : E := x - (g x / g z) • z
  have hgw : g w = 0 := by
    simp [w, div_mul_cancel₀ _ hgz]
  have hkw : k w = 0 := hker w hgw
  simp only [w, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hkw
  simp only [smul_apply, smul_eq_mul]
  calc
    k x = (g x / g z) * k z := hkw
    _ = (k z / g z) * g x := by ring

/-- **Phelps' parallel hyperplane lemma**: if `f` and `g` lie on the unit sphere of
`StrongDual ℝ E`, `0 < ε`, and every vector `x` in the closed unit ball satisfying `ε < f x`
also satisfies `0 < g x`, then `‖f - g‖ ≤ 2 * ε`. -/
theorem norm_sub_le_two_mul_of_slice_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : StrongDual ℝ E}
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ E) 1)
    (hg : g ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {ε : ℝ} (hε : 0 < ε)
    (hsub : {x ∈ Metric.closedBall (0 : E) 1 | ε < f x} ⊆ {x : E | 0 < g x}) :
    ‖f - g‖ ≤ 2 * ε := by
  have hf_norm : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp hg
  rcases le_or_gt 1 ε with hε1 | hε1
  · calc
      ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
      _ = 2 := by rw [hf_norm, hg_norm]; norm_num
      _ ≤ 2 * ε := by linarith
  · have hker_bound : ∀ x : E, g x = 0 → ‖x‖ ≤ 1 → |f x| ≤ ε := by
      intro x hgx hx1
      refine abs_le.mpr ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hmem : -x ∈ {y ∈ Metric.closedBall (0 : E) 1 | ε < f y} := by
          refine ⟨?_, by simp; linarith⟩
          simp [Metric.mem_closedBall, hx1]
        have hgneg : 0 < g (-x) := hsub hmem
        simp [hgx] at hgneg
      · by_contra hlt
        push Not at hlt
        have hmem : x ∈ {y ∈ Metric.closedBall (0 : E) 1 | ε < f y} :=
          ⟨by simp [Metric.mem_closedBall, hx1], hlt⟩
        have hgpos : 0 < g x := hsub hmem
        linarith
    let K : Submodule ℝ E := LinearMap.ker (g : E →ₗ[ℝ] ℝ)
    let fKer : StrongDual ℝ K := f.comp K.subtypeL
    have hfKer_norm : ‖fKer‖ ≤ ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v ↦ ?_
      rcases eq_or_lt_of_le (norm_nonneg (v : E)) with hv0 | hv_pos
      · have hv0' : ‖v‖ = 0 := hv0.symm
        have hfv0 : ‖fKer v‖ ≤ 0 := by
          calc
            ‖fKer v‖ ≤ ‖fKer‖ * ‖v‖ := fKer.le_opNorm v
            _ = 0 := by rw [hv0', mul_zero]
        have hfv_eq : ‖fKer v‖ = 0 := le_antisymm hfv0 (norm_nonneg _)
        rw [hfv_eq, hv0', mul_zero]
      · have hunit : ‖‖(v : E)‖⁻¹ • (v : E)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne']
        have hgunit : g (‖(v : E)‖⁻¹ • (v : E)) = 0 := by
          have hv2 : g (v : E) = 0 := LinearMap.mem_ker.mp v.2
          rw [map_smul, smul_eq_mul, hv2, mul_zero]
        have habs := hker_bound (‖(v : E)‖⁻¹ • (v : E)) hgunit hunit
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos)] at habs
        have hmul := mul_le_mul_of_nonneg_left habs hv_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hmul
        simpa [fKer, Real.norm_eq_abs, mul_comm ε] using hmul
    obtain ⟨h, hh_eq, hh_norm_eq⟩ := exists_extension_norm_eq K fKer
    have hh_norm : ‖h‖ ≤ ε := hh_norm_eq ▸ hfKer_norm
    have hg_ne : g ≠ 0 := by
      intro hg0
      rw [hg0, norm_zero] at hg_norm
      exact zero_ne_one hg_norm
    obtain ⟨t, ht_eq⟩ := exists_smul_eq_sub_of_ker_subset (k := f - h) hg_ne fun x hgx ↦ by
      have hmem : x ∈ K := LinearMap.mem_ker.mpr hgx
      have heq := hh_eq ⟨x, hmem⟩
      simpa [fKer, sub_eq_zero] using heq.symm
    have hftg_eq : f - t • g = h := by
      rw [← ht_eq]
      abel
    have hftg_norm : ‖f - t • g‖ ≤ ε := by
      rw [hftg_eq]
      exact hh_norm
    obtain ⟨y, hy_ball, hfy⟩ := exists_mem_closedBall_lt_apply hε.le (by rw [hf_norm]; exact hε1)
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hy_ball
    have hgy : 0 < g y := hsub ⟨hy_ball, hfy⟩
    have hfy_le : f y ≤ ε + t * g y := by
      have h1 : f y = (f - t • g) y + t * g y := by simp
      have h2 : (f - t • g) y ≤ ‖f - t • g‖ * ‖y‖ :=
        (le_abs_self _).trans ((f - t • g).le_opNorm y)
      have h3 : ‖f - t • g‖ * ‖y‖ ≤ ε * 1 :=
        mul_le_mul hftg_norm hy_norm (norm_nonneg y) hε.le
      linarith
    have ht_pos : 0 < t := pos_of_mul_pos_left (a := t) (b := g y) (by linarith) hgy.le
    have htg_norm : ‖t • g‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hg_norm, mul_one]
    have habs_t : |1 - t| ≤ ε := by
      calc
        |1 - t| = |‖f‖ - ‖t • g‖| := by rw [hf_norm, htg_norm]
        _ ≤ ‖f - t • g‖ := abs_norm_sub_norm_le f (t • g)
        _ ≤ ε := hftg_norm
    have ht1_norm : ‖(t - 1) • g‖ ≤ ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, hg_norm, mul_one]
      exact habs_t
    have hsplit : f - g = (f - t • g) + (t - 1) • g := by
      rw [sub_smul, one_smul]
      abel
    calc
      ‖f - g‖ = ‖(f - t • g) + (t - 1) • g‖ := by rw [hsplit]
      _ ≤ ‖f - t • g‖ + ‖(t - 1) • g‖ := norm_add_le _ _
      _ ≤ ε + ε := add_le_add hftg_norm ht1_norm
      _ = 2 * ε := by ring

/-- **Sharpness of Phelps' parallel hyperplane lemma**: on `Fin 2 → ℝ` equipped with the
supremum norm, for every `0 < ε < 1`, there exist unit functionals `f, g` with
`{x ∈ Metric.closedBall 0 1 | ε < f x} ⊆ {x | 0 < g x}` and `‖f - g‖ = 2 * ε`. -/
theorem norm_sub_eq_two_mul_pi_fin_two {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ f g : StrongDual ℝ (Fin 2 → ℝ),
      f ∈ Metric.sphere (0 : StrongDual ℝ (Fin 2 → ℝ)) 1 ∧
      g ∈ Metric.sphere (0 : StrongDual ℝ (Fin 2 → ℝ)) 1 ∧
      ({x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 | ε < f x} ⊆ {x : Fin 2 → ℝ | 0 < g x}) ∧
      ‖f - g‖ = 2 * ε := by
  let p0 : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (0 : Fin 2)
  let p1 : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (1 : Fin 2)
  let f : StrongDual ℝ (Fin 2 → ℝ) := (1 - ε) • p0 + ε • p1
  let g : StrongDual ℝ (Fin 2 → ℝ) := p0
  have hf_apply : ∀ x : Fin 2 → ℝ, f x = (1 - ε) * x 0 + ε * x 1 := fun x ↦ by
    simp [f, p0, p1]
  have hg_apply : ∀ x : Fin 2 → ℝ, g x = x 0 := fun x ↦ by
    simp [g, p0]
  let u : Fin 2 → ℝ := fun _ ↦ 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [hf_apply, Real.norm_eq_abs, one_mul]
      have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
      have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
      calc
        |(1 - ε) * x 0 + ε * x 1| ≤ |(1 - ε) * x 0| + |ε * x 1| := abs_add_le _ _
        _ = (1 - ε) * |x 0| + ε * |x 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hε₁), abs_of_pos hε₀]
        _ ≤ (1 - ε) * ‖x‖ + ε * ‖x‖ := by gcongr
        _ = ‖x‖ := by ring
    · have hfu : f u = 1 := by simp [hf_apply, u]
      have hle := f.le_opNorm u
      rw [hfu, hu_norm, norm_one, mul_one] at hle
      exact hle
  have hg_norm : ‖g‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [hg_apply, one_mul]
      exact norm_le_pi_norm x 0
    · have hgu : g u = 1 := by simp [hg_apply, u]
      have hle := g.le_opNorm u
      rw [hgu, hu_norm, norm_one, mul_one] at hle
      exact hle
  refine ⟨f, g, mem_sphere_zero_iff_norm.mpr hf_norm, mem_sphere_zero_iff_norm.mpr hg_norm, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx_ball, hfx⟩ := hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx_ball
    have hx1 : x 1 ≤ 1 := (le_abs_self (x 1)).trans
      ((by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1 : |x 1| ≤ ‖x‖).trans hx_norm)
    rw [hf_apply] at hfx
    rw [Set.mem_ofPred_eq, hg_apply]
    have hmul1 : ε * x 1 ≤ ε := by nlinarith
    have hmul0 : 0 < (1 - ε) * x 0 := by linarith
    exact pos_of_mul_pos_right hmul0 (by linarith)
  · have hfg_apply : ∀ x : Fin 2 → ℝ, (f - g) x = ε * (x 1 - x 0) := fun x ↦ by
      simp only [sub_apply, hf_apply, hg_apply]
      ring
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [hfg_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hε₀]
      have hx0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0
      have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1
      have hdiff : |x 1 - x 0| ≤ 2 * ‖x‖ := by
        calc
          |x 1 - x 0| ≤ |x 1| + |x 0| := abs_sub _ _
          _ ≤ ‖x‖ + ‖x‖ := add_le_add hx1 hx0
          _ = 2 * ‖x‖ := by ring
      calc
        ε * |x 1 - x 0| ≤ ε * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hdiff hε₀.le
        _ = 2 * ε * ‖x‖ := by ring
    · let w : Fin 2 → ℝ := ![-1, 1]
      have hw_norm : ‖w‖ = 1 := by
        refine le_antisymm ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i
          fin_cases i <;> simp [w]
        · have h1 : (1 : ℝ) = ‖w 1‖ := by simp [w]
          rw [h1]
          exact norm_le_pi_norm w 1
      have hfgw : (f - g) w = 2 * ε := by
        rw [hfg_apply]
        simp [w]
        ring
      have hle := (f - g).le_opNorm w
      rw [hfgw, hw_norm, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one] at hle
      exact hle

/-! ### The Bishop–Phelps theorem -/

private lemma convex_sub_norm_lt_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (x₀ : E) {lam : ℝ} (hlam : 0 < lam) :
    Convex ℝ {x : E | lam * ‖x - x₀‖ < f x - f x₀} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hdiff : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc
      (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : lam * ‖(a • x + b • y) - x₀‖ ≤ a * (lam * ‖x - x₀‖) + b * (lam * ‖y - x₀‖) := by
    calc
      lam * ‖(a • x + b • y) - x₀‖ = lam * ‖a • (x - x₀) + b • (y - x₀)‖ := by rw [hdiff]
      _ ≤ lam * (‖a • (x - x₀)‖ + ‖b • (y - x₀)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hlam.le
      _ = lam * (a * ‖x - x₀‖ + b * ‖y - x₀‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (lam * ‖x - x₀‖) + b * (lam * ‖y - x₀‖) := by ring
  have hstrict : a * (lam * ‖x - x₀‖) + b * (lam * ‖y - x₀‖) <
      a * (f x - f x₀) + b * (f y - f x₀) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have h1 : a * (lam * ‖x - x₀‖) < a * (f x - f x₀) := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * (lam * ‖y - x₀‖) ≤ b * (f y - f x₀) := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have hlin : a * (f x - f x₀) + b * (f y - f x₀) = f (a • x + b • y) - f x₀ := by
    calc
      a * (f x - f x₀) + b * (f y - f x₀)
        = (a * f x + b * f y) - (a + b) * f x₀ := by ring
      _ = f (a • x + b • y) - f x₀ := by
        rw [hab, one_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

private lemma isOpen_sub_norm_lt_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StrongDual ℝ E) (x₀ : E) (lam : ℝ) :
    IsOpen {x : E | lam * ‖x - x₀‖ < f x - f x₀} :=
  isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
    (f.continuous.sub continuous_const)

private lemma exists_dual_norm_one_apply_eq_one_of_separate {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {x₀ : E} (hx₀ : ‖x₀‖ = 1)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam < 1)
    (hdisj : Disjoint {x : E | lam * ‖x - x₀‖ < f x - f x₀} (Metric.closedBall (0 : E) 1)) :
    ∃ g : StrongDual ℝ E, g ∈ Metric.sphere (0 : StrongDual ℝ E) 1 ∧ g x₀ = 1 ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, lam < f x → 0 < g x := by
  let A : Set E := {x : E | lam * ‖x - x₀‖ < f x - f x₀}
  obtain ⟨h, u, hA_lt, hB_ge⟩ := geometric_hahn_banach_open
    (convex_sub_norm_lt_sub f x₀ hlam) (isOpen_sub_norm_lt_sub f x₀ lam)
    (convex_closedBall (0 : E) 1) hdisj
  obtain ⟨v, hv_ball, hfv⟩ := exists_mem_closedBall_lt_apply hlam.le (by rw [hf]; exact hlam1)
  have hv_norm : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv_ball
  have hvA : ∀ t : ℝ, 0 < t → x₀ + t • v ∈ A := by
    intro t ht
    simp only [A, Set.mem_ofPred_eq, add_sub_cancel_left, map_add, map_smul, smul_eq_mul]
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : lam * ‖v‖ ≤ lam := by nlinarith
    have h2 : t * (lam * ‖v‖) < t * f v := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hfv) ht
    linarith
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : E) 1 := by
    simp [Metric.mem_closedBall, hx₀]
  have hu_le : u ≤ h x₀ := hB_ge x₀ hx₀_ball
  have hx₀_le_u : h x₀ ≤ u := by
    have hlim : Tendsto (fun t : ℝ ↦ h (x₀ + t • v)) (𝓝[>] 0) (𝓝 (h x₀)) := by
      have hc : Continuous (fun t : ℝ ↦ h (x₀ + t • v)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (hA_lt (x₀ + t • v) (hvA t ht)).le
  have hxu : h x₀ = u := le_antisymm hx₀_le_u hu_le
  have hh_norm_eq : ‖h‖ = -h x₀ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ ?_ fun x ↦ ?_
      · have h0 : u ≤ h 0 := hB_ge 0 (Metric.mem_closedBall_self zero_le_one)
        rw [map_zero, ← hxu] at h0
        linarith
      · rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
        · have hx0' : ‖x‖ = 0 := hx0.symm
          have hfx0 : ‖h x‖ ≤ 0 := by
            calc
              ‖h x‖ ≤ ‖h‖ * ‖x‖ := h.le_opNorm x
              _ = 0 := by rw [hx0', mul_zero]
          have hhx_eq : ‖h x‖ = 0 := le_antisymm hfx0 (norm_nonneg _)
          rw [hhx_eq, hx0', mul_zero]
        · let y : E := ‖x‖⁻¹ • x
          have hy_ball : y ∈ Metric.closedBall (0 : E) 1 := by
            simp [y, Metric.mem_closedBall, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
          have hny_ball : -y ∈ Metric.closedBall (0 : E) 1 := by
            simpa [Metric.mem_closedBall] using hy_ball
          have h1 : h x₀ ≤ h y := hxu ▸ hB_ge y hy_ball
          have h2 : h x₀ ≤ -h y := by
            have := hxu ▸ hB_ge (-y) hny_ball
            simpa using this
          have habs : |h y| ≤ -h x₀ := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)] at habs
          have hmul := mul_le_mul_of_nonneg_left habs hx_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at hmul
          simpa [y, Real.norm_eq_abs, mul_comm (-h x₀)] using hmul
    · have hnx₀ : -x₀ ∈ Metric.closedBall (0 : E) 1 := by
        simp [Metric.mem_closedBall, hx₀]
      have hle := h.le_opNorm (-x₀)
      rw [map_neg, norm_neg, norm_neg, hx₀, mul_one, Real.norm_eq_abs] at hle
      exact (neg_le_abs (h x₀)).trans hle
  have hh_pos : 0 < ‖h‖ := by
    by_contra hle
    have hh0 : ‖h‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg h)
    have hh_eq0 : h = 0 := ContinuousLinearMap.ext fun x ↦ norm_le_zero_iff.mp (by
      calc
        ‖h x‖ ≤ ‖h‖ * ‖x‖ := h.le_opNorm x
        _ = 0 := by rw [hh0, zero_mul])
    have h1 := hA_lt (x₀ + (1 : ℝ) • v) (hvA 1 zero_lt_one)
    rw [← hxu, hh_eq0] at h1
    simp at h1
  let g : StrongDual ℝ E := (-‖h‖⁻¹) • h
  have hgx₀ : g x₀ = 1 := by
    simp only [g, smul_apply, smul_eq_mul]
    have hx₀_eq : h x₀ = -‖h‖ := by linarith
    rw [hx₀_eq]
    field_simp [hh_pos.ne']
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hh_pos),
      inv_mul_cancel₀ hh_pos.ne']
  refine ⟨g, mem_sphere_zero_iff_norm.mpr hg_norm, hgx₀, fun x hx_ball hfx ↦ ?_⟩
  have hxz : x₀ + x ∈ A := by
    simp only [A, Set.mem_ofPred_eq, add_sub_cancel_left, map_add]
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx_ball
    have h1 : lam * ‖x‖ ≤ lam := mul_le_of_le_one_right hlam.le hx_norm
    linarith
  have hhxz : h (x₀ + x) < h x₀ := hxu ▸ hA_lt (x₀ + x) hxz
  rw [map_add] at hhxz
  have hhx_neg : h x < 0 := by linarith
  simp only [g, smul_apply, smul_eq_mul]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr hh_pos)) hhx_neg

/-- **Bishop–Phelps theorem (quantitative sphere approximation)**: in a real Banach space `E`,
every unit-norm continuous linear functional `f` can be approximated arbitrarily closely in operator
norm by a unit-norm functional `g ∈ TauCeti.dualitySet ℝ x₀` attaining its norm at a unit vector
`x₀ ∈ Metric.sphere (0 : E) 1`. -/
theorem exists_mem_dualitySet_sphere_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : StrongDual ℝ E)
    (hf : f ∈ Metric.sphere (0 : StrongDual ℝ E) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ Metric.sphere (0 : E) 1, ∃ g ∈ TauCeti.dualitySet ℝ x₀, ‖f - g‖ < ε := by
  have hf_norm : ‖f‖ = 1 := mem_sphere_zero_iff_norm.mp hf
  let δ : ℝ := min (1 / 4) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1δ_pos : 0 < 1 + δ := by linarith
  let lam : ℝ := δ / (1 + δ)
  have hlam_pos : 0 < lam := div_pos hδ_pos h1δ_pos
  have hlam_lt_one : lam < 1 := (div_lt_one h1δ_pos).mpr (by linarith)
  let S : Set E := {x : E | ‖x‖ ≤ (1 + δ) * f x ∧ ‖x‖ ≤ 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {x : E | ‖x‖ ≤ (1 + δ) * f x} :=
      isClosed_le continuous_norm (continuous_const.mul f.continuous)
    have h2 : IsClosed {x : E | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    exact h1.inter h2
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hinv_lt : 1 / (1 + δ) < ‖f‖ := by
    rw [hf_norm, div_lt_one h1δ_pos]
    linarith
  obtain ⟨x₁, hx₁_ball, hfx₁⟩ := exists_mem_closedBall_lt_apply (by positivity) hinv_lt
  have hx₁_norm : ‖x₁‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx₁_ball
  have hx₁_mem : x₁ ∈ S := by
    refine ⟨?_, hx₁_norm⟩
    have hmul : 1 < (1 + δ) * f x₁ := by
      have := mul_lt_mul_of_pos_left hfx₁ h1δ_pos
      rwa [mul_one_div_cancel h1δ_pos.ne'] at this
    linarith
  let φ : S → ℝ := fun x ↦ -f x
  have hφ_cont : Continuous φ := (f.continuous.comp continuous_subtype_val).neg
  have hφ_bdd : BddBelow (Set.range φ) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx_le : f x ≤ 1 := by
      calc
        f x ≤ ‖f x‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖(x : E)‖ := f.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hf_norm.le x.2.2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    dsimp [φ]
    linarith
  obtain ⟨y₀, hy₀_le, _, hy₀_min⟩ := VariationalAnalysis.exists_ekeland_phelps
    hφ_cont.lowerSemicontinuous hφ_bdd hlam_pos (xBar := ⟨x₁, hx₁_mem⟩)
    (eps := (sInf (Set.range φ) - φ ⟨x₁, hx₁_mem⟩) / (-lam)) (by
      have hdiv : lam * ((sInf (Set.range φ) - φ ⟨x₁, hx₁_mem⟩) / (-lam)) =
          -(sInf (Set.range φ) - φ ⟨x₁, hx₁_mem⟩) := by
        field_simp [hlam_pos.ne']
      linarith)
  let x₀ : E := y₀.1
  have hx₀_cone : ‖x₀‖ ≤ (1 + δ) * f x₀ := y₀.2.1
  have hx₀_le_one : ‖x₀‖ ≤ 1 := y₀.2.2
  have hfx₁_le_x₀ : f x₁ ≤ f x₀ := by
    have hdist_nonneg : 0 ≤ lam * dist (⟨x₁, hx₁_mem⟩ : S) y₀ :=
      mul_nonneg hlam_pos.le dist_nonneg
    dsimp [φ] at hy₀_le
    linarith
  have hfx₀_pos : 0 < f x₀ := lt_trans (by positivity) (lt_of_lt_of_le hfx₁ hfx₁_le_x₀)
  have hx₀_norm_pos : 0 < ‖x₀‖ := by
    by_contra hle
    have h0 : ‖x₀‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg x₀)
    have hfx₀_0 : f x₀ = 0 := norm_le_zero_iff.mp (by
      calc
        ‖f x₀‖ ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
        _ = 0 := by rw [h0, mul_zero])
    linarith
  have hy₀_ineq : ∀ x ∈ S, f x - f x₀ ≤ lam * ‖x - x₀‖ := by
    intro x hxS
    have h := hy₀_min ⟨x, hxS⟩
    dsimp [φ] at h
    have hdist : dist (⟨x, hxS⟩ : S) y₀ = ‖x - x₀‖ := dist_eq_norm x x₀
    rw [hdist] at h
    linarith
  have hx₀_norm : ‖x₀‖ = 1 := by
    refine le_antisymm hx₀_le_one ?_
    by_contra hlt
    push Not at hlt
    let t : ℝ := (1 - ‖x₀‖) / (2 * ‖x₀‖)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
    have h1t_pos : 0 < 1 + t := by linarith
    have htx₀_mem : (1 + t) • x₀ ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg h1t_pos.le, map_smul, smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_left hx₀_cone h1t_pos.le]
      · rw [norm_smul, Real.norm_of_nonneg h1t_pos.le]
        have hmul : t * ‖x₀‖ = (1 - ‖x₀‖) / 2 := by
          dsimp [t]
          field_simp [hx₀_norm_pos.ne']
        nlinarith
    have hstep := hy₀_ineq ((1 + t) • x₀) htx₀_mem
    have hdiff : (1 + t) • x₀ - x₀ = t • x₀ := by
      rw [add_smul, one_smul, add_sub_cancel_left]
    rw [map_smul, smul_eq_mul, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
    have hfx₀_le : f x₀ ≤ lam * ‖x₀‖ := by
      have : t * f x₀ ≤ t * (lam * ‖x₀‖) := by linarith
      exact le_of_mul_le_mul_left this ht_pos
    have hcontr : ‖x₀‖ ≤ δ * ‖x₀‖ := by
      calc
        ‖x₀‖ ≤ (1 + δ) * f x₀ := hx₀_cone
        _ ≤ (1 + δ) * (lam * ‖x₀‖) := mul_le_mul_of_nonneg_left hfx₀_le h1δ_pos.le
        _ = ((1 + δ) * lam) * ‖x₀‖ := by ring
        _ = δ * ‖x₀‖ := by
          dsimp [lam]
          rw [mul_div_cancel₀ _ h1δ_pos.ne']
    nlinarith
  have hdisj : Disjoint {x : E | lam * ‖x - x₀‖ < f x - f x₀} (Metric.closedBall (0 : E) 1) := by
    rw [Set.disjoint_left]
    intro x hxA hx_ball
    simp only [Set.mem_ofPred_eq] at hxA
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx_ball
    by_cases hx_cone : ‖x‖ ≤ (1 + δ) * f x
    · have h := hy₀_ineq x ⟨hx_cone, hx_norm⟩
      linarith
    · push Not at hx_cone
      have hfx_lt : (1 + δ) * f x < (1 + δ) * f x₀ := by
        calc
          (1 + δ) * f x < ‖x‖ := hx_cone
          _ ≤ 1 := hx_norm
          _ = ‖x₀‖ := hx₀_norm.symm
          _ ≤ (1 + δ) * f x₀ := hx₀_cone
      have hfx_lt' : f x < f x₀ := lt_of_mul_lt_mul_left hfx_lt h1δ_pos.le
      have hnonneg : 0 ≤ lam * ‖x - x₀‖ := mul_nonneg hlam_pos.le (norm_nonneg _)
      linarith
  obtain ⟨g, hg_sphere, hgx₀, hslice⟩ :=
    exists_dual_norm_one_apply_eq_one_of_separate hf_norm hx₀_norm hlam_pos hlam_lt_one hdisj
  have hg_dual : g ∈ TauCeti.dualitySet ℝ x₀ := by
    rw [TauCeti.mem_dualitySet_iff]
    exact ⟨by simp [hgx₀, hx₀_norm], by rw [mem_sphere_zero_iff_norm.mp hg_sphere, hx₀_norm]⟩
  have hfg_le : ‖f - g‖ ≤ 2 * lam :=
    norm_sub_le_two_mul_of_slice_subset hf hg_sphere hlam_pos fun x hx ↦ hslice x hx.1 hx.2
  have h2lam_lt : 2 * lam < ε := by
    have hlam_le : lam ≤ δ := div_le_self hδ_pos.le (by linarith)
    have hδ_le : δ ≤ ε / 8 := min_le_right _ _
    linarith
  exact ⟨x₀, mem_sphere_zero_iff_norm.mpr hx₀_norm, g, hg_dual, hfg_le.trans_lt h2lam_lt⟩

/-- **Bishop–Phelps density theorem**: in any real Banach space `E`, the set of unit-norm
support functionals `⋃ x ∈ Metric.sphere (0 : E) 1, TauCeti.dualitySet ℝ x` is dense in the dual
unit sphere `Metric.sphere (0 : StrongDual ℝ E) 1`. -/
theorem sphere_subset_closure_iUnion_dualitySet (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    Metric.sphere (0 : StrongDual ℝ E) 1 ⊆
      closure (⋃ x ∈ Metric.sphere (0 : E) 1, TauCeti.dualitySet ℝ x) := by
  intro f hf
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x₀, hx₀, g, hg, hdist⟩ := exists_mem_dualitySet_sphere_norm_sub_lt f hf hε
  refine ⟨g, Set.mem_iUnion₂.mpr ⟨x₀, hx₀, hg⟩, ?_⟩
  rwa [dist_eq_norm]

end NormedSpace
