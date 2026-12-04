/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceSeeley
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Hestenes `C¹` Reflection Extension on Smooth Bounded Domains

This module develops the two-point Hestenes `C¹` reflection extension operator on smooth bounded
Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 2`) under standard Lean axioms, together with a general
removable-hyperplane differentiability principle used across higher-order reflection extensions:

1. **Removable-hyperplane differentiability** (`hasFDerivAt_of_continuousOn_of_ker_ne_zero`): if
   `f` and `f'` are continuous on an open set `U` and `HasFDerivAt f (f' p) p` holds off a
   hyperplane `{L p = 0}`, then `HasFDerivAt f (f' p) p` holds everywhere on `U`.
2. **Hyperplane reflection and half-space `C¹` extension**: linear normal scaling `reflect0` across
   `{coord0 = 0}`, the two-point reflection `hestenesHalfSpace hn h w = 3 h(R₁ w) - 2 h(R₂ w)` for
   `coord0 hn w < 0`, `C¹` regularity, and `L¹`/`L²`/`W^{1,2}` change-of-variables integral bounds.
3. **Global `C¹` extension on smooth bounded domains**: chartwise flattening via
   `SmoothBoundaryAtlas`, compactly supported global `C¹` extension `hestenesExtend`, exact value
   and gradient reproduction on `closure Ω`, and uniform domain-only `L¹` and `W^{1,2}` bounds
   (`exists_hestenesExtend_bounds`).

## Main definitions

* `PaperLib.PDE.reflect0`: linear reflection across `{coord0 = 0}` scaling coordinate `0` by `-c`.
* `PaperLib.PDE.hestenesHalfSpace`: two-point `C¹` half-space reflection `3 h(R₁ w) - 2 h(R₂ w)`.
* `PaperLib.PDE.hestenesExtend`: global compactly supported `C¹` extension operator on a
  `SmoothBoundaryAtlas`.

## Main results

* `PaperLib.PDE.hasFDerivAt_of_continuousOn_of_ker_ne_zero`: removable hyperplane
  differentiability across `{L p = 0}` on an open set `U`.
* `PaperLib.PDE.reflect0_apply_coord`, `PaperLib.PDE.coord0_reflect0`,
  `PaperLib.PDE.reflect0_eq_self_of_coord0_eq_zero`,
  `PaperLib.PDE.three_smul_reflect0_sub_two_smul`,
  `PaperLib.PDE.integrableOn_comp_reflect0`, `PaperLib.PDE.integral_reflect0_neg_halfSpace`:
  algebraic and measure-theoretic API for `reflect0`.
* `PaperLib.PDE.hestenesHalfSpace_of_nonneg`, `PaperLib.PDE.hestenesHalfSpace_of_neg`,
  `PaperLib.PDE.continuous_hestenesHalfSpace`: evaluation and continuity of `hestenesHalfSpace`.
* `PaperLib.PDE.abs_det_flattenFwd_eq_one`, `PaperLib.PDE.chart_mem_domain_iff_coord0_pos`,
  `PaperLib.PDE.chart_mem_closure_iff_coord0_nonneg`: Jacobian and chart-membership bridges.
* `PaperLib.PDE.hestenesExtend_def`, `PaperLib.PDE.hestenesExtend_eq_on_closure`,
  `PaperLib.PDE.hasCompactSupport_hestenesExtend`, `PaperLib.PDE.contDiff_hestenesExtend`,
  `PaperLib.PDE.gradient_hestenesExtend_eq_on_closure`,
  `PaperLib.PDE.exists_hestenesExtend_bounds`: global `C¹` regularity, exact reproduction on
  `closure Ω`, compact support, and uniform `L¹`/`W^{1,2}` bounds.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. **8**
  (1941), 183–192, DOI `10.1215/s0012-7094-41-00812-8`.
* R. T. Seeley, *Extension of $C^\infty$ functions defined in a half space*, Proc. Amer. Math. Soc.
  **15** (1964), 625–626, DOI `10.1090/s0002-9939-1964-0165392-8`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, Ch. 9, DOI `10.1007/978-0-387-70914-7`.
* M. S. Agranovich, *Sobolev Spaces, Their Generalizations and Elliptic Problems in Smooth and
  Lipschitz Domains*, Springer, 2015, DOI `10.1007/978-3-319-14648-5`.
* G. M. Lieberman, *Mixed boundary value problems for elliptic and parabolic differential equations
  of second order*, J. Math. Anal. Appl. **113** (1986), 422–440,
  DOI `10.1016/0022-247x(86)90314-8`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter Function MeasureTheory Metric Real Set TopologicalSpace Topology
open TauCeti (normalCylinder mem_normalCylinder isOpen_normalCylinder)
open TauCeti.PDE (coord0 coord0_apply flattenFwd flattenInv flattenInv_flattenFwd
  flattenFwd_flattenInv flattenInv_coord_zero contDiff_flattenFwd contDiff_flattenInv
  isChangeOfVariables_flattenFwd isChangeOfVariables_flattenInv SmoothBoundaryAtlas
  IsSmoothBoundedDomain)
open scoped BigOperators ContDiff ENNReal InnerProductSpace

/-! ### Removable-Hyperplane Differentiability -/

section RemovableHyperplane

/-- If `f` and `f'` are continuous on an open set `U` and `HasFDerivAt f (f' p) p` holds everywhere
off the hyperplane `{L p = 0}` (for a functional `L` with `L e₀ = 1`), then `HasFDerivAt f (f' p) p`
extends across `{L p = 0}`. -/
theorem hasFDerivAt_of_continuousOn_of_ker_ne_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] ℝ) (e₀ : E) (hLe₀ : L e₀ = 1)
    {U : Set E} (hU : IsOpen U) {f : E → F} {f' : E → (E →L[ℝ] F)}
    (hf_cont : ContinuousOn f U) (hf'_cont : ContinuousOn f' U)
    (hderiv : ∀ p ∈ U, L p ≠ 0 → HasFDerivAt f (f' p) p) :
    ∀ p ∈ U, HasFDerivAt f (f' p) p := by
  intro p hpU
  by_cases hp0 : L p = 0
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU p hpU
    obtain ⟨r₂, hr₂, hf'_ball⟩ := Metric.continuousAt_iff.mp
      ((hf'_cont p hpU).continuousAt (hU.mem_nhds hpU)) (c / 2) (by positivity)
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    let m : ℝ := max ‖e₀‖ 1
    have : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [Metric.eventually_nhds_iff]
    refine ⟨r / 2, half_pos hr, fun v hv ↦ ?_⟩
    rw [dist_zero_right] at hv
    let q : E := p + v
    have hq_U : q ∈ U := hball_U (ball_subset_ball (min_le_left _ _) (by
      rw [mem_ball, dist_eq_norm, show q - p = v by simp [q]]; linarith))
    let σ : ℝ := if 0 ≤ L q then 1 else -1
    have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
    let dvec : ℝ → E := fun δ ↦ (σ * δ) • e₀
    have hdvec_norm : ∀ δ, 0 < δ → ‖dvec δ‖ ≤ δ * m := fun δ hδ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hδ.le
    have hmv : ∀ δ ∈ Ioo (0 : ℝ) (r / (2 * m)),
        ‖f (q + dvec δ) - f (p + dvec δ) - f' p v‖ ≤ (c / 2) * ‖v‖ := by
      intro δ hδ
      have hδm : δ * m < r / 2 := by
        have h := (lt_div_iff₀ (by positivity : 0 < 2 * m)).mp hδ.2; linarith
      let pδ : E := p + dvec δ
      let qδ : E := q + dvec δ
      have hpδ_ball : pδ ∈ ball p r := by
        rw [mem_ball, dist_eq_norm, show pδ - p = dvec δ by simp [pδ]]
        exact (hdvec_norm δ hδ.1).trans_lt (by linarith)
      have hqδ_ball : qδ ∈ ball p r := by
        rw [mem_ball, dist_eq_norm, show qδ - p = v + dvec δ by simp [qδ, q]; abel]
        exact (norm_add_le v (dvec δ)).trans_lt (by linarith [hdvec_norm δ hδ.1])
      let γ : ℝ → F := fun t ↦ f (pδ + t • v) - f' p (t • v)
      have hz_ball : ∀ t ∈ Icc (0 : ℝ) 1, pδ + t • v ∈ ball p r := fun t ht ↦ by
        have hconv := (convex_ball p r).segment_subset hpδ_ball hqδ_ball
          ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
        have hseg : (1 - t) • pδ + t • qδ = pδ + t • v := by
          rw [show qδ = pδ + v by simp [qδ, pδ, q]; abel]; module
        rwa [hseg] at hconv
      have hz_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, L (pδ + t • v) ≠ 0 := fun t ht ↦ by
        have hL : L (pδ + t • v) = σ * δ + t * L q := by
          have hvq : L v = L q := by
            have := map_add L p v; simp only [hp0, zero_add] at this; exact this.symm
          simp only [pδ, dvec, map_add, map_smul, hp0, zero_add, smul_eq_mul, hLe₀, mul_one, hvq]
        rw [hL]; dsimp only [σ]
        split_ifs with hq_nn
        · linarith [mul_nonneg ht.1 hq_nn, hδ.1]
        · have : L q < 0 := not_le.mp hq_nn
          nlinarith [hδ.1, ht.1]
      have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt γ ((f' (pδ + t • v) - f' p) v) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ pδ + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add pδ
        have h1 := (hderiv _ (hball_U (ball_subset_ball (min_le_left _ _) (hz_ball t ht)))
          (hz_ne0 t ht)).comp_hasDerivAt t hline
        have h2 := (f' p).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id t).smul_const v).congr_deriv (one_smul ℝ v))
        exact (h1.sub h2).hasDerivWithinAt
      have hγ_bd : ∀ t ∈ Ico (0 : ℝ) 1, ‖(f' (pδ + t • v) - f' p) v‖ ≤ (c / 2) * ‖v‖ := by
        intro t ht
        have hf'_dist : dist (f' (pδ + t • v)) (f' p) < c / 2 :=
          hf'_ball (ball_subset_ball (min_le_right _ _) (hz_ball t (Ico_subset_Icc_self ht)))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact hf'_dist.le) (norm_nonneg _))
      have h01 := norm_image_sub_le_of_norm_deriv_le_segment_01' hγ_deriv hγ_bd
      have hq_rw : p + dvec δ + v = q + dvec δ := by dsimp only [q]; abel
      have heq : γ 1 - γ 0 = f (q + dvec δ) - f (p + dvec δ) - f' p v := by
        simp only [γ, pδ, zero_smul, one_smul, add_zero, map_zero, sub_zero, hq_rw]; abel
      rwa [heq] at h01
    have htend : ∀ x ∈ U, Tendsto (fun δ ↦ f (x + dvec δ)) (𝓝[>] 0) (𝓝 (f x)) := fun x hx ↦ by
      have hc_add : Continuous (fun δ : ℝ ↦ x + dvec δ) :=
        continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      have ht0 : Tendsto (fun δ : ℝ ↦ x + dvec δ) (𝓝[>] 0) (𝓝 x) := by
        simpa [dvec] using (hc_add.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact ((hf_cont x hx).continuousAt (hU.mem_nhds hx)).tendsto.comp ht0
    have hle : ‖f q - f p - f' p v‖ ≤ (c / 2) * ‖v‖ :=
      le_of_tendsto (((htend q hq_U).sub (htend p hpU)).sub tendsto_const_nhds).norm
        (mem_of_superset (Ioo_mem_nhdsGT (by positivity)) hmv)
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · exact hderiv p hpU hp0

end RemovableHyperplane

/-! ### Two-Point `C¹` Hestenes Reflection and Global `C¹` Extension (`n ≥ 2`) -/

section HestenesC1Extension

variable {n : ℕ}

/-- Linear reflection across the hyperplane `{coord0 = 0}` scaling coordinate `0` by `-c` and
fixing all remaining coordinates. -/
def reflect0 (hn : 2 ≤ n) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    (1 + c) • (coord0 hn).smulRight (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))

@[simp]
theorem reflect0_apply_coord (hn : 2 ≤ n) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reflect0 hn c w j = if j = ⟨0, by omega⟩ then -c * w j else w j := by
  simp only [reflect0, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_id',
    ContinuousLinearMap.smulRight_apply, Pi.sub_apply, Pi.smul_apply, id_eq, coord0_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hj
  · subst hj; ring
  · ring

@[simp]
theorem coord0_reflect0 (hn : 2 ≤ n) (c : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    coord0 hn (reflect0 hn c w) = -c * coord0 hn w := by
  simp [coord0_apply]

theorem reflect0_eq_self_of_coord0_eq_zero (hn : 2 ≤ n) (c : ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : coord0 hn w = 0) :
    reflect0 hn c w = w := by
  ext j
  rw [reflect0_apply_coord]
  split_ifs with hj
  · subst hj; rw [coord0_apply] at hw; rw [hw, mul_zero]
  · rfl

theorem three_smul_reflect0_sub_two_smul (hn : 2 ≤ n) :
    (3 : ℝ) • reflect0 hn 1 - (2 : ℝ) • reflect0 hn 2 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext w j
  simp only [FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.sub_apply,
    Pi.smul_apply, id_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, reflect0_apply_coord]
  split_ifs <;> ring

private theorem reflect0_comp_inv (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (w : EuclideanSpace ℝ (Fin n)) : reflect0 hn c (reflect0 hn c⁻¹ w) = w := by
  ext j; simp only [reflect0_apply_coord]; split_ifs <;> [field_simp [hc]; rfl]

private theorem opNorm_reflect0_le (hn : 2 ≤ n) {c : ℝ} (hc : 1 ≤ c) :
    ‖reflect0 hn c‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w ↦ ?_
  have hsq : ‖reflect0 hn c w‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [reflect0_apply_coord]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < c), mul_pow,
        Real.norm_eq_abs]
    · nlinarith [sq_nonneg ‖w j‖, show (1 : ℝ) ≤ c ^ 2 by nlinarith]
  nlinarith [norm_nonneg (reflect0 hn c w), mul_nonneg (by linarith : 0 ≤ c) (norm_nonneg w)]

private theorem abs_det_reflect0 (hn : 2 ≤ n) (c : ℝ) : |(reflect0 hn c).det| = |c| := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := reflect0 hn c
  change |LinearMap.det L| = |c|
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b L =
      Matrix.diagonal (fun j : Fin n ↦ if j = ⟨0, by omega⟩ then -c else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      Matrix.diagonal_apply]
    change reflect0 hn c (EuclideanSpace.single j (1 : ℝ)) i = _
    rw [reflect0_apply_coord, PiLp.single_apply]; split_ifs <;> simp_all
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  have hprod : (∏ j : Fin n, if j = (⟨0, by omega⟩ : Fin n) then -c else (1 : ℝ)) = -c := by
    rw [Finset.prod_ite_eq']; simp
  rw [hprod, abs_neg]

private theorem reflect0_image_neg_halfSpace (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    reflect0 hn c '' {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0} =
      {z : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn z} := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    change 0 < coord0 hn (reflect0 hn c w); rw [coord0_reflect0]
    nlinarith [show coord0 hn w < 0 from hw]
  · intro hz; refine ⟨reflect0 hn c⁻¹ z, ?_, reflect0_comp_inv hn hc.ne' z⟩
    change coord0 hn (reflect0 hn c⁻¹ z) < 0; rw [coord0_reflect0]
    nlinarith [inv_pos.mpr hc, show 0 < coord0 hn z from hz]

private theorem reflect0_injOn (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (s : Set (EuclideanSpace ℝ (Fin n))) : InjOn (reflect0 hn c) s := fun x _ y _ hxy ↦ by
  have h := congrArg (reflect0 hn c⁻¹) hxy
  have hinv : ∀ u, reflect0 hn c⁻¹ (reflect0 hn c u) = u := fun u ↦ by
    simpa [inv_inv] using reflect0_comp_inv hn (inv_ne_zero hc.ne') u
  rwa [hinv, hinv] at h

theorem integrableOn_comp_reflect0 (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IntegrableOn F {z : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn z}) :
    IntegrableOn (fun w ↦ F (reflect0 hn c w))
      {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0} := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := {w | coord0 hn w < 0}
  have hs_open : IsOpen s := isOpen_lt (coord0 hn).continuous continuous_const
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    (f := fun w ↦ reflect0 hn c w) (f' := fun _ ↦ reflect0 hn c)
    hs_open.measurableSet (fun _ _ ↦ (reflect0 hn c).hasFDerivAt.hasFDerivWithinAt)
    (reflect0_injOn hn hc s) F
  rw [reflect0_image_neg_halfSpace hn hc] at hiff
  refine IntegrableOn.congr_fun ((hiff.mp hF).const_mul c⁻¹) (fun w _ ↦ ?_) hs_open.measurableSet
  rw [abs_det_reflect0 hn c, abs_of_pos hc, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']

theorem integral_reflect0_neg_halfSpace (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c)
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ w in {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0}, F (reflect0 hn c w) =
      c⁻¹ * ∫ z in {z : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn z}, F z := by
  let s : Set (EuclideanSpace ℝ (Fin n)) := {w | coord0 hn w < 0}
  have hs_open : IsOpen s := isOpen_lt (coord0 hn).continuous continuous_const
  have hchg := integral_image_eq_integral_abs_det_fderiv_smul (f := fun w ↦ reflect0 hn c w)
    (f' := fun _ ↦ reflect0 hn c) volume hs_open.measurableSet
    (fun _ _ ↦ (reflect0 hn c).hasFDerivAt.hasFDerivWithinAt) (reflect0_injOn hn hc s) F
  rw [reflect0_image_neg_halfSpace hn hc] at hchg
  have hsimp : (∫ w in s, |(reflect0 hn c).det| • F (reflect0 hn c w)) =
      c * ∫ w in s, F (reflect0 hn c w) := by
    rw [abs_det_reflect0 hn c, abs_of_pos hc]; simp only [smul_eq_mul, integral_const_mul]
  rw [hsimp] at hchg; rw [hchg, inv_mul_cancel_left₀ hc.ne']

/-- Two-point Hestenes `C¹` reflection extension of a function defined on the upper half-space
`{coord0 ≥ 0}` across `{coord0 = 0}`: `3 h(R₁ w) - 2 h(R₂ w)` for `coord0 w < 0`. -/
def hestenesHalfSpace (hn : 2 ≤ n) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 ≤ coord0 hn w then h w else 3 * h (reflect0 hn 1 w) - 2 * h (reflect0 hn 2 w)

@[simp]
theorem hestenesHalfSpace_of_nonneg (hn : 2 ≤ n) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 ≤ coord0 hn w) :
    hestenesHalfSpace hn h w = h w := by simp only [hestenesHalfSpace, hw, ↓reduceIte]

theorem hestenesHalfSpace_of_neg (hn : 2 ≤ n) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : coord0 hn w < 0) :
    hestenesHalfSpace hn h w = 3 * h (reflect0 hn 1 w) - 2 * h (reflect0 hn 2 w) := by
  simp only [hestenesHalfSpace, not_le.mpr hw, ↓reduceIte]

private def hestenesHalfSpaceDeriv (hn : 2 ≤ n)
    (D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  if 0 ≤ coord0 hn w then D w
  else (3 : ℝ) • (D (reflect0 hn 1 w)).comp (reflect0 hn 1) -
    (2 : ℝ) • (D (reflect0 hn 2 w)).comp (reflect0 hn 2)

private lemma reflect0_maps_nonpos_nonneg (hn : 2 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    MapsTo (reflect0 hn c) {w | coord0 hn w ≤ 0} {w | 0 ≤ coord0 hn w} := fun w hw ↦ by
  change 0 ≤ coord0 hn (reflect0 hn c w); rw [coord0_reflect0]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc) hw

theorem continuous_hestenesHalfSpace (hn : 2 ≤ n) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w}) :
    Continuous (hestenesHalfSpace hn h) := by
  have h1 := hh_cont.comp (reflect0 hn 1).continuous.continuousOn
    (reflect0_maps_nonpos_nonneg hn zero_le_one)
  have h2 := hh_cont.comp (reflect0 hn 2).continuous.continuousOn
    (reflect0_maps_nonpos_nonneg hn (by norm_num))
  refine continuous_if_le continuous_const (coord0 hn).continuous hh_cont
    ((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)) fun w hw ↦ ?_
  rw [reflect0_eq_self_of_coord0_eq_zero hn 1 hw.symm,
    reflect0_eq_self_of_coord0_eq_zero hn 2 hw.symm]; ring

private theorem continuous_hestenesHalfSpaceDeriv (hn : 2 ≤ n)
    {D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hD_cont : ContinuousOn D {w | 0 ≤ coord0 hn w}) :
    Continuous (hestenesHalfSpaceDeriv hn D) := by
  let pre : ℝ → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun c ↦ (ContinuousLinearMap.compL ℝ _ _ ℝ).flip (reflect0 hn c)
  have h1 := (pre 1).continuous.comp_continuousOn
    (hD_cont.comp (reflect0 hn 1).continuous.continuousOn
      (reflect0_maps_nonpos_nonneg hn zero_le_one))
  have h2 := (pre 2).continuous.comp_continuousOn
    (hD_cont.comp (reflect0 hn 2).continuous.continuousOn
      (reflect0_maps_nonpos_nonneg hn (by norm_num)))
  refine continuous_if_le continuous_const (coord0 hn).continuous hD_cont
    ((h1.const_smul (3 : ℝ)).sub (h2.const_smul (2 : ℝ))) fun w hw ↦ ?_
  rw [reflect0_eq_self_of_coord0_eq_zero hn 1 hw.symm,
    reflect0_eq_self_of_coord0_eq_zero hn 2 hw.symm]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h3 := congrArg (fun M ↦ D w (M v)) (three_smul_reflect0_sub_two_smul hn)
  simpa only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    map_sub, map_smul, smul_eq_mul] using h3.symm

private theorem hasFDerivAt_hestenesHalfSpace (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w})
    (hh_diff : ∀ w, 0 < coord0 hn w → HasFDerivAt h (D w) w)
    (hD_cont : ContinuousOn D {w | 0 ≤ coord0 hn w}) :
    ∀ w, HasFDerivAt (hestenesHalfSpace hn h) (hestenesHalfSpaceDeriv hn D w) w := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have he₀ : coord0 hn e₀ = 1 := by simp [coord0_apply, e₀]
  refine fun w ↦ hasFDerivAt_of_continuousOn_of_ker_ne_zero (coord0 hn) e₀ he₀ isOpen_univ
    (continuous_hestenesHalfSpace hn hh_cont).continuousOn
    (continuous_hestenesHalfSpaceDeriv hn hD_cont).continuousOn (fun y _ hy ↦ ?_) w trivial
  rcases lt_or_gt_of_ne hy with hneg | hpos
  · have hev : hestenesHalfSpace hn h =ᶠ[𝓝 y]
        fun z ↦ 3 * h (reflect0 hn 1 z) - 2 * h (reflect0 hn 2 z) := by
      filter_upwards [(isOpen_lt (coord0 hn).continuous continuous_const).mem_nhds hneg] with z hz
      exact hestenesHalfSpace_of_neg hn h hz
    have hd1 := (hh_diff (reflect0 hn 1 y) (by rw [coord0_reflect0]; linarith)).comp y
      (reflect0 hn 1).hasFDerivAt
    have hd2 := (hh_diff (reflect0 hn 2 y) (by rw [coord0_reflect0]; linarith)).comp y
      (reflect0 hn 2).hasFDerivAt
    simp only [hestenesHalfSpaceDeriv, not_le.mpr hneg, ↓reduceIte]
    exact ((hd1.const_mul 3).sub (hd2.const_mul 2)).congr_of_eventuallyEq hev
  · have hev : hestenesHalfSpace hn h =ᶠ[𝓝 y] h := by
      filter_upwards [(isOpen_lt continuous_const (coord0 hn).continuous).mem_nhds hpos] with z hz
      exact hestenesHalfSpace_of_nonneg hn h (le_of_lt hz)
    simp only [hestenesHalfSpaceDeriv, hpos.le, ↓reduceIte]
    exact (hh_diff y hpos).congr_of_eventuallyEq hev

private theorem contDiff_one_hestenesHalfSpace (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w})
    (hh_diff : ∀ w, 0 < coord0 hn w → HasFDerivAt h (D w) w)
    (hD_cont : ContinuousOn D {w | 0 ≤ coord0 hn w}) :
    ContDiff ℝ 1 (hestenesHalfSpace hn h) := by
  have hfd := hasFDerivAt_hestenesHalfSpace hn hh_cont hh_diff hD_cont
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ (hfd w).differentiableAt, ?_⟩
  rw [show fderiv ℝ (hestenesHalfSpace hn h) = hestenesHalfSpaceDeriv hn D from
    funext fun w ↦ (hfd w).fderiv]
  exact continuous_hestenesHalfSpaceDeriv hn hD_cont

private theorem integral_hestenes_bound_of_pointwise (hn : 2 ≤ n)
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (a b : ℝ) (hF : Integrable F)
    (hpos : ∀ w, 0 < coord0 hn w → F w = G w)
    (hneg : ∀ w, coord0 hn w < 0 → F w ≤ a * G (reflect0 hn 1 w) + b * G (reflect0 hn 2 w)) :
    ∫ w, F w ≤ (1 + a + b / 2) * ∫ w in {w | 0 < coord0 hn w}, G w := by
  have hpos_open : IsOpen {w : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn w} :=
    isOpen_lt continuous_const (coord0 hn).continuous
  have hneg_open : IsOpen {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0} :=
    isOpen_lt (coord0 hn).continuous continuous_const
  have hker0 : volume {w : EuclideanSpace ℝ (Fin n) | coord0 hn w = 0} = 0 := by
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (coord0 hn).toLinearMap
    refine Measure.addHaar_submodule volume K fun htop ↦ ?_
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
    have h0 : coord0 hn e0 = 0 := by change e0 ∈ K; rw [htop]; trivial
    rw [coord0_apply] at h0; simp [e0] at h0
  have hsplit : ∫ w, F w =
      (∫ w in {w | 0 < coord0 hn w}, F w) + ∫ w in {w | coord0 hn w < 0}, F w := by
    have hdisj : Disjoint {w : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn w}
        {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0} :=
      disjoint_left.mpr fun w h1 h2 ↦ lt_asymm (show 0 < coord0 hn w from h1) h2
    have hunion : volume (({w : EuclideanSpace ℝ (Fin n) | 0 < coord0 hn w} ∪
        {w : EuclideanSpace ℝ (Fin n) | coord0 hn w < 0})ᶜ) = 0 :=
      measure_mono_null (fun w hw ↦ by
        simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hw
        exact le_antisymm hw.1 hw.2) hker0
    rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hunion),
      setIntegral_union hdisj hneg_open.measurableSet hF.integrableOn hF.integrableOn]
  have hG_pos : IntegrableOn G {w | 0 < coord0 hn w} :=
    hF.integrableOn.congr_fun hpos hpos_open.measurableSet
  have h1 := integrableOn_comp_reflect0 hn zero_lt_one hG_pos
  have h2 := integrableOn_comp_reflect0 hn (by norm_num : (0 : ℝ) < 2) hG_pos
  have hneg_le : ∫ w in {w | coord0 hn w < 0}, F w ≤
      (a + b / 2) * ∫ w in {w | 0 < coord0 hn w}, G w := by
    calc ∫ w in {w | coord0 hn w < 0}, F w
        ≤ ∫ w in {w | coord0 hn w < 0}, (a * G (reflect0 hn 1 w) + b * G (reflect0 hn 2 w)) :=
          setIntegral_mono_on hF.integrableOn ((h1.const_mul a).add (h2.const_mul b))
            hneg_open.measurableSet hneg
      _ = a * (∫ w in {w | coord0 hn w < 0}, G (reflect0 hn 1 w)) +
            b * (∫ w in {w | coord0 hn w < 0}, G (reflect0 hn 2 w)) := by
          rw [integral_add (h1.const_mul a) (h2.const_mul b),
            integral_const_mul, integral_const_mul]
      _ = (a + b / 2) * ∫ z in {z | 0 < coord0 hn z}, G z := by
          rw [integral_reflect0_neg_halfSpace hn zero_lt_one G,
            integral_reflect0_neg_halfSpace hn (by norm_num) G]; ring
  rw [hsplit, setIntegral_congr_fun hpos_open.measurableSet hpos]; linarith

private theorem hasCompactSupport_sq {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (zero_pow two_ne_zero)

private theorem integral_abs_hestenesHalfSpace_le (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w})
    (hh_supp : HasCompactSupport (hestenesHalfSpace hn h)) :
    ∫ w, |hestenesHalfSpace hn h w| ≤ 5 * ∫ w in {w | 0 < coord0 hn w}, |h w| := by
  have hbd := integral_hestenes_bound_of_pointwise hn (F := fun w ↦ |hestenesHalfSpace hn h w|)
    (G := fun w ↦ |h w|) 3 2
    ((continuous_hestenesHalfSpace hn hh_cont).abs.integrable_of_hasCompactSupport hh_supp.abs)
    (fun w hw ↦ by rw [hestenesHalfSpace_of_nonneg hn h (le_of_lt hw)])
    (fun w hw ↦ by
      rw [hestenesHalfSpace_of_neg hn h hw]
      calc |3 * h (reflect0 hn 1 w) - 2 * h (reflect0 hn 2 w)|
          ≤ |3 * h (reflect0 hn 1 w)| + |2 * h (reflect0 hn 2 w)| := abs_sub _ _
        _ = 3 * |h (reflect0 hn 1 w)| + 2 * |h (reflect0 hn 2 w)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  linarith

private theorem integral_sq_hestenesHalfSpace_le (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w})
    (hh_supp : HasCompactSupport (hestenesHalfSpace hn h)) :
    ∫ w, (hestenesHalfSpace hn h w) ^ 2 ≤ 23 * ∫ w in {w | 0 < coord0 hn w}, (h w) ^ 2 := by
  have hbd := integral_hestenes_bound_of_pointwise hn
    (F := fun w ↦ (hestenesHalfSpace hn h w) ^ 2) (G := fun w ↦ (h w) ^ 2) 18 8
    (((continuous_hestenesHalfSpace hn hh_cont).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hh_supp))
    (fun w hw ↦ by rw [hestenesHalfSpace_of_nonneg hn h (le_of_lt hw)])
    (fun w hw ↦ by
      rw [hestenesHalfSpace_of_neg hn h hw]
      nlinarith [sq_nonneg (3 * h (reflect0 hn 1 w) + 2 * h (reflect0 hn 2 w))])
  linarith

private theorem integral_sq_fderiv_hestenesHalfSpace_le (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
    (hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w})
    (hh_diff : ∀ w, 0 < coord0 hn w → HasFDerivAt h (D w) w)
    (hD_cont : ContinuousOn D {w | 0 ≤ coord0 hn w})
    (hD_supp : HasCompactSupport (hestenesHalfSpaceDeriv hn D)) :
    ∫ w, ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2 ≤
      35 * ∫ w in {w | 0 < coord0 hn w}, ‖D w‖ ^ 2 := by
  have hfd := hasFDerivAt_hestenesHalfSpace hn hh_cont hh_diff hD_cont
  rw [show (fun w ↦ ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2) =
      fun w ↦ ‖hestenesHalfSpaceDeriv hn D w‖ ^ 2 from funext fun w ↦ by rw [(hfd w).fderiv]]
  have hbd := integral_hestenes_bound_of_pointwise hn
    (F := fun w ↦ ‖hestenesHalfSpaceDeriv hn D w‖ ^ 2) (G := fun w ↦ ‖D w‖ ^ 2) 18 32
    (((continuous_hestenesHalfSpaceDeriv hn hD_cont).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hD_supp.norm))
    (fun w hw ↦ by simp only [hestenesHalfSpaceDeriv, le_of_lt hw, ↓reduceIte])
    (fun w hw ↦ by
      simp only [hestenesHalfSpaceDeriv, not_le.mpr hw, ↓reduceIte]
      have h1 : ‖(3 : ℝ) • (D (reflect0 hn 1 w)).comp (reflect0 hn 1)‖ ≤
          3 * ‖D (reflect0 hn 1 w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul_of_nonneg_left (opNorm_reflect0_le hn le_rfl) (norm_nonneg _)).trans_eq
            (mul_one _)) (by norm_num)
      have h2 : ‖(2 : ℝ) • (D (reflect0 hn 2 w)).comp (reflect0 hn 2)‖ ≤
          4 * ‖D (reflect0 hn 2 w)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hc := (ContinuousLinearMap.opNorm_comp_le (D (reflect0 hn 2 w)) (reflect0 hn 2)).trans
          (mul_le_mul_of_nonneg_left (opNorm_reflect0_le hn (by norm_num)) (norm_nonneg _))
        linarith
      have hnorm : ‖(3 : ℝ) • (D (reflect0 hn 1 w)).comp (reflect0 hn 1) -
          (2 : ℝ) • (D (reflect0 hn 2 w)).comp (reflect0 hn 2)‖ ≤
          3 * ‖D (reflect0 hn 1 w)‖ + 4 * ‖D (reflect0 hn 2 w)‖ :=
        (norm_sub_le _ _).trans (add_le_add h1 h2)
      nlinarith [norm_nonneg ((3 : ℝ) • (D (reflect0 hn 1 w)).comp (reflect0 hn 1) -
        (2 : ℝ) • (D (reflect0 hn 2 w)).comp (reflect0 hn 2)),
        sq_nonneg (3 * ‖D (reflect0 hn 1 w)‖ - 4 * ‖D (reflect0 hn 2 w)‖)])
  linarith

theorem abs_det_flattenFwd_eq_one (hn : 2 ≤ n)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
    {g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg_cs : HasCompactSupport g) (w : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (flattenFwd hn e g) w).det| = 1 := by
  let L1 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (flattenFwd hn e g) w
  let L2 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fderiv ℝ (flattenInv hn e g) (flattenFwd hn e g w)
  change |LinearMap.det L1| = 1
  obtain ⟨_, hcov1⟩ := isChangeOfVariables_flattenFwd hn e hg hg_cs 1
  obtain ⟨_, hcov2⟩ := isChangeOfVariables_flattenInv hn e hg hg_cs 1
  have h1 := (hcov1 ⊤ ⊤ (mapsTo_univ _ _)).le_abs_det w (mem_univ w)
  have h2 := (hcov2 ⊤ ⊤ (mapsTo_univ _ _)).le_abs_det (flattenFwd hn e g w) (mem_univ _)
  have hcomp : (fderiv ℝ (flattenInv hn e g) (flattenFwd hn e g w)).comp
      (fderiv ℝ (flattenFwd hn e g) w) = ContinuousLinearMap.id ℝ _ := by
    have hd := ((contDiff_flattenInv hn e hg hg_cs).differentiable (by simp) _).hasFDerivAt.comp w
      ((contDiff_flattenFwd hn e hg hg_cs).differentiable (by simp) w).hasFDerivAt
    rw [show flattenInv hn e g ∘ flattenFwd hn e g = id from
      funext (flattenInv_flattenFwd hn e g)] at hd
    exact hd.unique (hasFDerivAt_id w)
  have hdet : |LinearMap.det L2| * |LinearMap.det L1| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp,
      show L2.comp L1 = LinearMap.id from LinearMap.ext fun v ↦ congrArg (fun L ↦ L v) hcomp,
      LinearMap.det_id, abs_one]
  nlinarith

theorem chart_mem_domain_iff_coord0_pos (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    (i : Fin A.numCharts) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)) :
    x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      0 < coord0 hn (flattenInv hn (A.coord i) (A.graph i) x) := by
  rcases hx with ⟨z, hz, rfl⟩
  rw [A.mem_domain_iff i z hz, coord0_apply, flattenInv_coord_zero, (A.coord i).apply_symm_apply z]
  constructor <;> intro h <;> linarith

theorem chart_mem_closure_iff_coord0_nonneg (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    (i : Fin A.numCharts) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)) :
    x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ↔
      0 ≤ coord0 hn (flattenInv hn (A.coord i) (A.graph i) x) := by
  have hU_open : IsOpen ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) :=
    (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))
  constructor
  · intro hx_cl; by_contra hlt; push Not at hlt
    have hcont : Continuous (fun y ↦ coord0 hn (flattenInv hn (A.coord i) (A.graph i) y)) :=
      (coord0 hn).continuous.comp (contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i)
        (A.graph_compactSupport i)).continuous
    obtain ⟨y, hyV, hyΩ⟩ := mem_closure_iff.mp hx_cl _
      (hU_open.inter (isOpen_lt hcont continuous_const)) ⟨hx, hlt⟩
    linarith [(chart_mem_domain_iff_coord0_pos hn A i hyV.1).mp hyΩ,
      show coord0 hn (flattenInv hn (A.coord i) (A.graph i) y) < 0 from hyV.2]
  · intro hnn; rcases eq_or_lt_of_le hnn with h0 | hpos
    · rcases hx with ⟨z, hz, rfl⟩
      rw [mem_closure_iff_seq_limit]
      have hz_mem := mem_normalCylinder.mp hz
      have hδ_pos : 0 < A.a i - |(WithLp.ofLp z).1| :=
        sub_pos.mpr (abs_lt.mpr ⟨hz_mem.1, hz_mem.2.1⟩)
      let δseq : ℕ → ℝ := fun k ↦ (A.a i - |(WithLp.ofLp z).1|) / (2 * ((k : ℝ) + 1))
      refine ⟨fun k ↦ (A.coord i).symm (WithLp.toLp 2 ((WithLp.ofLp z).1 + δseq k,
          (WithLp.ofLp z).2)), fun k ↦ ?_, ?_⟩
      · have hε_pos : 0 < δseq k := div_pos hδ_pos (by positivity)
        have hε_lt : δseq k < A.a i - |(WithLp.ofLp z).1| := by
          dsimp only [δseq]; rw [div_lt_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hsum : |(WithLp.ofLp z).1 + δseq k| < A.a i :=
          (abs_add_le _ _).trans_lt (by rw [abs_of_pos hε_pos]; linarith)
        have hzε : WithLp.toLp 2 ((WithLp.ofLp z).1 + δseq k, (WithLp.ofLp z).2) ∈
            normalCylinder (A.a i) (A.b i) := by
          rw [mem_normalCylinder]; exact ⟨(abs_lt.mp hsum).1, (abs_lt.mp hsum).2, hz_mem.2.2⟩
        rw [A.mem_domain_iff i _ hzε]
        rw [coord0_apply, flattenInv_coord_zero, (A.coord i).apply_symm_apply] at h0
        change A.graph i (WithLp.ofLp z).2 < (WithLp.ofLp z).1 + δseq k; linarith
      · have h1 : Tendsto δseq atTop (𝓝 0) := by
          have hmul := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
            ((A.a i - |(WithLp.ofLp z).1|) / 2)
          rw [mul_zero] at hmul
          exact hmul.congr fun k ↦ by
            have hk : (k : ℝ) + 1 ≠ 0 := by positivity
            dsimp only [δseq]; field_simp [hk]
        have hpair : Tendsto (fun k ↦ ((WithLp.ofLp z).1 + δseq k, (WithLp.ofLp z).2))
            atTop (𝓝 (WithLp.ofLp z)) := by
          simpa only [add_zero, Prod.mk.eta] using
            (tendsto_const_nhds.add h1).prodMk_nhds tendsto_const_nhds
        exact (A.coord i).symm.continuous.continuousAt.tendsto.comp
          (by simpa only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply,
            WithLp.toLp_ofLp] using ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
              (EuclideanSpace ℝ (Fin (n - 1)))).symm.continuous.continuousAt.tendsto).comp hpair)
    · exact subset_closure ((chart_mem_domain_iff_coord0_pos hn A i hx).mpr hpos)

/-- Global Hestenes `C¹` extension operator on a smooth bounded domain `Ω` with atlas `A`.
Multiplying each reflected chart term by `A.χ i` guarantees exact agreement with `f` on
`closure Ω` even for non-convex domains. -/
def hestenesExtend (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A.ζ₀ x * f x + ∑ i : Fin A.numCharts,
    A.χ i x * hestenesHalfSpace hn
      (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
        f (flattenFwd hn (A.coord i) (A.graph i) w))
      (flattenInv hn (A.coord i) (A.graph i) x)

theorem hestenesExtend_def (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hestenesExtend hn A f x = A.ζ₀ x * f x + ∑ i : Fin A.numCharts,
      A.χ i x * hestenesHalfSpace hn
        (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
          f (flattenFwd hn (A.coord i) (A.graph i) w))
        (flattenInv hn (A.coord i) (A.graph i) x) := by rw [hestenesExtend]

theorem hestenesExtend_eq_on_closure (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    hestenesExtend hn A f x = f x := by
  have hterm : ∀ i : Fin A.numCharts,
      A.χ i x * hestenesHalfSpace hn
        (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
          f (flattenFwd hn (A.coord i) (A.graph i) w))
        (flattenInv hn (A.coord i) (A.graph i) x) = A.ζ i x * f x := fun i ↦ by
    by_cases hxχ : x ∈ tsupport (A.χ i)
    · rw [hestenesHalfSpace_of_nonneg hn _ ((chart_mem_closure_iff_coord0_nonneg hn A i
        (A.χ_tsupport i hxχ)).mp hx), flattenFwd_flattenInv]
      by_cases hxζ : x ∈ tsupport (A.ζ i)
      · rw [A.χ_eq_one i x hxζ, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxζ, zero_mul, mul_zero]
    · have hχ0 : A.χ i x = 0 := image_eq_zero_of_notMem_tsupport hxχ
      have hζ0 : A.ζ i x = 0 := by
        by_contra hne; linarith [A.χ_eq_one i x (subset_tsupport _ hne)]
      rw [hχ0, hζ0, zero_mul, zero_mul]
  unfold hestenesExtend
  simp_rw [hterm, ← Finset.sum_mul, ← add_mul, A.sum_eq_one x hx, one_mul]

theorem hasCompactSupport_hestenesExtend (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasCompactSupport (hestenesExtend hn A f) := by
  unfold hestenesExtend
  refine A.ζ₀_compactSupport.mul_right.add ?_
  have hsum : (fun x ↦ ∑ i : Fin A.numCharts, A.χ i x * hestenesHalfSpace hn
      (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
        f (flattenFwd hn (A.coord i) (A.graph i) w))
      (flattenInv hn (A.coord i) (A.graph i) x)) = ∑ i : Fin A.numCharts, fun x ↦
      A.χ i x * hestenesHalfSpace hn
        (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
          f (flattenFwd hn (A.coord i) (A.graph i) w))
        (flattenInv hn (A.coord i) (A.graph i) x) := funext fun x ↦ by simp
  rw [hsum]; exact HasCompactSupport.finset_sum fun i _ ↦ (A.χ_compactSupport i).mul_right

private lemma zero_and_fderiv_zero_of_notMem_tsupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {x : E} (hx : x ∉ tsupport φ) :
    φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact ⟨image_eq_zero_of_notMem_tsupport hx, by rw [hev.fderiv_eq]; simp⟩

private theorem contDiff_interior_mul (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ContDiff ℝ 1 (fun x ↦ A.ζ₀ x * f x) := by
  let D0 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x ↦
    f x • fderiv ℝ A.ζ₀ x + A.ζ₀ x • InnerProductSpace.toDual ℝ _ (gradient f x)
  have hfd0 : ∀ x, HasFDerivAt (fun y ↦ A.ζ₀ y * f y) (D0 x) x := fun x ↦ by
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x)) x :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hf_diff x hxΩ).differentiableAt (Ω.isOpen.mem_nhds hxΩ)).hasGradientAt
      exact ((A.ζ₀_contDiff.differentiable (by simp) x).hasFDerivAt.mul hf_at).congr_fderiv
        (by dsimp only [D0]; rw [add_comm])
    · have hxC : x ∉ tsupport A.ζ₀ := fun hmem ↦ hxΩ (A.ζ₀_tsupport hmem)
      have hev : (fun y ↦ A.ζ₀ y * f y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport A.ζ₀).isOpen_compl.mem_nhds hxC] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      have h0 := zero_and_fderiv_zero_of_notMem_tsupport hxC
      rw [show D0 x = 0 by dsimp only [D0]; rw [h0.1, h0.2, smul_zero, zero_smul, add_zero]]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hfd0 x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y ↦ A.ζ₀ y * f y) = D0 from funext fun x ↦ (hfd0 x).fderiv,
    continuous_iff_continuousAt]
  intro x
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · exact ((hf_cont.mono subset_closure).continuousAt (Ω.isOpen.mem_nhds hxΩ) |>.smul
      (A.ζ₀_contDiff.continuous_fderiv (by simp)).continuousAt).add
      (A.ζ₀_contDiff.continuous.continuousAt.smul
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
          ((hf_grad.mono subset_closure).continuousAt (Ω.isOpen.mem_nhds hxΩ))))
  · have hxC : x ∉ tsupport A.ζ₀ := fun hmem ↦ hxΩ (A.ζ₀_tsupport hmem)
    have hev : D0 =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport A.ζ₀).isOpen_compl.mem_nhds hxC] with y hy
      have h0 := zero_and_fderiv_zero_of_notMem_tsupport hy
      dsimp only [D0]; rw [h0.1, h0.2, smul_zero, zero_smul, add_zero]
    exact continuousAt_const.congr hev.symm

private theorem chart_halfSpace_hyps (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (i : Fin A.numCharts) :
    let Φ := flattenFwd hn (A.coord i) (A.graph i)
    let h := fun w ↦ A.ζ i (Φ w) * f (Φ w)
    let D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun w ↦
      (f (Φ w) • fderiv ℝ (A.ζ i) (Φ w) +
        A.ζ i (Φ w) • InnerProductSpace.toDual ℝ _ (gradient f (Φ w))).comp (fderiv ℝ Φ w)
    ContinuousOn h {w | 0 ≤ coord0 hn w} ∧
      (∀ w, 0 < coord0 hn w → HasFDerivAt h (D w) w) ∧
      ContinuousOn D {w | 0 ≤ coord0 hn w} ∧
      HasCompactSupport (hestenesHalfSpace hn h) ∧
      HasCompactSupport (hestenesHalfSpaceDeriv hn D) := by
  intro Φ h D
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hU_open : IsOpen ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) :=
    (A.coord i).symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder (A.a i) (A.b i))
  have hW_open : IsOpen (Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i))) :=
    hU_open.preimage hΦ_cd.continuous
  have hC_open : IsOpen (Φ ⁻¹' (tsupport (A.ζ i))ᶜ) :=
    (isClosed_tsupport (A.ζ i)).isOpen_compl.preimage hΦ_cd.continuous
  have hΦ_maps : MapsTo Φ (Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) ∩
      {w | 0 ≤ coord0 hn w}) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun w ⟨hwU, hwnn⟩ ↦
    (chart_mem_closure_iff_coord0_nonneg hn A i hwU).mpr (by rwa [flattenInv_flattenFwd])
  have hh_cont : ContinuousOn h {w | 0 ≤ coord0 hn w} := fun w hw ↦ by
    by_cases hwU : Φ w ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
    · exact (((A.ζ_contDiff i).continuous.comp hΦ_cd.continuous).continuousWithinAt.mul
        (hf_cont.comp hΦ_cd.continuous.continuousOn hΦ_maps w ⟨hwU, hw⟩)).mono_of_mem_nhdsWithin
          (inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hwU)) self_mem_nhdsWithin)
    · have hwC : w ∈ Φ ⁻¹' (tsupport (A.ζ i))ᶜ := fun hmem ↦ hwU (A.ζ_tsupport i hmem)
      have hev : h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hC_open.mem_nhds hwC) fun y hy ↦
          by simp [h, image_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hh_diff : ∀ w, 0 < coord0 hn w → HasFDerivAt h (D w) w := fun w hpos ↦ by
    by_cases hwU : Φ w ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
    · have hΦΩ : Φ w ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (chart_mem_domain_iff_coord0_pos hn A i hwU).mpr (by rwa [flattenInv_flattenFwd])
      have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f (Φ w))) (Φ w) :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hf_diff (Φ w) hΦΩ).differentiableAt (Ω.isOpen.mem_nhds hΦΩ)).hasGradientAt
      exact ((((A.ζ_contDiff i).differentiable (by simp) (Φ w)).hasFDerivAt.mul hf_at).comp w
        (hΦ_cd.differentiable (by simp) w).hasFDerivAt).congr_fderiv
          (by dsimp only [D]; rw [add_comm])
    · have hwC : w ∈ Φ ⁻¹' (tsupport (A.ζ i))ᶜ := fun hmem ↦ hwU (A.ζ_tsupport i hmem)
      have hev : h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hC_open.mem_nhds hwC) fun y hy ↦
          by simp [h, image_eq_zero_of_notMem_tsupport hy]
      have h0 := zero_and_fderiv_zero_of_notMem_tsupport hwC
      rw [show D w = 0 by
        dsimp only [D]; rw [h0.1, h0.2, smul_zero, zero_smul, add_zero,
          ContinuousLinearMap.zero_comp]]
      exact (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hev
  have hD_cont : ContinuousOn D {w | 0 ≤ coord0 hn w} := fun w hw ↦ by
    by_cases hwU : Φ w ∈ (A.coord i).symm '' normalCylinder (A.a i) (A.b i)
    · let S_eq := Φ ⁻¹' ((A.coord i).symm '' normalCylinder (A.a i) (A.b i)) ∩
        {y | 0 ≤ coord0 hn y}
      have h1 : ContinuousWithinAt (fun y ↦ f (Φ y) • fderiv ℝ (A.ζ i) (Φ y) +
            A.ζ i (Φ y) • InnerProductSpace.toDual ℝ _ (gradient f (Φ y))) S_eq w :=
        ((hf_cont.comp hΦ_cd.continuous.continuousOn hΦ_maps w ⟨hwU, hw⟩).smul
          (((A.ζ_contDiff i).continuous_fderiv (by simp)).comp hΦ_cd.continuous).continuousWithinAt)
        |>.add (((A.ζ_contDiff i).continuous.comp hΦ_cd.continuous).continuousWithinAt.smul
          ((InnerProductSpace.toDual ℝ _).continuous.continuousAt.comp_continuousWithinAt
            (hf_grad.comp hΦ_cd.continuous.continuousOn hΦ_maps w ⟨hwU, hw⟩)))
      exact ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
          ℝ).continuous₂.continuousWithinAt.comp
          (h1.prodMk (hΦ_cd.continuous_fderiv (by simp)).continuousWithinAt)
          (mapsTo_univ _ _)).mono_of_mem_nhdsWithin
            (inter_mem (nhdsWithin_le_nhds (hW_open.mem_nhds hwU)) self_mem_nhdsWithin)
    · have hwC : w ∈ Φ ⁻¹' (tsupport (A.ζ i))ᶜ := fun hmem ↦ hwU (A.ζ_tsupport i hmem)
      have hev : D =ᶠ[𝓝 w] fun _ ↦ 0 :=
        Filter.eventually_of_mem (hC_open.mem_nhds hwC) fun y hy ↦ by
          have h0 := zero_and_fderiv_zero_of_notMem_tsupport hy
          dsimp only [D]
          rw [h0.1, h0.2, smul_zero, zero_smul, add_zero, ContinuousLinearMap.zero_comp]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  let K0 : Set (EuclideanSpace ℝ (Fin n)) :=
    flattenInv hn (A.coord i) (A.graph i) '' tsupport (A.ζ i)
  have hK0_cpt : IsCompact K0 := (A.ζ_compactSupport i).image (contDiff_flattenInv hn (A.coord i)
    (A.graph_contDiff i) (A.graph_compactSupport i)).continuous
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    K0 ∪ (reflect0 hn 1 '' K0) ∪ (reflect0 hn (2 : ℝ)⁻¹ '' K0)
  have hK_cpt : IsCompact K := (hK0_cpt.union (hK0_cpt.image (reflect0 hn 1).continuous)).union
    (hK0_cpt.image (reflect0 hn (2 : ℝ)⁻¹).continuous)
  have hnotK : ∀ w ∉ K, w ∉ K0 ∧ reflect0 hn 1 w ∉ K0 ∧ reflect0 hn 2 w ∉ K0 :=
    fun w hw ↦ ⟨fun h0 ↦ hw (Or.inl (Or.inl h0)),
      fun h1 ↦ hw (Or.inl (Or.inr ⟨reflect0 hn 1 w, h1, by
        simpa using reflect0_comp_inv hn one_ne_zero w⟩)),
      fun h2 ↦ hw (Or.inr ⟨reflect0 hn 2 w, h2, by
        simpa using reflect0_comp_inv hn (inv_ne_zero (by norm_num : (2 : ℝ) ≠ 0)) w⟩)⟩
  have hnotK0 : ∀ y ∉ K0, A.ζ i (Φ y) = 0 ∧ fderiv ℝ (A.ζ i) (Φ y) = 0 := fun y hy ↦
    zero_and_fderiv_zero_of_notMem_tsupport fun hmem ↦ hy ⟨Φ y, hmem, flattenInv_flattenFwd _ _ _ y⟩
  have hH_cs : HasCompactSupport (hestenesHalfSpace hn h) := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun w hw ↦ ?_
    by_contra hnot; obtain ⟨h0, h1, h2⟩ := hnotK w hnot; apply hw
    rw [hestenesHalfSpace]; split_ifs <;> simp [h, (hnotK0 _ _).1, h0, h1, h2]
  have hD_zero : ∀ w ∉ K0, D w = 0 := fun w hw ↦ by
    dsimp only [D]
    rw [(hnotK0 w hw).1, (hnotK0 w hw).2, smul_zero, zero_smul, add_zero,
      ContinuousLinearMap.zero_comp]
  have hD_cs : HasCompactSupport (hestenesHalfSpaceDeriv hn D) := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun w hw ↦ ?_
    by_contra hnot; obtain ⟨h0, h1, h2⟩ := hnotK w hnot; apply hw
    rw [hestenesHalfSpaceDeriv]; split_ifs
    · exact hD_zero w h0
    · rw [hD_zero _ h1, hD_zero _ h2, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
        smul_zero, smul_zero, sub_self]
  exact ⟨hh_cont, hh_diff, hD_cont, hH_cs, hD_cs⟩

theorem contDiff_hestenesExtend (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (A : SmoothBoundaryAtlas hn Ω) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ContDiff ℝ 1 (hestenesExtend hn A f) := by
  unfold hestenesExtend
  refine (contDiff_interior_mul hn A hf_cont hf_diff hf_grad).add (ContDiff.sum fun i _ ↦ ?_)
  obtain ⟨hh_cont, hh_diff, hD_cont, -, -⟩ := chart_halfSpace_hyps hn A hf_cont hf_diff hf_grad i
  exact ((A.χ_contDiff i).of_le (by simp)).mul
    ((contDiff_one_hestenesHalfSpace hn hh_cont hh_diff hD_cont).comp
      ((contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i)
        (A.graph_compactSupport i)).of_le (by simp)))

theorem gradient_hestenesExtend_eq_on_closure (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (A : SmoothBoundaryAtlas hn Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    gradient (hestenesExtend hn A f) x = gradient f x := by
  have hcd := contDiff_hestenesExtend hn A hf_cont hf_diff hf_grad
  have hgrad_ext_cont : Continuous (gradient (hestenesExtend hn A f)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hcd.continuous_fderiv one_ne_zero)
  have hΩ_eq : EqOn (gradient (hestenesExtend hn A f)) (gradient f)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun y hy ↦ by
    have hev : hestenesExtend hn A f =ᶠ[𝓝 y] f :=
      Filter.eventually_of_mem (Ω.isOpen.mem_nhds hy) fun z hz ↦
        hestenesExtend_eq_on_closure hn A f (subset_closure hz)
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (hestenesExtend hn A f) y) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f y)
    rw [hev.fderiv_eq]
  exact Set.EqOn.of_subset_closure hΩ_eq hgrad_ext_cont.continuousOn hf_grad
    subset_closure Subset.rfl hx

private theorem sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem hestenes_interior_bounds (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) {K0 Kd0 : ℝ}
    (hK0 : ∀ x, |A.ζ₀ x| ≤ K0) (hKd0 : ∀ x, ‖fderiv ℝ A.ζ₀ x‖ ≤ Kd0)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (∫ x, |A.ζ₀ x * f x| ≤ K0 * ∫ x in (Ω : Set _), |f x|) ∧
    (∫ x, ‖fderiv ℝ (fun y ↦ A.ζ₀ y * f y) x‖ ^ 2 ≤
      2 * (Kd0 ^ 2 + K0 ^ 2) *
        ((∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) + ∫ x in (Ω : Set _), (f x) ^ 2)) := by
  have hf_int_abs : IntegrableOn (fun x ↦ |f x|) (Ω : Set _) :=
    (hf_cont.abs.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hf_int_sq : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set _) :=
    ((hf_cont.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hgf_int_sq : IntegrableOn (fun x ↦ ‖gradient f x‖ ^ 2) (Ω : Set _) :=
    ((hf_grad.norm.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.ζ₀ x * f x
  have hg₀_cd : ContDiff ℝ 1 g₀ := contDiff_interior_mul hn A hf_cont hf_diff hf_grad
  have hg₀_cs : HasCompactSupport g₀ := A.ζ₀_compactSupport.mul_right
  constructor
  · have hzero : ∀ x ∉ (Ω : Set _), |g₀ x| = 0 := fun x hx ↦ by
      simp [g₀, image_eq_zero_of_notMem_tsupport fun hm ↦ hx (A.ζ₀_tsupport hm)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
    refine setIntegral_mono_on (hg₀_cd.continuous.abs.integrable_of_hasCompactSupport
      hg₀_cs.abs).integrableOn (hf_int_abs.const_mul K0) Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp only [g₀]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK0 x) (abs_nonneg _)
  · have hzero : ∀ x ∉ (Ω : Set _), ‖fderiv ℝ g₀ x‖ ^ 2 = 0 := fun x hx ↦ by
      have hev : g₀ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem
          ((isClosed_tsupport A.ζ₀).isOpen_compl.mem_nhds fun hm ↦ hx (A.ζ₀_tsupport hm))
          fun y hy ↦ by simp [g₀, image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq]; simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← integral_add hgf_int_sq hf_int_sq, ← integral_const_mul]
    refine setIntegral_mono_on (((hg₀_cd.continuous_fderiv one_ne_zero).norm.pow
      2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (hg₀_cs.fderiv ℝ).norm)).integrableOn
      ((hgf_int_sq.add hf_int_sq).const_mul _) Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hf_diff x hx).differentiableAt (Ω.isOpen.mem_nhds hx)).hasGradientAt
    have hfd := ((A.ζ₀_contDiff.differentiable (by simp) x).hasFDerivAt.mul hf_at).fderiv
    change ‖fderiv ℝ (A.ζ₀ * f) x‖ ^ 2 ≤ _; rw [hfd]
    have hnorm : ‖A.ζ₀ x • InnerProductSpace.toDual ℝ _ (gradient f x) +
        f x • fderiv ℝ A.ζ₀ x‖ ≤ K0 * ‖gradient f x‖ + Kd0 * |f x| := by
      calc _ ≤ ‖A.ζ₀ x • InnerProductSpace.toDual ℝ _ (gradient f x)‖ +
              ‖f x • fderiv ℝ A.ζ₀ x‖ := norm_add_le _ _
        _ = |A.ζ₀ x| * ‖gradient f x‖ + |f x| * ‖fderiv ℝ A.ζ₀ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              LinearIsometryEquiv.norm_map]
        _ ≤ K0 * ‖gradient f x‖ + Kd0 * |f x| := by
            nlinarith [hK0 x, hKd0 x, norm_nonneg (gradient f x), abs_nonneg (f x)]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
      (sq_add_le_two_sq (K0 * ‖gradient f x‖) (Kd0 * |f x|))
    have h1 : 2 * (K0 * ‖gradient f x‖) ^ 2 + 2 * (Kd0 * |f x|) ^ 2 =
        2 * K0 ^ 2 * ‖gradient f x‖ ^ 2 + 2 * Kd0 ^ 2 * (f x) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    exact hsq.trans (h1 ▸ by nlinarith [sq_nonneg (Kd0 * ‖gradient f x‖), sq_nonneg (K0 * f x)])

private theorem hestenes_chart_bounds (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) (i : Fin A.numCharts)
    {Mζ Mdζ Mχ Mdχ MΦ MΨ : ℝ} (hMχ_nn : 0 ≤ Mχ)
    (hMζ : ∀ x, |A.ζ i x| ≤ Mζ) (hMdζ : ∀ x, ‖fderiv ℝ (A.ζ i) x‖ ≤ Mdζ)
    (hMχ : ∀ x, |A.χ i x| ≤ Mχ) (hMdχ : ∀ x, ‖fderiv ℝ (A.χ i) x‖ ≤ Mdχ)
    (hMΦ : ∀ w, ‖fderiv ℝ (flattenFwd hn (A.coord i) (A.graph i)) w‖ ≤ MΦ)
    (hMΨ : ∀ x, ‖fderiv ℝ (flattenInv hn (A.coord i) (A.graph i)) x‖ ≤ MΨ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hf_diff : DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hf_grad : ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    let gi : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      A.χ i x * hestenesHalfSpace hn
        (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
          f (flattenFwd hn (A.coord i) (A.graph i) w))
        (flattenInv hn (A.coord i) (A.graph i) x)
    let Bi : ℝ :=
      2 * Mdχ ^ 2 * 23 * Mζ ^ 2 +
        2 * Mχ ^ 2 * MΨ ^ 2 * 35 * (2 * MΦ ^ 2 * (Mdζ ^ 2 + Mζ ^ 2))
    (∫ x, |gi x| ≤ 5 * Mχ * Mζ * ∫ x in (Ω : Set _), |f x|) ∧
    (∫ x, ‖fderiv ℝ gi x‖ ^ 2 ≤
      Bi * ((∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) +
        ∫ x in (Ω : Set _), (f x) ^ 2)) := by
  intro gi Bi
  have hf_int_abs : IntegrableOn (fun x ↦ |f x|) (Ω : Set _) :=
    (hf_cont.abs.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hf_int_sq : IntegrableOn (fun x ↦ (f x) ^ 2) (Ω : Set _) :=
    ((hf_cont.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hgf_int_sq : IntegrableOn (fun x ↦ ‖gradient f x‖ ^ 2) (Ω : Set _) :=
    ((hf_grad.norm.pow 2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  let Φ := flattenFwd hn (A.coord i) (A.graph i)
  let Ψ := flattenInv hn (A.coord i) (A.graph i)
  have hΨΦ : ∀ w, Ψ (Φ w) = w := flattenInv_flattenFwd hn (A.coord i) (A.graph i)
  have hΦΨ : ∀ x, Φ (Ψ x) = x := flattenFwd_flattenInv hn (A.coord i) (A.graph i)
  let h := fun w ↦ A.ζ i (Φ w) * f (Φ w)
  let D : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun w ↦
    (f (Φ w) • fderiv ℝ (A.ζ i) (Φ w) +
      A.ζ i (Φ w) • InnerProductSpace.toDual ℝ _ (gradient f (Φ w))).comp (fderiv ℝ Φ w)
  obtain ⟨hh_cont, hh_diff, hD_cont, hH_cs, hD_cs⟩ :=
    chart_halfSpace_hyps hn A hf_cont hf_diff hf_grad i
  have hH_cd := contDiff_one_hestenesHalfSpace hn hh_cont hh_diff hD_cont
  have hΦ_cd := contDiff_flattenFwd hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hΨ_cd := contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hgi_cd : ContDiff ℝ 1 gi :=
    ((A.χ_contDiff i).of_le (by simp)).mul (hH_cd.comp (hΨ_cd.of_le (by simp)))
  have hgi_cs : HasCompactSupport gi := (A.χ_compactSupport i).mul_right
  have hΦ_det : ∀ w, |(fderiv ℝ Φ w).det| = 1 :=
    abs_det_flattenFwd_eq_one hn (A.coord i) (A.graph_contDiff i) (A.graph_compactSupport i)
  have hΦ_inj : InjOn Φ univ := fun w1 _ w2 _ h12 ↦ by
    have := congrArg Ψ h12; rwa [hΨΦ, hΨΦ] at this
  let S : Set (EuclideanSpace ℝ (Fin n)) := {w | 0 < coord0 hn w}
  have hS_open : IsOpen S := isOpen_lt continuous_const (coord0 hn).continuous
  have hΦS_open : IsOpen (Φ '' S) := by
    rw [show Φ '' S = Ψ ⁻¹' S from Set.ext fun x ↦
      ⟨fun ⟨w, hw, hwx⟩ ↦ by subst hwx; change Ψ (Φ w) ∈ S; rwa [hΨΦ],
        fun hx ↦ ⟨Ψ x, hx, hΦΨ x⟩⟩]
    exact hS_open.preimage hΨ_cd.continuous
  have hchg_univ : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ, ∫ x, F (Ψ x) = ∫ w, F w := fun F ↦ by
    have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun w _ ↦ (hΦ_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt) hΦ_inj
      (fun x ↦ F (Ψ x))
    rw [show Φ '' univ = univ from eq_univ_of_forall fun x ↦ ⟨Ψ x, trivial, hΦΨ x⟩,
      setIntegral_univ, setIntegral_univ] at h1
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      change |(fderiv ℝ Φ w).det| • F (Ψ (Φ w)) = F w; rw [hΦ_det w, one_smul, hΨΦ])
  have hzero_on_diff : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∉ tsupport (A.ζ i), F x = 0) → ∀ x ∈ (Φ '' S) \ (Ω : Set _), F x = 0 := by
    rintro F hF_supp x ⟨⟨w, hw, rfl⟩, hxΩ⟩; by_contra hne
    have hxζ : Φ w ∈ tsupport (A.ζ i) := by by_contra hnζ; exact hne (hF_supp (Φ w) hnζ)
    exact hxΩ ((chart_mem_domain_iff_coord0_pos hn A i (A.ζ_tsupport i hxζ)).mpr
      (by rwa [flattenInv_flattenFwd]))
  have hchg_pos_le : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x, 0 ≤ F x) → (∀ x ∉ tsupport (A.ζ i), F x = 0) →
      IntegrableOn F (Ω : Set _) → ∫ w in S, F (Φ w) ≤ ∫ x in (Ω : Set _), F x := by
    intro F hF_nn hF_supp hF_int
    have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hS_open.measurableSet
      (fun w _ ↦ (hΦ_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (hΦ_inj.mono (subset_univ _)) F
    rw [setIntegral_congr_fun hS_open.measurableSet fun w _ ↦ by
      change |(fderiv ℝ Φ w).det| • F (Φ w) = F (Φ w); rw [hΦ_det w, one_smul]] at h1
    rw [← h1]
    have hmd := hΦS_open.measurableSet.diff Ω.isOpen.measurableSet
    have hInt_d : IntegrableOn F ((Φ '' S) \ (Ω : Set _)) :=
      (integrableOn_zero (μ := volume) (s := (Φ '' S) \ (Ω : Set _))).congr_fun
        (fun x hx ↦ (hzero_on_diff F hF_supp x hx).symm) hmd
    have heq_inter : ∫ x in Φ '' S, F x = ∫ x in (Φ '' S) ∩ (Ω : Set _), F x := by
      conv_lhs => rw [← Set.inter_union_sdiff (Φ '' S) (Ω : Set _)]
      rw [setIntegral_union disjoint_sdiff_inter.symm hmd (hF_int.mono_set inter_subset_right)
        hInt_d, setIntegral_eq_zero_of_forall_eq_zero (hzero_on_diff F hF_supp), add_zero]
    exact le_of_eq_of_le heq_inter
      (setIntegral_mono_set hF_int (ae_of_all _ hF_nn) inter_subset_right.eventuallySubset)
  let homeoΨ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := Ψ, invFun := Φ, left_inv := hΦΨ, right_inv := hΨΦ,
      continuous_toFun := hΨ_cd.continuous, continuous_invFun := hΦ_cd.continuous }
  constructor
  · have hH_int : Integrable (fun x ↦ |hestenesHalfSpace hn h (Ψ x)|) :=
      ((hH_cd.continuous.comp hΨ_cd.continuous).abs).integrable_of_hasCompactSupport
        (hH_cs.comp_homeomorph homeoΨ).abs
    have hζf_int : IntegrableOn (fun x ↦ |A.ζ i x * f x|) (Ω : Set _) :=
      (((A.ζ_contDiff i).continuous.continuousOn.mul hf_cont).abs.integrableOn_compact
        hΩ.isCompact_closure).mono_set subset_closure
    calc ∫ x, |gi x|
        ≤ ∫ x, Mχ * |hestenesHalfSpace hn h (Ψ x)| :=
          integral_mono (hgi_cd.continuous.abs.integrable_of_hasCompactSupport hgi_cs.abs)
            (hH_int.const_mul Mχ) fun x ↦ by
              dsimp only [gi]; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMχ x) (abs_nonneg _)
      _ = Mχ * ∫ w, |hestenesHalfSpace hn h w| := by
          rw [integral_const_mul, hchg_univ (fun w ↦ |hestenesHalfSpace hn h w|)]
      _ ≤ Mχ * (5 * ∫ w in S, |h w|) :=
          mul_le_mul_of_nonneg_left (integral_abs_hestenesHalfSpace_le hn hh_cont hH_cs) hMχ_nn
      _ ≤ Mχ * (5 * ∫ x in (Ω : Set _), |A.ζ i x * f x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hchg_pos_le (fun x ↦ |A.ζ i x * f x|) (fun _ ↦ abs_nonneg _)
              (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero])
              hζf_int) (by norm_num)) hMχ_nn
      _ ≤ Mχ * (5 * ∫ x in (Ω : Set _), Mζ * |f x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hζf_int (hf_int_abs.const_mul Mζ) Ω.isOpen.measurableSet
              fun x _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMζ x) (abs_nonneg _))
            (by norm_num)) hMχ_nn
      _ = 5 * Mχ * Mζ * ∫ x in (Ω : Set _), |f x| := by rw [integral_const_mul]; ring
  · let J : ℝ := (∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) + ∫ x in (Ω : Set _), (f x) ^ 2
    change ∫ x, ‖fderiv ℝ gi x‖ ^ 2 ≤ Bi * J
    have hHsq_int : Integrable (fun x ↦ (hestenesHalfSpace hn h (Ψ x)) ^ 2) :=
      ((hH_cd.continuous.comp hΨ_cd.continuous).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (hH_cs.comp_homeomorph homeoΨ))
    have hdHsq_int : Integrable (fun x ↦ ‖fderiv ℝ (hestenesHalfSpace hn h) (Ψ x)‖ ^ 2) := by
      have hrew : fderiv ℝ (hestenesHalfSpace hn h) = hestenesHalfSpaceDeriv hn D :=
        funext fun w ↦ (hasFDerivAt_hestenesHalfSpace hn hh_cont hh_diff hD_cont w).fderiv
      exact (((hH_cd.continuous_fderiv one_ne_zero).comp hΨ_cd.continuous).norm.pow
        2).integrable_of_hasCompactSupport (by
          rw [hrew]; exact hasCompactSupport_sq (hD_cs.comp_homeomorph homeoΨ).norm)
    have hgi_df : ∫ x, ‖fderiv ℝ gi x‖ ^ 2 ≤
        2 * Mdχ ^ 2 * (∫ w, (hestenesHalfSpace hn h w) ^ 2) +
          2 * Mχ ^ 2 * MΨ ^ 2 * (∫ w, ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2) := by
      calc ∫ x, ‖fderiv ℝ gi x‖ ^ 2
          ≤ ∫ x, (2 * Mdχ ^ 2 * (hestenesHalfSpace hn h (Ψ x)) ^ 2 +
              2 * Mχ ^ 2 * MΨ ^ 2 * ‖fderiv ℝ (hestenesHalfSpace hn h) (Ψ x)‖ ^ 2) := by
            refine integral_mono (((hgi_cd.continuous_fderiv one_ne_zero).norm.pow
              2).integrable_of_hasCompactSupport (hasCompactSupport_sq (hgi_cs.fderiv ℝ).norm))
              ((hHsq_int.const_mul _).add (hdHsq_int.const_mul _)) fun x ↦ ?_
            have hd_comp : HasFDerivAt (fun y ↦ hestenesHalfSpace hn h (Ψ y))
                ((fderiv ℝ (hestenesHalfSpace hn h) (Ψ x)).comp (fderiv ℝ Ψ x)) x :=
              (hH_cd.differentiable one_ne_zero (Ψ x)).hasFDerivAt.comp x
                (hΨ_cd.differentiable (by simp) x).hasFDerivAt
            have hd_gi :=
              (((A.χ_contDiff i).differentiable (by simp) x).hasFDerivAt.mul hd_comp).fderiv
            change ‖fderiv ℝ (A.χ i * (fun y ↦ hestenesHalfSpace hn h (Ψ y))) x‖ ^ 2 ≤ _
            rw [hd_gi]
            let v1 := fderiv ℝ (hestenesHalfSpace hn h) (Ψ x)
            let v2 := hestenesHalfSpace hn h (Ψ x)
            have h1 : ‖A.χ i x • (v1.comp (fderiv ℝ Ψ x)) +
                v2 • fderiv ℝ (A.χ i) x‖ ≤ Mχ * MΨ * ‖v1‖ + Mdχ * |v2| := by
              calc _ ≤ ‖A.χ i x • (v1.comp (fderiv ℝ Ψ x))‖ +
                      ‖v2 • fderiv ℝ (A.χ i) x‖ := norm_add_le _ _
                _ = |A.χ i x| * ‖v1.comp (fderiv ℝ Ψ x)‖ + |v2| * ‖fderiv ℝ (A.χ i) x‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
                _ ≤ Mχ * (‖v1‖ * MΨ) + |v2| * Mdχ :=
                    add_le_add (mul_le_mul (hMχ x) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                      (mul_le_mul_of_nonneg_left (hMΨ x) (norm_nonneg _)))
                      (norm_nonneg _) hMχ_nn) (mul_le_mul_of_nonneg_left (hMdχ x) (abs_nonneg _))
                _ = _ := by ring
            exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
              (sq_add_le_two_sq (Mχ * MΨ * ‖v1‖) (Mdχ * |v2|))).trans_eq
              (by rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring)
        _ = 2 * Mdχ ^ 2 * (∫ w, (hestenesHalfSpace hn h w) ^ 2) +
              2 * Mχ ^ 2 * MΨ ^ 2 * (∫ w, ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2) := by
            rw [integral_add (hHsq_int.const_mul _) (hdHsq_int.const_mul _),
              integral_const_mul, integral_const_mul,
              hchg_univ (fun w ↦ (hestenesHalfSpace hn h w) ^ 2),
              hchg_univ (fun w ↦ ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2)]
    have hterm1 : ∫ w in S, (h w) ^ 2 ≤ Mζ ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2 := by
      have hζf2 : IntegrableOn (fun x ↦ (A.ζ i x * f x) ^ 2) (Ω : Set _) :=
        ((((A.ζ_contDiff i).continuous.continuousOn.mul hf_cont).pow
          2).integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
      calc ∫ w in S, (h w) ^ 2
          ≤ ∫ x in (Ω : Set _), (A.ζ i x * f x) ^ 2 :=
            hchg_pos_le (fun x ↦ (A.ζ i x * f x) ^ 2) (fun _ ↦ sq_nonneg _)
              (fun x hx ↦ by
                rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_pow two_ne_zero]) hζf2
        _ ≤ ∫ x in (Ω : Set _), Mζ ^ 2 * (f x) ^ 2 :=
            setIntegral_mono_on hζf2 (hf_int_sq.const_mul _) Ω.isOpen.measurableSet fun x _ ↦ by
              rw [mul_pow, ← sq_abs (A.ζ i x)]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (hMζ x) 2) (sq_nonneg _)
        _ = Mζ ^ 2 * ∫ x in (Ω : Set _), (f x) ^ 2 := integral_const_mul _ _
    let Gx : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      2 * MΦ ^ 2 * (‖f x • fderiv ℝ (A.ζ i) x‖ ^ 2 +
        ‖A.ζ i x • InnerProductSpace.toDual ℝ _ (gradient f x)‖ ^ 2)
    have hGx_supp : ∀ x ∉ tsupport (A.ζ i), Gx x = 0 := fun x hx ↦ by
      have h0 := zero_and_fderiv_zero_of_notMem_tsupport hx
      dsimp only [Gx]; rw [h0.1, h0.2]; simp
    have hGx_int : IntegrableOn Gx (Ω : Set _) := by
      have hc : ContinuousOn Gx (closure (Ω : Set _)) :=
        continuousOn_const.mul
          (((hf_cont.smul
              ((A.ζ_contDiff i).continuous_fderiv (by simp)).continuousOn).norm.pow 2).add
            (((A.ζ_contDiff i).continuous.continuousOn.smul
              ((InnerProductSpace.toDual ℝ _).continuous.comp_continuousOn hf_grad)).norm.pow 2))
      exact (hc.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
    have hInt_on_ΦS : IntegrableOn Gx (Φ '' S) := by
      rw [← Set.inter_union_sdiff (Φ '' S) (Ω : Set _)]
      exact (hGx_int.mono_set inter_subset_right).union
        ((integrableOn_zero (μ := volume) (s := (Φ '' S) \ (Ω : Set _))).congr_fun
          (fun x hx ↦ (hzero_on_diff Gx hGx_supp x hx).symm)
          (hΦS_open.measurableSet.diff Ω.isOpen.measurableSet))
    have hD_int_pos : IntegrableOn (fun w ↦ ‖D w‖ ^ 2) S := by
      have hG_int : Integrable (fun w ↦ ‖hestenesHalfSpaceDeriv hn D w‖ ^ 2) :=
        ((continuous_hestenesHalfSpaceDeriv hn hD_cont).norm.pow
          2).integrable_of_hasCompactSupport (hasCompactSupport_sq hD_cs.norm)
      refine hG_int.integrableOn.congr_fun (fun w hw ↦ ?_) hS_open.measurableSet
      simp only [hestenesHalfSpaceDeriv, le_of_lt (show 0 < coord0 hn w from hw), ↓reduceIte]
    have hGx_comp_int : IntegrableOn (fun w ↦ Gx (Φ w)) S := by
      have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
        (f := Φ) (f' := fderiv ℝ Φ) hS_open.measurableSet
        (fun w _ ↦ (hΦ_cd.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
        (hΦ_inj.mono (subset_univ S)) Gx
      exact (hiff.mp hInt_on_ΦS).congr_fun (fun w _ ↦ by
        change |(fderiv ℝ Φ w).det| • Gx (Φ w) = Gx (Φ w); rw [hΦ_det w, one_smul])
        hS_open.measurableSet
    have hterm2 : ∫ w in S, ‖D w‖ ^ 2 ≤ 2 * MΦ ^ 2 * (Mdζ ^ 2 + Mζ ^ 2) * J := by
      calc ∫ w in S, ‖D w‖ ^ 2
          ≤ ∫ w in S, Gx (Φ w) :=
            setIntegral_mono_on hD_int_pos hGx_comp_int hS_open.measurableSet fun w _ ↦ by
              dsimp only [D, Gx]
              let u1 := f (Φ w) • fderiv ℝ (A.ζ i) (Φ w)
              let u2 := A.ζ i (Φ w) • InnerProductSpace.toDual ℝ _ (gradient f (Φ w))
              have h1 : ‖(u1 + u2).comp (fderiv ℝ Φ w)‖ ≤ MΦ * (‖u1‖ + ‖u2‖) :=
                (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
                  (mul_le_mul (norm_add_le _ _) (hMΦ w) (norm_nonneg _)
                    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm _ _)
              have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
              rw [mul_pow] at hsq
              exact hsq.trans ((mul_le_mul_of_nonneg_left (sq_add_le_two_sq ‖u1‖ ‖u2‖)
                (sq_nonneg _)).trans_eq (by ring))
        _ ≤ ∫ x in (Ω : Set _), Gx x :=
            hchg_pos_le Gx (fun _ ↦ by dsimp only [Gx]; positivity) hGx_supp hGx_int
        _ ≤ 2 * MΦ ^ 2 * (Mdζ ^ 2 + Mζ ^ 2) * J := by
            dsimp only [J]; rw [← integral_add hgf_int_sq hf_int_sq, ← integral_const_mul]
            refine setIntegral_mono_on hGx_int ((hgf_int_sq.add hf_int_sq).const_mul _)
              Ω.isOpen.measurableSet fun x _ ↦ ?_
            dsimp only [Gx]
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              LinearIsometryEquiv.norm_map, mul_pow, mul_pow, sq_abs, sq_abs]
            have h1 : ‖fderiv ℝ (A.ζ i) x‖ ^ 2 ≤ Mdζ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hMdζ x) 2
            have h2 : (A.ζ i x) ^ 2 ≤ Mζ ^ 2 := by
              rw [← sq_abs (A.ζ i x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMζ x) 2
            have hsum_le : (f x) ^ 2 * ‖fderiv ℝ (A.ζ i) x‖ ^ 2 +
                (A.ζ i x) ^ 2 * ‖gradient f x‖ ^ 2 ≤
                (Mdζ ^ 2 + Mζ ^ 2) * (‖gradient f x‖ ^ 2 + (f x) ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (f x)),
                mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖gradient f x‖),
                sq_nonneg (Mdζ * ‖gradient f x‖), sq_nonneg (Mζ * f x)]
            rw [mul_assoc (2 * MΦ ^ 2)]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hterm1' : ∫ w, (hestenesHalfSpace hn h w) ^ 2 ≤ 23 * Mζ ^ 2 * J :=
      (integral_sq_hestenesHalfSpace_le hn hh_cont hH_cs).trans <|
        (mul_le_mul_of_nonneg_left hterm1 (by norm_num)).trans <| by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    have hterm2' : ∫ w, ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2 ≤
        35 * (2 * MΦ ^ 2 * (Mdζ ^ 2 + Mζ ^ 2)) * J :=
      (integral_sq_fderiv_hestenesHalfSpace_le hn hh_cont hh_diff hD_cont hD_cs).trans <|
        (mul_le_mul_of_nonneg_left hterm2 (by norm_num)).trans_eq (by ring)
    calc ∫ x, ‖fderiv ℝ gi x‖ ^ 2
        ≤ 2 * Mdχ ^ 2 * (∫ w, (hestenesHalfSpace hn h w) ^ 2) +
            2 * Mχ ^ 2 * MΨ ^ 2 * (∫ w, ‖fderiv ℝ (hestenesHalfSpace hn h) w‖ ^ 2) := hgi_df
      _ ≤ 2 * Mdχ ^ 2 * (23 * Mζ ^ 2 * J) +
            2 * Mχ ^ 2 * MΨ ^ 2 * (35 * (2 * MΦ ^ 2 * (Mdζ ^ 2 + Mζ ^ 2)) * J) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1' (by positivity))
            (mul_le_mul_of_nonneg_left hterm2' (by positivity))
      _ = Bi * J := by dsimp only [Bi]; ring

/-- Uniform `L¹` and `W^{1,2}` extension bounds for `hestenesExtend` with constants depending only
on the domain atlas `A`. -/
theorem exists_hestenesExtend_bounds (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A : SmoothBoundaryAtlas hn Ω) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        (∫ x, |hestenesExtend hn A f x| ≤
          C₁ * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |f x|) ∧
        (∫ x, ‖fderiv ℝ (hestenesExtend hn A f) x‖ ^ 2 ≤
          C₂ * ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient f x‖ ^ 2) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f x) ^ 2)) := by
  obtain ⟨Mζ₀, hMζ₀⟩ :=
    A.ζ₀_compactSupport.exists_bound_of_continuous A.ζ₀_contDiff.continuous
  obtain ⟨Mdζ₀, hMdζ₀⟩ := (A.ζ₀_compactSupport.fderiv ℝ).exists_bound_of_continuous
    (A.ζ₀_contDiff.continuous_fderiv (by simp))
  have hchart_bds : ∀ i : Fin A.numCharts, ∃ Mζ Mdζ Mχ Mdχ MΦ MΨ : ℝ,
      0 ≤ Mζ ∧ 0 ≤ Mχ ∧
      (∀ x, |A.ζ i x| ≤ Mζ) ∧ (∀ x, ‖fderiv ℝ (A.ζ i) x‖ ≤ Mdζ) ∧
      (∀ x, |A.χ i x| ≤ Mχ) ∧ (∀ x, ‖fderiv ℝ (A.χ i) x‖ ≤ Mdχ) ∧
      (∀ w, ‖fderiv ℝ (flattenFwd hn (A.coord i) (A.graph i)) w‖ ≤ MΦ) ∧
      (∀ x, ‖fderiv ℝ (flattenInv hn (A.coord i) (A.graph i)) x‖ ≤ MΨ) := fun i ↦ by
    obtain ⟨Mζ, hMζ⟩ :=
      (A.ζ_compactSupport i).exists_bound_of_continuous (A.ζ_contDiff i).continuous
    obtain ⟨Mdζ, hMdζ⟩ := ((A.ζ_compactSupport i).fderiv ℝ).exists_bound_of_continuous
      ((A.ζ_contDiff i).continuous_fderiv (by simp))
    obtain ⟨Mχ, hMχ⟩ :=
      (A.χ_compactSupport i).exists_bound_of_continuous (A.χ_contDiff i).continuous
    obtain ⟨Mdχ, hMdχ⟩ := ((A.χ_compactSupport i).fderiv ℝ).exists_bound_of_continuous
      ((A.χ_contDiff i).continuous_fderiv (by simp))
    obtain ⟨LΦ, hcovΦ⟩ := isChangeOfVariables_flattenFwd hn (A.coord i) (A.graph_contDiff i)
      (A.graph_compactSupport i) 1
    obtain ⟨LΨ, hcovΨ⟩ := isChangeOfVariables_flattenInv hn (A.coord i) (A.graph_contDiff i)
      (A.graph_compactSupport i) 1
    have hΦ1 := (hcovΦ ⊤ ⊤ (mapsTo_univ _ _)).norm_iteratedFDeriv_le 1 (by omega) le_rfl
    have hΨ1 := (hcovΨ ⊤ ⊤ (mapsTo_univ _ _)).norm_iteratedFDeriv_le 1 (by omega) le_rfl
    refine ⟨max 0 Mζ, max 0 Mdζ, max 0 Mχ, max 0 Mdχ, max 0 LΦ, max 0 LΨ,
      le_max_left _ _, le_max_left _ _,
      fun x ↦ le_trans (by simpa [Real.norm_eq_abs] using hMζ x) (le_max_right _ _),
      fun x ↦ (hMdζ x).trans (le_max_right _ _),
      fun x ↦ le_trans (by simpa [Real.norm_eq_abs] using hMχ x) (le_max_right _ _),
      fun x ↦ (hMdχ x).trans (le_max_right _ _),
      fun w ↦ by have h := hΦ1 w (mem_univ w); rw [norm_iteratedFDeriv_one] at h
                 exact h.trans (le_max_right _ _),
      fun x ↦ by have h := hΨ1 x (mem_univ x); rw [norm_iteratedFDeriv_one] at h
                 exact h.trans (le_max_right _ _)⟩
  choose Mζ Mdζ Mχ Mdχ MΦ MΨ hMζ_nn hMχ_nn hMζ hMdζ hMχ hMdχ hMΦ hMΨ using hchart_bds
  let K0 : ℝ := max 0 Mζ₀; let Kd0 : ℝ := max 0 Mdζ₀
  let C₁ : ℝ := K0 + ∑ i : Fin A.numCharts, 5 * Mχ i * Mζ i + 1
  let B0 : ℝ := 2 * (Kd0 ^ 2 + K0 ^ 2)
  let Bi : Fin A.numCharts → ℝ := fun i ↦
    2 * Mdχ i ^ 2 * 23 * Mζ i ^ 2 +
      2 * Mχ i ^ 2 * MΨ i ^ 2 * 35 * (2 * MΦ i ^ 2 * (Mdζ i ^ 2 + Mζ i ^ 2))
  let C₂ : ℝ := ((A.numCharts : ℝ) + 1) * (B0 + ∑ i : Fin A.numCharts, Bi i) + 1
  have hC₁_pos : 0 < C₁ := by
    have hsum : 0 ≤ ∑ i : Fin A.numCharts, 5 * Mχ i * Mζ i :=
      Finset.sum_nonneg fun i _ ↦ by nlinarith [hMχ_nn i, hMζ_nn i]
    dsimp only [C₁]; linarith [le_max_left (0 : ℝ) Mζ₀]
  have hC₂_pos : 0 < C₂ := by
    have hsum : 0 ≤ ∑ i : Fin A.numCharts, Bi i :=
      Finset.sum_nonneg fun i _ ↦ by dsimp only [Bi]; positivity
    dsimp only [C₂]; nlinarith [Nat.cast_nonneg (α := ℝ) A.numCharts, show 0 ≤ B0 by positivity]
  refine ⟨C₁, C₂, hC₁_pos, hC₂_pos, fun {f} hf_cont hf_diff hf_grad ↦ ?_⟩
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ A.ζ₀ x * f x
  let gi : Fin A.numCharts → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦
    A.χ i x * hestenesHalfSpace hn
      (fun w ↦ A.ζ i (flattenFwd hn (A.coord i) (A.graph i) w) *
        f (flattenFwd hn (A.coord i) (A.graph i) w))
      (flattenInv hn (A.coord i) (A.graph i) x)
  have hg₀_cd : ContDiff ℝ 1 g₀ := contDiff_interior_mul hn A hf_cont hf_diff hf_grad
  have hg₀_cs : HasCompactSupport g₀ := A.ζ₀_compactSupport.mul_right
  have hgi_cd : ∀ i, ContDiff ℝ 1 (gi i) := fun i ↦ by
    obtain ⟨hh_cont, hh_diff, hD_cont, -, -⟩ := chart_halfSpace_hyps hn A hf_cont hf_diff hf_grad i
    exact ((A.χ_contDiff i).of_le (by simp)).mul
      ((contDiff_one_hestenesHalfSpace hn hh_cont hh_diff hD_cont).comp
        ((contDiff_flattenInv hn (A.coord i) (A.graph_contDiff i)
          (A.graph_compactSupport i)).of_le (by simp)))
  have hgi_cs : ∀ i, HasCompactSupport (gi i) := fun i ↦ (A.χ_compactSupport i).mul_right
  have h_ext_cd := contDiff_hestenesExtend hn A hf_cont hf_diff hf_grad
  have h_ext_cs := hasCompactSupport_hestenesExtend hn A f
  let J : ℝ := (∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) + ∫ x in (Ω : Set _), (f x) ^ 2
  obtain ⟨hg₀_L1, hg₀_H1⟩ := hestenes_interior_bounds hn hΩ A
    (fun x ↦ le_trans (by simpa [Real.norm_eq_abs] using hMζ₀ x) (le_max_right _ _))
    (fun x ↦ (hMdζ₀ x).trans (le_max_right _ _)) hf_cont hf_diff hf_grad
  have hgi_bds : ∀ i,
      (∫ x, |gi i x| ≤ 5 * Mχ i * Mζ i * ∫ x in (Ω : Set _), |f x|) ∧
      (∫ x, ‖fderiv ℝ (gi i) x‖ ^ 2 ≤ Bi i * J) := fun i ↦
    hestenes_chart_bounds hn hΩ A i (hMχ_nn i) (hMζ i) (hMdζ i) (hMχ i) (hMdχ i)
      (hMΦ i) (hMΨ i) hf_cont hf_diff hf_grad
  constructor
  · have hg₀_i : Integrable (fun x ↦ |g₀ x|) :=
      hg₀_cd.continuous.abs.integrable_of_hasCompactSupport hg₀_cs.abs
    have hgi_i : ∀ i, Integrable (fun x ↦ |gi i x|) := fun i ↦
      (hgi_cd i).continuous.abs.integrable_of_hasCompactSupport (hgi_cs i).abs
    have hsum_i := integrable_finsetSum Finset.univ fun i _ ↦ hgi_i i
    calc ∫ x, |hestenesExtend hn A f x|
        ≤ ∫ x, (|g₀ x| + ∑ i : Fin A.numCharts, |gi i x|) :=
          integral_mono (h_ext_cd.continuous.abs.integrable_of_hasCompactSupport h_ext_cs.abs)
            (hg₀_i.add hsum_i) fun x ↦
              (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ = (∫ x, |g₀ x|) + ∑ i : Fin A.numCharts, ∫ x, |gi i x| := by
          rw [integral_add hg₀_i hsum_i, integral_finsetSum Finset.univ fun i _ ↦ hgi_i i]
      _ ≤ (K0 + ∑ i : Fin A.numCharts, 5 * Mχ i * Mζ i) * ∫ x in (Ω : Set _), |f x| := by
          rw [add_mul, Finset.sum_mul]
          exact add_le_add hg₀_L1 (Finset.sum_le_sum fun i _ ↦ (hgi_bds i).1)
      _ ≤ C₁ * ∫ x in (Ω : Set _), |f x| :=
          mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith)
            (integral_nonneg fun _ ↦ abs_nonneg _)
  · change ∫ x, ‖fderiv ℝ (hestenesExtend hn A f) x‖ ^ 2 ≤ C₂ * J
    have hfd_sum : ∀ x, fderiv ℝ (hestenesExtend hn A f) x =
        fderiv ℝ g₀ x + ∑ i : Fin A.numCharts, fderiv ℝ (gi i) x := fun x ↦ by
      rw [show hestenesExtend hn A f = g₀ + ∑ i : Fin A.numCharts, gi i from
        funext fun y ↦ by simp [hestenesExtend, g₀, gi]]
      have hd_sum : HasFDerivAt (∑ i : Fin A.numCharts, gi i)
          (∑ i : Fin A.numCharts, fderiv ℝ (gi i) x) x := by
        simpa using HasFDerivAt.sum fun i _ ↦ ((hgi_cd i).differentiable one_ne_zero x).hasFDerivAt
      exact ((hg₀_cd.differentiable one_ne_zero x).hasFDerivAt.add hd_sum).fderiv
    have hcs_sq : ∀ x, ‖fderiv ℝ (hestenesExtend hn A f) x‖ ^ 2 ≤
        ((A.numCharts : ℝ) + 1) * (‖fderiv ℝ g₀ x‖ ^ 2 +
          ∑ i : Fin A.numCharts, ‖fderiv ℝ (gi i) x‖ ^ 2) := fun x ↦ by
      rw [hfd_sum x]
      let a₀ : ℝ := ‖fderiv ℝ g₀ x‖; let a : Fin A.numCharts → ℝ := fun i ↦ ‖fderiv ℝ (gi i) x‖
      let S : ℝ := ∑ i : Fin A.numCharts, a i
      have htri : ‖fderiv ℝ g₀ x + ∑ i : Fin A.numCharts, fderiv ℝ (gi i) x‖ ≤ a₀ + S :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      have hsq_sum : S ^ 2 ≤ (A.numCharts : ℝ) * ∑ i : Fin A.numCharts, (a i) ^ 2 := by
        simpa [S, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq
            (Finset.univ : Finset (Fin A.numCharts)) (fun _ ↦ (1 : ℝ)) a
      have hprod : 2 * a₀ * S ≤
          (A.numCharts : ℝ) * a₀ ^ 2 + ∑ i : Fin A.numCharts, (a i) ^ 2 := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          show 2 * a₀ * a i ≤ a₀ ^ 2 + (a i) ^ 2 by nlinarith [sq_nonneg (a₀ - a i)]
        rwa [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul] at hsum
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        ((show (a₀ + S) ^ 2 = a₀ ^ 2 + 2 * a₀ * S + S ^ 2 by ring) ▸ by linarith)
    have hg₀_i : Integrable (fun x ↦ ‖fderiv ℝ g₀ x‖ ^ 2) :=
      ((hg₀_cd.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (hg₀_cs.fderiv ℝ).norm)
    have hgi_i : ∀ i, Integrable (fun x ↦ ‖fderiv ℝ (gi i) x‖ ^ 2) := fun i ↦
      (((hgi_cd i).continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq ((hgi_cs i).fderiv ℝ).norm)
    have hsum_i := integrable_finsetSum Finset.univ fun i _ ↦ hgi_i i
    calc ∫ x, ‖fderiv ℝ (hestenesExtend hn A f) x‖ ^ 2
        ≤ ∫ x, ((A.numCharts : ℝ) + 1) *
            (‖fderiv ℝ g₀ x‖ ^ 2 + ∑ i : Fin A.numCharts, ‖fderiv ℝ (gi i) x‖ ^ 2) :=
          integral_mono (((h_ext_cd.continuous_fderiv one_ne_zero).norm.pow
            2).integrable_of_hasCompactSupport (hasCompactSupport_sq (h_ext_cs.fderiv ℝ).norm))
            ((hg₀_i.add hsum_i).const_mul _) hcs_sq
      _ = ((A.numCharts : ℝ) + 1) *
            ((∫ x, ‖fderiv ℝ g₀ x‖ ^ 2) + ∑ i : Fin A.numCharts, ∫ x, ‖fderiv ℝ (gi i) x‖ ^ 2) :=
          by rw [integral_const_mul, integral_add hg₀_i hsum_i,
            integral_finsetSum Finset.univ fun i _ ↦ hgi_i i]
      _ ≤ (((A.numCharts : ℝ) + 1) * (B0 + ∑ i : Fin A.numCharts, Bi i)) * J := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_mul, Finset.sum_mul]
          exact add_le_add hg₀_H1 (Finset.sum_le_sum fun i _ ↦ (hgi_bds i).2)
      _ ≤ C₂ * J :=
          mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith)
            (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))

end HestenesC1Extension

end PaperLib.PDE

end
end
