module

public import PaperLib.MeasureTheory.OptimalTransport.LaguerreCellCalculus.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orthogonal Slicing, Facet Surface Integrals, and Derivative Continuity

Reusable slice-geometry, ridge-avoidance, facet surface-integral representation, explicit candidate
derivative operators (`cellMassDerivCLM`, `cellMomentDerivCLM`), and continuity of those derivative
operators on the positive-mass configuration space $\Omega_N$.

## Main declarations

- `MeasureTheory.integral_eq_integral_orthogonal_integral_real`: orthogonal Fubini slicing along
  any unit vector `u` (`‖u‖ = 1`).
- `MeasureTheory.volume_orth_ridge_eq_zero`: bisector-intersection ridge avoidance on
  `posMassConfigs f N`.
- `MeasureTheory.setIntegral_facet_eq_integral_orth`,
  `MeasureTheory.integrableOn_facet_norm_pow_mul`:
  conversion of facet `μHE[d - 1]` surface integrals to hyperplane Lebesgue integrals and
  polynomial-weighted surface integrability.
- `MeasureTheory.cellMassDerivCLM`, `MeasureTheory.cellMomentDerivCLM`: explicit continuous linear
  maps representing the derivatives of $M_i$ and $B_i$ via `(d - 1)`-dimensional Euclidean
  Hausdorff surface integrals over cell facets $F_{ij} = P_i \cap P_j$.
- `MeasureTheory.cellMassDerivCLM_apply`, `MeasureTheory.cellMomentDerivCLM_apply`: evaluation
  identities matching the boundary-integral directional derivative formulas.
- `MeasureTheory.continuousOn_cellMassDerivCLM`, `MeasureTheory.continuousOn_cellMomentDerivCLM`:
  continuity of the candidate Fréchet derivatives on `posMassConfigs f N`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Orthogonal Slice Decomposition and Hyperplane Change of Variables -/

section SliceGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For a unit vector `u : V` (`‖u‖ = 1`), the linear isometry equivalence
`V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ)` decomposing `x = t • u + z`. -/
private noncomputable def unitSliceLinearIsometryEquiv {u : V} (hu : ‖u‖ = 1) :
    V ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) :=
  (ℝ ∙ u).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton u hu).symm
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma unitSliceLinearIsometryEquiv_symm_apply {u : V} (hu : ‖u‖ = 1)
    (tz : ℝ × (ℝ ∙ u)ᗮ) :
    (unitSliceLinearIsometryEquiv hu).symm (WithLp.toLp 2 tz) = tz.1 • u + (tz.2 : V) := by
  rfl

private noncomputable def unitSliceMeasurableEquiv {u : V} (hu : ‖u‖ = 1) :
    ℝ × (ℝ ∙ u)ᗮ ≃ᵐ V :=
  (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ u)ᗮ)).trans
    (unitSliceLinearIsometryEquiv hu).symm.toMeasurableEquiv

private lemma unitSliceMeasurableEquiv_apply {u : V} (hu : ‖u‖ = 1) (tz : ℝ × (ℝ ∙ u)ᗮ) :
    unitSliceMeasurableEquiv hu tz = tz.1 • u + (tz.2 : V) :=
  unitSliceLinearIsometryEquiv_symm_apply hu tz

private lemma measurePreserving_unitSliceMeasurableEquiv {u : V} (hu : ‖u‖ = 1) :
    MeasurePreserving (unitSliceMeasurableEquiv hu) volume volume :=
  (unitSliceLinearIsometryEquiv hu).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (ℝ ∙ u)ᗮ)

/-- Orthogonal Fubini integral formula along a unit direction `u`:
`∫ x, g x = ∫ z : (ℝ ∙ u)ᗮ, ∫ t : ℝ, g (t • u + z)`. -/
theorem integral_eq_integral_orthogonal_integral_real {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u : V} (hu : ‖u‖ = 1) {g : V → G} (hg : Integrable g volume) :
    ∫ x : V, g x ∂volume = ∫ z : (ℝ ∙ u)ᗮ, ∫ t : ℝ, g (t • u + (z : V)) ∂volume ∂volume := by
  have hmp := measurePreserving_unitSliceMeasurableEquiv hu
  have hcomp : ∫ tz : ℝ × (ℝ ∙ u)ᗮ, g (unitSliceMeasurableEquiv hu tz) ∂volume =
      ∫ x : V, g x ∂volume := hmp.integral_comp' g
  have hint_prod : Integrable (fun tz : ℝ × (ℝ ∙ u)ᗮ ↦ g (unitSliceMeasurableEquiv hu tz))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb (unitSliceMeasurableEquiv hu).measurableEmbedding).mpr hg
  rw [← hcomp, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  simp_rw [unitSliceMeasurableEquiv_apply]

/-- Gaussian envelope on the orthogonal hyperplane `(ℝ ∙ u)ᗮ` is integrable. -/
theorem integrable_orth_poly_exp {u : V} (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun z : (ℝ ∙ u)ᗮ ↦ (1 + ‖(z : V)‖) ^ k * Real.exp (-α * ‖(z : V)‖ ^ 2)) volume := by
  have hdom : Integrable (fun z : (ℝ ∙ u)ᗮ ↦ (2 ^ k : ℝ) * (1 + ‖z‖ ^ k) *
      Real.exp (-α * ‖z‖ ^ 2)) volume := by
    have h0 := integrable_exp_neg_mul_norm_sq (E := (ℝ ∙ u)ᗮ) hα
    have hk := integrable_norm_pow_mul_exp_neg_mul_norm_sq (E := (ℝ ∙ u)ᗮ) k hα
    have hadd : Integrable (fun z : (ℝ ∙ u)ᗮ ↦
        Real.exp (-α * ‖z‖ ^ 2) + ‖z‖ ^ k * Real.exp (-α * ‖z‖ ^ 2)) volume := h0.add hk
    convert hadd.const_mul (2 ^ k : ℝ) using 1
    ext z; ring
  have hcont : Continuous (fun z : (ℝ ∙ u)ᗮ ↦
      (1 + ‖(z : V)‖) ^ k * Real.exp (-α * ‖(z : V)‖ ^ 2)) :=
    ((continuous_const.add (continuous_norm.comp continuous_subtype_val)).pow k).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2)))
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hzn : ‖(z : V)‖ = ‖z‖ := rfl
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) k) (Real.exp_pos _).le), hzn]
  have hpow : (1 + ‖z‖) ^ k ≤ (2 ^ k : ℝ) * (1 + ‖z‖ ^ k) := by
    have hle : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
      rcases le_total 1 ‖z‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have h1 : (1 + ‖z‖) ^ k ≤ (2 * max 1 ‖z‖) ^ k :=
      pow_le_pow_left₀ (by positivity) hle k
    have h2 : (max 1 ‖z‖) ^ k ≤ 1 + ‖z‖ ^ k := by
      rcases le_total 1 ‖z‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
    calc
      (1 + ‖z‖) ^ k ≤ (2 * max 1 ‖z‖) ^ k := h1
      _ = 2 ^ k * (max 1 ‖z‖) ^ k := mul_pow 2 (max 1 ‖z‖) k
      _ ≤ 2 ^ k * (1 + ‖z‖ ^ k) := mul_le_mul_of_nonneg_left h2 (by positivity)
  exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- Change of variables for orthogonal projection `π₀ : (ℝ ∙ up)ᗮ →ₗ[ℝ] (ℝ ∙ u₀)ᗮ` between two
hyperplanes with unit normals satisfying `0 < ⟪u₀, up⟫`:
`∫ z : (ℝ ∙ u₀)ᗮ, H z = ⟪u₀, up⟫ • ∫ w : (ℝ ∙ up)ᗮ, H (π₀ w)`. -/
private lemma integral_orth_eq_inner_smul_integral_proj {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {u₀ up : V} (hu₀ : ‖u₀‖ = 1) (hup : ‖up‖ = 1) (hpos : 0 < ⟪u₀, up⟫)
    (H : (ℝ ∙ u₀)ᗮ → G) :
    ∫ z : (ℝ ∙ u₀)ᗮ, H z ∂volume =
      ⟪u₀, up⟫ • ∫ w : (ℝ ∙ up)ᗮ, H ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (w : V)) ∂volume := by
  let π₀ : (ℝ ∙ up)ᗮ →ₗ[ℝ] (ℝ ∙ u₀)ᗮ :=
    ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto.toLinearMap).comp (ℝ ∙ up)ᗮ.subtype
  change ∫ z : (ℝ ∙ u₀)ᗮ, H z ∂volume = ⟪u₀, up⟫ • ∫ w : (ℝ ∙ up)ᗮ, H (π₀ w) ∂volume
  have hcoe_π₀ : ∀ w : (ℝ ∙ up)ᗮ, ((π₀ w : (ℝ ∙ u₀)ᗮ) : V) = (w : V) - ⟪(w : V), u₀⟫ • u₀ :=
    fun w ↦ by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u₀) (w : V)
      have hspan : (ℝ ∙ u₀).starProjection (w : V) = ⟪u₀, (w : V)⟫ • u₀ := by
        rw [Submodule.starProjection_singleton, hu₀, one_pow, RCLike.ofReal_one, div_one]
      have hc : ((π₀ w : (ℝ ∙ u₀)ᗮ) : V) = (ℝ ∙ u₀)ᗮ.starProjection (w : V) := rfl
      rw [hc, eq_sub_of_add_eq' hsum, hspan, real_inner_comm]
  by_cases heq_u : up = u₀
  · subst heq_u
    have h1 : ⟪up, up⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
    rw [h1, one_smul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    congr 1; ext
    rw [hcoe_π₀ w, Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, zero_smul, sub_zero]
  · set c_ang : ℝ := ⟪u₀, up⟫
    let v_perp : V := up - c_ang • u₀
    have hv_orth : v_perp ∈ (ℝ ∙ u₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [v_perp]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow,
        mul_one, real_inner_comm, sub_self]
    have hv_ne : v_perp ≠ 0 := by
      intro h0
      have hup_eq : up = c_ang • u₀ := sub_eq_zero.mp h0
      have hnorm_c : |c_ang| = 1 := by
        have := congrArg norm hup_eq
        rw [hup, norm_smul, Real.norm_eq_abs, hu₀, mul_one] at this
        exact this.symm
      have hc1 : c_ang = 1 := by rw [abs_of_pos hpos] at hnorm_c; exact hnorm_c
      rw [hc1, one_smul] at hup_eq
      exact heq_u hup_eq
    set s_ang : ℝ := ‖v_perp‖
    have hs_pos : 0 < s_ang := norm_pos_iff.mpr hv_ne
    have hcs_sq : c_ang ^ 2 + s_ang ^ 2 = 1 := by
      have h1 : ‖up‖ ^ 2 = ‖c_ang • u₀‖ ^ 2 + ‖v_perp‖ ^ 2 := by
        have hup_split : up = c_ang • u₀ + v_perp := by dsimp [v_perp]; abel
        have horth_cv : ⟪c_ang • u₀, v_perp⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_comm,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv_orth, mul_zero]
        rw [hup_split, norm_add_sq_real, horth_cv, mul_zero, add_zero]
      rw [hup, one_pow, norm_smul, Real.norm_eq_abs, hu₀, mul_one, sq_abs] at h1
      exact h1.symm
    let e : (ℝ ∙ u₀)ᗮ := ⟨s_ang⁻¹ • v_perp, Submodule.smul_mem _ _ hv_orth⟩
    have he_norm : ‖e‖ = 1 := by
      change ‖s_ang⁻¹ • v_perp‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
    have hup_expand : up = c_ang • u₀ + s_ang • (e : V) := by
      change up = c_ang • u₀ + s_ang • (s_ang⁻¹ • v_perp)
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; dsimp [v_perp]; abel
    have heu₀ : ⟪(e : V), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp e.2
    have hu₀e : ⟪u₀, (e : V)⟫ = 0 := by rw [real_inner_comm, heu₀]
    have hee : ⟪(e : V), (e : V)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖(e : V)‖ = 1 from he_norm, one_pow]
    let e'_vec : V := (-s_ang) • u₀ + c_ang • (e : V)
    have he'_orth : e'_vec ∈ (ℝ ∙ up)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [e'_vec]
      rw [hup_expand, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow,
        real_inner_smul_left, real_inner_smul_right, hu₀e,
        real_inner_smul_left, real_inner_smul_right, heu₀,
        real_inner_smul_left, real_inner_smul_right, hee]
      ring
    let e' : (ℝ ∙ up)ᗮ := ⟨e'_vec, he'_orth⟩
    have he'_norm : ‖e'‖ = 1 := by
      change ‖e'_vec‖ = 1
      have horth' : ⟪(-s_ang) • u₀, c_ang • (e : V)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, hu₀e, mul_zero, mul_zero]
      have hsq : ‖e'_vec‖ ^ 2 = 1 := by
        dsimp [e'_vec]
        rw [norm_add_sq_real, horth', mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, hu₀, mul_one,
          (show ‖(e : V)‖ = 1 from he_norm), mul_one, sq_abs, sq_abs, neg_sq]
        linarith
      nlinarith [norm_nonneg e'_vec]
    have hr_to_u₀_e : ∀ r : (ℝ ∙ e')ᗮ, ⟪(r.1 : V), u₀⟫ = 0 ∧ ⟪(r.1 : V), (e : V)⟫ = 0 := fun r ↦ by
      have hr1 : ⟪(r.1 : V), up⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp r.1.2
      have hr2' : ⟪r.1, e'⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp r.2
      have hr2 : ⟪(r.1 : V), e'_vec⟫ = 0 := hr2'
      have h1 : c_ang * ⟪(r.1 : V), u₀⟫ + s_ang * ⟪(r.1 : V), (e : V)⟫ = 0 := by
        have := congrArg (fun v : V ↦ ⟪(r.1 : V), v⟫) hup_expand
        rw [hr1, inner_add_right, real_inner_smul_right, real_inner_smul_right] at this
        exact this.symm
      have h2 : (-s_ang) * ⟪(r.1 : V), u₀⟫ + c_ang * ⟪(r.1 : V), (e : V)⟫ = 0 := by
        dsimp [e'_vec] at hr2
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hr2
        exact hr2
      exact ⟨by nlinarith [hcs_sq], by nlinarith [hcs_sq]⟩
    let isoR_fwd : (ℝ ∙ e')ᗮ →ₗ[ℝ] (ℝ ∙ e)ᗮ :=
      { toFun := fun r ↦
          ⟨⟨(r.1 : V), Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hr_to_u₀_e r).1⟩,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hr_to_u₀_e r).2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let isoR_bwd : (ℝ ∙ e)ᗮ →ₗ[ℝ] (ℝ ∙ e')ᗮ :=
      { toFun := fun r ↦
          have hr_u₀ : ⟪(r.1 : V), u₀⟫ = 0 :=
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp r.1.2
          have hr_e' : ⟪r.1, e⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp r.2
          have hr_e : ⟪(r.1 : V), (e : V)⟫ = 0 := hr_e'
          ⟨⟨(r.1 : V), by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hup_expand, inner_add_right,
                real_inner_smul_right, real_inner_smul_right, hr_u₀, hr_e]
              ring⟩, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
            change ⟪(r.1 : V), e'_vec⟫ = 0
            dsimp [e'_vec]
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hr_u₀, hr_e]
            ring⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let isoR : (ℝ ∙ e')ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ e)ᗮ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap isoR_fwd isoR_bwd
          (LinearMap.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl)
        norm_map' := fun _ ↦ rfl }
    have hisoR_coe : ∀ r : (ℝ ∙ e')ᗮ, (((isoR r : (ℝ ∙ e)ᗮ).1 : (ℝ ∙ u₀)ᗮ) : V) = (r.1 : V) :=
      fun _ ↦ rfl
    have hπ₀_slice : ∀ (t : ℝ) (r : (ℝ ∙ e')ᗮ),
        π₀ (t • e' + (r : (ℝ ∙ up)ᗮ)) = (c_ang * t) • e + (isoR r : (ℝ ∙ u₀)ᗮ) := by
      intro t r
      ext
      rw [hcoe_π₀]
      have hr_u₀ : ⟪(r.1 : V), u₀⟫ = 0 := (hr_to_u₀_e r).1
      have hinner_val : ⟪((t • e' + (r : (ℝ ∙ up)ᗮ) : (ℝ ∙ up)ᗮ) : V), u₀⟫ = -(t * s_ang) := by
        simp only [Submodule.coe_add, Submodule.coe_smul, inner_add_left, real_inner_smul_left,
          hr_u₀, add_zero]
        change t * ⟪e'_vec, u₀⟫ = -(t * s_ang)
        dsimp [e'_vec]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one, heu₀, mul_zero, add_zero]
        ring
      rw [hinner_val]
      simp only [Submodule.coe_add, Submodule.coe_smul, hisoR_coe r]
      change t • e'_vec + (r.1 : V) - (-(t * s_ang)) • u₀ = (c_ang * t) • (e : V) + (r.1 : V)
      dsimp [e'_vec]
      rw [smul_add, smul_smul, smul_smul]
      module
    let Φ₀ : ℝ × (ℝ ∙ e)ᗮ ≃ᵐ (ℝ ∙ u₀)ᗮ := unitSliceMeasurableEquiv he_norm
    let Φp : ℝ × (ℝ ∙ e')ᗮ ≃ᵐ (ℝ ∙ up)ᗮ := unitSliceMeasurableEquiv he'_norm
    have hΦ₀_mp : MeasurePreserving Φ₀ volume volume :=
      measurePreserving_unitSliceMeasurableEquiv he_norm
    have hΦp_mp : MeasurePreserving Φp volume volume :=
      measurePreserving_unitSliceMeasurableEquiv he'_norm
    have hcomp_eq : (π₀ : (ℝ ∙ up)ᗮ → (ℝ ∙ u₀)ᗮ) ∘ Φp =
        Φ₀ ∘ Prod.map (fun t ↦ c_ang * t) isoR := by
      funext ⟨t, r⟩
      change π₀ (Φp (t, r)) = Φ₀ (c_ang * t, isoR r)
      dsimp [Φ₀, Φp]
      rw [unitSliceMeasurableEquiv_apply he'_norm, unitSliceMeasurableEquiv_apply he_norm]
      exact hπ₀_slice t r
    have hscale : (volume : Measure ℝ) =
        ENNReal.ofReal c_ang • (volume : Measure ℝ).map (fun t : ℝ ↦ c_ang * t) := by
      rw [Real.map_volume_mul_left hpos.ne', abs_of_pos (inv_pos.mpr hpos), smul_smul,
        ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
    have hprod : (volume : Measure (ℝ × (ℝ ∙ e)ᗮ)) =
        ENNReal.ofReal c_ang •
          (volume : Measure (ℝ × (ℝ ∙ e')ᗮ)).map (Prod.map (fun t ↦ c_ang * t) isoR) := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
        ← Measure.map_prod_map _ _ (measurable_const_mul c_ang) isoR.continuous.measurable,
        isoR.measurePreserving.map_eq, ← Measure.prod_smul_left, ← hscale]
    have hmap_vol : (volume : Measure (ℝ ∙ u₀)ᗮ) =
        ENNReal.ofReal c_ang • (volume : Measure (ℝ ∙ up)ᗮ).map π₀ := by
      calc
        (volume : Measure (ℝ ∙ u₀)ᗮ)
            = (volume : Measure (ℝ × (ℝ ∙ e)ᗮ)).map Φ₀ := hΦ₀_mp.map_eq.symm
        _ = (ENNReal.ofReal c_ang •
              (volume : Measure (ℝ × (ℝ ∙ e')ᗮ)).map
                (Prod.map (fun t ↦ c_ang * t) isoR)).map Φ₀ := by rw [hprod]
        _ = ENNReal.ofReal c_ang •
              ((volume : Measure (ℝ × (ℝ ∙ e')ᗮ)).map
                (Φ₀ ∘ Prod.map (fun t ↦ c_ang * t) isoR)) := by
              rw [Measure.map_smul, Measure.map_map Φ₀.measurable
                ((measurable_const_mul c_ang).prodMap isoR.continuous.measurable)]
              exact Φ₀.measurable.aemeasurable
        _ = ENNReal.ofReal c_ang •
              ((volume : Measure (ℝ × (ℝ ∙ e')ᗮ)).map ((π₀ : _ → _) ∘ Φp)) := by
              rw [hcomp_eq]
        _ = ENNReal.ofReal c_ang • ((volume : Measure (ℝ ∙ up)ᗮ).map π₀) := by
              rw [← Measure.map_map π₀.continuous_of_finiteDimensional.measurable Φp.measurable,
                hΦp_mp.map_eq]
    have hπ₀_bi : Function.Bijective π₀ := by
      have hmul_bi : Function.Bijective (fun t : ℝ ↦ c_ang * t) :=
        ⟨fun a b h ↦ mul_left_cancel₀ hpos.ne' h,
         fun b ↦ ⟨c_ang⁻¹ * b, mul_inv_cancel_left₀ hpos.ne' b⟩⟩
      have hprod_bi : Function.Bijective (Prod.map (fun t : ℝ ↦ c_ang * t) isoR) :=
        hmul_bi.prodMap isoR.bijective
      have h1 : Function.Bijective ((π₀ : (ℝ ∙ up)ᗮ → (ℝ ∙ u₀)ᗮ) ∘ Φp) := by
        rw [hcomp_eq]; exact Φ₀.bijective.comp hprod_bi
      exact ⟨fun w₁ w₂ h ↦ by
          obtain ⟨p₁, rfl⟩ := Φp.surjective w₁
          obtain ⟨p₂, rfl⟩ := Φp.surjective w₂
          exact congrArg Φp (h1.1 h),
        fun z ↦ by
          obtain ⟨p, hp⟩ := h1.2 z
          exact ⟨Φp p, hp⟩⟩
    let eπ : (ℝ ∙ up)ᗮ ≃L[ℝ] (ℝ ∙ u₀)ᗮ :=
      (LinearEquiv.ofBijective π₀ hπ₀_bi).toContinuousLinearEquiv
    have hπ₀_emb : MeasurableEmbedding π₀ := eπ.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal hpos.le, hπ₀_emb.integral_map]

end SliceGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
/-- Crucial ridge-avoidance lemma: when `(c, y) ∈ posMassConfigs f N`, for any pairwise distinct
indices `i, j, k : Fin N`, the intersection of the two bisector hyperplanes
`{x | ⟪x, y i - y j⟫ + (c i - c j) = 0}` and `{x | ⟪x, y i - y k⟫ + (c i - c k) = 0}`
has zero Lebesgue measure in the hyperplane `(ℝ ∙ u_{ij})ᗮ`. -/
theorem volume_orth_ridge_eq_zero {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} {c : Fin N → ℝ} {y : Fin N → E} (hcy : (c, y) ∈ posMassConfigs f N)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let u : E := ‖y i - y j‖⁻¹ • (y i - y j)
    let t₀ : ℝ := -(c i - c j) / ‖y i - y j‖
    volume {z : (ℝ ∙ u)ᗮ | ⟪t₀ • u + (z : E), y i - y k⟫ + (c i - c k) = 0} = 0 := by
  intro u t₀
  have ⟨hy_mem, hpos_mass⟩ := mem_posMassConfigs_iff.mp hcy
  have hy : Function.Injective y := mem_distinctSites_iff.mp hy_mem
  have hij_ne : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne hij)
  have hik_ne : y i - y k ≠ 0 := sub_ne_zero.mpr (hy.ne hik)
  have hnorm_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr hij_ne
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  let w : (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (y i - y k)
  let a : ℝ := -(⟪t₀ • u, y i - y k⟫ + (c i - c k))
  have hset_eq : {z : (ℝ ∙ u)ᗮ | ⟪t₀ • u + (z : E), y i - y k⟫ + (c i - c k) = 0} =
      {z : (ℝ ∙ u)ᗮ | ⟪z, w⟫ = a} := by
    ext z
    simp only [Set.mem_ofPred_eq, inner_add_left, a]
    have hproj : ⟪(z : E), y i - y k⟫ = ⟪z, w⟫ :=
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z (y i - y k)).symm
    rw [hproj]
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  by_cases hw : w ≠ 0
  · exact volume_setOf_inner_eq_zero hw a
  · push Not at hw
    by_cases ha : a ≠ 0
    · have hemp : {z : (ℝ ∙ u)ᗮ | ⟪z, w⟫ = a} = ∅ := by ext z; simp [hw, ha.symm]
      rw [hemp, measure_empty]
    · push Not at ha
      exfalso
      have horth : ∀ z : (ℝ ∙ u)ᗮ, ⟪(z : E), y i - y k⟫ = 0 := fun z ↦ by
        have := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z (y i - y k)
        change ⟪z, w⟫ = ⟪(z : E), y i - y k⟫ at this
        rw [← this, hw, inner_zero_right]
      let μ : ℝ := ⟪y i - y k, u⟫
      have hdecomp : y i - y k = μ • u := by
        have hmem : (y i - y k) - μ • u ∈ (ℝ ∙ u)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
            sub_self]
        have h0 := horth ⟨(y i - y k) - μ • u, hmem⟩
        have h1 : ⟪(y i - y k) - μ • u, μ • u⟫ = 0 := by
          rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem,
            mul_zero]
        have hself : ⟪(y i - y k) - μ • u, (y i - y k) - μ • u⟫ = 0 := by
          rw [inner_sub_right, h0, h1, sub_zero]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
      let lam : ℝ := μ / ‖y i - y j‖
      have hy_eq : y i - y k = lam • (y i - y j) := by
        rw [hdecomp]; dsimp [lam, u]; rw [smul_smul, div_eq_mul_inv]
      have hlam_ne0 : lam ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hy_eq; exact hik_ne hy_eq
      have hlam_ne1 : lam ≠ 1 := by
        intro h1
        rw [h1, one_smul] at hy_eq
        have : y j = y k := by
          have := congrArg (fun v ↦ y i - v) hy_eq
          simpa using this.symm
        exact hjk (hy this)
      have hc_eq : c i - c k = lam * (c i - c j) := by
        have ha0 : ⟪t₀ • u, y i - y k⟫ + (c i - c k) = 0 := by dsimp [a] at ha; linarith
        rw [hdecomp, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu_norm, one_pow, mul_one] at ha0
        dsimp [t₀, lam] at ha0 ⊢
        have : -(c i - c j) / ‖y i - y j‖ * μ = -(lam * (c i - c j)) := by dsimp [lam]; ring
        linarith
      have hrel : ∀ x : E, (⟪x, y i⟫ + c i) - (⟪x, y k⟫ + c k) =
          lam * ((⟪x, y i⟫ + c i) - (⟪x, y j⟫ + c j)) := fun x ↦ by
        have h1 : (⟪x, y i⟫ + c i) - (⟪x, y k⟫ + c k) = ⟪x, y i - y k⟫ + (c i - c k) := by
          rw [inner_sub_right]; ring
        have h2 : (⟪x, y i⟫ + c i) - (⟪x, y j⟫ + c j) = ⟪x, y i - y j⟫ + (c i - c j) := by
          rw [inner_sub_right]; ring
        rw [h1, h2, hy_eq, hc_eq, real_inner_smul_right]; ring
      rcases lt_trichotomy lam 0 with hneg | hzero | hpos
      · obtain ⟨x, hx⟩ :=
          (cellMass_pos_iff_nonempty_openAffinePowerCell hf c hy_mem i).mp (hpos_mass i)
        have h1 : 0 < (⟪x, y i⟫ + c i) - (⟪x, y j⟫ + c j) :=
          sub_pos.mpr (mem_openAffinePowerCell_iff.mp hx j hij.symm)
        have h2 : 0 < (⟪x, y i⟫ + c i) - (⟪x, y k⟫ + c k) :=
          sub_pos.mpr (mem_openAffinePowerCell_iff.mp hx k hik.symm)
        have h3 := hrel x; nlinarith
      · exact hlam_ne0 hzero
      · rcases lt_trichotomy lam 1 with hlt1 | heq1 | hgt1
        · obtain ⟨x, hx⟩ :=
            (cellMass_pos_iff_nonempty_openAffinePowerCell hf c hy_mem k).mp (hpos_mass k)
          have hki : ⟪x, y i⟫ + c i < ⟪x, y k⟫ + c k :=
            mem_openAffinePowerCell_iff.mp hx i hik
          have hkj : ⟪x, y j⟫ + c j < ⟪x, y k⟫ + c k :=
            mem_openAffinePowerCell_iff.mp hx j hjk
          have h3 := hrel x; nlinarith
        · exact hlam_ne1 heq1
        · obtain ⟨x, hx⟩ :=
            (cellMass_pos_iff_nonempty_openAffinePowerCell hf c hy_mem j).mp (hpos_mass j)
          have hji : ⟪x, y i⟫ + c i < ⟪x, y j⟫ + c j :=
            mem_openAffinePowerCell_iff.mp hx i hij
          have hjk' : ⟪x, y k⟫ + c k < ⟪x, y j⟫ + c j :=
            mem_openAffinePowerCell_iff.mp hx k hjk.symm
          have h3 := hrel x; nlinarith

omit [Nontrivial E] in
/-- On a facet $F_{ij} = P_i(c, y) \cap P_j(c, y)$ with $y_i \ne y_j$, a surface integral
against `μHE[d - 1]` converts to a volume integral over `(ℝ ∙ u_{ij})ᗮ`. -/
theorem setIntegral_facet_eq_integral_orth {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E} {i j : Fin N} (hyij : y i ≠ y j)
    (g : E → G) :
    let u : E := ‖y i - y j‖⁻¹ • (y i - y j)
    let t₀ : ℝ := -(c i - c j) / ‖y i - y j‖
    ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j, g x ∂μHE[Module.finrank ℝ E - 1] =
      ∫ z : (ℝ ∙ u)ᗮ,
        (affinePowerCell c y i ∩ affinePowerCell c y j).indicator g (t₀ • u + (z : E)) ∂volume := by
  intro u t₀
  have hnorm_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyij)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hsub : affinePowerCell c y i ∩ affinePowerCell c y j ⊆ {x : E | ⟪x, u⟫ = t₀} := by
    intro x ⟨hi, hj⟩
    have h1 := mem_affinePowerCell_iff.mp hi j
    have h2 := mem_affinePowerCell_iff.mp hj i
    have heq : ⟪x, y i - y j⟫ = -(c i - c j) := by rw [inner_sub_right]; linarith
    rw [Set.mem_ofPred_eq]; dsimp [u, t₀]; rw [real_inner_smul_right, heq, inv_mul_eq_div]
  have hF_meas : MeasurableSet (affinePowerCell c y i ∩ affinePowerCell c y j) :=
    (isClosed_affinePowerCell c y i).measurableSet.inter
      (isClosed_affinePowerCell c y j).measurableSet
  calc
    ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j, g x ∂μHE[Module.finrank ℝ E - 1]
        = ∫ x in {x : E | ⟪x, u⟫ = t₀} ∩ (affinePowerCell c y i ∩ affinePowerCell c y j),
            g x ∂μHE[Module.finrank ℝ E - 1] := by rw [Set.inter_eq_right.mpr hsub]
    _ = ∫ x in {x : E | ⟪x, u⟫ = t₀},
          (affinePowerCell c y i ∩ affinePowerCell c y j).indicator g x
            ∂μHE[Module.finrank ℝ E - 1] := (setIntegral_indicator hF_meas).symm
    _ = ∫ z : (ℝ ∙ u)ᗮ,
          (affinePowerCell c y i ∩ affinePowerCell c y j).indicator g (t₀ • u + (z : E))
            ∂volume := TauCeti.setIntegral_setOf_inner_eq hu_norm t₀ _

omit [Nontrivial E] in
/-- Surface integrability of `x ↦ ‖x‖ ^ k * f x` on a facet `F_{ij}` with `y i ≠ y j`. -/
theorem integrableOn_facet_norm_pow_mul {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f)
    {N : ℕ} (c : Fin N → ℝ) {y : Fin N → E} {i j : Fin N} (hyij : y i ≠ y j) (k : ℕ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ k * f x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
  let u : E := ‖y i - y j‖⁻¹ • (y i - y j)
  let t₀ : ℝ := -(c i - c j) / ‖y i - y j‖
  have hnorm_pos : 0 < ‖y i - y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyij)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hsub : affinePowerCell c y i ∩ affinePowerCell c y j ⊆ {x : E | ⟪x, u⟫ = t₀} := by
    intro x ⟨hi, hj⟩
    have h1 := mem_affinePowerCell_iff.mp hi j
    have h2 := mem_affinePowerCell_iff.mp hj i
    have heq : ⟪x, y i - y j⟫ = -(c i - c j) := by rw [inner_sub_right]; linarith
    rw [Set.mem_ofPred_eq]; dsimp [u, t₀]; rw [real_inner_smul_right, heq, inv_mul_eq_div]
  refine IntegrableOn.mono_set ?_ hsub
  rw [IntegrableOn, TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hu_norm t₀,
    (TauCeti.isometry_smul_add_coe (ν := u) t₀).isClosedEmbedding.measurableEmbedding
      |>.integrable_map_iff]
  obtain ⟨C, α, hC, hα, hbound⟩ := (isSubgaussianPositiveDensity_iff.mp hf).2.2.2
  let M : ℝ := C * (1 + |t₀|) ^ k
  have hdom : Integrable (fun z : (ℝ ∙ u)ᗮ ↦
      M * ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2))) volume :=
    (integrable_orth_poly_exp k hα).const_mul M
  have hcont : Continuous (fun z : (ℝ ∙ u)ᗮ ↦ ‖t₀ • u + (z : E)‖ ^ k * f (t₀ • u + (z : E))) :=
    ((continuous_const.add continuous_subtype_val).norm.pow k).mul
      (hf.continuous.comp (continuous_const.add continuous_subtype_val))
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  change ‖‖t₀ • u + (z : E)‖ ^ k * f (t₀ • u + (z : E))‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k) (hf.nonneg _))]
  have horth : ⟪t₀ • u, (z : E)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2, mul_zero]
  have hpyth : ‖t₀ • u + (z : E)‖ ^ 2 = ‖t₀ • u‖ ^ 2 + ‖(z : E)‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hnorm_ge : ‖(z : E)‖ ^ 2 ≤ ‖t₀ • u + (z : E)‖ ^ 2 := by linarith [sq_nonneg ‖t₀ • u‖]
  have hf_le : f (t₀ • u + (z : E)) ≤ C * Real.exp (-α * ‖(z : E)‖ ^ 2) :=
    (hbound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
  have hnorm_le : ‖t₀ • u + (z : E)‖ ≤ (1 + |t₀|) * (1 + ‖(z : E)‖) := by
    have htri : ‖t₀ • u + (z : E)‖ ≤ |t₀| + ‖(z : E)‖ := by
      calc ‖t₀ • u + (z : E)‖ ≤ ‖t₀ • u‖ + ‖(z : E)‖ := norm_add_le _ _
        _ = |t₀| + ‖(z : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    nlinarith [abs_nonneg t₀, norm_nonneg (z : E)]
  have hpow_le : ‖t₀ • u + (z : E)‖ ^ k ≤ (1 + |t₀|) ^ k * (1 + ‖(z : E)‖) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le k
  calc
    ‖t₀ • u + (z : E)‖ ^ k * f (t₀ • u + (z : E))
      ≤ ((1 + |t₀|) ^ k * (1 + ‖(z : E)‖) ^ k) * (C * Real.exp (-α * ‖(z : E)‖ ^ 2)) :=
        mul_le_mul hpow_le hf_le (hf.nonneg _) (by positivity)
    _ = M * ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by dsimp [M]; ring

/-! ### Explicit Derivative Continuous Linear Maps -/

/-- The coordinate-difference linear map `(q, v) ↦ q i - q j`. -/
private noncomputable def coordDiffFstCLM {N : ℕ} (i j : Fin N) :
    ((Fin N → ℝ) × (Fin N → E)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → E))

/-- The site-difference linear map `(q, v) ↦ v i - v j`. -/
private noncomputable def coordDiffSndCLM {N : ℕ} (i j : Fin N) :
    ((Fin N → ℝ) × (Fin N → E)) →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E) j).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → E))

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private lemma coordDiffFstCLM_apply {N : ℕ} (i j : Fin N) (qv : (Fin N → ℝ) × (Fin N → E)) :
    coordDiffFstCLM (E := E) i j qv = qv.1 i - qv.1 j := rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private lemma coordDiffSndCLM_apply {N : ℕ} (i j : Fin N) (qv : (Fin N → ℝ) × (Fin N → E)) :
    coordDiffSndCLM (E := E) i j qv = qv.2 i - qv.2 j := rfl

/-- The candidate Fréchet derivative continuous linear map for `cellMass f · · i` at `(c, y)`:
built linearly from the scalar facet mass integrals and vector facet moment integrals. -/
noncomputable def cellMassDerivCLM (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i : Fin N) : ((Fin N → ℝ) × (Fin N → E)) →L[ℝ] ℝ :=
  ∑ j ∈ Finset.univ.erase i,
    ((∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
        f x / ‖y i - y j‖ ∂μHE[Module.finrank ℝ E - 1]) • coordDiffFstCLM (E := E) i j +
      (innerSL ℝ (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
        (f x / ‖y i - y j‖) • x ∂μHE[Module.finrank ℝ E - 1])).comp (coordDiffSndCLM (E := E) i j))

omit [Nontrivial E] in
/-- Evaluation formula for `cellMassDerivCLM` matching the boundary-integral directional
derivative formula when `f` is a positive continuous sub-Gaussian density and
`y ∈ distinctSites N E`. -/
theorem cellMassDerivCLM_apply {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) (i : Fin N)
    (qv : (Fin N → ℝ) × (Fin N → E)) :
    cellMassDerivCLM f c y i qv =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          (((qv.1 i - qv.1 j) + ⟪x, qv.2 i - qv.2 j⟫) / ‖y i - y j‖) * f x
            ∂μHE[Module.finrank ℝ E - 1] := by
  have hy_inj : Function.Injective y := mem_distinctSites_iff.mp hy
  rw [cellMassDerivCLM, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  change (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      f x / ‖y i - y j‖ ∂μHE[Module.finrank ℝ E - 1]) * (qv.1 i - qv.1 j) +
    ⟪∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      (f x / ‖y i - y j‖) • x ∂μHE[Module.finrank ℝ E - 1], qv.2 i - qv.2 j⟫ = _
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hyij : y i ≠ y j := hy_inj.ne hji.symm
  have h0 : IntegrableOn (fun x : E ↦ f x / ‖y i - y j‖)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine ((integrableOn_facet_norm_pow_mul hf c hyij 0).const_mul ‖y i - y j‖⁻¹).congr
      (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_mul_inv, mul_comm]
  have h1 : IntegrableOn (fun x : E ↦ (f x / ‖y i - y j‖) • x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine Integrable.mono' ((integrableOn_facet_norm_pow_mul hf c hyij 1).const_mul ‖y i - y j‖⁻¹)
      ((hf.continuous.div_const _).smul continuous_id).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hf.nonneg x) (norm_nonneg _)), pow_one,
      div_eq_mul_inv]
    nlinarith [norm_nonneg x, hf.nonneg x, inv_nonneg.mpr (norm_nonneg (y i - y j))]
  have hinner : ⟪∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      (f x / ‖y i - y j‖) • x ∂μHE[Module.finrank ℝ E - 1], qv.2 i - qv.2 j⟫ =
      ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
        ⟪x, qv.2 i - qv.2 j⟫ * (f x / ‖y i - y j‖) ∂μHE[Module.finrank ℝ E - 1] := by
    have hcomm := (innerSL ℝ (qv.2 i - qv.2 j)).integral_comp_comm h1
    rw [real_inner_comm]
    change (innerSL ℝ (qv.2 i - qv.2 j)) _ = _
    rw [← hcomm]
    refine setIntegral_congr_fun ((isClosed_affinePowerCell c y i).measurableSet.inter
      (isClosed_affinePowerCell c y j).measurableSet) fun x _ ↦ ?_
    change ⟪qv.2 i - qv.2 j, (f x / ‖y i - y j‖) • x⟫ = _
    rw [real_inner_smul_right, real_inner_comm, mul_comm]
  have hint2 : IntegrableOn (fun x : E ↦ ⟪x, qv.2 i - qv.2 j⟫ * (f x / ‖y i - y j‖))
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine ((innerSL ℝ (qv.2 i - qv.2 j)).integrable_comp h1).congr
      (Eventually.of_forall fun x ↦ ?_)
    change ⟪qv.2 i - qv.2 j, (f x / ‖y i - y j‖) • x⟫ = _
    rw [real_inner_smul_right, real_inner_comm, mul_comm]
  rw [hinner, mul_comm (∫ x in _, _ ∂_), ← integral_const_mul,
    ← integral_add (h0.const_mul _) hint2]
  refine setIntegral_congr_fun ((isClosed_affinePowerCell c y i).measurableSet.inter
    (isClosed_affinePowerCell c y j).measurableSet) fun x _ ↦ ?_
  ring

/-- The candidate Fréchet derivative continuous linear map for `cellMoment f · · i` at `(c, y)`:
built linearly from the vector facet moment integrals and rank-one second-moment operators. -/
noncomputable def cellMomentDerivCLM (f : E → ℝ) {N : ℕ} (c : Fin N → ℝ) (y : Fin N → E)
    (i : Fin N) : ((Fin N → ℝ) × (Fin N → E)) →L[ℝ] E :=
  ∑ j ∈ Finset.univ.erase i,
    ((coordDiffFstCLM (E := E) i j).smulRight
        (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          (f x / ‖y i - y j‖) • x ∂μHE[Module.finrank ℝ E - 1]) +
      (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
        (f x / ‖y i - y j‖) • (innerSL ℝ x).smulRight x
          ∂μHE[Module.finrank ℝ E - 1]).comp (coordDiffSndCLM (E := E) i j))

omit [Nontrivial E] in
/-- Evaluation formula for `cellMomentDerivCLM` matching the boundary-integral directional
derivative formula when `f` is a positive continuous sub-Gaussian density and
`y ∈ distinctSites N E`. -/
theorem cellMomentDerivCLM_apply {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ}
    (c : Fin N → ℝ) {y : Fin N → E} (hy : y ∈ distinctSites N E) (i : Fin N)
    (qv : (Fin N → ℝ) × (Fin N → E)) :
    cellMomentDerivCLM f c y i qv =
      ∑ j ∈ Finset.univ.erase i,
        ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
          ((((qv.1 i - qv.1 j) + ⟪x, qv.2 i - qv.2 j⟫) / ‖y i - y j‖) * f x) • x
            ∂μHE[Module.finrank ℝ E - 1] := by
  have hy_inj : Function.Injective y := mem_distinctSites_iff.mp hy
  rw [cellMomentDerivCLM, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  change (qv.1 i - qv.1 j) • (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      (f x / ‖y i - y j‖) • x ∂μHE[Module.finrank ℝ E - 1]) +
    (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      (f x / ‖y i - y j‖) • (innerSL ℝ x).smulRight x ∂μHE[Module.finrank ℝ E - 1])
        (qv.2 i - qv.2 j) = _
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hyij : y i ≠ y j := hy_inj.ne hji.symm
  have h1 : IntegrableOn (fun x : E ↦ (f x / ‖y i - y j‖) • x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine Integrable.mono' ((integrableOn_facet_norm_pow_mul hf c hyij 1).const_mul ‖y i - y j‖⁻¹)
      ((hf.continuous.div_const _).smul continuous_id).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hf.nonneg x) (norm_nonneg _)), pow_one,
      div_eq_mul_inv]
    nlinarith [norm_nonneg x, hf.nonneg x, inv_nonneg.mpr (norm_nonneg (y i - y j))]
  have h2_op : IntegrableOn (fun x : E ↦ (f x / ‖y i - y j‖) • (innerSL ℝ x).smulRight x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    have hcont : Continuous (fun x : E ↦ (f x / ‖y i - y j‖) • (innerSL ℝ x).smulRight x) := by
      have hinner_cont : Continuous (fun x : E ↦ (innerSL ℝ x).smulRight x) := by
        have hcomp : (fun x : E ↦ (innerSL ℝ x).smulRight x) =
            fun x ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x) x := rfl
        rw [hcomp]
        exact (ContinuousLinearMap.smulRightL ℝ E E).isBoundedBilinearMap.continuous.comp
          ((innerSL ℝ).continuous.prodMk continuous_id)
      exact (hf.continuous.div_const _).smul hinner_cont
    refine Integrable.mono' ((integrableOn_facet_norm_pow_mul hf c hyij 2).const_mul ‖y i - y j‖⁻¹)
      hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hf.nonneg x) (norm_nonneg _)),
      ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, div_eq_mul_inv]
    have : ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
    rw [this]; ring_nf; exact le_rfl
  have hS_apply : (∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
      (f x / ‖y i - y j‖) • (innerSL ℝ x).smulRight x ∂μHE[Module.finrank ℝ E - 1])
      (qv.2 i - qv.2 j) =
      ∫ x in affinePowerCell c y i ∩ affinePowerCell c y j,
        (⟪x, qv.2 i - qv.2 j⟫ * (f x / ‖y i - y j‖)) • x ∂μHE[Module.finrank ℝ E - 1] := by
    have hcomm := (ContinuousLinearMap.apply ℝ E (qv.2 i - qv.2 j)).integral_comp_comm h2_op
    change (ContinuousLinearMap.apply ℝ E (qv.2 i - qv.2 j)) _ = _
    rw [← hcomm]
    refine setIntegral_congr_fun ((isClosed_affinePowerCell c y i).measurableSet.inter
      (isClosed_affinePowerCell c y j).measurableSet) fun x _ ↦ ?_
    change (f x / ‖y i - y j‖) • (⟪x, qv.2 i - qv.2 j⟫ • x) = _
    rw [smul_smul, mul_comm]
  have hint2 : IntegrableOn (fun x : E ↦ (⟪x, qv.2 i - qv.2 j⟫ * (f x / ‖y i - y j‖)) • x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] := by
    refine ((ContinuousLinearMap.apply ℝ E (qv.2 i - qv.2 j)).integrable_comp h2_op).congr
      (Eventually.of_forall fun x ↦ ?_)
    change (f x / ‖y i - y j‖) • (⟪x, qv.2 i - qv.2 j⟫ • x) = _
    rw [smul_smul, mul_comm]
  have h1_smul : IntegrableOn (fun x : E ↦ (qv.1 i - qv.1 j) • (f x / ‖y i - y j‖) • x)
      (affinePowerCell c y i ∩ affinePowerCell c y j) μHE[Module.finrank ℝ E - 1] :=
    h1.smul (qv.1 i - qv.1 j)
  rw [hS_apply, ← integral_smul]
  rw [← integral_add (f := fun x : E ↦ (qv.1 i - qv.1 j) • (f x / ‖y i - y j‖) • x)
    (g := fun x : E ↦ (⟪x, qv.2 i - qv.2 j⟫ * (f x / ‖y i - y j‖)) • x) h1_smul hint2]
  refine setIntegral_congr_fun ((isClosed_affinePowerCell c y i).measurableSet.inter
    (isClosed_affinePowerCell c y j).measurableSet) fun x _ ↦ ?_
  rw [smul_smul, ← add_smul]
  congr 1; ring

/-! ### Continuity of `cellMassDerivCLM` and `cellMomentDerivCLM` on $\Omega_N$ -/

omit [Nontrivial E] in
/-- For a fixed continuous vector-valued integrand `ψ : E → G` with polynomial bound
`‖ψ x‖ ≤ Cψ * (1 + ‖x‖) ^ k`, the facet integral
`(c, y) ↦ ∫_{P_i(c,y) ∩ P_j(c,y)} (f x / ‖y_i - y_j‖) • ψ x dμHE[d-1]`
is continuous on `posMassConfigs f N` for `i ≠ j`. -/
private lemma continuousAt_facet_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {ψ : E → G} (hψ_cont : Continuous ψ) {k : ℕ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_bd : ∀ x : E, ‖ψ x‖ ≤ Cψ * (1 + ‖x‖) ^ k)
    {p₀ : (Fin N → ℝ) × (Fin N → E)} (hp₀ : p₀ ∈ posMassConfigs f N) :
    ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
        ∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
          (f x / ‖p.2 i - p.2 j‖) • ψ x ∂μHE[Module.finrank ℝ E - 1]) p₀ := by
  rcases p₀ with ⟨c₀, y₀⟩
  have hy₀ : Function.Injective y₀ := mem_distinctSites_iff.mp (mem_posMassConfigs_iff.mp hp₀).1
  have hne₀ : y₀ i - y₀ j ≠ 0 := sub_ne_zero.mpr (hy₀.ne hij)
  have hnorm₀ : 0 < ‖y₀ i - y₀ j‖ := norm_pos_iff.mpr hne₀
  let u₀ : E := ‖y₀ i - y₀ j‖⁻¹ • (y₀ i - y₀ j)
  have hu₀ : ‖u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm₀.le),
      inv_mul_cancel₀ hnorm₀.ne']
  let denom (p : (Fin N → ℝ) × (Fin N → E)) : ℝ := ⟪u₀, p.2 i - p.2 j⟫
  let tMap (p : (Fin N → ℝ) × (Fin N → E)) (z : (ℝ ∙ u₀)ᗮ) : ℝ :=
    -(p.1 i - p.1 j + ⟪(z : E), p.2 i - p.2 j⟫) / denom p
  let xMap (p : (Fin N → ℝ) × (Fin N → E)) (z : (ℝ ∙ u₀)ᗮ) : E :=
    tMap p z • u₀ + (z : E)
  have hdenom₀ : denom (c₀, y₀) = ‖y₀ i - y₀ j‖ := by
    dsimp [denom, u₀]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hnorm₀.ne']
  have hdenom_cont : Continuous denom :=
    continuous_const.inner (((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply j).comp continuous_snd))
  have hdiff_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → E) ↦ ‖p.2 i - p.2 j‖) :=
    (((continuous_apply i).comp continuous_snd).sub ((continuous_apply j).comp continuous_snd)).norm
  have hcdiff_cont : Continuous (fun p : (Fin N → ℝ) × (Fin N → E) ↦ |p.1 i - p.1 j|) :=
    (((continuous_apply i).comp continuous_fst).sub ((continuous_apply j).comp continuous_fst)).abs
  have hU1 : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀), ‖y₀ i - y₀ j‖ / 2 < denom p :=
    (isOpen_lt continuous_const hdenom_cont).mem_nhds
      (by change ‖y₀ i - y₀ j‖ / 2 < denom (c₀, y₀); linarith)
  have hU2 : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀), ‖p.2 i - p.2 j‖ < 2 * ‖y₀ i - y₀ j‖ :=
    (isOpen_lt hdiff_cont continuous_const).mem_nhds
      (by change ‖y₀ i - y₀ j‖ < 2 * ‖y₀ i - y₀ j‖; linarith)
  have hU3 : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀), |p.1 i - p.1 j| < |c₀ i - c₀ j| + 1 :=
    (isOpen_lt hcdiff_cont continuous_const).mem_nhds
      (by change |c₀ i - c₀ j| < |c₀ i - c₀ j| + 1; linarith)
  have hU : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀),
      ‖y₀ i - y₀ j‖ / 2 < denom p ∧
      ‖p.2 i - p.2 j‖ < 2 * ‖y₀ i - y₀ j‖ ∧
      |p.1 i - p.1 j| < |c₀ i - c₀ j| + 1 := hU1.and (hU2.and hU3)
  have hchange : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀),
      (∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
          (f x / ‖p.2 i - p.2 j‖) • ψ x ∂μHE[Module.finrank ℝ E - 1]) =
        ∫ z : (ℝ ∙ u₀)ᗮ,
          (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
            (fun x ↦ (f x / denom p) • ψ x) (xMap p z) ∂volume := by
    filter_upwards [hU] with p ⟨hdp, _, _⟩
    have hdp_pos : 0 < denom p := lt_trans (half_pos hnorm₀) hdp
    have hnp_ne : p.2 i - p.2 j ≠ 0 := by intro h0; simp [denom, h0] at hdp_pos
    have hnp_pos : 0 < ‖p.2 i - p.2 j‖ := norm_pos_iff.mpr hnp_ne
    let up : E := ‖p.2 i - p.2 j‖⁻¹ • (p.2 i - p.2 j)
    let tp : ℝ := -(p.1 i - p.1 j) / ‖p.2 i - p.2 j‖
    have hup : ‖up‖ = 1 := by
      dsimp [up]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnp_pos.le),
        inv_mul_cancel₀ hnp_pos.ne']
    rw [setIntegral_facet_eq_integral_orth p.1 (sub_ne_zero.mp hnp_ne)]
    have hu₀up_pos : 0 < ⟪u₀, up⟫ := by
      dsimp [up]; rw [real_inner_smul_right]; exact mul_pos (inv_pos.mpr hnp_pos) hdp_pos
    let w₀_vec : E := tp • (⟪u₀, up⟫⁻¹ • u₀ - up)
    have hw₀_mem : w₀_vec ∈ (ℝ ∙ up)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp [w₀_vec]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hup, one_pow, inv_mul_cancel₀ hu₀up_pos.ne', sub_self, mul_zero]
    let w₀ : (ℝ ∙ up)ᗮ := ⟨w₀_vec, hw₀_mem⟩
    have hxMap_eq : ∀ w : (ℝ ∙ up)ᗮ,
        xMap p ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (w : E)) =
          tp • up + ((w + w₀ : (ℝ ∙ up)ᗮ) : E) := by
      intro w
      have hw_orth : ⟪(w : E), p.2 i - p.2 j⟫ = 0 := by
        have h1 : ⟪(w : E), up⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
        have h2 : p.2 i - p.2 j = ‖p.2 i - p.2 j‖ • up := by
          dsimp [up]; rw [smul_smul, mul_inv_cancel₀ hnp_pos.ne', one_smul]
        rw [h2, real_inner_smul_right, h1, mul_zero]
      have hπ₀_coe : (ℝ ∙ u₀)ᗮ.starProjection (w : E) = (w : E) - ⟪(w : E), u₀⟫ • u₀ := by
        have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ u₀) (w : E)
        have hspan : (ℝ ∙ u₀).starProjection (w : E) = ⟪u₀, (w : E)⟫ • u₀ := by
          rw [Submodule.starProjection_singleton, hu₀, one_pow, RCLike.ofReal_one, div_one]
        rw [eq_sub_of_add_eq' hsum, hspan, real_inner_comm]
      have htMap_eq : tMap p ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (w : E)) =
          -(p.1 i - p.1 j) / denom p + ⟪(w : E), u₀⟫ := by
        dsimp [tMap]
        rw [hπ₀_coe, inner_sub_left, hw_orth, zero_sub, real_inner_smul_left]
        have : ⟪u₀, p.2 i - p.2 j⟫ = denom p := rfl
        rw [this]; field_simp [hdp_pos.ne']; ring
      have hbase : (-(p.1 i - p.1 j) / denom p) • u₀ = tp • up + w₀_vec := by
        have hdp_eq : denom p = ‖p.2 i - p.2 j‖ * ⟪u₀, up⟫ := by
          dsimp [up, denom]; rw [real_inner_smul_right]; field_simp [hnp_pos.ne']
        have hcoef : -(p.1 i - p.1 j) / denom p = tp * ⟪u₀, up⟫⁻¹ := by
          dsimp [tp]; rw [hdp_eq]; field_simp [hnp_pos.ne', hu₀up_pos.ne']
        dsimp [w₀_vec]
        rw [smul_sub, add_sub_cancel, hcoef, mul_smul]
      dsimp [xMap]
      rw [htMap_eq, hπ₀_coe, add_smul, hbase]
      change tp • up + w₀_vec + ⟪(w : E), u₀⟫ • u₀ + ((w : E) - ⟪(w : E), u₀⟫ • u₀) =
        tp • up + ((w : E) + w₀_vec)
      abel
    let H : (ℝ ∙ u₀)ᗮ → G := fun z ↦
      (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
        (fun x ↦ (f x / denom p) • ψ x) (xMap p z)
    change ∫ w : (ℝ ∙ up)ᗮ,
        (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
          (fun x ↦ (f x / ‖p.2 i - p.2 j‖) • ψ x) (tp • up + (w : E)) ∂volume =
      ∫ z : (ℝ ∙ u₀)ᗮ, H z ∂volume
    rw [integral_orth_eq_inner_smul_integral_proj hu₀ hup hu₀up_pos H, ← integral_smul]
    have htrans : ∫ w : (ℝ ∙ up)ᗮ,
          ⟪u₀, up⟫ • H ((ℝ ∙ u₀)ᗮ.orthogonalProjectionOnto (w : E)) ∂volume =
        ∫ w : (ℝ ∙ up)ᗮ,
          (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
            (fun x ↦ (f x / ‖p.2 i - p.2 j‖) • ψ x) (tp • up + ((w + w₀ : (ℝ ∙ up)ᗮ) : E))
          ∂volume := by
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp [H]
      rw [hxMap_eq w]
      by_cases hx : tp • up + ((w + w₀ : (ℝ ∙ up)ᗮ) : E) ∈
          affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j
      · have hx' : tp • up + ((w : E) + (w₀ : E)) ∈
            affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j := by
          simpa [Submodule.coe_add] using hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', Submodule.coe_add, smul_smul]
        congr 1
        have hdp_eq : denom p = ‖p.2 i - p.2 j‖ * ⟪u₀, up⟫ := by
          dsimp [up, denom]; rw [real_inner_smul_right]; field_simp [hnp_pos.ne']
        rw [hdp_eq]; field_simp [hnp_pos.ne', hu₀up_pos.ne']
      · have hx' : tp • up + ((w : E) + (w₀ : E)) ∉
            affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j := by
          simpa [Submodule.coe_add] using hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', smul_zero]
    rw [htrans]
    exact (integral_add_right_eq_self (fun w : (ℝ ∙ up)ᗮ ↦
      (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
        (fun x ↦ (f x / ‖p.2 i - p.2 j‖) • ψ x) (tp • up + (w : E))) w₀).symm
  rw [ContinuousAt]
  have hval₀ : (∫ x in affinePowerCell c₀ y₀ i ∩ affinePowerCell c₀ y₀ j,
      (f x / ‖y₀ i - y₀ j‖) • ψ x ∂μHE[Module.finrank ℝ E - 1]) =
      ∫ z : (ℝ ∙ u₀)ᗮ,
        (affinePowerCell c₀ y₀ i ∩ affinePowerCell c₀ y₀ j).indicator
          (fun x ↦ (f x / denom (c₀, y₀)) • ψ x) (xMap (c₀, y₀) z) ∂volume :=
    hchange.self_of_nhds
  rw [hval₀]
  refine Filter.Tendsto.congr' (hchange.mono fun _ h ↦ h.symm) ?_
  obtain ⟨C, α, hC, hα, hbound⟩ := (isSubgaussianPositiveDensity_iff.mp hf).2.2.2
  let A₀ : ℝ := (|c₀ i - c₀ j| + 1) / (‖y₀ i - y₀ j‖ / 2)
  have hA₀ : 0 ≤ A₀ := by positivity
  let Mdom : ℝ := (C / (‖y₀ i - y₀ j‖ / 2)) * Cψ * (1 + A₀ + 5) ^ k
  have hMdom_nn : 0 ≤ Mdom := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : (ℝ ∙ u₀)ᗮ ↦ Mdom * ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2))) ?_ ?_
    ((integrable_orth_poly_exp k hα).const_mul Mdom) ?_
  · filter_upwards [hU] with p _
    have hx_cont : Continuous (xMap p) := by
      have ht_cont : Continuous (tMap p) :=
        ((continuous_const.add (continuous_subtype_val.inner continuous_const)).neg).div_const _
      exact (ht_cont.smul continuous_const).add continuous_subtype_val
    have hmeas_set : MeasurableSet (xMap p ⁻¹'
        (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j)) :=
      ((isClosed_affinePowerCell p.1 p.2 i).inter (isClosed_affinePowerCell p.1 p.2 j)).preimage
        hx_cont |>.measurableSet
    have hfun_cont : Continuous (fun z : (ℝ ∙ u₀)ᗮ ↦ (f (xMap p z) / denom p) • ψ (xMap p z)) :=
      ((hf.continuous.comp hx_cont).div_const _).smul (hψ_cont.comp hx_cont)
    have hind : (fun z : (ℝ ∙ u₀)ᗮ ↦
          (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j).indicator
            (fun x ↦ (f x / denom p) • ψ x) (xMap p z)) =
        (xMap p ⁻¹' (affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j)).indicator
          (fun z ↦ (f (xMap p z) / denom p) • ψ (xMap p z)) := by
      ext z
      by_cases h : xMap p z ∈ affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun hp ↦ h (Set.mem_preimage.mp hp))]
    rw [hind]
    exact hfun_cont.aestronglyMeasurable.indicator hmeas_set
  · filter_upwards [hU] with p ⟨hdp, hnp, hcd⟩
    refine Eventually.of_forall fun z ↦ ?_
    have hdp_pos : 0 < denom p := lt_trans (half_pos hnorm₀) hdp
    by_cases hx : xMap p z ∈ affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j
    · rw [Set.indicator_of_mem hx, norm_smul,
        Real.norm_of_nonneg (div_nonneg (hf.nonneg _) hdp_pos.le)]
      have horth : ⟪tMap p z • u₀, (z : E)⟫ = 0 := by
        rw [real_inner_smul_left, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2, mul_zero]
      have hpyth : ‖xMap p z‖ ^ 2 = ‖tMap p z • u₀‖ ^ 2 + ‖(z : E)‖ ^ 2 := by
        dsimp [xMap]; rw [norm_add_sq_real, horth, mul_zero, add_zero]
      have hnorm_ge : ‖(z : E)‖ ^ 2 ≤ ‖xMap p z‖ ^ 2 := by linarith [sq_nonneg ‖tMap p z • u₀‖]
      have hf_le : f (xMap p z) ≤ C * Real.exp (-α * ‖(z : E)‖ ^ 2) :=
        (hbound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
      have hdiv_le : f (xMap p z) / denom p ≤
          (C / (‖y₀ i - y₀ j‖ / 2)) * Real.exp (-α * ‖(z : E)‖ ^ 2) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) hf_le (half_pos hnorm₀) hdp.le
      have ht_le : |tMap p z| ≤ A₀ + 4 * ‖(z : E)‖ := by
        dsimp [tMap, A₀]
        rw [abs_div, abs_neg, abs_of_pos hdp_pos]
        have hnum : |p.1 i - p.1 j + ⟪(z : E), p.2 i - p.2 j⟫| ≤
            (|c₀ i - c₀ j| + 1) + (2 * ‖y₀ i - y₀ j‖) * ‖(z : E)‖ := by
          have h1 := abs_add_le (p.1 i - p.1 j) ⟪(z : E), p.2 i - p.2 j⟫
          have h2 : |⟪(z : E), p.2 i - p.2 j⟫| ≤ ‖(z : E)‖ * ‖p.2 i - p.2 j‖ :=
            abs_real_inner_le_norm _ _
          nlinarith [norm_nonneg (z : E)]
        have hstep : |p.1 i - p.1 j + ⟪(z : E), p.2 i - p.2 j⟫| / denom p ≤
            ((|c₀ i - c₀ j| + 1) + 2 * ‖y₀ i - y₀ j‖ * ‖(z : E)‖) / (‖y₀ i - y₀ j‖ / 2) :=
          div_le_div₀ (by positivity) hnum (half_pos hnorm₀) hdp.le
        have hrhs : ((|c₀ i - c₀ j| + 1) + 2 * ‖y₀ i - y₀ j‖ * ‖(z : E)‖) / (‖y₀ i - y₀ j‖ / 2) =
            (|c₀ i - c₀ j| + 1) / (‖y₀ i - y₀ j‖ / 2) + 4 * ‖(z : E)‖ := by
          field_simp [hnorm₀.ne']; ring
        linarith
      have hx_le : 1 + ‖xMap p z‖ ≤ (1 + A₀ + 5) * (1 + ‖(z : E)‖) := by
        have htri : ‖xMap p z‖ ≤ |tMap p z| + ‖(z : E)‖ := by
          dsimp [xMap]
          calc ‖tMap p z • u₀ + (z : E)‖ ≤ ‖tMap p z • u₀‖ + ‖(z : E)‖ := norm_add_le _ _
            _ = |tMap p z| + ‖(z : E)‖ := by rw [norm_smul, Real.norm_eq_abs, hu₀, mul_one]
        nlinarith [norm_nonneg (z : E), hA₀]
      have hψ_le : ‖ψ (xMap p z)‖ ≤ Cψ * ((1 + A₀ + 5) ^ k * (1 + ‖(z : E)‖) ^ k) := by
        calc ‖ψ (xMap p z)‖ ≤ Cψ * (1 + ‖xMap p z‖) ^ k := hψ_bd _
          _ ≤ Cψ * ((1 + A₀ + 5) * (1 + ‖(z : E)‖)) ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx_le k) hCψ
          _ = Cψ * ((1 + A₀ + 5) ^ k * (1 + ‖(z : E)‖) ^ k) := by rw [mul_pow]
      calc
        f (xMap p z) / denom p * ‖ψ (xMap p z)‖
          ≤ ((C / (‖y₀ i - y₀ j‖ / 2)) * Real.exp (-α * ‖(z : E)‖ ^ 2)) *
              (Cψ * ((1 + A₀ + 5) ^ k * (1 + ‖(z : E)‖) ^ k)) :=
            mul_le_mul hdiv_le hψ_le (norm_nonneg _) (by positivity)
        _ = Mdom * ((1 + ‖(z : E)‖) ^ k * Real.exp (-α * ‖(z : E)‖ ^ 2)) := by dsimp [Mdom]; ring
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg hMdom_nn (mul_nonneg (pow_nonneg (by positivity) k) (Real.exp_pos _).le)
  · have hnull : volume (⋃ (k : Fin N) (_ : k ≠ i) (_ : k ≠ j),
        {z : (ℝ ∙ u₀)ᗮ | ⟪xMap (c₀, y₀) z, y₀ i - y₀ k⟫ + (c₀ i - c₀ k) = 0}) = 0 := by
      refine measure_iUnion_null fun k ↦ measure_iUnion_null fun hki ↦
        measure_iUnion_null fun hkj ↦ ?_
      have hridge := volume_orth_ridge_eq_zero hf hp₀ hij hki.symm hkj.symm
      convert hridge using 2
      ext z
      simp only [Set.mem_ofPred_eq, xMap, tMap, hdenom₀]
      have hz_orth : ⟪(z : E), y₀ i - y₀ j⟫ = 0 := by
        have h1 : ⟪(z : E), u₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
        have h2 : y₀ i - y₀ j = ‖y₀ i - y₀ j‖ • u₀ := by
          dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hnorm₀.ne', one_smul]
        rw [h2, real_inner_smul_right, h1, mul_zero]
      rw [hz_orth, add_zero]
      rfl
    have hae : ∀ᵐ z : (ℝ ∙ u₀)ᗮ ∂volume,
        ∀ k : Fin N, k ≠ i → k ≠ j → ⟪xMap (c₀, y₀) z, y₀ i - y₀ k⟫ + (c₀ i - c₀ k) ≠ 0 := by
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro z hz
      simp only [Set.mem_ofPred_eq, not_forall, Classical.not_not] at hz
      obtain ⟨k, hki, hkj, heq⟩ := hz
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hki, Set.mem_iUnion.mpr ⟨hkj, heq⟩⟩⟩
    filter_upwards [hae] with z hz
    have hxMap_cont : ContinuousAt (fun p ↦ xMap p z) (c₀, y₀) := by
      have ht_cont : ContinuousAt (fun p ↦ tMap p z) (c₀, y₀) := by
        refine ContinuousAt.div ?_ hdenom_cont.continuousAt (by rw [hdenom₀]; exact hnorm₀.ne')
        exact (((((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply j).comp continuous_fst)).add
          (continuous_const.inner (((continuous_apply i).comp continuous_snd).sub
            ((continuous_apply j).comp continuous_snd)))).neg).continuousAt
      exact (ht_cont.smul continuousAt_const).add continuousAt_const
    have hval_cont : ContinuousAt (fun p ↦ (f (xMap p z) / denom p) • ψ (xMap p z)) (c₀, y₀) :=
      (((hf.continuous.continuousAt.comp hxMap_cont).div hdenom_cont.continuousAt
        (by rw [hdenom₀]; exact hnorm₀.ne')).smul (hψ_cont.continuousAt.comp hxMap_cont))
    have hon_plane : ∀ p : (Fin N → ℝ) × (Fin N → E), denom p ≠ 0 →
        ⟪xMap p z, p.2 i⟫ + p.1 i = ⟪xMap p z, p.2 j⟫ + p.1 j := fun p hdp ↦ by
      have h1 : ⟪xMap p z, p.2 i - p.2 j⟫ + (p.1 i - p.1 j) = 0 := by
        dsimp [xMap, tMap]
        rw [inner_add_left, real_inner_smul_left]
        have : ⟪u₀, p.2 i - p.2 j⟫ = denom p := rfl
        rw [this, div_mul_cancel₀ _ hdp]; ring
      rw [inner_sub_right] at h1; linarith
    by_cases hmem : xMap (c₀, y₀) z ∈ affinePowerCell c₀ y₀ i ∩ affinePowerCell c₀ y₀ j
    · have hstrict : ∀ k : Fin N, k ≠ i → k ≠ j →
          ⟪xMap (c₀, y₀) z, y₀ k⟫ + c₀ k < ⟪xMap (c₀, y₀) z, y₀ i⟫ + c₀ i := fun k hki hkj ↦ by
        have hle := mem_affinePowerCell_iff.mp hmem.1 k
        refine lt_of_le_of_ne hle fun heq ↦ hz k hki hkj ?_
        rw [inner_sub_right]; linarith
      have hev : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀),
          xMap p z ∈ affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j := by
        have hall : ∀ k : Fin N, ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀),
            ⟪xMap p z, p.2 k⟫ + p.1 k ≤ ⟪xMap p z, p.2 i⟫ + p.1 i := fun k ↦ by
          by_cases hki : k = i
          · subst hki; exact Eventually.of_forall fun _ ↦ le_rfl
          · by_cases hkj : k = j
            · subst hkj
              filter_upwards [hU] with p ⟨hdp, _, _⟩
              exact (hon_plane p (lt_trans (half_pos hnorm₀) hdp).ne').symm.le
            · have hcont_k : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
                  (⟪xMap p z, p.2 i⟫ + p.1 i) - (⟪xMap p z, p.2 k⟫ + p.1 k)) (c₀, y₀) :=
                ((hxMap_cont.inner ((continuous_apply i).comp continuous_snd).continuousAt).add
                  ((continuous_apply i).comp continuous_fst).continuousAt).sub
                ((hxMap_cont.inner ((continuous_apply k).comp continuous_snd).continuousAt).add
                  ((continuous_apply k).comp continuous_fst).continuousAt)
              filter_upwards [hcont_k.eventually (Ioi_mem_nhds (sub_pos.mpr (hstrict k hki hkj)))]
                with p hp
              linarith
        filter_upwards [hU, Filter.eventually_all.mpr hall] with p ⟨hdp, _, _⟩ hpi
        have hpl := hon_plane p (lt_trans (half_pos hnorm₀) hdp).ne'
        exact ⟨mem_affinePowerCell_iff.mpr hpi,
          mem_affinePowerCell_iff.mpr fun k ↦ hpl ▸ hpi k⟩
      rw [Set.indicator_of_mem hmem]
      refine hval_cont.tendsto.congr' ?_
      filter_upwards [hev] with p hp
      exact (Set.indicator_of_mem hp (fun x ↦ (f x / denom p) • ψ x)).symm
    · have hpl₀ := hon_plane (c₀, y₀) (by rw [hdenom₀]; exact hnorm₀.ne')
      have hnot_i : xMap (c₀, y₀) z ∉ affinePowerCell c₀ y₀ i := fun hi ↦
        hmem ⟨hi, mem_affinePowerCell_iff.mpr fun k ↦ hpl₀ ▸ mem_affinePowerCell_iff.mp hi k⟩
      simp only [mem_affinePowerCell_iff, not_forall, not_le] at hnot_i
      obtain ⟨k, hk⟩ := hnot_i
      have hcont_k : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
          (⟪xMap p z, p.2 k⟫ + p.1 k) - (⟪xMap p z, p.2 i⟫ + p.1 i)) (c₀, y₀) :=
        ((hxMap_cont.inner ((continuous_apply k).comp continuous_snd).continuousAt).add
          ((continuous_apply k).comp continuous_fst).continuousAt).sub
        ((hxMap_cont.inner ((continuous_apply i).comp continuous_snd).continuousAt).add
          ((continuous_apply i).comp continuous_fst).continuousAt)
      have hev : ∀ᶠ p : (Fin N → ℝ) × (Fin N → E) in 𝓝 (c₀, y₀),
          xMap p z ∉ affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j := by
        filter_upwards [hcont_k.eventually (Ioi_mem_nhds (sub_pos.mpr hk))] with p hp hpi
        have := mem_affinePowerCell_iff.mp hpi.1 k
        linarith
      rw [Set.indicator_of_notMem hmem]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with p hp
      exact (Set.indicator_of_notMem hp (fun x ↦ (f x / denom p) • ψ x)).symm

private lemma continuousAt_finset_sum' {X Y ι : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {s : Finset ι} {F : ι → X → Y} {x : X}
    (hF : ∀ i ∈ s, ContinuousAt (F i) x) :
    ContinuousAt (fun p ↦ ∑ i ∈ s, F i p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

omit [Nontrivial E] in
/-- `cellMassDerivCLM` is continuous on `posMassConfigs f N`. -/
theorem continuousOn_cellMassDerivCLM {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMassDerivCLM f p.1 p.2 i)
      (posMassConfigs f N) := by
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  unfold cellMassDerivCLM
  refine continuousAt_finset_sum' fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have ha : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
      ∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
        f x / ‖p.2 i - p.2 j‖ ∂μHE[Module.finrank ℝ E - 1]) p₀ := by
    simpa [smul_eq_mul, mul_one] using continuousAt_facet_integral hf hij
      (ψ := fun _ : E ↦ (1 : ℝ)) continuous_const (k := 0) (Cψ := 1) zero_le_one
      (fun _ ↦ by simp) hp₀
  have hb : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
      ∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
        (f x / ‖p.2 i - p.2 j‖) • x ∂μHE[Module.finrank ℝ E - 1]) p₀ :=
    continuousAt_facet_integral hf hij (ψ := fun x : E ↦ x) continuous_id (k := 1) (Cψ := 1)
      zero_le_one (fun x ↦ by rw [one_mul, pow_one]; linarith) hp₀
  refine (ha.smul continuousAt_const).add ?_
  have hcomp_cont : Continuous (fun v : E ↦ (innerSL ℝ v).comp (coordDiffSndCLM (E := E) i j)) :=
    ((ContinuousLinearMap.compL ℝ ((Fin N → ℝ) × (Fin N → E)) E ℝ).flip _).continuous.comp
      (innerSL ℝ).continuous
  exact hcomp_cont.continuousAt.comp hb

omit [Nontrivial E] in
/-- `cellMomentDerivCLM` is continuous on `posMassConfigs f N`. -/
theorem continuousOn_cellMomentDerivCLM {f : E → ℝ} (hf : IsSubgaussianPositiveDensity f) (N : ℕ)
    (i : Fin N) :
    ContinuousOn (fun p : (Fin N → ℝ) × (Fin N → E) ↦ cellMomentDerivCLM f p.1 p.2 i)
      (posMassConfigs f N) := by
  intro p₀ hp₀
  refine ContinuousAt.continuousWithinAt ?_
  unfold cellMomentDerivCLM
  refine continuousAt_finset_sum' fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hb : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
      ∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
        (f x / ‖p.2 i - p.2 j‖) • x ∂μHE[Module.finrank ℝ E - 1]) p₀ :=
    continuousAt_facet_integral hf hij (ψ := fun x : E ↦ x) continuous_id (k := 1) (Cψ := 1)
      zero_le_one (fun x ↦ by rw [one_mul, pow_one]; linarith) hp₀
  have hS : ContinuousAt (fun p : (Fin N → ℝ) × (Fin N → E) ↦
      ∫ x in affinePowerCell p.1 p.2 i ∩ affinePowerCell p.1 p.2 j,
        (f x / ‖p.2 i - p.2 j‖) • (innerSL ℝ x).smulRight x ∂μHE[Module.finrank ℝ E - 1]) p₀ := by
    have hψ_cont : Continuous (fun x : E ↦ (innerSL ℝ x).smulRight x) := by
      have hcomp : (fun x : E ↦ (innerSL ℝ x).smulRight x) =
          fun x ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x) x := rfl
      rw [hcomp]
      exact (ContinuousLinearMap.smulRightL ℝ E E).isBoundedBilinearMap.continuous.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
    exact continuousAt_facet_integral (G := E →L[ℝ] E) hf hij hψ_cont (k := 2) (Cψ := 1)
      zero_le_one (fun x ↦ by
        rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, one_mul]
        nlinarith [norm_nonneg x]) hp₀
  have hsmul_cont : Continuous (fun b : E ↦ (coordDiffFstCLM (E := E) i j).smulRight b) :=
    (ContinuousLinearMap.smulRightL ℝ ((Fin N → ℝ) × (Fin N → E)) E _).continuous
  have hcomp_cont : Continuous (fun S : E →L[ℝ] E ↦ S.comp (coordDiffSndCLM (E := E) i j)) :=
    ((ContinuousLinearMap.compL ℝ ((Fin N → ℝ) × (Fin N → E)) E E).flip _).continuous
  exact (hsmul_cont.continuousAt.comp hb).add (hcomp_cont.continuousAt.comp hS)

end MeasureTheory
