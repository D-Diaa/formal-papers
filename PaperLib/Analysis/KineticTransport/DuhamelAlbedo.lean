/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.HalfSpaceReflection

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fredholm.SelfAdjoint
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Turn-Angle Full Kernel and Duhamel Albedo Compactness

Full kernel, orthogonal range, Dirichlet-form coercivity, and zero-mean invertibility of
`I - turnAngleOp` on `L²(S^{n-1})` (`2 ≤ n`), together with boundedness, continuity, and
Arzelà–Ascoli compactness of Duhamel half-space outgoing trace operators.

## Main declarations

- Turn-angle full kernel & Dirichlet form (`2 ≤ n`):
  `ker_one_sub_turnAngleOp_eq_span_const`, `range_one_sub_turnAngleOp_eq_ortho`,
  `mem_range_one_sub_turnAngleOp_iff`, `existsUnique_one_sub_turnAngleOp_eq_of_integral_eq_zero`,
  `ker_one_sub_turnAngleOp_dim_one_ne_span`, `integral_mul_sub_turnAngleFun_nonneg`,
  `integral_mul_sub_turnAngleFun_eq_zero_iff`.
- Duhamel outgoing trace & Arzelà–Ascoli compactness:
  `duhamelOutgoingFun`, `norm_duhamelOutgoingFun_le`, `continuousOn_duhamelOutgoingFun`,
  `isCompactOperator_duhamelOutgoingOp`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace KineticTransport

/-! ### 1. Full kernel, Dirichlet form, and orthogonal inverse of `I - turnAngleOp` -/

private theorem chordal_norm_mem_Icc {n : ℕ} (u v : UnitSphere n) :
    ‖u.1 - v.1‖ ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨norm_nonneg _, (norm_sub_le u.1 v.1).trans
    (by rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2]; norm_num)⟩

private theorem exists_ortho_unit {n : ℕ} (hn : 2 ≤ n) (v : UnitSphere n) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ⟪v.1, w⟫_ℝ = 0 := by
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hv0 : v.1 ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hdim : 0 < Module.finrank ℝ (Submodule.span ℝ {v.1})ᗮ := by
    have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v.1})
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hv0] at htot
    omega
  have : Nontrivial (Submodule.span ℝ {v.1})ᗮ := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨⟨w₀, hw₀⟩, hw₀_ne⟩ := exists_ne (0 : (Submodule.span ℝ {v.1})ᗮ)
  refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hw₀_ne (Subtype.ext h))]
  · rw [inner_smul_right, hw₀ v.1 (Submodule.subset_span (Set.mem_singleton v.1)), mul_zero]

private theorem sphereMeasure_singleton_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : UnitSphere n) :
    sphereMeasure n {x} = 0 := by
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_ortho_unit hn x
  exact measure_mono_null (Set.singleton_subset_iff.mpr (mem_equatorSet_iff.mpr hw_orth))
    (sphereMeasure_equator_eq_zero fun h ↦ by simp [h] at hw_norm)

private theorem exists_unitSphere_chordal_eq {n : ℕ} (hn : 2 ≤ n) (v₀ : UnitSphere n)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 2) :
    ∃ u₀ : UnitSphere n, ‖u₀.1 - v₀.1‖ = r₀ := by
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_ortho_unit hn v₀
  have hv_norm : ‖v₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp v₀.2
  let a : ℝ := 1 - r₀ ^ 2 / 2; let b : ℝ := r₀ * √(1 - r₀ ^ 2 / 4)
  have hrad_nn : 0 ≤ 1 - r₀ ^ 2 / 4 := by nlinarith [hr₀.1, hr₀.2]
  let u : EuclideanSpace ℝ (Fin n) := a • v₀.1 + b • w
  have hu_norm : ‖u‖ = 1 := by
    nlinarith [norm_nonneg u, show ‖u‖ ^ 2 = 1 by
      rw [norm_add_sq_real, norm_smul, norm_smul, hv_norm, hw_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        hw_orth, mul_zero, mul_zero, mul_zero, add_zero]
      simp only [a, b, mul_pow, Real.sq_sqrt hrad_nn]; ring]
  refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩, ?_⟩
  nlinarith [norm_nonneg (u - v₀.1), hr₀.1, show ‖u - v₀.1‖ ^ 2 = r₀ ^ 2 by
    rw [show u - v₀.1 = (a - 1) • v₀.1 + b • w by simp only [u, sub_smul, one_smul]; abel,
      norm_add_sq_real, norm_smul, norm_smul, hv_norm, hw_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      hw_orth, mul_zero, mul_zero, mul_zero, add_zero]
    simp only [a, b, mul_pow, Real.sq_sqrt hrad_nn]; ring]

private theorem integrable_sphere {n : ℕ} {f : UnitSphere n → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem exists_chordal_pos_Ioo {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 2, 0 < ℓ r₀ := by
  by_contra hall; push Not at hall
  let e₀ : UnitSphere n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  let neg_e₀ : UnitSphere n := ⟨-EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hae : (fun u : UnitSphere n ↦ ℓ ‖u.1 - e₀.1‖) =ᵐ[sphereMeasure n] fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_) (measure_union_null
      (sphereMeasure_singleton_eq_zero hn e₀) (sphereMeasure_singleton_eq_zero hn neg_e₀))
    rw [Set.mem_ofPred_eq] at hu; by_contra hmem
    simp only [mem_union, mem_singleton_iff, not_or] at hmem
    have hgt0 : 0 < ‖u.1 - e₀.1‖ := norm_sub_pos_iff.mpr fun h ↦ hmem.1 (Subtype.ext h)
    have hlt2 : ‖u.1 - e₀.1‖ < 2 := lt_of_le_of_ne (chordal_norm_mem_Icc u e₀).2 fun h2 ↦
      hmem.2 (Subtype.ext <| eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <|
        sq_eq_zero_iff.mp <| by
          have hp := parallelogram_law_with_norm ℝ u.1 e₀.1
          rw [h2, mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp e₀.2] at hp
          nlinarith)
    exact hu (le_antisymm (hall _ ⟨hgt0, hlt2⟩) (hnonneg _ ⟨hgt0.le, hlt2.le⟩))
  exact zero_ne_one
    (((integral_congr_ae hae).trans (integral_zero (UnitSphere n) ℝ)).symm.trans hnorm)

/-- **Full kernel of `I - turnAngleOp` (`2 ≤ n`)**: for any continuous chordal kernel `ℓ` that is
nonnegative on `[0, 2]` and unit-normalized on `S^{n-1}`, the kernel of `I - turnAngleOp n ℓ hℓ`
on `L²(S^{n-1})` is spanned by `constSphere n 1`. -/
theorem ker_one_sub_turnAngleOp_eq_span_const {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1) :
    LinearMap.ker
      ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (sphereMeasure n)) - turnAngleOp n ℓ hℓ).toLinearMap) =
      Submodule.span ℝ {constSphere n 1} := by
  have : NeZero n := ⟨by omega⟩
  have hnorm0 : ∫ u : UnitSphere n, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1 :=
    hnorm
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply,
      sub_eq_zero] at hg
    have hae_g : (g : UnitSphere n → ℝ) =ᵐ[sphereMeasure n] turnAngleFun ℓ g := by
      have := turnAngleOp_ae_eq n ℓ hℓ g
      rwa [← hg] at this
    set gtilde : UnitSphere n → ℝ := turnAngleFun ℓ g
    have hgtilde_cont : Continuous gtilde :=
      continuous_turnAngleFun hℓ ((Lp.memLp g).integrable one_le_two)
    have hgtilde_fix : ∀ v : UnitSphere n, turnAngleFun ℓ gtilde v = gtilde v := fun v ↦
      (turnAngleFun_congr_ae ℓ hae_g v).symm
    have hconn : ConnectedSpace (UnitSphere n) := TauCeti.connectedSpace_euclideanSphere (by omega)
    obtain ⟨v_init⟩ := hconn.toNonempty
    obtain ⟨v_max, -, hv_max⟩ := isCompact_univ.exists_isMaxOn ⟨v_init, mem_univ _⟩
      hgtilde_cont.continuousOn
    set M : ℝ := gtilde v_max
    have hle_M : ∀ u : UnitSphere n, gtilde u ≤ M := fun u ↦ hv_max (mem_univ u)
    let Smax : Set (UnitSphere n) := {v | gtilde v = M}
    have hS_closed : IsClosed Smax := isClosed_eq hgtilde_cont continuous_const
    have hS_ne : Smax.Nonempty := ⟨v_max, rfl⟩
    obtain ⟨r₀, hr₀, hℓ_r₀⟩ := exists_chordal_pos_Ioo hn hnonneg hnorm
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hℓ.continuousAt (x := r₀)).eventually (lt_mem_nhds hℓ_r₀))
    have hstep : ∀ v ∈ Smax, ∀ u : UnitSphere n,
        |‖u.1 - v.1‖ - r₀| < δ → u ∈ Smax := fun v hv u hdist ↦ by
      let F : UnitSphere n → ℝ := fun w ↦ ℓ ‖v.1 - w.1‖ * (M - gtilde w)
      have hKv_cont : Continuous fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ :=
        hℓ.comp (continuous_const.sub continuous_subtype_val).norm
      have hF_cont : Continuous F := hKv_cont.mul (continuous_const.sub hgtilde_cont)
      have hF_nn : ∀ w : UnitSphere n, 0 ≤ F w := fun w ↦
        mul_nonneg (hnonneg _ (chordal_norm_mem_Icc v w)) (sub_nonneg.mpr (hle_M w))
      have hF_int_zero : ∫ w, F w ∂sphereMeasure n = 0 := by
        have h1 : Integrable (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * M) (sphereMeasure n) :=
          integrable_sphere (hKv_cont.mul continuous_const)
        have h2 : Integrable (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * gtilde w) (sphereMeasure n) :=
          integrable_sphere (hKv_cont.mul hgtilde_cont)
        calc ∫ w, F w ∂sphereMeasure n
            = ∫ w, (ℓ ‖v.1 - w.1‖ * M - ℓ ‖v.1 - w.1‖ * gtilde w) ∂sphereMeasure n :=
              integral_congr_ae (ae_of_all _ fun _ ↦ mul_sub _ _ _)
          _ = (∫ w, ℓ ‖v.1 - w.1‖ * M ∂sphereMeasure n) -
              (∫ w, ℓ ‖v.1 - w.1‖ * gtilde w ∂sphereMeasure n) := integral_sub h1 h2
          _ = 0 := by
              rw [integral_mul_const, integral_chordal_eq_of_unit, hnorm0, one_mul,
                ← turnAngleFun_apply, hgtilde_fix v, show gtilde v = M from hv, sub_self]
      have hFu_zero : F u = 0 := by
        by_contra hFu_ne
        have hpos := integral_pos_of_integrable_nonneg_ne_zero hF_cont
          (integrable_sphere hF_cont) hF_nn hFu_ne
        linarith
      have hℓ_pos_u : 0 < ℓ ‖v.1 - u.1‖ := by
        rw [norm_sub_rev]
        exact hδ_ball (by rwa [Real.dist_eq])
      have hsub_zero := (mul_eq_zero.mp hFu_zero).resolve_left hℓ_pos_u.ne'
      change gtilde u = M
      linarith
    have hS_open : IsOpen Smax := by
      rw [isOpen_iff_forall_mem_open]
      intro v₀ hv₀
      obtain ⟨u₀, hu₀_dist⟩ := exists_unitSphere_chordal_eq hn v₀ hr₀
      have hu₀_S : u₀ ∈ Smax := hstep v₀ hv₀ u₀ (by rw [hu₀_dist, sub_self, abs_zero]; exact hδ_pos)
      refine ⟨{v : UnitSphere n | |‖v.1 - u₀.1‖ - r₀| < δ},
        fun v hv ↦ hstep u₀ hu₀_S v hv, ?_, ?_⟩
      · exact isOpen_lt
          (((continuous_subtype_val.sub continuous_const).norm.sub continuous_const).abs)
          continuous_const
      · change |‖v₀.1 - u₀.1‖ - r₀| < δ
        rw [norm_sub_rev, hu₀_dist, sub_self, abs_zero]
        exact hδ_pos
    have hS_univ : Smax = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
    have hg_eq : g = M • constSphere n 1 := Lp.ext <| by
      refine hae_g.trans ?_
      filter_upwards [Lp.coeFn_smul M (constSphere n 1), constSphere_ae_eq n 1] with v hsm h1
      have hvM : gtilde v = M := Set.eq_univ_iff_forall.mp hS_univ v
      rw [hvM, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    rw [hg_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    refine (Lp.ext ?_).symm
    refine Filter.EventuallyEq.trans (turnAngleOp_ae_eq n ℓ hℓ (constSphere n 1)) ?_
    refine Filter.EventuallyEq.trans
      (ae_of_all _ fun η ↦ turnAngleFun_congr_ae ℓ (constSphere_ae_eq n 1) η) ?_
    exact Filter.EventuallyEq.trans (ae_of_all _ (turnAngleFun_const hnorm0 1))
      (constSphere_ae_eq n 1).symm

/-- The range of `I - turnAngleOp` on `L²(S^{n-1})` (`2 ≤ n`) equals `(ℝ ∙ constSphere n 1)ᗮ`. -/
theorem range_one_sub_turnAngleOp_eq_ortho {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1) :
    LinearMap.range
      ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (sphereMeasure n)) - turnAngleOp n ℓ hℓ).toLinearMap) =
      (Submodule.span ℝ {constSphere n 1})ᗮ := by
  let A : Lp ℝ 2 (sphereMeasure n) →L[ℝ] Lp ℝ 2 (sphereMeasure n) := 1 - turnAngleOp n ℓ hℓ
  have hfred : A.IsFredholm := TauCeti.isFredholm_one_sub (isCompactOperator_turnAngleOp n ℓ hℓ)
  have hadj : ContinuousLinearMap.adjoint A = A := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪f, g - turnAngleOp n ℓ hℓ g⟫_ℝ = ⟪f - turnAngleOp n ℓ hℓ f, g⟫_ℝ
    have hsym : ⟪turnAngleOp n ℓ hℓ f, g⟫_ℝ = ⟪f, turnAngleOp n ℓ hℓ g⟫_ℝ :=
      isSymmetric_turnAngleOp n ℓ hℓ f g
    rw [inner_sub_right, inner_sub_left, hsym]
  have hrange := A.range_adjoint_eq_orthogonal_ker_of_isClosed_range hfred.isClosed_range
  rw [hadj] at hrange
  simpa only [A, ContinuousLinearMap.one_def,
    ker_one_sub_turnAngleOp_eq_span_const hn hℓ hnonneg hnorm] using hrange

private theorem inner_constSphere_one_eq_integral {n : ℕ} (g : Lp ℝ 2 (sphereMeasure n)) :
    ⟪constSphere n 1, g⟫_ℝ = ∫ v : UnitSphere n, g v ∂sphereMeasure n := by
  rw [L2.inner_def]
  exact integral_congr_ae ((constSphere_ae_eq n 1).mono fun _ hv ↦ by simp [hv])

/-- Membership in `range (I - turnAngleOp)` (`2 ≤ n`) is equivalent to vanishing integral
`∫ g dσ_n = 0`. -/
theorem mem_range_one_sub_turnAngleOp_iff {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    (g : Lp ℝ 2 (sphereMeasure n)) :
    (∃ φ : Lp ℝ 2 (sphereMeasure n), φ - turnAngleOp n ℓ hℓ φ = g) ↔
      ∫ v : UnitSphere n, g v ∂sphereMeasure n = 0 := by
  have h1 : (∃ φ : Lp ℝ 2 (sphereMeasure n), φ - turnAngleOp n ℓ hℓ φ = g) ↔
      g ∈ LinearMap.range
        ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (sphereMeasure n)) - turnAngleOp n ℓ hℓ).toLinearMap) :=
    Iff.rfl
  rw [h1, range_one_sub_turnAngleOp_eq_ortho hn hℓ hnonneg hnorm,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_constSphere_one_eq_integral]

/-- **Unique zero-mean solvability of `(I - turnAngleOp) φ = g`** (`2 ≤ n`): for every
`g ∈ L²(S^{n-1})` with `∫ g dσ_n = 0`, there exists a unique `φ ∈ L²(S^{n-1})` with
`∫ φ dσ_n = 0` and `φ - turnAngleOp n ℓ hℓ φ = g`; moreover, if `sphereFirstMoment g = 0`, then
`sphereFirstMoment φ = 0`. -/
theorem existsUnique_one_sub_turnAngleOp_eq_of_integral_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    {g : Lp ℝ 2 (sphereMeasure n)} (hg0 : ∫ v : UnitSphere n, g v ∂sphereMeasure n = 0) :
    (∃! φ : Lp ℝ 2 (sphereMeasure n),
      (∫ v : UnitSphere n, φ v ∂sphereMeasure n = 0) ∧ φ - turnAngleOp n ℓ hℓ φ = g) ∧
      (sphereFirstMoment (g : UnitSphere n → ℝ) = 0 →
        ∀ φ : Lp ℝ 2 (sphereMeasure n), φ - turnAngleOp n ℓ hℓ φ = g →
          sphereFirstMoment (φ : UnitSphere n → ℝ) = 0) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ψ, hψ⟩ := (mem_range_one_sub_turnAngleOp_iff hn hℓ hnonneg hnorm g).mpr hg0
  let K := Submodule.span ℝ {constSphere n 1}
  let φ₀ : Lp ℝ 2 (sphereMeasure n) := Kᗮ.starProjection ψ
  have hφ₀_orth : φ₀ ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ ψ
  have hφ₀_int : ∫ v : UnitSphere n, φ₀ v ∂sphereMeasure n = 0 := by
    rw [← inner_constSphere_one_eq_integral]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hφ₀_orth
  have hdecomp : K.starProjection ψ + Kᗮ.starProjection ψ = ψ :=
    Submodule.starProjection_add_starProjection_orthogonal ψ
  have hker_proj : K.starProjection ψ - turnAngleOp n ℓ hℓ (K.starProjection ψ) = 0 := by
    have hm : K.starProjection ψ ∈ Submodule.span ℝ {constSphere n 1} :=
      Submodule.starProjection_apply_mem K ψ
    rw [← ker_one_sub_turnAngleOp_eq_span_const hn hℓ hnonneg hnorm] at hm
    exact LinearMap.mem_ker.mp hm
  have hφ₀_eq : φ₀ - turnAngleOp n ℓ hℓ φ₀ = g := by
    have hp : φ₀ = ψ - K.starProjection ψ := eq_sub_of_add_eq' hdecomp
    rw [hp, map_sub]
    calc (ψ - K.starProjection ψ) -
          (turnAngleOp n ℓ hℓ ψ - turnAngleOp n ℓ hℓ (K.starProjection ψ))
        = (ψ - turnAngleOp n ℓ hℓ ψ) -
          (K.starProjection ψ - turnAngleOp n ℓ hℓ (K.starProjection ψ)) := by abel
      _ = g := by rw [hψ, hker_proj, sub_zero]
  refine ⟨⟨φ₀, ⟨hφ₀_int, hφ₀_eq⟩, fun φ ⟨hφ_int, hφ_eq⟩ ↦ ?_⟩, fun hg1 φ hφ_eq ↦ ?_⟩
  · have hdiff_ker : φ - φ₀ ∈ K := by
      change φ - φ₀ ∈ Submodule.span ℝ {constSphere n 1}
      rw [← ker_one_sub_turnAngleOp_eq_span_const hn hℓ hnonneg hnorm, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply, map_sub]
      calc (φ - φ₀) - (turnAngleOp n ℓ hℓ φ - turnAngleOp n ℓ hℓ φ₀)
          = (φ - turnAngleOp n ℓ hℓ φ) - (φ₀ - turnAngleOp n ℓ hℓ φ₀) := by abel
        _ = 0 := by rw [hφ_eq, hφ₀_eq, sub_self]
    have hdiff_orth : φ - φ₀ ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        inner_constSphere_one_eq_integral, inner_constSphere_one_eq_integral, hφ_int, hφ₀_int,
        sub_self]
    have hbot : φ - φ₀ ∈ K ⊓ Kᗮ := ⟨hdiff_ker, hdiff_orth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
    exact sub_eq_zero.mp hbot
  · have hae : (fun v : UnitSphere n ↦ g v) =ᵐ[sphereMeasure n]
        fun v ↦ φ v - turnAngleFun ℓ φ v := by
      filter_upwards [hφ_eq ▸ Lp.coeFn_sub φ (turnAngleOp n ℓ hℓ φ),
        turnAngleOp_ae_eq n ℓ hℓ φ] with v hsub hT
      rw [hsub, Pi.sub_apply, hT]
    have hmom_g : sphereFirstMoment (g : UnitSphere n → ℝ) =
        (1 - firstTurnEigenvalue n ℓ) • sphereFirstMoment (φ : UnitSphere n → ℝ) := by
      rw [sphereFirstMoment_def]
      refine (integral_congr_ae (hae.mono fun v hv ↦ congrArg (· • v.1) hv)).trans
        (integral_sub_turnAngleFun_smul_eq hℓ ((Lp.memLp φ).integrable one_le_two))
    rw [hg1, eq_comm, smul_eq_zero] at hmom_g
    let ℓc : ℝ → ℝ := fun r ↦ ℓ (max 0 (min r 2))
    have hℓc_cont : Continuous ℓc :=
      hℓ.comp (continuous_const.max (continuous_id.min continuous_const))
    have hℓc_nn : ∀ r, 0 ≤ ℓc r := fun r ↦
      hnonneg _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    have hℓc_eq : ∀ u v : UnitSphere n, ℓc ‖u.1 - v.1‖ = ℓ ‖u.1 - v.1‖ := fun u v ↦ by
      obtain ⟨h0, h2⟩ := chordal_norm_mem_Icc u v
      simp only [ℓc, min_eq_left h2, max_eq_right h0]
    let e₀ : UnitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hnorm_c : ∫ u : UnitSphere n, ℓc ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1 :=
      (integral_congr_ae (ae_of_all _ fun u ↦ hℓc_eq u e₀)).trans hnorm
    have heig_eq : firstTurnEigenvalue n ℓc = firstTurnEigenvalue n ℓ := by
      rw [firstTurnEigenvalue_def, firstTurnEigenvalue_def]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [show EuclideanSpace.single 0 (1 : ℝ) = e₀.1 from rfl, hℓc_eq u e₀])
    have hlt : firstTurnEigenvalue n ℓ < 1 :=
      heig_eq ▸ firstTurnEigenvalue_lt_one hn hℓc_cont hℓc_nn hnorm_c
    exact hmom_g.resolve_left (sub_ne_zero.mpr hlt.ne')

/-- **Dimension sharpness (`n = 1`)**: on `S⁰ = {-1, 1}`, there exists a continuous, nonnegative,
unit-normalized chordal kernel `ℓ` such that `ker (I - turnAngleOp 1 ℓ hℓ) ≠ ℝ ∙ constSphere 1 1`
(indeed `turnAngleOp 1 ℓ hℓ = id`, so the kernel is `2`-dimensional). -/
theorem ker_one_sub_turnAngleOp_dim_one_ne_span :
    ∃ (ℓ : ℝ → ℝ) (hℓ : Continuous ℓ), (∀ s, 0 ≤ ℓ s) ∧
      (∫ u : UnitSphere 1, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure 1 = 1) ∧
      LinearMap.ker
        ((ContinuousLinearMap.id ℝ (Lp ℝ 2 (sphereMeasure 1)) - turnAngleOp 1 ℓ hℓ).toLinearMap) ≠
        Submodule.span ℝ {constSphere 1 1} := by
  let ℓ : ℝ → ℝ := fun r ↦ max (1 - r) 0
  have hℓ : Continuous ℓ := (continuous_const.sub continuous_id).max continuous_const
  let e₀ : UnitSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let neg_e₀ : UnitSphere 1 := ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hne : e₀ ≠ neg_e₀ := fun h ↦ by
    have := congrArg (fun x : UnitSphere 1 ↦ x.1.ofLp 0) h; norm_num [e₀, neg_e₀] at this
  have huniv : (Set.univ : Set (UnitSphere 1)) = {e₀} ∪ {neg_e₀} := by
    ext u; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
    have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [EuclideanSpace.norm_eq] at h1
    rcases (abs_eq zero_le_one).mp (by simpa [Real.sqrt_sq_eq_abs] using h1) with h1 | h1
    · left; exact Subtype.ext (by ext j; fin_cases j; simpa [e₀] using h1)
    · right; exact Subtype.ext (by ext j; fin_cases j; simpa [neg_e₀] using h1)
  have hmeas_eq : sphereMeasure 1 {e₀} = sphereMeasure 1 {neg_e₀} := by
    let negE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearIsometryEquiv.neg ℝ
    rw [← show negE.unitSphereEquiv ⁻¹' {neg_e₀} = {e₀} by
      ext u; simp [negE, e₀, neg_e₀, Subtype.ext_iff]]
    exact (measurePreserving_unitSphereEquiv negE).measure_preimage
      (measurableSet_singleton _).nullMeasurableSet
  have hmeas_e₀ : sphereMeasure 1 {e₀} = 1 := by
    have htot : sphereMeasure 1 Set.univ = 2 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
        show (sphereMeasure 1 Set.univ).toReal = 2 by
          simpa [sphereArea_def, Measure.real] using sphereArea_one]; norm_num
    rw [huniv, measure_union (disjoint_singleton.mpr hne) (measurableSet_singleton _),
      ← hmeas_eq, ← two_mul] at htot
    have hr := congrArg ENNReal.toReal htot
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
      show (sphereMeasure 1 {e₀}).toReal = 1 by linarith, ENNReal.ofReal_one]
  have hint_s0 : ∀ f : UnitSphere 1 → ℝ, ∫ u, f u ∂sphereMeasure 1 = f e₀ + f neg_e₀ := fun f ↦ by
    rw [← setIntegral_univ, huniv,
      setIntegral_union (disjoint_singleton.mpr hne) (measurableSet_singleton _)
        integrableOn_singleton integrableOn_singleton,
      integral_singleton, integral_singleton, Measure.real, Measure.real, ← hmeas_eq, hmeas_e₀]
    simp
  have hd0 : ‖e₀.1 - e₀.1‖ = 0 := by simp
  have hd_neg : ‖neg_e₀.1 - e₀.1‖ = 2 := by
    rw [show neg_e₀.1 - e₀.1 = (-2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) by
      simp only [e₀, neg_e₀]; module, norm_smul]
    norm_num
  refine ⟨ℓ, hℓ, fun _ ↦ le_max_right _ _, ?_, fun hspan ↦ ?_⟩
  · rw [hint_s0]
    change ℓ ‖e₀.1 - e₀.1‖ + ℓ ‖neg_e₀.1 - e₀.1‖ = 1
    rw [hd0, hd_neg]; simp [ℓ]
  · let φfun : UnitSphere 1 → ℝ := fun u ↦ u.1.ofLp 0
    have hφ_cont : Continuous φfun :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    let φ : Lp ℝ 2 (sphereMeasure 1) :=
      (MemLp.of_bound hφ_cont.aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
        calc ‖φfun u‖ = ‖u.1.ofLp 0‖ := rfl
          _ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 0
          _ = 1 := mem_sphere_zero_iff_norm.mp u.2)).toLp φfun
    have hφ_ae : (φ : UnitSphere 1 → ℝ) =ᵐ[sphereMeasure 1] φfun := MemLp.coeFn_toLp _
    have hTφ_fun : ∀ η : UnitSphere 1, turnAngleFun ℓ φfun η = φfun η := fun η ↦ by
      rw [turnAngleFun_apply, hint_s0]
      have hmem : η ∈ ({e₀} ∪ {neg_e₀} : Set (UnitSphere 1)) := huniv ▸ mem_univ η
      rcases hmem with rfl | rfl
      · rw [hd0, norm_sub_rev, hd_neg]; simp [ℓ, φfun, e₀]
      · rw [hd_neg, sub_self, norm_zero]; simp [ℓ, φfun, neg_e₀]
    let A1 := ContinuousLinearMap.id ℝ (Lp ℝ 2 (sphereMeasure 1)) - turnAngleOp 1 ℓ hℓ
    have hφ_ker : φ ∈ LinearMap.ker A1.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.id_apply,
        sub_eq_zero]
      refine (Lp.ext ?_).symm
      refine Filter.EventuallyEq.trans (turnAngleOp_ae_eq 1 ℓ hℓ φ) ?_
      refine Filter.EventuallyEq.trans
        (ae_of_all _ fun η ↦ (turnAngleFun_congr_ae ℓ hφ_ae η).trans (hTφ_fun η)) ?_
      exact hφ_ae.symm
    rw [hspan, Submodule.mem_span_singleton] at hφ_ker
    obtain ⟨c, hc⟩ := hφ_ker
    have hae_c : φfun =ᵐ[sphereMeasure 1] fun _ ↦ c := by
      filter_upwards [hφ_ae.symm, Lp.coeFn_smul c (constSphere 1 1),
        constSphere_ae_eq 1 1] with u h1 h2 h3
      rw [h1, ← hc, h2, Pi.smul_apply, smul_eq_mul, h3, mul_one]
    have heval : ∀ u ∈ ({e₀, neg_e₀} : Set (UnitSphere 1)), φfun u = c := fun u hu ↦ by
      by_contra hne_c
      have hc0 : sphereMeasure 1 {w | φfun w ≠ c} = 0 := by
        rwa [Filter.EventuallyEq, ae_iff] at hae_c
      have hm0 := measure_mono_null (Set.singleton_subset_iff.mpr hne_c) hc0
      rcases hu with rfl | rfl
      · rw [hmeas_e₀] at hm0; exact one_ne_zero hm0
      · rw [← hmeas_eq, hmeas_e₀] at hm0; exact one_ne_zero hm0
    have h1 : φfun e₀ = 1 := by simp [φfun, e₀]
    have h2 : φfun neg_e₀ = -1 := by simp [φfun, neg_e₀]
    linarith [heval e₀ (Or.inl rfl), heval neg_e₀ (Or.inr rfl)]

private theorem integral_mul_sub_turnAngleFun_eq_dirichlet {n : ℕ} [NeZero n]
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    (hnorm : ∫ u : UnitSphere n, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1)
    {g : UnitSphere n → ℝ} (hg : Continuous g) :
    ∫ u : UnitSphere n, g u * (g u - turnAngleFun ℓ g u) ∂sphereMeasure n =
      (1 / 2 : ℝ) * ∫ p : UnitSphere n × UnitSphere n,
        ℓ ‖p.1.1 - p.2.1‖ * (g p.1 - g p.2) ^ 2 ∂((sphereMeasure n).prod (sphereMeasure n)) := by
  let μ := sphereMeasure n
  have hK_cont : Continuous (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.1 - p.2.1‖) :=
    hℓ.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have hint_prod : ∀ h : UnitSphere n × UnitSphere n → ℝ, Continuous h →
      Integrable h (μ.prod μ) := fun h hh ↦
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg1 : Continuous (fun p : UnitSphere n × UnitSphere n ↦ g p.1) := hg.comp continuous_fst
  have hg2 : Continuous (fun p : UnitSphere n × UnitSphere n ↦ g p.2) := hg.comp continuous_snd
  have hi1 : Integrable (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.1 - p.2.1‖ * (g p.1) ^ 2)
      (μ.prod μ) := hint_prod _ (hK_cont.mul (hg1.pow 2))
  have hi2 : Integrable (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.1 - p.2.1‖ * (g p.2) ^ 2)
      (μ.prod μ) := hint_prod _ (hK_cont.mul (hg2.pow 2))
  have hi12_raw : Integrable
      (fun p : UnitSphere n × UnitSphere n ↦ ℓ ‖p.1.1 - p.2.1‖ * (g p.1 * g p.2)) (μ.prod μ) :=
    hint_prod _ (hK_cont.mul (hg1.mul hg2))
  have hi12 : Integrable
      (fun p : UnitSphere n × UnitSphere n ↦ 2 * (ℓ ‖p.1.1 - p.2.1‖ * (g p.1 * g p.2)))
      (μ.prod μ) := hi12_raw.const_mul 2
  have hexp : ∫ p : UnitSphere n × UnitSphere n, ℓ ‖p.1.1 - p.2.1‖ * (g p.1 - g p.2) ^ 2
        ∂(μ.prod μ) =
      (∫ p, ℓ ‖p.1.1 - p.2.1‖ * (g p.1) ^ 2 ∂(μ.prod μ)) +
        (∫ p, ℓ ‖p.1.1 - p.2.1‖ * (g p.2) ^ 2 ∂(μ.prod μ)) -
        ∫ p, 2 * (ℓ ‖p.1.1 - p.2.1‖ * (g p.1 * g p.2)) ∂(μ.prod μ) :=
    (integral_congr_ae (ae_of_all _ fun (p : UnitSphere n × UnitSphere n) ↦ show
      ℓ ‖p.1.1 - p.2.1‖ * (g p.1 - g p.2) ^ 2 =
        ((fun q : UnitSphere n × UnitSphere n ↦ ℓ ‖q.1.1 - q.2.1‖ * (g q.1) ^ 2) +
          (fun q : UnitSphere n × UnitSphere n ↦ ℓ ‖q.1.1 - q.2.1‖ * (g q.2) ^ 2) -
          (fun q : UnitSphere n × UnitSphere n ↦
            2 * (ℓ ‖q.1.1 - q.2.1‖ * (g q.1 * g q.2)))) p by
      simp only [Pi.sub_apply, Pi.add_apply]; ring)).trans
      ((integral_sub (hi1.add hi2) hi12).trans (congrArg (· - _) (integral_add hi1 hi2)))
  have ht1 : ∫ p, ℓ ‖p.1.1 - p.2.1‖ * (g p.1) ^ 2 ∂(μ.prod μ) = ∫ u, (g u) ^ 2 ∂μ := by
    rw [integral_prod _ hi1]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [integral_mul_const, integral_chordal_eq_of_unit, hnorm, one_mul])
  have ht2 : ∫ p, ℓ ‖p.1.1 - p.2.1‖ * (g p.2) ^ 2 ∂(μ.prod μ) = ∫ w, (g w) ^ 2 ∂μ := by
    rw [integral_prod_symm _ hi2]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only
      have hrev : (∫ u, ℓ ‖u.1 - w.1‖ ∂μ) = ∫ u, ℓ ‖w.1 - u.1‖ ∂μ :=
        integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [norm_sub_rev])
      rw [integral_mul_const, hrev, integral_chordal_eq_of_unit, hnorm, one_mul])
  have ht12 : ∫ p, 2 * (ℓ ‖p.1.1 - p.2.1‖ * (g p.1 * g p.2)) ∂(μ.prod μ) =
      2 * ∫ u, g u * turnAngleFun ℓ g u ∂μ := by
    rw [integral_const_mul, integral_prod _ hi12_raw]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [turnAngleFun_apply, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun w ↦ show
        ℓ ‖u.1 - w.1‖ * (g u * g w) = g u * (ℓ ‖u.1 - w.1‖ * g w) by ring))
  rw [hexp, ht1, ht2, ht12]
  have hsub := integral_sub (integrable_sphere (hg.pow 2))
    (integrable_sphere (hg.mul (continuous_turnAngleFun hℓ (integrable_sphere hg))))
  have hlhs : ∫ u, g u * (g u - turnAngleFun ℓ g u) ∂μ =
      (∫ u, (g u) ^ 2 ∂μ) - ∫ u, g u * turnAngleFun ℓ g u ∂μ :=
    (integral_congr_ae (ae_of_all _ fun u ↦ show
      g u * (g u - turnAngleFun ℓ g u) =
        ((fun w ↦ (g w) ^ 2) - (fun w ↦ g w * turnAngleFun ℓ g w)) u by
      simp only [Pi.sub_apply]; ring)).trans hsub
  linarith

/-- Nonnegativity of the spherical collision Dirichlet form
`∫ g(u) (g(u) - T_ℓ g(u)) dσ(u) ≥ 0` for continuous `g` (`1 ≤ n`). -/
theorem integral_mul_sub_turnAngleFun_nonneg {n : ℕ} [NeZero n] {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1)
    {g : UnitSphere n → ℝ} (hg : Continuous g) :
    0 ≤ ∫ u : UnitSphere n, g u * (g u - turnAngleFun ℓ g u) ∂sphereMeasure n := by
  rw [integral_mul_sub_turnAngleFun_eq_dirichlet hℓ hnorm hg]
  exact mul_nonneg (by positivity) (integral_nonneg fun p ↦
    mul_nonneg (hnonneg _ (chordal_norm_mem_Icc p.1 p.2)) (sq_nonneg _))

/-- Vanishing of the spherical collision Dirichlet form (`2 ≤ n`) characterizes constant functions
on `S^{n-1}`. -/
theorem integral_mul_sub_turnAngleFun_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    {g : UnitSphere n → ℝ} (hg : Continuous g) :
    ∫ u : UnitSphere n, g u * (g u - turnAngleFun ℓ g u) ∂sphereMeasure n = 0 ↔
      ∃ c : ℝ, ∀ u : UnitSphere n, g u = c := by
  have : NeZero n := ⟨by omega⟩
  have hnorm0 : ∫ u : UnitSphere n, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1 :=
    hnorm
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [integral_mul_sub_turnAngleFun_eq_dirichlet hℓ hnorm0 hg] at h0
    have hint0 : ∫ p : UnitSphere n × UnitSphere n,
        ℓ ‖p.1.1 - p.2.1‖ * (g p.1 - g p.2) ^ 2 ∂((sphereMeasure n).prod (sphereMeasure n)) = 0 :=
      by linarith
    let F : UnitSphere n × UnitSphere n → ℝ := fun p ↦ ℓ ‖p.1.1 - p.2.1‖ * (g p.1 - g p.2) ^ 2
    have hF_cont : Continuous F :=
      (hℓ.comp ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm).mul
        (((hg.comp continuous_fst).sub (hg.comp continuous_snd)).pow 2)
    have hF_int : Integrable F ((sphereMeasure n).prod (sphereMeasure n)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hF_zero : ∀ u w : UnitSphere n, F (u, w) = 0 := fun u w ↦ by
      by_contra hne
      have hpos := integral_pos_of_integrable_nonneg_ne_zero hF_cont hF_int
        (fun p ↦ mul_nonneg (hnonneg _ (chordal_norm_mem_Icc p.1 p.2)) (sq_nonneg _)) hne
      linarith
    obtain ⟨r₀, hr₀, hℓ_r₀⟩ := exists_chordal_pos_Ioo hn hnonneg hnorm
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hℓ.continuousAt (x := r₀)).eventually (lt_mem_nhds hℓ_r₀))
    have hstep : ∀ v u : UnitSphere n, |‖u.1 - v.1‖ - r₀| < δ → g u = g v := fun v u hd ↦ by
      have hℓ_pos : 0 < ℓ ‖u.1 - v.1‖ := hδ_ball (by rwa [Real.dist_eq])
      have hsq := (mul_eq_zero.mp (hF_zero u v)).resolve_left hℓ_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hconn : ConnectedSpace (UnitSphere n) := TauCeti.connectedSpace_euclideanSphere (by omega)
    obtain ⟨v_base⟩ := hconn.toNonempty
    let S : Set (UnitSphere n) := {u | g u = g v_base}
    have hS_closed : IsClosed S := isClosed_eq hg continuous_const
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro v₀ hv₀
      obtain ⟨u₀, hu₀⟩ := exists_unitSphere_chordal_eq hn v₀ hr₀
      have hu₀_S : u₀ ∈ S := (hstep v₀ u₀ (by rw [hu₀, sub_self, abs_zero]; exact hδ_pos)).trans hv₀
      refine ⟨{v : UnitSphere n | |‖v.1 - u₀.1‖ - r₀| < δ},
        fun v hv ↦ (hstep u₀ v hv).trans hu₀_S,
        isOpen_lt (((continuous_subtype_val.sub continuous_const).norm.sub continuous_const).abs)
          continuous_const, ?_⟩
      change |‖v₀.1 - u₀.1‖ - r₀| < δ
      rw [norm_sub_rev, hu₀, sub_self, abs_zero]; exact hδ_pos
    have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨v_base, rfl⟩
    exact ⟨g v_base, fun u ↦ Set.eq_univ_iff_forall.mp hS_univ u⟩
  · have hgc : g = fun _ ↦ c := funext hc
    simp [hgc, turnAngleFun_const hnorm0 c]

/-! ### 2. Duhamel outgoing trace compactness on `L²(S⁻_ν)` -/

/-- Outgoing characteristic Duhamel trace of a bounded measurable source `S : (0, ∞) → S^{n-1} → ℝ`
at `w ∈ S^{n-1}` (with `⟪w, ν⟫ < 0` on `S⁻_ν`):
`duhamelOutgoingFun ν c₀ S w = |c₀ ⟪w, ν⟫|⁻¹ ∫_{s > 0} exp(-s / |c₀ ⟪w, ν⟫|) S(s, w) ds`. -/
def duhamelOutgoingFun {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (S : ℝ → UnitSphere n → ℝ) (w : UnitSphere n) : ℝ :=
  |c₀ * ⟪w.1, ν⟫_ℝ|⁻¹ *
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / |c₀ * ⟪w.1, ν⟫_ℝ|) * S s w

theorem duhamelOutgoingFun_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (S : ℝ → UnitSphere n → ℝ) (w : UnitSphere n) :
    duhamelOutgoingFun ν c₀ S w =
      |c₀ * ⟪w.1, ν⟫_ℝ|⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / |c₀ * ⟪w.1, ν⟫_ℝ|) * S s w := by
  rw [duhamelOutgoingFun]

@[simp, grind =] theorem duhamelOutgoingFun_apply {n : ℕ} (ν : EuclideanSpace ℝ (Fin n)) (c₀ : ℝ)
    (S : ℝ → UnitSphere n → ℝ) (w : UnitSphere n) :
    duhamelOutgoingFun ν c₀ S w =
      |c₀ * ⟪w.1, ν⟫_ℝ|⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / |c₀ * ⟪w.1, ν⟫_ℝ|) * S s w := by
  rw [duhamelOutgoingFun_def]

private theorem integral_Ioi_attenuated_one {μ : ℝ} (hμ : 0 < μ) :
    μ⁻¹ * (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / μ)) = 1 := by
  have ha : -μ⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hμ)
  have hrew : (fun s : ℝ ↦ Real.exp (-s / μ)) = fun s ↦ Real.exp ((-μ⁻¹) * s) :=
    funext fun s ↦ by ring_nf
  rw [hrew, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]
  field_simp

private theorem integrableOn_attenuated_mul {μ M : ℝ} (hμ : 0 < μ) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_bd : ∀ s > 0, ‖g s‖ ≤ M) :
    IntegrableOn (fun s ↦ Real.exp (-s / μ) * g s) (Set.Ioi 0) := by
  have ha : -μ⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hμ)
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / μ)) (Set.Ioi 0) := by
    have hrew : (fun s : ℝ ↦ Real.exp (-s / μ)) = fun s ↦ Real.exp ((-μ⁻¹) * s) :=
      funext fun s ↦ by ring_nf
    rw [hrew]; exact integrableOn_exp_mul_Ioi ha 0
  refine (hexp.mul_const (max M 0)).mono'
    ((Real.continuous_exp.comp (continuous_neg.div_const μ)).aestronglyMeasurable.restrict.mul
      hg_meas)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_))
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left ((hg_bd s hs).trans (le_max_left M 0)) (Real.exp_pos _).le

/-- Pointwise `L^∞` contractivity of the Duhamel outgoing trace on `S⁻_ν`: if `‖S(s, w)‖ ≤ M` for
all `s > 0`, then `‖duhamelOutgoingFun ν c₀ S w‖ ≤ M` for every `w ∈ S⁻_ν` (`c₀ ≠ 0`). -/
theorem norm_duhamelOutgoingFun_le {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) {S : ℝ → UnitSphere n → ℝ} {M : ℝ}
    (hbd : ∀ s > 0, ∀ w ∈ outgoingHemisphere ν, ‖S s w‖ ≤ M)
    {w : UnitSphere n} (hw : w ∈ outgoingHemisphere ν) :
    ‖duhamelOutgoingFun ν c₀ S w‖ ≤ M := by
  set μ : ℝ := |c₀ * ⟪w.1, ν⟫_ℝ|
  have hμ : 0 < μ := abs_pos.mpr (mul_ne_zero hc₀ (mem_outgoingHemisphere_iff.mp hw).ne)
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / μ)) (Set.Ioi 0) := by
    have hrew : (fun s : ℝ ↦ Real.exp (-s / μ)) = fun s ↦ Real.exp ((-μ⁻¹) * s) :=
      funext fun s ↦ by ring_nf
    rw [hrew]; exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hμ)) 0
  rw [duhamelOutgoingFun_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
  calc μ⁻¹ * ‖∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / μ) * S s w‖
      ≤ μ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), ‖Real.exp (-s / μ) * S s w‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hμ.le)
    _ ≤ μ⁻¹ * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / μ) * M := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) (hexp.mul_const M)
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦ ?_)))
          (inv_nonneg.mpr hμ.le)
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hbd s hs w hw) (Real.exp_pos _).le
    _ = M := by
        rw [integral_mul_const, ← mul_assoc, integral_Ioi_attenuated_one hμ, one_mul]

/-- Continuity of `duhamelOutgoingFun ν c₀ S` on the open outgoing hemisphere `S⁻_ν` when `S(s, ·)`
is continuous on `S^{n-1}` and uniformly bounded on `(0, ∞) × S^{n-1}`. -/
theorem continuousOn_duhamelOutgoingFun {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} {c₀ : ℝ}
    (hc₀ : c₀ ≠ 0) {S : ℝ → UnitSphere n → ℝ} {M : ℝ}
    (hcont : ∀ s > 0, Continuous (S s))
    (hmeas : ∀ w : outgoingHemisphere ν,
      AEStronglyMeasurable (fun s ↦ S s w.1) (volume.restrict (Set.Ioi 0)))
    (hbd : ∀ s > 0, ∀ w : UnitSphere n, ‖S s w‖ ≤ M) :
    Continuous (fun w : outgoingHemisphere ν ↦ duhamelOutgoingFun ν c₀ S w.1) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  set μ₀ : ℝ := |c₀ * ⟪w₀.1.1, ν⟫_ℝ|
  have hμ₀_pos : 0 < μ₀ := abs_pos.mpr (mul_ne_zero hc₀ (mem_outgoingHemisphere_iff.mp w₀.2).ne)
  have hμ_cont : Continuous (fun w : outgoingHemisphere ν ↦ |c₀ * ⟪w.1.1, ν⟫_ℝ|) :=
    (continuous_const.mul ((continuous_subtype_val.comp continuous_subtype_val).inner
      continuous_const)).abs
  let U : Set (outgoingHemisphere ν) := {w | μ₀ / 2 < |c₀ * ⟪w.1.1, ν⟫_ℝ|}
  have hU_mem : U ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_const hμ_cont).mem_nhds (by change μ₀ / 2 < μ₀; linarith)
  have hint_cont : ContinuousWithinAt
      (fun w : outgoingHemisphere ν ↦
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s / |c₀ * ⟪w.1.1, ν⟫_ℝ|) * S s w.1) U w₀ := by
    refine continuousWithinAt_of_dominated
      (bound := fun s ↦ Real.exp (-s / (|c₀| * ‖ν‖ + 1)) * max M 0) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun w ↦
        ((Real.continuous_exp.comp (continuous_neg.div_const _)).aestronglyMeasurable.restrict.mul
          (hmeas w))
    · refine eventually_of_mem self_mem_nhdsWithin fun w _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hμ_le : |c₀ * ⟪w.1.1, ν⟫_ℝ| ≤ |c₀| * ‖ν‖ + 1 := by
        rw [abs_mul]
        have h1 : |⟪w.1.1, ν⟫_ℝ| ≤ ‖ν‖ := (abs_real_inner_le_norm w.1.1 ν).trans
          (by rw [mem_sphere_zero_iff_norm.mp w.1.2, one_mul])
        nlinarith [abs_nonneg c₀]
      have hμ_pos : 0 < |c₀ * ⟪w.1.1, ν⟫_ℝ| :=
        abs_pos.mpr (mul_ne_zero hc₀ (mem_outgoingHemisphere_iff.mp w.2).ne)
      have hexp_le : Real.exp (-s / |c₀ * ⟪w.1.1, ν⟫_ℝ|) ≤
          Real.exp (-s / (|c₀| * ‖ν‖ + 1)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hs.le hμ_pos hμ_le
      exact mul_le_mul hexp_le ((hbd s hs w.1).trans (le_max_left M 0)) (norm_nonneg _)
        (Real.exp_pos _).le
    · have hB : 0 < |c₀| * ‖ν‖ + 1 := by positivity
      have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp (-s / (|c₀| * ‖ν‖ + 1))) (Set.Ioi 0) := by
        have hrew : (fun s : ℝ ↦ Real.exp (-s / (|c₀| * ‖ν‖ + 1))) =
            fun s ↦ Real.exp ((-(|c₀| * ‖ν‖ + 1)⁻¹) * s) := funext fun s ↦ by ring_nf
        rw [hrew]
        exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hB)) 0
      exact hexp.mul_const (max M 0)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      refine ContinuousAt.continuousWithinAt ?_
      have hne : |c₀ * ⟪w₀.1.1, ν⟫_ℝ| ≠ 0 := hμ₀_pos.ne'
      exact ((Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div hμ_cont.continuousAt hne)).mul
        ((hcont s hs).comp continuous_subtype_val).continuousAt)
  exact ((hμ_cont.continuousAt.inv₀ hμ₀_pos.ne').mul (hint_cont.continuousAt hU_mem))

/-- Truncated Duhamel outgoing operator on `{w ∈ S⁻_ν | |⟪w, ν⟫| ≥ δ}`: factors through
`C(S^{n-1}, ℝ)` via Arzelà–Ascoli and is therefore a compact operator `E →L[ℝ] L²(S⁻_ν)`. -/
private theorem isCompactOperator_truncated_duhamel {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : EuclideanSpace ℝ (Fin n)} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {L : ℝ → E →L[ℝ] C(UnitSphere n, ℝ)} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hL_norm : ∀ s > 0, ∀ x : E, ‖L s x‖ ≤ C₀ * ‖x‖)
    (hL_equi : ∀ s > 0, ∀ ε > 0, ∃ η > 0, ∀ u v : UnitSphere n, dist u v < η →
      ∀ x : E, ‖x‖ ≤ 1 → dist (L s x u) (L s x v) < ε)
    (hL_meas : ∀ x : E, ∀ w : UnitSphere n,
      AEStronglyMeasurable (fun s ↦ L s x w) (volume.restrict (Set.Ioi 0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Rδ : E →L[ℝ] Lp ℝ 2 (outgoingMeasure ν),
      IsCompactOperator Rδ ∧
      ∀ x : E, ∀ᵐ w : outgoingHemisphere ν ∂outgoingMeasure ν,
        Rδ x w = if δ ≤ |⟪w.1.1, ν⟫_ℝ| then
          duhamelOutgoingFun ν c₀ (fun s u ↦ L s x u) w.1 else 0 := by
  let Kset : Set (outgoingHemisphere ν) := {w | δ ≤ |⟪w.1.1, ν⟫_ℝ|}
  have hK_closed_sub : IsClosed Kset :=
    isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_subtype_val).inner continuous_const).abs)
  have hK_meas : MeasurableSet Kset := hK_closed_sub.measurableSet
  have hK_compact : IsCompact Kset := by
    let Tset : Set (UnitSphere n) := {u | ⟪u.1, ν⟫_ℝ ≤ -δ}
    have hT_compact : IsCompact Tset :=
      (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).isCompact
    have hT_sub : Tset ⊆ outgoingHemisphere ν := fun u hu ↦
      mem_outgoingHemisphere_iff.mpr (lt_of_le_of_lt hu (by linarith))
    let f : Tset → outgoingHemisphere ν := fun u ↦ ⟨u.1, hT_sub u.2⟩
    have hf_cont : Continuous f := continuous_subtype_val.subtype_mk _
    have himg : Set.range f = Kset := by
      ext w; simp only [Set.mem_range, Subtype.ext_iff, f, Kset, Tset, Set.mem_ofPred_eq]
      refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hw ↦ ?_⟩
      · have huT : ⟪u.1.1, ν⟫_ℝ ≤ -δ := u.2
        rw [← hu, abs_of_neg (mem_outgoingHemisphere_iff.mp (hT_sub u.2))]
        linarith
      · refine ⟨⟨w.1, ?_⟩, rfl⟩
        change ⟪w.1.1, ν⟫_ℝ ≤ -δ
        rw [abs_of_neg (mem_outgoingHemisphere_iff.mp w.2)] at hw
        linarith
    let _ : CompactSpace Tset := isCompact_iff_compactSpace.mp hT_compact
    rw [← himg]
    exact isCompact_range hf_cont
  let _ : CompactSpace Kset := isCompact_iff_compactSpace.mp hK_compact
  have hA_cont : ∀ x : E, Continuous (fun w : Kset ↦
      duhamelOutgoingFun ν c₀ (fun s u ↦ L s x u) w.1.1) := fun x ↦
    (continuousOn_duhamelOutgoingFun (M := C₀ * ‖x‖) hc₀
      (fun s _ ↦ (L s x).continuous) (fun w ↦ hL_meas x w.1)
      (fun s hs u ↦ ((L s x).norm_coe_le_norm u).trans (hL_norm s hs x))).comp
      continuous_subtype_val
  let AC : E →L[ℝ] C(Kset, ℝ) := LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun w ↦ duhamelOutgoingFun ν c₀ (fun s u ↦ L s x u) w.1.1, hA_cont x⟩
      map_add' := fun x y ↦ by
        ext w; simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, map_add,
          duhamelOutgoingFun_apply, mul_add]
        have hμ : 0 < |c₀ * ⟪w.1.1.1, ν⟫_ℝ| :=
          abs_pos.mpr (mul_ne_zero hc₀ (mem_outgoingHemisphere_iff.mp w.1.2).ne)
        rw [integral_add
          (integrableOn_attenuated_mul hμ (hL_meas x w.1.1) fun s hs ↦
            ((L s x).norm_coe_le_norm _).trans (hL_norm s hs x))
          (integrableOn_attenuated_mul hμ (hL_meas y w.1.1) fun s hs ↦
            ((L s y).norm_coe_le_norm _).trans (hL_norm s hs y)), mul_add]
      map_smul' := fun c x ↦ by
        ext w; simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, map_smul,
          RingHom.id_apply, smul_eq_mul, duhamelOutgoingFun_apply]
        have hrew : (fun s ↦ Real.exp (-s / |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) * (c * L s x w.1.1)) =
            fun s ↦ c * (Real.exp (-s / |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) * L s x w.1.1) :=
          funext fun _ ↦ by ring
        rw [hrew, integral_const_mul]; ring }
    C₀
    (fun x ↦ (ContinuousMap.norm_le _ (mul_nonneg hC₀ (norm_nonneg x))).mpr fun w ↦
      norm_duhamelOutgoingFun_le hc₀
        (fun s hs u _ ↦ ((L s x).norm_coe_le_norm u).trans (hL_norm s hs x)) w.1.2)
  have hAC_compact : IsCompactOperator AC := by
    change IsCompactOperator AC.toLinearMap
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall AC.toLinearMap zero_lt_one]
    let B1 := Metric.closedBall (0 : E) 1
    let fB : B1 → C(Kset, ℝ) := fun x ↦ AC x.1
    have himg_eq : (AC.toLinearMap '' B1 : Set C(Kset, ℝ)) = Set.range fB := by
      ext g; simp [fB, B1]
    rw [himg_eq]
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous ?_ fun w ↦
      ⟨Metric.closedBall (0 : ℝ) C₀, isCompact_closedBall 0 C₀, fun x ↦ by
        rw [mem_closedBall_zero_iff]
        have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
        exact (norm_duhamelOutgoingFun_le hc₀
          (fun s hs u _ ↦ ((L s x.1).norm_coe_le_norm u).trans (hL_norm s hs x.1)) w.1.2).trans
          (mul_le_of_le_one_right hC₀ hx1)⟩
    intro w₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    set μ₀ : ℝ := |c₀ * ⟪w₀.1.1.1, ν⟫_ℝ|
    have hμ₀_pos : 0 < μ₀ := abs_pos.mpr (mul_ne_zero hc₀ (mem_outgoingHemisphere_iff.mp w₀.1.2).ne)
    have hμ_ge : ∀ w : Kset, |c₀| * δ ≤ |c₀ * ⟪w.1.1.1, ν⟫_ℝ| := fun w ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left w.2 (abs_nonneg c₀)
    have hcδ_pos : 0 < |c₀| * δ := mul_pos (abs_pos.mpr hc₀) hδ
    set Mmax : ℝ := |c₀| * ‖ν‖ + 1
    have hMmax_pos : 0 < Mmax := by positivity
    have hμ_le_max : ∀ w : Kset, |c₀ * ⟪w.1.1.1, ν⟫_ℝ| ≤ Mmax := fun w ↦ by
      rw [abs_mul]
      have h1 : |⟪w.1.1.1, ν⟫_ℝ| ≤ ‖ν‖ := (abs_real_inner_le_norm w.1.1.1 ν).trans
        (by rw [mem_sphere_zero_iff_norm.mp w.1.1.2, one_mul])
      dsimp only [Mmax]; nlinarith [abs_nonneg c₀]
    by_contra hnot_equi
    rw [Metric.eventually_nhds_iff] at hnot_equi
    push Not at hnot_equi
    have hex_seq : ∀ k : ℕ, ∃ wk : Kset, dist wk w₀ < (1 : ℝ) / ((k : ℝ) + 1) ∧
        ∃ xk : B1, ε ≤ dist (fB xk wk) (fB xk w₀) := fun k ↦ by
      obtain ⟨wk, hwk, xk, hxk⟩ := hnot_equi (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨wk, hwk, xk, by rwa [dist_comm]⟩
    choose wk hwk xk hxk using hex_seq
    have hwk_tendsto : Tendsto wk atTop (𝓝 w₀) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hwk k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    let μk : ℕ → ℝ := fun k ↦ |c₀ * ⟪(wk k).1.1.1, ν⟫_ℝ|
    have hμk_tendsto : Tendsto μk atTop (𝓝 μ₀) := by
      have hcont_μ : Continuous (fun w : Kset ↦ |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) :=
        (continuous_const.mul
          (((continuous_subtype_val.comp continuous_subtype_val).comp
            continuous_subtype_val).inner continuous_const)).abs
      exact (hcont_μ.tendsto w₀).comp hwk_tendsto
    let gk : ℕ → ℝ → ℝ := fun k s ↦
      |(μk k)⁻¹ * Real.exp (-s / μk k) * L s (xk k).1 (wk k).1.1 -
        μ₀⁻¹ * Real.exp (-s / μ₀) * L s (xk k).1 w₀.1.1|
    have hgk_meas : ∀ k, AEStronglyMeasurable (gk k) (volume.restrict (Set.Ioi 0)) := fun k ↦ by
      have hm : ∀ (μ : ℝ) (u : UnitSphere n), AEStronglyMeasurable
          (fun s ↦ μ⁻¹ * Real.exp (-s / μ) * L s (xk k).1 u) (volume.restrict (Set.Ioi 0)) :=
        fun μ u ↦ ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_neg.div_const μ))).aestronglyMeasurable.restrict).mul (hL_meas (xk k).1 u)
      exact ((hm (μk k) (wk k).1.1).sub (hm μ₀ w₀.1.1)).norm
    let bound : ℝ → ℝ := fun s ↦ 2 * (|c₀| * δ)⁻¹ * C₀ * Real.exp (-s / Mmax)
    have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
      rw [show bound = fun s ↦ (2 * (|c₀| * δ)⁻¹ * C₀) * Real.exp ((-Mmax⁻¹) * s) from
        funext fun s ↦ by dsimp only [bound]; ring_nf]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hMmax_pos)) 0).const_mul _
    have hterm_le : ∀ (w : Kset) (x : B1) {s : ℝ}, 0 < s →
        |(|c₀ * ⟪w.1.1.1, ν⟫_ℝ|)⁻¹ * Real.exp (-s / |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) * L s x.1 w.1.1| ≤
          (|c₀| * δ)⁻¹ * C₀ * Real.exp (-s / Mmax) := fun w x {s} hs ↦ by
      have hμw_pos : 0 < |c₀ * ⟪w.1.1.1, ν⟫_ℝ| := lt_of_lt_of_le hcδ_pos (hμ_ge w)
      have hLw : |L s x.1 w.1.1| ≤ C₀ :=
        (((L s x.1).norm_coe_le_norm _).trans (hL_norm s hs x.1)).trans
          (mul_le_of_le_one_right hC₀ (mem_closedBall_zero_iff.mp x.2))
      have hexpw : Real.exp (-s / |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) ≤ Real.exp (-s / Mmax) := by
        apply Real.exp_le_exp.mpr; rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hs.le hμw_pos (hμ_le_max w)
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hμw_pos), abs_of_pos (Real.exp_pos _)]
      calc (|c₀ * ⟪w.1.1.1, ν⟫_ℝ|)⁻¹ * Real.exp (-s / |c₀ * ⟪w.1.1.1, ν⟫_ℝ|) * |L s x.1 w.1.1|
          ≤ (|c₀| * δ)⁻¹ * Real.exp (-s / Mmax) * C₀ :=
            mul_le_mul (mul_le_mul (inv_anti₀ hcδ_pos (hμ_ge w)) hexpw (Real.exp_pos _).le
              (inv_nonneg.mpr hcδ_pos.le)) hLw (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hcδ_pos.le) (Real.exp_pos _).le)
        _ = (|c₀| * δ)⁻¹ * C₀ * Real.exp (-s / Mmax) := by ring
    have hgk_le : ∀ k, ∀ᵐ s ∂volume.restrict (Set.Ioi 0), ‖gk k s‖ ≤ bound s := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have ht1 := hterm_le (wk k) (xk k) hs
      have ht2 := hterm_le w₀ (xk k) hs
      dsimp only [gk, μk, μ₀, bound]
      linarith [abs_sub ((μk k)⁻¹ * Real.exp (-s / μk k) * L s (xk k).1 (wk k).1.1)
        (μ₀⁻¹ * Real.exp (-s / μ₀) * L s (xk k).1 w₀.1.1)]
    have hgk_pt : ∀ᵐ s ∂volume.restrict (Set.Ioi 0), Tendsto (fun k ↦ gk k s) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Metric.tendsto_nhds]; intro η hη
      let η1 : ℝ := η / (2 * ((|c₀| * δ)⁻¹ + 1))
      have hη1 : 0 < η1 := by positivity
      obtain ⟨δs, hδs_pos, hδs⟩ := hL_equi s hs η1 hη1
      have hscal_lim : Tendsto (fun k ↦ (μk k)⁻¹ * Real.exp (-s / μk k)) atTop
          (𝓝 (μ₀⁻¹ * Real.exp (-s / μ₀))) :=
        (hμk_tendsto.inv₀ hμ₀_pos.ne').mul (Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.div hμk_tendsto hμ₀_pos.ne'))
      have hev_scal := Metric.tendsto_nhds.mp hscal_lim (η / (2 * (C₀ + 1))) (by positivity)
      have hev_w : ∀ᶠ k in atTop, dist (wk k).1.1 w₀.1.1 < δs :=
        Metric.tendsto_nhds.mp (((continuous_subtype_val.comp continuous_subtype_val).tendsto
          w₀).comp hwk_tendsto) δs hδs_pos
      filter_upwards [hev_scal, hev_w] with k hks hkw
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
      rw [Real.dist_eq] at hks
      have hx1 : ‖(xk k).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (xk k).2
      have hdiff_L : |L s (xk k).1 (wk k).1.1 - L s (xk k).1 w₀.1.1| < η1 := by
        rw [← Real.dist_eq]; exact hδs (wk k).1.1 w₀.1.1 hkw (xk k).1 hx1
      have hL0 : |L s (xk k).1 w₀.1.1| ≤ C₀ :=
        (((L s (xk k).1).norm_coe_le_norm _).trans (hL_norm s hs (xk k).1)).trans
          (mul_le_of_le_one_right hC₀ hx1)
      have hμk_pos : 0 < μk k := lt_of_lt_of_le hcδ_pos (hμ_ge (wk k))
      have hsc_bd : |(μk k)⁻¹ * Real.exp (-s / μk k)| ≤ (|c₀| * δ)⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hμk_pos), abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_right (inv_nonneg.mpr hμk_pos.le) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hμk_pos.le))).trans
          (inv_anti₀ hcδ_pos (hμ_ge (wk k)))
      have hsplit : gk k s ≤ |(μk k)⁻¹ * Real.exp (-s / μk k)| *
            |L s (xk k).1 (wk k).1.1 - L s (xk k).1 w₀.1.1| +
          |(μk k)⁻¹ * Real.exp (-s / μk k) - μ₀⁻¹ * Real.exp (-s / μ₀)| *
            |L s (xk k).1 w₀.1.1| := by
        dsimp only [gk]
        calc |(μk k)⁻¹ * Real.exp (-s / μk k) * L s (xk k).1 (wk k).1.1 -
                μ₀⁻¹ * Real.exp (-s / μ₀) * L s (xk k).1 w₀.1.1|
            = |((μk k)⁻¹ * Real.exp (-s / μk k)) *
                  (L s (xk k).1 (wk k).1.1 - L s (xk k).1 w₀.1.1) +
                ((μk k)⁻¹ * Real.exp (-s / μk k) - μ₀⁻¹ * Real.exp (-s / μ₀)) *
                  L s (xk k).1 w₀.1.1| := by ring_nf
          _ ≤ |((μk k)⁻¹ * Real.exp (-s / μk k)) *
                  (L s (xk k).1 (wk k).1.1 - L s (xk k).1 w₀.1.1)| +
                |((μk k)⁻¹ * Real.exp (-s / μk k) - μ₀⁻¹ * Real.exp (-s / μ₀)) *
                  L s (xk k).1 w₀.1.1| := abs_add_le _ _
          _ = _ := by
                rw [abs_mul ((μk k)⁻¹ * Real.exp (-s / μk k)),
                  abs_mul ((μk k)⁻¹ * Real.exp (-s / μk k) - μ₀⁻¹ * Real.exp (-s / μ₀))]
      have hpart1 : |(μk k)⁻¹ * Real.exp (-s / μk k)| *
          |L s (xk k).1 (wk k).1.1 - L s (xk k).1 w₀.1.1| < η / 2 :=
        (mul_le_mul hsc_bd hdiff_L.le (abs_nonneg _) (inv_nonneg.mpr hcδ_pos.le)).trans_lt
          ((mul_lt_mul_of_pos_right (lt_add_one _) hη1).trans_eq (by dsimp only [η1]; field_simp))
      have hpart2 : |(μk k)⁻¹ * Real.exp (-s / μk k) - μ₀⁻¹ * Real.exp (-s / μ₀)| *
          |L s (xk k).1 w₀.1.1| < η / 2 :=
        (mul_le_mul hks.le hL0 (abs_nonneg _) (by positivity)).trans_lt
          ((mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)).trans_eq (by field_simp))
      linarith
    have hint_lim : Tendsto (fun k ↦ ∫ s in Set.Ioi (0 : ℝ), gk k s) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence bound hgk_meas hbound_int hgk_le hgk_pt
    have hdist_le_int : ∀ k, dist (fB (xk k) (wk k)) (fB (xk k) w₀) ≤
        ∫ s in Set.Ioi (0 : ℝ), gk k s := fun k ↦ by
      rw [Real.dist_eq]
      change |duhamelOutgoingFun ν c₀ (fun s u ↦ L s (xk k).1 u) (wk k).1.1 -
          duhamelOutgoingFun ν c₀ (fun s u ↦ L s (xk k).1 u) w₀.1.1| ≤ _
      rw [duhamelOutgoingFun_apply, duhamelOutgoingFun_apply]
      have hμk_pos : 0 < μk k := lt_of_lt_of_le hcδ_pos (hμ_ge (wk k))
      have hint1 := (integrableOn_attenuated_mul hμk_pos (hL_meas (xk k).1 (wk k).1.1) fun s hs ↦
        ((L s (xk k).1).norm_coe_le_norm _).trans (hL_norm s hs (xk k).1)).const_mul (μk k)⁻¹
      have hint2 := (integrableOn_attenuated_mul hμ₀_pos (hL_meas (xk k).1 w₀.1.1) fun s hs ↦
        ((L s (xk k).1).norm_coe_le_norm _).trans (hL_norm s hs (xk k).1)).const_mul μ₀⁻¹
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hint1 hint2]
      exact (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun s ↦ by
          dsimp only [gk, μk, μ₀]; rw [Real.norm_eq_abs]; ring_nf))
    obtain ⟨K0, hK0⟩ := (Metric.tendsto_nhds.mp hint_lim (ε / 2) (half_pos hε)).exists
    have := (hxk K0).trans (hdist_le_int K0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hK0
    linarith
  classical
  let extFun : C(Kset, ℝ) → outgoingHemisphere ν → ℝ := fun g w ↦
    if hw : w ∈ Kset then g ⟨w, hw⟩ else 0
  have hext_memLp : ∀ g : C(Kset, ℝ), MemLp (extFun g) 2 (outgoingMeasure ν) := fun g ↦ by
    have hcont_on : ContinuousOn (extFun g) Kset := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : Kset.domRestrict (extFun g) = g :=
        funext fun w ↦ by dsimp only [Set.domRestrict, extFun]; simp [w.2]
      rw [hdom]; exact g.continuous
    have haesm_on : AEStronglyMeasurable (extFun g) ((outgoingMeasure ν).restrict Kset) :=
      hcont_on.aestronglyMeasurable hK_meas
    have haesm : AEStronglyMeasurable (extFun g) (outgoingMeasure ν) := by
      have hpeq : extFun g = Kset.piecewise (extFun g) (fun _ ↦ 0) :=
        funext fun w ↦ by by_cases hw : w ∈ Kset <;> simp [extFun, Set.piecewise, hw]
      rw [hpeq]
      exact (AEStronglyMeasurable.piecewise_iff hK_meas.nullMeasurableSet).mpr
        ⟨haesm_on, aestronglyMeasurable_const⟩
    exact MemLp.of_bound haesm ‖g‖ (ae_of_all _ fun w ↦ by
      dsimp only [extFun]
      split_ifs with hw
      · exact g.norm_coe_le_norm ⟨w, hw⟩
      · rw [norm_zero]; exact norm_nonneg g)
  set Cmeas : ℝ := √((outgoingMeasure ν Set.univ).toReal)
  have hCmeas_nn : 0 ≤ Cmeas := Real.sqrt_nonneg _
  let J : C(Kset, ℝ) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν) := LinearMap.mkContinuous
    { toFun := fun g ↦ (hext_memLp g).toLp (extFun g)
      map_add' := fun g₁ g₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w ↦ by
          dsimp only [extFun, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun w ↦ by
          dsimp only [extFun, Pi.smul_apply]; split_ifs <;> simp [smul_eq_mul]) }
    Cmeas
    (fun g ↦ by
      change ‖(hext_memLp g).toLp (extFun g)‖ ≤ Cmeas * ‖g‖
      have hsq : ‖(hext_memLp g).toLp (extFun g)‖ ^ 2 ≤ (Cmeas * ‖g‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : ∫ w, ⟪(hext_memLp g).toLp (extFun g) w,
            (hext_memLp g).toLp (extFun g) w⟫_ℝ ∂outgoingMeasure ν =
            ∫ w, (extFun g w) ^ 2 ∂outgoingMeasure ν :=
          integral_congr_ae ((hext_memLp g).coeFn_toLp.mono fun w hw ↦ by simp [hw, sq])
        rw [hcongr]
        have hle := integral_mono ((hext_memLp g).integrable_sq) (integrable_const (‖g‖ ^ 2))
          (fun w ↦ by
            dsimp only [extFun]
            split_ifs with hw
            · rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm ⟨w, hw⟩) 2
            · simp)
        refine hle.trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real, mul_pow,
          Real.sq_sqrt ENNReal.toReal_nonneg]
      nlinarith [norm_nonneg ((hext_memLp g).toLp (extFun g)),
        mul_nonneg hCmeas_nn (norm_nonneg g)])
  refine ⟨J.comp AC, hAC_compact.clm_comp J, fun x ↦ ?_⟩
  filter_upwards [(hext_memLp (AC x)).coeFn_toLp] with w hw
  change J (AC x) w = _
  rw [show J (AC x) = (hext_memLp (AC x)).toLp (extFun (AC x)) from rfl, hw]
  by_cases hmem : δ ≤ |⟪w.1.1, ν⟫_ℝ|
  · have hK : w ∈ Kset := hmem
    simp only [extFun, hK, ↓reduceDIte, hmem, ↓reduceIte]
    rfl
  · have hK : w ∉ Kset := hmem
    simp only [extFun, hK, ↓reduceDIte, hmem, ↓reduceIte]

/-- **Arzelà–Ascoli compactness of Duhamel half-space outgoing operators**: let `E` be a normed
space and `L : ℝ → E →L[ℝ] C(S^{n-1}, ℝ)` a family of operators uniformly bounded by `C₀` on
`(0, ∞)`, equicontinuous on the unit ball of `E` at each `s > 0`, and strongly measurable in `s`.
If `R : E →L[ℝ] L²(S⁻_ν)` has outgoing trace `duhamelOutgoingFun ν c₀ (L · x)` a.e. on `S⁻_ν`
(`c₀ ≠ 0`), then `R` is a compact operator. -/
theorem isCompactOperator_duhamelOutgoingOp {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : EuclideanSpace ℝ (Fin n)} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    {L : ℝ → E →L[ℝ] C(UnitSphere n, ℝ)} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hL_norm : ∀ s > 0, ∀ x : E, ‖L s x‖ ≤ C₀ * ‖x‖)
    (hL_equi : ∀ s > 0, ∀ ε > 0, ∃ η > 0, ∀ u v : UnitSphere n, dist u v < η →
      ∀ x : E, ‖x‖ ≤ 1 → dist (L s x u) (L s x v) < ε)
    (hL_meas : ∀ x : E, ∀ w : UnitSphere n,
      AEStronglyMeasurable (fun s ↦ L s x w) (volume.restrict (Set.Ioi 0)))
    (R : E →L[ℝ] Lp ℝ 2 (outgoingMeasure ν))
    (hR_ae : ∀ x : E, (R x : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν]
      fun w ↦ duhamelOutgoingFun ν c₀ (fun s u ↦ L s x u) w.1) :
    IsCompactOperator R := by
  have hδ_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
  choose Rk hRk_comp hRk_ae using fun k : ℕ ↦
    isCompactOperator_truncated_duhamel hc₀ hC₀ hL_norm hL_equi hL_meas (hδ_pos k)
  refine isCompactOperator_of_tendsto (l := atTop) (F := Rk) ?_ (Eventually.of_forall hRk_comp)
  let strip : ℕ → Set (outgoingHemisphere ν) :=
    fun k ↦ {w | |⟪w.1.1, ν⟫_ℝ| < (1 : ℝ) / ((k : ℝ) + 1)}
  have hstrip_meas : ∀ k, MeasurableSet (strip k) := fun k ↦
    (isOpen_lt (((continuous_subtype_val.comp continuous_subtype_val).inner
      continuous_const).abs) continuous_const).measurableSet
  have hstrip_anti : Antitone strip := fun i j hij w hw ↦
    lt_of_lt_of_le hw (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hstrip_iInter : (⋂ k : ℕ, strip k) = ∅ := by
    ext w; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, strip,
      Set.mem_ofPred_eq, not_lt]
    have hw_pos : 0 < |⟪w.1.1, ν⟫_ℝ| := abs_pos.mpr (mem_outgoingHemisphere_iff.mp w.2).ne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hw_pos
    exact ⟨k, hk.le⟩
  have hmeas_tendsto : Tendsto (fun k ↦ (outgoingMeasure ν (strip k)).toReal) atTop (𝓝 0) := by
    have henn := tendsto_measure_iInter_atTop (fun k ↦ (hstrip_meas k).nullMeasurableSet)
      hstrip_anti ⟨(0 : ℕ), measure_ne_top (outgoingMeasure ν) (strip 0)⟩
    rw [hstrip_iInter, measure_empty] at henn
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henn
  have hop_bound : ∀ k : ℕ, ‖Rk k - R‖ ≤ C₀ * √((outgoingMeasure ν (strip k)).toReal) := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC₀ (Real.sqrt_nonneg _)) fun x ↦ ?_
    change ‖(Rk k - R) x‖ ≤ C₀ * √((outgoingMeasure ν (strip k)).toReal) * ‖x‖
    have hsq : ‖(Rk k - R) x‖ ^ 2 ≤
        (C₀ * √((outgoingMeasure ν (strip k)).toReal) * ‖x‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : ∫ w, ⟪(Rk k - R) x w, (Rk k - R) x w⟫_ℝ ∂outgoingMeasure ν =
          ∫ w, ((Rk k - R) x w) ^ 2 ∂outgoingMeasure ν :=
        integral_congr_ae (ae_of_all _ fun w ↦ by simp [sq])
      rw [hcongr]
      have hae_diff : ∀ᵐ w : outgoingHemisphere ν ∂outgoingMeasure ν,
          ((Rk k - R) x w) ^ 2 ≤ (strip k).indicator (fun _ ↦ (C₀ * ‖x‖) ^ 2) w := by
        filter_upwards [Lp.coeFn_sub (Rk k x) (R x), hRk_ae k x, hR_ae x] with w hsub h1 h2
        rw [sub_apply, hsub, Pi.sub_apply, h1, h2]
        by_cases hw : (1 : ℝ) / ((k : ℝ) + 1) ≤ |⟪w.1.1, ν⟫_ℝ|
        · have hnot : w ∉ strip k := not_lt.mpr hw
          simp only [hw, ↓reduceIte, sub_self, zero_pow two_ne_zero, Set.indicator_of_notMem hnot,
            le_refl]
        · have hmem : w ∈ strip k := lt_of_not_ge hw
          simp only [hw, ↓reduceIte, zero_sub, neg_sq, Set.indicator_of_mem hmem]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (Real.norm_eq_abs _ ▸ norm_duhamelOutgoingFun_le hc₀
              (fun s hs u _ ↦ ((L s x).norm_coe_le_norm u).trans (hL_norm s hs x)) w.2) 2
      have hint_ind : Integrable ((strip k).indicator fun _ ↦ (C₀ * ‖x‖) ^ 2)
          (outgoingMeasure ν) :=
        (integrable_const _).indicator (hstrip_meas k)
      have hle := integral_mono_ae (Lp.memLp ((Rk k - R) x)).integrable_sq hint_ind hae_diff
      refine hle.trans_eq ?_
      rw [integral_indicator (hstrip_meas k), setIntegral_const, smul_eq_mul, Measure.real,
        mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring
    have hnn : 0 ≤ C₀ * √((outgoingMeasure ν (strip k)).toReal) * ‖x‖ :=
      mul_nonneg (mul_nonneg hC₀ (Real.sqrt_nonneg _)) (norm_nonneg x)
    nlinarith [norm_nonneg ((Rk k - R) x), hnn]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hop_bound ?_
  simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hmeas_tendsto).const_mul C₀
end KineticTransport
