/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.DuhamelAlbedo

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Space Classical Transport Uniqueness and Strictly Positive Albedo Theory

Theory (under standard Lean axioms) of classical half-space linear kinetic transport solutions,
normal-flux balance for
conservative collision operators, energy-Dirichlet uniqueness on `(0, ∞) × S^{n-1}`, strictly
positive albedo operators `R`, positivity-preserving wall reflection operators `P` (including
specular, Maxwell diffuse, and general prompt reflection kernels), and the Krein–Rutman /
Fredholm-index-zero existence and uniqueness of the positive boundary equilibrium `Θ ∈ L²(S⁺_ν)`
satisfying `ker (I - P ∘L R) = ℝ ∙ Θ`, `⟪W, Θ⟫ = 1`, and
`ker ((I - P ∘L R)†) = ℝ ∙ normalWeightIn ν`.

## Main declarations

- Classical half-space transport & standard Lean axioms flux/uniqueness:
  `IsClassicalHalfSpaceTransportSol`, `IsClassicalHalfSpaceTransportSol.add`,
  `IsClassicalHalfSpaceTransportSol.sub`, `IsClassicalHalfSpaceTransportSol.smul`,
  `integral_Ioi_source_eq_neg_boundary_flux_of_zero_mean_collision`,
  `eq_zero_of_halfSpace_transport_tendsto_const`,
  `eq_on_Ici_of_isClassicalHalfSpaceTransportSol_tendsto_const`.
- Strictly positive albedo & Krein–Rutman boundary equilibrium:
  `IsStrictlyPositiveAlbedo`, `IsPositivityPreservingWall`,
  `isPositivityPreservingWall_specularReflectionOp`,
  `isPositivityPreservingWall_diffuseReflectionOp`,
  `isPositivityPreservingWall_of_promptReflectionKernel`,
  `ker_compositeBoundaryOp_eq_span_of_strictlyPositive`,
  `ker_and_adjoint_ker_compositeBoundaryOp_of_strictlyPositive`,
  `existsUnique_equilibrium_and_adjoint_ker_of_strictlyPositive`.
- Base case (under standard Lean axioms) & hypothesis-sharpness counterexample:
  `bgk_milne_strictlyPositive_witness`, `not_isStrictlyPositiveAlbedo_adjoint_specular`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace KineticTransport

/-! ### 1. Classical Half-Space Transport Solutions, Normal-Flux Balance, and Uniqueness -/

private theorem integrable_sphere {n : ℕ} {f : UnitSphere n → ℝ} (hf : Continuous f) :
    Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem chordal_norm_mem_Icc {n : ℕ} (u v : UnitSphere n) :
    ‖u.1 - v.1‖ ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨norm_nonneg _, (norm_sub_le u.1 v.1).trans
    (by rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2]; norm_num)⟩

private theorem integrable_sphere_of_hemisphere_contOn {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ν ≠ 0) {g : UnitSphere n → ℝ} {M : ℝ} (hbdd : ∀ v, |g v| ≤ M)
    (hin : ContinuousOn g (incomingHemisphere ν)) (hout : ContinuousOn g (outgoingHemisphere ν)) :
    Integrable g (sphereMeasure n) := by
  have hunion : incomingHemisphere ν ∪ outgoingHemisphere ν =ᵐ[sphereMeasure n] Set.univ := by
    rw [ae_eq_univ, show (incomingHemisphere ν ∪ outgoingHemisphere ν)ᶜ = equatorSet ν by
      ext v; simp only [mem_compl_iff, mem_union, mem_incomingHemisphere_iff,
        mem_outgoingHemisphere_iff, mem_equatorSet_iff, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩]
    exact sphereMeasure_equator_eq_zero hν
  have hcont_u : ContinuousOn g (incomingHemisphere ν ∪ outgoingHemisphere ν) := by
    rw [continuousOn_open_iff ((isOpen_incomingHemisphere ν).union (isOpen_outgoingHemisphere ν))]
    intro s hs
    have h1 := (continuousOn_open_iff (isOpen_incomingHemisphere ν)).mp hin s hs
    have h2 := (continuousOn_open_iff (isOpen_outgoingHemisphere ν)).mp hout s hs
    rw [Set.union_inter_distrib_right]
    exact h1.union h2
  have haesm_u : AEStronglyMeasurable g
      ((sphereMeasure n).restrict (incomingHemisphere ν ∪ outgoingHemisphere ν)) :=
    hcont_u.aestronglyMeasurable
      ((measurableSet_incomingHemisphere ν).union (measurableSet_outgoingHemisphere ν))
  have haesm : AEStronglyMeasurable g (sphereMeasure n) := by
    rwa [Measure.restrict_congr_set hunion, Measure.restrict_univ] at haesm_u
  exact (integrable_const (max M 0)).mono' haesm (ae_of_all _ fun v ↦
    (Real.norm_eq_abs _).trans_le ((hbdd v).trans (le_max_left _ _)))

/-- Classical raywise solution `u : ℝ → UnitSphere n → ℝ` of the half-space linear kinetic
transport equation `c₀ ⟪v, ν⟫ ∂_r u(r, v) + σ (u(r, v) - (T_ℓ u(r))(v)) = src(r, v)` on
`[0, ∞) × S^{n-1}`. -/
structure IsClassicalHalfSpaceTransportSol {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (c₀ σ : ℝ) (ℓ : ℝ → ℝ) (src u : ℝ → UnitSphere n → ℝ) : Prop where
  /-- Continuity on `S^{n-1}` at every interior depth `r > 0`. -/
  cont_pos : ∀ r > 0, Continuous (u r)
  /-- Global boundedness on `[0, ∞) × S^{n-1}`. -/
  bdd : ∃ M_u : ℝ, ∀ r ≥ 0, ∀ v : UnitSphere n, |u r v| ≤ M_u
  /-- Right-continuity at `r = 0` along every non-grazing ray `⟪v, ν⟫ ≠ 0`. -/
  contWithinAt_zero : ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
    ContinuousWithinAt (fun r ↦ u r v) (Set.Ici 0) 0
  /-- Continuity of the incoming boundary trace on `S⁺_ν`. -/
  contOn_in : ContinuousOn (u 0) (incomingHemisphere ν)
  /-- Continuity of the outgoing boundary trace on `S⁻_ν`. -/
  contOn_out : ContinuousOn (u 0) (outgoingHemisphere ν)
  /-- Classical raywise transport ODE on `(0, ∞)` for `⟪v, ν⟫ ≠ 0`. -/
  ray_ode : ∀ r > 0, ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
    ∃ dfr : ℝ, HasDerivAt (fun s ↦ u s v) dfr r ∧
      c₀ * ⟪v.1, ν⟫_ℝ * dfr + σ * (u r v - turnAngleFun ℓ (u r) v) = src r v
  /-- Grazing-equator collision balance for `r ≥ 0` and `⟪v, ν⟫ = 0`. -/
  grazing_eq : ∀ r ≥ 0, ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ = 0 →
    σ * (u r v - turnAngleFun ℓ (u r) v) = src r v

/-- Scalar multiplication preserves `IsClassicalHalfSpaceTransportSol`. -/
theorem IsClassicalHalfSpaceTransportSol.smul {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    {c₀ σ : ℝ} {ℓ : ℝ → ℝ} {src u : ℝ → UnitSphere n → ℝ}
    (hu : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src u) (a : ℝ) :
    IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ (fun r v ↦ a * src r v) (fun r v ↦ a * u r v) where
  cont_pos r hr := continuous_const.mul (hu.cont_pos r hr)
  bdd := by
    obtain ⟨M, hM⟩ := hu.bdd
    exact ⟨|a| * max M 0, fun r hr v ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM r hr v).trans (le_max_left _ _)) (abs_nonneg a)⟩
  contWithinAt_zero v hv := (hu.contWithinAt_zero v hv).const_mul a
  contOn_in := continuousOn_const.mul hu.contOn_in
  contOn_out := continuousOn_const.mul hu.contOn_out
  ray_ode r hr v hv := by
    obtain ⟨dfr, hdfr, hbal⟩ := hu.ray_ode r hr v hv
    refine ⟨a * dfr, hdfr.const_mul a, ?_⟩
    have hT : turnAngleFun ℓ (fun w ↦ a * u r w) v = a * turnAngleFun ℓ (u r) v := by
      simp only [turnAngleFun_apply]
      rw [show (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * (a * u r w)) =
          fun w ↦ a * (ℓ ‖v.1 - w.1‖ * u r w) from funext fun _ ↦ by ring, integral_const_mul]
    rw [hT]; linear_combination a * hbal
  grazing_eq r hr v hv := by
    have hbal := hu.grazing_eq r hr v hv
    have hT : turnAngleFun ℓ (fun w ↦ a * u r w) v = a * turnAngleFun ℓ (u r) v := by
      simp only [turnAngleFun_apply]
      rw [show (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * (a * u r w)) =
          fun w ↦ a * (ℓ ‖v.1 - w.1‖ * u r w) from funext fun _ ↦ by ring, integral_const_mul]
    rw [hT]; linear_combination a * hbal

/-- Addition of classical half-space transport solutions (`ν ≠ 0`, `Continuous ℓ`). -/
theorem IsClassicalHalfSpaceTransportSol.add {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0)
    {c₀ σ : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {src₁ src₂ u₁ u₂ : ℝ → UnitSphere n → ℝ}
    (h₁ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src₁ u₁)
    (h₂ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src₂ u₂) :
    IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ
      (fun r v ↦ src₁ r v + src₂ r v) (fun r v ↦ u₁ r v + u₂ r v) where
  cont_pos r hr := (h₁.cont_pos r hr).add (h₂.cont_pos r hr)
  bdd := by
    obtain ⟨M₁, hM₁⟩ := h₁.bdd; obtain ⟨M₂, hM₂⟩ := h₂.bdd
    exact ⟨M₁ + M₂, fun r hr v ↦ (abs_add_le _ _).trans (add_le_add (hM₁ r hr v) (hM₂ r hr v))⟩
  contWithinAt_zero v hv := (h₁.contWithinAt_zero v hv).add (h₂.contWithinAt_zero v hv)
  contOn_in := h₁.contOn_in.add h₂.contOn_in
  contOn_out := h₁.contOn_out.add h₂.contOn_out
  ray_ode r hr v hv := by
    obtain ⟨d₁, hd₁, hb₁⟩ := h₁.ray_ode r hr v hv
    obtain ⟨d₂, hd₂, hb₂⟩ := h₂.ray_ode r hr v hv
    refine ⟨d₁ + d₂, hd₁.add hd₂, ?_⟩
    have hT : turnAngleFun ℓ (fun w ↦ u₁ r w + u₂ r w) v =
        turnAngleFun ℓ (u₁ r) v + turnAngleFun ℓ (u₂ r) v := by
      have hK : Continuous (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖) :=
        hℓ.comp (continuous_const.sub continuous_subtype_val).norm
      simp only [turnAngleFun_apply, mul_add]
      exact integral_add (integrable_sphere (hK.mul (h₁.cont_pos r hr)))
        (integrable_sphere (hK.mul (h₂.cont_pos r hr)))
    rw [hT]; linarith
  grazing_eq r hr v hv := by
    have hb₁ := h₁.grazing_eq r hr v hv
    have hb₂ := h₂.grazing_eq r hr v hv
    have hK : Continuous (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖) :=
      hℓ.comp (continuous_const.sub continuous_subtype_val).norm
    obtain ⟨M_K, hMK⟩ := isCompact_univ.bddAbove_image (hK.abs.continuousOn)
    have hint : ∀ {g : UnitSphere n → ℝ}, Integrable g (sphereMeasure n) →
        Integrable (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * g w) (sphereMeasure n) := fun hg ↦
      (hg.norm.const_mul (max M_K 0)).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (ae_of_all _ fun w ↦ by
          rw [norm_mul, Real.norm_eq_abs (ℓ _)]
          exact mul_le_mul_of_nonneg_right
            ((hMK (Set.mem_image_of_mem _ (Set.mem_univ w))).trans (le_max_left _ _))
            (norm_nonneg _))
    have hT : turnAngleFun ℓ (fun w ↦ u₁ r w + u₂ r w) v =
        turnAngleFun ℓ (u₁ r) v + turnAngleFun ℓ (u₂ r) v := by
      simp only [turnAngleFun_apply, mul_add]
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · obtain ⟨M₁, hM₁⟩ := h₁.bdd; obtain ⟨M₂, hM₂⟩ := h₂.bdd
        exact integral_add
          (hint (integrable_sphere_of_hemisphere_contOn hν (hM₁ 0 le_rfl)
            h₁.contOn_in h₁.contOn_out))
          (hint (integrable_sphere_of_hemisphere_contOn hν (hM₂ 0 le_rfl)
            h₂.contOn_in h₂.contOn_out))
      · exact integral_add (hint (integrable_sphere (h₁.cont_pos r hr_pos)))
          (hint (integrable_sphere (h₂.cont_pos r hr_pos)))
    rw [hT]; linarith

/-- Subtraction of classical half-space transport solutions (`ν ≠ 0`, `Continuous ℓ`). -/
theorem IsClassicalHalfSpaceTransportSol.sub {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ν ≠ 0)
    {c₀ σ : ℝ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {src₁ src₂ u₁ u₂ : ℝ → UnitSphere n → ℝ}
    (h₁ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src₁ u₁)
    (h₂ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src₂ u₂) :
    IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ
      (fun r v ↦ src₁ r v - src₂ r v) (fun r v ↦ u₁ r v - u₂ r v) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using h₁.add hν hℓ (h₂.smul (-1))

/-- Any constant profile `u ≡ c` solves the homogeneous classical half-space transport equation
whenever `ℓ` is unit-normalized. -/
theorem IsClassicalHalfSpaceTransportSol.const {n : ℕ} [NeZero n] (ν : EuclideanSpace ℝ (Fin n))
    (c₀ σ : ℝ) {ℓ : ℝ → ℝ}
    (hnorm : ∫ u : UnitSphere n, ℓ ‖u.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1)
    (c : ℝ) :
    IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ (fun _ _ ↦ 0) (fun _ _ ↦ c) where
  cont_pos _ _ := continuous_const
  bdd := ⟨|c|, fun _ _ _ ↦ le_rfl⟩
  contWithinAt_zero _ _ := continuousWithinAt_const
  contOn_in := continuousOn_const
  contOn_out := continuousOn_const
  ray_ode r _ v _ := ⟨0, hasDerivAt_const r c, by rw [turnAngleFun_const hnorm]; ring⟩
  grazing_eq _ _ _ _ := by rw [turnAngleFun_const hnorm]; ring

/-- Orthogonal covariance of `IsClassicalHalfSpaceTransportSol`: if `u` solves the half-space
transport equation for normal `ν` and `Q ∈ O(n)` is a linear isometry equivalence, then
`(r, v) ↦ u r (Q.symm.unitSphereEquiv v)` solves the half-space transport equation for normal
`Q ν` with source `(r, v) ↦ src r (Q.symm.unitSphereEquiv v)`. -/
theorem IsClassicalHalfSpaceTransportSol.comp_linearIsometryEquiv {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} {c₀ σ : ℝ} {ℓ : ℝ → ℝ}
    {src u : ℝ → UnitSphere n → ℝ}
    (hu : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src u)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsClassicalHalfSpaceTransportSol (Q ν) c₀ σ ℓ
      (fun r v ↦ src r (Q.symm.unitSphereEquiv v))
      (fun r v ↦ u r (Q.symm.unitSphereEquiv v)) := by
  have hQ_cont : Continuous Q.symm.unitSphereEquiv :=
    Q.symm.isometry_unitSphereEquiv.continuous
  have hQ_in : ∀ v ∈ incomingHemisphere (Q ν),
      Q.symm.unitSphereEquiv v ∈ incomingHemisphere ν := fun v hv ↦ by
    rw [mem_incomingHemisphere_iff] at hv ⊢
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    rwa [← Q.inner_map_map (Q.symm v.1) ν, Q.apply_symm_apply]
  have hQ_out : ∀ v ∈ outgoingHemisphere (Q ν),
      Q.symm.unitSphereEquiv v ∈ outgoingHemisphere ν := fun v hv ↦ by
    rw [mem_outgoingHemisphere_iff] at hv ⊢
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    rwa [← Q.inner_map_map (Q.symm v.1) ν, Q.apply_symm_apply]
  have hT_rot : ∀ r v, turnAngleFun ℓ (fun w ↦ u r (Q.symm.unitSphereEquiv w)) v =
      turnAngleFun ℓ (u r) (Q.symm.unitSphereEquiv v) := fun r v ↦ by
    simp only [turnAngleFun_apply]
    let me : UnitSphere n ≃ᵐ UnitSphere n :=
      Q.symm.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
    have hcoe : (me : UnitSphere n → UnitSphere n) = Q.symm.unitSphereEquiv :=
      funext fun w ↦ Subtype.ext (by simp [me])
    have hmp : MeasurePreserving me (sphereMeasure n) (sphereMeasure n) :=
      hcoe ▸ measurePreserving_unitSphereEquiv Q.symm
    rw [← hmp.integral_comp' (fun z ↦ ℓ ‖(Q.symm.unitSphereEquiv v).1 - z.1‖ * u r z)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hcoe]
    have hnorm_eq : ‖(Q.symm.unitSphereEquiv v).1 - (Q.symm.unitSphereEquiv w).1‖ =
        ‖v.1 - w.1‖ := by
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
      rw [← map_sub Q.symm, Q.symm.norm_map]
    rw [hnorm_eq]
  refine
    { cont_pos := fun r hr ↦ (hu.cont_pos r hr).comp hQ_cont
      bdd := by obtain ⟨M, hM⟩ := hu.bdd; exact ⟨M, fun r hr v ↦ hM r hr _⟩
      contWithinAt_zero := fun v hv ↦ hu.contWithinAt_zero _ (by
        intro h0; apply hv
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          ← Q.inner_map_map (Q.symm v.1) ν, Q.apply_symm_apply] at h0
        exact h0)
      contOn_in := hu.contOn_in.comp hQ_cont.continuousOn hQ_in
      contOn_out := hu.contOn_out.comp hQ_cont.continuousOn hQ_out
      ray_ode := fun r hr v hv ↦ ?_
      grazing_eq := fun r hr v hv ↦ ?_ }
  · have hinner_eq : ⟪(Q.symm.unitSphereEquiv v).1, ν⟫_ℝ = ⟪v.1, Q ν⟫_ℝ := by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        ← Q.inner_map_map (Q.symm v.1) ν, Q.apply_symm_apply]
    obtain ⟨dfr, hdfr, hbal⟩ := hu.ray_ode r hr (Q.symm.unitSphereEquiv v) (hinner_eq ▸ hv)
    exact ⟨dfr, hdfr, by rw [hT_rot, ← hinner_eq]; exact hbal⟩
  · have hinner_eq : ⟪(Q.symm.unitSphereEquiv v).1, ν⟫_ℝ = ⟪v.1, Q ν⟫_ℝ := by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        ← Q.inner_map_map (Q.symm v.1) ν, Q.apply_symm_apply]
    rw [hT_rot]
    exact hu.grazing_eq r hr (Q.symm.unitSphereEquiv v) (hinner_eq.trans hv)

/-- **Normal-flux balance for classical half-space kinetic equations with conservative collisions**:
if `c₀ ⟪v, ν⟫ ∂_r u + col(r, v) = src(r, v)` on `r > 0` (`⟪v, ν⟫ ≠ 0`), `∫ col(r, v) dσ(v) = 0`,
and `u(r, ·) → c_inf` in `L¹(S^{n-1})` as `r → ∞`, then
`∫_{r > 0} (∫_{S^{n-1}} src(r, v) dσ(v)) dr = -c₀ ∫_{S^{n-1}} ⟪v, ν⟫ u(0, v) dσ(v)`. -/
theorem integral_Ioi_source_eq_neg_boundary_flux_of_zero_mean_collision {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c₀ : ℝ)
    {u col src : ℝ → UnitSphere n → ℝ}
    (hu_cont : ∀ r > 0, Continuous (u r))
    (hcol_cont : ∀ r > 0, Continuous (col r))
    (hsrc_cont : ∀ r > 0, Continuous (src r))
    (hcol_zero : ∀ r > 0, ∫ v : UnitSphere n, col r v ∂sphereMeasure n = 0)
    {M_u : ℝ} (hu_bdd : ∀ r ≥ 0, ∀ v : UnitSphere n, |u r v| ≤ M_u)
    (hloc_col : ∀ r₀ > 0, ∃ δ > 0, ∃ M_c : ℝ, ∀ r, |r - r₀| < δ → ∀ v, |col r v| ≤ M_c)
    {B : ℝ → ℝ} (hB_cont : ContinuousOn B (Set.Ici 0)) (hB_int : IntegrableOn B (Set.Ioi 0))
    (hsrc_bdd : ∀ r > 0, ∀ v : UnitSphere n, |src r v| ≤ B r)
    (hu_zero : ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
      ContinuousWithinAt (fun r ↦ u r v) (Set.Ici 0) 0)
    (heq : ∀ r > 0, ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
      ∃ dfr : ℝ, HasDerivAt (fun s ↦ u s v) dfr r ∧ c₀ * ⟪v.1, ν⟫_ℝ * dfr + col r v = src r v)
    {c_inf : ℝ}
    (hu_inf : Tendsto (fun r ↦ ∫ v : UnitSphere n, |u r v - c_inf| ∂sphereMeasure n)
      atTop (𝓝 0)) :
    ∫ r in Set.Ioi (0 : ℝ), (∫ v : UnitSphere n, src r v ∂sphereMeasure n) =
      -c₀ * ∫ v : UnitSphere n, ⟪v.1, ν⟫_ℝ * u 0 v ∂sphereMeasure n := by
  have hν_ne : ν ≠ 0 := fun h ↦ by simp [h] at hν
  have heq_null : ∀ᵐ v : UnitSphere n ∂sphereMeasure n, ⟪v.1, ν⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun v hv ↦ mem_equatorSet_iff.mpr (not_not.mp hv))
      (sphereMeasure_equator_eq_zero hν_ne)
  let J : ℝ → ℝ := fun r ↦ ∫ v : UnitSphere n, c₀ * ⟪v.1, ν⟫_ℝ * u r v ∂sphereMeasure n
  let S : ℝ → ℝ := fun r ↦ ∫ v : UnitSphere n, src r v ∂sphereMeasure n
  have hJ_deriv : ∀ r₀ ∈ Set.Ioi (0 : ℝ), HasDerivAt J (S r₀) r₀ := fun r₀ (hr₀ : 0 < r₀) ↦ by
    obtain ⟨δ₁, hδ₁, M_c, hMc⟩ := hloc_col r₀ hr₀
    obtain ⟨M_B, hMB⟩ := isCompact_Icc.bddAbove_image (hB_cont.mono Set.Icc_subset_Ici_self)
    set δ : ℝ := min (r₀ / 2) (min δ₁ 1)
    have hδ : 0 < δ := lt_min (half_pos hr₀) (lt_min hδ₁ zero_lt_one)
    have hball_pos : ∀ r ∈ Metric.ball r₀ δ, 0 < r := fun r hr ↦ by
      have hr' : |r - r₀| < δ := by simpa [Real.dist_eq] using hr
      have hd : |r - r₀| < r₀ / 2 := hr'.trans_le (min_le_left _ _)
      linarith [(abs_lt.mp hd).1]
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r (v : UnitSphere n) ↦ c₀ * ⟪v.1, ν⟫_ℝ * u r v)
      (F' := fun r (v : UnitSphere n) ↦ src r v - col r v)
      (bound := fun _ : UnitSphere n ↦ max M_B 0 + max M_c 0)
      (ball_mem_nhds r₀ hδ)
      (eventually_of_mem (ball_mem_nhds r₀ hδ) fun r hr ↦
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          (hu_cont r (hball_pos r hr))).aestronglyMeasurable)
      (integrable_sphere
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          (hu_cont r₀ hr₀)))
      ((hsrc_cont r₀ hr₀).sub (hcol_cont r₀ hr₀)).aestronglyMeasurable
      (ae_of_all _ fun v r hr ↦ by
        have hr_pos : 0 < r := hball_pos r hr
        have hr' : |r - r₀| < δ := by simpa [Real.dist_eq] using hr
        have hd1 : |r - r₀| < δ₁ :=
          hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hd2 : |r - r₀| < 1 :=
          hr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hr_icc : r ∈ Set.Icc (0 : ℝ) (r₀ + 1) := ⟨hr_pos.le, by linarith [(abs_lt.mp hd2).2]⟩
        have hB_le : B r ≤ max M_B 0 :=
          (hMB (Set.mem_image_of_mem B hr_icc)).trans (le_max_left _ _)
        rw [Real.norm_eq_abs]
        linarith [abs_sub (src r v) (col r v), hsrc_bdd r hr_pos v, hMc r hd1 v,
          le_max_left M_c 0])
      (integrable_const _)
      (heq_null.mono fun v hv r hr ↦ by
        obtain ⟨dfr, hdfr, hbal⟩ := heq r (hball_pos r hr) v hv
        exact (hdfr.const_mul (c₀ * ⟪v.1, ν⟫_ℝ)).congr_deriv (by linarith [hbal]))
    have hval : ∫ v : UnitSphere n, (src r₀ v - col r₀ v) ∂sphereMeasure n = S r₀ := by
      rw [integral_sub (integrable_sphere (hsrc_cont r₀ hr₀))
        (integrable_sphere (hcol_cont r₀ hr₀)), hcol_zero r₀ hr₀, sub_zero]
    exact hval ▸ hd.2
  have hJ_zero : ContinuousWithinAt J (Set.Ici 0) 0 := by
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    exact tendsto_integral_filter_of_dominated_convergence
      (fun _ : UnitSphere n ↦ |c₀| * max M_u 0)
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          (hu_cont r hr)).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hvn : |⟪v.1, ν⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v.1 ν).trans_eq
          (by rw [mem_sphere_zero_iff_norm.mp v.2, hν, mul_one])
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg c₀) hvn)
          ((hu_bdd r hr.le v).trans (le_max_left _ _)) (abs_nonneg _) (abs_nonneg c₀))
      (integrable_const _)
      (heq_null.mono fun v hv ↦
        ((hu_zero v hv).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).const_mul _)
  have hJ_cont_ioi : ContinuousOn J (Set.Ioi 0) := fun r hr ↦
    (hJ_deriv r hr).continuousAt.continuousWithinAt
  have hS_meas : AEStronglyMeasurable S (volume.restrict (Set.Ioi 0)) := by
    let dq : ℕ → ℝ → ℝ := fun k r ↦ ((k : ℝ) + 1) * (J (r + ((k : ℝ) + 1)⁻¹) - J r)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := dq) (fun k ↦ ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hshift : ContinuousOn (fun r : ℝ ↦ r + ((k : ℝ) + 1)⁻¹) (Set.Ioi 0) :=
        (continuous_id.add continuous_const).continuousOn
      exact continuousOn_const.mul
        ((hJ_cont_ioi.comp hshift fun r (hr : 0 < r) ↦ by
          change 0 < r + ((k : ℝ) + 1)⁻¹; positivity).sub hJ_cont_ioi)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hJ_deriv r hr)).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun k : ℕ ↦ ne_of_gt (by positivity)))
      exact hslope.congr fun k ↦ by
        simp only [Function.comp_apply, dq, one_div, inv_inv, smul_eq_mul]
  have hS_int : IntegrableOn S (Set.Ioi 0) :=
    (hB_int.const_mul (sphereArea n)).mono' hS_meas
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ by
        have h1 : ‖S r‖ ≤ ∫ _ : UnitSphere n, B r ∂sphereMeasure n :=
          norm_integral_le_of_norm_le (integrable_const _)
            (ae_of_all _ fun v ↦ (Real.norm_eq_abs _).trans_le (hsrc_bdd r hr v))
        exact h1.trans_eq (by rw [integral_const, smul_eq_mul, ← sphereArea_def]))
  have hJ_top : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hu_inf.const_mul |c₀|)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hc0 : ∫ v : UnitSphere n, c₀ * ⟪v.1, ν⟫_ℝ * c_inf ∂sphereMeasure n = 0 := by
      have hlin : (fun v : UnitSphere n ↦ c₀ * ⟪v.1, ν⟫_ℝ * c_inf) =
          fun v ↦ (c₀ * c_inf) * ⟪v.1, ν⟫_ℝ := funext fun _ ↦ by ring
      rw [hlin, integral_const_mul, integral_sphere_inner_eq_zero ν, mul_zero]
    have hdiff : J r = ∫ v : UnitSphere n, c₀ * ⟪v.1, ν⟫_ℝ * (u r v - c_inf) ∂sphereMeasure n := by
      dsimp only [J]
      rw [← sub_zero (∫ v : UnitSphere n, c₀ * ⟪v.1, ν⟫_ℝ * u r v ∂sphereMeasure n), ← hc0,
        ← integral_sub
          (integrable_sphere (f := fun v ↦ c₀ * ⟪v.1, ν⟫_ℝ * u r v)
            ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
              (hu_cont r hr)))
          (integrable_sphere (f := fun v ↦ c₀ * ⟪v.1, ν⟫_ℝ * c_inf)
            ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
              continuous_const))]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; ring)
    rw [hdiff]
    refine (norm_integral_le_of_norm_le
      (integrable_sphere (f := fun v ↦ |c₀| * |u r v - c_inf|)
        (continuous_const.mul (((hu_cont r hr).sub continuous_const).abs)))
      (ae_of_all _ fun v ↦ ?_)).trans_eq (integral_const_mul |c₀| _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hvn : |⟪v.1, ν⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v.1 ν).trans_eq
      (by rw [mem_sphere_zero_iff_norm.mp v.2, hν, mul_one])
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c₀) hvn) (abs_nonneg _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hJ_zero hJ_deriv hS_int hJ_top
  have hJ0 : J 0 = c₀ * ∫ v : UnitSphere n, ⟪v.1, ν⟫_ℝ * u 0 v ∂sphereMeasure n := by
    dsimp only [J]
    simp_rw [mul_assoc]
    exact integral_const_mul c₀ _
  linarith

/-- **Uniqueness of classical half-space kinetic transport solutions (under standard Lean axioms)**:
for `2 ≤ n`, `‖ν‖ = 1`, `c₀ > 0`, `σ > 0`, and continuous nonnegative unit-normalized `ℓ`, any
bounded classical solution `u` on `(0, ∞) × S^{n-1}` of
`c₀ ⟪v, ν⟫ ∂_r u + σ (u - T_ℓ u) = 0` with zero incoming trace on `S⁺_ν` that converges in
`L¹(S^{n-1})` to a constant `c_inf` as `r → ∞` vanishes identically (`c_inf = 0`, `u ≡ 0`). -/
theorem eq_zero_of_halfSpace_transport_tendsto_const {n : ℕ} (hn : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {c₀ σ : ℝ} (hc₀ : 0 < c₀) (hσ : 0 < σ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    {u : ℝ → UnitSphere n → ℝ}
    (hu_cont : ∀ r > 0, Continuous (u r))
    {M_u : ℝ} (hu_bdd : ∀ r ≥ 0, ∀ v : UnitSphere n, |u r v| ≤ M_u)
    (hu_zero : ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
      ContinuousWithinAt (fun r ↦ u r v) (Set.Ici 0) 0)
    (hu_in : ∀ v ∈ incomingHemisphere ν, u 0 v = 0)
    (heq : ∀ r > 0, ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 →
      ∃ dfr : ℝ, HasDerivAt (fun s ↦ u s v) dfr r ∧
        c₀ * ⟪v.1, ν⟫_ℝ * dfr + σ * (u r v - turnAngleFun ℓ (u r) v) = 0)
    {c_inf : ℝ}
    (hu_inf : Tendsto (fun r ↦ ∫ v : UnitSphere n, |u r v - c_inf| ∂sphereMeasure n)
      atTop (𝓝 0)) :
    c_inf = 0 ∧ (∀ r > 0, ∀ v : UnitSphere n, u r v = 0) ∧
      (∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 → u 0 v = 0) := by
  have : NeZero n := ⟨by omega⟩
  have hnorm0 : ∫ w : UnitSphere n, ℓ ‖w.1 - EuclideanSpace.single 0 1‖ ∂sphereMeasure n = 1 :=
    hnorm
  have hν_ne : ν ≠ 0 := fun h ↦ by simp [h] at hν
  have heq_null : ∀ᵐ v : UnitSphere n ∂sphereMeasure n, ⟪v.1, ν⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun v hv ↦ mem_equatorSet_iff.mpr (not_not.mp hv))
      (sphereMeasure_equator_eq_zero hν_ne)
  let E : ℝ → ℝ := fun r ↦ ∫ v : UnitSphere n, (c₀ / 2) * ⟪v.1, ν⟫_ℝ * (u r v) ^ 2 ∂sphereMeasure n
  let D : ℝ → ℝ := fun r ↦ ∫ v : UnitSphere n, u r v * (u r v - turnAngleFun ℓ (u r) v)
    ∂sphereMeasure n
  have hTu_bdd : ∀ {r : ℝ}, 0 < r → ∀ v : UnitSphere n,
      |turnAngleFun ℓ (u r) v| ≤ max M_u 0 := fun {r} hr v ↦ by
    rw [turnAngleFun_apply, ← Real.norm_eq_abs]
    have hK_cont : Continuous (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖) :=
      hℓ.comp (continuous_const.sub continuous_subtype_val).norm
    refine (norm_integral_le_of_norm_le
      (integrable_sphere (f := fun w ↦ ℓ ‖v.1 - w.1‖ * max M_u 0) (hK_cont.mul continuous_const))
      (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg _ (chordal_norm_mem_Icc v w))]
      exact mul_le_mul_of_nonneg_left ((hu_bdd r hr.le w).trans (le_max_left _ _))
        (hnonneg _ (chordal_norm_mem_Icc v w))
    · rw [integral_mul_const, integral_chordal_eq_of_unit, hnorm0, one_mul]
  have hE_deriv : ∀ r₀ > 0, HasDerivAt E (-σ * D r₀) r₀ := fun r₀ hr₀ ↦ by
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r (v : UnitSphere n) ↦ (c₀ / 2) * ⟪v.1, ν⟫_ℝ * (u r v) ^ 2)
      (F' := fun r (v : UnitSphere n) ↦ -σ * (u r v * (u r v - turnAngleFun ℓ (u r) v)))
      (bound := fun _ : UnitSphere n ↦ 2 * σ * (max M_u 0) ^ 2)
      (ball_mem_nhds r₀ (half_pos hr₀))
      (eventually_of_mem (ball_mem_nhds r₀ (half_pos hr₀)) fun r hr ↦ by
        have hr_pos : 0 < r := by
          have hd1 : |r - r₀| < r₀ / 2 := by simpa [Real.dist_eq] using hr
          linarith [(abs_lt.mp hd1).1]
        exact ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          ((hu_cont r hr_pos).pow 2)).aestronglyMeasurable)
      (integrable_sphere
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          ((hu_cont r₀ hr₀).pow 2)))
      (continuous_const.mul ((hu_cont r₀ hr₀).mul
        ((hu_cont r₀ hr₀).sub
          (continuous_turnAngleFun hℓ (integrable_sphere (hu_cont r₀ hr₀)))))).aestronglyMeasurable
      (ae_of_all _ fun v r hr ↦ by
        have hr_pos : 0 < r := by
          have hd1 : |r - r₀| < r₀ / 2 := by simpa [Real.dist_eq] using hr
          linarith [(abs_lt.mp hd1).1]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hσ, abs_mul]
        have hu1 : |u r v| ≤ max M_u 0 := (hu_bdd r hr_pos.le v).trans (le_max_left _ _)
        have hu2 : |u r v - turnAngleFun ℓ (u r) v| ≤ 2 * max M_u 0 := by
          linarith [abs_sub (u r v) (turnAngleFun ℓ (u r) v), hu1, hTu_bdd hr_pos v]
        calc σ * (|u r v| * |u r v - turnAngleFun ℓ (u r) v|)
            ≤ σ * (max M_u 0 * (2 * max M_u 0)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hu1 hu2 (abs_nonneg _) (le_max_right _ _))
                hσ.le
          _ = 2 * σ * (max M_u 0) ^ 2 := by ring)
      (integrable_const _)
      (heq_null.mono fun v hv r hr ↦ by
        have hr_pos : 0 < r := by
          have hd1 : |r - r₀| < r₀ / 2 := by simpa [Real.dist_eq] using hr
          linarith [(abs_lt.mp hd1).1]
        obtain ⟨dfr, hdfr, hbal⟩ := heq r hr_pos v hv
        have hsq : HasDerivAt (fun s ↦ (u s v) ^ 2) (2 * u r v * dfr) r :=
          ((hdfr.mul hdfr).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ sq (u s v))).congr_deriv (by ring)
        refine (hsq.const_mul ((c₀ / 2) * ⟪v.1, ν⟫_ℝ)).congr_deriv ?_
        have hmul : c₀ * ⟪v.1, ν⟫_ℝ * dfr = -σ * (u r v - turnAngleFun ℓ (u r) v) := by
          linarith [hbal]
        linear_combination (u r v) * hmul)
    rw [integral_const_mul] at hd
    exact hd.2
  have hE_zero : ContinuousWithinAt E (Set.Ici 0) 0 := by
    refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    exact tendsto_integral_filter_of_dominated_convergence
      (fun _ : UnitSphere n ↦ (c₀ / 2) * (max M_u 0) ^ 2)
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          ((hu_cont r hr).pow 2)).aestronglyMeasurable)
      (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ae_of_all _ fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (half_pos hc₀)]
        have hvn : |⟪v.1, ν⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v.1 ν).trans_eq
          (by rw [mem_sphere_zero_iff_norm.mp v.2, hν, mul_one])
        have hu1 : |(u r v) ^ 2| ≤ (max M_u 0) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((hu_bdd r hr.le v).trans (le_max_left _ _)) 2
        exact mul_le_mul (mul_le_of_le_one_right (half_pos hc₀).le hvn) hu1
          (abs_nonneg _) (half_pos hc₀).le)
      (integrable_const _)
      (heq_null.mono fun v hv ↦
        (((hu_zero v hv).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).pow 2).const_mul _)
  have hE_cont_on : ContinuousOn E (Set.Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hE_zero
    · exact (hE_deriv r hr_pos).continuousAt.continuousWithinAt
  have hE_anti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hE_cont_on
      (fun r hr ↦ by
        have hr_pos : 0 < r := by rwa [interior_Ici, Set.mem_Ioi] at hr
        exact (hE_deriv r hr_pos).hasDerivWithinAt)
      (fun r hr ↦ by
        have hr_pos : 0 < r := by rwa [interior_Ici, Set.mem_Ioi] at hr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le)
          (integral_mul_sub_turnAngleFun_nonneg hℓ hnonneg hnorm0 (hu_cont r hr_pos)))
  have hE0_nonpos : E 0 ≤ 0 := integral_nonpos fun v ↦ by
    dsimp only
    rcases lt_or_ge 0 ⟪v.1, ν⟫_ℝ with hpos | hle0
    · rw [hu_in v (mem_incomingHemisphere_iff.mpr hpos)]; simp
    · exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (half_pos hc₀).le hle0) (sq_nonneg _)
  have hE_top : Tendsto E atTop (𝓝 0) := by
    set K : ℝ := (c₀ / 2) * (max M_u 0 + |c_inf|)
    refine squeeze_zero_norm' ?_ (by simpa using hu_inf.const_mul K)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hc0 : ∫ v : UnitSphere n, (c₀ / 2) * ⟪v.1, ν⟫_ℝ * c_inf ^ 2 ∂sphereMeasure n = 0 := by
      have hlin : (fun v : UnitSphere n ↦ (c₀ / 2) * ⟪v.1, ν⟫_ℝ * c_inf ^ 2) =
          fun v ↦ ((c₀ / 2) * c_inf ^ 2) * ⟪v.1, ν⟫_ℝ := funext fun _ ↦ by ring
      rw [hlin, integral_const_mul, integral_sphere_inner_eq_zero ν, mul_zero]
    have hdiff : E r = ∫ v : UnitSphere n,
        (c₀ / 2) * ⟪v.1, ν⟫_ℝ * ((u r v) ^ 2 - c_inf ^ 2) ∂sphereMeasure n := by
      dsimp only [E]
      rw [← sub_zero (∫ v : UnitSphere n, (c₀ / 2) * ⟪v.1, ν⟫_ℝ * (u r v) ^ 2 ∂sphereMeasure n),
        ← hc0, ← integral_sub
          (integrable_sphere (f := fun v ↦ (c₀ / 2) * ⟪v.1, ν⟫_ℝ * (u r v) ^ 2)
            ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
              ((hu_cont r hr).pow 2)))
          (integrable_sphere (f := fun v ↦ (c₀ / 2) * ⟪v.1, ν⟫_ℝ * c_inf ^ 2)
            ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
              continuous_const))]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; ring)
    rw [hdiff]
    refine (norm_integral_le_of_norm_le
      (integrable_sphere (f := fun v ↦ K * |u r v - c_inf|)
        (continuous_const.mul (((hu_cont r hr).sub continuous_const).abs)))
      (ae_of_all _ fun v ↦ ?_)).trans_eq (integral_const_mul K _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (half_pos hc₀),
      show (u r v) ^ 2 - c_inf ^ 2 = (u r v - c_inf) * (u r v + c_inf) by ring, abs_mul]
    have hvn : |⟪v.1, ν⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm v.1 ν).trans_eq
      (by rw [mem_sphere_zero_iff_norm.mp v.2, hν, mul_one])
    have hsum_le : |u r v + c_inf| ≤ max M_u 0 + |c_inf| :=
      (abs_add_le _ _).trans (add_le_add ((hu_bdd r hr.le v).trans (le_max_left _ _)) le_rfl)
    calc (c₀ / 2) * |⟪v.1, ν⟫_ℝ| * (|u r v - c_inf| * |u r v + c_inf|)
        ≤ (c₀ / 2) * (|u r v - c_inf| * (max M_u 0 + |c_inf|)) :=
          mul_le_mul (mul_le_of_le_one_right (half_pos hc₀).le hvn)
            (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (by positivity) (half_pos hc₀).le
      _ = K * |u r v - c_inf| := by dsimp only [K]; ring
  have hE_eq_zero : ∀ r ≥ 0, E r = 0 := fun r hr ↦ by
    have hge0 : 0 ≤ E r := le_of_tendsto_of_tendsto hE_top tendsto_const_nhds
      (eventually_ge_atTop r |>.mono fun R hR ↦ hE_anti hr (hr.trans hR) hR)
    exact le_antisymm ((hE_anti le_rfl hr hr).trans hE0_nonpos) hge0
  have hD_zero : ∀ r > 0, D r = 0 := fun r hr ↦ by
    have hd0 : HasDerivAt E 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hr) fun s (hs : 0 < s) ↦ hE_eq_zero s hs.le)
    have heq0 := (hE_deriv r hr).unique hd0
    linarith [mul_eq_zero.mp heq0 |>.resolve_left (neg_ne_zero.mpr hσ.ne')]
  let v_in : UnitSphere n := ⟨ν, mem_sphere_zero_iff_norm.mpr hν⟩
  have hvin_inner : ⟪v_in.1, ν⟫_ℝ = 1 := by
    change ⟪ν, ν⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hu_const : ∀ r > 0, ∀ v : UnitSphere n, u r v = u r v_in := fun r hr v ↦ by
    obtain ⟨c, hc⟩ := (integral_mul_sub_turnAngleFun_eq_zero_iff hn hℓ hnonneg hnorm
      (hu_cont r hr)).mp (hD_zero r hr)
    rw [hc v, hc v_in]
  have hvin_deriv_zero : ∀ r > 0, HasDerivAt (fun s ↦ u s v_in) 0 r := fun r hr ↦ by
    obtain ⟨dfr, hdfr, hbal⟩ := heq r hr v_in (by linarith [hvin_inner])
    have hT_eq : turnAngleFun ℓ (u r) v_in = u r v_in := by
      have hfun : u r = fun _ ↦ u r v_in := funext (hu_const r hr)
      rw [hfun, turnAngleFun_const hnorm0]
    rw [hT_eq, sub_self, mul_zero, add_zero, hvin_inner, mul_one, mul_eq_zero] at hbal
    rwa [hbal.resolve_left hc₀.ne'] at hdfr
  have hvin_cont_on : ContinuousOn (fun r ↦ u r v_in) (Set.Ici 0) := fun r (hr : 0 ≤ r) ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hu_zero v_in (by linarith [hvin_inner])
    · exact (hvin_deriv_zero r hr_pos).continuousAt.continuousWithinAt
  have hvin_zero : ∀ r ≥ 0, u r v_in = 0 := fun r hr ↦ by
    have h0 : u 0 v_in = 0 := hu_in v_in (mem_incomingHemisphere_iff.mpr (by linarith [hvin_inner]))
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hvin_cont_on
      (fun s hs ↦ by
        have hs_pos : 0 < s := by rwa [interior_Ici, Set.mem_Ioi] at hs
        exact (hvin_deriv_zero s hs_pos).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) le_rfl hr hr
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hvin_cont_on
      (fun s hs ↦ by
        have hs_pos : 0 < s := by rwa [interior_Ici, Set.mem_Ioi] at hs
        exact (hvin_deriv_zero s hs_pos).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) le_rfl hr hr
    linarith
  have hu_pos_zero : ∀ r > 0, ∀ v : UnitSphere n, u r v = 0 := fun r hr v ↦
    (hu_const r hr v).trans (hvin_zero r hr.le)
  have hu0_zero : ∀ v : UnitSphere n, ⟪v.1, ν⟫_ℝ ≠ 0 → u 0 v = 0 := fun v hv ↦ by
    have ht1 : Tendsto (fun r ↦ u r v) (𝓝[>] 0) (𝓝 (u 0 v)) :=
      (hu_zero v hv).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have ht2 : Tendsto (fun r ↦ u r v) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr ↦
        (hu_pos_zero r hr v).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hc_zero : c_inf = 0 := by
    have hconst_int : ∀ᶠ r in atTop,
        ∫ v : UnitSphere n, |u r v - c_inf| ∂sphereMeasure n = sphereArea n * |c_inf| := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hcongr : (fun v : UnitSphere n ↦ |u r v - c_inf|) = fun _ ↦ |c_inf| :=
        funext fun v ↦ by rw [hu_pos_zero r hr v, zero_sub, abs_neg]
      rw [hcongr, integral_const, smul_eq_mul, ← sphereArea_def]
    have hlim := tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst_int.mono fun _ h ↦ h.symm))
      hu_inf
    exact abs_eq_zero.mp ((mul_eq_zero.mp hlim).resolve_left (sphereArea_pos (by omega)).ne')
  exact ⟨hc_zero, hu_pos_zero, hu0_zero⟩

/-- Pointwise agreement on `[0, ∞) × S^{n-1}` (including `r = 0` and grazing directions) of two
classical half-space transport solutions with identical source, identical incoming trace, and
difference converging in `L¹(S^{n-1})` to a constant `c_inf`. -/
theorem eq_on_Ici_of_isClassicalHalfSpaceTransportSol_tendsto_const {n : ℕ} (hn : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {c₀ σ : ℝ} (hc₀ : 0 < c₀) (hσ : 0 < σ)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 2, 0 ≤ ℓ s)
    (hnorm : ∫ u : UnitSphere n,
      ℓ ‖u.1 - EuclideanSpace.single ⟨0, by omega⟩ 1‖ ∂sphereMeasure n = 1)
    {src u₁ u₂ : ℝ → UnitSphere n → ℝ}
    (h₁ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src u₁)
    (h₂ : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ src u₂)
    (hin_eq : ∀ v ∈ incomingHemisphere ν, u₁ 0 v = u₂ 0 v)
    {c_inf : ℝ}
    (h_inf : Tendsto (fun r ↦ ∫ v : UnitSphere n, |(u₁ r v - u₂ r v) - c_inf| ∂sphereMeasure n)
      atTop (𝓝 0)) :
    c_inf = 0 ∧ ∀ r ≥ 0, ∀ v : UnitSphere n, u₁ r v = u₂ r v := by
  have hν_ne : ν ≠ 0 := fun h ↦ by simp [h] at hν
  have hw_sol : IsClassicalHalfSpaceTransportSol ν c₀ σ ℓ (fun _ _ ↦ 0)
      (fun r v ↦ u₁ r v - u₂ r v) := by
    simpa only [sub_self] using h₁.sub hν_ne hℓ h₂
  obtain ⟨M_w, hMw⟩ := hw_sol.bdd
  obtain ⟨hc0, hw_pos, hw0_ng⟩ := eq_zero_of_halfSpace_transport_tendsto_const hn hν hc₀ hσ hℓ
    hnonneg hnorm hw_sol.cont_pos hMw hw_sol.contWithinAt_zero
    (fun v hv ↦ sub_eq_zero.mpr (hin_eq v hv)) hw_sol.ray_ode h_inf
  refine ⟨hc0, fun r hr v ↦ sub_eq_zero.mp ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rcases eq_or_ne ⟪v.1, ν⟫_ℝ 0 with hv0 | hv_ne
    · have hg := hw_sol.grazing_eq 0 le_rfl v hv0
      have hae0 : (fun w : UnitSphere n ↦ ℓ ‖v.1 - w.1‖ * (u₁ 0 w - u₂ 0 w)) =ᵐ[sphereMeasure n]
          0 := by
        have heq_null : ∀ᵐ w : UnitSphere n ∂sphereMeasure n, ⟪w.1, ν⟫_ℝ ≠ 0 := by
          rw [ae_iff]
          exact measure_mono_null (fun w hw ↦ mem_equatorSet_iff.mpr (not_not.mp hw))
            (sphereMeasure_equator_eq_zero hν_ne)
        exact heq_null.mono fun w hw ↦ by dsimp only; rw [hw0_ng w hw, mul_zero]; rfl
      have hT0 : turnAngleFun ℓ (fun w ↦ u₁ 0 w - u₂ 0 w) v = 0 := by
        rw [turnAngleFun_apply, integral_congr_ae hae0, Pi.zero_def, integral_zero]
      rw [hT0, sub_zero, mul_eq_zero] at hg
      exact hg.resolve_left hσ.ne'
    · exact hw0_ng v hv_ne
  · exact hw_pos r hr_pos v

/-! ### 2. Strictly Positive Albedo Operators and Krein–Rutman Boundary Equilibrium -/

/-- A flux-conserving albedo operator `R : L²(S⁺_ν) →L L²(S⁻_ν)` is **strictly positive** if every
a.e.-nonnegative nonzero incoming trace `ℓ ∈ L²(S⁺_ν)` produces an a.e.-strictly-positive outgoing
trace `R ℓ > 0` on `S⁻_ν`. -/
def IsStrictlyPositiveAlbedo {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) : Prop :=
  IsFluxConservingAlbedo ν R ∧
    ∀ ℓ : Lp ℝ 2 (incomingMeasure ν),
      (∀ᵐ v ∂incomingMeasure ν, 0 ≤ ℓ v) → ℓ ≠ 0 →
        ∀ᵐ w ∂outgoingMeasure ν, 0 < R ℓ w

theorem isStrictlyPositiveAlbedo_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    IsStrictlyPositiveAlbedo ν R ↔
      IsFluxConservingAlbedo ν R ∧
        ∀ ℓ : Lp ℝ 2 (incomingMeasure ν),
          (∀ᵐ v ∂incomingMeasure ν, 0 ≤ ℓ v) → ℓ ≠ 0 →
            ∀ᵐ w ∂outgoingMeasure ν, 0 < R ℓ w := by
  rw [IsStrictlyPositiveAlbedo]

@[simp, grind =] theorem isStrictlyPositiveAlbedo_iff {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)) :
    IsStrictlyPositiveAlbedo ν R ↔
      IsFluxConservingAlbedo ν R ∧
        ∀ ℓ : Lp ℝ 2 (incomingMeasure ν),
          (∀ᵐ v ∂incomingMeasure ν, 0 ≤ ℓ v) → ℓ ≠ 0 →
            ∀ᵐ w ∂outgoingMeasure ν, 0 < R ℓ w := by
  rw [isStrictlyPositiveAlbedo_def]

/-- Monotonicity of a strictly positive albedo operator: if `ℓ₁ ≤ ℓ₂` a.e. on `S⁺_ν`, then
`R ℓ₁ ≤ R ℓ₂` a.e. on `S⁻_ν`. -/
theorem IsStrictlyPositiveAlbedo.ae_le_of_ae_le {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hR : IsStrictlyPositiveAlbedo ν R) {ℓ₁ ℓ₂ : Lp ℝ 2 (incomingMeasure ν)}
    (hle : ∀ᵐ v ∂incomingMeasure ν, ℓ₁ v ≤ ℓ₂ v) :
    ∀ᵐ w ∂outgoingMeasure ν, R ℓ₁ w ≤ R ℓ₂ w := by
  by_cases hne : ℓ₂ - ℓ₁ = 0
  · have heq : R ℓ₁ = R ℓ₂ := by rw [sub_eq_zero.mp hne]
    rw [heq]; exact ae_of_all _ fun _ ↦ le_rfl
  · have hnn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ (ℓ₂ - ℓ₁) v := by
      filter_upwards [Lp.coeFn_sub ℓ₂ ℓ₁, hle] with v hsub hv
      rw [hsub, Pi.sub_apply]; linarith
    have hpos := hR.2 (ℓ₂ - ℓ₁) hnn hne
    rw [map_sub] at hpos
    filter_upwards [hpos, Lp.coeFn_sub (R ℓ₂) (R ℓ₁)] with w hw hsub
    rw [hsub, Pi.sub_apply] at hw
    linarith

/-- Pointwise modulus inequality `|R ℓ| ≤ R |ℓ|` a.e. on `S⁻_ν` for any strictly positive albedo
operator `R`. -/
theorem IsStrictlyPositiveAlbedo.abs_ae_le_apply_abs {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hR : IsStrictlyPositiveAlbedo ν R) (ℓ : Lp ℝ 2 (incomingMeasure ν)) :
    ∀ᵐ w ∂outgoingMeasure ν, |R ℓ w| ≤ R |ℓ| w := by
  have hle1 : ∀ᵐ v ∂incomingMeasure ν, ℓ v ≤ (|ℓ| : Lp ℝ 2 (incomingMeasure ν)) v := by
    filter_upwards [Lp.coeFn_abs ℓ] with v hv
    rw [hv]; exact le_abs_self _
  have hle2 : ∀ᵐ v ∂incomingMeasure ν, (-ℓ) v ≤ (|ℓ| : Lp ℝ 2 (incomingMeasure ν)) v := by
    filter_upwards [Lp.coeFn_neg ℓ, Lp.coeFn_abs ℓ] with v hneg hv
    rw [hneg, hv, Pi.neg_apply]; exact neg_le_abs _
  have hw2_ae := hR.ae_le_of_ae_le hle2
  rw [map_neg] at hw2_ae
  filter_upwards [hR.ae_le_of_ae_le hle1, hw2_ae, Lp.coeFn_neg (R ℓ)] with w hw1 hw2 hneg
  rw [hneg, Pi.neg_apply] at hw2
  exact abs_le.mpr ⟨by linarith, hw1⟩

/-- A bounded wall reflection operator `P : L²(S⁻_ν) →L L²(S⁺_ν)` is **positivity-preserving** if
it maps a.e.-nonnegative outgoing traces to a.e.-nonnegative incoming traces. -/
def IsPositivityPreservingWall {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) : Prop :=
  ∀ h : Lp ℝ 2 (outgoingMeasure ν),
    (∀ᵐ w ∂outgoingMeasure ν, 0 ≤ h w) → ∀ᵐ v ∂incomingMeasure ν, 0 ≤ P h v

theorem isPositivityPreservingWall_def {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) :
    IsPositivityPreservingWall ν P ↔
      ∀ h : Lp ℝ 2 (outgoingMeasure ν),
        (∀ᵐ w ∂outgoingMeasure ν, 0 ≤ h w) → ∀ᵐ v ∂incomingMeasure ν, 0 ≤ P h v := by
  rw [IsPositivityPreservingWall]

@[simp, grind =] theorem isPositivityPreservingWall_iff {n : ℕ} (ν : EuclideanSpace ℝ (Fin n))
    (P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)) :
    IsPositivityPreservingWall ν P ↔
      ∀ h : Lp ℝ 2 (outgoingMeasure ν),
        (∀ᵐ w ∂outgoingMeasure ν, 0 ≤ h w) → ∀ᵐ v ∂incomingMeasure ν, 0 ≤ P h v := by
  rw [isPositivityPreservingWall_def]

/-- Specular wall reflection `specularReflectionOp hν` preserves a.e. nonnegativity. -/
theorem isPositivityPreservingWall_specularReflectionOp {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsPositivityPreservingWall ν (specularReflectionOp hν) := fun h hh ↦ by
  filter_upwards [specularReflectionOp_ae_eq hν h,
    (measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae hh] with v hv hv_nn
  rwa [hv]

/-- Maxwell diffuse wall reflection `diffuseReflectionOp ν` preserves a.e. nonnegativity
(`1 ≤ n`, `‖ν‖ = 1`). -/
theorem isPositivityPreservingWall_diffuseReflectionOp {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsPositivityPreservingWall ν (diffuseReflectionOp ν) := fun h hh ↦ by
  have hpos := inner_normalWeightIn_constIn_one_pos hn hν
  have hinner_nn : 0 ≤ ⟪normalWeightOut ν, h⟫_ℝ := by
    rw [inner_normalWeightOut_eq_integral]
    exact integral_nonneg_of_ae (hh.mono fun w hw ↦ mul_nonneg (abs_nonneg _) hw)
  set c : ℝ := (⟪normalWeightIn ν, constIn ν 1⟫_ℝ)⁻¹ * ⟪normalWeightOut ν, h⟫_ℝ
  have hc_nn : 0 ≤ c := mul_nonneg (inv_nonneg.mpr hpos.le) hinner_nn
  filter_upwards [Lp.coeFn_smul c (constIn ν 1), constIn_ae_eq ν 1] with v hsm h1
  rw [diffuseReflectionOp_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  exact hc_nn

/-- Any bounded wall reflection operator `P` represented by a prompt reflection kernel `p`
(`IsPromptReflectionKernel ν p`) preserves a.e. nonnegativity. -/
theorem isPositivityPreservingWall_of_promptReflectionKernel {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} {p : UnitSphere n → UnitSphere n → ℝ}
    (hp : IsPromptReflectionKernel ν p)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    (hP : ∀ h : Lp ℝ 2 (outgoingMeasure ν),
      (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ * P h v) =ᵐ[incomingMeasure ν]
        fun v ↦ ∫ v' : outgoingHemisphere ν,
          |⟪v'.1.1, ν⟫_ℝ| * p v'.1 v.1 * h v' ∂outgoingMeasure ν) :
    IsPositivityPreservingWall ν P := fun h hh ↦ by
  have hp_nn := ((isPromptReflectionKernel_iff ν p).mp hp).2.1
  filter_upwards [hP h] with v hv
  have hint_nn : 0 ≤ ∫ v' : outgoingHemisphere ν,
      |⟪v'.1.1, ν⟫_ℝ| * p v'.1 v.1 * h v' ∂outgoingMeasure ν :=
    integral_nonneg_of_ae (hh.mono fun v' hv' ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (hp_nn v'.1 v'.2 v.1 v.2)) hv')
  rw [← hv] at hint_nn
  exact nonneg_of_mul_nonneg_right hint_nn (mem_incomingHemisphere_iff.mp v.2)

private theorem IsPositivityPreservingWall.ae_le_of_ae_le {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)}
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    (hP : IsPositivityPreservingWall ν P) {h₁ h₂ : Lp ℝ 2 (outgoingMeasure ν)}
    (hle : ∀ᵐ w ∂outgoingMeasure ν, h₁ w ≤ h₂ w) :
    ∀ᵐ v ∂incomingMeasure ν, P h₁ v ≤ P h₂ v := by
  have hnn : ∀ᵐ w ∂outgoingMeasure ν, 0 ≤ (h₂ - h₁) w := by
    filter_upwards [Lp.coeFn_sub h₂ h₁, hle] with w hsub hw
    rw [hsub, Pi.sub_apply]; linarith
  have hv_ae := hP (h₂ - h₁) hnn
  rw [map_sub] at hv_ae
  filter_upwards [hv_ae, Lp.coeFn_sub (P h₂) (P h₁)] with v hv hsub
  rw [hsub, Pi.sub_apply] at hv
  linarith

private theorem IsPositivityPreservingWall.abs_ae_le_apply_abs {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)}
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    (hP : IsPositivityPreservingWall ν P) (h : Lp ℝ 2 (outgoingMeasure ν)) :
    ∀ᵐ v ∂incomingMeasure ν, |P h v| ≤ P |h| v := by
  have hle1 : ∀ᵐ w ∂outgoingMeasure ν, h w ≤ (|h| : Lp ℝ 2 (outgoingMeasure ν)) w := by
    filter_upwards [Lp.coeFn_abs h] with w hw
    rw [hw]; exact le_abs_self _
  have hle2 : ∀ᵐ w ∂outgoingMeasure ν, (-h) w ≤ (|h| : Lp ℝ 2 (outgoingMeasure ν)) w := by
    filter_upwards [Lp.coeFn_neg h, Lp.coeFn_abs h] with w hneg hw
    rw [hneg, hw, Pi.neg_apply]; exact neg_le_abs _
  have hv2_ae := hP.ae_le_of_ae_le hle2
  rw [map_neg] at hv2_ae
  filter_upwards [hP.ae_le_of_ae_le hle1, hv2_ae, Lp.coeFn_neg (P h)] with v hv1 hv2 hneg
  rw [hneg, Pi.neg_apply] at hv2
  exact abs_le.mpr ⟨by linarith, hv1⟩

private theorem inner_normalWeightOut_pos_of_ae_pos {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {h : Lp ℝ 2 (outgoingMeasure ν)}
    (hh_pos : ∀ᵐ w ∂outgoingMeasure ν, 0 < h w) :
    0 < ⟪normalWeightOut ν, h⟫_ℝ := by
  rw [inner_normalWeightOut_eq_integral]
  by_contra hle0; push Not at hle0
  have hint : Integrable (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ| * h w)
      (outgoingMeasure ν) := by
    have hm : MemLp (fun w : outgoingHemisphere ν ↦ |⟪w.1.1, ν⟫_ℝ|) 2 (outgoingMeasure ν) :=
      MemLp.of_bound
        (((continuous_subtype_val.comp continuous_subtype_val).inner
          continuous_const).abs.aestronglyMeasurable)
        ‖ν‖ (ae_of_all _ fun w ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact (abs_real_inner_le_norm w.1.1 ν).trans
            (by rw [mem_sphere_zero_iff_norm.mp w.1.2, one_mul]))
    exact hm.integrable_mul (Lp.memLp h)
  have hnn : ∀ᵐ w : outgoingHemisphere ν ∂outgoingMeasure ν, 0 ≤ |⟪w.1.1, ν⟫_ℝ| * h w :=
    hh_pos.mono fun w hw ↦ mul_nonneg (abs_nonneg _) hw.le
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
    (le_antisymm hle0 (integral_nonneg_of_ae hnn))
  have hfalse : ∀ᵐ w : outgoingHemisphere ν ∂outgoingMeasure ν, False := by
    filter_upwards [hh_pos, hae0] with w hw hz
    exact (mul_pos (abs_pos.mpr (mem_outgoingHemisphere_iff.mp w.2).ne) hw).ne' hz
  have huniv0 : outgoingMeasure ν Set.univ = 0 := by rw [ae_iff] at hfalse; simpa using hfalse
  have hp := inner_normalWeightIn_constIn_one_pos hn hν
  rw [← inner_normalWeightOut_constOut_one_eq hν, inner_normalWeightOut_eq_integral,
    ← setIntegral_univ, setIntegral_measure_zero _ huniv0] at hp
  exact lt_irrefl 0 hp

/-- Every fixed point `P (R ψ) = ψ` of a positivity-preserving flux-conserving wall operator `P`
composed with a strictly positive albedo operator `R` has definite sign a.e.: it cannot have both
nonzero positive part and nonzero negative part. -/
private theorem not_pos_and_neg_ne_zero_of_fixed {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hP_flux : IsFluxConservingWallReflection ν P)
    (hP_pos : IsPositivityPreservingWall ν P)
    (hR_pos : IsStrictlyPositiveAlbedo ν R)
    {ψ : Lp ℝ 2 (incomingMeasure ν)} (hψ : P (R ψ) = ψ) :
    ¬ ((2 : ℝ)⁻¹ • (|ψ| + ψ) ≠ 0 ∧ (2 : ℝ)⁻¹ • (|ψ| - ψ) ≠ 0) := by
  rintro ⟨hpos_ne, hneg_ne⟩
  have hP_flux_eq : ∀ h, ⟪normalWeightIn ν, P h⟫_ℝ = ⟪normalWeightOut ν, h⟫_ℝ :=
    (isFluxConservingWallReflection_iff ν P).mp hP_flux
  have hR_flux_eq : ∀ ℓ, ⟪normalWeightOut ν, R ℓ⟫_ℝ = ⟪normalWeightIn ν, ℓ⟫_ℝ :=
    ((isFluxConservingAlbedo_iff ν R).mp hR_pos.1).2
  let ψ_pos : Lp ℝ 2 (incomingMeasure ν) := (2 : ℝ)⁻¹ • (|ψ| + ψ)
  let ψ_neg : Lp ℝ 2 (incomingMeasure ν) := (2 : ℝ)⁻¹ • (|ψ| - ψ)
  have hpos_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ ψ_pos v := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (|ψ| + ψ), Lp.coeFn_add |ψ| ψ,
      Lp.coeFn_abs ψ] with v hsm hadd habs
    rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, habs]; nlinarith [neg_abs_le (ψ v)]
  have hneg_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ ψ_neg v := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (|ψ| - ψ), Lp.coeFn_sub |ψ| ψ,
      Lp.coeFn_abs ψ] with v hsm hsub habs
    rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, habs]; nlinarith [le_abs_self (ψ v)]
  have hsum : ψ_pos + ψ_neg = |ψ| := by simp only [ψ_pos, ψ_neg]; module
  have hdiff : ψ_pos - ψ_neg = ψ := by simp only [ψ_pos, ψ_neg]; module
  have hgap_pos : ∀ᵐ w ∂outgoingMeasure ν, 0 < (R |ψ| - |R ψ|) w := by
    have hradd : R |ψ| = R ψ_pos + R ψ_neg := by rw [← hsum, map_add]
    have hrsub : R ψ = R ψ_pos - R ψ_neg := by rw [← hdiff, map_sub]
    have hae_add : (R |ψ| : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν]
        ⇑(R ψ_pos) + ⇑(R ψ_neg) := hradd ▸ Lp.coeFn_add (R ψ_pos) (R ψ_neg)
    have hae_sub : (R ψ : outgoingHemisphere ν → ℝ) =ᵐ[outgoingMeasure ν]
        ⇑(R ψ_pos) - ⇑(R ψ_neg) := hrsub ▸ Lp.coeFn_sub (R ψ_pos) (R ψ_neg)
    filter_upwards [hR_pos.2 ψ_pos hpos_nn hpos_ne, hR_pos.2 ψ_neg hneg_nn hneg_ne,
      Lp.coeFn_sub (R |ψ|) |R ψ|, Lp.coeFn_abs (R ψ), hae_add, hae_sub] with w hp hn_p h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, Pi.add_apply, h4, Pi.sub_apply]
    rcases le_or_gt 0 (R ψ_pos w - R ψ_neg w) with hge | hlt
    · rw [abs_of_nonneg hge]; linarith
    · rw [abs_of_neg hlt]; linarith
  have hflux_gap_pos := inner_normalWeightOut_pos_of_ae_pos hn hν hgap_pos
  have hle_in : ∀ᵐ v ∂incomingMeasure ν, (|ψ| : Lp ℝ 2 (incomingMeasure ν)) v ≤ P |R ψ| v := by
    have h1 := hP_pos.abs_ae_le_apply_abs (R ψ); rw [hψ] at h1
    filter_upwards [Lp.coeFn_abs ψ, h1] with v hv1 hv2; rwa [hv1]
  have hflux_le : ⟪normalWeightIn ν, |ψ|⟫_ℝ ≤ ⟪normalWeightIn ν, P |R ψ|⟫_ℝ := by
    have hdiff_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ (P |R ψ| - |ψ|) v := by
      filter_upwards [Lp.coeFn_sub (P |R ψ|) |ψ|, hle_in] with v hsub hv
      rw [hsub, Pi.sub_apply]; linarith
    have h0_le : 0 ≤ ⟪normalWeightIn ν, P |R ψ| - |ψ|⟫_ℝ := by
      rw [inner_normalWeightIn_eq_integral]
      exact integral_nonneg_of_ae (hdiff_nn.mono fun v hv ↦
        mul_nonneg (mem_incomingHemisphere_iff.mp v.2).le hv)
    rw [inner_sub_right] at h0_le; linarith
  rw [hP_flux_eq |R ψ|, ← hR_flux_eq |ψ|] at hflux_le
  rw [inner_sub_right] at hflux_gap_pos; linarith

/-- **1D kernel of `I - P ∘L R` for strictly positive albedo (under standard Lean axioms)** (no
  compactness required):
if `1 ≤ n`, `‖ν‖ = 1`, `R` is a strictly positive flux-conserving albedo operator, and `P` is a
positivity-preserving flux-conserving wall reflection operator with a nonzero nonnegative fixed
point `Θ ∈ L²(S⁺_ν)` (`P (R Θ) = Θ`), then `ker (I - P ∘L R) = ℝ ∙ Θ`. -/
theorem ker_compositeBoundaryOp_eq_span_of_strictlyPositive {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hP_flux : IsFluxConservingWallReflection ν P)
    (hP_pos : IsPositivityPreservingWall ν P)
    (hR_pos : IsStrictlyPositiveAlbedo ν R)
    {Θ : Lp ℝ 2 (incomingMeasure ν)}
    (hΘ_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ Θ v) (hΘ_ne : Θ ≠ 0)
    (hΘ_fix : P (R Θ) = Θ) :
    LinearMap.ker (compositeBoundaryOp P R).toLinearMap = Submodule.span ℝ {Θ} := by
  have hP_flux_eq : ∀ h, ⟪normalWeightIn ν, P h⟫_ℝ = ⟪normalWeightOut ν, h⟫_ℝ :=
    (isFluxConservingWallReflection_iff ν P).mp hP_flux
  have hR_flux_eq : ∀ ℓ, ⟪normalWeightOut ν, R ℓ⟫_ℝ = ⟪normalWeightIn ν, ℓ⟫_ℝ :=
    ((isFluxConservingAlbedo_iff ν R).mp hR_pos.1).2
  have hflux_Theta_pos : 0 < ⟪normalWeightIn ν, Θ⟫_ℝ := by
    rw [← hΘ_fix, hP_flux_eq (R Θ)]
    exact inner_normalWeightOut_pos_of_ae_pos hn hν (hR_pos.2 Θ hΘ_nn hΘ_ne)
  have hker_flux_inj : ∀ ψ ∈ LinearMap.ker (compositeBoundaryOp P R).toLinearMap,
      ⟪normalWeightIn ν, ψ⟫_ℝ = 0 → ψ = 0 := fun ψ hψ hflux0 ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compositeBoundaryOp_apply,
      sub_eq_zero] at hψ
    by_contra hψ_ne
    have hpos_ne : (2 : ℝ)⁻¹ • (|ψ| + ψ) ≠ 0 := fun h0 ↦ by
      have heq_neg : |ψ| = -ψ :=
        eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      have hnegψ_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ (-ψ) v := by
        rw [← heq_neg]; exact (Lp.coeFn_abs ψ).mono fun _ hv ↦ hv ▸ abs_nonneg _
      have hgt := inner_normalWeightOut_pos_of_ae_pos hn hν
        (hR_pos.2 (-ψ) hnegψ_nn (neg_ne_zero.mpr hψ_ne))
      rw [hR_flux_eq (-ψ), inner_neg_right, hflux0, neg_zero] at hgt; exact lt_irrefl 0 hgt
    have hneg_ne : (2 : ℝ)⁻¹ • (|ψ| - ψ) ≠ 0 := fun h0 ↦ by
      have heq_pos : |ψ| = ψ := sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))
      have hψ_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ ψ v := by
        rw [← heq_pos]; exact (Lp.coeFn_abs ψ).mono fun _ hv ↦ hv ▸ abs_nonneg _
      have hgt := inner_normalWeightOut_pos_of_ae_pos hn hν (hR_pos.2 ψ hψ_nn hψ_ne)
      rw [hR_flux_eq ψ, hflux0] at hgt; exact lt_irrefl 0 hgt
    exact not_pos_and_neg_ne_zero_of_fixed hn hν hP_flux hP_pos hR_pos hψ.symm ⟨hpos_ne, hneg_ne⟩
  refine le_antisymm (fun ψ hψ ↦ ?_) ?_
  · set c : ℝ := ⟪normalWeightIn ν, ψ⟫_ℝ / ⟪normalWeightIn ν, Θ⟫_ℝ
    have hΘ_ker : Θ ∈ LinearMap.ker (compositeBoundaryOp P R).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compositeBoundaryOp_apply, hΘ_fix,
        sub_self]
    have hzero := hker_flux_inj _ (Submodule.sub_mem _ hψ (Submodule.smul_mem _ c hΘ_ker)) (by
      rw [inner_sub_right, inner_smul_right]; dsimp only [c]
      rw [div_mul_cancel₀ _ hflux_Theta_pos.ne', sub_self])
    rw [sub_eq_zero.mp hzero]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton Θ))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      compositeBoundaryOp_apply, hΘ_fix, sub_self]

/-- **1D kernel and adjoint kernel of `I - P ∘L R` for strictly positive compact albedo**:
suppose `1 ≤ n`, `‖ν‖ = 1`, `R` is a compact strictly positive flux-conserving albedo operator,
and `P` is a positivity-preserving flux-conserving wall reflection operator with a nonzero
nonnegative equilibrium profile `Θ ∈ L²(S⁺_ν)` (`Θ ≥ 0` a.e., `Θ ≠ 0`) fixed by `P ∘L R`.
Then `ker (I - P ∘L R) = ℝ ∙ Θ`, `ker ((I - P ∘L R)†) = ℝ ∙ normalWeightIn ν`, and
`(I - P ∘L R) x = y` is solvable in `L²(S⁺_ν)` iff `⟪normalWeightIn ν, y⟫ = 0`. -/
theorem ker_and_adjoint_ker_compositeBoundaryOp_of_strictlyPositive {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hP_flux : IsFluxConservingWallReflection ν P)
    (hP_pos : IsPositivityPreservingWall ν P)
    (hR_pos : IsStrictlyPositiveAlbedo ν R)
    (hR_comp : IsCompactOperator R)
    {Θ : Lp ℝ 2 (incomingMeasure ν)}
    (hΘ_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ Θ v) (hΘ_ne : Θ ≠ 0)
    (hΘ_fix : P (R Θ) = Θ) :
    LinearMap.ker (compositeBoundaryOp P R).toLinearMap = Submodule.span ℝ {Θ} ∧
      LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
        Submodule.span ℝ {normalWeightIn ν} ∧
      ∀ y : Lp ℝ 2 (incomingMeasure ν),
        (∃ x, compositeBoundaryOp P R x = y) ↔ ⟪normalWeightIn ν, y⟫_ℝ = 0 := by
  have hK : IsCompactOperator (P.comp R) := hR_comp.clm_comp P
  have hfred : (compositeBoundaryOp P R).IsFredholm :=
    isFredholm_compositeBoundaryOp_of_isCompact hK
  have hidx : (compositeBoundaryOp P R).index = 0 := by
    rw [compositeBoundaryOp_def]; exact ContinuousLinearMap.index_one_sub_eq_zero hK
  have hker_eq := ker_compositeBoundaryOp_eq_span_of_strictlyPositive hn hν hP_flux hP_pos hR_pos
    hΘ_nn hΘ_ne hΘ_fix
  have hker_adj_eq :
      LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
        Submodule.span ℝ {normalWeightIn ν} := by
    have hW_mem : normalWeightIn ν ∈
        LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact adjoint_compositeBoundaryOp_normalWeightIn hP_flux hR_pos.1
    have hW_ne : normalWeightIn ν ≠ 0 := fun h0 ↦ by
      have hp := inner_normalWeightIn_constIn_one_pos hn hν
      rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
    have hspan_le : Submodule.span ℝ {normalWeightIn ν} ≤
        LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hW_mem
    have : FiniteDimensional ℝ
        (LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap) :=
      hfred.adjoint.finite_ker
    have hfin_ker : Module.finrank ℝ (LinearMap.ker (compositeBoundaryOp P R).toLinearMap) = 1 := by
      rw [hker_eq, finrank_span_singleton hΘ_ne]
    have hfin_adj : Module.finrank ℝ
        (LinearMap.ker
          (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap) = 1 := by
      have hidx_eq := ContinuousLinearMap.index_eq_finrank_sub (compositeBoundaryOp P R)
      rw [hidx, hfin_ker,
        LinearEquiv.finrank_eq (ContinuousLinearMap.cokerEquivKerAdjoint
          (compositeBoundaryOp P R) hfred.isClosed_range).toLinearEquiv] at hidx_eq
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hspan_le
      (by rw [finrank_span_singleton hW_ne, hfin_adj])).symm
  exact ⟨hker_eq, hker_adj_eq,
    exists_compositeBoundaryOp_eq_iff hfred.isClosed_range hker_adj_eq⟩

private theorem exists_equilibrium_of_strictlyPositive {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hP_flux : IsFluxConservingWallReflection ν P)
    (hP_pos : IsPositivityPreservingWall ν P)
    (hR_pos : IsStrictlyPositiveAlbedo ν R)
    (hR_comp : IsCompactOperator R)
    {W : Lp ℝ 2 (incomingMeasure ν)} (hW_pos : ∀ᵐ v ∂incomingMeasure ν, 0 < W v) :
    ∃ Θ : Lp ℝ 2 (incomingMeasure ν),
      P (R Θ) = Θ ∧ Θ ≠ 0 ∧ ⟪W, Θ⟫_ℝ = 1 ∧ ∀ᵐ v ∂incomingMeasure ν, 0 ≤ Θ v := by
  have hK : IsCompactOperator (P.comp R) := hR_comp.clm_comp P
  have hfred : (compositeBoundaryOp P R).IsFredholm :=
    isFredholm_compositeBoundaryOp_of_isCompact hK
  have hidx : (compositeBoundaryOp P R).index = 0 := by
    rw [compositeBoundaryOp_def]; exact ContinuousLinearMap.index_one_sub_eq_zero hK
  have hW_mem : normalWeightIn ν ∈
      LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact adjoint_compositeBoundaryOp_normalWeightIn hP_flux hR_pos.1
  have hW_ne : normalWeightIn ν ≠ 0 := fun h0 ↦ by
    have hp := inner_normalWeightIn_constIn_one_pos hn hν
    rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
  have : FiniteDimensional ℝ
      (LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap) :=
    hfred.adjoint.finite_ker
  have h1_le_adj : 1 ≤ Module.finrank ℝ
      (LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap) :=
    calc 1 = Module.finrank ℝ (Submodule.span ℝ {normalWeightIn ν}) :=
          (finrank_span_singleton hW_ne).symm
      _ ≤ _ := Submodule.finrank_mono (by rwa [Submodule.span_singleton_le_iff_mem])
  have h1_le_ker : 1 ≤ Module.finrank ℝ (LinearMap.ker (compositeBoundaryOp P R).toLinearMap) := by
    have hidx_eq := ContinuousLinearMap.index_eq_finrank_sub (compositeBoundaryOp P R)
    rw [hidx, LinearEquiv.finrank_eq (ContinuousLinearMap.cokerEquivKerAdjoint
      (compositeBoundaryOp P R) hfred.isClosed_range).toLinearEquiv] at hidx_eq
    omega
  have hker_ne_bot : LinearMap.ker (compositeBoundaryOp P R).toLinearMap ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at h1_le_ker; omega
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hψ₀_fix : P (R ψ₀) = ψ₀ := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, compositeBoundaryOp_apply,
      sub_eq_zero] at hψ₀_mem
    exact hψ₀_mem.symm
  have hsign := not_pos_and_neg_ne_zero_of_fixed hn hν hP_flux hP_pos hR_pos hψ₀_fix
  have hex_nn : ∃ ψ₁ : Lp ℝ 2 (incomingMeasure ν),
      P (R ψ₁) = ψ₁ ∧ ψ₁ ≠ 0 ∧ ∀ᵐ v ∂incomingMeasure ν, 0 ≤ ψ₁ v := by
    by_cases hneg0 : (2 : ℝ)⁻¹ • (|ψ₀| - ψ₀) = 0
    · have heq : |ψ₀| = ψ₀ := sub_eq_zero.mp ((smul_eq_zero.mp hneg0).resolve_left (by norm_num))
      exact ⟨ψ₀, hψ₀_fix, hψ₀_ne, by
        rw [← heq]; exact (Lp.coeFn_abs ψ₀).mono fun _ hv ↦ hv ▸ abs_nonneg _⟩
    · have hpos0 : (2 : ℝ)⁻¹ • (|ψ₀| + ψ₀) = 0 := by tauto
      have heq : |ψ₀| = -ψ₀ :=
        eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hpos0).resolve_left (by norm_num))
      exact ⟨-ψ₀, by rw [map_neg, map_neg, hψ₀_fix], neg_ne_zero.mpr hψ₀_ne, by
        rw [← heq]; exact (Lp.coeFn_abs ψ₀).mono fun _ hv ↦ hv ▸ abs_nonneg _⟩
  obtain ⟨ψ₁, hψ₁_fix, hψ₁_ne, hψ₁_nn⟩ := hex_nn
  have hWψ₁_pos : 0 < ⟪W, ψ₁⟫_ℝ := by
    rw [L2.inner_def]
    by_contra hle0; push Not at hle0
    have hint : Integrable (fun v : incomingHemisphere ν ↦ ⟪W v, ψ₁ v⟫_ℝ) (incomingMeasure ν) :=
      ((Lp.memLp W).integrable_mul (Lp.memLp ψ₁)).congr
        (ae_of_all _ fun v ↦ by simp [RCLike.inner_apply, mul_comm])
    have hnn : ∀ᵐ v : incomingHemisphere ν ∂incomingMeasure ν, 0 ≤ ⟪W v, ψ₁ v⟫_ℝ :=
      (hW_pos.and hψ₁_nn).mono fun v ⟨hw, hp⟩ ↦ by
        rw [RCLike.inner_apply, conj_trivial]; exact mul_nonneg hp hw.le
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnn))
    refine hψ₁_ne (Lp.ext ?_)
    filter_upwards [hW_pos, hae0, Lp.coeFn_zero ℝ 2 (incomingMeasure ν)] with v hw hz h0
    rw [h0, Pi.zero_apply]
    dsimp only [Pi.zero_apply] at hz
    rw [RCLike.inner_apply, conj_trivial, mul_eq_zero] at hz
    exact hz.resolve_right hw.ne'
  refine ⟨(⟪W, ψ₁⟫_ℝ)⁻¹ • ψ₁, by rw [map_smul, map_smul, hψ₁_fix],
    smul_ne_zero (inv_ne_zero hWψ₁_pos.ne') hψ₁_ne,
    by rw [inner_smul_right, inv_mul_cancel₀ hWψ₁_pos.ne'], ?_⟩
  filter_upwards [Lp.coeFn_smul (⟪W, ψ₁⟫_ℝ)⁻¹ ψ₁, hψ₁_nn] with v hsm hv
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hWψ₁_pos.le) hv

/-- **Standard Lean axioms Krein–Rutman / Fredholm-index-zero existence and uniqueness of the
  boundary
equilibrium `Θ`** (without assuming `P 1 = 1` or pre-supplying `Θ`): if `1 ≤ n`, `‖ν‖ = 1`, `R` is
a compact strictly positive flux-conserving albedo operator, `P` is a positivity-preserving
flux-conserving wall reflection operator, and `W ∈ L²(S⁺_ν)` is a.e. strictly positive, then there
exists a unique `Θ ∈ L²(S⁺_ν)` satisfying `compositeBoundaryOp P R Θ = 0` and `⟪W, Θ⟫ = 1`;
moreover `Θ ≥ 0` a.e., `ker (I - P ∘L R) = ℝ ∙ Θ`, `ker ((I - P ∘L R)†) = ℝ ∙ normalWeightIn ν`,
and `(I - P ∘L R) x = y` is solvable iff `⟪normalWeightIn ν, y⟫ = 0`. -/
theorem existsUnique_equilibrium_and_adjoint_ker_of_strictlyPositive {n : ℕ} (hn : 1 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {P : Lp ℝ 2 (outgoingMeasure ν) →L[ℝ] Lp ℝ 2 (incomingMeasure ν)}
    {R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν)}
    (hP_flux : IsFluxConservingWallReflection ν P)
    (hP_pos : IsPositivityPreservingWall ν P)
    (hR_pos : IsStrictlyPositiveAlbedo ν R)
    (hR_comp : IsCompactOperator R)
    {W : Lp ℝ 2 (incomingMeasure ν)} (hW_pos : ∀ᵐ v ∂incomingMeasure ν, 0 < W v) :
    ∃! Θ : Lp ℝ 2 (incomingMeasure ν),
      compositeBoundaryOp P R Θ = 0 ∧ ⟪W, Θ⟫_ℝ = 1 ∧
      (∀ᵐ v ∂incomingMeasure ν, 0 ≤ Θ v) ∧
      LinearMap.ker (compositeBoundaryOp P R).toLinearMap = Submodule.span ℝ {Θ} ∧
      LinearMap.ker (ContinuousLinearMap.adjoint (compositeBoundaryOp P R)).toLinearMap =
        Submodule.span ℝ {normalWeightIn ν} ∧
      (∀ y : Lp ℝ 2 (incomingMeasure ν),
        (∃ x, compositeBoundaryOp P R x = y) ↔ ⟪normalWeightIn ν, y⟫_ℝ = 0) := by
  obtain ⟨Θ, hΘ_fix, hΘ_ne, hWΘ, hΘ_nn⟩ :=
    exists_equilibrium_of_strictlyPositive hn hν hP_flux hP_pos hR_pos hR_comp hW_pos
  have hΘ_ker0 : compositeBoundaryOp P R Θ = 0 := by
    rw [compositeBoundaryOp_apply, hΘ_fix, sub_self]
  obtain ⟨hker, hker_adj, hsolv⟩ :=
    ker_and_adjoint_ker_compositeBoundaryOp_of_strictlyPositive hn hν hP_flux hP_pos hR_pos
      hR_comp hΘ_nn hΘ_ne hΘ_fix
  refine ⟨Θ, ⟨hΘ_ker0, hWΘ, hΘ_nn, hker, hker_adj, hsolv⟩, fun Θ' hΘ' ↦ ?_⟩
  have hmem : Θ' ∈ Submodule.span ℝ {Θ} := by
    rw [← hker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hΘ'.1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
  have hWΘ' := hΘ'.2.1
  rw [inner_smul_right, hWΘ, mul_one] at hWΘ'
  rw [hWΘ', one_smul]

/-! ### 3. Base Case and Hypothesis-Sharpness Counterexample (under standard Lean axioms) -/

/-- **BGK base case (`ℓ = |S^{n-1}|⁻¹`, `2 ≤ n`, `‖ν‖ = 1`) (under standard Lean axioms)**: the
  concrete BGK
Milne–Larsen solution `(bgkMilneWeight ν, bgkRemainderOp ν, bgkMilneOp ν)` and albedo operator
`bgkAlbedoOp ν` form a compact, strictly positive, flux-conserving Milne–Larsen system with
`⟪bgkMilneWeight ν, constIn ν 1⟫ = 1`. -/
theorem bgk_milne_strictlyPositive_witness {n : ℕ} (hn : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    HasMilneDecomposition ν (bgkMilneWeight ν) (bgkRemainderOp ν) (bgkMilneOp ν) ∧
      IsStrictlyPositiveAlbedo ν (bgkAlbedoOp ν) ∧
      IsCompactOperator (bgkAlbedoOp ν) ∧
      ⟪bgkMilneWeight ν, constIn ν 1⟫_ℝ = 1 := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨hasMilneDecomposition_bgkMilneOp hn1 hν,
    ⟨isFluxConservingAlbedo_bgkAlbedoOp hn1 hν, fun ℓ hℓ_nn hℓ_ne ↦ ?_⟩,
    isCompactOperator_bgkAlbedoOp ν,
    inner_bgkMilneWeight_constIn_one hn1 hν⟩
  have hnorm_pos := inner_normalWeightIn_constIn_one_pos hn1 hν
  have hint_pos : 0 < ⟪normalWeightIn ν, ℓ⟫_ℝ := by
    rw [inner_normalWeightIn_eq_integral]
    by_contra hle0; push Not at hle0
    have hint : Integrable (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ * ℓ v)
        (incomingMeasure ν) := by
      have hm : MemLp (fun v : incomingHemisphere ν ↦ ⟪v.1.1, ν⟫_ℝ) 2 (incomingMeasure ν) :=
        MemLp.of_bound
          (((continuous_subtype_val.comp continuous_subtype_val).inner
            continuous_const).aestronglyMeasurable)
          ‖ν‖ (ae_of_all _ fun v ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm v.1.1 ν).trans
              (by rw [mem_sphere_zero_iff_norm.mp v.1.2, one_mul]))
      exact hm.integrable_mul (Lp.memLp ℓ)
    have hnn : ∀ᵐ v : incomingHemisphere ν ∂incomingMeasure ν, 0 ≤ ⟪v.1.1, ν⟫_ℝ * ℓ v :=
      hℓ_nn.mono fun v hv ↦ mul_nonneg (mem_incomingHemisphere_iff.mp v.2).le hv
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp
      (le_antisymm hle0 (integral_nonneg_of_ae hnn))
    refine hℓ_ne (Lp.ext ?_)
    filter_upwards [hae0, Lp.coeFn_zero ℝ 2 (incomingMeasure ν)] with v hz hzero
    rw [hzero, Pi.zero_apply]
    exact (mul_eq_zero.mp hz).resolve_left (mem_incomingHemisphere_iff.mp v.2).ne'
  have hc_pos : 0 < ⟪bgkMilneWeight ν, ℓ⟫_ℝ := by
    rw [bgkMilneWeight_def, inner_smul_left, RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr hnorm_pos) hint_pos
  filter_upwards [Lp.coeFn_smul ⟪bgkMilneWeight ν, ℓ⟫_ℝ (constOut ν 1),
    constOut_ae_eq ν 1] with w hsm h1
  rw [bgkAlbedoOp_apply, hsm, Pi.smul_apply, smul_eq_mul, h1, mul_one]
  exact hc_pos

/-- **Hypothesis-sharpness counterexample (non-strict positivity fails when scattering is purely
directional)**: on `S^{n-1}` (`2 ≤ n`, `‖ν‖ = 1`), the specular-adjoint operator
`R = (specularReflectionOp hν)†` maps `1` to `1` and conserves normal flux
(`IsFluxConservingAlbedo ν R`), yet `compositeBoundaryOp (specularReflectionOp hν) R = 0` and `R`
fails `IsStrictlyPositiveAlbedo ν R`. -/
theorem not_isStrictlyPositiveAlbedo_adjoint_specular {n : ℕ} (hn : 2 ≤ n)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    let R : Lp ℝ 2 (incomingMeasure ν) →L[ℝ] Lp ℝ 2 (outgoingMeasure ν) :=
      ContinuousLinearMap.adjoint (specularReflectionOp hν)
    IsFluxConservingAlbedo ν R ∧ ¬ IsStrictlyPositiveAlbedo ν R ∧
      compositeBoundaryOp (specularReflectionOp hν) R = 0 := by
  intro R
  have hn1 : 1 ≤ n := by omega
  have hrefl : Continuous (sphereReflectionMap hν) := by
    rw [sphereReflectionMap_def hν]
    exact ((Submodule.span ℝ {ν})ᗮ.reflection).isometry_unitSphereEquiv.continuous
  let hhomeo : incomingHemisphere ν ≃ₜ outgoingHemisphere ν :=
    { toEquiv := hemisphereReflectionEquiv hν
      continuous_toFun := Continuous.subtype_mk
        ((hrefl.comp continuous_subtype_val).congr fun v ↦
          (coe_hemisphereReflectionEquiv_apply hν v).symm) _
      continuous_invFun := Continuous.subtype_mk
        ((hrefl.comp continuous_subtype_val).congr fun w ↦
          (coe_hemisphereReflectionEquiv_symm_apply hν w).symm) _ }
  have hmp_symm : MeasurePreserving hhomeo.toMeasurableEquiv.symm
      (outgoingMeasure ν) (incomingMeasure ν) :=
    (measurePreserving_hemisphereReflectionEquiv hν).symm hhomeo.toMeasurableEquiv
  let U : Lp ℝ 2 (outgoingMeasure ν) →ₗᵢ[ℝ] Lp ℝ 2 (incomingMeasure ν) :=
    Lp.compMeasurePreservingₗᵢ ℝ (hemisphereReflectionEquiv hν)
      (measurePreserving_hemisphereReflectionEquiv hν)
  have hspec_eq : specularReflectionOp hν = U.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
    exact (specularReflectionOp_ae_eq hν h).trans
      (Lp.coeFn_compMeasurePreserving h (measurePreserving_hemisphereReflectionEquiv hν)).symm
  have hcomp_one : (specularReflectionOp hν).comp R = 1 := by
    refine ContinuousLinearMap.ext fun ℓ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self]
    have hsurj : ∃ h, U h = ℓ := by
      refine ⟨Lp.compMeasurePreserving hhomeo.toMeasurableEquiv.symm hmp_symm ℓ, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving hhomeo.toMeasurableEquiv.symm hmp_symm ℓ)
          (measurePreserving_hemisphereReflectionEquiv hν),
        (measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving ℓ hmp_symm)] with v hv1 hv2
      exact (hv1.trans hv2).trans (congrArg ℓ ((hemisphereReflectionEquiv hν).left_inv v))
    obtain ⟨h₀, rfl⟩ := hsurj
    have hR_U : R (U h₀) = h₀ := ext_inner_left ℝ fun h ↦ by
      change ⟪h, ContinuousLinearMap.adjoint (specularReflectionOp hν) (U h₀)⟫_ℝ = ⟪h, h₀⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right, hspec_eq]
      exact U.inner_map_map h h₀
    rw [hspec_eq, hR_U]; rfl
  have hR_flux : IsFluxConservingAlbedo ν R := by
    rw [isFluxConservingAlbedo_iff]
    refine ⟨?_, fun ℓ ↦ ?_⟩
    · have h1 : U (constOut ν 1) = constIn ν 1 := by
        rw [← specularReflectionOp_constOut hν 1, hspec_eq]; rfl
      rw [← h1]
      exact ext_inner_left ℝ fun h ↦ by
        change ⟪h, ContinuousLinearMap.adjoint (specularReflectionOp hν) (U (constOut ν 1))⟫_ℝ = _
        rw [ContinuousLinearMap.adjoint_inner_right, hspec_eq]
        exact U.inner_map_map h (constOut ν 1)
    · have h1 : specularReflectionOp hν (normalWeightOut ν) = normalWeightIn ν := by
        refine Lp.ext ?_
        filter_upwards [specularReflectionOp_ae_eq hν (normalWeightOut ν),
          (measurePreserving_hemisphereReflectionEquiv hν).quasiMeasurePreserving.ae_eq_comp
            (normalWeightOut_ae_eq ν),
          normalWeightIn_ae_eq ν] with v hv1 hv2 hv3
        rw [hv1, hv3]
        refine hv2.trans ?_
        dsimp only [Function.comp_apply]
        rw [coe_hemisphereReflectionEquiv_apply, coe_sphereReflectionMap_apply,
          inner_sphereReflection_self hν v.1, abs_neg,
          abs_of_pos (mem_incomingHemisphere_iff.mp v.2)]
      change ⟪normalWeightOut ν, ContinuousLinearMap.adjoint (specularReflectionOp hν) ℓ⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_right, h1]
  have hcomp_zero : compositeBoundaryOp (specularReflectionOp hν) R = 0 := by
    rw [compositeBoundaryOp_def, hcomp_one, sub_self]
  refine ⟨hR_flux, fun hstrict ↦ ?_, hcomp_zero⟩
  have h1_nn : ∀ᵐ v ∂incomingMeasure ν, 0 ≤ constIn ν 1 v :=
    (constIn_ae_eq ν 1).mono fun _ hv ↦ by rw [hv]; norm_num
  have h1_ne : constIn ν 1 ≠ 0 := fun h0 ↦ by
    have hp := inner_normalWeightIn_constIn_one_pos hn1 hν
    rw [h0, inner_zero_right] at hp; exact lt_irrefl 0 hp
  have h1_fix : specularReflectionOp hν (R (constIn ν 1)) = constIn ν 1 := by
    rw [← ContinuousLinearMap.comp_apply, hcomp_one, one_apply_eq_self]
  have hker_span := ker_compositeBoundaryOp_eq_span_of_strictlyPositive hn1 hν
    (isFluxConservingWallReflection_specularReflectionOp hν)
    (isPositivityPreservingWall_specularReflectionOp hν) hstrict h1_nn h1_ne h1_fix
  have hall_span : ∀ x : Lp ℝ 2 (incomingMeasure ν),
      x ∈ Submodule.span ℝ {constIn ν 1} := fun x ↦ by
    rw [← hker_span, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hcomp_zero, zero_apply]
  have hbgk_zero : compositeBoundaryOp (specularReflectionOp hν) (bgkAlbedoOp ν) = 0 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hall_span x)
    rw [map_smul, compositeBoundaryOp_apply,
      ((isFluxConservingAlbedo_iff ν _).mp (isFluxConservingAlbedo_bgkAlbedoOp hn1 hν)).1,
      specularReflectionOp_constOut hν 1, sub_self, smul_zero, zero_apply]
  exact (specular_bgk_compositeBoundaryOp_witness hn hν).2.2.2.2.2 hbgk_zero

end KineticTransport
