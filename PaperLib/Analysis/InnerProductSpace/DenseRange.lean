module

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov

import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence

/-!
# Dense-Range Operators, Damped Gramian Control, and Adjoint Characterization

Characterization of bounded linear operators `G : W →L[𝕜] Z` with dense range between complete
inner product spaces over `𝕜` (`[RCLike 𝕜]`), together with damped Gramian regularization and
approximate control reconstruction.

Dualizing the operator-level Tikhonov framework of
`PaperLib.Analysis.InnerProductSpace.OperatorTikhonov` and
`PaperLib.Analysis.InnerProductSpace.TikhonovConvergence` to `T = G.adjoint : Z →L[𝕜] W`, we
define the damped Gramian normal operator `G.dampedNormalOp α = G.adjoint.tikhonovNormalOp α`
(acting as `v ↦ G (G.adjoint v) + (α : 𝕜) • v`), its continuous linear equivalence
`G.dampedNormalEquiv hα : Z ≃L[𝕜] Z` for `0 < α`, and the regularized approximate control map
`G.dampedControl hα v = G.adjoint ((G.dampedNormalEquiv hα).symm v)`.

By the bias-operator identity and strong zero-damping convergence for `G.adjoint`, the residual
`v - G (G.dampedControl hα v) = (α : 𝕜) • (G.dampedNormalEquiv hα).symm v` converges as `α → 0⁺`
to `(LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W)).starProjection v`, while `G (G.dampedControl hα v)`
converges to `(LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ.starProjection v`. This yields a four-way
equivalence `ContinuousLinearMap.denseRange_tfae` connecting `DenseRange G`, triviality of
`ker G.adjoint`, strict positivity of the Gramian quadratic form `RCLike.re ⟪G (G.adjoint v), v⟫_𝕜`
on nonzero vectors, and vanishing of `(α : 𝕜) • (G.dampedNormalEquiv hα).symm v` as `α → 0⁺`.

## Main declarations

- Damped Gramian normal operator and equivalence (`ContinuousLinearMap`): `dampedNormalOp`,
  `dampedNormalOp_def`, `dampedNormalOp_apply`, `isSelfAdjoint_dampedNormalOp`,
  `re_inner_dampedNormalOp_self`, `dampedNormalEquiv`, `coe_dampedNormalEquiv`,
  `dampedNormalEquiv_apply`, `dampedNormalEquiv_symm_dampedNormalOp`,
  `dampedNormalOp_dampedNormalEquiv_symm`, `norm_dampedNormalEquiv_symm_le`.
- Regularized approximate control and zero-damping limits (`ContinuousLinearMap`): `dampedControl`,
  `dampedControl_def`, `apply_dampedControl_eq`, `sub_apply_dampedControl_eq`,
  `apply_dampedControl_eq_tikhonovOp`, `tendsto_dampedInverse_apply`, `tendsto_apply_dampedControl`.
- Four-way dense-range characterization and equivalences (`ContinuousLinearMap`):
  `inner_comp_adjoint_self`, `denseRange_tfae`, `denseRange_iff_ker_adjoint_eq_bot`,
  `denseRange_iff_injective_adjoint`, `denseRange_iff_forall_re_inner_gram_pos`,
  `denseRange_iff_forall_inner_gram_pos_real`, `denseRange_iff_forall_tendsto_dampedInverse`,
  `denseRange_iff_forall_exists_norm_sub_lt`, `exists_dampedControl_norm_sub_lt`.
- Positive and sharpness witnesses (`ContinuousLinearMap`): `dampedNormalEquiv_symm_id`,
  `dampedControl_id`, `witness_denseRange_id`, `witness_denseRange_id_complex`,
  `witness_denseRange_id_real`, `witness_not_denseRange_finTwo`.
-/

public noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-! ### Damped Gramian normal operator and isomorphism -/

section DampedNormal

variable {𝕜 W Z : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [CompleteSpace W] [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The damped Gramian normal operator `G ∘L G.adjoint + α • id_Z : Z →L[𝕜] Z` defined via
`G.adjoint.tikhonovNormalOp α`. -/
def dampedNormalOp (G : W →L[𝕜] Z) (α : ℝ) : Z →L[𝕜] Z :=
  G.adjoint.tikhonovNormalOp α

/-- Definitional equation for `ContinuousLinearMap.dampedNormalOp`. -/
theorem dampedNormalOp_def (G : W →L[𝕜] Z) (α : ℝ) :
    G.dampedNormalOp α = G.adjoint.tikhonovNormalOp α := by rfl

@[simp, grind =]
theorem dampedNormalOp_apply (G : W →L[𝕜] Z) (α : ℝ) (v : Z) :
    G.dampedNormalOp α v = G (G.adjoint v) + (α : 𝕜) • v := by
  rw [dampedNormalOp_def, tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint]

/-- Self-adjointness of `G.dampedNormalOp α` for every `α : ℝ`. -/
theorem isSelfAdjoint_dampedNormalOp (G : W →L[𝕜] Z) (α : ℝ) :
    IsSelfAdjoint (G.dampedNormalOp α) :=
  G.adjoint.isSelfAdjoint_tikhonovNormalOp α

/-- Real quadratic form identity
`Re ⟪G.dampedNormalOp α v, v⟫ = ‖G.adjoint v‖ ^ 2 + α * ‖v‖ ^ 2`. -/
theorem re_inner_dampedNormalOp_self (G : W →L[𝕜] Z) (α : ℝ) (v : Z) :
    RCLike.re ⟪G.dampedNormalOp α v, v⟫_𝕜 = ‖G.adjoint v‖ ^ 2 + α * ‖v‖ ^ 2 :=
  G.adjoint.re_inner_tikhonovNormalOp_self α v

/-- Topological linear isomorphism `Z ≃L[𝕜] Z` induced by `G.dampedNormalOp α` for `0 < α`. -/
def dampedNormalEquiv (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) : Z ≃L[𝕜] Z :=
  G.adjoint.tikhonovNormalEquiv hα

@[simp]
theorem coe_dampedNormalEquiv (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) :
    (G.dampedNormalEquiv hα : Z →L[𝕜] Z) = G.dampedNormalOp α :=
  G.adjoint.coe_tikhonovNormalEquiv hα

@[simp, grind =]
theorem dampedNormalEquiv_apply (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    G.dampedNormalEquiv hα v = G.dampedNormalOp α v :=
  G.adjoint.tikhonovNormalEquiv_apply hα v

/-- Left inverse identity `(G.dampedNormalEquiv hα).symm (G.dampedNormalOp α v) = v`. -/
theorem dampedNormalEquiv_symm_dampedNormalOp (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    (G.dampedNormalEquiv hα).symm (G.dampedNormalOp α v) = v :=
  G.adjoint.tikhonovNormalEquiv_symm_tikhonovNormalOp hα v

/-- Right inverse identity `G.dampedNormalOp α ((G.dampedNormalEquiv hα).symm v) = v`. -/
theorem dampedNormalOp_dampedNormalEquiv_symm (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    G.dampedNormalOp α ((G.dampedNormalEquiv hα).symm v) = v :=
  G.adjoint.tikhonovNormalOp_tikhonovNormalEquiv_symm hα v

/-- Operator norm bound `‖(G.dampedNormalEquiv hα).symm‖ ≤ α⁻¹` for `0 < α`. -/
theorem norm_dampedNormalEquiv_symm_le (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) :
    ‖(G.dampedNormalEquiv hα).symm.toContinuousLinearMap‖ ≤ α⁻¹ :=
  G.adjoint.norm_tikhonovNormalEquiv_symm_le hα

/-! ### Regularized approximate control and zero-damping limits -/

/-- Regularized approximate control `G.adjoint ((G.dampedNormalEquiv hα).symm v)` for `0 < α`
and target `v : Z`. -/
def dampedControl (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) : W :=
  G.adjoint ((G.dampedNormalEquiv hα).symm v)

/-- Definitional equation for `ContinuousLinearMap.dampedControl`. -/
theorem dampedControl_def (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    G.dampedControl hα v = G.adjoint ((G.dampedNormalEquiv hα).symm v) := by rfl

/-- State identity `G (G.dampedControl hα v) = v - (α : 𝕜) • (G.dampedNormalEquiv hα).symm v`. -/
theorem apply_dampedControl_eq (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    G (G.dampedControl hα v) = v - (α : 𝕜) • (G.dampedNormalEquiv hα).symm v := by
  have h := G.dampedNormalOp_dampedNormalEquiv_symm hα v
  rw [dampedNormalOp_apply, ← dampedControl_def] at h
  exact eq_sub_of_add_eq h

/-- Residual identity `v - G (G.dampedControl hα v) = (α : 𝕜) • (G.dampedNormalEquiv hα).symm v`. -/
theorem sub_apply_dampedControl_eq (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    v - G (G.dampedControl hα v) = (α : 𝕜) • (G.dampedNormalEquiv hα).symm v := by
  rw [G.apply_dampedControl_eq hα v, sub_sub_cancel]

/-- Identification of the controlled state `G (G.dampedControl hα v)` with the operator Tikhonov
reconstruction `G.adjoint.tikhonovOp hα (G.adjoint v)`. -/
theorem apply_dampedControl_eq_tikhonovOp (G : W →L[𝕜] Z) {α : ℝ} (hα : 0 < α) (v : Z) :
    G (G.dampedControl hα v) = G.adjoint.tikhonovOp hα (G.adjoint v) := by
  have hbias := G.adjoint.sub_tikhonovOp_apply_eq hα v
  have hsub := G.sub_apply_dampedControl_eq hα v
  change v - G.adjoint.tikhonovOp hα (G.adjoint v) =
    (α : 𝕜) • (G.dampedNormalEquiv hα).symm v at hbias
  exact sub_right_inj.mp (hsub.trans hbias.symm)

/-- Zero-damping limit of the damped resolvent term: as `α → 0⁺`,
`(α : 𝕜) • (G.dampedNormalEquiv hα).symm v` converges to the orthogonal projection of `v` onto
`LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W)`. -/
theorem tendsto_dampedInverse_apply (G : W →L[𝕜] Z) (v : Z) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α then (α : 𝕜) • (G.dampedNormalEquiv hα).symm v else 0)
      (𝓝[>] 0)
      (𝓝 ((LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W)).starProjection v)) := by
  have hconv : Tendsto
      (fun α : ℝ ↦
        v - (if hα : 0 < α then G.adjoint.tikhonovOp hα (G.adjoint v)
          else (LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ.starProjection v))
      (𝓝[>] 0)
      (𝓝 (v - (LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ.starProjection v)) :=
    tendsto_const_nhds.sub (G.adjoint.tendsto_tikhonovOp_apply v)
  have hlim : v - (LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ.starProjection v =
      (LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W)).starProjection v := by
    rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
  rw [hlim] at hconv
  refine hconv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hpos : 0 < α := hα
  rw [dite_eq_left hpos, dite_eq_left hpos, ← G.apply_dampedControl_eq_tikhonovOp hpos v,
    G.sub_apply_dampedControl_eq hpos v]

/-- Zero-damping limit of the controlled state: as `α → 0⁺`, `G (G.dampedControl hα v)`
converges to the orthogonal projection of `v` onto `(LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ`. -/
theorem tendsto_apply_dampedControl (G : W →L[𝕜] Z) (v : Z) :
    Tendsto
      (fun α : ℝ ↦ if hα : 0 < α then G (G.dampedControl hα v) else 0)
      (𝓝[>] 0)
      (𝓝 ((LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W))ᗮ.starProjection v)) := by
  refine (G.adjoint.tendsto_tikhonovOp_apply v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hpos : 0 < α := hα
  rw [dite_eq_left hpos, dite_eq_left hpos, G.apply_dampedControl_eq_tikhonovOp hpos v]

end DampedNormal

/-! ### Four-way characterization of dense range -/

section Characterization

variable {𝕜 W Z : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]

/-- Gramian quadratic form identity `⟪G (G.adjoint v), v⟫_𝕜 = ((‖G.adjoint v‖ ^ 2 : ℝ) : 𝕜)`. -/
theorem inner_comp_adjoint_self [CompleteSpace W] [CompleteSpace Z]
    (G : W →L[𝕜] Z) (v : Z) :
    ⟪G (G.adjoint v), v⟫_𝕜 = ((‖G.adjoint v‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← G.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Pointwise norm-approximation characterization of dense range. -/
theorem denseRange_iff_forall_exists_norm_sub_lt (G : W →L[𝕜] Z) :
    DenseRange G ↔ ∀ (v : Z) (ε : ℝ), 0 < ε → ∃ u : W, ‖G u - v‖ < ε := by
  simp_rw [Metric.denseRange_iff, dist_eq_norm, norm_sub_rev]

section Hilbert

variable [CompleteSpace W] [CompleteSpace Z]

/-- Four-way characterization of dense range for a bounded linear operator `G : W →L[𝕜] Z`
between complete inner product spaces over `𝕜`:
1. `DenseRange G`,
2. `LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥`,
3. `∀ v : Z, v ≠ 0 → 0 < RCLike.re ⟪G (G.adjoint v), v⟫_𝕜`,
4. `∀ v : Z, Tendsto (α ↦ α • (G.dampedNormalEquiv hα).symm v) (𝓝[>] 0) (𝓝 0)`. -/
theorem denseRange_tfae (G : W →L[𝕜] Z) :
    List.TFAE [
      DenseRange G,
      LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥,
      ∀ v : Z, v ≠ 0 → 0 < RCLike.re ⟪G (G.adjoint v), v⟫_𝕜,
      ∀ v : Z, Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then (α : 𝕜) • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 0)
    ] := by
  tfae_have 1 ↔ 2 := by
    have hrange : Set.range G = (G.range : Set Z) := by
      ext z
      simp [LinearMap.mem_range]
    change Dense (Set.range G) ↔ _
    rw [hrange, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, G.orthogonal_range]
  tfae_have 2 → 3 := by
    intro hker v hv
    rw [G.inner_comp_adjoint_self v, RCLike.ofReal_re]
    refine sq_pos_of_ne_zero ?_
    intro hnorm
    apply hv
    have hadj : G.adjoint v = 0 := norm_eq_zero.mp hnorm
    have hvker : v ∈ LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) := hadj
    rwa [hker, Submodule.mem_bot] at hvker
  tfae_have 3 → 2 := by
    intro hpos
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hlt := hpos v hv0
    have hadj : G.adjoint v = 0 := hv
    rw [hadj, map_zero, inner_zero_left, map_zero] at hlt
    exact lt_irrefl 0 hlt
  tfae_have 2 → 4 := by
    intro hker v
    simpa [hker, Submodule.starProjection_bot] using G.tendsto_dampedInverse_apply v
  tfae_have 4 → 2 := by
    intro htend
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hlim0 := htend v
    have hlimP := G.tendsto_dampedInverse_apply v
    have hPv : (LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W)).starProjection v = v :=
      Submodule.starProjection_eq_self_iff.mpr hv
    rw [hPv] at hlimP
    exact tendsto_nhds_unique hlimP hlim0
  tfae_finish

/-- Equivalence between `DenseRange G` and `LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥`. -/
theorem denseRange_iff_ker_adjoint_eq_bot (G : W →L[𝕜] Z) :
    DenseRange G ↔ LinearMap.ker (G.adjoint : Z →ₗ[𝕜] W) = ⊥ :=
  G.denseRange_tfae.out 1 2

/-- Equivalence between `DenseRange G` and `Function.Injective G.adjoint`. -/
theorem denseRange_iff_injective_adjoint (G : W →L[𝕜] Z) :
    DenseRange G ↔ Function.Injective G.adjoint := by
  rw [G.denseRange_iff_ker_adjoint_eq_bot, LinearMap.ker_eq_bot, ContinuousLinearMap.coe_coe]

/-- Equivalence between `DenseRange G` and strict positivity of
`RCLike.re ⟪G (G.adjoint v), v⟫_𝕜` for all nonzero `v : Z`. -/
theorem denseRange_iff_forall_re_inner_gram_pos (G : W →L[𝕜] Z) :
    DenseRange G ↔ ∀ v : Z, v ≠ 0 → 0 < RCLike.re ⟪G (G.adjoint v), v⟫_𝕜 :=
  G.denseRange_tfae.out 1 3

/-- Real Hilbert-space specialization: `DenseRange G ↔ ∀ v ≠ 0, 0 < ⟪G (G.adjoint v), v⟫_ℝ`. -/
theorem denseRange_iff_forall_inner_gram_pos_real {W₀ Z₀ : Type*}
    [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
    [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀] [CompleteSpace Z₀]
    (G : W₀ →L[ℝ] Z₀) :
    DenseRange G ↔ ∀ v : Z₀, v ≠ 0 → 0 < ⟪G (G.adjoint v), v⟫_ℝ := by
  simpa using G.denseRange_iff_forall_re_inner_gram_pos

/-- Equivalence between `DenseRange G` and pointwise vanishing of
`(α : 𝕜) • (G.dampedNormalEquiv hα).symm v` as `α → 0⁺`. -/
theorem denseRange_iff_forall_tendsto_dampedInverse (G : W →L[𝕜] Z) :
    DenseRange G ↔ ∀ v : Z,
      Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then (α : 𝕜) • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 0) :=
  G.denseRange_tfae.out 1 4

/-- Constructive approximate control theorem: if `DenseRange G`, then for every target `v : Z`
and tolerance `ε > 0`, there exists `α > 0` whose regularized control `G.dampedControl hα v`
steers `G` within `ε` of `v`. -/
theorem exists_dampedControl_norm_sub_lt (G : W →L[𝕜] Z) (hG : DenseRange G)
    (v : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (hα : 0 < α), ‖G (G.dampedControl hα v) - v‖ < ε := by
  have hlim := G.denseRange_iff_forall_tendsto_dampedInverse.mp hG v
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hball⟩ := hlim ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hmem : δ / 2 ∈ Set.Ioi (0 : ℝ) := hhalf_pos
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hres := hball hmem hdist
  rw [dite_eq_left hhalf_pos, dist_zero_right] at hres
  rwa [← norm_sub_rev v, G.sub_apply_dampedControl_eq hhalf_pos v]

end Hilbert

end Characterization

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Closed-form evaluation of `(G.dampedNormalEquiv hα).symm` for `G = ContinuousLinearMap.id 𝕜 𝕜`
over `[RCLike 𝕜]`. -/
theorem dampedNormalEquiv_symm_id {𝕜 : Type*} [RCLike 𝕜] {α : ℝ} (hα : 0 < α) (v : 𝕜) :
    ((ContinuousLinearMap.id 𝕜 𝕜).dampedNormalEquiv hα).symm v = (((1 + α)⁻¹ : ℝ) : 𝕜) * v := by
  apply ((ContinuousLinearMap.id 𝕜 𝕜).dampedNormalEquiv hα).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, dampedNormalEquiv_apply, dampedNormalOp_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hpos : (1 + (α : 𝕜)) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + α by linarith).ne'
  push_cast
  rw [smul_eq_mul]
  field_simp [hpos]

/-- Closed-form evaluation of `dampedControl` for `G = ContinuousLinearMap.id 𝕜 𝕜`. -/
theorem dampedControl_id {𝕜 : Type*} [RCLike 𝕜] {α : ℝ} (hα : 0 < α) (v : 𝕜) :
    (ContinuousLinearMap.id 𝕜 𝕜).dampedControl hα v = (((1 + α)⁻¹ : ℝ) : 𝕜) * v := by
  rw [dampedControl_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    dampedNormalEquiv_symm_id hα v]

/-- Positive witness on any `[RCLike 𝕜]` (in particular `ℂ` and `ℝ`):
`G = ContinuousLinearMap.id 𝕜 𝕜` satisfies all four conditions of `denseRange_tfae`. -/
theorem witness_denseRange_id (𝕜 : Type*) [RCLike 𝕜] :
    DenseRange (ContinuousLinearMap.id 𝕜 𝕜) ∧
      LinearMap.ker ((ContinuousLinearMap.id 𝕜 𝕜).adjoint : 𝕜 →ₗ[𝕜] 𝕜) = ⊥ ∧
      (∀ v : 𝕜, v ≠ 0 →
        0 < RCLike.re ⟪ContinuousLinearMap.id 𝕜 𝕜 ((ContinuousLinearMap.id 𝕜 𝕜).adjoint v), v⟫_𝕜) ∧
      (∀ v : 𝕜, Tendsto
        (fun α : ℝ ↦
          if hα : 0 < α then (α : 𝕜) • ((ContinuousLinearMap.id 𝕜 𝕜).dampedNormalEquiv hα).symm v
          else 0)
        (𝓝[>] 0) (𝓝 0)) := by
  have hdense : DenseRange (ContinuousLinearMap.id 𝕜 𝕜) := Function.surjective_id.denseRange
  exact ⟨hdense,
    (ContinuousLinearMap.id 𝕜 𝕜).denseRange_iff_ker_adjoint_eq_bot.mp hdense,
    (ContinuousLinearMap.id 𝕜 𝕜).denseRange_iff_forall_re_inner_gram_pos.mp hdense,
    (ContinuousLinearMap.id 𝕜 𝕜).denseRange_iff_forall_tendsto_dampedInverse.mp hdense⟩

/-- Positive witness specialization on `ℂ`. -/
theorem witness_denseRange_id_complex :
    DenseRange (ContinuousLinearMap.id ℂ ℂ) ∧
      LinearMap.ker ((ContinuousLinearMap.id ℂ ℂ).adjoint : ℂ →ₗ[ℂ] ℂ) = ⊥ ∧
      (∀ v : ℂ, v ≠ 0 →
        0 < RCLike.re ⟪ContinuousLinearMap.id ℂ ℂ ((ContinuousLinearMap.id ℂ ℂ).adjoint v), v⟫_ℂ) ∧
      (∀ v : ℂ, Tendsto
        (fun α : ℝ ↦
          if hα : 0 < α then (α : ℂ) • ((ContinuousLinearMap.id ℂ ℂ).dampedNormalEquiv hα).symm v
          else 0)
        (𝓝[>] 0) (𝓝 0)) :=
  witness_denseRange_id ℂ

/-- Positive witness specialization on `ℝ`. -/
theorem witness_denseRange_id_real :
    DenseRange (ContinuousLinearMap.id ℝ ℝ) ∧
      LinearMap.ker ((ContinuousLinearMap.id ℝ ℝ).adjoint : ℝ →ₗ[ℝ] ℝ) = ⊥ ∧
      (∀ v : ℝ, v ≠ 0 →
        0 < ⟪ContinuousLinearMap.id ℝ ℝ ((ContinuousLinearMap.id ℝ ℝ).adjoint v), v⟫_ℝ) ∧
      (∀ v : ℝ, Tendsto
        (fun α : ℝ ↦
          if hα : 0 < α then α • ((ContinuousLinearMap.id ℝ ℝ).dampedNormalEquiv hα).symm v
          else 0)
        (𝓝[>] 0) (𝓝 0)) :=
  witness_denseRange_id ℝ

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` using coordinate projection onto axis `0`:
`v = !₂[0, 1] ≠ 0`, `v ∈ ker G.adjoint`, `⟪G (G.adjoint v), v⟫_ℝ = 0`, the damped inverse term
`α • (G.dampedNormalEquiv hα).symm v` equals `v` for all `α > 0` and fails to tend to `0`, and
`¬ DenseRange G`. -/
theorem witness_not_denseRange_finTwo :
    ∃ (G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
      v ≠ 0 ∧
      v ∈ LinearMap.ker (G.adjoint : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      ⟪G (G.adjoint v), v⟫_ℝ = 0 ∧
      (∀ {α : ℝ} (hα : 0 < α), α • (G.dampedNormalEquiv hα).symm v = v) ∧
      ¬ Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then α • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 0) ∧
      ¬ DenseRange G := by
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight !₂[(1 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hG_sa : G.adjoint = G := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [G, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      PiLp.smul_apply, smul_eq_mul]
    simp [mul_comm]
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0
    simp [v] at h1
  have hv_ker :
      v ∈ LinearMap.ker (G.adjoint : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    change G.adjoint v = 0
    rw [hG_sa]
    simp [G, v]
  have hgram : ⟪G (G.adjoint v), v⟫_ℝ = 0 := by
    have hadj : G.adjoint v = 0 := hv_ker
    rw [hadj, map_zero, inner_zero_left]
  have hdamp : ∀ {α : ℝ} (hα : 0 < α), α • (G.dampedNormalEquiv hα).symm v = v := by
    intro α hα
    have heq : (G.dampedNormalEquiv hα).symm v = α⁻¹ • v := by
      apply (G.dampedNormalEquiv hα).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, dampedNormalEquiv_apply, dampedNormalOp_apply,
        map_smul, smul_smul]
      have hadj : G.adjoint v = 0 := hv_ker
      rw [hadj, smul_zero, map_zero, zero_add, RCLike.ofReal_real_eq_id, id_eq,
        mul_inv_cancel₀ hα.ne', one_smul]
    rw [heq, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  have hnot_tend :
      ¬ Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then α • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 0) := by
    intro hlim0
    have hlimv : Tendsto
        (fun α : ℝ ↦ if hα : 0 < α then α • (G.dampedNormalEquiv hα).symm v else 0)
        (𝓝[>] 0) (𝓝 v) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hpos : 0 < α := hα
      rw [dite_eq_left hpos, hdamp hpos]
    exact hv_ne (tendsto_nhds_unique hlimv hlim0)
  have hnot_dense : ¬ DenseRange G := by
    intro hdense
    exact hnot_tend (G.denseRange_iff_forall_tendsto_dampedInverse.mp hdense v)
  exact ⟨G, hv_ne, hv_ker, hgram, hdamp, hnot_tend, hnot_dense⟩

end Witnesses

end ContinuousLinearMap

