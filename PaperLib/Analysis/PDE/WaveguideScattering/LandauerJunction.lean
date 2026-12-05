module

public import PaperLib.Analysis.PDE.WaveguideScattering.RedhefferCascade

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Landauer-Büttiker Conductance, Flux-Unitary Transfer Operators, and Kirchhoff-Robin Star Junctions
Unitary block flux conservation and phase-orthogonality identities for two-port `L²` scattering
operators, two-terminal Landauer-Büttiker conductance reciprocity without time-reversal symmetry,
channel-mismatch reflection excess, three-terminal chiral non-reciprocity, Potapov-Redheffer
transfer-scattering duality and Redheffer cascade homomorphism, and multi-lead Kirchhoff-Robin
(`δ`-coupling) star-junction scattering operators.

## Main declarations

* `PaperLib.ContinuousLinearMap.adjoint_blockEntry11_comp_add_adjoint_blockEntry21_comp`--
  `PaperLib.ContinuousLinearMap.blockEntry11_comp_adjoint_blockEntry21_add`: unitary block flux and
  phase-orthogonality identities.
* `PaperLib.ContinuousLinearMap.landauerConductanceRL`,
  `PaperLib.ContinuousLinearMap.landauerConductanceLR`,
  `PaperLib.ContinuousLinearMap.landauerConductanceRL_eq_landauerConductanceLR`,
  `PaperLib.ContinuousLinearMap.landauerConductanceRL_le_min_finrank`,
  `PaperLib.ContinuousLinearMap.re_trace_blockEntry22_sub_re_trace_blockEntry11`,
  `PaperLib.ContinuousLinearMap.max_finrank_sub_le_re_trace_blockEntry22`: two-terminal
  Landauer-Büttiker conductance reciprocity and channel-mismatch reflection excess.
* `PaperLib.ContinuousLinearMap.chiralThreeLeadScattering`,
  `PaperLib.ContinuousLinearMap.chiralThreeLeadScattering_asymmetry`: three-terminal chiral witness.
* `PaperLib.ContinuousLinearMap.fluxSignature`,
  `PaperLib.ContinuousLinearMap.IsFluxIsometric`,
  `PaperLib.ContinuousLinearMap.transferToScattering`,
  `PaperLib.ContinuousLinearMap.scatteringToTransfer`,
  `PaperLib.ContinuousLinearMap.transferScatteringEquiv`,
  `PaperLib.ContinuousLinearMap.isFluxIsometric_iff_isometry_transferToScattering`,
  `PaperLib.ContinuousLinearMap.transferToScattering_comp`: Potapov-Redheffer transform,
  flux-isometry equivalence, and Redheffer cascade homomorphism.
* `PaperLib.EuclideanSpace.democraticOnes`, `PaperLib.EuclideanSpace.starJunctionScattering`,
  `PaperLib.EuclideanSpace.opNorm_starJunctionScattering_le_one_iff`,
  `PaperLib.EuclideanSpace.starJunctionScattering_mem_unitary_iff`,
  `PaperLib.EuclideanSpace.inner_single_starJunctionScattering_zero`,
  `PaperLib.EuclideanSpace.norm_sq_inner_single_starJunctionScattering_zero`,
  `PaperLib.EuclideanSpace.opNorm_starJunctionScattering_sub_neg_one`,
  `PaperLib.EuclideanSpace.tendsto_opNorm_starJunctionScattering_atTop`,
  `PaperLib.EuclideanSpace.tendsto_opNorm_starJunctionScattering_atBot`: Kirchhoff-Robin
  star-junction scattering, passivity/unitarity criteria, topological reflection, and Dirichlet
  limit.
-/
public section
noncomputable section

open scoped InnerProductSpace
open _root_.ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

section LandauerUnitaryBlocks
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  {S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}
private lemma unitary_adjoint_comp_blocks (hS : S ∈ unitary _) :
    (S.blockEntry11.adjoint ∘L S.blockEntry11 + S.blockEntry21.adjoint ∘L S.blockEntry21 =
        .id 𝕜 H₁) ∧
      (S.blockEntry11.adjoint ∘L S.blockEntry12 + S.blockEntry21.adjoint ∘L S.blockEntry22 = 0) ∧
      (S.blockEntry12.adjoint ∘L S.blockEntry12 + S.blockEntry22.adjoint ∘L S.blockEntry22 =
        .id 𝕜 H₂) := by
  have h : S.adjoint ∘L S = .id 𝕜 _ := (Unitary.mem_iff.mp hS).1
  conv_lhs at h => rw [← blockOp_blockEntries S, adjoint_blockOp, blockOp_comp_blockOp]
  rw [← blockOp_id, blockOp_eq_iff] at h; exact ⟨h.1, h.2.1, h.2.2.2⟩

private lemma unitary_comp_adjoint_blocks (hS : S ∈ unitary _) :
    (S.blockEntry11 ∘L S.blockEntry11.adjoint + S.blockEntry12 ∘L S.blockEntry12.adjoint =
        .id 𝕜 H₁) ∧
      (S.blockEntry11 ∘L S.blockEntry21.adjoint + S.blockEntry12 ∘L S.blockEntry22.adjoint = 0) ∧
      (S.blockEntry21 ∘L S.blockEntry21.adjoint + S.blockEntry22 ∘L S.blockEntry22.adjoint =
        .id 𝕜 H₂) := by
  have h : S ∘L S.adjoint = .id 𝕜 _ := (Unitary.mem_iff.mp hS).2
  conv_lhs at h => rw [← blockOp_blockEntries S, adjoint_blockOp, blockOp_comp_blockOp]
  rw [← blockOp_id, blockOp_eq_iff] at h; exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Incoming-lead `H₁` flux conservation `S₁₁† S₁₁ + S₂₁† S₂₁ = I_{H₁}` for unitary `S`. -/
theorem adjoint_blockEntry11_comp_add_adjoint_blockEntry21_comp (hS : S ∈ unitary _) :
    S.blockEntry11.adjoint ∘L S.blockEntry11 + S.blockEntry21.adjoint ∘L S.blockEntry21 =
      .id 𝕜 H₁ := (unitary_adjoint_comp_blocks hS).1

/-- Incoming-lead `H₂` flux conservation `S₂₂† S₂₂ + S₁₂† S₁₂ = I_{H₂}` for unitary `S`. -/
theorem adjoint_blockEntry22_comp_add_adjoint_blockEntry12_comp (hS : S ∈ unitary _) :
    S.blockEntry22.adjoint ∘L S.blockEntry22 + S.blockEntry12.adjoint ∘L S.blockEntry12 =
      .id 𝕜 H₂ := by rw [add_comm]; exact (unitary_adjoint_comp_blocks hS).2.2

/-- Outgoing-lead `H₁` flux conservation `S₁₁ S₁₁† + S₁₂ S₁₂† = I_{H₁}` for unitary `S`. -/
theorem blockEntry11_comp_adjoint_add_blockEntry12_comp_adjoint (hS : S ∈ unitary _) :
    S.blockEntry11 ∘L S.blockEntry11.adjoint + S.blockEntry12 ∘L S.blockEntry12.adjoint =
      .id 𝕜 H₁ := (unitary_comp_adjoint_blocks hS).1

/-- Outgoing-lead `H₂` flux conservation `S₂₂ S₂₂† + S₂₁ S₂₁† = I_{H₂}` for unitary `S`. -/
theorem blockEntry22_comp_adjoint_add_blockEntry21_comp_adjoint (hS : S ∈ unitary _) :
    S.blockEntry22 ∘L S.blockEntry22.adjoint + S.blockEntry21 ∘L S.blockEntry21.adjoint =
      .id 𝕜 H₂ := by rw [add_comm]; exact (unitary_comp_adjoint_blocks hS).2.2

/-- Incoming-channel phase orthogonality `S₁₁† S₁₂ + S₂₁† S₂₂ = 0` for unitary `S`. -/
theorem adjoint_blockEntry11_comp_blockEntry12_add (hS : S ∈ unitary _) :
    S.blockEntry11.adjoint ∘L S.blockEntry12 + S.blockEntry21.adjoint ∘L S.blockEntry22 = 0 :=
  (unitary_adjoint_comp_blocks hS).2.1

/-- Outgoing-channel phase orthogonality `S₁₁ S₂₁† + S₁₂ S₂₂† = 0` for unitary `S`. -/
theorem blockEntry11_comp_adjoint_blockEntry21_add (hS : S ∈ unitary _) :
    S.blockEntry11 ∘L S.blockEntry21.adjoint + S.blockEntry12 ∘L S.blockEntry22.adjoint = 0 :=
  (unitary_comp_adjoint_blocks hS).2.1
end LandauerUnitaryBlocks

section LandauerConductance
variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [FiniteDimensional 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [FiniteDimensional 𝕜 H₂]

/-- Local completeness instance for the finite-dimensional lead space `H₁`. -/
local instance instCompleteSpaceH₁ : CompleteSpace H₁ := FiniteDimensional.completeSpace 𝕜 H₁

/-- Local completeness instance for the finite-dimensional lead space `H₂`. -/
local instance instCompleteSpaceH₂ : CompleteSpace H₂ := FiniteDimensional.completeSpace 𝕜 H₂

/-- Dimensionless left-to-right Landauer-Büttiker conductance `Re tr_{H₁}(S₂₁† S₂₁)`. -/
@[expose] def landauerConductanceRL (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) : ℝ :=
  RCLike.re ((S.blockEntry21.adjoint ∘L S.blockEntry21).toLinearMap.trace 𝕜 H₁)

/-- Dimensionless right-to-left Landauer-Büttiker conductance `Re tr_{H₂}(S₁₂† S₁₂)`. -/
@[expose] def landauerConductanceLR (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) : ℝ :=
  RCLike.re ((S.blockEntry12.adjoint ∘L S.blockEntry12).toLinearMap.trace 𝕜 H₂)

/-- Definitional trace formula for `landauerConductanceRL`. -/
theorem landauerConductanceRL_def (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    landauerConductanceRL S =
      RCLike.re ((S.blockEntry21.adjoint ∘L S.blockEntry21).toLinearMap.trace 𝕜 H₁) := rfl

/-- Definitional trace formula for `landauerConductanceLR`. -/
theorem landauerConductanceLR_def (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    landauerConductanceLR S =
      RCLike.re ((S.blockEntry12.adjoint ∘L S.blockEntry12).toLinearMap.trace 𝕜 H₂) := rfl

/-- `landauerConductanceRL` is nonnegative for every bounded two-port operator `S`. -/
theorem landauerConductanceRL_nonneg (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    0 ≤ landauerConductanceRL S :=
  (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry21).toLinearMap.trace_nonneg).1

/-- `landauerConductanceLR` is nonnegative for every bounded two-port operator `S`. -/
theorem landauerConductanceLR_nonneg (S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)) :
    0 ≤ landauerConductanceLR S :=
  (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry12).toLinearMap.trace_nonneg).1

section UnitaryLandauer
variable {S : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)}

/-- Two-terminal Landauer-Büttiker directional conductance equality: for any unitary two-port
scattering operator `S` on finite-dimensional Hilbert spaces `H₁` and `H₂` (without any
time-reversal symmetry assumption), `landauerConductanceRL S = landauerConductanceLR S`. -/
theorem landauerConductanceRL_eq_landauerConductanceLR (hS : S ∈ unitary _) :
    landauerConductanceRL S = landauerConductanceLR S := by
  have h1 := congrArg (fun T : H₁ →L[𝕜] H₁ ↦ T.toLinearMap.trace 𝕜 H₁)
    (adjoint_blockEntry11_comp_add_adjoint_blockEntry21_comp hS)
  have h2 := congrArg (fun T : H₁ →L[𝕜] H₁ ↦ T.toLinearMap.trace 𝕜 H₁)
    (blockEntry11_comp_adjoint_add_blockEntry12_comp_adjoint hS)
  simp only [toLinearMap_add, toLinearMap_comp, map_add, coe_id, LinearMap.trace_id] at h1 h2
  rw [LinearMap.trace_comp_comm' S.blockEntry11.adjoint.toLinearMap S.blockEntry11.toLinearMap,
    LinearMap.trace_comp_comm' S.blockEntry12.adjoint.toLinearMap S.blockEntry12.toLinearMap] at h2
  exact congrArg RCLike.re (by
    simp only [toLinearMap_comp]; exact add_left_cancel (h1.trans h2.symm))

private lemma re_trace_reflection_add_conductance (hS : S ∈ unitary _) :
    (RCLike.re ((S.blockEntry11.adjoint ∘L S.blockEntry11).toLinearMap.trace 𝕜 H₁) +
        landauerConductanceRL S = (Module.finrank 𝕜 H₁ : ℝ)) ∧
      (RCLike.re ((S.blockEntry22.adjoint ∘L S.blockEntry22).toLinearMap.trace 𝕜 H₂) +
        landauerConductanceLR S = (Module.finrank 𝕜 H₂ : ℝ)) := by
  have h1 := congrArg (fun T : H₁ →L[𝕜] H₁ ↦ RCLike.re (T.toLinearMap.trace 𝕜 H₁))
    (adjoint_blockEntry11_comp_add_adjoint_blockEntry21_comp hS)
  have h2 := congrArg (fun T : H₂ →L[𝕜] H₂ ↦ RCLike.re (T.toLinearMap.trace 𝕜 H₂))
    (adjoint_blockEntry22_comp_add_adjoint_blockEntry12_comp hS)
  simp only [toLinearMap_add, map_add, coe_id, LinearMap.trace_id, RCLike.natCast_re] at h1 h2
  exact ⟨h1, h2⟩

/-- Channel-count upper bound `landauerConductanceRL S ≤ min (finrank 𝕜 H₁) (finrank 𝕜 H₂)` for
any unitary two-port scattering operator `S`. -/
theorem landauerConductanceRL_le_min_finrank (hS : S ∈ unitary _) :
    landauerConductanceRL S ≤ min (Module.finrank 𝕜 H₁ : ℝ) (Module.finrank 𝕜 H₂ : ℝ) := by
  obtain ⟨h1, h2⟩ := re_trace_reflection_add_conductance hS
  have hnn1 :=
    (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry11).toLinearMap.trace_nonneg).1
  have hnn2 :=
    (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry22).toLinearMap.trace_nonneg).1
  have heq := landauerConductanceRL_eq_landauerConductanceLR hS
  exact le_min (by linarith) (by linarith)

/-- Exact channel-mismatch reflection excess `Re tr(S₂₂† S₂₂) - Re tr(S₁₁† S₁₁) = N₂ - N₁` for
unitary two-port scattering operators on finite-dimensional leads. -/
theorem re_trace_blockEntry22_sub_re_trace_blockEntry11 (hS : S ∈ unitary _) :
    RCLike.re ((S.blockEntry22.adjoint ∘L S.blockEntry22).toLinearMap.trace 𝕜 H₂) -
      RCLike.re ((S.blockEntry11.adjoint ∘L S.blockEntry11).toLinearMap.trace 𝕜 H₁) =
      (Module.finrank 𝕜 H₂ : ℝ) - (Module.finrank 𝕜 H₁ : ℝ) := by
  obtain ⟨h1, h2⟩ := re_trace_reflection_add_conductance hS
  linarith [landauerConductanceRL_eq_landauerConductanceLR hS]

/-- Lower bound `max (finrank 𝕜 H₂ - finrank 𝕜 H₁, 0) ≤ Re tr(S₂₂† S₂₂)` on right-lead reflection
forced by channel mismatch. -/
theorem max_finrank_sub_le_re_trace_blockEntry22 (hS : S ∈ unitary _) :
    max ((Module.finrank 𝕜 H₂ : ℝ) - (Module.finrank 𝕜 H₁ : ℝ)) 0 ≤
      RCLike.re ((S.blockEntry22.adjoint ∘L S.blockEntry22).toLinearMap.trace 𝕜 H₂) := by
  have hdiff := re_trace_blockEntry22_sub_re_trace_blockEntry11 hS
  have hnn1 :=
    (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry11).toLinearMap.trace_nonneg).1
  have hnn2 :=
    (RCLike.nonneg_iff.mp (isPositive_adjoint_comp_self S.blockEntry22).toLinearMap.trace_nonneg).1
  exact max_le (by linarith) hnn2
end UnitaryLandauer
end LandauerConductance

section ChiralThreeLead
/-- Cyclic three-lead chiral scattering operator on `EuclideanSpace ℂ (Fin 3)` sending
`(z₀, z₁, z₂) ↦ (z₂, z₀, z₁)`, i.e. `(S x)_i = x_{i - 1}`. -/
@[expose] def chiralThreeLeadScattering :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.subRight (1 : Fin 3)).symm).toContinuousLinearMap

/-- Definitional coordinate-permutation formula for `chiralThreeLeadScattering`. -/
theorem chiralThreeLeadScattering_def : chiralThreeLeadScattering =
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.subRight (1 : Fin 3)).symm).toContinuousLinearMap := rfl

/-- Coordinate evaluation `(chiralThreeLeadScattering x) i = x (i - 1)`. -/
@[simp, grind =] theorem chiralThreeLeadScattering_apply (x : EuclideanSpace ℂ (Fin 3))
    (i : Fin 3) : chiralThreeLeadScattering x i = x (i - 1) := rfl

/-- Explicit action of `chiralThreeLeadScattering` on `3`-tuples `!₂[z₀, z₁, z₂]`. -/
theorem chiralThreeLeadScattering_tuple (z₀ z₁ z₂ : ℂ) :
    chiralThreeLeadScattering !₂[z₀, z₁, z₂] = !₂[z₂, z₀, z₁] := by ext i; fin_cases i <;> rfl

/-- `chiralThreeLeadScattering` is unitary on `EuclideanSpace ℂ (Fin 3)`. -/
theorem chiralThreeLeadScattering_mem_unitary :
    chiralThreeLeadScattering ∈
      unitary (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.subRight (1 : Fin 3)).symm
  have hadj : chiralThreeLeadScattering.adjoint = e.symm.toContinuousLinearMap := by
    refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    change ⟪e.symm x, y⟫_ℂ = ⟪x, e y⟫_ℂ; rw [← e.inner_map_map (e.symm x) y, e.apply_symm_apply]
  rw [Unitary.mem_iff, star_eq_adjoint, hadj]
  exact ⟨by ext x i; exact congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) (e.symm_apply_apply x),
    by ext x i; exact congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) (e.apply_symm_apply x)⟩

/-- Forward chiral transmission probability `|⟨e₁, S_{cyc} e₀⟩|² = 1` from lead `0` to lead `1`. -/
theorem chiralThreeLeadScattering_prob_one_zero :
    ‖⟪EuclideanSpace.single (1 : Fin 3) (1 : ℂ),
        chiralThreeLeadScattering (EuclideanSpace.single 0 1)⟫_ℂ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, chiralThreeLeadScattering_apply,
    show (1 : Fin 3) - 1 = 0 by decide]; simp

/-- Reverse chiral transmission probability `|⟨e₀, S_{cyc} e₁⟩|² = 0` from lead `1` to lead `0`. -/
theorem chiralThreeLeadScattering_prob_zero_one :
    ‖⟪EuclideanSpace.single (0 : Fin 3) (1 : ℂ),
        chiralThreeLeadScattering (EuclideanSpace.single 1 1)⟫_ℂ‖ ^ 2 = 0 := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul, chiralThreeLeadScattering_apply,
    show (0 : Fin 3) - 1 = 2 by decide]; simp

/-- Three-terminal chiral sharpness: `chiralThreeLeadScattering` is unitary on `ℂ³`, yet its
pairwise transmission probabilities between leads `0` and `1` satisfy `1 ≠ 0`. -/
theorem chiralThreeLeadScattering_asymmetry :
    chiralThreeLeadScattering ∈ unitary _ ∧
      ‖⟪EuclideanSpace.single 1 1, chiralThreeLeadScattering (EuclideanSpace.single 0 1)⟫_ℂ‖ ^ 2 =
        1 ∧
      ‖⟪EuclideanSpace.single 0 1, chiralThreeLeadScattering (EuclideanSpace.single 1 1)⟫_ℂ‖ ^ 2 =
        0 ∧
      ‖⟪EuclideanSpace.single 1 1, chiralThreeLeadScattering (EuclideanSpace.single 0 1)⟫_ℂ‖ ^ 2 ≠
        ‖⟪EuclideanSpace.single 0 1,
            chiralThreeLeadScattering (EuclideanSpace.single 1 1)⟫_ℂ‖ ^ 2 :=
  ⟨chiralThreeLeadScattering_mem_unitary, chiralThreeLeadScattering_prob_one_zero,
    chiralThreeLeadScattering_prob_zero_one, by
      rw [chiralThreeLeadScattering_prob_one_zero, chiralThreeLeadScattering_prob_zero_one]
      exact one_ne_zero⟩

end ChiralThreeLead

section FluxSignature
variable (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Longitudinal flux signature `J_H = [[I_H, 0], [0, -I_H]]` on `WithLp 2 (H × H)`. -/
@[expose] def fluxSignature : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp (.id 𝕜 H) 0 0 (-.id 𝕜 H)

/-- Definitional `2 × 2` block formula for `fluxSignature`. -/
theorem fluxSignature_def : fluxSignature 𝕜 H = blockOp (.id 𝕜 H) 0 0 (-.id 𝕜 H) := rfl

/-- Pointwise action of `fluxSignature` on `WithLp.toLp 2 x`. -/
@[simp, grind =] theorem fluxSignature_apply (x : H × H) :
    fluxSignature 𝕜 H (WithLp.toLp 2 x) = WithLp.toLp 2 (x.1, -x.2) :=
  WithLp.ofLp_injective 2 <| Prod.ext (add_zero x.1) (zero_add (-x.2))

/-- First component of `fluxSignature 𝕜 H w`. -/
@[simp, grind =] theorem fst_fluxSignature_apply (w : WithLp 2 (H × H)) :
    (fluxSignature 𝕜 H w).fst = w.fst := add_zero w.fst

/-- Second component of `fluxSignature 𝕜 H w`. -/
@[simp, grind =] theorem snd_fluxSignature_apply (w : WithLp 2 (H × H)) :
    (fluxSignature 𝕜 H w).snd = -w.snd := zero_add (-w.snd)

/-- Top-left `(1, 1)` block entry of `fluxSignature`. -/
@[simp, grind =] theorem blockEntry11_fluxSignature :
    (fluxSignature 𝕜 H).blockEntry11 = .id 𝕜 H := blockEntry11_blockOp _ _ _ _

/-- Top-right `(1, 2)` block entry of `fluxSignature`. -/
@[simp, grind =] theorem blockEntry12_fluxSignature :
    (fluxSignature 𝕜 H).blockEntry12 = 0 := blockEntry12_blockOp _ _ _ _

/-- Bottom-left `(2, 1)` block entry of `fluxSignature`. -/
@[simp, grind =] theorem blockEntry21_fluxSignature :
    (fluxSignature 𝕜 H).blockEntry21 = 0 := blockEntry21_blockOp _ _ _ _

/-- Bottom-right `(2, 2)` block entry of `fluxSignature`. -/
@[simp, grind =] theorem blockEntry22_fluxSignature :
    (fluxSignature 𝕜 H).blockEntry22 = -.id 𝕜 H := blockEntry22_blockOp _ _ _ _

/-- On a complete Hilbert space, `fluxSignature` equals its own Hilbert adjoint. -/
@[simp] theorem adjoint_fluxSignature [CompleteSpace H] :
    (fluxSignature 𝕜 H).adjoint = fluxSignature 𝕜 H := by
  rw [fluxSignature_def, adjoint_blockOp, map_zero, map_neg, adjoint_id]

/-- On a complete Hilbert space, `fluxSignature` is self-adjoint. -/
theorem isSelfAdjoint_fluxSignature [CompleteSpace H] : IsSelfAdjoint (fluxSignature 𝕜 H) :=
  isSelfAdjoint_iff'.mpr (adjoint_fluxSignature 𝕜 H)

/-- `fluxSignature` is an involution under operator composition. -/
@[simp] theorem fluxSignature_comp_self :
    fluxSignature 𝕜 H ∘L fluxSignature 𝕜 H = .id 𝕜 (WithLp 2 (H × H)) := by
  rw [fluxSignature_def, blockOp_comp_blockOp]; simp

/-- `Re ⟨w, J_H w⟩ = ‖w.fst‖² - ‖w.snd‖²` expresses net longitudinal power flux. -/
theorem re_inner_fluxSignature_self (w : WithLp 2 (H × H)) :
    RCLike.re ⟪w, fluxSignature 𝕜 H w⟫_𝕜 = ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2 := by
  rw [WithLp.prod_inner_apply]
  change RCLike.re (⟪w.fst, (fluxSignature 𝕜 H w).fst⟫_𝕜 +
    ⟪w.snd, (fluxSignature 𝕜 H w).snd⟫_𝕜) = ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2
  rw [fst_fluxSignature_apply, snd_fluxSignature_apply, inner_neg_right, map_add, map_neg,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq, sub_eq_add_neg]

end FluxSignature

section FluxIsometric
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
/-- A bounded transfer operator `M` on `WithLp 2 (H × H)` is *flux-isometric* (`J_H`-isometric) if
`M† ∘L fluxSignature 𝕜 H ∘L M = fluxSignature 𝕜 H`. -/
def IsFluxIsometric (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) : Prop :=
  M.adjoint ∘L fluxSignature 𝕜 H ∘L M = fluxSignature 𝕜 H

/-- Equivalence characterization of `IsFluxIsometric`. -/
@[simp, grind =] theorem isFluxIsometric_iff (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    IsFluxIsometric M ↔ M.adjoint ∘L fluxSignature 𝕜 H ∘L M = fluxSignature 𝕜 H := Iff.rfl

/-- `.id 𝕜 (WithLp 2 (H × H))` is flux-isometric. -/
theorem isFluxIsometric_id : IsFluxIsometric (ContinuousLinearMap.id 𝕜 (WithLp 2 (H × H))) := by
  rw [isFluxIsometric_iff, adjoint_id, id_comp, comp_id]

/-- `1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)` is flux-isometric. -/
theorem isFluxIsometric_one : IsFluxIsometric (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :=
  isFluxIsometric_id

/-- Flux-isometric transfer operators are closed under composition. -/
theorem IsFluxIsometric.comp {M₁ M₂ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)}
    (h₁ : IsFluxIsometric M₁) (h₂ : IsFluxIsometric M₂) : IsFluxIsometric (M₂ ∘L M₁) := by
  rw [isFluxIsometric_iff] at h₁ h₂ ⊢
  have hassoc : (M₂ ∘L M₁).adjoint ∘L fluxSignature 𝕜 H ∘L (M₂ ∘L M₁) =
      M₁.adjoint ∘L (M₂.adjoint ∘L fluxSignature 𝕜 H ∘L M₂) ∘L M₁ := by
    rw [adjoint_comp]; ext x; simp
  rw [hassoc, h₂, h₁]

/-- On any nontrivial Hilbert space `H`, `0` is not flux-isometric. -/
theorem not_isFluxIsometric_zero [Nontrivial H] :
    ¬ IsFluxIsometric (0 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) := by
  rw [isFluxIsometric_iff, map_zero, zero_comp]
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (by simpa using congrArg WithLp.fst (DFunLike.congr_fun h.symm (WithLp.toLp 2 (v, 0))))

end FluxIsometric

section PotapovRedhefferTransform
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Potapov-Redheffer transfer-to-scattering transform `𝒮(M)` on `WithLp 2 (H × H)`,
`[[-M₂₂⁻¹ M₂₁, M₂₂⁻¹], [M₁₁ - M₁₂ M₂₂⁻¹ M₂₁, M₁₂ M₂₂⁻¹]]` via `Ring.inverse M.blockEntry22`. -/
@[expose] def transferToScattering (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp (-(Ring.inverse M.blockEntry22 ∘L M.blockEntry21)) (Ring.inverse M.blockEntry22)
    (M.blockEntry11 - M.blockEntry12 ∘L Ring.inverse M.blockEntry22 ∘L M.blockEntry21)
    (M.blockEntry12 ∘L Ring.inverse M.blockEntry22)

/-- Potapov-Redheffer scattering-to-transfer transform `ℳ(S)` on `WithLp 2 (H × H)`,
`[[S₂₁ - S₂₂ S₁₂⁻¹ S₁₁, S₂₂ S₁₂⁻¹], [-S₁₂⁻¹ S₁₁, S₁₂⁻¹]]` via `Ring.inverse S.blockEntry12`. -/
@[expose] def scatteringToTransfer (S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) :=
  blockOp (S.blockEntry21 - S.blockEntry22 ∘L Ring.inverse S.blockEntry12 ∘L S.blockEntry11)
    (S.blockEntry22 ∘L Ring.inverse S.blockEntry12)
    (-(Ring.inverse S.blockEntry12 ∘L S.blockEntry11)) (Ring.inverse S.blockEntry12)

/-- Definitional `2 × 2` block formula for `transferToScattering`. -/
theorem transferToScattering_def (M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    transferToScattering M =
      blockOp (-(Ring.inverse M.blockEntry22 ∘L M.blockEntry21)) (Ring.inverse M.blockEntry22)
        (M.blockEntry11 - M.blockEntry12 ∘L Ring.inverse M.blockEntry22 ∘L M.blockEntry21)
        (M.blockEntry12 ∘L Ring.inverse M.blockEntry22) := rfl

/-- Definitional `2 × 2` block formula for `scatteringToTransfer`. -/
theorem scatteringToTransfer_def (S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) :
    scatteringToTransfer S =
      blockOp (S.blockEntry21 - S.blockEntry22 ∘L Ring.inverse S.blockEntry12 ∘L S.blockEntry11)
        (S.blockEntry22 ∘L Ring.inverse S.blockEntry12)
        (-(Ring.inverse S.blockEntry12 ∘L S.blockEntry11)) (Ring.inverse S.blockEntry12) := rfl

section TransformEntries
variable (M S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H))
/-- Top-left `(1, 1)` block entry of `transferToScattering`. -/
@[simp, grind =] theorem blockEntry11_transferToScattering :
    (transferToScattering M).blockEntry11 = -(Ring.inverse M.blockEntry22 ∘L M.blockEntry21) :=
  blockEntry11_blockOp _ _ _ _

/-- Top-right `(1, 2)` block entry of `transferToScattering`. -/
@[simp, grind =] theorem blockEntry12_transferToScattering :
    (transferToScattering M).blockEntry12 = Ring.inverse M.blockEntry22 :=
  blockEntry12_blockOp _ _ _ _

/-- Bottom-left `(2, 1)` block entry of `transferToScattering`. -/
@[simp, grind =] theorem blockEntry21_transferToScattering : (transferToScattering M).blockEntry21 =
    M.blockEntry11 - M.blockEntry12 ∘L Ring.inverse M.blockEntry22 ∘L M.blockEntry21 :=
  blockEntry21_blockOp _ _ _ _

/-- Bottom-right `(2, 2)` block entry of `transferToScattering`. -/
@[simp, grind =] theorem blockEntry22_transferToScattering :
    (transferToScattering M).blockEntry22 = M.blockEntry12 ∘L Ring.inverse M.blockEntry22 :=
  blockEntry22_blockOp _ _ _ _

/-- Top-left `(1, 1)` block entry of `scatteringToTransfer`. -/
@[simp, grind =] theorem blockEntry11_scatteringToTransfer : (scatteringToTransfer S).blockEntry11 =
    S.blockEntry21 - S.blockEntry22 ∘L Ring.inverse S.blockEntry12 ∘L S.blockEntry11 :=
  blockEntry11_blockOp _ _ _ _

/-- Top-right `(1, 2)` block entry of `scatteringToTransfer`. -/
@[simp, grind =] theorem blockEntry12_scatteringToTransfer :
    (scatteringToTransfer S).blockEntry12 = S.blockEntry22 ∘L Ring.inverse S.blockEntry12 :=
  blockEntry12_blockOp _ _ _ _

/-- Bottom-left `(2, 1)` block entry of `scatteringToTransfer`. -/
@[simp, grind =] theorem blockEntry21_scatteringToTransfer :
    (scatteringToTransfer S).blockEntry21 = -(Ring.inverse S.blockEntry12 ∘L S.blockEntry11) :=
  blockEntry21_blockOp _ _ _ _

/-- Bottom-right `(2, 2)` block entry of `scatteringToTransfer`. -/
@[simp, grind =] theorem blockEntry22_scatteringToTransfer :
    (scatteringToTransfer S).blockEntry22 = Ring.inverse S.blockEntry12 :=
  blockEntry22_blockOp _ _ _ _
end TransformEntries

/-- `transferToScattering` maps `.id 𝕜 (WithLp 2 (H × H))` to `transparentScattering 𝕜 H`. -/
@[simp] theorem transferToScattering_id :
    transferToScattering (ContinuousLinearMap.id 𝕜 (WithLp 2 (H × H))) =
      transparentScattering 𝕜 H := by
  have hinv : Ring.inverse (ContinuousLinearMap.id 𝕜 H) = .id 𝕜 H := by
    rw [← one_def, Ring.inverse_one]
  rw [← blockOp_id, transferToScattering_def,
    ← blockOp_blockEntries (transparentScattering 𝕜 H), blockOp_eq_iff]
  simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
    blockEntry22_blockOp, blockEntry11_transparentScattering, blockEntry12_transparentScattering,
    blockEntry21_transparentScattering, blockEntry22_transparentScattering, hinv, comp_zero,
    zero_comp, neg_zero, sub_zero, and_self]

/-- Multiplicative-unit form `transferToScattering 1 = transparentScattering 𝕜 H`. -/
theorem transferToScattering_one :
    transferToScattering (1 : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) =
      transparentScattering 𝕜 H := transferToScattering_id

/-- If `M.blockEntry22` is invertible, then `(transferToScattering M).blockEntry12` is invertible.
-/
theorem isUnit_blockEntry12_transferToScattering
    {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) :
    IsUnit (transferToScattering M).blockEntry12 :=
  blockEntry12_transferToScattering M ▸ hM.ringInverse

private lemma potapov_inv_blocks (A B C D : H →L[𝕜] H) (hD : IsUnit D) :
    ((A - B ∘L Ring.inverse D ∘L C) -
        (B ∘L Ring.inverse D) ∘L D ∘L (-(Ring.inverse D ∘L C)) = A) ∧
      ((B ∘L Ring.inverse D) ∘L D = B) ∧ (-(D ∘L (-(Ring.inverse D ∘L C))) = C) := by
  have hL : Ring.inverse D ∘L D = 1 := Ring.inverse_mul_cancel _ hD
  have hR : D ∘L Ring.inverse D = 1 := Ring.mul_inverse_cancel _ hD
  refine ⟨?_, by rw [comp_assoc, hL, one_def, comp_id], ?_⟩
  · ext x; have hx := DFunLike.congr_fun hR (C x); simp only [comp_apply, one_apply_eq_self] at hx
    simp only [sub_apply, comp_apply, neg_apply, map_neg, hx]; abel
  · ext x
    simpa only [comp_apply, neg_apply, map_neg, neg_neg, one_apply_eq_self] using
      DFunLike.congr_fun hR (C x)

/-- Left inverse law `ℳ(𝒮(M)) = M` when `IsUnit M.blockEntry22`. -/
theorem scatteringToTransfer_transferToScattering
    {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) :
    scatteringToTransfer (transferToScattering M) = M := by
  obtain ⟨h1, h2, h3⟩ := potapov_inv_blocks M.blockEntry11 M.blockEntry12 M.blockEntry21
    M.blockEntry22 hM
  rw [scatteringToTransfer_def]; conv_rhs => rw [← blockOp_blockEntries M]
  rw [blockOp_eq_iff]
  simp only [blockEntry11_transferToScattering, blockEntry12_transferToScattering,
    blockEntry21_transferToScattering, blockEntry22_transferToScattering,
    Ring.inverse_inverse hM]
  exact ⟨h1, h2, h3, trivial⟩

/-- If `S.blockEntry12` is invertible, then `(scatteringToTransfer S).blockEntry22` is invertible.
-/
theorem isUnit_blockEntry22_scatteringToTransfer
    {S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hS : IsUnit S.blockEntry12) :
    IsUnit (scatteringToTransfer S).blockEntry22 :=
  blockEntry22_scatteringToTransfer S ▸ hS.ringInverse

/-- Right inverse law `𝒮(ℳ(S)) = S` when `IsUnit S.blockEntry12`. -/
theorem transferToScattering_scatteringToTransfer
    {S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hS : IsUnit S.blockEntry12) :
    transferToScattering (scatteringToTransfer S) = S := by
  obtain ⟨h1, h2, h3⟩ := potapov_inv_blocks S.blockEntry21 S.blockEntry22 S.blockEntry11
    S.blockEntry12 hS
  rw [transferToScattering_def]; conv_rhs => rw [← blockOp_blockEntries S]
  rw [blockOp_eq_iff]
  simp only [blockEntry11_scatteringToTransfer, blockEntry12_scatteringToTransfer,
    blockEntry21_scatteringToTransfer, blockEntry22_scatteringToTransfer,
    Ring.inverse_inverse hS]
  exact ⟨h3, trivial, h1, h2⟩

variable (𝕜 H) in
/-- Explicit Potapov-Redheffer bijection between transfer operators with `IsUnit M.blockEntry22`
and scattering operators with `IsUnit S.blockEntry12`. -/
@[expose] def transferScatteringEquiv :
    {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) // IsUnit M.blockEntry22} ≃
      {S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) // IsUnit S.blockEntry12} where
  toFun M := ⟨transferToScattering M.1, isUnit_blockEntry12_transferToScattering M.2⟩
  invFun S := ⟨scatteringToTransfer S.1, isUnit_blockEntry22_scatteringToTransfer S.2⟩
  left_inv M := Subtype.ext (scatteringToTransfer_transferToScattering M.2)
  right_inv S := Subtype.ext (transferToScattering_scatteringToTransfer S.2)

/-- Forward coercion of `transferScatteringEquiv` applies `transferToScattering`. -/
@[simp] theorem coe_transferScatteringEquiv_apply
    (M : {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) // IsUnit M.blockEntry22}) :
    (transferScatteringEquiv 𝕜 H M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) =
      transferToScattering M.1 := rfl

/-- Inverse coercion of `transferScatteringEquiv` applies `scatteringToTransfer`. -/
@[simp] theorem coe_transferScatteringEquiv_symm_apply
    (S : {S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H) // IsUnit S.blockEntry12}) :
    ((transferScatteringEquiv 𝕜 H).symm S : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)) =
      scatteringToTransfer S.1 := rfl

private lemma transferToScattering_apply_of_apply
    {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) (u₁ u₂ : H) :
    transferToScattering M (WithLp.toLp 2 (u₁, (M (WithLp.toLp 2 (u₁, u₂))).snd)) =
      WithLp.toLp 2 (u₂, (M (WithLp.toLp 2 (u₁, u₂))).fst) := by
  have hL : Ring.inverse M.blockEntry22 ∘L M.blockEntry22 = 1 := Ring.inverse_mul_cancel _ hM
  have hx := DFunLike.congr_fun hL u₂; simp only [comp_apply, one_apply_eq_self] at hx
  have hm : M (WithLp.toLp 2 (u₁, u₂)) =
      WithLp.toLp 2 (M.blockEntry11 u₁ + M.blockEntry12 u₂,
        M.blockEntry21 u₁ + M.blockEntry22 u₂) := by
    conv_lhs => rw [← blockOp_blockEntries M]
    exact rfl
  rw [hm, transferToScattering_def]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, neg_apply, comp_apply,
      map_add, hx]; abel)
    (by simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, sub_apply, comp_apply,
      map_add, hx]; abel)

private lemma apply_transferToScattering_fst
    {M : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) (u₁ v₂ : H) :
    let u₂ := (transferToScattering M (WithLp.toLp 2 (u₁, v₂))).fst
    M (WithLp.toLp 2 (u₁, u₂)) =
      WithLp.toLp 2 ((transferToScattering M (WithLp.toLp 2 (u₁, v₂))).snd, v₂) := by
  intro u₂
  have hR : M.blockEntry22 ∘L Ring.inverse M.blockEntry22 = 1 := Ring.mul_inverse_cancel _ hM
  have hu₂ : u₂ = -(Ring.inverse M.blockEntry22 (M.blockEntry21 u₁)) +
      Ring.inverse M.blockEntry22 v₂ := by
    change (transferToScattering M (WithLp.toLp 2 (u₁, v₂))).fst = _
    rw [transferToScattering_def]
    rfl
  conv_lhs => rw [← blockOp_blockEntries M]
  rw [transferToScattering_def]
  have hx₁ := DFunLike.congr_fun hR (M.blockEntry21 u₁)
  have hx₂ := DFunLike.congr_fun hR v₂; simp only [comp_apply, one_apply_eq_self] at hx₁ hx₂
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hu₂, map_add, map_neg,
      sub_apply, comp_apply]; abel)
    (by simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, hu₂, map_add, map_neg,
      hx₁, hx₂]; abel)

section CascadeHomomorphism
variable {M₁ M₂ : WithLp 2 (H × H) →L[𝕜] WithLp 2 (H × H)}

/-- Factorization `(M₂ ∘L M₁)₂₂ = (M₂)₂₂ (1 - 𝒮(M₂)₁₁ 𝒮(M₁)₂₂) (M₁)₂₂` of `(M₂ ∘L M₁)₂₂`. -/
theorem blockEntry22_comp_eq_transferToScattering
    (h₁ : IsUnit M₁.blockEntry22) (h₂ : IsUnit M₂.blockEntry22) :
    (M₂ ∘L M₁).blockEntry22 = M₂.blockEntry22 ∘L
      (1 - (transferToScattering M₂).blockEntry11 ∘L (transferToScattering M₁).blockEntry22) ∘L
      M₁.blockEntry22 := by
  have hL₁ : Ring.inverse M₁.blockEntry22 ∘L M₁.blockEntry22 = 1 := Ring.inverse_mul_cancel _ h₁
  have hR₂ : M₂.blockEntry22 ∘L Ring.inverse M₂.blockEntry22 = 1 := Ring.mul_inverse_cancel _ h₂
  have hcomp : (M₂ ∘L M₁).blockEntry22 =
      M₂.blockEntry21 ∘L M₁.blockEntry12 + M₂.blockEntry22 ∘L M₁.blockEntry22 := by
    conv_lhs => rw [← blockOp_blockEntries M₂, ← blockOp_blockEntries M₁,
      blockOp_comp_blockOp, blockEntry22_blockOp]
  rw [hcomp, blockEntry11_transferToScattering, blockEntry22_transferToScattering]; ext x
  have hx₁ := DFunLike.congr_fun hL₁ x
  have hx₂ := DFunLike.congr_fun hR₂ (M₂.blockEntry21 (M₁.blockEntry12 x))
  simp only [comp_apply, one_apply_eq_self] at hx₁ hx₂
  simp only [add_apply, comp_apply, sub_apply, one_apply_eq_self, neg_apply, map_sub, map_neg]
  rw [hx₁, hx₂]; abel

/-- `(M₂ ∘L M₁)₂₂` is invertible iff `1 - 𝒮(M₁)₂₂ ∘L 𝒮(M₂)₁₁` is invertible. -/
theorem isUnit_blockEntry22_comp_iff (h₁ : IsUnit M₁.blockEntry22) (h₂ : IsUnit M₂.blockEntry22) :
    IsUnit (M₂ ∘L M₁).blockEntry22 ↔ IsUnit
      (1 - (transferToScattering M₁).blockEntry22 ∘L (transferToScattering M₂).blockEntry11) := by
  rw [blockEntry22_comp_eq_transferToScattering h₁ h₂, ← mul_def, ← mul_def, h₂.mul_left_iff,
    h₁.mul_right_iff, isUnit_one_sub_comp_comm (transferToScattering M₂).blockEntry11
      (transferToScattering M₁).blockEntry22]

/-- Potapov-Redheffer cascade homomorphism `𝒮(M₂ ∘L M₁) = 𝒮(M₁) ⋆ 𝒮(M₂)` whenever `(M₁)₂₂`,
`(M₂)₂₂`, and `(M₂ ∘L M₁)₂₂` are invertible. -/
theorem transferToScattering_comp (h₁ : IsUnit M₁.blockEntry22) (h₂ : IsUnit M₂.blockEntry22)
    (h₁₂ : IsUnit (M₂ ∘L M₁).blockEntry22) :
    transferToScattering (M₂ ∘L M₁) =
      redhefferStar (transferToScattering M₁) (transferToScattering M₂) := by
  have hLoop := (isUnit_blockEntry22_comp_iff h₁ h₂).mp h₁₂; ext w
  set u₁p : H := w.fst; set u₃m : H := w.snd
  have hw : WithLp.toLp 2 (u₁p, u₃m) = w := rfl
  set out := transferToScattering (M₂ ∘L M₁) (WithLp.toLp 2 (u₁p, u₃m))
  have hComp : (M₂ ∘L M₁) (WithLp.toLp 2 (u₁p, out.fst)) = WithLp.toLp 2 (out.snd, u₃m) :=
    apply_transferToScattering_fst h₁₂ u₁p u₃m
  set mid := M₁ (WithLp.toLp 2 (u₁p, out.fst))
  have hM₂ : M₂ (WithLp.toLp 2 (mid.fst, mid.snd)) = WithLp.toLp 2 (out.snd, u₃m) := hComp
  have hS₁ := transferToScattering_apply_of_apply h₁ u₁p out.fst
  have hS₂ : transferToScattering M₂ (WithLp.toLp 2 (mid.fst, u₃m)) =
      WithLp.toLp 2 (mid.snd, out.snd) := by
    have h2 := transferToScattering_apply_of_apply h₂ mid.fst mid.snd; rwa [hM₂] at h2
  have hout : WithLp.toLp 2 (out.fst, out.snd) = out := rfl
  rw [← hw, redhefferStar_apply_of_coupled hLoop hS₁ hS₂, hout]

end CascadeHomomorphism
end PotapovRedhefferTransform

section FluxDualityComplex
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Quadratic-flux characterization over `ℂ`: `IsFluxIsometric M` iff `M` preserves
`‖w.fst‖² - ‖w.snd‖²` for every `w : WithLp 2 (H × H)`. -/
theorem isFluxIsometric_iff_norm_sq (M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    IsFluxIsometric M ↔
      ∀ w : WithLp 2 (H × H), ‖(M w).fst‖ ^ 2 - ‖(M w).snd‖ ^ 2 = ‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2 := by
  have hquad (w : WithLp 2 (H × H)) :
      ⟪(M.adjoint ∘L fluxSignature ℂ H ∘L M - fluxSignature ℂ H) w, w⟫_ℂ =
        (((‖(M w).fst‖ ^ 2 - ‖(M w).snd‖ ^ 2) - (‖w.fst‖ ^ 2 - ‖w.snd‖ ^ 2) : ℝ) : ℂ) := by
    rw [sub_apply, inner_sub_left, comp_apply, adjoint_inner_left, comp_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change (⟪(fluxSignature ℂ H (M w)).fst, (M w).fst⟫_ℂ +
        ⟪(fluxSignature ℂ H (M w)).snd, (M w).snd⟫_ℂ) -
      (⟪(fluxSignature ℂ H w).fst, w.fst⟫_ℂ + ⟪(fluxSignature ℂ H w).snd, w.snd⟫_ℂ) = _
    rw [fst_fluxSignature_apply, snd_fluxSignature_apply, fst_fluxSignature_apply,
      snd_fluxSignature_apply]
    rw [inner_neg_left, inner_neg_left, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, Complex.ofReal_pow]; ring
  refine ⟨fun hM w ↦ ?_, fun hforall ↦ ?_⟩
  · have hw := hquad w
    rw [(isFluxIsometric_iff M).mp hM, sub_self, zero_apply, inner_zero_left] at hw
    linarith [Complex.ofReal_eq_zero.mp hw.symm]
  · rw [isFluxIsometric_iff, ← sub_eq_zero]
    refine coe_inj.mp (inner_map_self_eq_zero _ |>.mp fun w ↦ ?_)
    change ⟪(M.adjoint ∘L fluxSignature ℂ H ∘L M - fluxSignature ℂ H) w, w⟫_ℂ = 0
    rw [hquad w, hforall w, sub_self, Complex.ofReal_zero]

/-- Flux-isometry correspondence over `ℂ`: when `IsUnit M.blockEntry22`, `IsFluxIsometric M` iff
`Isometry (transferToScattering M)`. -/
theorem isFluxIsometric_iff_isometry_transferToScattering
    {M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) :
    IsFluxIsometric M ↔ Isometry (transferToScattering M) := by
  rw [isFluxIsometric_iff_norm_sq, AddMonoidHomClass.isometry_iff_norm]
  refine ⟨fun hflux w ↦ ?_, fun hiso w ↦ ?_⟩
  · set u₂ : H := (transferToScattering M (WithLp.toLp 2 (w.fst, w.snd))).fst
    set v₁ : H := (transferToScattering M (WithLp.toLp 2 (w.fst, w.snd))).snd
    have hf := hflux (WithLp.toLp 2 (w.fst, u₂))
    rw [apply_transferToScattering_fst hM w.fst w.snd] at hf
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hf
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖u₂‖ ^ 2 + ‖v₁‖ ^ 2 = ‖w.fst‖ ^ 2 + ‖w.snd‖ ^ 2; linarith
  · have hs : transferToScattering M (WithLp.toLp 2 (w.fst, (M w).snd)) =
        WithLp.toLp 2 (w.snd, (M w).fst) := transferToScattering_apply_of_apply hM w.fst w.snd
    have hnorm := congrArg (· ^ 2) (hiso (WithLp.toLp 2 (w.fst, (M w).snd)))
    rw [hs, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hnorm
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hnorm; linarith

/-- Operator-algebraic flux-isometry duality: for `M` over `ℂ` with `IsUnit M.blockEntry22`,
`IsFluxIsometric M ↔ (transferToScattering M)† ∘L transferToScattering M = 1`. -/
theorem isFluxIsometric_iff_adjoint_comp_transferToScattering
    {M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hM : IsUnit M.blockEntry22) :
    IsFluxIsometric M ↔
      (transferToScattering M).adjoint ∘L transferToScattering M = 1 := by
  rw [isFluxIsometric_iff_isometry_transferToScattering hM, isometry_iff_adjoint_comp_self]
end FluxDualityComplex
end PaperLib.ContinuousLinearMap

open _root_.EuclideanSpace

namespace PaperLib.EuclideanSpace

section DemocraticOnesRaw
variable (ι : Type*)
/-- Democratic all-ones vector `1_ι = (1)_{j ∈ ι}` in `EuclideanSpace ℂ ι`. -/
@[expose] def democraticOnes : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℂ))

/-- Definitional coordinate representation of `democraticOnes`. -/
theorem democraticOnes_def : democraticOnes ι = WithLp.toLp 2 (fun _ : ι ↦ (1 : ℂ)) := rfl

/-- Coordinate evaluation `democraticOnes ι j = 1`. -/
@[simp, grind =] theorem democraticOnes_apply (j : ι) : democraticOnes ι j = 1 := rfl

variable {ι} in
/-- On a nonempty lead set `ι`, `democraticOnes ι` is nonzero. -/
theorem democraticOnes_ne_zero [Nonempty ι] : democraticOnes ι ≠ 0 := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  intro h
  have hj := congrArg (fun x : EuclideanSpace ℂ ι ↦ x j) h
  simp only [democraticOnes_apply, PiLp.zero_apply, one_ne_zero] at hj
end DemocraticOnesRaw

section StarJunction
variable {ι : Type*} [Fintype ι]
/-- Squared `L²` norm `‖democraticOnes ι‖ ^ 2 = Fintype.card ι`. -/
@[simp, grind =] theorem norm_sq_democraticOnes :
    ‖democraticOnes ι‖ ^ 2 = (Fintype.card ι : ℝ) := by simp [EuclideanSpace.norm_sq_eq]

/-- Inner product `⟨1_ι, 1_ι⟩ = |ι|` of `democraticOnes ι` with itself. -/
@[grind =] theorem inner_democraticOnes_self :
    ⟪democraticOnes ι, democraticOnes ι⟫_ℂ = (Fintype.card ι : ℂ) := by rw [PiLp.inner_apply]; simp

/-- The `L²` norm of `democraticOnes ι` is `√(Fintype.card ι)`. -/
theorem norm_democraticOnes : ‖democraticOnes ι‖ = Real.sqrt (Fintype.card ι : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_democraticOnes]

/-- Inner product `⟪democraticOnes ι, EuclideanSpace.single l c⟫_ℂ = c`. -/
@[simp] theorem inner_democraticOnes_single [DecidableEq ι] (l : ι) (c : ℂ) :
    ⟪democraticOnes ι, EuclideanSpace.single l c⟫_ℂ = c := by
  rw [EuclideanSpace.inner_single_right, democraticOnes_apply, map_one, mul_one]

variable (ι) in
/-- Multi-lead Kirchhoff-Robin (`δ`-coupling) star-junction scattering operator on
`EuclideanSpace ℂ ι` at wavenumber `k : ℝ` and boundary coupling `α : ℂ`, acting by
`x ↦ -x + (2 k / (|ι| k + i α)) ⟨1_ι, x⟩ 1_ι`. -/
@[expose] def starJunctionScattering (k : ℝ) (α : ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) +
    ((2 * (k : ℂ)) / ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) •
      InnerProductSpace.rankOne ℂ (democraticOnes ι) (democraticOnes ι)

/-- Definitional rank-one perturbation formula for `starJunctionScattering`. -/
theorem starJunctionScattering_def (k : ℝ) (α : ℂ) :
    starJunctionScattering ι k α =
      -ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) +
        ((2 * (k : ℂ)) / ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) •
          InnerProductSpace.rankOne ℂ (democraticOnes ι) (democraticOnes ι) := rfl

/-- Pointwise action of `starJunctionScattering` on `x : EuclideanSpace ℂ ι`. -/
@[simp, grind =] theorem starJunctionScattering_apply (k : ℝ) (α : ℂ) (x : EuclideanSpace ℂ ι) :
    starJunctionScattering ι k α x =
      -x + ((2 * (k : ℂ)) / ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) •
        ⟪democraticOnes ι, x⟫_ℂ • democraticOnes ι := by
  rw [starJunctionScattering_def]
  simp only [add_apply, neg_apply, ContinuousLinearMap.id_apply, smul_apply,
    InnerProductSpace.rankOne_apply]

/-- Real part `Re(|ι| k + i α) = |ι| k - Im α` of the Kirchhoff-Robin denominator. -/
theorem re_starJunctionDenom (k : ℝ) (α : ℂ) :
    ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α).re = (Fintype.card ι : ℝ) * k - α.im := by
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- The Kirchhoff-Robin denominator `|ι| k + i α` is nonzero whenever `Im α < |ι| k`. -/
theorem starJunctionDenom_ne_zero {k : ℝ} {α : ℂ} (h : α.im < (Fintype.card ι : ℝ) * k) :
    (Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α ≠ 0 := by
  intro h0; have hre := congrArg Complex.re h0
  rw [re_starJunctionDenom, Complex.zero_re] at hre; linarith

/-- On a nonempty finite lead set with `0 < k`, `Im α ≤ 0` implies `|ι| k + i α ≠ 0`. -/
theorem starJunctionDenom_ne_zero_of_im_nonpos [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {α : ℂ} (hα : α.im ≤ 0) : (Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α ≠ 0 :=
  starJunctionDenom_ne_zero (hα.trans_lt (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hk))

/-- Symmetric-mode eigenvalue equation `S_{star}(k, α) 1_ι = ((|ι| k - i α) / (|ι| k + i α)) 1_ι`
whenever `|ι| k + i α ≠ 0`. -/
theorem starJunctionScattering_democraticOnes {k : ℝ} {α : ℂ}
    (h : (Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α ≠ 0) :
    starJunctionScattering ι k α (democraticOnes ι) =
      (((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) • democraticOnes ι := by
  rw [starJunctionScattering_apply, inner_democraticOnes_self, smul_smul]
  have hcoef : -(1 : ℂ) +
      (2 * (k : ℂ) / ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) * (Fintype.card ι : ℂ) =
      ((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α) :=
    ((div_eq_iff h).mpr (by
      rw [add_mul, div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ h]; ring)).symm
  rw [← neg_one_smul ℂ (democraticOnes ι), ← add_smul, hcoef]

/-- Orthogonal-complement action: `S_{star}(k, α) w = -w` whenever `⟨1_ι, w⟩ = 0`. -/
theorem starJunctionScattering_apply_of_inner_eq_zero (k : ℝ) (α : ℂ)
    {w : EuclideanSpace ℂ ι} (hw : ⟪democraticOnes ι, w⟫_ℂ = 0) :
    starJunctionScattering ι k α w = -w := by
  rw [starJunctionScattering_apply, hw, zero_smul, smul_zero, add_zero]

/-- Hilbert adjoint `(S_{star}(k, α))† = S_{star}(k, -conj α)`. -/
@[simp] theorem adjoint_starJunctionScattering (k : ℝ) (α : ℂ) :
    (starJunctionScattering ι k α).adjoint = starJunctionScattering ι k (-star α) := by
  have hr : star (InnerProductSpace.rankOne ℂ (democraticOnes ι) (democraticOnes ι)) =
      InnerProductSpace.rankOne ℂ (democraticOnes ι) (democraticOnes ι) :=
    (ContinuousLinearMap.isPositive_iff' _).mp (InnerProductSpace.isPositive_rankOne_self _) |>.1
  rw [← ContinuousLinearMap.star_eq_adjoint, starJunctionScattering_def, starJunctionScattering_def,
    star_add, star_neg, ← ContinuousLinearMap.one_def, star_one, star_smul, hr]
  congr 2; rw [star_div₀, star_mul', star_add, star_mul', star_mul']
  simp only [Complex.star_def, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.conj_I]; ring

private lemma normSq_add_I_mul (r : ℝ) (α : ℂ) :
    Complex.normSq ((r : ℂ) + Complex.I * α) = (r - α.im) ^ 2 + α.re ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma norm_sq_starJunctionEigenvalue (M k : ℝ) (α : ℂ) :
    ‖((M : ℂ) * (k : ℂ) + Complex.I * α)‖ ^ 2 -
      ‖((M : ℂ) * (k : ℂ) - Complex.I * α)‖ ^ 2 = -(4 * M * k * α.im) := by
  have h1 := normSq_add_I_mul (M * k) α
  have h2 := normSq_add_I_mul (M * k) (-α)
  simp only [Complex.ofReal_mul, mul_neg, ← sub_eq_add_neg, Complex.neg_re, Complex.neg_im] at h1 h2
  rw [Complex.sq_norm, Complex.sq_norm, h1, h2]; ring

private lemma norm_sq_starJunctionScattering_apply [Nonempty ι] {k : ℝ} {α : ℂ}
    (h : (Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α ≠ 0) (x : EuclideanSpace ℂ ι) :
    let c : ℂ := ⟪democraticOnes ι, x⟫_ℂ / (Fintype.card ι : ℂ)
    let w : EuclideanSpace ℂ ι := x - c • democraticOnes ι
    ‖x‖ ^ 2 = ‖c‖ ^ 2 * (Fintype.card ι : ℝ) + ‖w‖ ^ 2 ∧
      ‖starJunctionScattering ι k α x‖ ^ 2 =
        ‖(((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
          ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α))‖ ^ 2 *
          (‖c‖ ^ 2 * (Fintype.card ι : ℝ)) + ‖w‖ ^ 2 := by
  intro c w
  have hM0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw_orth : ⟪democraticOnes ι, w⟫_ℂ = 0 := by
    simp only [w, c, inner_sub_right, inner_smul_right, inner_democraticOnes_self,
      div_mul_cancel₀ _ hM0, sub_self]
  have hx_decomp : x = c • democraticOnes ι + w := by simp [w]
  have hnorm_x : ‖x‖ ^ 2 = ‖c‖ ^ 2 * (Fintype.card ι : ℝ) + ‖w‖ ^ 2 := by
    conv_lhs => rw [hx_decomp]
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, hw_orth, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul, mul_pow, norm_sq_democraticOnes]
  have hSx : starJunctionScattering ι k α x =
      ((((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)) * c) • democraticOnes ι + (-w) := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, map_smul, starJunctionScattering_democraticOnes h,
      starJunctionScattering_apply_of_inner_eq_zero k α hw_orth, smul_smul, mul_comm c]
  refine ⟨hnorm_x, ?_⟩
  rw [hSx, norm_add_sq (𝕜 := ℂ), inner_neg_right, inner_smul_left, hw_orth, mul_zero, neg_zero,
    map_zero, mul_zero, add_zero, norm_smul, norm_mul, mul_pow, mul_pow, norm_sq_democraticOnes,
    norm_neg, mul_assoc]

private lemma starJunctionScattering_comp_neg (k : ℝ) (α : ℂ)
    (h1 : (Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α ≠ 0)
    (h2 : (Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α ≠ 0) :
    starJunctionScattering ι k (-α) ∘L starJunctionScattering ι k α = 1 := by
  set M : ℂ := (Fintype.card ι : ℂ)
  set c₁ : ℂ := (2 * (k : ℂ)) / (M * (k : ℂ) + Complex.I * α)
  set c₂ : ℂ := (2 * (k : ℂ)) / (M * (k : ℂ) - Complex.I * α)
  have hc1 : c₁ * (M * (k : ℂ) + Complex.I * α) = 2 * (k : ℂ) := div_mul_cancel₀ _ h1
  have hc2 : c₂ * (M * (k : ℂ) - Complex.I * α) = 2 * (k : ℂ) := div_mul_cancel₀ _ h2
  have hrel : -c₁ + (-c₂ + c₂ * (c₁ * M)) = 0 := (mul_eq_zero.mp (by
    linear_combination -(M * (k : ℂ) - Complex.I * α) * hc1 - (M * (k : ℂ) + Complex.I * α) * hc2 +
      M * c₁ * (M * (k : ℂ) + Complex.I * α) * hc2 + 2 * (k : ℂ) * M * hc1)).resolve_right
      (mul_ne_zero h1 h2)
  ext x i
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, starJunctionScattering_apply,
    starJunctionScattering_apply, show M * (k : ℂ) + Complex.I * (-α) =
      M * (k : ℂ) - Complex.I * α by ring]
  simp only [inner_add_right, inner_neg_right, inner_smul_right, inner_democraticOnes_self,
    PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, democraticOnes_apply, smul_eq_mul, mul_one]
  linear_combination ⟪democraticOnes ι, x⟫_ℂ * hrel

private lemma norm_sq_cayley_ratio_iff [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {α : ℂ} (hα : α.im < (Fintype.card ι : ℝ) * k) :
    (‖((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)‖ ^ 2 ≤ 1 ↔ α.im ≤ 0) ∧
      (‖((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
          ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)‖ ^ 2 = 1 ↔ α.im = 0) := by
  have hden_pos : 0 < ‖(Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α‖ :=
    norm_pos_iff.mpr (starJunctionDenom_ne_zero hα)
  have hMk_pos : 0 < 4 * (Fintype.card ι : ℝ) * k :=
    mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)) hk
  have hdiff := norm_sq_starJunctionEigenvalue (Fintype.card ι : ℝ) k α; push_cast at hdiff
  rw [norm_div, div_pow, div_le_one (sq_pos_of_pos hden_pos),
    div_eq_one_iff_eq (sq_pos_of_pos hden_pos).ne']
  exact ⟨⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩⟩

/-- Sharp passivity criterion for Kirchhoff-Robin star junctions: on a nonempty finite lead set
with `0 < k` and `Im α < |ι| k`, `‖starJunctionScattering ι k α‖ ≤ 1 ↔ α.im ≤ 0`. -/
theorem opNorm_starJunctionScattering_le_one_iff [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {α : ℂ} (hα : α.im < (Fintype.card ι : ℝ) * k) :
    ‖starJunctionScattering ι k α‖ ≤ 1 ↔ α.im ≤ 0 := by
  have hden := starJunctionDenom_ne_zero hα; rw [← (norm_sq_cayley_ratio_iff hk hα).1]
  refine ⟨fun hle ↦ ?_, fun hlam_sq ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  · have h1 : ‖starJunctionScattering ι k α (democraticOnes ι)‖ ≤ ‖democraticOnes ι‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg _))
    rw [starJunctionScattering_democraticOnes hden, norm_smul] at h1
    have hlam : ‖((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)‖ ≤ 1 :=
      le_of_mul_le_mul_right (by simpa using h1) (norm_pos_iff.mpr democraticOnes_ne_zero)
    exact (pow_le_pow_left₀ (norm_nonneg _) hlam 2).trans_eq (one_pow 2)
  · rw [one_mul]; obtain ⟨hnx, hnSx⟩ := norm_sq_starJunctionScattering_apply hden x
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hnSx, hnx]; exact add_le_add_left (mul_le_of_le_one_left (by positivity) hlam_sq) _

/-- Sharp unitarity criterion for Kirchhoff-Robin star junctions: on a nonempty finite lead set with
`0 < k` and `Im α < |ι| k`, `starJunctionScattering ι k α` is unitary iff `α.im = 0`. -/
theorem starJunctionScattering_mem_unitary_iff [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {α : ℂ} (hα : α.im < (Fintype.card ι : ℝ) * k) :
    starJunctionScattering ι k α ∈ unitary _ ↔ α.im = 0 := by
  have hden := starJunctionDenom_ne_zero hα
  refine ⟨fun hu ↦ ?_, fun him ↦ ?_⟩
  · have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr (Unitary.mem_iff.mp hu).1
      (democraticOnes ι)
    rw [starJunctionScattering_democraticOnes hden, norm_smul] at h1
    have hlam : ‖((Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α) /
        ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * α)‖ = 1 :=
      mul_right_cancel₀ (norm_ne_zero_iff.mpr democraticOnes_ne_zero) (by simpa using h1)
    exact (norm_sq_cayley_ratio_iff hk hα).2.mp (by rw [hlam, one_pow])
  · have hstar : -star α = -α := by apply Complex.ext <;> simp [him]
    have hneg_im : (-α).im < (Fintype.card ι : ℝ) * k := by
      rw [Complex.neg_im, him, neg_zero]
      exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hk
    have hden_neg : (Fintype.card ι : ℂ) * (k : ℂ) - Complex.I * α ≠ 0 := by
      simpa only [mul_neg, sub_eq_add_neg] using starJunctionDenom_ne_zero hneg_im
    rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, adjoint_starJunctionScattering,
      hstar, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact ⟨starJunctionScattering_comp_neg k α hden hden_neg, by
      simpa only [neg_neg] using starJunctionScattering_comp_neg k (-α)
        (by simpa only [mul_neg, sub_eq_add_neg] using hden_neg)
        (by simpa only [mul_neg, sub_neg_eq_add] using hden)⟩

section KirchhoffFreeJunction
variable [DecidableEq ι] {k : ℝ}
/-- Matrix entries `⟨e_j, S_{star}(k, 0) e_l⟩ = -δ_{j l} + 2 / |ι|` of the Kirchhoff free junction
(`α = 0`) at `0 < k`. -/
theorem inner_single_starJunctionScattering_zero (hk : 0 < k) (j l : ι) :
    ⟪EuclideanSpace.single j (1 : ℂ),
        starJunctionScattering ι k 0 (EuclideanSpace.single l (1 : ℂ))⟫_ℂ =
      -(if j = l then (1 : ℂ) else 0) + 2 / (Fintype.card ι : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [starJunctionScattering_apply, inner_democraticOnes_single, one_smul,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, democraticOnes_apply, smul_eq_mul,
    mul_one, mul_zero, add_zero]
  have hsingle : (EuclideanSpace.single l (1 : ℂ)) j = if j = l then (1 : ℂ) else 0 := by
    by_cases hjl : j = l <;> simp [hjl]
  rw [hsingle]; congr 1; rw [mul_div_mul_right _ _ hk0]

/-- Two-lead Kirchhoff transparency: when `Fintype.card ι = 2`, diagonal reflection vanishes. -/
theorem inner_single_starJunctionScattering_zero_of_card_two (hcard : Fintype.card ι = 2)
    (hk : 0 < k) (j : ι) :
    ⟪EuclideanSpace.single j (1 : ℂ),
        starJunctionScattering ι k 0 (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = 0 := by
  rw [inner_single_starJunctionScattering_zero hk j j, hcard]; norm_num

/-- Diagonal reflection probability `|⟨e_j, S_{star}(k, 0) e_j⟩|² = ((|ι| - 2) / |ι|)²` at `α = 0`.
-/
theorem norm_sq_inner_single_starJunctionScattering_zero [Nonempty ι] (hk : 0 < k) (j : ι) :
    ‖⟪EuclideanSpace.single j (1 : ℂ),
        starJunctionScattering ι k 0 (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ ^ 2 =
      (((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ)) ^ 2 := by
  have hM0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval : -(1 : ℂ) + 2 / (Fintype.card ι : ℂ) =
      ((-(((Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ)) : ℝ) : ℂ) := by
    push_cast; field_simp [hM0]; ring
  rw [inner_single_starJunctionScattering_zero hk j j]
  simp only [↓reduceIte, hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]

/-- Topological multi-lead reflection: for `3 ≤ Fintype.card ι` and `0 < k`, every lead at `α = 0`
has strictly positive reflection probability. -/
theorem starJunctionScattering_zero_refl_prob_pos (hcard : 3 ≤ Fintype.card ι) (hk : 0 < k)
    (j : ι) :
    0 < ‖⟪EuclideanSpace.single j (1 : ℂ),
        starJunctionScattering ι k 0 (EuclideanSpace.single j (1 : ℂ))⟫_ℂ‖ ^ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [norm_sq_inner_single_starJunctionScattering_zero hk j]
  have hM : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  exact sq_pos_of_pos (div_pos (by linarith) (by linarith))
end KirchhoffFreeJunction

/-- Exact operator-norm distance `‖S_{star}(k, α) - (-1)‖ = 2 |ι| |k| / √((|ι| k)² + α²)` from the
Dirichlet decoupled limit `-1` for real coupling `α : ℝ`. -/
theorem opNorm_starJunctionScattering_sub_neg_one (k α : ℝ) :
    ‖starJunctionScattering ι k (α : ℂ) - (-1)‖ =
      2 * (Fintype.card ι : ℝ) * |k| / Real.sqrt (((Fintype.card ι : ℝ) * k) ^ 2 + α ^ 2) := by
  have hsub : starJunctionScattering ι k (α : ℂ) - (-1) =
      ((2 * (k : ℂ)) / ((Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * (α : ℂ))) •
        InnerProductSpace.rankOne ℂ (democraticOnes ι) (democraticOnes ι) := by
    rw [starJunctionScattering_def]; ext x; simp
  have hnorm_den : ‖(Fintype.card ι : ℂ) * (k : ℂ) + Complex.I * (α : ℂ)‖ =
      Real.sqrt (((Fintype.card ι : ℝ) * k) ^ 2 + α ^ 2) := by
    have h := normSq_add_I_mul ((Fintype.card ι : ℝ) * k) (α : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at h
    rw [Complex.norm_def, h]
  rw [hsub, norm_smul, InnerProductSpace.norm_rankOne, norm_div, norm_mul, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, hnorm_den, ← sq, norm_sq_democraticOnes]; ring

/-- Exact operator-norm distance `‖S_{star}(k, α) - (-1)‖ = 2 |ι| k / √((|ι| k)² + α²)` for `0 < k`
and real coupling `α : ℝ`. -/
theorem opNorm_starJunctionScattering_sub_neg_one_of_pos {k : ℝ} (hk : 0 < k) (α : ℝ) :
    ‖starJunctionScattering ι k (α : ℂ) - (-1)‖ =
      2 * (Fintype.card ι : ℝ) * k / Real.sqrt (((Fintype.card ι : ℝ) * k) ^ 2 + α ^ 2) := by
  rw [opNorm_starJunctionScattering_sub_neg_one k α, abs_of_pos hk]

/-- Strong Dirichlet decoupling limit along `|α| → +∞` (`Filter.comap abs Filter.atTop`): as the
real Robin coupling diverges in magnitude, `‖S_{star}(k, α) - (-1)‖ → 0`. -/
theorem tendsto_opNorm_starJunctionScattering_cocompact (k : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ ‖starJunctionScattering ι k (α : ℂ) - (-1)‖)
      (Filter.comap abs Filter.atTop) (nhds 0) := by
  have hcomp : Filter.Tendsto (fun α : ℝ ↦ (2 * (Fintype.card ι : ℝ) * |k|) / |α|)
      (Filter.comap abs Filter.atTop) (nhds 0) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).comp Filter.tendsto_comap
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hcomp
  filter_upwards [Filter.preimage_mem_comap (Filter.mem_atTop (1 : ℝ))] with α (hα : 1 ≤ |α|)
  rw [opNorm_starJunctionScattering_sub_neg_one]
  have hle_sqrt : |α| ≤ Real.sqrt (((Fintype.card ι : ℝ) * k) ^ 2 + α ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hle_sqrt

/-- Strong Dirichlet decoupling limit as `α → +∞`: `‖S_{star}(k, α) - (-1)‖ → 0`. -/
theorem tendsto_opNorm_starJunctionScattering_atTop (k : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ ‖starJunctionScattering ι k (α : ℂ) - (-1)‖)
      Filter.atTop (nhds 0) :=
  (tendsto_opNorm_starJunctionScattering_cocompact k).mono_left
    Filter.tendsto_abs_atTop_atTop.le_comap

/-- Strong Dirichlet decoupling limit as `α → -∞`: `‖S_{star}(k, α) - (-1)‖ → 0`. -/
theorem tendsto_opNorm_starJunctionScattering_atBot (k : ℝ) :
    Filter.Tendsto (fun α : ℝ ↦ ‖starJunctionScattering ι k (α : ℂ) - (-1)‖)
      Filter.atBot (nhds 0) :=
  (tendsto_opNorm_starJunctionScattering_cocompact k).mono_left
    Filter.tendsto_abs_atBot_atTop.le_comap

end StarJunction
end PaperLib.EuclideanSpace
