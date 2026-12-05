module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Slice
public import PaperLib.Analysis.LocallyCompactQuantumGroups.MultiplicativeUnitary.Basic

/-!
# Spatial Comultiplications, Coassociativity, and Canonical Separation Witnesses

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module develops the right- and left-leg
spatial comultiplications $\Delta_W(x) = W^*\,(\mathrm{id}_H \mathbin{\widehat{\otimes}} x)\,W$
and $\widehat{\Delta}_W(y) = W\,(y \mathbin{\widehat{\otimes}} \mathrm{id}_H)\,W^*$, their
bundled unital `⋆`-algebra homomorphisms, operator-norm isometry, threefold spatial amplifications,
generator coproduct formulas on normal vector-functional slices, and unconditional coassociativity
for multiplicative unitaries. It also provides canonical examples (idempotent tensor solutions and
the non-identity controlled-NOT multiplicative unitary on `EuclideanSpace 𝕜 (Fin 2)`) and the
non-pentagon separation theorem for the tensor flip on spaces of dimension at least two.

## Main declarations

* `HilbertTensor.rightSpatialComul`, `HilbertTensor.leftSpatialComul`,
  `HilbertTensor.rightSpatialComulStarAlgHom`, `HilbertTensor.leftSpatialComulStarAlgHom`,
  `HilbertTensor.norm_rightSpatialComul`, `HilbertTensor.norm_leftSpatialComul`: spatial
  comultiplications, dual-flip intertwining, isometricity, and bundled unital `⋆`-algebra
  homomorphisms.
* `HilbertTensor.ampIdRightSpatialComul`, `HilbertTensor.ampLeftRightSpatialComul`,
  `HilbertTensor.ampIdLeftSpatialComul`, `HilbertTensor.ampLeftLeftSpatialComul`,
  `HilbertTensor.ampIdRightSpatialComul_mapL`, `HilbertTensor.ampLeftRightSpatialComul_mapL`,
  `HilbertTensor.ampIdLeftSpatialComul_mapL`, `HilbertTensor.ampLeftLeftSpatialComul_mapL`:
  threefold spatial amplifications and their factorizable evaluations.
* `HilbertTensor.rightSpatialComul_rightSlice`, `HilbertTensor.leftSpatialComul_leftSlice`,
  `HilbertTensor.ampIdRightSpatialComul_rightSpatialComul`,
  `HilbertTensor.ampIdLeftSpatialComul_leftSpatialComul`: generator coproduct identities and
  unconditional coassociativity of $\Delta_W$ and $\widehat{\Delta}_W$.
* `IsIdempotentElem.isPentagon_mapL_id`, `IsIdempotentElem.isPentagon_id_mapL`,
  `HilbertTensor.cnotCLM`, `HilbertTensor.cnotIsometry`, `HilbertTensor.cnotCLM_ne_one`,
  `HilbertTensor.isMultiplicativeUnitary_cnotCLM`,
  `HilbertTensor.not_isPentagon_commIsometry_of_linearIndependent`,
  `HilbertTensor.not_isPentagon_commIsometry_euclideanSpace_fin_two`,
  `HilbertTensor.exists_multiplicativeUnitary_and_not_pentagon_euclideanSpace_fin_two`: canonical
  idempotent and controlled-NOT pentagon witnesses together with non-pentagon separation for the
  tensor flip.
-/

public section

namespace HilbertTensor

/-! ### Spatial comultiplications, amplifications, generator coproducts, and coassociativity -/

section SpatialComultiplications
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- Right-leg spatial comultiplication
$\Delta_W(x) = W^*\,(\mathrm{id}_H \mathbin{\widehat{\otimes}} x)\,W$. -/
noncomputable def rightSpatialComul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (x : H →L[𝕜] H) : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H :=
  W.adjoint ∘L mapL (.id 𝕜 H) x ∘L W

/-- Definitional unfolding of `HilbertTensor.rightSpatialComul`. -/
theorem rightSpatialComul_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (x : H →L[𝕜] H) :
    rightSpatialComul W x = W.adjoint ∘L mapL (.id 𝕜 H) x ∘L W := by rfl

/-- Left-leg dual spatial comultiplication $\widehat{\Delta}_W(y) =
W\,(y \mathbin{\widehat{\otimes}} \mathrm{id}_H)\,W^*$. -/
noncomputable def leftSpatialComul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (y : H →L[𝕜] H) : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H :=
  W ∘L mapL y (.id 𝕜 H) ∘L W.adjoint

/-- Definitional unfolding of `HilbertTensor.leftSpatialComul`. -/
theorem leftSpatialComul_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (y : H →L[𝕜] H) :
    leftSpatialComul W y = W ∘L mapL y (.id 𝕜 H) ∘L W.adjoint := by rfl

/-- The right-leg spatial comultiplication sends `0` to `0`. -/
@[simp, grind =] theorem rightSpatialComul_zero
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : rightSpatialComul W 0 = 0 := by
  simp [rightSpatialComul_def]

/-- The left-leg spatial comultiplication sends `0` to `0`. -/
@[simp, grind =] theorem leftSpatialComul_zero
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : leftSpatialComul W 0 = 0 := by
  simp [leftSpatialComul_def]

/-- Additivity of `HilbertTensor.rightSpatialComul`. -/
theorem rightSpatialComul_add (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (x₁ x₂ : H →L[𝕜] H) :
    rightSpatialComul W (x₁ + x₂) = rightSpatialComul W x₁ + rightSpatialComul W x₂ := by
  simp [rightSpatialComul_def, mapL_add_right, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

/-- Additivity of `HilbertTensor.leftSpatialComul`. -/
theorem leftSpatialComul_add (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (y₁ y₂ : H →L[𝕜] H) :
    leftSpatialComul W (y₁ + y₂) = leftSpatialComul W y₁ + leftSpatialComul W y₂ := by
  simp [leftSpatialComul_def, mapL_add_left, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

/-- Scalar homogeneity of `HilbertTensor.rightSpatialComul`. -/
theorem rightSpatialComul_smul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (c : 𝕜)
    (x : H →L[𝕜] H) : rightSpatialComul W (c • x) = c • rightSpatialComul W x := by
  simp [rightSpatialComul_def, mapL_smul_right]

/-- Scalar homogeneity of `HilbertTensor.leftSpatialComul`. -/
theorem leftSpatialComul_smul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (c : 𝕜)
    (y : H →L[𝕜] H) : leftSpatialComul W (c • y) = c • leftSpatialComul W y := by
  simp [leftSpatialComul_def, mapL_smul_left]

/-- For unitary `W`, `rightSpatialComul W` preserves the identity operator `.id 𝕜 H`. -/
theorem rightSpatialComul_id {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    rightSpatialComul W (.id 𝕜 H) = .id 𝕜 (HilbertTensor 𝕜 H H) := by
  rw [rightSpatialComul_def, mapL_id_id, ContinuousLinearMap.id_comp]; exact hW.1

/-- For unitary `W`, `rightSpatialComul W` preserves `1`. -/
theorem rightSpatialComul_one {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    rightSpatialComul W 1 = 1 := rightSpatialComul_id hW

/-- For unitary `W`, `leftSpatialComul W` preserves the identity operator `.id 𝕜 H`. -/
theorem leftSpatialComul_id {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    leftSpatialComul W (.id 𝕜 H) = .id 𝕜 (HilbertTensor 𝕜 H H) := by
  rw [leftSpatialComul_def, mapL_id_id, ContinuousLinearMap.id_comp]; exact hW.2

/-- For unitary `W`, `leftSpatialComul W` preserves `1`. -/
theorem leftSpatialComul_one {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    leftSpatialComul W 1 = 1 := leftSpatialComul_id hW

/-- For unitary `W`, `rightSpatialComul W` preserves operator composition. -/
theorem rightSpatialComul_comp {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (x₁ x₂ : H →L[𝕜] H) :
    rightSpatialComul W (x₁ ∘L x₂) = rightSpatialComul W x₁ ∘L rightSpatialComul W x₂ := by
  have h2 : W ∘L W.adjoint = .id 𝕜 _ := hW.2
  rw [rightSpatialComul_def, rightSpatialComul_def, rightSpatialComul_def,
    show mapL (.id 𝕜 H) (x₁ ∘L x₂) = mapL (.id 𝕜 H) x₁ ∘L mapL (.id 𝕜 H) x₂ by
      rw [← mapL_comp, ContinuousLinearMap.id_comp]]
  calc W.adjoint ∘L (mapL (.id 𝕜 H) x₁ ∘L mapL (.id 𝕜 H) x₂) ∘L W
      = W.adjoint ∘L mapL (.id 𝕜 H) x₁ ∘L (W ∘L W.adjoint) ∘L mapL (.id 𝕜 H) x₂ ∘L W := by
          rw [h2, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
    _ = (W.adjoint ∘L mapL (.id 𝕜 H) x₁ ∘L W) ∘L (W.adjoint ∘L mapL (.id 𝕜 H) x₂ ∘L W) := by
          simp only [ContinuousLinearMap.comp_assoc]

/-- For unitary `W`, `rightSpatialComul W` preserves operator multiplication. -/
theorem rightSpatialComul_mul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (x₁ x₂ : H →L[𝕜] H) :
    rightSpatialComul W (x₁ * x₂) = rightSpatialComul W x₁ * rightSpatialComul W x₂ :=
  rightSpatialComul_comp hW x₁ x₂

/-- For unitary `W`, `leftSpatialComul W` preserves operator composition. -/
theorem leftSpatialComul_comp {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (y₁ y₂ : H →L[𝕜] H) :
    leftSpatialComul W (y₁ ∘L y₂) = leftSpatialComul W y₁ ∘L leftSpatialComul W y₂ := by
  have h1 : W.adjoint ∘L W = .id 𝕜 _ := hW.1
  rw [leftSpatialComul_def, leftSpatialComul_def, leftSpatialComul_def,
    show mapL (y₁ ∘L y₂) (.id 𝕜 H) = mapL y₁ (.id 𝕜 H) ∘L mapL y₂ (.id 𝕜 H) by
      rw [← mapL_comp, ContinuousLinearMap.id_comp]]
  calc W ∘L (mapL y₁ (.id 𝕜 H) ∘L mapL y₂ (.id 𝕜 H)) ∘L W.adjoint
      = W ∘L mapL y₁ (.id 𝕜 H) ∘L (W.adjoint ∘L W) ∘L mapL y₂ (.id 𝕜 H) ∘L W.adjoint := by
          rw [h1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
    _ = (W ∘L mapL y₁ (.id 𝕜 H) ∘L W.adjoint) ∘L (W ∘L mapL y₂ (.id 𝕜 H) ∘L W.adjoint) := by
          simp only [ContinuousLinearMap.comp_assoc]

/-- For unitary `W`, `leftSpatialComul W` preserves operator multiplication. -/
theorem leftSpatialComul_mul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (y₁ y₂ : H →L[𝕜] H) :
    leftSpatialComul W (y₁ * y₂) = leftSpatialComul W y₁ * leftSpatialComul W y₂ :=
  leftSpatialComul_comp hW y₁ y₂

/-- Conjugation by `commIsometry 𝕜 H H` intertwines `rightSpatialComul (dualFlip W)` with
`leftSpatialComul W`. -/
theorem rightSpatialComul_dualFlip (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (x : H →L[𝕜] H) : rightSpatialComul (dualFlip W) x =
      (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap ∘L leftSpatialComul W x ∘L
        (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap := by
  let flipL := (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap
  have hflip2 : flipL ∘L flipL = .id 𝕜 _ := hom_ext fun u v ↦ by simp [flipL]
  have hnat : flipL ∘L mapL (.id 𝕜 H) x = mapL x (.id 𝕜 H) ∘L flipL :=
    commIsometry_comp_mapL (.id 𝕜 H) x
  calc rightSpatialComul (dualFlip W) x
      = flipL ∘L W ∘L (flipL ∘L mapL (.id 𝕜 H) x) ∘L flipL ∘L W.adjoint ∘L flipL := by
          rw [rightSpatialComul_def, adjoint_dualFlip, dualFlip_def, dualFlip_def,
            ContinuousLinearMap.adjoint_adjoint]
          simp only [flipL, ContinuousLinearMap.comp_assoc]
    _ = flipL ∘L W ∘L mapL x (.id 𝕜 H) ∘L (flipL ∘L flipL) ∘L W.adjoint ∘L flipL := by
          rw [hnat]; simp only [ContinuousLinearMap.comp_assoc]
    _ = flipL ∘L leftSpatialComul W x ∘L flipL := by
          rw [hflip2, ContinuousLinearMap.id_comp, leftSpatialComul_def]
          simp only [ContinuousLinearMap.comp_assoc]

/-- Conjugation by `commIsometry 𝕜 H H` intertwines `leftSpatialComul (dualFlip W)` with
`rightSpatialComul W`. -/
theorem leftSpatialComul_dualFlip (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (y : H →L[𝕜] H) : leftSpatialComul (dualFlip W) y =
      (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap ∘L rightSpatialComul W y ∘L
        (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap := by
  have h := rightSpatialComul_dualFlip (dualFlip W) y; rw [dualFlip_dualFlip] at h
  refine hom_ext fun u v ↦ (commIsometry 𝕜 H H).injective ?_
  simpa using (DFunLike.congr_fun h (commIsometry 𝕜 H H (tmul 𝕜 u v))).symm

private theorem norm_unitary_conj {U : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hU : U ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H))
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : ‖U.adjoint ∘L T ∘L U‖ = ‖T‖ := by
  let e := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have h2 : (e.symm : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) = U.adjoint :=
    (LinearIsometryEquiv.adjoint_eq_symm e).symm
  rw [← h2, show U = (e : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) from rfl,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem norm_mapL_id_left (x : H →L[𝕜] H) : ‖mapL (.id 𝕜 H) x‖ = ‖x‖ := by
  refine le_antisymm ((norm_mapL_le (.id 𝕜 H) x).trans <|
    (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg x)).trans
      (one_mul ‖x‖).le) ?_
  by_cases hH : Nontrivial H
  · obtain ⟨u, hu⟩ := exists_ne (0 : H)
    refine x.opNorm_le_bound (norm_nonneg _) fun v ↦ le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hu)
    simpa only [mapL_tmul, ContinuousLinearMap.id_apply, norm_tmul,
      mul_left_comm ‖mapL (.id 𝕜 H) x‖] using (mapL (.id 𝕜 H) x).le_opNorm (tmul 𝕜 u v)
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    simp [show x = 0 by ext v; exact Subsingleton.elim _ _]

/-- For unitary $W$, $\Delta_W$ is an isometry: $\|\Delta_W(x)\| = \|x\|$. -/
theorem norm_rightSpatialComul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (x : H →L[𝕜] H) :
    ‖rightSpatialComul W x‖ = ‖x‖ := by
  rw [rightSpatialComul_def, norm_unitary_conj hW, norm_mapL_id_left]

/-- For unitary $W$, $\widehat{\Delta}_W$ is an isometry: $\|\widehat{\Delta}_W(y)\| = \|y\|$. -/
theorem norm_leftSpatialComul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) (y : H →L[𝕜] H) :
    ‖leftSpatialComul W y‖ = ‖y‖ := by
  have hconj : leftSpatialComul W y =
      (commIsometry 𝕜 H H : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H).adjoint ∘L
        rightSpatialComul (dualFlip W) y ∘L
        (commIsometry 𝕜 H H : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) := by
    rw [adjoint_commIsometry, rightSpatialComul_dualFlip]; exact hom_ext fun u v ↦ by simp
  have hmem : (commIsometry 𝕜 H H : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) ∈ unitary _ :=
    toContinuousLinearMap_mem_unitary (commIsometry 𝕜 H H)
  rw [hconj, norm_unitary_conj hmem, norm_rightSpatialComul ((dualFlip_mem_unitary_iff W).mpr hW)]

/-- Spatial amplification $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}} \Delta_W)(T) =
W_{23}^*\,T_{13}\,W_{23}$. -/
noncomputable def ampIdRightSpatialComul (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) →L[𝕜] HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) :=
  leg23 H W.adjoint ∘L leg13 H T ∘L leg23 H W

/-- Definitional unfolding of `HilbertTensor.ampIdRightSpatialComul`. -/
theorem ampIdRightSpatialComul_def (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ampIdRightSpatialComul W T = leg23 H W.adjoint ∘L leg13 H T ∘L leg23 H W := by rfl

/-- Spatial amplification $(\Delta_W \mathbin{\bar{\otimes}} \mathrm{id}_{\mathcal{B}(H)})(T) =
W_{12}^*\,T_{23}\,W_{12}$. -/
noncomputable def ampLeftRightSpatialComul (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) →L[𝕜] HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) :=
  leg12 H W.adjoint ∘L leg23 H T ∘L leg12 H W

/-- Definitional unfolding of `HilbertTensor.ampLeftRightSpatialComul`. -/
theorem ampLeftRightSpatialComul_def (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ampLeftRightSpatialComul W T = leg12 H W.adjoint ∘L leg23 H T ∘L leg12 H W := by rfl

/-- Spatial amplification $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}}
\widehat{\Delta}_W)(T) = W_{23}\,T_{12}\,W_{23}^*$. -/
noncomputable def ampIdLeftSpatialComul (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) →L[𝕜] HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) :=
  leg23 H W ∘L leg12 H T ∘L leg23 H W.adjoint

/-- Definitional unfolding of `HilbertTensor.ampIdLeftSpatialComul`. -/
theorem ampIdLeftSpatialComul_def (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ampIdLeftSpatialComul W T = leg23 H W ∘L leg12 H T ∘L leg23 H W.adjoint := by rfl

/-- Spatial amplification $(\widehat{\Delta}_W \mathbin{\bar{\otimes}}
\mathrm{id}_{\mathcal{B}(H)})(T) = W_{12}\,T_{13}\,W_{12}^*$. -/
noncomputable def ampLeftLeftSpatialComul (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) →L[𝕜] HilbertTensor 𝕜 H (HilbertTensor 𝕜 H H) :=
  leg12 H W ∘L leg13 H T ∘L leg12 H W.adjoint

/-- Definitional unfolding of `HilbertTensor.ampLeftLeftSpatialComul`. -/
theorem ampLeftLeftSpatialComul_def (W T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    ampLeftLeftSpatialComul W T = leg12 H W ∘L leg13 H T ∘L leg12 H W.adjoint := by rfl

/-- Factorizable evaluation $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}} \Delta_W)
(a \mathbin{\widehat{\otimes}} b) = a \mathbin{\widehat{\otimes}} \Delta_W(b)$. -/
@[simp, grind =] theorem ampIdRightSpatialComul_mapL
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (a b : H →L[𝕜] H) :
    ampIdRightSpatialComul W (mapL a b) = mapL a (rightSpatialComul W b) := by
  rw [ampIdRightSpatialComul_def, rightSpatialComul_def, leg13_mapL, leg23_def, leg23_def,
    ← mapL_comp, ← mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Factorizable evaluation $(\Delta_W \mathbin{\bar{\otimes}} \mathrm{id}_{\mathcal{B}(H)})
(a \mathbin{\widehat{\otimes}} b) = (\Delta_W(a))_{12}\,(\mathrm{id}_H \mathbin{\widehat{\otimes}}
b)_{23}$. -/
@[simp, grind =] theorem ampLeftRightSpatialComul_mapL
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (a b : H →L[𝕜] H) :
    ampLeftRightSpatialComul W (mapL a b) =
      leg12 H (rightSpatialComul W a) ∘L leg23 H (mapL (.id 𝕜 H) b) := by
  have hfac : mapL a b = mapL a (.id 𝕜 H) ∘L mapL (.id 𝕜 H) b := by
    rw [← mapL_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rw [ampLeftRightSpatialComul_def, rightSpatialComul_def, hfac, leg23_comp,
    show leg23 H (mapL a (.id 𝕜 H)) = leg12 H (mapL (.id 𝕜 H) a) by rw [leg12_mapL, leg23_mapL],
    ContinuousLinearMap.comp_assoc (leg12 H (mapL (.id 𝕜 H) a)), leg23_id_mapL_comm_leg12]
  simp only [leg12_comp, ContinuousLinearMap.comp_assoc]

/-- Factorizable evaluation $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}}
\widehat{\Delta}_W)(a \mathbin{\widehat{\otimes}} b) = a \mathbin{\widehat{\otimes}}
\widehat{\Delta}_W(b)$. -/
@[simp, grind =] theorem ampIdLeftSpatialComul_mapL
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (a b : H →L[𝕜] H) :
    ampIdLeftSpatialComul W (mapL a b) = mapL a (leftSpatialComul W b) := by
  rw [ampIdLeftSpatialComul_def, leftSpatialComul_def, leg12_mapL, leg23_def, leg23_def,
    ← mapL_comp, ← mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Factorizable evaluation $(\widehat{\Delta}_W \mathbin{\bar{\otimes}}
\mathrm{id}_{\mathcal{B}(H)})(a \mathbin{\widehat{\otimes}} b) =
(\widehat{\Delta}_W(a))_{12}\,(\mathrm{id}_H \mathbin{\widehat{\otimes}} b)_{23}$. -/
@[simp, grind =] theorem ampLeftLeftSpatialComul_mapL
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (a b : H →L[𝕜] H) :
    ampLeftLeftSpatialComul W (mapL a b) =
      leg12 H (leftSpatialComul W a) ∘L leg23 H (mapL (.id 𝕜 H) b) := by
  have hfac : mapL a b = mapL a (.id 𝕜 H) ∘L mapL (.id 𝕜 H) b := by
    rw [← mapL_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  rw [ampLeftLeftSpatialComul_def, leftSpatialComul_def, hfac, leg13_comp,
    show leg13 H (mapL a (.id 𝕜 H)) = leg12 H (mapL a (.id 𝕜 H)) by rw [leg13_mapL, leg12_mapL],
    show leg13 H (mapL (.id 𝕜 H) b) = leg23 H (mapL (.id 𝕜 H) b) by rw [leg13_mapL, leg23_mapL],
    ContinuousLinearMap.comp_assoc (leg12 H (mapL a (.id 𝕜 H))), leg23_id_mapL_comm_leg12]
  simp only [leg12_comp, ContinuousLinearMap.comp_assoc]

private theorem adjoint_pentagon_eq {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsPentagon W) : leg12 H W.adjoint ∘L leg23 H W.adjoint =
      leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L leg12 H W.adjoint) := by
  simpa only [ContinuousLinearMap.adjoint_comp, adjoint_leg12, adjoint_leg13, adjoint_leg23,
    ContinuousLinearMap.comp_assoc] using
    congrArg ContinuousLinearMap.adjoint hW.leg12_comp_leg13_comp_leg23.symm

/-- Unconditional coassociativity $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}} \Delta_W)
(\Delta_W(x)) = (\Delta_W \mathbin{\bar{\otimes}} \mathrm{id}_{\mathcal{B}(H)})(\Delta_W(x))$ of
the right-leg spatial comultiplication for a multiplicative unitary $W$. -/
theorem ampIdRightSpatialComul_rightSpatialComul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (x : H →L[𝕜] H) :
    ampIdRightSpatialComul W (rightSpatialComul W x) =
      ampLeftRightSpatialComul W (rightSpatialComul W x) := by
  let X := leg23 H (mapL (.id 𝕜 H) x)
  have hX : leg13 H (mapL (.id 𝕜 H) x) = X := by rw [leg13_mapL, ← leg23_mapL]
  have h1 : W.adjoint ∘L W = .id 𝕜 _ := hW.adjoint_comp_self
  have hcomm : leg12 H W.adjoint ∘L (X ∘L leg12 H W) = X := by
    rw [leg23_id_mapL_comm_leg12 x W, ← ContinuousLinearMap.comp_assoc, ← leg12_comp, h1, leg12_id,
      ContinuousLinearMap.id_comp]
  calc ampIdRightSpatialComul W (rightSpatialComul W x)
      = leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L (X ∘L (leg13 H W ∘L leg23 H W))) := by
          simp only [ampIdRightSpatialComul_def, rightSpatialComul_def, leg13_comp, hX,
            ContinuousLinearMap.comp_assoc]
    _ = leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L
          ((leg12 H W.adjoint ∘L (X ∘L leg12 H W)) ∘L (leg13 H W ∘L leg23 H W))) := by rw [hcomm]
    _ = (leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L leg12 H W.adjoint)) ∘L
          (X ∘L (leg12 H W ∘L (leg13 H W ∘L leg23 H W))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (leg12 H W.adjoint ∘L leg23 H W.adjoint) ∘L (X ∘L (leg23 H W ∘L leg12 H W)) := by
          rw [← adjoint_pentagon_eq hW.isPentagon, hW.isPentagon.leg12_comp_leg13_comp_leg23]
    _ = ampLeftRightSpatialComul W (rightSpatialComul W x) := by
          simp only [ampLeftRightSpatialComul_def, rightSpatialComul_def, leg23_comp, X,
            ContinuousLinearMap.comp_assoc]

/-- Unconditional coassociativity $(\mathrm{id}_{\mathcal{B}(H)} \mathbin{\bar{\otimes}}
\widehat{\Delta}_W)(\widehat{\Delta}_W(y)) = (\widehat{\Delta}_W \mathbin{\bar{\otimes}}
\mathrm{id}_{\mathcal{B}(H)})(\widehat{\Delta}_W(y))$ of the left-leg spatial comultiplication for
a multiplicative unitary $W$. -/
theorem ampIdLeftSpatialComul_leftSpatialComul {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (y : H →L[𝕜] H) :
    ampIdLeftSpatialComul W (leftSpatialComul W y) =
      ampLeftLeftSpatialComul W (leftSpatialComul W y) := by
  let Y := leg12 H (mapL y (.id 𝕜 H))
  have hY : leg13 H (mapL y (.id 𝕜 H)) = Y := by rw [leg13_mapL, ← leg12_mapL]
  have h2 : W ∘L W.adjoint = .id 𝕜 _ := hW.self_comp_adjoint
  have hcomm : leg23 H W ∘L (Y ∘L leg23 H W.adjoint) = Y := by
    rw [leg12_mapL_id_comm_leg23 y W.adjoint, ← ContinuousLinearMap.comp_assoc, ← leg23_comp, h2,
      leg23_id, ContinuousLinearMap.id_comp]
  calc ampIdLeftSpatialComul W (leftSpatialComul W y)
      = (leg23 H W ∘L leg12 H W) ∘L (Y ∘L (leg12 H W.adjoint ∘L leg23 H W.adjoint)) := by
          simp only [ampIdLeftSpatialComul_def, leftSpatialComul_def, leg12_comp, Y,
            ContinuousLinearMap.comp_assoc]
    _ = (leg12 H W ∘L (leg13 H W ∘L leg23 H W)) ∘L
          (Y ∘L (leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L leg12 H W.adjoint))) := by
          rw [← hW.isPentagon.leg12_comp_leg13_comp_leg23, adjoint_pentagon_eq hW.isPentagon]
    _ = leg12 H W ∘L (leg13 H W ∘L ((leg23 H W ∘L (Y ∘L leg23 H W.adjoint)) ∘L
          (leg13 H W.adjoint ∘L leg12 H W.adjoint))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = leg12 H W ∘L (leg13 H W ∘L (Y ∘L (leg13 H W.adjoint ∘L leg12 H W.adjoint))) := by
          rw [hcomm]
    _ = ampLeftLeftSpatialComul W (leftSpatialComul W y) := by
          simp only [ampLeftLeftSpatialComul_def, leftSpatialComul_def, leg13_comp, hY,
            ContinuousLinearMap.comp_assoc]
end SpatialComultiplications

section CompleteSpatialComul
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
/-- Compatibility of `rightSpatialComul W` with the Hilbert-space adjoint. -/
@[simp, grind =] theorem adjoint_rightSpatialComul
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (x : H →L[𝕜] H) :
    (rightSpatialComul W x).adjoint = rightSpatialComul W x.adjoint := by
  simp [rightSpatialComul_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_assoc]

/-- Compatibility of `rightSpatialComul W` with the `⋆`-involution. -/
@[simp, grind =] theorem star_rightSpatialComul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (x : H →L[𝕜] H) : star (rightSpatialComul W x) = rightSpatialComul W (star x) :=
  adjoint_rightSpatialComul W x

/-- Compatibility of `leftSpatialComul W` with the Hilbert-space adjoint. -/
@[simp, grind =] theorem adjoint_leftSpatialComul
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (y : H →L[𝕜] H) :
    (leftSpatialComul W y).adjoint = leftSpatialComul W y.adjoint := by
  simp [leftSpatialComul_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_assoc]

/-- Compatibility of `leftSpatialComul W` with the `⋆`-involution. -/
@[simp, grind =] theorem star_leftSpatialComul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)
    (y : H →L[𝕜] H) : star (leftSpatialComul W y) = leftSpatialComul W (star y) :=
  adjoint_leftSpatialComul W y

/-- Bundled unital `⋆`-algebra homomorphism $\Delta_W \colon \mathcal{B}(H) \to
\mathcal{B}(H \mathbin{\widehat{\otimes}} H)$ for a unitary $W$. -/
noncomputable def rightSpatialComulStarAlgHom {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    (H →L[𝕜] H) →⋆ₐ[𝕜] (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :=
  (Unitary.conjStarAlgAut 𝕜 _ ⟨W, hW⟩).symm.toStarAlgHom.comp (includeRightStarAlgHom 𝕜 H H)

/-- Evaluation of `rightSpatialComulStarAlgHom hW` agrees with `rightSpatialComul W`. -/
@[simp, grind =] theorem rightSpatialComulStarAlgHom_apply
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : W ∈ unitary _) (x : H →L[𝕜] H) :
    rightSpatialComulStarAlgHom hW x = rightSpatialComul W x := by
  rw [rightSpatialComulStarAlgHom, StarAlgHom.comp_apply, includeRightStarAlgHom_apply,
    rightSpatialComul_def]
  exact ContinuousLinearMap.comp_assoc _ _ _

/-- Bundled unital `⋆`-algebra homomorphism $\widehat{\Delta}_W \colon \mathcal{B}(H) \to
\mathcal{B}(H \mathbin{\widehat{\otimes}} H)$ for a unitary $W$. -/
noncomputable def leftSpatialComulStarAlgHom {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    (H →L[𝕜] H) →⋆ₐ[𝕜] (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :=
  (Unitary.conjStarAlgAut 𝕜 _ ⟨W, hW⟩).toStarAlgHom.comp (includeLeftStarAlgHom 𝕜 H H)

/-- Evaluation of `leftSpatialComulStarAlgHom hW` agrees with `leftSpatialComul W`. -/
@[simp, grind =] theorem leftSpatialComulStarAlgHom_apply
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : W ∈ unitary _) (y : H →L[𝕜] H) :
    leftSpatialComulStarAlgHom hW y = leftSpatialComul W y := by
  rw [leftSpatialComulStarAlgHom, StarAlgHom.comp_apply, includeLeftStarAlgHom_apply,
    leftSpatialComul_def]
  exact ContinuousLinearMap.comp_assoc _ _ _

private theorem leftSlice_leg12 (ξ η : H) (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leftSlice ξ η (leg12 H T) = mapL (leftSlice ξ η T) (.id 𝕜 H) :=
  hom_ext fun u₂ v₂ ↦ ext_inner_tmul_left fun u₁ v₁ ↦ by
    rw [inner_leftSlice_apply, mapL_tmul, ContinuousLinearMap.id_apply, inner_tmul,
      inner_leftSlice_apply, leg12_def]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, assocIsometry_symm_tmul, mapL_tmul,
      ContinuousLinearMap.id_apply]
    rw [← assocIsometry_tmul ξ u₁ v₁, LinearIsometryEquiv.inner_map_map, inner_tmul]

private theorem rightSlice_conj_assocIsometry_leg23 (u v : H)
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    rightSlice u v ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
      leg23 H T ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap) =
      mapL (.id 𝕜 H) (rightSlice u v T) :=
  hom_ext fun x₂ y₂ ↦ ext_inner_tmul_left fun x₁ y₁ ↦ by
    rw [inner_rightSlice_apply, mapL_tmul, ContinuousLinearMap.id_apply, inner_tmul,
      inner_rightSlice_apply]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, assocIsometry_tmul, leg23_tmul]
    rw [← LinearIsometryEquiv.inner_map_map (assocIsometry 𝕜 H H H), assocIsometry_tmul,
      LinearIsometryEquiv.apply_symm_apply, inner_tmul]

/-- Generator coproduct formula $\widehat{\Delta}_W\bigl((\omega_{\xi, \eta} \otimes
\mathrm{id}_H)(W)\bigr) = (\omega_{\xi, \eta} \otimes \mathrm{id}_{H \mathbin{\widehat{\otimes}} H})
(W_{12}\,W_{13})$ for a multiplicative unitary $W$. -/
theorem leftSpatialComul_leftSlice {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (ξ η : H) :
    leftSpatialComul W (leftSlice ξ η W) = leftSlice ξ η (leg12 H W ∘L leg13 H W) := by
  rw [← hW.leg23_comp_leg12_comp_leg23_adjoint,
    show leg23 H W ∘L (leg12 H W ∘L leg23 H W.adjoint) =
      mapL (.id 𝕜 H) W ∘L leg12 H W ∘L mapL (.id 𝕜 H) W.adjoint by
      rw [leg23_def, leg23_def, ← ContinuousLinearMap.comp_assoc],
    leftSlice_mapL_comp_comp_mapL, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, leftSlice_leg12, leftSpatialComul_def]

/-- Generator coproduct formula $\Delta_W\bigl((\mathrm{id}_H \otimes \omega_{u, v})(W)\bigr) =
(\mathrm{id}_{H \mathbin{\widehat{\otimes}} H} \otimes \omega_{u, v})\bigl(\alpha^{-1}\,
(W_{13}\,W_{23})\,\alpha\bigr)$ for a multiplicative unitary $W$. -/
theorem rightSpatialComul_rightSlice {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) (u v : H) :
    rightSpatialComul W (rightSlice u v W) = rightSlice u v
      ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg13 H W ∘L leg23 H W) ∘L
        (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap) := by
  rw [← hW.leg12_adjoint_comp_leg23_comp_leg12]
  have hconj : ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (leg12 H W.adjoint ∘L (leg23 H W ∘L leg12 H W)) ∘L
      (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap) =
    mapL W.adjoint (.id 𝕜 H) ∘L
      ((assocIsometry 𝕜 H H H).symm.toLinearIsometry.toContinuousLinearMap ∘L
        leg23 H W ∘L (assocIsometry 𝕜 H H H).toLinearIsometry.toContinuousLinearMap) ∘L
      mapL W (.id 𝕜 H) := hom_ext_threefold_left fun x y z ↦ by simp [leg12_def]
  rw [hconj, rightSlice_mapL_comp_comp_mapL, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, rightSlice_conj_assocIsometry_leg23,
    rightSpatialComul_def]
end CompleteSpatialComul

/-! ### Canonical examples and non-pentagon separation -/

section ExamplesAndSeparation
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- For every idempotent operator $P \in \mathcal{B}(H)$ ($P^2 = P$),
$P \mathbin{\widehat{\otimes}} \mathrm{id}_H$ satisfies the pentagon equation. -/
theorem _root_.IsIdempotentElem.isPentagon_mapL_id {P : H →L[𝕜] H} (hP : IsIdempotentElem P) :
    IsPentagon (mapL P (.id 𝕜 H)) := by
  rw [isPentagon_iff]; refine hom_ext_threefold fun x y z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, leg23_mapL_tmul, ContinuousLinearMap.id_apply,
    leg13_mapL_tmul, leg12_mapL_tmul, show P (P x) = P x from DFunLike.congr_fun hP x]

/-- For every idempotent operator $P \in \mathcal{B}(H)$ ($P^2 = P$),
$\mathrm{id}_H \mathbin{\widehat{\otimes}} P$ satisfies the pentagon equation. -/
theorem _root_.IsIdempotentElem.isPentagon_id_mapL {P : H →L[𝕜] H} (hP : IsIdempotentElem P) :
    IsPentagon (mapL (.id 𝕜 H) P) := by
  rw [isPentagon_iff]; refine hom_ext_threefold fun x y z ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, leg23_mapL_tmul, ContinuousLinearMap.id_apply,
    leg13_mapL_tmul, leg12_mapL_tmul, show P (P z) = P z from DFunLike.congr_fun hP z]

/-- The tensor flip $\Sigma_{H, H}$ defines a unitary operator on
$H \mathbin{\widehat{\otimes}} H$. -/
theorem commIsometry_mem_unitary :
    (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap ∈
      unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :=
  toContinuousLinearMap_mem_unitary (commIsometry 𝕜 H H)

/-- On any inner product space containing two linearly independent vectors, the completed tensor
flip $\Sigma_{H, H}$ fails the pentagon equation. -/
theorem not_isPentagon_commIsometry_of_linearIndependent {e₀ e₁ : H}
    (hli : LinearIndependent 𝕜 ![e₀, e₁]) :
    ¬ IsPentagon (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap := by
  intro hpent
  let S := (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap
  have hc₀_ne : inner 𝕜 e₀ e₀ ≠ 0 := inner_self_ne_zero.mpr (by simpa using hli.ne_zero (0 : Fin 2))
  let w : H := inner 𝕜 e₀ e₀ • e₁ - inner 𝕜 e₀ e₁ • e₀
  have hw_orth : inner 𝕜 w e₀ = 0 := by simp [w, inner_sub_left, inner_smul_left, mul_comm]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hc₀_ne <| by
    have hcomb : (-inner 𝕜 e₀ e₁) • ![e₀, e₁] 0 + inner 𝕜 e₀ e₀ • ![e₀, e₁] 1 = 0 := by
      simpa [w, sub_eq_add_neg, add_comm] using hw0
    simpa using (Fintype.linearIndependent_iff.mp hli) ![-inner 𝕜 e₀ e₁, inner 𝕜 e₀ e₀]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
  have hw_e₁_ne : inner 𝕜 w e₁ ≠ 0 := fun hwe₁ ↦ inner_self_ne_zero.mpr hw_ne <| by
    have hww : inner 𝕜 w w = inner 𝕜 e₀ e₀ * inner 𝕜 w e₁ - inner 𝕜 e₀ e₁ * inner 𝕜 w e₀ := by
      dsimp only [w]; rw [inner_sub_right, inner_smul_right, inner_smul_right]
    rw [hww, hwe₁, hw_orth]; ring
  have heval := DFunLike.congr_fun hpent.leg12_comp_leg13_comp_leg23 (tmul 𝕜 e₀ (tmul 𝕜 e₁ e₀))
  rw [show (leg12 H S ∘L (leg13 H S ∘L leg23 H S)) (tmul 𝕜 e₀ (tmul 𝕜 e₁ e₀)) =
        tmul 𝕜 e₀ (tmul 𝕜 e₁ e₀) by simp [S, leg13_def, leg12_def],
      show (leg23 H S ∘L leg12 H S) (tmul 𝕜 e₀ (tmul 𝕜 e₁ e₀)) =
        tmul 𝕜 e₁ (tmul 𝕜 e₀ e₀) by simp [S, leg12_def]] at heval
  have hin := congrArg (fun u ↦ inner 𝕜 (tmul 𝕜 w (tmul 𝕜 e₀ e₀)) u) heval
  simp only [inner_tmul, hw_orth, zero_mul] at hin
  exact mul_ne_zero hw_e₁_ne (mul_ne_zero hc₀_ne hc₀_ne) hin.symm

/-- On any inner product space containing two linearly independent vectors, the completed tensor
flip $\Sigma_{H, H}$ is not a multiplicative unitary. -/
theorem not_isMultiplicativeUnitary_commIsometry_of_linearIndependent {e₀ e₁ : H}
    (hli : LinearIndependent 𝕜 ![e₀, e₁]) :
    ¬ IsMultiplicativeUnitary (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap :=
  fun h ↦ not_isPentagon_commIsometry_of_linearIndependent hli h.isPentagon
end ExamplesAndSeparation

section CnotAndWitnesses
variable (𝕜 : Type*) [RCLike 𝕜]
private noncomputable def projFinTwo (i : Fin 2) :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj i) (EuclideanSpace.single i (1 : 𝕜))

private noncomputable def bitFlipFinTwo :
    EuclideanSpace 𝕜 (Fin 2) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.addLeft (1 : Fin 2))

private theorem euclidean_fin_two_decomp (v : EuclideanSpace 𝕜 (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 (1 : 𝕜) + v 1 • EuclideanSpace.single 1 (1 : 𝕜) := by
  ext j; fin_cases j <;> simp

private theorem projFinTwo_single (i j : Fin 2) :
    projFinTwo 𝕜 i (EuclideanSpace.single j (1 : 𝕜)) =
      if i = j then EuclideanSpace.single j (1 : 𝕜) else 0 := by
  ext k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [projFinTwo]

private theorem bitFlipFinTwo_single (j : Fin 2) :
    bitFlipFinTwo 𝕜 (EuclideanSpace.single j (1 : 𝕜)) = EuclideanSpace.single (1 + j) (1 : 𝕜) := by
  ext k; fin_cases j <;> fin_cases k <;> simp [bitFlipFinTwo]

private theorem adjoint_projFinTwo (i : Fin 2) : (projFinTwo 𝕜 i).adjoint = projFinTwo 𝕜 i := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro u v
  simp only [projFinTwo, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, map_one, one_mul, mul_comm]

private theorem adjoint_bitFlipFinTwo :
    (bitFlipFinTwo 𝕜).toLinearIsometry.toContinuousLinearMap.adjoint =
      (bitFlipFinTwo 𝕜).toLinearIsometry.toContinuousLinearMap := by
  rw [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.adjoint_eq_symm]; ext v k; fin_cases k
  · simpa [bitFlipFinTwo] using congrArg (fun j : Fin 2 ↦ v.ofLp j) (by decide : (1 : Fin 2) = -1)
  · simp [bitFlipFinTwo]

/-- The controlled-NOT bounded operator $C = P_0 \mathbin{\widehat{\otimes}} \mathrm{id} +
P_1 \mathbin{\widehat{\otimes}} X$ on $\ell^2_2(\mathbb{K}) \mathbin{\widehat{\otimes}}
\ell^2_2(\mathbb{K})$, sending $e_i \mathbin{\widehat{\otimes}} e_j \mapsto
e_i \mathbin{\widehat{\otimes}} e_{i + j}$. -/
noncomputable def cnotCLM :
    HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) →L[𝕜]
      HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  mapL (projFinTwo 𝕜 0) (.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))) +
    mapL (projFinTwo 𝕜 1) (bitFlipFinTwo 𝕜).toLinearIsometry.toContinuousLinearMap

/-- Basis action `cnotCLM 𝕜 (e_i ⊗̂ e_j) = e_i ⊗̂ e_{i + j}` on standard basis tensors. -/
@[simp, grind =] theorem cnotCLM_tmul_single (i j : Fin 2) :
    cnotCLM 𝕜 (tmul 𝕜 (EuclideanSpace.single i (1 : 𝕜)) (EuclideanSpace.single j (1 : 𝕜))) =
      tmul 𝕜 (EuclideanSpace.single i (1 : 𝕜)) (EuclideanSpace.single (i + j) (1 : 𝕜)) := by
  rw [cnotCLM, add_apply, mapL_tmul, mapL_tmul, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    projFinTwo_single, projFinTwo_single]
  fin_cases i <;> simp [bitFlipFinTwo_single]

/-- Involutivity `cnotCLM 𝕜 ∘L cnotCLM 𝕜 = .id` of the controlled-NOT operator. -/
@[simp, grind =] theorem cnotCLM_comp_self :
    cnotCLM 𝕜 ∘L cnotCLM 𝕜 =
      .id 𝕜 (HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) := by
  refine hom_ext fun x y ↦ ?_
  rw [euclidean_fin_two_decomp 𝕜 x, euclidean_fin_two_decomp 𝕜 y]
  simp [add_tmul, tmul_add, add_assoc]

/-- Self-adjointness `(cnotCLM 𝕜).adjoint = cnotCLM 𝕜` of the controlled-NOT operator. -/
@[simp, grind =] theorem adjoint_cnotCLM : (cnotCLM 𝕜).adjoint = cnotCLM 𝕜 := by
  rw [cnotCLM, map_add, adjoint_mapL, adjoint_mapL, adjoint_projFinTwo, adjoint_projFinTwo,
    ContinuousLinearMap.adjoint_id, adjoint_bitFlipFinTwo]

/-- Isometric controlled-NOT equivalence on $\ell^2_2(\mathbb{K}) \mathbin{\widehat{\otimes}}
\ell^2_2(\mathbb{K})$. -/
noncomputable def cnotIsometry :
    HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) ≃ₗᵢ[𝕜]
      HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  Unitary.linearIsometryEquiv ⟨cnotCLM 𝕜, Unitary.mem_iff.mpr <| by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_cnotCLM]
    exact ⟨cnotCLM_comp_self 𝕜, cnotCLM_comp_self 𝕜⟩⟩

/-- The continuous linear map underlying `cnotIsometry 𝕜` is `cnotCLM 𝕜`. -/
theorem toContinuousLinearMap_cnotIsometry :
    (cnotIsometry 𝕜).toLinearIsometry.toContinuousLinearMap = cnotCLM 𝕜 := by rfl

/-- Basis action `cnotIsometry 𝕜 (e_i ⊗̂ e_j) = e_i ⊗̂ e_{i + j}` on standard basis tensors. -/
@[simp, grind =] theorem cnotIsometry_tmul_single (i j : Fin 2) :
    cnotIsometry 𝕜 (tmul 𝕜 (EuclideanSpace.single i (1 : 𝕜)) (EuclideanSpace.single j (1 : 𝕜))) =
      tmul 𝕜 (EuclideanSpace.single i (1 : 𝕜)) (EuclideanSpace.single (i + j) (1 : 𝕜)) :=
  cnotCLM_tmul_single 𝕜 i j

/-- The controlled-NOT operator on `EuclideanSpace 𝕜 (Fin 2)` is distinct from the identity. -/
theorem cnotCLM_ne_one : cnotCLM 𝕜 ≠ 1 := fun h ↦ by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 (1 : 𝕜)
  have hv := DFunLike.congr_fun h (tmul 𝕜 e₁ e₀)
  simp only [e₀, e₁, cnotCLM_tmul_single, add_zero, one_apply_eq_self] at hv
  have hin := congrArg (fun u ↦ inner 𝕜 (tmul 𝕜 e₁ e₁) u) hv
  simp [e₁, EuclideanSpace.inner_single_left] at hin

/-- The controlled-NOT equivalence on `EuclideanSpace 𝕜 (Fin 2)` is distinct from `.refl`. -/
theorem cnotIsometry_ne_refl : cnotIsometry 𝕜 ≠ .refl 𝕜 _ := fun h ↦
  cnotCLM_ne_one 𝕜 (by rw [← toContinuousLinearMap_cnotIsometry, h]; rfl)

/-- The controlled-NOT operator on `EuclideanSpace 𝕜 (Fin 2)` satisfies the pentagon equation. -/
theorem isPentagon_cnotCLM : IsPentagon (cnotCLM 𝕜) := by
  rw [isPentagon_iff]; let E₂ := EuclideanSpace 𝕜 (Fin 2)
  let e := fun i : Fin 2 ↦ EuclideanSpace.single i (1 : 𝕜)
  have hbasis : ∀ i j k : Fin 2,
      (leg12 E₂ (cnotCLM 𝕜) ∘L (leg13 E₂ (cnotCLM 𝕜) ∘L leg23 E₂ (cnotCLM 𝕜)))
        (tmul 𝕜 (e i) (tmul 𝕜 (e j) (e k))) =
      (leg23 E₂ (cnotCLM 𝕜) ∘L leg12 E₂ (cnotCLM 𝕜)) (tmul 𝕜 (e i) (tmul 𝕜 (e j) (e k))) :=
    fun i j k ↦ by simp [E₂, e, leg13_def, leg12_def, add_assoc]
  refine hom_ext_threefold fun x y z ↦ ?_
  rw [euclidean_fin_two_decomp 𝕜 x, euclidean_fin_two_decomp 𝕜 y, euclidean_fin_two_decomp 𝕜 z]
  simp only [add_tmul, tmul_add, smul_tmul', tmul_smul, map_add, map_smul, E₂, e, hbasis]

/-- The controlled-NOT operator on `EuclideanSpace 𝕜 (Fin 2)` is a multiplicative unitary. -/
theorem isMultiplicativeUnitary_cnotCLM : IsMultiplicativeUnitary (cnotCLM 𝕜) :=
  toContinuousLinearMap_cnotIsometry 𝕜 ▸
    (isMultiplicativeUnitary_toContinuousLinearMap_iff (cnotIsometry 𝕜)).mpr (isPentagon_cnotCLM 𝕜)

/-- On `EuclideanSpace 𝕜 (Fin 2)`, the completed tensor flip fails the pentagon equation. -/
theorem not_isPentagon_commIsometry_euclideanSpace_fin_two :
    ¬ IsPentagon ((commIsometry 𝕜 (EuclideanSpace 𝕜 (Fin 2))
      (EuclideanSpace 𝕜 (Fin 2))).toLinearIsometry.toContinuousLinearMap) := by
  have hfun : ![(EuclideanSpace.single 0 (1 : 𝕜) : EuclideanSpace 𝕜 (Fin 2)),
      EuclideanSpace.single 1 (1 : 𝕜)] = (EuclideanSpace.basisFun (Fin 2) 𝕜).toBasis := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]
  exact not_isPentagon_commIsometry_of_linearIndependent
    (hfun ▸ (EuclideanSpace.basisFun (Fin 2) 𝕜).toBasis.linearIndependent)

/-- On `EuclideanSpace 𝕜 (Fin 2)`, the completed tensor flip is not a multiplicative unitary. -/
theorem not_isMultiplicativeUnitary_commIsometry_euclideanSpace_fin_two :
    ¬ IsMultiplicativeUnitary ((commIsometry 𝕜 (EuclideanSpace 𝕜 (Fin 2))
      (EuclideanSpace 𝕜 (Fin 2))).toLinearIsometry.toContinuousLinearMap) :=
  fun h ↦ not_isPentagon_commIsometry_euclideanSpace_fin_two 𝕜 h.isPentagon

/-- Combined nontrivial witness on `EuclideanSpace 𝕜 (Fin 2)` exhibiting both a non-identity
multiplicative unitary (`cnotCLM 𝕜`) and a unitary operator (`commIsometry`) that fails the
pentagon equation. -/
theorem exists_multiplicativeUnitary_and_not_pentagon_euclideanSpace_fin_two :
    ∃ (W S : HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) →L[𝕜]
        HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))),
      W ≠ 1 ∧ IsMultiplicativeUnitary W ∧
        S ∈ unitary (HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) →L[𝕜]
          HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) ∧
        ¬ IsPentagon S :=
  ⟨cnotCLM 𝕜, (commIsometry 𝕜 (EuclideanSpace 𝕜 (Fin 2))
    (EuclideanSpace 𝕜 (Fin 2))).toLinearIsometry.toContinuousLinearMap,
    cnotCLM_ne_one 𝕜, isMultiplicativeUnitary_cnotCLM 𝕜,
    commIsometry_mem_unitary, not_isPentagon_commIsometry_euclideanSpace_fin_two 𝕜⟩
end CnotAndWitnesses

end HilbertTensor
