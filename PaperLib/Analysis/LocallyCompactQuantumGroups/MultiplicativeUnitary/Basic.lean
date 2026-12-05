module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Leg

/-!
# Pentagon Equation, Multiplicative Unitaries, and Flipped Dual Operators

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module introduces the Baaj--Skandalis
pentagon equation $W_{12}\,W_{13}\,W_{23} = W_{23}\,W_{12}$ and multiplicative unitaries on
completed Hilbert tensor squares `HilbertTensor 𝕜 H H`, establishes unitary pentagon
reformulations and isometric transport across `LinearIsometryEquiv`, and develops the involutive
flipped dual operator $\widehat{W} = \Sigma_{H, H}\,W^*\,\Sigma_{H, H}$ together with its duality
equivalence for multiplicative unitaries.

## Main declarations

* `HilbertTensor.IsPentagon`, `HilbertTensor.isPentagon_iff`, `HilbertTensor.isPentagon_iff_mul`,
  `HilbertTensor.IsPentagon.congr`, `HilbertTensor.isPentagon_congr_iff`: the Baaj--Skandalis
  pentagon equation, basic evaluations on `id`/`1`/`0`, and transport across linear isometric
  equivalences.
* `HilbertTensor.IsMultiplicativeUnitary`, `HilbertTensor.isMultiplicativeUnitary_iff`,
  `HilbertTensor.IsMultiplicativeUnitary.norm_eq_one`, `HilbertTensor.isMultiplicativeUnitary_id`,
  `HilbertTensor.toContinuousLinearMap_mem_unitary`,
  `HilbertTensor.isMultiplicativeUnitary_toContinuousLinearMap_iff`,
  `HilbertTensor.IsMultiplicativeUnitary.congr`, `HilbertTensor.isMultiplicativeUnitary_congr_iff`:
  multiplicative unitaries, operator-norm unity on nontrivial spaces, isometric equivalence
  characterization, and transport.
* `HilbertTensor.isPentagon_iff_leg23_comp_leg12_comp_leg23_adjoint`,
  `HilbertTensor.isPentagon_iff_leg12_adjoint_comp_leg23_comp_leg12`,
  `HilbertTensor.IsMultiplicativeUnitary.leg23_comp_leg12_comp_leg23_adjoint`,
  `HilbertTensor.IsMultiplicativeUnitary.leg12_adjoint_comp_leg23_comp_leg12`: unitary
  reformulations of the pentagon equation.
* `HilbertTensor.dualFlip`, `HilbertTensor.dualFlipEquiv`, `HilbertTensor.dualFlip_dualFlip`,
  `HilbertTensor.dualFlipEquiv_dualFlipEquiv`, `HilbertTensor.dualFlip_mem_unitary_iff`,
  `HilbertTensor.isPentagon_dualFlip_iff_adjoint`, `HilbertTensor.isPentagon_dualFlip_iff`,
  `HilbertTensor.isMultiplicativeUnitary_dualFlip_iff`: involutive flipped duality
  $\widehat{W} = \Sigma W^* \Sigma$ and preservation of unitarity, the pentagon equation, and the
  multiplicative-unitary property.
-/

public section

namespace HilbertTensor

/-! ### Pentagon equation, multiplicative unitaries, and flipped dual operators -/

section PentagonAndMultiplicativeUnitary
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- A bounded operator $W \in \mathcal{B}(H \mathbin{\widehat{\otimes}} H)$ satisfies the
Baaj--Skandalis pentagon equation if $W_{12}\,W_{13}\,W_{23} = W_{23}\,W_{12}$ on
$H \mathbin{\widehat{\otimes}} (H \mathbin{\widehat{\otimes}} H)$. -/
def IsPentagon (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : Prop :=
  (leg12 H W).comp ((leg13 H W).comp (leg23 H W)) = (leg23 H W).comp (leg12 H W)

/-- Equivalence characterization of the pentagon equation `IsPentagon W`. -/
@[grind =] theorem isPentagon_iff (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsPentagon W ↔ leg12 H W ∘L (leg13 H W ∘L leg23 H W) = leg23 H W ∘L leg12 H W := by rfl

/-- Multiplicative operator-algebra form `W₁₂ * W₁₃ * W₂₃ = W₂₃ * W₁₂` of `IsPentagon W`. -/
theorem isPentagon_iff_mul (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsPentagon W ↔ leg12 H W * leg13 H W * leg23 H W = leg23 H W * leg12 H W := by
  rw [isPentagon_iff, mul_assoc]; rfl

/-- Composition form `W₁₂ ∘L (W₁₃ ∘L W₂₃) = W₂₃ ∘L W₁₂` of the pentagon equation. -/
theorem IsPentagon.leg12_comp_leg13_comp_leg23 {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsPentagon W) : leg12 H W ∘L (leg13 H W ∘L leg23 H W) = leg23 H W ∘L leg12 H W := hW

/-- The identity operator `.id 𝕜 (HilbertTensor 𝕜 H H)` satisfies the pentagon equation. -/
@[simp, grind .] theorem isPentagon_id : IsPentagon (.id 𝕜 (HilbertTensor 𝕜 H H)) := by
  rw [isPentagon_iff]; simp

/-- The multiplicative identity `1` on `HilbertTensor 𝕜 H H` satisfies the pentagon equation. -/
@[simp, grind .] theorem isPentagon_one :
    IsPentagon (1 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) := isPentagon_id

/-- The zero operator on `HilbertTensor 𝕜 H H` satisfies the pentagon equation. -/
@[simp, grind .] theorem isPentagon_zero :
    IsPentagon (0 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) := by rw [isPentagon_iff]; simp

private theorem leg12_conj_congrIsometry {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (U : H ≃ₗᵢ[𝕜] H')
    (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leg12 H' ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) =
      (congrIsometry U (congrIsometry U U)).toLinearIsometry.toContinuousLinearMap ∘L leg12 H T ∘L
        (congrIsometry U (congrIsometry U U)).symm.toLinearIsometry.toContinuousLinearMap := by
  refine hom_ext_threefold fun x y z ↦ ?_
  have h2 := DFunLike.congr_fun
    (assocIsometry_comp_mapL (U : H →L[𝕜] H') (U : H →L[𝕜] H') (U : H →L[𝕜] H'))
    (tmul 𝕜 (T (tmul 𝕜 (U.symm x) (U.symm y))) (U.symm z))
  rw [← toContinuousLinearMap_congrIsometry U U, ← toContinuousLinearMap_congrIsometry _ U,
    ← toContinuousLinearMap_congrIsometry U (congrIsometry U U)] at h2
  rw [leg12_def, leg12_def]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_coe'', congrIsometry_symm,
    congrIsometry_tmul, assocIsometry_symm_tmul, mapL_tmul, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.apply_symm_apply] using h2

private theorem leg23_conj_congrIsometry {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (U : H ≃ₗᵢ[𝕜] H') (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leg23 H' ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) =
      (congrIsometry U (congrIsometry U U)).toLinearIsometry.toContinuousLinearMap ∘L leg23 H T ∘L
        (congrIsometry U (congrIsometry U U)).symm.toLinearIsometry.toContinuousLinearMap :=
  hom_ext_threefold fun x y z ↦ by simp

private theorem leg13_conj_congrIsometry {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (U : H ≃ₗᵢ[𝕜] H') (T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    leg13 H' ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) =
      (congrIsometry U (congrIsometry U U)).toLinearIsometry.toContinuousLinearMap ∘L leg13 H T ∘L
        (congrIsometry U (congrIsometry U U)).symm.toLinearIsometry.toContinuousLinearMap := by
  have hswap : (swap23 𝕜 H' H' H').toLinearIsometry.toContinuousLinearMap ∘L
      (congrIsometry U (congrIsometry U U)).toLinearIsometry.toContinuousLinearMap =
    (congrIsometry U (congrIsometry U U)).toLinearIsometry.toContinuousLinearMap ∘L
      (swap23 𝕜 H H H).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun x y z ↦ by simp
  refine hom_ext_threefold fun x y z ↦ ?_
  rw [leg13_def, leg13_def, leg12_conj_congrIsometry U T]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap23_symm, swap23_tmul, congrIsometry_symm,
    congrIsometry_tmul, swap23_swap23] using
    DFunLike.congr_fun hswap (leg12 H T (tmul 𝕜 (U.symm x) (tmul 𝕜 (U.symm z) (U.symm y))))

private theorem congrIsometry_symm_conj {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (U : H ≃ₗᵢ[𝕜] H') (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    (congrIsometry U.symm U.symm).toLinearIsometry.toContinuousLinearMap ∘L
      ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L W ∘L
        (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) ∘L
      (congrIsometry U.symm U.symm).symm.toLinearIsometry.toContinuousLinearMap = W :=
  hom_ext fun x y ↦ by
    have hs : ∀ u, congrIsometry U.symm U.symm (congrIsometry U U u) = u := fun u ↦ by
      rw [← congrIsometry_symm U U, LinearIsometryEquiv.symm_apply_apply]
    simp [hs]

/-- Transport of the pentagon equation across a linear isometric equivalence
$U \colon H \simeq_{\ell^2} H'$. -/
theorem IsPentagon.congr {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsPentagon W) (U : H ≃ₗᵢ[𝕜] H') :
    IsPentagon ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L W ∘L
      (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) := by
  rw [isPentagon_iff, leg12_conj_congrIsometry, leg13_conj_congrIsometry, leg23_conj_congrIsometry]
  refine hom_ext_threefold fun x y z ↦ ?_
  let E := congrIsometry U (congrIsometry U U)
  simpa only [E, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using
    congrArg E (DFunLike.congr_fun hW.leg12_comp_leg13_comp_leg23 (E.symm (tmul 𝕜 x (tmul 𝕜 y z))))

/-- Invariance of `IsPentagon` under conjugation by `congrIsometry U U`. -/
@[simp, grind =] theorem isPentagon_congr_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (U : H ≃ₗᵢ[𝕜] H') :
    IsPentagon ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L W ∘L
      (congrIsometry U.symm U.symm).toLinearIsometry.toContinuousLinearMap) ↔ IsPentagon W := by
  rw [← congrIsometry_symm U U]
  exact ⟨fun h ↦ congrIsometry_symm_conj U W ▸ h.congr U.symm, fun h ↦ h.congr U⟩

/-- A multiplicative unitary on $H$ is a unitary operator
$W \in \mathcal{U}(H \mathbin{\widehat{\otimes}} H)$ satisfying the pentagon equation. -/
def IsMultiplicativeUnitary (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : Prop :=
  W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) ∧ IsPentagon W

/-- Equivalence characterization of `IsMultiplicativeUnitary W` as unitarity plus `IsPentagon W`. -/
@[grind =] theorem isMultiplicativeUnitary_iff (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsMultiplicativeUnitary W ↔
      W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) ∧ IsPentagon W := by rfl

/-- A multiplicative unitary belongs to `unitary` of `HilbertTensor 𝕜 H H →L[𝕜]
HilbertTensor 𝕜 H H`. -/
theorem IsMultiplicativeUnitary.mem_unitary {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : W ∈ unitary _ := hW.1

/-- A multiplicative unitary satisfies the pentagon equation `IsPentagon W`. -/
theorem IsMultiplicativeUnitary.isPentagon {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : IsPentagon W := hW.2

/-- Left-inverse identity `W.adjoint ∘L W = 1` for a multiplicative unitary `W`. -/
theorem IsMultiplicativeUnitary.adjoint_comp_self
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    W.adjoint ∘L W = 1 := hW.1.1

/-- Right-inverse identity `W ∘L W.adjoint = 1` for a multiplicative unitary `W`. -/
theorem IsMultiplicativeUnitary.self_comp_adjoint
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    W ∘L W.adjoint = 1 := hW.1.2

/-- On a nontrivial inner product space `H`, every multiplicative unitary has operator norm `1`. -/
theorem IsMultiplicativeUnitary.norm_eq_one [Nontrivial H]
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    ‖W‖ = 1 := CStarRing.norm_coe_unitary ⟨W, hW.1⟩

/-- The identity operator on $H \mathbin{\widehat{\otimes}} H$ is a multiplicative unitary. -/
@[simp, grind .] theorem isMultiplicativeUnitary_id :
    IsMultiplicativeUnitary (.id 𝕜 (HilbertTensor 𝕜 H H)) := ⟨one_mem _, isPentagon_id⟩

/-- The multiplicative identity `1` on `HilbertTensor 𝕜 H H` is a multiplicative unitary. -/
@[simp, grind .] theorem isMultiplicativeUnitary_one :
    IsMultiplicativeUnitary (1 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :=
  isMultiplicativeUnitary_id

/-- Every linear isometric equivalence of $H \mathbin{\widehat{\otimes}} H$ defines a unitary
bounded operator. -/
@[simp, grind .] theorem toContinuousLinearMap_mem_unitary
    (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) :
    U.toLinearIsometry.toContinuousLinearMap ∈
      unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) := by
  rw [LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]
  exact (Unitary.linearIsometryEquiv.symm U).property

/-- A linear isometric equivalence of $H \mathbin{\widehat{\otimes}} H$ is a multiplicative unitary
if and only if its underlying bounded operator satisfies the pentagon equation. -/
@[simp, grind =] theorem isMultiplicativeUnitary_toContinuousLinearMap_iff
    (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) :
    IsMultiplicativeUnitary U.toLinearIsometry.toContinuousLinearMap ↔
      IsPentagon U.toLinearIsometry.toContinuousLinearMap :=
  ⟨IsMultiplicativeUnitary.isPentagon, fun h ↦ ⟨toContinuousLinearMap_mem_unitary U, h⟩⟩

/-- Transport of a multiplicative unitary across a linear isometric equivalence
$U \colon H \simeq_{\ell^2} H'$. -/
theorem IsMultiplicativeUnitary.congr {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W)
    (U : H ≃ₗᵢ[𝕜] H') :
    IsMultiplicativeUnitary ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L W ∘L
      (congrIsometry U U).symm.toLinearIsometry.toContinuousLinearMap) :=
  ⟨by simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply,
        ← LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry] using
      Unitary.map_mem (congrIsometry U U).conjStarAlgEquiv hW.1,
    hW.isPentagon.congr U⟩

/-- Invariance of `IsMultiplicativeUnitary` under conjugation by `congrIsometry U U`. -/
@[simp, grind =] theorem isMultiplicativeUnitary_congr_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) (U : H ≃ₗᵢ[𝕜] H') :
    IsMultiplicativeUnitary ((congrIsometry U U).toLinearIsometry.toContinuousLinearMap ∘L W ∘L
      (congrIsometry U.symm U.symm).toLinearIsometry.toContinuousLinearMap) ↔
      IsMultiplicativeUnitary W := by
  rw [← congrIsometry_symm U U]
  exact ⟨fun h ↦ congrIsometry_symm_conj U W ▸ h.congr U.symm, fun h ↦ h.congr U⟩

/-- First unitary reformulation of the pentagon equation: for unitary $W$,
$W_{12}\,W_{13}\,W_{23} = W_{23}\,W_{12} \iff W_{23}\,W_{12}\,W_{23}^* = W_{12}\,W_{13}$. -/
theorem isPentagon_iff_leg23_comp_leg12_comp_leg23_adjoint
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    IsPentagon W ↔
      (leg23 H W).comp ((leg12 H W).comp (leg23 H W.adjoint)) = (leg12 H W).comp (leg13 H W) := by
  have h1 : W.adjoint ∘L W = .id 𝕜 _ := hW.1
  have h2 : W ∘L W.adjoint = .id 𝕜 _ := hW.2
  rw [isPentagon_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc leg23 H W ∘L (leg12 H W ∘L leg23 H W.adjoint)
        = (leg23 H W ∘L leg12 H W) ∘L leg23 H W.adjoint := by rw [ContinuousLinearMap.comp_assoc]
      _ = leg12 H W ∘L (leg13 H W ∘L (leg23 H W ∘L leg23 H W.adjoint)) := by
            rw [← h]; simp only [ContinuousLinearMap.comp_assoc]
      _ = leg12 H W ∘L leg13 H W := by rw [← leg23_comp, h2, leg23_id, ContinuousLinearMap.comp_id]
  · calc leg12 H W ∘L (leg13 H W ∘L leg23 H W)
        = (leg12 H W ∘L leg13 H W) ∘L leg23 H W := by rw [ContinuousLinearMap.comp_assoc]
      _ = leg23 H W ∘L (leg12 H W ∘L (leg23 H W.adjoint ∘L leg23 H W)) := by
            rw [← h]; simp only [ContinuousLinearMap.comp_assoc]
      _ = leg23 H W ∘L leg12 H W := by rw [← leg23_comp, h1, leg23_id, ContinuousLinearMap.comp_id]

/-- Second unitary reformulation of the pentagon equation: for unitary $W$,
$W_{12}\,W_{13}\,W_{23} = W_{23}\,W_{12} \iff W_{12}^*\,W_{23}\,W_{12} = W_{13}\,W_{23}$. -/
theorem isPentagon_iff_leg12_adjoint_comp_leg23_comp_leg12
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H)) :
    IsPentagon W ↔
      (leg12 H W.adjoint).comp ((leg23 H W).comp (leg12 H W)) = (leg13 H W).comp (leg23 H W) := by
  have h1 : W.adjoint ∘L W = .id 𝕜 _ := hW.1
  have h2 : W ∘L W.adjoint = .id 𝕜 _ := hW.2
  rw [isPentagon_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc leg12 H W.adjoint ∘L (leg23 H W ∘L leg12 H W)
        = (leg12 H W.adjoint ∘L leg12 H W) ∘L (leg13 H W ∘L leg23 H W) := by
            rw [← h, ContinuousLinearMap.comp_assoc]
      _ = leg13 H W ∘L leg23 H W := by rw [← leg12_comp, h1, leg12_id, ContinuousLinearMap.id_comp]
  · calc leg12 H W ∘L (leg13 H W ∘L leg23 H W)
        = (leg12 H W ∘L leg12 H W.adjoint) ∘L (leg23 H W ∘L leg12 H W) := by
            rw [← h, ContinuousLinearMap.comp_assoc]
      _ = leg23 H W ∘L leg12 H W := by rw [← leg12_comp, h2, leg12_id, ContinuousLinearMap.id_comp]

/-- First unitary pentagon identity `W₂₃ ∘L (W₁₂ ∘L W₂₃*) = W₁₂ ∘L W₁₃` for a multiplicative
unitary `W`. -/
theorem IsMultiplicativeUnitary.leg23_comp_leg12_comp_leg23_adjoint
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    leg23 H W ∘L (leg12 H W ∘L leg23 H W.adjoint) = leg12 H W ∘L leg13 H W :=
  (isPentagon_iff_leg23_comp_leg12_comp_leg23_adjoint hW.mem_unitary).mp hW.isPentagon

/-- Second unitary pentagon identity `W₁₂* ∘L (W₂₃ ∘L W₁₂) = W₁₃ ∘L W₂₃` for a multiplicative
unitary `W`. -/
theorem IsMultiplicativeUnitary.leg12_adjoint_comp_leg23_comp_leg12
    {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H} (hW : IsMultiplicativeUnitary W) :
    leg12 H W.adjoint ∘L (leg23 H W ∘L leg12 H W) = leg13 H W ∘L leg23 H W :=
  (isPentagon_iff_leg12_adjoint_comp_leg23_comp_leg12 hW.mem_unitary).mp hW.isPentagon

/-- The flipped dual operator $\widehat{W} = \Sigma_{H, H} \circ W^* \circ \Sigma_{H, H}$ on
$H \mathbin{\widehat{\otimes}} H$. -/
noncomputable def dualFlip (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H :=
  (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap ∘L W.adjoint ∘L
    (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `HilbertTensor.dualFlip`. -/
theorem dualFlip_def (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    dualFlip W = (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap ∘L
      W.adjoint ∘L (commIsometry 𝕜 H H).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Isometric flipped dual equivalence $\widehat{U} = \Sigma_{H, H} \circ U^{-1} \circ
\Sigma_{H, H}$. -/
noncomputable def dualFlipEquiv (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) :
    HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H :=
  (commIsometry 𝕜 H H).symm.trans (U.symm.trans (commIsometry 𝕜 H H))

/-- Definitional unfolding of `HilbertTensor.dualFlipEquiv`. -/
theorem dualFlipEquiv_def (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) :
    dualFlipEquiv U = (commIsometry 𝕜 H H).symm.trans (U.symm.trans (commIsometry 𝕜 H H)) := by rfl

/-- The continuous linear map underlying `dualFlipEquiv U` is `dualFlip` of the operator of `U`. -/
theorem toContinuousLinearMap_dualFlipEquiv (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) :
    (dualFlipEquiv U).toLinearIsometry.toContinuousLinearMap =
      dualFlip U.toLinearIsometry.toContinuousLinearMap := by
  rw [dualFlip_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry U,
    LinearIsometryEquiv.adjoint_eq_symm]
  exact hom_ext fun x y ↦ by simp [dualFlipEquiv_def]

/-- Involutivity $\widehat{\widehat{W}} = W$ of the flipped dual operator. -/
@[simp, grind =] theorem dualFlip_dualFlip
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) : dualFlip (dualFlip W) = W := by
  rw [dualFlip_def, dualFlip_def,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry (commIsometry 𝕜 H H),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_commIsometry]
  exact hom_ext fun x y ↦ by simp

/-- Involutivity `dualFlipEquiv (dualFlipEquiv U) = U` of the isometric flipped dual. -/
@[simp, grind =] theorem dualFlipEquiv_dualFlipEquiv
    (U : HilbertTensor 𝕜 H H ≃ₗᵢ[𝕜] HilbertTensor 𝕜 H H) : dualFlipEquiv (dualFlipEquiv U) = U :=
  isometryEquiv_ext fun x y ↦ by simp [dualFlipEquiv_def]

/-- Compatibility `(dualFlip W).adjoint = dualFlip W.adjoint` with the Hilbert-space adjoint. -/
@[simp, grind =] theorem adjoint_dualFlip (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    (dualFlip W).adjoint = dualFlip W.adjoint := by
  rw [dualFlip_def, dualFlip_def,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry (commIsometry 𝕜 H H),
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_commIsometry, ContinuousLinearMap.comp_assoc]

/-- The flipped dual of `.id 𝕜 (HilbertTensor 𝕜 H H)` is `.id 𝕜 (HilbertTensor 𝕜 H H)`. -/
@[simp, grind =] theorem dualFlip_id :
    dualFlip (.id 𝕜 (HilbertTensor 𝕜 H H)) = .id 𝕜 (HilbertTensor 𝕜 H H) :=
  hom_ext fun x y ↦ by simp [dualFlip_def, ContinuousLinearMap.adjoint_id]

/-- The flipped dual of the identity operator `1` is `1`. -/
theorem dualFlip_one : dualFlip (1 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) = 1 :=
  dualFlip_id

/-- The flipped dual of the zero operator `0` is `0`. -/
@[simp, grind =] theorem dualFlip_zero :
    dualFlip (0 : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) = 0 := by simp [dualFlip_def]

/-- `dualFlip W` is unitary if and only if `W` is unitary. -/
@[simp, grind =] theorem dualFlip_mem_unitary_iff
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    dualFlip W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) ↔
      W ∈ unitary (HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) := by
  have hmp : ∀ T : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H,
      T ∈ unitary _ → dualFlip T ∈ unitary _ := fun T hT ↦ by
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply, commIsometry_symm,
      ContinuousLinearMap.star_eq_adjoint,
      ← LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry, ← dualFlip_def] using
      Unitary.map_mem (commIsometry 𝕜 H H).conjStarAlgEquiv (Unitary.star_mem hT)
  exact ⟨fun h ↦ dualFlip_dualFlip W ▸ hmp (dualFlip W) h, hmp W⟩

/-- Characterization of the pentagon equation for $\widehat{W}$ in terms of $W^*$. -/
theorem isPentagon_dualFlip_iff_adjoint (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsPentagon (dualFlip W) ↔ leg23 H W.adjoint ∘L (leg13 H W.adjoint ∘L leg12 H W.adjoint) =
      leg12 H W.adjoint ∘L leg23 H W.adjoint := by
  rw [isPentagon_iff, dualFlip_def, ← swap13_conj_leg23, ← swap13_conj_leg13, ← swap13_conj_leg12]
  refine ⟨fun h ↦ hom_ext_threefold fun x y z ↦ (swap13 𝕜 H H H).injective ?_,
    fun h ↦ hom_ext_threefold fun x y z ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, swap13_symm, swap13_swap13] using
      DFunLike.congr_fun h (swap13 𝕜 H H H (tmul 𝕜 x (tmul 𝕜 y z)))
  · simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, swap13_symm, swap13_swap13] using
      congrArg (swap13 𝕜 H H H)
        (DFunLike.congr_fun h ((swap13 𝕜 H H H).symm (tmul 𝕜 x (tmul 𝕜 y z))))

/-- `dualFlip W` satisfies the pentagon equation if and only if `W` does. -/
@[simp, grind =] theorem isPentagon_dualFlip_iff
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsPentagon (dualFlip W) ↔ IsPentagon W := by
  rw [isPentagon_dualFlip_iff_adjoint, isPentagon_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [ContinuousLinearMap.adjoint_comp, adjoint_leg12, adjoint_leg13, adjoint_leg23,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] using
      congrArg ContinuousLinearMap.adjoint h
  · simpa only [ContinuousLinearMap.adjoint_comp, adjoint_leg12, adjoint_leg13, adjoint_leg23,
      ContinuousLinearMap.comp_assoc] using congrArg ContinuousLinearMap.adjoint h

/-- Duality theorem: $\widehat{W} = \Sigma_{H, H}\,W^*\,\Sigma_{H, H}$ is a multiplicative unitary
if and only if $W$ is a multiplicative unitary. -/
@[simp, grind =] theorem isMultiplicativeUnitary_dualFlip_iff
    (W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H) :
    IsMultiplicativeUnitary (dualFlip W) ↔ IsMultiplicativeUnitary W := by
  rw [isMultiplicativeUnitary_iff, isMultiplicativeUnitary_iff, dualFlip_mem_unitary_iff,
    isPentagon_dualFlip_iff]

/-- The flipped dual `dualFlip W` of a multiplicative unitary `W` is a multiplicative unitary. -/
theorem IsMultiplicativeUnitary.dualFlip {W : HilbertTensor 𝕜 H H →L[𝕜] HilbertTensor 𝕜 H H}
    (hW : IsMultiplicativeUnitary W) : IsMultiplicativeUnitary (dualFlip W) :=
  (isMultiplicativeUnitary_dualFlip_iff W).mpr hW
end PentagonAndMultiplicativeUnitary

end HilbertTensor
