module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

/-!
# Sweedler Leg Placements and Threefold Swap Isometries

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module defines the threefold swap isometric
equivalences `swap12`, `swap23`, and `swap13`, the Sweedler leg placements `leg12`, `leg23`, and
`leg13` (together with their isometric and unital `⋆`-algebra homomorphism versions) on
right-associated threefold completed Hilbert tensor products
`HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)`, and establishes contractivity, pure-tensor and
factorizable evaluations, swap presentations, `swap13` leg conjugation, and disjoint-leg
commutativity.

## Main declarations

* `HilbertTensor.swap12`, `HilbertTensor.swap23`, `HilbertTensor.swap13`: threefold $(1, 2)$,
  $(2, 3)$, and $(1, 3)$-order-reversal isometric equivalences on right-associated threefold
  completed tensor products.
* `HilbertTensor.leg12`, `HilbertTensor.leg23`, `HilbertTensor.leg13`,
  `HilbertTensor.leg12_tmul`, `HilbertTensor.leg23_tmul`, `HilbertTensor.leg13_tmul`,
  `HilbertTensor.leg13_eq_swap12_conj`: Sweedler leg placements, pure-tensor evaluations, and the
  alternative $(1, 2)$-swap presentation of `leg13`.
* `HilbertTensor.leg12Isometry`, `HilbertTensor.leg23Isometry`, `HilbertTensor.leg13Isometry`,
  `HilbertTensor.leg12StarAlgHom`, `HilbertTensor.leg23StarAlgHom`,
  `HilbertTensor.leg13StarAlgHom`: isometric leg equivalences and bundled contractive unital
  `⋆`-algebra homomorphisms.
* `HilbertTensor.norm_leg12_le`, `HilbertTensor.norm_leg23_le`, `HilbertTensor.norm_leg13_le`,
  `HilbertTensor.leg12_mapL`, `HilbertTensor.leg23_mapL`, `HilbertTensor.leg13_mapL`,
  `HilbertTensor.swap13_conj_leg12`, `HilbertTensor.swap13_conj_leg23`,
  `HilbertTensor.swap13_conj_leg13`, `HilbertTensor.leg12_mapL_id_comm_leg23`,
  `HilbertTensor.leg23_id_mapL_comm_leg12`, `HilbertTensor.leg23_mapL_id_comm_leg13`:
  contractivity, factorizable leg evaluations, `swap13` leg conjugation, and disjoint-leg
  commutativity.
-/

public section

namespace HilbertTensor

/-! ### Threefold swap isometric equivalences -/

section SwapsAndLegs
variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
variable (𝕜 E F G) in
/-- Threefold $(1, 2)$-swap isometric equivalence $\tau_{12}$. -/
noncomputable def swap12 :
    HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F (HilbertTensor 𝕜 E G) :=
  (assocIsometry 𝕜 E F G).symm.trans
    ((congrIsometry (commIsometry 𝕜 E F) (.refl 𝕜 G)).trans (assocIsometry 𝕜 F E G))

/-- Definitional unfolding of `swap12` via `assocIsometry` and `commIsometry`. -/
theorem swap12_def : swap12 𝕜 E F G = (assocIsometry 𝕜 E F G).symm.trans
    ((congrIsometry (commIsometry 𝕜 E F) (.refl 𝕜 G)).trans (assocIsometry 𝕜 F E G)) := by rfl

/-- Action of `swap12` on right-associated completed pure tensors. -/
@[simp, grind =] theorem swap12_tmul (x : E) (y : F) (z : G) :
    swap12 𝕜 E F G (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 y (tmul 𝕜 x z) := by simp [swap12_def]

/-- The inverse of `swap12 𝕜 E F G` is `swap12 𝕜 F E G`. -/
@[simp, grind =] theorem swap12_symm : (swap12 𝕜 E F G).symm = swap12 𝕜 F E G :=
  isometryEquiv_ext_threefold fun y x z ↦ (swap12 𝕜 E F G).injective (by simp)

/-- Composition of `swap12 𝕜 E F G` with `swap12 𝕜 F E G` is the identity equivalence. -/
@[simp, grind =] theorem swap12_trans_swap12 :
    (swap12 𝕜 E F G).trans (swap12 𝕜 F E G) = .refl 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  isometryEquiv_ext_threefold fun x y z ↦ by simp

/-- Pointwise involutivity of `swap12`. -/
@[simp, grind =] theorem swap12_swap12 (w : HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :
    swap12 𝕜 F E G (swap12 𝕜 E F G w) = w := DFunLike.congr_fun swap12_trans_swap12 w

variable (𝕜 E F G) in
/-- Threefold $(2, 3)$-swap isometric equivalence $\tau_{23}$. -/
noncomputable def swap23 :
    HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 G F) :=
  congrIsometry (.refl 𝕜 E) (commIsometry 𝕜 F G)

/-- Definitional unfolding of `swap23` as `congrIsometry (.refl 𝕜 E) (commIsometry 𝕜 F G)`. -/
theorem swap23_def : swap23 𝕜 E F G = congrIsometry (.refl 𝕜 E) (commIsometry 𝕜 F G) := by rfl

/-- Action of `swap23` on right-associated completed pure tensors. -/
@[simp, grind =] theorem swap23_tmul (x : E) (y : F) (z : G) :
    swap23 𝕜 E F G (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 x (tmul 𝕜 z y) := by simp [swap23_def]

/-- The inverse of `swap23 𝕜 E F G` is `swap23 𝕜 E G F`. -/
@[simp, grind =] theorem swap23_symm : (swap23 𝕜 E F G).symm = swap23 𝕜 E G F :=
  isometryEquiv_ext_threefold fun x z y ↦ (swap23 𝕜 E F G).injective (by simp)

/-- Composition of `swap23 𝕜 E F G` with `swap23 𝕜 E G F` is the identity equivalence. -/
@[simp, grind =] theorem swap23_trans_swap23 :
    (swap23 𝕜 E F G).trans (swap23 𝕜 E G F) = .refl 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  isometryEquiv_ext_threefold fun x y z ↦ by simp

/-- Pointwise involutivity of `swap23`. -/
@[simp, grind =] theorem swap23_swap23 (w : HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :
    swap23 𝕜 E G F (swap23 𝕜 E F G w) = w := DFunLike.congr_fun swap23_trans_swap23 w

variable (𝕜 E F G) in
/-- Threefold $(1, 3)$-order-reversal isometric equivalence $P_{13} = \tau_{23} \circ \tau_{12}
\circ \tau_{23}$ sending $x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z) \mapsto
z \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} x)$. -/
noncomputable def swap13 :
    HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 G (HilbertTensor 𝕜 F E) :=
  (swap23 𝕜 E F G).trans ((swap12 𝕜 E G F).trans (swap23 𝕜 G E F))

/-- Definitional unfolding of `swap13` as the braid composition `swap23`, `swap12`, `swap23`. -/
theorem swap13_def : swap13 𝕜 E F G =
    (swap23 𝕜 E F G).trans ((swap12 𝕜 E G F).trans (swap23 𝕜 G E F)) := by rfl

/-- Action of `swap13` on right-associated completed pure tensors. -/
@[simp, grind =] theorem swap13_tmul (x : E) (y : F) (z : G) :
    swap13 𝕜 E F G (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 z (tmul 𝕜 y x) := by simp [swap13_def]

/-- The inverse of `swap13 𝕜 E F G` is `swap13 𝕜 G F E`. -/
@[simp, grind =] theorem swap13_symm : (swap13 𝕜 E F G).symm = swap13 𝕜 G F E :=
  isometryEquiv_ext_threefold fun z y x ↦ (swap13 𝕜 E F G).injective (by simp)

/-- Composition of `swap13 𝕜 E F G` with `swap13 𝕜 G F E` is the identity equivalence. -/
@[simp, grind =] theorem swap13_trans_swap13 :
    (swap13 𝕜 E F G).trans (swap13 𝕜 G F E) = .refl 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  isometryEquiv_ext_threefold fun x y z ↦ by simp

/-- Pointwise involutivity of `swap13`. -/
@[simp, grind =] theorem swap13_swap13 (w : HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :
    swap13 𝕜 G F E (swap13 𝕜 E F G w) = w := DFunLike.congr_fun swap13_trans_swap13 w
end SwapsAndLegs

/-! ### Sweedler leg placement definitions -/

section Leg12Defs
variable {𝕜 E₁ E₂ F₁ F₂ : Type*} (G : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- Sweedler $(1, 2)$-leg placement $A_{12} = \alpha \circ (A \mathbin{\widehat{\otimes}}
\mathrm{id}_G) \circ \alpha^{-1}$. -/
noncomputable def leg12 (A : HilbertTensor 𝕜 E₁ F₁ →L[𝕜] HilbertTensor 𝕜 E₂ F₂) :
    HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F₁ G) →L[𝕜] HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F₂ G) :=
  (assocIsometry 𝕜 E₂ F₂ G).toLinearIsometry.toContinuousLinearMap ∘L mapL A (.id 𝕜 G) ∘L
    (assocIsometry 𝕜 E₁ F₁ G).symm.toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `leg12 G A` via `assocIsometry` and `mapL A (.id 𝕜 G)`. -/
theorem leg12_def (A : HilbertTensor 𝕜 E₁ F₁ →L[𝕜] HilbertTensor 𝕜 E₂ F₂) : leg12 G A =
    (assocIsometry 𝕜 E₂ F₂ G).toLinearIsometry.toContinuousLinearMap ∘L mapL A (.id 𝕜 G) ∘L
      (assocIsometry 𝕜 E₁ F₁ G).symm.toLinearIsometry.toContinuousLinearMap := by rfl

variable {G} in
/-- Pure-tensor evaluation of $A_{12}$ on
$x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z)$ via the completed associator. -/
theorem leg12_tmul (A : HilbertTensor 𝕜 E₁ F₁ →L[𝕜] HilbertTensor 𝕜 E₂ F₂)
    (x : E₁) (y : F₁) (z : G) :
    leg12 G A (tmul 𝕜 x (tmul 𝕜 y z)) = assocIsometry 𝕜 E₂ F₂ G (tmul 𝕜 (A (tmul 𝕜 x y)) z) := by
  simp [leg12_def]

/-- Isometric Sweedler $(1, 2)$-leg equivalence $U_{12}$. -/
noncomputable def leg12Isometry (U : HilbertTensor 𝕜 E₁ F₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ F₂) :
    HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F₁ G) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F₂ G) :=
  (assocIsometry 𝕜 E₁ F₁ G).symm.trans
    ((congrIsometry U (.refl 𝕜 G)).trans (assocIsometry 𝕜 E₂ F₂ G))

/-- Definitional unfolding of `leg12Isometry G U` via `assocIsometry` and `congrIsometry`. -/
theorem leg12Isometry_def (U : HilbertTensor 𝕜 E₁ F₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ F₂) :
    leg12Isometry G U = (assocIsometry 𝕜 E₁ F₁ G).symm.trans
      ((congrIsometry U (.refl 𝕜 G)).trans (assocIsometry 𝕜 E₂ F₂ G)) := by rfl
end Leg12Defs

section Leg23Defs
variable {𝕜 F₁ F₂ G₁ G₂ : Type*} (E : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁] [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
  [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
/-- Sweedler $(2, 3)$-leg placement $B_{23} = \mathrm{id}_E \mathbin{\widehat{\otimes}} B$. -/
noncomputable def leg23 (B : HilbertTensor 𝕜 F₁ G₁ →L[𝕜] HilbertTensor 𝕜 F₂ G₂) :
    HilbertTensor 𝕜 E (HilbertTensor 𝕜 F₁ G₁) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F₂ G₂) :=
  mapL (.id 𝕜 E) B

/-- Definitional unfolding of `leg23 E B` as `mapL (.id 𝕜 E) B`. -/
theorem leg23_def (B : HilbertTensor 𝕜 F₁ G₁ →L[𝕜] HilbertTensor 𝕜 F₂ G₂) :
    leg23 E B = mapL (.id 𝕜 E) B := by rfl

variable {E} in
/-- Pure-tensor evaluation of $B_{23}$ on $x \mathbin{\widehat{\otimes}} w$. -/
@[simp, grind =] theorem leg23_tmul (B : HilbertTensor 𝕜 F₁ G₁ →L[𝕜] HilbertTensor 𝕜 F₂ G₂)
    (x : E) (w : HilbertTensor 𝕜 F₁ G₁) : leg23 E B (tmul 𝕜 x w) = tmul 𝕜 x (B w) := by
  simp [leg23_def]

/-- Isometric Sweedler $(2, 3)$-leg equivalence $V_{23}$. -/
noncomputable def leg23Isometry (V : HilbertTensor 𝕜 F₁ G₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F₂ G₂) :
    HilbertTensor 𝕜 E (HilbertTensor 𝕜 F₁ G₁) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F₂ G₂) :=
  congrIsometry (.refl 𝕜 E) V

/-- Definitional unfolding of `leg23Isometry E V` as `congrIsometry (.refl 𝕜 E) V`. -/
theorem leg23Isometry_def (V : HilbertTensor 𝕜 F₁ G₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F₂ G₂) :
    leg23Isometry E V = congrIsometry (.refl 𝕜 E) V := by rfl
end Leg23Defs

section Leg13Defs
variable {𝕜 E₁ E₂ G₁ G₂ : Type*} (F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
/-- Sweedler $(1, 3)$-leg placement $C_{13} = \tau_{23}^{-1} \circ C_{12} \circ \tau_{23}$. -/
noncomputable def leg13 (C : HilbertTensor 𝕜 E₁ G₁ →L[𝕜] HilbertTensor 𝕜 E₂ G₂) :
    HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F G₁) →L[𝕜] HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F G₂) :=
  (swap23 𝕜 E₂ F G₂).symm.toLinearIsometry.toContinuousLinearMap ∘L leg12 F C ∘L
    (swap23 𝕜 E₁ F G₁).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `leg13 F C` via `swap23` and `leg12 F C`. -/
theorem leg13_def (C : HilbertTensor 𝕜 E₁ G₁ →L[𝕜] HilbertTensor 𝕜 E₂ G₂) : leg13 F C =
    (swap23 𝕜 E₂ F G₂).symm.toLinearIsometry.toContinuousLinearMap ∘L leg12 F C ∘L
      (swap23 𝕜 E₁ F G₁).toLinearIsometry.toContinuousLinearMap := by rfl

variable {F} in
/-- Pure-tensor evaluation of $C_{13}$ on
$x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z)$ via `swap23` and `leg12`. -/
theorem leg13_tmul (C : HilbertTensor 𝕜 E₁ G₁ →L[𝕜] HilbertTensor 𝕜 E₂ G₂)
    (x : E₁) (y : F) (z : G₁) :
    leg13 F C (tmul 𝕜 x (tmul 𝕜 y z)) =
      swap23 𝕜 E₂ G₂ F (leg12 F C (tmul 𝕜 x (tmul 𝕜 z y))) := by
  simp [leg13_def]

/-- Alternative $(1, 2)$-swap presentation $C_{13} = \tau_{12}^{-1} \circ
(\mathrm{id}_F \mathbin{\widehat{\otimes}} C) \circ \tau_{12}$. -/
theorem leg13_eq_swap12_conj (C : HilbertTensor 𝕜 E₁ G₁ →L[𝕜] HilbertTensor 𝕜 E₂ G₂) : leg13 F C =
    (swap12 𝕜 E₂ F G₂).symm.toLinearIsometry.toContinuousLinearMap ∘L mapL (.id 𝕜 F) C ∘L
      (swap12 𝕜 E₁ F G₁).toLinearIsometry.toContinuousLinearMap := by
  have hψ : (swap12 𝕜 E₂ F G₂).toLinearIsometry.toContinuousLinearMap ∘L
        (swap23 𝕜 E₂ F G₂).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (assocIsometry 𝕜 E₂ G₂ F).toLinearIsometry.toContinuousLinearMap =
      (commIsometry 𝕜 (HilbertTensor 𝕜 E₂ G₂) F).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold_left fun x z y ↦ by simp
  refine hom_ext_threefold fun x y z ↦ (swap12 𝕜 E₂ F G₂).injective ?_
  have h1 := DFunLike.congr_fun hψ (tmul 𝕜 (C (tmul 𝕜 x z)) y)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, commIsometry_tmul] at h1
  rw [leg13_def, leg12_def]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap23_tmul, assocIsometry_symm_tmul, mapL_tmul,
    ContinuousLinearMap.id_apply, swap12_tmul, LinearIsometryEquiv.apply_symm_apply] using h1

/-- Isometric Sweedler $(1, 3)$-leg equivalence $W_{13}$. -/
noncomputable def leg13Isometry (W : HilbertTensor 𝕜 E₁ G₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ G₂) :
    HilbertTensor 𝕜 E₁ (HilbertTensor 𝕜 F G₁) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ (HilbertTensor 𝕜 F G₂) :=
  (swap23 𝕜 E₁ F G₁).trans ((leg12Isometry F W).trans (swap23 𝕜 E₂ F G₂).symm)

/-- Definitional unfolding of `leg13Isometry F W` via `swap23` and `leg12Isometry`. -/
theorem leg13Isometry_def (W : HilbertTensor 𝕜 E₁ G₁ ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E₂ G₂) :
    leg13Isometry F W = (swap23 𝕜 E₁ F G₁).trans
      ((leg12Isometry F W).trans (swap23 𝕜 E₂ F G₂).symm) := by rfl
end Leg13Defs

/-! ### Leg calculus, `⋆`-algebra homomorphisms, swap conjugation, and commutativity -/

section LegCalculus
variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- As a continuous linear map, `leg12Isometry G U` coincides with `leg12 G U`. -/
theorem toContinuousLinearMap_leg12Isometry
    (U : HilbertTensor 𝕜 E F ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E F) :
    (leg12Isometry G U :
      HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) =
      leg12 G (U : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :=
  hom_ext_threefold fun x y z ↦ by simp [leg12Isometry_def, leg12_def]

/-- As a continuous linear map, `leg23Isometry E V` coincides with `leg23 E V`. -/
theorem toContinuousLinearMap_leg23Isometry
    (V : HilbertTensor 𝕜 F G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F G) :
    (leg23Isometry E V :
      HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) =
      leg23 E (V : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :=
  hom_ext_threefold fun x y z ↦ by simp [leg23Isometry_def, leg23_def]

/-- As a continuous linear map, `leg13Isometry F W` coincides with `leg13 F W`. -/
theorem toContinuousLinearMap_leg13Isometry
    (W : HilbertTensor 𝕜 E G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E G) :
    (leg13Isometry F W :
      HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) =
      leg13 F (W : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :=
  hom_ext_threefold fun x y z ↦ by simp [leg13Isometry_def, leg12Isometry_def, leg13_def, leg12_def]

/-- The inverse of `leg12Isometry G U` is `leg12Isometry G U.symm`. -/
@[simp, grind =] theorem leg12Isometry_symm (U : HilbertTensor 𝕜 E F ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E F) :
    (leg12Isometry G U).symm = leg12Isometry G U.symm :=
  isometryEquiv_ext_threefold fun x y z ↦
    (leg12Isometry G U).injective (by simp [leg12Isometry_def])

/-- The inverse of `leg23Isometry E V` is `leg23Isometry E V.symm`. -/
@[simp, grind =] theorem leg23Isometry_symm (V : HilbertTensor 𝕜 F G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 F G) :
    (leg23Isometry E V).symm = leg23Isometry E V.symm :=
  isometryEquiv_ext_threefold fun x y z ↦
    (leg23Isometry E V).injective (by simp [leg23Isometry_def])

/-- The inverse of `leg13Isometry F W` is `leg13Isometry F W.symm`. -/
@[simp, grind =] theorem leg13Isometry_symm (W : HilbertTensor 𝕜 E G ≃ₗᵢ[𝕜] HilbertTensor 𝕜 E G) :
    (leg13Isometry F W).symm = leg13Isometry F W.symm :=
  isometryEquiv_ext_threefold fun x y z ↦
    (leg13Isometry F W).injective (by simp [leg13Isometry_def, leg12Isometry_def])

/-- Contractivity $\|A_{12}\| \le \|A\|$ of the $(1, 2)$-leg placement. -/
theorem norm_leg12_le {E₁ F₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    (A : HilbertTensor 𝕜 E₁ F₁ →L[𝕜] HilbertTensor 𝕜 E₂ F₂) : ‖leg12 G A‖ ≤ ‖A‖ := by
  rw [leg12_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact (norm_mapL_le A (.id 𝕜 G)).trans <|
    (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg A)).trans
      (mul_one ‖A‖).le

/-- Contractivity $\|B_{23}\| \le \|B\|$ of the $(2, 3)$-leg placement. -/
theorem norm_leg23_le {F₁ G₁ F₂ G₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    (B : HilbertTensor 𝕜 F₁ G₁ →L[𝕜] HilbertTensor 𝕜 F₂ G₂) : ‖leg23 E B‖ ≤ ‖B‖ :=
  (norm_mapL_le (.id 𝕜 E) B).trans <|
    (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg B)).trans
      (one_mul ‖B‖).le

/-- Contractivity $\|C_{13}\| \le \|C\|$ of the $(1, 3)$-leg placement. -/
theorem norm_leg13_le {E₁ G₁ E₂ G₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    (C : HilbertTensor 𝕜 E₁ G₁ →L[𝕜] HilbertTensor 𝕜 E₂ G₂) : ‖leg13 F C‖ ≤ ‖C‖ := by
  rw [leg13_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact norm_leg12_le C

variable (𝕜 E F G) in
/-- Bundled unital `⋆`-algebra homomorphism $A \mapsto A_{12}$. -/
noncomputable def leg12StarAlgHom :
    (HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) →⋆ₐ[𝕜]
      (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  (assocIsometry 𝕜 E F G).conjStarAlgEquiv.toStarAlgHom.comp
    (includeLeftStarAlgHom 𝕜 (HilbertTensor 𝕜 E F) G)

/-- Evaluation of `leg12StarAlgHom 𝕜 E F G` at `A` is `leg12 G A`. -/
@[simp, grind =] theorem leg12StarAlgHom_apply
    (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg12StarAlgHom 𝕜 E F G A = leg12 G A := by
  rw [leg12StarAlgHom, StarAlgHom.comp_apply, includeLeftStarAlgHom_apply, leg12_def,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]
  rfl

variable (𝕜 E F G) in
/-- Bundled unital `⋆`-algebra homomorphism $B \mapsto B_{23}$. -/
noncomputable def leg23StarAlgHom :
    (HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) →⋆ₐ[𝕜]
      (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  includeRightStarAlgHom 𝕜 E (HilbertTensor 𝕜 F G)

/-- Evaluation of `leg23StarAlgHom 𝕜 E F G` at `B` is `leg23 E B`. -/
@[simp, grind =] theorem leg23StarAlgHom_apply
    (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg23StarAlgHom 𝕜 E F G B = leg23 E B := by
  rw [leg23StarAlgHom, includeRightStarAlgHom_apply, leg23_def]

variable (𝕜 E F G) in
/-- Bundled unital `⋆`-algebra homomorphism $C \mapsto C_{13}$. -/
noncomputable def leg13StarAlgHom :
    (HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) →⋆ₐ[𝕜]
      (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G) →L[𝕜] HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  (swap23 𝕜 E F G).symm.conjStarAlgEquiv.toStarAlgHom.comp (leg12StarAlgHom 𝕜 E G F)

/-- Evaluation of `leg13StarAlgHom 𝕜 E F G` at `C` is `leg13 F C`. -/
@[simp, grind =] theorem leg13StarAlgHom_apply
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg13StarAlgHom 𝕜 E F G C = leg13 F C := by
  rw [leg13StarAlgHom, StarAlgHom.comp_apply, leg12StarAlgHom_apply, leg13_def,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]
  rfl

/-- The $(1, 2)$-leg placement of the zero operator is zero. -/
@[simp, grind =] theorem leg12_zero :
    leg12 G (0 : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) = 0 := by
  simpa only [leg12StarAlgHom_apply] using map_zero (leg12StarAlgHom 𝕜 E F G)

/-- The $(2, 3)$-leg placement of the zero operator is zero. -/
@[simp, grind =] theorem leg23_zero :
    leg23 E (0 : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) = 0 := by simp [leg23_def]

/-- The $(1, 3)$-leg placement of the zero operator is zero. -/
@[simp, grind =] theorem leg13_zero :
    leg13 F (0 : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) = 0 := by
  simpa only [leg13StarAlgHom_apply] using map_zero (leg13StarAlgHom 𝕜 E F G)

/-- The $(1, 2)$-leg placement of the identity operator is the identity operator. -/
@[simp, grind =] theorem leg12_id :
    leg12 G (.id 𝕜 (HilbertTensor 𝕜 E F)) = .id 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) := by
  simpa only [leg12StarAlgHom_apply, ContinuousLinearMap.one_def] using
    map_one (leg12StarAlgHom 𝕜 E F G)

/-- The $(2, 3)$-leg placement of the identity operator is the identity operator. -/
@[simp, grind =] theorem leg23_id :
    leg23 E (.id 𝕜 (HilbertTensor 𝕜 F G)) = .id 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) :=
  mapL_id_id

/-- The $(1, 3)$-leg placement of the identity operator is the identity operator. -/
@[simp, grind =] theorem leg13_id :
    leg13 F (.id 𝕜 (HilbertTensor 𝕜 E G)) = .id 𝕜 (HilbertTensor 𝕜 E (HilbertTensor 𝕜 F G)) := by
  simpa only [leg13StarAlgHom_apply, ContinuousLinearMap.one_def] using
    map_one (leg13StarAlgHom 𝕜 E F G)

/-- Multiplicative-unit form of `leg12_id`: `leg12 G 1 = 1`. -/
theorem leg12_one : leg12 G (1 : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) = 1 := leg12_id

/-- Multiplicative-unit form of `leg23_id`: `leg23 E 1 = 1`. -/
theorem leg23_one : leg23 E (1 : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) = 1 := leg23_id

/-- Multiplicative-unit form of `leg13_id`: `leg13 F 1 = 1`. -/
theorem leg13_one : leg13 F (1 : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) = 1 := leg13_id

/-- Additivity of the $(1, 2)$-leg placement `leg12`. -/
@[simp, grind =] theorem leg12_add (A₁ A₂ : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg12 G (A₁ + A₂) = leg12 G A₁ + leg12 G A₂ := by
  simpa only [leg12StarAlgHom_apply] using map_add (leg12StarAlgHom 𝕜 E F G) A₁ A₂

/-- Additivity of the $(2, 3)$-leg placement `leg23`. -/
@[simp, grind =] theorem leg23_add (B₁ B₂ : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg23 E (B₁ + B₂) = leg23 E B₁ + leg23 E B₂ := mapL_add_right _ B₁ B₂

/-- Additivity of the $(1, 3)$-leg placement `leg13`. -/
@[simp, grind =] theorem leg13_add (C₁ C₂ : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg13 F (C₁ + C₂) = leg13 F C₁ + leg13 F C₂ := by
  simpa only [leg13StarAlgHom_apply] using map_add (leg13StarAlgHom 𝕜 E F G) C₁ C₂

/-- Scalar homogeneity of the $(1, 2)$-leg placement `leg12`. -/
@[simp, grind =] theorem leg12_smul (c : 𝕜) (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg12 G (c • A) = c • leg12 G A := by
  simpa only [leg12StarAlgHom_apply] using map_smul (leg12StarAlgHom 𝕜 E F G) c A

/-- Scalar homogeneity of the $(2, 3)$-leg placement `leg23`. -/
@[simp, grind =] theorem leg23_smul (c : 𝕜) (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg23 E (c • B) = c • leg23 E B := mapL_smul_right c _ B

/-- Scalar homogeneity of the $(1, 3)$-leg placement `leg13`. -/
@[simp, grind =] theorem leg13_smul (c : 𝕜) (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg13 F (c • C) = c • leg13 F C := by
  simpa only [leg13StarAlgHom_apply] using map_smul (leg13StarAlgHom 𝕜 E F G) c C

/-- Compatibility of `leg12` with operator composition. -/
@[simp, grind =] theorem leg12_comp (A₁ A₂ : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg12 G (A₁ ∘L A₂) = leg12 G A₁ ∘L leg12 G A₂ := by
  simpa only [leg12StarAlgHom_apply, ContinuousLinearMap.mul_def] using
    map_mul (leg12StarAlgHom 𝕜 E F G) A₁ A₂

/-- Compatibility of `leg23` with operator composition. -/
@[simp, grind =] theorem leg23_comp (B₁ B₂ : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg23 E (B₁ ∘L B₂) = leg23 E B₁ ∘L leg23 E B₂ := by
  rw [leg23_def, leg23_def, leg23_def, ← mapL_comp, ContinuousLinearMap.id_comp]

/-- Compatibility of `leg13` with operator composition. -/
@[simp, grind =] theorem leg13_comp (C₁ C₂ : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg13 F (C₁ ∘L C₂) = leg13 F C₁ ∘L leg13 F C₂ := by
  simpa only [leg13StarAlgHom_apply, ContinuousLinearMap.mul_def] using
    map_mul (leg13StarAlgHom 𝕜 E F G) C₁ C₂

/-- Multiplicative form of `leg12_comp` for endomorphisms. -/
theorem leg12_mul (A₁ A₂ : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg12 G (A₁ * A₂) = leg12 G A₁ * leg12 G A₂ := leg12_comp A₁ A₂

/-- Multiplicative form of `leg23_comp` for endomorphisms. -/
theorem leg23_mul (B₁ B₂ : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg23 E (B₁ * B₂) = leg23 E B₁ * leg23 E B₂ := leg23_comp B₁ B₂

/-- Multiplicative form of `leg13_comp` for endomorphisms. -/
theorem leg13_mul (C₁ C₂ : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg13 F (C₁ * C₂) = leg13 F C₁ * leg13 F C₂ := leg13_comp C₁ C₂

/-- Hilbert-space adjoint compatibility of `leg12`. -/
@[simp, grind =] theorem adjoint_leg12 (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    (leg12 G A).adjoint = leg12 G A.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint, ← leg12StarAlgHom_apply] using
    (map_star (leg12StarAlgHom 𝕜 E F G) A).symm

/-- Hilbert-space adjoint compatibility of `leg23`. -/
@[simp, grind =] theorem adjoint_leg23 (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    (leg23 E B).adjoint = leg23 E B.adjoint := by rw [leg23_def, leg23_def, adjoint_mapL_id_left]

/-- Hilbert-space adjoint compatibility of `leg13`. -/
@[simp, grind =] theorem adjoint_leg13 (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    (leg13 F C).adjoint = leg13 F C.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint, ← leg13StarAlgHom_apply] using
    (map_star (leg13StarAlgHom 𝕜 E F G) C).symm

/-- Involution (`star`) compatibility of `leg12`. -/
@[simp, grind =] theorem star_leg12 (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    star (leg12 G A) = leg12 G (star A) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_leg12]

/-- Involution (`star`) compatibility of `leg23`. -/
@[simp, grind =] theorem star_leg23 (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    star (leg23 E B) = leg23 E (star B) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_leg23]

/-- Involution (`star`) compatibility of `leg13`. -/
@[simp, grind =] theorem star_leg13 (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    star (leg13 F C) = leg13 F (star C) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_leg13]

/-- Factorizable $(1, 2)$-leg operator identity $(S \mathbin{\widehat{\otimes}} T)_{12} =
S \mathbin{\widehat{\otimes}} (T \mathbin{\widehat{\otimes}} \mathrm{id}_G)$. -/
theorem leg12_mapL (S : E →L[𝕜] E) (T : F →L[𝕜] F) :
    leg12 G (mapL S T) = mapL S (mapL T (.id 𝕜 G)) :=
  hom_ext_threefold fun x y z ↦ by simp [leg12_def]

/-- Factorizable $(2, 3)$-leg operator identity $(T \mathbin{\widehat{\otimes}} R)_{23} =
\mathrm{id}_E \mathbin{\widehat{\otimes}} (T \mathbin{\widehat{\otimes}} R)$. -/
theorem leg23_mapL (T : F →L[𝕜] F) (R : G →L[𝕜] G) :
    leg23 E (mapL T R) = mapL (.id 𝕜 E) (mapL T R) := by rfl

/-- Factorizable $(1, 3)$-leg operator identity $(S \mathbin{\widehat{\otimes}} R)_{13} =
S \mathbin{\widehat{\otimes}} (\mathrm{id}_F \mathbin{\widehat{\otimes}} R)$. -/
theorem leg13_mapL (S : E →L[𝕜] E) (R : G →L[𝕜] G) :
    leg13 F (mapL S R) = mapL S (mapL (.id 𝕜 F) R) :=
  hom_ext_threefold fun x y z ↦ by simp [leg13_def, leg12_def]

/-- Pure-tensor evaluation of $(S \mathbin{\widehat{\otimes}} T)_{12}$ on
$x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z)$. -/
@[simp, grind =] theorem leg12_mapL_tmul (S : E →L[𝕜] E) (T : F →L[𝕜] F) (x : E) (y : F) (z : G) :
    leg12 G (mapL S T) (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 (S x) (tmul 𝕜 (T y) z) := by
  simp [leg12_def]

/-- Pure-tensor evaluation of $(T \mathbin{\widehat{\otimes}} R)_{23}$ on
$x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z)$. -/
theorem leg23_mapL_tmul (T : F →L[𝕜] F) (R : G →L[𝕜] G) (x : E) (y : F) (z : G) :
    leg23 E (mapL T R) (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 x (tmul 𝕜 (T y) (R z)) := by simp

/-- Pure-tensor evaluation of $(S \mathbin{\widehat{\otimes}} R)_{13}$ on
$x \mathbin{\widehat{\otimes}} (y \mathbin{\widehat{\otimes}} z)$. -/
@[simp, grind =] theorem leg13_mapL_tmul (S : E →L[𝕜] E) (R : G →L[𝕜] G) (x : E) (y : F) (z : G) :
    leg13 F (mapL S R) (tmul 𝕜 x (tmul 𝕜 y z)) = tmul 𝕜 (S x) (tmul 𝕜 y (R z)) := by
  simp [leg13_def, leg12_def]

/-- Conjugating $A_{12}$ by `swap13` yields $(\Sigma_{E, F} \circ A \circ \Sigma_{F, E})_{23}$. -/
theorem swap13_conj_leg12 (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L leg12 G A ∘L
        (swap13 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap =
      leg23 G ((commIsometry 𝕜 E F).toLinearIsometry.toContinuousLinearMap ∘L A ∘L
        (commIsometry 𝕜 F E).toLinearIsometry.toContinuousLinearMap) := by
  have haux : (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L
        (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap =
      mapL (.id 𝕜 G) (commIsometry 𝕜 E F).toLinearIsometry.toContinuousLinearMap ∘L
        (commIsometry 𝕜 (HilbertTensor 𝕜 E F) G).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold_left fun x y z ↦ by simp
  refine hom_ext_threefold fun z y x ↦ ?_
  have h2 := DFunLike.congr_fun haux (tmul 𝕜 (A (commIsometry 𝕜 F E (tmul 𝕜 y x))) z)
  rw [leg12_def, leg23_def]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap13_symm, swap13_tmul, assocIsometry_symm_tmul,
    mapL_tmul, ContinuousLinearMap.id_apply, commIsometry_tmul] using h2

/-- Conjugating $B_{23}$ by `swap13` yields $(\Sigma_{F, G} \circ B \circ \Sigma_{G, F})_{12}$. -/
theorem swap13_conj_leg23 (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L leg23 E B ∘L
        (swap13 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap =
      leg12 E ((commIsometry 𝕜 F G).toLinearIsometry.toContinuousLinearMap ∘L B ∘L
        (commIsometry 𝕜 G F).toLinearIsometry.toContinuousLinearMap) := by
  have haux : (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap =
      (assocIsometry 𝕜 G F E).toLinearIsometry.toContinuousLinearMap ∘L
        mapL (commIsometry 𝕜 F G).toLinearIsometry.toContinuousLinearMap (.id 𝕜 E) ∘L
        (commIsometry 𝕜 E (HilbertTensor 𝕜 F G)).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun x y z ↦ by simp
  refine hom_ext_threefold fun z y x ↦ ?_
  have h2 := DFunLike.congr_fun haux (tmul 𝕜 x (B (commIsometry 𝕜 G F (tmul 𝕜 z y))))
  rw [leg12_def]
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap13_symm, swap13_tmul, leg23_tmul,
    assocIsometry_symm_tmul, mapL_tmul, ContinuousLinearMap.id_apply, commIsometry_tmul] using h2

/-- Conjugating $C_{13}$ by `swap13` yields $(\Sigma_{E, G} \circ C \circ \Sigma_{G, E})_{13}$. -/
theorem swap13_conj_leg13 (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L leg13 F C ∘L
        (swap13 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap =
      leg13 F
        ((commIsometry 𝕜 E G).toLinearIsometry.toContinuousLinearMap ∘L C ∘L
          (commIsometry 𝕜 G E).toLinearIsometry.toContinuousLinearMap) := by
  have haux :
      (swap12 𝕜 G F E).toLinearIsometry.toContinuousLinearMap ∘L
        (swap13 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L
        (swap12 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap =
        mapL (.id 𝕜 F) (commIsometry 𝕜 E G).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun y x z ↦ by simp
  refine hom_ext_threefold fun z y x ↦ (swap12 𝕜 G F E).injective ?_
  have h2 := DFunLike.congr_fun haux (tmul 𝕜 y (C (commIsometry 𝕜 G E (tmul 𝕜 z x))))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, mapL_tmul, ContinuousLinearMap.id_apply] at h2
  rw [leg13_eq_swap12_conj F C,
    leg13_eq_swap12_conj F
      ((commIsometry 𝕜 E G).toLinearIsometry.toContinuousLinearMap ∘L C ∘L
        (commIsometry 𝕜 G E).toLinearIsometry.toContinuousLinearMap)]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap13_symm, swap13_tmul, swap12_tmul, mapL_tmul,
    ContinuousLinearMap.id_apply, LinearIsometryEquiv.apply_symm_apply]
  have h1 : tmul 𝕜 x z = commIsometry 𝕜 G E (tmul 𝕜 z x) := (commIsometry_tmul z x).symm
  rw [h1, h2]

/-- Disjoint-leg commutativity $(S \mathbin{\widehat{\otimes}} \mathrm{id}_F)_{12} \circ B_{23}
= B_{23} \circ (S \mathbin{\widehat{\otimes}} \mathrm{id}_F)_{12}$. -/
theorem leg12_mapL_id_comm_leg23 (S : E →L[𝕜] E)
    (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G) :
    leg12 G (mapL S (.id 𝕜 F)) ∘L leg23 E B = leg23 E B ∘L leg12 G (mapL S (.id 𝕜 F)) := by
  rw [leg12_mapL, mapL_id_id, leg23_def, ← mapL_comp, ← mapL_comp,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-- Disjoint-leg commutativity $(\mathrm{id}_F \mathbin{\widehat{\otimes}} R)_{23} \circ A_{12}
= A_{12} \circ (\mathrm{id}_F \mathbin{\widehat{\otimes}} R)_{23}$. -/
theorem leg23_id_mapL_comm_leg12 (R : G →L[𝕜] G)
    (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leg23 E (mapL (.id 𝕜 F) R) ∘L leg12 G A = leg12 G A ∘L leg23 E (mapL (.id 𝕜 F) R) := by
  have h23 :
      leg23 E (mapL (.id 𝕜 F) R) =
        (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap ∘L
          mapL (.id 𝕜 (HilbertTensor 𝕜 E F)) R ∘L
          (assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun x y z ↦ by simp
  have hcomm :
      mapL (.id 𝕜 (HilbertTensor 𝕜 E F)) R ∘L mapL A (.id 𝕜 G) =
        mapL A (.id 𝕜 G) ∘L mapL (.id 𝕜 (HilbertTensor 𝕜 E F)) R := by
    rw [← mapL_comp, ← mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [h23, leg12_def]
  refine hom_ext_threefold fun x y z ↦ ?_
  have hz := DFunLike.congr_fun hcomm (tmul 𝕜 (tmul 𝕜 x y) z)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, assocIsometry_symm_tmul,
    LinearIsometryEquiv.symm_apply_apply] at hz ⊢
  rw [hz]

/-- Disjoint-leg commutativity $(T \mathbin{\widehat{\otimes}} \mathrm{id}_G)_{23} \circ C_{13}
= C_{13} \circ (T \mathbin{\widehat{\otimes}} \mathrm{id}_G)_{23}$. -/
theorem leg23_mapL_id_comm_leg13 (T : F →L[𝕜] F)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leg23 E (mapL T (.id 𝕜 G)) ∘L leg13 F C = leg13 F C ∘L leg23 E (mapL T (.id 𝕜 G)) := by
  have h23 :
      leg23 E (mapL T (.id 𝕜 G)) =
        (swap12 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
          mapL T (.id 𝕜 (HilbertTensor 𝕜 E G)) ∘L
          (swap12 𝕜 E F G).toLinearIsometry.toContinuousLinearMap :=
    hom_ext_threefold fun x y z ↦ by simp
  have hcomm :
      mapL T (.id 𝕜 (HilbertTensor 𝕜 E G)) ∘L mapL (.id 𝕜 F) C =
        mapL (.id 𝕜 F) C ∘L mapL T (.id 𝕜 (HilbertTensor 𝕜 E G)) := by
    rw [← mapL_comp, ← mapL_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rw [h23, leg13_eq_swap12_conj]
  refine hom_ext_threefold fun x y z ↦ ?_
  have hz := DFunLike.congr_fun hcomm (tmul 𝕜 y (tmul 𝕜 x z))
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap12_tmul,
    LinearIsometryEquiv.apply_symm_apply] at hz ⊢
  rw [hz]
end LegCalculus

end HilbertTensor
