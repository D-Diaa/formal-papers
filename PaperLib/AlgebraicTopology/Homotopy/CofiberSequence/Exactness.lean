module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Iterated
import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Pinch

/-!
# Puppe Cofiber Exactness and Non-Vacuity Witnesses

Combining the iterated cofiber equivalences `C_* i_f ≃_* Σ(X, x₀)` and `C_* q_f ≃_* Σ(Y, y₀)` with
the universal property of `TauCeti.ReducedMappingCone`, we prove exactness of the pointed Puppe
cofiber sequence
`[Σ Y, Z]_* → [Σ X, Z]_* → [C_* f, Z]_* → [Y, Z]_* → [X, Z]_*`
at `[Y, Z]_*`, `[C_* f, Z]_*`, and `[Σ X, Z]_*` for every pointed target space `(Z, z₀)`.
Specializing to `S^0 = (Bool, false)` and `Circle` yields
`[Σ(Bool, false), (Circle, 1)]_* ≃* Multiplicative ℤ` and nontriviality witnesses.

## Main declarations

* `TauCeti.PointedHomotopySet.mapLeft_mkBase_comp_mapLeft`,
  `TauCeti.PointedHomotopySet.mapLeft_eq_const_iff_mem_range_mkBase`,
  `TauCeti.PointedHomotopySet.mapLeft_pinch_comp_mapLeft_mkBase`,
  `TauCeti.PointedHomotopySet.mapLeft_mkBase_eq_const_iff_mem_range_pinch`,
  `TauCeti.PointedHomotopySet.mapLeft_suspensionMap_comp_mapLeft_pinch`,
  `TauCeti.PointedHomotopySet.mapLeft_pinch_eq_const_iff_mem_range_suspensionMap`: composite
  vanishing and exactness of the pointed Puppe cofiber sequence at `[Y, Z]_*`, `[C_* f, Z]_*`, and
  `[Σ X, Z]_*`.
* `TauCeti.boolReducedSuspensionMulEquivFundamentalGroupOp`,
  `TauCeti.boolReducedSuspensionCircleMulEquivInt`,
  `TauCeti.instNontrivialPointedHomotopySetReducedSuspensionBoolCircle`,
  `TauCeti.instNontrivialReducedSuspensionBool`: non-vacuity and nontriviality witnesses.
-/

public section

noncomputable section

open MulOpposite Set Topology unitInterval

namespace TauCeti

/-! ### 1. Exactness of the pointed Puppe cofiber sequence -/

namespace PointedHomotopySet

section PuppeCofiberExactness
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Composite vanishing `f^* ∘ i_f^* = const` at `[Y, Z]_*`. -/
@[grind =] theorem mapLeft_mkBase_comp_mapLeft (f : C(X, Y)) (hf : f x₀ = y₀)
    (h : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    mapLeft f hf
        (mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) h) =
      const X x₀ Z z₀ := by
  induction h with | hmk h =>
    rw [mapLeft_mk, mapLeft_mk, mk_eq_const_iff]
    exact ⟨{
      toFun tx := h.1 (ReducedMappingCone.mkCyl f hf (σ tx.1, tx.2))
      continuous_toFun := h.1.continuous.comp
        ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
      map_zero_left x := by
        change h.1 (ReducedMappingCone.mkCyl f hf (σ 0, x)) =
          h.1 (ReducedMappingCone.mkBase f hf (f x))
        rw [symm_zero, ReducedMappingCone.mkCyl_one]
      map_one_left x := by
        change h.1 (ReducedMappingCone.mkCyl f hf (σ 1, x)) = z₀
        rw [symm_one, ReducedMappingCone.mkCyl_zero, h.2]
      prop' t x hx := by
        rw [mem_singleton_iff.mp hx]
        change h.1 (ReducedMappingCone.mkCyl f hf (σ t, x₀)) =
          h.1 (ReducedMappingCone.mkBase f hf (f x₀))
        rw [ReducedMappingCone.mkCyl_basepoint, hf, ReducedMappingCone.mkBase_basepoint] }⟩

/-- **Puppe cofiber exactness at `[Y, Z]_*`**: `f^*(g) = const` iff `g ∈ range i_f^*`. -/
theorem mapLeft_eq_const_iff_mem_range_mkBase (f : C(X, Y)) (hf : f x₀ = y₀)
    (g : PointedHomotopySet Y y₀ Z z₀) :
    mapLeft f hf g = const X x₀ Z z₀ ↔
      g ∈ range
        (mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) :
          PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀ →
            PointedHomotopySet Y y₀ Z z₀) := by
  refine ⟨fun hg ↦ ?_, fun ⟨h, hh⟩ ↦ hh ▸ mapLeft_mkBase_comp_mapLeft f hf h⟩
  induction g with | hmk g =>
    rw [mapLeft_mk, mk_eq_const_iff] at hg
    obtain ⟨H⟩ := hg
    let Hrev : C(I × X, Z) :=
      ⟨fun tx ↦ H (σ tx.1, tx.2),
        H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          continuous_snd)⟩
    have h0 (x : X) : Hrev (0, x) = g.1 y₀ := by
      change H (σ 0, x) = g.1 y₀
      rw [symm_zero, H.apply_one, ContinuousMap.const_apply, g.2]
    have h1 (x : X) : Hrev (1, x) = g.1 (f x) := by
      change H (σ 1, x) = g.1 (f x)
      rw [symm_one]; exact H.apply_zero x
    have hx (t : I) : Hrev (t, x₀) = g.1 y₀ := by
      change H (σ t, x₀) = g.1 y₀
      rw [H.eq_fst (σ t) (mem_singleton x₀)]
      exact congrArg g.1 hf
    let hCone : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀ :=
      ⟨ReducedMappingCone.lift (hf := hf) Hrev g.1 h0 h1 hx,
        (ReducedMappingCone.lift_basepoint (hf := hf) Hrev g.1 h0 h1 hx).trans g.2⟩
    refine ⟨mk hCone, ?_⟩
    rw [mapLeft_mk]
    apply congrArg mk; apply Subtype.ext; ext y
    exact ReducedMappingCone.lift_mkBase (hf := hf) Hrev g.1 h0 h1 hx y

/-- Composite vanishing `i_f^* ∘ q_f^* = const` at `[C_* f, Z]_*`. -/
@[grind =] theorem mapLeft_pinch_comp_mapLeft_mkBase (f : C(X, Y)) (hf : f x₀ = y₀)
    (φ : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf)
        (mapLeft (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf) φ) =
      const Y y₀ Z z₀ := by
  induction φ with | hmk φ =>
    rw [mapLeft_mk, mapLeft_mk, const_def]
    congr 1; apply Subtype.ext; ext y; simp [φ.2]

/-- **Puppe cofiber exactness at `[C_* f, Z]_*`**: `i_f^*(h) = const` iff `h ∈ range q_f^*`. -/
theorem mapLeft_mkBase_eq_const_iff_mem_range_pinch (f : C(X, Y)) (hf : f x₀ = y₀)
    (h : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) h =
        const Y y₀ Z z₀ ↔
      h ∈ range
        (mapLeft (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf) :
          PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀ →
            PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf)
              Z z₀) := by
  rw [mapLeft_eq_const_iff_mem_range_mkBase
    (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) h]
  let Ψ := ReducedMappingCone.iteratedCofiberEquiv f hf
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(Ψ.pointedHomotopySetCongrLeft Z z₀).symm q, ?_⟩
    have hcomp := congrArg
      (mapLeft (ReducedMappingCone.mkBase (ReducedMappingCone.mkBase f hf)
          (ReducedMappingCone.mkBase_basepoint f hf))
        (ReducedMappingCone.mkBase_basepoint _ _))
      ((Ψ.pointedHomotopySetCongrLeft Z z₀).apply_symm_apply q)
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, mapLeft_comp] at hcomp
    exact (congrFun (mapLeft_eq_of_homotopicRel _ (ReducedMappingCone.pinch_basepoint f hf)
      (by rw [ReducedMappingCone.iteratedCofiberEquiv_toFun_comp_mkBase]; exact .refl _))
      _).symm.trans hcomp
  · rintro ⟨φ, rfl⟩
    refine ⟨Ψ.pointedHomotopySetCongrLeft Z z₀ φ, ?_⟩
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, mapLeft_comp]
    exact congrFun (mapLeft_eq_of_homotopicRel _ _
      (by rw [ReducedMappingCone.iteratedCofiberEquiv_toFun_comp_mkBase]; exact .refl _)) φ

/-- Composite vanishing `q_f^* ∘ (Σ f)^* = const` at `[Σ X, Z]_*`. -/
@[grind =] theorem mapLeft_suspensionMap_comp_mapLeft_pinch (f : C(X, Y)) (hf : f x₀ = y₀)
    (ψ : PointedHomotopySet (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) Z z₀) :
    mapLeft (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf)
        (mapLeft (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf) ψ) =
      const (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀ := by
  have h1 : mapLeft (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf) ψ =
      mapLeft ((ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf))
        ((ContinuousMap.comp_apply _ _ _).trans
          ((congrArg _ (ReducedSuspension.map_basepoint f hf)).trans
            (ReducedSuspension.coinv_basepoint y₀)))
        ψ⁻¹ := by
    have hinv : ψ = mapLeft (ReducedSuspension.coinv y₀)
        (ReducedSuspension.coinv_basepoint y₀) ψ⁻¹ :=
      (inv_inv ψ).symm.trans (inv_eq_mapLeft_coinv ψ⁻¹)
    exact (congrArg (mapLeft (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf))
      hinv).trans (mapLeft_comp _ _ _ _ ψ⁻¹)
  rw [h1]
  let Θ := ReducedMappingCone.pinchCofiberEquiv f hf
  have h2 : mapLeft ((ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf))
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg _ (ReducedSuspension.map_basepoint f hf)).trans
          (ReducedSuspension.coinv_basepoint y₀))) ψ⁻¹ =
      mapLeft (ReducedMappingCone.mkBase (ReducedMappingCone.pinch f hf)
          (ReducedMappingCone.pinch_basepoint f hf))
        (ReducedMappingCone.mkBase_basepoint _ _)
        (Θ.pointedHomotopySetCongrLeft Z z₀ ψ⁻¹) := by
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, mapLeft_comp]
    exact congrFun (mapLeft_eq_of_homotopicRel _ _
      (by rw [ReducedMappingCone.pinchCofiberEquiv_toFun_comp_mkBase]; exact .refl _)) ψ⁻¹
  exact h2 ▸ mapLeft_mkBase_comp_mapLeft (ReducedMappingCone.pinch f hf)
    (ReducedMappingCone.pinch_basepoint f hf) _

/-- **Iterated Puppe cofiber exactness at `[Σ X, Z]_*`**: `q_f^*(φ) = const` iff
`φ ∈ range (Σ f)^*`. -/
theorem mapLeft_pinch_eq_const_iff_mem_range_suspensionMap (f : C(X, Y)) (hf : f x₀ = y₀)
    (φ : PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) :
    mapLeft (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf) φ =
        const (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀ ↔
      φ ∈ range
        (mapLeft (ReducedSuspension.map f hf) (ReducedSuspension.map_basepoint f hf) :
          PointedHomotopySet (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) Z z₀ →
            PointedHomotopySet (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) Z z₀) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ hψ ▸ mapLeft_suspensionMap_comp_mapLeft_pinch f hf ψ⟩
  rw [mapLeft_eq_const_iff_mem_range_mkBase
    (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf) φ] at hφ
  obtain ⟨q, rfl⟩ := hφ
  let Θ := ReducedMappingCone.pinchCofiberEquiv f hf
  let ψ₀ := (Θ.pointedHomotopySetCongrLeft Z z₀).symm q
  refine ⟨ψ₀⁻¹, ?_⟩
  have hcomp := congrArg
    (mapLeft (ReducedMappingCone.mkBase (ReducedMappingCone.pinch f hf)
        (ReducedMappingCone.pinch_basepoint f hf))
      (ReducedMappingCone.mkBase_basepoint _ _))
    ((Θ.pointedHomotopySetCongrLeft Z z₀).apply_symm_apply q)
  rw [PointedHomotopyEquiv.pointedHomotopySetCongrLeft_apply, mapLeft_comp] at hcomp
  have hcoinv : mapLeft ((ReducedSuspension.coinv y₀).comp (ReducedSuspension.map f hf))
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg _ (ReducedSuspension.map_basepoint f hf)).trans
          (ReducedSuspension.coinv_basepoint y₀))) ψ₀ =
      mapLeft (ReducedMappingCone.mkBase (ReducedMappingCone.pinch f hf)
          (ReducedMappingCone.pinch_basepoint f hf))
        (ReducedMappingCone.mkBase_basepoint _ _) q :=
    (congrFun (mapLeft_eq_of_homotopicRel _ _
      (by rw [ReducedMappingCone.pinchCofiberEquiv_toFun_comp_mkBase]; exact .refl _))
      ψ₀).symm.trans hcomp
  rw [inv_eq_mapLeft_coinv, mapLeft_comp]
  exact hcoinv

end PuppeCofiberExactness

end PointedHomotopySet

/-! ### 2. Non-vacuity witnesses on `ReducedSuspension Bool false` and `Circle` -/

section NonVacuityWitnesses

/-- Canonical group isomorphism `[Σ(Bool, false), (Z, z₀)]_* ≃* (FundamentalGroup Z z₀)ᵐᵒᵖ`
specializing the loop-suspension adjunction at `S^0 = (Bool, false)`. -/
def boolReducedSuspensionMulEquivFundamentalGroupOp
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false) Z z₀ ≃*
      (FundamentalGroup Z z₀)ᵐᵒᵖ :=
  (PointedHomotopySet.suspensionLoopMulEquiv Bool false Z z₀).trans
    (PointedHomotopySet.boolLoopMulEquivFundamentalGroupOp Z z₀)

/-- Explicit definitional unfolding of `boolReducedSuspensionMulEquivFundamentalGroupOp`. -/
theorem boolReducedSuspensionMulEquivFundamentalGroupOp_def
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    boolReducedSuspensionMulEquivFundamentalGroupOp Z z₀ =
      (PointedHomotopySet.suspensionLoopMulEquiv Bool false Z z₀).trans
        (PointedHomotopySet.boolLoopMulEquivFundamentalGroupOp Z z₀) := by
  rw [boolReducedSuspensionMulEquivFundamentalGroupOp]

/-- Forward evaluation of `boolReducedSuspensionMulEquivFundamentalGroupOp`. -/
@[simp, grind =]
theorem boolReducedSuspensionMulEquivFundamentalGroupOp_apply
    {Z : Type*} [TopologicalSpace Z] {z₀ : Z}
    (c : PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      Z z₀) :
    boolReducedSuspensionMulEquivFundamentalGroupOp Z z₀ c =
      PointedHomotopySet.boolLoopMulEquivFundamentalGroupOp Z z₀
        (PointedHomotopySet.suspensionLoopMulEquiv Bool false Z z₀ c) := by
  rw [boolReducedSuspensionMulEquivFundamentalGroupOp_def, MulEquiv.trans_apply]

/-- Inverse evaluation of `boolReducedSuspensionMulEquivFundamentalGroupOp`. -/
@[simp, grind =]
theorem boolReducedSuspensionMulEquivFundamentalGroupOp_symm_apply
    {Z : Type*} [TopologicalSpace Z] {z₀ : Z}
    (g : (FundamentalGroup Z z₀)ᵐᵒᵖ) :
    (boolReducedSuspensionMulEquivFundamentalGroupOp Z z₀).symm g =
      (PointedHomotopySet.suspensionLoopMulEquiv Bool false Z z₀).symm
        ((PointedHomotopySet.boolLoopMulEquivFundamentalGroupOp Z z₀).symm g) := by
  rw [boolReducedSuspensionMulEquivFundamentalGroupOp_def, MulEquiv.symm_trans_apply]

/-- Canonical group isomorphism `[Σ(Bool, false), (Circle, 1)]_* ≃* Multiplicative ℤ`. -/
def boolReducedSuspensionCircleMulEquivInt :
    PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      Circle 1 ≃* Multiplicative ℤ :=
  ((PointedHomotopySet.suspensionLoopMulEquiv Bool false Circle 1).trans
    (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Circle 1)).trans
    (Circle.fundamentalGroupMulEquiv 1)

/-- Explicit definitional unfolding of `boolReducedSuspensionCircleMulEquivInt`. -/
theorem boolReducedSuspensionCircleMulEquivInt_def :
    boolReducedSuspensionCircleMulEquivInt =
      ((PointedHomotopySet.suspensionLoopMulEquiv Bool false Circle 1).trans
        (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Circle 1)).trans
        (Circle.fundamentalGroupMulEquiv 1) := by
  rw [boolReducedSuspensionCircleMulEquivInt]

/-- Forward evaluation of `boolReducedSuspensionCircleMulEquivInt`. -/
@[simp, grind =]
theorem boolReducedSuspensionCircleMulEquivInt_apply
    (c : PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      Circle 1) :
    boolReducedSuspensionCircleMulEquivInt c =
      Circle.fundamentalGroupMulEquiv 1
        (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Circle 1
          (PointedHomotopySet.suspensionLoopMulEquiv Bool false Circle 1 c)) := by
  rw [boolReducedSuspensionCircleMulEquivInt_def, MulEquiv.trans_apply, MulEquiv.trans_apply]

/-- Inverse evaluation of `boolReducedSuspensionCircleMulEquivInt`. -/
@[simp, grind =]
theorem boolReducedSuspensionCircleMulEquivInt_symm_apply (k : Multiplicative ℤ) :
    boolReducedSuspensionCircleMulEquivInt.symm k =
      (PointedHomotopySet.suspensionLoopMulEquiv Bool false Circle 1).symm
        ((PointedHomotopySet.boolLoopMulEquivFundamentalGroup Circle 1).symm
          ((Circle.fundamentalGroupMulEquiv 1).symm k)) := by
  rw [boolReducedSuspensionCircleMulEquivInt_def, MulEquiv.symm_trans_apply,
    MulEquiv.symm_trans_apply]

/-- `[Σ(Bool, false), (Circle, 1)]_*` is infinite cyclic, hence nontrivial. -/
instance instNontrivialPointedHomotopySetReducedSuspensionBoolCircle :
    Nontrivial
      (PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
        Circle 1) :=
  boolReducedSuspensionCircleMulEquivInt.toEquiv.nontrivial

/-- Nontriviality of the reduced suspension space `ReducedSuspension Bool false` itself. -/
instance instNontrivialReducedSuspensionBool :
    Nontrivial (ReducedSuspension Bool false) := by
  let mid : I := projIcc 0 1 zero_le_one (1 / 2)
  refine ⟨⟨ReducedSuspension.mk false (mid, true), ReducedSuspension.basepoint false, fun h ↦ ?_⟩⟩
  rcases ReducedSuspension.mk_eq_basepoint_iff.mp h with h0 | h1 | hb
  · have h0' := congrArg (Subtype.val : I → ℝ) h0
    norm_num [mid] at h0'
  · have h1' := congrArg (Subtype.val : I → ℝ) h1
    norm_num [mid] at h1'
  · cases hb

end NonVacuityWitnesses

end TauCeti
