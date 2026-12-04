/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Covering.DoubleCover
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Covering.Clopen

/-!
# Fundamental Groups and Smooth Manifold Quotients of Free Involutions

This module extends the topological double-cover theory of `PaperLib.Topology.Covering.DoubleCover`
in three directions:

1. **Deck and fundamental groups of free Hausdorff involution quotients**: for a fixed-point-free
   involutive self-homeomorphism `τ : E ≃ₜ E` of a Hausdorff space `E`, the double cover
   `q : E → MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E` is unconditionally regular
   (`PaperLib.Topology.Covering.isRegular_orbitRelQuotient_zpowers`), has deck group isomorphic
   to `Multiplicative (ZMod 2)` when `E` is nonempty and preconnected
   (`PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv`), and when `E` is simply connected
   yields an isomorphism
   `FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) x₀ ≃*`
   `Multiplicative (ZMod 2)` of cardinality `2`
   (`PaperLib.Topology.Covering.orbitRelQuotientFundamentalGroupZMod2Equiv`,
   `PaperLib.Topology.Covering.natCard_fundamentalGroup_orbitRelQuotient`).
2. **Smooth manifold structure on free smooth involution quotients**: when `τ` acts by `C^n` maps
   on a Hausdorff locally compact `C^n` manifold `M`, the cyclic subgroup `Subgroup.zpowers τ` acts
   continuously, freely, properly discontinuously, and by `C^n` diffeomorphisms
   (`PaperLib.Topology.Covering.continuousConstSMul_zpowers`,
   `PaperLib.Topology.Covering.isCancelSMul_zpowers`,
   `PaperLib.Topology.Covering.contMDiffConstSMul_zpowers`), so `TauCeti.instIsManifoldQuotient`
   and `TauCeti.isLocalDiffeomorph_quotientMk` endow the orbit quotient with a `C^n` manifold
   structure for which the quotient projection is a `C^n` local diffeomorphism
   (`PaperLib.Topology.Covering.orbitRelQuotientChartedSpace`,
   `PaperLib.Topology.Covering.isManifold_orbitRelQuotient_zpowers`,
   `PaperLib.Topology.Covering.isLocalDiffeomorph_orbitRelQuotientMk_zpowers`,
   `PaperLib.Topology.Covering.contMDiff_orbitRelQuotientMk_zpowers`).
3. **Non-vacuity and sharpness witnesses on `S²`**: unnamed `example` checks on
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` verify non-vacuity via the antipodal involution
   `x ↦ -x` (yielding `ℝP² = S² / ⟨-id⟩`, a nonempty compact Hausdorff `C^ω` `2`-manifold whose
   projection is a smooth local diffeomorphism and regular double cover with fundamental group
   `≃* Multiplicative (ZMod 2)` of cardinality `2`), sharpness of fixed-point-freeness via
   coordinate reflection fixing `(0, 1, 0)`, and sharpness of connectedness via coordinate swap on
   `S² ⊕ S²`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Topology.Covering.isRegular_orbitRelQuotient_zpowers`,
  `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv`,
  `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv_def`,
  `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv_symm_ofAdd_one`,
  `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv_sheetSwap`,
  `PaperLib.Topology.Covering.deck_orbitRelQuotient_comm`,
  `PaperLib.Topology.Covering.orbitRelQuotientFundamentalGroupZMod2EquivOfLift`,
  `PaperLib.Topology.Covering.orbitRelQuotientFundamentalGroupZMod2EquivOfLift_def`,
  `PaperLib.Topology.Covering.orbitRelQuotientFundamentalGroupZMod2Equiv`,
  `PaperLib.Topology.Covering.natCard_fundamentalGroup_orbitRelQuotient`,
  `PaperLib.Topology.Covering.nontrivial_fundamentalGroup_orbitRelQuotient`,
  `PaperLib.Topology.Covering.not_simplyConnectedSpace_orbitRelQuotient`: regularity, deck group,
  fundamental group, and non-simple-connectivity of free Hausdorff involution quotients.
* `PaperLib.Topology.Covering.continuousConstSMul_zpowers`,
  `PaperLib.Topology.Covering.isCancelSMul_zpowers`,
  `PaperLib.Topology.Covering.contMDiffConstSMul_zpowers`,
  `PaperLib.Topology.Covering.orbitRelQuotientChartedSpace`,
  `PaperLib.Topology.Covering.isManifold_orbitRelQuotient_zpowers`,
  `PaperLib.Topology.Covering.isLocalDiffeomorph_orbitRelQuotientMk_zpowers`,
  `PaperLib.Topology.Covering.contMDiff_orbitRelQuotientMk_zpowers`: smooth manifold structure and
  local diffeomorphism projection on free smooth involution quotients.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2001.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012,
  doi:10.1007/978-1-4419-9982-5.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, ISBN 0-13-181629-2.
-/

public section

open Function Set Topology
open scoped Manifold ContDiff

namespace PaperLib.Topology.Covering

/-! ### Deck and fundamental groups of free Hausdorff involution quotients -/

section FundamentalGroupQuotient

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- For a fixed-point-free involutive self-homeomorphism `τ` on a Hausdorff space `E`, the orbit
quotient double cover `E → MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E` is unconditionally
regular (`TauCeti.Deck.IsRegular`). -/
theorem isRegular_orbitRelQuotient_zpowers {τ : E ≃ₜ E}
    (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    TauCeti.Deck.IsRegular (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) E)) :=
  (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).isRegular

/-- On a nonempty preconnected Hausdorff space `E`, the deck group of the orbit quotient by a
fixed-point-free involutive self-homeomorphism `τ` is isomorphic to `Multiplicative (ZMod 2)`. -/
@[expose] noncomputable def orbitRelQuotientDeckZMod2Equiv [PreconnectedSpace E] [Nonempty E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    deck (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) E)) ≃* Multiplicative (ZMod 2) :=
  (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).deckMulEquiv.symm

/-- Definitional formula for `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv`. -/
theorem orbitRelQuotientDeckZMod2Equiv_def [PreconnectedSpace E] [Nonempty E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free =
      (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).deckMulEquiv.symm := rfl

/-- The inverse of `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv` sends
`Multiplicative.ofAdd 1` to the canonical sheet-exchange deck transformation. -/
@[simp, grind =]
theorem orbitRelQuotientDeckZMod2Equiv_symm_ofAdd_one [PreconnectedSpace E] [Nonempty E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    (orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free).symm (Multiplicative.ofAdd 1) =
      (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).sheetSwap := by
  simp [orbitRelQuotientDeckZMod2Equiv_def]

/-- `PaperLib.Topology.Covering.orbitRelQuotientDeckZMod2Equiv` sends the canonical sheet-exchange
deck transformation to `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem orbitRelQuotientDeckZMod2Equiv_sheetSwap [PreconnectedSpace E] [Nonempty E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free
        (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).sheetSwap =
      Multiplicative.ofAdd 1 := by
  simp [orbitRelQuotientDeckZMod2Equiv_def]

/-- On a nonempty preconnected Hausdorff space `E`, the deck group of the orbit quotient by a
fixed-point-free continuous involution is commutative. -/
theorem deck_orbitRelQuotient_comm [PreconnectedSpace E] [Nonempty E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    (a b : deck (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) E))) :
    a * b = b * a := by
  let φ := orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free
  exact φ.injective (by rw [map_mul, map_mul, mul_comm])

/-- For a fixed-point-free involutive self-homeomorphism `τ` on a simply connected Hausdorff space
`E`, choosing a basepoint lift `e₀` over `x₀` identifies the fundamental group of the orbit
quotient with `Multiplicative (ZMod 2)` via `TauCeti.Deck.IsRegular.fundamentalGroupDeckEquiv`. -/
@[expose] noncomputable def orbitRelQuotientFundamentalGroupZMod2EquivOfLift
    [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    {x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E}
    (e₀ : (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) E)) ⁻¹' {x₀}) :
    FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) x₀ ≃*
      Multiplicative (ZMod 2) :=
  ((isRegular_orbitRelQuotient_zpowers hτ_inv hτ_free).fundamentalGroupDeckEquiv
      (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).isCoveringMap e₀
      (deck_orbitRelQuotient_comm hτ_inv hτ_free)).trans
    (orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free)

/-- Definitional formula for
`PaperLib.Topology.Covering.orbitRelQuotientFundamentalGroupZMod2EquivOfLift`. -/
theorem orbitRelQuotientFundamentalGroupZMod2EquivOfLift_def [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    {x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E}
    (e₀ : (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) E)) ⁻¹' {x₀}) :
    orbitRelQuotientFundamentalGroupZMod2EquivOfLift hτ_inv hτ_free e₀ =
      ((isRegular_orbitRelQuotient_zpowers hτ_inv hτ_free).fundamentalGroupDeckEquiv
          (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).isCoveringMap e₀
          (deck_orbitRelQuotient_comm hτ_inv hτ_free)).trans
        (orbitRelQuotientDeckZMod2Equiv hτ_inv hτ_free) := rfl

/-- For a fixed-point-free involutive self-homeomorphism `τ` on a simply connected Hausdorff space
`E`, the fundamental group of the orbit quotient at any basepoint `x₀` is isomorphic to
`Multiplicative (ZMod 2)`. -/
@[expose] noncomputable def orbitRelQuotientFundamentalGroupZMod2Equiv
    [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    (x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) :
    FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) x₀ ≃*
      Multiplicative (ZMod 2) :=
  let hsurj := (Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hτ_inv hτ_free).surjective x₀
  orbitRelQuotientFundamentalGroupZMod2EquivOfLift hτ_inv hτ_free
    ⟨hsurj.choose, hsurj.choose_spec⟩

/-- The fundamental group of the orbit quotient of a simply connected Hausdorff space by a
fixed-point-free continuous involution has cardinality `2`. -/
theorem natCard_fundamentalGroup_orbitRelQuotient [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    (x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) :
    Nat.card (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) x₀) = 2 := by
  rw [Nat.card_congr
      (orbitRelQuotientFundamentalGroupZMod2Equiv hτ_inv hτ_free x₀).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The fundamental group of the orbit quotient of a simply connected Hausdorff space by a
fixed-point-free continuous involution is nontrivial. -/
theorem nontrivial_fundamentalGroup_orbitRelQuotient [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e)
    (x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) :
    Nontrivial (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) x₀) := by
  have hm : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨1, Multiplicative.ofAdd 1, fun h ↦ by
      have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective h
      revert h01; decide⟩
  exact (orbitRelQuotientFundamentalGroupZMod2Equiv hτ_inv hτ_free x₀).toEquiv.nontrivial

/-- The orbit quotient of a simply connected Hausdorff space by a fixed-point-free continuous
involution is not simply connected. -/
theorem not_simplyConnectedSpace_orbitRelQuotient [SimplyConnectedSpace E]
    {τ : E ≃ₜ E} (hτ_inv : ∀ e, τ (τ e) = e) (hτ_free : ∀ e, τ e ≠ e) :
    ¬ SimplyConnectedSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E) := by
  intro hsc
  obtain ⟨e₀⟩ := (inferInstance : PathConnectedSpace E).nonempty
  let x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) E := Quotient.mk _ e₀
  have hnt := nontrivial_fundamentalGroup_orbitRelQuotient hτ_inv hτ_free x₀
  obtain ⟨γ₁, γ₂, hne⟩ := hnt
  exact hne (Subsingleton.elim γ₁ γ₂)

end FundamentalGroupQuotient

/-! ### Smooth manifold structure on free involution quotients -/

section SmoothQuotient

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M]

/-- The subgroup `Subgroup.zpowers τ` of an arbitrary self-homeomorphism `τ : M ≃ₜ M` acts by
continuous transformations on `M`. -/
theorem continuousConstSMul_zpowers (τ : M ≃ₜ M) :
    ContinuousConstSMul ↥(Subgroup.zpowers τ) M :=
  ⟨fun γ ↦ (γ : M ≃ₜ M).continuous⟩

/-- The subgroup `Subgroup.zpowers τ` generated by a fixed-point-free involutive
self-homeomorphism `τ : M ≃ₜ M` acts freely on `M`. -/
theorem isCancelSMul_zpowers {τ : M ≃ₜ M}
    (hτ_inv : ∀ x, τ (τ x) = x) (hτ_free : ∀ x, τ x ≠ x) :
    IsCancelSMul ↥(Subgroup.zpowers τ) M where
  right_cancel' γ₁ γ₂ x h := by
    set γ : Subgroup.zpowers τ := γ₂⁻¹ * γ₁
    have hfix : γ • x = x := by simp [γ, mul_smul, h]
    rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq hτ_inv).mp γ.property with h1 | hτ
    · exact (inv_mul_eq_one.mp (Subtype.ext h1)).symm
    · exfalso
      have hx : τ x = x := by
        change (γ : M ≃ₜ M) x = x at hfix
        rwa [hτ] at hfix
      exact hτ_free x hx

/-- When `τ : M ≃ₜ M` is an involutive `C^n` self-homeomorphism of a charted space `M`, every
element of `Subgroup.zpowers τ` acts by a `C^n` map. -/
theorem contMDiffConstSMul_zpowers [ChartedSpace H M] {τ : M ≃ₜ M}
    (hτ_inv : ∀ x, τ (τ x) = x) (hτ_smooth : ContMDiff I I n τ) :
    ContMDiffConstSMul I n ↥(Subgroup.zpowers τ) M where
  contMDiff_const_smul γ := by
    rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq hτ_inv).mp γ.property with h1 | hτ
    · have hid : (fun x : M ↦ γ • x) = id := funext fun x ↦ by
        change (γ : M ≃ₜ M) x = x
        rw [h1]; rfl
      rw [hid]
      exact contMDiff_id
    · have hact : (fun x : M ↦ γ • x) = τ := funext fun x ↦ by
        change (γ : M ≃ₜ M) x = τ x
        rw [hτ]
      rw [hact]
      exact hτ_smooth

/-- Induced `ChartedSpace` structure on the orbit quotient of a Hausdorff locally compact charted
space `M` by a fixed-point-free involutive self-homeomorphism `τ`. -/
@[expose, instance_reducible]
noncomputable def orbitRelQuotientChartedSpace
    [T2Space M] [LocallyCompactSpace M] [ChartedSpace H M]
    {τ : M ≃ₜ M} (hτ_inv : ∀ x, τ (τ x) = x) (hτ_free : ∀ x, τ x ≠ x) :
    ChartedSpace H (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) M) :=
  let _ := continuousConstSMul_zpowers τ
  let _ := Homeomorph.properlyDiscontinuousSMul_zpowers hτ_inv
  let _ := isCancelSMul_zpowers hτ_inv hτ_free
  MulAction.instChartedSpaceQuotient

/-- The orbit quotient of a Hausdorff locally compact `C^n` manifold `M` by a fixed-point-free
`C^n` involutive self-homeomorphism `τ` is a `C^n` manifold. -/
theorem isManifold_orbitRelQuotient_zpowers
    [T2Space M] [LocallyCompactSpace M] [ChartedSpace H M] [IsManifold I n M]
    {τ : M ≃ₜ M} (hτ_inv : ∀ x, τ (τ x) = x) (hτ_free : ∀ x, τ x ≠ x)
    (hτ_smooth : ContMDiff I I n τ) :
    let _ := orbitRelQuotientChartedSpace (H := H) hτ_inv hτ_free
    IsManifold I n (MulAction.orbitRel.Quotient (Subgroup.zpowers τ) M) := by
  let _ := continuousConstSMul_zpowers τ
  let _ := Homeomorph.properlyDiscontinuousSMul_zpowers hτ_inv
  let _ := isCancelSMul_zpowers hτ_inv hτ_free
  let _ := contMDiffConstSMul_zpowers (I := I) (n := n) hτ_inv hτ_smooth
  exact TauCeti.instIsManifoldQuotient

/-- For a fixed-point-free `C^n` involutive self-homeomorphism `τ` of a Hausdorff locally compact
`C^n` manifold `M`, the orbit quotient projection is a `C^n` local diffeomorphism. -/
theorem isLocalDiffeomorph_orbitRelQuotientMk_zpowers
    [T2Space M] [LocallyCompactSpace M] [ChartedSpace H M] [IsManifold I n M]
    {τ : M ≃ₜ M} (hτ_inv : ∀ x, τ (τ x) = x) (hτ_free : ∀ x, τ x ≠ x)
    (hτ_smooth : ContMDiff I I n τ) :
    let _ := orbitRelQuotientChartedSpace (H := H) hτ_inv hτ_free
    IsLocalDiffeomorph I I n (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) M)) := by
  let _ := continuousConstSMul_zpowers τ
  let _ := Homeomorph.properlyDiscontinuousSMul_zpowers hτ_inv
  let _ := isCancelSMul_zpowers hτ_inv hτ_free
  let _ := contMDiffConstSMul_zpowers (I := I) (n := n) hτ_inv hτ_smooth
  exact TauCeti.isLocalDiffeomorph_quotientMk

/-- For a fixed-point-free `C^n` involutive self-homeomorphism `τ` of a Hausdorff locally compact
`C^n` manifold `M`, the orbit quotient projection is `C^n`. -/
theorem contMDiff_orbitRelQuotientMk_zpowers
    [T2Space M] [LocallyCompactSpace M] [ChartedSpace H M] [IsManifold I n M]
    {τ : M ≃ₜ M} (hτ_inv : ∀ x, τ (τ x) = x) (hτ_free : ∀ x, τ x ≠ x)
    (hτ_smooth : ContMDiff I I n τ) :
    let _ := orbitRelQuotientChartedSpace (H := H) hτ_inv hτ_free
    ContMDiff I I n (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ) M)) := by
  let _ := orbitRelQuotientChartedSpace (H := H) hτ_inv hτ_free
  exact (isLocalDiffeomorph_orbitRelQuotientMk_zpowers hτ_inv hτ_free hτ_smooth).contMDiff

end SmoothQuotient

end PaperLib.Topology.Covering

end

/-! ### Non-vacuity and sharpness witnesses on `S²` -/

section Witnesses

open Function Set Topology
open scoped Manifold ContDiff
open PaperLib.Topology.Covering

private noncomputable def antipodalUnitSphereTwo :
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨-x.val, by simp⟩
  invFun x := ⟨-x.val, by simp⟩
  left_inv x := Subtype.ext (neg_neg x.val)
  right_inv x := Subtype.ext (neg_neg x.val)
  continuous_toFun :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk fun x ↦ by simp
  continuous_invFun :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk fun x ↦ by simp

private lemma antipodalUnitSphereTwo_involutive
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    antipodalUnitSphereTwo (antipodalUnitSphereTwo x) = x :=
  Subtype.ext (neg_neg x.val)

private lemma antipodalUnitSphereTwo_free
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    antipodalUnitSphereTwo x ≠ x := by
  intro h
  have hneg : -x.val = x.val := congrArg Subtype.val h
  exact (ne_neg_of_mem_unit_sphere ℝ x) (Subtype.ext hneg.symm)

private noncomputable def coordZeroNegIsometry :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ if i = 0 then -x i else x i
      invFun := fun x ↦
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦ if i = 0 then -x i else x i
      left_inv := fun x ↦ by
        ext i
        simp only [WithLp.equiv_symm_apply]
        split_ifs <;> simp
      right_inv := fun x ↦ by
        ext i
        simp only [WithLp.equiv_symm_apply]
        split_ifs <;> simp
      map_add' := fun x y ↦ by
        ext i
        simp only [WithLp.equiv_symm_apply, PiLp.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := fun r x ↦ by
        ext i
        simp only [WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  { L with
    norm_map' := fun x ↦ by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖if i = 0 then -x i else x i‖ ^ 2 = ‖x i‖ ^ 2
      split_ifs <;> simp }

private lemma coordZeroNegIsometry_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordZeroNegIsometry x i = if i = 0 then -x i else x i := rfl

private noncomputable def reflectionUnitSphereTwo :
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨coordZeroNegIsometry x.val, by simp⟩
  invFun x := ⟨coordZeroNegIsometry.symm x.val, by simp⟩
  left_inv x := Subtype.ext (coordZeroNegIsometry.symm_apply_apply x.val)
  right_inv x := Subtype.ext (coordZeroNegIsometry.apply_symm_apply x.val)
  continuous_toFun :=
    (coordZeroNegIsometry.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by
      simp
  continuous_invFun :=
    (coordZeroNegIsometry.symm.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ by
      simp

private lemma reflectionUnitSphereTwo_apply_coe
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (reflectionUnitSphereTwo x : EuclideanSpace ℝ (Fin 3)) = coordZeroNegIsometry x.val := rfl

private noncomputable def reflectionFixedPoint :
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- Non-vacuity witness: the antipodal involution `x ↦ -x` on `S²` yields the real projective
plane `ℝP² = S² / ⟨-id⟩`, a nonempty compact Hausdorff `C^ω` `2`-manifold whose quotient projection
is a `C^ω` local diffeomorphism and regular double cover, with fundamental group isomorphic to
`Multiplicative (ZMod 2)` of cardinality `2`. -/
example :
    let τ := antipodalUnitSphereTwo
    let q := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τ)
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    let _ := orbitRelQuotientChartedSpace (H := EuclideanSpace ℝ (Fin 2))
      antipodalUnitSphereTwo_involutive antipodalUnitSphereTwo_free
    Nonempty (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      CompactSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      T2Space (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsManifold (𝓡 2) ω (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ω q ∧
      ContMDiff (𝓡 2) (𝓡 2) ω q ∧
      IsDoubleCover q ∧
      TauCeti.Deck.IsRegular q ∧
      ¬ SimplyConnectedSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      ∀ x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) x₀ ≃* Multiplicative (ZMod 2)) ∧
          Nat.card (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) x₀) = 2 ∧
          Nontrivial (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers τ)
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) x₀) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let _ : SimplyConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl
  have hsmooth : ContMDiff (𝓡 2) (𝓡 2) ω antipodalUnitSphereTwo :=
    contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin 3)) (m := ω) (n := 2)
  refine ⟨⟨Quotient.mk _ ⟨EuclideanSpace.single 0 1, by simp⟩⟩, Quotient.compactSpace,
    Homeomorph.t2Space_orbitRelQuotient_zpowers antipodalUnitSphereTwo_involutive,
    isManifold_orbitRelQuotient_zpowers antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free hsmooth,
    isLocalDiffeomorph_orbitRelQuotientMk_zpowers antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free hsmooth,
    contMDiff_orbitRelQuotientMk_zpowers antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free hsmooth,
    Homeomorph.isDoubleCover_orbitRelQuotient_zpowers antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free,
    isRegular_orbitRelQuotient_zpowers antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free,
    not_simplyConnectedSpace_orbitRelQuotient antipodalUnitSphereTwo_involutive
      antipodalUnitSphereTwo_free,
    fun x₀ ↦ ⟨⟨orbitRelQuotientFundamentalGroupZMod2Equiv antipodalUnitSphereTwo_involutive
        antipodalUnitSphereTwo_free x₀⟩,
      natCard_fundamentalGroup_orbitRelQuotient antipodalUnitSphereTwo_involutive
        antipodalUnitSphereTwo_free x₀,
      nontrivial_fundamentalGroup_orbitRelQuotient antipodalUnitSphereTwo_involutive
        antipodalUnitSphereTwo_free x₀⟩⟩

/-- Sharpness of fixed-point-freeness: coordinate reflection `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)` on
`S²` is a `C^ω` involutive self-homeomorphism fixing `(0, 1, 0)`, and its orbit projection is not
a covering map (nor a double cover). -/
example :
    (∀ x, reflectionUnitSphereTwo (reflectionUnitSphereTwo x) = x) ∧
    ContMDiff (𝓡 2) (𝓡 2) ω reflectionUnitSphereTwo ∧
    reflectionUnitSphereTwo reflectionFixedPoint = reflectionFixedPoint ∧
    ¬ IsCoveringMap (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers reflectionUnitSphereTwo)
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
    ¬ IsDoubleCover (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers reflectionUnitSphereTwo)
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  let S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hinv : ∀ x, reflectionUnitSphereTwo (reflectionUnitSphereTwo x) = x := fun x ↦ by
    ext i
    simp only [reflectionUnitSphereTwo_apply_coe, coordZeroNegIsometry_apply]
    split_ifs <;> simp
  have hsmooth : ContMDiff (𝓡 2) (𝓡 2) ω reflectionUnitSphereTwo := by
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact (coordZeroNegIsometry.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (m := ω) (n := 2))).codRestrict_sphere
      _
  have hfix : reflectionUnitSphereTwo reflectionFixedPoint = reflectionFixedPoint := by
    ext i
    simp only [reflectionUnitSphereTwo_apply_coe, coordZeroNegIsometry_apply,
      reflectionFixedPoint]
    fin_cases i <;> simp
  have hncov : ¬ IsCoveringMap (Quotient.mk
      (MulAction.orbitRel (Subgroup.zpowers reflectionUnitSphereTwo) S2)) := by
    let q := Quotient.mk (MulAction.orbitRel (Subgroup.zpowers reflectionUnitSphereTwo) S2)
    intro hcov
    let p₁ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    let _ : SimplyConnectedSpace S2 := TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl
    let _ : PreconnectedSpace
        (MulAction.orbitRel.Quotient (Subgroup.zpowers reflectionUnitSphereTwo) S2) := by
      refine ⟨?_⟩
      rw [← Set.image_univ_of_surjective (Quotient.mk_surjective : Function.Surjective q)]
      exact isPreconnected_univ.image q continuous_quotient_mk'.continuousOn
    obtain ⟨ν⟩ := IsCoveringMap.nonempty_fiber_equiv hcov (q reflectionFixedPoint) (q p₁)
    have hsub₀ : Subsingleton (q ⁻¹' {q reflectionFixedPoint}) := by
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ?_⟩
      have orb_eq (z : S2) (hz : q z = q reflectionFixedPoint) : z = reflectionFixedPoint := by
        obtain ⟨γ, hγ⟩ := Quotient.exact hz
        rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq hinv).mp γ.property with h1 | hτ
        · change (γ : S2 ≃ₜ S2) reflectionFixedPoint = z at hγ
          simpa [h1] using hγ.symm
        · change (γ : S2 ≃ₜ S2) reflectionFixedPoint = z at hγ
          simpa [hτ, hfix] using hγ.symm
      exact (orb_eq a ha).trans (orb_eq b hb).symm
    have hsub₁ : Subsingleton (q ⁻¹' {q p₁}) := ν.symm.subsingleton
    have hmem₁ : p₁ ∈ q ⁻¹' {q p₁} := rfl
    have hmem₂ : reflectionUnitSphereTwo p₁ ∈ q ⁻¹' {q p₁} :=
      Quotient.sound (s := MulAction.orbitRel (Subgroup.zpowers reflectionUnitSphereTwo) S2)
        ⟨⟨reflectionUnitSphereTwo, Subgroup.mem_zpowers _⟩, rfl⟩
    have heq : reflectionUnitSphereTwo p₁ = p₁ :=
      congrArg Subtype.val
        (Subsingleton.elim ⟨reflectionUnitSphereTwo p₁, hmem₂⟩ ⟨p₁, hmem₁⟩)
    have h0 := congrArg (fun x : S2 ↦ x.val 0) heq
    have h0' : -(1 : ℝ) = 1 := by
      simpa [reflectionUnitSphereTwo_apply_coe, coordZeroNegIsometry_apply, p₁] using h0
    norm_num at h0'
  exact ⟨hinv, hsmooth, hfix, hncov, fun h ↦ hncov h.isCoveringMap⟩

/-- Sharpness of connectedness / simple-connectivity: coordinate swap on `S² ⊕ S²` is a
fixed-point-free involution giving a double cover, yet `S² ⊕ S²` is not preconnected and its
quotient is homeomorphic to `S²`, hence simply connected with `|π₁| = 1 ≠ 2`. -/
example :
    let σ := Homeomorph.sumComm ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (∀ e, σ (σ e) = e) ∧
    (∀ e, σ e ≠ e) ∧
    IsDoubleCover (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ)
      (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))) ∧
    ¬ PreconnectedSpace (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    Nonempty (MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
      (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    SimplyConnectedSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
      (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
    ∀ x₀ : MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
        (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Nat.card (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
          (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) x₀) = 1 ∧
        IsEmpty (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
          (Sum ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
            ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) x₀ ≃*
          Multiplicative (ZMod 2)) := by
  dsimp only
  let S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let σ : (S2 ⊕ S2) ≃ₜ (S2 ⊕ S2) := Homeomorph.sumComm S2 S2
  have hinv : ∀ e, σ (σ e) = e := fun e ↦ by cases e <;> rfl
  have hfree : ∀ e, σ e ≠ e := fun e ↦ by cases e <;> simp [σ]
  have hnot_pre : ¬ PreconnectedSpace (S2 ⊕ S2) := by
    intro h
    let e₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨z, _, hzL, hzR⟩ := h.isPreconnected_univ (Set.range Sum.inl) (Set.range Sum.inr)
      isOpen_range_inl isOpen_range_inr
      (fun x _ ↦ by
        cases x with
        | inl a => exact Or.inl ⟨a, rfl⟩
        | inr b => exact Or.inr ⟨b, rfl⟩)
      ⟨Sum.inl e₀, trivial, ⟨e₀, rfl⟩⟩ ⟨Sum.inr e₀, trivial, ⟨e₀, rfl⟩⟩
    obtain ⟨a, ha⟩ := hzL
    obtain ⟨b, hb⟩ := hzR
    cases (ha.trans hb.symm)
  let qHomeo : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (S2 ⊕ S2) ≃ₜ S2 :=
    { toFun := Quotient.lift (Sum.elim id id) fun x y hxy ↦ by
        obtain ⟨γ, hγ⟩ := hxy
        rcases (Homeomorph.mem_zpowers_iff_eq_one_or_eq hinv).mp γ.property with h1 | hτ
        · have hyx : y = x := by
            change (γ : _ ≃ₜ _) y = x at hγ
            simpa [h1] using hγ
          rw [hyx]
        · have hyx : σ y = x := by
            change (γ : _ ≃ₜ _) y = x at hγ
            simpa [hτ] using hγ
          rw [← hyx]
          cases y <;> rfl
      invFun := fun x ↦ Quotient.mk _ (Sum.inl x)
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h e =>
        cases e with
        | inl x => rfl
        | inr x => exact Quotient.sound ⟨⟨σ, Subgroup.mem_zpowers _⟩, rfl⟩
      right_inv := fun _ ↦ rfl
      continuous_toFun := (Continuous.sumElim continuous_id continuous_id).quotient_lift _
      continuous_invFun := continuous_quotient_mk'.comp continuous_inl }
  let _ : SimplyConnectedSpace S2 := TauCeti.simplyConnectedSpace_sphere_euclideanSpace le_rfl
  have hsc : SimplyConnectedSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (S2 ⊕ S2)) :=
    qHomeo.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨hinv, hfree, Homeomorph.isDoubleCover_orbitRelQuotient_zpowers hinv hfree, hnot_pre,
    ⟨qHomeo⟩, hsc, fun x₀ ↦ ?_⟩
  have hcard : Nat.card (FundamentalGroup (MulAction.orbitRel.Quotient (Subgroup.zpowers σ)
      (S2 ⊕ S2)) x₀) = 1 := Nat.card_unique
  refine ⟨hcard, ⟨fun e ↦ ?_⟩⟩
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have he := Nat.card_congr e.toEquiv
  rw [hcard, h2] at he
  omega

end Witnesses
