/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Connectedness Pullbacks Along Quotient Maps and Connected Group Actions

Connectedness pullbacks along quotient maps (and continuous closed or open surjections) with
preconnected fibers, orbit and total-space connectedness under continuous actions of connected
monoids and groups, a positive witness (`Circle` acting on `ℂˣ`), and a sharpness witness
(disconnected `ℤˣ` acting on `({-1, 1} : Set ℝ)` with singleton connected quotient), all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `MulAction.signPairSubMul`: the two-point subset `{-1, 1} ⊆ ℝ` as a `SubMulAction ℤˣ ℝ`.

## Main results

* `Topology.IsQuotientMap.preconnectedSpace_of_isPreconnected_preimage`,
  `Topology.IsQuotientMap.preconnectedSpace_iff_of_isPreconnected_preimage`,
  `Topology.IsQuotientMap.connectedSpace_of_isPreconnected_preimage`,
  `Topology.IsQuotientMap.connectedSpace_iff_of_isPreconnected_preimage`: preconnectedness and
  connectedness pullbacks and equivalences along quotient maps with preconnected fibers.
* `IsClosedMap.preconnectedSpace_of_isPreconnected_preimage`,
  `IsClosedMap.connectedSpace_of_isPreconnected_preimage`,
  `IsClosedMap.connectedSpace_iff_of_isPreconnected_preimage`,
  `IsOpenMap.preconnectedSpace_of_isPreconnected_preimage`,
  `IsOpenMap.connectedSpace_of_isPreconnected_preimage`,
  `IsOpenMap.connectedSpace_iff_of_isPreconnected_preimage`: corresponding pullbacks and
  equivalences along continuous closed or open surjections.
* `MulAction.isPreconnected_orbit`, `MulAction.isConnected_orbit`,
  `MulAction.preconnectedSpace_of_orbitRelQuotient`,
  `MulAction.preconnectedSpace_iff_orbitRelQuotient`,
  `MulAction.connectedSpace_of_orbitRelQuotient`,
  `MulAction.connectedSpace_iff_orbitRelQuotient`,
  `MulAction.preconnectedSpace_of_isQuotientMap_orbit_fibers`,
  `MulAction.connectedSpace_of_isQuotientMap_orbit_fibers`,
  `MulAction.connectedSpace_of_compact_t2_orbit_fibers` (together with their `@[to_additive]`
  `AddAction` counterparts): connectedness of orbits and total spaces under continuous actions of
  connected monoids and groups.
* `MulAction.nontrivial_orbitRelQuotient_circle_units_complex`,
  `MulAction.connectedSpace_orbitRelQuotient_circle_units_complex`,
  `MulAction.connectedSpace_units_complex_of_circle_action`: positive witness via the `Circle`
  action on `ℂˣ`.
* `MulAction.not_preconnectedSpace_units_int`, `MulAction.not_connectedSpace_units_int`,
  `MulAction.isPretransitive_units_int_signPairSubMul`,
  `MulAction.connectedSpace_orbitRelQuotient_units_int_signPairSubMul`,
  `MulAction.not_preconnectedSpace_signPairSubMul`, `MulAction.not_connectedSpace_signPairSubMul`,
  `MulAction.exists_connected_orbitRelQuotient_not_connectedSpace`: sharpness witness showing
  that connectedness of the acting group cannot be dropped.

## References

* N. Bourbaki, *Elements of mathematics. General topology. Part 1*, Hermann, Paris;
  Addison-Wesley, 1966, `MR0205210`.
* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN `0131816292`.
* R. Engelking, *General topology*, Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN `3885380064`, `MR1039321`.
-/

public section

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Pulling back preconnectedness along a quotient map with preconnected point fibers. -/
theorem IsQuotientMap.preconnectedSpace_of_isPreconnected_preimage [PreconnectedSpace Y]
    (hf : IsQuotientMap f) (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X := by
  rcases isEmpty_or_nonempty X with hX | hne
  · exact ⟨by rw [Set.univ_eq_empty_iff.mpr hX]; exact isPreconnected_empty⟩
  · have : ConnectedSpace Y := ⟨⟨f hne.some⟩⟩
    exact ⟨by
      simpa only [Set.preimage_univ] using (hf.isCoinducing.isConnected_preimage_of_isClosed
        (fun y ↦ ⟨hf.surjective y, hfib y⟩) isClosed_univ isConnected_univ).isPreconnected⟩

/-- Preconnectedness equivalence for a quotient map `f : X → Y` with preconnected fibers. -/
theorem IsQuotientMap.preconnectedSpace_iff_of_isPreconnected_preimage (hf : IsQuotientMap f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X ↔ PreconnectedSpace Y := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ hf.preconnectedSpace_of_isPreconnected_preimage hfib⟩
  rcases isEmpty_or_nonempty X with hX | hne
  · exact ⟨by rw [Set.univ_eq_empty_iff.mpr ⟨fun y ↦ (hf.surjective y).elim fun x _ ↦
      hX.false x⟩]; exact isPreconnected_empty⟩
  · exact have : ConnectedSpace X := ⟨hne⟩; (hf.surjective.connectedSpace hf.continuous).1

/-- Pulling back connectedness along a quotient map with preconnected point fibers. -/
theorem IsQuotientMap.connectedSpace_of_isPreconnected_preimage [ConnectedSpace Y]
    (hf : IsQuotientMap f) (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X :=
  have : PreconnectedSpace X := hf.preconnectedSpace_of_isPreconnected_preimage hfib
  ⟨let ⟨x, _⟩ := hf.surjective (Classical.arbitrary Y); ⟨x⟩⟩

/-- Connectedness equivalence for a quotient map `f : X → Y` with preconnected fibers. -/
theorem IsQuotientMap.connectedSpace_iff_of_isPreconnected_preimage (hf : IsQuotientMap f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X ↔ ConnectedSpace Y :=
  ⟨fun _ ↦ hf.surjective.connectedSpace hf.continuous,
    fun _ ↦ hf.connectedSpace_of_isPreconnected_preimage hfib⟩

end Topology

section ClosedAndOpenQuotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- Pullback of preconnectedness along a continuous closed surjection with preconnected fibers. -/
theorem IsClosedMap.preconnectedSpace_of_isPreconnected_preimage [PreconnectedSpace Y]
    (hcl : IsClosedMap f) (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X :=
  (hcl.isQuotientMap hcont hsurj).preconnectedSpace_of_isPreconnected_preimage hfib

/-- Pullback of connectedness along a continuous closed surjection with preconnected fibers. -/
theorem IsClosedMap.connectedSpace_of_isPreconnected_preimage [ConnectedSpace Y]
    (hcl : IsClosedMap f) (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X :=
  (hcl.isQuotientMap hcont hsurj).connectedSpace_of_isPreconnected_preimage hfib

/-- Connectedness equivalence for a continuous closed surjection with preconnected fibers. -/
theorem IsClosedMap.connectedSpace_iff_of_isPreconnected_preimage (hcl : IsClosedMap f)
    (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X ↔ ConnectedSpace Y :=
  (hcl.isQuotientMap hcont hsurj).connectedSpace_iff_of_isPreconnected_preimage hfib

/-- Pullback of preconnectedness along a continuous open surjection with preconnected fibers. -/
theorem IsOpenMap.preconnectedSpace_of_isPreconnected_preimage [PreconnectedSpace Y]
    (hop : IsOpenMap f) (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : PreconnectedSpace X :=
  (hop.isQuotientMap hcont hsurj).preconnectedSpace_of_isPreconnected_preimage hfib

/-- Pullback of connectedness along a continuous open surjection with preconnected fibers. -/
theorem IsOpenMap.connectedSpace_of_isPreconnected_preimage [ConnectedSpace Y]
    (hop : IsOpenMap f) (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X :=
  (hop.isQuotientMap hcont hsurj).connectedSpace_of_isPreconnected_preimage hfib

/-- Connectedness equivalence for a continuous open surjection with preconnected fibers. -/
theorem IsOpenMap.connectedSpace_iff_of_isPreconnected_preimage (hop : IsOpenMap f)
    (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ y : Y, IsPreconnected (f ⁻¹' {y})) : ConnectedSpace X ↔ ConnectedSpace Y :=
  (hop.isQuotientMap hcont hsurj).connectedSpace_iff_of_isPreconnected_preimage hfib

end ClosedAndOpenQuotient

namespace MulAction

section MonoidOrbit
variable {G X : Type*} [Monoid G] [TopologicalSpace G] [PreconnectedSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Every orbit `MulAction.orbit G x` of a continuous preconnected monoid action is preconnected. -/
@[to_additive /-- Every `AddAction.orbit G x` of a preconnected action is preconnected. -/]
theorem isPreconnected_orbit (x : X) : IsPreconnected (orbit G x) :=
  isPreconnected_range (continuous_id.smul continuous_const)

/-- Every orbit `MulAction.orbit G x` of a continuous preconnected monoid action is connected. -/
@[to_additive /-- Every `AddAction.orbit G x` of a preconnected action is connected. -/]
theorem isConnected_orbit (x : X) : IsConnected (orbit G x) :=
  ⟨⟨x, mem_orbit_self x⟩, isPreconnected_orbit x⟩
end MonoidOrbit

/-- `X` is preconnected when `G` is a preconnected group acting continuously and
`MulAction.orbitRel.Quotient G X` is preconnected. -/
@[to_additive /-- `X` is preconnected when `AddAction.orbitRel.Quotient G X` is preconnected. -/]
theorem preconnectedSpace_of_orbitRelQuotient (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [PreconnectedSpace (orbitRel.Quotient G X)] : PreconnectedSpace X := by
  refine (isQuotientMap_quotient_mk' (s := orbitRel G X))
    |>.preconnectedSpace_of_isPreconnected_preimage fun q ↦ ?_
  induction q using Quotient.inductionOn with | h x₀ =>
  have hfib : Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x₀} = orbit G x₀ := by
    ext x; simp [Quotient.eq, orbitRel_apply]
  change IsPreconnected (Quotient.mk (orbitRel G X) ⁻¹' {Quotient.mk (orbitRel G X) x₀})
  exact hfib ▸ isPreconnected_orbit x₀

/-- `X` is preconnected iff `MulAction.orbitRel.Quotient G X` is preconnected. -/
@[to_additive /-- `X` is preconnected iff `AddAction.orbitRel.Quotient G X` is preconnected. -/]
theorem preconnectedSpace_iff_orbitRelQuotient (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : PreconnectedSpace X ↔ PreconnectedSpace (orbitRel.Quotient G X) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ preconnectedSpace_of_orbitRelQuotient G⟩
  rcases isEmpty_or_nonempty X with hX | hne
  · exact ⟨by rw [Set.univ_eq_empty_iff.mpr ⟨Quotient.ind hX.false⟩]; exact isPreconnected_empty⟩
  · exact have : ConnectedSpace X := ⟨hne⟩
      (inferInstance : ConnectedSpace (orbitRel.Quotient G X)).toPreconnectedSpace

/-- `X` is connected when `G` is a preconnected group acting continuously and
`MulAction.orbitRel.Quotient G X` is connected. -/
@[to_additive /-- `X` is connected when `AddAction.orbitRel.Quotient G X` is connected. -/]
theorem connectedSpace_of_orbitRelQuotient (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [ConnectedSpace (orbitRel.Quotient G X)] : ConnectedSpace X :=
  have : PreconnectedSpace X := preconnectedSpace_of_orbitRelQuotient G
  ⟨let ⟨x, _⟩ := Quotient.mk_surjective (Classical.arbitrary (orbitRel.Quotient G X)); ⟨x⟩⟩

/-- `X` is connected iff `MulAction.orbitRel.Quotient G X` is connected. -/
@[to_additive /-- `X` is connected iff `AddAction.orbitRel.Quotient G X` is connected. -/]
theorem connectedSpace_iff_orbitRelQuotient (G : Type*) {X : Type*} [Group G]
    [TopologicalSpace G] [PreconnectedSpace G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : ConnectedSpace X ↔ ConnectedSpace (orbitRel.Quotient G X) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ connectedSpace_of_orbitRelQuotient G⟩

section QuotientOrbitFibers
variable {G X Y : Type*} [Monoid G] [TopologicalSpace G] [PreconnectedSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]

/-- Pullback of preconnectedness along a quotient map whose fibers are `G`-orbits. -/
@[to_additive /-- Pullback of preconnectedness along a quotient map with `G`-orbit fibers. -/]
theorem preconnectedSpace_of_isQuotientMap_orbit_fibers [PreconnectedSpace Y] {f : X → Y}
    (hf : Topology.IsQuotientMap f)
    (hfib : ∀ x₁ x₂ : X, f x₁ = f x₂ ↔ ∃ g : G, g • x₁ = x₂) : PreconnectedSpace X := by
  refine hf.preconnectedSpace_of_isPreconnected_preimage fun y ↦ ?_
  obtain ⟨x₀, rfl⟩ := hf.surjective y
  have hpre : f ⁻¹' {f x₀} = orbit G x₀ := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_orbit_iff]
    exact eq_comm.trans (hfib x₀ x)
  exact hpre ▸ isPreconnected_orbit x₀

/-- Pullback of connectedness along a quotient map whose fibers are `G`-orbits. -/
@[to_additive /-- Pullback of connectedness along a quotient map with `G`-orbit fibers. -/]
theorem connectedSpace_of_isQuotientMap_orbit_fibers [ConnectedSpace Y] {f : X → Y}
    (hf : Topology.IsQuotientMap f)
    (hfib : ∀ x₁ x₂ : X, f x₁ = f x₂ ↔ ∃ g : G, g • x₁ = x₂) : ConnectedSpace X :=
  have : PreconnectedSpace X := preconnectedSpace_of_isQuotientMap_orbit_fibers hf hfib
  ⟨let ⟨x, _⟩ := hf.surjective (Classical.arbitrary Y); ⟨x⟩⟩

/-- Pullback of connectedness along a compact-to-Hausdorff surjection with `G`-orbit fibers. -/
@[to_additive /-- Pullback of connectedness along a compact-to-Hausdorff surjection. -/]
theorem connectedSpace_of_compact_t2_orbit_fibers [CompactSpace X] [T2Space Y] [ConnectedSpace Y]
    {f : X → Y} (hcont : Continuous f) (hsurj : Function.Surjective f)
    (hfib : ∀ x₁ x₂ : X, f x₁ = f x₂ ↔ ∃ g : G, g • x₁ = x₂) : ConnectedSpace X :=
  connectedSpace_of_isQuotientMap_orbit_fibers
    (Topology.IsQuotientMap.of_surjective_continuous hsurj hcont) hfib
end QuotientOrbitFibers

section PositiveWitness
private noncomputable def radiusToUnitsComplex (r : Set.Ioi (0 : ℝ)) : ℂˣ :=
  Units.mk0 (r.1 : ℂ) (Complex.ofReal_ne_zero.mpr r.2.ne')

/-- The orbit space `MulAction.orbitRel.Quotient Circle ℂˣ` is nontrivial. -/
theorem nontrivial_orbitRelQuotient_circle_units_complex :
    Nontrivial (orbitRel.Quotient Circle ℂˣ) := by
  refine ⟨Quotient.mk (orbitRel Circle ℂˣ) 1,
    Quotient.mk (orbitRel Circle ℂˣ) (Units.mk0 2 two_ne_zero), fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := Quotient.exact h; dsimp only at hz
  have hnorm : ‖((z : ℂ) * (2 : ℂ))‖ = ‖(1 : ℂ)‖ := by
    simpa [Units.val_smul, Circle.smul_def, smul_eq_mul] using congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) hz
  rw [norm_mul, z.norm_coe, one_mul] at hnorm; norm_num at hnorm

/-- Positive witness: `MulAction.orbitRel.Quotient Circle ℂˣ` is connected via `Set.Ioi 0`. -/
theorem connectedSpace_orbitRelQuotient_circle_units_complex :
    ConnectedSpace (orbitRel.Quotient Circle ℂˣ) := by
  have : PreconnectedSpace (Set.Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  have : ConnectedSpace (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine Function.Surjective.connectedSpace (f := Quotient.mk (orbitRel Circle ℂˣ) ∘
    radiusToUnitsComplex) (fun q ↦ ?_) (continuous_quot_mk.comp <| Units.continuous_iff.mpr
      ⟨Complex.continuous_ofReal.comp continuous_subtype_val,
        (Complex.continuous_ofReal.comp continuous_subtype_val).inv₀
          fun r ↦ Complex.ofReal_ne_zero.mpr r.2.ne'⟩)
  induction q using Quotient.inductionOn with | h u =>
  let r : Set.Ioi (0 : ℝ) := ⟨‖(u : ℂ)‖, norm_pos_iff.mpr u.ne_zero⟩
  let z : Circle := ⟨(u : ℂ) / (r.1 : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r.2.le,
      div_self (norm_ne_zero_iff.mpr u.ne_zero)]⟩
  refine ⟨r, Quotient.sound ⟨z⁻¹, inv_smul_eq_iff.mpr (Units.ext ?_).symm⟩⟩
  exact div_mul_cancel₀ (u : ℂ) (Complex.ofReal_ne_zero.mpr r.2.ne')

/-- Positive witness: `ℂˣ` is connected via the continuous `Circle` action on `ℂˣ` and the
connected orbit quotient `MulAction.orbitRel.Quotient Circle ℂˣ`. -/
theorem connectedSpace_units_complex_of_circle_action : ConnectedSpace ℂˣ := by
  have hcoe : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_induced_dom
  have : ContinuousSMul Circle ℂˣ := ⟨Units.isEmbedding_embedProduct.isInducing.continuous_iff.mpr
    (Continuous.prodMk
      (by simp only [Units.val_smul, Circle.smul_def, smul_eq_mul]; exact continuous_mul.comp
            ((hcoe.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd)))
      (by simp only [Units.smul_inv, Units.val_smul, Circle.smul_def, smul_eq_mul, Circle.coe_inv]
          exact MulOpposite.continuous_op.comp <| continuous_mul.comp
            (((hcoe.comp continuous_fst).inv₀ fun p ↦ p.1.coe_ne_zero).prodMk
              (Units.continuous_coe_inv.comp continuous_snd))))⟩
  have := connectedSpace_orbitRelQuotient_circle_units_complex
  exact connectedSpace_of_orbitRelQuotient Circle
end PositiveWitness

section SharpnessWitness
/-- The symmetric pair `{-1, 1} ⊆ ℝ` as a `SubMulAction` under the sign action of `ℤˣ`. -/
@[expose] def signPairSubMul : SubMulAction ℤˣ ℝ where
  carrier := ({-1, 1} : Set ℝ)
  smul_mem' u x hx := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa only [one_smul] using hx
    · rcases hx with rfl | rfl <;> simp [Units.smul_def]

/-- Definitional unfolding of `MulAction.signPairSubMul`. -/
lemma signPairSubMul_def : signPairSubMul =
    (⟨({-1, 1} : Set ℝ), fun u _ hx ↦ signPairSubMul.smul_mem' u hx⟩ : SubMulAction ℤˣ ℝ) := rfl

/-- Underlying set of `MulAction.signPairSubMul`. -/
@[simp, grind =] lemma coe_signPairSubMul : (signPairSubMul : Set ℝ) = {-1, 1} := rfl

/-- Membership characterization for `MulAction.signPairSubMul`. -/
@[simp, grind =] lemma mem_signPairSubMul {x : ℝ} : x ∈ signPairSubMul ↔ x = -1 ∨ x = 1 :=
  Set.mem_insert_iff

/-- `ℤˣ` carries the discrete topology and is not preconnected. -/
theorem not_preconnectedSpace_units_int : ¬ PreconnectedSpace ℤˣ := fun _ ↦ by
  rcases isClopen_iff.mp (isClopen_discrete ({(1 : ℤˣ)} : Set ℤˣ)) with hemp | huniv
  · exact Set.singleton_ne_empty (1 : ℤˣ) hemp
  · exact (by decide : (-1 : ℤˣ) ≠ 1) (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (-1)))

/-- `ℤˣ` is not connected. -/
theorem not_connectedSpace_units_int : ¬ ConnectedSpace ℤˣ :=
  fun h ↦ not_preconnectedSpace_units_int h.toPreconnectedSpace

/-- The sign action of `ℤˣ` on `MulAction.signPairSubMul` is pretransitive. -/
theorem isPretransitive_units_int_signPairSubMul : IsPretransitive ℤˣ signPairSubMul where
  exists_smul_eq := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases mem_signPairSubMul.mp hx with rfl | rfl <;>
      rcases mem_signPairSubMul.mp hy with rfl | rfl <;>
      first | exact ⟨1, Subtype.ext (one_smul _ _)⟩
            | exact ⟨-1, Subtype.ext (by simp [Units.smul_def])⟩

/-- `MulAction.orbitRel.Quotient ℤˣ signPairSubMul` is a singleton and hence connected. -/
theorem connectedSpace_orbitRelQuotient_units_int_signPairSubMul :
    ConnectedSpace (orbitRel.Quotient ℤˣ signPairSubMul) :=
  have := isPretransitive_units_int_signPairSubMul
  have : Subsingleton (orbitRel.Quotient ℤˣ signPairSubMul) :=
    (pretransitive_iff_subsingleton_quotient ℤˣ signPairSubMul).mp this
  ⟨⟨Quotient.mk (orbitRel ℤˣ signPairSubMul) ⟨1, mem_signPairSubMul.mpr (Or.inr rfl)⟩⟩⟩

/-- The two-point subspace `({-1, 1} : Set ℝ)` (`MulAction.signPairSubMul`) is not preconnected. -/
theorem not_preconnectedSpace_signPairSubMul : ¬ PreconnectedSpace signPairSubMul := fun _ ↦ by
  let U : Set signPairSubMul := {x | (0 : ℝ) < x.1}
  have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
  have hU_eq : U = {x : signPairSubMul | (0 : ℝ) ≤ x.1} := by
    ext x; rcases mem_signPairSubMul.mp x.2 with hx | hx <;>
      [ (simp [U, hx]; norm_num); simp [U, hx] ]
  have hU_closed : IsClosed U := hU_eq ▸ isClosed_Ici.preimage continuous_subtype_val
  rcases isClopen_iff.mp ⟨hU_closed, hU_open⟩ with hemp | huniv
  · exact Set.eq_empty_iff_forall_notMem.mp hemp
      ⟨1, mem_signPairSubMul.mpr (Or.inr rfl)⟩ (show (0 : ℝ) < 1 from zero_lt_one)
  · exact (by norm_num : ¬ ((0 : ℝ) < -1)) (show (⟨-1, mem_signPairSubMul.mpr (Or.inl rfl)⟩ :
      signPairSubMul) ∈ U from huniv ▸ Set.mem_univ _)

/-- The two-point subspace `({-1, 1} : Set ℝ)` (`MulAction.signPairSubMul`) is not connected. -/
theorem not_connectedSpace_signPairSubMul : ¬ ConnectedSpace signPairSubMul :=
  fun h ↦ not_preconnectedSpace_signPairSubMul h.toPreconnectedSpace

/-- Sharpness witness: connectedness of `G` cannot be omitted from
`MulAction.connectedSpace_of_orbitRelQuotient`. -/
theorem exists_connected_orbitRelQuotient_not_connectedSpace :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TopologicalSpace X)
      (_ : MulAction G X) (_ : ContinuousSMul G X), ¬ ConnectedSpace G ∧
        ConnectedSpace (orbitRel.Quotient G X) ∧ Nontrivial X ∧ ¬ ConnectedSpace X :=
  ⟨ℤˣ, signPairSubMul, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_connectedSpace_units_int, connectedSpace_orbitRelQuotient_units_int_signPairSubMul,
    ⟨⟨-1, mem_signPairSubMul.mpr (Or.inl rfl)⟩, ⟨1, mem_signPairSubMul.mpr (Or.inr rfl)⟩,
      by norm_num⟩, not_connectedSpace_signPairSubMul⟩
end SharpnessWitness

end MulAction
