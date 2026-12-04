/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Seifert.SeifertFibration
public import PaperLib.LowDimTopology.Seifert.SeifertGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Orientation.Basic

import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Sphere.Connected

/-!
# Smooth Circle Actions on Closed Orientable 3-Manifolds (Seifert–Raymond–Scott)

Canonical missing-pillar megatheorem and infrastructure (under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) for smooth fixed-point-free effective circle actions on closed
connected orientable smooth 3-manifolds, connecting `AddCircle` actions and `FundamentalGroup` orbit
loops to `TauCeti.IsSeifertFibration` and `TauCeti.OrientableSeifertGroup`.

## Main definitions

* `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicity`: point orbit multiplicity
  `Nat.card (AddAction.stabilizer (AddCircle T₀) x)`.
* `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicityQuotient`: orbit multiplicity descended
  to the circle-orbit quotient `M / AddCircle T₀`.
* `PaperLib.LowDimTopology.Seifert.circleOrbitLoop` and
  `PaperLib.LowDimTopology.Seifert.circleOrbitLoopClass`: parameterized orbit loop
  `s ↦ [s * T₀] +ᵥ x` and its fundamental-group class in `FundamentalGroup M x`.
* `PaperLib.LowDimTopology.Seifert.prodAddCircleAction`,
  `PaperLib.LowDimTopology.Seifert.prodAddCircleOrbitHomeomorph`,
  `PaperLib.LowDimTopology.Seifert.doubleAddCircleAction`,
  `PaperLib.LowDimTopology.Seifert.doubleAddCircleOrbitHomeomorph`,
  `PaperLib.LowDimTopology.Seifert.boolProdAddCircleAction`,
  `PaperLib.LowDimTopology.Seifert.boolProdAddCircleOrbitHomeomorph`: canonical principal,
  2-fold non-effective, and disconnected circle actions and their orbit-space homeomorphisms.

## Main results

* `PaperLib.LowDimTopology.Seifert.stabilizer_vadd_eq_self`,
  `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicity_vadd`,
  `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot`,
  `PaperLib.LowDimTopology.Seifert.circleOrbitLoopClass_eq_one_iff`,
  `PaperLib.LowDimTopology.Seifert.isEmpty_coneOrbit_iff_forall_stabilizer_eq_bot`: orbit invariance
  and regular/free-action characterizations under standard Lean axioms.
* `PaperLib.LowDimTopology.Seifert.sphere2_prod_addCircle_hypotheses`,
  `PaperLib.LowDimTopology.Seifert.isSeifertFibration_sphere2_prod_addCircle`: 3D base-case
  verification on `S² × AddCircle T₀` (`0 < T₀`) under standard Lean axioms.
* `PaperLib.LowDimTopology.Seifert.doubleAddCircleAction_hypotheses_without_faithful`,
  `PaperLib.LowDimTopology.Seifert.infinite_coneOrbit_doubleAddCircleAction_sphere2`,
  `PaperLib.LowDimTopology.Seifert.isEmpty_fin_equiv_coneOrbit_doubleAddCircleAction_sphere2`,
  `PaperLib.LowDimTopology.Seifert.not_connectedSpace_bool_prod_sphere2`,
  `PaperLib.LowDimTopology.Seifert.not_connectedSpace_bool_prod_sphere2_orbitQuotient`,
  `PaperLib.LowDimTopology.Seifert.isEmpty_bool_prod_sphere2_orbitQuotient_homeomorph_sphere2`:
  sharpness counterexamples showing neither `FaithfulVAdd` nor `ConnectedSpace` can be dropped.
* `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three`: Seifert–Raymond–Scott
  structure `megatheorem` for smooth fixed-point-free effective circle actions on closed connected
  orientable 3-manifolds.
* `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three_isSeifertFibration`,
  `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three_isSeifertFibered`,
  `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three_modelWithCornersSelf`,
  `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_euclideanThree`,
  `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three_of_free`:
  `@[megatheorem_corollary]` consequences.

## References

* H. Seifert, *Topologie dreidimensionaler gefaserter Räume*, Acta Math. **60** (1933), 147–238.
  DOI: `10.1007/BF02398271`.
* F. Raymond, *Classification of the actions of the circle on 3-manifolds*, Trans. Amer. Math. Soc.
  **131** (1968), 51–78. DOI: `10.1090/S0002-9947-1968-0219086-9`.
* P. Scott, *The geometries of 3-manifolds*, Bull. London Math. Soc. **15** (1983), no. 5, 401–487,
  §3 and Lemma 3.2. DOI: `10.1112/blms/15.5.401`.
* P. Orlik, *Seifert Manifolds*, Lecture Notes in Mathematics **291**, Springer-Verlag, 1972.
  DOI: `10.1007/bfb0060329`.
* B. Martelli, *An Introduction to Geometric Topology*, 2016.
  DOI: `10.48550/arXiv.1610.02592`.
-/

public section

open Metric Set TauCeti Topology
open scoped ContDiff Manifold commutatorElement

namespace PaperLib.LowDimTopology.Seifert

/-! ### 1. Circle-Action Invariants and Structural Lemmas (under standard Lean axioms)-/

section CircleActionInvariants

/-- Orbit multiplicity of a point `x : M` under an `AddCircle T₀`-action, defined as the
cardinality `Nat.card` of its stabilizer subgroup in `AddCircle T₀` (`0` if infinite). -/
@[expose] noncomputable def circleOrbitMultiplicity (T₀ : ℝ) {M : Type*}
    [AddAction (AddCircle T₀) M] (x : M) : ℕ :=
  Nat.card (AddAction.stabilizer (AddCircle T₀) x)

/-- Explicit formula for `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicity`. -/
theorem circleOrbitMultiplicity_def (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M] (x : M) :
    circleOrbitMultiplicity T₀ x = Nat.card (AddAction.stabilizer (AddCircle T₀) x) := rfl

/-- Because `AddCircle T₀` is commutative, point stabilizers are constant along each circle
orbit. -/
theorem stabilizer_vadd_eq_self (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (θ : AddCircle T₀) (x : M) :
    AddAction.stabilizer (AddCircle T₀) (θ +ᵥ x) = AddAction.stabilizer (AddCircle T₀) x := by
  ext φ
  simp only [AddAction.mem_stabilizer_iff]
  rw [← add_vadd, add_comm φ θ, add_vadd]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (θ +ᵥ ·) h⟩
  have hcancel := congrArg ((-θ) +ᵥ ·) h
  simpa [← add_vadd] using hcancel

/-- Orbit multiplicity is invariant under translation by elements of `AddCircle T₀`. -/
@[simp, grind =]
theorem circleOrbitMultiplicity_vadd (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (θ : AddCircle T₀) (x : M) :
    circleOrbitMultiplicity T₀ (θ +ᵥ x) = circleOrbitMultiplicity T₀ x := by
  rw [circleOrbitMultiplicity_def, circleOrbitMultiplicity_def, stabilizer_vadd_eq_self]

/-- Unconditional characterization of regular (`multiplicity = 1`) circle orbits:
`circleOrbitMultiplicity T₀ x = 1` if and only if the stabilizer of `x` is trivial (`= ⊥`). -/
theorem circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot (T₀ : ℝ) {M : Type*}
    [AddAction (AddCircle T₀) M] (x : M) :
    circleOrbitMultiplicity T₀ x = 1 ↔ AddAction.stabilizer (AddCircle T₀) x = ⊥ := by
  rw [circleOrbitMultiplicity_def, Nat.card_eq_one_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    rw [eq_bot_iff]
    intro θ hθ
    have hθu : (⟨θ, hθ⟩ : AddAction.stabilizer (AddCircle T₀) x) = u := hu ⟨θ, hθ⟩
    have h0u : (0 : AddAction.stabilizer (AddCircle T₀) x) = u := hu 0
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val (hθu.trans h0u.symm))
  · intro hbot
    refine ⟨0, fun y ↦ Subtype.ext ?_⟩
    have hy : y.1 ∈ (⊥ : AddSubgroup (AddCircle T₀)) := hbot ▸ y.2
    exact AddSubgroup.mem_bot.mp hy

/-- Orbit multiplicity descended to the circle-orbit quotient `M / AddCircle T₀`. -/
@[expose] noncomputable def circleOrbitMultiplicityQuotient (T₀ : ℝ) {M : Type*}
    [AddAction (AddCircle T₀) M] : AddAction.orbitRel.Quotient (AddCircle T₀) M → ℕ :=
  Quotient.lift (circleOrbitMultiplicity T₀) fun x y hxy ↦ by
    obtain ⟨θ, hθ⟩ := (AddAction.orbitRel_apply (G := AddCircle T₀) (a := x) (b := y)).mp hxy
    rw [← (hθ : θ +ᵥ y = x)]
    exact circleOrbitMultiplicity_vadd T₀ θ y

/-- Explicit formula for `PaperLib.LowDimTopology.Seifert.circleOrbitMultiplicityQuotient`. -/
theorem circleOrbitMultiplicityQuotient_def (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (L : AddAction.orbitRel.Quotient (AddCircle T₀) M) :
    circleOrbitMultiplicityQuotient T₀ L =
      Quotient.lift (circleOrbitMultiplicity T₀) (fun x y hxy ↦ by
        obtain ⟨θ, hθ⟩ := (AddAction.orbitRel_apply (G := AddCircle T₀) (a := x) (b := y)).mp hxy
        rw [← (hθ : θ +ᵥ y = x)]
        exact circleOrbitMultiplicity_vadd T₀ θ y) L := rfl

/-- Evaluating `circleOrbitMultiplicityQuotient` on the orbit class of `x` recovers
`circleOrbitMultiplicity T₀ x`. -/
@[simp, grind =]
theorem circleOrbitMultiplicityQuotient_mk (T₀ : ℝ) {M : Type*} [AddAction (AddCircle T₀) M]
    (x : M) :
    circleOrbitMultiplicityQuotient T₀ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M) x) =
      circleOrbitMultiplicity T₀ x := rfl

/-- Parameterized circle-orbit loop `s ↦ [s * T₀] +ᵥ x` based at `x : M` for a continuous
`AddCircle T₀`-action. -/
@[expose] noncomputable def circleOrbitLoop (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) : Path x x where
  toFun s := (((s : ℝ) * T₀ : ℝ) : AddCircle T₀) +ᵥ x
  continuous_toFun := (hcont x).comp (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- Explicit formula for `PaperLib.LowDimTopology.Seifert.circleOrbitLoop`. -/
theorem circleOrbitLoop_def (T₀ : ℝ) {M : Type*} [TopologicalSpace M] [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) :
    circleOrbitLoop T₀ hcont x =
      { toFun := fun s : unitInterval ↦ (((s : ℝ) * T₀ : ℝ) : AddCircle T₀) +ᵥ x
        continuous_toFun := (hcont x).comp (continuous_subtype_val.mul continuous_const)
        source' := by simp
        target' := by simp [AddCircle.coe_period] } := rfl

/-- Pointwise evaluation of `PaperLib.LowDimTopology.Seifert.circleOrbitLoop`. -/
@[simp, grind =]
theorem circleOrbitLoop_apply (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) (s : unitInterval) :
    circleOrbitLoop T₀ hcont x s = (((s : ℝ) * T₀ : ℝ) : AddCircle T₀) +ᵥ x := rfl

/-- Fundamental-group class `[circleOrbitLoop T₀ hcont x] ∈ π₁(M, x)` of the circle-orbit loop at
`x`. -/
@[expose] noncomputable def circleOrbitLoopClass (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) :
    FundamentalGroup M x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleOrbitLoop T₀ hcont x))

/-- Explicit formula for `PaperLib.LowDimTopology.Seifert.circleOrbitLoopClass`. -/
theorem circleOrbitLoopClass_def (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) :
    circleOrbitLoopClass T₀ hcont x =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleOrbitLoop T₀ hcont x)) := rfl

/-- The orbit-loop class `circleOrbitLoopClass T₀ hcont x` is trivial in `π₁(M, x)` if and only if
`circleOrbitLoop T₀ hcont x` is homotopic rel endpoints to the constant loop at `x`. -/
theorem circleOrbitLoopClass_eq_one_iff (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) :
    circleOrbitLoopClass T₀ hcont x = 1 ↔
      Path.Homotopic (circleOrbitLoop T₀ hcont x) (Path.refl x) := by
  rw [circleOrbitLoopClass_def, FundamentalGroup.one_def]
  exact ⟨fun h ↦ Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom h),
    fun h ↦ CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr h)⟩

/-- Negated nullhomotopy criterion for `circleOrbitLoopClass T₀ hcont x ≠ 1`. -/
theorem circleOrbitLoopClass_ne_one_iff (T₀ : ℝ) {M : Type*} [TopologicalSpace M]
    [AddAction (AddCircle T₀) M]
    (hcont : ∀ x : M, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ x) (x : M) :
    circleOrbitLoopClass T₀ hcont x ≠ 1 ↔
      ¬ Path.Homotopic (circleOrbitLoop T₀ hcont x) (Path.refl x) :=
  not_congr (circleOrbitLoopClass_eq_one_iff T₀ hcont x)

/-- When every point has finite (positive-cardinality) stabilizer, there are no exceptional cone
orbits (`2 ≤ circleOrbitMultiplicityQuotient T₀ L`) if and only if every point has trivial
stabilizer (`= ⊥`). -/
theorem isEmpty_coneOrbit_iff_forall_stabilizer_eq_bot (T₀ : ℝ) {M : Type*}
    [AddAction (AddCircle T₀) M] (hpos : ∀ x : M, 0 < circleOrbitMultiplicity T₀ x) :
    IsEmpty { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
        2 ≤ circleOrbitMultiplicityQuotient T₀ L } ↔
      ∀ x : M, AddAction.stabilizer (AddCircle T₀) x = ⊥ := by
  constructor
  · intro hEmpty x
    rw [← circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot]
    have hxpos := hpos x
    by_contra hne
    have hge2 : 2 ≤ circleOrbitMultiplicity T₀ x := by omega
    exact hEmpty.false
      ⟨Quotient.mk (AddAction.orbitRel (AddCircle T₀) M) x,
        by rwa [circleOrbitMultiplicityQuotient_mk]⟩
  · intro hbot
    refine ⟨fun ⟨L, hL⟩ ↦ Quotient.inductionOn L (fun x hx ↦ ?_) hL⟩
    have h1 : circleOrbitMultiplicity T₀ x = 1 :=
      (circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot T₀ x).mpr (hbot x)
    rw [circleOrbitMultiplicityQuotient_mk, h1] at hx
    omega

end CircleActionInvariants

/-! ### 2. Base-Case (under standard Lean axioms) Witness and Hypothesis-Sharpness Counterexamples
-/

/-- Principal `AddCircle T₀`-action on `X × AddCircle T₀` acting by translation on the circle
factor: `θ +ᵥ (p, φ) = (p, θ + φ)`. -/
@[expose, instance_reducible]
def prodAddCircleAction (X : Type*) (T₀ : ℝ) : AddAction (AddCircle T₀) (X × AddCircle T₀) where
  vadd θ z := (z.1, θ + z.2)
  zero_vadd z := Prod.ext rfl (zero_add z.2)
  add_vadd θ₁ θ₂ z := Prod.ext rfl (add_assoc θ₁ θ₂ z.2)

/-- Pointwise formula for `PaperLib.LowDimTopology.Seifert.prodAddCircleAction`. -/
@[simp, grind =]
theorem prodAddCircleAction_vadd_apply {X : Type*} (T₀ : ℝ) (θ : AddCircle T₀)
    (z : X × AddCircle T₀) :
    (prodAddCircleAction X T₀).vadd θ z = (z.1, θ + z.2) := rfl

section BaseCaseWitness

attribute [local instance] prodAddCircleAction

/-- Whenever `X` is nonempty, `prodAddCircleAction X T₀` is faithful (`FaithfulVAdd`). -/
theorem faithfulVAdd_prodAddCircleAction {X : Type*} [Nonempty X] (T₀ : ℝ) :
    FaithfulVAdd (AddCircle T₀) (X × AddCircle T₀) := by
  rw [faithfulVAdd_iff]
  intro θ hθ
  obtain ⟨p₀⟩ := ‹Nonempty X›
  have hsnd : θ + 0 = 0 := congrArg Prod.snd (hθ (p₀, 0))
  simpa using hsnd

/-- Every point of `X × AddCircle T₀` has trivial stabilizer (`= ⊥`) under
`prodAddCircleAction X T₀`. -/
@[simp, grind =]
theorem stabilizer_prodAddCircleAction {X : Type*} (T₀ : ℝ) (z : X × AddCircle T₀) :
    AddAction.stabilizer (AddCircle T₀) z = ⊥ := by
  ext θ
  rw [AddAction.mem_stabilizer_iff, AddSubgroup.mem_bot]
  change (z.1, θ + z.2) = z ↔ θ = 0
  simp [Prod.ext_iff]

/-- Every point of `X × AddCircle T₀` has orbit multiplicity `1` under
`prodAddCircleAction X T₀`. -/
@[simp, grind =]
theorem circleOrbitMultiplicity_prodAddCircleAction {X : Type*} (T₀ : ℝ) (z : X × AddCircle T₀) :
    circleOrbitMultiplicity T₀ z = 1 :=
  (circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot T₀ z).mpr
    (stabilizer_prodAddCircleAction T₀ z)

/-- Canonical homeomorphism `(X × AddCircle T₀) / AddCircle T₀ ≃ₜ X` induced by `Prod.fst` for
`prodAddCircleAction X T₀`. -/
@[expose] def prodAddCircleOrbitHomeomorph (X : Type*) [TopologicalSpace X] (T₀ : ℝ) :
    AddAction.orbitRel.Quotient (AddCircle T₀) (X × AddCircle T₀) ≃ₜ X where
  toFun := Quotient.lift Prod.fst fun x y hxy ↦ by
    obtain ⟨θ, h⟩ := (AddAction.orbitRel_apply (G := AddCircle T₀) (a := x) (b := y)).mp hxy
    exact (congrArg Prod.fst (h : θ +ᵥ y = x)).symm
  invFun p := Quotient.mk (AddAction.orbitRel (AddCircle T₀) (X × AddCircle T₀)) (p, 0)
  left_inv L := Quotient.inductionOn L fun ⟨p, φ⟩ ↦
    Quotient.sound ⟨-φ, Prod.ext rfl (neg_add_cancel φ)⟩
  right_inv _ := rfl
  continuous_toFun := continuous_coinduced_dom.mpr continuous_fst
  continuous_invFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)

@[simp, grind =]
theorem prodAddCircleOrbitHomeomorph_mk {X : Type*} [TopologicalSpace X] (T₀ : ℝ)
    (z : X × AddCircle T₀) :
    prodAddCircleOrbitHomeomorph X T₀
        (Quotient.mk (AddAction.orbitRel (AddCircle T₀) (X × AddCircle T₀)) z) = z.1 := rfl

@[simp, grind =]
theorem prodAddCircleOrbitHomeomorph_symm_apply {X : Type*} [TopologicalSpace X] (T₀ : ℝ)
    (p : X) :
    (prodAddCircleOrbitHomeomorph X T₀).symm p =
      Quotient.mk (AddAction.orbitRel (AddCircle T₀) (X × AddCircle T₀)) (p, 0) := rfl

/-- **Joint hypothesis verification on `S² × AddCircle T₀` (`0 < T₀`) (under standard Lean
axioms)**: equipped with `prodAddCircleAction` and modeled on `I := (𝓡 2).prod 𝓘(ℝ, ℝ)`, the
3-manifold `S² × AddCircle T₀` satisfies every hypothesis of
`PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three` simultaneously
(`finrank = 3`, `T2Space`, `CompactSpace`, `ConnectedSpace`, `IsManifold`, `BoundarylessManifold`,
`Orientable`, `FaithfulVAdd`, smooth uncurried flow, and `stabilizer = ⊥` hence `≠ ⊤`). -/
theorem sphere2_prod_addCircle_hypotheses (T₀ : ℝ) [Fact (0 < T₀)] :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 ∧
    T2Space (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    BoundarylessManifold ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    Orientable ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    FaithfulVAdd (AddCircle T₀) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Function.uncurry fun (t : ℝ)
          (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦
        (t : AddCircle T₀) +ᵥ x) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀,
      AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) := by
  have hT₀ : 0 < T₀ := Fact.out
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hS2_conn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (by decide)
  have hS2_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hS2_or : Orientable (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    orientable_sphere
  have hCircle_conn : ConnectedSpace (AddCircle T₀) :=
    QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Function.uncurry fun (t : ℝ)
          (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦
        (t : AddCircle T₀) +ᵥ x) := by
    have heq : (Function.uncurry fun (t : ℝ)
          (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦
        (t : AddCircle T₀) +ᵥ x) =
        fun w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ↦
          (w.2.1, (w.1 : AddCircle T₀) + w.2.2) := rfl
    rw [heq]
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (((AddCircle.contMDiff_coe T₀ ∞).comp contMDiff_fst).add
        (contMDiff_snd.comp contMDiff_snd))
  have hfp : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀,
      AddAction.stabilizer (AddCircle T₀) x ≠ ⊤ := fun x htop ↦ by
    rw [stabilizer_prodAddCircleAction] at htop
    have hmem : ((T₀ / 2 : ℝ) : AddCircle T₀) ∈ (⊥ : AddSubgroup (AddCircle T₀)) :=
      htop.symm ▸ trivial
    exact AddCircle.coe_half_period_ne_zero hT₀.ne' (AddSubgroup.mem_bot.mp hmem)
  exact ⟨hdim, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, faithfulVAdd_prodAddCircleAction T₀, hsm, hfp⟩

/-- **Seifert-fibration witness on `S² × AddCircle T₀` (`0 < T₀`) (under standard Lean axioms)**:
  the orbits of
`prodAddCircleAction` form a genuine `TauCeti.IsSeifertFibration`, transported from
`TauCeti.isSeifertFibration_ker_fst` along `AddCircle T₀ ≃ₜ Circle`. -/
theorem isSeifertFibration_sphere2_prod_addCircle {T₀ : ℝ} (hT₀ : 0 < T₀) :
    IsSeifertFibration
      (AddAction.orbitRel (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀)) := by
  let eCircle : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
    (Homeomorph.refl _).prodCongr (AddCircle.homeomorphCircle hT₀.ne')
  have hrel : AddAction.orbitRel (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) =
      (Setoid.ker (Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → _)).comap
        eCircle := by
    refine Setoid.ext fun x y ↦ ?_
    rw [AddAction.orbitRel_apply]
    change (∃ θ : AddCircle T₀, (y.1, θ + y.2) = x) ↔ x.1 = y.1
    constructor
    · rintro ⟨θ, hθ⟩
      exact (congrArg Prod.fst hθ).symm
    · intro h1
      exact ⟨x.2 - y.2, Prod.ext h1.symm (sub_add_cancel x.2 y.2)⟩
  rw [hrel]
  exact isSeifertFibration_ker_fst.comap_homeomorph eCircle

private noncomputable def seifertZeroZeroZeroMulEquiv :
    OrientableSeifertGroup 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) Fin.elim0 Fin.elim0 ≃*
      Multiplicative ℤ := by
  let toInt : OrientableSeifertGroup 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) Fin.elim0 Fin.elim0 →*
      Multiplicative ℤ :=
    OrientableSeifertGroup.lift Fin.elim0 Fin.elim0 Fin.elim0 (Multiplicative.ofAdd 1)
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j)
      (fun j ↦ Fin.elim0 j) (by simp)
  let fromInt : Multiplicative ℤ →*
      OrientableSeifertGroup 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) Fin.elim0 Fin.elim0 :=
    zpowersHom _ OrientableSeifertGroup.h
  refine MonoidHom.toMulEquiv toInt fromInt ?_ ?_
  · refine OrientableSeifertGroup.hom_ext (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun j ↦ Fin.elim0 j) ?_
    simp [toInt, fromInt]
  · refine MonoidHom.ext fun g ↦ ?_
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
    simp [toInt, fromInt, ← ofAdd_zsmul]

private lemma seifertZeroZeroZeroMulEquiv_symm_ofAdd_one :
    seifertZeroZeroZeroMulEquiv.symm (Multiplicative.ofAdd 1) = OrientableSeifertGroup.h := by
  change zpowersHom _ OrientableSeifertGroup.h (Multiplicative.ofAdd 1) = OrientableSeifertGroup.h
  simp

private lemma winding_orbitLoop_prodAddCircle {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hcont : ∀ y : X × AddCircle T₀, Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ y)
    (z : X × AddCircle T₀) :
    ∃ ψ : FundamentalGroup (X × AddCircle T₀) z ≃* Multiplicative ℤ,
      ψ (circleOrbitLoopClass T₀ hcont z) = Multiplicative.ofAdd 1 := by
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective z.2
  let e : ((↑) : ℝ → AddCircle T₀) ⁻¹' {z.2} := ⟨t₀, ht₀⟩
  have hsub : Subsingleton (FundamentalGroup X z.1) := inferInstance
  let projSnd : FundamentalGroup X z.1 × FundamentalGroup (AddCircle T₀) z.2 ≃*
      FundamentalGroup (AddCircle T₀) z.2 :=
    { toFun := Prod.snd
      invFun := fun γ ↦ (1, γ)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (hsub.elim 1 a) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let ψ : FundamentalGroup (X × AddCircle T₀) z ≃* Multiplicative ℤ :=
    ((FundamentalGroup.prodMulEquiv z.1 z.2).trans projSnd).trans
      (_root_.AddCircle.fundamentalGroupMulEquiv T₀ hT₀.ne' e)
  refine ⟨ψ, ?_⟩
  let γ₂ : FundamentalGroup (AddCircle T₀) z.2 :=
    projSnd (FundamentalGroup.prodMulEquiv z.1 z.2 (circleOrbitLoopClass T₀ hcont z))
  have hψ_apply : ψ (circleOrbitLoopClass T₀ hcont z) =
      _root_.AddCircle.fundamentalGroupMulEquiv T₀ hT₀.ne' e γ₂ := rfl
  rw [hψ_apply, _root_.AddCircle.fundamentalGroupMulEquiv_apply_eq_iff]
  simp only [toAdd_ofAdd, one_smul]
  let liftSeg : Path (e : ℝ) (t₀ + T₀) :=
    { toFun := fun s : unitInterval ↦ (s : ℝ) * T₀ + t₀
      continuous_toFun := (continuous_subtype_val.mul continuous_const).add continuous_const
      source' := by simp [e]
      target' := by simp [add_comm] }
  have hey : t₀ + T₀ ∈ ((↑) : ℝ → AddCircle T₀) ⁻¹' {z.2} := by
    change ((t₀ + T₀ : ℝ) : AddCircle T₀) = z.2
    rw [_root_.AddCircle.coe_add_period, ht₀]
  refine congrArg Subtype.val
    ((_root_.AddCircle.isCoveringMap_coe T₀).monodromy_eq_of_map_eq
      (ex := e) (ey := ⟨t₀ + T₀, hey⟩) (Path.Homotopic.Quotient.mk liftSeg) ?_)
  have hγ₂_path : γ₂.toPath =
      (Path.Homotopic.Quotient.mk (circleOrbitLoop T₀ hcont z)).map
        (ContinuousMap.snd : C(X × AddCircle T₀, AddCircle T₀)) := by
    have hγ₂ : γ₂ =
        FundamentalGroup.map (.snd : C(X × AddCircle T₀, AddCircle T₀)) z
          (circleOrbitLoopClass T₀ hcont z) := by
      dsimp only [γ₂]
      rw [FundamentalGroup.prodMulEquiv_apply]
      rfl
    rw [hγ₂]
    rfl
  rw [hγ₂_path, ← Path.Homotopic.Quotient.mk_map]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s ↦ ?_))
  change (((s : ℝ) * T₀ + t₀ : ℝ) : AddCircle T₀) =
    (((s : ℝ) * T₀ : ℝ) : AddCircle T₀) + z.2
  rw [_root_.AddCircle.coe_add, ht₀]

-- Full base-case conclusion witness on `S² × AddCircle T₀` (`0 < T₀`) (under standard Lean axioms):
-- on `S² × AddCircle T₀` equipped with `prodAddCircleAction` and modeled on
-- `I := (𝓡 2).prod 𝓘(ℝ, ℝ)`, every clause of
-- `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three` holds under standard Lean
-- axioms with `g = 0`, `r = 0`, and `b = 0`.
private theorem sphere2_prod_addCircle_seifert_witness (T₀ : ℝ) [Fact (0 < T₀)] :
    IsSeifertFibration
      (AddAction.orbitRel (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀)) ∧
    IsEmpty { L : AddAction.orbitRel.Quotient (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) //
      2 ≤ circleOrbitMultiplicityQuotient T₀ L } ∧
    Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ (hcont : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀,
          Continuous fun t : ℝ ↦ (t : AddCircle T₀) +ᵥ y)
        (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀),
      ∃ φ : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) x ≃*
          OrientableSeifertGroup 0 0 0 (fun _ ↦ 1) (fun _ ↦ 1) Fin.elim0 Fin.elim0,
        φ (circleOrbitLoopClass T₀ hcont x) = OrientableSeifertGroup.h) ∧
    (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (AddAction.orbitRel.Quotient (AddCircle T₀)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀))),
      IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀)) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞
        (Quotient.mk (AddAction.orbitRel (AddCircle T₀)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀))) ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀,
        Function.Surjective
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2)
            (Quotient.mk (AddAction.orbitRel (AddCircle T₀)
              (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀))) x)) ∧
      Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle T₀) ≃ₘ⟮𝓡 2, 𝓡 2⟯
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let M := S2 × AddCircle T₀
  let I := (𝓡 2).prod 𝓘(ℝ, ℝ)
  have hT₀ : 0 < T₀ := Fact.out
  have hS2_sc : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere_euclideanSpace (by decide)
  have hEmpty : IsEmpty { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
      2 ≤ circleOrbitMultiplicityQuotient T₀ L } :=
    (isEmpty_coneOrbit_iff_forall_stabilizer_eq_bot T₀ fun x ↦ by
      rw [circleOrbitMultiplicity_prodAddCircleAction]; exact zero_lt_one).mpr
      (stabilizer_prodAddCircleAction T₀)
  let e : AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₜ S2 :=
    prodAddCircleOrbitHomeomorph S2 T₀
  refine ⟨isSeifertFibration_sphere2_prod_addCircle hT₀, hEmpty, ⟨e⟩, fun hcont x ↦ ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := winding_orbitLoop_prodAddCircle hT₀ hcont x
    refine ⟨ψ.trans seifertZeroZeroZeroMulEquiv.symm, ?_⟩
    rw [MulEquiv.trans_apply, hψ, seifertZeroZeroZeroMulEquiv_symm_ofAdd_one]
  · let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (AddAction.orbitRel.Quotient (AddCircle T₀) M) := e.pullbackChartedSpace
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        (AddAction.orbitRel.Quotient (AddCircle T₀) M) := cs
    have hmfd : IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀) M) :=
      e.pullback_isManifold (𝓡 2) ∞
    let d : AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
      e.pullbackDiffeomorph (𝓡 2) ∞
    have hmk_eq : (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) =
        d.symm ∘ (@Prod.fst S2 (AddCircle T₀)) := by
      funext z
      simp only [Function.comp_apply, Homeomorph.coe_pullbackDiffeomorph_symm, d]
      have hez : e (Quotient.mk _ z) = z.1 := prodAddCircleOrbitHomeomorph_mk T₀ z
      rw [← hez, e.symm_apply_apply]
    have hcont_mk : ContMDiff I (𝓡 2) ∞ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) := by
      rw [hmk_eq]
      exact d.symm.contMDiff.comp contMDiff_fst
    refine ⟨cs, hmfd, hcont_mk, fun z ↦ ?_, ⟨d⟩⟩
    have hmd_fst : MDifferentiableAt I (𝓡 2) (@Prod.fst S2 (AddCircle T₀)) z :=
      (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞) z).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z (d.symm.mdifferentiable (by simp) z.1) hmd_fst
    rw [← hmk_eq] at hcomp
    rw [hcomp]
    have hsurj_d : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) d.symm z.1) := by
      intro v
      refine ⟨mfderiv (𝓡 2) (𝓡 2) d (d.symm z.1) v, ?_⟩
      have hc := mfderiv_comp (d.symm z.1)
        (d.symm.mdifferentiable (by simp) (d (d.symm z.1)))
        (d.mdifferentiable (by simp) (d.symm z.1))
      have hid : d.symm ∘ d = id := funext d.symm_apply_apply
      rw [hid, mfderiv_id, d.apply_symm_apply] at hc
      exact (congrArg (fun L ↦ L v) hc).symm
    have hsurj_fst : Function.Surjective (mfderiv I (𝓡 2) (@Prod.fst S2 (AddCircle T₀)) z) := by
      rw [mfderiv_fst]
      exact fun v ↦ ⟨(v, 0), rfl⟩
    exact hsurj_d.comp hsurj_fst

end BaseCaseWitness

/-- The 2-fold non-effective circle action `θ +ᵥ (p, φ) = (p, (2 : ℕ) • θ + φ)` on
`X × AddCircle T₀`. -/
@[expose, instance_reducible]
def doubleAddCircleAction (X : Type*) (T₀ : ℝ) : AddAction (AddCircle T₀) (X × AddCircle T₀) where
  vadd θ z := (z.1, (2 : ℕ) • θ + z.2)
  zero_vadd z := Prod.ext rfl <| by
    change (2 : ℕ) • (0 : AddCircle T₀) + z.2 = z.2
    rw [smul_zero, zero_add]
  add_vadd θ₁ θ₂ z := Prod.ext rfl <| by
    change (2 : ℕ) • (θ₁ + θ₂) + z.2 = (2 : ℕ) • θ₁ + ((2 : ℕ) • θ₂ + z.2)
    rw [smul_add, add_assoc]

/-- Pointwise formula for `PaperLib.LowDimTopology.Seifert.doubleAddCircleAction`. -/
@[simp, grind =]
theorem doubleAddCircleAction_vadd_apply {X : Type*} (T₀ : ℝ) (θ : AddCircle T₀)
    (z : X × AddCircle T₀) :
    (doubleAddCircleAction X T₀).vadd θ z = (z.1, (2 : ℕ) • θ + z.2) := rfl

section EffectivenessSharpness

attribute [local instance] doubleAddCircleAction

/-- Under `doubleAddCircleAction X 1`, every point `z : X × AddCircle 1` has stabilizer
`{0, ↑(1 / 2 : ℝ)}` of cardinality `2` (hence `≠ ⊤`, since `↑(1 / 4 : ℝ)` fixes no point). -/
theorem circleOrbitMultiplicity_doubleAddCircleAction {X : Type*} (z : X × AddCircle (1 : ℝ)) :
    circleOrbitMultiplicity (1 : ℝ) z = 2 ∧
      AddAction.stabilizer (AddCircle (1 : ℝ)) z ≠ ⊤ := by
  have hstab_iff : ∀ θ : AddCircle (1 : ℝ),
      θ ∈ AddAction.stabilizer (AddCircle (1 : ℝ)) z ↔ (2 : ℕ) • θ = 0 := fun θ ↦ by
    rw [AddAction.mem_stabilizer_iff]
    change (z.1, (2 : ℕ) • θ + z.2) = z ↔ (2 : ℕ) • θ = 0
    simp [Prod.ext_iff]
  let half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have hhalf_ne : half ≠ 0 := AddCircle.coe_half_period_ne_zero one_ne_zero
  have hquarter_not : ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∉
      AddAction.stabilizer (AddCircle (1 : ℝ)) z := by
    rw [hstab_iff, ← _root_.AddCircle.coe_nsmul, nsmul_eq_mul]
    have hq : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hq]
    exact hhalf_ne
  have hne_top : AddAction.stabilizer (AddCircle (1 : ℝ)) z ≠ ⊤ := fun htop ↦
    hquarter_not (htop ▸ trivial)
  have hset : (AddAction.stabilizer (AddCircle (1 : ℝ)) z : Set (AddCircle (1 : ℝ))) =
      ({0, half} : Set (AddCircle (1 : ℝ))) := by
    ext θ
    simp only [SetLike.mem_coe, hstab_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h2
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [← _root_.AddCircle.coe_nsmul, nsmul_eq_mul, _root_.AddCircle.coe_eq_zero_iff] at h2
      obtain ⟨k, hk⟩ := h2
      rw [zsmul_eq_mul, mul_one] at hk
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [_root_.AddCircle.coe_eq_zero_iff]
        exact ⟨m, by rw [zsmul_eq_mul, mul_one]; push_cast at hk ⊢; linarith⟩
      · right
        have ht : t - 1 / 2 = (m : ℝ) * 1 := by push_cast at hk; linarith
        have hsub0 : ((t - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [_root_.AddCircle.coe_eq_zero_iff]
          exact ⟨m, by rw [zsmul_eq_mul]; exact ht.symm⟩
        rw [_root_.AddCircle.coe_sub, sub_eq_zero] at hsub0
        exact hsub0
    · rintro (rfl | rfl)
      · simp
      · rw [← _root_.AddCircle.coe_nsmul, nsmul_eq_mul]
        have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        change (((2 : ℕ) : ℝ) * (1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0
        rw [hmul]
        exact _root_.AddCircle.coe_period (1 : ℝ)
  have hcard : circleOrbitMultiplicity (1 : ℝ) z = 2 := by
    classical
    have h0_mem : (0 : AddCircle (1 : ℝ)) ∈ AddAction.stabilizer (AddCircle (1 : ℝ)) z :=
      (AddAction.stabilizer (AddCircle (1 : ℝ)) z).zero_mem
    have hhalf_mem : half ∈ AddAction.stabilizer (AddCircle (1 : ℝ)) z := by
      have hmem :
          half ∈ (AddAction.stabilizer (AddCircle (1 : ℝ)) z : Set (AddCircle (1 : ℝ))) := by
        rw [hset]; simp
      exact hmem
    let eStab : Fin 2 ≃ AddAction.stabilizer (AddCircle (1 : ℝ)) z :=
      { toFun := fun i ↦ if i = 0 then ⟨0, h0_mem⟩ else ⟨half, hhalf_mem⟩
        invFun := fun x ↦ if x.1 = 0 then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hhalf_ne]
        right_inv := fun ⟨x, hx⟩ ↦ by
          have hxmem : x ∈ ({0, half} : Set (AddCircle (1 : ℝ))) := hset ▸ hx
          rcases hxmem with rfl | rfl
          · simp
          · simp [hhalf_ne] }
    rw [circleOrbitMultiplicity_def, ← Nat.card_congr eStab, Nat.card_fin]
  exact ⟨hcard, hne_top⟩

/-- Canonical homeomorphism `(X × AddCircle 1) / AddCircle 1 ≃ₜ X` for
`doubleAddCircleAction X 1`. -/
@[expose] def doubleAddCircleOrbitHomeomorph (X : Type*) [TopologicalSpace X] :
    AddAction.orbitRel.Quotient (AddCircle (1 : ℝ)) (X × AddCircle (1 : ℝ)) ≃ₜ X where
  toFun := Quotient.lift Prod.fst fun x y hxy ↦ by
    obtain ⟨θ, h⟩ :=
      (AddAction.orbitRel_apply (G := AddCircle (1 : ℝ)) (a := x) (b := y)).mp hxy
    exact (congrArg Prod.fst (h : θ +ᵥ y = x)).symm
  invFun p := Quotient.mk (AddAction.orbitRel (AddCircle (1 : ℝ)) (X × AddCircle (1 : ℝ))) (p, 0)
  left_inv L := Quotient.inductionOn L fun ⟨p, φ⟩ ↦ by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
    refine Quotient.sound ⟨((-t / 2 : ℝ) : AddCircle (1 : ℝ)), Prod.ext rfl ?_⟩
    change (2 : ℕ) • ((-t / 2 : ℝ) : AddCircle (1 : ℝ)) + (t : AddCircle (1 : ℝ)) = 0
    rw [← _root_.AddCircle.coe_nsmul, ← _root_.AddCircle.coe_add, nsmul_eq_mul]
    have hzero : ((2 : ℕ) : ℝ) * (-t / 2) + t = 0 := by push_cast; ring
    rw [hzero, _root_.AddCircle.coe_zero]
  right_inv _ := rfl
  continuous_toFun := continuous_coinduced_dom.mpr continuous_fst
  continuous_invFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)

private lemma infinite_sphere2 : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let f : Set.Icc (0 : ℝ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t ↦
    ⟨WithLp.toLp 2 ![Real.cos (t : ℝ), Real.sin (t : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
        sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hcos : Real.cos (a : ℝ) = Real.cos (b : ℝ) := by
      have hval := congrArg
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (p.1 : EuclideanSpace ℝ (Fin 3)) 0) hab
      simpa [f] using hval
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Subtype.ext <| Real.injOn_cos
      ⟨a.2.1, a.2.2.trans hpi⟩ ⟨b.2.1, b.2.2.trans hpi⟩ hcos
  have hInfIcc : Infinite (Set.Icc (0 : ℝ) 1) := Set.Icc.infinite zero_lt_one
  exact Infinite.of_injective f hinj

/-- **Effectiveness hypothesis-sharpness (joint hypotheses modulo `FaithfulVAdd`)**: on
`S² × AddCircle 1` modeled on `(𝓡 2).prod 𝓘(ℝ, ℝ)`, `doubleAddCircleAction` satisfies every
hypothesis of `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three` except
`FaithfulVAdd` (`¬ FaithfulVAdd`). -/
theorem doubleAddCircleAction_hypotheses_without_faithful :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 ∧
    T2Space (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    IsManifold ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    BoundarylessManifold ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    Orientable ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    ¬ FaithfulVAdd (AddCircle (1 : ℝ))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Function.uncurry fun (t : ℝ)
          (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) ↦
        (t : AddCircle (1 : ℝ)) +ᵥ x) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ),
      AddAction.stabilizer (AddCircle (1 : ℝ)) x ≠ ⊤) ∧
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ),
      2 ≤ circleOrbitMultiplicity (1 : ℝ) x) := by
  let M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)
  let I := (𝓡 2).prod 𝓘(ℝ, ℝ)
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hS2_conn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (by decide)
  have hS2_or : Orientable (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    orientable_sphere
  have hCircle_conn : ConnectedSpace (AddCircle (1 : ℝ)) :=
    QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hnot_faith : ¬ FaithfulVAdd (AddCircle (1 : ℝ)) M := by
    rw [faithfulVAdd_iff]
    intro hfaith
    have hfix : ∀ z : M, ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) +ᵥ z = z := fun z ↦ by
      change (z.1, (2 : ℕ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + z.2) = z
      rw [← _root_.AddCircle.coe_nsmul, nsmul_eq_mul]
      have hmul : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      change (z.1, (((2 : ℕ) : ℝ) * (1 / 2 : ℝ) : AddCircle (1 : ℝ)) + z.2) = z
      rw [hmul, _root_.AddCircle.coe_period, zero_add]
    exact AddCircle.coe_half_period_ne_zero one_ne_zero
      (hfaith ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) hfix)
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle (1 : ℝ)) +ᵥ x) := by
    have heq : (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle (1 : ℝ)) +ᵥ x) =
        fun w : ℝ × M ↦
          (w.2.1, ((w.1 : AddCircle (1 : ℝ)) + (w.1 : AddCircle (1 : ℝ))) + w.2.2) := by
      funext w
      change (w.2.1, (2 : ℕ) • (w.1 : AddCircle (1 : ℝ)) + w.2.2) = _
      rw [two_nsmul]
    rw [heq]
    have hcoe : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × M ↦ (w.1 : AddCircle (1 : ℝ))) :=
      (AddCircle.contMDiff_coe (1 : ℝ) ∞).comp contMDiff_fst
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((hcoe.add hcoe).add (contMDiff_snd.comp contMDiff_snd))
  exact ⟨hdim, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hnot_faith, hsm,
    fun x ↦ (circleOrbitMultiplicity_doubleAddCircleAction x).2,
    fun x ↦ by rw [(circleOrbitMultiplicity_doubleAddCircleAction x).1]⟩

/-- **Effectiveness hypothesis-sharpness (infinite cone-orbit locus)**: under
`doubleAddCircleAction` on `S² × AddCircle 1`, the subtype of orbits of multiplicity `≥ 2` is
infinite (surjecting onto `S²`). -/
theorem infinite_coneOrbit_doubleAddCircleAction_sphere2 :
    Infinite { L : AddAction.orbitRel.Quotient (AddCircle (1 : ℝ))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) //
      2 ≤ circleOrbitMultiplicityQuotient (1 : ℝ) L } := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hInfS2 : Infinite S2 := infinite_sphere2
  let toCone : S2 → { L : AddAction.orbitRel.Quotient (AddCircle (1 : ℝ))
      (S2 × AddCircle (1 : ℝ)) // 2 ≤ circleOrbitMultiplicityQuotient (1 : ℝ) L } :=
    fun p ↦ ⟨(doubleAddCircleOrbitHomeomorph S2).symm p, by
      change 2 ≤ circleOrbitMultiplicityQuotient (1 : ℝ) (Quotient.mk _ (p, 0))
      rw [circleOrbitMultiplicityQuotient_mk,
        (circleOrbitMultiplicity_doubleAddCircleAction (p, (0 : AddCircle (1 : ℝ)))).1]⟩
  have hinj : Function.Injective toCone := fun p₁ p₂ hp ↦
    (doubleAddCircleOrbitHomeomorph S2).symm.injective (congrArg Subtype.val hp)
  exact Infinite.of_injective toCone hinj

/-- **Effectiveness hypothesis-sharpness (no finite cone-orbit indexing)**: under
`doubleAddCircleAction` on `S² × AddCircle 1`, no natural number `r : ℕ` admits an equivalence
`Fin r ≃ { L // 2 ≤ circleOrbitMultiplicityQuotient 1 L }`. -/
theorem isEmpty_fin_equiv_coneOrbit_doubleAddCircleAction_sphere2 (r : ℕ) :
    IsEmpty (Fin r ≃ { L : AddAction.orbitRel.Quotient (AddCircle (1 : ℝ))
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)) //
      2 ≤ circleOrbitMultiplicityQuotient (1 : ℝ) L }) := by
  refine ⟨fun e ↦ ?_⟩
  have hInfCone := infinite_coneOrbit_doubleAddCircleAction_sphere2
  have hInfFin : Infinite (Fin r) := e.infinite_iff.mpr hInfCone
  exact not_finite (Fin r)

end EffectivenessSharpness

/-- Free faithful circle action `θ +ᵥ (b, p, φ) = (b, p, θ + φ)` on `Bool × (X × AddCircle T₀)`. -/
@[expose, instance_reducible]
def boolProdAddCircleAction (X : Type*) (T₀ : ℝ) :
    AddAction (AddCircle T₀) (Bool × (X × AddCircle T₀)) where
  vadd θ w := (w.1, (w.2.1, θ + w.2.2))
  zero_vadd w := Prod.ext rfl (Prod.ext rfl (zero_add w.2.2))
  add_vadd θ₁ θ₂ w := Prod.ext rfl (Prod.ext rfl (add_assoc θ₁ θ₂ w.2.2))

/-- Pointwise formula for `PaperLib.LowDimTopology.Seifert.boolProdAddCircleAction`. -/
@[simp, grind =]
theorem boolProdAddCircleAction_vadd_apply {X : Type*} (T₀ : ℝ) (θ : AddCircle T₀)
    (w : Bool × (X × AddCircle T₀)) :
    (boolProdAddCircleAction X T₀).vadd θ w = (w.1, (w.2.1, θ + w.2.2)) := rfl

section ConnectednessSharpness

attribute [local instance] boolProdAddCircleAction

/-- Whenever `X` is nonempty, `boolProdAddCircleAction X T₀` is faithful and free
(`stabilizer = ⊥`). -/
theorem faithful_and_free_boolProdAddCircleAction {X : Type*} [Nonempty X] (T₀ : ℝ) :
    FaithfulVAdd (AddCircle T₀) (Bool × (X × AddCircle T₀)) ∧
      ∀ w : Bool × (X × AddCircle T₀), AddAction.stabilizer (AddCircle T₀) w = ⊥ := by
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [faithfulVAdd_iff]
    intro θ hθ
    obtain ⟨p₀⟩ := ‹Nonempty X›
    have hsnd : θ + 0 = 0 :=
      congrArg (fun u : Bool × (X × AddCircle T₀) ↦ u.2.2) (hθ (true, (p₀, 0)))
    simpa using hsnd
  · ext θ
    rw [AddAction.mem_stabilizer_iff, AddSubgroup.mem_bot]
    change (w.1, (w.2.1, θ + w.2.2)) = w ↔ θ = 0
    simp [Prod.ext_iff]

/-- Canonical homeomorphism `(Bool × (X × AddCircle T₀)) / AddCircle T₀ ≃ₜ Bool × X` for
`boolProdAddCircleAction X T₀`. -/
@[expose] def boolProdAddCircleOrbitHomeomorph (X : Type*) [TopologicalSpace X] (T₀ : ℝ) :
    AddAction.orbitRel.Quotient (AddCircle T₀) (Bool × (X × AddCircle T₀)) ≃ₜ Bool × X where
  toFun := Quotient.lift (fun w ↦ (w.1, w.2.1)) fun x y hxy ↦ by
    obtain ⟨θ, h⟩ := (AddAction.orbitRel_apply (G := AddCircle T₀) (a := x) (b := y)).mp hxy
    have h1 := congrArg Prod.fst (h : θ +ᵥ y = x)
    have h2 := congrArg (fun u : Bool × (X × AddCircle T₀) ↦ u.2.1) (h : θ +ᵥ y = x)
    exact Prod.ext h1.symm h2.symm
  invFun bp :=
    Quotient.mk (AddAction.orbitRel (AddCircle T₀) (Bool × (X × AddCircle T₀)))
      (bp.1, (bp.2, 0))
  left_inv L := Quotient.inductionOn L fun ⟨b, ⟨p, φ⟩⟩ ↦
    Quotient.sound ⟨-φ, Prod.ext rfl (Prod.ext rfl (neg_add_cancel φ))⟩
  right_inv _ := rfl
  continuous_toFun :=
    continuous_coinduced_dom.mpr (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  continuous_invFun := continuous_quotient_mk'.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- `Bool × S²` is not connected (`¬ ConnectedSpace`). -/
theorem not_connectedSpace_bool_prod_sphere2 :
    ¬ ConnectedSpace (Bool × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro hconn
  have hS2_nonempty : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hBool_conn : ConnectedSpace Bool :=
    (Prod.fst_surjective (β := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).connectedSpace
      continuous_fst
  have htf : (true : Bool) = false := by
    have htop := (isClopen_discrete ({true} : Set Bool)).eq_univ (Set.singleton_nonempty true)
    have hmem : false ∈ ({true} : Set Bool) := htop ▸ Set.mem_univ false
    exact hmem.symm
  cases htf

/-- **Connectedness hypothesis-sharpness (disconnected orbit space)**: the orbit quotient of
`Bool × (S² × AddCircle 1)` under `boolProdAddCircleAction` is not connected. -/
theorem not_connectedSpace_bool_prod_sphere2_orbitQuotient :
    ¬ ConnectedSpace (AddAction.orbitRel.Quotient (AddCircle (1 : ℝ))
      (Bool × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ)))) := by
  intro hconn
  let e := boolProdAddCircleOrbitHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (1 : ℝ)
  exact not_connectedSpace_bool_prod_sphere2 (e.surjective.connectedSpace e.continuous)

/-- **Connectedness hypothesis-sharpness (no `S²` quotient homeomorphism)**: on the disconnected
space `Bool × (S² × AddCircle 1)` with the free circle action `boolProdAddCircleAction`, the orbit
quotient admits no homeomorphism onto `S²`. -/
theorem isEmpty_bool_prod_sphere2_orbitQuotient_homeomorph_sphere2 :
    IsEmpty (AddAction.orbitRel.Quotient (AddCircle (1 : ℝ))
        (Bool × (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × AddCircle (1 : ℝ))) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have hS2_conn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (by decide)
  exact not_connectedSpace_bool_prod_sphere2_orbitQuotient
    (e.symm.surjective.connectedSpace e.symm.continuous)

end ConnectednessSharpness

/-! ### 3. Canonical Seifert–Raymond–Scott Megatheorem -/

section Megatheorem

/-- **Seifert–Raymond–Scott structure theorem for smooth circle actions on closed orientable
3-manifolds**: let `M` be a compact, connected, Hausdorff, orientable, boundaryless smooth
3-manifold equipped with a faithful, fixed-point-free `AddCircle T₀`-action (`0 < T₀`) whose
uncurried flow `ℝ × M → M` is smooth. Then the circle-orbit decomposition is a genuine
`TauCeti.IsSeifertFibration` over a closed orientable base surface of genus `g` with `r`
exceptional cone orbits of coprime Seifert invariants `(α j, β j)` (`2 ≤ α j`), presenting
`π₁(M, x)` as `TauCeti.OrientableSeifertGroup g r b 1 1 α β` with regular orbit loop mapped to
the central fiber generator `h`, and when `g = 0` and `r = 0` endowing the orbit space with a
smooth `𝓡 2`-manifold structure making the quotient map a smooth submersion onto a 2-sphere
diffeomorphic to `S²`.

Literature references:
- H. Seifert (1933), "Topologie dreidimensionaler gefaserter Räume", *Acta Math.* **60**,
  147–238 (DOI: `10.1007/BF02398271`);
- F. Raymond (1968), "Classification of the actions of the circle on 3-manifolds", *Trans. Amer.
  Math. Soc.* **131**, 51–78 (DOI: `10.1090/S0002-9947-1968-0219086-9`);
- P. Scott (1983), "The geometries of 3-manifolds", *Bull. London Math. Soc.* **15**, no. 5,
  401–487, §3 and Lemma 3.2 (DOI: `10.1112/blms/15.5.401`). -/
megatheorem seifert_circleAction_orientable_three
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [Orientable I M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M] [FaithfulVAdd (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) :
    IsSeifertFibration (AddAction.orbitRel (AddCircle T₀) M) ∧
    ∃ (g r : ℕ) (b : ℤ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      (∀ j, 2 ≤ α j) ∧
      (∀ j, Nat.Coprime (α j) (β j).natAbs) ∧
      (∃ e : Fin r ≃
          { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
              2 ≤ circleOrbitMultiplicityQuotient T₀ L },
        ∀ j, circleOrbitMultiplicityQuotient T₀ (e j).1 = α j) ∧
      (∀ x : M, ∃ φ : FundamentalGroup M x ≃*
          OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β,
        circleOrbitMultiplicity T₀ x = 1 →
          φ (circleOrbitLoopClass T₀
              (fun y ↦ (hsm.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).continuous)
              x) =
            OrientableSeifertGroup.h) ∧
      (g = 0 → r = 0 →
        ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
            (AddAction.orbitRel.Quotient (AddCircle T₀) M)),
          IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀) M) ∧
          ContMDiff I (𝓡 2) ∞ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) ∧
          (∀ x : M, Function.Surjective
            (mfderiv I (𝓡 2) (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) x)) ∧
          Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₘ⟮𝓡 2, 𝓡 2⟯
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

end Megatheorem

/-! ### 4. Corollaries of the Seifert–Raymond–Scott Megatheorem -/

section MegatheoremCorollaries

/-- Every faithful, fixed-point-free smooth `AddCircle T₀`-action (`0 < T₀`) on a closed connected
orientable smooth 3-manifold decomposes `M` into a genuine `TauCeti.IsSeifertFibration`. -/
@[megatheorem_corollary]
theorem seifert_circleAction_orientable_three_isSeifertFibration
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [Orientable I M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M] [FaithfulVAdd (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) :
    IsSeifertFibration (AddAction.orbitRel (AddCircle T₀) M) :=
  (seifert_circleAction_orientable_three hdim hT₀ hsm hfp).1

/-- Every closed connected orientable smooth 3-manifold admitting a faithful, fixed-point-free
smooth `AddCircle T₀`-action (`0 < T₀`) is Seifert-fibered (`TauCeti.IsSeifertFibered M`). -/
@[megatheorem_corollary]
theorem seifert_circleAction_orientable_three_isSeifertFibered
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [Orientable I M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M] [FaithfulVAdd (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) :
    IsSeifertFibered M :=
  isSeifertFibered_iff.mpr
    ⟨AddAction.orbitRel (AddCircle T₀) M,
      seifert_circleAction_orientable_three_isSeifertFibration hdim hT₀ hsm hfp⟩

/-- Specialization of `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three` to
manifolds modeled directly on a 3-dimensional normed space `E` via `𝓘(ℝ, E)` (automatically
boundaryless). -/
@[megatheorem_corollary]
theorem seifert_circleAction_orientable_three_modelWithCornersSelf
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [Orientable 𝓘(ℝ, E) M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M] [FaithfulVAdd (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) :
    IsSeifertFibration (AddAction.orbitRel (AddCircle T₀) M) ∧
    ∃ (g r : ℕ) (b : ℤ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      (∀ j, 2 ≤ α j) ∧
      (∀ j, Nat.Coprime (α j) (β j).natAbs) ∧
      (∃ e : Fin r ≃
          { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
              2 ≤ circleOrbitMultiplicityQuotient T₀ L },
        ∀ j, circleOrbitMultiplicityQuotient T₀ (e j).1 = α j) ∧
      (∀ x : M, ∃ φ : FundamentalGroup M x ≃*
          OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β,
        circleOrbitMultiplicity T₀ x = 1 →
          φ (circleOrbitLoopClass T₀
              (fun y ↦ (hsm.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).continuous)
              x) =
            OrientableSeifertGroup.h) ∧
      (g = 0 → r = 0 →
        ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
            (AddAction.orbitRel.Quotient (AddCircle T₀) M)),
          IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀) M) ∧
          ContMDiff 𝓘(ℝ, E) (𝓡 2) ∞ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) ∧
          (∀ x : M, Function.Surjective
            (mfderiv 𝓘(ℝ, E) (𝓡 2) (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) x)) ∧
          Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₘ⟮𝓡 2, 𝓡 2⟯
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  seifert_circleAction_orientable_three hdim hT₀ hsm hfp

/-- Specialization of `PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three` to
manifolds modeled on `EuclideanSpace ℝ (Fin 3)` (`𝓡 3`). -/
@[megatheorem_corollary]
theorem seifert_circleAction_orientable_euclideanThree
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Orientable (𝓡 3) M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M] [FaithfulVAdd (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤) :
    IsSeifertFibration (AddAction.orbitRel (AddCircle T₀) M) ∧
    ∃ (g r : ℕ) (b : ℤ) (α : Fin r → ℕ) (β : Fin r → ℤ),
      (∀ j, 2 ≤ α j) ∧
      (∀ j, Nat.Coprime (α j) (β j).natAbs) ∧
      (∃ e : Fin r ≃
          { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
              2 ≤ circleOrbitMultiplicityQuotient T₀ L },
        ∀ j, circleOrbitMultiplicityQuotient T₀ (e j).1 = α j) ∧
      (∀ x : M, ∃ φ : FundamentalGroup M x ≃*
          OrientableSeifertGroup g r b (fun _ ↦ 1) (fun _ ↦ 1) α β,
        circleOrbitMultiplicity T₀ x = 1 →
          φ (circleOrbitLoopClass T₀
              (fun y ↦ (hsm.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).continuous)
              x) =
            OrientableSeifertGroup.h) ∧
      (g = 0 → r = 0 →
        ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
            (AddAction.orbitRel.Quotient (AddCircle T₀) M)),
          IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀) M) ∧
          ContMDiff (𝓡 3) (𝓡 2) ∞ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) ∧
          (∀ x : M, Function.Surjective
            (mfderiv (𝓡 3) (𝓡 2) (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) x)) ∧
          Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₘ⟮𝓡 2, 𝓡 2⟯
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  seifert_circleAction_orientable_three_modelWithCornersSelf finrank_euclideanSpace_fin hT₀ hsm
    hfp

/-- Free-action specialization of
`PaperLib.LowDimTopology.Seifert.seifert_circleAction_orientable_three`: when every stabilizer is
trivial (`= ⊥`), faithfulness, fixed-point-freeness, and vanishing of exceptional cone orbits
(`r = 0`) follow automatically, presenting `π₁(M, x)` as a principal circle extension
`OrientableSeifertGroup g 0 b 1 1 Fin.elim0 Fin.elim0` at every basepoint `x : M`. -/
@[megatheorem_corollary]
theorem seifert_circleAction_orientable_three_of_free
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [Orientable I M]
    {T₀ : ℝ} (hT₀ : 0 < T₀) [AddAction (AddCircle T₀) M]
    (hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (Function.uncurry fun (t : ℝ) (x : M) ↦ (t : AddCircle T₀) +ᵥ x))
    (hfree : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x = ⊥) :
    IsSeifertFibration (AddAction.orbitRel (AddCircle T₀) M) ∧
    ∃ (g : ℕ) (b : ℤ),
      (∀ x : M, ∃ φ : FundamentalGroup M x ≃*
          OrientableSeifertGroup g 0 b (fun _ ↦ 1) (fun _ ↦ 1) Fin.elim0 Fin.elim0,
        φ (circleOrbitLoopClass T₀
            (fun y ↦ (hsm.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).continuous)
            x) =
          OrientableSeifertGroup.h) ∧
      (g = 0 →
        ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
            (AddAction.orbitRel.Quotient (AddCircle T₀) M)),
          IsManifold (𝓡 2) ∞ (AddAction.orbitRel.Quotient (AddCircle T₀) M) ∧
          ContMDiff I (𝓡 2) ∞ (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) ∧
          (∀ x : M, Function.Surjective
            (mfderiv I (𝓡 2) (Quotient.mk (AddAction.orbitRel (AddCircle T₀) M)) x)) ∧
          Nonempty (AddAction.orbitRel.Quotient (AddCircle T₀) M ≃ₘ⟮𝓡 2, 𝓡 2⟯
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hfaith : FaithfulVAdd (AddCircle T₀) M := by
    rw [faithfulVAdd_iff]
    intro θ hθ
    obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
    have hmem : θ ∈ AddAction.stabilizer (AddCircle T₀) x₀ :=
      AddAction.mem_stabilizer_iff.mpr (hθ x₀)
    rw [hfree x₀, AddSubgroup.mem_bot] at hmem
    exact hmem
  have hfp : ∀ x : M, AddAction.stabilizer (AddCircle T₀) x ≠ ⊤ := fun x htop ↦ by
    rw [hfree x] at htop
    have hmem : ((T₀ / 2 : ℝ) : AddCircle T₀) ∈ (⊥ : AddSubgroup (AddCircle T₀)) :=
      htop.symm ▸ trivial
    exact AddCircle.coe_half_period_ne_zero hT₀.ne' (AddSubgroup.mem_bot.mp hmem)
  obtain ⟨hseif, g, r, b, α, β, -, -, ⟨eCone, -⟩, hpi1, hS2⟩ :=
    seifert_circleAction_orientable_three hdim hT₀ hsm hfp
  have hmult1 : ∀ x : M, circleOrbitMultiplicity T₀ x = 1 := fun x ↦
    (circleOrbitMultiplicity_eq_one_iff_stabilizer_eq_bot T₀ x).mpr (hfree x)
  have hEmpty : IsEmpty { L : AddAction.orbitRel.Quotient (AddCircle T₀) M //
      2 ≤ circleOrbitMultiplicityQuotient T₀ L } :=
    (isEmpty_coneOrbit_iff_forall_stabilizer_eq_bot T₀ fun x ↦ by
      rw [hmult1 x]; exact zero_lt_one).mpr hfree
  have hr0 : r = 0 := by
    by_contra hne
    exact hEmpty.false (eCone ⟨0, Nat.pos_of_ne_zero hne⟩)
  subst hr0
  have hα : α = Fin.elim0 := funext fun j ↦ Fin.elim0 j
  have hβ : β = Fin.elim0 := funext fun j ↦ Fin.elim0 j
  subst hα hβ
  refine ⟨hseif, g, b, fun x ↦ ?_, fun hg0 ↦ hS2 hg0 rfl⟩
  obtain ⟨φ, hφ⟩ := hpi1 x
  exact ⟨φ, hφ (hmult1 x)⟩

end MegatheoremCorollaries

end PaperLib.LowDimTopology.Seifert
