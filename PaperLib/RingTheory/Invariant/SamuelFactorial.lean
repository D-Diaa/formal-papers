/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.HochsterEagon

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Multiplicative Unit Cocycles and Samuel's Galois Descent of Unique Factorization

Pierre Samuel (1964) discovered that while `WfDvdMonoid` always descends from an integral domain
$B$ to its invariant subring $B^G$, the obstruction to Galois descent of unique factorization for a
finite group $G$ acting on a unique factorization domain $B$ is governed by multiplicative
$1$-cocycles $Z^1(G, B^\times)$ and the first unit cohomology group $H^1(G, B^\times)$.

## Main declarations

- **Unit `1`-cocycles and `H^1(G, Bˣ)`**: `MulSemiringAction.IsUnitOneCocycle`,
  `MulSemiringAction.unitOneCocycleSubgroup`, `MulSemiringAction.unitOneCoboundaryHom`,
  `MulSemiringAction.IsUnitOneCoboundary`, `MulSemiringAction.unitOneCoboundarySubgroup`,
  `MulSemiringAction.UnitFirstCohomology`,
  `MulSemiringAction.subsingleton_unitFirstCohomology_iff`.
- **Samuel's UFD descent**: `FixedPoints.wfDvdMonoid_subring`, `FixedPoints.wfDvdMonoid_subalgebra`,
  `Algebra.IsInvariant.wfDvdMonoid`,
  `MulSemiringAction.exists_mem_fixedPoints_span_singleton_eq_of_forall_map_eq`,
  `FixedPoints.uniqueFactorizationMonoid_subring_of_subsingleton_unitFirstCohomology`,
  `FixedPoints.uniqueFactorizationMonoid_subalgebra_of_subsingleton_unitFirstCohomology`,
  `Algebra.IsInvariant.uniqueFactorizationMonoid_of_subsingleton_unitFirstCohomology`.
- **Character criteria & `ℚ[X_0, X_1]^{±1}` witness**: `MvPolynomial.units_smul_eq_self`,
  `MulSemiringAction.unitOneCocycleEquivMonoidHom`,
  `MulSemiringAction.unitFirstCohomologyEquivMonoidHom`,
  `FixedPoints.uniqueFactorizationMonoid_subring_of_commutator_eq_top`,
  `FixedPoints.uniqueFactorizationMonoid_subring_of_pow_natCard_eq_one`,
  `FixedPoints.uniqueFactorizationMonoid_mvPolynomial_rat_of_odd_natCard`,
  `MvPolynomial.IntUnitsNegAction.nontrivial_unitFirstCohomology_rat`,
  `MvPolynomial.IntUnitsNegAction.not_exists_mem_fixedPoints_span_eq_span_X_zero`,
  `MvPolynomial.IntUnitsNegAction.irreducible_quadricCrossTerm`,
  `MvPolynomial.IntUnitsNegAction.not_prime_quadricCrossTerm`,
  `MvPolynomial.IntUnitsNegAction.not_uniqueFactorizationMonoid_fixedPoints_rat`.
-/

@[expose] public section

attribute [local instance] Units.mulDistribMulActionRight
/-! ### Multiplicative unit `1`-cocycles, `1`-coboundaries, and first cohomology -/

namespace MulSemiringAction

variable (G B : Type*) [Group G] [CommRing B] [MulSemiringAction G B]
/-- A map $c : G \to B^\times$ is a multiplicative *unit $1$-cocycle* if $c(g h) = c(g)\,(g \cdot
c(h))$ for all $g, h \in G$ (`Units.mulDistribMulActionRight`). -/
def IsUnitOneCocycle (c : G → Bˣ) : Prop := ∀ g h : G, c (g * h) = c g * (g • c h)

/-- Explicit unfolding of `MulSemiringAction.IsUnitOneCocycle`. -/
theorem isUnitOneCocycle_def (c : G → Bˣ) :
    IsUnitOneCocycle G B c = ∀ g h : G, c (g * h) = c g * (g • c h) := rfl

/-- Characterization of `MulSemiringAction.IsUnitOneCocycle` by the multiplicative cocycle law. -/
@[simp, grind =]
theorem isUnitOneCocycle_iff {c : G → Bˣ} :
    IsUnitOneCocycle G B c ↔ ∀ g h : G, c (g * h) = c g * (g • c h) := Iff.rfl

namespace IsUnitOneCocycle

variable {G B}
/-- Every multiplicative unit $1$-cocycle sends $1 \in G$ to $1 \in B^\times$. -/
theorem map_one {c : G → Bˣ} (hc : IsUnitOneCocycle G B c) : c 1 = 1 :=
  mul_left_cancel (a := c 1) (by simpa only [mul_one, one_smul] using (hc 1 1).symm)

/-- Inversion identity $c(g^{-1}) = (g^{-1} \cdot c(g))^{-1}$ for a unit $1$-cocycle. -/
theorem map_inv {c : G → Bˣ} (hc : IsUnitOneCocycle G B c) (g : G) : c g⁻¹ = (g⁻¹ • c g)⁻¹ :=
  mul_right_cancel (b := g⁻¹ • c g) (by rw [inv_mul_cancel, ← hc g⁻¹ g, inv_mul_cancel, hc.map_one])

/-- Equivalent form $g \cdot c(g^{-1}) = c(g)^{-1}$ of the cocycle inversion law. -/
theorem smul_map_inv {c : G → Bˣ} (hc : IsUnitOneCocycle G B c) (g : G) : g • c g⁻¹ = (c g)⁻¹ :=
  mul_left_cancel (a := c g) (by rw [mul_inv_cancel, ← hc g g⁻¹, mul_inv_cancel, hc.map_one])

/-- The constant map $1 : G \to B^\times$ is a unit $1$-cocycle. -/
theorem one : IsUnitOneCocycle G B (1 : G → Bˣ) := fun _ _ ↦ by simp

/-- Pointwise product of two unit $1$-cocycles over a commutative ring is a unit $1$-cocycle. -/
theorem mul {c₁ c₂ : G → Bˣ} (hc₁ : IsUnitOneCocycle G B c₁) (hc₂ : IsUnitOneCocycle G B c₂) :
    IsUnitOneCocycle G B (c₁ * c₂) := fun g h ↦ by
  simp only [Pi.mul_apply, hc₁ g h, hc₂ g h, smul_mul']; ac_rfl

/-- Pointwise inverse of a unit $1$-cocycle over a commutative ring is a unit $1$-cocycle. -/
theorem inv {c : G → Bˣ} (hc : IsUnitOneCocycle G B c) : IsUnitOneCocycle G B c⁻¹ :=
  fun g h ↦ by simp only [Pi.inv_apply, hc g h, mul_inv, smul_inv']

end IsUnitOneCocycle
/-- The abelian subgroup $Z^1(G, B^\times) \le (G \to B^\times)$ of multiplicative unit
$1$-cocycles under pointwise multiplication. -/
def unitOneCocycleSubgroup : Subgroup (G → Bˣ) :=
  { carrier := {c | IsUnitOneCocycle G B c}, one_mem' := .one,
    mul_mem' := fun h₁ h₂ ↦ h₁.mul h₂, inv_mem' := fun h ↦ h.inv }

/-- Underlying carrier of `MulSemiringAction.unitOneCocycleSubgroup`. -/
theorem unitOneCocycleSubgroup_def :
    (unitOneCocycleSubgroup G B : Set (G → Bˣ)) = {c | IsUnitOneCocycle G B c} := rfl

/-- Membership in `MulSemiringAction.unitOneCocycleSubgroup` is equivalent to `IsUnitOneCocycle`.
-/
@[simp, grind =]
theorem mem_unitOneCocycleSubgroup_iff {c : G → Bˣ} :
    c ∈ unitOneCocycleSubgroup G B ↔ IsUnitOneCocycle G B c := Iff.rfl

/-- Every element of `unitOneCocycleSubgroup G B` maps $1 \in G$ to $1 \in B^\times$. -/
@[simp, grind =]
theorem unitOneCocycleSubgroup_apply_one (c : unitOneCocycleSubgroup G B) : (c : G → Bˣ) 1 = 1 :=
  c.2.map_one

/-- The coboundary group homomorphism $\partial : B^\times \to Z^1(G, B^\times)$ sending each
unit $u \in B^\times$ to the map $g \mapsto (g \cdot u)\, u^{-1}$. -/
def unitOneCoboundaryHom : Bˣ →* unitOneCocycleSubgroup G B where
  toFun u := ⟨fun g ↦ (g • u) * u⁻¹, fun g h ↦ by
    simp only [mul_smul, smul_mul', smul_inv']
    calc (g • h • u) * u⁻¹ = ((g • u) * (g • u)⁻¹) * ((g • h • u) * u⁻¹) := by simp
      _ = (g • u) * u⁻¹ * ((g • h • u) * (g • u)⁻¹) := by ac_rfl⟩
  map_one' := by ext g; simp
  map_mul' u₁ u₂ := Subtype.ext <| funext fun g ↦ by
    change ((g • (u₁ * u₂)) * (u₁ * u₂)⁻¹ : Bˣ) = ((g • u₁) * u₁⁻¹) * ((g • u₂) * u₂⁻¹)
    simp only [smul_mul', mul_inv]; ac_rfl

/-- Explicit unfolding of `MulSemiringAction.unitOneCoboundaryHom`. -/
theorem unitOneCoboundaryHom_def (u : Bˣ) :
    (unitOneCoboundaryHom G B u : G → Bˣ) = fun g ↦ (g • u) * u⁻¹ := rfl

/-- Pointwise evaluation of `MulSemiringAction.unitOneCoboundaryHom` at `u : Bˣ` and `g : G`. -/
@[simp, grind =]
theorem unitOneCoboundaryHom_apply_apply (u : Bˣ) (g : G) :
    (unitOneCoboundaryHom G B u : G → Bˣ) g = (g • u) * u⁻¹ := rfl

/-- A map $c : G \to B^\times$ is a multiplicative *unit $1$-coboundary* if there exists a unit
$u \in B^\times$ such that $c(g) = (g \cdot u)\, u^{-1}$ for every $g \in G$. -/
def IsUnitOneCoboundary (c : G → Bˣ) : Prop := ∃ u : Bˣ, ∀ g : G, c g = (g • u) * u⁻¹

/-- Explicit unfolding of `MulSemiringAction.IsUnitOneCoboundary`. -/
theorem isUnitOneCoboundary_def (c : G → Bˣ) :
    IsUnitOneCoboundary G B c = ∃ u : Bˣ, ∀ g : G, c g = (g • u) * u⁻¹ := rfl

/-- Characterization of `MulSemiringAction.IsUnitOneCoboundary`. -/
@[simp, grind =]
theorem isUnitOneCoboundary_iff {c : G → Bˣ} :
    IsUnitOneCoboundary G B c ↔ ∃ u : Bˣ, ∀ g : G, c g = (g • u) * u⁻¹ := Iff.rfl

namespace IsUnitOneCoboundary

variable {G B}
/-- Every unit $1$-coboundary is a unit $1$-cocycle. -/
theorem isUnitOneCocycle {c : G → Bˣ} (hc : IsUnitOneCoboundary G B c) :
    IsUnitOneCocycle G B c := by
  obtain ⟨u, hu⟩ := hc; exact funext hu ▸ (unitOneCoboundaryHom G B u).2

/-- The constant map $1 : G \to B^\times$ is a unit $1$-coboundary. -/
theorem one : IsUnitOneCoboundary G B (1 : G → Bˣ) := ⟨1, fun _ ↦ by simp⟩

/-- Pointwise product of two unit $1$-coboundaries is a unit $1$-coboundary. -/
theorem mul {c₁ c₂ : G → Bˣ} (hc₁ : IsUnitOneCoboundary G B c₁)
    (hc₂ : IsUnitOneCoboundary G B c₂) : IsUnitOneCoboundary G B (c₁ * c₂) := by
  obtain ⟨u₁, hu₁⟩ := hc₁; obtain ⟨u₂, hu₂⟩ := hc₂
  exact ⟨u₁ * u₂, fun g ↦ by simp only [Pi.mul_apply, hu₁ g, hu₂ g, smul_mul', mul_inv]; ac_rfl⟩

/-- Pointwise inverse of a unit $1$-coboundary is a unit $1$-coboundary. -/
theorem inv {c : G → Bˣ} (hc : IsUnitOneCoboundary G B c) : IsUnitOneCoboundary G B c⁻¹ := by
  obtain ⟨u, hu⟩ := hc
  exact ⟨u⁻¹, fun g ↦ by simp only [Pi.inv_apply, hu g, mul_inv, inv_inv, smul_inv']⟩

end IsUnitOneCoboundary
/-- The subgroup $B^1(G, B^\times) := \mathrm{im}(\partial) \le Z^1(G, B^\times)$ of unit
$1$-coboundaries inside the unit $1$-cocycle group. -/
def unitOneCoboundarySubgroup : Subgroup (unitOneCocycleSubgroup G B) :=
  (unitOneCoboundaryHom G B).range

/-- Explicit unfolding of `MulSemiringAction.unitOneCoboundarySubgroup`. -/
theorem unitOneCoboundarySubgroup_def :
    unitOneCoboundarySubgroup G B = (unitOneCoboundaryHom G B).range := rfl

/-- Membership in `MulSemiringAction.unitOneCoboundarySubgroup` is equivalent to
`IsUnitOneCoboundary`. -/
@[simp, grind =]
theorem mem_unitOneCoboundarySubgroup_iff {c : unitOneCocycleSubgroup G B} :
    c ∈ unitOneCoboundarySubgroup G B ↔ IsUnitOneCoboundary G B (c : G → Bˣ) := by
  rw [unitOneCoboundarySubgroup_def, MonoidHom.mem_range, isUnitOneCoboundary_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun g ↦ congrFun (congrArg Subtype.val hu).symm g⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext (funext fun g ↦ (hu g).symm)⟩⟩

/-- The *first unit cohomology group* $H^1(G, B^\times) := Z^1(G, B^\times) / B^1(G, B^\times)$
of a group $G$ acting by ring automorphisms on a commutative ring $B$. -/
abbrev UnitFirstCohomology : Type _ := unitOneCocycleSubgroup G B ⧸ unitOneCoboundarySubgroup G B

/-- The first unit cohomology group $H^1(G, B^\times)$ is trivial (`Subsingleton`) if and only if
every unit $1$-cocycle $c : G \to B^\times$ is a unit $1$-coboundary. -/
theorem subsingleton_unitFirstCohomology_iff :
    Subsingleton (UnitFirstCohomology G B) ↔
      ∀ c : G → Bˣ, IsUnitOneCocycle G B c → IsUnitOneCoboundary G B c := by
  refine ⟨fun _ c hc ↦ ?_, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · have hq : (QuotientGroup.mk (⟨c, hc⟩ : unitOneCocycleSubgroup G B) :
        UnitFirstCohomology G B) = 1 := Subsingleton.elim _ _
    rwa [QuotientGroup.eq_one_iff, mem_unitOneCoboundarySubgroup_iff] at hq
  · induction x using QuotientGroup.induction_on with | H c₁ =>
    induction y using QuotientGroup.induction_on with | H c₂ =>
    exact QuotientGroup.eq.mpr ((mem_unitOneCoboundarySubgroup_iff G B).mpr (h _ (c₁⁻¹ * c₂).2))

end MulSemiringAction

/-! ### Well-founded divisibility and Samuel's Galois descent of unique factorization -/

namespace FixedPoints

variable {B G : Type*} [CommRing B] [IsDomain B] [Group G] [MulSemiringAction G B]
private def subringMulEquivSubalgebra (R : Type*) [CommSemiring R] [Algebra R B]
    [SMulCommClass G R B] : subring B G ≃* subalgebra R B G :=
  { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- An invariant element $a \in B^G$ is a unit in $B$ if and only if it is a unit in the
invariant subring $B^G$: $B^\times \cap B^G = (B^G)^\times$. -/
@[simp, grind =]
theorem isUnit_coe_subring_iff {a : subring B G} : IsUnit (a : B) ↔ IsUnit a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h.map (subring B G).subtype⟩
  have hu_inv : ∀ g : G, g • (u⁻¹ : Bˣ).val = (u⁻¹ : Bˣ).val := fun g ↦ by
    have ha0 : (a : B) ≠ 0 := by rw [← hu]; exact u.ne_zero
    apply mul_right_cancel₀ ha0
    calc (g • (u⁻¹ : Bˣ).val) * (a : B)
      _ = g • ((u⁻¹ : Bˣ).val * (a : B)) := by rw [smul_mul', a.2 g]
      _ = (u⁻¹ : Bˣ).val * (a : B) := by rw [← hu, Units.inv_mul, smul_one]
  exact ⟨⟨a, ⟨(u⁻¹ : Bˣ).val, hu_inv⟩,
    Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩

@[simp, grind =]
private lemma isUnit_coe_subalgebra_iff {R : Type*} [CommSemiring R] [Algebra R B]
    [SMulCommClass G R B] {a : subalgebra R B G} : IsUnit (a : B) ↔ IsUnit a := by
  let e := subringMulEquivSubalgebra (B := B) (G := G) R
  change IsUnit ((e.symm a : subring B G) : B) ↔ IsUnit a
  rw [isUnit_coe_subring_iff, MulEquiv.isUnit_map]

private lemma dvd_subring_of_dvd_coe {a b : subring B G} (ha : a ≠ 0) (h : (a : B) ∣ (b : B)) :
    a ∣ b := by
  obtain ⟨d, hd⟩ := h
  refine ⟨⟨d, fun g ↦ mul_left_cancel₀ (Subtype.coe_ne_coe.mpr ha) ?_⟩, Subtype.ext hd⟩
  calc (a : B) * (g • d) = g • ((a : B) * d) := by rw [smul_mul', a.2 g]
    _ = (a : B) * d := by rw [← hd, b.2 g]

/-- Strict divisibility `DvdNotUnit` in $B^G$ lifts to strict divisibility in the domain $B$. -/
theorem dvdNotUnit_coe_subring {a₁ a₂ : subring B G} (h : DvdNotUnit a₁ a₂) :
    DvdNotUnit (a₁ : B) (a₂ : B) := by
  obtain ⟨ha₁, c, hc, rfl⟩ := h
  exact ⟨Subtype.coe_ne_coe.mpr ha₁, c, by rwa [isUnit_coe_subring_iff], rfl⟩

variable (B G) in
/-- **Unconditional descent of `WfDvdMonoid` to $B^G$** without finiteness or cohomology
assumptions on $G$. -/
theorem wfDvdMonoid_subring [WfDvdMonoid B] : WfDvdMonoid (subring B G) :=
  Subrelation.wf (r := InvImage DvdNotUnit ((↑) : subring B G → B))
    (fun {_ _} h ↦ dvdNotUnit_coe_subring h)
    (InvImage.wf ((↑) : subring B G → B) wellFounded_dvdNotUnit)

variable (B G) in
/-- **Unconditional descent of `WfDvdMonoid` to the invariant subalgebra $B^G$.** -/
theorem wfDvdMonoid_subalgebra (R : Type*) [CommSemiring R] [Algebra R B] [SMulCommClass G R B]
    [WfDvdMonoid B] : WfDvdMonoid (subalgebra R B G) := by
  refine Subrelation.wf (r := InvImage DvdNotUnit ((↑) : subalgebra R B G → B)) ?_
    (InvImage.wf ((↑) : subalgebra R B G → B) wellFounded_dvdNotUnit)
  intro a₁ a₂ h; obtain ⟨ha₁, c, hc, rfl⟩ := h
  exact ⟨Subtype.coe_ne_coe.mpr ha₁, c, by rwa [isUnit_coe_subalgebra_iff], rfl⟩

end FixedPoints
namespace Algebra.IsInvariant

variable (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
  [Algebra.IsInvariant A B G] [FaithfulSMul A B]

include G in
/-- **Unconditional descent of `WfDvdMonoid` along any injective invariant extension $A \to B$.** -/
theorem wfDvdMonoid [IsDomain B] [WfDvdMonoid B] : WfDvdMonoid A := by
  let e := equivFixedSubring A B G
  refine Subrelation.wf (r := InvImage DvdNotUnit fun a ↦ (e a : B)) ?_
    (InvImage.wf (fun a ↦ (e a : B)) wellFounded_dvdNotUnit)
  intro a₁ a₂ h; obtain ⟨ha₁, c, hc, rfl⟩ := h
  exact ⟨fun hf0 ↦ ha₁ (e.injective (Subtype.ext
    (hf0.trans (congrArg Subtype.val (map_zero e)).symm))),
    e c, by rwa [FixedPoints.isUnit_coe_subring_iff, isUnit_map_iff],
    congrArg Subtype.val (map_mul e a₁ c)⟩

end Algebra.IsInvariant
namespace MulSemiringAction

variable {G B : Type*} [Group G] [CommRing B] [IsDomain B] [MulSemiringAction G B]
/-- **Invariant-generator descent for associate-stable elements** when every unit $1$-cocycle is a
coboundary. -/
theorem exists_mem_fixedPoints_associated_of_forall_associated
    (hH1 : ∀ c : G → Bˣ, IsUnitOneCocycle G B c → IsUnitOneCoboundary G B c)
    {x : B} (hx : ∀ g : G, Associated (g • x) x) :
    ∃ a ∈ FixedPoints.subring B G, Associated a x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · exact ⟨0, zero_mem _, Associated.refl 0⟩
  · classical
    have hunit : ∀ g : G, ∃ u : Bˣ, g • x = u * x := fun g ↦ by
      obtain ⟨u, hu⟩ := (hx g).symm; exact ⟨u, by rw [← hu, mul_comm]⟩
    let c : G → Bˣ := fun g ↦ Classical.choose (hunit g)
    have hc_spec : ∀ g : G, g • x = c g * x := fun g ↦ Classical.choose_spec (hunit g)
    have hc_cocycle : IsUnitOneCocycle G B c := fun g h ↦ Units.ext <| mul_right_cancel₀ hx0 <| by
      calc (c (g * h) : B) * x
        _ = g • ((c h : B) * x) := by rw [← hc_spec (g * h), mul_smul, hc_spec h]
        _ = (g • (c h : B)) * ((c g : B) * x) := by rw [smul_mul', hc_spec g]
        _ = ((c g * (g • c h) : Bˣ) : B) * x := by rw [Units.val_mul, Units.coe_smul]; ac_rfl
    obtain ⟨u, hu⟩ := hH1 c hc_cocycle
    refine ⟨(u⁻¹ : Bˣ) * x, fun g ↦ ?_,
      ⟨u, by calc ((u⁻¹ : Bˣ) : B) * x * u = ((u⁻¹ : Bˣ) * u) * x := by ac_rfl
               _ = x := by rw [Units.inv_mul, one_mul]⟩⟩
    calc g • ((u⁻¹ : Bˣ) * x)
      _ = (g • (u⁻¹ : Bˣ) : Bˣ) * (g • x) := by rw [smul_mul', Units.coe_smul]
      _ = (((g • u)⁻¹ * c g : Bˣ) : B) * x := by
          rw [smul_inv', hc_spec g, Units.val_mul, mul_assoc]
      _ = (u⁻¹ : Bˣ) * x := by congr 2; rw [hu g, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **Invariant-generator descent for $G$-stable principal ideals** under `Subsingleton
(UnitFirstCohomology G B)`. -/
theorem exists_mem_fixedPoints_span_singleton_eq_of_forall_map_eq
    [Subsingleton (UnitFirstCohomology G B)] {x : B}
    (hx : ∀ g : G, Ideal.map (toRingHom G B g) (Ideal.span {x}) = Ideal.span {x}) :
    ∃ a ∈ FixedPoints.subring B G, Ideal.span {a} = Ideal.span {x} := by
  have hassoc : ∀ g : G, Associated (g • x) x := fun g ↦ by
    rw [← Ideal.span_singleton_eq_span_singleton]
    simpa only [Ideal.map_span, Set.image_singleton, toRingHom_apply] using hx g
  obtain ⟨a, ha, ha_assoc⟩ := exists_mem_fixedPoints_associated_of_forall_associated
    ((subsingleton_unitFirstCohomology_iff G B).mp inferInstance) hassoc
  exact ⟨a, ha, Ideal.span_singleton_eq_span_singleton.mpr ha_assoc⟩

end MulSemiringAction
namespace FixedPoints

variable {B G : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
  [Group G] [Finite G] [MulSemiringAction G B]
variable (B G) in
/-- **Samuel's Galois descent of unique factorization (cocycle form).** If a finite group $G$ acts
on a UFD $B$ and every unit $1$-cocycle is a coboundary, then $B^G$ is a UFD. -/
theorem uniqueFactorizationMonoid_subring_of_forall_isUnitOneCoboundary
    (hH1 : ∀ c : G → Bˣ,
      MulSemiringAction.IsUnitOneCocycle G B c → MulSemiringAction.IsUnitOneCoboundary G B c) :
    UniqueFactorizationMonoid (subring B G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  refine { toWellFounded := wfDvdMonoid_subring B G
           irreducible_iff_prime := fun {q} ↦ ⟨fun hq ↦ ⟨hq.ne_zero, hq.not_isUnit, fun y z hyz ↦
             ?_⟩, Prime.irreducible⟩ }
  obtain ⟨p_irred, hp_irred, hpq⟩ := WfDvdMonoid.exists_irreducible_factor
    (by rw [isUnit_coe_subring_iff]; exact hq.not_isUnit) (Subtype.coe_ne_coe.mpr hq.ne_zero)
  have hp : Prime p_irred := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
  let S : Finset (Associates B) := Finset.univ.image (fun g : G ↦ Associates.mk (g • p_irred))
  let rep : Associates B → B := Quot.out
  have hS_mem (g : G) : Associates.mk (g • p_irred) ∈ S := Finset.mem_image_of_mem _ (by simp)
  have hrep_mk (I : Associates B) : Associates.mk (rep I) = I := by
    change Associates.mk (Quot.out I) = I; rw [← Associates.quot_mk_eq_mk]; exact Quot.out_eq I
  have hrep_assoc (b : B) : Associated (rep (Associates.mk b)) b :=
    Associates.mk_eq_mk_iff_associated.mp (hrep_mk _)
  have hrep_prime {I : Associates B} (hI : I ∈ S) : Prime (rep I) := by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hI
    exact (hrep_assoc _).symm.prime
      ((MulEquiv.prime_iff (MulSemiringAction.toRingEquiv G B g).toMulEquiv).mpr hp)
  let x : B := ∏ I ∈ S, rep I
  have hx_dvd_b {w : subring B G} (hpw : p_irred ∣ (w : B)) : x ∣ (w : B) := by
    refine Finset.prod_dvd_of_isRelPrime (fun I hI J hJ hIJ ↦ ?_) (fun I hI ↦ ?_)
    · change IsRelPrime (rep I) (rep J)
      rw [(hrep_prime hI).irreducible.isRelPrime_iff_not_dvd]
      exact fun hdvd ↦ hIJ ((hrep_mk I).symm.trans <| (Associates.mk_eq_mk_iff_associated.mpr
        ((hrep_prime hI).irreducible.associated_of_dvd (hrep_prime hJ).irreducible hdvd)).trans
        (hrep_mk J))
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hI; obtain ⟨k, hk⟩ := hpw
      exact (hrep_assoc (g • p_irred)).dvd.trans ⟨g • k, by rw [← smul_mul', ← hk, w.2 g]⟩
  have hx_stab : ∀ g : G, Associated (g • x) x := fun g ↦ by
    rw [← Associates.mk_eq_mk_iff_associated]
    change Associates.mkMonoidHom (g • x) = Associates.mkMonoidHom (∏ I ∈ S, rep I)
    rw [show g • x = ∏ I ∈ S, g • rep I from map_prod (MulSemiringAction.toRingHom G B g) rep S,
      map_prod Associates.mkMonoidHom, map_prod Associates.mkMonoidHom]
    refine Finset.prod_bij (fun I _ ↦ Associates.mkMonoidHom (g • rep I)) ?_ ?_ ?_ ?_
    · intro I hI; obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨u, hu⟩ := hrep_assoc (h • p_irred)
      change Associates.mk (g • rep (Associates.mk (h • p_irred))) ∈ S
      have hassoc : Associated (g • rep (Associates.mk (h • p_irred))) ((g * h) • p_irred) :=
        ⟨g • u, by rw [Units.coe_smul, ← smul_mul', hu, mul_smul]⟩
      rw [Associates.mk_eq_mk_iff_associated.mpr hassoc]; exact hS_mem (g * h)
    · intro I₁ _ I₂ _ heq
      obtain ⟨u, hu⟩ := Associates.mk_eq_mk_iff_associated.mp heq
      refine (hrep_mk I₁).symm.trans <| (Associates.mk_eq_mk_iff_associated.mpr ⟨g⁻¹ • u, ?_⟩).trans
        (hrep_mk I₂)
      calc rep I₁ * ↑(g⁻¹ • u) = g⁻¹ • (g • rep I₁ * ↑u) := by
            rw [Units.coe_smul, smul_mul', inv_smul_smul]
        _ = rep I₂ := by rw [hu, inv_smul_smul]
    · intro J hJ; obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hJ
      obtain ⟨u, hu⟩ := hrep_assoc ((g⁻¹ * h) • p_irred)
      exact ⟨Associates.mk ((g⁻¹ * h) • p_irred), hS_mem (g⁻¹ * h),
        Associates.mk_eq_mk_iff_associated.mpr
          ⟨g • u, by rw [Units.coe_smul, ← smul_mul', hu, ← mul_smul, mul_inv_cancel_left]⟩⟩
    · intro I _; exact (hrep_mk (Associates.mk (g • rep I))).symm
  obtain ⟨a_val, ha_mem, ha_assoc⟩ :=
    MulSemiringAction.exists_mem_fixedPoints_associated_of_forall_associated hH1 hx_stab
  let a : subring B G := ⟨a_val, ha_mem⟩
  have hpx : p_irred ∣ x := (hrep_assoc p_irred).symm.dvd.trans
    (Finset.dvd_prod_of_mem rep (by simpa [one_smul] using hS_mem 1))
  have ha_nu : ¬ IsUnit a := fun hau ↦ hp.not_isUnit
    (isUnit_of_dvd_unit (hpx.trans ha_assoc.symm.dvd) (isUnit_coe_subring_iff.mpr hau))
  have ha0 : a ≠ 0 := fun ha_eq ↦
    let ⟨I, hI, hI0⟩ := Finset.prod_eq_zero_iff.mp
      (ha_assoc.eq_zero_iff.mp (congrArg Subtype.val ha_eq))
    (hrep_prime hI).ne_zero hI0
  obtain ⟨b, hqb⟩ := dvd_subring_of_dvd_coe ha0 (ha_assoc.dvd.trans (hx_dvd_b hpq))
  have hb_unit : IsUnit b := (hq.isUnit_or_isUnit hqb).resolve_left ha_nu
  have hqa_assoc_B : Associated (q : B) x := by
    have haq : Associated a q := ⟨hb_unit.unit, hqb.symm⟩
    exact (haq.symm.map (subring B G).subtype.toMonoidHom).trans ha_assoc
  have hp_yz : p_irred ∣ (y : B) * (z : B) := by
    obtain ⟨w, hw⟩ := hyz
    exact hpx.trans (hqa_assoc_B.symm.dvd.trans ⟨(w : B), congrArg Subtype.val hw⟩)
  rcases hp.dvd_or_dvd hp_yz with hpy | hpz
  · exact Or.inl (dvd_subring_of_dvd_coe hq.ne_zero (hqa_assoc_B.dvd.trans (hx_dvd_b hpy)))
  · exact Or.inr (dvd_subring_of_dvd_coe hq.ne_zero (hqa_assoc_B.dvd.trans (hx_dvd_b hpz)))

variable (B G) in
/-- **Samuel's Galois descent of unique factorization ($H^1(G, B^\times) = 1$).** -/
theorem uniqueFactorizationMonoid_subring_of_subsingleton_unitFirstCohomology
    [Subsingleton (MulSemiringAction.UnitFirstCohomology G B)] :
    UniqueFactorizationMonoid (subring B G) :=
  uniqueFactorizationMonoid_subring_of_forall_isUnitOneCoboundary B G
    ((MulSemiringAction.subsingleton_unitFirstCohomology_iff G B).mp inferInstance)

variable (B G) in
/-- **Samuel's Galois descent of unique factorization for `FixedPoints.subalgebra R B G`.** -/
theorem uniqueFactorizationMonoid_subalgebra_of_subsingleton_unitFirstCohomology
    (R : Type*) [CommSemiring R] [Algebra R B] [SMulCommClass G R B]
    [Subsingleton (MulSemiringAction.UnitFirstCohomology G B)] :
    UniqueFactorizationMonoid (subalgebra R B G) :=
  (subringMulEquivSubalgebra R).uniqueFactorizationMonoid
    (uniqueFactorizationMonoid_subring_of_subsingleton_unitFirstCohomology B G)

end FixedPoints
namespace Algebra.IsInvariant

/-- **Samuel's Galois descent of unique factorization for injective invariant extensions.** -/
theorem uniqueFactorizationMonoid_of_subsingleton_unitFirstCohomology
    (A B G : Type*) [CommRing A] [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    [Algebra A B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] [FaithfulSMul A B]
    [Subsingleton (MulSemiringAction.UnitFirstCohomology G B)] :
    UniqueFactorizationMonoid A :=
  (equivFixedSubring A B G).symm.toMulEquiv.uniqueFactorizationMonoid
    (FixedPoints.uniqueFactorizationMonoid_subring_of_subsingleton_unitFirstCohomology B G)

end Algebra.IsInvariant

/-! ### Character-vanishing criteria -/

namespace MvPolynomial

/-- Over a reduced commutative ring $k$ (in particular over any integral domain or field), any
group $G$ acting on $k[X_\sigma]$ by $k$-algebra automorphisms acts trivially on the unit group
$(k[X_\sigma])^\times$. -/
theorem units_smul_eq_self {σ k G : Type*} [CommRing k] [IsReduced k] [Group G]
    [MulSemiringAction G (MvPolynomial σ k)] [SMulCommClass G k (MvPolynomial σ k)]
    (g : G) (u : (MvPolynomial σ k)ˣ) : g • u = u := by
  obtain ⟨r, -, hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  ext; rw [Units.coe_smul, hu, ← MvPolynomial.algebraMap_eq, smul_algebraMap]

end MvPolynomial
namespace MulSemiringAction

variable {G B : Type*} [Group G] [CommRing B] [MulSemiringAction G B]
/-- When $G$ acts trivially on $B^\times$, a map $c : G \to B^\times$ is a unit $1$-cocycle if
and only if it preserves multiplication. -/
theorem isUnitOneCocycle_iff_map_mul_of_forall_smul_eq
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) {c : G → Bˣ} :
    IsUnitOneCocycle G B c ↔ ∀ g h : G, c (g * h) = c g * c h := by
  simp_rw [isUnitOneCocycle_iff, htriv]

/-- When $G$ acts trivially on $B^\times$, the unit $1$-cocycle group $Z^1(G, B^\times)$ is
canonically isomorphic to the character group $\mathrm{Hom}(G, B^\times) = (G \to_* B^\times)$. -/
def unitOneCocycleEquivMonoidHom (htriv : ∀ (g : G) (u : Bˣ), g • u = u) :
    unitOneCocycleSubgroup G B ≃* (G →* Bˣ) :=
  { toFun := fun c ↦ { toFun := c.1, map_one' := c.2.map_one,
                       map_mul' := fun g h ↦ by rw [c.2 g h, htriv] }
    invFun := fun χ ↦ ⟨χ, fun g h ↦ by rw [map_mul, htriv]⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- Pointwise evaluation of `MulSemiringAction.unitOneCocycleEquivMonoidHom`. -/
@[simp, grind =]
theorem unitOneCocycleEquivMonoidHom_apply_apply (htriv : ∀ (g : G) (u : Bˣ), g • u = u)
    (c : unitOneCocycleSubgroup G B) (g : G) :
    unitOneCocycleEquivMonoidHom htriv c g = (c : G → Bˣ) g := rfl

/-- Underlying function of `(MulSemiringAction.unitOneCocycleEquivMonoidHom htriv).symm χ`. -/
@[simp, grind =]
theorem coe_unitOneCocycleEquivMonoidHom_symm_apply (htriv : ∀ (g : G) (u : Bˣ), g • u = u)
    (χ : G →* Bˣ) :
    ((unitOneCocycleEquivMonoidHom htriv).symm χ : G → Bˣ) = χ := rfl

/-- When $G$ acts trivially on $B^\times$, a map $c : G \to B^\times$ is a unit $1$-coboundary if
and only if $c = 1$. -/
theorem isUnitOneCoboundary_iff_eq_one_of_forall_smul_eq
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) {c : G → Bˣ} :
    IsUnitOneCoboundary G B c ↔ c = 1 := by
  rw [isUnitOneCoboundary_iff]; simp_rw [htriv, mul_inv_cancel]
  exact ⟨fun ⟨_, hc⟩ ↦ funext hc, fun hc ↦ ⟨1, fun g ↦ congrFun hc g⟩⟩

/-- When $G$ acts trivially on $B^\times$, the coboundary subgroup $B^1(G, B^\times)$ is trivial
(`⊥`). -/
theorem unitOneCoboundarySubgroup_eq_bot_of_forall_smul_eq
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) : unitOneCoboundarySubgroup G B = ⊥ := by
  ext c
  rw [mem_unitOneCoboundarySubgroup_iff, isUnitOneCoboundary_iff_eq_one_of_forall_smul_eq htriv,
    Subgroup.mem_bot, Subtype.ext_iff]
  rfl

/-- When $G$ acts trivially on $B^\times$, the first unit cohomology group $H^1(G, B^\times)$ is
canonically isomorphic to the character group $\mathrm{Hom}(G, B^\times) = (G \to_* B^\times)$. -/
def unitFirstCohomologyEquivMonoidHom (htriv : ∀ (g : G) (u : Bˣ), g • u = u) :
    UnitFirstCohomology G B ≃* (G →* Bˣ) where
  toFun := QuotientGroup.lift (unitOneCoboundarySubgroup G B)
    (unitOneCocycleEquivMonoidHom htriv).toMonoidHom (fun c hc ↦ by
      rw [unitOneCoboundarySubgroup_eq_bot_of_forall_smul_eq htriv, Subgroup.mem_bot] at hc
      simp [hc])
  invFun χ := QuotientGroup.mk ((unitOneCocycleEquivMonoidHom htriv).symm χ)
  left_inv x := by induction x using QuotientGroup.induction_on with | H _ => rfl
  right_inv χ := (unitOneCocycleEquivMonoidHom htriv).apply_symm_apply χ
  map_mul' := map_mul _

/-- Pointwise evaluation of `MulSemiringAction.unitFirstCohomologyEquivMonoidHom` on a quotient
class `QuotientGroup.mk c`. -/
@[simp, grind =]
theorem unitFirstCohomologyEquivMonoidHom_mk_apply (htriv : ∀ (g : G) (u : Bˣ), g • u = u)
    (c : unitOneCocycleSubgroup G B) (g : G) :
    unitFirstCohomologyEquivMonoidHom htriv (QuotientGroup.mk c) g = (c : G → Bˣ) g := rfl

/-- Evaluation of `(MulSemiringAction.unitFirstCohomologyEquivMonoidHom htriv).symm`. -/
@[simp, grind =]
theorem unitFirstCohomologyEquivMonoidHom_symm_apply (htriv : ∀ (g : G) (u : Bˣ), g • u = u)
    (χ : G →* Bˣ) :
    (unitFirstCohomologyEquivMonoidHom htriv).symm χ =
      QuotientGroup.mk ((unitOneCocycleEquivMonoidHom htriv).symm χ) := rfl

end MulSemiringAction
namespace FixedPoints
private lemma subsingleton_monoidHom_of_commutator_eq_top {G M : Type*} [Group G] [CommGroup M]
    (hG : commutator G = ⊤) : Subsingleton (G →* M) :=
  ⟨fun f₁ f₂ ↦ MonoidHom.ext fun g ↦
    (MonoidHom.mem_ker.mp
      (Group.Abelianization.commutator_le_ker f₁ (hG ▸ Subgroup.mem_top g))).trans
      (MonoidHom.mem_ker.mp
        (Group.Abelianization.commutator_le_ker f₂ (hG ▸ Subgroup.mem_top g))).symm⟩

private lemma subsingleton_monoidHom_of_pow_natCard_eq_one {G M : Type*} [Group G]
    [Group M] (hM : ∀ u : M, u ^ Nat.card G = 1 → u = 1) : Subsingleton (G →* M) := by
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  have h1 : ∀ (f : G →* M) (g : G), f g = 1 := fun f g ↦
    hM (f g) (by rw [← map_pow, pow_card_eq_one', map_one])
  ext g; rw [h1 f₁ g, h1 f₂ g]

/-- **Character-vanishing UFD descent** when $G$ fixes $B^\times$ and $\mathrm{Hom}(G, B^\times)$
is trivial. -/
theorem uniqueFactorizationMonoid_subring_of_subsingleton_monoidHom {B G : Type*} [CommRing B]
    [IsDomain B] [UniqueFactorizationMonoid B] [Group G] [Finite G] [MulSemiringAction G B]
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) [Subsingleton (G →* Bˣ)] :
    UniqueFactorizationMonoid (subring B G) := by
  have := (MulSemiringAction.unitFirstCohomologyEquivMonoidHom htriv).subsingleton
  exact uniqueFactorizationMonoid_subring_of_subsingleton_unitFirstCohomology B G

/-- **Polynomial character-vanishing UFD descent** over a UFD $k$ when $\mathrm{Hom}(G, k^\times)$
is trivial. -/
theorem uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_subsingleton_monoidHom
    (σ k G : Type*) [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k]
    [Group G] [Finite G] [MulSemiringAction G (MvPolynomial σ k)]
    [SMulCommClass G k (MvPolynomial σ k)] [Subsingleton (G →* kˣ)] :
    UniqueFactorizationMonoid (subalgebra k (MvPolynomial σ k) G) := by
  have htriv : ∀ (g : G) (u : (MvPolynomial σ k)ˣ), g • u = u := MvPolynomial.units_smul_eq_self
  have : Subsingleton (G →* (MvPolynomial σ k)ˣ) := by
    refine ⟨fun χ₁ χ₂ ↦ ?_⟩
    let π : (MvPolynomial σ k)ˣ →* kˣ := Units.map MvPolynomial.constantCoeff.toMonoidHom
    have hπ_inj : Function.Injective π := fun u₁ u₂ hu ↦ by
      obtain ⟨r₁, -, hu₁⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u₁.isUnit
      obtain ⟨r₂, -, hu₂⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u₂.isUnit
      have hval : MvPolynomial.constantCoeff (u₁ : MvPolynomial σ k) =
          MvPolynomial.constantCoeff (u₂ : MvPolynomial σ k) := congrArg Units.val hu
      rw [hu₁, hu₂, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_C] at hval
      ext; rw [hu₁, hu₂, hval]
    have hcomp : π.comp χ₁ = π.comp χ₂ := Subsingleton.elim _ _
    exact MonoidHom.ext fun g ↦ hπ_inj (DFunLike.congr_fun hcomp g)
  have : Subsingleton (MulSemiringAction.UnitFirstCohomology G (MvPolynomial σ k)) :=
    (MulSemiringAction.unitFirstCohomologyEquivMonoidHom htriv).subsingleton
  exact uniqueFactorizationMonoid_subalgebra_of_subsingleton_unitFirstCohomology
    (MvPolynomial σ k) G k

/-- **Perfect-group UFD descent (Noether--Samuel)** when $[G, G] = G$ fixes $B^\times$. -/
theorem uniqueFactorizationMonoid_subring_of_commutator_eq_top {B G : Type*} [CommRing B]
    [IsDomain B] [UniqueFactorizationMonoid B] [Group G] [Finite G] [MulSemiringAction G B]
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) (hperf : commutator G = ⊤) :
    UniqueFactorizationMonoid (subring B G) := by
  have := subsingleton_monoidHom_of_commutator_eq_top (M := Bˣ) hperf
  exact uniqueFactorizationMonoid_subring_of_subsingleton_monoidHom htriv

/-- **Perfect-group polynomial UFD descent** for $[G, G] = G$ on $k[X_\sigma]$. -/
theorem uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_commutator_eq_top (σ k G : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] [Group G] [Finite G]
    [MulSemiringAction G (MvPolynomial σ k)] [SMulCommClass G k (MvPolynomial σ k)]
    (hperf : commutator G = ⊤) : UniqueFactorizationMonoid (subalgebra k (MvPolynomial σ k) G) := by
  have := subsingleton_monoidHom_of_commutator_eq_top (M := kˣ) hperf
  exact uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_subsingleton_monoidHom σ k G

/-- **Torsion-free unit UFD descent** when $G$ fixes $B^\times$ and $B^\times$ has trivial
$\lvert G \rvert$-torsion. -/
theorem uniqueFactorizationMonoid_subring_of_pow_natCard_eq_one {B G : Type*} [CommRing B]
    [IsDomain B] [UniqueFactorizationMonoid B] [Group G] [Finite G] [MulSemiringAction G B]
    (htriv : ∀ (g : G) (u : Bˣ), g • u = u) (htors : ∀ u : Bˣ, u ^ Nat.card G = 1 → u = 1) :
    UniqueFactorizationMonoid (subring B G) := by
  have := subsingleton_monoidHom_of_pow_natCard_eq_one htors
  exact uniqueFactorizationMonoid_subring_of_subsingleton_monoidHom htriv

/-- **Torsion-free scalar unit polynomial UFD descent** over a UFD $k$. -/
theorem uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_pow_natCard_eq_one (σ k G : Type*)
    [CommRing k] [IsDomain k] [UniqueFactorizationMonoid k] [Group G] [Finite G]
    [MulSemiringAction G (MvPolynomial σ k)] [SMulCommClass G k (MvPolynomial σ k)]
    (htors : ∀ u : kˣ, u ^ Nat.card G = 1 → u = 1) :
    UniqueFactorizationMonoid (subalgebra k (MvPolynomial σ k) G) := by
  have := subsingleton_monoidHom_of_pow_natCard_eq_one htors
  exact uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_subsingleton_monoidHom σ k G

/-- **Odd-order polynomial UFD descent** for `Odd (Nat.card G)` on $\mathbb{Q}[X_\sigma]$. -/
theorem uniqueFactorizationMonoid_mvPolynomial_rat_of_odd_natCard
    (σ G : Type*) [Group G] [Finite G] [MulSemiringAction G (MvPolynomial σ ℚ)]
    [SMulCommClass G ℚ (MvPolynomial σ ℚ)] (hodd : Odd (Nat.card G)) :
    UniqueFactorizationMonoid (subalgebra ℚ (MvPolynomial σ ℚ) G) := by
  refine uniqueFactorizationMonoid_mvPolynomial_subalgebra_of_pow_natCard_eq_one σ ℚ G fun u hu ↦ ?_
  ext
  have hval : (u : ℚ) ^ Nat.card G = (1 : ℚ) ^ Nat.card G := by
    rw [one_pow]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu
  exact hodd.pow_injective hval

end FixedPoints

/-! ### Quadratic invariant non-factorial witness (`ℚ[X_0, X_1]^{±1}`) -/

namespace MvPolynomial

/-- Group homomorphism $\mathbb{Z}^\times \to \mathrm{Aut}_R(R[X_\sigma])$ sending $1 \mapsto 1$
and $-1 \mapsto (X_i \mapsto -X_i)$. -/
noncomputable def intUnitsNegActionHom (σ R : Type*) [CommRing R] :
    ℤˣ →* (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R) where
  toFun u := if u = 1 then 1 else negVarsAlgEquiv σ R
  map_one' := by simp
  map_mul' u v := by
    have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
    have hsq : negVarsAlgEquiv σ R * negVarsAlgEquiv σ R = 1 :=
      AlgEquiv.ext fun p ↦ (negVarsAlgEquiv σ R).left_inv p
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [hneg1, mul_neg, hsq]

/-- Explicit unfolding of `MvPolynomial.intUnitsNegActionHom`. -/
theorem intUnitsNegActionHom_def (σ R : Type*) [CommRing R] (u : ℤˣ) :
    intUnitsNegActionHom σ R u = if u = 1 then 1 else negVarsAlgEquiv σ R := rfl

/-- `MvPolynomial.intUnitsNegActionHom σ R` sends `1 : ℤˣ` to `1`. -/
@[grind =]
theorem intUnitsNegActionHom_one (σ R : Type*) [CommRing R] : intUnitsNegActionHom σ R 1 = 1 := by
  simp [intUnitsNegActionHom]

/-- `MvPolynomial.intUnitsNegActionHom σ R` sends `-1 : ℤˣ` to `negVarsAlgEquiv σ R`. -/
@[simp, grind =]
theorem intUnitsNegActionHom_neg_one (σ R : Type*) [CommRing R] :
    intUnitsNegActionHom σ R (-1) = negVarsAlgEquiv σ R := by
  have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
  simp [intUnitsNegActionHom, hneg1]

namespace IntUnitsNegAction

-- Suppress the tautological `ℤ`-module scalar action of `ℤˣ` so `ℤˣ` acts unambiguously on
-- `MvPolynomial σ R` by the coordinate-negating `R`-algebra automorphisms `(X_i ↦ ±X_i)`.
attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Scoped `MulSemiringAction` of $\mathbb{Z}^\times = \{\pm 1\}$ on $R[X_\sigma]$ negating every
coordinate variable $X_i \mapsto -X_i$. -/
@[instance_reducible]
noncomputable scoped instance instMulSemiringAction (σ R : Type*) [CommRing R] :
    MulSemiringAction ℤˣ (MvPolynomial σ R) :=
  MulSemiringAction.compHom (MvPolynomial σ R)
    ((MulSemiringAction.toRingEquiv (MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R)
      (MvPolynomial σ R)).comp (intUnitsNegActionHom σ R))

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Scoped $R$-linearity (`SMulCommClass ℤˣ R`) of the coordinate-negating $\mathbb{Z}^\times$
action on $R[X_\sigma]$. -/
scoped instance instSMulCommClass (σ R : Type*) [CommRing R] :
    SMulCommClass ℤˣ R (MvPolynomial σ R) where
  smul_comm u r p := map_smul (intUnitsNegActionHom σ R u) r p

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Explicit unfolding of the coordinate-negating $\mathbb{Z}^\times$-action on `MvPolynomial σ R`.
-/
theorem smul_def (σ R : Type*) [CommRing R] (u : ℤˣ) (p : MvPolynomial σ R) :
    u • p = intUnitsNegActionHom σ R u p := rfl

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Under `IntUnitsNegAction`, `-1 : ℤˣ` negates each coordinate variable `MvPolynomial.X i`. -/
@[simp, grind =]
theorem neg_one_smul_X (σ R : Type*) [CommRing R] (i : σ) :
    (-1 : ℤˣ) • (MvPolynomial.X i : MvPolynomial σ R) = -MvPolynomial.X i := by
  rw [smul_def, intUnitsNegActionHom_neg_one, negVarsAlgEquiv_X]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Under `IntUnitsNegAction`, `-1 : ℤˣ` fixes every constant polynomial `MvPolynomial.C r`. -/
@[simp, grind =]
theorem neg_one_smul_C (σ R : Type*) [CommRing R] (r : R) :
    (-1 : ℤˣ) • (MvPolynomial.C r : MvPolynomial σ R) = MvPolynomial.C r := by
  rw [smul_def, intUnitsNegActionHom_neg_one, negVarsAlgEquiv_C]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
private lemma even_totalDegree_of_mem_fixedPoints {σ : Type*} {p : MvPolynomial σ ℚ}
    (hp : p ∈ FixedPoints.subring (MvPolynomial σ ℚ) ℤˣ) : Even p.totalDegree := by
  obtain rfl | hp0 := eq_or_ne p 0
  · simp
  · classical
    obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp0) (fun m ↦ m.sum fun _ e ↦ e)
    change p.totalDegree = d.degree at hsup; rw [hsup]; by_contra hodd
    have hcoeff : ((-1 : ℤˣ) • p).coeff d = p.coeff d := congrArg (fun q ↦ q.coeff d) (hp (-1))
    rw [smul_def, intUnitsNegActionHom_neg_one, MvPolynomial.coeff_negVarsAlgEquiv,
      (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_mul] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd (by linarith)

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The sign character $\chi : \mathbb{Z}^\times \to (R[X_\sigma])^\times$ sending $1 \mapsto 1$
and $-1 \mapsto -1$. -/
noncomputable def intUnitsSignCocycle (σ R : Type*) [CommRing R] : ℤˣ → (MvPolynomial σ R)ˣ :=
  fun u ↦ if u = 1 then 1 else -1

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Explicit unfolding of `MvPolynomial.IntUnitsNegAction.intUnitsSignCocycle`. -/
theorem intUnitsSignCocycle_def (σ R : Type*) [CommRing R] (u : ℤˣ) :
    intUnitsSignCocycle σ R u = if u = 1 then 1 else -1 := rfl

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- `intUnitsSignCocycle σ R` sends `1 : ℤˣ` to `1`. -/
@[simp, grind =]
theorem intUnitsSignCocycle_one (σ R : Type*) [CommRing R] :
    intUnitsSignCocycle σ R 1 = 1 := by simp [intUnitsSignCocycle]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- `intUnitsSignCocycle σ R` sends `-1 : ℤˣ` to `-1`. -/
@[simp, grind =]
theorem intUnitsSignCocycle_neg_one (σ R : Type*) [CommRing R] :
    intUnitsSignCocycle σ R (-1) = -1 := by
  have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
  simp [intUnitsSignCocycle, hneg1]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- For $\mathbb{Z}^\times$ acting on $R[X_\sigma]$ by negating variables over any reduced
commutative ring $R$, the sign map $\chi : \mathbb{Z}^\times \to (R[X_\sigma])^\times$ is a
multiplicative unit $1$-cocycle. -/
theorem isUnitOneCocycle_intUnitsSignCocycle (σ R : Type*) [CommRing R] [IsReduced R] :
    MulSemiringAction.IsUnitOneCocycle ℤˣ (MvPolynomial σ R) (intUnitsSignCocycle σ R) := by
  intro g h; rw [MvPolynomial.units_smul_eq_self]
  rcases Int.units_eq_one_or g with rfl | rfl <;>
  rcases Int.units_eq_one_or h with rfl | rfl <;> simp [mul_neg, neg_neg]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Over $\mathbb{Q}[X_0, X_1]$ with $\mathbb{Z}^\times$ negating $X_0, X_1$, the sign cocycle
$\chi : \mathbb{Z}^\times \to (\mathbb{Q}[X_0, X_1])^\times$ is *not* a unit $1$-coboundary. -/
theorem not_isUnitOneCoboundary_intUnitsSignCocycle :
    ¬ MulSemiringAction.IsUnitOneCoboundary ℤˣ (MvPolynomial (Fin 2) ℚ)
        (intUnitsSignCocycle (Fin 2) ℚ) := by
  rw [MulSemiringAction.isUnitOneCoboundary_iff_eq_one_of_forall_smul_eq
    MvPolynomial.units_smul_eq_self]
  intro h1
  have hval := congrArg Units.val (congrFun h1 (-1))
  rw [intUnitsSignCocycle_neg_one, Pi.one_apply, Units.val_neg, Units.val_one] at hval
  have h0 := congrArg (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 2)) hval
  simp only [map_neg, map_one] at h0; norm_num at h0

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The first unit cohomology group $H^1(\mathbb{Z}^\times, \mathbb{Q}[X_0, X_1]^\times)$ is
nontrivial (`Nontrivial`). -/
theorem nontrivial_unitFirstCohomology_rat :
    Nontrivial (MulSemiringAction.UnitFirstCohomology ℤˣ (MvPolynomial (Fin 2) ℚ)) := by
  rw [← not_subsingleton_iff_nontrivial, MulSemiringAction.subsingleton_unitFirstCohomology_iff]
  push Not
  exact ⟨intUnitsSignCocycle (Fin 2) ℚ, isUnitOneCocycle_intUnitsSignCocycle (Fin 2) ℚ,
    not_isUnitOneCoboundary_intUnitsSignCocycle⟩

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The principal ideal $X_0 \mathbb{Q}[X_0, X_1]$ is $\mathbb{Z}^\times$-stable under coordinate
negation. -/
theorem map_span_X_zero_eq (g : ℤˣ) :
    Ideal.map (MulSemiringAction.toRingHom ℤˣ (MvPolynomial (Fin 2) ℚ) g)
      (Ideal.span {MvPolynomial.X 0}) = Ideal.span {MvPolynomial.X 0} := by
  rw [Ideal.map_span, Set.image_singleton, MulSemiringAction.toRingHom_apply]
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul_X, Ideal.span_singleton_neg]

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Despite being $\mathbb{Z}^\times$-stable, the principal ideal $X_0 \mathbb{Q}[X_0, X_1]$
admits *no* invariant generator in $\mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$. -/
theorem not_exists_mem_fixedPoints_span_eq_span_X_zero :
    ¬ ∃ a ∈ FixedPoints.subring (MvPolynomial (Fin 2) ℚ) ℤˣ,
        Ideal.span {a} = Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)} := by
  rintro ⟨a, ha_mem, hspan⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  obtain ⟨r, -, hru⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have ha0 : a ≠ 0 := fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (by rw [← hu, h0, zero_mul])
  have hdeg : (a * (u : MvPolynomial (Fin 2) ℚ)).totalDegree = 1 := by
    rw [hu, MvPolynomial.totalDegree_X]
  rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 u.ne_zero, hru, MvPolynomial.totalDegree_C,
    add_zero] at hdeg
  exact Nat.not_even_one (hdeg ▸ even_totalDegree_of_mem_fixedPoints ha_mem)

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The quadratic invariant monomial $v := X_0 X_1 \in \mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$. -/
noncomputable def quadricCrossTerm : FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) ℤˣ :=
  ⟨MvPolynomial.X 0 * MvPolynomial.X 1, fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul ℤˣ _
    · rw [smul_mul', neg_one_smul_X, neg_one_smul_X, neg_mul_neg]⟩

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Underlying polynomial of `quadricCrossTerm` is `MvPolynomial.X 0 * MvPolynomial.X 1`. -/
@[simp, grind =]
theorem coe_quadricCrossTerm :
    (quadricCrossTerm : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 0 * MvPolynomial.X 1 := rfl

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
private lemma isUnit_of_totalDegree_eq_zero
    {a : FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) ℤˣ}
    (ha0 : (a : MvPolynomial (Fin 2) ℚ) ≠ 0)
    (hdeg : (a : MvPolynomial (Fin 2) ℚ).totalDegree = 0) : IsUnit a := by
  have heq : (a : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C ((a : MvPolynomial (Fin 2) ℚ).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc0 : (a : MvPolynomial (Fin 2) ℚ).coeff 0 ≠ 0 := fun h0 ↦ ha0 (by rw [heq, h0, map_zero])
  rw [← FixedPoints.isUnit_coe_subalgebra_iff, heq]
  exact (IsUnit.mk0 _ hc0).map MvPolynomial.C

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The quadratic invariant $X_0 X_1$ is irreducible in $\mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$. -/
theorem irreducible_quadricCrossTerm : Irreducible quadricCrossTerm := by
  have hdeg_v : (quadricCrossTerm : MvPolynomial (Fin 2) ℚ).totalDegree = 2 := by
    rw [coe_quadricCrossTerm, MvPolynomial.totalDegree_mul_of_isDomain
      (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1), MvPolynomial.totalDegree_X,
      MvPolynomial.totalDegree_X]
  refine ⟨fun hu ↦ by
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp
      (FixedPoints.isUnit_coe_subalgebra_iff.mpr hu)).2; omega, fun a b hab ↦ ?_⟩
  have hab_B : (quadricCrossTerm : MvPolynomial (Fin 2) ℚ) = a.1 * b.1 := congrArg Subtype.val hab
  have hv0 : (quadricCrossTerm : MvPolynomial (Fin 2) ℚ) ≠ 0 :=
    coe_quadricCrossTerm ▸ mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have ha0 : (a : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h0 ↦ hv0 (by rw [hab_B, h0, zero_mul])
  have hb0 : (b : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h0 ↦ hv0 (by rw [hab_B, h0, mul_zero])
  have hsum : (a : MvPolynomial (Fin 2) ℚ).totalDegree + (b : MvPolynomial (Fin 2) ℚ).totalDegree =
      2 := by rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab_B, hdeg_v]
  obtain ⟨ka, hka⟩ := even_totalDegree_of_mem_fixedPoints (p := (a : MvPolynomial (Fin 2) ℚ)) a.2
  obtain ⟨kb, hkb⟩ := even_totalDegree_of_mem_fixedPoints (p := (b : MvPolynomial (Fin 2) ℚ)) b.2
  rcases (by omega : ka = 0 ∨ kb = 0) with rfl | rfl
  · exact Or.inl (isUnit_of_totalDegree_eq_zero ha0 (by omega))
  · exact Or.inr (isUnit_of_totalDegree_eq_zero hb0 (by omega))

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- The quadratic invariant $X_0 X_1$ is *not* prime in $\mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$,
because $(X_0 X_1)^2 = X_0^2 \cdot X_1^2$ whereas $X_0 X_1$ divides neither $X_0^2$ nor $X_1^2$. -/
theorem not_prime_quadricCrossTerm : ¬ Prime quadricCrossTerm := by
  intro hp
  have hsq_inv : ∀ i : Fin 2, ∀ u : ℤˣ,
      u • ((MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) ^ 2) = (MvPolynomial.X i) ^ 2 := by
    intro i u; rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul ℤˣ _
    · rw [sq, smul_mul', neg_one_smul_X, neg_mul_neg, ← sq]
  let u_sq : FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) ℤˣ := ⟨_, hsq_inv 0⟩
  let w_sq : FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) ℤˣ := ⟨_, hsq_inv 1⟩
  have hdvd : quadricCrossTerm ∣ u_sq * w_sq := ⟨quadricCrossTerm, Subtype.ext <| by
    change (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 =
      (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 0 * MvPolynomial.X 1); ring⟩
  have hndvd (j : Fin 2) (q : MvPolynomial (Fin 2) ℚ)
      (hqB : (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) ^ 2 =
        (MvPolynomial.X 0 * MvPolynomial.X 1) * q) : False := by
    have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = j then (1 : ℚ) else 0)) hqB
    fin_cases j <;> (simp only [map_pow, map_mul, MvPolynomial.eval_X] at hev; norm_num at hev)
  rcases hp.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact hndvd 0 _ (congrArg Subtype.val hq)
  · exact hndvd 1 _ (congrArg Subtype.val hq)

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- **Non-factoriality of $\mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$ (`FixedPoints.subalgebra`).** -/
theorem not_uniqueFactorizationMonoid_fixedPoints_rat :
    ¬ UniqueFactorizationMonoid (FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ) ℤˣ) :=
  fun hufd ↦ not_prime_quadricCrossTerm
    ((@UniqueFactorizationMonoid.irreducible_iff_prime _ _ hufd _).mp irreducible_quadricCrossTerm)

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- **Non-factoriality of $\mathbb{Q}[X_0, X_1]^{\{\pm 1\}}$ (`FixedPoints.subring`).** -/
theorem not_uniqueFactorizationMonoid_fixedPoints_subring_rat :
    ¬ UniqueFactorizationMonoid (FixedPoints.subring (MvPolynomial (Fin 2) ℚ) ℤˣ) :=
  fun hufd ↦ not_uniqueFactorizationMonoid_fixedPoints_rat
    ((FixedPoints.subringMulEquivSubalgebra ℚ).uniqueFactorizationMonoid hufd)

end IntUnitsNegAction
end MvPolynomial
namespace MulSemiringAction

open scoped MvPolynomial.IntUnitsNegAction
attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Non-vacuity and non-tautology witnesses for `IsUnitOneCocycle` on the nontrivial carrier
$\mathbb{Z}^\times \to (\mathbb{Q}[X_0, X_1])^\times$: the sign map is a unit $1$-cocycle whereas
the constant map $-1$ is not. -/
theorem exists_isUnitOneCocycle_and_exists_not_isUnitOneCocycle :
    ∃ (G B : Type) (_ : Group G) (_ : CommRing B) (_ : Nontrivial G) (_ : Nontrivial B)
      (_ : MulSemiringAction G B) (c₁ c₂ : G → Bˣ),
      IsUnitOneCocycle G B c₁ ∧ ¬ IsUnitOneCocycle G B c₂ := by
  refine ⟨ℤˣ, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, ⟨⟨1, -1, by decide⟩⟩,
    inferInstance, MvPolynomial.IntUnitsNegAction.instMulSemiringAction (Fin 2) ℚ,
    MvPolynomial.IntUnitsNegAction.intUnitsSignCocycle (Fin 2) ℚ, fun _ ↦ -1,
    MvPolynomial.IntUnitsNegAction.isUnitOneCocycle_intUnitsSignCocycle (Fin 2) ℚ, fun hc₂ ↦ ?_⟩
  have hval := congrArg (MvPolynomial.constantCoeff (R := ℚ) (σ := Fin 2))
    (congrArg Units.val hc₂.map_one)
  simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hval; norm_num at hval

attribute [-instance] Units.instSMul Units.instSMulZeroClass Units.instDistribSMulUnits
  Units.instMulAction Units.instDistribMulAction Units.instMulDistribMulAction in
/-- Non-vacuity and non-tautology witnesses for `IsUnitOneCoboundary` on the nontrivial carrier
$\mathbb{Z}^\times \to (\mathbb{Q}[X_0, X_1])^\times$: the constant map $1$ is a unit
$1$-coboundary whereas the sign cocycle $\chi$ is a unit $1$-cocycle that is not a coboundary. -/
theorem exists_isUnitOneCoboundary_and_exists_not_isUnitOneCoboundary :
    ∃ (G B : Type) (_ : Group G) (_ : CommRing B) (_ : Nontrivial G) (_ : Nontrivial B)
      (_ : MulSemiringAction G B) (c₁ c₂ : G → Bˣ),
      IsUnitOneCoboundary G B c₁ ∧ IsUnitOneCocycle G B c₂ ∧ ¬ IsUnitOneCoboundary G B c₂ :=
  ⟨ℤˣ, MvPolynomial (Fin 2) ℚ, inferInstance, inferInstance, ⟨⟨1, -1, by decide⟩⟩, inferInstance,
    MvPolynomial.IntUnitsNegAction.instMulSemiringAction (Fin 2) ℚ, 1,
    MvPolynomial.IntUnitsNegAction.intUnitsSignCocycle (Fin 2) ℚ, IsUnitOneCoboundary.one,
    MvPolynomial.IntUnitsNegAction.isUnitOneCocycle_intUnitsSignCocycle (Fin 2) ℚ,
    MvPolynomial.IntUnitsNegAction.not_isUnitOneCoboundary_intUnitsSignCocycle⟩

end MulSemiringAction
