module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.RingTheory.UniversallyCatenary

import TauCeti.RingTheory.CohenMacaulay.Catenary

/-!
# Catenary and Universally Catenary Schemes

This module develops the theory of catenary and universally catenary schemes on top of
`TauCeti.Order.IsCatenary`, `TauCeti.Excellence.IsCatenary`, and
`TauCeti.Excellence.IsUniversallyCatenary`.

First, we establish order-dual symmetry of catenary preorders (`TauCeti.Order.IsCatenary.orderDual`
and `TauCeti.Order.isCatenary_orderDual_iff`) by reversing strict and saturated chains. Because the
specialization partial order on `Spec R` is order-isomorphic to `(PrimeSpectrum R)ᵒᵈ`, order-dual
symmetry identifies catenarity of `Spec R` with ring-theoretic catenarity of `R`.

Next, we define `AlgebraicGeometry.Scheme.IsCatenary` as an abbreviation for
`TauCeti.Order.IsCatenary X` on the specialization order of a scheme and prove its equivalences
across open immersions, open covers, affine open coordinate rings, local stalks, and
specialization-interval Krull dimensions, together with permanence along locally closed
preimmersions and automatic catenarity in Krull dimension at most `1`.

We then define `AlgebraicGeometry.Scheme.IsUniversallyCatenary` for locally Noetherian schemes whose
affine open coordinate rings are universally catenary, prove its stalkwise, open-cover, and
locally-of-finite-type characterizations, establish permanence along morphisms locally of finite
type, immersions, and fiber products, and deduce universal catenarity for Cohen–Macaulay schemes,
regular schemes, locally Noetherian integral schemes of Krull dimension at most `1`, and schemes
locally of finite type over fields, `ℤ`, or Dedekind domains. Finally, we exhibit nontrivial
positive (`Spec ℤ`) and negative (`Spec ℚ[X₀, X₁, …]`) separation witnesses.

## Main declarations

* `TauCeti.Order.IsCatenary.orderDual` and `TauCeti.Order.isCatenary_orderDual_iff`: a preorder is
  catenary if and only if its order dual is catenary.
* `AlgebraicGeometry.Scheme.IsCatenary`: abbreviation for `TauCeti.Order.IsCatenary X` on the
  specialization order of a scheme `X`.
* `AlgebraicGeometry.Scheme.isCatenary_Spec_iff`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_openCover`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_forall_openCover`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_exists_openCover`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_forall_affineOpens`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_forall_stalk`,
  `AlgebraicGeometry.Scheme.isCatenary_iff_krullDim_Icc_add`, and
  `AlgebraicGeometry.Scheme.IsCatenary.krullDim_Icc_eq_length`: affine, open-cover, stalkwise, and
  specialization-interval characterizations of catenary schemes.
* `AlgebraicGeometry.Scheme.IsCatenary.of_isPreimmersion_of_isLocallyClosed_range`,
  `AlgebraicGeometry.Scheme.IsCatenary.of_isImmersion`,
  `AlgebraicGeometry.Scheme.IsCatenary.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsCatenary.of_isClosedImmersion`, and
  `AlgebraicGeometry.Scheme.IsCatenary.of_topologicalKrullDim_le_one`: immersion permanence and
  one-dimensional catenarity.
* `AlgebraicGeometry.Scheme.IsUniversallyCatenary`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.toIsCatenary`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_Spec_iff`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff_forall_affineOpens`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff_forall_stalk`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff_openCover`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff_exists_openCover`, and
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_iff_forall_locallyOfFiniteType_isCatenary`:
  characterizations of universally catenary schemes.
* `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_locallyOfFiniteType`,
  `AlgebraicGeometry.Scheme.IsCatenary.of_locallyOfFiniteType`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_isImmersion`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.pullback_left`, and
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.pullback_right`: permanence under finite-type
  morphisms, immersions, and fiber products.
* `AlgebraicGeometry.Scheme.IsCohenMacaulay.isUniversallyCatenary`,
  `AlgebraicGeometry.Scheme.IsRegular.isUniversallyCatenary`,
  `AlgebraicGeometry.Scheme.IsCohenMacaulay.of_isIntegral_of_topologicalKrullDim_le_one`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_isIntegral_of_topologicalKrullDim_le_one`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_locallyOfFiniteType_Spec_of_isDedekindDomain`,
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_locallyOfFiniteType_Spec_field`, and
  `AlgebraicGeometry.Scheme.IsUniversallyCatenary.of_locallyOfFiniteType_Spec_int`: Cohen–Macaulay,
  regular, curve, and standard base instances and theorems.
* `AlgebraicGeometry.Scheme.not_isCatenary_Spec_mvPolynomial_nat_rat`,
  `AlgebraicGeometry.Scheme.not_isUniversallyCatenary_Spec_mvPolynomial_nat_rat`,
  `AlgebraicGeometry.Scheme.isCatenary_Spec_int`,
  `AlgebraicGeometry.Scheme.isUniversallyCatenary_Spec_int`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_isIntegral_not_isCatenary`, and
  `AlgebraicGeometry.Scheme.exists_nontrivial_isUniversallyCatenary`: nontrivial separation
  witnesses.
-/

public section

universe u

namespace TauCeti.Order

section OrderDual

variable {α : Type*} [Preorder α]

namespace IsCatenary

/-- The order dual of a catenary preorder is catenary: reversing indices maps strict and saturated
chains in `αᵒᵈ` bijectively to strict and saturated chains in `α` of the same length with swapped
endpoints. -/
instance orderDual [IsCatenary α] : IsCatenary αᵒᵈ where
  exists_length_le a b := by
    obtain ⟨n, hn⟩ := IsCatenary.exists_length_le (OrderDual.ofDual b) (OrderDual.ofDual a)
    let g : SetRel.Hom (SetRel.inv {(x, y) : αᵒᵈ × αᵒᵈ | x < y}) {(x, y) : α × α | x < y} :=
      ⟨OrderDual.ofDual, fun h ↦ OrderDual.ofDual_lt_ofDual.mpr h⟩
    refine ⟨n, fun s hsa hsb ↦ ?_⟩
    have h := hn (s.reverse.map g) (by simp [g, hsb]) (by simp [g, hsa])
    simpa using h
  length_eq_of_covBy {s t} hst hst' := by
    let g : SetRel.Hom (SetRel.inv {(x, y) : αᵒᵈ × αᵒᵈ | x ⋖ y}) {(x, y) : α × α | x ⋖ y} :=
      ⟨OrderDual.ofDual, fun h ↦ h.ofDual⟩
    have h := IsCatenary.length_eq_of_covBy (s := s.reverse.map g) (t := t.reverse.map g)
      (by simp [g, hst']) (by simp [g, hst])
    simpa using h

end IsCatenary

/-- A preorder `α` has catenary order dual `αᵒᵈ` if and only if `α` is catenary. -/
@[simp]
theorem isCatenary_orderDual_iff : IsCatenary αᵒᵈ ↔ IsCatenary α :=
  ⟨fun h ↦ @IsCatenary.orderDual αᵒᵈ _ h, fun _ ↦ inferInstance⟩

end OrderDual

end TauCeti.Order

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-! ### Catenary schemes -/

/-- A scheme `X` is *catenary* if its underlying topological space, equipped with the specialization
preorder (`x ≤ y ↔ y ⤳ x`, which is a partial order because every scheme is `T₀`), is a catenary
order: strict specialization chains between fixed endpoints have bounded length and any two
saturated specialization chains between fixed endpoints have the same length. -/
abbrev IsCatenary (X : Scheme.{u}) : Prop :=
  TauCeti.Order.IsCatenary X

section Catenary

variable {X : Scheme.{u}}

/-- The affine scheme `Spec R` of a catenary commutative ring `R` is catenary. -/
instance isCatenary_Spec (R : CommRingCat.{u}) [TauCeti.Excellence.IsCatenary R] :
    (Spec R).IsCatenary :=
  (specOrderIsoPrimeSpectrum R).isCatenary

/-- For any commutative ring `R`, the affine scheme `Spec R` is catenary if and only if `R` is a
catenary ring. -/
@[simp]
theorem isCatenary_Spec_iff (R : CommRingCat.{u}) :
    (Spec R).IsCatenary ↔ TauCeti.Excellence.IsCatenary R :=
  ⟨fun _ ↦ TauCeti.Order.isCatenary_orderDual_iff.mp (specOrderIsoPrimeSpectrum R).symm.isCatenary,
    fun _ ↦ inferInstance⟩

/-- An open subset of a scheme is upward closed (`x ≤ y` means `y ⤳ x`, so `x ∈ U` implies
`y ∈ U`) and therefore order-connected in the specialization order. -/
private lemma ordConnected_of_isOpen {U : Set X} (hU : IsOpen U) : U.OrdConnected :=
  IsUpperSet.ordConnected fun _ _ hxy hx ↦ hxy.mem_open hU hx

/-- A closed subset of a scheme is downward closed (`x ≤ y` means `y ⤳ x`, so `y ∈ Z` implies
`x ∈ Z`) and therefore order-connected in the specialization order. -/
private lemma ordConnected_of_isClosed {Z : Set X} (hZ : IsClosed Z) : Z.OrdConnected :=
  IsLowerSet.ordConnected fun _ _ hxy hy ↦ hxy.mem_closed hZ hy

/-- A locally closed subset of a scheme is the intersection of an open (upward closed) set and a
closed (downward closed) set, hence is order-connected in the specialization order. -/
private lemma ordConnected_of_isLocallyClosed {S : Set X} (hS : IsLocallyClosed S) :
    S.OrdConnected := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := hS
  exact (ordConnected_of_isOpen hU).inter (ordConnected_of_isClosed hZ)

/-- Every preimmersion with locally closed range into a catenary scheme has catenary source. -/
theorem IsCatenary.of_isPreimmersion_of_isLocallyClosed_range {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsPreimmersion f] (hf : IsLocallyClosed (Set.range f)) [X.IsCatenary] :
    Y.IsCatenary := by
  let : PartialOrder Y := specializationOrder Y
  let e : Y ↪o X := OrderEmbedding.ofMapLEIff f fun {a b} ↦
    f.isEmbedding.isInducing.specializes_iff
  exact e.isCatenary (ordConnected_of_isLocallyClosed hf)

/-- Every immersion (locally closed immersion) into a catenary scheme has catenary source. -/
theorem IsCatenary.of_isImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsImmersion f] [X.IsCatenary] :
    Y.IsCatenary :=
  of_isPreimmersion_of_isLocallyClosed_range f f.isLocallyClosed_range

/-- Every open immersion into a catenary scheme has catenary source. -/
theorem IsCatenary.of_isOpenImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    [X.IsCatenary] : Y.IsCatenary :=
  of_isImmersion f

/-- Every closed immersion into a catenary scheme has catenary source. -/
theorem IsCatenary.of_isClosedImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    [X.IsCatenary] : Y.IsCatenary :=
  of_isImmersion f

namespace IsCatenary

/-- Every open subscheme of a catenary scheme is catenary. -/
instance opens [X.IsCatenary] (U : X.Opens) : (U : Scheme).IsCatenary :=
  .of_isOpenImmersion U.ι

/-- Every member of an open cover of a catenary scheme is catenary. -/
instance openCover [X.IsCatenary] (𝒰 : X.OpenCover) (i : 𝒰.I₀) :
    (𝒰.X i).IsCatenary :=
  .of_isOpenImmersion (𝒰.f i)

end IsCatenary

/-- A scheme is catenary if and only if all members of a given open cover are catenary. -/
theorem isCatenary_iff_openCover (𝒰 : X.OpenCover) :
    X.IsCatenary ↔ ∀ i, (𝒰.X i).IsCatenary := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦
    TauCeti.Order.IsCatenary.of_forall_exists_ordConnected fun x y hxy ↦ ?_⟩
  let i := 𝒰.idx x
  obtain ⟨x₀, hx₀⟩ := 𝒰.covers x
  have hopen : IsOpen (Set.range (𝒰.f i)) := (𝒰.f i).isOpenEmbedding.isOpen_range
  have hx : x ∈ Set.range (𝒰.f i) := ⟨x₀, hx₀⟩
  have hy : y ∈ Set.range (𝒰.f i) := hxy.mem_open hopen hx
  let e : 𝒰.X i ≃o Set.range (𝒰.f i) :=
    { toEquiv := Equiv.ofInjective (𝒰.f i) (𝒰.f i).isOpenEmbedding.injective
      map_rel_iff' := (𝒰.f i).isOpenEmbedding.isInducing.specializes_iff }
  have := h i
  exact ⟨Set.range (𝒰.f i), ordConnected_of_isOpen hopen, hx, hy, e.symm.isCatenary⟩

/-- A scheme is catenary if and only if for every open cover (in the same universe), every member of
the cover is catenary. -/
theorem isCatenary_iff_forall_openCover :
    X.IsCatenary ↔ ∀ (𝒰 : Scheme.OpenCover.{u} X) (i : 𝒰.I₀), (𝒰.X i).IsCatenary :=
  ⟨fun _ _ _ ↦ inferInstance, fun h ↦ (isCatenary_iff_openCover X.affineCover).mpr (h _)⟩

/-- A scheme is catenary if and only if there exists an open cover whose members are catenary. -/
theorem isCatenary_iff_exists_openCover :
    X.IsCatenary ↔ ∃ 𝒰 : Scheme.OpenCover.{u} X, ∀ i : 𝒰.I₀, (𝒰.X i).IsCatenary :=
  ⟨fun _ ↦ ⟨X.affineCover, fun _ ↦ inferInstance⟩,
    fun ⟨𝒰, h𝒰⟩ ↦ (isCatenary_iff_openCover 𝒰).mpr h𝒰⟩

/-- A scheme `X` is catenary if and only if for every affine open subscheme `U ⊆ X`, the coordinate
ring `Γ(X, U)` is catenary. -/
theorem isCatenary_iff_forall_affineOpens :
    X.IsCatenary ↔ ∀ U : X.affineOpens, TauCeti.Excellence.IsCatenary Γ(X, U) := by
  refine ⟨fun _ U ↦ ?_, fun h ↦
    TauCeti.Order.IsCatenary.of_forall_exists_ordConnected fun x y hxy ↦ ?_⟩
  · have : (Spec Γ(X, U)).IsCatenary :=
      have := U.2.isOpenImmersion_fromSpec
      .of_isOpenImmersion U.2.fromSpec
    exact (isCatenary_Spec_iff Γ(X, U)).mp this
  · obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    have hy : y ∈ (U : Set X) := hxy.mem_open U.2 hx
    have : TauCeti.Excellence.IsCatenary Γ(X, U) := h ⟨U, hU⟩
    have : (U : Scheme).IsCatenary := .of_isOpenImmersion hU.isoSpec.hom
    let e : (U : Scheme) ≃o (U : Set X) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := U.ι.isOpenEmbedding.isInducing.specializes_iff }
    exact ⟨U, ordConnected_of_isOpen U.2, hx, hy, e.symm.isCatenary⟩

namespace IsCatenary

/-- Over any affine open subscheme `U` of a catenary scheme `X`, the ring of sections `Γ(X, U)` is
catenary. -/
instance component_catenary [X.IsCatenary] (U : X.affineOpens) :
    TauCeti.Excellence.IsCatenary Γ(X, U) :=
  isCatenary_iff_forall_affineOpens.mp inferInstance U

end IsCatenary

/-- At any point `x` of an affine open `U ⊆ X`, the stalk `𝒪_{X, x}` is catenary if and only if the
prime localization `Γ(X, U)_{p_x}` is catenary. -/
theorem isCatenary_stalk_iff_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    TauCeti.Excellence.IsCatenary (X.presheaf.stalk x) ↔
      TauCeti.Excellence.IsCatenary (Localization.AtPrime (hU.primeIdealOf x).asIdeal) := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime (hU.primeIdealOf x).asIdeal :=
    (IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime (hU.primeIdealOf x).asIdeal)).toRingEquiv
  exact ⟨fun _ ↦ e.isCatenary, fun _ ↦ e.symm.isCatenary⟩

/-- A scheme `X` is catenary if and only if for every point `x : X`, the local stalk `𝒪_{X, x}` is
a catenary ring. -/
theorem isCatenary_iff_forall_stalk :
    X.IsCatenary ↔ ∀ x : X, TauCeti.Excellence.IsCatenary (X.presheaf.stalk x) := by
  rw [isCatenary_iff_forall_affineOpens]
  refine ⟨fun h x ↦ ?_, fun h U ↦ TauCeti.Excellence.isCatenary_iff_forall_isPrime.mpr fun p _ ↦ ?_⟩
  · obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    have := h ⟨U, hU⟩
    exact (isCatenary_stalk_iff_of_isAffineOpen hU ⟨x, hx⟩).mpr inferInstance
  · let y : PrimeSpectrum Γ(X, U) := ⟨p, inferInstance⟩
    have hy : U.2.fromSpec y ∈ (U : X.Opens) := U.2.range_fromSpec.le ⟨y, rfl⟩
    have hp : U.2.primeIdealOf ⟨U.2.fromSpec y, hy⟩ = y :=
      (IsAffineOpen.isOpenImmersion_fromSpec U.2).base_open.injective
        (U.2.fromSpec_primeIdealOf ⟨_, hy⟩)
    have hstalk := (isCatenary_stalk_iff_of_isAffineOpen U.2 ⟨_, hy⟩).mp (h (U.2.fromSpec y))
    rwa [hp] at hstalk

namespace IsCatenary

/-- Every local stalk `𝒪_{X, x}` of a catenary scheme `X` is a catenary ring. -/
instance stalk [X.IsCatenary] (x : X) :
    TauCeti.Excellence.IsCatenary (X.presheaf.stalk x) :=
  isCatenary_iff_forall_stalk.mp inferInstance x

end IsCatenary

/-- A scheme `X` is catenary if and only if for all points `x, z : X` with `x ≤ z` (that is,
`z ⤳ x`), the specialization interval `Set.Icc x z` has finite Krull dimension and for all
`x ≤ y ≤ z` (`z ⤳ y` and `y ⤳ x`) one has
`Order.krullDim (Set.Icc x z) = Order.krullDim (Set.Icc x y) + Order.krullDim (Set.Icc y z)`. -/
theorem isCatenary_iff_krullDim_Icc_add :
    X.IsCatenary ↔ (∀ x z : X, x ≤ z → Order.krullDim (Set.Icc x z) ≠ ⊤) ∧
      ∀ x y z : X, x ≤ y → y ≤ z →
        Order.krullDim (Set.Icc x z) =
          Order.krullDim (Set.Icc x y) + Order.krullDim (Set.Icc y z) := by
  let : PartialOrder X := specializationOrder X
  exact TauCeti.Order.isCatenary_iff_krullDim_Icc_add

/-- On a catenary scheme `X`, every saturated specialization chain `s` between `s.head` and
`s.last` has length equal to the Krull dimension of the specialization interval
`Set.Icc s.head s.last`. -/
theorem IsCatenary.krullDim_Icc_eq_length [X.IsCatenary]
    (s : RelSeries {(x, y) : X × X | x ⋖ y}) :
    Order.krullDim (Set.Icc s.head s.last) = s.length := by
  let : PartialOrder X := specializationOrder X
  exact TauCeti.Order.IsCatenary.krullDim_Icc_eq_length s

/-- Every scheme of Krull dimension at most `1` is catenary. -/
theorem IsCatenary.of_topologicalKrullDim_le_one (hX : topologicalKrullDim X ≤ 1) :
    X.IsCatenary := by
  have : Order.KrullDimLE 1 X := by
    rw [Order.krullDimLE_iff, Order.krullDim_eq_iSup_coheight,
      ← TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact hX
  infer_instance

end Catenary

/-! ### Universally catenary schemes -/

/-- A scheme `X` is *universally catenary* if `X` is locally Noetherian and for every affine open
subscheme `U ⊆ X`, the coordinate ring `Γ(X, U)` is a universally catenary ring. -/
class IsUniversallyCatenary (X : Scheme.{u}) : Prop extends IsLocallyNoetherian X where
  /-- For every affine open subscheme `U ⊆ X`, the coordinate ring `Γ(X, U)` is universally
  catenary. -/
  isUniversallyCatenary_sections :
    ∀ U : X.affineOpens, TauCeti.Excellence.IsUniversallyCatenary Γ(X, U)

attribute [instance] IsUniversallyCatenary.isUniversallyCatenary_sections

section UniversallyCatenary

variable {X : Scheme.{u}}

/-- A scheme `X` is universally catenary if and only if for every affine open subscheme `U ⊆ X`,
the coordinate ring `Γ(X, U)` is universally catenary. -/
theorem isUniversallyCatenary_iff_forall_affineOpens :
    X.IsUniversallyCatenary ↔
      ∀ U : X.affineOpens, TauCeti.Excellence.IsUniversallyCatenary Γ(X, U) :=
  ⟨fun h ↦ h.isUniversallyCatenary_sections, fun h ↦
    have : IsLocallyNoetherian X := ⟨fun U ↦ (h U).isNoetherianRing⟩
    ⟨h⟩⟩

namespace IsUniversallyCatenary

/-- Every universally catenary scheme is catenary. -/
instance toIsCatenary [X.IsUniversallyCatenary] : X.IsCatenary :=
  isCatenary_iff_forall_affineOpens.mpr fun _ ↦ inferInstance

end IsUniversallyCatenary

/-- At any point `x` of an affine open `U ⊆ X`, the stalk `𝒪_{X, x}` is universally catenary if
and only if the prime localization `Γ(X, U)_{p_x}` is universally catenary. -/
theorem isUniversallyCatenary_stalk_iff_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) :
    TauCeti.Excellence.IsUniversallyCatenary (X.presheaf.stalk x) ↔
      TauCeti.Excellence.IsUniversallyCatenary
        (Localization.AtPrime (hU.primeIdealOf x).asIdeal) := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime (hU.primeIdealOf x).asIdeal :=
    (IsLocalization.algEquiv (hU.primeIdealOf x).asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime (hU.primeIdealOf x).asIdeal)).toRingEquiv
  exact ⟨fun _ ↦ e.isUniversallyCatenary, fun _ ↦ e.symm.isUniversallyCatenary⟩

/-- A scheme `X` is universally catenary if and only if `X` is locally Noetherian and for every
point `x : X`, the local stalk `𝒪_{X, x}` is a universally catenary ring. -/
theorem isUniversallyCatenary_iff_forall_stalk :
    X.IsUniversallyCatenary ↔ IsLocallyNoetherian X ∧
      ∀ x : X, TauCeti.Excellence.IsUniversallyCatenary (X.presheaf.stalk x) := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun x ↦ ?_⟩, fun ⟨hNoeth, hStalk⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    have : TauCeti.Excellence.IsUniversallyCatenary Γ(X, U) :=
      IsUniversallyCatenary.isUniversallyCatenary_sections ⟨U, hU⟩
    exact (isUniversallyCatenary_stalk_iff_of_isAffineOpen hU ⟨x, hx⟩).mpr inferInstance
  · refine ⟨fun U ↦ ?_⟩
    have : IsNoetherianRing Γ(X, U) := hNoeth.component_noetherian U
    refine TauCeti.Excellence.isUniversallyCatenary_iff_forall_isPrime.mpr fun p _ ↦ ?_
    let y : PrimeSpectrum Γ(X, U) := ⟨p, inferInstance⟩
    have hy : U.2.fromSpec y ∈ (U : X.Opens) := U.2.range_fromSpec.le ⟨y, rfl⟩
    have hp : U.2.primeIdealOf ⟨U.2.fromSpec y, hy⟩ = y :=
      (IsAffineOpen.isOpenImmersion_fromSpec U.2).base_open.injective
        (U.2.fromSpec_primeIdealOf ⟨_, hy⟩)
    have hstalk := (isUniversallyCatenary_stalk_iff_of_isAffineOpen U.2 ⟨_, hy⟩).mp
      (hStalk (U.2.fromSpec y))
    rwa [hp] at hstalk

namespace IsUniversallyCatenary

/-- Every local stalk `𝒪_{X, x}` of a universally catenary scheme `X` is universally catenary. -/
instance stalk [X.IsUniversallyCatenary] (x : X) :
    TauCeti.Excellence.IsUniversallyCatenary (X.presheaf.stalk x) :=
  (isUniversallyCatenary_iff_forall_stalk.mp inferInstance).2 x

end IsUniversallyCatenary

/-- For any commutative ring `R`, `Spec R` is universally catenary if and only if `R` is a
universally catenary ring. -/
@[simp]
theorem isUniversallyCatenary_Spec_iff (R : CommRingCat.{u}) :
    (Spec R).IsUniversallyCatenary ↔ TauCeti.Excellence.IsUniversallyCatenary R := by
  rw [isUniversallyCatenary_iff_forall_stalk, isLocallyNoetherian_Spec]
  have key (x : Spec R) [x.asIdeal.IsPrime] :
      TauCeti.Excellence.IsUniversallyCatenary ((Spec R).presheaf.stalk x) ↔
        TauCeti.Excellence.IsUniversallyCatenary (Localization.AtPrime x.asIdeal) := by
    let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    let e : (Spec R).presheaf.stalk x ≃+* Localization.AtPrime x.asIdeal :=
      (IsLocalization.algEquiv x.asIdeal.primeCompl ((Spec R).presheaf.stalk x)
        (Localization.AtPrime x.asIdeal)).toRingEquiv
    exact ⟨fun _ ↦ e.isUniversallyCatenary, fun _ ↦ e.symm.isUniversallyCatenary⟩
  refine ⟨fun ⟨hNoeth, h⟩ ↦ ?_, fun h ↦ ⟨h.isNoetherianRing, fun x ↦ ?_⟩⟩
  · exact (@TauCeti.Excellence.isUniversallyCatenary_iff_forall_isPrime R _ hNoeth).mpr
      fun p hp ↦ (key ⟨p, hp⟩).mp (h ⟨p, hp⟩)
  · have := x.isPrime
    exact (key x).mpr inferInstance

/-- The affine scheme `Spec R` of a universally catenary ring `R` is universally catenary. -/
instance isUniversallyCatenary_Spec (R : CommRingCat.{u})
    [TauCeti.Excellence.IsUniversallyCatenary R] : (Spec R).IsUniversallyCatenary :=
  (isUniversallyCatenary_Spec_iff R).mpr inferInstance

/-- Every morphism locally of finite type into a universally catenary scheme has universally
catenary source: the target is locally Noetherian so the source is locally Noetherian, and each
stalk of the source is essentially of finite type over the corresponding stalk of the target. -/
theorem IsUniversallyCatenary.of_locallyOfFiniteType {Y : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] [X.IsUniversallyCatenary] : Y.IsUniversallyCatenary := by
  refine isUniversallyCatenary_iff_forall_stalk.mpr ⟨LocallyOfFiniteType.isLocallyNoetherian f,
    fun y ↦ ?_⟩
  let : Algebra (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) := (f.stalkMap y).hom.toAlgebra
  have : Algebra.EssFiniteType (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    LocallyOfFiniteType.stalkMap f y
  exact TauCeti.Excellence.IsUniversallyCatenary.of_essFiniteType (R := X.presheaf.stalk (f y))

/-- Every scheme locally of finite type over a universally catenary scheme is catenary. -/
theorem IsCatenary.of_locallyOfFiniteType {Y : Scheme.{u}} (f : Y ⟶ X) [LocallyOfFiniteType f]
    [X.IsUniversallyCatenary] : Y.IsCatenary :=
  have := IsUniversallyCatenary.of_locallyOfFiniteType f
  inferInstance

/-- Every open immersion into a universally catenary scheme has universally catenary source. -/
theorem IsUniversallyCatenary.of_isOpenImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    [X.IsUniversallyCatenary] : Y.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

/-- Every immersion into a universally catenary scheme has universally catenary source. -/
theorem IsUniversallyCatenary.of_isImmersion {Y : Scheme.{u}} (f : Y ⟶ X) [IsImmersion f]
    [X.IsUniversallyCatenary] : Y.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

/-- Every closed immersion into a universally catenary scheme has universally catenary source. -/
theorem IsUniversallyCatenary.of_isClosedImmersion {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsClosedImmersion f] [X.IsUniversallyCatenary] : Y.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

namespace IsUniversallyCatenary

/-- Every open subscheme of a universally catenary scheme is universally catenary. -/
instance opens [X.IsUniversallyCatenary] (U : X.Opens) :
    (U : Scheme).IsUniversallyCatenary :=
  .of_isOpenImmersion U.ι

/-- Every member of an open cover of a universally catenary scheme is universally catenary. -/
instance openCover [X.IsUniversallyCatenary] (𝒰 : X.OpenCover)
    (i : 𝒰.I₀) : (𝒰.X i).IsUniversallyCatenary :=
  .of_isOpenImmersion (𝒰.f i)

end IsUniversallyCatenary

/-- A scheme is universally catenary if and only if all members of a given open cover are
universally catenary. -/
theorem isUniversallyCatenary_iff_openCover (𝒰 : X.OpenCover) :
    X.IsUniversallyCatenary ↔ ∀ i, (𝒰.X i).IsUniversallyCatenary := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ isUniversallyCatenary_iff_forall_stalk.mpr ⟨?_, ?_⟩⟩
  · exact (isLocallyNoetherian_iff_openCover 𝒰).mpr fun i ↦ (h i).toIsLocallyNoetherian
  · intro x
    obtain ⟨y, hy⟩ := 𝒰.covers x
    have := (h (𝒰.idx x)).stalk y
    let e := (asIso ((𝒰.f (𝒰.idx x)).stalkMap y)).commRingCatIsoToRingEquiv
    exact hy ▸ e.symm.isUniversallyCatenary

/-- A scheme is universally catenary if and only if there exists an open cover whose members are
universally catenary. -/
theorem isUniversallyCatenary_iff_exists_openCover :
    X.IsUniversallyCatenary ↔
      ∃ 𝒰 : Scheme.OpenCover.{u} X, ∀ i : 𝒰.I₀, (𝒰.X i).IsUniversallyCatenary :=
  ⟨fun _ ↦ ⟨X.affineCover, fun _ ↦ inferInstance⟩,
    fun ⟨𝒰, h𝒰⟩ ↦ (isUniversallyCatenary_iff_openCover 𝒰).mpr h𝒰⟩

/-- A scheme `X` is universally catenary if and only if `X` is locally Noetherian and every scheme
`Y` (in the same universe) locally of finite type over `X` is catenary. -/
theorem isUniversallyCatenary_iff_forall_locallyOfFiniteType_isCatenary :
    X.IsUniversallyCatenary ↔ IsLocallyNoetherian X ∧
      ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X) [LocallyOfFiniteType f], Y.IsCatenary := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ f _ ↦ .of_locallyOfFiniteType f⟩,
    fun ⟨hNoeth, hf⟩ ↦ ⟨fun U ↦ ?_⟩⟩
  have : IsNoetherianRing Γ(X, U) := hNoeth.component_noetherian U
  refine TauCeti.Excellence.isUniversallyCatenary_iff_mvPolynomial.mpr ⟨inferInstance, fun n ↦ ?_⟩
  let B : CommRingCat.{u} := .of (MvPolynomial (Fin n) Γ(X, U))
  let φ : Γ(X, U) ⟶ B := CommRingCat.ofHom (algebraMap Γ(X, U) (MvPolynomial (Fin n) Γ(X, U)))
  have hφ : RingHom.FiniteType φ.hom := RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (Spec.map φ) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mpr hφ
  have := U.2.isOpenImmersion_fromSpec
  exact (isCatenary_Spec_iff B).mp (hf (Spec.map φ ≫ U.2.fromSpec))

namespace IsUniversallyCatenary

/-- If `f : Y ⟶ X` is locally of finite type and `Z` is universally catenary, then the fiber
product `Y ×_X Z` is universally catenary. -/
instance pullback_left {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [LocallyOfFiniteType f] [Z.IsUniversallyCatenary] :
    (Limits.pullback f g).IsUniversallyCatenary :=
  .of_locallyOfFiniteType (Limits.pullback.snd f g)

/-- If `Y` is universally catenary and `g : Z ⟶ X` is locally of finite type, then the fiber
product `Y ×_X Z` is universally catenary. -/
instance pullback_right {Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [Y.IsUniversallyCatenary] [LocallyOfFiniteType g] :
    (Limits.pullback f g).IsUniversallyCatenary :=
  .of_locallyOfFiniteType (Limits.pullback.fst f g)

end IsUniversallyCatenary

/-! ### Cohen–Macaulay, regular, curve, and standard base schemes -/

namespace IsCohenMacaulay

/-- Every Cohen–Macaulay scheme is universally catenary: the coordinate ring of every affine open
is a Noetherian ring all of whose prime localizations are Cohen–Macaulay, hence universally
catenary. -/
instance isUniversallyCatenary [X.IsCohenMacaulay] : X.IsUniversallyCatenary where
  isUniversallyCatenary_sections U := by
    have hU := U.2.isCohenMacaulay
    rw [TauCeti.Ring.isCohenMacaulay_iff] at hU
    obtain ⟨_, hloc⟩ := hU
    exact TauCeti.Excellence.isUniversallyCatenary_of_forall_isCohenMacaulay hloc

end IsCohenMacaulay

namespace IsRegular

/-- Every regular scheme is universally catenary. -/
instance isUniversallyCatenary [TauCeti.AlgebraicGeometry.IsRegular X] :
    X.IsUniversallyCatenary :=
  inferInstance

end IsRegular

/-- Every locally Noetherian integral scheme of Krull dimension at most `1` is Cohen–Macaulay: each
stalk is a Noetherian local domain of Krull dimension at most `1`. -/
theorem IsCohenMacaulay.of_isIntegral_of_topologicalKrullDim_le_one [IsLocallyNoetherian X]
    [IsIntegral X] (hX : topologicalKrullDim X ≤ 1) : X.IsCohenMacaulay := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  have : IsNoetherianRing (X.presheaf.stalk x) :=
    IsLocalization.isNoetherianRing p.primeCompl (X.presheaf.stalk x) inferInstance
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv
  have : IsDomain (X.presheaf.stalk x) := e.toMulEquiv.isDomain (Localization.AtPrime p)
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight]
    exact (TauCeti.coheight_le_topologicalKrullDim x).trans hX
  exact Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one

/-- Every locally Noetherian integral scheme of Krull dimension at most `1` is universally
catenary. -/
theorem IsUniversallyCatenary.of_isIntegral_of_topologicalKrullDim_le_one [IsLocallyNoetherian X]
    [IsIntegral X] (hX : topologicalKrullDim X ≤ 1) : X.IsUniversallyCatenary :=
  have := IsCohenMacaulay.of_isIntegral_of_topologicalKrullDim_le_one hX
  inferInstance

/-- Every scheme locally of finite type over the spectrum of a Dedekind domain is universally
catenary. -/
theorem IsUniversallyCatenary.of_locallyOfFiniteType_Spec_of_isDedekindDomain {R : Type u}
    [CommRing R] [IsDedekindDomain R] (f : X ⟶ Spec (.of R)) [LocallyOfFiniteType f] :
    X.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

/-- Every scheme locally of finite type over the spectrum of a field is universally catenary. -/
theorem IsUniversallyCatenary.of_locallyOfFiniteType_Spec_field {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : X.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

/-- Every scheme locally of finite type over `Spec ℤ` is universally catenary. -/
theorem IsUniversallyCatenary.of_locallyOfFiniteType_Spec_int {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of ℤ)) [LocallyOfFiniteType f] : Y.IsUniversallyCatenary :=
  .of_locallyOfFiniteType f

end UniversallyCatenary

/-! ### Nontrivial separation witnesses -/

section Witnesses

/-- In `MvPolynomial ℕ K` over a domain `K`, the homomorphism setting the first `k` variables
`X₀, …, X_{k-1}` to `0` and fixing `X_i` for `i ≥ k`. -/
private noncomputable def killInitVars (K : Type u) [CommRing K] (k : ℕ) :
    MvPolynomial ℕ K →+* MvPolynomial ℕ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i ↦ if i < k then 0 else MvPolynomial.X i

/-- Over an integral domain `K`, the polynomial ring `MvPolynomial ℕ K` in countably infinitely
many variables has unbounded strict prime chains `(0) ⊊ (X₀) ⊊ ⋯ ⊊ (X₀, …, X_{n-1}) ⊊ (X₀, X₁, …)`
and is therefore not catenary. -/
private lemma not_isCatenary_mvPolynomial_nat (K : Type u) [CommRing K] [IsDomain K] :
    ¬ TauCeti.Excellence.IsCatenary (MvPolynomial ℕ K) := by
  intro hcat
  let p (k : ℕ) : PrimeSpectrum (MvPolynomial ℕ K) :=
    ⟨RingHom.ker (killInitVars K k), RingHom.ker_isPrime _⟩
  let m : PrimeSpectrum (MvPolynomial ℕ K) :=
    ⟨RingHom.ker MvPolynomial.constantCoeff, RingHom.ker_isPrime _⟩
  have hcomp_step (k : ℕ) : (killInitVars K (k + 1)).comp (killInitVars K k) =
      killInitVars K (k + 1) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [killInitVars]) fun i ↦ ?_
    simp only [RingHom.comp_apply, killInitVars, MvPolynomial.eval₂Hom_X']
    by_cases hik : i < k
    · simp [hik, Nat.le_of_lt hik]
    · simp [hik]
  have hcomp_top (k : ℕ) : MvPolynomial.constantCoeff.comp (killInitVars K k) =
      (MvPolynomial.constantCoeff : MvPolynomial ℕ K →+* K) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [killInitVars]) fun i ↦ ?_
    by_cases hik : i < k <;> simp [killInitVars, hik]
  have hp_lt (k : ℕ) : p k < p (k + 1) := by
    refine lt_of_le_not_ge (fun f hf ↦ ?_) (fun hle ↦ ?_)
    · change killInitVars K (k + 1) f = 0
      rw [← hcomp_step k, RingHom.comp_apply, show killInitVars K k f = 0 from hf, map_zero]
    · have hmem : (MvPolynomial.X k : MvPolynomial ℕ K) ∈ (p (k + 1)).asIdeal := by
        change killInitVars K (k + 1) (MvPolynomial.X k) = 0
        simp [killInitVars]
      have hnot : (MvPolynomial.X k : MvPolynomial ℕ K) ∉ (p k).asIdeal := by
        change killInitVars K k (MvPolynomial.X k) ≠ 0
        simp [killInitVars, MvPolynomial.X_ne_zero]
      exact hnot (hle hmem)
  have hp_lt_m (k : ℕ) : p k < m := by
    refine lt_of_le_not_ge (fun f hf ↦ ?_) (fun hle ↦ ?_)
    · change MvPolynomial.constantCoeff f = 0
      rw [← hcomp_top k, RingHom.comp_apply, show killInitVars K k f = 0 from hf, map_zero]
    · have hmem : (MvPolynomial.X k : MvPolynomial ℕ K) ∈ m.asIdeal := by
        change MvPolynomial.constantCoeff (MvPolynomial.X k) = 0
        simp
      have hnot : (MvPolynomial.X k : MvPolynomial ℕ K) ∉ (p k).asIdeal := by
        change killInitVars K k (MvPolynomial.X k) ≠ 0
        simp [killInitVars, MvPolynomial.X_ne_zero]
      exact hnot (hle hmem)
  obtain ⟨N, hN⟩ := hcat.exists_length_le (p 0) m
  let s₀ : LTSeries (PrimeSpectrum (MvPolynomial ℕ K)) :=
    ⟨N, fun i ↦ p i.1, fun i ↦ hp_lt i.1⟩
  let s : LTSeries (PrimeSpectrum (MvPolynomial ℕ K)) :=
    s₀.snoc m (by simpa [s₀, RelSeries.last] using hp_lt_m N)
  have hshead : s.head = p 0 := by
    rw [RelSeries.head_snoc]
    rfl
  have hlen := hN s hshead (by simp [s])
  simp [s, s₀] at hlen

/-- Over an integral domain `K`, `Spec (MvPolynomial ℕ K)` has at least two distinct points (for
instance `(0)` and `(X₀, X₁, …)`). -/
scoped instance instNontrivialSpecMvPolynomialNat {K : Type u} [CommRing K] [IsDomain K] :
    Nontrivial (Spec (.of (MvPolynomial ℕ K))) := by
  let p₀ : PrimeSpectrum (MvPolynomial ℕ K) :=
    ⟨RingHom.ker (RingHom.id _), RingHom.ker_isPrime _⟩
  let m : PrimeSpectrum (MvPolynomial ℕ K) :=
    ⟨RingHom.ker MvPolynomial.constantCoeff, RingHom.ker_isPrime _⟩
  refine ⟨⟨p₀, m, fun h ↦ ?_⟩⟩
  have hmem : (MvPolynomial.X 0 : MvPolynomial ℕ K) ∈ m.asIdeal := by
    change MvPolynomial.constantCoeff (MvPolynomial.X 0) = 0
    simp
  rw [← h] at hmem
  exact MvPolynomial.X_ne_zero 0 hmem

/-- `Spec ℚ[X₀, X₁, …]` is an integral scheme. -/
theorem isIntegral_Spec_mvPolynomial_nat_rat :
    IsIntegral (Spec (.of (MvPolynomial ℕ ℚ))) :=
  inferInstance

/-- Over any integral domain `K`, `Spec K[X₀, X₁, …]` is not catenary. -/
theorem not_isCatenary_Spec_mvPolynomial_nat {K : Type u} [CommRing K] [IsDomain K] :
    ¬ (Spec (.of (MvPolynomial ℕ K))).IsCatenary := by
  rw [isCatenary_Spec_iff]
  exact not_isCatenary_mvPolynomial_nat K

/-- `Spec ℚ[X₀, X₁, …]` is not catenary. -/
theorem not_isCatenary_Spec_mvPolynomial_nat_rat :
    ¬ (Spec (.of (MvPolynomial ℕ ℚ))).IsCatenary :=
  not_isCatenary_Spec_mvPolynomial_nat

/-- Over any integral domain `K`, `Spec K[X₀, X₁, …]` is not universally catenary. -/
theorem not_isUniversallyCatenary_Spec_mvPolynomial_nat {K : Type u} [CommRing K] [IsDomain K] :
    ¬ (Spec (.of (MvPolynomial ℕ K))).IsUniversallyCatenary :=
  fun h ↦ not_isCatenary_Spec_mvPolynomial_nat (K := K) (have := h; inferInstance)

/-- `Spec ℚ[X₀, X₁, …]` is not universally catenary. -/
theorem not_isUniversallyCatenary_Spec_mvPolynomial_nat_rat :
    ¬ (Spec (.of (MvPolynomial ℕ ℚ))).IsUniversallyCatenary :=
  not_isUniversallyCatenary_Spec_mvPolynomial_nat

/-- `Spec ℤ` has distinct prime ideals (such as `(0)` and a maximal ideal containing `2`) and is
therefore a nontrivial scheme. -/
scoped instance instNontrivialSpecInt : Nontrivial (Spec (.of ℤ)) := by
  have htop : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨u, hu⟩ := h
    have h1 := u.val_inv
    have h2 : (u : ℤ) = 2 := hu
    rw [h2] at h1
    omega
  obtain ⟨m, hm, h2m⟩ := (Ideal.span {(2 : ℤ)}).exists_le_maximal htop
  let p₀ : PrimeSpectrum ℤ := ⟨RingHom.ker (RingHom.id ℤ), RingHom.ker_isPrime _⟩
  let pm : PrimeSpectrum ℤ := ⟨m, hm.isPrime⟩
  refine ⟨⟨p₀, pm, fun h ↦ ?_⟩⟩
  have hmem : (2 : ℤ) ∈ pm.asIdeal := h2m (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  rw [← h] at hmem
  exact (by decide : (2 : ℤ) ≠ 0) hmem

/-- `Spec ℤ` is universally catenary. -/
theorem isUniversallyCatenary_Spec_int : (Spec (.of ℤ)).IsUniversallyCatenary :=
  inferInstance

/-- `Spec ℤ` is catenary. -/
theorem isCatenary_Spec_int : (Spec (.of ℤ)).IsCatenary :=
  inferInstance

/-- There exists a nontrivial integral affine scheme (`Spec ℚ[X₀, X₁, …]`) that is neither catenary
nor universally catenary. -/
theorem exists_nontrivial_isIntegral_not_isCatenary :
    ∃ X : Scheme.{0}, Nontrivial X ∧ IsIntegral X ∧ ¬ X.IsCatenary ∧
      ¬ X.IsUniversallyCatenary :=
  ⟨Spec (.of (MvPolynomial ℕ ℚ)), inferInstance, inferInstance,
    not_isCatenary_Spec_mvPolynomial_nat_rat,
    not_isUniversallyCatenary_Spec_mvPolynomial_nat_rat⟩

/-- There exists a nontrivial affine scheme (`Spec ℤ`) that is both catenary and universally
catenary. -/
theorem exists_nontrivial_isUniversallyCatenary :
    ∃ X : Scheme.{0}, Nontrivial X ∧ X.IsCatenary ∧ X.IsUniversallyCatenary :=
  ⟨Spec (.of ℤ), inferInstance, inferInstance, inferInstance⟩

end Witnesses

end AlgebraicGeometry.Scheme
