module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Derived.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Categorical
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Classification
public import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Scheme
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.UpperTriangular.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Isomorphism

/-!
# Complete Subgroup Lattices, Normal Coinvariant Quotients, Center, and Derived Subgroup

For a Hopf algebra `H` over a commutative ring `R`, `TauCeti.HopfIdeal R H` is bounded above by
`augmentation R H` and admits arbitrary suprema on underlying ideals, forming a complete lattice.
For `G : TauCeti.AffineGroupSchemeCat (CommRingCat.of R)` with intrinsic coordinate Hopf algebra
`O(G) = coordinateHopfAlgebra R G`, transporting `CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup`
yields `(HopfIdeal R O(G))ᵒᵈ ≃o ClosedSubgroupScheme G.obj` and a scoped `CompleteLattice` whose
`⊤`, `⊥`, and `⊓` agree on `Subobject G.obj`, together with point and categorical characterizations
of `IsNormalClosedSubgroup`.

Over a field `k`, for geometrically reduced `G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)`
and normal `I : HopfIdeal k O(G)`, the coinvariants subalgebra defines the smooth finite-type
quotient `coinvariantsQuotientObj G hI` and faithfully flat (`Flat` and `Surjective`) projection
`coinvariantsQuotientπ G hI : G ⟶ coinvariantsQuotientObj G hI` in the coordinate short exact
sequence `1 → N → G → G/N → 1`, which is a central isogeny when `I` is central and finite. Finally,
`derivedClosedSubgroup` and `centerClosedSubgroup` characterize universal commutators and universal
central points, with `Z(G)` the largest central closed subgroup scheme, `[G, G] = ⊥ ↔ IsCommMonObj`,
and `Z(G) = ⊤ ↔ IsCommMonObj ↔ [G, G] = ⊥` (witnessed on `𝔾_{m, ℚ}` and `SL_{2, ℚ}`).

## Main declarations

* `TauCeti.HopfIdeal.instTop`, `instOrderTop`, `instCompleteLattice`: complete Hopf-ideal lattice.
* `TauCeti.AffineGroupSchemeCat.coordinateHopfAlgebra`, `hopfIdealOrderIsoClosedSubgroup`,
  `instCompleteLatticeClosedSubgroup`, `IsNormalClosedSubgroup`, `IsCentralClosedSubgroup`:
  subgroup lattice, subobject compatibility, normality, and centrality.
* `TauCeti.AffineGroupSchemeCat.coinvariantsQuotientObj`, `smooth_coinvariantsQuotientObj`,
  `coinvariantsQuotientπ`, `isShortExact_coinvariants_coordinate`,
  `isCentralIsogeny_coinvariantsQuotientπ`: smooth normal quotients and central isogenies.
* `TauCeti.AffineGroupSchemeCat.derivedClosedSubgroup`, `centerClosedSubgroup`,
  `le_centerClosedSubgroup_iff`, `mem_centerClosedSubgroupPoints_iff`,
  `derivedClosedSubgroup_eq_bot_iff`, `centerClosedSubgroup_eq_top_iff`: `[G, G]`, `Z(G)`,
  universal centrality, commutativity equivalences, and `ℚ`-witnesses.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite ZeroObject WithConv
open scoped CategoryTheory.MonObj commutatorElement LaurentPolynomial

namespace TauCeti.HopfIdeal

/-! ### Complete lattice on Hopf ideals -/

section CompleteLattice

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [Ring H] [HopfAlgebra R H]

/-- The top Hopf ideal `⊤` of a Hopf algebra `H` is its augmentation ideal `ker ε`. -/
noncomputable instance instTop : Top (HopfIdeal R H) where
  top := augmentation R H

/-- Explicit formula `⊤ = augmentation R H` in `HopfIdeal R H`. -/
theorem top_def : (⊤ : HopfIdeal R H) = augmentation R H := rfl

/-- The underlying two-sided ideal of `⊤ : HopfIdeal R H` is the kernel of the counit. -/
@[simp, grind =]
theorem top_toIdeal : (⊤ : HopfIdeal R H).toIdeal = RingHom.ker (Bialgebra.counitAlgHom R H) :=
  augmentation_toIdeal R H

/-- Membership in `⊤ : HopfIdeal R H` is vanishing of the counit. -/
@[simp, grind =]
theorem mem_top {x : H} : x ∈ (⊤ : HopfIdeal R H) ↔ Coalgebra.counit (R := R) x = 0 :=
  mem_augmentation R H

/-- Every Hopf ideal is contained in `⊤ = augmentation R H`. -/
noncomputable instance instOrderTop : OrderTop (HopfIdeal R H) where
  top := ⊤
  le_top := le_augmentation R H

/-- Complete lattice structure on `HopfIdeal R H`: `⊔`, `sSup`, and `⊥` are computed on underlying
ideals, `⊤` is `augmentation R H`, and `⊓` and `sInf` are the largest Hopf ideals below both
operands or below a family. -/
noncomputable instance instCompleteLattice : CompleteLattice (HopfIdeal R H) where
  __ := instSemilatticeSup
  __ := instCompleteSemilatticeSup
  __ := instOrderTop
  __ := (inferInstance : OrderBot (HopfIdeal R H))
  __ := completeLatticeOfCompleteSemilatticeSup (HopfIdeal R H)

/-- Binary infimum `I ⊓ J` in `HopfIdeal R H` as the supremum of common Hopf-ideal lower bounds. -/
theorem inf_eq_sSup (I J : HopfIdeal R H) :
    I ⊓ J = sSup {K : HopfIdeal R H | K ≤ I ∧ K ≤ J} := rfl

/-- Arbitrary infimum `sInf S` in `HopfIdeal R H` as the supremum of `lowerBounds S`. -/
theorem sInf_eq_sSup_lowerBounds (S : Set (HopfIdeal R H)) :
    sInf S = sSup (lowerBounds S) := rfl

/-- Universal property of binary infimum `I ⊓ J` in `HopfIdeal R H`. -/
theorem le_inf_iff (K I J : HopfIdeal R H) : K ≤ I ⊓ J ↔ K ≤ I ∧ K ≤ J := _root_.le_inf_iff

/-- Universal property of arbitrary infimum `sInf S` in `HopfIdeal R H`. -/
theorem le_sInf_iff {S : Set (HopfIdeal R H)} (K : HopfIdeal R H) :
    K ≤ sInf S ↔ ∀ I ∈ S, K ≤ I := _root_.le_sInf_iff

end CompleteLattice

end TauCeti.HopfIdeal

namespace TauCeti.AffineGroupSchemeCat

universe u

/-! ### Intrinsic coordinate Hopf algebra and closed subgroup lattice -/

/-- The intrinsic coordinate commutative `R`-Hopf algebra `O(G)` of an affine group scheme
`G : AffineGroupSchemeCat (CommRingCat.of R)`. -/
noncomputable def coordinateHopfAlgebra (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : _root_.CommHopfAlgCat.{u} R :=
  ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop

/-- Definitional unfolding of `coordinateHopfAlgebra R G`. -/
theorem coordinateHopfAlgebra_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    coordinateHopfAlgebra R G =
      ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).inverse.obj G).unop := by
  unfold coordinateHopfAlgebra; rfl

/-- Canonical group-scheme isomorphism
`(hopfSpec R).obj (op (coordinateHopfAlgebra R G)) ≅ G.obj`. -/
noncomputable def hopfSpecCoordinateIso (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    (hopfSpec (CommRingCat.of R)).obj (op (coordinateHopfAlgebra R G)) ≅ G.obj :=
  eqToIso (by rw [coordinateHopfAlgebra_def, op_unop]) ≪≫ hopfSpecCoordinateHopfAlgebraIso R G

/-- Canonical order isomorphism from `(HopfIdeal R (coordinateHopfAlgebra R G))ᵒᵈ` onto
`ClosedSubgroupScheme G.obj`. -/
noncomputable def hopfIdealOrderIsoClosedSubgroup (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    (HopfIdeal R (coordinateHopfAlgebra R G))ᵒᵈ ≃o ClosedSubgroupScheme G.obj :=
  (CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup (coordinateHopfAlgebra R G)).trans
    (ClosedSubgroupScheme.mapIso (hopfSpecCoordinateIso R G))

/-- Forward evaluation of `hopfIdealOrderIsoClosedSubgroup` via `quotientClosedSubgroup`. -/
@[simp, grind =]
theorem hopfIdealOrderIsoClosedSubgroup_apply (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R))
    (I : (HopfIdeal R (coordinateHopfAlgebra R G))ᵒᵈ) :
    hopfIdealOrderIsoClosedSubgroup R G I =
      ClosedSubgroupScheme.mapIso (hopfSpecCoordinateIso R G)
        (CommHopfAlgCat.quotientClosedSubgroup (coordinateHopfAlgebra R G)
          (OrderDual.ofDual I)) := by
  unfold hopfIdealOrderIsoClosedSubgroup
  exact congrArg _ (CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_apply _ I)

/-- Inverse evaluation of `hopfIdealOrderIsoClosedSubgroup` on a closed subgroup scheme `P`. -/
@[simp, grind =]
theorem hopfIdealOrderIsoClosedSubgroup_symm_apply (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    (hopfIdealOrderIsoClosedSubgroup R G).symm P =
      (CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup (coordinateHopfAlgebra R G)).symm
        ((ClosedSubgroupScheme.mapIso (hopfSpecCoordinateIso R G)).symm P) := by
  unfold hopfIdealOrderIsoClosedSubgroup; rfl

/-- Abbreviation for the type of closed subgroup schemes of an affine group scheme `G`. -/
abbrev ClosedSubgroup (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    Type (u + 1) := ClosedSubgroupScheme G.obj

/-- Scoped complete lattice on `ClosedSubgroupScheme G.obj` extending its canonical `PartialOrder`
by transporting lattice operations along `hopfIdealOrderIsoClosedSubgroup R G`. -/
noncomputable scoped instance instCompleteLatticeClosedSubgroup
    {R : Type u} [CommRing R] {G : AffineGroupSchemeCat (CommRingCat.of R)} :
    CompleteLattice (ClosedSubgroupScheme G.obj) where
  __ := (inferInstance : PartialOrder (ClosedSubgroupScheme G.obj))
  top := hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual ⊥)
  bot := hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual ⊤)
  sup P₁ P₂ :=
    hopfIdealOrderIsoClosedSubgroup R G
      ((hopfIdealOrderIsoClosedSubgroup R G).symm P₁ ⊔
        (hopfIdealOrderIsoClosedSubgroup R G).symm P₂)
  inf P₁ P₂ :=
    hopfIdealOrderIsoClosedSubgroup R G
      ((hopfIdealOrderIsoClosedSubgroup R G).symm P₁ ⊓
        (hopfIdealOrderIsoClosedSubgroup R G).symm P₂)
  sSup s :=
    hopfIdealOrderIsoClosedSubgroup R G
      (sSup ((hopfIdealOrderIsoClosedSubgroup R G).symm '' s))
  sInf s :=
    hopfIdealOrderIsoClosedSubgroup R G
      (sInf ((hopfIdealOrderIsoClosedSubgroup R G).symm '' s))
  le_top P :=
    (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp
      (le_top : (hopfIdealOrderIsoClosedSubgroup R G).symm P ≤ OrderDual.toDual ⊥)
  bot_le P :=
    (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp
      (bot_le : OrderDual.toDual ⊤ ≤ (hopfIdealOrderIsoClosedSubgroup R G).symm P)
  le_sup_left _ _ := (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp le_sup_left
  le_sup_right _ _ := (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp le_sup_right
  sup_le _ _ _ h₁ h₂ :=
    (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp
      (sup_le ((hopfIdealOrderIsoClosedSubgroup R G).symm.monotone h₁)
        ((hopfIdealOrderIsoClosedSubgroup R G).symm.monotone h₂))
  inf_le_left _ _ := (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp inf_le_left
  inf_le_right _ _ := (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp inf_le_right
  le_inf _ _ _ h₂ h₃ :=
    (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp
      (le_inf ((hopfIdealOrderIsoClosedSubgroup R G).symm.monotone h₂)
        ((hopfIdealOrderIsoClosedSubgroup R G).symm.monotone h₃))
  isLUB_sSup _ :=
    ⟨fun _ hP ↦ (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp
        (le_sSup (Set.mem_image_of_mem _ hP)),
     fun _ hQ ↦ (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp
        (sSup_le fun _ ⟨_, hP, hEq⟩ ↦
          hEq ▸ (hopfIdealOrderIsoClosedSubgroup R G).symm.monotone (hQ hP))⟩
  isGLB_sInf _ :=
    ⟨fun _ hP ↦ (hopfIdealOrderIsoClosedSubgroup R G).le_symm_apply.mp
        (sInf_le (Set.mem_image_of_mem _ hP)),
     fun _ hQ ↦ (hopfIdealOrderIsoClosedSubgroup R G).symm_apply_le.mp
        (le_sInf fun _ ⟨_, hP, hEq⟩ ↦
          hEq ▸ (hopfIdealOrderIsoClosedSubgroup R G).symm.monotone (hQ hP))⟩

private theorem quotientClosedSubgroup_bot_coe {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    (CommHopfAlgCat.quotientClosedSubgroup H (⊥ : HopfIdeal R H)).1 = ⊤ := by
  have _ : IsIso (_root_.CommHopfAlgCat.mkQuotient H (⊥ : HopfIdeal R H)) := by
    rw [← _root_.CommHopfAlgCat.quotientBotIso_inv H]; infer_instance
  have _ : IsIso (CommHopfAlgCat.quotientSpecι H (⊥ : HopfIdeal R H)) := by
    rw [CommHopfAlgCat.quotientSpecι_def]; infer_instance
  exact (CommHopfAlgCat.quotientClosedSubgroup_coe H ⊥).trans
    (Subobject.mk_eq_top_of_isIso (CommHopfAlgCat.quotientSpecι H ⊥))

private theorem quotientClosedSubgroup_top_coe {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    (CommHopfAlgCat.quotientClosedSubgroup H (⊤ : HopfIdeal R H)).1 = ⊥ := by
  rw [HopfIdeal.top_def, CommHopfAlgCat.quotientClosedSubgroup_coe, Subobject.mk_eq_bot_iff_zero]
  have hid : IsIso ((hopfSpec (CommRingCat.of R)).map (𝟙 H).op) := by
    change IsIso ((hopfSpec (CommRingCat.of R)).map (𝟙 (op H)))
    rw [(hopfSpec (CommRingCat.of R)).map_id (op H)]; infer_instance
  have _ : IsIso (0 : CommHopfAlgCat.kernelSpec (𝟙 H) ⟶
      Grp.trivial (Over (Spec (CommRingCat.of R)))) :=
    IsPullback.isIso_snd_of_isIso (CommHopfAlgCat.isPullback_kernelSpec (𝟙 H))
  have hzeroK : IsZero (CommHopfAlgCat.kernelSpec (𝟙 H)) :=
    (Grp.isZero_trivial (Over (Spec (CommRingCat.of R)))).of_iso
      (asIso (0 : CommHopfAlgCat.kernelSpec (𝟙 H) ⟶ _))
  have hker := CommHopfAlgCat.kernelHopfIdeal_eq_augmentation_of_surjective (𝟙 H)
    Function.surjective_id
  exact (hzeroK.of_iso (eqToIso (congrArg (CommHopfAlgCat.quotientSpec H) hker)).symm).eq_of_src _ _

private theorem quotientClosedSubgroup_sup_coe {R : Type u} [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) (I J : HopfIdeal R H) :
    (CommHopfAlgCat.quotientClosedSubgroup H (I ⊔ J)).1 =
      (CommHopfAlgCat.quotientClosedSubgroup H I).1 ⊓
        (CommHopfAlgCat.quotientClosedSubgroup H J).1 := by
  apply le_antisymm
  · exact le_inf
      (Subtype.coe_le_coe.mpr ((CommHopfAlgCat.quotientClosedSubgroup_le_iff H).mpr le_sup_left))
      (Subtype.coe_le_coe.mpr ((CommHopfAlgCat.quotientClosedSubgroup_le_iff H).mpr le_sup_right))
  · let P₁ := CommHopfAlgCat.quotientClosedSubgroup H I
    let P₂ := CommHopfAlgCat.quotientClosedSubgroup H J
    let S := Spec (CommRingCat.of R)
    let _ : PreservesLimitsOfShape WalkingCospan (Grp.forget (Over S)) :=
      preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Grp.forget (Over S))
    let _ : PreservesLimitsOfShape WalkingCospan (Grp.forget (Over S) ⋙ Over.forget S) :=
      comp_preservesLimitsOfShape (Grp.forget (Over S)) (Over.forget S)
    let u := ((Subobject.pullback P₁.1.arrow).obj P₂.1).arrow
    have _ : IsClosedImmersion u.hom.hom.left := MorphismProperty.of_isPullback
      ((Subobject.isPullback P₁.1.arrow P₂.1).map (Grp.forget (Over S) ⋙ Over.forget S))
      (ClosedSubgroupScheme.isClosedImmersion_arrow P₂)
    have hcomp : IsClosedImmersion (u ≫ P₁.1.arrow).hom.hom.left := by
      change IsClosedImmersion (u.hom.hom.left ≫ P₁.1.arrow.hom.hom.left); infer_instance
    have hQ : closedSubgroupMorphismProperty S (P₁.1 ⊓ P₂.1).arrow := by
      rw [Subobject.inf_eq_map_pullback,
        ← Subobject.mk_arrow ((Subobject.pullback P₁.1.arrow).obj P₂.1),
        Subobject.map_mk, ← Subobject.underlyingIso_hom_comp_eq_mk (u ≫ P₁.1.arrow),
        (closedSubgroupMorphismProperty S).cancel_left_of_respectsIso,
        closedSubgroupMorphismProperty_iff]
      exact hcomp
    let Qcs : ClosedSubgroupScheme ((hopfSpec (CommRingCat.of R)).obj (op H)) := ⟨P₁.1 ⊓ P₂.1, hQ⟩
    let K := OrderDual.ofDual ((CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup H).symm Qcs)
    have hK : CommHopfAlgCat.quotientClosedSubgroup H K = Qcs :=
      CommHopfAlgCat.hopfIdealOrderIsoClosedSubgroup_apply_symm_apply H Qcs
    have hle₁ : CommHopfAlgCat.quotientClosedSubgroup H K ≤ P₁ :=
      hK.symm ▸ Subtype.coe_le_coe.mp (inf_le_left : P₁.1 ⊓ P₂.1 ≤ P₁.1)
    have hle₂ : CommHopfAlgCat.quotientClosedSubgroup H K ≤ P₂ :=
      hK.symm ▸ Subtype.coe_le_coe.mp (inf_le_right : P₁.1 ⊓ P₂.1 ≤ P₂.1)
    have hKI : I ≤ K := (CommHopfAlgCat.quotientClosedSubgroup_le_iff H).mp hle₁
    have hKJ : J ≤ K := (CommHopfAlgCat.quotientClosedSubgroup_le_iff H).mp hle₂
    exact Subtype.coe_le_coe.mpr
      (hK ▸ (CommHopfAlgCat.quotientClosedSubgroup_le_iff H).mpr (sup_le hKI hKJ))

/-- The underlying subobject of `⊤ : ClosedSubgroupScheme G.obj` is `⊤ : Subobject G.obj`. -/
@[simp]
theorem coe_top (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    ((⊤ : ClosedSubgroup R G) : Subobject G.obj) = ⊤ := by
  change ((hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual ⊥)) : Subobject G.obj) = ⊤
  rw [hopfIdealOrderIsoClosedSubgroup_apply]
  exact (ClosedSubgroupScheme.coe_mapIso (hopfSpecCoordinateIso R G) _).trans
    ((congrArg (Subobject.map (hopfSpecCoordinateIso R G).hom).obj
      (quotientClosedSubgroup_bot_coe _)).trans
      (OrderIso.map_top (Subobject.mapIsoToOrderIso (hopfSpecCoordinateIso R G))))

/-- The underlying subobject of `⊥ : ClosedSubgroupScheme G.obj` is `⊥ : Subobject G.obj`. -/
@[simp]
theorem coe_bot (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    ((⊥ : ClosedSubgroup R G) : Subobject G.obj) = ⊥ := by
  change ((hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual ⊤)) : Subobject G.obj) = ⊥
  rw [hopfIdealOrderIsoClosedSubgroup_apply]
  exact (ClosedSubgroupScheme.coe_mapIso (hopfSpecCoordinateIso R G) _).trans
    ((congrArg (Subobject.map (hopfSpecCoordinateIso R G).hom).obj
      (quotientClosedSubgroup_top_coe _)).trans
      (OrderIso.map_bot (Subobject.mapIsoToOrderIso (hopfSpecCoordinateIso R G))))

/-- The underlying subobject of `P₁ ⊓ P₂` is the categorical meet `P₁.1 ⊓ P₂.1`. -/
@[simp]
theorem coe_inf (R : Type u) [CommRing R] (G : AffineGroupSchemeCat (CommRingCat.of R))
    (P₁ P₂ : ClosedSubgroupScheme G.obj) :
    ((P₁ ⊓ P₂ : ClosedSubgroupScheme G.obj) : Subobject G.obj) = P₁.1 ⊓ P₂.1 := by
  let e := hopfSpecCoordinateIso R G
  let I₁ := OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P₁)
  let I₂ := OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P₂)
  have hinf : P₁ ⊓ P₂ = hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual (I₁ ⊔ I₂)) := rfl
  have hP₁ : P₁ = ClosedSubgroupScheme.mapIso e
      (CommHopfAlgCat.quotientClosedSubgroup (coordinateHopfAlgebra R G) I₁) := by
    simpa only [hopfIdealOrderIsoClosedSubgroup_apply] using
      ((hopfIdealOrderIsoClosedSubgroup R G).apply_symm_apply P₁).symm
  have hP₂ : P₂ = ClosedSubgroupScheme.mapIso e
      (CommHopfAlgCat.quotientClosedSubgroup (coordinateHopfAlgebra R G) I₂) := by
    simpa only [hopfIdealOrderIsoClosedSubgroup_apply] using
      ((hopfIdealOrderIsoClosedSubgroup R G).apply_symm_apply P₂).symm
  rw [hinf, hopfIdealOrderIsoClosedSubgroup_apply]
  refine (ClosedSubgroupScheme.coe_mapIso e _).trans ?_
  refine (congrArg (Subobject.map e.hom).obj
    (quotientClosedSubgroup_sup_coe (coordinateHopfAlgebra R G) I₁ I₂)).trans ?_
  refine (OrderIso.map_inf (Subobject.mapIsoToOrderIso e) _ _).trans ?_
  exact congrArg₂ (· ⊓ ·)
    ((ClosedSubgroupScheme.coe_mapIso e _).symm.trans (congrArg Subtype.val hP₁).symm)
    ((ClosedSubgroupScheme.coe_mapIso e _).symm.trans (congrArg Subtype.val hP₂).symm)

/-! ### Normality of closed subgroup schemes and functor-of-points characterizations -/

/-- Multiplicative equivalence between `A`-valued scheme points of `G` and convolution points of
`coordinateHopfAlgebra R G`. -/
noncomputable def algebraPointsMulEquiv (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (A : CommAlgCat.{u} R) :
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) ≃*
      WithConv (coordinateHopfAlgebra R G →ₐ[R] A) where
  toFun x := Spec.mapMulEquiv.symm (x ≫ (hopfSpecCoordinateIso R G).inv.hom.hom)
  invFun p := Spec.mapMulEquiv p ≫ (hopfSpecCoordinateIso R G).hom.hom.hom
  left_inv x := by
    simp only [MulEquiv.apply_symm_apply]
    refine (Category.assoc x _ _).trans ?_
    have hiso := congrArg (fun f ↦ f.hom.hom) (hopfSpecCoordinateIso R G).inv_hom_id
    exact (congrArg (x ≫ ·) hiso).trans (Category.comp_id x)
  right_inv p := by
    have hiso := congrArg (fun f ↦ f.hom.hom) (hopfSpecCoordinateIso R G).hom_inv_id
    have hcomp : (Spec.mapMulEquiv p ≫ (hopfSpecCoordinateIso R G).hom.hom.hom) ≫
        (hopfSpecCoordinateIso R G).inv.hom.hom = Spec.mapMulEquiv p :=
      (Category.assoc _ _ _).trans
        ((congrArg (Spec.mapMulEquiv p ≫ ·) hiso).trans (Category.comp_id _))
    exact (congrArg Spec.mapMulEquiv.symm hcomp).trans (MulEquiv.symm_apply_apply _ p)
  map_mul' x y := by
    have hmul : (x * y) ≫ (hopfSpecCoordinateIso R G).inv.hom.hom =
        (x ≫ (hopfSpecCoordinateIso R G).inv.hom.hom) *
          (y ≫ (hopfSpecCoordinateIso R G).inv.hom.hom) := by
      simpa only [GroupScheme.pointMap_apply] using
        map_mul (GroupScheme.pointMap (hopfSpecCoordinateIso R G).inv _) x y
    exact (congrArg Spec.mapMulEquiv.symm hmul).trans (map_mul _ _ _)

/-- Evaluation of `algebraPointsMulEquiv` on an `A`-valued scheme point of `G`. -/
theorem algebraPointsMulEquiv_apply (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (A : CommAlgCat.{u} R)
    (x : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    algebraPointsMulEquiv R G A x =
      Spec.mapMulEquiv.symm (x ≫ (hopfSpecCoordinateIso R G).inv.hom.hom) := by
  unfold algebraPointsMulEquiv; rfl

/-- Naturality of `algebraPointsMulEquiv` under change of value algebra `φ : A ⟶ B`. -/
theorem algebraPointsMulEquiv_precomp (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    algebraPointsMulEquiv R G B
        ((Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ z) =
      AlgHom.mapValue φ.hom (algebraPointsMulEquiv R G A z) := by
  let H := coordinateHopfAlgebra R G
  let uA : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) :=
    z ≫ (hopfSpecCoordinateIso R G).inv.hom.hom
  let φSpec : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) :=
    (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of R))
  apply Spec.mapMulEquiv.injective
  have hlhs : Spec.mapMulEquiv (algebraPointsMulEquiv R G B (φSpec ≫ z)) = φSpec ≫ uA := by
    rw [algebraPointsMulEquiv_apply]
    exact (Spec.mapMulEquiv.apply_symm_apply _).trans (Category.assoc _ _ _)
  have hmv : AlgHom.mapValue φ.hom (algebraPointsMulEquiv R G A z) =
      HopfAlgebra.mapPoints (H := H) φ (algebraPointsMulEquiv R G A z) :=
    (AlgHom.mapValue_apply φ.hom _).trans (HopfAlgebra.mapPoints_apply φ _).symm
  have hrhs : Spec.mapMulEquiv (AlgHom.mapValue φ.hom (algebraPointsMulEquiv R G A z)) =
      φSpec ≫ uA := by
    rw [hmv, CommHopfAlgCat.mapMulEquiv_mapValue H φ, algebraPointsMulEquiv_apply]
    exact congrArg (φSpec ≫ ·) (Spec.mapMulEquiv.apply_symm_apply uA)
  exact hlhs.trans hrhs.symm

/-- The subgroup of `A`-valued scheme points of `G` cut out by a closed subgroup scheme `P`. -/
noncomputable def closedSubgroupPoints (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj)
    (A : CommAlgCat.{u} R) :
    Subgroup ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :=
  (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R G)
    (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)) A).comap
    (algebraPointsMulEquiv R G A)

/-- A closed subgroup scheme `P` of an affine group scheme `G` is normal when its defining Hopf
ideal in `coordinateHopfAlgebra R G` is normal under the adjoint coaction. -/
def IsNormalClosedSubgroup (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) : Prop :=
  (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)).IsNormal

/-- Definitional iff characterization of `IsNormalClosedSubgroup` via the defining Hopf ideal. -/
@[simp, grind =]
theorem isNormalClosedSubgroup_iff (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    IsNormalClosedSubgroup R G P ↔
      (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)).IsNormal := Iff.rfl

/-- A closed subgroup scheme `P` of `G` is normal if and only if its coordinate point subgroup is
normal in `O(G)(A)` for every commutative `R`-algebra `A`. -/
theorem isNormalClosedSubgroup_iff_quotientPointsSubgroup_normal (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    IsNormalClosedSubgroup R G P ↔
      ∀ A : CommAlgCat.{u} R,
        (CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R G)
          (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)) A).Normal :=
  CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal (coordinateHopfAlgebra R G) _

/-- A closed subgroup scheme `P` of `G` is normal if and only if `closedSubgroupPoints R G P A` is
normal in `G(A)` for every commutative `R`-algebra `A`. -/
theorem isNormalClosedSubgroup_iff_closedSubgroupPoints_normal (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    IsNormalClosedSubgroup R G P ↔
      ∀ A : CommAlgCat.{u} R, (closedSubgroupPoints R G P A).Normal := by
  rw [isNormalClosedSubgroup_iff_quotientPointsSubgroup_normal]
  refine forall_congr' fun A ↦ ?_
  let f := algebraPointsMulEquiv R G A
  let N := CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra R G)
    (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)) A
  have hmap : (N.comap f.toMonoidHom).map f.toMonoidHom = N :=
    Subgroup.map_comap_eq_self_of_surjective f.surjective N
  exact (congrArg Subgroup.Normal hmap).symm.to_iff.trans f.normal_map_iff

/-- A closed subgroup scheme `P` of `G` is normal if and only if its categorical group-object
inclusion in `(CommAlgCat R)ᵒᵖ` is normal. -/
theorem isNormalClosedSubgroup_iff_quotientGrpObjInclusion_normal (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    IsNormalClosedSubgroup R G P ↔
      IsMonHom.Normal
        (CommHopfAlgCat.quotientGrpObjInclusion (coordinateHopfAlgebra R G)
          (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P))) :=
  (CommHopfAlgCat.quotientGrpObjInclusion_normal_iff (coordinateHopfAlgebra R G) _).symm

/-! ### Normal coinvariant quotients and short exact sequences -/

section NormalCoinvariants

variable {k : Type u} [Field k] (G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k))

/-- For `G : FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)`, its coordinate Hopf algebra is a
finite-type `k`-algebra. -/
instance instFiniteTypeCoordinateHopfAlgebra :
    Algebra.FiniteType k (coordinateHopfAlgebra k G.obj) := by
  rw [algebraFiniteType_iff_locallyOfFiniteType_hopfSpec]
  have hiso := (Grp.forget _).mapIso (hopfSpecCoordinateIso k G.obj).symm
  exact (MorphismProperty.over_iso_iff (@LocallyOfFiniteType) hiso).mp
    ((finiteTypeAffineGroupSchemeProperty_iff _ G.obj).mp G.property)

/-- When `G` has geometrically reduced structural morphism over `k`, its coordinate Hopf algebra is
geometrically reduced over `k`. -/
instance instIsGeometricallyReducedCoordinateHopfAlgebra
    [hred : GeometricallyReduced G.obj.obj.X.hom] :
    Algebra.IsGeometricallyReduced k (coordinateHopfAlgebra k G.obj) := by
  apply geometricallyReducedCommHopfAlgProperty.isGeometricallyReduced
  rw [geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec]
  let _ : MorphismProperty.RespectsIso @GeometricallyReduced :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hiso := (Grp.forget _).mapIso (hopfSpecCoordinateIso k G.obj).symm
  exact (MorphismProperty.over_iso_iff (@GeometricallyReduced) hiso).mp hred

/-- The quotient finite-type affine group scheme `G ⧸ N` of geometrically reduced `G` by a normal
Hopf ideal `I` of `coordinateHopfAlgebra k G.obj`, represented by `coinvariants hI`. -/
noncomputable def coinvariantsQuotientObj [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of k) :=
  ⟨⟨(hopfSpec (CommRingCat.of k)).obj (op (CommHopfAlgCat.coinvariants hI)), by
      rw [affineGroupSchemeProperty_iff, hopfSpec_obj_X_left]; infer_instance⟩, by
    rw [finiteTypeAffineGroupSchemeProperty_iff,
      ← algebraFiniteType_iff_locallyOfFiniteType_hopfSpec]
    exact hI.finiteType_coinvariants⟩

/-- For geometrically reduced `G` of finite type over `k` and normal `I`, the quotient affine group
scheme `coinvariantsQuotientObj G hI` is smooth over `k`. -/
theorem smooth_coinvariantsQuotientObj [hred : GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    Smooth (coinvariantsQuotientObj G hI).obj.obj.X.hom := by
  let _ : Algebra.FiniteType k (CommHopfAlgCat.coinvariants hI) := hI.finiteType_coinvariants
  let _ : MorphismProperty.RespectsIso @GeometricallyReduced :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hredH : geometricallyReducedCommHopfAlgProperty k (coordinateHopfAlgebra k G.obj) := by
    rw [geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec]
    exact (MorphismProperty.over_iso_iff (@GeometricallyReduced)
      ((Grp.forget _).mapIso (hopfSpecCoordinateIso k G.obj).symm)).mp hred
  have hredC : geometricallyReducedCommHopfAlgProperty k (CommHopfAlgCat.coinvariants hI) :=
    geometricallyReducedCommHopfAlgProperty.of_injective.{u, u, u}
      (CommHopfAlgCat.coinvariantsι hI).hom.toAlgHom
      (CommHopfAlgCat.hopfSubalgebraι_injective hI.isHopfSubalgebra_coinvariants) hredH
  exact (smoothAffineGroupSchemeProperty_iff _ _).mp
    ((algebraSmooth_iff_smooth_hopfSpec k (CommHopfAlgCat.coinvariants hI)).mp
      ((smoothCommHopfAlgProperty_iff_geometricallyReduced k _).mpr hredC))

/-- The canonical quotient homomorphism `G ⟶ G ⧸ N` in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable def coinvariantsQuotientπ [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    G ⟶ coinvariantsQuotientObj G hI :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ((hopfSpecCoordinateIso k G.obj).inv ≫
      (hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.coinvariantsι hI).op))

/-- The closed subgroup scheme `N` cut out by a Hopf ideal `I` of `coordinateHopfAlgebra k G.obj`,
bundled in `FiniteTypeAffineGroupSchemeCat (CommRingCat.of k)`. -/
noncomputable def normalSubgroupObj (I : HopfIdeal k (coordinateHopfAlgebra k G.obj)) :
    FiniteTypeAffineGroupSchemeCat (CommRingCat.of k) :=
  ⟨⟨CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra k G.obj) I, by
      rw [affineGroupSchemeProperty_iff]; infer_instance⟩, by
    rw [finiteTypeAffineGroupSchemeProperty_iff]; infer_instance⟩

/-- The canonical closed-subgroup homomorphism `N ⟶ G` in `FiniteTypeAffineGroupSchemeCat`. -/
noncomputable def normalSubgroupι (I : HopfIdeal k (coordinateHopfAlgebra k G.obj)) :
    normalSubgroupObj G I ⟶ G :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra k G.obj) I ≫
      (hopfSpecCoordinateIso k G.obj).hom))

/-- The underlying scheme morphism of `normalSubgroupι G I` is a closed immersion. -/
instance isClosedImmersion_normalSubgroupι (I : HopfIdeal k (coordinateHopfAlgebra k G.obj)) :
    IsClosedImmersion (normalSubgroupι G I).hom.hom.hom.hom.left := by
  unfold normalSubgroupι
  exact ClosedSubgroupScheme.isClosedImmersion_comp_iso_hom
    (CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra k G.obj) I)
    (hopfSpecCoordinateIso k G.obj)

/-- Coordinate short exactness `1 → N → G → G ⧸ N → 1` of the coinvariants inclusion and quotient
projection for geometrically reduced `G` of finite type over `k`. -/
theorem isShortExact_coinvariants_coordinate [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    CommHopfAlgCat.IsShortExact (CommHopfAlgCat.coinvariantsι hI)
      (_root_.CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra k G.obj) I) :=
  CommHopfAlgCat.isShortExact_coinvariantsι_mkQuotient hI

private theorem flat_and_surjective_coinvariantsSpec [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    Flat ((hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.coinvariantsι hI).op).hom.hom.left ∧
      Surjective
        ((hopfSpec (CommRingCat.of k)).map (CommHopfAlgCat.coinvariantsι hI).op).hom.hom.left :=
  (AlgebraicGeometry.flat_and_surjective_SpecMap_iff _).mpr
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hI)

/-- The underlying scheme morphism of `coinvariantsQuotientπ G hI` is flat. -/
theorem flat_coinvariantsQuotientπ [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    Flat (coinvariantsQuotientπ G hI).hom.hom.hom.hom.left := by
  unfold coinvariantsQuotientπ
  exact MorphismProperty.RespectsIso.precomp (@Flat)
    ((Grp.forget _ ⋙ Over.forget _).mapIso (hopfSpecCoordinateIso k G.obj).symm).hom _
    (flat_and_surjective_coinvariantsSpec G hI).1

/-- The underlying scheme morphism of `coinvariantsQuotientπ G hI` is surjective. -/
theorem surjective_coinvariantsQuotientπ [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsNormal) :
    Surjective (coinvariantsQuotientπ G hI).hom.hom.hom.hom.left := by
  unfold coinvariantsQuotientπ
  exact MorphismProperty.RespectsIso.precomp (@Surjective)
    ((Grp.forget _ ⋙ Over.forget _).mapIso (hopfSpecCoordinateIso k G.obj).symm).hom _
    (flat_and_surjective_coinvariantsSpec G hI).2

/-- When `I` is central and `O(G) ⧸ I` is finite over `k`, `coinvariantsQuotientπ` is a central
isogeny of group schemes. -/
theorem isCentralIsogeny_coinvariantsQuotientπ [GeometricallyReduced G.obj.obj.X.hom]
    {I : HopfIdeal k (coordinateHopfAlgebra k G.obj)} (hI : I.IsCentral)
    (hfin : Module.Finite k (coordinateHopfAlgebra k G.obj ⧸ I.toIdeal)) :
    GroupScheme.IsCentralIsogeny (coinvariantsQuotientπ G hI.isNormal).hom.hom := by
  unfold coinvariantsQuotientπ
  exact MorphismProperty.RespectsIso.precomp
    (GroupScheme.centralIsogenies k) (hopfSpecCoordinateIso k G.obj).inv _
    ((CommHopfAlgCat.isCentralIsogeny_iff_isCentralIsogeny_hopfSpec_map
      (CommHopfAlgCat.coinvariantsι hI.isNormal)).mp
        (CommHopfAlgCat.isCentralIsogeny_coinvariantsι hI hfin))

end NormalCoinvariants

/-! ### Derived subgroup, center, commutativity characterizations, and witnesses -/

section CenterAndDerived

/-- The scheme-theoretic derived closed subgroup `[G, G]` of an affine group scheme `G`. -/
noncomputable def derivedClosedSubgroup (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) : ClosedSubgroupScheme G.obj :=
  hopfIdealOrderIsoClosedSubgroup R G
    (OrderDual.toDual (CommHopfAlgCat.derivedDefiningIdeal (coordinateHopfAlgebra R G)))

/-- Definitional formula for `derivedClosedSubgroup R G`. -/
theorem derivedClosedSubgroup_def (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    derivedClosedSubgroup R G =
      hopfIdealOrderIsoClosedSubgroup R G
        (OrderDual.toDual (CommHopfAlgCat.derivedDefiningIdeal (coordinateHopfAlgebra R G))) := by
  unfold derivedClosedSubgroup; rfl

/-- The derived closed subgroup `[G, G]` is a normal closed subgroup scheme of `G`. -/
theorem isNormalClosedSubgroup_derivedClosedSubgroup (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    IsNormalClosedSubgroup R G (derivedClosedSubgroup R G) := by
  rw [IsNormalClosedSubgroup, derivedClosedSubgroup, OrderIso.symm_apply_apply]
  exact CommHopfAlgCat.isNormal_derivedDefiningIdeal (coordinateHopfAlgebra R G)

/-- Every commutator `⁅g, h⁆` of `A`-valued scheme points of `G` belongs to the point subgroup
`closedSubgroupPoints R G (derivedClosedSubgroup R G) A`. -/
theorem commutator_mem_derivedClosedSubgroupPoints (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (A : CommAlgCat.{u} R)
    (g h : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ G.obj.X) :
    ⁅g, h⁆ ∈ closedSubgroupPoints R G (derivedClosedSubgroup R G) A := by
  unfold closedSubgroupPoints
  have hI : OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm
      (derivedClosedSubgroup R G)) =
      CommHopfAlgCat.derivedDefiningIdeal (coordinateHopfAlgebra R G) := by
    rw [derivedClosedSubgroup_def, OrderIso.symm_apply_apply]; rfl
  refine Subgroup.mem_comap.mpr ?_
  have hcomm : (algebraPointsMulEquiv R G A : _ →* _) ⁅g, h⁆ =
      ⁅algebraPointsMulEquiv R G A g, algebraPointsMulEquiv R G A h⁆ :=
    map_commutatorElement _ g h
  exact hcomm.symm ▸ hI.symm ▸
    CommHopfAlgCat.commutator_mem_derivedPointsSubgroup (coordinateHopfAlgebra R G) A _ _

/-- An affine group scheme `G` over `R` is commutative if and only if `coordinateHopfAlgebra R G`
is cocommutative. -/
theorem isCommMonObj_iff_isCocomm_coordinateHopfAlgebra (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    IsCommMonObj G.obj.X ↔ Coalgebra.IsCocomm R (coordinateHopfAlgebra R G) :=
  ⟨fun h ↦ (isCocomm_iff_isCommMonObj_hopfSpec _ _).mpr
      (isCommMonObj_of_grp_iso (hopfSpecCoordinateIso R G).symm h),
    fun h ↦ isCommMonObj_of_grp_iso (hopfSpecCoordinateIso R G)
      ((isCocomm_iff_isCommMonObj_hopfSpec _ _).mp h)⟩

/-- The derived closed subgroup `[G, G]` is trivial (`⊥`) if and only if `G` is commutative. -/
@[simp, grind =]
theorem derivedClosedSubgroup_eq_bot_iff (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) :
    derivedClosedSubgroup R G = ⊥ ↔ IsCommMonObj G.obj.X := by
  change derivedClosedSubgroup R G = hopfIdealOrderIsoClosedSubgroup R G (OrderDual.toDual ⊤) ↔ _
  rw [derivedClosedSubgroup, (hopfIdealOrderIsoClosedSubgroup R G).injective.eq_iff,
    OrderDual.toDual.injective.eq_iff, HopfIdeal.top_def,
    CommHopfAlgCat.derivedDefiningIdeal_eq_augmentation_iff_isCocomm,
    isCommMonObj_iff_isCocomm_coordinateHopfAlgebra]

/-- A closed subgroup scheme `P` of an affine group scheme `G` is central when its defining Hopf
ideal in `coordinateHopfAlgebra R G` is central. -/
def IsCentralClosedSubgroup (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) : Prop :=
  (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)).IsCentral

/-- Definitional iff characterization of `IsCentralClosedSubgroup` via the defining Hopf ideal. -/
@[simp, grind =]
theorem isCentralClosedSubgroup_iff (R : Type u) [CommRing R]
    (G : AffineGroupSchemeCat (CommRingCat.of R)) (P : ClosedSubgroupScheme G.obj) :
    IsCentralClosedSubgroup R G P ↔
      (OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup R G).symm P)).IsCentral := Iff.rfl

/-- Every central closed subgroup scheme of `G` is normal. -/
theorem IsCentralClosedSubgroup.isNormalClosedSubgroup {R : Type u} [CommRing R]
    {G : AffineGroupSchemeCat (CommRingCat.of R)} {P : ClosedSubgroupScheme G.obj}
    (hP : IsCentralClosedSubgroup R G P) : IsNormalClosedSubgroup R G P := hP.isNormal

/-- The scheme-theoretic center `Z(G)` of an affine group scheme `G` over a field `k`. -/
noncomputable def centerClosedSubgroup (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) : ClosedSubgroupScheme G.obj :=
  hopfIdealOrderIsoClosedSubgroup k G
    (OrderDual.toDual (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k G)))

/-- Definitional formula for `centerClosedSubgroup k G`. -/
theorem centerClosedSubgroup_def (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    centerClosedSubgroup k G =
      hopfIdealOrderIsoClosedSubgroup k G
        (OrderDual.toDual (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k G))) := by
  unfold centerClosedSubgroup; rfl

/-- The center `Z(G)` is a central closed subgroup scheme of `G`. -/
theorem isCentralClosedSubgroup_centerClosedSubgroup (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    IsCentralClosedSubgroup k G (centerClosedSubgroup k G) := by
  rw [IsCentralClosedSubgroup, centerClosedSubgroup, OrderIso.symm_apply_apply]
  exact CommHopfAlgCat.isCentral_centerDefiningIdeal (coordinateHopfAlgebra k G)

/-- The center `Z(G)` is a normal closed subgroup scheme of `G`. -/
theorem isNormalClosedSubgroup_centerClosedSubgroup (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    IsNormalClosedSubgroup k G (centerClosedSubgroup k G) :=
  (isCentralClosedSubgroup_centerClosedSubgroup k G).isNormalClosedSubgroup

/-- Over a field `k`, `Z(G)` is the largest central closed subgroup scheme of `G`. -/
@[simp, grind =]
theorem le_centerClosedSubgroup_iff (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) (P : ClosedSubgroupScheme G.obj) :
    P ≤ centerClosedSubgroup k G ↔ IsCentralClosedSubgroup k G P := by
  rw [centerClosedSubgroup, ← (hopfIdealOrderIsoClosedSubgroup k G).symm_apply_le,
    OrderDual.le_toDual, CommHopfAlgCat.centerDefiningIdeal_le_iff, isCentralClosedSubgroup_iff]

/-- An `A`-point `z` of `G` lies in `Z(G)(Spec A)` if and only if its coordinate convolution point
is universally central (`HopfAlgebra.IsCentralPoint`). -/
theorem mem_centerClosedSubgroupPoints_iff_isCentralPoint (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) (A : CommAlgCat.{u} k)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶ G.obj.X) :
    z ∈ closedSubgroupPoints k G (centerClosedSubgroup k G) A ↔
      HopfAlgebra.IsCentralPoint (algebraPointsMulEquiv k G A z) := by
  unfold closedSubgroupPoints
  have hI : OrderDual.ofDual ((hopfIdealOrderIsoClosedSubgroup k G).symm
      (centerClosedSubgroup k G)) =
      CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k G) := by
    rw [centerClosedSubgroup_def, OrderIso.symm_apply_apply]; rfl
  rw [Subgroup.mem_comap, hI]
  exact CommHopfAlgCat.mem_centerPointsSubgroup_iff (coordinateHopfAlgebra k G) A _

/-- Universal point-centralizer characterization of `Z(G)(Spec A)`: `z` lies in `Z(G)(Spec A)` if
and only if for every commutative `k`-algebra map `φ : A ⟶ B` and every `B`-point `g` of `G`, the
base-changed point `z_B` commutes with `g` in `G(Spec B)`. -/
theorem mem_centerClosedSubgroupPoints_iff (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) (A : CommAlgCat.{u} k)
    (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of k)) ⟶ G.obj.X) :
    z ∈ closedSubgroupPoints k G (centerClosedSubgroup k G) A ↔
      ∀ {B : CommAlgCat.{u} k} (φ : A ⟶ B)
        (g : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k)) ⟶ G.obj.X),
        Commute
          ((Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of k)) ≫ z)
          g := by
  rw [mem_centerClosedSubgroupPoints_iff_isCentralPoint, HopfAlgebra.isCentralPoint_def]
  constructor
  · intro hz B φ g
    let eB := algebraPointsMulEquiv k G B
    let zB := (Spec.map (CommRingCat.ofHom φ.hom.toRingHom)).asOver (Spec (CommRingCat.of k)) ≫ z
    have hc := hz φ.hom (eB g)
    rw [← algebraPointsMulEquiv_precomp k G φ z] at hc
    have hc1 : Commute (eB.symm (eB zB)) (eB.symm (eB g)) := hc.map eB.symm.toMonoidHom
    rwa [eB.symm_apply_apply, eB.symm_apply_apply] at hc1
  · intro hz B _ _ φ h
    let Bcat : CommAlgCat.{u} k := CommAlgCat.of k B
    let φcat : A ⟶ Bcat := CommAlgCat.ofHom φ
    let eB := algebraPointsMulEquiv k G Bcat
    let zB :=
      (Spec.map (CommRingCat.ofHom φcat.hom.toRingHom)).asOver (Spec (CommRingCat.of k)) ≫ z
    have hc1 : Commute (eB zB) (eB (eB.symm h)) := (hz φcat (eB.symm h)).map eB.toMonoidHom
    rwa [algebraPointsMulEquiv_precomp k G φcat z, eB.apply_symm_apply] at hc1

/-- Over a field `k`, `Z(G) = ⊤` if and only if `G` is a commutative group scheme. -/
@[simp, grind =]
theorem centerClosedSubgroup_eq_top_iff (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    centerClosedSubgroup k G = ⊤ ↔ IsCommMonObj G.obj.X := by
  change centerClosedSubgroup k G = hopfIdealOrderIsoClosedSubgroup k G (OrderDual.toDual ⊥) ↔ _
  rw [centerClosedSubgroup, (hopfIdealOrderIsoClosedSubgroup k G).injective.eq_iff,
    OrderDual.toDual.injective.eq_iff, CommHopfAlgCat.centerDefiningIdeal_eq_bot_iff_isCocomm,
    isCommMonObj_iff_isCocomm_coordinateHopfAlgebra]

/-- Over a field `k`, `Z(G) = ⊤` if and only if `[G, G] = ⊥`. -/
theorem centerClosedSubgroup_eq_top_iff_derivedClosedSubgroup_eq_bot (k : Type u) [Field k]
    (G : AffineGroupSchemeCat (CommRingCat.of k)) :
    centerClosedSubgroup k G = ⊤ ↔ derivedClosedSubgroup k G = ⊥ :=
  (centerClosedSubgroup_eq_top_iff k G).trans (derivedClosedSubgroup_eq_bot_iff k G).symm

/-- Canonical isomorphism `coordinateHopfAlgebra R (F(op H)) ≅ H` from the affine equivalence. -/
noncomputable def coordinateHopfAlgebraFunctorObjIso (R : Type u) [CommRing R]
    (H : _root_.CommHopfAlgCat.{u} R) :
    coordinateHopfAlgebra R
      ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.obj (op H)) ≅ H :=
  eqToIso (coordinateHopfAlgebra_def R _) ≪≫
    ((commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).unitIso.app (op H)).unop

/-- The multiplicative affine group scheme `𝔾_{m, R} = Spec R[T, T⁻¹]` in `AffineGroupSchemeCat`. -/
noncomputable def multiplicativeAffineGroupScheme (R : Type u) [CommRing R] :
    AffineGroupSchemeCat (CommRingCat.of R) :=
  (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.obj
    (op (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))

/-- Positive commutativity witness: `𝔾_{m, R}` is a commutative group scheme. -/
instance isCommMonObj_multiplicativeAffineGroupScheme (R : Type u) [CommRing R] :
    IsCommMonObj (multiplicativeAffineGroupScheme R).obj.X := by
  rw [multiplicativeAffineGroupScheme, commHopfAlgCatOpEquivAffineGroupSchemeCat.functor_obj]
  infer_instance

/-- Positive witness over `ℚ`: `Z(𝔾_{m, ℚ}) = ⊤`. -/
theorem centerClosedSubgroup_multiplicative_rat :
    centerClosedSubgroup ℚ (multiplicativeAffineGroupScheme ℚ) = ⊤ :=
  (centerClosedSubgroup_eq_top_iff ℚ _).mpr inferInstance

/-- Positive witness over `ℚ`: `[𝔾_{m, ℚ}, 𝔾_{m, ℚ}] = ⊥`. -/
theorem derivedClosedSubgroup_multiplicative_rat :
    derivedClosedSubgroup ℚ (multiplicativeAffineGroupScheme ℚ) = ⊥ :=
  (derivedClosedSubgroup_eq_bot_iff ℚ _).mpr inferInstance

/-- Non-degeneracy witness over `ℚ`: `(⊤ : ClosedSubgroupScheme (𝔾_{m, ℚ})) ≠ ⊥`. -/
theorem top_ne_bot_multiplicative_rat :
    (⊤ : ClosedSubgroupScheme (multiplicativeAffineGroupScheme ℚ).obj) ≠ ⊥ := by
  intro h
  have htop : (⊤ : ClosedSubgroupScheme (multiplicativeAffineGroupScheme ℚ).obj) =
      hopfIdealOrderIsoClosedSubgroup ℚ _ (OrderDual.toDual ⊥) := rfl
  have hbot : (⊥ : ClosedSubgroupScheme (multiplicativeAffineGroupScheme ℚ).obj) =
      hopfIdealOrderIsoClosedSubgroup ℚ _ (OrderDual.toDual ⊤) := rfl
  have hI : (⊥ : HopfIdeal ℚ (coordinateHopfAlgebra ℚ (multiplicativeAffineGroupScheme ℚ))) =
      HopfIdeal.augmentation ℚ _ :=
    OrderDual.toDual.injective
      ((hopfIdealOrderIsoClosedSubgroup ℚ _).injective (htop.symm.trans (h.trans hbot)))
  let e : coordinateHopfAlgebra ℚ (multiplicativeAffineGroupScheme ℚ) ≅
      _root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹] := by
    unfold multiplicativeAffineGroupScheme; exact coordinateHopfAlgebraFunctorObjIso ℚ _
  have haug : HopfIdeal.augmentation ℚ (_root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹]) = ⊥ := by
    have hc := hI ▸ HopfIdeal.comapOfSurjective_augmentation e.inv.hom
      (ConcreteCategory.bijective_of_isIso e.inv).2
    ext x; rw [← hc, HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_bot, HopfIdeal.mem_bot]
    exact map_eq_zero_iff e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).1
  have hmem : (LaurentPolynomial.T 1 - 1 : ℚ[T;T⁻¹]) ∈
      HopfIdeal.augmentation ℚ (_root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹]) := by
    rw [HopfIdeal.mem_augmentation, map_sub, LaurentPolynomial.counit_T, Bialgebra.counit_one,
      sub_self]
  rw [haug, HopfIdeal.mem_bot, sub_eq_zero] at hmem
  have hval := congrArg (laurentEval (R := ℚ) (Units.mk0 (2 : ℚ) (by norm_num))) hmem
  simp at hval

/-- Nontriviality instance on the closed subgroup lattice of `𝔾_{m, ℚ}`. -/
instance nontrivial_closedSubgroup_multiplicative_rat :
    Nontrivial (ClosedSubgroupScheme (multiplicativeAffineGroupScheme ℚ).obj) :=
  ⟨⟨⊤, ⊥, top_ne_bot_multiplicative_rat⟩⟩

/-- The special linear affine group scheme `SL_{n, R}` in `AffineGroupSchemeCat`. -/
noncomputable def specialLinearAffineGroupScheme (R : Type u) [CommRing R] (n : ℕ) :
    AffineGroupSchemeCat (CommRingCat.of R) :=
  (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of R)).functor.obj
    (op (SpecialLinear.coordinateHopfAlgebra R n))

/-- Negative commutativity witness over `ℚ`: `SL_{2, ℚ}` is not commutative. -/
theorem not_isCommMonObj_specialLinear_two_rat :
    ¬ IsCommMonObj (specialLinearAffineGroupScheme ℚ 2).obj.X := by
  intro hcomm
  have hobj : (specialLinearAffineGroupScheme ℚ 2).obj = SpecialLinear.groupScheme ℚ 2 := by
    rw [specialLinearAffineGroupScheme, commHopfAlgCatOpEquivAffineGroupSchemeCat.functor_obj,
      SpecialLinear.groupScheme_def]
  let _ : IsCommMonObj (SpecialLinear.groupScheme ℚ 2).X :=
    isCommMonObj_of_grp_iso (eqToIso hobj) hcomm
  let e := SpecialLinear.schemePointsMulEquiv (R := ℚ) 2 ℚ
  let mA : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let mB : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let A : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨mA, by rw [Matrix.det_fin_two]; simp [mA]⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨mB, by rw [Matrix.det_fin_two]; simp [mB]⟩
  have hAB : A * B = B * A :=
    e.symm.injective (by rw [map_mul, map_mul, mul_comm (e.symm A) (e.symm B)])
  have h00 : (mA * mB) 0 0 = (mB * mA) 0 0 :=
    congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℚ ↦ M.1 0 0) hAB
  simp [mA, mB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Negative witness over `ℚ`: `Z(SL_{2, ℚ}) ≠ ⊤`. -/
theorem centerClosedSubgroup_ne_top_specialLinear_two_rat :
    centerClosedSubgroup ℚ (specialLinearAffineGroupScheme ℚ 2) ≠ ⊤ :=
  mt (centerClosedSubgroup_eq_top_iff ℚ _).mp not_isCommMonObj_specialLinear_two_rat

/-- Scheme-theoretic perfectness of `SL_{n, ℚ}`: `[SL_{n, ℚ}, SL_{n, ℚ}] = ⊤`. -/
theorem derivedClosedSubgroup_specialLinear_rat (n : ℕ) :
    derivedClosedSubgroup ℚ (specialLinearAffineGroupScheme ℚ n) = ⊤ := by
  have htop : (⊤ : ClosedSubgroupScheme (specialLinearAffineGroupScheme ℚ n).obj) =
      hopfIdealOrderIsoClosedSubgroup ℚ _ (OrderDual.toDual ⊥) := rfl
  rw [derivedClosedSubgroup, htop, (hopfIdealOrderIsoClosedSubgroup ℚ _).injective.eq_iff,
    OrderDual.toDual.injective.eq_iff]
  let e : coordinateHopfAlgebra ℚ (specialLinearAffineGroupScheme ℚ n) ≅
      SpecialLinear.coordinateHopfAlgebra ℚ n := by
    unfold specialLinearAffineGroupScheme; exact coordinateHopfAlgebraFunctorObjIso ℚ _
  rw [← CommHopfAlgCat.comapOfSurjective_derivedDefiningIdeal e,
    SpecialLinear.derivedDefiningIdeal_eq_bot]
  ext x; rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_bot, HopfIdeal.mem_bot]
  exact map_eq_zero_iff e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1

/-- Negative witness over `ℚ`: `[SL_{2, ℚ}, SL_{2, ℚ}] ≠ ⊥`. -/
theorem derivedClosedSubgroup_ne_bot_specialLinear_two_rat :
    derivedClosedSubgroup ℚ (specialLinearAffineGroupScheme ℚ 2) ≠ ⊥ :=
  mt (derivedClosedSubgroup_eq_bot_iff ℚ _).mp not_isCommMonObj_specialLinear_two_rat

/-- Non-degeneracy witness over `ℚ`: `(⊤ : ClosedSubgroupScheme (SL_{2, ℚ})) ≠ ⊥`. -/
theorem top_ne_bot_specialLinear_two_rat :
    (⊤ : ClosedSubgroupScheme (specialLinearAffineGroupScheme ℚ 2).obj) ≠ ⊥ :=
  derivedClosedSubgroup_specialLinear_rat 2 ▸ derivedClosedSubgroup_ne_bot_specialLinear_two_rat

/-- Nontriviality instance on the closed subgroup lattice of `SL_{2, ℚ}`. -/
instance nontrivial_closedSubgroup_specialLinear_two_rat :
    Nontrivial (ClosedSubgroupScheme (specialLinearAffineGroupScheme ℚ 2).obj) :=
  ⟨⟨⊤, ⊥, top_ne_bot_specialLinear_two_rat⟩⟩

/-- Negative normality witness: `SL_{2, ℚ}` admits a non-normal closed subgroup scheme (its
upper-triangular Borel subgroup). -/
theorem exists_not_isNormalClosedSubgroup_specialLinear_two_rat :
    ∃ P : ClosedSubgroupScheme (specialLinearAffineGroupScheme ℚ 2).obj,
      ¬ IsNormalClosedSubgroup ℚ (specialLinearAffineGroupScheme ℚ 2) P := by
  let e : coordinateHopfAlgebra ℚ (specialLinearAffineGroupScheme ℚ 2) ≅
      SpecialLinear.coordinateHopfAlgebra ℚ 2 := by
    unfold specialLinearAffineGroupScheme; exact coordinateHopfAlgebraFunctorObjIso ℚ _
  let I : HopfIdeal ℚ (coordinateHopfAlgebra ℚ (specialLinearAffineGroupScheme ℚ 2)) :=
    (SpecialLinear.UpperTriangular.definingHopfIdeal ℚ 2).comapOfSurjective e.hom.hom
      (ConcreteCategory.bijective_of_isIso e.hom).2
  refine ⟨hopfIdealOrderIsoClosedSubgroup ℚ _ (OrderDual.toDual I), ?_⟩
  rw [IsNormalClosedSubgroup, OrderIso.symm_apply_apply]
  intro hI
  have hnorm : (SpecialLinear.UpperTriangular.definingHopfIdeal ℚ 2).IsNormal := by
    have hbij := ConcreteCategory.bijective_of_isIso e.inv
    have heq : I.comapOfSurjective e.inv.hom hbij.2 =
        SpecialLinear.UpperTriangular.definingHopfIdeal ℚ 2 := by
      ext x; rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_comapOfSurjective]
      have hcomp : e.hom.hom (e.inv.hom x) = x :=
        congrArg (fun f : SpecialLinear.coordinateHopfAlgebra ℚ 2 ⟶ _ ↦ f.hom x) e.inv_hom_id
      rw [hcomp]
    exact heq ▸ HopfIdeal.IsNormal.comapOfSurjective_of_bijective hI e.inv.hom hbij.1 hbij.2
  have hQ := CommHopfAlgCat.quotientPointsSubgroup_normal
    (SpecialLinear.coordinateHopfAlgebra ℚ 2)
    (SpecialLinear.UpperTriangular.definingHopfIdeal ℚ 2) hnorm (CommAlgCat.of ℚ ℚ)
  let ep := SpecialLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 2
  let mU : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  let mL : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
  let mLinv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let u : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨mU, by rw [Matrix.det_fin_two]; simp [mU]⟩
  let g : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨mL, by rw [Matrix.det_fin_two]; simp [mL]⟩
  let ginv : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨mLinv, by
    rw [Matrix.det_fin_two]; simp [mLinv]⟩
  have hu : ep.symm u ∈ CommHopfAlgCat.quotientPointsSubgroup
      (SpecialLinear.coordinateHopfAlgebra ℚ 2)
      (SpecialLinear.UpperTriangular.definingHopfIdeal ℚ 2) (CommAlgCat.of ℚ ℚ) := by
    rw [SpecialLinear.UpperTriangular.mem_definingPointsSubgroup_iff, MulEquiv.apply_symm_apply,
      UpperTriangularGroup.mem_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [u, mU] at hij ⊢
  have hconj := hQ.conj_mem (ep.symm u) hu (ep.symm g)
  rw [← map_inv, ← map_mul, ← map_mul,
    SpecialLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
    MulEquiv.apply_symm_apply, UpperTriangularGroup.mem_iff,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hconj
  have hginv : g⁻¹ = ginv := mul_eq_one_iff_inv_eq.mp <| Subtype.ext <| Matrix.ext fun i j ↦ by
    change (mL * mLinv) i j = (1 : Matrix (Fin 2) (Fin 2) ℚ) i j
    fin_cases i <;> fin_cases j <;> simp [mL, mLinv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hginv] at hconj
  have h10 : (mL * mU * mLinv) 1 0 = 0 := hconj (show (0 : Fin 2) < (1 : Fin 2) by decide)
  simp [mL, mU, mLinv, Matrix.mul_apply, Fin.sum_univ_two] at h10

end CenterAndDerived

end TauCeti.AffineGroupSchemeCat
