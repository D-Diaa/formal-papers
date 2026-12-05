module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.RingTheory.Length

/-!
# Cycle Groups, Thickening Invariance, Flat Local Length, and Flat Pullback Functoriality

Dimension-graded cycle groups `Z_k(X)` on quasi-compact schemes, thickening invariance,
dimension-graded fundamental cycles, flat local length multiplicativity, and functoriality and
fundamental/subscheme-cycle compatibility of flat pullback.

## Main declarations

- `AlgebraicGeometry.Chow`: `cyclesOfDimensionEquivFinsupp`, `cyclesOfDimensionBasis`,
  `cyclesOfDimension_free`, `cyclesPushforwardLinear`, `cyclesMapLinear`,
  `cyclesOfDimensionThickeningEquiv`, `cyclesOfDimensionReducedEquiv`,
  `cyclesOfDimensionEquivOfIso`, `fundamentalCycleOfDim`, `cycleDimPart`, `subschemeCycleOfDim`,
  `subschemeCycleDimPart`, `cyclesFlatPullbackLinear`, `cyclesFlatPullback_id`,
  `cyclesFlatPullback_comp`, and witnesses on `Spec(K[ε])` and `Spec(K[T])`.
- `IsLocalRing`: `length_quotient_map_eq_mul_of_flat`, `length_self_eq_mul_fiber_of_flat`,
  `toNat_length_self_eq_mul_fiber_of_flat`.
- `AlgebraicGeometry.Scheme.Hom` & `AlgebraicCycle`: `fiberMultiplicity_comp`,
  `ker_stalkMap_of_isClosedImmersion_cycles`, `fiberMultiplicity_of_isPullback_isClosedImmersion`,
  `flatPullback_comp`, `flatPullback_fundamentalCycle`, `flatPullback_subschemeCycle`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

/-! ### 1. Free basis of `Z_k(X)`, linear lifts, thickenings, and fundamental `k`-cycles -/

namespace AlgebraicGeometry.Chow

/-- Reindexing equivalence `Z_m(X) ≃ₗ[ℤ] Z_n(X)` induced by `m = n`. -/
def cyclesOfDimensionCongr {X : Scheme.{u}} {m n : ℤ} (h : m = n) :
    cyclesOfDimension X m ≃ₗ[ℤ] cyclesOfDimension X n where
  toFun α := ⟨α.1, h ▸ α.2⟩; invFun α := ⟨α.1, h.symm ▸ α.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem coe_cyclesOfDimensionCongr {X : Scheme.{u}} {m n : ℤ} (h : m = n)
    (α : cyclesOfDimension X m) : (cyclesOfDimensionCongr h α : AlgebraicCycle X ℤ) = α.1 := by rfl

@[simp, grind =] theorem coe_cyclesOfDimensionCongr_symm {X : Scheme.{u}} {m n : ℤ} (h : m = n)
    (α : cyclesOfDimension X n) :
    ((cyclesOfDimensionCongr h).symm α : AlgebraicCycle X ℤ) = α.1 := by rfl

section FreeBasis
variable (X : Scheme.{u}) [CompactSpace X] (k : ℤ)

/-- On a quasi-compact scheme `X`, `Z_k(X)` is `ℤ`-linearly equivalent to the free abelian group
`pointsOfDimension X k →₀ ℤ` on points of dimension `k`. -/
noncomputable def cyclesOfDimensionEquivFinsupp :
    cyclesOfDimension X k ≃ₗ[ℤ] (pointsOfDimension X k →₀ ℤ) where
  toFun α := Finsupp.ofSupportFinite (fun x : pointsOfDimension X k ↦ α.1 x.1)
    (α.1.finite_support.preimage Subtype.val_injective.injOn)
  invFun f :=
    ⟨{ toFun x := by classical exact if hx : x ∈ pointsOfDimension X k then f ⟨x, hx⟩ else 0
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' _ _ := by
         classical
         refine ⟨Set.univ, Filter.univ_mem, (f.support.finite_toSet.image Subtype.val).subset ?_⟩
         rintro x ⟨_, hx⟩; simp only [Function.mem_support, ne_eq] at hx
         split_ifs at hx with hmem
         · exact ⟨⟨x, hmem⟩, Finsupp.mem_support_iff.mpr hx, rfl⟩
         · exact (hx rfl).elim },
      mem_cyclesOfDimension_iff.mpr fun x hx ↦ by
        classical
        simp only [Function.mem_support, Function.locallyFinsuppWithin.coe_mk, ne_eq] at hx
        by_contra hnot; exact hx (dite_eq_right_iff.mpr fun h ↦ absurd h hnot)⟩
  left_inv α := by
    classical
    refine Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ ?_)
    change (if hx : x ∈ pointsOfDimension X k then α.1 x else 0) = _; split_ifs with hx
    · rfl
    · symm; by_contra hne; exact hx (mem_cyclesOfDimension_iff.mp α.2 hne)
  right_inv f := by
    classical
    refine Finsupp.ext fun x ↦ ?_
    change (if hx : x.1 ∈ pointsOfDimension X k then f ⟨x.1, hx⟩ else 0) = f x
    split_ifs with h; · rfl
    · exact absurd x.2 h
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl
  map_smul' n α := Finsupp.ext fun x ↦ by change (n • α.1) x.1 = n * α.1 x.1; simp

@[simp, grind =] theorem cyclesOfDimensionEquivFinsupp_apply (α : cyclesOfDimension X k)
    (x : pointsOfDimension X k) : cyclesOfDimensionEquivFinsupp X k α x = α.1 x.1 := by rfl

@[simp, grind =] theorem cyclesOfDimensionEquivFinsupp_symm_apply_of_mem
    (f : pointsOfDimension X k →₀ ℤ) {x : X} (hx : x ∈ pointsOfDimension X k) :
    ((cyclesOfDimensionEquivFinsupp X k).symm f : AlgebraicCycle X ℤ) x = f ⟨x, hx⟩ := by
  classical
  change (if h : x ∈ pointsOfDimension X k then f ⟨x, h⟩ else 0) = f ⟨x, hx⟩; split_ifs; rfl

theorem cyclesOfDimensionEquivFinsupp_symm_apply_of_notMem (f : pointsOfDimension X k →₀ ℤ)
    {x : X} (hx : x ∉ pointsOfDimension X k) :
    ((cyclesOfDimensionEquivFinsupp X k).symm f : AlgebraicCycle X ℤ) x = 0 := by
  classical
  change (if h : x ∈ pointsOfDimension X k then f ⟨x, h⟩ else 0) = 0
  exact dite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp] theorem cyclesOfDimensionEquivFinsupp_primeCycle (x : X) (hx : x ∈ pointsOfDimension X k) :
    cyclesOfDimensionEquivFinsupp X k
        ⟨AlgebraicCycle.primeCycle x, AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr hx⟩ =
      Finsupp.single ⟨x, hx⟩ 1 := by
  classical
  refine Finsupp.ext fun y ↦ ?_
  rw [cyclesOfDimensionEquivFinsupp_apply, Finsupp.single_apply]; by_cases hy : y = ⟨x, hx⟩
  · subst hy; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy,
      AlgebraicCycle.primeCycle_apply_of_ne fun h ↦ hy (Subtype.ext h)]

@[simp] theorem cyclesOfDimensionEquivFinsupp_symm_single (x : pointsOfDimension X k) (n : ℤ) :
    (cyclesOfDimensionEquivFinsupp X k).symm (Finsupp.single x n) =
      n • ⟨AlgebraicCycle.primeCycle x.1,
        AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff.mpr x.2⟩ :=
  (cyclesOfDimensionEquivFinsupp X k).injective (by
    rw [LinearEquiv.apply_symm_apply, map_smul, cyclesOfDimensionEquivFinsupp_primeCycle,
      Finsupp.smul_single, smul_eq_mul, mul_one])

/-- The canonical `ℤ`-basis of `Z_k(X)` indexed by `pointsOfDimension X k`. -/
noncomputable def cyclesOfDimensionBasis :
    Module.Basis (pointsOfDimension X k) ℤ (cyclesOfDimension X k) :=
  Module.Basis.ofRepr (cyclesOfDimensionEquivFinsupp X k)

@[simp, grind =] theorem cyclesOfDimensionBasis_repr :
    (cyclesOfDimensionBasis X k).repr = cyclesOfDimensionEquivFinsupp X k := by rfl

@[simp, grind =] theorem cyclesOfDimensionBasis_apply (x : pointsOfDimension X k) :
    (cyclesOfDimensionBasis X k x : AlgebraicCycle X ℤ) = AlgebraicCycle.primeCycle x.1 := by
  have h : cyclesOfDimensionBasis X k x =
      (cyclesOfDimensionEquivFinsupp X k).symm (Finsupp.single x 1) :=
    (cyclesOfDimensionEquivFinsupp X k).injective (by
      rw [LinearEquiv.apply_symm_apply, ← cyclesOfDimensionBasis_repr, Module.Basis.repr_self])
  rw [h, cyclesOfDimensionEquivFinsupp_symm_single, one_smul]

/-- On a quasi-compact scheme `X`, `Z_k(X)` is a free `ℤ`-module. -/
theorem cyclesOfDimension_free : Module.Free ℤ (cyclesOfDimension X k) :=
  Module.Free.of_basis (cyclesOfDimensionBasis X k)
end FreeBasis

section LinearLifts
section ClosedImm
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] {k : ℤ}
/-- The `ℤ`-linear pushforward `i_* : Z_k(Z) →ₗ[ℤ] Z_k(X)` along a closed immersion `i : Z ⟶ X`. -/
noncomputable def cyclesPushforwardLinear : cyclesOfDimension Z k →ₗ[ℤ] cyclesOfDimension X k :=
  (cyclesPushforward i).toIntLinearMap

@[simp, grind =] theorem cyclesPushforwardLinear_apply (α : cyclesOfDimension Z k) :
    cyclesPushforwardLinear i α = cyclesPushforward i α := by rfl

theorem cyclesPushforwardLinear_injective :
    Function.Injective (cyclesPushforwardLinear (k := k) i) := cyclesPushforward_injective
end ClosedImm
@[simp] theorem cyclesPushforwardLinear_id (X : Scheme.{u}) {k : ℤ} :
    cyclesPushforwardLinear (k := k) (𝟙 X) = LinearMap.id := by
  ext α x; simp [coe_cyclesPushforward]

theorem cyclesPushforwardLinear_comp {W Z X : Scheme.{u}} (i : W ⟶ Z) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] {k : ℤ} :
    cyclesPushforwardLinear (k := k) (i ≫ j) =
      (cyclesPushforwardLinear j).comp (cyclesPushforwardLinear i) := by
  ext α x; simp only [cyclesPushforwardLinear_apply, LinearMap.comp_apply, coe_cyclesPushforward]
  exact DFunLike.congr_fun (AlgebraicCycle.map_height_comp_of_isClosedImmersion i j α.1) x

section OverField
variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
/-- The `ℤ`-linear pushforward `f_* : Z_n(X) →ₗ[ℤ] Z_n(Y)` along a quasi-compact `k`-morphism. -/
noncomputable def cyclesMapLinear (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [QuasiCompact f] {n : ℤ} : cyclesOfDimension X n →ₗ[ℤ] cyclesOfDimension Y n :=
  (cyclesMap k f).toIntLinearMap

@[simp, grind =] theorem cyclesMapLinear_apply (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [QuasiCompact f] {n : ℤ} (α : cyclesOfDimension X n) :
    cyclesMapLinear k f α = cyclesMap k f α := by rfl

@[simp] theorem cyclesMapLinear_id {n : ℤ} :
    cyclesMapLinear k (X := X) (n := n) (𝟙 X) = LinearMap.id := by
  ext α x; exact DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun (cyclesMap_id k) α)) x

theorem cyclesMapLinear_comp {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of k))]
    [LocallyOfFiniteType (Z ↘ Spec (.of k))] (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [QuasiCompact f] [QuasiCompact g] {n : ℤ} :
    cyclesMapLinear k (n := n) (f ≫ g) = (cyclesMapLinear k g).comp (cyclesMapLinear k f) := by
  ext α x
  exact DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun (cyclesMap_comp k f g) α)) x
end OverField
end LinearLifts

section Thickening
section Thick
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsThickening i] (k : ℤ)
/-- A thickening `i : Z ⟶ X` induces a `ℤ`-linear isomorphism `Z_k(Z) ≃ₗ[ℤ] Z_k(X)` via `i_*`. -/
noncomputable def cyclesOfDimensionThickeningEquiv :
    cyclesOfDimension Z k ≃ₗ[ℤ] cyclesOfDimension X k where
  __ := cyclesPushforwardLinear (k := k) i
  invFun α :=
    ⟨{ toFun y := α.1 (i y)
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' y _ := by
         obtain ⟨U, hU, hfin⟩ := α.1.supportLocallyFiniteWithinDomain' (i y) (Set.mem_univ _)
         exact ⟨i ⁻¹' U, i.continuous.continuousAt.preimage_mem_nhds hU,
           (hfin.preimage i.isClosedEmbedding.injective.injOn).subset fun _ hz ↦ hz⟩ },
      mem_cyclesOfDimension_iff.mpr fun y hy ↦ by
        simpa only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height] using
          mem_cyclesOfDimension_iff.mp α.2 hy⟩
  left_inv β := Subtype.ext <| by ext y; exact cyclesPushforward_apply β y
  right_inv α := Subtype.ext <| by
    ext x; obtain ⟨y, rfl⟩ := i.surjective x; exact cyclesPushforward_apply _ y

@[simp, grind =] theorem cyclesOfDimensionThickeningEquiv_apply (α : cyclesOfDimension Z k) :
    cyclesOfDimensionThickeningEquiv i k α = cyclesPushforward i α := by rfl

theorem cyclesOfDimensionThickeningEquiv_coe_apply (α : cyclesOfDimension Z k) (y : Z) :
    (cyclesOfDimensionThickeningEquiv i k α : AlgebraicCycle X ℤ) (i y) = α.1 y :=
  cyclesPushforward_apply α y

@[simp, grind =] theorem cyclesOfDimensionThickeningEquiv_symm_coe_apply
    (α : cyclesOfDimension X k) (y : Z) :
    ((cyclesOfDimensionThickeningEquiv i k).symm α : AlgebraicCycle Z ℤ) y = α.1 (i y) := by rfl
end Thick

/-- The canonical closed immersion `X_red ⟶ X` of the reduced induced subscheme is a thickening. -/
theorem isThickening_nilradical_subschemeι (X : Scheme.{u}) :
    IsThickening X.nilradical.subschemeι :=
  (isThickening_iff_ker_le_nilradical X.nilradical.subschemeι).mpr
    (Scheme.IdealSheafData.ker_subschemeι X.nilradical).le

section Reduced
variable (X : Scheme.{u}) (k : ℤ)
/-- Reduction `X_red ⟶ X` induces a canonical isomorphism `Z_k(X_red) ≃ₗ[ℤ] Z_k(X)`. -/
noncomputable def cyclesOfDimensionReducedEquiv :
    cyclesOfDimension X.nilradical.subscheme k ≃ₗ[ℤ] cyclesOfDimension X k :=
  let _ : IsThickening X.nilradical.subschemeι := isThickening_nilradical_subschemeι X
  cyclesOfDimensionThickeningEquiv X.nilradical.subschemeι k

@[simp, grind =] theorem cyclesOfDimensionReducedEquiv_apply
    (α : cyclesOfDimension X.nilradical.subscheme k) :
    cyclesOfDimensionReducedEquiv X k α = cyclesPushforward X.nilradical.subschemeι α := by rfl

@[simp, grind =] theorem cyclesOfDimensionReducedEquiv_symm_coe_apply
    (α : cyclesOfDimension X k) (y : X.nilradical.subscheme) :
    ((cyclesOfDimensionReducedEquiv X k).symm α : AlgebraicCycle X.nilradical.subscheme ℤ) y =
      α.1 (X.nilradical.subschemeι y) := by rfl
end Reduced

section Iso
variable {Z X : Scheme.{u}} (e : Z ≅ X) (k : ℤ)
/-- An isomorphism `e : Z ≅ X` induces a `ℤ`-linear isomorphism `Z_k(Z) ≃ₗ[ℤ] Z_k(X)`. -/
noncomputable def cyclesOfDimensionEquivOfIso :
    cyclesOfDimension Z k ≃ₗ[ℤ] cyclesOfDimension X k := cyclesOfDimensionThickeningEquiv e.hom k

@[simp, grind =] theorem cyclesOfDimensionEquivOfIso_apply (α : cyclesOfDimension Z k) :
    cyclesOfDimensionEquivOfIso e k α = cyclesPushforward e.hom α := by rfl

@[simp] theorem cyclesOfDimensionEquivOfIso_symm_apply (α : cyclesOfDimension X k) :
    (cyclesOfDimensionEquivOfIso e k).symm α = cyclesPushforward e.inv α := by
  apply Subtype.ext; ext z
  have hz : e.inv (e.hom z) = z := by change (e.hom ≫ e.inv) z = z; rw [e.hom_inv_id]; rfl
  change α.1 (e.hom z) = (cyclesPushforward e.inv α).1 z
  conv_rhs => rw [← hz]
  exact (cyclesPushforward_apply α (e.hom z)).symm
end Iso
end Thickening

section FundamentalOfDim
section Fund
variable (Z : Scheme.{u}) [IsLocallyNoetherian Z] {k : ℤ}
  (hdim : ∀ z : Z, coheight z = 0 → z ∈ pointsOfDimension Z k)
/-- The fundamental `k`-cycle `[Z] ∈ Z_k(Z)` of a locally Noetherian scheme `Z` whose
codimension-zero points all have dimension `k`. -/
noncomputable def fundamentalCycleOfDim : cyclesOfDimension Z k :=
  ⟨AlgebraicCycle.fundamentalCycle Z, by
    rw [mem_cyclesOfDimension_iff, AlgebraicCycle.support_fundamentalCycle]; exact hdim⟩

@[simp, grind =] theorem coe_fundamentalCycleOfDim :
    (fundamentalCycleOfDim Z hdim : AlgebraicCycle Z ℤ) = AlgebraicCycle.fundamentalCycle Z :=
  by rfl

theorem fundamentalCycleOfDim_apply (z : Z) :
    (fundamentalCycleOfDim Z hdim : AlgebraicCycle Z ℤ) z = (Z.geometricMultiplicity z : ℤ) := by
  rw [coe_fundamentalCycleOfDim, AlgebraicCycle.fundamentalCycle_apply]
end Fund

/-- Restriction `Z(X) →ₗ[ℤ] Z_k(X)` keeping only coefficients at points of dimension `k`. -/
noncomputable def cycleDimPart (X : Scheme.{u}) (k : ℤ) :
    AlgebraicCycle X ℤ →ₗ[ℤ] cyclesOfDimension X k where
  toFun c :=
    ⟨{ toFun x := by classical exact if x ∈ pointsOfDimension X k then c x else 0
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' z _ := by
         classical
         obtain ⟨t, ht, hfin⟩ := c.supportLocallyFiniteWithinDomain' z (Set.mem_univ _)
         refine ⟨t, ht, hfin.subset fun x ⟨hxt, hx⟩ ↦ ⟨hxt, ?_⟩⟩
         simp only [Function.mem_support, ne_eq] at hx ⊢; split_ifs at hx
         · exact hx
         · exact (hx rfl).elim },
      mem_cyclesOfDimension_iff.mpr fun x hx ↦ by
        classical
        simp only [Function.mem_support, Function.locallyFinsuppWithin.coe_mk, ne_eq] at hx
        by_contra hnot; exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)⟩
  map_add' c₁ c₂ := by
    classical
    refine Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ ?_)
    change (if _ then c₁ x + c₂ x else 0) = (if _ then c₁ x else 0) + (if _ then c₂ x else 0)
    split_ifs <;> simp
  map_smul' n c := by
    classical
    refine Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ ?_)
    change (if _ then n * c x else 0) = n * (if _ then c x else 0); split_ifs <;> simp

@[simp, grind =] theorem cycleDimPart_apply_of_mem {X : Scheme.{u}} {k : ℤ}
    (c : AlgebraicCycle X ℤ) {x : X} (hx : x ∈ pointsOfDimension X k) :
    (cycleDimPart X k c : AlgebraicCycle X ℤ) x = c x := by
  classical
  change (if _ then c x else 0) = c x; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

theorem cycleDimPart_apply_of_notMem {X : Scheme.{u}} {k : ℤ} (c : AlgebraicCycle X ℤ) {x : X}
    (hx : x ∉ pointsOfDimension X k) : (cycleDimPart X k c : AlgebraicCycle X ℤ) x = 0 := by
  classical
  change (if _ then c x else 0) = 0; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

@[simp] theorem cycleDimPart_of_mem {X : Scheme.{u}} {k : ℤ} (α : cyclesOfDimension X k) :
    cycleDimPart X k α.1 = α := by
  apply Subtype.ext; ext x; by_cases hx : x ∈ pointsOfDimension X k
  · exact cycleDimPart_apply_of_mem α.1 hx
  · rw [cycleDimPart_apply_of_notMem α.1 hx]
    symm; by_contra hne; exact hx (mem_cyclesOfDimension_iff.mp α.2 hne)

section ClosedSubscheme
variable {Z X : Scheme.{u}} [IsLocallyNoetherian Z] (i : Z ⟶ X) [IsClosedImmersion i]
section PureDim
variable {k : ℤ} (hdim : ∀ z : Z, coheight z = 0 → z ∈ pointsOfDimension Z k)
/-- The fundamental `k`-cycle `i_* [Z] ∈ Z_k(X)` of a closed subscheme `i : Z ⟶ X` whose
codimension-zero points all have dimension `k`. -/
noncomputable def subschemeCycleOfDim : cyclesOfDimension X k :=
  cyclesPushforward i (fundamentalCycleOfDim Z hdim)

@[simp, grind =] theorem subschemeCycleOfDim_apply (z : Z) :
    (subschemeCycleOfDim i hdim : AlgebraicCycle X ℤ) (i z) = (Z.geometricMultiplicity z : ℤ) := by
  change (cyclesPushforward i (fundamentalCycleOfDim Z hdim)).1 (i z) = _
  rw [cyclesPushforward_apply, fundamentalCycleOfDim_apply]

theorem subschemeCycleOfDim_apply_of_notMem_range {x : X} (hx : x ∉ Set.range i) :
    (subschemeCycleOfDim i hdim : AlgebraicCycle X ℤ) x = 0 :=
  cyclesPushforward_apply_of_notMem_range (fundamentalCycleOfDim Z hdim) hx
end PureDim

/-- The `k`-dimensional fundamental cycle `[Z]_k ∈ Z_k(X)` of any closed subscheme `i : Z ⟶ X`,
recording the `k`-dimensional minimal components of `Z` weighted by Artinian stalk lengths. -/
noncomputable def subschemeCycleDimPart (k : ℤ) : cyclesOfDimension X k :=
  cycleDimPart X k (AlgebraicCycle.map i height height (AlgebraicCycle.fundamentalCycle Z))

/-- Pointwise formula for `subschemeCycleDimPart i k` at `i z`. -/
theorem subschemeCycleDimPart_apply (k : ℤ) (z : Z) [Decidable (z ∈ pointsOfDimension Z k)] :
    (subschemeCycleDimPart i k : AlgebraicCycle X ℤ) (i z) =
      if z ∈ pointsOfDimension Z k then (Z.geometricMultiplicity z : ℤ) else 0 := by
  have hmem : i z ∈ pointsOfDimension X k ↔ z ∈ pointsOfDimension Z k := by
    simp only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height]
  unfold subschemeCycleDimPart; split_ifs with hz
  · rw [cycleDimPart_apply_of_mem _ (hmem.mpr hz),
      AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.fundamentalCycle_apply]
  · exact cycleDimPart_apply_of_notMem _ (mt hmem.mp hz)

/-- At a `k`-dimensional codimension-zero point `z : Z`, `subschemeCycleDimPart i k (i z)` equals
`(Module.length 𝒪_{Z,z} 𝒪_{Z,z}).toNat`. -/
theorem subschemeCycleDimPart_apply_of_mem {k : ℤ} {z : Z} (hz0 : coheight z = 0)
    (hzk : z ∈ pointsOfDimension Z k) :
    (subschemeCycleDimPart i k : AlgebraicCycle X ℤ) (i z) =
      ((Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z)).toNat : ℤ) := by
  classical
  rw [subschemeCycleDimPart_apply, ite_eq_left_iff.mpr fun h ↦ absurd hzk h,
    Scheme.geometricMultiplicity_of_coheight_eq_zero hz0]

/-- Exact Artinian stalk-length formula in `ℕ∞` for `subschemeCycleDimPart i k` at `i z`. -/
theorem coe_subschemeCycleDimPart_apply_eq_length {k : ℤ} {z : Z} (hz0 : coheight z = 0)
    (hzk : z ∈ pointsOfDimension Z k) :
    (((subschemeCycleDimPart i k : AlgebraicCycle X ℤ) (i z)).toNat : ℕ∞) =
      Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) := by
  rw [subschemeCycleDimPart_apply_of_mem i hz0 hzk, Int.toNat_natCast,
    ← Scheme.geometricMultiplicity_of_coheight_eq_zero hz0,
    Scheme.coe_geometricMultiplicity_of_coheight_eq_zero hz0]

theorem subschemeCycleDimPart_apply_of_notMem_range (k : ℤ) {x : X} (hx : x ∉ Set.range i) :
    (subschemeCycleDimPart i k : AlgebraicCycle X ℤ) x = 0 := by
  change (cycleDimPart X k _).1 x = 0; by_cases hxk : x ∈ pointsOfDimension X k
  · rw [cycleDimPart_apply_of_mem _ hxk,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hx]
  · exact cycleDimPart_apply_of_notMem _ hxk

theorem subschemeCycleDimPart_eq_subschemeCycleOfDim {k : ℤ}
    (hdim : ∀ z : Z, coheight z = 0 → z ∈ pointsOfDimension Z k) :
    subschemeCycleDimPart i k = subschemeCycleOfDim i hdim := by
  change cycleDimPart X k _ = _; rw [← coe_fundamentalCycleOfDim Z hdim, ← coe_cyclesPushforward]
  exact cycleDimPart_of_mem (subschemeCycleOfDim i hdim)
end ClosedSubscheme

theorem coe_subschemeCycleOfDim_subschemeι {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) {k : ℤ}
    (hdim : ∀ z : I.subscheme, coheight z = 0 → z ∈ pointsOfDimension I.subscheme k) :
    (subschemeCycleOfDim I.subschemeι hdim : AlgebraicCycle X ℤ) =
      AlgebraicCycle.subschemeCycle I := by
  change (cyclesPushforward I.subschemeι (fundamentalCycleOfDim I.subscheme hdim)).1 = _
  rw [coe_cyclesPushforward, coe_fundamentalCycleOfDim, AlgebraicCycle.subschemeCycle_def]
end FundamentalOfDim
end AlgebraicGeometry.Chow

/-! ### 2. Flat local length multiplication lemmas -/

namespace IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
/-- **Flat local length formula for quotients:**
`ℓ_B(B ⧸ I B) = ℓ_A(A ⧸ I) · ℓ_B(B ⧸ 𝔪_A B)`. -/
theorem length_quotient_map_eq_mul_of_flat (I : Ideal A) :
    Module.length B (B ⧸ I.map (algebraMap A B)) =
      Module.length A (A ⧸ I) * Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  rw [(Ideal.quotMapEquivTensorQuot B (I := I)).length_eq, length_baseChange]

/-- **Flat local length formula for rings:** `ℓ_B(B) = ℓ_A(A) · ℓ_B(B ⧸ 𝔪_A B)`. -/
theorem length_self_eq_mul_fiber_of_flat :
    Module.length B B =
      Module.length A A * Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  have h := length_quotient_map_eq_mul_of_flat (A := A) (B := B) ⊥
  rwa [Ideal.map_bot, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq,
    (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq] at h

/-- Natural-number form of `length_self_eq_mul_fiber_of_flat`. -/
theorem toNat_length_self_eq_mul_fiber_of_flat :
    (Module.length B B).toNat = (Module.length A A).toNat *
      (Module.length B (B ⧸ (maximalIdeal A).map (algebraMap A B))).toNat := by
  rw [length_self_eq_mul_fiber_of_flat (A := A) (B := B), ENat.toNat_mul]
end IsLocalRing

/-! ### 3. Functoriality of flat pullback and fundamental/subscheme-cycle compatibility -/

namespace AlgebraicGeometry.Scheme.Hom
section CompositionAndCoheight
variable {X Y Z : Scheme.{u}}

/-- Along a flat `f : X ⟶ Y` and any `g : Y ⟶ Z`, `x` is maximal in `(f ≫ g) ⁻¹' {(f ≫ g) x}` iff
`x` is maximal in `f ⁻¹' {f x}` and `f x` is maximal in `g ⁻¹' {g (f x)}`. -/
theorem maximal_comp_iff_of_flat (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] (x : X) :
    Maximal (fun z : X ↦ (f ≫ g) z = (f ≫ g) x) x ↔
      Maximal (fun z : X ↦ f z = f x) x ∧ Maximal (fun y : Y ↦ g y = g (f x)) (f x) := by
  refine ⟨fun hfg ↦ ⟨⟨rfl, fun z hfz hxz ↦ hfg.2 (by simp [hfz]) hxz⟩,
      ⟨rfl, fun y hgy hfxy ↦ ?_⟩⟩, fun ⟨hf, hg⟩ ↦ ⟨rfl, fun z hfgz hxz ↦ ?_⟩⟩
  · obtain ⟨z, hzx, rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hfxy)
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp (hfg.2
      (by simpa [Scheme.Hom.comp_apply] using hgy) (Scheme.le_iff_specializes.mpr hzx))).map
        f.continuous)
  · have hfspec : f z ⤳ f x := (Scheme.le_iff_specializes.mp hxz).map f.continuous
    exact hf.2 (hfspec.antisymm (Scheme.le_iff_specializes.mp (hg.2
      (by simpa [Scheme.Hom.comp_apply] using hfgz) (Scheme.le_iff_specializes.mpr hfspec)))).eq hxz

/-- Along a flat `f : X ⟶ Y`, `coheight x = 0` iff `coheight (f x) = 0` and `x` is maximal in
`f ⁻¹' {f x}`. -/
theorem coheight_eq_zero_iff_of_flat (f : X ⟶ Y) [Flat f] (x : X) :
    coheight x = 0 ↔ coheight (f x) = 0 ∧ Maximal (fun z : X ↦ f z = f x) x := by
  simp only [coheight_eq_zero]
  refine ⟨fun hx ↦ ⟨fun y hfxy ↦ ?_, ⟨rfl, fun z _ hxz ↦ hx hxz⟩⟩, fun ⟨hfy, hmax⟩ z hxz ↦ ?_⟩
  · obtain ⟨z, hzx, rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hfxy)
    exact Scheme.le_iff_specializes.mpr
      ((Scheme.le_iff_specializes.mp (hx (Scheme.le_iff_specializes.mpr hzx))).map f.continuous)
  · have hfspec : f z ⤳ f x := (Scheme.le_iff_specializes.mp hxz).map f.continuous
    exact hmax.2 (hfspec.antisymm (Scheme.le_iff_specializes.mp
      (hfy (Scheme.le_iff_specializes.mpr hfspec)))).eq hxz

/-- **Multiplicativity of fiber multiplicities under composition:**
`m_{g ∘ f}(x) = m_f(x) · m_g(f(x))` for flat `f : X ⟶ Y` and locally Noetherian `X`, `Y`. -/
theorem fiberMultiplicity_comp [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] (x : X) :
    (f ≫ g).fiberMultiplicity x = f.fiberMultiplicity x * g.fiberMultiplicity (f x) := by
  by_cases hfg : Maximal (fun z : X ↦ (f ≫ g) z = (f ≫ g) x) x
  · obtain ⟨hf, hg⟩ := (maximal_comp_iff_of_flat f g x).mp hfg
    apply Nat.cast_injective (R := ℕ∞)
    rw [Nat.cast_mul, (f ≫ g).coe_fiberMultiplicity_of_maximal hfg,
      f.coe_fiberMultiplicity_of_maximal hf, g.coe_fiberMultiplicity_of_maximal hg, mul_comm]
    let _ := (f.stalkMap x).hom.toAlgebra; have : IsLocalHom (f.stalkMap x).hom := f.toLRSHom.prop x
    have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    have hid : (g.fiberMaximalIdeal (f x)).map
        (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) =
        (f ≫ g).fiberMaximalIdeal x := by
      rw [fiberMaximalIdeal_def, fiberMaximalIdeal_def, RingHom.algebraMap_toAlgebra,
        Ideal.map_map, ← CommRingCat.hom_comp, ← stalkMap_comp f g x]; rfl
    rw [← hid, f.fiberMaximalIdeal_def]
    exact IsLocalRing.length_quotient_map_eq_mul_of_flat (g.fiberMaximalIdeal (f x))
  · rw [(f ≫ g).fiberMultiplicity_of_not_maximal hfg]
    rcases not_and_or.mp ((maximal_comp_iff_of_flat f g x).not.mp hfg) with hnf | hng
    · rw [f.fiberMultiplicity_of_not_maximal hnf, zero_mul]
    · rw [g.fiberMultiplicity_of_not_maximal hng, mul_zero]

/-- **Geometric multiplicity under a flat morphism:**
`m_f(x) · m_Y(f(x)) = m_X(x)` for flat `f : X ⟶ Y` between locally Noetherian schemes. -/
theorem fiberMultiplicity_mul_geometricMultiplicity_of_flat [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] (x : X) :
    f.fiberMultiplicity x * Y.geometricMultiplicity (f x) = X.geometricMultiplicity x := by
  by_cases hx : coheight x = 0
  · obtain ⟨hfx, hmax⟩ := (coheight_eq_zero_iff_of_flat f x).mp hx
    apply Nat.cast_injective (R := ℕ∞)
    rw [Nat.cast_mul, f.coe_fiberMultiplicity_of_maximal hmax,
      Scheme.coe_geometricMultiplicity_of_coheight_eq_zero hfx,
      Scheme.coe_geometricMultiplicity_of_coheight_eq_zero hx, mul_comm, f.fiberMaximalIdeal_def]
    let _ := (f.stalkMap x).hom.toAlgebra; have : IsLocalHom (f.stalkMap x).hom := f.toLRSHom.prop x
    have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    exact (IsLocalRing.length_self_eq_mul_fiber_of_flat
      (A := Y.presheaf.stalk (f x)) (B := X.presheaf.stalk x)).symm
  · rw [Scheme.geometricMultiplicity_of_coheight_ne_zero hx]
    rcases not_and_or.mp ((coheight_eq_zero_iff_of_flat f x).not.mp hx) with hnfx | hnmax
    · rw [Scheme.geometricMultiplicity_of_coheight_ne_zero hnfx, mul_zero]
    · rw [f.fiberMultiplicity_of_not_maximal hnmax, zero_mul]
end CompositionAndCoheight

section PullbackClosedImmersion
private lemma map_maximalIdeal_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] (hφ : Function.Surjective φ) :
    (IsLocalRing.maximalIdeal R).map φ = IsLocalRing.maximalIdeal S :=
  IsLocalRing.eq_maximalIdeal <| (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ
    (IsLocalRing.maximalIdeal.isMaximal R)).resolve_left (IsLocalRing.map_maximalIdeal_lt_top φ).ne

/-- For a closed immersion `i : Z ⟶ X`, affine open `U ⊆ X`, and `z : Z` with `i z ∈ U`, the
kernel of `i.stalkMap z` is generated by `i.ker(U)`. -/
theorem ker_stalkMap_of_isClosedImmersion_cycles {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {U : X.Opens} (hU : IsAffineOpen U) (z : Z) (hzU : i z ∈ U) :
    RingHom.ker (i.stalkMap z).hom =
      (i.ker.ideal ⟨U, hU⟩).map (X.presheaf.germ U (i z) hzU).hom := by
  have hV : IsAffineOpen (i ⁻¹ᵁ U) := hU.preimage i
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (i z)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨i z, hzU⟩
  let _ : Algebra Γ(Z, i ⁻¹ᵁ U) (Z.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨z, hzU⟩
  have := hU.isLocalization_stalk ⟨i z, hzU⟩; have := hV.isLocalization_stalk ⟨z, hzU⟩
  set φ := (i.app U).hom
  have hkerφ : RingHom.ker φ = i.ker.ideal ⟨U, hU⟩ := (i.ker_apply ⟨U, hU⟩).symm
  set PX := (hU.primeIdealOf ⟨i z, hzU⟩).asIdeal; set PZ := (hV.primeIdealOf ⟨z, hzU⟩).asIdeal
  have hcomm (r : Γ(X, U)) : (i.stalkMap z) (algebraMap Γ(X, U) _ r) =
      algebraMap Γ(Z, i ⁻¹ᵁ U) _ (φ r) := i.germ_stalkMap_apply U z hzU r
  have hcomap : PZ.comap φ = PX := by
    ext r
    have h1 := (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk (i z)) PX r).not
    have h2 := (IsLocalization.AtPrime.isUnit_to_map_iff (Z.presheaf.stalk z) PZ (φ r)).not
    rw [Ideal.mem_comap, ← not_not (a := φ r ∈ PZ), ← Ideal.mem_primeCompl_iff, ← h2,
      ← hcomm r, isUnit_map_iff (i.stalkMap z).hom, h1, Ideal.mem_primeCompl_iff, not_not]
  refine le_antisymm (fun w hw ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_)
  · obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj PX.primeCompl w
    have h0 : algebraMap _ (Z.presheaf.stalk z) (φ r) = 0 := by
      have := congrArg (i.stalkMap z).hom hrs
      rw [map_mul, RingHom.mem_ker.mp hw, zero_mul, hcomm] at this; exact this.symm
    obtain ⟨⟨t', ht'⟩, ht'r⟩ :=
      (IsLocalization.map_eq_zero_iff PZ.primeCompl (Z.presheaf.stalk z) (φ r)).mp h0
    obtain ⟨t, rfl⟩ := i.app_surjective U hU t'
    have htPX : t ∈ PX.primeCompl := by
      rw [Ideal.mem_primeCompl_iff, ← hcomap, Ideal.mem_comap]; exact ht'
    obtain ⟨u, hu⟩ := (IsLocalization.map_units (X.presheaf.stalk (i z))
      (⟨t, htPX⟩ : PX.primeCompl)).mul (IsLocalization.map_units _ s)
    have hw_eq : algebraMap Γ(X, U) (X.presheaf.stalk (i z)) (t * r) = ↑u * w := by
      rw [← hu.symm, ← map_mul, map_mul, map_mul, ← hrs]; ring
    rw [show w = ↑u⁻¹ * algebraMap Γ(X, U) (X.presheaf.stalk (i z)) (t * r) by
      rw [hw_eq, Units.inv_mul_cancel_left]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
      (by rw [← hkerφ, RingHom.mem_ker, map_mul]; exact ht'r))
  · have hφr : φ r = 0 := RingHom.mem_ker.mp (hkerφ.symm ▸ hr)
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (i.stalkMap z) (algebraMap Γ(X, U) _ r) = 0; rw [hcomm r, hφr, map_zero]

private lemma ker_stalkMap_le_fiberMaximalIdeal_of_isPullback {P X Y Z : Scheme.{u}}
    {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y} (i : Z ⟶ Y) [IsClosedImmersion i]
    (H : IsPullback i' g f i) (p : P) :
    RingHom.ker (i'.stalkMap p).hom ≤ f.fiberMaximalIdeal (i' p) := by
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback H.flip ‹_›
  have hfi : f (i' p) = i (g p) := by change (i' ≫ f) p = (g ≫ i) p; rw [H.w]
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (i' p))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show i' p ∈ (f ⁻¹ᵁ V : Set X) from hyV) (f ⁻¹ᵁ V).isOpen
  have hgerm : f.appLE V U hUV ≫ X.presheaf.germ U (i' p) hxU =
      Y.presheaf.germ V (f (i' p)) hyV ≫ f.stalkMap (i' p) := by
    simp only [Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap f V (i' p) hyV).symm
  rw [ker_stalkMap_of_isClosedImmersion_cycles i' hU p hxU,
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback i H,
    Scheme.IdealSheafData.ideal_comap_of_le i.ker f ⟨V, hV⟩ ⟨U, hU⟩ hUV,
    Ideal.map_map, ← CommRingCat.hom_comp, hgerm, CommRingCat.hom_comp, ← Ideal.map_map,
    fiberMaximalIdeal_def]
  refine Ideal.map_mono (IsLocalRing.le_maximalIdeal fun htop ↦ ?_)
  have hgs : Y.presheaf.germ V (f (i' p)) hyV ≫
      (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)).hom =
      Y.presheaf.germ V (i (g p)) (hfi ▸ hyV) := by
    rw [TopCat.Presheaf.stalkCongr_hom]; exact Y.presheaf.germ_stalkSpecializes hyV _
  have hst : ((i.ker.ideal ⟨V, hV⟩).map (Y.presheaf.germ V (f (i' p)) hyV).hom).map
      (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)).hom.hom =
      RingHom.ker (i.stalkMap (g p)).hom := by
    rw [ker_stalkMap_of_isClosedImmersion_cycles i hV (g p) (hfi ▸ hyV), Ideal.map_map,
      ← CommRingCat.hom_comp, hgs]
  exact RingHom.ker_ne_top (i.stalkMap (g p)).hom (by rw [← hst, htop, Ideal.map_top])

/-- **Base-change invariance of fiber multiplicity along a closed immersion:** for a Cartesian
square `IsPullback i' g f i` with `i : Z ⟶ Y` a closed immersion, `m_f(i'(p)) = m_g(p)`. -/
theorem fiberMultiplicity_of_isPullback_isClosedImmersion {P X Y Z : Scheme.{u}}
    {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y} (i : Z ⟶ Y) [IsClosedImmersion i]
    (H : IsPullback i' g f i) (p : P) : f.fiberMultiplicity (i' p) = g.fiberMultiplicity p := by
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback H.flip ‹_›
  have hfi : f (i' p) = i (g p) := by change (i' ≫ f) p = (g ≫ i) p; rw [H.w]
  have hmax_iff : Maximal (fun x : X ↦ f x = f (i' p)) (i' p) ↔
      Maximal (fun q : P ↦ g q = g p) p := by
    refine ⟨fun ⟨_, hX⟩ ↦ ⟨rfl, fun q hgq hpq ↦ ?_⟩, fun ⟨_, hP⟩ ↦ ⟨rfl, fun x hfx hpx ↦ ?_⟩⟩
    · have hfq : f (i' q) = f (i' p) := by
        change (i' ≫ f) q = _; rw [H.w, Scheme.Hom.comp_apply, hgq, ← hfi]
      exact Scheme.le_iff_specializes.mpr (i'.isClosedEmbedding.isEmbedding.specializes_iff.mp
        (Scheme.le_iff_specializes.mp (hX hfq (Scheme.le_iff_specializes.mpr
          ((Scheme.le_iff_specializes.mp hpq).map i'.continuous)))))
    · obtain ⟨q₀, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback x (g p) (hfx.trans hfi)
      have hxq : i' (H.isoPullback.inv q₀) = x :=
        (congrArg (fun h ↦ h q₀) H.isoPullback_inv_fst).trans hq1
      have hgq : g (H.isoPullback.inv q₀) = g p :=
        (congrArg (fun h ↦ h q₀) H.isoPullback_inv_snd).trans hq2
      subst hxq
      exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp (hP hgq
        (Scheme.le_iff_specializes.mpr (i'.isClosedEmbedding.isEmbedding.specializes_iff.mp
          (Scheme.le_iff_specializes.mp hpx))))).map i'.continuous)
  have hker_le := ker_stalkMap_le_fiberMaximalIdeal_of_isPullback i H p
  have hmap_fib : (f.fiberMaximalIdeal (i' p)).map (i'.stalkMap p).hom = g.fiberMaximalIdeal p := by
    have hst : (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)).inv ≫
        (f.stalkMap (i' p) ≫ i'.stalkMap p) = i.stalkMap (g p) ≫ g.stalkMap p := by
      rw [← stalkMap_comp i' f p, ← stalkMap_comp g i p,
        stalkMap_congr_hom (i' ≫ f) (g ≫ i) H.w p]
      exact Iso.inv_hom_id_assoc (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)) _
    let e := (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)).symm.commRingCatIsoToRingEquiv
    have : IsLocalHom e.toRingHom := ⟨fun _ ha ↦ by simpa using ha.map e.symm.toRingHom⟩
    have he : e.toRingHom = (Y.presheaf.stalkCongr (Inseparable.of_eq hfi)).inv.hom := rfl
    simp only [fiberMaximalIdeal_def,
      ← map_maximalIdeal_of_surjective (i.stalkMap (g p)).hom (i.stalkMap_surjective (g p)),
      ← map_maximalIdeal_of_surjective e.toRingHom e.surjective, Ideal.map_map,
      ← CommRingCat.hom_comp, he, Category.assoc, hst]
  let π : X.presheaf.stalk (i' p) →+* P.presheaf.stalk p ⧸ g.fiberMaximalIdeal p :=
    (Ideal.Quotient.mk (g.fiberMaximalIdeal p)).comp (i'.stalkMap p).hom
  have hπ_ker : RingHom.ker π = f.fiberMaximalIdeal (i' p) := by
    refine le_antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    · obtain ⟨b', hb', hbb'⟩ := (Ideal.mem_map_iff_of_surjective _ (i'.stalkMap_surjective p)).mp
        (hmap_fib.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp hb)
      simpa using (f.fiberMaximalIdeal (i' p)).add_mem
        (hker_le (x := b - b') (by rw [RingHom.mem_ker, map_sub, hbb', sub_self])) hb'
    · rw [RingHom.mem_ker]; change Ideal.Quotient.mk _ ((i'.stalkMap p).hom b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_fib]; exact Ideal.mem_map_of_mem _ hb
  let eRing := RingHom.quotientKerEquivOfSurjective (f := π)
    (Ideal.Quotient.mk_surjective.comp (i'.stalkMap_surjective p))
  have : RingHomSurjective (i'.stalkMap p).hom := ⟨i'.stalkMap_surjective p⟩
  let lmap : (X.presheaf.stalk (i' p) ⧸ RingHom.ker π) →ₛₗ[(i'.stalkMap p).hom]
      (P.presheaf.stalk p ⧸ g.fiberMaximalIdeal p) :=
    { toFun := eRing, map_add' := eRing.map_add, map_smul' := fun r q ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
        change eRing (Ideal.Quotient.mk _ (r * b)) = _
        rw [map_mul, map_mul, RingHom.quotientKerEquivOfSurjective_apply_mk]; rfl }
  have hlen : Module.length (X.presheaf.stalk (i' p))
      (X.presheaf.stalk (i' p) ⧸ f.fiberMaximalIdeal (i' p)) =
      Module.length (P.presheaf.stalk p) (P.presheaf.stalk p ⧸ g.fiberMaximalIdeal p) := by
    rw [← hπ_ker]; exact LinearMap.length_eq_of_bijective lmap eRing.bijective
  by_cases hm : Maximal (fun q : P ↦ g q = g p) p
  · rw [f.fiberMultiplicity_of_maximal (hmax_iff.mpr hm), g.fiberMultiplicity_of_maximal hm, hlen]
  · rw [f.fiberMultiplicity_of_not_maximal (fun h ↦ hm (hmax_iff.mp h)),
      g.fiberMultiplicity_of_not_maximal hm]
end PullbackClosedImmersion
end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.AlgebraicCycle
variable {X Y Z : Scheme.{u}}

/-- **Contravariant functoriality of flat pullback:** `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem flatPullback_comp [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {R : Type*}
    [AddCommMonoid R] (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] :
    flatPullback (R := R) (f ≫ g) = (flatPullback f).comp (flatPullback g) := by
  ext c x; simp [Scheme.Hom.fiberMultiplicity_comp, mul_nsmul']

theorem flatPullback_comp_apply [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {R : Type*}
    [AddCommMonoid R] (f : X ⟶ Y) (g : Y ⟶ Z) [Flat f] (c : AlgebraicCycle Z R) :
    flatPullback (f ≫ g) c = flatPullback f (flatPullback g c) :=
  DFunLike.congr_fun (flatPullback_comp f g) c

/-- **Flat pullback of fundamental cycles:** `f^* [Y] = [X]` for flat `f : X ⟶ Y`. -/
@[simp] theorem flatPullback_fundamentalCycle [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] : flatPullback f (fundamentalCycle Y) = fundamentalCycle X := by
  ext x; rw [flatPullback_apply, fundamentalCycle_apply, fundamentalCycle_apply, nsmul_eq_mul,
    ← Nat.cast_mul, Scheme.Hom.fiberMultiplicity_mul_geometricMultiplicity_of_flat f x]

/-- **Base-change formula `f^* (i_* c) = i'_* (g^* c)`** for a Cartesian square with closed
immersion `i : Z ⟶ Y` and locally Noetherian `X`. -/
theorem flatPullback_map_height_of_isPullback_isClosedImmersion {P : Scheme.{u}}
    [IsLocallyNoetherian X] {R : Type*} [Semiring R] {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y}
    (i : Z ⟶ Y) [IsClosedImmersion i] (H : IsPullback i' g f i) (c : AlgebraicCycle Z R) :
    have : IsClosedImmersion i' := MorphismProperty.of_isPullback H.flip ‹_›
    have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian i'
    flatPullback f (map i height height c) = map i' height height (flatPullback g c) := by
  have : IsClosedImmersion i' := MorphismProperty.of_isPullback H.flip ‹_›
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian i'
  ext x; by_cases hx : x ∈ Set.range i'
  · obtain ⟨p, rfl⟩ := hx
    have hfi : f (i' p) = i (g p) := by change (i' ≫ f) p = (g ≫ i) p; rw [H.w]
    rw [flatPullback_apply, hfi, map_height_apply_of_isClosedImmersion,
      map_height_apply_of_isClosedImmersion, flatPullback_apply,
      Scheme.Hom.fiberMultiplicity_of_isPullback_isClosedImmersion i H p]
  · rw [map_apply_eq_zero_of_notMem_range _ _ _ _ hx, flatPullback_apply]
    have hfx : f x ∉ Set.range i := by
      rintro ⟨z, hz⟩; obtain ⟨p₀, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback x z hz.symm
      exact hx ⟨H.isoPullback.inv p₀, (congrArg (fun h ↦ h p₀) H.isoPullback_inv_fst).trans hp1⟩
    rw [map_apply_eq_zero_of_notMem_range _ _ _ _ hfx, smul_zero]

/-- **Flat pullback of closed-subscheme cycles:** `f^* [V(I)]_Y = [V(f^* I)]_X`. -/
@[simp] theorem flatPullback_subschemeCycle [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] (I : Y.IdealSheafData) :
    flatPullback f (subschemeCycle I) = subschemeCycle (I.comap f) := by
  let g := Scheme.IdealSheafData.subschemeMap (I.comap f) I f (I.le_map_comap f)
  have hsq : IsPullback (I.comap f).subschemeι g f I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [g]) (by simp)
  have : Flat g := MorphismProperty.of_isPullback hsq ‹_›
  rw [subschemeCycle_def, flatPullback_map_height_of_isPullback_isClosedImmersion I.subschemeι hsq,
    flatPullback_fundamentalCycle g, subschemeCycle_def]

/-- Pullback-square form of `flatPullback_subschemeCycle` for `IsPullback i' g f i`. -/
theorem flatPullback_subschemeCycle_ker_of_isPullback {P : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {i' : P ⟶ X} {g : P ⟶ Z} {f : X ⟶ Y}
    (i : Z ⟶ Y) [IsClosedImmersion i] [Flat f] (H : IsPullback i' g f i) :
    flatPullback f (subschemeCycle i.ker) = subschemeCycle i'.ker := by
  rw [flatPullback_subschemeCycle f i.ker, Scheme.IdealSheafData.ker_eq_comap_of_isPullback i H]

/-- Pullback-projection form: `f^* [V(ker i)]_Y = [V(ker (pullback.snd i f))]_X`. -/
theorem flatPullback_subschemeCycle_ker_pullback_snd [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] (i : Z ⟶ Y) [IsClosedImmersion i] :
    flatPullback f (subschemeCycle i.ker) = subschemeCycle (pullback.snd i f).ker :=
  flatPullback_subschemeCycle_ker_of_isPullback i (IsPullback.of_hasPullback i f).flip
end AlgebraicGeometry.AlgebraicCycle

namespace AlgebraicGeometry.Chow
section GradedFlatPullback
variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

section MapDef
variable (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f]
  {m : ℤ}
/-- The `ℤ`-linear graded flat pullback `f^* : Z_m(Y) →ₗ[ℤ] Z_{m+d}(X)` over `Spec k`. -/
noncomputable def cyclesFlatPullbackLinear :
    cyclesOfDimension Y m →ₗ[ℤ] cyclesOfDimension X (m + d) :=
  (cyclesFlatPullback k d f).toIntLinearMap

@[simp, grind =] theorem cyclesFlatPullbackLinear_apply (α : cyclesOfDimension Y m) :
    cyclesFlatPullbackLinear k d f α = cyclesFlatPullback k d f α := by rfl

theorem coe_cyclesFlatPullbackLinear [IsLocallyNoetherian X] (α : cyclesOfDimension Y m) :
    (cyclesFlatPullbackLinear k d f α : AlgebraicCycle X ℤ) =
      AlgebraicCycle.flatPullback f α.1 := by
  rw [cyclesFlatPullbackLinear_apply, coe_cyclesFlatPullback]
end MapDef

theorem coe_cyclesFlatPullback_id {m : ℤ} (α : cyclesOfDimension X m) :
    (cyclesFlatPullback k 0 (𝟙 X) α : AlgebraicCycle X ℤ) = α.1 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [coe_cyclesFlatPullback, AlgebraicCycle.flatPullback_id]; rfl

/-- Graded flat pullback along `𝟙 X` equals the canonical reindexing `Z_m(X) →ₗ[ℤ] Z_{m+0}(X)`. -/
theorem cyclesFlatPullback_id {m : ℤ} :
    cyclesFlatPullbackLinear k (X := X) (m := m) 0 (𝟙 X) =
      (cyclesOfDimensionCongr (by omega : m = m + (0 : ℕ))).toLinearMap := by
  ext α x; exact DFunLike.congr_fun (coe_cyclesFlatPullback_id k α) x

section Comp
variable {Z : Scheme.{u}} [Scheme.Over Z (Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))] (d₁ d₂ : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z)
  [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))] [Flat f]
  [PureRelativeDimension d₁ f] [PureRelativeDimension d₂ g]
  [PureRelativeDimension (d₁ + d₂) (f ≫ g)] {m : ℤ}
theorem coe_cyclesFlatPullback_comp (α : cyclesOfDimension Z m) :
    (cyclesFlatPullback k (d₁ + d₂) (f ≫ g) α : AlgebraicCycle X ℤ) =
      (cyclesFlatPullback k d₁ f (cyclesFlatPullback k d₂ g α)).1 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  rw [coe_cyclesFlatPullback, coe_cyclesFlatPullback, coe_cyclesFlatPullback,
    AlgebraicCycle.flatPullback_comp_apply]

/-- **Functoriality of graded flat pullback** along composable pure-relative-dimension morphisms
with `f` flat, modulo `(m + d₂) + d₁ = m + (d₁ + d₂)`. -/
theorem cyclesFlatPullback_comp :
    cyclesFlatPullbackLinear k (m := m) (d₁ + d₂) (f ≫ g) =
      (cyclesOfDimensionCongr (by omega : (m + d₂) + d₁ = m + ↑(d₁ + d₂))).toLinearMap.comp
        ((cyclesFlatPullbackLinear k d₁ f).comp (cyclesFlatPullbackLinear k d₂ g)) := by
  ext α x; exact DFunLike.congr_fun (coe_cyclesFlatPullback_comp k d₁ d₂ f g α) x
end Comp
end GradedFlatPullback

/-! ### 4. Non-degenerate witnesses on `Spec(K[ε])` and `Spec(K[T])` -/

/-- Every point of a subsingleton scheme has dimension `0`. -/
theorem mem_pointsOfDimension_zero_of_subsingleton {X : Scheme.{u}} [Subsingleton X] (z : X) :
    z ∈ pointsOfDimension X 0 :=
  mem_pointsOfDimension.mpr ⟨0, height_eq_zero.mpr fun y _ ↦ (Subsingleton.elim z y).le, rfl⟩

section DualNumberWitness
variable (K : Type u) [Field K]

/-- The closed section `Spec K ⟶ Spec (DualNumber K)` dual to `a + b ε ↦ a`. -/
noncomputable def specDualNumberSection : Spec (.of K) ⟶ Spec (.of (DualNumber K)) :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)

/-- `specDualNumberSection K : Spec K ⟶ Spec (DualNumber K)` is a first-order thickening. -/
theorem isFirstOrderThickening_specDualNumberSection :
    IsFirstOrderThickening (specDualNumberSection K) := by
  change IsFirstOrderThickening
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom))
  rw [IsFirstOrderThickening.SpecMap_iff _ (fun a ↦ ⟨TrivSqZeroExt.inl a, rfl⟩)]
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
  rw [RingHom.mem_ker] at hx hy; change x.fst = 0 at hx; change y.fst = 0 at hy
  rw [Ideal.mem_bot]; ext <;> simp [hx, hy]

/-- Thickening equivalence `Z_0(Spec K) ≃ₗ[ℤ] Z_0(Spec (DualNumber K))`. -/
noncomputable def cyclesOfDimensionSpecDualNumberEquiv :
    cyclesOfDimension (Spec (.of K)) 0 ≃ₗ[ℤ] cyclesOfDimension (Spec (.of (DualNumber K))) 0 :=
  let _ : IsFirstOrderThickening (specDualNumberSection K) :=
    isFirstOrderThickening_specDualNumberSection K
  cyclesOfDimensionThickeningEquiv (specDualNumberSection K) 0

/-- Over any field `K`, `[Spec (DualNumber K)]_0 = 2 • s_*[Spec K]_0 ≠ s_*[Spec K]_0`. -/
theorem fundamentalCycleOfDim_spec_dualNumber_eq_two_smul :
    let h0 := fun {X : Scheme.{u}} [Subsingleton X] (z : X) (_ : coheight z = 0) ↦
      mem_pointsOfDimension_zero_of_subsingleton z
    fundamentalCycleOfDim (Spec (.of (DualNumber K))) h0 =
        (2 : ℤ) • cyclesOfDimensionSpecDualNumberEquiv K
          (fundamentalCycleOfDim (Spec (.of K)) h0) ∧
      fundamentalCycleOfDim (Spec (.of (DualNumber K))) h0 ≠
        cyclesOfDimensionSpecDualNumberEquiv K (fundamentalCycleOfDim (Spec (.of K)) h0) := by
  intro h0
  have hval : (cyclesOfDimensionSpecDualNumberEquiv K
      (fundamentalCycleOfDim (Spec (.of K)) h0)).1 default = 1 := by
    let _ := isFirstOrderThickening_specDualNumberSection K
    rw [← Unique.eq_default (specDualNumberSection K default)]
    change (cyclesOfDimensionThickeningEquiv (specDualNumberSection K) 0 _).1
      (specDualNumberSection K default) = 1
    rw [cyclesOfDimensionThickeningEquiv_coe_apply, fundamentalCycleOfDim_apply,
      Scheme.geometricMultiplicity_eq_one_of_coheight_eq_zero
        (coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y _).le)]; rfl
  have heq : fundamentalCycleOfDim (Spec (.of (DualNumber K))) h0 =
      (2 : ℤ) • cyclesOfDimensionSpecDualNumberEquiv K
        (fundamentalCycleOfDim (Spec (.of K)) h0) := by
    apply Subtype.ext; ext x
    rw [Unique.eq_default x, fundamentalCycleOfDim_apply,
      Scheme.geometricMultiplicity_spec_dualNumber]; simp [hval]
  refine ⟨heq, fun hne ↦ ?_⟩
  have h1 := congrArg (fun α : cyclesOfDimension (Spec (.of (DualNumber K))) 0 ↦ α.1 default)
    (heq.symm.trans hne)
  simp [hval] at h1

/-- Pulling back `[Spec K]` along `Spec (DualNumber K) ⟶ Spec K` produces `2 • [z_0]`. -/
theorem flatPullback_fundamentalCycle_specDualNumberProj :
    AlgebraicCycle.flatPullback (specDualNumberProj K)
        (AlgebraicCycle.fundamentalCycle (Spec (.of K))) =
      (2 : ℤ) • AlgebraicCycle.primeCycle default := by
  rw [AlgebraicCycle.flatPullback_fundamentalCycle, AlgebraicCycle.fundamentalCycle_spec_dualNumber]
end DualNumberWitness

section AffineLineWitness
open scoped Polynomial
variable (K : Type u) [Field K]

private theorem spec_polynomial_genericPoint_asIdeal :
    (genericPoint (Spec (.of K[X])) : PrimeSpectrum K[X]).asIdeal = ⊥ :=
  le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr
    (genericPoint_specializes (⊥ : PrimeSpectrum K[X])))

private theorem spec_polynomial_asIdeal_ne_bot (x : Spec (.of K[X]))
    (hx : x ≠ genericPoint (Spec (.of K[X]))) : (x : PrimeSpectrum K[X]).asIdeal ≠ ⊥ := fun hbot ↦
  hx (PrimeSpectrum.ext (hbot.trans (spec_polynomial_genericPoint_asIdeal K).symm))

private theorem spec_polynomial_height_of_ne_bot (x : Spec (.of K[X]))
    (hx : (x : PrimeSpectrum K[X]).asIdeal ≠ ⊥) : height x = 0 :=
  height_eq_zero.mpr fun y hy ↦ le_of_eq <| PrimeSpectrum.ext <|
    ((x : PrimeSpectrum K[X]).isPrime.isMaximal hx).eq_of_le (y : PrimeSpectrum K[X]).isPrime.ne_top
      ((PrimeSpectrum.le_iff_specializes (x : PrimeSpectrum K[X]) (y : PrimeSpectrum K[X])).mpr
        (Scheme.le_iff_specializes.mp hy))

private theorem spec_polynomial_height_genericPoint :
    height (genericPoint (Spec (.of K[X]))) = 1 := by
  let x₁ : Spec (.of K[X]) := (⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := K))).mpr Polynomial.prime_X⟩ :
      PrimeSpectrum K[X])
  have hx₁ne : (x₁ : PrimeSpectrum K[X]).asIdeal ≠ ⊥ := fun h ↦
    Polynomial.X_ne_zero (R := K)
      (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self Polynomial.X))
  have hx₁lt : x₁ < genericPoint (Spec (.of K[X])) := lt_iff_le_not_ge.mpr
    ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes x₁), fun hge ↦ hx₁ne <|
      le_bot_iff.mp <| (show (x₁ : PrimeSpectrum K[X]).asIdeal ≤ _ from
        (PrimeSpectrum.le_iff_specializes (x₁ : PrimeSpectrum K[X]) _).mpr
          (Scheme.le_iff_specializes.mp hge)).trans_eq (spec_polynomial_genericPoint_asIdeal K)⟩
  refine le_antisymm (height_le_iff.mpr fun l _ ↦ by
    by_contra hgt
    have hlen : 2 ≤ l.length := by
      have : (1 : ℕ∞) < (l.length : ℕ∞) := lt_of_not_ge hgt; exact_mod_cast this
    have h01 : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : l ⟨1, by omega⟩ < l ⟨2, by omega⟩ := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h1ne : (l ⟨1, by omega⟩ : PrimeSpectrum K[X]).asIdeal ≠ ⊥ := fun hbot ↦ by
      have hle : (l ⟨2, by omega⟩ : PrimeSpectrum K[X]).asIdeal ≤ _ :=
        (PrimeSpectrum.le_iff_specializes _ _).mpr (Scheme.le_iff_specializes.mp h12.le)
      exact h12.ne (PrimeSpectrum.ext ((le_bot_iff.mp (hle.trans_eq hbot)).trans hbot.symm)).symm
    exact h01.not_ge (height_eq_zero.mp (spec_polynomial_height_of_ne_bot K _ h1ne) h01.le))
    (by
      have h0 : height x₁ = 0 := spec_polynomial_height_of_ne_bot K x₁ hx₁ne
      have hlt : (0 : ℕ∞) < height (genericPoint (Spec (.of K[X]))) :=
        h0 ▸ height_strictMono hx₁lt (by rw [h0]; simp)
      cases h : height (genericPoint (Spec (.of K[X]))) with
      | top => exact le_top
      | coe n => rw [h] at hlt; exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))

/-- The `1`-dimensional points of `Spec(K[T])` consist solely of its generic point. -/
theorem pointsOfDimension_spec_polynomial_one :
    pointsOfDimension (Spec (.of K[X])) 1 = {genericPoint (Spec (.of K[X]))} := by
  ext x; simp only [mem_pointsOfDimension, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, hn, hn1⟩ ↦ ?_, fun hx ↦ ⟨1, hx ▸ spec_polynomial_height_genericPoint K, rfl⟩⟩
  by_contra hne
  rw [spec_polynomial_height_of_ne_bot K x (spec_polynomial_asIdeal_ne_bot K x hne)] at hn
  have : n = 0 := by exact_mod_cast hn.symm
  omega

/-- The `0`-dimensional points of `Spec(K[T])` are precisely its non-generic (closed) points. -/
theorem pointsOfDimension_spec_polynomial_zero :
    pointsOfDimension (Spec (.of K[X])) 0 = {x | x ≠ genericPoint (Spec (.of K[X]))} := by
  ext x; simp only [mem_pointsOfDimension, Set.mem_ofPred_eq]
  refine ⟨fun ⟨n, hn, hn0⟩ hEq ↦ ?_, fun hne ↦ ⟨0, spec_polynomial_height_of_ne_bot K x
    (spec_polynomial_asIdeal_ne_bot K x hne), rfl⟩⟩
  subst hEq; rw [spec_polynomial_height_genericPoint K] at hn
  have : n = 1 := by exact_mod_cast hn.symm
  omega

/-- On `Spec(K[T])`, the `1`-cycle group `Z_1(Spec K[T])` is free of rank `1`. -/
theorem finrank_cyclesOfDimension_spec_polynomial_one :
    Module.finrank ℤ (cyclesOfDimension (Spec (.of K[X])) 1) = 1 := by
  let e : pointsOfDimension (Spec (.of K[X])) 1 ≃ Unit :=
    { toFun _ := ()
      invFun _ := ⟨genericPoint (Spec (.of K[X])),
        (pointsOfDimension_spec_polynomial_one K).symm ▸ Set.mem_singleton _⟩
      left_inv x := Subtype.ext (Set.mem_singleton_iff.mp
        (pointsOfDimension_spec_polynomial_one K ▸ x.2)).symm
      right_inv _ := rfl }
  let _ : Fintype (pointsOfDimension (Spec (.of K[X])) 1) := Fintype.ofEquiv Unit e.symm
  rw [Module.finrank_eq_card_basis (cyclesOfDimensionBasis (Spec (.of K[X])) 1),
    Fintype.card_congr e, Fintype.card_unit]

/-- Over every field `K`, `Spec(K[T])` has infinitely many `0`-dimensional points. -/
theorem infinite_pointsOfDimension_spec_polynomial_zero :
    (pointsOfDimension (Spec (.of K[X])) 0).Infinite := by
  intro hfin; let _ : Fintype (pointsOfDimension (Spec (.of K[X])) 0) := hfin.fintype
  have hgen : ∀ x : pointsOfDimension (Spec (.of K[X])) 0,
      ∃ p : K[X], p ≠ 0 ∧ (x.1 : PrimeSpectrum K[X]).asIdeal = Ideal.span {p} := fun x ↦ by
    obtain ⟨p, hp⟩ := IsPrincipalIdealRing.principal (x.1 : PrimeSpectrum K[X]).asIdeal
    have hx0 : x.1 ≠ genericPoint (Spec (.of K[X])) := by
      simpa [pointsOfDimension_spec_polynomial_zero] using x.2
    exact ⟨p, fun h0 ↦ spec_polynomial_asIdeal_ne_bot K x.1 hx0 (by simpa [h0] using hp), hp⟩
  choose p hp0 hpSpan using hgen
  let P : K[X] := Polynomial.X * ∏ x : pointsOfDimension (Spec (.of K[X])) 0, p x
  have hPdeg : 0 < P.natDegree := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ hp0 x), Polynomial.natDegree_X]; omega
  obtain ⟨q, hqirr, hqdvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos (f := P + 1)
    (by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hPdeg)]; exact hPdeg)
  have hqprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr
  let xq : Spec (.of K[X]) :=
    (⟨Ideal.span {q}, (Ideal.span_singleton_prime hqprime.ne_zero).mpr hqprime⟩ :
      PrimeSpectrum K[X])
  have hxq0 : xq ∈ pointsOfDimension (Spec (.of K[X])) 0 := by
    rw [pointsOfDimension_spec_polynomial_zero]; intro heq
    have hspan : Ideal.span ({q} : Set K[X]) = ⊥ := by
      simpa [xq] using (congrArg PrimeSpectrum.asIdeal heq).trans
        (spec_polynomial_genericPoint_asIdeal K)
    exact hqprime.ne_zero (Ideal.mem_bot.mp (hspan ▸ Ideal.mem_span_singleton_self q))
  let xq' : pointsOfDimension (Spec (.of K[X])) 0 := ⟨xq, hxq0⟩
  have hq_dvd_px : q ∣ p xq' := Ideal.mem_span_singleton.mp <| by
    have hsp := hpSpan xq'; change Ideal.span ({q} : Set K[X]) = Ideal.span {p xq'} at hsp
    rw [hsp]; exact Ideal.mem_span_singleton_self _
  have hqP : q ∣ P := dvd_mul_of_dvd_right
    (dvd_trans hq_dvd_px (Finset.dvd_prod_of_mem p (Finset.mem_univ xq'))) Polynomial.X
  exact hqirr.not_isUnit (isUnit_of_dvd_one (by simpa [P] using dvd_sub hqdvd hqP))

/-- Over every field `K`, the zero-cycle group `Z_0(Spec K[T])` is infinite. -/
theorem infinite_cyclesOfDimension_spec_polynomial_zero :
    Infinite (cyclesOfDimension (Spec (.of K[X])) 0) := by
  have : Infinite (pointsOfDimension (Spec (.of K[X])) 0) :=
    (infinite_pointsOfDimension_spec_polynomial_zero K).to_subtype
  exact Infinite.of_injective (cyclesOfDimensionBasis (Spec (.of K[X])) 0)
    (cyclesOfDimensionBasis (Spec (.of K[X])) 0).injective
end AffineLineWitness
end AlgebraicGeometry.Chow
