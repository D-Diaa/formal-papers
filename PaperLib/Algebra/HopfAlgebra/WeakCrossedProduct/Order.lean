module

public import PaperLib.Algebra.HopfAlgebra.WeakCrossedProduct.Basic
public import PaperLib.RingTheory.IntegralOrder.RightOrder
public import PaperLib.RingTheory.OreLocalization.ConductorIdeal
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.SimpleRing.Basic

import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.RingTheory.Jacobson.Finite
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Weak Crossed-Product Orders, Unit Inertial Subgroups, and Non-Hereditariness

Let `G` be a group or monoid acting on a commutative `K`-algebra ring `L` over `R`
(`[IsScalarTower R K L] [SMulCommClass G K L]`). This module develops unit inertial subgroups,
weak crossed-product `R`-orders `Λ_f = ⨁_{σ ∈ G} S u_σ`, Jacobson-multiplier rigidity and
non-hereditariness criteria for finite `R`-algebras over Noetherian domains, and an explicit
`ℤ_{(2)}`-order over `ℚ` that is neither left nor right hereditary.

## Main definitions

* `PaperLib.Algebra.WeakTwoCocycle.unitInertialSubgroup`,
  `PaperLib.Algebra.WeakTwoCocycle.unitInertialSubgroupIn`: unit and relative unit inertial
  subgroups of a normalized weak `2`-cocycle.
* `PaperLib.Algebra.WeakCrossedProduct.weakCrossedProductOrder`,
  `PaperLib.Algebra.WeakCrossedProduct.equivFinsuppOrder`: weak crossed-product `R`-order and its
  coordinate `R`-linear equivalence with `G →₀ S`.
* `PaperLib.Subalgebra.jacobsonSubmodule`: image of `Ring.jacobson Λ` inside the ambient algebra.
* `PaperLib.Algebra.WeakCrossedProduct.twoLocalCocycle`, `twoLocalOrder`,
  `twoLocalOrderQuotientJacobsonEquiv`, `twoLocalMultiplier`: explicit `ℤ_{(2)}`-order witness.

## Main results

* `PaperLib.Algebra.WeakCrossedProduct.isUnit_mk_basis_weakCrossedProductOrder_iff`,
  `isOrder_weakCrossedProductOrder`, `isOrder_weakCrossedProductOrder_integralClosure`: basis units
  and `R`-order criteria for weak crossed-product orders.
* `PaperLib.Subalgebra.leftOrder_jacobsonSubmodule_eq_self_of_isHereditary`,
  `not_isHereditary_of_leftOrder_jacobsonSubmodule`,
  `not_isHereditary_of_local_of_leftOrder_jacobsonSubmodule`,
  `rightOrder_jacobsonSubmodule_eq_self_of_isRightHereditaryRing`,
  `not_isRightHereditaryRing_of_rightOrder_jacobsonSubmodule`,
  `not_isRightHereditaryRing_of_local_of_rightOrder_jacobsonSubmodule`: Jacobson-multiplier
  rigidity and left/right non-hereditariness criteria.
* `PaperLib.Algebra.WeakCrossedProduct.isOrder_twoLocalOrder`,
  `not_isHereditary_and_not_isRightHereditaryRing_twoLocalOrder`: explicit non-hereditary witness.

## References

* Darrell E. Haile, *On crossed product algebras arising from weak cocycles*, Journal of Algebra
  (1982), `doi:10.1016/0021-8693(82)90020-5`.
* Theodora Theohari-Apostolidi, Afroditi Tompoulidou, *On local weak crossed product orders*,
  Colloquium Mathematicum (2014), `doi:10.4064/cm135-1-4`.
* Christopher Wilson, *Constructing the hereditary crossed product order containing a given weak
  crossed product order*, Journal of Algebra and Its Applications (2016),
  `doi:10.1142/s0219498816501139`.
* Irving Reiner, *Maximal Orders*, Oxford University Press (2003),
  `doi:10.1093/oso/9780198526735.001.0001`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer (2001),
  `doi:10.1007/978-1-4419-8616-0`.
* Nathan Jacobson, *Basic Algebra*, W. H. Freeman (1974).
-/

public section

open scoped Pointwise

universe u v w

namespace PaperLib.Algebra

open TauCeti

/-! ### 1. Unit inertial subgroups of weak `2`-cocycles -/

namespace WeakTwoCocycle

section UnitInertialSubgroup

variable {G : Type w} {S : Type v} [Group G] [CommRing S] [MulSemiringAction G S]

private lemma isUnit_toFun_right_of_isUnit_inv (f : WeakTwoCocycle G S) (σ : G) {h : G}
    (hh : IsUnit (f.toFun h h⁻¹)) : IsUnit (f.toFun σ h) ∧ IsUnit (f.toFun (σ * h) h⁻¹) := by
  have hcoc := f.cocycle σ h h⁻¹
  rw [mul_inv_cancel, f.toFun_one_right, mul_one] at hcoc
  exact IsUnit.mul_iff.mp (hcoc.symm ▸ hh.map (MulSemiringAction.toRingHom G S σ))

/-- The **unit inertial subgroup** `{σ ∈ G | IsUnit (f(σ, σ⁻¹))}` of a normalized weak `2`-cocycle
`f : WeakTwoCocycle G S` over a group `G` and commutative `G`-ring `S`. -/
def unitInertialSubgroup (f : WeakTwoCocycle G S) : Subgroup G where
  carrier := {σ : G | IsUnit (f.toFun σ σ⁻¹)}
  one_mem' := by simp
  inv_mem' {h} hh := by
    change IsUnit (f.toFun h⁻¹ h⁻¹⁻¹)
    rw [inv_inv]
    exact (f.isUnit_toFun_inv_self_iff h).mpr hh
  mul_mem' {g h} hg hh := by
    change IsUnit (f.toFun (g * h) (g * h)⁻¹)
    rw [mul_inv_rev]
    have hcoc := f.cocycle (g * h) h⁻¹ g⁻¹
    rw [mul_inv_cancel_right] at hcoc
    exact (IsUnit.mul_iff.mp
      (hcoc ▸ (isUnit_toFun_right_of_isUnit_inv f g hh).2.mul hg)).2

/-- Definitional characterization of the carrier of `WeakTwoCocycle.unitInertialSubgroup`. -/
theorem unitInertialSubgroup_def (f : WeakTwoCocycle G S) :
    (f.unitInertialSubgroup : Set G) = {σ : G | IsUnit (f.toFun σ σ⁻¹)} := (rfl)

@[simp, grind =]
theorem mem_unitInertialSubgroup_iff (f : WeakTwoCocycle G S) {σ : G} :
    σ ∈ f.unitInertialSubgroup ↔ IsUnit (f.toFun σ σ⁻¹) := Iff.rfl

/-- Right invertibility along `f.unitInertialSubgroup`: for `h ∈ f.unitInertialSubgroup` and every
`σ : G`, `f(σ, h)` is a unit in `S`. -/
theorem isUnit_mul_unitInertial (f : WeakTwoCocycle G S) (σ : G) {h : G}
    (hh : h ∈ f.unitInertialSubgroup) : IsUnit (f.toFun σ h) :=
  (isUnit_toFun_right_of_isUnit_inv f σ hh).1

/-- Left invertibility along `f.unitInertialSubgroup`: for `h ∈ f.unitInertialSubgroup` and every
`σ : G`, `f(h, σ)` is a unit in `S`. -/
theorem isUnit_unitInertial_mul (f : WeakTwoCocycle G S) {h : G}
    (hh : h ∈ f.unitInertialSubgroup) (σ : G) : IsUnit (f.toFun h σ) := by
  have hcoc := f.cocycle h⁻¹ h σ
  rw [inv_mul_cancel, f.toFun_one_left, mul_one] at hcoc
  have hsmul : IsUnit (h⁻¹ • f.toFun h σ) :=
    (IsUnit.mul_iff.mp (hcoc ▸ (f.isUnit_toFun_inv_self_iff h).mpr hh)).1
  simpa only [MulSemiringAction.toRingHom_apply, smul_inv_smul] using
    hsmul.map (MulSemiringAction.toRingHom G S h)

@[simp]
theorem unitInertialSubgroup_one_eq_top : (1 : WeakTwoCocycle G S).unitInertialSubgroup = ⊤ := by
  ext; simp

/-- The unit inertial subgroup of `f` equals `⊤` if and only if `f` is unit-valued. -/
theorem unitInertialSubgroup_eq_top_iff (f : WeakTwoCocycle G S) :
    f.unitInertialSubgroup = ⊤ ↔ f.IsUnitValued := by
  rw [f.isUnitValued_iff]
  exact ⟨fun htop σ τ ↦ f.isUnit_mul_unitInertial σ (htop ▸ Subgroup.mem_top τ),
    fun hf ↦ by ext σ; simpa using hf σ σ⁻¹⟩

/-- The unit inertial subgroup of a pointwise product `f * g` is the intersection of the unit
inertial subgroups of `f` and `g`. -/
@[simp]
theorem unitInertialSubgroup_mul (f g : WeakTwoCocycle G S) :
    (f * g).unitInertialSubgroup = f.unitInertialSubgroup ⊓ g.unitInertialSubgroup := by
  ext σ; simp [IsUnit.mul_iff]

/-- Restricting any weak `2`-cocycle `f` to its unit inertial subgroup produces a unit-valued weak
`2`-cocycle. -/
theorem isUnitValued_restrict_unitInertialSubgroup (f : WeakTwoCocycle G S) :
    (f.restrict f.unitInertialSubgroup).IsUnitValued :=
  (f.restrict f.unitInertialSubgroup).isUnitValued_iff.mpr fun σ τ ↦ by
    rw [restrict_toFun]
    exact f.isUnit_mul_unitInertial σ.1 τ.2

end UnitInertialSubgroup

section ComapUnitInertial

variable {G : Type w} {S : Type v} [Group G] [CommRing S] [MulSemiringAction G S]
  {G' : Type*} {M : Type*} [Group G'] [CommRing M] [MulSemiringAction G' M]
  {H : Type*} [FunLike H S M] [RingHomClass H S M]

/-- Pulling back `f` along a group homomorphism `φ` and a local ring homomorphism `ι` (`[IsLocalHom
ι]`) pulls back the unit inertial subgroup via `Subgroup.comap φ`. -/
theorem unitInertialSubgroup_comap (φ : G' →* G) (ι : H) (hφ : ∀ g' x, ι (φ g' • x) = g' • ι x)
    [IsLocalHom ι] (f : WeakTwoCocycle G S) :
    (f.comap φ ι hφ).unitInertialSubgroup = f.unitInertialSubgroup.comap φ := by
  ext g'; simp

end ComapUnitInertial

section UnitInertialField

/-- Over an integral domain `S`, `f.unitInertialSubgroup` is contained in `f.inertialSubgroup`. -/
theorem unitInertialSubgroup_le_inertialSubgroup {G : Type w} {S : Type v}
    [Group G] [CommRing S] [IsDomain S] [MulSemiringAction G S] (f : WeakTwoCocycle G S) :
    f.unitInertialSubgroup ≤ f.inertialSubgroup :=
  fun _ h ↦ f.mem_inertialSubgroup_iff.mpr h.ne_zero

/-- Over a field `L`, `f.unitInertialSubgroup` coincides with `f.inertialSubgroup`. -/
theorem unitInertialSubgroup_eq_inertialSubgroup {G : Type w} {L : Type v}
    [Group G] [Field L] [MulSemiringAction G L] (f : WeakTwoCocycle G L) :
    f.unitInertialSubgroup = f.inertialSubgroup := by
  ext σ; simp [isUnit_iff_ne_zero]

end UnitInertialField

section UnitInertialSubgroupIn

variable {R : Type*} {L : Type v} {G : Type w}
  [CommSemiring R] [CommRing L] [Algebra R L] [Group G] [MulSemiringAction G L]

private def subalgebraActionRingHom (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (σ : G) : S →+* S where
  toFun x := ⟨σ • x.1, hGS σ x.1 x.2⟩
  map_one' := Subtype.ext (smul_one σ)
  map_mul' x y := Subtype.ext (smul_mul' σ x.1 y.1)
  map_zero' := Subtype.ext (smul_zero σ)
  map_add' x y := Subtype.ext (smul_add σ x.1 y.1)

private lemma isUnit_in_inv_self_iff (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) (σ : G) :
    IsUnit (⟨f.toFun σ⁻¹ σ, hfS σ⁻¹ σ⟩ : S) ↔ IsUnit (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := h.map (subalgebraActionRingHom S hGS σ)
    have heq : subalgebraActionRingHom S hGS σ ⟨f.toFun σ⁻¹ σ, hfS σ⁻¹ σ⟩ =
        ⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ := Subtype.ext (f.toFun_inv_self_eq σ).symm
    exact heq ▸ hmap
  · have hmap := h.map (subalgebraActionRingHom S hGS σ⁻¹)
    have heq : subalgebraActionRingHom S hGS σ⁻¹ ⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ =
        ⟨f.toFun σ⁻¹ σ, hfS σ⁻¹ σ⟩ := Subtype.ext (f.inv_smul_toFun_self_inv σ)
    exact heq ▸ hmap

private lemma isUnit_in_right_of_isUnit_inv (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)
    (σ : G) {h : G} (hh : IsUnit (⟨f.toFun h h⁻¹, hfS h h⁻¹⟩ : S)) :
    IsUnit (⟨f.toFun σ h, hfS σ h⟩ : S) ∧
      IsUnit (⟨f.toFun (σ * h) h⁻¹, hfS (σ * h) h⁻¹⟩ : S) := by
  have hcoc : (⟨f.toFun σ h, hfS σ h⟩ : S) * ⟨f.toFun (σ * h) h⁻¹, hfS (σ * h) h⁻¹⟩ =
      subalgebraActionRingHom S hGS σ ⟨f.toFun h h⁻¹, hfS h h⁻¹⟩ := by
    apply Subtype.ext
    have hc := f.cocycle σ h h⁻¹
    rw [mul_inv_cancel, f.toFun_one_right, mul_one] at hc
    exact hc
  exact IsUnit.mul_iff.mp (hcoc.symm ▸ hh.map (subalgebraActionRingHom S hGS σ))

/-- The **unit inertial subgroup relative to `S`** of `f : WeakTwoCocycle G L` for a `G`-stable
`R`-subalgebra `S : Subalgebra R L` containing all values of `f`, with carrier
`{σ ∈ G | IsUnit (⟨f(σ, σ⁻¹), hfS σ σ⁻¹⟩ : S)}`. -/
def unitInertialSubgroupIn (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) :
    Subgroup G where
  carrier := {σ : G | IsUnit (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S)}
  one_mem' := by
    change IsUnit (⟨f.toFun 1 1⁻¹, hfS 1 1⁻¹⟩ : S)
    have h1 : (⟨f.toFun 1 1⁻¹, hfS 1 1⁻¹⟩ : S) = 1 := Subtype.ext (by simp)
    exact h1 ▸ isUnit_one
  inv_mem' {h} hh := by
    change IsUnit (⟨f.toFun h⁻¹ h⁻¹⁻¹, hfS h⁻¹ h⁻¹⁻¹⟩ : S)
    have heq : (⟨f.toFun h⁻¹ h⁻¹⁻¹, hfS h⁻¹ h⁻¹⁻¹⟩ : S) = ⟨f.toFun h⁻¹ h, hfS h⁻¹ h⟩ :=
      Subtype.ext (by rw [inv_inv])
    exact heq ▸ (isUnit_in_inv_self_iff f S hGS hfS h).mpr hh
  mul_mem' {g h} hg hh := by
    change IsUnit (⟨f.toFun (g * h) (g * h)⁻¹, hfS (g * h) (g * h)⁻¹⟩ : S)
    have hcoc : (⟨f.toFun (g * h) h⁻¹, hfS (g * h) h⁻¹⟩ : S) * ⟨f.toFun g g⁻¹, hfS g g⁻¹⟩ =
        ⟨(g * h) • f.toFun h⁻¹ g⁻¹, hGS (g * h) _ (hfS h⁻¹ g⁻¹)⟩ *
          ⟨f.toFun (g * h) (g * h)⁻¹, hfS (g * h) (g * h)⁻¹⟩ := by
      apply Subtype.ext
      have hc := f.cocycle (g * h) h⁻¹ g⁻¹
      rw [mul_inv_cancel_right, ← mul_inv_rev] at hc
      exact hc
    exact (IsUnit.mul_iff.mp
      (hcoc ▸ (isUnit_in_right_of_isUnit_inv f S hGS hfS g hh).2.mul hg)).2

/-- Definitional characterization of the carrier of `WeakTwoCocycle.unitInertialSubgroupIn`. -/
theorem unitInertialSubgroupIn_def (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) :
    (f.unitInertialSubgroupIn S hGS hfS : Set G) =
      {σ : G | IsUnit (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S)} := (rfl)

@[simp, grind =]
theorem mem_unitInertialSubgroupIn_iff (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) {σ : G} :
    σ ∈ f.unitInertialSubgroupIn S hGS hfS ↔ IsUnit (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S) := Iff.rfl

/-- Right `S`-invertibility along `f.unitInertialSubgroupIn S hGS hfS`. -/
theorem isUnit_mul_unitInertialIn (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)
    (σ : G) {h : G} (hh : h ∈ f.unitInertialSubgroupIn S hGS hfS) :
    IsUnit (⟨f.toFun σ h, hfS σ h⟩ : S) :=
  (isUnit_in_right_of_isUnit_inv f S hGS hfS σ hh).1

/-- Left `S`-invertibility along `f.unitInertialSubgroupIn S hGS hfS`. -/
theorem isUnit_unitInertialIn_mul (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)
    {h : G} (hh : h ∈ f.unitInertialSubgroupIn S hGS hfS) (σ : G) :
    IsUnit (⟨f.toFun h σ, hfS h σ⟩ : S) := by
  have hcoc : (⟨f.toFun h⁻¹ h, hfS h⁻¹ h⟩ : S) =
      subalgebraActionRingHom S hGS h⁻¹ ⟨f.toFun h σ, hfS h σ⟩ *
        ⟨f.toFun h⁻¹ (h * σ), hfS h⁻¹ (h * σ)⟩ := by
    apply Subtype.ext
    have hc := f.cocycle h⁻¹ h σ
    rw [inv_mul_cancel, f.toFun_one_left, mul_one] at hc
    exact hc
  have hsmul : IsUnit (subalgebraActionRingHom S hGS h⁻¹ ⟨f.toFun h σ, hfS h σ⟩) :=
    (IsUnit.mul_iff.mp (hcoc ▸ (isUnit_in_inv_self_iff f S hGS hfS h).mpr hh)).1
  have hmap := hsmul.map (subalgebraActionRingHom S hGS h)
  have heq : subalgebraActionRingHom S hGS h
      (subalgebraActionRingHom S hGS h⁻¹ ⟨f.toFun h σ, hfS h σ⟩) = ⟨f.toFun h σ, hfS h σ⟩ :=
    Subtype.ext (smul_inv_smul h (f.toFun h σ))
  exact heq ▸ hmap

@[simp]
theorem unitInertialSubgroupIn_one_eq_top (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
    (hfS : ∀ σ τ : G, (1 : WeakTwoCocycle G L).toFun σ τ ∈ S) :
    (1 : WeakTwoCocycle G L).unitInertialSubgroupIn S hGS hfS = ⊤ := by
  ext σ
  simp only [mem_unitInertialSubgroupIn_iff, Subgroup.mem_top, iff_true]
  have h1 : (⟨(1 : WeakTwoCocycle G L).toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S) = 1 :=
    Subtype.ext (toFun_one σ σ⁻¹)
  exact h1 ▸ isUnit_one

/-- Intersection law for `unitInertialSubgroupIn` on pointwise products of weak `2`-cocycles. -/
theorem unitInertialSubgroupIn_mul (f g : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
    (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) (hgS : ∀ σ τ : G, g.toFun σ τ ∈ S)
    (hfgS : ∀ σ τ : G, (f * g).toFun σ τ ∈ S) :
    (f * g).unitInertialSubgroupIn S hGS hfgS =
      f.unitInertialSubgroupIn S hGS hfS ⊓ g.unitInertialSubgroupIn S hGS hgS := by
  ext σ
  have hmul : (⟨(f * g).toFun σ σ⁻¹, hfgS σ σ⁻¹⟩ : S) =
      ⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ * ⟨g.toFun σ σ⁻¹, hgS σ σ⁻¹⟩ := Subtype.ext rfl
  simp only [mem_unitInertialSubgroupIn_iff, Subgroup.mem_inf, hmul, IsUnit.mul_iff]

/-- Every element of `f.unitInertialSubgroupIn S hGS hfS` belongs to `f.unitInertialSubgroup`. -/
theorem unitInertialSubgroupIn_le_unitInertialSubgroup (f : WeakTwoCocycle G L)
    (S : Subalgebra R L) (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
    (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) :
    f.unitInertialSubgroupIn S hGS hfS ≤ f.unitInertialSubgroup :=
  fun _ hσ ↦ hσ.map S.val.toRingHom

/-- Over `S = ⊤`, `unitInertialSubgroupIn` recovers `unitInertialSubgroup`. -/
@[simp]
theorem unitInertialSubgroupIn_top (f : WeakTwoCocycle G L)
    (hGS : ∀ (σ : G) (x : L), x ∈ (⊤ : Subalgebra R L) → σ • x ∈ (⊤ : Subalgebra R L))
    (hfS : ∀ σ τ : G, f.toFun σ τ ∈ (⊤ : Subalgebra R L)) :
    f.unitInertialSubgroupIn (⊤ : Subalgebra R L) hGS hfS = f.unitInertialSubgroup := by
  refine le_antisymm (f.unitInertialSubgroupIn_le_unitInertialSubgroup _ hGS hfS) fun σ hσ ↦ ?_
  rw [mem_unitInertialSubgroupIn_iff]
  obtain ⟨u, hu⟩ := hσ
  refine ⟨⟨⟨(u : L), _root_.Algebra.mem_top⟩, ⟨(↑u⁻¹ : L), _root_.Algebra.mem_top⟩,
    Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Subtype.ext hu⟩

/-- When `L` is an integral domain and `S : Subalgebra R L` is a field (`IsField S`),
`f.unitInertialSubgroupIn S hGS hfS` coincides with `f.inertialSubgroup`. -/
theorem unitInertialSubgroupIn_eq_inertialSubgroup [IsDomain L] (f : WeakTwoCocycle G L)
    (S : Subalgebra R L) (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
    (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S) (hS : IsField S) :
    f.unitInertialSubgroupIn S hGS hfS = f.inertialSubgroup := by
  ext σ
  rw [mem_unitInertialSubgroupIn_iff, mem_inertialSubgroup_iff]
  refine ⟨fun h h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hsub0 : (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S) = 0 := Subtype.ext h0
    have : Nontrivial S := ⟨hS.exists_pair_ne⟩
    exact h.ne_zero hsub0
  · have hsubne : (⟨f.toFun σ σ⁻¹, hfS σ σ⁻¹⟩ : S) ≠ 0 := fun h0 ↦ hne (congrArg Subtype.val h0)
    obtain ⟨b, hb⟩ := hS.mul_inv_cancel hsubne
    exact IsUnit.of_mul_eq_one b hb

end UnitInertialSubgroupIn

end WeakTwoCocycle

/-! ### 2. Weak crossed-product orders (`weakCrossedProductOrder`) -/

namespace WeakCrossedProduct

section ScalarTower

variable {K : Type u} {L : Type v} {G : Type w}
  [CommSemiring K] [CommRing L] [Algebra K L] [Monoid G]
  [MulSemiringAction G L] [SMulCommClass G K L] {f : WeakTwoCocycle G L}

/-- Base-ring `R`-algebra structure on `WeakCrossedProduct K L G f` obtained by restricting scalars
along `R → K`. -/
noncomputable instance (priority := 90) instAlgebraTower
    {R : Type*} [CommSemiring R] [Algebra R K] :
    Algebra R (WeakCrossedProduct K L G f) :=
  _root_.Algebra.restrictScalars R K (WeakCrossedProduct K L G f)

/-- Scalar tower compatibility `R → K → WeakCrossedProduct K L G f`. -/
instance (priority := 90) instIsScalarTowerBase
    {R : Type*} [CommSemiring R] [Algebra R K] :
    IsScalarTower R K (WeakCrossedProduct K L G f) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower compatibility `R → L → WeakCrossedProduct K L G f` when `IsScalarTower R K L`
holds. -/
instance (priority := 90) instIsScalarTowerCoeff
    {R : Type*} [CommSemiring R] [Algebra R K] [Algebra R L] [IsScalarTower R K L] :
    IsScalarTower R L (WeakCrossedProduct K L G f) :=
  IsScalarTower.of_algebraMap_smul fun r a ↦ by
    rw [IsScalarTower.algebraMap_apply R K L, algebraMap_smul L, algebraMap_smul K]

end ScalarTower

section OrderSubalgebra

variable {R : Type*} (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring R] [CommSemiring K] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]
  (f : WeakTwoCocycle G L) (S : Subalgebra R L)
  (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
  (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)

omit [Algebra R K] [IsScalarTower R K L] in
private lemma repr_smul_basis_mem_of_mem {σ : G} {x : L} (hx : x ∈ S) (ρ : G) :
    (basis K f).repr (x • basis K f σ) ρ ∈ S := by
  classical
  rw [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs
  exacts [hx, S.zero_mem]

/-- The **weak crossed-product order** `Λ_f = bigoplus_{σ ∈ G} S u_σ` attached to a normalized weak
`2`-cocycle `f : WeakTwoCocycle G L` and a `G`-stable `R`-subalgebra `S : Subalgebra R L`
containing all values of `f`: the `R`-subalgebra of `WeakCrossedProduct K L G f` consisting of
elements whose `basis K f`-coordinates all lie in `S`. -/
noncomputable def weakCrossedProductOrder : Subalgebra R (WeakCrossedProduct K L G f) where
  carrier := {a | ∀ σ : G, (basis K f).repr a σ ∈ S}
  zero_mem' σ := by simp [S.zero_mem]
  add_mem' {a b} ha hb σ := by
    rw [map_add, Finsupp.add_apply]
    exact S.add_mem (ha σ) (hb σ)
  one_mem' σ := by
    rw [one_def, ← one_smul L (basis K f 1)]
    exact repr_smul_basis_mem_of_mem K f S S.one_mem σ
  mul_mem' {a b} ha hb ρ := by
    rw [mul_def, Finsupp.sum, map_sum, Finset.sum_apply']
    refine S.sum_mem fun σ _ ↦ ?_
    rw [Finsupp.sum, map_sum, Finset.sum_apply']
    refine S.sum_mem fun τ _ ↦ repr_smul_basis_mem_of_mem K f S
      (S.mul_mem (S.mul_mem (ha σ) (hGS σ _ (hb τ))) (hfS σ τ)) ρ
  algebraMap_mem' r σ := by
    have halg : algebraMap R (WeakCrossedProduct K L G f) r =
        (algebraMap R L r) • basis K f 1 := by
      rw [IsScalarTower.algebraMap_apply R K (WeakCrossedProduct K L G f),
        _root_.Algebra.algebraMap_eq_smul_one, one_def, IsScalarTower.algebraMap_apply R K L,
        ← algebraMap_smul L]
    rw [halg]
    exact repr_smul_basis_mem_of_mem K f S (S.algebraMap_mem r) σ

/-- Definitional characterization of the carrier of `weakCrossedProductOrder`. -/
theorem weakCrossedProductOrder_def :
    (weakCrossedProductOrder K f S hGS hfS : Set (WeakCrossedProduct K L G f)) =
      {a | ∀ σ : G, (basis K f).repr a σ ∈ S} := (rfl)

variable {K f S hGS hfS}

@[grind =]
theorem mem_weakCrossedProductOrder_iff {a : WeakCrossedProduct K L G f} :
    a ∈ weakCrossedProductOrder K f S hGS hfS ↔ ∀ σ : G, (basis K f).repr a σ ∈ S := Iff.rfl

@[simp, grind =]
theorem smul_basis_mem_weakCrossedProductOrder_iff {σ : G} {x : L} :
    x • basis K f σ ∈ weakCrossedProductOrder K f S hGS hfS ↔ x ∈ S := by
  refine ⟨fun h ↦ ?_, fun hx ρ ↦ repr_smul_basis_mem_of_mem K f S hx ρ⟩
  have hσ := h σ
  rwa [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hσ

@[simp, grind =]
theorem inc_mem_weakCrossedProductOrder_iff {x : L} :
    inc K f x ∈ weakCrossedProductOrder K f S hGS hfS ↔ x ∈ S := by
  rw [inc_apply, smul_basis_mem_weakCrossedProductOrder_iff]

@[simp]
theorem basis_mem_weakCrossedProductOrder (σ : G) :
    basis K f σ ∈ weakCrossedProductOrder K f S hGS hfS := by
  simpa using (smul_basis_mem_weakCrossedProductOrder_iff
    (K := K) (f := f) (S := S) (hGS := hGS) (hfS := hfS) (σ := σ) (x := 1)).mpr S.one_mem

variable (K f S hGS hfS)

/-- Canonical `R`-linear isomorphism between `weakCrossedProductOrder K f S hGS hfS` and the
finitely supported coordinate module `G →₀ S`, obtained by restricting `(basis K f).repr`. -/
noncomputable def equivFinsuppOrder :
    weakCrossedProductOrder K f S hGS hfS ≃ₗ[R] (G →₀ S) where
  toFun a :=
    ⟨((basis K f).repr a.1).support,
      fun σ ↦ ⟨(basis K f).repr a.1 σ, mem_weakCrossedProductOrder_iff.mp a.2 σ⟩,
      fun σ ↦ by simp [Subtype.ext_iff]⟩
  invFun p :=
    ⟨(basis K f).repr.symm (p.mapRange Subtype.val rfl),
      mem_weakCrossedProductOrder_iff.mpr fun σ ↦ by
        simp only [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
        exact (p σ).2⟩
  left_inv a := Subtype.ext <| (basis K f).repr.injective <| by ext σ; simp
  right_inv p := by ext σ; simp
  map_add' a b := by ext σ; simp
  map_smul' r a := by
    ext σ
    have hsmul : (basis K f).repr (r • a.1) = r • (basis K f).repr a.1 :=
      ((basis K f).repr.restrictScalars R).map_smul r a.1
    exact congrArg (fun p : G →₀ L ↦ p σ) hsmul

/-- Definitional coordinate formula for `equivFinsuppOrder`. -/
theorem equivFinsuppOrder_def (a : weakCrossedProductOrder K f S hGS hfS) :
    equivFinsuppOrder K f S hGS hfS a =
      ⟨((basis K f).repr a.1).support,
        fun σ ↦ ⟨(basis K f).repr a.1 σ, mem_weakCrossedProductOrder_iff.mp a.2 σ⟩,
        fun σ ↦ by simp [Subtype.ext_iff]⟩ := (rfl)

theorem equivFinsuppOrder_apply (a : weakCrossedProductOrder K f S hGS hfS) (σ : G) :
    equivFinsuppOrder K f S hGS hfS a σ =
      ⟨(basis K f).repr a.1 σ, mem_weakCrossedProductOrder_iff.mp a.2 σ⟩ := (rfl)

@[simp, grind =]
theorem equivFinsuppOrder_apply_coe (a : weakCrossedProductOrder K f S hGS hfS) (σ : G) :
    (equivFinsuppOrder K f S hGS hfS a σ : L) = (basis K f).repr a.1 σ := (rfl)

@[simp, grind =]
theorem coe_equivFinsuppOrder_symm_apply (p : G →₀ S) :
    ((equivFinsuppOrder K f S hGS hfS).symm p : WeakCrossedProduct K L G f) =
      (basis K f).repr.symm (p.mapRange Subtype.val rfl) := (rfl)

theorem equivFinsuppOrder_symm_single (σ : G) (s : S) :
    ((equivFinsuppOrder K f S hGS hfS).symm (Finsupp.single σ s) :
      WeakCrossedProduct K L G f) = (s : L) • basis K f σ := by
  simp

/-- When `G` is finite and `S` is a finitely generated `R`-module,
`weakCrossedProductOrder K f S hGS hfS` is a finitely generated `R`-module. -/
theorem finite_weakCrossedProductOrder [Finite G] [Module.Finite R S] :
    Module.Finite R (weakCrossedProductOrder K f S hGS hfS) :=
  let _ : Module.Finite R (G →₀ S) :=
    Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R S G).symm
  Module.Finite.equiv (equivFinsuppOrder K f S hGS hfS).symm

/-- `R`-module finiteness instance for `weakCrossedProductOrder`. -/
instance [Finite G] [Module.Finite R S] :
    Module.Finite R (weakCrossedProductOrder K f S hGS hfS) :=
  finite_weakCrossedProductOrder K f S hGS hfS

end OrderSubalgebra

section BasisUnitInOrder

variable {R : Type*} (K : Type u) {L : Type v} {G : Type w}
  [CommSemiring R] [CommSemiring K] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L]
  (f : WeakTwoCocycle G L) (S : Subalgebra R L)
  (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S)
  (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)

omit [CommSemiring R] [Algebra R K] [Algebra R L] [IsScalarTower R K L] in
private lemma repr_basis_mul_one_aux (σ : G) (b : WeakCrossedProduct K L G f) :
    (basis K f).repr (basis K f σ * b) 1 = (σ • (basis K f).repr b σ⁻¹) * f.toFun σ σ⁻¹ := by
  induction b using induction_on with
  | zero => simp
  | add b₁ b₂ hb₁ hb₂ =>
    simp only [mul_add, map_add, Finsupp.add_apply, smul_add, add_mul, hb₁, hb₂]
  | smul_basis τ y =>
    rw [← one_smul L (basis K f σ), smul_basis_mul_smul_basis, one_mul]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases hτ : τ = σ⁻¹
    · subst hτ; simp
    · have hne : σ * τ ≠ 1 := fun h0 ↦ hτ (by rw [← inv_mul_cancel_left σ τ, h0, mul_one])
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hτ)]; simp

/-- Over a group `G`, a basis element `⟨basis K f σ, ...⟩` is a two-sided unit in
`weakCrossedProductOrder K f S hGS hfS` if and only if `σ ∈ f.unitInertialSubgroupIn S hGS hfS`. -/
theorem isUnit_mk_basis_weakCrossedProductOrder_iff (σ : G) :
    IsUnit (⟨basis K f σ, basis_mem_weakCrossedProductOrder σ⟩ :
      weakCrossedProductOrder K f S hGS hfS) ↔
      σ ∈ f.unitInertialSubgroupIn S hGS hfS := by
  rw [WeakTwoCocycle.mem_unitInertialSubgroupIn_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hσ ↦ ?_⟩
  · have hmul : basis K f σ * (↑u⁻¹ : weakCrossedProductOrder K f S hGS hfS).1 = 1 :=
      congrArg Subtype.val (hu ▸ u.mul_inv)
    have h1 := congrArg (fun a ↦ (basis K f).repr a 1) hmul
    rw [repr_basis_mul_one_aux K f σ, one_def, Module.Basis.repr_self,
      Finsupp.single_eq_same] at h1
    have hmem : σ • (basis K f).repr (↑u⁻¹ : weakCrossedProductOrder K f S hGS hfS).1 σ⁻¹ ∈ S :=
      hGS σ _ (mem_weakCrossedProductOrder_iff.mp
        (↑u⁻¹ : weakCrossedProductOrder K f S hGS hfS).2 σ⁻¹)
    exact IsUnit.of_mul_eq_one_right ⟨_, hmem⟩ (Subtype.ext h1)
  · obtain ⟨u, hu⟩ := hσ
    have hinv_mem : σ⁻¹ • ((↑u⁻¹ : S) : L) ∈ S := hGS σ⁻¹ _ (↑u⁻¹ : S).2
    let v : weakCrossedProductOrder K f S hGS hfS :=
      ⟨(σ⁻¹ • ((↑u⁻¹ : S) : L)) • basis K f σ⁻¹,
        smul_basis_mem_weakCrossedProductOrder_iff.mpr hinv_mem⟩
    have hu_mul : ((↑u⁻¹ : S) : L) * f.toFun σ σ⁻¹ = 1 := by
      have hm := congrArg Subtype.val u.inv_mul
      rwa [Subalgebra.coe_mul, hu] at hm
    refine ⟨⟨⟨basis K f σ, basis_mem_weakCrossedProductOrder σ⟩, v,
      Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change basis K f σ * ((σ⁻¹ • ((↑u⁻¹ : S) : L)) • basis K f σ⁻¹) = 1
      rw [← one_smul L (basis K f σ), smul_basis_mul_smul_basis, one_mul, smul_inv_smul, hu_mul,
        mul_inv_cancel, one_smul, one_def]
    · change ((σ⁻¹ • ((↑u⁻¹ : S) : L)) • basis K f σ⁻¹) * basis K f σ = 1
      have hinv_prod : (σ⁻¹ • ((↑u⁻¹ : S) : L)) * f.toFun σ⁻¹ σ = 1 := by
        rw [← f.inv_smul_toFun_self_inv, ← smul_mul', hu_mul, smul_one]
      rw [← one_smul L (basis K f σ), smul_basis_mul_smul_basis, smul_one, mul_one, hinv_prod,
        inv_mul_cancel, one_smul, one_def]

end BasisUnitInOrder

section IsOrder

variable {R : Type*} (K : Type u) {L : Type v} {G : Type w}
  [CommRing R] [CommRing K] [CommRing L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- When `G` is finite, `S` is finitely generated as an `R`-module, and `S` spans `L` over `K`,
`weakCrossedProductOrder K f S hGS hfS` is an `R`-order in `WeakCrossedProduct K L G f` over `K`.
-/
theorem isOrder_weakCrossedProductOrder (f : WeakTwoCocycle G L) (S : Subalgebra R L)
    (hGS : ∀ (σ : G) (x : L), x ∈ S → σ • x ∈ S) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ S)
    [Finite G] [Module.Finite R S] (hspan : Submodule.span K (S : Set L) = ⊤) :
    IntegralOrder.IsOrder K (weakCrossedProductOrder K f S hGS hfS) := by
  refine IntegralOrder.isOrder_iff.mpr ⟨finite_weakCrossedProductOrder K f S hGS hfS, ?_⟩
  refine Submodule.eq_top_iff'.mpr fun a ↦ ?_
  induction a using induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | smul_basis σ x =>
    have hx : x ∈ Submodule.span K (S : Set L) := hspan ▸ Submodule.mem_top
    exact Submodule.span_induction
      (p := fun y _ ↦ y • basis K f σ ∈
        Submodule.span K (weakCrossedProductOrder K f S hGS hfS : Set _))
      (fun s hs ↦ Submodule.subset_span (smul_basis_mem_weakCrossedProductOrder_iff.mpr hs))
      (by simp)
      (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by rw [add_smul]; exact add_mem hy₁ hy₂)
      (fun k y _ hy ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ k hy) hx

include K in
/-- Under `[IsScalarTower R K L] [SMulCommClass G K L]`, the integral closure `integralClosure R L`
is stable under the action of `G`. -/
theorem smul_mem_integralClosure
    (σ : G) (x : L) (hx : x ∈ integralClosure R L) :
    σ • x ∈ integralClosure R L := by
  have : SMulCommClass G R L :=
    ⟨fun g r y ↦ by rw [← algebraMap_smul K, smul_comm, algebraMap_smul]⟩
  exact (mem_integralClosure_iff R L).mpr
    (((mem_integralClosure_iff R L).mp hx).map (MulSemiringAction.toAlgHom R L σ))

end IsOrder

section IntegralClosureOrder

/-- Specialization of `isOrder_weakCrossedProductOrder` to `S = integralClosure R L`: over an
integrally closed Noetherian domain `R` with fraction field `K`, a finite separable field extension
`L/K`, and a finite monoid `G` acting on `L` by `K`-algebra endomorphisms, any normalized weak
`2`-cocycle `f` taking values in `integralClosure R L` defines an `R`-order
`weakCrossedProductOrder K f (integralClosure R L) ...` in `WeakCrossedProduct K L G f`. -/
theorem isOrder_weakCrossedProductOrder_integralClosure
    {R : Type*} (K : Type u) {L : Type v} {G : Type w}
    [CommRing R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [_root_.Algebra.IsSeparable K L]
    [Monoid G] [Finite G] [MulSemiringAction G L] [SMulCommClass G K L]
    (f : WeakTwoCocycle G L) (hfS : ∀ σ τ : G, f.toFun σ τ ∈ integralClosure R L) :
    IntegralOrder.IsOrder K
      (weakCrossedProductOrder K f (integralClosure R L)
        (smul_mem_integralClosure K) hfS) := by
  have hS : IntegralOrder.IsOrder K (integralClosure R L) := IntegralOrder.integralClosure_isOrder L
  have : Module.Finite R (integralClosure R L) := hS.finite
  exact isOrder_weakCrossedProductOrder K f (integralClosure R L)
    (smul_mem_integralClosure K) hfS hS.span_eq_top

end IntegralClosureOrder

end WeakCrossedProduct

end PaperLib.Algebra

/-! ### 3. Jacobson-multiplier rigidity and non-hereditariness criteria -/

namespace PaperLib.Subalgebra

section JacobsonSubmodule

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The image in the ambient `R`-algebra `A` of the Jacobson radical `Ring.jacobson Λ` of an
`R`-subalgebra `Λ : Subalgebra R A`, viewed as an `R`-submodule of `A`. -/
def jacobsonSubmodule (Λ : Subalgebra R A) : Submodule R A :=
  Submodule.map Λ.val.toLinearMap ((Ring.jacobson Λ).restrictScalars R)

/-- Definitional unfolding of `PaperLib.Subalgebra.jacobsonSubmodule`. -/
theorem jacobsonSubmodule_def (Λ : Subalgebra R A) :
    jacobsonSubmodule Λ =
      Submodule.map Λ.val.toLinearMap ((Ring.jacobson Λ).restrictScalars R) := (rfl)

@[grind =]
theorem mem_jacobsonSubmodule_iff {Λ : Subalgebra R A} {a : A} :
    a ∈ jacobsonSubmodule Λ ↔ ∃ x : Λ, x ∈ Ring.jacobson Λ ∧ (x : A) = a := Iff.rfl

theorem coe_mem_jacobsonSubmodule_iff {Λ : Subalgebra R A} {x : Λ} :
    (x : A) ∈ jacobsonSubmodule Λ ↔ x ∈ Ring.jacobson Λ :=
  ⟨fun ⟨_, hy, heq⟩ ↦ Subtype.ext heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `jacobsonSubmodule Λ` is contained in `Subalgebra.toSubmodule Λ`. -/
theorem jacobsonSubmodule_le_toSubmodule (Λ : Subalgebra R A) :
    jacobsonSubmodule Λ ≤ _root_.Subalgebra.toSubmodule Λ := by
  rintro _ ⟨x, _, rfl⟩
  exact x.2

/-- Every `R`-subalgebra `Λ` is contained in the left order of `jacobsonSubmodule Λ`. -/
theorem le_leftOrder_jacobsonSubmodule (Λ : Subalgebra R A) :
    Λ ≤ (jacobsonSubmodule Λ).leftOrder := by
  intro a ha
  rw [Submodule.mem_leftOrder_iff]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨⟨a, ha⟩ * y, (Ring.jacobson Λ).mul_mem_left ⟨a, ha⟩ hy, rfl⟩

/-- Every `R`-subalgebra `Λ` is contained in the right order of `jacobsonSubmodule Λ`. -/
theorem le_rightOrder_jacobsonSubmodule (Λ : Subalgebra R A) :
    Λ ≤ (jacobsonSubmodule Λ).rightOrder := by
  intro a ha
  rw [Submodule.mem_rightOrder_iff]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y * ⟨a, ha⟩, Ideal.mul_mem_right ⟨a, ha⟩ (Ring.jacobson Λ) hy, rfl⟩

/-- Passing to the opposite subalgebra `Λ.op ⊆ Aᵐᵒᵖ` maps `jacobsonSubmodule Λ` along
`MulOpposite.opLinearEquiv R`. -/
theorem op_jacobsonSubmodule (Λ : Subalgebra R A) :
    jacobsonSubmodule Λ.op =
      (jacobsonSubmodule Λ).map (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ).toLinearMap := by
  let e : Λᵐᵒᵖ ≃+* Λ.op := Λ.mopAlgEquivOp.toRingEquiv
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hmap : Submodule.map e.toRingHom.toSemilinearMap (Ring.jacobson Λᵐᵒᵖ) =
      Ring.jacobson Λ.op :=
    Ring.map_jacobson_of_ker_le fun u hu ↦ by
      rw [RingHom.mem_ker] at hu
      rw [e.injective (hu.trans e.map_zero.symm)]
      exact zero_mem _
  have hjac : ∀ x : Λ,
      (⟨MulOpposite.op (x : A), x.2⟩ : Λ.op) ∈ Ring.jacobson Λ.op ↔ x ∈ Ring.jacobson Λ := by
    intro x
    have hex : (⟨MulOpposite.op (x : A), x.2⟩ : Λ.op) = e (MulOpposite.op x) := rfl
    rw [hex, ← hmap]
    refine ⟨fun ⟨u, hu, heu⟩ ↦ ?_, fun hx ↦
      ⟨MulOpposite.op x, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hx, rfl⟩⟩
    have hu_eq : u = MulOpposite.op x := e.injective heu
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (hu_eq ▸ hu)
  ext y
  simp only [mem_jacobsonSubmodule_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  have hop : ∀ a : A, (MulOpposite.opLinearEquiv R : A ≃ₗ[R] Aᵐᵒᵖ) a = MulOpposite.op a :=
    fun _ ↦ rfl
  simp only [hop]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨z, hz⟩, hzJ, rfl⟩
    have hx : (⟨z.unop, hz⟩ : Λ) ∈ Ring.jacobson Λ := (hjac ⟨z.unop, hz⟩).mp (by simpa using hzJ)
    exact ⟨z.unop, ⟨⟨z.unop, hz⟩, hx, rfl⟩, MulOpposite.op_unop z⟩
  · rintro ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
    exact ⟨⟨MulOpposite.op (x : A), x.2⟩, (hjac x).mpr hxJ, rfl⟩

end JacobsonSubmodule

section LocalJacobsonHelper

private lemma exists_nonzero_mem_jacobson_of_local {R : Type*} [CommRing R] [IsLocalRing R]
    (hnot : ¬ IsField R) :
    ∃ r₀ : R, r₀ ≠ 0 ∧ r₀ ∈ Ring.jacobson R := by
  have hex : ∃ r₀ : R, r₀ ≠ 0 ∧ ¬ IsUnit r₀ := by
    by_contra hall
    push Not at hall
    exact hnot
      { exists_pair_ne := exists_pair_ne R
        mul_comm := mul_comm
        mul_inv_cancel := fun {a} ha ↦ by
          obtain ⟨u, rfl⟩ := hall a ha
          exact ⟨↑u⁻¹, u.mul_inv⟩ }
  obtain ⟨r₀, hr₀, hnu⟩ := hex
  refine ⟨r₀, hr₀, ?_⟩
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  have hm_eq : m = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hm
  rwa [hm_eq, IsLocalRing.mem_maximalIdeal]

end LocalJacobsonHelper

section NonHereditary

variable {R : Type*} (K : Type*) {A : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Ring A] [Algebra K A] [Algebra R A] [IsScalarTower R K A]

include K in
omit [IsNoetherianRing R] in
private lemma smul_ne_zero_injective {r₀ : R} (hr₀ : r₀ ≠ 0) :
    Function.Injective (fun a : A ↦ r₀ • a) := by
  have hr₀K : algebraMap R K r₀ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr₀)
  intro a b hab
  have habK : algebraMap R K r₀ • a = algebraMap R K r₀ • b := by
    simpa only [IsScalarTower.algebraMap_smul K] using hab
  simpa only [inv_smul_smul₀ hr₀K] using congrArg ((algebraMap R K r₀)⁻¹ • ·) habK

include K in
/-- **Jacobson-multiplier rigidity for left hereditary orders.** Let `R` be a Noetherian integral
domain with fraction field `K`, let `A` be a `K`-algebra, and let `Λ` be a module-finite
`R`-subalgebra of `A` such that `Λ ⧸ Ring.jacobson Λ` is a simple ring and `algebraMap R Λ r₀ ∈
Ring.jacobson Λ` for some nonzero `r₀ : R`. If `Λ` is left hereditary (`Ring.IsHereditary Λ`),
then the left order `(jacobsonSubmodule Λ).leftOrder` equals `Λ`. -/
theorem leftOrder_jacobsonSubmodule_eq_self_of_isHereditary (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    {r₀ : R} (hr₀ : r₀ ≠ 0) (hrJ : algebraMap R Λ r₀ ∈ Ring.jacobson Λ)
    [Ring.IsHereditary Λ] :
    (jacobsonSubmodule Λ).leftOrder = Λ := by
  let J : Submodule R A := jacobsonSubmodule Λ
  let Γ : Subalgebra R A := J.leftOrder
  have hΛΓ : Λ ≤ Γ := le_leftOrder_jacobsonSubmodule Λ
  refine le_antisymm ?_ hΛΓ
  have hr₀_inj : Function.Injective (fun a : A ↦ r₀ • a) := smul_ne_zero_injective K hr₀
  have hr₀_mem_J : algebraMap R A r₀ ∈ J := ⟨algebraMap R Λ r₀, hrJ, rfl⟩
  have hr₀_Γ : ∀ x ∈ Γ, r₀ • x ∈ Λ := fun x hx ↦ by
    have hmul : x * algebraMap R A r₀ ∈ J := Submodule.mem_leftOrder_iff.mp hx _ hr₀_mem_J
    have heq : x * algebraMap R A r₀ = r₀ • x := by
      rw [← _root_.Algebra.commutes, _root_.Algebra.smul_def]
    exact jacobsonSubmodule_le_toSubmodule Λ (heq ▸ hmul)
  let _ : Module Λ Γ := Module.compHom Γ (_root_.Subalgebra.inclusion hΛΓ).toRingHom
  have hsmul_coe (a : Λ) (x : Γ) : ((a • x : Γ) : A) = (a : A) * (x : A) := rfl
  let φ : Γ →ₗ[Λ] Λ :=
    { toFun := fun x ↦ ⟨r₀ • (x : A), hr₀_Γ x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add r₀ (x : A) (y : A))
      map_smul' := fun a x ↦ Subtype.ext (by
        change r₀ • ((a : A) * (x : A)) = (a : A) * (r₀ • (x : A))
        exact (mul_smul_comm r₀ (a : A) (x : A)).symm) }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (hr₀_inj (congrArg Subtype.val hxy))
  have : Module.Projective Λ (LinearMap.range φ) :=
    (Ring.isHereditary_iff_forall_ideal_projective.mp ‹_›) (LinearMap.range φ)
  have : Module.Projective Λ Γ :=
    Module.Projective.of_equiv (LinearEquiv.ofInjective φ hφ_inj).symm
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective Λ Γ›
  have hs_mul (x γ : Γ) : (s x γ : A) = (x : A) * (s (1 : Γ) γ : A) := by
    have h1 : (φ x) • (1 : Γ) = (algebraMap R Λ r₀) • x := Subtype.ext <| by
      change (r₀ • (x : A)) * 1 = (algebraMap R A r₀) * (x : A)
      rw [mul_one, _root_.Algebra.smul_def]
    have happ := congrArg (fun z : Γ ↦ ((s z γ : Λ) : A)) h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, _root_.Subalgebra.coe_mul] at happ
    apply hr₀_inj
    calc
      r₀ • ((s x γ : Λ) : A) = (algebraMap R A r₀) * (s x γ : A) :=
        _root_.Algebra.smul_def r₀ (s x γ : A)
      _ = (φ x : A) * (s (1 : Γ) γ : A) := happ.symm
      _ = (r₀ • (x : A)) * (s (1 : Γ) γ : A) := rfl
      _ = r₀ • ((x : A) * (s (1 : Γ) γ : A)) := smul_mul_assoc r₀ (x : A) _
  let 𝔠 : Ideal Λ :=
    { carrier := {c : Λ | ∀ x ∈ Γ, x * (c : A) ∈ Λ}
      zero_mem' := fun x _ ↦ by simp [Λ.zero_mem]
      add_mem' := fun {c₁ c₂} hc₁ hc₂ x hx ↦ by
        rw [_root_.Subalgebra.coe_add, mul_add]
        exact Λ.add_mem (hc₁ x hx) (hc₂ x hx)
      smul_mem' := fun a {c} hc x hx ↦ by
        change x * ((a : A) * (c : A)) ∈ Λ
        rw [← mul_assoc]
        exact hc (x * (a : A)) (Γ.mul_mem hx (hΛΓ a.2)) }
  have h𝔠_two : 𝔠.IsTwoSided :=
    ⟨fun {c} b hc x hx ↦ by
      change x * ((c : A) * (b : A)) ∈ Λ
      rw [← mul_assoc]
      exact Λ.mul_mem (hc x hx) b.2⟩
  have hJ_le_𝔠 : Ring.jacobson Λ ≤ 𝔠 := fun j hj x hx ↦
    jacobsonSubmodule_le_toSubmodule Λ (Submodule.mem_leftOrder_iff.mp hx (j : A) ⟨j, hj, rfl⟩)
  have hs1_mem_𝔠 (γ : Γ) : s (1 : Γ) γ ∈ 𝔠 := fun x hx ↦ by
    rw [← hs_mul ⟨x, hx⟩ γ]
    exact (s ⟨x, hx⟩ γ).2
  have hsum_one : ∑ γ ∈ (s (1 : Γ)).support, (s (1 : Γ) γ : A) * (γ : A) = 1 := by
    have h1 := congrArg Subtype.val (hs (1 : Γ))
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, hsmul_coe] using h1
  have h𝔠_ne_J : 𝔠 ≠ Ring.jacobson Λ := by
    intro hEq
    have hJ_le_smul : Ring.jacobson Λ ≤ Ring.jacobson Λ • Ring.jacobson Λ := by
      intro j hj
      have hj_sum : j = ∑ γ ∈ (s (1 : Γ)).support,
          (s (1 : Γ) γ) * ⟨(γ : A) * (j : A),
            jacobsonSubmodule_le_toSubmodule Λ
              (Submodule.mem_leftOrder_iff.mp γ.2 (j : A) ⟨j, hj, rfl⟩)⟩ := by
        apply Subtype.ext
        calc
          (j : A) = 1 * (j : A) := (one_mul _).symm
          _ = (∑ γ ∈ (s (1 : Γ)).support, (s (1 : Γ) γ : A) * (γ : A)) * (j : A) := by
                rw [hsum_one]
          _ = ∑ γ ∈ (s (1 : Γ)).support, (s (1 : Γ) γ : A) * ((γ : A) * (j : A)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ = _ := by
                change _ = Λ.val (∑ γ ∈ (s (1 : Γ)).support, _)
                rw [map_sum]
                rfl
      rw [hj_sum]
      refine Submodule.sum_mem _ fun γ _ ↦ ?_
      have hcJ : s (1 : Γ) γ ∈ Ring.jacobson Λ := hEq ▸ hs1_mem_𝔠 γ
      have hγjJ : (⟨(γ : A) * (j : A), jacobsonSubmodule_le_toSubmodule Λ
          (Submodule.mem_leftOrder_iff.mp γ.2 (j : A) ⟨j, hj, rfl⟩)⟩ : Λ) ∈ Ring.jacobson Λ := by
        rw [← coe_mem_jacobsonSubmodule_iff]
        exact Submodule.mem_leftOrder_iff.mp γ.2 (j : A) ⟨j, hj, rfl⟩
      exact Submodule.smul_mem_smul hcJ hγjJ
    have hnoethR : IsNoetherian R Λ := inferInstance
    have hnoethΛ : IsNoetherianRing Λ := isNoetherian_of_tower R hnoethR
    have hJ_bot : Ring.jacobson Λ = ⊥ :=
      (IsNoetherian.noetherian (Ring.jacobson Λ)).eq_bot_of_le_jacobson_smul hJ_le_smul
    have hr₀_zero : (algebraMap R Λ r₀ : A) = 0 := by
      have hmem0 : algebraMap R Λ r₀ = 0 := (Submodule.mem_bot Λ).mp (hJ_bot ▸ hrJ)
      exact congrArg Subtype.val hmem0
    have h10A : (1 : A) = 0 := hr₀_inj <| by
      change r₀ • (1 : A) = r₀ • (0 : A)
      rw [smul_zero, _root_.Algebra.smul_def, mul_one]
      exact hr₀_zero
    have h10Λ : (1 : Λ) ≠ 0 := fun h10 ↦ by
      have h10Q : (1 : Λ ⧸ Ring.jacobson Λ) = 0 := by
        rw [← map_one (Ideal.Quotient.mk (Ring.jacobson Λ)), h10, map_zero]
      exact one_ne_zero h10Q
    exact h10Λ (Subtype.ext h10A)
  let π : Λ →+* Λ ⧸ Ring.jacobson Λ := Ideal.Quotient.mk (Ring.jacobson Λ)
  let Ibar : Ideal (Λ ⧸ Ring.jacobson Λ) := Submodule.map π.toSemilinearMap 𝔠
  have hIbar_two : Ibar.IsTwoSided :=
    ⟨fun {x} q hx ↦ by
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨c * b, Ideal.mul_mem_right b 𝔠 hc, map_mul π c b⟩⟩
  rcases (isSimpleRing_iff_isTwoSided_imp.mp ‹IsSimpleRing (Λ ⧸ Ring.jacobson Λ)›).2
      Ibar hIbar_two with hbot | htop
  · exfalso
    refine h𝔠_ne_J (le_antisymm (fun c hc ↦ ?_) hJ_le_𝔠)
    have hmem : π c ∈ Ibar := Submodule.mem_map_of_mem hc
    rw [hbot, Submodule.mem_bot] at hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  · have h1_mem : (1 : Λ ⧸ Ring.jacobson Λ) ∈ Ibar := htop ▸ Submodule.mem_top
    obtain ⟨c, hc, hπc⟩ := Submodule.mem_map.mp h1_mem
    change π c = 1 at hπc
    have hdiff : 1 - c ∈ Ring.jacobson Λ :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, hπc, sub_self])
    have h1_𝔠 : (1 : Λ) ∈ 𝔠 := by
      rw [← sub_add_cancel 1 c]
      exact 𝔠.add_mem (hJ_le_𝔠 hdiff) hc
    intro x hx
    simpa using h1_𝔠 x hx

include K in
/-- **Left non-hereditariness criterion via Jacobson multipliers.** If `Λ` is module-finite over the
Noetherian domain `R`, `Λ ⧸ Ring.jacobson Λ` is a simple ring, some nonzero `r₀ : R` maps into
`Ring.jacobson Λ`, and there exists `z ∈ (jacobsonSubmodule Λ).leftOrder` with `z ∉ Λ`, then
`¬ Ring.IsHereditary Λ`. -/
theorem not_isHereditary_of_leftOrder_jacobsonSubmodule (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    {r₀ : R} (hr₀ : r₀ ≠ 0) (hrJ : algebraMap R Λ r₀ ∈ Ring.jacobson Λ)
    (hz : ∃ z ∈ (jacobsonSubmodule Λ).leftOrder, z ∉ Λ) :
    ¬ Ring.IsHereditary Λ := by
  intro hHer
  obtain ⟨z, hzΓ, hzΛ⟩ := hz
  have hEq := leftOrder_jacobsonSubmodule_eq_self_of_isHereditary K Λ hr₀ hrJ
  exact hzΛ (hEq ▸ hzΓ)

include K in
/-- **Local-ring left non-hereditariness criterion via Jacobson multipliers.** Over a local
Noetherian domain `R` that is not a field, if `Λ` is module-finite over `R`, `Λ ⧸ Ring.jacobson Λ`
is a simple ring, and `(jacobsonSubmodule Λ).leftOrder` strictly contains `Λ`, then `¬
Ring.IsHereditary Λ`. -/
theorem not_isHereditary_of_local_of_leftOrder_jacobsonSubmodule [IsLocalRing R]
    (hnot : ¬ IsField R) (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    (hz : ∃ z ∈ (jacobsonSubmodule Λ).leftOrder, z ∉ Λ) :
    ¬ Ring.IsHereditary Λ := by
  obtain ⟨r₀, hr₀, hr₀J⟩ := exists_nonzero_mem_jacobson_of_local hnot
  exact not_isHereditary_of_leftOrder_jacobsonSubmodule K Λ hr₀
    (TauCeti.Ring.algebraMap_mem_jacobson hr₀J) hz

include K in
/-- **Jacobson-multiplier rigidity for right hereditary orders.** Let `R` be a Noetherian integral
domain with fraction field `K`, let `A` be a `K`-algebra, and let `Λ` be a module-finite
`R`-subalgebra of `A` such that `Λ ⧸ Ring.jacobson Λ` is a simple ring and `algebraMap R Λ r₀ ∈
Ring.jacobson Λ` for some nonzero `r₀ : R`. If `IsRightHereditaryRing Λ` holds, then the right order
`(jacobsonSubmodule Λ).rightOrder` equals `Λ`. -/
theorem rightOrder_jacobsonSubmodule_eq_self_of_isRightHereditaryRing (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    {r₀ : R} (hr₀ : r₀ ≠ 0) (hrJ : algebraMap R Λ r₀ ∈ Ring.jacobson Λ)
    (hHer : IsRightHereditaryRing Λ) :
    (jacobsonSubmodule Λ).rightOrder = Λ := by
  have : IsScalarTower R K Aᵐᵒᵖ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    simp only [MulOpposite.algebraMap_apply, ← IsScalarTower.algebraMap_apply R K A]
  have : Module.Finite R Λ.op := Module.Finite.equiv Λ.linearEquivOp
  let e : Λᵐᵒᵖ ≃+* Λ.op := Λ.mopAlgEquivOp.toRingEquiv
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have hHer_mop : Ring.IsHereditary Λᵐᵒᵖ :=
    isRightHereditaryRing_iff_isHereditary_mulOpposite.mp hHer
  have : Ring.IsHereditary Λ.op := (RingEquiv.isHereditary_iff e).mp hHer_mop
  have hjac_map : Submodule.map e.toRingHom.toSemilinearMap (Ring.jacobson Λᵐᵒᵖ) =
      Ring.jacobson Λ.op :=
    Ring.map_jacobson_of_ker_le fun u hu ↦ by
      rw [RingHom.mem_ker] at hu
      rw [e.injective (hu.trans e.map_zero.symm)]
      exact zero_mem _
  have hrJ_mop : MulOpposite.op (algebraMap R Λ r₀) ∈ Ring.jacobson Λᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hrJ
  have hrJ_op : algebraMap R Λ.op r₀ ∈ Ring.jacobson Λ.op := by
    have he_alg : e (MulOpposite.op (algebraMap R Λ r₀)) = algebraMap R Λ.op r₀ := Subtype.ext rfl
    rw [← he_alg, ← hjac_map]
    exact ⟨MulOpposite.op (algebraMap R Λ r₀), hrJ_mop, rfl⟩
  have hSimple_mop : IsSimpleRing (Λᵐᵒᵖ ⧸ Ring.jacobson Λᵐᵒᵖ) :=
    IsSimpleRing.of_ringEquiv (TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv Λ).symm
      inferInstance
  let eqvQuot : (Λᵐᵒᵖ ⧸ Ring.jacobson Λᵐᵒᵖ) ≃+* (Λ.op ⧸ Ring.jacobson Λ.op) :=
    Ideal.quotientEquiv (Ring.jacobson Λᵐᵒᵖ) (Ring.jacobson Λ.op) e
      (Ideal.ext fun u ↦ by
        rw [← hjac_map, Submodule.mem_map]
        exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).symm)
  have : IsSimpleRing (Λ.op ⧸ Ring.jacobson Λ.op) :=
    IsSimpleRing.of_ringEquiv eqvQuot hSimple_mop
  have hop_eq : (jacobsonSubmodule Λ.op).leftOrder = Λ.op :=
    leftOrder_jacobsonSubmodule_eq_self_of_isHereditary K Λ.op hr₀ hrJ_op
  rw [op_jacobsonSubmodule Λ, ← Submodule.op_rightOrder] at hop_eq
  exact _root_.Subalgebra.opEquiv.injective hop_eq

include K in
/-- **Right non-hereditariness criterion via Jacobson multipliers.** If `Λ` is module-finite over
the Noetherian domain `R`, `Λ ⧸ Ring.jacobson Λ` is a simple ring, some nonzero `r₀ : R` maps into
`Ring.jacobson Λ`, and there exists `z ∈ (jacobsonSubmodule Λ).rightOrder` with `z ∉ Λ`, then
`¬ IsRightHereditaryRing Λ`. -/
theorem not_isRightHereditaryRing_of_rightOrder_jacobsonSubmodule (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    {r₀ : R} (hr₀ : r₀ ≠ 0) (hrJ : algebraMap R Λ r₀ ∈ Ring.jacobson Λ)
    (hz : ∃ z ∈ (jacobsonSubmodule Λ).rightOrder, z ∉ Λ) :
    ¬ IsRightHereditaryRing Λ := by
  intro hHer
  obtain ⟨z, hzΓ, hzΛ⟩ := hz
  have hEq := rightOrder_jacobsonSubmodule_eq_self_of_isRightHereditaryRing K Λ hr₀ hrJ hHer
  exact hzΛ (hEq ▸ hzΓ)

include K in
/-- **Local-ring right non-hereditariness criterion via Jacobson multipliers.** Over a local
Noetherian domain `R` that is not a field, if `Λ` is module-finite over `R`, `Λ ⧸ Ring.jacobson Λ`
is a simple ring, and `(jacobsonSubmodule Λ).rightOrder` strictly contains `Λ`, then `¬
IsRightHereditaryRing Λ`. -/
theorem not_isRightHereditaryRing_of_local_of_rightOrder_jacobsonSubmodule [IsLocalRing R]
    (hnot : ¬ IsField R) (Λ : Subalgebra R A)
    [Module.Finite R Λ] [IsSimpleRing (Λ ⧸ Ring.jacobson Λ)]
    (hz : ∃ z ∈ (jacobsonSubmodule Λ).rightOrder, z ∉ Λ) :
    ¬ IsRightHereditaryRing Λ := by
  obtain ⟨r₀, hr₀, hr₀J⟩ := exists_nonzero_mem_jacobson_of_local hnot
  exact not_isRightHereditaryRing_of_rightOrder_jacobsonSubmodule K Λ hr₀
    (TauCeti.Ring.algebraMap_mem_jacobson hr₀J) hz

end NonHereditary

end PaperLib.Subalgebra

/-! ### 4. Concrete non-vacuity and separation witness over `ℤ_{(2)}` -/

namespace PaperLib.Algebra.WeakCrossedProduct

open TauCeti

section TwoLocalWitness

/-- The prime ideal `(2)` of `ℤ`. -/
def twoLocalPrimeIdeal : Ideal ℤ := Ideal.span {(2 : ℤ)}

/-- Primality instance for `twoLocalPrimeIdeal = Ideal.span {(2 : ℤ)}`. -/
instance : twoLocalPrimeIdeal.IsPrime :=
  (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two

/-- Ring homomorphism embedding `Localization.AtPrime twoLocalPrimeIdeal` into `ℚ`. -/
noncomputable def twoLocalAlgebraMapRat :
    Localization.AtPrime twoLocalPrimeIdeal →+* ℚ :=
  IsLocalization.lift (M := twoLocalPrimeIdeal.primeCompl) (g := algebraMap ℤ ℚ) fun y ↦
    IsLocalization.map_units ℚ ⟨y.1, twoLocalPrimeIdeal.primeCompl_le_nonZeroDivisors y.2⟩

/-- Canonical `Localization.AtPrime twoLocalPrimeIdeal`-algebra structure on `ℚ`. -/
noncomputable scoped instance instAlgebraTwoLocalRat :
    Algebra (Localization.AtPrime twoLocalPrimeIdeal) ℚ :=
  RingHom.toAlgebra twoLocalAlgebraMapRat

/-- `ℚ` is a fraction field of `Localization.AtPrime twoLocalPrimeIdeal`. -/
scoped instance instIsFractionRingTwoLocalRat :
    IsFractionRing (Localization.AtPrime twoLocalPrimeIdeal) ℚ :=
  let ht : @IsScalarTower ℤ (Localization.AtPrime twoLocalPrimeIdeal) ℚ
      _root_.Algebra.toSMul _root_.Algebra.toSMul _root_.Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun n ↦ by
      change algebraMap ℤ ℚ n =
        twoLocalAlgebraMapRat (algebraMap ℤ (Localization.AtPrime twoLocalPrimeIdeal) n)
      rw [twoLocalAlgebraMapRat, IsLocalization.lift_eq]
  @IsFractionRing.isFractionRing_of_isDomain_of_isLocalization ℤ _
    twoLocalPrimeIdeal.primeCompl _ (Localization.AtPrime twoLocalPrimeIdeal) ℚ _ _ _ _ _ ht _ _

/-- Trivial `Multiplicative (ZMod 2)`-action on `ℚ` for the `ℤ_{(2)}`-order separation witness. -/
scoped instance instMulSemiringActionZModTwoRat :
    MulSemiringAction (Multiplicative (ZMod 2)) ℚ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Trivial action of `Multiplicative (ZMod 2)` on `ℚ` commutes with `ℚ`-scalars. -/
scoped instance instSMulCommClassZModTwoRat :
    SMulCommClass (Multiplicative (ZMod 2)) ℚ ℚ where
  smul_comm _ _ _ := rfl

private abbrev TwoLocal : Type := Localization.AtPrime twoLocalPrimeIdeal

private abbrev twoGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)

private lemma zmod_two_eq_one_or_gen (σ : Multiplicative (ZMod 2)) : σ = 1 ∨ σ = twoGen := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h σ.toAdd with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))
  · exact Or.inr (Multiplicative.toAdd.injective h1)

private lemma twoGen_ne_one : twoGen ≠ (1 : Multiplicative (ZMod 2)) := fun h ↦
  one_ne_zero (congrArg Multiplicative.toAdd h : (1 : ZMod 2) = 0)

private lemma twoGen_mul_twoGen : twoGen * twoGen = 1 := by
  apply Multiplicative.toAdd.injective; change (1 + 1 : ZMod 2) = 0; decide

/-- Normalized weak `2`-cocycle on `Multiplicative (ZMod 2)` with coefficients in `ℚ` (trivial
action), taking value `1` on `(1, ·)` and `(·, 1)` and value `4` at `(g, g)`. -/
def twoLocalCocycle : WeakTwoCocycle (Multiplicative (ZMod 2)) ℚ where
  toFun σ τ := if σ = 1 ∨ τ = 1 then 1 else 4
  map_one_left' _ := by simp
  map_one_right' _ := by simp
  cocycle' σ τ ρ := by
    have hact : ∀ x : ℚ, σ • x = x := fun _ ↦ rfl
    rcases zmod_two_eq_one_or_gen σ with rfl | rfl <;>
      rcases zmod_two_eq_one_or_gen τ with rfl | rfl <;>
      rcases zmod_two_eq_one_or_gen ρ with rfl | rfl <;>
      simp [hact, twoGen_mul_twoGen]

/-- Coordinate evaluation of `twoLocalCocycle`. -/
theorem twoLocalCocycle_toFun (σ τ : Multiplicative (ZMod 2)) :
    twoLocalCocycle.toFun σ τ = if σ = 1 ∨ τ = 1 then 1 else 4 := (rfl)

/-- Every value of `twoLocalCocycle` lies in `(⊥ : Subalgebra ℤ_{(2)} ℚ)`. -/
theorem twoLocalCocycle_mem_bot (σ τ : Multiplicative (ZMod 2)) :
    twoLocalCocycle.toFun σ τ ∈
      (⊥ : Subalgebra (Localization.AtPrime twoLocalPrimeIdeal) ℚ) := by
  rw [twoLocalCocycle_toFun]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact ⟨4, map_ofNat (algebraMap (Localization.AtPrime twoLocalPrimeIdeal) ℚ) 4⟩

/-- The explicit `ℤ_{(2)}`-order `Λ_f ⊆ WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2))
twoLocalCocycle` with coefficient subalgebra `(⊥ : Subalgebra ℤ_{(2)} ℚ)`. -/
noncomputable def twoLocalOrder :
    Subalgebra (Localization.AtPrime twoLocalPrimeIdeal)
      (WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2)) twoLocalCocycle) :=
  weakCrossedProductOrder ℚ twoLocalCocycle
    (⊥ : Subalgebra (Localization.AtPrime twoLocalPrimeIdeal) ℚ)
    (fun _ _ hx ↦ hx) twoLocalCocycle_mem_bot

/-- Definitional unfolding of `twoLocalOrder`. -/
theorem twoLocalOrder_def :
    twoLocalOrder =
      weakCrossedProductOrder ℚ twoLocalCocycle
        (⊥ : Subalgebra (Localization.AtPrime twoLocalPrimeIdeal) ℚ)
        (fun _ _ hx ↦ hx) twoLocalCocycle_mem_bot := (rfl)

/-- `twoLocalOrder` is a `ℤ_{(2)}`-order in `WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2))
twoLocalCocycle` over `ℚ`. -/
theorem isOrder_twoLocalOrder : IntegralOrder.IsOrder ℚ twoLocalOrder := by
  have hbot : IntegralOrder.IsOrder ℚ (⊥ : Subalgebra TwoLocal ℚ) := IntegralOrder.isOrder_bot
  have : Module.Finite TwoLocal (⊥ : Subalgebra TwoLocal ℚ) := hbot.finite
  exact isOrder_weakCrossedProductOrder ℚ twoLocalCocycle (⊥ : Subalgebra TwoLocal ℚ)
    (fun _ _ hx ↦ hx) twoLocalCocycle_mem_bot hbot.span_eq_top

private lemma not_isUnit_two_in_twoLocal : ¬ IsUnit (2 : TwoLocal) := by
  have hmap : (2 : TwoLocal) = algebraMap ℤ TwoLocal 2 := (map_ofNat _ 2).symm
  rw [hmap, IsLocalization.AtPrime.isUnit_to_map_iff TwoLocal twoLocalPrimeIdeal 2]
  exact not_not.mpr (Ideal.mem_span_singleton_self (2 : ℤ))

private lemma two_mem_jacobson_twoLocal : (2 : TwoLocal) ∈ Ring.jacobson TwoLocal := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  rw [IsLocalRing.eq_maximalIdeal hm, IsLocalRing.mem_maximalIdeal]
  exact not_isUnit_two_in_twoLocal

private lemma not_isField_twoLocal : ¬ IsField TwoLocal := fun hF ↦ by
  have h2ne : (2 : TwoLocal) ≠ 0 := fun h0 ↦ by
    have h0Q := congrArg (algebraMap TwoLocal ℚ) h0
    rw [map_ofNat, map_zero] at h0Q
    norm_num at h0Q
  obtain ⟨b, hb⟩ := hF.mul_inv_cancel h2ne
  exact not_isUnit_two_in_twoLocal (IsUnit.of_mul_eq_one _ hb)

private noncomputable def twoLocalResHom : TwoLocal →+* ZMod 2 :=
  IsLocalization.lift (M := twoLocalPrimeIdeal.primeCompl) (g := Int.castRingHom (ZMod 2))
    fun y ↦ by
      have hy : ¬ (2 : ℤ) ∣ y.1 := by simpa [twoLocalPrimeIdeal, Ideal.mem_span_singleton] using y.2
      have hne : Int.castRingHom (ZMod 2) y.1 ≠ 0 :=
        fun h0 ↦ hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y.1 2).mp h0)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact IsUnit.mk0 _ hne

private lemma twoLocalResHom_mem_maximalIdeal_iff (r : TwoLocal) :
    twoLocalResHom r = 0 ↔ r ∈ IsLocalRing.maximalIdeal TwoLocal := by
  rw [IsLocalRing.mem_maximalIdeal]
  refine ⟨fun h0 hu ↦ ?_, fun hnu ↦ ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (hu.map twoLocalResHom).ne_zero h0
  · obtain ⟨y, heq⟩ := IsLocalization.surj twoLocalPrimeIdeal.primeCompl r
    rcases y with ⟨a, s⟩
    dsimp at heq
    have hdvd : (2 : ℤ) ∣ a := Ideal.mem_span_singleton.mp <| by
      by_contra ha
      have hu_a := (IsLocalization.AtPrime.isUnit_to_map_iff TwoLocal twoLocalPrimeIdeal a).mpr ha
      exact hnu (IsUnit.mul_iff.mp (heq.symm ▸ hu_a)).1
    have hmap := congrArg twoLocalResHom heq
    rw [map_mul, twoLocalResHom, IsLocalization.lift_eq, IsLocalization.lift_eq] at hmap
    have ha0 : Int.castRingHom (ZMod 2) a = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mpr hdvd
    have hs_ne : Int.castRingHom (ZMod 2) s.1 ≠ 0 := fun h0 ↦
      (by simpa [twoLocalPrimeIdeal, Ideal.mem_span_singleton] using s.2 : ¬ (2 : ℤ) ∣ s.1)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd s.1 2).mp h0)
    rw [ha0, mul_eq_zero] at hmap
    exact hmap.resolve_right hs_ne

private noncomputable def twoLocalCoord
    (a : twoLocalOrder) (σ : Multiplicative (ZMod 2)) : TwoLocal :=
  (_root_.Algebra.mem_bot.mp (mem_weakCrossedProductOrder_iff.mp a.2 σ)).choose

private lemma algebraMap_twoLocalCoord (a : twoLocalOrder) (σ : Multiplicative (ZMod 2)) :
    algebraMap TwoLocal ℚ (twoLocalCoord a σ) = (basis ℚ twoLocalCocycle).repr a.1 σ :=
  (_root_.Algebra.mem_bot.mp (mem_weakCrossedProductOrder_iff.mp a.2 σ)).choose_spec

private lemma twoLocal_linear_mul (x₁ y₁ x₂ y₂ : ℚ) :
    (x₁ • basis ℚ twoLocalCocycle 1 + y₁ • basis ℚ twoLocalCocycle twoGen) *
      (x₂ • basis ℚ twoLocalCocycle 1 + y₂ • basis ℚ twoLocalCocycle twoGen) =
      (x₁ * x₂ + 4 * y₁ * y₂) • basis ℚ twoLocalCocycle 1 +
      (x₁ * y₂ + y₁ * x₂) • basis ℚ twoLocalCocycle twoGen := by
  have hact : ∀ (σ : Multiplicative (ZMod 2)) (x : ℚ), σ • x = x := fun _ _ ↦ rfl
  simp only [add_mul, mul_add, smul_basis_mul_smul_basis, hact, mul_one, one_mul,
    twoGen_mul_twoGen, twoLocalCocycle_toFun, twoGen_ne_one, or_self, ↓reduceIte,
    or_true, true_or, add_smul]
  rw [show y₁ * y₂ * 4 = 4 * y₁ * y₂ by ring]; abel

private lemma twoLocal_lin_eq {x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ = x₂) (hy : y₁ = y₂) :
    x₁ • basis ℚ twoLocalCocycle 1 + y₁ • basis ℚ twoLocalCocycle twoGen =
      x₂ • basis ℚ twoLocalCocycle 1 + y₂ • basis ℚ twoLocalCocycle twoGen := by
  rw [hx, hy]

private lemma twoLocal_mul_gen_right (x y : ℚ) :
    (x • basis ℚ twoLocalCocycle 1 + y • basis ℚ twoLocalCocycle twoGen) *
      basis ℚ twoLocalCocycle twoGen =
      (4 * y) • basis ℚ twoLocalCocycle 1 + x • basis ℚ twoLocalCocycle twoGen := by
  simpa using twoLocal_linear_mul x y 0 1

private lemma twoLocal_mul_gen_left (x y : ℚ) :
    basis ℚ twoLocalCocycle twoGen *
      (x • basis ℚ twoLocalCocycle 1 + y • basis ℚ twoLocalCocycle twoGen) =
      (4 * y) • basis ℚ twoLocalCocycle 1 + x • basis ℚ twoLocalCocycle twoGen := by
  simpa using twoLocal_linear_mul 0 1 x y

private lemma twoLocal_gen_mul_gen :
    basis ℚ twoLocalCocycle twoGen * basis ℚ twoLocalCocycle twoGen =
      (4 : ℚ) • basis ℚ twoLocalCocycle 1 := by
  simpa using twoLocal_linear_mul 0 1 0 1

private lemma twoLocalOrder_decomp (a : twoLocalOrder) :
    a.1 = (algebraMap TwoLocal ℚ (twoLocalCoord a 1)) • basis ℚ twoLocalCocycle 1 +
      (algebraMap TwoLocal ℚ (twoLocalCoord a twoGen)) • basis ℚ twoLocalCocycle twoGen := by
  apply (basis ℚ twoLocalCocycle).repr.injective
  ext σ
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_single,
    smul_eq_mul, mul_one, algebraMap_twoLocalCoord]
  rcases zmod_two_eq_one_or_gen σ with rfl | rfl
  · simp [Finsupp.single_eq_of_ne twoGen_ne_one.symm]
  · simp [Finsupp.single_eq_of_ne twoGen_ne_one]

private lemma algebraMap_twoLocalOrder_coe (r : TwoLocal) :
    (algebraMap TwoLocal twoLocalOrder r :
      WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2)) twoLocalCocycle) =
      (algebraMap TwoLocal ℚ r) • basis ℚ twoLocalCocycle 1 := by
  change algebraMap TwoLocal
    (WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2)) twoLocalCocycle) r = _
  rw [IsScalarTower.algebraMap_apply TwoLocal ℚ _, _root_.Algebra.algebraMap_eq_smul_one, one_def]

private noncomputable def twoLocalAugHom : twoLocalOrder →+* ZMod 2 where
  toFun a := twoLocalResHom (twoLocalCoord a 1)
  map_zero' := by
    have h0 : twoLocalCoord 0 1 = 0 :=
      IsFractionRing.injective _ ℚ (by simp [algebraMap_twoLocalCoord])
    rw [h0, map_zero]
  map_one' := by
    have h1 : twoLocalCoord 1 1 = 1 := IsFractionRing.injective _ ℚ <| by
      rw [algebraMap_twoLocalCoord, Subalgebra.coe_one, one_def, Module.Basis.repr_self,
        Finsupp.single_eq_same, map_one]
    rw [h1, map_one]
  map_add' a b := by
    have hadd : twoLocalCoord (a + b) 1 = twoLocalCoord a 1 + twoLocalCoord b 1 :=
      IsFractionRing.injective _ ℚ (by simp [algebraMap_twoLocalCoord])
    rw [hadd, map_add]
  map_mul' a b := by
    have hmul : twoLocalCoord (a * b) 1 =
        twoLocalCoord a 1 * twoLocalCoord b 1 +
          4 * twoLocalCoord a twoGen * twoLocalCoord b twoGen := by
      apply IsFractionRing.injective TwoLocal ℚ
      rw [algebraMap_twoLocalCoord]
      change (basis ℚ twoLocalCocycle).repr (a.1 * b.1) 1 = _
      rw [twoLocalOrder_decomp a, twoLocalOrder_decomp b, twoLocal_linear_mul,
        map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
        Finsupp.add_apply, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne twoGen_ne_one.symm,
        add_zero, map_add, map_mul, map_mul, map_mul, map_ofNat]
    have h4 : twoLocalResHom 4 = 0 := by
      have h4eq : (4 : TwoLocal) = algebraMap ℤ TwoLocal 4 := (map_ofNat _ 4).symm
      rw [h4eq, twoLocalResHom, IsLocalization.lift_eq]; decide
    rw [hmul, map_add, map_mul, map_mul, map_mul, h4, zero_mul, zero_mul, add_zero]

private lemma twoLocalAugHom_surjective : Function.Surjective twoLocalAugHom := fun z ↦ by
  fin_cases z <;> [exact ⟨0, map_zero twoLocalAugHom⟩; exact ⟨1, map_one twoLocalAugHom⟩]

private lemma basis_g_mem_jacobson_twoLocalOrder :
    (⟨basis ℚ twoLocalCocycle twoGen, basis_mem_weakCrossedProductOrder _⟩ : twoLocalOrder) ∈
      Ring.jacobson twoLocalOrder := by
  let ug : twoLocalOrder :=
    ⟨basis ℚ twoLocalCocycle twoGen, basis_mem_weakCrossedProductOrder twoGen⟩
  have : Module.Finite TwoLocal twoLocalOrder := isOrder_twoLocalOrder.finite
  have h2J : algebraMap TwoLocal twoLocalOrder 2 ∈ Ring.jacobson twoLocalOrder :=
    TauCeti.Ring.algebraMap_mem_jacobson two_mem_jacobson_twoLocal
  have hug_sq : ug * ug =
      algebraMap TwoLocal twoLocalOrder 2 * algebraMap TwoLocal twoLocalOrder 2 := Subtype.ext <| by
    change basis ℚ twoLocalCocycle twoGen * basis ℚ twoLocalCocycle twoGen =
      (algebraMap _ twoLocalOrder 2 : WeakCrossedProduct ℚ ℚ _ twoLocalCocycle) *
        (algebraMap _ twoLocalOrder 2 : WeakCrossedProduct ℚ ℚ _ twoLocalCocycle)
    rw [twoLocal_gen_mul_gen, algebraMap_twoLocalOrder_coe, map_ofNat, smul_basis_mul_smul_basis]
    simp only [mul_one, twoLocalCocycle_toFun, true_or, ↓reduceIte]
    exact congrArg (· • basis ℚ twoLocalCocycle 1) (by
      change (4 : ℚ) = 2 * ((1 : Multiplicative (ZMod 2)) • (2 : ℚ))
      rw [one_smul]; norm_num)
  have hug_comm (b : twoLocalOrder) : b * ug = ug * b := Subtype.ext <| by
    change b.1 * basis ℚ twoLocalCocycle twoGen = basis ℚ twoLocalCocycle twoGen * b.1
    rw [twoLocalOrder_decomp b, twoLocal_mul_gen_right, twoLocal_mul_gen_left]
  let π := Ideal.Quotient.mk (Ring.jacobson twoLocalOrder)
  have hπ_sq : π ug * π ug = 0 := by
    rw [← RingHom.map_mul, hug_sq, RingHom.map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr h2J, zero_mul]
  have hπ_mem : π ug ∈ Ring.jacobson (twoLocalOrder ⧸ Ring.jacobson twoLocalOrder) := by
    refine TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨2, ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hcomm : π b * π ug = π ug * π b := by rw [← RingHom.map_mul, hug_comm, RingHom.map_mul]
    calc
      (π b * π ug) ^ 2 = π b * (π ug * (π b * π ug)) := by rw [sq, mul_assoc]
      _ = π b * ((π ug * π ug) * π b) := by rw [hcomm, mul_assoc (π ug)]
      _ = 0 := by simp [hπ_sq]
  rw [Ring.jacobson_quotient_jacobson, Submodule.mem_bot] at hπ_mem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hπ_mem

private lemma ker_twoLocalAugHom : RingHom.ker twoLocalAugHom = Ring.jacobson twoLocalOrder := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite TwoLocal twoLocalOrder := isOrder_twoLocalOrder.finite
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · have hc0_max := (twoLocalResHom_mem_maximalIdeal_iff _).mp ha
    have hc0_jac : twoLocalCoord a 1 ∈ Ring.jacobson TwoLocal := by
      rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
      intro m hm; rwa [IsLocalRing.eq_maximalIdeal hm]
    let ug : twoLocalOrder :=
      ⟨basis ℚ twoLocalCocycle twoGen, basis_mem_weakCrossedProductOrder twoGen⟩
    have ha_eq : a = algebraMap TwoLocal twoLocalOrder (twoLocalCoord a 1) +
        algebraMap TwoLocal twoLocalOrder (twoLocalCoord a twoGen) * ug := Subtype.ext <| by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, twoLocalOrder_decomp a,
        algebraMap_twoLocalOrder_coe, algebraMap_twoLocalOrder_coe]
      change _ = _ + ((algebraMap _ ℚ (twoLocalCoord a twoGen)) • basis ℚ twoLocalCocycle 1) *
        basis ℚ twoLocalCocycle twoGen
      rw [← one_smul ℚ (basis ℚ twoLocalCocycle twoGen), smul_basis_mul_smul_basis]; simp [smul_one]
    rw [ha_eq]
    exact (Ring.jacobson twoLocalOrder).add_mem (TauCeti.Ring.algebraMap_mem_jacobson hc0_jac)
      ((Ring.jacobson twoLocalOrder).mul_mem_left _ basis_g_mem_jacobson_twoLocalOrder)
  · have hjac_zmod : Ring.jacobson (ZMod 2) = ⊥ :=
      le_bot_iff.mp (Ring.jacobson_le_of_isMaximal (⊥ : Ideal (ZMod 2)))
    have : RingHomSurjective twoLocalAugHom := ⟨twoLocalAugHom_surjective⟩
    calc
      Ring.jacobson twoLocalOrder ≤ Ideal.comap twoLocalAugHom (Ring.jacobson (ZMod 2)) :=
        Ring.le_comap_jacobson twoLocalAugHom
      _ = RingHom.ker twoLocalAugHom := by rw [hjac_zmod]; rfl

/-- Explicit ring isomorphism `twoLocalOrder ⧸ Ring.jacobson twoLocalOrder ≃+* ZMod 2`. -/
noncomputable def twoLocalOrderQuotientJacobsonEquiv :
    twoLocalOrder ⧸ Ring.jacobson twoLocalOrder ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq ker_twoLocalAugHom.symm).trans
    (RingHom.quotientKerEquivOfSurjective twoLocalAugHom_surjective)

/-- The quotient `twoLocalOrder ⧸ Ring.jacobson twoLocalOrder` is a simple ring. -/
theorem isSimpleRing_quotient_jacobson_twoLocalOrder :
    IsSimpleRing (twoLocalOrder ⧸ Ring.jacobson twoLocalOrder) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  IsSimpleRing.of_ringEquiv twoLocalOrderQuotientJacobsonEquiv.symm inferInstance

/-- The explicit fractional multiplier `(1 / 2 : ℚ) • basis ℚ twoLocalCocycle g` outside
`twoLocalOrder` stabilizing `PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder` on both the left
and the right. -/
noncomputable def twoLocalMultiplier :
    WeakCrossedProduct ℚ ℚ (Multiplicative (ZMod 2)) twoLocalCocycle :=
  (1 / 2 : ℚ) • basis ℚ twoLocalCocycle twoGen

/-- Definitional unfolding of `twoLocalMultiplier`. -/
theorem twoLocalMultiplier_def :
    twoLocalMultiplier =
      (1 / 2 : ℚ) • basis ℚ twoLocalCocycle (Multiplicative.ofAdd (1 : ZMod 2)) := (rfl)

/-- `twoLocalMultiplier` belongs to both `(PaperLib.Subalgebra.jacobsonSubmodule
twoLocalOrder).leftOrder` and `(PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder).rightOrder`,
yet does not belong to `twoLocalOrder`. -/
theorem twoLocalMultiplier_mem_leftOrder_and_rightOrder_and_notMem :
    twoLocalMultiplier ∈ (PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder).leftOrder ∧
      twoLocalMultiplier ∈ (PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder).rightOrder ∧
      twoLocalMultiplier ∉ twoLocalOrder := by
  have hnotMem : twoLocalMultiplier ∉ twoLocalOrder := by
    rw [twoLocalOrder_def, twoLocalMultiplier_def, smul_basis_mem_weakCrossedProductOrder_iff,
      _root_.Algebra.mem_bot]
    rintro ⟨r, hr⟩
    have hmul : algebraMap TwoLocal ℚ (2 * r) = 1 := by rw [map_mul, map_ofNat, hr]; norm_num
    have h2r : (2 : TwoLocal) * r = 1 := IsFractionRing.injective _ ℚ (hmul.trans (map_one _).symm)
    exact not_isUnit_two_in_twoLocal (IsUnit.of_mul_eq_one _ h2r)
  have hmul_mem : ∀ m ∈ PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder,
      twoLocalMultiplier * m ∈ PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder ∧
        m * twoLocalMultiplier ∈ PaperLib.Subalgebra.jacobsonSubmodule twoLocalOrder := by
    rintro _ ⟨a, haJ, rfl⟩
    have ha_ker : twoLocalAugHom a = 0 := by rwa [← RingHom.mem_ker, ker_twoLocalAugHom]
    have hc0_max := (twoLocalResHom_mem_maximalIdeal_iff _).mp ha_ker
    obtain ⟨d, hd⟩ : ∃ d : TwoLocal, twoLocalCoord a 1 = 2 * d := by
      obtain ⟨y, heq⟩ := IsLocalization.surj twoLocalPrimeIdeal.primeCompl (twoLocalCoord a 1)
      rcases y with ⟨n, s⟩; dsimp at heq
      have hn_mem : n ∈ twoLocalPrimeIdeal := by
        by_contra hn
        have hu_n := (IsLocalization.AtPrime.isUnit_to_map_iff TwoLocal twoLocalPrimeIdeal n).mpr hn
        have hnu : ¬ IsUnit (twoLocalCoord a 1) :=
          mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hc0_max)
        exact hnu (IsUnit.mul_iff.mp (heq.symm ▸ hu_n)).1
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hn_mem
      refine ⟨IsLocalization.mk' TwoLocal k s, ?_⟩
      apply (IsLocalization.map_units TwoLocal s).mul_left_inj.mp
      have hmk := IsLocalization.mk'_spec' TwoLocal k s
      rw [heq, map_mul, map_ofNat, mul_assoc, mul_comm (IsLocalization.mk' TwoLocal k s), hmk]
    have : Module.Finite TwoLocal twoLocalOrder := isOrder_twoLocalOrder.finite
    have h2J : algebraMap TwoLocal twoLocalOrder 2 ∈ Ring.jacobson twoLocalOrder :=
      TauCeti.Ring.algebraMap_mem_jacobson two_mem_jacobson_twoLocal
    let ug : twoLocalOrder :=
      ⟨basis ℚ twoLocalCocycle twoGen, basis_mem_weakCrossedProductOrder twoGen⟩
    let w : twoLocalOrder :=
      algebraMap TwoLocal twoLocalOrder d * ug +
        algebraMap TwoLocal twoLocalOrder (twoLocalCoord a twoGen) *
          algebraMap TwoLocal twoLocalOrder 2
    have hwJ : w ∈ Ring.jacobson twoLocalOrder :=
      (Ring.jacobson twoLocalOrder).add_mem
        ((Ring.jacobson twoLocalOrder).mul_mem_left _ basis_g_mem_jacobson_twoLocalOrder)
        ((Ring.jacobson twoLocalOrder).mul_mem_left _ h2J)
    have hM : twoLocalMultiplier =
        (0 : ℚ) • basis ℚ twoLocalCocycle 1 + (1 / 2 : ℚ) • basis ℚ twoLocalCocycle twoGen := by
      change (1 / 2 : ℚ) • basis ℚ twoLocalCocycle twoGen = _; simp
    have hw_coe : w.1 =
        (2 * algebraMap TwoLocal ℚ (twoLocalCoord a twoGen)) • basis ℚ twoLocalCocycle 1 +
        (algebraMap TwoLocal ℚ d) • basis ℚ twoLocalCocycle twoGen := by
      change (algebraMap TwoLocal twoLocalOrder d : WeakCrossedProduct ℚ ℚ _ twoLocalCocycle) *
          basis ℚ twoLocalCocycle twoGen +
        (algebraMap TwoLocal twoLocalOrder (twoLocalCoord a twoGen) :
          WeakCrossedProduct ℚ ℚ _ _) *
          (algebraMap TwoLocal twoLocalOrder 2 : WeakCrossedProduct ℚ ℚ _ _) = _
      rw [algebraMap_twoLocalOrder_coe, algebraMap_twoLocalOrder_coe,
        algebraMap_twoLocalOrder_coe, map_ofNat,
        ← one_smul ℚ (basis ℚ twoLocalCocycle twoGen), smul_basis_mul_smul_basis,
        smul_basis_mul_smul_basis]
      simp only [one_smul, smul_one, mul_one, one_mul, twoLocalCocycle_toFun, true_or, ↓reduceIte]
      rw [mul_comm _ 2, add_comm]
    have hleft : twoLocalMultiplier * a.1 = w.1 := by
      rw [hM, twoLocalOrder_decomp a, twoLocal_linear_mul, hw_coe, hd, map_mul, map_ofNat]
      exact twoLocal_lin_eq (by ring) (by ring)
    have hright : a.1 * twoLocalMultiplier = twoLocalMultiplier * a.1 := by
      rw [hM, twoLocalOrder_decomp a, twoLocal_linear_mul, twoLocal_linear_mul]
      exact twoLocal_lin_eq (by ring) (by ring)
    exact ⟨⟨w, hwJ, hleft.symm⟩, ⟨w, hwJ, (hright.trans hleft).symm⟩⟩
  exact ⟨Submodule.mem_leftOrder_iff.mpr fun m hm ↦ (hmul_mem m hm).1,
    Submodule.mem_rightOrder_iff.mpr fun m hm ↦ (hmul_mem m hm).2, hnotMem⟩

/-- **Concrete separation theorem.** The `ℤ_{(2)}`-order `twoLocalOrder` is neither left hereditary
nor right hereditary. -/
theorem not_isHereditary_and_not_isRightHereditaryRing_twoLocalOrder :
    ¬ Ring.IsHereditary twoLocalOrder ∧ ¬ IsRightHereditaryRing twoLocalOrder := by
  have : Module.Finite (Localization.AtPrime twoLocalPrimeIdeal) twoLocalOrder :=
    isOrder_twoLocalOrder.finite
  have : IsSimpleRing (twoLocalOrder ⧸ Ring.jacobson twoLocalOrder) :=
    isSimpleRing_quotient_jacobson_twoLocalOrder
  obtain ⟨hL, hR, hnot⟩ := twoLocalMultiplier_mem_leftOrder_and_rightOrder_and_notMem
  exact ⟨PaperLib.Subalgebra.not_isHereditary_of_local_of_leftOrder_jacobsonSubmodule ℚ
      not_isField_twoLocal twoLocalOrder ⟨twoLocalMultiplier, hL, hnot⟩,
    PaperLib.Subalgebra.not_isRightHereditaryRing_of_local_of_rightOrder_jacobsonSubmodule ℚ
      not_isField_twoLocal twoLocalOrder ⟨twoLocalMultiplier, hR, hnot⟩⟩

end TwoLocalWitness

end PaperLib.Algebra.WeakCrossedProduct
