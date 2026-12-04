module

public import PaperLib.AlgebraicGeometry.Curves.Clifford
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Theta Characteristics, Double Covers, Beauville's Exact Sequence, and Genus-One Vanishing

This module develops reusable theory for theta characteristics and $2$-torsion line bundles on
regular proper curves, finite-group actions on $4$-element theta sets, Beauville's exact sequence
for branched double covers, and genus-$1$ ineffective $2$-torsion vanishing:

1. **Theta characteristics and the $2$-torsion Picard subgroup**
   (`TauCeti.AlgebraicGeometry.LineBundleClass.IsThetaCharacteristic`,
   `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsThetaCharacteristic`,
   `TauCeti.AlgebraicGeometry.LineBundleClass.thetaCharacteristics`,
   `TauCeti.AlgebraicGeometry.LineBundleClass.twoTorsionSubgroup`,
   `TauCeti.AlgebraicGeometry.LineBundleClass.twoTorsionSubgroupEquivThetaCharacteristics`).
2. **Orbit-stabilizer theorem on $4$-element theta sets**
   (`MulAction.card_orbit_ne_three_of_not_three_dvd`,
   `MulAction.card_orbit_eq_one_or_two_of_card_eq_four`,
   `MulAction.exists_ne_fixed_of_card_eq_four`,
   `MulAction.card_fixedPoints_eq_zero_two_or_four_of_card_eq_four`,
   `TauCeti.AlgebraicGeometry.LineBundleClass.exists_ne_one_fixed_twoTorsion_of_card_eq_four`,
   `MulAction.exists_card_eq_four_unique_fixed_of_zmod3`).
3. **Beauville's exact sequence for branched double covers (repaired with `[Nonempty R]`)**
   (`TauCeti.AlgebraicGeometry.diagZMod2`, `TauCeti.AlgebraicGeometry.diagZMod2_injective`,
   `TauCeti.AlgebraicGeometry.not_injective_diagZMod2_empty`,
   `TauCeti.AlgebraicGeometry.ker_diagZMod2_empty_eq_top`,
   `TauCeti.AlgebraicGeometry.doubleCoverPicQuotient`,
   `TauCeti.AlgebraicGeometry.exact_diagZMod2_doubleCoverPicQuotientMk`,
   `TauCeti.AlgebraicGeometry.natCard_doubleCoverPicQuotient`,
   `TauCeti.AlgebraicGeometry.indicatorZMod2_notMem_range_diagZMod2`).
4. **Beauville's theorem on invariant theta characteristics of branched double covers**
   (`TauCeti.AlgebraicGeometry.ramDivClass`, `TauCeti.AlgebraicGeometry.thetaCoverDual`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_rep_sq`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_rep_dual`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_rep_eq_or_eq_dual`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_h0_eq_add_h1`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_h0_modEq_two`,
   `TauCeti.AlgebraicGeometry.doubleCover_theta_h0_zmod2`).
5. **Genus-$1$ ineffective $2$-torsion vanishing**
   (`TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_zero_of_mem_twoTorsionSubgroup`,
   `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_eq_zero_of_eulerDegree_eq_zero_of_ne_one`,
   `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_and_h1_eq_zero_of_genus_eq_one`,
   `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_and_h1_eq_zero_of_genus_eq_one_of_twoTorsion`).

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsThetaCharacteristic`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsThetaCharacteristic`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.thetaCharacteristics`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.twoTorsionSubgroup`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.twoTorsionSubgroupEquivThetaCharacteristics`
* `MulAction.exists_ne_fixed_of_card_eq_four`,
  `MulAction.card_fixedPoints_eq_zero_two_or_four_of_card_eq_four`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.exists_ne_one_fixed_twoTorsion_of_card_eq_four`
* `TauCeti.AlgebraicGeometry.diagZMod2`, `TauCeti.AlgebraicGeometry.diagZMod2_injective`,
  `TauCeti.AlgebraicGeometry.not_injective_diagZMod2_empty`,
  `TauCeti.AlgebraicGeometry.doubleCoverPicQuotient`,
  `TauCeti.AlgebraicGeometry.exact_diagZMod2_doubleCoverPicQuotientMk`,
  `TauCeti.AlgebraicGeometry.natCard_doubleCoverPicQuotient`,
  `TauCeti.AlgebraicGeometry.nontrivial_doubleCoverPicQuotient_fin2`
* `TauCeti.AlgebraicGeometry.ramDivClass`, `TauCeti.AlgebraicGeometry.thetaCoverDual`,
  `TauCeti.AlgebraicGeometry.doubleCover_theta_rep_dual`,
  `TauCeti.AlgebraicGeometry.doubleCover_theta_rep_eq_or_eq_dual`,
  `TauCeti.AlgebraicGeometry.doubleCover_theta_h0_eq_add_h1`,
  `TauCeti.AlgebraicGeometry.doubleCover_theta_h0_modEq_two`
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_and_h1_eq_zero_of_genus_eq_one`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.h0_and_h1_eq_zero_of_genus_eq_one_of_twoTorsion`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_of_genus_eq_zero_of_eulerDegree_eq`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_one_of_genus_eq_one_of_canonical`
-/

@[expose] public section

open CategoryTheory _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-! ### Theta characteristics and the $2$-torsion subgroup of `LineBundleClass` -/

namespace LineBundleClass

variable {X Y : Scheme.{u}}

/-- A line-bundle class `L` on `X` is a **theta characteristic** relative to `ω` if
$L^{\otimes 2} = \omega$ in `LineBundleClass X`. -/
def IsThetaCharacteristic (ω L : LineBundleClass X) : Prop := L ^ 2 = ω

/-- Definitional equation for `LineBundleClass.IsThetaCharacteristic`. -/
theorem isThetaCharacteristic_def (ω L : LineBundleClass X) :
    IsThetaCharacteristic ω L = (L ^ 2 = ω) := rfl

/-- A line-bundle class `L` is a theta characteristic relative to `ω` iff `L ^ 2 = ω`. -/
@[simp, grind =]
theorem isThetaCharacteristic_iff (ω L : LineBundleClass X) :
    IsThetaCharacteristic ω L ↔ L ^ 2 = ω := Iff.rfl

/-- The set of all theta characteristics on `X` relative to `ω`. -/
def thetaCharacteristics (ω : LineBundleClass X) : Set (LineBundleClass X) :=
  {L : LineBundleClass X | IsThetaCharacteristic ω L}

/-- Definitional equation for `LineBundleClass.thetaCharacteristics`. -/
theorem thetaCharacteristics_def (ω : LineBundleClass X) :
    thetaCharacteristics ω = {L : LineBundleClass X | IsThetaCharacteristic ω L} := rfl

/-- Membership characterization for `LineBundleClass.thetaCharacteristics ω`. -/
@[simp, grind =]
theorem mem_thetaCharacteristics_iff (ω L : LineBundleClass X) :
    L ∈ thetaCharacteristics ω ↔ L ^ 2 = ω := Iff.rfl

/-- The **$2$-torsion subgroup** $\mathrm{Pic}(X)[2]$ of `LineBundleClass X`. -/
noncomputable def twoTorsionSubgroup (X : Scheme.{u}) : Subgroup (LineBundleClass X) where
  carrier := {η : LineBundleClass X | η ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    change (a * b) ^ 2 = 1
    have ha' : a ^ 2 = 1 := ha
    have hb' : b ^ 2 = 1 := hb
    rw [mul_pow, ha', hb', mul_one]
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    have ha' : a ^ 2 = 1 := ha
    rw [inv_pow, ha', inv_one]

/-- Definitional equation for the carrier of `LineBundleClass.twoTorsionSubgroup X`. -/
theorem twoTorsionSubgroup_def (X : Scheme.{u}) :
    (twoTorsionSubgroup X : Set (LineBundleClass X)) = {η : LineBundleClass X | η ^ 2 = 1} := rfl

/-- A line-bundle class `η` lies in `twoTorsionSubgroup X` iff `η ^ 2 = 1`. -/
@[simp, grind =]
theorem mem_twoTorsionSubgroup_iff (η : LineBundleClass X) :
    η ∈ twoTorsionSubgroup X ↔ η ^ 2 = 1 := Iff.rfl

/-- Relative to `1`, theta characteristics coincide with `twoTorsionSubgroup X`. -/
theorem thetaCharacteristics_one (X : Scheme.{u}) :
    thetaCharacteristics (1 : LineBundleClass X) =
      (twoTorsionSubgroup X : Set (LineBundleClass X)) := rfl

/-- Twisting a theta characteristic `L` by `η` yields a theta characteristic iff `η` is
$2$-torsion. -/
theorem isThetaCharacteristic_mul_iff_mem_twoTorsionSubgroup {ω L : LineBundleClass X}
    (hL : IsThetaCharacteristic ω L) (η : LineBundleClass X) :
    IsThetaCharacteristic ω (η * L) ↔ η ∈ twoTorsionSubgroup X := by
  rw [isThetaCharacteristic_iff, mem_twoTorsionSubgroup_iff, mul_pow, hL]
  exact ⟨fun h ↦ mul_right_cancel (by rw [h, one_mul]), fun h ↦ by rw [h, one_mul]⟩

/-- The ratio $L_1 \otimes L_2^{-1}$ of two theta characteristics for the same `ω` is
$2$-torsion. -/
theorem mul_inv_mem_twoTorsionSubgroup_of_isThetaCharacteristic {ω L₁ L₂ : LineBundleClass X}
    (h₁ : IsThetaCharacteristic ω L₁) (h₂ : IsThetaCharacteristic ω L₂) :
    L₁ * L₂⁻¹ ∈ twoTorsionSubgroup X := by
  rw [mem_twoTorsionSubgroup_iff, mul_pow, inv_pow, h₁, h₂, mul_inv_cancel]

/-- **Torsor bijection**: fixing `L₀` identifies `twoTorsionSubgroup X` bijectively with
`thetaCharacteristics ω` via `η ↦ η * L₀`. -/
noncomputable def twoTorsionSubgroupEquivThetaCharacteristics {ω L₀ : LineBundleClass X}
    (hL₀ : IsThetaCharacteristic ω L₀) : twoTorsionSubgroup X ≃ thetaCharacteristics ω where
  toFun η := ⟨(η : LineBundleClass X) * L₀,
    (isThetaCharacteristic_mul_iff_mem_twoTorsionSubgroup hL₀ η).mpr η.property⟩
  invFun L := ⟨L.1 * L₀⁻¹, mul_inv_mem_twoTorsionSubgroup_of_isThetaCharacteristic L.2 hL₀⟩
  left_inv η := Subtype.ext (mul_inv_cancel_right (η : LineBundleClass X) L₀)
  right_inv L := Subtype.ext (inv_mul_cancel_right L.1 L₀)

/-- Forward evaluation of `twoTorsionSubgroupEquivThetaCharacteristics hL₀` sends `η` to
`η * L₀`. -/
@[simp]
theorem twoTorsionSubgroupEquivThetaCharacteristics_apply {ω L₀ : LineBundleClass X}
    (hL₀ : IsThetaCharacteristic ω L₀) (η : twoTorsionSubgroup X) :
    (twoTorsionSubgroupEquivThetaCharacteristics hL₀ η : LineBundleClass X) =
      (η : LineBundleClass X) * L₀ := rfl

/-- Inverse evaluation of `twoTorsionSubgroupEquivThetaCharacteristics hL₀` sends `L` to
`L * L₀⁻¹`. -/
@[simp]
theorem twoTorsionSubgroupEquivThetaCharacteristics_symm_apply {ω L₀ : LineBundleClass X}
    (hL₀ : IsThetaCharacteristic ω L₀) (L : thetaCharacteristics ω) :
    ((twoTorsionSubgroupEquivThetaCharacteristics hL₀).symm L : LineBundleClass X) =
      (L : LineBundleClass X) * L₀⁻¹ := rfl

/-- Pullback along a scheme morphism preserves theta characteristics. -/
theorem pullback_isThetaCharacteristic (f : X ⟶ Y) {ω L : LineBundleClass Y}
    (h : IsThetaCharacteristic ω L) : IsThetaCharacteristic (pullback f ω) (pullback f L) := by
  rw [isThetaCharacteristic_iff, ← pullbackHom_apply, ← map_pow, pullbackHom_apply, h]

/-- Pullback along a scheme morphism preserves the $2$-torsion subgroup. -/
theorem pullback_mem_twoTorsionSubgroup (f : X ⟶ Y) {η : LineBundleClass Y}
    (h : η ∈ twoTorsionSubgroup Y) : pullback f η ∈ twoTorsionSubgroup X := by
  rw [mem_twoTorsionSubgroup_iff, ← pullback_one f]
  exact pullback_isThetaCharacteristic f h

end LineBundleClass

namespace InvertibleSheaf

variable {X : Scheme.{u}}

/-- An invertible sheaf `L` on `X` is a **theta characteristic** relative to `ω` if
`[L]^2 = [ω]` in `LineBundleClass X`. -/
def IsThetaCharacteristic (ω L : InvertibleSheaf X) : Prop :=
  LineBundleClass.IsThetaCharacteristic (LineBundleClass.mk ω) (LineBundleClass.mk L)

/-- Definitional equation for `InvertibleSheaf.IsThetaCharacteristic`. -/
theorem isThetaCharacteristic_def (ω L : InvertibleSheaf X) :
    IsThetaCharacteristic ω L =
      LineBundleClass.IsThetaCharacteristic (LineBundleClass.mk ω) (LineBundleClass.mk L) := rfl

/-- An invertible sheaf `L` is a theta characteristic relative to `ω` iff `[L] ^ 2 = [ω]`. -/
@[simp, grind =]
theorem isThetaCharacteristic_iff (ω L : InvertibleSheaf X) :
    IsThetaCharacteristic ω L ↔ (LineBundleClass.mk L) ^ 2 = LineBundleClass.mk ω := Iff.rfl

/-- Sheaf-isomorphism characterization: `IsThetaCharacteristic ω L` iff
$L \otimes L \cong \omega$. -/
theorem isThetaCharacteristic_iff_nonempty_iso (ω L : InvertibleSheaf X) :
    IsThetaCharacteristic ω L ↔ Nonempty ((tensorProduct L L).obj ≅ ω.obj) := by
  rw [isThetaCharacteristic_iff, sq, ← LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_eq_mk_iff]

/-- Being a theta characteristic is invariant under isomorphism of both `ω` and `L`. -/
theorem isThetaCharacteristic_congr {ω₁ ω₂ L₁ L₂ : InvertibleSheaf X}
    (eω : ω₁.obj ≅ ω₂.obj) (eL : L₁.obj ≅ L₂.obj) :
    IsThetaCharacteristic ω₁ L₁ ↔ IsThetaCharacteristic ω₂ L₂ := by
  rw [isThetaCharacteristic_iff, isThetaCharacteristic_iff,
    LineBundleClass.mk_eq_mk_iff.mpr ⟨eω⟩, LineBundleClass.mk_eq_mk_iff.mpr ⟨eL⟩]

end InvertibleSheaf

end TauCeti.AlgebraicGeometry

/-! ### Orbit-stabilizer theorem for finite groups acting on $4$-element theta sets -/

namespace MulAction

section FourElementAction

variable {G α : Type*} [Group G] [Fintype G] [MulAction G α]

/-- If $3 \nmid |G|$, no orbit of a $G$-action can have cardinality $3$. -/
theorem card_orbit_ne_three_of_not_three_dvd (hG : ¬ 3 ∣ Fintype.card G) (x : α) :
    Nat.card (orbit G x) ≠ 3 := by
  intro h3
  have hdvd : Nat.card (orbit G x) ∣ Fintype.card G := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer G x)]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer G x)
    rw [Nat.card_eq_fintype_card] at hmul
    exact ⟨Nat.card (stabilizer G x), hmul⟩
  rw [h3] at hdvd; exact hG hdvd

/-- When a finite group $G$ with $3 \nmid |G|$ acts on a $4$-element type $\alpha$ fixing $x_0$,
the orbit of any $x \ne x_0$ has cardinality $1$ or $2$. -/
theorem card_orbit_eq_one_or_two_of_card_eq_four [Fintype α] (hα : Fintype.card α = 4)
    (hG : ¬ 3 ∣ Fintype.card G) {x₀ : α} (hx₀ : ∀ g : G, g • x₀ = x₀) {x : α} (hne : x ≠ x₀) :
    Nat.card (orbit G x) = 1 ∨ Nat.card (orbit G x) = 2 := by
  classical
  have hnotmem : x₀ ∉ orbit G x := by
    rintro ⟨g, hg⟩
    have h1 := congrArg (fun y ↦ g⁻¹ • y) hg
    rw [inv_smul_smul, hx₀] at h1; exact hne h1
  have hle3 : Nat.card (orbit G x) ≤ 3 := by
    let f : orbit G x → {y : α // y ≠ x₀} := fun y ↦ ⟨y.1, fun hEq ↦ hnotmem (hEq ▸ y.2)⟩
    have hinj : Function.Injective f := fun _ _ hEq ↦
      Subtype.ext (congrArg (fun z : {y : α // y ≠ x₀} ↦ z.1) hEq)
    have hle := Nat.card_le_card_of_injective f hinj
    have hsub : Nat.card {y : α // y ≠ x₀} = 3 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα]
    omega
  have hpos : 0 < Nat.card (orbit G x) :=
    have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩; Nat.card_pos
  have hne3 := card_orbit_ne_three_of_not_three_dvd hG x
  omega

/-- **Four-theta orbit-stabilizer theorem**: if a finite group $G$ with $3 \nmid |G|$ acts on a
$4$-element type $\alpha$ fixing $x_0$, then $G$ fixes at least one other element $x \ne x_0$. -/
theorem exists_ne_fixed_of_card_eq_four [Fintype α] (hα : Fintype.card α = 4)
    (hG : ¬ 3 ∣ Fintype.card G) {x₀ : α} (hx₀ : ∀ g : G, g • x₀ = x₀) :
    ∃ x : α, x ≠ x₀ ∧ ∀ g : G, g • x = x := by
  classical
  have hcompl_card : (Finset.univ.erase x₀).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hα]
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase x₀).card)
  have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.mp hx₁).1
  rcases card_orbit_eq_one_or_two_of_card_eq_four hα hG hx₀ hx₁_ne with h1 | h2
  · refine ⟨x₁, hx₁_ne, fun g ↦ ?_⟩
    have hsub : Subsingleton (orbit G x₁) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (hsub.elim ⟨g • x₁, mem_orbit x₁ g⟩ ⟨x₁, mem_orbit_self x₁⟩)
  · let O : Finset α := Finset.univ.filter (fun y ↦ y ∈ orbit G x₁)
    have hO_card : O.card = 2 := by rw [← h2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hx₀_notMem_O : x₀ ∉ O := fun hmem ↦ by
      obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hmem).2
      have h1 := congrArg (fun y ↦ g⁻¹ • y) hg
      rw [inv_smul_smul, hx₀] at h1; exact hx₁_ne h1
    let S : Finset α := insert x₀ O
    have hS_card : S.card = 3 := by rw [Finset.card_insert_of_notMem hx₀_notMem_O, hO_card]
    let R : Finset α := Finset.univ \ S
    have hR_card : R.card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hα, hS_card]
    obtain ⟨x₃, hR_eq⟩ := Finset.card_eq_one.mp hR_card
    have hx₃_notS : x₃ ∉ S := (Finset.mem_sdiff.mp (hR_eq ▸ Finset.mem_singleton_self x₃)).2
    have hx₃_ne : x₃ ≠ x₀ := fun hEq ↦ hx₃_notS (hEq ▸ Finset.mem_insert_self x₀ O)
    refine ⟨x₃, hx₃_ne, fun g ↦ ?_⟩
    have hgx₃_mem : g • x₃ ∈ R := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hmem with hEq | hO
      · have h1 := congrArg (fun y ↦ g⁻¹ • y) hEq
        rw [inv_smul_smul, hx₀] at h1; exact hx₃_ne h1
      · obtain ⟨h, hh⟩ := (Finset.mem_filter.mp hO).2
        have hmemO : x₃ ∈ O := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, g⁻¹ * h, ?_⟩
          change (g⁻¹ * h) • x₁ = x₃
          rw [mul_smul, show h • x₁ = g • x₃ from hh, inv_smul_smul]
        exact hx₃_notS (Finset.mem_insert_of_mem hmemO)
    exact Finset.mem_singleton.mp (hR_eq ▸ hgx₃_mem)

/-- For any action of a finite group $G$ with $3 \nmid |G|$ on a $4$-element type $\alpha$, the
number of fixed points is $0$, $2$, or $4$. -/
theorem card_fixedPoints_eq_zero_two_or_four_of_card_eq_four [Fintype α] (hα : Fintype.card α = 4)
    (hG : ¬ 3 ∣ Fintype.card G) :
    Nat.card (fixedPoints G α) = 0 ∨ Nat.card (fixedPoints G α) = 2 ∨
      Nat.card (fixedPoints G α) = 4 := by
  classical
  have hle : Nat.card (fixedPoints G α) ≤ 4 := by
    rw [← hα, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hne1 : Nat.card (fixedPoints G α) ≠ 1 := by
    intro h1
    obtain ⟨⟨x₀, hx₀⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (fixedPoints G α))).1
    obtain ⟨x₁, hne, hx₁⟩ := exists_ne_fixed_of_card_eq_four hα hG hx₀
    have hsub : Subsingleton (fixedPoints G α) := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact hne (congrArg Subtype.val (hsub.elim ⟨x₁, hx₁⟩ ⟨x₀, hx₀⟩))
  have hne3 : Nat.card (fixedPoints G α) ≠ 3 := by
    intro h3
    let F : Finset α := Finset.univ.filter (fun y ↦ y ∈ fixedPoints G α)
    have hF_card : F.card = 3 := by rw [← h3, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hR_card : (Finset.univ \ F).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hα, hF_card]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hR_card
    have hx_notF : x ∉ F := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
    have hx_fixed : x ∈ fixedPoints G α := fun g ↦ by
      have hgx : g • x ∈ Finset.univ \ F := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        have hEq : x = g • x := by
          have := (Finset.mem_filter.mp hmem).2 g⁻¹; rwa [inv_smul_smul] at this
        exact hx_notF (hEq.symm ▸ hmem)
      exact Finset.mem_singleton.mp (hx_eq ▸ hgx)
    exact hx_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_fixed⟩)
  omega

/-- Sharpness counterexample when $3 \mid |G|$: $\mathbb{Z}/3\mathbb{Z}$ acting on `Option (ZMod 3)`
fixes `none` and fixes no other element. -/
theorem exists_card_eq_four_unique_fixed_of_zmod3 :
    let act : MulAction (Multiplicative (ZMod 3)) (Option (ZMod 3)) :=
      { smul := fun g o ↦ o.map (fun a ↦ Multiplicative.toAdd g + a)
        one_smul := fun o ↦ by
          cases o with
          | none => rfl
          | some a => exact congrArg some (zero_add a)
        mul_smul := fun g₁ g₂ o ↦ by
          cases o with
          | none => rfl
          | some a =>
            exact congrArg some (add_assoc (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂) a) }
    Fintype.card (Option (ZMod 3)) = 4 ∧
      (∀ g : Multiplicative (ZMod 3), act.smul g none = none) ∧
      ¬ ∃ x : Option (ZMod 3), x ≠ none ∧ ∀ g : Multiplicative (ZMod 3), act.smul g x = x := by
  refine ⟨by decide, fun _ ↦ rfl, ?_⟩
  rintro ⟨x, hne, hfix⟩
  cases x with
  | none => exact hne rfl
  | some a =>
    have h1 := hfix (Multiplicative.ofAdd (1 : ZMod 3))
    change some ((1 : ZMod 3) + a) = some a at h1
    fin_cases a <;> exact absurd h1 (by decide)

end FourElementAction

end MulAction

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- Induced group action of `G` on `LineBundleClass.twoTorsionSubgroup X` from any
`MulDistribMulAction G (LineBundleClass X)`. -/
@[instance_reducible]
def twoTorsionMulAction {X : Scheme.{u}} (G : Type*) [Group G]
    [MulDistribMulAction G (LineBundleClass X)] : MulAction G (twoTorsionSubgroup X) where
  smul g η := ⟨g • (η : LineBundleClass X), by
    rw [mem_twoTorsionSubgroup_iff, ← smul_pow', η.2, smul_one]⟩
  one_smul _ := Subtype.ext (one_smul G _)
  mul_smul g₁ g₂ _ := Subtype.ext (mul_smul g₁ g₂ _)

/-- Under `twoTorsionMulAction`, scalar multiplication by `g` on `twoTorsionSubgroup X` agrees on
underlying line-bundle classes with the ambient action on `LineBundleClass X`. -/
@[simp]
theorem twoTorsionMulAction_smul_val {X : Scheme.{u}} {G : Type*} [Group G]
    [MulDistribMulAction G (LineBundleClass X)] (g : G) (η : twoTorsionSubgroup X) :
    let := twoTorsionMulAction (X := X) G
    ((g • η : twoTorsionSubgroup X) : LineBundleClass X) = g • (η : LineBundleClass X) := rfl

/-- **Existence of a nontrivial invariant $2$-torsion line bundle**: if a finite group $G$ with
$3 \nmid |G|$ acts on `LineBundleClass X` by group automorphisms and $|\mathrm{Pic}(X)[2]| = 4$,
then there exists a nontrivial $G$-invariant $2$-torsion class $\eta \in \mathrm{Pic}(X)[2]$. -/
theorem exists_ne_one_fixed_twoTorsion_of_card_eq_four {X : Scheme.{u}} {G : Type*} [Group G]
    [Fintype G] [MulDistribMulAction G (LineBundleClass X)] [Fintype (twoTorsionSubgroup X)]
    (hcard : Fintype.card (twoTorsionSubgroup X) = 4) (hG : ¬ 3 ∣ Fintype.card G) :
    ∃ η ∈ twoTorsionSubgroup X, η ≠ 1 ∧ ∀ g : G, g • η = η := by
  let : MulAction G (twoTorsionSubgroup X) := twoTorsionMulAction G
  obtain ⟨η, hne, hfix⟩ := MulAction.exists_ne_fixed_of_card_eq_four hcard hG
    (x₀ := (1 : twoTorsionSubgroup X)) (fun g ↦ Subtype.ext (smul_one g))
  exact ⟨η.1, η.2, fun hEq ↦ hne (Subtype.ext hEq), fun g ↦ congrArg Subtype.val (hfix g)⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Beauville's exact sequence for branched double covers (repaired with `[Nonempty R]`) -/

namespace TauCeti.AlgebraicGeometry

section BeauvilleExactSequence

/-- The diagonal embedding $\mathbb{Z}/2 \to (\mathbb{Z}/2)^R$, $c \mapsto (c, \dots, c)$. -/
def diagZMod2 (R : Type*) : ZMod 2 →+ (R → ZMod 2) where
  toFun c _ := c
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional equation for `diagZMod2 R`. -/
theorem diagZMod2_def (R : Type*) (c : ZMod 2) : diagZMod2 R c = fun _ ↦ c := rfl

/-- Pointwise evaluation of the diagonal map `diagZMod2 R`. -/
@[simp, grind =]
theorem diagZMod2_apply (R : Type*) (c : ZMod 2) (r : R) : diagZMod2 R c r = c := rfl

/-- **Repaired injectivity in Beauville's sequence**: when $R$ is nonempty,
$\mathrm{diag} : \mathbb{Z}/2 \to (\mathbb{Z}/2)^R$ is injective. -/
theorem diagZMod2_injective (R : Type*) [Nonempty R] : Function.Injective (diagZMod2 R) :=
  fun _ _ h ↦ let ⟨r⟩ := ‹Nonempty R›; congrFun h r

/-- **Sharpness counterexample for étale double covers ($R = \emptyset$)**: when `R` is empty,
`diagZMod2 R` is not injective. -/
theorem not_injective_diagZMod2_of_isEmpty (R : Type*) [IsEmpty R] :
    ¬ Function.Injective (diagZMod2 R) := fun hinj ↦
  absurd (hinj (funext fun r ↦ isEmptyElim r) : (0 : ZMod 2) = 1) (by decide)

/-- Explicit counterexample on `Empty`: Beauville's sequence fails exactness at $\mathbb{Z}/2$
when the ramification locus is empty. -/
theorem not_injective_diagZMod2_empty : ¬ Function.Injective (diagZMod2 Empty) :=
  not_injective_diagZMod2_of_isEmpty Empty

/-- On `Empty`, the kernel of `diagZMod2 Empty` is `⊤` rather than `⊥`. -/
theorem ker_diagZMod2_empty_eq_top : (diagZMod2 Empty).ker = ⊤ := by
  ext c; simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_top, iff_true]
  exact funext fun r ↦ isEmptyElim r

/-- The image of `diagZMod2 R` is generated by the all-ones vector $(1, \dots, 1)$. -/
theorem range_diagZMod2_eq_zmultiples (R : Type*) :
    (diagZMod2 R).range = AddSubgroup.zmultiples (fun _ : R ↦ (1 : ZMod 2)) := by
  ext v; simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨c, rfl⟩
    fin_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, by ext r; exact one_zsmul (1 : ZMod 2)⟩
  · rintro ⟨n, rfl⟩; exact ⟨(n : ZMod 2), by ext r; simp [diagZMod2_apply]⟩

/-- An element $v \in (\mathbb{Z}/2)^R$ lies in $\mathrm{im}(\mathrm{diag})$ iff $v = 0$ or
$v = (1, \dots, 1)$. -/
@[grind =]
theorem mem_range_diagZMod2_iff (R : Type*) (v : R → ZMod 2) :
    v ∈ (diagZMod2 R).range ↔ v = 0 ∨ v = fun _ ↦ 1 := by
  simp only [AddMonoidHom.mem_range]
  exact ⟨fun ⟨c, hc⟩ ↦ by fin_cases c <;> [exact Or.inl hc.symm; exact Or.inr hc.symm],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩

/-- The canonical Beauville quotient $(\mathbb{Z}/2)^R / \langle (1, \dots, 1) \rangle$. -/
abbrev doubleCoverPicQuotient (R : Type*) : Type _ :=
  (R → ZMod 2) ⧸ (diagZMod2 R).range

/-- The canonical quotient homomorphism
$(\mathbb{Z}/2)^R \to \mathrm{doubleCoverPicQuotient}\,R$. -/
def doubleCoverPicQuotientMk (R : Type*) : (R → ZMod 2) →+ doubleCoverPicQuotient R :=
  QuotientAddGroup.mk' (diagZMod2 R).range

/-- Definitional equation for `doubleCoverPicQuotientMk R`. -/
theorem doubleCoverPicQuotientMk_def (R : Type*) :
    doubleCoverPicQuotientMk R = QuotientAddGroup.mk' (diagZMod2 R).range := rfl

/-- Surjectivity of `doubleCoverPicQuotientMk R`. -/
theorem doubleCoverPicQuotientMk_surjective (R : Type*) :
    Function.Surjective (doubleCoverPicQuotientMk R) :=
  QuotientAddGroup.mk'_surjective _

/-- Exactness of $0 \to \mathbb{Z}/2 \to (\mathbb{Z}/2)^R \to \mathrm{doubleCoverPicQuotient}\,R
\to 0$ at $(\mathbb{Z}/2)^R$. -/
theorem exact_diagZMod2_doubleCoverPicQuotientMk (R : Type*) :
    Function.Exact (diagZMod2 R) (doubleCoverPicQuotientMk R) := fun _ ↦ by
  rw [doubleCoverPicQuotientMk_def, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; rfl

/-- For finite nonempty $R$, the Beauville quotient has cardinality $2^{|R| - 1}$. -/
theorem natCard_doubleCoverPicQuotient (R : Type*) [Fintype R] [Nonempty R] :
    Nat.card (doubleCoverPicQuotient R) = 2 ^ (Fintype.card R - 1) := by
  classical
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (diagZMod2 R).range
  have hrange_card : Nat.card (diagZMod2 R).range = 2 := by
    rw [Nat.card_congr (AddEquiv.ofBijective (diagZMod2 R).rangeRestrict
      ⟨fun _ _ h ↦ diagZMod2_injective R (congrArg Subtype.val h),
        (diagZMod2 R).rangeRestrict_surjective⟩).toEquiv.symm,
      Nat.card_eq_fintype_card, ZMod.card 2]
  have htot : Nat.card (R → ZMod 2) = 2 ^ Fintype.card R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card 2]
  rw [htot, hrange_card] at hlag
  have hpow : 2 ^ Fintype.card R = 2 ^ (Fintype.card R - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  rw [hpow] at hlag
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hlag.symm

/-- Exactness of any additive homomorphism $\varphi : (\mathbb{Z}/2)^R \to Q$ whose kernel is
$\mathrm{im}(\mathrm{diag})$. -/
theorem exact_diagZMod2_of_ker_eq_range {R Q : Type*} [AddCommGroup Q]
    (φ : (R → ZMod 2) →+ Q) (hker : φ.ker = (diagZMod2 R).range) :
    Function.Exact (diagZMod2 R) φ := fun _ ↦ by rw [← AddMonoidHom.mem_ker, hker]; rfl

/-- Isomorphism `doubleCoverPicQuotient R ≃+ Q` for any surjective $\varphi : (\mathbb{Z}/2)^R
\to Q$ with kernel $\mathrm{im}(\mathrm{diag})$. -/
noncomputable def doubleCoverPicQuotientEquiv {R Q : Type*} [AddCommGroup Q]
    (φ : (R → ZMod 2) →+ Q) (hker : φ.ker = (diagZMod2 R).range)
    (hsurj : Function.Surjective φ) : doubleCoverPicQuotient R ≃+ Q :=
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Cardinality of a multiplicative Beauville quotient $Q \cong \mathrm{Pic}(C)^\sigma /
\pi^*\mathrm{Pic}(B)$: $|Q| = 2^{|R| - 1}$ when $R$ is finite nonempty. -/
theorem natCard_of_mulHom_ker_eq_zpowers {R Q : Type*} [Fintype R] [Nonempty R] [CommGroup Q]
    (φ : Multiplicative (R → ZMod 2) →* Q)
    (hker : φ.ker = Subgroup.zpowers (Multiplicative.ofAdd (fun _ : R ↦ (1 : ZMod 2))))
    (hsurj : Function.Surjective φ) : Nat.card Q = 2 ^ (Fintype.card R - 1) := by
  let ψ : (R → ZMod 2) →+ Additive Q :=
    { toFun := fun v ↦ Additive.ofMul (φ (Multiplicative.ofAdd v))
      map_zero' := by simp
      map_add' := fun v w ↦ by simp }
  have hψ_ker : ψ.ker = (diagZMod2 R).range := by
    rw [range_diagZMod2_eq_zmultiples]; ext v
    have h1 : v ∈ ψ.ker ↔ Multiplicative.ofAdd v ∈ φ.ker := Iff.rfl
    rw [h1, hker, Subgroup.mem_zpowers_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, Multiplicative.ofAdd.injective (by rw [ofAdd_zsmul]; exact hn)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, (ofAdd_zsmul n (fun _ : R ↦ (1 : ZMod 2))).symm⟩
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨v, hv⟩ := hsurj (Additive.toMul q)
    exact ⟨Multiplicative.toAdd v, by simp [ψ, hv]⟩
  rw [Nat.card_congr Additive.ofMul,
    ← Nat.card_congr (doubleCoverPicQuotientEquiv ψ hψ_ker hψ_surj).toEquiv,
    natCard_doubleCoverPicQuotient R]

/-- The indicator vector $\mathbf{1}_E \in (\mathbb{Z}/2)^R$ of $E \subseteq R$. -/
def indicatorZMod2 {R : Type*} [DecidableEq R] (E : Finset R) : R → ZMod 2 :=
  fun r ↦ if r ∈ E then 1 else 0

/-- Definitional equation for `indicatorZMod2 E`. -/
theorem indicatorZMod2_def {R : Type*} [DecidableEq R] (E : Finset R) :
    indicatorZMod2 E = fun r ↦ if r ∈ E then 1 else 0 := rfl

/-- Pointwise evaluation of the subset indicator vector `indicatorZMod2 E`. -/
@[simp, grind =]
theorem indicatorZMod2_apply {R : Type*} [DecidableEq R] (E : Finset R) (r : R) :
    indicatorZMod2 E r = if r ∈ E then 1 else 0 := rfl

/-- The indicator of a proper nonempty subset $E \subsetneq R$ does not lie in
$\mathrm{im}(\mathrm{diag})$. -/
theorem indicatorZMod2_notMem_range_diagZMod2 {R : Type*} [Fintype R] [DecidableEq R]
    {E : Finset R} (hne : E.Nonempty) (hproper : E ≠ Finset.univ) :
    indicatorZMod2 E ∉ (diagZMod2 R).range := by
  rw [mem_range_diagZMod2_iff]
  rintro (h0 | h1)
  · obtain ⟨r, hr⟩ := hne; have := congrFun h0 r; simp [hr] at this
  · apply hproper; ext r; simp only [Finset.mem_univ, iff_true]
    by_contra hr; have := congrFun h1 r; simp [hr] at this

/-- Two subset indicators differ by an element of $\mathrm{im}(\mathrm{diag})$ iff the subsets
are equal or complementary in $R$. -/
theorem indicatorZMod2_sub_mem_range_diagZMod2_iff {R : Type*} [Fintype R] [DecidableEq R]
    (E E' : Finset R) :
    indicatorZMod2 E - indicatorZMod2 E' ∈ (diagZMod2 R).range ↔
      E' = E ∨ E' = Finset.univ \ E := by
  rw [mem_range_diagZMod2_iff]
  constructor
  · rintro (h0 | h1)
    · left; ext r; have hr := congrFun h0 r
      simp only [Pi.sub_apply, indicatorZMod2_apply, Pi.zero_apply] at hr
      by_cases hE : r ∈ E <;> by_cases hE' : r ∈ E' <;> simp [hE, hE'] at hr ⊢
    · right; ext r; have hr := congrFun h1 r
      simp only [Pi.sub_apply, indicatorZMod2_apply, Finset.mem_sdiff, Finset.mem_univ,
        true_and] at hr ⊢
      by_cases hE : r ∈ E <;> by_cases hE' : r ∈ E' <;> simp [hE, hE'] at hr ⊢
  · rintro (rfl | rfl)
    · exact Or.inl (sub_self _)
    · right; ext r
      simp only [Pi.sub_apply, indicatorZMod2_apply, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hE : r ∈ E <;> simp [hE]

end BeauvilleExactSequence

/-! ### Theta characteristics on a branched double cover -/

section DoubleCoverThetaCharacteristics

/-- The line-bundle class $\mathcal{O}_X(E) = \prod_{r \in E} \mathcal{O}_X(r)$ attached to a
finite subset $E \subseteq R$ of point classes `pt : R → LineBundleClass X`. -/
noncomputable def ramDivClass {X : Scheme.{u}} {R : Type*} (pt : R → LineBundleClass X)
    (E : Finset R) : LineBundleClass X := ∏ r ∈ E, pt r

/-- Definitional equation for `ramDivClass pt E`. -/
theorem ramDivClass_def {X : Scheme.{u}} {R : Type*} (pt : R → LineBundleClass X) (E : Finset R) :
    ramDivClass pt E = ∏ r ∈ E, pt r := rfl

/-- The ramification divisor class of the empty subset is trivial. -/
@[simp]
theorem ramDivClass_empty {X : Scheme.{u}} {R : Type*} (pt : R → LineBundleClass X) :
    ramDivClass pt ∅ = 1 := Finset.prod_empty

/-- The ramification divisor class of a singleton `{r}` is `pt r`. -/
@[simp]
theorem ramDivClass_singleton {X : Scheme.{u}} {R : Type*} (pt : R → LineBundleClass X) (r : R) :
    ramDivClass pt {r} = pt r := Finset.prod_singleton pt r

/-- Complementation identity:
$\mathcal{O}_X(R \setminus E) = \mathcal{O}_X(R) \otimes \mathcal{O}_X(E)^{-1}$. -/
theorem ramDivClass_compl {X : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (pt : R → LineBundleClass X) (E : Finset R) :
    ramDivClass pt (Finset.univ \ E) = ramDivClass pt Finset.univ * (ramDivClass pt E)⁻¹ := by
  rw [ramDivClass_def, ramDivClass_def, ramDivClass_def]
  have hprod : (∏ r ∈ Finset.univ \ E, pt r) * (∏ r ∈ E, pt r) = ∏ r ∈ Finset.univ, pt r := by
    rw [← Finset.prod_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset (Finset.subset_univ E)]
  exact eq_mul_inv_of_mul_eq hprod

private lemma ramDivClass_sq_eq_pullback {C B : Scheme.{u}} {R : Type*} (π : C ⟶ B)
    (ramPtC : R → LineBundleClass C) (branchPtB : R → LineBundleClass B)
    (hram_sq : ∀ r, ramPtC r ^ 2 = LineBundleClass.pullback π (branchPtB r)) (E : Finset R) :
    ramDivClass ramPtC E ^ 2 = LineBundleClass.pullback π (ramDivClass branchPtB E) := by
  rw [ramDivClass_def, ramDivClass_def, ← Finset.prod_pow, ← LineBundleClass.pullbackHom_apply,
    map_prod]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [LineBundleClass.pullbackHom_apply, hram_sq r]

/-- The Beauville involution $(L, E) \mapsto (\omega_B \otimes L^{-1}, R \setminus E)$. -/
noncomputable def thetaCoverDual {B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (ωB : LineBundleClass B) (p : LineBundleClass B × Finset R) :
    LineBundleClass B × Finset R := (ωB * p.1⁻¹, Finset.univ \ p.2)

/-- Definitional equation for `thetaCoverDual ωB p`. -/
theorem thetaCoverDual_def {B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (ωB : LineBundleClass B) (p : LineBundleClass B × Finset R) :
    thetaCoverDual ωB p = (ωB * p.1⁻¹, Finset.univ \ p.2) := rfl

/-- First coordinate of the Beauville involution `thetaCoverDual ωB p`. -/
@[simp]
theorem thetaCoverDual_fst {B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (ωB : LineBundleClass B) (p : LineBundleClass B × Finset R) :
    (thetaCoverDual ωB p).1 = ωB * p.1⁻¹ := rfl

/-- Second coordinate of the Beauville involution `thetaCoverDual ωB p`. -/
@[simp]
theorem thetaCoverDual_snd {B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (ωB : LineBundleClass B) (p : LineBundleClass B × Finset R) :
    (thetaCoverDual ωB p).2 = Finset.univ \ p.2 := rfl

/-- `thetaCoverDual ωB` is an involution on `LineBundleClass B × Finset R`. -/
theorem thetaCoverDual_involutive {B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (ωB : LineBundleClass B) : Function.Involutive (thetaCoverDual (R := R) ωB) := by
  intro ⟨L, E⟩
  refine Prod.ext ?_ ?_
  · simp
  · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ E)

/-- **Beauville's theta square relation**: if $\pi^*$ is injective, $\mathcal{O}_C(r)^2 =
\pi^*\mathcal{O}_B(\pi(r))$, and $\kappa = \pi^* L \otimes \mathcal{O}_C(E)$ is a theta
characteristic relative to $\pi^*(\omega_B \otimes \rho)$, then
$L^{\otimes 2} = \omega_B \otimes \rho \otimes \mathcal{O}_B(\pi_* E)^{-1}$. -/
theorem doubleCover_theta_rep_sq {C B : Scheme.{u}} {R : Type*} (π : C ⟶ B)
    (ramPtC : R → LineBundleClass C) (branchPtB : R → LineBundleClass B)
    (ωB ρ : LineBundleClass B) (κ : LineBundleClass C) (L : LineBundleClass B) (E : Finset R)
    (hinj : Function.Injective (LineBundleClass.pullbackHom π))
    (hram_sq : ∀ r, ramPtC r ^ 2 = LineBundleClass.pullback π (branchPtB r))
    (hθ : LineBundleClass.IsThetaCharacteristic (LineBundleClass.pullback π (ωB * ρ)) κ)
    (hrep : κ = LineBundleClass.pullback π L * ramDivClass ramPtC E) :
    L ^ 2 = ωB * ρ * (ramDivClass branchPtB E)⁻¹ := by
  have hE_sq := ramDivClass_sq_eq_pullback π ramPtC branchPtB hram_sq E
  have hpull : LineBundleClass.pullbackHom π (L ^ 2 * ramDivClass branchPtB E) =
      LineBundleClass.pullbackHom π (ωB * ρ) := by
    rw [map_mul, map_pow, LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullbackHom_apply, ← hE_sq, ← mul_pow, ← hrep, hθ]
  exact eq_mul_inv_of_mul_eq (hinj hpull)

/-- **Beauville's dual representation symmetry**: if $(L, E)$ represents $\kappa$ with
$L^2 = \omega_B \otimes \rho \otimes \mathcal{O}_B(\pi_* E)^{-1}$, then its Beauville dual
$(\omega_B \otimes L^{-1}, R \setminus E)$ also represents $\kappa$ and satisfies the square
relation. -/
theorem doubleCover_theta_rep_dual {C B : Scheme.{u}} {R : Type*} [Fintype R] [DecidableEq R]
    (π : C ⟶ B) (ramPtC : R → LineBundleClass C) (branchPtB : R → LineBundleClass B)
    (ωB ρ : LineBundleClass B) (κ : LineBundleClass C) (L : LineBundleClass B) (E : Finset R)
    (hram_sq : ∀ r, ramPtC r ^ 2 = LineBundleClass.pullback π (branchPtB r))
    (hρ_sq : ρ ^ 2 = ramDivClass branchPtB Finset.univ)
    (hρ_pull : LineBundleClass.pullback π ρ = ramDivClass ramPtC Finset.univ)
    (hrep : κ = LineBundleClass.pullback π L * ramDivClass ramPtC E)
    (hsq : L ^ 2 = ωB * ρ * (ramDivClass branchPtB E)⁻¹) :
    κ = LineBundleClass.pullback π (thetaCoverDual ωB (L, E)).1 *
        ramDivClass ramPtC (thetaCoverDual ωB (L, E)).2 ∧
      (thetaCoverDual ωB (L, E)).1 ^ 2 =
        ωB * ρ * (ramDivClass branchPtB (thetaCoverDual ωB (L, E)).2)⁻¹ := by
  have hE_sq := ramDivClass_sq_eq_pullback π ramPtC branchPtB hram_sq E
  have hLdual : ωB * L⁻¹ = L * ρ⁻¹ * ramDivClass branchPtB E := by
    apply mul_right_cancel (b := L)
    calc
      ωB * L⁻¹ * L = ωB := inv_mul_cancel_right ωB L
      _ = (ωB * ρ * (ramDivClass branchPtB E)⁻¹) * (ρ⁻¹ * ramDivClass branchPtB E) := by
          simp [mul_assoc, mul_left_comm, mul_comm]
      _ = L ^ 2 * (ρ⁻¹ * ramDivClass branchPtB E) := by rw [← hsq]
      _ = L * ρ⁻¹ * ramDivClass branchPtB E * L := by rw [sq]; simp [mul_assoc, mul_comm]
  constructor
  · simp only [thetaCoverDual_fst, thetaCoverDual_snd]
    rw [hLdual, ramDivClass_compl, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, hρ_pull, ← hE_sq, hrep, sq]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · simp only [thetaCoverDual_fst, thetaCoverDual_snd]
    rw [ramDivClass_compl, ← hρ_sq, mul_pow, inv_pow, hsq, mul_inv, mul_inv, inv_inv, sq, sq]
    simp [mul_assoc, mul_comm]

/-- **Uniqueness up to the Beauville involution**: under injectivity of $\pi^*$ and Beauville's
kernel property, any two representations $(L, E)$ and $(L', E')$ of the same theta characteristic
$\kappa$ satisfy $(L', E') = (L, E)$ or $(L', E') = (\omega_B \otimes L^{-1}, R \setminus E)$. -/
theorem doubleCover_theta_rep_eq_or_eq_dual {C B : Scheme.{u}} {R : Type*} [Fintype R]
    [DecidableEq R] (π : C ⟶ B) (ramPtC : R → LineBundleClass C)
    (branchPtB : R → LineBundleClass B) (ωB ρ : LineBundleClass B) (κ : LineBundleClass C)
    (L L' : LineBundleClass B) (E E' : Finset R)
    (hinj : Function.Injective (LineBundleClass.pullbackHom π))
    (hker : ∀ F : Finset R, (∃ M : LineBundleClass B,
      ramDivClass ramPtC F = LineBundleClass.pullback π M) → F = ∅ ∨ F = Finset.univ)
    (hram_sq : ∀ r, ramPtC r ^ 2 = LineBundleClass.pullback π (branchPtB r))
    (hρ_sq : ρ ^ 2 = ramDivClass branchPtB Finset.univ)
    (hρ_pull : LineBundleClass.pullback π ρ = ramDivClass ramPtC Finset.univ)
    (hrep : κ = LineBundleClass.pullback π L * ramDivClass ramPtC E)
    (hsq : L ^ 2 = ωB * ρ * (ramDivClass branchPtB E)⁻¹)
    (hrep' : κ = LineBundleClass.pullback π L' * ramDivClass ramPtC E') :
    (L', E') = (L, E) ∨ (L', E') = thetaCoverDual ωB (L, E) := by
  have hsymm_mem : ∃ M : LineBundleClass B,
      ramDivClass ramPtC (symmDiff E E') = LineBundleClass.pullback π M := by
    refine ⟨L' * L⁻¹ * ramDivClass branchPtB (E' \ E), ?_⟩
    have hE_part : ramDivClass ramPtC E =
        ramDivClass ramPtC (E \ E') * ramDivClass ramPtC (E ∩ E') := by
      have hdisj : Disjoint (E \ E') (E ∩ E') := Finset.disjoint_left.mpr fun r h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [ramDivClass_def, ramDivClass_def, ramDivClass_def, ← Finset.prod_union hdisj,
        Finset.sdiff_union_inter]
    have hE'_part : ramDivClass ramPtC E' =
        ramDivClass ramPtC (E' \ E) * ramDivClass ramPtC (E ∩ E') := by
      have hdisj : Disjoint (E' \ E) (E ∩ E') := Finset.disjoint_left.mpr fun r h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      rw [ramDivClass_def, ramDivClass_def, ramDivClass_def, ← Finset.prod_union hdisj]
      congr 1; ext r; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hsymm_eq : ramDivClass ramPtC (symmDiff E E') =
        ramDivClass ramPtC (E \ E') * ramDivClass ramPtC (E' \ E) := by
      have hdisj : Disjoint (E \ E') (E' \ E) := Finset.disjoint_left.mpr fun r h1 h2 ↦
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      rw [ramDivClass_def, ramDivClass_def, ramDivClass_def, Finset.symmDiff_def,
        Finset.prod_union hdisj]
    have hE'_sq := ramDivClass_sq_eq_pullback π ramPtC branchPtB hram_sq (E' \ E)
    have hratio : ramDivClass ramPtC (E \ E') * (ramDivClass ramPtC (E' \ E))⁻¹ =
        LineBundleClass.pullback π (L' * L⁻¹) := by
      have hEq := hrep.symm.trans hrep'
      rw [hE_part, hE'_part] at hEq
      have hcancel : LineBundleClass.pullback π L * ramDivClass ramPtC (E \ E') =
          LineBundleClass.pullback π L' * ramDivClass ramPtC (E' \ E) :=
        mul_right_cancel (b := ramDivClass ramPtC (E ∩ E')) (by simpa [mul_assoc] using hEq)
      rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
      have h1 := congrArg (fun z ↦ (LineBundleClass.pullback π L)⁻¹ * z *
        (ramDivClass ramPtC (E' \ E))⁻¹) hcancel
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    rw [hsymm_eq, LineBundleClass.pullback_mul, ← hratio, ← hE'_sq, sq]
    simp [mul_assoc, mul_left_comm, mul_comm]
  rcases hker (symmDiff E E') hsymm_mem with hEmpty | hUniv
  · have hEE' : E' = E := (symmDiff_eq_bot.mp hEmpty).symm
    subst hEE'; left
    have hEq := hrep'.symm.trans hrep
    rw [← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply] at hEq
    exact Prod.ext (hinj (mul_right_cancel hEq)) rfl
  · have hEE' : E' = Finset.univ \ E := by
      ext r; have hr : r ∈ symmDiff E E' := hUniv ▸ Finset.mem_univ r
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_univ, true_and] at hr ⊢
      tauto
    subst hEE'; right
    have hdual := (doubleCover_theta_rep_dual π ramPtC branchPtB ωB ρ κ L E
      hram_sq hρ_sq hρ_pull hrep hsq).1
    have hEq := hrep'.symm.trans hdual
    simp only [thetaCoverDual_fst, thetaCoverDual_snd] at hEq ⊢
    rw [← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply] at hEq
    exact Prod.ext (hinj (mul_right_cancel hEq)) rfl

/-- **Cohomology splitting**: if $h^0(C, \kappa) = h^0(B, L) + h^0(B, \omega_B \otimes L^\vee)$,
then Serre duality on `B` gives $h^0(C, \kappa) = h^0(B, L) + h^1(B, L)$. -/
theorem doubleCover_theta_h0_eq_add_h1 {k : Type u} [Field k] {C B : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over B (Spec (.of k))] [B.IsCurveOver k]
    [∀ y : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (y : B))]
    (hk : IsIntegrallyClosedIn k B.functionField) {κ : InvertibleSheaf C}
    {L ωB : InvertibleSheaf B}
    (hω : LineBundleClass.mk ωB = LineBundleClass.mk (InvertibleSheaf.curveCanonicalBundle hk))
    (hsplit : κ.h0 k = L.h0 k + (InvertibleSheaf.tensorProduct ωB (InvertibleSheaf.dual L)).h0 k) :
    κ.h0 k = L.h0 k + L.h1 k := by
  rw [hsplit, InvertibleSheaf.h0_tensorProduct_dual hk L ωB hω]

/-- **Parity formula (`ℤ` congruence form)**: under `hsplit`,
$h^0(C, \kappa) \equiv \deg_k(L) - g(B) + 1 \pmod 2$. -/
theorem doubleCover_theta_h0_modEq_two {k : Type u} [Field k] {C B : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over B (Spec (.of k))] [B.IsCurveOver k]
    [∀ y : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (y : B))]
    (hk : IsIntegrallyClosedIn k B.functionField) {κ : InvertibleSheaf C}
    {L ωB : InvertibleSheaf B}
    (hω : LineBundleClass.mk ωB = LineBundleClass.mk (InvertibleSheaf.curveCanonicalBundle hk))
    (hsplit : κ.h0 k = L.h0 k + (InvertibleSheaf.tensorProduct ωB (InvertibleSheaf.dual L)).h0 k) :
    (κ.h0 k : ℤ) ≡ L.eulerDegree k - (B.genus k : ℤ) + 1 [ZMOD 2] := by
  have hh0 := doubleCover_theta_h0_eq_add_h1 hk hω hsplit
  have hrr := InvertibleSheaf.h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  rw [Int.modEq_iff_dvd]
  exact ⟨-(L.h1 k : ℤ), by rw [hh0]; push_cast; linarith⟩

/-- **Parity formula in `ZMod 2`**: under `hsplit`,
$(h^0(C, \kappa) : \mathbb{Z}/2) = (\deg_k(L) - g(B) + 1 : \mathbb{Z}/2)$. -/
theorem doubleCover_theta_h0_zmod2 {k : Type u} [Field k] {C B : Scheme.{u}}
    [Scheme.Over C (Spec (.of k))] [Scheme.Over B (Spec (.of k))] [B.IsCurveOver k]
    [∀ y : CodimensionOnePoint B, IsDiscreteValuationRing (B.presheaf.stalk (y : B))]
    (hk : IsIntegrallyClosedIn k B.functionField) {κ : InvertibleSheaf C}
    {L ωB : InvertibleSheaf B}
    (hω : LineBundleClass.mk ωB = LineBundleClass.mk (InvertibleSheaf.curveCanonicalBundle hk))
    (hsplit : κ.h0 k = L.h0 k + (InvertibleSheaf.tensorProduct ωB (InvertibleSheaf.dual L)).h0 k) :
    (κ.h0 k : ZMod 2) = ((L.eulerDegree k - (B.genus k : ℤ) + 1 : ℤ) : ZMod 2) := by
  simpa using (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (doubleCover_theta_h0_modEq_two hk hω hsplit)

end DoubleCoverThetaCharacteristics

/-! ### Degree, Riemann–Roch, and genus-$1$ ineffective $2$-torsion vanishing -/

section GenusOneVanishing

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

namespace InvertibleSheaf

/-- Every $2$-torsion invertible sheaf on a regular proper curve has Euler degree `0`. -/
theorem eulerDegree_eq_zero_of_mem_twoTorsionSubgroup {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L ∈ LineBundleClass.twoTorsionSubgroup X) :
    L.eulerDegree k = 0 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have hsq : LineBundleClass.eulerDegree k ((LineBundleClass.mk L) ^ 2) = 0 := by
    rw [(LineBundleClass.mem_twoTorsionSubgroup_iff _).mp hL, LineBundleClass.eulerDegree_one]
  rw [sq, LineBundleClass.eulerDegree_mul k hdim, LineBundleClass.eulerDegree_mk] at hsq
  omega

/-- Every theta characteristic `L` on a regular proper curve of genus `g` with exact constant
field `k` has Euler degree $g - 1$. -/
theorem eulerDegree_of_isThetaCharacteristic (hk : IsIntegrallyClosedIn k X.functionField)
    {ω L : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk))
    (hθ : IsThetaCharacteristic ω L) : L.eulerDegree k = (X.genus k : ℤ) - 1 := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  have hsq : LineBundleClass.eulerDegree k ((LineBundleClass.mk L) ^ 2) =
      2 * (X.genus k : ℤ) - 2 := by
    rw [(isThetaCharacteristic_iff ω L).mp hθ, LineBundleClass.eulerDegree_mk,
      eulerDegree_of_mk_eq_canonicalBundle hk hω]
  rw [sq, LineBundleClass.eulerDegree_mul k hdim, LineBundleClass.eulerDegree_mk] at hsq
  omega

/-- Every theta characteristic `L` on a regular proper curve with exact constant field `k`
satisfies $h^0_k(X, L) = h^1_k(X, L)$. -/
theorem h0_eq_h1_of_isThetaCharacteristic (hk : IsIntegrallyClosedIn k X.functionField)
    {ω L : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk))
    (hθ : IsThetaCharacteristic ω L) : L.h0 k = L.h1 k := by
  have hdeg := eulerDegree_of_isThetaCharacteristic hk hω hθ
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  omega

/-- On any regular proper curve over `k`, a nontrivial invertible sheaf of degree `0` has
$h^0_k(X, L) = 0$. -/
theorem h0_eq_zero_of_eulerDegree_eq_zero_of_ne_one {L : InvertibleSheaf X}
    (hdeg : L.eulerDegree k = 0) (hne : LineBundleClass.mk L ≠ 1) : L.h0 k = 0 := by
  by_contra h0
  have heff : L.IsEffective k := Nat.pos_of_ne_zero h0
  exact hne (heff.eulerDegree_eq_zero_iff.mp hdeg)

/-- **Genus-$1$ degree-$0$ vanishing**: on a regular proper curve of genus $1$ with exact constant
field `k`, every nontrivial invertible sheaf of degree `0` has $h^0 = h^1 = 0$. -/
theorem h0_and_h1_eq_zero_of_genus_eq_one (hk : IsIntegrallyClosedIn k X.functionField)
    (hgen : X.genus k = 1) {L : InvertibleSheaf X} (hdeg : L.eulerDegree k = 0)
    (hne : LineBundleClass.mk L ≠ 1) : L.h0 k = 0 ∧ L.h1 k = 0 := by
  have h0 := h0_eq_zero_of_eulerDegree_eq_zero_of_ne_one hdeg hne
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk L
  exact ⟨h0, by omega⟩

/-- **Genus-$1$ ineffective $2$-torsion vanishing**: on a regular proper curve of genus $1$ with
exact constant field `k`, every nontrivial $2$-torsion invertible sheaf satisfies
$h^0_k(X, L) = 0$ and $h^1_k(X, L) = 0$. -/
theorem h0_and_h1_eq_zero_of_genus_eq_one_of_twoTorsion
    (hk : IsIntegrallyClosedIn k X.functionField) (hgen : X.genus k = 1) {L : InvertibleSheaf X}
    (htor : LineBundleClass.mk L ∈ LineBundleClass.twoTorsionSubgroup X)
    (hne : LineBundleClass.mk L ≠ 1) : L.h0 k = 0 ∧ L.h1 k = 0 :=
  h0_and_h1_eq_zero_of_genus_eq_one hk hgen
    (eulerDegree_eq_zero_of_mem_twoTorsionSubgroup htor) hne

/-- **Genus-$0$ Picard classification by degree**: on a regular proper curve of genus $0$ with
exact constant field `k`, any two invertible sheaves of equal Euler degree have the same class in
`LineBundleClass X`. -/
theorem mk_eq_of_genus_eq_zero_of_eulerDegree_eq
    (hk : IsIntegrallyClosedIn k X.functionField) (hgen : X.genus k = 0)
    {L₁ L₂ : InvertibleSheaf X} (hdeg : L₁.eulerDegree k = L₂.eulerDegree k) :
    LineBundleClass.mk L₁ = LineBundleClass.mk L₂ := by
  have : IsNoetherian X := Scheme.IsCurveOver.isNoetherian k X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := k) (X := X)
  let D : InvertibleSheaf X := L₁.tensorProduct L₂.dual
  have hdegD : D.eulerDegree k = 0 := by
    have hmul : LineBundleClass.eulerDegree k (LineBundleClass.mk D) =
        L₁.eulerDegree k + LineBundleClass.eulerDegree k (LineBundleClass.mk L₂)⁻¹ := by
      rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
        LineBundleClass.eulerDegree_mul k hdim, LineBundleClass.eulerDegree_mk]
    rw [LineBundleClass.eulerDegree_mk, LineBundleClass.eulerDegree_inv k hdim,
      LineBundleClass.eulerDegree_mk] at hmul
    omega
  have hrr := h0_sub_h1_eq_eulerDegree_add_one_sub_genus hk D
  have heff : D.IsEffective k := by
    rw [isEffective_iff]; omega
  have hmk1 : LineBundleClass.mk D = 1 := heff.eulerDegree_eq_zero_iff.mp hdegD
  rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk] at hmk1
  exact mul_inv_eq_one.mp hmk1

/-- **Triviality of the canonical bundle on an elliptic curve**: on a regular proper curve of
genus $1$ with exact constant field `k`, the canonical bundle has trivial Picard class `1`. -/
theorem mk_eq_one_of_genus_eq_one_of_canonical
    (hk : IsIntegrallyClosedIn k X.functionField) (hgen : X.genus k = 1)
    {ω : InvertibleSheaf X}
    (hω : LineBundleClass.mk ω = LineBundleClass.mk (curveCanonicalBundle hk)) :
    LineBundleClass.mk ω = 1 := by
  have hdeg : ω.eulerDegree k = 0 := by
    rw [eulerDegree_of_mk_eq_canonicalBundle hk hω, hgen]; omega
  have heff : ω.IsEffective k := by
    rw [isEffective_iff, h0_eq_genus_of_mk_eq_canonicalBundle hk hω, hgen]; omega
  exact heff.eulerDegree_eq_zero_iff.mp hdeg

end InvertibleSheaf

end GenusOneVanishing

/-! ### Concrete witnesses for Beauville's quotient and theta characteristics -/

section Witnesses

/-- Non-vacuity witness: the Beauville quotient `doubleCoverPicQuotient (Fin 2)` on a nonempty
$2$-point ramification locus is nontrivial. -/
theorem nontrivial_doubleCoverPicQuotient_fin2 :
    Nontrivial (doubleCoverPicQuotient (Fin 2)) :=
  ⟨⟨doubleCoverPicQuotientMk (Fin 2) (indicatorZMod2 ({0} : Finset (Fin 2))), 0, fun h0 ↦
    indicatorZMod2_notMem_range_diagZMod2 (by decide) (by decide)
      ((exact_diagZMod2_doubleCoverPicQuotientMk (Fin 2) _).mp h0)⟩⟩

/-- Concrete Beauville quotient witness for an $8$-point ramification locus:
$|(\mathbb{Z}/2)^8 / \langle (1, \dots, 1) \rangle| = 128$, and the indicator of `{0, 1, 2, 3}`
is nontrivial in the quotient. -/
theorem beauville_witness_fin8 :
    Nat.card (doubleCoverPicQuotient (Fin 8)) = 128 ∧
      doubleCoverPicQuotientMk (Fin 8)
        (indicatorZMod2 ({0, 1, 2, 3} : Finset (Fin 8))) ≠ 0 := by
  refine ⟨by rw [natCard_doubleCoverPicQuotient]; decide, fun h0 ↦ ?_⟩
  exact indicatorZMod2_notMem_range_diagZMod2 (by decide) (by decide)
    ((exact_diagZMod2_doubleCoverPicQuotientMk (Fin 8) _).mp h0)

/-- Concrete witness on $\mathbb{P}^1_{\mathbb{Q}}$: the trivial class is $2$-torsion and a theta
characteristic relative to `1`. -/
theorem projectiveLine.trivial_mem_twoTorsionSubgroup :
    LineBundleClass.mk (InvertibleSheaf.trivial (projectiveLine ℚ)) ∈
        LineBundleClass.twoTorsionSubgroup (projectiveLine ℚ) ∧
      LineBundleClass.IsThetaCharacteristic (1 : LineBundleClass (projectiveLine ℚ)) 1 :=
  ⟨by simp, by simp⟩

end Witnesses

end TauCeti.AlgebraicGeometry
