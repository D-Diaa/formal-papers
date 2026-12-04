module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Subquotient
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.FiniteBilinearModule.Primary.Subgroup

/-!
# Bilinear Anisotropy, Witt Equivalence of Finite Bilinear Modules, and Minimum Generator Counts

This module develops the bilinear Witt theory of finite bilinear modules
(`TauCeti.FiniteBilinearModule`, symmetric biadditive pairings `A × A → ℚ/ℤ`), complementing the
quadratic Witt theory in `PaperLib.LinearAlgebra.FiniteBilinearModule.Witt`, together with the
minimum generator count `minGenerators` of finite abelian groups and the anisotropic generator
invariant `anisotropicGeneratorCount`:

1. **Bilinear anisotropy and anisotropic cores**: `TauCeti.FiniteBilinearModule.IsAnisotropic`
   (`∀ x : A, A.pairing x x = 0 → x = 0`), characterization via trivial isotropic subgroups,
   maximal isotropic subgroups `maximalIsotropicSubgroup`, and the anisotropic core
   `anisotropicCore A := A.orthogonalQuotient A.maximalIsotropicSubgroup`.
2. **Bilinear Lagrangian correspondences, Witt equivalence, and uniqueness of anisotropic cores**:
   the canonical subquotient Lagrangian correspondence `subquotientCorrespondence` in
   `A ⊥ (-H⊥ / H)`, relational composition `lagrangianComp` of bilinear Lagrangians, bilinear Witt
   equivalence `WittEquiv A B` (metabolicity of `A ⊥ (-B)`), uniqueness of anisotropic cores up to
   `FiniteBilinearModule.Isometry` (`WittEquiv.nonempty_isometry_of_isAnisotropic`,
   `IsNondegenerate.wittEquiv_iff_nonempty_isometry_anisotropicCore`), and the anisotropic-core
   characterization of metabolicity.
3. **Minimum generator counts and Witt-invariant anisotropic rank**: `minGenerators G` for finite
   abelian groups, monotonicity under quotients and subgroups (`minGenerators_le_of_surjective`,
   `minGenerators_subgroup_le`) via primary `p`-torsion `ZMod p`-dimension, and the Witt-invariant
   anisotropic generator count `anisotropicGeneratorCount A := minGenerators A.anisotropicCore`
   with its orthogonal-splitting bound
   `IsNondegenerate.anisotropicGeneratorCount_le_of_isometry_prod`.

## Main declarations

* `TauCeti.FiniteBilinearModule.IsAnisotropic`, `isAnisotropic_def`,
  `isAnisotropic_iff_forall_isIsotropic_eq_bot`, `isAnisotropic_orthogonalQuotient_iff_maximal`,
  `exists_maximal_isIsotropic`, `maximalIsotropicSubgroup`, `anisotropicCore`,
  `isAnisotropic_anisotropicCore`, `IsNondegenerate.isNondegenerate_anisotropicCore`.
* `TauCeti.FiniteBilinearModule.zero`, `smallModel`, `smallModelIsometry`,
  `subquotientCorrespondence`, `IsNondegenerate.isLagrangian_subquotientCorrespondence`,
  `lagrangianComp`, `IsNondegenerate.isLagrangian_lagrangianComp`, `WittEquiv`,
  `IsNondegenerate.wittEquiv_refl`, `wittEquiv_symm`, `IsNondegenerate.wittEquiv_trans`,
  `IsNondegenerate.wittEquiv_prod_of_isMetabolic`, `IsNondegenerate.wittEquiv_anisotropicCore`,
  `WittEquiv.nonempty_isometry_of_isAnisotropic`,
  `IsNondegenerate.wittEquiv_iff_nonempty_isometry_anisotropicCore`,
  `IsNondegenerate.isMetabolic_iff_subsingleton_anisotropicCore`.
* `TauCeti.FiniteBilinearModule.minGenerators`, `minGenerators_le_of_span`,
  `minGenerators_le_of_surjective`, `minGenerators_subgroup_le`,
  `TauCeti.FiniteBilinearModule.anisotropicGeneratorCount`,
  `Isometry.anisotropicGeneratorCount_eq`, `WittEquiv.anisotropicGeneratorCount_eq`,
  `IsNondegenerate.anisotropicGeneratorCount_le_of_isometry_prod`.
-/

@[expose] public section

namespace TauCeti.FiniteBilinearModule

universe u v w t

/-! ## Bilinear anisotropy and anisotropic cores -/

section Anisotropic

/-- A finite bilinear module `(A, b)` is **anisotropic** if `b(x, x) = 0` implies `x = 0` for all
`x ∈ A`. -/
def IsAnisotropic (A : FiniteBilinearModule.{u}) : Prop :=
  ∀ x : A, A.pairing x x = 0 → x = 0

/-- Unfolded elementwise characterization of bilinear anisotropy. -/
theorem isAnisotropic_def (A : FiniteBilinearModule.{u}) :
    A.IsAnisotropic ↔ ∀ x : A, A.pairing x x = 0 → x = 0 := Iff.rfl

/-- In an anisotropic finite bilinear module, every self-orthogonal element vanishes. -/
theorem IsAnisotropic.eq_zero_of_pairing_self_eq_zero {A : FiniteBilinearModule.{u}}
    (hA : A.IsAnisotropic) {x : A} (hx : A.pairing x x = 0) : x = 0 :=
  hA x hx

/-- A finite bilinear module is anisotropic if and only if `⊥` is its sole isotropic subgroup. -/
@[grind =]
theorem isAnisotropic_iff_forall_isIsotropic_eq_bot (A : FiniteBilinearModule.{u}) :
    A.IsAnisotropic ↔ ∀ H : AddSubgroup A, A.IsIsotropic H → H = ⊥ := by
  refine ⟨fun hA H hH ↦ (AddSubgroup.eq_bot_iff_forall H).mpr fun x hx ↦
    hA x (A.isIsotropic_def.mp hH x hx x hx), fun h x hx ↦ AddSubgroup.zmultiples_eq_bot.mp <|
      h (AddSubgroup.zmultiples x) (A.isIsotropic_def.mpr fun a ha b hb ↦ ?_)⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  rw [A.pairing_comm, map_zsmul, A.pairing_comm, map_zsmul, hx, smul_zero, smul_zero]

/-- Every subsingleton finite bilinear module is anisotropic. -/
theorem isAnisotropic_of_subsingleton (A : FiniteBilinearModule.{u}) [Subsingleton A] :
    A.IsAnisotropic :=
  fun x _ ↦ Subsingleton.elim x 0

/-- Restricting an anisotropic finite bilinear module to any subgroup preserves anisotropy. -/
theorem IsAnisotropic.restrict {A : FiniteBilinearModule.{u}} (hA : A.IsAnisotropic)
    (S : AddSubgroup A) : (A.restrict S).IsAnisotropic :=
  fun x hx ↦ Subtype.ext (hA x.1 ((A.restrict_pairing S x x).symm.trans hx))

/-- Isometries of finite bilinear modules preserve and reflect anisotropy. -/
theorem Isometry.isAnisotropic_iff {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
    (e : Isometry A B) : A.IsAnisotropic ↔ B.IsAnisotropic := by
  refine ⟨fun hA y hy ↦ ?_, fun hB x hx ↦ ?_⟩
  · have hx0 : e.symm y = 0 := hA (e.symm y) (by simpa [e.symm.map_pairing] using hy)
    simpa using congrArg e hx0
  · have hy0 : e x = 0 := hB (e x) (by simpa [e.map_pairing] using hx)
    simpa using congrArg e.symm hy0

/-- Form negation preserves and reflects anisotropy. -/
@[simp, grind =]
theorem isAnisotropic_neg_iff (A : FiniteBilinearModule.{u}) :
    A.neg.IsAnisotropic ↔ A.IsAnisotropic := by
  refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h x ?_⟩
  · change -A.pairing x x = 0; rw [hx, neg_zero]
  · change -A.pairing x x = 0 at hx; exact neg_eq_zero.mp hx

/-- For an isotropic subgroup `H ≤ A`, `H⊥ / H` is anisotropic if and only if `H` is maximal
among isotropic subgroups of `A`. -/
theorem isAnisotropic_orthogonalQuotient_iff_maximal {A : FiniteBilinearModule.{u}}
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H).IsAnisotropic ↔ Maximal A.IsIsotropic H := by
  have hHle : H ≤ A.orthogonalComplement H := fun x hx ↦
    (A.mem_orthogonalComplement_iff H x).mpr fun y hy ↦ A.isIsotropic_def.mp hH x hx y hy
  rw [isAnisotropic_iff_forall_isIsotropic_eq_bot]
  constructor
  · intro hQ
    refine ⟨hH, fun K hK hHK ↦ ?_⟩
    have hKHperp : K ≤ A.orthogonalComplement H := fun x hx ↦
      (A.mem_orthogonalComplement_iff H x).mpr fun y hy ↦ A.isIsotropic_def.mp hK x hx y (hHK hy)
    let Kbar : AddSubgroup (A.orthogonalQuotient H) :=
      (K.addSubgroupOf (A.orthogonalComplement H)).map (A.orthogonalQuotientMk H)
    have hKbar_iso : (A.orthogonalQuotient H).IsIsotropic Kbar :=
      (A.isIsotropic_map_orthogonalQuotientMk_iff (K := K) hKHperp).mpr hK
    have hKbar_bot := hQ Kbar hKbar_iso
    intro x hx
    have hx_mem : A.orthogonalQuotientMk H ⟨x, hKHperp hx⟩ ∈ Kbar :=
      ⟨⟨x, hKHperp hx⟩, hx, rfl⟩
    rw [hKbar_bot, AddSubgroup.mem_bot, A.orthogonalQuotientMk_apply] at hx_mem
    exact (Submodule.Quotient.mk_eq_zero _).mp hx_mem
  · rintro ⟨_, hmax⟩ Kbar hKbar
    let K := (A.orthogonalQuotientSubgroupOrderIso hH Kbar).1
    have hHK : H ≤ K := (A.orthogonalQuotientSubgroupOrderIso hH Kbar).2.1
    have hKiso : A.IsIsotropic K :=
      (A.isIsotropic_orthogonalQuotientSubgroupOrderIso_iff hH Kbar).mpr hKbar
    have hKH : K ≤ H := hmax hKiso hHK
    have hK_eq : A.orthogonalQuotientSubgroupOrderIso hH Kbar = ⟨H, le_rfl, hHle⟩ :=
      Subtype.ext (le_antisymm hKH hHK)
    have hbot_le_K : ((A.orthogonalQuotientSubgroupOrderIso hH) ⊥).1 ≤ K :=
      (A.orthogonalQuotientSubgroupOrderIso hH).monotone (bot_le : (⊥ : AddSubgroup _) ≤ Kbar)
    have hbot_le : ((A.orthogonalQuotientSubgroupOrderIso hH) ⊥).1 ≤ H := hbot_le_K.trans hKH
    have hbot : A.orthogonalQuotientSubgroupOrderIso hH ⊥ = ⟨H, le_rfl, hHle⟩ :=
      Subtype.ext (le_antisymm hbot_le ((A.orthogonalQuotientSubgroupOrderIso hH) ⊥).2.1)
    exact (A.orthogonalQuotientSubgroupOrderIso hH).injective (hK_eq.trans hbot.symm)

/-- Every finite bilinear module admits a maximal isotropic subgroup. -/
theorem exists_maximal_isIsotropic (A : FiniteBilinearModule.{u}) :
    ∃ H : AddSubgroup A, Maximal A.IsIsotropic H := by
  have hbot : A.IsIsotropic ⊥ :=
    A.isIsotropic_def.mpr fun x hx y _ ↦ by
      rw [AddSubgroup.mem_bot.mp hx, A.pairing_zero_left]
  have hex : ∀ (k : ℕ) (H : AddSubgroup A), A.IsIsotropic H →
      Nat.card A - Nat.card H ≤ k → ∃ M : AddSubgroup A, Maximal A.IsIsotropic M := by
    intro k
    induction k with
    | zero =>
        intro H hH hk
        refine ⟨H, hH, fun K hK hHK ↦ ?_⟩
        by_contra hnot
        have hlt : Nat.card H < Nat.card K :=
          AddSubgroup.card_lt_of_lt (lt_of_le_of_ne hHK fun h ↦ hnot (le_of_eq h.symm))
        have hKle : Nat.card K ≤ Nat.card A :=
          Nat.card_le_card_of_injective K.subtype K.subtype_injective
        omega
    | succ k ih =>
        intro H hH hk
        by_cases hmax : ∀ K : AddSubgroup A, A.IsIsotropic K → H ≤ K → K ≤ H
        · exact ⟨H, hH, hmax⟩
        · push Not at hmax
          obtain ⟨K, hK, hHK, hnot⟩ := hmax
          have hlt : Nat.card H < Nat.card K :=
            AddSubgroup.card_lt_of_lt (lt_of_le_of_ne hHK fun h ↦ hnot (le_of_eq h.symm))
          have hKle : Nat.card K ≤ Nat.card A :=
            Nat.card_le_card_of_injective K.subtype K.subtype_injective
          exact ih K hK (by omega)
  exact hex (Nat.card A) ⊥ hbot (Nat.sub_le _ _)

/-- A chosen maximal isotropic subgroup of `A`. -/
noncomputable def maximalIsotropicSubgroup (A : FiniteBilinearModule.{u}) : AddSubgroup A :=
  (A.exists_maximal_isIsotropic).choose

/-- `A.maximalIsotropicSubgroup` is maximal among isotropic subgroups of `A`. -/
theorem maximal_maximalIsotropicSubgroup (A : FiniteBilinearModule.{u}) :
    Maximal A.IsIsotropic A.maximalIsotropicSubgroup :=
  (A.exists_maximal_isIsotropic).choose_spec

/-- `A.maximalIsotropicSubgroup` is isotropic. -/
theorem isIsotropic_maximalIsotropicSubgroup (A : FiniteBilinearModule.{u}) :
    A.IsIsotropic A.maximalIsotropicSubgroup :=
  A.maximal_maximalIsotropicSubgroup.prop

/-- The **anisotropic core** `M⊥ / M` of a finite bilinear module `A`, obtained by orthogonal
quotient along a maximal isotropic subgroup `M`. -/
noncomputable def anisotropicCore (A : FiniteBilinearModule.{u}) :
    FiniteBilinearModule.{u} :=
  A.orthogonalQuotient A.maximalIsotropicSubgroup

/-- Defining formula for `anisotropicCore`. -/
theorem anisotropicCore_def (A : FiniteBilinearModule.{u}) :
    A.anisotropicCore = A.orthogonalQuotient A.maximalIsotropicSubgroup := rfl

/-- The anisotropic core of any finite bilinear module is anisotropic. -/
theorem isAnisotropic_anisotropicCore (A : FiniteBilinearModule.{u}) :
    A.anisotropicCore.IsAnisotropic :=
  (isAnisotropic_orthogonalQuotient_iff_maximal A.isIsotropic_maximalIsotropicSubgroup).mpr
    A.maximal_maximalIsotropicSubgroup

/-- The anisotropic core of a nondegenerate finite bilinear module is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_anisotropicCore {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) : A.anisotropicCore.IsNondegenerate :=
  (A.isNondegenerate_orthogonalQuotient_iff A.maximalIsotropicSubgroup).mpr
    (le_of_eq_of_le hA.radical_eq_bot bot_le)

end Anisotropic

/-! ## Trivial module, small-universe model, and bilinear Witt equivalence -/

section WittEquiv

/-- The canonical trivial finite bilinear module on `PUnit.{1}`. -/
def zero : FiniteBilinearModule.{0} where
  carrier := PUnit
  pairing := 0
  pairing_comm _ _ := rfl

instance instSubsingletonZero : Subsingleton zero := inferInstanceAs (Subsingleton PUnit)

/-- `zero` is nondegenerate. -/
theorem isNondegenerate_zero : zero.IsNondegenerate :=
  zero.isNondegenerate_of_injective fun x y _ ↦ Subsingleton.elim x y

/-- `zero` is metabolic. -/
theorem isMetabolic_zero : zero.IsMetabolic :=
  isMetabolic_of_subsingleton zero

/-- `zero` is anisotropic. -/
theorem isAnisotropic_zero : zero.IsAnisotropic :=
  isAnisotropic_of_subsingleton zero

/-- Canonical `Type 0` model of `A : FiniteBilinearModule.{u}` via `Shrink.addEquiv.{0} A`. -/
noncomputable def smallModel (A : FiniteBilinearModule.{u}) :
    FiniteBilinearModule.{0} :=
  let : Finite (Shrink.{0} A) := Finite.of_equiv A (equivShrink.{0} A)
  let e : Shrink.{0} A ≃+ A := Shrink.addEquiv.{0}
  { carrier := Shrink.{0} A
    pairing :=
      { toFun := fun x ↦
          { toFun := fun y ↦ A.pairing (e x) (e y)
            map_zero' := by rw [map_zero, A.pairing_zero_right]
            map_add' := fun y₁ y₂ ↦ by rw [map_add, A.pairing_add_right] }
        map_zero' := AddMonoidHom.ext fun y ↦ by
          change A.pairing (e 0) (e y) = 0; rw [map_zero, A.pairing_zero_left]
        map_add' := fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ by
          change A.pairing (e (x₁ + x₂)) (e y) = A.pairing (e x₁) (e y) + A.pairing (e x₂) (e y)
          rw [map_add, A.pairing_add_left] }
    pairing_comm := fun x y ↦ A.pairing_comm (e x) (e y) }

/-- Canonical bilinear isometry `A.smallModel ≅ A`. -/
noncomputable def smallModelIsometry (A : FiniteBilinearModule.{u}) :
    Isometry A.smallModel A where
  toAddEquiv := Shrink.addEquiv.{0}
  map_pairing' _ _ := rfl

/-- Left-unit projection isometry `(B ⊥ A) ≅ A` for subsingleton `B`. -/
def prodSubsingletonLeftIsometry (B : FiniteBilinearModule.{v})
    (A : FiniteBilinearModule.{u}) [Subsingleton B] : Isometry (B.prod A) A where
  toAddEquiv := let _ : Unique B := uniqueOfSubsingleton 0; AddEquiv.uniqueProd
  map_pairing' := fun ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ ↦ by
    rw [B.prod_pairing A, Subsingleton.elim y₁ 0, B.pairing_zero_left, zero_add]
    rfl

/-- Right-unit projection isometry `(A ⊥ B) ≅ A` for subsingleton `B`. -/
def prodSubsingletonRightIsometry (A : FiniteBilinearModule.{u})
    (B : FiniteBilinearModule.{v}) [Subsingleton B] : Isometry (A.prod B) A where
  toAddEquiv := let _ : Unique B := uniqueOfSubsingleton 0; AddEquiv.prodUnique
  map_pairing' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    rw [A.prod_pairing B, Subsingleton.elim y₁ 0, B.pairing_zero_left, add_zero]
    rfl

/-- Canonical correspondence subgroup `Γ_H := {(x, π_H(x)) : x ∈ H⊥} ≤ A × (H⊥ / H)`. -/
noncomputable def subquotientCorrespondence (A : FiniteBilinearModule.{u})
    (H : AddSubgroup A) : AddSubgroup (A × A.orthogonalQuotient H) :=
  ((A.orthogonalComplement H).subtype.prod (A.orthogonalQuotientMk H)).range

/-- Membership criterion for `subquotientCorrespondence`. -/
@[simp, grind =]
theorem mem_subquotientCorrespondence_iff (A : FiniteBilinearModule.{u}) (H : AddSubgroup A)
    (p : A × A.orthogonalQuotient H) :
    p ∈ A.subquotientCorrespondence H ↔
      ∃ hx : p.1 ∈ A.orthogonalComplement H, A.orthogonalQuotientMk H ⟨p.1, hx⟩ = p.2 := by
  rw [subquotientCorrespondence, AddMonoidHom.mem_range]
  refine ⟨?_, fun ⟨hx, hmk⟩ ↦ ⟨⟨p.1, hx⟩, Prod.ext rfl hmk⟩⟩
  rintro ⟨⟨x₁, hx₁⟩, hxp⟩
  have hx1 : x₁ = p.1 := congrArg Prod.fst hxp
  subst hx1
  exact ⟨hx₁, congrArg Prod.snd hxp⟩

/-- `subquotientCorrespondence A H` is bilinearly isotropic in `A ⊥ -(H⊥ / H)`. -/
theorem isIsotropic_subquotientCorrespondence (A : FiniteBilinearModule.{u})
    (H : AddSubgroup A) :
    (A.prod (A.orthogonalQuotient H).neg).IsIsotropic (A.subquotientCorrespondence H) := by
  rw [(A.prod (A.orthogonalQuotient H).neg).isIsotropic_def]
  intro p hp q hq
  obtain ⟨hxp, hmkp⟩ := (A.mem_subquotientCorrespondence_iff H p).mp hp
  obtain ⟨hxq, hmkq⟩ := (A.mem_subquotientCorrespondence_iff H q).mp hq
  rw [A.prod_pairing (A.orthogonalQuotient H).neg]
  change A.pairing p.1 q.1 + -(A.orthogonalQuotient H).pairing p.2 q.2 = 0
  rw [← hmkp, ← hmkq, A.orthogonalQuotient_pairing_mk, add_neg_cancel]

/-- **Canonical subquotient Lagrangian correspondence.** For nondegenerate `A` and isotropic
`H ≤ A`, `subquotientCorrespondence A H` is a Lagrangian of `A ⊥ -(H⊥ / H)`. -/
theorem IsNondegenerate.isLagrangian_subquotientCorrespondence {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.prod (A.orthogonalQuotient H).neg).IsLagrangian (A.subquotientCorrespondence H) := by
  let Q := A.orthogonalQuotient H
  have hQ : Q.IsNondegenerate :=
    (A.isNondegenerate_orthogonalQuotient_iff H).mpr
      (le_of_eq_of_le hA.radical_eq_bot bot_le)
  have hnd : (A.prod Q.neg).IsNondegenerate :=
    (A.isNondegenerate_prod Q.neg).mpr ⟨hA, Q.isNondegenerate_neg.mpr hQ⟩
  let φ := (A.orthogonalComplement H).subtype.prod (A.orthogonalQuotientMk H)
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦ Subtype.ext (congrArg Prod.fst hxy)
  have hcard_range : Nat.card (A.subquotientCorrespondence H) =
      Nat.card (A.orthogonalComplement H) :=
    Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
  have hmul₁ := IsNondegenerate.card_mul_card_orthogonalComplement A hA H
  have hmul₂ := IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA hH
  have hsq : Nat.card (A.subquotientCorrespondence H) ^ 2 = Nat.card (A.prod Q.neg) := by
    have hA_eq : Nat.card (A.prod Q.neg) = Nat.card A * Nat.card Q := Nat.card_prod A Q
    rw [hcard_range, hA_eq]
    refine Nat.mul_left_cancel (pow_pos (Nat.card_pos (α := H)) 2) ?_
    calc
      Nat.card H ^ 2 * Nat.card (A.orthogonalComplement H) ^ 2
          = (Nat.card H * Nat.card (A.orthogonalComplement H)) ^ 2 := by ring
      _ = Nat.card A * Nat.card A := by rw [hmul₁, pow_two]
      _ = Nat.card A * (Nat.card Q * Nat.card H ^ 2) := by rw [← hmul₂]
      _ = Nat.card H ^ 2 * (Nat.card A * Nat.card Q) := by ring
  exact IsIsotropic.isLagrangian_of_card_sq_eq (A.prod Q.neg)
    (A.isIsotropic_subquotientCorrespondence H) hnd hsq

/-- Relational composite `L₁ ∘ L₂ := {(x, z) | ∃ y, (x, y) ∈ L₁ ∧ (y, z) ∈ L₂}`. -/
def lagrangianComp {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
    [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]
    (L₁ : AddSubgroup (G₁ × G₂)) (L₂ : AddSubgroup (G₂ × G₃)) : AddSubgroup (G₁ × G₃) where
  carrier := {p : G₁ × G₃ | ∃ y : G₂, (p.1, y) ∈ L₁ ∧ (y, p.2) ∈ L₂}
  zero_mem' := ⟨0, L₁.zero_mem, L₂.zero_mem⟩
  add_mem' := fun ⟨y₁, h₁, h₁'⟩ ⟨y₂, h₂, h₂'⟩ ↦
    ⟨y₁ + y₂, L₁.add_mem h₁ h₂, L₂.add_mem h₁' h₂'⟩
  neg_mem' := fun ⟨y, h, h'⟩ ↦ ⟨-y, L₁.neg_mem h, L₂.neg_mem h'⟩

/-- Relational composition preserves bilinear isotropy without nondegeneracy assumptions. -/
theorem IsIsotropic.lagrangianComp {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
    {C : FiniteBilinearModule.{w}} {L₁ : AddSubgroup (A × B)} {L₂ : AddSubgroup (B × C)}
    (hL₁ : (A.prod B.neg).IsIsotropic L₁) (hL₂ : (B.prod C.neg).IsIsotropic L₂) :
    (A.prod C.neg).IsIsotropic (FiniteBilinearModule.lagrangianComp L₁ L₂) := by
  rw [(A.prod C.neg).isIsotropic_def]
  rintro ⟨x₁, z₁⟩ ⟨y₁, hx₁, hz₁⟩ ⟨x₂, z₂⟩ ⟨y₂, hx₂, hz₂⟩
  have h₁ := (A.prod B.neg).isIsotropic_def.mp hL₁ _ hx₁ _ hx₂
  have h₂ := (B.prod C.neg).isIsotropic_def.mp hL₂ _ hz₁ _ hz₂
  rw [A.prod_pairing B.neg] at h₁
  rw [B.prod_pairing C.neg] at h₂
  rw [A.prod_pairing C.neg]
  change A.pairing x₁ x₂ + -B.pairing y₁ y₂ = 0 at h₁
  change B.pairing y₁ y₂ + -C.pairing z₁ z₂ = 0 at h₂
  change A.pairing x₁ x₂ + -C.pairing z₁ z₂ = 0
  calc
    A.pairing x₁ x₂ + -C.pairing z₁ z₂
        = (A.pairing x₁ x₂ + -B.pairing y₁ y₂) + (B.pairing y₁ y₂ + -C.pairing z₁ z₂) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- **Relational composition of bilinear Lagrangians.** If `A`, `B`, `C` are nondegenerate,
`L₁ ≤ A × B` is a Lagrangian of `A ⊥ (-B)`, and `L₂ ≤ B × C` is a Lagrangian of `B ⊥ (-C)`,
then `lagrangianComp L₁ L₂` is a Lagrangian of `A ⊥ (-C)`. -/
theorem IsNondegenerate.isLagrangian_lagrangianComp {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} {C : FiniteBilinearModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate)
    {L₁ : AddSubgroup (A × B)} {L₂ : AddSubgroup (B × C)}
    (hL₁ : (A.prod B.neg).IsLagrangian L₁) (hL₂ : (B.prod C.neg).IsLagrangian L₂) :
    (A.prod C.neg).IsLagrangian (FiniteBilinearModule.lagrangianComp L₁ L₂) := by
  have hiso := hL₁.isIsotropic.lagrangianComp hL₂.isIsotropic
  rw [(A.prod C.neg).isLagrangian_def]
  refine le_antisymm (fun p hp ↦ ((A.prod C.neg).mem_orthogonalComplement_iff _ p).mpr
      fun q hq ↦ (A.prod C.neg).isIsotropic_def.mp hiso p hp q hq) fun p hxz ↦ ?_
  let x : A := p.1
  let z : C := p.2
  let M := (A.prod B.neg).prod (B.prod C.neg)
  have hM : M.IsNondegenerate :=
    ((A.prod B.neg).isNondegenerate_prod _).mpr
      ⟨(A.isNondegenerate_prod B.neg).mpr ⟨hA, B.isNondegenerate_neg.mpr hB⟩,
        (B.isNondegenerate_prod C.neg).mpr ⟨hB, C.isNondegenerate_neg.mpr hC⟩⟩
  let P : AddSubgroup M := L₁.prod L₂
  have hP : M.IsLagrangian P := by
    rw [M.isLagrangian_def]
    have hL₁o := (A.prod B.neg).isLagrangian_def L₁ |>.mp hL₁
    have hL₂o := (B.prod C.neg).isLagrangian_def L₂ |>.mp hL₂
    refine le_antisymm ?_ fun ⟨q₁, q₂⟩ hq ↦ AddSubgroup.mem_prod.mpr ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩
      rw [M.mem_orthogonalComplement_iff]
      rintro ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩
      rw [(A.prod B.neg).prod_pairing (B.prod C.neg)]
      have h1 := ((A.prod B.neg).mem_orthogonalComplement_iff L₁ a₁).mp (hL₁o ▸ ha₁) a₂ ha₂
      have h2 := ((B.prod C.neg).mem_orthogonalComplement_iff L₂ b₁).mp (hL₂o ▸ hb₁) b₂ hb₂
      rw [h1, h2, add_zero]
    · rw [hL₁o, (A.prod B.neg).mem_orthogonalComplement_iff]
      intro a₂ ha₂
      have hp0 := (M.mem_orthogonalComplement_iff P _).mp hq (a₂, 0) ⟨ha₂, L₂.zero_mem⟩
      rw [(A.prod B.neg).prod_pairing (B.prod C.neg), (B.prod C.neg).pairing_zero_right,
        add_zero] at hp0
      exact hp0
    · rw [hL₂o, (B.prod C.neg).mem_orthogonalComplement_iff]
      intro b₂ hb₂
      have hp0 := (M.mem_orthogonalComplement_iff P _).mp hq (0, b₂) ⟨L₁.zero_mem, hb₂⟩
      rw [(A.prod B.neg).prod_pairing (B.prod C.neg), (A.prod B.neg).pairing_zero_right,
        zero_add] at hp0
      exact hp0
  let ιB : B →+ M :=
    ((0 : B →+ A).prod (AddMonoidHom.id B)).prod ((AddMonoidHom.id B).prod (0 : B →+ C))
  let N : AddSubgroup M := ιB.range
  let u : M := ((x, (0 : B)), ((0 : B), z))
  have hu : u ∈ M.orthogonalComplement (P ⊓ M.orthogonalComplement N) := by
    rw [M.mem_orthogonalComplement_iff]
    rintro ⟨⟨(a : A), (b₁ : B)⟩, ⟨(b₂ : B), (c : C)⟩⟩ hw
    obtain ⟨hwP, hwN⟩ := AddSubgroup.mem_inf.mp hw
    have hb : b₁ = b₂ := IsNondegenerate.injective B hB <| AddMonoidHom.ext fun y ↦ by
      have htest := (M.mem_orthogonalComplement_iff N _).mp hwN (ιB y) ⟨y, rfl⟩
      change (A.pairing a 0 + -B.pairing b₁ y) + (B.pairing b₂ y + -C.pairing c 0) = 0 at htest
      rw [A.pairing_zero_right, C.pairing_zero_right, neg_zero, zero_add, add_zero,
        neg_add_eq_zero] at htest
      exact htest
    subst hb
    obtain ⟨haL₁, hcL₂⟩ := AddSubgroup.mem_prod.mp hwP
    have hpair := ((A.prod C.neg).mem_orthogonalComplement_iff _ p).mp hxz (a, c) ⟨b₁, haL₁, hcL₂⟩
    change (A.pairing x a + -B.pairing 0 b₁) + (B.pairing 0 b₁ + -C.pairing z c) = 0
    rw [B.pairing_zero_left, neg_zero, add_zero, zero_add]
    exact hpair
  rw [hM.orthogonalComplement_inf P (M.orthogonalComplement N),
    ← M.isLagrangian_def P |>.mp hP, hM.orthogonalComplement_orthogonalComplement M N] at hu
  obtain ⟨⟨⟨a, b₁⟩, ⟨b₂, c⟩⟩, hpP, _, ⟨y, rfl⟩, hsum⟩ := AddSubgroup.mem_sup.mp hu
  have hx_eq : a = x := (add_zero a).symm.trans (congrArg (fun w : M ↦ w.1.1) hsum)
  have hz_eq : c = z := (add_zero c).symm.trans (congrArg (fun w : M ↦ w.2.2) hsum)
  have hb₁_eq : b₁ = -y := eq_neg_of_add_eq_zero_left (congrArg (fun w : M ↦ w.1.2) hsum)
  have hb₂_eq : b₂ = -y := eq_neg_of_add_eq_zero_left (congrArg (fun w : M ↦ w.2.1) hsum)
  subst hx_eq; subst hz_eq; subst hb₁_eq; subst hb₂_eq
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.mp hpP
  exact ⟨-y, h₁, h₂⟩

/-- Two finite bilinear modules `A` and `B` are **Witt equivalent** if `A ⊥ (-B)` is metabolic. -/
def WittEquiv (A : FiniteBilinearModule.{u}) (B : FiniteBilinearModule.{v}) : Prop :=
  (A.prod B.neg).IsMetabolic

/-- Reflexivity of bilinear Witt equivalence on nondegenerate modules. -/
theorem IsNondegenerate.wittEquiv_refl {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) :
    WittEquiv A A :=
  hA.isMetabolic_prod_neg

private def bilProdNegSwapIsometry (A : FiniteBilinearModule.{u}) (B : FiniteBilinearModule.{v}) :
    Isometry (A.prod B.neg).neg (B.prod A.neg) where
  toAddEquiv := AddEquiv.prodComm
  map_pairing' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
    change B.pairing y₁ y₂ + -A.pairing x₁ x₂ = -(A.pairing x₁ x₂ + -B.pairing y₁ y₂); abel

/-- Symmetry of bilinear Witt equivalence. -/
@[symm]
theorem wittEquiv_symm {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
    (h : WittEquiv A B) : WittEquiv B A :=
  (bilProdNegSwapIsometry A B).isMetabolic_iff.mp ((isMetabolic_neg_iff (A.prod B.neg)).mpr h)

/-- Transitivity of bilinear Witt equivalence across nondegenerate modules. -/
theorem IsNondegenerate.wittEquiv_trans {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} {C : FiniteBilinearModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate)
    (hAB : WittEquiv A B) (hBC : WittEquiv B C) : WittEquiv A C := by
  obtain ⟨L₁, hL₁⟩ := hAB
  obtain ⟨L₂, hL₂⟩ := hBC
  exact ⟨lagrangianComp L₁ L₂, hA.isLagrangian_lagrangianComp hB hC hL₁ hL₂⟩

/-- Any bilinear isometry from a nondegenerate module `A` onto `B` induces `WittEquiv A B`. -/
theorem Isometry.wittEquiv {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
    (e : Isometry A B) (hA : A.IsNondegenerate) : WittEquiv A B := by
  refine ⟨(e.toAddEquiv : A →+ B).graph, ?_⟩
  rw [(A.prod B.neg).isLagrangian_def]
  refine le_antisymm ?_ fun ⟨x, y⟩ hxy ↦ ?_
  · intro p hp
    rw [(A.prod B.neg).mem_orthogonalComplement_iff]
    intro q hq
    obtain ⟨x₁, y₁⟩ := p
    obtain ⟨x₂, y₂⟩ := q
    simp only [AddMonoidHom.mem_graph] at hp hq
    rw [A.prod_pairing B.neg]
    change A.pairing x₁ x₂ + -B.pairing y₁ y₂ = 0
    rw [← hp, ← hq]
    change A.pairing x₁ x₂ + -B.pairing (e x₁) (e x₂) = 0
    rw [e.map_pairing, add_neg_cancel]
  · apply AddMonoidHom.mem_graph.mpr
    dsimp only
    apply e.symm.toAddEquiv.injective
    change e.symm (e x) = e.symm y
    rw [e.symm_apply_apply]
    apply IsNondegenerate.injective A hA
    ext z
    have hpair := ((A.prod B.neg).mem_orthogonalComplement_iff _ (x, y)).mp hxy
      (z, e z) (AddMonoidHom.mem_graph.mpr rfl)
    rw [A.prod_pairing B.neg] at hpair
    change A.pairing x z + -B.pairing y (e z) = 0 at hpair
    have he : B.pairing y (e z) = A.pairing (e.symm y) z := by
      rw [← e.symm.map_pairing, e.symm_apply_apply]
    rw [he, add_neg_eq_zero] at hpair
    exact hpair

/-- Every nondegenerate `A` is Witt equivalent to `H⊥ / H` for any isotropic `H`. -/
theorem IsNondegenerate.wittEquiv_orthogonalQuotient {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    WittEquiv A (A.orthogonalQuotient H) :=
  ⟨_, hA.isLagrangian_subquotientCorrespondence hH⟩

/-- Every nondegenerate finite bilinear module is Witt equivalent to its anisotropic core. -/
theorem IsNondegenerate.wittEquiv_anisotropicCore {A : FiniteBilinearModule.{u}}
    (hA : A.IsNondegenerate) : WittEquiv A A.anisotropicCore :=
  hA.wittEquiv_orthogonalQuotient A.isIsotropic_maximalIsotropicSubgroup

/-- `A` is Witt equivalent to `zero` if and only if `A` is metabolic. -/
@[simp, grind =]
theorem wittEquiv_zero_iff (A : FiniteBilinearModule.{u}) :
    WittEquiv A zero ↔ A.IsMetabolic :=
  (prodSubsingletonRightIsometry A zero).isMetabolic_iff

/-- Absorbing a metabolic summand preserves the bilinear Witt equivalence class. -/
theorem IsNondegenerate.wittEquiv_prod_of_isMetabolic {A : FiniteBilinearModule.{u}}
    {M : FiniteBilinearModule.{v}} (hA : A.IsNondegenerate) (hM : M.IsMetabolic) :
    WittEquiv (A.prod M) A := by
  obtain ⟨H, hH⟩ := hM
  let L : AddSubgroup ((A × M) × A) :=
    { carrier := {p | p.1.1 = p.2 ∧ p.1.2 ∈ H}
      zero_mem' := ⟨rfl, H.zero_mem⟩
      add_mem' := fun ⟨ha, hm⟩ ⟨hb, hn⟩ ↦ ⟨congrArg₂ (· + ·) ha hb, H.add_mem hm hn⟩
      neg_mem' := fun ⟨ha, hm⟩ ↦ ⟨congrArg Neg.neg ha, H.neg_mem hm⟩ }
  refine ⟨L, ?_⟩
  rw [((A.prod M).prod A.neg).isLagrangian_def]
  refine le_antisymm ?_ fun ⟨⟨x, y⟩, z⟩ hxyz ↦ ?_
  · intro p hp
    rw [((A.prod M).prod A.neg).mem_orthogonalComplement_iff]
    intro q hq
    obtain ⟨⟨a₁, m₁⟩, a₁'⟩ := p
    obtain ⟨⟨a₂, m₂⟩, a₂'⟩ := q
    obtain ⟨ha₁, hm₁⟩ := hp
    obtain ⟨ha₂, hm₂⟩ := hq
    dsimp only at ha₁ hm₁ ha₂ hm₂
    subst ha₁; subst ha₂
    rw [(A.prod M).prod_pairing A.neg, A.prod_pairing M]
    change (A.pairing a₁ a₂ + M.pairing m₁ m₂) + -A.pairing a₁ a₂ = 0
    have hm0 : M.pairing m₁ m₂ = 0 :=
      ((M.mem_orthogonalComplement_iff H m₁).mp ((M.isLagrangian_def H).mp hH ▸ hm₁)) m₂ hm₂
    rw [hm0, add_zero, add_neg_cancel]
  · refine ⟨?_, ?_⟩
    · dsimp only
      apply IsNondegenerate.injective A hA
      ext a
      have hpair := (((A.prod M).prod A.neg).mem_orthogonalComplement_iff L ((x, y), z)).mp
        hxyz ((a, 0), a) ⟨rfl, H.zero_mem⟩
      rw [(A.prod M).prod_pairing A.neg, A.prod_pairing M, M.pairing_zero_right, add_zero]
        at hpair
      change A.pairing x a + -A.pairing z a = 0 at hpair
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hpair)
    · dsimp only
      rw [(M.isLagrangian_def H).mp hH, M.mem_orthogonalComplement_iff]
      intro m hm
      have hpair := (((A.prod M).prod A.neg).mem_orthogonalComplement_iff L ((x, y), z)).mp
        hxyz ((0, m), 0) ⟨rfl, hm⟩
      rw [(A.prod M).prod_pairing A.neg, A.prod_pairing M, A.pairing_zero_right, zero_add]
        at hpair
      change M.pairing y m + -A.pairing z 0 = 0 at hpair
      rwa [A.pairing_zero_right, neg_zero, add_zero] at hpair

/-- A bilinear Lagrangian of `A ⊥ B` meeting both factors trivially is the graph of an
isometry `A ≅ -B`. -/
theorem exists_isometry_neg_mem_iff_of_isLagrangian {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} {H : AddSubgroup (A × B)}
    (hH : (A.prod B).IsLagrangian H)
    (hleft : ∀ x : A, (x, 0) ∈ H → x = 0) (hright : ∀ y : B, (0, y) ∈ H → y = 0) :
    ∃ e : Isometry A B.neg, ∀ x y, (x, y) ∈ H ↔ e x = y := by
  have hHo := (A.prod B).isLagrangian_def H |>.mp hH
  have hA : A.IsNondegenerate := A.isNondegenerate_of_radical_eq_bot <|
    (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ hleft x <| hHo ▸
      ((A.prod B).mem_orthogonalComplement_iff H _).mpr fun z _ ↦ by
        rw [A.prod_pairing B, (A.mem_radical_iff x).mp hx, pairing_zero_left, add_zero]
  have hB : B.IsNondegenerate := B.isNondegenerate_of_radical_eq_bot <|
    (AddSubgroup.eq_bot_iff_forall _).mpr fun y hy ↦ hright y <| hHo ▸
      ((A.prod B).mem_orthogonalComplement_iff H _).mpr fun z _ ↦ by
        rw [A.prod_pairing B, (B.mem_radical_iff y).mp hy, pairing_zero_left, zero_add]
  let π₁ : H →+ A := (AddMonoidHom.fst A B).comp H.subtype
  let π₂ : H →+ B := (AddMonoidHom.snd A B).comp H.subtype
  have h₁ : Function.Injective π₁ := by
    refine (injective_iff_map_eq_zero π₁).mpr fun ⟨⟨x, y⟩, hxy⟩ hx ↦ ?_
    obtain rfl : x = 0 := hx
    obtain rfl := hright y hxy
    rfl
  have h₂ : Function.Injective π₂ := by
    refine (injective_iff_map_eq_zero π₂).mpr fun ⟨⟨x, y⟩, hxy⟩ hy ↦ ?_
    obtain rfl : y = 0 := hy
    obtain rfl := hleft x hxy
    rfl
  have hsq : Nat.card H * Nat.card H = Nat.card A * Nat.card B := by
    rw [← pow_two, IsLagrangian.card_sq _ hH ((A.isNondegenerate_prod B).mpr ⟨hA, hB⟩)]
    exact Nat.card_prod A B
  have hHA := Nat.card_le_card_of_injective π₁ h₁
  have hHB := Nat.card_le_card_of_injective π₂ h₂
  have hpos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨e, hHe⟩ := AddSubgroup.exists_addEquiv_eq_graph
    ((Nat.bijective_iff_injective_and_card π₁).mpr ⟨h₁, by nlinarith⟩)
    ((Nat.bijective_iff_injective_and_card π₂).mpr ⟨h₂, by nlinarith⟩)
  refine ⟨⟨e, fun x₁ x₂ ↦ ?_⟩, fun x y ↦ by rw [hHe, AddMonoidHom.mem_graph]; rfl⟩
  have hmem₁ : (x₁, e x₁) ∈ H := by rw [hHe, AddMonoidHom.mem_graph]; rfl
  have hmem₂ : (x₂, e x₂) ∈ H := by rw [hHe, AddMonoidHom.mem_graph]; rfl
  have hiso := (A.prod B).isIsotropic_def.mp
    (IsLagrangian.isIsotropic (A.prod B) hH) _ hmem₁ _ hmem₂
  rw [A.prod_pairing B] at hiso
  change A.pairing x₁ x₂ + B.pairing (e x₁) (e x₂) = 0 at hiso
  change -(B.pairing (e x₁) (e x₂)) = A.pairing x₁ x₂
  exact neg_eq_of_add_eq_zero_left hiso

private def negNegIsometry (A : FiniteBilinearModule.{u}) : Isometry A.neg.neg A where
  toAddEquiv := AddEquiv.refl A
  map_pairing' x y := by
    change A.pairing x y = -(-A.pairing x y)
    exact (neg_neg _).symm

/-- **Uniqueness of anisotropic representatives under bilinear Witt equivalence.** Any Witt
equivalence between two anisotropic finite bilinear modules is realized by an isometry. -/
theorem WittEquiv.nonempty_isometry_of_isAnisotropic {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} (h : WittEquiv A B)
    (hA : A.IsAnisotropic) (hB : B.IsAnisotropic) :
    Nonempty (Isometry A B) := by
  obtain ⟨L, hL⟩ := h
  have hleft : ∀ x : A, (x, (0 : B.neg)) ∈ L → x = 0 := fun x hx ↦ by
    have hp := (A.prod B.neg).isIsotropic_def.mp
      (IsLagrangian.isIsotropic (A.prod B.neg) hL) _ hx _ hx
    rw [A.prod_pairing B.neg, B.neg.pairing_zero_right, add_zero] at hp
    exact hA.eq_zero_of_pairing_self_eq_zero hp
  have hright : ∀ y : B.neg, ((0 : A), y) ∈ L → y = 0 := fun (y : B) hy ↦ by
    have hp := (A.prod B.neg).isIsotropic_def.mp
      (IsLagrangian.isIsotropic (A.prod B.neg) hL) _ hy _ hy
    rw [A.prod_pairing B.neg, A.pairing_zero_right, zero_add] at hp
    change -B.pairing y y = 0 at hp
    exact hB.eq_zero_of_pairing_self_eq_zero (neg_eq_zero.mp hp)
  obtain ⟨e, _⟩ := exists_isometry_neg_mem_iff_of_isLagrangian hL hleft hright
  exact ⟨e.trans (negNegIsometry B)⟩

/-- **Uniqueness of bilinear anisotropic cores.** Any two maximal isotropic subgroups `H₁, H₂` of a
nondegenerate finite bilinear module `A` yield isometric orthogonal quotients
`H₁⊥ / H₁ ≅ H₂⊥ / H₂`. -/
theorem IsNondegenerate.nonempty_isometry_orthogonalQuotient_of_maximal
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate)
    {H₁ H₂ : AddSubgroup A} (hH₁ : Maximal A.IsIsotropic H₁) (hH₂ : Maximal A.IsIsotropic H₂) :
    Nonempty (Isometry (A.orthogonalQuotient H₁) (A.orthogonalQuotient H₂)) := by
  have hQ₁nd : (A.orthogonalQuotient H₁).IsNondegenerate :=
    (A.isNondegenerate_orthogonalQuotient_iff H₁).mpr
      (le_of_eq_of_le hA.radical_eq_bot bot_le)
  have hQ₂nd : (A.orthogonalQuotient H₂).IsNondegenerate :=
    (A.isNondegenerate_orthogonalQuotient_iff H₂).mpr
      (le_of_eq_of_le hA.radical_eq_bot bot_le)
  exact (hQ₁nd.wittEquiv_trans hA hQ₂nd (wittEquiv_symm (hA.wittEquiv_orthogonalQuotient hH₁.prop))
    (hA.wittEquiv_orthogonalQuotient hH₂.prop)).nonempty_isometry_of_isAnisotropic
      ((isAnisotropic_orthogonalQuotient_iff_maximal hH₁.prop).mpr hH₁)
      ((isAnisotropic_orthogonalQuotient_iff_maximal hH₂.prop).mpr hH₂)

/-- For any maximal isotropic `H ≤ A` (`A` nondegenerate), `H⊥ / H ≅ A.anisotropicCore`. -/
theorem IsNondegenerate.nonempty_isometry_orthogonalQuotient_anisotropicCore
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : Maximal A.IsIsotropic H) :
    Nonempty (Isometry (A.orthogonalQuotient H) A.anisotropicCore) :=
  hA.nonempty_isometry_orthogonalQuotient_of_maximal hH A.maximal_maximalIsotropicSubgroup

/-- **Anisotropic-core criterion for bilinear Witt equivalence.** Two nondegenerate modules `A` and
`B` are Witt equivalent if and only if their anisotropic cores are isometric. -/
theorem IsNondegenerate.wittEquiv_iff_nonempty_isometry_anisotropicCore
    {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    WittEquiv A B ↔ Nonempty (Isometry A.anisotropicCore B.anisotropicCore) := by
  refine ⟨fun hAB ↦ (hA.isNondegenerate_anisotropicCore.wittEquiv_trans hA
      hB.isNondegenerate_anisotropicCore (wittEquiv_symm hA.wittEquiv_anisotropicCore)
      (hA.wittEquiv_trans hB hB.isNondegenerate_anisotropicCore hAB hB.wittEquiv_anisotropicCore)
      ).nonempty_isometry_of_isAnisotropic
        A.isAnisotropic_anisotropicCore B.isAnisotropic_anisotropicCore,
    fun ⟨e⟩ ↦ hA.wittEquiv_trans hA.isNondegenerate_anisotropicCore hB
      hA.wittEquiv_anisotropicCore
      (hA.isNondegenerate_anisotropicCore.wittEquiv_trans hB.isNondegenerate_anisotropicCore hB
        (e.wittEquiv hA.isNondegenerate_anisotropicCore)
        (wittEquiv_symm hB.wittEquiv_anisotropicCore))⟩

/-- **Anisotropic-core criterion for bilinear metabolicity.** A nondegenerate module is metabolic if
and only if its anisotropic core is trivial (`Subsingleton`). -/
theorem IsNondegenerate.isMetabolic_iff_subsingleton_anisotropicCore
    {A : FiniteBilinearModule.{u}} (hA : A.IsNondegenerate) :
    A.IsMetabolic ↔ Subsingleton A.anisotropicCore := by
  rw [← wittEquiv_zero_iff A]
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨e⟩ := (hA.isNondegenerate_anisotropicCore.wittEquiv_trans hA isNondegenerate_zero
        (wittEquiv_symm hA.wittEquiv_anisotropicCore) h).nonempty_isometry_of_isAnisotropic
      A.isAnisotropic_anisotropicCore isAnisotropic_zero
    exact e.toAddEquiv.toEquiv.subsingleton
  · let _ : Unique A.anisotropicCore := uniqueOfSubsingleton 0
    let _ : Unique zero := uniqueOfSubsingleton 0
    exact hA.wittEquiv_trans hA.isNondegenerate_anisotropicCore
      isNondegenerate_zero hA.wittEquiv_anisotropicCore
      (Isometry.wittEquiv
        ⟨⟨Equiv.ofUnique A.anisotropicCore zero, fun _ _ ↦ rfl⟩,
          fun x y ↦ by
            have hx : x = 0 := Subsingleton.elim x 0
            have hy : y = 0 := Subsingleton.elim y 0
            subst hx; subst hy
            simp⟩
        hA.isNondegenerate_anisotropicCore)

end WittEquiv

/-! ## Minimum generator counts of finite abelian groups and anisotropic rank -/

section MinGenerators

/-- The **minimum number of generators** `μ(G)` of an additive commutative group `G`:
the least `n : ℕ` for which there exists an `n`-tuple `f : Fin n → G` generating `G`. -/
noncomputable def minGenerators (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ f : Fin n → G, AddSubgroup.closure (Set.range f) = ⊤}

private lemma minGenerators_set_nonempty (G : Type*) [AddCommGroup G] [Finite G] :
    {n : ℕ | ∃ f : Fin n → G, AddSubgroup.closure (Set.range f) = ⊤}.Nonempty := by
  refine ⟨Nat.card G, (Finite.equivFin G).symm, eq_top_iff.mpr fun g _ ↦ ?_⟩
  exact AddSubgroup.subset_closure ⟨(Finite.equivFin G) g, Equiv.symm_apply_apply _ g⟩

/-- Any generating `n`-tuple bounds `minGenerators G` from above by `n`. -/
theorem minGenerators_le_of_span {G : Type*} [AddCommGroup G] {n : ℕ}
    (f : Fin n → G) (hf : AddSubgroup.closure (Set.range f) = ⊤) :
    minGenerators G ≤ n :=
  Nat.sInf_le ⟨f, hf⟩

/-- Existence of a generating tuple of size `minGenerators G`. -/
theorem exists_generating_tuple (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ f : Fin (minGenerators G) → G, AddSubgroup.closure (Set.range f) = ⊤ :=
  Nat.sInf_mem (minGenerators_set_nonempty G)

/-- `minGenerators G = 0` if and only if `G` is subsingleton. -/
theorem minGenerators_eq_zero_iff (G : Type*) [AddCommGroup G] [Finite G] :
    minGenerators G = 0 ↔ Subsingleton G := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_generating_tuple G
    revert f
    rw [h]
    intro f hf
    have hrange : Set.range f = ∅ := Set.range_eq_empty f
    rw [hrange, AddSubgroup.closure_empty] at hf
    exact (subsingleton_iff_forall_eq 0).mpr fun x ↦
      AddSubgroup.mem_bot.mp (hf ▸ AddSubgroup.mem_top x)
  · intro _
    apply Nat.eq_zero_of_le_zero
    refine minGenerators_le_of_span Fin.elim0 ?_
    exact eq_top_iff.mpr fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact AddSubgroup.zero_mem _

private theorem minGenerators_le_of_addEquiv {G : Type u} {H : Type v}
    [AddCommGroup G] [Finite G] [AddCommGroup H] (φ : G ≃+ H) :
    minGenerators H ≤ minGenerators G := by
  obtain ⟨f, hf⟩ := exists_generating_tuple G
  refine minGenerators_le_of_span (φ ∘ f) ?_
  have hcomp : Set.range (φ ∘ f) = (φ : G →+ H) '' Set.range f := Set.range_comp φ f
  rw [hcomp, ← AddMonoidHom.map_closure (φ : G →+ H), hf, AddSubgroup.map_top]
  exact AddMonoidHom.range_eq_top.mpr φ.surjective

/-- Additive equivalences preserve `minGenerators`. -/
theorem minGenerators_congr {G : Type u} {H : Type v}
    [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H]
    (e : G ≃+ H) : minGenerators G = minGenerators H :=
  le_antisymm (minGenerators_le_of_addEquiv e.symm) (minGenerators_le_of_addEquiv e)

/-- Surjective additive homomorphisms do not increase `minGenerators`. -/
theorem minGenerators_le_of_surjective {G : Type u} {H : Type v}
    [AddCommGroup G] [Finite G] [AddCommGroup H]
    (φ : G →+ H) (hφ : Function.Surjective φ) :
    minGenerators H ≤ minGenerators G := by
  obtain ⟨f, hf⟩ := exists_generating_tuple G
  refine minGenerators_le_of_span (φ ∘ f) ?_
  rw [Set.range_comp, ← AddMonoidHom.map_closure φ, hf, AddSubgroup.map_top]
  exact AddMonoidHom.range_eq_top.mpr hφ

/-- The `p`-torsion subgroup of an additive commutative group. -/
private abbrev pTorsionSubgroup (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom p : G →+ G).ker

private theorem pTorsionSubgroup_nsmul_eq_zero {G : Type*} [AddCommGroup G] (p : ℕ)
    (x : pTorsionSubgroup G p) : p • x = 0 :=
  Subtype.ext x.2

/-- A finite abelian group generated by `n` elements has `p`-torsion `ZMod p`-dimension at most `n`
for every prime `p`. -/
private theorem finrank_pTorsion_le_of_span {G : Type*} [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] {n : ℕ} (f : Fin n → G) (hf : AddSubgroup.closure (Set.range f) = ⊤) :
    let _ : Module (ZMod p) (pTorsionSubgroup G p) :=
      AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero p)
    Module.finrank (ZMod p) (pTorsionSubgroup G p) ≤ n := by
  classical
  have : Module (ZMod p) (pTorsionSubgroup G p) :=
    AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero p)
  let pG : AddSubgroup G := AddSubgroup.map (nsmulAddMonoidHom p) ⊤
  let Q := G ⧸ pG
  have hQ_tors : ∀ x : Q, p • x = 0 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨g, AddSubgroup.mem_top g, rfl⟩
  have : Module (ZMod p) Q := AddCommGroup.zmodModule hQ_tors
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (pTorsionSubgroup G p) := Fintype.ofFinite (pTorsionSubgroup G p)
  have hspan : Submodule.span (ZMod p)
      (Set.range fun i ↦ QuotientAddGroup.mk (s := pG) (f i)) = ⊤ := by
    rw [eq_top_iff]
    rintro x hx
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    clear hx
    have hg : g ∈ AddSubgroup.closure (Set.range f) := hf ▸ AddSubgroup.mem_top g
    induction hg using AddSubgroup.closure_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        rw [QuotientAddGroup.mk_add]
        exact Submodule.add_mem _ ha hb
    | neg a _ ha =>
        rw [QuotientAddGroup.mk_neg]
        exact Submodule.neg_mem _ ha
  have hfinrank_Q : Module.finrank (ZMod p) Q ≤ n := by
    rw [← finrank_top (ZMod p) Q, ← hspan]
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  have hcard_mul : Nat.card (pTorsionSubgroup G p) * Nat.card pG = Nat.card G := by
    have h1 := AddSubgroup.card_mul_index (pTorsionSubgroup G p)
    have h2 : Nat.card (G ⧸ (pTorsionSubgroup G p)) = Nat.card pG := by
      have e := QuotientAddGroup.quotientKerEquivRange (nsmulAddMonoidHom p : G →+ G)
      have hr : (nsmulAddMonoidHom p : G →+ G).range = pG := by
        ext y; simp [pG]
      rw [hr] at e
      exact Nat.card_congr e.toEquiv
    have hidx : (pTorsionSubgroup G p).index = Nat.card (G ⧸ pTorsionSubgroup G p) := rfl
    rw [hidx, h2] at h1
    exact h1
  have hcard_Q : Nat.card Q * Nat.card pG = Nat.card G :=
    (mul_comm _ _).trans (AddSubgroup.card_mul_index pG)
  have hcard_eq : Nat.card (pTorsionSubgroup G p) = Nat.card Q :=
    Nat.mul_right_cancel Nat.card_pos (hcard_mul.trans hcard_Q.symm)
  have hp_card_T : Nat.card (pTorsionSubgroup G p) =
      p ^ Module.finrank (ZMod p) (pTorsionSubgroup G p) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hp_card_Q : Nat.card Q = p ^ Module.finrank (ZMod p) Q := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  rw [hp_card_T, hp_card_Q] at hcard_eq
  have hfr_eq : Module.finrank (ZMod p) (pTorsionSubgroup G p) = Module.finrank (ZMod p) Q :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard_eq
  convert hfr_eq.trans_le hfinrank_Q
  exact Subsingleton.elim _ _

/-- Auxiliary: a direct sum of `ZMod` modules of pairwise coprime positive orders is generated by
the diagonal element `(1, 1, ..., 1)`. -/
private theorem zmultiples_one_eq_top_of_pairwise_coprime {ι : Type*} [Finite ι]
    (n : ι → ℕ) (hn_pos : ∀ i, 0 < n i) (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j)) :
    AddSubgroup.zmultiples (fun i : ι ↦ (1 : ZMod (n i))) = ⊤ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [eq_top_iff]
  rintro x _
  have hcrt : ∀ (s : Finset ι), ∃ k : ℤ, ∀ i ∈ s, (k : ZMod (n i)) = x i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
        obtain ⟨k₀, hk₀⟩ := ih
        let M : ℕ := ∏ j ∈ s, n j
        have hcop_aM : Nat.Coprime (n a) M :=
          Nat.Coprime.prod_right fun j hj ↦ hcop (ne_of_mem_of_not_mem hj ha).symm
        have huv : Nat.gcdA (n a) M * (n a : ℤ) + Nat.gcdB (n a) M * (M : ℤ) = 1 := by
          have hg := Nat.gcd_eq_gcd_ab (n a) M
          rw [hcop_aM, Nat.cast_one] at hg
          linarith
        let v := Nat.gcdB (n a) M
        let k : ℤ := k₀ + ((x a).val - k₀) * (v * (M : ℤ))
        refine ⟨k, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with hia | his
        · subst hia
          have hvM : ((v * (M : ℤ) : ℤ) : ZMod (n i)) = 1 := by
            have h1 : ((Nat.gcdA (n i) M * (n i : ℤ) + v * (M : ℤ) : ℤ) : ZMod (n i)) =
                (1 : ZMod (n i)) := by simp [v, huv]
            simpa [v] using h1
          have : NeZero (n i) := ⟨(hn_pos i).ne'⟩
          have hcast : (((x i).val : ℤ) : ZMod (n i)) = x i := by
            rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          calc
            (k : ZMod (n i))
                = (k₀ : ZMod (n i)) +
                    (((x i).val : ℤ) - k₀) * ((v * (M : ℤ) : ℤ) : ZMod (n i)) := by
                  simp [k]
            _ = (k₀ : ZMod (n i)) + (((x i).val : ℤ) - k₀) * 1 := by rw [hvM]
            _ = x i := by rw [mul_one, add_sub_cancel, hcast]
        · have hdvd : (n i : ℤ) ∣ (M : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem n his)
          have hM0 : ((M : ℤ) : ZMod (n i)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
          calc
            (k : ZMod (n i)) = (k₀ : ZMod (n i)) + (((x a).val : ℤ) - k₀) * (v * (M : ℤ)) := by
              simp [k]
            _ = (k₀ : ZMod (n i)) := by rw [hM0]; ring
            _ = x i := hk₀ i his
  obtain ⟨k, hk⟩ := hcrt Finset.univ
  refine ⟨k, funext fun i ↦ ?_⟩
  simp [hk i (Finset.mem_univ i)]

/-- **Subgroup monotonicity of minimum generator counts.** Every subgroup `S` of a finite abelian
group `G` requires at most `minGenerators G` generators. -/
theorem minGenerators_subgroup_le {G : Type*} [AddCommGroup G] [Finite G] (S : AddSubgroup G) :
    minGenerators S ≤ minGenerators G := by
  obtain ⟨f, hf⟩ := exists_generating_tuple G
  let m := minGenerators G
  have hbound : ∀ (p : ℕ) [Fact p.Prime],
      let _ : Module (ZMod p) (pTorsionSubgroup S p) :=
        AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero p)
      Module.finrank (ZMod p) (pTorsionSubgroup S p) ≤ m := by
    intro p hp
    let _ : Module (ZMod p) (pTorsionSubgroup S p) :=
      AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero p)
    let _ : Module (ZMod p) (pTorsionSubgroup G p) :=
      AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero p)
    let _ : Fintype (pTorsionSubgroup S p) := Fintype.ofFinite _
    let _ : Fintype (pTorsionSubgroup G p) := Fintype.ofFinite _
    let incFun : pTorsionSubgroup S p → pTorsionSubgroup G p :=
      fun x ↦ ⟨x.1.1, Subtype.ext_iff.mp (x.2 : p • x.1 = 0)⟩
    have hinj : Function.Injective incFun := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : pTorsionSubgroup G p ↦ z.1) hxy))
    have hcard : p ^ Module.finrank (ZMod p) (pTorsionSubgroup S p) ≤
        p ^ Module.finrank (ZMod p) (pTorsionSubgroup G p) := by
      have h1 : Fintype.card (pTorsionSubgroup S p) =
          p ^ Module.finrank (ZMod p) (pTorsionSubgroup S p) := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      have h2 : Fintype.card (pTorsionSubgroup G p) =
          p ^ Module.finrank (ZMod p) (pTorsionSubgroup G p) := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
      rw [← h1, ← h2]
      exact Fintype.card_le_of_injective incFun hinj
    exact ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard).trans
      (finrank_pTorsion_le_of_span p f hf)
  obtain ⟨ι, hfin, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (G := S)
  let _ : Fintype ι := hfin
  classical
  let κ := {i : ι // 0 < e i}
  have hfiber_card : ∀ i : κ, Fintype.card {j : κ // p j.1 = p i.1} ≤ m := by
    intro i
    let q := p i.1
    have hq : Fact q.Prime := ⟨hp i.1⟩
    let _ : Module (ZMod q) (pTorsionSubgroup S q) :=
      AddCommGroup.zmodModule (pTorsionSubgroup_nsmul_eq_zero q)
    let _ : Fintype (pTorsionSubgroup S q) := Fintype.ofFinite _
    let atom : ∀ k : ι, 0 < e k → p k = q → ZMod (p k ^ e k) := fun k hpos hpk ↦
      ((q ^ (e k - 1) : ℕ) : ZMod (p k ^ e k))
    have hatom_tors : ∀ (k : ι) (hpos : 0 < e k) (hpk : p k = q), q • atom k hpos hpk = 0 := by
      intro k hpos hpk
      have hpow : p k * p k ^ (e k - 1) = p k ^ e k := by
        conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      have hzero : ((p k ^ e k : ℕ) : ZMod (p k ^ e k)) = 0 := ZMod.natCast_self _
      have hatom_eq : atom k hpos hpk = ((p k ^ (e k - 1) : ℕ) : ZMod (p k ^ e k)) := by
        simp [atom, hpk]
      calc
        q • atom k hpos hpk
            = p k • ((p k ^ (e k - 1) : ℕ) : ZMod (p k ^ e k)) := by
              rw [hatom_eq, hpk]
        _ = ((p k * p k ^ (e k - 1) : ℕ) : ZMod (p k ^ e k)) := by
              rw [nsmul_eq_mul, Nat.cast_mul]
        _ = 0 := by rw [hpow, hzero]
    let embFun : ({j : κ // p j.1 = q} → ZMod q) → pTorsionSubgroup S q := fun v ↦
      ⟨φ.symm (DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ
        fun k ↦ if hk : ∃ (hpos : 0 < e k), p k = q then
          (v ⟨⟨k, hk.1⟩, hk.2⟩).val • atom k hk.1 hk.2
        else 0), by
        change q • φ.symm _ = 0
        rw [← map_nsmul, AddEquiv.map_eq_zero_iff]
        ext k
        simp only [DirectSum.smul_apply, DirectSum.mk_apply_of_mem (Finset.mem_univ k),
          DirectSum.zero_apply]
        split_ifs with hk
        · rw [← mul_nsmul, mul_comm, mul_nsmul, hatom_tors k hk.1 hk.2, nsmul_zero]
        · simp⟩
    have hemb_inj : Function.Injective embFun := by
      intro v w hvw
      have h1 : φ (embFun v).1 = φ (embFun w).1 := congrArg φ (congrArg Subtype.val hvw)
      simp only [embFun, φ.apply_symm_apply] at h1
      ext ⟨⟨k, hpos⟩, hpk⟩
      have hcoord : DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ
            (fun k ↦ if hk : ∃ (hpos : 0 < e k), p k = q then
              (v ⟨⟨k, hk.1⟩, hk.2⟩).val • atom k hk.1 hk.2 else 0) k =
          DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ
            (fun k ↦ if hk : ∃ (hpos : 0 < e k), p k = q then
              (w ⟨⟨k, hk.1⟩, hk.2⟩).val • atom k hk.1 hk.2 else 0) k :=
        congrArg (fun d ↦ d k) h1
      simp only [DirectSum.mk_apply_of_mem (Finset.mem_univ k)] at hcoord
      have hk_ex : ∃ (hpos : 0 < e k), p k = q := ⟨hpos, hpk⟩
      rw [dite_eq_left_of_eq_true (eq_true hk_ex),
        dite_eq_left_of_eq_true (eq_true hk_ex)] at hcoord
      have hne : ((v ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) : ℕ) < p k ^ e k := by
        have hlt : (v ⟨⟨k, hpos⟩, hpk⟩).val < p k := by rw [hpk]; exact ZMod.val_lt _
        calc
          (v ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1)
              = (v ⟨⟨k, hpos⟩, hpk⟩).val * p k ^ (e k - 1) := by rw [hpk]
          _ < p k * p k ^ (e k - 1) :=
                Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (hp k).pos)
          _ = p k ^ e k := by conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      have hne' : ((w ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) : ℕ) < p k ^ e k := by
        have hlt : (w ⟨⟨k, hpos⟩, hpk⟩).val < p k := by rw [hpk]; exact ZMod.val_lt _
        calc
          (w ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1)
              = (w ⟨⟨k, hpos⟩, hpk⟩).val * p k ^ (e k - 1) := by rw [hpk]
          _ < p k * p k ^ (e k - 1) :=
                Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (hp k).pos)
          _ = p k ^ e k := by conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      have hval_eq : (v ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) =
          (w ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) := by
        have hcast : (((v ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) : ℕ) : ZMod (p k ^ e k)) =
            (((w ⟨⟨k, hpos⟩, hpk⟩).val * q ^ (e k - 1) : ℕ) : ZMod (p k ^ e k)) := by
          simpa [atom, nsmul_eq_mul] using hcoord
        have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
        rw [Nat.ModEq, Nat.mod_eq_of_lt hne, Nat.mod_eq_of_lt hne'] at hmod
        exact hmod
      have : NeZero q := ⟨hq.out.ne_zero⟩
      exact ZMod.val_injective q (Nat.mul_right_cancel (Nat.pow_pos hq.out.pos) hval_eq)
    have hcard_q : q ^ Fintype.card {j : κ // p j.1 = q} ≤
        q ^ Module.finrank (ZMod q) (pTorsionSubgroup S q) := by
      have h1 : Fintype.card ({j : κ // p j.1 = q} → ZMod q) =
          q ^ Fintype.card {j : κ // p j.1 = q} := by
        rw [Fintype.card_fun, ZMod.card]
      have h2 : Fintype.card (pTorsionSubgroup S q) =
          q ^ Module.finrank (ZMod q) (pTorsionSubgroup S q) := by
        rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]
      rw [← h1, ← h2]
      exact Fintype.card_le_of_injective embFun hemb_inj
    exact ((Nat.pow_le_pow_iff_right hq.out.one_lt).mp hcard_q).trans (hbound q)
  let slot : κ → Fin m := fun i ↦
    Fin.castLE (hfiber_card i) ((Fintype.equivFin {j : κ // p j.1 = p i.1}) ⟨i, rfl⟩)
  have hslot_inj : ∀ {i j : κ}, p i.1 = p j.1 → slot i = slot j → i = j := by
    intro i j hpij hst
    have h1 : (Fintype.equivFin {k : κ // p k.1 = p i.1}) ⟨i, rfl⟩ =
        (Fintype.equivFin {k : κ // p k.1 = p i.1}) ⟨j, hpij.symm⟩ := by
      apply Fin.ext
      have hval : (slot i).val = (slot j).val := congrArg Fin.val hst
      simp only [slot, Fin.val_castLE] at hval
      rw [hval]
      have hfun : ∀ (q : ℕ) (hq : q = p j.1),
          ((Fintype.equivFin {k : κ // p k.1 = q}) ⟨j, hq.symm⟩).val =
            ((Fintype.equivFin {k : κ // p k.1 = p j.1}) ⟨j, rfl⟩).val := by
        rintro _ rfl; rfl
      exact (hfun (p i.1) hpij).symm
    exact congrArg Subtype.val ((Fintype.equivFin _).injective h1)
  let g : Fin m → S := fun s ↦
    φ.symm (DirectSum.mk (fun k : ι ↦ ZMod (p k ^ e k)) Finset.univ fun k ↦
      if hk : 0 < e k then if slot ⟨k, hk⟩ = s then 1 else 0 else 0)
  refine minGenerators_le_of_span g ?_
  rw [eq_top_iff]
  rintro x _
  suffices hds : ∀ d : DirectSum ι (fun k ↦ ZMod (p k ^ e k)),
      φ.symm d ∈ AddSubgroup.closure (Set.range g) by
    simpa using hds (φ x)
  intro d
  induction d using DirectSum.induction_on with
  | zero => simp
  | @of k c =>
      by_cases hk : 0 < e k
      · let s := slot ⟨k, hk⟩
        let F := {j : κ // slot j = s}
        have hcop : Pairwise fun a b : F ↦ Nat.Coprime (p a.1.1 ^ e a.1.1) (p b.1.1 ^ e b.1.1) := by
          intro a b hab
          have hp_ne : p a.1.1 ≠ p b.1.1 := fun hpeq ↦
            hab (Subtype.ext (hslot_inj hpeq (a.2.trans b.2.symm)))
          exact Nat.Coprime.pow _ _ ((hp a.1.1).coprime_iff_not_dvd.mpr fun hdvd ↦
            hp_ne ((Nat.prime_dvd_prime_iff_eq (hp a.1.1) (hp b.1.1)).mp hdvd))
        let target : ∀ a : F, ZMod (p a.1.1 ^ e a.1.1) := fun a ↦
          if ha : a.1.1 = k then ha ▸ c else 0
        have hmem := zmultiples_one_eq_top_of_pairwise_coprime
          (fun a : F ↦ p a.1.1 ^ e a.1.1) (fun a : F ↦ Nat.pow_pos (hp a.1.1).pos) hcop
        have htarget :
            target ∈ AddSubgroup.zmultiples (fun a : F ↦ (1 : ZMod (p a.1.1 ^ e a.1.1))) :=
          hmem ▸ AddSubgroup.mem_top target
        obtain ⟨n, hn⟩ := htarget
        have hgen : n • g s = φ.symm (DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) k c) := by
          dsimp only [g]
          rw [← map_zsmul]
          congr 1
          ext j
          simp only [DirectSum.smul_apply, DirectSum.mk_apply_of_mem (Finset.mem_univ j)]
          by_cases hjk : j = k
          · subst hjk
            simp only [hk, ↓reduceDIte, s, ↓reduceIte, DirectSum.of_eq_same]
            have h1 := congr_fun hn ⟨⟨j, hk⟩, rfl⟩
            simpa [target] using h1
          · rw [DirectSum.of_eq_of_ne _ _ _ hjk]
            split_ifs with hjpos hjslot
            · have h1 := congr_fun hn ⟨⟨j, hjpos⟩, hjslot⟩
              simpa [target, hjk] using h1
            · simp
            · simp
        rw [← hgen]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨s, rfl⟩)) n
      · have he0 : e k = 0 := Nat.eq_zero_of_not_pos hk
        have hcard1 : p k ^ e k = 1 := by rw [he0, pow_zero]
        have hc0 : c = 0 := by
          have : Subsingleton (ZMod (p k ^ e k)) := hcard1 ▸ inferInstance
          exact Subsingleton.elim c 0
        subst hc0
        simp
  | add d₁ d₂ hd₁ hd₂ =>
      rw [map_add]
      exact AddSubgroup.add_mem _ hd₁ hd₂

/-- The **anisotropic generator count** `μ_{an}(A) := μ(A.anisotropicCore)` of a finite bilinear
module `A`: the minimum number of generators of its anisotropic core. -/
noncomputable def anisotropicGeneratorCount (A : FiniteBilinearModule.{u}) : ℕ :=
  minGenerators A.anisotropicCore

/-- Bilinear isometries preserve `anisotropicGeneratorCount`. -/
theorem Isometry.anisotropicGeneratorCount_eq {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} (hA : A.IsNondegenerate) (e : Isometry A B) :
    A.anisotropicGeneratorCount = B.anisotropicGeneratorCount := by
  have hB : B.IsNondegenerate := e.isNondegenerate_iff.mp hA
  obtain ⟨eCore⟩ := (hA.wittEquiv_iff_nonempty_isometry_anisotropicCore hB).mp (e.wittEquiv hA)
  exact minGenerators_congr eCore.toAddEquiv

/-- Bilinear Witt-equivalent nondegenerate modules have equal `anisotropicGeneratorCount`. -/
theorem WittEquiv.anisotropicGeneratorCount_eq {A : FiniteBilinearModule.{u}}
    {B : FiniteBilinearModule.{v}} (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (hAB : WittEquiv A B) :
    A.anisotropicGeneratorCount = B.anisotropicGeneratorCount := by
  obtain ⟨eCore⟩ := (hA.wittEquiv_iff_nonempty_isometry_anisotropicCore hB).mp hAB
  exact minGenerators_congr eCore.toAddEquiv

/-- **Orthogonal-splitting bound on the anisotropic generator count (Gilmer's splitting bound).**
If a nondegenerate finite bilinear module `A` is isometric to `B ⊥ C` where `B` is nondegenerate
and `C` is metabolic, then `A.anisotropicGeneratorCount ≤ minGenerators B`. -/
theorem IsNondegenerate.anisotropicGeneratorCount_le_of_isometry_prod
    {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}} {C : FiniteBilinearModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsMetabolic)
    (e : Isometry A (B.prod C)) :
    A.anisotropicGeneratorCount ≤ minGenerators B := by
  have hAB : WittEquiv A B :=
    hA.wittEquiv_trans ((B.isNondegenerate_prod C).mpr ⟨hB,
      (e.isNondegenerate_iff.mp hA |> (B.isNondegenerate_prod C).mp).2⟩) hB
      (e.wittEquiv hA) (hB.wittEquiv_prod_of_isMetabolic hC)
  rw [hAB.anisotropicGeneratorCount_eq hA hB, anisotropicGeneratorCount]
  calc
    minGenerators B.anisotropicCore
        ≤ minGenerators (B.orthogonalComplement B.maximalIsotropicSubgroup) :=
          minGenerators_le_of_surjective
            (B.orthogonalQuotientMk B.maximalIsotropicSubgroup)
            (B.orthogonalQuotientMk_surjective B.maximalIsotropicSubgroup)
    _ ≤ minGenerators B :=
          minGenerators_subgroup_le (B.orthogonalComplement B.maximalIsotropicSubgroup)

end MinGenerators

end TauCeti.FiniteBilinearModule
