/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SemidirectProduct
public import PaperLib.GroupTheory.Abelianization.Coinvariants

import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Abelianization of Semidirect Products

For any group homomorphism `φ : Q →* MulAut N`, this module constructs the homomorphism-indexed
coinvariant quotient `PaperLib.SemidirectProduct.Coinvariants φ`, bridges it to
`MulDistribMulAction.AbelianizedCoinvariants Q N` when `φ = MulDistribMulAction.toMulAut Q N`, and
establishes the canonical decompositions `(N ⋊[φ] Q)^ab ≃* Coinvariants φ × Q^ab` and
`(N ⋊[φ] Q)^ab ≃* Coinvariants (abelianizationAct φ) × Q^ab` under standard Lean axioms. We also
characterize membership in the commutator subgroup `commutator (N ⋊[φ] Q)` and perfectness
`Group.IsPerfect (N ⋊[φ] Q)`, and compute the concrete infinite-dihedral inversion action
`Multiplicative ℤ ⋊ Multiplicative (ZMod 2)`, whose coinvariant quotient has cardinality `2` and
whose abelianization is the Klein four-group of cardinality `4` (contrasting with the infinite
abelianization of the direct product `Multiplicative ℤ × Multiplicative (ZMod 2)`).

## Main definitions

- `PaperLib.SemidirectProduct.displacementSet`, `PaperLib.SemidirectProduct.displacementSubgroup`,
  `PaperLib.SemidirectProduct.coinvariantKer`, `PaperLib.SemidirectProduct.Coinvariants`,
  `PaperLib.SemidirectProduct.coinvariantsMk`, `PaperLib.SemidirectProduct.coinvariantsDesc`,
  `PaperLib.SemidirectProduct.coinvariantsToMulAutMulEquiv`: homomorphism-indexed coinvariant API
  for `φ : Q →* MulAut N` and bridge to `MulDistribMulAction.AbelianizedCoinvariants`.
- `PaperLib.SemidirectProduct.toCoinvariantsProdAbelianization`,
  `PaperLib.SemidirectProduct.abelianizationMulEquiv`,
  `PaperLib.SemidirectProduct.abelianizationMulEquivOfAction`,
  `PaperLib.SemidirectProduct.abelianizationAct`,
  `PaperLib.SemidirectProduct.coinvariantsAbelianizationMulEquiv`,
  `PaperLib.SemidirectProduct.abelianizationMulEquivAbelianizationCoinvariants`,
  `PaperLib.SemidirectProduct.abelianizationMulEquivAbelianizationCoinvariantsOfAction`:
  abelianization decompositions for `N ⋊[φ] Q`.
- `PaperLib.SemidirectProduct.zmodTwoInvAction`,
  `PaperLib.SemidirectProduct.coinvariantsZmodTwoInvActionMulEquiv`,
  `PaperLib.SemidirectProduct.abelianizationZmodTwoInvActionMulEquiv`: inversion action of
  `Multiplicative (ZMod 2)` on `Multiplicative ℤ` and explicit identifications of its coinvariant
  quotient and abelianization.

## Main results

- `PaperLib.SemidirectProduct.mem_commutator_iff`,
  `PaperLib.SemidirectProduct.inl_mul_inr_mem_commutator_iff`,
  `PaperLib.SemidirectProduct.inl_mem_commutator_iff`,
  `PaperLib.SemidirectProduct.inr_mem_commutator_iff`,
  `PaperLib.SemidirectProduct.isPerfect_iff`,
  `PaperLib.SemidirectProduct.isPerfect_toMulAut_iff`: commutator membership and perfectness
  criteria for `N ⋊[φ] Q`.
- `PaperLib.SemidirectProduct.natCard_coinvariants_zmodTwoInvAction`,
  `PaperLib.SemidirectProduct.natCard_abelianization_semidirectProduct_zmodTwoInvAction`,
  `PaperLib.SemidirectProduct.infinite_abelianization_prod_multiplicative_int_zmod_two`,
  `PaperLib.SemidirectProduct.displacementSubgroup_zmodTwoInvAction_ne_bot`,
  `PaperLib.SemidirectProduct.coinvariantKer_zmodTwoInvAction_ne_top`,
  `PaperLib.SemidirectProduct.not_isPerfect_semidirectProduct_zmodTwoInvAction`: cardinality,
  nontriviality, and non-perfectness results for the infinite dihedral semidirect product.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Chapter I,
  Sections 2--6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer,
  Chapter 3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

semidirect product, abelianization, coinvariants, commutator subgroup, perfect group,
infinite dihedral group
-/

public section

open scoped commutatorElement

namespace PaperLib.SemidirectProduct

open _root_.SemidirectProduct (inl inr inl_aut inl_left_mul_inr_right)

/-! ### 1. Homomorphism-indexed coinvariants -/

section CoinvariantsAPI

variable {N Q : Type*} [Group N] [Group Q]

/-- The set of action displacements `{φ q n * n⁻¹ | q : Q, n : N}` associated to an automorphism
action `φ : Q →* MulAut N`, factored onto `MulDistribMulAction.displacementSet` via
`MulDistribMulAction.compHom N φ`. -/
@[expose]
def displacementSet (φ : Q →* MulAut N) : Set N :=
  @MulDistribMulAction.displacementSet Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Definitional expansion of `PaperLib.SemidirectProduct.displacementSet`. -/
theorem displacementSet_def (φ : Q →* MulAut N) :
    displacementSet φ = { x | ∃ (q : Q) (n : N), φ q n * n⁻¹ = x } := by rfl

/-- Membership criterion for `PaperLib.SemidirectProduct.displacementSet φ`. -/
@[grind =]
theorem mem_displacementSet_iff {φ : Q →* MulAut N} {x : N} :
    x ∈ displacementSet φ ↔ ∃ (q : Q) (n : N), φ q n * n⁻¹ = x := by rfl

/-- Every displacement `φ q n * n⁻¹` belongs to `PaperLib.SemidirectProduct.displacementSet φ`. -/
theorem mul_inv_mem_displacementSet (φ : Q →* MulAut N) (q : Q) (n : N) :
    φ q n * n⁻¹ ∈ displacementSet φ :=
  @MulDistribMulAction.mul_inv_mem_displacementSet Q N _ _ (MulDistribMulAction.compHom N φ) q n

/-- The displacement normal subgroup `D(φ) ◁ N`, factored onto
`MulDistribMulAction.displacementSubgroup` via `MulDistribMulAction.compHom N φ`. -/
@[expose]
def displacementSubgroup (φ : Q →* MulAut N) : Subgroup N :=
  @MulDistribMulAction.displacementSubgroup Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Definitional expansion of `PaperLib.SemidirectProduct.displacementSubgroup`. -/
theorem displacementSubgroup_def (φ : Q →* MulAut N) :
    displacementSubgroup φ = Subgroup.normalClosure (displacementSet φ) := by rfl

/-- `PaperLib.SemidirectProduct.displacementSubgroup φ` is normal in `N`. -/
instance instNormalDisplacementSubgroup (φ : Q →* MulAut N) : (displacementSubgroup φ).Normal :=
  @MulDistribMulAction.instNormalDisplacementSubgroup Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Every displacement `φ q n * n⁻¹` belongs to
`PaperLib.SemidirectProduct.displacementSubgroup φ`. -/
theorem mul_inv_mem_displacementSubgroup (φ : Q →* MulAut N) (q : Q) (n : N) :
    φ q n * n⁻¹ ∈ displacementSubgroup φ :=
  @MulDistribMulAction.mul_inv_mem_displacementSubgroup Q N _ _
    (MulDistribMulAction.compHom N φ) q n

/-- A normal subgroup `K ◁ N` contains `displacementSubgroup φ` if and only if it contains every
displacement `φ q n * n⁻¹`. -/
theorem displacementSubgroup_le_iff {φ : Q →* MulAut N} {K : Subgroup N} [K.Normal] :
    displacementSubgroup φ ≤ K ↔ ∀ (q : Q) (n : N), φ q n * n⁻¹ ∈ K :=
  @MulDistribMulAction.displacementSubgroup_le_iff Q N _ _
    (MulDistribMulAction.compHom N φ) K _

/-- When `N` has commutative multiplication, `displacementSubgroup φ` equals the plain subgroup
generated by `displacementSet φ`. -/
theorem displacementSubgroup_eq_closure (φ : Q →* MulAut N) [IsMulCommutative N] :
    displacementSubgroup φ = Subgroup.closure (displacementSet φ) :=
  @MulDistribMulAction.displacementSubgroup_eq_closure Q N _ _
    (MulDistribMulAction.compHom N φ) _

/-- The coinvariant commutator subgroup `coinvariantKer φ := displacementSubgroup φ ⊔ commutator N`
in `N`, factored onto `MulDistribMulAction.coinvariantKer` via `MulDistribMulAction.compHom N φ`. -/
@[expose]
def coinvariantKer (φ : Q →* MulAut N) : Subgroup N :=
  @MulDistribMulAction.coinvariantKer Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Definitional expansion of `PaperLib.SemidirectProduct.coinvariantKer`. -/
theorem coinvariantKer_def (φ : Q →* MulAut N) :
    coinvariantKer φ = displacementSubgroup φ ⊔ commutator N := by rfl

/-- `PaperLib.SemidirectProduct.coinvariantKer φ` is normal in `N`. -/
instance instNormalCoinvariantKer (φ : Q →* MulAut N) : (coinvariantKer φ).Normal :=
  @MulDistribMulAction.instNormalCoinvariantKer Q N _ _ (MulDistribMulAction.compHom N φ)

/-- `displacementSubgroup φ` is contained in `coinvariantKer φ`. -/
theorem displacementSubgroup_le_coinvariantKer (φ : Q →* MulAut N) :
    displacementSubgroup φ ≤ coinvariantKer φ :=
  @MulDistribMulAction.displacementSubgroup_le_coinvariantKer Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- `commutator N` is contained in `coinvariantKer φ`. -/
theorem commutator_le_coinvariantKer (φ : Q →* MulAut N) : commutator N ≤ coinvariantKer φ :=
  @MulDistribMulAction.commutator_le_coinvariantKer Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Every displacement `φ q n * n⁻¹` belongs to `coinvariantKer φ`. -/
theorem mul_inv_mem_coinvariantKer (φ : Q →* MulAut N) (q : Q) (n : N) :
    φ q n * n⁻¹ ∈ coinvariantKer φ :=
  @MulDistribMulAction.mul_inv_mem_coinvariantKer Q N _ _ (MulDistribMulAction.compHom N φ) q n

/-- A normal subgroup `K ◁ N` contains `coinvariantKer φ` if and only if it contains all
displacements `φ q n * n⁻¹` and `commutator N`. -/
theorem coinvariantKer_le_iff {φ : Q →* MulAut N} {K : Subgroup N} [K.Normal] :
    coinvariantKer φ ≤ K ↔ (∀ (q : Q) (n : N), φ q n * n⁻¹ ∈ K) ∧ commutator N ≤ K :=
  @MulDistribMulAction.coinvariantKer_le_iff Q N _ _ (MulDistribMulAction.compHom N φ) K _

/-- When `N` has commutative multiplication, `coinvariantKer φ` equals `displacementSubgroup φ`. -/
@[simp]
theorem coinvariantKer_eq_displacementSubgroup (φ : Q →* MulAut N) [IsMulCommutative N] :
    coinvariantKer φ = displacementSubgroup φ :=
  @MulDistribMulAction.coinvariantKer_eq_displacementSubgroup Q N _ _
    (MulDistribMulAction.compHom N φ) _

/-- The quotient `N ⧸ coinvariantKer φ` has commutative multiplication. -/
instance instIsMulCommutativeQuotientCoinvariantKer (φ : Q →* MulAut N) :
    IsMulCommutative (N ⧸ coinvariantKer φ) :=
  @MulDistribMulAction.instIsMulCommutativeQuotientCoinvariantKer Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- The abelianized coinvariant quotient `Coinvariants φ := N ⧸ coinvariantKer φ`, factored onto
`MulDistribMulAction.AbelianizedCoinvariants` via `MulDistribMulAction.compHom N φ`. -/
@[expose]
def Coinvariants (φ : Q →* MulAut N) : Type _ :=
  @MulDistribMulAction.AbelianizedCoinvariants Q N _ _ (MulDistribMulAction.compHom N φ)

open scoped IsMulCommutative in
/-- `PaperLib.SemidirectProduct.Coinvariants φ` is a commutative group. -/
instance instCommGroupCoinvariants (φ : Q →* MulAut N) : CommGroup (Coinvariants φ) :=
  @MulDistribMulAction.AbelianizedCoinvariants.instCommGroup Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- `PaperLib.SemidirectProduct.Coinvariants φ` is inhabited by `1`. -/
instance instInhabitedCoinvariants (φ : Q →* MulAut N) : Inhabited (Coinvariants φ) :=
  @MulDistribMulAction.AbelianizedCoinvariants.instInhabited Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- Canonical surjective projection `N →* Coinvariants φ`, factored onto
`MulDistribMulAction.AbelianizedCoinvariants.mk` via `MulDistribMulAction.compHom N φ`. -/
@[expose]
def coinvariantsMk (φ : Q →* MulAut N) : N →* Coinvariants φ :=
  @MulDistribMulAction.AbelianizedCoinvariants.mk Q N _ _ (MulDistribMulAction.compHom N φ)

/-- Definitional expansion of `PaperLib.SemidirectProduct.coinvariantsMk`. -/
theorem coinvariantsMk_def (φ : Q →* MulAut N) :
    coinvariantsMk φ = QuotientGroup.mk' (coinvariantKer φ) := by rfl

/-- `PaperLib.SemidirectProduct.coinvariantsMk φ` is surjective. -/
theorem coinvariantsMk_surjective (φ : Q →* MulAut N) : Function.Surjective (coinvariantsMk φ) :=
  @MulDistribMulAction.AbelianizedCoinvariants.mk_surjective Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- The kernel of `PaperLib.SemidirectProduct.coinvariantsMk φ` is `coinvariantKer φ`. -/
@[simp]
theorem ker_coinvariantsMk (φ : Q →* MulAut N) : (coinvariantsMk φ).ker = coinvariantKer φ :=
  @MulDistribMulAction.AbelianizedCoinvariants.ker_mk Q N _ _
    (MulDistribMulAction.compHom N φ)

/-- An element `n : N` maps to `1` in `PaperLib.SemidirectProduct.Coinvariants φ` if and only if
`n ∈ coinvariantKer φ`. -/
@[simp, grind =]
theorem coinvariantsMk_eq_one_iff {φ : Q →* MulAut N} {n : N} :
    coinvariantsMk φ n = 1 ↔ n ∈ coinvariantKer φ :=
  @MulDistribMulAction.AbelianizedCoinvariants.mk_eq_one_iff Q N _ _
    (MulDistribMulAction.compHom N φ) n

/-- `coinvariantsMk φ` equalizes the `φ`-action: `coinvariantsMk φ (φ q n) = coinvariantsMk φ n`. -/
@[simp, grind =]
theorem coinvariantsMk_aut (φ : Q →* MulAut N) (q : Q) (n : N) :
    coinvariantsMk φ (φ q n) = coinvariantsMk φ n :=
  @MulDistribMulAction.AbelianizedCoinvariants.mk_smul Q N _ _
    (MulDistribMulAction.compHom N φ) q n

/-- Extensionality of monoid homomorphisms out of `PaperLib.SemidirectProduct.Coinvariants φ`. -/
@[ext (iff := false)]
theorem coinvariants_hom_ext {φ : Q →* MulAut N} {M : Type*} [Monoid M]
    {f g : Coinvariants φ →* M} (h : f.comp (coinvariantsMk φ) = g.comp (coinvariantsMk φ)) :
    f = g :=
  @MulDistribMulAction.AbelianizedCoinvariants.hom_ext Q N _ _
    (MulDistribMulAction.compHom N φ) M _ f g h

/-- Two monoid homomorphisms out of `PaperLib.SemidirectProduct.Coinvariants φ` are equal if and
only if their precompositions with `coinvariantsMk φ` are equal. -/
theorem coinvariants_hom_ext_iff {φ : Q →* MulAut N} {M : Type*} [Monoid M]
    {f g : Coinvariants φ →* M} :
    f = g ↔ f.comp (coinvariantsMk φ) = g.comp (coinvariantsMk φ) :=
  @MulDistribMulAction.AbelianizedCoinvariants.hom_ext_iff Q N _ _
    (MulDistribMulAction.compHom N φ) M _ f g

/-- Universal descent out of `PaperLib.SemidirectProduct.Coinvariants φ` into a commutative group
`A`, factored onto `MulDistribMulAction.AbelianizedCoinvariants.desc` via
`MulDistribMulAction.compHom N φ`. -/
@[expose]
def coinvariantsDesc (φ : Q →* MulAut N) {A : Type*} [Group A] [IsMulCommutative A]
    (f : N →* A) (hf : ∀ (q : Q) (n : N), f (φ q n) = f n) : Coinvariants φ →* A :=
  @MulDistribMulAction.AbelianizedCoinvariants.desc Q N A _ _
    (MulDistribMulAction.compHom N φ) _ _ f hf

/-- Definitional expansion of `PaperLib.SemidirectProduct.coinvariantsDesc`. -/
theorem coinvariantsDesc_def (φ : Q →* MulAut N) {A : Type*} [Group A] [IsMulCommutative A]
    (f : N →* A) (hf : ∀ (q : Q) (n : N), f (φ q n) = f n) :
    (coinvariantsDesc φ f hf).comp (coinvariantsMk φ) = f :=
  @MulDistribMulAction.AbelianizedCoinvariants.desc_comp_mk Q N A _ _
    (MulDistribMulAction.compHom N φ) _ _ f hf

/-- Evaluating `PaperLib.SemidirectProduct.coinvariantsDesc φ f hf` on `coinvariantsMk φ n` gives
`f n`. -/
@[simp, grind =]
theorem coinvariantsDesc_mk (φ : Q →* MulAut N) {A : Type*} [Group A] [IsMulCommutative A]
    (f : N →* A) (hf : ∀ (q : Q) (n : N), f (φ q n) = f n) (n : N) :
    coinvariantsDesc φ f hf (coinvariantsMk φ n) = f n :=
  @MulDistribMulAction.AbelianizedCoinvariants.desc_mk Q N A _ _
    (MulDistribMulAction.compHom N φ) _ _ f hf n

end CoinvariantsAPI

/-! ### 2. Bridge to `MulDistribMulAction` -/

section BridgeToMulDistribMulAction

variable (Q N : Type*) [Group Q] [Group N] [MulDistribMulAction Q N]

/-- For `φ = MulDistribMulAction.toMulAut Q N`, `PaperLib.SemidirectProduct.displacementSet`
coincides with `MulDistribMulAction.displacementSet Q N`. -/
@[simp]
theorem displacementSet_toMulAut :
    displacementSet (MulDistribMulAction.toMulAut Q N) =
      MulDistribMulAction.displacementSet Q N := by rfl

/-- For `φ = MulDistribMulAction.toMulAut Q N`, `PaperLib.SemidirectProduct.displacementSubgroup`
coincides with `MulDistribMulAction.displacementSubgroup Q N`. -/
@[simp]
theorem displacementSubgroup_toMulAut :
    displacementSubgroup (MulDistribMulAction.toMulAut Q N) =
      MulDistribMulAction.displacementSubgroup Q N := by rfl

/-- For `φ = MulDistribMulAction.toMulAut Q N`, `PaperLib.SemidirectProduct.coinvariantKer`
coincides with `MulDistribMulAction.coinvariantKer Q N`. -/
@[simp]
theorem coinvariantKer_toMulAut :
    coinvariantKer (MulDistribMulAction.toMulAut Q N) =
      MulDistribMulAction.coinvariantKer Q N := by rfl

/-- Canonical identity isomorphism between `Coinvariants (MulDistribMulAction.toMulAut Q N)` and
`MulDistribMulAction.AbelianizedCoinvariants Q N`. -/
def coinvariantsToMulAutMulEquiv :
    Coinvariants (MulDistribMulAction.toMulAut Q N) ≃*
      MulDistribMulAction.AbelianizedCoinvariants Q N :=
  MulEquiv.refl _

/-- Definitional expansion of `PaperLib.SemidirectProduct.coinvariantsToMulAutMulEquiv`. -/
theorem coinvariantsToMulAutMulEquiv_def :
    coinvariantsToMulAutMulEquiv Q N = MulEquiv.refl _ := by rfl

variable {Q N} in
/-- Evaluating `coinvariantsToMulAutMulEquiv Q N` on `coinvariantsMk _ n` gives
`MulDistribMulAction.AbelianizedCoinvariants.mk Q n`. -/
@[simp, grind =]
theorem coinvariantsToMulAutMulEquiv_mk (n : N) :
    coinvariantsToMulAutMulEquiv Q N (coinvariantsMk (MulDistribMulAction.toMulAut Q N) n) =
      MulDistribMulAction.AbelianizedCoinvariants.mk Q n := by rfl

variable {Q N} in
/-- Evaluating `(coinvariantsToMulAutMulEquiv Q N).symm` on
`MulDistribMulAction.AbelianizedCoinvariants.mk Q n` gives `coinvariantsMk _ n`. -/
@[simp, grind =]
theorem coinvariantsToMulAutMulEquiv_symm_mk (n : N) :
    (coinvariantsToMulAutMulEquiv Q N).symm
        (MulDistribMulAction.AbelianizedCoinvariants.mk Q n) =
      coinvariantsMk (MulDistribMulAction.toMulAut Q N) n := by rfl

end BridgeToMulDistribMulAction

/-! ### 3. Abelianization decomposition of semidirect products -/

section AbelianizationDecomposition

variable {N Q : Type*} [Group N] [Group Q]

/-- Canonical surjective homomorphism `N ⋊[φ] Q →* Coinvariants φ × Group.Abelianization Q`
sending `x` to `(coinvariantsMk φ x.left, Group.Abelianization.of x.right)`. -/
def toCoinvariantsProdAbelianization (φ : Q →* MulAut N) :
    N ⋊[φ] Q →* Coinvariants φ × Group.Abelianization Q where
  toFun x := (coinvariantsMk φ x.left, Group.Abelianization.of x.right)
  map_one' := by simp
  map_mul' x y := by simp

/-- Definitional expansion of `PaperLib.SemidirectProduct.toCoinvariantsProdAbelianization`. -/
theorem toCoinvariantsProdAbelianization_def (φ : Q →* MulAut N) (x : N ⋊[φ] Q) :
    toCoinvariantsProdAbelianization φ x =
      (coinvariantsMk φ x.left, Group.Abelianization.of x.right) := by rfl

/-- Evaluating `toCoinvariantsProdAbelianization φ` on `inl n` gives `(coinvariantsMk φ n, 1)`. -/
@[simp, grind =]
theorem toCoinvariantsProdAbelianization_inl (φ : Q →* MulAut N) (n : N) :
    toCoinvariantsProdAbelianization φ (inl n) = (coinvariantsMk φ n, 1) := by
  simp [toCoinvariantsProdAbelianization_def]

/-- Evaluating `toCoinvariantsProdAbelianization φ` on `inr q` gives
`(1, Group.Abelianization.of q)`. -/
@[simp, grind =]
theorem toCoinvariantsProdAbelianization_inr (φ : Q →* MulAut N) (q : Q) :
    toCoinvariantsProdAbelianization φ (inr q) = (1, Group.Abelianization.of q) := by
  simp [toCoinvariantsProdAbelianization_def]

private lemma abelianization_of_inl_aut (φ : Q →* MulAut N) (q : Q) (n : N) :
    Group.Abelianization.of (inl (φ q n) : N ⋊[φ] Q) = Group.Abelianization.of (inl n) := by
  rw [inl_aut, map_mul, map_mul, map_inv]
  exact mul_inv_cancel_comm (Group.Abelianization.of (inr q)) (Group.Abelianization.of (inl n))

/-- Canonical isomorphism `(N ⋊[φ] Q)^ab ≃* Coinvariants φ × Q^ab` decomposing the abelianization
of a semidirect product as the product of the `Q`-coinvariant abelianization of `N` and the
abelianization of `Q`. -/
def abelianizationMulEquiv (φ : Q →* MulAut N) :
    Group.Abelianization (N ⋊[φ] Q) ≃* Coinvariants φ × Group.Abelianization Q :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift (toCoinvariantsProdAbelianization φ))
    ((coinvariantsDesc φ ((Group.Abelianization.of (G := N ⋊[φ] Q)).comp inl)
        (abelianization_of_inl_aut φ)).coprod
      (Group.Abelianization.map (inr : Q →* N ⋊[φ] Q)))
    (Group.Abelianization.hom_ext _ _ <| MonoidHom.ext fun x ↦ by
      change Group.Abelianization.of (inl x.left) * Group.Abelianization.of (inr x.right) =
        Group.Abelianization.of x
      rw [← map_mul, inl_left_mul_inr_right])
    (MonoidHom.ext fun ⟨u, v⟩ ↦ by
      obtain ⟨n, rfl⟩ := coinvariantsMk_surjective φ u
      induction v using QuotientGroup.induction_on with
      | H q =>
        change (Group.Abelianization.lift (toCoinvariantsProdAbelianization φ))
            (Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q)) =
          (coinvariantsMk φ n, Group.Abelianization.of q)
        simp)

/-- Definitional expansion of `PaperLib.SemidirectProduct.abelianizationMulEquiv`. -/
theorem abelianizationMulEquiv_def (φ : Q →* MulAut N) :
    (abelianizationMulEquiv φ).toMonoidHom =
      Group.Abelianization.lift (toCoinvariantsProdAbelianization φ) := by rfl

/-- Evaluating `abelianizationMulEquiv φ` on `Group.Abelianization.of x` gives
`(coinvariantsMk φ x.left, Group.Abelianization.of x.right)`. -/
@[grind =]
theorem abelianizationMulEquiv_of (φ : Q →* MulAut N) (x : N ⋊[φ] Q) :
    abelianizationMulEquiv φ (Group.Abelianization.of x) =
      (coinvariantsMk φ x.left, Group.Abelianization.of x.right) := by rfl

/-- Evaluating `abelianizationMulEquiv φ` on `Group.Abelianization.of (inl n)` gives
`(coinvariantsMk φ n, 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_inl (φ : Q →* MulAut N) (n : N) :
    abelianizationMulEquiv φ (Group.Abelianization.of (inl n)) = (coinvariantsMk φ n, 1) := by
  simp [abelianizationMulEquiv_of]

/-- Evaluating `abelianizationMulEquiv φ` on `Group.Abelianization.of (inr q)` gives
`(1, Group.Abelianization.of q)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of_inr (φ : Q →* MulAut N) (q : Q) :
    abelianizationMulEquiv φ (Group.Abelianization.of (inr q)) =
      (1, Group.Abelianization.of q) := by
  simp [abelianizationMulEquiv_of]

/-- Evaluating `abelianizationMulEquiv φ` on `Group.Abelianization.of (inl n * inr q)` gives
`(coinvariantsMk φ n, Group.Abelianization.of q)`. -/
@[grind =]
theorem abelianizationMulEquiv_of_inl_mul_inr (φ : Q →* MulAut N) (n : N) (q : Q) :
    abelianizationMulEquiv φ (Group.Abelianization.of (inl n * inr q)) =
      (coinvariantsMk φ n, Group.Abelianization.of q) := by simp

/-- Evaluating `(abelianizationMulEquiv φ).symm` on
`(coinvariantsMk φ n, Group.Abelianization.of q)` gives
`Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_mk_of (φ : Q →* MulAut N) (n : N) (q : Q) :
    (abelianizationMulEquiv φ).symm (coinvariantsMk φ n, Group.Abelianization.of q) =
      Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q) := by rfl

/-- Evaluating `(abelianizationMulEquiv φ).symm` on `(coinvariantsMk φ n, 1)` gives
`Group.Abelianization.of (inl n)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_mk_one (φ : Q →* MulAut N) (n : N) :
    (abelianizationMulEquiv φ).symm (coinvariantsMk φ n, 1) = Group.Abelianization.of (inl n) := by
  rw [← map_one (Group.Abelianization.of (G := Q)), abelianizationMulEquiv_symm_mk_of, map_one,
    map_one, mul_one]

/-- Evaluating `(abelianizationMulEquiv φ).symm` on `(1, Group.Abelianization.of q)` gives
`Group.Abelianization.of (inr q)`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_symm_one_of (φ : Q →* MulAut N) (q : Q) :
    (abelianizationMulEquiv φ).symm (1, Group.Abelianization.of q) =
      Group.Abelianization.of (inr q) := by
  rw [← map_one (coinvariantsMk φ), abelianizationMulEquiv_symm_mk_of, map_one, map_one, one_mul]

/-- Induced homomorphism `Q →* MulAut (Group.Abelianization N)` carrying an automorphism action
`φ : Q →* MulAut N` to `Group.Abelianization N` via `MulEquiv.abelianizationCongr`. -/
@[expose]
def abelianizationAct (φ : Q →* MulAut N) : Q →* MulAut (Group.Abelianization N) where
  toFun q := (φ q).abelianizationCongr
  map_one' := by rw [map_one]; exact Group.abelianizationCongr_refl
  map_mul' q₁ q₂ := by rw [map_mul]; exact (Group.abelianizationCongr_trans (φ q₂) (φ q₁)).symm

/-- Definitional expansion of `PaperLib.SemidirectProduct.abelianizationAct`. -/
theorem abelianizationAct_def (φ : Q →* MulAut N) (q : Q) :
    abelianizationAct φ q = (φ q).abelianizationCongr := by rfl

/-- Evaluating `PaperLib.SemidirectProduct.abelianizationAct φ q` on `Group.Abelianization.of n`
gives `Group.Abelianization.of (φ q n)`. -/
@[simp, grind =]
theorem abelianizationAct_apply_of (φ : Q →* MulAut N) (q : Q) (n : N) :
    abelianizationAct φ q (Group.Abelianization.of n) = Group.Abelianization.of (φ q n) := by rfl

/-- Canonical isomorphism `(N^ab)_Q ≃* N^ab_Q` for an automorphism action `φ : Q →* MulAut N`,
identifying `Coinvariants (abelianizationAct φ)` with `Coinvariants φ`. -/
def coinvariantsAbelianizationMulEquiv (φ : Q →* MulAut N) :
    Coinvariants (abelianizationAct φ) ≃* Coinvariants φ :=
  MonoidHom.toMulEquiv
    (coinvariantsDesc (abelianizationAct φ)
      (Group.Abelianization.lift (coinvariantsMk φ)) fun q x ↦ by
      induction x using QuotientGroup.induction_on with
      | H n =>
        change Group.Abelianization.lift (coinvariantsMk φ)
            (abelianizationAct φ q (Group.Abelianization.of n)) =
          Group.Abelianization.lift (coinvariantsMk φ) (Group.Abelianization.of n)
        simp)
    (coinvariantsDesc φ ((coinvariantsMk (abelianizationAct φ)).comp Group.Abelianization.of)
      fun q n ↦ by
        simpa using coinvariantsMk_aut (abelianizationAct φ) q (Group.Abelianization.of n))
    (coinvariants_hom_ext <| Group.Abelianization.hom_ext _ _ (by rfl))
    (coinvariants_hom_ext (by rfl))

/-- Definitional expansion of `PaperLib.SemidirectProduct.coinvariantsAbelianizationMulEquiv`. -/
theorem coinvariantsAbelianizationMulEquiv_def (φ : Q →* MulAut N) :
    (coinvariantsAbelianizationMulEquiv φ).toMonoidHom.comp
        ((coinvariantsMk (abelianizationAct φ)).comp Group.Abelianization.of) =
      coinvariantsMk φ := by rfl

/-- Evaluating `coinvariantsAbelianizationMulEquiv φ` on
`coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n)` gives `coinvariantsMk φ n`. -/
@[simp, grind =]
theorem coinvariantsAbelianizationMulEquiv_mk_of (φ : Q →* MulAut N) (n : N) :
    coinvariantsAbelianizationMulEquiv φ
        (coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n)) =
      coinvariantsMk φ n := by rfl

/-- Evaluating `(coinvariantsAbelianizationMulEquiv φ).symm` on `coinvariantsMk φ n` gives
`coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n)`. -/
@[simp, grind =]
theorem coinvariantsAbelianizationMulEquiv_symm_mk (φ : Q →* MulAut N) (n : N) :
    (coinvariantsAbelianizationMulEquiv φ).symm (coinvariantsMk φ n) =
      coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n) := by rfl

/-- Canonical isomorphism `(N ⋊[φ] Q)^ab ≃* Coinvariants (abelianizationAct φ) × Q^ab` identifying
the abelianization of a semidirect product with `(N^ab)_Q × Q^ab`. -/
def abelianizationMulEquivAbelianizationCoinvariants (φ : Q →* MulAut N) :
    Group.Abelianization (N ⋊[φ] Q) ≃*
      Coinvariants (abelianizationAct φ) × Group.Abelianization Q :=
  (abelianizationMulEquiv φ).trans
    ((coinvariantsAbelianizationMulEquiv φ).symm.prodCongr
      (MulEquiv.refl (Group.Abelianization Q)))

/-- Definitional expansion of
`PaperLib.SemidirectProduct.abelianizationMulEquivAbelianizationCoinvariants`. -/
theorem abelianizationMulEquivAbelianizationCoinvariants_def (φ : Q →* MulAut N) :
    abelianizationMulEquivAbelianizationCoinvariants φ =
      (abelianizationMulEquiv φ).trans ((coinvariantsAbelianizationMulEquiv φ).symm.prodCongr
        (MulEquiv.refl (Group.Abelianization Q))) := by rfl

/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariants φ` on
`Group.Abelianization.of (inl n)` gives
`(coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n), 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariants_of_inl (φ : Q →* MulAut N) (n : N) :
    abelianizationMulEquivAbelianizationCoinvariants φ (Group.Abelianization.of (inl n)) =
      (coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n), 1) := by
  rw [abelianizationMulEquivAbelianizationCoinvariants_def, MulEquiv.trans_apply,
    abelianizationMulEquiv_of_inl]; rfl

/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariants φ` on
`Group.Abelianization.of (inr q)` gives `(1, Group.Abelianization.of q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariants_of_inr (φ : Q →* MulAut N) (q : Q) :
    abelianizationMulEquivAbelianizationCoinvariants φ (Group.Abelianization.of (inr q)) =
      (1, Group.Abelianization.of q) := by
  rw [abelianizationMulEquivAbelianizationCoinvariants_def, MulEquiv.trans_apply,
    abelianizationMulEquiv_of_inr]
  change ((coinvariantsAbelianizationMulEquiv φ).symm 1, Group.Abelianization.of q) =
    (1, Group.Abelianization.of q)
  rw [map_one]

/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariants φ` on
`Group.Abelianization.of (inl n * inr q)`. -/
@[grind =]
theorem abelianizationMulEquivAbelianizationCoinvariants_of_inl_mul_inr (φ : Q →* MulAut N)
    (n : N) (q : Q) :
    abelianizationMulEquivAbelianizationCoinvariants φ (Group.Abelianization.of (inl n * inr q)) =
      (coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n),
        Group.Abelianization.of q) := by simp

/-- Evaluating `(abelianizationMulEquivAbelianizationCoinvariants φ).symm` on a pair of classes
gives `Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariants_symm_mk_of (φ : Q →* MulAut N)
    (n : N) (q : Q) :
    (abelianizationMulEquivAbelianizationCoinvariants φ).symm
        (coinvariantsMk (abelianizationAct φ) (Group.Abelianization.of n),
          Group.Abelianization.of q) =
      Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q) := by rfl

end AbelianizationDecomposition

/-! ### 4. Commutator subgroup and perfectness criteria -/

section CommutatorAndPerfect

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N}

/-- An element `x : N ⋊[φ] Q` belongs to `commutator (N ⋊[φ] Q)` if and only if
`x.left ∈ coinvariantKer φ` and `x.right ∈ commutator Q`. -/
theorem mem_commutator_iff {x : N ⋊[φ] Q} :
    x ∈ commutator (N ⋊[φ] Q) ↔ x.left ∈ coinvariantKer φ ∧ x.right ∈ commutator Q := by
  rw [← Group.Abelianization.of_eq_one_iff, ← (abelianizationMulEquiv φ).map_eq_one_iff,
    abelianizationMulEquiv_of, Prod.mk_eq_one, coinvariantsMk_eq_one_iff,
    Group.Abelianization.of_eq_one_iff]

/-- Normal-form commutator membership criterion in `N ⋊[φ] Q`: `inl n * inr q` lies in
`commutator (N ⋊[φ] Q)` if and only if `n ∈ coinvariantKer φ` and `q ∈ commutator Q`. -/
theorem inl_mul_inr_mem_commutator_iff {n : N} {q : Q} :
    (inl n * inr q : N ⋊[φ] Q) ∈ commutator (N ⋊[φ] Q) ↔
      n ∈ coinvariantKer φ ∧ q ∈ commutator Q := by
  rw [mem_commutator_iff]; simp

/-- An element `inl n` belongs to `commutator (N ⋊[φ] Q)` if and only if
`n ∈ coinvariantKer φ`. -/
@[simp]
theorem inl_mem_commutator_iff {n : N} :
    (inl n : N ⋊[φ] Q) ∈ commutator (N ⋊[φ] Q) ↔ n ∈ coinvariantKer φ := by
  rw [mem_commutator_iff]; simp

/-- An element `inr q` belongs to `commutator (N ⋊[φ] Q)` if and only if `q ∈ commutator Q`. -/
@[simp]
theorem inr_mem_commutator_iff {q : Q} :
    (inr q : N ⋊[φ] Q) ∈ commutator (N ⋊[φ] Q) ↔ q ∈ commutator Q := by
  rw [mem_commutator_iff]; simp

/-- A semidirect product `N ⋊[φ] Q` is perfect if and only if `Q` is perfect and
`coinvariantKer φ = ⊤`. -/
theorem isPerfect_iff :
    Group.IsPerfect (N ⋊[φ] Q) ↔ Group.IsPerfect Q ∧ coinvariantKer φ = ⊤ := by
  rw [Group.isPerfect_def, Group.isPerfect_def, eq_top_iff, eq_top_iff, eq_top_iff]
  refine ⟨fun h ↦ ⟨fun q _ ↦ inr_mem_commutator_iff.mp (h (Subgroup.mem_top (inr q))),
      fun n _ ↦ inl_mem_commutator_iff.mp (h (Subgroup.mem_top (inl n)))⟩,
    fun ⟨hQ, hN⟩ x _ ↦ mem_commutator_iff.mpr
      ⟨hN (Subgroup.mem_top x.left), hQ (Subgroup.mem_top x.right)⟩⟩

end CommutatorAndPerfect

/-! ### 5. Action specialization -/

section ActionSpecialization

variable (Q N : Type*) [Group Q] [Group N] [MulDistribMulAction Q N]

/-- Specialization of `PaperLib.SemidirectProduct.abelianizationMulEquiv` to a
`MulDistribMulAction Q N` via `MulDistribMulAction.toMulAut Q N`. -/
def abelianizationMulEquivOfAction :
    Group.Abelianization (N ⋊[MulDistribMulAction.toMulAut Q N] Q) ≃*
      MulDistribMulAction.AbelianizedCoinvariants Q N × Group.Abelianization Q :=
  (abelianizationMulEquiv (MulDistribMulAction.toMulAut Q N)).trans
    ((coinvariantsToMulAutMulEquiv Q N).prodCongr (MulEquiv.refl (Group.Abelianization Q)))

/-- Definitional expansion of `PaperLib.SemidirectProduct.abelianizationMulEquivOfAction`. -/
theorem abelianizationMulEquivOfAction_def :
    abelianizationMulEquivOfAction Q N =
      (abelianizationMulEquiv (MulDistribMulAction.toMulAut Q N)).trans
        ((coinvariantsToMulAutMulEquiv Q N).prodCongr (MulEquiv.refl (Group.Abelianization Q))) :=
  by rfl

variable {Q N} in
/-- Evaluating `abelianizationMulEquivOfAction Q N` on `Group.Abelianization.of x` gives
`(MulDistribMulAction.AbelianizedCoinvariants.mk Q x.left, Group.Abelianization.of x.right)`. -/
@[grind =]
theorem abelianizationMulEquivOfAction_of
    (x : N ⋊[MulDistribMulAction.toMulAut Q N] Q) :
    abelianizationMulEquivOfAction Q N (Group.Abelianization.of x) =
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q x.left,
        Group.Abelianization.of x.right) := by rfl

variable {Q N} in
/-- Evaluating `abelianizationMulEquivOfAction Q N` on `Group.Abelianization.of (inl n)` gives
`(MulDistribMulAction.AbelianizedCoinvariants.mk Q n, 1)`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfAction_of_inl (n : N) :
    abelianizationMulEquivOfAction Q N (Group.Abelianization.of (inl n)) =
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q n, 1) := by
  rw [abelianizationMulEquivOfAction_def, MulEquiv.trans_apply, abelianizationMulEquiv_of_inl]; rfl

variable {Q N} in
/-- Evaluating `abelianizationMulEquivOfAction Q N` on `Group.Abelianization.of (inr q)` gives
`(1, Group.Abelianization.of q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfAction_of_inr (q : Q) :
    abelianizationMulEquivOfAction Q N (Group.Abelianization.of (inr q)) =
      (1, Group.Abelianization.of q) := by
  rw [abelianizationMulEquivOfAction_def, MulEquiv.trans_apply, abelianizationMulEquiv_of_inr]; rfl

variable {Q N} in
/-- Evaluating `abelianizationMulEquivOfAction Q N` on
`Group.Abelianization.of (inl n * inr q)`. -/
@[grind =]
theorem abelianizationMulEquivOfAction_of_inl_mul_inr (n : N) (q : Q) :
    abelianizationMulEquivOfAction Q N (Group.Abelianization.of (inl n * inr q)) =
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q n, Group.Abelianization.of q) := by simp

variable {Q N} in
/-- Evaluating `(abelianizationMulEquivOfAction Q N).symm` on a pair of classes gives
`Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivOfAction_symm_mk_of (n : N) (q : Q) :
    (abelianizationMulEquivOfAction Q N).symm
        (MulDistribMulAction.AbelianizedCoinvariants.mk Q n, Group.Abelianization.of q) =
      Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q) := by rfl

/-- Action-typeclass form `(N ⋊ Q)^ab ≃* (N^ab)_Q × Q^ab` for `[MulDistribMulAction Q N]`. -/
def abelianizationMulEquivAbelianizationCoinvariantsOfAction :
    Group.Abelianization (N ⋊[MulDistribMulAction.toMulAut Q N] Q) ≃*
      MulDistribMulAction.AbelianizedCoinvariants Q (Group.Abelianization N) ×
        Group.Abelianization Q :=
  (abelianizationMulEquivOfAction Q N).trans
    ((Abelianization.coinvariantsMulEquiv Q N).symm.prodCongr
      (MulEquiv.refl (Group.Abelianization Q)))

/-- Definitional expansion of
`PaperLib.SemidirectProduct.abelianizationMulEquivAbelianizationCoinvariantsOfAction`. -/
theorem abelianizationMulEquivAbelianizationCoinvariantsOfAction_def :
    abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N =
      (abelianizationMulEquivOfAction Q N).trans
        ((Abelianization.coinvariantsMulEquiv Q N).symm.prodCongr
          (MulEquiv.refl (Group.Abelianization Q))) := by rfl

variable {Q N} in
/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N` on
`Group.Abelianization.of (inl n)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariantsOfAction_of_inl (n : N) :
    abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N
        (Group.Abelianization.of (inl n)) =
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of n), 1) := by
  rw [abelianizationMulEquivAbelianizationCoinvariantsOfAction_def, MulEquiv.trans_apply,
    abelianizationMulEquivOfAction_of_inl]
  change ((Abelianization.coinvariantsMulEquiv Q N).symm
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q n), 1) = _
  rw [Abelianization.coinvariantsMulEquiv_symm_mk]

variable {Q N} in
/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N` on
`Group.Abelianization.of (inr q)` gives `(1, Group.Abelianization.of q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariantsOfAction_of_inr (q : Q) :
    abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N
        (Group.Abelianization.of (inr q)) =
      (1, Group.Abelianization.of q) := by
  rw [abelianizationMulEquivAbelianizationCoinvariantsOfAction_def, MulEquiv.trans_apply,
    abelianizationMulEquivOfAction_of_inr]
  change ((Abelianization.coinvariantsMulEquiv Q N).symm 1, Group.Abelianization.of q) =
    (1, Group.Abelianization.of q)
  rw [map_one]

variable {Q N} in
/-- Evaluating `abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N` on
`Group.Abelianization.of (inl n * inr q)`. -/
@[grind =]
theorem abelianizationMulEquivAbelianizationCoinvariantsOfAction_of_inl_mul_inr (n : N) (q : Q) :
    abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N
        (Group.Abelianization.of (inl n * inr q)) =
      (MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of n),
        Group.Abelianization.of q) := by simp

variable {Q N} in
/-- Evaluating `(abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N).symm` on a pair of
classes gives `Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q)`. -/
@[simp, grind =]
theorem abelianizationMulEquivAbelianizationCoinvariantsOfAction_symm_mk_of (n : N) (q : Q) :
    (abelianizationMulEquivAbelianizationCoinvariantsOfAction Q N).symm
        (MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of n),
          Group.Abelianization.of q) =
      Group.Abelianization.of (inl n) * Group.Abelianization.of (inr q) := by
  rw [abelianizationMulEquivAbelianizationCoinvariantsOfAction_def, MulEquiv.symm_trans_apply]
  change (abelianizationMulEquivOfAction Q N).symm
      (Abelianization.coinvariantsMulEquiv Q N
        (MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of n)),
        Group.Abelianization.of q) = _
  rw [Abelianization.coinvariantsMulEquiv_mk_of, abelianizationMulEquivOfAction_symm_mk_of]

/-- Action-typeclass form of `PaperLib.SemidirectProduct.isPerfect_iff`. -/
theorem isPerfect_toMulAut_iff :
    Group.IsPerfect (N ⋊[MulDistribMulAction.toMulAut Q N] Q) ↔
      Group.IsPerfect Q ∧ MulDistribMulAction.coinvariantKer Q N = ⊤ :=
  isPerfect_iff

end ActionSpecialization

/-! ### 6. Infinite dihedral semidirect product -/

section InfiniteDihedral

/-- The nontrivial inversion action of `Multiplicative (ZMod 2)` on `Multiplicative ℤ` realizing
the infinite dihedral group `Multiplicative ℤ ⋊ Multiplicative (ZMod 2)`. -/
@[expose]
def zmodTwoInvAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ) where
  toFun x := if x.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)
  map_one' := rfl
  map_mul' x y := by
    rcases x.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simp
    · simp
    · simp
    · change (if (0 : ZMod 2) = 0 then 1 else MulEquiv.inv (Multiplicative ℤ)) =
        MulEquiv.inv (Multiplicative ℤ) * MulEquiv.inv (Multiplicative ℤ)
      ext z; simp

/-- Definitional expansion of `PaperLib.SemidirectProduct.zmodTwoInvAction`. -/
theorem zmodTwoInvAction_def (x : Multiplicative (ZMod 2)) :
    zmodTwoInvAction x = if x.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative ℤ) := by rfl

/-- `PaperLib.SemidirectProduct.zmodTwoInvAction` sends `Multiplicative.ofAdd 0` to `1`. -/
@[grind =]
theorem zmodTwoInvAction_ofAdd_zero : zmodTwoInvAction (Multiplicative.ofAdd 0) = 1 := by rfl

/-- `PaperLib.SemidirectProduct.zmodTwoInvAction` sends `Multiplicative.ofAdd 1` to inversion. -/
@[simp, grind =]
theorem zmodTwoInvAction_ofAdd_one :
    zmodTwoInvAction (Multiplicative.ofAdd 1) = MulEquiv.inv (Multiplicative ℤ) := by rfl

/-- The action of `Multiplicative.ofAdd 1` under `PaperLib.SemidirectProduct.zmodTwoInvAction`
sends `z` to `z⁻¹`. -/
@[grind =]
theorem zmodTwoInvAction_ofAdd_one_apply (z : Multiplicative ℤ) :
    zmodTwoInvAction (Multiplicative.ofAdd 1) z = z⁻¹ := by rfl

private lemma coinvariantsMk_zmodTwoInvAction_ofAdd_two :
    coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (2 : ℤ)) = 1 := by
  have hmem :
      zmodTwoInvAction (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-1 : ℤ)) *
        (Multiplicative.ofAdd (-1 : ℤ))⁻¹ ∈ coinvariantKer zmodTwoInvAction :=
    mul_inv_mem_coinvariantKer zmodTwoInvAction (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd (-1 : ℤ))
  have heq :
      zmodTwoInvAction (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-1 : ℤ)) *
        (Multiplicative.ofAdd (-1 : ℤ))⁻¹ = Multiplicative.ofAdd (2 : ℤ) := by
    rw [zmodTwoInvAction_ofAdd_one_apply, ← ofAdd_neg, neg_neg, ← ofAdd_add]
    norm_num
  exact coinvariantsMk_eq_one_iff.mpr (heq ▸ hmem)

private def zmodTwoToCoinvariantsHom :
    Multiplicative (ZMod 2) →* Coinvariants zmodTwoInvAction where
  toFun u :=
    if u.toAdd = 0 then 1 else coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (1 : ℤ))
  map_one' := rfl
  map_mul' x y := by
    rcases x.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simp
    · simp
    · simp
    · change (1 : Coinvariants zmodTwoInvAction) =
        coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (1 : ℤ)) *
          coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (1 : ℤ))
      simpa [← map_mul, ← ofAdd_add, one_add_one_eq_two] using
        coinvariantsMk_zmodTwoInvAction_ofAdd_two.symm

/-- Canonical isomorphism `Coinvariants zmodTwoInvAction ≃* Multiplicative (ZMod 2)` identifying
the coinvariant group of the inversion action of `ZMod 2` on `ℤ` with `ZMod 2`. -/
def coinvariantsZmodTwoInvActionMulEquiv :
    Coinvariants zmodTwoInvAction ≃* Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv
    (coinvariantsDesc zmodTwoInvAction (Int.castAddHom (ZMod 2)).toMultiplicative fun q z ↦ by
      rcases q.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simp
      · rw [zmodTwoInvAction_ofAdd_one_apply, map_inv]
        rcases ((Int.castAddHom (ZMod 2)).toMultiplicative z).eq_one_or_eq_ofAdd_one with
          hu | hu <;> rw [hu] <;> rfl)
    zmodTwoToCoinvariantsHom
    (coinvariants_hom_ext <| MonoidHom.ext fun z ↦ by
      let k : ℤ := z.toAdd
      have hz : z = Multiplicative.ofAdd k := (ofAdd_toAdd z).symm
      rw [hz]
      have hdecomp : k = 2 * (k / 2) + k % 2 := by omega
      have hmk : coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd k) =
          coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (k % 2)) := by
        conv_lhs => rw [hdecomp, ofAdd_add, map_mul]
        have hpow :
            Multiplicative.ofAdd (2 * (k / 2)) = (Multiplicative.ofAdd (2 : ℤ)) ^ (k / 2) := by
          rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]
        rw [hpow, map_zpow, coinvariantsMk_zmodTwoInvAction_ofAdd_two, one_zpow, one_mul]
      have htwo : (2 : ZMod 2) = 0 := rfl
      have hcast : (k : ZMod 2) = ((k % 2 : ℤ) : ZMod 2) := by
        rw [hdecomp]; push_cast; simp [htwo]
      rcases Int.emod_two_eq_zero_or_one k with hmod | hmod <;>
        · change zmodTwoToCoinvariantsHom (Multiplicative.ofAdd (k : ZMod 2)) =
            coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd k)
          rw [hcast, hmk, hmod]
          rfl)
    (MonoidHom.ext fun u ↦ by
      rcases u.eq_one_or_eq_ofAdd_one with rfl | rfl <;> rfl)

/-- Definitional formula for `coinvariantsZmodTwoInvActionMulEquiv` on classes. -/
theorem coinvariantsZmodTwoInvActionMulEquiv_def :
    coinvariantsZmodTwoInvActionMulEquiv.toMonoidHom.comp (coinvariantsMk zmodTwoInvAction) =
      (Int.castAddHom (ZMod 2)).toMultiplicative := by rfl

/-- Evaluating `coinvariantsZmodTwoInvActionMulEquiv` on the class of `Multiplicative.ofAdd k`
reduces `k` modulo `2`. -/
@[simp, grind =]
theorem coinvariantsZmodTwoInvActionMulEquiv_mk_ofAdd (k : ℤ) :
    coinvariantsZmodTwoInvActionMulEquiv
        (coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd k)) =
      Multiplicative.ofAdd (k : ZMod 2) := by rfl

/-- Evaluating `coinvariantsZmodTwoInvActionMulEquiv.symm` on `Multiplicative.ofAdd 1` gives
the class of `Multiplicative.ofAdd (1 : ℤ)`. -/
@[simp, grind =]
theorem coinvariantsZmodTwoInvActionMulEquiv_symm_ofAdd_one :
    coinvariantsZmodTwoInvActionMulEquiv.symm (Multiplicative.ofAdd 1) =
      coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (1 : ℤ)) := by rfl

/-- The coinvariant group `Coinvariants zmodTwoInvAction` of the inversion action of `ZMod 2` on
`ℤ` has cardinality `2`. -/
theorem natCard_coinvariants_zmodTwoInvAction :
    Nat.card (Coinvariants zmodTwoInvAction) = 2 := by
  rw [Nat.card_congr coinvariantsZmodTwoInvActionMulEquiv.toEquiv]; simp

/-- Canonical isomorphism identifying the abelianization of the infinite dihedral semidirect
product `Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2)` with the Klein four-group
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def abelianizationZmodTwoInvActionMulEquiv :
    Group.Abelianization (Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (abelianizationMulEquiv zmodTwoInvAction).trans
    (coinvariantsZmodTwoInvActionMulEquiv.prodCongr Group.Abelianization.equivOfComm.symm)

/-- Definitional expansion of
`PaperLib.SemidirectProduct.abelianizationZmodTwoInvActionMulEquiv`. -/
theorem abelianizationZmodTwoInvActionMulEquiv_def :
    abelianizationZmodTwoInvActionMulEquiv =
      (abelianizationMulEquiv zmodTwoInvAction).trans
        (coinvariantsZmodTwoInvActionMulEquiv.prodCongr Group.Abelianization.equivOfComm.symm) := by
  rfl

/-- Evaluating `abelianizationZmodTwoInvActionMulEquiv` on
`Group.Abelianization.of (inl (Multiplicative.ofAdd k))` gives `(ofAdd (k : ZMod 2), 1)`. -/
@[simp, grind =]
theorem abelianizationZmodTwoInvActionMulEquiv_of_inl (k : ℤ) :
    abelianizationZmodTwoInvActionMulEquiv
        (Group.Abelianization.of (inl (Multiplicative.ofAdd k))) =
      (Multiplicative.ofAdd (k : ZMod 2), 1) := by
  rw [abelianizationZmodTwoInvActionMulEquiv_def, MulEquiv.trans_apply,
    abelianizationMulEquiv_of_inl]
  change (coinvariantsZmodTwoInvActionMulEquiv
      (coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd k)),
    Group.Abelianization.equivOfComm.symm 1) = _
  rw [coinvariantsZmodTwoInvActionMulEquiv_mk_ofAdd, map_one]

/-- Evaluating `abelianizationZmodTwoInvActionMulEquiv` on
`Group.Abelianization.of (inr (Multiplicative.ofAdd u))` gives `(1, ofAdd u)`. -/
@[simp, grind =]
theorem abelianizationZmodTwoInvActionMulEquiv_of_inr (u : ZMod 2) :
    abelianizationZmodTwoInvActionMulEquiv
        (Group.Abelianization.of (inr (Multiplicative.ofAdd u))) =
      (1, Multiplicative.ofAdd u) := by
  rw [abelianizationZmodTwoInvActionMulEquiv_def, MulEquiv.trans_apply,
    abelianizationMulEquiv_of_inr]
  change (coinvariantsZmodTwoInvActionMulEquiv 1,
    Group.Abelianization.equivOfComm.symm (Group.Abelianization.of (Multiplicative.ofAdd u))) = _
  rw [map_one, Group.Abelianization.equivOfComm_symm_apply, Group.Abelianization.lift_apply_of,
    MonoidHom.id_apply]

/-- Evaluating `abelianizationZmodTwoInvActionMulEquiv` on
`Group.Abelianization.of (inl (Multiplicative.ofAdd k) * inr (Multiplicative.ofAdd u))`. -/
@[grind =]
theorem abelianizationZmodTwoInvActionMulEquiv_of_inl_mul_inr (k : ℤ) (u : ZMod 2) :
    abelianizationZmodTwoInvActionMulEquiv
        (Group.Abelianization.of
          (inl (Multiplicative.ofAdd k) * inr (Multiplicative.ofAdd u))) =
      (Multiplicative.ofAdd (k : ZMod 2), Multiplicative.ofAdd u) := by
  simp

/-- Evaluating `abelianizationZmodTwoInvActionMulEquiv.symm` on `(ofAdd a, ofAdd b)`. -/
@[simp, grind =]
theorem abelianizationZmodTwoInvActionMulEquiv_symm_ofAdd (a b : ZMod 2) :
    abelianizationZmodTwoInvActionMulEquiv.symm
        (Multiplicative.ofAdd a, Multiplicative.ofAdd b) =
      Group.Abelianization.of
        (inl (Multiplicative.ofAdd (a.val : ℤ)) * inr (Multiplicative.ofAdd b)) := by
  have ha :
      coinvariantsZmodTwoInvActionMulEquiv.symm (Multiplicative.ofAdd a) =
        coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (a.val : ℤ)) := by
    rcases (Multiplicative.ofAdd a).eq_one_or_eq_ofAdd_one with h | h
    · have ha0 : a = 0 := Multiplicative.ofAdd.injective h
      subst ha0; simp
    · have ha1 : a = 1 := Multiplicative.ofAdd.injective h
      subst ha1; simp [ZMod.val_one]
  rw [abelianizationZmodTwoInvActionMulEquiv_def, MulEquiv.symm_trans_apply]
  change (abelianizationMulEquiv zmodTwoInvAction).symm
      (coinvariantsZmodTwoInvActionMulEquiv.symm (Multiplicative.ofAdd a),
        Group.Abelianization.equivOfComm (Multiplicative.ofAdd b)) = _
  rw [ha, Group.Abelianization.equivOfComm_apply, abelianizationMulEquiv_symm_mk_of, ← map_mul]

/-- The abelianization of the infinite dihedral semidirect product
`Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2)` has cardinality `4`. -/
theorem natCard_abelianization_semidirectProduct_zmodTwoInvAction :
    Nat.card (Group.Abelianization (Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2))) =
      4 := by
  rw [Nat.card_congr abelianizationZmodTwoInvActionMulEquiv.toEquiv]; simp

/-- In contrast to the semidirect product `Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative
(ZMod 2)`, the direct product `Multiplicative ℤ × Multiplicative (ZMod 2)` has infinite
abelianization. -/
theorem infinite_abelianization_prod_multiplicative_int_zmod_two :
    Infinite (Group.Abelianization (Multiplicative ℤ × Multiplicative (ZMod 2))) :=
  Infinite.of_injective _
    (Group.Abelianization.equivOfComm (H := Multiplicative ℤ × Multiplicative (ZMod 2))).injective

/-- The displacement subgroup `PaperLib.SemidirectProduct.displacementSubgroup zmodTwoInvAction`
is nontrivial. -/
theorem displacementSubgroup_zmodTwoInvAction_ne_bot :
    displacementSubgroup zmodTwoInvAction ≠ ⊥ := by
  intro hbot
  have hmem : Multiplicative.ofAdd (2 : ℤ) ∈ displacementSubgroup zmodTwoInvAction := by
    rw [← coinvariantKer_eq_displacementSubgroup, ← coinvariantsMk_eq_one_iff]
    exact coinvariantsMk_zmodTwoInvAction_ofAdd_two
  rw [hbot, Subgroup.mem_bot, ← ofAdd_zero] at hmem
  have h20 : (2 : ℤ) = 0 := Multiplicative.ofAdd.injective hmem
  omega

/-- The coinvariant commutator subgroup `PaperLib.SemidirectProduct.coinvariantKer zmodTwoInvAction`
is a proper subgroup of `Multiplicative ℤ`. -/
theorem coinvariantKer_zmodTwoInvAction_ne_top :
    coinvariantKer zmodTwoInvAction ≠ ⊤ := by
  intro htop
  have hm1 : coinvariantsMk zmodTwoInvAction (Multiplicative.ofAdd (1 : ℤ)) = 1 :=
    coinvariantsMk_eq_one_iff.mpr (htop ▸ Subgroup.mem_top _)
  have heval := congrArg coinvariantsZmodTwoInvActionMulEquiv hm1
  rw [coinvariantsZmodTwoInvActionMulEquiv_mk_ofAdd, map_one, ← ofAdd_zero] at heval
  exact one_ne_zero (Multiplicative.ofAdd.injective heval)

/-- The infinite dihedral semidirect product
`Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2)` is not perfect. -/
theorem not_isPerfect_semidirectProduct_zmodTwoInvAction :
    ¬ Group.IsPerfect (Multiplicative ℤ ⋊[zmodTwoInvAction] Multiplicative (ZMod 2)) := by
  rw [isPerfect_iff]
  rintro ⟨_, htop⟩
  exact coinvariantKer_zmodTwoInvAction_ne_top htop

end InfiniteDihedral

end PaperLib.SemidirectProduct
