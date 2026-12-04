/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Torsion
public import PaperLib.GroupTheory.WreathProduct.Basic
public import PaperLib.GroupTheory.Solvable.DerivedLength

import TauCeti.GroupTheory.Perm.WreathProduct.Regular
import TauCeti.GroupTheory.Solvable

/-!
# Derived Length and Torsion-Freeness of Wreath Products

This module develops the normal base-subgroup decomposition, derived-length bounds, exact
derived-length formulas, and torsion-freeness permanence for both Mathlib's regular wreath product
`D ≀ᵣ Q` (`RegularWreathProduct D Q`) and permutation wreath products
`TauCeti.PermutationWreathProduct D Q X`, and applies iterated regular wreath products to construct
finite and torsion-free solvable groups of every prescribed derived length `n : ℕ`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RegularWreathProduct.baseSubgroup`,
  `PaperLib.RegularWreathProduct.baseMulEquiv`,
  `PaperLib.RegularWreathProduct.quotientBaseMulEquiv`: the normal base subgroup `ker(rightHom)`
  of `D ≀ᵣ Q` and its canonical identifications with `Q → D` and
  `(D ≀ᵣ Q) ⧸ baseSubgroup D Q ≃* Q`.
* `PaperLib.RegularWreathProduct.single`: single-coordinate base embeddings `D →* D ≀ᵣ Q`.
* `PaperLib.PermutationWreathProduct.quotientBaseMulEquiv`: canonical quotient isomorphism
  `TauCeti.PermutationWreathProduct D Q X ⧸ baseSubgroup ≃* Q`.

## Main results

* `PaperLib.RegularWreathProduct.isSolvable`,
  `PaperLib.RegularWreathProduct.derivedLength_le`,
  `PaperLib.RegularWreathProduct.derivedLength_add_one`,
  `PaperLib.RegularWreathProduct.isMulTorsionFree`: solvability, upper bound
  `derivedLength (D ≀ᵣ Q) ≤ derivedLength D + derivedLength Q`, exact formula
  `derivedLength (D ≀ᵣ Q) = derivedLength D + 1` for solvable `D` and nontrivial commutative `Q`,
  and torsion-freeness permanence.
* `PaperLib.PermutationWreathProduct.isSolvable`,
  `PaperLib.PermutationWreathProduct.derivedLength_le`,
  `PaperLib.PermutationWreathProduct.derivedLength_add_one`,
  `PaperLib.PermutationWreathProduct.isMulTorsionFree`: solvability, derived-length upper bound,
  regular-action exact derived length, and torsion-freeness for permutation wreath products.
* `PaperLib.Group.exists_finite_isSolvable_derivedLength_eq`,
  `PaperLib.Group.exists_torsionFree_isSolvable_derivedLength_eq`,
  `PaperLib.Group.exists_isSolvable_derivedLength_eq`: realization of every natural number `n : ℕ`
  as the derived length of a finite solvable group and of a torsion-free solvable group.
* `PaperLib.Group.sharpness_wreath_subsingleton_left`,
  `PaperLib.Group.sharpness_wreath_subsingleton_right`: subsingleton-factor examples showing
  that a subsingleton left factor collapses `D ≀ᵣ Q` to an abelian group of derived length `1`
  and that `[Nontrivial Q]` cannot be dropped from
  `PaperLib.RegularWreathProduct.derivedLength_add_one`.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  vol. 80, Springer, 1996, ISBN 978-1-4612-6443-9, `doi:10.1007/978-1-4419-8594-1`, Ch. 5.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in Mathematics,
  vol. 148, Springer, 1995, ISBN 978-1-4612-8686-8, `doi:10.1007/978-1-4612-4176-8`.
* P. M. Neumann, *On the structure of standard wreath products of groups*, Math. Z. **84** (1964),
  343–373, `doi:10.1007/bf01109904`.
* B. H. Neumann, H. Neumann, and P. M. Neumann, *Wreath products and varieties of groups*, Math.
  Z. **80** (1962), 44–62, `doi:10.1007/bf01162367`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics, vol. 211, Springer, 2002,
  ISBN 978-0-387-95385-4, `doi:10.1007/978-1-4613-0041-0`, Ch. I, §§2–4.
* P. M. Cohn, *Basic Algebra: Groups, Rings and Fields*, Springer, 2003, ISBN 1-85233-587-4,
  Zbl 1003.00001, Ch. 3.
* J. D. P. Meldrum, *Wreath Products of Groups and Semigroups*, Longman, 1995, Ch. 1–2.

## Tags

wreath product, derived length, solvable group, torsion-free group
-/

public section

open scoped commutatorElement

namespace PaperLib

section GeneralHelpers

private theorem derivedSeries_pi_eq_bot {ι G : Type*} [Group G] {n : ℕ}
    (hn : Subgroup.derivedSeries G n = ⊥) :
    Subgroup.derivedSeries (ι → G) n = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro f hf
  ext i
  have hi : f i ∈ (Subgroup.derivedSeries (ι → G) n).map
      (Pi.evalMonoidHom (fun _ : ι ↦ G) i) := ⟨f, hf, rfl⟩
  have hle := Subgroup.map_derivedSeries_le_derivedSeries
    (Pi.evalMonoidHom (fun _ : ι ↦ G) i) n hi
  rwa [hn, Subgroup.mem_bot] at hle

private theorem isSolvable_pi {ι G : Type*} [Group G] [Group.IsSolvable G] :
    Group.IsSolvable (ι → G) :=
  ⟨⟨Group.derivedLength G, derivedSeries_pi_eq_bot Group.derivedSeries_derivedLength_eq_bot⟩⟩

private theorem derivedLength_pi_le {ι G : Type*} [Group G] [Group.IsSolvable G] :
    Group.derivedLength (ι → G) ≤ Group.derivedLength G := by
  have : Group.IsSolvable (ι → G) := isSolvable_pi
  exact Group.derivedLength_le_iff.mpr
    (derivedSeries_pi_eq_bot Group.derivedSeries_derivedLength_eq_bot)

private theorem derivedLength_le_of_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Group.IsSolvable N] [Group.IsSolvable (G ⧸ N)] :
    Group.derivedLength G ≤ Group.derivedLength N + Group.derivedLength (G ⧸ N) := by
  have : Group.IsSolvable G := Group.isSolvable_of_subgroup_quotient N
  rw [Group.derivedLength_le_iff, Nat.add_comm]
  have hN : Subgroup.derivedSeries N (Group.derivedLength N) = ⊥ :=
    Group.derivedSeries_derivedLength_eq_bot
  have hQ : Subgroup.derivedSeries G (Group.derivedLength (G ⧸ N)) ≤ N :=
    (Subgroup.derivedSeries_quotient_eq_bot_iff N (Group.derivedLength (G ⧸ N))).mp
      Group.derivedSeries_derivedLength_eq_bot
  have hmap : (Subgroup.derivedSeries (Subgroup.derivedSeries G (Group.derivedLength (G ⧸ N)))
      (Group.derivedLength N)).map (Subgroup.inclusion hQ) = ⊥ := by
    rw [← le_bot_iff, ← hN]
    exact Subgroup.map_derivedSeries_le_derivedSeries (Subgroup.inclusion hQ) _
  have hsub : Subgroup.derivedSeries (Subgroup.derivedSeries G (Group.derivedLength (G ⧸ N)))
      (Group.derivedLength N) = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.inclusion_injective hQ)).mp hmap
  rw [← Subgroup.map_subtype_derivedSeries, hsub, Subgroup.map_bot]

private theorem isSolvable_of_base_quotient_equiv {G D Q X : Type*}
    [Group G] [Group D] [Group Q] (N : Subgroup G) [N.Normal]
    (eN : N ≃* (X → D)) (eQ : (G ⧸ N) ≃* Q)
    [Group.IsSolvable D] [Group.IsSolvable Q] : Group.IsSolvable G := by
  have : Group.IsSolvable (X → D) := isSolvable_pi
  have : Group.IsSolvable N := (MulEquiv.isSolvable_congr eN).mpr inferInstance
  have : Group.IsSolvable (G ⧸ N) := (MulEquiv.isSolvable_congr eQ).mpr inferInstance
  exact Group.isSolvable_of_subgroup_quotient N

private theorem derivedLength_le_of_base_quotient_equiv {G D Q X : Type*}
    [Group G] [Group D] [Group Q] (N : Subgroup G) [N.Normal]
    (eN : N ≃* (X → D)) (eQ : (G ⧸ N) ≃* Q)
    [Group.IsSolvable D] [Group.IsSolvable Q] :
    Group.derivedLength G ≤ Group.derivedLength D + Group.derivedLength Q := by
  have : Group.IsSolvable (X → D) := isSolvable_pi
  have : Group.IsSolvable N := (MulEquiv.isSolvable_congr eN).mpr inferInstance
  have : Group.IsSolvable (G ⧸ N) := (MulEquiv.isSolvable_congr eQ).mpr inferInstance
  calc Group.derivedLength G
      ≤ Group.derivedLength N + Group.derivedLength (G ⧸ N) :=
        derivedLength_le_of_normal N
    _ = Group.derivedLength (X → D) + Group.derivedLength Q := by
        rw [eN.derivedLength_eq, eQ.derivedLength_eq]
    _ ≤ Group.derivedLength D + Group.derivedLength Q :=
        Nat.add_le_add_right derivedLength_pi_le _

private theorem isMulTorsionFree_of_ker {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (N : Subgroup G) (hN : f.ker ≤ N) [IsMulTorsionFree Q] [IsMulTorsionFree N] :
    IsMulTorsionFree G := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hne hfin ↦ hne ?_
  obtain ⟨n, hn_pos, hn⟩ := hfin.exists_pow_eq_one
  have hfq : f g = 1 :=
    (pow_eq_one_iff_left hn_pos.ne').mp (by rw [← map_pow, hn, map_one])
  have hgn : (⟨g, hN hfq⟩ : N) ^ n = 1 := Subtype.ext hn
  exact congrArg Subtype.val ((pow_eq_one_iff_left hn_pos.ne').mp hgn)

private theorem isMulTorsionFree_of_base_ker {G D Q X : Type*}
    [Group G] [Group D] [Group Q] (f : G →* Q) (N : Subgroup G) (hN : f.ker ≤ N)
    (eN : N ≃* (X → D)) [IsMulTorsionFree D] [IsMulTorsionFree Q] :
    IsMulTorsionFree G := by
  have : IsMulTorsionFree (X → D) := Pi.instIsMulTorsionFree
  have : IsMulTorsionFree N := Function.Injective.isMulTorsionFree eN.toMonoidHom eN.injective
  exact isMulTorsionFree_of_ker f N hN

private theorem commutator_mul_mul {G : Type*} [Group G] {x₁ x₂ y₁ y₂ : G}
    (h11 : Commute x₁ y₁) (h12 : Commute x₁ y₂) (h21 : Commute x₂ y₁) (h22 : Commute x₂ y₂) :
    ⁅x₁ * y₁, x₂ * y₂⁆ = ⁅x₁, x₂⁆ * ⁅y₁, y₂⁆ :=
  TauCeti.commutatorElement_mul_mul_eq_mul_of_commute h21.symm h12 <|
    Commute.mul_left
      (((h21.mul_right h22).mul_right h21.inv_right).mul_right h22.inv_right)
      (((h11.mul_right h12).mul_right h11.inv_right).mul_right h12.inv_right)

end GeneralHelpers

/-! ### 1. Regular Wreath Products -/

namespace RegularWreathProduct

open _root_.RegularWreathProduct

section BaseAndQuotient

/-- The base subgroup of `D ≀ᵣ Q`, defined as the kernel of `RegularWreathProduct.rightHom`. -/
@[expose] def baseSubgroup (D Q : Type*) [Group D] [Group Q] : Subgroup (D ≀ᵣ Q) :=
  (rightHom (D := D) (Q := Q)).ker

/-- Definitional unfolding of `PaperLib.RegularWreathProduct.baseSubgroup`. -/
theorem baseSubgroup_def (D Q : Type*) [Group D] [Group Q] :
    baseSubgroup D Q = (rightHom (D := D) (Q := Q)).ker := rfl

/-- The base subgroup `PaperLib.RegularWreathProduct.baseSubgroup D Q` is normal in `D ≀ᵣ Q`. -/
instance instNormalBaseSubgroup (D Q : Type*) [Group D] [Group Q] :
    (baseSubgroup D Q).Normal :=
  (rightHom (D := D) (Q := Q)).normal_ker

/-- Membership in `PaperLib.RegularWreathProduct.baseSubgroup D Q` holds iff the top component is
`1`. -/
@[simp, grind =]
theorem mem_baseSubgroup_iff {D Q : Type*} [Group D] [Group Q] (w : D ≀ᵣ Q) :
    w ∈ baseSubgroup D Q ↔ w.right = 1 :=
  Iff.rfl

/-- Canonical group isomorphism identifying `PaperLib.RegularWreathProduct.baseSubgroup D Q` with
the function group `Q → D`. -/
@[expose] def baseMulEquiv (D Q : Type*) [Group D] [Group Q] :
    baseSubgroup D Q ≃* (Q → D) where
  toFun w := w.1.left
  invFun f := ⟨⟨f, 1⟩, rfl⟩
  left_inv w :=
    Subtype.ext (_root_.RegularWreathProduct.ext rfl ((mem_baseSubgroup_iff w.1).mp w.2).symm)
  right_inv _ := rfl
  map_mul' a b := by
    ext q
    simp [(mem_baseSubgroup_iff a.1).mp a.2]

/-- Applying `PaperLib.RegularWreathProduct.baseMulEquiv` extracts the base function
component. -/
@[simp, grind =]
theorem baseMulEquiv_apply {D Q : Type*} [Group D] [Group Q] (w : baseSubgroup D Q) :
    baseMulEquiv D Q w = w.1.left := rfl

/-- Applying the inverse of `PaperLib.RegularWreathProduct.baseMulEquiv` embeds `f : Q → D` with
trivial top component. -/
@[simp, grind =]
theorem baseMulEquiv_symm_apply {D Q : Type*} [Group D] [Group Q] (f : Q → D) :
    (baseMulEquiv D Q).symm f = ⟨⟨f, 1⟩, rfl⟩ := rfl

/-- Canonical group isomorphism
`(D ≀ᵣ Q) ⧸ PaperLib.RegularWreathProduct.baseSubgroup D Q ≃* Q` induced by
`RegularWreathProduct.rightHom`. -/
@[expose] def quotientBaseMulEquiv (D Q : Type*) [Group D] [Group Q] :
    (D ≀ᵣ Q ⧸ baseSubgroup D Q) ≃* Q :=
  QuotientGroup.quotientKerEquivOfRightInverse (rightHom (D := D) (Q := Q)) inl fun _ ↦ rfl

/-- `PaperLib.RegularWreathProduct.quotientBaseMulEquiv` maps a coset `⟦w⟧` to `w.right`. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_mk {D Q : Type*} [Group D] [Group Q] (w : D ≀ᵣ Q) :
    quotientBaseMulEquiv D Q (QuotientGroup.mk w) = w.right := rfl

/-- The inverse of `PaperLib.RegularWreathProduct.quotientBaseMulEquiv` sends `q : Q` to
`⟦inl q⟧`. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_symm_apply {D Q : Type*} [Group D] [Group Q] (q : Q) :
    (quotientBaseMulEquiv D Q).symm q = QuotientGroup.mk (inl q) := rfl

end BaseAndQuotient

section SingleEmbedding

/-- Single-coordinate base embedding `D →* D ≀ᵣ Q` supported at `q : Q`, sending `d` to
`⟨Pi.mulSingle q d, 1⟩`. -/
@[expose] def single {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) :
    D →* D ≀ᵣ Q where
  toFun d := ⟨Pi.mulSingle q d, 1⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext x <;> simp [Pi.mulSingle_mul]

/-- Definitional unfolding of `PaperLib.RegularWreathProduct.single`. -/
theorem single_def {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) (d : D) :
    single q d = ⟨Pi.mulSingle q d, 1⟩ := rfl

/-- Base-coordinate description of `PaperLib.RegularWreathProduct.single q d` as
`Pi.mulSingle q d`. -/
theorem left_single {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) (d : D) :
    (single q d).left = Pi.mulSingle q d := rfl

/-- Evaluating `(PaperLib.RegularWreathProduct.single q d).left` at its own support `q` yields
`d`. -/
@[simp, grind =]
theorem left_single_self {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) (d : D) :
    (single q d).left q = d := by
  rw [left_single, Pi.mulSingle_eq_same]

/-- Evaluating `(PaperLib.RegularWreathProduct.single q d).left` off `q` yields `1`. -/
@[simp]
theorem left_single_of_ne {D Q : Type*} [Group D] [Group Q] [DecidableEq Q]
    {q q' : Q} (h : q' ≠ q) (d : D) :
    (single q d).left q' = 1 := by
  rw [left_single, Pi.mulSingle_eq_of_ne h]

/-- The top component of `PaperLib.RegularWreathProduct.single q d` is `1`. -/
@[simp, grind =]
theorem right_single {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) (d : D) :
    (single q d).right = 1 := rfl

/-- Every single-coordinate embedding `PaperLib.RegularWreathProduct.single q` is injective. -/
theorem single_injective {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) :
    Function.Injective (single (D := D) q) := fun _ _ h ↦ by
  simpa using congrArg (fun w : D ≀ᵣ Q ↦ w.left q) h

/-- Single-coordinate embeddings at distinct coordinates commute elementwise. -/
theorem commute_single_of_ne {D Q : Type*} [Group D] [Group Q] [DecidableEq Q]
    {q₁ q₂ : Q} (h : q₁ ≠ q₂) (a b : D) :
    Commute (single q₁ a) (single q₂ b) := by
  ext x
  · by_cases hx1 : x = q₁
    · subst hx1; simp [h]
    · by_cases hx2 : x = q₂
      · subst hx2; simp [h.symm]
      · simp [hx1, hx2]
  · simp

/-- Conjugation by `RegularWreathProduct.inl q` translates the single-coordinate embedding at
`q₀` to `q * q₀`. -/
theorem inl_conj_single {D Q : Type*} [Group D] [Group Q] [DecidableEq Q]
    (q q₀ : Q) (d : D) :
    inl q * single q₀ d * (inl q)⁻¹ = single (q * q₀) d := by
  ext x
  · simp only [mul_left, left_inl, right_inl, inv_left, one_mul, Pi.mul_apply]
    by_cases hx : x = q * q₀
    · subst hx; simp
    · have hne : q⁻¹ * x ≠ q₀ := fun h ↦ hx (inv_mul_eq_iff_eq_mul.mp h)
      simp [hx, hne]
  · simp

/-- Conjugation by `(RegularWreathProduct.inl q)⁻¹` translates the single-coordinate embedding at
`q₀` to `q⁻¹ * q₀`. -/
theorem inv_inl_mul_single_mul_inl {D Q : Type*} [Group D] [Group Q] [DecidableEq Q]
    (q q₀ : Q) (d : D) :
    (inl q)⁻¹ * single q₀ d * inl q = single (q⁻¹ * q₀) d := by
  have h := inl_conj_single (D := D) q⁻¹ q₀ d
  rwa [map_inv, inv_inv] at h

end SingleEmbedding

section SolvableAndTorsionFree

private def liftDerivedWordArgs {D Q : Type*} [Group D] [Group Q] [DecidableEq Q] (q : Q) :
    (n : ℕ) → TauCeti.DerivedWordArgs D n → TauCeti.DerivedWordArgs (D ≀ᵣ Q) (n + 1)
  | 0, .leaf d => .node (.leaf (single 1 d)) (.leaf (inl q))
  | n + 1, .node x y => .node (liftDerivedWordArgs q n x) (liftDerivedWordArgs q n y)

private theorem derivedWord_liftDerivedWordArgs {D Q : Type*} [Group D] [Group Q] [DecidableEq Q]
    {q : Q} (hq : q ≠ 1) :
    ∀ (n : ℕ) (x : TauCeti.DerivedWordArgs D n),
      TauCeti.derivedWord (D ≀ᵣ Q) (n + 1) (liftDerivedWordArgs q n x) =
        single 1 (TauCeti.derivedWord D n x) *
          single q (TauCeti.derivedWord D n (TauCeti.DerivedWordArgs.map Inv.inv n x))
  | 0, .leaf d => by
      simp only [liftDerivedWordArgs, TauCeti.derivedWord_node, TauCeti.derivedWord_leaf,
        TauCeti.DerivedWordArgs.map_leaf, commutatorElement_def, ← map_inv (single (Q := Q) 1) d]
      calc (single 1) d * inl q * (single 1) d⁻¹ * (inl q)⁻¹
          = (single 1) d * (inl q * (single 1) d⁻¹ * (inl q)⁻¹) := by group
        _ = (single 1) d * (single q) d⁻¹ := by rw [inl_conj_single q 1 d⁻¹, mul_one]
  | n + 1, .node x y => by
      simp only [liftDerivedWordArgs, TauCeti.derivedWord_node, TauCeti.DerivedWordArgs.map_node]
      rw [derivedWord_liftDerivedWordArgs hq n x, derivedWord_liftDerivedWordArgs hq n y,
        commutator_mul_mul
          (commute_single_of_ne hq.symm _ _) (commute_single_of_ne hq.symm _ _)
          (commute_single_of_ne hq.symm _ _) (commute_single_of_ne hq.symm _ _),
        ← map_commutatorElement (single 1), ← map_commutatorElement (single q)]

private theorem derivedSeries_eq_bot_of_wreath_succ {D Q : Type*} [Group D] [Group Q]
    [Nontrivial Q] {n : ℕ} (hW : Subgroup.derivedSeries (D ≀ᵣ Q) (n + 1) = ⊥) :
    Subgroup.derivedSeries D n = ⊥ := by
  classical
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  rw [TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one] at hW ⊢
  intro x
  have h1 := congrArg (fun w : D ≀ᵣ Q ↦ w.left 1) (hW (liftDerivedWordArgs q n x))
  rw [derivedWord_liftDerivedWordArgs hq n x, mul_left, Pi.mul_apply, right_single, inv_one,
    one_mul, left_single_self, left_single_of_ne hq.symm, mul_one] at h1
  exact h1

private theorem nontrivial_wreath_of_nontrivial_right {D Q : Type*} [Group D] [Group Q]
    [Nontrivial Q] : Nontrivial (D ≀ᵣ Q) := by
  obtain ⟨q, hq⟩ := exists_ne (1 : Q)
  exact ⟨⟨1, inl q, fun h ↦ hq (congrArg right h).symm⟩⟩

/-- The regular wreath product `D ≀ᵣ Q` of two solvable groups is solvable. -/
theorem isSolvable {D Q : Type*} [Group D] [Group Q]
    [_root_.Group.IsSolvable D] [_root_.Group.IsSolvable Q] :
    _root_.Group.IsSolvable (D ≀ᵣ Q) :=
  isSolvable_of_base_quotient_equiv
    (baseSubgroup D Q) (baseMulEquiv D Q) (quotientBaseMulEquiv D Q)

/-- The derived length of `D ≀ᵣ Q` is at most `derivedLength D + derivedLength Q`. -/
theorem derivedLength_le {D Q : Type*} [Group D] [Group Q]
    [_root_.Group.IsSolvable D] [_root_.Group.IsSolvable Q] :
    _root_.Group.derivedLength (D ≀ᵣ Q) ≤
      _root_.Group.derivedLength D + _root_.Group.derivedLength Q :=
  derivedLength_le_of_base_quotient_equiv
    (baseSubgroup D Q) (baseMulEquiv D Q) (quotientBaseMulEquiv D Q)

/-- For a solvable group `D` and a nontrivial commutative group `Q`, the regular wreath product
`D ≀ᵣ Q` has derived length `derivedLength D + 1`. -/
theorem derivedLength_add_one {D Q : Type*} [Group D] [Group Q]
    [_root_.Group.IsSolvable D] [IsMulCommutative Q] [Nontrivial Q] :
    _root_.Group.derivedLength (D ≀ᵣ Q) = _root_.Group.derivedLength D + 1 := by
  have : _root_.Group.IsSolvable (D ≀ᵣ Q) := isSolvable
  have hQ : _root_.Group.derivedLength Q = 1 :=
    _root_.Group.derivedLength_eq_one_iff.mpr ⟨‹_›, ‹_›⟩
  have hle : _root_.Group.derivedLength (D ≀ᵣ Q) ≤ _root_.Group.derivedLength D + 1 := by
    simpa [hQ] using derivedLength_le (D := D) (Q := Q)
  have hW_nontriv : Nontrivial (D ≀ᵣ Q) := nontrivial_wreath_of_nontrivial_right
  have hW_ne : _root_.Group.derivedLength (D ≀ᵣ Q) ≠ 0 :=
    fun h ↦ not_subsingleton (D ≀ᵣ Q) (_root_.Group.derivedLength_eq_zero_iff.mp h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hW_ne
  have hbotW : Subgroup.derivedSeries (D ≀ᵣ Q) (k + 1) = ⊥ := by
    change Subgroup.derivedSeries (D ≀ᵣ Q) k.succ = ⊥
    rw [← hk]
    exact _root_.Group.derivedSeries_derivedLength_eq_bot
  have hbot : Subgroup.derivedSeries D k = ⊥ :=
    derivedSeries_eq_bot_of_wreath_succ (Q := Q) hbotW
  have hk_ge : _root_.Group.derivedLength D ≤ k := _root_.Group.derivedLength_le_iff.mpr hbot
  omega

/-- The regular wreath product `D ≀ᵣ Q` of two torsion-free groups is torsion-free. -/
theorem isMulTorsionFree {D Q : Type*} [Group D] [Group Q]
    [IsMulTorsionFree D] [IsMulTorsionFree Q] : IsMulTorsionFree (D ≀ᵣ Q) :=
  isMulTorsionFree_of_base_ker
    (rightHom (D := D) (Q := Q)) (baseSubgroup D Q) le_rfl (baseMulEquiv D Q)

end SolvableAndTorsionFree

end RegularWreathProduct

/-! ### 2. Permutation Wreath Products -/

namespace PermutationWreathProduct

open _root_.TauCeti (PermutationWreathProduct)

/-- Canonical group isomorphism
`(PermutationWreathProduct D Q X) ⧸ PaperLib.PermutationWreathProduct.baseSubgroup ≃* Q`
induced by `SemidirectProduct.rightHom`. -/
@[expose] def quotientBaseMulEquiv (D Q X : Type*) [Group D] [Group Q] [MulAction Q X] :
    (PermutationWreathProduct D Q X ⧸ baseSubgroup (D := D) (Q := Q) (X := X)) ≃* Q :=
  QuotientGroup.quotientKerEquivOfRightInverse
    (SemidirectProduct.rightHom (N := X → D) (G := Q) (φ := mulAutArrow))
    SemidirectProduct.inr SemidirectProduct.rightHom_inr

/-- `PaperLib.PermutationWreathProduct.quotientBaseMulEquiv` maps a coset `⟦w⟧` to `w.right`. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_mk {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (w : PermutationWreathProduct D Q X) :
    quotientBaseMulEquiv D Q X (QuotientGroup.mk w) = w.right := rfl

/-- The inverse of `PaperLib.PermutationWreathProduct.quotientBaseMulEquiv` sends `q : Q` to
`⟦SemidirectProduct.inr q⟧`. -/
@[simp, grind =]
theorem quotientBaseMulEquiv_symm_apply {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (q : Q) :
    (quotientBaseMulEquiv D Q X).symm q = QuotientGroup.mk (SemidirectProduct.inr q) := rfl

/-- The permutation wreath product `PermutationWreathProduct D Q X` of two solvable groups is
solvable for every `Q`-action on `X`. -/
theorem isSolvable {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    [_root_.Group.IsSolvable D] [_root_.Group.IsSolvable Q] :
    _root_.Group.IsSolvable (PermutationWreathProduct D Q X) :=
  isSolvable_of_base_quotient_equiv
    (baseSubgroup (D := D) (Q := Q) (X := X))
    (baseMulEquiv (D := D) (Q := Q) (X := X))
    (quotientBaseMulEquiv D Q X)

/-- The derived length of `PermutationWreathProduct D Q X` is at most
`derivedLength D + derivedLength Q`. -/
theorem derivedLength_le {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    [_root_.Group.IsSolvable D] [_root_.Group.IsSolvable Q] :
    _root_.Group.derivedLength (PermutationWreathProduct D Q X) ≤
      _root_.Group.derivedLength D + _root_.Group.derivedLength Q :=
  derivedLength_le_of_base_quotient_equiv
    (baseSubgroup (D := D) (Q := Q) (X := X))
    (baseMulEquiv (D := D) (Q := Q) (X := X))
    (quotientBaseMulEquiv D Q X)

/-- For a solvable group `D` and a nontrivial commutative group `Q` acting on itself by left
multiplication, `PermutationWreathProduct D Q Q` has derived length `derivedLength D + 1`. -/
theorem derivedLength_add_one {D Q : Type*} [Group D] [Group Q]
    [_root_.Group.IsSolvable D] [IsMulCommutative Q] [Nontrivial Q] :
    _root_.Group.derivedLength (PermutationWreathProduct D Q Q) =
      _root_.Group.derivedLength D + 1 := by
  have : _root_.Group.IsSolvable (PermutationWreathProduct D Q Q) := isSolvable
  have : _root_.Group.IsSolvable (D ≀ᵣ Q) := PaperLib.RegularWreathProduct.isSolvable
  rw [(TauCeti.permutationWreathProductEquivRegular D Q).derivedLength_eq,
    PaperLib.RegularWreathProduct.derivedLength_add_one]

/-- The permutation wreath product `PermutationWreathProduct D Q X` of two torsion-free groups is
torsion-free for every `Q`-action on `X`. -/
theorem isMulTorsionFree {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    [IsMulTorsionFree D] [IsMulTorsionFree Q] :
    IsMulTorsionFree (PermutationWreathProduct D Q X) :=
  isMulTorsionFree_of_base_ker
    (SemidirectProduct.rightHom (N := X → D) (G := Q) (φ := mulAutArrow))
    (baseSubgroup (D := D) (Q := Q) (X := X)) le_rfl
    (baseMulEquiv (D := D) (Q := Q) (X := X))

end PermutationWreathProduct

/-! ### 3. Realization of Arbitrary Derived Lengths and Concrete Witnesses -/

universe u

namespace Group

open _root_.Group (derivedLength derivedLength_of_subsingleton
  derivedLength_eq_one_iff derivedLength_le_one_iff_isMulCommutative)

section Realization

private theorem nontrivial_zmod_two : Nontrivial (Multiplicative (ZMod 2)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

private theorem nontrivial_mult_int : Nontrivial (Multiplicative ℤ) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

private theorem exists_finite_isSolvable_derivedLength_succ (k : ℕ) :
    ∃ G : Type, ∃ _ : _root_.Group G,
      Finite G ∧ Nontrivial G ∧ _root_.Group.IsSolvable G ∧ derivedLength G = k + 1 := by
  induction k with
  | zero =>
      have : Nontrivial (Multiplicative (ZMod 2)) := nontrivial_zmod_two
      exact ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, nontrivial_zmod_two,
        inferInstance, derivedLength_eq_one_iff.mpr ⟨nontrivial_zmod_two, inferInstance⟩⟩
  | succ k ih =>
      obtain ⟨D, instD, _, _, _, hlen⟩ := ih
      have : Nontrivial (Multiplicative (ZMod 2)) := nontrivial_zmod_two
      refine ⟨D ≀ᵣ Multiplicative (ZMod 2), inferInstance, inferInstance,
        PaperLib.RegularWreathProduct.nontrivial_wreath_of_nontrivial_right,
        PaperLib.RegularWreathProduct.isSolvable, ?_⟩
      rw [PaperLib.RegularWreathProduct.derivedLength_add_one, hlen]

private theorem exists_finite_isSolvable_derivedLength_eq_aux (n : ℕ) :
    ∃ G : Type, ∃ _ : _root_.Group G,
      Finite G ∧ _root_.Group.IsSolvable G ∧ derivedLength G = n := by
  cases n with
  | zero =>
      exact ⟨PUnit, inferInstance, inferInstance, inferInstance, derivedLength_of_subsingleton⟩
  | succ k =>
      obtain ⟨G, instG, hfin, _, hsol, hlen⟩ := exists_finite_isSolvable_derivedLength_succ k
      exact ⟨G, instG, hfin, hsol, hlen⟩

/-- For every natural number `n : ℕ`, there exists a finite solvable group in `Type u` of derived
length `n`. -/
theorem exists_finite_isSolvable_derivedLength_eq (n : ℕ) :
    ∃ G : Type u, ∃ _ : _root_.Group G,
      Finite G ∧ _root_.Group.IsSolvable G ∧ derivedLength G = n := by
  obtain ⟨G, instG, hfin, hsol, hlen⟩ := exists_finite_isSolvable_derivedLength_eq_aux n
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  exact ⟨ULift.{u} G, inferInstance, inferInstance,
    (MulEquiv.isSolvable_congr e).mpr hsol, e.derivedLength_eq.trans hlen⟩

private theorem exists_torsionFree_isSolvable_derivedLength_succ (k : ℕ) :
    ∃ G : Type, ∃ _ : _root_.Group G,
      IsMulTorsionFree G ∧ Nontrivial G ∧ _root_.Group.IsSolvable G ∧
        derivedLength G = k + 1 := by
  induction k with
  | zero =>
      have : Nontrivial (Multiplicative ℤ) := nontrivial_mult_int
      exact ⟨Multiplicative ℤ, inferInstance, inferInstance, nontrivial_mult_int,
        inferInstance, derivedLength_eq_one_iff.mpr ⟨nontrivial_mult_int, inferInstance⟩⟩
  | succ k ih =>
      obtain ⟨D, instD, _, _, _, hlen⟩ := ih
      have : Nontrivial (Multiplicative ℤ) := nontrivial_mult_int
      refine ⟨D ≀ᵣ Multiplicative ℤ, inferInstance,
        PaperLib.RegularWreathProduct.isMulTorsionFree,
        PaperLib.RegularWreathProduct.nontrivial_wreath_of_nontrivial_right,
        PaperLib.RegularWreathProduct.isSolvable, ?_⟩
      rw [PaperLib.RegularWreathProduct.derivedLength_add_one, hlen]

private theorem exists_torsionFree_isSolvable_derivedLength_eq_aux (n : ℕ) :
    ∃ G : Type, ∃ _ : _root_.Group G,
      IsMulTorsionFree G ∧ _root_.Group.IsSolvable G ∧ derivedLength G = n := by
  cases n with
  | zero =>
      exact ⟨PUnit, inferInstance, inferInstance, inferInstance, derivedLength_of_subsingleton⟩
  | succ k =>
      obtain ⟨G, instG, htf, _, hsol, hlen⟩ := exists_torsionFree_isSolvable_derivedLength_succ k
      exact ⟨G, instG, htf, hsol, hlen⟩

/-- For every natural number `n : ℕ`, there exists a torsion-free solvable group in `Type u` of
derived length `n`. -/
theorem exists_torsionFree_isSolvable_derivedLength_eq (n : ℕ) :
    ∃ G : Type u, ∃ _ : _root_.Group G,
      IsMulTorsionFree G ∧ _root_.Group.IsSolvable G ∧ derivedLength G = n := by
  obtain ⟨G, instG, htf, hsol, hlen⟩ := exists_torsionFree_isSolvable_derivedLength_eq_aux n
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  exact ⟨ULift.{u} G, inferInstance, Function.Injective.isMulTorsionFree e.toMonoidHom e.injective,
    (MulEquiv.isSolvable_congr e).mpr hsol, e.derivedLength_eq.trans hlen⟩

/-- For every natural number `n : ℕ`, there exists a solvable group in `Type u` of derived length
`n`. -/
theorem exists_isSolvable_derivedLength_eq (n : ℕ) :
    ∃ G : Type u, ∃ _ : _root_.Group G, _root_.Group.IsSolvable G ∧ derivedLength G = n := by
  obtain ⟨G, instG, _, hsol, hlen⟩ := exists_finite_isSolvable_derivedLength_eq.{u} n
  exact ⟨G, instG, hsol, hlen⟩

end Realization

section Witnesses

private theorem self_wreath_solvable_noncomm_derivedLength {Q : Type*} [_root_.Group Q]
    [IsMulCommutative Q] [Nontrivial Q] :
    _root_.Group.IsSolvable (Q ≀ᵣ Q) ∧ ¬ IsMulCommutative (Q ≀ᵣ Q) ∧
      derivedLength (Q ≀ᵣ Q) = 2 := by
  have : _root_.Group.IsSolvable (Q ≀ᵣ Q) := PaperLib.RegularWreathProduct.isSolvable
  have h1 : derivedLength Q = 1 := derivedLength_eq_one_iff.mpr ⟨‹_›, ‹_›⟩
  have h2 : derivedLength (Q ≀ᵣ Q) = 2 := by
    rw [PaperLib.RegularWreathProduct.derivedLength_add_one, h1]
  refine ⟨this, fun hcomm ↦ ?_, h2⟩
  have hle : derivedLength (Q ≀ᵣ Q) ≤ 1 := derivedLength_le_one_iff_isMulCommutative.mpr hcomm
  omega

private theorem witness_wreath_derivedLength_two :
    Finite (Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) ∧
      _root_.Group.IsSolvable (Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) ∧
      ¬ IsMulCommutative (Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) ∧
      derivedLength (Multiplicative (ZMod 2) ≀ᵣ Multiplicative (ZMod 2)) = 2 := by
  have : Nontrivial (Multiplicative (ZMod 2)) := nontrivial_zmod_two
  exact ⟨inferInstance, self_wreath_solvable_noncomm_derivedLength⟩

private theorem witness_torsionFree_wreath_derivedLength_two :
    IsMulTorsionFree (Multiplicative ℤ ≀ᵣ Multiplicative ℤ) ∧
      _root_.Group.IsSolvable (Multiplicative ℤ ≀ᵣ Multiplicative ℤ) ∧
      ¬ IsMulCommutative (Multiplicative ℤ ≀ᵣ Multiplicative ℤ) ∧
      derivedLength (Multiplicative ℤ ≀ᵣ Multiplicative ℤ) = 2 := by
  have : Nontrivial (Multiplicative ℤ) := nontrivial_mult_int
  exact ⟨PaperLib.RegularWreathProduct.isMulTorsionFree, self_wreath_solvable_noncomm_derivedLength⟩

/-- Sharpness witness for a subsingleton left base group `D = PUnit`:
`PUnit ≀ᵣ Multiplicative (ZMod 2)` is commutative of derived length `1` (collapsing to the top
group `Multiplicative (ZMod 2)` rather than reaching derived length `2`). -/
theorem sharpness_wreath_subsingleton_left :
    Subsingleton PUnit.{1} ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      IsMulCommutative (PUnit.{1} ≀ᵣ Multiplicative (ZMod 2)) ∧
      derivedLength (PUnit.{1} ≀ᵣ Multiplicative (ZMod 2)) = 1 := by
  have : Nontrivial (Multiplicative (ZMod 2)) := nontrivial_zmod_two
  have hcomm : IsMulCommutative (PUnit.{1} ≀ᵣ Multiplicative (ZMod 2)) :=
    ⟨⟨fun a b ↦ _root_.RegularWreathProduct.ext (Subsingleton.elim _ _) (mul_comm a.right b.right)⟩⟩
  have hnontrivW : Nontrivial (PUnit.{1} ≀ᵣ Multiplicative (ZMod 2)) :=
    PaperLib.RegularWreathProduct.nontrivial_wreath_of_nontrivial_right
  exact ⟨inferInstance, nontrivial_zmod_two, hcomm,
    derivedLength_eq_one_iff.mpr ⟨hnontrivW, hcomm⟩⟩

/-- Sharpness witness for dropping `[Nontrivial Q]` in
`PaperLib.RegularWreathProduct.derivedLength_add_one`: taking `D = Multiplicative (ZMod 2)` and
`Q = PUnit` gives a commutative wreath product of derived length `1 ≠ derivedLength D + 1`. -/
theorem sharpness_wreath_subsingleton_right :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Subsingleton PUnit.{1} ∧
      IsMulCommutative (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) ∧
      derivedLength (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) = 1 ∧
      derivedLength (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) ≠
        derivedLength (Multiplicative (ZMod 2)) + 1 := by
  have hcomm : IsMulCommutative (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) :=
    ⟨⟨fun a b ↦ _root_.RegularWreathProduct.ext
      (funext fun q ↦ by rw [Subsingleton.elim q 1]; simp [mul_comm])
      (Subsingleton.elim _ _)⟩⟩
  have hnontrivW : Nontrivial (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) :=
    ⟨⟨1, ⟨fun _ ↦ Multiplicative.ofAdd 1, 1⟩, fun h ↦ by
      have hl : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
        simpa using congrFun (congrArg _root_.RegularWreathProduct.left h) 1
      exact absurd hl (by decide)⟩⟩
  have h1D : derivedLength (Multiplicative (ZMod 2)) = 1 :=
    derivedLength_eq_one_iff.mpr ⟨nontrivial_zmod_two, inferInstance⟩
  have h1W : derivedLength (Multiplicative (ZMod 2) ≀ᵣ PUnit.{1}) = 1 :=
    derivedLength_eq_one_iff.mpr ⟨hnontrivW, hcomm⟩
  refine ⟨nontrivial_zmod_two, inferInstance, hcomm, h1W, ?_⟩
  rw [h1W, h1D]
  omega

end Witnesses

end Group

end PaperLib
