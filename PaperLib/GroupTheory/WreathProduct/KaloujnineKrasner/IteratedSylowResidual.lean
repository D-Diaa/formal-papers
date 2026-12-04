/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import PaperLib.GroupTheory.WreathProduct.KaloujnineKrasner.SemidirectWreathEmbedding
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.ResiduallyFinite

import PaperLib.GroupTheory.WreathProduct.Kaloujnine
import Mathlib.Data.Int.NatAbs
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Kaloujnine–Krasner Extensions, Iterated Sylow Centers, and Gruenberg Residual Finiteness

This module develops three structural pillars of wreath-product group theory on top of the
canonical carriers in
`PaperLib.GroupTheory.WreathProduct.KaloujnineKrasner.SemidirectWreathEmbedding`,
`PaperLib.GroupTheory.WreathProduct.SylowSymmetric`,
`PaperLib.GroupTheory.WreathProduct.Kaloujnine`, and
`PaperLib.GroupTheory.Geometric.WreathProduct.Basic`:

1. **Universal Kaloujnine–Krasner embedding, normalized sections, and transversal change**:
   Every group extension `S : GroupExtension A E H` embeds into
   `TauCeti.PermutationWreathProduct A H H` (`WreathProd A H H`) via `kaloujnineKrasnerOfSection`,
   admits a normalized section `σ₀ 1 = 1` recovering `a` at base coordinate `1`, satisfies the
   base-conjugation law `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasner_transversal_conj`
   under change of transversal, specializes to normal subgroups `N ⊴ E`, and embeds into
   `StandardRestrictedWreathProduct A H` whenever `H` is finite.
2. **Exact center and Kaloujnine Sylow `p`-subgroup isomorphism**:
   Every Sylow `p`-subgroup `P : Sylow p (Equiv.Perm α)` with `Nat.card α = p ^ n` is isomorphic
   to `PaperLib.PermutationWreathProduct.iteratedCyclicWreath p n` of order
   `p ^ ((p ^ n - 1) / (p - 1))` and nilpotency class `p ^ (n - 1)` (`1 ≤ n`), and for all `1 ≤ n`
   the center of `iteratedCyclicWreath p n` (and hence of `P`) is cyclic of order `p`.
3. **Gruenberg's residual finiteness criterion (1957)**:
   Every finite-index restricted wreath product `RestrictedWreathProduct A Γ I` (`[Finite I]`) is
   residually finite whenever `A` and `Γ` are residually finite; for arbitrary groups `A` and `H`,
   `StandardRestrictedWreathProduct A H` is residually finite if and only if `A` and `H` are
   residually finite and either `H` is finite or `A` is abelian, illustrated on `(ℤ/2ℤ) ≀ ℤ`,
   `Sym(3) ≀ ℤ`, `Sym(3) ≀ (ℤ/2ℤ)`, `ℚ ≀ (ℤ/2ℤ)`, and `(ℤ/2ℤ) ≀ ℚ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.GroupTheory.WreathProduct.normalizedSection`: section modified at `1 : H` so that
  `normalizedSection S σ 1 = 1`.
* `PaperLib.GroupTheory.WreathProduct.transversalChangeBase`: base comparison function
  `h ↦ S.inl⁻¹ ((σ₁ h)⁻¹ * σ₂ h)` between two sections `σ₁, σ₂ : S.Section`.
* `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasnerRestrictedOfSection`: Kaloujnine–Krasner
  embedding into `StandardRestrictedWreathProduct A H` when `[Finite H]`.
* `PaperLib.GroupTheory.WreathProduct.iteratedCyclicWreathOneMulEquiv`,
  `PaperLib.GroupTheory.WreathProduct.centerIteratedCyclicWreathOneMulEquiv`: canonical
  identifications of `iteratedCyclicWreath p 1` and its center with `Multiplicative (ZMod p)`.

## Main results

* `PaperLib.GroupTheory.WreathProduct.exists_normalizedSection`,
  `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasnerOfSection_inl_left`,
  `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasnerOfSection_normalized_inl_left_one`:
  existence of normalized sections and kernel-coordinate recovery at `1`.
* `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasner_transversal_conj`,
  `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasner_transversal_conj_left`,
  `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasner_extensionEmbeds_inWreath`,
  `PaperLib.GroupTheory.WreathProduct.kaloujnineKrasner_normalSubgroup_embeds`: base-conjugation
  under transversal change and universal Kaloujnine–Krasner extension and normal-subgroup
  embeddings.
* `PaperLib.GroupTheory.WreathProduct.mem_center_permWreath_zmod_iff`,
  `PaperLib.GroupTheory.WreathProduct.nonempty_center_iteratedCyclicWreath_mulEquiv`,
  `PaperLib.GroupTheory.WreathProduct.card_center_iteratedCyclicWreath`,
  `PaperLib.GroupTheory.WreathProduct.isCyclic_center_iteratedCyclicWreath`,
  `PaperLib.GroupTheory.WreathProduct.card_center_iteratedCyclicWreath_zero`: exact cyclic center
  of order `p` for `iteratedCyclicWreath p n` (`1 ≤ n`) and triviality at `n = 0`.
* `PaperLib.GroupTheory.WreathProduct.iteratedWreathZp_isSylowP_ofSymmetricPpow`,
  `PaperLib.GroupTheory.WreathProduct.sylowWreath_p_pow_spec`: Kaloujnine isomorphism, order,
  nilpotency class, and center order for Sylow `p`-subgroups of `Equiv.Perm α` with `|α| = p ^ n`.
* `PaperLib.GroupTheory.WreathProduct.permWreathProduct_residuallyFinite_of_finite`,
  `PaperLib.GroupTheory.WreathProduct.restrictedWreathProduct_residuallyFinite_of_finite`,
  `PaperLib.GroupTheory.WreathProduct.not_residuallyFinite_standardWreath_of_infinite_nonabelian`,
  `PaperLib.GroupTheory.WreathProduct.standardRestrictedWreathProduct_residuallyFinite_of_comm`,
  `PaperLib.GroupTheory.WreathProduct.lamplighterWreath_residualFiniteness_crit`: Gruenberg's 1957
  residual finiteness criterion for restricted wreath products.
* `PaperLib.GroupTheory.WreathProduct.lamplighter_residuallyFinite`,
  `PaperLib.GroupTheory.WreathProduct.not_residuallyFinite_permFinThree_wreath_int`,
  `PaperLib.GroupTheory.WreathProduct.residuallyFinite_permFinThree_wreath_zmodTwo`,
  `PaperLib.GroupTheory.WreathProduct.not_residuallyFinite_rat_wreath_zmodTwo`,
  `PaperLib.GroupTheory.WreathProduct.not_residuallyFinite_zmodTwo_wreath_rat`: positive
  lamplighter theorem and hypothesis-sharpness counterexamples.

## References

* M. Krasner and L. Kaloujnine, *Produit complet des groupes de permutations et problème
  d'extension de groupes. II*, Acta Sci. Math. (Szeged) **14** (1951).
* L. Kaloujnine, *La structure des p-groupes de Sylow des groupes symétriques finis*, Ann. Sci.
  École Norm. Sup. **65** (1948).
* K. W. Gruenberg, *Residual properties of infinite soluble groups*, Proc. London Math. Soc.
  **7** (1957).
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. I, Sections 2–6, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), American Mathematical Society,
  vol. 301, ISBN 978-0-8218-4342-0.

## Tags

wreath product, Kaloujnine-Krasner, Sylow subgroup, nilpotency class, residual finiteness, Gruenberg
-/

public section

namespace PaperLib.GroupTheory.WreathProduct

open GroupTheory.InverseWreathCohom
open PaperLib.PermutationWreathProduct
open TauCeti.PermutationWreathProduct
open scoped Function

universe u v w

/-! ### 1. Universal Kaloujnine–Krasner Embedding and Transversal Base-Conjugation -/

section KaloujnineKrasnerUniversal

variable {A : Type u} {E : Type v} {H : Type w} [Group A] [Group E] [Group H]

/-- Given a set-theoretic section `σ : S.Section` of `S : GroupExtension A E H`, modify `σ` at
`1 : H` so that the normalized section satisfies `normalizedSection S σ 1 = 1`. -/
noncomputable def normalizedSection (S : GroupExtension A E H) (σ : S.Section) : S.Section where
  toFun h := by
    classical
    exact if h = 1 then 1 else σ h
  rightInverse_rightHom h := by
    classical
    dsimp only
    split_ifs with hh
    · simp [hh]
    · exact σ.rightHom_section h

/-- Evaluating a normalized section at `1 : H` gives `1 : E`. -/
@[simp]
theorem normalizedSection_one (S : GroupExtension A E H) (σ : S.Section) :
    normalizedSection S σ 1 = 1 := by
  classical
  change (if (1 : H) = 1 then (1 : E) else σ 1) = 1
  simp

/-- Outside `1 : H`, `normalizedSection S σ` agrees with `σ`. -/
theorem normalizedSection_of_ne (S : GroupExtension A E H) (σ : S.Section) {h : H}
    (hh : h ≠ 1) :
    normalizedSection S σ h = σ h := by
  classical
  change (if h = 1 then (1 : E) else σ h) = σ h
  simp [hh]

/-- Every group extension admits a normalized section `σ₀ 1 = 1`. -/
theorem exists_normalizedSection (S : GroupExtension A E H) :
    ∃ σ₀ : S.Section, σ₀ 1 = 1 :=
  ⟨normalizedSection S S.surjInvRightHom, normalizedSection_one S S.surjInvRightHom⟩

/-- Base coordinate of `kaloujnineKrasnerOfSection S σ (S.inl a)` in terms of `S.conjAct`. -/
theorem kaloujnineKrasnerOfSection_inl_left (S : GroupExtension A E H) (σ : S.Section)
    (a : A) (h : H) :
    (kaloujnineKrasnerOfSection S σ (S.inl a)).left h = S.conjAct (σ h)⁻¹ a := by
  apply S.inl_injective
  rw [inl_kaloujnineKrasnerOfSection_left, S.rightHom_inl, inv_one, one_mul,
    GroupExtension.inl_conjAct_comm, inv_inv]

/-- When `σ` is normalized (`σ 1 = 1`), the `1`-st base coordinate of `kaloujnineKrasnerOfSection`
on `S.inl a` recovers `a` identically. -/
theorem kaloujnineKrasnerOfSection_normalized_inl_left_one (S : GroupExtension A E H)
    {σ : S.Section} (hσ : σ 1 = 1) (a : A) :
    (kaloujnineKrasnerOfSection S σ (S.inl a)).left 1 = a := by
  rw [kaloujnineKrasnerOfSection_inl_left, hσ, inv_one, map_one, MulAut.one_apply]

/-- The base-group comparison function `h ↦ S.inl⁻¹ ((σ₁ h)⁻¹ * σ₂ h)` between two sections
`σ₁, σ₂ : S.Section`. -/
noncomputable def transversalChangeBase (S : GroupExtension A E H) (σ₁ σ₂ : S.Section) :
    H → A :=
  fun h ↦ Function.invFun S.inl ((σ₁ h)⁻¹ * σ₂ h)

/-- Applying `S.inl` to `transversalChangeBase S σ₁ σ₂ h` recovers `(σ₁ h)⁻¹ * σ₂ h`. -/
@[simp]
theorem inl_transversalChangeBase (S : GroupExtension A E H) (σ₁ σ₂ : S.Section) (h : H) :
    S.inl (transversalChangeBase S σ₁ σ₂ h) = (σ₁ h)⁻¹ * σ₂ h :=
  Function.invFun_eq (GroupExtension.Section.inv_mul_mem_range_inl σ₁ σ₂ h)

/-- Comparing a section with itself gives the identity base function. -/
@[simp]
theorem transversalChangeBase_self (S : GroupExtension A E H) (σ : S.Section) :
    transversalChangeBase S σ σ = 1 := by
  funext h
  apply S.inl_injective
  simp

/-- Transversal-change base elements satisfy the multiplicative cocycle composition law. -/
theorem transversalChangeBase_mul (S : GroupExtension A E H) (σ₁ σ₂ σ₃ : S.Section) :
    transversalChangeBase S σ₁ σ₂ * transversalChangeBase S σ₂ σ₃ =
      transversalChangeBase S σ₁ σ₃ := by
  funext h
  apply S.inl_injective
  simp only [Pi.mul_apply, map_mul, inl_transversalChangeBase]
  group

/-- Inverting a transversal-change base element swaps the two sections. -/
theorem transversalChangeBase_inv (S : GroupExtension A E H) (σ₁ σ₂ : S.Section) :
    (transversalChangeBase S σ₁ σ₂)⁻¹ = transversalChangeBase S σ₂ σ₁ := by
  funext h
  apply S.inl_injective
  simp only [Pi.inv_apply, map_inv, inl_transversalChangeBase]
  group

/-- **Transversal-Change Base-Conjugation Theorem**: changing the section `σ₁` to `σ₂` conjugates
the Kaloujnine–Krasner embedding `kaloujnineKrasnerOfSection S σ₁` by the base-group element
`SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂)`. -/
theorem kaloujnineKrasner_transversal_conj (S : GroupExtension A E H) (σ₁ σ₂ : S.Section)
    (e : E) :
    kaloujnineKrasnerOfSection S σ₂ e =
      (SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂))⁻¹ *
        kaloujnineKrasnerOfSection S σ₁ e *
        SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂) := by
  let c : WreathProd A H H := SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂)
  have hc_inv : c⁻¹ =
    (SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂)⁻¹ : WreathProd A H H) :=
    (map_inv SemidirectProduct.inl _).symm
  have hinv_right : c⁻¹.right = 1 := by simp [c]
  apply SemidirectProduct.ext
  · funext h
    apply S.inl_injective
    have hmul1 : (c⁻¹ * kaloujnineKrasnerOfSection S σ₁ e).left h =
        (transversalChangeBase S σ₁ σ₂ h)⁻¹ * (kaloujnineKrasnerOfSection S σ₁ e).left h := by
      rw [TauCeti.PermutationWreathProduct.mul_left, hinv_right, inv_one, one_smul, hc_inv]
      rfl
    have hmul2 : (c⁻¹ * kaloujnineKrasnerOfSection S σ₁ e * c).left h =
        (transversalChangeBase S σ₁ σ₂ h)⁻¹ * (kaloujnineKrasnerOfSection S σ₁ e).left h *
          transversalChangeBase S σ₁ σ₂ ((S.rightHom e)⁻¹ * h) := by
      rw [TauCeti.PermutationWreathProduct.mul_left, hmul1]
      have hr : (c⁻¹ * kaloujnineKrasnerOfSection S σ₁ e).right = S.rightHom e := by
        simp [c]
      rw [hr]
      rfl
    rw [hmul2, map_mul, map_mul, map_inv, inl_transversalChangeBase,
      inl_kaloujnineKrasnerOfSection_left, inl_kaloujnineKrasnerOfSection_left,
      inl_transversalChangeBase]
    group
  · simp

/-- Symmetric form of `kaloujnineKrasner_transversal_conj`. -/
theorem kaloujnineKrasner_transversal_conj_left (S : GroupExtension A E H) (σ₁ σ₂ : S.Section)
    (e : E) :
    SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂) *
        kaloujnineKrasnerOfSection S σ₂ e *
        (SemidirectProduct.inl (transversalChangeBase S σ₁ σ₂))⁻¹ =
      kaloujnineKrasnerOfSection S σ₁ e := by
  rw [kaloujnineKrasner_transversal_conj S σ₁ σ₂ e]
  group

/-- Kaloujnine–Krasner embedding into `StandardRestrictedWreathProduct A H` when `[Finite H]`. -/
noncomputable def kaloujnineKrasnerRestrictedOfSection (S : GroupExtension A E H) [Finite H]
    (σ : S.Section) : E →* StandardRestrictedWreathProduct A H :=
  (RestrictedWreathProduct.equivPermutationWreathProduct
    (A := A) (Γ := H) (I := H)).symm.toMonoidHom.comp
    (kaloujnineKrasnerOfSection S σ)

/-- Base-coordinate formula for `kaloujnineKrasnerRestrictedOfSection`. -/
@[simp]
theorem kaloujnineKrasnerRestrictedOfSection_left_coe (S : GroupExtension A E H) [Finite H]
    (σ : S.Section) (e : E) :
    ((kaloujnineKrasnerRestrictedOfSection S σ e).left : H → A) =
      (kaloujnineKrasnerOfSection S σ e).left := by
  change ((RestrictedWreathProduct.equivPermutationWreathProduct
    (A := A) (Γ := H) (I := H)).symm (kaloujnineKrasnerOfSection S σ e)).left =
    (kaloujnineKrasnerOfSection S σ e).left
  rw [← RestrictedWreathProduct.equivPermutationWreathProduct_left, MulEquiv.apply_symm_apply]

/-- Top-group coordinate of `kaloujnineKrasnerRestrictedOfSection`. -/
@[simp]
theorem kaloujnineKrasnerRestrictedOfSection_right (S : GroupExtension A E H) [Finite H]
    (σ : S.Section) (e : E) :
    (kaloujnineKrasnerRestrictedOfSection S σ e).right = S.rightHom e := by
  change ((RestrictedWreathProduct.equivPermutationWreathProduct
    (A := A) (Γ := H) (I := H)).symm (kaloujnineKrasnerOfSection S σ e)).right = S.rightHom e
  rw [← RestrictedWreathProduct.equivPermutationWreathProduct_right, MulEquiv.apply_symm_apply,
    kaloujnineKrasnerOfSection_right]

/-- `kaloujnineKrasnerRestrictedOfSection S σ` is injective whenever `H` is finite. -/
theorem kaloujnineKrasnerRestrictedOfSection_injective (S : GroupExtension A E H) [Finite H]
    (σ : S.Section) :
    Function.Injective (kaloujnineKrasnerRestrictedOfSection S σ) :=
  (RestrictedWreathProduct.equivPermutationWreathProduct
    (A := A) (Γ := H) (I := H)).symm.injective.comp
    (kaloujnineKrasnerOfSection_injective S σ)

/-- Projecting `kaloujnineKrasnerRestrictedOfSection` onto `H` recovers `S.rightHom`. -/
@[simp]
theorem rightHom_comp_kaloujnineKrasnerRestrictedOfSection (S : GroupExtension A E H) [Finite H]
    (σ : S.Section) :
    SemidirectProduct.rightHom.comp (kaloujnineKrasnerRestrictedOfSection S σ) = S.rightHom := by
  ext e
  simp

/-- **Universal Kaloujnine–Krasner Embedding Theorem**: any group extension
`S : GroupExtension A E H` embeds into `TauCeti.PermutationWreathProduct A H H` along every
section `σ : S.Section`, admits a normalized section `σ₀ 1 = 1` preserving `S.inl` at coordinate
`1`, intertwines any two sections by base-group conjugation, and embeds into
`StandardRestrictedWreathProduct A H` whenever `H` is finite. -/
theorem kaloujnineKrasner_extensionEmbeds_inWreath (S : GroupExtension A E H) :
    (∀ σ : S.Section,
      Function.Injective (kaloujnineKrasnerOfSection S σ) ∧
        SemidirectProduct.rightHom.comp (kaloujnineKrasnerOfSection S σ) = S.rightHom ∧
        ∀ a : A, (kaloujnineKrasnerOfSection S σ (S.inl a)).right = 1) ∧
    (∃ σ₀ : S.Section, σ₀ 1 = 1 ∧
      Function.Injective (kaloujnineKrasnerOfSection S σ₀) ∧
      SemidirectProduct.rightHom.comp (kaloujnineKrasnerOfSection S σ₀) = S.rightHom ∧
      ∀ a : A, (kaloujnineKrasnerOfSection S σ₀ (S.inl a)).left 1 = a) ∧
    (∀ σ₁ σ₂ : S.Section, ∃ c : H → A,
      (∀ h : H, S.inl (c h) = (σ₁ h)⁻¹ * σ₂ h) ∧
      ∀ e : E, kaloujnineKrasnerOfSection S σ₂ e =
        (SemidirectProduct.inl c)⁻¹ * kaloujnineKrasnerOfSection S σ₁ e *
          SemidirectProduct.inl c) ∧
    (∀ [Finite H], ∃ ψ : E →* StandardRestrictedWreathProduct A H,
      Function.Injective ψ ∧ SemidirectProduct.rightHom.comp ψ = S.rightHom) := by
  refine ⟨fun σ ↦ ⟨kaloujnineKrasnerOfSection_injective S σ,
      rightHom_comp_kaloujnineKrasnerOfSection S σ,
      fun a ↦ kaloujnineKrasnerOfSection_inl_right S σ a⟩,
    ?_, fun σ₁ σ₂ ↦ ⟨transversalChangeBase S σ₁ σ₂,
      inl_transversalChangeBase S σ₁ σ₂,
      kaloujnineKrasner_transversal_conj S σ₁ σ₂⟩,
    fun [Finite H] ↦ ⟨kaloujnineKrasnerRestrictedOfSection S S.surjInvRightHom,
      kaloujnineKrasnerRestrictedOfSection_injective S S.surjInvRightHom,
      rightHom_comp_kaloujnineKrasnerRestrictedOfSection S S.surjInvRightHom⟩⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_normalizedSection S
  exact ⟨σ₀, hσ₀, kaloujnineKrasnerOfSection_injective S σ₀,
    rightHom_comp_kaloujnineKrasnerOfSection S σ₀,
    fun a ↦ kaloujnineKrasnerOfSection_normalized_inl_left_one S hσ₀ a⟩

/-- **Normal-Subgroup Kaloujnine–Krasner Embedding**: any normal subgroup `N ⊴ E` induces an
injective homomorphism `kaloujnineKrasnerSubgroup N : E →* WreathProd N (E ⧸ N) (E ⧸ N)`
intertwining `QuotientGroup.mk' N`. -/
theorem kaloujnineKrasner_normalSubgroup_embeds (N : Subgroup E) [N.Normal] :
    ∃ φ : E →* WreathProd N (E ⧸ N) (E ⧸ N),
      Function.Injective φ ∧
        SemidirectProduct.rightHom.comp φ = QuotientGroup.mk' N ∧
        ∀ n : N, (φ n).right = 1 := by
  refine ⟨kaloujnineKrasnerSubgroup N, kaloujnineKrasnerSubgroup_injective N,
    rightHom_comp_kaloujnineKrasnerSubgroup N, fun n ↦ ?_⟩
  have hr : SemidirectProduct.rightHom (kaloujnineKrasnerSubgroup N (n : E)) =
      QuotientGroup.mk' N (n : E) :=
    DFunLike.congr_fun (rightHom_comp_kaloujnineKrasnerSubgroup N) (n : E)
  change (kaloujnineKrasnerSubgroup N (n : E)).right = 1
  rw [← SemidirectProduct.rightHom_eq_right, hr, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact n.2

end KaloujnineKrasnerUniversal

/-! ### 2. Exact Center of Iterated Cyclic Wreath Products and Sylow `p`-Subgroups -/

section IteratedWreathCenterAndSylow

/-- Canonical isomorphism `iteratedCyclicWreath p 1 ≃* Multiplicative (ZMod p)`. -/
def iteratedCyclicWreathOneMulEquiv (p : ℕ) [NeZero p] :
    iteratedCyclicWreath p 1 ≃* Multiplicative (ZMod p) :=
  let h0 : iteratedCyclicWreath p 0 = PUnit.{1} := iteratedCyclicWreath_zero p
  let e :
      TauCeti.PermutationWreathProduct (iteratedCyclicWreath p 0)
          (Multiplicative (ZMod p)) (ZMod p) ≃*
        Multiplicative (ZMod p) :=
    { toFun := fun w ↦ w.right
      invFun := fun q ↦ SemidirectProduct.inr q
      left_inv := fun w ↦ SemidirectProduct.ext (funext fun _ ↦ by
        have hsub : Subsingleton (iteratedCyclicWreath p 0) := by
          rw [h0]
          infer_instance
        exact @Subsingleton.elim _ hsub _ _) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  e

/-- Applying `iteratedCyclicWreathOneMulEquiv p` projects onto the top component. -/
@[simp]
theorem iteratedCyclicWreathOneMulEquiv_apply (p : ℕ) [NeZero p]
    (w : TauCeti.PermutationWreathProduct (iteratedCyclicWreath p 0)
      (Multiplicative (ZMod p)) (ZMod p)) :
    iteratedCyclicWreathOneMulEquiv p w = w.right := by
  rfl

/-- The inverse of `iteratedCyclicWreathOneMulEquiv p` embeds via `SemidirectProduct.inr`. -/
@[simp]
theorem iteratedCyclicWreathOneMulEquiv_symm_apply (p : ℕ) [NeZero p]
    (q : Multiplicative (ZMod p)) :
    (iteratedCyclicWreathOneMulEquiv p).symm q =
      (SemidirectProduct.inr q :
        TauCeti.PermutationWreathProduct (iteratedCyclicWreath p 0)
          (Multiplicative (ZMod p)) (ZMod p)) := by
  rfl

/-- At depth `1`, `iteratedCyclicWreath p 1` is abelian, so its center is `⊤`. -/
theorem center_iteratedCyclicWreath_one (p : ℕ) [NeZero p] :
    Subgroup.center (iteratedCyclicWreath p 1) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [Subgroup.mem_center_iff]
  intro g
  apply (iteratedCyclicWreathOneMulEquiv p).injective
  rw [map_mul, map_mul]
  exact mul_comm _ _

/-- At depth `1`, the center of `iteratedCyclicWreath p 1` is isomorphic to
`Multiplicative (ZMod p)`. -/
noncomputable def centerIteratedCyclicWreathOneMulEquiv (p : ℕ) [NeZero p] :
    Subgroup.center (iteratedCyclicWreath p 1) ≃* Multiplicative (ZMod p) :=
  (Subgroup.topEquiv.symm.trans
    (MulEquiv.subgroupCongr (center_iteratedCyclicWreath_one p).symm)).symm.trans
    (iteratedCyclicWreathOneMulEquiv p)

/-- Evaluating `centerIteratedCyclicWreathOneMulEquiv p` matches `iteratedCyclicWreathOneMulEquiv p`
on the underlying element. -/
@[simp]
theorem centerIteratedCyclicWreathOneMulEquiv_apply (p : ℕ) [NeZero p]
    (w : Subgroup.center (iteratedCyclicWreath p 1)) :
    centerIteratedCyclicWreathOneMulEquiv p w = iteratedCyclicWreathOneMulEquiv p w.1 := by
  rfl

/-- For prime `p` and `1 ≤ n`, `iteratedCyclicWreath p n` is nontrivial. -/
theorem nontrivial_iteratedCyclicWreath (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (iteratedCyclicWreath p n) := by
  apply Fintype.one_lt_card_iff_nontrivial.mp
  rw [card_iteratedCyclicWreath_geom_sum]
  have hsum : 1 ≤ ∑ k ∈ Finset.range n, p ^ k := by
    calc
      1 = p ^ 0 := (pow_zero p).symm
      _ ≤ ∑ k ∈ Finset.range n, p ^ k :=
        Finset.single_le_sum (f := fun k ↦ p ^ k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hn)
  exact lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)

private def wreathDiagHom (D Q X : Type*) [Group D] [Group Q] [MulAction Q X] :
    D →* TauCeti.PermutationWreathProduct D Q X where
  toFun d := SemidirectProduct.inl fun _ ↦ d
  map_one' := SemidirectProduct.ext (funext fun _ ↦ rfl) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ ↦ rfl) (by simp)

private lemma wreathDiagHom_injective {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    [Nonempty X] :
    Function.Injective (wreathDiagHom D Q X) := by
  intro a b h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 := congrArg (fun w : TauCeti.PermutationWreathProduct D Q X ↦ w.left x₀) h
  simpa [wreathDiagHom] using h1

/-- **Center Characterization Step**: for any nontrivial group `D` and prime `p`, an element `w`
lies in the center of `PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)` if and only
if `w.right = 1` and `w.left` is a constant function valued in `Subgroup.center D`. -/
theorem mem_center_permWreath_zmod_iff {D : Type*} [Group D] [Nontrivial D]
    (p : ℕ) [hp : Fact p.Prime]
    (w : TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) :
    w ∈ Subgroup.center (TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) ↔
      w.right = 1 ∧ ∃ d ∈ Subgroup.center D, w.left = fun _ ↦ d := by
  classical
  let W := TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
  constructor
  · intro hw
    rw [Subgroup.mem_center_iff] at hw
    -- Step 1: A central element has trivial top component (`w.right = 1`), tested against a
    -- single-coordinate element supported at `0 : ZMod p`.
    have hright : w.right = 1 := by
      by_contra hr
      obtain ⟨d₀, hd₀⟩ := exists_ne (1 : D)
      let u : W := SemidirectProduct.inl (Pi.mulSingle (0 : ZMod p) d₀)
      let x₀ : ZMod p := w.right • (0 : ZMod p)
      have hx₀ : x₀ ≠ 0 := by
        intro h0
        apply hr
        apply Multiplicative.toAdd.injective
        have h0' : w.right.toAdd + (0 : ZMod p) = 0 := h0
        simpa using h0'
      have hcomm := congrArg (fun z : W ↦ z.left x₀) (hw u)
      have hl : (u * w).left x₀ = w.left x₀ := by
        rw [TauCeti.PermutationWreathProduct.mul_left]
        have hu0 : u.right = 1 := rfl
        have hsing : u.left x₀ = 1 :=
          Pi.mulSingle_eq_of_ne (M := fun _ : ZMod p ↦ D) hx₀ d₀
        rw [hu0, inv_one, one_smul, hsing, one_mul]
      have hrr : (w * u).left x₀ = w.left x₀ * d₀ := by
        rw [TauCeti.PermutationWreathProduct.mul_left]
        have hinv : w.right⁻¹ • x₀ = (0 : ZMod p) := inv_smul_smul w.right (0 : ZMod p)
        have hsing : u.left (w.right⁻¹ • x₀) = d₀ := by
          rw [hinv]
          exact Pi.mulSingle_eq_same (M := fun _ : ZMod p ↦ D) (0 : ZMod p) d₀
        rw [hsing]
      rw [hl, hrr] at hcomm
      exact hd₀ (mul_left_cancel (hcomm.symm.trans (mul_one (w.left x₀)).symm))
    -- Step 2: Commutation with top-group shifts forces `w.left` to be constant.
    have hconst : ∀ x : ZMod p, w.left x = w.left 0 := by
      intro x
      let v : W := SemidirectProduct.inr (Multiplicative.ofAdd x)
      have hcomm := congrArg (fun z : W ↦ z.left x) (hw v)
      have hl : (v * w).left x = w.left 0 := by
        rw [TauCeti.PermutationWreathProduct.mul_left]
        have hv1 : v.left x = 1 := rfl
        have hsm : v.right⁻¹ • x = (0 : ZMod p) := by
          change (Multiplicative.ofAdd x)⁻¹.toAdd + x = 0
          rw [toAdd_inv, toAdd_ofAdd]
          ring
        rw [hv1, one_mul, hsm]
      have hrr : (w * v).left x = w.left x := by
        rw [TauCeti.PermutationWreathProduct.mul_left]
        have hv1 : v.left (w.right⁻¹ • x) = 1 := rfl
        rw [hv1, mul_one]
      rw [hl, hrr] at hcomm
      exact hcomm.symm
    -- Step 3: Commutation with diagonal base elements places `w.left 0` in `Subgroup.center D`.
    refine ⟨hright, w.left 0, Subgroup.mem_center_iff.mpr fun a ↦ ?_, funext hconst⟩
    have hcomm := congrArg (fun z : W ↦ z.left 0)
      (hw (wreathDiagHom D (Multiplicative (ZMod p)) (ZMod p) a))
    simpa [wreathDiagHom, TauCeti.PermutationWreathProduct.mul_left, hright] using hcomm
  · -- Step 4: Conversely, every central diagonal element commutes with all wreath elements.
    rintro ⟨hr, d, hd, hl⟩
    have hw_diag : wreathDiagHom D (Multiplicative (ZMod p)) (ZMod p) d = w :=
      SemidirectProduct.ext (funext fun x ↦ (congrFun hl x).symm) hr.symm
    rw [← hw_diag, Subgroup.mem_center_iff]
    intro g
    apply SemidirectProduct.ext
    · funext x
      rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left]
      have hdl : (wreathDiagHom D (Multiplicative (ZMod p)) (ZMod p) d).left = fun _ ↦ d := rfl
      have hdr : (wreathDiagHom D (Multiplicative (ZMod p)) (ZMod p) d).right = 1 := rfl
      rw [hdl, hdr, inv_one, one_smul]
      dsimp only
      exact Subgroup.mem_center_iff.mp hd (g.left x)
    · simp [wreathDiagHom]

private lemma center_permWreath_zmod_eq_map {D : Type*} [Group D] [Nontrivial D]
    (p : ℕ) [Fact p.Prime] :
    Subgroup.center (TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) =
      (Subgroup.center D).map (wreathDiagHom D (Multiplicative (ZMod p)) (ZMod p)) := by
  ext w
  rw [mem_center_permWreath_zmod_iff p w]
  constructor
  · rintro ⟨hr, d, hd, hl⟩
    exact ⟨d, hd, SemidirectProduct.ext (funext fun x ↦ (congrFun hl x).symm) hr.symm⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨rfl, d, hd, rfl⟩

/-- For every prime `p` and `1 ≤ n`, the center of `iteratedCyclicWreath p n` is isomorphic to
`Multiplicative (ZMod p)`. -/
theorem nonempty_center_iteratedCyclicWreath_mulEquiv (p : ℕ) [Fact p.Prime] :
    ∀ {n : ℕ}, 1 ≤ n →
      Nonempty (Subgroup.center (iteratedCyclicWreath p n) ≃* Multiplicative (ZMod p))
  | 0, hn => (Nat.not_succ_le_zero 0 hn).elim
  | 1, _ => ⟨centerIteratedCyclicWreathOneMulEquiv p⟩
  | k + 2, _ => by
    obtain ⟨ih⟩ := nonempty_center_iteratedCyclicWreath_mulEquiv p (n := k + 1) (by omega)
    have : Nontrivial (iteratedCyclicWreath p (k + 1)) :=
      nontrivial_iteratedCyclicWreath p (by omega)
    have hcen := center_permWreath_zmod_eq_map (D := iteratedCyclicWreath p (k + 1)) p
    have hinj : Function.Injective
        (wreathDiagHom (iteratedCyclicWreath p (k + 1)) (Multiplicative (ZMod p)) (ZMod p)) :=
      wreathDiagHom_injective
    let eStep : Subgroup.center (iteratedCyclicWreath p (k + 1)) ≃*
        Subgroup.center (iteratedCyclicWreath p (k + 2)) :=
      ((Subgroup.equivMapOfInjective (Subgroup.center (iteratedCyclicWreath p (k + 1)))
        (wreathDiagHom _ _ _) hinj).trans
        (MulEquiv.subgroupCongr hcen.symm))
    exact ⟨eStep.symm.trans ih⟩

/-- **Exact Center Theorem for Iterated Cyclic Wreath Products**: for every prime `p` and depth
`1 ≤ n`, the center of `iteratedCyclicWreath p n` has order `p`. -/
theorem card_center_iteratedCyclicWreath (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (Subgroup.center (iteratedCyclicWreath p n)) = p := by
  obtain ⟨e⟩ := nonempty_center_iteratedCyclicWreath_mulEquiv p hn
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For every prime `p` and depth `1 ≤ n`, the center of `iteratedCyclicWreath p n` is cyclic of
order `p`. -/
theorem isCyclic_center_iteratedCyclicWreath (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    IsCyclic (Subgroup.center (iteratedCyclicWreath p n)) :=
  isCyclic_of_prime_card (card_center_iteratedCyclicWreath p hn)

/-- Sharpness of `1 ≤ n` in `card_center_iteratedCyclicWreath`: at `n = 0`, the center of
`iteratedCyclicWreath p 0 = PUnit` has cardinality `1`. -/
theorem card_center_iteratedCyclicWreath_zero (p : ℕ) [NeZero p] :
    Nat.card (Subgroup.center (iteratedCyclicWreath p 0)) = 1 := by
  have hsub : Subsingleton (iteratedCyclicWreath p 0) := by
    rw [iteratedCyclicWreath_zero]
    infer_instance
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

/-- **Kaloujnine's Iterated-Wreath Sylow `p`-Subgroup Theorem for `Sym(p^n)`**: for every finite
type `α` of cardinality `p ^ n` (`p` prime) and every Sylow `p`-subgroup
`P : Sylow p (Equiv.Perm α)`:
1. `P` is isomorphic to `iteratedCyclicWreath p n`,
2. `Nat.card P = p ^ ((p ^ n - 1) / (p - 1))`,
3. `(p - 1) * padicValNat p (Nat.card (Equiv.Perm α)) = p ^ n - 1`,
4. for `1 ≤ n`, `P` has nilpotency class `p ^ (n - 1)` and both `Subgroup.center P` and
   `Subgroup.center (iteratedCyclicWreath p n)` have exact order `p`. -/
theorem iteratedWreathZp_isSylowP_ofSymmetricPpow
    {α : Type*} [Finite α] {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
    (hα : Nat.card α = p ^ n) (P : Sylow p (Equiv.Perm α)) :
    Nonempty (P ≃* iteratedCyclicWreath p n) ∧
      Nat.card P = p ^ ((p ^ n - 1) / (p - 1)) ∧
      (p - 1) * padicValNat p (Nat.card (Equiv.Perm α)) = p ^ n - 1 ∧
      (1 ≤ n → Group.nilpotencyClass P = p ^ (n - 1) ∧
        Nat.card (Subgroup.center P) = p ∧
        Nat.card (Subgroup.center (iteratedCyclicWreath p n)) = p) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨e⟩ := nonempty_mulEquiv_iteratedCyclicWreath_of_sylow_perm hα P
  have hcardP : Nat.card P = p ^ ((p ^ n - 1) / (p - 1)) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      (card_iteratedCyclicWreath p hp2 n).2.2]
  have hdigits : (Nat.digits p (p ^ n)).sum = 1 := by
    rw [show p ^ n = p ^ n * 1 from (mul_one _).symm,
      Nat.digits_base_pow_mul hp.out.one_lt zero_lt_one,
      Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt, List.sum_append, List.sum_replicate,
      smul_zero, zero_add, List.sum_singleton]
  have hval : (p - 1) * padicValNat p (Nat.card (Equiv.Perm α)) = p ^ n - 1 := by
    rw [Nat.card_perm, hα, sub_one_mul_padicValNat_factorial_eq p (p ^ n), hdigits]
  refine ⟨⟨e⟩, hcardP, hval, fun hn ↦ ?_⟩
  have hcen_W : Nat.card (Subgroup.center (iteratedCyclicWreath p n)) = p :=
    card_center_iteratedCyclicWreath p hn
  have hcen_P : Nat.card (Subgroup.center P) = p := by
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv, hcen_W]
  exact ⟨nilpotencyClass_sylow_perm_pow hn hα P, hcen_P, hcen_W⟩

/-- Specialization of `iteratedWreathZp_isSylowP_ofSymmetricPpow` to the explicit block-product
Sylow `p`-subgroup `sylowWreath p (p ^ n)` of `Equiv.Perm (Fin (p ^ n))`. -/
theorem sylowWreath_p_pow_spec (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Nonempty (sylowWreath p (p ^ n) ≃* iteratedCyclicWreath p n) ∧
      Nat.card (sylowWreath p (p ^ n)) = p ^ ((p ^ n - 1) / (p - 1)) ∧
      (1 ≤ n → Group.nilpotencyClass (sylowWreath p (p ^ n)) = p ^ (n - 1) ∧
        Nat.card (Subgroup.center (sylowWreath p (p ^ n))) = p) := by
  have hα : Nat.card (Fin (p ^ n)) = p ^ n := Nat.card_fin (p ^ n)
  obtain ⟨he, hcard, _, hrest⟩ :=
    iteratedWreathZp_isSylowP_ofSymmetricPpow hα (sylowWreath p (p ^ n))
  exact ⟨he, hcard, fun hn ↦ ⟨(hrest hn).1, (hrest hn).2.1⟩⟩

end IteratedWreathCenterAndSylow

/-! ### 3. Gruenberg's Residual Finiteness Criterion (1957) -/

section GruenbergResidualFiniteness

private lemma residuallyFinite_of_injective_hom {G : Type*} {H : Type*} [Group G] [Group H]
    [Group.ResiduallyFinite H] {f : G →* H} (hf : Function.Injective f) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro g hg
  exact hf ((Group.eq_one_of_forall_finiteIndexNormalSubgroup (f g) fun K ↦
    hg (K.comap f)).trans (map_one f).symm)

private lemma exists_finiteIndex_subgroup_notMem_of_right_ne_one
    {B Γ : Type*} [Group B] [Group Γ] [Group.ResiduallyFinite Γ] {φ : Γ →* MulAut B}
    {w : SemidirectProduct B Γ φ} (hr : w.right ≠ 1) :
    ∃ K : Subgroup (SemidirectProduct B Γ φ), K.FiniteIndex ∧ w ∉ K := by
  obtain ⟨K, hrK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem w.right hr
  let π : SemidirectProduct B Γ φ →* Γ ⧸ K.toSubgroup :=
    (QuotientGroup.mk' K.toSubgroup).comp SemidirectProduct.rightHom
  have : Finite (Γ ⧸ K.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨π.ker, Subgroup.finiteIndex_ker π, fun hker ↦ hrK ?_⟩
  exact (QuotientGroup.eq_one_iff w.right).mp (MonoidHom.mem_ker.mp hker)

/-- **Residual Finiteness of Finite-Index Permutation Wreath Products**: for any finite index
type `I`, if `A` and `Γ` are residually finite, then `TauCeti.PermutationWreathProduct A Γ I`
is residually finite. -/
theorem permWreathProduct_residuallyFinite_of_finite
    {A : Type u} {Γ : Type v} {I : Type w} [Group A] [Group Γ] [MulAction Γ I]
    [Finite I] [Group.ResiduallyFinite A] [Group.ResiduallyFinite Γ] :
    Group.ResiduallyFinite (TauCeti.PermutationWreathProduct A Γ I) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro w hw
  by_cases hr : w.right = 1
  · have hl : w.left ≠ 1 := fun h1 ↦ hw (SemidirectProduct.ext h1 hr)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, w.left i₀ ≠ 1 := by
      by_contra! hall
      exact hl (funext hall)
    obtain ⟨M, hi₀M⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (w.left i₀) hi₀
    let Q := A ⧸ M.toSubgroup
    have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (TauCeti.WreathProduct Q I) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    let π : A →* Q := QuotientGroup.mk' M.toSubgroup
    let Φ : TauCeti.PermutationWreathProduct A Γ I →* TauCeti.WreathProduct Q I :=
      SemidirectProduct.map (MonoidHom.piMap fun _ ↦ π) (MulAction.toPermHom Γ I) fun γ ↦ by
        ext f i
        change π (f (γ⁻¹ • i)) = π (f ((MulAction.toPermHom Γ I γ)⁻¹ • i))
        rw [← map_inv (MulAction.toPermHom Γ I) γ]
        rfl
    refine ⟨Φ.ker, Subgroup.finiteIndex_ker Φ, fun hker ↦ hi₀M ?_⟩
    have h1 : Φ w = 1 := MonoidHom.mem_ker.mp hker
    have hl1 : (Φ w).left i₀ = 1 := congrArg (fun z : TauCeti.WreathProduct Q I ↦ z.left i₀) h1
    change π (w.left i₀) = 1 at hl1
    exact (QuotientGroup.eq_one_iff (w.left i₀)).mp hl1
  · exact exists_finiteIndex_subgroup_notMem_of_right_ne_one hr

/-- **Residual Finiteness of Finite-Index Restricted Wreath Products**: for any finite index type
`I`, if `A` and `Γ` are residually finite, then `RestrictedWreathProduct A Γ I` is residually
finite. -/
theorem restrictedWreathProduct_residuallyFinite_of_finite
    {A : Type u} {Γ : Type v} {I : Type w} [Group A] [Group Γ] [MulAction Γ I]
    [Finite I] [Group.ResiduallyFinite A] [Group.ResiduallyFinite Γ] :
    Group.ResiduallyFinite (RestrictedWreathProduct A Γ I) := by
  have : Group.ResiduallyFinite (TauCeti.PermutationWreathProduct A Γ I) :=
    permWreathProduct_residuallyFinite_of_finite
  exact residuallyFinite_of_injective_hom
    (f := (RestrictedWreathProduct.equivPermutationWreathProduct
      (A := A) (Γ := Γ) (I := I)).toMonoidHom)
    (RestrictedWreathProduct.equivPermutationWreathProduct
      (A := A) (Γ := Γ) (I := I)).injective

/-- If `RestrictedWreathProduct A Γ I` is residually finite and `I` is nonempty, then `A` is
residually finite. -/
theorem residuallyFinite_base_of_restrictedWreathProduct
    {A : Type u} {Γ : Type v} {I : Type w} [Group A] [Group Γ] [MulAction Γ I]
    [Nonempty I] [Group.ResiduallyFinite (RestrictedWreathProduct A Γ I)] :
    Group.ResiduallyFinite A := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact residuallyFinite_of_injective_hom
    (RestrictedWreathProduct.single_injective (A := A) (Γ := Γ) i₀)

/-- If `RestrictedWreathProduct A Γ I` is residually finite, then `Γ` is residually finite. -/
theorem residuallyFinite_top_of_restrictedWreathProduct
    {A : Type u} {Γ : Type v} {I : Type w} [Group A] [Group Γ] [MulAction Γ I]
    [Group.ResiduallyFinite (RestrictedWreathProduct A Γ I)] :
    Group.ResiduallyFinite Γ :=
  residuallyFinite_of_injective_hom
    (f := (SemidirectProduct.inr : Γ →* RestrictedWreathProduct A Γ I))
    SemidirectProduct.inr_injective

/-- **Gruenberg Non-Residual-Finiteness Lemma**: if `H` is infinite and `A` is nonabelian, then
`StandardRestrictedWreathProduct A H` is not residually finite. -/
theorem not_residuallyFinite_standardWreath_of_infinite_nonabelian
    {A : Type u} {H : Type v} [Group A] [Group H] [Infinite H]
    (hnonab : ∃ a b : A, a * b ≠ b * a) :
    ¬ Group.ResiduallyFinite (StandardRestrictedWreathProduct A H) := by
  intro _
  -- Step 1: Pick a nontrivial commutator `c = a * b * a⁻¹ * b⁻¹` in `A` and separate
  -- `single 1 c` in a finite quotient `W ⧸ N`.
  obtain ⟨a, b, hab⟩ := hnonab
  let c : A := a * b * a⁻¹ * b⁻¹
  have hc : c ≠ 1 := by
    intro h1
    apply hab
    calc
      a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [show a * b * a⁻¹ * b⁻¹ = c from rfl, h1]
      _ = b * a := one_mul _
  have hw_ne : RestrictedWreathProduct.single (A := A) (Γ := H) (1 : H) c ≠ 1 := by
    simpa [RestrictedWreathProduct.single_eq_one_iff] using hc
  obtain ⟨N, hwN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hw_ne
  let W := StandardRestrictedWreathProduct A H
  let π : W →* W ⧸ N.toSubgroup := QuotientGroup.mk' N.toSubgroup
  have : Finite (W ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  -- Step 2: By pigeonhole on the infinite group `H`, find `h ≠ 1` with `π (inr h) = 1`.
  have hnotinj : ¬ Function.Injective (π.comp (SemidirectProduct.inr : H →* W)) :=
    not_injective_infinite_finite _
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨h₁, h₂, heq, hne⟩ := hnotinj
  let h : H := h₁⁻¹ * h₂
  have hh_ne : h ≠ 1 := by
    intro h1
    exact hne (eq_of_inv_mul_eq_one h1)
  have hπ_inr : π (SemidirectProduct.inr h) = 1 := by
    change π (SemidirectProduct.inr (h₁⁻¹ * h₂)) = 1
    rw [map_mul, map_inv, map_mul, map_inv]
    have h12 : π (SemidirectProduct.inr h₁) = π (SemidirectProduct.inr h₂) := heq
    rw [h12, inv_mul_cancel]
  -- Step 3: Conjugate `single 1 b` by `inr h` to identify `π (single h b) = π (single 1 b)`,
  -- forcing `π (single 1 c) = [π (single 1 a), π (single h b)] = 1`.
  have hconj : π (RestrictedWreathProduct.single h b) =
      π (RestrictedWreathProduct.single (1 : H) b) := by
    have hsh : (SemidirectProduct.inr h * RestrictedWreathProduct.single (1 : H) b *
        (SemidirectProduct.inr h)⁻¹ : W) = RestrictedWreathProduct.single h b := by
      have h0 := RestrictedWreathProduct.inr_conj_single (A := A) h (1 : H) b
      rwa [smul_eq_mul, mul_one] at h0
    rw [← hsh, map_mul, map_mul, map_inv, hπ_inr, one_mul, inv_one, mul_one]
  have hcomm : Commute (RestrictedWreathProduct.single (A := A) (Γ := H) 1 a)
      (RestrictedWreathProduct.single h b) :=
    RestrictedWreathProduct.commute_single_of_ne hh_ne.symm a b
  have hcomm_pi : π (RestrictedWreathProduct.single (1 : H) c) = 1 := by
    have hc_eq : RestrictedWreathProduct.single (A := A) (Γ := H) (1 : H) c =
        RestrictedWreathProduct.single 1 a * RestrictedWreathProduct.single 1 b *
          (RestrictedWreathProduct.single 1 a)⁻¹ * (RestrictedWreathProduct.single 1 b)⁻¹ := by
      simp only [c, map_mul, map_inv]
    calc
      π (RestrictedWreathProduct.single (1 : H) c)
          = π (RestrictedWreathProduct.single 1 a) * π (RestrictedWreathProduct.single 1 b) *
              (π (RestrictedWreathProduct.single 1 a))⁻¹ *
              (π (RestrictedWreathProduct.single 1 b))⁻¹ := by
            simp only [hc_eq, map_mul, map_inv]
      _ = π (RestrictedWreathProduct.single 1 a) * π (RestrictedWreathProduct.single h b) *
            (π (RestrictedWreathProduct.single 1 a))⁻¹ *
            (π (RestrictedWreathProduct.single h b))⁻¹ := by
          rw [hconj]
      _ = π (RestrictedWreathProduct.single 1 a * RestrictedWreathProduct.single h b *
            (RestrictedWreathProduct.single 1 a)⁻¹ *
            (RestrictedWreathProduct.single h b)⁻¹) := by
          simp only [map_mul, map_inv]
      _ = π 1 := by
          congr 1
          rw [hcomm.eq]
          group
      _ = 1 := map_one π
  exact hwN ((QuotientGroup.eq_one_iff _).mp hcomm_pi)

private lemma exists_finiteIndexNormalSubgroup_sep_finset
    {H : Type*} [Group H] [Group.ResiduallyFinite H] (S : Finset H) (h₀ : H) :
    ∃ K : FiniteIndexNormalSubgroup H,
      ∀ s ∈ S, s ≠ h₀ →
        (QuotientGroup.mk' K.toSubgroup s) ≠ QuotientGroup.mk' K.toSubgroup h₀ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, fun s hs _ ↦ (Finset.notMem_empty s hs).elim⟩
  | insert a T ha ih =>
    obtain ⟨KT, hKT⟩ := ih
    by_cases ha0 : a = h₀
    · refine ⟨KT, fun s hs hs0 ↦ ?_⟩
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · exact (hs0 ha0).elim
      · exact hKT s hsT hs0
    · obtain ⟨Ka, hKa⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite a h₀ ha0
      refine ⟨Ka ⊓ KT, fun s hs hs0 hq ↦ ?_⟩
      have hmem : s⁻¹ * h₀ ∈ (Ka ⊓ KT).toSubgroup := QuotientGroup.eq.mp hq
      have hmem_a : s⁻¹ * h₀ ∈ Ka.toSubgroup := hmem.1
      have hmem_T : s⁻¹ * h₀ ∈ KT.toSubgroup := hmem.2
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · exact hKa (QuotientGroup.eq.mpr hmem_a)
      · exact hKT s hsT hs0 (QuotientGroup.eq.mpr hmem_T)

private lemma left_noncommProd_single_eq_one_of_ne
    {H Q Hbar : Type*} [Group Q] [Group Hbar] {T : Finset H} {πH : H → Hbar} {v : H → Q}
    {x₀ : Hbar} (hx₀ : ∀ s ∈ T, πH s ≠ x₀)
    (comm : (T : Set H).Pairwise
      (Commute on fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (v s))) :
    ((T.noncommProd (fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (v s)) comm).left :
        Hbar → Q) x₀ = 1 ∧
      (T.noncommProd (fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (v s))
          comm).right =
        1 := by
  refine Finset.noncommProd_induction T
    (fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (v s)) comm
    (fun z : StandardRestrictedWreathProduct Q Hbar ↦ (z.left : Hbar → Q) x₀ = 1 ∧ z.right = 1)
    ?_ ⟨rfl, rfl⟩ fun s hs ↦ ?_
  · rintro z₁ z₂ ⟨hz1l, hz1r⟩ ⟨hz2l, hz2r⟩
    refine ⟨?_, by simp [hz1r, hz2r]⟩
    rw [RestrictedWreathProduct.mul_left_apply, hz1r, inv_one, one_smul, hz1l, hz2l, mul_one]
  · refine ⟨?_, RestrictedWreathProduct.right_single (πH s) (v s)⟩
    rw [RestrictedWreathProduct.left_single]
    exact RestrictedBase.single_apply_of_ne (Ne.symm (hx₀ s hs)) (v s)

/-- **Gruenberg Sufficiency for Abelian Base**: if `A` is abelian and both `A` and `H` are
residually finite, then `StandardRestrictedWreathProduct A H` is residually finite. -/
theorem standardRestrictedWreathProduct_residuallyFinite_of_comm
    {A : Type u} {H : Type v} [Group A] [Group H]
    [Group.ResiduallyFinite A] [Group.ResiduallyFinite H]
    (hcommA : ∀ a b : A, a * b = b * a) :
    Group.ResiduallyFinite (StandardRestrictedWreathProduct A H) := by
  classical
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro w hw
  by_cases hr : w.right = 1
  · -- Step 1: Locate a support coordinate `h₀` where `(w.left : H → A) h₀ ≠ 1`, choose a finite
    -- quotient `Q = A ⧸ M` separating it, and a finite quotient `Hbar = H ⧸ K` separating `h₀`
    -- from `w.left.support \ {h₀}`.
    have hl : w.left ≠ 1 := fun h1 ↦ hw (SemidirectProduct.ext h1 hr)
    obtain ⟨h₀, hh₀⟩ :=
      Finset.nonempty_iff_ne_empty.mpr (RestrictedBase.support_eq_empty_iff.not.mpr hl)
    have hval0 : (w.left : H → A) h₀ ≠ 1 := RestrictedBase.mem_support_iff.mp hh₀
    obtain ⟨M, hM⟩ := Group.exists_finiteIndexNormalSubgroup_notMem ((w.left : H → A) h₀) hval0
    let Q := A ⧸ M.toSubgroup
    have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
    let πA : A →* Q := QuotientGroup.mk' M.toSubgroup
    obtain ⟨K, hK⟩ := exists_finiteIndexNormalSubgroup_sep_finset w.left.support h₀
    let Hbar := H ⧸ K.toSubgroup
    have : Finite Hbar := Subgroup.finite_quotient_of_finiteIndex
    let πH : H →* Hbar := QuotientGroup.mk' K.toSubgroup
    -- Step 2: Using commutativity of `A`, assemble a homomorphism into the finite wreath product
    -- `StandardRestrictedWreathProduct Q Hbar`.
    let φ : H → A →* StandardRestrictedWreathProduct Q Hbar :=
      fun h ↦ (RestrictedWreathProduct.single (πH h)).comp πA
    let ψ : H →* StandardRestrictedWreathProduct Q Hbar := SemidirectProduct.inr.comp πH
    have hpw : ∀ ⦃h₁ h₂ : H⦄, h₁ ≠ h₂ → ∀ a b : A, Commute (φ h₁ a) (φ h₂ b) := by
      intro h₁ h₂ _ a b
      by_cases hpi : πH h₁ = πH h₂
      · dsimp only [φ]
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hpi]
        have hc : Commute (πA a) (πA b) := by
          rw [commute_iff_eq, ← map_mul, ← map_mul, hcommA a b]
        exact hc.map (RestrictedWreathProduct.single (πH h₂))
      · exact RestrictedWreathProduct.commute_single_of_ne hpi (πA a) (πA b)
    have heq : ∀ (γ h : H) (a : A), ψ γ * φ h a * (ψ γ)⁻¹ = φ (γ • h) a := by
      intro γ h a
      simp [φ, ψ, RestrictedWreathProduct.inr_conj_single, smul_eq_mul, map_mul]
    let Φ : StandardRestrictedWreathProduct A H →* StandardRestrictedWreathProduct Q Hbar :=
      (RestrictedWreathProduct.homEquiv (StandardRestrictedWreathProduct Q Hbar)).symm
        ⟨(φ, ψ), ⟨hpw, heq⟩⟩
    have : Finite (StandardRestrictedWreathProduct Q Hbar) := inferInstance
    -- Step 3: Evaluating `(Φ w).left` at `πH h₀` recovers `πA ((w.left : H → A) h₀) ≠ 1`.
    refine ⟨Φ.ker, Subgroup.finiteIndex_ker Φ, fun hker ↦ hM ?_⟩
    have hΦ1 : Φ w = 1 := MonoidHom.mem_ker.mp hker
    have hprod : Φ w = w.left.support.noncommProd
        (fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (πA ((w.left : H → A) s)))
        (fun _ _ _ _ hij ↦ hpw hij _ _) := by
      rw [RestrictedWreathProduct.homEquiv_symm_apply]
      have hψ1 : ψ w.right = 1 := by simp [ψ, hr]
      simp only [hψ1, mul_one]
      rfl
    let T := w.left.support.erase h₀
    have hcommT : (T : Set H).Pairwise
        (Commute on fun s ↦
          RestrictedWreathProduct.single (Γ := Hbar) (πH s) (πA ((w.left : H → A) s))) :=
      fun _ _ _ _ hij ↦ hpw hij _ _
    have hmul := Finset.mul_noncommProd_erase w.left.support hh₀
      (fun s ↦ RestrictedWreathProduct.single (Γ := Hbar) (πH s) (πA ((w.left : H → A) s)))
      (fun _ _ _ _ hij ↦ hpw hij _ _) hcommT
    have hrest := left_noncommProd_single_eq_one_of_ne (T := T)
      (πH := fun s ↦ πH s) (v := fun s ↦ πA ((w.left : H → A) s)) (x₀ := πH h₀)
      (fun s hs ↦ hK s (Finset.erase_subset h₀ _ hs) (Finset.ne_of_mem_erase hs)) hcommT
    have heval : ((Φ w).left : Hbar → Q) (πH h₀) = πA ((w.left : H → A) h₀) := by
      rw [hprod, ← hmul, RestrictedWreathProduct.mul_left_apply,
        RestrictedWreathProduct.right_single, inv_one, one_smul,
        RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self, hrest.1, mul_one]
    have hq1 : πA ((w.left : H → A) h₀) = 1 := by
      rw [← heval, hΦ1]
      rfl
    exact (QuotientGroup.eq_one_iff ((w.left : H → A) h₀)).mp hq1
  · exact exists_finiteIndex_subgroup_notMem_of_right_ne_one hr

/-- **Gruenberg's Residual Finiteness Criterion (1957)**: for any groups `A` and `H`,
`StandardRestrictedWreathProduct A H` is residually finite if and only if both `A` and `H` are
residually finite and either `H` is finite or `A` is abelian. -/
theorem lamplighterWreath_residualFiniteness_crit
    {A : Type u} {H : Type v} [Group A] [Group H] :
    Group.ResiduallyFinite (StandardRestrictedWreathProduct A H) ↔
      Group.ResiduallyFinite A ∧ Group.ResiduallyFinite H ∧
        (Finite H ∨ ∀ a b : A, a * b = b * a) := by
  constructor
  · intro hRF
    refine ⟨residuallyFinite_base_of_restrictedWreathProduct (A := A) (Γ := H) (I := H),
      residuallyFinite_top_of_restrictedWreathProduct (A := A) (Γ := H) (I := H), ?_⟩
    by_cases hfin : Finite H
    · exact .inl hfin
    · refine .inr ?_
      by_contra hnonab
      push Not at hnonab
      have : Infinite H := not_finite_iff_infinite.mp hfin
      exact not_residuallyFinite_standardWreath_of_infinite_nonabelian hnonab hRF
  · rintro ⟨hA, hH, hfin | hcomm⟩
    · exact restrictedWreathProduct_residuallyFinite_of_finite
    · exact standardRestrictedWreathProduct_residuallyFinite_of_comm hcomm

end GruenbergResidualFiniteness

/-! ### 4. Concrete Examples and Sharpness Bounds -/

section Examples

private theorem residuallyFinite_multiplicative_int :
    Group.ResiduallyFinite (Multiplicative ℤ) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro x hx
  let n : ℤ := Multiplicative.toAdd x
  have hn : n ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
  let M : ℕ := n.natAbs + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let φ : Multiplicative ℤ →* Multiplicative (ZMod M) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod M))
  have : Finite (Multiplicative (ZMod M)) :=
    Finite.of_equiv (ZMod M) Multiplicative.toAdd
  refine ⟨φ.ker, Subgroup.finiteIndex_ker φ, fun hker ↦ ?_⟩
  have hcast : (n : ZMod M) = 0 := Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp hker)
  have hdvd : (M : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n M).mp hcast
  have hle : M ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hdvd)
  omega

private theorem not_residuallyFinite_multiplicative_rat :
    ¬ Group.ResiduallyFinite (Multiplicative ℚ) := by
  intro _
  let g : Multiplicative ℚ := Multiplicative.ofAdd (1 : ℚ)
  have hg : g ≠ 1 := by
    intro h1
    have h0 : (1 : ℚ) = 0 := Multiplicative.ofAdd.injective h1
    norm_num at h0
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  have : Finite (Multiplicative ℚ ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  let m : ℕ := Nat.card (Multiplicative ℚ ⧸ N.toSubgroup)
  have hm_pos : 0 < m := Nat.card_pos
  let h : Multiplicative ℚ := Multiplicative.ofAdd ((1 : ℚ) / (m : ℚ))
  have hpow : h ^ m = g := by
    apply Multiplicative.toAdd.injective
    change m • ((1 : ℚ) / (m : ℚ)) = 1
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
  have hq : (g : Multiplicative ℚ ⧸ N.toSubgroup) = 1 := by
    rw [← hpow, QuotientGroup.mk_pow, pow_card_eq_one']
  exact hgN ((QuotientGroup.eq_one_iff g).mp hq)

/-- **Positive Lamplighter Theorem**: the standard lamplighter group `(ℤ/2ℤ) ≀ ℤ` is residually
finite. -/
theorem lamplighter_residuallyFinite :
    Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)) := by
  have : Group.ResiduallyFinite (Multiplicative (ZMod 2)) := inferInstance
  have : Group.ResiduallyFinite (Multiplicative ℤ) := residuallyFinite_multiplicative_int
  exact lamplighterWreath_residualFiniteness_crit.mpr
    ⟨inferInstance, inferInstance, .inr mul_comm⟩

/-- **Sharpness of Abelian Base**: `Equiv.Perm (Fin 3) ≀ ℤ` is not residually finite even though
both `Equiv.Perm (Fin 3)` and `Multiplicative ℤ` are residually finite. -/
theorem not_residuallyFinite_permFinThree_wreath_int :
    ¬ Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative ℤ)) := by
  intro hRF
  obtain ⟨_, _, hfin | hcomm⟩ := lamplighterWreath_residualFiniteness_crit.mp hRF
  · exact not_finite_iff_infinite.mpr (inferInstance : Infinite (Multiplicative ℤ)) hfin
  · have heq := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
    revert heq
    decide

/-- **Sharpness of Infinite Top Group**: over the finite top group `Multiplicative (ZMod 2)`,
`Equiv.Perm (Fin 3) ≀ (ℤ/2ℤ)` is residually finite despite the nonabelian base. -/
theorem residuallyFinite_permFinThree_wreath_zmodTwo :
    Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2))) :=
  lamplighterWreath_residualFiniteness_crit.mpr
    ⟨inferInstance, inferInstance, .inl inferInstance⟩

/-- **Sharpness of Residually Finite Base**: `(Multiplicative ℚ) ≀ (ℤ/2ℤ)` is not residually
finite even though `Multiplicative ℚ` is abelian and `Multiplicative (ZMod 2)` is finite. -/
theorem not_residuallyFinite_rat_wreath_zmodTwo :
    ¬ Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Multiplicative ℚ) (Multiplicative (ZMod 2))) := by
  intro hRF
  obtain ⟨hQ, _, _⟩ := lamplighterWreath_residualFiniteness_crit.mp hRF
  exact not_residuallyFinite_multiplicative_rat hQ

/-- **Sharpness of Residually Finite Top Group**: `(ℤ/2ℤ) ≀ (Multiplicative ℚ)` is not residually
finite. -/
theorem not_residuallyFinite_zmodTwo_wreath_rat :
    ¬ Group.ResiduallyFinite
      (StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℚ)) := by
  intro hRF
  obtain ⟨_, hQ, _⟩ := lamplighterWreath_residualFiniteness_crit.mp hRF
  exact not_residuallyFinite_multiplicative_rat hQ

-- Concrete Sylow `3`-subgroup check (`p = 3, n = 2`) in `Equiv.Perm (Fin 9)` and `n = 0` check.
example :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (∀ P : Sylow 3 (Equiv.Perm (Fin 9)),
      Nonempty (P ≃* iteratedCyclicWreath 3 2) ∧
        Nat.card P = 81 ∧
        Group.nilpotencyClass P = 3 ∧
        Nat.card (Subgroup.center P) = 3) ∧
      Nat.card (Subgroup.center (iteratedCyclicWreath 3 2)) = 3 ∧
      Nat.card (Subgroup.center (iteratedCyclicWreath 3 0)) = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h9 : Nat.card (Fin 9) = 3 ^ 2 := by
    rw [Nat.card_fin]
    norm_num
  refine ⟨fun P ↦ ?_, ?_, card_center_iteratedCyclicWreath_zero 3⟩
  · obtain ⟨he, hcard, _, hrest⟩ := iteratedWreathZp_isSylowP_ofSymmetricPpow h9 P
    obtain ⟨hcls, hcenP, _⟩ := hrest (by decide)
    have hcard81 : Nat.card P = 81 := by
      rw [hcard]
      norm_num
    have hcls3 : Group.nilpotencyClass P = 3 := by
      rw [hcls]
      norm_num
    exact ⟨he, hcard81, hcls3, hcenP⟩
  · exact card_center_iteratedCyclicWreath 3 (by decide)

private def quatFourToEight : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun x := QuaternionGroup.a (Multiplicative.toAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

private def quatEightToTwo : QuaternionGroup 2 →* Multiplicative (ZMod 2) where
  toFun
    | QuaternionGroup.a _ => 1
    | QuaternionGroup.xa _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · rfl
    · rfl
    · rfl
    · apply Multiplicative.toAdd.injective
      revert i j
      decide

private def quatEightExtension :
    GroupExtension (Multiplicative (ZMod 4)) (QuaternionGroup 2) (Multiplicative (ZMod 2)) where
  inl := quatFourToEight
  rightHom := quatEightToTwo
  inl_injective := by
    intro x y h
    exact Multiplicative.toAdd.injective (QuaternionGroup.a.inj h)
  range_inl_eq_ker_rightHom := by
    ext g
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    rcases g with i | i
    · constructor
      · intro _
        rfl
      · intro _
        exact ⟨Multiplicative.ofAdd i, rfl⟩
    · constructor
      · rintro ⟨x, hx⟩
        cases hx
      · intro h1
        exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  rightHom_surjective := by
    intro q
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd q) with h0 | h1
    · refine ⟨QuaternionGroup.a 0, ?_⟩
      apply Multiplicative.toAdd.injective
      exact h0.symm
    · refine ⟨QuaternionGroup.xa 0, ?_⟩
      apply Multiplicative.toAdd.injective
      exact h1.symm

-- Non-split `Q₈` Kaloujnine–Krasner check: `1 → ℤ/4ℤ → Q₈ → ℤ/2ℤ → 1` does not split yet
-- embeds into `(ℤ/4ℤ) ≀_{ℤ/2ℤ} (ℤ/2ℤ)` of order `32` and `StandardRestrictedWreathProduct`.
example :
    ∃ (E : Type) (_ : Group E)
      (S : GroupExtension (Multiplicative (ZMod 4)) E (Multiplicative (ZMod 2))),
      Nat.card E = 8 ∧
      (∃ x y : E, x * y ≠ y * x) ∧
      IsEmpty S.Splitting ∧
      (∃ φ : E →* TauCeti.PermutationWreathProduct (Multiplicative (ZMod 4))
          (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)),
        Function.Injective φ ∧
        SemidirectProduct.rightHom.comp φ = S.rightHom ∧
        Nat.card (TauCeti.PermutationWreathProduct (Multiplicative (ZMod 4))
          (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = 32) ∧
      (∃ ψ : E →* StandardRestrictedWreathProduct (Multiplicative (ZMod 4))
          (Multiplicative (ZMod 2)),
        Function.Injective ψ ∧
        SemidirectProduct.rightHom.comp ψ = S.rightHom) := by
  refine ⟨QuaternionGroup 2, inferInstance, quatEightExtension, ?_, ?_, ⟨fun s ↦ ?_⟩, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, ?_⟩
    rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
    intro h
    have h4 := QuaternionGroup.xa.inj h
    revert h4
    decide
  · have hsplit := s.rightHom_splitting (Multiplicative.ofAdd (1 : ZMod 2))
    have hsq : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← map_pow]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        apply Multiplicative.toAdd.injective
        decide
      rw [h2, map_one]
    cases hs : s (Multiplicative.ofAdd (1 : ZMod 2)) with
    | a i =>
      rw [hs] at hsplit
      have h0 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective hsplit
      revert h0
      decide
    | xa i =>
      rw [hs, QuaternionGroup.xa_sq] at hsq
      have h20 := QuaternionGroup.a.inj hsq
      revert h20
      decide
  · obtain ⟨hAll, _, _, _⟩ :=
      kaloujnineKrasner_extensionEmbeds_inWreath quatEightExtension
    obtain ⟨hinj, hcomp, _⟩ := hAll quatEightExtension.surjInvRightHom
    refine ⟨kaloujnineKrasnerOfSection quatEightExtension quatEightExtension.surjInvRightHom,
      hinj, hcomp, ?_⟩
    rw [TauCeti.PermutationWreathProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  · obtain ⟨_, _, _, hres⟩ := kaloujnineKrasner_extensionEmbeds_inWreath quatEightExtension
    exact hres

end Examples

end PaperLib.GroupTheory.WreathProduct
