/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Almost Direct Products, Central-Intersection Factorizations, and Levi Factors

This module develops binary and indexed almost direct products of subgroups of a group `G`,
modular and central-intersection factorizations of intermediate subgroups, retraction of unipotent
one-parameter generators, centralizing factor decompositions under a Levi decomposition, and
non-abelian coordinate factor witnesses on products of `AffineSemidirectGroup ℤˣ ℤ`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Subgroup.commProdSubgroup`, `PaperLib.Subgroup.commProdMulHom`,
  `PaperLib.Subgroup.commProdMulHomKerEquiv`: product subgroup `H₁ H₂ ≤ G`, multiplication
  homomorphism `H₁ × H₂ →* S`, and kernel isomorphism `ker(μ) ≃* H₁ ⊓ H₂` for elementwise
  commuting subgroups.
- `PaperLib.Subgroup.IsAlmostDirectProduct`, `PaperLib.Subgroup.IsIndexedAlmostDirectProduct`:
  binary and indexed almost direct products of subgroups.
- `PaperLib.Subgroup.fstFactorSubgroup`, `PaperLib.Subgroup.sndFactorSubgroup`,
  `PaperLib.Subgroup.twoFactorFamily`: coordinate factor subgroups and two-factor family on a
  product group `G₁ × G₂`.

## Main results

- `PaperLib.Subgroup.isAlmostDirectProduct_iff_surjective_and_finite_ker`,
  `PaperLib.MulEquiv.isAlmostDirectProduct_map_iff`,
  `PaperLib.MulEquiv.isIndexedAlmostDirectProduct_map_iff`: multiplication-homomorphism
  characterization and transport across multiplicative equivalences.
- `PaperLib.Subgroup.IsAlmostDirectProduct.normal_left`,
  `PaperLib.Subgroup.IsAlmostDirectProduct.normal_right`: normality of factors in an almost direct
  product of `⊤`.
- `PaperLib.Subgroup.IsAlmostDirectProduct.sup_inf_eq_of_le`,
  `PaperLib.Subgroup.IsAlmostDirectProduct.finite_inf_of_relIndex_ne_zero`,
  `PaperLib.Subgroup.IsAlmostDirectProduct.top_of_inf_le_center`,
  `PaperLib.Subgroup.IsAlmostDirectProduct.inf_left_of_inf_le_center`,
  `PaperLib.Subgroup.IsAlmostDirectProduct.inf_iSup_of_inf_le_center`,
  `PaperLib.Subgroup.finite_inf_sup_of_commute`,
  `PaperLib.Subgroup.IsIndexedAlmostDirectProduct.optionElim_inf`: modular and central-intersection
  subgroup factorizations and adjoining a finite central intersection factor.
- `PaperLib.Subgroup.isGeneratedByUnipotentOneParameterSubgroups_of_retraction`: descent of
  unipotent one-parameter generation along a subgroup retraction.
- `PaperLib.LeviDecomposition.almostDirectProduct_top_of_almostDirectProduct_levi`,
  `PaperLib.LeviDecomposition.normal_sup_unipotent_of_almostDirectProduct_levi`: centralizing
  factor decomposition `G = M (H U)` with `H U ◁ G` under a Levi decomposition `G = L ⋉ U`.
- `PaperLib.Subgroup.leviDecomposition_factors`,
  `PaperLib.Subgroup.isAlmostDirectProduct_factors`,
  `PaperLib.Subgroup.isIndexedAlmostDirectProduct_twoFactorFamily`,
  `PaperLib.Subgroup.exists_noncomm_isAlmostDirectProduct`,
  `PaperLib.Subgroup.exists_noncomm_not_isAlmostDirectProduct`,
  `PaperLib.Subgroup.exists_noncomm_isIndexedAlmostDirectProduct`,
  `PaperLib.Subgroup.exists_noncomm_not_isIndexedAlmostDirectProduct`: coordinate factor
  decompositions on `G₁ × G₂` and non-abelian witnesses on `AffineSemidirectGroup ℤˣ ℤ`.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 2–6,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  3, ISBN 1-85233-587-4, Zbl 1003.00001.

## Tags

almost direct product, subgroup join, Levi decomposition, centralizer, semidirect product
-/

public section

namespace PaperLib

section AlmostDirectProducts

variable {G G' : Type*} [Group G] [Group G']

namespace Subgroup

/-- If every element of $A$ and every element of $B$ commute with every element of $C$, then every
element of $A \sqcup B$ commutes with every element of $C$. -/
lemma commute_sup_left_of_commute {A B C : Subgroup G}
    (hAC : ∀ a ∈ A, ∀ c ∈ C, Commute a c) (hBC : ∀ b ∈ B, ∀ c ∈ C, Commute b c) :
    ∀ x ∈ A ⊔ B, ∀ c ∈ C, Commute x c := by
  intro x hx c hc
  have hle : A ⊔ B ≤ Subgroup.centralizer {c} :=
    sup_le (fun a ha ↦ Subgroup.mem_centralizer_singleton_iff.mpr (hAC a ha c hc).eq)
      (fun b hb ↦ Subgroup.mem_centralizer_singleton_iff.mpr (hBC b hb c hc).eq)
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle hx)

/-- If every element of $A$ commutes with every element of $B$ and with every element of $C$, then
every element of $A$ commutes with every element of $B \sqcup C$. -/
lemma commute_sup_right_of_commute {A B C : Subgroup G}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hAC : ∀ a ∈ A, ∀ c ∈ C, Commute a c) :
    ∀ a ∈ A, ∀ x ∈ B ⊔ C, Commute a x := by
  intro a ha x hx
  exact (commute_sup_left_of_commute
    (fun b hb a' ha' ↦ (hAB a' ha' b hb).symm)
    (fun c hc a' ha' ↦ (hAC a' ha' c hc).symm) x hx a ha).symm

/-- Given two elementwise commuting subgroups $H_1, H_2 \le G$, the product set $H_1 H_2$ forms a
subgroup of $G$. -/
@[expose]
def commProdSubgroup (H₁ H₂ : Subgroup G)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) : Subgroup G where
  carrier := {g : G | ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂}
  one_mem' := ⟨1, H₁.one_mem, 1, H₂.one_mem, (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    refine ⟨a₁ * b₁, H₁.mul_mem ha₁ hb₁, a₂ * b₂, H₂.mul_mem ha₂ hb₂, ?_⟩
    calc (a₁ * a₂) * (b₁ * b₂)
      _ = a₁ * (a₂ * b₁) * b₂ := by group
      _ = a₁ * (b₁ * a₂) * b₂ := by rw [(hcomm b₁ hb₁ a₂ ha₂).symm.eq]
      _ = (a₁ * b₁) * (a₂ * b₂) := by group
  inv_mem' := by
    rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨a₁⁻¹, H₁.inv_mem ha₁, a₂⁻¹, H₂.inv_mem ha₂, ?_⟩
    rw [mul_inv_rev, (hcomm a₁⁻¹ (H₁.inv_mem ha₁) a₂⁻¹ (H₂.inv_mem ha₂)).symm.eq]

/-- Carrier set characterization of `PaperLib.Subgroup.commProdSubgroup`. -/
lemma commProdSubgroup_def (H₁ H₂ : Subgroup G)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    (commProdSubgroup H₁ H₂ hcomm : Set G) = {g : G | ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂} :=
  rfl

/-- Membership in `PaperLib.Subgroup.commProdSubgroup` via factorization $g = h_1 h_2$. -/
lemma mem_commProdSubgroup_iff {H₁ H₂ : Subgroup G}
    {hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂} {g : G} :
    g ∈ commProdSubgroup H₁ H₂ hcomm ↔ ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, g = h₁ * h₂ :=
  Iff.rfl

/-- When $H_1$ and $H_2$ commute elementwise, their join $H_1 \sqcup H_2$ equals the product
subgroup $H_1 H_2$. -/
lemma sup_eq_commProdSubgroup (H₁ H₂ : Subgroup G)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    H₁ ⊔ H₂ = commProdSubgroup H₁ H₂ hcomm := by
  refine le_antisymm (sup_le
    (fun h₁ hh₁ ↦ mem_commProdSubgroup_iff.mpr ⟨h₁, hh₁, 1, H₂.one_mem, (mul_one h₁).symm⟩)
    (fun h₂ hh₂ ↦ mem_commProdSubgroup_iff.mpr ⟨1, H₁.one_mem, h₂, hh₂, (one_mul h₂).symm⟩)) ?_
  intro g hg
  rcases mem_commProdSubgroup_iff.mp hg with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
  exact Subgroup.mul_mem_sup hh₁ hh₂

/-- Given subgroups $H_1, H_2 \le S$ whose elements commute, the multiplication map
$(h_1, h_2) \mapsto h_1 h_2$ defines a group homomorphism $H_1 \times H_2 \to* S$. -/
@[expose]
def commProdMulHom {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    H₁ × H₂ →* S where
  toFun p := ⟨(p.1 : G) * (p.2 : G), S.mul_mem (h₁ p.1.2) (h₂ p.2.2)⟩
  map_one' := by ext; simp
  map_mul' p q := by
    ext
    calc ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G))
      _ = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by simp [mul_assoc]
      _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by
        rw [(hcomm q.1.1 q.1.2 p.2.1 p.2.2).eq]
      _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by simp [mul_assoc]

/-- Evaluation of `PaperLib.Subgroup.commProdMulHom` on a pair $p \in H_1 \times H_2$. -/
lemma commProdMulHom_def {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) (p : H₁ × H₂) :
    commProdMulHom h₁ h₂ hcomm p = ⟨(p.1 : G) * (p.2 : G), S.mul_mem (h₁ p.1.2) (h₂ p.2.2)⟩ :=
  rfl

/-- Coercion to $G$ of `PaperLib.Subgroup.commProdMulHom` applied to $p \in H_1 \times H_2$. -/
@[simp, grind =]
lemma coe_commProdMulHom_apply {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) (p : H₁ × H₂) :
    (commProdMulHom h₁ h₂ hcomm p : G) = (p.1 : G) * (p.2 : G) :=
  rfl

/-- For elementwise commuting subgroups $H_1, H_2 \le S$, the multiplication homomorphism
$H_1 \times H_2 \to* S$ is surjective if and only if $H_1 \sqcup H_2 = S$. -/
lemma surjective_commProdMulHom_iff {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    Function.Surjective (commProdMulHom h₁ h₂ hcomm) ↔ H₁ ⊔ H₂ = S := by
  rw [sup_eq_commProdSubgroup H₁ H₂ hcomm]
  constructor
  · intro hsurj
    refine le_antisymm (fun g hg ↦ ?_) (fun s hs ↦ ?_)
    · rcases mem_commProdSubgroup_iff.mp hg with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact S.mul_mem (h₁ hx₁) (h₂ hx₂)
    · rcases hsurj ⟨s, hs⟩ with ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, heq⟩
      exact mem_commProdSubgroup_iff.mpr ⟨x₁, hx₁, x₂, hx₂, (congr_arg Subtype.val heq).symm⟩
  · intro hsup ⟨s, hs⟩
    rw [← hsup, mem_commProdSubgroup_iff] at hs
    rcases hs with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), rfl⟩

/-- If $(h_1, h_2) \in \ker(\mu)$ for the multiplication homomorphism
$\mu : H_1 \times H_2 \to* S$, then $h_1 \in H_1 \cap H_2$. -/
lemma mem_inf_of_mem_ker_commProdMulHom {S H₁ H₂ : Subgroup G}
    {h₁ : H₁ ≤ S} {h₂ : H₂ ≤ S} {hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂}
    (p : (commProdMulHom h₁ h₂ hcomm).ker) :
    p.1.1.1 ∈ H₁ ⊓ H₂ := by
  refine ⟨p.1.1.2, ?_⟩
  have hmul : (p.1.1 : G) * (p.1.2 : G) = 1 :=
    congr_arg Subtype.val (MonoidHom.mem_ker.mp p.2)
  rw [eq_inv_of_mul_eq_one_left hmul]
  exact H₂.inv_mem p.1.2.2

/-- For $x \in H_1 \cap H_2$, the pair $(x, x^{-1})$ lies in the kernel of
`PaperLib.Subgroup.commProdMulHom`. -/
lemma mem_ker_commProdMulHom_of_mem_inf {S H₁ H₂ : Subgroup G}
    {h₁ : H₁ ≤ S} {h₂ : H₂ ≤ S} {hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂}
    (x : (H₁ ⊓ H₂ : Subgroup G)) :
    (⟨x.1, x.2.1⟩, ⟨x.1⁻¹, H₂.inv_mem x.2.2⟩) ∈ (commProdMulHom h₁ h₂ hcomm).ker := by
  rw [MonoidHom.mem_ker]
  ext; simp

/-- The kernel of the multiplication homomorphism $H_1 \times H_2 \to* S$ is canonically
isomorphic as a group to the intersection subgroup $H_1 \cap H_2$ via $(h_1, h_2) \mapsto h_1$
with inverse $x \mapsto (x, x^{-1})$. -/
@[expose]
def commProdMulHomKerEquiv {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    (commProdMulHom h₁ h₂ hcomm).ker ≃* (H₁ ⊓ H₂ : Subgroup G) where
  toFun p := ⟨p.1.1.1, mem_inf_of_mem_ker_commProdMulHom p⟩
  invFun x := ⟨(⟨x.1, x.2.1⟩, ⟨x.1⁻¹, H₂.inv_mem x.2.2⟩), mem_ker_commProdMulHom_of_mem_inf x⟩
  left_inv p := by
    rcases p with ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, hp⟩
    have hmul : x₁ * x₂ = 1 := congr_arg Subtype.val (MonoidHom.mem_ker.mp hp)
    ext
    · rfl
    · exact inv_eq_of_mul_eq_one_right hmul
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Evaluation of `PaperLib.Subgroup.commProdMulHomKerEquiv` on $p \in \ker(\mu)$. -/
lemma commProdMulHomKerEquiv_def {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂)
    (p : (commProdMulHom h₁ h₂ hcomm).ker) :
    commProdMulHomKerEquiv h₁ h₂ hcomm p = ⟨p.1.1.1, mem_inf_of_mem_ker_commProdMulHom p⟩ :=
  rfl

/-- Coercion to $G$ of `PaperLib.Subgroup.commProdMulHomKerEquiv` applied to $p \in \ker(\mu)$. -/
@[simp, grind =]
lemma coe_commProdMulHomKerEquiv_apply {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂)
    (p : (commProdMulHom h₁ h₂ hcomm).ker) :
    (commProdMulHomKerEquiv h₁ h₂ hcomm p : G) = p.1.1.1 :=
  rfl

/-- Coercion to $H_1 \times H_2$ of the inverse of `PaperLib.Subgroup.commProdMulHomKerEquiv`. -/
@[simp, grind =]
lemma coe_commProdMulHomKerEquiv_symm_apply {S H₁ H₂ : Subgroup G}
    (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S) (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂)
    (x : (H₁ ⊓ H₂ : Subgroup G)) :
    ((commProdMulHomKerEquiv h₁ h₂ hcomm).symm x : H₁ × H₂) =
      (⟨x.1, x.2.1⟩, ⟨x.1⁻¹, H₂.inv_mem x.2.2⟩) :=
  rfl

/-- The kernel of `PaperLib.Subgroup.commProdMulHom` is finite if and only if $H_1 \cap H_2$ is
finite. -/
lemma finite_ker_commProdMulHom_iff {S H₁ H₂ : Subgroup G} (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S)
    (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    Finite (commProdMulHom h₁ h₂ hcomm).ker ↔ Finite (H₁ ⊓ H₂ : Subgroup G) :=
  (commProdMulHomKerEquiv h₁ h₂ hcomm).toEquiv.finite_iff

/-- Let $G$ be a group and $S, H_1, H_2 \le G$ be subgroups. Then $S$ is the *almost direct
product* of $H_1$ and $H_2$ if $H_1 \le S$, $H_2 \le S$, $H_1 \sqcup H_2 = S$, elements of $H_1$
and $H_2$ commute, and $H_1 \cap H_2$ is finite. -/
def IsAlmostDirectProduct (S H₁ H₂ : Subgroup G) : Prop :=
  H₁ ≤ S ∧ H₂ ≤ S ∧ H₁ ⊔ H₂ = S ∧ (∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) ∧
    Finite (H₁ ⊓ H₂ : Subgroup G)

/-- Definitional characterization of `PaperLib.Subgroup.IsAlmostDirectProduct`. -/
@[grind =]
lemma isAlmostDirectProduct_iff {S H₁ H₂ : Subgroup G} :
    IsAlmostDirectProduct S H₁ H₂ ↔
      H₁ ≤ S ∧ H₂ ≤ S ∧ H₁ ⊔ H₂ = S ∧ (∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) ∧
        Finite (H₁ ⊓ H₂ : Subgroup G) := Iff.rfl

/-- Product homomorphism characterization of `PaperLib.Subgroup.IsAlmostDirectProduct`: for
elementwise commuting subgroups $H_1, H_2 \le S$, $S$ is the almost direct product of $H_1$ and
$H_2$ if and only if the multiplication homomorphism $H_1 \times H_2 \to* S$ is surjective with
finite kernel. -/
theorem isAlmostDirectProduct_iff_surjective_and_finite_ker {S H₁ H₂ : Subgroup G}
    (h₁ : H₁ ≤ S) (h₂ : H₂ ≤ S) (hcomm : ∀ h₁ ∈ H₁, ∀ h₂ ∈ H₂, Commute h₁ h₂) :
    IsAlmostDirectProduct S H₁ H₂ ↔
      Function.Surjective (commProdMulHom h₁ h₂ hcomm) ∧
        Finite (commProdMulHom h₁ h₂ hcomm).ker := by
  rw [isAlmostDirectProduct_iff, surjective_commProdMulHom_iff h₁ h₂ hcomm,
    finite_ker_commProdMulHom_iff h₁ h₂ hcomm]
  exact ⟨fun ⟨_, _, hsup, _, hfin⟩ ↦ ⟨hsup, hfin⟩,
    fun ⟨hsup, hfin⟩ ↦ ⟨h₁, h₂, hsup, hcomm, hfin⟩⟩

namespace IsAlmostDirectProduct

variable {S H₁ H₂ : Subgroup G}

/-- The first factor $H_1$ is contained in $S$. -/
lemma left_le (h : IsAlmostDirectProduct S H₁ H₂) : H₁ ≤ S := h.1

/-- The second factor $H_2$ is contained in $S$. -/
lemma right_le (h : IsAlmostDirectProduct S H₁ H₂) : H₂ ≤ S := h.2.1

/-- The join $H_1 \sqcup H_2$ equals $S$. -/
lemma sup_eq (h : IsAlmostDirectProduct S H₁ H₂) : H₁ ⊔ H₂ = S := h.2.2.1

/-- Elements of $H_1$ and $H_2$ commute. -/
lemma commute (h : IsAlmostDirectProduct S H₁ H₂) {h₁ h₂ : G} (hh₁ : h₁ ∈ H₁) (hh₂ : h₂ ∈ H₂) :
    Commute h₁ h₂ := h.2.2.2.1 h₁ hh₁ h₂ hh₂

/-- The intersection $H_1 \cap H_2$ is finite. -/
lemma finite_inf (h : IsAlmostDirectProduct S H₁ H₂) : Finite (H₁ ⊓ H₂ : Subgroup G) := h.2.2.2.2

/-- Symmetry of `PaperLib.Subgroup.IsAlmostDirectProduct`. -/
lemma symm (h : IsAlmostDirectProduct S H₁ H₂) : IsAlmostDirectProduct S H₂ H₁ := by
  refine ⟨h.right_le, h.left_le, sup_comm H₂ H₁ ▸ h.sup_eq,
    fun _ hh₂ _ hh₁ ↦ (h.commute hh₁ hh₂).symm, ?_⟩
  rw [inf_comm]
  exact h.finite_inf

/-- Every element $s \in S$ in an almost direct product $S = H_1 H_2$ factors as $s = h_1 h_2$ with
$h_1 \in H_1$ and $h_2 \in H_2$. -/
lemma exists_mul_eq (h : IsAlmostDirectProduct S H₁ H₂) {s : G} (hs : s ∈ S) :
    ∃ h₁ ∈ H₁, ∃ h₂ ∈ H₂, s = h₁ * h₂ := by
  rwa [← h.sup_eq, sup_eq_commProdSubgroup H₁ H₂ (fun _ hh₁ _ hh₂ ↦ h.commute hh₁ hh₂),
    mem_commProdSubgroup_iff] at hs

/-- In an almost direct product $S = H_1 H_2$, the multiplication homomorphism
$H_1 \times H_2 \to* S$ is surjective. -/
lemma surjective_commProdMulHom (h : IsAlmostDirectProduct S H₁ H₂) :
    Function.Surjective
      (commProdMulHom h.left_le h.right_le (fun _ hh₁ _ hh₂ ↦ h.commute hh₁ hh₂)) :=
  ((isAlmostDirectProduct_iff_surjective_and_finite_ker h.left_le h.right_le
    (fun _ hh₁ _ hh₂ ↦ h.commute hh₁ hh₂)).mp h).1

/-- In an almost direct product $S = H_1 H_2$, the multiplication homomorphism
$H_1 \times H_2 \to* S$ has finite kernel. -/
lemma finite_ker_commProdMulHom (h : IsAlmostDirectProduct S H₁ H₂) :
    Finite (commProdMulHom h.left_le h.right_le (fun _ hh₁ _ hh₂ ↦ h.commute hh₁ hh₂)).ker :=
  ((isAlmostDirectProduct_iff_surjective_and_finite_ker h.left_le h.right_le
    (fun _ hh₁ _ hh₂ ↦ h.commute hh₁ hh₂)).mp h).2

/-- In an almost direct product $S = H_1 H_2$, the first factor $H_1$ is normal in $S$. -/
theorem normal_comap_left (h : IsAlmostDirectProduct S H₁ H₂) :
    (H₁.comap S.subtype).Normal := by
  refine ⟨fun x hx s ↦ ?_⟩
  rw [Subgroup.mem_comap, Subgroup.coe_subtype] at hx ⊢
  rcases h.exists_mul_eq s.2 with ⟨h₁, hh₁, h₂, hh₂, hsEq⟩
  have hconj : (s : G) * (x : G) * (s : G)⁻¹ = h₁ * (x : G) * h₁⁻¹ := by
    rw [hsEq]
    calc (h₁ * h₂) * (x : G) * (h₁ * h₂)⁻¹
      _ = h₁ * (h₂ * (x : G)) * h₂⁻¹ * h₁⁻¹ := by group
      _ = h₁ * ((x : G) * h₂) * h₂⁻¹ * h₁⁻¹ := by rw [(h.commute hx hh₂).symm.eq]
      _ = h₁ * (x : G) * h₁⁻¹ := by group
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hconj]
  exact H₁.mul_mem (H₁.mul_mem hh₁ hx) (H₁.inv_mem hh₁)

/-- In an almost direct product $S = H_1 H_2$, the second factor $H_2$ is normal in $S$. -/
theorem normal_comap_right (h : IsAlmostDirectProduct S H₁ H₂) :
    (H₂.comap S.subtype).Normal :=
  h.symm.normal_comap_left

/-- In an almost direct product $G = H_1 H_2$ ($S = \top$), the first factor $H_1$ is a normal
subgroup of $G$. -/
theorem normal_left (h : IsAlmostDirectProduct ⊤ H₁ H₂) : H₁.Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hmem := h.normal_comap_left.conj_mem ⟨x, Subgroup.mem_top x⟩ hx ⟨g, Subgroup.mem_top g⟩
  rwa [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv] at hmem

/-- In an almost direct product $G = H_1 H_2$ ($S = \top$), the second factor $H_2$ is a normal
subgroup of $G$. -/
theorem normal_right (h : IsAlmostDirectProduct ⊤ H₁ H₂) : H₂.Normal :=
  h.symm.normal_left

/-- Transport of `PaperLib.Subgroup.IsAlmostDirectProduct` along a multiplicative group isomorphism
$e : G \simeq* G'$. -/
theorem map_mulEquiv (h : IsAlmostDirectProduct S H₁ H₂) (e : G ≃* G') :
    IsAlmostDirectProduct (S.map e.toMonoidHom) (H₁.map e.toMonoidHom) (H₂.map e.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.left_le, Subgroup.map_mono h.right_le, ?_, ?_, ?_⟩
  · rw [← Subgroup.map_sup, h.sup_eq]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Commute, SemiconjBy, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul,
      ← map_mul,
      (h.commute hx hy).eq]
  · rw [← Subgroup.map_inf_eq H₁ H₂ e.toMonoidHom e.injective]
    have : Finite (H₁ ⊓ H₂ : Subgroup G) := h.finite_inf
    exact Finite.of_surjective (fun x : (H₁ ⊓ H₂ : Subgroup G) ↦
      ⟨e x.1, Subgroup.mem_map_of_mem e.toMonoidHom x.2⟩)
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

/-- If $G$ is the almost direct product of $L_0$ and $H$, and $L \le G$ contains $L_0$, then
$L_0 \sqcup (L \cap H) = L$. -/
theorem sup_inf_eq_of_le {L L₀ H : Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hL₀ : L₀ ≤ L) :
    L₀ ⊔ (L ⊓ H) = L := by
  refine le_antisymm (sup_le hL₀ inf_le_left) (fun l hl ↦ ?_)
  rcases hG.exists_mul_eq (Subgroup.mem_top l) with ⟨l₀, hl₀, h, hh, rfl⟩
  have hhL : h ∈ L ⊓ H := by
    refine ⟨?_, hh⟩
    have heq : h = l₀⁻¹ * (l₀ * h) := by rw [inv_mul_cancel_left]
    rw [heq]
    exact L.mul_mem (L.inv_mem (hL₀ hl₀)) hl
  exact Subgroup.mul_mem_sup hl₀ hhL

/-- If $G$ is the almost direct product of $L_0$ and $H$, and $L_0$ has finite relative index in
$L$ (`Subgroup.relIndex` non-zero), then $F = L \cap H$ is finite. -/
theorem finite_inf_of_relIndex_ne_zero {L L₀ H : Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hIdx : L₀.relIndex L ≠ 0) :
    Finite (L ⊓ H : Subgroup G) := by
  have hrel : (L₀ ⊓ H).relIndex (L ⊓ H) ≠ 0 := Subgroup.relIndex_inter_ne_zero hIdx H
  have : ((L₀ ⊓ H).subgroupOf (L ⊓ H)).FiniteIndex := ⟨hrel⟩
  have : Finite (L₀ ⊓ H : Subgroup G) := hG.finite_inf
  have hfinSub : Finite ((L₀ ⊓ H).subgroupOf (L ⊓ H)) :=
    Finite.of_injective
      (fun x : (L₀ ⊓ H).subgroupOf (L ⊓ H) ↦ (⟨x.1.1, x.2⟩ : (L₀ ⊓ H : Subgroup G)))
      (by rintro ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h; ext; exact Subtype.mk.inj h)
  exact (Subgroup.finite_iff_finite_and_finiteIndex ((L₀ ⊓ H).subgroupOf (L ⊓ H))).mpr
    ⟨hfinSub, inferInstance⟩

/-- If $G$ is the almost direct product of $L_0 \le L$ and $H$, and $L \cap H$ is finite and
central in $G$, then $G$ is the almost direct product of $L$ and $H$. -/
theorem top_of_inf_le_center {L L₀ H : Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hL₀ : L₀ ≤ L)
    (hFCent : L ⊓ H ≤ Subgroup.center G) (hFFin : Finite (L ⊓ H : Subgroup G)) :
    IsAlmostDirectProduct ⊤ L H := by
  have hLEq : L₀ ⊔ (L ⊓ H) = L := sup_inf_eq_of_le hG hL₀
  have hFComm : ∀ f ∈ L ⊓ H, ∀ g : G, Commute f g := fun f hf g ↦
    (Subgroup.mem_center_iff.mp (hFCent hf) g).symm
  have hLHComm : ∀ l ∈ L, ∀ h ∈ H, Commute l h := by
    rw [← hLEq]
    exact commute_sup_left_of_commute (fun _ hl₀ _ hh ↦ hG.commute hl₀ hh)
      (fun f hf h _ ↦ hFComm f hf h)
  have hGHSup : L ⊔ H = ⊤ := eq_top_iff.mpr (hG.sup_eq ▸ sup_le_sup_right hL₀ H)
  exact ⟨le_top, le_top, hGHSup, hLHComm, hFFin⟩

/-- If $G$ is the almost direct product of $L_0 \le L$ and $H$, and $L \cap H$ is finite and
central in $G$, then $L$ is the almost direct product of $L \cap H$ and $L_0$. -/
theorem inf_left_of_inf_le_center {L L₀ H : Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hL₀ : L₀ ≤ L)
    (hFCent : L ⊓ H ≤ Subgroup.center G) (hFFin : Finite (L ⊓ H : Subgroup G)) :
    IsAlmostDirectProduct L (L ⊓ H) L₀ := by
  have hLEq : L₀ ⊔ (L ⊓ H) = L := sup_inf_eq_of_le hG hL₀
  have hFComm : ∀ f ∈ L ⊓ H, ∀ g : G, Commute f g := fun f hf g ↦
    (Subgroup.mem_center_iff.mp (hFCent hf) g).symm
  have hFL₀Fin : Finite ((L ⊓ H) ⊓ L₀ : Subgroup G) :=
    Set.Finite.subset hFFin inf_le_left
  exact ⟨inf_le_left, hL₀, sup_comm (L ⊓ H) L₀ ▸ hLEq,
    fun f hf l₀ _ ↦ hFComm f hf l₀, hFL₀Fin⟩

end IsAlmostDirectProduct

private lemma map_symm_map_mulEquiv (e : G ≃* G') (K : Subgroup G) :
    (K.map e.toMonoidHom).map e.symm.toMonoidHom = K := by
  ext x; simp

end Subgroup

namespace MulEquiv

/-- A multiplicative group isomorphism $e : G \simeq* G'$ preserves binary almost direct
products. -/
theorem isAlmostDirectProduct_map_iff (e : G ≃* G') {S H₁ H₂ : Subgroup G} :
    Subgroup.IsAlmostDirectProduct (S.map e.toMonoidHom) (H₁.map e.toMonoidHom)
        (H₂.map e.toMonoidHom) ↔
      Subgroup.IsAlmostDirectProduct S H₁ H₂ := by
  constructor
  · intro h
    have hinv := h.map_mulEquiv e.symm
    rwa [Subgroup.map_symm_map_mulEquiv, Subgroup.map_symm_map_mulEquiv,
      Subgroup.map_symm_map_mulEquiv] at hinv
  · exact fun h ↦ h.map_mulEquiv e

end MulEquiv

namespace Subgroup

/-- Let $G$ be a group and $(H_i)_{i \in \iota}$ be an indexed family of subgroups of $G$. Then a
subgroup $S \le G$ is the *indexed almost direct product* of $(H_i)_{i \in \iota}$ if each
$H_i \le S$, $\bigsqcup_i H_i = S$, distinct factors commute elementwise, and each $H_i$ has
finite intersection with the join of the remaining factors. -/
def IsIndexedAlmostDirectProduct {ι : Type*} (S : Subgroup G) (H : ι → Subgroup G) : Prop :=
  (∀ i, H i ≤ S) ∧ (⨆ i, H i) = S ∧
    (∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, Commute x y) ∧
    ∀ i, Finite (H i ⊓ (⨆ j : {j : ι // j ≠ i}, H j.1) : Subgroup G)

/-- Definitional characterization of `PaperLib.Subgroup.IsIndexedAlmostDirectProduct`. -/
@[grind =]
lemma isIndexedAlmostDirectProduct_iff {ι : Type*} {S : Subgroup G} {H : ι → Subgroup G} :
    IsIndexedAlmostDirectProduct S H ↔
      (∀ i, H i ≤ S) ∧ (⨆ i, H i) = S ∧
        (∀ i j, i ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, Commute x y) ∧
        ∀ i, Finite (H i ⊓ (⨆ j : {j : ι // j ≠ i}, H j.1) : Subgroup G) := Iff.rfl

/-- Each factor $H_i$ of an indexed almost direct product is contained in $S$. -/
lemma IsIndexedAlmostDirectProduct.le {ι : Type*} {S : Subgroup G} {H : ι → Subgroup G}
    (h : IsIndexedAlmostDirectProduct S H) (i : ι) : H i ≤ S := h.1 i

/-- The join $\bigsqcup_i H_i$ of an indexed almost direct product equals $S$. -/
lemma IsIndexedAlmostDirectProduct.iSup_eq {ι : Type*} {S : Subgroup G} {H : ι → Subgroup G}
    (h : IsIndexedAlmostDirectProduct S H) : (⨆ i, H i) = S := h.2.1

/-- Distinct factors $H_i$ and $H_j$ ($i \neq j$) of an indexed almost direct product commute
elementwise. -/
lemma IsIndexedAlmostDirectProduct.commute {ι : Type*} {S : Subgroup G} {H : ι → Subgroup G}
    (h : IsIndexedAlmostDirectProduct S H) {i j : ι} (hij : i ≠ j) {x y : G}
    (hx : x ∈ H i) (hy : y ∈ H j) : Commute x y := h.2.2.1 i j hij x hx y hy

/-- Each factor $H_i$ has finite intersection with the join $\bigsqcup_{j \neq i} H_j$ of the
remaining factors. -/
lemma IsIndexedAlmostDirectProduct.finite_inf_iSup {ι : Type*} {S : Subgroup G}
    {H : ι → Subgroup G} (h : IsIndexedAlmostDirectProduct S H) (i : ι) :
    Finite (H i ⊓ (⨆ j : {j : ι // j ≠ i}, H j.1) : Subgroup G) := h.2.2.2 i

/-- Transport of `PaperLib.Subgroup.IsIndexedAlmostDirectProduct` along a multiplicative group
isomorphism $e : G \simeq* G'$. -/
theorem IsIndexedAlmostDirectProduct.map_mulEquiv {ι : Type*} {S : Subgroup G}
    {H : ι → Subgroup G} (h : IsIndexedAlmostDirectProduct S H) (e : G ≃* G') :
    IsIndexedAlmostDirectProduct (S.map e.toMonoidHom) (fun i ↦ (H i).map e.toMonoidHom) := by
  refine ⟨fun i ↦ Subgroup.map_mono (h.le i), ?_, ?_, fun i ↦ ?_⟩
  · rw [← Subgroup.map_iSup, h.iSup_eq]
  · rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Commute, SemiconjBy, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_mul,
      ← map_mul,
      (h.commute hij hx hy).eq]
  · dsimp only
    rw [← Subgroup.map_iSup, ← Subgroup.map_inf_eq (H i) _ e.toMonoidHom e.injective]
    have : Finite (H i ⊓ (⨆ j : {j : ι // j ≠ i}, H j.1) : Subgroup G) := h.finite_inf_iSup i
    exact Finite.of_surjective
      (fun x : (H i ⊓ (⨆ j : {j : ι // j ≠ i}, H j.1) : Subgroup G) ↦
        ⟨e x.1, Subgroup.mem_map_of_mem e.toMonoidHom x.2⟩)
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

end Subgroup

namespace MulEquiv

/-- A multiplicative group isomorphism $e : G \simeq* G'$ preserves indexed almost direct
products. -/
theorem isIndexedAlmostDirectProduct_map_iff {ι : Type*} (e : G ≃* G')
    {S : Subgroup G} {H : ι → Subgroup G} :
    Subgroup.IsIndexedAlmostDirectProduct (S.map e.toMonoidHom)
        (fun i ↦ (H i).map e.toMonoidHom) ↔
      Subgroup.IsIndexedAlmostDirectProduct S H := by
  constructor
  · intro h
    simpa only [Subgroup.map_symm_map_mulEquiv] using h.map_mulEquiv e.symm
  · exact fun h ↦ h.map_mulEquiv e

end MulEquiv

namespace Subgroup

/-- If $G$ is the almost direct product of $L_0 \le L$ and $H$, $\bigsqcup_i \mathcal{H}_i = L_0$,
and $L \cap H$ is finite and central in $G$, then $L$ is the almost direct product of $L \cap H$
and $\bigsqcup_i \mathcal{H}_i$. -/
theorem IsAlmostDirectProduct.inf_iSup_of_inf_le_center {ι : Type*}
    {L L₀ H : Subgroup G} {ℋ : ι → Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hL₀ : L₀ ≤ L) (hSup : (⨆ i, ℋ i) = L₀)
    (hFCent : L ⊓ H ≤ Subgroup.center G) (hFFin : Finite (L ⊓ H : Subgroup G)) :
    IsAlmostDirectProduct L (L ⊓ H) (⨆ i, ℋ i) := by
  rw [hSup]
  exact IsAlmostDirectProduct.inf_left_of_inf_le_center hG hL₀ hFCent hFFin

/-- If every element of $C \le G$ commutes with every element of $B \le G$, $C$ is finite, and
$A \cap B$ is finite, then $A \cap (C \sqcup B)$ is finite. -/
theorem finite_inf_sup_of_commute {A B C : Subgroup G}
    (hCB : ∀ c ∈ C, ∀ b ∈ B, Commute c b)
    (hCFin : Finite (C : Subgroup G)) (hABFin : Finite (A ⊓ B : Subgroup G)) :
    Finite (A ⊓ (C ⊔ B) : Subgroup G) := by
  let S : Subgroup G := A ⊓ (C ⊔ B)
  let K : Subgroup S := (A ⊓ B).subgroupOf S
  have hKFin : Finite K := Finite.of_injective
    (fun x : K ↦ (⟨x.1.1, x.2⟩ : (A ⊓ B : Subgroup G)))
    (by rintro ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h; ext; exact Subtype.mk.inj h)
  have hmem : ∀ s : S, ∃ c ∈ C, ∃ b ∈ B, (s : G) = c * b := fun s ↦ by
    have hs : (s : G) ∈ C ⊔ B := s.2.2
    rwa [sup_eq_commProdSubgroup C B hCB, mem_commProdSubgroup_iff] at hs
  classical
  let γ : Quotient (QuotientGroup.leftRel K) → C := fun q ↦
    ⟨(hmem q.out).choose, (hmem q.out).choose_spec.1⟩
  have hγInj : Function.Injective γ := fun q₁ q₂ hEq ↦ by
    rcases (hmem q₁.out).choose_spec.2 with ⟨b₁, hb₁, hq₁⟩
    rcases (hmem q₂.out).choose_spec.2 with ⟨b₂, hb₂, hq₂⟩
    have hrel : (q₁.out⁻¹ * q₂.out : S) ∈ K := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
      refine ⟨(q₁.out⁻¹ * q₂.out).2.1, ?_⟩
      have hval : ((q₁.out⁻¹ * q₂.out : S) : G) = b₁⁻¹ * b₂ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, hq₁, hq₂, Subtype.mk.inj hEq]
        group
      rw [hval]
      exact B.mul_mem (B.inv_mem hb₁) hb₂
    have hmk : Quotient.mk'' q₁.out =
        (Quotient.mk'' q₂.out : Quotient (QuotientGroup.leftRel K)) :=
      Quotient.sound (QuotientGroup.leftRel_apply.mpr hrel)
    rwa [Quotient.out_eq', Quotient.out_eq'] at hmk
  have : Finite (Quotient (QuotientGroup.leftRel K)) := Finite.of_injective γ hγInj
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (Subgroup.finite_iff_finite_and_finiteIndex K).mpr ⟨hKFin, inferInstance⟩

/-- If $G$ is the almost direct product of $L_0 \le L$ and $H$, $L_0$ is the indexed almost direct
product of $(\mathcal{H}_i)_{i \in \iota}$, and $L \cap H$ is finite and central in $G$, then
adjoining $L \cap H$ at `none` on `Option` $\iota$ gives an indexed almost direct product of $L$. -/
theorem IsIndexedAlmostDirectProduct.optionElim_inf {ι : Type*}
    {L L₀ H : Subgroup G} {ℋ : ι → Subgroup G}
    (hG : IsAlmostDirectProduct ⊤ L₀ H) (hL₀ : L₀ ≤ L)
    (hL₀Idx : IsIndexedAlmostDirectProduct L₀ ℋ)
    (hFCent : L ⊓ H ≤ Subgroup.center G) (hFFin : Finite (L ⊓ H : Subgroup G)) :
    IsIndexedAlmostDirectProduct L (fun o : Option ι ↦ Option.elim o (L ⊓ H) ℋ) := by
  have hFComm : ∀ f ∈ L ⊓ H, ∀ g : G, Commute f g := fun f hf g ↦
    (Subgroup.mem_center_iff.mp (hFCent hf) g).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · exact inf_le_left
    · exact (hL₀Idx.le i).trans hL₀
  · rw [iSup_option, Option.elim_none]
    simp only [Option.elim_some]
    rw [hL₀Idx.iSup_eq, sup_comm]
    exact IsAlmostDirectProduct.sup_inf_eq_of_le hG hL₀
  · rintro (_ | i) (_ | j) hij x hx y hy
    · exact (hij rfl).elim
    · exact hFComm x hx y
    · exact (hFComm y hy x).symm
    · exact hL₀Idx.commute (fun h ↦ hij (congr_arg some h)) hx hy
  · rintro (_ | i)
    · exact Set.Finite.subset hFFin inf_le_left
    · have hle : (⨆ o : {o : Option ι // o ≠ some i}, Option.elim o.1 (L ⊓ H) ℋ) ≤
          (L ⊓ H) ⊔ ⨆ j : {j : ι // j ≠ i}, ℋ j.1 := by
        refine iSup_le ?_
        rintro ⟨_ | j, ho⟩
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup
            (fun j : {j : ι // j ≠ i} ↦ ℋ j.1) ⟨j, fun h ↦ ho (congr_arg some h)⟩)
      exact Set.Finite.subset
        (finite_inf_sup_of_commute (fun c hc b _ ↦ hFComm c hc b) hFFin
          (hL₀Idx.finite_inf_iSup i))
        (inf_le_inf_left (ℋ i) hle)

/-- If a subgroup $S \le G$ is generated by its unipotent one-parameter subgroups and $K \le S$ is
a factor admitting a retraction homomorphism $\pi : S \to* K$ such that $\pi(x) = x$ for $x \in K$
and $\pi \circ u \in \mathcal{U}$ for every $u \in \mathcal{U}$ contained in $S$, then $K$ is
generated by its unipotent one-parameter subgroups. -/
theorem isGeneratedByUnipotentOneParameterSubgroups_of_retraction {k : Type*} [AddZeroClass k]
    {𝒰 : Set (k → G)} {S K : Subgroup G} (hKLe : K ≤ S)
    (hS : IsGeneratedByUnipotentOneParameterSubgroups 𝒰 S)
    (π : S →* K) (hπId : ∀ x : K, π ⟨x.1, hKLe x.2⟩ = x)
    (hπMem : ∀ u ∈ 𝒰, (hu : Set.range u ⊆ (S : Set G)) →
      (fun t ↦ (π ⟨u t, hu (Set.mem_range_self t)⟩ : G)) ∈ 𝒰) :
    IsGeneratedByUnipotentOneParameterSubgroups 𝒰 K := by
  rw [isGeneratedByUnipotentOneParameterSubgroups_iff] at hS ⊢
  refine le_antisymm (unipotentGeneratedSubgroup_le 𝒰 K) (fun g hg ↦ ?_)
  have hle : unipotentGeneratedSubgroup 𝒰 S ≤
      ((unipotentGeneratedSubgroup 𝒰 K).comap (K.subtype.comp π)).map S.subtype := by
    rw [unipotentGeneratedSubgroup_le_iff]
    rintro u hu hu_one huS t
    refine ⟨⟨u t, huS (Set.mem_range_self t)⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, Subgroup.coe_subtype]
    set uK : k → G := fun s ↦ (π ⟨u s, huS (Set.mem_range_self s)⟩ : G)
    have huKMem : uK ∈ 𝒰 := hπMem u hu huS
    have huKOne : IsOneParameterSubgroup uK :=
      (hu_one.codRestrict S huS).comp_hom (K.subtype.comp π)
    have huKRange : Set.range uK ⊆ (K : Set G) := by
      rintro _ ⟨s, rfl⟩
      exact (π ⟨u s, huS (Set.mem_range_self s)⟩).2
    exact mem_unipotentGeneratedSubgroup_of_mem_range huKMem huKOne huKRange t
  rcases hle (hS.symm ▸ hKLe hg) with ⟨⟨s, hs⟩, hmem, heq⟩
  simp only [Subgroup.coe_subtype] at heq
  subst heq
  rwa [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply, hπId ⟨s, hg⟩,
    Subgroup.coe_subtype] at hmem

end Subgroup

namespace LeviDecomposition

variable {L U : Subgroup G}

/-- If $G = L \ltimes U$ is a Levi decomposition and $L$ is the almost direct product of $M$ and
$H$, then $G = M \sqcup (H \sqcup U)$. -/
theorem sup_eq_top_of_almostDirectProduct_levi (h : LeviDecomposition L U)
    {M H : Subgroup G} (hL : Subgroup.IsAlmostDirectProduct L M H) :
    M ⊔ (H ⊔ U) = ⊤ := by
  rw [← sup_assoc, hL.sup_eq, h.sup_eq_top]

/-- If $L$ is the almost direct product of $M$ and $H$, and $U$ centralizes $M$ elementwise, then
$H \sqcup U$ centralizes $M$ elementwise. -/
theorem commute_sup_unipotent_of_commute {L M H : Subgroup G}
    (hL : Subgroup.IsAlmostDirectProduct L M H)
    (hUComm : ∀ l ∈ M, ∀ u ∈ U, Commute l u) :
    ∀ x ∈ H ⊔ U, ∀ l ∈ M, Commute x l := by
  intro x hx l hl
  exact (Subgroup.commute_sup_right_of_commute (fun l' hl' h' hh' ↦ hL.commute hl' hh') hUComm
    l hl x hx).symm

/-- Given a Levi decomposition $G = L \ltimes U$ and subgroups $M, H \le L$, we have
$M \cap (H \sqcup U) = M \cap H$. -/
theorem inf_sup_unipotent_eq_inf_of_le (h : LeviDecomposition L U)
    {M H : Subgroup G} (hM : M ≤ L) (hH : H ≤ L) :
    M ⊓ (H ⊔ U) = M ⊓ H := by
  calc M ⊓ (H ⊔ U)
    _ = (M ⊓ L) ⊓ (H ⊔ U) := by rw [inf_eq_left.mpr hM]
    _ = M ⊓ ((H ⊔ U) ⊓ L) := by rw [inf_assoc, inf_comm L (H ⊔ U)]
    _ = M ⊓ H := by rw [h.sup_unipotent_inf_levi_eq hH]

/-- Given a Levi decomposition $G = L \ltimes U$, if $L$ is the almost direct product of $M$ and
$H$ and $U$ centralizes $M$, then $G$ is the almost direct product of $M$ and $H \sqcup U$. -/
theorem almostDirectProduct_top_of_almostDirectProduct_levi (h : LeviDecomposition L U)
    {M H : Subgroup G} (hL : Subgroup.IsAlmostDirectProduct L M H)
    (hUComm : ∀ l ∈ M, ∀ u ∈ U, Commute l u) :
    Subgroup.IsAlmostDirectProduct ⊤ M (H ⊔ U) := by
  refine ⟨le_top, le_top, LeviDecomposition.sup_eq_top_of_almostDirectProduct_levi h hL,
    fun l hl x hx ↦ (commute_sup_unipotent_of_commute hL hUComm x hx l hl).symm, ?_⟩
  rw [LeviDecomposition.inf_sup_unipotent_eq_inf_of_le h hL.left_le hL.right_le]
  exact hL.finite_inf

/-- Given a Levi decomposition $G = L \ltimes U$, if $L$ is the almost direct product of $M$ and
$H$ and $U$ centralizes $M$, then $H \sqcup U$ is a normal subgroup of $G$. -/
theorem normal_sup_unipotent_of_almostDirectProduct_levi (h : LeviDecomposition L U)
    {M H : Subgroup G} (hL : Subgroup.IsAlmostDirectProduct L M H)
    (hUComm : ∀ l ∈ M, ∀ u ∈ U, Commute l u) :
    (H ⊔ U).Normal :=
  (LeviDecomposition.almostDirectProduct_top_of_almostDirectProduct_levi h hL hUComm).normal_right

end LeviDecomposition

end AlmostDirectProducts

section CoordinateFactorWitnesses

namespace Subgroup

/-- The first coordinate factor subgroup $G_1 \times \{1\}$ inside a product group
$G_1 \times G_2$. -/
@[expose]
def fstFactorSubgroup (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Subgroup (G₁ × G₂) where
  carrier := {x | x.2 = 1}
  one_mem' := rfl
  mul_mem' {a b} (ha : a.2 = 1) (hb : b.2 = 1) :=
    (Prod.snd_mul a b).trans (by rw [ha, hb, mul_one])
  inv_mem' {a} (ha : a.2 = 1) :=
    (Prod.snd_inv a).trans (by rw [ha, inv_one])

/-- Carrier set characterization of `PaperLib.Subgroup.fstFactorSubgroup`. -/
lemma fstFactorSubgroup_def (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (fstFactorSubgroup G₁ G₂ : Set (G₁ × G₂)) = {x | x.2 = 1} :=
  rfl

/-- The second coordinate factor subgroup $\{1\} \times G_2$ inside a product group
$G_1 \times G_2$. -/
@[expose]
def sndFactorSubgroup (G₁ G₂ : Type*) [Group G₁] [Group G₂] : Subgroup (G₁ × G₂) where
  carrier := {x | x.1 = 1}
  one_mem' := rfl
  mul_mem' {a b} (ha : a.1 = 1) (hb : b.1 = 1) :=
    (Prod.fst_mul a b).trans (by rw [ha, hb, mul_one])
  inv_mem' {a} (ha : a.1 = 1) :=
    (Prod.fst_inv a).trans (by rw [ha, inv_one])

/-- Carrier set characterization of `PaperLib.Subgroup.sndFactorSubgroup`. -/
lemma sndFactorSubgroup_def (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (sndFactorSubgroup G₁ G₂ : Set (G₁ × G₂)) = {x | x.1 = 1} :=
  rfl

/-- Membership in `PaperLib.Subgroup.fstFactorSubgroup`. -/
@[simp, grind =]
lemma mem_fstFactorSubgroup_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] {x : G₁ × G₂} :
    x ∈ fstFactorSubgroup G₁ G₂ ↔ x.2 = 1 :=
  Iff.rfl

/-- Membership in `PaperLib.Subgroup.sndFactorSubgroup`. -/
@[simp, grind =]
lemma mem_sndFactorSubgroup_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] {x : G₁ × G₂} :
    x ∈ sndFactorSubgroup G₁ G₂ ↔ x.1 = 1 :=
  Iff.rfl

/-- `PaperLib.Subgroup.fstFactorSubgroup` coincides with the range of `MonoidHom.inl`. -/
lemma fstFactorSubgroup_eq_range_inl (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    fstFactorSubgroup G₁ G₂ = (MonoidHom.inl G₁ G₂).range := by
  ext ⟨a, b⟩
  simp only [mem_fstFactorSubgroup_iff, MonoidHom.mem_range, MonoidHom.inl_apply, Prod.mk.injEq]
  exact ⟨fun hb ↦ ⟨a, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩

/-- `PaperLib.Subgroup.sndFactorSubgroup` coincides with the range of `MonoidHom.inr`. -/
lemma sndFactorSubgroup_eq_range_inr (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    sndFactorSubgroup G₁ G₂ = (MonoidHom.inr G₁ G₂).range := by
  ext ⟨a, b⟩
  simp only [mem_sndFactorSubgroup_iff, MonoidHom.mem_range, MonoidHom.inr_apply, Prod.mk.injEq]
  exact ⟨fun ha ↦ ⟨b, ha.symm, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha.symm⟩

/-- The coordinate subgroups `PaperLib.Subgroup.fstFactorSubgroup` and
`PaperLib.Subgroup.sndFactorSubgroup` have trivial intersection. -/
@[simp, grind =]
lemma fstFactorSubgroup_inf_sndFactorSubgroup (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    fstFactorSubgroup G₁ G₂ ⊓ sndFactorSubgroup G₁ G₂ = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  rw [Subgroup.mem_bot]
  exact Prod.ext hb ha

/-- The coordinate subgroups `PaperLib.Subgroup.fstFactorSubgroup` and
`PaperLib.Subgroup.sndFactorSubgroup` form a Levi decomposition of any product group
$G_1 \times G_2$. -/
theorem leviDecomposition_factors (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    LeviDecomposition (fstFactorSubgroup G₁ G₂) (sndFactorSubgroup G₁ G₂) := by
  rw [leviDecomposition_iff]
  refine ⟨⟨fun u hu g ↦ ?_⟩, fstFactorSubgroup_inf_sndFactorSubgroup G₁ G₂, fun ⟨a, b⟩ ↦ ?_⟩
  · rw [mem_sndFactorSubgroup_iff] at hu ⊢
    simp [hu]
  · refine ⟨(a, 1), mem_fstFactorSubgroup_iff.mpr rfl, (1, b),
      mem_sndFactorSubgroup_iff.mpr rfl, ?_⟩
    ext <;> simp

/-- The coordinate subgroups `PaperLib.Subgroup.fstFactorSubgroup` and
`PaperLib.Subgroup.sndFactorSubgroup` form a binary almost direct product of any product group
$G_1 \times G_2$. -/
theorem isAlmostDirectProduct_factors (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    IsAlmostDirectProduct ⊤ (fstFactorSubgroup G₁ G₂) (sndFactorSubgroup G₁ G₂) := by
  refine ⟨le_top, le_top, (leviDecomposition_factors G₁ G₂).sup_eq_top,
    fun ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ↦ ?_, ?_⟩
  · rw [mem_fstFactorSubgroup_iff] at h₁
    rw [mem_sndFactorSubgroup_iff] at h₂
    subst h₁ h₂
    rw [Commute, SemiconjBy]
    ext <;> simp
  · rw [fstFactorSubgroup_inf_sndFactorSubgroup]
    infer_instance

/-- On a nontrivial group $G$, the pair $(\bot, \bot)$ does not form an almost direct product of
$\top$. -/
theorem not_isAlmostDirectProduct_bot (G : Type*) [Group G] [Nontrivial G] :
    ¬ IsAlmostDirectProduct (⊤ : Subgroup G) ⊥ ⊥ := by
  intro h
  have hsup := h.sup_eq
  rw [bot_sup_eq] at hsup
  exact bot_ne_top hsup

/-- The `Fin 2`-indexed family of coordinate factor subgroups of $G_1 \times G_2$. -/
@[expose]
def twoFactorFamily (G₁ G₂ : Type*) [Group G₁] [Group G₂] (i : Fin 2) :
    Subgroup (G₁ × G₂) :=
  Fin.cases (fstFactorSubgroup G₁ G₂) (fun _ ↦ sndFactorSubgroup G₁ G₂) i

/-- Definitional unfolding of `PaperLib.Subgroup.twoFactorFamily`. -/
lemma twoFactorFamily_def (G₁ G₂ : Type*) [Group G₁] [Group G₂] (i : Fin 2) :
    twoFactorFamily G₁ G₂ i =
      Fin.cases (fstFactorSubgroup G₁ G₂) (fun _ ↦ sndFactorSubgroup G₁ G₂) i :=
  rfl

/-- Evaluation of `PaperLib.Subgroup.twoFactorFamily` at index `0`. -/
@[simp, grind =]
lemma twoFactorFamily_zero (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    twoFactorFamily G₁ G₂ 0 = fstFactorSubgroup G₁ G₂ :=
  rfl

/-- Evaluation of `PaperLib.Subgroup.twoFactorFamily` at index `1`. -/
@[simp, grind =]
lemma twoFactorFamily_one (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    twoFactorFamily G₁ G₂ 1 = sndFactorSubgroup G₁ G₂ :=
  rfl

/-- The `Fin 2`-indexed coordinate family `PaperLib.Subgroup.twoFactorFamily` forms an indexed
almost direct product of any product group $G_1 \times G_2$. -/
theorem isIndexedAlmostDirectProduct_twoFactorFamily (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    IsIndexedAlmostDirectProduct ⊤ (twoFactorFamily G₁ G₂) := by
  refine ⟨fun _ ↦ le_top, eq_top_iff.mpr ?_, fun i j hij x hx y hy ↦ ?_, fun i ↦ ?_⟩
  · rw [← (isAlmostDirectProduct_factors G₁ G₂).sup_eq]
    exact sup_le (le_iSup (twoFactorFamily G₁ G₂) 0) (le_iSup (twoFactorFamily G₁ G₂) 1)
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (isAlmostDirectProduct_factors G₁ G₂).commute hx hy
    · exact ((isAlmostDirectProduct_factors G₁ G₂).commute hy hx).symm
    · exact (hij rfl).elim
  · fin_cases i
    · have hle₀ :
          (⨆ j : {j : Fin 2 // j ≠ 0}, twoFactorFamily G₁ G₂ j.1) ≤ sndFactorSubgroup G₁ G₂ := by
        refine iSup_le fun ⟨j, hj⟩ ↦ ?_
        fin_cases j
        · exact (hj rfl).elim
        · exact le_rfl
      have hle : twoFactorFamily G₁ G₂ 0 ⊓
          (⨆ j : {j : Fin 2 // j ≠ 0}, twoFactorFamily G₁ G₂ j.1) ≤ (⊥ : Subgroup (G₁ × G₂)) := by
        rw [← fstFactorSubgroup_inf_sndFactorSubgroup G₁ G₂]
        exact inf_le_inf_left (fstFactorSubgroup G₁ G₂) hle₀
      exact Set.Finite.subset (Finite.of_subsingleton (α := (⊥ : Subgroup _))) hle
    · have hle₁ :
          (⨆ j : {j : Fin 2 // j ≠ 1}, twoFactorFamily G₁ G₂ j.1) ≤ fstFactorSubgroup G₁ G₂ := by
        refine iSup_le fun ⟨j, hj⟩ ↦ ?_
        fin_cases j
        · exact le_rfl
        · exact (hj rfl).elim
      have hle : twoFactorFamily G₁ G₂ 1 ⊓
          (⨆ j : {j : Fin 2 // j ≠ 1}, twoFactorFamily G₁ G₂ j.1) ≤ (⊥ : Subgroup (G₁ × G₂)) := by
        rw [← fstFactorSubgroup_inf_sndFactorSubgroup G₁ G₂, inf_comm (fstFactorSubgroup G₁ G₂)]
        exact inf_le_inf_left (sndFactorSubgroup G₁ G₂) hle₁
      exact Set.Finite.subset (Finite.of_subsingleton (α := (⊥ : Subgroup _))) hle

/-- On a nontrivial group $G$, the constant $\bot$ family on `Fin 2` does not form an indexed
almost direct product of $\top$. -/
theorem not_isIndexedAlmostDirectProduct_bot (G : Type*) [Group G] [Nontrivial G] :
    ¬ IsIndexedAlmostDirectProduct (⊤ : Subgroup G) (Function.const (Fin 2) ⊥) := by
  intro h
  have hsup := h.iSup_eq
  simp only [Function.const_apply, iSup_bot] at hsup
  exact bot_ne_top hsup

/-- The first coordinate subgroup `PaperLib.Subgroup.fstFactorSubgroup` of
$(\mathbb{Z}^\times \ltimes \mathbb{Z})^2$ contains non-commuting elements. -/
theorem exists_not_commute_fstFactor_intAffine :
    ∃ x ∈ fstFactorSubgroup (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ),
      ∃ y ∈ fstFactorSubgroup (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ),
        ¬ Commute x y :=
  ⟨(⟨-1, 0⟩, 1), rfl, (⟨1, 1⟩, 1), rfl,
    fun h ↦ AffineSemidirectGroup.not_commute_intUnits_int (congr_arg Prod.fst h.eq)⟩

/-- The second coordinate subgroup `PaperLib.Subgroup.sndFactorSubgroup` of
$(\mathbb{Z}^\times \ltimes \mathbb{Z})^2$ contains non-commuting elements. -/
theorem exists_not_commute_sndFactor_intAffine :
    ∃ x ∈ sndFactorSubgroup (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ),
      ∃ y ∈ sndFactorSubgroup (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ),
        ¬ Commute x y :=
  ⟨(1, ⟨-1, 0⟩), rfl, (1, ⟨1, 1⟩), rfl,
    fun h ↦ AffineSemidirectGroup.not_commute_intUnits_int (congr_arg Prod.snd h.eq)⟩

/-- Each coordinate subgroup in `PaperLib.Subgroup.twoFactorFamily` on
$(\mathbb{Z}^\times \ltimes \mathbb{Z})^2$ contains non-commuting elements. -/
theorem exists_not_commute_twoFactorFamily_intAffine (i : Fin 2) :
    ∃ x ∈ twoFactorFamily (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ) i,
      ∃ y ∈ twoFactorFamily (AffineSemidirectGroup ℤˣ ℤ) (AffineSemidirectGroup ℤˣ ℤ) i,
        ¬ Commute x y := by
  fin_cases i
  · exact exists_not_commute_fstFactor_intAffine
  · exact exists_not_commute_sndFactor_intAffine

/-- On $\mathbb{Z}^\times \ltimes \mathbb{Z}$, $(\top, \top)$ is not a binary almost direct
product of $\top$. -/
theorem not_isAlmostDirectProduct_top_intAffine :
    ¬ IsAlmostDirectProduct (⊤ : Subgroup (AffineSemidirectGroup ℤˣ ℤ)) ⊤ ⊤ :=
  fun h ↦ AffineSemidirectGroup.not_commute_intUnits_int
    (h.commute (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- On $\mathbb{Z}^\times \ltimes \mathbb{Z}$, the constant $\top$ family on `Fin 2` is not an
indexed almost direct product of $\top$. -/
theorem not_isIndexedAlmostDirectProduct_top_intAffine :
    ¬ IsIndexedAlmostDirectProduct (⊤ : Subgroup (AffineSemidirectGroup ℤˣ ℤ))
      (Function.const (Fin 2) ⊤) :=
  fun h ↦ AffineSemidirectGroup.not_commute_intUnits_int
    (h.commute (by decide : (0 : Fin 2) ≠ 1) (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- Closed non-abelian positive witness for `PaperLib.Subgroup.IsAlmostDirectProduct` on
$(\mathbb{Z}^\times \ltimes \mathbb{Z}) \times (\mathbb{Z}^\times \ltimes \mathbb{Z})$. -/
theorem exists_noncomm_isAlmostDirectProduct :
    ∃ H₁ H₂ : Subgroup (AffineSemidirectGroup ℤˣ ℤ × AffineSemidirectGroup ℤˣ ℤ),
      (∃ x ∈ H₁, ∃ y ∈ H₁, ¬ Commute x y) ∧ (∃ x ∈ H₂, ∃ y ∈ H₂, ¬ Commute x y) ∧
      IsAlmostDirectProduct ⊤ H₁ H₂ :=
  ⟨fstFactorSubgroup _ _, sndFactorSubgroup _ _, exists_not_commute_fstFactor_intAffine,
    exists_not_commute_sndFactor_intAffine, isAlmostDirectProduct_factors _ _⟩

/-- Closed non-abelian negative witness for `PaperLib.Subgroup.IsAlmostDirectProduct` via
$(\top, \top)$ on $\mathbb{Z}^\times \ltimes \mathbb{Z}$. -/
theorem exists_noncomm_not_isAlmostDirectProduct :
    ∃ H₁ H₂ : Subgroup (AffineSemidirectGroup ℤˣ ℤ),
      (∃ x ∈ H₁, ∃ y ∈ H₂, ¬ Commute x y) ∧ ¬ IsAlmostDirectProduct ⊤ H₁ H₂ :=
  ⟨⊤, ⊤, ⟨⟨-1, 0⟩, Subgroup.mem_top _, ⟨1, 1⟩, Subgroup.mem_top _,
    AffineSemidirectGroup.not_commute_intUnits_int⟩, not_isAlmostDirectProduct_top_intAffine⟩

/-- Closed non-abelian positive witness for `PaperLib.Subgroup.IsIndexedAlmostDirectProduct` on
$(\mathbb{Z}^\times \ltimes \mathbb{Z}) \times (\mathbb{Z}^\times \ltimes \mathbb{Z})$. -/
theorem exists_noncomm_isIndexedAlmostDirectProduct :
    ∃ F : Fin 2 → Subgroup (AffineSemidirectGroup ℤˣ ℤ × AffineSemidirectGroup ℤˣ ℤ),
      (∀ i, ∃ x ∈ F i, ∃ y ∈ F i, ¬ Commute x y) ∧ IsIndexedAlmostDirectProduct ⊤ F :=
  ⟨twoFactorFamily _ _, exists_not_commute_twoFactorFamily_intAffine,
    isIndexedAlmostDirectProduct_twoFactorFamily _ _⟩

/-- Closed non-abelian negative witness for `PaperLib.Subgroup.IsIndexedAlmostDirectProduct` via
the constant $\top$ family on $\mathbb{Z}^\times \ltimes \mathbb{Z}$. -/
theorem exists_noncomm_not_isIndexedAlmostDirectProduct :
    ∃ F : Fin 2 → Subgroup (AffineSemidirectGroup ℤˣ ℤ),
      (∃ x ∈ F 0, ∃ y ∈ F 1, ¬ Commute x y) ∧ ¬ IsIndexedAlmostDirectProduct ⊤ F :=
  ⟨Function.const (Fin 2) ⊤, ⟨⟨-1, 0⟩, Subgroup.mem_top _, ⟨1, 1⟩, Subgroup.mem_top _,
    AffineSemidirectGroup.not_commute_intUnits_int⟩,
    not_isIndexedAlmostDirectProduct_top_intAffine⟩

end Subgroup

end CoordinateFactorWitnesses

end PaperLib
