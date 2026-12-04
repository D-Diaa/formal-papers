/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Torsor.Defs

/-!
# Combinatorial Euler Structures and Refined Reidemeister–Poincaré Torsion

This module formalizes Turaev's combinatorial Euler $0$-chains (pointwise and finitely supported),
Euler $1$-chains, augmentation vanishing, homologous $1$-chains, the first-homology affine torsor of
combinatorial Euler structures, quotient descent with bridges to `CategoryTheory.ShortComplex` and
`ChainComplex` of abelian groups, Turaev's refined Reidemeister torsion, Poincaré duality on Euler
structures, and the Farber–Turaev comparison cocycle, invariant, and determinant-line pairing. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Combinatorial Euler $0$-chains**: pointwise
   `PaperLib.ReidemeisterTorsion.combinatorialEulerZeroChain`,
   finitely supported `PaperLib.Finsupp.combinatorialEuler`, evaluation coincidence, support
   inclusion, dimension-shift negation, and augmentation Euler-characteristic sum identities over
   general and finite vertex types.
2. **Euler $1$-chains, homologous chains, and the first-homology torsor**:
   `PaperLib.ReidemeisterTorsion.IsEulerChain`, augmentation vanishing,
   `PaperLib.ReidemeisterTorsion.AreHomologousChains`,
   `PaperLib.ReidemeisterTorsion.EulerStructure`, `AddTorsor d.ker (EulerStructure d e₀)`,
   `PaperLib.ReidemeisterTorsion.EulerStructure.equivKer`, quotient descent
   `PaperLib.ReidemeisterTorsion.descendedBoundary`,
   `PaperLib.CategoryTheory.ShortComplex.homologyAddEquivKerDescend`, and
   `PaperLib.HomologicalComplex.CombinatorialEulerStructure` with `AddTorsor (K.homology 1)`.
3. **Refined Reidemeister torsion, Poincaré duality, and the Farber–Turaev pairing**:
   `PaperLib.ReidemeisterTorsion.EulerStructure.turaevRefinedTorsion`,
   `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevComparison`,
   `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDual`,
   `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevInvariant`,
   `PaperLib.ReidemeisterTorsion.farberTuraevPairing`, and explicit evaluations on the cellular
   digon chain complex.

## Main definitions

* `PaperLib.ReidemeisterTorsion.combinatorialEulerZeroChain`,
  `PaperLib.Finsupp.combinatorialEuler`: pointwise and finitely supported combinatorial Euler
  $0$-chains.
* `PaperLib.ReidemeisterTorsion.IsEulerChain`, `PaperLib.ReidemeisterTorsion.AreHomologousChains`,
  `PaperLib.ReidemeisterTorsion.areHomologousChainsSetoid`,
  `PaperLib.ReidemeisterTorsion.descendedBoundary`: Euler $1$-chains, homology equivalence, and the
  descended boundary homomorphism.
* `PaperLib.ReidemeisterTorsion.EulerStructure`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.instAddTorsor`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.equivKer`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.ofEulerChain`: affine $\ker(d)$-torsor of
  combinatorial Euler structures and quotient projection.
* `PaperLib.CategoryTheory.ShortComplex.descendedBoundary`,
  `PaperLib.CategoryTheory.ShortComplex.cyclesQuotientAddEquivKer`,
  `PaperLib.CategoryTheory.ShortComplex.homologyAddEquivKerDescend`: identification of short-complex
  homology in `Ab` with the kernel of the descended boundary.
* `PaperLib.HomologicalComplex.CombinatorialEulerStructure`,
  `PaperLib.HomologicalComplex.homologyOneAddEquivKerDescend`,
  `PaperLib.HomologicalComplex.instAddTorsorCombinatorialEulerStructure`,
  `PaperLib.HomologicalComplex.CombinatorialEulerStructure.equivHomology`: combinatorial Euler
  structures on an $\mathbb{N}$-graded chain complex in `Ab` as an `AddTorsor` over `K.homology 1`.
* `PaperLib.ReidemeisterTorsion.EulerStructure.turaevRefinedTorsion`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevComparison`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDual`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDualEquiv`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevInvariant`,
  `PaperLib.ReidemeisterTorsion.farberTuraevPairing`: Turaev's refined torsion, Poincaré duality,
  and the Farber–Turaev comparison cocycle, invariant, and determinant-line scalar product.
* `PaperLib.ReidemeisterTorsion.digonBoundaryTwo`,
  `PaperLib.ReidemeisterTorsion.digonBoundaryOne`,
  `PaperLib.ReidemeisterTorsion.digonAugmentation`,
  `PaperLib.ReidemeisterTorsion.digonShortComplex`,
  `PaperLib.ReidemeisterTorsion.digonChainComplex`,
  `PaperLib.ReidemeisterTorsion.digonChainZeroChain`,
  `PaperLib.ReidemeisterTorsion.digonChainBadZeroChain`,
  `PaperLib.ReidemeisterTorsion.digonEulerStructure`,
  `PaperLib.ReidemeisterTorsion.digonQuotientEulerStructure`,
  `PaperLib.ReidemeisterTorsion.digonChainEulerStructure`: cellular chain complex and Euler
  structures of the two-vertex, two-edge, one-face digon.

## Main results

* `PaperLib.Finsupp.combinatorialEuler_apply`,
  `PaperLib.ReidemeisterTorsion.combinatorialEulerZeroChain_add_one`,
  `PaperLib.Finsupp.combinatorialEuler_add_one`, `PaperLib.Finsupp.sum_combinatorialEuler`,
  `PaperLib.ReidemeisterTorsion.sum_combinatorialEulerZeroChain`: pointwise coincidence,
  dimension-shift negation, and Euler characteristic augmentation identities.
* `PaperLib.ReidemeisterTorsion.aug_eq_zero_of_isEulerChain`,
  `PaperLib.ReidemeisterTorsion.areHomologousChains_equivalence`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.ofEulerChain_eq_iff`,
  `PaperLib.HomologicalComplex.aug_eq_zero_of_combinatorialEulerStructure`: augmentation vanishing
  and homology invariance of projected Euler structures.
* `PaperLib.ReidemeisterTorsion.EulerStructure.turaevRefinedTorsion_vadd`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.turaevRefinedTorsion_sub`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevComparison_trans`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDual_poincareDual`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDual_vadd`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.poincareDual_vsub`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevInvariant_eq`,
  `PaperLib.ReidemeisterTorsion.EulerStructure.farberTuraevInvariant_eq_of_eulerStructure`:
  torsor equivariance, comparison cocycle laws, Poincaré duality involution, and Euler-structure
  independence of the Farber–Turaev invariant.
* `PaperLib.ReidemeisterTorsion.farberTuraevPairing_symm`,
  `PaperLib.ReidemeisterTorsion.farberTuraevPairing_eq_zero_iff`: symmetry and nondegeneracy of the
  determinant-line scalar product.
* `PaperLib.ReidemeisterTorsion.isZero_digonChainComplex_X_add_three`,
  `PaperLib.ReidemeisterTorsion.not_nonempty_digonChainEulerStructure_one_zero`,
  `PaperLib.ReidemeisterTorsion.turaevRefinedTorsion_digon_one`: cellular digon evaluations and
  augmentation obstruction.

## References

* V. G. Turaev, *Euler structures, nonsingular vector fields, and torsions of Reidemeister type*
  (1990), Mathematics of the USSR-Izvestiya 34(3), 627-662, Sections 1-3.
* M. Farber and V. Turaev, *Poincaré-Reidemeister metric, Euler structures, and torsion* (2000),
  Journal für die reine und angewandte Mathematik 520, 195-225, Sections 2-4.
* V. Turaev, *Introduction to Combinatorial Torsions* (2001), Lectures in Mathematics ETH Zürich,
  Chapters I and VI.
* [H. Cartan and S. Eilenberg, *Homological algebra*][cartan-eilenberg-1956] (1956), Princeton
  University Press, Princeton, NJ, xv+390, Chapter IV, MR77480.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Chapter 2, Section 2.2, ISBN 0-521-79540-0, Zbl 1044.55001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Chapter I,
  Sections 2-5; Chapter XIII, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Euler structure, Reidemeister torsion, Farber-Turaev pairing, Poincaré duality, affine torsor,
chain complex
-/

public section

namespace PaperLib

/-! ### 1. Combinatorial Euler $0$-chains -/

section CombinatorialEulerZeroChains

namespace ReidemeisterTorsion

/-- For finite `Cell`, dimension function `d : Cell → ℕ`, and vertex map `v : Cell → V`,
`combinatorialEulerZeroChain d v x` is $\sum_{\sigma,\, v(\sigma) = x} (-1)^{d(\sigma)}$. -/
noncomputable def combinatorialEulerZeroChain {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) (x : V) : ℤ := by
  classical exact ∑ σ : Cell, if v σ = x then (-1 : ℤ) ^ d σ else 0

/-- Pointwise evaluation of `combinatorialEulerZeroChain` when `V` has decidable equality. -/
lemma combinatorialEulerZeroChain_apply {Cell V : Type*} [Fintype Cell] [DecidableEq V]
    (d : Cell → ℕ) (v : Cell → V) (x : V) :
    combinatorialEulerZeroChain d v x = ∑ σ : Cell, if v σ = x then (-1 : ℤ) ^ d σ else 0 := by
  simp only [combinatorialEulerZeroChain]; congr! 2

/-- Expression of `combinatorialEulerZeroChain` as a sum over the filtered `Finset` at `x`. -/
lemma combinatorialEulerZeroChain_eq_sum_filter {Cell V : Type*} [Fintype Cell] [DecidableEq V]
    (d : Cell → ℕ) (v : Cell → V) (x : V) :
    combinatorialEulerZeroChain d v x =
      ∑ σ ∈ Finset.univ.filter (fun σ : Cell ↦ v σ = x), (-1 : ℤ) ^ d σ := by
  rw [combinatorialEulerZeroChain_apply, Finset.sum_filter]

/-- If no cell in `Cell` maps to `x : V`, `combinatorialEulerZeroChain d v x` vanishes. -/
lemma combinatorialEulerZeroChain_eq_zero_of_forall_ne {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) (x : V) (h : ∀ σ : Cell, v σ ≠ x) :
    combinatorialEulerZeroChain d v x = 0 := by
  classical
  rw [combinatorialEulerZeroChain_apply]
  exact Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun hσ ↦ False.elim (h σ hσ)

/-- Shifting every cell dimension by `1` negates `combinatorialEulerZeroChain` at each vertex. -/
@[simp] lemma combinatorialEulerZeroChain_add_one {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) (x : V) :
    combinatorialEulerZeroChain (fun σ ↦ d σ + 1) v x = -combinatorialEulerZeroChain d v x := by
  classical
  simp only [combinatorialEulerZeroChain_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs
  · rw [pow_succ, mul_neg_one]
  · simp

/-- When `V` is finite, $\sum_{x \in V} e_0(d, v)(x)$ equals $\sum_{\sigma} (-1)^{d(\sigma)}$. -/
theorem sum_combinatorialEulerZeroChain {Cell V : Type*} [Fintype Cell] [Fintype V]
    (d : Cell → ℕ) (v : Cell → V) :
    (∑ x : V, combinatorialEulerZeroChain d v x) = ∑ σ : Cell, (-1 : ℤ) ^ d σ := by
  classical
  simp only [combinatorialEulerZeroChain_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; simp

end ReidemeisterTorsion

namespace Finsupp

open ReidemeisterTorsion

/-- For finite `Cell`, `d : Cell → ℕ`, and `v : Cell → V`, `PaperLib.Finsupp.combinatorialEuler d v`
is the finitely supported Euler $0$-chain $\sum_{\sigma} (-1)^{d(\sigma)} \delta_{v(\sigma)}$. -/
noncomputable def combinatorialEuler {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) : V →₀ ℤ :=
  ∑ σ : Cell, _root_.Finsupp.single (v σ) ((-1 : ℤ) ^ d σ)

/-- Evaluating `PaperLib.Finsupp.combinatorialEuler` at `x : V` agrees with
`PaperLib.ReidemeisterTorsion.combinatorialEulerZeroChain`. -/
@[simp, grind =] lemma combinatorialEuler_apply {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) (x : V) :
    combinatorialEuler d v x = combinatorialEulerZeroChain d v x := by
  classical
  dsimp only [combinatorialEuler]
  rw [_root_.Finsupp.finsetSum_apply, combinatorialEulerZeroChain_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ _root_.Finsupp.single_apply

/-- The support of `PaperLib.Finsupp.combinatorialEuler d v` in `Set V` lies in `Set.range v`. -/
lemma coe_support_combinatorialEuler_subset {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) :
    ((combinatorialEuler d v).support : Set V) ⊆ Set.range v := by
  intro x hx; rw [Finset.mem_coe, _root_.Finsupp.mem_support_iff, combinatorialEuler_apply] at hx
  by_contra h; rw [Set.mem_range, not_exists] at h
  exact hx (combinatorialEulerZeroChain_eq_zero_of_forall_ne d v x h)

/-- When `V` has decidable equality, `(PaperLib.Finsupp.combinatorialEuler d v).support` lies in
`Finset.univ.image v`. -/
lemma support_combinatorialEuler_subset {Cell V : Type*} [Fintype Cell] [DecidableEq V]
    (d : Cell → ℕ) (v : Cell → V) :
    (combinatorialEuler d v).support ⊆ Finset.univ.image v := by
  intro x hx
  rcases coe_support_combinatorialEuler_subset d v (Finset.mem_coe.mpr hx) with ⟨σ, rfl⟩
  exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩

/-- Shifting every cell dimension by `1` negates `PaperLib.Finsupp.combinatorialEuler`. -/
@[simp] lemma combinatorialEuler_add_one {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) :
    combinatorialEuler (fun σ ↦ d σ + 1) v = -combinatorialEuler d v := by
  ext x; simp

/-- Over any vertex type `V`, the `Finsupp.sum` augmentation of
`PaperLib.Finsupp.combinatorialEuler d v` equals the alternating Euler characteristic sum
$\sum_{\sigma} (-1)^{d(\sigma)}$. -/
theorem sum_combinatorialEuler {Cell V : Type*} [Fintype Cell]
    (d : Cell → ℕ) (v : Cell → V) :
    (combinatorialEuler d v).sum (fun _ c ↦ c) = ∑ σ : Cell, (-1 : ℤ) ^ d σ := by
  classical
  dsimp only [combinatorialEuler]
  exact (_root_.Finsupp.sum_finsetSum_index (h := fun (_ : V) (c : ℤ) ↦ c) (fun _ ↦ rfl)
    (fun _ _ _ ↦ rfl)).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ _root_.Finsupp.sum_single_index rfl)

end Finsupp

end CombinatorialEulerZeroChains

/-! ### 2. Euler $1$-chains, homologous chains, and combinatorial Euler structures -/

namespace ReidemeisterTorsion

section EulerChainsAndAugmentation

variable {Q₁ C₀ G : Type*} [AddCommMonoid Q₁] [AddCommMonoid C₀] [AddCommMonoid G]

/-- Given `d : Q₁ →+ C₀` and `e₀ : C₀`, `ξ : Q₁` is an Euler $1$-chain for `(d, e₀)` if
`d ξ = e₀`. -/
@[expose] def IsEulerChain (d : Q₁ →+ C₀) (e₀ : C₀) (ξ : Q₁) : Prop := d ξ = e₀

/-- Characterization of `IsEulerChain d e₀ ξ` as `d ξ = e₀`. -/
@[grind =] lemma isEulerChain_iff (d : Q₁ →+ C₀) (e₀ : C₀) (ξ : Q₁) :
    IsEulerChain d e₀ ξ ↔ d ξ = e₀ := by
  exact Iff.rfl

/-- If `ε : C₀ →+ G` satisfies `ε.comp d = 0` and `ξ : Q₁` is an Euler $1$-chain for `(d, e₀)`,
then `ε e₀ = 0`. -/
theorem aug_eq_zero_of_isEulerChain {d : Q₁ →+ C₀} {ε : C₀ →+ G} (hε : ε.comp d = 0)
    {e₀ : C₀} {ξ : Q₁} (hξ : IsEulerChain d e₀ ξ) : ε e₀ = 0 := by
  rw [isEulerChain_iff] at hξ
  rw [← hξ, ← AddMonoidHom.comp_apply, hε, AddMonoidHom.zero_apply]

end EulerChainsAndAugmentation

section HomologousChains

variable {C₂ C₁ C₀ : Type*} [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]

/-- Two $1$-chains `ξ₁, ξ₂ : C₁` are homologous under `d₂ : C₂ →+ C₁` if `ξ₁ - ξ₂ ∈ d₂.range`. -/
@[expose] def AreHomologousChains (d₂ : C₂ →+ C₁) (ξ₁ ξ₂ : C₁) : Prop := ξ₁ - ξ₂ ∈ d₂.range

/-- Characterization of `AreHomologousChains d₂ ξ₁ ξ₂` as `ξ₁ - ξ₂ ∈ d₂.range`. -/
@[grind =] lemma areHomologousChains_iff (d₂ : C₂ →+ C₁) (ξ₁ ξ₂ : C₁) :
    AreHomologousChains d₂ ξ₁ ξ₂ ↔ ξ₁ - ξ₂ ∈ d₂.range := by
  exact Iff.rfl

/-- Homology of $1$-chains with respect to `d₂` is reflexive. -/
lemma areHomologousChains_refl (d₂ : C₂ →+ C₁) (ξ : C₁) :
    AreHomologousChains d₂ ξ ξ := by
  simp [areHomologousChains_iff]

/-- Homology of $1$-chains with respect to `d₂` is symmetric. -/
lemma AreHomologousChains.symm {d₂ : C₂ →+ C₁} {ξ₁ ξ₂ : C₁}
    (h : AreHomologousChains d₂ ξ₁ ξ₂) : AreHomologousChains d₂ ξ₂ ξ₁ := by
  rw [areHomologousChains_iff] at h ⊢; simpa using d₂.range.neg_mem h

/-- Homology of $1$-chains with respect to `d₂` is transitive. -/
lemma AreHomologousChains.trans {d₂ : C₂ →+ C₁} {ξ₁ ξ₂ ξ₃ : C₁}
    (h₁₂ : AreHomologousChains d₂ ξ₁ ξ₂) (h₂₃ : AreHomologousChains d₂ ξ₂ ξ₃) :
    AreHomologousChains d₂ ξ₁ ξ₃ := by
  rw [areHomologousChains_iff] at h₁₂ h₂₃ ⊢; simpa using d₂.range.add_mem h₁₂ h₂₃

/-- For any `d₂ : C₂ →+ C₁`, `AreHomologousChains d₂` is an equivalence relation on `C₁`. -/
theorem areHomologousChains_equivalence (d₂ : C₂ →+ C₁) : Equivalence (AreHomologousChains d₂) :=
  ⟨areHomologousChains_refl d₂, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- The `Setoid` on `C₁` induced by homology of $1$-chains under `d₂ : C₂ →+ C₁`. -/
@[expose] def areHomologousChainsSetoid (d₂ : C₂ →+ C₁) : Setoid C₁ where
  r := AreHomologousChains d₂
  iseqv := areHomologousChains_equivalence d₂

/-- The underlying relation of `areHomologousChainsSetoid d₂` is `AreHomologousChains d₂`. -/
@[simp] lemma areHomologousChainsSetoid_rel (d₂ : C₂ →+ C₁) (ξ₁ ξ₂ : C₁) :
    (areHomologousChainsSetoid d₂).r ξ₁ ξ₂ ↔ AreHomologousChains d₂ ξ₁ ξ₂ := by
  rfl

/-- Whenever `d₁.comp d₂ = 0`, homologous $1$-chains have the same boundary under `d₁`. -/
lemma apply_eq_of_areHomologousChains {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    {ξ₁ ξ₂ : C₁} (h : AreHomologousChains d₂ ξ₁ ξ₂) : d₁ ξ₁ = d₁ ξ₂ := by
  rw [areHomologousChains_iff] at h
  rcases h with ⟨c₂, hc₂⟩
  have hsub : d₁ (ξ₁ - ξ₂) = 0 := by
    rw [← hc₂, ← AddMonoidHom.comp_apply, hd, AddMonoidHom.zero_apply]
  rwa [map_sub, sub_eq_zero] at hsub

/-- Whenever `d₁.comp d₂ = 0`, homologous $1$-chains satisfy `IsEulerChain d₁ e₀` equivalently. -/
lemma isEulerChain_iff_of_areHomologousChains {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀}
    (hd : d₁.comp d₂ = 0) {e₀ : C₀} {ξ₁ ξ₂ : C₁} (h : AreHomologousChains d₂ ξ₁ ξ₂) :
    IsEulerChain d₁ e₀ ξ₁ ↔ IsEulerChain d₁ e₀ ξ₂ := by
  simp only [isEulerChain_iff, apply_eq_of_areHomologousChains hd h]

/-- For composable `d₂ : C₂ →+ C₁` and `d₁ : C₁ →+ C₀` with `d₁.comp d₂ = 0`, `d₁` descends to
`(C₁ ⧸ d₂.range) →+ C₀`. -/
@[expose] def descendedBoundary {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0) :
    (C₁ ⧸ d₂.range) →+ C₀ :=
  QuotientAddGroup.lift d₂.range d₁ (by
    rintro _ ⟨c₂, rfl⟩
    rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, hd, AddMonoidHom.zero_apply])

/-- Evaluation of `descendedBoundary hd` on a quotient class `QuotientAddGroup.mk c₁`. -/
@[simp, grind =] lemma descendedBoundary_mk {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    (c₁ : C₁) : descendedBoundary hd (QuotientAddGroup.mk c₁) = d₁ c₁ := rfl

end HomologousChains

section EulerStructureTorsor

/-- For additive commutative groups `Q₁, C₀`, boundary `d : Q₁ →+ C₀`, and `e₀ : C₀`, a
combinatorial Euler structure in $\mathrm{Eul}(d, e_0)$ is an element `val : Q₁` with
`d val = e₀`. -/
@[ext] structure EulerStructure {Q₁ C₀ : Type*} [AddCommGroup Q₁] [AddCommGroup C₀]
    (d : Q₁ →+ C₀) (e₀ : C₀) where
  /-- The underlying chain class $\underline{\mathfrak{e}} \in Q_1$ of an Euler structure. -/
  val : Q₁
  /-- The boundary condition $d(\underline{\mathfrak{e}}) = e_0$. -/
  boundary_val : d val = e₀

section CycleTranslation

variable {Q₁ C₀ : Type*} [AddCommGroup Q₁] [AddCommGroup C₀]

/-- The difference of any two Euler $1$-chains for `(d, e₀)` lies in `d.ker`. -/
lemma IsEulerChain.sub_mem_ker {d : Q₁ →+ C₀} {e₀ : C₀} {ξ₁ ξ₂ : Q₁}
    (h₁ : IsEulerChain d e₀ ξ₁) (h₂ : IsEulerChain d e₀ ξ₂) : ξ₁ - ξ₂ ∈ d.ker := by
  rw [isEulerChain_iff] at h₁ h₂
  rw [AddMonoidHom.mem_ker, map_sub, h₁, h₂, sub_self]

/-- Translating an Euler $1$-chain for `(d, e₀)` by `z ∈ d.ker` yields an Euler $1$-chain. -/
lemma IsEulerChain.add_of_mem_ker {d : Q₁ →+ C₀} {e₀ : C₀} {z ξ : Q₁}
    (hz : z ∈ d.ker) (hξ : IsEulerChain d e₀ ξ) : IsEulerChain d e₀ (z + ξ) := by
  rw [isEulerChain_iff] at hξ ⊢; rw [map_add, hz, zero_add, hξ]

end CycleTranslation

namespace EulerStructure

section Torsor

variable {Q₁ C₀ : Type*} [AddCommGroup Q₁] [AddCommGroup C₀]

/-- The underlying chain class of `EulerStructure.mk val h` is `val`. -/
@[simp] lemma val_mk (d : Q₁ →+ C₀) (e₀ : C₀) (val : Q₁) (h : d val = e₀) :
    (EulerStructure.mk val h : EulerStructure d e₀).val = val := rfl

/-- Applying `d` to the underlying chain class `e.val` yields `e₀`. -/
@[simp] lemma apply_val {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀) : d e.val = e₀ :=
  e.boundary_val

/-- The underlying chain class `e.val` is an Euler $1$-chain for `(d, e₀)`. -/
lemma isEulerChain_val {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀) :
    IsEulerChain d e₀ e.val := e.boundary_val

/-- Canonical equivalence between `EulerStructure d e₀` and `{ ξ : Q₁ // IsEulerChain d e₀ ξ }`. -/
@[expose, simps] def equivSubtype (d : Q₁ →+ C₀) (e₀ : C₀) :
    EulerStructure d e₀ ≃ { ξ : Q₁ // IsEulerChain d e₀ ξ } where
  toFun e := ⟨e.val, e.boundary_val⟩
  invFun ξ := ⟨ξ.1, ξ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Translation action of `d.ker` on `EulerStructure d e₀` via `(h +ᵥ e).val = ↑h + e.val`. -/
instance instVAddKer (d : Q₁ →+ C₀) (e₀ : C₀) : VAdd d.ker (EulerStructure d e₀) where
  vadd h e := ⟨↑h + e.val, by rw [map_add, h.2, zero_add, e.boundary_val]⟩

/-- The underlying chain class of `h +ᵥ e` is `↑h + e.val`. -/
@[simp, grind =] lemma vadd_val {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker) (e : EulerStructure d e₀) :
    (h +ᵥ e).val = ↑h + e.val := by
  rfl

/-- Affine difference `e₁ -ᵥ e₂ : d.ker` of two Euler structures in `EulerStructure d e₀`. -/
instance instVSubKer (d : Q₁ →+ C₀) (e₀ : C₀) : VSub d.ker (EulerStructure d e₀) where
  vsub e₁ e₂ := ⟨e₁.val - e₂.val,
    by rw [AddMonoidHom.mem_ker, map_sub, e₁.boundary_val, e₂.boundary_val, sub_self]⟩

/-- Coercing the affine difference `e₁ -ᵥ e₂ : d.ker` to `Q₁` yields `e₁.val - e₂.val`. -/
@[simp, grind =] lemma coe_vsub {d : Q₁ →+ C₀} {e₀ : C₀} (e₁ e₂ : EulerStructure d e₀) :
    ↑(e₁ -ᵥ e₂ : d.ker) = e₁.val - e₂.val := by
  rfl

/-- Whenever `EulerStructure d e₀` is nonempty, `d.ker` acts on it as an `AddTorsor`. -/
instance instAddTorsor (d : Q₁ →+ C₀) (e₀ : C₀) [Nonempty (EulerStructure d e₀)] :
    AddTorsor d.ker (EulerStructure d e₀) where
  zero_vadd e := by ext; simp
  add_vadd h₁ h₂ e := by ext; simp [add_assoc]
  vsub_vadd' e₁ e₂ := by ext; simp
  vadd_vsub' h e := by ext; simp

/-- A basepoint `eBase : EulerStructure d e₀` induces `d.ker ≃ EulerStructure d e₀` via
`h ↦ h +ᵥ eBase`. -/
def equivKer {d : Q₁ →+ C₀} {e₀ : C₀} (eBase : EulerStructure d e₀) :
    d.ker ≃ EulerStructure d e₀ :=
  have : Nonempty (EulerStructure d e₀) := ⟨eBase⟩
  Equiv.vaddConst eBase

/-- Forward evaluation of `eBase.equivKer` at `h : d.ker`. -/
@[simp, grind =] lemma equivKer_apply {d : Q₁ →+ C₀} {e₀ : C₀} (eBase : EulerStructure d e₀)
    (h : d.ker) : eBase.equivKer h = h +ᵥ eBase := by
  rfl

/-- Inverse evaluation of `eBase.equivKer` at `e : EulerStructure d e₀`. -/
@[simp, grind =] lemma equivKer_symm_apply {d : Q₁ →+ C₀} {e₀ : C₀}
    (eBase e : EulerStructure d e₀) : eBase.equivKer.symm e = e -ᵥ eBase := by
  rfl

/-- Evaluating `eBase.equivKer` at `0 : d.ker` recovers `eBase`. -/
lemma equivKer_zero {d : Q₁ →+ C₀} {e₀ : C₀} (eBase : EulerStructure d e₀) :
    eBase.equivKer 0 = eBase := by
  have : Nonempty (EulerStructure d e₀) := ⟨eBase⟩
  simp

end Torsor

section QuotientDescent

variable {C₂ C₁ C₀ : Type*} [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]

/-- Given `d₁.comp d₂ = 0`, every Euler $1$-chain `ξ : C₁` for `(d₁, e₀)` projects to a
combinatorial Euler structure in `C₁ ⧸ d₂.range`. -/
def ofEulerChain {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    {e₀ : C₀} (ξ : C₁) (hξ : IsEulerChain d₁ e₀ ξ) : EulerStructure (descendedBoundary hd) e₀ :=
  ⟨QuotientAddGroup.mk ξ, hξ⟩

/-- The underlying quotient class of `ofEulerChain hd ξ hξ` is `QuotientAddGroup.mk ξ`. -/
@[simp, grind =] lemma val_ofEulerChain {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    {e₀ : C₀} (ξ : C₁) (hξ : IsEulerChain d₁ e₀ ξ) :
    (ofEulerChain hd ξ hξ).val = QuotientAddGroup.mk ξ := by
  rfl

/-- Two Euler $1$-chains determine the same projected Euler structure in `C₁ ⧸ d₂.range` if and
only if they are homologous under `d₂`. -/
theorem ofEulerChain_eq_iff {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    {e₀ : C₀} {ξ₁ ξ₂ : C₁} (hξ₁ : IsEulerChain d₁ e₀ ξ₁) (hξ₂ : IsEulerChain d₁ e₀ ξ₂) :
    ofEulerChain hd ξ₁ hξ₁ = ofEulerChain hd ξ₂ hξ₂ ↔ AreHomologousChains d₂ ξ₁ ξ₂ := by
  rw [EulerStructure.ext_iff, val_ofEulerChain, val_ofEulerChain, QuotientAddGroup.eq,
    areHomologousChains_iff]
  constructor <;> intro h
  · have hneg := d₂.range.neg_mem h; rwa [show -(-ξ₁ + ξ₂) = ξ₁ - ξ₂ by abel] at hneg
  · have hneg := d₂.range.neg_mem h; rwa [show -(ξ₁ - ξ₂) = -ξ₁ + ξ₂ by abel] at hneg

/-- The affine difference of two projected Euler structures has quotient class
`QuotientAddGroup.mk (ξ₁ - ξ₂)`. -/
@[grind =] lemma ofEulerChain_vsub_coe {d₂ : C₂ →+ C₁} {d₁ : C₁ →+ C₀} (hd : d₁.comp d₂ = 0)
    {e₀ : C₀} {ξ₁ ξ₂ : C₁} (hξ₁ : IsEulerChain d₁ e₀ ξ₁) (hξ₂ : IsEulerChain d₁ e₀ ξ₂) :
    ((ofEulerChain hd ξ₁ hξ₁ -ᵥ ofEulerChain hd ξ₂ hξ₂ : (descendedBoundary hd).ker) :
        C₁ ⧸ d₂.range) = QuotientAddGroup.mk (ξ₁ - ξ₂) := by
  rfl

end QuotientDescent

end EulerStructure

end EulerStructureTorsor

end ReidemeisterTorsion

/-! ### 3. Bridges to `CategoryTheory.ShortComplex` and `HomologicalComplex` -/

section ShortComplexAndChainComplexBridges

open _root_.CategoryTheory

universe u

namespace CategoryTheory.ShortComplex

/-- For any short complex $S = (X_1 \xrightarrow{f} X_2 \xrightarrow{g} X_3)$ in `Ab`, `S.g`
descends modulo `S.f.hom.range` to `(S.X₂ ⧸ S.f.hom.range) →+ S.X₃`. -/
@[expose] def descendedBoundary (S : _root_.CategoryTheory.ShortComplex Ab.{u}) :
    (S.X₂ ⧸ S.f.hom.range) →+ S.X₃ :=
  ReidemeisterTorsion.descendedBoundary (d₂ := S.f.hom) (d₁ := S.g.hom)
    (congrArg AddCommGrpCat.Hom.hom S.zero)

/-- Evaluation of `PaperLib.CategoryTheory.ShortComplex.descendedBoundary` on a quotient class
`QuotientAddGroup.mk x₂`. -/
@[simp, grind =] lemma descendedBoundary_mk (S : _root_.CategoryTheory.ShortComplex Ab.{u})
    (x₂ : S.X₂) : descendedBoundary S (QuotientAddGroup.mk x₂) = S.g.hom x₂ := rfl

/-- For any short complex `S` in `Ab`, `S.g.hom.ker ⧸ S.abToCycles.range` is canonically additively
isomorphic to `(descendedBoundary S).ker`. -/
def cyclesQuotientAddEquivKer (S : _root_.CategoryTheory.ShortComplex Ab.{u}) :
    (S.g.hom.ker ⧸ S.abToCycles.range) ≃+ (descendedBoundary S).ker where
  toFun := QuotientAddGroup.lift S.abToCycles.range
    (AddMonoidHom.mk' (fun z ↦ ⟨QuotientAddGroup.mk (z : S.X₂), z.prop⟩) fun _ _ ↦ rfl)
    (by rintro _ ⟨x, rfl⟩; ext; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩)
  invFun q := Quotient.hrecOn q.val
    (motive := fun u ↦ descendedBoundary S u = 0 → (S.g.hom.ker ⧸ S.abToCycles.range))
    (fun c₂ hc ↦ QuotientAddGroup.mk ⟨c₂, hc⟩)
    (fun a b hab ↦ Function.hfunext
      (congrArg (fun u ↦ descendedBoundary S u = 0)
        (Quotient.sound hab : (QuotientAddGroup.mk a : S.X₂ ⧸ S.f.hom.range) = _))
      (fun _ _ _ ↦ heq_of_eq <| QuotientAddGroup.eq.mpr <| by
        rcases QuotientAddGroup.leftRel_apply.mp hab with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩))
    q.prop
  left_inv z := QuotientAddGroup.induction_on z fun _ ↦ rfl
  right_inv := by rintro ⟨u, hu⟩; exact QuotientAddGroup.induction_on u (fun _ _ ↦ rfl) hu
  map_add' := map_add _

/-- Forward evaluation of `cyclesQuotientAddEquivKer S` on a cycle class `QuotientAddGroup.mk z`. -/
@[simp, grind =] lemma cyclesQuotientAddEquivKer_mk
    (S : _root_.CategoryTheory.ShortComplex Ab.{u}) (z : S.g.hom.ker) :
    (cyclesQuotientAddEquivKer S (QuotientAddGroup.mk z) : S.X₂ ⧸ S.f.hom.range) =
      QuotientAddGroup.mk (z : S.X₂) := by
  rfl

/-- Inverse evaluation of `cyclesQuotientAddEquivKer S` on a cycle coset representative. -/
@[simp, grind =] lemma cyclesQuotientAddEquivKer_symm_mk
    (S : _root_.CategoryTheory.ShortComplex Ab.{u}) (c₂ : S.X₂) (hc₂ : S.g.hom c₂ = 0) :
    (cyclesQuotientAddEquivKer S).symm ⟨QuotientAddGroup.mk c₂, hc₂⟩ =
      QuotientAddGroup.mk ⟨c₂, hc₂⟩ := by
  rfl

/-- For any short complex `S` in `Ab`, `S.homology` is canonically additively isomorphic to
`(descendedBoundary S).ker`. -/
noncomputable def homologyAddEquivKerDescend (S : _root_.CategoryTheory.ShortComplex Ab.{u}) :
    S.homology ≃+ (descendedBoundary S).ker :=
  S.abHomologyIso.addCommGroupIsoToAddEquiv.trans (cyclesQuotientAddEquivKer S)

/-- Forward evaluation of `homologyAddEquivKerDescend S` at `h : S.homology`. -/
@[simp, grind =] lemma homologyAddEquivKerDescend_apply
    (S : _root_.CategoryTheory.ShortComplex Ab.{u}) (h : S.homology) :
    homologyAddEquivKerDescend S h = cyclesQuotientAddEquivKer S (S.abHomologyIso.hom h) := by
  rfl

/-- Inverse evaluation of `homologyAddEquivKerDescend S` at `k : (descendedBoundary S).ker`. -/
@[simp, grind =] lemma homologyAddEquivKerDescend_symm_apply
    (S : _root_.CategoryTheory.ShortComplex Ab.{u}) (k : (descendedBoundary S).ker) :
    (homologyAddEquivKerDescend S).symm k =
      S.abHomologyIso.inv ((cyclesQuotientAddEquivKer S).symm k) := by
  rfl

end CategoryTheory.ShortComplex

namespace HomologicalComplex

open ReidemeisterTorsion

/-- Combinatorial Euler structures of an $\mathbb{N}$-graded chain complex `K` in `Ab` relative to
`e₀ : K.X 0`, wrapping
`EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀` with a canonical
`AddTorsor (K.homology 1)` action. -/
@[ext] structure CombinatorialEulerStructure (K : ChainComplex Ab.{u} ℕ) (e₀ : K.X 0) where
  /-- The underlying `EulerStructure` for `descendedBoundary (K.sc' 2 1 0)` and `e₀`. -/
  toEulerStructure : EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀

/-- Canonical equivalence between `CombinatorialEulerStructure K e₀` and
`EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀`. -/
@[expose, simps] def CombinatorialEulerStructure.equivEulerStructure
    (K : ChainComplex Ab.{u} ℕ) (e₀ : K.X 0) :
    CombinatorialEulerStructure K e₀ ≃
      EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀ where
  toFun := CombinatorialEulerStructure.toEulerStructure
  invFun e := ⟨e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical additive isomorphism identifying `K.homology 1` with
`(CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)).ker`. -/
noncomputable def homologyOneAddEquivKerDescend (K : ChainComplex Ab.{u} ℕ) :
    K.homology 1 ≃+ (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)).ker :=
  (K.homologyIsoSc' 2 1 0 (ChainComplex.prev ℕ 1)
    (ChainComplex.next_nat_succ 0)).addCommGroupIsoToAddEquiv.trans
    (CategoryTheory.ShortComplex.homologyAddEquivKerDescend (K.sc' 2 1 0))

/-- Forward evaluation of `homologyOneAddEquivKerDescend K` at `h : K.homology 1`. -/
lemma homologyOneAddEquivKerDescend_apply (K : ChainComplex Ab.{u} ℕ)
    (h : K.homology 1) :
    homologyOneAddEquivKerDescend K h =
      CategoryTheory.ShortComplex.homologyAddEquivKerDescend (K.sc' 2 1 0)
        ((K.homologyIsoSc' 2 1 0 (ChainComplex.prev ℕ 1)
          (ChainComplex.next_nat_succ 0)).hom h) := by
  rfl

/-- Inverse evaluation of `homologyOneAddEquivKerDescend K` at a kernel element of the descended
boundary. -/
lemma homologyOneAddEquivKerDescend_symm_apply (K : ChainComplex Ab.{u} ℕ)
    (k : (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)).ker) :
    (homologyOneAddEquivKerDescend K).symm k =
      (K.homologyIsoSc' 2 1 0 (ChainComplex.prev ℕ 1) (ChainComplex.next_nat_succ 0)).inv
        ((CategoryTheory.ShortComplex.homologyAddEquivKerDescend (K.sc' 2 1 0)).symm k) := by
  rfl

/-- Translation action of `K.homology 1` on `CombinatorialEulerStructure K e₀`. -/
noncomputable instance instVAddHomologyCombinatorialEulerStructure
    (K : ChainComplex Ab.{u} ℕ) (e₀ : K.X 0) :
    VAdd (K.homology 1) (CombinatorialEulerStructure K e₀) where
  vadd h e := ⟨homologyOneAddEquivKerDescend K h +ᵥ e.toEulerStructure⟩

/-- Action of `h : K.homology 1` on `e : CombinatorialEulerStructure K e₀` via
`toEulerStructure`. -/
@[simp, grind =] lemma CombinatorialEulerStructure.vadd_toEulerStructure
    {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0}
    (h : K.homology 1) (e : CombinatorialEulerStructure K e₀) :
    (h +ᵥ e).toEulerStructure = homologyOneAddEquivKerDescend K h +ᵥ e.toEulerStructure := by
  rfl

/-- Affine difference `e₁ -ᵥ e₂ : K.homology 1` of two combinatorial Euler structures on `K`. -/
noncomputable instance instVSubHomologyCombinatorialEulerStructure
    (K : ChainComplex Ab.{u} ℕ) (e₀ : K.X 0) :
    VSub (K.homology 1) (CombinatorialEulerStructure K e₀) where
  vsub e₁ e₂ :=
    (homologyOneAddEquivKerDescend K).symm (e₁.toEulerStructure -ᵥ e₂.toEulerStructure)

/-- Formula for the affine difference `e₁ -ᵥ e₂` in `K.homology 1`. -/
@[simp, grind =] lemma CombinatorialEulerStructure.vsub_eq {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0}
    (e₁ e₂ : CombinatorialEulerStructure K e₀) :
    e₁ -ᵥ e₂ =
      (homologyOneAddEquivKerDescend K).symm (e₁.toEulerStructure -ᵥ e₂.toEulerStructure) := by
  rfl

/-- Whenever `CombinatorialEulerStructure K e₀` is nonempty, `K.homology 1` acts on it as an
`AddTorsor`. -/
noncomputable instance instAddTorsorCombinatorialEulerStructure
    (K : ChainComplex Ab.{u} ℕ) (e₀ : K.X 0) [Nonempty (CombinatorialEulerStructure K e₀)] :
    AddTorsor (K.homology 1) (CombinatorialEulerStructure K e₀) where
  zero_vadd e := by
    have : Nonempty
        (EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀) :=
      ⟨e.toEulerStructure⟩
    ext; simp
  add_vadd h₁ h₂ e := by
    have : Nonempty
        (EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀) :=
      ⟨e.toEulerStructure⟩
    ext; simp [add_assoc]
  vsub_vadd' e₁ e₂ := by
    have : Nonempty
        (EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀) :=
      ⟨e₁.toEulerStructure⟩
    ext; simp
  vadd_vsub' h e := by
    have : Nonempty
        (EulerStructure (CategoryTheory.ShortComplex.descendedBoundary (K.sc' 2 1 0)) e₀) :=
      ⟨e.toEulerStructure⟩
    simp

/-- A basepoint `eBase : CombinatorialEulerStructure K e₀` induces
`K.homology 1 ≃ CombinatorialEulerStructure K e₀` via `h ↦ h +ᵥ eBase`. -/
noncomputable def CombinatorialEulerStructure.equivHomology
    {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0} (eBase : CombinatorialEulerStructure K e₀) :
    K.homology 1 ≃ CombinatorialEulerStructure K e₀ :=
  have : Nonempty (CombinatorialEulerStructure K e₀) := ⟨eBase⟩
  Equiv.vaddConst eBase

/-- Forward evaluation of `eBase.equivHomology` at `h : K.homology 1`. -/
@[simp, grind =] lemma CombinatorialEulerStructure.equivHomology_apply
    {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0} (eBase : CombinatorialEulerStructure K e₀)
    (h : K.homology 1) : eBase.equivHomology h = h +ᵥ eBase := by
  rfl

/-- Inverse evaluation of `eBase.equivHomology` at `e : CombinatorialEulerStructure K e₀`. -/
@[simp, grind =] lemma CombinatorialEulerStructure.equivHomology_symm_apply
    {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0} (eBase e : CombinatorialEulerStructure K e₀) :
    eBase.equivHomology.symm e = e -ᵥ eBase := by
  rfl

/-- Evaluating `eBase.equivHomology` at `0 : K.homology 1` recovers `eBase`. -/
lemma CombinatorialEulerStructure.equivHomology_zero
    {K : ChainComplex Ab.{u} ℕ} {e₀ : K.X 0} (eBase : CombinatorialEulerStructure K e₀) :
    eBase.equivHomology 0 = eBase := by
  have : Nonempty (CombinatorialEulerStructure K e₀) := ⟨eBase⟩
  simp

/-- If `K : ChainComplex Ab ℕ` with augmentation `ε : K.X 0 ⟶ G` (`K.d 1 0 ≫ ε = 0`) admits a
combinatorial Euler structure for `e₀ : K.X 0`, then `ε e₀ = 0`. -/
theorem aug_eq_zero_of_combinatorialEulerStructure
    {K : ChainComplex Ab.{u} ℕ} {G : Ab.{u}} {ε : K.X 0 ⟶ G} (hε : K.d 1 0 ≫ ε = 0)
    {e₀ : K.X 0} (e : CombinatorialEulerStructure K e₀) : ε e₀ = 0 := by
  rcases QuotientAddGroup.mk_surjective e.toEulerStructure.val with ⟨c₁, hc₁⟩
  have hd : (K.d 1 0) c₁ = e₀ := by
    have hb := e.toEulerStructure.boundary_val
    rwa [← hc₁, CategoryTheory.ShortComplex.descendedBoundary_mk] at hb
  rw [← hd, ← AddCommGrpCat.comp_apply, hε]; rfl

end HomologicalComplex

end ShortComplexAndChainComplexBridges

/-! ### 4. Refined Reidemeister torsion, Poincaré duality, and the Farber–Turaev pairing -/

namespace ReidemeisterTorsion

namespace EulerStructure

section RefinedTorsionAndDuality

variable {C₀ Q₁ A : Type*} [AddCommGroup C₀] [AddCommGroup Q₁] [AddCommGroup A]

/-- Turaev's refined Reidemeister torsion $\tau(\varphi, \beta_0, \mathfrak{e}, \omega) =
(\omega : \mathbb{Z}) \cdot \beta_0 + \varphi(\underline{\mathfrak{e}}) \in A$ for `e`, chain
valuation `φ : Q₁ →+ A`, base shift `β₀ : A`, and homology orientation sign `ω : ℤˣ`. -/
def turaevRefinedTorsion {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) : A := (ω : ℤ) • β₀ + φ e.val

/-- Pointwise formula for `EulerStructure.turaevRefinedTorsion`. -/
lemma turaevRefinedTorsion_apply {d : Q₁ →+ C₀} {e₀ : C₀}
    (e : EulerStructure d e₀) (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) :
    e.turaevRefinedTorsion φ β₀ ω = (ω : ℤ) • β₀ + φ e.val := by
  rfl

/-- Under `h : d.ker` acting on `EulerStructure d e₀`, Turaev's refined torsion shifts by
`φ ↑h`. -/
theorem turaevRefinedTorsion_vadd {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker)
    (e : EulerStructure d e₀) (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) :
    (h +ᵥ e).turaevRefinedTorsion φ β₀ ω = φ ↑h + e.turaevRefinedTorsion φ β₀ ω := by
  simp only [turaevRefinedTorsion_apply, vadd_val, map_add]; abel

/-- The difference of Turaev's refined torsions at `e₁, e₂` with orientation `ω` equals
`φ ↑(e₁ -ᵥ e₂)`. -/
theorem turaevRefinedTorsion_sub {d : Q₁ →+ C₀} {e₀ : C₀} (e₁ e₂ : EulerStructure d e₀)
    (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) :
    e₁.turaevRefinedTorsion φ β₀ ω - e₂.turaevRefinedTorsion φ β₀ ω = φ ↑(e₁ -ᵥ e₂ : d.ker) := by
  simp only [turaevRefinedTorsion_apply, coe_vsub, map_sub]; abel

/-- Reversing `ω ↦ -ω` shifts Turaev's refined torsion by `-(2 * (ω : ℤ)) • β₀`. -/
lemma turaevRefinedTorsion_neg_orientation {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) :
    e.turaevRefinedTorsion φ β₀ (-ω) = e.turaevRefinedTorsion φ β₀ ω - (2 * (ω : ℤ)) • β₀ := by
  simp only [turaevRefinedTorsion_apply, Units.val_neg, neg_smul, two_mul, add_smul]; abel

/-- The Farber–Turaev comparison pairing $\Delta_\varphi(\mathfrak{e}_1, \mathfrak{e}_2) =
\varphi(\mathfrak{e}_1 -_{\mathrm{v}} \mathfrak{e}_2) \in A$ along `φ : Q₁ →+ A`. -/
def farberTuraevComparison {d : Q₁ →+ C₀} {e₀ : C₀} (e₁ e₂ : EulerStructure d e₀)
    (φ : Q₁ →+ A) : A := φ ↑(e₁ -ᵥ e₂ : d.ker)

/-- Evaluation of `EulerStructure.farberTuraevComparison` as `φ (e₁.val - e₂.val)`. -/
lemma farberTuraevComparison_apply {d : Q₁ →+ C₀} {e₀ : C₀}
    (e₁ e₂ : EulerStructure d e₀) (φ : Q₁ →+ A) :
    farberTuraevComparison e₁ e₂ φ = φ (e₁.val - e₂.val) := by
  rfl

/-- The difference of Turaev's refined torsions at `e₁, e₂` equals `farberTuraevComparison`. -/
lemma turaevRefinedTorsion_sub_eq_farberTuraevComparison {d : Q₁ →+ C₀} {e₀ : C₀}
    (e₁ e₂ : EulerStructure d e₀) (φ : Q₁ →+ A) (β₀ : A) (ω : ℤˣ) :
    e₁.turaevRefinedTorsion φ β₀ ω - e₂.turaevRefinedTorsion φ β₀ ω =
      farberTuraevComparison e₁ e₂ φ :=
  turaevRefinedTorsion_sub e₁ e₂ φ β₀ ω

/-- The Farber–Turaev comparison pairing vanishes on identical Euler structures. -/
@[simp] lemma farberTuraevComparison_self {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (φ : Q₁ →+ A) : farberTuraevComparison e e φ = 0 := by
  simp [farberTuraevComparison_apply]

/-- Antisymmetry of the Farber–Turaev comparison pairing under swapping `e₁` and `e₂`. -/
lemma farberTuraevComparison_symm {d : Q₁ →+ C₀} {e₀ : C₀} (e₁ e₂ : EulerStructure d e₀)
    (φ : Q₁ →+ A) : farberTuraevComparison e₁ e₂ φ = -farberTuraevComparison e₂ e₁ φ := by
  simp only [farberTuraevComparison_apply, ← map_neg, neg_sub]

/-- Additive $1$-cocycle (Chasles) identity for the Farber–Turaev comparison pairing. -/
theorem farberTuraevComparison_trans {d : Q₁ →+ C₀} {e₀ : C₀}
    (e₁ e₂ e₃ : EulerStructure d e₀) (φ : Q₁ →+ A) :
    farberTuraevComparison e₁ e₂ φ + farberTuraevComparison e₂ e₃ φ =
      farberTuraevComparison e₁ e₃ φ := by
  simp only [farberTuraevComparison_apply, ← map_add, sub_add_sub_cancel]

/-- Left `d.ker`-equivariance of the Farber–Turaev comparison pairing. -/
lemma farberTuraevComparison_vadd_left {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker)
    (e₁ e₂ : EulerStructure d e₀) (φ : Q₁ →+ A) :
    farberTuraevComparison (h +ᵥ e₁) e₂ φ = φ ↑h + farberTuraevComparison e₁ e₂ φ := by
  simp only [farberTuraevComparison_apply, vadd_val, add_sub_assoc, map_add]

/-- Right `d.ker`-equivariance of the Farber–Turaev comparison pairing. -/
lemma farberTuraevComparison_vadd_right {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker)
    (e₁ e₂ : EulerStructure d e₀) (φ : Q₁ →+ A) :
    farberTuraevComparison e₁ (h +ᵥ e₂) φ = farberTuraevComparison e₁ e₂ φ - φ ↑h := by
  simp only [farberTuraevComparison_apply, vadd_val, sub_add_eq_sub_sub, sub_right_comm, map_sub]

/-- Given `c : Q₁` with `d c = e₀ + e₀`, the Poincaré dual of `e : EulerStructure d e₀` has
underlying class `c - e.val`. -/
@[expose] def poincareDual {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (c : Q₁) (hc : d c = e₀ + e₀) : EulerStructure d e₀ :=
  ⟨c - e.val, by rw [map_sub, hc, e.boundary_val, add_sub_cancel_right]⟩

/-- The underlying chain class of `e.poincareDual c hc` is `c - e.val`. -/
@[simp, grind =] lemma val_poincareDual {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (c : Q₁) (hc : d c = e₀ + e₀) : (e.poincareDual c hc).val = c - e.val := rfl

/-- The Poincaré duality operator on Euler structures is an involution. -/
@[simp] theorem poincareDual_poincareDual {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (c : Q₁) (hc : d c = e₀ + e₀) : (e.poincareDual c hc).poincareDual c hc = e := by ext; simp

/-- Self-inverse bijection `EulerStructure d e₀ ≃ EulerStructure d e₀` induced by Poincaré duality
along `c : Q₁` with `d c = e₀ + e₀`. -/
@[expose, simps] def poincareDualEquiv {d : Q₁ →+ C₀} {e₀ : C₀} (c : Q₁) (hc : d c = e₀ + e₀) :
    EulerStructure d e₀ ≃ EulerStructure d e₀ where
  toFun e := e.poincareDual c hc
  invFun e := e.poincareDual c hc
  left_inv e := e.poincareDual_poincareDual c hc
  right_inv e := e.poincareDual_poincareDual c hc

/-- Poincaré duality reverses the affine action of `d.ker`:
`(h +ᵥ e).poincareDual c hc = (-h) +ᵥ e.poincareDual c hc`. -/
theorem poincareDual_vadd {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker) (e : EulerStructure d e₀)
    (c : Q₁) (hc : d c = e₀ + e₀) :
    (h +ᵥ e).poincareDual c hc = (-h) +ᵥ e.poincareDual c hc := by
  ext; simp only [val_poincareDual, vadd_val, AddSubgroup.coe_neg]; abel

/-- Poincaré duality negates affine differences:
`e₁.poincareDual c hc -ᵥ e₂.poincareDual c hc = -(e₁ -ᵥ e₂)`. -/
theorem poincareDual_vsub {d : Q₁ →+ C₀} {e₀ : C₀} (e₁ e₂ : EulerStructure d e₀)
    (c : Q₁) (hc : d c = e₀ + e₀) :
    e₁.poincareDual c hc -ᵥ e₂.poincareDual c hc = -(e₁ -ᵥ e₂) := by
  ext; simp only [coe_vsub, val_poincareDual, AddSubgroup.coe_neg]; abel

/-- The Farber–Turaev Poincaré–Reidemeister invariant summing the refined torsions of `e` and
`e.poincareDual c hc`. -/
def farberTuraevInvariant {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (φ : Q₁ →+ A) (β₀ : A) (c : Q₁) (hc : d c = e₀ + e₀) (ω : ℤˣ) : A :=
  e.turaevRefinedTorsion φ β₀ ω + (e.poincareDual c hc).turaevRefinedTorsion φ β₀ ω

/-- `farberTuraevInvariant` equals `((ω : ℤ) + (ω : ℤ)) • β₀ + φ c`, independent of `e`. -/
theorem farberTuraevInvariant_eq {d : Q₁ →+ C₀} {e₀ : C₀} (e : EulerStructure d e₀)
    (φ : Q₁ →+ A) (β₀ : A) (c : Q₁) (hc : d c = e₀ + e₀) (ω : ℤˣ) :
    e.farberTuraevInvariant φ β₀ c hc ω = ((ω : ℤ) + (ω : ℤ)) • β₀ + φ c := by
  dsimp only [farberTuraevInvariant]
  rw [turaevRefinedTorsion_apply, turaevRefinedTorsion_apply, val_poincareDual, map_sub, add_smul]
  abel

/-- `farberTuraevInvariant` is invariant under the affine action of `d.ker`. -/
@[simp] theorem farberTuraevInvariant_vadd {d : Q₁ →+ C₀} {e₀ : C₀} (h : d.ker)
    (e : EulerStructure d e₀) (φ : Q₁ →+ A) (β₀ : A) (c : Q₁) (hc : d c = e₀ + e₀) (ω : ℤˣ) :
    (h +ᵥ e).farberTuraevInvariant φ β₀ c hc ω = e.farberTuraevInvariant φ β₀ c hc ω := by
  rw [farberTuraevInvariant_eq, farberTuraevInvariant_eq]

/-- `farberTuraevInvariant` takes the same value at any two Euler structures `e₁, e₂`. -/
theorem farberTuraevInvariant_eq_of_eulerStructure {d : Q₁ →+ C₀} {e₀ : C₀}
    (e₁ e₂ : EulerStructure d e₀) (φ : Q₁ →+ A) (β₀ : A) (c : Q₁) (hc : d c = e₀ + e₀) (ω : ℤˣ) :
    e₁.farberTuraevInvariant φ β₀ c hc ω = e₂.farberTuraevInvariant φ β₀ c hc ω := by
  rw [farberTuraevInvariant_eq, farberTuraevInvariant_eq]

end RefinedTorsionAndDuality

end EulerStructure

section DeterminantLinePairing

/-- Given a commutative ring `R` and `u : Rˣ`, `farberTuraevPairing u` is the $R$-bilinear scalar
product `(x, y) ↦ ↑u * (x * y)` on the determinant line `R`. -/
def farberTuraevPairing {R : Type*} [CommRing R] (u : Rˣ) : R →ₗ[R] R →ₗ[R] R where
  toFun x :=
    { toFun := fun y ↦ ↑u * (x * y)
      map_add' := fun y₁ y₂ ↦ by simp [mul_add]
      map_smul' := fun r y ↦ by simp [mul_left_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [add_mul, mul_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [mul_left_comm, mul_assoc]

/-- Pointwise evaluation of `farberTuraevPairing u` on `x, y : R`. -/
@[simp, grind =] lemma farberTuraevPairing_apply {R : Type*} [CommRing R] (u : Rˣ) (x y : R) :
    farberTuraevPairing u x y = ↑u * (x * y) := by
  rfl

/-- The Farber–Turaev Poincaré–Reidemeister scalar product is symmetric. -/
theorem farberTuraevPairing_symm {R : Type*} [CommRing R] (u : Rˣ) (x y : R) :
    farberTuraevPairing u x y = farberTuraevPairing u y x := by simp [mul_comm]

/-- Because `u : Rˣ` is a unit, the Farber–Turaev scalar product has trivial left kernel. -/
theorem farberTuraevPairing_eq_zero_iff {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    (∀ y : R, farberTuraevPairing u x y = 0) ↔ x = 0 :=
  ⟨fun h ↦ by simpa [Units.mul_right_eq_zero] using h 1, by rintro rfl y; simp⟩

/-- Pairing `x : R` with `1` under `farberTuraevPairing u` vanishes if and only if `x = 0`. -/
lemma farberTuraevPairing_apply_one_eq_zero_iff {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    farberTuraevPairing u x 1 = 0 ↔ x = 0 := by simp [Units.mul_right_eq_zero]

end DeterminantLinePairing

/-! ### 5. Cellular chain complex and combinatorial Euler structures of the digon -/

section CellularDigonComplex

open _root_.CategoryTheory

/-- Second cellular boundary $\partial_2 : \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z}$,
$z \mapsto (z, z)$, of the two-vertex, two-edge, one-face digon cellular complex. -/
@[expose] def digonBoundaryTwo : ℤ →+ ℤ × ℤ where
  toFun z := (z, z)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation of `digonBoundaryTwo` at `z : ℤ`. -/
@[simp, grind =] lemma digonBoundaryTwo_apply (z : ℤ) : digonBoundaryTwo z = (z, z) := rfl

/-- First cellular boundary $\partial_1 : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \times
\mathbb{Z}$, $(x, y) \mapsto (y - x, x - y)$, of the digon cellular complex. -/
@[expose] def digonBoundaryOne : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.2 - p.1, p.1 - p.2)
  map_zero' := rfl
  map_add' p q :=
    Prod.ext (sub_add_sub_comm p.2 p.1 q.2 q.1).symm (sub_add_sub_comm p.1 p.2 q.1 q.2).symm

/-- Evaluation of `digonBoundaryOne` at `p : ℤ × ℤ`. -/
@[simp, grind =] lemma digonBoundaryOne_apply (p : ℤ × ℤ) :
    digonBoundaryOne p = (p.2 - p.1, p.1 - p.2) := rfl

/-- Vertex augmentation $\varepsilon : \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z}$,
$(u, w) \mapsto u + w$, on the digon cellular complex. -/
def digonAugmentation : ℤ × ℤ →+ ℤ where
  toFun p := p.1 + p.2
  map_zero' := rfl
  map_add' p q := add_add_add_comm p.1 q.1 p.2 q.2

/-- Evaluation of `digonAugmentation` at `p : ℤ × ℤ`. -/
@[simp, grind =] lemma digonAugmentation_apply (p : ℤ × ℤ) : digonAugmentation p = p.1 + p.2 := by
  rfl

/-- The cellular boundaries of the digon satisfy $\partial_1 \circ \partial_2 = 0$. -/
theorem digonBoundaryOne_comp_digonBoundaryTwo : digonBoundaryOne.comp digonBoundaryTwo = 0 := by
  apply AddMonoidHom.ext; intro z; ext <;> simp

/-- The augmentation and first boundary of the digon satisfy $\varepsilon \circ \partial_1 = 0$. -/
theorem digonAugmentation_comp_digonBoundaryOne : digonAugmentation.comp digonBoundaryOne = 0 := by
  apply AddMonoidHom.ext; intro p; simp

/-- The second cellular boundary homomorphism of the digon is nonzero. -/
theorem digonBoundaryTwo_ne_zero : digonBoundaryTwo ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h 1); simp at h1

/-- The first cellular boundary homomorphism of the digon is nonzero. -/
theorem digonBoundaryOne_ne_zero : digonBoundaryOne ≠ 0 := fun h ↦ by
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h (0, 1)); simp at h1

/-- The canonical `ShortComplex Ab` of the two-vertex, two-edge, one-face digon complex. -/
@[expose, simps!] def digonShortComplex : _root_.CategoryTheory.ShortComplex Ab :=
  _root_.CategoryTheory.ShortComplex.mk
    (AddCommGrpCat.ofHom digonBoundaryTwo) (AddCommGrpCat.ofHom digonBoundaryOne)
    (by rw [← AddCommGrpCat.ofHom_comp, digonBoundaryOne_comp_digonBoundaryTwo]; rfl)

/-- The $\mathbb{N}$-graded cellular chain complex `ChainComplex Ab ℕ` of the digon, with
$C_0 = \mathbb{Z} \times \mathbb{Z}$, $C_1 = \mathbb{Z} \times \mathbb{Z}$, $C_2 = \mathbb{Z}$,
and trivial chain groups in degrees $\ge 3$. -/
@[expose] def digonChainComplex : ChainComplex Ab ℕ :=
  ChainComplex.mk (AddCommGrpCat.of (ℤ × ℤ)) (AddCommGrpCat.of (ℤ × ℤ)) (AddCommGrpCat.of ℤ)
    (AddCommGrpCat.ofHom digonBoundaryOne) (AddCommGrpCat.ofHom digonBoundaryTwo)
    (by rw [← AddCommGrpCat.ofHom_comp, digonBoundaryOne_comp_digonBoundaryTwo]; rfl)
    (fun _ ↦ ⟨AddCommGrpCat.of PUnit.{1}, 0, Limits.zero_comp⟩)

/-- Every chain group of `digonChainComplex` in degree `n + 3` is a zero object in `Ab`. -/
theorem isZero_digonChainComplex_X_add_three (n : ℕ) :
    Limits.IsZero (digonChainComplex.X (n + 3)) := by
  have h0 : Limits.IsZero (AddCommGrpCat.of PUnit.{1}) := by
    rw [Limits.IsZero.iff_id_eq_zero]; ext x
  exact Limits.IsZero.of_iso h0 (ChainComplex.mkXIso _ _ _ _ _ _ _ n)

/-- `digonChainComplex` has nonvanishing differential $d_{1,0} \ne 0$. -/
theorem digonChainComplex_d_ne_zero : ∃ i j : ℕ, digonChainComplex.d i j ≠ 0 :=
  ⟨1, 0, by
    rw [digonChainComplex, ChainComplex.mk_d_1_0]
    exact fun h ↦ digonBoundaryOne_ne_zero (congrArg AddCommGrpCat.Hom.hom h)⟩

/-- In the digon complex, `(0, 1)` is an Euler $1$-chain for `digonBoundaryOne` and `(1, -1)`. -/
theorem isEulerChain_digon : IsEulerChain digonBoundaryOne (1, -1) (0, 1) := by
  rfl

/-- In the digon complex, `(0, 0)` is not an Euler $1$-chain for `digonBoundaryOne` and
`(1, -1)`. -/
theorem not_isEulerChain_digon_zero : ¬ IsEulerChain digonBoundaryOne (1, -1) (0, 0) := by
  rw [isEulerChain_iff]; simp

/-- In the digon complex, `(1, 2)` and `(0, 1)` are homologous under `digonBoundaryTwo`. -/
theorem areHomologousChains_digon : AreHomologousChains digonBoundaryTwo (1, 2) (0, 1) := ⟨1, rfl⟩

/-- In the digon complex, `(1, 0)` and `(0, 0)` are not homologous under `digonBoundaryTwo`. -/
theorem not_areHomologousChains_digon : ¬ AreHomologousChains digonBoundaryTwo (1, 0) (0, 0) := by
  rintro ⟨z, hz⟩; have h1 : z = 1 := congrArg Prod.fst hz; have h2 : z = 0 := congrArg Prod.snd hz
  omega

/-- Combinatorial Euler structure $\mathfrak{e}_{\mathrm{digon}} = (0, 1)$ on the digon. -/
def digonEulerStructure : EulerStructure digonBoundaryOne (1, -1) := ⟨(0, 1), isEulerChain_digon⟩

/-- The underlying $1$-chain of `digonEulerStructure` is `(0, 1)`. -/
@[simp, grind =] lemma digonEulerStructure_val : digonEulerStructure.val = (0, 1) := by
  rfl

/-- Projected combinatorial Euler structure in $(\mathbb{Z} \times \mathbb{Z}) /
\mathrm{im}(\partial_2)$ of the digon complex. -/
def digonQuotientEulerStructure :
    EulerStructure (descendedBoundary digonBoundaryOne_comp_digonBoundaryTwo) (1, -1) :=
  EulerStructure.ofEulerChain digonBoundaryOne_comp_digonBoundaryTwo (0, 1) isEulerChain_digon

/-- The underlying quotient class of `digonQuotientEulerStructure` is `QuotientAddGroup.mk (0, 1)`.
-/
@[simp, grind =] lemma digonQuotientEulerStructure_val :
    digonQuotientEulerStructure.val = QuotientAddGroup.mk (0, 1) := by
  rfl

private lemma digonChainComplex_d_1_0 :
    digonChainComplex.d 1 0 = AddCommGrpCat.ofHom digonBoundaryOne :=
  ChainComplex.mk_d_1_0 _ _ _ _ _ _ _

private lemma digonChainComplex_X_0 : digonChainComplex.X 0 = AddCommGrpCat.of (ℤ × ℤ) :=
  ChainComplex.mk_X_0 _ _ _ _ _ _ _

/-- The Euler $0$-chain `(1, -1)` viewed in degree `0` of `digonChainComplex`. -/
@[expose] def digonChainZeroChain : digonChainComplex.X 0 := (1, -1)

/-- The non-Euler $0$-chain `(1, 0)` of augmentation `1` viewed in degree `0` of
`digonChainComplex`. -/
@[expose] def digonChainBadZeroChain : digonChainComplex.X 0 := (1, 0)

/-- Combinatorial Euler structure on `digonChainComplex` for `digonChainZeroChain` (`(1, -1)`). -/
def digonChainEulerStructure :
    HomologicalComplex.CombinatorialEulerStructure digonChainComplex digonChainZeroChain :=
  ⟨⟨QuotientAddGroup.mk (s := (digonChainComplex.sc' 2 1 0).f.hom.range)
      ((0, 1) : (digonChainComplex.sc' 2 1 0).X₂), by
    rw [PaperLib.CategoryTheory.ShortComplex.descendedBoundary_mk (digonChainComplex.sc' 2 1 0)
      ((0, 1) : (digonChainComplex.sc' 2 1 0).X₂),
      _root_.HomologicalComplex.shortComplexFunctor'_obj_g, digonChainComplex_d_1_0]
    rfl⟩⟩

/-- The underlying quotient class of `digonChainEulerStructure` is the class of `(0, 1)`. -/
@[simp, grind =]
lemma digonChainEulerStructure_val :
    digonChainEulerStructure.toEulerStructure.val =
      QuotientAddGroup.mk (s := (digonChainComplex.sc' 2 1 0).f.hom.range)
        ((0, 1) : (digonChainComplex.sc' 2 1 0).X₂) := by
  rfl

/-- The $0$-chain `digonChainBadZeroChain` (`(1, 0)`) of augmentation $1 \neq 0$ admits no
combinatorial Euler structure on `digonChainComplex`. -/
theorem not_nonempty_digonChainEulerStructure_one_zero :
    ¬ Nonempty (HomologicalComplex.CombinatorialEulerStructure digonChainComplex
      digonChainBadZeroChain) := by
  rintro ⟨e⟩
  have hε : digonChainComplex.d 1 0 ≫
      (cast (by rw [digonChainComplex_X_0]) (AddCommGrpCat.ofHom digonAugmentation) :
        digonChainComplex.X 0 ⟶ AddCommGrpCat.of ℤ) = 0 := by
    rw [digonChainComplex_d_1_0]
    change AddCommGrpCat.ofHom digonBoundaryOne ≫ AddCommGrpCat.ofHom digonAugmentation = 0
    rw [← AddCommGrpCat.ofHom_comp, digonAugmentation_comp_digonBoundaryOne]; rfl
  have hzero := HomologicalComplex.aug_eq_zero_of_combinatorialEulerStructure hε e
  change digonAugmentation (1, 0) = 0 at hzero; simp at hzero

/-- The Euler characteristic $\varepsilon(1, -1)$ of the digon Euler $0$-chain vanishes. -/
theorem digonAugmentation_eulerZeroChain : digonAugmentation (1, -1) = 0 :=
  aug_eq_zero_of_isEulerChain digonAugmentation_comp_digonBoundaryOne isEulerChain_digon

/-- Evaluating `EulerStructure.turaevRefinedTorsion` with $\pi_2$, base shift $1$, and orientation
$+1 \in \mathbb{Z}^\times$ on `digonEulerStructure` yields $2 \in \mathbb{Z}$. -/
theorem turaevRefinedTorsion_digon_one :
    digonEulerStructure.turaevRefinedTorsion (AddMonoidHom.snd ℤ ℤ) 1 1 = 2 := by
  rfl

end CellularDigonComplex

end ReidemeisterTorsion

end PaperLib
