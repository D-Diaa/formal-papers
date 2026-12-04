/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.OrderPolytope.Basic
public import PaperLib.Order.UpperLower.CompactPoset

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Univariate, Multivariate, and Fiber-Refined Antichain Polynomials of Finite Preorders

Domain-agnostic theory of antichain generating polynomials for finite preorders and partially
ordered sets, built on `Order.antichainFinset` (`PaperLib.Combinatorics.OrderPolytope.Basic`).
All results are proved under standard Lean axioms.

1. **Antichain family transport and duality**: hereditary simplicial closure of
   `Order.antichainFinset P` (`PaperLib.Order.singleton_mem_antichainFinset`,
   `PaperLib.Order.subset_mem_antichainFinset`), cardinality-preserving transport along order
   isomorphisms (`PaperLib.OrderIso.antichainFinsetEquiv`), order-dual invariance
   (`PaperLib.Order.isAntichain_orderDual_iff`, `PaperLib.Order.antichainFinsetOrderDualEquiv`),
   and equality `Order.posetWidth P = Order.antichainWidth P` on finite posets
   (`PaperLib.Order.posetWidth_eq_antichainWidth`).
2. **Univariate antichain polynomial (`PaperLib.Order.antichainPoly`)**: coefficient extraction,
   low-degree coefficients (`PaperLib.Order.coeff_antichainPoly_zero`,
   `PaperLib.Order.coeff_antichainPoly_one`), evaluations at `0` and `1`, coefficient semiring
   functoriality (`PaperLib.Order.map_antichainPoly`), order-isomorphism and dual invariance,
   vanishing above `Order.posetWidth` / `Order.antichainWidth`, exact degree identity
   `(antichainPoly R P).natDegree = Order.antichainWidth P` over characteristic-zero semirings,
   and strict coefficient positivity up to width over nontrivial partially ordered semirings.
3. **Canonical poset evaluations**: empty preorders (`PaperLib.Order.antichainPoly_of_isEmpty`),
   finite linear orders and chains (`PaperLib.Order.antichainPoly_of_linearOrder`,
   `PaperLib.Order.antichainPoly_fin`), and rectangular two-chain grids `Fin n × Fin k` via the
   monotone-antitone coordinate characterization and an explicit subset-pair bijection
   (`PaperLib.Order.finProdAntichainCardEquiv`,
   `PaperLib.Order.card_antichainFinset_fin_prod_filter_card`,
   `PaperLib.Order.antichainPoly_fin_prod`, `PaperLib.Order.card_antichainFinset_fin_prod`,
   `PaperLib.Order.antichainWidth_fin_prod`).
4. **Multivariate and fiber-refined antichain polynomials (`PaperLib.Order.mvAntichainPoly`,
   `PaperLib.Order.fiberAntichainPoly`)**: product-of-variables and two-layer bivariate expansions
   (`PaperLib.Order.fiberAntichainPoly_eq_sum_prod`,
   `PaperLib.Order.fiberAntichainPoly_fin_two_eq_sum`), diagonal specializations
   (`PaperLib.Order.aeval_const_X_mvAntichainPoly`,
   `PaperLib.Order.aeval_const_X_fiberAntichainPoly`), fiber-compatible `OrderIso` invariance
   (`PaperLib.OrderIso.fiberAntichainPoly_eq`), and concrete benchmark and characteristic-zero
   sharpness theorems.

## Main definitions

- `PaperLib.OrderIso.antichainFinsetEquiv`: equivalence between `Order.antichainFinset P` and
  `Order.antichainFinset Q` induced by an order isomorphism `P ≃o Q`.
- `PaperLib.Order.antichainFinsetOrderDualEquiv`: cardinality-preserving equivalence between
  `Order.antichainFinset Pᵒᵈ` and `Order.antichainFinset P`.
- `PaperLib.Order.antichainPoly`: the univariate antichain generating polynomial
  `∑ S ∈ Order.antichainFinset P, X ^ S.card` over a semiring `R`.
- `PaperLib.Order.finProdAntichainCardEquiv`: explicit bijection between `r`-element antichains
  of `Fin n × Fin k` and pairs of `r`-element subsets of `Fin n` and `Fin k`.
- `PaperLib.Order.mvAntichainPoly`: the multivariate antichain polynomial
  `∑ S ∈ Order.antichainFinset P, ∏ p ∈ S, X p` in `MvPolynomial P R`.
- `PaperLib.Order.fiberAntichainPoly`: the `π`-fiber-refined antichain polynomial
  `MvPolynomial.rename π (mvAntichainPoly R P)` for a fiber map `π : P → ι`.

## Main results

- `PaperLib.Order.posetWidth_eq_antichainWidth`, `PaperLib.Order.antichainWidth_orderDual`:
  equality of preorder and poset antichain widths and dual invariance.
- `PaperLib.Order.coeff_antichainPoly`, `PaperLib.Order.eval_one_antichainPoly`,
  `PaperLib.Order.map_antichainPoly`, `PaperLib.OrderIso.antichainPoly_eq`,
  `PaperLib.Order.antichainPoly_orderDual`: coefficient, evaluation, base-change, and invariance
  properties of `PaperLib.Order.antichainPoly`.
- `PaperLib.Order.natDegree_antichainPoly_eq_posetWidth`,
  `PaperLib.Order.natDegree_antichainPoly_eq_antichainWidth`,
  `PaperLib.Order.coeff_antichainPoly_pos`: exact degree equalities over characteristic-zero
  semirings and strict positivity of coefficients up to width.
- `PaperLib.Order.antichainPoly_of_isEmpty`, `PaperLib.Order.antichainPoly_of_linearOrder`,
  `PaperLib.Order.antichainPoly_fin`, `PaperLib.Order.antichainPoly_fin_prod`,
  `PaperLib.Order.card_antichainFinset_fin_prod`, `PaperLib.Order.antichainWidth_fin_prod`:
  closed-form evaluations for empty preorders, finite chains, and two-chain rectangular grids.
- `PaperLib.Order.fiberAntichainPoly_eq_sum_prod`,
  `PaperLib.Order.fiberAntichainPoly_fin_two_eq_sum`,
  `PaperLib.Order.aeval_const_X_mvAntichainPoly`,
  `PaperLib.Order.aeval_const_X_fiberAntichainPoly`,
  `PaperLib.OrderIso.rename_mvAntichainPoly`, `PaperLib.OrderIso.fiberAntichainPoly_eq`,
  `PaperLib.Order.fiberAntichainPoly_orderDual`: expansions, diagonal specializations, and
  isomorphism/duality invariance for multivariate and fiber-refined antichain polynomials.
- `PaperLib.Order.antichainPoly_fin_two_prod_fin_two_ne_fin_four`,
  `PaperLib.Order.fiberAntichainPoly_fst_fin_two_prod_fin_two`,
  `PaperLib.Order.natDegree_antichainPoly_zmod_two_fin_two_lt`: separation benchmarks and
  characteristic-zero sharpness.

## References

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
- K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, 1997, doi:10.1017/cbo9780511574719.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
- G. Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), 443–454,
  doi:10.1215/s0012-7094-37-00334-x.
-/

public section

namespace PaperLib

open _root_.Order (antichainFinset mem_antichainFinset posetWidth
  card_le_posetWidth_of_isAntichain exists_isAntichain_card_eq_posetWidth
  antichainWidth card_le_antichainWidth antichainWidth_le_card
  exists_isAntichain_card_eq_antichainWidth antichainWidth_le_iff
  antichainWidth_pos_of_nonempty hasBoundedAntichainWidth_iff)

namespace Order

/-! ### 1. Antichain family transport, width bridge, and order duality -/

section AntichainFinsetTransport

/-- Every singleton `{p}` belongs to `Order.antichainFinset P`. -/
theorem singleton_mem_antichainFinset {P : Type*} [Preorder P] [Fintype P] (p : P) :
    {p} ∈ antichainFinset P := by
  simp

/-- Hereditary closure: any subset of a member of `Order.antichainFinset P` is again a member of
`Order.antichainFinset P`. -/
theorem subset_mem_antichainFinset {P : Type*} [Preorder P] [Fintype P] {S T : Finset P}
    (hTS : T ⊆ S) (hS : S ∈ antichainFinset P) : T ∈ antichainFinset P :=
  mem_antichainFinset.mpr ((mem_antichainFinset.mp hS).subset (Finset.coe_subset.mpr hTS))

/-- On a finite partial order `P`, `Order.posetWidth P` coincides with `Order.antichainWidth P`. -/
theorem posetWidth_eq_antichainWidth (P : Type*) [PartialOrder P] [Fintype P] :
    posetWidth P = antichainWidth P := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_posetWidth P
    exact hcard ▸ card_le_antichainWidth hA
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    exact hcard ▸ card_le_posetWidth_of_isAntichain hA

/-- Every member of `Order.antichainFinset P` has cardinality at most `Order.antichainWidth P`. -/
theorem card_le_antichainWidth_of_mem_antichainFinset {P : Type*} [PartialOrder P] [Fintype P]
    {S : Finset P} (hS : S ∈ antichainFinset P) : S.card ≤ antichainWidth P :=
  card_le_antichainWidth (mem_antichainFinset.mp hS)

end AntichainFinsetTransport

end Order

namespace OrderIso

/-- An order isomorphism `e : P ≃o Q` induces a cardinality-preserving equivalence between
`Order.antichainFinset P` and `Order.antichainFinset Q` via `Finset.map`. -/
@[expose]
noncomputable def antichainFinsetEquiv {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) :
    antichainFinset P ≃ antichainFinset Q where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    rw [mem_antichainFinset, Finset.coe_map]
    exact (mem_antichainFinset.mp S.2).image_iso e⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    rw [mem_antichainFinset, Finset.coe_map]
    exact (mem_antichainFinset.mp T.2).image_iso e.symm⟩
  left_inv S := Subtype.ext <| by ext x; simp
  right_inv T := Subtype.ext <| by ext y; simp

/-- Coercion of `PaperLib.OrderIso.antichainFinsetEquiv e S` to `Finset Q` is `Finset.map`. -/
@[simp, grind =]
theorem coe_antichainFinsetEquiv_apply {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) (S : antichainFinset P) :
    (antichainFinsetEquiv e S : Finset Q) = S.1.map e.toEquiv.toEmbedding := by
  simp [antichainFinsetEquiv]

/-- The inverse of `PaperLib.OrderIso.antichainFinsetEquiv e` is
`PaperLib.OrderIso.antichainFinsetEquiv e.symm`. -/
@[simp, grind =]
theorem antichainFinsetEquiv_symm {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) :
    (antichainFinsetEquiv e).symm = antichainFinsetEquiv e.symm := by
  ext S x; simp [antichainFinsetEquiv]

/-- `PaperLib.OrderIso.antichainFinsetEquiv` preserves subset cardinality. -/
theorem card_antichainFinsetEquiv {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) (S : antichainFinset P) :
    (antichainFinsetEquiv e S).1.card = S.1.card := by
  simp

end OrderIso

namespace Order

section AntichainFinsetDual

/-- Passing to the order dual `Pᵒᵈ` via `OrderDual.ofDual` preserves `IsAntichain`. -/
theorem isAntichain_orderDual_iff {P : Type*} [Preorder P] {s : Set P} :
    IsAntichain (· ≤ ·) (OrderDual.ofDual ⁻¹' s) ↔ IsAntichain (· ≤ ·) s :=
  IsAntichain.to_dual_iff.symm

/-- Mapping along `OrderDual.ofDual` gives a cardinality-preserving equivalence between
`Order.antichainFinset Pᵒᵈ` and `Order.antichainFinset P`. -/
@[expose]
noncomputable def antichainFinsetOrderDualEquiv (P : Type*) [Preorder P] [Fintype P] :
    antichainFinset Pᵒᵈ ≃ antichainFinset P where
  toFun S := ⟨S.1.map OrderDual.ofDual.toEmbedding, by
    rw [mem_antichainFinset, Finset.coe_map]
    intro a ha b hb hne hle
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact (mem_antichainFinset.mp S.2) hb' ha'
      (fun h ↦ hne (congrArg OrderDual.ofDual h.symm)) hle⟩
  invFun T := ⟨T.1.map OrderDual.toDual.toEmbedding, by
    rw [mem_antichainFinset, Finset.coe_map]
    intro a ha b hb hne hle
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    exact (mem_antichainFinset.mp T.2) hb' ha'
      (fun h ↦ hne (congrArg OrderDual.toDual h.symm)) hle⟩
  left_inv S := Subtype.ext <| by ext x; simp
  right_inv T := Subtype.ext <| by ext y; simp

/-- Coercion of `PaperLib.Order.antichainFinsetOrderDualEquiv P S` to `Finset P` is `Finset.map`
along `OrderDual.ofDual`. -/
@[simp, grind =]
theorem coe_antichainFinsetOrderDualEquiv_apply (P : Type*) [Preorder P] [Fintype P]
    (S : antichainFinset Pᵒᵈ) :
    (antichainFinsetOrderDualEquiv P S : Finset P) = S.1.map OrderDual.ofDual.toEmbedding := by
  simp [antichainFinsetOrderDualEquiv]

/-- Coercion of `(PaperLib.Order.antichainFinsetOrderDualEquiv P).symm T` to `Finset Pᵒᵈ` is
`Finset.map` along `OrderDual.toDual`. -/
@[simp, grind =]
theorem coe_antichainFinsetOrderDualEquiv_symm_apply (P : Type*) [Preorder P] [Fintype P]
    (T : antichainFinset P) :
    ((antichainFinsetOrderDualEquiv P).symm T : Finset Pᵒᵈ) =
      T.1.map OrderDual.toDual.toEmbedding := by
  simp [antichainFinsetOrderDualEquiv]

/-- `PaperLib.Order.antichainFinsetOrderDualEquiv` preserves subset cardinality. -/
theorem card_antichainFinsetOrderDualEquiv (P : Type*) [Preorder P] [Fintype P]
    (S : antichainFinset Pᵒᵈ) :
    (antichainFinsetOrderDualEquiv P S).1.card = S.1.card := by
  simp

/-- `Order.antichainWidth` is invariant under passing to `Pᵒᵈ`. -/
@[simp]
theorem antichainWidth_orderDual (P : Type*) [PartialOrder P] [Fintype P] :
    antichainWidth Pᵒᵈ = antichainWidth P := by
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth Pᵒᵈ
    let S₀ : antichainFinset Pᵒᵈ := ⟨A, mem_antichainFinset.mpr hA⟩
    let A' := antichainFinsetOrderDualEquiv P S₀
    calc antichainWidth Pᵒᵈ = S₀.1.card := hcard.symm
      _ = A'.1.card := (card_antichainFinsetOrderDualEquiv P S₀).symm
      _ ≤ antichainWidth P := card_le_antichainWidth_of_mem_antichainFinset A'.2
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    let A' := (antichainFinsetOrderDualEquiv P).symm ⟨A, mem_antichainFinset.mpr hA⟩
    calc antichainWidth P = A.card := hcard.symm
      _ = A'.1.card := by simp [A']
      _ ≤ antichainWidth Pᵒᵈ := card_le_antichainWidth_of_mem_antichainFinset A'.2

end AntichainFinsetDual

/-! ### 2. Univariate antichain polynomial, width, degree, and positivity -/

section UnivariateAntichainPoly

/-- The univariate antichain polynomial `∑ S ∈ Order.antichainFinset P, X ^ |S|` of a finite
preorder `P` over a semiring `R`. -/
@[expose]
noncomputable def antichainPoly (R : Type*) [Semiring R] (P : Type*) [Preorder P] [Fintype P] :
    Polynomial R :=
  ∑ S ∈ antichainFinset P, Polynomial.X ^ S.card

/-- Definitional expansion of `PaperLib.Order.antichainPoly R P` as a sum over
`Order.antichainFinset P`. -/
theorem antichainPoly_def (R : Type*) [Semiring R] (P : Type*) [Preorder P] [Fintype P] :
    antichainPoly R P = ∑ S ∈ antichainFinset P, Polynomial.X ^ S.card := by
  unfold antichainPoly; rfl

/-- The degree-`r` coefficient of `PaperLib.Order.antichainPoly R P` counts `r`-element antichains
of `P`. -/
theorem coeff_antichainPoly (R : Type*) [Semiring R] (P : Type*) [Preorder P] [Fintype P]
    (r : ℕ) :
    (antichainPoly R P).coeff r = (((antichainFinset P).filter fun S ↦ S.card = r).card : R) := by
  rw [antichainPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow, @eq_comm _ r]
  simp

private lemma antichainFinset_filter_card_zero (P : Type*) [Preorder P] [Fintype P] :
    ((antichainFinset P).filter fun S ↦ S.card = 0) = {∅} := by
  ext S
  simp only [Finset.mem_filter, mem_antichainFinset, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩

private lemma card_antichainFinset_filter_card_one (P : Type*) [Preorder P] [Fintype P] :
    ((antichainFinset P).filter fun S ↦ S.card = 1).card = Fintype.card P := by
  have heq : ((antichainFinset P).filter fun S ↦ S.card = 1) =
      (Finset.univ : Finset P).map ⟨singleton, Finset.singleton_injective⟩ := by
    ext S
    simp only [Finset.mem_filter, mem_antichainFinset, Finset.card_eq_one, Finset.mem_map,
      Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨fun ⟨_, p, hp⟩ ↦ ⟨p, hp.symm⟩, ?_⟩
    rintro ⟨p, rfl⟩
    exact ⟨by simp, p, rfl⟩
  rw [heq, Finset.card_map, Finset.card_univ]

/-- The constant term of `PaperLib.Order.antichainPoly R P` is `1`. -/
@[simp, grind =]
theorem coeff_antichainPoly_zero (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] : (antichainPoly R P).coeff 0 = 1 := by
  rw [coeff_antichainPoly, antichainFinset_filter_card_zero, Finset.card_singleton, Nat.cast_one]

/-- The linear coefficient of `PaperLib.Order.antichainPoly R P` equals `Fintype.card P`. -/
@[simp, grind =]
theorem coeff_antichainPoly_one (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] : (antichainPoly R P).coeff 1 = (Fintype.card P : R) := by
  rw [coeff_antichainPoly, card_antichainFinset_filter_card_one]

/-- Evaluating `PaperLib.Order.antichainPoly R P` at `0` yields `1`. -/
@[simp, grind =]
theorem eval_zero_antichainPoly (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] : (antichainPoly R P).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_antichainPoly_zero]

/-- Evaluating `PaperLib.Order.antichainPoly R P` at `1` yields the total number of antichains of
`P`. -/
theorem eval_one_antichainPoly (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] : (antichainPoly R P).eval 1 = ((antichainFinset P).card : R) := by
  rw [antichainPoly_def, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_X_pow]

/-- `PaperLib.Order.antichainPoly` commutes with semiring homomorphisms on coefficients. -/
@[simp, grind =]
theorem map_antichainPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (P : Type*)
    [Preorder P] [Fintype P] : (antichainPoly R P).map f = antichainPoly S P := by
  simp [antichainPoly_def, Polynomial.map_sum]

end UnivariateAntichainPoly

end Order

namespace OrderIso

/-- Order-isomorphic finite preorders have identical univariate antichain polynomials. -/
theorem antichainPoly_eq {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) (R : Type*) [Semiring R] :
    Order.antichainPoly R P = Order.antichainPoly R Q := by
  rw [Order.antichainPoly_def, Order.antichainPoly_def, ← Finset.sum_attach (antichainFinset P),
    ← Finset.sum_attach (antichainFinset Q)]
  refine Fintype.sum_equiv (antichainFinsetEquiv e) _ _ fun S ↦ ?_
  rw [card_antichainFinsetEquiv e S]

end OrderIso

namespace Order

section UnivariateAntichainPolyWidth

/-- Passing to the dual preorder `Pᵒᵈ` preserves `PaperLib.Order.antichainPoly`. -/
@[simp]
theorem antichainPoly_orderDual (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] : antichainPoly R Pᵒᵈ = antichainPoly R P := by
  rw [antichainPoly_def, antichainPoly_def, ← Finset.sum_attach (antichainFinset Pᵒᵈ),
    ← Finset.sum_attach (antichainFinset P)]
  refine Fintype.sum_equiv (antichainFinsetOrderDualEquiv P) _ _ fun S ↦ ?_
  rw [card_antichainFinsetOrderDualEquiv P S]

/-- Over a nontrivial semiring, `PaperLib.Order.antichainPoly R P` is nonzero (its constant term is
`1`). -/
theorem antichainPoly_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (P : Type*)
    [Preorder P] [Fintype P] : antichainPoly R P ≠ 0 := by
  intro h
  have h0 : (antichainPoly R P).coeff 0 = 0 := by simp [h]
  rw [coeff_antichainPoly_zero] at h0
  exact one_ne_zero h0

/-- Every coefficient of `PaperLib.Order.antichainPoly R P` in degree strictly exceeding
`Order.posetWidth P` vanishes. -/
theorem coeff_antichainPoly_eq_zero_of_gt_posetWidth (R : Type*) [Semiring R] {P : Type*}
    [Preorder P] [Fintype P] {r : ℕ} (hr : posetWidth P < r) :
    (antichainPoly R P).coeff r = 0 := by
  rw [coeff_antichainPoly]
  have hemp : ((antichainFinset P).filter fun S ↦ S.card = r) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro S hS hcard
    have hle := card_le_posetWidth_of_isAntichain (mem_antichainFinset.mp hS)
    exact (not_lt_of_ge hle) (hcard ▸ hr)
  simp [hemp]

/-- The natural degree of `PaperLib.Order.antichainPoly R P` is bounded above by
`Order.posetWidth P`. -/
theorem natDegree_antichainPoly_le_posetWidth (R : Type*) [Semiring R] (P : Type*)
    [Preorder P] [Fintype P] :
    (antichainPoly R P).natDegree ≤ posetWidth P :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hN ↦
    coeff_antichainPoly_eq_zero_of_gt_posetWidth R hN

/-- Every finite preorder `P` possesses at least one antichain of size `j` for every
`j ≤ Order.posetWidth P`. -/
theorem card_antichainFinset_filter_pos_of_le_posetWidth {P : Type*} [Preorder P]
    [Fintype P] {j : ℕ} (hj : j ≤ posetWidth P) :
    0 < ((antichainFinset P).filter fun S ↦ S.card = j).card := by
  obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_posetWidth P
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hj)
  refine Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ?_⟩
  exact ⟨subset_mem_antichainFinset hBA (mem_antichainFinset.mpr hA), hBcard⟩

/-- Over a characteristic-zero semiring, the natural degree of `PaperLib.Order.antichainPoly R P`
equals `Order.posetWidth P`. -/
theorem natDegree_antichainPoly_eq_posetWidth (R : Type*) [Semiring R] [CharZero R]
    (P : Type*) [Preorder P] [Fintype P] :
    (antichainPoly R P).natDegree = posetWidth P := by
  refine le_antisymm (natDegree_antichainPoly_le_posetWidth R P)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_antichainPoly, Nat.cast_ne_zero]
  exact (card_antichainFinset_filter_pos_of_le_posetWidth le_rfl).ne'

/-- Every coefficient of `PaperLib.Order.antichainPoly R P` in degree strictly exceeding
`Order.antichainWidth P` vanishes. -/
theorem coeff_antichainPoly_eq_zero_of_gt_antichainWidth (R : Type*) [Semiring R] {P : Type*}
    [PartialOrder P] [Fintype P] {r : ℕ} (hr : antichainWidth P < r) :
    (antichainPoly R P).coeff r = 0 :=
  coeff_antichainPoly_eq_zero_of_gt_posetWidth R ((posetWidth_eq_antichainWidth P).trans_lt hr)

/-- The natural degree of `PaperLib.Order.antichainPoly R P` is bounded above by
`Order.antichainWidth P`. -/
theorem natDegree_antichainPoly_le_antichainWidth (R : Type*) [Semiring R] (P : Type*)
    [PartialOrder P] [Fintype P] :
    (antichainPoly R P).natDegree ≤ antichainWidth P :=
  (natDegree_antichainPoly_le_posetWidth R P).trans (posetWidth_eq_antichainWidth P).le

/-- Every finite poset `P` possesses at least one antichain of size `j` for every
`j ≤ Order.antichainWidth P`. -/
theorem card_antichainFinset_filter_pos_of_le_antichainWidth {P : Type*} [PartialOrder P]
    [Fintype P] {j : ℕ} (hj : j ≤ antichainWidth P) :
    0 < ((antichainFinset P).filter fun S ↦ S.card = j).card :=
  card_antichainFinset_filter_pos_of_le_posetWidth
    (hj.trans (posetWidth_eq_antichainWidth P).symm.le)

/-- Over a characteristic-zero semiring, the natural degree of `PaperLib.Order.antichainPoly R P`
equals `Order.antichainWidth P`. -/
@[simp, grind =]
theorem natDegree_antichainPoly_eq_antichainWidth (R : Type*) [Semiring R] [CharZero R]
    (P : Type*) [PartialOrder P] [Fintype P] :
    (antichainPoly R P).natDegree = antichainWidth P :=
  (natDegree_antichainPoly_eq_posetWidth R P).trans (posetWidth_eq_antichainWidth P)

/-- Over any nontrivial partially ordered semiring, every coefficient of
`PaperLib.Order.antichainPoly R P` up to degree `Order.antichainWidth P` is strictly positive. -/
theorem coeff_antichainPoly_pos (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Nontrivial R] (P : Type*) [PartialOrder P] [Fintype P] {j : ℕ}
    (hj : j ≤ antichainWidth P) : 0 < (antichainPoly R P).coeff j := by
  rw [coeff_antichainPoly]
  exact Nat.cast_pos.mpr (card_antichainFinset_filter_pos_of_le_antichainWidth hj)

end UnivariateAntichainPolyWidth

/-! ### 3. Canonical poset evaluations: empty poset, chains, and rectangular grids -/

section CanonicalPosets

/-- An empty finite preorder has `∅` as its unique antichain. -/
theorem antichainFinset_of_isEmpty (P : Type*) [Preorder P] [Fintype P] [IsEmpty P] :
    antichainFinset P = {∅} := by
  ext S
  simp [Finset.eq_empty_of_isEmpty S]

/-- An empty finite poset has antichain width `0`. -/
theorem antichainWidth_of_isEmpty (P : Type*) [PartialOrder P] [Fintype P] [IsEmpty P] :
    Order.antichainWidth P = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa using antichainWidth_le_card P

/-- The univariate antichain polynomial of an empty finite preorder is `1`. -/
theorem antichainPoly_of_isEmpty (R : Type*) [Semiring R] (P : Type*) [Preorder P]
    [Fintype P] [IsEmpty P] : antichainPoly R P = 1 := by
  simp [antichainPoly_def, antichainFinset_of_isEmpty]

/-- In a finite linear order `L`, a subset belongs to `Order.antichainFinset L` if and only if it
has cardinality at most `1`. -/
theorem mem_antichainFinset_of_linearOrder {L : Type*} [LinearOrder L] [Fintype L]
    {S : Finset L} : S ∈ antichainFinset L ↔ S.card ≤ 1 := by
  rw [mem_antichainFinset, Finset.card_le_one_iff_subsingleton]
  exact ⟨IsAntichain.subsingleton, fun h ↦ h.isAntichain _⟩

/-- For any finite linear order `L`, `Order.antichainPoly R L = 1 + C (|L|) * X`. -/
theorem antichainPoly_of_linearOrder (R : Type*) [Semiring R] (L : Type*) [LinearOrder L]
    [Fintype L] :
    antichainPoly R L = 1 + Polynomial.C (Fintype.card L : R) * Polynomial.X := by
  ext m
  rcases m with _ | _ | m
  · simp
  · simp [Polynomial.coeff_one]
  · have hemp : ((antichainFinset L).filter fun S ↦ S.card = m + 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hcard
      have hle := mem_antichainFinset_of_linearOrder.mp hS
      omega
    rw [coeff_antichainPoly, hemp]
    simp [Polynomial.coeff_one]

/-- For the `r`-element chain `Fin r`, `Order.antichainPoly R (Fin r) = 1 + C r * X`. -/
theorem antichainPoly_fin (R : Type*) [Semiring R] (r : ℕ) :
    antichainPoly R (Fin r) = 1 + Polynomial.C (r : R) * Polynomial.X := by
  simpa using antichainPoly_of_linearOrder R (Fin r)

private lemma injOn_fst_of_isAntichain_prod {L₁ L₂ : Type*} [Preorder L₁] [LinearOrder L₂]
    {s : Set (L₁ × L₂)} (hs : IsAntichain (· ≤ ·) s) : Set.InjOn Prod.fst s := by
  intro p hp q hq hfsteq
  rcases le_total p.2 q.2 with hpq | hqp
  · exact hs.eq hp hq ⟨hfsteq.le, hpq⟩
  · exact (hs.eq hq hp ⟨hfsteq.symm.le, hqp⟩).symm

private lemma injOn_snd_of_isAntichain_prod {L₁ L₂ : Type*} [LinearOrder L₁] [Preorder L₂]
    {s : Set (L₁ × L₂)} (hs : IsAntichain (· ≤ ·) s) : Set.InjOn Prod.snd s := by
  intro p hp q hq hsndeq
  rcases le_total p.1 q.1 with hpq | hqp
  · exact hs.eq hp hq ⟨hpq, hsndeq.le⟩
  · exact (hs.eq hq hp ⟨hqp, hsndeq.symm.le⟩).symm

/-- An `r`-element subset `S` of `Fin n × Fin k` is an antichain if and only if its first
coordinates are pairwise distinct (`(S.image Prod.fst).card = r`) and strictly increasing first
coordinates force strictly decreasing second coordinates. -/
theorem isAntichain_fin_prod_iff_card_image_fst_and_strictAnti {n k r : ℕ}
    {S : Finset (Fin n × Fin k)} (hS : S.card = r) :
    IsAntichain (· ≤ ·) (S : Set (Fin n × Fin k)) ↔
      (S.image Prod.fst).card = r ∧ ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → q.2 < p.2 := by
  refine ⟨fun hA ↦ ?_, fun ⟨hcard, hanti⟩ ↦ ?_⟩
  · refine ⟨(Finset.card_image_of_injOn (injOn_fst_of_isAntichain_prod hA)).trans hS,
      fun p hp q hq hlt ↦ ?_⟩
    by_contra! hle
    exact hlt.ne (congrArg Prod.fst (hA.eq hp hq ⟨hlt.le, hle⟩))
  · have hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin k)) :=
      Finset.injOn_of_card_image_eq (hcard.trans hS.symm)
    intro p hp q hq hne hle
    have hlt1 : p.1 < q.1 := lt_of_le_of_ne hle.1 fun heq ↦ hne (hinj hp hq heq)
    exact (not_le_of_gt (hanti p hp q hq hlt1)) hle.2

/-- A subset `S ⊆ Fin n × Fin k` is an `r`-element antichain if and only if `S` is the image of
`t ↦ (f t, g t)` for a strictly increasing map `f : Fin r → Fin n` and a strictly decreasing map
`g : Fin r → Fin k`. -/
theorem mem_antichainFinset_fin_prod_iff_exists_strictMono_strictAnti {n k r : ℕ}
    {S : Finset (Fin n × Fin k)} :
    S ∈ antichainFinset (Fin n × Fin k) ∧ S.card = r ↔
      ∃ (f : Fin r → Fin n) (g : Fin r → Fin k),
        StrictMono f ∧ StrictAnti g ∧ S = Finset.univ.image fun t ↦ (f t, g t) := by
  refine ⟨fun ⟨hSmem, hScard⟩ ↦ ?_, fun ⟨f, g, hf, hg, hS⟩ ↦ ?_⟩
  · have hA : IsAntichain (· ≤ ·) (S : Set (Fin n × Fin k)) := mem_antichainFinset.mp hSmem
    have ⟨hfst_card, hanti⟩ :=
      (isAntichain_fin_prod_iff_card_image_fst_and_strictAnti hScard).mp hA
    have hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin k)) :=
      injOn_fst_of_isAntichain_prod hA
    let U : Finset (Fin n) := S.image Prod.fst
    let f : Fin r ↪o Fin n := U.orderEmbOfFin hfst_card
    let projEquiv : S ≃ U := Equiv.ofBijective
      (fun x : S ↦ ⟨x.1.1, Finset.mem_image_of_mem Prod.fst x.2⟩)
      ⟨fun x y hxy ↦ Subtype.ext (hinj x.2 y.2 (Subtype.mk.inj hxy)),
        fun u ↦ by
          obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp u.2
          exact ⟨⟨p, hp⟩, Subtype.ext hp_eq⟩⟩
    let q : Fin r ≃ S := (U.orderIsoOfFin hfst_card).toEquiv.trans projEquiv.symm
    have hq_fst : ∀ t : Fin r, (q t).1.1 = f t := fun t ↦
      congrArg Subtype.val (projEquiv.apply_symm_apply (U.orderIsoOfFin hfst_card t))
    let g : Fin r → Fin k := fun t ↦ (q t).1.2
    have hq_pair : ∀ t : Fin r, (f t, g t) = (q t).1 := fun t ↦ Prod.ext (hq_fst t).symm rfl
    have hg_anti : StrictAnti g := fun i j hij ↦ by
      have hlt : (q i).1.1 < (q j).1.1 := by rw [hq_fst, hq_fst]; exact f.strictMono hij
      exact hanti (q i).1 (q i).2 (q j).1 (q j).2 hlt
    refine ⟨f, g, f.strictMono, hg_anti, ?_⟩
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ⟨q.symm ⟨p, hp⟩, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · rw [hq_pair]
      exact congrArg Subtype.val (q.apply_symm_apply ⟨p, hp⟩)
    · rw [← ht, hq_pair]
      exact (q t).2
  · subst hS
    have hinj_fg : Function.Injective (fun t : Fin r ↦ (f t, g t)) :=
      fun _ _ h ↦ hf.injective (congrArg Prod.fst h)
    have hcard : (Finset.univ.image fun t : Fin r ↦ (f t, g t)).card = r := by
      rw [Finset.card_image_of_injective _ hinj_fg, Finset.card_fin]
    refine ⟨mem_antichainFinset.mpr ?_, hcard⟩
    rw [isAntichain_fin_prod_iff_card_image_fst_and_strictAnti hcard]
    refine ⟨?_, ?_⟩
    · rw [Finset.image_image, Function.comp_def, Finset.card_image_of_injective _ hf.injective,
        Finset.card_fin]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
      rintro _ i rfl _ j rfl hij
      exact hg (hf.lt_iff_lt.mp hij)

private noncomputable def finProdFromPair {n k r : ℕ} (U : Finset (Fin n)) (V : Finset (Fin k))
    (hU : U.card = r) (hV : V.card = r) : Finset (Fin n × Fin k) :=
  Finset.univ.image fun t : Fin r ↦ (U.orderEmbOfFin hU t, V.orderEmbOfFin hV (Fin.rev t))

private lemma image_fst_finProdFromPair {n k r : ℕ} (U : Finset (Fin n)) (V : Finset (Fin k))
    (hU : U.card = r) (hV : V.card = r) :
    (finProdFromPair U V hU hV).image Prod.fst = U := by
  simp [finProdFromPair, Finset.image_image, Function.comp_def]

private lemma image_snd_finProdFromPair {n k r : ℕ} (U : Finset (Fin n)) (V : Finset (Fin k))
    (hU : U.card = r) (hV : V.card = r) :
    (finProdFromPair U V hU hV).image Prod.snd = V := by
  have himg : (Finset.univ : Finset (Fin r)).image Fin.rev = Finset.univ := by
    ext t
    exact ⟨fun _ ↦ Finset.mem_univ t,
      fun _ ↦ Finset.mem_image.mpr ⟨Fin.rev t, Finset.mem_univ _, Fin.rev_rev t⟩⟩
  calc (finProdFromPair U V hU hV).image Prod.snd
      = Finset.univ.image (fun t : Fin r ↦ V.orderEmbOfFin hV (Fin.rev t)) := by
          simp [finProdFromPair, Finset.image_image, Function.comp_def]
    _ = ((Finset.univ : Finset (Fin r)).image Fin.rev).image (V.orderEmbOfFin hV) := by
          rw [Finset.image_image]; rfl
    _ = V := by rw [himg, V.image_orderEmbOfFin_univ hV]

/-- Explicit bijection between `r`-element antichains of `Fin n × Fin k` and pairs of `r`-element
subsets in `powersetCard r univ ×ˢ powersetCard r univ`, sending `S` to
`(S.image Prod.fst, S.image Prod.snd)`. -/
@[expose]
noncomputable def finProdAntichainCardEquiv (n k r : ℕ) :
    {S // S ∈ (antichainFinset (Fin n × Fin k)).filter fun S ↦ S.card = r} ≃
      ↑((Finset.univ : Finset (Fin n)).powersetCard r ×ˢ
        (Finset.univ : Finset (Fin k)).powersetCard r) where
  toFun S := ⟨(S.1.image Prod.fst, S.1.image Prod.snd), by
    have ⟨hSmem, hScard⟩ := Finset.mem_filter.mp S.2
    have hA := mem_antichainFinset.mp hSmem
    rw [Finset.mem_product, Finset.mem_powersetCard_univ, Finset.mem_powersetCard_univ]
    exact ⟨(Finset.card_image_of_injOn (injOn_fst_of_isAntichain_prod hA)).trans hScard,
      (Finset.card_image_of_injOn (injOn_snd_of_isAntichain_prod hA)).trans hScard⟩⟩
  invFun UV :=
    have hU : UV.1.1.card = r := Finset.mem_powersetCard_univ.mp (Finset.mem_product.mp UV.2).1
    have hV : UV.1.2.card = r := Finset.mem_powersetCard_univ.mp (Finset.mem_product.mp UV.2).2
    ⟨Finset.univ.image fun t : Fin r ↦
      (UV.1.1.orderEmbOfFin hU t, UV.1.2.orderEmbOfFin hV (Fin.rev t)),
      by
        rw [Finset.mem_filter, mem_antichainFinset_fin_prod_iff_exists_strictMono_strictAnti]
        exact ⟨UV.1.1.orderEmbOfFin hU, fun t ↦ UV.1.2.orderEmbOfFin hV (Fin.rev t),
          (UV.1.1.orderEmbOfFin hU).strictMono,
          (UV.1.2.orderEmbOfFin hV).strictMono.comp_strictAnti Fin.rev_strictAnti, rfl⟩⟩
  left_inv S := by
    apply Subtype.ext
    have hmem := Finset.mem_filter.mp S.2
    obtain ⟨f, g, hf, hg, hS_eq⟩ :=
      mem_antichainFinset_fin_prod_iff_exists_strictMono_strictAnti.mp hmem
    have hU : (S.1.image Prod.fst).card = r :=
      (Finset.card_image_of_injOn
        (injOn_fst_of_isAntichain_prod (mem_antichainFinset.mp hmem.1))).trans hmem.2
    have hV : (S.1.image Prod.snd).card = r :=
      (Finset.card_image_of_injOn
        (injOn_snd_of_isAntichain_prod (mem_antichainFinset.mp hmem.1))).trans hmem.2
    change finProdFromPair (S.1.image Prod.fst) (S.1.image Prod.snd) hU hV = S.1
    have hf_eq : f = (S.1.image Prod.fst).orderEmbOfFin hU := by
      refine Finset.orderEmbOfFin_unique hU (fun t ↦ ?_) hf
      rw [hS_eq]
      exact Finset.mem_image.mpr ⟨(f t, g t), Finset.mem_image_of_mem _ (Finset.mem_univ t), rfl⟩
    have hg_rev_eq : (fun t ↦ g (Fin.rev t)) = (S.1.image Prod.snd).orderEmbOfFin hV := by
      refine Finset.orderEmbOfFin_unique hV (fun t ↦ ?_) (hg.comp Fin.rev_strictAnti)
      rw [hS_eq]
      exact Finset.mem_image.mpr
        ⟨(f (Fin.rev t), g (Fin.rev t)),
          Finset.mem_image_of_mem _ (Finset.mem_univ (Fin.rev t)), rfl⟩
    have hg_eq : ∀ t : Fin r, g t = (S.1.image Prod.snd).orderEmbOfFin hV (Fin.rev t) := fun t ↦ by
      simpa [Fin.rev_rev] using congrFun hg_rev_eq (Fin.rev t)
    refine Eq.trans ?_ hS_eq.symm
    rw [finProdFromPair]
    congr 1
    funext t
    exact Prod.ext (congrFun hf_eq t).symm (hg_eq t).symm
  right_inv UV := by
    apply Subtype.ext
    apply Prod.ext
    · exact image_fst_finProdFromPair _ _ _ _
    · exact image_snd_finProdFromPair _ _ _ _

/-- Coercion of `PaperLib.Order.finProdAntichainCardEquiv n k r S` to
`Finset (Fin n) × Finset (Fin k)` is the pair of coordinate images `(S.image fst, S.image snd)`. -/
@[simp, grind =]
theorem coe_finProdAntichainCardEquiv_apply (n k r : ℕ)
    (S : {S // S ∈ (antichainFinset (Fin n × Fin k)).filter fun S ↦ S.card = r}) :
    (finProdAntichainCardEquiv n k r S : Finset (Fin n) × Finset (Fin k)) =
      (S.1.image Prod.fst, S.1.image Prod.snd) := by
  simp [finProdAntichainCardEquiv]

/-- The number of `r`-element antichains of `Fin n × Fin k` is `n.choose r * k.choose r`. -/
theorem card_antichainFinset_fin_prod_filter_card (n k r : ℕ) :
    ((antichainFinset (Fin n × Fin k)).filter fun S ↦ S.card = r).card =
      n.choose r * k.choose r := by
  have hcard := Fintype.card_congr (finProdAntichainCardEquiv n k r)
  rw [Fintype.card_coe, Fintype.card_coe, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_fin, Finset.card_fin] at hcard
  exact hcard

/-- Closed-form univariate antichain polynomial of the two-chain rectangular grid
`Fin n × Fin k`. -/
theorem antichainPoly_fin_prod (R : Type*) [Semiring R] (n k : ℕ) :
    antichainPoly R (Fin n × Fin k) =
      ∑ r ∈ Finset.range (min n k + 1),
        Polynomial.C ((n.choose r * k.choose r : ℕ) : R) * Polynomial.X ^ r := by
  ext m
  rw [coeff_antichainPoly, card_antichainFinset_fin_prod_filter_card, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole, @eq_comm _ m]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff, not_and_or] at hm
    rcases hm with hnm | hkm
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnm), zero_mul, Nat.cast_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), mul_zero, Nat.cast_zero]

/-- Total antichain count of `Fin n × Fin k`:
`(Order.antichainFinset (Fin n × Fin k)).card = (n + k).choose n` by Vandermonde's identity. -/
theorem card_antichainFinset_fin_prod (n k : ℕ) :
    (antichainFinset (Fin n × Fin k)).card = (n + k).choose n := by
  have heval := eval_one_antichainPoly ℕ (Fin n × Fin k)
  rw [antichainPoly_fin_prod, Polynomial.eval_finsetSum] at heval
  simp only [Polynomial.eval_C_mul, Polynomial.eval_X_pow, one_pow, mul_one, Nat.cast_id] at heval
  rw [← heval, add_comm n k, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (min n k + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_left n k))
  have hsum : ∑ r ∈ Finset.range (min n k + 1), n.choose r * k.choose r =
      ∑ r ∈ Finset.range (n + 1), n.choose r * k.choose r := by
    refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff, not_and_or] at hnot
    rcases hnot with hnm | hkm
    · exact (hnm hr).elim
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm), mul_zero]
  rw [hsum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range_succ_iff] at hr
  rw [Nat.choose_symm hr, mul_comm]

/-- The antichain width of `Fin n × Fin k` equals `min n k`. -/
@[simp, grind =]
theorem antichainWidth_fin_prod (n k : ℕ) : antichainWidth (Fin n × Fin k) = min n k := by
  apply le_antisymm
  · have hpos := card_antichainFinset_filter_pos_of_le_antichainWidth
      (P := Fin n × Fin k) (le_refl (antichainWidth (Fin n × Fin k)))
    rw [card_antichainFinset_fin_prod_filter_card] at hpos
    have hn : antichainWidth (Fin n × Fin k) ≤ n := by
      by_contra! hlt
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hk : antichainWidth (Fin n × Fin k) ≤ k := by
      by_contra! hlt
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    exact le_min hn hk
  · have hpos : 0 < ((antichainFinset (Fin n × Fin k)).filter fun S ↦ S.card = min n k).card := by
      rw [card_antichainFinset_fin_prod_filter_card]
      exact Nat.mul_pos (Nat.choose_pos (min_le_left n k)) (Nat.choose_pos (min_le_right n k))
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    have ⟨hSmem, hScard⟩ := Finset.mem_filter.mp hS
    exact hScard ▸ card_le_antichainWidth_of_mem_antichainFinset hSmem

end CanonicalPosets

/-! ### 4. Multivariate and fiber-refined antichain polynomials and concrete benchmarks -/

section MultivariateAndFiberAntichainPoly

/-- The multivariate antichain polynomial `∑ S ∈ Order.antichainFinset P, ∏ p ∈ S, X p` of a
finite preorder `P` over a commutative semiring `R`. -/
@[expose]
noncomputable def mvAntichainPoly (R : Type*) [CommSemiring R] (P : Type*) [Preorder P]
    [Fintype P] : MvPolynomial P R :=
  ∑ S ∈ antichainFinset P, ∏ p ∈ S, MvPolynomial.X p

/-- Definitional expansion of `PaperLib.Order.mvAntichainPoly R P`. -/
theorem mvAntichainPoly_def (R : Type*) [CommSemiring R] (P : Type*) [Preorder P]
    [Fintype P] : mvAntichainPoly R P = ∑ S ∈ antichainFinset P, ∏ p ∈ S, MvPolynomial.X p := by
  unfold mvAntichainPoly; rfl

/-- `PaperLib.Order.mvAntichainPoly` commutes with commutative semiring homomorphisms on
coefficients. -/
@[simp, grind =]
theorem map_mvAntichainPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : Type*) [Preorder P] [Fintype P] :
    MvPolynomial.map f (mvAntichainPoly R P) = mvAntichainPoly S P := by
  simp [mvAntichainPoly_def, map_sum, map_prod]

/-- The `π`-fiber-refined antichain polynomial of a finite preorder `P` with respect to a
fiber/layer map `π : P → ι`, obtained by renaming variables along `π`. -/
@[expose]
noncomputable def fiberAntichainPoly (R : Type*) [CommSemiring R] {P ι : Type*} [Preorder P]
    [Fintype P] (π : P → ι) : MvPolynomial ι R :=
  MvPolynomial.rename π (mvAntichainPoly R P)

/-- Definitional expansion of `PaperLib.Order.fiberAntichainPoly R π`. -/
theorem fiberAntichainPoly_def (R : Type*) [CommSemiring R] {P ι : Type*} [Preorder P]
    [Fintype P] (π : P → ι) :
    fiberAntichainPoly R π = MvPolynomial.rename π (mvAntichainPoly R P) := by
  unfold fiberAntichainPoly; rfl

/-- Fiber refinement along `id : P → P` recovers `PaperLib.Order.mvAntichainPoly R P`. -/
@[simp, grind =]
theorem fiberAntichainPoly_id (R : Type*) [CommSemiring R] (P : Type*) [Preorder P]
    [Fintype P] : fiberAntichainPoly R (id : P → P) = mvAntichainPoly R P := by
  simp [fiberAntichainPoly_def]

/-- `PaperLib.Order.fiberAntichainPoly` commutes with commutative semiring homomorphisms on
coefficients. -/
@[simp, grind =]
theorem map_fiberAntichainPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {P ι : Type*} [Preorder P] [Fintype P] (π : P → ι) :
    MvPolynomial.map f (fiberAntichainPoly R π) = fiberAntichainPoly S π := by
  rw [fiberAntichainPoly_def, fiberAntichainPoly_def, MvPolynomial.map_rename,
    map_mvAntichainPoly]

/-- Explicit product-of-variables expansion of `PaperLib.Order.fiberAntichainPoly R π`. -/
theorem fiberAntichainPoly_eq_sum_prod (R : Type*) [CommSemiring R] {P ι : Type*}
    [Preorder P] [Fintype P] (π : P → ι) :
    fiberAntichainPoly R π = ∑ S ∈ antichainFinset P, ∏ p ∈ S, MvPolynomial.X (π p) := by
  rw [fiberAntichainPoly_def, mvAntichainPoly_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_prod]
  simp

/-- Explicit bivariate two-layer expansion of `PaperLib.Order.fiberAntichainPoly R π` for
`π : P → Fin 2`. -/
theorem fiberAntichainPoly_fin_two_eq_sum (R : Type*) [CommSemiring R] {P : Type*}
    [Preorder P] [Fintype P] (π : P → Fin 2) :
    fiberAntichainPoly R π =
      ∑ S ∈ antichainFinset P,
        MvPolynomial.X 0 ^ (S.filter fun p ↦ π p = 0).card *
          MvPolynomial.X 1 ^ (S.filter fun p ↦ π p = 1).card := by
  rw [fiberAntichainPoly_eq_sum_prod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p ↦ π p = 0)]
  congr 1
  · calc ∏ p ∈ S.filter (fun p ↦ π p = 0), (MvPolynomial.X (π p) : MvPolynomial (Fin 2) R)
        = ∏ _ ∈ S.filter (fun p ↦ π p = 0), MvPolynomial.X 0 :=
          Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      _ = MvPolynomial.X 0 ^ (S.filter fun p ↦ π p = 0).card := Finset.prod_const _
  · have hfilter : S.filter (fun p ↦ ¬ π p = 0) = S.filter (fun p ↦ π p = 1) :=
      Finset.filter_congr fun p _ ↦ (show ∀ x : Fin 2, ¬ x = 0 ↔ x = 1 by decide) (π p)
    rw [hfilter]
    calc ∏ p ∈ S.filter (fun p ↦ π p = 1), (MvPolynomial.X (π p) : MvPolynomial (Fin 2) R)
        = ∏ _ ∈ S.filter (fun p ↦ π p = 1), MvPolynomial.X 1 :=
          Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      _ = MvPolynomial.X 1 ^ (S.filter fun p ↦ π p = 1).card := Finset.prod_const _

/-- Diagonal specialization sending every variable `X p ↦ Polynomial.X` recovers
`PaperLib.Order.antichainPoly R P` from `PaperLib.Order.mvAntichainPoly R P`. -/
@[simp, grind =]
theorem aeval_const_X_mvAntichainPoly (R : Type*) [CommSemiring R] (P : Type*) [Preorder P]
    [Fintype P] :
    MvPolynomial.aeval (fun _ : P ↦ (Polynomial.X : Polynomial R)) (mvAntichainPoly R P) =
      antichainPoly R P := by
  simp [mvAntichainPoly_def, antichainPoly_def, map_sum, map_prod]

/-- Diagonal specialization sending every fiber variable `X i ↦ Polynomial.X` recovers
`PaperLib.Order.antichainPoly R P` from `PaperLib.Order.fiberAntichainPoly R π`. -/
@[simp, grind =]
theorem aeval_const_X_fiberAntichainPoly (R : Type*) [CommSemiring R] {P ι : Type*}
    [Preorder P] [Fintype P] (π : P → ι) :
    MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : Polynomial R)) (fiberAntichainPoly R π) =
      antichainPoly R P := by
  rw [fiberAntichainPoly_def, MvPolynomial.aeval_rename, Function.comp_def,
    aeval_const_X_mvAntichainPoly]

end MultivariateAndFiberAntichainPoly

end Order

namespace OrderIso

/-- Renaming variables along an order isomorphism `e : P ≃o Q` transports
`PaperLib.Order.mvAntichainPoly R P` onto `PaperLib.Order.mvAntichainPoly R Q`. -/
theorem rename_mvAntichainPoly {P Q : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) (R : Type*) [CommSemiring R] :
    MvPolynomial.rename e (Order.mvAntichainPoly R P) = Order.mvAntichainPoly R Q := by
  rw [Order.mvAntichainPoly_def, Order.mvAntichainPoly_def, map_sum,
    ← Finset.sum_attach (antichainFinset P), ← Finset.sum_attach (antichainFinset Q)]
  refine Fintype.sum_equiv (antichainFinsetEquiv e) _ _ fun S ↦ ?_
  rw [map_prod, coe_antichainFinsetEquiv_apply, Finset.prod_map]
  simp

/-- Fiber-compatible `OrderIso` invariance: if `e : P ≃o Q` satisfies `∀ p, π₂ (e p) = π₁ p`,
then `PaperLib.Order.fiberAntichainPoly R π₁ = PaperLib.Order.fiberAntichainPoly R π₂`. -/
theorem fiberAntichainPoly_eq {P Q ι : Type*} [Preorder P] [Fintype P]
    [Preorder Q] [Fintype Q] (e : P ≃o Q) (R : Type*) [CommSemiring R]
    {π₁ : P → ι} {π₂ : Q → ι} (hπ : ∀ p, π₂ (e p) = π₁ p) :
    Order.fiberAntichainPoly R π₁ = Order.fiberAntichainPoly R π₂ := by
  have hcomp : π₂ ∘ e = π₁ := funext hπ
  rw [Order.fiberAntichainPoly_def, Order.fiberAntichainPoly_def, ← rename_mvAntichainPoly e R,
    MvPolynomial.rename_rename, hcomp]

end OrderIso

namespace Order

section FiberAntichainPolyDual

/-- Passing to `Pᵒᵈ` along `OrderDual.ofDual` preserves `PaperLib.Order.fiberAntichainPoly`. -/
@[simp]
theorem fiberAntichainPoly_orderDual (R : Type*) [CommSemiring R] {P ι : Type*}
    [Preorder P] [Fintype P] (π : P → ι) :
    fiberAntichainPoly R (π ∘ OrderDual.ofDual) = fiberAntichainPoly R π := by
  rw [fiberAntichainPoly_eq_sum_prod, fiberAntichainPoly_eq_sum_prod,
    ← Finset.sum_attach (antichainFinset Pᵒᵈ), ← Finset.sum_attach (antichainFinset P)]
  refine Fintype.sum_equiv (antichainFinsetOrderDualEquiv P) _ _ fun S ↦ ?_
  rw [coe_antichainFinsetOrderDualEquiv_apply, Finset.prod_map]
  rfl

end FiberAntichainPolyDual

/-! ### 5. Concrete positive/negative benchmarks and sharpness witnesses -/

section Benchmarks

/-- Positive benchmark: the `2 × 2` diamond grid `Fin 2 × Fin 2` has antichain polynomial
`1 + 4 X + X ^ 2` over `ℤ`. -/
theorem antichainPoly_fin_two_prod_fin_two :
    antichainPoly ℤ (Fin 2 × Fin 2) = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [antichainPoly_fin_prod, show min 2 2 + 1 = 3 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

/-- Companion chain benchmark: the `4`-element chain `Fin 4` has antichain polynomial `1 + 4 X`
over `ℤ`. -/
theorem antichainPoly_fin_four :
    antichainPoly ℤ (Fin 4) = 1 + 4 * Polynomial.X := by
  rw [antichainPoly_fin]
  norm_num

/-- Separation benchmark: `Fin 2 × Fin 2` and `Fin 4` share cardinality `4` and linear prefix
`1 + 4 X`, but are separated by `PaperLib.Order.antichainPoly ℤ`. -/
theorem antichainPoly_fin_two_prod_fin_two_ne_fin_four :
    antichainPoly ℤ (Fin 2 × Fin 2) ≠ antichainPoly ℤ (Fin 4) := by
  intro h
  have h2 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 2) h
  rw [antichainPoly_fin_two_prod_fin_two, antichainPoly_fin_four] at h2
  norm_num [Polynomial.coeff_one, Polynomial.coeff_X] at h2

/-- Concrete bivariate benchmark: under the first-coordinate row projection
`Prod.fst : Fin 2 × Fin 2 → Fin 2`, the two-layer antichain polynomial equals
`1 + 2 X₀ + 2 X₁ + X₀ X₁` over `ℤ`. -/
theorem fiberAntichainPoly_fst_fin_two_prod_fin_two :
    fiberAntichainPoly ℤ (Prod.fst : Fin 2 × Fin 2 → Fin 2) =
      1 + 2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have huniv : antichainFinset (Fin 2 × Fin 2) =
      {∅, {(0, 0)}, {(0, 1)}, {(1, 0)}, {(1, 1)}, {(0, 1), (1, 0)}} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun S hS ↦ ?_) ?_
    · rw [mem_antichainFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | (simp; done)
        | (rw [Finset.coe_insert, Finset.coe_singleton, isAntichain_insert]
           refine ⟨IsAntichain.singleton, fun b hb _ ↦ ?_⟩
           rw [Set.mem_singleton_iff] at hb
           subst hb
           decide)
    · rw [card_antichainFinset_fin_prod]
      decide
  rw [fiberAntichainPoly_eq_sum_prod, huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.prod_singleton]
  rw [Finset.prod_pair (by decide)]
  ring

/-- Characteristic-zero sharpness witness: on `Fin 2` over `ZMod 2`, `PaperLib.Order.antichainPoly`
equals `1` (natural degree `0`), strictly below `Order.antichainWidth (Fin 2) = 1`. -/
theorem natDegree_antichainPoly_zmod_two_fin_two_lt :
    (antichainPoly (ZMod 2) (Fin 2)).natDegree < antichainWidth (Fin 2) := by
  have hpoly : antichainPoly (ZMod 2) (Fin 2) = 1 := by
    rw [antichainPoly_fin]
    simp [show (2 : ZMod 2) = 0 by decide]
  have hw : antichainWidth (Fin 2) = 1 := by
    have hpos : 0 < antichainWidth (Fin 2) := antichainWidth_pos_of_nonempty (Fin 2)
    have hle : antichainWidth (Fin 2) ≤ 1 := by
      rw [antichainWidth_le_iff, hasBoundedAntichainWidth_iff]
      intro A hA
      exact mem_antichainFinset_of_linearOrder.mp (mem_antichainFinset.mpr hA)
    omega
  rw [hpoly, hw, Polynomial.natDegree_one]
  exact Nat.zero_lt_one

end Benchmarks

end Order

end PaperLib
