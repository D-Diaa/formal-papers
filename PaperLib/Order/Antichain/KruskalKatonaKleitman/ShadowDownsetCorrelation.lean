/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.Cascade
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SetFamily.Kleitman

/-!
# Kruskal–Katona Shadow Optimality, Lovász Shadow Bounds, and Kleitman Correlation

This module develops four interconnected pillars of extremal order theory on Boolean lattices and
finite linear orders inside `namespace PaperLib.Order.Antichain.KruskalKatonaKleitman`, proved
unconditionally under standard Lean axioms while reusing `Mathlib.Combinatorics.SetFamily`
foundations (`KruskalKatona`, `HarrisKleitman`, `Kleitman`, `FourFunctions`):

1. **Binomial $k$-cascade representations**: the predicate `IsBinomialCascade` for descending
   binomial expansions $m = \sum_{r=t}^{k} \binom{a_r}{r}$ with $a_k > \cdots > a_t \ge t \ge 1$,
   structural properties, existence and uniqueness bridged to `Nat.cascadeExp` and
   `Nat.kruskalKatonaLowerShadow`, and exact cardinality and shadow identities for colexicographic
   initial segments.
2. **Kruskal–Katona lower-shadow optimality on finite linear orders and $UV$-compression**:
   order-isomorphism transport from `Fin n` to `[Finite α] [LinearOrder α]` and arbitrary finite
   subsets (`[DecidableEq α]`), together with public `IsUsefulUVCompression`, `colexMeasure`, and
   strict colex-measure decrease under nontrivial $UV$-compressions.
3. **Lovász real-valued shadow theorem and Erdős–Ko–Rado intersecting antichain corollary**:
   real binomial shadow bounds and integer rigidity on `M.powersetCard r`, the Erdős–Ko–Rado
   bound for intersecting $r$-uniform families on arbitrary finite types, and `starFamily`
   extremality.
4. **Kleitman downset/upset correlation and intersecting union bounds**: `LowerSet (Finset α)`
   lattice correlation, multi-family iterated Kleitman correlation for downsets and upsets, and
   Kleitman's union bound for $k$ intersecting families without requiring `[Nonempty α]`.

## Main definitions

* `PaperLib.Order.Antichain.KruskalKatonaKleitman.IsBinomialCascade`: predicate for a valid
  descending $k$-binomial cascade list `[(a_k, k), ..., (a_t, t)]`.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.binomialCascadeSum`: sum
  $\sum_{(a, r) \in L} \binom{a}{r}$ of a binomial cascade list.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.binomialCascadeLowerShadow`: lower-shadow sum
  $\sum_{(a, r) \in L} \binom{a}{r - 1}$ of a binomial cascade list.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.IsUsefulUVCompression`: useful $UV$-compression
  condition on a linear order (`Disjoint U V`, `#U = #V`, and `U.max' < V.max'`).
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.colexMeasure`: colexicographic binary-weight
  measure of a set family on a finite linear order.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.starFamily`: canonical $r$-uniform star family
  centered at an element `x₀ : α`.

## Main results

* `PaperLib.Order.Antichain.KruskalKatonaKleitman.colexCascade_binomialRepresentation_unique`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.existsUnique_colexCascade_binomialRepresentation`:
  existence and uniqueness of the $k$-binomial cascade representation.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.colexCascade_initSeg_card`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.colexCascade_initSeg_shadow_card`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.colexInitSeg_shadow_card_eq_lowerShadow`:
  exact cardinality and lower-shadow formulas for colex initial segments.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.kruskalKatona_lowerShadow_colexOptimal`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kruskalKatona_iteratedShadow_colexOptimal`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kruskalKatona_lowerShadow_ge_cascade`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kruskalKatona_lowerShadow_ge_cascade_finset`:
  Kruskal–Katona colex optimality and cascade lower bounds on arbitrary finite linear orders and
  ground types.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.uvCompression_shadow_card_le`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.uvCompression_colexMeasure_lt`: shadow reduction
  and strict colex-measure decrease under useful $UV$-compressions.
* Lovász real-valued shadow inequalities and integer equality rigidity:
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.lovaszReal_kruskalKatona_shadowBound`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.lovaszReal_kruskalKatona_iteratedShadowBound`,
  and
`PaperLib.Order.Antichain.KruskalKatonaKleitman.lovaszReal_kruskalKatona_equality_iff_powersetCard`.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.erdosKoRado_intersectingAntichain`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.erdosKoRado_star_attainment`: Erdős–Ko–Rado
  bound and star-family attainment on arbitrary finite types.
* `PaperLib.Order.Antichain.KruskalKatonaKleitman.kleitman_lowerSet_correlation`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kleitman_multiDownset_correlation`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kleitman_multiUpset_correlation`,
  `PaperLib.Order.Antichain.KruskalKatonaKleitman.kleitman_union_intersecting_bound`:
  `LowerSet` Kleitman correlation, multi-family iterated Kleitman correlation, and union bound for
  $k$ intersecting families.

## References

* P. Erdős, C. Ko, and R. Rado, *Intersection theorems for systems of finite sets* (1961), The
  Quarterly Journal of Mathematics 12, 313–320.
* J. B. Kruskal, *The number of simplices in a complex*, in *Mathematical Optimization Techniques*
  (1963), University of California Press, 251–278.
* [D. J. Kleitman, *Families of non-disjoint subsets*][kleitman1966] (1966), Journal of
  Combinatorial Theory 1, 153–155, doi:10.1016/s0021-9800(66)80012-1, Zbl 0141.00801.
* G. O. H. Katona, *A theorem of finite sets*, in *Theory of Graphs (Proc. Colloq., Tihany, 1966)*
  (1968), Academic Press, 187–207.
* L. Lovász, *Combinatorial Problems and Exercises* (1979), North-Holland, Ch. 13, Problem 31.
* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.

## Tags

Kruskal–Katona, Lovász shadow, Erdős–Ko–Rado, Kleitman correlation, binomial cascade, UV-compression
-/

public section

namespace PaperLib.Order.Antichain.KruskalKatonaKleitman

open Finset
open scoped FinsetFamily

/-! ### 1. Binomial `k`-Cascade Representation & Uniqueness -/

section BinomialCascade

/-- Predicate asserting that `L : List (ℕ × ℕ)` is a valid `k`-binomial cascade representation
`[(a_k, k), (a_{k-1}, k - 1), ..., (a_t, t)]` with `a_k > ⋯ > a_t ≥ t ≥ 1`. -/
def IsBinomialCascade (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ L.head?, p.2 = k) ∧
    L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) ∧
    (∀ p ∈ L, p.2 ≤ p.1 ∧ 1 ≤ p.2)

/-- Characterization lemma for `IsBinomialCascade`. -/
theorem isBinomialCascade_iff {k : ℕ} {L : List (ℕ × ℕ)} :
    IsBinomialCascade k L ↔
      (∀ p ∈ L.head?, p.2 = k) ∧
        L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) ∧
        (∀ p ∈ L, p.2 ≤ p.1 ∧ 1 ≤ p.2) :=
  Iff.rfl

/-- Every head pair of a `k`-binomial cascade has second coordinate `k`. -/
theorem IsBinomialCascade.head?_eq {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsBinomialCascade k L) {p : ℕ × ℕ} (hp : p ∈ L.head?) : p.2 = k :=
  hL.1 p hp

/-- Consecutive pairs `(p, q)` in a `k`-binomial cascade satisfy `q.1 < p.1` and `p.2 = q.2 + 1`. -/
theorem IsBinomialCascade.isChain {k : ℕ} {L : List (ℕ × ℕ)} (hL : IsBinomialCascade k L) :
    L.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) :=
  hL.2.1

/-- Every entry `p` of a `k`-binomial cascade satisfies `1 ≤ p.2 ≤ p.1`. -/
theorem IsBinomialCascade.bounds {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsBinomialCascade k L) {p : ℕ × ℕ} (hp : p ∈ L) : p.2 ≤ p.1 ∧ 1 ≤ p.2 :=
  hL.2.2 p hp

/-- The empty list is a valid `k`-binomial cascade (representing `0`). -/
@[simp]
theorem isBinomialCascade_nil (k : ℕ) : IsBinomialCascade k [] :=
  ⟨fun _ h ↦ by simp at h, List.IsChain.nil, fun _ h ↦ by simp at h⟩

/-- The sum `∑ (a_r, r) ∈ L, C(a_r, r)` of a binomial cascade list. -/
def binomialCascadeSum (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun p ↦ p.1.choose p.2).sum

/-- Empty-list evaluation of `binomialCascadeSum`. -/
@[simp, grind =]
theorem binomialCascadeSum_nil : binomialCascadeSum [] = 0 := by
  rfl

/-- Cons evaluation of `binomialCascadeSum`. -/
@[simp, grind =]
theorem binomialCascadeSum_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    binomialCascadeSum (p :: L) = p.1.choose p.2 + binomialCascadeSum L := by
  rfl

/-- Append additivity of `binomialCascadeSum`. -/
theorem binomialCascadeSum_append (L₁ L₂ : List (ℕ × ℕ)) :
    binomialCascadeSum (L₁ ++ L₂) = binomialCascadeSum L₁ + binomialCascadeSum L₂ := by
  simp [binomialCascadeSum]

/-- The lower-shadow sum `∑ (a_r, r) ∈ L, C(a_r, r - 1)` of a binomial cascade list. -/
def binomialCascadeLowerShadow (L : List (ℕ × ℕ)) : ℕ :=
  (L.map fun p ↦ p.1.choose (p.2 - 1)).sum

/-- Empty-list evaluation of `binomialCascadeLowerShadow`. -/
@[simp, grind =]
theorem binomialCascadeLowerShadow_nil : binomialCascadeLowerShadow [] = 0 := by
  rfl

/-- Cons evaluation of `binomialCascadeLowerShadow`. -/
@[simp, grind =]
theorem binomialCascadeLowerShadow_cons (p : ℕ × ℕ) (L : List (ℕ × ℕ)) :
    binomialCascadeLowerShadow (p :: L) =
      p.1.choose (p.2 - 1) + binomialCascadeLowerShadow L := by
  rfl

/-- Append additivity of `binomialCascadeLowerShadow`. -/
theorem binomialCascadeLowerShadow_append (L₁ L₂ : List (ℕ × ℕ)) :
    binomialCascadeLowerShadow (L₁ ++ L₂) =
      binomialCascadeLowerShadow L₁ + binomialCascadeLowerShadow L₂ := by
  simp [binomialCascadeLowerShadow]

/-- Every canonical expansion `Nat.cascadeExp k m` satisfies `IsBinomialCascade k`. -/
theorem isBinomialCascade_cascadeExp (k m : ℕ) :
    IsBinomialCascade k (Nat.cascadeExp k m) :=
  ⟨Nat.cascadeExp_head? k m, Nat.cascadeExp_isChain k m, fun _ hp ↦ Nat.cascadeExp_bounds k m hp⟩

private lemma cascadeChain_pairwise_lt :
    ∀ {M : List (ℕ × ℕ)}, M.IsChain (fun p q ↦ q.1 < p.1 ∧ p.2 = q.2 + 1) →
      M.Pairwise (fun p q ↦ q.1 < p.1 ∧ q.2 < p.2)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | _ :: _ :: _, h => by
    have h1 := (List.isChain_cons_cons.mp h).1
    have hp := cascadeChain_pairwise_lt (List.isChain_cons_cons.mp h).2
    refine List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim ?_ ?_, hp⟩
    · intro heq
      exact heq ▸ ⟨h1.1, by omega⟩
    · intro hz'
      have h2 := (List.pairwise_cons.mp hp).1 z hz'
      exact ⟨h2.1.trans h1.1, by omega⟩

/-- A `k`-binomial cascade is strictly decreasing in both coordinates pairwise. -/
theorem IsBinomialCascade.pairwise {k : ℕ} {L : List (ℕ × ℕ)} (hL : IsBinomialCascade k L) :
    L.Pairwise (fun p q ↦ q.1 < p.1 ∧ q.2 < p.2) :=
  cascadeChain_pairwise_lt hL.isChain

/-- Every `k`-binomial cascade has distinct entries (`Nodup`). -/
theorem IsBinomialCascade.nodup {k : ℕ} {L : List (ℕ × ℕ)} (hL : IsBinomialCascade k L) :
    L.Nodup :=
  List.Pairwise.imp (fun {x y} h (heq : x = y) ↦ lt_irrefl x.1 (heq ▸ h.1)) hL.pairwise

/-- Every nonempty `k`-binomial cascade has strictly positive binomial sum. -/
theorem IsBinomialCascade.pos_of_ne_nil {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsBinomialCascade k L) (hne : L ≠ []) :
    0 < binomialCascadeSum L := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons p L' =>
    have hp : p.2 ≤ p.1 := (hL.bounds List.mem_cons_self).1
    have hpos : 0 < p.1.choose p.2 := Nat.choose_pos hp
    rw [binomialCascadeSum_cons]
    omega

/-- A `k`-binomial cascade has sum `0` if and only if it is empty. -/
theorem IsBinomialCascade.sum_eq_zero_iff {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : IsBinomialCascade k L) :
    binomialCascadeSum L = 0 ↔ L = [] := by
  constructor
  · intro hzero
    by_contra hne
    have hpos := hL.pos_of_ne_nil hne
    omega
  · rintro rfl
    exact binomialCascadeSum_nil

private lemma isBinomialCascade_length_le_aux :
    ∀ (M : List (ℕ × ℕ)) (r : ℕ), IsBinomialCascade r M → M.length ≤ r
  | [], _, _ => Nat.zero_le _
  | p :: M', r, hM => by
    have hp2 : p.2 = r := hM.head?_eq (by simp)
    have hp_pos : 1 ≤ p.2 := (hM.bounds List.mem_cons_self).2
    cases M' with
    | nil => simp; omega
    | cons q M'' =>
      have hstep := (List.isChain_cons_cons.mp hM.isChain).1
      have htail_chain := (List.isChain_cons_cons.mp hM.isChain).2
      have htail : IsBinomialCascade q.2 (q :: M'') :=
        ⟨fun x hx ↦ by simp only [List.head?_cons, Option.mem_some_iff] at hx; subst hx; rfl,
          htail_chain, fun x hx ↦ hM.bounds (List.mem_cons_of_mem _ hx)⟩
      have ih := isBinomialCascade_length_le_aux (q :: M'') q.2 htail
      simp only [List.length_cons] at ih ⊢
      omega

/-- The number of terms in a `k`-binomial cascade is at most `k`. -/
theorem IsBinomialCascade.length_le {k : ℕ} {L : List (ℕ × ℕ)} (hL : IsBinomialCascade k L) :
    L.length ≤ k :=
  isBinomialCascade_length_le_aux L k hL

/-- Any `k`-binomial cascade (`1 ≤ k`) with sum `m` coincides with `Nat.cascadeExp k m`. -/
theorem IsBinomialCascade.eq_cascadeExp {k m : ℕ} {L : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (hL : IsBinomialCascade k L) (hsum : binomialCascadeSum L = m) :
    L = Nat.cascadeExp k m :=
  Nat.cascadeExp_unique hk hL.1 hL.2.1 hL.2.2 hsum

/-- **Uniqueness of the `k`-binomial cascade representation**: two `k`-binomial cascades (`1 ≤ k`)
with the same binomial sum are identical. -/
theorem colexCascade_binomialRepresentation_unique {k : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (hL₁ : IsBinomialCascade k L₁) (hL₂ : IsBinomialCascade k L₂)
    (hsum : binomialCascadeSum L₁ = binomialCascadeSum L₂) :
    L₁ = L₂ := by
  rw [hL₁.eq_cascadeExp hk rfl, hL₂.eq_cascadeExp hk hsum.symm]

/-- **Existence and uniqueness of the `k`-binomial cascade representation**: for every `k ≥ 1`
and `m : ℕ`, there is a unique `k`-binomial cascade `L` with `binomialCascadeSum L = m`. -/
theorem existsUnique_colexCascade_binomialRepresentation {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃! L : List (ℕ × ℕ), IsBinomialCascade k L ∧ binomialCascadeSum L = m :=
  ⟨Nat.cascadeExp k m, ⟨isBinomialCascade_cascadeExp k m, Nat.sum_cascadeExp hk m⟩,
    fun _ ⟨hL, hsum⟩ ↦ hL.eq_cascadeExp hk hsum⟩

/-- Bridge from `binomialCascadeSum` to `Nat.cascadeExp`. -/
@[simp, grind =]
theorem binomialCascadeSum_cascadeExp {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    binomialCascadeSum (Nat.cascadeExp k m) = m :=
  Nat.sum_cascadeExp hk m

/-- Bridge from `binomialCascadeLowerShadow` to `Nat.kruskalKatonaLowerShadow`. -/
@[simp, grind =]
theorem binomialCascadeLowerShadow_cascadeExp (k m : ℕ) :
    binomialCascadeLowerShadow (Nat.cascadeExp k m) = Nat.kruskalKatonaLowerShadow k m :=
  (Nat.kruskalKatonaLowerShadow_def k m).symm

/-- Cardinality of the colex initial segment on `Fin n` indexed by a `k`-binomial cascade. -/
theorem colexCascade_initSeg_card {n k : ℕ} {L : List (ℕ × ℕ)}
    (hle : binomialCascadeSum L ≤ n.choose k) :
    #(Finset.colexInitSegCard n k (binomialCascadeSum L)) = binomialCascadeSum L :=
  Finset.card_colexInitSegCard hle

/-- Every nonempty colex initial segment `Finset.Colex.initSeg s` on `Fin n` equals
`Finset.colexInitSegCard n #s #(Finset.Colex.initSeg s)`. -/
theorem colexInitSeg_eq_colexInitSegCard {n : ℕ} (s : Finset (Fin n)) :
    Finset.Colex.initSeg s = Finset.colexInitSegCard n #s #(Finset.Colex.initSeg s) :=
  Finset.colexInitSegCard_eq_of_isInitSeg Finset.Colex.isInitSeg_initSeg

/-- Shadow cardinality of the colex initial segment on `Fin n` indexed by a `k`-binomial cascade
equals `binomialCascadeLowerShadow L`. -/
theorem colexCascade_initSeg_shadow_card {n k : ℕ} {L : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (hL : IsBinomialCascade k L) (hle : binomialCascadeSum L ≤ n.choose k) :
    #(∂ (Finset.colexInitSegCard n k (binomialCascadeSum L))) = binomialCascadeLowerShadow L := by
  rw [Finset.card_shadow_colexInitSegCard hk hle, ← binomialCascadeLowerShadow_cascadeExp,
    ← hL.eq_cascadeExp hk rfl]

/-- Shadow cardinality of `Finset.Colex.initSeg s` on `Fin n` in terms of
`Nat.kruskalKatonaLowerShadow`. -/
theorem colexInitSeg_shadow_card_eq_lowerShadow {n : ℕ} {s : Finset (Fin n)} (hs : 1 ≤ #s) :
    #(∂ (Finset.Colex.initSeg s)) =
      Nat.kruskalKatonaLowerShadow #s #(Finset.Colex.initSeg s) := by
  have hle : #(Finset.Colex.initSeg s) ≤ n.choose #s := by
    have hsub : Finset.Colex.initSeg s ⊆ (univ : Finset (Fin n)).powersetCard #s := by
      intro t ht
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.Colex.mem_initSeg.mp ht).1.symm⟩
    calc #(Finset.Colex.initSeg s) ≤ #((univ : Finset (Fin n)).powersetCard #s) :=
          Finset.card_le_card hsub
      _ = n.choose #s := by simp
  conv_lhs => rw [colexInitSeg_eq_colexInitSegCard s]
  exact Finset.card_shadow_colexInitSegCard hs hle

end BinomialCascade

/-! ### 2. Kruskal–Katona Lower-Shadow Optimality on Finite Linear Orders & UV-Compression -/

section KruskalKatonaGeneral

private def mapFamilyEquiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (𝒜 : Finset (Finset α)) : Finset (Finset β) :=
  𝒜.image (Finset.image e)

private lemma image_equiv_injective {α β : Type*} [DecidableEq β]
    (e : α ≃ β) : Function.Injective (fun s : Finset α ↦ s.image e) := by
  intro s t hst
  ext a
  have h := Finset.ext_iff.mp hst (e a)
  simpa [Finset.mem_image, e.injective.eq_iff] using h

private lemma card_mapFamilyEquiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) (𝒜 : Finset (Finset α)) :
    #(mapFamilyEquiv e 𝒜) = #𝒜 :=
  Finset.card_image_of_injective 𝒜 (image_equiv_injective e)

private lemma sized_mapFamilyEquiv {α β : Type*} [DecidableEq β]
    (e : α ≃ β) {𝒜 : Finset (Finset α)} {r : ℕ} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    ((mapFamilyEquiv e 𝒜 : Finset (Finset β)) : Set (Finset β)).Sized r := by
  intro t ht
  rw [Finset.mem_coe, mapFamilyEquiv, Finset.mem_image] at ht
  rcases ht with ⟨s, hs, rfl⟩
  rw [Finset.card_image_of_injective s e.injective]
  exact h𝒜 hs

private lemma shadow_mapFamilyEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (𝒜 : Finset (Finset α)) :
    ∂ (mapFamilyEquiv e 𝒜) = mapFamilyEquiv e (∂ 𝒜) := by
  ext t
  simp only [Finset.mem_shadow_iff, mapFamilyEquiv, Finset.mem_image]
  constructor
  · rintro ⟨s', ⟨s, hs, rfl⟩, b, hb, rfl⟩
    rw [Finset.mem_image] at hb
    rcases hb with ⟨a, ha, rfl⟩
    refine ⟨s.erase a, ⟨s, hs, a, ha, rfl⟩, Finset.image_erase e.injective s a⟩
  · rintro ⟨u, ⟨s, hs, a, ha, rfl⟩, rfl⟩
    refine ⟨s.image e, ⟨s, hs, rfl⟩, e a, Finset.mem_image_of_mem e ha,
      (Finset.image_erase e.injective s a).symm⟩

private lemma shadow_iterate_mapFamilyEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (𝒜 : Finset (Finset α)) :
    ∀ k : ℕ, ∂^[k] (mapFamilyEquiv e 𝒜) = mapFamilyEquiv e (∂^[k] 𝒜)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      shadow_iterate_mapFamilyEquiv e 𝒜 k, shadow_mapFamilyEquiv e]

private lemma isInitSeg_mapFamilyOrderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {𝒞 : Finset (Finset α)} {r : ℕ} (h𝒞 : Finset.Colex.IsInitSeg 𝒞 r) :
    Finset.Colex.IsInitSeg (mapFamilyEquiv e.toEquiv 𝒞) r := by
  refine ⟨sized_mapFamilyEquiv e.toEquiv h𝒞.1, ?_⟩
  intro A B hA ⟨hBA, hBcard⟩
  rw [mapFamilyEquiv, Finset.mem_image] at hA ⊢
  rcases hA with ⟨A₀, hA₀, rfl⟩
  let B₀ : Finset α := B.image e.symm
  have hB_eq : B₀.image e = B := by
    ext b
    simp [B₀, Finset.mem_image]
  have hB₀_card : #B₀ = r := by
    rw [← hBcard, ← hB_eq, Finset.card_image_of_injective B₀ e.injective]
  have hlt : toColex B₀ < toColex A₀ := by
    rw [← Finset.Colex.toColex_image_lt_toColex_image e.strictMono, hB_eq]
    exact hBA
  exact ⟨B₀, h𝒞.2 hA₀ ⟨hlt, hB₀_card⟩, hB_eq⟩

/-- **Kruskal–Katona lower-shadow optimality on arbitrary finite linear orders**:
for any `[Finite α] [LinearOrder α]`, any `r`-uniform family `𝒜 : Finset (Finset α)`, and any
colex initial segment `𝒞 : Finset (Finset α)` of `r`-sets with `#𝒞 ≤ #𝒜`, we have
`#(∂ 𝒞) ≤ #(∂ 𝒜)`. -/
theorem kruskalKatona_lowerShadow_colexOptimal {α : Type*} [Finite α] [LinearOrder α]
    {r : ℕ} {𝒜 𝒞 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (h𝒞𝒜 : #𝒞 ≤ #𝒜) (h𝒞 : Finset.Colex.IsInitSeg 𝒞 r) :
    #(∂ 𝒞) ≤ #(∂ 𝒜) := by
  cases nonempty_fintype α
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have h𝒜' := sized_mapFamilyEquiv e.toEquiv h𝒜
  have h𝒞' := isInitSeg_mapFamilyOrderIso e h𝒞
  have hcard : #(mapFamilyEquiv e.toEquiv 𝒞) ≤ #(mapFamilyEquiv e.toEquiv 𝒜) := by
    rwa [card_mapFamilyEquiv, card_mapFamilyEquiv]
  have hkk := Finset.kruskal_katona h𝒜' hcard h𝒞'
  rwa [shadow_mapFamilyEquiv, shadow_mapFamilyEquiv, card_mapFamilyEquiv, card_mapFamilyEquiv]
    at hkk

/-- **Iterated Kruskal–Katona shadow optimality on arbitrary finite linear orders**:
for any `k : ℕ`, `#(∂^[k] 𝒞) ≤ #(∂^[k] 𝒜)`. -/
theorem kruskalKatona_iteratedShadow_colexOptimal {α : Type*} [Finite α] [LinearOrder α]
    {r k : ℕ} {𝒜 𝒞 : Finset (Finset α)}
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (h𝒞𝒜 : #𝒞 ≤ #𝒜) (h𝒞 : Finset.Colex.IsInitSeg 𝒞 r) :
    #(∂^[k] 𝒞) ≤ #(∂^[k] 𝒜) := by
  cases nonempty_fintype α
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  have h𝒜' := sized_mapFamilyEquiv e.toEquiv h𝒜
  have h𝒞' := isInitSeg_mapFamilyOrderIso e h𝒞
  have hcard : #(mapFamilyEquiv e.toEquiv 𝒞) ≤ #(mapFamilyEquiv e.toEquiv 𝒜) := by
    rwa [card_mapFamilyEquiv, card_mapFamilyEquiv]
  have hkk := Finset.iterated_kk (k := k) h𝒜' hcard h𝒞'
  rwa [shadow_iterate_mapFamilyEquiv, shadow_iterate_mapFamilyEquiv,
    card_mapFamilyEquiv, card_mapFamilyEquiv] at hkk

/-- **Explicit Kruskal–Katona cascade lower bound on finite linear orders**:
for any `[Finite α] [LinearOrder α]`, `1 ≤ r`, and `r`-uniform `𝒜 : Finset (Finset α)`,
`Nat.kruskalKatonaLowerShadow r #𝒜 ≤ #(∂ 𝒜)`. -/
theorem kruskalKatona_lowerShadow_ge_cascade {α : Type*} [Finite α] [LinearOrder α]
    {r : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    Nat.kruskalKatonaLowerShadow r #𝒜 ≤ #(∂ 𝒜) := by
  cases nonempty_fintype α
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let 𝒜' : Finset (Finset (Fin (Fintype.card α))) := mapFamilyEquiv e.toEquiv 𝒜
  have h𝒜' : (𝒜' : Set (Finset (Fin (Fintype.card α)))).Sized r :=
    sized_mapFamilyEquiv e.toEquiv h𝒜
  have hle_choose : #𝒜' ≤ (Fintype.card α).choose r := by
    have hsub : 𝒜' ⊆ (univ : Finset (Fin (Fintype.card α))).powersetCard r := by
      intro s hs
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, h𝒜' hs⟩
    calc #𝒜' ≤ #((univ : Finset (Fin (Fintype.card α))).powersetCard r) :=
          Finset.card_le_card hsub
      _ = (Fintype.card α).choose r := by simp
  let 𝒞 := Finset.colexInitSegCard (Fintype.card α) r #𝒜'
  have h𝒞_card : #𝒞 = #𝒜' := Finset.card_colexInitSegCard hle_choose
  have hkk : #(∂ 𝒞) ≤ #(∂ 𝒜') :=
    Finset.kruskal_katona h𝒜' h𝒞_card.le (Finset.isInitSeg_colexInitSegCard _ _ _)
  rw [Finset.card_shadow_colexInitSegCard hr hle_choose] at hkk
  simpa [𝒜', shadow_mapFamilyEquiv, card_mapFamilyEquiv] using hkk

/-- **Explicit Kruskal–Katona cascade lower bound on arbitrary types via finite subset embeddings**:
for any `{α : Type*} [DecidableEq α]`, `1 ≤ r`, and `r`-uniform `𝒜 : Finset (Finset α)`,
`Nat.kruskalKatonaLowerShadow r #𝒜 ≤ #(∂ 𝒜)` without requiring `[Fintype α]` or `[LinearOrder α]`.
-/
theorem kruskalKatona_lowerShadow_ge_cascade_finset {α : Type*} [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) :
    Nat.kruskalKatonaLowerShadow r #𝒜 ≤ #(∂ 𝒜) := by
  -- Step 1: Restrict `𝒜` to the finite union `U = ⋃ s ∈ 𝒜, s` via `s.subtype (· ∈ U)`.
  let U : Finset α := 𝒜.biUnion id
  have hmemU : ∀ s ∈ 𝒜, s ⊆ U := fun s hs ↦ Finset.subset_biUnion_of_mem id hs
  let restrict : Finset α → Finset U := fun s ↦ s.subtype (· ∈ U)
  let proj : Finset U → Finset α := fun t ↦ t.image Subtype.val
  have hproj_restrict : ∀ s ∈ 𝒜, proj (restrict s) = s := by
    intro s hs
    ext a
    simp only [proj, restrict, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hb, hba⟩ ↦ hba ▸ hb, fun ha ↦ ⟨a, hmemU s hs ha, ha, rfl⟩⟩
  let lift : Finset (Finset U) := 𝒜.image restrict
  have hlift_card : #lift = #𝒜 := by
    refine Finset.card_image_of_injOn ?_
    intro s₁ hs₁ s₂ hs₂ h
    rw [← hproj_restrict s₁ hs₁, ← hproj_restrict s₂ hs₂, h]
  have hlift_sized : (lift : Set (Finset U)).Sized r := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_image] at ht
    rcases ht with ⟨s, hs, rfl⟩
    have hcard_eq : #(restrict s) = #s := by
      conv_rhs => rw [← hproj_restrict s hs]
      exact (Finset.card_image_of_injective (restrict s) Subtype.val_injective).symm
    rw [hcard_eq]
    exact h𝒜 hs
  -- Step 2: Embed the shadow of `lift` injectively into `∂ 𝒜` along `proj`.
  have hsh_le : #(∂ lift) ≤ #(∂ 𝒜) := by
    have hproj_inj : Function.Injective proj := by
      intro t₁ t₂ h
      ext ⟨a, ha⟩
      have hmem := Finset.ext_iff.mp h a
      simp only [proj, Finset.mem_image, Subtype.exists] at hmem
      constructor
      · intro h1
        obtain ⟨_, _, hb, hba⟩ := hmem.mp ⟨a, ha, h1, rfl⟩
        exact hba ▸ hb
      · intro h2
        obtain ⟨_, _, hb, hba⟩ := hmem.mpr ⟨a, ha, h2, rfl⟩
        exact hba ▸ hb
    rw [← Finset.card_image_of_injective (∂ lift) hproj_inj]
    refine Finset.card_le_card ?_
    intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨t, ht, rfl⟩
    rw [Finset.mem_shadow_iff] at ht ⊢
    rcases ht with ⟨s', hs', a', ha', rfl⟩
    rw [Finset.mem_image] at hs'
    rcases hs' with ⟨s, hs, rfl⟩
    have ha_s : a'.1 ∈ s := Finset.mem_subtype.mp ha'
    refine ⟨s, hs, a'.1, ha_s, ?_⟩
    conv_lhs => rw [← hproj_restrict s hs]
    exact (Finset.image_erase Subtype.val_injective (restrict s) a').symm
  -- Step 3: Transport `lift` to `Fin #U` and apply the finite linear-order bound.
  let e : U ≃ Fin #U := U.equivFin
  have hkk := kruskalKatona_lowerShadow_ge_cascade hr (sized_mapFamilyEquiv e hlift_sized)
  rw [card_mapFamilyEquiv, hlift_card, shadow_mapFamilyEquiv, card_mapFamilyEquiv] at hkk
  exact hkk.trans hsh_le

/-- Useful $UV$-compression condition on a linear order: disjoint equal-sized nonempty sets
with `max U < max V`. -/
def IsUsefulUVCompression {α : Type*} [LinearOrder α] (U V : Finset α) : Prop :=
  Disjoint U V ∧ #U = #V ∧ ∃ (hU : U.Nonempty) (hV : V.Nonempty), U.max' hU < V.max' hV

/-- Characterization lemma for `IsUsefulUVCompression`. -/
theorem isUsefulUVCompression_iff {α : Type*} [LinearOrder α] {U V : Finset α} :
    IsUsefulUVCompression U V ↔
      Disjoint U V ∧ #U = #V ∧ ∃ (hU : U.Nonempty) (hV : V.Nonempty), U.max' hU < V.max' hV :=
  Iff.rfl

/-- Components of a useful $UV$-compression are disjoint. -/
theorem IsUsefulUVCompression.disjoint {α : Type*} [LinearOrder α] {U V : Finset α}
    (hUV : IsUsefulUVCompression U V) : Disjoint U V :=
  hUV.1

/-- Components of a useful $UV$-compression have equal cardinality. -/
theorem IsUsefulUVCompression.card_eq {α : Type*} [LinearOrder α] {U V : Finset α}
    (hUV : IsUsefulUVCompression U V) : #U = #V :=
  hUV.2.1

/-- The left component of a useful $UV$-compression is nonempty. -/
theorem IsUsefulUVCompression.left_nonempty {α : Type*} [LinearOrder α] {U V : Finset α}
    (hUV : IsUsefulUVCompression U V) : U.Nonempty :=
  hUV.2.2.choose

/-- The right component of a useful $UV$-compression is nonempty. -/
theorem IsUsefulUVCompression.right_nonempty {α : Type*} [LinearOrder α] {U V : Finset α}
    (hUV : IsUsefulUVCompression U V) : V.Nonempty :=
  hUV.2.2.choose_spec.choose

/-- The maximum of `U` lies strictly below the maximum of `V` for a useful $UV$-compression. -/
theorem IsUsefulUVCompression.max'_lt {α : Type*} [LinearOrder α] {U V : Finset α}
    (hUV : IsUsefulUVCompression U V) :
    U.max' hUV.left_nonempty < V.max' hUV.right_nonempty :=
  hUV.2.2.choose_spec.choose_spec

/-- **$UV$-compression shadow reduction**: if `(U, V)` is a useful compression and `𝒜` is already
compressed for all strictly smaller useful compressions, then `#(∂ (𝓒 U V 𝒜)) ≤ #(∂ 𝒜)`. -/
theorem uvCompression_shadow_card_le {α : Type*} [LinearOrder α]
    {U V : Finset α} (𝒜 : Finset (Finset α)) (hUV : IsUsefulUVCompression U V)
    (hmin : ∀ ⦃U₁ V₁ : Finset α⦄,
      IsUsefulUVCompression U₁ V₁ → #U₁ < #U → UV.IsCompressed U₁ V₁ 𝒜) :
    #(∂ (𝓒 U V 𝒜)) ≤ #(∂ 𝒜) := by
  obtain ⟨hdisj, hcard, hU, hV, hmax⟩ := hUV
  refine UV.card_shadow_compression_le U V fun x hx ↦ ⟨V.min' hV, V.min'_mem hV, ?_⟩
  obtain hU1 | hUgt := eq_or_lt_of_le (Nat.succ_le_iff.2 hU.card_pos)
  · have hUempty : U.erase x = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hx, ← hU1]
    have hVempty : V.erase (V.min' hV) = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (V.min'_mem hV), ← hcard, ← hU1]
    rw [hUempty, hVempty]
    exact UV.isCompressed_self _ _
  · refine hmin ⟨hdisj.mono (Finset.erase_subset ..) (Finset.erase_subset ..), ?_, ?_, ?_, ?_⟩
      (Finset.card_erase_lt_of_mem hx)
    · rw [Finset.card_erase_of_mem (V.min'_mem hV), Finset.card_erase_of_mem hx, hcard]
    · rwa [← Finset.card_pos, Finset.card_erase_of_mem hx, tsub_pos_iff_lt]
    · rwa [← Finset.card_pos, Finset.card_erase_of_mem (V.min'_mem hV), ← hcard, tsub_pos_iff_lt]
    · refine (Finset.max'_subset _ (Finset.erase_subset _ _)).trans_lt ?_
      refine hmax.trans_le (Finset.le_max' _ _ (Finset.mem_erase.2 ⟨?_, V.max'_mem hV⟩))
      exact (Finset.min'_lt_max'_of_card _ (by rwa [← hcard])).ne'

/-- Colexicographic binary-weight measure of a set family on a finite linear order `[Fintype α]`. -/
def colexMeasure {α : Type*} [Fintype α] [LinearOrder α] (𝒜 : Finset (Finset α)) : ℕ :=
  ∑ A ∈ 𝒜, ∑ a ∈ A, 2 ^ ((Fintype.orderIsoFinOfCardEq α rfl).symm a : ℕ)

/-- Empty-family evaluation of `colexMeasure`. -/
@[simp, grind =]
theorem colexMeasure_empty {α : Type*} [Fintype α] [LinearOrder α] :
    colexMeasure (∅ : Finset (Finset α)) = 0 := by
  simp [colexMeasure]

/-- Singleton-family evaluation of `colexMeasure`. -/
@[simp, grind =]
theorem colexMeasure_singleton {α : Type*} [Fintype α] [LinearOrder α] (A : Finset α) :
    colexMeasure ({A} : Finset (Finset α)) =
      ∑ a ∈ A, 2 ^ ((Fintype.orderIsoFinOfCardEq α rfl).symm a : ℕ) := by
  simp [colexMeasure]

/-- Decomposition of `colexMeasure` as the sum over singleton weights. -/
theorem colexMeasure_eq_sum_singleton {α : Type*} [Fintype α] [LinearOrder α]
    (𝒜 : Finset (Finset α)) :
    colexMeasure 𝒜 = ∑ A ∈ 𝒜, colexMeasure ({A} : Finset (Finset α)) := by
  simp [colexMeasure]

/-- Insertion law for `colexMeasure` when `A ∉ 𝒜`. -/
@[simp]
theorem colexMeasure_insert_of_notMem {α : Type*} [Fintype α] [LinearOrder α]
    {A : Finset α} {𝒜 : Finset (Finset α)} (hA : A ∉ 𝒜) :
    colexMeasure (insert A 𝒜) = colexMeasure ({A} : Finset (Finset α)) + colexMeasure 𝒜 := by
  simp [colexMeasure, Finset.sum_insert hA]

/-- Disjoint union additivity of `colexMeasure`. -/
theorem colexMeasure_union_of_disjoint {α : Type*} [Fintype α] [LinearOrder α]
    {𝒜 ℬ : Finset (Finset α)} (h : Disjoint 𝒜 ℬ) :
    colexMeasure (𝒜 ∪ ℬ) = colexMeasure 𝒜 + colexMeasure ℬ :=
  Finset.sum_union h

/-- Monotonicity of `colexMeasure` under family inclusion. -/
@[gcongr]
theorem colexMeasure_mono {α : Type*} [Fintype α] [LinearOrder α]
    {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    colexMeasure 𝒜 ≤ colexMeasure ℬ :=
  Finset.sum_le_sum_of_subset h

/-- **Strict decrease of colex measure under nontrivial $UV$-compression**:
if `max U < max V` and `𝓒 U V 𝒜 ≠ 𝒜`, then `colexMeasure (𝓒 U V 𝒜) < colexMeasure 𝒜`. -/
theorem uvCompression_colexMeasure_lt {α : Type*} [Fintype α] [LinearOrder α]
    {U V : Finset α} {hU : U.Nonempty} {hV : V.Nonempty} (hmax : U.max' hU < V.max' hV)
    {𝒜 : Finset (Finset α)} (hne : 𝓒 U V 𝒜 ≠ 𝒜) :
    colexMeasure (𝓒 U V 𝒜) < colexMeasure 𝒜 := by
  let e : α ≃o Fin (Fintype.card α) := (Fintype.orderIsoFinOfCardEq α rfl).symm
  let f : α → ℕ := fun a ↦ (e a : ℕ)
  have hf_strict : StrictMono f := fun _ _ hab ↦ Fin.val_strictMono (e.strictMono hab)
  have hne' : {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜}.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsplit : {A ∈ 𝒜 | UV.compress U V A ∈ 𝒜} ∪ {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜} = 𝒜 :=
      Finset.filter_union_filter_not_eq _ _
    apply hne
    rw [UV.compression, Finset.filter_image, hempty, Finset.image_empty, Finset.union_empty]
    rwa [hempty, Finset.union_empty] at hsplit
  have hsplit : {A ∈ 𝒜 | UV.compress U V A ∈ 𝒜} ∪ {A ∈ 𝒜 | UV.compress U V A ∉ 𝒜} = 𝒜 :=
    Finset.filter_union_filter_not_eq _ _
  rw [colexMeasure, colexMeasure, UV.compression, Finset.sum_union UV.compress_disjoint]
  conv_rhs => rw [← hsplit]
  rw [Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
    Finset.filter_image, Finset.sum_image UV.compress_injOn]
  refine Finset.sum_lt_sum_of_nonempty hne' fun A hA ↦ ?_
  have hcomp_ne : UV.compress U V A ≠ A := by
    intro heq
    have hmem := Finset.mem_filter.mp hA
    rw [heq] at hmem
    exact hmem.2 hmem.1
  change ∑ a ∈ UV.compress U V A, 2 ^ f a < ∑ a ∈ A, 2 ^ f a
  rw [← Finset.sum_image (s := UV.compress U V A) (f := fun k ↦ 2 ^ k) hf_strict.injective.injOn,
    ← Finset.sum_image (s := A) (f := fun k ↦ 2 ^ k) hf_strict.injective.injOn]
  rw [Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,
    Finset.Colex.toColex_image_lt_toColex_image hf_strict]
  exact Finset.UV.toColex_compress_lt_toColex hmax hcomp_ne

end KruskalKatonaGeneral

/-! ### 3. Lovász Real-Valued Shadow Theorem & Erdős–Ko–Rado Intersecting Antichain Corollary -/

section LovaszAndErdosKoRado

/-- **Lovász real-valued Kruskal–Katona shadow theorem**:
for `1 ≤ r`, `(r : ℝ) ≤ t`, arbitrary `[DecidableEq α]`, and any `r`-uniform family
`𝒜 : Finset (Finset α)` with `Ring.choose t r ≤ (#𝒜 : ℝ)`, we have
`Ring.choose t (r - 1) ≤ (#(∂ 𝒜) : ℝ)`. -/
theorem lovaszReal_kruskalKatona_shadowBound {α : Type*} [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (ht : (r : ℝ) ≤ t)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    (hcard : Ring.choose t r ≤ (#𝒜 : ℝ)) :
    Ring.choose t (r - 1) ≤ (#(∂ 𝒜) : ℝ) :=
  Finset.choose_pred_le_card_shadow hr ht h𝒜 hcard

/-- **Iterated Lovász real-valued shadow theorem**:
for `k ≤ r`, `(r : ℝ) ≤ t`, and `r`-uniform `𝒜` with `Ring.choose t r ≤ (#𝒜 : ℝ)`,
we have `Ring.choose t (r - k) ≤ (#(∂^[k] 𝒜) : ℝ)`. -/
theorem lovaszReal_kruskalKatona_iteratedShadowBound {α : Type*} [DecidableEq α]
    {r k : ℕ} (hkr : k ≤ r) {t : ℝ} (ht : (r : ℝ) ≤ t)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    (hcard : Ring.choose t r ≤ (#𝒜 : ℝ)) :
    Ring.choose t (r - k) ≤ (#(∂^[k] 𝒜) : ℝ) :=
  Finset.choose_sub_le_card_shadow_iterate hkr ht h𝒜 hcard

/-- **Rigidity / equality characterization for Lovász's shadow bound**:
for `1 ≤ r ≤ t` (`t : ℕ`) and `r`-uniform `𝒜` with `#𝒜 = t.choose r`, equality
`#(∂ 𝒜) = t.choose (r - 1)` holds if and only if `𝒜 = M.powersetCard r` for some `t`-set `M`. -/
theorem lovaszReal_kruskalKatona_equality_iff_powersetCard {α : Type*} [DecidableEq α]
    {r t : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t)
    {𝒜 : Finset (Finset α)} (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hcard : #𝒜 = t.choose r) :
    #(∂ 𝒜) = t.choose (r - 1) ↔ ∃ M : Finset α, #M = t ∧ 𝒜 = M.powersetCard r :=
  Finset.card_shadow_eq_choose_pred_iff_exists_eq_powersetCard hr hrt h𝒜 hcard

/-- **Erdős–Ko–Rado intersecting antichain theorem on arbitrary finite types**:
for any `[Fintype α] [DecidableEq α]`, `2 * r ≤ Fintype.card α`, and any `r`-uniform intersecting
family `𝒜 : Finset (Finset α)`, `#𝒜 ≤ (Fintype.card α - 1).choose (r - 1)`. -/
theorem erdosKoRado_intersectingAntichain {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} {𝒜 : Finset (Finset α)}
    (hInt : (𝒜 : Set (Finset α)).Intersecting)
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    (hr : 2 * r ≤ Fintype.card α) :
    #𝒜 ≤ (Fintype.card α - 1).choose (r - 1) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒜' : Finset (Finset (Fin (Fintype.card α))) := mapFamilyEquiv e 𝒜
  have h𝒜' : (𝒜' : Set (Finset (Fin (Fintype.card α)))).Sized r := sized_mapFamilyEquiv e h𝒜
  have hInt' : (𝒜' : Set (Finset (Fin (Fintype.card α)))).Intersecting := by
    intro s hs t ht
    rw [Finset.mem_coe] at hs ht
    dsimp only [𝒜', mapFamilyEquiv] at hs ht
    rw [Finset.mem_image] at hs ht
    rcases hs with ⟨s₀, hs₀, rfl⟩
    rcases ht with ⟨t₀, ht₀, rfl⟩
    obtain ⟨a, has, hat⟩ := hInt.exists_mem_finset hs₀ ht₀
    intro hdisj
    exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem e has)
      (Finset.mem_image_of_mem e hat)
  have hEKR := Finset.erdos_ko_rado hInt' h𝒜' (by omega : r ≤ Fintype.card α / 2)
  rwa [card_mapFamilyEquiv] at hEKR

/-- The canonical `r`-uniform star family centered at `x₀ : α`. -/
def starFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (r : ℕ) : Finset (Finset α) :=
  ((univ : Finset α).powersetCard r).filter (x₀ ∈ ·)

/-- Membership characterization for `starFamily`. -/
@[grind =]
theorem mem_starFamily_iff {α : Type*} [Fintype α] [DecidableEq α]
    {x₀ : α} {r : ℕ} {s : Finset α} :
    s ∈ starFamily x₀ r ↔ #s = r ∧ x₀ ∈ s := by
  simp [starFamily, Finset.mem_powersetCard]

/-- The `0`-uniform star family centered at any point is empty. -/
@[simp]
theorem starFamily_zero {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    starFamily x₀ 0 = ∅ := by
  ext s
  simp only [mem_starFamily_iff, Finset.card_eq_zero, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact Finset.notMem_empty x₀

/-- When `Fintype.card α < r`, the `r`-uniform star family is empty. -/
theorem starFamily_eq_empty_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) {r : ℕ} (hr : Fintype.card α < r) :
    starFamily x₀ r = ∅ := by
  ext s
  simp only [mem_starFamily_iff, Finset.notMem_empty, iff_false, not_and]
  intro hs _
  have hle := s.card_le_univ
  omega

/-- Every star family `starFamily x₀ r` is `r`-uniform (`Set.Sized r`). -/
theorem sized_starFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (r : ℕ) :
    ((starFamily x₀ r : Finset (Finset α)) : Set (Finset α)).Sized r :=
  fun _ hs ↦ (mem_starFamily_iff.mp hs).1

/-- Every star family `starFamily x₀ r` is intersecting (`Set.Intersecting`). -/
theorem intersecting_starFamily {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (r : ℕ) :
    ((starFamily x₀ r : Finset (Finset α)) : Set (Finset α)).Intersecting :=
  fun _ hs _ ht hdisj ↦
    Finset.disjoint_left.mp hdisj (mem_starFamily_iff.mp hs).2 (mem_starFamily_iff.mp ht).2

/-- Exact cardinality of the `r`-uniform star family `starFamily x₀ r` for `1 ≤ r`. -/
theorem card_starFamily {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) {r : ℕ} (hr : 1 ≤ r) :
    #(starFamily x₀ r) = (Fintype.card α - 1).choose (r - 1) := by
  have hbij : starFamily x₀ r =
      ((univ : Finset α).erase x₀ |>.powersetCard (r - 1)).image (insert x₀) := by
    ext s
    simp only [mem_starFamily_iff, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hcard, hx₀⟩
      refine ⟨s.erase x₀, ⟨?_, ?_⟩, Finset.insert_erase hx₀⟩
      · intro a ha
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem hx₀, hcard]
    · rintro ⟨t, ⟨htsub, htcard⟩, rfl⟩
      have hx₀t : x₀ ∉ t := fun h ↦ (Finset.mem_erase.mp (htsub h)).1 rfl
      refine ⟨?_, Finset.mem_insert_self x₀ t⟩
      rw [Finset.card_insert_of_notMem hx₀t, htcard]
      omega
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : x₀ ∉ t₁ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₁).1 h)).1 rfl
    have h2 : x₀ ∉ t₂ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht₂).1 h)).1 rfl
    have h3 := congrArg (fun s ↦ s.erase x₀) heq
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at h3

/-- **Erdős–Ko–Rado star-family attainment**: for `1 ≤ r`, `starFamily x₀ r`
is an `r`-uniform intersecting antichain of exact cardinality `(Fintype.card α - 1).choose (r - 1)`.
-/
theorem erdosKoRado_star_attainment {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) {r : ℕ} (hr : 1 ≤ r) :
    ((starFamily x₀ r : Finset (Finset α)) : Set (Finset α)).Sized r ∧
      ((starFamily x₀ r : Finset (Finset α)) : Set (Finset α)).Intersecting ∧
      #(starFamily x₀ r) = (Fintype.card α - 1).choose (r - 1) :=
  ⟨sized_starFamily x₀ r, intersecting_starFamily x₀ r, card_starFamily x₀ hr⟩

end LovaszAndErdosKoRado

/-! ### 4. Kleitman Downset Correlation & Intersecting Union Bounds -/

section KleitmanCorrelation

private lemma natCard_eq_card_of_coe {α : Type*} (S : Set α) (s : Finset α)
    (hs : (s : Set α) = S) : Nat.card S = #s := by
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **`LowerSet` lattice form of Kleitman's downset correlation inequality**:
for `𝒟₁ 𝒟₂ : LowerSet (Finset α)`,
`Nat.card 𝒟₁ * Nat.card 𝒟₂ ≤ 2 ^ Fintype.card α * Nat.card ↥(𝒟₁ ⊓ 𝒟₂)`. -/
theorem kleitman_lowerSet_correlation {α : Type*} [Fintype α]
    (𝒟₁ 𝒟₂ : LowerSet (Finset α)) :
    Nat.card 𝒟₁ * Nat.card 𝒟₂ ≤ 2 ^ Fintype.card α * Nat.card ↥(𝒟₁ ⊓ 𝒟₂) := by
  classical
  let s₁ : Finset (Finset α) := (𝒟₁ : Set (Finset α)).toFinset
  let s₂ : Finset (Finset α) := (𝒟₂ : Set (Finset α)).toFinset
  have hs₁ : (s₁ : Set (Finset α)) = (𝒟₁ : Set (Finset α)) := Set.coe_toFinset _
  have hs₂ : (s₂ : Set (Finset α)) = (𝒟₂ : Set (Finset α)) := Set.coe_toFinset _
  have hs₁₂ : ((s₁ ∩ s₂ : Finset (Finset α)) : Set (Finset α)) =
      ((𝒟₁ ⊓ 𝒟₂ : LowerSet _) : Set _) := by
    rw [Finset.coe_inter, hs₁, hs₂]
    rfl
  have h1 : IsLowerSet (s₁ : Set (Finset α)) := hs₁ ▸ 𝒟₁.lower'
  have h2 : IsLowerSet (s₂ : Set (Finset α)) := hs₂ ▸ 𝒟₂.lower'
  change Nat.card (𝒟₁ : Set (Finset α)) * Nat.card (𝒟₂ : Set (Finset α)) ≤
    2 ^ Fintype.card α * Nat.card ((𝒟₁ ⊓ 𝒟₂ : LowerSet _) : Set (Finset α))
  rw [natCard_eq_card_of_coe (𝒟₁ : Set (Finset α)) s₁ hs₁,
    natCard_eq_card_of_coe (𝒟₂ : Set (Finset α)) s₂ hs₂,
    natCard_eq_card_of_coe ((𝒟₁ ⊓ 𝒟₂ : LowerSet _) : Set (Finset α)) (s₁ ∩ s₂) hs₁₂]
  exact h1.le_card_inter_finset h2

private lemma isClosed_finset_inf {α ι : Type*} [Fintype α] [DecidableEq α]
    (P : Set (Finset α) → Prop) (hUniv : P Set.univ)
    (hInter : ∀ ⦃S T : Set (Finset α)⦄, P S → P T → P (S ∩ T))
    (I : Finset ι) (ℱ : ι → Finset (Finset α)) (hℱ : ∀ i ∈ I, P (ℱ i : Set (Finset α))) :
    P ((I.inf ℱ : Finset (Finset α)) : Set (Finset α)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.top_eq_univ, Finset.coe_univ]
    exact hUniv
  | @insert a s _ ih =>
    rw [Finset.inf_insert]
    change P ((ℱ a ∩ s.inf ℱ : Finset (Finset α)) : Set (Finset α))
    rw [Finset.coe_inter]
    exact hInter (hℱ a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hℱ i (Finset.mem_insert_of_mem hi)))

private lemma inf_univ_fin_succ {α : Type*} [SemilatticeInf α] [OrderTop α]
    {m : ℕ} (f : Fin (m + 1) → α) :
    Finset.univ.inf f = f 0 ⊓ Finset.univ.inf (fun i : Fin m ↦ f i.succ) := by
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert 0 (Finset.univ.image Fin.succ) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  rw [huniv, Finset.inf_insert, Finset.inf_image]
  rfl

private lemma kleitman_multi_correlation_aux {α : Type*} [Fintype α] [DecidableEq α]
    (P : Set (Finset α) → Prop) (hUniv : P Set.univ)
    (hInter : ∀ ⦃S T : Set (Finset α)⦄, P S → P T → P (S ∩ T))
    (hCorr : ∀ ⦃𝒜 ℬ : Finset (Finset α)⦄,
      P (𝒜 : Set (Finset α)) → P (ℬ : Set (Finset α)) →
      #𝒜 * #ℬ ≤ 2 ^ Fintype.card α * #(𝒜 ∩ ℬ)) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (ℱ : Fin m → Finset (Finset α)),
      (∀ i, P (ℱ i : Set (Finset α))) →
      ∏ i : Fin m, #(ℱ i) ≤ (2 ^ Fintype.card α) ^ (m - 1) * #(Finset.univ.inf ℱ)
  | 0, hm, _, _ => by omega
  | 1, _, ℱ, _ => by
    simp only [Nat.sub_self, pow_zero, one_mul, Fin.prod_univ_one]
    have hinf : (Finset.univ : Finset (Fin 1)).inf ℱ = ℱ 0 := by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext i; fin_cases i; simp
      rw [huniv, Finset.inf_singleton]
    rw [hinf]
  | m + 2, _, ℱ, hℱ => by
    let ℱ' : Fin (m + 1) → Finset (Finset α) := fun i ↦ ℱ i.succ
    have hℱ' : ∀ i, P (ℱ' i : Set (Finset α)) := fun i ↦ hℱ i.succ
    have ih := kleitman_multi_correlation_aux P hUniv hInter hCorr (m := m + 1) (by omega) ℱ' hℱ'
    have hinf_closed : P ((Finset.univ.inf ℱ' : Finset (Finset α)) : Set (Finset α)) :=
      isClosed_finset_inf P hUniv hInter Finset.univ ℱ' (fun i _ ↦ hℱ' i)
    have hpair := hCorr (hℱ 0) hinf_closed
    have hinf_eq : Finset.univ.inf ℱ = ℱ 0 ∩ Finset.univ.inf ℱ' := inf_univ_fin_succ ℱ
    rw [Fin.prod_univ_succ, hinf_eq]
    calc #(ℱ 0) * ∏ i : Fin (m + 1), #(ℱ' i)
        ≤ #(ℱ 0) * ((2 ^ Fintype.card α) ^ m * #(Finset.univ.inf ℱ')) :=
          Nat.mul_le_mul_left _ ih
      _ = (2 ^ Fintype.card α) ^ m * (#(ℱ 0) * #(Finset.univ.inf ℱ')) := by ring
      _ ≤ (2 ^ Fintype.card α) ^ m * (2 ^ Fintype.card α * #(ℱ 0 ∩ Finset.univ.inf ℱ')) :=
          Nat.mul_le_mul_left _ hpair
      _ = (2 ^ Fintype.card α) ^ (m + 1) * #(ℱ 0 ∩ Finset.univ.inf ℱ') := by ring

/-- **Multi-family iterated Kleitman downset correlation**:
for `m ≥ 1` monotone decreasing families `𝒟 : Fin m → Finset (Finset α)`,
`∏ i, #(𝒟 i) ≤ (2 ^ Fintype.card α) ^ (m - 1) * #(Finset.univ.inf 𝒟)`. -/
theorem kleitman_multiDownset_correlation {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (𝒟 : Fin m → Finset (Finset α))
    (h𝒟 : ∀ i, IsLowerSet (𝒟 i : Set (Finset α))) :
    ∏ i : Fin m, #(𝒟 i) ≤ (2 ^ Fintype.card α) ^ (m - 1) * #(Finset.univ.inf 𝒟) :=
  kleitman_multi_correlation_aux IsLowerSet isLowerSet_univ (fun _ _ hS hT ↦ hS.inter hT)
    (fun _ _ hA hB ↦ hA.le_card_inter_finset hB) hm 𝒟 h𝒟

/-- **Multi-family iterated Kleitman upset correlation**:
for `m ≥ 1` monotone increasing families `𝒰 : Fin m → Finset (Finset α)`,
`∏ i, #(𝒰 i) ≤ (2 ^ Fintype.card α) ^ (m - 1) * #(Finset.univ.inf 𝒰)`. -/
theorem kleitman_multiUpset_correlation {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 1 ≤ m) (𝒰 : Fin m → Finset (Finset α))
    (h𝒰 : ∀ i, IsUpperSet (𝒰 i : Set (Finset α))) :
    ∏ i : Fin m, #(𝒰 i) ≤ (2 ^ Fintype.card α) ^ (m - 1) * #(Finset.univ.inf 𝒰) :=
  kleitman_multi_correlation_aux IsUpperSet isUpperSet_univ (fun _ _ hS hT ↦ hS.inter hT)
    (fun _ _ hA hB ↦ hA.le_card_inter_finset hB) hm 𝒰 h𝒰

/-- **Kleitman's bound for the union of `k` intersecting families**:
if `ℱ : Fin k → Finset (Finset α)` are `k` intersecting families on a finite ground set `α`,
then `#(Finset.univ.biUnion ℱ) ≤ 2 ^ Fintype.card α - 2 ^ (Fintype.card α - k)`. -/
theorem kleitman_union_intersecting_bound {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (ℱ : Fin k → Finset (Finset α))
    (hℱ : ∀ i, (ℱ i : Set (Finset α)).Intersecting) :
    #(Finset.univ.biUnion ℱ) ≤ 2 ^ Fintype.card α - 2 ^ (Fintype.card α - k) := by
  by_cases hα : Nonempty α
  · have hkl := Finset.card_biUnion_le_of_intersecting Finset.univ ℱ (fun i _ ↦ hℱ i)
    simpa [Fintype.card_fin] using hkl
  · have hzero : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hα)
    have hemp : Finset.univ.biUnion ℱ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [Finset.mem_biUnion] at hs
      rcases hs with ⟨i, _, hsi⟩
      have hs_bot : s = ⊥ := by
        rw [Finset.bot_eq_empty, Finset.eq_empty_iff_forall_notMem]
        intro a _
        exact (not_nonempty_iff.mp hα).elim a
      exact (hℱ i).bot_notMem (by rwa [← hs_bot])
    rw [hemp, hzero]
    simp

end KleitmanCorrelation

/-! ### 5. Concrete Non-Vacuity, Strict Optimality, and Hypothesis-Necessity Examples -/

section Examples

-- Strict Kruskal–Katona optimality on `Fin 4` (`r = 2`, `m = 3`): the colex initial segment has
-- shadow size `3`, whereas the `3`-star `{{0, 1}, {0, 2}, {0, 3}}` has shadow size `4`.
example :
    ∃ 𝒞 𝒜 : Finset (Finset (Fin 4)),
      Finset.Colex.IsInitSeg 𝒞 2 ∧
      (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
      #𝒞 = 3 ∧ #𝒜 = 3 ∧
      #(∂ 𝒞) = 3 ∧ #(∂ 𝒜) = 4 := by
  let 𝒞 : Finset (Finset (Fin 4)) := Finset.colexInitSegCard 4 2 3
  let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  refine ⟨𝒞, 𝒜, Finset.isInitSeg_colexInitSegCard 4 2 3, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [𝒜, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  · exact Finset.card_colexInitSegCard (by decide : 3 ≤ Nat.choose 4 2)
  · decide
  · rw [Finset.card_shadow_colexInitSegCard (by omega) (by decide : 3 ≤ Nat.choose 4 2)]
    have h3 : (3 : ℕ) = Nat.choose 3 2 := by decide
    rw [h3, Nat.kruskalKatonaLowerShadow_choose (by omega) (by omega)]
    decide
  · decide

-- Erdős–Ko–Rado attainment on `Fin 4` (`r = 2`) and necessity of `2 * r ≤ Fintype.card α`
-- on `Fin 3` (`r = 2`).
example :
    (∃ 𝒜 : Finset (Finset (Fin 4)),
        (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
        (𝒜 : Set (Finset (Fin 4))).Intersecting ∧
        #𝒜 = (4 - 1).choose (2 - 1)) ∧
    (∃ ℬ : Finset (Finset (Fin 3)),
        (ℬ : Set (Finset (Fin 3))).Sized 2 ∧
        (ℬ : Set (Finset (Fin 3))).Intersecting ∧
        (3 - 1).choose (2 - 1) < #ℬ) := by
  constructor
  · obtain ⟨hs, hi, hc⟩ := erdosKoRado_star_attainment (0 : Fin 4) (r := 2) (by omega)
    exact ⟨starFamily (0 : Fin 4) 2, hs, hi, by simpa using hc⟩
  · refine ⟨(univ : Finset (Fin 3)).powersetCard 2, ?_, ?_, ?_⟩
    · intro s hs
      exact (Finset.mem_powersetCard.mp hs).2
    · intro s hs t ht hdisj
      have hsc : #s = 2 := (Finset.mem_powersetCard.mp hs).2
      have htc : #t = 2 := (Finset.mem_powersetCard.mp ht).2
      have hu : #(s ∪ t) = 4 := by rw [Finset.card_union_of_disjoint hdisj, hsc, htc]
      have hle : #(s ∪ t) ≤ 3 := by
        calc #(s ∪ t) ≤ #(univ : Finset (Fin 3)) := Finset.card_le_card (Finset.subset_univ _)
          _ = 3 := by simp
      omega
    · decide

-- Kleitman correlation tightness (`4 * 4 = 8 * 2`), necessity of monotonicity (`16 > 0`),
-- and union-bound attainment (`6 = 2^3 - 2^(3 - 2)`) on `Fin 3`.
example :
    (∃ 𝒟₁ 𝒟₂ : Finset (Finset (Fin 3)),
        IsLowerSet (𝒟₁ : Set (Finset (Fin 3))) ∧
        IsLowerSet (𝒟₂ : Set (Finset (Fin 3))) ∧
        #𝒟₁ * #𝒟₂ = 2 ^ 3 * #(𝒟₁ ∩ 𝒟₂) ∧ 0 < #(𝒟₁ ∩ 𝒟₂)) ∧
    (∃ 𝒟 𝒰 : Finset (Finset (Fin 3)),
        IsLowerSet (𝒟 : Set (Finset (Fin 3))) ∧
        IsUpperSet (𝒰 : Set (Finset (Fin 3))) ∧
        2 ^ 3 * #(𝒟 ∩ 𝒰) < #𝒟 * #𝒰) ∧
    (∃ ℱ : Fin 2 → Finset (Finset (Fin 3)),
        (∀ i, (ℱ i : Set (Finset (Fin 3))).Intersecting) ∧
        #(Finset.univ.biUnion ℱ) = 2 ^ 3 - 2 ^ (3 - 2)) := by
  let 𝒟₀ : Finset (Finset (Fin 3)) := Finset.univ.filter ((0 : Fin 3) ∉ ·)
  let 𝒟₁ : Finset (Finset (Fin 3)) := Finset.univ.filter ((1 : Fin 3) ∉ ·)
  let 𝒰₀ : Finset (Finset (Fin 3)) := Finset.univ.filter ((0 : Fin 3) ∈ ·)
  let 𝒰₁ : Finset (Finset (Fin 3)) := Finset.univ.filter ((1 : Fin 3) ∈ ·)
  have h𝒟₀ : IsLowerSet (𝒟₀ : Set (Finset (Fin 3))) := by
    intro s t hts hs
    simp only [𝒟₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact fun h ↦ hs (hts h)
  have h𝒟₁ : IsLowerSet (𝒟₁ : Set (Finset (Fin 3))) := by
    intro s t hts hs
    simp only [𝒟₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact fun h ↦ hs (hts h)
  have h𝒰₀ : IsUpperSet (𝒰₀ : Set (Finset (Fin 3))) := by
    intro s t hst hs
    simp only [𝒰₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hst hs
  refine ⟨⟨𝒟₀, 𝒟₁, h𝒟₀, h𝒟₁, by decide, by decide⟩,
    ⟨𝒟₀, 𝒰₀, h𝒟₀, h𝒰₀, by decide⟩, ?_⟩
  let ℱ : Fin 2 → Finset (Finset (Fin 3)) := fun i ↦ if i = 0 then 𝒰₀ else 𝒰₁
  refine ⟨ℱ, ?_, ?_⟩
  · intro i
    fin_cases i
    · intro s hs t ht hdisj
      have hs' : (0 : Fin 3) ∈ s := (Finset.mem_filter.mp hs).2
      have ht' : (0 : Fin 3) ∈ t := (Finset.mem_filter.mp ht).2
      exact Finset.disjoint_left.mp hdisj hs' ht'
    · intro s hs t ht hdisj
      have hs' : (1 : Fin 3) ∈ s := (Finset.mem_filter.mp hs).2
      have ht' : (1 : Fin 3) ∈ t := (Finset.mem_filter.mp ht).2
      exact Finset.disjoint_left.mp hdisj hs' ht'
  · have hbi : Finset.univ.biUnion ℱ = 𝒰₀ ∪ 𝒰₁ := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    rw [hbi]
    decide

-- Marica–Schönheim strict inequality (`3 < 4`) and equality (`4 = 4`) on `Fin 3`.
example :
    (∃ ℱ : Finset (Finset (Fin 3)), #ℱ = 3 ∧ #(ℱ \\ ℱ) = 4) ∧
    (∃ 𝒢 : Finset (Finset (Fin 3)), #𝒢 = 4 ∧ #(𝒢 \\ 𝒢) = 4) := by
  refine ⟨⟨{{0, 1}, {1, 2}, {0, 2}}, by decide, by decide⟩,
    ⟨{∅, {0}, {1}, {0, 1}}, by decide, by decide⟩⟩

-- Non-vacuity example for `IsUsefulUVCompression`, `uvCompression_shadow_card_le`,
-- and `uvCompression_colexMeasure_lt` on `Fin 3`.
example :
    ∃ (U V : Finset (Fin 3)) (𝒜 : Finset (Finset (Fin 3))),
      IsUsefulUVCompression U V ∧
      (∀ ⦃U₁ V₁ : Finset (Fin 3)⦄,
        IsUsefulUVCompression U₁ V₁ → #U₁ < #U → UV.IsCompressed U₁ V₁ 𝒜) ∧
      #(∂ (𝓒 U V 𝒜)) ≤ #(∂ 𝒜) ∧
      colexMeasure (𝓒 U V 𝒜) < colexMeasure 𝒜 := by
  let U : Finset (Fin 3) := {0}
  let V : Finset (Fin 3) := {1}
  let 𝒜 : Finset (Finset (Fin 3)) := {{1, 2}}
  have hUV : IsUsefulUVCompression U V := ⟨by decide, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide⟩
  have hmin : ∀ ⦃U₁ V₁ : Finset (Fin 3)⦄,
      IsUsefulUVCompression U₁ V₁ → #U₁ < #U → UV.IsCompressed U₁ V₁ 𝒜 := by
    intro U₁ V₁ h₁ hlt
    have hpos : 0 < #U₁ := Finset.card_pos.mpr h₁.left_nonempty
    have hU1 : #U = 1 := by decide
    exact absurd (hU1 ▸ hlt) (by omega)
  refine ⟨U, V, 𝒜, hUV, hmin, uvCompression_shadow_card_le 𝒜 hUV hmin,
    uvCompression_colexMeasure_lt (hU := ⟨0, by decide⟩) (hV := ⟨1, by decide⟩) (by decide) ?_⟩
  decide

end Examples

end PaperLib.Order.Antichain.KruskalKatonaKleitman
