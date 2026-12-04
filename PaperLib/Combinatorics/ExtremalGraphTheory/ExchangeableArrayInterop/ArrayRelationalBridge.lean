/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.ArrayLaw
public import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Relational.Basic

import all TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Coordinates
import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Relational.Dissociated
import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Sampling
import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Unbiased
import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Basic
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interoperability Between Exchangeable Graph, Array, and Relational Laws

This module provides direct interoperability bridges between three canonical representations of
exchangeable random graphs:
1. jointly exchangeable probability measures on symmetric, zero-diagonal Boolean arrays;
2. exchangeable graph laws (both finite-marginal and infinite); and
3. exchangeable relational laws over the graph language supported on simple graphs.

It further establishes finite-window cardinality and permutation equivariance APIs for edge
coordinates, a complement involution on exchangeable graph laws preserving dissociation, edge
density invariance across infinite graph, coordinate, and array laws, and the cherry
Cauchy--Schwarz inequality and Goodman's exact triangle identity for arbitrary exchangeable graph
laws.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.ExchangeableArrayInterop.graphLawArrayLawRelationalCompEquiv`:
  composite equivalence between jointly exchangeable symmetric zero-diagonal Boolean array laws
  and infinite exchangeable relational laws supported on simple graphs.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.finiteRelationalArrayLawCompEquiv`:
  composite equivalence between finite-marginal exchangeable relational laws supported on simple
  graphs and jointly exchangeable symmetric zero-diagonal Boolean array laws.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.complementGraphLaw` and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.complementInfiniteGraphLaw`: edge-complement
  involutions on exchangeable graph laws.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.cherryGraph`: the two-edge path graph on
  `Fin 3` with center `0`.

## Main results

* `PaperLib.Combinatorics.ExchangeableArrayInterop.graphLawArrayLaw_relational_compEquiv`:
  defining composition identity for the infinite array-to-relational equivalence.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.edgeWindow_card_windowBound_simp`:
  cardinality of the edge window at its own window bound equals `n.choose 2`.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.complementGraphLaw_involution`: edge
  complementation is an involution on exchangeable graph laws, commuting with the infinite
  equivalence and preserving dissociation.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.exchangeableLaw_edgeDensity_invariant` and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.exchangeableGraphLaw_perm_invariant`:
  invariance of edge probability across all distinct pairs, edge coordinates, and adjacency array
  entries, and permutation invariance of finite marginals.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.exchangeableLaw_triangleCauchySchwarz` and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.exchangeableLaw_goodman_quarter`: Goodman's
  quadratic and `1 / 4` lower bounds on monochromatic triangle density for every exchangeable
  graph law.

## References

* D. J. Aldous, *Representations for partially exchangeable arrays of random variables*, Journal
  of Multivariate Analysis, 1981, doi:10.1016/0047-259x(81)90099-3.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society, 2012,
  doi:10.1090/coll/060.
* N. Alon, J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2000,
  doi:10.1002/0471722154.
-/

public section

noncomputable section

namespace PaperLib.Combinatorics.ExchangeableArrayInterop

open MeasureTheory TauCeti.DenseGraphLimits TauCeti.RelationalConfiguration TauCeti.Probability
open _root_.FirstOrder (Language)
open Set (extremePoints)
open scoped ENNReal

/-! ### 1. Composite array--relational equivalences and extremality transport -/

/-- Composite equivalence identifying jointly exchangeable probability measures on symmetric,
zero-diagonal Boolean arrays with infinite exchangeable relational laws supported on simple
graphs. -/
def graphLawArrayLawRelationalCompEquiv :
    {ρ : Measure (ℕ × ℕ → Bool) //
      ρ ∈ jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false} ≃
    {μ : InfiniteExchangeableRelationalLaw Language.graph //
      ∀ᵐ c ∂μ.law, IsSimpleGraph c} :=
  graphLawArrayLawEquiv.symm.trans InfiniteExchangeableGraphLaw.relationalLawEquiv

/-- Defining composition identity identifying `graphLawArrayLawRelationalCompEquiv` with the
composition of `graphLawArrayLawEquiv.symm` and
`InfiniteExchangeableGraphLaw.relationalLawEquiv`. -/
theorem graphLawArrayLaw_relational_compEquiv :
    graphLawArrayLawRelationalCompEquiv =
      graphLawArrayLawEquiv.symm.trans InfiniteExchangeableGraphLaw.relationalLawEquiv := by
  rfl

/-- The underlying measure of `graphLawArrayLawRelationalCompEquiv` is the pushforward of
`graphLawOfArray` along `SimpleGraph.toRelationalConfiguration`. -/
@[simp]
theorem graphLawArrayLawRelationalCompEquiv_apply_law
    (ρ : {ρ : Measure (ℕ × ℕ → Bool) //
      ρ ∈ jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false}) :
    (graphLawArrayLawRelationalCompEquiv ρ).1.law =
      (graphLawOfArray ρ.1).map SimpleGraph.toRelationalConfiguration := by
  change (InfiniteExchangeableGraphLaw.relationalLawEquiv (graphLawArrayLawEquiv.symm ρ)).1.law = _
  rw [InfiniteExchangeableGraphLaw.coe_relationalLawEquiv,
    InfiniteExchangeableGraphLaw.toRelationalLaw_law, graphLawArrayLawEquiv_symm_apply,
    infiniteGraphLawOfArray_law]

/-- The inverse of `graphLawArrayLawRelationalCompEquiv` recovers the adjacency array law
from the pullback along `SimpleGraph.toRelationalConfiguration`. -/
@[simp]
theorem graphLawArrayLawRelationalCompEquiv_symm_apply_coe
    (μ : {μ : InfiniteExchangeableRelationalLaw Language.graph //
      ∀ᵐ c ∂μ.law, IsSimpleGraph c}) :
    (graphLawArrayLawRelationalCompEquiv.symm μ : Measure (ℕ × ℕ → Bool)) =
      arrayLaw (μ.1.law.comap SimpleGraph.toRelationalConfiguration) := by
  change (graphLawArrayLawEquiv (InfiniteExchangeableGraphLaw.relationalLawEquiv.symm μ) :
    Measure (ℕ × ℕ → Bool)) = _
  rw [graphLawArrayLawEquiv_apply_coe, InfiniteExchangeableGraphLaw.relationalLawEquiv_symm_law]

/-- Composite equivalence identifying finite-marginal exchangeable relational laws supported on
simple graphs with jointly exchangeable symmetric zero-diagonal Boolean array laws. -/
def finiteRelationalArrayLawCompEquiv :
    {μ : ExchangeableRelationalLaw Language.graph //
      ∀ n, ∀ᵐ c ∂μ.law n, IsSimpleGraph c} ≃
    {ρ : Measure (ℕ × ℕ → Bool) //
      ρ ∈ jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false} :=
  ExchangeableGraphLaw.relationalLawEquiv.symm.trans
    (exchangeableGraphLawEquivInfinite.trans graphLawArrayLawEquiv)

/-- Forward evaluation of `finiteRelationalArrayLawCompEquiv` on the underlying array
measure. -/
@[simp]
theorem finiteRelationalArrayLawCompEquiv_apply_coe
    (μ : {μ : ExchangeableRelationalLaw Language.graph //
      ∀ n, ∀ᵐ c ∂μ.law n, IsSimpleGraph c}) :
    (finiteRelationalArrayLawCompEquiv μ : Measure (ℕ × ℕ → Bool)) =
      arrayLaw (exchangeableGraphLawEquivInfinite
        (ExchangeableGraphLaw.relationalLawEquiv.symm μ)).law := by
  change (graphLawArrayLawEquiv (exchangeableGraphLawEquivInfinite
    (ExchangeableGraphLaw.relationalLawEquiv.symm μ)) : Measure (ℕ × ℕ → Bool)) = _
  exact graphLawArrayLawEquiv_apply_coe _

/-- Inverse evaluation of `finiteRelationalArrayLawCompEquiv` on the `n`-th finite marginal
law. -/
@[simp]
theorem finiteRelationalArrayLawCompEquiv_symm_apply_law
    (ρ : {ρ : Measure (ℕ × ℕ → Bool) //
      ρ ∈ jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false})
    (n : ℕ) :
    (finiteRelationalArrayLawCompEquiv.symm ρ).1.law n =
      ((graphLawOfArray ρ.1).map (·.restrictFin n)).map
        SimpleGraph.toRelationalConfiguration := by
  change (ExchangeableGraphLaw.relationalLawEquiv
    (exchangeableGraphLawEquivInfinite.symm (graphLawArrayLawEquiv.symm ρ))).1.law n = _
  rw [ExchangeableGraphLaw.coe_relationalLawEquiv, ExchangeableGraphLaw.toRelationalLaw_law,
    exchangeableGraphLawEquivInfinite_symm_law, graphLawArrayLawEquiv_symm_apply,
    infiniteGraphLawOfArray_law]

/-- Commuting triangle between `finiteRelationalArrayLawCompEquiv`,
`graphLawArrayLawRelationalCompEquiv`, and `exchangeableRelationalLawEquivInfinite`. -/
theorem graphLawArrayLawRelationalCompEquiv_finiteRelational
    (μ : {μ : ExchangeableRelationalLaw Language.graph //
      ∀ n, ∀ᵐ c ∂μ.law n, IsSimpleGraph c}) :
    (graphLawArrayLawRelationalCompEquiv (finiteRelationalArrayLawCompEquiv μ)).1 =
      exchangeableRelationalLawEquivInfinite Language.graph μ.1 := by
  change (InfiniteExchangeableGraphLaw.relationalLawEquiv
    (graphLawArrayLawEquiv.symm (graphLawArrayLawEquiv (exchangeableGraphLawEquivInfinite
      (ExchangeableGraphLaw.relationalLawEquiv.symm μ))))).1 = _
  rw [Equiv.symm_apply_apply, InfiniteExchangeableGraphLaw.coe_relationalLawEquiv,
    ← ExchangeableGraphLaw.exchangeableRelationalLawEquivInfinite_toRelationalLaw]
  have hrel : (ExchangeableGraphLaw.relationalLawEquiv.symm μ).toRelationalLaw = μ.1 := by
    rw [← ExchangeableGraphLaw.coe_relationalLawEquiv, Equiv.apply_symm_apply]
  rw [hrel]

/-- Commuting square relating `exchangeableGraphLawEquivInfinite`, `graphLawArrayLawEquiv`,
`graphLawArrayLawRelationalCompEquiv`, and `exchangeableRelationalLawEquivInfinite`. -/
theorem graphLawArrayLawRelationalCompEquiv_apply_graphLaw (L : ExchangeableGraphLaw) :
    (graphLawArrayLawRelationalCompEquiv
      (graphLawArrayLawEquiv (exchangeableGraphLawEquivInfinite L))).1 =
      exchangeableRelationalLawEquivInfinite Language.graph L.toRelationalLaw := by
  change (InfiniteExchangeableGraphLaw.relationalLawEquiv
    (graphLawArrayLawEquiv.symm (graphLawArrayLawEquiv
      (exchangeableGraphLawEquivInfinite L)))).1 = _
  rw [Equiv.symm_apply_apply, InfiniteExchangeableGraphLaw.coe_relationalLawEquiv,
    ExchangeableGraphLaw.exchangeableRelationalLawEquivInfinite_toRelationalLaw]

/-- Dissociation of the finite-marginal relational law associated to an array law `ρ` is
equivalent to extremality of `ρ` among jointly exchangeable symmetric zero-diagonal arrays. -/
theorem isDissociated_relational_iff_arrayLaw_extreme
    (ρ : {ρ : Measure (ℕ × ℕ → Bool) //
      ρ ∈ jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false}) :
    ((exchangeableRelationalLawEquivInfinite Language.graph).symm
      (graphLawArrayLawRelationalCompEquiv ρ).1).IsDissociated ↔
    ρ.1 ∈ extremePoints ℝ≥0∞
      (jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false) := by
  let L : InfiniteExchangeableGraphLaw := graphLawArrayLawEquiv.symm ρ
  have h1 : (graphLawArrayLawRelationalCompEquiv ρ).1 =
      exchangeableRelationalLawEquivInfinite Language.graph
        (exchangeableGraphLawEquivInfinite.symm L).toRelationalLaw := by
    change (InfiniteExchangeableGraphLaw.relationalLawEquiv L).1 = _
    rw [InfiniteExchangeableGraphLaw.coe_relationalLawEquiv,
      ExchangeableGraphLaw.exchangeableRelationalLawEquivInfinite_toRelationalLaw,
      Equiv.apply_symm_apply]
  rw [h1, Equiv.symm_apply_apply, ExchangeableGraphLaw.isDissociated_toRelationalLaw_iff,
    isDissociated_iff_arrayLaw_mem_extremePoints]
  have hL : arrayLaw L.law = ρ.1 := by
    rw [show L = infiniteGraphLawOfArray ρ from graphLawArrayLawEquiv_symm_apply ρ,
      arrayLaw_infiniteGraphLawOfArray]
  rw [hL]

/-- Dissociation of a finite-marginal exchangeable relational law supported on simple graphs
is equivalent to extremality of its associated symmetric zero-diagonal Boolean array law. -/
theorem isDissociated_finiteRelational_iff_arrayLaw_extreme
    (μ : {μ : ExchangeableRelationalLaw Language.graph //
      ∀ n, ∀ᵐ c ∂μ.law n, IsSimpleGraph c}) :
    μ.1.IsDissociated ↔
    (finiteRelationalArrayLawCompEquiv μ : Measure (ℕ × ℕ → Bool)) ∈
      extremePoints ℝ≥0∞
        (jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false) := by
  have h := isDissociated_relational_iff_arrayLaw_extreme (finiteRelationalArrayLawCompEquiv μ)
  rw [graphLawArrayLawRelationalCompEquiv_finiteRelational, Equiv.symm_apply_apply] at h
  exact h

/-! ### 2. Edge windows, window bounds, and coordinate equivariance -/

/-- The `0`-vertex edge window is empty. -/
theorem edgeWindow_zero : edgeWindow 0 = ∅ := by
  ext e
  simp only [mem_edgeWindow, Finset.notMem_empty, iff_false, not_forall, not_lt]
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x y => exact ⟨x, Sym2.mem_mk_left x y, Nat.zero_le x⟩

/-- The `1`-vertex edge window is empty because simple graphs have no loops. -/
theorem edgeWindow_one : edgeWindow 1 = ∅ := by
  ext e
  simp only [mem_edgeWindow, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x y =>
    have hx : x = 0 := Nat.lt_one_iff.mp (h x (Sym2.mem_mk_left x y))
    have hy : y = 0 := Nat.lt_one_iff.mp (h y (Sym2.mem_mk_right x y))
    exact hs (by simp [hx, hy])

/-- Edge windows are monotone in the vertex bound. -/
theorem edgeWindow_mono {m n : ℕ} (h : m ≤ n) : edgeWindow m ⊆ edgeWindow n := by
  intro e he
  exact mem_edgeWindow.2 fun a ha => lt_of_lt_of_le (mem_edgeWindow.1 he a ha) h

/-- The edge window on `n` vertices contains exactly `n.choose 2` unordered non-diagonal pairs. -/
theorem edgeWindow_card (n : ℕ) : (edgeWindow n).card = n.choose 2 := by
  induction n with
  | zero => simp [edgeWindow_zero]
  | succ n ih =>
    let newEdges : Finset EdgeIndex :=
      (Finset.range n).attach.image fun i =>
        ⟨s(i.1, n), by
          rw [Sym2.mk_isDiag_iff]
          exact Nat.ne_of_lt (Finset.mem_range.1 i.2)⟩
    have hdisj : Disjoint (edgeWindow n) newEdges := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.1 he2 with ⟨⟨i, hi⟩, _, rfl⟩
      exact lt_irrefl n (mem_edgeWindow.1 he1 n (Sym2.mem_mk_right i n))
    have hunion : edgeWindow (n + 1) = edgeWindow n ∪ newEdges := by
      ext e
      simp only [Finset.mem_union]
      constructor
      · intro he
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with
        | _ x y =>
          have hx : x < n + 1 := mem_edgeWindow.1 he x (Sym2.mem_mk_left x y)
          have hy : y < n + 1 := mem_edgeWindow.1 he y (Sym2.mem_mk_right x y)
          have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hs
          by_cases hxn : x < n
          · by_cases hyn : y < n
            · left
              exact mem_edgeWindow.2 fun a ha => by
                rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
            · right
              have hyeq : y = n := by omega
              refine Finset.mem_image.2 ⟨⟨x, Finset.mem_range.2 hxn⟩, Finset.mem_attach _ _, ?_⟩
              ext
              simp [hyeq]
          · right
            have hxeq : x = n := by omega
            have hyn : y < n := by omega
            refine Finset.mem_image.2 ⟨⟨y, Finset.mem_range.2 hyn⟩, Finset.mem_attach _ _, ?_⟩
            ext
            simp [hxeq, Sym2.eq_swap]
      · rintro (he | he)
        · exact edgeWindow_mono (Nat.le_succ n) he
        · rcases Finset.mem_image.1 he with ⟨⟨i, hi⟩, _, rfl⟩
          refine mem_edgeWindow.2 fun a ha => ?_
          rcases Sym2.mem_iff.1 ha with rfl | rfl
          · exact Nat.lt_succ_of_lt (Finset.mem_range.1 hi)
          · exact Nat.lt_succ_self _
    have hcard_new : newEdges.card = n := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 : s(a.1, n) = s(b.1, n) := congrArg Subtype.val hab
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
        · exact Subtype.ext h
        · exact absurd h (Nat.ne_of_lt (Finset.mem_range.1 a.2))
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hcard_new, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- The window bound of the empty set of edge coordinates is `0`. -/
theorem windowBound_empty : windowBound ∅ = 0 := by
  unfold windowBound
  simp

/-- The window bound is monotone under inclusion of edge coordinate sets. -/
theorem windowBound_mono {I J : Finset EdgeIndex} (h : I ⊆ J) :
    windowBound I ≤ windowBound J := by
  unfold windowBound
  exact Finset.sup_mono h

/-- The window bound of `edgeWindow n` is at most `n`. -/
theorem windowBound_edgeWindow_le (n : ℕ) : windowBound (edgeWindow n) ≤ n := by
  unfold windowBound
  refine Finset.sup_le fun e he => ?_
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ x y =>
    have hx : x < n := mem_edgeWindow.1 he x (Sym2.mem_mk_left x y)
    have hy : y < n := mem_edgeWindow.1 he y (Sym2.mem_mk_right x y)
    change max x y + 1 ≤ n
    omega

/-- For `2 ≤ n`, the window bound of `edgeWindow n` equals `n`. -/
theorem windowBound_edgeWindow_eq {n : ℕ} (hn : 2 ≤ n) : windowBound (edgeWindow n) = n := by
  refine le_antisymm (windowBound_edgeWindow_le n) ?_
  let e : EdgeIndex := ⟨s(n - 2, n - 1), by
    rw [Sym2.mk_isDiag_iff]
    omega⟩
  have he : e ∈ edgeWindow n := by
    refine mem_edgeWindow.2 fun a ha => ?_
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> omega
  have hle : e.1.sup + 1 ≤ windowBound (edgeWindow n) := by
    unfold windowBound
    exact Finset.le_sup (f := fun e : EdgeIndex => e.1.sup + 1) he
  have hval : e.1.sup + 1 = n := by
    change max (n - 2) (n - 1) + 1 = n
    omega
  omega

/-- Taking `edgeWindow` at the window bound of `edgeWindow n` is idempotent for all `n`. -/
theorem edgeWindow_windowBound_edgeWindow (n : ℕ) :
    edgeWindow (windowBound (edgeWindow n)) = edgeWindow n :=
  Finset.Subset.antisymm
    (edgeWindow_mono (windowBound_edgeWindow_le n))
    (subset_edgeWindow_windowBound (edgeWindow n))

/-- The cardinality of the edge window at the window bound of `edgeWindow n` is `n.choose 2`. -/
@[simp]
theorem edgeWindow_card_windowBound_simp (n : ℕ) :
    (edgeWindow (windowBound (edgeWindow n))).card = n.choose 2 := by
  rw [edgeWindow_windowBound_edgeWindow, edgeWindow_card]

private theorem perm_lt_iff_of_mapsTo {σ : Equiv.Perm ℕ} {n : ℕ} (hσ : ∀ a < n, σ a < n)
    (a : ℕ) : σ a < n ↔ a < n := by
  constructor
  · intro ha
    have himg : (Finset.range n).image σ = Finset.range n := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro b hb
        rcases Finset.mem_image.1 hb with ⟨x, hx, rfl⟩
        exact Finset.mem_range.2 (hσ x (Finset.mem_range.1 hx))
      · rw [Finset.card_image_of_injective _ σ.injective]
    have hmem : σ a ∈ (Finset.range n).image σ := by
      rw [himg]
      exact Finset.mem_range.2 ha
    rcases Finset.mem_image.1 hmem with ⟨x, hx, hxa⟩
    have : x = a := σ.injective hxa
    rw [← this]
    exact Finset.mem_range.1 hx
  · exact hσ a

/-- A permutation preserving `{0, ..., n - 1}` preserves membership in `edgeWindow n`. -/
theorem edgeIndexMap_mem_edgeWindow_iff (σ : Equiv.Perm ℕ) {n : ℕ}
    (hσ : ∀ a < n, σ a < n) (e : EdgeIndex) :
    Equiv.Perm.edgeIndexMap σ e ∈ edgeWindow n ↔ e ∈ edgeWindow n := by
  rw [mem_edgeWindow, mem_edgeWindow]
  have hval : (Equiv.Perm.edgeIndexMap σ e).1 = Sym2.map σ e.1 := Equiv.Perm.edgeIndexMap_val σ e
  rw [hval]
  constructor
  · intro h a ha
    exact (perm_lt_iff_of_mapsTo hσ a).1 (h (σ a) (Sym2.mem_map.2 ⟨a, ha, rfl⟩))
  · intro h b hb
    rcases Sym2.mem_map.1 hb with ⟨a, ha, rfl⟩
    exact hσ a (h a ha)

/-- A permutation preserving `{0, ..., n - 1}` maps `edgeWindow n` onto itself. -/
theorem edgeIndexMap_image_edgeWindow (σ : Equiv.Perm ℕ) {n : ℕ}
    (hσ : ∀ a < n, σ a < n) :
    (edgeWindow n).image (Equiv.Perm.edgeIndexMap σ) = edgeWindow n := by
  ext e
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    exact (edgeIndexMap_mem_edgeWindow_iff σ hσ e').2 he'
  · intro he
    refine ⟨Equiv.Perm.edgeIndexMap σ.symm e, ?_, ?_⟩
    · rw [← edgeIndexMap_mem_edgeWindow_iff σ hσ]
      have hcomp : Equiv.Perm.edgeIndexMap σ (Equiv.Perm.edgeIndexMap σ.symm e) = e := by
        rw [← Equiv.Perm.edgeIndexMap_symm]
        exact (Equiv.Perm.edgeIndexMap σ).apply_symm_apply e
      simpa [hcomp] using he
    · rw [← Equiv.Perm.edgeIndexMap_symm]
      exact (Equiv.Perm.edgeIndexMap σ).apply_symm_apply e

/-- Window compatibility of `graphCoordEquiv` under relabelling by a permutation preserving
the initial segment `{0, ..., n - 1}`. -/
theorem graphCoordEquiv_comap_eq_windowCoord (σ : Equiv.Perm ℕ) (G : SimpleGraph ℕ) {n : ℕ}
    (hσ : ∀ a < n, σ a < n) {e : EdgeIndex} (he : e ∈ edgeWindow n) :
    graphCoordEquiv (SimpleGraph.comap ⇑σ G) e =
      windowCoord (G.restrictFin n) (Equiv.Perm.edgeIndexMap σ e) := by
  rw [Equiv.Perm.graphCoordEquiv_comap,
    graphCoordEquiv_eq_windowCoord G ((edgeIndexMap_mem_edgeWindow_iff σ hσ e).2 he)]

/-! ### 3. Complement involution on exchangeable graph laws -/

/-- Edge complementation on simple graphs is measurable. -/
theorem measurable_compl_simpleGraph {V : Type*} :
    Measurable (fun G : SimpleGraph V => Gᶜ) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  by_cases huv : u = v
  · subst huv
    have hfun : (fun G : SimpleGraph V => (Gᶜ).Adj u u) = fun _ => False := by
      funext G
      exact propext ⟨fun h => (Gᶜ).loopless.irrefl u h, False.elim⟩
    rw [hfun]
    exact measurable_const
  · have hfun : (fun G : SimpleGraph V => (Gᶜ).Adj u v) = fun G => ¬ G.Adj u v := by
      funext G
      exact propext (by simp [SimpleGraph.compl_adj, huv])
    rw [hfun]
    exact (measurable_of_countable Not).comp (SimpleGraph.measurable_iff_adj.1 measurable_id u v)

/-- Pullback along an injective vertex map commutes with graph complementation. -/
theorem comap_compl_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (G : SimpleGraph W) :
    SimpleGraph.comap f Gᶜ = (SimpleGraph.comap f G)ᶜ := by
  ext u v
  simp [SimpleGraph.comap_adj, SimpleGraph.compl_adj, hf.ne_iff]

/-- The edge-complement of a finite-marginal exchangeable graph law. -/
def complementGraphLaw (L : ExchangeableGraphLaw) : ExchangeableGraphLaw where
  law k := (L.law k).map (·ᶜ)
  prob k :=
    ⟨by rw [Measure.map_apply measurable_compl_simpleGraph MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  consistent {k l} f := by
    rw [Measure.map_map (SimpleGraph.measurable_comap f) measurable_compl_simpleGraph]
    have hcomp : SimpleGraph.comap ⇑f ∘ (fun G : SimpleGraph (Fin l) => Gᶜ) =
        (fun G : SimpleGraph (Fin k) => Gᶜ) ∘ SimpleGraph.comap ⇑f := by
      funext G
      exact comap_compl_of_injective f.injective G
    rw [hcomp, ← Measure.map_map measurable_compl_simpleGraph (SimpleGraph.measurable_comap f),
      L.consistent f]

/-- The `k`-th marginal of `complementGraphLaw L` is the pushforward of `L.law k` under
graph complementation. -/
@[simp]
theorem complementGraphLaw_law (L : ExchangeableGraphLaw) (k : ℕ) :
    (complementGraphLaw L).law k = (L.law k).map (·ᶜ) := by rfl

/-- The edge-complement of an infinite exchangeable graph law. -/
def complementInfiniteGraphLaw (L : InfiniteExchangeableGraphLaw) :
    InfiniteExchangeableGraphLaw where
  law := L.law.map (·ᶜ)
  prob :=
    ⟨by rw [Measure.map_apply measurable_compl_simpleGraph MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exchangeable σ := by
    rw [Measure.map_map (SimpleGraph.measurable_comap σ) measurable_compl_simpleGraph]
    have hcomp : SimpleGraph.comap ⇑σ ∘ (fun G : SimpleGraph ℕ => Gᶜ) =
        (fun G : SimpleGraph ℕ => Gᶜ) ∘ SimpleGraph.comap ⇑σ := by
      funext G
      exact comap_compl_of_injective σ.injective G
    rw [hcomp, ← Measure.map_map measurable_compl_simpleGraph (SimpleGraph.measurable_comap σ),
      L.exchangeable σ]

/-- The law of `complementInfiniteGraphLaw L` is the pushforward of `L.law` under
graph complementation. -/
@[simp]
theorem complementInfiniteGraphLaw_law (L : InfiniteExchangeableGraphLaw) :
    (complementInfiniteGraphLaw L).law = L.law.map (·ᶜ) := by rfl

/-- Complementing an exchangeable graph law twice returns the original law. -/
@[simp]
theorem complementGraphLaw_involution (L : ExchangeableGraphLaw) :
    complementGraphLaw (complementGraphLaw L) = L := by
  ext k
  rw [complementGraphLaw_law, complementGraphLaw_law,
    Measure.map_map measurable_compl_simpleGraph measurable_compl_simpleGraph]
  have hid : ((fun G : SimpleGraph (Fin k) => Gᶜ) ∘ (fun G : SimpleGraph (Fin k) => Gᶜ)) = id := by
    funext G
    exact compl_compl G
  rw [hid, Measure.map_id]

/-- Complementing an infinite exchangeable graph law twice returns the original law. -/
@[simp]
theorem complementInfiniteGraphLaw_involution (L : InfiniteExchangeableGraphLaw) :
    complementInfiniteGraphLaw (complementInfiniteGraphLaw L) = L := by
  apply InfiniteExchangeableGraphLaw.ext
  rw [complementInfiniteGraphLaw_law, complementInfiniteGraphLaw_law,
    Measure.map_map measurable_compl_simpleGraph measurable_compl_simpleGraph]
  have hid : ((fun G : SimpleGraph ℕ => Gᶜ) ∘ (fun G : SimpleGraph ℕ => Gᶜ)) = id := by
    funext G
    exact compl_compl G
  rw [hid, Measure.map_id]

/-- Graph complementation commutes with `exchangeableGraphLawEquivInfinite`. -/
theorem complementGraphLaw_comm_equivInfinite (L : ExchangeableGraphLaw) :
    exchangeableGraphLawEquivInfinite (complementGraphLaw L) =
      complementInfiniteGraphLaw (exchangeableGraphLawEquivInfinite L) := by
  apply InfiniteExchangeableGraphLaw.ext
  apply SimpleGraph.measure_ext_of_map_restrictFin
  intro n
  rw [exchangeableGraphLawEquivInfinite_law_map_restrictFin, complementGraphLaw_law,
    complementInfiniteGraphLaw_law,
    Measure.map_map (SimpleGraph.measurable_restrictFin n) measurable_compl_simpleGraph]
  have hcomp : (fun G : SimpleGraph ℕ => G.restrictFin n) ∘ (fun G : SimpleGraph ℕ => Gᶜ) =
      (fun H : SimpleGraph (Fin n) => Hᶜ) ∘ (fun G : SimpleGraph ℕ => G.restrictFin n) := by
    funext G
    rw [Function.comp_apply, Function.comp_apply, ← SimpleGraph.comap_val,
      ← SimpleGraph.comap_val]
    exact comap_compl_of_injective Fin.val_injective G
  rw [hcomp, ← Measure.map_map measurable_compl_simpleGraph (SimpleGraph.measurable_restrictFin n),
    exchangeableGraphLawEquivInfinite_law_map_restrictFin]

private theorem top_le_fin2_iff (G : SimpleGraph (Fin 2)) :
    (⊤ : SimpleGraph (Fin 2)) ≤ G ↔ G.Adj 0 1 := by
  constructor
  · intro h
    exact h (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  · intro h u v huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact h
    · exact h.symm
    · exact absurd rfl huv

/-- The edge density of the complement graph law is `1` minus the edge density of `L`. -/
theorem complementGraphLaw_edgeDensity (L : ExchangeableGraphLaw) :
    (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 2)) =
      1 - L.upperMass (⊤ : SimpleGraph (Fin 2)) := by
  rw [ExchangeableGraphLaw.upperMass_def, ExchangeableGraphLaw.upperMass_def,
    complementGraphLaw_law]
  have hs : MeasurableSet ({G : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ G}) :=
    MeasurableSet.of_discrete
  rw [Measure.map_apply measurable_compl_simpleGraph hs]
  have hpre : ((fun G : SimpleGraph (Fin 2) => Gᶜ) ⁻¹'
      {G : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ G}) =
      {G : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ G}ᶜ := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, top_le_fin2_iff,
      SimpleGraph.compl_adj, ne_eq, zero_ne_one, not_false_eq_true, true_and]
  rw [hpre, prob_compl_eq_one_sub hs,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem isDissociated_complement_of (L : ExchangeableGraphLaw) (hL : L.IsDissociated) :
    (complementGraphLaw L).IsDissociated := by
  rw [ExchangeableGraphLaw.isDissociated_iff] at hL ⊢
  intro k l
  rw [complementGraphLaw_law, complementGraphLaw_law, complementGraphLaw_law]
  have hm_pair : Measurable (fun G : SimpleGraph (Fin (k + l)) =>
      (SimpleGraph.comap (Fin.castAdd l) G, SimpleGraph.comap (Fin.natAdd k) G)) :=
    (SimpleGraph.measurable_comap _).prodMk (SimpleGraph.measurable_comap _)
  have hm_prod_compl : Measurable (Prod.map (fun G : SimpleGraph (Fin k) => Gᶜ)
      (fun G : SimpleGraph (Fin l) => Gᶜ)) :=
    measurable_compl_simpleGraph.prodMap measurable_compl_simpleGraph
  rw [Measure.map_map hm_pair measurable_compl_simpleGraph]
  have hcomp : (fun G : SimpleGraph (Fin (k + l)) =>
      (SimpleGraph.comap (Fin.castAdd l) G, SimpleGraph.comap (Fin.natAdd k) G)) ∘
      (fun G : SimpleGraph (Fin (k + l)) => Gᶜ) =
      Prod.map (fun G : SimpleGraph (Fin k) => Gᶜ) (fun G : SimpleGraph (Fin l) => Gᶜ) ∘
      (fun G : SimpleGraph (Fin (k + l)) =>
        (SimpleGraph.comap (Fin.castAdd l) G, SimpleGraph.comap (Fin.natAdd k) G)) := by
    funext G
    simp only [Function.comp_apply, Prod.map_apply]
    exact Prod.ext
      (comap_compl_of_injective (Fin.castAdd_injective k l) G)
      (comap_compl_of_injective (Fin.natAdd_injective l k) G)
  rw [hcomp, ← Measure.map_map hm_prod_compl hm_pair, hL k l,
    Measure.map_prod_map _ _ measurable_compl_simpleGraph measurable_compl_simpleGraph]

/-- Graph complementation preserves and reflects dissociation. -/
theorem complementGraphLaw_isDissociated_iff (L : ExchangeableGraphLaw) :
    (complementGraphLaw L).IsDissociated ↔ L.IsDissociated := by
  constructor
  · intro h
    simpa [complementGraphLaw_involution] using isDissociated_complement_of (complementGraphLaw L) h
  · exact isDissociated_complement_of L

/-! ### 4. Edge density invariance and permutation invariance -/

private theorem exists_perm_zero_one {i j : ℕ} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm ℕ, σ 0 = i ∧ σ 1 = j := by
  let σ₁ : Equiv.Perm ℕ := Equiv.swap 0 i
  let k : ℕ := σ₁ 1
  have hki : k ≠ i := by
    intro hk
    have h01 : (1 : ℕ) = 0 := σ₁.injective (by simpa [k, σ₁] using hk)
    exact Nat.one_ne_zero h01
  refine ⟨σ₁.trans (Equiv.swap k j), ?_, ?_⟩
  · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hki.symm hij
  · simp only [Equiv.trans_apply, k, Equiv.swap_apply_left]

/-- In any infinite exchangeable graph law, the edge probability `P(G.Adj i j)` is the same
for all distinct vertex pairs `i ≠ j` and equals the edge density `upperMass K_2`. -/
theorem exchangeableLaw_edgeDensity_invariant (L : InfiniteExchangeableGraphLaw)
    {i j : ℕ} (hij : i ≠ j) :
    (L.law {G : SimpleGraph ℕ | G.Adj i j}).toReal =
      (exchangeableGraphLawEquivInfinite.symm L).upperMass (⊤ : SimpleGraph (Fin 2)) := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
  have hmeas01 : MeasurableSet ({G : SimpleGraph ℕ | G.Adj 0 1}) := by
    simpa using SimpleGraph.measurable_iff_adj.1 measurable_id 0 1 (MeasurableSet.singleton True)
  have hperm : L.law {G : SimpleGraph ℕ | G.Adj i j} = L.law {G : SimpleGraph ℕ | G.Adj 0 1} := by
    have h := L.exchangeable σ
    have happly : (L.law.map (SimpleGraph.comap ⇑σ)) {G : SimpleGraph ℕ | G.Adj 0 1} =
        L.law {G : SimpleGraph ℕ | G.Adj 0 1} :=
      congrArg (fun μ : Measure (SimpleGraph ℕ) => μ {G : SimpleGraph ℕ | G.Adj 0 1}) h
    rw [Measure.map_apply (SimpleGraph.measurable_comap σ) hmeas01] at happly
    have hpre : SimpleGraph.comap ⇑σ ⁻¹' {G : SimpleGraph ℕ | G.Adj 0 1} =
        {G : SimpleGraph ℕ | G.Adj i j} := by
      ext G
      simp [SimpleGraph.comap_adj, hσ0, hσ1]
    rw [hpre] at happly
    exact happly
  rw [hperm, ExchangeableGraphLaw.upperMass_def, exchangeableGraphLawEquivInfinite_symm_law]
  have hs : MeasurableSet ({H : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ H}) :=
    MeasurableSet.of_discrete
  rw [Measure.map_apply (SimpleGraph.measurable_restrictFin 2) hs]
  have hpre2 : (fun G : SimpleGraph ℕ => G.restrictFin 2) ⁻¹'
      {H : SimpleGraph (Fin 2) | (⊤ : SimpleGraph (Fin 2)) ≤ H} =
      {G : SimpleGraph ℕ | G.Adj 0 1} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, top_le_fin2_iff, SimpleGraph.restrictFin_adj,
      Fin.val_zero, Fin.val_one]
  rw [hpre2]

/-- Every edge coordinate `e : EdgeIndex` is `true` with probability equal to the edge density
`upperMass K_2`. -/
theorem exchangeableLaw_edgeCoord_prob_eq (L : InfiniteExchangeableGraphLaw) (e : EdgeIndex) :
    (L.law {G : SimpleGraph ℕ | graphCoordEquiv G e = true}).toReal =
      (exchangeableGraphLawEquivInfinite.symm L).upperMass (⊤ : SimpleGraph (Fin 2)) := by
  obtain ⟨s, hs⟩ := e
  induction s using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hs
    have hset : {G : SimpleGraph ℕ | graphCoordEquiv G ⟨s(i, j), hs⟩ = true} =
        {G : SimpleGraph ℕ | G.Adj i j} := by
      ext G
      simp only [Set.mem_ofPred_eq, SimpleGraph.graphCoordEquiv_apply, SimpleGraph.mem_edgeSet]
    rw [hset]
    exact exchangeableLaw_edgeDensity_invariant L hij

/-- Every off-diagonal entry `(i, j)` of the adjacency array law `arrayLaw L.law` is `true`
with probability equal to the edge density `upperMass K_2`. -/
theorem exchangeableLaw_arrayLaw_entry_prob (L : InfiniteExchangeableGraphLaw)
    {i j : ℕ} (hij : i ≠ j) :
    (arrayLaw L.law {x : ℕ × ℕ → Bool | x (i, j) = true}).toReal =
      (exchangeableGraphLawEquivInfinite.symm L).upperMass (⊤ : SimpleGraph (Fin 2)) := by
  rw [arrayLaw_def]
  have hs : MeasurableSet ({x : ℕ × ℕ → Bool | x (i, j) = true}) :=
    (MeasurableSet.singleton true).preimage (measurable_pi_apply (i, j))
  rw [Measure.map_apply SimpleGraph.measurable_adjArray hs]
  have hpre : SimpleGraph.adjArray ⁻¹' {x : ℕ × ℕ → Bool | x (i, j) = true} =
      {G : SimpleGraph ℕ | G.Adj i j} := by
    ext G
    simp [SimpleGraph.adjArray_apply]
  rw [hpre]
  exact exchangeableLaw_edgeDensity_invariant L hij

/-- Finite marginals of an exchangeable graph law are invariant under vertex permutations. -/
theorem exchangeableGraphLaw_perm_invariant (L : ExchangeableGraphLaw) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    (L.law k).map (SimpleGraph.comap ⇑σ) = L.law k :=
  L.consistent σ.toEmbedding

/-- The upper mass of a finite graph is invariant under pulling back by a vertex permutation. -/
theorem exchangeableGraphLaw_upperMass_comap_perm (L : ExchangeableGraphLaw) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (F : SimpleGraph (Fin k)) :
    L.upperMass (SimpleGraph.comap ⇑σ F) = L.upperMass F := by
  have heq : SimpleGraph.comap ⇑σ F = F.map ⇑σ.symm.toEmbedding := by
    ext u v
    simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
    constructor
    · intro h
      exact ⟨fun huv => F.loopless.irrefl (σ u) (huv ▸ h),
        σ u, σ v, h, σ.symm_apply_apply u, σ.symm_apply_apply v⟩
    · rintro ⟨_, a, b, hab, rfl, rfl⟩
      simpa using hab
  rw [heq]
  exact L.upperMass_map F σ.symm.toEmbedding

/-! ### 5. Cherry Cauchy--Schwarz and Goodman's theorem for exchangeable graph laws -/

/-- The cherry graph (two-edge path) on `Fin 3` with center vertex `0` and leaves `1, 2`. -/
def cherryGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩

/-- Explicit adjacency characterization for `cherryGraph`. -/
@[simp]
theorem cherryGraph_adj (u v : Fin 3) :
    cherryGraph.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2)) :=
  Iff.rfl

/-- Decidability of adjacency in `cherryGraph`. -/
instance instDecidableRelCherryGraphAdj : DecidableRel cherryGraph.Adj :=
  fun u v => decidable_of_iff _ (cherryGraph_adj u v).symm

/-- Containment of `cherryGraph` in a graph `G` on `Fin 3` means `0` is adjacent to `1` and `2`. -/
theorem cherryGraph_le_iff (G : SimpleGraph (Fin 3)) :
    cherryGraph ≤ G ↔ G.Adj 0 1 ∧ G.Adj 0 2 := by
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · rintro ⟨h01, h02⟩ u v huv
    rw [cherryGraph_adj] at huv
    rcases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact h01
    · exact h02
    · exact h01.symm
    · exact h02.symm

private theorem cherryGraph_edgeFinset_card : cherryGraph.edgeFinset.card = 2 := by
  have h : cherryGraph.edgeFinset = {s((0 : Fin 3), 1), s((0 : Fin 3), 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [SimpleGraph.mem_edgeFinset]
  rw [h]
  decide

private theorem sum_degrees_eq_injHomDensity_K2 {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (∑ v : Fin n, (G.degree v : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
  rw [injHomDensity_top_fin_two, Fintype.card_fin]
  have hhand : (∑ v : Fin n, G.degree v) = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases heven with ⟨k, hk⟩
    omega
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have : 0 < n.choose 2 := Nat.choose_pos hn
    exact Nat.cast_pos.mpr this
  have hcast : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hhand
  have hchooseR : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hchoose
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at h1
    simpa using h1
  rw [hcast, ← hchooseR]
  have hne : (n.choose 2 : ℝ) ≠ 0 := ne_of_gt hchoose_pos
  field_simp [hne]

private theorem card_injHom_cherryGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Nat.card {φ : cherryGraph →g G // Function.Injective φ} =
      ∑ v : Fin n, (G.neighborFinset v).offDiag.card := by
  classical
  let S : Finset (Σ _ : Fin n, Fin n × Fin n) :=
    Finset.univ.sigma fun v => (G.neighborFinset v).offDiag
  have hcardS : S.card = ∑ v : Fin n, (G.neighborFinset v).offDiag.card := by
    simp [S]
  rw [← hcardS, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨φ, hφ⟩ =>
        ⟨⟨φ 0, (φ 1, φ 2)⟩, by
          simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag,
            SimpleGraph.mem_neighborFinset]
          exact ⟨φ.map_rel (by simp), φ.map_rel (by simp), fun h => by
            have := hφ h; exact (by decide : (1 : Fin 3) ≠ 2) this⟩⟩
      invFun := fun ⟨⟨v, u₁, u₂⟩, hmem⟩ => by
        simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_offDiag,
          SimpleGraph.mem_neighborFinset] at hmem
        rcases hmem with ⟨hv1, hv2, h12⟩
        refine ⟨⟨fun i => match i with | 0 => v | 1 => u₁ | 2 => u₂, ?_⟩, ?_⟩
        · intro a b hab
          rw [cherryGraph_adj] at hab
          rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
          · exact hv1
          · exact hv2
          · exact hv1.symm
          · exact hv2.symm
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [G.ne_of_adj hv1, G.ne_of_adj hv2,
            (G.ne_of_adj hv1).symm, (G.ne_of_adj hv2).symm, Ne.symm h12]
      left_inv := fun ⟨φ, hφ⟩ => by
        ext x
        fin_cases x <;> rfl
      right_inv := fun ⟨⟨v, u₁, u₂⟩, hmem⟩ => by
        ext <;> rfl }

private theorem descFactorial_three (n : ℕ) :
    n.descFactorial 3 = n * (n - 1) * (n - 2) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
  ring

private theorem sum_deg_sq_sub_deg_eq_injHomDensity_cherry {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v : Fin n, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ))) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * injHomDensity cherryGraph G := by
  rw [injHomDensity_def, Fintype.card_fin, Fintype.card_fin, card_injHom_cherryGraph]
  have hdesc : n.descFactorial 3 = n * (n - 1) * (n - 2) := descFactorial_three n
  have hdesc_pos : (0 : ℝ) < (n.descFactorial 3 : ℝ) := by
    rw [hdesc]
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    have h3 : 0 < n - 2 := by omega
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos h1 h2) h3)
  have hdescR : (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    rw [hdesc, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have hsum : (∑ v : Fin n, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ))) =
      ((∑ v : Fin n, (G.neighborFinset v).offDiag.card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree]
    have hle : G.degree v ≤ G.degree v * G.degree v := Nat.le_mul_self (G.degree v)
    rw [Nat.cast_sub hle, Nat.cast_mul, sq]
  rw [hsum, ← hdescR, mul_div_cancel₀ _ (ne_of_gt hdesc_pos)]

private theorem pointwise_cherry_cauchy_schwarz {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    ((n : ℝ) - 1) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ^ 2 ≤
      ((n : ℝ) - 2) * injHomDensity cherryGraph G +
        injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
  classical
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun v : Fin n => (G.degree v : ℝ))
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have h1 := sum_degrees_eq_injHomDensity_K2 (by omega : 2 ≤ n) G
  have h2 := sum_deg_sq_sub_deg_eq_injHomDensity_cherry hn G
  have hsum_sq : (∑ v : Fin n, (G.degree v : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * injHomDensity cherryGraph G +
      (n : ℝ) * ((n : ℝ) - 1) * injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
    have : (∑ v : Fin n, (G.degree v : ℝ) ^ 2) =
        (∑ v : Fin n, ((G.degree v : ℝ) ^ 2 - (G.degree v : ℝ))) +
        (∑ v : Fin n, (G.degree v : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [this, h1, h2]
  rw [h1, hsum_sq] at hcs
  have hdiff : 0 ≤ (n : ℝ) ^ 2 * ((n : ℝ) - 1) *
      (((n : ℝ) - 2) * injHomDensity cherryGraph G +
        injHomDensity (⊤ : SimpleGraph (Fin 2)) G -
        ((n : ℝ) - 1) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ^ 2) := by
    nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
    have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    exact mul_pos (sq_pos_of_pos hn0) hn1
  have hge := nonneg_of_mul_nonneg_right hdiff hpos
  linarith

private theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have hnonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hint_f2 : Integrable (fun x => (f x) ^ 2) μ := Integrable.of_finite
  have hint_cf : Integrable (fun x => 2 * c * f x) μ := Integrable.of_finite
  have hint_c2 : Integrable (fun _ : α => c ^ 2) μ := Integrable.of_finite
  have hexp : (fun x => (f x - c) ^ 2) =
      fun x => ((f x) ^ 2 - 2 * c * f x) + c ^ 2 := by
    funext x; ring
  have hadd : ∫ x, (((f x) ^ 2 - 2 * c * f x) + c ^ 2) ∂μ =
      (∫ x, ((f x) ^ 2 - 2 * c * f x) ∂μ) + ∫ _ : α, c ^ 2 ∂μ :=
    integral_add (hint_f2.sub hint_cf) hint_c2
  have hsub : ∫ x, ((f x) ^ 2 - 2 * c * f x) ∂μ =
      (∫ x, (f x) ^ 2 ∂μ) - ∫ x, 2 * c * f x ∂μ :=
    integral_sub hint_f2 hint_cf
  rw [hexp, hadd, hsub, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnonneg
  nlinarith

/-- Cherry Cauchy--Schwarz inequality for every exchangeable graph law: the cherry density
is at least the square of the edge density. -/
theorem exchangeableLaw_cherryCauchySchwarz (L : ExchangeableGraphLaw) :
    (L.upperMass (⊤ : SimpleGraph (Fin 2))) ^ 2 ≤ L.upperMass cherryGraph := by
  set p : ℝ := L.upperMass (⊤ : SimpleGraph (Fin 2))
  set c : ℝ := L.upperMass cherryGraph
  have hp0 : 0 ≤ p := L.upperMass_nonneg _
  have hp1 : p ≤ 1 := L.upperMass_le_one _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let n : ℕ := N + 3
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hpt : ∀ G : SimpleGraph (Fin n),
      ((n : ℝ) - 1) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ^ 2 ≤
      ((n : ℝ) - 2) * injHomDensity cherryGraph G +
        injHomDensity (⊤ : SimpleGraph (Fin 2)) G :=
    pointwise_cherry_cauchy_schwarz hn3
  have hint_lhs : Integrable (fun G : SimpleGraph (Fin n) =>
      ((n : ℝ) - 1) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ^ 2) (L.law n) :=
    Integrable.of_finite
  have hint_r1 : Integrable (fun G : SimpleGraph (Fin n) =>
      ((n : ℝ) - 2) * injHomDensity cherryGraph G) (L.law n) :=
    Integrable.of_finite
  have hint_r2 : Integrable (fun G : SimpleGraph (Fin n) =>
      injHomDensity (⊤ : SimpleGraph (Fin 2)) G) (L.law n) :=
    Integrable.of_finite
  have hint_rhs : Integrable (fun G : SimpleGraph (Fin n) =>
      ((n : ℝ) - 2) * injHomDensity cherryGraph G +
        injHomDensity (⊤ : SimpleGraph (Fin 2)) G) (L.law n) :=
    hint_r1.add hint_r2
  have hint_le := integral_mono hint_lhs hint_rhs hpt
  have hadd : ∫ G, (((n : ℝ) - 2) * injHomDensity cherryGraph G +
      injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ∂L.law n =
      (∫ G, ((n : ℝ) - 2) * injHomDensity cherryGraph G ∂L.law n) +
      ∫ G, injHomDensity (⊤ : SimpleGraph (Fin 2)) G ∂L.law n :=
    integral_add hint_r1 hint_r2
  rw [integral_const_mul, hadd, integral_const_mul,
    L.integral_injHomDensity_law cherryGraph hn3,
    L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) hn2] at hint_le
  have hjensen : p ^ 2 ≤
      ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ^ 2 ∂L.law n := by
    have h := sq_integral_le_integral_sq (L.law n)
      (fun G : SimpleGraph (Fin n) => injHomDensity (⊤ : SimpleGraph (Fin 2)) G)
    rwa [L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) hn2] at h
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hmain : ((n : ℝ) - 1) * p ^ 2 ≤ ((n : ℝ) - 2) * c + p := by
    have hmul := mul_le_mul_of_nonneg_left hjensen (le_of_lt hn1_pos)
    exact hmul.trans hint_le
  have hbound : ((n : ℝ) - 2) * (p ^ 2 - c) ≤ 1 := by nlinarith [hp0, hp1, hmain]
  have hN_lt : 1 / ε < (n : ℝ) - 2 := by
    have : (N : ℝ) + 1 = (n : ℝ) - 2 := by simp [n]; ring
    linarith
  have h1_lt : 1 < ε * ((n : ℝ) - 2) := by
    have := (div_lt_iff₀ hε).1 hN_lt
    linarith
  nlinarith [hbound, h1_lt]

private theorem sum_measure_fin3_eq_one (L : ExchangeableGraphLaw) :
    ∑ G : SimpleGraph (Fin 3), (L.law 3 {G}).toReal = 1 := by
  have h := L.upperMass_bot (k := 3)
  rw [ExchangeableGraphLaw.upperMass_eq_sum] at h
  simpa using h

private theorem upperMass_eq_sum_ite (L : ExchangeableGraphLaw) {k : ℕ}
    (F : SimpleGraph (Fin k)) [DecidablePred (F ≤ ·)] :
    L.upperMass F =
      ∑ G : SimpleGraph (Fin k), if F ≤ G then (L.law k {G}).toReal else 0 := by
  rw [ExchangeableGraphLaw.upperMass_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> rfl

/-- Goodman's exact identity relating monochromatic triangle density, edge density, and cherry
density for every exchangeable graph law. -/
theorem exchangeableLaw_goodman_identity (L : ExchangeableGraphLaw) :
    L.upperMass (⊤ : SimpleGraph (Fin 3)) +
      (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 3)) =
    1 - 3 * L.upperMass (⊤ : SimpleGraph (Fin 2)) + 3 * L.upperMass cherryGraph := by
  classical
  let w : SimpleGraph (Fin 3) → ℝ := fun G => (L.law 3 {G}).toReal
  have hsum1 : ∑ G : SimpleGraph (Fin 3), w G = 1 := sum_measure_fin3_eq_one L
  have htop3 : ∀ G : SimpleGraph (Fin 3),
      ((⊤ : SimpleGraph (Fin 3)) ≤ G) ↔ G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2 := by
    intro G
    constructor
    · intro h
      exact ⟨h (by decide), h (by decide), h (by decide)⟩
    · rintro ⟨h01, h02, h12⟩ u v huv
      fin_cases u <;> fin_cases v
      · exact absurd rfl huv
      · exact h01
      · exact h02
      · exact h01.symm
      · exact absurd rfl huv
      · exact h12
      · exact h02.symm
      · exact h12.symm
      · exact absurd rfl huv
  have hK3 : L.upperMass (⊤ : SimpleGraph (Fin 3)) =
      ∑ G : SimpleGraph (Fin 3),
        (if G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2 then (1 : ℝ) else 0) * w G := by
    rw [upperMass_eq_sum_ite]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h : (⊤ : SimpleGraph (Fin 3)) ≤ G <;> simp [htop3 G] at h ⊢ <;> simp [h, w]
  have hK3c : (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 3)) =
      ∑ G : SimpleGraph (Fin 3),
        (if ¬ G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2 then (1 : ℝ) else 0) * w G := by
    rw [ExchangeableGraphLaw.upperMass_def, complementGraphLaw_law]
    have hs : MeasurableSet ({G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G}) :=
      MeasurableSet.of_discrete
    rw [Measure.map_apply measurable_compl_simpleGraph hs]
    have hpre : ((fun G : SimpleGraph (Fin 3) => Gᶜ) ⁻¹'
        {G : SimpleGraph (Fin 3) | (⊤ : SimpleGraph (Fin 3)) ≤ G}) =
        ({G : SimpleGraph (Fin 3) | ¬ G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2}) := by
      ext G
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, htop3 Gᶜ, SimpleGraph.compl_adj, ne_eq,
        zero_ne_one, not_false_eq_true, true_and]
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp [h02, h12]
    rw [hpre]
    let S : Finset (SimpleGraph (Fin 3)) :=
      Finset.univ.filter fun G : SimpleGraph (Fin 3) =>
        ¬ G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2
    have hset : ({G : SimpleGraph (Fin 3) | ¬ G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2} :
        Set (SimpleGraph (Fin 3))) = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin 3))) := by
      ext G
      simp [S]
    rw [hset, measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.2 hxy)
      (fun _ _ => measurableSet_singleton _),
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> simp [w]
  have hedge : ∀ (a b : Fin 3), a ≠ b →
      L.upperMass (⊤ : SimpleGraph (Fin 2)) =
        ∑ G : SimpleGraph (Fin 3), (if G.Adj a b then (1 : ℝ) else 0) * w G := by
    intro a b hab
    let f : Fin 2 ↪ Fin 3 :=
      ⟨fun i => if i = 0 then a else b, by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]⟩
    have hf0 : f 0 = a := rfl
    have hf1 : f 1 = b := rfl
    rw [← L.upperMass_map (⊤ : SimpleGraph (Fin 2)) f, upperMass_eq_sum_ite]
    refine Finset.sum_congr rfl fun G _ => ?_
    have hle : ((⊤ : SimpleGraph (Fin 2)).map ⇑f ≤ G) ↔ G.Adj a b := by
      constructor
      · intro h
        rw [← hf0, ← hf1]
        exact h ⟨hab, 0, 1, by decide, rfl, rfl⟩
      · rintro h u v ⟨_, i, j, hij, rfl, rfl⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h
        · exact h.symm
        · exact absurd rfl hij
    change (if (⊤ : SimpleGraph (Fin 2)).map ⇑f ≤ G then w G else 0) = _
    split_ifs with h1 h2 h2
    · exact (one_mul (w G)).symm
    · exact absurd (hle.1 h1) h2
    · exact absurd (hle.2 h2) h1
    · exact (zero_mul (w G)).symm
  have hcherry_perm : ∀ (σ : Equiv.Perm (Fin 3)),
      L.upperMass cherryGraph =
        ∑ G : SimpleGraph (Fin 3),
          (if G.Adj (σ 0) (σ 1) ∧ G.Adj (σ 0) (σ 2) then (1 : ℝ) else 0) * w G := by
    intro σ
    rw [← L.upperMass_map cherryGraph σ.toEmbedding, upperMass_eq_sum_ite]
    refine Finset.sum_congr rfl fun G _ => ?_
    have hle : (cherryGraph.map ⇑σ.toEmbedding ≤ G) ↔
        G.Adj (σ 0) (σ 1) ∧ G.Adj (σ 0) (σ 2) := by
      constructor
      · intro h
        exact ⟨h ⟨σ.injective.ne (by decide), 0, 1, by simp, rfl, rfl⟩,
          h ⟨σ.injective.ne (by decide), 0, 2, by simp, rfl, rfl⟩⟩
      · rintro ⟨h1, h2⟩ u v ⟨_, i, j, hij, rfl, rfl⟩
        rw [cherryGraph_adj] at hij
        rcases hij with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact h1
        · exact h2
        · exact h1.symm
        · exact h2.symm
    change (if cherryGraph.map ⇑σ.toEmbedding ≤ G then w G else 0) = _
    split_ifs with h1 h2 h2
    · exact (one_mul (w G)).symm
    · exact absurd (hle.1 h1) h2
    · exact absurd (hle.2 h2) h1
    · exact (zero_mul (w G)).symm
  have he01 := hedge 0 1 (by decide)
  have he02 := hedge 0 2 (by decide)
  have he12 := hedge 1 2 (by decide)
  have hc0 := hcherry_perm (Equiv.refl (Fin 3))
  have hc1 := hcherry_perm (Equiv.swap (0 : Fin 3) 1)
  have hc2 := hcherry_perm (Equiv.swap (0 : Fin 3) 2)
  have h3e : 3 * L.upperMass (⊤ : SimpleGraph (Fin 2)) =
      ∑ G : SimpleGraph (Fin 3),
        ((if G.Adj 0 1 then (1 : ℝ) else 0) + (if G.Adj 0 2 then 1 else 0) +
          (if G.Adj 1 2 then 1 else 0)) * w G := by
    have : 3 * L.upperMass (⊤ : SimpleGraph (Fin 2)) =
        L.upperMass (⊤ : SimpleGraph (Fin 2)) + L.upperMass (⊤ : SimpleGraph (Fin 2)) +
        L.upperMass (⊤ : SimpleGraph (Fin 2)) := by ring
    rw [this]
    nth_rw 1 [he01]
    nth_rw 1 [he02]
    nth_rw 1 [he12]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G _ => by ring
  have h3c : 3 * L.upperMass cherryGraph =
      ∑ G : SimpleGraph (Fin 3),
        ((if G.Adj 0 1 ∧ G.Adj 0 2 then (1 : ℝ) else 0) +
          (if G.Adj 0 1 ∧ G.Adj 1 2 then 1 else 0) +
          (if G.Adj 0 2 ∧ G.Adj 1 2 then 1 else 0)) * w G := by
    have : 3 * L.upperMass cherryGraph =
        L.upperMass cherryGraph + L.upperMass cherryGraph + L.upperMass cherryGraph := by ring
    rw [this]
    nth_rw 1 [hc0]
    nth_rw 1 [hc1]
    nth_rw 1 [hc2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G _ => ?_
    have h0 : (Equiv.refl (Fin 3)) 0 = 0 := rfl
    have h1 : (Equiv.refl (Fin 3)) 1 = 1 := rfl
    have h2 : (Equiv.refl (Fin 3)) 2 = 2 := rfl
    have h10 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := rfl
    have h11 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := rfl
    have h12 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
    have h20 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := rfl
    have h21 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := rfl
    have h22 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := rfl
    rw [h0, h1, h2, h10, h11, h12, h20, h21, h22]
    by_cases a01 : G.Adj 0 1 <;> by_cases a02 : G.Adj 0 2 <;> by_cases a12 : G.Adj 1 2 <;>
      simp [a01, a02, a12, G.adj_comm 1 0, G.adj_comm 2 1, G.adj_comm 2 0]; ring
  have hrhs : ((∑ G : SimpleGraph (Fin 3), w G) -
      ∑ G : SimpleGraph (Fin 3),
        ((if G.Adj 0 1 then (1 : ℝ) else 0) + (if G.Adj 0 2 then 1 else 0) +
          (if G.Adj 1 2 then 1 else 0)) * w G) +
      ∑ G : SimpleGraph (Fin 3),
        ((if G.Adj 0 1 ∧ G.Adj 0 2 then (1 : ℝ) else 0) +
          (if G.Adj 0 1 ∧ G.Adj 1 2 then 1 else 0) +
          (if G.Adj 0 2 ∧ G.Adj 1 2 then 1 else 0)) * w G =
      (∑ G : SimpleGraph (Fin 3),
        (if G.Adj 0 1 ∧ G.Adj 0 2 ∧ G.Adj 1 2 then (1 : ℝ) else 0) * w G) +
      ∑ G : SimpleGraph (Fin 3),
        (if ¬ G.Adj 0 1 ∧ ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 2 then (1 : ℝ) else 0) * w G := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h01 : G.Adj 0 1 <;> by_cases h02 : G.Adj 0 2 <;> by_cases h12 : G.Adj 1 2 <;>
      simp [h01, h02, h12] <;> ring
  rw [hK3, hK3c, ← hrhs, hsum1, h3e, h3c]

/-- Goodman's quadratic lower bound on monochromatic triangle density for every exchangeable
graph law. -/
theorem exchangeableLaw_triangleCauchySchwarz (L : ExchangeableGraphLaw) :
    1 - 3 * L.upperMass (⊤ : SimpleGraph (Fin 2)) +
      3 * (L.upperMass (⊤ : SimpleGraph (Fin 2))) ^ 2 ≤
    L.upperMass (⊤ : SimpleGraph (Fin 3)) +
      (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 3)) := by
  rw [exchangeableLaw_goodman_identity]
  linarith [exchangeableLaw_cherryCauchySchwarz L]

/-- Goodman's `1 / 4` lower bound on monochromatic triangle density for every exchangeable
graph law. -/
theorem exchangeableLaw_goodman_quarter (L : ExchangeableGraphLaw) :
    (1 / 4 : ℝ) ≤
      L.upperMass (⊤ : SimpleGraph (Fin 3)) +
        (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 3)) := by
  have h := exchangeableLaw_triangleCauchySchwarz L
  nlinarith [sq_nonneg (L.upperMass (⊤ : SimpleGraph (Fin 2)) - 1 / 2)]

/-! ### 6. Constant-graphon Erdős--Rényi witnesses and Goodman sharpness -/

private theorem top_fin2_edgeFinset_card : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by
  decide

private theorem top_fin3_edgeFinset_card : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  decide

/-- Constant-graphon Erdős--Rényi witness: for every `p ∈ [0, 1]`, there is an infinite
exchangeable graph law that is dissociated, whose array law is an extreme point, and whose
finite-graph upper masses equal `p ^ |E(F)|`. -/
private theorem erdosRenyi_productExchangeable_witness {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ L : InfiniteExchangeableGraphLaw,
      (exchangeableGraphLawEquivInfinite.symm L).IsDissociated ∧
      arrayLaw L.law ∈ extremePoints ℝ≥0∞
        (jointlyExchangeableProbabilityMeasuresOnSymmetricArraysWithDiag Bool false) ∧
      (∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
        (exchangeableGraphLawEquivInfinite.symm L).upperMass F = p ^ F.edgeFinset.card) ∧
      (exchangeableGraphLawEquivInfinite.symm L).upperMass (⊤ : SimpleGraph (Fin 2)) = p ∧
      (exchangeableGraphLawEquivInfinite.symm L).upperMass (⊤ : SimpleGraph (Fin 3)) = p ^ 3 := by
  let W : Graphon Unit (Measure.dirac ()) := Graphon.const (Measure.dirac ()) ⟨p, hp0, hp1⟩
  let L₀ : ExchangeableGraphLaw := sampleExchangeableLaw W
  let L : InfiniteExchangeableGraphLaw := exchangeableGraphLawEquivInfinite L₀
  have hsymm : exchangeableGraphLawEquivInfinite.symm L = L₀ :=
    Equiv.symm_apply_apply exchangeableGraphLawEquivInfinite L₀
  have hdiss : L₀.IsDissociated := isDissociated_sampleExchangeableLaw W
  have hmass : ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      L₀.upperMass F = p ^ F.edgeFinset.card := by
    intro k F _
    rw [upperMass_sampleExchangeableLaw, homDensity_const]
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hsymm]
  · rw [← isDissociated_iff_arrayLaw_mem_extremePoints, hsymm]
    exact hdiss
  · intro k F _
    rw [hsymm]
    exact hmass k F
  · rw [hsymm, hmass 2 (⊤ : SimpleGraph (Fin 2)), top_fin2_edgeFinset_card, pow_one]
  · rw [hsymm, hmass 3 (⊤ : SimpleGraph (Fin 3)), top_fin3_edgeFinset_card]

/-- Sharpness witness for Goodman's `1 / 4` lower bound: the dissociated Erdős--Rényi law
at `p = 1 / 2` attains monochromatic triangle density exactly `1 / 4`. -/
private theorem erdosRenyi_half_goodman_sharp_witness :
    ∃ L : ExchangeableGraphLaw,
      L.IsDissociated ∧
      L.upperMass (⊤ : SimpleGraph (Fin 2)) = 1 / 2 ∧
      L.upperMass (⊤ : SimpleGraph (Fin 3)) +
        (complementGraphLaw L).upperMass (⊤ : SimpleGraph (Fin 3)) = 1 / 4 := by
  obtain ⟨Linf, hdiss, _, hmass, hK2, _⟩ :=
    erdosRenyi_productExchangeable_witness (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨exchangeableGraphLawEquivInfinite.symm Linf, hdiss, hK2, ?_⟩
  rw [exchangeableLaw_goodman_identity, hK2, hmass 3 cherryGraph, cherryGraph_edgeFinset_card]
  norm_num

end PaperLib.Combinatorics.ExchangeableArrayInterop
