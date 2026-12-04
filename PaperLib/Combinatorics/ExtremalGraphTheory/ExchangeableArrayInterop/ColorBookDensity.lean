module

public import PaperLib.Combinatorics.Ramsey.DensityIncrement
public import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Unbiased

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exchangeable Graph Laws, Two-Coloring Correspondence, Color-Book Density Step, and Goodman Bounds

This module bridges finite simple-graph homomorphism densities and exchangeable graph laws
(`TauCeti.DenseGraphLimits`) with multicolor edge-labeling neighborhoods and color books
(`SimpleGraph.TopEdgeLabeling`):

1. **Boolean two-coloring correspondence**: `ofSimpleGraph` converts a simple graph `G` into a
   `Bool`-valued `SimpleGraph.TopEdgeLabeling`, identifying the `true` and `false` color graphs
   with `G` and `Gᶜ`, proving complementation, color-neighborhood membership and degree partition,
   color-book characterizations, and equivariance under vertex equivalences.
2. **Quantitative color-book density-retention step**: a Cauchy–Schwarz double-counting identity
   for nested color neighborhoods, a weighted pigeonhole step, the Markov book-extension theorem
   `colorBook_minDensity_increment_step`, a Mantel-threshold spine-size-2 color book theorem
   `exists_colorBook_of_colorNeighbors_dense`, and a concrete non-vacuity witness on `Fin 4`.
3. **Degree–density bridge and Goodman's inequality**: exact identification of normalized average
   `true`/`false` color-neighborhood size with `injHomDensity (⊤ : SimpleGraph (Fin 2)) G` and
   its complement, Goodman's exact bichromatic-cherry identity `twoColoring_goodman_exact_identity`,
   the quantitative triangle-density bound `twoColoring_goodman_triangle_bound`, and a sharpness
   witness on the 5-cycle `C₅`.
4. **Exchangeable-law sampling transfer**: `finiteSample_homDensity_expectation`, expected
   normalized color-neighborhood densities, and first-moment probabilistic transfers producing
   graphs in the support of `L.law m` with large color neighborhoods, nontrivial color books, and
   Goodman monochromatic-triangle density controlled by `L.upperMass (⊤ : SimpleGraph (Fin 2))`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.ExchangeableArrayInterop.ofSimpleGraph`: converts a simple graph `G`
  into a `Bool`-valued `SimpleGraph.TopEdgeLabeling`.

## Main results

* `PaperLib.Combinatorics.ExchangeableArrayInterop.ofSimpleGraph_labelGraph_true`,
  `PaperLib.Combinatorics.ExchangeableArrayInterop.ofSimpleGraph_labelGraph_false`, and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.ofSimpleGraph_isColorBook_true_iff`:
  identification of color subgraphs, neighborhoods, complementation, and color books.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.colorBook_minDensity_increment_step` and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.exists_colorBook_of_colorNeighbors_dense`:
  quantitative color-book density-retention regularity step and Mantel-threshold spine-size-2
  color book theorem.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.twoColoring_goodman_exact_identity` and
  `PaperLib.Combinatorics.ExchangeableArrayInterop.twoColoring_goodman_triangle_bound`:
  Goodman's exact bichromatic-cherry identity and monochromatic triangle density bound.
* `PaperLib.Combinatorics.ExchangeableArrayInterop.finiteSample_homDensity_expectation` and
  `exists_sample_goodman_monochromatic_triangles_of_exchangeableLaw` (in
  `PaperLib.Combinatorics.ExchangeableArrayInterop`): exact finite-sample expectations and
  first-moment probabilistic transfers for exchangeable graph laws.

## Source correspondence

Labels refer to the paired TeX fragment `ColorBookDensity.tex`
(`\label{sec:exch_subgraph_colorbook_bridge}`), within namespace
`PaperLib.Combinatorics.ExchangeableArrayInterop`:

- `\label{def:exch_bridge_of_simple_graph}`: `ofSimpleGraph`, `ofSimpleGraph_get`,
  `ofSimpleGraph_labelGraph_true`, `ofSimpleGraph_labelGraph_false`, `ofSimpleGraph_compl`,
  `mem_ofSimpleGraph_colorNeighborsOn_true`, `mem_ofSimpleGraph_colorNeighborsOn_false`,
  `ofSimpleGraph_colorNeighborsOn_card_add`, `ofSimpleGraph_isColorBook_true_iff`,
  `ofSimpleGraph_isColorBook_false_iff`, `ofSimpleGraph_pullback_equiv`.
- `\label{thm:exch_bridge_colorbook_increment}`: `sum_sum_card_colorNeighborsOn_nested`,
  `exists_vertex_sum_colorNeighborsOn_nested_ge`, `colorBook_minDensity_increment_step`,
  `exists_colorBook_of_colorNeighbors_dense`.
- `\label{thm:exch_bridge_goodman}`: `ofSimpleGraph_sum_colorNeighborsOn_true_eq_two_mul_edges`,
  `ofSimpleGraph_avgColorDensity_true_eq_injHomDensity`,
  `ofSimpleGraph_avgColorDensity_false_eq_one_sub`, `twoColoring_goodman_exact_identity`,
  `twoColoring_goodman_triangle_bound`, `exists_twoColoring_goodman_sharp_fin_five`.
- `\label{thm:exch_bridge_exchangeable_transfer}`: `finiteSample_homDensity_expectation`,
  `finiteSample_avgColorNeighbors_expectation`,
  `exists_sample_large_colorNeighborsOn_of_exchangeableLaw`,
  `exists_sample_colorBook_of_exchangeableLaw`,
  `exists_sample_goodman_monochromatic_triangles_of_exchangeableLaw`.

## References

* A. W. Goodman, *On sets of acquaintances and strangers at any party*, The American Mathematical
  Monthly, 1959, doi:10.1080/00029890.1959.11989408.
* D. J. Aldous, *Representations for partially exchangeable arrays of random variables*, Journal
  of Multivariate Analysis, 1981, doi:10.1016/0047-259x(81)90099-3.
* L. Lovász and B. Szegedy, *Limits of dense graph sequences*, Journal of Combinatorial Theory,
  Series B, 2006, doi:10.1016/j.jctb.2006.05.002.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2008,
  doi:10.1002/9780470277331.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society, 2012,
  doi:10.1090/coll/060.
-/

public section

namespace PaperLib.Combinatorics.ExchangeableArrayInterop

open SimpleGraph MeasureTheory TauCeti.DenseGraphLimits

/-! ### 1. Boolean Two-Coloring Correspondence -/

section TwoColoringCorrespondence

/-- Convert a simple graph `G` on `V` into the `Bool`-valued edge labeling of the complete graph
assigning `true` to edges of `G` and `false` to non-edges. -/
def ofSimpleGraph {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    TopEdgeLabeling V Bool :=
  EdgeLabeling.mk (fun x y _ ↦ decide (G.Adj x y)) (by intro x y _; simp [G.adj_comm])

/-- Evaluation of `ofSimpleGraph G` on a pair of distinct vertices. -/
@[simp]
theorem ofSimpleGraph_get {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {x y : V} (h : x ≠ y) :
    (ofSimpleGraph G).get x y h = decide (G.Adj x y) := by
  rfl

/-- The `true`-colored subgraph of `ofSimpleGraph G` is `G`. -/
@[simp]
theorem ofSimpleGraph_labelGraph_true {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).labelGraph true = G := by
  ext x y
  simp only [TopEdgeLabeling.labelGraph_adj, ofSimpleGraph_get, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- The `false`-colored subgraph of `ofSimpleGraph G` is the complement graph `Gᶜ`. -/
@[simp]
theorem ofSimpleGraph_labelGraph_false {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).labelGraph false = Gᶜ := by
  ext x y
  simp [TopEdgeLabeling.labelGraph_adj, SimpleGraph.compl_adj]

/-- Complementation of `G` corresponds to post-composing `ofSimpleGraph G` with `Bool.not`. -/
@[simp]
theorem ofSimpleGraph_compl {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    ofSimpleGraph Gᶜ = (ofSimpleGraph G).compRight Bool.not := by
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  have hne : x ≠ y := h
  simp only [ofSimpleGraph_get, EdgeLabeling.compRight_get, SimpleGraph.compl_adj]
  by_cases hadj : G.Adj x y <;> simp [hne, hadj]

/-- Membership in the `true`-color neighborhood of `x` in `Y` under `ofSimpleGraph G`. -/
theorem mem_ofSimpleGraph_colorNeighborsOn_true {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {Y : Finset V} :
    y ∈ (ofSimpleGraph G).colorNeighborsOn true x Y ↔ y ∈ Y ∧ G.Adj x y := by
  rw [TopEdgeLabeling.mem_colorNeighborsOn_iff_adj, ofSimpleGraph_labelGraph_true]

/-- Membership in the `false`-color neighborhood of `x` in `Y` under `ofSimpleGraph G`. -/
theorem mem_ofSimpleGraph_colorNeighborsOn_false {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} {Y : Finset V} :
    y ∈ (ofSimpleGraph G).colorNeighborsOn false x Y ↔ y ∈ Y ∧ Gᶜ.Adj x y := by
  rw [TopEdgeLabeling.mem_colorNeighborsOn_iff_adj, ofSimpleGraph_labelGraph_false]

/-- The `true`- and `false`-color neighborhood sizes of `x` in `Y` sum to `(Y.erase x).card`. -/
theorem ofSimpleGraph_colorNeighborsOn_card_add {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (Y : Finset V) :
    ((ofSimpleGraph G).colorNeighborsOn true x Y).card +
      ((ofSimpleGraph G).colorNeighborsOn false x Y).card = (Y.erase x).card := by
  have hsum := (ofSimpleGraph G).card_sum_colorNeighborsOn x Y
  rwa [Fintype.sum_bool] at hsum

/-- A `true`-color book under `ofSimpleGraph G` is a disjoint clique-page pair in `G`. -/
theorem ofSimpleGraph_isColorBook_true_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {T P : Finset V} :
    (ofSimpleGraph G).IsColorBook true T P ↔
      Disjoint T P ∧ G.IsClique (T : Set V) ∧ ∀ x ∈ T, ∀ y ∈ P, G.Adj x y := by
  simp only [TopEdgeLabeling.isColorBook_iff, ofSimpleGraph_labelGraph_true, ofSimpleGraph_get,
    decide_eq_true_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · exact fun h x hx y hy ↦ (h x hx y hy).2
  · exact fun h x hx y hy ↦ ⟨G.ne_of_adj (h x hx y hy), h x hx y hy⟩

/-- A `false`-color book under `ofSimpleGraph G` is a disjoint clique-page pair in `Gᶜ`. -/
theorem ofSimpleGraph_isColorBook_false_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {T P : Finset V} :
    (ofSimpleGraph G).IsColorBook false T P ↔
      Disjoint T P ∧ Gᶜ.IsClique (T : Set V) ∧ ∀ x ∈ T, ∀ y ∈ P, Gᶜ.Adj x y := by
  simp only [TopEdgeLabeling.isColorBook_iff, ofSimpleGraph_labelGraph_false, ofSimpleGraph_get,
    decide_eq_false_iff_not, SimpleGraph.compl_adj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x hx y hy ↦ ⟨(h x hx y hy).1, (h x hx y hy).2⟩,
    fun h x hx y hy ↦ ⟨(h x hx y hy).1, (h x hx y hy).2⟩⟩

/-- Pullback of `ofSimpleGraph G` along a vertex equivalence `e : V ≃ V'` equals
`ofSimpleGraph (G.comap e)`. -/
theorem ofSimpleGraph_pullback_equiv {V V' : Type*} (e : V ≃ V') (G : SimpleGraph V')
    [DecidableRel G.Adj] :
    (ofSimpleGraph G).pullback e.toEmbedding = ofSimpleGraph (G.comap e) := by
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  rfl

private lemma ofSimpleGraph_congr_decidable {V : Type*} (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @ofSimpleGraph V G d₁ = @ofSimpleGraph V G d₂ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  rfl

end TwoColoringCorrespondence

/-! ### 2. Quantitative Color-Book Density-Retention Step -/

section ColorBookDensityStep

private lemma sum_card_colorNeighborsOn_comm {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    ∑ x ∈ X, (C.colorNeighborsOn i x Y).card = ∑ y ∈ Y, (C.colorNeighborsOn i y X).card := by
  classical
  have hLHS : ∑ x ∈ X, (C.colorNeighborsOn i x Y).card =
      ∑ x ∈ X, ∑ y ∈ Y, if (C.labelGraph i).Adj x y then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
  have hRHS : ∑ y ∈ Y, (C.colorNeighborsOn i y X).card =
      ∑ y ∈ Y, ∑ x ∈ X, if (C.labelGraph i).Adj y x then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (C.labelGraph i).Adj x y
  · have h' : (C.labelGraph i).Adj y x := h.symm
    simp only [h, h', ↓reduceIte]
  · have h' : ¬(C.labelGraph i).Adj y x := fun hyx ↦ h hyx.symm
    simp only [h, h', ↓reduceIte]

/-- Double-counting identity for nested color neighborhoods: summing
`|N_i(x', N_i(x, Y))|` over all pairs `(x, x') ∈ X × X` equals `∑ y ∈ Y, |N_i(y, X)| ^ 2`. -/
theorem sum_sum_card_colorNeighborsOn_nested {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) :
    ∑ x ∈ X, ∑ x' ∈ X, (C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card =
      ∑ y ∈ Y, (C.colorNeighborsOn i y X).card ^ 2 := by
  classical
  have hinner : ∀ x x' : V,
      (C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card =
        ∑ y ∈ Y, if (C.labelGraph i).Adj y x ∧ (C.labelGraph i).Adj y x' then 1 else 0 := by
    intro x x'
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp only [TopEdgeLabeling.mem_colorNeighborsOn_iff_adj, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyY, hxy⟩, hx'y⟩
      exact ⟨hyY, hxy.symm, hx'y.symm⟩
    · rintro ⟨hyY, hyx, hyx'⟩
      exact ⟨⟨hyY, hyx.symm⟩, hyx'.symm⟩
  calc
    ∑ x ∈ X, ∑ x' ∈ X, (C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card
      = ∑ x ∈ X, ∑ x' ∈ X, ∑ y ∈ Y,
          if (C.labelGraph i).Adj y x ∧ (C.labelGraph i).Adj y x' then 1 else 0 := by
            simp_rw [hinner]
    _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ x' ∈ X,
          if (C.labelGraph i).Adj y x ∧ (C.labelGraph i).Adj y x' then 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ x' ∈ X,
          if (C.labelGraph i).Adj y x ∧ (C.labelGraph i).Adj y x' then 1 else 0 :=
            Finset.sum_comm
    _ = ∑ y ∈ Y, (C.colorNeighborsOn i y X).card ^ 2 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hprod :
                ∑ x ∈ X, ∑ x' ∈ X,
                    (if (C.labelGraph i).Adj y x ∧ (C.labelGraph i).Adj y x' then 1 else 0) =
                  (∑ x ∈ X, if (C.labelGraph i).Adj y x then 1 else 0) *
                    (∑ x' ∈ X, if (C.labelGraph i).Adj y x' then 1 else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              by_cases hx : (C.labelGraph i).Adj y x <;>
                by_cases hx' : (C.labelGraph i).Adj y x' <;>
                simp only [hx, hx', and_self, and_false, false_and, ↓reduceIte,
                  mul_one, mul_zero]
            rw [hprod, sq]
            congr 1 <;> {
              rw [Finset.sum_boole, Nat.cast_id]
              congr 1
            }

/-- Weighted Cauchy–Schwarz pigeonhole for nested color neighborhoods: for nonempty `X` and `Y`,
there exists `x ∈ X` whose color-`i` neighborhood `N_i(x, Y)` receives average color-`i` degree
at least `C.minColorDensity i X Y * |N_i(x, Y)|` from `X`. -/
theorem exists_vertex_sum_colorNeighborsOn_nested_ge {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (X Y : Finset V) (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X,
      C.minColorDensity i X Y * (X.card : ℝ) * ((C.colorNeighborsOn i x Y).card : ℝ) ≤
        ∑ x' ∈ X, ((C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card : ℝ) := by
  set p := C.minColorDensity i X Y
  set S : ℝ := ∑ x ∈ X, ((C.colorNeighborsOn i x Y).card : ℝ)
  have hS_comm : S = ∑ y ∈ Y, ((C.colorNeighborsOn i y X).card : ℝ) := by
    change (∑ x ∈ X, ((C.colorNeighborsOn i x Y).card : ℝ)) = _
    norm_cast
    exact sum_card_colorNeighborsOn_comm C i X Y
  have hS_ge : p * (X.card : ℝ) * (Y.card : ℝ) ≤ S := by
    have hpt : ∀ x ∈ X, p * (Y.card : ℝ) ≤ ((C.colorNeighborsOn i x Y).card : ℝ) :=
      (C.le_minColorDensity_iff i hX hY).mp le_rfl
    calc
      p * (X.card : ℝ) * (Y.card : ℝ) = ∑ _x ∈ X, (p * (Y.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ X, ((C.colorNeighborsOn i x Y).card : ℝ) := Finset.sum_le_sum hpt
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hCS : S ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((C.colorNeighborsOn i y X).card : ℝ) ^ 2 := by
    rw [hS_comm]
    exact sq_sum_le_card_mul_sum_sq
  have hnested :
      (∑ y ∈ Y, ((C.colorNeighborsOn i y X).card : ℝ) ^ 2) =
        ∑ x ∈ X, ∑ x' ∈ X, ((C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card : ℝ) := by
    norm_cast
    exact (sum_sum_card_colorNeighborsOn_nested C i X Y).symm
  have hYpos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hmul :
      (Y.card : ℝ) * (p * (X.card : ℝ) * S) ≤
        (Y.card : ℝ) *
          ∑ x ∈ X, ∑ x' ∈ X, ((C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card : ℝ) := by
    calc
      (Y.card : ℝ) * (p * (X.card : ℝ) * S) = (p * (X.card : ℝ) * (Y.card : ℝ)) * S := by ring
      _ ≤ S * S := mul_le_mul_of_nonneg_right hS_ge hS_nonneg
      _ = S ^ 2 := (sq S).symm
      _ ≤ (Y.card : ℝ) * ∑ y ∈ Y, ((C.colorNeighborsOn i y X).card : ℝ) ^ 2 := hCS
      _ = (Y.card : ℝ) *
            ∑ x ∈ X, ∑ x' ∈ X,
              ((C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card : ℝ) := by
          rw [hnested]
  have hsum :
      ∑ x ∈ X, (p * (X.card : ℝ) * ((C.colorNeighborsOn i x Y).card : ℝ)) ≤
        ∑ x ∈ X, ∑ x' ∈ X, ((C.colorNeighborsOn i x' (C.colorNeighborsOn i x Y)).card : ℝ) := by
    have hcancel := le_of_mul_le_mul_left hmul hYpos
    simpa [S, Finset.mul_sum] using hcancel
  by_contra! hlt
  exact (Finset.sum_lt_sum_of_nonempty hX hlt).not_ge hsum

/-- **Color-book density-retention regularity step**: given a color-`i` book `(T, P)` and a
nonempty reservoir `X ⊆ P` with positive minimum color-`i` density `p := C.minColorDensity i X P`
into `P`, for every tolerance `ε > 0` there exist a spine extension vertex `x ∈ X` and a
nonempty sub-reservoir `X' ⊆ X` such that `(insert x T, C.colorNeighborsOn i x P)` is a
color-`i` book with spine size `|T| + 1`, page set of size at least `p |P|`, retained reservoir
fraction at least `ε / (1 - p + ε)`, and minimum color-`i` density at least `p - ε`. -/
theorem colorBook_minDensity_increment_step {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (T P X : Finset V)
    (hBook : C.IsColorBook i T P) (hXP : X ⊆ P) (hX : X.Nonempty) (hP : P.Nonempty)
    (hp : 0 < C.minColorDensity i X P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : V) (X' : Finset V),
      let Y' := C.colorNeighborsOn i x P
      x ∈ X ∧ X' ⊆ X ∧ X'.Nonempty ∧ Y'.Nonempty ∧
      C.IsColorBook i (insert x T) Y' ∧
      (insert x T).card = T.card + 1 ∧
      C.minColorDensity i X P * (P.card : ℝ) ≤ (Y'.card : ℝ) ∧
      (ε / (1 - C.minColorDensity i X P + ε)) * (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      C.minColorDensity i X P - ε ≤ C.minColorDensity i X' Y' := by
  classical
  set p := C.minColorDensity i X P
  obtain ⟨x, hxX, hxavg⟩ := exists_vertex_sum_colorNeighborsOn_nested_ge C i X P hX hP
  set Y' := C.colorNeighborsOn i x P
  have hxP : x ∈ P := hXP hxX
  have hY'_card : p * (P.card : ℝ) ≤ (Y'.card : ℝ) :=
    (C.le_minColorDensity_iff i hX hP).mp le_rfl x hxX
  have hY'_pos_real : (0 : ℝ) < (Y'.card : ℝ) :=
    lt_of_lt_of_le (mul_pos hp (Nat.cast_pos.mpr hP.card_pos)) hY'_card
  have hY'_ne : Y'.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hY'_pos_real)
  have hBook' : C.IsColorBook i (insert x T) Y' := hBook.insert_of_mem hxP
  have hxnotT : x ∉ T := Finset.disjoint_right.mp hBook.1 hxP
  have hTcard : (insert x T).card = T.card + 1 := Finset.card_insert_of_notMem hxnotT
  let pred : V → Prop := fun x' ↦
    (p - ε) * (Y'.card : ℝ) ≤ ((C.colorNeighborsOn i x' Y').card : ℝ)
  set X' := X.filter pred
  have hX'sub : X' ⊆ X := Finset.filter_subset _ X
  set Xbad := X.filter fun x' ↦ ¬pred x'
  have hsplit :
      ∑ x' ∈ X, ((C.colorNeighborsOn i x' Y').card : ℝ) =
        (∑ x' ∈ X', ((C.colorNeighborsOn i x' Y').card : ℝ)) +
          ∑ x' ∈ Xbad, ((C.colorNeighborsOn i x' Y').card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not X pred
      (fun x' ↦ ((C.colorNeighborsOn i x' Y').card : ℝ))).symm
  have hcard_split : (X'.card : ℝ) + (Xbad.card : ℝ) = (X.card : ℝ) := by
    have hnat : X'.card + Xbad.card = X.card := by
      simpa [X', Xbad] using Finset.sum_filter_add_sum_filter_not X pred (fun _ ↦ (1 : ℕ))
    exact_mod_cast hnat
  have hgood_ub :
      ∑ x' ∈ X', ((C.colorNeighborsOn i x' Y').card : ℝ) ≤ (X'.card : ℝ) * (Y'.card : ℝ) := by
    calc
      ∑ x' ∈ X', ((C.colorNeighborsOn i x' Y').card : ℝ)
        ≤ ∑ _x' ∈ X', (Y'.card : ℝ) :=
          Finset.sum_le_sum fun x' _ ↦ Nat.cast_le.mpr (C.card_colorNeighborsOn_le i x' Y')
      _ = (X'.card : ℝ) * (Y'.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbad_ub :
      ∑ x' ∈ Xbad, ((C.colorNeighborsOn i x' Y').card : ℝ) ≤
        (Xbad.card : ℝ) * ((p - ε) * (Y'.card : ℝ)) := by
    calc
      ∑ x' ∈ Xbad, ((C.colorNeighborsOn i x' Y').card : ℝ)
        ≤ ∑ _x' ∈ Xbad, ((p - ε) * (Y'.card : ℝ)) :=
          Finset.sum_le_sum fun x' hx' ↦ le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hx').2)
      _ = (Xbad.card : ℝ) * ((p - ε) * (Y'.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmarkov_mul :
      p * (X.card : ℝ) * (Y'.card : ℝ) ≤
        ((X'.card : ℝ) + (Xbad.card : ℝ) * (p - ε)) * (Y'.card : ℝ) := by
    calc
      p * (X.card : ℝ) * (Y'.card : ℝ)
        ≤ ∑ x' ∈ X, ((C.colorNeighborsOn i x' Y').card : ℝ) := hxavg
      _ = (∑ x' ∈ X', ((C.colorNeighborsOn i x' Y').card : ℝ)) +
            ∑ x' ∈ Xbad, ((C.colorNeighborsOn i x' Y').card : ℝ) := hsplit
      _ ≤ (X'.card : ℝ) * (Y'.card : ℝ) + (Xbad.card : ℝ) * ((p - ε) * (Y'.card : ℝ)) :=
            add_le_add hgood_ub hbad_ub
      _ = ((X'.card : ℝ) + (Xbad.card : ℝ) * (p - ε)) * (Y'.card : ℝ) := by ring
  have hmarkov : p * (X.card : ℝ) ≤ (X'.card : ℝ) + (Xbad.card : ℝ) * (p - ε) :=
    le_of_mul_le_mul_right hmarkov_mul hY'_pos_real
  have hbad_eq : (Xbad.card : ℝ) = (X.card : ℝ) - (X'.card : ℝ) := by linarith
  have hlin : ε * (X.card : ℝ) ≤ (X'.card : ℝ) * (1 - p + ε) := by
    rw [hbad_eq] at hmarkov
    linarith
  have hdenom_pos : 0 < 1 - p + ε := by
    have hp1 : p ≤ 1 := C.minColorDensity_le_one i X P
    linarith
  have hX'_card : (ε / (1 - p + ε)) * (X.card : ℝ) ≤ (X'.card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
    exact hlin
  have hX'_ne : X'.Nonempty := by
    have hpos : (0 : ℝ) < (X'.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos hε hdenom_pos) (Nat.cast_pos.mpr hX.card_pos)) hX'_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hdens : p - ε ≤ C.minColorDensity i X' Y' := by
    rw [C.le_minColorDensity_iff i hX'_ne hY'_ne]
    intro x' hx'
    exact (Finset.mem_filter.mp hx').2
  exact ⟨x, X', hxX, hX'sub, hX'_ne, hY'_ne, hBook', hTcard, hY'_card, hX'_card, hdens⟩

/-- Mantel-threshold color book of spine size `2`: whenever `C.minColorDensity i P P > 1 / 2` on a
nonempty reservoir `P`, there exist a 2-vertex spine `T ⊆ P` and a nonempty page set `Q ⊆ P`
forming a color-`i` book with `|Q| ≥ (2 * C.minColorDensity i P P - 1) * |P|`. -/
theorem exists_colorBook_of_colorNeighbors_dense {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    (C : TopEdgeLabeling V κ) (i : κ) (P : Finset V) (hP : P.Nonempty)
    (hp : (1 : ℝ) / 2 < C.minColorDensity i P P) :
    ∃ T Q : Finset V,
      T ⊆ P ∧ Q ⊆ P ∧ T.card = 2 ∧ Q.Nonempty ∧
      C.IsColorBook i T Q ∧
      (2 * C.minColorDensity i P P - 1) * (P.card : ℝ) ≤ (Q.card : ℝ) := by
  set p := C.minColorDensity i P P
  have ⟨x₁, hx₁P⟩ := hP
  set Y₁ := C.colorNeighborsOn i x₁ P
  have hY₁_card : p * (P.card : ℝ) ≤ (Y₁.card : ℝ) :=
    (C.le_minColorDensity_iff i hP hP).mp le_rfl x₁ hx₁P
  have hY₁_ne : Y₁.Nonempty := by
    have hpos : (0 : ℝ) < (Y₁.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hP.card_pos)) hY₁_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨x₂, hx₂Y₁⟩ := hY₁_ne
  have hx₂P : x₂ ∈ P := C.colorNeighborsOn_subset i x₁ P hx₂Y₁
  have hx₂_ne_x₁ : x₂ ≠ x₁ := by
    intro h
    rw [h] at hx₂Y₁
    exact C.not_mem_colorNeighborsOn_self i x₁ P hx₂Y₁
  set Q := C.colorNeighborsOn i x₂ Y₁
  have hBook1 : C.IsColorBook i {x₁} Y₁ :=
    (C.isColorBook_empty_left i P).insert_of_mem hx₁P
  have hBook2 : C.IsColorBook i (insert x₂ {x₁}) Q := hBook1.insert_of_mem hx₂Y₁
  have hQ_eq : Q = Y₁ ∩ C.colorNeighborsOn i x₂ P := by
    ext y
    simp only [Q, Y₁, TopEdgeLabeling.mem_colorNeighborsOn_iff_adj, Finset.mem_inter]
    tauto
  have hY₂_card : p * (P.card : ℝ) ≤ ((C.colorNeighborsOn i x₂ P).card : ℝ) :=
    (C.le_minColorDensity_iff i hP hP).mp le_rfl x₂ hx₂P
  have hunion_le : (Y₁ ∪ C.colorNeighborsOn i x₂ P).card ≤ P.card :=
    Finset.card_le_card (Finset.union_subset (C.colorNeighborsOn_subset i x₁ P)
      (C.colorNeighborsOn_subset i x₂ P))
  have hinc :
      Q.card + (Y₁ ∪ C.colorNeighborsOn i x₂ P).card =
        Y₁.card + (C.colorNeighborsOn i x₂ P).card := by
    rw [hQ_eq]
    exact Finset.card_inter_add_card_union Y₁ (C.colorNeighborsOn i x₂ P)
  have hQ_card : (2 * p - 1) * (P.card : ℝ) ≤ (Q.card : ℝ) := by
    have hincR : (Q.card : ℝ) + ((Y₁ ∪ C.colorNeighborsOn i x₂ P).card : ℝ) =
        (Y₁.card : ℝ) + ((C.colorNeighborsOn i x₂ P).card : ℝ) := by exact_mod_cast hinc
    have hunionR : ((Y₁ ∪ C.colorNeighborsOn i x₂ P).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast hunion_le
    linarith
  have hQ_ne : Q.Nonempty := by
    have hpos : (0 : ℝ) < (Q.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hP.card_pos)) hQ_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨insert x₂ {x₁}, Q, ?_, ?_, ?_, hQ_ne, hBook2, hQ_card⟩
  · exact Finset.insert_subset hx₂P (Finset.singleton_subset_iff.mpr hx₁P)
  · exact (C.colorNeighborsOn_subset i x₂ Y₁).trans (C.colorNeighborsOn_subset i x₁ P)
  · rw [Finset.card_insert_of_notMem (by simp [hx₂_ne_x₁]), Finset.card_singleton]

/-- Concrete non-vacuity witness for `colorBook_minDensity_increment_step` on `Fin 4`: taking the
complete graph `⊤` with `T = {0}` and `X = P = {1, 2, 3}` satisfies every hypothesis with
`minColorDensity = 2 / 3 ∈ (0, 1)`. -/
private theorem exists_colorBook_minDensity_increment_witness :
    ∃ (C : TopEdgeLabeling (Fin 4) Bool) (T P X : Finset (Fin 4)),
      T.card = 1 ∧ P.card = 3 ∧ X ⊆ P ∧ X.Nonempty ∧ P.Nonempty ∧
      C.IsColorBook true T P ∧
      C.minColorDensity true X P = 2 / 3 ∧
      0 < C.minColorDensity true X P := by
  let C : TopEdgeLabeling (Fin 4) Bool := ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  let T : Finset (Fin 4) := {0}
  let P : Finset (Fin 4) := {1, 2, 3}
  have hT : T.card = 1 := by decide
  have hP : P.card = 3 := by decide
  have hPne : P.Nonempty := by decide
  have hBook : C.IsColorBook true T P := by
    rw [ofSimpleGraph_isColorBook_true_iff]
    refine ⟨by decide, by simp [T], fun x hx y hy ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> revert hx hy <;> decide
  have hcard : ∀ x ∈ P, (C.colorNeighborsOn true x P).card = 2 := by
    intro x hx
    fin_cases x <;> revert hx <;> decide
  have hdens : C.minColorDensity true P P = 2 / 3 := by
    have hmul := C.minColorDensity_mul_card true hPne hPne
    have hinf : P.inf' hPne (fun x ↦ (C.colorNeighborsOn true x P).card) = 2 := by
      apply le_antisymm
      · exact (Finset.inf'_le (f := fun x ↦ (C.colorNeighborsOn true x P).card)
          (by decide : (1 : Fin 4) ∈ P)).trans_eq (hcard 1 (by decide))
      · exact Finset.le_inf' hPne _ fun x hx ↦ (hcard x hx).ge
    rw [hinf, hP] at hmul
    push_cast at hmul
    linarith
  exact ⟨C, T, P, P, hT, hP, Finset.Subset.rfl, hPne, hPne, hBook, hdens, by linarith⟩

end ColorBookDensityStep

/-! ### 3. Degree–Density Bridge and Goodman's Triangle Inequality -/

section GoodmanAndDensityBridge

/-- The sum of `true`-color neighborhood sizes over all vertices of `G : SimpleGraph (Fin n)`
equals `2 * G.edgeFinset.card`. -/
theorem ofSimpleGraph_sum_colorNeighborsOn_true_eq_two_mul_edges {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card =
      2 * G.edgeFinset.card := by
  have hdeg : ∀ x : Fin n,
      ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card = G.degree x := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [mem_ofSimpleGraph_colorNeighborsOn_true, SimpleGraph.mem_neighborFinset]
    simp
  simp_rw [hdeg]
  exact G.sum_degrees_eq_twice_card_edges

/-- For `2 ≤ n`, the average normalized `true`-color neighborhood size equals
`injHomDensity (⊤ : SimpleGraph (Fin 2)) G`. -/
theorem ofSimpleGraph_avgColorDensity_true_eq_injHomDensity {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    (∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) /
        (n * (n - 1) : ℝ) =
      injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
  have hsum :
      (∑ x : Fin n, (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ)) =
        2 * (G.edgeFinset.card : ℝ) := by
    norm_cast
    exact ofSimpleGraph_sum_colorNeighborsOn_true_eq_two_mul_edges G
  have hchoose_nat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    rw [Nat.cast_mul, hsub] at h1
    exact_mod_cast h1
  rw [injHomDensity_top_fin_two, Fintype.card_fin, hsum, ← hchoose]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hch_ne : (n.choose 2 : ℝ) ≠ 0 := by
    have hmul_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hn1_pos
    linarith
  field_simp [hch_ne]

/-- For `2 ≤ n`, the average normalized `false`-color neighborhood size equals
`1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G`. -/
theorem ofSimpleGraph_avgColorDensity_false_eq_one_sub {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) :
    (∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card : ℝ) /
        (n * (n - 1) : ℝ) =
      1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
  have hpt : ∀ x : Fin n,
      ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card +
        ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card = n - 1 := by
    intro x
    rw [ofSimpleGraph_colorNeighborsOn_card_add, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  have hsum_nat :
      (∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card) +
        (∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card) =
        n * (n - 1) := by
    rw [← Finset.sum_add_distrib]
    simp [hpt]
  have hsum_real :
      (∑ x : Fin n, (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ)) +
        (∑ x : Fin n, (((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 : ((∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card) +
        (∑ x : Fin n, ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card) : ℝ) =
        ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    rw [Nat.cast_mul, hsub] at h1
    simpa [Nat.cast_sum] using h1
  have hden_ne : ((n : ℝ) * ((n : ℝ) - 1)) ≠ 0 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ne_of_gt (mul_pos (by linarith) (by linarith))
  rw [← ofSimpleGraph_avgColorDensity_true_eq_injHomDensity G hn]
  have hfalse :
      (∑ x : Fin n, (((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card : ℝ)) =
        (n : ℝ) * ((n : ℝ) - 1) -
          ∑ x : Fin n, (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) := by
    linarith
  rw [hfalse, sub_div, div_self hden_ne]

private lemma not_mem_mono_clique_union {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {s : Finset (Fin n)} {x₁ y₁ x₂ y₂ : Fin n}
    (hx₁ : x₁ ∈ s) (hy₁ : y₁ ∈ s) (hadj : G.Adj x₁ y₁)
    (hx₂ : x₂ ∈ s) (hy₂ : y₂ ∈ s) (hne₂ : x₂ ≠ y₂) (hnadj : ¬ G.Adj x₂ y₂) :
    s ∉ G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3 := by
  rw [Finset.mem_union]; push Not
  refine ⟨fun hcl ↦ hnadj ((SimpleGraph.mem_cliqueFinset_iff.mp hcl).1 hx₂ hy₂ hne₂),
    fun hcl ↦ ?_⟩
  have h := (SimpleGraph.mem_cliqueFinset_iff.mp hcl).1 hx₁ hy₁ (G.ne_of_adj hadj)
  rw [SimpleGraph.compl_adj] at h
  exact h.2 hadj

private lemma cherry_fiber_card_two_of_two_true {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {a b c : Fin n}
    (hbc : b ≠ c) (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : ¬ G.Adj b c) :
    ((Finset.univ.sigma fun v : Fin n ↦
        ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ) ×ˢ
          ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ)).filter
      (fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) = {a, b, c})).card = 2 := by
  let B := Finset.univ.sigma fun v : Fin n ↦
    ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ) ×ˢ
      ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ)
  have hpair :
      B.filter (fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) = {a, b, c}) =
        {(⟨b, (a, c)⟩ : (_v : Fin n) × (Fin n × Fin n)), ⟨c, (a, b)⟩} := by
    ext ⟨v, u, w⟩
    simp only [B, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_product, mem_ofSimpleGraph_colorNeighborsOn_true,
      mem_ofSimpleGraph_colorNeighborsOn_false, SimpleGraph.compl_adj, Finset.mem_insert,
      Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hvu, hvw_ne, hvw_not⟩, heq⟩
      have hv_mem : v ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      have hu_mem : u ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      have hw_mem : w ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem hu_mem hw_mem
      have hvu_ne : v ≠ u := G.ne_of_adj hvu
      rcases hv_mem with rfl | rfl | rfl
      · rcases hw_mem with rfl | rfl | rfl
        · exact (hvw_ne rfl).elim
        · exact (hvw_not h1).elim
        · exact (hvw_not h2).elim
      · left
        refine ⟨rfl, ?_, ?_⟩
        · rcases hu_mem with rfl | rfl | rfl
          · rfl
          · exact (hvu_ne rfl).elim
          · exact (h3 hvu).elim
        · rcases hw_mem with rfl | rfl | rfl
          · exact (hvw_not h1.symm).elim
          · exact (hvw_ne rfl).elim
          · rfl
      · right
        refine ⟨rfl, ?_, ?_⟩
        · rcases hu_mem with rfl | rfl | rfl
          · rfl
          · exact (h3 hvu.symm).elim
          · exact (hvu_ne rfl).elim
        · rcases hw_mem with rfl | rfl | rfl
          · exact (hvw_not h2.symm).elim
          · rfl
          · exact (hvw_ne rfl).elim
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · refine ⟨⟨h1.symm, hbc, h3⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨h2.symm, hbc.symm, fun h ↦ h3 h.symm⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hpair, Finset.card_pair]
  intro h
  exact hbc (by simpa using congrArg Sigma.fst h)

private lemma cherry_fiber_card_two_of_one_true {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ¬ G.Adj a b) (h2 : ¬ G.Adj a c) (h3 : G.Adj b c) :
    ((Finset.univ.sigma fun v : Fin n ↦
        ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ) ×ˢ
          ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ)).filter
      (fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) = {a, b, c})).card = 2 := by
  let B := Finset.univ.sigma fun v : Fin n ↦
    ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ) ×ˢ
      ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ)
  have hpair :
      B.filter (fun x ↦ ({x.1, x.2.1, x.2.2} : Finset (Fin n)) = {a, b, c}) =
        {(⟨b, (c, a)⟩ : (_v : Fin n) × (Fin n × Fin n)), ⟨c, (b, a)⟩} := by
    ext ⟨v, u, w⟩
    simp only [B, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_product, mem_ofSimpleGraph_colorNeighborsOn_true,
      mem_ofSimpleGraph_colorNeighborsOn_false, SimpleGraph.compl_adj, Finset.mem_insert,
      Finset.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hvu, hvw_ne, hvw_not⟩, heq⟩
      have hv_mem : v ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      have hu_mem : u ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      have hw_mem : w ∈ ({a, b, c} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem hu_mem hw_mem
      have hvu_ne : v ≠ u := G.ne_of_adj hvu
      rcases hv_mem with rfl | rfl | rfl
      · rcases hu_mem with rfl | rfl | rfl
        · exact (hvu_ne rfl).elim
        · exact (h1 hvu).elim
        · exact (h2 hvu).elim
      · left
        refine ⟨rfl, ?_, ?_⟩
        · rcases hu_mem with rfl | rfl | rfl
          · exact (h1 hvu.symm).elim
          · exact (hvu_ne rfl).elim
          · rfl
        · rcases hw_mem with rfl | rfl | rfl
          · rfl
          · exact (hvw_ne rfl).elim
          · exact (hvw_not h3).elim
      · right
        refine ⟨rfl, ?_, ?_⟩
        · rcases hu_mem with rfl | rfl | rfl
          · exact (h2 hvu.symm).elim
          · rfl
          · exact (hvu_ne rfl).elim
        · rcases hw_mem with rfl | rfl | rfl
          · rfl
          · exact (hvw_not h3.symm).elim
          · exact (hvw_ne rfl).elim
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · refine ⟨⟨h3, hab.symm, fun h ↦ h1 h.symm⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · refine ⟨⟨h3.symm, hac.symm, fun h ↦ h2 h.symm⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hpair, Finset.card_pair]
  intro h
  exact hbc (by simpa using congrArg Sigma.fst h)

/-- **Goodman's exact two-coloring identity**: twice the number of monochromatic triangles plus
the number of bichromatic cherries equals `2 * n.choose 3`. -/
theorem twoColoring_goodman_exact_identity {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    2 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) +
      ∑ v : Fin n, ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ).card *
        ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ).card =
      2 * n.choose 3 := by
  let B := Finset.univ.sigma fun v : Fin n ↦
    ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ) ×ˢ
      ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ)
  let T := (Finset.univ : Finset (Fin n)).powersetCard 3
  let φ : ((_v : Fin n) × (Fin n × Fin n)) → Finset (Fin n) := fun x ↦ {x.1, x.2.1, x.2.2}
  have hB_card : B.card = ∑ v : Fin n,
      ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ).card *
        ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ).card := by
    simp [B, Finset.card_sigma, Finset.card_product]
  have hmaps : ∀ x ∈ B, φ x ∈ T := by
    rintro ⟨v, u, w⟩ hx
    simp only [B, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      mem_ofSimpleGraph_colorNeighborsOn_true, mem_ofSimpleGraph_colorNeighborsOn_false,
      SimpleGraph.compl_adj] at hx
    rcases hx with ⟨hvu, hvw_ne, hvw_not⟩
    have huw_ne : u ≠ w := fun h ↦ hvw_not (h ▸ hvu)
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      simp [φ, Finset.card_insert_of_notMem, G.ne_of_adj hvu, hvw_ne, huw_ne]⟩
  have hmono_disj : Disjoint (G.cliqueFinset 3) (Gᶜ.cliqueFinset 3) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs1 hs2
    obtain ⟨a, b, c, hab, -, -, rfl⟩ := Finset.card_eq_three.mp hs1.2
    have h1 : G.Adj a b := hs1.1 (by simp) (by simp) hab
    have h2 : Gᶜ.Adj a b := hs2.1 (by simp) (by simp) hab
    rw [SimpleGraph.compl_adj] at h2
    exact h2.2 h1
  have hmono_sub : G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3 ⊆ T := by
    intro s hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.mp hs with h | h <;>
      exact (SimpleGraph.mem_cliqueFinset_iff.mp h).2
  have hfiber : ∀ s ∈ T,
      (B.filter fun x ↦ φ x = s).card =
        if s ∈ G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3 then 0 else 2 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
      Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    have hba : ({b, a, c} : Finset (Fin n)) = {a, b, c} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hca : ({c, a, b} : Finset (Fin n)) = {a, b, c} := by
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
    · have hcl : ({a, b, c} : Finset (Fin n)) ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨?_, by simp [Finset.card_insert_of_notMem, hab, hac, hbc]⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
            exact h3 | exact h3.symm
      simp only [Finset.mem_union_left _ hcl, ↓reduceIte, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨v, u, w⟩ hx heq
      simp only [B, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        mem_ofSimpleGraph_colorNeighborsOn_true, mem_ofSimpleGraph_colorNeighborsOn_false,
        SimpleGraph.compl_adj] at hx
      exact hx.2.2 ((SimpleGraph.mem_cliqueFinset_iff.mp hcl).1
        (by rw [← heq]; simp [φ]) (by rw [← heq]; simp [φ]) hx.2.1)
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h1 (by simp) (by simp) hbc h3
      simp only [hnot, ↓reduceIte]
      exact cherry_fiber_card_two_of_two_true G hbc h1 h2 h3
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h1 (by simp) (by simp) hac h2
      simp only [hnot, ↓reduceIte]
      rw [← hba]
      exact cherry_fiber_card_two_of_two_true G hac h1.symm h3 h2
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h1 (by simp) (by simp) hac h2
      simp only [hnot, ↓reduceIte]
      rw [← hca]
      exact cherry_fiber_card_two_of_one_true G hac.symm hbc.symm hab
        (fun h ↦ h2 h.symm) (fun h ↦ h3 h.symm) h1
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h2 (by simp) (by simp) hab h1
      simp only [hnot, ↓reduceIte]
      rw [← hca]
      exact cherry_fiber_card_two_of_two_true G hab h2.symm h3.symm h1
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h2 (by simp) (by simp) hab h1
      simp only [hnot, ↓reduceIte]
      rw [← hba]
      exact cherry_fiber_card_two_of_one_true G hab.symm hbc hac (fun h ↦ h1 h.symm) h3 h2
    · have hnot := not_mem_mono_clique_union G (s := {a, b, c})
        (by simp) (by simp) h3 (by simp) (by simp) hab h1
      simp only [hnot, ↓reduceIte]
      exact cherry_fiber_card_two_of_one_true G hab hac hbc h1 h2 h3
    · have hcl : ({a, b, c} : Finset (Fin n)) ∈ Gᶜ.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff]
        refine ⟨?_, by simp [Finset.card_insert_of_notMem, hab, hac, hbc]⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rw [SimpleGraph.compl_adj]
        refine ⟨hxy, ?_⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hxy rfl).elim | exact h1 | exact fun h ↦ h1 h.symm | exact h2 |
            exact fun h ↦ h2 h.symm | exact h3 | exact fun h ↦ h3 h.symm
      simp only [Finset.mem_union_right _ hcl, ↓reduceIte, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro ⟨v, u, w⟩ hx heq
      simp only [B, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        mem_ofSimpleGraph_colorNeighborsOn_true, mem_ofSimpleGraph_colorNeighborsOn_false,
        SimpleGraph.compl_adj] at hx
      have hc := (SimpleGraph.mem_cliqueFinset_iff.mp hcl).1
        (by rw [← heq]; simp [φ]) (by rw [← heq]; simp [φ]) (G.ne_of_adj hx.1)
      rw [SimpleGraph.compl_adj] at hc
      exact hc.2 hx.1
  have hfib_sum : B.card = ∑ s ∈ T, (B.filter fun x ↦ φ x = s).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hsum_eval :
      ∑ s ∈ T, (B.filter fun x ↦ φ x = s).card =
        2 * (T.card - (G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3).card) := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hsdiff : (T.filter fun s ↦ s ∉ G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3) =
        T \ (G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3) := by
      ext s; simp [Finset.mem_sdiff]
    rw [hsdiff, Finset.card_sdiff_of_subset hmono_sub]
  have hT_card : T.card = n.choose 3 := by simp [T, Finset.card_powersetCard]
  have hunion_card :
      (G.cliqueFinset 3 ∪ Gᶜ.cliqueFinset 3).card =
        (G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card :=
    Finset.card_union_of_disjoint hmono_disj
  have hle : (G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card ≤ n.choose 3 := by
    rw [← hunion_card, ← hT_card]
    exact Finset.card_le_card hmono_sub
  rw [← hB_card, hfib_sum, hsum_eval, hT_card, hunion_card]
  omega

/-- **Goodman's monochromatic triangle density inequality**: for any `G : SimpleGraph (Fin n)`
with `3 ≤ n` and `p := injHomDensity (⊤ : SimpleGraph (Fin 2)) G`,
`1 - 3 * ((n - 1) / (n - 2)) * p * (1 - p) ≤ injHomDensity K₃ G + injHomDensity K₃ Gᶜ`. -/
theorem twoColoring_goodman_triangle_bound {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) :
    1 - 3 * ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) *
      (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
        (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) ≤
      injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
        injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ := by
  classical
  set d : Fin n → ℝ := fun v ↦
    (((ofSimpleGraph G).colorNeighborsOn true v Finset.univ).card : ℝ)
  set p := injHomDensity (⊤ : SimpleGraph (Fin 2)) G
  have hfalse_eq : ∀ v : Fin n,
      (((ofSimpleGraph G).colorNeighborsOn false v Finset.univ).card : ℝ) =
        ((n - 1 : ℕ) : ℝ) - d v := by
    intro v
    have hadd := ofSimpleGraph_colorNeighborsOn_card_add G v Finset.univ
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hadd
    have haddR : (((ofSimpleGraph G).colorNeighborsOn true v Finset.univ).card : ℝ) +
        (((ofSimpleGraph G).colorNeighborsOn false v Finset.univ).card : ℝ) =
        ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hadd
    change d v + _ = _ at haddR
    linarith
  have hsum_d : ∑ v : Fin n, d v = p * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have havg := ofSimpleGraph_avgColorDensity_true_eq_injHomDensity G (by omega)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hden_ne : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := ne_of_gt (mul_pos hn_pos hn1_pos)
    have h1 : (∑ v : Fin n, d v) / ((n : ℝ) * ((n : ℝ) - 1)) = p := by
      simpa [d, p] using havg
    rw [div_eq_iff hden_ne] at h1
    rw [hsub]
    linarith
  have hCS : (∑ v : Fin n, d v) ^ 2 ≤ (n : ℝ) * ∑ v : Fin n, (d v) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := d))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcherries_ub :
      ∑ v : Fin n, d v * (((n - 1 : ℕ) : ℝ) - d v) ≤
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (p * (1 - p)) := by
    have hrewrite :
        ∑ v : Fin n, d v * (((n - 1 : ℕ) : ℝ) - d v) =
          ((n - 1 : ℕ) : ℝ) * (∑ v : Fin n, d v) - ∑ v : Fin n, (d v) ^ 2 := by
      have hterm : ∀ v : Fin n, d v * (((n - 1 : ℕ) : ℝ) - d v) =
          ((n - 1 : ℕ) : ℝ) * d v - (d v) ^ 2 := fun v ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsq_ge : (∑ v : Fin n, d v) ^ 2 / (n : ℝ) ≤ ∑ v : Fin n, (d v) ^ 2 := by
      rw [div_le_iff₀ hn_pos, mul_comm]
      exact hCS
    have hcalc :
        ((n - 1 : ℕ) : ℝ) * (∑ v : Fin n, d v) - (∑ v : Fin n, d v) ^ 2 / (n : ℝ) =
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (p * (1 - p)) := by
      rw [hsum_d]
      field_simp [ne_of_gt hn_pos]
    linarith
  have hgoodR :
      2 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) +
        ∑ v : Fin n, d v * (((n - 1 : ℕ) : ℝ) - d v) =
        2 * (n.choose 3 : ℝ) := by
    have hnat := twoColoring_goodman_exact_identity G
    have hcast :
        (2 * ((G.cliqueFinset 3).card + (Gᶜ.cliqueFinset 3).card) +
          ∑ v : Fin n, ((ofSimpleGraph G).colorNeighborsOn true v Finset.univ).card *
            ((ofSimpleGraph G).colorNeighborsOn false v Finset.univ).card : ℝ) =
          (2 * n.choose 3 : ℝ) := by exact_mod_cast hnat
    simpa [d, hfalse_eq] using hcast
  have hchoose3_nat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hstep : n.choose 3 * 3 = n.choose 2 * (n - 2) := Nat.choose_succ_right_eq n 2
    have htwo : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    calc
      6 * n.choose 3 = 2 * (n.choose 3 * 3) := by ring
      _ = 2 * (n.choose 2 * (n - 2)) := by rw [hstep]
      _ = (2 * n.choose 2) * (n - 2) := by ring
      _ = n * (n - 1) * (n - 2) := by rw [htwo]
  have hchoose3 : 6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast hchoose3_nat
  have hchoose3_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) :=
      mul_pos (mul_pos hn_pos hn1_pos) hn2_pos
    linarith
  have htri_lower :
      2 * (n.choose 3 : ℝ) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (p * (1 - p)) ≤
        2 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) := by
    linarith
  rw [injHomDensity_top_fin_three, injHomDensity_top_fin_three, Fintype.card_fin]
  have hdiv :
      (2 * (n.choose 3 : ℝ) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (p * (1 - p))) /
          (2 * (n.choose 3 : ℝ)) ≤
        ((G.cliqueFinset 3).card : ℝ) / (n.choose 3 : ℝ) +
          ((Gᶜ.cliqueFinset 3).card : ℝ) / (n.choose 3 : ℝ) := by
    have h2ch_pos : (0 : ℝ) < 2 * (n.choose 3 : ℝ) := by positivity
    rw [div_le_iff₀ h2ch_pos]
    have hrhs :
        (((G.cliqueFinset 3).card : ℝ) / (n.choose 3 : ℝ) +
          ((Gᶜ.cliqueFinset 3).card : ℝ) / (n.choose 3 : ℝ)) * (2 * (n.choose 3 : ℝ)) =
          2 * (((G.cliqueFinset 3).card : ℝ) + ((Gᶜ.cliqueFinset 3).card : ℝ)) := by
      field_simp [ne_of_gt hchoose3_pos]
    linarith
  have hlhs_eq :
      (2 * (n.choose 3 : ℝ) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 * (p * (1 - p))) /
          (2 * (n.choose 3 : ℝ)) =
        1 - 3 * ((n - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ) * (p * (1 - p)) := by
    have hch_eq : (n.choose 3 : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) / 6 := by linarith
    rw [hch_eq]
    field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos, ne_of_gt hn2_pos]
    ring
  linarith

/-- Sharpness witness for `twoColoring_goodman_triangle_bound` on `Fin 5`: the 5-cycle `C₅`
satisfies `injHomDensity K₂ C₅ = 1 / 2`, zero monochromatic triangle density in `C₅` and `C₅ᶜ`,
and exact equality `0 = 0` in Goodman's bound. -/
theorem exists_twoColoring_goodman_sharp_fin_five :
    ∃ G : SimpleGraph (Fin 5),
      injHomDensity (⊤ : SimpleGraph (Fin 2)) G = 1 / 2 ∧
      injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
        injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ = 0 ∧
      1 - 3 * ((5 - 1 : ℕ) : ℝ) / ((5 - 2 : ℕ) : ℝ) *
        (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
          (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) = 0 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5
  have hedge : G.edgeFinset.card = 5 := by decide
  have hcl : (G.cliqueFinset 3).card = 0 := by decide
  have hclc : (Gᶜ.cliqueFinset 3).card = 0 := by decide
  have hp : injHomDensity (⊤ : SimpleGraph (Fin 2)) G = 1 / 2 := by
    rw [injHomDensity_top_fin_two, Fintype.card_fin, hedge]
    norm_num [Nat.choose]
  have htri : injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
      injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ = 0 := by
    rw [injHomDensity_top_fin_three, injHomDensity_top_fin_three, Fintype.card_fin, hcl, hclc]
    norm_num
  refine ⟨G, hp, htri, ?_⟩
  rw [hp]
  norm_num

end GoodmanAndDensityBridge

/-! ### 4. Exchangeable Graph Law Sampling Transfer -/

section ProbabilisticTransfer

private lemma exists_measure_singleton_ne_zero_and_le {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    ∃ a : α, μ {a} ≠ 0 ∧ ∫ x, f x ∂μ ≤ f a := by
  classical
  have := Fintype.ofFinite α
  have hint : ∫ x, f x ∂μ = ∑ x : α, (μ {x}).toReal * f x := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [measureReal_def, smul_eq_mul]
  have hmass : ∑ x : α, (μ {x}).toReal = 1 := by
    have huniv : (∑ x : α, μ {x}) = μ Set.univ := by
      simp [sum_measure_singleton]
    rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x}), huniv, measure_univ,
      ENNReal.toReal_one]
  by_contra! hlt
  set S : Finset α := Finset.univ.filter fun a ↦ μ {a} ≠ 0
  have hmassS : ∑ a ∈ S, (μ {a}).toReal = 1 := by
    rw [← hmass]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    have hzero : μ {a} = 0 := by simpa [S] using ha
    simp [hzero]
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hmassS
    norm_num at hmassS
  have hintS : ∫ x, f x ∂μ = ∑ a ∈ S, (μ {a}).toReal * f a := by
    rw [hint]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    have hzero : μ {a} = 0 := by simpa [S] using ha
    simp [hzero]
  have hstrict :
      ∑ a ∈ S, (μ {a}).toReal * f a < ∑ a ∈ S, (μ {a}).toReal * (∫ x, f x ∂μ) := by
    refine Finset.sum_lt_sum_of_nonempty hSne fun a ha ↦ ?_
    have hne : μ {a} ≠ 0 := (Finset.mem_filter.mp ha).2
    have hpos : 0 < (μ {a}).toReal := ENNReal.toReal_pos hne (measure_ne_top μ {a})
    exact mul_lt_mul_of_pos_left (hlt a hne) hpos
  rw [← Finset.sum_mul, hmassS, one_mul, ← hintS] at hstrict
  exact lt_irrefl _ hstrict

/-- Exact injective homomorphism density expectation and `O(k² / m)` ordinary homomorphism density
approximation for a level-`m` finite sample from an exchangeable graph law `L`. -/
theorem finiteSample_homDensity_expectation (L : ExchangeableGraphLaw) {k m : ℕ}
    (F : SimpleGraph (Fin k)) (hkm : k ≤ m) (hm : 0 < m) :
    (∫ G, injHomDensity F G ∂L.law m = L.upperMass F) ∧
      |(∫ G, homDensityFin F G ∂L.law m) - L.upperMass F| ≤ (k.choose 2 : ℝ) / m :=
  ⟨L.integral_injHomDensity_law F hkm, L.abs_integral_homDensityFin_law_sub_upperMass_le F hm⟩

/-- Expected normalized `true`- and `false`-color neighborhood averages under `L.law m` equal
`L.upperMass K₂` and `1 - L.upperMass K₂`, respectively, for `2 ≤ m`. -/
theorem finiteSample_avgColorNeighbors_expectation (L : ExchangeableGraphLaw)
    {m : ℕ} (hm : 2 ≤ m) :
    (∫ G : SimpleGraph (Fin m),
        (let _ := Classical.decRel G.Adj;
          (∑ x : Fin m, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) /
            (m * (m - 1) : ℝ)) ∂L.law m = L.upperMass (⊤ : SimpleGraph (Fin 2))) ∧
      (∫ G : SimpleGraph (Fin m),
        (let _ := Classical.decRel G.Adj;
          (∑ x : Fin m, ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card : ℝ) /
            (m * (m - 1) : ℝ)) ∂L.law m = 1 - L.upperMass (⊤ : SimpleGraph (Fin 2))) := by
  constructor
  · have hcongr :
        (fun G : SimpleGraph (Fin m) ↦
          let _ := Classical.decRel G.Adj;
          (∑ x : Fin m, ((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) /
            (m * (m - 1) : ℝ)) =
          fun G ↦ injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
      funext G
      let _ := Classical.decRel G.Adj
      exact ofSimpleGraph_avgColorDensity_true_eq_injHomDensity G hm
    rw [hcongr]
    exact L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) hm
  · have hcongr :
        (fun G : SimpleGraph (Fin m) ↦
          let _ := Classical.decRel G.Adj;
          (∑ x : Fin m, ((ofSimpleGraph G).colorNeighborsOn false x Finset.univ).card : ℝ) /
            (m * (m - 1) : ℝ)) =
          fun G ↦ 1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G := by
      funext G
      let _ := Classical.decRel G.Adj
      exact ofSimpleGraph_avgColorDensity_false_eq_one_sub G hm
    rw [hcongr, integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) hm]
    simp

/-- First-moment transfer from an exchangeable graph law to color neighborhoods: for `2 ≤ m`,
some graph `G` in the support of `L.law m` and vertex `x : Fin m` have at least
`L.upperMass K₂ * (m - 1)` color-`true` neighbors. -/
theorem exists_sample_large_colorNeighborsOn_of_exchangeableLaw (L : ExchangeableGraphLaw)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (G : SimpleGraph (Fin m)) (x : Fin m),
      L.law m {G} ≠ 0 ∧
      ∀ [DecidableRel G.Adj],
        L.upperMass (⊤ : SimpleGraph (Fin 2)) * ((m - 1 : ℕ) : ℝ) ≤
          (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) := by
  classical
  obtain ⟨G, hGsupp, hGge⟩ := exists_measure_singleton_ne_zero_and_le (L.law m)
    (fun G : SimpleGraph (Fin m) ↦ injHomDensity (⊤ : SimpleGraph (Fin 2)) G)
  rw [L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) hm] at hGge
  have havg := ofSimpleGraph_avgColorDensity_true_eq_injHomDensity G hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hm_pos hm1_pos
  rw [← havg, le_div_iff₀ hden_pos] at hGge
  have hsum :
      ∑ _x : Fin m, (L.upperMass (⊤ : SimpleGraph (Fin 2)) * ((m - 1 : ℕ) : ℝ)) ≤
        ∑ x : Fin m, (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsub]
    linarith
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hex : ∃ x ∈ (Finset.univ : Finset (Fin m)),
      L.upperMass (⊤ : SimpleGraph (Fin 2)) * ((m - 1 : ℕ) : ℝ) ≤
        (((ofSimpleGraph G).colorNeighborsOn true x Finset.univ).card : ℝ) := by
    by_contra! hlt
    exact (Finset.sum_lt_sum_of_nonempty huniv hlt).not_ge hsum
  obtain ⟨x, -, hx⟩ := hex
  refine ⟨G, x, hGsupp, ?_⟩
  intro inst
  rw [ofSimpleGraph_congr_decidable G inst (Classical.decRel G.Adj)]
  exact hx

/-- Probabilistic color-book transfer from an exchangeable graph law: whenever `2 ≤ m` and
`0 < L.upperMass K₂`, there exist a graph `G` in the support of `L.law m`, a vertex `x : Fin m`,
and a nonempty page set `P` forming a `true`-color book `({x}, P)` with
`L.upperMass K₂ * (m - 1) ≤ |P|`. -/
theorem exists_sample_colorBook_of_exchangeableLaw (L : ExchangeableGraphLaw)
    {m : ℕ} (hm : 2 ≤ m) (hpos : 0 < L.upperMass (⊤ : SimpleGraph (Fin 2))) :
    ∃ (G : SimpleGraph (Fin m)) (x : Fin m) (P : Finset (Fin m)),
      L.law m {G} ≠ 0 ∧ P.Nonempty ∧
      (∀ [DecidableRel G.Adj], (ofSimpleGraph G).IsColorBook true {x} P) ∧
      L.upperMass (⊤ : SimpleGraph (Fin 2)) * ((m - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) := by
  classical
  obtain ⟨G, x, hGsupp, hx⟩ := exists_sample_large_colorNeighborsOn_of_exchangeableLaw L hm
  set P := (ofSimpleGraph G).colorNeighborsOn true x Finset.univ
  have hP_card : L.upperMass (⊤ : SimpleGraph (Fin 2)) * ((m - 1 : ℕ) : ℝ) ≤ (P.card : ℝ) := hx
  have hP_ne : P.Nonempty := by
    have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (mul_pos hpos hm1) hP_card
    exact Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  have hbook : (ofSimpleGraph G).IsColorBook true {x} P :=
    ((ofSimpleGraph G).isColorBook_empty_left true Finset.univ).insert_of_mem (Finset.mem_univ x)
  refine ⟨G, x, P, hGsupp, hP_ne, ?_, hP_card⟩
  intro inst
  rw [ofSimpleGraph_congr_decidable G inst (Classical.decRel G.Adj)]
  exact hbook

/-- Probabilistic transfer of Goodman's inequality to an exchangeable graph law: for `3 ≤ m`,
there exists a graph `G` in the support of `L.law m` whose monochromatic triangle density
`injHomDensity K₃ G + injHomDensity K₃ Gᶜ` is at least
`1 - 3 * ((m - 1) / (m - 2)) * L.upperMass K₂ * (1 - L.upperMass K₂)`. -/
theorem exists_sample_goodman_monochromatic_triangles_of_exchangeableLaw
    (L : ExchangeableGraphLaw) {m : ℕ} (hm : 3 ≤ m) :
    ∃ G : SimpleGraph (Fin m),
      L.law m {G} ≠ 0 ∧
      1 - 3 * ((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) *
        (L.upperMass (⊤ : SimpleGraph (Fin 2)) *
          (1 - L.upperMass (⊤ : SimpleGraph (Fin 2)))) ≤
        injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
          injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ := by
  set p := L.upperMass (⊤ : SimpleGraph (Fin 2))
  set c : ℝ := 3 * ((m - 1 : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hE_p : ∫ G, injHomDensity (⊤ : SimpleGraph (Fin 2)) G ∂L.law m = p :=
    L.integral_injHomDensity_law (⊤ : SimpleGraph (Fin 2)) (by omega)
  have hconcave :
      ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
          (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) ∂L.law m ≤ p * (1 - p) := by
    have hpt : ∀ G : SimpleGraph (Fin m),
        injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
            (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G) ≤
          p * (1 - p) + (1 - 2 * p) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G - p) := by
      intro G
      nlinarith [sq_nonneg (injHomDensity (⊤ : SimpleGraph (Fin 2)) G - p)]
    calc
      ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
          (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) ∂L.law m
        ≤ ∫ G, (p * (1 - p) +
            (1 - 2 * p) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G - p)) ∂L.law m :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (∫ _G, (p * (1 - p)) ∂L.law m) +
            ∫ G, ((1 - 2 * p) * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G - p)) ∂L.law m :=
          integral_add Integrable.of_finite Integrable.of_finite
      _ = p * (1 - p) +
            (1 - 2 * p) * ((∫ G, injHomDensity (⊤ : SimpleGraph (Fin 2)) G ∂L.law m) -
              ∫ _G, p ∂L.law m) := by
          rw [integral_const_mul (1 - 2 * p),
            integral_sub Integrable.of_finite Integrable.of_finite, integral_const]
          simp
      _ = p * (1 - p) := by
          rw [hE_p, integral_const]
          simp
  have hE_goodman :
      1 - c * (p * (1 - p)) ≤
        ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
          injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ) ∂L.law m := by
    have hmono :
        ∫ G, (1 - c * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
            (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G))) ∂L.law m ≤
          ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 3)) G +
            injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ) ∂L.law m :=
      integral_mono Integrable.of_finite Integrable.of_finite fun G ↦
        twoColoring_goodman_triangle_bound hm G
    have hlin :
        ∫ G, (1 - c * (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
            (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G))) ∂L.law m =
          1 - c * ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
            (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) ∂L.law m := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul c,
        integral_const]
      simp
    rw [hlin] at hmono
    have hmul : c * ∫ G, (injHomDensity (⊤ : SimpleGraph (Fin 2)) G *
        (1 - injHomDensity (⊤ : SimpleGraph (Fin 2)) G)) ∂L.law m ≤ c * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_left hconcave hc_nonneg
    linarith
  obtain ⟨G, hGsupp, hGge⟩ := exists_measure_singleton_ne_zero_and_le (L.law m)
    (fun G : SimpleGraph (Fin m) ↦
      injHomDensity (⊤ : SimpleGraph (Fin 3)) G + injHomDensity (⊤ : SimpleGraph (Fin 3)) Gᶜ)
  exact ⟨G, hGsupp, hE_goodman.trans hGge⟩

end ProbabilisticTransfer

end PaperLib.Combinatorics.ExchangeableArrayInterop
