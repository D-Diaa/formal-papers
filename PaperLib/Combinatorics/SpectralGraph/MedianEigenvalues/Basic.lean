module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import Mathlib.Order.Interval.Finset.Fin

/-!
# Median Eigenvalues of Finite Simple Graphs

This module develops the zero-indexed median indices `PaperLib.SimpleGraph.upperMedianIndex` and
`PaperLib.SimpleGraph.lowerMedianIndex`, the upper and lower median adjacency eigenvalues
`PaperLib.SimpleGraph.upperMedianEigenvalue` and `PaperLib.SimpleGraph.lowerMedianEigenvalue` of
nonempty finite simple graphs, their behavior under parity, `Fin.rev` order reversal, graph
isomorphisms, and bipartite spectral symmetry, spectral-radius and maximum-degree bounds, spectral
tail-counting (quantile) characterizations, and concrete benchmark evaluations on `⊥`,
`⊤ : SimpleGraph (Fin 2)` ($K_2$), and `⊤ : SimpleGraph (Fin 3)` ($K_3$).

## Main declarations

- **Median indices**: `PaperLib.SimpleGraph.upperMedianIndex`,
  `PaperLib.SimpleGraph.lowerMedianIndex`, `PaperLib.SimpleGraph.upperMedianIndex_def`,
  `PaperLib.SimpleGraph.lowerMedianIndex_def`, `PaperLib.SimpleGraph.val_upperMedianIndex`,
  `PaperLib.SimpleGraph.val_lowerMedianIndex`,
  `PaperLib.SimpleGraph.val_upperMedianIndex_add_one`,
  `PaperLib.SimpleGraph.val_lowerMedianIndex_add_one`,
  `PaperLib.SimpleGraph.upperMedianIndex_le_lowerMedianIndex`,
  `PaperLib.SimpleGraph.upperMedianIndex_eq_lowerMedianIndex_iff`,
  `PaperLib.SimpleGraph.upperMedianIndex_lt_lowerMedianIndex_iff`,
  `PaperLib.SimpleGraph.rev_upperMedianIndex`, `PaperLib.SimpleGraph.rev_lowerMedianIndex`,
  `PaperLib.SimpleGraph.two_mul_val_upperMedianIndex_lt`,
  `PaperLib.SimpleGraph.card_le_two_mul_val_upperMedianIndex_add_one`,
  `PaperLib.SimpleGraph.card_le_two_mul_sub_val_lowerMedianIndex`.
- **Median eigenvalues, symmetry, and degree bounds**:
  `PaperLib.SimpleGraph.upperMedianEigenvalue`, `PaperLib.SimpleGraph.lowerMedianEigenvalue`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_def`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_def`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_congr_decidable`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_congr_decidable`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_le_upperMedianEigenvalue`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_eq_lowerMedianEigenvalue_of_odd`,
  `PaperLib.SimpleGraph.Iso.upperMedianEigenvalue_eq`,
  `PaperLib.SimpleGraph.Iso.lowerMedianEigenvalue_eq`,
  `PaperLib.SimpleGraph.IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue`,
  `PaperLib.SimpleGraph.IsBipartite.upperMedianEigenvalue_eq_neg_lowerMedianEigenvalue`,
  `PaperLib.SimpleGraph.IsBipartite.upperMedianEigenvalue_nonneg`,
  `PaperLib.SimpleGraph.IsBipartite.lowerMedianEigenvalue_nonpos`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_adjSpectralRadius`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_adjSpectralRadius`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_maxDegree`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_maxDegree`,
  `PaperLib.SimpleGraph.abs_upperMedianEigenvalue_le_of_maxDegree_le`,
  `PaperLib.SimpleGraph.abs_lowerMedianEigenvalue_le_of_maxDegree_le`.
- **Spectral tail-counting (quantile) characterizations**:
  `PaperLib.SimpleGraph.upperMedianEigenvalue_le_adjEigenvalues`,
  `PaperLib.SimpleGraph.adjEigenvalues_le_lowerMedianEigenvalue`,
  `PaperLib.SimpleGraph.lt_adjEigenvalues_of_lt_upperMedianEigenvalue`,
  `PaperLib.SimpleGraph.adjEigenvalues_lt_of_lowerMedianEigenvalue_lt`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_le_iff_card_filter_lt`,
  `PaperLib.SimpleGraph.lt_upperMedianEigenvalue_iff_le_card_filter`,
  `PaperLib.SimpleGraph.le_lowerMedianEigenvalue_iff_card_filter_lt`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_lt_iff_le_card_filter`.
- **Concrete benchmark witnesses**:
  `PaperLib.SimpleGraph.upperMedianEigenvalue_bot`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_bot`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_top_fin_two`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_top_fin_two`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_lt_upperMedianEigenvalue_top_fin_two`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_top_fin_three`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_top_fin_three`,
  `PaperLib.SimpleGraph.upperMedianEigenvalue_top_fin_three_lt_zero`,
  `PaperLib.SimpleGraph.lowerMedianEigenvalue_ne_neg_upperMedianEigenvalue_top_fin_three`.

## References

- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
- B. Mohar, "Median eigenvalues and the HOMO–LUMO index of graphs," *J. Combin. Theory Ser. B*
  112 (2015), 78–92, `doi:10.1016/j.jctb.2014.12.001`.
- D. Ye, Y. Yang, B. Mandal, and D. J. Klein, "Graph invertibility and median eigenvalues," *Linear
  Algebra Appl.* 513 (2017), 304–323, `doi:10.1016/j.laa.2016.10.020`.
-/

public section

open scoped Finset Polynomial
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Median Eigenvalue Indices -/

section MedianIndices

variable (V : Type*) [Fintype V] [Nonempty V]

/-- The zero-based upper median index `⌊(|V| - 1) / 2⌋` in `Fin (Fintype.card V)` of a nonempty
finite vertex type `V`, corresponding to the `1`-based position `h = ⌊(|V| + 1) / 2⌋`. -/
@[expose] def upperMedianIndex : Fin (Fintype.card V) :=
  ⟨(Fintype.card V - 1) / 2,
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt Fintype.card_pos Nat.one_pos)⟩

/-- The zero-based lower median index `⌊|V| / 2⌋` in `Fin (Fintype.card V)` of a nonempty finite
vertex type `V`, corresponding to the `1`-based position `ℓ = ⌈(|V| + 1) / 2⌉`. -/
@[expose] def lowerMedianIndex : Fin (Fintype.card V) :=
  ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide)⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.upperMedianIndex`. -/
theorem upperMedianIndex_def :
    upperMedianIndex V =
      ⟨(Fintype.card V - 1) / 2,
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sub_lt Fintype.card_pos Nat.one_pos)⟩ :=
  rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.lowerMedianIndex`. -/
theorem lowerMedianIndex_def :
    lowerMedianIndex V = ⟨Fintype.card V / 2, Nat.div_lt_self Fintype.card_pos (by decide)⟩ :=
  rfl

/-- The underlying natural number of `PaperLib.SimpleGraph.upperMedianIndex V` is
`(Fintype.card V - 1) / 2`. -/
@[simp, grind =]
theorem val_upperMedianIndex : (upperMedianIndex V).1 = (Fintype.card V - 1) / 2 :=
  rfl

/-- The underlying natural number of `PaperLib.SimpleGraph.lowerMedianIndex V` is
`Fintype.card V / 2`. -/
@[simp, grind =]
theorem val_lowerMedianIndex : (lowerMedianIndex V).1 = Fintype.card V / 2 :=
  rfl

/-- One-based correspondence for `PaperLib.SimpleGraph.upperMedianIndex`:
shifting by `1` gives `⌊(|V| + 1) / 2⌋`. -/
theorem val_upperMedianIndex_add_one :
    (upperMedianIndex V).1 + 1 = (Fintype.card V + 1) / 2 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [val_upperMedianIndex]
  omega

/-- One-based correspondence for `PaperLib.SimpleGraph.lowerMedianIndex`:
shifting by `1` gives `⌊(|V| + 2) / 2⌋` (equivalently `⌈(|V| + 1) / 2⌉`). -/
theorem val_lowerMedianIndex_add_one :
    (lowerMedianIndex V).1 + 1 = (Fintype.card V + 2) / 2 := by
  rw [val_lowerMedianIndex]
  omega

/-- For every nonempty finite type `V`, `upperMedianIndex V ≤ lowerMedianIndex V`. -/
theorem upperMedianIndex_le_lowerMedianIndex : upperMedianIndex V ≤ lowerMedianIndex V := by
  rw [Fin.le_def, val_upperMedianIndex, val_lowerMedianIndex]
  omega

/-- The upper and lower median indices of `V` coincide if and only if `Fintype.card V` is odd. -/
theorem upperMedianIndex_eq_lowerMedianIndex_iff :
    upperMedianIndex V = lowerMedianIndex V ↔ Odd (Fintype.card V) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [Fin.ext_iff, val_upperMedianIndex, val_lowerMedianIndex, Nat.odd_iff]
  omega

/-- Strict separation `upperMedianIndex V < lowerMedianIndex V` holds if and only if
`Fintype.card V` is even. -/
theorem upperMedianIndex_lt_lowerMedianIndex_iff :
    upperMedianIndex V < lowerMedianIndex V ↔ Even (Fintype.card V) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [Fin.lt_def, val_upperMedianIndex, val_lowerMedianIndex, Nat.even_iff]
  omega

/-- The order-reversing involution `Fin.rev` maps `upperMedianIndex V` to `lowerMedianIndex V`. -/
@[simp, grind =]
theorem rev_upperMedianIndex : Fin.rev (upperMedianIndex V) = lowerMedianIndex V := by
  apply Fin.ext
  rw [Fin.val_rev, val_upperMedianIndex, val_lowerMedianIndex]
  omega

/-- The order-reversing involution `Fin.rev` maps `lowerMedianIndex V` to `upperMedianIndex V`. -/
@[simp, grind =]
theorem rev_lowerMedianIndex : Fin.rev (lowerMedianIndex V) = upperMedianIndex V := by
  rw [← rev_upperMedianIndex, Fin.rev_rev]

/-- Strict half-order bound `2 * (upperMedianIndex V).1 < Fintype.card V`. -/
theorem two_mul_val_upperMedianIndex_lt : 2 * (upperMedianIndex V).1 < Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [val_upperMedianIndex]
  omega

/-- Lower half-order bound `Fintype.card V ≤ 2 * ((upperMedianIndex V).1 + 1)`. -/
theorem card_le_two_mul_val_upperMedianIndex_add_one :
    Fintype.card V ≤ 2 * ((upperMedianIndex V).1 + 1) := by
  rw [val_upperMedianIndex]
  omega

/-- Lower half-order bound `Fintype.card V ≤ 2 * (Fintype.card V - (lowerMedianIndex V).1)` for the
terminal segment starting at `lowerMedianIndex V`. -/
theorem card_le_two_mul_sub_val_lowerMedianIndex :
    Fintype.card V ≤ 2 * (Fintype.card V - (lowerMedianIndex V).1) := by
  rw [val_lowerMedianIndex]
  omega

end MedianIndices

/-! ### 2. Upper and Lower Median Eigenvalues, Symmetry, and Degree Bounds -/

section MedianEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The **upper median eigenvalue** `λ_h(G)` (`h = ⌊(|V| + 1) / 2⌋` in `1`-based indexing) of a
nonempty finite simple graph `G`, evaluated at `PaperLib.SimpleGraph.upperMedianIndex V` in the
nonincreasing real adjacency spectrum `G.adjEigenvalues`. -/
noncomputable def upperMedianEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues (upperMedianIndex V)

/-- The **lower median eigenvalue** `λ_ℓ(G)` (`ℓ = ⌈(|V| + 1) / 2⌉` in `1`-based indexing) of a
nonempty finite simple graph `G`, evaluated at `PaperLib.SimpleGraph.lowerMedianIndex V` in the
nonincreasing real adjacency spectrum `G.adjEigenvalues`. -/
noncomputable def lowerMedianEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues (lowerMedianIndex V)

/-- Definitional expansion of `PaperLib.SimpleGraph.upperMedianEigenvalue`. -/
theorem upperMedianEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    upperMedianEigenvalue G = G.adjEigenvalues (upperMedianIndex V) := by
  rfl

/-- Definitional expansion of `PaperLib.SimpleGraph.lowerMedianEigenvalue`. -/
theorem lowerMedianEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerMedianEigenvalue G = G.adjEigenvalues (lowerMedianIndex V) := by
  rfl

/-- `PaperLib.SimpleGraph.upperMedianEigenvalue` is independent of the `DecidableRel G.Adj`
instance. -/
theorem upperMedianEigenvalue_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @upperMedianEigenvalue V _ _ _ G d₁ = @upperMedianEigenvalue V _ _ _ G d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- `PaperLib.SimpleGraph.lowerMedianEigenvalue` is independent of the `DecidableRel G.Adj`
instance. -/
theorem lowerMedianEigenvalue_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @lowerMedianEigenvalue V _ _ _ G d₁ = @lowerMedianEigenvalue V _ _ _ G d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- For every nonempty finite simple graph `G`, its lower median eigenvalue is at most its upper
median eigenvalue. -/
theorem lowerMedianEigenvalue_le_upperMedianEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowerMedianEigenvalue G ≤ upperMedianEigenvalue G :=
  G.adjEigenvalues_antitone (upperMedianIndex_le_lowerMedianIndex V)

/-- When the vertex count `Fintype.card V` is odd, the upper and lower median eigenvalues of `G`
coincide. -/
theorem upperMedianEigenvalue_eq_lowerMedianEigenvalue_of_odd (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : Odd (Fintype.card V)) :
    upperMedianEigenvalue G = lowerMedianEigenvalue G := by
  rw [upperMedianEigenvalue_def, lowerMedianEigenvalue_def,
    (upperMedianIndex_eq_lowerMedianIndex_iff V).mpr h]

/-- Isomorphic nonempty finite simple graphs have equal upper median eigenvalues. -/
theorem Iso.upperMedianEigenvalue_eq {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    upperMedianEigenvalue G = upperMedianEigenvalue H := by
  rw [upperMedianEigenvalue_def, upperMedianEigenvalue_def, e.adjEigenvalues_eq,
    Function.comp_apply]
  congr 1
  ext
  simp [Fintype.card_congr e.toEquiv]

/-- Isomorphic nonempty finite simple graphs have equal lower median eigenvalues. -/
theorem Iso.lowerMedianEigenvalue_eq {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    lowerMedianEigenvalue G = lowerMedianEigenvalue H := by
  rw [lowerMedianEigenvalue_def, lowerMedianEigenvalue_def, e.adjEigenvalues_eq,
    Function.comp_apply]
  congr 1
  ext
  simp [Fintype.card_congr e.toEquiv]

/-- For a nonempty finite bipartite simple graph `G`, `lowerMedianEigenvalue G =
-upperMedianEigenvalue G`. -/
theorem IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    lowerMedianEigenvalue G = -upperMedianEigenvalue G := by
  rw [lowerMedianEigenvalue_def, upperMedianEigenvalue_def, ← rev_upperMedianIndex V,
    hG.adjEigenvalues_rev]

/-- For a nonempty finite bipartite simple graph `G`, `upperMedianEigenvalue G =
-lowerMedianEigenvalue G`. -/
theorem IsBipartite.upperMedianEigenvalue_eq_neg_lowerMedianEigenvalue {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsBipartite) :
    upperMedianEigenvalue G = -lowerMedianEigenvalue G := by
  rw [IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue hG, neg_neg]

/-- For a nonempty finite bipartite simple graph `G`, its upper median eigenvalue is nonnegative.
-/
theorem IsBipartite.upperMedianEigenvalue_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    0 ≤ upperMedianEigenvalue G := by
  have hle := lowerMedianEigenvalue_le_upperMedianEigenvalue G
  rw [IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue hG] at hle
  linarith

/-- For a nonempty finite bipartite simple graph `G`, its lower median eigenvalue is nonpositive.
-/
theorem IsBipartite.lowerMedianEigenvalue_nonpos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    lowerMedianEigenvalue G ≤ 0 := by
  rw [IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue hG]
  exact neg_nonpos.mpr (IsBipartite.upperMedianEigenvalue_nonneg hG)

/-- The upper median eigenvalue of a nonempty finite simple graph `G` has absolute value at most
`G.adjSpectralRadius`. -/
theorem abs_upperMedianEigenvalue_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    |upperMedianEigenvalue G| ≤ G.adjSpectralRadius :=
  G.abs_adjEigenvalues_le_adjSpectralRadius (upperMedianIndex V)

/-- The lower median eigenvalue of a nonempty finite simple graph `G` has absolute value at most
`G.adjSpectralRadius`. -/
theorem abs_lowerMedianEigenvalue_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    |lowerMedianEigenvalue G| ≤ G.adjSpectralRadius :=
  G.abs_adjEigenvalues_le_adjSpectralRadius (lowerMedianIndex V)

/-- The upper median eigenvalue of a nonempty finite simple graph `G` has absolute value at most
`G.maxDegree`. -/
theorem abs_upperMedianEigenvalue_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    |upperMedianEigenvalue G| ≤ (G.maxDegree : ℝ) :=
  (abs_upperMedianEigenvalue_le_adjSpectralRadius G).trans G.adjSpectralRadius_le_maxDegree

/-- The lower median eigenvalue of a nonempty finite simple graph `G` has absolute value at most
`G.maxDegree`. -/
theorem abs_lowerMedianEigenvalue_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] :
    |lowerMedianEigenvalue G| ≤ (G.maxDegree : ℝ) :=
  (abs_lowerMedianEigenvalue_le_adjSpectralRadius G).trans G.adjSpectralRadius_le_maxDegree

/-- If `G.maxDegree ≤ d`, then `|upperMedianEigenvalue G| ≤ d`. -/
theorem abs_upperMedianEigenvalue_le_of_maxDegree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.maxDegree ≤ d) :
    |upperMedianEigenvalue G| ≤ (d : ℝ) :=
  (abs_upperMedianEigenvalue_le_maxDegree G).trans (Nat.cast_le.mpr hd)

/-- If `G.maxDegree ≤ d`, then `|lowerMedianEigenvalue G| ≤ d`. -/
theorem abs_lowerMedianEigenvalue_le_of_maxDegree_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hd : G.maxDegree ≤ d) :
    |lowerMedianEigenvalue G| ≤ (d : ℝ) :=
  (abs_lowerMedianEigenvalue_le_maxDegree G).trans (Nat.cast_le.mpr hd)

end MedianEigenvalues

/-! ### 3. Quantile and Spectral Tail-Counting Characterizations -/

section TailCounting

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Every adjacency eigenvalue at an index `i ≤ upperMedianIndex V` is at least
`upperMedianEigenvalue G`. -/
theorem upperMedianEigenvalue_le_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : i ≤ upperMedianIndex V) :
    upperMedianEigenvalue G ≤ G.adjEigenvalues i :=
  G.adjEigenvalues_antitone hi

/-- Every adjacency eigenvalue at an index `lowerMedianIndex V ≤ i` is at most
`lowerMedianEigenvalue G`. -/
theorem adjEigenvalues_le_lowerMedianEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    {i : Fin (Fintype.card V)} (hi : lowerMedianIndex V ≤ i) :
    G.adjEigenvalues i ≤ lowerMedianEigenvalue G :=
  G.adjEigenvalues_antitone hi

/-- If `c < upperMedianEigenvalue G`, then `c < G.adjEigenvalues i` for every index
`i ≤ upperMedianIndex V`. -/
theorem lt_adjEigenvalues_of_lt_upperMedianEigenvalue {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : c < upperMedianEigenvalue G) {i : Fin (Fintype.card V)}
    (hi : i ≤ upperMedianIndex V) :
    c < G.adjEigenvalues i :=
  hc.trans_le (upperMedianEigenvalue_le_adjEigenvalues G hi)

/-- If `lowerMedianEigenvalue G < c`, then `G.adjEigenvalues i < c` for every index
`lowerMedianIndex V ≤ i`. -/
theorem adjEigenvalues_lt_of_lowerMedianEigenvalue_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : ℝ} (hc : lowerMedianEigenvalue G < c) {i : Fin (Fintype.card V)}
    (hi : lowerMedianIndex V ≤ i) :
    G.adjEigenvalues i < c :=
  (adjEigenvalues_le_lowerMedianEigenvalue G hi).trans_lt hc

/-- Upper-tail counting characterization of `upperMedianEigenvalue G ≤ c`: fewer than half of the
indices `i : Fin (Fintype.card V)` satisfy `c < G.adjEigenvalues i`. -/
theorem upperMedianEigenvalue_le_iff_card_filter_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} :
    upperMedianEigenvalue G ≤ c ↔
      2 * #(Finset.univ.filter fun i ↦ c < G.adjEigenvalues i) < Fintype.card V := by
  constructor
  · intro hc
    have hsub : (Finset.univ.filter fun i ↦ c < G.adjEigenvalues i) ⊆
        Finset.Iio (upperMedianIndex V) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hge
      have hle := G.adjEigenvalues_antitone (not_lt.mp hge)
      linarith [hi.2, show G.adjEigenvalues i ≤ c from hle.trans hc]
    have hcard : #(Finset.univ.filter fun i ↦ c < G.adjEigenvalues i) ≤
        (upperMedianIndex V).1 := by
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hcard) (two_mul_val_upperMedianIndex_lt V)
  · intro hlt
    by_contra hgt
    have hc : c < upperMedianEigenvalue G := not_le.mp hgt
    have hsub : Finset.Iic (upperMedianIndex V) ⊆
        Finset.univ.filter fun i ↦ c < G.adjEigenvalues i := by
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, lt_adjEigenvalues_of_lt_upperMedianEigenvalue hc
        (Finset.mem_Iic.mp hi)⟩
    have hcard : (upperMedianIndex V).1 + 1 ≤
        #(Finset.univ.filter fun i ↦ c < G.adjEigenvalues i) := by
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
    have hge := (card_le_two_mul_val_upperMedianIndex_add_one V).trans (Nat.mul_le_mul_left 2 hcard)
    omega

/-- Upper-tail counting characterization of `c < upperMedianEigenvalue G`: at least half of the
indices `i : Fin (Fintype.card V)` satisfy `c < G.adjEigenvalues i`. -/
theorem lt_upperMedianEigenvalue_iff_le_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} :
    c < upperMedianEigenvalue G ↔
      Fintype.card V ≤ 2 * #(Finset.univ.filter fun i ↦ c < G.adjEigenvalues i) := by
  rw [← not_le, upperMedianEigenvalue_le_iff_card_filter_lt G, not_lt]

/-- Lower-tail counting characterization of `c ≤ lowerMedianEigenvalue G`: fewer than half of the
indices `i : Fin (Fintype.card V)` satisfy `G.adjEigenvalues i < c`. -/
theorem le_lowerMedianEigenvalue_iff_card_filter_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} :
    c ≤ lowerMedianEigenvalue G ↔
      2 * #(Finset.univ.filter fun i ↦ G.adjEigenvalues i < c) < Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  constructor
  · intro hc
    have hsub : (Finset.univ.filter fun i ↦ G.adjEigenvalues i < c) ⊆
        Finset.Ioi (lowerMedianIndex V) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Ioi]
      by_contra hle
      have hge := G.adjEigenvalues_antitone (not_lt.mp hle)
      linarith [hi.2, show c ≤ G.adjEigenvalues i from hc.trans hge]
    have hcard : #(Finset.univ.filter fun i ↦ G.adjEigenvalues i < c) ≤
        Fintype.card V - 1 - (lowerMedianIndex V).1 := by
      simpa [Fin.card_Ioi] using Finset.card_le_card hsub
    rw [val_lowerMedianIndex] at hcard
    omega
  · intro hlt
    by_contra hgt
    have hc : lowerMedianEigenvalue G < c := not_le.mp hgt
    have hsub : Finset.Ici (lowerMedianIndex V) ⊆
        Finset.univ.filter fun i ↦ G.adjEigenvalues i < c := by
      intro i hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, adjEigenvalues_lt_of_lowerMedianEigenvalue_lt hc
        (Finset.mem_Ici.mp hi)⟩
    have hcard : Fintype.card V - (lowerMedianIndex V).1 ≤
        #(Finset.univ.filter fun i ↦ G.adjEigenvalues i < c) := by
      simpa [Fin.card_Ici] using Finset.card_le_card hsub
    have hge := (card_le_two_mul_sub_val_lowerMedianIndex V).trans (Nat.mul_le_mul_left 2 hcard)
    omega

/-- Lower-tail counting characterization of `lowerMedianEigenvalue G < c`: at least half of the
indices `i : Fin (Fintype.card V)` satisfy `G.adjEigenvalues i < c`. -/
theorem lowerMedianEigenvalue_lt_iff_le_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℝ} :
    lowerMedianEigenvalue G < c ↔
      Fintype.card V ≤ 2 * #(Finset.univ.filter fun i ↦ G.adjEigenvalues i < c) := by
  rw [← not_le, le_lowerMedianEigenvalue_iff_card_filter_lt G, not_lt]

end TailCounting

/-! ### 4. Concrete Benchmark Witnesses (`⊥`, `K₂`, and `K₃`) -/

section BenchmarkWitnesses

/-- The upper median eigenvalue of the edgeless graph `⊥` on any nonempty finite vertex type is
`0`. -/
@[simp, grind =]
theorem upperMedianEigenvalue_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    upperMedianEigenvalue (⊥ : SimpleGraph V) = 0 :=
  abs_nonpos_iff.mp
    ((abs_upperMedianEigenvalue_le_adjSpectralRadius (⊥ : SimpleGraph V)).trans_eq
      adjSpectralRadius_bot)

/-- The lower median eigenvalue of the edgeless graph `⊥` on any nonempty finite vertex type is
`0`. -/
@[simp, grind =]
theorem lowerMedianEigenvalue_bot {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    lowerMedianEigenvalue (⊥ : SimpleGraph V) = 0 :=
  abs_nonpos_iff.mp
    ((abs_lowerMedianEigenvalue_le_adjSpectralRadius (⊥ : SimpleGraph V)).trans_eq
      adjSpectralRadius_bot)

/-- On `Fin 2`, the complete graph `⊤` ($K_2$) has upper median eigenvalue `1`. -/
@[simp, grind =]
theorem upperMedianEigenvalue_top_fin_two :
    upperMedianEigenvalue (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [upperMedianEigenvalue_def]
  have h0 : upperMedianIndex (Fin 2) = ⟨0, Fintype.card_pos⟩ := by
    ext
    simp
  rw [h0, ← adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_top_fin_two]

/-- On `Fin 2`, the complete graph `⊤` ($K_2$) has lower median eigenvalue `-1`. -/
@[simp, grind =]
theorem lowerMedianEigenvalue_top_fin_two :
    lowerMedianEigenvalue (⊤ : SimpleGraph (Fin 2)) = -1 := by
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨Coloring.mk id fun h ↦ h⟩
  rw [IsBipartite.lowerMedianEigenvalue_eq_neg_upperMedianEigenvalue hbip,
    upperMedianEigenvalue_top_fin_two]

/-- Even-order strict separation witness: on `⊤ : SimpleGraph (Fin 2)` ($K_2$),
`lowerMedianEigenvalue < upperMedianEigenvalue` (`-1 < 1`). -/
theorem lowerMedianEigenvalue_lt_upperMedianEigenvalue_top_fin_two :
    lowerMedianEigenvalue (⊤ : SimpleGraph (Fin 2)) <
      upperMedianEigenvalue (⊤ : SimpleGraph (Fin 2)) := by
  rw [lowerMedianEigenvalue_top_fin_two, upperMedianEigenvalue_top_fin_two]
  norm_num

/-- On `Fin 3`, the complete graph `⊤` ($K_3$) has upper median eigenvalue `-1`. -/
@[simp, grind =]
theorem upperMedianEigenvalue_top_fin_three :
    upperMedianEigenvalue (⊤ : SimpleGraph (Fin 3)) = -1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have heig_dichot : ∀ j : Fin (Fintype.card (Fin 3)),
      G.adjEigenvalues j = 2 ∨ G.adjEigenvalues j = -1 := fun j ↦ by
    have heval := G.eval_signedAdjCharpoly_adjEigenvalues j
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ))
      signedAdjCharpoly_completeGraph_fin_three
    rw [signedAdjCharpoly_map] at hmap
    have hpoly : (G.signedAdjCharpoly ℝ).eval (G.adjEigenvalues j) =
        -(G.adjEigenvalues j) ^ 3 + 3 * G.adjEigenvalues j + 2 := by
      rw [hmap]
      simp [G]
    rw [hpoly] at heval
    have hfac : (G.adjEigenvalues j - 2) * (G.adjEigenvalues j + 1) ^ 2 = 0 := by
      linear_combination -heval
    rcases mul_eq_zero.mp hfac with h2 | h1
    · exact Or.inl (sub_eq_zero.mp h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h1))
  have h0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact adjSpectralRadius_completeGraph_fin_three
  have hsum : G.adjEigenvalues ⟨0, by decide⟩ + G.adjEigenvalues ⟨1, by decide⟩ +
      G.adjEigenvalues ⟨2, by decide⟩ = 0 := by
    let c := finCongr (Fintype.card_fin 3)
    have hs := G.sum_adjEigenvalues_eq_zero
    rw [Fintype.sum_equiv c _ (fun k : Fin 3 ↦ G.adjEigenvalues (c.symm k))
      (fun x ↦ by simp [c]), Fin.sum_univ_three] at hs
    exact hs
  have hmed : upperMedianIndex (Fin 3) = ⟨1, by decide⟩ := by
    ext
    simp
  rw [upperMedianEigenvalue_def, hmed]
  rcases heig_dichot ⟨1, by decide⟩ with h1 | h1
  · rcases heig_dichot ⟨2, by decide⟩ with h2 | h2 <;> linarith [h0, hsum]
  · exact h1

/-- On `Fin 3`, the complete graph `⊤` ($K_3$) has lower median eigenvalue `-1`. -/
@[simp, grind =]
theorem lowerMedianEigenvalue_top_fin_three :
    lowerMedianEigenvalue (⊤ : SimpleGraph (Fin 3)) = -1 := by
  rw [← upperMedianEigenvalue_eq_lowerMedianEigenvalue_of_odd (⊤ : SimpleGraph (Fin 3))
    (by decide), upperMedianEigenvalue_top_fin_three]

/-- Non-bipartite sign witness: on `⊤ : SimpleGraph (Fin 3)` ($K_3$), the upper median eigenvalue
is strictly negative (`-1 < 0`). -/
theorem upperMedianEigenvalue_top_fin_three_lt_zero :
    upperMedianEigenvalue (⊤ : SimpleGraph (Fin 3)) < 0 := by
  rw [upperMedianEigenvalue_top_fin_three]
  norm_num

/-- Non-bipartite asymmetry witness: on `⊤ : SimpleGraph (Fin 3)` ($K_3$),
`lowerMedianEigenvalue ≠ -upperMedianEigenvalue`. -/
theorem lowerMedianEigenvalue_ne_neg_upperMedianEigenvalue_top_fin_three :
    lowerMedianEigenvalue (⊤ : SimpleGraph (Fin 3)) ≠
      -upperMedianEigenvalue (⊤ : SimpleGraph (Fin 3)) := by
  rw [lowerMedianEigenvalue_top_fin_three, upperMedianEigenvalue_top_fin_three]
  norm_num

end BenchmarkWitnesses

end PaperLib.SimpleGraph
