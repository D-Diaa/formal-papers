module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic
import PaperLib.Combinatorics.GraphMinor.GridForcing.GridMinor
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Sharp Excluded-Grid Forcing, Balanced Separators, and the Planar-Minor Erdős–Pósa Theorem

This module develops real-exponent excluded-grid bounds, Chuzhoy–Tan's sharp
$O(r^9 \mathrm{polylog}\, r)$ Excluded Grid `megatheorem` with its polynomial-separator and
bramble-forcing `@[megatheorem_corollary]` chains, and Robertson–Seymour's Planar-Minor
Erdős–Pósa theorem characterizing minor packing–covering duality by topological planarity
(re-exporting minor-packing and rectangular-grid planarity infrastructure proved under standard
Lean axioms from `PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking`):

1. **Real-exponent excluded-grid API and sharpness under standard Lean axioms
   (`PaperLib.SimpleGraph.IsExcludedGridBound`)**:
   explicit $(C_{\mathrm{grid}}, c_{\mathrm{grid}})$ grid-forcing predicate on
   `Combinatorics.Grid.rectGridGraph r r`, exponent monotonicity, $K_3$ lower-bound sharpness
   (`2 < Cgrid * 2 ^ cgrid`, `¬ IsExcludedGridBound 1 1`), the elementary real inequality
   `(max 1 (Real.log x)) ^ d ≤ d ^ d * x`, base cases on cliques and forests, and conditional
   transfers to $\frac{1}{2}$-weighted balanced separators and bramble-to-grid forcing.
2. **Chuzhoy–Tan sharp Excluded Grid `megatheorem` and consequences**:
   `PaperLib.SimpleGraph.exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph`
   (Chuzhoy–Tan 2021, *J. Combin. Theory Ser. B* 146, 219–265, Theorem 1.1,
   doi:10.1016/j.jctb.2020.09.010), universe-polymorphic lift, explicit exponent-$10$ and
   exponent-$98$ polynomial excluded-grid bounds, polynomial weighted balanced separators on
   grid-minor-free graphs, and bramble-order and bramble-number grid-forcing corollaries.
3. **Robertson–Seymour Planar-Minor Erdős–Pósa theorem and consequences**:
   built on minor packings (`SimpleGraph.HasMinorPacking`), the minor Erdős–Pósa property
   (`SimpleGraph.HasMinorErdosPosaProperty`), and rectangular-grid planarity re-exported from
   `PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking`, together with the non-vacuity
   packing witness, the finiteness-sharpness witness on `(⊤ : SimpleGraph ℕ)`, the full
   characterization `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_iff_isTopologicallyPlanar_fin`
   proved under standard Lean axioms (Robertson–Seymour 1986, *Graph Minors V*, *J. Combin. Theory
   Ser. B* 41(1), 92–114, Theorem (8.8), doi:10.1016/0095-8956(86)90030-4), and specializations to
   grids, cycles, graphs on at most $4$ vertices, $K_5$, $K_{3,3}$, and the Petersen graph.

## Main definitions

* `PaperLib.SimpleGraph.IsExcludedGridBound`: polynomial treewidth-to-grid-minor bound predicate
  with multiplicative constant `1 ≤ Cgrid` and exponent `0 < cgrid`.

## Main results

* `PaperLib.SimpleGraph.isExcludedGridBound_def`, `PaperLib.SimpleGraph.isExcludedGridBound_iff`,
  `PaperLib.SimpleGraph.IsExcludedGridBound.one_le`,
  `PaperLib.SimpleGraph.IsExcludedGridBound.pos`,
  `PaperLib.SimpleGraph.IsExcludedGridBound.isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.IsExcludedGridBound.isMinor_rectGridGraph_of_ceil_le`,
  `PaperLib.SimpleGraph.IsExcludedGridBound.mono_exp`,
  `PaperLib.SimpleGraph.not_isMinor_rectGridGraph_two_completeGraph_fin3`,
  `PaperLib.SimpleGraph.two_lt_mul_rpow_of_isExcludedGridBound`,
  `PaperLib.SimpleGraph.not_isExcludedGridBound_one_one`,
  `PaperLib.SimpleGraph.max_one_log_pow_le`,
  `PaperLib.SimpleGraph.exists_isWeightedBalancedSeparator_of_isExcludedGridBound`,
  `PaperLib.SimpleGraph.isMinor_rectGridGraph_of_isBramble_of_isExcludedGridBound`,
  `PaperLib.SimpleGraph.isMinor_rectGridGraph_completeGraph_of_sq_le`,
  `PaperLib.SimpleGraph.IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_lt_chuzhoyTan`
* `PaperLib.SimpleGraph.exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph`
  (`megatheorem`), `PaperLib.SimpleGraph.exists_chuzhoyTan_grid_forcing`,
  `PaperLib.SimpleGraph.exists_isExcludedGridBound_ten`,
  `PaperLib.SimpleGraph.exists_isExcludedGridBound_ninetyEight`,
  `PaperLib.SimpleGraph.exists_isExcludedGridBound`,
  `PaperLib.SimpleGraph.exists_isWeightedBalancedSeparator_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_isWeightedBalancedSeparator_ten_of_not_isMinor_rectGridGraph`,
  `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_isBramble`,
  `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_of_brambleNumber`,
  `PaperLib.SimpleGraph.exists_isMinor_rectGridGraph_ten_of_isBramble`
* `PaperLib.SimpleGraph.exists_nontrivial_hasMinorPacking_and_not`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_top_nat_and_not_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_iff_isTopologicallyPlanar_fin`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_iff_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_of_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.not_hasMinorErdosPosaProperty_of_not_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_rectGridGraph`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_cycleGraph`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_completeGraph_fin4`,
  `PaperLib.SimpleGraph.hasMinorErdosPosaProperty_of_card_le_four`,
  `PaperLib.SimpleGraph.not_hasMinorErdosPosaProperty_completeGraph_fin5`,
  `PaperLib.SimpleGraph.not_hasMinorErdosPosaProperty_completeBipartiteGraph_fin3`,
  `PaperLib.SimpleGraph.not_hasMinorErdosPosaProperty_petersenGraph`

## References

* J. Chuzhoy and Z. Tan, *Towards tight(er) bounds for the excluded grid theorem*, J. Combin.
  Theory Ser. B **146** (2021), 219–265, doi:10.1016/j.jctb.2020.09.010.
* C. Chekuri and J. Chuzhoy, *Polynomial Bounds for the Grid-Minor Theorem*, J. ACM **63**
  (2016), no. 5, Art. 40, doi:10.1145/2820609.
* N. Robertson and P. D. Seymour, *Graph minors. V. Excluding a planar graph*, J. Combin. Theory
  Ser. B **41** (1986), no. 1, 92–114, doi:10.1016/0095-8956(86)90030-4.
* N. Robertson, P. D. Seymour, and R. Thomas, *Quickly Excluding a Planar Graph*, J. Combin. Theory
  Ser. B **62** (1994), no. 2, 323–348, doi:10.1006/jctb.1994.1073.
* P. D. Seymour and R. Thomas, *Graph Searching and a Min-Max Theorem for Tree-Width*, J. Combin.
  Theory Ser. B **58** (1993), no. 1, 22–33, doi:10.1006/jctb.1993.1027.
* R. Diestel, T. R. Jensen, K. Yu. Gorbunov, and C. Thomassen, *Highly Connected Sets and the
  Excluded Grid Theorem*, J. Combin. Theory Ser. B **75** (1999), no. 1, 61–73,
  doi:10.1006/jctb.1998.1862.
* R. Diestel, *Graph Theory*, Springer, 2025, doi:10.1007/978-3-662-70107-2.
* J. Nešetřil and P. Ossona de Mendez, *Sparsity*, Springer, 2012,
  doi:10.1007/978-3-642-27875-4.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Real-exponent excluded-grid bounds, sharpness, and conditional transfers -/

section RealExponentExcludedGrid

universe u

/-- Explicit real-exponent polynomial excluded-grid bound with multiplicative constant
$C_{\mathrm{grid}} \ge 1$ and exponent $c_{\mathrm{grid}} > 0$: for every integer $r \ge 1$ and
every nonempty finite simple graph `G` on `V : Type u`,
`Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ)` forces the `r × r` rectangular grid graph
`Combinatorics.Grid.rectGridGraph r r` as a minor of `G`. -/
@[expose] def IsExcludedGridBound (Cgrid cgrid : ℝ) : Prop :=
  1 ≤ Cgrid ∧ 0 < cgrid ∧
    ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ),
      1 ≤ r → Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ) →
        IsMinor (Combinatorics.Grid.rectGridGraph r r) G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsExcludedGridBound`. -/
lemma isExcludedGridBound_def (Cgrid cgrid : ℝ) :
    IsExcludedGridBound.{u} Cgrid cgrid =
      (1 ≤ Cgrid ∧ 0 < cgrid ∧
        ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ),
          1 ≤ r → Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ) →
            IsMinor (Combinatorics.Grid.rectGridGraph r r) G) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsExcludedGridBound` by constant lower bound
`1 ≤ Cgrid`, exponent positivity `0 < cgrid`, and polynomial treewidth-to-grid-minor forcing. -/
@[grind =]
lemma isExcludedGridBound_iff (Cgrid cgrid : ℝ) :
    IsExcludedGridBound.{u} Cgrid cgrid ↔
      1 ≤ Cgrid ∧ 0 < cgrid ∧
        ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ),
          1 ≤ r → Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ) →
            IsMinor (Combinatorics.Grid.rectGridGraph r r) G := Iff.rfl

/-- Every valid excluded-grid bound has multiplicative constant at least `1`. -/
theorem IsExcludedGridBound.one_le {Cgrid cgrid : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid cgrid) : 1 ≤ Cgrid :=
  h.1

/-- Every valid excluded-grid bound has strictly positive exponent. -/
theorem IsExcludedGridBound.pos {Cgrid cgrid : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid cgrid) : 0 < cgrid :=
  h.2.1

/-- Under `PaperLib.SimpleGraph.IsExcludedGridBound`,
`Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ)` forces an `r × r` rectangular grid minor for every
`r ≥ 1`. -/
theorem IsExcludedGridBound.isMinor_rectGridGraph {Cgrid cgrid : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid cgrid) {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r)
    (htw : Cgrid * (r : ℝ) ^ cgrid ≤ (G.treewidth : ℝ)) :
    IsMinor (Combinatorics.Grid.rectGridGraph r r) G :=
  h.2.2 G r hr htw

/-- Ceiling-threshold form of `PaperLib.SimpleGraph.IsExcludedGridBound.isMinor_rectGridGraph`: if
`⌈Cgrid * (r : ℝ) ^ cgrid⌉₊ ≤ G.treewidth` for `1 ≤ r`, then `rectGridGraph r r` is a minor of
`G`. -/
theorem IsExcludedGridBound.isMinor_rectGridGraph_of_ceil_le {Cgrid cgrid : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid cgrid) {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r)
    (htw : ⌈Cgrid * (r : ℝ) ^ cgrid⌉₊ ≤ G.treewidth) :
    IsMinor (Combinatorics.Grid.rectGridGraph r r) G :=
  h.isMinor_rectGridGraph G hr ((Nat.le_ceil _).trans (by exact_mod_cast htw))

/-- Increasing the polynomial exponent preserves `PaperLib.SimpleGraph.IsExcludedGridBound`. -/
theorem IsExcludedGridBound.mono_exp {Cgrid c₁ c₂ : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid c₁) (hc : c₁ ≤ c₂) :
    IsExcludedGridBound.{u} Cgrid c₂ := by
  refine ⟨h.one_le, lt_of_lt_of_le h.pos hc, fun G r hr htw ↦ h.isMinor_rectGridGraph G hr ?_⟩
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow : (r : ℝ) ^ c₁ ≤ (r : ℝ) ^ c₂ := Real.rpow_le_rpow_of_exponent_le hr1 hc
  have hC : 0 ≤ Cgrid := by linarith [h.one_le]
  exact (mul_le_mul_of_nonneg_left hpow hC).trans htw

/-- Sharpness witness on $K_3$: the $2 \times 2$ rectangular grid graph (on $4$ vertices) is not a
minor of `completeGraph (Fin 3)` (on $3$ vertices). -/
theorem not_isMinor_rectGridGraph_two_completeGraph_fin3 :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) (completeGraph (Fin 3)) := by
  intro hmin
  have hcard := hmin.card_le
  norm_num at hcard

/-- Any valid excluded-grid bound `(Cgrid, cgrid)` satisfies `2 < Cgrid * 2 ^ cgrid`, witnessed in
standard Lean axioms by $K_3$ (`treewidth = 2`, while `rectGridGraph 2 2` has $4$ vertices). -/
theorem two_lt_mul_rpow_of_isExcludedGridBound {Cgrid cgrid : ℝ}
    (h : IsExcludedGridBound.{u} Cgrid cgrid) :
    2 < Cgrid * (2 : ℝ) ^ cgrid := by
  by_contra hle
  push Not at hle
  let G : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
  have htw : G.treewidth = 2 := by
    simpa [G] using (treewidth_top (V := ULift.{u} (Fin 3)))
  have hmin : IsMinor (Combinatorics.Grid.rectGridGraph 2 2) G :=
    h.isMinor_rectGridGraph G (by omega) (by simpa [htw] using hle)
  have hcard := hmin.card_le
  norm_num at hcard

/-- Non-tautology witness for `PaperLib.SimpleGraph.IsExcludedGridBound`: `(1, 1)` is not a valid
excluded-grid bound, since `tw(K_3) = 2 ≥ 1 * 2 ^ 1` while `rectGridGraph 2 2` is not a minor of
$K_3$. -/
theorem not_isExcludedGridBound_one_one : ¬ IsExcludedGridBound.{u} 1 1 := by
  intro h
  have hlt := two_lt_mul_rpow_of_isExcludedGridBound h
  norm_num at hlt

/-- Elementary real bound `(max 1 (Real.log x)) ^ d ≤ (d : ℝ) ^ d * x` for all `x ≥ 1` and
positive integers `d ≥ 1`, used to absorb polylogarithmic factors into a linear factor of `x`. -/
theorem max_one_log_pow_le {x : ℝ} (hx : 1 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (max 1 (Real.log x)) ^ d ≤ (d : ℝ) ^ d * x := by
  have hx_pos : 0 < x := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let y : ℝ := x ^ ((1 : ℝ) / (d : ℝ))
  have hy_ge_one : 1 ≤ y := Real.one_le_rpow hx (by positivity)
  have hy_pos : 0 < y := by positivity
  have hlog : Real.log x ≤ (d : ℝ) * y := by
    have h1 : Real.log y = ((1 : ℝ) / (d : ℝ)) * Real.log x := Real.log_rpow hx_pos _
    have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have h3 : ((1 : ℝ) / (d : ℝ)) * Real.log x ≤ y := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hd_pos.le
    have hcancel : (d : ℝ) * (((1 : ℝ) / (d : ℝ)) * Real.log x) = Real.log x := by
      field_simp [hd_pos.ne']
    linarith
  have hmax : max 1 (Real.log x) ≤ (d : ℝ) * y := max_le (by nlinarith) hlog
  have hpow : (max 1 (Real.log x)) ^ d ≤ ((d : ℝ) * y) ^ d :=
    pow_le_pow_left₀ ((le_max_left 1 (Real.log x)).trans' zero_le_one) hmax d
  have hyd : y ^ d = x := by
    rw [← Real.rpow_natCast y d, ← Real.rpow_mul hx_pos.le]
    have hexp : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_pos.ne'
    rw [hexp, Real.rpow_one]
  calc
    (max 1 (Real.log x)) ^ d ≤ ((d : ℝ) * y) ^ d := hpow
    _ = (d : ℝ) ^ d * y ^ d := mul_pow (d : ℝ) y d
    _ = (d : ℝ) ^ d * x := by rw [hyd]

/-- Conditional transfer under standard Lean axioms from `PaperLib.SimpleGraph.IsExcludedGridBound`
to weighted balanced separators: every nonempty finite simple graph `G` excluding
`rectGridGraph r r` (`1 ≤ r`) admits, for every nonnegative vertex weight `μ`, a
$\frac{1}{2}$-balanced vertex separator of size at most `⌈Cgrid * (r : ℝ) ^ cgrid⌉₊`. -/
theorem exists_isWeightedBalancedSeparator_of_isExcludedGridBound {Cgrid cgrid : ℝ}
    (hgrid : IsExcludedGridBound.{u} Cgrid cgrid) {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r)
    (hfree : ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G) {μ : V → ℝ} (hμ : ∀ v, 0 ≤ μ v) :
    ∃ S : Set V, PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator G μ
      ⌈Cgrid * (r : ℝ) ^ cgrid⌉₊ S := by
  obtain ⟨S, hS⟩ :=
    PaperLib.SimpleGraph.Bramble.exists_isWeightedBalancedSeparator_le_treewidth_add_one G hμ
  exact ⟨S, hS.mono_bound (Nat.lt_of_not_ge fun hgt ↦
    hfree (hgrid.isMinor_rectGridGraph_of_ceil_le G hr hgt))⟩

/-- Conditional bramble-to-grid transfer under standard Lean axioms: under
`PaperLib.SimpleGraph.IsExcludedGridBound`, any bramble `ℬ` of hitting order at least
`⌈Cgrid * (r : ℝ) ^ cgrid⌉₊ + 1` (`1 ≤ r`) in a nonempty finite simple graph `G` forces
`rectGridGraph r r` as a minor of `G`. -/
theorem isMinor_rectGridGraph_of_isBramble_of_isExcludedGridBound {Cgrid cgrid : ℝ}
    (hgrid : IsExcludedGridBound.{u} Cgrid cgrid) {V : Type u} [Finite V] [Nonempty V]
    {G : SimpleGraph V} {ℬ : Set (Set V)} (hℬ : PaperLib.SimpleGraph.Bramble.IsBramble G ℬ)
    {r : ℕ} (hr : 1 ≤ r)
    (hord : ⌈Cgrid * (r : ℝ) ^ cgrid⌉₊ + 1 ≤ PaperLib.SimpleGraph.Bramble.brambleOrder ℬ) :
    IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  have hweak := PaperLib.SimpleGraph.Bramble.le_treewidth_of_isBramble hℬ
  exact hgrid.isMinor_rectGridGraph_of_ceil_le G hr (by omega)

/-- Clique base case under standard Lean axioms: whenever `r * r ≤ n`, the `r × r` rectangular
grid graph is a minor of the complete graph `completeGraph (Fin n)`. -/
theorem isMinor_rectGridGraph_completeGraph_of_sq_le {r n : ℕ} (h : r * r ≤ n) :
    IsMinor (Combinatorics.Grid.rectGridGraph r r) (completeGraph (Fin n)) := by
  let e : Fin r × Fin r ≃ Fin (r * r) := finProdFinEquiv
  let f : Fin r × Fin r → Fin n := fun u ↦ Fin.castLE h (e u)
  have hf : Function.Injective f := (Fin.castLE_injective h).comp e.injective
  exact IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ hf.ne hadj.ne

/-- Base case under standard Lean axioms for $r = 2$ on forests against the Chuzhoy–Tan
threshold: every finite acyclic simple graph excludes `rectGridGraph 2 2` as a minor and has
treewidth strictly below `C * 2 ^ 9 * (max 1 (Real.log 2)) ^ d` for all `1 ≤ C` and `d : ℕ`. -/
theorem IsAcyclic.not_isMinor_rectGridGraph_two_and_treewidth_lt_chuzhoyTan {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {C : ℝ} (hC : 1 ≤ C) (d : ℕ) :
    ¬ IsMinor (Combinatorics.Grid.rectGridGraph 2 2) G ∧
      (G.treewidth : ℝ) < C * (2 : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (2 : ℝ))) ^ d := by
  refine ⟨hG.not_isMinor_rectGridGraph_two, ?_⟩
  have htw : (G.treewidth : ℝ) ≤ 1 := by exact_mod_cast treewidth_le_one_iff_isAcyclic.mpr hG
  have hlog : (1 : ℝ) ≤ (max 1 (Real.log (2 : ℝ))) ^ d :=
    one_le_pow₀ (le_max_left 1 (Real.log (2 : ℝ)))
  have hpow : (2 : ℝ) < C * (2 : ℝ) ^ (9 : ℕ) := by nlinarith
  have hmul : C * (2 : ℝ) ^ (9 : ℕ) ≤ C * (2 : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (2 : ℝ))) ^ d :=
    le_mul_of_one_le_right (by positivity) hlog
  linarith [htw, hpow, hmul]

end RealExponentExcludedGrid

/-! ### Chuzhoy–Tan sharp Excluded Grid `megatheorem` and consequences -/

section ChuzhoyTanGridForcing

universe u

/-- **Chuzhoy–Tan Sharp Polynomial Excluded Grid Theorem** (J. Chuzhoy and Z. Tan, *Towards
tight(er) bounds for the excluded grid theorem*, *J. Combin. Theory Ser. B* **146** (2021),
219–265, Theorem 1.1, doi:10.1016/j.jctb.2020.09.010): there exist absolute constants `C ≥ 1` and
`d ≥ 1` such that every finite simple graph `G` on `Fin n` whose treewidth satisfies
`C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d ≤ (G.treewidth : ℝ)` (`1 ≤ r`) contains
the `r × r` rectangular grid graph `Combinatorics.Grid.rectGridGraph r r` as a minor. -/
megatheorem exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ 1 ≤ d ∧
      ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {r : ℕ},
        1 ≤ r →
        C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d ≤ (G.treewidth : ℝ) →
        IsMinor (Combinatorics.Grid.rectGridGraph r r) G

/-- Universe-polymorphic lift of the Chuzhoy–Tan sharp $O(r^9 \mathrm{polylog}\, r)$ Excluded Grid
Theorem to all finite simple graphs on `V : Type u`. -/
@[megatheorem_corollary]
theorem exists_chuzhoyTan_grid_forcing :
    ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ 1 ≤ d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        1 ≤ r →
        C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d ≤ (G.treewidth : ℝ) →
        IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨C, d, hC, hd, hforce⟩ := exists_chuzhoyTan_treewidth_bound_of_not_isMinor_rectGridGraph
  refine ⟨C, d, hC, hd, fun {V} _ {G} {r} hr htw ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  rw [iso.treewidth_eq] at htw
  exact iso.isMinor_congr_right.mpr (hforce hr htw)

/-- Exponent-$10$ Polynomial Excluded Grid Theorem: there exists a universal real constant `C ≥ 1`
such that `IsExcludedGridBound.{u} C 10` holds, obtained by absorbing the Chuzhoy–Tan
polylogarithmic factor into one power of `r`. -/
@[megatheorem_corollary]
theorem exists_isExcludedGridBound_ten :
    ∃ C : ℝ, IsExcludedGridBound.{u} C 10 := by
  obtain ⟨C, d, hC, hd, hforce⟩ := exists_chuzhoyTan_grid_forcing.{u}
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast hd)
  refine ⟨C * (d : ℝ) ^ d, by nlinarith, by norm_num, fun G r hr htw ↦ ?_⟩
  apply hforce hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog := max_one_log_pow_le hr1 hd
  have h10 : (r : ℝ) ^ (10 : ℝ) = (r : ℝ) ^ (9 : ℕ) * (r : ℝ) := by
    have hcast : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
    rw [hcast, Real.rpow_natCast]
    ring
  calc
    C * (r : ℝ) ^ (9 : ℕ) * (max 1 (Real.log (r : ℝ))) ^ d
        ≤ C * (r : ℝ) ^ (9 : ℕ) * ((d : ℝ) ^ d * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = C * (d : ℝ) ^ d * ((r : ℝ) ^ (9 : ℕ) * (r : ℝ)) := by ring
    _ = C * (d : ℝ) ^ d * (r : ℝ) ^ (10 : ℝ) := by rw [← h10]
    _ ≤ (G.treewidth : ℝ) := htw

/-- Exponent-$98$ polynomial excluded-grid bound (`IsExcludedGridBound.{u} C 98`), matching the
exponent $98$ of C. Chekuri and J. Chuzhoy (*Polynomial Bounds for the Grid-Minor Theorem*,
*J. ACM* **63** (2016), no. 5, Art. 40, doi:10.1145/2820609, $O(r^{98} \mathrm{polylog}\, r)$) via
`IsExcludedGridBound.mono_exp` from `exists_isExcludedGridBound_ten`. -/
@[megatheorem_corollary]
theorem exists_isExcludedGridBound_ninetyEight :
    ∃ C : ℝ, IsExcludedGridBound.{u} C 98 := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  exact ⟨C, hC.mono_exp (by norm_num)⟩

/-- Real-exponent Polynomial Excluded Grid Theorem: there exist `C, c : ℝ` satisfying
`IsExcludedGridBound.{u} C c`. -/
@[megatheorem_corollary]
theorem exists_isExcludedGridBound :
    ∃ C c : ℝ, IsExcludedGridBound.{u} C c := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  exact ⟨C, 10, hC⟩

@[megatheorem_corollary]
private lemma exists_nat_poly_treewidth_bound :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G → G.treewidth ≤ c * r ^ d := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  have hC1 : 1 ≤ C := hC.one_le
  have hc_pos : 0 < ⌈C⌉₊ := Nat.ceil_pos.mpr (by linarith)
  refine ⟨⌈C⌉₊, 10, hc_pos, by omega, fun {V} _ {G} {r} hnot ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hbot : G = ⊥ := eq_bot_iff.mpr fun u ↦ isEmptyElim u
    rw [treewidth_eq_zero_iff.mpr hbot]
    exact Nat.zero_le _
  · rcases eq_or_ne r 0 with rfl | hr0
    · exact (hnot (isMinor_rectGridGraph_zero G)).elim
    · by_contra! hgt
      have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hpow : (r : ℝ) ^ (10 : ℝ) = ((r ^ 10 : ℕ) : ℝ) := by
        have hcast : (10 : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
        rw [hcast, Real.rpow_natCast, Nat.cast_pow]
      have hle : C * (r : ℝ) ^ (10 : ℝ) ≤ (G.treewidth : ℝ) := by
        calc
          C * (r : ℝ) ^ (10 : ℝ) = C * ((r ^ 10 : ℕ) : ℝ) := by rw [hpow]
          _ ≤ (⌈C⌉₊ : ℝ) * ((r ^ 10 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _)
          _ = ((⌈C⌉₊ * r ^ 10 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (G.treewidth : ℝ) := by exact_mod_cast hgt.le
      exact hnot (hC.isMinor_rectGridGraph G hr hle)

/-- Polynomial weighted balanced separators in grid-minor-free graphs (integer-exponent form):
every finite simple graph `G` excluding `rectGridGraph r r` admits, for every nonnegative vertex
weight `μ`, a $\frac{1}{2}$-balanced vertex separator of cardinality at most `c * r ^ d + 1`. -/
@[megatheorem_corollary]
theorem exists_isWeightedBalancedSeparator_of_not_isMinor_rectGridGraph :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V) {r : ℕ},
        ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G →
        ∀ (μ : V → ℝ), (∀ v, 0 ≤ μ v) →
          ∃ S : Set V,
            PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator G μ (c * r ^ d + 1) S := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_nat_poly_treewidth_bound.{u}
  refine ⟨c, d, hc, hd, fun {V} _ G {r} hfree μ hμ ↦ ?_⟩
  obtain ⟨S, hS⟩ :=
    PaperLib.SimpleGraph.Bramble.exists_isWeightedBalancedSeparator_le_treewidth_add_one G hμ
  exact ⟨S, hS.mono_bound (Nat.add_le_add_right (hbound hfree) 1)⟩

/-- Exponent-$10$ polynomial weighted balanced separators in grid-minor-free graphs: there exists
`C ≥ 1` such that every nonempty finite simple graph `G` excluding `rectGridGraph r r` (`1 ≤ r`)
admits, for every nonnegative `μ`, a $\frac{1}{2}$-balanced vertex separator of cardinality at most
`⌈C * (r : ℝ) ^ (10 : ℝ)⌉₊`. -/
@[megatheorem_corollary]
theorem exists_isWeightedBalancedSeparator_ten_of_not_isMinor_rectGridGraph :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V) {r : ℕ},
        1 ≤ r → ¬ IsMinor (Combinatorics.Grid.rectGridGraph r r) G →
        ∀ (μ : V → ℝ), (∀ v, 0 ≤ μ v) →
          ∃ S : Set V, PaperLib.SimpleGraph.Bramble.IsWeightedBalancedSeparator G μ
            ⌈C * (r : ℝ) ^ (10 : ℝ)⌉₊ S := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  exact ⟨C, hC.one_le, fun {V} _ _ G {_} hr hfree _ hμ ↦
    exists_isWeightedBalancedSeparator_of_isExcludedGridBound hC G hr hfree hμ⟩

/-- Polynomial bramble-order grid forcing: any bramble `ℬ` in a finite simple graph `G` of hitting
order strictly exceeding `c * r ^ d + 1` forces `rectGridGraph r r` as a minor of `G`. -/
@[megatheorem_corollary]
theorem exists_isMinor_rectGridGraph_of_isBramble :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {ℬ : Set (Set V)},
        PaperLib.SimpleGraph.Bramble.IsBramble G ℬ → ∀ {r : ℕ},
          c * r ^ d + 1 < PaperLib.SimpleGraph.Bramble.brambleOrder ℬ →
          IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_nat_poly_treewidth_bound.{u}
  refine ⟨c, d, hc, hd, fun {V} _ {G} {ℬ} hℬ {r} hord ↦ ?_⟩
  by_contra hnot
  have htw := hbound hnot
  have hweak := PaperLib.SimpleGraph.Bramble.le_treewidth_of_isBramble hℬ
  omega

/-- Polynomial bramble-number grid forcing: any finite simple graph `G` with
`c * r ^ d + 1 < PaperLib.SimpleGraph.Bramble.brambleNumber G` contains `rectGridGraph r r` as a
minor. -/
@[megatheorem_corollary]
theorem exists_isMinor_rectGridGraph_of_brambleNumber :
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {r : ℕ},
        c * r ^ d + 1 < PaperLib.SimpleGraph.Bramble.brambleNumber G →
        IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨c, d, hc, hd, hbound⟩ := exists_nat_poly_treewidth_bound.{u}
  refine ⟨c, d, hc, hd, fun {V} _ {G} {r} hbn ↦ ?_⟩
  by_contra hnot
  have htw := hbound hnot
  have hweak := PaperLib.SimpleGraph.Bramble.brambleNumber_sub_one_le_treewidth G
  omega

/-- Exponent-$10$ bramble-to-grid dichotomy: there exists `C ≥ 1` such that any bramble `ℬ` of
hitting order at least `⌈C * (r : ℝ) ^ (10 : ℝ)⌉₊ + 1` (`1 ≤ r`) in a nonempty finite simple graph
`G` forces `rectGridGraph r r` as a minor of `G`. -/
@[megatheorem_corollary]
theorem exists_isMinor_rectGridGraph_ten_of_isBramble :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {V : Type u} [Finite V] [Nonempty V] {G : SimpleGraph V} {ℬ : Set (Set V)},
        PaperLib.SimpleGraph.Bramble.IsBramble G ℬ → ∀ {r : ℕ}, 1 ≤ r →
          ⌈C * (r : ℝ) ^ (10 : ℝ)⌉₊ + 1 ≤ PaperLib.SimpleGraph.Bramble.brambleOrder ℬ →
          IsMinor (Combinatorics.Grid.rectGridGraph r r) G := by
  obtain ⟨C, hC⟩ := exists_isExcludedGridBound_ten.{u}
  exact ⟨C, hC.one_le, fun {V} _ _ {G} {ℬ} hℬ {_} hr hord ↦
    isMinor_rectGridGraph_of_isBramble_of_isExcludedGridBound hC hℬ hr hord⟩

end ChuzhoyTanGridForcing

/-! ### Minor packings, grid planarity, and the Planar-Minor Erdős–Pósa property -/

section MinorPackingAndErdosPosa

universe u v

/-- Non-vacuity and non-tautology witness for `SimpleGraph.HasMinorPacking` on `[Nontrivial]`
finite graphs: $K_4$ contains a $2$-packing of $K_2$-minors, whereas $K_3$ does not. -/
theorem exists_nontrivial_hasMinorPacking_and_not :
    HasMinorPacking (completeGraph (Fin 2)) (completeGraph (Fin 4)) 2 ∧
      ¬ HasMinorPacking (completeGraph (Fin 2)) (completeGraph (Fin 3)) 2 := by
  constructor
  · let f : Fin 2 → Fin 2 → Fin 4 := fun
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => 2
      | 1, 1 => 3
    have hfinj : ∀ i₁ i₂ u₁ u₂, f i₁ u₁ = f i₂ u₂ → i₁ = i₂ ∧ u₁ = u₂ := by decide
    refine ⟨fun i u ↦ {f i u}, fun i ↦ ⟨fun _ ↦ Set.singleton_nonempty _,
      fun _ ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨f i _, rfl⟩⟩⟩,
      fun u v hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (hfinj i i u v h).2,
      fun {u v} hadj ↦ ⟨f i u, rfl, f i v, rfl, fun h ↦ hadj (hfinj i i u v h).2⟩⟩,
      fun i j hij ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := Set.mem_iUnion.mp hv₁
    obtain ⟨u₂, hu₂⟩ := Set.mem_iUnion.mp hv₂
    exact hij (hfinj i j u₁ u₂
      ((Set.mem_singleton_iff.mp hu₁).symm.trans (Set.mem_singleton_iff.mp hu₂))).1
  · rintro ⟨B, hB, hdisj⟩
    let pick : Fin 2 × Fin 2 → Fin 3 := fun p ↦ ((hB p.1).nonempty p.2).some
    have hpinj : Function.Injective pick := by
      rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq
      have h1 : pick (i₁, u₁) ∈ B i₁ u₁ := ((hB i₁).nonempty u₁).some_mem
      have h2 : pick (i₁, u₁) ∈ B i₂ u₂ := heq ▸ ((hB i₂).nonempty u₂).some_mem
      by_cases hi : i₁ = i₂
      · subst hi
        by_contra hne
        have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg (Prod.mk i₁) h)
        exact Set.disjoint_left.mp ((hB i₁).disjoint hu) h1 h2
      · exact (Set.disjoint_left.mp (hdisj hi)
          (Set.mem_iUnion.mpr ⟨u₁, h1⟩) (Set.mem_iUnion.mpr ⟨u₂, h2⟩)).elim
    have hcard := Fintype.card_le_of_injective pick hpinj
    norm_num at hcard

/-- Finiteness-sharpness witness under standard Lean axioms for the Planar-Minor Erdős–Pósa
Theorem: the countably infinite complete graph `(⊤ : SimpleGraph ℕ)` is not topologically planar,
yet satisfies `HasMinorErdosPosaProperty` on finite host graphs with `f k = 0` because no finite
graph contains $K_\infty$ as a minor. -/
theorem hasMinorErdosPosaProperty_top_nat_and_not_isTopologicallyPlanar :
    HasMinorErdosPosaProperty.{u} (⊤ : SimpleGraph ℕ) ∧
      ¬ (⊤ : SimpleGraph ℕ).IsTopologicallyPlanar := by
  refine ⟨⟨fun _ ↦ 0, fun {V} _ G _ _ ↦ Or.inr ⟨∅, by simp, ?_⟩⟩, fun hP ↦ ?_⟩
  · exact isKInfMinorFree_of_finite (G.induce (∅ : Set V)ᶜ)
  · let f : Copy (completeGraph (Fin 5)) (⊤ : SimpleGraph ℕ) :=
      { toHom :=
          { toFun := Fin.val
            map_rel' := fun h ↦ Fin.val_injective.ne h }
        injective' := Fin.val_injective }
    exact not_isTopologicallyPlanar_completeGraph_fin5 (f.isTopologicallyPlanar hP)

/-- **Robertson–Seymour Planar-Minor Erdős–Pósa Theorem** (N. Robertson and P. D. Seymour,
*Graph minors. V. Excluding a planar graph*, *J. Combin. Theory Ser. B* **41** (1986), no. 1,
92–114, Theorem (8.8), doi:10.1016/0095-8956(86)90030-4): a nonempty finite simple graph `H` on
`Fin n` (`0 < n`) satisfies the Erdős–Pósa minor packing–covering property if and only if `H` is
topologically planar. -/
theorem hasMinorErdosPosaProperty_iff_isTopologicallyPlanar_fin {n : ℕ} (hn : 0 < n)
    (H : SimpleGraph (Fin n)) :
    HasMinorErdosPosaProperty.{0} H ↔ H.IsTopologicallyPlanar :=
  GridMinor.hasMinorErdosPosaProperty_iff_isTopologicallyPlanar_fin_proof hn H

/-- Universe-polymorphic **Robertson–Seymour Planar-Minor Erdős–Pósa Theorem**: a nonempty finite
simple graph `H` on `W : Type u` satisfies `HasMinorErdosPosaProperty.{v} H` if and only if `H` is
topologically planar. -/
theorem hasMinorErdosPosaProperty_iff_isTopologicallyPlanar {W : Type u} [Finite W] [Nonempty W]
    (H : SimpleGraph W) :
    HasMinorErdosPosaProperty.{v} H ↔ H.IsTopologicallyPlanar := by
  let eqv : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let H₀ : SimpleGraph (Fin (Nat.card W)) := H.comap eqv.symm
  let e : H₀ ≃g H := Iso.comap eqv.symm H
  rw [hasMinorErdosPosaProperty_iff_zero, ← e.hasMinorErdosPosaProperty_iff,
    ← e.isTopologicallyPlanar_iff]
  exact hasMinorErdosPosaProperty_iff_isTopologicallyPlanar_fin Nat.card_pos H₀

/-- Forward direction of the Planar-Minor Erdős–Pósa Theorem: every nonempty finite topologically
planar simple graph satisfies the Erdős–Pósa property for minors. -/
theorem hasMinorErdosPosaProperty_of_isTopologicallyPlanar {W : Type u} [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hH : H.IsTopologicallyPlanar) :
    HasMinorErdosPosaProperty.{v} H :=
  (hasMinorErdosPosaProperty_iff_isTopologicallyPlanar H).mpr hH

/-- Converse direction of the Planar-Minor Erdős–Pósa Theorem: no nonempty finite non-planar simple
graph satisfies the Erdős–Pósa property for minors. -/
theorem not_hasMinorErdosPosaProperty_of_not_isTopologicallyPlanar {W : Type u} [Finite W]
    [Nonempty W] {H : SimpleGraph W} (hH : ¬ H.IsTopologicallyPlanar) :
    ¬ HasMinorErdosPosaProperty.{v} H :=
  fun h ↦ hH ((hasMinorErdosPosaProperty_iff_isTopologicallyPlanar H).mp h)

/-- Every finite rectangular grid graph `Combinatorics.Grid.rectGridGraph m n` satisfies the
Erdős–Pósa property for minors. -/
theorem hasMinorErdosPosaProperty_rectGridGraph (m n : ℕ) :
    HasMinorErdosPosaProperty.{u} (Combinatorics.Grid.rectGridGraph m n) := by
  by_cases hmn : 0 < m ∧ 0 < n
  · have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hmn.1⟩, ⟨0, hmn.2⟩)⟩
    exact hasMinorErdosPosaProperty_of_isTopologicallyPlanar
      (isTopologicallyPlanar_rectGridGraph m n)
  · have : IsEmpty (Fin m × Fin n) := ⟨fun p ↦ hmn ⟨lt_of_le_of_lt (Nat.zero_le _) p.1.isLt,
      lt_of_le_of_lt (Nat.zero_le _) p.2.isLt⟩⟩
    exact hasMinorErdosPosaProperty_of_subsingleton _

/-- Every cycle graph `cycleGraph n` satisfies the Erdős–Pósa property for minors. -/
theorem hasMinorErdosPosaProperty_cycleGraph (n : ℕ) :
    HasMinorErdosPosaProperty.{u} (cycleGraph n) := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact hasMinorErdosPosaProperty_of_isTopologicallyPlanar (isTopologicallyPlanar_cycleGraph n)
  · have : IsEmpty (Fin n) := ⟨fun i ↦ hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
    exact hasMinorErdosPosaProperty_of_subsingleton _

/-- The complete graph $K_4$ (`completeGraph (Fin 4)`) satisfies the Erdős–Pósa property for minors.
-/
theorem hasMinorErdosPosaProperty_completeGraph_fin4 :
    HasMinorErdosPosaProperty.{u} (completeGraph (Fin 4)) :=
  hasMinorErdosPosaProperty_of_isTopologicallyPlanar isTopologicallyPlanar_completeGraph_fin4

/-- Every finite simple graph on at most $4$ vertices satisfies the Erdős–Pósa property
for minors. -/
theorem hasMinorErdosPosaProperty_of_card_le_four {W : Type u} [Finite W]
    (H : SimpleGraph W) (hcard : Nat.card W ≤ 4) :
    HasMinorErdosPosaProperty.{v} H := by
  rcases isEmpty_or_nonempty W with hE | hNE
  · exact hasMinorErdosPosaProperty_of_subsingleton H
  · exact hasMinorErdosPosaProperty_of_isTopologicallyPlanar
      (isTopologicallyPlanar_of_card_le_four H hcard)

/-- The complete graph $K_5$ (`completeGraph (Fin 5)`) fails the Erdős–Pósa property for minors. -/
theorem not_hasMinorErdosPosaProperty_completeGraph_fin5 :
    ¬ HasMinorErdosPosaProperty.{u} (completeGraph (Fin 5)) :=
  not_hasMinorErdosPosaProperty_of_not_isTopologicallyPlanar
    not_isTopologicallyPlanar_completeGraph_fin5

/-- The complete bipartite graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`) fails the
Erdős–Pósa property for minors. -/
theorem not_hasMinorErdosPosaProperty_completeBipartiteGraph_fin3 :
    ¬ HasMinorErdosPosaProperty.{u} (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  not_hasMinorErdosPosaProperty_of_not_isTopologicallyPlanar
    not_isTopologicallyPlanar_completeBipartiteGraph_fin3

/-- The Petersen graph (`SimpleGraph.petersenGraph`) fails the Erdős–Pósa property for minors. -/
theorem not_hasMinorErdosPosaProperty_petersenGraph :
    ¬ HasMinorErdosPosaProperty.{u} petersenGraph :=
  not_hasMinorErdosPosaProperty_of_not_isTopologicallyPlanar
    not_isTopologicallyPlanar_petersenGraph

end MinorPackingAndErdosPosa

end PaperLib.SimpleGraph
