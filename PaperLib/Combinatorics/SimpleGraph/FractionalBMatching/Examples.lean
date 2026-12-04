module

public import PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Concrete Examples for Integral and Fractional $b$-Matchings

Concrete finite and infinite graph examples illustrating integral $b$-matchings and the fractional
$b$-matching polytope from `PaperLib.Combinatorics.SimpleGraph.FractionalBMatching.Basic`, proved
under standard Lean axioms:

- **Complete graph `K₃ = (⊤ : SimpleGraph (Fin 3))`**: the uniform `1 / 2` vector
  `PaperLib.SimpleGraph.k3HalfBMatching` has incident weight sum `1` at every vertex, is a
  non-integral extreme point of `fractionalBMatchingPolytope (⊤ : SimpleGraph (Fin 3)) 1`, and
  maximizes the total edge weight at `3 / 2`; `(⊤ : SimpleGraph (Fin 3)).edgeSet` is an integral
  `2`-matching but not a `1`-matching.
- **Even cycle `C₄ = cycleGraph 4` and path `P₄ = pathGraph 4`**: both are bipartite, so every
  extreme point of `fractionalBMatchingPolytope _ 1` is integral; on `C₄`, the uniform `1 / 2`
  vector `PaperLib.SimpleGraph.c4HalfBMatching` lies in
  `fractionalBMatchingPolytope (cycleGraph 4) 1` with incident sum `1` at every vertex yet is not
  an extreme point; on `P₄`, `{s(0, 1), s(2, 3)}`
  is an integral `1`-matching and `(pathGraph 4).edgeSet` is an integral `2`-matching but not a
  `1`-matching.
- **Infinite complete graph `(⊤ : SimpleGraph ℕ)`**: for every capacity function `b : ℕ → ℕ`, the
  full edge set `(⊤ : SimpleGraph ℕ).edgeSet` is not a `b`-matching because vertex `0` has
  infinitely many incident edges.

## Main declarations

- `PaperLib.SimpleGraph.k3HalfBMatching`, `PaperLib.SimpleGraph.k3HalfBMatching_apply`,
  `PaperLib.SimpleGraph.extendEdgeWeight_k3HalfBMatching`,
  `PaperLib.SimpleGraph.incidentWeightSum_k3HalfBMatching`,
  `PaperLib.SimpleGraph.k3HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope`,
  `PaperLib.SimpleGraph.k3HalfBMatching_notMem_intPoints`,
  `PaperLib.SimpleGraph.isMaxOn_sum_k3HalfBMatching`,
  `PaperLib.SimpleGraph.isBMatching_edgeSet_top_fin_three_two`,
  `PaperLib.SimpleGraph.not_isBMatching_edgeSet_top_fin_three_one`.
- `PaperLib.SimpleGraph.c4HalfBMatching`, `PaperLib.SimpleGraph.c4HalfBMatching_apply`,
  `PaperLib.SimpleGraph.incidentWeightSum_c4HalfBMatching`,
  `PaperLib.SimpleGraph.c4HalfBMatching_mem_and_notMem_extremePoints`,
  `PaperLib.SimpleGraph.extremePoints_fractionalBMatchingPolytope_cycleGraph_four_subset_intPoints`,
  `PaperLib.SimpleGraph.extremePoints_fractionalBMatchingPolytope_pathGraph_four_subset_intPoints`,
  `PaperLib.SimpleGraph.isBMatching_pathGraph_four_one`,
  `PaperLib.SimpleGraph.isBMatching_edgeSet_pathGraph_four_two`,
  `PaperLib.SimpleGraph.not_isBMatching_edgeSet_pathGraph_four_one`.
- `PaperLib.SimpleGraph.not_isBMatching_edgeSet_top_nat`.

## References

- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, J. Res. Nat. Bur. Standards
  Sect. B **69B** (1965), 125–130, DOI `10.6028/jres.069b.013`.
- W. R. Pulleyblank, *Fractional matchings and the Edmonds–Gallai theorem*, Discrete Appl. Math.
  **16** (1987), no. 1, 51–58, DOI `10.1016/0166-218x(87)90053-9`.
- J.-M. Bourjolly and W. R. Pulleyblank, *König–Egerváry graphs, 2-bicritical graphs and
  fractional matchings*, Discrete Appl. Math. **24** (1989), 63–82,
  DOI `10.1016/0166-218x(92)90273-d`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
- L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  DOI `10.1090/chel/367`.
-/

open Set
open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Complete graph $K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$ -/

section K3Examples

/-- The uniform `1 / 2` edge-weight vector on `K₃ = (⊤ : SimpleGraph (Fin 3))`. -/
@[expose] public noncomputable def k3HalfBMatching : (⊤ : SimpleGraph (Fin 3)).edgeSet → ℝ :=
  fun _ ↦ 1 / 2

/-- Pointwise evaluation of `PaperLib.SimpleGraph.k3HalfBMatching`. -/
@[simp, grind =] public theorem k3HalfBMatching_apply (e : (⊤ : SimpleGraph (Fin 3)).edgeSet) :
    k3HalfBMatching e = 1 / 2 := rfl

/-- Zero-extending `k3HalfBMatching` to `Sym2 (Fin 3) → ℝ` recovers `SimpleGraph.k3HalfMatching`. -/
public theorem extendEdgeWeight_k3HalfBMatching :
    extendEdgeWeight (⊤ : SimpleGraph (Fin 3)) k3HalfBMatching = k3HalfMatching := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  by_cases huv : u = v <;> simp [extendEdgeWeight_apply, huv]

/-- At every vertex of `K₃`, `k3HalfBMatching` has incident weight sum `1`. -/
public theorem incidentWeightSum_k3HalfBMatching (v : Fin 3) :
    incidentWeightSum (⊤ : SimpleGraph (Fin 3)) k3HalfBMatching v = 1 := by
  rw [incidentWeightSum_eq_sum_incidenceFinset]
  simp only [k3HalfBMatching_apply, Finset.sum_const, Finset.card_attach,
    card_incidenceFinset_eq_degree]
  have hdeg : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by fin_cases v <;> decide
  rw [hdeg]; norm_num

/-- On `K₃`, `k3HalfBMatching` is an extreme point of the unit-capacity fractional `b`-matching
polytope. -/
public theorem k3HalfBMatching_mem_extremePoints_fractionalBMatchingPolytope :
    k3HalfBMatching ∈
      (fractionalBMatchingPolytope (⊤ : SimpleGraph (Fin 3)) 1).extremePoints ℝ := by
  rw [mem_extremePoints_fractionalBMatchingPolytope_one_iff, extendEdgeWeight_k3HalfBMatching]
  exact k3HalfMatching_mem_extremePoints_fractionalMatchingPolytope

/-- `k3HalfBMatching` is not an integer vector in `intPoints (⊤ : SimpleGraph (Fin 3)).edgeSet`. -/
public theorem k3HalfBMatching_notMem_intPoints :
    k3HalfBMatching ∉ intPoints (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  intro hint; have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hint ⟨s(0, 1), hadj⟩
  have htwo : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    simp only [k3HalfBMatching_apply] at hk; push_cast; linarith
  have hk2 : 2 * k = 1 := Int.cast_injective htwo
  omega

/-- On `K₃`, `k3HalfBMatching` maximizes total edge weight over
`fractionalBMatchingPolytope (⊤ : SimpleGraph (Fin 3)) 1`. -/
public theorem isMaxOn_sum_k3HalfBMatching :
    IsMaxOn (fun z ↦ ∑ e, z e) (fractionalBMatchingPolytope (⊤ : SimpleGraph (Fin 3)) 1)
      k3HalfBMatching := by
  intro z hz
  rcases mem_fractionalBMatchingPolytope_iff.mp hz with ⟨_, _, hzdeg⟩
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by decide
  have hsum_z := sum_incidentWeightSum (⊤ : SimpleGraph (Fin 3)) z
  have hle3 : ∑ v : Fin 3, incidentWeightSum (⊤ : SimpleGraph (Fin 3)) z v ≤ 3 :=
    (Finset.sum_le_sum fun v _ ↦ hzdeg v).trans_eq (by norm_num)
  have hsum_k3 :
      ∑ e ∈ (Finset.univ : Finset (⊤ : SimpleGraph (Fin 3)).edgeSet), k3HalfBMatching e =
        3 / 2 := by
    simp only [k3HalfBMatching_apply, Finset.sum_const, Finset.card_univ, hcard]; norm_num
  change (∑ e, z e) ≤ ∑ e, k3HalfBMatching e
  linarith

/-- The full edge set of `K₃` is an integral `2`-matching. -/
public theorem isBMatching_edgeSet_top_fin_three_two :
    IsBMatching (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 2) (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  rw [← coe_edgeFinset, isBMatching_coe_iff]
  exact ⟨Finset.Subset.refl _, fun v ↦ by fin_cases v <;> decide⟩

/-- The full edge set of `K₃` is not an integral `1`-matching. -/
public theorem not_isBMatching_edgeSet_top_fin_three_one :
    ¬ IsBMatching (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  rw [← coe_edgeFinset, isBMatching_coe_iff]
  intro ⟨_, hdeg⟩
  have h0 := hdeg 0
  revert h0
  decide

end K3Examples

/-! ### 2. Even cycle $C_4 = \mathrm{cycleGraph}\ 4$ and path $P_4 = \mathrm{pathGraph}\ 4$ -/

section C4P4Examples

/-- The uniform `1 / 2` edge-weight vector on `C₄ = cycleGraph 4` over `Fin 4`. -/
@[expose] public noncomputable def c4HalfBMatching : (cycleGraph 4).edgeSet → ℝ := fun _ ↦ 1 / 2

/-- Pointwise evaluation of `PaperLib.SimpleGraph.c4HalfBMatching`. -/
@[simp, grind =] public theorem c4HalfBMatching_apply (e : (cycleGraph 4).edgeSet) :
    c4HalfBMatching e = 1 / 2 := rfl

/-- At every vertex of `C₄ = cycleGraph 4`, `c4HalfBMatching` has incident weight sum `1`. -/
public theorem incidentWeightSum_c4HalfBMatching (v : Fin 4) :
    incidentWeightSum (cycleGraph 4) c4HalfBMatching v = 1 := by
  rw [incidentWeightSum_eq_sum_incidenceFinset]
  simp only [c4HalfBMatching_apply, Finset.sum_const, Finset.card_attach,
    card_incidenceFinset_eq_degree, cycleGraph_degree_three_le (n := 1)]
  norm_num

/-- On the even cycle `C₄ = cycleGraph 4`, `c4HalfBMatching` belongs to
`fractionalBMatchingPolytope (cycleGraph 4) 1` with every vertex tight, yet is **not** an extreme
point. -/
public theorem c4HalfBMatching_mem_and_notMem_extremePoints :
    c4HalfBMatching ∈ fractionalBMatchingPolytope (cycleGraph 4) 1 ∧
      c4HalfBMatching ∉ (fractionalBMatchingPolytope (cycleGraph 4) 1).extremePoints ℝ := by
  refine ⟨mem_fractionalBMatchingPolytope_iff.mpr ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun v ↦ (incidentWeightSum_c4HalfBMatching v).le⟩, fun hext ↦ ?_⟩
  have hb : (cycleGraph 4).IsBipartite :=
    _root_.SimpleGraph.IsBipartite.cycleGraph_of_even (by decide : Even 4)
  have hint := IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints hb hext
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  obtain ⟨k, hk⟩ := mem_intPoints_iff.mp hint ⟨s(0, 1), hadj⟩
  have htwo : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    simp only [c4HalfBMatching_apply] at hk; push_cast; linarith
  have hk2 : 2 * k = 1 := Int.cast_injective htwo
  omega

/-- Every extreme point of `fractionalBMatchingPolytope (cycleGraph 4) 1` is integral. -/
public theorem extremePoints_fractionalBMatchingPolytope_cycleGraph_four_subset_intPoints :
    (fractionalBMatchingPolytope (cycleGraph 4) 1).extremePoints ℝ ⊆
      intPoints (cycleGraph 4).edgeSet :=
  IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints
    (_root_.SimpleGraph.IsBipartite.cycleGraph_of_even (by decide : Even 4))

/-- Every extreme point of `fractionalBMatchingPolytope (pathGraph 4) 1` is integral. -/
public theorem extremePoints_fractionalBMatchingPolytope_pathGraph_four_subset_intPoints :
    (fractionalBMatchingPolytope (pathGraph 4) 1).extremePoints ℝ ⊆
      intPoints (pathGraph 4).edgeSet :=
  IsBipartite.extremePoints_fractionalBMatchingPolytope_one_subset_intPoints
    (_root_.SimpleGraph.IsBipartite.pathGraph 4)

/-- The disjoint edge pair `{s(0, 1), s(2, 3)}` is an integral `1`-matching in `pathGraph 4`. -/
public theorem isBMatching_pathGraph_four_one :
    IsBMatching (pathGraph 4) (fun _ ↦ 1) ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
  rw [isBMatching_coe_iff]
  exact ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩

/-- The full edge set of `P₄ = pathGraph 4` is an integral `2`-matching. -/
public theorem isBMatching_edgeSet_pathGraph_four_two :
    IsBMatching (pathGraph 4) (fun _ ↦ 2) (pathGraph 4).edgeSet := by
  rw [← coe_edgeFinset, isBMatching_coe_iff]
  exact ⟨Finset.Subset.refl _, fun v ↦ by fin_cases v <;> decide⟩

/-- The full edge set of `P₄ = pathGraph 4` is not an integral `1`-matching. -/
public theorem not_isBMatching_edgeSet_pathGraph_four_one :
    ¬ IsBMatching (pathGraph 4) (fun _ ↦ 1) (pathGraph 4).edgeSet := by
  rw [← coe_edgeFinset, isBMatching_coe_iff]
  intro ⟨_, hdeg⟩
  have h1 := hdeg 1
  revert h1
  decide

end C4P4Examples

/-! ### 3. Infinite complete graph $(\top : \mathrm{SimpleGraph}\ \mathbb{N})$ -/

section InfiniteExamples

/-- On the infinite complete graph `(⊤ : SimpleGraph ℕ)`, the full edge set is not an integral
`b`-matching for any vertex-capacity function `b : ℕ → ℕ`. -/
public theorem not_isBMatching_edgeSet_top_nat (b : ℕ → ℕ) :
    ¬ IsBMatching (⊤ : SimpleGraph ℕ) b (⊤ : SimpleGraph ℕ).edgeSet := by
  intro hM
  have hfin : ((⊤ : SimpleGraph ℕ).edgeSet ∩ (⊤ : SimpleGraph ℕ).incidenceSet 0).Finite :=
    hM.finite_inter_incidenceSet 0
  let f : ℕ → Sym2 ℕ := fun n ↦ s((0 : ℕ), n + 1)
  have hinj : Function.Injective f := by
    intro m n hmn
    simp only [f, Sym2.eq_iff] at hmn
    omega
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
  have hsub : Set.range f ⊆
      (⊤ : SimpleGraph ℕ).edgeSet ∩ (⊤ : SimpleGraph ℕ).incidenceSet 0 := by
    rintro _ ⟨n, rfl⟩
    have hne : (0 : ℕ) ≠ n + 1 := by omega
    exact ⟨(_root_.SimpleGraph.mem_edgeSet _).mpr hne,
      (_root_.SimpleGraph.mem_incidenceSet _ _ _).mpr hne⟩
  exact hinf (hfin.subset hsub)

end InfiniteExamples

end PaperLib.SimpleGraph
