module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.ExtremalGraphTheory.TuranEditStability
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import Mathlib.Algebra.Order.Chebyshev

/-!
# Non-$r$-Partite Extremal Numbers, Cone Extensions, List Coloring Bridges, and Stability

This module develops reusable foundations for non-$r$-partite edge and spectral Turán problems
on canonical `SimpleGraph` carriers, proved under standard Lean axioms:

1. **Non-$r$-partite extremal and spectral extremal numbers**:
   `PaperLib.SimpleGraph.nonPartiteExtremalNumber`,
   `PaperLib.SimpleGraph.IsNonPartiteEdgeExtremal`,
   `PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`,
   `PaperLib.SimpleGraph.IsNonPartiteSpectralExtremal`, upper/lower bound APIs, attainment
   (`PaperLib.SimpleGraph.exists_isNonPartiteEdgeExtremal`,
   `PaperLib.SimpleGraph.exists_isNonPartiteSpectralExtremal`), and comparison with
   `SimpleGraph.extremalNumber`.
2. **Cone / join extensions `(⊤ : SimpleGraph Unit).join H`**:
   `(k + 1)`-colorability equivalence (`PaperLib.SimpleGraph.colorable_join_unit_iff`), chromatic
   number shift (`PaperLib.SimpleGraph.chromaticNumber_join_unit`), edge-criticality preservation
   (`PaperLib.SimpleGraph.IsEdgeCritical.join_unit`,
   `PaperLib.SimpleGraph.IsEdgeCritical.join_unit_cone_edge`), and the neighborhood freeness /
   colorability criteria (`PaperLib.SimpleGraph.free_join_unit_of_forall_neighborSet_free`,
   `PaperLib.SimpleGraph.free_join_unit_of_forall_neighborSet_colorable`).
3. **List coloring bridges (`SimpleGraph.HasListColoring`)**:
   reusing `SimpleGraph.HasListColoring` from `PaperLib.Combinatorics.SimpleGraph.GallaiTree`
   (to avoid colliding with `SimpleGraph.IsListColorable` in
   `PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring`), this section provides
   the explicit function characterization
   `PaperLib.SimpleGraph.hasListColoring_iff_exists_mem_adj_ne`, list monotonicity
   `PaperLib.SimpleGraph.HasListColoring.mono`, induced/homomorphism pullbacks, and
   `SimpleGraph.Colorable` bridges.
4. **Spectral perturbation and asymptotic stability**:
   the $r$-partition cut count `PaperLib.SimpleGraph.partitionCutCount`, max-cut neighborhood
   inequality `PaperLib.SimpleGraph.card_filter_adj_le_of_forall_partitionCutCount_le`, the
   subgraph spectral perturbation bound
   `PaperLib.SimpleGraph.adjSpectralRadius_le_add_sqrt_two_mul_card_sdiff`, and asymptotic spectral
   stability `PaperLib.SimpleGraph.spectral_stability_free` (via
   `SimpleGraph.exists_cliqueFree_sub_of_free` from `TuranEditStability`).

## Main declarations

- `PaperLib.SimpleGraph.nonPartiteExtremalNumber`,
  `PaperLib.SimpleGraph.IsNonPartiteEdgeExtremal`,
  `PaperLib.SimpleGraph.exists_isNonPartiteEdgeExtremal`,
  `PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`,
  `PaperLib.SimpleGraph.IsNonPartiteSpectralExtremal`,
  `PaperLib.SimpleGraph.exists_isNonPartiteSpectralExtremal`.
- `PaperLib.SimpleGraph.colorable_join_unit_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_join_unit`,
  `PaperLib.SimpleGraph.IsEdgeCritical.join_unit`,
  `PaperLib.SimpleGraph.IsEdgeCritical.join_unit_cone_edge`,
  `PaperLib.SimpleGraph.free_join_unit_of_forall_neighborSet_free`,
  `PaperLib.SimpleGraph.free_join_unit_of_forall_neighborSet_colorable`.
- `PaperLib.SimpleGraph.hasListColoring_iff_exists_mem_adj_ne`,
  `PaperLib.SimpleGraph.HasListColoring.mono`,
  `PaperLib.SimpleGraph.HasListColoring.colorable`,
  `PaperLib.SimpleGraph.Colorable.hasListColoring_const`,
  `PaperLib.SimpleGraph.hasListColoring_const_univ_iff_colorable`.
- `PaperLib.SimpleGraph.partitionCutCount`,
  `PaperLib.SimpleGraph.card_filter_adj_le_of_forall_partitionCutCount_le`,
  `PaperLib.SimpleGraph.adjSpectralRadius_le_add_sqrt_two_mul_card_sdiff`,
  `PaperLib.SimpleGraph.spectral_stability_free`.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* V. Nikiforov, *Some Inequalities for the Largest Eigenvalue of a Graph*, Combin. Probab.
  Comput. **11** (2002), 179–189, `doi:10.1017/s0963548301004928`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
* R. Diestel, *Graph Theory*, Springer, Berlin, 2017, `doi:10.1007/978-3-662-53622-3`.
-/

public section

open SimpleGraph Finset
open scoped Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Non-`r`-Partite Edge and Spectral Extremal Numbers -/

section NonPartiteExtremal

variable {V W : Type*}

/-- The **non-$r$-partite Turán number** $\mathrm{ex}_{r+1}(n, F)$: the maximum number of edges
in an $F$-free, non-$r$-colorable simple graph on `Fin n` (`0` if no such graph exists). -/
noncomputable def nonPartiteExtremalNumber (F : SimpleGraph W) (r n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    F.Free G ∧ ¬ G.Colorable r ∧ G.edgeFinset.card = m}

/-- Definitional expansion of `PaperLib.SimpleGraph.nonPartiteExtremalNumber`. -/
theorem nonPartiteExtremalNumber_def (F : SimpleGraph W) (r n : ℕ) :
    nonPartiteExtremalNumber F r n = sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n))
      (_ : DecidableRel G.Adj), F.Free G ∧ ¬ G.Colorable r ∧ G.edgeFinset.card = m} := by rfl

/-- Boundedness above for the edge-count set defining
`PaperLib.SimpleGraph.nonPartiteExtremalNumber`. -/
theorem bddAbove_nonPartiteEdgeSet (F : SimpleGraph W) (r n : ℕ) :
    BddAbove {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      F.Free G ∧ ¬ G.Colorable r ∧ G.edgeFinset.card = m} :=
  ⟨n.choose 2, fun _ ⟨G, _, _, _, h⟩ ↦ h ▸ by
    simpa only [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two⟩

/-- A finite simple graph `G` on `V` is **non-$r$-partite edge-extremal** for forbidding `F` if `G`
is $F$-free, non-$r$-colorable, and maximizes `edgeFinset.card` among all $F$-free,
non-$r$-colorable simple graphs on `V`. -/
def IsNonPartiteEdgeExtremal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) (r : ℕ) : Prop :=
  F.Free G ∧ ¬ G.Colorable r ∧
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
      H.edgeFinset.card ≤ G.edgeFinset.card

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNonPartiteEdgeExtremal`. -/
theorem isNonPartiteEdgeExtremal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) (r : ℕ) :
    IsNonPartiteEdgeExtremal G F r = (F.Free G ∧ ¬ G.Colorable r ∧ ∀ (H : SimpleGraph V)
      [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
        H.edgeFinset.card ≤ G.edgeFinset.card) := by rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsNonPartiteEdgeExtremal`. -/
@[grind =]
theorem isNonPartiteEdgeExtremal_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} {r : ℕ} :
    IsNonPartiteEdgeExtremal G F r ↔ F.Free G ∧ ¬ G.Colorable r ∧ ∀ (H : SimpleGraph V)
      [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
        H.edgeFinset.card ≤ G.edgeFinset.card := by rfl

/-- Every $F$-free, non-$r$-colorable finite graph `G` on `V` has at most
`nonPartiteExtremalNumber F r (Fintype.card V)` edges. -/
theorem card_edgeFinset_le_nonPartiteExtremalNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : SimpleGraph W} {r : ℕ} (hfree : F.Free G)
    (hncol : ¬ G.Colorable r) :
    G.edgeFinset.card ≤ nonPartiteExtremalNumber F r (Fintype.card V) := by
  classical
  let iso : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
  exact le_csSup (bddAbove_nonPartiteEdgeSet F r (Fintype.card V))
    ⟨_, inferInstance, (free_congr_right iso).mp hfree,
      fun hcol ↦ hncol (hcol.of_hom iso.toHom), iso.card_edgeFinset_eq.symm⟩

/-- Upper-bound characterization for `PaperLib.SimpleGraph.nonPartiteExtremalNumber`. -/
theorem nonPartiteExtremalNumber_le_iff (F : SimpleGraph W) (r n m : ℕ) :
    nonPartiteExtremalNumber F r n ≤ m ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → ¬ G.Colorable r → G.edgeFinset.card ≤ m := by
  refine ⟨fun hle G _ hf hn ↦ ?_, fun hall ↦ csSup_le' fun _ ⟨G, _, hf, hn, h⟩ ↦ h ▸ hall G hf hn⟩
  have h := card_edgeFinset_le_nonPartiteExtremalNumber hf hn; rw [Fintype.card_fin] at h
  exact h.trans hle

/-- Witness lower bound for `PaperLib.SimpleGraph.nonPartiteExtremalNumber`. -/
theorem le_nonPartiteExtremalNumber_of_exists [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} {r n m : ℕ} (hcard : Fintype.card V = n) (hfree : F.Free G)
    (hncol : ¬ G.Colorable r) (hm : m ≤ G.edgeFinset.card) :
    m ≤ nonPartiteExtremalNumber F r n := by
  subst hcard; exact hm.trans (card_edgeFinset_le_nonPartiteExtremalNumber hfree hncol)

/-- Any edge-extremal graph on `Fin n` attains `nonPartiteExtremalNumber F r n`. -/
theorem IsNonPartiteEdgeExtremal.card_edgeFinset_eq {F : SimpleGraph W} {r n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsNonPartiteEdgeExtremal G F r) :
    G.edgeFinset.card = nonPartiteExtremalNumber F r n := by
  refine le_antisymm ?_ (csSup_le' fun _ ⟨H, _, hf, hn, h⟩ ↦ h ▸ hG.2.2 H hf hn)
  simpa only [Fintype.card_fin] using card_edgeFinset_le_nonPartiteExtremalNumber hG.1 hG.2.1

/-- Existence of a non-$r$-partite edge-extremal graph on `Fin n` whenever the admissible family is
nonempty. -/
theorem exists_isNonPartiteEdgeExtremal (F : SimpleGraph W) (r n : ℕ)
    (hex : ∃ G : SimpleGraph (Fin n), F.Free G ∧ ¬ G.Colorable r) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsNonPartiteEdgeExtremal G F r ∧ G.edgeFinset.card = nonPartiteExtremalNumber F r n := by
  classical
  obtain ⟨G₀, hf₀, hn₀⟩ := hex
  have hmem : nonPartiteExtremalNumber F r n ∈
      {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        F.Free G ∧ ¬ G.Colorable r ∧ G.edgeFinset.card = m} :=
    Nat.sSup_mem ⟨G₀.edgeFinset.card, G₀, inferInstance, hf₀, hn₀, rfl⟩
      (bddAbove_nonPartiteEdgeSet F r n)
  obtain ⟨G, dG, hf, hn, he⟩ := hmem
  refine ⟨G, dG, ⟨hf, hn, fun H _ hHf hHn ↦ ?_⟩, he⟩
  have hle := card_edgeFinset_le_nonPartiteExtremalNumber hHf hHn
  rw [Fintype.card_fin] at hle; rwa [he]

/-- Comparison with the classical Turán number:
`nonPartiteExtremalNumber F r n ≤ extremalNumber n F`. -/
theorem nonPartiteExtremalNumber_le_extremalNumber (F : SimpleGraph W) (r n : ℕ) :
    nonPartiteExtremalNumber F r n ≤ extremalNumber n F := by
  rw [nonPartiteExtremalNumber_le_iff]; intro G _ hf _
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf

/-- The **non-$r$-partite spectral Turán number** $\mathrm{spex}_{r+1}(n, F)$: the supremum of
adjacency spectral radii over $F$-free, non-$r$-colorable simple graphs on `Fin n`
(`0` if empty). -/
noncomputable def nonPartiteSpectralExtremalNumber (F : SimpleGraph W) (r n : ℕ) : ℝ :=
  sSup {ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    F.Free G ∧ ¬ G.Colorable r ∧ G.adjSpectralRadius = ρ}

/-- Definitional expansion of `PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`. -/
theorem nonPartiteSpectralExtremalNumber_def (F : SimpleGraph W) (r n : ℕ) :
    nonPartiteSpectralExtremalNumber F r n = sSup {ρ : ℝ | ∃ (G : SimpleGraph (Fin n))
      (_ : DecidableRel G.Adj), F.Free G ∧ ¬ G.Colorable r ∧ G.adjSpectralRadius = ρ} := by rfl

private lemma finite_simpleGraph_fin (n : ℕ) : Finite (SimpleGraph (Fin n)) :=
  Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

/-- Finiteness of the spectral-radius set defining
`PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`. -/
theorem finite_nonPartiteSpectralSet (F : SimpleGraph W) (r n : ℕ) :
    {ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      F.Free G ∧ ¬ G.Colorable r ∧ G.adjSpectralRadius = ρ}.Finite := by
  classical
  have hfin : Finite (SimpleGraph (Fin n)) := finite_simpleGraph_fin n
  refine (Set.finite_range fun G : SimpleGraph (Fin n) ↦
    @adjSpectralRadius (Fin n) _ G (Classical.decRel G.Adj)).subset ?_
  rintro ρ ⟨G, decG, _, _, rfl⟩; exact ⟨G, adjSpectralRadius_congr (Classical.decRel G.Adj) decG⟩

/-- Boundedness above for the spectral-radius set defining
`PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`. -/
theorem bddAbove_nonPartiteSpectralSet (F : SimpleGraph W) (r n : ℕ) :
    BddAbove {ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      F.Free G ∧ ¬ G.Colorable r ∧ G.adjSpectralRadius = ρ} :=
  (finite_nonPartiteSpectralSet F r n).bddAbove

/-- A finite simple graph `G` on `V` is **non-$r$-partite spectral-extremal** for forbidding `F` if
`G` is $F$-free, non-$r$-colorable, and maximizes `adjSpectralRadius` among all $F$-free,
non-$r$-colorable simple graphs on `V`. -/
def IsNonPartiteSpectralExtremal [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) (r : ℕ) : Prop :=
  F.Free G ∧ ¬ G.Colorable r ∧
    ∀ (H : SimpleGraph V) [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
      H.adjSpectralRadius ≤ G.adjSpectralRadius

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNonPartiteSpectralExtremal`. -/
theorem isNonPartiteSpectralExtremal_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : SimpleGraph W) (r : ℕ) :
    IsNonPartiteSpectralExtremal G F r = (F.Free G ∧ ¬ G.Colorable r ∧ ∀ (H : SimpleGraph V)
      [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
        H.adjSpectralRadius ≤ G.adjSpectralRadius) := by rfl

/-- Equivalence unfolding `PaperLib.SimpleGraph.IsNonPartiteSpectralExtremal`. -/
@[grind =]
theorem isNonPartiteSpectralExtremal_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : SimpleGraph W} {r : ℕ} :
    IsNonPartiteSpectralExtremal G F r ↔ F.Free G ∧ ¬ G.Colorable r ∧ ∀ (H : SimpleGraph V)
      [DecidableRel H.Adj], F.Free H → ¬ H.Colorable r →
        H.adjSpectralRadius ≤ G.adjSpectralRadius := by rfl

/-- Every $F$-free, non-$r$-colorable finite graph `G` on `V` has spectral radius at most
`nonPartiteSpectralExtremalNumber F r (Fintype.card V)`. -/
theorem adjSpectralRadius_le_nonPartiteSpectralExtremalNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : SimpleGraph W} {r : ℕ} (hfree : F.Free G)
    (hncol : ¬ G.Colorable r) :
    G.adjSpectralRadius ≤ nonPartiteSpectralExtremalNumber F r (Fintype.card V) := by
  classical
  let iso : G ≃g G.map (Fintype.equivFin V).toEmbedding := Iso.map (Fintype.equivFin V) G
  exact le_csSup (bddAbove_nonPartiteSpectralSet F r (Fintype.card V))
    ⟨_, inferInstance, (free_congr_right iso).mp hfree,
      fun hcol ↦ hncol (hcol.of_hom iso.toHom), iso.adjSpectralRadius_eq.symm⟩

/-- Upper-bound characterization for `PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber` when
the admissible family on `Fin n` is nonempty. -/
theorem nonPartiteSpectralExtremalNumber_le_iff (F : SimpleGraph W) (r n : ℕ) (x : ℝ)
    (hex : ∃ G : SimpleGraph (Fin n), F.Free G ∧ ¬ G.Colorable r) :
    nonPartiteSpectralExtremalNumber F r n ≤ x ↔
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → ¬ G.Colorable r → G.adjSpectralRadius ≤ x := by
  classical
  refine ⟨fun hle G _ hf hn ↦ ?_, fun hall ↦ ?_⟩
  · have h := adjSpectralRadius_le_nonPartiteSpectralExtremalNumber hf hn
    rw [Fintype.card_fin] at h; exact h.trans hle
  · obtain ⟨G₀, hf₀, hn₀⟩ := hex
    exact csSup_le ⟨G₀.adjSpectralRadius, G₀, inferInstance, hf₀, hn₀, rfl⟩
      fun _ ⟨G, _, hf, hn, h⟩ ↦ h ▸ hall G hf hn

/-- Witness lower bound for `PaperLib.SimpleGraph.nonPartiteSpectralExtremalNumber`. -/
theorem le_nonPartiteSpectralExtremalNumber_of_exists [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : SimpleGraph W} {r n : ℕ} {x : ℝ} (hcard : Fintype.card V = n)
    (hfree : F.Free G) (hncol : ¬ G.Colorable r) (hx : x ≤ G.adjSpectralRadius) :
    x ≤ nonPartiteSpectralExtremalNumber F r n := by
  subst hcard; exact hx.trans (adjSpectralRadius_le_nonPartiteSpectralExtremalNumber hfree hncol)

/-- Any spectral-extremal graph on `Fin n` attains `nonPartiteSpectralExtremalNumber F r n`. -/
theorem IsNonPartiteSpectralExtremal.adjSpectralRadius_eq {F : SimpleGraph W} {r n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsNonPartiteSpectralExtremal G F r) :
    G.adjSpectralRadius = nonPartiteSpectralExtremalNumber F r n := by
  refine le_antisymm ?_ (csSup_le ⟨G.adjSpectralRadius, G, inferInstance, hG.1, hG.2.1, rfl⟩
    fun _ ⟨H, _, hf, hn, h⟩ ↦ h ▸ hG.2.2 H hf hn)
  simpa only [Fintype.card_fin] using
    adjSpectralRadius_le_nonPartiteSpectralExtremalNumber hG.1 hG.2.1

/-- Existence of a non-$r$-partite spectral-extremal graph on `Fin n` whenever the admissible family
is nonempty. -/
theorem exists_isNonPartiteSpectralExtremal (F : SimpleGraph W) (r n : ℕ)
    (hex : ∃ G : SimpleGraph (Fin n), F.Free G ∧ ¬ G.Colorable r) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsNonPartiteSpectralExtremal G F r ∧
      G.adjSpectralRadius = nonPartiteSpectralExtremalNumber F r n := by
  classical
  obtain ⟨G₀, hf₀, hn₀⟩ := hex
  let S := (finite_nonPartiteSpectralSet F r n).toFinset
  have hS_ne : S.Nonempty := ⟨G₀.adjSpectralRadius,
    (finite_nonPartiteSpectralSet F r n).mem_toFinset.mpr ⟨G₀, inferInstance, hf₀, hn₀, rfl⟩⟩
  have hm_mem := (finite_nonPartiteSpectralSet F r n).mem_toFinset.mp (S.max'_mem hS_ne)
  have hm_eq : S.max' hS_ne = nonPartiteSpectralExtremalNumber F r n := le_antisymm
    (le_csSup (bddAbove_nonPartiteSpectralSet F r n) hm_mem)
    (csSup_le ⟨G₀.adjSpectralRadius, G₀, inferInstance, hf₀, hn₀, rfl⟩ fun x hx ↦
      S.le_max' x ((finite_nonPartiteSpectralSet F r n).mem_toFinset.mpr hx))
  obtain ⟨G, decG, hfree, hncol, hρ⟩ := hm_mem
  refine ⟨G, decG, ⟨hfree, hncol, fun H _ hHf hHn ↦ ?_⟩, hρ.trans hm_eq⟩
  have hle := adjSpectralRadius_le_nonPartiteSpectralExtremalNumber hHf hHn
  rw [Fintype.card_fin, ← hm_eq, ← hρ] at hle; exact hle

end NonPartiteExtremal

/-! ### 2. Cone Extensions `(⊤ : SimpleGraph Unit).join H` and Neighborhood Criterion -/

section ConeJoin

variable {V W : Type*}

/-- Colorability of the cone graph `(⊤ : SimpleGraph Unit).join H`: it is `(k + 1)`-colorable if
and only if `H` is `k`-colorable. -/
theorem colorable_join_unit_iff {H : SimpleGraph W} {k : ℕ} :
    ((⊤ : SimpleGraph Unit).join H).Colorable (k + 1) ↔ H.Colorable k := by
  classical
  constructor
  · rintro ⟨c⟩
    let e : {x : Fin (k + 1) // x ≠ c (.inl ())} ≃ Fin k := Fintype.equivFinOfCardEq (by simp)
    refine ⟨Coloring.mk (fun w ↦
        e ⟨c (.inr w), fun h ↦ c.valid (join_adj_inl_inr () w) h.symm⟩) fun huv heq ↦ ?_⟩
    exact c.valid (join_adj_inr.mpr huv) (congrArg Subtype.val (e.injective heq))
  · rintro ⟨c⟩
    refine ⟨Coloring.mk (fun x ↦ match x with
      | .inl _ => Fin.last k | .inr w => (c w).castSucc) ?_⟩
    rintro (u | u) (v | v) huv
    · simp at huv
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact (Fin.castSucc_injective k).ne (c.valid huv)

/-- No cone graph `(⊤ : SimpleGraph Unit).join H` is `0`-colorable. -/
theorem not_colorable_zero_join_unit (H : SimpleGraph W) :
    ¬ ((⊤ : SimpleGraph Unit).join H).Colorable 0 := fun ⟨c⟩ ↦ Fin.elim0 (c (.inl ()))

/-- Suspending `H` with an apex increases its chromatic number by `1`:
`((⊤ : SimpleGraph Unit).join H).chromaticNumber = H.chromaticNumber + 1`. -/
theorem chromaticNumber_join_unit (H : SimpleGraph W) :
    ((⊤ : SimpleGraph Unit).join H).chromaticNumber = H.chromaticNumber + 1 := by
  let F := (⊤ : SimpleGraph Unit).join H
  rcases eq_or_ne H.chromaticNumber ⊤ with htop | hfin
  · rw [htop, top_add]; by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    rcases m with _ | k
    · exact not_colorable_zero_join_unit H (chromaticNumber_le_iff_colorable.mp hm.symm.le)
    · have hle := (colorable_join_unit_iff.mp
        (chromaticNumber_le_iff_colorable.mp hm.symm.le)).chromaticNumber_le
      rw [htop] at hle; exact (not_lt_of_ge hle) (ENat.natCast_lt_top k)
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
    have hle : F.chromaticNumber ≤ (k + 1 : ℕ) := (colorable_join_unit_iff.mpr
      (chromaticNumber_le_iff_colorable.mp hk.symm.le)).chromaticNumber_le
    have hge : (k + 1 : ℕ) ≤ F.chromaticNumber := by
      rcases eq_or_ne F.chromaticNumber ⊤ with hFtop | hFfin
      · simp [hFtop]
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hFfin
        rcases m with _ | m'
        · exact absurd (chromaticNumber_le_iff_colorable.mp hm.symm.le)
            (not_colorable_zero_join_unit H)
        · have hkm : k ≤ m' := Nat.cast_le.mp (hk.symm ▸ (colorable_join_unit_iff.mp
            (chromaticNumber_le_iff_colorable.mp hm.symm.le)).chromaticNumber_le)
          rw [← hm]; exact Nat.cast_le.mpr (Nat.succ_le_succ hkm)
    rw [← hk, ← Nat.cast_add_one]; exact le_antisymm hle hge

private def isoDeleteEdgesJoinUnitInr {H : SimpleGraph W} (u v : W) :
    ((⊤ : SimpleGraph Unit).join H).deleteEdges {s(Sum.inr u, Sum.inr v)} ≃g
      (⊤ : SimpleGraph Unit).join (H.deleteEdges {s(u, v)}) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    rintro (_ | a) (_ | b) <;>
      simp [deleteEdges_adj, Sum.inr.injEq, Sum.inl_ne_inr]

/-- Suspending an edge-critical graph preserves edge-criticality
(`PaperLib.SimpleGraph.IsEdgeCritical.join_unit`). -/
theorem IsEdgeCritical.join_unit {H : SimpleGraph W} (hH : H.IsEdgeCritical) :
    ((⊤ : SimpleGraph Unit).join H).IsEdgeCritical := by
  rw [isEdgeCritical_iff] at hH ⊢; obtain ⟨e, he, hlt⟩ := hH
  induction e using Sym2.ind with | _ u v =>
  have huv : H.Adj u v := H.mem_edgeSet.mp he
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  have hcol : (H.deleteEdges {s(u, v)}).Colorable k :=
    chromaticNumber_le_iff_colorable.mp hk.symm.le
  have hncol : ¬ H.Colorable k := fun hc ↦
    not_le_of_gt (by rwa [← hk] at hlt) hc.chromaticNumber_le
  refine ⟨s(Sum.inr u, Sum.inr v), huv, ?_⟩
  have hcol_del := (colorable_join_unit_iff.mpr hcol).of_hom (isoDeleteEdgesJoinUnitInr u v).toHom
  have hlt_join : ((k + 1 : ℕ) : ℕ∞) < ((⊤ : SimpleGraph Unit).join H).chromaticNumber := by
    by_contra hle; push Not at hle
    exact hncol (colorable_join_unit_iff.mp (chromaticNumber_le_iff_colorable.mp hle))
  exact lt_of_le_of_lt hcol_del.chromaticNumber_le hlt_join

/-- Cone-edge criticality: if `s(u, v)` is a critical edge of `H`, then the cone edge
`s(Sum.inl (), Sum.inr u)` is critical in `(⊤ : SimpleGraph Unit).join H`. -/
theorem IsEdgeCritical.join_unit_cone_edge {H : SimpleGraph W} {u v : W} (huv : H.Adj u v)
    (hcrit : (H.deleteEdges {s(u, v)}).chromaticNumber < H.chromaticNumber) :
    (((⊤ : SimpleGraph Unit).join H).deleteEdges {s(Sum.inl (), Sum.inr u)}).chromaticNumber <
      ((⊤ : SimpleGraph Unit).join H).chromaticNumber := by
  classical
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hcrit.ne_top
  obtain ⟨c⟩ : (H.deleteEdges {s(u, v)}).Colorable k :=
    chromaticNumber_le_iff_colorable.mp hk.symm.le
  have hncol : ¬ H.Colorable k := fun hc ↦
    not_le_of_gt (by rwa [← hk] at hcrit) hc.chromaticNumber_le
  have hcol_del : (((⊤ : SimpleGraph Unit).join H).deleteEdges
      {s(Sum.inl (), Sum.inr u)}).Colorable (k + 1) := by
    refine ⟨Coloring.mk (fun x ↦ match x with
      | .inl _ => Fin.last k | .inr w => if w = u then Fin.last k else (c w).castSucc) ?_⟩
    rintro (a | a) (b | b) hab <;> rw [deleteEdges_adj] at hab
    · simp at hab
    · by_cases hbu : b = u
      · subst hbu; exact absurd (by simp) hab.2
      · simp only [hbu, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne'
    · by_cases hau : a = u
      · subst hau; exact absurd (by simp [Sym2.eq_swap]) hab.2
      · simp only [hau, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne
    · by_cases hau : a = u <;> by_cases hbu : b = u
      · exact absurd (congrArg Sum.inr (hau.trans hbu.symm)) hab.1.ne
      · simp only [hau, hbu, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne'
      · simp only [hau, hbu, ↓reduceIte]; exact (Fin.castSucc_lt_last _).ne
      · simp only [hau, hbu, ↓reduceIte]
        have hne_uv : s(a, b) ≠ s(u, v) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> [exact hau rfl; exact hbu rfl]
        exact (Fin.castSucc_injective k).ne (c.valid (deleteEdges_adj.mpr ⟨hab.1, hne_uv⟩))
  have hlt_join : ((k + 1 : ℕ) : ℕ∞) < ((⊤ : SimpleGraph Unit).join H).chromaticNumber := by
    by_contra hle; push Not at hle
    exact hncol (colorable_join_unit_iff.mp (chromaticNumber_le_iff_colorable.mp hle))
  exact lt_of_le_of_lt hcol_del.chromaticNumber_le hlt_join

/-- Neighborhood freeness criterion: if every open neighborhood `G.induce (G.neighborSet v)` is
`H`-free, then `G` is `((⊤ : SimpleGraph Unit).join H)`-free. -/
theorem free_join_unit_of_forall_neighborSet_free {H : SimpleGraph W} {G : SimpleGraph V}
    (hfree : ∀ v : V, H.Free (G.induce (G.neighborSet v))) :
    ((⊤ : SimpleGraph Unit).join H).Free G := by
  rintro ⟨f⟩
  refine hfree (f (.inl ())) ⟨⟨⟨fun w ↦ ⟨f (.inr w), f.toHom.map_rel (join_adj_inl_inr () w)⟩,
    fun hab ↦ f.toHom.map_rel (join_adj_inr.mpr hab)⟩,
    fun _ _ hEq ↦ Sum.inr_injective (f.injective (congrArg Subtype.val hEq))⟩⟩

/-- Neighborhood colorability criterion: if `H` is not `k`-colorable and every open neighborhood
`G.induce (G.neighborSet v)` is `k`-colorable, then `G` is `((⊤ : SimpleGraph Unit).join H)`-free.
-/
theorem free_join_unit_of_forall_neighborSet_colorable {H : SimpleGraph W} {G : SimpleGraph V}
    {k : ℕ} (hncol : ¬ H.Colorable k)
    (hcol : ∀ v : V, (G.induce (G.neighborSet v)).Colorable k) :
    ((⊤ : SimpleGraph Unit).join H).Free G :=
  free_join_unit_of_forall_neighborSet_free fun v ↦ free_of_colorable hncol (hcol v)

/-- Chromatic-number form of the neighborhood colorability criterion: if
`H.chromaticNumber = (k + 1 : ℕ)` and every open neighborhood `G.induce (G.neighborSet v)` is
`k`-colorable, then `G` is `((⊤ : SimpleGraph Unit).join H)`-free. -/
theorem free_join_unit_of_forall_neighborSet_colorable_of_chromaticNumber {H : SimpleGraph W}
    {G : SimpleGraph V} {k : ℕ} (hχ : H.chromaticNumber = (k + 1 : ℕ))
    (hcol : ∀ v : V, (G.induce (G.neighborSet v)).Colorable k) :
    ((⊤ : SimpleGraph Unit).join H).Free G :=
  free_join_unit_of_forall_neighborSet_colorable
    (chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2 hcol

end ConeJoin

/-! ### 3. List Coloring Bridges (`SimpleGraph.HasListColoring`) -/

section ListColoring

variable {V W α : Type*}

/-- Explicit vertex-function characterization of `SimpleGraph.HasListColoring`
(`PaperLib.SimpleGraph.hasListColoring_iff_exists_mem_adj_ne`). -/
theorem hasListColoring_iff_exists_mem_adj_ne {G : SimpleGraph V} {L : V → Finset α} :
    G.HasListColoring L ↔
      ∃ c : V → α, (∀ v : V, c v ∈ L v) ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [hasListColoring_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc, fun _ _ h ↦ c.valid h⟩,
    fun ⟨c, hc, hadj⟩ ↦ ⟨Coloring.mk c fun h ↦ hadj h, hc⟩⟩

/-- Enlarging the color lists preserves `SimpleGraph.HasListColoring`
(`PaperLib.SimpleGraph.HasListColoring.mono`). -/
theorem HasListColoring.mono {G : SimpleGraph V} {L₁ L₂ : V → Finset α}
    (hL : ∀ v : V, L₁ v ⊆ L₂ v) (h : G.HasListColoring L₁) : G.HasListColoring L₂ :=
  let ⟨c, hc⟩ := h; ⟨c, fun v ↦ hL v (hc v)⟩

/-- Restricting a list coloring to an induced subgraph `G.induce S`. -/
theorem HasListColoring.induce {G : SimpleGraph V} {L : V → Finset α}
    (h : G.HasListColoring L) (S : Set V) : (G.induce S).HasListColoring (fun v : S ↦ L v.1) :=
  let ⟨c, hc⟩ := h; ⟨Coloring.mk (fun v ↦ c v.1) fun huv ↦ c.valid huv, fun v ↦ hc v.1⟩

/-- Pulling back a list coloring along a graph homomorphism `f : H →g G`. -/
theorem HasListColoring.comap_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : H →g G)
    {L : V → Finset α} (h : G.HasListColoring L) : H.HasListColoring (fun w ↦ L (f w)) :=
  let ⟨c, hc⟩ := h; ⟨c.comp f, fun w ↦ hc (f w)⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasListColoring`. -/
theorem Iso.hasListColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} : G.HasListColoring (fun v ↦ L (e v)) ↔ H.HasListColoring L := by
  refine ⟨fun h ↦ ?_, fun h ↦ HasListColoring.comap_hom e.toHom h⟩
  obtain ⟨c, hc⟩ := h
  refine ⟨Coloring.mk (fun w ↦ c (e.symm w)) fun huv ↦
    c.valid (e.symm.map_adj_iff.mpr huv), fun w ↦ ?_⟩
  have hw := hc (e.symm w); dsimp only at hw; rwa [e.apply_symm_apply] at hw

/-- If every list `L v` lies in a finite palette `S`, then `L`-list-colorability implies
`S.card`-colorability. -/
theorem HasListColoring.colorable_of_subset {G : SimpleGraph V} {L : V → Finset α} {S : Finset α}
    (hsub : ∀ v : V, L v ⊆ S) (h : G.HasListColoring L) : G.Colorable S.card := by
  obtain ⟨c, hc⟩ := h; let e : S ≃ Fin S.card := S.equivFin
  exact ⟨Coloring.mk (fun v ↦ e ⟨c v, hsub v (hc v)⟩) fun huv heq ↦
    c.valid huv (congrArg Subtype.val (e.injective heq))⟩

/-- Any `(Fin k)`-valued list coloring yields a `k`-coloring of `G`. -/
theorem HasListColoring.colorable {G : SimpleGraph V} {k : ℕ} {L : V → Finset (Fin k)}
    (h : G.HasListColoring L) : G.Colorable k :=
  let ⟨c, _⟩ := h; ⟨c⟩

/-- A `S.card`-colorable graph is list-colorable from the constant list `S`. -/
theorem Colorable.hasListColoring_const {G : SimpleGraph V} {S : Finset α}
    (h : G.Colorable S.card) : G.HasListColoring (fun _ ↦ S) := by
  obtain ⟨c⟩ := h; let e : Fin S.card ≃ S := S.equivFin.symm
  exact ⟨Coloring.mk (fun v ↦ (e (c v)).1) fun huv heq ↦
    c.valid huv (e.injective (Subtype.ext heq)), fun v ↦ (e (c v)).2⟩

/-- Constant full-palette list colorability is equivalent to ordinary `k`-colorability. -/
theorem hasListColoring_const_univ_iff_colorable (G : SimpleGraph V) (k : ℕ) :
    G.HasListColoring (fun _ : V ↦ (Finset.univ : Finset (Fin k))) ↔ G.Colorable k := by
  refine ⟨HasListColoring.colorable, fun h ↦ ?_⟩
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  rw [← hcard] at h; exact Colorable.hasListColoring_const h

end ListColoring

/-! ### 4. Spectral Perturbation and Asymptotic Spectral Stability -/

section SpectralStability

/-- Number of edges of `G` whose endpoints lie in different parts of `P : V → Fin r`. -/
def partitionCutCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (P : V → Fin r) : ℕ :=
  (G.edgeFinset.filter (fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (P u ≠ P v), fun _ _ ↦ by simp [ne_comm]⟩ e)).card

/-- Definitional expansion of `PaperLib.SimpleGraph.partitionCutCount`. -/
theorem partitionCutCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (P : V → Fin r) :
    partitionCutCount G P = (G.edgeFinset.filter (fun e ↦
      Sym2.lift ⟨fun u v ↦ decide (P u ≠ P v), fun _ _ ↦ by simp [ne_comm]⟩ e)).card := by rfl

/-- Ordered-pair double-counting identity `2 * partitionCutCount G P`. -/
theorem two_mul_partitionCutCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (P : V → Fin r) :
    2 * partitionCutCount G P =
      ∑ u : V, ∑ v : V, if G.Adj u v ∧ P u ≠ P v then 1 else 0 := by
  classical
  let E_cut := G.edgeFinset.filter (fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (P u ≠ P v), fun _ _ ↦ by simp [ne_comm]⟩ e)
  let Pairs := (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2)
  have hmaps : ∀ p ∈ Pairs, s(p.1, p.2) ∈ E_cut := fun p hp ↦ by
    simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp; simpa [E_cut] using hp
  have hcard : 2 * E_cut.card = Pairs.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ e ∈ E_cut, (Pairs.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
      intro e he; induction e using Sym2.ind with | _ a b =>
      simp only [E_cut, Finset.mem_filter, mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at he
      have hset : Pairs.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, h⟩ ↦ h, by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨he, Or.inl ⟨rfl, rfl⟩⟩, ⟨⟨he.1.symm, he.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩]⟩
      rw [hset, Finset.card_pair]; intro heq; exact he.1.ne (Prod.ext_iff.mp heq).1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [partitionCutCount_def, hcard, Finset.card_filter, Fintype.sum_prod_type]

private lemma two_mul_partitionCutCount_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (P : V → Fin r) (u : V) (j : Fin r)
    (huj : P u ≠ j) :
    2 * (partitionCutCount G (Function.update P u j) : ℤ) +
        2 * (((Finset.univ.filter (fun v ↦ P v = j)).filter (G.Adj u)).card : ℤ) =
      2 * (partitionCutCount G P : ℤ) +
        2 * (((Finset.univ.filter (fun v ↦ P v = P u)).filter (G.Adj u)).card : ℤ) := by
  let P' := Function.update P u j
  let f (k : V → Fin r) (x y : V) : ℤ := if G.Adj x y ∧ k x ≠ k y then 1 else 0
  have h1 (k : Fin r) : (∑ x : V, ∑ y : V, if x = u ∧ G.Adj u y ∧ P y = k then (1 : ℤ) else 0) =
      (((Finset.univ.filter (fun v ↦ P v = k)).filter (G.Adj u)).card : ℤ) := by
    have hx_eq (x : V) : (∑ y : V, if x = u ∧ G.Adj u y ∧ P y = k then (1 : ℤ) else 0) =
        if x = u then (((Finset.univ.filter (fun v ↦ P v = k)).filter (G.Adj u)).card : ℤ)
        else 0 := by
      by_cases hx : x = u <;> simp [hx, Finset.sum_boole, Finset.filter_filter, and_comm]
    simp [hx_eq]
  have h2 (k : Fin r) : (∑ x : V, ∑ y : V, if y = u ∧ G.Adj u x ∧ P x = k then (1 : ℤ) else 0) =
      (((Finset.univ.filter (fun v ↦ P v = k)).filter (G.Adj u)).card : ℤ) := by
    rw [Finset.sum_comm]; exact h1 k
  have hpt (x y : V) : f P' x y - f P x y =
      (if x = u ∧ G.Adj u y ∧ P y = P u then 1 else 0) -
      (if x = u ∧ G.Adj u y ∧ P y = j then 1 else 0) +
      (if y = u ∧ G.Adj u x ∧ P x = P u then 1 else 0) -
      (if y = u ∧ G.Adj u x ∧ P x = j then 1 else 0) := by
    dsimp only [f, P']; by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx; subst hy; simp
    · subst hx; by_cases hadj : G.Adj x y
      · by_cases hyi : P y = P x <;> by_cases hyj : P y = j <;>
          simp [Function.update_self, hadj, hy, hyi, hyj, huj.symm, Ne.symm]
      · simp [hadj, hy]
    · subst hy; by_cases hadj : G.Adj x y
      · have hadj' : G.Adj y x := hadj.symm
        by_cases hxi : P x = P y <;> by_cases hxj : P x = j <;>
          simp [Function.update_self, hadj, hadj', hx, hxi, hxj, huj, Ne.symm]
      · simp [hadj, show ¬ G.Adj y x from fun h ↦ hadj h.symm, hx]
    · simp [hx, hy]
  have hsum : ∑ x : V, ∑ y : V, (f P' x y - f P x y) =
      2 * (((Finset.univ.filter (fun v ↦ P v = P u)).filter (G.Adj u)).card : ℤ) -
      2 * (((Finset.univ.filter (fun v ↦ P v = j)).filter (G.Adj u)).card : ℤ) := by
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]; ring
  have hcut' : 2 * (partitionCutCount G P' : ℤ) = ∑ x : V, ∑ y : V, f P' x y := by
    simpa [f, Nat.cast_sum, Nat.cast_ite] using
      congrArg (Nat.cast : ℕ → ℤ) (two_mul_partitionCutCount_eq G P')
  have hcut : 2 * (partitionCutCount G P : ℤ) = ∑ x : V, ∑ y : V, f P x y := by
    simpa [f, Nat.cast_sum, Nat.cast_ite] using
      congrArg (Nat.cast : ℕ → ℤ) (two_mul_partitionCutCount_eq G P)
  simp only [Finset.sum_sub_distrib] at hsum; linarith

/-- In a max-cut `r`-partition `P`, every vertex has at most as many neighbors in its own part as
in any other part `j`. -/
theorem card_filter_adj_le_of_forall_partitionCutCount_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (P : V → Fin r)
    (hmax : ∀ P' : V → Fin r, partitionCutCount G P' ≤ partitionCutCount G P)
    (u : V) (j : Fin r) :
    ((Finset.univ.filter (fun v ↦ P v = P u)).filter (G.Adj u)).card ≤
      ((Finset.univ.filter (fun v ↦ P v = j)).filter (G.Adj u)).card := by
  classical
  by_cases huj : P u = j
  · subst huj; exact le_rfl
  · linarith [Nat.cast_le (α := ℤ).mpr (hmax (Function.update P u j)),
      two_mul_partitionCutCount_update_eq G P u j huj]

/-- Subgraph spectral perturbation inequality: if `G' ≤ G` on a finite vertex type `V`, then
`G.adjSpectralRadius ≤ G'.adjSpectralRadius + Real.sqrt (2 * #(G.edgeFinset \ G'.edgeFinset))`.
-/
theorem adjSpectralRadius_le_add_sqrt_two_mul_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) :
    G.adjSpectralRadius ≤
      G'.adjSpectralRadius + Real.sqrt (2 * ((G.edgeFinset \ G'.edgeFinset).card : ℝ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · obtain ⟨x, _, hx_unit, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hρG : G.adjSpectralRadius = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
    have hρG' : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) ≤ G'.adjSpectralRadius := by
      simpa only [hx_unit, mul_one] using G'.adjSpectralRadius_dotProduct_mulVec_le x
    let w : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ x a * x b, fun a b ↦ mul_comm (x a) (x b)⟩
    let D := G.edgeFinset \ G'.edgeFinset
    have hdiff : x ⬝ᵥ ((G.adjMatrix ℝ - G'.adjMatrix ℝ) *ᵥ x) = 2 * ∑ e ∈ D, w e := by
      rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset G' G x,
        Finset.sdiff_eq_empty_iff_subset.mpr (edgeFinset_mono hle), Finset.sum_empty, sub_zero]
    have hsplit : G.adjSpectralRadius =
        x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) + x ⬝ᵥ ((G.adjMatrix ℝ - G'.adjMatrix ℝ) *ᵥ x) := by
      rw [hρG, Matrix.sub_mulVec, dotProduct_sub]; ring
    have hcs : (∑ e ∈ D, w e) ^ 2 ≤ (D.card : ℝ) * ∑ e ∈ D, w e ^ 2 := by
      simpa only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using
        sq_sum_le_card_mul_sum_sq (s := D) (f := w)
    let y : V → ℝ := fun v ↦ x v ^ 2
    have hysum : ∑ v : V, y v = 1 := by simpa only [y, dotProduct, sq] using hx_unit
    have hw_sq_le : 2 * ∑ e ∈ D, w e ^ 2 ≤ 1 := by
      have hterm_sq (e : Sym2 V) : 2 * w e ^ 2 =
          Sym2.lift ⟨fun a b ↦ y a * y b + y b * y a, fun _ _ ↦ add_comm _ _⟩ e := by
        induction e using Sym2.ind with | _ a b => simp only [w, y, Sym2.lift_mk]; ring
      have hterm_nn (e : Sym2 V) : 0 ≤
          Sym2.lift ⟨fun a b ↦ y a * y b + y b * y a, fun _ _ ↦ add_comm _ _⟩ e := by
        induction e using Sym2.ind with | _ a b => simp only [Sym2.lift_mk, y]; positivity
      have hsum_le_G : 2 * ∑ e ∈ D, w e ^ 2 ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
        rw [Finset.mul_sum]; simp_rw [hterm_sq]
        rw [G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset y y]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun e _ _ ↦ hterm_nn e
      have hG_le_one : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ 1 := by
        have hdot : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ ∑ a : V, ∑ b : V, y a * y b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have hyab : 0 ≤ y a * y b := by dsimp [y]; positivity
          simp only [adjMatrix_apply]; split_ifs
          · linear_combination (by ring : y a * (1 * y b) = y a * y b)
          · simpa only [zero_mul, mul_zero] using hyab
        have hprod : (∑ a : V, ∑ b : V, y a * y b) = (∑ a : V, y a) * ∑ b : V, y b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hprod, hysum, mul_one] at hdot
        exact hdot
      exact hsum_le_G.trans hG_le_one
    have hdiff_sq : (2 * ∑ e ∈ D, w e) ^ 2 ≤ 2 * (D.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 4),
        mul_le_mul_of_nonneg_left hw_sq_le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg D.card)),
        show (2 * ∑ e ∈ D, w e) ^ 2 = 4 * (∑ e ∈ D, w e) ^ 2 by ring,
        show 4 * ((D.card : ℝ) * ∑ e ∈ D, w e ^ 2) =
          2 * (D.card : ℝ) * (2 * ∑ e ∈ D, w e ^ 2) by ring]
    linarith [show x ⬝ᵥ ((G.adjMatrix ℝ - G'.adjMatrix ℝ) *ᵥ x) ≤
      Real.sqrt (2 * (D.card : ℝ)) from hdiff ▸ Real.le_sqrt_of_sq_le hdiff_sq]

/-- **Spectral stability for `F`-free graphs**: if `F` is finite with `F.chromaticNumber = r + 1`
(`2 ≤ r`), then for every `ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that every `F`-free graph
`G` on `|V| ≥ N₀` vertices with `G.adjSpectralRadius ≥ (1 - 1 / r - δ) * |V|` satisfies both
`G.adjSpectralRadius ≤ (1 - 1 / r + ε) * |V|` and
`G.edgeFinset.card ≥ (1 - 1 / r - ε) * (|V|.choose 2)`. -/
theorem spectral_stability_free.{u, w} {W : Type w} [Finite W] (F : SimpleGraph W)
    {r : ℕ} (hr : 2 ≤ r) (hχ : F.chromaticNumber = (r + 1 : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → F.Free G →
      (1 - 1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) ≤ G.adjSpectralRadius →
      G.adjSpectralRadius ≤ (1 - 1 / (r : ℝ) + ε) * (Fintype.card V : ℝ) ∧
      (1 - 1 / (r : ℝ) - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
  classical
  let ε' : ℝ := min ε (1 / 4)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_quarter : ε' ≤ 1 / 4 := min_le_right _ _
  let η : ℝ := (ε' / 6) ^ 2 / 2
  obtain ⟨n₀, _, hcf_rem⟩ :=
    exists_cliqueFree_sub_of_free.{u, w} F r hχ (by positivity : 0 < η)
  refine ⟨ε' / 6, by positivity, n₀ + 1, fun {V} _ G _ hn hfree hρ_ge ↦ ?_⟩
  set n := Fintype.card V
  obtain ⟨G', _, hG'_le, hG'_del, hG'_cf⟩ := hcf_rem G (by omega) hfree
  have hpert := adjSpectralRadius_le_add_sqrt_two_mul_card_sdiff hG'_le
  have hsqrt_le : Real.sqrt (2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ)) ≤ (ε' / 6) * (n : ℝ) := by
    have h1 : 2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ((ε' / 6) * (n : ℝ)) ^ 2 := by
      have h2η : 2 * η = (ε' / 6) ^ 2 := by dsimp only [η]; ring
      calc 2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ 2 * (η * (n : ℝ) ^ 2) := by gcongr
        _ = ((ε' / 6) * (n : ℝ)) ^ 2 := by rw [← mul_assoc, h2η]; ring
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hwilf := hG'_cf.adjSpectralRadius_le_one_sub_inv_mul_card (by omega)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_ge : (1 / 2 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num) hr2]
  refine ⟨(by linarith : G.adjSpectralRadius ≤ (1 - 1 / (r : ℝ) + ε' / 6) * (n : ℝ)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)), ?_⟩
  set α : ℝ := 1 - 1 / (r : ℝ); have hα_pos : 0 < α := by linarith
  have hsq : ((α - ε' / 3) * (n : ℝ)) ^ 2 ≤ G'.adjSpectralRadius ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (Nat.cast_nonneg n)) (by dsimp [α]; linarith) 2
  have hnik := hG'_cf.adjSpectralRadius_sq_le (by omega)
  have hG'_edges_le : (G'.edgeFinset.card : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (edgeFinset_mono hG'_le)
  have hsq_alg : α * (α - 2 / 3 * ε') * (n : ℝ) ^ 2 ≤ ((α - ε' / 3) * (n : ℝ)) ^ 2 := by
    linarith [sq_nonneg (ε' / 3 * (n : ℝ)),
      show ((α - ε' / 3) * (n : ℝ)) ^ 2 - α * (α - 2 / 3 * ε') * (n : ℝ) ^ 2 =
        (ε' / 3 * (n : ℝ)) ^ 2 by ring]
  have hmul_edges : α * ((α - 2 / 3 * ε') * (n : ℝ) ^ 2) ≤ α * (2 * (G.edgeFinset.card : ℝ)) := by
    have h1 : α * (2 * (G'.edgeFinset.card : ℝ)) ≤ α * (2 * (G.edgeFinset.card : ℝ)) := by gcongr
    linarith [hsq_alg.trans (hsq.trans (hnik.trans h1))]
  have h2e_ge := le_of_mul_le_mul_left hmul_edges hα_pos
  have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc (α - ε) * ((n.choose 2 : ℕ) : ℝ)
      ≤ (α - 2 / 3 * ε') * ((n.choose 2 : ℕ) : ℝ) := by gcongr; linarith
    _ ≤ (α - 2 / 3 * ε') * ((n : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hchoose_le (by linarith)
    _ ≤ (G.edgeFinset.card : ℝ) := by linarith

end SpectralStability

end PaperLib.SimpleGraph
