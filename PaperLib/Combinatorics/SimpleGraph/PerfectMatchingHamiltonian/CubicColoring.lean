module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.PerfectMatchingHamiltonian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.Graph.Bipartite
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Cubic PMH Graphs, 3-Edge-Colorings, and Even 2-Factors

This module develops the relationship between `3`-edge-colorability (Tait colorings), `1`-factor
extensions, and even `2`-factors in finite `3`-regular (cubic) simple graphs, together with
applications to cubic perfect-matching-Hamiltonian (PMH) graphs.

## Main definitions

- `PaperLib.SimpleGraph.IsOneFactor.ExtendsToThreeEdgeColoring`: predicate that a `1`-factor `μ`
  extends to a proper `3`-edge-coloring assigning color `0` to every edge `{v, μ v}`.
- `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring`: predicate that a
  subgraph perfect matching `M` extends to a proper `3`-edge-coloring assigning color `0` to every
  edge of `M`.
- `PaperLib.SimpleGraph.threePrismTwoFactor`: the canonical `2`-factor
  `cycleGraph 3 □ (⊥ : SimpleGraph Bool)` of the $3$-prism.
- `PaperLib.SimpleGraph.threePrismOddCycle`: the `3`-cycle on the `false` layer of
  `threePrismTwoFactor`.
- `PaperLib.SimpleGraph.threePrismSpoke`: the spoke `1`-factor `(i, b) ↦ (i, !b)` of the
  $3$-prism.

## Main results

- **Extending `1`-factors and subgraph perfect matchings to `3`-edge-colorings**:
  `PaperLib.SimpleGraph.IsOneFactor.extendsToThreeEdgeColoring_def`,
  `PaperLib.SimpleGraph.IsOneFactor.extendsToThreeEdgeColoring_iff`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_def`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_forall_adj`,
  `PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_mem_edgeSet`,
  and `PaperLib.SimpleGraph.IsOneFactor.extendsToThreeEdgeColoring_toSubgraph_iff`.
- **Cubic `3`-edge-coloring / even `2`-factor equivalence**:
  `PaperLib.SimpleGraph.forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even` and
  `PaperLib.SimpleGraph.subgraph_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even`.
- **Cubic PMH edge-coloring and odd-cycle obstructions**:
  `PaperLib.SimpleGraph.IsPMH.forall_extendsToThreeEdgeColoring`,
  `PaperLib.SimpleGraph.IsPMH.subgraph_forall_extendsToThreeEdgeColoring`,
  `PaperLib.SimpleGraph.not_isPMH_of_isKFactor_two_odd_cycle`,
  `PaperLib.SimpleGraph.not_isPMH_of_subgraph_two_factor_odd_cycle`, and
  `PaperLib.SimpleGraph.not_isPMH_of_subgraph_coe_two_factor_odd_cycle`.
- **Concrete witnesses on $K_4$ and the $3$-prism**:
  `PaperLib.SimpleGraph.forall_extendsToThreeEdgeColoring_top_fin_four`,
  `PaperLib.SimpleGraph.exists_isOneFactor_extendsToThreeEdgeColoring_top_fin_four`,
  `PaperLib.SimpleGraph.isRegularOfDegree_three_prism`,
  `PaperLib.SimpleGraph.threePrismTwoFactor_def`,
  `PaperLib.SimpleGraph.threePrismTwoFactor_adj`,
  `PaperLib.SimpleGraph.isKFactor_threePrismTwoFactor`,
  `PaperLib.SimpleGraph.threePrismOddCycle_def`,
  `PaperLib.SimpleGraph.length_threePrismOddCycle`,
  `PaperLib.SimpleGraph.isCycle_threePrismOddCycle`,
  `PaperLib.SimpleGraph.not_isPMH_three_prism`,
  `PaperLib.SimpleGraph.exists_isOneFactor_not_extendsToThreeEdgeColoring_three_prism`,
  `PaperLib.SimpleGraph.threePrismSpoke_def`, `PaperLib.SimpleGraph.threePrismSpoke_apply`,
  `PaperLib.SimpleGraph.isOneFactor_threePrismSpoke`, and
  `PaperLib.SimpleGraph.not_extendsToThreeEdgeColoring_threePrismSpoke`.

## References

- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, CRC Press, Boca Raton, FL, 2008,
  DOI `10.1201/9780429438868`.
- D. A. Holton and J. Sheehan, *The Petersen Graph*, Cambridge University Press, Cambridge, 1993,
  DOI `10.1017/cbo9780511662058`.
- A. Alahmadi, R. E. L. Aldred, A. Alkenani, R. Hijazi, P. Solé, and C. Thomassen,
  *Extending a perfect matching to a Hamiltonian cycle*, Discrete Math. Theor. Comput. Sci. (2015),
  DOI `10.46298/dmtcs.2105`.
- J. Fink, *Perfect matchings extend to Hamilton cycles in hypercubes*, J. Combin. Theory Ser. B
  **97** (2007), 1074–1076, DOI `10.1016/j.jctb.2007.02.007`.
- Z. Yang, *On F-Hamiltonian graphs*, Discrete Math. **196** (1999), 281–286, DOI
  `10.1016/s0012-365x(98)00216-7`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-! ### 1. Extending 1-Factors and Subgraph Perfect Matchings to 3-Edge-Colorings -/

section ExtendsToThreeEdgeColoring

variable {G : SimpleGraph V}

/-- A `1`-factor `μ` of `G` extends to a proper `3`-edge-coloring if there exists a proper
`3`-edge-coloring `c : G.EdgeLabeling (Fin 3)` assigning color `0` to every edge `{v, μ v}` of
`μ`. -/
@[expose] def IsOneFactor.ExtendsToThreeEdgeColoring {μ : V → V} (hμ : G.IsOneFactor μ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin 3),
    G.IsProperEdgeColoring c ∧ ∀ v : V, c ⟨s(v, μ v), hμ.adj v⟩ = 0

/-- Definitional expansion of `PaperLib.SimpleGraph.IsOneFactor.ExtendsToThreeEdgeColoring`. -/
theorem IsOneFactor.extendsToThreeEdgeColoring_def {μ : V → V} (hμ : G.IsOneFactor μ) :
    IsOneFactor.ExtendsToThreeEdgeColoring hμ =
      (∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧ ∀ v : V, c ⟨s(v, μ v), hμ.adj v⟩ = 0) :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsOneFactor.ExtendsToThreeEdgeColoring`. -/
@[grind =]
theorem IsOneFactor.extendsToThreeEdgeColoring_iff {μ : V → V} {hμ : G.IsOneFactor μ} :
    IsOneFactor.ExtendsToThreeEdgeColoring hμ ↔
      ∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧ ∀ v : V, c ⟨s(v, μ v), hμ.adj v⟩ = 0 :=
  Iff.rfl

/-- A subgraph perfect matching `M` of `G` extends to a proper `3`-edge-coloring if there exists a
proper `3`-edge-coloring `c : G.EdgeLabeling (Fin 3)` assigning color `0` to every edge of `M`. -/
@[expose] def Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : Prop :=
  ∃ c : G.EdgeLabeling (Fin 3),
    G.IsProperEdgeColoring c ∧
      ∀ (v w : V) (hvw : M.coe.Adj ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩),
        c ⟨s(v, w), M.coe_adj_sub ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩ hvw⟩ = 0

/-- Definitional expansion of
`PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring`. -/
theorem Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_def {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM =
      (∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧
          ∀ (v w : V) (hvw : M.coe.Adj ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩),
            c ⟨s(v, w), M.coe_adj_sub ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩ hvw⟩ = 0) :=
  rfl

/-- Logical characterization of
`PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring`. -/
@[grind =]
theorem Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff {M : G.Subgraph}
    {hM : M.IsPerfectMatching} :
    Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM ↔
      ∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧
          ∀ (v w : V) (hvw : M.coe.Adj ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩),
            c ⟨s(v, w), M.coe_adj_sub ⟨v, hM.2 v⟩ ⟨w, hM.2 w⟩ hvw⟩ = 0 :=
  Iff.rfl

/-- Adjacency characterization of
`PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring`. -/
theorem Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_forall_adj {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM ↔
      ∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧ ∀ ⦃v w : V⦄ (hvw : M.Adj v w), c ⟨s(v, w), M.adj_sub hvw⟩ = 0 :=
  Iff.rfl

/-- Edge-set characterization of
`PaperLib.SimpleGraph.Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring`. -/
theorem Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_mem_edgeSet {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM ↔
      ∃ c : G.EdgeLabeling (Fin 3),
        G.IsProperEdgeColoring c ∧ ∀ e : G.edgeSet, (e : Sym2 V) ∈ M.edgeSet → c e = 0 := by
  rw [Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_forall_adj]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h e he ↦ ?_, fun h v w hvw ↦ ?_⟩
  · rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with | _ v w =>
    exact h (_root_.SimpleGraph.Subgraph.mem_edgeSet.mp he)
  · exact h ⟨s(v, w), M.adj_sub hvw⟩ (_root_.SimpleGraph.Subgraph.mem_edgeSet.mpr hvw)

/-- A `1`-factor `μ` extends to a proper `3`-edge-coloring if and only if its associated
subgraph perfect matching `hμ.toSubgraph` does. -/
theorem IsOneFactor.extendsToThreeEdgeColoring_toSubgraph_iff {μ : V → V}
    (hμ : G.IsOneFactor μ) :
    Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hμ.isPerfectMatching_toSubgraph ↔
      IsOneFactor.ExtendsToThreeEdgeColoring hμ := by
  rw [Subgraph.IsPerfectMatching.extendsToThreeEdgeColoring_iff_mem_edgeSet,
    IsOneFactor.extendsToThreeEdgeColoring_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h e he ↦ ?_⟩
  · exact h ⟨s(v, μ v), hμ.adj v⟩
      (_root_.SimpleGraph.Subgraph.mem_edgeSet.mpr ((hμ.toSubgraph_adj v (μ v)).mpr rfl))
  · rcases e with ⟨e, heG⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : μ u = v :=
      (hμ.toSubgraph_adj u v).mp (_root_.SimpleGraph.Subgraph.mem_edgeSet.mp he)
    subst huv
    exact h u

private lemma exists_isOneFactor_toSubgraph_eq {M : G.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ μ : V → V, ∃ hμ : G.IsOneFactor μ, hμ.toSubgraph = M := by
  classical
  have hex : ∀ v : V, ∃! w : V, M.Adj v w :=
    _root_.SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let μ : V → V := fun v ↦ (hex v).choose
  have hMadj : ∀ v : V, M.Adj v (μ v) := fun v ↦ (hex v).choose_spec.1
  have hMuniq : ∀ v w : V, M.Adj v w → w = μ v := fun v w hw ↦ (hex v).choose_spec.2 w hw
  have hμ : G.IsOneFactor μ :=
    isOneFactor_iff.mpr
      ⟨fun v ↦ (hMuniq (μ v) v (hMadj v).symm).symm, fun v ↦ M.adj_sub (hMadj v)⟩
  refine ⟨μ, hμ, ?_⟩
  ext v w
  · simp [hM.2 v]
  · rw [hμ.toSubgraph_adj]
    exact ⟨fun h ↦ h ▸ hMadj v, fun h ↦ (hMuniq v w h).symm⟩

private lemma forall_subgraph_extends_iff_forall_oneFactor_extends :
    (∀ ⦃M : G.Subgraph⦄ (hM : M.IsPerfectMatching),
        Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM) ↔
      ∀ ⦃μ : V → V⦄ (hμ : G.IsOneFactor μ), IsOneFactor.ExtendsToThreeEdgeColoring hμ := by
  refine ⟨fun h μ hμ ↦ (IsOneFactor.extendsToThreeEdgeColoring_toSubgraph_iff hμ).mp
    (h hμ.isPerfectMatching_toSubgraph), fun h M hM ↦ ?_⟩
  obtain ⟨μ, hμ, rfl⟩ := exists_isOneFactor_toSubgraph_eq hM
  exact (IsOneFactor.extendsToThreeEdgeColoring_toSubgraph_iff hμ).mpr (h hμ)

end ExtendsToThreeEdgeColoring

/-! ### 2. Cubic 3-Edge-Coloring / Even 2-Factor Equivalence -/

section CubicEquivalence

private lemma exists_complement_isOneFactor_of_isKFactor_two
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    {F : SimpleGraph V} (hF : G.IsKFactor F 2) :
    ∃ μ : V → V, G.IsOneFactor μ ∧ ∀ u v : V, F.Adj u v → μ u ≠ v := by
  classical
  have hex : ∀ v : V, ∃ w : V, G.neighborSet v \ F.neighborSet v = {w} := by
    intro v
    have hsub : F.neighborSet v ⊆ G.neighborSet v := neighborSet_mono hF.le v
    have hfinG : (G.neighborSet v).Finite := (G.neighborSet v).toFinite
    have hfinF : (F.neighborSet v).Finite := hfinG.subset hsub
    have hencF : (F.neighborSet v).encard = 2 := hF.encard_neighborSet v
    have hncF : (F.neighborSet v).ncard = 2 := by
      rw [← hfinF.cast_ncard_eq] at hencF
      exact Nat.cast_injective hencF
    have hncG : (G.neighborSet v).ncard = 3 := by
      rw [G.ncard_neighborSet v, hreg.degree_eq v]
    have hnc_diff : (G.neighborSet v \ F.neighborSet v).ncard = 1 := by
      rw [Set.ncard_sdiff hsub hfinF, hncG, hncF]
    exact Set.ncard_eq_one.mp hnc_diff
  let μ : V → V := fun v ↦ (hex v).choose
  have hμ_eq : ∀ v : V, G.neighborSet v \ F.neighborSet v = {μ v} := fun v ↦ (hex v).choose_spec
  have hmem : ∀ v : V, μ v ∈ G.neighborSet v \ F.neighborSet v :=
    fun v ↦ hμ_eq v ▸ Set.mem_singleton (μ v)
  have hadj : ∀ v : V, G.Adj v (μ v) := fun v ↦ (hmem v).1
  have hnotF : ∀ v : V, ¬ F.Adj v (μ v) := fun v ↦ (hmem v).2
  have hinv : Function.Involutive μ := fun v ↦ by
    have hv_mem : v ∈ G.neighborSet (μ v) \ F.neighborSet (μ v) :=
      ⟨(hadj v).symm, fun h ↦ hnotF v h.symm⟩
    rw [hμ_eq (μ v), Set.mem_singleton_iff] at hv_mem
    exact hv_mem.symm
  exact ⟨μ, isOneFactor_iff.mpr ⟨hinv, hadj⟩, fun u v huv hEq ↦ hnotF u (hEq ▸ huv)⟩

private lemma fin_three_cases (c₀ x : Fin 3) (hc₀ : c₀ ≠ 0) (hx : x ≠ 0) :
    x = c₀ ∨ x = (if c₀ = 1 then 2 else 1) := by
  fin_cases c₀ <;> fin_cases x <;> simp_all

private lemma even_length_isCycle_of_two_colored {F : SimpleGraph V}
    {u : V} (p : F.Walk u u) (hp : p.IsCycle)
    (col : ∀ ⦃x y : V⦄, F.Adj x y → Fin 3)
    (hcongr : ∀ ⦃x y x' y' : V⦄ (h : F.Adj x y) (h' : F.Adj x' y'),
      s(x, y) = s(x', y') → col h = col h')
    (hnonzero : ∀ ⦃x y : V⦄ (h : F.Adj x y), col h ≠ 0)
    (hproper : ∀ ⦃v w₁ w₂ : V⦄ (h₁ : F.Adj v w₁) (h₂ : F.Adj v w₂),
      col h₁ = col h₂ → w₁ = w₂) :
    Even p.length := by
  by_contra hne_even
  have hodd : Odd p.length := Nat.not_even_iff_odd.mp hne_even
  set n := p.length
  have hn3 : 3 ≤ n := hp.three_le_length
  let f : ℕ → Fin 3 := fun i ↦ if hi : i < n then col (p.adj_getVert_succ hi) else 0
  have hf_ne0 : ∀ i : ℕ, i < n → f i ≠ 0 := fun i hi ↦ by
    dsimp only [f]
    rw [dite_eq_left hi]
    exact hnonzero _
  have hf_succ : ∀ i : ℕ, i + 1 < n → f i ≠ f (i + 1) := by
    intro i hi heq
    have hi0 : i < n := by omega
    have hfi : f i = col (p.adj_getVert_succ hi0).symm := by
      dsimp only [f]
      exact (dite_eq_left hi0).trans (hcongr _ _ Sym2.eq_swap)
    have hfi1 : f (i + 1) = col (p.adj_getVert_succ hi) := by
      dsimp only [f]
      exact dite_eq_left hi
    have hv : p.getVert i = p.getVert (i + 2) :=
      hproper (p.adj_getVert_succ hi0).symm (p.adj_getVert_succ hi)
        (hfi.symm.trans (heq.trans hfi1))
    exact hp.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega) hv
  have hf_wrap : f (n - 1) ≠ f 0 := by
    intro heq
    have hn1 : n - 1 < n := by omega
    have h0 : 0 < n := by omega
    have hlast_adj : F.Adj u (p.getVert (n - 1)) := by
      have h := (p.adj_getVert_succ hn1).symm
      rwa [show (n - 1) + 1 = n by omega, p.getVert_length] at h
    have hfirst_adj : F.Adj u (p.getVert 1) := by
      have h := p.adj_getVert_succ h0
      rwa [p.getVert_zero] at h
    have hlast_col : f (n - 1) = col hlast_adj := by
      dsimp only [f]
      refine (dite_eq_left hn1).trans (hcongr _ _ ?_)
      rw [show (n - 1) + 1 = n by omega, p.getVert_length, Sym2.eq_swap]
    have hfirst_col : f 0 = col hfirst_adj := by
      dsimp only [f]
      refine (dite_eq_left h0).trans (hcongr _ _ ?_)
      rw [p.getVert_zero]
    have hv : p.getVert (n - 1) = p.getVert 1 :=
      hproper hlast_adj hfirst_adj (hlast_col.symm.trans (heq.trans hfirst_col))
    exact hp.snd_ne_penultimate hv.symm
  let c₀ : Fin 3 := f 0
  let c₁ : Fin 3 := if c₀ = 1 then 2 else 1
  have hc₀_ne0 : c₀ ≠ 0 := hf_ne0 0 (by omega)
  have halt : ∀ k : ℕ, k < n → f k = if Even k then c₀ else c₁ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (ite_eq_left Even.zero).symm
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hne := hf_succ k hk
      rcases fin_three_cases c₀ (f (k + 1)) hc₀_ne0 (hf_ne0 (k + 1) hk) with h0 | h1
      · by_cases hev : Even k
        · rw [ite_eq_left hev] at ihk
          exact False.elim (hne (ihk.trans h0.symm))
        · have hev1 : Even (k + 1) := Nat.even_add_one.mpr hev
          exact h0.trans (ite_eq_left hev1).symm
      · by_cases hev : Even k
        · have hnev1 : ¬ Even (k + 1) := fun h ↦ (Nat.even_add_one.mp h) hev
          exact h1.trans (ite_eq_right hnev1).symm
        · rw [ite_eq_right hev] at ihk
          exact False.elim (hne (ihk.trans h1.symm))
  have hev_last : Even (n - 1) := by
    by_contra hnev
    have hevn : Even n := by
      have h := Nat.even_add_one.mpr hnev
      rwa [show (n - 1) + 1 = n by omega] at h
    exact (Nat.not_even_iff_odd.mpr hodd) hevn
  have hlast_eq : f (n - 1) = f 0 :=
    (halt (n - 1) (by omega)).trans (ite_eq_left hev_last)
  exact hf_wrap hlast_eq

/-- **Cubic $3$-Edge-Coloring / Even $2$-Factor Equivalence**: in a finite `3`-regular simple
graph `G`, every `1`-factor of `G` extends to a proper `3`-edge-coloring of `G` if and only if
every `2`-factor `F` of `G` has only even cycles. -/
theorem forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    (∀ ⦃μ : V → V⦄ (hμ : G.IsOneFactor μ), IsOneFactor.ExtendsToThreeEdgeColoring hμ) ↔
      ∀ ⦃F : SimpleGraph V⦄, G.IsKFactor F 2 →
        ∀ ⦃u : V⦄ (p : F.Walk u u), p.IsCycle → Even p.length := by
  constructor
  · intro hext F hF u p hp
    obtain ⟨μ, hμ, hdisj⟩ := exists_complement_isOneFactor_of_isKFactor_two hreg hF
    obtain ⟨c, hc, hc0⟩ := IsOneFactor.extendsToThreeEdgeColoring_iff.mp (hext hμ)
    refine even_length_isCycle_of_two_colored p hp
      (fun x y hxy ↦ c ⟨s(x, y), hF.le hxy⟩) ?_ ?_ ?_
    · intro x y x' y' _ _ hs
      exact congrArg c (Subtype.ext hs)
    · intro x y hxy hzero
      have heq : c ⟨s(x, y), hF.le hxy⟩ = c ⟨s(x, μ x), hμ.adj x⟩ := hzero.trans (hc0 x).symm
      have hy : y = μ x :=
        (isProperEdgeColoring_iff_forall_adj.mp hc) x y (μ x) (hF.le hxy) (hμ.adj x) heq
      exact hdisj x y hxy hy.symm
    · intro v w₁ w₂ h₁ h₂ hcol
      exact (isProperEdgeColoring_iff_forall_adj.mp hc) v w₁ w₂ (hF.le h₁) (hF.le h₂) hcol
  · intro heven μ hμ
    let F : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ μ u ≠ v
        symm.symm := fun u v ⟨huv, hne⟩ ↦ ⟨huv.symm, fun hvu ↦ hne (by rw [← hvu, hμ.apply_apply])⟩
        loopless.irrefl := fun u ⟨huu, _⟩ ↦ G.loopless.irrefl u huu }
    have hF_le : F ≤ G := fun _ _ h ↦ h.1
    have hF : G.IsKFactor F 2 := by
      refine isKFactor_iff.mpr ⟨hF_le, fun v ↦ ?_⟩
      have hns : F.neighborSet v = G.neighborSet v \ {μ v} := by
        ext w
        simp [F, mem_neighborSet, eq_comm]
      have hfinG : (G.neighborSet v).Finite := (G.neighborSet v).toFinite
      have hfinF : (F.neighborSet v).Finite := hfinG.subset (neighborSet_mono hF_le v)
      rw [← hfinF.cast_ncard_eq, hns, Set.ncard_sdiff_singleton_of_mem (hμ.adj v),
        G.ncard_neighborSet v, hreg.degree_eq v]
    have hF_bip : F.IsBipartite := isBipartite_iff_forall_isCycle_even.mpr (heven hF)
    classical
    have hfinV : Fintype V := Fintype.ofFinite V
    have hmax : F.maxDegree ≤ 2 :=
      F.maxDegree_le_of_forall_degree_le 2 fun v ↦ (hF.degree_eq v).le
    obtain ⟨cF, hcF⟩ :=
      colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
        (hF_bip.colorable_lineGraph_maxDegree.mono hmax)
    let c : G.EdgeLabeling (Fin 3) := fun e ↦
      if he : (e : Sym2 V) ∈ F.edgeSet then (cF ⟨e.1, he⟩).succ else 0
    refine IsOneFactor.extendsToThreeEdgeColoring_iff.mpr ⟨c, ?_, fun v ↦ ?_⟩
    · rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      dsimp only [c] at hcol
      by_cases hf₁ : s(v, w₁) ∈ F.edgeSet <;> by_cases hf₂ : s(v, w₂) ∈ F.edgeSet
      · rw [dite_eq_left hf₁, dite_eq_left hf₂] at hcol
        rw [mem_edgeSet] at hf₁ hf₂
        exact (isProperEdgeColoring_iff_forall_adj.mp hcF) v w₁ w₂ hf₁ hf₂
          (Fin.succ_inj.mp hcol)
      · rw [dite_eq_left hf₁, dite_eq_right hf₂] at hcol
        exact False.elim (Fin.succ_ne_zero _ hcol)
      · rw [dite_eq_right hf₁, dite_eq_left hf₂] at hcol
        exact False.elim (Fin.succ_ne_zero _ hcol.symm)
      · rw [mem_edgeSet] at hf₁ hf₂
        have hw₁ : μ v = w₁ := by_contra fun hne ↦ hf₁ ⟨h₁, hne⟩
        have hw₂ : μ v = w₂ := by_contra fun hne ↦ hf₂ ⟨h₂, hne⟩
        exact hw₁.symm.trans hw₂
    · dsimp only [c]
      refine dite_eq_right fun h ↦ ?_
      rw [mem_edgeSet] at h
      exact h.2 rfl

/-- Subgraph perfect-matching variant of
`PaperLib.SimpleGraph.forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even`. -/
theorem subgraph_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even
    [Finite V] {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    (∀ ⦃M : G.Subgraph⦄ (hM : M.IsPerfectMatching),
        Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM) ↔
      ∀ ⦃F : SimpleGraph V⦄, G.IsKFactor F 2 →
        ∀ ⦃u : V⦄ (p : F.Walk u u), p.IsCycle → Even p.length :=
  forall_subgraph_extends_iff_forall_oneFactor_extends.trans
    (forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even hreg)

end CubicEquivalence

/-! ### 3. Cubic PMH Edge-Coloring and Odd-Cycle Obstructions -/

section CubicPMHObstructions

/-- In a finite `3`-regular PMH simple graph `G`, every `1`-factor extends to a proper
`3`-edge-coloring. -/
theorem IsPMH.forall_extendsToThreeEdgeColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hpmh : IsPMH G) (hreg : G.IsRegularOfDegree 3) :
    ∀ ⦃μ₁ : V → V⦄ (hμ₁ : G.IsOneFactor μ₁), IsOneFactor.ExtendsToThreeEdgeColoring hμ₁ := by
  classical
  intro μ₁ hμ₁
  obtain ⟨μ₂, hμ₂, hdisj, -⟩ := (isPMH_iff.mp hpmh).2 hμ₁
  let c : G.EdgeLabeling (Fin 3) := fun e ↦
    if (e : Sym2 V) ∈ hμ₁.toSimpleGraph.edgeSet then 0
    else if (e : Sym2 V) ∈ hμ₂.toSimpleGraph.edgeSet then 1
    else 2
  refine IsOneFactor.extendsToThreeEdgeColoring_iff.mpr ⟨c, ?_, fun v ↦ ?_⟩
  · rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    dsimp only [c] at hcol
    by_cases h1a : s(v, w₁) ∈ hμ₁.toSimpleGraph.edgeSet <;>
      by_cases h1b : s(v, w₂) ∈ hμ₁.toSimpleGraph.edgeSet
    · rw [mem_edgeSet, hμ₁.toSimpleGraph_adj] at h1a h1b
      exact h1a.symm.trans h1b
    · rw [ite_eq_left h1a, ite_eq_right h1b] at hcol
      split_ifs at hcol <;> exact absurd hcol (by decide)
    · rw [ite_eq_right h1a, ite_eq_left h1b] at hcol
      split_ifs at hcol <;> exact absurd hcol (by decide)
    · rw [ite_eq_right h1a, ite_eq_right h1b] at hcol
      rw [mem_edgeSet, hμ₁.toSimpleGraph_adj] at h1a h1b
      by_cases h2a : s(v, w₁) ∈ hμ₂.toSimpleGraph.edgeSet <;>
        by_cases h2b : s(v, w₂) ∈ hμ₂.toSimpleGraph.edgeSet
      · rw [mem_edgeSet, hμ₂.toSimpleGraph_adj] at h2a h2b
        exact h2a.symm.trans h2b
      · rw [ite_eq_left h2a, ite_eq_right h2b] at hcol
        exact absurd hcol (by decide)
      · rw [ite_eq_right h2a, ite_eq_left h2b] at hcol
        exact absurd hcol (by decide)
      · rw [mem_edgeSet, hμ₂.toSimpleGraph_adj] at h2a h2b
        have hsub : ({μ₁ v, μ₂ v, w₁} : Finset V) ⊆ G.neighborFinset v := by
          intro x hx
          rw [mem_neighborFinset]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hμ₁.adj v
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hμ₂.adj v
            · rw [Finset.mem_singleton.mp hx]
              exact h₁
        have h12 : μ₁ v ≠ μ₂ v := hdisj v
        have h1w : μ₁ v ≠ w₁ := fun h ↦ h1a h
        have h2w : μ₂ v ≠ w₁ := fun h ↦ h2a h
        have hcard3 : ({μ₁ v, μ₂ v, w₁} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h1w]), Finset.card_pair h2w]
        have heq_nb : ({μ₁ v, μ₂ v, w₁} : Finset V) = G.neighborFinset v :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [hcard3, G.card_neighborFinset_eq_degree, hreg.degree_eq v])
        have hw₂_mem : w₂ ∈ ({μ₁ v, μ₂ v, w₁} : Finset V) :=
          heq_nb ▸ (G.mem_neighborFinset v w₂).mpr h₂
        rcases Finset.mem_insert.mp hw₂_mem with h | h
        · exact False.elim (h1b h.symm)
        · rcases Finset.mem_insert.mp h with h | h
          · exact False.elim (h2b h.symm)
          · exact (Finset.mem_singleton.mp h).symm
  · dsimp only [c]
    exact ite_eq_left (by rw [mem_edgeSet, hμ₁.toSimpleGraph_adj])

/-- Subgraph perfect-matching variant of
`PaperLib.SimpleGraph.IsPMH.forall_extendsToThreeEdgeColoring`. -/
theorem IsPMH.subgraph_forall_extendsToThreeEdgeColoring [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hpmh : IsPMH G) (hreg : G.IsRegularOfDegree 3) :
    ∀ ⦃M : G.Subgraph⦄ (hM : M.IsPerfectMatching),
      Subgraph.IsPerfectMatching.ExtendsToThreeEdgeColoring hM :=
  forall_subgraph_extends_iff_forall_oneFactor_extends.mpr
    (IsPMH.forall_extendsToThreeEdgeColoring hpmh hreg)

/-- A finite `3`-regular simple graph admitting a `2`-factor with an odd cycle is not PMH. -/
theorem not_isPMH_of_isKFactor_two_odd_cycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    {F : SimpleGraph V} (hF : G.IsKFactor F 2)
    {u : V} (p : F.Walk u u) (hp : p.IsCycle) (hodd : Odd p.length) :
    ¬ IsPMH G := by
  intro hpmh
  have heven :=
    (forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even hreg).mp
      (IsPMH.forall_extendsToThreeEdgeColoring hpmh hreg) hF p hp
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- A finite `3`-regular simple graph admitting a spanning $2$-regular subgraph with an odd cycle
is not PMH. -/
theorem not_isPMH_of_subgraph_two_factor_odd_cycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    {F : G.Subgraph} [∀ v : V, Fintype (F.neighborSet v)]
    (hspan : F.IsSpanning) (hdeg : ∀ v ∈ F.verts, F.degree v = 2)
    {u : V} (p : F.spanningCoe.Walk u u) (hp : p.IsCycle) (hodd : Odd p.length) :
    ¬ IsPMH G := by
  have hF : G.IsKFactor F.spanningCoe 2 := by
    refine isKFactor_iff.mpr ⟨F.spanningCoe_le, fun v ↦ ?_⟩
    have hfin : (F.spanningCoe.neighborSet v).Finite :=
      (G.neighborSet v).toFinite.subset (neighborSet_mono F.spanningCoe_le v)
    have hnc : (F.spanningCoe.neighborSet v).ncard = 2 := by
      change Nat.card (F.neighborSet v) = 2
      rw [Nat.card_eq_fintype_card]
      exact hdeg v (hspan v)
    rw [← hfin.cast_ncard_eq, hnc]
  exact not_isPMH_of_isKFactor_two_odd_cycle hreg hF p hp hodd

/-- Subgraph-coercion variant: a finite `3`-regular simple graph admitting a spanning subgraph
`F` whose induced graph `F.coe` is `2`-regular and contains an odd cycle is not PMH. -/
theorem not_isPMH_of_subgraph_coe_two_factor_odd_cycle [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3)
    {F : G.Subgraph} [F.coe.LocallyFinite]
    (hspan : F.IsSpanning) (hregF : F.coe.IsRegularOfDegree 2)
    {u : F.verts} (p : F.coe.Walk u u) (hp : p.IsCycle) (hodd : Odd p.length) :
    ¬ IsPMH G := by
  have hF : G.IsKFactor F.spanningCoe 2 := by
    refine isKFactor_iff.mpr ⟨F.spanningCoe_le, fun v ↦ ?_⟩
    have hfin : (F.spanningCoe.neighborSet v).Finite :=
      (G.neighborSet v).toFinite.subset (neighborSet_mono F.spanningCoe_le v)
    have hnc : (F.spanningCoe.neighborSet v).ncard = 2 := by
      have hbij : F.spanningCoe.neighborSet v ≃ F.coe.neighborSet ⟨v, hspan v⟩ :=
        (F.coeNeighborSetEquiv ⟨v, hspan v⟩).symm
      change Nat.card (F.spanningCoe.neighborSet v) = 2
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, F.coe.card_neighborSet_eq_degree]
      exact hregF.degree_eq ⟨v, hspan v⟩
    rw [← hfin.cast_ncard_eq, hnc]
  exact not_isPMH_of_isKFactor_two_odd_cycle hreg hF
    (p.map F.coeEmbeddingSpanningCoe.toHom) (hp.map F.coeEmbeddingSpanningCoe.injective)
    (by simpa using hodd)

end CubicPMHObstructions

/-! ### 4. Concrete Witnesses on K₄ and the 3-Prism -/

section Witnesses

/-- Every `1`-factor of $K_4$ (`⊤ : SimpleGraph (Fin 4)`) extends to a proper `3`-edge-coloring.
-/
theorem forall_extendsToThreeEdgeColoring_top_fin_four :
    ∀ ⦃μ : Fin 4 → Fin 4⦄ (hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor μ),
      IsOneFactor.ExtendsToThreeEdgeColoring hμ := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (IsRegularOfDegree.top (V := Fin 4))
  exact IsPMH.forall_extendsToThreeEdgeColoring isPMH_top_fin_four hreg

/-- Non-vacuity witness on $K_4$: there exists a `1`-factor of `⊤ : SimpleGraph (Fin 4)`
extending to a proper `3`-edge-coloring. -/
theorem exists_isOneFactor_extendsToThreeEdgeColoring_top_fin_four :
    ∃ (μ : Fin 4 → Fin 4) (hμ : (⊤ : SimpleGraph (Fin 4)).IsOneFactor μ),
      IsOneFactor.ExtendsToThreeEdgeColoring hμ := by
  obtain ⟨μ, hμ⟩ := IsPMH.exists_isOneFactor isPMH_top_fin_four
  exact ⟨μ, hμ, forall_extendsToThreeEdgeColoring_top_fin_four hμ⟩

/-- The $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)` is `3`-regular. -/
theorem isRegularOfDegree_three_prism :
    (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsRegularOfDegree 3 := by
  intro x
  rw [degree_boxProd, cycleGraph_degree_three_le (n := 0) (v := x.1),
    complete_graph_degree (V := Bool) x.2, Fintype.card_bool]

/-- The canonical $2$-factor of the $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)`, consisting
of two disjoint `3`-cycles `cycleGraph 3 □ (⊥ : SimpleGraph Bool)`. -/
@[expose] def threePrismTwoFactor : SimpleGraph (Fin 3 × Bool) :=
  cycleGraph 3 □ (⊥ : SimpleGraph Bool)

/-- Definitional expansion of `PaperLib.SimpleGraph.threePrismTwoFactor`. -/
theorem threePrismTwoFactor_def :
    threePrismTwoFactor = cycleGraph 3 □ (⊥ : SimpleGraph Bool) :=
  rfl

/-- Adjacency in `PaperLib.SimpleGraph.threePrismTwoFactor`. -/
@[simp, grind =]
theorem threePrismTwoFactor_adj (x y : Fin 3 × Bool) :
    threePrismTwoFactor.Adj x y ↔ (cycleGraph 3).Adj x.1 y.1 ∧ x.2 = y.2 := by
  rw [threePrismTwoFactor_def, boxProd_adj]
  simp

/-- `threePrismTwoFactor` is a `2`-factor of the $3$-prism
`cycleGraph 3 □ (⊤ : SimpleGraph Bool)`. -/
theorem isKFactor_threePrismTwoFactor :
    (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsKFactor threePrismTwoFactor 2 := by
  classical
  refine isKFactor_iff.mpr ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · rw [threePrismTwoFactor_adj] at hxy
    exact boxProd_adj.mpr (Or.inl hxy)
  · have hns : threePrismTwoFactor.neighborSet x =
        (cycleGraph 3 □ (⊥ : SimpleGraph Bool)).neighborSet x := by
      ext y
      rw [mem_neighborSet, threePrismTwoFactor_adj, mem_neighborSet, boxProd_adj]
      simp
    rw [hns, (cycleGraph 3 □ (⊥ : SimpleGraph Bool)).encard_neighborSet x, degree_boxProd,
      cycleGraph_degree_three_le (n := 0) (v := x.1), bot_degree x.2]

/-- The `3`-cycle on the `false` layer of `threePrismTwoFactor`. -/
@[expose] def threePrismOddCycle : threePrismTwoFactor.Walk (0, false) (0, false) :=
  _root_.SimpleGraph.Walk.map
    ⟨fun i ↦ (i, false), fun hij ↦ (threePrismTwoFactor_adj _ _).mpr ⟨hij, rfl⟩⟩
    (cycleGraph.cycle 0)

/-- Definitional expansion of `PaperLib.SimpleGraph.threePrismOddCycle`. -/
theorem threePrismOddCycle_def :
    threePrismOddCycle =
      _root_.SimpleGraph.Walk.map
        ⟨fun i ↦ (i, false), fun hij ↦ (threePrismTwoFactor_adj _ _).mpr ⟨hij, rfl⟩⟩
        (cycleGraph.cycle 0) :=
  rfl

/-- `threePrismOddCycle` has length `3`. -/
@[simp]
theorem length_threePrismOddCycle : threePrismOddCycle.length = 3 := by
  rw [threePrismOddCycle_def, _root_.SimpleGraph.Walk.length_map, cycleGraph.length_cycle]

/-- `threePrismOddCycle` is a simple cycle. -/
theorem isCycle_threePrismOddCycle : threePrismOddCycle.IsCycle :=
  cycleGraph.isCycle_cycle.map fun _ _ h ↦ congrArg Prod.fst h

/-- The $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)` is not PMH. -/
theorem not_isPMH_three_prism :
    ¬ IsPMH (cycleGraph 3 □ (⊤ : SimpleGraph Bool)) :=
  not_isPMH_of_isKFactor_two_odd_cycle isRegularOfDegree_three_prism
    isKFactor_threePrismTwoFactor threePrismOddCycle
    isCycle_threePrismOddCycle (by rw [length_threePrismOddCycle]; decide)

/-- The $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)` admits a `1`-factor that does not
extend to a proper `3`-edge-coloring. -/
theorem exists_isOneFactor_not_extendsToThreeEdgeColoring_three_prism :
    ∃ (μ : Fin 3 × Bool → Fin 3 × Bool)
      (hμ : (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsOneFactor μ),
      ¬ IsOneFactor.ExtendsToThreeEdgeColoring hμ := by
  by_contra! h
  have heven :=
    (forall_extendsToThreeEdgeColoring_iff_forall_isKFactor_two_even
      isRegularOfDegree_three_prism).mp h isKFactor_threePrismTwoFactor
      threePrismOddCycle isCycle_threePrismOddCycle
  rw [length_threePrismOddCycle] at heven
  exact (by decide : ¬ Even 3) heven

/-- The spoke `1`-factor of the $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)`, matching
`(i, b)` with `(i, !b)`. -/
@[expose] def threePrismSpoke : Fin 3 × Bool → Fin 3 × Bool :=
  fun x ↦ (x.1, !x.2)

/-- Definitional expansion of `PaperLib.SimpleGraph.threePrismSpoke`. -/
theorem threePrismSpoke_def (x : Fin 3 × Bool) :
    threePrismSpoke x = (x.1, !x.2) :=
  rfl

/-- Evaluation of `PaperLib.SimpleGraph.threePrismSpoke` on a pair `(i, b)`. -/
@[grind =]
theorem threePrismSpoke_apply (i : Fin 3) (b : Bool) :
    threePrismSpoke (i, b) = (i, !b) :=
  rfl

/-- `threePrismSpoke` is a `1`-factor of the $3$-prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)`. -/
theorem isOneFactor_threePrismSpoke :
    (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsOneFactor threePrismSpoke := by
  refine isOneFactor_iff.mpr ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases x with ⟨i, b⟩
    simp [threePrismSpoke]
  · exact boxProd_adj.mpr (Or.inr ⟨Bool.ne_not.mpr rfl, rfl⟩)

/-- The spoke `1`-factor of the $3$-prism does not extend to a proper `3`-edge-coloring. -/
theorem not_extendsToThreeEdgeColoring_threePrismSpoke :
    ¬ IsOneFactor.ExtendsToThreeEdgeColoring isOneFactor_threePrismSpoke := by
  rw [IsOneFactor.extendsToThreeEdgeColoring_iff]
  rintro ⟨c, hc, hc0⟩
  let P := cycleGraph 3 □ (⊤ : SimpleGraph Bool)
  have h01 : P.Adj (0, false) (1, false) := boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  have h12 : P.Adj (1, false) (2, false) := boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  have h20 : P.Adj (2, false) (0, false) := boxProd_adj.mpr (Or.inl ⟨by decide, rfl⟩)
  have hprop := isProperEdgeColoring_iff_forall_adj.mp hc
  have hne0 : ∀ (i j : Fin 3) (hij : P.Adj (i, false) (j, false)),
      c ⟨s((i, false), (j, false)), hij⟩ ≠ 0 := by
    intro i j hij hzero
    have hs : P.Adj (i, false) (i, true) := isOneFactor_threePrismSpoke.adj (i, false)
    have h0eq : c ⟨s((i, false), (i, true)), hs⟩ = 0 := hc0 (i, false)
    have heq := hprop (i, false) (j, false) (i, true) hij hs (hzero.trans h0eq.symm)
    exact Bool.false_ne_true (congrArg Prod.snd heq)
  have hc01 : c ⟨s((0, false), (1, false)), h01⟩ ≠ 0 := hne0 0 1 h01
  have hc12 : c ⟨s((1, false), (2, false)), h12⟩ ≠ 0 := hne0 1 2 h12
  have hc20 : c ⟨s((2, false), (0, false)), h20⟩ ≠ 0 := hne0 2 0 h20
  have h01_12 : c ⟨s((0, false), (1, false)), h01⟩ ≠ c ⟨s((1, false), (2, false)), h12⟩ := by
    intro h
    have heq : c ⟨s((1, false), (0, false)), h01.symm⟩ =
        c ⟨s((1, false), (2, false)), h12⟩ := by
      simpa [Sym2.eq_swap] using h
    have hv := hprop (1, false) (0, false) (2, false) h01.symm h12 heq
    exact (by decide : ((0, false) : Fin 3 × Bool) ≠ (2, false)) hv
  have h12_20 : c ⟨s((1, false), (2, false)), h12⟩ ≠ c ⟨s((2, false), (0, false)), h20⟩ := by
    intro h
    have heq : c ⟨s((2, false), (1, false)), h12.symm⟩ =
        c ⟨s((2, false), (0, false)), h20⟩ := by
      simpa [Sym2.eq_swap] using h
    have hv := hprop (2, false) (1, false) (0, false) h12.symm h20 heq
    exact (by decide : ((1, false) : Fin 3 × Bool) ≠ (0, false)) hv
  have h20_01 : c ⟨s((2, false), (0, false)), h20⟩ ≠ c ⟨s((0, false), (1, false)), h01⟩ := by
    intro h
    have heq : c ⟨s((0, false), (2, false)), h20.symm⟩ =
        c ⟨s((0, false), (1, false)), h01⟩ := by
      simpa [Sym2.eq_swap] using h
    have hv := hprop (0, false) (2, false) (1, false) h20.symm h01 heq
    exact (by decide : ((2, false) : Fin 3 × Bool) ≠ (1, false)) hv
  omega

end Witnesses

end PaperLib.SimpleGraph
