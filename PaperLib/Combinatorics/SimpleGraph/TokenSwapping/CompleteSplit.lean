module

public import PaperLib.Combinatorics.SimpleGraph.TokenSwapping.Defs
public import PaperLib.GroupTheory.Perm.FirstReturn.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.FinCases

/-!
# Token Swapping on Complete Split Graphs

This module develops the exact token swapping distance formula of Yasui, Abe, Yamanaka, and Hirayama
(2015) on complete split graphs and its general independent-set lower bound under standard Lean
axioms:

1. **Complete split graphs and completions (`PaperLib.SimpleGraph.IsCompleteSplit`,
   `PaperLib.SimpleGraph.completeSplitCompletion`)**: vertex partition into an independent set $I$
   and a clique $K = V \setminus I$ joined completely to $I$, connectivity whenever $K$ is nonempty,
   and the complete split completion of any graph relative to an independent set $I$.
2. **Complete split swap potential (`PaperLib.SimpleGraph.nonFixedSubCycles`,
   `PaperLib.SimpleGraph.splitSwapPotential`)**: the potential
   \[
     \Phi_I(\sigma) = |V| - c(\sigma) + 2|\mathcal{C}_I(\sigma)|,
   \]
   where $c(\sigma)$ is the orbit count of $\sigma$ and $\mathcal{C}_I(\sigma)$ is the finset of
   nontrivial cycles of $\sigma$ contained entirely in $I$.
3. **Cycle-update laws for left multiplication by a transposition**: merging two disjoint cycles
   decreases `TauCeti.orbitCount` by $1$, and splitting a cycle along two distinct points increases
   `TauCeti.orbitCount` by $1$, with explicit descriptions of `Equiv.Perm.permOrbit` and
   `Equiv.Perm.orbitsFinset`.
4. **Exact formula and general lower bound**:
   - `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_le_add_one_of_adj` and
     `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_le_length`: single-swap step bound and
     sequence-length lower bound;
   - `PaperLib.SimpleGraph.IsCompleteSplit.exists_adj_splitSwapPotential_eq`: existence of a
     potential-decreasing adjacent swap whenever $K \ne \emptyset$ and $\sigma \ne 1$;
   - `PaperLib.SimpleGraph.IsCompleteSplit.tokenSwapDist_eq_splitSwapPotential`: exact equality
     $\mathrm{tokenSwapDist}_{H'}(\sigma) = \Phi_I(\sigma)$ on complete split graphs;
   - `PaperLib.SimpleGraph.splitSwapPotential_le_length_of_isIndepSet`,
     `PaperLib.SimpleGraph.Connected.splitSwapPotential_le_tokenSwapDist`, and
     `PaperLib.SimpleGraph.tokenSwapDist_top_eq`: general independent-set lower bound and
     complete-graph specialization.

## Main definitions

- `PaperLib.SimpleGraph.IsCompleteSplit`: predicate for a finite complete split graph with
  independent part $I$ and clique part $K$.
- `PaperLib.SimpleGraph.completeSplitCompletion`: complete split completion of a graph relative to a
  vertex subset $I$.
- `PaperLib.SimpleGraph.nonFixedSubCycles`: finset of nontrivial cycles of a permutation contained
  wholly in $I$.
- `PaperLib.SimpleGraph.splitSwapPotential`: complete split swap potential
  $|V| - c(\sigma) + 2|\mathcal{C}_I(\sigma)|$.

## Main results

- `PaperLib.SimpleGraph.isCompleteSplit_def`, `PaperLib.SimpleGraph.isCompleteSplit_iff`,
  `PaperLib.SimpleGraph.IsCompleteSplit.connected`: complete split graph API and connectivity.
- `PaperLib.SimpleGraph.completeSplitCompletion_def`,
  `PaperLib.SimpleGraph.completeSplitCompletion_adj`,
  `PaperLib.SimpleGraph.IsIndepSet.completeSplitCompletion_adj`,
  `PaperLib.SimpleGraph.le_completeSplitCompletion`,
  `PaperLib.SimpleGraph.IsIndepSet.isCompleteSplit_completeSplitCompletion`,
  `PaperLib.SimpleGraph.IsIndepSet.connected_completeSplitCompletion`: complete split completion
  API.
- `PaperLib.SimpleGraph.nonFixedSubCycles_def`, `PaperLib.SimpleGraph.mem_nonFixedSubCycles`,
  `PaperLib.SimpleGraph.nonFixedSubCycles_one`, `PaperLib.SimpleGraph.nonFixedSubCycles_inv`,
  `PaperLib.SimpleGraph.splitSwapPotential_def`, `PaperLib.SimpleGraph.splitSwapPotential_one`,
  `PaperLib.SimpleGraph.splitSwapPotential_inv`: basic invariants of the split swap potential.
- `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_swap_mul_le_add_one`,
  `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_le_add_one_of_adj`,
  `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_mul_swap_le_add_one`,
  `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_le_length`,
  `PaperLib.SimpleGraph.IsCompleteSplit.splitSwapPotential_le_tokenSwapDist`,
  `PaperLib.SimpleGraph.IsCompleteSplit.exists_adj_splitSwapPotential_eq`,
  `PaperLib.SimpleGraph.IsCompleteSplit.tokenSwapDist_eq_splitSwapPotential`: exact token swapping
  theorem on complete split graphs.
- `PaperLib.SimpleGraph.splitSwapPotential_le_length_of_isIndepSet`,
  `PaperLib.SimpleGraph.splitSwapPotential_le_tokenSwapDist_of_exists`,
  `PaperLib.SimpleGraph.Connected.splitSwapPotential_le_tokenSwapDist`,
  `PaperLib.SimpleGraph.tokenSwapDist_top_eq`: independent-set lower bound and complete-graph
  formula.

## References

- K. Yasui, K. Abe, K. Yamanaka, and T. Hirayama, *Swapping labeled tokens on complete split
  graphs*, SIG Technical Reports (2015).
- É. Bonnet, T. Miltzow, and P. Rzążewski, *Complexity of Token Swapping and Its Variants*,
  Algorithmica **80**(9) (2018), 2656–2682, DOI: `10.1007/s00453-017-0387-0`.
- J. Kawahara, T. Saitoh, and R. Yoshinaka, *The Time Complexity of the Token Swapping Problem and
  Its Parallel Variants*, in: WALCOM 2017, LNCS **10167**, Springer, 2017, pp. 448–459,
  DOI: `10.1007/978-3-319-53925-6_35`.
- J. Kawahara, T. Saitoh, and R. Yoshinaka, *The Time Complexity of Permutation Routing via
  Matching, Token Swapping and a Variant*, Journal of Graph Algorithms and Applications **23**(1)
  (2019), 29–70, DOI: `10.7155/jgaa.00483`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
- S. Jukna, *Extremal Combinatorics*, 2nd ed., Springer, 2011,
  DOI: `10.1007/978-3-642-17364-6`.
- B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer, 2001,
  DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CompleteSplitGraph

variable {V : Type*}

/-- A finite simple graph $G$ on vertex set $V$ is a *complete split graph* with partition
$(I, K)$ if $I$ and $K$ partition $V$, $I$ is an independent set, $K$ is a clique, and every vertex
in $I$ is adjacent to every vertex in $K$. -/
def IsCompleteSplit [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I K : Finset V) : Prop :=
  Disjoint I K ∧ I ∪ K = Finset.univ ∧
    G.IsIndepSet (I : Set V) ∧ G.IsClique (K : Set V) ∧
    ∀ u ∈ I, ∀ v ∈ K, G.Adj u v

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCompleteSplit`. -/
theorem isCompleteSplit_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I K : Finset V) :
    IsCompleteSplit G I K =
      (Disjoint I K ∧ I ∪ K = Finset.univ ∧
        G.IsIndepSet (I : Set V) ∧ G.IsClique (K : Set V) ∧
        ∀ u ∈ I, ∀ v ∈ K, G.Adj u v) := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCompleteSplit`. -/
@[grind =]
theorem isCompleteSplit_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I K : Finset V} :
    IsCompleteSplit G I K ↔
      Disjoint I K ∧ I ∪ K = Finset.univ ∧
        G.IsIndepSet (I : Set V) ∧ G.IsClique (K : Set V) ∧
        ∀ u ∈ I, ∀ v ∈ K, G.Adj u v :=
  Iff.rfl

namespace IsCompleteSplit

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I K : Finset V}

/-- The independent part $I$ and clique part $K$ of a complete split graph are disjoint. -/
theorem disjoint (h : IsCompleteSplit G I K) : Disjoint I K :=
  h.1

/-- The parts $I$ and $K$ of a complete split graph cover `Finset.univ`. -/
theorem union_eq_univ (h : IsCompleteSplit G I K) : I ∪ K = Finset.univ :=
  h.2.1

/-- The part $I$ of a complete split graph is an independent set. -/
theorem isIndepSet (h : IsCompleteSplit G I K) : G.IsIndepSet (I : Set V) :=
  h.2.2.1

/-- The part $K$ of a complete split graph is a clique. -/
theorem isClique (h : IsCompleteSplit G I K) : G.IsClique (K : Set V) :=
  h.2.2.2.1

/-- Every vertex in $I$ is adjacent to every vertex in $K$ in a complete split graph. -/
theorem adj_of_mem (h : IsCompleteSplit G I K) {u v : V} (hu : u ∈ I) (hv : v ∈ K) :
    G.Adj u v :=
  h.2.2.2.2 u hu v hv

/-- Every vertex belongs to $I$ or $K$ in a complete split graph. -/
theorem mem_or_mem (h : IsCompleteSplit G I K) (v : V) : v ∈ I ∨ v ∈ K := by
  have hv : v ∈ I ∪ K := h.union_eq_univ ▸ Finset.mem_univ v
  exact Finset.mem_union.mp hv

/-- In a complete split graph with partition $(I, K)$, a vertex lies outside $I$ if and only if it
lies in $K$. -/
theorem not_mem_I_iff (h : IsCompleteSplit G I K) {v : V} : v ∉ I ↔ v ∈ K := by
  refine ⟨fun hvI ↦ (h.mem_or_mem v).resolve_left hvI, fun hvK hvI ↦ ?_⟩
  exact Finset.disjoint_left.mp h.disjoint hvI hvK

/-- In a complete split graph with partition $(I, K)$, any vertex outside $K$ belongs to $I$. -/
theorem mem_I_of_not_mem_K (h : IsCompleteSplit G I K) {v : V} (hvK : v ∉ K) : v ∈ I :=
  (h.mem_or_mem v).resolve_right hvK

/-- In a complete split graph with partition $(I, K)$, the complement $I^c$ equals $K$. -/
theorem compl_eq (h : IsCompleteSplit G I K) : Iᶜ = K := by
  ext v
  simp [h.not_mem_I_iff]

/-- Two vertices $u, v$ are adjacent in a complete split graph with partition $(I, K)$ if and only
if $u \ne v$ and not both $u$ and $v$ lie in $I$. -/
theorem adj_iff (h : IsCompleteSplit G I K) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I) := by
  refine ⟨fun hadj ↦ ⟨hadj.ne, fun ⟨hu, hv⟩ ↦ h.isIndepSet hu hv hadj.ne hadj⟩, ?_⟩
  rintro ⟨hne, hnot⟩
  by_cases hu : u ∈ I
  · have hv : v ∈ K := h.not_mem_I_iff.mp fun hvI ↦ hnot ⟨hu, hvI⟩
    exact h.adj_of_mem hu hv
  · have huK : u ∈ K := h.not_mem_I_iff.mp hu
    by_cases hv : v ∈ I
    · exact (h.adj_of_mem hv huK).symm
    · exact h.isClique huK (h.not_mem_I_iff.mp hv) hne

/-- A complete split graph with nonempty clique part $K$ is connected. -/
theorem connected (h : IsCompleteSplit G I K) (hK : K.Nonempty) : G.Connected := by
  obtain ⟨k₀, hk₀⟩ := hK
  let _ : Nonempty V := ⟨k₀⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    exact Reachable.refl u
  · by_cases hI : u ∈ I ∧ v ∈ I
    · exact (h.adj_of_mem hI.1 hk₀).reachable.trans (h.adj_of_mem hI.2 hk₀).symm.reachable
    · exact (h.adj_iff.mpr ⟨huv, hI⟩).reachable

end IsCompleteSplit

/-- The complete split completion of a simple graph $G$ relative to a vertex subset $I \subseteq V$,
obtained by adjoining all missing edges with at least one endpoint outside $I$. -/
def completeSplitCompletion (G : SimpleGraph V) (I : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I))
  symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ Or.inl hG.symm)
    (fun ⟨hne, hI⟩ ↦ Or.inr ⟨hne.symm, fun ⟨hv, hu⟩ ↦ hI ⟨hu, hv⟩⟩)⟩
  loopless := ⟨fun u h ↦ h.elim (G.loopless.irrefl u) (fun ⟨hne, _⟩ ↦ hne rfl)⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.completeSplitCompletion`. -/
theorem completeSplitCompletion_def (G : SimpleGraph V) (I : Finset V) (u v : V) :
    (completeSplitCompletion G I).Adj u v =
      (G.Adj u v ∨ (u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I))) := by
  rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.completeSplitCompletion`. -/
@[simp, grind =]
theorem completeSplitCompletion_adj {G : SimpleGraph V} {I : Finset V} {u v : V} :
    (completeSplitCompletion G I).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I)) :=
  Iff.rfl

/-- When $I$ is an independent set of $G$, adjacency in `completeSplitCompletion G I` holds if and
only if $u \ne v$ and not both $u$ and $v$ lie in $I$. -/
theorem IsIndepSet.completeSplitCompletion_adj {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {u v : V} :
    (completeSplitCompletion G I).Adj u v ↔ u ≠ v ∧ ¬ (u ∈ I ∧ v ∈ I) := by
  rw [PaperLib.SimpleGraph.completeSplitCompletion_adj]
  refine ⟨fun h ↦ h.elim (fun hG ↦ ⟨hG.ne, fun ⟨hu, hv⟩ ↦ hI hu hv hG.ne hG⟩) id, Or.inr⟩

/-- Every graph $G$ is a subgraph of its complete split completion `completeSplitCompletion G I`. -/
theorem le_completeSplitCompletion (G : SimpleGraph V) (I : Finset V) :
    G ≤ completeSplitCompletion G I :=
  fun _ _ h ↦ Or.inl h

/-- When $I$ is an independent set of a finite graph $G$, the completion
`completeSplitCompletion G I` is a complete split graph with partition $(I, I^c)$. -/
theorem IsIndepSet.isCompleteSplit_completeSplitCompletion [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    IsCompleteSplit (completeSplitCompletion G I) I Iᶜ := by
  rw [isCompleteSplit_iff]
  refine ⟨disjoint_compl_right, Finset.union_compl I, ?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    exact ((IsIndepSet.completeSplitCompletion_adj hI).mp hadj).2 ⟨hu, hv⟩
  · intro u hu v _ hne
    rw [IsIndepSet.completeSplitCompletion_adj hI]
    exact ⟨hne, fun ⟨huI, _⟩ ↦ Finset.mem_compl.mp hu huI⟩
  · intro u hu v hv
    have hne : u ≠ v := fun hEq ↦ Finset.mem_compl.mp hv (hEq ▸ hu)
    rw [IsIndepSet.completeSplitCompletion_adj hI]
    exact ⟨hne, fun ⟨_, hvI⟩ ↦ Finset.mem_compl.mp hv hvI⟩

/-- When $I$ is an independent set of $G$ whose complement $I^c$ is nonempty, the completion
`completeSplitCompletion G I` is connected. -/
theorem IsIndepSet.connected_completeSplitCompletion [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hK : Iᶜ.Nonempty) :
    (completeSplitCompletion G I).Connected :=
  (IsIndepSet.isCompleteSplit_completeSplitCompletion hI).connected hK

end CompleteSplitGraph

section CycleUpdate

private lemma permOrbit_inv {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (x : V) :
    σ⁻¹.permOrbit x = σ.permOrbit x := by
  ext y
  simp [Equiv.Perm.mem_permOrbit, Equiv.Perm.sameCycle_inv]

@[simp]
private lemma orbitsFinset_inv {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    σ⁻¹.orbitsFinset = σ.orbitsFinset := by
  ext O
  simp [Equiv.Perm.mem_orbitsFinset, permOrbit_inv]

private lemma mem_permOrbit_iff_exists_nat_lt {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {x y : V} :
    y ∈ σ.permOrbit x ↔ ∃ k : ℕ, k < Function.minimalPeriod σ x ∧ (σ ^ k) x = y := by
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := Equiv.Perm.mem_permOrbit.mp hy
    set d := Function.minimalPeriod σ x
    have hd_pos : (0 : ℤ) < (d : ℤ) := by
      exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
    set r : ℕ := (z % (d : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (ne_of_gt hd_pos)
    have hr_lt : r < d := by
      have hmod := Int.emod_lt_of_pos z hd_pos
      omega
    refine ⟨r, hr_lt, ?_⟩
    rw [← zpow_natCast, Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd]
    refine ⟨-(z / (d : ℤ)), ?_⟩
    have hr_int : (r : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hdiv : (r : ℤ) + (Function.minimalPeriod σ x : ℤ) * (z / (d : ℤ)) = z := by
      simpa [d, ← hr_int] using Int.emod_add_mul_ediv z (d : ℤ)
    rw [Int.mul_neg]
    conv_lhs => rw [← hdiv, sub_add_cancel_left]
  · rintro ⟨k, _, rfl⟩
    exact Equiv.Perm.mem_permOrbit.mpr ⟨(k : ℤ), by simp⟩

private lemma pow_swap_mul_lt_minimalPeriod {V : Type*} [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    ∀ k : ℕ, k < Function.minimalPeriod σ v → ((Equiv.swap u v * σ) ^ k) v = (σ ^ k) v := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    have hk' : k < Function.minimalPeriod σ v := Nat.lt_of_succ_lt hk
    have hstep : σ ((σ ^ k) v) = (σ ^ (k + 1)) v := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [pow_succ', Equiv.Perm.mul_apply, ih hk', Equiv.Perm.mul_apply, hstep]
    have hne_u : (σ ^ (k + 1)) v ≠ u := by
      intro hEq
      exact huv_nc (Equiv.Perm.SameCycle.symm
        ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hEq⟩)
    have hne_v : (σ ^ (k + 1)) v ≠ v :=
      Equiv.Perm.pow_ne_self_of_lt_minimalPeriod σ v (Nat.succ_pos k) hk
    exact Equiv.swap_apply_of_ne_of_ne hne_u hne_v

private lemma pow_minimalPeriod_swap_mul_eq {V : Type*} [Finite V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    ((Equiv.swap u v * σ) ^ Function.minimalPeriod σ v) v = u := by
  set m := Function.minimalPeriod σ v
  have hm_pos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts v)
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
  have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
  have hstep : σ ((σ ^ (m - 1)) v) = (σ ^ m) v := by
    conv_rhs => rw [hm_eq, pow_succ', Equiv.Perm.mul_apply]
  calc
    ((Equiv.swap u v * σ) ^ m) v
      = ((Equiv.swap u v * σ) ^ ((m - 1) + 1)) v := by conv_lhs => rw [hm_eq]
    _ = (Equiv.swap u v * σ) (((Equiv.swap u v * σ) ^ (m - 1)) v) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    _ = (Equiv.swap u v * σ) ((σ ^ (m - 1)) v) := by
      rw [pow_swap_mul_lt_minimalPeriod huv_nc (m - 1) hlt]
    _ = Equiv.swap u v (σ ((σ ^ (m - 1)) v)) := by
      rw [Equiv.Perm.mul_apply]
    _ = Equiv.swap u v ((σ ^ m) v) := by rw [hstep]
    _ = Equiv.swap u v v := by rw [Equiv.Perm.pow_minimalPeriod]
    _ = u := Equiv.swap_apply_right u v

private lemma permOrbit_swap_mul_right_of_not_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    (Equiv.swap u v * σ).permOrbit v = σ.permOrbit u ∪ σ.permOrbit v := by
  set τ := Equiv.swap u v * σ
  have hvu_nc : ¬ σ.SameCycle v u := fun h ↦ huv_nc h.symm
  have hτvu : τ.SameCycle v u :=
    ⟨(Function.minimalPeriod σ v : ℤ), by simpa using pow_minimalPeriod_swap_mul_eq huv_nc⟩
  have hsub : ∀ z ∈ σ.permOrbit u ∪ σ.permOrbit v, τ.SameCycle v z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzu | hzv
    · obtain ⟨j, hj, rfl⟩ := mem_permOrbit_iff_exists_nat_lt.mp hzu
      have hj_eq : (τ ^ j) u = (σ ^ j) u := by
        simpa [τ, Equiv.swap_comm] using pow_swap_mul_lt_minimalPeriod hvu_nc j hj
      exact hτvu.trans ⟨(j : ℤ), by simpa using hj_eq⟩
    · obtain ⟨k, hk, rfl⟩ := mem_permOrbit_iff_exists_nat_lt.mp hzv
      exact ⟨(k : ℤ), by simpa using pow_swap_mul_lt_minimalPeriod huv_nc k hk⟩
  have hclosed : ∀ z ∈ σ.permOrbit u ∪ σ.permOrbit v, τ z ∈ σ.permOrbit u ∪ σ.permOrbit v := by
    intro z hz
    have hσz : σ z ∈ σ.permOrbit u ∪ σ.permOrbit v := by
      rcases Finset.mem_union.mp hz with hzu | hzv
      · exact Finset.mem_union_left _ ((Equiv.Perm.apply_mem_permOrbit_iff σ u z).mpr hzu)
      · exact Finset.mem_union_right _ ((Equiv.Perm.apply_mem_permOrbit_iff σ v z).mpr hzv)
    rw [Equiv.Perm.mul_apply]
    by_cases h1 : σ z = u
    · rw [h1, Equiv.swap_apply_left]
      exact Finset.mem_union_right _ (Equiv.Perm.self_mem_permOrbit σ v)
    · by_cases h2 : σ z = v
      · rw [h2, Equiv.swap_apply_right]
        exact Finset.mem_union_left _ (Equiv.Perm.self_mem_permOrbit σ u)
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hσz
  have hpow : ∀ n : ℕ, (τ ^ n) v ∈ σ.permOrbit u ∪ σ.permOrbit v := by
    intro n
    induction n with
    | zero => exact Finset.mem_union_right _ (Equiv.Perm.self_mem_permOrbit σ v)
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  ext z
  rw [Equiv.Perm.mem_permOrbit]
  refine ⟨fun hz ↦ ?_, hsub z⟩
  obtain ⟨n, _, rfl⟩ := mem_permOrbit_iff_exists_nat_lt.mp (Equiv.Perm.mem_permOrbit.mpr hz)
  exact hpow n

private lemma permOrbit_swap_mul_left_of_not_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    (Equiv.swap u v * σ).permOrbit u = σ.permOrbit u ∪ σ.permOrbit v := by
  have hvu_nc : ¬ σ.SameCycle v u := fun h ↦ huv_nc h.symm
  rw [Equiv.swap_comm, permOrbit_swap_mul_right_of_not_sameCycle hvu_nc, Finset.union_comm]

private lemma permOrbit_swap_mul_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v x : V}
    (hxu : x ∉ σ.permOrbit u) (hxv : x ∉ σ.permOrbit v) :
    (Equiv.swap u v * σ).permOrbit x = σ.permOrbit x := by
  set τ := Equiv.swap u v * σ
  have hstep : ∀ z ∈ σ.permOrbit x, τ z = σ z := by
    intro z hz
    have hσz : σ z ∈ σ.permOrbit x := (Equiv.Perm.apply_mem_permOrbit_iff σ x z).mpr hz
    have hne_u : σ z ≠ u := fun hEq ↦
      hxu (Equiv.Perm.mem_permOrbit.mpr (Equiv.Perm.mem_permOrbit.mp (hEq ▸ hσz)).symm)
    have hne_v : σ z ≠ v := fun hEq ↦
      hxv (Equiv.Perm.mem_permOrbit.mpr (Equiv.Perm.mem_permOrbit.mp (hEq ▸ hσz)).symm)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
  have hpow : ∀ n : ℕ, (τ ^ n) x = (σ ^ n) x ∧ (τ ^ n) x ∈ σ.permOrbit x := by
    intro n
    induction n with
    | zero => exact ⟨rfl, Equiv.Perm.self_mem_permOrbit σ x⟩
    | succ n ih =>
      have hσ_succ : σ ((σ ^ n) x) = (σ ^ (n + 1)) x := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      rw [pow_succ', Equiv.Perm.mul_apply, hstep _ ih.2, ih.1, hσ_succ]
      exact ⟨rfl, Equiv.Perm.pow_apply_mem_permOrbit σ (Equiv.Perm.self_mem_permOrbit σ x) (n + 1)⟩
  ext y
  rw [mem_permOrbit_iff_exists_nat_lt, mem_permOrbit_iff_exists_nat_lt]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, _, rfl⟩
    rw [(hpow n).1]
    exact mem_permOrbit_iff_exists_nat_lt.mp
      (Equiv.Perm.pow_apply_mem_permOrbit σ (Equiv.Perm.self_mem_permOrbit σ x) n)
  · rintro ⟨n, _, rfl⟩
    rw [← (hpow n).1]
    exact mem_permOrbit_iff_exists_nat_lt.mp
      (Equiv.Perm.pow_apply_mem_permOrbit τ (Equiv.Perm.self_mem_permOrbit τ x) n)

private lemma orbitsFinset_swap_mul_of_not_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    (Equiv.swap u v * σ).orbitsFinset =
      insert (σ.permOrbit u ∪ σ.permOrbit v)
        ((σ.orbitsFinset.erase (σ.permOrbit u)).erase (σ.permOrbit v)) := by
  set τ := Equiv.swap u v * σ
  ext O
  simp only [Finset.mem_insert, Finset.mem_erase, Equiv.Perm.mem_orbitsFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    by_cases hxu : x ∈ σ.permOrbit u
    · refine Or.inl ?_
      have hEq : τ.permOrbit x = τ.permOrbit u :=
        Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
          (Equiv.Perm.mem_permOrbit.mp
            (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸
              Finset.mem_union_left _ hxu)).symm
      exact hEq.trans (permOrbit_swap_mul_left_of_not_sameCycle huv_nc)
    · by_cases hxv : x ∈ σ.permOrbit v
      · refine Or.inl ?_
        have hEq : τ.permOrbit x = τ.permOrbit v :=
          Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
            (Equiv.Perm.mem_permOrbit.mp
              (permOrbit_swap_mul_right_of_not_sameCycle huv_nc ▸
                Finset.mem_union_right _ hxv)).symm
        exact hEq.trans (permOrbit_swap_mul_right_of_not_sameCycle huv_nc)
      · refine Or.inr ⟨fun hEq ↦ hxv ?_, fun hEq ↦ hxu ?_, x,
          (permOrbit_swap_mul_of_not_mem hxu hxv).symm⟩
        · rw [permOrbit_swap_mul_of_not_mem hxu hxv] at hEq
          exact hEq ▸ Equiv.Perm.self_mem_permOrbit σ x
        · rw [permOrbit_swap_mul_of_not_mem hxu hxv] at hEq
          exact hEq ▸ Equiv.Perm.self_mem_permOrbit σ x
  · rintro (rfl | ⟨hne_v, hne_u, x, rfl⟩)
    · exact ⟨v, permOrbit_swap_mul_right_of_not_sameCycle huv_nc⟩
    · have hxu : x ∉ σ.permOrbit u := fun hx ↦
        hne_u (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr (Equiv.Perm.mem_permOrbit.mp hx).symm)
      have hxv : x ∉ σ.permOrbit v := fun hx ↦
        hne_v (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr (Equiv.Perm.mem_permOrbit.mp hx).symm)
      exact ⟨x, permOrbit_swap_mul_of_not_mem hxu hxv⟩

private lemma orbitCount_swap_mul_of_not_sameCycle {V : Type*} [Finite V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_nc : ¬ σ.SameCycle u v) :
    TauCeti.orbitCount (Equiv.swap u v * σ) + 1 = TauCeti.orbitCount σ := by
  have : Fintype V := Fintype.ofFinite V
  set τ := Equiv.swap u v * σ
  have hle : ∀ {x y : V}, σ.SameCycle x y → τ.SameCycle x y := by
    intro x y hxy
    by_cases hxu : x ∈ σ.permOrbit u
    · have hyu : y ∈ σ.permOrbit u :=
        Equiv.Perm.mem_permOrbit.mpr ((Equiv.Perm.mem_permOrbit.mp hxu).trans hxy)
      have hxτ : τ.SameCycle u x :=
        Equiv.Perm.mem_permOrbit.mp
          (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸ Finset.mem_union_left _ hxu)
      have hyτ : τ.SameCycle u y :=
        Equiv.Perm.mem_permOrbit.mp
          (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸ Finset.mem_union_left _ hyu)
      exact hxτ.symm.trans hyτ
    · by_cases hxv : x ∈ σ.permOrbit v
      · have hyv : y ∈ σ.permOrbit v :=
          Equiv.Perm.mem_permOrbit.mpr ((Equiv.Perm.mem_permOrbit.mp hxv).trans hxy)
        have hxτ : τ.SameCycle v x :=
          Equiv.Perm.mem_permOrbit.mp
            (permOrbit_swap_mul_right_of_not_sameCycle huv_nc ▸ Finset.mem_union_right _ hxv)
        have hyτ : τ.SameCycle v y :=
          Equiv.Perm.mem_permOrbit.mp
            (permOrbit_swap_mul_right_of_not_sameCycle huv_nc ▸ Finset.mem_union_right _ hyv)
        exact hxτ.symm.trans hyτ
      · rw [← Equiv.Perm.mem_permOrbit, permOrbit_swap_mul_of_not_mem hxu hxv,
          Equiv.Perm.mem_permOrbit]
        exact hxy
  have hmerge : ∀ {x y : V}, τ.SameCycle x y → σ.SameCycle x y ∨
      ((σ.SameCycle x u ∨ σ.SameCycle x v) ∧ (σ.SameCycle y u ∨ σ.SameCycle y v)) := by
    intro x y hxy
    by_cases hxu : x ∈ σ.permOrbit u
    · have hy_mem : y ∈ σ.permOrbit u ∪ σ.permOrbit v := by
        rw [← permOrbit_swap_mul_left_of_not_sameCycle huv_nc, Equiv.Perm.mem_permOrbit]
        have hxτ : τ.SameCycle u x :=
          Equiv.Perm.mem_permOrbit.mp
            (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸ Finset.mem_union_left _ hxu)
        exact hxτ.trans hxy
      refine Or.inr ⟨Or.inl (Equiv.Perm.mem_permOrbit.mp hxu).symm, ?_⟩
      rcases Finset.mem_union.mp hy_mem with hyu | hyv
      · exact Or.inl (Equiv.Perm.mem_permOrbit.mp hyu).symm
      · exact Or.inr (Equiv.Perm.mem_permOrbit.mp hyv).symm
    · by_cases hxv : x ∈ σ.permOrbit v
      · have hy_mem : y ∈ σ.permOrbit u ∪ σ.permOrbit v := by
          rw [← permOrbit_swap_mul_right_of_not_sameCycle huv_nc, Equiv.Perm.mem_permOrbit]
          have hxτ : τ.SameCycle v x :=
            Equiv.Perm.mem_permOrbit.mp
              (permOrbit_swap_mul_right_of_not_sameCycle huv_nc ▸ Finset.mem_union_right _ hxv)
          exact hxτ.trans hxy
        refine Or.inr ⟨Or.inr (Equiv.Perm.mem_permOrbit.mp hxv).symm, ?_⟩
        rcases Finset.mem_union.mp hy_mem with hyu | hyv
        · exact Or.inl (Equiv.Perm.mem_permOrbit.mp hyu).symm
        · exact Or.inr (Equiv.Perm.mem_permOrbit.mp hyv).symm
      · rw [← Equiv.Perm.mem_permOrbit, permOrbit_swap_mul_of_not_mem hxu hxv,
          Equiv.Perm.mem_permOrbit] at hxy
        exact Or.inl hxy
  have hab : τ.SameCycle u v :=
    Equiv.Perm.mem_permOrbit.mp
      (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸
        Finset.mem_union_right _ (Equiv.Perm.self_mem_permOrbit σ v))
  exact TauCeti.orbitCount_add_one_of_merge hle hmerge hab huv_nc

private lemma not_sameCycle_swap_mul_of_sameCycle {V : Type*} [Finite V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_sc : σ.SameCycle u v) (huv_ne : u ≠ v) :
    ¬ (Equiv.swap u v * σ).SameCycle u v := by
  have : Fintype V := Fintype.ofFinite V
  set τ := Equiv.swap u v * σ
  set m := Function.minimalPeriod σ u
  obtain ⟨r, hr_lt, hr_eq⟩ :=
    mem_permOrbit_iff_exists_nat_lt.mp (Equiv.Perm.mem_permOrbit.mpr huv_sc)
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact absurd (by simpa using hr_eq) huv_ne
    · exact hpos
  let C : Finset V := (Finset.range r).image fun j ↦ (σ ^ j) u
  have hpow_ne : ∀ j k : ℕ, j < m → k < m → j ≠ k → (σ ^ j) u ≠ (σ ^ k) u := by
    intro j k hj hk hne hEq
    have hdvd : (m : ℤ) ∣ (j : ℤ) - (k : ℤ) :=
      (Equiv.Perm.zpow_eq_zpow_iff_minimalPeriod_dvd σ u j k).mp (by simpa using hEq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (m : ℤ) ∣ (k : ℤ) - (j : ℤ) := dvd_sub_comm.mp hdvd
      have hle : (m : ℤ) ≤ (k : ℤ) - (j : ℤ) := Int.le_of_dvd (by omega) h1
      omega
    · have hle : (m : ℤ) ≤ (j : ℤ) - (k : ℤ) := Int.le_of_dvd (by omega) hdvd
      omega
  have hu_mem : u ∈ C :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr_pos, rfl⟩
  have hv_notMem : v ∉ C := by
    intro hvC
    obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hvC
    have hj_lt : j < r := Finset.mem_range.mp hj
    exact hpow_ne j r (hj_lt.trans hr_lt) hr_lt hj_lt.ne (hj_eq.trans hr_eq.symm)
  have hclosed : ∀ z ∈ C, τ z ∈ C := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj_lt : j < r := Finset.mem_range.mp hj
    have hstep : σ ((σ ^ j) u) = (σ ^ (j + 1)) u := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [Equiv.Perm.mul_apply, hstep]
    by_cases hjr : j + 1 = r
    · rw [hjr, hr_eq, Equiv.swap_apply_right]
      exact hu_mem
    · have hj1_lt : j + 1 < r := by omega
      have hne_u : (σ ^ (j + 1)) u ≠ u :=
        Equiv.Perm.pow_ne_self_of_lt_minimalPeriod σ u (Nat.succ_pos j) (hj1_lt.trans hr_lt)
      have hne_v : (σ ^ (j + 1)) u ≠ v := by
        rw [← hr_eq]
        exact hpow_ne (j + 1) r (hj1_lt.trans hr_lt) hr_lt hjr
      rw [Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
      exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr hj1_lt, rfl⟩
  have hpow_mem : ∀ n : ℕ, (τ ^ n) u ∈ C := by
    intro n
    induction n with
    | zero => exact hu_mem
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  intro hτ_sc
  obtain ⟨n, _, hn_eq⟩ :=
    mem_permOrbit_iff_exists_nat_lt.mp (Equiv.Perm.mem_permOrbit.mpr hτ_sc)
  exact hv_notMem (hn_eq ▸ hpow_mem n)

private lemma disjoint_and_union_permOrbit_swap_mul_of_sameCycle
    {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_sc : σ.SameCycle u v) (huv_ne : u ≠ v) :
    Disjoint ((Equiv.swap u v * σ).permOrbit u) ((Equiv.swap u v * σ).permOrbit v) ∧
      (Equiv.swap u v * σ).permOrbit u ∪ (Equiv.swap u v * σ).permOrbit v = σ.permOrbit u := by
  set τ := Equiv.swap u v * σ
  have hτ_nc : ¬ τ.SameCycle u v := not_sameCycle_swap_mul_of_sameCycle huv_sc huv_ne
  have hσ_eq : Equiv.swap u v * τ = σ := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  refine ⟨Equiv.Perm.disjoint_permOrbit_of_ne (mt Equiv.Perm.permOrbit_eq_permOrbit_iff.mp hτ_nc),
    ?_⟩
  rw [← hσ_eq]
  exact (permOrbit_swap_mul_left_of_not_sameCycle hτ_nc).symm

private lemma permOrbit_swap_mul_of_not_mem_of_sameCycle
    {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v x : V} (huv_sc : σ.SameCycle u v) (huv_ne : u ≠ v)
    (hx : x ∉ σ.permOrbit u) :
    (Equiv.swap u v * σ).permOrbit x = σ.permOrbit x := by
  set τ := Equiv.swap u v * σ
  have hσ_eq : Equiv.swap u v * τ = σ := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hunion : τ.permOrbit u ∪ τ.permOrbit v = σ.permOrbit u :=
    (disjoint_and_union_permOrbit_swap_mul_of_sameCycle huv_sc huv_ne).2
  have hxu : x ∉ τ.permOrbit u := fun h ↦ hx (hunion ▸ Finset.mem_union_left _ h)
  have hxv : x ∉ τ.permOrbit v := fun h ↦ hx (hunion ▸ Finset.mem_union_right _ h)
  have hback := permOrbit_swap_mul_of_not_mem hxu hxv
  rw [hσ_eq] at hback
  exact hback.symm

private lemma orbitsFinset_swap_mul_of_sameCycle {V : Type*} [Fintype V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_sc : σ.SameCycle u v) (huv_ne : u ≠ v) :
    (Equiv.swap u v * σ).orbitsFinset =
      insert ((Equiv.swap u v * σ).permOrbit u)
        (insert ((Equiv.swap u v * σ).permOrbit v) (σ.orbitsFinset.erase (σ.permOrbit u))) := by
  set τ := Equiv.swap u v * σ
  have hunion : τ.permOrbit u ∪ τ.permOrbit v = σ.permOrbit u :=
    (disjoint_and_union_permOrbit_swap_mul_of_sameCycle huv_sc huv_ne).2
  ext O
  simp only [Finset.mem_insert, Finset.mem_erase, Equiv.Perm.mem_orbitsFinset]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ σ.permOrbit u
    · rw [← hunion, Finset.mem_union] at hx
      rcases hx with hxu | hxv
      · exact Or.inl (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
          (Equiv.Perm.mem_permOrbit.mp hxu).symm)
      · exact Or.inr (Or.inl (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
          (Equiv.Perm.mem_permOrbit.mp hxv).symm))
    · refine Or.inr (Or.inr ⟨fun hEq ↦ hx ?_, x,
        (permOrbit_swap_mul_of_not_mem_of_sameCycle huv_sc huv_ne hx).symm⟩)
      rw [permOrbit_swap_mul_of_not_mem_of_sameCycle huv_sc huv_ne hx] at hEq
      exact hEq ▸ Equiv.Perm.self_mem_permOrbit σ x
  · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
    · exact ⟨u, rfl⟩
    · exact ⟨v, rfl⟩
    · have hx : x ∉ σ.permOrbit u := fun h ↦
        hne (Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr (Equiv.Perm.mem_permOrbit.mp h).symm)
      exact ⟨x, permOrbit_swap_mul_of_not_mem_of_sameCycle huv_sc huv_ne hx⟩

private lemma orbitCount_swap_mul_of_sameCycle {V : Type*} [Finite V] [DecidableEq V]
    {σ : Equiv.Perm V} {u v : V} (huv_sc : σ.SameCycle u v) (huv_ne : u ≠ v) :
    TauCeti.orbitCount σ + 1 = TauCeti.orbitCount (Equiv.swap u v * σ) := by
  set τ := Equiv.swap u v * σ
  have hτ_nc : ¬ τ.SameCycle u v := not_sameCycle_swap_mul_of_sameCycle huv_sc huv_ne
  have hσ_eq : Equiv.swap u v * τ = σ := by
    rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hmerge := orbitCount_swap_mul_of_not_sameCycle hτ_nc
  rwa [hσ_eq] at hmerge

end CycleUpdate

section SplitSwapPotential

/-- The finset of nontrivial cycles (`card ≥ 2`) of a permutation `σ` whose vertex sets are
wholly contained in `I`. -/
def nonFixedSubCycles {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) : Finset (Finset V) :=
  σ.orbitsFinset.filter fun C ↦ 2 ≤ C.card ∧ C ⊆ I

/-- Definitional unfolding of `PaperLib.SimpleGraph.nonFixedSubCycles`. -/
theorem nonFixedSubCycles_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) :
    nonFixedSubCycles I σ =
      σ.orbitsFinset.filter fun C ↦ 2 ≤ C.card ∧ C ⊆ I := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.nonFixedSubCycles`. -/
@[simp, grind =]
theorem mem_nonFixedSubCycles {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V} {σ : Equiv.Perm V} {C : Finset V} :
    C ∈ nonFixedSubCycles I σ ↔
      C ∈ σ.orbitsFinset ∧ 2 ≤ C.card ∧ C ⊆ I :=
  Finset.mem_filter

/-- The identity permutation has no nontrivial cycles, so `nonFixedSubCycles I 1 = ∅`. -/
@[simp]
theorem nonFixedSubCycles_one {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V) :
    nonFixedSubCycles I (1 : Equiv.Perm V) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  obtain ⟨hOrb, hcard, _⟩ := mem_nonFixedSubCycles.mp hC
  obtain ⟨x, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp hOrb
  have hsing : (1 : Equiv.Perm V).permOrbit x = {x} :=
    Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by simp)
  rw [hsing, Finset.card_singleton] at hcard
  omega

/-- Inverting a permutation preserves `nonFixedSubCycles`. -/
@[simp]
theorem nonFixedSubCycles_inv {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) :
    nonFixedSubCycles I σ⁻¹ = nonFixedSubCycles I σ := by
  simp [nonFixedSubCycles_def]

/-- The complete-split swap potential of `σ : Equiv.Perm V` relative to a vertex subset `I`:
`Fintype.card V - TauCeti.orbitCount σ + 2 * (nonFixedSubCycles I σ).card`. -/
noncomputable def splitSwapPotential {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) : ℕ :=
  Fintype.card V - TauCeti.orbitCount σ + 2 * (nonFixedSubCycles I σ).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.splitSwapPotential`. -/
theorem splitSwapPotential_def {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) :
    splitSwapPotential I σ =
      Fintype.card V - TauCeti.orbitCount σ + 2 * (nonFixedSubCycles I σ).card := by
  rfl

/-- The complete-split swap potential of the identity permutation is `0`. -/
@[simp]
theorem splitSwapPotential_one {V : Type*} [Fintype V] [DecidableEq V] (I : Finset V) :
    splitSwapPotential I (1 : Equiv.Perm V) = 0 := by
  simp [splitSwapPotential_def, TauCeti.orbitCount_one]

/-- Inverting a permutation preserves `splitSwapPotential`. -/
@[simp]
theorem splitSwapPotential_inv {V : Type*} [Fintype V] [DecidableEq V]
    (I : Finset V) (σ : Equiv.Perm V) :
    splitSwapPotential I σ⁻¹ = splitSwapPotential I σ := by
  simp [splitSwapPotential_def]

private lemma card_nonFixedSubCycles_le_of_not_sameCycle
    {V : Type*} [Fintype V] [DecidableEq V]
    {I : Finset V} {σ : Equiv.Perm V} {u v : V}
    (huv_nc : ¬ σ.SameCycle u v) (hnot : ¬ (u ∈ I ∧ v ∈ I)) :
    (nonFixedSubCycles I (Equiv.swap u v * σ)).card ≤ (nonFixedSubCycles I σ).card ∧
      (nonFixedSubCycles I σ).card ≤ (nonFixedSubCycles I (Equiv.swap u v * σ)).card + 1 := by
  set τ := Equiv.swap u v * σ
  have horb := orbitsFinset_swap_mul_of_not_sameCycle huv_nc
  have hmerged_not : τ.permOrbit u ∉ nonFixedSubCycles I τ := by
    intro hmem
    obtain ⟨_, _, hsub⟩ := mem_nonFixedSubCycles.mp hmem
    have hu : u ∈ τ.permOrbit u := Equiv.Perm.self_mem_permOrbit τ u
    have hv : v ∈ τ.permOrbit u :=
      permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸
        Finset.mem_union_right _ (Equiv.Perm.self_mem_permOrbit σ v)
    exact hnot ⟨hsub hu, hsub hv⟩
  have hsub1 : nonFixedSubCycles I τ ⊆ nonFixedSubCycles I σ := by
    intro C hC
    obtain ⟨hOrb, hcard, hsub⟩ := mem_nonFixedSubCycles.mp hC
    rw [horb, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hOrb
    rcases hOrb with rfl | ⟨_, _, hCσ⟩
    · exact absurd hC (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸ hmerged_not)
    · exact mem_nonFixedSubCycles.mpr ⟨hCσ, hcard, hsub⟩
  refine ⟨Finset.card_le_card hsub1, ?_⟩
  have hsub_of_notMem : ∀ x y : V, x ∉ I →
      τ.orbitsFinset = insert (σ.permOrbit x ∪ σ.permOrbit y)
        ((σ.orbitsFinset.erase (σ.permOrbit x)).erase (σ.permOrbit y)) →
      nonFixedSubCycles I σ ⊆ insert (σ.permOrbit y) (nonFixedSubCycles I τ) := by
    intro x y hxI horb_xy C hC
    obtain ⟨hCσ, hcard, hsub⟩ := mem_nonFixedSubCycles.mp hC
    rw [Finset.mem_insert]
    by_cases hCy : C = σ.permOrbit y
    · exact Or.inl hCy
    · refine Or.inr (mem_nonFixedSubCycles.mpr ⟨?_, hcard, hsub⟩)
      have hCx : C ≠ σ.permOrbit x := fun hEq ↦
        hxI (hsub (hEq ▸ Equiv.Perm.self_mem_permOrbit σ x))
      rw [horb_xy, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      exact Or.inr ⟨hCy, hCx, hCσ⟩
  by_cases huI : u ∈ I
  · have hvI : v ∉ I := fun hv ↦ hnot ⟨huI, hv⟩
    have horb_vu : τ.orbitsFinset = insert (σ.permOrbit v ∪ σ.permOrbit u)
        ((σ.orbitsFinset.erase (σ.permOrbit v)).erase (σ.permOrbit u)) := by
      dsimp only [τ]
      rw [Equiv.swap_comm]
      exact orbitsFinset_swap_mul_of_not_sameCycle fun h ↦ huv_nc h.symm
    exact (Finset.card_le_card (hsub_of_notMem v u hvI horb_vu)).trans
      (Finset.card_insert_le _ _)
  · exact (Finset.card_le_card (hsub_of_notMem u v huI horb)).trans
      (Finset.card_insert_le _ _)

/-- Left multiplication by an adjacent transposition `Equiv.swap u v` in a complete split graph
increases `splitSwapPotential I` by at most `1`. -/
theorem IsCompleteSplit.splitSwapPotential_swap_mul_le_add_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {u v : V} (hadj : H'.Adj u v) (σ : Equiv.Perm V) :
    splitSwapPotential I (Equiv.swap u v * σ) ≤ splitSwapPotential I σ + 1 := by
  obtain ⟨huv_ne, hnot⟩ := hH'.adj_iff.mp hadj
  have hσ_le : TauCeti.orbitCount σ ≤ Fintype.card V :=
    σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  have hτ_le : TauCeti.orbitCount (Equiv.swap u v * σ) ≤ Fintype.card V :=
    (Equiv.swap u v * σ).orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  rw [splitSwapPotential_def, splitSwapPotential_def]
  by_cases hsc : σ.SameCycle u v
  · have horb := orbitCount_swap_mul_of_sameCycle hsc huv_ne
    have hτ_nc : ¬ (Equiv.swap u v * σ).SameCycle u v :=
      not_sameCycle_swap_mul_of_sameCycle hsc huv_ne
    have hσ_eq : Equiv.swap u v * (Equiv.swap u v * σ) = σ := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hcyc := (card_nonFixedSubCycles_le_of_not_sameCycle (I := I) hτ_nc hnot).2
    rw [hσ_eq] at hcyc
    omega
  · have horb := orbitCount_swap_mul_of_not_sameCycle hsc
    have hcyc := (card_nonFixedSubCycles_le_of_not_sameCycle (I := I) hsc hnot).1
    omega

/-- Along any edge `u ~ v` of a complete split graph, `splitSwapPotential I σ` is at most
`splitSwapPotential I (Equiv.swap u v * σ) + 1`. -/
theorem IsCompleteSplit.splitSwapPotential_le_add_one_of_adj
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {u v : V} (hadj : H'.Adj u v) (σ : Equiv.Perm V) :
    splitSwapPotential I σ ≤ splitSwapPotential I (Equiv.swap u v * σ) + 1 := by
  have h := hH'.splitSwapPotential_swap_mul_le_add_one hadj (Equiv.swap u v * σ)
  rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at h

/-- Right multiplication by an adjacent transposition `Equiv.swap u v` in a complete split graph
increases `splitSwapPotential I` by at most `1`. -/
theorem IsCompleteSplit.splitSwapPotential_mul_swap_le_add_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {u v : V} (hadj : H'.Adj u v) (σ : Equiv.Perm V) :
    splitSwapPotential I (σ * Equiv.swap u v) ≤ splitSwapPotential I σ + 1 := by
  calc
    splitSwapPotential I (σ * Equiv.swap u v)
      = splitSwapPotential I (σ * Equiv.swap u v)⁻¹ := (splitSwapPotential_inv I _).symm
    _ = splitSwapPotential I (Equiv.swap u v * σ⁻¹) := by simp [mul_inv_rev]
    _ ≤ splitSwapPotential I σ⁻¹ + 1 := hH'.splitSwapPotential_swap_mul_le_add_one hadj σ⁻¹
    _ = splitSwapPotential I σ + 1 := by simp

/-- On any complete split graph with partition `(I, K)`, every valid swap sequence `S` realizing
`σ` has length at least `splitSwapPotential I σ`. -/
theorem IsCompleteSplit.splitSwapPotential_le_length
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {σ : Equiv.Perm V} {S : List (Equiv.Perm V)} (hS : IsSwapSeq H' σ S) :
    splitSwapPotential I σ ≤ S.length := by
  induction S generalizing σ with
  | nil =>
    rw [isSwapSeq_iff] at hS
    have h1 : σ = 1 := by simpa using hS.2.symm
    simp [h1]
  | cons τ S ih =>
    rw [isSwapSeq_iff] at hS
    obtain ⟨u, v, hadj, rfl⟩ := isAdjSwap_iff.mp (hS.1 τ (by simp))
    have htail : IsSwapSeq H' (applySwapSeq S) S :=
      isSwapSeq_iff.mpr ⟨fun x hx ↦ hS.1 x (by simp [hx]), rfl⟩
    have hstep := hH'.splitSwapPotential_mul_swap_le_add_one hadj (applySwapSeq S)
    have hih := ih htail
    rw [← hS.2, applySwapSeq_cons, List.length_cons]
    omega

/-- On any complete split graph with partition `(I, K)` and nonempty clique `K`,
`splitSwapPotential I σ ≤ tokenSwapDist H' σ`. -/
theorem IsCompleteSplit.splitSwapPotential_le_tokenSwapDist
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K) (hK : K.Nonempty)
    (σ : Equiv.Perm V) :
    splitSwapPotential I σ ≤ tokenSwapDist H' σ := by
  obtain ⟨S, hS, hlen⟩ := Connected.exists_isSwapSeq_length_eq (hH'.connected hK) σ
  exact hlen ▸ hH'.splitSwapPotential_le_length hS

private lemma nonFixedSubCycles_swap_mul_of_mem_K_of_moved
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {σ : Equiv.Perm V} {u : V} (huK : u ∈ K) (hu_ne : σ u ≠ u) :
    nonFixedSubCycles I (Equiv.swap u (σ⁻¹ u) * σ) = nonFixedSubCycles I σ := by
  set v := σ⁻¹ u
  set τ := Equiv.swap u v * σ
  have huv_ne : u ≠ v := fun hEq ↦ hu_ne (by simpa [v] using (Equiv.eq_symm_apply σ).mp hEq)
  have huv_sc : σ.SameCycle u v := ⟨-1, rfl⟩
  have hτv : τ v = v := by
    have hinv : σ (σ⁻¹ u) = u := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    dsimp only [τ, v]
    rw [Equiv.Perm.mul_apply, hinv, Equiv.swap_apply_left]
  have huI : u ∉ I := fun h ↦ Finset.disjoint_left.mp hH'.disjoint h huK
  ext C
  simp only [mem_nonFixedSubCycles]
  refine ⟨?_, ?_⟩
  · rintro ⟨hCτ, hcard, hsub⟩
    rw [orbitsFinset_swap_mul_of_sameCycle huv_sc huv_ne,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_erase] at hCτ
    rcases hCτ with rfl | rfl | ⟨_, hCσ⟩
    · exact absurd (Equiv.Perm.self_mem_permOrbit τ u) (fun h ↦ huI (hsub h))
    · have hsing : τ.permOrbit v = {v} :=
        Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by simp [hτv])
      rw [hsing, Finset.card_singleton] at hcard
      omega
    · exact ⟨hCσ, hcard, hsub⟩
  · rintro ⟨hCσ, hcard, hsub⟩
    have hne_u : C ≠ σ.permOrbit u := fun hEq ↦
      huI (hsub (hEq ▸ Equiv.Perm.self_mem_permOrbit σ u))
    refine ⟨?_, hcard, hsub⟩
    rw [orbitsFinset_swap_mul_of_sameCycle huv_sc huv_ne,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
    exact Or.inr (Or.inr ⟨hne_u, hCσ⟩)

private lemma nonFixedSubCycles_of_forall_mem_K_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K)
    {σ : Equiv.Perm V} (hfixK : ∀ x ∈ K, σ x = x) {u v : V}
    (huK : u ∈ K) (hv_ne : σ v ≠ v) :
    nonFixedSubCycles I σ =
      insert (σ.permOrbit v) (nonFixedSubCycles I (Equiv.swap u v * σ)) ∧
      σ.permOrbit v ∉ nonFixedSubCycles I (Equiv.swap u v * σ) := by
  set τ := Equiv.swap u v * σ
  have hvI : v ∈ I := hH'.mem_I_of_not_mem_K fun hvK ↦ hv_ne (hfixK v hvK)
  have huI : u ∉ I := fun h ↦ Finset.disjoint_left.mp hH'.disjoint h huK
  have huv_nc : ¬ σ.SameCycle u v := fun hsc ↦
    hv_ne (hsc.eq_of_left (hfixK u huK) ▸ hfixK u huK)
  have hσv_mem : σ.permOrbit v ∈ nonFixedSubCycles I σ := by
    refine mem_nonFixedSubCycles.mpr ⟨Equiv.Perm.permOrbit_mem_orbitsFinset σ v, ?_, ?_⟩
    · have h1 : v ∈ σ.permOrbit v := Equiv.Perm.self_mem_permOrbit σ v
      have h2 : σ v ∈ σ.permOrbit v :=
        (Equiv.Perm.apply_mem_permOrbit_iff σ v v).mpr h1
      have hsub : ({v, σ v} : Finset V) ⊆ σ.permOrbit v := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h1
        · rw [Finset.mem_singleton] at hz
          exact hz ▸ h2
      have hcard2 : ({v, σ v} : Finset V).card = 2 :=
        Finset.card_pair hv_ne.symm
      exact hcard2 ▸ Finset.card_le_card hsub
    · intro z hz
      have hsc : σ.SameCycle v z := Equiv.Perm.mem_permOrbit.mp hz
      exact hH'.mem_I_of_not_mem_K fun hzK ↦
        hv_ne (hsc.symm.eq_of_left (hfixK z hzK) ▸ hfixK z hzK)
  have hσv_notMem : σ.permOrbit v ∉ nonFixedSubCycles I τ := by
    intro hmem
    obtain ⟨hOrb, _, hsub⟩ := mem_nonFixedSubCycles.mp hmem
    obtain ⟨x, hx_eq⟩ := Equiv.Perm.mem_orbitsFinset.mp hOrb
    have hvτ : v ∈ τ.permOrbit x := hx_eq ▸ Equiv.Perm.self_mem_permOrbit σ v
    have hv_mem_τu : v ∈ τ.permOrbit u := by
      rw [permOrbit_swap_mul_left_of_not_sameCycle huv_nc]
      exact Finset.mem_union_right _ (Equiv.Perm.self_mem_permOrbit σ v)
    have hτ_eq : τ.permOrbit x = τ.permOrbit u :=
      Equiv.Perm.permOrbit_eq_permOrbit_iff.mpr
        ((Equiv.Perm.mem_permOrbit.mp hvτ).trans (Equiv.Perm.mem_permOrbit.mp hv_mem_τu).symm)
    have huτ : u ∈ σ.permOrbit v := by
      rw [← hx_eq, hτ_eq]
      exact Equiv.Perm.self_mem_permOrbit τ u
    exact huI (hsub huτ)
  refine ⟨?_, hσv_notMem⟩
  ext C
  rw [Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · intro hC
    by_cases hCv : C = σ.permOrbit v
    · exact Or.inl hCv
    · refine Or.inr (mem_nonFixedSubCycles.mpr ?_)
      obtain ⟨hOrb, hcard, hsub⟩ := mem_nonFixedSubCycles.mp hC
      have hCu : C ≠ σ.permOrbit u := fun hEq ↦
        huI (hsub (hEq ▸ Equiv.Perm.self_mem_permOrbit σ u))
      refine ⟨?_, hcard, hsub⟩
      rw [orbitsFinset_swap_mul_of_not_sameCycle huv_nc,
        Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      exact Or.inr ⟨hCv, hCu, hOrb⟩
  · rintro (rfl | hC)
    · exact hσv_mem
    · obtain ⟨hOrb, hcard, hsub⟩ := mem_nonFixedSubCycles.mp hC
      rw [orbitsFinset_swap_mul_of_not_sameCycle huv_nc,
        Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hOrb
      rcases hOrb with rfl | ⟨_, _, hCσ⟩
      · exact absurd (Equiv.Perm.self_mem_permOrbit τ u)
          (permOrbit_swap_mul_left_of_not_sameCycle huv_nc ▸ fun h ↦ huI (hsub h))
      · exact mem_nonFixedSubCycles.mpr ⟨hCσ, hcard, hsub⟩

/-- On any complete split graph with partition `(I, K)` and nonempty clique `K`, every non-identity
permutation `σ ≠ 1` admits an adjacent swap `u ~ v` strictly decreasing `splitSwapPotential I` by
`1`. -/
theorem IsCompleteSplit.exists_adj_splitSwapPotential_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K) (hK : K.Nonempty)
    {σ : Equiv.Perm V} (hσ : σ ≠ 1) :
    ∃ u v : V, H'.Adj u v ∧
      splitSwapPotential I (Equiv.swap u v * σ) + 1 = splitSwapPotential I σ := by
  have hσ_le : TauCeti.orbitCount σ ≤ Fintype.card V :=
    σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
  by_cases hK_move : ∃ u ∈ K, σ u ≠ u
  · obtain ⟨u, huK, hu_ne⟩ := hK_move
    set v := σ⁻¹ u
    have huv_ne : u ≠ v := fun hEq ↦ hu_ne (by simpa [v] using (Equiv.eq_symm_apply σ).mp hEq)
    have huI : u ∉ I := fun h ↦ Finset.disjoint_left.mp hH'.disjoint h huK
    have hadj : H'.Adj u v := hH'.adj_iff.mpr ⟨huv_ne, fun ⟨h, _⟩ ↦ huI h⟩
    have huv_sc : σ.SameCycle u v := ⟨-1, rfl⟩
    have horb := orbitCount_swap_mul_of_sameCycle huv_sc huv_ne
    have hτ_le : TauCeti.orbitCount (Equiv.swap u v * σ) ≤ Fintype.card V :=
      (Equiv.swap u v * σ).orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
    have hcyc := nonFixedSubCycles_swap_mul_of_mem_K_of_moved hH' huK hu_ne
    refine ⟨u, v, hadj, ?_⟩
    rw [splitSwapPotential_def, splitSwapPotential_def, hcyc]
    omega
  · push Not at hK_move
    have hmove : ∃ v : V, σ v ≠ v := by
      by_contra hAll
      push Not at hAll
      exact hσ (Equiv.ext hAll)
    obtain ⟨v, hv_ne⟩ := hmove
    obtain ⟨u, huK⟩ := hK
    have hvI : v ∈ I := hH'.mem_I_of_not_mem_K fun hvK ↦ hv_ne (hK_move v hvK)
    have hadj : H'.Adj u v := (hH'.adj_of_mem hvI huK).symm
    have huv_nc : ¬ σ.SameCycle u v := fun hsc ↦
      hv_ne (hsc.eq_of_left (hK_move u huK) ▸ hK_move u huK)
    have horb := orbitCount_swap_mul_of_not_sameCycle huv_nc
    obtain ⟨hins, hnotMem⟩ := nonFixedSubCycles_of_forall_mem_K_eq hH' hK_move huK hv_ne
    have hcard_cyc : (nonFixedSubCycles I σ).card =
        (nonFixedSubCycles I (Equiv.swap u v * σ)).card + 1 := by
      rw [hins, Finset.card_insert_of_notMem hnotMem]
    refine ⟨u, v, hadj, ?_⟩
    rw [splitSwapPotential_def, splitSwapPotential_def, hcard_cyc]
    omega

/-- **Yasui et al. (2015) Exact Token Swapping Formula on Complete Split Graphs**:
For any complete split graph `H'` with partition `(I, K)` and nonempty clique `K`, the token
swapping distance of `σ` equals `splitSwapPotential I σ`. -/
theorem IsCompleteSplit.tokenSwapDist_eq_splitSwapPotential
    {V : Type*} [Fintype V] [DecidableEq V]
    {H' : SimpleGraph V} {I K : Finset V} (hH' : IsCompleteSplit H' I K) (hK : K.Nonempty)
    (σ : Equiv.Perm V) :
    tokenSwapDist H' σ = splitSwapPotential I σ := by
  refine le_antisymm ?_ (hH'.splitSwapPotential_le_tokenSwapDist hK σ)
  suffices h : ∀ k : ℕ, ∀ π : Equiv.Perm V,
      splitSwapPotential I π = k → tokenSwapDist H' π ≤ k from
    h (splitSwapPotential I σ) σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro π hk
    by_cases hπ : π = 1
    · simp [hπ]
    · obtain ⟨u, v, hadj, hstep⟩ := hH'.exists_adj_splitSwapPotential_eq hK hπ
      set τ := Equiv.swap u v * π
      have hlt : splitSwapPotential I τ < k := by omega
      have hτ_le : tokenSwapDist H' τ ≤ splitSwapPotential I τ := ih _ hlt τ rfl
      obtain ⟨S, hS, hlen⟩ := Connected.exists_isSwapSeq_length_eq (hH'.connected hK) τ
      have hS' : IsSwapSeq H' π (S ++ [Equiv.swap u v]) := by
        have happ := hS.append_singleton (isAdjSwap_swap hadj)
        rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at happ
      have hle' : tokenSwapDist H' π ≤ S.length + 1 := by
        simpa using tokenSwapDist_le_length hS'
      omega

end SplitSwapPotential

section GeneralLowerBoundAndTop

/-- **General Independent-Set Sequence Lower Bound**: for any finite graph `H`, independent set
`I : Finset V`, and valid swap sequence `S` realizing `σ` on `H`, `splitSwapPotential I σ ≤
S.length`. -/
theorem splitSwapPotential_le_length_of_isIndepSet
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {I : Finset V} (hI : H.IsIndepSet (I : Set V))
    {σ : Equiv.Perm V} {S : List (Equiv.Perm V)} (hS : IsSwapSeq H σ S) :
    splitSwapPotential I σ ≤ S.length :=
  (IsIndepSet.isCompleteSplit_completeSplitCompletion hI).splitSwapPotential_le_length
    (hS.mono (le_completeSplitCompletion H I))

/-- **General Independent-Set Lower Bound on Reachable Permutations**: if `I` is an independent
set of `H` and `σ` is realized by at least one valid swap sequence in `H`, then
`splitSwapPotential I σ ≤ tokenSwapDist H σ`. -/
theorem splitSwapPotential_le_tokenSwapDist_of_exists
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {I : Finset V} (hI : H.IsIndepSet (I : Set V))
    {σ : Equiv.Perm V} (hReach : ∃ S, IsSwapSeq H σ S) :
    splitSwapPotential I σ ≤ tokenSwapDist H σ := by
  obtain ⟨S₀, hS₀⟩ := hReach
  obtain ⟨S, hS, hlen⟩ := Nat.sInf_mem (⟨S₀.length, S₀, hS₀, rfl⟩ :
    {n : ℕ | ∃ S, IsSwapSeq H σ S ∧ S.length = n}.Nonempty)
  rw [tokenSwapDist_def, ← hlen]
  exact splitSwapPotential_le_length_of_isIndepSet hI hS

/-- **General Independent-Set Lower Bound for Connected Graphs**: on any finite connected simple
graph `H` with independent set `I : Finset V`, `splitSwapPotential I σ ≤ tokenSwapDist H σ` for
every permutation `σ : Equiv.Perm V`. -/
theorem Connected.splitSwapPotential_le_tokenSwapDist
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : H.IsIndepSet (I : Set V))
    (σ : Equiv.Perm V) :
    splitSwapPotential I σ ≤ tokenSwapDist H σ :=
  splitSwapPotential_le_tokenSwapDist_of_exists hI (Connected.exists_isSwapSeq hH σ)

/-- **Cayley Formula on Complete Graphs**: on the complete graph `⊤ : SimpleGraph V`, the token
swapping distance of `σ` equals `Fintype.card V - TauCeti.orbitCount σ`. -/
theorem tokenSwapDist_top_eq {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    tokenSwapDist (⊤ : SimpleGraph V) σ = Fintype.card V - TauCeti.orbitCount σ := by
  by_cases hV : Nonempty V
  · have hcs : IsCompleteSplit (⊤ : SimpleGraph V) ∅ Finset.univ := by
      rw [isCompleteSplit_iff]
      refine ⟨Finset.disjoint_empty_left _, Finset.empty_union _, ?_, ?_, ?_⟩
      · simp
      · intro u _ v _ hne
        exact hne
      · intro u hu
        exact absurd hu (Finset.notMem_empty u)
    have hpot : splitSwapPotential (∅ : Finset V) σ =
        Fintype.card V - TauCeti.orbitCount σ := by
      have hcyc : nonFixedSubCycles (∅ : Finset V) σ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro C hC
        obtain ⟨_, hcard, hsub⟩ := mem_nonFixedSubCycles.mp hC
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        exact Finset.notMem_empty x (hsub hx)
      rw [splitSwapPotential_def, hcyc, Finset.card_empty, mul_zero, add_zero]
    rw [hcs.tokenSwapDist_eq_splitSwapPotential Finset.univ_nonempty σ, hpot]
  · have hσ : σ = 1 := Equiv.ext fun x ↦ absurd ⟨x⟩ hV
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ absurd ⟨x⟩ hV⟩
    simp [hσ, hcard0, TauCeti.orbitCount_one]

end GeneralLowerBoundAndTop

section ConcreteWitnesses

/-- Concrete witness on the $5$-vertex complete split graph with independent set `I = {0, 1}`
and clique `K = {2, 3, 4}`: swapping `0` and `1` has Cayley value `5 - 4 = 1`, whereas
`splitSwapPotential I (Equiv.swap 0 1) = 3 = tokenSwapDist`. -/
private theorem completeSplit_five_witness :
    let I : Finset (Fin 5) := {0, 1}
    let K : Finset (Fin 5) := {2, 3, 4}
    let G : SimpleGraph (Fin 5) := completeSplitCompletion (⊥ : SimpleGraph (Fin 5)) I
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    IsCompleteSplit G I K ∧
      Fintype.card (Fin 5) - TauCeti.orbitCount σ < splitSwapPotential I σ ∧
      splitSwapPotential I σ = 3 ∧
      tokenSwapDist G σ = 3 := by
  intro I K G σ
  have hI : (⊥ : SimpleGraph (Fin 5)).IsIndepSet (I : Set (Fin 5)) := by
    intro u _ v _ _ hadj
    exact hadj
  have hcs0 : IsCompleteSplit G I Iᶜ := IsIndepSet.isCompleteSplit_completeSplitCompletion hI
  have hKeq : (Iᶜ : Finset (Fin 5)) = K := by decide
  have hcs : IsCompleteSplit G I K := hKeq ▸ hcs0
  have hK_ne : K.Nonempty := ⟨2, by decide⟩
  have hdist_eq : tokenSwapDist G σ = splitSwapPotential I σ :=
    hcs.tokenSwapDist_eq_splitSwapPotential hK_ne σ
  have hle : 3 ≤ tokenSwapDist G σ := by
    rw [tokenSwapDist_def]
    refine le_csInf ⟨[Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 2].length,
      [Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 2], ?_, rfl⟩ ?_
    · refine isSwapSeq_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · exact isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
        · rcases List.mem_cons.mp hτ with rfl | hτ
          · exact isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
          · rw [List.mem_singleton] at hτ
            exact hτ ▸ isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
      · ext x
        simp only [applySwapSeq_cons, applySwapSeq_nil, one_mul]
        fin_cases x <;> decide
    · rintro n ⟨T, hT, rfl⟩
      have hpow : (-1 : ℤ) ^ T.length = -1 := by
        rw [hT.neg_one_pow_length, Equiv.Perm.sign_swap (by decide)]
        rfl
      have hne0 : T.length ≠ 0 := fun h0 ↦ by simp [h0] at hpow
      have hne2 : T.length ≠ 2 := fun h2 ↦ by simp [h2] at hpow
      have hne1 : T.length ≠ 1 := by
        intro h1
        obtain ⟨τ, rfl⟩ := List.length_eq_one_iff.mp h1
        rw [isSwapSeq_iff] at hT
        obtain ⟨u, v, hadj, hτeq⟩ := isAdjSwap_iff.mp (hT.1 τ (by simp))
        have hEq : Equiv.swap u v = Equiv.swap (0 : Fin 5) 1 :=
          hτeq.symm.trans (by simpa using hT.2)
        have hu : Equiv.swap u v 0 = (1 : Fin 5) := by rw [hEq]; decide
        have hv : Equiv.swap u v 1 = (0 : Fin 5) := by rw [hEq]; decide
        have h0in : u = 0 ∨ v = 0 := by
          by_contra hnot
          push Not at hnot
          rw [Equiv.swap_apply_of_ne_of_ne hnot.1.symm hnot.2.symm] at hu
          exact absurd hu (by decide)
        have h1in : u = 1 ∨ v = 1 := by
          by_contra hnot
          push Not at hnot
          rw [Equiv.swap_apply_of_ne_of_ne hnot.1.symm hnot.2.symm] at hv
          exact absurd hv (by decide)
        have hadj01 : G.Adj 0 1 := by
          rcases h0in with rfl | rfl <;> rcases h1in with h1 | h1
          · exact absurd h1 (by decide)
          · subst h1; exact hadj
          · subst h1; exact hadj.symm
          · exact absurd h1 (by decide)
        exact absurd hadj01 (fun h ↦ hcs.isIndepSet (by decide) (by decide) (by decide) h)
      omega
  have hge : tokenSwapDist G σ ≤ 3 := by
    refine tokenSwapDist_le_length
      (S := [Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 2])
      (isSwapSeq_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩)
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · exact isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · exact isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
        · rw [List.mem_singleton] at hτ
          exact hτ ▸ isAdjSwap_swap (hcs.adj_of_mem (by decide) (by decide))
    · ext x
      simp only [applySwapSeq_cons, applySwapSeq_nil, one_mul]
      fin_cases x <;> decide
  have hpot3 : splitSwapPotential I σ = 3 := by omega
  have horb_ge : 4 ≤ TauCeti.orbitCount σ := by
    rw [← Equiv.Perm.card_orbitsFinset]
    have h2 : σ.permOrbit 2 = {2} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by decide)
    have h3 : σ.permOrbit 3 = {3} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by decide)
    have h4 : σ.permOrbit 4 = {4} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by decide)
    have hsub : ({σ.permOrbit 0, {2}, {3}, {4}} :
        Finset (Finset (Fin 5))) ⊆ σ.orbitsFinset := by
      intro O hO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with rfl | rfl | rfl | rfl
      · exact Equiv.Perm.permOrbit_mem_orbitsFinset σ 0
      · exact h2 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ 2
      · exact h3 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ 3
      · exact h4 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ 4
    have h0mem : (0 : Fin 5) ∈ σ.permOrbit 0 := Equiv.Perm.self_mem_permOrbit σ 0
    have hcard4 : ({σ.permOrbit 0, {2}, {3}, {4}} :
        Finset (Finset (Fin 5))).card = 4 := by
      refine Finset.card_eq_four.mpr ⟨_, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · intro hEq; rw [hEq] at h0mem; exact absurd h0mem (by decide)
      · intro hEq; rw [hEq] at h0mem; exact absurd h0mem (by decide)
      · intro hEq; rw [hEq] at h0mem; exact absurd h0mem (by decide)
      · decide
      · decide
      · decide
    exact hcard4 ▸ Finset.card_le_card hsub
  have hcard5 : Fintype.card (Fin 5) = 5 := by decide
  refine ⟨hcs, ?_, hpot3, hdist_eq.trans hpot3⟩
  omega

private lemma k23_tokenSwapDist_le :
    tokenSwapDist (completeBipartiteGraph (Fin 2) (Fin 3))
      (Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))) ≤ 3 := by
  let S : List (Equiv.Perm (Fin 2 ⊕ Fin 3)) :=
    [Equiv.swap (Sum.inl 0) (Sum.inr 0),
     Equiv.swap (Sum.inl 1) (Sum.inr 0),
     Equiv.swap (Sum.inl 0) (Sum.inr 0)]
  refine (tokenSwapDist_le_length (S := S) (isSwapSeq_iff.mpr ⟨fun τ hτ ↦ ?_, ?_⟩))
  · rcases List.mem_cons.mp hτ with rfl | hτ
    · exact isAdjSwap_swap (by simp)
    · rcases List.mem_cons.mp hτ with rfl | hτ
      · exact isAdjSwap_swap (by simp)
      · rw [List.mem_singleton] at hτ
        exact hτ ▸ isAdjSwap_swap (by simp)
  · ext x
    dsimp only [S]
    rw [applySwapSeq_cons, applySwapSeq_cons, applySwapSeq_cons, applySwapSeq_nil, one_mul]
    rcases x with x | x <;> fin_cases x <;>
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte] <;> decide

private lemma k23_orbitCount_eq :
    let σ : Equiv.Perm (Fin 2 ⊕ Fin 3) := Equiv.swap (Sum.inl 0) (Sum.inl 1)
    TauCeti.orbitCount σ = 4 ∧ 2 ≤ (σ.permOrbit (Sum.inl 0)).card := by
  intro σ
  have h01_ne : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1 := by
    simp only [ne_eq, Sum.inl.injEq, Fin.reduceEq, not_false_eq_true]
  have hsub01 : ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 3)) ⊆
      σ.permOrbit (Sum.inl 0) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Equiv.Perm.self_mem_permOrbit σ _
    · rw [Finset.mem_singleton] at hz
      rw [hz]
      exact Equiv.Perm.mem_permOrbit.mpr ⟨1, by dsimp only [σ]; simp⟩
  have h0card : 2 ≤ (σ.permOrbit (Sum.inl 0)).card :=
    (Finset.card_pair h01_ne).symm ▸ Finset.card_le_card hsub01
  have horb_le : TauCeti.orbitCount σ ≤ 4 := by
    rw [← Equiv.Perm.card_orbitsFinset]
    have hdisj : (σ.orbitsFinset : Set (Finset (Fin 2 ⊕ Fin 3))).PairwiseDisjoint id :=
      Equiv.Perm.pairwiseDisjoint_orbitsFinset σ
    have hsum : ∑ O ∈ σ.orbitsFinset, O.card = 5 := by
      have hb := Equiv.Perm.biUnion_orbitsFinset σ
      have hcard := congrArg Finset.card hb
      rw [Finset.card_biUnion (s := σ.orbitsFinset) (t := id)
        (fun _ h1 _ h2 hne ↦ hdisj h1 h2 hne)] at hcard
      simpa only [id_eq, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] using hcard
    have h0mem : σ.permOrbit (Sum.inl 0) ∈ σ.orbitsFinset :=
      Equiv.Perm.permOrbit_mem_orbitsFinset σ _
    have hrest : (σ.orbitsFinset.erase (σ.permOrbit (Sum.inl 0))).card ≤
        ∑ O ∈ σ.orbitsFinset.erase (σ.permOrbit (Sum.inl 0)), O.card := by
      have hns := Finset.card_nsmul_le_sum (σ.orbitsFinset.erase (σ.permOrbit (Sum.inl 0)))
        Finset.card 1 fun O hO ↦ ?_
      · simpa only [smul_eq_mul, mul_one] using hns
      · obtain ⟨y, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp (Finset.mem_of_mem_erase hO)
        exact Equiv.Perm.card_permOrbit_pos σ y
    have hsplit : (σ.permOrbit (Sum.inl 0)).card +
        ∑ O ∈ σ.orbitsFinset.erase (σ.permOrbit (Sum.inl 0)), O.card = 5 := by
      rw [Finset.add_sum_erase _ _ h0mem, hsum]
    have hcard_erase : σ.orbitsFinset.card =
        (σ.orbitsFinset.erase (σ.permOrbit (Sum.inl 0))).card + 1 :=
      (Finset.card_erase_add_one h0mem).symm
    omega
  have horb_ge : 4 ≤ TauCeti.orbitCount σ := by
    rw [← Equiv.Perm.card_orbitsFinset]
    have hr0 : σ.permOrbit (Sum.inr 0) = {Sum.inr 0} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by dsimp only [σ]; simp)
    have hr1 : σ.permOrbit (Sum.inr 1) = {Sum.inr 1} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by dsimp only [σ]; simp)
    have hr2 : σ.permOrbit (Sum.inr 2) = {Sum.inr 2} :=
      Equiv.Perm.permOrbit_eq_singleton_of_notMem_support (by dsimp only [σ]; simp)
    have hsub : ({σ.permOrbit (Sum.inl 0), {Sum.inr 0}, {Sum.inr 1}, {Sum.inr 2}} :
        Finset (Finset (Fin 2 ⊕ Fin 3))) ⊆ σ.orbitsFinset := by
      intro O hO
      simp only [Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with rfl | rfl | rfl | rfl
      · exact Equiv.Perm.permOrbit_mem_orbitsFinset σ _
      · exact hr0 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ _
      · exact hr1 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ _
      · exact hr2 ▸ Equiv.Perm.permOrbit_mem_orbitsFinset σ _
    have h0mem : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 3) ∈ σ.permOrbit (Sum.inl 0) :=
      Equiv.Perm.self_mem_permOrbit σ _
    have hnot0 : σ.permOrbit (Sum.inl 0) ∉
        ({{Sum.inr 0}, {Sum.inr 1}, {Sum.inr 2}} : Finset (Finset (Fin 2 ⊕ Fin 3))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (hEq | hEq | hEq) <;> rw [hEq] at h0mem <;> simp at h0mem
    have hnot1 : ({Sum.inr (0 : Fin 3)} : Finset (Fin 2 ⊕ Fin 3)) ∉
        ({{Sum.inr 1}, {Sum.inr 2}} : Finset (Finset (Fin 2 ⊕ Fin 3))) := by
      simp
    have hnot2 : ({Sum.inr (1 : Fin 3)} : Finset (Fin 2 ⊕ Fin 3)) ∉
        ({{Sum.inr 2}} : Finset (Finset (Fin 2 ⊕ Fin 3))) := by
      simp
    have hcard4 : ({σ.permOrbit (Sum.inl 0), {Sum.inr 0}, {Sum.inr 1}, {Sum.inr 2}} :
        Finset (Finset (Fin 2 ⊕ Fin 3))).card = 4 := by
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2, Finset.card_singleton]
    exact hcard4 ▸ Finset.card_le_card hsub
  exact ⟨le_antisymm horb_le horb_ge, h0card⟩

/-- Concrete witness on the complete bipartite graph $K_{2, 3}$ (`completeBipartiteGraph (Fin 2)
(Fin 3)`): taking `I` to be the $2$-element independent part and `σ` to swap its two vertices,
`splitSwapPotential I σ = 3` strictly improves on `Fintype.card _ - TauCeti.orbitCount σ = 1`
and lower-bounds `tokenSwapDist (completeBipartiteGraph (Fin 2) (Fin 3)) σ`. -/
private theorem completeBipartite_two_three_witness :
    let I : Finset (Fin 2 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1}
    let σ : Equiv.Perm (Fin 2 ⊕ Fin 3) := Equiv.swap (Sum.inl 0) (Sum.inl 1)
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndepSet (I : Set (Fin 2 ⊕ Fin 3)) ∧
      Fintype.card (Fin 2 ⊕ Fin 3) - TauCeti.orbitCount σ < splitSwapPotential I σ ∧
      splitSwapPotential I σ = 3 ∧
      3 ≤ tokenSwapDist (completeBipartiteGraph (Fin 2) (Fin 3)) σ := by
  intro I σ
  have hI : (completeBipartiteGraph (Fin 2) (Fin 3)).IsIndepSet (I : Set (Fin 2 ⊕ Fin 3)) := by
    intro u hu v hv _ hadj
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at hadj
  have hconn : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with u | u <;> rcases v with v | v
    · exact (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl u) (Sum.inr 0)
          by simp).reachable.trans
        (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr 0) (Sum.inl v)
          by simp).reachable
    · exact (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl u) (Sum.inr v)
        by simp).reachable
    · exact (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr u) (Sum.inl v)
        by simp).reachable
    · exact (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr u) (Sum.inl 0)
          by simp).reachable.trans
        (show (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr v)
          by simp).reachable
  have hle_pot : splitSwapPotential I σ ≤
      tokenSwapDist (completeBipartiteGraph (Fin 2) (Fin 3)) σ :=
    Connected.splitSwapPotential_le_tokenSwapDist hconn hI σ
  obtain ⟨horb4, h0card⟩ := k23_orbitCount_eq
  have hcyc_ge : 1 ≤ (nonFixedSubCycles I σ).card := by
    refine Finset.card_pos.mpr ⟨σ.permOrbit (Sum.inl 0), mem_nonFixedSubCycles.mpr
      ⟨Equiv.Perm.permOrbit_mem_orbitsFinset σ _, h0card, ?_⟩⟩
    have hmem_all : ∀ k : ℤ, (σ ^ k) (Sum.inl (0 : Fin 2)) ∈ I := by
      intro k
      induction k using Int.induction_on with
      | zero => simp [I]
      | succ m ih =>
        rw [add_comm (m : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at ih ⊢
        rcases ih with h0 | h1
        · rw [h0]; right; dsimp only [σ]; rw [Equiv.swap_apply_left]
        · rw [h1]; left; dsimp only [σ]; rw [Equiv.swap_apply_right]
      | pred m ih =>
        rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        have hinv : σ⁻¹ = σ := Equiv.swap_inv _ _
        rw [hinv]
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at ih ⊢
        rcases ih with h0 | h1
        · rw [h0]; right; dsimp only [σ]; rw [Equiv.swap_apply_left]
        · rw [h1]; left; dsimp only [σ]; rw [Equiv.swap_apply_right]
    intro z hz
    obtain ⟨k, hk⟩ := Equiv.Perm.mem_permOrbit.mp hz
    exact hk ▸ hmem_all k
  have hcard5 : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
  have hpot_ge : 3 ≤ splitSwapPotential I σ := by
    rw [splitSwapPotential_def, hcard5, horb4]
    omega
  have hpot_le : splitSwapPotential I σ ≤ 3 := hle_pot.trans k23_tokenSwapDist_le
  have hpot3 : splitSwapPotential I σ = 3 := le_antisymm hpot_le hpot_ge
  have hlt : Fintype.card (Fin 2 ⊕ Fin 3) - TauCeti.orbitCount σ < splitSwapPotential I σ := by
    rw [hcard5, horb4, hpot3]
    omega
  rw [hpot3] at hle_pot
  exact ⟨hI, hlt, hpot3, hle_pot⟩

end ConcreteWitnesses

end PaperLib.SimpleGraph
