module

public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Basic

/-!
# Lovász's Degree-Bounded Graph Vertex Decomposition Theorem

This module proves Lovász's (1966) degree-bounded vertex partition theorem: for any finite simple
graph `G` and any tuple of degree bounds `d : Fin k → ℕ` (`1 ≤ k`) satisfying
`G.maxDegree - k + 1 ≤ ∑ i, d i` (equivalently `G.maxDegree < ∑ i, (d i + 1)`), the vertex set
`V` decomposes into `k` color classes `V_i` such that `Δ(G[V_i]) ≤ d i` for every `i`, together
with a heterogeneous list-coloring generalization, antitone specialization, and concrete witnesses.

## Main declarations

- `SimpleGraph.exists_listColoring_degree_induce_le`: list-coloring degree-bounded partition when
  `∀ v, G.degree v < ∑ i ∈ L v, (d i + 1)`.
- `SimpleGraph.exists_coloring_maxDegree_induce_le`: constant-palette partition when
  `G.maxDegree < ∑ i, (d i + 1)`.
- `SimpleGraph.exists_coloring_maxDegree_induce_le_of_sub_add_le`,
  `SimpleGraph.exists_coloring_maxDegree_induce_le_of_int_sub_add_le`: Lovász's theorem in `ℕ`
  and `ℤ` subtraction forms.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section LovaszDecomposition

variable {V ι : Type*}

private lemma monoNeighborFinset_induce_eq [Fintype V] [DecidableEq ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → ι) (u : V) :
    ((G.induce {v : V | c v = c u}).degree ⟨u, rfl⟩ : ℤ) =
      (#((G.neighborFinset u).filter fun w ↦ c w = c u) : ℤ) := by
  classical
  have hcard : (G.induce {v : V | c v = c u}).degree ⟨u, rfl⟩ =
      #((G.neighborFinset u).filter fun w ↦ c w = c u) := by
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset, induce_adj] at hw
      exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G u w.1).mpr hw, w.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro w hw
      obtain ⟨hadj, hcw⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨w, hcw⟩, (mem_neighborFinset (G.induce {v : V | c v = c u}) ⟨u, rfl⟩ ⟨w, hcw⟩).mpr
        ((mem_neighborFinset G u w).mp hadj), rfl⟩
  exact congrArg Nat.cast hcard

private lemma orderedMonoSum_split_int [Fintype V] [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ι) (v : V) :
    (∑ u : V, (#((G.neighborFinset u).filter fun w ↦ f w = f u) : ℤ)) =
      (∑ u ∈ Finset.univ.erase v,
        (#(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u) : ℤ)) +
        2 * (#((G.neighborFinset v).filter fun w ↦ f w = f v) : ℤ) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hsplit : ∀ u ∈ Finset.univ.erase v,
      (#((G.neighborFinset u).filter fun w ↦ f w = f u) : ℤ) =
        (#(((G.neighborFinset u).erase v).filter fun w ↦ f w = f u) : ℤ) +
          if v ∈ G.neighborFinset u ∧ f v = f u then 1 else 0 := fun u _ ↦ by
    rw [Finset.filter_erase]
    split_ifs with hv'
    · have h1 := (Finset.card_erase_add_one
        (Finset.mem_filter.mpr hv' : v ∈ (G.neighborFinset u).filter fun w ↦ f w = f u)).symm
      exact_mod_cast h1
    · rw [Finset.erase_eq_of_notMem (by simpa [mem_neighborFinset] using hv'), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hfilt : (Finset.univ.erase v).filter (fun u ↦ v ∈ G.neighborFinset u ∧ f v = f u) =
      (G.neighborFinset v).filter fun u ↦ f u = f v := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_neighborFinset]
    exact ⟨fun ⟨_, hadj, hfeq⟩ ↦ ⟨hadj.symm, hfeq.symm⟩,
      fun ⟨hadj, hfeq⟩ ↦ ⟨hadj.ne.symm, hadj.symm, hfeq.symm⟩⟩
  have hsum_ite : (∑ x ∈ Finset.univ.erase v,
      (if v ∈ G.neighborFinset x ∧ f v = f x then (1 : ℤ) else 0)) =
      (#((G.neighborFinset v).filter fun u ↦ f u = f v) : ℤ) := by
    rw [← hfilt, Finset.card_filter]
    push_cast
    rfl
  rw [hsum_ite]
  omega

/-- **Lovász's heterogeneous list-coloring decomposition theorem**: if `G` is a finite simple
graph, `L : V → Finset ι` assigns a palette to each vertex, and `d : ι → ℕ` assigns a degree cap
to each color such that `G.degree v < ∑ i ∈ L v, (d i + 1)` for every `v : V`, then there exists
an `L`-coloring `c : V → ι` whose induced subgraphs satisfy
`(G.induce {v | c v = i}).maxDegree ≤ d i` for every `i : ι`. -/
theorem exists_listColoring_degree_induce_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq ι] (L : V → Finset ι) (d : ι → ℕ)
    (hdeg : ∀ v : V, G.degree v < ∑ i ∈ L v, (d i + 1)) :
    ∃ c : V → ι, (∀ v : V, c v ∈ L v) ∧
      ∀ i : ι, (G.induce {v : V | c v = i}).maxDegree ≤ d i := by
  classical
  have hne : ∀ v : V, Nonempty {i : ι // i ∈ L v} := fun v ↦ by
    have hpos : 0 < ∑ i ∈ L v, (d i + 1) := lt_of_le_of_lt (Nat.zero_le _) (hdeg v)
    have hLne : (L v).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hpos
      omega
    obtain ⟨i, hi⟩ := hLne
    exact ⟨⟨i, hi⟩⟩
  let Sel := ∀ v : V, {i : ι // i ∈ L v}
  have hSel : Nonempty Sel := ⟨fun v ↦ Classical.choice (hne v)⟩
  let Φ : Sel → ℤ := fun s ↦
    ∑ u : V, ((#((G.neighborFinset u).filter fun w ↦ (s w).1 = (s u).1) : ℤ) -
      2 * (d (s u).1 : ℤ))
  obtain ⟨s₀, _, hs₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset Sel) Φ ⟨Classical.choice hSel, Finset.mem_univ _⟩
  let c : V → ι := fun v ↦ (s₀ v).1
  refine ⟨c, fun v ↦ (s₀ v).2, fun i ↦ ?_⟩
  refine (G.induce {v : V | c v = i}).maxDegree_le_of_forall_degree_le (d i) fun ⟨v, hv⟩ ↦ ?_
  change c v = i at hv
  have hdeg_eq : ((G.induce {x : V | c x = i}).degree ⟨v, hv⟩ : ℤ) =
      (#((G.neighborFinset v).filter fun w ↦ c w = c v) : ℤ) := by
    subst hv
    exact monoNeighborFinset_induce_eq G c v
  suffices hle_int : (#((G.neighborFinset v).filter fun w ↦ c w = c v) : ℤ) ≤ (d (c v) : ℤ) by
    have hnat : (G.induce {x : V | c x = i}).degree ⟨v, hv⟩ ≤ d (c v) := by omega
    rwa [hv] at hnat
  by_contra! hlt
  have hle_b : ∀ b ∈ L v, (d b + 1 : ℤ) ≤ (#((G.neighborFinset v).filter fun w ↦ c w = b) : ℤ) :=
    fun b hb ↦ by
      let s' : Sel := Function.update s₀ v ⟨b, hb⟩
      have hmin : Φ s₀ ≤ Φ s' := hs₀ s' (Finset.mem_univ s')
      have hR : (∑ u ∈ Finset.univ.erase v,
            (#(((G.neighborFinset u).erase v).filter fun w ↦ (s' w).1 = (s' u).1) : ℤ)) =
          ∑ u ∈ Finset.univ.erase v,
            (#(((G.neighborFinset u).erase v).filter fun w ↦ c w = c u) : ℤ) :=
        Finset.sum_congr rfl fun u hu ↦ by
          congr 2
          exact Finset.filter_congr fun w hw ↦ by
            simp [s', c, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp hw).1]
      have hv' : ((G.neighborFinset v).filter fun w ↦ (s' w).1 = (s' v).1) =
          (G.neighborFinset v).filter fun w ↦ c w = b :=
        Finset.filter_congr fun w hw ↦ by
          simp [s', c, (G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm]
      have hdsum : (∑ u : V, (d (s' u).1 : ℤ)) - (∑ u : V, (d (c u) : ℤ)) =
          (d b : ℤ) - (d (c v) : ℤ) := by
        rw [← Finset.add_sum_erase Finset.univ (fun u ↦ (d (s' u).1 : ℤ)) (Finset.mem_univ v),
          ← Finset.add_sum_erase Finset.univ (fun u ↦ (d (c u) : ℤ)) (Finset.mem_univ v)]
        have hcongr : (∑ u ∈ Finset.univ.erase v, (d (s' u).1 : ℤ)) =
            ∑ u ∈ Finset.univ.erase v, (d (c u) : ℤ) :=
          Finset.sum_congr rfl fun u hu ↦ by simp [s', c, (Finset.mem_erase.mp hu).1]
        have hsv : (s' v).1 = b := by simp [s']
        rw [hcongr, hsv]
        omega
      have hΦs₀ : Φ s₀ =
          (∑ u : V, (#((G.neighborFinset u).filter fun w ↦ c w = c u) : ℤ)) -
            2 * ∑ u : V, (d (c u) : ℤ) := by
        simp only [Φ, c, Finset.sum_sub_distrib, Finset.mul_sum]
      have hΦs' : Φ s' =
          (∑ u : V, (#((G.neighborFinset u).filter fun w ↦ (s' w).1 = (s' u).1) : ℤ)) -
            2 * ∑ u : V, (d (s' u).1 : ℤ) := by
        simp only [Φ, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hΦs₀, hΦs', orderedMonoSum_split_int G c v,
        orderedMonoSum_split_int G (fun w ↦ (s' w).1) v, hR, hv'] at hmin
      omega
  have hdisj : (L v : Set ι).PairwiseDisjoint
      fun b ↦ (G.neighborFinset v).filter fun w ↦ c w = b :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hsum : ∑ b ∈ L v, (d b + 1) ≤ G.degree v := calc
    ∑ b ∈ L v, (d b + 1) ≤ ∑ b ∈ L v, #((G.neighborFinset v).filter fun w ↦ c w = b) :=
      Finset.sum_le_sum fun b hb ↦ by have := hle_b b hb; omega
    _ = #((L v).biUnion fun b ↦ (G.neighborFinset v).filter fun w ↦ c w = b) :=
      (Finset.card_biUnion hdisj).symm
    _ ≤ #(G.neighborFinset v) :=
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    _ = G.degree v := G.card_neighborFinset_eq_degree v
  exact absurd hsum (not_le_of_gt (hdeg v))

/-- **Lovász's degree-bounded vertex decomposition theorem**: for any finite simple graph `G`,
`1 ≤ k`, and degree bounds `d : Fin k → ℕ` satisfying `G.maxDegree < ∑ i, (d i + 1)`, there
exists a coloring `c : V → Fin k` such that `(G.induce {v | c v = i}).maxDegree ≤ d i` for every
`i : Fin k`. -/
theorem exists_coloring_maxDegree_induce_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℕ)
    (hdeg : G.maxDegree < ∑ i, (d i + 1)) :
    ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).maxDegree ≤ d i := by
  have _ : NeZero k := ⟨by omega⟩
  obtain ⟨c, _, hc⟩ := exists_listColoring_degree_induce_le G
    (fun _ : V ↦ (Finset.univ : Finset (Fin k))) d
    fun v ↦ lt_of_le_of_lt (G.degree_le_maxDegree v) hdeg
  exact ⟨c, hc⟩

/-- **Lovász's degree-bounded vertex decomposition theorem (`ℕ`-subtraction form)**: for any finite
simple graph `G`, `1 ≤ k`, and `d : Fin k → ℕ` (not necessarily antitone) with
`G.maxDegree - k + 1 ≤ ∑ i, d i`, there exists a coloring `c : V → Fin k` such that
`(G.induce {v | c v = i}).maxDegree ≤ d i` for every `i : Fin k`. -/
theorem exists_coloring_maxDegree_induce_le_of_sub_add_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℕ)
    (hdeg : G.maxDegree - k + 1 ≤ ∑ i, d i) :
    ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).maxDegree ≤ d i := by
  have hsum : ∑ i : Fin k, (d i + 1) = (∑ i, d i) + k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  refine exists_coloring_maxDegree_induce_le G hk d ?_
  rw [hsum]
  omega

/-- **Lovász's degree-bounded vertex decomposition theorem (`ℤ`-subtraction form)**: for any finite
simple graph `G`, `1 ≤ k`, and `d : Fin k → ℕ` with `(G.maxDegree : ℤ) - k + 1 ≤ ∑ i, (d i : ℤ)`,
there exists a coloring `c : V → Fin k` such that `(G.induce {v | c v = i}).maxDegree ≤ d i` for
every `i : Fin k` (avoiding `ℕ` subtraction truncation when `G.maxDegree < k`). -/
theorem exists_coloring_maxDegree_induce_le_of_int_sub_add_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (d : Fin k → ℕ)
    (hdeg : (G.maxDegree : ℤ) - k + 1 ≤ ∑ i, (d i : ℤ)) :
    ∃ c : V → Fin k, ∀ i : Fin k, (G.induce {v : V | c v = i}).maxDegree ≤ d i := by
  refine exists_coloring_maxDegree_induce_le G hk d (Int.ofNat_lt.mp ?_)
  have hsum : (∑ i : Fin k, ((d i + 1 : ℕ) : ℤ)) = (∑ i : Fin k, (d i : ℤ)) + k := by
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sum, hsum]
  omega

/-! ### Concrete Witnesses -/

/-- Non-vacuity witness: `K_7` (`maxDegree = 6`) decomposes into `3` classes with degree caps
`(2, 1, 1)` (`2 + 1 + 1 = 4 ≥ 6 - 3 + 1`). -/
theorem exists_coloring_maxDegree_induce_le_top_fin_seven :
    ∃ c : Fin 7 → Fin 3,
      ∀ i : Fin 3,
        ((⊤ : SimpleGraph (Fin 7)).induce {v | c v = i}).maxDegree ≤
          (if i.1 = 0 then 2 else 1) := by
  refine exists_coloring_maxDegree_induce_le_of_sub_add_le (⊤ : SimpleGraph (Fin 7))
    (by decide) (fun i : Fin 3 ↦ if i.1 = 0 then 2 else 1) ?_
  have hmax : (⊤ : SimpleGraph (Fin 7)).maxDegree = 6 := by decide
  rw [hmax]
  decide

/-- Sharpness witness: `K_7` (`maxDegree = 6`) admits no `3`-coloring with degree caps `(2, 1, 0)`
(`2 + 1 + 0 = 3 < 6 - 3 + 1 = 4` fails by `1`, since `3 + 2 + 1 = 6 < 7`). -/
theorem not_exists_coloring_maxDegree_induce_le_top_fin_seven :
    ¬ ∃ c : Fin 7 → Fin 3,
      ∀ i : Fin 3,
        ((⊤ : SimpleGraph (Fin 7)).induce {v | c v = i}).maxDegree ≤ 2 - i.1 := by
  rintro ⟨c, hc⟩
  have hfiber : ∀ i : Fin 3,
      #(Finset.univ.filter fun v : Fin 7 ↦ c v = i) ≤ (2 - i.1) + 1 := fun i ↦ by
    by_cases hne : (Finset.univ.filter fun v : Fin 7 ↦ c v = i).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hcv : c v = i := (Finset.mem_filter.mp hv).2
      have hdeg : ((⊤ : SimpleGraph (Fin 7)).induce {x : Fin 7 | c x = i}).degree ⟨v, hcv⟩ ≤
          2 - i.1 :=
        (((⊤ : SimpleGraph (Fin 7)).induce {x : Fin 7 | c x = i}).degree_le_maxDegree
          ⟨v, hcv⟩).trans (hc i)
      have hcard : #(Finset.univ.filter fun x : Fin 7 ↦ c x = i) =
          ((⊤ : SimpleGraph (Fin 7)).induce {x : Fin 7 | c x = i}).degree ⟨v, hcv⟩ + 1 := by
        rw [← Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)]
        congr 1
        refine Finset.card_bij
          (fun w hw ↦ (⟨w, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2⟩ :
            {x : Fin 7 | c x = i})) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwv, hcw⟩ := Finset.mem_erase.mp hw
          exact (mem_neighborFinset ((⊤ : SimpleGraph (Fin 7)).induce {x : Fin 7 | c x = i})
            ⟨v, hcv⟩ ⟨w, (Finset.mem_filter.mp hcw).2⟩).mpr ((top_adj v w).mpr hwv.symm)
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro w hw
          have hadj : v ≠ w.1 := (top_adj v w.1).mp ((mem_neighborFinset _ ⟨v, hcv⟩ w).mp hw)
          exact ⟨w.1,
            Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩,
            rfl⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hsum : (7 : ℕ) ≤ ∑ i : Fin 3, ((2 - i.1) + 1) := calc
    (7 : ℕ) = #(Finset.univ : Finset (Fin 7)) := by simp
    _ = ∑ i : Fin 3, #(Finset.univ.filter fun v : Fin 7 ↦ c v = i) :=
      Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ (c v)
    _ ≤ ∑ i : Fin 3, ((2 - i.1) + 1) := Finset.sum_le_sum fun i _ ↦ hfiber i
  have hcalc : (∑ i : Fin 3, ((2 - i.1) + 1)) = 6 := by decide
  omega

end LovaszDecomposition

end SimpleGraph
