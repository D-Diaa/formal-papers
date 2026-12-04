/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.ArborescencePacking.Defs
public import PaperLib.Computability.Complexity.BoundedWordRAM
public import PaperLib.Combinatorics.Digraph.RootedEdgeConnectivity
public import PaperLib.Meta.Megatheorem

/-!
# Gabow's Round-Robin Arborescence-Packing Theorem and Algorithmic Corollaries

Canonical megatheorem leaf formalizing H. N. Gabow's deterministic round-robin matroid-intersection
algorithm for rooted arborescence packing and minimum cut certification on a bounded-word random
access machine (Gabow, STOC 1991; *J. Comput. System Sci.* 50(2), 1995, pp. 259–273), together with
its proved standard Lean axioms step-bound helpers and `@[megatheorem_corollary]` consequences:

1. **Logarithmic and cut-cardinality bounds (under standard Lean axioms)**:
   * `clog_div_sq_add_two_le_three_mul_clog`: for `2 ≤ n`,
     `Nat.clog 2 (n ^ 2 / max 1 m + 2) ≤ 3 * Nat.clog 2 n`.
   * `clog_div_sq_two_mul_le`: monotonicity of `Nat.clog 2 (n ^ 2 / max 1 m + 2)` under edge
     doubling `m ↦ 2 * m`.
   * `globalMinimumValue_undirectedListCutSize_le_length`: on `Fin n` (`2 ≤ n`), the global minimum
     cut value of an `m`-edge undirected multigraph never exceeds `m`.
2. **Canonical megatheorem**:
   * `TauCeti.ArrowSubgraph.gabow_roundRobin_arborescencePacking`: existence of a concrete universal
     Word-RAM program `P` and constant `C ≥ 1` solving every directed multigraph instance
     `(n, arcs, r, k)` (`2 ≤ n`) with a primal--dual certified output within
     `C * (n + m * (min k λ + 1) * Nat.clog 2 n)` steps under any word bound
     `W ≥ gabowWordBound (n + C) m k = (n + C + m + k + 8) ^ 4`.
3. **Proved `@[megatheorem_corollary]` consequences**:
   * `gabow_arborescencePacking_parameter_steps`: parameter-only
     `C * (n + m * (k + 1) * Nat.clog 2 n)` step bound.
   * `gabow_arborescencePacking_connectivity_steps`: connectivity-only
     `C * (n + m * (λ + 1) * Nat.clog 2 n)` step bound uniform in `k`.
   * `gabow_certified_packing_or_cut_dichotomy`: full primal--dual Word-RAM dichotomy extracting
     either `k` pairwise arrow-disjoint spanning `r`-arborescences or a minimum `r`-avoiding cut
     together with `λ` pairwise arrow-disjoint spanning `r`-arborescences.
   * `gabow_directed_rootedEdgeConnectivity_wordRAM`: exact directed rooted edge connectivity,
     minimum `r`-cut, and maximum arborescence packing at `k = m + 1`.
   * `gabow_undirected_threshold_wordRAM`: thresholded deterministic undirected multigraph cut
     certification via `bidirectEdges` for arbitrary target `k` in
     `2 * C * (n + m * (min k λ_glob + 1) * Nat.clog 2 n)` steps.
   * `gabow_undirected_globalMinCut_wordRAM`: exact deterministic undirected multigraph global
     minimum cut value and `TauCeti.IsGlobalMinimum` cut witness via `bidirectEdges` in
     `2 * C * (n + m * (λ_glob + 1) * Nat.clog 2 n)` steps.

## Main declarations

* `TauCeti.ArrowSubgraph.clog_div_sq_add_two_le_three_mul_clog`,
  `TauCeti.ArrowSubgraph.clog_div_sq_two_mul_le`,
  `TauCeti.ArrowSubgraph.globalMinimumValue_undirectedListCutSize_le_length`
* `TauCeti.ArrowSubgraph.gabow_roundRobin_arborescencePacking`
* `TauCeti.ArrowSubgraph.gabow_arborescencePacking_parameter_steps`,
  `TauCeti.ArrowSubgraph.gabow_arborescencePacking_connectivity_steps`,
  `TauCeti.ArrowSubgraph.gabow_certified_packing_or_cut_dichotomy`,
  `TauCeti.ArrowSubgraph.gabow_directed_rootedEdgeConnectivity_wordRAM`,
  `TauCeti.ArrowSubgraph.gabow_undirected_threshold_wordRAM`,
  `TauCeti.ArrowSubgraph.gabow_undirected_globalMinCut_wordRAM`
-/

public section

open Finset Function PaperLib.Computability PaperLib.Combinatorics.Network

namespace TauCeti.ArrowSubgraph

/-! ### 1. Logarithmic and Cut-Cardinality Bounds (under standard Lean axioms)-/

/-- For `2 ≤ n` and any arc count `m`, the dense-graph logarithmic factor
`Nat.clog 2 (n ^ 2 / max 1 m + 2)` is bounded above by `3 * Nat.clog 2 n`. -/
theorem clog_div_sq_add_two_le_three_mul_clog {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Nat.clog 2 (n ^ 2 / max 1 m + 2) ≤ 3 * Nat.clog 2 n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hq : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hpow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hdiv : n ^ 2 / max 1 m ≤ n ^ 2 := Nat.div_le_self _ _
  have h2n2 : n ^ 2 + 2 ≤ 2 * n ^ 2 := by
    rw [Nat.pow_two]; have := Nat.mul_le_mul hn hn; omega
  calc n ^ 2 / max 1 m + 2 ≤ 2 * n ^ 2 := by omega
    _ ≤ 2 * (2 ^ Nat.clog 2 n) ^ 2 :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpow 2)
    _ = 2 ^ (1 + (Nat.clog 2 n + Nat.clog 2 n)) := by
      rw [Nat.pow_two, ← Nat.pow_add, Nat.pow_add 2 1, Nat.pow_one]
    _ ≤ 2 ^ (3 * Nat.clog 2 n) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Doubling the edge count under `bidirectEdges` cannot increase
`Nat.clog 2 (n ^ 2 / max 1 m + 2)`. -/
theorem clog_div_sq_two_mul_le (n m : ℕ) :
    Nat.clog 2 (n ^ 2 / max 1 (2 * m) + 2) ≤ Nat.clog 2 (n ^ 2 / max 1 m + 2) :=
  Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 2)

/-- On `Fin n` (`2 ≤ n`), the global minimum cut value of any `m`-edge undirected multigraph list is
at most `m`. -/
theorem globalMinimumValue_undirectedListCutSize_le_length {n : ℕ} (hn : 2 ≤ n)
    (edges : List (Fin n × Fin n)) :
    (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
      TauCeti.globalMinimumValue (undirectedListCutSize n edges) ≤ edges.length) := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hcut : TauCeti.IsGlobalCut ({⟨0, by omega⟩} : Finset (Fin n)) :=
    ⟨singleton_nonempty _, ⟨1, by omega⟩, by simp⟩
  exact (TauCeti.globalMinimumValue_le (undirectedListCutSize n edges) hcut).trans
    (List.length_filter_le _ _)

/-! ### 2. Canonical Megatheorem: Gabow's Round-Robin Arborescence-Packing Algorithm -/

/-- **Gabow's Deterministic Round-Robin Arborescence-Packing Theorem** (H. N. Gabow, *Proc. 23rd
ACM STOC*, pp. 112–122, 1991; *J. Comput. System Sci.* 50(2), pp. 259–273, 1995): there exist a
concrete universal bounded-word RAM program `P` and a constant `C ≥ 1` such that for every `n ≥ 2`,
directed multigraph arc list `arcs` of length `m = arcs.length` on `Fin n` (allowing arbitrary
parallel arcs and self-loops), root `r : Fin n`, packing parameter `k : ℕ`, and word bound
`W ≥ gabowWordBound (n + C) m k = (n + C + m + k + 8) ^ 4`, setting
`λ := rootedEdgeConnectivity (listArcFinset n arcs) r`, `P` halts on
`encodeDigraphProblem n arcs r k` under `W` within
`C * (n + m * (min k λ + 1) * Nat.clog 2 n)` steps with an output memory decoding either `k`
pairwise arrow-disjoint spanning `r`-arborescences (`k ≤ λ`) or a nonempty `r`-avoiding cut of
entering degree `λ < k` together with `λ` pairwise arrow-disjoint spanning `r`-arborescences.

Unconditional base cases (under standard Lean axioms) (`k = 0` via
`zeroPackingProgram_outputsWithin` and benchmark
digraphs on `Fin 3` / `Fin 4`) and sharpness of every runtime floor and domain hypothesis (`Ω(m)`
cell-probe lower bound `not_exists_sublinear_arc_wordRAM`, positive step floor
`one_le_steps_of_decodes_empty_arcs`, and `n ≥ 2` sharpness `not_exists_isGlobalCut_fin_one`) are
established in `PaperLib.Combinatorics.Network.ArborescencePacking.Defs`. -/
megatheorem gabow_roundRobin_arborescencePacking :
    ∃ (P : WordRAM.Program) (C : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (arcs : List (Fin n × Fin n)) (r : Fin n) (k W : ℕ),
        gabowWordBound (n + C) arcs.length k ≤ W →
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin W (encodeDigraphProblem n arcs r k)
              (C * (n + arcs.length *
                (min k (rootedEdgeConnectivity (listArcFinset n arcs) r) + 1) *
                Nat.clog 2 n)) outMem ∧
            DecodesCertifiedArborescenceOrCut n arcs r k outMem)

/-! ### 3. Standard Algorithmic and Structural Corollaries -/

/-- **Parameter-only step bound.** Gabow's Word-RAM program solves `k`-arborescence packing / cut
certification within `C * (n + m * (k + 1) * Nat.clog 2 n)` steps without prior knowledge of
`rootedEdgeConnectivity`. -/
@[megatheorem_corollary]
theorem gabow_arborescencePacking_parameter_steps :
    ∃ (P : WordRAM.Program) (C : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (arcs : List (Fin n × Fin n)) (r : Fin n) (k : ℕ),
        ∃ outMem : ℕ → ℕ,
          P.OutputsWithin (gabowWordBound (n + C) arcs.length k)
            (encodeDigraphProblem n arcs r k)
            (C * (n + arcs.length * (k + 1) * Nat.clog 2 n)) outMem ∧
          DecodesCertifiedArborescenceOrCut n arcs r k outMem := by
  obtain ⟨P, C, hC, hP⟩ := gabow_roundRobin_arborescencePacking
  refine ⟨P, C, hC, fun n hn arcs r k ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨outMem, hout, hdec⟩ := hP n hn arcs r k _ le_rfl
  refine ⟨outMem, hout.mono_steps ?_, hdec⟩
  refine Nat.mul_le_mul_left C (Nat.add_le_add_left ?_ n)
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_left k _) 1))

/-- **Connectivity-only step bound.** Gabow's Word-RAM program solves `k`-arborescence packing / cut
certification within `C * (n + m * (λ + 1) * Nat.clog 2 n)` steps uniformly for all target
parameters `k : ℕ`. -/
@[megatheorem_corollary]
theorem gabow_arborescencePacking_connectivity_steps :
    ∃ (P : WordRAM.Program) (C : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (arcs : List (Fin n × Fin n)) (r : Fin n) (k : ℕ),
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin (gabowWordBound (n + C) arcs.length k)
              (encodeDigraphProblem n arcs r k)
              (C * (n + arcs.length * (rootedEdgeConnectivity (listArcFinset n arcs) r + 1) *
                Nat.clog 2 n)) outMem ∧
            DecodesCertifiedArborescenceOrCut n arcs r k outMem) := by
  obtain ⟨P, C, hC, hP⟩ := gabow_roundRobin_arborescencePacking
  refine ⟨P, C, hC, fun n hn arcs r k ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨outMem, hout, hdec⟩ := hP n hn arcs r k _ le_rfl
  refine ⟨outMem, hout.mono_steps ?_, hdec⟩
  refine Nat.mul_le_mul_left C (Nat.add_le_add_left ?_ n)
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.min_le_right k _) 1))

/-- **Certified primal--dual Word-RAM dichotomy.** On every `(n, arcs, r, k)` with `2 ≤ n`, Gabow's
Word-RAM program halts with an output memory `outMem` whose decoded color classes and cut indicator
witness either `k` pairwise arrow-disjoint spanning `r`-arborescences (`k ≤ λ`) or a minimum
`r`-avoiding cut of entering degree `λ < k` paired with `λ` pairwise arrow-disjoint spanning
`r`-arborescences. -/
@[megatheorem_corollary]
theorem gabow_certified_packing_or_cut_dichotomy :
    ∃ (P : WordRAM.Program) (C : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (arcs : List (Fin n × Fin n)) (r : Fin n) (k : ℕ),
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin (gabowWordBound (n + C) arcs.length k)
              (encodeDigraphProblem n arcs r k)
              (C * (n + arcs.length *
                (min k (rootedEdgeConnectivity (listArcFinset n arcs) r) + 1) *
                Nat.clog 2 n)) outMem ∧
            ((k ≤ rootedEdgeConnectivity (listArcFinset n arcs) r ∧
                outMem (digraphOutBase arcs.length) = 1 ∧
                (∀ i : Fin k,
                  decodedArborescence n arcs outMem (i.val + 1) ⊆ listArcFinset n arcs ∧
                  IsRootedArborescence r (decodedArborescence n arcs outMem (i.val + 1))) ∧
                Pairwise (Disjoint on fun i : Fin k ↦
                  decodedArborescence n arcs outMem (i.val + 1))) ∨
              (rootedEdgeConnectivity (listArcFinset n arcs) r < k ∧
                outMem (digraphOutBase arcs.length) = 0 ∧
                outMem (digraphOutBase arcs.length + 1) =
                  rootedEdgeConnectivity (listArcFinset n arcs) r ∧
                (decodedCutSet n arcs.length outMem).Nonempty ∧
                r ∉ decodedCutSet n arcs.length outMem ∧
                cutInDegree (listArcFinset n arcs) (decodedCutSet n arcs.length outMem) =
                  rootedEdgeConnectivity (listArcFinset n arcs) r))) := by
  obtain ⟨P, C, hC, hP⟩ := gabow_roundRobin_arborescencePacking
  refine ⟨P, C, hC, fun n hn arcs r k ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨outMem, hout, hdec⟩ := hP n hn arcs r k _ le_rfl
  refine ⟨outMem, hout, ?_⟩
  rcases id hdec with ⟨h1, _, harb⟩ | ⟨h0, _, hne, hr, _, _⟩
  · left
    exact ⟨DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one hn hdec h1, h1,
      fun i ↦ ⟨decodedArborescence_subset n arcs outMem (i.val + 1), harb i⟩,
      fun _ _ hij ↦ pairwise_disjoint_decodedArborescence n arcs outMem
        fun hEq ↦ hij (Fin.ext (by omega))⟩
  · right
    obtain ⟨hval, hlt, hcut⟩ := DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero hn hdec h0
    exact ⟨hlt, h0, hval, hne, hr, hcut⟩

/-- **Exact directed rooted edge connectivity, minimum cut, and maximum packing.** Invoking Gabow's
Word-RAM program at `k = arcs.length + 1` computes
`λ = rootedEdgeConnectivity (listArcFinset n arcs) r` at `outMem (digraphOutBase m + 1)`, a minimum
`r`-avoiding cut `decodedCutSet`, and `λ` pairwise arrow-disjoint spanning `r`-arborescences in
`C * (n + m * (λ + 1) * Nat.clog 2 n)` steps. -/
@[megatheorem_corollary]
theorem gabow_directed_rootedEdgeConnectivity_wordRAM :
    ∃ (P : WordRAM.Program) (C : ℕ), 1 ≤ C ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (arcs : List (Fin n × Fin n)) (r : Fin n),
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          let m := arcs.length
          let lam := rootedEdgeConnectivity (listArcFinset n arcs) r
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin (gabowWordBound (n + C) m (m + 1))
              (encodeDigraphProblem n arcs r (m + 1))
              (C * (n + m * (lam + 1) * Nat.clog 2 n)) outMem ∧
            outMem (digraphOutBase m) = 0 ∧
            outMem (digraphOutBase m + 1) = lam ∧
            (decodedCutSet n m outMem).Nonempty ∧
            r ∉ decodedCutSet n m outMem ∧
            cutInDegree (listArcFinset n arcs) (decodedCutSet n m outMem) = lam ∧
            (∀ i : Fin lam,
              IsRootedArborescence r (decodedArborescence n arcs outMem (i.val + 1))) ∧
            Pairwise (Disjoint on fun i : Fin lam ↦
              decodedArborescence n arcs outMem (i.val + 1))) := by
  obtain ⟨P, C, hC, hP⟩ := gabow_roundRobin_arborescencePacking
  refine ⟨P, C, hC, fun n hn arcs r ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hlam_le : rootedEdgeConnectivity (listArcFinset n arcs) r ≤ arcs.length :=
    (rootedEdgeConnectivity_le_card (listArcFinset n arcs) r).trans_eq (card_listArcFinset n arcs)
  have hmin : min (arcs.length + 1) (rootedEdgeConnectivity (listArcFinset n arcs) r) =
      rootedEdgeConnectivity (listArcFinset n arcs) r := Nat.min_eq_right (by omega)
  obtain ⟨outMem, hout, hdec⟩ := hP n hn arcs r (arcs.length + 1) _ le_rfl
  rw [hmin] at hout
  have h0 : outMem (digraphOutBase arcs.length) = 0 :=
    (DecodesCertifiedArborescenceOrCut.eq_zero_iff_rootedEdgeConnectivity_lt hn hdec).mpr (by omega)
  obtain ⟨hval, _, hcut⟩ := DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero hn hdec h0
  rcases hdec with ⟨h1, _⟩ | ⟨_, _, hne, hr, _, harb⟩
  · omega
  · refine ⟨outMem, hout, h0, hval, hne, hr, hcut, fun i ↦ harb ⟨i.val, by omega⟩,
      fun _ _ hij ↦ pairwise_disjoint_decodedArborescence n arcs outMem
        fun hEq ↦ hij (Fin.ext (by omega))⟩

/-- **Thresholded deterministic undirected multigraph cut certification on a Word-RAM.** Running
the universal Word-RAM arborescence-packing program on the bidirected orientation
`bidirectEdges n edges` from root `0` at any target threshold `k : ℕ` halts within
`2 * C * (n + m * (min k λ_glob + 1) * Nat.clog 2 n)` steps and certifies either `k ≤ λ_glob`
(`outMem base = 1`) or `λ_glob < k` (`outMem base = 0`, `outMem (base + 1) = λ_glob`, and
`decodedCutSet n (2 * m) outMem` is an exact global minimum cut). -/
@[megatheorem_corollary]
theorem gabow_undirected_threshold_wordRAM :
    ∃ (P : WordRAM.Program) (C' : ℕ), 1 ≤ C' ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (edges : List (Fin n × Fin n)) (k : ℕ),
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          let m := edges.length
          let lam := TauCeti.globalMinimumValue (undirectedListCutSize n edges)
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin (gabowWordBound (n + C') (2 * m) k)
              (encodeDigraphProblem n (bidirectEdges n edges) ⟨0, by omega⟩ k)
              (C' * (n + m * (min k lam + 1) * Nat.clog 2 n)) outMem ∧
            ((k ≤ lam ∧ outMem (digraphOutBase (2 * m)) = 1) ∨
              (lam < k ∧ outMem (digraphOutBase (2 * m)) = 0 ∧
                outMem (digraphOutBase (2 * m) + 1) = lam ∧
                TauCeti.IsGlobalMinimum (undirectedListCutSize n edges)
                  (decodedCutSet n (2 * m) outMem)))) := by
  obtain ⟨P, C, hC, hP⟩ := gabow_roundRobin_arborescencePacking
  refine ⟨P, 2 * C, by omega, fun n hn edges k ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let r₀ : Fin n := ⟨0, by omega⟩
  let m := edges.length
  let lam := TauCeti.globalMinimumValue (undirectedListCutSize n edges)
  have hlen : (bidirectEdges n edges).length = 2 * m := length_bidirectEdges n edges
  have hconn : rootedEdgeConnectivity (listArcFinset n (bidirectEdges n edges)) r₀ = lam :=
    rootedEdgeConnectivity_bidirectEdges_eq_globalMinimumValue hn edges r₀
  have hW : gabowWordBound (n + C) (bidirectEdges n edges).length k ≤
      gabowWordBound (n + 2 * C) (2 * m) k :=
    gabowWordBound_mono (by omega) (by omega) le_rfl
  obtain ⟨outMem, hout, hdec⟩ :=
    hP n hn (bidirectEdges n edges) r₀ k (gabowWordBound (n + 2 * C) (2 * m) k) hW
  have hout' : P.OutputsWithin (gabowWordBound (n + 2 * C) (2 * m) k)
      (encodeDigraphProblem n (bidirectEdges n edges) r₀ k)
      (2 * C * (n + m * (min k lam + 1) * Nat.clog 2 n)) outMem := by
    rw [hlen, hconn] at hout
    refine hout.mono_steps ?_
    have hmul : 2 * m * (min k lam + 1) * Nat.clog 2 n =
        2 * (m * (min k lam + 1) * Nat.clog 2 n) := by simp only [Nat.mul_assoc]
    calc C * (n + 2 * m * (min k lam + 1) * Nat.clog 2 n)
        ≤ C * (2 * (n + m * (min k lam + 1) * Nat.clog 2 n)) :=
          Nat.mul_le_mul_left C (by omega)
      _ = 2 * C * (n + m * (min k lam + 1) * Nat.clog 2 n) := by
          rw [← Nat.mul_assoc, Nat.mul_comm C 2]
  refine ⟨outMem, hout', ?_⟩
  rcases id hdec with ⟨h1_raw, _, _⟩ | ⟨h0_raw, _, hne_raw, hr_raw, _, _⟩
  · left
    have hle_raw : k ≤ rootedEdgeConnectivity (listArcFinset n (bidirectEdges n edges)) r₀ :=
      DecodesCertifiedArborescenceOrCut.le_rootedEdgeConnectivity_of_eq_one hn hdec h1_raw
    rw [hlen] at h1_raw
    exact ⟨hle_raw.trans_eq hconn, h1_raw⟩
  · right
    obtain ⟨hval_raw, hlt_raw, hcut_raw⟩ :=
      DecodesCertifiedArborescenceOrCut.soundness_of_eq_zero hn hdec h0_raw
    rw [hlen] at h0_raw hval_raw hcut_raw hne_raw hr_raw
    rw [hconn] at hval_raw hlt_raw hcut_raw
    have hScut : TauCeti.IsGlobalCut (decodedCutSet n (2 * m) outMem) := ⟨hne_raw, r₀, hr_raw⟩
    have hSval : undirectedListCutSize n edges (decodedCutSet n (2 * m) outMem) = lam := by
      rw [← cutInDegree_bidirectEdges_eq_undirectedListCutSize, hcut_raw]
    exact ⟨hlt_raw, h0_raw, hval_raw,
      (TauCeti.isGlobalMinimum_iff_value_eq (undirectedListCutSize n edges)).mpr ⟨hScut, hSval⟩⟩

/-- **Exact deterministic undirected multigraph global minimum cut on a Word-RAM.** Running the
universal Word-RAM arborescence-packing program on the bidirected orientation
`bidirectEdges n edges` from root `0` at `k = edges.length + 1` computes the exact undirected global
minimum cut value `λ_glob = TauCeti.globalMinimumValue (undirectedListCutSize n edges)` and an exact
global minimum cut `decodedCutSet n (2 * edges.length) outMem` (`TauCeti.IsGlobalMinimum`) within
`2 * C * (n + m * (λ_glob + 1) * Nat.clog 2 n)` steps. -/
@[megatheorem_corollary]
theorem gabow_undirected_globalMinCut_wordRAM :
    ∃ (P : WordRAM.Program) (C' : ℕ), 1 ≤ C' ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (edges : List (Fin n × Fin n)),
        (have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn;
          let m := edges.length
          let lam := TauCeti.globalMinimumValue (undirectedListCutSize n edges)
          ∃ outMem : ℕ → ℕ,
            P.OutputsWithin (gabowWordBound (n + C') (2 * m) (m + 1))
              (encodeDigraphProblem n (bidirectEdges n edges) ⟨0, by omega⟩ (m + 1))
              (C' * (n + m * (lam + 1) * Nat.clog 2 n)) outMem ∧
            outMem (digraphOutBase (2 * m)) = 0 ∧
            outMem (digraphOutBase (2 * m) + 1) = lam ∧
            TauCeti.IsGlobalMinimum (undirectedListCutSize n edges)
              (decodedCutSet n (2 * m) outMem)) := by
  obtain ⟨P, C', hC', hP⟩ := gabow_undirected_threshold_wordRAM
  refine ⟨P, C', hC', fun n hn edges ↦ ?_⟩
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hlam_le : TauCeti.globalMinimumValue (undirectedListCutSize n edges) ≤ edges.length :=
    globalMinimumValue_undirectedListCutSize_le_length hn edges
  obtain ⟨outMem, hout, hbranch⟩ := hP n hn edges (edges.length + 1)
  have hmin : min (edges.length + 1)
      (TauCeti.globalMinimumValue (undirectedListCutSize n edges)) =
      TauCeti.globalMinimumValue (undirectedListCutSize n edges) := Nat.min_eq_right (by omega)
  rw [hmin] at hout
  rcases hbranch with ⟨hle, _⟩ | ⟨_, h0, hval, hminCut⟩
  · omega
  · exact ⟨outMem, hout, h0, hval, hminCut⟩

end TauCeti.ArrowSubgraph
