/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Meta.Megatheorem

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Almost-Uniform Sampling of Bipartite Perfect Matchings (Jerrum–Sinclair–Vigoda)

Establishes canonical row-major edge-subset encodings (`PaperLib.SimpleGraph.FinEdgeSubset`,
`PaperLib.SimpleGraph.encodeFinEdgeBits`), canonical perfect-matching finsets
(`PaperLib.SimpleGraph.perfectMatchings`), randomized polynomial-time perfect-matching sampler
distributions and anti-cheating invalid-output projections
(`PaperLib.Computability.projectToPerfectMatching`,
`PaperLib.Computability.samplerOutputOptionPMF`,
`PaperLib.Computability.uniformPerfectMatchingOptionPMF`),
unconditional polynomial-time base cases and sharpness obstructions under standard Lean axioms, and
the Jerrum–Sinclair–Vigoda `megatheorem`
(`PaperLib.Computability.jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching`) with its
`@[megatheorem_corollary]` consequences (including universe-polymorphic transfer).

## Main declarations

- **Finite edge-subset encodings and perfect-matching finsets**:
  `PaperLib.SimpleGraph.FinEdgeSubset`, `PaperLib.SimpleGraph.FinEdgeSubset.ext`,
  `PaperLib.SimpleGraph.encodeFinEdgeBits`, `PaperLib.SimpleGraph.encodeFinEdgeBits_def`,
  `PaperLib.SimpleGraph.length_encodeFinEdgeBits`,
  `PaperLib.SimpleGraph.encodeFinEdgeBits_injective`,
  `PaperLib.SimpleGraph.encodeFinEdgeBits_edgeFinset`,
  `PaperLib.SimpleGraph.perfectMatchings`, `PaperLib.SimpleGraph.perfectMatchings_def`,
  `PaperLib.SimpleGraph.mem_perfectMatchings_iff`,
  `PaperLib.SimpleGraph.perfectMatchings_of_odd`,
  `PaperLib.SimpleGraph.card_perfectMatchings`,
  `PaperLib.SimpleGraph.perfectMatchings_nonempty_iff_pos`,
  `PaperLib.SimpleGraph.Iso.perfectMatchingsEquiv`.
- **Sampler projections and target distributions**:
  `PaperLib.Computability.projectToPerfectMatching`,
  `PaperLib.Computability.projectToPerfectMatching_self`,
  `PaperLib.Computability.samplerOutputOptionPMF`,
  `PaperLib.Computability.samplerOutputOptionPMF_apply`,
  `PaperLib.Computability.uniformPerfectMatchingOptionPMF`,
  `PaperLib.Computability.uniformPerfectMatchingOptionPMF_none`,
  `PaperLib.Computability.uniformPerfectMatchingOptionPMF_some`.
- **Unmarked base cases and sharpness obstructions**:
  `PaperLib.Computability.disjointEdgesFinGraph`,
  `PaperLib.Computability.isBipartite_disjointEdgesFinGraph`,
  `PaperLib.Computability.perfectMatchingCount_disjointEdgesFinGraph`,
  `PaperLib.Computability.disjointEdgesSampler`,
  `PaperLib.Computability.computableInPolyTime_disjointEdgesSampler`,
  `PaperLib.Computability.statisticalDistance_disjointEdgesSampler`,
  `PaperLib.Computability.completeBipartiteFinTwoFinGraph`,
  `PaperLib.Computability.isBipartite_completeBipartiteFinTwoFinGraph`,
  `PaperLib.Computability.perfectMatchingCount_completeBipartiteFinTwoFinGraph`,
  `PaperLib.Computability.k22SingleCoinSampler`,
  `PaperLib.Computability.computableInPolyTime_k22SingleCoinSampler`,
  `PaperLib.Computability.statisticalDistance_k22SingleCoinSampler`,
  `PaperLib.Computability.bot_fin2_bipartite_zero_matchings`,
  `PaperLib.Computability.not_exists_zeroCoin_almostUniform_k22`.
- **Jerrum–Sinclair–Vigoda megatheorem and corollaries**:
  `PaperLib.Computability.jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching`,
  `PaperLib.Computability.jerrumSinclairVigoda_two_mul_statisticalDistance_le`,
  `PaperLib.Computability.jerrumSinclairVigoda_event_prob_ge`,
  `PaperLib.Computability.jerrumSinclairVigoda_bipartite_type_sampler`.
-/

public section

open scoped Finset ENNReal

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Finite Edge Subsets, Encodings, and Canonical Perfect Matchings -/

/-- Canonical carrier for finite edge subsets on `Fin n`, matching `SimpleGraph.FinGraph`. -/
abbrev FinEdgeSubset : Type := Σ n : ℕ, Finset (Sym2 (Fin n))

/-- Extensionality for `PaperLib.SimpleGraph.FinEdgeSubset`. -/
theorem FinEdgeSubset.ext {E₁ E₂ : FinEdgeSubset} (hn : E₁.1 = E₂.1)
    (hmem : ∀ i j : Fin E₁.1, s(i, j) ∈ E₁.2 ↔ s(Fin.cast hn i, Fin.cast hn j) ∈ E₂.2) :
    E₁ = E₂ := by
  rcases E₁ with ⟨n₁, S₁⟩
  rcases E₂ with ⟨n₂, S₂⟩
  dsimp only at hn
  subst hn
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext e
  induction e using Sym2.ind with
  | _ i j => simpa using hmem i j

/-- Canonical row-major $n \times n$ edge-indicator bit-string encoding of
`E = ⟨n, S⟩ : PaperLib.SimpleGraph.FinEdgeSubset`. -/
@[expose]
def encodeFinEdgeBits (E : FinEdgeSubset) : List Bool :=
  (List.finRange E.1).flatMap fun i ↦ (List.finRange E.1).map fun j ↦ decide (s(i, j) ∈ E.2)

/-- Definitional unfolding of `PaperLib.SimpleGraph.encodeFinEdgeBits`. -/
lemma encodeFinEdgeBits_def (E : FinEdgeSubset) :
    encodeFinEdgeBits E =
      (List.finRange E.1).flatMap
        fun i ↦ (List.finRange E.1).map fun j ↦ decide (s(i, j) ∈ E.2) := rfl

/-- Length formula for `PaperLib.SimpleGraph.encodeFinEdgeBits`:
`(encodeFinEdgeBits E).length = E.1 * E.1`. -/
@[simp, grind =]
lemma length_encodeFinEdgeBits (E : FinEdgeSubset) :
    (encodeFinEdgeBits E).length = E.1 * E.1 := by
  simp [encodeFinEdgeBits, List.length_flatMap, List.sum_replicate]

private lemma encodeFinEdgeBits_getElem (E : FinEdgeSubset) (i j : Fin E.1) :
    (encodeFinEdgeBits E)[i.1 * E.1 + j.1]'(by
        rw [length_encodeFinEdgeBits]; nlinarith [i.2, j.2]) =
      decide (s(i, j) ∈ E.2) := by
  let f : Fin E.1 → List Bool := fun a ↦ (List.finRange E.1).map fun b ↦ decide (s(a, b) ∈ E.2)
  have hlen : ∀ a, (f a).length = E.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin E.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * E.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * E.1 + j.1 - (f a).length = k * E.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  simpa [encodeFinEdgeBits, f] using haux (List.finRange E.1) i.1 (by simp)

/-- Injectivity of `PaperLib.SimpleGraph.encodeFinEdgeBits` on
`PaperLib.SimpleGraph.FinEdgeSubset`. -/
theorem encodeFinEdgeBits_injective : Function.Injective encodeFinEdgeBits := by
  rintro ⟨n, S₁⟩ ⟨m, S₂⟩ h
  have hlen : n * n = m * m := by
    simpa [length_encodeFinEdgeBits] using congrArg List.length h
  have hnm : n = m := by nlinarith
  subst hnm
  refine FinEdgeSubset.ext rfl fun i j ↦ ?_
  have hidx : i.1 * n + j.1 < (encodeFinEdgeBits ⟨n, S₁⟩).length := by
    rw [length_encodeFinEdgeBits]; nlinarith [i.2, j.2]
  have hget : (encodeFinEdgeBits ⟨n, S₁⟩)[i.1 * n + j.1]'hidx =
      (encodeFinEdgeBits ⟨n, S₂⟩)[i.1 * n + j.1]'(h ▸ hidx) := by simp [h]
  rw [encodeFinEdgeBits_getElem ⟨n, S₁⟩ i j, encodeFinEdgeBits_getElem ⟨n, S₂⟩ i j] at hget
  simpa using congrArg (· = true) hget

/-- On edge sets of finite simple graphs, `encodeFinEdgeBits` coincides identically with
`SimpleGraph.encodeFinGraph`. -/
theorem encodeFinEdgeBits_edgeFinset (I : FinGraph) [DecidableRel I.2.Adj] :
    encodeFinEdgeBits ⟨I.1, I.2.edgeFinset⟩ = encodeFinGraph I := by
  rw [encodeFinEdgeBits_def, encodeFinGraph_def]
  dsimp only
  have hfm : ∀ L : List (Fin I.1),
      (L.flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (s(i, j) ∈ I.2.edgeFinset)) =
        (let _ := Classical.decRel I.2.Adj
         L.flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) := by
    intro L
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, ih]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      simp [I.2.mem_edgeFinset]
  exact hfm (List.finRange I.1)

section PerfectMatchings

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of all perfect matchings of a finite simple graph `G` (empty whenever
`Fintype.card V` is odd). -/
@[expose]
noncomputable def perfectMatchings (G : _root_.SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact if Even (Fintype.card V) then G.edgeMatchings (Fintype.card V / 2) else ∅

/-- Definitional unfolding of `PaperLib.SimpleGraph.perfectMatchings`. -/
lemma perfectMatchings_def (G : _root_.SimpleGraph V) [Decidable (Even (Fintype.card V))] :
    perfectMatchings G =
      if Even (Fintype.card V) then G.edgeMatchings (Fintype.card V / 2) else ∅ := by
  classical
  dsimp only [perfectMatchings]
  split_ifs with heven <;> simp

/-- Membership characterization for `PaperLib.SimpleGraph.perfectMatchings`. -/
@[simp, grind =]
theorem mem_perfectMatchings_iff {G : _root_.SimpleGraph V} {M : Finset (Sym2 V)} :
    M ∈ perfectMatchings G ↔ Even (Fintype.card V) ∧ G.IsEdgeMatching (Fintype.card V / 2) M := by
  classical
  rw [perfectMatchings_def]
  split_ifs with heven
  · simp [mem_edgeMatchings_iff, heven]
  · simp [heven]

/-- When `Fintype.card V` is odd, `perfectMatchings G` is empty. -/
theorem perfectMatchings_of_odd (G : _root_.SimpleGraph V) (h : Odd (Fintype.card V)) :
    perfectMatchings G = ∅ := by
  ext M
  simp [mem_perfectMatchings_iff, Nat.not_even_iff_odd.mpr h]

/-- Exact cardinality equality `#(perfectMatchings G) = G.perfectMatchingCount`. -/
@[simp]
theorem card_perfectMatchings (G : _root_.SimpleGraph V) :
    #(perfectMatchings G) = G.perfectMatchingCount := by
  classical
  rw [perfectMatchingCount_def]
  split_ifs with heven
  · rw [edgeMatchingCount_eq_card_edgeMatchings]
    congr 1
    ext M
    simp [mem_perfectMatchings_iff, heven]
  · simp [perfectMatchings_of_odd G (Nat.not_even_iff_odd.mp heven)]

/-- `perfectMatchings G` is nonempty if and only if `0 < G.perfectMatchingCount`. -/
theorem perfectMatchings_nonempty_iff_pos (G : _root_.SimpleGraph V) :
    (perfectMatchings G).Nonempty ↔ 0 < G.perfectMatchingCount := by
  rw [← card_perfectMatchings, Finset.card_pos]

/-- Transport of `PaperLib.SimpleGraph.perfectMatchings` along a graph isomorphism `e : G ≃g H`. -/
@[expose]
noncomputable def Iso.perfectMatchingsEquiv [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
    perfectMatchings G ≃ perfectMatchings H where
  toFun M :=
    ⟨M.1.map e.toEquiv.toEmbedding.sym2Map, by
      have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
      have hM := mem_perfectMatchings_iff.mp M.2
      refine mem_perfectMatchings_iff.mpr ⟨hcard ▸ hM.1, ?_⟩
      rw [← hcard]
      exact (e.isEdgeMatching_map_iff M.1).mpr hM.2⟩
  invFun N :=
    ⟨N.1.map e.symm.toEquiv.toEmbedding.sym2Map, by
      have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
      have hN := mem_perfectMatchings_iff.mp N.2
      refine mem_perfectMatchings_iff.mpr ⟨hcard.symm ▸ hN.1, ?_⟩
      rw [hcard]
      exact (e.symm.isEdgeMatching_map_iff N.1).mpr hN.2⟩
  left_inv M := Subtype.ext <| by
    dsimp only
    rw [Finset.map_map]
    ext x
    simp [Sym2.map_map]
  right_inv N := Subtype.ext <| by
    dsimp only
    rw [Finset.map_map]
    ext x
    simp [Sym2.map_map]

end PerfectMatchings

end PaperLib.SimpleGraph

namespace PaperLib.Computability

open _root_.Computability _root_.SimpleGraph PaperLib.SimpleGraph Polynomial

/-! ### Section 2: Randomized Sampler Projections and Uniform Target Distributions -/

private lemma pmf_map_uniformFintype_equiv {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformFintype X).map e = PMF.uniformFintype Y := by
  ext y
  rw [PMF.map_apply, PMF.uniformFintype_apply]
  have hcard : Fintype.card X = Fintype.card Y := Fintype.card_congr e
  rw [tsum_eq_single (e.symm y)]
  · simp [hcard]
  · intro x hx
    have hne : y ≠ e x := fun heq ↦ hx (e.injective (by simp [heq]))
    simp [hne]

/-- Anti-cheating projection mapping an arbitrary `PaperLib.SimpleGraph.FinEdgeSubset` `F` to
`some ⟨M, hM⟩` if `F.1 = I.1` and its transported edge set is a valid perfect matching of `I.2`,
and `none` otherwise. -/
@[expose]
noncomputable def projectToPerfectMatching (I : _root_.SimpleGraph.FinGraph)
    (F : PaperLib.SimpleGraph.FinEdgeSubset) : Option (perfectMatchings I.2) :=
  if h : F.1 = I.1 then
    if hM : (h ▸ F.2) ∈ perfectMatchings I.2 then some ⟨h ▸ F.2, hM⟩ else none
  else none

/-- Projecting a valid perfect matching of `I.2` recovers `some ⟨M, hM⟩`. -/
@[simp]
theorem projectToPerfectMatching_self (I : _root_.SimpleGraph.FinGraph)
    {M : Finset (Sym2 (Fin I.1))} (hM : M ∈ perfectMatchings I.2) :
    projectToPerfectMatching I ⟨I.1, M⟩ = some ⟨M, hM⟩ := by
  simp [projectToPerfectMatching, hM]

/-- Output distribution of a randomized sampler `S` given `m` fair binary coin flips on input
`(I, k)`, pushed forward through `projectToPerfectMatching I`. -/
@[expose]
noncomputable def samplerOutputOptionPMF
    (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset)
    (m : ℕ) (I : _root_.SimpleGraph.FinGraph) (k : ℕ) : PMF (Option (perfectMatchings I.2)) :=
  (PMF.uniformFintype (Fin m → Bool)).map fun coins ↦
    projectToPerfectMatching I (S ((I, k), List.ofFn coins))

/-- Point-mass evaluation formula for `PaperLib.Computability.samplerOutputOptionPMF`. -/
theorem samplerOutputOptionPMF_apply
    (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset)
    (m : ℕ) (I : _root_.SimpleGraph.FinGraph) (k : ℕ) (x : Option (perfectMatchings I.2)) :
    samplerOutputOptionPMF S m I k x =
      ((Finset.univ.filter fun coins : Fin m → Bool ↦
          projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = x).card : ℝ≥0∞) /
        ((2 ^ m : ℕ) : ℝ≥0∞) := by
  classical
  rw [samplerOutputOptionPMF, PMF.map_apply, tsum_fintype, div_eq_mul_inv,
    ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : projectToPerfectMatching I (S ((I, k), List.ofFn b)) = x
  · rw [ite_eq_left hb.symm, ite_eq_left hb, PMF.uniformFintype_apply]
    simp
  · rw [ite_eq_right (Ne.symm hb), ite_eq_right hb]

/-- Canonical target uniform distribution on `Option (perfectMatchings I.2)` supported exclusively
on `some M` (with mass `0` on `none`). -/
@[expose]
noncomputable def uniformPerfectMatchingOptionPMF (I : _root_.SimpleGraph.FinGraph)
    (hpos : 0 < I.2.perfectMatchingCount) : PMF (Option (perfectMatchings I.2)) :=
  have _ : Nonempty (perfectMatchings I.2) :=
    ((perfectMatchings_nonempty_iff_pos I.2).mpr hpos).coe_sort
  (PMF.uniformFintype (perfectMatchings I.2)).map Option.some

/-- `uniformPerfectMatchingOptionPMF` assigns zero mass to invalid outputs `none`. -/
@[simp]
theorem uniformPerfectMatchingOptionPMF_none (I : _root_.SimpleGraph.FinGraph)
    (hpos : 0 < I.2.perfectMatchingCount) :
    uniformPerfectMatchingOptionPMF I hpos none = 0 := by
  simp [uniformPerfectMatchingOptionPMF, PMF.map_apply]

/-- Every valid perfect matching `M` receives uniform mass `(I.2.perfectMatchingCount)⁻¹`. -/
@[simp]
theorem uniformPerfectMatchingOptionPMF_some (I : _root_.SimpleGraph.FinGraph)
    (hpos : 0 < I.2.perfectMatchingCount) (M : perfectMatchings I.2) :
    uniformPerfectMatchingOptionPMF I hpos (some M) = (I.2.perfectMatchingCount : ℝ≥0∞)⁻¹ := by
  rw [uniformPerfectMatchingOptionPMF, PMF.map_apply, tsum_eq_single M]
  · simp [PMF.uniformFintype_apply]
  · intro N hN
    simp [hN.symm]

/-! ### Section 3: Unmarked Polynomial-Time Base Cases and Sharpness Obstructions -/

/-- Disjoint matching graph consisting of `m` independent edges `{2 i, 2 i + 1}` on `Fin (2 * m)`.
-/
abbrev disjointEdgesFinGraph (m : ℕ) : _root_.SimpleGraph.FinGraph :=
  ⟨2 * m,
    { Adj := fun i j ↦ i.1 / 2 = j.1 / 2 ∧ i ≠ j
      symm := ⟨fun _ _ ⟨hd, hne⟩ ↦ ⟨hd.symm, hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }⟩

private instance instDecidableRelDisjointEdges (m : ℕ) :
    DecidableRel (disjointEdgesFinGraph m).2.Adj := fun i j ↦
  inferInstanceAs (Decidable (i.1 / 2 = j.1 / 2 ∧ i ≠ j))

private lemma card_edgeFinset_disjointEdges (m : ℕ) :
    #(disjointEdgesFinGraph m).2.edgeFinset = m := by
  let G := (disjointEdgesFinGraph m).2
  have hdeg : ∀ v : Fin (2 * m), G.degree v = 1 := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    let mate : Fin (2 * m) :=
      ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by
        have hv := v.2
        split_ifs <;> omega⟩
    have huniq : G.neighborFinset v = {mate} := by
      ext w
      simp only [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      change (v.1 / 2 = w.1 / 2 ∧ v ≠ w) ↔ w = mate
      constructor
      · rintro ⟨hd, hne⟩
        have hne' : v.1 ≠ w.1 := fun h ↦ hne (Fin.ext h)
        apply Fin.ext
        dsimp only [mate]
        split_ifs <;> omega
      · rintro rfl
        dsimp only [mate]
        split_ifs with h0
        · exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨by omega, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    rw [huniq, Finset.card_singleton]
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    at hsum
  have hcard_eq : #G.edgeFinset = #(disjointEdgesFinGraph m).2.edgeFinset := by congr 1
  omega

private lemma edgeFinset_mem_perfectMatchings_disjointEdges (m : ℕ) :
    (disjointEdgesFinGraph m).2.edgeFinset ∈
      perfectMatchings (disjointEdgesFinGraph m).2 := by
  let G := (disjointEdgesFinGraph m).2
  have heven : Even (Fintype.card (Fin (2 * m))) := ⟨m, by simp [two_mul]⟩
  have hhalf : Fintype.card (Fin (2 * m)) / 2 = m := by simp [Nat.mul_div_right _ zero_lt_two]
  rw [PaperLib.SimpleGraph.mem_perfectMatchings_iff, hhalf]
  refine ⟨heven, _root_.SimpleGraph.isEdgeMatching_iff_card.mpr
    ⟨fun e he ↦ G.mem_edgeFinset.mp he, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
      card_edgeFinset_disjointEdges m⟩⟩
  rw [Finset.disjoint_left]
  intro (v : Fin (2 * m)) hv₁ hv₂
  let mate : Fin (2 * m) :=
    ⟨if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1, by
      have hv := v.2; split_ifs <;> omega⟩
  have hedge_eq : ∀ e ∈ G.edgeFinset, v ∈ e → e = s(v, mate) := by
    intro e he hve
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeFinset.mp he
    change a.1 / 2 = b.1 / 2 ∧ a ≠ b at hadj
    have hab_ne : a.1 ≠ b.1 := fun h ↦ hadj.2 (Fin.ext h)
    have hm : mate.1 = if v.1 % 2 = 0 then v.1 + 1 else v.1 - 1 := rfl
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · have hb : b = mate := Fin.ext (by rw [hm]; split_ifs <;> omega)
      rw [hb]
    · have ha : a = mate := Fin.ext (by rw [hm]; split_ifs <;> omega)
      rw [ha, Sym2.eq_swap]
  exact hne ((hedge_eq e₁ he₁ (Sym2.mem_toFinset.mp hv₁)).trans
    (hedge_eq e₂ he₂ (Sym2.mem_toFinset.mp hv₂)).symm)

/-- `disjointEdgesFinGraph m` is bipartite for every `m : ℕ`. -/
theorem isBipartite_disjointEdgesFinGraph (m : ℕ) :
    (disjointEdgesFinGraph m).2.IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {i : Fin (2 * m) | i.1 % 2 = 0})
    (t := {i : Fin (2 * m) | i.1 % 2 = 1}) ⟨?_, fun u v huv ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro i h0 h1
    change i.1 % 2 = 0 at h0
    change i.1 % 2 = 1 at h1
    omega
  · change u.1 / 2 = v.1 / 2 ∧ u ≠ v at huv
    have hneq : u.1 ≠ v.1 := fun heq ↦ huv.2 (Fin.ext heq)
    have hdiv := huv.1
    by_cases hu : u.1 % 2 = 0
    · exact Or.inl ⟨hu, by change v.1 % 2 = 1; omega⟩
    · exact Or.inr ⟨by change u.1 % 2 = 1; omega, by change v.1 % 2 = 0; omega⟩

/-- `disjointEdgesFinGraph m` has a unique perfect matching (`perfectMatchingCount = 1`). -/
theorem perfectMatchingCount_disjointEdgesFinGraph (m : ℕ) :
    (disjointEdgesFinGraph m).2.perfectMatchingCount = 1 := by
  have hhalf : Fintype.card (Fin (2 * m)) / 2 = m := by simp [Nat.mul_div_right _ zero_lt_two]
  have hsub :
      perfectMatchings (disjointEdgesFinGraph m).2 =
        {(disjointEdgesFinGraph m).2.edgeFinset} := by
    ext M
    rw [PaperLib.SimpleGraph.mem_perfectMatchings_iff, hhalf, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hM⟩
      obtain ⟨hs, _, hc⟩ := _root_.SimpleGraph.isEdgeMatching_iff_card.mp hM
      refine Finset.eq_of_subset_of_card_le
        (fun e he ↦ (disjointEdgesFinGraph m).2.mem_edgeFinset.mpr (hs e he)) ?_
      rw [hc, card_edgeFinset_disjointEdges m]
    · rintro rfl
      have hm := PaperLib.SimpleGraph.mem_perfectMatchings_iff.mp
        (edgeFinset_mem_perfectMatchings_disjointEdges m)
      rw [hhalf] at hm
      exact hm
  rw [← PaperLib.SimpleGraph.card_perfectMatchings, hsub, Finset.card_singleton]

/-- Deterministic `0`-coin sampler outputting the full edge finset of `I.2` as a
`PaperLib.SimpleGraph.FinEdgeSubset`. -/
@[expose]
noncomputable def disjointEdgesSampler :
    (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset :=
  fun p ↦
    let _ := Classical.decRel p.1.1.2.Adj
    ⟨p.1.1.1, p.1.1.2.edgeFinset⟩

/-- `disjointEdgesSampler` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_disjointEdgesSampler :
    ComputableInPolyTime
      (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
        (id : List Bool → List Bool))
      PaperLib.SimpleGraph.encodeFinEdgeBits disjointEdgesSampler := by
  have hI : ComputableInPolyTime
      (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
        (id : List Bool → List Bool))
      _root_.SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) :=
    (computableInPolyTime_fst (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
      (id : List Bool → List Bool)).comp
      (computableInPolyTime_fst _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
  rcases computableInPolyTime_iff.mp hI with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun p ↦ ?_ }⟩
  let _ := Classical.decRel p.1.1.2.Adj
  simpa [disjointEdgesSampler, PaperLib.SimpleGraph.encodeFinEdgeBits_edgeFinset p.1.1] using
    M.outputsFun p

/-- On every `disjointEdgesFinGraph m`, `disjointEdgesSampler` uses `0` random coins and achieves
exact statistical distance `0` (hence `≤ 1 / (2 * (k + 1))` for all `k`). -/
theorem statisticalDistance_disjointEdgesSampler (m k : ℕ) :
    let I := disjointEdgesFinGraph m
    let hpos : 0 < I.2.perfectMatchingCount := by
      rw [perfectMatchingCount_disjointEdgesFinGraph]
      exact zero_lt_one
    statisticalDistance (samplerOutputOptionPMF disjointEdgesSampler 0 I k)
      (uniformPerfectMatchingOptionPMF I hpos) = 0 := by
  intro I hpos
  rw [statisticalDistance_eq_zero_iff]
  have hedg_mem :
      (let _ := Classical.decRel I.2.Adj; I.2.edgeFinset) ∈ perfectMatchings I.2 := by
    convert edgeFinset_mem_perfectMatchings_disjointEdges m
  have hmem : ∀ M ∈ perfectMatchings I.2,
      M = (let _ := Classical.decRel I.2.Adj; I.2.edgeFinset) := by
    intro M hM
    have hcard : #(perfectMatchings I.2) = 1 := by
      rw [PaperLib.SimpleGraph.card_perfectMatchings, perfectMatchingCount_disjointEdgesFinGraph]
    obtain ⟨M₀, hsing⟩ := Finset.card_eq_one.mp hcard
    have hM0 : M₀ = (let _ := Classical.decRel I.2.Adj; I.2.edgeFinset) :=
      (Finset.mem_singleton.mp (hsing ▸ hedg_mem)).symm
    have hM1 : M ∈ ({M₀} : Finset (Finset (Sym2 (Fin (2 * m))))) := hsing ▸ hM
    exact (Finset.mem_singleton.mp hM1).trans hM0
  ext x
  rcases x with _ | ⟨M, hM⟩
  · rw [uniformPerfectMatchingOptionPMF_none, samplerOutputOptionPMF_apply]
    have hemp : (Finset.univ.filter fun coins : Fin 0 → Bool ↦
        projectToPerfectMatching I (disjointEdgesSampler ((I, k), List.ofFn coins)) = none) =
        ∅ := by
      ext coins
      simp [disjointEdgesSampler, projectToPerfectMatching_self I hedg_mem]
    rw [hemp]
    simp
  · rw [uniformPerfectMatchingOptionPMF_some, perfectMatchingCount_disjointEdgesFinGraph,
      samplerOutputOptionPMF_apply]
    have hMeq : M = (let _ := Classical.decRel I.2.Adj; I.2.edgeFinset) := hmem M hM
    have huniv : (Finset.univ.filter fun coins : Fin 0 → Bool ↦
        projectToPerfectMatching I (disjointEdgesSampler ((I, k), List.ofFn coins)) =
          some ⟨M, hM⟩) = Finset.univ := by
      ext coins
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change projectToPerfectMatching I ⟨I.1, _⟩ = some ⟨M, hM⟩
      rw [projectToPerfectMatching_self I hedg_mem]
      exact congrArg some (Subtype.ext hMeq.symm)
    rw [huniv]
    simp

/-- The balanced complete bipartite graph `K_{2, 2}` realized on `Fin 4` with parts `{0, 1}` and
`{2, 3}`. -/
abbrev completeBipartiteFinTwoFinGraph : _root_.SimpleGraph.FinGraph :=
  ⟨4,
    { Adj := fun i j ↦ (i.1 < 2 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 < 2)
      symm := ⟨fun _ _ h ↦ by omega⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }⟩

private instance instDecidableRelK22 :
    DecidableRel completeBipartiteFinTwoFinGraph.2.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.1 < 2 ∧ 2 ≤ j.1) ∨ (2 ≤ i.1 ∧ j.1 < 2)))

/-- `completeBipartiteFinTwoFinGraph` is bipartite. -/
theorem isBipartite_completeBipartiteFinTwoFinGraph :
    completeBipartiteFinTwoFinGraph.2.IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {i : Fin 4 | i.1 < 2}) (t := {i : Fin 4 | 2 ≤ i.1})
    ⟨?_, fun u v huv ↦ by simpa using huv⟩
  rw [Set.disjoint_left]
  intro i h1 h2
  change i.1 < 2 at h1
  change 2 ≤ i.1 at h2
  omega

/-- `completeBipartiteFinTwoFinGraph` (`K_{2, 2}`) has `2` perfect matchings. -/
theorem perfectMatchingCount_completeBipartiteFinTwoFinGraph :
    completeBipartiteFinTwoFinGraph.2.perfectMatchingCount = 2 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    { toFun := fun | .inl i => ⟨i.1, by omega⟩ | .inr j => ⟨j.1 + 2, by omega⟩
      invFun := fun i ↦ if h : i.1 < 2 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 2, by omega⟩
      left_inv := by
        rintro (a | b)
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let iso : completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteFinTwoFinGraph.2 :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [e] }
  have heven₁ : Even (Fintype.card (Fin 2 ⊕ Fin 2)) := ⟨2, by simp⟩
  have heven₂ : Even (Fintype.card (Fin 4)) := ⟨2, by simp⟩
  calc completeBipartiteFinTwoFinGraph.2.perfectMatchingCount
      = completeBipartiteFinTwoFinGraph.2.edgeMatchingCount 2 := by
        rw [_root_.SimpleGraph.perfectMatchingCount_of_even _ heven₂,
          show Fintype.card (Fin 4) / 2 = 2 by decide]
    _ = (completeBipartiteGraph (Fin 2) (Fin 2)).edgeMatchingCount 2 :=
        (iso.edgeMatchingCount_eq 2).symm
    _ = (completeBipartiteGraph (Fin 2) (Fin 2)).perfectMatchingCount := by
        rw [_root_.SimpleGraph.perfectMatchingCount_of_even _ heven₁,
          show Fintype.card (Fin 2 ⊕ Fin 2) / 2 = 2 by decide]
    _ = 2 := by rw [_root_.SimpleGraph.perfectMatchingCount_completeBipartiteGraph 2]; decide

/-- Single-coin exact uniform sampler on `K_{2, 2}` outputting `{s(0, 2), s(1, 3)}` on `true`
and `{s(0, 3), s(1, 2)}` on `false`. -/
@[expose]
def k22SingleCoinSampler :
    (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset :=
  fun p ↦
    if p.2.headD false then ⟨4, {s((0 : Fin 4), 2), s(1, 3)}⟩
    else ⟨4, {s((0 : Fin 4), 3), s(1, 2)}⟩

/-- `k22SingleCoinSampler` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_k22SingleCoinSampler :
    ComputableInPolyTime
      (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
        (id : List Bool → List Bool))
      PaperLib.SimpleGraph.encodeFinEdgeBits k22SingleCoinSampler := by
  let enc := encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
    (id : List Bool → List Bool)
  have hhead : ComputableInPolyTime enc encodeBool
      (fun p : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool ↦ p.2.headD false) :=
    (computableInPolyTime_snd (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
      (id : List Bool → List Bool)).comp computableInPolyTime_list_headD
  exact ComputableInPolyTime.ite hhead
    (computableInPolyTime_const enc PaperLib.SimpleGraph.encodeFinEdgeBits
      ⟨4, {s((0 : Fin 4), 2), s(1, 3)}⟩)
    (computableInPolyTime_const enc PaperLib.SimpleGraph.encodeFinEdgeBits
      ⟨4, {s((0 : Fin 4), 3), s(1, 2)}⟩)

/-- With `1` random coin, `k22SingleCoinSampler` achieves statistical distance `0` on `K_{2, 2}`.
-/
theorem statisticalDistance_k22SingleCoinSampler (k : ℕ) :
    let hpos : 0 < completeBipartiteFinTwoFinGraph.2.perfectMatchingCount := by
      rw [perfectMatchingCount_completeBipartiteFinTwoFinGraph]
      exact zero_lt_two
    statisticalDistance
      (samplerOutputOptionPMF k22SingleCoinSampler 1 completeBipartiteFinTwoFinGraph k)
      (uniformPerfectMatchingOptionPMF completeBipartiteFinTwoFinGraph hpos) = 0 := by
  intro hpos
  let M₀ : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 2), s(1, 3)}
  let M₁ : Finset (Sym2 (Fin 4)) := {s((0 : Fin 4), 3), s(1, 2)}
  have hM0 : M₀ ∈ perfectMatchings completeBipartiteFinTwoFinGraph.2 := by
    rw [PaperLib.SimpleGraph.mem_perfectMatchings_iff]
    refine ⟨⟨2, by simp⟩,
      _root_.SimpleGraph.isEdgeMatching_iff_card.mpr ⟨by decide, by decide, by decide⟩⟩
  have hM1 : M₁ ∈ perfectMatchings completeBipartiteFinTwoFinGraph.2 := by
    rw [PaperLib.SimpleGraph.mem_perfectMatchings_iff]
    refine ⟨⟨2, by simp⟩,
      _root_.SimpleGraph.isEdgeMatching_iff_card.mpr ⟨by decide, by decide, by decide⟩⟩
  have hM01 : M₀ ≠ M₁ := by decide
  have hpm_eq : perfectMatchings completeBipartiteFinTwoFinGraph.2 = {M₀, M₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun M hM ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> assumption
    · rw [Finset.card_pair hM01, PaperLib.SimpleGraph.card_perfectMatchings]
      exact perfectMatchingCount_completeBipartiteFinTwoFinGraph.le
  have hpm0 : projectToPerfectMatching completeBipartiteFinTwoFinGraph ⟨4, M₀⟩ =
      some ⟨M₀, hM0⟩ :=
    projectToPerfectMatching_self completeBipartiteFinTwoFinGraph hM0
  have hpm1 : projectToPerfectMatching completeBipartiteFinTwoFinGraph ⟨4, M₁⟩ =
      some ⟨M₁, hM1⟩ :=
    projectToPerfectMatching_self completeBipartiteFinTwoFinGraph hM1
  rw [statisticalDistance_eq_zero_iff]
  ext x
  rcases x with _ | ⟨M, hM⟩
  · rw [uniformPerfectMatchingOptionPMF_none, samplerOutputOptionPMF_apply]
    have hemp : (Finset.univ.filter fun coins : Fin 1 → Bool ↦
        projectToPerfectMatching completeBipartiteFinTwoFinGraph
          (k22SingleCoinSampler ((completeBipartiteFinTwoFinGraph, k), List.ofFn coins)) =
            none) = ∅ := by
      ext coins
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        k22SingleCoinSampler, List.ofFn_succ, List.headD_cons]
      cases hc : coins 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change ¬projectToPerfectMatching _ ⟨4, M₁⟩ = none
        rw [hpm1]; simp
      · simp only [↓reduceIte]
        change ¬projectToPerfectMatching _ ⟨4, M₀⟩ = none
        rw [hpm0]; simp
    rw [hemp]
    simp
  · rw [uniformPerfectMatchingOptionPMF_some, perfectMatchingCount_completeBipartiteFinTwoFinGraph,
      samplerOutputOptionPMF_apply]
    have hcases : M = M₀ ∨ M = M₁ := by
      have hm : M ∈ ({M₀, M₁} : Finset (Finset (Sym2 (Fin 4)))) := hpm_eq ▸ hM
      simpa using hm
    rcases hcases with rfl | rfl
    · have hfilt : (Finset.univ.filter fun coins : Fin 1 → Bool ↦
          projectToPerfectMatching completeBipartiteFinTwoFinGraph
            (k22SingleCoinSampler ((completeBipartiteFinTwoFinGraph, k), List.ofFn coins)) =
              some ⟨M₀, hM⟩) = {fun _ ↦ true} := by
        ext coins
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          k22SingleCoinSampler, List.ofFn_succ, List.headD_cons]
        constructor
        · intro h
          cases hc : coins 0
          · rw [hc] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            change projectToPerfectMatching _ ⟨4, M₁⟩ = _ at h
            rw [hpm1] at h
            exact absurd (congrArg Subtype.val (Option.some.inj h)) hM01.symm
          · ext i; fin_cases i; exact hc
        · rintro rfl
          simp only [↓reduceIte]
          exact hpm0
      rw [hfilt, Finset.card_singleton]
      norm_num
    · have hfilt : (Finset.univ.filter fun coins : Fin 1 → Bool ↦
          projectToPerfectMatching completeBipartiteFinTwoFinGraph
            (k22SingleCoinSampler ((completeBipartiteFinTwoFinGraph, k), List.ofFn coins)) =
              some ⟨M₁, hM⟩) = {fun _ ↦ false} := by
        ext coins
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          k22SingleCoinSampler, List.ofFn_succ, List.headD_cons]
        constructor
        · intro h
          cases hc : coins 0
          · ext i; fin_cases i; exact hc
          · rw [hc] at h
            simp only [↓reduceIte] at h
            change projectToPerfectMatching _ ⟨4, M₀⟩ = _ at h
            rw [hpm0] at h
            exact absurd (congrArg Subtype.val (Option.some.inj h)) hM01
        · rintro rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hpm1
      rw [hfilt, Finset.card_singleton]
      norm_num

/-- **Positive-matching-count sharpness**: `(⊥ : SimpleGraph (Fin 2))` is bipartite on an even
number of vertices yet has `perfectMatchingCount = 0`, so dropping `0 < perfectMatchingCount` leaves
no perfect matching to sample. -/
theorem bot_fin2_bipartite_zero_matchings :
    (⊥ : _root_.SimpleGraph (Fin 2)).IsBipartite ∧
      (⊥ : _root_.SimpleGraph (Fin 2)).perfectMatchingCount = 0 := by
  refine ⟨IsBipartiteWith.isBipartite (s := {0}) (t := {1})
      ⟨Set.disjoint_left.mpr (by simp), fun _ _ h ↦ h.elim⟩, ?_⟩
  rw [← PaperLib.SimpleGraph.card_perfectMatchings, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [PaperLib.SimpleGraph.mem_perfectMatchings_iff] at hM
  have hc : #M = 1 := by simpa using hM.2.2
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  have hadj := (_root_.SimpleGraph.isEdgeMatching_iff_card.mp hM.2).1 e he
  simp at hadj

/-- **Randomness sharpness**: no `0`-coin deterministic sampler `S` can achieve statistical
distance strictly less than `1 / 2` from uniform on `K_{2, 2}` (`completeBipartiteFinTwoFinGraph`),
so non-constant coin usage is essential in
`jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching`. -/
theorem not_exists_zeroCoin_almostUniform_k22
    (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset)
    (k : ℕ) :
    let hpos : 0 < completeBipartiteFinTwoFinGraph.2.perfectMatchingCount := by
      rw [perfectMatchingCount_completeBipartiteFinTwoFinGraph]
      exact zero_lt_two
    (1 / 2 : ℝ) ≤
      statisticalDistance
        (samplerOutputOptionPMF S 0 completeBipartiteFinTwoFinGraph k)
        (uniformPerfectMatchingOptionPMF completeBipartiteFinTwoFinGraph hpos) := by
  intro hpos
  let P := samplerOutputOptionPMF S 0 completeBipartiteFinTwoFinGraph k
  let U := uniformPerfectMatchingOptionPMF completeBipartiteFinTwoFinGraph hpos
  let c₀ : Fin 0 → Bool := Fin.elim0
  let a : Option (perfectMatchings completeBipartiteFinTwoFinGraph.2) :=
    projectToPerfectMatching completeBipartiteFinTwoFinGraph
      (S ((completeBipartiteFinTwoFinGraph, k), []))
  have hP : P = PMF.pure a := by
    ext x
    rw [show P = (PMF.uniformFintype (Fin 0 → Bool)).map fun coins ↦
        projectToPerfectMatching completeBipartiteFinTwoFinGraph
          (S ((completeBipartiteFinTwoFinGraph, k), List.ofFn coins)) from rfl,
      PMF.map_apply, tsum_eq_single c₀]
    · simp [PMF.uniformFintype_apply, a, PMF.pure_apply]
    · intro c hc
      exact absurd (Subsingleton.elim c c₀) hc
  have hU_le : ∀ x, (U x).toReal ≤ 1 / 2 := fun
    | none => by
      change (uniformPerfectMatchingOptionPMF completeBipartiteFinTwoFinGraph hpos none).toReal ≤ _
      rw [uniformPerfectMatchingOptionPMF_none]
      norm_num
    | some M => by
      change (uniformPerfectMatchingOptionPMF completeBipartiteFinTwoFinGraph hpos
        (some M)).toReal ≤ _
      rw [uniformPerfectMatchingOptionPMF_some,
        perfectMatchingCount_completeBipartiteFinTwoFinGraph]
      norm_num
  have hUa_le : (U a).toReal ≤ 1 / 2 := hU_le a
  have hdist := distinguishing_advantage_le_statisticalDistance P U
    (fun x ↦ PMF.pure (decide (x = a))) true
  have hbindP : (P.bind (fun x ↦ PMF.pure (decide (x = a))) true).toReal = 1 := by
    rw [hP, PMF.pure_bind]
    simp [PMF.pure_apply]
  have hbindU : (U.bind (fun x ↦ PMF.pure (decide (x = a))) true).toReal = (U a).toReal := by
    rw [PMF.bind_apply, tsum_eq_single a]
    · simp [PMF.pure_apply]
    · intro x hx
      simp [PMF.pure_apply, hx]
  rw [hbindP, hbindU] at hdist
  linarith [le_abs_self (1 - (U a).toReal)]

/-! ### Section 4: Jerrum–Sinclair–Vigoda Megatheorem and Corollaries -/

/-- **Jerrum–Sinclair–Vigoda Almost-Uniform Bipartite Perfect-Matching Sampler**
(M. Jerrum, A. Sinclair, and E. Vigoda, *A polynomial-time approximation algorithm for the
permanent of a matrix with nonnegative entries*, J. ACM **51** (2004), no. 4, 671–697,
DOI `10.1145/1008731.1008738`): there exist a polynomial coin bound `r` and a deterministic
polynomial-time multi-stack Turing machine `S` (running in time `poly(|V|^2, log(k + 1))` under
binary accuracy parameter `k`) that, given any bipartite graph `I : FinGraph` possessing at least
one perfect matching and `k : ℕ`, outputs a random edge subset whose projection onto
`Option (perfectMatchings I.2)` lies within statistical distance `1 / (2 * (k + 1))` (total
variation sum `≤ 1 / (k + 1)`) of the uniform distribution on `perfectMatchings I.2`. -/
megatheorem jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching :
    ∃ (r : Polynomial ℕ)
      (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset),
      ComputableInPolyTime
        (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
          (id : List Bool → List Bool))
        PaperLib.SimpleGraph.encodeFinEdgeBits S ∧
      ∀ (I : _root_.SimpleGraph.FinGraph) (k : ℕ), I.2.IsBipartite →
        ∀ (hpos : 0 < I.2.perfectMatchingCount),
          statisticalDistance
            (samplerOutputOptionPMF S
              (r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat
                (I, k)).length)
              I k)
            (uniformPerfectMatchingOptionPMF I hpos) ≤
              1 / (2 * ((k : ℝ) + 1))

/-- **Total-variation L1 corollary of Jerrum–Sinclair–Vigoda**: twice the statistical distance
(equivalently, the `L¹` probability mass sum `∑ x, |(P x).toReal - (U x).toReal|`) is at most
`1 / ((k : ℝ) + 1)`. -/
@[megatheorem_corollary]
theorem jerrumSinclairVigoda_two_mul_statisticalDistance_le :
    ∃ (r : Polynomial ℕ)
      (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset),
      ComputableInPolyTime
        (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
          (id : List Bool → List Bool))
        PaperLib.SimpleGraph.encodeFinEdgeBits S ∧
      ∀ (I : _root_.SimpleGraph.FinGraph) (k : ℕ) (_ : I.2.IsBipartite)
        (hpos : 0 < I.2.perfectMatchingCount),
        let P := samplerOutputOptionPMF S
          (r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat (I, k)).length)
          I k
        let U := uniformPerfectMatchingOptionPMF I hpos
        2 * statisticalDistance P U ≤ 1 / ((k : ℝ) + 1) ∧
          ∑ x : Option (perfectMatchings I.2), |(P x).toReal - (U x).toReal| ≤
            1 / ((k : ℝ) + 1) := by
  obtain ⟨r, S, hS, hdist⟩ := jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching
  refine ⟨r, S, hS, fun I k hbip hpos ↦ ?_⟩
  have hd := hdist I k hbip hpos
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * statisticalDistance
      (samplerOutputOptionPMF S
        (r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat (I, k)).length)
        I k)
      (uniformPerfectMatchingOptionPMF I hpos) ≤ 1 / ((k : ℝ) + 1) :=
    calc 2 * statisticalDistance _ _ ≤ 2 * (1 / (2 * ((k : ℝ) + 1))) := by linarith
      _ = 1 / ((k : ℝ) + 1) := by field_simp
  refine ⟨h2, ?_⟩
  rw [statisticalDistance_def] at h2
  linarith

/-- **Event probability lower bound from Jerrum–Sinclair–Vigoda**: for any property
`P : perfectMatchings I.2 → Prop`, the fraction of coin strings of length `m` on which the sampler
outputs a valid perfect matching satisfying `P` is at least
`#(Finset.univ.filter P) / I.2.perfectMatchingCount - 1 / (2 * (k + 1))`. -/
@[megatheorem_corollary]
theorem jerrumSinclairVigoda_event_prob_ge :
    ∃ (r : Polynomial ℕ)
      (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset),
      ComputableInPolyTime
        (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
          (id : List Bool → List Bool))
        PaperLib.SimpleGraph.encodeFinEdgeBits S ∧
      ∀ (I : _root_.SimpleGraph.FinGraph) (k : ℕ), I.2.IsBipartite → 0 < I.2.perfectMatchingCount →
        ∀ (P : perfectMatchings I.2 → Prop) [DecidablePred P],
          let m :=
            r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat (I, k)).length
          ((Finset.univ.filter P).card : ℝ) / (I.2.perfectMatchingCount : ℝ) -
              1 / (2 * ((k : ℝ) + 1)) ≤
            ((Finset.univ.filter fun coins : Fin m → Bool ↦
                ∃ M : perfectMatchings I.2,
                  projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = some M ∧
                    P M).card : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨r, S, hS, hdist⟩ := jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching
  refine ⟨r, S, hS, fun I k hbip hpos P _ ↦ ?_⟩
  dsimp only
  set m := r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat (I, k)).length
  let D : Option (perfectMatchings I.2) → PMF Bool := fun
    | some M => PMF.pure (decide (P M))
    | none => PMF.pure false
  have hadv := distinguishing_advantage_le_statisticalDistance
    (samplerOutputOptionPMF S m I k) (uniformPerfectMatchingOptionPMF I hpos) D true
  have hP_eval : ((samplerOutputOptionPMF S m I k).bind D true).toReal =
      ((Finset.univ.filter fun coins : Fin m → Bool ↦
          ∃ M : perfectMatchings I.2,
            projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = some M ∧
              P M).card : ℝ) / (2 : ℝ) ^ m := by
    rw [samplerOutputOptionPMF, PMF.bind_map, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
      (fun c _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hterm : ∀ coins : Fin m → Bool,
        ((PMF.uniformFintype (Fin m → Bool) coins) *
          D (projectToPerfectMatching I (S ((I, k), List.ofFn coins))) true).toReal =
        if ∃ M : perfectMatchings I.2,
            projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = some M ∧ P M then
          (1 : ℝ) / (2 : ℝ) ^ m
        else 0 := fun coins ↦ by
      rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      cases ho : projectToPerfectMatching I (S ((I, k), List.ofFn coins)) with
      | none => simp [D, PMF.pure_apply]
      | some M =>
        by_cases hPM : P M <;> simp [D, PMF.pure_apply, hPM]
    have hsum_eq : ∑ coins : Fin m → Bool,
        (if ∃ M : perfectMatchings I.2,
            projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = some M ∧ P M then
          (1 : ℝ) / (2 : ℝ) ^ m
        else 0) =
        ((Finset.univ.filter fun coins : Fin m → Bool ↦
            ∃ M : perfectMatchings I.2,
              projectToPerfectMatching I (S ((I, k), List.ofFn coins)) = some M ∧
                P M).card : ℝ) / (2 : ℝ) ^ m := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [← hsum_eq]
    exact Finset.sum_congr rfl fun coins _ ↦ hterm coins
  have hU_eval : ((uniformPerfectMatchingOptionPMF I hpos).bind D true).toReal =
      ((Finset.univ.filter P).card : ℝ) / (I.2.perfectMatchingCount : ℝ) := by
    have hne : Nonempty (perfectMatchings I.2) :=
      ((perfectMatchings_nonempty_iff_pos I.2).mpr hpos).coe_sort
    rw [uniformPerfectMatchingOptionPMF, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum
        (fun M _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    have hterm : ∀ M : perfectMatchings I.2,
        ((PMF.uniformFintype (perfectMatchings I.2) M) * (D (Option.some M) true)).toReal =
        if P M then (1 : ℝ) / (I.2.perfectMatchingCount : ℝ) else 0 := fun M ↦ by
      rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_coe,
        PaperLib.SimpleGraph.card_perfectMatchings]
      by_cases hPM : P M <;> simp [D, PMF.pure_apply, hPM]
    have hsum_eq : ∑ M : perfectMatchings I.2,
        (if P M then (1 : ℝ) / (I.2.perfectMatchingCount : ℝ) else 0) =
        ((Finset.univ.filter P).card : ℝ) / (I.2.perfectMatchingCount : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [← hsum_eq]
    exact Finset.sum_congr rfl fun M _ ↦ hterm M
  rw [hP_eval, hU_eval] at hadv
  linarith [(abs_sub_le_iff.mp hadv).2, hdist I k hbip hpos]

/-- **Universe-polymorphic Jerrum–Sinclair–Vigoda transfer**: for every finite bipartite simple
graph `G` on an arbitrary vertex type `V : Type u` with `0 < G.perfectMatchingCount`, every
`k : ℕ`, and every bijection `e : V ≃ Fin (Fintype.card V)`, running the polynomial-time sampler
on `G.map e.toEmbedding` and pulling back via `e` gives statistical distance at most
`1 / (2 * (k + 1))` from the uniform distribution on `Option (perfectMatchings G)`. -/
@[megatheorem_corollary]
theorem jerrumSinclairVigoda_bipartite_type_sampler.{u} :
    ∃ (r : Polynomial ℕ)
      (S : (_root_.SimpleGraph.FinGraph × ℕ) × List Bool → PaperLib.SimpleGraph.FinEdgeSubset),
      ComputableInPolyTime
        (encodeProdList (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat)
          (id : List Bool → List Bool))
        PaperLib.SimpleGraph.encodeFinEdgeBits S ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V),
        G.IsBipartite → (hpos : 0 < G.perfectMatchingCount) → ∀ (k : ℕ)
          (e : V ≃ Fin (Fintype.card V)),
          let G' : _root_.SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
          let I : _root_.SimpleGraph.FinGraph := ⟨Fintype.card V, G'⟩
          let iso : G ≃g G' := _root_.SimpleGraph.Iso.map e G
          let equivOpt : Option (perfectMatchings I.2) ≃ Option (perfectMatchings G) :=
            Equiv.optionCongr (PaperLib.SimpleGraph.Iso.perfectMatchingsEquiv iso).symm
          let m : ℕ :=
            r.eval (encodeProdList _root_.SimpleGraph.encodeFinGraph encodeBinaryNat (I, k)).length
          have _ : Nonempty (perfectMatchings G) :=
            ((perfectMatchings_nonempty_iff_pos G).mpr hpos).coe_sort
          statisticalDistance
            ((samplerOutputOptionPMF S m I k).map equivOpt)
            ((PMF.uniformFintype (perfectMatchings G)).map Option.some) ≤
              1 / (2 * ((k : ℝ) + 1)) := by
  obtain ⟨r, S, hS, hdist⟩ := jerrumSinclairVigoda_almostUniform_bipartite_perfectMatching
  refine ⟨r, S, hS, fun {V} _ _ G hbip hpos k e ↦ ?_⟩
  dsimp only
  let G' : _root_.SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let I : _root_.SimpleGraph.FinGraph := ⟨Fintype.card V, G'⟩
  let iso : G ≃g G' := _root_.SimpleGraph.Iso.map e G
  let equivOpt : Option (perfectMatchings I.2) ≃ Option (perfectMatchings G) :=
    Equiv.optionCongr (PaperLib.SimpleGraph.Iso.perfectMatchingsEquiv iso).symm
  have hbip' : I.2.IsBipartite := by
    obtain ⟨col⟩ := hbip
    exact ⟨col.comp iso.symm.toHom⟩
  have hpos' : 0 < I.2.perfectMatchingCount := by
    classical
    have hcard : Fintype.card V = Fintype.card (Fin (Fintype.card V)) :=
      (Fintype.card_fin (Fintype.card V)).symm
    have hc : I.2.perfectMatchingCount = G.perfectMatchingCount := by
      rw [_root_.SimpleGraph.perfectMatchingCount_def, _root_.SimpleGraph.perfectMatchingCount_def,
        hcard]
      split_ifs with heven
      · exact (iso.edgeMatchingCount_eq _).symm
      · rfl
    rwa [hc]
  have hmapU :
      (uniformPerfectMatchingOptionPMF I hpos').map equivOpt =
        have _ : Nonempty (perfectMatchings G) :=
          ((perfectMatchings_nonempty_iff_pos G).mpr hpos).coe_sort
        (PMF.uniformFintype (perfectMatchings G)).map Option.some := by
    have hneI : Nonempty (perfectMatchings I.2) :=
      ((perfectMatchings_nonempty_iff_pos I.2).mpr hpos').coe_sort
    have hneG : Nonempty (perfectMatchings G) :=
      ((perfectMatchings_nonempty_iff_pos G).mpr hpos).coe_sort
    rw [uniformPerfectMatchingOptionPMF, PMF.map_comp,
      show (equivOpt ∘ Option.some) =
          (Option.some ∘ (PaperLib.SimpleGraph.Iso.perfectMatchingsEquiv iso).symm) by
        ext x; rfl,
      ← PMF.map_comp,
      pmf_map_uniformFintype_equiv (PaperLib.SimpleGraph.Iso.perfectMatchingsEquiv iso).symm]
  have hbind_eq : ∀ (P : PMF (Option (perfectMatchings I.2))),
      P.map equivOpt = P.bind (fun x ↦ PMF.pure (equivOpt x)) := fun _ ↦ rfl
  rw [← hmapU, hbind_eq, hbind_eq]
  exact (statisticalDistance_bind_le _ _ _).trans (hdist I k hbip' hpos')

end PaperLib.Computability
