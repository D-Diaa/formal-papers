module

public import PaperLib.Combinatorics.HypergraphMatching.FractionalDuality
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dirac-Type Matching Thresholds, Extremal Barriers, Link Reduction, and Conjectures

This module develops extremal Dirac-type integral and fractional matching thresholds on
`TauCeti.UniformHypergraph`, space, clique, and parity barrier constructions, the fractional
link-reduction inequality, the exact $d = k - 1$ fractional codegree threshold, and the canonical
open Erdős and Dirac-type hypergraph matching conjectures.

## Main declarations

- `TauCeti.UniformHypergraph.integralDiracThreshold`,
  `TauCeti.UniformHypergraph.perfectMatchingThreshold`,
  `TauCeti.UniformHypergraph.fracDiracThreshold`,
  `TauCeti.UniformHypergraph.perfectFracMatchingThreshold`: Dirac-type thresholds $m_d^s(k, n)$,
  $m_d(k, n)$, $f_d^s(k, n)$, and $f_d(k, n)$, with dual `max + 1` characterizations and
  $f_d^s(k, n) \le m_d^{\lceil s \rceil}(k, n)$.
- `TauCeti.UniformHypergraph.spaceBarrierHypergraph`,
  `TauCeti.UniformHypergraph.cliqueBarrierHypergraph`,
  `TauCeti.UniformHypergraph.parityBarrierHypergraph`,
  `TauCeti.UniformHypergraph.paritySplitSet`: extremal space-barrier ($H_1(s)$), clique-barrier
  ($K_m^{(k)}$), and parity-barrier ($H_0(k, n)$) hypergraphs and exact $d$-degrees.
- `TauCeti.UniformHypergraph.perfectFracMatchingThreshold_le_fracDiracThreshold_zero`,
  `TauCeti.UniformHypergraph.perfectFracMatchingThreshold_pred_eq_ceil`: link reduction
  $f_d(k, n) \le f_0^{n/k}(k - d, n - d)$ and exact formula $f_{k-1}(k, n) = \lceil n / k \rceil$.
- `TauCeti.UniformHypergraph.ErdosMatchingConjectureFor`,
  `TauCeti.UniformHypergraph.ErdosMatchingConjecture`,
  `TauCeti.UniformHypergraph.FracErdosMatchingConjectureFor`,
  `TauCeti.UniformHypergraph.FracErdosMatchingConjecture`,
  `TauCeti.UniformHypergraph.DiracMatchingThresholdConjectureFor`,
  `TauCeti.UniformHypergraph.DiracMatchingThresholdConjecture`,
  `TauCeti.UniformHypergraph.FracDiracMatchingThresholdConjectureFor`,
  `TauCeti.UniformHypergraph.FracDiracMatchingThresholdConjecture`: canonical Layer-3 open
  conjectures.
-/

@[expose] public section

open Finset Filter
open scoped Topology Asymptotics

namespace TauCeti.UniformHypergraph

/-! ### 1. Relabelling invariance of matching invariants and $d$-degrees -/

section MapEquivInvariance

variable {k : ℕ} {U V : Type*}

/-- Relabelling along `φ : U ≃ V` preserves `IsMatching`. -/
theorem IsMatching.mapEquiv {H : UniformHypergraph k U} {M : Finset (Finset U)}
    (φ : U ≃ V) (hM : H.IsMatching M) :
    (H.mapEquiv φ).IsMatching (M.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding) := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rcases mem_map.mp he with ⟨f, hf, rfl⟩
    change f.map φ.toEmbedding ∈ (H.mapEquiv φ).edges
    exact map_mem_mapEquiv_edges_iff.mpr (hM.1 hf)
  · intro e₁ he₁ e₂ he₂ hne
    rcases mem_map.mp (mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases mem_map.mp (mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    have hfne : f₁ ≠ f₂ := fun hEq ↦ hne (congrArg _ hEq)
    have hdisj := hM.2 hf₁ hf₂ hfne
    change Disjoint (f₁.map φ.toEmbedding) (f₂.map φ.toEmbedding)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases mem_map.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases mem_map.mp hy₂ with ⟨x₂, hx₂, hφ⟩
    have hxEq := φ.injective hφ.symm
    exact Finset.disjoint_left.mp hdisj hx₁ (hxEq ▸ hx₂)

/-- Relabelling along `φ : U ≃ V` preserves `matchingNum`. -/
@[simp]
theorem matchingNum_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) :
    (H.mapEquiv φ).matchingNum = H.matchingNum := by
  apply le_antisymm
  · rcases (H.mapEquiv φ).exists_isMatching_card_eq_matchingNum with ⟨M, hM, hEq⟩
    rw [← hEq, ← card_map (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding]
    have hM' := hM.mapEquiv φ.symm
    have hback : (H.mapEquiv φ).mapEquiv φ.symm = H := by ext e; simp
    rw [hback] at hM'
    exact hM'.card_le_matchingNum
  · rcases H.exists_isMatching_card_eq_matchingNum with ⟨M, hM, hEq⟩
    rw [← hEq, ← card_map (Finset.mapEmbedding φ.toEmbedding).toEmbedding]
    exact (hM.mapEquiv φ).card_le_matchingNum

private lemma fracMatchingNum_le_mapEquiv [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (H : UniformHypergraph k U) :
    H.fracMatchingNum ≤ (H.mapEquiv φ).fracMatchingNum := by
  rcases H.exists_isFracMatching_eq_fracMatchingNum with ⟨w, hw, hw_eq⟩
  let w' : Finset V → ℝ := fun e ↦ w (e.map φ.symm.toEmbedding)
  have hw' : (H.mapEquiv φ).IsFracMatching w' := by
    refine ⟨fun e he ↦ hw.1 _ (mem_mapEquiv_edges_iff.mp he), fun b ↦ ?_⟩
    have hbij : ∑ e ∈ (H.mapEquiv φ).incEdges b, w' e =
        ∑ f ∈ H.incEdges (φ.symm b), w f := by
      refine sum_bij (fun e _ ↦ e.map φ.symm.toEmbedding) ?_ ?_ ?_ ?_
      · intro e he
        rcases mem_incEdges_iff.mp he with ⟨heH, hbe⟩
        exact mem_incEdges_iff.mpr ⟨mem_mapEquiv_edges_iff.mp heH, mem_map.mpr ⟨b, hbe, rfl⟩⟩
      · intro e₁ _ e₂ _ hEq
        have h := congrArg (Finset.map φ.toEmbedding) hEq
        simpa [Finset.map_map] using h
      · intro f hf
        rcases mem_incEdges_iff.mp hf with ⟨hfG, hbf⟩
        refine ⟨f.map φ.toEmbedding, mem_incEdges_iff.mpr ⟨map_mem_mapEquiv_edges_iff.mpr hfG,
          ?_⟩, by ext a; simp⟩
        exact mem_map.mpr ⟨φ.symm b, hbf, φ.apply_symm_apply b⟩
      · intro _ _; rfl
    rw [hbij]; exact hw.2 (φ.symm b)
  have hsize : (H.mapEquiv φ).fracMatchingSize w' = H.fracMatchingSize w := by
    rw [fracMatchingSize_def, fracMatchingSize_def, edges_mapEquiv, sum_map]
    refine sum_congr rfl fun f _ ↦ ?_
    change w ((f.map φ.toEmbedding).map φ.symm.toEmbedding) = w f
    congr 1; ext a; simp
  rw [← hw_eq, ← hsize]
  exact hw'.fracMatchingSize_le_fracMatchingNum

/-- Relabelling along `φ : U ≃ V` preserves `fracMatchingNum`. -/
@[simp]
theorem fracMatchingNum_mapEquiv [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (H : UniformHypergraph k U) :
    (H.mapEquiv φ).fracMatchingNum = H.fracMatchingNum := by
  apply le_antisymm
  · have h1 := fracMatchingNum_le_mapEquiv φ.symm (H.mapEquiv φ)
    have hback : (H.mapEquiv φ).mapEquiv φ.symm = H := by ext e; simp
    rwa [hback] at h1
  · exact fracMatchingNum_le_mapEquiv φ H

private lemma codegree_mapEquiv_apply [DecidableEq U] [DecidableEq V] (φ : U ≃ V)
    (H : UniformHypergraph k U) (S : Finset U) :
    (H.mapEquiv φ).codegree (S.map φ.toEmbedding) = H.codegree S := by
  simp only [codegree_def]
  refine card_bij (fun e _ ↦ e.map φ.symm.toEmbedding) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hSe⟩
    refine mem_filter.mpr ⟨mem_mapEquiv_edges_iff.mp heH, fun u hu ↦ ?_⟩
    exact mem_map.mpr ⟨φ u, hSe (mem_map.mpr ⟨u, hu, rfl⟩), φ.symm_apply_apply u⟩
  · intro e₁ _ e₂ _ hEq
    have h := congrArg (Finset.map φ.toEmbedding) hEq
    simpa [Finset.map_map] using h
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfH, hSf⟩
    refine ⟨f.map φ.toEmbedding, mem_filter.mpr ⟨map_mem_mapEquiv_edges_iff.mpr hfH, ?_⟩,
      by ext u; simp⟩
    exact map_subset_map.mpr hSf

/-- Relabelling along `φ : U ≃ V` preserves `minDDegree d`. -/
@[simp]
theorem minDDegree_mapEquiv [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (d : ℕ) (H : UniformHypergraph k U) :
    (H.mapEquiv φ).minDDegree d = H.minDDegree d := by
  by_cases hd : d ≤ Fintype.card U
  · have hdV : d ≤ Fintype.card V := by rwa [← Fintype.card_congr φ]
    apply le_antisymm
    · rcases H.exists_card_eq_and_codegree_eq_minDDegree hd with ⟨S, hS, hEq⟩
      rw [← hEq, ← H.codegree_mapEquiv_apply φ S]
      exact (H.mapEquiv φ).minDDegree_le_codegree (by simpa using hS)
    · rcases (H.mapEquiv φ).exists_card_eq_and_codegree_eq_minDDegree hdV with ⟨T, hT, hEq⟩
      let S := T.map φ.symm.toEmbedding
      have hTS : S.map φ.toEmbedding = T := by ext v; simp [S]
      rw [← hEq, ← hTS, H.codegree_mapEquiv_apply φ S]
      exact H.minDDegree_le_codegree (by simpa [S] using hT)
  · have hdV : ¬ d ≤ Fintype.card V := by rwa [← Fintype.card_congr φ]
    rw [minDDegree_eq_zero_of_not_le _ hdV, minDDegree_eq_zero_of_not_le _ hd]

/-- Every `d`-degree in a `k`-uniform hypergraph on `V` is at most `(|V| - d).choose (k - d)` when
`d ≤ k`, and at most `|V|.choose k` unconditionally. -/
theorem minDDegree_le_choose_univ [Fintype V] [DecidableEq V] (d : ℕ)
    (H : UniformHypergraph k V) :
    H.minDDegree d ≤ (Fintype.card V).choose k := by
  by_cases hd : d ≤ Fintype.card V
  · rcases H.exists_card_eq_and_codegree_eq_minDDegree hd with ⟨S, _, hEq⟩
    rw [← hEq, codegree_def]
    exact (card_filter_le _ _).trans H.card_edges_le
  · rw [minDDegree_eq_zero_of_not_le _ hd]
    exact Nat.zero_le _

/-- For `d ≤ k ≤ |V|`, every `d`-subset `S` has codegree at most `(|V| - d).choose (k - d)`. -/
theorem codegree_le_choose_sub [Fintype V] [DecidableEq V] (H : UniformHypergraph k V)
    {S : Finset V} {d : ℕ} (hS : #S = d) :
    H.codegree S ≤ (Fintype.card V - d).choose (k - d) := by
  rw [← H.card_edges_linkHypergraph S]
  have hcard_compl : Fintype.card {v : V // v ∉ S} = Fintype.card V - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS]
  have hle := (H.linkHypergraph S).card_edges_le
  rw [hcard_compl] at hle
  exact hle.trans_eq (by rw [hS])

end MapEquivInvariance

/-! ### 2. Dirac-type integral and fractional matching thresholds -/

section ThresholdDefs

/-- Integral Dirac-type threshold $m_d^s(k, n)$: the minimum `m : ℕ` such that every `k`-uniform
hypergraph `H` on `n` vertices with $\delta_d(H) \ge m$ satisfies $\nu(H) \ge s$. -/
noncomputable def integralDiracThreshold (d k n s : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ H : UniformHypergraph k (Fin n), m ≤ H.minDDegree d → s ≤ H.matchingNum}

lemma integralDiracThreshold_def (d k n s : ℕ) :
    integralDiracThreshold d k n s =
      sInf {m : ℕ | ∀ H : UniformHypergraph k (Fin n), m ≤ H.minDDegree d → s ≤ H.matchingNum} :=
  rfl

/-- Perfect-matching Dirac threshold $m_d(k, n) = m_d^{n / k}(k, n)$. -/
noncomputable def perfectMatchingThreshold (d k n : ℕ) : ℕ :=
  integralDiracThreshold d k n (n / k)

lemma perfectMatchingThreshold_def (d k n : ℕ) :
    perfectMatchingThreshold d k n = integralDiracThreshold d k n (n / k) := rfl

/-- Fractional Dirac-type threshold $f_d^s(k, n)$: the minimum `m : ℕ` such that every `k`-uniform
hypergraph `H` on `n` vertices with $\delta_d(H) \ge m$ satisfies $\nu^*(H) \ge s$. -/
noncomputable def fracDiracThreshold (d k n : ℕ) (s : ℝ) : ℕ :=
  sInf {m : ℕ | ∀ H : UniformHypergraph k (Fin n), m ≤ H.minDDegree d → s ≤ H.fracMatchingNum}

lemma fracDiracThreshold_def (d k n : ℕ) (s : ℝ) :
    fracDiracThreshold d k n s =
      sInf {m : ℕ | ∀ H : UniformHypergraph k (Fin n),
        m ≤ H.minDDegree d → s ≤ H.fracMatchingNum} := rfl

/-- Perfect-fractional-matching Dirac threshold $f_d(k, n) = f_d^{n / k}(k, n)$. -/
noncomputable def perfectFracMatchingThreshold (d k n : ℕ) : ℕ :=
  fracDiracThreshold d k n ((n : ℝ) / (k : ℝ))

lemma perfectFracMatchingThreshold_def (d k n : ℕ) :
    perfectFracMatchingThreshold d k n = fracDiracThreshold d k n ((n : ℝ) / (k : ℝ)) := rfl

private lemma nonempty_integralDiracThreshold_set (d k n s : ℕ) :
    {m : ℕ | ∀ H : UniformHypergraph k (Fin n),
      m ≤ H.minDDegree d → s ≤ H.matchingNum}.Nonempty := by
  refine ⟨n.choose k + 1, fun H hle ↦ ?_⟩
  have h1 := H.minDDegree_le_choose_univ d
  rw [Fintype.card_fin] at h1
  omega

private lemma nonempty_fracDiracThreshold_set (d k n : ℕ) (s : ℝ) :
    {m : ℕ | ∀ H : UniformHypergraph k (Fin n),
      m ≤ H.minDDegree d → s ≤ H.fracMatchingNum}.Nonempty := by
  refine ⟨n.choose k + 1, fun H hle ↦ ?_⟩
  have h1 := H.minDDegree_le_choose_univ d
  rw [Fintype.card_fin] at h1
  omega

/-- Universal threshold property of `integralDiracThreshold` over any finite vertex type `V` of
cardinality `n`. -/
theorem matchingNum_ge_of_integralDiracThreshold_le {V : Type*} [Fintype V] [DecidableEq V]
    {d k n s : ℕ} {H : UniformHypergraph k V} (hn : Fintype.card V = n)
    (hm : integralDiracThreshold d k n s ≤ H.minDDegree d) :
    s ≤ H.matchingNum := by
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hmem := Nat.sInf_mem (nonempty_integralDiracThreshold_set d k n s)
  have h1 := hmem (H.mapEquiv φ) (by rwa [minDDegree_mapEquiv])
  rwa [matchingNum_mapEquiv] at h1

/-- Universal threshold property of `fracDiracThreshold` over any finite vertex type `V` of
cardinality `n`. -/
theorem fracMatchingNum_ge_of_fracDiracThreshold_le {V : Type*} [Fintype V] [DecidableEq V]
    {d k n : ℕ} {s : ℝ} {H : UniformHypergraph k V} (hn : Fintype.card V = n)
    (hm : fracDiracThreshold d k n s ≤ H.minDDegree d) :
    s ≤ H.fracMatchingNum := by
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hn
  have hmem := Nat.sInf_mem (nonempty_fracDiracThreshold_set d k n s)
  have h1 := hmem (H.mapEquiv φ) (by rwa [minDDegree_mapEquiv])
  rwa [fracMatchingNum_mapEquiv] at h1

/-- Upper-bounding `integralDiracThreshold`: if every `H` on `Fin n` with `m ≤ H.minDDegree d` has
`s ≤ H.matchingNum`, then `integralDiracThreshold d k n s ≤ m`. -/
theorem integralDiracThreshold_le_of_forall {d k n s m : ℕ}
    (h : ∀ H : UniformHypergraph k (Fin n), m ≤ H.minDDegree d → s ≤ H.matchingNum) :
    integralDiracThreshold d k n s ≤ m :=
  Nat.sInf_le h

/-- Upper-bounding `fracDiracThreshold`: if every `H` on `Fin n` with `m ≤ H.minDDegree d` has
`s ≤ H.fracMatchingNum`, then `fracDiracThreshold d k n s ≤ m`. -/
theorem fracDiracThreshold_le_of_forall {d k n m : ℕ} {s : ℝ}
    (h : ∀ H : UniformHypergraph k (Fin n), m ≤ H.minDDegree d → s ≤ H.fracMatchingNum) :
    fracDiracThreshold d k n s ≤ m :=
  Nat.sInf_le h

/-- Lower-bounding `integralDiracThreshold`: if `H` on `Fin n` has `H.matchingNum < s`, then
`H.minDDegree d + 1 ≤ integralDiracThreshold d k n s`. -/
theorem succ_minDDegree_le_integralDiracThreshold {d k n s : ℕ}
    {H : UniformHypergraph k (Fin n)} (hH : H.matchingNum < s) :
    H.minDDegree d + 1 ≤ integralDiracThreshold d k n s := by
  by_contra hlt
  have hle : integralDiracThreshold d k n s ≤ H.minDDegree d := by omega
  have hge := matchingNum_ge_of_integralDiracThreshold_le (Fintype.card_fin n) hle
  omega

/-- Lower-bounding `fracDiracThreshold`: if `H` on `Fin n` has `H.fracMatchingNum < s`, then
`H.minDDegree d + 1 ≤ fracDiracThreshold d k n s`. -/
theorem succ_minDDegree_le_fracDiracThreshold {d k n : ℕ} {s : ℝ}
    {H : UniformHypergraph k (Fin n)} (hH : H.fracMatchingNum < s) :
    H.minDDegree d + 1 ≤ fracDiracThreshold d k n s := by
  by_contra hlt
  have hle : fracDiracThreshold d k n s ≤ H.minDDegree d := by omega
  have hge := fracMatchingNum_ge_of_fracDiracThreshold_le (Fintype.card_fin n) hle
  linarith

@[simp]
theorem integralDiracThreshold_zero (d k n : ℕ) :
    integralDiracThreshold d k n 0 = 0 :=
  Nat.eq_zero_of_le_zero (integralDiracThreshold_le_of_forall fun _ _ ↦ Nat.zero_le _)

/-- For `s ≤ 0`, `fracDiracThreshold d k n s` vanishes. -/
theorem fracDiracThreshold_of_nonpos (d k n : ℕ) {s : ℝ} (hs : s ≤ 0) :
    fracDiracThreshold d k n s = 0 :=
  Nat.eq_zero_of_le_zero
    (fracDiracThreshold_le_of_forall fun H _ ↦ hs.trans H.fracMatchingNum_nonneg)

@[simp]
theorem matchingNum_empty_eq_zero (k : ℕ) (V : Type*) :
    (empty k V).matchingNum = 0 := by
  rcases (empty k V).exists_isMatching_card_eq_matchingNum with ⟨M, hM, hEq⟩
  have hMe : M = ∅ := subset_empty.mp (by simpa [edges_empty] using hM.1)
  simp [← hEq, hMe]

@[simp]
theorem fracMatchingNum_empty_eq_zero (k : ℕ) (V : Type*) [DecidableEq V] :
    (empty k V).fracMatchingNum = 0 := by
  rcases (empty k V).exists_isFracMatching_eq_fracMatchingNum with ⟨w, _, hEq⟩
  rw [← hEq, fracMatchingSize_def, edges_empty, sum_empty]

/-- Dual characterization of `integralDiracThreshold`: for `1 ≤ s`,
$m_d^s(k, n) = 1 + \max \{ \delta_d(H) : |V(H)| = n \text{ and } \nu(H) \le s - 1 \}$. -/
theorem integralDiracThreshold_eq_succ_sSup (d k n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    integralDiracThreshold d k n s =
      sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.matchingNum ≤ s - 1 ∧ H.minDDegree d = m} +
        1 := by
  let S := {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.matchingNum ≤ s - 1 ∧ H.minDDegree d = m}
  have hSne : S.Nonempty := ⟨(empty k (Fin n)).minDDegree d, empty k (Fin n), by simp, rfl⟩
  have hSbdd : BddAbove S := ⟨n.choose k, by
    rintro _ ⟨H, _, rfl⟩
    simpa [Fintype.card_fin] using H.minDDegree_le_choose_univ d⟩
  apply le_antisymm
  · refine integralDiracThreshold_le_of_forall fun H hle ↦ ?_
    by_contra hlt
    have hmem : H.minDDegree d ∈ S := ⟨H, by omega, rfl⟩
    have hsup := le_csSup hSbdd hmem
    dsimp only [S] at hsup
    omega
  · rcases Nat.sSup_mem hSne hSbdd with ⟨H, hH, hEq⟩
    rw [← hEq]
    exact succ_minDDegree_le_integralDiracThreshold (by omega)

/-- Dual characterization of `fracDiracThreshold`: for `0 < s`,
$f_d^s(k, n) = 1 + \max \{ \delta_d(H) : |V(H)| = n \text{ and } \nu^*(H) < s \}$. -/
theorem fracDiracThreshold_eq_succ_sSup (d k n : ℕ) {s : ℝ} (hs : 0 < s) :
    fracDiracThreshold d k n s =
      sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.fracMatchingNum < s ∧ H.minDDegree d = m} +
        1 := by
  let S := {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.fracMatchingNum < s ∧ H.minDDegree d = m}
  have hSne : S.Nonempty := ⟨(empty k (Fin n)).minDDegree d, empty k (Fin n), by simpa, rfl⟩
  have hSbdd : BddAbove S := ⟨n.choose k, by
    rintro _ ⟨H, _, rfl⟩
    simpa [Fintype.card_fin] using H.minDDegree_le_choose_univ d⟩
  apply le_antisymm
  · refine fracDiracThreshold_le_of_forall fun H hle ↦ ?_
    by_contra hlt
    push Not at hlt
    have hmem : H.minDDegree d ∈ S := ⟨H, hlt, rfl⟩
    have hsup := le_csSup hSbdd hmem
    dsimp only [S] at hsup
    omega
  · rcases Nat.sSup_mem hSne hSbdd with ⟨H, hH, hEq⟩
    rw [← hEq]
    exact succ_minDDegree_le_fracDiracThreshold hH

/-- Monotonicity of `fracDiracThreshold` in the target matching size `s`. -/
theorem fracDiracThreshold_mono (d k n : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    fracDiracThreshold d k n s₁ ≤ fracDiracThreshold d k n s₂ := by
  refine fracDiracThreshold_le_of_forall fun H hle ↦ ?_
  exact hs.trans (fracMatchingNum_ge_of_fracDiracThreshold_le (Fintype.card_fin n) hle)

/-- Fractional Dirac thresholds never exceed integral Dirac thresholds at the rounded target:
$f_d^s(k, n) \le m_d^{\lceil s \rceil}(k, n)$. -/
theorem fracDiracThreshold_le_integralDiracThreshold_ceil (d k n : ℕ) (s : ℝ) :
    fracDiracThreshold d k n s ≤ integralDiracThreshold d k n ⌈s⌉₊ := by
  refine fracDiracThreshold_le_of_forall fun H hle ↦ ?_
  have h1 : ⌈s⌉₊ ≤ H.matchingNum :=
    matchingNum_ge_of_integralDiracThreshold_le (Fintype.card_fin n) hle
  calc s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
    _ ≤ (H.matchingNum : ℝ) := by exact_mod_cast h1
    _ ≤ H.fracMatchingNum := H.matchingNum_le_fracMatchingNum

end ThresholdDefs

/-! ### 3. Space, clique, and parity barrier constructions -/

section ExtremalBarriers

/-- Space-barrier `k`-graph $H_1(t + 1) = K_n^{(k)} - K_{n - t}^{(k)}$ on `Fin n`, whose edges are
all `k`-subsets intersecting `{i : Fin n | i.1 < t}`. -/
def spaceBarrierHypergraph (k n t : ℕ) : UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
    (e ∩ univ.filter (fun i : Fin n ↦ i.1 < t)).Nonempty
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- For `1 ≤ k` and `t ≤ n`, `spaceBarrierHypergraph k n t` has fractional matching number at most
`t` (and integral matching number at most `t`). -/
theorem fracMatchingNum_spaceBarrierHypergraph_le {k n t : ℕ} (hk : 1 ≤ k) (htn : t ≤ n) :
    (spaceBarrierHypergraph k n t).fracMatchingNum ≤ (t : ℝ) := by
  let T : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < t
  have hcov : (spaceBarrierHypergraph k n t).IsVertexCover T := fun e he ↦
    (mem_filter.mp he).2
  have hcardT : #T = t := by
    have hbij : #T = #(range t) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hmt : m < t := mem_range.mp hm
      exact ⟨⟨m, hmt.trans_le htn⟩, mem_filter.mpr ⟨mem_univ _, hmt⟩, rfl⟩
    rw [hbij, card_range]
  rw [(spaceBarrierHypergraph k n t).fracMatchingNum_eq_fracVertexCoverNum hk]
  exact ((spaceBarrierHypergraph k n t).fracVertexCoverNum_le_vertexCoverNum hk).trans
    (by exact_mod_cast (hcov.vertexCoverNum_le.trans_eq hcardT))


private lemma codegree_spaceBarrierHypergraph_eq_of_disjoint {d k n t : ℕ} (hdk : d < k)
    {S : Finset (Fin n)} (hS : #S = d)
    (hdisj : Disjoint S (univ.filter fun i : Fin n ↦ i.1 < t)) (htd : t + d ≤ n) :
    (spaceBarrierHypergraph k n t).codegree S =
      (n - d).choose (k - d) - (n - d - t).choose (k - d) := by
  let A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < t
  have hcardA : #A = t := by
    have hbij : #A = #(range t) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ?_
      have hmt : m < t := mem_range.mp hm
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hmt⟩, rfl⟩
    rw [hbij, card_range]
  rw [codegree_def]
  let AllSup := ((univ : Finset (Fin n)).powersetCard k).filter (S ⊆ ·)
  let MissSup := AllSup.filter fun e ↦ ¬ (e ∩ A).Nonempty
  have hsub : (spaceBarrierHypergraph k n t).edges.filter (S ⊆ ·) = AllSup \ MissSup := by
    ext e
    rw [Finset.mem_sdiff]
    change e ∈ (spaceBarrierHypergraph k n t).edges.filter (S ⊆ ·) ↔
      e ∈ ((univ : Finset (Fin n)).powersetCard k).filter (S ⊆ ·) ∧
        e ∉ (((univ : Finset (Fin n)).powersetCard k).filter (S ⊆ ·)).filter
          (fun f ↦ ¬ (f ∩ A).Nonempty)
    simp only [spaceBarrierHypergraph, mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  have hMiss_sub : MissSup ⊆ AllSup := filter_subset _ _
  have hAll_card : #AllSup = (n - d).choose (k - d) := by
    have hbij : #AllSup = #(((univ : Finset (Fin n)) \ S).powersetCard (k - d)) := by
      refine card_bij (fun e _ ↦ e \ S)
        (fun e he ↦ mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, by
          rw [card_sdiff_of_subset (mem_filter.mp he).2,
            (mem_powersetCard.mp (mem_filter.mp he).1).2, hS]⟩)
        (fun e₁ he₁ e₂ he₂ hEq ↦ by
          rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
            ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq])
        fun T hT ↦ ?_
      rcases mem_powersetCard.mp hT with ⟨hTu, hTc⟩
      have hdT : Disjoint T S := disjoint_of_subset_left hTu sdiff_disjoint
      exact ⟨T ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_union_of_disjoint hdT, hTc, hS]; omega⟩, subset_union_right⟩,
        union_sdiff_cancel_right hdT⟩
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, hS]
  have hMiss_card : #MissSup = (n - d - t).choose (k - d) := by
    have hbij : #MissSup =
        #(((univ : Finset (Fin n)) \ (S ∪ A)).powersetCard (k - d)) := by
      refine card_bij (fun e _ ↦ e \ S) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heAll, hno⟩
        rcases mem_filter.mp heAll with ⟨hek, hSe⟩
        refine mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
          rw [card_sdiff_of_subset hSe, (mem_powersetCard.mp hek).2, hS]⟩
        rcases mem_sdiff.mp hx with ⟨hxe, hxS⟩
        exact mem_sdiff.mpr ⟨mem_univ x, fun hxSA ↦ by
          rcases mem_union.mp hxSA with h1 | h2
          · exact hxS h1
          · exact hno ⟨x, mem_inter.mpr ⟨hxe, h2⟩⟩⟩
      · intro e₁ he₁ e₂ he₂ hEq
        rw [← sdiff_union_of_subset (mem_filter.mp (mem_filter.mp he₁).1).2,
          ← sdiff_union_of_subset (mem_filter.mp (mem_filter.mp he₂).1).2, hEq]
      · intro T hT
        rcases mem_powersetCard.mp hT with ⟨hTu, hTc⟩
        have hdTS : Disjoint T S := disjoint_of_subset_left hTu
          (disjoint_of_subset_right subset_union_left sdiff_disjoint)
        have hdTA : Disjoint T A := disjoint_of_subset_left hTu
          (disjoint_of_subset_right subset_union_right sdiff_disjoint)
        refine ⟨T ∪ S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨subset_univ _, by rw [card_union_of_disjoint hdTS, hTc, hS]; omega⟩,
          subset_union_right⟩, ?_⟩, union_sdiff_cancel_right hdTS⟩
        rintro ⟨x, hx⟩
        rcases mem_inter.mp hx with ⟨hxTS, hxA⟩
        rcases mem_union.mp hxTS with hxT | hxS
        · exact Finset.disjoint_left.mp hdTA hxT hxA
        · exact Finset.disjoint_left.mp hdisj hxS hxA
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_union_of_disjoint hdisj, hS, hcardA]
    have hsub_eq : n - (d + t) = n - d - t := by omega
    rw [hsub_eq]
  rw [hsub, card_sdiff_of_subset hMiss_sub, hAll_card, hMiss_card]

/-- Exact minimum $d$-degree of `spaceBarrierHypergraph k n t`: for `d < k` and `t + d ≤ n`,
$\delta_d(H_1(t + 1)) = \binom{n - d}{k - d} - \binom{n - d - t}{k - d}$. -/
theorem minDDegree_spaceBarrierHypergraph {d k n t : ℕ} (hdk : d < k) (htd : t + d ≤ n) :
    (spaceBarrierHypergraph k n t).minDDegree d =
      (n - d).choose (k - d) - (n - d - t).choose (k - d) := by
  let A : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < t
  have hd_le : d ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  apply le_antisymm
  · let D₀ : Finset (Fin n) := univ.filter fun i : Fin n ↦ t ≤ i.1 ∧ i.1 < t + d
    have hD₀_card : #D₀ = d := by
      have hbij : #D₀ = #(range d) := by
        refine card_bij (fun i _ ↦ i.1 - t)
          (fun i hi ↦ mem_range.mpr (by have := (mem_filter.mp hi).2; omega))
          (fun i₁ hi₁ i₂ hi₂ hEq ↦ Fin.ext (by
            have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
          fun m hm ↦ ?_
        have hmd : m < d := mem_range.mp hm
        exact ⟨⟨t + m, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
      rw [hbij, card_range]
    have hdisj : Disjoint D₀ A := by
      rw [Finset.disjoint_left]
      intro i hiD hiA
      have h1 := (mem_filter.mp hiD).2; have h2 := (mem_filter.mp hiA).2; omega
    exact ((spaceBarrierHypergraph k n t).minDDegree_le_codegree hD₀_card).trans
      (le_of_eq (codegree_spaceBarrierHypergraph_eq_of_disjoint hdk hD₀_card hdisj htd))
  · rw [le_minDDegree_iff hd_le]
    intro S hS
    by_cases hinter : (S ∩ A).Nonempty
    · rw [codegree_def]
      have hEq : (spaceBarrierHypergraph k n t).edges.filter (S ⊆ ·) =
          ((univ : Finset (Fin n)).powersetCard k).filter (S ⊆ ·) := by
        ext e
        simp only [spaceBarrierHypergraph, mem_filter]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
        rcases hinter with ⟨x, hx⟩
        exact ⟨x, mem_inter.mpr ⟨h.2 (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩⟩
      rw [hEq]
      have hbij : #(((univ : Finset (Fin n)).powersetCard k).filter (S ⊆ ·)) =
          #(((univ : Finset (Fin n)) \ S).powersetCard (k - d)) := by
        refine card_bij (fun e _ ↦ e \ S)
          (fun e he ↦ mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, by
            rw [card_sdiff_of_subset (mem_filter.mp he).2,
              (mem_powersetCard.mp (mem_filter.mp he).1).2, hS]⟩)
          (fun e₁ he₁ e₂ he₂ hEq' ↦ by
            rw [← sdiff_union_of_subset (mem_filter.mp he₁).2,
              ← sdiff_union_of_subset (mem_filter.mp he₂).2, hEq'])
          fun T hT ↦ ?_
        rcases mem_powersetCard.mp hT with ⟨hTu, hTc⟩
        have hdT : Disjoint T S := disjoint_of_subset_left hTu sdiff_disjoint
        exact ⟨T ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_union_of_disjoint hdT, hTc, hS]; omega⟩, subset_union_right⟩,
          union_sdiff_cancel_right hdT⟩
      rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin, hS]
      exact Nat.sub_le _ _
    · have hdisjSA : Disjoint S A :=
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)
      exact le_of_eq (codegree_spaceBarrierHypergraph_eq_of_disjoint hdk hS hdisjSA htd).symm

/-- Space-barrier lower bound on the perfect fractional matching threshold:
$f_d(k, n) \ge \delta_d(H_1(\lceil n / k \rceil)) + 1$ for `0 ≤ d < k ≤ n`. -/
theorem spaceBarrier_succ_le_perfectFracMatchingThreshold {d k n : ℕ}
    (hdk : d < k) (hkn : k ≤ n) :
    (spaceBarrierHypergraph k n (⌈(n : ℝ) / (k : ℝ)⌉₊ - 1)).minDDegree d + 1 ≤
      perfectFracMatchingThreshold d k n := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdiv_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < n)) hk_pos
  have hceil_pos : 1 ≤ ⌈(n : ℝ) / (k : ℝ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
  have hceil_le : ⌈(n : ℝ) / (k : ℝ)⌉₊ - 1 ≤ n := by
    have h1 : (n : ℝ) / (k : ℝ) ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hk1)
    have h2 : ⌈(n : ℝ) / (k : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr h1
    omega
  refine succ_minDDegree_le_fracDiracThreshold ?_
  calc (spaceBarrierHypergraph k n (⌈(n : ℝ) / (k : ℝ)⌉₊ - 1)).fracMatchingNum
      ≤ ((⌈(n : ℝ) / (k : ℝ)⌉₊ - 1 : ℕ) : ℝ) :=
        fracMatchingNum_spaceBarrierHypergraph_le hk1 hceil_le
    _ < (n : ℝ) / (k : ℝ) := by
        have hlt : ((⌈(n : ℝ) / (k : ℝ)⌉₊ - 1 : ℕ) : ℝ) < (n : ℝ) / (k : ℝ) := by
          rw [Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
          exact Nat.ceil_lt_add_one hdiv_pos.le
        exact hlt

/-- Clique-barrier `k`-graph $K_m^{(k)}$ supported on the first `m` vertices of `Fin n`. -/
def cliqueBarrierHypergraph (k n m : ℕ) : UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).filter fun i ↦ i.1 < m).powersetCard k
  edge_card _ he := (mem_powersetCard.mp he).2

/-- For `m ≤ n`, `cliqueBarrierHypergraph k n m` has exactly `m.choose k` edges. -/
theorem card_edges_cliqueBarrierHypergraph {k n m : ℕ} (hmn : m ≤ n) :
    #(cliqueBarrierHypergraph k n m).edges = m.choose k := by
  simp only [cliqueBarrierHypergraph, card_powersetCard]
  have hcard : #(univ.filter fun i : Fin n ↦ i.1 < m) = m := by
    have hbij : #(univ.filter fun i : Fin n ↦ i.1 < m) = #(range m) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_
      have hjm : j < m := mem_range.mp hj
      exact ⟨⟨j, hjm.trans_le hmn⟩, mem_filter.mpr ⟨mem_univ _, hjm⟩, rfl⟩
    rw [hbij, card_range]
  rw [hcard]

/-- For `1 ≤ k` and `m ≤ n`, `(cliqueBarrierHypergraph k n m).fracMatchingNum ≤ m / k`. -/
theorem fracMatchingNum_cliqueBarrierHypergraph_le {k n m : ℕ} (hk : 1 ≤ k) (hmn : m ≤ n) :
    (cliqueBarrierHypergraph k n m).fracMatchingNum ≤ (m : ℝ) / (k : ℝ) := by
  rcases (cliqueBarrierHypergraph k n m).exists_isFracMatching_eq_fracMatchingNum with
    ⟨w, hw, hw_eq⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← hw_eq, le_div_iff₀ hk_pos, mul_comm, fracMatchingSize_def, mul_sum]
  let A : Finset (Fin n) := univ.filter fun i ↦ i.1 < m
  have hcardA : #A = m := by
    have hbij : #A = #(range m) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_
      have hjm : j < m := mem_range.mp hj
      exact ⟨⟨j, hjm.trans_le hmn⟩, mem_filter.mpr ⟨mem_univ _, hjm⟩, rfl⟩
    rw [hbij, card_range]
  have hlhs : ∑ e ∈ (cliqueBarrierHypergraph k n m).edges, (k : ℝ) * w e =
      ∑ v ∈ A, ∑ e ∈ (cliqueBarrierHypergraph k n m).incEdges v, w e := by
    have h1 : ∀ e ∈ (cliqueBarrierHypergraph k n m).edges,
        (k : ℝ) * w e = ∑ v ∈ A, if v ∈ e then w e else 0 := fun e he ↦ by
      rcases mem_powersetCard.mp he with ⟨heA, hek⟩
      rw [sum_ite_mem, inter_eq_right.mpr heA, sum_const, nsmul_eq_mul, hek]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [incEdges_def, sum_filter]
  rw [hlhs]
  calc ∑ v ∈ A, ∑ e ∈ (cliqueBarrierHypergraph k n m).incEdges v, w e
      ≤ ∑ _v ∈ A, (1 : ℝ) := sum_le_sum fun v _ ↦ hw.2 v
    _ = (m : ℝ) := by rw [sum_const, hcardA, nsmul_eq_mul, mul_one]

/-- Parity-barrier `k`-graph $H_0(k, n, A)$ on `Fin n`, whose edges are all `k`-subsets intersecting
`A` in an odd number of vertices. -/
def parityBarrierHypergraph (k n : ℕ) (A : Finset (Fin n)) : UniformHypergraph k (Fin n) where
  edges := ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦ Odd #(e ∩ A)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- When `1 ≤ k`, `k ∣ n`, and `#A % 2 ≠ (n / k) % 2`, `parityBarrierHypergraph k n A` has no
perfect matching (`matchingNum < n / k`). -/
theorem matchingNum_parityBarrierHypergraph_lt {k n : ℕ} {A : Finset (Fin n)}
    (hk : 1 ≤ k) (hdvd : k ∣ n) (hpar : #A % 2 ≠ (n / k) % 2) :
    (parityBarrierHypergraph k n A).matchingNum < n / k := by
  by_contra hge
  push Not at hge
  have hex := (exists_isPerfectMatching_iff_div_le_matchingNum
    (H := parityBarrierHypergraph k n A) hk
    (by simpa [Fintype.card_fin] using hdvd)).mpr (by simpa [Fintype.card_fin] using hge)
  rcases hex with ⟨M, hM⟩
  have hMdef : (parityBarrierHypergraph k n A).IsMatching M ∧ matchingVerts M = univ := by
    rwa [← isPerfectMatching_def]
  have hpart : #A = ∑ e ∈ M, #(e ∩ A) := by
    have hA : A = M.biUnion (fun e ↦ e ∩ A) := by
      ext x
      simp only [mem_biUnion]
      refine ⟨fun hxA ↦ ?_, fun ⟨e, _, hxeA⟩ ↦ (mem_inter.mp hxeA).2⟩
      have hxu : x ∈ matchingVerts M := by rw [hMdef.2]; exact mem_univ x
      rcases mem_matchingVerts_iff.mp hxu with ⟨e, heM, hxe⟩
      exact ⟨e, heM, mem_inter.mpr ⟨hxe, hxA⟩⟩
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e ↦ e ∩ A) :=
      fun e₁ he₁ e₂ he₂ hne ↦ (hMdef.1.2 he₁ he₂ hne).mono inter_subset_left inter_subset_left
    conv_lhs => rw [hA]
    exact card_biUnion hdisj
  have hmod : (∑ e ∈ M, #(e ∩ A)) % 2 = #M % 2 := by
    rw [Finset.sum_nat_mod]
    have h1 : ∑ e ∈ M, (#(e ∩ A) % 2) = ∑ _e ∈ M, 1 :=
      sum_congr rfl fun e he ↦ Nat.odd_iff.mp (mem_filter.mp (hMdef.1.1 he)).2
    rw [h1, sum_const, smul_eq_mul, mul_one]
  have hMcard : #M = n / k := by
    have h := (isPerfectMatching_iff_card_mul_eq.mp hM).2
    rw [Fintype.card_fin] at h
    exact (Nat.div_eq_of_eq_mul_left (by omega) h.symm).symm
  omega

/-- Canonical balanced split size for $H_0(k, n)$ satisfying `|2 * a - n| ≤ 2` and
`a % 2 ≠ (n / k) % 2`. -/
def paritySplitSize (k n : ℕ) : ℕ :=
  if (n / 2) % 2 ≠ (n / k) % 2 then n / 2
  else if n % 2 = 0 then n / 2 - 1 else n / 2 + 1

/-- Canonical balanced vertex subset $A \subseteq \mathrm{Fin}\, n$ for $H_0(k, n)$. -/
def paritySplitSet (k n : ℕ) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ i.1 < paritySplitSize k n

/-- Cardinality, balanced-split bound, and parity mismatch of `paritySplitSet k n` (`2 ≤ n`). -/
theorem paritySplitSet_props {k n : ℕ} (hn : 2 ≤ n) :
    #(paritySplitSet k n) = paritySplitSize k n ∧
      paritySplitSize k n ≤ n ∧
      |(2 * (paritySplitSize k n : ℤ)) - (n : ℤ)| ≤ 2 ∧
      #(paritySplitSet k n) % 2 ≠ (n / k) % 2 := by
  have hle : paritySplitSize k n ≤ n := by
    unfold paritySplitSize; split_ifs <;> omega
  have hcard : #(paritySplitSet k n) = paritySplitSize k n := by
    have hbij : #(paritySplitSet k n) = #(range (paritySplitSize k n)) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_
      have hjm : j < paritySplitSize k n := mem_range.mp hj
      exact ⟨⟨j, hjm.trans_le hle⟩, mem_filter.mpr ⟨mem_univ _, hjm⟩, rfl⟩
    rw [hbij, card_range]
  refine ⟨hcard, hle, ?_, ?_⟩
  · unfold paritySplitSize
    split_ifs with h1 h2
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
  · rw [hcard]
    unfold paritySplitSize
    split_ifs with h1 h2
    · exact h1
    · omega
    · omega

/-- Combined parity-barrier and space-barrier lower bound on the perfect matching threshold:
for `0 ≤ d < k`, `k ≤ n`, `2 ≤ n`, and `k ∣ n`,
$m_d(k, n) \ge \max\{\delta_d(H_0(k, n)), \delta_d(H_1(n / k))\} + 1$. -/
theorem max_parity_spaceBarrier_succ_le_perfectMatchingThreshold {d k n : ℕ}
    (hdk : d < k) (hkn : k ≤ n) (hn2 : 2 ≤ n) (hdvd : k ∣ n) :
    max ((parityBarrierHypergraph k n (paritySplitSet k n)).minDDegree d)
        ((spaceBarrierHypergraph k n (n / k - 1)).minDDegree d) + 1 ≤
      perfectMatchingThreshold d k n := by
  have hk1 : 1 ≤ k := by omega
  have hpar := (paritySplitSet_props (k := k) hn2).2.2.2
  have h1 : (parityBarrierHypergraph k n (paritySplitSet k n)).minDDegree d + 1 ≤
      perfectMatchingThreshold d k n :=
    succ_minDDegree_le_integralDiracThreshold
      (matchingNum_parityBarrierHypergraph_lt hk1 hdvd hpar)
  have hnk_pos : 1 ≤ n / k := Nat.div_pos hkn hk1
  have htn : n / k - 1 ≤ n := by
    have := Nat.div_le_self n k; omega
  have h2 : (spaceBarrierHypergraph k n (n / k - 1)).minDDegree d + 1 ≤
      perfectMatchingThreshold d k n := by
    refine succ_minDDegree_le_integralDiracThreshold ?_
    have hle : ((spaceBarrierHypergraph k n (n / k - 1)).matchingNum : ℝ) ≤
        ((n / k - 1 : ℕ) : ℝ) :=
      (spaceBarrierHypergraph k n (n / k - 1)).matchingNum_le_fracMatchingNum.trans
        (fracMatchingNum_spaceBarrierHypergraph_le hk1 htn)
    have hnat : (spaceBarrierHypergraph k n (n / k - 1)).matchingNum ≤ n / k - 1 := by
      exact_mod_cast hle
    omega
  omega

end ExtremalBarriers

/-! ### 4. Link reduction and exact $(k - 1)$-codegree threshold -/

section LinkReduction

private lemma exists_link_fracVertexCover_lt {d k n : ℕ} (hk : 2 ≤ k) (hd1 : 1 ≤ d)
    (hdk : d ≤ k - 1) (hkn : k ≤ n) (w : Fin n → ℝ)
    (hw_lt : fracVertexCoverSize w < (n : ℝ) / (k : ℝ))
    (L : Finset (Fin n)) (hL_card : #L = d) (hL_min : ∀ u ∈ L, ∀ v ∉ L, w u ≤ w v) :
    let HL_raw := (thresholdHypergraph k w).linkHypergraph L
    let HL : UniformHypergraph (k - d) {v : Fin n // v ∉ L} :=
      { edges := HL_raw.edges
        edge_card := fun e he ↦ hL_card ▸ HL_raw.edge_card e he }
    ∃ w' : {v : Fin n // v ∉ L} → ℝ,
      HL.IsFracVertexCover w' ∧ fracVertexCoverSize w' < (n : ℝ) / (k : ℝ) := by
  intro HL_raw HL
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let wBar : ℝ := (∑ u ∈ L, w u) / (d : ℝ)
  have hsumL : ∑ u ∈ L, w u = (d : ℝ) * wBar := by dsimp only [wBar]; field_simp
  have hV_split : (∑ v : Fin n, w v) = (∑ u ∈ L, w u) + ∑ v ∈ univ \ L, w v := by
    rw [add_comm, sum_sdiff (subset_univ L)]
  have hw_ge_wBar : ∀ v ∉ L, wBar ≤ w v := fun v hv ↦ by
    have hsum_le : ∑ u ∈ L, w u ≤ ∑ _u ∈ L, w v := sum_le_sum fun u hu ↦ hL_min u hu v hv
    rw [sum_const, hL_card, nsmul_eq_mul] at hsum_le
    exact (div_le_iff₀ hd_pos).mpr (by linarith)
  have hn_wBar : (n : ℝ) * wBar ≤ fracVertexCoverSize w := by
    rw [fracVertexCoverSize_def, hV_split, hsumL]
    have hrest : ((n - d : ℕ) : ℝ) * wBar ≤ ∑ v ∈ univ \ L, w v := by
      have hcard_rest : #(univ \ L) = n - d := by
        rw [card_sdiff_of_subset (subset_univ L), card_univ, Fintype.card_fin, hL_card]
      calc ((n - d : ℕ) : ℝ) * wBar
          = ∑ _v ∈ univ \ L, wBar := by rw [sum_const, hcard_rest, nsmul_eq_mul]
        _ ≤ ∑ v ∈ univ \ L, w v := sum_le_sum fun v hv ↦ hw_ge_wBar v (mem_sdiff.mp hv).2
    rw [Nat.cast_sub (by omega : d ≤ n)] at hrest
    linarith
  have hkwBar_lt : (k : ℝ) * wBar < 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (n : ℝ) * wBar < (n : ℝ) / (k : ℝ) := hn_wBar.trans_lt hw_lt
    have h2 : (n : ℝ) * ((k : ℝ) * wBar) < (n : ℝ) * 1 := by
      have := (lt_div_iff₀ hk_pos).mp h1; linarith
    exact lt_of_mul_lt_mul_left h2 hn_pos.le
  have hdenom_pos : 0 < 1 - (k : ℝ) * wBar := by linarith
  let w' : {v : Fin n // v ∉ L} → ℝ := fun v ↦ min 1 ((w v.1 - wBar) / (1 - (k : ℝ) * wBar))
  refine ⟨w', ⟨fun v ↦ ⟨le_min zero_le_one (div_nonneg
    (sub_nonneg.mpr (hw_ge_wBar v.1 v.2)) hdenom_pos.le), min_le_left _ _⟩, fun S hS ↦ ?_⟩, ?_⟩
  · have hSL : S.map (Function.Embedding.subtype _) ∪ L ∈ (thresholdHypergraph k w).edges :=
      mem_edges_linkHypergraph_iff.mp hS
    have hew : 1 ≤ ∑ x ∈ S.map (Function.Embedding.subtype _) ∪ L, w x :=
      (mem_edges_thresholdHypergraph_iff.mp hSL).2
    have hdisjSL : Disjoint (S.map (Function.Embedding.subtype _)) L := by
      rw [Finset.disjoint_left]
      intro x hx hxL
      rcases mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2 hxL
    rw [sum_union hdisjSL, sum_map, hsumL] at hew
    have hScard : #S = k - d := HL.edge_card S hS
    by_cases hex1 : ∃ v ∈ S, 1 ≤ (w v.1 - wBar) / (1 - (k : ℝ) * wBar)
    · rcases hex1 with ⟨v, hvS, hv1⟩
      calc (1 : ℝ) = w' v := (min_eq_left hv1).symm
        _ ≤ ∑ u ∈ S, w' u := single_le_sum (fun u _ ↦ le_min zero_le_one
            (div_nonneg (sub_nonneg.mpr (hw_ge_wBar u.1 u.2)) hdenom_pos.le)) hvS
    · push Not at hex1
      have hsum_eq : ∑ u ∈ S, w' u = (∑ u ∈ S, (w u.1 - wBar)) / (1 - (k : ℝ) * wBar) := by
        rw [sum_div]
        exact sum_congr rfl fun u hu ↦ min_eq_right (hex1 u hu).le
      rw [hsum_eq, one_le_div hdenom_pos, sum_sub_distrib, sum_const, hScard, nsmul_eq_mul,
        Nat.cast_sub (by omega : d ≤ k)]
      change 1 - (k : ℝ) * wBar ≤ (∑ u ∈ S, w u.1) - ((k : ℝ) - (d : ℝ)) * wBar
      have hew' : 1 ≤ (∑ u ∈ S, w u.1) + (d : ℝ) * wBar := hew
      linarith
  · have hHL_card_V : Fintype.card {v : Fin n // v ∉ L} = n - d := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hL_card]
    have hle_raw : fracVertexCoverSize w' ≤
        (∑ v : {v : Fin n // v ∉ L}, (w v.1 - wBar)) / (1 - (k : ℝ) * wBar) := by
      rw [fracVertexCoverSize_def, sum_div]
      exact sum_le_sum fun v _ ↦ min_le_right _ _
    have hsub_sum : ∑ v : {v : Fin n // v ∉ L}, (w v.1 - wBar) =
        fracVertexCoverSize w - (n : ℝ) * wBar := by
      rw [sum_sub_distrib, sum_const, card_univ, hHL_card_V, nsmul_eq_mul,
        Nat.cast_sub (by omega : d ≤ n)]
      have hbij : ∑ v : {v : Fin n // v ∉ L}, w v.1 = ∑ x ∈ univ \ L, w x := by
        refine sum_bij (fun v _ ↦ v.1) (fun v _ ↦ mem_sdiff.mpr ⟨mem_univ _, v.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, (mem_sdiff.mp hx).2⟩, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, fracVertexCoverSize_def, hV_split, hsumL]
      ring
    calc fracVertexCoverSize w'
        ≤ (fracVertexCoverSize w - (n : ℝ) * wBar) / (1 - (k : ℝ) * wBar) := by
          rwa [← hsub_sum]
      _ < ((n : ℝ) / (k : ℝ) - (n : ℝ) * wBar) / (1 - (k : ℝ) * wBar) :=
          div_lt_div_of_pos_right (by linarith) hdenom_pos
      _ = (n : ℝ) / (k : ℝ) := by
          have h1 : (n : ℝ) / (k : ℝ) - (n : ℝ) * wBar =
              ((n : ℝ) / (k : ℝ)) * (1 - (k : ℝ) * wBar) := by field_simp
          rw [h1, mul_div_cancel_right₀ _ hdenom_pos.ne']

/-- **Fractional Link-Reduction Inequality**: for all `2 ≤ k`, `1 ≤ d ≤ k - 1`, and `k ≤ n`,
$f_d(k, n) \le f_0^{n / k}(k - d, n - d)$. -/
theorem perfectFracMatchingThreshold_le_fracDiracThreshold_zero {d k n : ℕ}
    (hk : 2 ≤ k) (hd1 : 1 ≤ d) (hdk : d ≤ k - 1) (hkn : k ≤ n) :
    perfectFracMatchingThreshold d k n ≤
      fracDiracThreshold 0 (k - d) (n - d) ((n : ℝ) / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hkd1 : 1 ≤ k - d := by omega
  refine fracDiracThreshold_le_of_forall fun H hdeg ↦ ?_
  by_contra hlt
  push Not at hlt
  rcases H.exists_isFracVertexCover_eq_fracVertexCoverNum hk1 with ⟨w, hw, hw_eq⟩
  rw [H.fracMatchingNum_eq_fracVertexCoverNum hk1, ← hw_eq] at hlt
  let π : Fin n ≃ Fin n := Tuple.sort w
  let L : Finset (Fin n) := (univ.filter fun i : Fin n ↦ i.1 < d).map π.toEmbedding
  have hL_card : #L = d := by
    rw [card_map]
    have hbij : #(univ.filter fun i : Fin n ↦ i.1 < d) = #(range d) := by
      refine card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun j hj ↦ ?_
      have hjd : j < d := mem_range.mp hj
      exact ⟨⟨j, by omega⟩, mem_filter.mpr ⟨mem_univ _, hjd⟩, rfl⟩
    rw [hbij, card_range]
  have hL_min : ∀ u ∈ L, ∀ v ∉ L, w u ≤ w v := by
    intro u hu v hv
    rcases mem_map.mp hu with ⟨i, hi, rfl⟩
    have hid : i.1 < d := (mem_filter.mp hi).2
    let j : Fin n := π.symm v
    have hjd : d ≤ j.1 := by
      by_contra hlt_j
      exact hv (mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, π.apply_symm_apply v⟩)
    have hij : i ≤ j := Fin.le_def.mpr (hid.le.trans hjd)
    simpa [π, j] using Tuple.monotone_sort w hij
  let Hw := thresholdHypergraph k w
  have hsub : H.edges ⊆ Hw.edges := H.edges_subset_thresholdHypergraph_of_isFracVertexCover hw
  have hdeg_Hw : H.minDDegree d ≤ Hw.minDDegree d := by
    rw [le_minDDegree_iff (by rw [Fintype.card_fin]; omega)]
    intro S hS
    refine (H.minDDegree_le_codegree hS).trans ?_
    rw [codegree_def, codegree_def]
    exact card_le_card (filter_subset_filter _ hsub)
  have hmin_eq := minDDegree_thresholdHypergraph_eq_codegree (k := k) w hL_card hL_min
  let HL_raw : UniformHypergraph (k - #L) {v : Fin n // v ∉ L} := Hw.linkHypergraph L
  let HL : UniformHypergraph (k - d) {v : Fin n // v ∉ L} :=
    { edges := HL_raw.edges
      edge_card := fun e he ↦ hL_card ▸ HL_raw.edge_card e he }
  have hHL_card_V : Fintype.card {v : Fin n // v ∉ L} = n - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hL_card]
  have hHL_deg0 : fracDiracThreshold 0 (k - d) (n - d) ((n : ℝ) / (k : ℝ)) ≤ HL.minDDegree 0 := by
    rw [minDDegree_zero]
    change fracDiracThreshold 0 (k - d) (n - d) ((n : ℝ) / (k : ℝ)) ≤ #(Hw.linkHypergraph L).edges
    rw [Hw.card_edges_linkHypergraph L, ← hmin_eq]
    exact hdeg.trans hdeg_Hw
  rcases exists_link_fracVertexCover_lt hk hd1 hdk hkn w hlt L hL_card hL_min
    with ⟨w', hw'_cov, hw'_cost⟩
  have hHL_ge : (n : ℝ) / (k : ℝ) ≤ HL.fracMatchingNum :=
    fracMatchingNum_ge_of_fracDiracThreshold_le hHL_card_V hHL_deg0
  rw [HL.fracMatchingNum_eq_fracVertexCoverNum hkd1] at hHL_ge
  have hHL_le := hw'_cov.fracVertexCoverNum_le_fracVertexCoverSize
  linarith

/-- On `1`-uniform hypergraphs, every edge family is a matching, so $f_0^s(1, m) = \lceil s \rceil$
whenever `0 ≤ s ≤ m`. -/
theorem fracDiracThreshold_zero_one_eq_ceil {m : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ (m : ℝ)) :
    fracDiracThreshold 0 1 m s = ⌈s⌉₊ := by
  apply le_antisymm
  · refine fracDiracThreshold_le_of_forall fun H hle ↦ ?_
    rw [minDDegree_zero] at hle
    have hM : H.IsMatching H.edges := by
      refine ⟨Subset.rfl, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      rcases card_eq_one.mp (H.edge_card e₁ he₁) with ⟨x₁, rfl⟩
      rcases card_eq_one.mp (H.edge_card e₂ he₂) with ⟨x₂, rfl⟩
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    calc s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
      _ ≤ (#H.edges : ℝ) := by exact_mod_cast hle
      _ ≤ (H.matchingNum : ℝ) := by exact_mod_cast hM.card_le_matchingNum
      _ ≤ H.fracMatchingNum := H.matchingNum_le_fracMatchingNum
  · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [fracDiracThreshold_of_nonpos 0 1 m le_rfl]
    · have hceil_pos : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs_pos).ne'
      have hceil_le : ⌈s⌉₊ ≤ m := Nat.ceil_le.mpr hsm
      let H₀ := spaceBarrierHypergraph 1 m (⌈s⌉₊ - 1)
      have hlt : H₀.fracMatchingNum < s := by
        calc H₀.fracMatchingNum ≤ ((⌈s⌉₊ - 1 : ℕ) : ℝ) :=
              fracMatchingNum_spaceBarrierHypergraph_le le_rfl (by omega)
          _ < s := by
              rw [Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
              exact Nat.ceil_lt_add_one hs_pos.le
      have h1 := succ_minDDegree_le_fracDiracThreshold (d := 0) hlt
      dsimp only [H₀] at h1
      have hdeg := minDDegree_spaceBarrierHypergraph (d := 0) (k := 1) (n := m)
        (t := ⌈s⌉₊ - 1) (by omega) (by omega)
      simp only [Nat.sub_zero, Nat.choose_one_right] at hdeg
      omega

/-- Exact Rödl–Ruciński–Szemerédi fractional codegree threshold: for all `2 ≤ k ≤ n`,
$f_{k - 1}(k, n) = \lceil n / k \rceil$. -/
theorem perfectFracMatchingThreshold_pred_eq_ceil {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    perfectFracMatchingThreshold (k - 1) k n = ⌈(n : ℝ) / (k : ℝ)⌉₊ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hdiv_nn : 0 ≤ (n : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg n) hk_pos.le
  have hdiv_le : (n : ℝ) / (k : ℝ) ≤ ((n - (k - 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hk_pos, Nat.cast_sub (by omega : k - 1 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  apply le_antisymm
  · calc perfectFracMatchingThreshold (k - 1) k n
        ≤ fracDiracThreshold 0 (k - (k - 1)) (n - (k - 1)) ((n : ℝ) / (k : ℝ)) :=
          perfectFracMatchingThreshold_le_fracDiracThreshold_zero hk (by omega) le_rfl hkn
      _ = ⌈(n : ℝ) / (k : ℝ)⌉₊ := by
          have hksub : k - (k - 1) = 1 := by omega
          rw [hksub]
          exact fracDiracThreshold_zero_one_eq_ceil hdiv_nn hdiv_le
  · have hlb := spaceBarrier_succ_le_perfectFracMatchingThreshold (d := k - 1) (k := k) (n := n)
      (by omega) hkn
    have hdiv_pos : 0 < (n : ℝ) / (k : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < n)) hk_pos
    have hceil_pos : 1 ≤ ⌈(n : ℝ) / (k : ℝ)⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hdiv_pos).ne'
    have htd : (⌈(n : ℝ) / (k : ℝ)⌉₊ - 1) + (k - 1) ≤ n := by
      have hceil_le : ⌈(n : ℝ) / (k : ℝ)⌉₊ ≤ n - (k - 1) := Nat.ceil_le.mpr hdiv_le
      omega
    have hdeg := minDDegree_spaceBarrierHypergraph (d := k - 1) (k := k) (n := n)
      (t := ⌈(n : ℝ) / (k : ℝ)⌉₊ - 1) (by omega) htd
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk1, Nat.choose_one_right, Nat.choose_one_right] at hdeg
    omega

end LinkReduction

/-! ### 5. Canonical open Erdős and Dirac-type matching conjectures -/

section OpenConjectures

/-- **Erdős Matching Conjecture for `(k, n, s)`**:
$m_0^s(k, n) = \max\left\{\binom{ks - 1}{k}, \binom{n}{k} - \binom{n - s + 1}{k}\right\} + 1$. -/
def ErdosMatchingConjectureFor (k n s : ℕ) : Prop :=
  integralDiracThreshold 0 k n s =
    max ((k * s - 1).choose k) (n.choose k - (n - s + 1).choose k) + 1

lemma erdosMatchingConjectureFor_def (k n s : ℕ) :
    ErdosMatchingConjectureFor k n s ↔
      integralDiracThreshold 0 k n s =
        max ((k * s - 1).choose k) (n.choose k - (n - s + 1).choose k) + 1 := Iff.rfl

/-- Global **Erdős Matching Conjecture**: holds for all `k ≥ 2` and
`1 ≤ s ≤ n / k`. -/
def ErdosMatchingConjecture : Prop :=
  ∀ k n s : ℕ, 2 ≤ k → 1 ≤ s → k * s ≤ n → ErdosMatchingConjectureFor k n s

lemma erdosMatchingConjecture_def :
    ErdosMatchingConjecture ↔
      ∀ k n s : ℕ, 2 ≤ k → 1 ≤ s → k * s ≤ n → ErdosMatchingConjectureFor k n s := Iff.rfl


/-- **Fractional Erdős Matching Conjecture** for `(l, m, s)`
(`1 ≤ s ≤ m / l`):
$f_0^s(l, m) = \max\left\{\binom{ls - 1}{l}, \binom{m}{l} - \binom{m - s + 1}{l}\right\} + 1$. -/
def FracErdosMatchingConjectureFor (l m s : ℕ) : Prop :=
  fracDiracThreshold 0 l m (s : ℝ) =
    max ((l * s - 1).choose l) (m.choose l - (m - s + 1).choose l) + 1

lemma fracErdosMatchingConjectureFor_def (l m s : ℕ) :
    FracErdosMatchingConjectureFor l m s ↔
      fracDiracThreshold 0 l m (s : ℝ) =
        max ((l * s - 1).choose l) (m.choose l - (m - s + 1).choose l) + 1 := Iff.rfl

/-- Global **Fractional Erdős Matching Conjecture** for `l ≥ 2`
and integer `1 ≤ s ≤ m / l`. -/
def FracErdosMatchingConjecture : Prop :=
  ∀ l m s : ℕ, 2 ≤ l → 1 ≤ s → l * s ≤ m → FracErdosMatchingConjectureFor l m s

lemma fracErdosMatchingConjecture_def :
    FracErdosMatchingConjecture ↔
      ∀ l m s : ℕ, 2 ≤ l → 1 ≤ s → l * s ≤ m → FracErdosMatchingConjectureFor l m s := Iff.rfl

/-- **Dirac-Type Perfect Matching Threshold Conjecture** for `(d, k)`
along multiples `n = k * q` (`q → ∞`):
$m_d(k, n) \sim \max\{1/2, 1 - ((k - 1)/k)^{k - d}\} \binom{n - d}{k - d}$. -/
def DiracMatchingThresholdConjectureFor (d k : ℕ) : Prop :=
  (fun q : ℕ ↦ (perfectMatchingThreshold d k (k * q) : ℝ)) ~[atTop]
    (fun q : ℕ ↦
      max (1 / 2 : ℝ) (1 - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - d)) *
        (((k * q - d).choose (k - d) : ℕ) : ℝ))

lemma diracMatchingThresholdConjectureFor_def (d k : ℕ) :
    DiracMatchingThresholdConjectureFor d k ↔
      (fun q : ℕ ↦ (perfectMatchingThreshold d k (k * q) : ℝ)) ~[atTop]
        (fun q : ℕ ↦
          max (1 / 2 : ℝ) (1 - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - d)) *
            (((k * q - d).choose (k - d) : ℕ) : ℝ)) := Iff.rfl

/-- Global **Dirac-Type Perfect Matching Threshold Conjecture**. -/
def DiracMatchingThresholdConjecture : Prop :=
  ∀ d k : ℕ, 1 ≤ d → d ≤ k - 1 → DiracMatchingThresholdConjectureFor d k

lemma diracMatchingThresholdConjecture_def :
    DiracMatchingThresholdConjecture ↔
      ∀ d k : ℕ, 1 ≤ d → d ≤ k - 1 → DiracMatchingThresholdConjectureFor d k := Iff.rfl

/-- **Fractional Dirac-Type Threshold Conjecture** for `(d, k)`:
$f_d(k, n) \sim \{1 - ((k - 1)/k)^{k - d}\} \binom{n - d}{k - d}$. -/
def FracDiracMatchingThresholdConjectureFor (d k : ℕ) : Prop :=
  (fun n : ℕ ↦ (perfectFracMatchingThreshold d k n : ℝ)) ~[atTop]
    (fun n : ℕ ↦
      (1 - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - d)) *
        (((n - d).choose (k - d) : ℕ) : ℝ))

lemma fracDiracMatchingThresholdConjectureFor_def (d k : ℕ) :
    FracDiracMatchingThresholdConjectureFor d k ↔
      (fun n : ℕ ↦ (perfectFracMatchingThreshold d k n : ℝ)) ~[atTop]
        (fun n : ℕ ↦
          (1 - (((k - 1 : ℕ) : ℝ) / (k : ℝ)) ^ (k - d)) *
            (((n - d).choose (k - d) : ℕ) : ℝ)) := Iff.rfl

/-- Global **Fractional Dirac-Type Threshold Conjecture**. -/
def FracDiracMatchingThresholdConjecture : Prop :=
  ∀ d k : ℕ, 1 ≤ d → d ≤ k - 1 → FracDiracMatchingThresholdConjectureFor d k

lemma fracDiracMatchingThresholdConjecture_def :
    FracDiracMatchingThresholdConjecture ↔
      ∀ d k : ℕ, 1 ≤ d → d ≤ k - 1 → FracDiracMatchingThresholdConjectureFor d k := Iff.rfl


end OpenConjectures

end TauCeti.UniformHypergraph
