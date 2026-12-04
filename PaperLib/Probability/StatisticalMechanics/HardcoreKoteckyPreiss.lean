module

public import PaperLib.Probability.StatisticalMechanics.HardcorePartition
public import PaperLib.Probability.StatisticalMechanics.PolymerClusterExpansion
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Kotecký–Preiss Convergence Criterion for the Hardcore Cluster Expansion

This module establishes the closed-neighborhood Kotecký–Preiss convergence criterion for the
multivariate complex hardcore polymer cluster expansion `SimpleGraph.clusterSeries` (from
`PaperLib.Probability.StatisticalMechanics.PolymerClusterExpansion`), proving absolute
convergence, closed-neighborhood and pinned bounds, the exponential identity
$\exp(F_G(\lambda)) = Z_G(\lambda)$, zero-freeness of the hardcore partition function
`SimpleGraph.hardcorePartitionFn`, and analyticity of $z \mapsto F_G(z \cdot \lambda)$ on the
open unit disk. All proofs use only standard Lean axioms.

## Main declarations

- **Kotecký–Preiss criterion**: `SimpleGraph.SatisfiesKoteckyPreiss`,
  `SimpleGraph.satisfiesKoteckyPreiss_def`, `SimpleGraph.satisfiesKoteckyPreiss_iff`,
  `SimpleGraph.satisfiesKoteckyPreiss_iff_add_neighborFinset`.
- **Absolute convergence and pinned bounds**: `SimpleGraph.koteckyPreiss_neighborhood_sum_le`,
  `SimpleGraph.koteckyPreiss_pinned_bound`, `SimpleGraph.koteckyPreiss_summable_clusterTerm`,
  `SimpleGraph.koteckyPreiss_tsum_norm_clusterTerm_le`,
  `SimpleGraph.koteckyPreiss_norm_clusterSeries_le`,
  `SimpleGraph.koteckyPreiss_summable_norm_clusterDegreeCoeff`,
  `SimpleGraph.koteckyPreiss_clusterSeries_eq_tsum_degree`.
- **Exponential identity, zero-freeness, and analyticity**:
  `SimpleGraph.cexp_clusterSeries_eq_hardcorePartitionFn`,
  `SimpleGraph.hardcorePartitionFn_ne_zero_of_koteckyPreiss`,
  `SimpleGraph.satisfiesKoteckyPreiss_smul`, `SimpleGraph.clusterSeries_smul_eq_tsum_degree`,
  `SimpleGraph.analyticOnNhd_clusterSeries_smul_of_koteckyPreiss`.
- **Concrete witnesses**: `SimpleGraph.satisfiesKoteckyPreiss_fin_one`,
  `SimpleGraph.cexp_clusterSeries_fin_one`, `SimpleGraph.satisfiesKoteckyPreiss_top_fin_two`,
  `SimpleGraph.hardcorePartitionFn_top_fin_two_ne_zero`,
  `SimpleGraph.not_satisfiesKoteckyPreiss_fin_one_neg_one`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Kotecký–Preiss Convergence Criterion -/

section KoteckyPreiss

variable {V : Type*}

/-- The closed-neighborhood Kotecký–Preiss convergence condition for `(G, lam, a)`:
`a v ≥ 0` for all `v`, and $\sum_{u \in \{v\} \cup N_G(v)} \|\lambda(u)\| e^{a(u)} \le a(v)$. -/
def SatisfiesKoteckyPreiss [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) (a : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ a v) ∧
    ∀ v : V,
      ∑ u ∈ @Finset.filter _ (fun u : V ↦ u = v ∨ G.Adj v u) (Classical.decPred _) Finset.univ,
        ‖lam u‖ * Real.exp (a u) ≤ a v

/-- Unfolding identity for `SimpleGraph.SatisfiesKoteckyPreiss`. -/
theorem satisfiesKoteckyPreiss_def [Fintype V] (G : SimpleGraph V) (lam : V → ℂ) (a : V → ℝ) :
    G.SatisfiesKoteckyPreiss lam a =
      ((∀ v : V, 0 ≤ a v) ∧
        ∀ v : V,
          ∑ u ∈ @Finset.filter _ (fun u : V ↦ u = v ∨ G.Adj v u) (Classical.decPred _) Finset.univ,
            ‖lam u‖ * Real.exp (a u) ≤ a v) := by
  rfl

/-- Characterization of `SimpleGraph.SatisfiesKoteckyPreiss` using the closed neighborhood
`insert v (G.neighborFinset v)`. -/
@[simp]
theorem satisfiesKoteckyPreiss_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℂ) (a : V → ℝ) :
    G.SatisfiesKoteckyPreiss lam a ↔
      (∀ v : V, 0 ≤ a v) ∧
        ∀ v : V, ∑ u ∈ insert v (G.neighborFinset v), ‖lam u‖ * Real.exp (a u) ≤ a v := by
  rw [satisfiesKoteckyPreiss_def]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h using 1; exact Finset.sum_congr (by ext u; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  · convert h using 1; exact Finset.sum_congr (by ext u; simp [mem_neighborFinset]) fun _ _ ↦ rfl

/-- Characterization of `SimpleGraph.SatisfiesKoteckyPreiss` splitting out the vertex `v` from its
open neighborhood `G.neighborFinset v`. -/
theorem satisfiesKoteckyPreiss_iff_add_neighborFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : V → ℂ) (a : V → ℝ) :
    G.SatisfiesKoteckyPreiss lam a ↔
      (∀ v : V, 0 ≤ a v) ∧
        ∀ v : V, ‖lam v‖ * Real.exp (a v) +
          ∑ u ∈ G.neighborFinset v, ‖lam u‖ * Real.exp (a u) ≤ a v := by
  classical
  rw [satisfiesKoteckyPreiss_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun v ↦ by
    rw [Finset.sum_insert (G.notMem_neighborFinset_self v)]

private lemma sum_update_sub_one [Fintype V] [DecidableEq V] {m : V → ℕ} {u : V} (hu : 1 ≤ m u) :
    ∑ w : V, Function.update m u (m u - 1) w = (∑ w : V, m w) - 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ u), Function.update_self]
  have hrest : ∑ w ∈ Finset.univ.erase u, Function.update m u (m u - 1) w =
      ∑ w ∈ Finset.univ.erase u, m w :=
    Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
  rw [hrest]; omega

private def clustersLe [Fintype V] [DecidableEq V] (N : ℕ) : Finset (V → ℕ) :=
  (Finset.range (N + 1)).biUnion (clustersOfSize V)

private lemma mem_clustersLe [Fintype V] [DecidableEq V] {N : ℕ} {m : V → ℕ} :
    m ∈ clustersLe (V := V) N ↔ ∑ v : V, m v ≤ N := by
  simp only [clustersLe, Finset.mem_biUnion, Finset.mem_range, mem_clustersOfSize]
  exact ⟨fun ⟨_, _hk, hs⟩ ↦ by omega, fun h ↦ ⟨∑ v, m v, by omega, rfl⟩⟩

private def touches (G : SimpleGraph V) (v : V) (m : V → ℕ) : Prop :=
  ∃ u : V, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u

private def eraseEquiv [Fintype V] [DecidableEq V] {m : V → ℕ} {u : V} (hu : 1 ≤ m u) :
    (Σ v : V, Fin (Function.update m u (m u - 1) v)) ≃
      ↥(Finset.univ.erase (⟨u, ⟨m u - 1, by omega⟩⟩ : Σ v : V, Fin (m v))) where
  toFun := fun ⟨v, i⟩ ↦
    if hv : v = u then
      ⟨⟨u, ⟨i.1, by have hlt : i.1 < Function.update m u (m u - 1) v := i.isLt
                    simp only [hv, Function.update_self] at hlt; omega⟩⟩, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
        intro heq
        have h1 : i.1 = m u - 1 := congrArg (fun x : Σ w : V, Fin (m w) ↦ x.2.1) heq
        have hlt : i.1 < Function.update m u (m u - 1) v := i.isLt
        simp only [hv, Function.update_self] at hlt; omega⟩
    else
      ⟨⟨v, ⟨i.1, by have hlt : i.1 < Function.update m u (m u - 1) v := i.isLt
                    simpa [hv] using hlt⟩⟩, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
        exact fun heq ↦ hv (congrArg Sigma.fst heq)⟩
  invFun := fun ⟨⟨v, i⟩, hx⟩ ↦
    if hv : v = u then
      ⟨u, ⟨i.1, by
        simp only [Function.update_self]
        have hne : i.1 ≠ m u - 1 := fun hval ↦ by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hx
          apply hx; subst hv; exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
        have := i.isLt; subst hv; omega⟩⟩
    else
      ⟨v, ⟨i.1, by simp only [Function.update_of_ne hv]; exact i.isLt⟩⟩
  left_inv := fun ⟨v, i⟩ ↦ by
    dsimp only
    by_cases hv : v = u
    · subst hv
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hv)]
  right_inv := fun ⟨⟨v, i⟩, hx⟩ ↦ Subtype.ext <| by
    dsimp only
    by_cases hv : v = u
    · subst hv
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true rfl)]
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hv)]

private def finpartitionOfEquiv {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {s : Finset β} (e : α ≃ ↥s) : Finpartition (Finset.univ : Finset α) ≃ Finpartition s :=
  let emb : α ↪ β := ⟨fun y ↦ (e y).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hemb_symm : ∀ x (hx : x ∈ s), emb (e.symm ⟨x, hx⟩) = x := fun x hx ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hretract : ∀ B : Finset β, B ⊆ s →
      (Finset.univ.filter fun y : α ↦ emb y ∈ B).map emb = B := fun B hB ↦ by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ hy,
      fun hx ↦ ⟨e.symm ⟨x, hB hx⟩, by rw [hemb_symm]; exact hx, hemb_symm x (hB hx)⟩⟩
  { toFun := fun P ↦
      { parts := P.parts.image (Finset.map emb)
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
          rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          exact (Finset.disjoint_map emb).mpr
            (P.supIndep.pairwiseDisjoint hA' hB' fun h ↦ hAB (by rw [h]))
        sup_parts := by
          ext x; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image,
            exists_exists_and_eq_and]
          refine ⟨fun ⟨_, _, hx⟩ ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp hx; hy ▸ (e y).2,
            fun hx ↦ ?_⟩
          have hy : e.symm ⟨x, hx⟩ ∈ P.parts.sup id := by rw [P.sup_parts]; exact Finset.mem_univ _
          rw [Finset.sup_eq_biUnion] at hy
          obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
          exact ⟨B, hB, Finset.mem_map.mpr ⟨e.symm ⟨x, hx⟩, hyB, hemb_symm x hx⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.map_eq_empty, not_exists,
            not_and]
          intro B hB h0
          subst h0
          exact P.bot_notMem hB }
    invFun := fun Q ↦
      { parts := Q.parts.image fun B ↦ Finset.univ.filter fun y ↦ emb y ∈ B
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
          rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
          rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
          rw [Function.onFun, Finset.disjoint_left]
          intro y hyA hyB
          exact Finset.disjoint_left.mp
            (Q.supIndep.pairwiseDisjoint hA' hB' fun h ↦ hAB (by rw [h]))
            (Finset.mem_filter.mp hyA).2 (Finset.mem_filter.mp hyB).2
        sup_parts := by
          ext y; simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image,
            exists_exists_and_eq_and, Finset.mem_univ, iff_true]
          have hy : emb y ∈ Q.parts.sup id := by rw [Q.sup_parts]; exact (e y).2
          rw [Finset.sup_eq_biUnion] at hy
          obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.mp hy
          exact ⟨B, hB, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyB⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro B hB h0; obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
          have hy : e.symm ⟨x, Q.le hB hx⟩ ∈ Finset.univ.filter fun z ↦ emb z ∈ B :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hemb_symm]; exact hx⟩
          rw [h0] at hy; exact Finset.notMem_empty _ hy }
    left_inv := fun P ↦ by
      ext B; simp only [Finset.mem_image]
      refine ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ ↦ ?_, fun hB ↦ ⟨B.map emb, ⟨B, hB, rfl⟩, by ext; simp⟩⟩
      have heq : (Finset.univ.filter fun y : α ↦ emb y ∈ B'.map emb) = B' := by ext; simp
      rwa [← h, heq]
    right_inv := fun Q ↦ by
      ext B; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨B', hB', rfl⟩, h⟩ ↦ h ▸ (hretract B' (Q.le hB')).symm ▸ hB',
        fun hB ↦ ⟨Finset.univ.filter fun y ↦ emb y ∈ B, ⟨B, hB, rfl⟩, hretract B (Q.le hB)⟩⟩ }

private lemma finpartitionOfEquiv_parts {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {s : Finset β} (e : α ≃ ↥s) (P : Finpartition (Finset.univ : Finset α)) :
    (finpartitionOfEquiv e P).parts =
      P.parts.image (Finset.map ⟨fun y ↦ (e y).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩) :=
  rfl

private lemma delete_vertex_clusterCoeff_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u : V) [DecidablePred (touches G u)] (m : V → ℕ) (hu : 1 ≤ m u) :
    (m u : ℝ) * |(G.clusterCoeff m : ℝ)| ≤
      ∑ k ∈ Finset.range ((∑ v : V, Function.update m u (m u - 1) v) + 1),
        (k.factorial : ℝ)⁻¹ *
          ∑ t ∈ (clusterTupleSet (Function.update m u (m u - 1)) k).filter
              (fun t ↦ ∀ j, touches G u (t j)),
            ∏ j : Fin k, |(G.clusterCoeff (t j) : ℝ)| := by
  classical
  let m' : V → ℕ := Function.update m u (m u - 1)
  let x₀ : Σ v : V, Fin (m v) := ⟨u, ⟨m u - 1, by omega⟩⟩
  let H := G.incompatGraph m
  have habs : |(PaperLib.SimpleGraph.ursellSum H : ℝ)| ≤
      ∑ P : Finpartition (Finset.univ.erase x₀) with ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w,
        ∏ B ∈ P.parts,
          |((PaperLib.SimpleGraph.ursellSum
            (H.induce (B : Set (Σ v : V, Fin (m v)))) : ℤ) : ℝ)| := by
    rw [ursellSum_delete_vertex H x₀]; push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
  let eDel := eraseEquiv hu
  have heDel_fst : ∀ y : Σ v : V, Fin (m' v), (eDel y).1.1 = y.1 := fun ⟨v, _⟩ ↦ by
    by_cases hv : v = u <;> simp [eDel, eraseEquiv, hv]
  let emb : (Σ v : V, Fin (m' v)) ↪ (Σ v : V, Fin (m v)) :=
    ⟨fun y ↦ (eDel y).1, fun _ _ h ↦ eDel.injective (Subtype.ext h)⟩
  let g_u : (V → ℕ) → ℝ := fun r ↦
    if touches G u r then |(PaperLib.SimpleGraph.ursellSum (G.incompatGraph r) : ℝ)| else 0
  have hpart_eq :
      (∑ P : Finpartition (Finset.univ.erase x₀) with ∀ B ∈ P.parts, ∃ w ∈ B, H.Adj x₀ w,
          ∏ B ∈ P.parts,
            |((PaperLib.SimpleGraph.ursellSum
              (H.induce (B : Set (Σ v : V, Fin (m v)))) : ℤ) : ℝ)|) =
        ∑ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (m' v))),
          ∏ B ∈ P.parts, g_u (fun v ↦ (B.filter (·.1 = v)).card) := by
    rw [Finset.sum_filter]; symm
    refine Fintype.sum_equiv (finpartitionOfEquiv eDel) _ _ fun P ↦ ?_
    have htouch : ∀ B : Finset (Σ v : V, Fin (m' v)),
        (∃ w ∈ B.map emb, H.Adj x₀ w) ↔ touches G u (fun v ↦ (B.filter (·.1 = v)).card) := by
      intro B; simp only [Finset.mem_map, exists_exists_and_eq_and, touches]
      refine ⟨fun ⟨y, hyB, hadj⟩ ↦ ⟨y.1, ?_,
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, rfl⟩⟩⟩, fun ⟨w, hw, hcard⟩ ↦ ?_⟩
      · rw [incompatGraph_adj] at hadj
        have hf : (emb y).1 = y.1 := heDel_fst y
        exact hadj.2.imp (fun h ↦ hf ▸ h.symm) (fun h ↦ hf ▸ h)
      · obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard; rw [Finset.mem_filter] at hy
        refine ⟨y, hy.1, (incompatGraph_adj G m x₀ (emb y)).mpr
          ⟨((Finset.mem_erase.mp (eDel y).2).1).symm, ?_⟩⟩
        have hf : (emb y).1 = y.1 := heDel_fst y
        exact hw.imp (fun h ↦ hf ▸ hy.2 ▸ h.symm) (fun h ↦ hf ▸ hy.2 ▸ h)
    have hemb_fst : ∀ y : Σ v : V, Fin (m' v), (emb y).1 = y.1 := heDel_fst
    have hurs_eq : ∀ B : Finset (Σ v : V, Fin (m' v)),
        PaperLib.SimpleGraph.ursellSum (H.induce ((B.map emb : Finset (Σ v : V, Fin (m v))) :
            Set (Σ v : V, Fin (m v)))) =
          PaperLib.SimpleGraph.ursellSum
            (G.incompatGraph (fun v ↦ (B.filter (·.1 = v)).card)) := fun B ↦ by
      rw [PaperLib.SimpleGraph.Iso.ursellSum_eq (G.incompatGraphInduceIso m (B.map emb))]
      have hcard : (fun v ↦ ((B.map emb).filter (·.1 = v)).card) =
          (fun v ↦ (B.filter (·.1 = v)).card) := funext fun v ↦ by
        have hfm : (B.map emb).filter (·.1 = v) = (B.filter (·.1 = v)).map emb := by
          ext x; simp only [Finset.mem_filter, Finset.mem_map]
          exact ⟨fun ⟨⟨y, hy, hx⟩, hv⟩ ↦ ⟨y, ⟨hy, by rw [← hemb_fst y, hx]; exact hv⟩, hx⟩,
            fun ⟨y, ⟨hy, hv⟩, hx⟩ ↦ ⟨⟨y, hy, hx⟩, by rw [← hx, hemb_fst y]; exact hv⟩⟩
        rw [hfm, Finset.card_map]
      exact congrArg (fun r : V → ℕ ↦ PaperLib.SimpleGraph.ursellSum (G.incompatGraph r)) hcard
    have hparts : (finpartitionOfEquiv eDel P).parts = P.parts.image (Finset.map emb) :=
      finpartitionOfEquiv_parts eDel P
    by_cases hall : ∀ B ∈ P.parts, touches G u (fun v ↦ (B.filter (·.1 = v)).card)
    · have hall' : ∀ B ∈ (finpartitionOfEquiv eDel P).parts, ∃ w ∈ B, H.Adj x₀ w := fun B hB ↦ by
        rw [hparts] at hB
        rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩; exact (htouch B').mpr (hall B' hB')
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hall' h, hparts,
        Finset.prod_image (fun _ _ _ _ h ↦ Finset.map_injective emb h)]
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      dsimp only [g_u]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hall B hB) h, hurs_eq B]
    · have hall' : ¬ ∀ B ∈ (finpartitionOfEquiv eDel P).parts, ∃ w ∈ B, H.Adj x₀ w := fun h ↦
        hall fun B hB ↦ (htouch B).mp (h (B.map emb) (by
          rw [hparts]
          exact Finset.mem_image.mpr ⟨B, hB, rfl⟩))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall']
      push Not at hall; obtain ⟨B, hB, hnot⟩ := hall
      refine Finset.prod_eq_zero hB ?_
      dsimp only [g_u]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hfac_m : (∏ v : V, ((m v).factorial : ℝ)) =
      (m u : ℝ) * ∏ v : V, ((m' v).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← mul_assoc]
    have hrest : ∏ v ∈ Finset.univ.erase u, ((m v).factorial : ℝ) =
        ∏ v ∈ Finset.univ.erase u, ((m' v).factorial : ℝ) :=
      Finset.prod_congr rfl fun v hv ↦ by simp [m', (Finset.mem_erase.mp hv).1]
    rw [hrest]; congr 1
    have hmu : m u = (m u - 1) + 1 := by omega
    have hmuR : ((m u - 1 : ℕ) : ℝ) + 1 = (m u : ℝ) := by exact_mod_cast hmu.symm
    conv_lhs => rw [hmu, Nat.factorial_succ]
    simp only [m', Function.update_self]; push_cast; rw [hmuR]
  have hfac_pos : (0 : ℝ) < ∏ v : V, ((m' v).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmu_pos : (0 : ℝ) < (m u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlhs : (m u : ℝ) * |(G.clusterCoeff m : ℝ)| =
      (∏ v : V, ((m' v).factorial : ℝ))⁻¹ * |(PaperLib.SimpleGraph.ursellSum H : ℝ)| := by
    rw [clusterCoeff_def]; push_cast
    rw [abs_div, hfac_m, abs_of_pos (mul_pos hmu_pos hfac_pos)]
    field_simp [hmu_pos.ne', hfac_pos.ne']
    rfl
  rw [hlhs]
  refine (mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hfac_pos.le)).trans_eq ?_
  rw [hpart_eq]
  have hcard_le : ∀ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (m' v))),
      P.parts.card ∈ Finset.range ((∑ v : V, m' v) + 1) := fun P ↦ by
    rw [Finset.mem_range]; have := P.card_parts_le_card
    have hcu : (Finset.univ : Finset (Σ v : V, Fin (m' v))).card = ∑ v : V, m' v := by
      simp [Fintype.card_sigma]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun P _ ↦ hcard_le P), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finpartition_sum_eq_sum_ordered_tuples m' k g_u, Finset.sum_filter]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : ∀ j, touches G u (t j)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [g_u]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (ht j) h, clusterCoeff_def]
    push_cast
    have hden : (0 : ℝ) < ∏ v : V, ((t j v).factorial : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [abs_div, abs_of_pos hden]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    push Not at ht; obtain ⟨j, hj⟩ := ht
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    dsimp only [g_u]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_div]

private lemma truncNbrSum_term_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ v, DecidablePred (touches G v)] (lam : V → ℂ) (N : ℕ) (u : V)
    {m : V → ℕ} (hm : m ∈ (clustersLe (V := V) (N + 1)).filter (fun m ↦ 1 ≤ m u)) :
    (m u : ℝ) * ‖G.clusterTerm lam m‖ ≤
      ‖lam u‖ * ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ)⁻¹ *
        ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦
            (clustersLe (V := V) N).filter (touches G u)).filter
            (fun t ↦ ∑ j : Fin k, t j = Function.update m u (m u - 1)),
          ∏ j : Fin k, ‖G.clusterTerm lam (t j)‖ := by
  classical
  rw [Finset.mem_filter, mem_clustersLe] at hm
  let m' : V → ℕ := Function.update m u (m u - 1)
  have hm'_le : ∑ w : V, m' w ≤ N := by rw [sum_update_sub_one hm.2]; omega
  have hprod_lam : ∏ w : V, ‖lam w‖ ^ m w = ‖lam u‖ * ∏ w : V, ‖lam w‖ ^ m' w := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← mul_assoc]
    have hrest : ∏ w ∈ Finset.univ.erase u, ‖lam w‖ ^ m w =
        ∏ w ∈ Finset.univ.erase u, ‖lam w‖ ^ m' w :=
      Finset.prod_congr rfl fun w hw ↦ by
        rw [show m' w = m w from Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _]
    rw [hrest]; congr 1; have hmu : m u = (m u - 1) + 1 := by omega
    conv_lhs => rw [hmu, pow_succ']
    simp [m']
  rw [norm_clusterTerm, ← mul_assoc, hprod_lam]
  have hprod_nn : (0 : ℝ) ≤ ∏ w : V, ‖lam w‖ ^ m' w :=
    Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (delete_vertex_clusterCoeff_bound G u m hm.2) hprod_nn)
    (norm_nonneg (lam u))
  let Fk : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ *
    ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦
        (clustersLe (V := V) N).filter (touches G u)).filter
        (fun t ↦ ∑ j : Fin k, t j = m'),
      ∏ j : Fin k, ‖G.clusterTerm lam (t j)‖
  have hsub_le :
      (∑ k ∈ Finset.range (∑ v : V, m' v + 1), Fk k) ≤
        ∑ k ∈ Finset.range (N + 1), Fk k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm'_le))
      fun _ _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  calc
    ((m u : ℝ) * |(G.clusterCoeff m : ℝ)|) * (‖lam u‖ * ∏ w : V, ‖lam w‖ ^ m' w)
        = ‖lam u‖ * (((m u : ℝ) * |(G.clusterCoeff m : ℝ)|) * ∏ w : V, ‖lam w‖ ^ m' w) := by
          ring
    _ ≤ _ := h1
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Finset.sum_mul]
        refine le_trans ?_ hsub_le
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        have hset_eq : (clusterTupleSet m' k).filter (fun t ↦ ∀ j, touches G u (t j)) =
            (Fintype.piFinset fun _ : Fin k ↦
              (clustersLe (V := V) N).filter (touches G u)).filter
              (fun t ↦ ∑ j : Fin k, t j = m') := by
          ext t
          simp only [Finset.mem_filter, mem_clusterTupleSet, Fintype.mem_piFinset, mem_clustersLe]
          refine ⟨fun ⟨⟨_, hsum⟩, ht⟩ ↦ ⟨fun j ↦ ⟨?_, ht j⟩, hsum⟩,
            fun ⟨ht, hsum⟩ ↦ ⟨⟨fun j h0 ↦ ?_, hsum⟩, fun j ↦ (ht j).2⟩⟩
          · have hle : ∑ w : V, t j w ≤ ∑ w : V, m' w := Finset.sum_le_sum fun w _ ↦ by
              have hw := congrFun hsum w; simp only [Finset.sum_apply] at hw
              rw [← hw]; exact Finset.single_le_sum (f := fun j' ↦ t j' w)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
          · obtain ⟨w, _, hw⟩ := (ht j).2
            have h0w := congrFun h0 w
            simp only [Pi.zero_apply] at h0w
            omega
        rw [hset_eq]
        refine Finset.sum_le_sum fun t ht ↦ le_of_eq ?_
        have hsumt : ∑ j : Fin k, t j = m' := (Finset.mem_filter.mp ht).2
        have hpow : ∏ w : V, ‖lam w‖ ^ m' w = ∏ j : Fin k, ∏ w : V, ‖lam w‖ ^ t j w := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [Finset.prod_pow_eq_pow_sum]
          simpa [Finset.sum_apply] using congrArg (‖lam w‖ ^ ·) (congrFun hsumt w).symm
        rw [hpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ (norm_clusterTerm G lam (t j)).symm

private lemma truncNbrSum_step_u [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ v, DecidablePred (touches G v)] (lam : V → ℂ) {a : V → ℝ} (N : ℕ) (u : V)
    (ih : ∑ m ∈ (clustersLe (V := V) N).filter (touches G u), ‖G.clusterTerm lam m‖ ≤ a u) :
    ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (fun m ↦ 1 ≤ m u),
        (m u : ℝ) * ‖G.clusterTerm lam m‖ ≤ ‖lam u‖ * Real.exp (a u) := by
  classical
  let TN : ℝ := ∑ m ∈ (clustersLe (V := V) N).filter (touches G u), ‖G.clusterTerm lam m‖
  have hsum1 := Finset.sum_le_sum fun m hm ↦ truncNbrSum_term_le G lam N u hm
  rw [← Finset.mul_sum] at hsum1
  have hreidx :
      ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (fun m ↦ 1 ≤ m u),
          ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ)⁻¹ *
            ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦
                (clustersLe (V := V) N).filter (touches G u)).filter
                (fun t ↦ ∑ j : Fin k, t j = Function.update m u (m u - 1)),
              ∏ j : Fin k, ‖G.clusterTerm lam (t j)‖ =
        ∑ m' ∈ clustersLe (V := V) N, ∑ k ∈ Finset.range (N + 1), (k.factorial : ℝ)⁻¹ *
          ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦
              (clustersLe (V := V) N).filter (touches G u)).filter
              (fun t ↦ ∑ j : Fin k, t j = m'),
            ∏ j : Fin k, ‖G.clusterTerm lam (t j)‖ := by
    refine Finset.sum_bij (fun m _ ↦ Function.update m u (m u - 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro m hm; rw [Finset.mem_filter, mem_clustersLe] at hm
      rw [mem_clustersLe, sum_update_sub_one hm.2]; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_filter.mp hm₁).2; have h2 := (Finset.mem_filter.mp hm₂).2
      funext w; have hw := congrFun heq w
      by_cases hwu : w = u
      · subst hwu; simp only [Function.update_self] at hw; omega
      · simpa [Function.update_of_ne hwu] using hw
    · intro m' hm'; rw [mem_clustersLe] at hm'
      have hinv : Function.update (Function.update m' u (m' u + 1)) u
          (Function.update m' u (m' u + 1) u - 1) = m' := funext fun w ↦ by
        by_cases hw : w = u
        · subst hw; simp
        · simp [hw]
      refine ⟨Function.update m' u (m' u + 1), Finset.mem_filter.mpr ⟨mem_clustersLe.mpr ?_,
        by simp⟩, hinv⟩
      have h1 := sum_update_sub_one (m := Function.update m' u (m' u + 1)) (u := u) (by simp)
      rw [hinv] at h1; omega
  rw [hreidx, Finset.sum_comm] at hsum1
  have hinner_le :
      ∑ k ∈ Finset.range (N + 1), ∑ m' ∈ clustersLe (V := V) N, (k.factorial : ℝ)⁻¹ *
          ∑ t ∈ (Fintype.piFinset fun _ : Fin k ↦
              (clustersLe (V := V) N).filter (touches G u)).filter
              (fun t ↦ ∑ j : Fin k, t j = m'), ∏ j : Fin k, ‖G.clusterTerm lam (t j)‖ ≤
        ∑ k ∈ Finset.range (N + 1), TN ^ k / (k.factorial : ℝ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [← Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
      rcases Finset.mem_biUnion.mp ht with ⟨_, _, ht'⟩; exact (Finset.mem_filter.mp ht').1)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq ?_
    exact (Finset.sum_pow' ((clustersLe (V := V) N).filter (touches G u))
      (fun m ↦ ‖G.clusterTerm lam m‖) k).symm
  calc
    _ ≤ ‖lam u‖ * ∑ k ∈ Finset.range (N + 1), TN ^ k / (k.factorial : ℝ) :=
        hsum1.trans (mul_le_mul_of_nonneg_left hinner_le (norm_nonneg _))
    _ ≤ ‖lam u‖ * Real.exp TN :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (N + 1)) (norm_nonneg _)
    _ ≤ ‖lam u‖ * Real.exp (a u) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ih) (norm_nonneg _)

private lemma truncNbrSum_le_of_koteckyPreiss [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ v, DecidablePred (touches G v)] {lam : V → ℂ} {a : V → ℝ}
    (hKP : G.SatisfiesKoteckyPreiss lam a) :
    ∀ (N : ℕ) (v : V),
      ∑ m ∈ (clustersLe (V := V) N).filter (touches G v), ‖G.clusterTerm lam m‖ ≤ a v := by
  classical
  intro N
  induction N with
  | zero =>
    intro v
    have hempty : (clustersLe (V := V) 0).filter (touches G v) = ∅ := by
      ext m; simp only [Finset.mem_filter, mem_clustersLe, touches, Finset.notMem_empty,
        iff_false, not_and, not_exists]
      intro hle u _ hu
      have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u); omega
    rw [hempty, Finset.sum_empty]; exact hKP.1 v
  | succ N ih =>
    intro v
    let nbr : Finset V := Finset.univ.filter fun u : V ↦ u = v ∨ G.Adj v u
    have h1 : ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (touches G v), ‖G.clusterTerm lam m‖ ≤
        ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (touches G v),
          (∑ u ∈ nbr, (m u : ℝ)) * ‖G.clusterTerm lam m‖ := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨u, hu_nbr, hu_pos⟩ := (Finset.mem_filter.mp hm).2
      have hge1 : (1 : ℝ) ≤ ∑ w ∈ nbr, (m w : ℝ) :=
        (show (1 : ℝ) ≤ (m u : ℝ) by exact_mod_cast hu_pos).trans
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_nbr⟩))
      simpa using mul_le_mul_of_nonneg_right hge1 (norm_nonneg (G.clusterTerm lam m))
    have h2 :
        ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (touches G v),
            (∑ u ∈ nbr, (m u : ℝ)) * ‖G.clusterTerm lam m‖ ≤
          ∑ u ∈ nbr, ∑ m ∈ (clustersLe (V := V) (N + 1)).filter (fun m ↦ 1 ≤ m u),
            (m u : ℝ) * ‖G.clusterTerm lam m‖ := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · have hm0 : m u = 0 := by omega
        simp [hm0]
      · exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      · exact le_rfl
    have hKP_v : ∑ u ∈ nbr, ‖lam u‖ * Real.exp (a u) ≤ a v := by
      convert hKP.2 v using 1
      exact Finset.sum_congr (by ext u; simp [nbr]) fun _ _ ↦ rfl
    exact (h1.trans h2).trans
      ((Finset.sum_le_sum fun u _ ↦ truncNbrSum_step_u G lam N u (ih u)).trans hKP_v)

/-- Kotecký–Preiss closed-neighborhood bound: the cluster terms intersecting `{v} ∪ N_G(v)` are
absolutely summable with total norm at most `a v`. -/
theorem koteckyPreiss_neighborhood_sum_le [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) (v : V) :
    Summable (fun m : {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u} ↦
      ‖G.clusterTerm lam m.1‖) ∧
    ∑' m : {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u},
      ‖G.clusterTerm lam m.1‖ ≤ a v := by
  classical
  let S := {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u}
  have hbound : ∀ s : Finset S, ∑ m ∈ s, ‖G.clusterTerm lam m.1‖ ≤ a v := fun s ↦ by
    let N : ℕ := s.sup fun m ↦ ∑ w : V, m.1 w
    have hsub : s.image Subtype.val ⊆ (clustersLe (V := V) N).filter (touches G v) := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hle : ∑ w : V, x.1 w ≤ N := Finset.le_sup (f := fun y : S ↦ ∑ w : V, y.1 w) hx
      exact Finset.mem_filter.mpr ⟨mem_clustersLe.mpr hle, x.2⟩
    have himg : ∑ m ∈ s, ‖G.clusterTerm lam m.1‖ =
        ∑ m ∈ s.image Subtype.val, ‖G.clusterTerm lam m‖ :=
      (Finset.sum_image (f := fun m : V → ℕ ↦ ‖G.clusterTerm lam m‖)
        (fun _ _ _ _ h ↦ Subtype.ext h)).symm
    rw [himg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ norm_nonneg _)).trans
      (truncNbrSum_le_of_koteckyPreiss G hKP N v)
  have hsumm : Summable (fun m : S ↦ ‖G.clusterTerm lam m.1‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound⟩

/-- Kotecký–Preiss pinned bound: the cluster terms containing vertex `v` are absolutely summable
with total norm at most `a v`. -/
theorem koteckyPreiss_pinned_bound [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) (v : V) :
    Summable (fun m : {m : V → ℕ // 1 ≤ m v} ↦ ‖G.clusterTerm lam m.1‖) ∧
    ∑' m : {m : V → ℕ // 1 ≤ m v}, ‖G.clusterTerm lam m.1‖ ≤ a v := by
  classical
  obtain ⟨hsumm, hle⟩ := koteckyPreiss_neighborhood_sum_le G hKP v
  let incl : {m : V → ℕ // 1 ≤ m v} → {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u} :=
    fun m ↦ ⟨m.1, ⟨v, Or.inl rfl, m.2⟩⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u} ↦ x.1) h)
  have hsumm' : Summable (fun m : {m : V → ℕ // 1 ≤ m v} ↦ ‖G.clusterTerm lam m.1‖) :=
    hsumm.comp_injective hinj
  refine ⟨hsumm', hsumm'.tsum_le_of_sum_le fun s ↦ ?_⟩
  have himg : ∑ m ∈ s.image incl, ‖G.clusterTerm lam m.1‖ = ∑ m ∈ s, ‖G.clusterTerm lam m.1‖ :=
    Finset.sum_image (f := fun m : {m : V → ℕ // ∃ u, (u = v ∨ G.Adj v u) ∧ 1 ≤ m u} ↦
      ‖G.clusterTerm lam m.1‖) (fun _ _ _ _ h ↦ hinj h)
  rw [← himg]
  exact (hsumm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)).trans hle

private lemma finset_sum_norm_clusterTerm_le [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) (s : Finset (V → ℕ)) :
    ∑ m ∈ s, ‖G.clusterTerm lam m‖ ≤ ∑ v : V, a v := by
  classical
  have hstep : ∀ m ∈ s, ‖G.clusterTerm lam m‖ ≤
      ∑ v : V, if 1 ≤ m v then ‖G.clusterTerm lam m‖ else 0 := fun m _ ↦ by
    by_cases hm0 : m = 0
    · subst hm0; simp only [clusterTerm_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    · have hex : ∃ v : V, 1 ≤ m v := by
        by_contra hall; push Not at hall
        exact hm0 (funext fun v ↦ by have := hall v; simp only [Pi.zero_apply]; omega)
      obtain ⟨v, hv⟩ := hex
      exact (show ‖G.clusterTerm lam m‖ = if 1 ≤ m v then ‖G.clusterTerm lam m‖ else 0 by
        simp [hv]).le.trans (Finset.single_le_sum
          (f := fun w : V ↦ if 1 ≤ m w then ‖G.clusterTerm lam m‖ else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ v))
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  obtain ⟨hp_summ, hp_le⟩ := koteckyPreiss_pinned_bound G hKP v
  rw [← Finset.sum_filter]
  let sv : Finset {m : V → ℕ // 1 ≤ m v} :=
    (s.filter (fun m : V → ℕ ↦ 1 ≤ m v)).attach.map
      ⟨fun x : {m : V → ℕ // m ∈ s.filter (fun m : V → ℕ ↦ 1 ≤ m v)} ↦
          ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun y : {m : V → ℕ // 1 ≤ m v} ↦ y.1) h)⟩
  have heq : ∑ m ∈ s.filter (fun m : V → ℕ ↦ 1 ≤ m v), ‖G.clusterTerm lam m‖ =
      ∑ x ∈ sv, ‖G.clusterTerm lam x.1‖ := by
    simp only [sv, Finset.sum_map]
    exact (Finset.sum_attach _ _).symm
  rw [heq]; exact (hp_summ.sum_le_tsum sv (fun _ _ ↦ norm_nonneg _)).trans hp_le

/-- Under the Kotecký–Preiss condition, the full cluster series is absolutely summable and hence
summable. -/
theorem koteckyPreiss_summable_clusterTerm [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    Summable (fun m : V → ℕ ↦ ‖G.clusterTerm lam m‖) ∧
    Summable (fun m : V → ℕ ↦ G.clusterTerm lam m) := by
  have hnorm : Summable (fun m : V → ℕ ↦ ‖G.clusterTerm lam m‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (finset_sum_norm_clusterTerm_le G hKP)
  exact ⟨hnorm, hnorm.of_norm⟩

/-- Under the Kotecký–Preiss condition, the total norm sum of cluster terms is bounded by
$\sum_{v \in V} a(v)$. -/
theorem koteckyPreiss_tsum_norm_clusterTerm_le [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    ∑' m : V → ℕ, ‖G.clusterTerm lam m‖ ≤ ∑ v : V, a v :=
  (koteckyPreiss_summable_clusterTerm G hKP).1.tsum_le_of_sum_le
    (finset_sum_norm_clusterTerm_le G hKP)

/-- Under the Kotecký–Preiss condition, the cluster series satisfies
$\|F_G(\lambda)\| \le \sum_{v \in V} a(v)$. -/
theorem koteckyPreiss_norm_clusterSeries_le [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    ‖G.clusterSeries lam‖ ≤ ∑ v : V, a v := by
  rw [clusterSeries_def]
  exact (norm_tsum_le_tsum_norm (koteckyPreiss_summable_clusterTerm G hKP).1).trans
    (koteckyPreiss_tsum_norm_clusterTerm_le G hKP)

/-- Under the Kotecký–Preiss condition, the degree-`k` cluster coefficients are absolutely summable
with $\sum_{k=0}^\infty \|c_k\| \le \sum_{v \in V} a(v)$. -/
theorem koteckyPreiss_summable_norm_clusterDegreeCoeff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    Summable (fun k : ℕ ↦ ‖G.clusterDegreeCoeff lam k‖) ∧
    ∑' k : ℕ, ‖G.clusterDegreeCoeff lam k‖ ≤ ∑ v : V, a v := by
  have hnorm := (koteckyPreiss_summable_clusterTerm G hKP).1
  have hbound : ∀ s : Finset ℕ, ∑ k ∈ s, ‖G.clusterDegreeCoeff lam k‖ ≤ ∑ v : V, a v := fun s ↦ by
    calc
      ∑ k ∈ s, ‖G.clusterDegreeCoeff lam k‖
          ≤ ∑ k ∈ s, ∑ m ∈ clustersOfSize V k, ‖G.clusterTerm lam m‖ :=
            Finset.sum_le_sum fun k _ ↦ by rw [clusterDegreeCoeff_def]; exact norm_sum_le _ _
      _ = ∑ m ∈ s.biUnion (clustersOfSize V), ‖G.clusterTerm lam m‖ := by
            rw [Finset.sum_biUnion fun i _ j _ hij ↦ by
              rw [Function.onFun, Finset.disjoint_left]
              intro m hmi hmj; rw [mem_clustersOfSize] at hmi hmj; exact hij (hmi.symm.trans hmj)]
      _ ≤ ∑' m : V → ℕ, ‖G.clusterTerm lam m‖ := hnorm.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _)
      _ ≤ ∑ v : V, a v := koteckyPreiss_tsum_norm_clusterTerm_le G hKP
  have hsumm := summable_of_sum_le (fun _ ↦ norm_nonneg _) hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound⟩

/-- Under the Kotecký–Preiss condition, the cluster series equals the sum of its homogeneous
degree-`k` components. -/
theorem koteckyPreiss_clusterSeries_eq_tsum_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    G.clusterSeries lam = ∑' k : ℕ, G.clusterDegreeCoeff lam k := by
  have hsumm := (koteckyPreiss_summable_clusterTerm G hKP).2
  let e : (V → ℕ) ≃ Σ k : ℕ, {m : V → ℕ // m ∈ clustersOfSize V k} :=
    { toFun := fun m ↦ ⟨∑ v : V, m v, ⟨m, mem_clustersOfSize.mpr rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, ⟨m, hm⟩⟩ ↦ by
        have hk : ∑ v : V, m v = k := mem_clustersOfSize.mp hm
        exact Sigma.ext hk (by subst hk; rfl) }
  have hsumm' : Summable (fun p : Σ k : ℕ, {m : V → ℕ // m ∈ clustersOfSize V k} ↦
      G.clusterTerm lam p.2.1) := (e.symm.summable_iff).mpr hsumm
  rw [clusterSeries_def, ← e.symm.tsum_eq]
  change ∑' p : Σ k : ℕ, {m : V → ℕ // m ∈ clustersOfSize V k}, G.clusterTerm lam p.2.1 = _
  rw [hsumm'.tsum_sigma' (fun _ ↦ hsumm'.comp_injective sigma_mk_injective)]
  exact tsum_congr fun k ↦ by
    rw [tsum_fintype, clusterDegreeCoeff_def]
    exact Finset.sum_coe_sort (clustersOfSize V k) (fun m ↦ G.clusterTerm lam m)

end KoteckyPreiss

/-! ### 2. Exponential Identity, Non-Vanishing, and Unit-Disk Analyticity -/

section ExponentialAndAnalyticity

variable {V : Type*}

private lemma tsum_pow_eq_tsum_pi {ι : Type*} {f : ι → ℂ} (hf : Summable fun i ↦ ‖f i‖) :
    ∀ k : ℕ,
      (Summable fun t : Fin k → ι ↦ ‖∏ j : Fin k, f (t j)‖) ∧
      (∑' i : ι, f i) ^ k = ∑' t : Fin k → ι, ∏ j : Fin k, f (t j) ∧
      (∑' i : ι, ‖f i‖) ^ k = ∑' t : Fin k → ι, ‖∏ j : Fin k, f (t j)‖ := by
  intro k
  induction k with
  | zero => refine ⟨Summable.of_finite, ?_, ?_⟩ <;> simp
  | succ k ih =>
    obtain ⟨ih_summ, ih_eq, ih_norm⟩ := ih
    let e : (Fin (k + 1) → ι) ≃ ι × (Fin k → ι) :=
      { toFun := fun t ↦ (t 0, fun j ↦ t j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hmul_norm := hf.mul_of_nonneg ih_summ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hprod_eq : ∀ t : Fin (k + 1) → ι,
        ∏ j : Fin (k + 1), f (t j) = f (e t).1 * ∏ j : Fin k, f ((e t).2 j) :=
      fun t ↦ Fin.prod_univ_succ (fun j ↦ f (t j))
    have hsumm : Summable fun t : Fin (k + 1) → ι ↦ ‖∏ j : Fin (k + 1), f (t j)‖ := by
      have : (fun t : Fin (k + 1) → ι ↦ ‖∏ j : Fin (k + 1), f (t j)‖) =
          (fun p : ι × (Fin k → ι) ↦ ‖f p.1‖ * ‖∏ j : Fin k, f (p.2 j)‖) ∘ e :=
        funext fun t ↦ by rw [Function.comp_apply, hprod_eq, norm_mul]
      rw [this]; exact (e.summable_iff).mpr hmul_norm
    refine ⟨hsumm, ?_, ?_⟩
    · rw [pow_succ', ih_eq, tsum_mul_tsum_of_summable_norm hf ih_summ, ← e.tsum_eq]
      exact tsum_congr fun t ↦ (hprod_eq t).symm
    · rw [pow_succ', ih_norm, tsum_mul_tsum_of_summable_norm
        (by simpa [norm_norm] using hf) (by simpa [norm_norm] using ih_summ), ← e.tsum_eq]
      exact tsum_congr fun t ↦ by rw [hprod_eq, norm_mul]

private lemma cexp_clusterSeries_fiber_eval [Fintype V] (G : SimpleGraph V)
    (lam : V → ℂ) (M : V → ℕ) [Decidable (G.incompatGraph M = ⊥)] :
    (∑' p : {p : (Σ k : ℕ, Fin k → {m : V → ℕ // m ≠ 0}) //
        ∑ j : Fin p.1, (p.2 j).1 = M},
        ((p.1.1.factorial : ℂ)⁻¹) * ∏ j : Fin p.1.1, G.clusterTerm lam (p.1.2 j).1) =
      if G.incompatGraph M = ⊥ then ∏ v : V, lam v ^ M v else 0 := by
  classical
  let NZ := {m : V → ℕ // m ≠ 0}
  let finSet : Finset (Σ k : ℕ, Fin k → (V → ℕ)) :=
    (Finset.range ((∑ v : V, M v) + 1)).sigma (clusterTupleSet M)
  let eFin : {p : (Σ k : ℕ, Fin k → NZ) // ∑ j : Fin p.1, (p.2 j).1 = M} ≃ finSet :=
    { toFun := fun ⟨⟨k, t⟩, ht⟩ ↦ ⟨⟨k, fun j ↦ (t j).1⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by
            have h1 : ∀ j : Fin k, 1 ≤ ∑ v : V, (t j).1 v := fun j ↦ by
              have hex : ∃ v : V, 1 ≤ (t j).1 v := by
                by_contra hall; push Not at hall
                exact (t j).2 (funext fun v ↦ by have := hall v; simp only [Pi.zero_apply]; omega)
              obtain ⟨v, hv⟩ := hex
              exact hv.trans (Finset.single_le_sum (f := (t j).1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
            have hsum_eq : ∑ j : Fin k, ∑ v : V, (t j).1 v = ∑ v : V, M v := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun v _ ↦ by
                simpa [Finset.sum_apply] using congrFun ht v
            have hk_le : k ≤ ∑ j : Fin k, ∑ v : V, (t j).1 v := by
              simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ h1 j
            dsimp only; omega),
          mem_clusterTupleSet.mpr ⟨fun j ↦ (t j).2, ht⟩⟩⟩
      invFun := fun ⟨⟨k, t⟩, ht⟩ ↦
        ⟨⟨k, fun j ↦ ⟨t j, (mem_clusterTupleSet.mp (Finset.mem_sigma.mp ht).2).1 j⟩⟩,
          (mem_clusterTupleSet.mp (Finset.mem_sigma.mp ht).2).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← eFin.symm.tsum_eq, tsum_fintype]
  have hF_eq : ∀ x : finSet,
      (((eFin.symm x).1.1.factorial : ℂ)⁻¹) *
          ∏ j : Fin (eFin.symm x).1.1, G.clusterTerm lam ((eFin.symm x).1.2 j).1 =
        (x.1.1.factorial : ℂ)⁻¹ * ∏ j : Fin x.1.1, G.clusterTerm lam (x.1.2 j) :=
    fun _ ↦ rfl
  simp_rw [hF_eq]
  rw [Finset.sum_coe_sort finSet (fun x ↦
    (x.1.factorial : ℂ)⁻¹ * ∏ j : Fin x.1, G.clusterTerm lam (x.2 j)), Finset.sum_sigma]
  have hpull :
      ∑ k ∈ Finset.range ((∑ v : V, M v) + 1), ∑ t ∈ clusterTupleSet M k,
          ((k.factorial : ℂ)⁻¹ * ∏ j : Fin k, G.clusterTerm lam (t j)) =
        (∑ k ∈ Finset.range ((∑ v : V, M v) + 1), (k.factorial : ℂ)⁻¹ *
          ∑ t ∈ clusterTupleSet M k, ∏ j : Fin k,
            (PaperLib.SimpleGraph.ursellSum (G.incompatGraph (t j)) : ℂ) /
              ∏ v : V, ((t j v).factorial : ℂ)) *
        ∏ v : V, lam v ^ M v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, mul_assoc, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
    have hsumt : ∑ j : Fin k, t j = M := (mem_clusterTupleSet.mp ht).2
    have hpow : ∏ v : V, lam v ^ M v = ∏ j : Fin k, ∏ v : V, lam v ^ t j v := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [Finset.prod_pow_eq_pow_sum]
      simpa [Finset.sum_apply] using congrArg (lam v ^ ·) (congrFun hsumt v).symm
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [clusterTerm_def, clusterCoeff_def]; push_cast; rfl
  have hmaster : ∀ k : ℕ,
      (k.factorial : ℂ)⁻¹ * ∑ t ∈ clusterTupleSet M k, ∏ j : Fin k,
          (PaperLib.SimpleGraph.ursellSum (G.incompatGraph (t j)) : ℂ) /
            ∏ v : V, ((t j v).factorial : ℂ) =
        (∏ v : V, ((M v).factorial : ℂ))⁻¹ *
          ∑ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (M v))) with P.parts.card = k,
            ∏ B ∈ P.parts, (PaperLib.SimpleGraph.ursellSum ((G.incompatGraph M).induce
              (B : Set (Σ v : V, Fin (M v)))) : ℂ) := fun k ↦ by
    rw [← finpartition_sum_eq_sum_ordered_tuples M k
      (fun r ↦ (PaperLib.SimpleGraph.ursellSum (G.incompatGraph r) : ℂ))]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun B _ ↦ by
      rw [PaperLib.SimpleGraph.Iso.ursellSum_eq (G.incompatGraphInduceIso M B)])
  have hcard_le : ∀ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (M v))),
      P.parts.card ∈ Finset.range ((∑ v : V, M v) + 1) := fun P ↦ by
    rw [Finset.mem_range]; have := P.card_parts_le_card
    have hcu : (Finset.univ : Finset (Σ v : V, Fin (M v))).card = ∑ v : V, M v := by
      simp [Fintype.card_sigma]
    omega
  have hmayerC :
      (∑ P : Finpartition (Finset.univ : Finset (Σ v : V, Fin (M v))),
          ∏ B ∈ P.parts, (PaperLib.SimpleGraph.ursellSum ((G.incompatGraph M).induce
            (B : Set (Σ v : V, Fin (M v)))) : ℂ)) =
        if G.incompatGraph M = ⊥ then (1 : ℂ) else 0 := by
    exact_mod_cast sum_finpartition_prod_ursellSum (G.incompatGraph M)
  rw [hpull]; simp_rw [hmaster, ← Finset.mul_sum]
  rw [Finset.sum_fiberwise_of_maps_to (fun P _ ↦ hcard_le P), hmayerC]
  split_ifs with hbot
  · have hfac1 : ∏ v : V, ((M v).factorial : ℂ) = 1 := Finset.prod_eq_one fun v _ ↦ by
      have := ((incompatGraph_eq_bot_iff G M).mp hbot).1 v
      interval_cases (M v) <;> simp
    simp [hfac1]
  · simp

/-- The exponential identity: under the Kotecký–Preiss condition,
$\exp(F_G(\lambda)) = Z_G(\lambda)$. -/
theorem cexp_clusterSeries_eq_hardcorePartitionFn [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    Complex.exp (G.clusterSeries lam) = G.hardcorePartitionFn lam := by
  classical
  let NZ := {m : V → ℕ // m ≠ 0}
  let f : NZ → ℂ := fun m ↦ G.clusterTerm lam m.1
  have hf_norm : Summable fun m : NZ ↦ ‖f m‖ :=
    (koteckyPreiss_summable_clusterTerm G hKP).1.comp_injective Subtype.val_injective
  let F : (Σ k : ℕ, Fin k → NZ) → ℂ := fun p ↦
    ((p.1.factorial : ℂ)⁻¹) * ∏ j : Fin p.1, f (p.2 j)
  have hF_summ : Summable F := Summable.of_norm <|
    (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun k ↦ by
          simpa only [F, norm_mul, norm_inv, Complex.norm_natCast] using
            (tsum_pow_eq_tsum_pi hf_norm k).1.mul_left ((k.factorial : ℝ)⁻¹),
        by
          have hts : ∀ k : ℕ, ∑' t : Fin k → NZ, ‖F ⟨k, t⟩‖ =
              (∑' m : NZ, ‖f m‖) ^ k / (k.factorial : ℝ) := fun k ↦ by
            simp only [F, norm_mul, norm_inv, Complex.norm_natCast]
            rw [tsum_mul_left, ← (tsum_pow_eq_tsum_pi hf_norm k).2.2, div_eq_inv_mul]
          simp_rw [hts]; exact Real.summable_pow_div_factorial (∑' m : NZ, ‖f m‖)⟩
  have hexp_sig : Complex.exp (G.clusterSeries lam) = ∑' p : (Σ k : ℕ, Fin k → NZ), F p := by
    rw [clusterSeries_eq_tsum_ne_zero, Complex.exp_eq_exp_ℂ,
      congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) _,
      hF_summ.tsum_sigma' (fun _ ↦ hF_summ.comp_injective sigma_mk_injective)]
    refine tsum_congr fun k ↦ ?_
    simp only [F, div_eq_inv_mul, tsum_mul_left]
    exact congrArg ((k.factorial : ℂ)⁻¹ * ·) (tsum_pow_eq_tsum_pi hf_norm k).2.1
  let tot : (Σ k : ℕ, Fin k → NZ) → (V → ℕ) := fun p ↦ ∑ j : Fin p.1, (p.2 j).1
  let eTot : (Σ k : ℕ, Fin k → NZ) ≃ Σ M : V → ℕ, {p : (Σ k : ℕ, Fin k → NZ) // tot p = M} :=
    { toFun := fun p ↦ ⟨tot p, ⟨p, rfl⟩⟩, invFun := fun q ↦ q.2.1,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, hp⟩⟩ ↦ by subst hp; rfl }
  have hF_tot : Summable (fun q : Σ M : V → ℕ, {p : (Σ k : ℕ, Fin k → NZ) // tot p = M} ↦
      F q.2.1) := (eTot.symm.summable_iff).mpr hF_summ
  have hgrp : Complex.exp (G.clusterSeries lam) =
      ∑' M : V → ℕ, ∑' p : {p : (Σ k : ℕ, Fin k → NZ) // tot p = M}, F p.1 := by
    rw [hexp_sig, ← eTot.symm.tsum_eq]
    exact hF_tot.tsum_sigma' (fun _ ↦ hF_tot.comp_injective sigma_mk_injective)
  rw [hgrp]
  have hfib_eval : ∀ M : V → ℕ,
      (∑' p : {p : (Σ k : ℕ, Fin k → NZ) // tot p = M}, F p.1) =
        if G.incompatGraph M = ⊥ then ∏ v : V, lam v ^ M v else 0 :=
    fun M ↦ cexp_clusterSeries_fiber_eval G lam M
  simp_rw [hfib_eval]
  let ind : Finset V → (V → ℕ) := fun I v ↦ if v ∈ I then 1 else 0
  have hind_inj : Function.Injective ind := fun I₁ I₂ h ↦ by
    ext v; have hv := congrFun h v
    by_cases h1 : v ∈ I₁ <;> by_cases h2 : v ∈ I₂ <;> simp [ind, h1, h2] at hv ⊢
  have hsupp : Function.support (fun M : V → ℕ ↦
      if G.incompatGraph M = ⊥ then ∏ v : V, lam v ^ M v else 0) ⊆
      (G.indepFinsets.image ind : Set (V → ℕ)) := by
    intro M hM
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hM
    obtain ⟨hle1, hedge⟩ := (incompatGraph_eq_bot_iff G M).mp hM.1
    let I : Finset V := Finset.univ.filter fun v ↦ M v = 1
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨I, ?_, funext fun v ↦ ?_⟩)
    · rw [mem_indepFinsets, isIndepSet_iff]
      intro u hu v hv _ hadj
      simp only [Finset.mem_coe, I, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rcases hedge u v hadj with h0 | h0 <;> omega
    · have := hle1 v; simp only [ind, I, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hv <;> [exact hv.symm; omega]
  rw [tsum_eq_sum (s := G.indepFinsets.image ind)
    (fun M hM ↦ by by_contra hne; exact hM (hsupp hne)),
    Finset.sum_image (fun _ _ _ _ h ↦ hind_inj h), hardcorePartitionFn_def]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hbot : G.incompatGraph (ind I) = ⊥ := (incompatGraph_eq_bot_iff G (ind I)).mpr
    ⟨fun v ↦ by simp only [ind]; split_ifs <;> omega, fun u v huv ↦ by
      have hIs := (isIndepSet_iff _).mp ((G.mem_indepFinsets I).mp hI)
      by_cases hu : u ∈ I
      · have hv : v ∉ I := fun hv ↦ hIs hu hv huv.ne huv
        exact Or.inr (by simp [ind, hv])
      · exact Or.inl (by simp [ind, hu])⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hbot h, ← Finset.prod_subset (Finset.subset_univ I)
    (fun v _ hv ↦ by simp [ind, hv])]
  exact Finset.prod_congr rfl fun v hv ↦ by simp [ind, hv]

/-- Non-vanishing of the hardcore partition function in the Kotecký–Preiss convergence region. -/
theorem hardcorePartitionFn_ne_zero_of_koteckyPreiss [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    G.hardcorePartitionFn lam ≠ 0 := by
  rw [← cexp_clusterSeries_eq_hardcorePartitionFn G hKP]
  exact Complex.exp_ne_zero _

/-- Scaling a Kotecký–Preiss fugacity vector by any `z : ℂ` with `‖z‖ ≤ 1` preserves the
Kotecký–Preiss condition with the same weight function `a`. -/
theorem satisfiesKoteckyPreiss_smul [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    G.SatisfiesKoteckyPreiss (fun v ↦ z * lam v) a := by
  classical
  refine ⟨hKP.1, fun v ↦ (Finset.sum_le_sum fun u _ ↦ ?_).trans (hKP.2 v)⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hz

/-- Power-series identity on the closed unit disk: under the Kotecký–Preiss condition,
$F_G(z \cdot \lambda) = \sum_{k=0}^{\infty} c_k(\lambda) z^k$ for all $\|z\| \le 1$. -/
theorem clusterSeries_smul_eq_tsum_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    G.clusterSeries (fun v ↦ z * lam v) = ∑' k : ℕ, G.clusterDegreeCoeff lam k * z ^ k := by
  rw [koteckyPreiss_clusterSeries_eq_tsum_degree G (satisfiesKoteckyPreiss_smul G hKP hz)]
  refine tsum_congr fun k ↦ ?_
  rw [clusterDegreeCoeff_def, clusterDegreeCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [mem_clustersOfSize] at hm
  rw [clusterTerm_def, clusterTerm_def]
  have hprod : ∏ v : V, (z * lam v) ^ m v = (∏ v : V, lam v ^ m v) * z ^ k := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm, mul_comm]
  rw [hprod, mul_assoc]

/-- Analyticity on the open unit disk: under the Kotecký–Preiss condition,
$z \mapsto F_G(z \cdot \lambda)$ is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_clusterSeries_smul_of_koteckyPreiss [Fintype V] (G : SimpleGraph V)
    {lam : V → ℂ} {a : V → ℝ} (hKP : G.SatisfiesKoteckyPreiss lam a) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ G.clusterSeries (fun v ↦ z * lam v)) (Metric.ball 0 1) := by
  classical
  let c : ℕ → ℂ := G.clusterDegreeCoeff lam
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hsumm_c := koteckyPreiss_summable_norm_clusterDegreeCoeff G hKP
  have hr : (1 : ENNReal) ≤ p.radius :=
    p.le_radius_of_bound (∑ v : V, a v) fun n ↦ by
      have hnorm_p : ‖p n‖ = ‖c n‖ := FormalMultilinearSeries.ofScalars_norm ℂ c n
      have hcn_le : ‖c n‖ ≤ ∑ v : V, a v :=
        (hsumm_c.1.le_tsum n (fun _ _ ↦ norm_nonneg _)).trans hsumm_c.2
      simpa only [NNReal.coe_one, one_pow, mul_one, hnorm_p] using hcn_le
  have hfps : HasFPowerSeriesOnBall (fun z : ℂ ↦ G.clusterSeries (fun v ↦ z * lam v)) p 0 1 :=
    { r_le := hr
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        have hy1 : ‖y‖ ≤ 1 := by
          rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
          exact (ENNReal.ofReal_lt_one.mp hy).le
        have hsum_y : Summable fun k : ℕ ↦ c k * y ^ k := Summable.of_norm <|
          hsumm_c.1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy1)
        have hterm : (fun k : ℕ ↦ (p k) fun _ ↦ y) = fun k : ℕ ↦ c k * y ^ k :=
          funext fun k ↦ by simp [p, mul_comm]
        rw [zero_add, hterm, clusterSeries_smul_eq_tsum_degree G hKP hy1]
        exact hsum_y.hasSum }
  have hball : Metric.ball (0 : ℂ) 1 = Metric.eball (0 : ℂ) 1 := by
    ext z
    simp only [Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right,
      ← ofReal_norm, ENNReal.ofReal_lt_one]
  rw [hball]
  exact hfps.analyticOnNhd

end ExponentialAndAnalyticity

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive single-vertex witness: `lam = e⁻¹` and `a = 1` satisfy the Kotecký–Preiss condition
on a single vertex. -/
theorem satisfiesKoteckyPreiss_fin_one :
    (⊥ : SimpleGraph (Fin 1)).SatisfiesKoteckyPreiss
      (fun _ ↦ (Real.exp (-1) : ℂ)) (fun _ ↦ 1) := by
  rw [satisfiesKoteckyPreiss_iff]
  refine ⟨fun _ ↦ zero_le_one, fun v ↦ ?_⟩
  have hnbr : (⊥ : SimpleGraph (Fin 1)).neighborFinset v = ∅ := by ext u; simp
  rw [hnbr, Finset.sum_insert (Finset.notMem_empty v), Finset.sum_empty, add_zero,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

/-- Single-vertex exponential identity witness: `exp(F(e⁻¹)) = 1 + e⁻¹`. -/
theorem cexp_clusterSeries_fin_one :
    Complex.exp ((⊥ : SimpleGraph (Fin 1)).clusterSeries (fun _ ↦ (Real.exp (-1) : ℂ))) =
      1 + (Real.exp (-1) : ℂ) := by
  rw [cexp_clusterSeries_eq_hardcorePartitionFn _ satisfiesKoteckyPreiss_fin_one,
    hardcorePartitionFn_bot_fin_one]

/-- Positive two-vertex complete-graph witness: `lam = e⁻¹ / 2` and `a = 1` satisfy the
Kotecký–Preiss condition on $K_2$. -/
theorem satisfiesKoteckyPreiss_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).SatisfiesKoteckyPreiss
      (fun _ ↦ ((Real.exp (-1) / 2 : ℝ) : ℂ)) (fun _ ↦ 1) := by
  rw [satisfiesKoteckyPreiss_iff]
  refine ⟨fun _ ↦ zero_le_one, fun v ↦ ?_⟩
  have hset : insert v ((⊤ : SimpleGraph (Fin 2)).neighborFinset v) = Finset.univ := by
    ext u; simp only [Finset.mem_insert, mem_neighborFinset, top_adj, Finset.mem_univ, iff_true]
    exact (eq_or_ne u v).imp id Ne.symm
  rw [hset, Fin.sum_univ_two, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have he : Real.exp (-1) / 2 * Real.exp 1 = 1 / 2 := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  linarith

/-- Non-vanishing witness on $K_2$ derived from the Kotecký–Preiss criterion. -/
theorem hardcorePartitionFn_top_fin_two_ne_zero :
    (⊤ : SimpleGraph (Fin 2)).hardcorePartitionFn
      (fun _ ↦ ((Real.exp (-1) / 2 : ℝ) : ℂ)) ≠ 0 :=
  hardcorePartitionFn_ne_zero_of_koteckyPreiss _ satisfiesKoteckyPreiss_top_fin_two

/-- Negative witness: at the zero-locus fugacity `lam = -1` on a single vertex, no weight function
`a : Fin 1 → ℝ` can satisfy the Kotecký–Preiss condition. -/
theorem not_satisfiesKoteckyPreiss_fin_one_neg_one :
    ¬ ∃ a : Fin 1 → ℝ,
      (⊥ : SimpleGraph (Fin 1)).SatisfiesKoteckyPreiss (fun _ ↦ (-1 : ℂ)) a := by
  rintro ⟨a, hKP⟩
  exact hardcorePartitionFn_ne_zero_of_koteckyPreiss _ hKP hardcorePartitionFn_bot_fin_one_neg_one

end Witnesses

end SimpleGraph
