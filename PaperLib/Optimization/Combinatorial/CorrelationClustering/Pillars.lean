module

public import PaperLib.Optimization.Combinatorial.CorrelationClustering.Preclustering
public import PaperLib.Optimization.Combinatorial.CorrelationClustering.Rounding
public import Mathlib.Basic.NNReal.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Published Structural and Rounding Results for Correlation Clustering

Preclustering existence theorem and Cluster LP hybrid rounding approximation theorem (both proved
unconditionally under standard Lean axioms), together with corollaries, base-case verifications,
and sharpness counterexamples for correlation clustering:

- `cohenAddad_preclustering_exists` (Cohen-Addad, Lolck, Pilipczuk, Thorup, Yan, and Zhang,
  STOC 2024, Theorem 7) and its bounded-parameter corollary `cohenAddad_preclustering_exists_half`,
  both proved under standard Lean axioms via greedy cluster peeling and clean/dirty decomposition.
- `cao_clusterLP_hybridRounding_ratio` (Cao, Cohen-Addad, Lee, Li, Newman, and Vogl, STOC 2024,
  Theorem 56) and its pairwise-objective slack corollary
  `cao_clusterLP_hybridRounding_ratio_add_eps`, both proved under standard Lean axioms via the
  correlated pivot charging inequality and convex combination with Cluster-Based Rounding.
- Base-case and sharpness theorems proved strictly under standard Lean axioms:
  `cohenAddad_preclustering_base_optCost_eq_zero`, `not_empty_preclustering_approx_path3`,
  `not_cohenAddad_preclustering_unit_cost_constant`, `cao_clusterLP_hybridRounding_base_fin3`,
  and `not_cao_clusterLP_hybridRounding_without_feasible`.
-/

public section

namespace PaperLib.Optimization.CorrelationClustering

open Finset SimpleGraph

universe u

/-! ### Preclustering existence theorem and bounded-parameter corollary -/

private lemma card_interedges_eq_sum_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) :
    #(H.interedges A B) = ∑ v ∈ A, #(H.neighborFinset v ∩ B) := by
  simp only [SimpleGraph.interedges_def, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_filter]; congr 1; ext u; simp [and_comm]

private lemma card_compl_neighborFinset_inter_eq_negDegIn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    #(Gᶜ.neighborFinset v ∩ S) = negDegIn G v S := by
  rw [negDegIn_def]; congr 1; ext u
  simp only [mem_inter, mem_neighborFinset, compl_adj, mem_filter]
  exact ⟨fun ⟨⟨hne, hnadj⟩, huS⟩ ↦ ⟨huS, hne.symm, hnadj⟩,
    fun ⟨huS, hne, hnadj⟩ ↦ ⟨⟨hne.symm, hnadj⟩, huS⟩⟩

private lemma clusterCost_eq_half_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    clusterCost G S =
      (1 / 2 : ℝ) * ∑ v ∈ S,
        (((posDeg G v - posDegIn G v S : ℕ) : ℝ) + (negDegIn G v S : ℝ)) := by
  have hpos : #(G.interedges S Sᶜ) = ∑ v ∈ S, (posDeg G v - posDegIn G v S) := by
    rw [card_interedges_eq_sum_neighbor]
    refine sum_congr rfl fun v hv ↦ ?_
    have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦ (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2
    have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ Sᶜ) = G.neighborFinset v := by
      ext u; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hcard : #(G.neighborFinset v ∩ S) + #(G.neighborFinset v ∩ Sᶜ) = G.degree v := by
      rw [← card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree]
    rw [posDeg_def, posDegIn_def]; simp only [hv, ↓reduceIte]; omega
  have hneg : #(Gᶜ.interedges S S) = ∑ v ∈ S, negDegIn G v S := by
    rw [card_interedges_eq_sum_neighbor]
    exact sum_congr rfl fun v _ ↦ card_compl_neighborFinset_inter_eq_negDegIn G v S
  rw [clusterCost_def, hpos, hneg]
  push_cast
  rw [sum_add_distrib]
  ring

private lemma card_interedges_union_right {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B₁ B₂ : Finset V) (hdisj : Disjoint B₁ B₂) :
    #(H.interedges A (B₁ ∪ B₂)) = #(H.interedges A B₁) + #(H.interedges A B₂) := by
  have hunion : H.interedges A (B₁ ∪ B₂) = H.interedges A B₁ ∪ H.interedges A B₂ := by
    ext ⟨u, v⟩; simp only [H.mk_mem_interedges_iff, mem_union]; tauto
  have hd : Disjoint (H.interedges A B₁) (H.interedges A B₂) :=
    Finset.disjoint_left.mpr fun ⟨_, v⟩ h1 h2 ↦
      Finset.disjoint_left.mp hdisj (H.mk_mem_interedges_iff.mp h1).2.1
        (H.mk_mem_interedges_iff.mp h2).2.1
  rw [hunion, card_union_of_disjoint hd]

private lemma card_interedges_union_left {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A₁ A₂ B : Finset V) (hdisj : Disjoint A₁ A₂) :
    #(H.interedges (A₁ ∪ A₂) B) = #(H.interedges A₁ B) + #(H.interedges A₂ B) := by
  have hunion : H.interedges (A₁ ∪ A₂) B = H.interedges A₁ B ∪ H.interedges A₂ B := by
    ext ⟨u, v⟩; simp only [H.mk_mem_interedges_iff, mem_union]; tauto
  have hd : Disjoint (H.interedges A₁ B) (H.interedges A₂ B) :=
    Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦
      Finset.disjoint_left.mp hdisj (H.mk_mem_interedges_iff.mp h1).1
        (H.mk_mem_interedges_iff.mp h2).1
  rw [hunion, card_union_of_disjoint hd]

private lemma card_compl_interedges_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    #(Gᶜ.interedges S S) = #(Gᶜ.interedges (S.erase v) (S.erase v)) + 2 * negDegIn G v S := by
  set T := S.erase v
  have hvT : v ∉ T := notMem_erase v S
  have hS : S = {v} ∪ T := by
    rw [singleton_union, insert_erase hv]
  have hdisj : Disjoint ({v} : Finset V) T := disjoint_singleton_left.mpr hvT
  have hvv : #(Gᶜ.interedges {v} {v}) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h
    rcases Gᶜ.mk_mem_interedges_iff.mp h with ⟨ha, hb, hadj⟩
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at hadj
    exact Gᶜ.loopless.irrefl v hadj
  have hcomm : #(Gᶜ.interedges T {v}) = #(Gᶜ.interedges {v} T) := by
    have : Std.Symm Gᶜ.Adj := Gᶜ.symm
    exact Rel.card_interedges_comm T {v}
  have hvT_eq : #(Gᶜ.interedges {v} T) = negDegIn G v S := by
    have himg : Gᶜ.interedges {v} T =
        (S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u).image (fun u ↦ (v, u)) := by
      ext ⟨a, b⟩
      simp only [Gᶜ.mk_mem_interedges_iff, mem_singleton, T, mem_erase, compl_adj,
        mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨hbv, hbS⟩, _, hnadj⟩
        exact ⟨b, ⟨hbS, hbv, hnadj⟩, rfl, rfl⟩
      · rintro ⟨u, ⟨huS, huv, hnadj⟩, rfl, rfl⟩
        exact ⟨rfl, ⟨huv, huS⟩, huv.symm, hnadj⟩
    rw [himg, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), negDegIn_def]
  conv_lhs => rw [hS]
  rw [card_interedges_union_left Gᶜ {v} T ({v} ∪ T) hdisj,
    card_interedges_union_right Gᶜ {v} {v} T hdisj,
    card_interedges_union_right Gᶜ T {v} T hdisj,
    hvv, hcomm, hvT_eq]
  omega

private lemma clusterCost_erase_add_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    clusterCost G (S.erase v) + clusterCost G {v} - clusterCost G S =
      ((posDegIn G v S : ℝ) - 1) - (negDegIn G v S : ℝ) := by
  set T := S.erase v
  have hvT : v ∉ T := notMem_erase v S
  have hS : S = {v} ∪ T := by rw [singleton_union, insert_erase hv]
  have hdisj_vT : Disjoint ({v} : Finset V) T := disjoint_singleton_left.mpr hvT
  have hTc : Tᶜ = Sᶜ ∪ {v} := by
    ext u; simp only [T, mem_compl, mem_erase, mem_union, mem_singleton]
    by_cases huv : u = v
    · subst huv; simp [hv]
    · simp [huv]
  have hvc : ({v} : Finset V)ᶜ = Sᶜ ∪ T := by
    ext u; simp only [T, mem_compl, mem_singleton, mem_union, mem_erase]
    by_cases huS : u ∈ S <;> by_cases huv : u = v <;> simp [huS, huv, hv]
  have hdisj_Sc_v : Disjoint Sᶜ ({v} : Finset V) :=
    disjoint_singleton_right.mpr (mem_compl.not.mpr (not_not.mpr hv))
  have hdisj_Sc_T : Disjoint Sᶜ T :=
    Finset.disjoint_left.mpr fun u hu1 hu2 ↦ mem_compl.mp hu1 (erase_subset v S hu2)
  have hcomm : #(G.interedges T {v}) = #(G.interedges {v} T) := by
    have : Std.Symm G.Adj := G.symm
    exact Rel.card_interedges_comm T {v}
  have hvT_pos : #(G.interedges {v} T) = posDegIn G v S - 1 := by
    rw [card_interedges_eq_sum_neighbor, sum_singleton, posDegIn_def]
    simp only [hv, ↓reduceIte, Nat.add_sub_cancel]
    congr 1; ext u; simp only [T, mem_inter, mem_neighborFinset, mem_erase]
    exact ⟨fun ⟨hadj, _, huS⟩ ↦ ⟨hadj, huS⟩,
      fun ⟨hadj, huS⟩ ↦ ⟨hadj, (G.ne_of_adj hadj).symm, huS⟩⟩
  have hS_split : #(G.interedges S Sᶜ) = #(G.interedges {v} Sᶜ) + #(G.interedges T Sᶜ) := by
    rw [← card_interedges_union_left G {v} T Sᶜ hdisj_vT, ← hS]
  have hpos_id : #(G.interedges T Tᶜ) + #(G.interedges {v} ({v} : Finset V)ᶜ) =
      #(G.interedges S Sᶜ) + 2 * (posDegIn G v S - 1) := by
    rw [hTc, hvc, card_interedges_union_right G T Sᶜ {v} hdisj_Sc_v,
      card_interedges_union_right G {v} Sᶜ T hdisj_Sc_T, hcomm, hvT_pos, hS_split]
    omega
  have hneg_id := card_compl_interedges_erase G hv
  have hneg_v : #(Gᶜ.interedges {v} {v}) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ h
    rcases Gᶜ.mk_mem_interedges_iff.mp h with ⟨ha, hb, hadj⟩
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at hadj
    exact Gᶜ.loopless.irrefl v hadj
  have h1le : 1 ≤ posDegIn G v S := one_le_posDegIn_of_mem G hv
  have hposR : (#(G.interedges T Tᶜ) : ℝ) + (#(G.interedges {v} ({v} : Finset V)ᶜ) : ℝ) =
      (#(G.interedges S Sᶜ) : ℝ) + 2 * ((posDegIn G v S : ℝ) - 1) := by
    have hcast : ((#(G.interedges T Tᶜ) + #(G.interedges {v} ({v} : Finset V)ᶜ) : ℕ) : ℝ) =
        ((#(G.interedges S Sᶜ) + 2 * (posDegIn G v S - 1) : ℕ) : ℝ) := by exact_mod_cast hpos_id
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub h1le, Nat.cast_one] at hcast
    exact hcast
  have hnegR : (#(Gᶜ.interedges S S) : ℝ) =
      (#(Gᶜ.interedges T T) : ℝ) + 2 * (negDegIn G v S : ℝ) := by exact_mod_cast hneg_id
  rw [clusterCost_def, clusterCost_def, clusterCost_def, hneg_v, Nat.cast_zero]
  linarith

private lemma exists_peeled_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε₀ : 0 < ε) (hε_le : ε ≤ 1 / 64) :
    ∀ (n : ℕ) (S : Finset V), #S = n → S.Nonempty →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧
        (1 < #T → ∀ v ∈ T,
          2 * ε * (posDeg G v : ℝ) ≤ (#T : ℝ) ∧
          2 * ε * (posDeg G v : ℝ) ≤ (posDegIn G v T : ℝ) - (negDegIn G v T : ℝ)) ∧
        clusterCost G T + ∑ w ∈ S \ T, clusterCost G {w} - clusterCost G S ≤
          8 * ε * (∑ w ∈ S \ T, clusterCost G {w}) +
            8 * ε * (#(Gᶜ.interedges S S) : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSne
    by_cases hgood : 1 < #S → ∀ v ∈ S,
        2 * ε * (posDeg G v : ℝ) ≤ (#S : ℝ) ∧
        2 * ε * (posDeg G v : ℝ) ≤ (posDegIn G v S : ℝ) - (negDegIn G v S : ℝ)
    · refine ⟨S, Subset.rfl, hSne, hgood, ?_⟩
      rw [sdiff_self, Finset.bot_eq_empty, sum_empty, add_zero, sub_self, mul_zero, zero_add]
      positivity
    · push Not at hgood
      rcases hgood with ⟨hgt1, v, hvS, hbad⟩
      set S' := S.erase v
      have hcard' : #S' = n - 1 := by rw [card_erase_of_mem hvS, hcard]
      have hlt : n - 1 < n := by omega
      have hS'ne : S'.Nonempty := card_pos.mp (by rw [card_erase_of_mem hvS]; omega)
      obtain ⟨T, hTS', hTne, hTgood, hTcost⟩ := ih (n - 1) hlt S' hcard' hS'ne
      have hTS : T ⊆ S := hTS'.trans (erase_subset v S)
      have hv_notT : v ∉ T := fun hvT ↦ notMem_erase v S (hTS' hvT)
      have hsdiff : S \ T = insert v (S' \ T) := by
        ext w; simp only [S', mem_sdiff, mem_insert, mem_erase]
        by_cases hwv : w = v
        · subst hwv; simp [hvS, hv_notT]
        · simp [hwv]
      have hv_not_sdiff : v ∉ S' \ T := fun h ↦ notMem_erase v S (mem_sdiff.mp h).1
      have hsum_sdiff : ∑ w ∈ S \ T, clusterCost G {w} =
          clusterCost G {v} + ∑ w ∈ S' \ T, clusterCost G {w} := by
        rw [hsdiff, sum_insert hv_not_sdiff]
      have hstep_eq := clusterCost_erase_add_singleton G hvS
      have hneg_eq : (#(Gᶜ.interedges S S) : ℝ) =
          (#(Gᶜ.interedges S' S') : ℝ) + 2 * (negDegIn G v S : ℝ) := by
        exact_mod_cast card_compl_interedges_erase G hvS
      have hpart : (posDegIn G v S : ℝ) + (negDegIn G v S : ℝ) = (#S : ℝ) := by
        exact_mod_cast posDegIn_add_negDegIn_eq_card G v S
      have hSge2 : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hgt1
      have hsing : clusterCost G {v} = ((posDeg G v : ℝ) - 1) / 2 :=
        clusterCost_singleton_eq_posDeg G v
      have hcost_nn : 0 ≤ clusterCost G {v} := clusterCost_nonneg G {v}
      have hneg_nn : (0 : ℝ) ≤ (negDegIn G v S : ℝ) := Nat.cast_nonneg _
      have hstep_le : ((posDegIn G v S : ℝ) - 1) - (negDegIn G v S : ℝ) ≤
          8 * ε * clusterCost G {v} + 16 * ε * (negDegIn G v S : ℝ) := by
        by_cases hrule1 : (#S : ℝ) < 2 * ε * (posDeg G v : ℝ)
        · have hd2 : (2 : ℝ) ≤ (posDeg G v : ℝ) := by nlinarith
          have hpos_le : (posDeg G v : ℝ) ≤ 2 * ((posDeg G v : ℝ) - 1) := by linarith
          nlinarith
        · push Not at hrule1
          have hrule2 : (posDegIn G v S : ℝ) - (negDegIn G v S : ℝ) <
              2 * ε * (posDeg G v : ℝ) := hbad hrule1
          by_cases hdeg : 2 * (#S : ℝ) < (posDeg G v : ℝ)
          · have hd2 : (2 : ℝ) ≤ (posDeg G v : ℝ) := by linarith
            have hpos_le : (posDeg G v : ℝ) ≤ 2 * ((posDeg G v : ℝ) - 1) := by linarith
            nlinarith
          · push Not at hdeg
            have hdiff : (posDegIn G v S : ℝ) - (negDegIn G v S : ℝ) < 4 * ε * (#S : ℝ) := by
              nlinarith
            have hneg_big : (#S : ℝ) ≤ 4 * (negDegIn G v S : ℝ) := by nlinarith
            nlinarith
      refine ⟨T, hTS, hTne, hTgood, ?_⟩
      rw [hsum_sdiff, hneg_eq]
      linarith

private lemma exists_peeled_clustering {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε₀ : 0 < ε) (hε_le : ε ≤ 1 / 64) :
    ∃ C : Finpartition (Finset.univ : Finset V),
      clusteringCost G C ≤ (1 + 48 * ε) * optCost G ∧
      ∀ P ∈ C.parts, 1 < #P → ∀ v ∈ P,
        2 * ε * (posDeg G v : ℝ) ≤ (#P : ℝ) ∧
        2 * ε * (posDeg G v : ℝ) ≤ (posDegIn G v P : ℝ) - (negDegIn G v P : ℝ) := by
  classical
  let O := optClustering G
  let core : Finset V → Finset V := fun S ↦
    if h : S.Nonempty then (exists_peeled_subset G hε₀ hε_le #S S rfl h).choose else ∅
  have hcore_spec : ∀ S ∈ O.parts,
      core S ⊆ S ∧ (core S).Nonempty ∧
      (1 < #(core S) → ∀ v ∈ core S,
        2 * ε * (posDeg G v : ℝ) ≤ (#(core S) : ℝ) ∧
        2 * ε * (posDeg G v : ℝ) ≤ (posDegIn G v (core S) : ℝ) - (negDegIn G v (core S) : ℝ)) ∧
      clusterCost G (core S) + ∑ w ∈ S \ core S, clusterCost G {w} - clusterCost G S ≤
        8 * ε * (∑ w ∈ S \ core S, clusterCost G {w}) +
          8 * ε * (#(Gᶜ.interedges S S) : ℝ) := fun S hS ↦ by
    have hne := O.nonempty_of_mem_parts hS
    simp only [core, hne, ↓reduceDIte]
    exact (exists_peeled_subset G hε₀ hε_le #S S rfl hne).choose_spec
  let coreParts : Finset (Finset V) := O.parts.image core
  let singParts : Finset (Finset V) :=
    O.parts.biUnion fun S ↦ (S \ core S).image fun v ↦ ({v} : Finset V)
  have hcore_inj : Set.InjOn core (O.parts : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    by_contra hne
    obtain ⟨v, hv⟩ := (hcore_spec S₁ hS₁).2.1
    exact Finset.disjoint_left.mp (O.disjoint hS₁ hS₂ hne)
      ((hcore_spec S₁ hS₁).1 hv) ((hcore_spec S₂ hS₂).1 (heq ▸ hv))
  have hdisj_cs : Disjoint coreParts singParts := by
    refine Finset.disjoint_left.mpr fun P hP1 hP2 ↦ ?_
    rcases mem_image.mp hP1 with ⟨S₁, hS₁, rfl⟩
    rcases mem_biUnion.mp hP2 with ⟨S₂, hS₂, hP2'⟩
    rcases mem_image.mp hP2' with ⟨v, hv, heq⟩
    have hv_in : v ∈ core S₁ := heq ▸ mem_singleton_self v
    by_cases h12 : S₁ = S₂
    · subst h12; exact (mem_sdiff.mp hv).2 hv_in
    · exact Finset.disjoint_left.mp (O.disjoint hS₁ hS₂ h12)
        ((hcore_spec S₁ hS₁).1 hv_in) (mem_sdiff.mp hv).1
  have hdisj_sing : (O.parts : Set (Finset V)).PairwiseDisjoint
      (fun S ↦ (S \ core S).image fun v ↦ ({v} : Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hne
    refine Finset.disjoint_left.mpr fun P hP1 hP2 ↦ ?_
    rcases mem_image.mp hP1 with ⟨v₁, hv₁, rfl⟩
    rcases mem_image.mp hP2 with ⟨v₂, hv₂, heq⟩
    have hv_eq : v₂ = v₁ := singleton_injective heq
    subst hv_eq
    exact Finset.disjoint_left.mp (O.disjoint hS₁ hS₂ hne)
      (mem_sdiff.mp hv₁).1 (mem_sdiff.mp hv₂).1
  let C : Finpartition (Finset.univ : Finset V) :=
    { parts := coreParts ∪ singParts
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro P₁ hP₁ P₂ hP₂ hne
        simp only [mem_coe, mem_union, coreParts, singParts, mem_image, mem_biUnion] at hP₁ hP₂
        rcases hP₁ with ⟨S₁, hS₁, rfl⟩ | ⟨S₁, hS₁, v₁, hv₁, rfl⟩ <;>
          rcases hP₂ with ⟨S₂, hS₂, rfl⟩ | ⟨S₂, hS₂, v₂, hv₂, rfl⟩
        · have hS12 : S₁ ≠ S₂ := fun h ↦ hne (congrArg core h)
          exact (O.disjoint hS₁ hS₂ hS12).mono (hcore_spec S₁ hS₁).1 (hcore_spec S₂ hS₂).1
        · by_cases hS12 : S₁ = S₂
          · subst hS12; exact disjoint_singleton_right.mpr (mem_sdiff.mp hv₂).2
          · exact (O.disjoint hS₁ hS₂ hS12).mono (hcore_spec S₁ hS₁).1
              (singleton_subset_iff.mpr (mem_sdiff.mp hv₂).1)
        · by_cases hS12 : S₁ = S₂
          · subst hS12; exact disjoint_singleton_left.mpr (mem_sdiff.mp hv₁).2
          · exact (O.disjoint hS₁ hS₂ hS12).mono
              (singleton_subset_iff.mpr (mem_sdiff.mp hv₁).1) (hcore_spec S₂ hS₂).1
        · exact disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
      sup_parts := by
        ext v; simp only [mem_sup, mem_univ, iff_true, mem_union, coreParts, singParts,
          mem_image, mem_biUnion]
        set S := O.part v
        have hS : S ∈ O.parts := O.part_mem.mpr (mem_univ v)
        have hvS : v ∈ S := O.mem_part (mem_univ v)
        by_cases hvc : v ∈ core S
        · exact ⟨core S, Or.inl ⟨S, hS, rfl⟩, hvc⟩
        · exact ⟨{v}, Or.inr ⟨S, hS, v, mem_sdiff.mpr ⟨hvS, hvc⟩, rfl⟩, mem_singleton_self v⟩
      bot_notMem := by
        simp only [bot_eq_empty, mem_union, coreParts, singParts, mem_image, mem_biUnion,
          not_or, not_exists, not_and]
        exact ⟨fun S hS heq ↦ (hcore_spec S hS).2.1.ne_empty heq,
          fun S _ v _ heq ↦ singleton_ne_empty v heq⟩ }
  have hcost_core : ∑ P ∈ coreParts, clusterCost G P =
      ∑ S ∈ O.parts, clusterCost G (core S) := sum_image hcore_inj
  have hcost_sing : ∑ P ∈ singParts, clusterCost G P =
      ∑ S ∈ O.parts, ∑ v ∈ S \ core S, clusterCost G {v} := by
    rw [sum_biUnion hdisj_sing]
    refine sum_congr rfl fun S _ ↦ sum_image fun _ _ _ _ h ↦ singleton_injective h
  have hcostC : clusteringCost G C =
      ∑ S ∈ O.parts, (clusterCost G (core S) + ∑ v ∈ S \ core S, clusterCost G {v}) := by
    rw [clusteringCost_def, show C.parts = coreParts ∪ singParts from rfl,
      sum_union hdisj_cs, hcost_core, hcost_sing, sum_add_distrib]
  have hsum_le : clusteringCost G C - optCost G ≤
      8 * ε * (∑ S ∈ O.parts, ∑ v ∈ S \ core S, clusterCost G {v}) +
        8 * ε * (∑ S ∈ O.parts, (#(Gᶜ.interedges S S) : ℝ)) := by
    rw [← clusteringCost_optClustering G, show optClustering G = O from rfl, hcostC,
      clusteringCost_def, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun S hS ↦ (hcore_spec S hS).2.2.2
  have hsing_le_C : ∑ S ∈ O.parts, ∑ v ∈ S \ core S, clusterCost G {v} ≤ clusteringCost G C := by
    rw [hcostC]
    exact sum_le_sum fun S _ ↦ le_add_of_nonneg_left (clusterCost_nonneg G (core S))
  have hneg_le_O : ∑ S ∈ O.parts, (#(Gᶜ.interedges S S) : ℝ) ≤ 2 * optCost G := by
    rw [← clusteringCost_optClustering G, show optClustering G = O from rfl, clusteringCost_def,
      mul_sum]
    refine sum_le_sum fun S _ ↦ ?_
    rw [clusterCost_def]
    have hnn : (0 : ℝ) ≤ (#(G.interedges S Sᶜ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hcost_final : clusteringCost G C ≤ (1 + 48 * ε) * optCost G := by
    have hopt_nn : 0 ≤ optCost G := optCost_nonneg G
    have hC_nn : 0 ≤ clusteringCost G C := clusteringCost_nonneg G C
    have h1 : clusteringCost G C - optCost G ≤ 8 * ε * clusteringCost G C + 16 * ε * optCost G :=
      by nlinarith
    have h2 : (1 - 8 * ε) * (clusteringCost G C - optCost G) ≤ 24 * ε * optCost G := by linarith
    have h3 : (1 / 2 : ℝ) ≤ 1 - 8 * ε := by linarith
    have h4 : (1 / 2 : ℝ) * (clusteringCost G C - optCost G) ≤
        (1 - 8 * ε) * (clusteringCost G C - optCost G) := by
      have hge : optCost G ≤ clusteringCost G C := optCost_le G C
      nlinarith
    linarith
  refine ⟨C, hcost_final, fun P hP hgt1 ↦ ?_⟩
  rcases mem_union.mp hP with hPc | hPs
  · rcases mem_image.mp hPc with ⟨S, hS, rfl⟩
    exact (hcore_spec S hS).2.2.1 hgt1
  · rcases mem_biUnion.mp hPs with ⟨_, _, hPs'⟩
    rcases mem_image.mp hPs' with ⟨v, _, rfl⟩
    simp at hgt1

/-- **Preclustering existence theorem** (Cohen-Addad, Lolck, Pilipczuk, Thorup, Yan, and Zhang,
STOC 2024, Theorem 7; proved under standard Lean axioms): there exist universal nonnegative
constants $c_1, c_2, C_{\mathrm{cost}}, C_{\mathrm{adm}} \in \mathbb{R}_{\ge 0}$ and a threshold
$\varepsilon_0 > 0$ such that for every finite simple graph $G$ and every
$\varepsilon \in (0, \varepsilon_0]$, there exist an $\varepsilon$-similar preclustering
$(\mathcal{K}, E_{\mathrm{adm}})$ and an $\varepsilon$-large clustering $\mathcal{C}$ of cost at
most $(1 + C_{\mathrm{cost}} \varepsilon)\,\mathrm{opt}(G)$ with
$|E_{\mathrm{adm}}| \le C_{\mathrm{adm}} \varepsilon^{-12} \mathrm{opt}(G)$. -/
theorem cohenAddad_preclustering_exists :
    ∃ (c₁ c₂ C_cost C_adm : NNReal) (ε₀ : ℝ),
      0 < ε₀ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∃ (atoms : Finset (Finset V)) (adm : SimpleGraph V) (_ : DecidableRel adm.Adj)
          (C : Finpartition (Finset.univ : Finset V)),
          IsEpsSimilarPreclustering G atoms adm ε c₁ c₂ ∧
          IsEpsLargeClustering G atoms adm ε C ∧
          clusteringCost G C ≤ (1 + C_cost * ε) * optCost G ∧
          (#adm.edgeFinset : ℝ) ≤ C_adm * ε⁻¹ ^ 12 * optCost G := by
  refine ⟨2, 2, 48, 16, 1 / 64, by norm_num, ?_⟩
  intro V _ _ G _ ε hε₀ hε_le
  classical
  have hε1 : ε ≤ 1 := by linarith
  have hεinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := one_le_inv₀ hε₀ |>.mpr hε1
  obtain ⟨C, hcostC, hpeel⟩ := exists_peeled_clustering G hε₀ hε_le
  let isClean : Finset V → Prop := fun P ↦
    2 ≤ #P ∧ clusterCost G P < (1 / 16 : ℝ) * ε ^ 2 * (#P : ℝ) ^ 2
  let cleanCore : Finset V → Finset V := fun P ↦
    P.filter fun v ↦
      (((posDeg G v - posDegIn G v P : ℕ) : ℝ) + (negDegIn G v P : ℝ)) ≤ ε * (#P : ℝ)
  let dirtySet : Finset V → Finset V := fun P ↦ P \ cleanCore P
  let atoms : Finset (Finset V) := (C.parts.filter isClean).image cleanCore
  let adm : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ P ∈ C.parts, 2 ≤ #P ∧ u ∈ P ∧ v ∈ P ∧
        (isClean P → u ∉ cleanCore P ∨ v ∉ cleanCore P)
      symm := ⟨fun _ _ ⟨hne, P, hP, hcard, hu, hv, hcl⟩ ↦
        ⟨hne.symm, P, hP, hcard, hv, hu, fun h ↦ (hcl h).symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  let decAdm : DecidableRel adm.Adj := Classical.decRel adm.Adj
  have hclean_stats : ∀ P ∈ C.parts, isClean P →
      (#(dirtySet P) : ℝ) * (#P : ℝ) ≤ 2 * ε⁻¹ * clusterCost G P ∧
      (#(dirtySet P) : ℝ) < (1 / 8 : ℝ) * ε * (#P : ℝ) ∧
      (7 / 8 : ℝ) * (#P : ℝ) < (#(cleanCore P) : ℝ) ∧
      2 ≤ #(cleanCore P) := by
    intro P _ hcl
    have hP2 : (2 : ℝ) ≤ (#P : ℝ) := by exact_mod_cast hcl.1
    have hPpos : (0 : ℝ) < (#P : ℝ) := by linarith
    have hsumD : (#(dirtySet P) : ℝ) * (ε * (#P : ℝ)) ≤ 2 * clusterCost G P := by
      have h1 : ∑ v ∈ dirtySet P, (ε * (#P : ℝ)) ≤
          ∑ v ∈ dirtySet P, (((posDeg G v - posDegIn G v P : ℕ) : ℝ) + (negDegIn G v P : ℝ)) :=
        sum_le_sum fun v hv ↦ by
          have hvP : v ∈ P := (mem_sdiff.mp hv).1
          have hvnot : v ∉ cleanCore P := (mem_sdiff.mp hv).2
          simp only [cleanCore, mem_filter, hvP, true_and, not_le] at hvnot
          exact hvnot.le
      have h2 : ∑ v ∈ dirtySet P,
            (((posDeg G v - posDegIn G v P : ℕ) : ℝ) + (negDegIn G v P : ℝ)) ≤
          ∑ v ∈ P, (((posDeg G v - posDegIn G v P : ℕ) : ℝ) + (negDegIn G v P : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity
      have h3 := clusterCost_eq_half_sum G P
      rw [sum_const, nsmul_eq_mul] at h1
      linarith
    have hDP_bound : (#(dirtySet P) : ℝ) * (#P : ℝ) ≤ 2 * ε⁻¹ * clusterCost G P := by
      have := mul_le_mul_of_nonneg_left hsumD (inv_nonneg.mpr hε₀.le)
      have hmul : ε⁻¹ * ((#(dirtySet P) : ℝ) * (ε * (#P : ℝ))) =
          (#(dirtySet P) : ℝ) * (#P : ℝ) := by field_simp [hε₀.ne']
      linarith
    have hD_lt : (#(dirtySet P) : ℝ) < (1 / 8 : ℝ) * ε * (#P : ℝ) := by
      have h1 : (#(dirtySet P) : ℝ) * (ε * (#P : ℝ)) <
          (1 / 8 : ℝ) * ε ^ 2 * (#P : ℝ) ^ 2 := by linarith [hcl.2]
      have hpos : 0 < ε * (#P : ℝ) := mul_pos hε₀ hPpos
      nlinarith
    have hK_add_D : (#(cleanCore P) : ℝ) + (#(dirtySet P) : ℝ) = (#P : ℝ) := by
      have hsub : cleanCore P ⊆ P := filter_subset _ P
      have h := card_sdiff_add_card_eq_card hsub
      change #(dirtySet P) + #(cleanCore P) = #P at h
      have hR : (#(dirtySet P) : ℝ) + (#(cleanCore P) : ℝ) = (#P : ℝ) := by exact_mod_cast h
      linarith
    have hK_gt : (7 / 8 : ℝ) * (#P : ℝ) < (#(cleanCore P) : ℝ) := by nlinarith
    have hK2 : 2 ≤ #(cleanCore P) := by
      by_contra hlt
      have hle1 : (#(cleanCore P) : ℝ) ≤ 1 := by exact_mod_cast (by omega : #(cleanCore P) ≤ 1)
      linarith
    exact ⟨hDP_bound, hD_lt, hK_gt, hK2⟩
  have hmem_atomVertices : ∀ {P : Finset V}, P ∈ C.parts → ∀ {w : V}, w ∈ P →
      w ∈ atomVertices atoms → isClean P ∧ w ∈ cleanCore P := by
    intro P hP w hwP hwA
    rcases (mem_atomVertices_iff atoms).mp hwA with ⟨K, hK, hwK⟩
    rcases mem_image.mp hK with ⟨P', hP'f, rfl⟩
    rcases mem_filter.mp hP'f with ⟨hP', hcl'⟩
    have hwP' : w ∈ P' := filter_subset _ P' hwK
    have heq : P' = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.disjoint hP' hP hne) hwP' hwP
    subst heq
    exact ⟨hcl', hwK⟩
  have hproper : IsProperPreclustering atoms adm := by
    refine ⟨?_, ?_, ?_⟩
    · intro K hK
      rcases mem_image.mp hK with ⟨P, hPf, rfl⟩
      rcases mem_filter.mp hPf with ⟨hP, hcl⟩
      exact (hclean_stats P hP hcl).2.2.2
    · intro K₁ hK₁ K₂ hK₂ hne
      rcases mem_image.mp hK₁ with ⟨P₁, hP₁f, rfl⟩
      rcases mem_image.mp hK₂ with ⟨P₂, hP₂f, rfl⟩
      have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg cleanCore h)
      exact (C.disjoint (mem_filter.mp hP₁f).1 (mem_filter.mp hP₂f).1 hPne).mono
        (filter_subset _ P₁) (filter_subset _ P₂)
    · intro u v ⟨_, P, hP, _, huP, hvP, hcl⟩
      by_cases hcleanP : isClean P
      · rcases hcl hcleanP with hu | hv
        · exact Or.inl fun h ↦ hu (hmem_atomVertices hP huP h).2
        · exact Or.inr fun h ↦ hv (hmem_atomVertices hP hvP h).2
      · exact Or.inl fun h ↦ hcleanP (hmem_atomVertices hP huP h).1
  have hpeel_deg_bounds : ∀ {P : Finset V}, P ∈ C.parts → 2 ≤ #P → ∀ w ∈ P,
      2 * ε * (posDeg G w : ℝ) ≤ (#P : ℝ) ∧ (#P : ℝ) ≤ 2 * (posDeg G w : ℝ) := by
    intro P hP hcard w hwP
    have hp := hpeel P hP (by omega) w hwP
    have hpart : (posDegIn G w P : ℝ) + (negDegIn G w P : ℝ) = (#P : ℝ) := by
      exact_mod_cast posDegIn_add_negDegIn_eq_card G w P
    have hin_le : (posDegIn G w P : ℝ) ≤ (posDeg G w : ℝ) := by
      exact_mod_cast posDegIn_le_posDeg G w P
    have hd_nn : (0 : ℝ) ≤ (posDeg G w : ℝ) := Nat.cast_nonneg _
    exact ⟨hp.1, by nlinarith⟩
  have hadm_neigh_subset : ∀ {P : Finset V}, P ∈ C.parts → ∀ v ∈ P,
      adm.neighborFinset v ⊆ P := by
    intro P hP v hvP u hu
    rcases (mem_neighborFinset adm v u).mp hu with ⟨_, P', hP', _, hvP', huP', _⟩
    have heq : P' = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.disjoint hP' hP hne) hvP' hvP
    exact heq ▸ huP'
  have hadm_deg_zero : ∀ {P : Finset V}, P ∈ C.parts → #P ≤ 1 → ∀ v ∈ P,
      adm.degree v = 0 := by
    intro P hP hle1 v hvP
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro u hu
    rcases (mem_neighborFinset adm v u).mp hu with ⟨_, P', hP', hcard', hvP', _, _⟩
    have heq : P' = P := by
      by_contra hne
      exact Finset.disjoint_left.mp (C.disjoint hP' hP hne) hvP' hvP
    subst heq; omega
  have hsim : IsEpsSimilarPreclustering G atoms adm ε ((2 : NNReal) : ℝ) ((2 : NNReal) : ℝ) := by
    refine ⟨hproper, ⟨hε₀, hε1, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
    · intro v
      set P := C.part v
      have hP : P ∈ C.parts := C.part_mem.mpr (mem_univ v)
      have hvP : v ∈ P := C.mem_part (mem_univ v)
      by_cases hcard : 2 ≤ #P
      · have hdeg_le : (adm.degree v : ℝ) ≤ (#P : ℝ) := by
          rw [← card_neighborFinset_eq_degree]
          exact_mod_cast card_le_card (hadm_neigh_subset hP v hvP)
        have hP_le := (hpeel_deg_bounds hP hcard v hvP).2
        have hpow : (1 : ℝ) ≤ ε⁻¹ ^ 3 := one_le_pow₀ hεinv_ge1
        have hd_nn : (0 : ℝ) ≤ (posDeg G v : ℝ) := Nat.cast_nonneg _
        nlinarith
      · rw [hadm_deg_zero hP (by omega) v hvP, Nat.cast_zero]
        positivity
    · intro u v ⟨_, P, hP, hcard, huP, hvP, _⟩
      have huB := hpeel_deg_bounds hP hcard u huP
      have hvB := hpeel_deg_bounds hP hcard v hvP
      have hdu_le_dv : (posDeg G u : ℝ) ≤ 2 * ε⁻¹ * (posDeg G v : ℝ) := by
        have h1 : 2 * ε * (posDeg G u : ℝ) ≤ 2 * (posDeg G v : ℝ) := huB.1.trans hvB.2
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε₀.le)
        have hlhs : ε⁻¹ * (2 * ε * (posDeg G u : ℝ)) = 2 * (posDeg G u : ℝ) := by
          field_simp [hε₀.ne']
        have hrhs : ε⁻¹ * (2 * (posDeg G v : ℝ)) = 2 * ε⁻¹ * (posDeg G v : ℝ) := by ring
        have hd_nn : (0 : ℝ) ≤ (posDeg G u : ℝ) := Nat.cast_nonneg _
        linarith
      have hsub_cn : (posNeigh G u ∩ P) ∩ (posNeigh G v ∩ P) ⊆
          degSimilarCommonNeighbors G ε u v := by
        intro w hw
        rcases mem_inter.mp hw with ⟨hwu, hwv⟩
        rcases mem_inter.mp hwu with ⟨hwNu, hwP⟩
        rcases mem_inter.mp hwv with ⟨hwNv, _⟩
        have hwB := hpeel_deg_bounds hP hcard w hwP
        rw [mem_degSimilarCommonNeighbors_iff]
        refine ⟨(mem_posNeigh_iff G).mp hwNu, (mem_posNeigh_iff G).mp hwNv, ?_, ?_⟩
        · rw [isDegreeSimilar_iff]
          exact ⟨by linarith [huB.1, hwB.2], (le_div_iff₀ hε₀).mpr (by linarith [hwB.1, huB.2])⟩
        · rw [isDegreeSimilar_iff]
          exact ⟨by linarith [hvB.1, hwB.2], (le_div_iff₀ hε₀).mpr (by linarith [hwB.1, hvB.2])⟩
      have hcard_cn : (posDegIn G u P : ℝ) + (posDegIn G v P : ℝ) - (#P : ℝ) ≤
          (#(degSimilarCommonNeighbors G ε u v) : ℝ) := by
        have hie := card_union_add_card_inter (posNeigh G u ∩ P) (posNeigh G v ∩ P)
        have hunion_le : #((posNeigh G u ∩ P) ∪ (posNeigh G v ∩ P)) ≤ #P :=
          card_le_card (union_subset inter_subset_right inter_subset_right)
        have hinter_le : #((posNeigh G u ∩ P) ∩ (posNeigh G v ∩ P)) ≤
            #(degSimilarCommonNeighbors G ε u v) := card_le_card hsub_cn
        rw [card_posNeigh_inter, card_posNeigh_inter] at hie
        have hnat : posDegIn G u P + posDegIn G v P ≤
            #P + #(degSimilarCommonNeighbors G ε u v) := by omega
        have hR : (posDegIn G u P : ℝ) + (posDegIn G v P : ℝ) ≤
            (#P : ℝ) + (#(degSimilarCommonNeighbors G ε u v) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpu := (hpeel P hP (by omega) u huP).2
      have hpv := (hpeel P hP (by omega) v hvP).2
      have hpartu : (posDegIn G u P : ℝ) + (negDegIn G u P : ℝ) = (#P : ℝ) := by
        exact_mod_cast posDegIn_add_negDegIn_eq_card G u P
      have hpartv : (posDegIn G v P : ℝ) + (negDegIn G v P : ℝ) = (#P : ℝ) := by
        exact_mod_cast posDegIn_add_negDegIn_eq_card G v P
      have hmin_le : ε * min (posDeg G u : ℝ) (posDeg G v : ℝ) ≤
          ε * (posDeg G u : ℝ) + ε * (posDeg G v : ℝ) := by
        have h1 : min (posDeg G u : ℝ) (posDeg G v : ℝ) ≤ (posDeg G u : ℝ) := min_le_left _ _
        have hv_nn : (0 : ℝ) ≤ (posDeg G v : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact ⟨hdu_le_dv, by linarith⟩
    · intro K hK v hvK
      rcases mem_image.mp hK with ⟨P, hPf, rfl⟩
      rcases mem_filter.mp hPf with ⟨hP, hcl⟩
      have hstats := hclean_stats P hP hcl
      have hvP : v ∈ P := filter_subset _ P hvK
      have hv_err : (((posDeg G v - posDegIn G v P : ℕ) : ℝ) + (negDegIn G v P : ℝ)) ≤
          ε * (#P : ℝ) := (mem_filter.mp hvK).2
      have hP_le_K : (#P : ℝ) ≤ (8 / 7 : ℝ) * (#(cleanCore P) : ℝ) := by linarith [hstats.2.2.1]
      have hneg_mono : (negDegIn G v (cleanCore P) : ℝ) ≤ (negDegIn G v P : ℝ) := by
        exact_mod_cast negDegIn_mono G v (filter_subset _ P)
      have hpartK : (posDegIn G v (cleanCore P) : ℝ) + (negDegIn G v (cleanCore P) : ℝ) =
          (#(cleanCore P) : ℝ) := by
        exact_mod_cast posDegIn_add_negDegIn_eq_card G v (cleanCore P)
      have hdiff_nn : (0 : ℝ) ≤ ((posDeg G v - posDegIn G v P : ℕ) : ℝ) := Nat.cast_nonneg _
      have hneg_nn : (0 : ℝ) ≤ (negDegIn G v P : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (#(cleanCore P) : ℝ) := Nat.cast_nonneg _
      have hbound1 : (1 - ((2 : NNReal) : ℝ) * ε) * (#(cleanCore P) : ℝ) ≤
          (posDegIn G v (cleanCore P) : ℝ) := by
        norm_num; nlinarith
      have hsub_nat : posDeg G v - posDegIn G v (cleanCore P) =
          (posDeg G v - posDegIn G v P) + posDegIn G v (dirtySet P) := by
        have hs : posDegIn G v (dirtySet P) =
            posDegIn G v P - posDegIn G v (cleanCore P) :=
          posDegIn_sdiff G v (filter_subset _ P)
        have hle := posDegIn_le_posDeg G v P
        have hmono : posDegIn G v (cleanCore P) ≤ posDegIn G v P :=
          posDegIn_mono G v (filter_subset _ P)
        omega
      have hposD_le : (posDegIn G v (dirtySet P) : ℝ) ≤ (#(dirtySet P) : ℝ) := by
        exact_mod_cast posDegIn_le_card G v (dirtySet P)
      have hbound2 : ((posDeg G v - posDegIn G v (cleanCore P) : ℕ) : ℝ) ≤
          ((2 : NNReal) : ℝ) * ε * (#(cleanCore P) : ℝ) := by
        rw [hsub_nat, Nat.cast_add]
        norm_num; nlinarith [hstats.2.1]
      exact ⟨hbound1, hbound2⟩
  have hlarge : IsEpsLargeClustering G atoms adm ε C := by
    intro P hP
    by_cases hcard : 2 ≤ #P
    · refine ⟨?_, ?_, ?_⟩
      · rw [doesNotSplitAtoms_iff_forall_atoms hproper]
        intro K hK
        rcases mem_image.mp hK with ⟨P', hP'f, rfl⟩
        have hP' := (mem_filter.mp hP'f).1
        by_cases heq : P' = P
        · rw [heq]; exact Or.inl (filter_subset _ P)
        · exact Or.inr ((C.disjoint hP' hP heq).mono_left (filter_subset _ P'))
      · intro u huP v hvP ⟨hne, hnatom, hnadj⟩
        by_cases hcl : isClean P
        · by_cases hboth : u ∈ cleanCore P ∧ v ∈ cleanCore P
          · exact hnatom ⟨hne, cleanCore P,
              mem_image.mpr ⟨P, mem_filter.mpr ⟨hP, hcl⟩, rfl⟩, hboth.1, hboth.2⟩
          · rw [not_and_or] at hboth
            exact hnadj ⟨hne, P, hP, hcard, huP, hvP, fun _ ↦ hboth⟩
        · exact hnadj ⟨hne, P, hP, hcard, huP, hvP, fun h ↦ False.elim (hcl h)⟩
      · intro _ v hvP
        have hp := (hpeel P hP (by omega) v hvP).1
        have hd_nn : (0 : ℝ) ≤ (posDeg G v : ℝ) := Nat.cast_nonneg _
        nlinarith
    · have hcard1 : #P = 1 := by
        have hpos : 0 < #P := card_pos.mpr (C.nonempty_of_mem_parts hP)
        omega
      rcases card_eq_one.mp hcard1 with ⟨v, rfl⟩
      refine isEpsLargeCluster_singleton_of_isSingletonAtom G ?_
      intro hmem
      have hcl := (hmem_atomVertices hP (mem_singleton_self v) hmem).1
      have h2 := hcl.1
      simp at h2
  have hedge_bound : (#adm.edgeFinset : ℝ) ≤ ((16 : NNReal) : ℝ) * ε⁻¹ ^ 12 * optCost G := by
    have hhand : 2 * (#adm.edgeFinset : ℝ) = ∑ v : V, (adm.degree v : ℝ) := by
      exact_mod_cast adm.sum_degrees_eq_twice_card_edges.symm
    have hpart_sum : ∑ v : V, (adm.degree v : ℝ) =
        ∑ P ∈ C.parts, ∑ v ∈ P, (adm.degree v : ℝ) := by
      have huniv : (Finset.univ : Finset V) = C.parts.biUnion id :=
        C.sup_parts.symm.trans (Finset.sup_eq_biUnion C.parts id)
      calc ∑ v : V, (adm.degree v : ℝ)
          = ∑ v ∈ C.parts.biUnion id, (adm.degree v : ℝ) := by rw [← huniv]
        _ = ∑ P ∈ C.parts, ∑ v ∈ P, (adm.degree v : ℝ) := sum_biUnion C.disjoint
    have hper_part : ∀ P ∈ C.parts,
        ∑ v ∈ P, (adm.degree v : ℝ) ≤ 16 * ε⁻¹ ^ 2 * clusterCost G P := by
      intro P hP
      by_cases hcard : 2 ≤ #P
      · by_cases hcl : isClean P
        · have hstats := hclean_stats P hP hcl
          have hP_split : ∑ v ∈ P, (adm.degree v : ℝ) =
              ∑ v ∈ cleanCore P, (adm.degree v : ℝ) + ∑ v ∈ dirtySet P, (adm.degree v : ℝ) := by
            have hdisj : Disjoint (cleanCore P) (dirtySet P) := disjoint_sdiff
            have hunion : cleanCore P ∪ dirtySet P = P := union_sdiff_of_subset (filter_subset _ P)
            rw [← sum_union hdisj, hunion]
          have hK_deg : ∀ v ∈ cleanCore P, (adm.degree v : ℝ) ≤ (#(dirtySet P) : ℝ) := by
            intro v hvK
            rw [← card_neighborFinset_eq_degree]
            refine Nat.cast_le.mpr (card_le_card fun u hu ↦ ?_)
            rcases (mem_neighborFinset adm v u).mp hu with ⟨_, P', hP', _, hvP', huP', hcl'⟩
            have heq : P' = P := by
              by_contra hne
              exact Finset.disjoint_left.mp (C.disjoint hP' hP hne) hvP' (filter_subset _ P hvK)
            rw [heq] at huP' hcl'
            have hu_notK : u ∉ cleanCore P := (hcl' hcl).resolve_left (not_not.mpr hvK)
            exact mem_sdiff.mpr ⟨huP', hu_notK⟩
          have hD_deg : ∀ v ∈ dirtySet P, (adm.degree v : ℝ) ≤ (#P : ℝ) := by
            intro v hvD
            rw [← card_neighborFinset_eq_degree]
            exact Nat.cast_le.mpr (card_le_card (hadm_neigh_subset hP v (mem_sdiff.mp hvD).1))
          have hsumK : ∑ v ∈ cleanCore P, (adm.degree v : ℝ) ≤
              (#(cleanCore P) : ℝ) * (#(dirtySet P) : ℝ) := by
            calc ∑ v ∈ cleanCore P, (adm.degree v : ℝ)
                ≤ ∑ _v ∈ cleanCore P, (#(dirtySet P) : ℝ) := sum_le_sum hK_deg
              _ = (#(cleanCore P) : ℝ) * (#(dirtySet P) : ℝ) := by rw [sum_const, nsmul_eq_mul]
          have hsumD : ∑ v ∈ dirtySet P, (adm.degree v : ℝ) ≤
              (#(dirtySet P) : ℝ) * (#P : ℝ) := by
            calc ∑ v ∈ dirtySet P, (adm.degree v : ℝ)
                ≤ ∑ _v ∈ dirtySet P, (#P : ℝ) := sum_le_sum hD_deg
              _ = (#(dirtySet P) : ℝ) * (#P : ℝ) := by rw [sum_const, nsmul_eq_mul]
          have hK_le_P : (#(cleanCore P) : ℝ) ≤ (#P : ℝ) :=
            Nat.cast_le.mpr (card_le_card (filter_subset _ P))
          have hD_nn : (0 : ℝ) ≤ (#(dirtySet P) : ℝ) := Nat.cast_nonneg _
          have hcost_nn : 0 ≤ clusterCost G P := clusterCost_nonneg G P
          have hinv_le : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
          rw [hP_split]
          nlinarith [hstats.1]
        · have hcost_ge : (1 / 16 : ℝ) * ε ^ 2 * (#P : ℝ) ^ 2 ≤ clusterCost G P := by
            simp only [isClean, hcard, true_and, not_lt] at hcl
            exact hcl
          have hsumP : ∑ v ∈ P, (adm.degree v : ℝ) ≤ (#P : ℝ) ^ 2 := by
            calc ∑ v ∈ P, (adm.degree v : ℝ)
                ≤ ∑ _v ∈ P, (#P : ℝ) := sum_le_sum fun v hv ↦ by
                  rw [← card_neighborFinset_eq_degree]
                  exact Nat.cast_le.mpr (card_le_card (hadm_neigh_subset hP v hv))
              _ = (#P : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, sq]
          have hmul := mul_le_mul_of_nonneg_left hcost_ge (by positivity : (0 : ℝ) ≤ 16 * ε⁻¹ ^ 2)
          have hcancel : 16 * ε⁻¹ ^ 2 * ((1 / 16 : ℝ) * ε ^ 2 * (#P : ℝ) ^ 2) = (#P : ℝ) ^ 2 := by
            field_simp [hε₀.ne']
          linarith
      · have hzero : ∑ v ∈ P, (adm.degree v : ℝ) = 0 :=
          sum_eq_zero fun v hv ↦ by rw [hadm_deg_zero hP (by omega) v hv, Nat.cast_zero]
        rw [hzero]
        have hcost_nn : 0 ≤ clusterCost G P := clusterCost_nonneg G P
        positivity
    have htotal : 2 * (#adm.edgeFinset : ℝ) ≤ 16 * ε⁻¹ ^ 2 * clusteringCost G C := by
      rw [hhand, hpart_sum, clusteringCost_def, mul_sum]
      exact sum_le_sum hper_part
    have hC_le_2opt : clusteringCost G C ≤ 2 * optCost G := by
      have hopt_nn : 0 ≤ optCost G := optCost_nonneg G
      nlinarith
    have hpow_le : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 12 :=
      pow_le_pow_right₀ hεinv_ge1 (by decide : 2 ≤ 12)
    have hopt_nn : 0 ≤ optCost G := optCost_nonneg G
    rw [NNReal.coe_ofNat]
    nlinarith
  exact ⟨atoms, adm, decAdm, C, hsim, hlarge, by norm_num; exact hcostC, hedge_bound⟩

/-- Bounded-parameter specialization of `cohenAddad_preclustering_exists` (proved under standard
Lean axioms): shrinking $\varepsilon_0$ yields $\varepsilon_0 \le 1/2$, $c_1 \varepsilon_0 \le 1/2$,
and $c_2 \varepsilon_0 \le 1/2$ simultaneously. -/
theorem cohenAddad_preclustering_exists_half :
    ∃ (c₁ c₂ C_cost C_adm ε₀ : ℝ),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ C_cost ∧ 0 ≤ C_adm ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      c₁ * ε₀ ≤ 1 / 2 ∧ c₂ * ε₀ ≤ 1 / 2 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∃ (atoms : Finset (Finset V)) (adm : SimpleGraph V) (_ : DecidableRel adm.Adj)
          (C : Finpartition (Finset.univ : Finset V)),
          IsEpsSimilarPreclustering G atoms adm ε c₁ c₂ ∧
          IsEpsLargeClustering G atoms adm ε C ∧
          clusteringCost G C ≤ (1 + C_cost * ε) * optCost G ∧
          (#adm.edgeFinset : ℝ) ≤ C_adm * ε⁻¹ ^ 12 * optCost G := by
  obtain ⟨c₁, c₂, C_cost, C_adm, ε₀, hε₀, hmain⟩ :=
    cohenAddad_preclustering_exists.{u}
  have hc₁ : (0 : ℝ) ≤ c₁ := c₁.2
  have hc₂ : (0 : ℝ) ≤ c₂ := c₂.2
  have hCost : (0 : ℝ) ≤ C_cost := C_cost.2
  have hC : (0 : ℝ) ≤ C_adm := C_adm.2
  let ε₁ : ℝ := min ε₀ (min (1 / 2) (min (1 / (2 * ((c₁ : ℝ) + 1))) (1 / (2 * ((c₂ : ℝ) + 1)))))
  have hε₁_pos : 0 < ε₁ :=
    lt_min hε₀ (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have hε₁_half : ε₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_c₁ : (c₁ : ℝ) * ε₁ ≤ 1 / 2 := by
    have hle : ε₁ ≤ 1 / (2 * ((c₁ : ℝ) + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul : (c₁ : ℝ) * ε₁ ≤ (c₁ : ℝ) / (2 * ((c₁ : ℝ) + 1)) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hle hc₁
    have hdiv : (c₁ : ℝ) / (2 * ((c₁ : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hmul.trans hdiv
  have hε₁_c₂ : (c₂ : ℝ) * ε₁ ≤ 1 / 2 := by
    have hle : ε₁ ≤ 1 / (2 * ((c₂ : ℝ) + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : (c₂ : ℝ) * ε₁ ≤ (c₂ : ℝ) / (2 * ((c₂ : ℝ) + 1)) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hle hc₂
    have hdiv : (c₂ : ℝ) / (2 * ((c₂ : ℝ) + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hmul.trans hdiv
  exact ⟨c₁, c₂, C_cost, C_adm, ε₁, hc₁, hc₂, hCost, hC, hε₁_pos, hε₁_half, hε₁_c₁, hε₁_c₂,
    fun G _ ε hε hεle ↦ hmain G ε hε (hεle.trans (min_le_left _ _))⟩

/-! ### Hybrid Cluster LP rounding theorem and corollary -/

/-- **Cluster LP hybrid rounding approximation theorem** (Cao, Cohen-Addad, Lee, Li, Newman,
and Vogl, STOC 2024, Theorem 56; proved unconditionally under standard Lean axioms): for every
finite simple graph $G$ and every feasible Cluster LP solution $z$, the hybrid mixture of
Cluster-Based Rounding (probability $p = 1.485 / 2$) and correlated Pivot-Based Rounding
(probability $1 - p$) achieves expected cost at most $1.485 \cdot \mathrm{cost}_{\mathrm{LP}}(z)$.
-/
theorem cao_clusterLP_hybridRounding_ratio
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) :
    hybridRoundingExpectedCost G z clusterLPRoundingMixProb ≤
      clusterLPRoundingRatio * lpCost G z := by
  have hpiv := pivotRoundingExpectedCost_le_budget G hz
  set B : ℝ := (1 / 2 : ℝ) * (∑ u : V, ∑ v ∈ G.neighborFinset u, pivotPosBudget (lpSep z u v) +
    ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, pivotNegBudget (lpSep z u v))
  have hcomb : clusterLPRoundingMixProb * clusterRoundingExpectedCost G z +
      (1 - clusterLPRoundingMixProb) * B = clusterLPRoundingRatio * lpCost G z := by
    rw [← lpObj_lpSep_eq_lpCost G hz, clusterRoundingExpectedCost_def, lpObj_def]
    have hpos : ∀ u v : V, clusterLPRoundingMixProb * clusterRoundingSepProb z u v +
        (1 - clusterLPRoundingMixProb) * pivotPosBudget (lpSep z u v) =
        clusterLPRoundingRatio * lpSep z u v := fun u v ↦ by
      have hden : (1 : ℝ) + lpSep z u v ≠ 0 := by linarith [(lpSep_mem_Icc hz u v).1]
      rw [clusterLPRoundingMixProb_def, clusterLPRoundingRatio_def, clusterRoundingSepProb_def,
        pivotPosBudget_def]; field_simp [hden]; ring
    have hneg : ∀ u v : V, clusterLPRoundingMixProb * clusterRoundingJoinProb z u v +
        (1 - clusterLPRoundingMixProb) * pivotNegBudget (lpSep z u v) =
        clusterLPRoundingRatio * (1 - lpSep z u v) := fun u v ↦ by
      have hden : (1 : ℝ) + lpSep z u v ≠ 0 := by linarith [(lpSep_mem_Icc hz u v).1]
      rw [clusterLPRoundingMixProb_def, clusterLPRoundingRatio_def, clusterRoundingJoinProb_def,
        pivotNegBudget_def]; field_simp [hden]; ring
    have hspos : clusterLPRoundingMixProb *
          (∑ u : V, ∑ v ∈ G.neighborFinset u, clusterRoundingSepProb z u v) +
        (1 - clusterLPRoundingMixProb) *
          (∑ u : V, ∑ v ∈ G.neighborFinset u, pivotPosBudget (lpSep z u v)) =
        clusterLPRoundingRatio * ∑ u : V, ∑ v ∈ G.neighborFinset u, lpSep z u v := by
      simp_rw [mul_sum, ← sum_add_distrib, hpos]
    have hsneg : clusterLPRoundingMixProb *
          (∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, clusterRoundingJoinProb z u v) +
        (1 - clusterLPRoundingMixProb) *
          (∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, pivotNegBudget (lpSep z u v)) =
        clusterLPRoundingRatio * ∑ u : V, ∑ v ∈ Gᶜ.neighborFinset u, (1 - lpSep z u v) := by
      simp_rw [mul_sum, ← sum_add_distrib, hneg]
    dsimp only [B]; linarith
  have h1mp : 0 ≤ 1 - clusterLPRoundingMixProb :=
    sub_nonneg.mpr clusterLPRoundingMixProb_mem_Icc.2
  rw [hybridRoundingExpectedCost_def]; nlinarith

/-- Pairwise-objective slack corollary of `cao_clusterLP_hybridRounding_ratio`: for every
feasible Cluster LP solution $z$ and every $\varepsilon \ge 0$, the hybrid rounding expected cost
is at most $(1.485 + \varepsilon)\,\mathrm{obj}(x(z))$. -/
theorem cao_clusterLP_hybridRounding_ratio_add_eps
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {z : Finset V → ℝ} (hz : IsClusterLPFeasible z) {ε : ℝ} (hε : 0 ≤ ε) :
    hybridRoundingExpectedCost G z clusterLPRoundingMixProb ≤
      (clusterLPRoundingRatio + ε) * lpObj G (lpSep z) := by
  rw [lpObj_lpSep_eq_lpCost G hz]
  have hbase := cao_clusterLP_hybridRounding_ratio G hz
  have hnn : 0 ≤ lpCost G z := lpCost_nonneg G hz.nonneg
  nlinarith

/-! ### Unmarked base-case and sharpness theorems (standard Lean axioms) -/

/-- Unconditional zero-optimum base case for `cohenAddad_preclustering_exists` (proved under
standard Lean axioms): whenever `optCost G = 0` and $\varepsilon \in (0, 1]$, taking
$\mathcal{K} = \{S \in \mathrm{OPT} \mid |S| \ge 2\}$ and $E_{\mathrm{adm}} = \emptyset$
yields an $\varepsilon$-similar preclustering with $c_1 = c_2 = 0$ and an $\varepsilon$-large
clustering achieving cost $(1 + \varepsilon)\,\mathrm{opt}(G) = 0$ with
$|E_{\mathrm{adm}}| = 0$. -/
theorem cohenAddad_preclustering_base_optCost_eq_zero
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hopt : optCost G = 0) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ (atoms : Finset (Finset V)) (adm : SimpleGraph V) (_ : DecidableRel adm.Adj)
      (C : Finpartition (Finset.univ : Finset V)),
      IsEpsSimilarPreclustering G atoms adm ε 0 0 ∧
      IsEpsLargeClustering G atoms adm ε C ∧
      clusteringCost G C ≤ (1 + ε) * optCost G ∧
      (#adm.edgeFinset : ℝ) ≤ 0 := by
  obtain ⟨atoms, hsim, hlarge⟩ := exists_preclustering_of_optCost_eq_zero G hopt hε₀ hε₁
  refine ⟨atoms, ⊥, inferInstance, optClustering G, hsim, hlarge, ?_, ?_⟩
  · rw [clusteringCost_optClustering, hopt, mul_zero]
  · simp

private def pathGraphFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private local instance instDecidableRelPathGraphFin3 : DecidableRel pathGraphFin3.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private def twoOnePartitionFin3 : Finpartition (Finset.univ : Finset (Fin 3)) where
  parts := {{0, 1}, {2}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    simp only [mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  sup_parts := by decide
  bot_notMem := by decide

/-- Sharpness counterexample for `cohenAddad_preclustering_exists` (proved under standard Lean
axioms): on the $3$-vertex path $0\text{--}1\text{--}2$, for every $\varepsilon \in (0, 1)$
no clustering is simultaneously $\varepsilon$-large for the trivial empty preclustering
$(\emptyset, \bot)$ and within factor $1 + \varepsilon$ of `optCost`. Thus nontrivial atoms
or admissible edges are necessary in general. -/
theorem not_empty_preclustering_approx_path3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      (∀ u v : Fin 3, G.Adj u v ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ¬ ∃ C : Finpartition (Finset.univ : Finset (Fin 3)),
          IsEpsLargeClustering G ∅ ⊥ ε C ∧ clusteringCost G C ≤ (1 + ε) * optCost G := by
  refine ⟨pathGraphFin3, instDecidableRelPathGraphFin3, fun _ _ ↦ Iff.rfl, ?_⟩
  intro ε hε₀ hε₁ ⟨C, hlarge, hcost⟩
  have hopt_le : optCost pathGraphFin3 ≤ 1 := by
    have hle := optCost_le pathGraphFin3 twoOnePartitionFin3
    have hc : clusteringCost pathGraphFin3 twoOnePartitionFin3 = 1 := by
      rw [clusteringCost_def, twoOnePartitionFin3,
        sum_pair (by decide : ({0, 1} : Finset (Fin 3)) ≠ {2}), clusterCost_def,
        clusterCost_singleton]
      have h1 : #(pathGraphFin3.interedges {0, 1} ({0, 1} : Finset (Fin 3))ᶜ) = 1 := by decide
      have h2 : #(pathGraphFin3ᶜ.interedges {0, 1} {0, 1}) = 0 := by decide
      have h3 : pathGraphFin3.degree 2 = 1 := by decide
      rw [h1, h2, h3]; norm_num
    linarith
  have hsubsing : ∀ S ∈ C.parts, ∀ u ∈ S, ∀ v ∈ S, u = v := by
    intro S hS u hu v hv
    by_contra hne
    refine (hlarge S hS).2.1 u hu v hv ⟨hne, ?_, ?_⟩
    · rintro ⟨_, K, hK, _⟩; exact notMem_empty _ hK
    · intro h; exact h
  have hCbot : C = ⊥ := by
    ext S
    simp only [Finpartition.parts_bot, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and]
    constructor
    · intro hS
      obtain ⟨v, hv⟩ := C.nonempty_of_mem_parts hS
      refine ⟨v, ?_⟩
      ext u; simp only [mem_singleton]
      exact ⟨fun hu ↦ hu ▸ hv, fun hu ↦ hsubsing S hS u hu v hv⟩
    · rintro ⟨v, rfl⟩
      have hpart := C.part_mem.mpr (mem_univ v)
      have hv := C.mem_part (mem_univ v)
      have heq : C.part v = {v} := by
        ext u; simp only [mem_singleton]
        exact ⟨fun hu ↦ hsubsing _ hpart u hu v hv, fun hu ↦ hu ▸ hv⟩
      exact heq ▸ hpart
  have hbotCost : clusteringCost pathGraphFin3 C = 2 := by
    rw [hCbot, clusteringCost_bot, show #pathGraphFin3.edgeFinset = 2 by decide]; norm_num
  nlinarith

/-! ### Unit-cost-constant sharpness counterexample (`cliqueLeavesGraph k m`) -/

private def cliqueLeavesGraph (k m : ℕ) : SimpleGraph (Fin (k + m)) where
  Adj u v := u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private local instance instDecidableRelCliqueLeavesGraph (k m : ℕ) :
    DecidableRel (cliqueLeavesGraph k m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < k ∧ v.1 < k) ∨ u.1 = 0 ∨ v.1 = 0)))

private lemma clusteringCost_ge_part_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finpartition (Finset.univ : Finset V))
    {S : Finset V} (hS : S ∈ C.parts) :
    (#(G.interedges S Sᶜ) : ℝ) + (#(Gᶜ.interedges S S) : ℝ) / 2 ≤ clusteringCost G C := by
  have hdisj : ((C.parts.erase S : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      fun T ↦ G.interedges T Tᶜ := by
    intro T₁ hT₁ T₂ hT₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    exact Finset.disjoint_left.mp
      (C.disjoint (mem_of_mem_erase hT₁) (mem_of_mem_erase hT₂) hne)
      (G.mem_interedges_iff.mp hp₁).1 (G.mem_interedges_iff.mp hp₂).1
  have hsub : G.interedges Sᶜ S ⊆ (C.parts.erase S).biUnion fun T ↦ G.interedges T Tᶜ := by
    intro ⟨u, v⟩ hp
    rcases G.mk_mem_interedges_iff.mp hp with ⟨huSc, hvS, hadj⟩
    refine mem_biUnion.mpr ⟨C.part u, mem_erase.mpr ⟨fun heq ↦ ?_, C.part_mem.mpr (mem_univ u)⟩,
      G.mk_mem_interedges_iff.mpr ⟨C.mem_part (mem_univ u), mem_compl.mpr fun hvT ↦ ?_, hadj⟩⟩
    · exact mem_compl.mp huSc (heq ▸ C.mem_part (mem_univ u))
    · have hne : C.part u ≠ S := fun heq ↦ mem_compl.mp huSc (heq ▸ C.mem_part (mem_univ u))
      exact Finset.disjoint_left.mp (C.disjoint (C.part_mem.mpr (mem_univ u)) hS hne) hvT hvS
  have hcomm : #(G.interedges S Sᶜ) = #(G.interedges Sᶜ S) := by
    have : Std.Symm G.Adj := G.symm
    exact Rel.card_interedges_comm S Sᶜ
  have hrest : (#(G.interedges S Sᶜ) : ℝ) / 2 ≤ ∑ T ∈ C.parts.erase S, clusterCost G T := by
    have hcard : #(G.interedges S Sᶜ) ≤ ∑ T ∈ C.parts.erase S, #(G.interedges T Tᶜ) := by
      rw [hcomm, ← card_biUnion hdisj]; exact card_le_card hsub
    have hcardR : (#(G.interedges S Sᶜ) : ℝ) ≤
        ∑ T ∈ C.parts.erase S, (#(G.interedges T Tᶜ) : ℝ) := by
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hcard
    have hsum : ∑ T ∈ C.parts.erase S, (#(G.interedges T Tᶜ) : ℝ) / 2 ≤
        ∑ T ∈ C.parts.erase S, clusterCost G T :=
      sum_le_sum fun T _ ↦ by
        rw [clusterCost_def]
        have : (0 : ℝ) ≤ (#(Gᶜ.interedges T T) : ℝ) := Nat.cast_nonneg _
        linarith
    rw [← sum_div] at hsum; linarith
  rw [clusteringCost_def, ← add_sum_erase _ _ hS, clusterCost_def]
  linarith

private lemma card_filter_lt_fin (k m : ℕ) :
    #(Finset.univ.filter fun u : Fin (k + m) ↦ u.1 < k) = k := by
  let f : Fin k ↪ Fin (k + m) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, by
      intro i j h; exact Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  have hbij : (Finset.univ.filter fun u : Fin (k + m) ↦ u.1 < k) = Finset.univ.map f := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_map, f]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [hbij, card_map, card_univ, Fintype.card_fin]

private lemma card_filter_ge_fin (k m : ℕ) :
    #(Finset.univ.filter fun u : Fin (k + m) ↦ k ≤ u.1) = m := by
  let f : Fin m ↪ Fin (k + m) :=
    ⟨fun i ↦ ⟨k + i.1, by omega⟩, fun i j h ↦ Fin.ext (by
      have hv : k + i.1 = k + j.1 := congrArg Fin.val h
      omega)⟩
  have hfval : ∀ i : Fin m, (f i).1 = k + i.1 := fun _ ↦ rfl
  have hbij : (Finset.univ.filter fun u : Fin (k + m) ↦ k ≤ u.1) = Finset.univ.map f := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hu; exact ⟨⟨u.1 - k, by omega⟩, Fin.ext (by rw [hfval]; dsimp; omega)⟩
    · rintro ⟨i, rfl⟩; rw [hfval]; omega
  rw [hbij, card_map, card_univ, Fintype.card_fin]

private lemma optCost_cliqueLeavesGraph_le (k m : ℕ) (hk : 1 ≤ k) :
    optCost (cliqueLeavesGraph k m) ≤ (m : ℝ) := by
  let G := cliqueLeavesGraph k m
  let v₀ : Fin (k + m) := ⟨0, by omega⟩
  let K₀ : Finset (Fin (k + m)) := Finset.univ.filter fun u ↦ u.1 < k
  let L₀ : Finset (Fin (k + m)) := Finset.univ.filter fun u ↦ k ≤ u.1
  have hv₀K₀ : v₀ ∈ K₀ := mem_filter.mpr ⟨mem_univ _, by dsimp [v₀]; omega⟩
  have hK₀_ne : K₀.Nonempty := ⟨v₀, hv₀K₀⟩
  have hL₀_card : #L₀ = m := card_filter_ge_fin k m
  have hK₀_notMem : K₀ ∉ L₀.image (fun l ↦ ({l} : Finset (Fin (k + m)))) := by
    intro hmem
    rcases mem_image.mp hmem with ⟨l, hl, heq⟩
    have hv₀ : v₀ ∈ ({l} : Finset (Fin (k + m))) := heq ▸ hv₀K₀
    have hlval : l.1 = 0 := congrArg Fin.val (mem_singleton.mp hv₀).symm
    have hlk : k ≤ l.1 := (mem_filter.mp hl).2
    omega
  let C₀ : Finpartition (Finset.univ : Finset (Fin (k + m))) :=
    { parts := insert K₀ (L₀.image fun l ↦ {l})
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A hA B hB hne
        simp only [mem_coe, mem_insert, mem_image] at hA hB
        rcases hA with rfl | ⟨l₁, hl₁, rfl⟩ <;> rcases hB with rfl | ⟨l₂, hl₂, rfl⟩
        · exact absurd rfl hne
        · exact disjoint_singleton_right.mpr fun h ↦ by
            have h1 := (mem_filter.mp h).2; have h2 := (mem_filter.mp hl₂).2; omega
        · exact disjoint_singleton_left.mpr fun h ↦ by
            have h1 := (mem_filter.mp h).2; have h2 := (mem_filter.mp hl₁).2; omega
        · exact disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
      sup_parts := by
        ext u; simp only [mem_sup, mem_insert, mem_image, mem_univ, iff_true]
        by_cases hu : u.1 < k
        · exact ⟨K₀, Or.inl rfl, mem_filter.mpr ⟨mem_univ _, hu⟩⟩
        · exact ⟨{u}, Or.inr ⟨u, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩, mem_singleton_self u⟩
      bot_notMem := by
        simp only [bot_eq_empty, mem_insert, mem_image, not_or, not_exists, not_and]
        exact ⟨hK₀_ne.ne_empty.symm, fun l _ h ↦ singleton_ne_empty l h⟩ }
  have hcostK₀ : clusterCost G K₀ = (m : ℝ) / 2 := by
    have hpos : G.interedges K₀ K₀ᶜ = {v₀} ×ˢ L₀ := by
      ext ⟨u, v⟩
      rw [G.mk_mem_interedges_iff]
      simp only [mem_compl, mem_product, mem_singleton, K₀, L₀, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hu, hv, _, h1 | h2 | h3⟩
        · omega
        · exact ⟨Fin.ext h2, by omega⟩
        · omega
      · rintro ⟨rfl, hv⟩
        exact ⟨by dsimp [v₀]; omega, by omega, fun h ↦ by
          have := congrArg Fin.val h; dsimp [v₀] at this; omega, Or.inr (Or.inl rfl)⟩
    have hneg : Gᶜ.interedges K₀ K₀ = ∅ := by
      ext ⟨u, v⟩
      rw [Gᶜ.mk_mem_interedges_iff, compl_adj]
      simp only [notMem_empty, iff_false, K₀, mem_filter, mem_univ, true_and]
      rintro ⟨hu, hv, hne, hnadj⟩
      exact hnadj ⟨hne, Or.inl ⟨hu, hv⟩⟩
    rw [clusterCost_def, hpos, hneg, card_product, card_singleton, one_mul, hL₀_card, card_empty]
    simp
  have hcostL : ∀ l ∈ L₀, clusterCost G {l} = 1 / 2 := fun l hl ↦ by
    have hlk : k ≤ l.1 := (mem_filter.mp hl).2
    have hneigh : G.neighborFinset l = {v₀} := by
      ext u; rw [mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨_, h1 | h2 | h3⟩
        · omega
        · omega
        · exact Fin.ext h3
      · rintro rfl
        exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega,
          Or.inr (Or.inr rfl)⟩
    rw [clusterCost_singleton, ← card_neighborFinset_eq_degree, hneigh, card_singleton,
      Nat.cast_one]
  have hsumL : ∑ S ∈ L₀.image (fun l ↦ ({l} : Finset (Fin (k + m)))), clusterCost G S =
      (m : ℝ) / 2 := by
    rw [sum_image (fun _ _ _ _ h ↦ singleton_injective h), sum_congr rfl hcostL, sum_const,
      hL₀_card, nsmul_eq_mul]; ring
  have hC₀ : clusteringCost G C₀ = (m : ℝ) := by
    rw [clusteringCost_def, show C₀.parts = insert K₀ (L₀.image fun l ↦ {l}) from rfl,
      sum_insert hK₀_notMem, hcostK₀, hsumL]; ring
  exact hC₀ ▸ optCost_le G C₀

private lemma cliqueLeavesGraph_cost_lower_bound {k m : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hm_gt : (1 - ε) / ε * (k : ℝ) < (m : ℝ)) (hε₀ : 0 < ε)
    {atoms : Finset (Finset (Fin (k + m)))} {adm : SimpleGraph (Fin (k + m))}
    {C : Finpartition (Finset.univ : Finset (Fin (k + m)))}
    (hlarge : IsEpsLargeClustering (cliqueLeavesGraph k m) atoms adm ε C) :
    (m : ℝ) + (k : ℝ) - 2 ≤ clusteringCost (cliqueLeavesGraph k m) C := by
  let G := cliqueLeavesGraph k m
  let v₀ : Fin (k + m) := ⟨0, by omega⟩
  let S := C.part v₀
  have hS : S ∈ C.parts := C.part_mem.mpr (mem_univ v₀)
  have hv₀S : v₀ ∈ S := C.mem_part (mem_univ v₀)
  have hbase := clusteringCost_ge_part_interedges G C hS
  have hdeg₀ : G.degree v₀ = k + m - 1 := by
    have hneigh : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
      ext u; rw [mem_neighborFinset]; simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, Or.inr (Or.inl rfl)⟩⟩
    rw [← card_neighborFinset_eq_degree, hneigh, card_erase_of_mem (mem_univ v₀), card_univ,
      Fintype.card_fin]
  by_cases hcard1 : #S = 1
  · have hSsing : S = {v₀} := by
      rcases card_eq_one.mp hcard1 with ⟨w, hw⟩
      have : v₀ = w := mem_singleton.mp (hw ▸ hv₀S)
      exact this ▸ hw
    have hinter : #(G.interedges S Sᶜ) = k + m - 1 := by
      have hsub : G.interedges {v₀} ({v₀} : Finset (Fin (k + m)))ᶜ =
          {v₀} ×ˢ G.neighborFinset v₀ := by
        ext ⟨u, v⟩
        rw [G.mk_mem_interedges_iff]
        simp only [mem_singleton, mem_compl, mem_product, mem_neighborFinset]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h1 ▸ h3⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun hv ↦ G.loopless.irrefl v₀ (hv ▸ h2), h1 ▸ h2⟩⟩
      rw [hSsing, hsub, card_product, card_singleton, one_mul, card_neighborFinset_eq_degree, hdeg₀]
    have hnn : (0 : ℝ) ≤ (#(Gᶜ.interedges S S) : ℝ) / 2 := by positivity
    have hcast : (#(G.interedges S Sᶜ) : ℝ) = (k : ℝ) + (m : ℝ) - 1 := by
      rw [hinter, Nat.cast_sub (by omega : 1 ≤ k + m)]; push_cast; ring
    linarith
  · have hcard_gt : 1 < #S := by
      have hpos : 0 < #S := card_pos.mpr ⟨v₀, hv₀S⟩
      omega
    have hS_ge_eps : ε * (posDeg G v₀ : ℝ) ≤ (#S : ℝ) := (hlarge S hS).2.2 hcard_gt v₀ hv₀S
    have hposDeg : (posDeg G v₀ : ℝ) = (k : ℝ) + (m : ℝ) := by
      rw [posDeg_def, hdeg₀, Nat.sub_add_cancel (by omega : 1 ≤ k + m)]; push_cast; ring
    have hS_gt_k : (k : ℝ) < (#S : ℝ) := by
      have h1 : (1 - ε) * (k : ℝ) < ε * (m : ℝ) := by
        have := mul_lt_mul_of_pos_left hm_gt hε₀
        field_simp [hε₀.ne'] at this; linarith
      nlinarith
    have hS_ge_k1 : k + 1 ≤ #S := by
      have : k < #S := by exact_mod_cast hS_gt_k
      omega
    let K₀ : Finset (Fin (k + m)) := Finset.univ.filter fun u ↦ u.1 < k
    let L₀ : Finset (Fin (k + m)) := Finset.univ.filter fun u ↦ k ≤ u.1
    let A : Finset (Fin (k + m)) := (S ∩ K₀).erase v₀
    let B : Finset (Fin (k + m)) := S ∩ L₀
    have hK₀_card : #K₀ = k := card_filter_lt_fin k m
    have hL₀_card : #L₀ = m := card_filter_ge_fin k m
    have hSK₀ : #(S ∩ K₀) = #A + 1 := by
      have hv₀SK₀ : v₀ ∈ S ∩ K₀ :=
        mem_inter.mpr ⟨hv₀S, mem_filter.mpr ⟨mem_univ _, by dsimp [v₀]; omega⟩⟩
      exact (card_erase_add_one hv₀SK₀).symm
    have hS_split : #S = 1 + #A + #B := by
      have hunion : S = (S ∩ K₀) ∪ (S ∩ L₀) := by
        ext u; simp only [mem_union, mem_inter, K₀, L₀, mem_filter, mem_univ, true_and]
        exact ⟨fun hu ↦ if h : u.1 < k then Or.inl ⟨hu, h⟩ else Or.inr ⟨hu, by omega⟩,
          fun h ↦ h.elim (·.1) (·.1)⟩
      have hdisj : Disjoint (S ∩ K₀) (S ∩ L₀) := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        have := (mem_filter.mp (mem_inter.mp h1).2).2
        have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
      have hcard_union : #S = #(S ∩ K₀) + #(S ∩ L₀) := by
        rw [← card_union_of_disjoint hdisj, ← hunion]
      change #S = #(S ∩ K₀) + #B at hcard_union
      omega
    have hA_le : #A + 1 ≤ k := calc
      #A + 1 = #(S ∩ K₀) := hSK₀.symm
      _ ≤ #K₀ := card_le_card inter_subset_right
      _ = k := hK₀_card
    have hB_le : #B ≤ m := calc
      #B ≤ #L₀ := card_le_card inter_subset_right
      _ = m := hL₀_card
    have hAB_ge : k ≤ #A + #B := by omega
    have hB_ge1 : 1 ≤ #B := by omega
    have hpos_card : (#A + 1) * (k - 1 - #A) + (m - #B) ≤ #(G.interedges S Sᶜ) := by
      have hsub : ((S ∩ K₀) ×ˢ (K₀ \ S)) ∪ ({v₀} ×ˢ (L₀ \ S)) ⊆ G.interedges S Sᶜ := by
        intro ⟨u, v⟩ hp
        rcases mem_union.mp hp with hp1 | hp2
        · rcases mem_product.mp hp1 with ⟨hu, hv⟩; dsimp only at hu hv
          have huS := (mem_inter.mp hu).1
          have huK := (mem_filter.mp (mem_inter.mp hu).2).2
          have hvK := (mem_filter.mp (mem_sdiff.mp hv).1).2
          have hvS := (mem_sdiff.mp hv).2
          exact G.mk_mem_interedges_iff.mpr ⟨huS, mem_compl.mpr hvS,
            fun h ↦ hvS (h ▸ huS), Or.inl ⟨huK, hvK⟩⟩
        · rcases mem_product.mp hp2 with ⟨hu, hv⟩; dsimp only at hu hv
          have hu0 : u = v₀ := mem_singleton.mp hu
          have hvS := (mem_sdiff.mp hv).2
          subst hu0
          exact G.mk_mem_interedges_iff.mpr ⟨hv₀S, mem_compl.mpr hvS,
            fun h ↦ hvS (h ▸ hv₀S), Or.inr (Or.inl rfl)⟩
      have hdisj : Disjoint ((S ∩ K₀) ×ˢ (K₀ \ S)) ({v₀} ×ˢ (L₀ \ S)) :=
        Finset.disjoint_left.mpr fun ⟨_, v⟩ h1 h2 ↦ by
          have hv1 := (mem_product.mp h1).2; have hv2 := (mem_product.mp h2).2
          dsimp only at hv1 hv2
          have := (mem_filter.mp (mem_sdiff.mp hv1).1).2
          have := (mem_filter.mp (mem_sdiff.mp hv2).1).2; omega
      have hKdiff : #(K₀ \ S) = k - 1 - #A := by
        have := card_sdiff_add_card_inter K₀ S
        rw [inter_comm, hSK₀, hK₀_card] at this; omega
      have hLdiff : #(L₀ \ S) = m - #B := by
        have h := card_sdiff_add_card_inter L₀ S
        rw [inter_comm, hL₀_card] at h
        change #(L₀ \ S) + #B = m at h; omega
      calc (#A + 1) * (k - 1 - #A) + (m - #B)
          = #((S ∩ K₀) ×ˢ (K₀ \ S)) + #({v₀} ×ˢ (L₀ \ S)) := by
            rw [card_product, card_product, card_singleton, one_mul, hSK₀, hKdiff, hLdiff]
        _ = #(((S ∩ K₀) ×ˢ (K₀ \ S)) ∪ ({v₀} ×ˢ (L₀ \ S))) := (card_union_of_disjoint hdisj).symm
        _ ≤ #(G.interedges S Sᶜ) := card_le_card hsub
    have hneg_card : 2 * #A * #B + #B * (#B - 1) ≤ #(Gᶜ.interedges S S) := by
      let offDiagB := (B ×ˢ B).filter fun p : Fin (k + m) × Fin (k + m) ↦ p.1 ≠ p.2
      have hsub : ((A ×ˢ B) ∪ (B ×ˢ A)) ∪ offDiagB ⊆ Gᶜ.interedges S S := by
        intro ⟨u, v⟩ hp
        rcases mem_union.mp hp with hp1 | hp2
        · rcases mem_union.mp hp1 with hAB | hBA
          · rcases mem_product.mp hAB with ⟨hu, hv⟩; dsimp only at hu hv
            have hu0 : u ≠ v₀ := (mem_erase.mp hu).1
            have huSK := (mem_erase.mp hu).2
            have huK : u.1 < k := (mem_filter.mp (mem_inter.mp huSK).2).2
            have hvL : k ≤ v.1 := (mem_filter.mp (mem_inter.mp hv).2).2
            refine Gᶜ.mk_mem_interedges_iff.mpr
              ⟨(mem_inter.mp huSK).1, (mem_inter.mp hv).1, fun h ↦ ?_, fun h ↦ ?_⟩
            · have := congrArg Fin.val h; omega
            · rcases h.2 with ⟨_, hvk⟩ | hu0' | hv0'
              · omega
              · exact hu0 (Fin.ext hu0')
              · omega
          · rcases mem_product.mp hBA with ⟨hu, hv⟩; dsimp only at hu hv
            have hv0 : v ≠ v₀ := (mem_erase.mp hv).1
            have hvSK := (mem_erase.mp hv).2
            have hvK : v.1 < k := (mem_filter.mp (mem_inter.mp hvSK).2).2
            have huL : k ≤ u.1 := (mem_filter.mp (mem_inter.mp hu).2).2
            refine Gᶜ.mk_mem_interedges_iff.mpr
              ⟨(mem_inter.mp hu).1, (mem_inter.mp hvSK).1, fun h ↦ ?_, fun h ↦ ?_⟩
            · have := congrArg Fin.val h; omega
            · rcases h.2 with ⟨huk, _⟩ | hu0' | hv0'
              · omega
              · omega
              · exact hv0 (Fin.ext hv0')
        · rcases mem_filter.mp hp2 with ⟨hBB, hne⟩
          rcases mem_product.mp hBB with ⟨hu, hv⟩; dsimp only at hu hv hne
          have huL : k ≤ u.1 := (mem_filter.mp (mem_inter.mp hu).2).2
          have hvL : k ≤ v.1 := (mem_filter.mp (mem_inter.mp hv).2).2
          refine Gᶜ.mk_mem_interedges_iff.mpr
            ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1, hne, fun h ↦ ?_⟩
          rcases h.2 with ⟨huk, _⟩ | hu0' | hv0' <;> omega
      have hdisj1 : Disjoint (A ×ˢ B) (B ×ˢ A) := Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 ↦ by
        have hu1 := (mem_product.mp h1).1; have hu2 := (mem_product.mp h2).1
        dsimp only at hu1 hu2
        have := (mem_filter.mp (mem_inter.mp (mem_erase.mp hu1).2).2).2
        have := (mem_filter.mp (mem_inter.mp hu2).2).2; omega
      have hdisj2 : Disjoint ((A ×ˢ B) ∪ (B ×ˢ A)) offDiagB :=
        Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦ by
          have hBB := (mem_filter.mp h2).1
          rcases mem_union.mp h1 with hAB | hBA
          · have hu1 := (mem_product.mp hAB).1; have hu2 := (mem_product.mp hBB).1
            dsimp only at hu1 hu2
            have := (mem_filter.mp (mem_inter.mp (mem_erase.mp hu1).2).2).2
            have := (mem_filter.mp (mem_inter.mp hu2).2).2; omega
          · have hv1 := (mem_product.mp hBA).2; have hv2 := (mem_product.mp hBB).2
            dsimp only at hv1 hv2
            have := (mem_filter.mp (mem_inter.mp (mem_erase.mp hv1).2).2).2
            have := (mem_filter.mp (mem_inter.mp hv2).2).2; omega
      have hoff : #offDiagB = #B * (#B - 1) := by
        have hdiag : (B ×ˢ B).filter (fun p : Fin (k + m) × Fin (k + m) ↦ p.1 = p.2) =
            B.image fun u ↦ (u, u) := by
          ext ⟨u, v⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hu, _⟩, heq⟩ ↦ ⟨u, hu, rfl, heq⟩,
            fun ⟨w, hw, h1, h2⟩ ↦ ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
        have hpart := card_filter_add_card_filter_not (s := B ×ˢ B)
          (p := fun p : Fin (k + m) × Fin (k + m) ↦ p.1 = p.2)
        rw [hdiag, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), card_product] at hpart
        have hmul : #B * #B = #B + #B * (#B - 1) := by
          cases hB : #B with
          | zero => simp
          | succ n => simp [Nat.mul_succ]; ring
        have : #offDiagB + #B = #B * #B := by dsimp [offDiagB]; omega
        omega
      calc 2 * #A * #B + #B * (#B - 1)
          = #((A ×ˢ B) ∪ (B ×ˢ A)) + #offDiagB := by
            rw [card_union_of_disjoint hdisj1, card_product, card_product, hoff]; ring
        _ = #(((A ×ˢ B) ∪ (B ×ˢ A)) ∪ offDiagB) := (card_union_of_disjoint hdisj2).symm
        _ ≤ #(Gᶜ.interedges S S) := card_le_card hsub
    have hposR : ((#A : ℝ) + 1) * ((k : ℝ) - 1 - (#A : ℝ)) + ((m : ℝ) - (#B : ℝ)) ≤
        (#(G.interedges S Sᶜ) : ℝ) := by
      have hcast : (((#A + 1) * (k - 1 - #A) + (m - #B) : ℕ) : ℝ) ≤
          (#(G.interedges S Sᶜ) : ℝ) := by exact_mod_cast hpos_card
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_sub (by omega : #A ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
        Nat.cast_sub hB_le] at hcast
      exact hcast
    have hnegR : 2 * (#A : ℝ) * (#B : ℝ) + (#B : ℝ) * ((#B : ℝ) - 1) ≤
        (#(Gᶜ.interedges S S) : ℝ) := by
      have hcast : ((2 * #A * #B + #B * (#B - 1) : ℕ) : ℝ) ≤
          (#(Gᶜ.interedges S S) : ℝ) := by exact_mod_cast hneg_card
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
        Nat.cast_sub hB_ge1, Nat.cast_one] at hcast
      exact hcast
    have hb12 : 0 ≤ ((#B : ℝ) - 1) * ((#B : ℝ) - 2) := by
      rcases (by omega : #B = 1 ∨ 2 ≤ #B) with hB1 | hB2
      · rw [hB1]; norm_num
      · have : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB2
        nlinarith
    have ha_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have hdiff_nn : (0 : ℝ) ≤ (k : ℝ) - (#A : ℝ) + (#B : ℝ) - 2 := by
      have h1 : (#A : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hA_le
      have h2 : (1 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast hB_ge1
      linarith
    nlinarith

/-- Sharpness counterexample (proved under standard Lean axioms): setting the cost-slack constant
`C_cost = 1` in `cohenAddad_preclustering_exists` is false for every $\varepsilon_0 > 0$, even
without any `IsEpsSimilarPreclustering` or admissible-edge constraints. On the `k`-clique plus
`m` leaves attached to vertex `0`, every $\varepsilon$-large clustering incurs cost at least
$m + k - 2 > (1 + \varepsilon)\,m \ge (1 + \varepsilon)\,\mathrm{opt}(G)$. -/
theorem not_cohenAddad_preclustering_unit_cost_constant :
    ¬ ∃ (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∃ (atoms : Finset (Finset V)) (adm : SimpleGraph V)
          (C : Finpartition (Finset.univ : Finset V)),
          IsEpsLargeClustering G atoms adm ε C ∧
          clusteringCost G C ≤ (1 + ε) * optCost G := by
  classical
  rintro ⟨ε₀, hε₀, hmain⟩
  let ε : ℝ := min ε₀ (1 / 2)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (10 / ε)
  have hk_mul : 10 < ε * (k : ℝ) := by
    have := mul_lt_mul_of_pos_left hk_gt hε_pos
    field_simp [hε_pos.ne'] at this; linarith
  have hk_ge2 : 2 ≤ k := by
    have : (2 : ℝ) < (k : ℝ) := by nlinarith
    exact_mod_cast this.le
  have h_ex : ∃ n : ℕ, (1 - ε) / ε * (k : ℝ) < (n : ℝ) := exists_nat_gt _
  let m : ℕ := Nat.find h_ex
  have hm_gt : (1 - ε) / ε * (k : ℝ) < (m : ℝ) := Nat.find_spec h_ex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.cast_zero] at hm_gt
    have : (0 : ℝ) ≤ (1 - ε) / ε * (k : ℝ) := by
      have : 0 ≤ 1 - ε := by linarith
      positivity
    linarith
  have hm_le : (m : ℝ) ≤ (1 - ε) / ε * (k : ℝ) + 1 := by
    have hprev : ¬ ((1 - ε) / ε * (k : ℝ) < ((m - 1 : ℕ) : ℝ)) :=
      Nat.find_min h_ex (by omega : m - 1 < m)
    rw [not_lt, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hprev
    linarith
  obtain ⟨atoms, adm, C, hlarge, hcost⟩ := hmain (cliqueLeavesGraph k m) ε hε_pos hε_le
  have hopt : optCost (cliqueLeavesGraph k m) ≤ (m : ℝ) :=
    optCost_cliqueLeavesGraph_le k m (by omega)
  have hlow : (m : ℝ) + (k : ℝ) - 2 ≤ clusteringCost (cliqueLeavesGraph k m) C :=
    cliqueLeavesGraph_cost_lower_bound hk_ge2 hm_gt hε_pos hlarge
  have hεm : ε * (m : ℝ) ≤ (1 - ε) * (k : ℝ) + ε := by
    have := mul_le_mul_of_nonneg_left hm_le hε_pos.le
    field_simp [hε_pos.ne'] at this; linarith
  nlinarith

/-- Unconditional fractional base witness for `cao_clusterLP_hybridRounding_ratio` (proved under
standard Lean axioms): there exist a $3$-vertex graph with single positive edge $\{0, 1\}$ and
a strictly fractional feasible Cluster LP solution with LP cost $1/3$ satisfying the $1.485$
hybrid rounding bound. -/
theorem cao_clusterLP_hybridRounding_base_fin3 :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (z : Finset (Fin 3) → ℝ),
      (∀ u v : Fin 3, G.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      IsClusterLPFeasible z ∧ z {0, 1} = 2 / 3 ∧ z {0} = 1 / 3 ∧ z {1} = 1 / 3 ∧ z {2} = 1 ∧
      lpCost G z = 1 / 3 ∧
      hybridRoundingExpectedCost G z clusterLPRoundingMixProb ≤
        clusterLPRoundingRatio * lpCost G z :=
  exists_fractional_hybridRounding_ratio_fin3

/-- Sharpness counterexample for `cao_clusterLP_hybridRounding_ratio` (proved under standard
Lean axioms): dropping `IsClusterLPFeasible z` invalidates the hybrid rounding approximation
bound, as witnessed by the infeasible zero assignment on $K_2$. -/
theorem not_cao_clusterLP_hybridRounding_without_feasible :
    ¬ (hybridRoundingExpectedCost (completeGraph (Fin 2)) 0 clusterLPRoundingMixProb ≤
      clusterLPRoundingRatio * lpCost (completeGraph (Fin 2)) 0) :=
  not_hybridRounding_ratio_without_feasible

end PaperLib.Optimization.CorrelationClustering
