/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation
public import PaperLib.Combinatorics.GraphMinor.HalinMeet

/-!
# Non-Distributivity of Minor-Monotone Halin Graph S-Functions

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that the complete lattice `SimpleGraph.HalinSFunction` of minor-monotone graph
S-functions is **not distributive** (even for finite binary joins and meets), refuting both infinite
distributivity laws
(`PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_inf_sSup_and_sup_sInf`,
`PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_forall_sup_sInf_eq`,
`PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_forall_inf_sSup_eq`).

## Mathematical overview

Using the `36`-vertex planar triangulation
`PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation.halinCounterexampleG`
($G = H_1 \oplus_{C_4} H_2$, $\eta(G) \le 4$) and the two `20`-vertex chord-completed
antiprism-bipyramids `SimpleGraph.antiprismM1` ($M_1$, $\eta(M_1) = 5$) and
`SimpleGraph.antiprismM2` ($M_2$, $\eta(M_2) \le 5$) from `HalinAntiprism` and
`HalinGluedTriangulation`, together with the apex-minor threshold constructor
`PaperLib.SimpleGraph.thresholdSFunction` from `HalinMeet`, define three minor-monotone Halin
S-functions:

* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessA`
  (`thresholdSFunction halinCounterexampleG 5 ...`, $a$),
* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessB`
  (`thresholdSFunction antiprismM1 5 ...`, $b$),
* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessC`
  (`thresholdSFunction antiprismM2 5 ...`, $c$).

1. **Upper bound `(a ⊔ (b ⊓ c)).eval G ≤ 5`**: `a.eval G ≤ 5` holds by construction, and since
   $G \subseteq K_0 \cong M_1 \oplus_{K_4} M_2$, the meet $b \sqcap c$ satisfies
   $(b \sqcap c)(G) \le \max\{(b \sqcap c)(M_1), (b \sqcap c)(M_2)\} \le 5$.
2. **Lower bound `6 ≤ ((a ⊔ b) ⊓ (a ⊔ c)).eval G`**: `4`-cutset unbreakability and apex-join
   non-minor obstructions yield `6 ≤ a.eval M₁`, `6 ≤ b.eval J₂`, and `6 ≤ c.eval J₁`. Any
   level-`5` clique-tree model $(K, T, X)$ of $G$ for $\min(a \sqcup b, a \sqcup c)$ has adhesions
   of size at most `4` that are cliques in $K \supseteq G$, localizing $V_1$ into $X_{i_1}$ and
   $V_2$ into $X_{i_2}$. If $i_1 = i_2$, then $G \subseteq K[X_{i_1}]$ forces both $J_1$ and
   $J_2$ into the bounding bag $B$, giving $(a \sqcup b)(B) \ge b(J_2) \ge 6$ and
   $(a \sqcup c)(B) \ge c(J_1) \ge 6$; if $i_1 \neq i_2$, path uniqueness in $T$ forces the
   `4`-separator $S = V_1 \cap V_2$ into the first adhesion edge from $i_1$ toward $i_2$, making $S$
   a clique in $K$ and hence embedding $M_1$ (and $J_1 \subseteq M_1$) into $K[X_{i_1}] \preceq B$,
   giving $(a \sqcup b)(B) \ge a(M_1) \ge 6$ and $(a \sqcup c)(B) \ge c(J_1) \ge 6$.

By contrast, replacing minor isotonicity by bounded induced-subgraph isotonicity yields the complete
distributive lattice `SimpleGraph.BoundedInducedSFunction` proved in `HalinSubgraphLattice`.

## Main declarations

All declarations live in `namespace PaperLib.Combinatorics.GraphMinor.HalinNonDistrib`:

* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessA`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessB`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.halinDistribWitnessC`.
* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.eval_sup_inf_halinCounterexampleG_le_five`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.six_le_eval_halinDistribWitnessA_antiprismM1`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.six_le_eval_halinDistribWitnessB_antiprismJ2`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.six_le_eval_halinDistribWitnessC_antiprismJ1`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.six_le_eval_inf_sup_halinCounterexampleG`.
* `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.lt_eval_sup_inf`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.exists_eval_sup_inf_ne`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.exists_sup_inf_ne`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.exists_inf_sup_ne`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_forall_sup_sInf_eq`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_forall_inf_sSup_eq`,
  `PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.HalinSFunction.not_inf_sSup_and_sup_sInf`.

Nonexistence of a compatible `CompleteDistribLattice` structure on `SimpleGraph.HalinSFunction`:
`PaperLib.Combinatorics.GraphMinor.HalinNonDistrib.not_exists_completeDistribLattice_halinSFunction`

## References

* R. Halin, "S-functions for graphs", *Journal of Geometry* 8(1–2) (1976), 171–186,
  `doi:10.1007/bf01917434`.
* K. Wagner, "Über eine Eigenschaft der ebenen Komplexe", *Mathematische Annalen* 114 (1937),
  570–590, `doi:10.1007/bf01594196`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, Cambridge University
  Press, 2002, `doi:10.1017/cbo9780511809088`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.Combinatorics.GraphMinor.HalinNonDistrib

open _root_.SimpleGraph PaperLib.SimpleGraph
open PaperLib.Combinatorics.GraphMinor.HalinGluedTriangulation

/-- First counterexample Halin S-function $a := \Theta_{G, 5}$ associated to the `36`-vertex planar
triangulation `halinCounterexampleG`. -/
noncomputable def halinDistribWitnessA : HalinSFunction :=
  thresholdSFunction halinCounterexampleG 5
    (hadwigerNum_halinCounterexampleG_le_four.trans (by omega))

/-- Second counterexample Halin S-function $b := \Theta_{M_1, 5}$ associated to the chord-completed
`(9, 2)` antiprism-bipyramid `antiprismM1`. -/
noncomputable def halinDistribWitnessB : HalinSFunction :=
  thresholdSFunction antiprismM1 5 hadwigerNum_antiprismM1_le_five

/-- Third counterexample Halin S-function $c := \Theta_{M_2, 5}$ associated to the chord-completed
`(6, 3)` antiprism-bipyramid `antiprismM2`. -/
noncomputable def halinDistribWitnessC : HalinSFunction :=
  thresholdSFunction antiprismM2 5 hadwigerNum_antiprismM2_le_five

/-- `halinDistribWitnessA` vanishes on any graph on `Fin 0`. -/
@[simp]
theorem halinDistribWitnessA_onFin_zero (G : SimpleGraph (Fin 0)) :
    halinDistribWitnessA.onFin 0 G = 0 :=
  halinDistribWitnessA.onFin_zero G

/-- `halinDistribWitnessB` vanishes on any graph on `Fin 0`. -/
@[simp]
theorem halinDistribWitnessB_onFin_zero (G : SimpleGraph (Fin 0)) :
    halinDistribWitnessB.onFin 0 G = 0 :=
  halinDistribWitnessB.onFin_zero G

/-- `halinDistribWitnessC` vanishes on any graph on `Fin 0`. -/
@[simp]
theorem halinDistribWitnessC_onFin_zero (G : SimpleGraph (Fin 0)) :
    halinDistribWitnessC.onFin 0 G = 0 :=
  halinDistribWitnessC.onFin_zero G

/-- On `halinCounterexampleG`, the S-function
`halinDistribWitnessA ⊔ (halinDistribWitnessB ⊓ halinDistribWitnessC)` evaluates to at most `5`. -/
theorem eval_sup_inf_halinCounterexampleG_le_five :
    (halinDistribWitnessA ⊔ (halinDistribWitnessB ⊓ halinDistribWitnessC)).eval
      halinCounterexampleG ≤ 5 := by
  rw [HalinSFunction.sup_eval, max_le_iff]
  refine ⟨thresholdSFunction_eval_self_le _ _ _, ?_⟩
  obtain ⟨g₁, g₂, K₀, hle, ⟨e⟩⟩ := halinCounterexampleG_le_cliqueSum
  have hM1 : (halinDistribWitnessB ⊓ halinDistribWitnessC).eval antiprismM1 ≤ 5 :=
    (HalinSFunction.eval_le_eval inf_le_left antiprismM1).trans
      (thresholdSFunction_eval_self_le _ _ _)
  have hM2 : (halinDistribWitnessB ⊓ halinDistribWitnessC).eval antiprismM2 ≤ 5 :=
    (HalinSFunction.eval_le_eval inf_le_right antiprismM2).trans
      (thresholdSFunction_eval_self_le _ _ _)
  calc
    (halinDistribWitnessB ⊓ halinDistribWitnessC).eval halinCounterexampleG
      ≤ (halinDistribWitnessB ⊓ halinDistribWitnessC).eval K₀ :=
        HalinSFunction.eval_mono_le hle _
    _ = (halinDistribWitnessB ⊓ halinDistribWitnessC).eval (cliqueSum g₁ g₂) :=
        e.eval_eq _
    _ = max ((halinDistribWitnessB ⊓ halinDistribWitnessC).eval antiprismM1)
          ((halinDistribWitnessB ⊓ halinDistribWitnessC).eval antiprismM2) :=
        HalinSFunction.eval_cliqueSum g₁ g₂ _
    _ ≤ 5 := max_le hM1 hM2

/-- `halinDistribWitnessA` evaluates `antiprismM1` to at least `6`. -/
theorem six_le_eval_halinDistribWitnessA_antiprismM1 :
    6 ≤ halinDistribWitnessA.eval antiprismM1 := by
  apply add_one_le_eval_thresholdSFunction (k := 5)
  · simp
  · intro A hA u hu v hv
    exact antiprismM1_unbreakable_four hA u hu v hv
  · exact not_isMinor_antiprismM1_join_halinCounterexampleG

/-- `halinDistribWitnessB` evaluates `antiprismJ2` to at least `6`. -/
theorem six_le_eval_halinDistribWitnessB_antiprismJ2 :
    6 ≤ halinDistribWitnessB.eval antiprismJ2 := by
  apply add_one_le_eval_thresholdSFunction (k := 5)
  · simp
  · intro A hA u hu v hv
    exact antiprismBipyramid_unbreakable_four (m := 6) (r := 3) (by omega) (by omega) hA u hu v hv
  · exact not_isMinor_antiprismJ2_join_antiprismM1

/-- `halinDistribWitnessC` evaluates `antiprismJ1` to at least `6`. -/
theorem six_le_eval_halinDistribWitnessC_antiprismJ1 :
    6 ≤ halinDistribWitnessC.eval antiprismJ1 := by
  apply add_one_le_eval_thresholdSFunction (k := 5)
  · simp
  · intro A hA u hu v hv
    exact antiprismBipyramid_unbreakable_four (m := 9) (r := 2) (by omega) (by omega) hA u hu v hv
  · exact not_isMinor_antiprismJ1_join_antiprismM2

private lemma ncard_halinLeftVerts : halinLeftVerts.ncard = 20 := by
  have heq : halinLeftVerts = Set.range halinEmbLeft := by
    ext v
    simp only [mem_halinLeftVerts_iff, Set.mem_range]
    refine ⟨fun hv ↦ ⟨⟨v.1, hv⟩, ?_⟩, ?_⟩
    · ext
      simp
    · rintro ⟨i, rfl⟩
      simp [i.2]
  rw [heq, Set.ncard_range_of_injective halinEmbLeft.injective, Nat.card_fin]

private lemma reachable_induce_mono {V : Type*} {G K : SimpleGraph V} (hle : G ≤ K)
    {S : Set V} {x y : S} (hr : (G.induce S).Reachable x y) :
    (K.induce S).Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (Adj.reachable (G := K.induce S) (hle hadj)).trans ih

/-- On `halinCounterexampleG`,
`(halinDistribWitnessA ⊔ halinDistribWitnessB) ⊓ (halinDistribWitnessA ⊔ halinDistribWitnessC)`
evaluates to at least `6`. -/
theorem six_le_eval_inf_sup_halinCounterexampleG :
    6 ≤ ((halinDistribWitnessA ⊔ halinDistribWitnessB) ⊓
      (halinDistribWitnessA ⊔ halinDistribWitnessC)).eval halinCounterexampleG := by
  set a := halinDistribWitnessA
  set b := halinDistribWitnessB
  set c := halinDistribWitnessC
  by_contra! hlt
  have hle5 : ((a ⊔ b) ⊓ (a ⊔ c)).onFin 36 halinCounterexampleG ≤ 5 := by
    rw [← HalinSFunction.eval_fin]
    omega
  rw [HalinSFunction.inf_onFin_le_iff] at hle5
  let P : ∀ k : ℕ, SimpleGraph (Fin k) → ℕ :=
    fun k H ↦ min ((a ⊔ b).onFin k H) ((a ⊔ c).onFin k H)
  have hP_mono : ∀ {k₁ k₂ : ℕ} {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)},
      IsMinor H₁ H₂ → P k₁ H₁ ≤ P k₂ H₂ := fun hmin ↦
    min_le_min ((a ⊔ b).mono_isMinor hmin) ((a ⊔ c).mono_isMinor hmin)
  have hP_noK6 : ∀ n (B : SimpleGraph (Fin n)), P n B ≤ 5 → ¬ B.HasCliqueMinor 6 := by
    intro n B hPB hK6
    have hhad : 6 ≤ B.hadwigerNum := le_hadwigerNum_iff.mpr hK6
    have hab : 6 ≤ (a ⊔ b).onFin n B := by
      rw [← HalinSFunction.eval_fin]
      exact hhad.trans (hadwigerNum_le_eval (a ⊔ b) B)
    have hac : 6 ≤ (a ⊔ c).onFin n B := by
      rw [← HalinSFunction.eval_fin]
      exact hhad.trans (hadwigerNum_le_eval (a ⊔ c) B)
    have hmin6 : 6 ≤ P n B := le_min hab hac
    omega
  obtain ⟨K, I, hFinI, T, X, hGK, hTD, hadh, hbags⟩ :=
    boundedAchievable_exists_clique_tree (k := 5) hP_mono hP_noK6 hle5
  let _ : Fintype I := hFinI
  have hL_ne : halinLeftVerts.Nonempty := ⟨0, by simp⟩
  have hR_ne : halinRightVerts.Nonempty := by
    refine ⟨1, ?_⟩
    have h1 : (1 : Fin 36) ∈ halinSepVerts := by simp
    rw [← halinLeftVerts_inter_halinRightVerts] at h1
    exact h1.2
  obtain ⟨i₁, hi₁⟩ := exists_bag_superset_of_unbreakable hTD 4 (fun _ _ h ↦ (hadh h).1) hL_ne
    (fun A hA u hu v hv ↦
      reachable_induce_mono hGK (halinCounterexampleG_left_unbreakable_four hA hu hv))
  obtain ⟨i₂, hi₂⟩ := exists_bag_superset_of_unbreakable hTD 4 (fun _ _ h ↦ (hadh h).1) hR_ne
    (fun A hA u hu v hv ↦
      reachable_induce_mono hGK (halinCounterexampleG_right_unbreakable_four hA hu hv))
  have hcard_i₁ : 20 ≤ (X i₁).ncard := by
    rw [← ncard_halinLeftVerts]
    exact Set.ncard_le_ncard hi₁ (Set.toFinite _)
  have hbag_i₁ : ∃ (m : ℕ) (B : SimpleGraph (Fin m)), P m B ≤ 5 ∧ IsMinor (K.induce (X i₁)) B := by
    rcases hbags i₁ with h5 | hB
    · omega
    · exact hB
  obtain ⟨m, B, hPB, hminB⟩ := hbag_i₁
  by_cases heq : i₁ = i₂
  · subst heq
    have huniv : X i₁ = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← halinLeftVerts_union_halinRightVerts]
      exact Set.union_subset hi₁ hi₂
    have hG_min_K : IsMinor halinCounterexampleG (K.induce (X i₁)) := by
      refine IsMinor.of_injective_of_adj (f := fun v ↦ ⟨v, huniv ▸ trivial⟩)
        (fun u v h ↦ congrArg Subtype.val h) ?_
      intro u v hadj
      exact hGK hadj
    have hG_min_B : IsMinor halinCounterexampleG B := hG_min_K.trans hminB
    have hJ1_B : IsMinor antiprismJ1 B := isMinor_antiprismJ1_halinCounterexampleG.trans hG_min_B
    have hJ2_B : IsMinor antiprismJ2 B := isMinor_antiprismJ2_halinCounterexampleG.trans hG_min_B
    have hab6 : 6 ≤ (a ⊔ b).onFin m B := by
      rw [← HalinSFunction.eval_fin, HalinSFunction.sup_eval]
      exact le_trans six_le_eval_halinDistribWitnessB_antiprismJ2
        ((b.eval_mono_isMinor hJ2_B).trans (le_max_right _ _))
    have hac6 : 6 ≤ (a ⊔ c).onFin m B := by
      rw [← HalinSFunction.eval_fin, HalinSFunction.sup_eval]
      exact le_trans six_le_eval_halinDistribWitnessC_antiprismJ1
        ((c.eval_mono_isMinor hJ1_B).trans (le_max_right _ _))
    have h6 : 6 ≤ P m B := le_min hab6 hac6
    omega
  · obtain ⟨p, hp_pair, _⟩ := hTD.isTree.existsUnique_path i₁ i₂
    have hp : p.IsPath := hp_pair
    cases p with
    | nil => exact (heq rfl).elim
    | @cons _ j _ hadj q =>
      have hsep_sub : halinSepVerts ⊆ X i₁ ∩ X j := by
        intro s hs
        rw [← halinLeftVerts_inter_halinRightVerts] at hs
        have hs₁ : s ∈ X i₁ := hi₁ hs.1
        have hs₂ : s ∈ X i₂ := hi₂ hs.2
        have hmem := (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
          (hTD.preconnected_fiber s)) hs₁ hs₂ hp
        have hj_supp : j ∈ (Walk.cons hadj q).support :=
          List.mem_cons_of_mem _ q.start_mem_support
        exact ⟨hs₁, hmem hj_supp⟩
      have hcl_sep : K.IsClique halinSepVerts := ((hadh hadj).2).subset hsep_sub
      have hM1_left : IsMinor antiprismM1 (K.induce halinLeftVerts) :=
        isMinor_antiprismM1_induce_left_of_isClique hGK hcl_sep
      have hleft_i₁ : IsMinor (K.induce halinLeftVerts) (K.induce (X i₁)) := by
        refine IsMinor.of_injective_of_adj (f := fun v ↦ ⟨v.1, hi₁ v.2⟩)
          (fun u v h ↦ Subtype.ext (congrArg (Subtype.val : X i₁ → Fin 36) h)) ?_
        intro u v hadj_uv
        exact hadj_uv
      have hM1_B : IsMinor antiprismM1 B := (hM1_left.trans hleft_i₁).trans hminB
      have hJ1_B : IsMinor antiprismJ1 B :=
        (IsMinor.of_le antiprismJ1_le_antiprismM1).trans hM1_B
      have hab6 : 6 ≤ (a ⊔ b).onFin m B := by
        rw [← HalinSFunction.eval_fin, HalinSFunction.sup_eval]
        exact le_trans six_le_eval_halinDistribWitnessA_antiprismM1
          ((a.eval_mono_isMinor hM1_B).trans (le_max_left _ _))
      have hac6 : 6 ≤ (a ⊔ c).onFin m B := by
        rw [← HalinSFunction.eval_fin, HalinSFunction.sup_eval]
        exact le_trans six_le_eval_halinDistribWitnessC_antiprismJ1
          ((c.eval_mono_isMinor hJ1_B).trans (le_max_right _ _))
      have h6 : 6 ≤ P m B := le_min hab6 hac6
      omega

/-- Strict binary distributivity gap on `halinCounterexampleG`:
`(a ⊔ (b ⊓ c)).eval G ≤ 5 < 6 ≤ ((a ⊔ b) ⊓ (a ⊔ c)).eval G` for `a = halinDistribWitnessA`,
`b = halinDistribWitnessB`, `c = halinDistribWitnessC`, and `G = halinCounterexampleG`. -/
theorem HalinSFunction.lt_eval_sup_inf :
    (halinDistribWitnessA ⊔ (halinDistribWitnessB ⊓ halinDistribWitnessC)).eval
      halinCounterexampleG <
    ((halinDistribWitnessA ⊔ halinDistribWitnessB) ⊓
      (halinDistribWitnessA ⊔ halinDistribWitnessC)).eval halinCounterexampleG :=
  lt_of_le_of_lt eval_sup_inf_halinCounterexampleG_le_five
    six_le_eval_inf_sup_halinCounterexampleG

/-- There exist three minor-monotone Halin S-functions `a, b, c` such that evaluating
`(a ⊔ b) ⊓ (a ⊔ c)` on `halinCounterexampleG` strictly exceeds `max (a.eval G) ((b ⊓ c).eval G)`. -/
theorem HalinSFunction.exists_eval_sup_inf_ne :
    ∃ a b c : HalinSFunction,
      ((a ⊔ b) ⊓ (a ⊔ c)).eval halinCounterexampleG ≠
        max (a.eval halinCounterexampleG) ((b ⊓ c).eval halinCounterexampleG) := by
  refine ⟨halinDistribWitnessA, halinDistribWitnessB, halinDistribWitnessC, ?_⟩
  rw [← HalinSFunction.sup_eval]
  exact HalinSFunction.lt_eval_sup_inf.ne'

/-- Binary join does not distribute over binary meet in `SimpleGraph.HalinSFunction`. -/
theorem HalinSFunction.exists_sup_inf_ne :
    ∃ a b c : HalinSFunction, (a ⊔ b) ⊓ (a ⊔ c) ≠ a ⊔ (b ⊓ c) := by
  obtain ⟨a, b, c, hne⟩ := HalinSFunction.exists_eval_sup_inf_ne
  refine ⟨a, b, c, fun heq ↦ hne ?_⟩
  rw [heq, HalinSFunction.sup_eval]

/-- Binary meet does not distribute over binary join in `SimpleGraph.HalinSFunction`. -/
theorem HalinSFunction.exists_inf_sup_ne :
    ∃ x y z : HalinSFunction, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  by_contra! hdist
  obtain ⟨a, b, c, hne⟩ := HalinSFunction.exists_sup_inf_ne
  apply hne
  calc
    (a ⊔ b) ⊓ (a ⊔ c) = ((a ⊔ b) ⊓ a) ⊔ ((a ⊔ b) ⊓ c) := hdist (a ⊔ b) a c
    _ = a ⊔ (c ⊓ (a ⊔ b)) := by rw [inf_comm (a ⊔ b) a, inf_sup_self, inf_comm (a ⊔ b) c]
    _ = a ⊔ ((c ⊓ a) ⊔ (c ⊓ b)) := by rw [hdist c a b]
    _ = (a ⊔ (a ⊓ c)) ⊔ (b ⊓ c) := by rw [inf_comm c a, inf_comm c b, sup_assoc]
    _ = a ⊔ (b ⊓ c) := by rw [sup_inf_self]

/-- Arbitrary infima do not distribute under binary join in `SimpleGraph.HalinSFunction`. -/
theorem HalinSFunction.not_forall_sup_sInf_eq :
    ¬ ∀ (a : HalinSFunction) (s : Set HalinSFunction), a ⊔ sInf s = ⨅ b ∈ s, a ⊔ b := by
  intro hall
  obtain ⟨a, b, c, hne⟩ := HalinSFunction.exists_sup_inf_ne
  apply hne
  have h := hall a {b, c}
  simp only [sInf_pair, iInf_pair] at h
  exact h.symm

/-- Arbitrary suprema do not distribute under binary meet in `SimpleGraph.HalinSFunction`. -/
theorem HalinSFunction.not_forall_inf_sSup_eq :
    ¬ ∀ (a : HalinSFunction) (s : Set HalinSFunction), a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b := by
  intro hall
  obtain ⟨x, y, z, hne⟩ := HalinSFunction.exists_inf_sup_ne
  apply hne
  have h := hall x {y, z}
  simp only [sSup_pair, iSup_pair] at h
  exact h

/-- **Refutation of Complete Distributivity on Minor-Monotone Halin S-Functions**: under standard
Lean axioms, the conjunction of the two infinite distributivity laws fails on
`SimpleGraph.HalinSFunction`. -/
theorem HalinSFunction.not_inf_sSup_and_sup_sInf :
    ¬ ((∀ (a : HalinSFunction) (s : Set HalinSFunction), a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b) ∧
      (∀ (a : HalinSFunction) (s : Set HalinSFunction), a ⊔ sInf s = ⨅ b ∈ s, a ⊔ b)) :=
  fun h ↦ HalinSFunction.not_forall_sup_sInf_eq h.2

/-- `SimpleGraph.HalinSFunction` admits no `CompleteDistribLattice` structure compatible with its
pointwise partial order. -/
theorem not_exists_completeDistribLattice_halinSFunction :
    ¬ ∃ inst : CompleteDistribLattice HalinSFunction,
      inst.toPartialOrder = instPartialOrderHalinSFunction := by
  rintro ⟨inst, hpo⟩
  obtain ⟨a, b, c, hne⟩ := HalinSFunction.exists_sup_inf_ne
  have hlat : inst.toLattice = instCompleteLatticeHalinSFunction.toLattice := by
    apply Lattice.ext
    intro x y
    have hle_eq : inst.toPartialOrder.toLE = instPartialOrderHalinSFunction.toLE :=
      congrArg (fun p : PartialOrder HalinSFunction ↦ p.toLE) hpo
    change @LE.le _ inst.toPartialOrder.toLE x y ↔ @LE.le _ instPartialOrderHalinSFunction.toLE x y
    rw [hle_eq]
  have hd : @Max.max _ inst.toLattice.toMax a (@Min.min _ inst.toLattice.toMin b c) =
      @Min.min _ inst.toLattice.toMin (@Max.max _ inst.toLattice.toMax a b)
        (@Max.max _ inst.toLattice.toMax a c) :=
    @sup_inf_left _ inst.toDistribLattice a b c
  rw [hlat] at hd
  exact hne hd.symm

end PaperLib.Combinatorics.GraphMinor.HalinNonDistrib
