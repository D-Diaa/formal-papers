module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeed
import PaperLib.Combinatorics.SimpleGraph.BellSpeedCounting
import PaperLib.Combinatorics.SimpleGraph.BellSpeedDecomp
import PaperLib.Combinatorics.SimpleGraph.BellJumpLower
import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedCounting
import PaperLib.Combinatorics.SimpleGraph.MinimalFactorialSep
import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedRamsey
import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedShelah
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Speed Classification Theorems for Hereditary Graph Families

This module proves under standard Lean axioms the classical speed-jump classification theorems for
hereditary graph families on `PaperLib.SimpleGraph.GraphFamily` — Scheinerman's twin-class
characterization of the subfactorial layers, Alekseev's nine minimal factorial families, and the
Balogh–Bollobás–Weinreich / Atminas–Collins–Foniok–Lozin theorems characterizing hereditary
families below and minimally above the Bell numbers — together with derived corollaries, base cases,
and negative sharpness witnesses.

## Main results

* `PaperLib.SimpleGraph.scheinerman_hasBoundedTwinClasses_of_hasAtMostExponentialSpeed`: every
  hereditary graph family of at most exponential speed has bounded twin-equivalence classes.
* `PaperLib.SimpleGraph.alekseev_isMinimalFactorialFamily`,
  `PaperLib.SimpleGraph.alekseev_exists_minimalFactorialFamily_le`,
  `PaperLib.SimpleGraph.isMinimalFactorialFamily_iff`: Alekseev's classification of the nine
  minimal factorial hereditary families.
* `PaperLib.SimpleGraph.balogh_bollobas_weinreich_belowBell_structure`: bounded-deletion periodic
  patchwork $\mathcal{R}(D, F)$ structure of hereditary families below the Bell numbers.
* `PaperLib.SimpleGraph.atminas_collins_foniok_lozin_minimalAboveBell`: explicit classification of
  minimal hereditary families above the Bell numbers.
* `PaperLib.SimpleGraph.hasAtMostExponentialSpeed_iff_hasBoundedTwinClasses`: equivalence between at
  most exponential speed and bounded twin classes on hereditary families.
* `PaperLib.SimpleGraph.hasBoundedTwinClasses_emptyGraphFamily`,
  `PaperLib.SimpleGraph.not_hasAtMostExponentialSpeed_univGraphFamily`,
  `PaperLib.SimpleGraph.isStarForest_bot`,
  `PaperLib.SimpleGraph.bot_mem_pathForestFamily`,
  `PaperLib.SimpleGraph.completeGraph_four_notMem_pathForestFamily`: base cases and sharpness
  witnesses.

## References

* E. R. Scheinerman, "Local Representations Using Very Short Labels",
  *Discrete Math.* **203**:1–3 (1999), 237–244, Theorem 2, `doi:10.1016/S0012-365X(99)00027-8`.
* V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
  *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, Theorem 3, `MR1465596`.
* J. Balogh, B. Bollobás, and D. Weinreich, "The Speed of Hereditary Properties of Graphs",
  *J. Combin. Theory Ser. B* **79**:2 (2000), 109–126, Theorems 1–2, `doi:10.1006/jctb.2000.1952`.
* J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
  Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48, Theorem 1,
  `doi:10.1016/j.jctb.2005.02.005`.
* A. Atminas, A. Collins, J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary
  Graph Properties", *SIAM J. Discrete Math.* **30**:1 (2016), 322–338, Theorem 1,
  `doi:10.1137/15M1009992`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators Nat

/-! ### 0. Private Helpers for Minimal Factorial and Bell-Jump Dichotomies -/

private def minimalFactorialGeneratorEmbOfLe (kind : MinimalFactorialKind) {n m : ℕ}
    (hnm : n ≤ m) :
    minimalFactorialGenerator kind n ↪g minimalFactorialGenerator kind m where
  toFun := Sum.map (Fin.castLE hnm) (Fin.castLE hnm)
  inj' := Sum.map_injective.mpr ⟨Fin.castLE_injective hnm, Fin.castLE_injective hnm⟩
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> cases kind <;> simp [Fin.castLE_inj, Fin.castLE_le_castLE_iff]

private lemma mem_minimalFactorialFamily_generator (kind : MinimalFactorialKind) (m : ℕ) :
    (minimalFactorialFamily kind).Mem (minimalFactorialGenerator kind m) := by
  classical
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let G : SimpleGraph (Fin (m + m)) := (minimalFactorialGenerator kind m).comap e.symm
  have hiso : minimalFactorialGenerator kind m ≃g G :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [G] }
  refine ⟨m + m, G, ?_, ⟨hiso⟩⟩
  have htr {lc rc cm : Bool}
      (h : HasBoundedCrossDegreePartition (canonicalCrossGraph lc rc cm m) lc rc cm) :
      HasBoundedCrossDegreePartition ((canonicalCrossGraph lc rc cm m).comap e.symm) lc rc cm := by
    obtain ⟨side, h0, h1, hdeg⟩ := h
    refine ⟨fun u ↦ side (e.symm u),
      fun u v huv hu hv ↦ h0 _ _ (e.symm.injective.ne huv) hu hv,
      fun u v huv hu hv ↦ h1 _ _ (e.symm.injective.ne huv) hu hv,
      fun u ↦ (Finset.card_le_card_of_injOn e.symm (fun v hv ↦ ?_)
        (fun _ _ _ _ heq ↦ e.symm.injective heq)).trans (hdeg (e.symm u))⟩
    obtain ⟨_, hs, hc⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hc⟩
  cases kind
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph false false false m)
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph true false false m)
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph true true false m)
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph false false true m)
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph true false true m)
  · exact htr (hasBoundedCrossDegreePartition_canonicalCrossGraph true true true m)
  · exact ⟨m + m, G, ⟨m, ⟨hiso.symm.toEmbedding⟩⟩, ⟨SimpleGraph.Embedding.refl⟩⟩
  · exact ⟨m + m, G, ⟨m, ⟨hiso.symm.toEmbedding⟩⟩, ⟨SimpleGraph.Embedding.refl⟩⟩
  · exact ⟨m + m, G, ⟨m, ⟨hiso.symm.toEmbedding⟩⟩, ⟨SimpleGraph.Embedding.refl⟩⟩

private lemma exists_minimalFactorialFamily_le_or_hasBoundedTwinClasses {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary) :
    (∃ kind : MinimalFactorialKind, minimalFactorialFamily kind ≤ ℱ) ∨
      ℱ.HasBoundedTwinClasses := by
  by_cases hex : ∃ kind : MinimalFactorialKind, minimalFactorialFamily kind ≤ ℱ
  · exact Or.inl hex
  · right
    push Not at hex
    have hnot : ∀ kind : MinimalFactorialKind,
        ∃ n : ℕ, ¬ℱ.Mem (minimalFactorialGenerator kind n) := by
      intro kind
      have hsub := hex kind
      change ¬∀ n, (minimalFactorialFamily kind).slice n ⊆ ℱ.slice n at hsub
      push Not at hsub
      simp only [Set.not_subset] at hsub
      obtain ⟨n, G, hGmem, hGnot⟩ := hsub
      obtain ⟨emb⟩ := exists_embedding_minimalFactorialGenerator hGmem
      exact ⟨n, fun hmem ↦ hGnot ((ℱ.mem_fin_iff G).mp (hher.mem_of_embedding emb hmem))⟩
    choose nFn hnFn using hnot
    let m : ℕ :=
      max (max (max (nFn .matchingBipartite) (nFn .matchingSplit))
               (max (nFn .matchingCobipartite) (nFn .coMatchingBipartite)))
          (max (max (nFn .coMatchingSplit) (nFn .coMatchingCobipartite))
               (max (nFn .chainBipartite) (max (nFn .chainThreshold) (nFn .chainCobipartite))))
    have hnot_m : ∀ kind : MinimalFactorialKind, ¬ℱ.Mem (minimalFactorialGenerator kind m) := by
      intro kind hmem
      have hle : nFn kind ≤ m := by cases kind <;> dsimp only [m] <;> omega
      exact hnFn kind (hher.mem_of_embedding (minimalFactorialGeneratorEmbOfLe kind hle) hmem)
    obtain ⟨K, hK⟩ := exists_canonical_factorial_embedding_of_not_hasBoundedTwinClasses m
    refine ⟨K, fun n G hG ↦ ?_⟩
    by_contra hnotK
    have hGmem : ℱ.Mem G := (ℱ.mem_fin_iff G).mpr hG
    rcases hK G hnotK with
      h | h | h | h | h | h | h | h | h
    · obtain ⟨f⟩ := h; exact hnot_m .matchingBipartite (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .matchingSplit (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .matchingCobipartite (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .coMatchingBipartite (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .coMatchingSplit (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .coMatchingCobipartite (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .chainBipartite (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .chainThreshold (hher.mem_of_embedding f hGmem)
    · obtain ⟨f⟩ := h; exact hnot_m .chainCobipartite (hher.mem_of_embedding f hGmem)

private def disjointCliquesEmbOfLe {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    disjointCliquesGraph t₁ ↪g disjointCliquesGraph t₂ where
  toFun p := (Fin.castLE h p.1, Fin.castLE h p.2)
  inj' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ by
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.castLE_injective h h1) (Fin.castLE_injective h h2)
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change ((Fin.castLE h a₁, Fin.castLE h b₁) ≠ (Fin.castLE h a₂, Fin.castLE h b₂) ∧
      Fin.castLE h a₁ = Fin.castLE h a₂) ↔ ((a₁, b₁) ≠ (a₂, b₂) ∧ a₁ = a₂)
    simp only [Prod.ext_iff, ne_eq, Fin.castLE_inj]

private def bipartiteStarsEmbOfLe (a b e : Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    bipartiteStarsGraph a b e t₁ ↪g bipartiteStarsGraph a b e t₂ where
  toFun
    | Sum.inl i => Sum.inl (Fin.castLE h i)
    | Sum.inr p => Sum.inr (Fin.castLE h p.1, Fin.castLE h p.2)
  inj' := by
    rintro (i | ⟨p₁, p₂⟩) (j | ⟨q₁, q₂⟩) heq
    · exact congrArg Sum.inl (Fin.castLE_injective h (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · have hp := Sum.inr.inj heq
      exact congrArg Sum.inr (Prod.ext (Fin.castLE_injective h (congrArg Prod.fst hp))
        (Fin.castLE_injective h (congrArg Prod.snd hp)))
  map_rel_iff' := by
    rintro (i | ⟨p₁, p₂⟩) (j | ⟨q₁, q₂⟩)
    · change (Fin.castLE h i ≠ Fin.castLE h j ∧ a = true) ↔ (i ≠ j ∧ a = true)
      simp only [ne_eq, Fin.castLE_inj]
    · change (if e = true then Fin.castLE h i ≠ Fin.castLE h q₁
        else Fin.castLE h i = Fin.castLE h q₁) ↔ (if e = true then i ≠ q₁ else i = q₁)
      cases e <;> simp only [ne_eq, Fin.castLE_inj]
    · change (if e = true then Fin.castLE h j ≠ Fin.castLE h p₁
        else Fin.castLE h j = Fin.castLE h p₁) ↔ (if e = true then j ≠ p₁ else j = p₁)
      cases e <;> simp only [ne_eq, Fin.castLE_inj]
    · change ((Fin.castLE h p₁, Fin.castLE h p₂) ≠ (Fin.castLE h q₁, Fin.castLE h q₂) ∧
        b = true) ↔ ((p₁, p₂) ≠ (q₁, q₂) ∧ b = true)
      simp only [Prod.ext_iff, ne_eq, Fin.castLE_inj]

private def complEmb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    Gᶜ ↪g Hᶜ where
  toFun := f
  inj' := f.injective
  map_rel_iff' := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [SimpleGraph.compl_adj, huv, f.injective.ne huv, f.map_adj_iff]

private lemma exists_emb_disjointCliques_of_isEquivalenceGraph {n : ℕ}
    {G : SimpleGraph (Fin n)} (hE : IsEquivalenceGraph G) :
    Nonempty (G ↪g disjointCliquesGraph n) := by
  classical
  let cl (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w = v ∨ G.Adj v w
  have hcl_ne (v : Fin n) : (cl v).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl rfl⟩⟩
  let bmin (v : Fin n) : Fin n := (cl v).min' (hcl_ne v)
  have htr : ∀ {a b c : Fin n}, (a = b ∨ G.Adj a b) → (b = c ∨ G.Adj b c) → a = c ∨ G.Adj a c := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact if hac : a = c then Or.inl hac else Or.inr (hE h1 h2 hac)
  have hbmin_eq : ∀ u v : Fin n, bmin u = bmin v ↔ u = v ∨ G.Adj u v := fun u v ↦ by
    constructor
    · intro heq
      have h1 := (Finset.mem_filter.mp (Finset.min'_mem (cl u) (hcl_ne u))).2
      have h2_mem : bmin u ∈ cl v := heq ▸ Finset.min'_mem (cl v) (hcl_ne v)
      have h2 := (Finset.mem_filter.mp h2_mem).2
      exact htr (h1.imp Eq.symm id) (h2.imp id SimpleGraph.Adj.symm)
    · intro h
      have hset : cl u = cl v := Finset.ext fun w ↦ by
        simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hw ↦ htr (h.imp Eq.symm SimpleGraph.Adj.symm)
          (hw.imp Eq.symm id) |>.imp Eq.symm id,
          fun hw ↦ htr h (hw.imp Eq.symm id) |>.imp Eq.symm id⟩
      dsimp only [bmin]; congr 1
  refine ⟨{ toFun := fun v ↦ (bmin v, v), inj' := fun _ _ h ↦ congrArg Prod.snd h,
            map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change ((bmin u, u) ≠ (bmin v, v) ∧ bmin u = bmin v) ↔ G.Adj u v
  exact ⟨fun ⟨hne, hbm⟩ ↦ ((hbmin_eq u v).mp hbm).resolve_left (fun h ↦ hne (h ▸ rfl)),
    fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg Prod.snd h), (hbmin_eq u v).mpr (Or.inr hadj)⟩⟩

private lemma exists_emb_bipartiteStars_of_two_part {n : ℕ} {G : SimpleGraph (Fin n)}
    (a b : Bool) (isCenter : Fin n → Prop)
    (hC : ∀ u v : Fin n, u ≠ v → isCenter u → isCenter v → (G.Adj u v ↔ a = true))
    (hL : ∀ u v : Fin n, u ≠ v → ¬isCenter u → ¬isCenter v → (G.Adj u v ↔ b = true))
    (huniq : ∀ l : Fin n, ¬isCenter l → ∀ c₁ c₂ : Fin n,
      isCenter c₁ → isCenter c₂ → G.Adj l c₁ → G.Adj l c₂ → c₁ = c₂) :
    Nonempty (G ↪g bipartiteStarsGraph a b false (n + 1)) := by
  classical
  let centerOf (l : Fin n) : Fin (n + 1) :=
    if h : ∃ c : Fin n, isCenter c ∧ G.Adj l c then (Classical.choose h).castSucc else Fin.last n
  have hcenter_eq : ∀ l c : Fin n, ¬isCenter l → isCenter c →
      (c.castSucc = centerOf l ↔ G.Adj c l) := by
    intro l c hl hc
    dsimp only [centerOf]
    split_ifs with hex
    · constructor
      · intro heq
        have hce : c = Classical.choose hex := Fin.castSucc_injective n heq
        exact hce ▸ (Classical.choose_spec hex).2.symm
      · intro hadj
        exact congrArg Fin.castSucc (huniq l hl c (Classical.choose hex) hc
          (Classical.choose_spec hex).1 hadj.symm (Classical.choose_spec hex).2)
    · constructor
      · intro heq; exact (Fin.castSucc_ne_last c heq).elim
      · intro hadj; exact (hex ⟨c, hc, hadj.symm⟩).elim
  let f : Fin n → Fin (n + 1) ⊕ (Fin (n + 1) × Fin (n + 1)) := fun v ↦
    if isCenter v then Sum.inl v.castSucc else Sum.inr (centerOf v, v.castSucc)
  have hf_inj : Function.Injective f := by
    intro u v heq
    dsimp only [f] at heq
    split_ifs at heq with hu hv hv
    · exact Fin.castSucc_injective n (Sum.inl.inj heq)
    · exact Fin.castSucc_injective n (congrArg Prod.snd (Sum.inr.inj heq))
  refine ⟨{ toFun := f, inj' := hf_inj, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change (bipartiteStarsGraph a b false (n + 1)).Adj (f u) (f v) ↔ G.Adj u v
  dsimp only [f]
  split_ifs with hu hv hv
  · change (u.castSucc ≠ v.castSucc ∧ a = true) ↔ G.Adj u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [Fin.castSucc_injective n |>.ne huv, ne_eq, not_false_eq_true, true_and]
      exact (hC u v huv hu hv).symm
  · change (u.castSucc = centerOf v) ↔ G.Adj u v
    exact hcenter_eq v u hv hu
  · change (v.castSucc = centerOf u) ↔ G.Adj u v
    rw [G.adj_comm]; exact hcenter_eq u v hu hv
  · change ((centerOf u, u.castSucc) ≠ (centerOf v, v.castSucc) ∧ b = true) ↔ G.Adj u v
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (centerOf u, u.castSucc) ≠ (centerOf v, v.castSucc) :=
        fun h ↦ huv (Fin.castSucc_injective n (congrArg Prod.snd h))
      simp only [hne, ne_eq, not_false_eq_true, true_and]
      exact (hL u v huv hu hv).symm

private lemma exists_emb_bipartiteStars_of_isStarForest {n : ℕ} {G : SimpleGraph (Fin n)}
    (hSF : IsStarForest G) :
    Nonempty (G ↪g bipartiteStarsGraph false false false (n + 1)) := by
  obtain ⟨hacyc, hnoP3⟩ := hSF
  have hdeg1 : ∀ u v : Fin n, G.Adj u v →
      (∀ w, G.Adj u w → w = v) ∨ (∀ w, G.Adj v w → w = u) := by
    intro u v huv
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨a, hua, hav⟩, ⟨b, hvb, hbu⟩⟩ := hboth
    by_cases hab : a = b
    · subst hab
      let w : G.Walk u u := .cons huv (.cons hvb (.cons hua.symm .nil))
      have hcyc : w.IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def]
          simp [huv.ne.symm, hbu, hav.symm]
        · simp [hav.symm, hbu.symm]
      exact hacyc w hcyc
    · exact hnoP3 a u v b hav hbu.symm hab hua.symm huv hvb
  let isCenter (v : Fin n) : Prop :=
    (∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) ∨
      (∃ w : Fin n, G.Adj v w ∧ (∀ z, G.Adj w z → z = v) ∧ v < w)
  have hC_aux : ∀ u v : Fin n, G.Adj u v → (∀ w, G.Adj u w → w = v) →
      isCenter u → isCenter v → False := fun u v huv hu1 hu hv ↦ by
    rcases hu with ⟨a, b, hab, hua, hub⟩ | ⟨w, huw, hw1, hlt⟩
    · exact hab ((hu1 a hua).trans (hu1 b hub).symm)
    · have hwv := hu1 w huw; subst hwv
      rcases hv with ⟨a, b, hab, hva, hvb⟩ | ⟨z, hvz, _, hlt2⟩
      · exact hab ((hw1 a hva).trans (hw1 b hvb).symm)
      · have hzu := hw1 z hvz; subst hzu; exact lt_asymm hlt hlt2
  have hL_aux : ∀ u v : Fin n, G.Adj u v → (∀ w, G.Adj u w → w = v) →
      ¬isCenter u → ¬isCenter v → False := fun u v huv hu1 hu hv ↦ by
    by_cases hv2 : ∃ a b : Fin n, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
    · exact hv (Or.inl hv2)
    · have hv1' : ∀ z, G.Adj v z → z = u := fun z hvz ↦ by
        by_contra hzu; exact hv2 ⟨u, z, Ne.symm hzu, huv.symm, hvz⟩
      rcases lt_or_gt_of_ne huv.ne with hlt | hgt
      · exact hu (Or.inr ⟨v, huv, hv1', hlt⟩)
      · exact hv (Or.inr ⟨u, huv.symm, hu1, hgt⟩)
  refine exists_emb_bipartiteStars_of_two_part false false isCenter
    (fun u v _ hu hv ↦ by
      simp only [Bool.false_eq_true, iff_false]
      exact fun huv ↦ (hdeg1 u v huv).elim (fun h ↦ hC_aux u v huv h hu hv)
        (fun h ↦ hC_aux v u huv.symm h hv hu))
    (fun u v _ hu hv ↦ by
      simp only [Bool.false_eq_true, iff_false]
      exact fun huv ↦ (hdeg1 u v huv).elim (fun h ↦ hL_aux u v huv h hu hv)
        (fun h ↦ hL_aux v u huv.symm h hv hu))
    (fun l hl c₁ c₂ _ _ h1 h2 ↦ by by_contra hne; exact hl (Or.inl ⟨c₁, c₂, hne, h1, h2⟩))

private lemma exists_avoidsBellObstructions_of_not_le_thirteen {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary)
    (hK : ∀ i : Fin 5, ¬bellJumpBaseFamily i ≤ ℱ ∧ ¬complGraphFamily (bellJumpBaseFamily i) ≤ ℱ)
    (hCB : ¬minimalFactorialFamily .chainBipartite ≤ ℱ)
    (hCT : ¬minimalFactorialFamily .chainThreshold ≤ ℱ)
    (hCC : ¬minimalFactorialFamily .chainCobipartite ≤ ℱ) :
    ∃ c t : ℕ, ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
      AvoidsBellObstructions G c t := by
  classical
  have hex_nonmem : ∀ (𝒢 : GraphFamily), ¬𝒢 ≤ ℱ → ∃ n : ℕ, ∃ H : SimpleGraph (Fin n),
      H ∈ 𝒢.slice n ∧ H ∉ ℱ.slice n := fun 𝒢 hnot ↦ by
    change ¬∀ n, 𝒢.slice n ⊆ ℱ.slice n at hnot; push Not at hnot
    simpa only [Set.not_subset] using hnot
  have hnot_chain : ∀ kind : MinimalFactorialKind, ¬minimalFactorialFamily kind ≤ ℱ →
      ∃ m : ℕ, ¬ℱ.Mem (minimalFactorialGenerator kind m) := fun kind hnot ↦ by
    obtain ⟨n, G, hGmem, hGnot⟩ := hex_nonmem _ hnot
    obtain ⟨emb⟩ := exists_embedding_minimalFactorialGenerator hGmem
    exact ⟨n, fun hmem ↦ hGnot ((ℱ.mem_fin_iff G).mp (hher.mem_of_embedding emb hmem))⟩
  obtain ⟨mB, hmB⟩ := hnot_chain .chainBipartite hCB
  obtain ⟨mT, hmT⟩ := hnot_chain .chainThreshold hCT
  obtain ⟨mC, hmC⟩ := hnot_chain .chainCobipartite hCC
  let m := max mB (max mT mC); let c := chainRamseyBound m
  obtain ⟨n0, H0, hH0, hH0not⟩ := hex_nonmem _ (hK 0).1
  obtain ⟨n0c, H0c, hH0c, hH0cnot⟩ := hex_nonmem _ (hK 0).2
  obtain ⟨n1, H1, hH1, hH1not⟩ := hex_nonmem _ (hK 1).1
  obtain ⟨n1c, H1c, hH1c, hH1cnot⟩ := hex_nonmem _ (hK 1).2
  obtain ⟨n2, H2, hH2, hH2not⟩ := hex_nonmem _ (hK 2).1
  obtain ⟨n2c, H2c, hH2c, hH2cnot⟩ := hex_nonmem _ (hK 2).2
  obtain ⟨n3, H3, hH3, hH3not⟩ := hex_nonmem _ (hK 3).1
  obtain ⟨n3c, H3c, hH3c, hH3cnot⟩ := hex_nonmem _ (hK 3).2
  obtain ⟨n4, H4, hH4, hH4not⟩ := hex_nonmem _ (hK 4).1
  obtain ⟨n4c, H4c, hH4c, hH4cnot⟩ := hex_nonmem _ (hK 4).2
  let t : ℕ := max (max (max n0 n0c) (max (n1 + 1) (n1c + 1)))
    (max (max (n2 + 1) (n2c + 1)) (max (max (n3 + 1) (n3c + 1)) (max (n4 + 1) (n4c + 1))))
  have hK_side_emb : ∀ {k : ℕ} {H : SimpleGraph (Fin k)} (a b centerVal : Bool)
      (side : Fin k → Bool)
      (hC : ∀ u v, u ≠ v → side u = centerVal → side v = centerVal → (H.Adj u v ↔ a = true))
      (hL : ∀ u v, u ≠ v → side u = !centerVal → side v = !centerVal → (H.Adj u v ↔ b = true))
      (hdeg : ∀ l, side l = !centerVal →
        (Finset.univ.filter fun c : Fin k ↦ side c = centerVal ∧ H.Adj l c).card ≤ 1),
      Nonempty (H ↪g bipartiteStarsGraph a b false (k + 1)) := by
    intro k H a b centerVal side hC hL hdeg
    refine exists_emb_bipartiteStars_of_two_part a b (fun v ↦ side v = centerVal) hC
      (fun u v huv hu hv ↦ hL u v huv (by cases h : side u <;> cases centerVal <;> simp_all)
        (by cases h : side v <;> cases centerVal <;> simp_all))
      (fun l hl c₁ c₂ hc₁ hc₂ h1 h2 ↦
        Finset.card_le_one.mp (hdeg l (by cases h : side l <;> cases centerVal <;> simp_all))
          c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁, h1⟩)
          c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂, h2⟩))
  have hK2_emb : ∀ {k : ℕ} {H : SimpleGraph (Fin k)}, H ∈ (bellJumpBaseFamily 2).slice k →
      Nonempty (H ↪g bipartiteStarsGraph false true false (k + 1)) := fun ⟨s, hI, hQ, hd⟩ ↦
    hK_side_emb false true false s (fun u v huv hu hv ↦ by simp [hI u v huv hu hv])
      (fun u v huv hu hv ↦ by simp [hQ u v huv hu hv]) hd
  have hK3_emb : ∀ {k : ℕ} {H : SimpleGraph (Fin k)}, H ∈ (bellJumpBaseFamily 3).slice k →
      Nonempty (H ↪g bipartiteStarsGraph true false false (k + 1)) := fun ⟨s, hI, hQ, hd⟩ ↦
    hK_side_emb true false true s (fun u v huv hu hv ↦ by simp [hQ u v huv hu hv])
      (fun u v huv hu hv ↦ by simp [hI u v huv hu hv]) hd
  have hK4_emb : ∀ {k : ℕ} {H : SimpleGraph (Fin k)}, H ∈ (bellJumpBaseFamily 4).slice k →
      Nonempty (H ↪g bipartiteStarsGraph true true false (k + 1)) := fun ⟨s, h1, h2, hd⟩ ↦
    hK_side_emb true true false s (fun u v huv hu hv ↦ by simp [h1 u v huv hu hv])
      (fun u v huv hu hv ↦ by simp [h2 u v huv hu hv]) hd
  have hcompl_invol {k : ℕ} (H : SimpleGraph (Fin k)) : Hᶜᶜ = H := by ext u v; simp
  refine ⟨c, t, fun n G hG ↦ ?_⟩
  have hGmem : ℱ.Mem G := (ℱ.mem_fin_iff G).mpr hG
  have hcontra {k : ℕ} {a b e : Bool} {H : SimpleGraph (Fin k)} (hHnot : H ∉ ℱ.slice k)
      (hle : k + 1 ≤ t) (he : H ↪g bipartiteStarsGraph a b e (k + 1))
      (f : bipartiteStarsGraph a b e t ↪g G) : False :=
    hHnot ((ℱ.mem_fin_iff H).mp
      (hher.mem_of_embedding ((he.trans (bipartiteStarsEmbOfLe a b e hle)).trans f) hGmem))
  have hcontraC {k : ℕ} {a b : Bool} {H : SimpleGraph (Fin k)} (hHnot : H ∉ ℱ.slice k)
      (hle : k + 1 ≤ t) (f : bipartiteStarsGraph a b true t ↪g G)
      (he : Hᶜ ↪g bipartiteStarsGraph (!a) (!b) false (k + 1)) : False := by
    have he' : H ↪g bipartiteStarsGraph a b true (k + 1) := by
      have := complEmb he
      rwa [hcompl_invol, compl_bipartiteStarsGraph_eq, Bool.not_not, Bool.not_not] at this
    exact hcontra hHnot hle he' f
  refine ⟨?_, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, fun a b e ↦ ⟨fun f ↦ ?_⟩⟩
  · intro hch
    rcases exists_chainLike_embedding_of_hasChainOfLength m hch with h | h | h
    · obtain ⟨f⟩ := h
      exact hmB (hher.mem_of_embedding
        ((minimalFactorialGeneratorEmbOfLe .chainBipartite (by dsimp only [m]; omega)).trans f)
        hGmem)
    · obtain ⟨f⟩ := h
      exact hmT (hher.mem_of_embedding
        ((minimalFactorialGeneratorEmbOfLe .chainThreshold (by dsimp only [m]; omega)).trans f)
        hGmem)
    · obtain ⟨f⟩ := h
      exact hmC (hher.mem_of_embedding
        ((minimalFactorialGeneratorEmbOfLe .chainCobipartite (by dsimp only [m]; omega)).trans f)
        hGmem)
  · obtain ⟨e0⟩ := exists_emb_disjointCliques_of_isEquivalenceGraph hH0
    exact hH0not ((ℱ.mem_fin_iff H0).mp
      (hher.mem_of_embedding ((e0.trans (disjointCliquesEmbOfLe (by omega))).trans f) hGmem))
  · obtain ⟨e0⟩ := exists_emb_disjointCliques_of_isEquivalenceGraph hH0c
    have e0' : H0c ↪g (disjointCliquesGraph n0c)ᶜ := by
      have := complEmb e0; rwa [hcompl_invol] at this
    exact hH0cnot ((ℱ.mem_fin_iff H0c).mp
      (hher.mem_of_embedding
        ((e0'.trans (complEmb (disjointCliquesEmbOfLe (by omega)))).trans f) hGmem))
  · cases a <;> cases b <;> cases e
    · obtain ⟨e1⟩ := exists_emb_bipartiteStars_of_isStarForest hH1
      exact hcontra hH1not (by omega) e1 f
    · obtain ⟨e4⟩ := hK4_emb hH4c; exact hcontraC hH4cnot (by omega) f e4
    · obtain ⟨e2⟩ := hK2_emb hH2; exact hcontra hH2not (by omega) e2 f
    · obtain ⟨e3⟩ := hK3_emb hH3c; exact hcontraC hH3cnot (by omega) f e3
    · obtain ⟨e3⟩ := hK3_emb hH3; exact hcontra hH3not (by omega) e3 f
    · obtain ⟨e2⟩ := hK2_emb hH2c; exact hcontraC hH2cnot (by omega) f e2
    · obtain ⟨e4⟩ := hK4_emb hH4; exact hcontra hH4not (by omega) e4 f
    · obtain ⟨e1⟩ := exists_emb_bipartiteStars_of_isStarForest hH1c
      exact hcontraC hH1cnot (by omega) f e1

private def flipGraph {V : Type*} {K : ℕ} (G : SimpleGraph V) (col : V → Fin K)
    (M : Fin K → Fin K → Bool) (hMsym : ∀ i j, M i j = M j i) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ↔ M (col u) (col v) = false)
  symm := ⟨fun u v ⟨hne, hiff⟩ ↦ ⟨hne.symm, by rw [G.adj_comm, hMsym]; exact hiff⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma isHereditary_pathForestFamily : pathForestFamily.IsHereditary := by
  classical
  rintro m n H G ⟨f⟩ ⟨hacyc, hdeg⟩
  refine ⟨fun u c hc ↦ hacyc (c.map f.toHom) (hc.map f.injective), fun v ↦ ?_⟩
  refine (Finset.card_le_card_of_injOn f (fun w hw ↦ ?_)
    (fun _ _ _ _ heq ↦ f.injective heq)).trans (hdeg (f v))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.map_adj_iff.mpr (Finset.mem_filter.mp hw).2⟩

private lemma isHereditary_complementationFamily {ℱ : GraphFamily} (hher : ℱ.IsHereditary)
    (k : ℕ) : (complementationFamily ℱ k).IsHereditary := by
  classical
  rintro m n G₁ G₂ ⟨f⟩ ⟨r, H₂, hr, hH₂, hseq⟩
  have hsingle {A₂ B₂ : SimpleGraph (Fin n)} (hstep : IsSingleComplementation A₂ B₂) :
      IsSingleComplementation (A₂.comap f) (B₂.comap f) := by
    rcases hstep with ⟨S, hS⟩ | ⟨S, T, hdisj, hST⟩
    · refine Or.inl ⟨f ⁻¹' S, fun u v huv ↦ ?_⟩
      simpa using hS (f u) (f v) (f.injective.ne huv)
    · refine Or.inr ⟨f ⁻¹' S, f ⁻¹' T, hdisj.preimage f, fun u v huv ↦ ?_⟩
      simpa using hST (f u) (f v) (f.injective.ne huv)
  have hseq_comap : ∀ {r : ℕ} {A₂ B₂ : SimpleGraph (Fin n)},
      IsComplementationSeq A₂ B₂ r → IsComplementationSeq (A₂.comap f) (B₂.comap f) r := by
    intro r A₂ B₂ hs
    induction hs with
    | refl => exact .refl _
    | step _ hstep ih => exact .step ih (hsingle hstep)
  have hG₁eq : G₂.comap f = G₁ := by
    ext u v; exact f.map_adj_iff
  have hH₁ : H₂.comap f ∈ ℱ.slice m :=
    hher ⟨{ toFun := f, inj' := f.injective, map_rel_iff' := fun {_ _} ↦ Iff.rfl }⟩ hH₂
  have hseq' : IsComplementationSeq (H₂.comap f) (G₂.comap f) r := hseq_comap hseq
  rw [hG₁eq] at hseq'
  exact ⟨r, H₂.comap f, hr, hH₁, hseq'⟩

private lemma isComplementationSeq_of_flipGraph {n K : ℕ} (G : SimpleGraph (Fin n))
    (col : Fin n → Fin K) (M : Fin K → Fin K → Bool) (hMsym : ∀ i j, M i j = M j i) :
    ∃ r ≤ K + K * K, IsComplementationSeq (flipGraph G col M hMsym) G r := by
  classical
  let H := flipGraph G col M hMsym
  let applyMask (S : Finset (Fin K × Fin K)) : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ u ≠ v ∧
        if (col u, col v) ∈ S ∨ (col v, col u) ∈ S then ¬H.Adj u v else H.Adj u v
      symm := ⟨fun u v ⟨hne, h⟩ ↦ ⟨hne.symm, by
        by_cases h1 : (col u, col v) ∈ S ∨ (col v, col u) ∈ S
        · have h2 : (col v, col u) ∈ S ∨ (col u, col v) ∈ S := h1.symm
          simp only [h1, h2, ↓reduceIte] at h ⊢; exact fun hc ↦ h hc.symm
        · have h2 : ¬((col v, col u) ∈ S ∨ (col u, col v) ∈ S) := fun hc ↦ h1 hc.symm
          simp only [h1, h2, ↓reduceIte] at h ⊢; exact h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hind : ∀ S : Finset (Fin K × Fin K), (∀ p ∈ S, p.1 ≤ p.2) →
      IsComplementationSeq H (applyMask S) S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      have heq : applyMask ∅ = H := by
        ext u v; by_cases huv : u = v
        · subst huv; simp
        · simp [applyMask, huv]
      rw [Finset.card_empty, heq]
      exact .refl H
    | @insert p S hpNot ih =>
      intro hle
      have hS_le : ∀ q ∈ S, q.1 ≤ q.2 := fun q hq ↦ hle q (Finset.mem_insert_of_mem hq)
      have hp_le : p.1 ≤ p.2 := hle p (Finset.mem_insert_self p S)
      rw [Finset.card_insert_of_notMem hpNot]
      refine .step (ih hS_le) ?_
      have hdisj_prev : ∀ u v : Fin n,
          ((col u, col v) = p ∨ (col v, col u) = p) →
          ¬((col u, col v) ∈ S ∨ (col v, col u) ∈ S) := by
        have hsw : ∀ a b : Fin K, (a, b) = p → (b, a) ∈ S → False := fun a b h1 h2 ↦ by
          have hba := hS_le _ h2
          have h1a : a = p.1 := congrArg Prod.fst h1
          have h1b : b = p.2 := congrArg Prod.snd h1
          have hab_eq : p.1 = p.2 := le_antisymm hp_le (h1a ▸ h1b ▸ hba)
          have hba_eq : (b, a) = p := Prod.ext (h1b.trans hab_eq.symm) (h1a.trans hab_eq)
          exact hpNot (hba_eq ▸ h2)
        intro u v heq hmem
        rcases heq with h1 | h1 <;> rcases hmem with h2 | h2
        · exact hpNot (h1 ▸ h2)
        · exact hsw _ _ h1 h2
        · exact hsw _ _ h1 h2
        · exact hpNot (h1 ▸ h2)
      have hstep_toggle : ∀ (P : Fin n → Fin n → Prop) (u v : Fin n) [Decidable (P u v)], u ≠ v →
          (P u v ↔ (col u, col v) = p ∨ (col v, col u) = p) →
          ((applyMask (insert p S)).Adj u v ↔
            if P u v then ¬(applyMask S).Adj u v else (applyMask S).Adj u v) := by
        intro P u v _ huv hPiff
        change (u ≠ v ∧ if (col u, col v) ∈ insert p S ∨ (col v, col u) ∈ insert p S
            then ¬H.Adj u v else H.Adj u v) ↔
          if P u v then ¬(u ≠ v ∧ if (col u, col v) ∈ S ∨ (col v, col u) ∈ S
            then ¬H.Adj u v else H.Adj u v)
          else (u ≠ v ∧ if (col u, col v) ∈ S ∨ (col v, col u) ∈ S
            then ¬H.Adj u v else H.Adj u v)
        by_cases hP : P u v
        · have hpair := hPiff.mp hP
          have hin_ins : (col u, col v) ∈ insert p S ∨ (col v, col u) ∈ insert p S := by
            rcases hpair with h | h
            · exact Or.inl (h ▸ Finset.mem_insert_self p S)
            · exact Or.inr (h ▸ Finset.mem_insert_self p S)
          have hnotS := hdisj_prev u v hpair
          simp only [huv, ne_eq, not_false_eq_true, true_and, hP, hin_ins, hnotS, ↓reduceIte]
        · have hnotp : (col u, col v) ≠ p ∧ (col v, col u) ≠ p :=
            ⟨fun h ↦ hP (hPiff.mpr (Or.inl h)), fun h ↦ hP (hPiff.mpr (Or.inr h))⟩
          simp [huv, hP, hnotp.1, hnotp.2]
      by_cases hpeq : p.1 = p.2
      · refine Or.inl ⟨{u : Fin n | col u = p.1}, fun u v huv ↦ ?_⟩
        convert hstep_toggle (fun a b ↦ a ∈ {u : Fin n | col u = p.1} ∧
          b ∈ {u : Fin n | col u = p.1})
          u v huv ⟨fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext h1 (h2.trans hpeq)),
            fun h ↦ h.elim (fun h ↦ ⟨congrArg Prod.fst h, (congrArg Prod.snd h).trans hpeq.symm⟩)
              (fun h ↦ ⟨(congrArg Prod.snd h).trans hpeq.symm, congrArg Prod.fst h⟩)⟩ using 2
      · refine Or.inr ⟨{u : Fin n | col u = p.1}, {u : Fin n | col u = p.2},
          Set.disjoint_left.mpr (fun _ h1 h2 ↦ hpeq (h1.symm.trans h2)),
          fun u v huv ↦ ?_⟩
        convert hstep_toggle (fun a b ↦
          (a ∈ {u : Fin n | col u = p.1} ∧ b ∈ {u : Fin n | col u = p.2}) ∨
          (a ∈ {u : Fin n | col u = p.2} ∧ b ∈ {u : Fin n | col u = p.1})) u v huv
          ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl (Prod.ext h1 h2))
              (fun ⟨h1, h2⟩ ↦ Or.inr (Prod.ext h2 h1)),
            fun h ↦ h.elim (fun h ↦ Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
              (fun h ↦ Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)⟩ using 2
  let S : Finset (Fin K × Fin K) :=
    Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2 ∧ M p.1 p.2 = true
  have hS_le : ∀ p ∈ S, p.1 ≤ p.2 := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hScard : S.card ≤ K + K * K := by
    have h1 : S.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card := Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hGeq : applyMask S = G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · change (u ≠ v ∧ if (col u, col v) ∈ S ∨ (col v, col u) ∈ S then ¬H.Adj u v else H.Adj u v) ↔
        G.Adj u v
      have hmem : ((col u, col v) ∈ S ∨ (col v, col u) ∈ S) ↔ M (col u) (col v) = true := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hM⟩ | ⟨_, hM⟩)
          · exact hM
          · rwa [hMsym]
        · intro hM
          rcases le_total (col u) (col v) with hle | hle
          · exact Or.inl ⟨hle, hM⟩
          · exact Or.inr ⟨hle, by rwa [hMsym]⟩
      by_cases hM : M (col u) (col v) = true
      · have hm := hmem.mpr hM
        simp only [huv, ne_eq, not_false_eq_true, true_and, hm, ↓reduceIte, H, flipGraph, hM,
          Bool.true_eq_false, iff_false, not_not]
      · have hMf : M (col u) (col v) = false := by cases h : M (col u) (col v) <;> simp_all
        have hm : ¬((col u, col v) ∈ S ∨ (col v, col u) ∈ S) := fun h ↦ hM (hmem.mp h)
        simp only [huv, ne_eq, not_false_eq_true, true_and, hm, ↓reduceIte, H, flipGraph, hMf,
          iff_true]
  refine ⟨S.card, hScard, ?_⟩
  change IsComplementationSeq H G S.card
  rw [← hGeq]
  exact hind S hS_le

private lemma walk_split_at {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), k ≤ p.length →
      ∃ (q₁ : G.Walk a (p.getVert k)) (q₂ : G.Walk (p.getVert k) b),
        q₁.length = k ∧ q₂.length = p.length - k
  | _, _, .nil, 0, _ => ⟨.nil, .nil, rfl, rfl⟩
  | _, _, .cons h p', 0, _ => ⟨.nil, .cons h p', rfl, rfl⟩
  | _, _, .cons h p', k + 1, hk => by
    obtain ⟨q₁, q₂, h1, h2⟩ := walk_split_at p' k (by simp at hk; omega)
    exact ⟨.cons h q₁, q₂, by simp [h1], by simp [h2]⟩

private lemma walk_adj_getVert_succ {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (k : ℕ), k < p.length →
      G.Adj (p.getVert k) (p.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h p', 0, _ => by
    simpa [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero] using h
  | _, _, .cons _ p', k + 1, hk => walk_adj_getVert_succ p' k (by simp at hk; omega)

private lemma exists_induced_path_of_large_component {n Δ L : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ H.Adj u v).card ≤ Δ)
    (v₀ : Fin n) [DecidablePred fun w : Fin n ↦ H.Reachable v₀ w]
    (hlarge : (Δ +
      1) ^ L < (Finset.univ.filter fun w : Fin n ↦ H.Reachable v₀ w).card) :
    ∃ u : Fin L ↪ Fin n, ∀ i j : Fin L, H.Adj (u i) (u j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  classical
  let ball (r : ℕ) : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n ↦ ∃ p : H.Walk v₀ w, p.length ≤ r
  have hball_card : ∀ r : ℕ, (ball r).card ≤ (Δ + 1) ^ r := by
    intro r
    induction r with
    | zero =>
      have hsub : ball 0 ⊆ {v₀} := by
        intro w hw
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
        cases p with
        | nil => exact Finset.mem_singleton_self v₀
        | cons _ _ => simp at hp
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ r ih =>
      have hsub : ball (r + 1) ⊆
          ball r ∪ (ball r).biUnion (fun u ↦ Finset.univ.filter fun w : Fin n ↦ H.Adj u w) := by
        intro w hw
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hw).2
        by_cases hle : p.length ≤ r
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hle⟩)
        · have hplen : p.length = r + 1 := by omega
          obtain ⟨q₁, _, hq₁, _⟩ := walk_split_at p r (by omega)
          have hlast := walk_adj_getVert_succ p r (by omega)
          have hget : p.getVert (r + 1) = w := by rw [← hplen]; exact p.getVert_length
          rw [hget] at hlast
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.getVert r, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₁, hq₁.le⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
      have hbiU : ((ball r).biUnion fun u ↦ Finset.univ.filter fun w : Fin n ↦ H.Adj u w).card ≤
          (ball r).card * Δ := by
        calc ((ball r).biUnion fun u ↦ Finset.univ.filter fun w : Fin n ↦ H.Adj u w).card
            ≤ ∑ u ∈ ball r, (Finset.univ.filter fun w : Fin n ↦ H.Adj u w).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ ball r, Δ := Finset.sum_le_sum fun u _ ↦ hdeg u
          _ = (ball r).card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      calc (ball (r + 1)).card
          ≤ (ball r).card + (ball r).card * Δ :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hbiU _))
        _ = (ball r).card * (Δ + 1) := by ring
        _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ ih
        _ = (Δ + 1) ^ (r + 1) := (pow_succ _ _).symm
  have hex_far : ∃ w₀ : Fin n, H.Reachable v₀ w₀ ∧ w₀ ∉ ball L := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.filter fun w : Fin n ↦ H.Reachable v₀ w) ⊆ ball L :=
      fun w hw ↦ hall w (Finset.mem_filter.mp hw).2
    have := (Finset.card_le_card hsub).trans (hball_card L)
    omega
  obtain ⟨w₀, hreach, hnotball⟩ := hex_far
  have hex_len : ∃ d : ℕ, ∃ p : H.Walk v₀ w₀, p.length = d := by
    obtain ⟨p⟩ := hreach; exact ⟨p.length, p, rfl⟩
  let d := Nat.find hex_len
  obtain ⟨p, hplen⟩ := Nat.find_spec hex_len
  have hmin : ∀ q : H.Walk v₀ w₀, d ≤ q.length := fun q ↦ Nat.find_min' hex_len ⟨q, rfl⟩
  have hLd : L < d := by
    by_contra hle; push Not at hle
    exact hnotball (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hplen.trans_le hle⟩)
  have hno_eq_lt : ∀ i j : Fin L, i < j → p.getVert i.1 ≠ p.getVert j.1 := fun i j hlt heq ↦ by
    obtain ⟨q₁, _, hq₁, _⟩ := walk_split_at p i.1 (by have := i.2; omega)
    obtain ⟨_, q₂, _, hq₂⟩ := walk_split_at p j.1 (by have := j.2; omega)
    let q : H.Walk v₀ w₀ := q₁.append (heq ▸ q₂)
    have hqlen : q.length = i.1 + (d - j.1) := by
      have hlen2 : (heq ▸ q₂ : H.Walk (p.getVert i.1) w₀).length = q₂.length := by
        generalize p.getVert i.1 = x at heq q₁ ⊢; subst heq; rfl
      rw [SimpleGraph.Walk.length_append, hq₁, hlen2, hq₂, hplen]
    have := hmin q; have : i.1 < j.1 := hlt; have : j.1 < L := j.2; omega
  have hinj : Function.Injective (fun i : Fin L ↦ p.getVert i.1) := fun i j heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_eq_lt i j hlt heq
    · exact hno_eq_lt j i hgt heq.symm
  have hno_adj_far : ∀ i j : Fin L, i.1 + 1 < j.1 → ¬H.Adj (p.getVert i.1) (p.getVert j.1) :=
    fun i j hfar hadj ↦ by
    obtain ⟨q₁, _, hq₁, _⟩ := walk_split_at p i.1 (by have := i.2; omega)
    obtain ⟨_, q₂, _, hq₂⟩ := walk_split_at p j.1 (by have := j.2; omega)
    let q : H.Walk v₀ w₀ := q₁.append (.cons hadj q₂)
    have hqlen : q.length = i.1 + 1 + (d - j.1) := by
      simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, hq₁, hq₂, hplen]
      omega
    have := hmin q; have : j.1 < L := j.2; omega
  refine ⟨⟨fun i ↦ p.getVert i.1, hinj⟩, fun i j ↦ ?_⟩
  constructor
  · intro hadj
    by_contra hfar
    push Not at hfar
    have hne : i ≠ j := fun h ↦ hadj.ne (congrArg (fun k : Fin L ↦ p.getVert k.1) h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_adj_far i j (by have : i.1 < j.1 := hlt; omega) hadj
    · exact hno_adj_far j i (by have : j.1 < i.1 := hgt; omega) hadj.symm
  · rintro (h | h)
    · dsimp only [Function.Embedding.coeFn_mk]
      rw [← h]; exact walk_adj_getVert_succ p i.1 (by have := i.2; omega)
    · dsimp only [Function.Embedding.coeFn_mk]
      rw [← h, H.adj_comm]; exact walk_adj_getVert_succ p j.1 (by have := j.2; omega)

private lemma pathGraph_mem_pathForestFamily {L : ℕ} (P : SimpleGraph (Fin L))
    (hP : ∀ i j : Fin L, P.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    P ∈ pathForestFamily.slice L := by
  classical
  refine ⟨?_, fun i ↦ ?_⟩
  · -- Acyclic: the maximum vertex of any cycle has two distinct neighbors in the cycle, both `< m`,
    -- impossible since every neighbor of `m` with smaller value equals `m - 1`!
    intro v c hc
    let S : Finset (Fin L) := c.support.toFinset
    have hSne : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    let m : Fin L := S.max' hSne
    have hm_mem : m ∈ c.support := List.mem_toFinset.mp (Finset.max'_mem S hSne)
    -- Every vertex of a cycle has ≥ 2 distinct neighbors in `c.support`
    have hrot_aux : ∀ (c' : P.Walk m m), c'.IsCycle → (∀ x, x ∈ c'.support → x ∈ S) →
        ∃ u₁ u₂ : Fin L, u₁ ≠ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S ∧ P.Adj m u₁ ∧ P.Adj m u₂ := by
      intro c' hc' hsup_eq
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      cases c' with
      | nil => simp at hlen3
      | cons h1 rest =>
        rename_i u₁
        have hrest_pos : 2 ≤ rest.length := by simp at hlen3; omega
        let u₂ := rest.getVert (rest.length - 1)
        have hlast_adj : P.Adj u₂ m := by
          have ha := walk_adj_getVert_succ rest (rest.length - 1) (by omega)
          have hge : rest.length - 1 + 1 = rest.length := by omega
          rwa [hge, rest.getVert_length] at ha
        have hu₁S : u₁ ∈ S := hsup_eq u₁ (by simp)
        have hu₂S : u₂ ∈ S := hsup_eq u₂ (by
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
          exact Or.inr (SimpleGraph.Walk.getVert_mem_support rest (rest.length - 1)))
        have hgetElem : ∀ {a b : Fin L} (w : P.Walk a b) (k : ℕ) (hk : k < w.support.length),
            w.support[k]'hk = w.getVert k := by
          intro a b w
          induction w with
          | nil => intro k hk; cases k with | zero => rfl | succ _ => simp at hk
          | cons _ r ih => intro k hk; cases k with | zero => rfl | succ k' => exact ih k' _
        have hne : u₁ ≠ u₂ := by
          intro heq
          have hnd : rest.support.Nodup := by
            have := hc'.support_nodup
            simpa only [SimpleGraph.Walk.support_cons, List.tail_cons] using this
          have hlen_s : rest.support.length = rest.length + 1 := rest.length_support
          have hidx0 : rest.support[0]'(by omega) = u₁ :=
            (hgetElem rest 0 (by omega)).trans rest.getVert_zero
          have hidxk : rest.support[rest.length - 1]'(by omega) = u₂ :=
            hgetElem rest (rest.length - 1) (by omega)
          have h0_eq_k : (0 : ℕ) = rest.length - 1 := congrArg Fin.val <|
            (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨0, by omega⟩)
              (a₂ := ⟨rest.length - 1, by omega⟩) (by simpa [hidx0, hidxk] using heq)
          omega
        exact ⟨u₁, u₂, hne, hu₁S, hu₂S, h1, hlast_adj.symm⟩
    obtain ⟨u₁, u₂, hne, hu₁S, hu₂S, hm1, hm2⟩ := hrot_aux (c.rotate m hm_mem) (hc.rotate hm_mem)
      (fun x hx ↦ List.mem_toFinset.mpr
        ((SimpleGraph.Walk.mem_support_rotate_iff c m hm_mem).mp hx))
    have h1le : u₁ ≤ m := Finset.le_max' S u₁ hu₁S
    have h2le : u₂ ≤ m := Finset.le_max' S u₂ hu₂S
    have ha1 := (hP m u₁).mp hm1
    have ha2 := (hP m u₂).mp hm2
    exact hne (Fin.ext (by simp only [Fin.le_def] at h1le h2le; omega))
  · -- Degree ≤ 2: every neighbor `j` of `i` has `j.1 = i.1 - 1` or `j.1 = i.1 + 1`
    have hsub : (Finset.univ.filter fun j : Fin L ↦ P.Adj i j) ⊆
        (if h : 0 < i.1 then {⟨i.1 - 1, by omega⟩} else ∅) ∪
        (if h : i.1 + 1 < L then {⟨i.1 + 1, h⟩} else ∅) := by
      intro j hj
      have hadj := (hP i j).mp (Finset.mem_filter.mp hj).2
      rcases hadj with h1 | h2
      · have hlt : i.1 + 1 < L := h1 ▸ j.2
        refine Finset.mem_union_right _ ?_
        simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
        exact Fin.ext h1.symm
      · have hpos : 0 < i.1 := by omega
        refine Finset.mem_union_left _ ?_
        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
        exact Fin.ext (show j.1 = i.1 - 1 by omega)
    have hle1 : (if h : 0 < i.1 then ({⟨i.1 - 1, by omega⟩} : Finset (Fin L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hle2 : (if h : i.1 + 1 < L then ({⟨i.1 + 1, h⟩} : Finset (Fin L)) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma card_aut_pathGraph_le_two {L : ℕ} (hL : 2 ≤ L) (P : SimpleGraph (Fin L))
    (hP : ∀ i j : Fin L, P.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    ∀ ρ : Equiv.Perm (Fin L), (∀ i j, P.Adj (ρ i) (ρ j) ↔ P.Adj i j) →
      ρ = 1 ∨ ∀ i : Fin L, (ρ i).1 = L - 1 - i.1 := by
  have : NeZero L := ⟨by omega⟩
  intro ρ hρ
  have h0_end : (ρ 0).1 = 0 ∨ (ρ 0).1 = L - 1 := by
    by_contra hmid
    push Not at hmid
    let a : Fin L := ⟨(ρ 0).1 - 1, by omega⟩
    let b : Fin L := ⟨(ρ 0).1 + 1, by have := (ρ 0).2; omega⟩
    have ha : P.Adj (ρ 0) a := (hP _ _).mpr (Or.inr (by dsimp [a]; omega))
    have hb : P.Adj (ρ 0) b := (hP _ _).mpr (Or.inl rfl)
    have hab : a ≠ b := fun h ↦ by
      have := congrArg Fin.val h; dsimp [a, b] at this; omega
    have h1a := (hP 0 (ρ.symm a)).mp ((hρ 0 (ρ.symm a)).mp (by simpa using ha))
    have h1b := (hP 0 (ρ.symm b)).mp ((hρ 0 (ρ.symm b)).mp (by simpa using hb))
    have h0v : (0 : Fin L).1 = 0 := Fin.val_zero L
    rw [h0v] at h1a h1b
    exact hab (ρ.symm.injective (Fin.ext (by omega)))
  rcases h0_end with h0 | h0
  · left
    have hval : ∀ k : ℕ, (hk : k < L) → (ρ ⟨k, hk⟩).1 = k := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        cases k with
        | zero => intro _; exact h0
        | succ k =>
          intro hk
          have hstep := (hP _ _).mp ((hρ _ _).mpr ((hP ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)))
          rw [ih k (by omega) (by omega)] at hstep
          rcases hstep with h1 | h2
          · exact h1.symm
          · cases k with
            | zero => omega
            | succ k' =>
              have hprev := ih k' (by omega) (by omega)
              have := congrArg Fin.val (ρ.injective (Fin.ext (by omega) :
                ρ ⟨k' + 1 + 1, hk⟩ = ρ ⟨k', by omega⟩))
              dsimp only at this; omega
    ext i; exact hval i.1 i.2
  · right
    have hval : ∀ k : ℕ, (hk : k < L) → (ρ ⟨k, hk⟩).1 = L - 1 - k := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        cases k with
        | zero => intro _; simpa using h0
        | succ k =>
          intro hk
          have hstep := (hP _ _).mp ((hρ _ _).mpr ((hP ⟨k, by omega⟩ ⟨k + 1, hk⟩).mpr (Or.inl rfl)))
          rw [ih k (by omega) (by omega)] at hstep
          rcases hstep with h1 | h2
          · cases k with
            | zero => have := (ρ ⟨1, hk⟩).2; omega
            | succ k' =>
              have hprev := ih k' (by omega) (by omega)
              have := congrArg Fin.val (ρ.injective (Fin.ext (by omega) :
                ρ ⟨k' + 1 + 1, hk⟩ = ρ ⟨k', by omega⟩))
              dsimp only at this; omega
          · omega
    intro i; exact hval i.1 i.2

private lemma belowBell_dichotomy_of_avoidsBellObstructions {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary) {c t : ℕ}
    (havoid : ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
      AvoidsBellObstructions G c t) :
    (∃ k : ℕ, 1 ≤ k ∧ ℱ.IsBelowBellNumbers ∧
      ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
        ∃ (D : Fin k → Fin k → Bool) (hDsym : ∀ i j, D i j = D j i) (F : SimpleGraph (Fin k)),
          (periodicPatchworkFamily D hDsym F).Mem G) ∨
    (∃ K : ℕ,
      let ℱ' : GraphFamily :=
        { slice := fun n ↦ ℱ.slice n ∩ (complementationFamily pathForestFamily (K + K * K)).slice n
          iso_closed := fun _ _ _ he ↦
            and_congr (ℱ.iso_closed he) ((complementationFamily pathForestFamily _).iso_closed he) }
      ℱ'.IsHereditary ∧ ℱ' ≤ ℱ ∧ ℱ' ≤ complementationFamily pathForestFamily (K + K * K) ∧
      ¬ℱ'.IsBelowBellNumbers) := by
  classical
  obtain ⟨K, Δ, hK1, hdecomp⟩ :=
    exists_bounded_degree_complementation_of_avoiding_bell_obstructions c t
  by_cases hcomp : ∃ s : ℕ, 1 ≤ s ∧ ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
      ∃ (col : Fin n → Fin K) (M : Fin K → Fin K → Bool) (hMsym : ∀ i j, M i j = M j i),
        ∀ v : Fin n, (Finset.univ.filter fun w : Fin n ↦
          (flipGraph G col M hMsym).Reachable v w).card ≤ s
  · left
    obtain ⟨s, hs1, hbound⟩ := hcomp
    let TypeIdx := (Fin s → Fin K) × SimpleGraph (Fin s)
    let k := Fintype.card (TypeIdx × Fin s)
    have hk1 : 1 ≤ k := by
      have : Nonempty (TypeIdx × Fin s) :=
        ⟨((fun _ ↦ ⟨0, by omega⟩, ⊥), ⟨0, by omega⟩)⟩
      exact Fintype.card_pos
    have hbelow : ℱ.IsBelowBellNumbers := by
      refine isBelowBellNumbers_of_bounded_component_flips hK1 hs1 fun n G hG ↦ ?_
      obtain ⟨col, M, hMsym, hcb⟩ := hbound G hG
      let H := flipGraph G col M hMsym
      let E : SimpleGraph (Fin n) :=
        { Adj := fun u v ↦ u ≠ v ∧ H.Reachable u v
          symm := ⟨fun _ _ ⟨hne, hr⟩ ↦ ⟨hne.symm, hr.symm⟩⟩
          loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
      refine ⟨col, M, E, fun u v w ⟨_, h1⟩ ⟨_, h2⟩ huw ↦ ⟨huw, h1.trans h2⟩, fun v ↦ ?_,
        fun u v huv hnE ↦ ?_⟩
      · have hsub : insert v (Finset.univ.filter fun w : Fin n ↦ E.Adj v w) ⊆
            Finset.univ.filter fun w : Fin n ↦ H.Reachable v w := by
          intro w hw
          rcases Finset.mem_insert.mp hw with hwv | hw'
          · rw [hwv]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw').2.2⟩
        have hnotmem : v ∉ Finset.univ.filter fun w : Fin n ↦ E.Adj v w :=
          fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem] at hle
        have hcbv := hcb v
        have hcard_H : (Finset.univ.filter fun w : Fin n ↦ H.Reachable v w).card =
            (Finset.univ.filter fun w : Fin n ↦ (flipGraph G col M hMsym).Reachable v w).card :=
          congrArg Finset.card (Finset.ext fun _ ↦ by simp [H])
        have hlt : (Finset.univ.filter fun w : Fin n ↦ E.Adj v w).card < s := by omega
        have hv : {w : Fin n | E.Adj v w} =
            ((Finset.univ.filter fun w : Fin n ↦ E.Adj v w : Finset (Fin n)) : Set (Fin n)) := by
          ext w; simp
        rwa [hv, Set.ncard_coe_finset]
      · have hnH : ¬H.Adj u v := fun h ↦ hnE ⟨huv, h.reachable⟩
        have hiff : ¬(G.Adj u v ↔ M (col u) (col v) = false) := fun h ↦ hnH ⟨huv, h⟩
        cases hM : M (col u) (col v) <;> simp_all
    refine ⟨k, hk1, hbelow, fun n G hG ↦ ?_⟩
    obtain ⟨col, M, hMsym, hcb⟩ := hbound G hG
    let H := flipGraph G col M hMsym
    let e : TypeIdx × Fin s ≃ Fin k := Fintype.equivFin (TypeIdx × Fin s)
    let D : Fin k → Fin k → Bool := fun i j ↦
      M ((e.symm i).1.1 (e.symm i).2) ((e.symm j).1.1 (e.symm j).2)
    have hDsym : ∀ i j, D i j = D j i := fun i j ↦ hMsym _ _
    let F : SimpleGraph (Fin k) :=
      { Adj := fun i j ↦ (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).1.2.Adj (e.symm i).2 (e.symm j).2
        symm := ⟨fun i j ⟨h1, h2⟩ ↦ ⟨h1.symm, by rw [← h1]; exact h2.symm⟩⟩
        loopless := ⟨fun i ⟨_, h⟩ ↦ (e.symm i).1.2.loopless.irrefl _ h⟩ }
    refine ⟨D, hDsym, F, n, G, ?_, ⟨SimpleGraph.Iso.refl⟩⟩
    -- Build embedding `G ↪g periodicPatchworkGraph D hDsym F`
    let comp (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ H.Reachable v w
    have hcomp_ne : ∀ v : Fin n, (comp v).Nonempty :=
      fun v ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩⟩
    have hcomp_eq : ∀ u v : Fin n, H.Reachable u v → comp u = comp v := fun u v hr ↦ by
      ext w; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ hr.symm.trans h, fun h ↦ hr.trans h⟩
    let cmin (v : Fin n) : Fin n := (comp v).min' (hcomp_ne v)
    have hcmin_eq : ∀ u v : Fin n, cmin u = cmin v ↔ H.Reachable u v := fun u v ↦ by
      constructor
      · intro heq
        have h1 : H.Reachable u (cmin u) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
        have h2 : H.Reachable v (cmin v) := (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
        exact h1.trans (heq ▸ h2.symm)
      · intro hr; dsimp only [cmin]; congr 1; exact hcomp_eq u v hr
    let posIn (C : Finset (Fin n)) (hC : C.card ≤ s) (v : Fin n) : Fin s :=
      if hv : v ∈ C then
        Fin.castLE hC ((C.orderIsoOfFin rfl).symm ⟨v, hv⟩)
      else ⟨0, by omega⟩
    have hposIn_inj : ∀ (C : Finset (Fin n)) (hC : C.card ≤ s) (u v : Fin n),
        u ∈ C → v ∈ C → posIn C hC u = posIn C hC v → u = v := by
      intro C hC u v hu hv heq
      dsimp only [posIn] at heq
      simp only [hu, hv, ↓reduceDIte] at heq
      have h1 := (C.orderIsoOfFin rfl).symm.injective (Fin.castLE_injective hC heq)
      exact congrArg Subtype.val h1
    let typeOf (C : Finset (Fin n)) (hC : C.card ≤ s) : TypeIdx :=
      (fun p : Fin s ↦ if hp : p.1 < C.card then col ((C.orderEmbOfFin rfl) ⟨p.1, hp⟩)
        else ⟨0, by omega⟩,
       { Adj := fun p q ↦ ∃ (hp : p.1 < C.card) (hq : q.1 < C.card),
           H.Adj ((C.orderEmbOfFin rfl) ⟨p.1, hp⟩) ((C.orderEmbOfFin rfl) ⟨q.1, hq⟩)
         symm := ⟨fun _ _ ⟨hp, hq, h⟩ ↦ ⟨hq, hp, h.symm⟩⟩
         loopless := ⟨fun _ ⟨_, _, h⟩ ↦ H.loopless.irrefl _ h⟩ })
    have hcol_type : ∀ (C : Finset (Fin n)) (hC : C.card ≤ s) (v : Fin n) (hv : v ∈ C),
        (typeOf C hC).1 (posIn C hC v) = col v := by
      intro C hC v hv
      let idx := (C.orderIsoOfFin rfl).symm ⟨v, hv⟩
      have hpos : posIn C hC v = Fin.castLE hC idx := by
        dsimp only [posIn]; simp only [hv, ↓reduceDIte]; rfl
      rw [hpos]
      dsimp only [typeOf]
      have hlt : (Fin.castLE hC idx).1 < C.card := idx.2
      simp only [hlt, ↓reduceDIte]
      have heq : (C.orderEmbOfFin rfl) ⟨(Fin.castLE hC idx).1, hlt⟩ = v := by
        have := (C.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩
        exact congrArg Subtype.val this
      rw [heq]
    have hadj_type : ∀ (C : Finset (Fin n)) (hC : C.card ≤ s) (u v : Fin n),
        u ∈ C → v ∈ C → ((typeOf C hC).2.Adj (posIn C hC u) (posIn C hC v) ↔ H.Adj u v) := by
      intro C hC u v hu hv
      let iu := (C.orderIsoOfFin rfl).symm ⟨u, hu⟩
      let iv := (C.orderIsoOfFin rfl).symm ⟨v, hv⟩
      have hpu : posIn C hC u = Fin.castLE hC iu := by
        dsimp only [posIn]; simp only [hu, ↓reduceDIte]; rfl
      have hpv : posIn C hC v = Fin.castLE hC iv := by
        dsimp only [posIn]; simp only [hv, ↓reduceDIte]; rfl
      rw [hpu, hpv]
      have hequ : (C.orderEmbOfFin rfl) ⟨(Fin.castLE hC iu).1, iu.2⟩ = u :=
        congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨u, hu⟩)
      have heqv : (C.orderEmbOfFin rfl) ⟨(Fin.castLE hC iv).1, iv.2⟩ = v :=
        congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩)
      constructor
      · rintro ⟨_, _, h⟩; rwa [hequ, heqv] at h
      · intro h; exact ⟨iu.2, iv.2, by rwa [hequ, heqv]⟩
    have hpos_congr : ∀ {C₁ C₂ : Finset (Fin n)} (h₁ : C₁.card ≤ s) (h₂ : C₂.card ≤ s),
        C₁ = C₂ → ∀ w : Fin n, posIn C₁ h₁ w = posIn C₂ h₂ w := by
      rintro C _ h₁ h₂ rfl w; rfl
    have htype_congr : ∀ {C₁ C₂ : Finset (Fin n)} (h₁ : C₁.card ≤ s) (h₂ : C₂.card ≤ s),
        C₁ = C₂ → typeOf C₁ h₁ = typeOf C₂ h₂ := by
      rintro C _ h₁ h₂ rfl; rfl
    let embFun (v : Fin n) : ℕ × Fin k :=
      ((cmin v).1, e (typeOf (comp v) (hcb v), posIn (comp v) (hcb v) v))
    have hemb_inj : Function.Injective embFun := by
      intro u v heq
      have h1 : (cmin u).1 = (cmin v).1 := congrArg Prod.fst heq
      have hr : H.Reachable u v := (hcmin_eq u v).mp (Fin.ext h1)
      have hceq : comp u = comp v := hcomp_eq u v hr
      have h2 := congrArg Prod.snd (e.injective (congrArg Prod.snd heq))
      have hv_in : v ∈ comp u := hceq ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        SimpleGraph.Reachable.refl v⟩)
      have hu_in : u ∈ comp u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        SimpleGraph.Reachable.refl u⟩
      have hpos_eq : posIn (comp u) (hcb u) u = posIn (comp u) (hcb u) v :=
        h2.trans (hpos_congr (hcb v) (hcb u) hceq.symm v)
      exact hposIn_inj (comp u) (hcb u) u v hu_in hv_in hpos_eq
    refine ⟨{ toFun := embFun, inj' := hemb_inj, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    by_cases huv : u = v
    · subst huv; simp
    · change (embFun u ≠ embFun v ∧
          ((@decide ((embFun u).1 = (embFun v).1 ∧ F.Adj (embFun u).2 (embFun v).2)
            (Classical.propDecidable _)) != D (embFun u).2 (embFun v).2) = true) ↔ G.Adj u v
      have hne_emb : embFun u ≠ embFun v := hemb_inj.ne huv
      have hDu : (e.symm (embFun u).2).1.1 (e.symm (embFun u).2).2 = col u := by
        dsimp only [embFun]; rw [e.symm_apply_apply]
        exact hcol_type (comp u) (hcb u) u
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩)
      have hDv : (e.symm (embFun v).2).1.1 (e.symm (embFun v).2).2 = col v := by
        dsimp only [embFun]; rw [e.symm_apply_apply]
        exact hcol_type (comp v) (hcb v) v
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v⟩)
      have hD_eq : D (embFun u).2 (embFun v).2 = M (col u) (col v) := by
        dsimp only [D]; rw [hDu, hDv]
      have hF_iff : ((embFun u).1 = (embFun v).1 ∧ F.Adj (embFun u).2 (embFun v).2) ↔
        H.Adj u v := by
        have hself (w : Fin n) : w ∈ comp w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl w⟩
        constructor
        · rintro ⟨h1, _, hF⟩
          have hceq : comp u = comp v := hcomp_eq u v ((hcmin_eq u v).mp (Fin.ext h1))
          dsimp only [embFun] at hF; rw [e.symm_apply_apply, e.symm_apply_apply] at hF
          have hpv : posIn (comp v) (hcb v) v = posIn (comp u) (hcb u) v :=
            hpos_congr (hcb v) (hcb u) hceq.symm v
          exact (hadj_type (comp u) (hcb u) u v (hself u) (hceq ▸ hself v)).mp (hpv ▸ hF)
        · intro hadj
          have hceq : comp u = comp v := hcomp_eq u v hadj.reachable
          refine ⟨congrArg Fin.val ((hcmin_eq u v).mpr hadj.reachable), ?_, ?_⟩
          · dsimp only [embFun]; rw [e.symm_apply_apply, e.symm_apply_apply]
            exact htype_congr (hcb u) (hcb v) hceq
          · dsimp only [embFun]; rw [e.symm_apply_apply, e.symm_apply_apply]
            have hpv : posIn (comp v) (hcb v) v = posIn (comp u) (hcb u) v :=
              hpos_congr (hcb v) (hcb u) hceq.symm v
            exact hpv.symm ▸ (hadj_type (comp u) (hcb u) u v (hself u) (hceq ▸ hself v)).mpr hadj
      have hxor : ∀ (P : Prop) (b : Bool) (A : Prop),
          (P ↔ (A ↔ b = false)) →
          ((@decide P (Classical.propDecidable _) != b) = true ↔ A) := fun P b A hP ↦ by
        by_cases hp : P
        · rw [decide_eq_true hp]
          have hA := hP.mp hp
          cases b
          · exact ⟨fun _ ↦ hA.mpr rfl, fun _ ↦ rfl⟩
          · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion (hA.mp h)⟩
        · rw [decide_eq_false hp]
          have hA : ¬(A ↔ b = false) := fun h ↦ hp (hP.mpr h)
          cases b
          · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ absurd ⟨fun _ ↦ rfl, fun _ ↦ h⟩ hA⟩
          · exact ⟨fun _ ↦ by_contra fun hn ↦ hA ⟨fun h ↦ absurd h hn, fun h ↦ Bool.noConfusion h⟩,
              fun _ ↦ rfl⟩
      have hH_iff : ((embFun u).1 = (embFun v).1 ∧ F.Adj (embFun u).2 (embFun v).2) ↔
          (G.Adj u v ↔ M (col u) (col v) = false) :=
        hF_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨huv, h⟩⟩
      simp only [hne_emb, ne_eq, not_false_eq_true, true_and, hD_eq]
      exact hxor _ _ _ hH_iff
  · right
    push Not at hcomp
    let ℱ' : GraphFamily :=
      { slice := fun n ↦ ℱ.slice n ∩ (complementationFamily pathForestFamily (K + K * K)).slice n
        iso_closed := fun _ _ _ he ↦
          and_congr (ℱ.iso_closed he) ((complementationFamily pathForestFamily _).iso_closed he) }
    have hher' : ℱ'.IsHereditary := fun m n H G hemb ⟨h1, h2⟩ ↦
      ⟨hher hemb h1, isHereditary_complementationFamily isHereditary_pathForestFamily _ hemb h2⟩
    refine ⟨K, hher', fun _ _ h ↦ h.1, fun _ _ h ↦ h.2, ?_⟩
    rintro ⟨N, hN⟩
    obtain ⟨N₀, hN₀⟩ := exists_bell_mul_pow_lt_factorial K
    let L := max (max N N₀) 2
    have hLN : N ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hLN₀ : N₀ ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
    have hL2 : 2 ≤ L := le_max_right _ _
    have hspeed_lt : ℱ'.speed L < Nat.bell L := hN L hLN
    have hfact_gt : Nat.bell L * (2 * K ^ L) < L ! := hN₀ L hLN₀
    -- Unbounded components give `G ∈ ℱ.slice n` whose flipped graph has a component `> (Δ + 1)^L`
    have hs1 : 1 ≤ (Δ + 1) ^ L := Nat.one_le_pow L (Δ + 1) (by omega)
    obtain ⟨n, G, hG, hbig⟩ := hcomp ((Δ + 1) ^ L) hs1
    obtain ⟨col, M, hMsym, hdeg⟩ := hdecomp G (havoid G hG)
    obtain ⟨v₀, hv₀⟩ := hbig col M hMsym
    let H := flipGraph G col M hMsym
    have hHdeg : ∀ u : Fin n, (Finset.univ.filter fun v : Fin n ↦ H.Adj u v).card ≤ Δ :=
      fun u ↦ (congrArg Finset.card (Finset.ext fun _ ↦ by simp [H, flipGraph])).trans_le (hdeg u)
    obtain ⟨u, hu⟩ := exists_induced_path_of_large_component H hHdeg v₀ hv₀
    let G_L : SimpleGraph (Fin L) := G.comap u
    let col_L : Fin L → Fin K := col ∘ u
    let H_L : SimpleGraph (Fin L) := flipGraph G_L col_L M hMsym
    have hH_L_path : ∀ i j : Fin L, H_L.Adj i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      intro i j
      have h1 : H_L.Adj i j ↔ H.Adj (u i) (u j) := by
        simp [H_L, H, flipGraph, G_L, col_L, u.injective.eq_iff]
      exact h1.trans (hu i j)
    have hG_L_mem : G_L ∈ ℱ'.slice L := by
      refine ⟨hher ⟨{ toFun := u, inj' := u.injective, map_rel_iff' := fun {_ _} ↦ Iff.rfl }⟩ hG,
        ?_⟩
      obtain ⟨r, hr, hseq⟩ := isComplementationSeq_of_flipGraph G_L col_L M hMsym
      exact ⟨r, H_L, hr, pathGraph_mem_pathForestFamily H_L hH_L_path, hseq⟩
    -- Orbit-stabilizer lower bound: `L ! ≤ ℱ'.speed L * (2 * K ^ L)`
    let S : Finset (SimpleGraph (Fin L)) :=
      Finset.univ.filter fun G' : SimpleGraph (Fin L) ↦ G' ∈ ℱ'.slice L
    let act (σ : Equiv.Perm (Fin L)) : SimpleGraph (Fin L) := G_L.comap σ
    have hact_mem : ∀ σ : Equiv.Perm (Fin L), act σ ∈ S := fun σ ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let iso : G_L ≃g act σ :=
        { toEquiv := σ.symm
          map_rel_iff' := fun {_ _} ↦ by simp [act] }
      exact (ℱ'.iso_closed ⟨iso⟩).mp hG_L_mem
    have hfib_le : ∀ G' ∈ S,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin L) ↦ act σ = G').card ≤ 2 * K ^ L := by
      intro G' _
      by_cases hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin L) ↦ act σ = G').Nonempty
      · obtain ⟨σ₀, hσ₀⟩ := hemp
        have hσ₀_eq : act σ₀ = G' := (Finset.mem_filter.mp hσ₀).2
        let F := Finset.univ.filter fun σ : Equiv.Perm (Fin L) ↦ act σ = G'
        let key (σ : Equiv.Perm (Fin L)) : Fin L → Fin K := col_L ∘ σ
        have hsum_k := Finset.card_eq_sum_card_fiberwise (s := F)
          (t := (Finset.univ : Finset (Fin L → Fin K))) (f := key) (fun _ _ ↦ Finset.mem_univ _)
        have hcol_fib : ∀ f : Fin L → Fin K, (F.filter fun σ ↦ key σ = f).card ≤ 2 := by
          intro f
          by_cases hne : (F.filter fun σ ↦ key σ = f).Nonempty
          · obtain ⟨τ₀, hτ₀⟩ := hne
            have hτ₀_G : act τ₀ = G' := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₀).1).2
            have hτ₀_f : col_L ∘ τ₀ = f := (Finset.mem_filter.mp hτ₀).2
            let revPerm : Equiv.Perm (Fin L) :=
              { toFun := fun i ↦ ⟨L - 1 - i.1, by have := i.2; omega⟩
                invFun := fun i ↦ ⟨L - 1 - i.1, by have := i.2; omega⟩
                left_inv := fun i ↦ Fin.ext (by dsimp only; have := i.2; omega)
                right_inv := fun i ↦ Fin.ext (by dsimp only; have := i.2; omega) }
            have hsub2 : (F.filter fun σ ↦ key σ = f) ⊆ {τ₀, revPerm * τ₀} := by
              intro σ hσ
              have hσ_G : act σ = G' := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
              have hσ_f : col_L ∘ σ = f := (Finset.mem_filter.mp hσ).2
              let ρ : Equiv.Perm (Fin L) := σ * τ₀⁻¹
              have hρ_G : ∀ i j : Fin L, G_L.Adj (ρ i) (ρ j) ↔ G_L.Adj i j := by
                intro i j
                have h1 : (act σ).Adj (τ₀⁻¹ i) (τ₀⁻¹ j) ↔ (act τ₀).Adj (τ₀⁻¹ i) (τ₀⁻¹ j) := by
                  rw [hσ_G, hτ₀_G]
                simpa [act, ρ] using h1
              have hρ_col : ∀ i : Fin L, col_L (ρ i) = col_L i := by
                intro i
                have := congrFun (hσ_f.trans hτ₀_f.symm) (τ₀⁻¹ i)
                simpa [ρ] using this
              have hρ_H : ∀ i j : Fin L, H_L.Adj (ρ i) (ρ j) ↔ H_L.Adj i j := by
                intro i j
                simp only [H_L, flipGraph, ne_eq, ρ.injective.eq_iff, hρ_G, hρ_col]
              rcases card_aut_pathGraph_le_two hL2 H_L hH_L_path ρ hρ_H with h1 | hrev
              · have hστ : σ = τ₀ := by
                  have := congrArg (· * τ₀) h1; simpa [ρ] using this
                simp [hστ]
              · have hρ_rev : ρ = revPerm := by ext i; exact hrev i
                have hστ : σ = revPerm * τ₀ := by
                  have := congrArg (· * τ₀) hρ_rev; simpa [ρ] using this
                simp [hστ]
            exact (Finset.card_le_card hsub2).trans (by
              exact (Finset.card_insert_le _ _).trans (by simp))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        calc F.card = ∑ f ∈ (Finset.univ : Finset (Fin L → Fin K)),
              (F.filter fun σ ↦ key σ = f).card := hsum_k
          _ ≤ ∑ _f ∈ (Finset.univ : Finset (Fin L → Fin K)), 2 :=
              Finset.sum_le_sum fun f _ ↦ hcol_fib f
          _ = 2 * K ^ L := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
                Fintype.card_fin, Fintype.card_fin, mul_comm]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    have htotal := Finset.card_eq_sum_card_fiberwise (s :=
      (Finset.univ : Finset (Equiv.Perm (Fin L))))
      (t := S) (f := act) (fun σ _ ↦ hact_mem σ)
    have hLfact_le : L ! ≤ ℱ'.speed L * (2 * K ^ L) := by
      calc L ! = (Finset.univ : Finset (Equiv.Perm (Fin L))).card := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        _ = ∑ G' ∈ S, (Finset.univ.filter fun σ : Equiv.Perm (Fin L) ↦ act σ = G').card := htotal
        _ ≤ ∑ _G' ∈ S, (2 * K ^ L) := Finset.sum_le_sum fun G' hG' ↦ hfib_le G' hG'
        _ = ℱ'.speed L * (2 * K ^ L) := by
            rw [Finset.sum_const, smul_eq_mul, ← GraphFamily.speed_eq_card]
    have hpos : 0 < 2 * K ^ L := by positivity
    have hlt2 : ℱ'.speed L * (2 * K ^ L) < Nat.bell L * (2 * K ^ L) :=
      Nat.mul_lt_mul_of_pos_right hspeed_lt hpos
    omega

/-! ### 1. Hereditary Speed Classification Theorems -/

/-- **Scheinerman's subfactorial twin-class theorem**
(E. R. Scheinerman, "Local Representations Using Very Short Labels", *Discrete Math.* **203**:1–3
(1999), 237–244, Theorem 2; V. E. Alekseev, *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12):
every hereditary graph family of at most exponential speed has a uniformly bounded number of
twin-equivalence classes across all its members. -/
theorem scheinerman_hasBoundedTwinClasses_of_hasAtMostExponentialSpeed
    {ℱ : GraphFamily} (hher : ℱ.IsHereditary) (hexp : ℱ.HasAtMostExponentialSpeed) :
    ℱ.HasBoundedTwinClasses := by
  rcases exists_minimalFactorialFamily_le_or_hasBoundedTwinClasses hher with ⟨kind, hle⟩ | htw
  · exfalso
    obtain ⟨C, hC⟩ := hexp
    exact not_hasAtMostExponentialSpeed_minimalFactorialFamily kind
      ⟨C, fun n ↦ (GraphFamily.speed_mono hle n).trans (hC n)⟩
  · exact htw

/-- **Alekseev's minimal factorial theorem (completeness)**
(V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
*Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, Theorem 3; J. Balogh, B. Bollobás, and
D. Weinreich, *J. Combin. Theory Ser. B* **79**:2 (2000), 109–126, Theorem 1): every hereditary
graph family whose speed exceeds the exponential layer contains at least one of the nine minimal
factorial families `minimalFactorialFamily kind`. -/
theorem alekseev_exists_minimalFactorialFamily_le {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary) (hnot_exp : ¬ℱ.HasAtMostExponentialSpeed) :
    ∃ kind : MinimalFactorialKind, minimalFactorialFamily kind ≤ ℱ := by
  rcases exists_minimalFactorialFamily_le_or_hasBoundedTwinClasses hher with h | htw
  · exact h
  · exact (hnot_exp (GraphFamily.hasAtMostExponentialSpeed_of_hasBoundedTwinClasses htw)).elim

/-- **Alekseev's minimal factorial theorem (minimality)**
(V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
*Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, Theorem 3; J. Balogh, B. Bollobás, and
D. Weinreich, *J. Combin. Theory Ser. B* **79**:2 (2000), 109–126, Theorem 1): each of the nine
canonical families `minimalFactorialFamily kind` is a minimal factorial hereditary family. -/
theorem alekseev_isMinimalFactorialFamily (kind : MinimalFactorialKind) :
    (minimalFactorialFamily kind).IsMinimalFactorialFamily := by
  refine ⟨isHereditary_minimalFactorialFamily kind,
    hasAtMostFactorialSpeed_minimalFactorialFamily kind,
    not_hasAtMostExponentialSpeed_minimalFactorialFamily kind, ?_⟩
  intro 𝒢 h𝒢her h𝒢le h𝒢ne
  by_contra hnot_exp
  obtain ⟨kind', hle'⟩ := alekseev_exists_minimalFactorialFamily_le h𝒢her hnot_exp
  by_cases heq : kind' = kind
  · subst heq
    exact h𝒢ne (le_antisymm h𝒢le hle')
  · have hmem : (minimalFactorialFamily kind).Mem (minimalFactorialGenerator kind' 5) :=
      GraphFamily.mem_mono (hle'.trans h𝒢le) (mem_minimalFactorialFamily_generator kind' 5)
    exact not_mem_minimalFactorialFamily_of_ne heq hmem

/-- **Balogh–Bollobás–Weinreich structure theorem below the Bell numbers**
(J. Balogh, B. Bollobás, and D. Weinreich, "The Speed of Hereditary Properties of Graphs",
*J. Combin. Theory Ser. B* **79**:2 (2000), 109–126, Theorem 2; "A Jump to the Bell Number for
Hereditary Graph Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48, Theorem 2): for
every hereditary graph family `ℱ` below the Bell numbers, there exist constants `c, k : ℕ` with
`1 ≤ k` such that every `G ∈ ℱ` becomes a member of some periodic patchwork family
`periodicPatchworkFamily D hDsym F` after deleting at most `c` vertices. -/
theorem balogh_bollobas_weinreich_belowBell_structure {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary) (hbell : ℱ.IsBelowBellNumbers) :
    ∃ c k : ℕ, 1 ≤ k ∧ ∀ ⦃n : ℕ⦄ (G : SimpleGraph (Fin n)), G ∈ ℱ.slice n →
      ∃ W : Finset (Fin n), W.card ≤ c ∧
        ∃ (D : Fin k → Fin k → Bool) (hDsym : ∀ i j, D i j = D j i) (F : SimpleGraph (Fin k)),
          (periodicPatchworkFamily D hDsym F).Mem (G.induce (W : Set (Fin n))ᶜ) := by
  have hbelow_mono : ∀ {𝒢 : GraphFamily}, 𝒢 ≤ ℱ → 𝒢.IsBelowBellNumbers := fun {𝒢} hle ↦ by
    obtain ⟨N, hN⟩ := hbell
    exact ⟨N, fun n hn ↦ lt_of_le_of_lt (GraphFamily.speed_mono hle n) (hN n hn)⟩
  have hK : ∀ i : Fin 5, ¬bellJumpBaseFamily i ≤ ℱ ∧ ¬complGraphFamily (bellJumpBaseFamily i) ≤ ℱ :=
    fun i ↦ ⟨fun hle ↦ not_isBelowBellNumbers_bellJumpBaseFamily i (hbelow_mono hle),
      fun hle ↦ by
        obtain ⟨N, hN⟩ := hbelow_mono hle
        exact not_isBelowBellNumbers_bellJumpBaseFamily i
          ⟨N, fun n hn ↦ by simpa [speed_complGraphFamily] using hN n hn⟩⟩
  have hCB : ¬minimalFactorialFamily .chainBipartite ≤ ℱ := fun hle ↦
    not_isBelowBellNumbers_chainFamily .chainBipartite (Or.inl rfl) (hbelow_mono hle)
  have hCT : ¬minimalFactorialFamily .chainThreshold ≤ ℱ := fun hle ↦
    not_isBelowBellNumbers_chainFamily .chainThreshold (Or.inr (Or.inl rfl)) (hbelow_mono hle)
  have hCC : ¬minimalFactorialFamily .chainCobipartite ≤ ℱ := fun hle ↦
    not_isBelowBellNumbers_chainFamily .chainCobipartite (Or.inr (Or.inr rfl)) (hbelow_mono hle)
  obtain ⟨c, t, havoid⟩ := exists_avoidsBellObstructions_of_not_le_thirteen hher hK hCB hCT hCC
  rcases belowBell_dichotomy_of_avoidsBellObstructions hher havoid with
    ⟨k, hk1, _, hpatch⟩ | ⟨_, _, hle', _, hnot_bell'⟩
  · refine ⟨0, k, hk1, fun n G hG ↦ ?_⟩
    obtain ⟨D, hDsym, F, hmem⟩ := hpatch G hG
    refine ⟨∅, by simp, D, hDsym, F, ?_⟩
    have hiso : G.induce ((∅ : Finset (Fin n)) : Set (Fin n))ᶜ ≃g G :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, by simp⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact ((periodicPatchworkFamily D hDsym F).mem_congr_iso hiso).mpr hmem
  · exact (hnot_bell' (hbelow_mono hle')).elim

/-- **Balogh–Bollobás–Weinreich / Atminas–Collins–Foniok–Lozin minimal-above-Bell theorem**
(J. Balogh, B. Bollobás, and D. Weinreich, "A Jump to the Bell Number for Hereditary Graph
Properties", *J. Combin. Theory Ser. B* **95**:1 (2005), 29–48, Theorem 1; A. Atminas, A. Collins,
J. Foniok, and V. V. Lozin, "Deciding the Bell Number for Hereditary Graph Properties",
*SIAM J. Discrete Math.* **30**:1 (2016), 322–338, Theorem 1): every minimal hereditary family `ℱ`
above the Bell numbers either satisfies `ℱ ≤ complementationFamily pathForestFamily k` for some
`k : ℕ`, or coincides with one of the 13 families $\mathcal{K}_1, \dots, \mathcal{K}_5$,
$\overline{\mathcal{K}_1}, \dots, \overline{\mathcal{K}_5}$, $\mathcal{C}^{\circ\circ}$,
$\mathcal{C}^{\bullet\circ}$, or $\mathcal{C}^{\bullet\bullet}$. -/
theorem atminas_collins_foniok_lozin_minimalAboveBell {ℱ : GraphFamily}
    (hmin : ℱ.IsMinimalAboveBellNumbers) :
    (∃ k : ℕ, ℱ ≤ complementationFamily pathForestFamily k) ∨
      (∃ i : Fin 5, ℱ = bellJumpBaseFamily i ∨ ℱ = complGraphFamily (bellJumpBaseFamily i)) ∨
      ℱ = minimalFactorialFamily .chainBipartite ∨
      ℱ = minimalFactorialFamily .chainThreshold ∨
      ℱ = minimalFactorialFamily .chainCobipartite := by
  obtain ⟨hher, hnot_bell, hsub_min⟩ := hmin
  have hforce : ∀ {𝒢 : GraphFamily}, 𝒢.IsHereditary → 𝒢 ≤ ℱ → ¬𝒢.IsBelowBellNumbers → ℱ = 𝒢 :=
    fun h𝒢her hle h𝒢not ↦ by
      by_contra hne
      exact h𝒢not (hsub_min _ h𝒢her hle (Ne.symm hne))
  by_cases hK : ∃ i : Fin 5, bellJumpBaseFamily i ≤ ℱ ∨ complGraphFamily (bellJumpBaseFamily i) ≤ ℱ
  · obtain ⟨i, hle | hle⟩ := hK
    · exact Or.inr (Or.inl ⟨i, Or.inl (hforce (isHereditary_bellJumpBaseFamily i) hle
        (not_isBelowBellNumbers_bellJumpBaseFamily i))⟩)
    · refine Or.inr (Or.inl ⟨i, Or.inr (hforce
        (isHereditary_complGraphFamily (isHereditary_bellJumpBaseFamily i)) hle ?_)⟩)
      rintro ⟨N, hN⟩
      exact not_isBelowBellNumbers_bellJumpBaseFamily i
        ⟨N, fun n hn ↦ by simpa [speed_complGraphFamily] using hN n hn⟩
  by_cases hCB : minimalFactorialFamily .chainBipartite ≤ ℱ
  · exact Or.inr (Or.inr (Or.inl (hforce (isHereditary_minimalFactorialFamily .chainBipartite) hCB
      (not_isBelowBellNumbers_chainFamily .chainBipartite (Or.inl rfl)))))
  by_cases hCT : minimalFactorialFamily .chainThreshold ≤ ℱ
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hforce
      (isHereditary_minimalFactorialFamily .chainThreshold) hCT
      (not_isBelowBellNumbers_chainFamily .chainThreshold (Or.inr (Or.inl rfl)))))))
  by_cases hCC : minimalFactorialFamily .chainCobipartite ≤ ℱ
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hforce
      (isHereditary_minimalFactorialFamily .chainCobipartite) hCC
      (not_isBelowBellNumbers_chainFamily .chainCobipartite (Or.inr (Or.inr rfl)))))))
  push Not at hK
  obtain ⟨c, t, havoid⟩ := exists_avoidsBellObstructions_of_not_le_thirteen hher hK hCB hCT hCC
  rcases belowBell_dichotomy_of_avoidsBellObstructions hher havoid with
    ⟨_, _, hbelow, _⟩ | ⟨K, hher', hle', hcomp_le, hnot_bell'⟩
  · exact (hnot_bell hbelow).elim
  · have hEq := hforce hher' hle' hnot_bell'
    exact Or.inl ⟨K + K * K, hEq ▸ hcomp_le⟩

/-! ### 2. Derived Classification Corollaries -/

/-- On hereditary graph families, at most exponential speed is equivalent to bounded twin
classes. -/
theorem hasAtMostExponentialSpeed_iff_hasBoundedTwinClasses {ℱ : GraphFamily}
    (hher : ℱ.IsHereditary) :
    ℱ.HasAtMostExponentialSpeed ↔ ℱ.HasBoundedTwinClasses :=
  ⟨scheinerman_hasBoundedTwinClasses_of_hasAtMostExponentialSpeed hher,
    GraphFamily.hasAtMostExponentialSpeed_of_hasBoundedTwinClasses⟩

/-- A graph family is a minimal factorial family if and only if it equals one of the nine canonical
families `minimalFactorialFamily kind`. -/
theorem isMinimalFactorialFamily_iff {ℱ : GraphFamily} :
    ℱ.IsMinimalFactorialFamily ↔
      ∃ kind : MinimalFactorialKind, ℱ = minimalFactorialFamily kind := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨hher, _, hnot_exp, hsub⟩ := hmin
    obtain ⟨kind, hle⟩ := alekseev_exists_minimalFactorialFamily_le hher hnot_exp
    refine ⟨kind, ?_⟩
    by_contra hne
    have hexp := hsub (minimalFactorialFamily kind) (isHereditary_minimalFactorialFamily kind)
      hle (Ne.symm hne)
    exact (alekseev_isMinimalFactorialFamily kind).2.2.1 hexp
  · rintro ⟨kind, rfl⟩
    exact alekseev_isMinimalFactorialFamily kind

/-! ### 3. Base Cases and Sharpness Counterexamples -/

/-- The empty graph family `emptyGraphFamily`. -/
def emptyGraphFamily : GraphFamily where
  slice _ := ∅
  iso_closed _ _ _ _ := Iff.rfl

@[simp]
theorem not_mem_emptyGraphFamily_slice (n : ℕ) (G : SimpleGraph (Fin n)) :
    G ∉ emptyGraphFamily.slice n :=
  id

/-- The universal graph family `univGraphFamily` containing all finite simple graphs. -/
def univGraphFamily : GraphFamily where
  slice _ := Set.univ
  iso_closed _ _ _ _ := Iff.rfl

@[simp]
theorem mem_univGraphFamily_slice (n : ℕ) (G : SimpleGraph (Fin n)) :
    G ∈ univGraphFamily.slice n :=
  trivial

/-- Base case: `emptyGraphFamily` has bounded twin classes (`K = 0`) and at most exponential
speed. -/
theorem hasBoundedTwinClasses_emptyGraphFamily : emptyGraphFamily.HasBoundedTwinClasses :=
  ⟨0, fun _ _ h ↦ False.elim h⟩

/-- Sharpness counterexample: `univGraphFamily` is hereditary (`∀` induced subgraphs lie in `univ`)
yet does not have at most exponential speed ($2^{\Omega(n^2)} \not\le 2^{O(n)}$). -/
theorem not_hasAtMostExponentialSpeed_univGraphFamily :
    ¬univGraphFamily.HasAtMostExponentialSpeed := by
  rintro ⟨C, hC⟩
  let m := 2 * C + 2
  let mkBip (E : Fin m → Fin m → Bool) : SimpleGraph (Fin (2 * m)) :=
    { Adj := fun u v ↦
        (∃ (i j : Fin m), u.1 = i.1 ∧ v.1 = m + j.1 ∧ E i j = true) ∨
        (∃ (i j : Fin m), v.1 = i.1 ∧ u.1 = m + j.1 ∧ E i j = true)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨i, j, hu, hv, _⟩ | ⟨i, j, hv, hu, _⟩ <;> omega⟩ }
  have hinj : Function.Injective mkBip := fun E₁ E₂ heq ↦ by
    funext i j
    have hadj : (mkBip E₁).Adj ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ ↔
        (mkBip E₂).Adj ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ := by rw [heq]
    have hiff (E : Fin m → Fin m → Bool) :
        (mkBip E).Adj ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ ↔ E i j = true := by
      simp only [mkBip]
      refine ⟨?_, fun hE ↦ Or.inl ⟨i, j, rfl, rfl, hE⟩⟩
      rintro (⟨i', j', hi, hj, hE⟩ | ⟨i', _, hv, _, _⟩)
      · have hi_eq : i' = i := Fin.ext hi.symm
        have hj_eq : j' = j := Fin.ext (by omega)
        rwa [← hi_eq, ← hj_eq]
      · have := i'.2; omega
    rw [hiff, hiff] at hadj
    cases h1 : E₁ i j <;> cases h2 : E₂ i j <;> simp_all
  have hspeed : 2 ^ (m * m) ≤ univGraphFamily.speed (2 * m) := by
    rw [GraphFamily.speed_eq_card_of_forall_mem (mem_univGraphFamily_slice (2 * m))]
    simpa [Fintype.card_fun, ← Nat.pow_mul] using Fintype.card_le_of_injective mkBip hinj
  have hupper := hC (2 * m)
  have hlt : 2 ^ (C * (2 * m) + C) < 2 ^ (m * m) :=
    Nat.pow_lt_pow_right (by decide) (by dsimp [m]; nlinarith)
  omega

/-- Positive witness for `IsStarForest`: the edgeless graph on any vertex type is a star forest. -/
theorem isStarForest_bot (V : Type*) : IsStarForest (⊥ : SimpleGraph V) :=
  ⟨SimpleGraph.isAcyclic_bot, fun _ _ _ _ _ _ _ hab ↦ False.elim hab⟩

-- Negative sharpness witness for `IsStarForest`: the triangle `⊤ : SimpleGraph (Fin 3)` is not a
-- star forest.
example : ¬IsStarForest (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨hacyc, _⟩
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    .cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        (.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0) .nil))
  refine hacyc w ?_
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  exact ⟨by rw [SimpleGraph.Walk.isPath_def]; decide, by decide⟩

/-- Positive witness for `pathForestFamily`: every edgeless graph belongs to `pathForestFamily`. -/
theorem bot_mem_pathForestFamily (n : ℕ) : (⊥ : SimpleGraph (Fin n)) ∈ pathForestFamily.slice n :=
  ⟨SimpleGraph.isAcyclic_bot, fun _ ↦ by simp⟩

/-- Negative sharpness witness for `pathForestFamily`: `⊤ : SimpleGraph (Fin 4)` does not belong to
`pathForestFamily`. -/
theorem completeGraph_four_notMem_pathForestFamily :
    (⊤ : SimpleGraph (Fin 4)) ∉ pathForestFamily.slice 4 := by
  rintro ⟨_, hdeg⟩
  have h0 := hdeg 0
  have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆
      Finset.univ.filter fun w : Fin 4 ↦ (⊤ : SimpleGraph (Fin 4)).Adj 0 w := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases hw with rfl | rfl | rfl <;> decide
  have hc3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have hle3 := Finset.card_le_card hsub
  rw [hc3] at hle3; rw [Finset.filter_congr_decidable] at h0; omega

end PaperLib.SimpleGraph
