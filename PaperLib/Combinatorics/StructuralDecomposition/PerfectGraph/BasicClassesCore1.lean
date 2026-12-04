module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

open SimpleGraph

/-!
# Basic Perfect Graph Classes, Lovász Weak Perfect Graph Theorem, and Double Split Graphs

This module develops the foundational theory of perfect graphs:

1. **Perfection criteria and vertex replication**: characterizations of perfection via
   independent sets meeting all maximum cliques, together with Lovász's replication lemma.
2. **Lovász's Weak Perfect Graph Theorem**: a graph `G` is perfect if and only if its
   complement `Gᶜ` is perfect, proved via clique-expansion and Lovász's replication lemma.
3. **Basic perfect graph classes**: perfection of bipartite graphs, line graphs of bipartite
   graphs, double split graphs, and all their complements.
4. **Odd holes, odd antiholes, and Berge graphs**: definitions and the necessity direction
   that every perfect graph is Berge.
-/

section PerfectionCriteria

variable {V : Type*}

/-- In any graph, the clique number is at most the chromatic number. -/
lemma cliqueNum_le_chromaticNumber (G : SimpleGraph V) :
    (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber

/-- A graph that is `G.cliqueNum`-colorable has chromatic number equal to its clique number. -/
lemma chromaticNumber_eq_cliqueNum_of_colorable {G : SimpleGraph V}
    (hc : G.Colorable G.cliqueNum) : G.chromaticNumber = G.cliqueNum :=
  le_antisymm hc.chromaticNumber_le (cliqueNum_le_chromaticNumber G)

/-- A finite graph is perfect if and only if every induced subgraph is `cliqueNum`-colorable. -/
lemma isPerfect_iff_forall_induce_colorable [Finite V] (G : SimpleGraph V) :
    G.IsPerfect ↔ ∀ S : Set V, (G.induce S).Colorable (G.induce S).cliqueNum := by
  rw [G.isPerfect_iff_forall_set]
  exact forall_congr' fun S =>
    ⟨fun h => chromaticNumber_le_iff_colorable.mp h.le, chromaticNumber_eq_cliqueNum_of_colorable⟩

/-- In a nonempty graph that is `G.cliqueNum`-colorable, there exists an independent set
intersecting every maximum clique. -/
lemma exists_indepSet_inter_maxCliques [Nonempty V] {G : SimpleGraph V}
    (hc : G.Colorable G.cliqueNum) :
    ∃ I : Set V, G.IsIndepSet I ∧
      ∀ C : Finset V, G.IsNClique G.cliqueNum C → (I ∩ (C : Set V)).Nonempty := by
  obtain ⟨col⟩ := hc
  let c₀ : Fin G.cliqueNum := col (Classical.arbitrary V)
  refine ⟨{v : V | col v = c₀}, ?_, ?_⟩
  · intro u hu v hv _ hadj
    simp only [Set.mem_ofPred_eq] at hu hv
    exact col.valid hadj (hu.trans hv.symm)
  · intro C hC
    have hinj : Set.InjOn col (C : Set V) := by
      intro u hu v hv heq
      by_contra hne
      exact col.valid (hC.1 hu hv hne) heq
    have hcard : (C.image col).card = Fintype.card (Fin G.cliqueNum) := by
      rw [Finset.card_image_of_injOn hinj, hC.2, Fintype.card_fin]
    have huniv : C.image col = Finset.univ := Finset.eq_univ_of_card _ hcard
    have hmem : c₀ ∈ C.image col := by
      rw [huniv]
      exact Finset.mem_univ c₀
    obtain ⟨v, hvC, hvc⟩ := Finset.mem_image.mp hmem
    exact ⟨v, hvc, hvC⟩

/-- If every nonempty induced subgraph of a finite graph `G` admits an independent set meeting
every maximum clique, then `G` is perfect. -/
lemma isPerfect_of_forall_induce_exists_indepSet [Finite V] {G : SimpleGraph V}
    (h : ∀ S : Set V, S.Nonempty →
      ∃ I : Set S, (G.induce S).IsIndepSet I ∧
        ∀ C : Finset S, (G.induce S).IsNClique (G.induce S).cliqueNum C →
          (I ∩ (C : Set S)).Nonempty) :
    G.IsPerfect := by
  classical
  rw [isPerfect_iff_forall_induce_colorable]
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ S : Finset V, S.card = n →
      (G.induce (S : Set V)).Colorable (G.induce (S : Set V)).cliqueNum by
    intro S
    have hS : (S.toFinset : Set V) = S := Set.coe_toFinset S
    rw [← hS]
    exact this S.toFinset.card S.toFinset rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hn
    by_cases hS : (S : Set V).Nonempty
    · obtain ⟨I, hI, hI_hit⟩ := h (S : Set V) hS
      obtain ⟨C₀, hC₀⟩ := (G.induce (S : Set V)).exists_isNClique_cliqueNum
      obtain ⟨x₀, hx₀I, -⟩ := hI_hit C₀ hC₀
      let T : Finset V := S.filter (fun v => v ∉ Subtype.val '' I)
      have hTS : (T : Set V) ⊆ (S : Set V) := by
        intro v hv
        exact (Finset.mem_filter.mp hv).1
      have hT_card : T.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨x₀.1, x₀.2, ?_⟩
        intro hx₀T
        exact (Finset.mem_filter.mp hx₀T).2 ⟨x₀, hx₀I, rfl⟩
      have hT_col : (G.induce (T : Set V)).Colorable (G.induce (T : Set V)).cliqueNum :=
        ih _ hT_card T rfl
      have h_lt : (G.induce (T : Set V)).cliqueNum < (G.induce (S : Set V)).cliqueNum := by
        obtain ⟨C, hC⟩ := (G.induce (T : Set V)).exists_isNClique_cliqueNum
        let f : (T : Set V) ↪ (S : Set V) := ⟨fun v => ⟨v.1, hTS v.2⟩,
          fun _ _ h => Subtype.ext (congrArg (fun x : (S : Set V) => x.1) h)⟩
        let C' : Finset (S : Set V) := C.map f
        have hC'_clique : (G.induce (S : Set V)).IsNClique (G.induce (T : Set V)).cliqueNum C' := by
          refine ⟨?_, by simp [C', hC.2]⟩
          intro a ha b hb hab
          rw [Finset.coe_map, Set.mem_image] at ha hb
          obtain ⟨a', ha', rfl⟩ := ha
          obtain ⟨b', hb', rfl⟩ := hb
          exact hC.1 ha' hb' (fun h => hab (congrArg f h))
        have h_le : (G.induce (T : Set V)).cliqueNum ≤ (G.induce (S : Set V)).cliqueNum := by
          rw [← hC'_clique.2]
          exact hC'_clique.1.card_le_cliqueNum
        refine lt_of_le_of_ne h_le ?_
        intro h_eq
        rw [h_eq] at hC'_clique
        obtain ⟨x, hxI, hxC'⟩ := hI_hit C' hC'_clique
        rw [Finset.mem_coe, Finset.mem_map] at hxC'
        obtain ⟨v, _, rfl⟩ := hxC'
        exact (Finset.mem_filter.mp v.2).2 ⟨f v, hxI, rfl⟩
      obtain ⟨cT⟩ := hT_col
      refine ⟨SimpleGraph.Coloring.mk
        (fun v =>
          if hv : v ∈ I then ⟨(G.induce (T : Set V)).cliqueNum, h_lt⟩
          else
            have hvT : v.1 ∈ (T : Set V) :=
              Finset.mem_filter.mpr ⟨v.2, by rintro ⟨u, huI, huv⟩; exact hv (Subtype.ext huv ▸ huI)⟩
            ⟨(cT ⟨v.1, hvT⟩).1, lt_trans (cT ⟨v.1, hvT⟩).2 h_lt⟩)
        ?_⟩
      intro u v huv
      by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · exact absurd huv (hI hu hv ((G.induce (S : Set V)).ne_of_adj huv))
      · simp only [dite_eq_left hu, dite_eq_right hv, ne_eq, Fin.mk.injEq]
        exact ne_of_gt (cT _).2
      · simp only [dite_eq_right hu, dite_eq_left hv, ne_eq, Fin.mk.injEq]
        exact ne_of_lt (cT _).2
      · simp only [dite_eq_right hu, dite_eq_right hv, ne_eq, Fin.mk.injEq]
        intro h_eq
        have huT : u.1 ∈ (T : Set V) :=
          Finset.mem_filter.mpr ⟨u.2, by rintro ⟨w, hwI, hwu⟩; exact hu (Subtype.ext hwu ▸ hwI)⟩
        have hvT : v.1 ∈ (T : Set V) :=
          Finset.mem_filter.mpr ⟨v.2, by rintro ⟨w, hwI, hwv⟩; exact hv (Subtype.ext hwv ▸ hwI)⟩
        exact cT.valid (show (G.induce (T : Set V)).Adj ⟨u.1, huT⟩ ⟨v.1,
            hvT⟩ from huv) (Fin.ext h_eq)
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      exact ⟨SimpleGraph.Coloring.mk (fun v => False.elim (by simpa [hS] using v.2))
        (fun {v} => False.elim (by simpa [hS] using v.2))⟩

/-- In any finite `k`-colorable graph, the number of vertices is at most `k * G.indepNum`. -/
lemma card_le_mul_indepNum_of_colorable [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : Fintype.card V ≤ k * G.indepNum := by
  obtain ⟨c⟩ := hc
  calc Fintype.card V
      = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = ∑ i : Fin k, (Finset.univ.filter (fun v => c v = i)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)]
        intro x _
        exact Finset.mem_univ _
    _ ≤ ∑ _i : Fin k, G.indepNum := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hI : G.IsIndepSet ((Finset.univ.filter (fun v => c v = i) : Finset V) : Set V) := by
          intro u hu v hv _ hadj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
          exact c.valid hadj (hu.trans hv.symm)
        exact hI.card_le_indepNum
    _ = k * G.indepNum := by
        simp

end PerfectionCriteria

section Replication

variable {V : Type*}

/-- The graph obtained from `G` by replicating vertex `v₀` into a true twin `none` adjacent to
`some v₀` and to all neighbors of `some v₀`. -/
def replicateVertex (G : SimpleGraph V) (v₀ : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some u, some v => G.Adj u v
    | none, some u | some u, none => u = v₀ ∨ G.Adj v₀ u
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact G.loopless.irrefl u h⟩

lemma replicateVertex_adj_some {G : SimpleGraph V} {v₀ u v : V} :
    (replicateVertex G v₀).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

lemma replicateVertex_adj_none_some {G : SimpleGraph V} {v₀ u : V} :
    (replicateVertex G v₀).Adj none (some u) ↔ u = v₀ ∨ G.Adj v₀ u := Iff.rfl

lemma replicateVertex_adj_some_none {G : SimpleGraph V} {v₀ u : V} :
    (replicateVertex G v₀).Adj (some u) none ↔ u = v₀ ∨ G.Adj v₀ u := Iff.rfl

lemma not_replicateVertex_adj_none_none {G : SimpleGraph V} {v₀ : V} :
    ¬ (replicateVertex G v₀).Adj none none := id

/-- Replicating a vertex increases the clique number by at most `1`. -/
lemma cliqueNum_replicateVertex_le [Finite V] (G : SimpleGraph V) (v₀ : V) :
    (replicateVertex G v₀).cliqueNum ≤ G.cliqueNum + 1 := by
  classical
  obtain ⟨C, hC⟩ := (replicateVertex G v₀).exists_isNClique_cliqueNum
  let C' : Finset V := C.preimage some (fun _ _ _ _ h => Option.some.inj h)
  have hsub : C ⊆ insert none (C'.image some) := by
    intro x hx
    cases x with
    | none => exact Finset.mem_insert_self none _
    | some u =>
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_preimage.mpr hx))
  have hcard : C.card ≤ C'.card + 1 := by
    calc C.card ≤ (insert none (C'.image some)).card := Finset.card_le_card hsub
      _ ≤ (C'.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ C'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  have hC'_clique : G.IsClique (C' : Set V) := by
    intro u hu v hv huv
    exact hC.isClique (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv) (by simpa using huv)
  have hC'_le : C'.card ≤ G.cliqueNum := hC'_clique.card_le_cliqueNum
  have hC_card : C.card = (replicateVertex G v₀).cliqueNum := hC.card_eq
  omega

/-- The clique number of `replicateVertex G v₀` is at least `G.cliqueNum`. -/
lemma le_cliqueNum_replicateVertex [Finite V] (G : SimpleGraph V) (v₀ : V) :
    G.cliqueNum ≤ (replicateVertex G v₀).cliqueNum := by
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  have hcl : (replicateVertex G v₀).IsClique
      (C.map ⟨Option.some, Option.some_injective V⟩ : Finset (Option V)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact hC.1 hu hv (fun h => hxy (congrArg Option.some h))
  simpa [hC.2] using hcl.card_le_cliqueNum

/-- If `v₀` belongs to a maximum clique of `G`, then replicating `v₀` strictly increases the
clique number to `G.cliqueNum + 1`. -/
lemma cliqueNum_replicateVertex_of_mem_maxClique [Finite V] {G : SimpleGraph V} {v₀ : V}
    (h : ∃ C : Finset V, G.IsNClique G.cliqueNum C ∧ v₀ ∈ C) :
    (replicateVertex G v₀).cliqueNum = G.cliqueNum + 1 := by
  rcases h with ⟨C, hC, hv₀⟩
  let C' : Finset (Option V) := Finset.cons none (C.map ⟨some, Option.some_injective V⟩) (by simp)
  have hclique : (replicateVertex G v₀).IsClique (C' : Set (Option V)) := by
    intro x hx y hy hxy
    simp only [C', Finset.coe_cons, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | ⟨u, hu, rfl⟩ <;> rcases hy with rfl | ⟨v, hv, rfl⟩
    · exact absurd rfl hxy
    · rw [replicateVertex_adj_none_some]
      rcases eq_or_ne v v₀ with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (hC.1 hv₀ hv hne.symm)
    · rw [replicateVertex_adj_some_none]
      rcases eq_or_ne u v₀ with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (hC.1 hv₀ hu hne.symm)
    · rw [replicateVertex_adj_some]
      exact hC.1 hu hv (fun h => hxy (congrArg some h))
  have hcard : C'.card = G.cliqueNum + 1 := by
    simp [C', hC.card_eq]
  have hle : C'.card ≤ (replicateVertex G v₀).cliqueNum := hclique.card_le_cliqueNum
  have hge := cliqueNum_replicateVertex_le G v₀
  omega

/-- Replicating a vertex in a finite perfect graph yields a graph colorable with its clique
number. -/
lemma colorable_cliqueNum_replicateVertex [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) (v₀ : V) :
    (replicateVertex G v₀).Colorable (replicateVertex G v₀).cliqueNum := by
  classical
  have hcol : G.Colorable G.cliqueNum := by
    let e : G.induce (Set.univ : Set V) ≃g G :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have h1 := (isPerfect_iff_forall_induce_colorable G).mp hG Set.univ
    rw [SimpleGraph.cliqueNum_congr e] at h1
    obtain ⟨c⟩ := h1
    exact ⟨c.comp e.symm.toHom⟩
  obtain ⟨c⟩ := hcol
  by_cases hmax : ∃ C : Finset V, G.IsNClique G.cliqueNum C ∧ v₀ ∈ C
  · rw [cliqueNum_replicateVertex_of_mem_maxClique hmax]
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => match x with
        | some u => (c u).castSucc
        | none => Fin.last G.cliqueNum) ?_⟩
    rintro (_ | u) (_ | v) h
    · exact (not_replicateVertex_adj_none_none h).elim
    · exact (Fin.castSucc_ne_last (c v)).symm
    · exact Fin.castSucc_ne_last (c u)
    · exact fun heq => c.valid h (Fin.castSucc_injective _ heq)
  · have hω_pos : 0 < G.cliqueNum := by
      have := (c v₀).isLt
      omega
    let A' : Set V := {u : V | c u = c v₀ ∧ u ≠ v₀}
    let S : Set V := A'ᶜ
    have hS_lt : (G.induce S).cliqueNum < G.cliqueNum := by
      obtain ⟨D, hD⟩ := (G.induce S).exists_isNClique_cliqueNum
      let C : Finset V := D.map ⟨Subtype.val, Subtype.val_injective⟩
      have hC_card : C.card = (G.induce S).cliqueNum := by
        rw [Finset.card_map, hD.card_eq]
      have hC_clique : G.IsClique (C : Set V) := by
        intro u hu v hv huv
        simp only [C, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at hu hv
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        exact hD.isClique hu' hv' (fun h => huv (congrArg Subtype.val h))
      have hinj : Set.InjOn c (C : Set V) := by
        intro u hu v hv heq
        by_contra huv
        exact c.valid (hC_clique hu hv huv) heq
      have hcard_img : (C.image c).card = C.card := Finset.card_image_of_injOn hinj
      have hle : C.card ≤ G.cliqueNum := by
        calc C.card = (C.image c).card := hcard_img.symm
          _ ≤ (Finset.univ : Finset (Fin G.cliqueNum)).card := Finset.card_le_univ _
          _ = G.cliqueNum := Fintype.card_fin G.cliqueNum
      rw [← hC_card]
      refine lt_of_le_of_ne hle ?_
      intro heq
      have himg_univ : C.image c = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard_img, heq, Fintype.card_fin]
      have hmem : c v₀ ∈ C.image c := by
        rw [himg_univ]
        exact Finset.mem_univ _
      rw [Finset.mem_image] at hmem
      obtain ⟨u, huC, hcu⟩ := hmem
      have huS : u ∈ S := by
        simp only [C, Finset.mem_map, Function.Embedding.coeFn_mk] at huC
        obtain ⟨u', _, rfl⟩ := huC
        exact u'.2
      have huv₀ : u = v₀ := by
        by_contra hne
        exact huS ⟨hcu, hne⟩
      subst huv₀
      exact hmax ⟨C, ⟨hC_clique, heq⟩, huC⟩
    have hS_col : (G.induce S).Colorable (G.cliqueNum - 1) :=
      ((isPerfect_iff_forall_induce_colorable G).mp hG S).mono (by omega)
    obtain ⟨cS⟩ := hS_col
    have hcol_rep : (replicateVertex G v₀).Colorable (G.cliqueNum - 1 + 1) := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => match x with
          | none => Fin.last (G.cliqueNum - 1)
          | some u => if hu : u ∈ S then (cS ⟨u, hu⟩).castSucc else Fin.last (G.cliqueNum - 1))
        ?_⟩
      rintro (_ | u) (_ | v) h
      · exact (not_replicateVertex_adj_none_none h).elim
      · have hvS : v ∈ S := by
          rintro ⟨hcv, hne⟩
          rcases h with rfl | hadj
          · exact hne rfl
          · exact c.valid hadj hcv.symm
        simp only [dite_eq_left hvS]
        exact (Fin.castSucc_ne_last _).symm
      · have huS : u ∈ S := by
          rintro ⟨hcu, hne⟩
          rcases h with rfl | hadj
          · exact hne rfl
          · exact c.valid hadj hcu.symm
        simp only [dite_eq_left huS]
        exact Fin.castSucc_ne_last _
      · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [dite_eq_left hu, dite_eq_left hv]
          have h' : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := h
          exact fun heq => cS.valid h' (Fin.castSucc_injective _ heq)
        · simp only [dite_eq_left hu, dite_eq_right hv]
          exact Fin.castSucc_ne_last _
        · simp only [dite_eq_right hu, dite_eq_left hv]
          exact (Fin.castSucc_ne_last _).symm
        · exfalso
          have huA : u ∈ A' := Set.not_notMem.mp hu
          have hvA : v ∈ A' := Set.not_notMem.mp hv
          exact c.valid h (huA.1.trans hvA.1.symm)
    rw [Nat.sub_add_cancel hω_pos] at hcol_rep
    exact hcol_rep.mono (le_cliqueNum_replicateVertex G v₀)

/-- An induced subgraph of `replicateVertex G v₀` omitting `none` embeds into `G`. -/
lemma induce_replicateVertex_embedding_of_not_mem_none (G : SimpleGraph V) (v₀ : V)
    {S : Set (Option V)} (hnone : none ∉ S) :
    Nonempty ((replicateVertex G v₀).induce S ↪g G) := by
  refine ⟨{
    toFun := fun ⟨x, hx⟩ => match x, hx with
      | some u, _ => u
      | none, hx => (hnone hx).elim
    inj' := by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩ h
      · exact (hnone hu).elim
      · exact (hnone hu).elim
      · exact (hnone hv).elim
      · dsimp only at h
        subst h
        rfl
    map_rel_iff' := by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
      · exact (hnone hu).elim
      · exact (hnone hu).elim
      · exact (hnone hv).elim
      · exact Iff.rfl
  }⟩

/-- An induced subgraph of `replicateVertex G v₀` omitting `some v₀` embeds into `G`. -/
lemma induce_replicateVertex_embedding_of_not_mem_some (G : SimpleGraph V) (v₀ : V)
    {S : Set (Option V)} (hsome : some v₀ ∉ S) :
    Nonempty ((replicateVertex G v₀).induce S ↪g G) := by
  refine ⟨{
    toFun := fun x => match x.1 with
      | none => v₀
      | some u => u
    inj' := by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩ h
      · rfl
      · dsimp at h; subst h; exact absurd hv hsome
      · dsimp at h; subst h; exact absurd hu hsome
      · dsimp at h; subst h; rfl
    map_rel_iff' := by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
      · simp
      · have hne : v ≠ v₀ := by rintro rfl; exact hsome hv
        change G.Adj v₀ v ↔ (replicateVertex G v₀).Adj none (some v)
        rw [replicateVertex_adj_none_some]
        simp [hne]
      · have hne : u ≠ v₀ := by rintro rfl; exact hsome hu
        change G.Adj u v₀ ↔ (replicateVertex G v₀).Adj (some u) none
        rw [replicateVertex_adj_some_none, G.adj_comm]
        simp [hne]
      · rfl
  }⟩

/-- An induced subgraph of `replicateVertex G v₀` containing both `none` and `some v₀` is
isomorphic to a vertex replication of the corresponding induced subgraph of `G`. -/
lemma induce_replicateVertex_iso (G : SimpleGraph V) (v₀ : V)
    {S : Set (Option V)} (hnone : none ∈ S) (hsome : some v₀ ∈ S) :
    Nonempty ((replicateVertex G v₀).induce S ≃g
      replicateVertex (G.induce {u : V | some u ∈ S}) ⟨v₀, hsome⟩) := by
  refine ⟨{
    toFun := fun
      | ⟨none, _⟩ => none
      | ⟨some u, hu⟩ => some ⟨u, hu⟩
    invFun := fun
      | none => ⟨none, hnone⟩
      | some ⟨u, hu⟩ => ⟨some u, hu⟩
    left_inv := by
      rintro ⟨_ | u, hu⟩ <;> rfl
    right_inv := by
      rintro (_ | ⟨u, hu⟩) <;> rfl
    map_rel_iff' := by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
      · rfl
      · simp [replicateVertex_adj_none_some]
      · simp [replicateVertex_adj_some_none]
      · rfl
  }⟩

/-- **Lovász's Replication Lemma**: replicating a vertex into a true twin preserves perfection. -/
theorem IsPerfect.replicateVertex [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) (v₀ : V) : (replicateVertex G v₀).IsPerfect := by
  have iso_colorable : ∀ {W₁ W₂ : Type _} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
      (e : H₁ ≃g H₂), H₂.Colorable H₂.cliqueNum → H₁.Colorable H₁.cliqueNum := by
    intro W₁ W₂ H₁ H₂ e ⟨c⟩
    have hset : {n : ℕ | ∃ s, H₁.IsNClique n s} = {n : ℕ | ∃ s, H₂.IsNClique n s} := by
      ext n
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s.map e.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hs.2]⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        exact e.map_rel_iff.mpr (hs.1 hu hv (fun h => hxy (congrArg _ h)))
      · rintro ⟨s, hs⟩
        refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hs.2]⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        exact e.symm.map_rel_iff.mpr (hs.1 hu hv (fun h => hxy (congrArg _ h)))
    have hcn : H₁.cliqueNum = H₂.cliqueNum := by
      simp only [SimpleGraph.cliqueNum, hset]
    rw [hcn]
    exact ⟨c.comp e.toHom⟩
  have colorable_of_isPerfect : ∀ {W : Type _} [Finite W] {H : SimpleGraph W},
      H.IsPerfect → H.Colorable H.cliqueNum := by
    intro W _ H hH
    have hcol := (isPerfect_iff_forall_induce_colorable H).mp hH Set.univ
    exact iso_colorable
      { toFun := fun x => ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl } hcol
  rw [isPerfect_iff_forall_induce_colorable]
  intro S
  by_cases hnone : none ∈ S
  · by_cases hsome : some v₀ ∈ S
    · obtain ⟨e⟩ := induce_replicateVertex_iso G v₀ hnone hsome
      have hperf : (G.induce {u : V | some u ∈ S}).IsPerfect :=
        (Embedding.induce {u : V | some u ∈ S}).isPerfect hG
      exact iso_colorable e (colorable_cliqueNum_replicateVertex hperf ⟨v₀, hsome⟩)
    · obtain ⟨f⟩ := induce_replicateVertex_embedding_of_not_mem_some G v₀ hsome
      exact colorable_of_isPerfect (f.isPerfect hG)
  · obtain ⟨f⟩ := induce_replicateVertex_embedding_of_not_mem_none G v₀ hnone
    exact colorable_of_isPerfect (f.isPerfect hG)

end Replication

section CliqueExpansion

variable {V : Type*}

/-- The clique-expansion (weighted vertex replication) of `G` with multiplicity `w v` at each
vertex `v : V`. Vertices `⟨u, i⟩` and `⟨v, j⟩` are adjacent iff either `u = v` and `i ≠ j`, or
`G.Adj u v`. -/
def cliqueExpand (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (Σ v : V, Fin (w v)) where
  Adj x y := (x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1
  symm := ⟨by
    rintro ⟨u, i⟩ ⟨v, j⟩ (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (G.symm.symm _ _ h)⟩
  loopless := ⟨by
    rintro ⟨u, i⟩ (⟨_, h⟩ | h)
    · exact h rfl
    · exact G.loopless.irrefl u h⟩

/-- If every weight is at most `1`, then `cliqueExpand G w` embeds into `G`. -/
lemma cliqueExpand_embedding_of_le_one (G : SimpleGraph V) (w : V → ℕ)
    (hw : ∀ v, w v ≤ 1) : Nonempty (cliqueExpand G w ↪g G) := by
  have hinj : Function.Injective (Sigma.fst : (Σ v : V, Fin (w v)) → V) := by
    rintro ⟨u, i⟩ ⟨v, j⟩ h
    dsimp at h
    subst h
    have hi := i.isLt
    have hj := j.isLt
    have hu := hw u
    exact congrArg (Sigma.mk u) (Fin.ext (by omega))
  refine ⟨⟨⟨Sigma.fst, hinj⟩, ?_⟩⟩
  intro x y
  constructor
  · exact Or.inr
  · rintro (⟨h1, h2⟩ | h)
    · exact absurd (hinj h1) h2
    · exact h

/-- Decrementing a weight `w v₀ ≥ 2` by `1` exhibits `cliqueExpand G w` as a single vertex
replication of the smaller clique-expansion. -/
lemma cliqueExpand_iso_replicateVertex [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ)
    {v₀ : V} (hv₀ : 2 ≤ w v₀) :
    Nonempty (cliqueExpand G w ≃g
      replicateVertex (cliqueExpand G (Function.update w v₀ (w v₀ - 1)))
        ⟨v₀, ⟨0, by simp; omega⟩⟩) := by
  let w' := Function.update w v₀ (w v₀ - 1)
  have hw'_le : ∀ v, w' v ≤ w v := fun v => by
    by_cases h : v = v₀
    · subst h; simp [w']
    · simp [w', h]
  let toFun : (Σ v : V, Fin (w v)) → Option (Σ v : V, Fin (w' v)) := fun ⟨v, i⟩ =>
    if hv : v = v₀ then
      if hi : i.1 = w v₀ - 1 then none
      else some ⟨v, ⟨i.1, by subst hv; simp [w']; omega⟩⟩
    else some ⟨v, ⟨i.1, by simp [w', hv]⟩⟩
  let invFun : Option (Σ v : V, Fin (w' v)) → (Σ v : V, Fin (w v))
    | none => ⟨v₀, ⟨w v₀ - 1, by omega⟩⟩
    | some ⟨v, i⟩ => ⟨v, ⟨i.1, lt_of_lt_of_le i.2 (hw'_le v)⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨v, i⟩
    dsimp only [toFun]
    split_ifs with hv hi
    · subst hv
      dsimp only [invFun]
      congr 1
      exact Fin.ext hi.symm
    · rfl
    · rfl
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | ⟨v, i⟩)
    · dsimp only [invFun, toFun]
      simp
    · dsimp only [invFun, toFun]
      split_ifs with hv hi
      · subst hv
        exfalso
        have := i.2
        simp [w'] at this
        omega
      · rfl
      · rfl
  let e : (Σ v : V, Fin (w v)) ≃ Option (Σ v : V, Fin (w' v)) :=
    ⟨toFun, invFun, hleft, hright⟩
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  cases hx : e x with
  | none =>
    have hx1 : x.1 = v₀ := by
      have := e.symm_apply_apply x
      rw [hx] at this
      exact (congrArg Sigma.fst this).symm
    cases hy : e y with
    | none =>
      have hy' : y = x := e.injective (hy.trans hx.symm)
      subst hy'
      simp
    | some y' =>
      have hxy : x ≠ y := fun h => by rw [h, hy] at hx; cases hx
      have hy1 : y'.1 = y.1 := by
        have := e.symm_apply_apply y
        rw [hy] at this
        exact congrArg Sigma.fst this
      rw [replicateVertex_adj_none_some]
      change (y' = ⟨v₀, ⟨0, _⟩⟩ ∨ ((v₀ = y'.1 ∧ ⟨v₀, ⟨0, _⟩⟩ ≠ y') ∨ G.Adj v₀ y'.1)) ↔
        ((x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1)
      rw [hx1, hy1]
      constructor
      · rintro (rfl | (⟨h, _⟩ | h))
        · exact Or.inl ⟨hy1, hxy⟩
        · exact Or.inl ⟨h, hxy⟩
        · exact Or.inr h
      · rintro (⟨h, _⟩ | h)
        · by_cases heq : y' = ⟨v₀, ⟨0, by simp [w']; omega⟩⟩
          · exact Or.inl heq
          · exact Or.inr (Or.inl ⟨h, Ne.symm heq⟩)
        · exact Or.inr (Or.inr h)
  | some x' =>
    have hx1 : x'.1 = x.1 := by
      have := e.symm_apply_apply x
      rw [hx] at this
      exact congrArg Sigma.fst this
    cases hy : e y with
    | none =>
      have hy1 : y.1 = v₀ := by
        have := e.symm_apply_apply y
        rw [hy] at this
        exact (congrArg Sigma.fst this).symm
      have hxy : x ≠ y := fun h => by rw [h, hy] at hx; cases hx
      rw [replicateVertex_adj_some_none]
      change (x' = ⟨v₀, ⟨0, _⟩⟩ ∨ ((v₀ = x'.1 ∧ ⟨v₀, ⟨0, _⟩⟩ ≠ x') ∨ G.Adj v₀ x'.1)) ↔
        ((x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1)
      rw [hx1, hy1]
      constructor
      · rintro (rfl | (⟨h, _⟩ | h))
        · exact Or.inl ⟨hx1.symm, hxy⟩
        · exact Or.inl ⟨h.symm, hxy⟩
        · exact Or.inr h.symm
      · rintro (⟨h, _⟩ | h)
        · by_cases heq : x' = ⟨v₀, ⟨0, by simp [w']; omega⟩⟩
          · exact Or.inl heq
          · exact Or.inr (Or.inl ⟨h.symm, Ne.symm heq⟩)
        · exact Or.inr (Or.inr h.symm)
    | some y' =>
      have hy1 : y'.1 = y.1 := by
        have := e.symm_apply_apply y
        rw [hy] at this
        exact congrArg Sigma.fst this
      rw [replicateVertex_adj_some]
      change ((x'.1 = y'.1 ∧ x' ≠ y') ∨ G.Adj x'.1 y'.1) ↔
        ((x.1 = y.1 ∧ x ≠ y) ∨ G.Adj x.1 y.1)
      rw [hx1, hy1]
      have hne : x' ≠ y' ↔ x ≠ y := by
        constructor
        · intro h hxy; apply h; rw [hxy, hy] at hx; exact Option.some.inj hx.symm
        · intro h hxy; apply h; exact e.injective (hx.trans (by rw [hxy, hy]))
      rw [hne]

/-- Repeated vertex replication preserves perfection: every clique-expansion of a finite perfect
graph is perfect. -/
theorem IsPerfect.cliqueExpand [Finite V] {G : SimpleGraph V} (hG : G.IsPerfect) (w : V → ℕ) :
    (cliqueExpand G w).IsPerfect := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ w : V → ℕ, ∑ v : V, w v = n → (BasicClasses.cliqueExpand G w).IsPerfect from
    this (∑ v : V, w v) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hsum
    by_cases hle : ∀ v : V, w v ≤ 1
    · obtain ⟨f⟩ := cliqueExpand_embedding_of_le_one G w hle
      exact f.isPerfect hG
    · push Not at hle
      obtain ⟨v₀, hv₀⟩ := hle
      have hv₀' : 2 ≤ w v₀ := hv₀
      let w' := Function.update w v₀ (w v₀ - 1)
      have hlt : ∑ v : V, w' v < n := by
        rw [← hsum]
        apply Finset.sum_lt_sum
        · intro v _
          by_cases hv : v = v₀
          · subst hv
            simp only [w', Function.update_self]
            omega
          · simp only [w', Function.update_of_ne hv, le_refl]
        · refine ⟨v₀, Finset.mem_univ v₀, ?_⟩
          simp only [w', Function.update_self]
          omega
      have hw' : (BasicClasses.cliqueExpand G w').IsPerfect := ih (∑ v : V, w' v) hlt w' rfl
      obtain ⟨e⟩ := cliqueExpand_iso_replicateVertex G w hv₀'
      exact e.toEmbedding.isPerfect (IsPerfect.replicateVertex hw' _)

/-- The independence number of a clique-expansion is at most the independence number of the
base graph. -/
lemma indepNum_cliqueExpand_le [Finite V] (G : SimpleGraph V) (w : V → ℕ) :
    (cliqueExpand G w).indepNum ≤ G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := (cliqueExpand G w).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn Sigma.fst (I : Set (Σ v : V, Fin (w v))) := by
    intro x hx y hy hxy
    by_contra hne
    exact hI.isIndepSet hx hy hne (Or.inl ⟨hxy, hne⟩)
  have hJ : G.IsIndepSet (I.image Sigma.fst : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (congrArg Sigma.fst h)
    intro hadj
    exact hI.isIndepSet hx hy hxy (Or.inr hadj)
  calc
    (cliqueExpand G w).indepNum = I.card := hI.card_eq.symm
    _ = (I.image Sigma.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.indepNum := hJ.card_le_indepNum

/-- Every clique `C` of `cliqueExpand G w` has size at most `∑ v ∈ K, w v` for some clique `K`
of `G`. -/
lemma cliqueNum_cliqueExpand_le [Finite V] (G : SimpleGraph V) (w : V → ℕ)
    {M : ℕ} (hM : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ M) :
    (cliqueExpand G w).cliqueNum ≤ M := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC⟩ := (cliqueExpand G w).exists_isNClique_cliqueNum
  let K : Finset V := C.image Sigma.fst
  have hK : G.IsClique (K : Set V) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h => huv (congrArg Sigma.fst h)
    rcases hC.isClique hx hy hxy with ⟨heq, _⟩ | hadj
    · exact (huv heq).elim
    · exact hadj
  have hsub : C ⊆ K.sigma (fun v => (Finset.univ : Finset (Fin (w v)))) := by
    intro x hx
    rw [Finset.mem_sigma]
    exact ⟨Finset.mem_image_of_mem Sigma.fst hx, Finset.mem_univ x.2⟩
  calc
    (cliqueExpand G w).cliqueNum = C.card := hC.card_eq.symm
    _ ≤ (K.sigma (fun v => (Finset.univ : Finset (Fin (w v))))).card := Finset.card_le_card hsub
    _ = ∑ v ∈ K, w v := by
      rw [Finset.card_sigma]
      simp
    _ ≤ M := hM K hK

/-- Every nonempty finite perfect graph has a clique intersecting every maximum independent
set. -/
lemma exists_clique_inter_maxIndepSets [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsPerfect) :
    ∃ K : Set V, G.IsClique K ∧
      ∀ I : Finset V, G.IsNIndepSet G.indepNum I → (K ∩ (I : Set V)).Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra h
  push Not at h
  have hchoice : ∀ K : Finset V, G.IsClique (K : Set V) →
      ∃ I : Finset V, G.IsNIndepSet G.indepNum I ∧ Disjoint K I := by
    intro K hK
    obtain ⟨I, hI, hdisj⟩ := h (K : Set V) hK
    refine ⟨I, hI, ?_⟩
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.coe_eq_empty, Finset.coe_inter]
    exact hdisj
  let 𝒞 : Finset (Finset V) := Finset.univ.filter (fun K : Finset V => G.IsClique (K : Set V))
  have hmem_𝒞 : ∀ K : Finset V, K ∈ 𝒞 ↔ G.IsClique (K : Set V) := by
    intro K
    simp [𝒞]
  have h𝒞_pos : 1 ≤ 𝒞.card := by
    have h0 : (∅ : Finset V) ∈ 𝒞 := by
      rw [hmem_𝒞]
      simp
    exact Finset.one_le_card.mpr ⟨∅, h0⟩
  let f : Finset V → Finset V := fun K =>
    if hK : G.IsClique (K : Set V) then (hchoice K hK).choose else ∅
  have hf_indep : ∀ K ∈ 𝒞, G.IsNIndepSet G.indepNum (f K) := by
    intro K hK
    have hK' : G.IsClique (K : Set V) := (hmem_𝒞 K).mp hK
    simp only [f, dite_eq_left hK']
    exact (hchoice K hK').choose_spec.1
  have hf_disj : ∀ K ∈ 𝒞, Disjoint K (f K) := by
    intro K hK
    have hK' : G.IsClique (K : Set V) := (hmem_𝒞 K).mp hK
    simp only [f, dite_eq_left hK']
    exact (hchoice K hK').choose_spec.2
  let w : V → ℕ := fun v => ∑ K ∈ 𝒞, if v ∈ f K then 1 else 0
  have hsum_w : ∑ v : V, w v = 𝒞.card * G.indepNum := by
    calc ∑ v : V, w v
        = ∑ v : V, ∑ K ∈ 𝒞, if v ∈ f K then 1 else 0 := rfl
      _ = ∑ K ∈ 𝒞, ∑ v : V, if v ∈ f K then 1 else 0 := Finset.sum_comm
      _ = ∑ K ∈ 𝒞, (f K).card := by
          refine Finset.sum_congr rfl fun K _ => ?_
          simp
      _ = ∑ K ∈ 𝒞, G.indepNum := by
          refine Finset.sum_congr rfl fun K hK => (hf_indep K hK).card_eq
      _ = 𝒞.card * G.indepNum := by
          rw [Finset.sum_const, smul_eq_mul]
  have hclique_bound : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, w v ≤ 𝒞.card - 1 := by
    intro K hK
    have hK_mem : K ∈ 𝒞 := (hmem_𝒞 K).mpr hK
    calc ∑ v ∈ K, w v
        = ∑ v ∈ K, ∑ C ∈ 𝒞, if v ∈ f C then 1 else 0 := rfl
      _ = ∑ C ∈ 𝒞, ∑ v ∈ K, if v ∈ f C then 1 else 0 := Finset.sum_comm
      _ = ∑ C ∈ 𝒞, (K ∩ f C).card := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
          simp
      _ = (K ∩ f K).card + ∑ C ∈ 𝒞.erase K, (K ∩ f C).card := by
          rw [← Finset.add_sum_erase _ _ hK_mem]
      _ = ∑ C ∈ 𝒞.erase K, (K ∩ f C).card := by
          have hzero : (K ∩ f K).card = 0 := by
            rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
            exact hf_disj K hK_mem
          omega
      _ ≤ ∑ C ∈ 𝒞.erase K, 1 := by
          refine Finset.sum_le_sum fun C hC => ?_
          have hC_mem : C ∈ 𝒞 := Finset.mem_of_mem_erase hC
          have hI : G.IsIndepSet (f C : Set V) := (hf_indep C hC_mem).isIndepSet
          rw [Finset.card_le_one]
          intro u hu v hv
          rw [Finset.mem_inter] at hu hv
          by_contra huv
          exact hI hu.2 hv.2 huv (hK hu.1 hv.1 huv)
      _ = (𝒞.erase K).card := by simp
      _ = 𝒞.card - 1 := Finset.card_erase_of_mem hK_mem
  have hω : (cliqueExpand G w).cliqueNum ≤ 𝒞.card - 1 :=
    cliqueNum_cliqueExpand_le G w hclique_bound
  have hperf : (cliqueExpand G w).IsPerfect := IsPerfect.cliqueExpand hG w
  have hcol_univ : ((cliqueExpand G w).induce Set.univ).Colorable
      ((cliqueExpand G w).induce Set.univ).cliqueNum :=
    (isPerfect_iff_forall_induce_colorable (cliqueExpand G w)).mp hperf Set.univ
  have hiso : (cliqueExpand G w).induce Set.univ ≃g cliqueExpand G w :=
    SimpleGraph.induceUnivIso (cliqueExpand G w)
  have hcol : (cliqueExpand G w).Colorable (cliqueExpand G w).cliqueNum := by
    obtain ⟨c⟩ := hcol_univ
    rw [← SimpleGraph.cliqueNum_congr hiso]
    exact ⟨c.comp hiso.symm.toHom⟩
  have hcol' : (cliqueExpand G w).Colorable (𝒞.card - 1) := hcol.mono hω
  have hcard_le : Fintype.card (Σ v : V, Fin (w v)) ≤
      (𝒞.card - 1) * (cliqueExpand G w).indepNum :=
    card_le_mul_indepNum_of_colorable hcol'
  have hcard_eq : Fintype.card (Σ v : V, Fin (w v)) = 𝒞.card * G.indepNum := by
    rw [Fintype.card_sigma]
    simpa using hsum_w
  have hα_le : (cliqueExpand G w).indepNum ≤ G.indepNum :=
    indepNum_cliqueExpand_le G w
  have hα_pos : 1 ≤ G.indepNum := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      simp [SimpleGraph.IsIndepSet]
    simpa using h1.card_le_indepNum
  have hfinal : 𝒞.card * G.indepNum ≤ (𝒞.card - 1) * G.indepNum := by
    calc 𝒞.card * G.indepNum
        = Fintype.card (Σ v : V, Fin (w v)) := hcard_eq.symm
      _ ≤ (𝒞.card - 1) * (cliqueExpand G w).indepNum := hcard_le
      _ ≤ (𝒞.card - 1) * G.indepNum := Nat.mul_le_mul_left _ hα_le
  have hmul : (𝒞.card - 1) * G.indepNum + G.indepNum = 𝒞.card * G.indepNum := by
    rw [← add_one_mul, Nat.sub_add_cancel h𝒞_pos]
  omega

/-- **Lovász's Weak Perfect Graph Theorem** (finite form): the complement of a finite perfect
graph is perfect. -/
lemma IsPerfect.compl_of_finite [Finite V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    Gᶜ.IsPerfect := by
  apply isPerfect_of_forall_induce_exists_indepSet
  intro S hS
  have : Nonempty S := hS.to_subtype
  obtain ⟨K, hK, hK_inter⟩ := exists_clique_inter_maxIndepSets (hG.induce S)
  have h_eq : Gᶜ.induce S = (G.induce S)ᶜ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp [SimpleGraph.compl_adj]
  rw [h_eq]
  refine ⟨K, ?_, ?_⟩
  · exact fun u hu v hv huv h => h.2 (hK hu hv huv)
  · intro C hC
    exact hK_inter C (by simpa using hC)

/-- **Lovász's Weak Perfect Graph Theorem**: a graph is perfect if and only if its complement
is perfect. -/
theorem isPerfect_compl_iff {G : SimpleGraph V} : Gᶜ.IsPerfect ↔ G.IsPerfect := by
  have aux : ∀ {H : SimpleGraph V}, H.IsPerfect → Hᶜ.IsPerfect := by
    intro H hH
    rw [SimpleGraph.isPerfect_iff]
    intro S hS
    have : Finite S := hS.to_subtype
    have hHS : (H.induce S).IsPerfect := (SimpleGraph.Embedding.induce S).isPerfect hH
    have hcompl : (H.induce S)ᶜ.IsPerfect := IsPerfect.compl_of_finite hHS
    have heq : Hᶜ.induce S = (H.induce S)ᶜ := by
      ext x y
      simp [Subtype.ext_iff]
    rw [heq]
    set K := (H.induce S)ᶜ
    let e : K.induce (Set.univ : Set S) ≃g K :=
      { toEquiv := Equiv.Set.univ S
        map_rel_iff' := Iff.rfl }
    have hc : (K.induce (Set.univ : Set S)).Colorable (K.induce (Set.univ : Set S)).cliqueNum :=
      (isPerfect_iff_forall_induce_colorable K).mp hcompl Set.univ
    have hcn : (K.induce (Set.univ : Set S)).cliqueNum ≤ K.cliqueNum := by
      obtain ⟨C, hC⟩ := (K.induce (Set.univ : Set S)).exists_isNClique_cliqueNum
      have hC' : K.IsClique ((C.map (Equiv.Set.univ S).toEmbedding : Finset S) : Set S) := by
        intro x hx y hy hxy
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        exact hC.1 ha hb (fun h => hxy (congrArg _ h))
      simpa [hC.2] using hC'.card_le_cliqueNum
    have hcol : K.Colorable K.cliqueNum := by
      rcases hc.mono hcn with ⟨c⟩
      exact ⟨c.comp e.symm.toHom⟩
    exact chromaticNumber_eq_cliqueNum_of_colorable hcol
  exact ⟨fun h => by simpa [compl_compl] using aux h, aux⟩

end CliqueExpansion

section BipartiteAndLineGraphs

variable {V : Type*}

/-- Every 2-colorable (bipartite) graph is perfect. -/
theorem isPerfect_of_colorable_two {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.IsPerfect := by
  classical
  intro S hS
  have : Finite S := hS.to_subtype
  set H := G.induce S
  apply chromaticNumber_eq_cliqueNum_of_colorable
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have h0 : H.Colorable 0 := ⟨⟨isEmptyElim, fun {u} => isEmptyElim u⟩⟩
    exact h0.mono (Nat.zero_le _)
  · obtain ⟨v₀⟩ := hNonempty
    by_cases hadj : ∃ u v : S, H.Adj u v
    · rcases hadj with ⟨u, v, huv⟩
      obtain ⟨c⟩ := hG
      have hH2 : H.Colorable 2 :=
        ⟨c.comp (SimpleGraph.Embedding.induce S).toHom⟩
      have hcl : H.IsClique (({u, v} : Finset S) : Set S) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact huv
        · exact huv.symm
        · exact absurd rfl hxy
      have h2 : 2 ≤ H.cliqueNum := by
        have hcard : ({u, v} : Finset S).card = 2 := Finset.card_pair huv.ne
        linarith [hcl.card_le_cliqueNum]
      exact hH2.mono h2
    · have h1c : H.Colorable 1 :=
        ⟨⟨fun _ => 0, fun {u v} huv => absurd ⟨u, v, huv⟩ hadj⟩⟩
      have hcl : H.IsClique (({v₀} : Finset S) : Set S) := by
        simp [SimpleGraph.isClique_iff]
      have h1 : 1 ≤ H.cliqueNum := by
        have hcard : ({v₀} : Finset S).card = 1 := Finset.card_singleton v₀
        linarith [hcl.card_le_cliqueNum]
      exact h1c.mono h1

/-- The complement of every 2-colorable (bipartite) graph is perfect. -/
theorem isPerfect_compl_of_colorable_two {G : SimpleGraph V} (hG : G.Colorable 2) :
    Gᶜ.IsPerfect :=
  isPerfect_compl_iff.mpr (isPerfect_of_colorable_two hG)

/-- The star of edges incident to a vertex `v` forms a clique of size `G.degree v` in the line
graph `G.lineGraph`, so `G.maxDegree ≤ G.lineGraph.cliqueNum`. -/
lemma maxDegree_le_cliqueNum_lineGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ G.lineGraph.cliqueNum := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [SimpleGraph.maxDegree]
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv]
    let f : {u // u ∈ G.neighborFinset v} → G.edgeSet :=
      fun u => ⟨s(v, u.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u.1).mp u.2)⟩
    have hf : Function.Injective f := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
      have h' : s(v, u₁) = s(v, u₂) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (((G.mem_neighborFinset _ _).mp hu₁).ne rfl)
    let S : Finset G.edgeSet := (G.neighborFinset v).attach.image f
    have hS : G.lineGraph.IsClique (S : Set G.edgeSet) := by
      intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at he₁ he₂
      rcases he₁ with ⟨u₁, hu₁, rfl⟩
      rcases he₂ with ⟨u₂, hu₂, rfl⟩
      refine ⟨hne, v, ?_, ?_⟩ <;> simp [f]
    have hcard : S.card = G.degree v := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_attach, G.card_neighborFinset_eq_degree]
    rw [← hcard]
    exact hS.card_le_cliqueNum

/-- Every finite induced subgraph of the line graph of a bipartite graph is isomorphic to the
line graph of a finite bipartite graph on `Fin n`. -/
lemma exists_bipartite_lineGraph_iso_induce {G : SimpleGraph V} (hG : G.IsBipartite)
    {S : Set G.edgeSet} (hS : S.Finite) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      H.IsBipartite ∧ Nonempty (H.lineGraph ≃g G.lineGraph.induce S) := by
  classical
  let W : Set V := ⋃ e ∈ S, {v : V | v ∈ (e : Sym2 V)}
  have hW : W.Finite := hS.biUnion fun e _ => by
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ u v =>
      have : {w : V | w ∈ s(u, v)} = {u, v} := by
        ext w
        simp [Sym2.mem_iff]
      rw [this]
      exact (Set.finite_singleton v).insert u
  let : Fintype W := hW.fintype
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let mapV : Fin (Fintype.card W) → V := fun i => (eW.symm i : V)
  have hmapV_inj : Function.Injective mapV :=
    Subtype.val_injective.comp eW.symm.injective
  let H : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => ∃ e ∈ S, (e : Sym2 V) = s(mapV i, mapV j)
      symm := ⟨fun i j ⟨e, heS, he⟩ => ⟨e, heS, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun i ⟨e, _, he⟩ => by
        have hmem : s(mapV i, mapV i) ∈ G.edgeSet := he ▸ e.2
        exact G.loopless.irrefl (mapV i) (G.mem_edgeSet.mp hmem)⟩ }
  refine ⟨Fintype.card W, H, ?_, ?_⟩
  · obtain ⟨c⟩ := hG
    refine ⟨SimpleGraph.Coloring.mk (fun i => c (mapV i)) fun {i j} hij => ?_⟩
    rcases hij with ⟨e, _, he⟩
    have hadj : G.Adj (mapV i) (mapV j) := G.mem_edgeSet.mp (he ▸ e.2)
    exact c.valid hadj
  · have hto : ∀ e' : H.edgeSet, ∃ e ∈ S, (e : Sym2 V) = Sym2.map mapV e'.1 := by
      rintro ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ i j =>
        rcases H.mem_edgeSet.mp he' with ⟨e, heS, he⟩
        exact ⟨e, heS, he⟩
    let toFun : H.edgeSet → S := fun e' =>
      let h := hto e'
      have hmem : Sym2.map mapV e'.1 ∈ G.edgeSet := by
        rcases h with ⟨e, _, he⟩
        exact he ▸ e.2
      ⟨⟨Sym2.map mapV e'.1, hmem⟩, by
        rcases h with ⟨e, heS, he⟩
        have heq : (⟨Sym2.map mapV e'.1, hmem⟩ : G.edgeSet) = e := Subtype.ext he.symm
        exact heq ▸ heS⟩
    have hinj : Function.Injective toFun := by
      intro e₁ e₂ h
      have hval : Sym2.map mapV e₁.1 = Sym2.map mapV e₂.1 :=
        congrArg (fun x : S => (x.1 : Sym2 V)) h
      exact Subtype.ext (Sym2.map.injective hmapV_inj hval)
    have hsurj : Function.Surjective toFun := by
      rintro ⟨⟨e, he⟩, heS⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huW : u ∈ W := Set.mem_biUnion heS (by simp)
        have hvW : v ∈ W := Set.mem_biUnion heS (by simp)
        let i := eW ⟨u, huW⟩
        let j := eW ⟨v, hvW⟩
        have hi : mapV i = u := by simp [mapV, i]
        have hj : mapV j = v := by simp [mapV, j]
        have hij : H.Adj i j := ⟨⟨s(u, v), he⟩, heS, by simp [hi, hj]⟩
        refine ⟨⟨s(i, j), H.mem_edgeSet.mpr hij⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        simp [toFun, hi, hj]
    refine ⟨{ toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩
    intro e₁ e₂
    simp only [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, v, hv₁, hv₂⟩
      refine ⟨fun h => hne (congrArg (fun x : S => x.1) (congrArg toFun h)), ?_⟩
      rcases Sym2.mem_map.mp hv₁ with ⟨i, hi₁, rfl⟩
      rcases Sym2.mem_map.mp hv₂ with ⟨j, hj₂, hji⟩
      exact ⟨i, hi₁, hmapV_inj hji ▸ hj₂⟩
    · rintro ⟨hne, i, hi₁, hi₂⟩
      refine ⟨fun h => hne (hinj (Subtype.ext h)), mapV i, ?_, ?_⟩
      · exact Sym2.mem_map.mpr ⟨i, hi₁, rfl⟩
      · exact Sym2.mem_map.mpr ⟨i, hi₂, rfl⟩

/-- Every line graph of a bipartite graph is perfect (via König's edge-coloring theorem). -/
theorem isPerfect_lineGraph_of_isBipartite {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.lineGraph.IsPerfect := by
  rw [SimpleGraph.isPerfect_iff]
  intro S hS
  classical
  have : Finite S := hS.to_subtype
  obtain ⟨n, H, hH, ⟨e⟩⟩ := exists_bipartite_lineGraph_iso_induce hG hS
  have hc : H.lineGraph.Colorable H.lineGraph.cliqueNum :=
    hH.colorable_lineGraph_maxDegree.mono (maxDegree_le_cliqueNum_lineGraph H)
  have hcn : H.lineGraph.cliqueNum = (G.lineGraph.induce S).cliqueNum := by
    unfold SimpleGraph.cliqueNum
    congr 1
    ext k
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C.map e.toEquiv.toEmbedding, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        exact e.map_rel_iff.mpr (hC.1 hu hv fun h => hxy (congrArg _ h))
      · rw [Finset.card_map, hC.2]
    · rintro ⟨C, hC⟩
      refine ⟨C.map e.symm.toEquiv.toEmbedding, ?_, ?_⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        exact e.symm.map_rel_iff.mpr (hC.1 hu hv fun h => hxy (congrArg _ h))
      · rw [Finset.card_map, hC.2]
  have hcol : (G.lineGraph.induce S).Colorable (G.lineGraph.induce S).cliqueNum := by
    rw [← hcn]
    obtain ⟨c⟩ := hc
    exact ⟨SimpleGraph.Coloring.mk (fun x => c (e.symm x)) fun {x y} h =>
      c.valid (e.symm.map_rel_iff.mpr h)⟩
  exact chromaticNumber_eq_cliqueNum_of_colorable hcol

/-- The complement of every line graph of a bipartite graph is perfect. -/
theorem isPerfect_compl_lineGraph_of_isBipartite {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.lineGraphᶜ.IsPerfect :=
  isPerfect_compl_iff.mpr (isPerfect_lineGraph_of_isBipartite hG)

end BipartiteAndLineGraphs

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
