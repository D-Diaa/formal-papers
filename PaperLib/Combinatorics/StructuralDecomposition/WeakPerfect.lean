module

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

/-!
# Lovász's Weak Perfect Graph Theorem under Standard Lean Axioms

This module proves Lovász's (1972) Replication Lemma and Weak Perfect Graph Theorem (`Gᶜ.IsPerfect
↔ G.IsPerfect`) directly on canonical `SimpleGraph` carriers over arbitrary (possibly infinite)
vertex types under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without
invoking `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` or any `@[megatheorem_corollary]`
declaration.

1. **Vertex-weight replication (`lem:sd_replication`)**:
   - `PaperLib.SimpleGraph.IsPerfect.weightReplication`: false-twin vertex-weight replication
     `(weightReplication G) w` preserves Berge perfection (`IsPerfect`) for arbitrary vertex types
     `V : Type*` and arbitrary weight functions `w : V → ℕ`.
   - `PaperLib.SimpleGraph.IsPerfect.compl_weightReplication_compl`: true-twin (clique)
     vertex-weight
     replication `((weightReplication Gᶜ) w)ᶜ` preserves `IsPerfect`, proved by single-vertex
     true-twin duplication (`dupTrueTwin`) and induction on `∑ v, w v`.
2. **Lovász's Weak Perfect Graph Theorem (`thm:sd_wpgt`)**:
   - `PaperLib.SimpleGraph.weakPerfectGraphTheorem`: if `G : SimpleGraph V` is perfect
     (`G.IsPerfect`), then
     its complement `Gᶜ` is perfect (`Gᶜ.IsPerfect`), proved by finite induction on induced vertex
     cardinality using `IsPerfect.compl_weightReplication_compl` and the size-product inequality
     `IsPerfect.satisfiesLovaszSizeProduct` (`|V(H)| ≤ α(H) · ω(H)`).
   - `PaperLib.SimpleGraph.isPerfect_compl_iff_weak`: `Gᶜ.IsPerfect ↔ G.IsPerfect` on arbitrary
     vertex
     types.
3. **Independence–clique-cover duality (`cor:sd_alpha_theta`)**:
   - `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber`,
     `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber`, and
     `PaperLib.SimpleGraph.IsPerfect.exists_isCliquePartition_indepNum`: for every finite
     perfect graph `G`,
     `α(G) = θ(G)` and `V` admits a partition into `G.indepNum` cliques of `G`.
4. **Concrete witnesses (`prop:sd_wpgt_witnesses`)**:
   - `PaperLib.SimpleGraph.weakPerfectGraphTheorem_top`,
     `PaperLib.SimpleGraph.weakPerfectGraphTheorem_bot`,
     `PaperLib.SimpleGraph.isPerfect_compl_of_isChordal`,
     `PaperLib.SimpleGraph.isPerfect_compl_diamondGraph`,
     `PaperLib.SimpleGraph.isPerfect_compl_cycleGraph_four`, and the negative witness
     `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_five`.

## Main declarations

- `PaperLib.SimpleGraph.IsPerfect.weightReplication`,
  `PaperLib.SimpleGraph.IsPerfect.compl_weightReplication_compl`
- `PaperLib.SimpleGraph.weakPerfectGraphTheorem`, `PaperLib.SimpleGraph.isPerfect_compl_iff_weak`
- `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber`,
  `PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber`,
  `PaperLib.SimpleGraph.IsPerfect.exists_isCliquePartition_indepNum`
- `PaperLib.SimpleGraph.weakPerfectGraphTheorem_top`,
  `PaperLib.SimpleGraph.weakPerfectGraphTheorem_bot`,
  `PaperLib.SimpleGraph.isPerfect_compl_of_isChordal`,
  `PaperLib.SimpleGraph.isPerfect_compl_diamondGraph`,
  `PaperLib.SimpleGraph.isPerfect_compl_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_five`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ReplicationLemma

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have huniv := hG (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso G), cliqueNum_congr (induceUnivIso G)] at huniv

/-- **False-twin vertex-weight replication lemma**: if `G : SimpleGraph V` is Berge-perfect on an
arbitrary (possibly infinite) vertex type `V`, then for every weight function `w : V → ℕ`, the
false-twin replicated graph `(weightReplication G) w` is Berge-perfect. -/
theorem IsPerfect.weightReplication {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect)
    (w : V → ℕ) : (PaperLib.SimpleGraph.weightReplication G w).IsPerfect := by
  intro S hS
  let T : Set V := Sigma.fst '' S
  have hT : T.Finite := hS.image Sigma.fst
  have hrep : ∀ u : T, ∃ p : S, p.1.1 = u.1 := fun ⟨_, p, hp, hpu⟩ ↦ ⟨⟨p, hp⟩, hpu⟩
  choose rep hrep_eq using hrep
  have hrep_inj : Function.Injective rep := fun {u₁ u₂} h ↦ Subtype.ext <|
    (hrep_eq u₁).symm.trans ((congrArg (fun p : S ↦ p.1.1) h).trans (hrep_eq u₂))
  let emb : G.induce T ↪g (PaperLib.SimpleGraph.weightReplication G w).induce S :=
    { toFun := rep
      inj' := hrep_inj
      map_rel_iff' := fun {u₁ u₂} ↦ by
        change ((PaperLib.SimpleGraph.weightReplication G w).induce S).Adj (rep u₁) (rep u₂) ↔
          (G.induce T).Adj u₁ u₂
        simp only [induce_adj, weightReplication_adj]
        rw [hrep_eq u₁, hrep_eq u₂] }
  let proj : (PaperLib.SimpleGraph.weightReplication G w).induce S →g G.induce T :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
      map_rel' := fun {_ _} h ↦ h }
  have : Finite S := hS.to_subtype
  have hcl : (G.induce T).cliqueNum ≤
      ((PaperLib.SimpleGraph.weightReplication G w).induce S).cliqueNum := by
    obtain ⟨K, hK⟩ := (G.induce T).exists_isNClique_cliqueNum
    have hKs : ((PaperLib.SimpleGraph.weightReplication G w).induce S).IsClique
        ((K.map emb.toEmbedding : Finset S) : Set S) := by
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact emb.map_adj_iff.mpr (hK.isClique ha hb (emb.injective.ne_iff.mp hne))
    simpa [hK.card_eq] using hKs.card_le_cliqueNum
  have hch_le : ((PaperLib.SimpleGraph.weightReplication G w).induce S).chromaticNumber ≤
      (G.induce T).chromaticNumber := chromaticNumber_mono_of_hom proj
  have hcl_le_ch :=
    ((PaperLib.SimpleGraph.weightReplication G w).induce S).cliqueNum_le_chromaticNumber
  have hT_eq : (G.induce T).chromaticNumber = (G.induce T).cliqueNum := hG hT
  exact le_antisymm (hch_le.trans (hT_eq ▸ Nat.cast_le.mpr hcl)) hcl_le_ch

private def dupTrueTwin {V : Type*} (G : SimpleGraph V) (v₀ : V) : SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some u => u = v₀ ∨ G.Adj v₀ u
    | some u, none => u = v₀ ∨ G.Adj u v₀
    | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h.imp id Adj.symm
    · exact h.imp id Adj.symm
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact h
    · exact G.loopless.irrefl _ h⟩

private lemma dupTrueTwin_adj_some_some {V : Type*} {G : SimpleGraph V} {v₀ u v : V} :
    (dupTrueTwin G v₀).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

private lemma dupTrueTwin_adj_none_some {V : Type*} {G : SimpleGraph V} {v₀ u : V} :
    (dupTrueTwin G v₀).Adj none (some u) ↔ u = v₀ ∨ G.Adj v₀ u := Iff.rfl

private lemma dupTrueTwin_adj_some_none {V : Type*} {G : SimpleGraph V} {v₀ u : V} :
    (dupTrueTwin G v₀).Adj (some u) none ↔ u = v₀ ∨ G.Adj u v₀ := Iff.rfl

private lemma not_dupTrueTwin_adj_none_none {V : Type*} {G : SimpleGraph V} {v₀ : V} :
    ¬ (dupTrueTwin G v₀).Adj none none := fun h ↦ h

private lemma chromaticNumber_eq_cliqueNum_dupTrueTwin {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsPerfect) (v₀ : V) :
    (dupTrueTwin G v₀).chromaticNumber = (dupTrueTwin G v₀).cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := dupTrueTwin G v₀
  let ω := G.cliqueNum
  have hcol : G.Colorable ω :=
    chromaticNumber_le_iff_colorable.mp (chromaticNumber_eq_cliqueNum_of_isPerfect hG).le
  obtain ⟨c⟩ := hcol
  by_cases hex : ∃ K : Finset V, G.IsNClique ω K ∧ v₀ ∈ K
  · obtain ⟨K, hK, hv₀⟩ := hex
    let K' : Finset (Option V) := insert none (K.image some)
    have hK'cl : G'.IsClique (K' : Set (Option V)) := by
      rw [Finset.coe_insert, Finset.coe_image, isClique_insert_of_notMem (by simp)]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        exact dupTrueTwin_adj_some_some.mpr (hK.isClique hu hv fun h ↦ huv (congrArg some h))
      · rintro _ ⟨u, hu, rfl⟩
        by_cases huv₀ : u = v₀
        · exact dupTrueTwin_adj_none_some.mpr (Or.inl huv₀)
        · exact dupTrueTwin_adj_none_some.mpr (Or.inr (hK.isClique hv₀ hu (Ne.symm huv₀)))
    have hK'card : K'.card = ω + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective K (Option.some_injective V), hK.card_eq]
    have hle_cl : ω + 1 ≤ G'.cliqueNum := by
      simpa [hK'card] using hK'cl.card_le_cliqueNum
    have hcol' : G'.Colorable (ω + 1) := by
      refine ⟨Coloring.mk (fun x ↦ match x with
        | none => Fin.last ω
        | some v => (c v).castSucc) ?_⟩
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim (not_dupTrueTwin_adj_none_none hxy)
        | some v => exact (Fin.castSucc_lt_last _).ne'
      | some u =>
        cases y with
        | none => exact (Fin.castSucc_lt_last _).ne
        | some v => exact (Fin.castSucc_injective ω).ne (c.valid (dupTrueTwin_adj_some_some.mp hxy))
    exact le_antisymm
      (hcol'.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cl))
      G'.cliqueNum_le_chromaticNumber
  · have hne : Nonempty V := ⟨v₀⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ω = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero G.cliqueNum_ne_zero_of_finite
    let A : Set V := {u : V | c u = c v₀ ∧ u ≠ v₀}
    have hA_ind : G.IsIndepSet A := by
      intro u hu v hv _ hadj
      exact c.valid hadj (hu.1.trans hv.1.symm)
    have hcl_Ac : (G.induce Aᶜ).cliqueNum ≤ m := by
      by_contra! hgt
      obtain ⟨K₀, hK₀⟩ := (G.induce Aᶜ).exists_isNClique_cliqueNum
      have hle_ω : (G.induce Aᶜ).cliqueNum ≤ ω := G.cliqueNum_induce_le Aᶜ
      have hcard_ω : (G.induce Aᶜ).cliqueNum = ω := by omega
      let K : Finset V := K₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hK : G.IsNClique ω K := (isNClique_induce_iff Aᶜ K₀ ω).mp (hcard_ω ▸ hK₀)
      have hsurj := c.surjOn_of_card_le_isClique hK.isClique (by simp [hK.card_eq])
        (Set.mem_univ (c v₀))
      obtain ⟨u, huK, hcu⟩ := hsurj
      have huv₀ : u ≠ v₀ := fun heq ↦ hex ⟨K, hK, heq ▸ huK⟩
      have huA : u ∈ A := ⟨hcu, huv₀⟩
      obtain ⟨⟨w, hw⟩, _, hwu⟩ := Finset.mem_map.mp huK
      have hwu' : w = u := hwu
      exact hw (hwu' ▸ huA)
    have hAc_ch : (G.induce Aᶜ).chromaticNumber ≤ m := by
      rw [chromaticNumber_eq_cliqueNum_of_isPerfect (hG.induce Aᶜ)]
      exact Nat.cast_le.mpr hcl_Ac
    obtain ⟨c'⟩ := chromaticNumber_le_iff_colorable.mp hAc_ch
    have hcol' : G'.Colorable ω := by
      rw [hm]
      refine ⟨Coloring.mk (fun x ↦ match x with
        | none => Fin.last m
        | some u => if hu : u ∈ A then Fin.last m else (c' ⟨u, hu⟩).castSucc) ?_⟩
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim (not_dupTrueTwin_adj_none_none hxy)
        | some v =>
          have hvA : v ∉ A := by
            rintro ⟨hcv, hne_v⟩
            rcases dupTrueTwin_adj_none_some.mp hxy with rfl | hadj
            · exact hne_v rfl
            · exact c.valid hadj hcv.symm
          simp only [hvA, ↓reduceDIte]
          exact (Fin.castSucc_lt_last _).ne'
      | some u =>
        cases y with
        | none =>
          have huA : u ∉ A := by
            rintro ⟨hcu, hne_u⟩
            rcases dupTrueTwin_adj_some_none.mp hxy with rfl | hadj
            · exact hne_u rfl
            · exact c.valid hadj hcu
          simp only [huA, ↓reduceDIte]
          exact (Fin.castSucc_lt_last _).ne
        | some v =>
          have hadj : G.Adj u v := dupTrueTwin_adj_some_some.mp hxy
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · exact False.elim (hA_ind hu hv (G.ne_of_adj hadj) hadj)
          · simp only [hu, hv, ↓reduceDIte]
            exact (Fin.castSucc_lt_last _).ne'
          · simp only [hu, hv, ↓reduceDIte]
            exact (Fin.castSucc_lt_last _).ne
          · simp only [hu, hv, ↓reduceDIte]
            exact (Fin.castSucc_injective m).ne (c'.valid hadj)
    have hle_cl : ω ≤ G'.cliqueNum := by
      obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
      have hK' : G'.IsClique ((K.map ⟨some, Option.some_injective V⟩ : Finset (Option V)) :
          Set (Option V)) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact dupTrueTwin_adj_some_some.mpr (hK.isClique ha hb fun h ↦ hab (congrArg some h))
      simpa [hK.card_eq] using hK'.card_le_cliqueNum
    exact le_antisymm
      (hcol'.chromaticNumber_le.trans (Nat.cast_le.mpr hle_cl))
      G'.cliqueNum_le_chromaticNumber

private lemma isPerfect_dupTrueTwin {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect)
    (v₀ : V) : (dupTrueTwin G v₀).IsPerfect := by
  classical
  intro S hS
  have : Finite S := hS.to_subtype
  by_cases hnone : none ∈ S
  · by_cases hv₀ : some v₀ ∈ S
    · let T : Set V := {v : V | some v ∈ S}
      have hT : T.Finite := hS.preimage (Option.some_injective V).injOn
      have : Finite T := hT.to_subtype
      let e : (dupTrueTwin G v₀).induce S ≃g dupTrueTwin (G.induce T) ⟨v₀, hv₀⟩ :=
        { toFun := fun x ↦ match hx : x.1 with
            | none => none
            | some v => some ⟨v, by simp [T, ← hx]⟩
          invFun := fun y ↦ match y with
            | none => ⟨none, hnone⟩
            | some ⟨v, hv⟩ => ⟨some v, hv⟩
          left_inv := fun ⟨x, hx⟩ ↦ by cases x <;> rfl
          right_inv := fun y ↦ by cases y <;> rfl
          map_rel_iff' := fun {x y} ↦ by
            rcases x with ⟨_ | u, hu⟩ <;> rcases y with ⟨_ | v, hv⟩
            · exact iff_of_false not_dupTrueTwin_adj_none_none
                (@not_dupTrueTwin_adj_none_none _ (G.induce T) ⟨v₀, hv₀⟩)
            · simp [dupTrueTwin_adj_none_some, Subtype.ext_iff]
            · simp [dupTrueTwin_adj_some_none, Subtype.ext_iff]
            · simp [dupTrueTwin_adj_some_some] }
      rw [chromaticNumber_congr e, cliqueNum_congr e]
      exact chromaticNumber_eq_cliqueNum_dupTrueTwin (hG.induce T) ⟨v₀, hv₀⟩
    · let f : S → V := fun x ↦ Option.elim x.1 v₀ id
      have hf_inj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦ Subtype.ext <| by
        cases x <;> cases y <;> simp only [f, Option.elim, id_eq] at h
        · rfl
        · exact False.elim (hv₀ (h ▸ hy))
        · exact False.elim (hv₀ (h.symm ▸ hx))
        · exact congrArg some h
      let emb : (dupTrueTwin G v₀).induce S ↪g G :=
        { toFun := f
          inj' := hf_inj
          map_rel_iff' := fun {x y} ↦ by
            change G.Adj (f x) (f y) ↔ _
            rcases x with ⟨_ | u, hu⟩ <;> rcases y with ⟨_ | v, hv⟩
            · exact iff_of_false (G.loopless.irrefl _)
                (@not_dupTrueTwin_adj_none_none _ G v₀)
            · have hne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hv)
              simp [f, dupTrueTwin_adj_none_some, hne]
            · have hne : u ≠ v₀ := fun h ↦ hv₀ (h ▸ hu)
              simp [f, dupTrueTwin_adj_some_none, hne]
            · simp [f, dupTrueTwin_adj_some_some] }
      have hperf := (emb.isPerfect hG) (Set.toFinite Set.univ)
      rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _)] at hperf
  · let f : S → V := fun x ↦ Option.elim x.1 v₀ id
    have hf_inj : Function.Injective f := fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦ Subtype.ext <| by
      cases x with
      | none => exact False.elim (hnone hx)
      | some u =>
        cases y with
        | none => exact False.elim (hnone hy)
        | some v =>
          simp only [f, Option.elim, id_eq] at h
          exact congrArg some h
    let emb : (dupTrueTwin G v₀).induce S ↪g G :=
      { toFun := f
        inj' := hf_inj
        map_rel_iff' := fun {x y} ↦ by
          change G.Adj (f x) (f y) ↔ _
          rcases x with ⟨_ | u, hu⟩
          · exact False.elim (hnone hu)
          · rcases y with ⟨_ | v, hv⟩
            · exact False.elim (hnone hv)
            · simp [f, dupTrueTwin_adj_some_some] }
    have hperf := (emb.isPerfect hG) (Set.toFinite Set.univ)
    rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _)] at hperf

private def finSuccEquivOptionFin (k : ℕ) : Fin (k + 1) ≃ Option (Fin k) where
  toFun i := if h : i.val < k then some ⟨i.val, h⟩ else none
  invFun
    | none => ⟨k, Nat.lt_succ_self k⟩
    | some j => ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  left_inv i := by
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt := i.isLt
      exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    cases x with
    | none => simp
    | some j => simp [j.isLt]

private lemma compl_weightReplication_compl_adj {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {p q : (v : V) × Fin (w v)} :
    (((weightReplication Gᶜ) w)ᶜ).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1) := by
  by_cases h : p.1 = q.1
  · simp [compl_adj, weightReplication_adj, h]
  · simp [compl_adj, weightReplication_adj, h]

private lemma isPerfect_compl_weightReplication_compl_step {U : Type*} [DecidableEq U]
    {H : SimpleGraph U} {w : U → ℕ} {v₀ : U} (hv₀ : 1 < w v₀)
    (ih_perf : (((weightReplication Hᶜ) (Function.update w v₀ (w v₀ - 1)))ᶜ).IsPerfect) :
    (((weightReplication Hᶜ) w)ᶜ).IsPerfect := by
  let w' : U → ℕ := Function.update w v₀ (w v₀ - 1)
  have hw'_pos : 0 < w' v₀ := by simp only [w', Function.update_self]; omega
  let p₀ : (u : U) × Fin (w' u) := ⟨v₀, ⟨0, hw'_pos⟩⟩
  let H' := ((weightReplication Hᶜ) w')ᶜ
  have hw_eq : w v₀ = w' v₀ + 1 := by simp only [w', Function.update_self]; omega
  let toFun : (u : U) × Fin (w u) → Option ((u : U) × Fin (w' u)) := fun p ↦
    if h : p.1 = v₀ then
      match finSuccEquivOptionFin (w' v₀) (Fin.cast (by rw [h, hw_eq]) p.2) with
      | none => none
      | some j => some ⟨v₀, j⟩
    else
      some ⟨p.1, Fin.cast (by simp [w', h]) p.2⟩
  let invFun : Option ((u : U) × Fin (w' u)) → (u : U) × Fin (w u)
    | none => ⟨v₀, Fin.cast hw_eq.symm ((finSuccEquivOptionFin (w' v₀)).symm none)⟩
    | some q =>
      if h : q.1 = v₀ then
        ⟨v₀, Fin.cast hw_eq.symm
          ((finSuccEquivOptionFin (w' v₀)).symm (some (Fin.cast (by rw [h]) q.2)))⟩
      else
        ⟨q.1, Fin.cast (by simp [w', h]) q.2⟩
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    rcases p with ⟨u, i⟩
    by_cases h : u = v₀
    · subst h
      simp only [toFun, ↓reduceDIte]
      cases hcase : finSuccEquivOptionFin (w' u) (Fin.cast hw_eq i) with
      | none =>
        dsimp only [invFun]
        rw [← hcase, Equiv.symm_apply_apply]
        rfl
      | some j =>
        dsimp only [invFun]
        simp only [↓reduceDIte]
        refine Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ?_)
        have hinv := congrArg Fin.val
          ((finSuccEquivOptionFin (w' u)).symm_apply_apply (Fin.cast hw_eq i))
        rw [hcase] at hinv
        simpa using hinv
    · simp [toFun, invFun, h]
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    cases x with
    | none =>
      simp only [invFun, toFun, ↓reduceDIte]
      have hcast : Fin.cast hw_eq
          (Fin.cast hw_eq.symm ((finSuccEquivOptionFin (w' v₀)).symm none)) =
          (finSuccEquivOptionFin (w' v₀)).symm none := by simp
      rw [hcast, Equiv.apply_symm_apply]
    | some q =>
      rcases q with ⟨u, j⟩
      by_cases h : u = v₀
      · subst h
        simp only [invFun, ↓reduceDIte, toFun]
        have hcast : Fin.cast hw_eq (Fin.cast hw_eq.symm
            ((finSuccEquivOptionFin (w' u)).symm (some (Fin.cast rfl j)))) =
            (finSuccEquivOptionFin (w' u)).symm (some j) := by simp
        rw [hcast, Equiv.apply_symm_apply]
      · simp [invFun, toFun, h]
  let eEquiv : ((u : U) × Fin (w u)) ≃ Option ((u : U) × Fin (w' u)) :=
    ⟨toFun, invFun, hleft, hright⟩
  let fstVal : Option ((u : U) × Fin (w' u)) → U
    | none => v₀
    | some q => q.1
  have hfst : ∀ p, fstVal (toFun p) = p.1 := fun p ↦ by
    rcases p with ⟨u, i⟩
    by_cases h : u = v₀
    · subst h
      simp only [toFun, ↓reduceDIte]
      cases finSuccEquivOptionFin (w' u) (Fin.cast hw_eq i) <;> rfl
    · simp [toFun, h, fstVal]
  have hadj_dup : ∀ x y : Option ((u : U) × Fin (w' u)),
      (dupTrueTwin H' p₀).Adj x y ↔
        x ≠ y ∧ (fstVal x = fstVal y ∨ H.Adj (fstVal x) (fstVal y)) := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none =>
        exact iff_of_false not_dupTrueTwin_adj_none_none (fun h ↦ h.1 rfl)
      | some q =>
        rw [dupTrueTwin_adj_none_some]
        constructor
        · rintro (rfl | hadj)
          · exact ⟨by simp, Or.inl rfl⟩
          · rw [compl_weightReplication_compl_adj] at hadj
            exact ⟨by simp, hadj.2⟩
        · rintro ⟨_, hq⟩
          by_cases hqp : q = p₀
          · exact Or.inl hqp
          · exact Or.inr (compl_weightReplication_compl_adj.mpr ⟨Ne.symm hqp, hq⟩)
    | some p =>
      cases y with
      | none =>
        rw [dupTrueTwin_adj_some_none]
        constructor
        · rintro (rfl | hadj)
          · exact ⟨by simp, Or.inl rfl⟩
          · rw [compl_weightReplication_compl_adj] at hadj
            exact ⟨by simp, hadj.2⟩
        · rintro ⟨_, hp⟩
          by_cases hqp : p = p₀
          · exact Or.inl hqp
          · exact Or.inr (compl_weightReplication_compl_adj.mpr ⟨hqp, hp⟩)
      | some q =>
        rw [dupTrueTwin_adj_some_some, compl_weightReplication_compl_adj]
        simp [fstVal]
  let iso : ((weightReplication Hᶜ) w)ᶜ ≃g dupTrueTwin H' p₀ :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {p q} ↦ by
        have hne_to : toFun p ≠ toFun q ↔ p ≠ q := eEquiv.injective.ne_iff
        change (dupTrueTwin H' p₀).Adj (toFun p) (toFun q) ↔ _
        rw [hadj_dup, compl_weightReplication_compl_adj, hne_to, hfst p, hfst q] }
  exact (iso.isPerfect_iff).mpr (isPerfect_dupTrueTwin ih_perf p₀)

private lemma isPerfect_compl_weightReplication_compl_of_finite_aux :
    ∀ (n : ℕ) {U : Type*} [Fintype U] {H : SimpleGraph U},
      H.IsPerfect → ∀ (w : U → ℕ), ∑ u : U, w u = n → (((weightReplication Hᶜ) w)ᶜ).IsPerfect
  | 0, U, _, H, hH, w, hw => by
    have h0 : ∀ u : U, w u = 0 := fun u ↦ by
      have hle : w u ≤ ∑ x : U, w x :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      omega
    have hempty : IsEmpty ((u : U) × Fin (w u)) :=
      ⟨fun p ↦ Fin.elim0 (Fin.cast (h0 p.1) p.2)⟩
    intro S _
    have : IsEmpty S := Subtype.isEmpty_of_false fun p _ ↦ hempty.false p
    rw [chromaticNumber_eq_zero_of_isEmpty, cliqueNum_of_isEmpty, Nat.cast_zero]
  | n + 1, U, _, H, hH, w, hw => by
    classical
    by_cases hw_le : ∀ u : U, w u ≤ 1
    · have hinj : Function.Injective (Sigma.fst : (u : U) × Fin (w u) → U) := by
        intro p q hpq
        have hsub : Subsingleton (Fin (w p.1)) := by
          rw [Fin.subsingleton_iff_le_one]
          exact hw_le p.1
        rcases p with ⟨u, i⟩
        rcases q with ⟨v, j⟩
        dsimp only at hpq
        subst hpq
        exact congrArg (Sigma.mk u) (Subsingleton.elim i j)
      let emb : ((weightReplication Hᶜ) w)ᶜ ↪g H :=
        { toFun := Sigma.fst
          inj' := hinj
          map_rel_iff' := fun {p q} ↦ by
            rw [compl_weightReplication_compl_adj, ← hinj.ne_iff]
            refine ⟨fun h ↦ ⟨H.ne_of_adj h, Or.inr h⟩, ?_⟩
            rintro ⟨hne, hpq | hadj⟩
            · exact False.elim (hne hpq)
            · exact hadj }
      exact emb.isPerfect hH
    · push Not at hw_le
      obtain ⟨v₀, hv₀⟩ := hw_le
      let w' : U → ℕ := Function.update w v₀ (w v₀ - 1)
      have hw'_sum : ∑ u : U, w' u = n := by
        have hsum := Finset.add_sum_erase (Finset.univ : Finset U) w' (Finset.mem_univ v₀)
        have hsum_w := Finset.add_sum_erase (Finset.univ : Finset U) w (Finset.mem_univ v₀)
        have herase : ∑ u ∈ Finset.univ.erase v₀, w' u = ∑ u ∈ Finset.univ.erase v₀, w u :=
          Finset.sum_congr rfl fun u hu ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
        have hv₀' : w' v₀ = w v₀ - 1 := Function.update_self v₀ _ w
        omega
      have ih_perf : (((weightReplication Hᶜ) w')ᶜ).IsPerfect :=
        isPerfect_compl_weightReplication_compl_of_finite_aux n hH w' hw'_sum
      exact isPerfect_compl_weightReplication_compl_step hv₀ ih_perf

/-- **Lovász's true-twin (clique) vertex-weight replication lemma**: if `G : SimpleGraph V` is
Berge-perfect on an arbitrary (possibly infinite) vertex type `V`, then for every weight function
`w : V → ℕ`, the clique-replicated graph `((weightReplication Gᶜ) w)ᶜ` is Berge-perfect. -/
theorem IsPerfect.compl_weightReplication_compl {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect)
    (w : V → ℕ) : ((PaperLib.SimpleGraph.weightReplication Gᶜ w)ᶜ).IsPerfect := by
  classical
  intro S hS
  have : Finite S := hS.to_subtype
  let T : Set V := Sigma.fst '' S
  have hT : T.Finite := hS.image Sigma.fst
  let _ : Fintype T := hT.fintype
  let H := G.induce T
  let wT : T → ℕ := fun t ↦ w t.1
  let toT : S → (t : T) × Fin (wT t) := fun p ↦ ⟨⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, p.1.2⟩
  have htoT_inj : Function.Injective toT := fun ⟨⟨u₁, i₁⟩, _⟩ ⟨⟨u₂, i₂⟩, _⟩ heq ↦ by
    have hu : u₁ = u₂ := congrArg (fun q : (t : T) × Fin (wT t) ↦ q.1.1) heq
    subst hu
    have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
    subst hi
    rfl
  let emb : ((PaperLib.SimpleGraph.weightReplication Gᶜ w)ᶜ).induce S ↪g
      (PaperLib.SimpleGraph.weightReplication Hᶜ wT)ᶜ :=
    { toFun := toT
      inj' := htoT_inj
      map_rel_iff' := fun {p q} ↦ by
        change (PaperLib.SimpleGraph.weightReplication Hᶜ wT)ᶜ.Adj (toT p) (toT q) ↔
          ((PaperLib.SimpleGraph.weightReplication Gᶜ w)ᶜ.induce S).Adj p q
        have h1 := compl_weightReplication_compl_adj (G := H) (w := wT) (p := toT p) (q := toT q)
        have h2 := compl_weightReplication_compl_adj (G := G) (w := w) (p := p.1) (q := q.1)
        simp only [induce_adj, H] at h1 ⊢
        rw [h1, h2, htoT_inj.ne_iff]
        simp [toT, Subtype.ext_iff] }
  have hT_perf : ((PaperLib.SimpleGraph.weightReplication Hᶜ wT)ᶜ).IsPerfect :=
    isPerfect_compl_weightReplication_compl_of_finite_aux (∑ t : T, wT t) (hG.induce T) wT rfl
  have hS_perf := (emb.isPerfect hT_perf) (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _)] at hS_perf

end ReplicationLemma

section WeakPerfectGraphTheorem

private lemma exists_isNIndepSet_disjoint_of_not_colorable {W : Type*} [Fintype W]
    {H : SimpleGraph W}
    (hih : ∀ (U : Set W) [Fintype U], Fintype.card U < Fintype.card W →
      (H.induce U).IsPerfect → (H.induce U)ᶜ.chromaticNumber = (H.induce U)ᶜ.cliqueNum)
    (hH : H.IsPerfect) (hncol : ¬ Hᶜ.Colorable H.indepNum)
    {K : Finset W} (hK : H.IsClique (K : Set W)) (hKne : K.Nonempty) :
    ∃ I : Finset W, H.IsNIndepSet H.indepNum I ∧ Disjoint I K := by
  classical
  let U : Set W := (K : Set W)ᶜ
  have hcardU : Fintype.card U < Fintype.card W := by
    obtain ⟨k₀, hk₀⟩ := hKne
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (by simpa [U] using hk₀)
  have hU_eq := hih U hcardU (hH.induce U)
  let β := (H.induce U).indepNum
  have hU_col : (Hᶜ.induce U).Colorable β := by
    rw [← compl_induce, ← chromaticNumber_le_iff_colorable, hU_eq, cliqueNum_compl]
  have hβα : H.indepNum ≤ β := by
    by_contra hlt
    have hK_col : (Hᶜ.induce (K : Set W)).Colorable 1 := by
      rw [colorable_one_iff]
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, compl_adj, bot_adj, iff_false, not_and, not_not]
      intro huv
      exact hK hu hv huv
    have hbig : Hᶜ.Colorable (β + 1) :=
      colorable_add_of_union_eq_univ (Set.compl_union_self (K : Set W)) hU_col hK_col
    exact hncol (hbig.mono (by omega))
  obtain ⟨I₀, hI₀⟩ := (H.induce U).exists_isNIndepSet_indepNum
  let I₁ : Finset W := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hI₁_ind : H.IsIndepSet (I₁ : Set W) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne_ab
    exact hI₀.isIndepSet ha hb (Subtype.coe_ne_coe.mp hne_ab)
  have hI₁_card : H.indepNum ≤ I₁.card := by
    rw [Finset.card_map, hI₀.card_eq]
    exact hβα
  obtain ⟨I, hII₁, hI_card⟩ := Finset.exists_subset_card_eq hI₁_card
  refine ⟨I, ⟨hI₁_ind.mono (Finset.coe_subset.mpr hII₁), hI_card⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro v hvI hvK
  have hvI₁ := hII₁ hvI
  rw [Finset.mem_map] at hvI₁
  obtain ⟨⟨w, hw⟩, _, rfl⟩ := hvI₁
  exact hw hvK

private lemma indepNum_compl_weightReplication_compl_le {W : Type*} [Finite W]
    (H : SimpleGraph W) (w : W → ℕ) :
    (((weightReplication Hᶜ) w)ᶜ).indepNum ≤ H.indepNum := by
  classical
  obtain ⟨S, hS⟩ := (((weightReplication Hᶜ) w)ᶜ).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn Sigma.fst (S : Set ((v : W) × Fin (w v))) := by
    intro p hp q hq hpq
    by_contra hne_pq
    exact hS.isIndepSet hp hq hne_pq
      (compl_weightReplication_compl_adj.mpr ⟨hne_pq, Or.inl hpq⟩)
  let I : Finset W := S.image Sigma.fst
  have hI_ind : H.IsIndepSet (I : Set W) := by
    intro u hu v hv huv hadj
    simp only [I, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
    obtain ⟨p, hp, rfl⟩ := hu
    obtain ⟨q, hq, rfl⟩ := hv
    have hpq : p ≠ q := fun h ↦ huv (congrArg Sigma.fst h)
    exact hS.isIndepSet hp hq hpq (compl_weightReplication_compl_adj.mpr ⟨hpq, Or.inr hadj⟩)
  have hle := hI_ind.card_le_indepNum
  rwa [Finset.card_image_of_injOn hinj, hS.card_eq] at hle

private lemma cliqueNum_compl_weightReplication_compl_le_of_sum_le {W : Type*}
    {H : SimpleGraph W} {w : W → ℕ} {m : ℕ}
    (hsum : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty → ∑ v ∈ K, w v ≤ m) :
    (((weightReplication Hᶜ) w)ᶜ).cliqueNum ≤ m := by
  classical
  obtain ⟨C, hC⟩ := (((weightReplication Hᶜ) w)ᶜ).exists_isNClique_cliqueNum
  let K : Finset W := C.image Sigma.fst
  by_cases hKne : K.Nonempty
  · have hK : H.IsClique (K : Set W) := by
      intro u hu v hv huv
      simp only [K, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨p, hp, rfl⟩ := hu
      obtain ⟨q, hq, rfl⟩ := hv
      have hpq : p ≠ q := fun h ↦ huv (congrArg Sigma.fst h)
      rcases compl_weightReplication_compl_adj.mp (hC.isClique hp hq hpq) with
        ⟨_, heq | hadj⟩
      · exact False.elim (huv heq)
      · exact hadj
    have hsub : C ⊆ K.sigma fun v ↦ (Finset.univ : Finset (Fin (w v))) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem Sigma.fst hp, Finset.mem_univ _⟩
    have hcard_C : C.card ≤ ∑ v ∈ K, w v := by
      calc
        C.card ≤ (K.sigma fun v ↦ (Finset.univ : Finset (Fin (w v)))).card :=
          Finset.card_le_card hsub
        _ = ∑ v ∈ K, w v := by simp [Finset.card_sigma]
    rw [← hC.card_eq]
    exact hcard_C.trans (hsum K hK hKne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hKne
    have hC0 : C = ∅ := Finset.image_eq_empty.mp hKne
    rw [← hC.card_eq, hC0, Finset.card_empty]
    exact Nat.zero_le _

private lemma compl_chromaticNumber_eq_cliqueNum_of_isPerfect :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsPerfect → Hᶜ.chromaticNumber = Hᶜ.cliqueNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro W _ H hcard hH
    by_cases hempty : IsEmpty W
    · rw [chromaticNumber_eq_zero_of_isEmpty, Hᶜ.cliqueNum_of_isEmpty, Nat.cast_zero]
    · have hne : Nonempty W := not_isEmpty_iff.mp hempty
      let α := H.indepNum
      have hα_pos : 0 < α := by
        dsimp only [α]
        rw [← cliqueNum_compl]
        exact Nat.pos_of_ne_zero Hᶜ.cliqueNum_ne_zero_of_finite
      suffices hcol : Hᶜ.Colorable α by
        exact le_antisymm
          (hcol.chromaticNumber_le.trans (by rw [cliqueNum_compl]))
          Hᶜ.cliqueNum_le_chromaticNumber
      by_contra hncol
      have hClaim : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty →
          ∃ I : Finset W, H.IsNIndepSet α I ∧ Disjoint I K := fun K hK hKne ↦
        exists_isNIndepSet_disjoint_of_not_colorable
          (fun U _ hcardU hU ↦ ih (Fintype.card U) (hcard ▸ hcardU) (H.induce U) rfl hU)
          hH hncol hK hKne
      let M : Finset (Finset W) := Finset.univ.filter fun I : Finset W ↦ H.IsNIndepSet α I
      obtain ⟨I₀, hI₀⟩ := H.exists_isNIndepSet_indepNum
      have hM_pos : 1 ≤ M.card :=
        Finset.card_pos.mpr ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀⟩⟩
      let w : W → ℕ := fun v ↦ (M.filter fun I ↦ v ∈ I).card
      let Hw := ((weightReplication Hᶜ) w)ᶜ
      have hsize := IsPerfect.satisfiesLovaszSizeProduct
        (IsPerfect.compl_weightReplication_compl hH w) Set.univ (Set.toFinite Set.univ)
      rw [Nat.card_congr (induceUnivIso Hw).toEquiv, Nat.card_eq_fintype_card,
        indepNum_congr (induceUnivIso Hw), cliqueNum_congr (induceUnivIso Hw)] at hsize
      have hcard_Hw : Fintype.card ((v : W) × Fin (w v)) = M.card * α := by
        rw [Fintype.card_sigma]
        simp_rw [Fintype.card_fin, w, Finset.card_filter]
        rw [Finset.sum_comm]
        have hI_card : ∀ I ∈ M, ∑ v : W, (if v ∈ I then 1 else 0) = α := fun I hI ↦ by
          have hIn := (Finset.mem_filter.mp hI).2
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hIn.card_eq]
        rw [Finset.sum_congr rfl hI_card, Finset.sum_const, smul_eq_mul]
      have hsum_le : ∀ K : Finset W, H.IsClique (K : Set W) → K.Nonempty →
          ∑ v ∈ K, w v ≤ M.card - 1 := fun K hK hKne ↦ by
        obtain ⟨I₁, hI₁, hdisj⟩ := hClaim K hK hKne
        have hI₁M : I₁ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₁⟩
        have hsum_w : ∑ v ∈ K, w v = ∑ I ∈ M, (K ∩ I).card := by
          simp_rw [w, Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        have hsplit := Finset.add_sum_erase M (fun I ↦ (K ∩ I).card) hI₁M
        have hzero : (K ∩ I₁).card = 0 := by
          rw [Finset.card_eq_zero, Finset.inter_comm]
          exact Finset.disjoint_iff_inter_eq_empty.mp hdisj
        have hle_one : ∀ I ∈ M.erase I₁, (K ∩ I).card ≤ 1 := fun I hI ↦ by
          have hIn := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)).2
          refine Finset.card_le_one.mpr fun a ha b hb ↦ by_contra fun hab ↦ ?_
          rw [Finset.mem_inter] at ha hb
          exact hIn.isIndepSet ha.2 hb.2 hab (hK ha.1 hb.1 hab)
        rw [hsum_w, ← hsplit, hzero, zero_add]
        calc
          ∑ I ∈ M.erase I₁, (K ∩ I).card ≤ ∑ _I ∈ M.erase I₁, 1 := Finset.sum_le_sum hle_one
          _ = (M.erase I₁).card := by simp
          _ = M.card - 1 := Finset.card_erase_of_mem hI₁M
      have hind_Hw : Hw.indepNum ≤ α := indepNum_compl_weightReplication_compl_le H w
      have hcl_Hw : Hw.cliqueNum ≤ M.card - 1 :=
        cliqueNum_compl_weightReplication_compl_le_of_sum_le hsum_le
      have hmul : M.card * α ≤ α * (M.card - 1) := by
        rw [hcard_Hw] at hsize
        exact hsize.trans (Nat.mul_le_mul hind_Hw hcl_Hw)
      have hcontra : M.card ≤ M.card - 1 := by
        rw [Nat.mul_comm] at hmul
        exact Nat.le_of_mul_le_mul_left hmul hα_pos
      omega

/-- **Lovász's Weak Perfect Graph Theorem (under standard Lean axioms)**: the complement `Gᶜ`
of any Berge-perfect simple graph `G` on an arbitrary (possibly infinite) vertex type `V` is
Berge-perfect. -/
theorem weakPerfectGraphTheorem {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) :
    Gᶜ.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  rw [← compl_induce]
  exact compl_chromaticNumber_eq_cliqueNum_of_isPerfect (Fintype.card S) (G.induce S) rfl
    (hG.induce S)

/-- **Lovász's Weak Perfect Graph Theorem (biconditional, under standard Lean axioms)**: on an
arbitrary vertex type `V`, `Gᶜ` is Berge-perfect if and only if `G` is Berge-perfect. -/
theorem isPerfect_compl_iff_weak {V : Type*} {G : SimpleGraph V} :
    Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ compl_compl G ▸ weakPerfectGraphTheorem h, weakPerfectGraphTheorem⟩

end WeakPerfectGraphTheorem

section AlphaThetaDuality

/-- For every finite Berge-perfect simple graph `G`, its independence number equals its clique cover
number (`(G.indepNum : ℕ∞) = cliqueCoverNumber G`). -/
theorem IsPerfect.indepNum_eq_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : (G.indepNum : ℕ∞) = cliqueCoverNumber G := by
  rw [cliqueCoverNumber_def, ← cliqueNum_compl]
  exact (chromaticNumber_eq_cliqueNum_of_isPerfect (weakPerfectGraphTheorem hG)).symm

/-- Natural-number form of `α(G) = θ(G)` for finite Berge-perfect simple graphs:
`G.indepNum = (cliqueCoverNumber G).toNat`. -/
theorem IsPerfect.indepNum_eq_toNat_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.indepNum = (cliqueCoverNumber G).toNat := by
  rw [← IsPerfect.indepNum_eq_cliqueCoverNumber hG, ENat.toNat_natCast]

/-- Every finite Berge-perfect simple graph `G` admits a partition of its vertex set into
`G.indepNum` cliques of `G`. -/
theorem IsPerfect.exists_isCliquePartition_indepNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : ∃ P : Fin G.indepNum → Set V, (IsCliquePartition G) P := by
  rw [← colorable_compl_iff_exists_isCliquePartition, ← isCliqueCoverable_iff,
    ← cliqueCoverNumber_le_iff_isCliqueCoverable, ← IsPerfect.indepNum_eq_cliqueCoverNumber hG]

end AlphaThetaDuality

section Witnesses

/-- Positive witness: the complement `(⊤ : SimpleGraph V)ᶜ` of any complete graph is
Berge-perfect (under standard Lean axioms). -/
theorem weakPerfectGraphTheorem_top {V : Type*} : (⊤ : SimpleGraph V)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isChordal_top.isPerfect

/-- Positive witness: the complement `(⊥ : SimpleGraph V)ᶜ` of any edgeless graph is
Berge-perfect (under standard Lean axioms). -/
theorem weakPerfectGraphTheorem_bot {V : Type*} : (⊥ : SimpleGraph V)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isChordal_bot.isPerfect

/-- Positive witness: the complement `Gᶜ` of any chordal simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_of_isChordal {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) :
    Gᶜ.IsPerfect :=
  weakPerfectGraphTheorem hG.isPerfect

/-- Concrete finite nontrivial non-complete witness: the complement `diamondGraphᶜ` is
Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_diamondGraph : diamondGraphᶜ.IsPerfect :=
  isPerfect_compl_of_isChordal isChordal_diamondGraph

/-- Concrete finite non-chordal witness: the complement `(cycleGraph 4)ᶜ` (`≅ 2K₂`) is
Berge-perfect (under standard Lean axioms). -/
theorem isPerfect_compl_cycleGraph_four : (cycleGraph 4)ᶜ.IsPerfect :=
  weakPerfectGraphTheorem isPerfect_cycleGraph_four

/-- Negative witness: `(cycleGraph 5)ᶜ` is not Berge-perfect (confirming `IsPerfect` cannot be
dropped from `weakPerfectGraphTheorem`, under standard Lean axioms). -/
theorem not_isPerfect_compl_cycleGraph_five : ¬ (cycleGraph 5)ᶜ.IsPerfect :=
  isPerfect_compl_iff_weak.not.mpr not_isPerfect_cycleGraph_five

end Witnesses

end PaperLib.SimpleGraph
