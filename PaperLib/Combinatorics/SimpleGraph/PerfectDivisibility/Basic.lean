module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph

/-!
# Lovász's Substitution Theorem, Perfectly Divisible Graphs, and Minimal Obstructions

This module develops Lovász's true-twin replication lemma and Perfect Graph Substitution Theorem
under standard Lean axioms, together with perfectly divisible graphs, minimally non-perfectly
divisible (MNPD) graphs, and `2`-divisible graphs on canonical `SimpleGraph` carriers:

1. **Lovász's Replication Lemma and Substitution Theorem (`thm:pd_lovasz_substitution`)**:
   `PaperLib.SimpleGraph.replicateVertex`, `PaperLib.SimpleGraph.IsPerfect.replicateVertex`,
   `PaperLib.SimpleGraph.IsPerfect.subst_top`, `PaperLib.SimpleGraph.IsPerfect.subst`,
   `PaperLib.SimpleGraph.IsPerfect.join`,
   `PaperLib.SimpleGraph.Colorable.isPerfect_subst_top_of_two`, and
   `PaperLib.SimpleGraph.IsPerfect.eq_top_and_natCard_eq_of_isVertexCritical`.
2. **Perfectly divisible graphs (`def:pd_perfectly_divisible`)**:
   `PaperLib.SimpleGraph.IsPerfectlyDivisible`,
   `PaperLib.SimpleGraph.isPerfectlyDivisible_iff_forall_nonempty`, hereditary closure,
   `PaperLib.SimpleGraph.IsPerfect.isPerfectlyDivisible`, Hoàng's $\binom{\omega + 1}{2}$ bound
   `PaperLib.SimpleGraph.IsPerfectlyDivisible.colorable_choose_succ`, and
   `PaperLib.SimpleGraph.isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three`.
3. **MNPD structure and `2`-divisibility (`thm:pd_mnpd_structure`)**:
   `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible`,
   `PaperLib.SimpleGraph.exists_induce_isMinNonPerfectlyDivisible`,
   `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isPerfect_compl_neighborSet`,
   `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isInducedSubgraphFree_bot_three`,
   `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.isClique_of_isModule`,
   `PaperLib.SimpleGraph.IsTwoDivisible`, `PaperLib.SimpleGraph.IsMinNonTwoDivisible`,
   `PaperLib.SimpleGraph.IsMinNonTwoDivisible.not_isModule_nontrivial`, and concrete
   `cycleGraph 5` witnesses.

## Main declarations

- `PaperLib.SimpleGraph.replicateVertex`, `PaperLib.SimpleGraph.IsPerfect.replicateVertex`,
  `PaperLib.SimpleGraph.IsPerfect.subst_top`, `PaperLib.SimpleGraph.IsPerfect.subst`,
  `PaperLib.SimpleGraph.IsPerfect.join`,
  `PaperLib.SimpleGraph.Colorable.isPerfect_subst_top_of_two`,
  `PaperLib.SimpleGraph.IsPerfect.eq_top_and_natCard_eq_of_isVertexCritical`
- `PaperLib.SimpleGraph.IsPerfectlyDivisible`,
  `PaperLib.SimpleGraph.isPerfectlyDivisible_iff_forall_nonempty`,
  `PaperLib.SimpleGraph.IsPerfectlyDivisible.of_embedding`,
  `PaperLib.SimpleGraph.IsPerfectlyDivisible.induce`,
  `PaperLib.SimpleGraph.IsPerfect.isPerfectlyDivisible`,
  `PaperLib.SimpleGraph.IsPerfectlyDivisible.colorable_choose_succ`,
  `PaperLib.SimpleGraph.isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three`
- `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible`,
  `PaperLib.SimpleGraph.exists_induce_isMinNonPerfectlyDivisible`,
  `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isPerfect_compl_neighborSet`,
  `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.not_isInducedSubgraphFree_bot_three`,
  `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible.isClique_of_isModule`
- `PaperLib.SimpleGraph.IsTwoDivisible`, `PaperLib.SimpleGraph.IsMinNonTwoDivisible`,
  `PaperLib.SimpleGraph.IsMinNonTwoDivisible.not_isModule_nontrivial`,
  `PaperLib.SimpleGraph.isPerfectlyDivisible_cycleGraph_five`,
  `PaperLib.SimpleGraph.isMinNonTwoDivisible_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isTwoDivisible_cycleGraph_five`

## References

- L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Mathematics 2
  (1972), 253–267.
- C. T. Hoàng, *On the structure of (banner, odd hole)-free graphs*, Journal of Graph Theory 89
  (2018), 395–412.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Lovász's Replication Lemma and Perfect Graph Substitution Theorem -/

section LovaszSubstitution

private lemma card_le_cliqueNum_induce_of_isClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {T : Set V} {K : Finset V} (hcl : G.IsClique (K : Set V)) (hsub : (K : Set V) ⊆ T) :
    K.card ≤ (G.induce T).cliqueNum := by
  let fT : {x // x ∈ K} → T := fun v ↦ ⟨v.1, hsub v.2⟩
  let sT : Finset T := K.attach.map ⟨fT, fun _ _ h ↦ Subtype.ext (congrArg (fun z : T ↦ z.1) h)⟩
  have hclT : (G.induce T).IsClique (sT : Set T) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hne
    exact hcl a.2 b.2 (fun h ↦ hne (congrArg _ (Subtype.ext h)))
  simpa [sT] using hclT.card_le_cliqueNum

private def induceMonoEmbedding {V : Type*} (G : SimpleGraph V) {S T : Set V} (h : S ⊆ T) :
    G.induce S ↪g G.induce T :=
  ⟨⟨fun x ↦ ⟨x.1, h x.2⟩, fun _ _ hx ↦ Subtype.ext (congrArg (fun z : T ↦ z.1) hx)⟩, Iff.rfl⟩

private lemma cliqueNum_le_of_embedding {V W : Type*} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  rw [cliqueNum_congr f.isoInduceRange]; exact H.cliqueNum_induce_le (Set.range f)

/-- Every finite perfect graph has chromatic number equal to its clique number. -/
theorem IsPerfect.chromaticNumber_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have huniv := isPerfect_iff.mp hG (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso G), cliqueNum_congr (induceUnivIso G)] at huniv

/-- Every finite perfect graph is colorable with `G.cliqueNum` colors. -/
theorem IsPerfect.colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.mp (IsPerfect.chromaticNumber_eq_cliqueNum hG).le

private def induceSumIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).induce S ≃g (G.induce (Sum.inl ⁻¹' S)) ⊕g (H.induce (Sum.inr ⁻¹' S)) where
  toFun | ⟨.inl u, hu⟩ => .inl ⟨u, hu⟩ | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
  invFun | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩ | .inr ⟨w, hw⟩ => ⟨.inr w, hw⟩
  left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  map_rel_iff' {x y} := by rcases x with ⟨u | w, _⟩ <;> rcases y with ⟨u' | w', _⟩ <;> simp

/-- Disjoint sums of perfect simple graphs are perfect. -/
theorem IsPerfect.sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsPerfect) (hH : H.IsPerfect) : (G ⊕g H).IsPerfect := by
  rw [isPerfect_iff]
  intro S hS
  have hL : (Sum.inl ⁻¹' S).Finite := hS.preimage Sum.inl_injective.injOn
  have hR : (Sum.inr ⁻¹' S).Finite := hS.preimage Sum.inr_injective.injOn
  have : Finite (Sum.inl ⁻¹' S) := hL.to_subtype
  have : Finite (Sum.inr ⁻¹' S) := hR.to_subtype
  let iso := induceSumIso G H S
  rw [chromaticNumber_congr iso, cliqueNum_congr iso, chromaticNumber_sum, cliqueNum_sum,
    isPerfect_iff.mp hG hL, isPerfect_iff.mp hH hR]
  rcases le_total (G.induce (Sum.inl ⁻¹' S)).cliqueNum (H.induce (Sum.inr ⁻¹' S)).cliqueNum with
    hle | hle
  · rw [max_eq_right (Nat.cast_le.mpr hle), max_eq_right hle]
  · rw [max_eq_left (Nat.cast_le.mpr hle), max_eq_left hle]

/-- True-twin replication of `v₀ : V` in `G : SimpleGraph V`: adjoins a new vertex `none` on
`Option V` adjacent to `some v₀` and to every neighbor `some u` of `v₀` in `G`. -/
@[expose] def replicateVertex {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Option V) where
  Adj
    | some u, some v => G.Adj u v
    | none, some u | some u, none => u = v₀ ∨ G.Adj v₀ u
    | none, none => False
  symm.symm | some _, some _ => G.adj_symm | none, some _ | some _, none | none, none => id
  loopless.irrefl | some u => G.loopless.irrefl u | none => id

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.replicateVertex`. -/
theorem replicateVertex_def {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (replicateVertex G v₀).Adj = fun x y ↦ match x, y with
      | some u, some v => G.Adj u v
      | none, some u | some u, none => u = v₀ ∨ G.Adj v₀ u
      | none, none => False := rfl

/-- Adjacency between `some u` and `some v` in `PaperLib.SimpleGraph.replicateVertex G v₀`. -/
@[simp, grind =] theorem replicateVertex_adj_some {V : Type*} {G : SimpleGraph V} {v₀ u v : V} :
    (replicateVertex G v₀).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency between `none` and `some u` in `PaperLib.SimpleGraph.replicateVertex G v₀`. -/
@[simp, grind =] theorem replicateVertex_adj_none_some {V : Type*} {G : SimpleGraph V} {v₀ u : V} :
    (replicateVertex G v₀).Adj none (some u) ↔ u = v₀ ∨ G.Adj v₀ u := Iff.rfl

/-- Adjacency between `some u` and `none` in `PaperLib.SimpleGraph.replicateVertex G v₀`. -/
@[simp, grind =] theorem replicateVertex_adj_some_none {V : Type*} {G : SimpleGraph V} {v₀ u : V} :
    (replicateVertex G v₀).Adj (some u) none ↔ u = v₀ ∨ G.Adj v₀ u := Iff.rfl

/-- Irreflexivity at `none` in `PaperLib.SimpleGraph.replicateVertex G v₀`. -/
theorem not_replicateVertex_adj_none_none {V : Type*} {G : SimpleGraph V} {v₀ : V} :
    ¬ (replicateVertex G v₀).Adj none none := id

private lemma chromaticNumber_replicateVertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) (v₀ : V) :
    (replicateVertex G v₀).chromaticNumber = (replicateVertex G v₀).cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := replicateVertex G v₀
  apply le_antisymm _ G'.cliqueNum_le_chromaticNumber
  rw [chromaticNumber_le_iff_colorable]
  let ω := G.cliqueNum
  have hω_pos : 1 ≤ ω := by
    have : Nonempty V := ⟨v₀⟩; exact Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  obtain ⟨c⟩ := IsPerfect.colorable_cliqueNum hG
  have hω_le : ω ≤ G'.cliqueNum :=
    cliqueNum_le_of_embedding ⟨⟨some, Option.some_injective V⟩, Iff.rfl⟩
  by_cases hgt : ω + 1 ≤ G'.cliqueNum
  · refine Colorable.mono hgt ⟨Coloring.mk
      (fun | some u => (c u).castSucc | none => Fin.last ω) ?_⟩
    rintro (_ | u) (_ | v) hadj
    · exact absurd hadj id
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact (Fin.castSucc_injective ω).ne (c.valid hadj)
  · rw [show G'.cliqueNum = ω by omega]
    have hv₀_not_mem : ∀ K : Finset V, G.IsNClique ω K → v₀ ∉ K := fun K hK hv₀K ↦ by
      let K' : Finset (Option V) := insert none (K.map ⟨some, Option.some_injective V⟩)
      have hcl' : G'.IsClique (K' : Set (Option V)) := by
        rintro (_ | a) ha (_ | b) hb hne
        · exact (hne rfl).elim
        · simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, reduceCtorEq, false_or,
            Option.some.injEq, exists_eq_right] at hb
          exact replicateVertex_adj_none_some.mpr
            (if h : b = v₀ then Or.inl h else Or.inr (hK.isClique hv₀K hb (Ne.symm h)))
        · simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, reduceCtorEq, false_or,
            Option.some.injEq, exists_eq_right] at ha
          exact replicateVertex_adj_some_none.mpr
            (if h : a = v₀ then Or.inl h else Or.inr (hK.isClique hv₀K ha (Ne.symm h)))
        · simp only [K', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, reduceCtorEq, false_or,
            Option.some.injEq, exists_eq_right] at ha hb
          exact hK.isClique ha hb (Option.some_injective V |>.ne_iff.mp hne)
      have hcard' : K'.card = ω + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hK.card_eq]
      exact hgt (hcard' ▸ hcl'.card_le_cliqueNum)
    let J : Set V := {x : V | c x = c v₀ ∧ x ≠ v₀}
    have hJc_cl : (G.induce Jᶜ).cliqueNum ≤ ω - 1 := by
      by_contra! hlt
      obtain ⟨s₀, hs₀⟩ := (G.induce Jᶜ).exists_isNClique_cliqueNum
      let K₁ : Finset V := s₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hK₁_cl : G.IsClique (K₁ : Set V) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        exact hs₀.isClique ha hb (Subtype.val_injective.ne_iff.mp hne)
      have hK₁_card : K₁.card = ω :=
        le_antisymm hK₁_cl.card_le_cliqueNum (by rw [Finset.card_map, hs₀.card_eq]; omega)
      have hinj : Set.InjOn c (K₁ : Set V) := fun a ha b hb hab ↦
        by_contra fun hne ↦ c.valid (hK₁_cl ha hb hne) hab
      have himg_card : (K₁.image c).card = Fintype.card (Fin ω) := by
        rw [Finset.card_image_of_injOn hinj, hK₁_card, Fintype.card_fin]
      obtain ⟨u, huK₁, hcu⟩ := Finset.mem_image.mp
        (Finset.eq_univ_of_card _ himg_card ▸ Finset.mem_univ (c v₀))
      obtain ⟨⟨u', huJ⟩, _, rfl⟩ := Finset.mem_map.mp huK₁
      have huv₀ : u' = v₀ := by_contra fun hne ↦ huJ ⟨hcu, hne⟩
      exact hv₀_not_mem K₁ ⟨hK₁_cl, hK₁_card⟩ (huv₀ ▸ huK₁)
    obtain ⟨c'⟩ := (IsPerfect.colorable_cliqueNum (hG.induce Jᶜ)).mono hJc_cl
    rw [show ω = (ω - 1) + 1 by omega]
    refine ⟨Coloring.mk (fun
      | none => Fin.last (ω - 1)
      | some u => if hu : u ∈ J then Fin.last (ω - 1) else (c' ⟨u, hu⟩).castSucc) ?_⟩
    rintro (_ | u) (_ | v) hadj
    · exact absurd hadj id
    · dsimp only; split_ifs with hv
      · exact (replicateVertex_adj_none_some.mp hadj).elim
          (fun h ↦ (hv.2 h).elim) (fun h ↦ (c.valid h hv.1.symm).elim)
      · exact (Fin.castSucc_lt_last _).ne'
    · dsimp only; split_ifs with hu
      · exact (replicateVertex_adj_some_none.mp hadj).elim
          (fun h ↦ (hu.2 h).elim) (fun h ↦ (c.valid h hu.1.symm).elim)
      · exact (Fin.castSucc_lt_last _).ne
    · dsimp only; split_ifs with hu hv hv
      · exact (c.valid hadj (hu.1.trans hv.1.symm)).elim
      · exact (Fin.castSucc_lt_last _).ne'
      · exact (Fin.castSucc_lt_last _).ne
      · exact (Fin.castSucc_injective (ω - 1)).ne (c'.valid hadj)

/-- **Lovász's Replication Lemma** (Lovász, 1972): replicating a vertex `v₀` as a true twin in any
finite perfect simple graph `G` preserves Berge perfection. -/
theorem IsPerfect.replicateVertex {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) (v₀ : V) : (PaperLib.SimpleGraph.replicateVertex G v₀).IsPerfect := by
  rw [isPerfect_iff_forall_set]
  intro S
  by_cases hnone : none ∈ S
  · by_cases hv₀ : some v₀ ∈ S
    · let T : Set V := some ⁻¹' S
      let iso : PaperLib.SimpleGraph.replicateVertex (G.induce T) ⟨v₀, hv₀⟩ ≃g
          (PaperLib.SimpleGraph.replicateVertex G v₀).induce S :=
        { toFun := fun | none => ⟨none, hnone⟩ | some u => ⟨some u.1, u.2⟩
          invFun := fun | ⟨none, _⟩ => none | ⟨some u, hu⟩ => some ⟨u, hu⟩
          left_inv := fun x ↦ by cases x <;> rfl
          right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
          map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp [Subtype.ext_iff] }
      rw [← chromaticNumber_congr iso, ← cliqueNum_congr iso]
      exact chromaticNumber_replicateVertex (hG.induce T) ⟨v₀, hv₀⟩
    · let f : S → V := fun | ⟨none, _⟩ => v₀ | ⟨some u, _⟩ => u
      let emb : (PaperLib.SimpleGraph.replicateVertex G v₀).induce S ↪g G :=
        { toFun := f
          inj' := by
            rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ heq <;> dsimp [f] at heq
            · rfl
            · exact (hv₀ (heq ▸ hb)).elim
            · exact (hv₀ (heq.symm ▸ ha)).elim
            · exact Subtype.ext (congrArg some heq)
          map_rel_iff' := by
            rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
            · change G.Adj v₀ v₀ ↔ _; simp
            · change G.Adj v₀ b ↔ _; simp [show b ≠ v₀ from fun h ↦ hv₀ (h ▸ hb)]
            · change G.Adj a v₀ ↔ _; simp [show a ≠ v₀ from fun h ↦ hv₀ (h ▸ ha), adj_comm]
            · change G.Adj a b ↔ _; simp }
      exact IsPerfect.chromaticNumber_eq_cliqueNum (emb.isPerfect hG)
  · let emb : (PaperLib.SimpleGraph.replicateVertex G v₀).induce S ↪g G :=
      { toFun := fun | ⟨none, h⟩ => (hnone h).elim | ⟨some u, _⟩ => u
        inj' := by
          rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩ heq
          · exact (hnone ha).elim
          · exact (hnone ha).elim
          · exact (hnone hb).elim
          · exact Subtype.ext (congrArg some heq)
        map_rel_iff' := by
          rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
          · exact (hnone ha).elim
          · exact (hnone ha).elim
          · exact (hnone hb).elim
          · rfl }
    exact IsPerfect.chromaticNumber_eq_cliqueNum (emb.isPerfect hG)

private lemma isPerfect_subst_top_aux {I : Type*} [Fintype I] {Q : SimpleGraph I}
    (hQ : Q.IsPerfect) :
    ∀ n : ℕ, ∀ w : I → ℕ, ∑ i, w i = n →
      (Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i))))).IsPerfect := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hsum; classical
    by_cases hall : ∀ i, w i ≤ 1
    · let emb : Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i)))) ↪g Q :=
        { toFun := Sigma.fst
          inj' := by
            rintro ⟨i, u⟩ ⟨j, v⟩ hij; dsimp at hij; subst hij; congr 1
            have := hall i; have := u.isLt; have := v.isLt; exact Fin.ext (by omega)
          map_rel_iff' := by
            rintro ⟨i, u⟩ ⟨j, v⟩
            rcases eq_or_ne i j with rfl | hij
            · have := hall i; have := u.isLt; have := v.isLt
              obtain rfl : u = v := Fin.ext (by omega); simp
            · exact (subst_adj_mk_of_ne hij).symm }
      exact emb.isPerfect hQ
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      let w' : I → ℕ := Function.update w i₀ (w i₀ - 1)
      have hlt : ∑ i, w' i < n := by
        have hsub : ∑ i, w' i + 1 = ∑ i, w i := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀),
            ← Finset.sum_erase_add _ w (Finset.mem_univ i₀)]
          have heq : ∑ x ∈ Finset.univ.erase i₀, w' x = ∑ x ∈ Finset.univ.erase i₀, w x :=
            Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [heq]; dsimp only [w']; rw [Function.update_self]; omega
        omega
      have hw'i₀ : 1 ≤ w' i₀ := by simp [w']; omega
      let G₁ := Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w' i))))
      let G₂ := Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i))))
      let v₀ : Σ i, Fin (w' i) := ⟨i₀, ⟨0, hw'i₀⟩⟩
      have hw'_le : ∀ i, w' i ≤ w i := fun i ↦ by by_cases h : i = i₀ <;> simp [w', h]
      let toG₂ : Option (Σ i, Fin (w' i)) → Σ i, Fin (w i) := fun
        | none => ⟨i₀, ⟨w i₀ - 1, by omega⟩⟩
        | some ⟨i, u⟩ => ⟨i, ⟨u.val, lt_of_lt_of_le u.isLt (hw'_le i)⟩⟩
      have hnone_adj : ∀ j (v : Fin (w' j)),
          G₂.Adj (toG₂ none) (toG₂ (some ⟨j, v⟩)) ↔
            (replicateVertex G₁ v₀).Adj none (some ⟨j, v⟩) := fun j v ↦ by
        dsimp only [toG₂, G₁, G₂]
        rcases eq_or_ne i₀ j with rfl | hne
        · have hv_lt : v.val < w i₀ - 1 := by
            have := v.isLt; simp only [w', Function.update_self] at this; omega
          have hne_fin : (⟨w i₀ - 1, by omega⟩ : Fin (w i₀)) ≠
              ⟨v.val, lt_of_lt_of_le v.isLt (hw'_le i₀)⟩ := fun h ↦ hv_lt.ne' (Fin.mk.inj h)
          rw [subst_adj_mk_same, replicateVertex_adj_none_some]
          simp only [top_adj, ne_eq, hne_fin, not_false_eq_true, v₀, Sigma.mk.inj_iff,
            heq_eq_eq, true_and, subst_adj_mk_same, true_iff]
          exact (eq_or_ne v ⟨0, hw'i₀⟩).imp id Ne.symm
        · rw [subst_adj_mk_of_ne hne, replicateVertex_adj_none_some]
          simp [v₀, hne.symm, subst_adj_mk_of_ne hne]
      let iso : replicateVertex G₁ v₀ ≃g G₂ :=
        { toFun := toG₂
          invFun := fun ⟨i, v⟩ ↦
            if h : i = i₀ ∧ v.val = w i₀ - 1 then none
            else some ⟨i, ⟨v.val, by
              by_cases hi : i = i₀
              · subst hi; have : v.val ≠ w i - 1 := fun hv ↦ h ⟨rfl, hv⟩
                simp only [w', Function.update_self]; omega
              · simp only [w', Function.update_of_ne hi]; exact v.isLt⟩⟩
          left_inv := by
            rintro (_ | ⟨i, u⟩); · simp [toG₂]
            have hnot : ¬ (i = i₀ ∧ u.val = w i₀ - 1) := by
              rintro ⟨rfl, hu⟩; have := u.isLt; simp only [w', Function.update_self] at this; omega
            simp only [toG₂, hnot, ↓reduceDIte]
          right_inv := by
            rintro ⟨i, v⟩
            by_cases h : i = i₀ ∧ v.val = w i₀ - 1
            · simp only [h, toG₂]; rcases h with ⟨rfl, hv⟩
              exact Sigma.ext rfl (heq_of_eq (Fin.ext hv.symm))
            · simp only [h, ↓reduceDIte, toG₂]
          map_rel_iff' := by
            rintro (_ | ⟨i, u⟩) (_ | ⟨j, v⟩)
            · change G₂.Adj (toG₂ none) (toG₂ none) ↔ _; simp [toG₂, G₂]
            · exact hnone_adj j v
            · change G₂.Adj (toG₂ (some ⟨i, u⟩)) (toG₂ none) ↔ _
              rw [G₂.adj_comm, (replicateVertex G₁ v₀).adj_comm]; exact hnone_adj i u
            · change G₂.Adj (toG₂ (some ⟨i, u⟩)) (toG₂ (some ⟨j, v⟩)) ↔ _
              dsimp only [toG₂, G₁, G₂]
              rcases eq_or_ne i j with rfl | hne
              · simp [Fin.ext_iff]
              · simp [subst_adj_mk_of_ne hne] }
      exact iso.isPerfect_iff.mp (IsPerfect.replicateVertex (ih (∑ i, w' i) hlt w' rfl) v₀)

/-- Substituting weighted complete graphs `⊤ : SimpleGraph (Fin (w i))` into a finite perfect
graph `Q` yields a perfect graph. -/
theorem IsPerfect.subst_top {I : Type*} [Finite I] {Q : SimpleGraph I}
    (hQ : Q.IsPerfect) (w : I → ℕ) :
    (Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i))))).IsPerfect := by
  let _ : Fintype I := Fintype.ofFinite I
  exact isPerfect_subst_top_aux hQ (∑ i, w i) w rfl

private lemma chromaticNumber_subst_eq_cliqueNum {I : Type*} [Finite I] {Q : SimpleGraph I}
    {W : I → Type*} [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)}
    (hQ : Q.IsPerfect) (hH : ∀ i, (H i).IsPerfect) :
    (Q.subst H).chromaticNumber = (Q.subst H).cliqueNum := by
  let w : I → ℕ := fun i ↦ (H i).cliqueNum
  let G_top := Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i))))
  let c : ∀ i, (H i).Coloring (Fin (w i)) := fun i ↦ (IsPerfect.colorable_cliqueNum (hH i)).some
  let hom : Q.subst H →g G_top :=
    { toFun := fun ⟨i, u⟩ ↦ ⟨i, c i u⟩
      map_rel' := by
        rintro ⟨i, u⟩ ⟨j, v⟩ hadj
        rcases eq_or_ne i j with rfl | hij
        · exact subst_adj_mk_same.mpr ((c i).valid (subst_adj_mk_same.mp hadj))
        · exact (subst_adj_mk_of_ne hij).mpr ((subst_adj_mk_of_ne hij).mp hadj) }
  have hemb_fiber : ∀ i, Nonempty ((⊤ : SimpleGraph (Fin (w i))) ↪g H i) := fun i ↦ by
    obtain ⟨s, hs⟩ := (H i).exists_isNClique_cliqueNum
    let e : Fin (w i) ≃ s := (finCongr hs.card_eq.symm).trans s.equivFin.symm
    refine ⟨⟨⟨fun a ↦ (e a).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩, fun {a b} ↦ ?_⟩⟩
    change (H i).Adj (e a).1 (e b).1 ↔ (⊤ : SimpleGraph (Fin (w i))).Adj a b
    simp only [top_adj, ne_eq]
    exact ⟨fun hadj h ↦ (H i).ne_of_adj hadj (congrArg (fun x ↦ (e x).1) h),
      fun hne ↦ hs.isClique (e a).2 (e b).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hne))⟩
  let ψ : ∀ i, (⊤ : SimpleGraph (Fin (w i))) ↪g H i := fun i ↦ (hemb_fiber i).some
  let emb : G_top ↪g Q.subst H :=
    { toFun := fun ⟨i, a⟩ ↦ ⟨i, ψ i a⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ heq ↦
        let ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp heq
        by subst h1; exact Sigma.ext rfl (heq_of_eq ((ψ _).injective (eq_of_heq h2)))
      map_rel_iff' := by
        rintro ⟨i, a⟩ ⟨j, b⟩
        change (Q.subst H).Adj ⟨i, ψ i a⟩ ⟨j, ψ j b⟩ ↔ G_top.Adj ⟨i, a⟩ ⟨j, b⟩
        dsimp only [G_top]
        rcases eq_or_ne i j with rfl | hij
        · rw [subst_adj_mk_same, subst_adj_mk_same, (ψ i).map_adj_iff]
        · rw [subst_adj_mk_of_ne hij, subst_adj_mk_of_ne hij] }
  apply le_antisymm _ (Q.subst H).cliqueNum_le_chromaticNumber
  calc (Q.subst H).chromaticNumber
      ≤ G_top.chromaticNumber := chromaticNumber_mono_of_hom hom
    _ = (G_top.cliqueNum : ℕ∞) := IsPerfect.chromaticNumber_eq_cliqueNum (IsPerfect.subst_top hQ w)
    _ ≤ ((Q.subst H).cliqueNum : ℕ∞) := Nat.cast_le.mpr (cliqueNum_le_of_embedding emb)

/-- **Lovász's Perfect Graph Substitution Theorem** (Lovász, 1972): substituting a family of finite
perfect graphs `H i` into the vertices of a finite perfect graph `Q` yields a perfect graph
`Q.subst H`. -/
theorem IsPerfect.subst {I : Type*} [Finite I] {Q : SimpleGraph I}
    {W : I → Type*} [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)}
    (hQ : Q.IsPerfect) (hH : ∀ i, (H i).IsPerfect) : (Q.subst H).IsPerfect := by
  rw [isPerfect_iff_forall_set]
  intro S
  let T : ∀ i, Set (W i) := fun i ↦ {w : W i | ⟨i, w⟩ ∈ S}
  let iso : Q.subst (fun i ↦ (H i).induce (T i)) ≃g (Q.subst H).induce S :=
    { toFun := fun ⟨i, ⟨w, hw⟩⟩ ↦ ⟨⟨i, w⟩, hw⟩
      invFun := fun ⟨⟨i, w⟩, hw⟩ ↦ ⟨i, ⟨w, hw⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := by
        rintro ⟨i, ⟨_, _⟩⟩ ⟨j, ⟨_, _⟩⟩
        rcases eq_or_ne i j with rfl | hij; · simp
        · simp [subst_adj_mk_of_ne hij] }
  rw [← chromaticNumber_congr iso, ← cliqueNum_congr iso]
  exact chromaticNumber_subst_eq_cliqueNum hQ (fun i ↦ (hH i).induce (T i))

private def induceJoinIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G.join H).induce S ≃g (G.induce (Sum.inl ⁻¹' S)).join (H.induce (Sum.inr ⁻¹' S)) where
  toFun | ⟨.inl u, hu⟩ => .inl ⟨u, hu⟩ | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
  invFun | .inl ⟨u, hu⟩ => ⟨.inl u, hu⟩ | .inr ⟨w, hw⟩ => ⟨.inr w, hw⟩
  left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  map_rel_iff' {x y} := by rcases x with ⟨u | w, _⟩ <;> rcases y with ⟨u' | w', _⟩ <;> simp

/-- Complete joins of finite perfect simple graphs are perfect. -/
theorem IsPerfect.join {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.IsPerfect) (hH : H.IsPerfect) : (G.join H).IsPerfect := by
  rw [isPerfect_iff_forall_set]; intro S
  let iso := induceJoinIso G H S
  rw [chromaticNumber_congr iso, cliqueNum_congr iso, chromaticNumber_join, cliqueNum_join,
    IsPerfect.chromaticNumber_eq_cliqueNum (hG.induce _),
    IsPerfect.chromaticNumber_eq_cliqueNum (hH.induce _),
    Nat.cast_add]

/-- Substituting weighted cliques into a finite `2`-colorable (bipartite) simple graph yields a
perfect graph. -/
theorem Colorable.isPerfect_subst_top_of_two {I : Type*} [Finite I] {Q : SimpleGraph I}
    (hQ : Q.Colorable 2) (w : I → ℕ) :
    (Q.subst (fun i ↦ (⊤ : SimpleGraph (Fin (w i))))).IsPerfect :=
  IsPerfect.subst_top (Colorable.isPerfect_of_two hQ) w

/-- Every finite `k`-vertex-critical (`k ≥ 1`) perfect graph is the complete graph `⊤` on `k`
vertices. -/
theorem IsPerfect.eq_top_and_natCard_eq_of_isVertexCritical {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hP : G.IsPerfect)
    (hcrit : G.IsVertexCritical k) : G = ⊤ ∧ Nat.card V = k := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  obtain ⟨_, hcol⟩ := isVertexCritical_succ_iff_colorable.mp hcrit
  have hcl_eq : G.cliqueNum = m + 1 :=
    Nat.cast_injective
      ((IsPerfect.chromaticNumber_eq_cliqueNum hP).symm.trans hcrit.chromaticNumber_eq)
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum; rw [hcl_eq] at hs
  have hs_univ : s = Finset.univ := Finset.eq_univ_of_forall fun v ↦ by
    by_contra hvs
    have hle := card_le_cliqueNum_induce_of_isClique (T := ({v}ᶜ : Set V)) hs.isClique
      (fun x hx hvx ↦ hvs (Set.mem_singleton_iff.mp hvx ▸ hx))
    have hle1 : ((m + 1 : ℕ) : ℕ∞) ≤ (G.induce ({v}ᶜ : Set V)).chromaticNumber :=
      (Nat.cast_le.mpr (hs.card_eq ▸ hle)).trans
        (G.induce ({v}ᶜ : Set V)).cliqueNum_le_chromaticNumber
    exact absurd (hle1.trans (hcol v).chromaticNumber_le) (by norm_cast; omega)
  refine ⟨?_, by rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hs_univ, hs.card_eq]⟩
  ext u v; simp only [top_adj]
  exact ⟨G.ne_of_adj, fun hne ↦ hs.isClique (hs_univ ▸ Finset.mem_univ u)
    (hs_univ ▸ Finset.mem_univ v) hne⟩

end LovaszSubstitution

/-! ### 2. Perfectly Divisible Graphs -/

section PerfectlyDivisible

/-- A simple graph `G : SimpleGraph V` is *perfectly divisible* (Hoàng, 2018) if every induced
subgraph `G.induce S` with at least one edge admits a vertex partition `S = A ⊔ B` such that
`G.induce A` is perfect and `(G.induce B).cliqueNum < (G.induce S).cliqueNum`. -/
@[expose] def IsPerfectlyDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
      (G.induce A).IsPerfect ∧ (G.induce B).cliqueNum < (G.induce S).cliqueNum

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsPerfectlyDivisible`. -/
theorem isPerfectlyDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsPerfectlyDivisible G =
      (∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
        ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
          (G.induce A).IsPerfect ∧ (G.induce B).cliqueNum < (G.induce S).cliqueNum) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsPerfectlyDivisible`. -/
@[grind =]
theorem isPerfectlyDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsPerfectlyDivisible G ↔
      ∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
        ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
          (G.induce A).IsPerfect ∧ (G.induce B).cliqueNum < (G.induce S).cliqueNum := Iff.rfl

/-- On a finite vertex type, `G` is perfectly divisible if and only if every nonempty subset
`S ⊆ V` admits a partition `S = A ⊔ B` with `G.induce A` perfect and
`(G.induce B).cliqueNum < (G.induce S).cliqueNum`. -/
theorem isPerfectlyDivisible_iff_forall_nonempty {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsPerfectlyDivisible G ↔
      ∀ S : Set V, S.Nonempty →
        ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
          (G.induce A).IsPerfect ∧ (G.induce B).cliqueNum < (G.induce S).cliqueNum := by
  refine ⟨fun hG S hS ↦ ?_, fun h ↦ isPerfectlyDivisible_iff.mpr fun S ⟨u, hu, _⟩ ↦ h S ⟨u, hu⟩⟩
  by_cases hadj : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
  · exact isPerfectlyDivisible_iff.mp hG S hadj
  · push Not at hadj
    have hbot : G.induce S = ⊥ := by ext ⟨u, hu⟩ ⟨v, hv⟩; simp [hadj u hu v hv]
    have : Nonempty S := hS.to_subtype
    refine ⟨S, ∅, Set.disjoint_empty S, Set.union_empty S, hbot ▸ isChordal_bot.isPerfect, ?_⟩
    rw [(G.induce ∅).cliqueNum_of_isEmpty]
    exact Nat.pos_of_ne_zero (G.induce S).cliqueNum_ne_zero_of_finite

private noncomputable def induceImageIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (T : Set V) : G.induce T ≃g H.induce (f '' T) where
  toEquiv := Equiv.Set.image f T f.injective
  map_rel_iff' := f.map_rel_iff'

private def induceCongrIso {W : Type*} (H : SimpleGraph W) {S T : Set W} (h : S = T) :
    H.induce S ≃g H.induce T :=
  ⟨⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V)
    (U : Set S) : (G.induce S).induce U ≃g G.induce (Subtype.val '' U) where
  toEquiv := Equiv.Set.image Subtype.val U Subtype.val_injective
  map_rel_iff' := Iff.rfl

private lemma preimage_partition_of_image {V W : Type*} (f : V → W) {S : Set V} {A' B' : Set W}
    (hdisj' : Disjoint A' B') (hunion' : A' ∪ B' = f '' S) :
    Disjoint (S ∩ f ⁻¹' A') (S ∩ f ⁻¹' B') ∧
      (S ∩ f ⁻¹' A') ∪ (S ∩ f ⁻¹' B') = S ∧
      f '' (S ∩ f ⁻¹' A') = A' ∧ f '' (S ∩ f ⁻¹' B') = B' := by
  have img_eq : ∀ {X : Set W}, X ⊆ f '' S → f '' (S ∩ f ⁻¹' X) = X := fun {X} hX ↦ by
    ext y; refine ⟨fun ⟨_, ⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, hxS, hxy⟩ := hX hy
    exact ⟨x, ⟨hxS, by rw [Set.mem_preimage, hxy]; exact hy⟩, hxy⟩
  refine ⟨Set.disjoint_left.mpr fun _ hxA hxB ↦ Set.disjoint_left.mp hdisj' hxA.2 hxB.2, ?_,
    img_eq (hunion' ▸ Set.subset_union_left), img_eq (hunion' ▸ Set.subset_union_right)⟩
  ext x; refine ⟨fun h ↦ h.elim And.left And.left, fun hxS ↦ ?_⟩
  have hfx : f x ∈ A' ∪ B' := by rw [hunion']; exact ⟨x, hxS, rfl⟩
  exact hfx.imp (⟨hxS, ·⟩) (⟨hxS, ·⟩)

/-- Perfect divisibility pulls back along induced graph embeddings `G ↪g H`. -/
theorem IsPerfectlyDivisible.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsPerfectlyDivisible H) (f : G ↪g H) : IsPerfectlyDivisible G := by
  rw [isPerfectlyDivisible_iff]
  rintro S ⟨u, hu, v, hv, huv⟩
  obtain ⟨A', B', hdisj', hunion', hA', hB'⟩ := isPerfectlyDivisible_iff.mp hH (f '' S)
    ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.map_adj_iff.mpr huv⟩
  obtain ⟨hdisj, hunion, hfA, hfB⟩ := preimage_partition_of_image f hdisj' hunion'
  let eA : G.induce (S ∩ f ⁻¹' A') ≃g H.induce A' :=
    (induceImageIso f _).trans (induceCongrIso H hfA)
  let eB : G.induce (S ∩ f ⁻¹' B') ≃g H.induce B' :=
    (induceImageIso f _).trans (induceCongrIso H hfB)
  refine ⟨S ∩ f ⁻¹' A', S ∩ f ⁻¹' B', hdisj, hunion, eA.isPerfect_iff.mpr hA', ?_⟩
  rwa [cliqueNum_congr eB, cliqueNum_congr (induceImageIso f S)]

/-- Perfect divisibility is hereditary: every induced subgraph of a perfectly divisible graph is
perfectly divisible. -/
theorem IsPerfectlyDivisible.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsPerfectlyDivisible G) (S : Set V) : IsPerfectlyDivisible (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- Perfect divisibility is invariant under graph isomorphism. -/
theorem Iso.isPerfectlyDivisible_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsPerfectlyDivisible G ↔ IsPerfectlyDivisible H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Every finite perfect graph is perfectly divisible. -/
theorem IsPerfect.isPerfectlyDivisible {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : IsPerfectlyDivisible G := by
  rw [isPerfectlyDivisible_iff]; rintro S ⟨u, hu, _⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  refine ⟨S, ∅, Set.disjoint_empty S, Set.union_empty S, hG.induce S, ?_⟩
  rw [(G.induce ∅).cliqueNum_of_isEmpty]
  exact Nat.pos_of_ne_zero (G.induce S).cliqueNum_ne_zero_of_finite

private lemma colorable_add_of_union_univ {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hunion : A ∪ B = Set.univ) {m n : ℕ} (hA : (G.induce A).Colorable m)
    (hB : (G.induce B).Colorable n) : G.Colorable (m + n) := by
  classical
  obtain ⟨cA⟩ := hA; obtain ⟨cB⟩ := hB
  have hmemB : ∀ x : V, x ∉ A → x ∈ B := fun x hxA ↦ (hunion ▸ Set.mem_univ x).resolve_left hxA
  refine ⟨Coloring.mk (fun x ↦ if hx : x ∈ A then finSumFinEquiv (.inl (cA ⟨x, hx⟩))
    else finSumFinEquiv (.inr (cB ⟨x, hmemB x hx⟩))) ?_⟩
  intro x y hxy; split_ifs with hx hy hy
  · exact finSumFinEquiv.injective.ne (Sum.inl_injective.ne (cA.valid hxy))
  · exact finSumFinEquiv.injective.ne Sum.inl_ne_inr
  · exact finSumFinEquiv.injective.ne Sum.inr_ne_inl
  · exact finSumFinEquiv.injective.ne (Sum.inr_injective.ne (cB.valid hxy))

private lemma colorable_choose_succ_aux :
    ∀ ω : ℕ, ∀ {W : Type*} [Finite W] {H : SimpleGraph W},
      IsPerfectlyDivisible H → H.cliqueNum = ω → H.Colorable ((ω + 1).choose 2) := by
  intro ω; induction ω using Nat.strong_induction_on with
  | ind ω ih =>
    intro W _ H hH hω
    by_cases hempty : IsEmpty W; · exact Colorable.of_isEmpty _
    have : Nonempty W := not_isEmpty_iff.mp hempty
    by_cases hadj : ∃ u v : W, H.Adj u v
    · obtain ⟨u, v, huv⟩ := hadj
      obtain ⟨A, B, _, hunion, hA_perf, hB_lt⟩ := isPerfectlyDivisible_iff.mp hH Set.univ
        ⟨u, Set.mem_univ u, v, Set.mem_univ v, huv⟩
      rw [cliqueNum_congr (induceUnivIso H), hω] at hB_lt
      have hcolA : (H.induce A).Colorable ω :=
        (IsPerfect.colorable_cliqueNum hA_perf).mono (hω ▸ H.cliqueNum_induce_le A)
      have hcolB : (H.induce B).Colorable (ω.choose 2) :=
        (ih (H.induce B).cliqueNum hB_lt (hH.induce B) rfl).mono
          (Nat.choose_le_choose 2 (by omega))
      have hsum : ω + ω.choose 2 = (ω + 1).choose 2 := by
        simpa [Nat.add_comm] using (Nat.choose_succ_succ ω 1).symm
      exact hsum ▸ colorable_add_of_union_univ hunion hcolA hcolB
    · push Not at hadj
      have hbot : H = ⊥ := by ext x y; simp [hadj x y]
      have hω_pos : 1 ≤ ω := hω ▸ Nat.pos_of_ne_zero H.cliqueNum_ne_zero_of_finite
      have h1_le : 1 ≤ (ω + 1).choose 2 := by
        simpa using Nat.choose_le_choose 2 (show 2 ≤ ω + 1 by omega)
      rw [hbot]; exact Colorable.mono h1_le ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩

/-- **Hoàng's Quadratic $\chi$-Bound** (Hoàng, 2018): every finite perfectly divisible graph `G`
is $\binom{\omega(G) + 1}{2}$-colorable. -/
theorem IsPerfectlyDivisible.colorable_choose_succ {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsPerfectlyDivisible G) : G.Colorable ((G.cliqueNum + 1).choose 2) :=
  colorable_choose_succ_aux G.cliqueNum hG rfl

private lemma cliqueNum_induce_neighbor_lt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {u : V} (huS : u ∈ S) :
    (G.induce {w ∈ S | G.Adj u w}).cliqueNum < (G.induce S).cliqueNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let B : Set V := {w ∈ S | G.Adj u w}
  obtain ⟨K, hK⟩ := (G.induce B).exists_isNClique_cliqueNum
  let K' : Finset V := insert u (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hu_not : u ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    exact fun x _ hxu ↦ G.loopless.irrefl u (hxu ▸ x.2.2)
  have hK'_cl : G.IsClique (K' : Set V) := by
    rw [Finset.coe_insert, Finset.coe_map, isClique_insert]
    refine ⟨?_, fun y ⟨x, _, hxy⟩ _ ↦ hxy ▸ x.2.2⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hK.isClique ha hb (Subtype.val_injective.ne_iff.mp hne)
  have hsub : (K' : Set V) ⊆ S := by
    rintro x hx; rw [Finset.coe_insert, Finset.coe_map, Set.mem_insert_iff] at hx
    rcases hx with rfl | ⟨y, _, rfl⟩
    · exact huS
    · exact y.2.1
  have hle := card_le_cliqueNum_induce_of_isClique hK'_cl hsub
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_map, hK.card_eq] at hle
  exact Nat.lt_of_succ_le hle

private lemma isPerfect_induce_of_isolated {V : Type*} {G : SimpleGraph V} {A : Set V} {u : V}
    (huA : u ∈ A) (hiso : ∀ y ∈ A, y ≠ u → ¬ G.Adj u y)
    (hperf : (G.induce (A \ {u})).IsPerfect) : (G.induce A).IsPerfect := by
  classical
  let f : (Unit ⊕ (A \ {u} : Set V)) → A := fun | .inl _ => ⟨u, huA⟩ | .inr y => ⟨y.1, y.2.1⟩
  let iso : ((⊥ : SimpleGraph Unit) ⊕g G.induce (A \ {u})) ≃g G.induce A :=
    { toFun := f
      invFun := fun ⟨x, hxA⟩ ↦ if h : x = u then .inl () else .inr ⟨x, hxA, h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨y, hy⟩) <;> dsimp [f]
        · simp
        · have hne : y ≠ u := hy.2
          simp only [hne, ↓reduceDIte]
      right_inv := fun ⟨x, _⟩ ↦ by
        dsimp [f]
        by_cases h : x = u
        · subst h; simp
        · simp [h]
      map_rel_iff' := by
        rintro (⟨⟩ | ⟨x, hx⟩) (⟨⟩ | ⟨y, hy⟩) <;> dsimp [f]
        · simp
        · simp [hiso y hy.1 hy.2]
        · simp [show ¬ G.Adj x u from fun h ↦ hiso x hx.1 hx.2 h.symm]
        · simp }
  exact iso.isPerfect_iff.mp (IsPerfect.sum isChordal_bot.isPerfect hperf)

/-- Every finite $3K_1$-free graph (`G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))`) is
perfectly divisible. -/
theorem isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))) :
    IsPerfectlyDivisible G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [isPerfectlyDivisible_iff]
  rintro S ⟨u, huS, _, _, _⟩
  let B : Set V := {w ∈ S | G.Adj u w}
  let A : Set V := S \ B
  have huA : u ∈ A := ⟨huS, fun h ↦ G.loopless.irrefl u h.2⟩
  refine ⟨A, B, Set.disjoint_sdiff_left, Set.sdiff_union_of_subset (fun _ hw ↦ hw.1),
    isPerfect_induce_of_isolated huA (fun y hyA _ h ↦ hyA.2 ⟨hyA.1, h⟩) ?_,
    cliqueNum_induce_neighbor_lt huS⟩
  have htop : G.induce (A \ {u}) = ⊤ := by
    ext ⟨x, hxM⟩ ⟨y, hyM⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.ext_iff]
    refine ⟨G.ne_of_adj, fun hxy ↦ by_contra fun hnadj ↦ ?_⟩
    have hux : u ≠ x := Ne.symm hxM.2; have huy : u ≠ y := Ne.symm hyM.2
    have hnux : ¬ G.Adj u x := fun h ↦ hxM.1.2 ⟨hxM.1.1, h⟩
    have hnuy : ¬ G.Adj u y := fun h ↦ hyM.1.2 ⟨hyM.1.1, h⟩
    let I : Finset V := {u, x, y}
    have hI_indep : G.IsIndepSet (I : Set V) := fun a ha b hb hab hadj ↦ by
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [adj_comm]
    have hcard : I.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hux, huy]), Finset.card_pair hxy]
    have hle := hG.card_le_of_isIndepSet hI_indep; omega
  rw [htop]; exact isChordal_top.isPerfect

end PerfectlyDivisible

/-! ### 3. Minimally Non-Perfectly Divisible (MNPD) Graphs -/

section MinNonPerfectlyDivisible

/-- A simple graph `G : SimpleGraph V` is *minimally non-perfectly divisible* (MNPD) if `G` is not
perfectly divisible, while every proper induced subgraph `G.induce S` (`S ≠ Set.univ`) is perfectly
divisible. -/
@[expose] def IsMinNonPerfectlyDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsPerfectlyDivisible G ∧ ∀ S : Set V, S ≠ Set.univ → IsPerfectlyDivisible (G.induce S)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible`. -/
theorem isMinNonPerfectlyDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsMinNonPerfectlyDivisible G =
      (¬ IsPerfectlyDivisible G ∧
        ∀ S : Set V, S ≠ Set.univ → IsPerfectlyDivisible (G.induce S)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMinNonPerfectlyDivisible`. -/
@[grind =]
theorem isMinNonPerfectlyDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsMinNonPerfectlyDivisible G ↔
      ¬ IsPerfectlyDivisible G ∧
        ∀ S : Set V, S ≠ Set.univ → IsPerfectlyDivisible (G.induce S) := Iff.rfl

private lemma Iso.isMinNonPerfectlyDivisible {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsMinNonPerfectlyDivisible G) : IsMinNonPerfectlyDivisible H := by
  refine ⟨(Iso.isPerfectlyDivisible_iff e).not.mp hG.1, fun S hS ↦ ?_⟩
  have hpre : e ⁻¹' S ≠ Set.univ := fun huniv ↦ hS <| Set.eq_univ_of_forall fun y ↦ by
    have : e.symm y ∈ e ⁻¹' S := huniv ▸ Set.mem_univ _; simpa using this
  let iso : G.induce (e ⁻¹' S) ≃g H.induce S :=
    (induceImageIso e.toEmbedding (e ⁻¹' S)).trans
      (induceCongrIso H (e.surjective.image_preimage S))
  exact (Iso.isPerfectlyDivisible_iff iso).mp (hG.2 _ hpre)

/-- Minimal non-perfect divisibility is invariant under graph isomorphism. -/
theorem Iso.isMinNonPerfectlyDivisible_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMinNonPerfectlyDivisible G ↔ IsMinNonPerfectlyDivisible H :=
  ⟨Iso.isMinNonPerfectlyDivisible e, Iso.isMinNonPerfectlyDivisible e.symm⟩

/-- Every finite graph that is not perfectly divisible contains an induced subgraph that is
minimally non-perfectly divisible. -/
theorem exists_induce_isMinNonPerfectlyDivisible {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ¬ IsPerfectlyDivisible G) :
    ∃ S : Set V, IsMinNonPerfectlyDivisible (G.induce S) := by
  suffices ∀ n : ℕ, ∀ S : Set V, S.ncard = n → ¬ IsPerfectlyDivisible (G.induce S) →
      ∃ T : Set V, IsMinNonPerfectlyDivisible (G.induce T) from
    this (Set.univ : Set V).ncard Set.univ rfl
      ((Iso.isPerfectlyDivisible_iff (induceUnivIso G)).not.mpr h)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    by_cases hmin : ∀ U : Set S, U ≠ Set.univ → IsPerfectlyDivisible ((G.induce S).induce U)
    · exact ⟨S, hS, hmin⟩
    · push Not at hmin; obtain ⟨U, hU_ne, hU_not⟩ := hmin
      let T : Set V := Subtype.val '' U
      have hT_not :=
        (Iso.isPerfectlyDivisible_iff (induceInduceIso G S U)).not.mp hU_not
      obtain ⟨x, hxU⟩ : ∃ x : S, x ∉ U := by
        by_contra! hall; exact hU_ne (Set.eq_univ_of_forall hall)
      have hssub : T ⊂ S := Set.ssubset_iff_subset_ne.mpr
        ⟨by rintro _ ⟨y, _, rfl⟩; exact y.2, fun hTS ↦ hxU <| by
          have hxT : x.1 ∈ T := by rw [hTS]; exact x.2
          obtain ⟨y, hyU, hyx⟩ := hxT; exact Subtype.ext hyx ▸ hyU⟩
      exact ih T.ncard (hcard ▸ Set.ncard_lt_ncard hssub (Set.toFinite S)) T rfl hT_not

private lemma image_subtype_partition {V : Type*} {S : Set V} {A' B' : Set S}
    (hdisj : Disjoint A' B') (hunion : A' ∪ B' = Set.univ) :
    Disjoint (Subtype.val '' A') (Subtype.val '' B') ∧
      (Subtype.val '' A') ∪ (Subtype.val '' B') = S := by
  refine ⟨Set.disjoint_left.mpr fun x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ ↦
    Set.disjoint_left.mp hdisj ha (Subtype.ext (hax.trans hbx.symm) ▸ hb), ?_⟩
  ext x; refine ⟨fun h ↦ h.elim (fun ⟨a, _, hax⟩ ↦ hax ▸ a.2) (fun ⟨b, _, hbx⟩ ↦ hbx ▸ b.2),
    fun hxS ↦ ?_⟩
  have hmem : (⟨x, hxS⟩ : S) ∈ A' ∪ B' := by rw [hunion]; exact Set.mem_univ _
  exact hmem.imp (fun ha ↦ ⟨⟨x, hxS⟩, ha, rfl⟩) (fun hb ↦ ⟨⟨x, hxS⟩, hb, rfl⟩)

private lemma unpack_induce_isPerfectlyDivisible {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS_pd : IsPerfectlyDivisible (G.induce S)) (hS_ne : S.Nonempty) :
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
      (G.induce A).IsPerfect ∧ (G.induce B).cliqueNum < (G.induce S).cliqueNum := by
  obtain ⟨A', B', hdisj, hunion, hA', hB'⟩ :=
    (isPerfectlyDivisible_iff_forall_nonempty.mp hS_pd) Set.univ
      (let ⟨x, hx⟩ := hS_ne; ⟨⟨x, hx⟩, Set.mem_univ _⟩)
  obtain ⟨hdisjAB, hunionAB⟩ := image_subtype_partition hdisj hunion
  rw [cliqueNum_congr (induceInduceIso G S B'), cliqueNum_congr (induceUnivIso (G.induce S))] at hB'
  exact ⟨Subtype.val '' A', Subtype.val '' B', hdisjAB, hunionAB,
    (induceInduceIso G S A').isPerfect_iff.mp hA', hB'⟩

/-- **Hoàng's Antineighborhood Lemma** (Hoàng, 2018, Lemma 7.1): in any finite minimally
non-perfectly divisible graph `G`, the antineighborhood `({v} ∪ G.neighborSet v)ᶜ` of every vertex
`v` induces an imperfect subgraph. -/
theorem IsMinNonPerfectlyDivisible.not_isPerfect_compl_neighborSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonPerfectlyDivisible G) (v : V) :
    ¬ (G.induce ({v} ∪ G.neighborSet v)ᶜ).IsPerfect := fun hperf ↦ hG.1 <| by
  rw [isPerfectlyDivisible_iff]; rintro S ⟨u, huS, _, _, _⟩
  by_cases hS : S = Set.univ
  · subst hS
    let B : Set V := {x ∈ (Set.univ : Set V) | G.Adj v x}
    let A : Set V := Set.univ \ B
    have hvA : v ∈ A := ⟨Set.mem_univ v, fun h ↦ G.loopless.irrefl v h.2⟩
    have hdiff : A \ {v} = ({v} ∪ G.neighborSet v)ᶜ := by
      ext x; simp only [A, B, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
        Set.mem_compl_iff, Set.mem_union, mem_neighborSet]; tauto
    exact ⟨A, B, Set.disjoint_sdiff_left, Set.sdiff_union_of_subset (Set.subset_univ B),
      isPerfect_induce_of_isolated hvA (fun y hyA _ h ↦ hyA.2 ⟨Set.mem_univ y, h⟩) (hdiff ▸ hperf),
      cliqueNum_induce_neighbor_lt (Set.mem_univ v)⟩
  · exact unpack_induce_isPerfectlyDivisible (hG.2 S hS) ⟨u, huS⟩

/-- **Hoàng's $3K_1$ Lemma** (Hoàng, 2018, Lemma 7.3): no finite minimally non-perfectly divisible
graph is $3K_1$-free. -/
theorem IsMinNonPerfectlyDivisible.not_isInducedSubgraphFree_bot_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonPerfectlyDivisible G) :
    ¬ G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) :=
  fun hfree ↦ hG.1 (isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three hfree)

private lemma cliqueNum_union_module_split {V : Type*} [Finite V] {G : SimpleGraph V}
    {H C X Y : Set V} (hmod : G.IsModule H) (hC : C ⊆ Hᶜ) (hX : X ⊆ H) (hY : Y ⊆ H) :
    ((G.induce X).cliqueNum ≤ (G.induce Y).cliqueNum →
      (G.induce (C ∪ X)).cliqueNum ≤ (G.induce (C ∪ Y)).cliqueNum) ∧
    ((G.induce C).cliqueNum < G.cliqueNum → (G.induce X).cliqueNum < (G.induce H).cliqueNum →
      (G.induce (C ∪ X)).cliqueNum < G.cliqueNum) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have key : ∀ {Z : Set V}, Z ⊆ H →
      ∃ kC kX : ℕ, (G.induce (C ∪ X)).cliqueNum = kC + kX ∧
        kC ≤ (G.induce C).cliqueNum ∧ kX ≤ (G.induce X).cliqueNum ∧
        (1 ≤ kX → kC + (G.induce Z).cliqueNum ≤ (G.induce (C ∪ Z)).cliqueNum) := fun {Z} hZ ↦ by
    obtain ⟨K, hK⟩ := (G.induce (C ∪ X)).exists_isNClique_cliqueNum
    let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
    let KC : Finset V := K'.filter (· ∈ C)
    let KX : Finset V := K'.filter (· ∈ X)
    have hdisjCX : Disjoint C X := Set.disjoint_left.mpr fun v hvC hvX ↦ hC hvC (hX hvX)
    have hdisjK : Disjoint KC KX := Finset.disjoint_left.mpr fun v hvC hvX ↦
      Set.disjoint_left.mp hdisjCX (Finset.mem_filter.mp hvC).2 (Finset.mem_filter.mp hvX).2
    have hunionK : KC ∪ KX = K' := by
      ext v; simp only [KC, KX, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
      obtain ⟨⟨_, hvCX⟩, _, rfl⟩ := Finset.mem_map.mp hv
      exact hvCX.imp (⟨hv, ·⟩) (⟨hv, ·⟩)
    have hK'_cl : G.IsClique (K' : Set V) := by
      rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact hK.isClique ha hb (Subtype.val_injective.ne_iff.mp hne)
    refine ⟨KC.card, KX.card, ?_,
      card_le_cliqueNum_induce_of_isClique
        (hK'_cl.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        (fun _ hv ↦ (Finset.mem_filter.mp hv).2),
      card_le_cliqueNum_induce_of_isClique
        (hK'_cl.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        (fun _ hv ↦ (Finset.mem_filter.mp hv).2), fun hpos ↦ ?_⟩
    · rw [← hK.card_eq, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      change K'.card = KC.card + KX.card; rw [← hunionK, Finset.card_union_of_disjoint hdisjK]
    · obtain ⟨x₀, hx₀KX⟩ := Finset.card_pos.mp hpos
      obtain ⟨hx₀K', hx₀X⟩ := Finset.mem_filter.mp hx₀KX
      obtain ⟨MZ, hMZ⟩ := (G.induce Z).exists_isNClique_cliqueNum
      let MZ' : Finset V := MZ.map ⟨Subtype.val, Subtype.val_injective⟩
      have hdisjCZ : Disjoint KC MZ' := Finset.disjoint_left.mpr fun v hvC hvZ ↦ by
        obtain ⟨⟨z, hzZ⟩, _, rfl⟩ := Finset.mem_map.mp hvZ
        exact hC (Finset.mem_filter.mp hvC).2 (hZ hzZ)
      have hUZ_cl : G.IsClique ((KC ∪ MZ' : Finset V) : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp ha with haC | haZ <;>
          rcases Finset.mem_union.mp hb with hbC | hbZ
        · exact hK'_cl (Finset.mem_filter.mp haC).1 (Finset.mem_filter.mp hbC).1 hab
        · obtain ⟨⟨z, hzZ⟩, _, rfl⟩ := Finset.mem_map.mp hbZ
          have ha_notH : a ∉ H := hC (Finset.mem_filter.mp haC).2
          exact (hmod.adj_iff ha_notH (hX hx₀X) (hZ hzZ)).mp
            (hK'_cl (Finset.mem_filter.mp haC).1 hx₀K' (fun h ↦ ha_notH (h ▸ hX hx₀X)))
        · obtain ⟨⟨z, hzZ⟩, _, rfl⟩ := Finset.mem_map.mp haZ
          have hb_notH : b ∉ H := hC (Finset.mem_filter.mp hbC).2
          exact ((hmod.adj_iff hb_notH (hX hx₀X) (hZ hzZ)).mp
            (hK'_cl (Finset.mem_filter.mp hbC).1 hx₀K' (fun h ↦ hb_notH (h ▸ hX hx₀X)))).symm
        · obtain ⟨a', ha'M, rfl⟩ := Finset.mem_map.mp haZ
          obtain ⟨b', hb'M, rfl⟩ := Finset.mem_map.mp hbZ
          exact hMZ.isClique ha'M hb'M (Subtype.val_injective.ne_iff.mp hab)
      have hUZ_sub : ((KC ∪ MZ' : Finset V) : Set V) ⊆ C ∪ Z := fun v hv ↦
        (Finset.mem_union.mp hv).elim (fun h ↦ Or.inl (Finset.mem_filter.mp h).2)
          (fun h ↦ by obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_map.mp h; exact Or.inr hz)
      have hle := card_le_cliqueNum_induce_of_isClique hUZ_cl hUZ_sub
      rwa [Finset.card_union_of_disjoint hdisjCZ, Finset.card_map, hMZ.card_eq] at hle
  refine ⟨fun hXY ↦ ?_, fun hC_lt hX_lt ↦ ?_⟩
  · obtain ⟨kC, kX, heq, hkC, hkX, hsum⟩ := key hY
    have hCY := cliqueNum_le_of_embedding
      (induceMonoEmbedding G (Set.subset_union_left (s := C) (t := Y)))
    by_cases hkX0 : kX = 0 <;> [omega; (have := hsum (by omega); omega)]
  · obtain ⟨kC, kX, heq, hkC, hkX, hsum⟩ := key (Set.Subset.rfl : H ⊆ H)
    have hCH := G.cliqueNum_induce_le (C ∪ H)
    by_cases hkX0 : kX = 0 <;> [omega; (have := hsum (by omega); omega)]

private lemma isPerfect_induce_replace_module {V : Type*} [Finite V] {G : SimpleGraph V}
    {H C HA A₁ : Set V} {k₀ : V} (hmod : G.IsModule H) (hC : C ⊆ Hᶜ) (hHA : HA ⊆ H)
    (hk₀H : k₀ ∈ H) (hCA₁ : C ∪ {k₀} ⊆ A₁) (hA₁ : (G.induce A₁).IsPerfect)
    (hHA_perf : (G.induce HA).IsPerfect) : (G.induce (C ∪ HA)).IsPerfect := by
  classical
  let A₀ : Set V := C ∪ {k₀}
  have hA₀_perf : (G.induce A₀).IsPerfect := (induceMonoEmbedding G hCA₁).isPerfect hA₁
  let P : A₀ → Set V := fun x ↦ if x.1 = k₀ then HA else {x.1}
  have mem_P_pos : ∀ {x : A₀} {y : V}, x.1 = k₀ → (y ∈ P x ↔ y ∈ HA) := fun h ↦ by simp [P, h]
  have mem_P_neg : ∀ {x : A₀} {y : V}, x.1 ≠ k₀ → (y ∈ P x ↔ y = x.1) := fun h ↦ by simp [P, h]
  let F : ∀ x : A₀, SimpleGraph (P x) := fun x ↦ G.induce (P x)
  have hF_perf : ∀ x : A₀, (F x).IsPerfect := fun x ↦ by
    by_cases hxk : x.1 = k₀
    · exact (induceCongrIso G (show P x = HA by simp [P, hxk])).isPerfect_iff.mpr hHA_perf
    · have hbot : F x = ⊥ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [F, comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
        rw [(mem_P_neg hxk).mp ha, (mem_P_neg hxk).mp hb]; exact G.loopless.irrefl _
      rw [hbot]; exact isChordal_bot.isPerfect
  have hP_sub : ∀ (x : A₀) (w : P x), w.1 ∈ C ∪ HA := fun x w ↦ by
    by_cases hxk : x.1 = k₀
    · exact Or.inr ((mem_P_pos hxk).mp w.2)
    · exact Or.inl (((mem_P_neg hxk).mp w.2) ▸ x.2.resolve_right hxk)
  let fromA : (C ∪ HA : Set V) → Σ x : A₀, P x := fun ⟨y, hy⟩ ↦
    if hyH : y ∈ H then
      ⟨⟨k₀, Or.inr rfl⟩, ⟨y, (mem_P_pos rfl).mpr (hy.resolve_left fun h ↦ hC h hyH)⟩⟩
    else
      have hyk : y ≠ k₀ := fun h ↦ hyH (h ▸ hk₀H)
      ⟨⟨y, Or.inl (hy.resolve_right fun h ↦ hyH (hHA h))⟩, ⟨y, (mem_P_neg hyk).mpr rfl⟩⟩
  let iso : (G.induce A₀).subst F ≃g G.induce (C ∪ HA) :=
    { toFun := fun ⟨x, w⟩ ↦ ⟨w.1, hP_sub x w⟩
      invFun := fromA
      left_inv := fun ⟨⟨x, hxA₀⟩, ⟨y, hy⟩⟩ ↦ by
        by_cases hxk : x = k₀
        · subst hxk; have hyH : y ∈ H := hHA ((mem_P_pos rfl).mp hy)
          simp only [fromA, hyH, ↓reduceDIte]
        · obtain rfl : y = x := (mem_P_neg hxk).mp hy
          have hyH : y ∉ H := hC (hxA₀.resolve_right hxk)
          simp only [fromA, hyH, ↓reduceDIte]
      right_inv := fun ⟨y, hy⟩ ↦ by
        let proj : (Σ x : A₀, P x) → (C ∪ HA : Set V) := fun ⟨x, w⟩ ↦ ⟨w.1, hP_sub x w⟩
        change proj (fromA ⟨y, hy⟩) = ⟨y, hy⟩
        by_cases hyH : y ∈ H <;> simp [fromA, hyH, proj]
      map_rel_iff' := by
        rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
        change G.Adj w₁.1 w₂.1 ↔ ((G.induce A₀).subst F).Adj ⟨x₁, w₁⟩ ⟨x₂, w₂⟩
        rcases eq_or_ne x₁ x₂ with rfl | hne_idx
        · exact (subst_adj_mk_same (Q := G.induce A₀) (H := F)).symm
        · rw [subst_adj_mk_of_ne hne_idx]; change G.Adj w₁.1 w₂.1 ↔ G.Adj x₁.1 x₂.1
          by_cases h1 : x₁.1 = k₀ <;> by_cases h2 : x₂.1 = k₀
          · exact (hne_idx (Subtype.ext (h1.trans h2.symm))).elim
          · rw [(mem_P_neg h2).mp w₂.2, h1]
            exact hmod.adj_iff_left (hC (x₂.2.resolve_right h2))
              (hHA ((mem_P_pos h1).mp w₁.2)) hk₀H
          · rw [(mem_P_neg h1).mp w₁.2, h2]
            exact hmod.adj_iff (hC (x₁.2.resolve_right h1))
              (hHA ((mem_P_pos h2).mp w₂.2)) hk₀H
          · rw [(mem_P_neg h1).mp w₁.2, (mem_P_neg h2).mp w₂.2] }
  exact iso.isPerfect_iff.mp (IsPerfect.subst hA₀_perf hF_perf)

/-- **Homogeneous-Set Clique Theorem for MNPD Graphs** (Hoàng, 2018, Lemma 7.2;
Karthick–Kaufmann–Sivaraman, 2022, Lemma 2.2): every proper nontrivial module `H` of a finite
minimally non-perfectly divisible graph `G` is a clique in `G`. -/
theorem IsMinNonPerfectlyDivisible.isClique_of_isModule {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsMinNonPerfectlyDivisible G) {H : Set V}
    (hmod : G.IsModule H) (hnt : H.Nontrivial) (hne : H ≠ Set.univ) : G.IsClique H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_contra hnot_cl
  obtain ⟨s₀, hs₀⟩ := (G.induce H).exists_isNClique_cliqueNum
  let K₀ : Set V := Subtype.val '' (s₀ : Set H)
  have hK₀_sub : K₀ ⊆ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hK₀_cl : G.IsClique K₀ := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne'
    exact hs₀.isClique ha hb (Subtype.val_injective.ne_iff.mp hne')
  have hK₀_clNum : (G.induce K₀).cliqueNum = (G.induce H).cliqueNum := by
    refine le_antisymm (cliqueNum_le_of_embedding (induceMonoEmbedding G hK₀_sub)) ?_
    rw [← cliqueNum_congr (induceInduceIso G H (s₀ : Set H))]
    have htop : (G.induce H).induce (s₀ : Set H) = ⊤ := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.ext_iff]
      exact ⟨fun hadj h ↦ G.ne_of_adj hadj h,
        fun hne' ↦ hs₀.isClique ha hb (Subtype.ext_iff.not.mpr hne')⟩
    rw [htop, cliqueNum_top, Nat.card_eq_fintype_card]; simp [hs₀.card_eq]
  obtain ⟨h_out, hh_outH, hh_outK⟩ : ∃ x ∈ H, x ∉ K₀ := by
    by_contra! hall; exact hnot_cl (Set.Subset.antisymm hall hK₀_sub ▸ hK₀_cl)
  let S : Set V := Hᶜ ∪ K₀
  have hS_ne_univ : S ≠ Set.univ := fun huniv ↦ by
    have hmem : h_out ∈ Hᶜ ∪ K₀ := by change h_out ∈ S; rw [huniv]; exact Set.mem_univ _
    exact hmem.elim (fun hh ↦ hh hh_outH) hh_outK
  have hS_clNum : (G.induce S).cliqueNum = G.cliqueNum := by
    apply le_antisymm (G.cliqueNum_induce_le S)
    have hle := (cliqueNum_union_module_split hmod Set.Subset.rfl Set.Subset.rfl hK₀_sub).1
      hK₀_clNum.symm.le
    rwa [Set.compl_union_self, cliqueNum_congr (induceUnivIso G)] at hle
  have hS_nonempty : S.Nonempty := by
    have : Nonempty H := hnt.nonempty.to_subtype
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (hs₀.card_eq.symm ▸ Nat.pos_of_ne_zero (G.induce H).cliqueNum_ne_zero_of_finite)
    exact ⟨z.1, Or.inr ⟨z, hz, rfl⟩⟩
  obtain ⟨A₁, B₁, hdisj₁, hunion₁, hA₁_perf, hB₁_lt⟩ :=
    unpack_induce_isPerfectlyDivisible (hG.2 S hS_ne_univ) hS_nonempty
  rw [hS_clNum] at hB₁_lt
  obtain ⟨HA, HB, hdisjH, hunionH, hHA_perf, hHB_lt⟩ :=
    unpack_induce_isPerfectlyDivisible (hG.2 H hne) hnt.nonempty
  refine hG.1 (isPerfectlyDivisible_iff.mpr fun U ⟨u, huU, _, _, _⟩ ↦ ?_)
  by_cases hU : U = Set.univ
  · subst hU; rw [cliqueNum_congr (induceUnivIso G)]
    have hAK_sub : A₁ \ K₀ ⊆ Hᶜ := fun x hx ↦ by
      have hxS : x ∈ Hᶜ ∪ K₀ := by change x ∈ S; rw [← hunion₁]; exact Or.inl hx.1
      exact hxS.resolve_right hx.2
    have hBK_sub : B₁ \ K₀ ⊆ Hᶜ := fun x hx ↦ by
      have hxS : x ∈ Hᶜ ∪ K₀ := by change x ∈ S; rw [← hunion₁]; exact Or.inr hx.1
      exact hxS.resolve_right hx.2
    by_cases hKA : (K₀ ∩ A₁).Nonempty
    · obtain ⟨k₀, hk₀K, hk₀A⟩ := hKA
      have hHA_sub : HA ⊆ H := hunionH ▸ Set.subset_union_left
      have hHB_sub : HB ⊆ H := hunionH ▸ Set.subset_union_right
      have hdisjAB : Disjoint ((A₁ \ K₀) ∪ HA) ((B₁ \ K₀) ∪ HB) :=
        Set.disjoint_left.mpr fun x hxA hxB ↦ by
          rcases hxA with hxAK | hxHA <;> rcases hxB with hxBK | hxHB
          · exact Set.disjoint_left.mp hdisj₁ hxAK.1 hxBK.1
          · exact hAK_sub hxAK (hHB_sub hxHB)
          · exact hBK_sub hxBK (hHA_sub hxHA)
          · exact Set.disjoint_left.mp hdisjH hxHA hxHB
      have hunionAB : ((A₁ \ K₀) ∪ HA) ∪ ((B₁ \ K₀) ∪ HB) = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true, Set.mem_union]
        by_cases hxH : x ∈ H
        · have hxH' : x ∈ HA ∪ HB := by rwa [hunionH]
          exact hxH'.imp Or.inr Or.inr
        · have hxK : x ∉ K₀ := fun h ↦ hxH (hK₀_sub h)
          have hxAB : x ∈ A₁ ∪ B₁ := by rw [hunion₁]; exact Or.inl hxH
          exact hxAB.imp (fun h ↦ Or.inl ⟨h, hxK⟩) (fun h ↦ Or.inl ⟨h, hxK⟩)
      have hBK_lt : (G.induce (B₁ \ K₀)).cliqueNum < G.cliqueNum :=
        lt_of_le_of_lt (cliqueNum_le_of_embedding (induceMonoEmbedding G Set.sdiff_subset)) hB₁_lt
      exact ⟨(A₁ \ K₀) ∪ HA, (B₁ \ K₀) ∪ HB, hdisjAB, hunionAB,
        isPerfect_induce_replace_module hmod hAK_sub hHA_sub (hK₀_sub hk₀K)
          (Set.union_subset Set.sdiff_subset (Set.singleton_subset_iff.mpr hk₀A))
          hA₁_perf hHA_perf,
        (cliqueNum_union_module_split hmod hBK_sub hHB_sub Set.Subset.rfl).2 hBK_lt hHB_lt⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKA
      have hK₀_sub_B₁ : K₀ ⊆ B₁ := fun x hxK ↦ by
        have hxAB : x ∈ A₁ ∪ B₁ := by rw [hunion₁]; exact Or.inr hxK
        exact hxAB.resolve_left fun hxA ↦ Set.eq_empty_iff_forall_notMem.mp hKA x ⟨hxK, hxA⟩
      have hA₁_sub_Hc : A₁ ⊆ Hᶜ := fun x hxA ↦ by
        have hxS : x ∈ Hᶜ ∪ K₀ := by change x ∈ S; rw [← hunion₁]; exact Or.inl hxA
        exact hxS.resolve_right fun hxK ↦ Set.eq_empty_iff_forall_notMem.mp hKA x ⟨hxK, hxA⟩
      let B : Set V := (B₁ \ K₀) ∪ H
      have hdisjAB : Disjoint A₁ B := Set.disjoint_left.mpr fun x hxA hxB ↦
        hxB.elim (fun hxBK ↦ Set.disjoint_left.mp hdisj₁ hxA hxBK.1) (fun hxH ↦ hA₁_sub_Hc hxA hxH)
      have hunionAB : A₁ ∪ B = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true, B, Set.mem_union]
        by_cases hxH : x ∈ H; · exact Or.inr (Or.inr hxH)
        have hxK : x ∉ K₀ := fun h ↦ hxH (hK₀_sub h)
        have hxAB : x ∈ A₁ ∪ B₁ := by rw [hunion₁]; exact Or.inl hxH
        exact hxAB.imp id (fun h ↦ Or.inl ⟨h, hxK⟩)
      have hB_le : (G.induce B).cliqueNum ≤ (G.induce B₁).cliqueNum := by
        have hle := (cliqueNum_union_module_split hmod hBK_sub Set.Subset.rfl hK₀_sub).1
          hK₀_clNum.ge
        rwa [Set.sdiff_union_of_subset hK₀_sub_B₁] at hle
      exact ⟨A₁, B, hdisjAB, hunionAB, hA₁_perf, lt_of_le_of_lt hB_le hB₁_lt⟩
  · exact unpack_induce_isPerfectlyDivisible (hG.2 U hU) ⟨u, huU⟩

end MinNonPerfectlyDivisible

/-! ### 4. `2`-Divisible Graphs and `cycleGraph 5` Separation -/

section TwoDivisible

/-- A simple graph `G : SimpleGraph V` is *`2`-divisible* (Hoàng, 2018; Chudnovsky–Sivaraman, 2019)
if every induced subgraph `G.induce S` with at least one edge admits a vertex partition
`S = A ⊔ B` with `(G.induce A).cliqueNum < (G.induce S).cliqueNum` and
`(G.induce B).cliqueNum < (G.induce S).cliqueNum`. -/
@[expose] def IsTwoDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
      (G.induce A).cliqueNum < (G.induce S).cliqueNum ∧
      (G.induce B).cliqueNum < (G.induce S).cliqueNum

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwoDivisible`. -/
theorem isTwoDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsTwoDivisible G =
      (∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
        ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
          (G.induce A).cliqueNum < (G.induce S).cliqueNum ∧
          (G.induce B).cliqueNum < (G.induce S).cliqueNum) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsTwoDivisible`. -/
@[grind =]
theorem isTwoDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsTwoDivisible G ↔
      ∀ S : Set V, (∃ u ∈ S, ∃ v ∈ S, G.Adj u v) →
        ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
          (G.induce A).cliqueNum < (G.induce S).cliqueNum ∧
          (G.induce B).cliqueNum < (G.induce S).cliqueNum := Iff.rfl

/-- `2`-divisibility pulls back along induced graph embeddings `G ↪g H`. -/
theorem IsTwoDivisible.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsTwoDivisible H) (f : G ↪g H) : IsTwoDivisible G := by
  rw [isTwoDivisible_iff]; rintro S ⟨u, hu, v, hv, huv⟩
  obtain ⟨A', B', hdisj', hunion', hA', hB'⟩ := isTwoDivisible_iff.mp hH (f '' S)
    ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.map_adj_iff.mpr huv⟩
  obtain ⟨hdisj, hunion, hfA, hfB⟩ := preimage_partition_of_image f hdisj' hunion'
  rw [← cliqueNum_congr ((induceImageIso f _).trans (induceCongrIso H hfA)),
    ← cliqueNum_congr (induceImageIso f S)] at hA'
  rw [← cliqueNum_congr ((induceImageIso f _).trans (induceCongrIso H hfB)),
    ← cliqueNum_congr (induceImageIso f S)] at hB'
  exact ⟨S ∩ f ⁻¹' A', S ∩ f ⁻¹' B', hdisj, hunion, hA', hB'⟩

/-- `2`-divisibility is hereditary: every induced subgraph of a `2`-divisible graph is
`2`-divisible. -/
theorem IsTwoDivisible.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsTwoDivisible G) (S : Set V) : IsTwoDivisible (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- `2`-divisibility is invariant under graph isomorphism. -/
theorem Iso.isTwoDivisible_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsTwoDivisible G ↔ IsTwoDivisible H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private lemma two_le_cliqueNum_induce_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) :
    2 ≤ (G.induce S).cliqueNum := by
  classical
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
    rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
    exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ huv⟩
  have hsub : (({u, v} : Finset V) : Set V) ⊆ S := by
    rw [Finset.coe_insert, Finset.coe_singleton]; exact Set.pair_subset hu hv
  simpa [Finset.card_pair huv.ne] using card_le_cliqueNum_induce_of_isClique hcl hsub

private lemma cliqueNum_induce_le_one_of_forall_not_adj {V : Type*} {G : SimpleGraph V}
    {T : Set V} (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) : (G.induce T).cliqueNum ≤ 1 := by
  obtain ⟨K, hK⟩ := (G.induce T).exists_isNClique_cliqueNum; rw [← hK.card_eq]
  by_contra! hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  exact hT a.1 a.2 b.1 b.2 (hK.isClique ha hb hab)

/-- Every finite `2`-colorable (bipartite) simple graph is `2`-divisible. -/
theorem Colorable.isTwoDivisible_of_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Colorable 2) : IsTwoDivisible G := by
  obtain ⟨c⟩ := hG; rw [isTwoDivisible_iff]; rintro S ⟨u, huS, v, hvS, huv⟩
  let A : Set V := {x ∈ S | c x = 0}
  let B : Set V := {x ∈ S | c x ≠ 0}
  have hcl_two := two_le_cliqueNum_induce_of_adj huS hvS huv
  have hA_le : (G.induce A).cliqueNum ≤ 1 := cliqueNum_induce_le_one_of_forall_not_adj
    fun _ hx _ hy hadj ↦ c.valid hadj (hx.2.trans hy.2.symm)
  have hB_le : (G.induce B).cliqueNum ≤ 1 := cliqueNum_induce_le_one_of_forall_not_adj
    fun x hx y hy hadj ↦ by
      have hx0 : (c x).val ≠ 0 := fun h ↦ hx.2 (Fin.ext h)
      have hy0 : (c y).val ≠ 0 := fun h ↦ hy.2 (Fin.ext h)
      have := (c x).isLt; have := (c y).isLt; exact c.valid hadj (Fin.ext (by omega))
  refine ⟨A, B, Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB.2 hxA.2, ?_,
    lt_of_le_of_lt hA_le hcl_two, lt_of_le_of_lt hB_le hcl_two⟩
  ext x; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hxS ↦ (em (c x = 0)).imp (⟨hxS, ·⟩) (⟨hxS, ·⟩)⟩

/-- A simple graph `G : SimpleGraph V` is *minimally non-`2`-divisible* if `G` is not `2`-divisible,
while every proper induced subgraph `G.induce S` (`S ≠ Set.univ`) is `2`-divisible. -/
@[expose] def IsMinNonTwoDivisible {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ IsTwoDivisible G ∧ ∀ S : Set V, S ≠ Set.univ → IsTwoDivisible (G.induce S)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMinNonTwoDivisible`. -/
theorem isMinNonTwoDivisible_def {V : Type*} (G : SimpleGraph V) :
    IsMinNonTwoDivisible G =
      (¬ IsTwoDivisible G ∧ ∀ S : Set V, S ≠ Set.univ → IsTwoDivisible (G.induce S)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMinNonTwoDivisible`. -/
@[grind =]
theorem isMinNonTwoDivisible_iff {V : Type*} {G : SimpleGraph V} :
    IsMinNonTwoDivisible G ↔
      ¬ IsTwoDivisible G ∧ ∀ S : Set V, S ≠ Set.univ → IsTwoDivisible (G.induce S) := Iff.rfl

private lemma Iso.isMinNonTwoDivisible {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsMinNonTwoDivisible G) : IsMinNonTwoDivisible H := by
  refine ⟨(Iso.isTwoDivisible_iff e).not.mp hG.1, fun S hS ↦ ?_⟩
  have hpre : e ⁻¹' S ≠ Set.univ := fun huniv ↦ hS <| Set.eq_univ_of_forall fun y ↦ by
    have : e.symm y ∈ e ⁻¹' S := huniv ▸ Set.mem_univ _; simpa using this
  let iso : G.induce (e ⁻¹' S) ≃g H.induce S :=
    (induceImageIso e.toEmbedding (e ⁻¹' S)).trans
      (induceCongrIso H (e.surjective.image_preimage S))
  exact (Iso.isTwoDivisible_iff iso).mp (hG.2 _ hpre)

/-- Minimal non-`2`-divisibility is invariant under graph isomorphism. -/
theorem Iso.isMinNonTwoDivisible_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsMinNonTwoDivisible G ↔ IsMinNonTwoDivisible H :=
  ⟨Iso.isMinNonTwoDivisible e, Iso.isMinNonTwoDivisible e.symm⟩

private lemma unpack_induce_isTwoDivisible {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS_td : IsTwoDivisible (G.induce S)) (hadj : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v) :
    ∃ A B : Set V, Disjoint A B ∧ A ∪ B = S ∧
      (G.induce A).cliqueNum < (G.induce S).cliqueNum ∧
      (G.induce B).cliqueNum < (G.induce S).cliqueNum := by
  obtain ⟨u, huS, v, hvS, huv⟩ := hadj
  obtain ⟨A', B', hdisj, hunion, hA', hB'⟩ := (isTwoDivisible_iff.mp hS_td) Set.univ
    ⟨⟨u, huS⟩, Set.mem_univ _, ⟨v, hvS⟩, Set.mem_univ _, huv⟩
  obtain ⟨hdisjAB, hunionAB⟩ := image_subtype_partition hdisj hunion
  rw [cliqueNum_congr (induceUnivIso (G.induce S)),
    cliqueNum_congr (induceInduceIso G S A')] at hA'
  rw [cliqueNum_congr (induceUnivIso (G.induce S)),
    cliqueNum_congr (induceInduceIso G S B')] at hB'
  exact ⟨Subtype.val '' A', Subtype.val '' B', hdisjAB, hunionAB, hA', hB'⟩

/-- Every finite minimally non-`2`-divisible graph is prime: it admits no proper nontrivial
module. -/
theorem IsMinNonTwoDivisible.not_isModule_nontrivial {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsMinNonTwoDivisible G) {H : Set V} (hmod : G.IsModule H) (hnt : H.Nontrivial)
    (hne : H ≠ Set.univ) : False := by
  refine hG.1 (isTwoDivisible_iff.mpr fun U ⟨u₀, hu₀U, v₀, hv₀U, hu₀v₀⟩ ↦ ?_)
  by_cases hU : U = Set.univ
  · subst hU
    have hG_two : 2 ≤ G.cliqueNum := by
      have h := two_le_cliqueNum_induce_of_adj hu₀U hv₀U hu₀v₀
      rwa [cliqueNum_congr (induceUnivIso G)] at h
    rw [cliqueNum_congr (induceUnivIso G)]
    by_cases hadjH : ∃ a ∈ H, ∃ b ∈ H, G.Adj a b
    · obtain ⟨H₁, H₂, hdisjH, hunionH, hH₁_lt, hH₂_lt⟩ :=
        unpack_induce_isTwoDivisible (hG.2 H hne) hadjH
      have hH₁_sub : H₁ ⊆ H := hunionH ▸ Set.subset_union_left
      have hH₂_sub : H₂ ⊆ H := hunionH ▸ Set.subset_union_right
      have hHc_split : ∃ C₁ C₂ : Set V, Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Hᶜ ∧
          (G.induce C₁).cliqueNum < G.cliqueNum ∧ (G.induce C₂).cliqueNum < G.cliqueNum := by
        by_cases hadjHc : ∃ a ∈ Hᶜ, ∃ b ∈ Hᶜ, G.Adj a b
        · have hHc_ne : Hᶜ ≠ Set.univ := fun huniv ↦
            let ⟨h, hh⟩ := hnt.nonempty; (huniv ▸ Set.mem_univ h : h ∈ Hᶜ) hh
          obtain ⟨C₁, C₂, hd, hu, h1, h2⟩ := unpack_induce_isTwoDivisible (hG.2 Hᶜ hHc_ne) hadjHc
          exact ⟨C₁, C₂, hd, hu, lt_of_lt_of_le h1 (G.cliqueNum_induce_le Hᶜ),
            lt_of_lt_of_le h2 (G.cliqueNum_induce_le Hᶜ)⟩
        · push Not at hadjHc
          refine ⟨Hᶜ, ∅, Set.disjoint_empty Hᶜ, Set.union_empty Hᶜ,
            lt_of_le_of_lt (cliqueNum_induce_le_one_of_forall_not_adj hadjHc) hG_two, ?_⟩
          rw [(G.induce ∅).cliqueNum_of_isEmpty]; omega
      obtain ⟨C₁, C₂, hdisjC, hunionC, hC₁_lt, hC₂_lt⟩ := hHc_split
      have hC₁_sub : C₁ ⊆ Hᶜ := hunionC ▸ Set.subset_union_left
      have hC₂_sub : C₂ ⊆ Hᶜ := hunionC ▸ Set.subset_union_right
      refine ⟨C₁ ∪ H₁, C₂ ∪ H₂, ?_, ?_,
        (cliqueNum_union_module_split hmod hC₁_sub hH₁_sub Set.Subset.rfl).2 hC₁_lt hH₁_lt,
        (cliqueNum_union_module_split hmod hC₂_sub hH₂_sub Set.Subset.rfl).2 hC₂_lt hH₂_lt⟩
      · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx1 with hC1 | hH1 <;> rcases hx2 with hC2 | hH2
        · exact Set.disjoint_left.mp hdisjC hC1 hC2
        · exact hC₁_sub hC1 (hH₂_sub hH2)
        · exact hC₂_sub hC2 (hH₁_sub hH1)
        · exact Set.disjoint_left.mp hdisjH hH1 hH2
      · rw [Set.union_union_union_comm, hunionC, hunionH, Set.compl_union_self]
    · push Not at hadjH
      obtain ⟨h₀, hh₀, h₁, hh₁, hh₀₁⟩ := hnt
      have hH_le : (G.induce H).cliqueNum ≤ (G.induce ({h₀} : Set V)).cliqueNum := by
        have h1 := cliqueNum_induce_le_one_of_forall_not_adj hadjH
        have : Nonempty ({h₀} : Set V) := ⟨⟨h₀, rfl⟩⟩
        have hpos := Nat.pos_of_ne_zero (G.induce ({h₀} : Set V)).cliqueNum_ne_zero_of_finite
        omega
      let S : Set V := Hᶜ ∪ {h₀}
      have hS_ne_univ : S ≠ Set.univ := fun huniv ↦ by
        have hmem : h₁ ∈ Hᶜ ∪ {h₀} := by change h₁ ∈ S; rw [huniv]; exact Set.mem_univ _
        exact hmem.elim (fun hh ↦ hh hh₁) (fun hh ↦ hh₀₁ (Set.mem_singleton_iff.mp hh).symm)
      have hS_clNum : (G.induce S).cliqueNum = G.cliqueNum := by
        apply le_antisymm (G.cliqueNum_induce_le S)
        have hle := (cliqueNum_union_module_split hmod Set.Subset.rfl Set.Subset.rfl
          (Set.singleton_subset_iff.mpr hh₀)).1 hH_le
        rwa [Set.compl_union_self, cliqueNum_congr (induceUnivIso G)] at hle
      have hadjS : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b := by
        obtain ⟨K, hK⟩ := (G.induce S).exists_isNClique_cliqueNum
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
          (show 1 < K.card by rw [hK.card_eq, hS_clNum]; omega)
        exact ⟨a.1, a.2, b.1, b.2, hK.isClique ha hb hab⟩
      obtain ⟨A₁, B₁, hdisj₁, hunion₁, hA₁_lt, hB₁_lt⟩ :=
        unpack_induce_isTwoDivisible (hG.2 S hS_ne_univ) hadjS
      rw [hS_clNum] at hA₁_lt hB₁_lt
      have extend_part : ∀ X Y : Set V, Disjoint X Y → X ∪ Y = S → h₀ ∈ X →
          (G.induce X).cliqueNum < G.cliqueNum → (G.induce Y).cliqueNum < G.cliqueNum →
          ∃ A B : Set V, Disjoint A B ∧ A ∪ B = Set.univ ∧
            (G.induce A).cliqueNum < G.cliqueNum ∧ (G.induce B).cliqueNum < G.cliqueNum := by
        intro X Y hXY hunionXY hh₀X hX_lt hY_lt
        have hY_Hc : Y ⊆ Hᶜ := fun y hy ↦ by
          have hyS : y ∈ Hᶜ ∪ {h₀} := by change y ∈ S; rw [← hunionXY]; exact Or.inr hy
          exact hyS.resolve_right fun hy0 ↦
            Set.disjoint_left.mp hXY ((Set.mem_singleton_iff.mp hy0) ▸ hh₀X) hy
        have hXh₀_Hc : X \ {h₀} ⊆ Hᶜ := fun x hx ↦ by
          have hxS : x ∈ Hᶜ ∪ {h₀} := by change x ∈ S; rw [← hunionXY]; exact Or.inl hx.1
          exact hxS.resolve_right hx.2
        let A : Set V := (X \ {h₀}) ∪ H
        have hdisjAY : Disjoint A Y := Set.disjoint_left.mpr fun x hxA hxY ↦
          hxA.elim (fun hxX ↦ Set.disjoint_left.mp hXY hxX.1 hxY) (fun hxH ↦ hY_Hc hxY hxH)
        have hunionAY : A ∪ Y = Set.univ := by
          ext x; simp only [Set.mem_univ, iff_true, A, Set.mem_union]
          by_cases hxH : x ∈ H; · exact Or.inl (Or.inr hxH)
          have hxh₀ : x ≠ h₀ := fun h ↦ hxH (h ▸ hh₀)
          have hxXY : x ∈ X ∪ Y := by rw [hunionXY]; exact Or.inl hxH
          exact hxXY.imp (fun hxX ↦ Or.inl ⟨hxX, hxh₀⟩) id
        have hA_le : (G.induce A).cliqueNum ≤ (G.induce X).cliqueNum := by
          have hle := (cliqueNum_union_module_split hmod hXh₀_Hc Set.Subset.rfl
            (Set.singleton_subset_iff.mpr hh₀)).1 hH_le
          rwa [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hh₀X)] at hle
        exact ⟨A, Y, hdisjAY, hunionAY, lt_of_le_of_lt hA_le hX_lt, hY_lt⟩
      have hh₀AB : h₀ ∈ A₁ ∪ B₁ := by rw [hunion₁]; exact Or.inr rfl
      rcases hh₀AB with hh₀A | hh₀B
      · exact extend_part A₁ B₁ hdisj₁ hunion₁ hh₀A hA₁_lt hB₁_lt
      · exact extend_part B₁ A₁ hdisj₁.symm (Set.union_comm A₁ B₁ ▸ hunion₁) hh₀B hB₁_lt hA₁_lt
  · exact unpack_induce_isTwoDivisible (hG.2 U hU) ⟨u₀, hu₀U, v₀, hv₀U, hu₀v₀⟩

/-- The `5`-cycle `cycleGraph 5` is perfectly divisible (separating `IsPerfectlyDivisible` from
`IsPerfect` and `IsTwoDivisible`). -/
theorem isPerfectlyDivisible_cycleGraph_five : IsPerfectlyDivisible (cycleGraph 5) := by
  apply isPerfectlyDivisible_of_isInducedSubgraphFree_bot_three
  rw [isInducedSubgraphFree_iff]
  have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj a c ∨ (cycleGraph 5).Adj b c := by decide
  refine ⟨fun f ↦ ?_⟩
  rcases htri (f 0) (f 1) (f 2) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (f.injective.ne (by decide)) with h | h | h <;> exact f.map_adj_iff.mp h

/-- The `5`-cycle `cycleGraph 5` is minimally non-`2`-divisible. -/
theorem isMinNonTwoDivisible_cycleGraph_five : IsMinNonTwoDivisible (cycleGraph 5) := by
  refine ⟨fun htd ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨A, B, _, hunion, hA, hB⟩ := isTwoDivisible_iff.mp htd Set.univ
      ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by decide⟩
    rw [cliqueNum_congr (induceUnivIso _), cliqueNum_cycleGraph_five] at hA hB
    have hbot_of_lt : ∀ T : Set (Fin 5), ((cycleGraph 5).induce T).cliqueNum < 2 →
        ((cycleGraph 5).induce T).Colorable 1 := fun T hlt ↦ by
      have hbot : (cycleGraph 5).induce T = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro hadj
        exact absurd (two_le_cliqueNum_induce_of_adj (G := cycleGraph 5) u.2 v.2 hadj) (by omega)
      rw [hbot]; exact ⟨Coloring.mk (fun _ ↦ 0) (by simp)⟩
    have hcol2 := colorable_add_of_union_univ hunion (hbot_of_lt A hA) (hbot_of_lt B hB)
    exact absurd (chromaticNumber_cycleGraph_five ▸ hcol2.chromaticNumber_le : (3 : ℕ∞) ≤ (2 : ℕ))
      (by decide)
  · obtain ⟨x, hx⟩ : ∃ x : Fin 5, x ∉ S := by
      by_contra! hall; exact hS (Set.eq_univ_of_forall hall)
    have hcheck : ∀ x a b : Fin 5, a ≠ x → b ≠ x → (cycleGraph 5).Adj a b →
        (a - x - 1).val % 2 ≠ (b - x - 1).val % 2 := by decide
    have hcol2 : ((cycleGraph 5).induce S).Colorable 2 :=
      ⟨Coloring.mk (fun u ↦ ⟨(u.1 - x - 1).val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
        fun {u v} hadj heq ↦ hcheck x u.1 v.1 (fun h ↦ hx (h ▸ u.2)) (fun h ↦ hx (h ▸ v.2))
          hadj (Fin.mk.inj heq)⟩
    exact Colorable.isTwoDivisible_of_two hcol2

/-- The `5`-cycle `cycleGraph 5` is not `2`-divisible. -/
theorem not_isTwoDivisible_cycleGraph_five : ¬ IsTwoDivisible (cycleGraph 5) :=
  isMinNonTwoDivisible_cycleGraph_five.1

end TwoDivisible

end PaperLib.SimpleGraph
