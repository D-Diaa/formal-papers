module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClassesCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

/-!
# Skew Partitions, Balanced Skew Partitions, 2-Joins, and Minimum Imperfect Graphs

This module formalizes structural decomposition cutsets central to perfect graph theory:

1. **Minimum imperfect graphs**: Basic properties including self-complementarity,
   non-colorability by the clique number, and the existence of a maximum clique disjoint
   from any given independent set.
2. **Star cutsets and Chvátal's Star Cutset Lemma**: No finite minimum imperfect graph
   admits a star cutset, an antistar cutset, or a clique cutset.
3. **Skew partitions and balanced skew partitions**: Definitions, self-complementarity,
   relation to star cutsets, and a concrete balanced skew partition on the diamond graph.
4. **2-joins and the Cornuéjols–Cunningham clique-number obstruction**: In any finite
   minimum imperfect graph admitting a non-adjacent proper 2-join `(V₁, V₂; A₁, B₁, A₂, B₂)`,
   all four attachment sets have equal clique number equal to half the clique number of `G`.
   In particular, `G.cliqueNum` must be even.
5. **Homogeneous sets, homogeneous pairs, and odd induced paths in Berge graphs**:
   No finite minimum imperfect graph admits a homogeneous set, and in any Berge graph a
   vertex adjacent to both endpoints of an odd induced path of length at least `3` must
   have an interior neighbor on the path.
-/

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join

open SimpleGraph
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

variable {V : Type*}

/-! ## Section 1: Complete/Anticomplete Relations and Induced Paths -/

/-- Two vertex sets `X` and `Y` are *anticomplete* in `G` if there is no edge between them. -/
def IsAnticomplete (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y

/-- Two vertex sets `X` and `Y` are *complete* to each other in `G` if every vertex in `X`
is adjacent to every vertex in `Y`. -/
def IsCompleteBetween (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y

theorem isAnticomplete_symm {G : SimpleGraph V} {X Y : Set V}
    (h : IsAnticomplete G X Y) : IsAnticomplete G Y X :=
  fun y hy x hx hadj => h x hx y hy hadj.symm

theorem isCompleteBetween_symm {G : SimpleGraph V} {X Y : Set V}
    (h : IsCompleteBetween G X Y) : IsCompleteBetween G Y X :=
  fun y hy x hx => (h x hx y hy).symm

theorem isCompleteBetween_iff_isAnticomplete_compl {G : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) :
    IsCompleteBetween G X Y ↔ IsAnticomplete Gᶜ X Y := by
  constructor
  · intro h x hx y hy hadj
    exact hadj.2 (h x hx y hy)
  · intro h x hx y hy
    by_contra hnot
    exact h x hx y hy ⟨fun heq => hdisj.le_bot ⟨hx, heq ▸ hy⟩, hnot⟩

/-- An *induced path* of length `k` in `G` is an injective map `f : Fin (k + 1) → V` whose
adjacencies are precisely the consecutive pairs. -/
def IsInducedPath (G : SimpleGraph V) (k : ℕ) (f : Fin (k + 1) → V) : Prop :=
  Function.Injective f ∧
    ∀ i j : Fin (k + 1), G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-! ## Section 2: Minimum Imperfect Graphs -/

/-- A graph `G` is *minimum imperfect* if `G` is not perfect, while every proper induced
subgraph of `G` is perfect. -/
def IsMinimumImperfect (G : SimpleGraph V) : Prop :=
  ¬ G.IsPerfect ∧ ∀ S : Set V, S ≠ Set.univ → (G.induce S).IsPerfect

/-- The complement of a minimum imperfect graph is minimum imperfect. -/
theorem IsMinimumImperfect.compl {G : SimpleGraph V} (hG : IsMinimumImperfect G) :
    IsMinimumImperfect Gᶜ := by
  refine ⟨fun h => hG.1 (isPerfect_compl_iff.mp h), fun S hS => ?_⟩
  have heq : Gᶜ.induce S = (G.induce S)ᶜ := by
    ext x y
    simp [SimpleGraph.compl_adj, Subtype.ext_iff]
  rw [heq, isPerfect_compl_iff]
  exact hG.2 S hS

/-- A finite minimum imperfect graph is not colorable with `G.cliqueNum` colors. -/
theorem IsMinimumImperfect.not_colorable_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) : ¬ G.Colorable G.cliqueNum := by
  intro hc
  apply hG.1
  rw [isPerfect_iff_forall_induce_colorable]
  intro S
  by_cases hS : S = Set.univ
  · subst hS
    obtain ⟨c⟩ := hc
    have hc' : (G.induce Set.univ).Colorable G.cliqueNum :=
      ⟨⟨fun x => c x.1, fun h => c.valid h⟩⟩
    obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    let f : V ↪ (Set.univ : Set V) :=
      ⟨fun v => ⟨v, Set.mem_univ v⟩, fun _ _ h => congrArg Subtype.val h⟩
    have hC' : (G.induce Set.univ).IsClique
        ((C.map f : Finset (Set.univ : Set V)) : Set (Set.univ : Set V)) := by
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      change G.Adj u v
      exact hC.1 hu hv (fun huv => hne (congrArg f huv))
    have hle : G.cliqueNum ≤ (G.induce Set.univ).cliqueNum := by
      have hcard := hC'.card_le_cliqueNum
      rw [Finset.card_map, hC.2] at hcard
      exact hcard
    exact hc'.mono hle
  · have hP := (isPerfect_iff_forall_induce_colorable (G.induce S)).1 (hG.2 S hS) Set.univ
    obtain ⟨c⟩ := hP
    have hc' : (G.induce S).Colorable ((G.induce S).induce Set.univ).cliqueNum :=
      ⟨⟨fun x => c ⟨x, Set.mem_univ x⟩, fun h => c.valid h⟩⟩
    obtain ⟨C, hC⟩ := ((G.induce S).induce Set.univ).exists_isNClique_cliqueNum
    let f : (Set.univ : Set S) ↪ S := ⟨Subtype.val, Subtype.val_injective⟩
    have hC' : (G.induce S).IsClique ((C.map f : Finset S) : Set S) := by
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact hC.1 hu hv (fun huv => hne (congrArg f huv))
    have hle : ((G.induce S).induce Set.univ).cliqueNum ≤ (G.induce S).cliqueNum := by
      have hcard := hC'.card_le_cliqueNum
      rw [Finset.card_map, hC.2] at hcard
      exact hcard
    exact hc'.mono hle

/-- Every proper induced subgraph of a finite minimum imperfect graph is `G.cliqueNum`-colorable. -/
theorem IsMinimumImperfect.induce_colorable_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) (S : Set V) (hS : S ≠ Set.univ) :
    (G.induce S).Colorable G.cliqueNum := by
  have hcol := (isPerfect_iff_forall_induce_colorable (G.induce S)).mp (hG.2 S hS) Set.univ
  have hle : ((G.induce S).induce Set.univ).cliqueNum ≤ G.cliqueNum := by
    obtain ⟨C, hC⟩ := ((G.induce S).induce Set.univ).exists_isNClique_cliqueNum
    set k := ((G.induce S).induce Set.univ).cliqueNum
    have hC' : G.IsNClique k
        (C.map ⟨fun x => x.1.1, fun x y h => Subtype.ext (Subtype.ext h)⟩) := by
      refine ⟨?_, by simp [hC.card_eq]⟩
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hC.1 ha hb (fun h => hne (by rw [h]))
    have := Fintype.ofFinite V
    rw [SimpleGraph.cliqueNum]
    apply le_csSup
    · refine ⟨Fintype.card V, ?_⟩
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      rcases hn with ⟨s, hs⟩
      rw [← hs.card_eq]
      exact s.card_le_univ
    · simp only [Set.mem_ofPred_eq]
      exact ⟨_, hC'⟩
  obtain ⟨c⟩ := hcol
  exact SimpleGraph.Colorable.mono hle ⟨c.comp ⟨fun x => ⟨x, trivial⟩, fun h => h⟩⟩

/-- A finite minimum imperfect graph has positive clique number. -/
theorem IsMinimumImperfect.cliqueNum_pos [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) : 0 < G.cliqueNum := by
  by_contra h
  have h0 : G.cliqueNum = 0 := by omega
  have hnc : ¬ G.Colorable 0 := h0 ▸ hG.not_colorable_cliqueNum
  have := Fintype.ofFinite V
  obtain ⟨v⟩ : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hnc ⟨⟨isEmptyElim, fun {v} => isEmptyElim v⟩⟩
  have hs : G.IsClique ({v} : Finset V) := by simp
  have hle := hs.card_le_cliqueNum
  simp [h0] at hle

/-- For every independent set `I` in a finite minimum imperfect graph, some maximum clique
is disjoint from `I`. -/
theorem IsMinimumImperfect.exists_maxClique_disjoint_of_isIndepSet [Finite V]
    {G : SimpleGraph V} (hG : IsMinimumImperfect G) (I : Set V) (hI : G.IsIndepSet I) :
    ∃ K : Finset V, G.IsNClique G.cliqueNum K ∧ Disjoint I (K : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra h
  push Not at h
  obtain ⟨K₀, hK₀⟩ := G.exists_isNClique_cliqueNum
  have hIc : Iᶜ ≠ Set.univ := by
    intro huniv
    have hIempty : I = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have : v ∈ (Set.univ : Set V) := Set.mem_univ v
      rw [← huniv] at this
      exact this hv
    exact h K₀ hK₀ (by simp [hIempty])
  let S : Set V := Iᶜ
  let H := G.induce S
  have hH_perf : H.IsPerfect := hG.2 S hIc
  have hH_col : H.Colorable H.cliqueNum := by
    have h1 := ((isPerfect_iff_forall_induce_colorable H).mp hH_perf) Set.univ
    obtain ⟨c⟩ := h1
    have hle : (H.induce Set.univ).cliqueNum ≤ H.cliqueNum := by
      obtain ⟨K, hK⟩ := (H.induce Set.univ).exists_isNClique_cliqueNum
      let K' : Finset S := K.map ⟨Subtype.val, Subtype.val_injective⟩
      have hK' : H.IsClique (K' : Set S) := by
        intro x hx y hy hxy
        simp only [K', Finset.coe_map, Set.mem_image, Finset.mem_coe,
          Function.Embedding.coeFn_mk] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        exact hK.1 ha hb (fun hab => hxy (congrArg Subtype.val hab))
      have hcard : K'.card ≤ H.cliqueNum := hK'.card_le_cliqueNum
      simpa [K', hK.2] using hcard
    exact ⟨SimpleGraph.Coloring.mk
      (fun v => ⟨(c ⟨v, Set.mem_univ v⟩).val, lt_of_lt_of_le (c ⟨v, Set.mem_univ v⟩).isLt hle⟩)
      (fun {u v} huv heq =>
        c.valid (show (H.induce Set.univ).Adj ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩ from huv)
          (Fin.ext (Fin.mk.inj heq)))⟩
  have hH_lt : H.cliqueNum < G.cliqueNum := by
    obtain ⟨K, hK⟩ := H.exists_isNClique_cliqueNum
    let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
    have hK'_clique : G.IsClique (K' : Set V) := by
      intro x hx y hy hxy
      simp only [K', Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hK.1 ha hb (fun hab => hxy (congrArg Subtype.val hab))
    have hK'_card : K'.card = H.cliqueNum := by
      simpa [K'] using hK.2
    have hle : H.cliqueNum ≤ G.cliqueNum := by
      rw [← hK'_card]
      exact hK'_clique.card_le_cliqueNum
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hK'_nclique : G.IsNClique G.cliqueNum K' := ⟨hK'_clique, hK'_card.trans heq⟩
    have hdisj : Disjoint I (K' : Set V) := by
      rw [Set.disjoint_left]
      intro x hxI hxK'
      simp only [K', Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Function.Embedding.coeFn_mk] at hxK'
      obtain ⟨a, _, rfl⟩ := hxK'
      exact a.2 hxI
    exact h K' hK'_nclique hdisj
  obtain ⟨c⟩ := hH_col
  have hG_col : G.Colorable G.cliqueNum := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v =>
        if hv : v ∈ I then ⟨H.cliqueNum, hH_lt⟩
        else ⟨(c ⟨v, hv⟩).val, lt_trans (c ⟨v, hv⟩).isLt hH_lt⟩)
      (fun {u v} huv heq => ?_)⟩
    by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
    · exact hI hu hv huv.ne huv
    · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
      exact absurd heq (ne_of_gt (c ⟨v, hv⟩).isLt)
    · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
      exact absurd heq (ne_of_lt (c ⟨u, hu⟩).isLt)
    · simp only [hu, hv, ↓reduceDIte, Fin.mk.injEq] at heq
      exact c.valid (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) (Fin.ext heq)
  exact hG.not_colorable_cliqueNum hG_col

/-! ## Section 3: Star Cutsets, Clique Cutsets, and Skew Partitions -/

/-- A vertex set `C` is a *star cutset* of `G` if some center `c ∈ C` is adjacent to every
other vertex of `C` and `Cᶜ` partitions into two nonempty anticomplete sets. -/
def IsStarCutset (G : SimpleGraph V) (C : Set V) : Prop :=
  (∃ c ∈ C, ∀ x ∈ C, x ≠ c → G.Adj c x) ∧
    ∃ A₁ A₂ : Set V, A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
      A₁ ∪ A₂ = Cᶜ ∧ IsAnticomplete G A₁ A₂

/-- A vertex set `C` is a *clique cutset* of `G` if `C` is a nonempty clique whose complement
partitions into two nonempty anticomplete sets. -/
def IsCliqueCutset (G : SimpleGraph V) (C : Set V) : Prop :=
  C.Nonempty ∧ G.IsClique C ∧
    ∃ A₁ A₂ : Set V, A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
      A₁ ∪ A₂ = Cᶜ ∧ IsAnticomplete G A₁ A₂

/-- Helper for Chvátal's Star Cutset Lemma: given `ω`-colorings of `G[A₁ ∪ C]` and
`G[A₂ ∪ C]` where `c ∈ C` is complete to `C \ {c}`, the union of the color classes of `c`
is an independent set intersecting every `ω`-clique of `G`. -/
lemma starCutset_indepSet_hits_maxCliques {G : SimpleGraph V}
    {C A₁ A₂ : Set V} {c : V}
    (hc : c ∈ C) (hstar : ∀ x ∈ C, x ≠ c → G.Adj c x)
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = Cᶜ) (hanti : IsAnticomplete G A₁ A₂)
    (hcol₁ : (G.induce (A₁ ∪ C)).Colorable G.cliqueNum)
    (hcol₂ : (G.induce (A₂ ∪ C)).Colorable G.cliqueNum) :
    ∃ I : Set V, G.IsIndepSet I ∧
      ∀ K : Finset V, G.IsNClique G.cliqueNum K → (I ∩ (K : Set V)).Nonempty := by
  obtain ⟨f₁⟩ := hcol₁
  obtain ⟨f₂⟩ := hcol₂
  let c₁ : ↥(A₁ ∪ C) := ⟨c, Or.inr hc⟩
  let c₂ : ↥(A₂ ∪ C) := ⟨c, Or.inr hc⟩
  let I₁ : Set V := {x | ∃ hx : x ∈ A₁ ∪ C, f₁ ⟨x, hx⟩ = f₁ c₁}
  let I₂ : Set V := {x | ∃ hx : x ∈ A₂ ∪ C, f₂ ⟨x, hx⟩ = f₂ c₂}
  have hI₁_sub : ∀ x ∈ I₁, x ∈ A₁ ∨ x = c := by
    rintro x ⟨hx, hfx⟩
    rcases hx with hxA | hxC
    · exact Or.inl hxA
    · right
      by_contra hne
      exact f₁.valid (show (G.induce (A₁ ∪ C)).Adj c₁ ⟨x, Or.inr hxC⟩ from hstar x hxC hne) hfx.symm
  have hI₂_sub : ∀ x ∈ I₂, x ∈ A₂ ∨ x = c := by
    rintro x ⟨hx, hfx⟩
    rcases hx with hxA | hxC
    · exact Or.inl hxA
    · right
      by_contra hne
      exact f₂.valid (show (G.induce (A₂ ∪ C)).Adj c₂ ⟨x, Or.inr hxC⟩ from hstar x hxC hne) hfx.symm
  refine ⟨I₁ ∪ I₂, ?_, ?_⟩
  · intro x hx y hy _ hadj
    rcases hx with hx₁ | hx₂ <;> rcases hy with hy₁ | hy₂
    · rcases hx₁ with ⟨hx, hfx⟩
      rcases hy₁ with ⟨hy, hfy⟩
      exact f₁.valid (show (G.induce (A₁ ∪ C)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj) (hfx.trans hfy.symm)
    · rcases hI₁_sub x hx₁ with hxA | rfl
      · rcases hI₂_sub y hy₂ with hyA | rfl
        · exact hanti x hxA y hyA hadj
        · rcases hx₁ with ⟨hx, hfx⟩
          exact f₁.valid (show (G.induce (A₁ ∪ C)).Adj ⟨x, hx⟩ c₁ from hadj) hfx
      · rcases hy₂ with ⟨hy, hfy⟩
        exact f₂.valid (show (G.induce (A₂ ∪ C)).Adj c₂ ⟨y, hy⟩ from hadj) hfy.symm
    · rcases hI₂_sub x hx₂ with hxA | rfl
      · rcases hI₁_sub y hy₁ with hyA | rfl
        · exact hanti y hyA x hxA hadj.symm
        · rcases hx₂ with ⟨hx, hfx⟩
          exact f₂.valid (show (G.induce (A₂ ∪ C)).Adj ⟨x, hx⟩ c₂ from hadj) hfx
      · rcases hy₁ with ⟨hy, hfy⟩
        exact f₁.valid (show (G.induce (A₁ ∪ C)).Adj c₁ ⟨y, hy⟩ from hadj) hfy.symm
    · rcases hx₂ with ⟨hx, hfx⟩
      rcases hy₂ with ⟨hy, hfy⟩
      exact f₂.valid (show (G.induce (A₂ ∪ C)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj) (hfx.trans hfy.symm)
  · intro K hK
    have hK_sub : (K : Set V) ⊆ A₁ ∪ C ∨ (K : Set V) ⊆ A₂ ∪ C := by
      by_cases h1 : (K : Set V) ⊆ A₁ ∪ C
      · exact Or.inl h1
      · right
        rw [Set.not_subset] at h1
        rcases h1 with ⟨a₂, ha₂K, ha₂not⟩
        have ha₂ : a₂ ∈ A₂ := by
          have ha₂C : a₂ ∈ Cᶜ := fun hC => ha₂not (Or.inr hC)
          rw [← hunion] at ha₂C
          exact ha₂C.resolve_left (fun hA₁ => ha₂not (Or.inl hA₁))
        intro v hvK
        by_cases hvC : v ∈ C
        · exact Or.inr hvC
        · have hvA : v ∈ A₁ ∪ A₂ := by rwa [hunion]
          rcases hvA with hvA₁ | hvA₂
          · exfalso
            exact hanti v hvA₁ a₂ ha₂ (hK.1 hvK ha₂K (hdisj.ne_of_mem hvA₁ ha₂))
          · exact Or.inl hvA₂
    rcases hK_sub with hsub | hsub
    · let g : K → Fin G.cliqueNum := fun x => f₁ ⟨x.1, hsub x.2⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_contra hne
        have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        exact f₁.valid
          (show (G.induce (A₁ ∪ C)).Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ from hK.1 x.2 y.2 hne') hxy
      have hg_surj : Function.Surjective g :=
        ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hK.2]⟩).2
      rcases hg_surj (f₁ c₁) with ⟨x, hx⟩
      exact ⟨x.1, Or.inl ⟨hsub x.2, hx⟩, x.2⟩
    · let g : K → Fin G.cliqueNum := fun x => f₂ ⟨x.1, hsub x.2⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_contra hne
        have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        exact f₂.valid
          (show (G.induce (A₂ ∪ C)).Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ from hK.1 x.2 y.2 hne') hxy
      have hg_surj : Function.Surjective g :=
        ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hK.2]⟩).2
      rcases hg_surj (f₂ c₂) with ⟨x, hx⟩
      exact ⟨x.1, Or.inr ⟨hsub x.2, hx⟩, x.2⟩

/-- **Chvátal's Star Cutset Lemma**: no finite minimum imperfect graph admits a star cutset. -/
theorem IsMinimumImperfect.not_isStarCutset [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) (C : Set V) : ¬ IsStarCutset G C := by
  rintro ⟨⟨c, hc, hstar⟩, A₁, A₂, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hdisj, hunion, hanti⟩
  have hne₁ : A₁ ∪ C ≠ Set.univ := by
    intro h
    have : a₂ ∈ A₁ ∪ C := h ▸ Set.mem_univ a₂
    rcases this with h1 | h2
    · exact hdisj.le_bot ⟨h1, ha₂⟩
    · have : a₂ ∈ Cᶜ := hunion ▸ Or.inr ha₂
      exact this h2
  have hne₂ : A₂ ∪ C ≠ Set.univ := by
    intro h
    have : a₁ ∈ A₂ ∪ C := h ▸ Set.mem_univ a₁
    rcases this with h1 | h2
    · exact hdisj.le_bot ⟨ha₁, h1⟩
    · have : a₁ ∈ Cᶜ := hunion ▸ Or.inl ha₁
      exact this h2
  have hcol₁ := hG.induce_colorable_cliqueNum (A₁ ∪ C) hne₁
  have hcol₂ := hG.induce_colorable_cliqueNum (A₂ ∪ C) hne₂
  obtain ⟨I, hI, hhits⟩ :=
    starCutset_indepSet_hits_maxCliques hc hstar hdisj hunion hanti hcol₁ hcol₂
  obtain ⟨K, hK, hKdisj⟩ := hG.exists_maxClique_disjoint_of_isIndepSet I hI
  obtain ⟨v, hvI, hvK⟩ := hhits K hK
  exact hKdisj.le_bot ⟨hvI, hvK⟩

/-- No finite minimum imperfect graph admits a star cutset in its complement. -/
theorem IsMinimumImperfect.not_isAntistarCutset [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) (C : Set V) : ¬ IsStarCutset Gᶜ C :=
  hG.compl.not_isStarCutset C

/-- No finite minimum imperfect graph admits a clique cutset. -/
theorem IsMinimumImperfect.not_isCliqueCutset [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) (C : Set V) : ¬ IsCliqueCutset G C := by
  rintro ⟨⟨c, hc⟩, hCclique, hsep⟩
  exact hG.not_isStarCutset C ⟨⟨c, hc, fun x hx hne => hCclique hc hx hne.symm⟩, hsep⟩

/-- A *skew partition* of `G` is a partition `(A, B)` of the vertex set such that `A` splits
into two nonempty anticomplete sets and `B` splits into two nonempty complete sets. -/
def IsSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧
    (∃ A₁ A₂ : Set V, A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧
      A₁ ∪ A₂ = A ∧ IsAnticomplete G A₁ A₂) ∧
    (∃ B₁ B₂ : Set V, B₁.Nonempty ∧ B₂.Nonempty ∧ Disjoint B₁ B₂ ∧
      B₁ ∪ B₂ = B ∧ IsCompleteBetween G B₁ B₂)

/-- Skew partitions are self-complementary with the two sides swapped. -/
theorem isSkewPartition_compl_iff {G : SimpleGraph V} {A B : Set V} :
    IsSkewPartition Gᶜ B A ↔ IsSkewPartition G A B := by
  constructor
  · rintro ⟨hdisj, hunion, ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBunion, hBanti⟩,
      ⟨A₁, A₂, hA₁, hA₂, hAdisj, hAunion, hAcomp⟩⟩
    refine ⟨hdisj.symm, Set.union_comm A B ▸ hunion,
      ⟨A₁, A₂, hA₁, hA₂, hAdisj, hAunion, ?_⟩,
      ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBunion,
        (isCompleteBetween_iff_isAnticomplete_compl hBdisj).mpr hBanti⟩⟩
    have h := (isCompleteBetween_iff_isAnticomplete_compl hAdisj).mp hAcomp
    rwa [compl_compl] at h
  · rintro ⟨hdisj, hunion, ⟨A₁, A₂, hA₁, hA₂, hAdisj, hAunion, hAanti⟩,
      ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBunion, hBcomp⟩⟩
    refine ⟨hdisj.symm, Set.union_comm B A ▸ hunion,
      ⟨B₁, B₂, hB₁, hB₂, hBdisj, hBunion,
        (isCompleteBetween_iff_isAnticomplete_compl hBdisj).mp hBcomp⟩,
      ⟨A₁, A₂, hA₁, hA₂, hAdisj, hAunion,
        (isCompleteBetween_iff_isAnticomplete_compl hAdisj).mpr ?_⟩⟩
    rwa [compl_compl]

/-- Every star cutset of size at least `2` induces a skew partition `(Cᶜ, C)`. -/
theorem isSkewPartition_of_isStarCutset {G : SimpleGraph V} (C : Set V)
    (hC : IsStarCutset G C) (h2 : ∃ x ∈ C, ∃ y ∈ C, x ≠ y) :
    IsSkewPartition G Cᶜ C := by
  rcases hC with ⟨⟨c, hc, hstar⟩, hsep⟩
  rcases h2 with ⟨x, hx, y, hy, hxy⟩
  refine ⟨disjoint_compl_left, Set.compl_union_self C, hsep, {c}, C \ {c},
    Set.singleton_nonempty c, ?_, Set.disjoint_left.mpr fun z hz1 hz2 => hz2.2 hz1, ?_, ?_⟩
  · by_cases hxc : x = c
    · exact ⟨y, hy, fun hyc => hxy (hxc.trans hyc.symm)⟩
    · exact ⟨x, hx, hxc⟩
  · ext z
    by_cases hzc : z = c <;> simp [hzc, hc]
  · intro u hu v hv
    rw [Set.mem_singleton_iff.mp hu]
    exact hstar v hv.1 hv.2

/-- A skew partition `(A, B)` of `G` is *balanced* if every induced path of length at least `2`
in `G` with endpoints in `B` and interior in `A` has even length, and every induced path of
length at least `2` in `Gᶜ` with endpoints in `A` and interior in `B` has even length. -/
def IsBalancedSkewPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  IsSkewPartition G A B ∧
    (∀ k, 2 ≤ k → ∀ f : Fin (k + 1) → V, IsInducedPath G k f →
      f 0 ∈ B → f ⟨k, by omega⟩ ∈ B →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ A) → Even k) ∧
    (∀ k, 2 ≤ k → ∀ f : Fin (k + 1) → V, IsInducedPath Gᶜ k f →
      f 0 ∈ A → f ⟨k, by omega⟩ ∈ A →
      (∀ i : Fin (k + 1), 0 < i.val → i.val < k → f i ∈ B) → Even k)

/-- Balanced skew partitions are self-complementary with the two sides swapped. -/
theorem isBalancedSkewPartition_compl_iff {G : SimpleGraph V} {A B : Set V} :
    IsBalancedSkewPartition Gᶜ B A ↔ IsBalancedSkewPartition G A B := by
  simp only [IsBalancedSkewPartition, isSkewPartition_compl_iff, compl_compl]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

/-- The diamond graph `K₄ - e` on `Fin 4` admits a balanced skew partition. -/
theorem exists_balancedSkewPartition_diamond :
    ∃ (G : SimpleGraph (Fin 4)) (A B : Set (Fin 4)), IsBalancedSkewPartition G A B := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v => u ≠ v ∧ ¬((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))
      symm := ⟨by intro u v ⟨hne, h⟩; exact ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨by intro u ⟨hne, _⟩; exact hne rfl⟩ }
  refine ⟨G, {0, 2}, {1, 3}, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    fin_cases x <;> simp_all
  · ext x
    fin_cases x <;> simp
  · refine ⟨{0}, {2}, ⟨0, rfl⟩, ⟨2, rfl⟩, by simp, by ext x; simp; tauto, ?_⟩
    rintro x rfl y rfl ⟨_, h⟩
    exact h (Or.inl ⟨rfl, rfl⟩)
  · refine ⟨{1}, {3}, ⟨1, rfl⟩, ⟨3, rfl⟩, by simp, by ext x; simp; tauto, ?_⟩
    rintro x rfl y rfl
    simp [G]
  · intro k hk f ⟨hinj, hadj⟩ h0 hkB _
    have hne : f 0 ≠ f ⟨k, by omega⟩ := fun heq => by
      have hval : (0 : ℕ) = k := congrArg Fin.val (hinj heq)
      omega
    have hGadj : G.Adj (f 0) (f ⟨k, by omega⟩) := by
      rcases h0 with h0 | h0 <;> rcases hkB with hkB | hkB <;> simp_all [G]
    have hstep := (hadj 0 ⟨k, by omega⟩).mp hGadj
    simp at hstep
    omega
  · intro k hk f ⟨_, hadj⟩ _ _ hint
    exfalso
    have h1B : f ⟨1, by omega⟩ ∈ ({1, 3} : Set (Fin 4)) :=
      hint ⟨1, by omega⟩ (by simp) (by simp; omega)
    have hcadj : Gᶜ.Adj (f 0) (f ⟨1, by omega⟩) :=
      (hadj 0 ⟨1, by omega⟩).mpr (Or.inl rfl)
    rcases hcadj with ⟨hne, hnot⟩
    rcases h1B with h1 | h1 <;> simp_all [G]

/-! ## Section 4: 2-Joins and the Cornuéjols–Cunningham Obstruction -/

/-- A *2-join* of `G` is a partition `(V₁, V₂)` with nonempty disjoint attachment subsets
`A₁, B₁ ⊆ V₁` and `A₂, B₂ ⊆ V₂` such that `(A₁, A₂)` and `(B₁, B₂)` are complete and no
other edges cross between `V₁` and `V₂`. -/
def IsTwoJoin (G : SimpleGraph V) (V₁ V₂ A₁ B₁ A₂ B₂ : Set V) : Prop :=
  Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
    A₁ ⊆ V₁ ∧ B₁ ⊆ V₁ ∧ Disjoint A₁ B₁ ∧ A₁.Nonempty ∧ B₁.Nonempty ∧
    A₂ ⊆ V₂ ∧ B₂ ⊆ V₂ ∧ Disjoint A₂ B₂ ∧ A₂.Nonempty ∧ B₂.Nonempty ∧
    IsCompleteBetween G A₁ A₂ ∧ IsCompleteBetween G B₁ B₂ ∧
    ∀ u ∈ V₁, ∀ v ∈ V₂, G.Adj u v → (u ∈ A₁ ∧ v ∈ A₂) ∨ (u ∈ B₁ ∧ v ∈ B₂)

/-- Every clique in a graph with a 2-join lies in `V₁`, `V₂`, `A₁ ∪ A₂`, or `B₁ ∪ B₂`. -/
lemma IsTwoJoin.clique_cases {G : SimpleGraph V} {V₁ V₂ A₁ B₁ A₂ B₂ : Set V}
    (hJ : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂) {K : Set V} (hK : G.IsClique K) :
    K ⊆ V₁ ∨ K ⊆ V₂ ∨ K ⊆ A₁ ∪ A₂ ∨ K ⊆ B₁ ∪ B₂ := by
  rcases hJ with ⟨hdisjV, hunionV, -, -, hdisj₁, -, -, -, -, hdisj₂, -, -, -, -, hcross⟩
  by_cases h1 : K ⊆ V₁
  · exact Or.inl h1
  by_cases h2 : K ⊆ V₂
  · exact Or.inr (Or.inl h2)
  rw [Set.not_subset] at h1 h2
  rcases h1 with ⟨v, hvK, hv1⟩
  rcases h2 with ⟨u, huK, hu2⟩
  have hv2 : v ∈ V₂ := by
    have : v ∈ V₁ ∪ V₂ := hunionV ▸ Set.mem_univ v
    exact this.resolve_left hv1
  have hu1 : u ∈ V₁ := by
    have : u ∈ V₁ ∪ V₂ := hunionV ▸ Set.mem_univ u
    exact this.resolve_right hu2
  have huv : G.Adj u v := hK huK hvK (hdisjV.ne_of_mem hu1 hv2)
  rcases hcross u hu1 v hv2 huv with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
  · refine Or.inr (Or.inr (Or.inl fun x hxK => ?_))
    rcases (hunionV ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂) with hx1 | hx2
    · rcases hcross x hx1 v hv2 (hK hxK hvK (hdisjV.ne_of_mem hx1 hv2)) with ⟨hxA, -⟩ | ⟨-, hvB⟩
      · exact Or.inl hxA
      · exact (hdisj₂.le_bot ⟨hvA, hvB⟩).elim
    · rcases hcross u hu1 x hx2 (hK huK hxK (hdisjV.ne_of_mem hu1 hx2)) with ⟨-, hxA⟩ | ⟨huB, -⟩
      · exact Or.inr hxA
      · exact (hdisj₁.le_bot ⟨huA, huB⟩).elim
  · refine Or.inr (Or.inr (Or.inr fun x hxK => ?_))
    rcases (hunionV ▸ Set.mem_univ x : x ∈ V₁ ∪ V₂) with hx1 | hx2
    · rcases hcross x hx1 v hv2 (hK hxK hvK (hdisjV.ne_of_mem hx1 hv2)) with ⟨-, hvA⟩ | ⟨hxB, -⟩
      · exact (hdisj₂.le_bot ⟨hvA, hvB⟩).elim
      · exact Or.inl hxB
    · rcases hcross u hu1 x hx2 (hK huK hxK (hdisjV.ne_of_mem hu1 hx2)) with ⟨huA, -⟩ | ⟨-, hxB⟩
      · exact (hdisj₁.le_bot ⟨huA, huB⟩).elim
      · exact Or.inr hxB

/-- Across a complete pair of disjoint sets, the sum of their clique numbers is at most
`G.cliqueNum`. -/
lemma cliqueNum_add_le_of_completeBetween [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hdisj : Disjoint X Y) (hcomp : IsCompleteBetween G X Y) :
    (G.induce X).cliqueNum + (G.induce Y).cliqueNum ≤ G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨K₁, hK₁⟩ := (G.induce X).exists_isNClique_cliqueNum
  obtain ⟨K₂, hK₂⟩ := (G.induce Y).exists_isNClique_cliqueNum
  let S₁ : Finset V := K₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S₂ : Finset V := K₂.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨⟨x, hx⟩, _, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨⟨y, hy⟩, _, hxy⟩
    change y = x at hxy
    exact hdisj.le_bot ⟨hx, hxy ▸ hy⟩
  have hSclique : G.IsClique ((S₁ ∪ S₂ : Finset V) : Set V) := by
    intro u hu v hv huv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S₁, S₂, Finset.mem_map,
      Function.Embedding.coeFn_mk] at hu hv
    rcases hu with ⟨⟨u', hu'⟩, huK, rfl⟩ | ⟨⟨u', hu'⟩, huK, rfl⟩ <;>
    rcases hv with ⟨⟨v', hv'⟩, hvK, rfl⟩ | ⟨⟨v', hv'⟩, hvK, rfl⟩
    · exact hK₁.1 huK hvK (fun h => huv (congrArg Subtype.val h))
    · exact hcomp u' hu' v' hv'
    · exact (hcomp v' hv' u' hu').symm
    · exact hK₂.1 huK hvK (fun h => huv (congrArg Subtype.val h))
  have hcard : (S₁ ∪ S₂).card = (G.induce X).cliqueNum + (G.induce Y).cliqueNum := by
    rw [Finset.card_union_of_disjoint hSdisj, Finset.card_map, Finset.card_map, hK₁.2, hK₂.2]
  rw [← hcard]
  exact hSclique.card_le_cliqueNum

/-- Purely combinatorial Venn-diagram dichotomy for four proper nonempty subsets of `Fin ω`:
if all four complementary pair-intersections vanish, then one side agrees and the other
partitions `Fin ω`. -/
lemma finset_venn_dichotomy {ω : ℕ} {S₁A S₁B S₂A S₂B : Finset (Fin ω)}
    (h₁A_ne : S₁A.Nonempty) (_h₁A_lt : S₁A ≠ Finset.univ)
    (h₁B_ne : S₁B.Nonempty) (h₁B_lt : S₁B ≠ Finset.univ)
    (_h₂A_ne : S₂A.Nonempty) (h₂A_lt : S₂A ≠ Finset.univ)
    (h₂B_ne : S₂B.Nonempty) (h₂B_lt : S₂B ≠ Finset.univ)
    (h1 : ¬ ((S₁A ∩ S₁B).Nonempty ∧ (S₂A ∪ S₂B)ᶜ.Nonempty))
    (h2 : ¬ ((S₁A \ S₁B).Nonempty ∧ (S₂B \ S₂A).Nonempty))
    (h3 : ¬ ((S₁B \ S₁A).Nonempty ∧ (S₂A \ S₂B).Nonempty))
    (h4 : ¬ ((S₁A ∪ S₁B)ᶜ.Nonempty ∧ (S₂A ∩ S₂B).Nonempty)) :
    (S₁A = S₁B ∧ Disjoint S₂A S₂B ∧ S₂A ∪ S₂B = Finset.univ) ∨
      (S₂A = S₂B ∧ Disjoint S₁A S₁B ∧ S₁A ∪ S₁B = Finset.univ) := by
  by_cases h12 : (S₁A ∩ S₁B).Nonempty
  · have h₂_univ : S₂A ∪ S₂B = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h1 ⟨h12, h⟩
    have h₂BA : (S₂B \ S₂A).Nonempty := by
      obtain ⟨x, hx⟩ : S₂Aᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
        exact h₂A_lt
      refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, Finset.mem_compl.mp hx⟩⟩
      have hmem : x ∈ S₂A ∪ S₂B := by rw [h₂_univ]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hmem).resolve_left (Finset.mem_compl.mp hx)
    have h₂AB : (S₂A \ S₂B).Nonempty := by
      obtain ⟨x, hx⟩ : S₂Bᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
        exact h₂B_lt
      refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, Finset.mem_compl.mp hx⟩⟩
      have hmem : x ∈ S₂A ∪ S₂B := by rw [h₂_univ]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hmem).resolve_right (Finset.mem_compl.mp hx)
    have h₁_sub : S₁A ⊆ S₁B := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h2 ⟨h, h₂BA⟩
    have h₁_sup : S₁B ⊆ S₁A := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h3 ⟨h, h₂AB⟩
    have h₁_eq : S₁A = S₁B := Finset.Subset.antisymm h₁_sub h₁_sup
    have h₁_compl : (S₁A ∪ S₁B)ᶜ.Nonempty := by
      simpa [h₁_eq, Finset.nonempty_iff_ne_empty, Finset.compl_eq_empty_iff] using h₁B_lt
    have h₂_disj : Disjoint S₂A S₂B := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h4 ⟨h₁_compl, h⟩
    exact Or.inl ⟨h₁_eq, h₂_disj, h₂_univ⟩
  · have h₁_disj : Disjoint S₁A S₁B := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      exact h12
    have h₁AB : (S₁A \ S₁B).Nonempty := by
      obtain ⟨x, hx⟩ := h₁A_ne
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp h₁_disj hx⟩⟩
    have h₁BA : (S₁B \ S₁A).Nonempty := by
      obtain ⟨x, hx⟩ := h₁B_ne
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_right.mp h₁_disj hx⟩⟩
    have h₂_sub : S₂B ⊆ S₂A := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h2 ⟨h₁AB, h⟩
    have h₂_sup : S₂A ⊆ S₂B := by
      rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h3 ⟨h₁BA, h⟩
    have h₂_eq : S₂A = S₂B := Finset.Subset.antisymm h₂_sup h₂_sub
    have h₂_inter : (S₂A ∩ S₂B).Nonempty := by
      simpa [h₂_eq] using h₂B_ne
    have h₁_univ : S₁A ∪ S₁B = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff, ← Finset.not_nonempty_iff_eq_empty]
      exact fun h => h4 ⟨h, h₂_inter⟩
    exact Or.inr ⟨h₂_eq, h₁_disj, h₁_univ⟩

/-- Side-coloring extraction for a 2-join via clique expansion: from a non-edge `(a₂, b₂)`
with `V₂ \ {a₂, b₂}` nonempty, `G[V₁]` admits `G.cliqueNum` independent sets indexed by
`Fin G.cliqueNum` together with subsets `S₁A, S₁B` of cardinalities `ω(A₁), ω(B₁)` tracking
whether each independent set hits all maximum cliques of `A₁`/`B₁` or avoids `A₁`/`B₁`. -/
lemma twoJoin_side_colorClasses [Finite V] {G : SimpleGraph V}
    {V₁ V₂ A₁ B₁ A₂ B₂ : Set V}
    (hG : IsMinimumImperfect G) (hJ : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂)
    {a₂ b₂ : V} (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂) (hnonadj : ¬ G.Adj a₂ b₂)
    (hrest : (V₂ \ {a₂, b₂}).Nonempty) :
    ∃ (S₁A S₁B : Finset (Fin G.cliqueNum)) (I₁ : Fin G.cliqueNum → Set V),
      S₁A.card = (G.induce A₁).cliqueNum ∧
      S₁B.card = (G.induce B₁).cliqueNum ∧
      (∀ c, I₁ c ⊆ V₁) ∧
      (∀ c, G.IsIndepSet (I₁ c)) ∧
      (∀ c, ∀ K : Finset V, G.IsNClique G.cliqueNum K → (K : Set V) ⊆ V₁ →
        (I₁ c ∩ (K : Set V)).Nonempty) ∧
      (∀ c ∈ S₁A, ∀ K : Finset V, G.IsNClique (G.induce A₁).cliqueNum K → (K : Set V) ⊆ A₁ →
        (I₁ c ∩ (K : Set V)).Nonempty) ∧
      (∀ c, c ∉ S₁A → Disjoint (I₁ c) A₁) ∧
      (∀ c ∈ S₁B, ∀ K : Finset V, G.IsNClique (G.induce B₁).cliqueNum K → (K : Set V) ⊆ B₁ →
        (I₁ c ∩ (K : Set V)).Nonempty) ∧
      (∀ c, c ∉ S₁B → Disjoint (I₁ c) B₁) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hJ with ⟨hV_disj, _, hA₁V₁, hB₁V₁, _, _, _,
    hA₂V₂, hB₂V₂, hAB₂_disj, _, _, hcompA, hcompB, hcross⟩
  have ha₂V₂ : a₂ ∈ V₂ := hA₂V₂ ha₂
  have hb₂V₂ : b₂ ∈ V₂ := hB₂V₂ hb₂
  have ha₂_not_V₁ : a₂ ∉ V₁ := fun h => hV_disj.le_bot ⟨h, ha₂V₂⟩
  have hb₂_not_V₁ : b₂ ∉ V₁ := fun h => hV_disj.le_bot ⟨h, hb₂V₂⟩
  have hab_ne : a₂ ≠ b₂ := fun h => hAB₂_disj.le_bot ⟨ha₂, h ▸ hb₂⟩
  have hωA_le : (G.induce A₁).cliqueNum ≤ G.cliqueNum :=
    le_trans (Nat.le_add_right _ _)
      (cliqueNum_add_le_of_completeBetween (hV_disj.mono hA₁V₁ hA₂V₂) hcompA)
  have hωB_le : (G.induce B₁).cliqueNum ≤ G.cliqueNum :=
    le_trans (Nat.le_add_right _ _)
      (cliqueNum_add_le_of_completeBetween (hV_disj.mono hB₁V₁ hB₂V₂) hcompB)
  let U : Set V := V₁ ∪ {a₂, b₂}
  have hU_ne : U ≠ Set.univ := by
    obtain ⟨z, hzV₂, hz_not⟩ := hrest
    intro hU
    have hzU : z ∈ U := hU ▸ Set.mem_univ z
    rcases hzU with hzV₁ | hz_ab
    · exact hV_disj.le_bot ⟨hzV₁, hzV₂⟩
    · exact hz_not hz_ab
  have hH₁_perf : (G.induce U).IsPerfect := hG.2 U hU_ne
  let w : U → ℕ := fun u =>
    if u.1 = a₂ then G.cliqueNum - (G.induce A₁).cliqueNum
    else if u.1 = b₂ then G.cliqueNum - (G.induce B₁).cliqueNum
    else 1
  let E := cliqueExpand (G.induce U) w
  have hE_perf : E.IsPerfect := IsPerfect.cliqueExpand hH₁_perf w
  let ua₂ : U := ⟨a₂, Or.inr (Or.inl rfl)⟩
  let ub₂ : U := ⟨b₂, Or.inr (Or.inr rfl)⟩
  have hw_a₂ : w ua₂ = G.cliqueNum - (G.induce A₁).cliqueNum := by
    simp [w, ua₂]
  have hw_b₂ : w ub₂ = G.cliqueNum - (G.induce B₁).cliqueNum := by
    simp [w, ub₂, hab_ne.symm]
  have hw_V₁ : ∀ (v : V) (hv : v ∈ V₁), w ⟨v, Or.inl hv⟩ = 1 := by
    intro v hv
    have hva : v ≠ a₂ := fun h => ha₂_not_V₁ (h ▸ hv)
    have hvb : v ≠ b₂ := fun h => hb₂_not_V₁ (h ▸ hv)
    simp [w, hva, hvb]
  have hE_cliqueNum : E.cliqueNum ≤ G.cliqueNum := by
    apply cliqueNum_cliqueExpand_le (G.induce U) w
    intro K hK
    by_cases ha : ua₂ ∈ K
    · have hb : ub₂ ∉ K := fun hb =>
        hnonadj (hK ha hb (by intro h; exact hab_ne (congrArg Subtype.val h)))
      have hsubA : ∀ u ∈ K.erase ua₂, u.1 ∈ A₁ := by
        intro u hu
        have huK : u ∈ K := Finset.mem_of_mem_erase hu
        have hune_a : u ≠ ua₂ := Finset.ne_of_mem_erase hu
        have hune_b : u ≠ ub₂ := fun h => hb (h ▸ huK)
        have huV₁ : u.1 ∈ V₁ := by
          rcases u.2 with h | h | h
          · exact h
          · exact absurd (Subtype.ext h) hune_a
          · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp h)) hune_b
        have hadj : G.Adj u.1 a₂ := hK huK ha hune_a
        rcases hcross u.1 huV₁ a₂ ha₂V₂ hadj with ⟨huA₁, _⟩ | ⟨_, ha₂B₂⟩
        · exact huA₁
        · exact False.elim (hAB₂_disj.le_bot ⟨ha₂, ha₂B₂⟩)
      have hsum_erase : ∑ u ∈ K.erase ua₂, w u = (K.erase ua₂).card := by
        calc ∑ u ∈ K.erase ua₂, w u
            = ∑ u ∈ K.erase ua₂, 1 := by
                apply Finset.sum_congr rfl
                intro u hu
                exact hw_V₁ u.1 (hA₁V₁ (hsubA u hu))
          _ = (K.erase ua₂).card := by simp
      have hcard_le : (K.erase ua₂).card ≤ (G.induce A₁).cliqueNum := by
        let KA : Finset A₁ := (K.erase ua₂).attach.image (fun u => ⟨u.1.1, hsubA u.1 u.2⟩)
        have hKA_card : KA.card = (K.erase ua₂).card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro x y hxy
            simp only [Subtype.mk.injEq] at hxy
            exact Subtype.ext (Subtype.ext hxy)
        have hKA_clique : (G.induce A₁).IsClique (KA : Set A₁) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨⟨ux, hux⟩, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨⟨uy, huy⟩, _, rfl⟩
          exact hK (Finset.mem_of_mem_erase hux) (Finset.mem_of_mem_erase huy)
            (fun h => hxy (by cases h; rfl))
        rw [← hKA_card]
        exact hKA_clique.card_le_cliqueNum
      rw [← Finset.add_sum_erase K w ha, hw_a₂, hsum_erase]
      omega
    · by_cases hb : ub₂ ∈ K
      · have hsubB : ∀ u ∈ K.erase ub₂, u.1 ∈ B₁ := by
          intro u hu
          have huK : u ∈ K := Finset.mem_of_mem_erase hu
          have hune_b : u ≠ ub₂ := Finset.ne_of_mem_erase hu
          have hune_a : u ≠ ua₂ := fun h => ha (h ▸ huK)
          have huV₁ : u.1 ∈ V₁ := by
            rcases u.2 with h | h | h
            · exact h
            · exact absurd (Subtype.ext h) hune_a
            · exact absurd (Subtype.ext (Set.mem_singleton_iff.mp h)) hune_b
          have hadj : G.Adj u.1 b₂ := hK huK hb hune_b
          rcases hcross u.1 huV₁ b₂ hb₂V₂ hadj with ⟨_, hb₂A₂⟩ | ⟨huB₁, _⟩
          · exact False.elim (hAB₂_disj.le_bot ⟨hb₂A₂, hb₂⟩)
          · exact huB₁
        have hsum_erase : ∑ u ∈ K.erase ub₂, w u = (K.erase ub₂).card := by
          calc ∑ u ∈ K.erase ub₂, w u
              = ∑ u ∈ K.erase ub₂, 1 := by
                  apply Finset.sum_congr rfl
                  intro u hu
                  exact hw_V₁ u.1 (hB₁V₁ (hsubB u hu))
            _ = (K.erase ub₂).card := by simp
        have hcard_le : (K.erase ub₂).card ≤ (G.induce B₁).cliqueNum := by
          let KB : Finset B₁ := (K.erase ub₂).attach.image (fun u => ⟨u.1.1, hsubB u.1 u.2⟩)
          have hKB_card : KB.card = (K.erase ub₂).card := by
            rw [Finset.card_image_of_injective]
            · exact Finset.card_attach
            · intro x y hxy
              simp only [Subtype.mk.injEq] at hxy
              exact Subtype.ext (Subtype.ext hxy)
          have hKB_clique : (G.induce B₁).IsClique (KB : Set B₁) := by
            intro x hx y hy hxy
            rcases Finset.mem_image.mp hx with ⟨⟨ux, hux⟩, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨⟨uy, huy⟩, _, rfl⟩
            exact hK (Finset.mem_of_mem_erase hux) (Finset.mem_of_mem_erase huy)
              (fun h => hxy (by cases h; rfl))
          rw [← hKB_card]
          exact hKB_clique.card_le_cliqueNum
        rw [← Finset.add_sum_erase K w hb, hw_b₂, hsum_erase]
        omega
      · have hsubV₁ : ∀ u ∈ K, u.1 ∈ V₁ := by
          intro u hu
          rcases u.2 with h | h | h
          · exact h
          · have heq : u = ua₂ := Subtype.ext h
            exact absurd (heq ▸ hu) ha
          · have heq : u = ub₂ := Subtype.ext (Set.mem_singleton_iff.mp h)
            exact absurd (heq ▸ hu) hb
        have hsum : ∑ u ∈ K, w u = K.card := by
          calc ∑ u ∈ K, w u = ∑ u ∈ K, 1
              := Finset.sum_congr rfl (fun u hu => hw_V₁ u.1 (hsubV₁ u hu))
            _ = K.card := by simp
        rw [hsum]
        let KV : Finset V := K.image Subtype.val
        have hKV_card : KV.card = K.card := Finset.card_image_of_injective K Subtype.val_injective
        have hKV_clique : G.IsClique (KV : Set V) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
          exact hK hux huy (fun h => hxy (congrArg Subtype.val h))
        rw [← hKV_card]
        exact hKV_clique.card_le_cliqueNum
  have hE_col : E.Colorable G.cliqueNum := by
    have h1 := (isPerfect_iff_forall_induce_colorable E).mp hE_perf Set.univ
    have hle : (E.induce Set.univ).cliqueNum ≤ E.cliqueNum := by
      obtain ⟨K, hK⟩ := (E.induce Set.univ).exists_isNClique_cliqueNum
      have hK_img : E.IsClique ((K.image Subtype.val : Finset _) : Set _) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
        exact hK.1 hux huy (fun h => hxy (congrArg Subtype.val h))
      calc (E.induce Set.univ).cliqueNum = K.card := hK.card_eq.symm
        _ = (K.image Subtype.val).card
            := (Finset.card_image_of_injective K Subtype.val_injective).symm
        _ ≤ E.cliqueNum := hK_img.card_le_cliqueNum
    obtain ⟨c2⟩ := h1.mono (le_trans hle hE_cliqueNum)
    exact ⟨Coloring.mk (fun x => c2 ⟨x, Set.mem_univ x⟩) (fun hadj => c2.valid hadj)⟩
  obtain ⟨col⟩ := hE_col
  let CA : Finset (Fin G.cliqueNum) := Finset.univ.image (fun i : Fin (w ua₂) => col ⟨ua₂, i⟩)
  let CB : Finset (Fin G.cliqueNum) := Finset.univ.image (fun i : Fin (w ub₂) => col ⟨ub₂, i⟩)
  let S₁A : Finset (Fin G.cliqueNum) := CAᶜ
  let S₁B : Finset (Fin G.cliqueNum) := CBᶜ
  let I₁ : Fin G.cliqueNum → Set V := fun c =>
    {v : V | ∃ (hv : v ∈ V₁) (i : Fin (w ⟨v, Or.inl hv⟩)), col ⟨⟨v, Or.inl hv⟩, i⟩ = c}
  have hCA_card : CA.card = w ua₂ := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      have hadj : E.Adj ⟨ua₂, i⟩ ⟨ua₂, j⟩ := Or.inl ⟨rfl, fun h => hne (by simpa using h)⟩
      exact col.valid hadj hij
  have hCB_card : CB.card = w ub₂ := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      have hadj : E.Adj ⟨ub₂, i⟩ ⟨ub₂, j⟩ := Or.inl ⟨rfl, fun h => hne (by simpa using h)⟩
      exact col.valid hadj hij
  have hS₁A_card : S₁A.card = (G.induce A₁).cliqueNum := by
    rw [Finset.card_compl, Fintype.card_fin, hCA_card, hw_a₂]
    omega
  have hS₁B_card : S₁B.card = (G.induce B₁).cliqueNum := by
    rw [Finset.card_compl, Fintype.card_fin, hCB_card, hw_b₂]
    omega
  have hdisjA : ∀ c, c ∉ S₁A → Disjoint (I₁ c) A₁ := by
    intro c hc
    rw [Set.disjoint_left]
    intro v ⟨hv₁, i, hcolv⟩ hvA₁
    have hcCA : c ∈ CA := by simpa [S₁A] using hc
    rcases Finset.mem_image.mp hcCA with ⟨j, _, hcolj⟩
    have hadj : E.Adj ⟨⟨v, Or.inl hv₁⟩, i⟩ ⟨ua₂, j⟩ :=
      Or.inr (hcompA v hvA₁ a₂ ha₂)
    exact col.valid hadj (hcolv.trans hcolj.symm)
  have hdisjB : ∀ c, c ∉ S₁B → Disjoint (I₁ c) B₁ := by
    intro c hc
    rw [Set.disjoint_left]
    intro v ⟨hv₁, i, hcolv⟩ hvB₁
    have hcCB : c ∈ CB := by simpa [S₁B] using hc
    rcases Finset.mem_image.mp hcCB with ⟨j, _, hcolj⟩
    have hadj : E.Adj ⟨⟨v, Or.inl hv₁⟩, i⟩ ⟨ub₂, j⟩ :=
      Or.inr (hcompB v hvB₁ b₂ hb₂)
    exact col.valid hadj (hcolv.trans hcolj.symm)
  refine ⟨S₁A, S₁B, I₁, hS₁A_card, hS₁B_card, ?_, ?_, ?_, ?_, hdisjA, ?_, hdisjB⟩
  · intro c v ⟨hv₁, _, _⟩
    exact hv₁
  · intro c u ⟨hu₁, iu, hcolu⟩ v ⟨hv₁, iv, hcolv⟩ hne hadj
    have hEadj : E.Adj ⟨⟨u, Or.inl hu₁⟩, iu⟩ ⟨⟨v, Or.inl hv₁⟩, iv⟩ := Or.inr hadj
    exact col.valid hEadj (hcolu.trans hcolv.symm)
  · intro c K hK hKV₁
    let f : K → Fin G.cliqueNum := fun x =>
      col ⟨⟨x.1, Or.inl (hKV₁ x.2)⟩, ⟨0, by rw [hw_V₁ x.1 (hKV₁ x.2)]; omega⟩⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hadj : G.Adj x.1 y.1 := hK.1 x.2 y.2 (fun h => hne (Subtype.ext h))
      have hEadj : E.Adj
          ⟨⟨x.1, Or.inl (hKV₁ x.2)⟩, ⟨0, by rw [hw_V₁ x.1 (hKV₁ x.2)]; omega⟩⟩
          ⟨⟨y.1, Or.inl (hKV₁ y.2)⟩, ⟨0, by rw [hw_V₁ y.1 (hKV₁ y.2)]; omega⟩⟩ := Or.inr hadj
      exact col.valid hEadj hxy
    have hcard : Fintype.card K = Fintype.card (Fin G.cliqueNum) := by
      rw [Fintype.card_coe, Fintype.card_fin, hK.card_eq]
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
    obtain ⟨⟨v, hvK⟩, hfv⟩ := hf_surj c
    exact ⟨v, ⟨hKV₁ hvK, ⟨0, by rw [hw_V₁ v (hKV₁ hvK)]; omega⟩, hfv⟩, hvK⟩
  · intro c hc K hK hKA₁
    let f : K → S₁A := fun x =>
      ⟨col ⟨⟨x.1, Or.inl (hA₁V₁ (hKA₁ x.2))⟩, ⟨0, by rw [hw_V₁ x.1 (hA₁V₁ (hKA₁ x.2))]; omega⟩⟩,
        by
          by_contra hnot
          exact (hdisjA _ hnot).le_bot
            ⟨⟨hA₁V₁ (hKA₁ x.2), ⟨0, by rw [hw_V₁ x.1 (hA₁V₁ (hKA₁ x.2))]; omega⟩, rfl⟩, hKA₁ x.2⟩⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hadj : G.Adj x.1 y.1 := hK.1 x.2 y.2 (fun h => hne (Subtype.ext h))
      have hEadj : E.Adj
          ⟨⟨x.1, Or.inl (hA₁V₁ (hKA₁ x.2))⟩, ⟨0, by rw [hw_V₁ x.1 (hA₁V₁ (hKA₁ x.2))]; omega⟩⟩
          ⟨⟨y.1, Or.inl (hA₁V₁ (hKA₁ y.2))⟩, ⟨0, by rw [hw_V₁ y.1 (hA₁V₁ (hKA₁ y.2))]; omega⟩⟩ :=
        Or.inr hadj
      exact col.valid hEadj (congrArg Subtype.val hxy)
    have hcard : Fintype.card K = Fintype.card S₁A := by
      rw [Fintype.card_coe, Fintype.card_coe, hK.card_eq, hS₁A_card]
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
    obtain ⟨⟨v, hvK⟩, hfv⟩ := hf_surj ⟨c, hc⟩
    exact ⟨v, ⟨hA₁V₁ (hKA₁ hvK), ⟨0, by rw [hw_V₁ v (hA₁V₁ (hKA₁ hvK))]; omega⟩,
        congrArg Subtype.val hfv⟩, hvK⟩
  · intro c hc K hK hKB₁
    let f : K → S₁B := fun x =>
      ⟨col ⟨⟨x.1, Or.inl (hB₁V₁ (hKB₁ x.2))⟩, ⟨0, by rw [hw_V₁ x.1 (hB₁V₁ (hKB₁ x.2))]; omega⟩⟩,
        by
          by_contra hnot
          exact (hdisjB _ hnot).le_bot
            ⟨⟨hB₁V₁ (hKB₁ x.2), ⟨0, by rw [hw_V₁ x.1 (hB₁V₁ (hKB₁ x.2))]; omega⟩, rfl⟩, hKB₁ x.2⟩⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hadj : G.Adj x.1 y.1 := hK.1 x.2 y.2 (fun h => hne (Subtype.ext h))
      have hEadj : E.Adj
          ⟨⟨x.1, Or.inl (hB₁V₁ (hKB₁ x.2))⟩, ⟨0, by rw [hw_V₁ x.1 (hB₁V₁ (hKB₁ x.2))]; omega⟩⟩
          ⟨⟨y.1, Or.inl (hB₁V₁ (hKB₁ y.2))⟩, ⟨0, by rw [hw_V₁ y.1 (hB₁V₁ (hKB₁ y.2))]; omega⟩⟩ :=
        Or.inr hadj
      exact col.valid hEadj (congrArg Subtype.val hxy)
    have hcard : Fintype.card K = Fintype.card S₁B := by
      rw [Fintype.card_coe, Fintype.card_coe, hK.card_eq, hS₁B_card]
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
    obtain ⟨⟨v, hvK⟩, hfv⟩ := hf_surj ⟨c, hc⟩
    exact ⟨v, ⟨hB₁V₁ (hKB₁ hvK), ⟨0, by rw [hw_V₁ v (hB₁V₁ (hKB₁ hvK))]; omega⟩,
        congrArg Subtype.val hfv⟩, hvK⟩

/-- **Cornuéjols–Cunningham 2-Join Clique-Number Theorem**: in any finite minimum imperfect
graph admitting a proper non-adjacent 2-join `(V₁, V₂; A₁, B₁, A₂, B₂)`, all four attachment
sets have the same clique number, equal to half of `G.cliqueNum`. -/
theorem IsMinimumImperfect.twoJoin_cliqueNum_eq [Finite V] (G : SimpleGraph V)
    (V₁ V₂ A₁ B₁ A₂ B₂ : Set V)
    (hG : IsMinimumImperfect G) (hJ : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂)
    {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁) (hnonadj₁ : ¬ G.Adj a₁ b₁)
    (hrest₁ : (V₁ \ {a₁, b₁}).Nonempty)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂) (hnonadj₂ : ¬ G.Adj a₂ b₂)
    (hrest₂ : (V₂ \ {a₂, b₂}).Nonempty) :
    (G.induce A₁).cliqueNum = (G.induce B₁).cliqueNum ∧
      (G.induce A₁).cliqueNum = (G.induce A₂).cliqueNum ∧
      (G.induce A₁).cliqueNum = (G.induce B₂).cliqueNum ∧
      2 * (G.induce A₁).cliqueNum = G.cliqueNum := by
  classical
  rcases hJ with ⟨hVdisj, hVunion, hA₁, hB₁, hAB₁, hA₁ne, hB₁ne,
    hA₂, hB₂, hAB₂, hA₂ne, hB₂ne, hcompA, hcompB, hcross⟩
  have hJ : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂ :=
    ⟨hVdisj, hVunion, hA₁, hB₁, hAB₁, hA₁ne, hB₁ne,
      hA₂, hB₂, hAB₂, hA₂ne, hB₂ne, hcompA, hcompB, hcross⟩
  have hJ_symm : IsTwoJoin G V₂ V₁ A₂ B₂ A₁ B₁ :=
    ⟨hVdisj.symm, Set.union_comm V₁ V₂ ▸ hVunion,
      hA₂, hB₂, hAB₂, hA₂ne, hB₂ne,
      hA₁, hB₁, hAB₁, hA₁ne, hB₁ne,
      isCompleteBetween_symm hcompA, isCompleteBetween_symm hcompB,
      fun u hu v hv hadj => (hcross v hv u hu hadj.symm).imp And.symm And.symm⟩
  obtain ⟨S₁A, S₁B, I₁, hS₁A_card, hS₁B_card, hI₁_sub, hI₁_indep,
    hI₁_hitV₁, hI₁_hitA₁, hI₁_disjA₁, hI₁_hitB₁, hI₁_disjB₁⟩ :=
    twoJoin_side_colorClasses hG hJ ha₂ hb₂ hnonadj₂ hrest₂
  obtain ⟨S₂A, S₂B, I₂, hS₂A_card, hS₂B_card, hI₂_sub, hI₂_indep,
    hI₂_hitV₂, hI₂_hitA₂, hI₂_disjA₂, hI₂_hitB₂, hI₂_disjB₂⟩ :=
    twoJoin_side_colorClasses hG hJ_symm ha₁ hb₁ hnonadj₁ hrest₁
  have clique_card_le : ∀ {X : Set V} {K : Finset V},
      G.IsClique (K : Set V) → (K : Set V) ⊆ X → K.card ≤ (G.induce X).cliqueNum := by
    intro X K hK hsub
    have : Fintype X := Fintype.ofFinite X
    have hbdd : BddAbove {n | ∃ s, (G.induce X).IsNClique n s} := ⟨Fintype.card X, by
      rintro n ⟨s, hs⟩
      exact hs.2 ▸ Finset.card_le_univ s⟩
    let K' : Finset X := K.attach.map
      ⟨fun x => ⟨x.1, hsub x.2⟩, fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hK' : (G.induce X).IsNClique K.card K' := by
      refine ⟨?_, by simp [K']⟩
      intro x hx y hy hne
      simp only [K', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact hK ha hb (fun h => hne (Subtype.ext h))
    exact le_csSup hbdd ⟨K', hK'⟩
  have hpos : ∀ {X : Set V}, X.Nonempty → 0 < (G.induce X).cliqueNum := by
    intro X ⟨x, hx⟩
    have h1 := clique_card_le (K := {x}) (by simp) (by simpa)
    simp only [Finset.card_singleton] at h1
    omega
  have hA₁_pos : 0 < (G.induce A₁).cliqueNum := hpos hA₁ne
  have hB₁_pos : 0 < (G.induce B₁).cliqueNum := hpos hB₁ne
  have hA₂_pos : 0 < (G.induce A₂).cliqueNum := hpos hA₂ne
  have hB₂_pos : 0 < (G.induce B₂).cliqueNum := hpos hB₂ne
  have hA_disj : Disjoint A₁ A₂ := hVdisj.mono hA₁ hA₂
  have hB_disj : Disjoint B₁ B₂ := hVdisj.mono hB₁ hB₂
  have hA_le : (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum ≤ G.cliqueNum :=
    cliqueNum_add_le_of_completeBetween hA_disj hcompA
  have hB_le : (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum ≤ G.cliqueNum :=
    cliqueNum_add_le_of_completeBetween hB_disj hcompB
  have hne_univ : ∀ {S : Finset (Fin G.cliqueNum)}, S.card < G.cliqueNum → S ≠ Finset.univ := by
    intro S hlt hEq
    rw [hEq, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl _ hlt
  have hS₁A_ne : S₁A.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁B_ne : S₁B.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂A_ne : S₂A.Nonempty := Finset.card_pos.mp (by omega)
  have hS₂B_ne : S₂B.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁A_lt : S₁A ≠ Finset.univ := hne_univ (by omega)
  have hS₁B_lt : S₁B ≠ Finset.univ := hne_univ (by omega)
  have hS₂A_lt : S₂A ≠ Finset.univ := hne_univ (by omega)
  have hS₂B_lt : S₂B ≠ Finset.univ := hne_univ (by omega)
  have hno_pair : ∀ c₁ c₂ : Fin G.cliqueNum,
      (c₁ ∉ S₁A ∨ c₂ ∉ S₂A) →
      (c₁ ∉ S₁B ∨ c₂ ∉ S₂B) →
      (c₁ ∈ S₁A ∨ c₂ ∈ S₂A ∨ (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum < G.cliqueNum) →
      (c₁ ∈ S₁B ∨ c₂ ∈ S₂B ∨ (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum < G.cliqueNum) →
      False := by
    intro c₁ c₂ hdisjA hdisjB hhitA hhitB
    have hindep : G.IsIndepSet (I₁ c₁ ∪ I₂ c₂) := by
      intro u hu v hv hne hadj
      rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
      · exact hI₁_indep c₁ hu₁ hv₁ hne hadj
      · rcases hcross u (hI₁_sub c₁ hu₁) v (hI₂_sub c₂ hv₂) hadj with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
        · rcases hdisjA with h1 | h2
          · exact (hI₁_disjA₁ c₁ h1).le_bot ⟨hu₁, huA⟩
          · exact (hI₂_disjA₂ c₂ h2).le_bot ⟨hv₂, hvA⟩
        · rcases hdisjB with h1 | h2
          · exact (hI₁_disjB₁ c₁ h1).le_bot ⟨hu₁, huB⟩
          · exact (hI₂_disjB₂ c₂ h2).le_bot ⟨hv₂, hvB⟩
      · rcases hcross v (hI₁_sub c₁ hv₁) u (hI₂_sub c₂ hu₂) hadj.symm with ⟨hvA, huA⟩ | ⟨hvB, huB⟩
        · rcases hdisjA with h1 | h2
          · exact (hI₁_disjA₁ c₁ h1).le_bot ⟨hv₁, hvA⟩
          · exact (hI₂_disjA₂ c₂ h2).le_bot ⟨hu₂, huA⟩
        · rcases hdisjB with h1 | h2
          · exact (hI₁_disjB₁ c₁ h1).le_bot ⟨hv₁, hvB⟩
          · exact (hI₂_disjB₂ c₂ h2).le_bot ⟨hu₂, huB⟩
      · exact hI₂_indep c₂ hu₂ hv₂ hne hadj
    obtain ⟨K, hK, hKdisj⟩ := hG.exists_maxClique_disjoint_of_isIndepSet (I₁ c₁ ∪ I₂ c₂) hindep
    rcases hJ.clique_cases hK.1 with hKV₁ | hKV₂ | hKA | hKB
    · obtain ⟨x, hx₁, hxK⟩ := hI₁_hitV₁ c₁ K hK hKV₁
      exact hKdisj.le_bot ⟨Or.inl hx₁, hxK⟩
    · obtain ⟨x, hx₂, hxK⟩ := hI₂_hitV₂ c₂ K hK hKV₂
      exact hKdisj.le_bot ⟨Or.inr hx₂, hxK⟩
    · let K₁ := K.filter (· ∈ A₁)
      let K₂ := K.filter (· ∈ A₂)
      have hK₁sub : (K₁ : Set V) ⊆ A₁ := fun x hx => (Finset.mem_filter.mp hx).2
      have hK₂sub : (K₂ : Set V) ⊆ A₂ := fun x hx => (Finset.mem_filter.mp hx).2
      have hK₁K : K₁ ⊆ K := Finset.filter_subset _ _
      have hK₂K : K₂ ⊆ K := Finset.filter_subset _ _
      have hK₁cl : G.IsClique (K₁ : Set V) := hK.1.subset (Finset.coe_subset.mpr hK₁K)
      have hK₂cl : G.IsClique (K₂ : Set V) := hK.1.subset (Finset.coe_subset.mpr hK₂K)
      have hK₁le : K₁.card ≤ (G.induce A₁).cliqueNum := clique_card_le hK₁cl hK₁sub
      have hK₂le : K₂.card ≤ (G.induce A₂).cliqueNum := clique_card_le hK₂cl hK₂sub
      have hKunion : K₁ ∪ K₂ = K := by
        ext x
        simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases hKA hx with h1 | h2
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2⟩
      have hKdisj12 : Disjoint K₁ K₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hA_disj.le_bot ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
      have hKcard : K₁.card + K₂.card = G.cliqueNum := by
        rw [← Finset.card_union_of_disjoint hKdisj12, hKunion, hK.2]
      rcases hhitA with hc₁ | hc₂ | hlt
      · have hK₁eq : K₁.card = (G.induce A₁).cliqueNum := by omega
        obtain ⟨x, hx₁, hxK₁⟩ := hI₁_hitA₁ c₁ hc₁ K₁ ⟨hK₁cl, hK₁eq⟩ hK₁sub
        exact hKdisj.le_bot ⟨Or.inl hx₁, hK₁K hxK₁⟩
      · have hK₂eq : K₂.card = (G.induce A₂).cliqueNum := by omega
        obtain ⟨x, hx₂, hxK₂⟩ := hI₂_hitA₂ c₂ hc₂ K₂ ⟨hK₂cl, hK₂eq⟩ hK₂sub
        exact hKdisj.le_bot ⟨Or.inr hx₂, hK₂K hxK₂⟩
      · omega
    · let K₁ := K.filter (· ∈ B₁)
      let K₂ := K.filter (· ∈ B₂)
      have hK₁sub : (K₁ : Set V) ⊆ B₁ := fun x hx => (Finset.mem_filter.mp hx).2
      have hK₂sub : (K₂ : Set V) ⊆ B₂ := fun x hx => (Finset.mem_filter.mp hx).2
      have hK₁K : K₁ ⊆ K := Finset.filter_subset _ _
      have hK₂K : K₂ ⊆ K := Finset.filter_subset _ _
      have hK₁cl : G.IsClique (K₁ : Set V) := hK.1.subset (Finset.coe_subset.mpr hK₁K)
      have hK₂cl : G.IsClique (K₂ : Set V) := hK.1.subset (Finset.coe_subset.mpr hK₂K)
      have hK₁le : K₁.card ≤ (G.induce B₁).cliqueNum := clique_card_le hK₁cl hK₁sub
      have hK₂le : K₂.card ≤ (G.induce B₂).cliqueNum := clique_card_le hK₂cl hK₂sub
      have hKunion : K₁ ∪ K₂ = K := by
        ext x
        simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          rcases hKB hx with h1 | h2
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr ⟨hx, h2⟩
      have hKdisj12 : Disjoint K₁ K₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hB_disj.le_bot ⟨(Finset.mem_filter.mp hx1).2, (Finset.mem_filter.mp hx2).2⟩
      have hKcard : K₁.card + K₂.card = G.cliqueNum := by
        rw [← Finset.card_union_of_disjoint hKdisj12, hKunion, hK.2]
      rcases hhitB with hc₁ | hc₂ | hlt
      · have hK₁eq : K₁.card = (G.induce B₁).cliqueNum := by omega
        obtain ⟨x, hx₁, hxK₁⟩ := hI₁_hitB₁ c₁ hc₁ K₁ ⟨hK₁cl, hK₁eq⟩ hK₁sub
        exact hKdisj.le_bot ⟨Or.inl hx₁, hK₁K hxK₁⟩
      · have hK₂eq : K₂.card = (G.induce B₂).cliqueNum := by omega
        obtain ⟨x, hx₂, hxK₂⟩ := hI₂_hitB₂ c₂ hc₂ K₂ ⟨hK₂cl, hK₂eq⟩ hK₂sub
        exact hKdisj.le_bot ⟨Or.inr hx₂, hK₂K hxK₂⟩
      · omega
  have hv1 : ¬ ((S₁A ∩ S₁B).Nonempty ∧ (S₂A ∪ S₂B)ᶜ.Nonempty) := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rw [Finset.mem_inter] at hc₁
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hc₂
    exact hno_pair c₁ c₂ (Or.inr hc₂.1) (Or.inr hc₂.2) (Or.inl hc₁.1) (Or.inl hc₁.2)
  have hv2 : ¬ ((S₁A \ S₁B).Nonempty ∧ (S₂B \ S₂A).Nonempty) := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rw [Finset.mem_sdiff] at hc₁ hc₂
    exact hno_pair c₁ c₂ (Or.inr hc₂.2) (Or.inl hc₁.2) (Or.inl hc₁.1) (Or.inr (Or.inl hc₂.1))
  have hv3 : ¬ ((S₁B \ S₁A).Nonempty ∧ (S₂A \ S₂B).Nonempty) := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rw [Finset.mem_sdiff] at hc₁ hc₂
    exact hno_pair c₁ c₂ (Or.inl hc₁.2) (Or.inr hc₂.2) (Or.inr (Or.inl hc₂.1)) (Or.inl hc₁.1)
  have hv4 : ¬ ((S₁A ∪ S₁B)ᶜ.Nonempty ∧ (S₂A ∩ S₂B).Nonempty) := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hc₁
    rw [Finset.mem_inter] at hc₂
    exact hno_pair c₁ c₂ (Or.inl hc₁.1) (Or.inl hc₁.2)
      (Or.inr (Or.inl hc₂.1)) (Or.inr (Or.inl hc₂.2))
  rcases finset_venn_dichotomy hS₁A_ne hS₁A_lt hS₁B_ne hS₁B_lt hS₂A_ne hS₂A_lt hS₂B_ne hS₂B_lt
      hv1 hv2 hv3 hv4 with ⟨h1eq, h2disj, h2univ⟩ | ⟨h2eq, h1disj, h1univ⟩
  · have h1card : (G.induce A₁).cliqueNum = (G.induce B₁).cliqueNum := by
      rw [← hS₁A_card, ← hS₁B_card, h1eq]
    have h2sum : (G.induce A₂).cliqueNum + (G.induce B₂).cliqueNum = G.cliqueNum := by
      rw [← hS₂A_card, ← hS₂B_card, ← Finset.card_union_of_disjoint h2disj, h2univ,
        Finset.card_univ, Fintype.card_fin]
    have hnot_c₁ : ∃ c₁ : Fin G.cliqueNum, c₁ ∉ S₁A := by
      by_contra h
      push Not at h
      exact hS₁A_lt (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨c₁, hc₁A⟩ := hnot_c₁
    have hc₁B : c₁ ∉ S₁B := h1eq ▸ hc₁A
    have hA_eq : (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum = G.cliqueNum := by
      by_contra hne
      have hlt : (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum < G.cliqueNum := by omega
      obtain ⟨c₂, hc₂B⟩ := hS₂B_ne
      exact hno_pair c₁ c₂ (Or.inl hc₁A) (Or.inl hc₁B) (Or.inr (Or.inr hlt)) (Or.inr (Or.inl hc₂B))
    have hB_eq : (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum = G.cliqueNum := by
      by_contra hne
      have hlt : (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum < G.cliqueNum := by omega
      obtain ⟨c₂, hc₂A⟩ := hS₂A_ne
      exact hno_pair c₁ c₂ (Or.inl hc₁A) (Or.inl hc₁B) (Or.inr (Or.inl hc₂A)) (Or.inr (Or.inr hlt))
    omega
  · have h2card : (G.induce A₂).cliqueNum = (G.induce B₂).cliqueNum := by
      rw [← hS₂A_card, ← hS₂B_card, h2eq]
    have h1sum : (G.induce A₁).cliqueNum + (G.induce B₁).cliqueNum = G.cliqueNum := by
      rw [← hS₁A_card, ← hS₁B_card, ← Finset.card_union_of_disjoint h1disj, h1univ,
        Finset.card_univ, Fintype.card_fin]
    have hnot_c₂ : ∃ c₂ : Fin G.cliqueNum, c₂ ∉ S₂A := by
      by_contra h
      push Not at h
      exact hS₂A_lt (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨c₂, hc₂A⟩ := hnot_c₂
    have hc₂B : c₂ ∉ S₂B := h2eq ▸ hc₂A
    have hA_eq : (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum = G.cliqueNum := by
      by_contra hne
      have hlt : (G.induce A₁).cliqueNum + (G.induce A₂).cliqueNum < G.cliqueNum := by omega
      obtain ⟨c₁, hc₁B⟩ := hS₁B_ne
      exact hno_pair c₁ c₂ (Or.inr hc₂A) (Or.inr hc₂B) (Or.inr (Or.inr hlt)) (Or.inl hc₁B)
    have hB_eq : (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum = G.cliqueNum := by
      by_contra hne
      have hlt : (G.induce B₁).cliqueNum + (G.induce B₂).cliqueNum < G.cliqueNum := by omega
      obtain ⟨c₁, hc₁A⟩ := hS₁A_ne
      exact hno_pair c₁ c₂ (Or.inr hc₂A) (Or.inr hc₂B) (Or.inl hc₁A) (Or.inr (Or.inr hlt))
    omega

/-- Every finite minimum imperfect graph admitting a proper non-adjacent 2-join has even
clique number. -/
theorem IsMinimumImperfect.even_cliqueNum_of_twoJoin [Finite V] (G : SimpleGraph V)
    (V₁ V₂ A₁ B₁ A₂ B₂ : Set V)
    (hG : IsMinimumImperfect G) (hJ : IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂)
    {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ A₁) (hb₁ : b₁ ∈ B₁) (hnonadj₁ : ¬ G.Adj a₁ b₁)
    (hrest₁ : (V₁ \ {a₁, b₁}).Nonempty)
    (ha₂ : a₂ ∈ A₂) (hb₂ : b₂ ∈ B₂) (hnonadj₂ : ¬ G.Adj a₂ b₂)
    (hrest₂ : (V₂ \ {a₂, b₂}).Nonempty) : Even G.cliqueNum := by
  have h := IsMinimumImperfect.twoJoin_cliqueNum_eq G V₁ V₂ A₁ B₁ A₂ B₂ hG hJ
    ha₁ hb₁ hnonadj₁ hrest₁ ha₂ hb₂ hnonadj₂ hrest₂
  exact ⟨(G.induce A₁).cliqueNum, by omega⟩

/-! ## Section 5: Homogeneous Sets, Homogeneous Pairs, and Berge Odd Paths -/

/-- A *homogeneous set* in `G` is a proper vertex set of size at least `2` such that every
outside vertex is either complete or anticomplete to it. -/
def IsHomogeneousSet (G : SimpleGraph V) (X : Set V) : Prop :=
  (∃ x y, x ∈ X ∧ y ∈ X ∧ x ≠ y) ∧ X ≠ Set.univ ∧
    ∀ v ∉ X, (∀ x ∈ X, G.Adj v x) ∨ (∀ x ∈ X, ¬ G.Adj v x)

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join
