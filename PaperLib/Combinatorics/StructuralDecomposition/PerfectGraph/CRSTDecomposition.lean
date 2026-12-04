module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClassesCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2JoinCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.PrismsWheels
import Mathlib.Tactic

public section

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.CRSTDecomposition

open SimpleGraph
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.PrismsWheels

universe u

variable {V : Type u} {W : Type u}

/-! ### 1. The Five Basic Perfect Graph Classes -/

/-- A graph belongs to one of the five basic classes in the structural decomposition of Berge
graphs: bipartite graphs, complements of bipartite graphs, line graphs of bipartite graphs,
complements of line graphs of bipartite graphs, and double split graphs. -/
@[expose] def IsBasicPerfectClass (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∨ Gᶜ.IsBipartite ∨
    IsLineGraphOfBipartite G ∨ IsLineGraphOfBipartite Gᶜ ∨
    IsDoubleSplit G

/-- Graph isomorphism preserves perfection. -/
lemma isPerfect_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : H.IsPerfect) : G.IsPerfect := e.toEmbedding.isPerfect hH

/-- Every line graph of a bipartite graph is perfect. -/
lemma isPerfect_of_isLineGraphOfBipartite {G : SimpleGraph V}
    (hG : IsLineGraphOfBipartite G) : G.IsPerfect := by
  rcases hG with ⟨W, H, hH, ⟨e⟩⟩
  exact isPerfect_of_iso e (isPerfect_lineGraph_of_isBipartite hH)

/-- The class of basic perfect graphs is closed under graph complementation. -/
theorem IsBasicPerfectClass.compl {G : SimpleGraph V}
    (hG : IsBasicPerfectClass G) : IsBasicPerfectClass Gᶜ := by
  rcases hG with h | h | h | h | h
  · exact Or.inr (Or.inl (by simpa using h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.compl)))

/-- A graph is in one of the five basic classes if and only if its complement is. -/
@[simp]
theorem isBasicPerfectClass_compl_iff (G : SimpleGraph V) :
    IsBasicPerfectClass Gᶜ ↔ IsBasicPerfectClass G :=
  ⟨fun h => by simpa using h.compl, IsBasicPerfectClass.compl⟩

/-- Every graph in the five basic classes is perfect. -/
theorem IsBasicPerfectClass.isPerfect {G : SimpleGraph V}
    (hG : IsBasicPerfectClass G) : G.IsPerfect := by
  rcases hG with h | h | h | h | h
  · exact isPerfect_of_colorable_two h
  · exact isPerfect_compl_iff.mp (isPerfect_of_colorable_two h)
  · exact isPerfect_of_isLineGraphOfBipartite h
  · exact isPerfect_compl_iff.mp (isPerfect_of_isLineGraphOfBipartite h)
  · exact h.isPerfect

/-- Every graph in the five basic classes is Berge. -/
theorem IsBasicPerfectClass.isBerge {G : SimpleGraph V}
    (hG : IsBasicPerfectClass G) : IsBerge G :=
  isBerge_of_isPerfect hG.isPerfect

/-- Every induced subgraph of a line graph of a bipartite graph is again a line graph of a
bipartite graph. -/
lemma IsLineGraphOfBipartite.induce {G : SimpleGraph V}
    (hG : IsLineGraphOfBipartite G) (S : Set V) :
    IsLineGraphOfBipartite (G.induce S) := by
  rcases hG with ⟨W, H, hH, ⟨e⟩⟩
  let H' : SimpleGraph W :=
    { Adj := fun u v => H.Adj u v ∧ ∃ x ∈ S, (e x : Sym2 W) = s(u, v)
      symm := ⟨fun _ _ ⟨h, x, hx, he⟩ => ⟨h.symm, x, hx, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => H.ne_of_adj h rfl⟩ }
  have hle : H' ≤ H := fun _ _ h => h.1
  have hH' : H'.IsBipartite := by
    rcases hH with ⟨c⟩
    exact ⟨c.comp (SimpleGraph.Hom.ofLE hle)⟩
  have hmem : ∀ x : S, (e x.1 : Sym2 W) ∈ H'.edgeSet := by
    intro x
    have hx := (e x.1).2
    generalize hq : (e x.1 : Sym2 W) = q at hx ⊢
    induction q using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hx ⊢
      exact ⟨hx, x.1, x.2, hq⟩
  have hmem_inv : ∀ y : H'.edgeSet, e.symm ⟨y.1, SimpleGraph.edgeSet_mono hle y.2⟩ ∈ S := by
    rintro ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ u v =>
      have hq' : H'.Adj u v := by simpa only [SimpleGraph.mem_edgeSet] using hq
      rcases hq'.2 with ⟨x, hx, he⟩
      have hsub : (⟨s(u, v), SimpleGraph.edgeSet_mono hle hq⟩ : H.edgeSet) = e x :=
        Subtype.ext he.symm
      simpa [hsub] using hx
  refine ⟨W, H', hH', ⟨{
    toFun := fun x => ⟨(e x.1).1, hmem x⟩
    invFun := fun y => ⟨e.symm ⟨y.1, SimpleGraph.edgeSet_mono hle y.2⟩, hmem_inv y⟩
    left_inv := fun x => by
      ext
      have hsub : (⟨(e x.1).1, SimpleGraph.edgeSet_mono hle (hmem x)⟩ : H.edgeSet) = e x.1 :=
        Subtype.ext rfl
      simp [hsub]
    right_inv := fun y => by
      ext
      simp
    map_rel_iff' := by
      intro x y
      rw [SimpleGraph.induce_adj, ← e.map_rel_iff]
      simp [SimpleGraph.lineGraph, Subtype.ext_iff]
  }⟩⟩

/-- The five basic classes are closed under taking induced subgraphs. -/
theorem IsBasicPerfectClass.induce {G : SimpleGraph V}
    (hG : IsBasicPerfectClass G) (S : Set V) :
    IsBasicPerfectClass (G.induce S) := by
  have hcompl : (G.induce S)ᶜ = Gᶜ.induce S := by
    ext u v
    simp [ne_eq, Subtype.ext_iff]
  rcases hG with h | h | h | h | h
  · rcases h with ⟨c⟩
    exact Or.inl ⟨c.comp ⟨Subtype.val, fun h => h⟩⟩
  · rcases h with ⟨c⟩
    exact Or.inr (Or.inl (hcompl ▸ ⟨c.comp ⟨Subtype.val, fun h => h⟩⟩))
  · exact Or.inr (Or.inr (Or.inl (IsLineGraphOfBipartite.induce h S)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hcompl ▸ IsLineGraphOfBipartite.induce h S))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (h.induce S))))

/-! ### 2. Structural Decomposition Cutsets -/

/-- `G` admits a 2-join decomposition. -/
@[expose] def HasTwoJoin (G : SimpleGraph V) : Prop :=
  ∃ V₁ V₂ A₁ B₁ A₂ B₂ : Set V, IsTwoJoin G V₁ V₂ A₁ B₁ A₂ B₂

/-- `G` admits a balanced skew partition. -/
@[expose] def HasBalancedSkewPartition (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsBalancedSkewPartition G A B

/-- `G` admits a homogeneous pair. -/
@[expose] def HasHomogeneousPair (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsHomogeneousPair G A B

/-- `G` admits a star cutset. -/
@[expose] def HasStarCutset (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, IsStarCutset G C

/-- `G` admits one of the structural decomposition cutsets: a 2-join, a complement 2-join,
a balanced skew partition, a homogeneous pair, a star cutset, or an antistar cutset. -/
@[expose] def HasCRSTCutset (G : SimpleGraph V) : Prop :=
  HasTwoJoin G ∨ HasTwoJoin Gᶜ ∨ HasBalancedSkewPartition G ∨
    HasHomogeneousPair G ∨ HasStarCutset G ∨ HasStarCutset Gᶜ

/-- `G` admits a cutset that is directly forbidden in every minimum imperfect graph:
a star cutset, an antistar cutset, a clique cutset, or a homogeneous set. -/
@[expose] def HasReducibleCutset (G : SimpleGraph V) : Prop :=
  ∃ C : Set V,
    IsStarCutset G C ∨ IsStarCutset Gᶜ C ∨ IsCliqueCutset G C ∨ IsHomogeneousSet G C

/-- A homogeneous pair in `G` is also a homogeneous pair in the complement `Gᶜ`. -/
lemma isHomogeneousPair_compl {G : SimpleGraph V} {A B : Set V}
    (h : IsHomogeneousPair G A B) : IsHomogeneousPair Gᶜ A B := by
  rcases h with ⟨hdisj, hA, hB, huniv, hpair⟩
  refine ⟨hdisj, hA, hB, huniv, fun v hv => ?_⟩
  have hvA : v ∉ A := fun hmem => hv (Or.inl hmem)
  have hvB : v ∉ B := fun hmem => hv (Or.inr hmem)
  rcases hpair v hv with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inr fun a ha h => h.2 (h1 a ha)
    · exact Or.inl fun a ha => ⟨fun heq => hvA (heq ▸ ha), h1 a ha⟩
  · rcases h2 with h2 | h2
    · exact Or.inr fun b hb h => h.2 (h2 b hb)
    · exact Or.inl fun b hb => ⟨fun heq => hvB (heq ▸ hb), h2 b hb⟩

/-- Having a balanced skew partition is invariant under complementation. -/
lemma HasBalancedSkewPartition.compl {G : SimpleGraph V}
    (h : HasBalancedSkewPartition G) : HasBalancedSkewPartition Gᶜ := by
  rcases h with ⟨A, B, hAB⟩
  exact ⟨B, A, isBalancedSkewPartition_compl_iff.mpr hAB⟩

/-- Having a structural decomposition cutset is closed under complementation. -/
theorem HasCRSTCutset.compl {G : SimpleGraph V}
    (h : HasCRSTCutset G) : HasCRSTCutset Gᶜ := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl (by simpa using h))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h.compl))
  · rcases h with ⟨A, B, hAB⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, isHomogeneousPair_compl hAB⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- A graph admits a structural decomposition cutset if and only if its complement does. -/
@[simp]
theorem hasCRSTCutset_compl_iff (G : SimpleGraph V) :
    HasCRSTCutset Gᶜ ↔ HasCRSTCutset G :=
  ⟨fun h => by simpa using h.compl, HasCRSTCutset.compl⟩

/-- Every nonempty clique cutset is a star cutset. -/
lemma isStarCutset_of_isCliqueCutset_nonempty {G : SimpleGraph V} {C : Set V}
    (hC : IsCliqueCutset G C) (hne : C.Nonempty) : IsStarCutset G C := by
  rcases hne with ⟨c, hc⟩
  refine ⟨⟨c, hc, ?_⟩, hC.2.2⟩
  intro x hx hxc
  exact hC.2.1 hc hx (by rintro rfl; exact hxc rfl)

/-! ### 3. Structural Decomposition and Minimum Imperfect Reduction -/

/-- A graph is structurally decomposable if it either lies in one of the five basic perfect
classes or admits a structural decomposition cutset. -/
@[expose] def IsCRSTDecomposable (G : SimpleGraph V) : Prop :=
  IsBasicPerfectClass G ∨ HasCRSTCutset G

/-- Structural decomposability is closed under complementation. -/
theorem IsCRSTDecomposable.compl {G : SimpleGraph V}
    (hG : IsCRSTDecomposable G) : IsCRSTDecomposable Gᶜ :=
  hG.elim (fun h => Or.inl h.compl) (fun h => Or.inr h.compl)

/-- A graph is structurally decomposable if and only if its complement is. -/
@[simp]
theorem isCRSTDecomposable_compl_iff (G : SimpleGraph V) :
    IsCRSTDecomposable Gᶜ ↔ IsCRSTDecomposable G :=
  ⟨fun h => by simpa using h.compl, IsCRSTDecomposable.compl⟩

/-- Every graph admitting a reducible cutset is structurally decomposable. -/
lemma HasReducibleCutset.isCRSTDecomposable {G : SimpleGraph V}
    (h : HasReducibleCutset G) : IsCRSTDecomposable G := by
  have of_hom : ∀ K : Set V, IsHomogeneousSet G K → IsCRSTDecomposable G := fun K hK => by
    rcases isHomogeneousPair_of_isHomogeneousSet hK with ⟨A, B, _, hAB⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, B, hAB⟩))))
  rcases h with ⟨C, hStar | hAntiStar | hClique | hHom⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C, hStar⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C, hAntiStar⟩)))))
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · by_cases hedgeless : ∀ u v : V, ¬ G.Adj u v
      · exact Or.inl (Or.inl ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2))
          (fun h => (hedgeless _ _ h).elim)⟩)
      · push Not at hedgeless
        rcases hedgeless with ⟨u, v, huv⟩
        have huv_ne : u ≠ v := huv.ne
        rcases hClique.2.2 with ⟨A₁, A₂, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hdisj, hunion, hanti⟩
        have hmem : ∀ x : V, x ∈ A₁ ∨ x ∈ A₂ := fun x => by
          have hx : x ∈ A₁ ∪ A₂ := by rw [hunion]; simp
          exact hx
        rcases hmem u with hu | hu
        · have hv : v ∈ A₁ := (hmem v).resolve_right (fun hv₂ => hanti u hu v hv₂ huv)
          exact of_hom A₁ ⟨⟨u, v, by tauto⟩,
            fun hEq => by rw [hEq] at hdisj; exact Set.disjoint_left.mp hdisj (Set.mem_univ a₂) ha₂,
            fun w hw => Or.inr fun x hx hadj =>
              hanti x hx w ((hmem w).resolve_left hw) hadj.symm⟩
        · have hv : v ∈ A₂ := (hmem v).resolve_left (fun hv₁ => hanti v hv₁ u hu huv.symm)
          exact of_hom A₂ ⟨⟨u, v, by tauto⟩,
            fun hEq => by rw [hEq] at hdisj; exact Set.disjoint_left.mp hdisj ha₁ (Set.mem_univ a₁),
            fun w hw => Or.inr fun x hx hadj =>
              hanti w ((hmem w).resolve_right hw) x hx hadj⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨C, isStarCutset_of_isCliqueCutset_nonempty hClique hne⟩)))))
  · exact of_hom C hHom

/-- No minimum imperfect graph belongs to any of the five basic classes. -/
theorem IsMinimumImperfect.not_isBasicPerfectClass {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) : ¬ IsBasicPerfectClass G :=
  fun hbasic => hG.1 hbasic.isPerfect

/-- No minimum imperfect finite graph admits a reducible cutset. -/
lemma IsMinimumImperfect.not_hasReducibleCutset [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) : ¬ HasReducibleCutset G := by
  rintro ⟨C, hC | hC | hC | hC⟩
  · exact hG.not_isStarCutset C hC
  · exact hG.not_isAntistarCutset C hC
  · exact hG.not_isCliqueCutset C hC
  · exact hG.not_isHomogeneousSet C hC

/-- Every finite imperfect graph contains a minimum imperfect induced subgraph. -/
theorem exists_isMinimumImperfect_of_not_isPerfect [Finite V] (G : SimpleGraph V)
    (hG : ¬ G.IsPerfect) : ∃ S : Set V, IsMinimumImperfect (G.induce S) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex : ∃ n : ℕ, ∃ S : Finset V, S.card = n ∧ ¬ (G.induce (S : Set V)).IsPerfect := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, fun hperf => hG ?_⟩
    let f : G ↪g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun v => ⟨v, by simp⟩
        inj' := fun _ _ h => congrArg Subtype.val h
        map_rel_iff' := Iff.rfl }
    exact f.isPerfect hperf
  obtain ⟨S, hScard, hSnot⟩ := Nat.find_spec hex
  refine ⟨(S : Set V), hSnot, fun T hT => ?_⟩
  by_contra hTnot
  let S' : Finset V := S.filter (fun v => ∃ hv : v ∈ S, (⟨v, hv⟩ : (S : Set V)) ∈ T)
  have hS'sub : S' ⊆ S := Finset.filter_subset _ _
  have hS'lt : S'.card < S.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hS'sub, fun heq => hT ?_⟩
    ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true]
    have hv' : v ∈ S' := by rwa [heq]
    rw [Finset.mem_filter] at hv'
    obtain ⟨_, _, hmem⟩ := hv'
    exact hmem
  have hS'not : ¬ (G.induce (S' : Set V)).IsPerfect := by
    intro hS'perf
    apply hTnot
    let f : (G.induce (S : Set V)).induce T ↪g G.induce (S' : Set V) :=
      { toFun := fun x => ⟨x.1.1, by
          simp only [Finset.mem_coe, S', Finset.mem_filter]
          exact ⟨x.1.2, x.1.2, x.2⟩⟩
        inj' := fun x y h => by
          have h' : x.1.1 = y.1.1 := congrArg (fun z : (S' : Set V) => z.1) h
          exact Subtype.ext (Subtype.ext h')
        map_rel_iff' := Iff.rfl }
    exact f.isPerfect hS'perf
  exact Nat.find_min hex (hScard ▸ hS'lt) ⟨S', rfl, hS'not⟩

/-- A finite graph is perfect if and only if none of its induced subgraphs is minimum
imperfect. -/
theorem isPerfect_iff_forall_induce_not_isMinimumImperfect [Finite V] (G : SimpleGraph V) :
    G.IsPerfect ↔ ∀ S : Set V, ¬ IsMinimumImperfect (G.induce S) := by
  constructor
  · intro hG S hS
    exact hS.1 ((SimpleGraph.Embedding.induce S).isPerfect hG)
  · intro h
    by_contra hG
    obtain ⟨S, hS⟩ := exists_isMinimumImperfect_of_not_isPerfect G hG
    exact h S hS

/-- Inductive descent for perfection: if every induced subgraph of a finite graph `G` either
belongs to the five basic classes, admits a reducible cutset (star cutset, antistar cutset,
clique cutset, or homogeneous set), or is a spanning proper wheel, then `G` is perfect. -/
theorem isPerfect_of_forall_induce_basic_or_reducible [Finite V] (G : SimpleGraph V)
    (h : ∀ S : Set V,
      IsBasicPerfectClass (G.induce S) ∨
      HasReducibleCutset (G.induce S) ∨
      (∃ (n : ℕ) (f : Fin n → S) (c : S),
        IsProperWheel (G.induce S) n f c ∧ Set.range f ∪ {c} = Set.univ)) :
    G.IsPerfect := by
  rw [isPerfect_iff_forall_induce_not_isMinimumImperfect]
  intro S hmin
  rcases h S with hbasic | hred | ⟨n, f, c, hW, hspan⟩
  · exact IsMinimumImperfect.not_isBasicPerfectClass hmin hbasic
  · exact IsMinimumImperfect.not_hasReducibleCutset hmin hred
  · exact PrismsWheels.IsMinimumImperfect.not_isProperWheel_spanning hmin hW hspan

/-- Minimal counterexample reduction theorem for Berge graphs: if a finite Berge graph `G`
is not perfect, then it contains an induced subgraph `H = G.induce S` that is simultaneously
minimum imperfect, Berge, outside all five basic classes, free of star/antistar/clique cutsets
and homogeneous sets, free of spanning proper wheels, and free of pyramids. -/
theorem crst_minimal_counterexample_structure [Finite V] (G : SimpleGraph V)
    (hB : IsBerge G) (hnp : ¬ G.IsPerfect) :
    ∃ S : Set V,
      IsMinimumImperfect (G.induce S) ∧
      IsBerge (G.induce S) ∧
      ¬ IsBasicPerfectClass (G.induce S) ∧
      (∀ C : Set S,
        ¬ IsStarCutset (G.induce S) C ∧
        ¬ IsStarCutset (G.induce S)ᶜ C ∧
        ¬ IsCliqueCutset (G.induce S) C ∧
        ¬ IsHomogeneousSet (G.induce S) C) ∧
      (∀ (n : ℕ) (f : Fin n → S) (c : S),
        IsProperWheel (G.induce S) n f c → Set.range f ∪ {c} ≠ Set.univ) ∧
      (∀ (k₁ k₂ k₃ : ℕ)
        (f₁ : Fin (k₁ + 1) → S) (f₂ : Fin (k₂ + 1) → S) (f₃ : Fin (k₃ + 1) → S),
        ¬ IsPyramid (G.induce S) k₁ k₂ k₃ f₁ f₂ f₃) := by
  rcases exists_isMinimumImperfect_of_not_isPerfect G hnp with ⟨S, hmin⟩
  have hBS : IsBerge (G.induce S) := hB.induce S
  refine ⟨S, hmin, hBS, IsMinimumImperfect.not_isBasicPerfectClass hmin, ?_, ?_, ?_⟩
  · intro C
    exact ⟨hmin.not_isStarCutset C, hmin.not_isAntistarCutset C,
      hmin.not_isCliqueCutset C, hmin.not_isHomogeneousSet C⟩
  · intro n f c hW hspan
    exact PrismsWheels.IsMinimumImperfect.not_isProperWheel_spanning hmin hW hspan
  · intro k₁ k₂ k₃ f₁ f₂ f₃
    exact PrismsWheels.IsBerge.not_isPyramid hBS

/-- Conditional deduction of perfection from structural decomposition: if every induced
subgraph of a finite Berge graph `G` is structurally decomposable and no minimum imperfect
Berge induced subgraph admits a structural decomposition cutset, then `G` is perfect. -/
theorem spgt_of_crst_cutset_elimination [Finite V] (G : SimpleGraph V)
    (hB : IsBerge G)
    (hdecomp : ∀ S : Set V, IsCRSTDecomposable (G.induce S))
    (hcut : ∀ S : Set V,
      IsMinimumImperfect (G.induce S) → IsBerge (G.induce S) → ¬ HasCRSTCutset (G.induce S)) :
    G.IsPerfect := by
  rw [isPerfect_iff_forall_induce_not_isMinimumImperfect]
  intro S hmin
  rcases hdecomp S with hbasic | hC
  · exact IsMinimumImperfect.not_isBasicPerfectClass hmin hbasic
  · exact hcut S hmin (hB.induce S) hC

/-! ### 4. Concrete End-to-End Verifications -/

/-- The 4-vertex path graph `0 - 1 - 2 - 3`, witnessing a nontrivial double split graph with
all four partition parts nonempty. -/
@[expose] def doubleSplitPath4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun i j : Fin 4 =>
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))

/-- `doubleSplitPath4` is a double split graph. -/
lemma doubleSplitPath4_isDoubleSplit : IsDoubleSplit doubleSplitPath4 := by
  refine ⟨⟨{1}, {2}, {0}, {3}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v; fin_cases v <;> simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact Set.subsingleton_singleton.pairwise _
  · exact Set.subsingleton_singleton.pairwise _
  · exact Set.subsingleton_singleton.pairwise _
  · exact Set.subsingleton_singleton.pairwise _
  · intro a _ b₁ hb₁ b₂ hb₂ _ _; simp_all
  · intro b _ a₁ ha₁ a₂ ha₂ _ _; simp_all
  · intro a _ b₁ hb₁ b₂ hb₂ _ _; simp_all
  · intro b _ a₁ ha₁ a₂ ha₂ _ _; simp_all
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [doubleSplitPath4]
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [doubleSplitPath4]
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [doubleSplitPath4]
  · intro a ha b hb
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [doubleSplitPath4]

/-- `k23Graph` lies in the five basic classes (bipartite). -/
theorem k23Graph_isBasicPerfectClass : IsBasicPerfectClass k23Graph :=
  Or.inl k23Graph_isBipartite

/-- `k23Graph` is structurally decomposable. -/
theorem k23Graph_isCRSTDecomposable : IsCRSTDecomposable k23Graph :=
  Or.inl k23Graph_isBasicPerfectClass

/-- `k23Graph` is perfect. -/
theorem k23Graph_isPerfect : k23Graph.IsPerfect :=
  k23Graph_isBasicPerfectClass.isPerfect

/-- The complement of `k23Graph` is structurally decomposable. -/
theorem k23Graph_compl_isCRSTDecomposable : IsCRSTDecomposable k23Graphᶜ :=
  k23Graph_isCRSTDecomposable.compl

/-- `prismGraph6` lies in the five basic classes (line graph of bipartite `K_{2,3}`). -/
theorem prismGraph6_isBasicPerfectClass : IsBasicPerfectClass prismGraph6 :=
  Or.inr (Or.inr (Or.inl prismGraph6_isLineGraphOfBipartite))

/-- `prismGraph6` is structurally decomposable. -/
theorem prismGraph6_isCRSTDecomposable : IsCRSTDecomposable prismGraph6 :=
  Or.inl prismGraph6_isBasicPerfectClass

/-- `prismGraph6` is perfect. -/
theorem prismGraph6_isPerfect : prismGraph6.IsPerfect :=
  prismGraph6_isBasicPerfectClass.isPerfect

/-- The complement of `prismGraph6` is perfect. -/
theorem prismGraph6_compl_isPerfect : prismGraph6ᶜ.IsPerfect :=
  prismGraph6_isBasicPerfectClass.compl.isPerfect

/-- `doubleSplitPath4` is structurally decomposable. -/
theorem doubleSplitPath4_isCRSTDecomposable : IsCRSTDecomposable doubleSplitPath4 :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr doubleSplitPath4_isDoubleSplit))))

/-- `doubleSplitPath4` is perfect. -/
theorem doubleSplitPath4_isPerfect : doubleSplitPath4.IsPerfect :=
  doubleSplitPath4_isDoubleSplit.isPerfect

/-- `properWheelGraph6` admits a structural decomposition cutset (a balanced skew partition). -/
theorem properWheelGraph6_hasCRSTCutset : HasCRSTCutset properWheelGraph6 :=
  Or.inr (Or.inr (Or.inl properWheelGraph6_has_balancedSkewPartition))

/-- `properWheelGraph6` is structurally decomposable. -/
theorem properWheelGraph6_isCRSTDecomposable : IsCRSTDecomposable properWheelGraph6 :=
  Or.inr properWheelGraph6_hasCRSTCutset

/-- The complement of `properWheelGraph6` is structurally decomposable. -/
theorem properWheelGraph6_compl_isCRSTDecomposable : IsCRSTDecomposable properWheelGraph6ᶜ :=
  properWheelGraph6_isCRSTDecomposable.compl

private lemma properWheelGraph6_adj_iff (u v : Fin 7) :
    properWheelGraph6.Adj u v ↔
      (u.val = 6 ∧ (v.val = 0 ∨ v.val = 1 ∨ v.val = 3 ∨ v.val = 4)) ∨
      (v.val = 6 ∧ (u.val = 0 ∨ u.val = 1 ∨ u.val = 3 ∨ u.val = 4)) ∨
      (u.val < 6 ∧ v.val < 6 ∧
        ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) :=
  Iff.rfl

/-- `properWheelGraph6` is perfect. -/
theorem properWheelGraph6_isPerfect : properWheelGraph6.IsPerfect := by
  rw [isPerfect_iff_forall_induce_not_isMinimumImperfect]
  intro S hmin
  have hcol3_aux : ∀ u v : Fin 7, properWheelGraph6.Adj u v →
      (if u = 6 then (2 : Fin 3) else if u = 0 ∨ u = 2 ∨ u = 4 then 0 else 1) ≠
      (if v = 6 then (2 : Fin 3) else if v = 0 ∨ v = 2 ∨ v = 4 then 0 else 1) := by
    simp only [properWheelGraph6_adj_iff]; decide
  have hcol3 : (properWheelGraph6.induce S).Colorable 3 :=
    ⟨SimpleGraph.Coloring.mk
      (fun v => if v.1 = 6 then (2 : Fin 3) else if v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4 then 0 else 1)
      (fun huv => hcol3_aux _ _ huv)⟩
  have h3clique : ∀ a b c : Fin 7, a ∈ S → b ∈ S → c ∈ S →
      a ≠ b → a ≠ c → b ≠ c →
      properWheelGraph6.Adj a b → properWheelGraph6.Adj a c → properWheelGraph6.Adj b c →
      False := by
    intro a b c ha hb hc hab hac hbc h1 h2 h3
    have hle : 3 ≤ (properWheelGraph6.induce S).cliqueNum := by
      let K : Finset S := {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}
      have hcard : K.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, hbc]
        · simp [Subtype.ext_iff, hab, hac]
      have hK : (properWheelGraph6.induce S).IsClique (K : Set S) := by
        intro x hx y hy hxy
        simp only [K, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact h1
        · exact h2
        · exact h1.symm
        · exact (hxy rfl).elim
        · exact h3
        · exact h2.symm
        · exact h3.symm
        · exact (hxy rfl).elim
      exact hcard ▸ hK.card_le_cliqueNum
    exact hmin.not_colorable_cliqueNum (hcol3.mono hle)
  have hcol2 : ∀ (f : Fin 7 → Fin 2),
      (∀ u v : Fin 7, u ∈ S → v ∈ S → properWheelGraph6.Adj u v → f u ≠ f v) → False :=
    fun f hf => hmin.1 (isPerfect_of_colorable_two
      ⟨SimpleGraph.Coloring.mk (fun v => f v.1) (fun {u v} huv => hf u.1 v.1 u.2 v.2 huv)⟩)
  by_cases h6 : (6 : Fin 7) ∈ S
  · by_cases h0 : (0 : Fin 7) ∈ S
    · by_cases h1 : (1 : Fin 7) ∈ S
      · exact h3clique 0 1 6 h0 h1 h6 (by decide) (by decide) (by decide)
          (by simp only [properWheelGraph6_adj_iff]; decide)
          (by simp only [properWheelGraph6_adj_iff]; decide)
          (by simp only [properWheelGraph6_adj_iff]; decide)
      · by_cases h3 : (3 : Fin 7) ∈ S
        · by_cases h4 : (4 : Fin 7) ∈ S
          · exact h3clique 3 4 6 h3 h4 h6 (by decide) (by decide) (by decide)
              (by simp only [properWheelGraph6_adj_iff]; decide)
              (by simp only [properWheelGraph6_adj_iff]; decide)
              (by simp only [properWheelGraph6_adj_iff]; decide)
          · have haux : ∀ u v : Fin 7, u ≠ 1 → u ≠ 4 → v ≠ 1 → v ≠ 4 →
                properWheelGraph6.Adj u v →
                (if u = 0 ∨ u = 3 then (0 : Fin 2) else 1) ≠
                (if v = 0 ∨ v = 3 then (0 : Fin 2) else 1) := by
              simp only [properWheelGraph6_adj_iff]; decide
            exact hcol2 _ fun u v hu hv huv =>
              haux u v (fun h => h1 (h ▸ hu)) (fun h => h4 (h ▸ hu))
                (fun h => h1 (h ▸ hv)) (fun h => h4 (h ▸ hv)) huv
        · have haux : ∀ u v : Fin 7, u ≠ 1 → u ≠ 3 → v ≠ 1 → v ≠ 3 →
              properWheelGraph6.Adj u v →
              (if u = 0 ∨ u = 2 ∨ u = 4 then (0 : Fin 2) else 1) ≠
              (if v = 0 ∨ v = 2 ∨ v = 4 then (0 : Fin 2) else 1) := by
            simp only [properWheelGraph6_adj_iff]; decide
          exact hcol2 _ fun u v hu hv huv =>
            haux u v (fun h => h1 (h ▸ hu)) (fun h => h3 (h ▸ hu))
              (fun h => h1 (h ▸ hv)) (fun h => h3 (h ▸ hv)) huv
    · by_cases h3 : (3 : Fin 7) ∈ S
      · by_cases h4 : (4 : Fin 7) ∈ S
        · exact h3clique 3 4 6 h3 h4 h6 (by decide) (by decide) (by decide)
            (by simp only [properWheelGraph6_adj_iff]; decide)
            (by simp only [properWheelGraph6_adj_iff]; decide)
            (by simp only [properWheelGraph6_adj_iff]; decide)
        · have haux : ∀ u v : Fin 7, u ≠ 0 → u ≠ 4 → v ≠ 0 → v ≠ 4 →
              properWheelGraph6.Adj u v →
              (if u = 1 ∨ u = 3 ∨ u = 5 then (0 : Fin 2) else 1) ≠
              (if v = 1 ∨ v = 3 ∨ v = 5 then (0 : Fin 2) else 1) := by
            simp only [properWheelGraph6_adj_iff]; decide
          exact hcol2 _ fun u v hu hv huv =>
            haux u v (fun h => h0 (h ▸ hu)) (fun h => h4 (h ▸ hu))
              (fun h => h0 (h ▸ hv)) (fun h => h4 (h ▸ hv)) huv
      · have haux : ∀ u v : Fin 7, u ≠ 0 → u ≠ 3 → v ≠ 0 → v ≠ 3 →
            properWheelGraph6.Adj u v →
            (if u = 1 ∨ u = 4 then (0 : Fin 2) else 1) ≠
            (if v = 1 ∨ v = 4 then (0 : Fin 2) else 1) := by
          simp only [properWheelGraph6_adj_iff]; decide
        exact hcol2 _ fun u v hu hv huv =>
          haux u v (fun h => h0 (h ▸ hu)) (fun h => h3 (h ▸ hu))
            (fun h => h0 (h ▸ hv)) (fun h => h3 (h ▸ hv)) huv
  · have haux : ∀ u v : Fin 7, u ≠ 6 → v ≠ 6 →
        properWheelGraph6.Adj u v →
        (if u = 0 ∨ u = 2 ∨ u = 4 then (0 : Fin 2) else 1) ≠
        (if v = 0 ∨ v = 2 ∨ v = 4 then (0 : Fin 2) else 1) := by
      simp only [properWheelGraph6_adj_iff]; decide
    exact hcol2 _ fun u v hu hv huv =>
      haux u v (fun h => h6 (h ▸ hu)) (fun h => h6 (h ▸ hv)) huv

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.CRSTDecomposition
