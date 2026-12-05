module

public import PaperLib.Combinatorics.PhylogeneticTree.PlantedTree
public import Mathlib.Data.Sym.Basic

/-!
# Rooted Triples, Fan Triples, and Phylogenetic Tree Restrictions

This module develops combinatorial rooted triples (`ab|c`) and fan triples (`a|b|c`) on an
arbitrary taxon type `ι`, their display predicates and consistency for rooted and planted
phylogenetic trees, the three-leaf classification and equidistant ultrametric bridge, and the
canonical tree restriction `T|_{L'}` obtained by suppressing non-root degree-2 vertices on the
minimal connecting subtree.

## Main declarations

- **Triples and consistency**: `PhylogeneticTree.RootedTriple`, `PhylogeneticTree.FanTriple`,
  `PhylogeneticTree.PhylogeneticTreeGraph.DisplaysTriple`,
  `PhylogeneticTree.PhylogeneticTreeGraph.DisplaysFan`,
  `PhylogeneticTree.PhylogeneticTreeGraph.AgreesWith`,
  `PhylogeneticTree.ConsistentTripleSet`, `PhylogeneticTree.ConsistentTriplePair`,
  `PhylogeneticTree.PlantedPhyloTree.DisplaysTriple`,
  `PhylogeneticTree.PlantedPhyloTree.DisplaysFan`.
- **Three-leaf classification and ultrametric bridge**:
  `PhylogeneticTree.PhylogeneticTreeGraph.displaysTriple_or_displaysFan`,
  `PhylogeneticTree.EquidistantTree.displaysTriple_iff_hasRootedTriple`.
- **Tree restriction and display**:
  `PhylogeneticTree.RestrictVert`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrict`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrictSet`,
  `PhylogeneticTree.PhylogeneticTreeGraph.relabelTaxa`,
  `PhylogeneticTree.PhylogeneticTreeGraph.DisplaysTree`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrict_isAncestor_iff`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrict_lca`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrict_displaysTriple_iff`,
  `PhylogeneticTree.PhylogeneticTreeGraph.restrict_displaysFan_iff`,
  `PhylogeneticTree.PhylogeneticTreeGraph.fin4Emb`,
  `PhylogeneticTree.PlantedPhyloTree.DisplaysTree`.
-/

public section

namespace PhylogeneticTree

universe u v w

/-! ### 1. Rooted Triples and Fan Triples -/

section Triples

/-- A combinatorial rooted triple `ab|c` over a taxon type `ι`: an unordered distinct cherry
`cherry : Sym2 ι` paired with a third distinct outgroup `outgroup : ι`. -/
structure RootedTriple (ι : Type u) where
  /-- The unordered cherry pair `{a, b}`. -/
  cherry : Sym2 ι
  /-- The outgroup taxon `c`. -/
  outgroup : ι
  /-- The cherry taxa are distinct. -/
  not_isDiag : ¬ cherry.IsDiag
  /-- The outgroup does not belong to the cherry. -/
  outgroup_notMem : outgroup ∉ cherry

namespace RootedTriple

variable {ι : Type u} {κ : Type w}

@[ext]
theorem ext {t₁ t₂ : RootedTriple ι} (hc : t₁.cherry = t₂.cherry)
    (ho : t₁.outgroup = t₂.outgroup) : t₁ = t₂ := by
  cases t₁; cases t₂; simp only at hc ho; subst hc; subst ho; rfl

instance [DecidableEq ι] : DecidableEq (RootedTriple ι) := fun t₁ t₂ ↦
  decidable_of_iff (t₁.cherry = t₂.cherry ∧ t₁.outgroup = t₂.outgroup)
    ⟨fun ⟨hc, ho⟩ ↦ ext hc ho, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Constructs a rooted triple `ab|c` from three pairwise distinct taxa `a, b, c`. -/
def mk' (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : RootedTriple ι where
  cherry := s(a, b)
  outgroup := c
  not_isDiag := by simpa [Sym2.mk_isDiag_iff] using hab
  outgroup_notMem := by simp [Ne.symm hac, Ne.symm hbc]

@[simp]
theorem mk'_cherry (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mk' a b c hab hac hbc).cherry = s(a, b) := by simp [mk']

@[simp]
theorem mk'_outgroup (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mk' a b c hab hac hbc).outgroup = c := by simp [mk']

theorem mk'_symm (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk' a b c hab hac hbc = mk' b a c hab.symm hbc hac := by
  ext <;> simp [Sym2.eq_swap]

private lemma exists_eq_mk' (t : RootedTriple ι) :
    ∃ (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      t = mk' a b c hab hac hbc := by
  rcases t with ⟨ch, c, hnd, hc⟩
  induction ch using Sym2.ind with | _ a b
  have hab : a ≠ b := fun h ↦ hnd (by simpa [Sym2.mk_isDiag_iff] using h)
  have hac : a ≠ c := fun h ↦ hc (by simp [h])
  have hbc : b ≠ c := fun h ↦ hc (by simp [h])
  exact ⟨a, b, c, hab, hac, hbc, rfl⟩

/-- Maps a rooted triple along an injective embedding `f : ι ↪ κ`. -/
def map (f : ι ↪ κ) (t : RootedTriple ι) : RootedTriple κ where
  cherry := t.cherry.map f
  outgroup := f t.outgroup
  not_isDiag := by
    rcases t with ⟨ch, c, hnd, hc⟩
    induction ch using Sym2.ind with | _ a b
    simpa [Sym2.mk_isDiag_iff, f.injective.eq_iff] using hnd
  outgroup_notMem := by
    simp only [Sym2.mem_map]
    rintro ⟨x, hx, hfx⟩
    exact t.outgroup_notMem ((f.injective hfx) ▸ hx)

@[simp]
theorem map_cherry (f : ι ↪ κ) (t : RootedTriple ι) :
    (t.map f).cherry = t.cherry.map f := by simp [map]

@[simp]
theorem map_outgroup (f : ι ↪ κ) (t : RootedTriple ι) :
    (t.map f).outgroup = f t.outgroup := by simp [map]

@[simp]
theorem map_mk' (f : ι ↪ κ) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mk' a b c hab hac hbc).map f =
      mk' (f a) (f b) (f c) (f.injective.ne hab) (f.injective.ne hac)
        (f.injective.ne hbc) := by
  ext <;> simp

end RootedTriple

/-- A combinatorial fan triple `a|b|c` over a taxon type `ι`: an unordered 3-element subset of
distinct taxa. -/
structure FanTriple (ι : Type u) where
  /-- The unordered 3-element multiset of taxa. -/
  leaves : Sym ι 3
  /-- The three taxa are pairwise distinct. -/
  nodup : (leaves : Multiset ι).Nodup

namespace FanTriple

variable {ι : Type u} {κ : Type w}

@[ext]
theorem ext {f₁ f₂ : FanTriple ι} (h : f₁.leaves = f₂.leaves) : f₁ = f₂ := by
  cases f₁; cases f₂; simp only at h; subst h; rfl

instance [DecidableEq ι] : DecidableEq (FanTriple ι) := fun f₁ f₂ ↦
  decidable_of_iff (f₁.leaves = f₂.leaves)
    ⟨fun h ↦ ext h, fun h ↦ by subst h; rfl⟩

/-- Constructs a fan triple `a|b|c` from three pairwise distinct taxa `a, b, c`. -/
def mk' (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : FanTriple ι where
  leaves := a ::ₛ b ::ₛ c ::ₛ Sym.nil
  nodup := by
    change Multiset.Nodup (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ι))
    simp [hab, hac, hbc]

@[simp]
theorem mem_mk'_leaves {a b c x : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x ∈ (mk' a b c hab hac hbc).leaves ↔ x = a ∨ x = b ∨ x = c := by
  simp [mk']

theorem mk'_swap_left (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk' a b c hab hac hbc = mk' b a c hab.symm hbc hac := by
  apply FanTriple.ext; simp only [mk']; exact Sym.cons_swap a b _

theorem mk'_swap_right (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    mk' a b c hab hac hbc = mk' a c b hac hab hbc.symm := by
  apply FanTriple.ext; simp only [mk']; exact congrArg (Sym.cons a) (Sym.cons_swap b c Sym.nil)

/-- Maps a fan triple along an injective embedding `f : ι ↪ κ`. -/
def map (f : ι ↪ κ) (x : FanTriple ι) : FanTriple κ where
  leaves := Sym.mk (x.leaves.1.map f) ((Multiset.card_map f x.leaves.1).trans x.leaves.2)
  nodup := x.nodup.map f.injective

@[simp]
theorem mem_map_leaves {f : ι ↪ κ} {x : FanTriple ι} {y : κ} :
    y ∈ (x.map f).leaves ↔ ∃ a ∈ x.leaves, f a = y := by
  change y ∈ x.leaves.1.map f ↔ ∃ a ∈ x.leaves.1, f a = y
  exact Multiset.mem_map

@[simp]
theorem map_mk' (f : ι ↪ κ) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (mk' a b c hab hac hbc).map f =
      mk' (f a) (f b) (f c) (f.injective.ne hab) (f.injective.ne hac)
        (f.injective.ne hbc) := by
  apply FanTriple.ext; apply Sym.ext
  change (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ι)).map f = f a ::ₘ f b ::ₘ f c ::ₘ (0 : Multiset κ)
  simp

end FanTriple

end Triples

/-! ### 2. Displaying Triples, Consistency, and Three-Leaf Classification -/

section DisplayAndConsistency

variable {ι : Type u} {V : Type v} {V₂ : Type w}

/-- Least common ancestor of the cherry pair `{a, b}` of a rooted triple `t` in `T`. -/
noncomputable def RootedTriple.lcaCherry (t : RootedTriple ι)
    (T : PhylogeneticTreeGraph ι V) : V :=
  t.cherry.lift ⟨T.lca, T.lca_comm⟩

@[simp]
theorem RootedTriple.lcaCherry_mk' (T : PhylogeneticTreeGraph ι V)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (RootedTriple.mk' a b c hab hac hbc).lcaCherry T = T.lca a b := by
  simp [RootedTriple.lcaCherry]

namespace PhylogeneticTreeGraph

/-- A rooted phylogenetic tree `T` displays the rooted triple `t = ab|c` if
`lca_T(a, b) ≺_T lca_T(a, c) = lca_T(b, c)`. -/
def DisplaysTriple (T : PhylogeneticTreeGraph ι V) (t : RootedTriple ι) : Prop :=
  ∀ x ∈ t.cherry,
    T.isTree.IsAncestor T.root (T.lca x t.outgroup) (t.lcaCherry T) ∧
      T.lca x t.outgroup ≠ t.lcaCherry T

theorem displaysTriple_def (T : PhylogeneticTreeGraph ι V) (t : RootedTriple ι) :
    T.DisplaysTriple t =
      (∀ x ∈ t.cherry,
        T.isTree.IsAncestor T.root (T.lca x t.outgroup) (t.lcaCherry T) ∧
          T.lca x t.outgroup ≠ t.lcaCherry T) := by
  simp [DisplaysTriple]

@[simp]
theorem displaysTriple_mk' (T : PhylogeneticTreeGraph ι V)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) ↔
      T.isTree.IsAncestor T.root (T.lca a c) (T.lca a b) ∧
        T.lca a c ≠ T.lca a b ∧ T.lca a c = T.lca b c := by
  rw [displaysTriple_def]
  simp only [RootedTriple.mk'_cherry, RootedTriple.mk'_outgroup, RootedTriple.lcaCherry_mk',
    Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨⟨hac_ab, hne⟩, ⟨hbc_ab, _⟩⟩ ↦ ⟨hac_ab, hne, ?_⟩,
    fun ⟨hac_ab, hne, heq⟩ ↦ ⟨⟨hac_ab, hne⟩, ⟨heq ▸ hac_ab, heq ▸ hne⟩⟩⟩
  refine T.isTree.isAncestor_antisymm (o := T.root) ?_ ?_
  · rw [T.isAncestor_lca_iff_isAncestor]
    exact ⟨T.isTree.isAncestor_trans hac_ab (T.lca_isAncestor_right a b),
      T.lca_isAncestor_right a c⟩
  · rw [T.isAncestor_lca_iff_isAncestor]
    exact ⟨T.isTree.isAncestor_trans hbc_ab (T.lca_isAncestor_left a b),
      T.lca_isAncestor_right b c⟩

/-- A rooted phylogenetic tree `T` displays the fan triple `f = a|b|c` if
`lca_T(a, b) = lca_T(a, c) = lca_T(b, c)`. -/
def DisplaysFan (T : PhylogeneticTreeGraph ι V) (f : FanTriple ι) : Prop :=
  ∃ u : V, ∀ x ∈ f.leaves, ∀ y ∈ f.leaves, x ≠ y → T.lca x y = u

theorem displaysFan_def (T : PhylogeneticTreeGraph ι V) (f : FanTriple ι) :
    T.DisplaysFan f = (∃ u : V, ∀ x ∈ f.leaves, ∀ y ∈ f.leaves, x ≠ y → T.lca x y = u) := by
  simp [DisplaysFan]

@[simp]
theorem displaysFan_mk' (T : PhylogeneticTreeGraph ι V)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.DisplaysFan (FanTriple.mk' a b c hab hac hbc) ↔
      T.lca a b = T.lca a c ∧ T.lca a c = T.lca b c := by
  rw [displaysFan_def]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨T.lca a b, fun x hx y hy hxy ↦ ?_⟩⟩
  · have h₁ := hu a (by simp) b (by simp) hab
    have h₂ := hu a (by simp) c (by simp) hac
    have h₃ := hu b (by simp) c (by simp) hbc
    exact ⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩
  · simp only [FanTriple.mem_mk'_leaves] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim
      | rfl
      | exact T.lca_comm _ _
      | exact h1.symm
      | exact (T.lca_comm _ _).trans h1.symm
      | exact (h1.trans h2).symm
      | exact (T.lca_comm _ _).trans (h1.trans h2).symm

/-- `T` agrees with `(R, F)` if `T` displays every triple in `R` and none in `F`. -/
def AgreesWith (T : PhylogeneticTreeGraph ι V) (R F : Set (RootedTriple ι)) : Prop :=
  (∀ t ∈ R, T.DisplaysTriple t) ∧ (∀ t ∈ F, ¬ T.DisplaysTriple t)

theorem agreesWith_def (T : PhylogeneticTreeGraph ι V) (R F : Set (RootedTriple ι)) :
    T.AgreesWith R F = ((∀ t ∈ R, T.DisplaysTriple t) ∧ (∀ t ∈ F, ¬ T.DisplaysTriple t)) := by
  simp [AgreesWith]

@[simp]
theorem agreesWith_iff (T : PhylogeneticTreeGraph ι V) {R F : Set (RootedTriple ι)} :
    T.AgreesWith R F ↔ (∀ t ∈ R, T.DisplaysTriple t) ∧ (∀ t ∈ F, ¬ T.DisplaysTriple t) :=
  Iff.rfl

private lemma iso_isAncestor_iff' {T₁ : PhylogeneticTreeGraph ι V}
    {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) {u v : V} :
    T₂.isTree.IsAncestor T₂.root (e.graphIso u) (e.graphIso v) ↔
      T₁.isTree.IsAncestor T₁.root u v := by
  rw [T₂.isTree.isAncestor_iff_dist_add_dist_eq, T₁.isTree.isAncestor_iff_dist_add_dist_eq,
    ← e.map_root, e.graphIso.dist_eq, e.graphIso.dist_eq, e.graphIso.dist_eq]

theorem Iso.displaysTriple_iff {T₁ : PhylogeneticTreeGraph ι V} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) (t : RootedTriple ι) : T₁.DisplaysTriple t ↔ T₂.DisplaysTriple t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := RootedTriple.exists_eq_mk' t
  rw [displaysTriple_mk', displaysTriple_mk', ← e.lca_graphIso a b, ← e.lca_graphIso a c,
    ← e.lca_graphIso b c, iso_isAncestor_iff' e, e.graphIso.injective.ne_iff,
    e.graphIso.injective.eq_iff]

theorem Iso.displaysFan_iff {T₁ : PhylogeneticTreeGraph ι V} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) (f : FanTriple ι) : T₁.DisplaysFan f ↔ T₂.DisplaysFan f := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨e.graphIso u, fun x hx y hy hxy ↦ ?_⟩
    rw [← e.lca_graphIso x y, hu x hx y hy hxy]
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := e.graphIso.surjective w
    refine ⟨u, fun x hx y hy hxy ↦ e.graphIso.injective ?_⟩
    rw [e.lca_graphIso x y, hw x hx y hy hxy]

theorem Iso.agreesWith_iff {T₁ : PhylogeneticTreeGraph ι V} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) (R F : Set (RootedTriple ι)) : T₁.AgreesWith R F ↔ T₂.AgreesWith R F := by
  rw [PhylogeneticTreeGraph.agreesWith_iff, PhylogeneticTreeGraph.agreesWith_iff]
  constructor <;> rintro ⟨hR, hF⟩
  · exact ⟨fun t ht ↦ (e.displaysTriple_iff t).mp (hR t ht),
      fun t ht ↦ (e.displaysTriple_iff t).not.mp (hF t ht)⟩
  · exact ⟨fun t ht ↦ (e.displaysTriple_iff t).mpr (hR t ht),
      fun t ht ↦ (e.displaysTriple_iff t).not.mpr (hF t ht)⟩

/-- Transports a `PhylogeneticTreeGraph` along an equivalence `e : V ≃ V₂` on vertices. -/
def mapVerts (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) : PhylogeneticTreeGraph ι V₂ where
  graph := T.graph.map e.toEmbedding
  isTree := by
    have : Nonempty V₂ := ⟨e T.root⟩
    let toH : T.graph →g T.graph.map e.toEmbedding :=
      ⟨e.toEmbedding, fun {a b} hab ↦ by rw [SimpleGraph.map_adj]; exact ⟨a, b, hab, rfl, rfl⟩⟩
    let invH : T.graph.map e.toEmbedding →g T.graph :=
      ⟨e.symm, fun {u v} h ↦ by
        rw [SimpleGraph.map_adj] at h
        obtain ⟨a, b, hab, ha, hb⟩ := h
        simpa [← ha, ← hb] using hab⟩
    refine ⟨⟨fun x y ↦ ?_⟩, fun {v} c hc ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      obtain ⟨p⟩ := T.isTree.connected.preconnected a b
      exact ⟨p.map toH⟩
    · exact T.isTree.isAcyclic (c.map invH) (hc.map e.symm.injective)
  finite_verts := let := T.finite_verts; Finite.of_equiv V e
  root := e T.root
  leaf := T.leaf.trans e.toEmbedding
  leaf_ncard_le_one i := by
    have := T.finite_verts
    have himg : (T.graph.map e.toEmbedding).neighborSet (e (T.leaf i)) =
        e '' T.graph.neighborSet (T.leaf i) := by
      ext y; constructor
      · intro hy
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hy
        obtain ⟨a, b, hab, ha, hb⟩ := hy
        obtain rfl := e.injective ha
        exact ⟨b, hab, hb⟩
      · rintro ⟨x, hx, rfl⟩
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj]
        exact ⟨T.leaf i, x, hx, rfl, rfl⟩
    change ((T.graph.map e.toEmbedding).neighborSet (e (T.leaf i))).ncard ≤ 1
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact T.leaf_ncard_le_one i
  no_nonroot_ncard_two y hy := by
    have := T.finite_verts
    obtain ⟨v, rfl⟩ := e.surjective y
    have hv : v ≠ T.root := fun h ↦ hy (congrArg e h)
    have himg : (T.graph.map e.toEmbedding).neighborSet (e v) = e '' T.graph.neighborSet v := by
      ext z; constructor
      · intro hz
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hz
        obtain ⟨a, b, hab, ha, hb⟩ := hz
        obtain rfl := e.injective ha
        exact ⟨b, hab, hb⟩
      · rintro ⟨x, hx, rfl⟩
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj]
        exact ⟨v, x, hx, rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact T.no_nonroot_ncard_two v hv
  leaves_cover_ncard_le_one y hy hle := by
    have := T.finite_verts
    obtain ⟨v, rfl⟩ := e.surjective y
    have hv : v ≠ T.root := fun h ↦ hy (congrArg e h)
    have himg : (T.graph.map e.toEmbedding).neighborSet (e v) = e '' T.graph.neighborSet v := by
      ext z; constructor
      · intro hz
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hz
        obtain ⟨a, b, hab, ha, hb⟩ := hz
        obtain rfl := e.injective ha
        exact ⟨b, hab, hb⟩
      · rintro ⟨x, hx, rfl⟩
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj]
        exact ⟨v, x, hx, rfl, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ e.injective] at hle
    obtain ⟨i, hi⟩ := T.leaves_cover_ncard_le_one v hv hle
    exact ⟨i, congrArg e hi⟩
  root_ncard_ne_one := by
    have := T.finite_verts
    have himg : (T.graph.map e.toEmbedding).neighborSet (e T.root) =
        e '' T.graph.neighborSet T.root := by
      ext z; constructor
      · intro hz
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj] at hz
        obtain ⟨a, b, hab, ha, hb⟩ := hz
        obtain rfl := e.injective ha
        exact ⟨b, hab, hb⟩
      · rintro ⟨x, hx, rfl⟩
        rw [SimpleGraph.mem_neighborSet, SimpleGraph.map_adj]
        exact ⟨T.root, x, hx, rfl, rfl⟩
    change ((T.graph.map e.toEmbedding).neighborSet (e T.root)).ncard ≠ 1
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact T.root_ncard_ne_one

@[simp]
theorem mapVerts_root (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) :
    (T.mapVerts e).root = e T.root := by simp [mapVerts]

@[simp]
theorem mapVerts_leaf (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) (i : ι) :
    (T.mapVerts e).leaf i = e (T.leaf i) := by simp [mapVerts]

@[simp]
theorem mapVerts_adj (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) (u v : V₂) :
    (T.mapVerts e).graph.Adj u v ↔ T.graph.Adj (e.symm u) (e.symm v) := by
  simp only [mapVerts, SimpleGraph.map_adj]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩; simpa using hab
  · intro h; exact ⟨e.symm u, e.symm v, h, by simp, by simp⟩

/-- Canonical isomorphism between `T` and `T.mapVerts e`. -/
def isoMapVerts (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) : T.Iso (T.mapVerts e) where
  graphIso :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp only [mapVerts_adj, Equiv.symm_apply_apply] }
  map_root := (mapVerts_root T e).symm
  map_leaf _ := (mapVerts_leaf T e _).symm

@[simp]
theorem isoMapVerts_apply (T : PhylogeneticTreeGraph ι V) (e : V ≃ V₂) (v : V) :
    (T.isoMapVerts e).graphIso v = e v := by simp [isoMapVerts]

private lemma lca_lt_implies_displaysTriple (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hanc : T.isTree.IsAncestor T.root (T.lca a c) (T.lca a b))
    (hne : T.lca a c ≠ T.lca a b) :
    T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) := by
  rw [displaysTriple_mk']
  refine ⟨hanc, hne, T.isTree.isAncestor_antisymm (o := T.root) ?_ ?_⟩
  · rw [T.isAncestor_lca_iff_isAncestor]
    exact ⟨T.isTree.isAncestor_trans hanc (T.lca_isAncestor_right a b),
      T.lca_isAncestor_right a c⟩
  · rcases isAncestor_linear_of_isAncestor T.isTree (T.lca_isAncestor_right a c)
        (T.lca_isAncestor_right b c) with h | h
    · rcases isAncestor_linear_of_isAncestor T.isTree (T.lca_isAncestor_right a b)
          (T.lca_isAncestor_left b c) with hab_bc | hbc_ab
      · exfalso
        have hba : T.isTree.IsAncestor T.root (T.lca a b) (T.lca a c) :=
          (T.isAncestor_lca_iff_isAncestor).mpr ⟨T.lca_isAncestor_left a b,
            T.isTree.isAncestor_trans hab_bc (T.lca_isAncestor_right b c)⟩
        exact hne (T.isTree.isAncestor_antisymm hanc hba)
      · exact (T.isAncestor_lca_iff_isAncestor).mpr
          ⟨T.isTree.isAncestor_trans hbc_ab (T.lca_isAncestor_left a b),
            T.lca_isAncestor_right b c⟩
    · exact h

/-- Three-leaf dichotomy/trichotomy: for any three pairwise distinct taxa `a, b, c`, a rooted
phylogenetic tree `T` displays either one of the three rooted triples `ab|c`, `ac|b`, `bc|a`
or the fan triple `a|b|c`. -/
theorem displaysTriple_or_displaysFan (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) ∨
      T.DisplaysTriple (RootedTriple.mk' a c b hac hab hbc.symm) ∨
      T.DisplaysTriple (RootedTriple.mk' b c a hbc hab.symm hac.symm) ∨
      T.DisplaysFan (FanTriple.mk' a b c hab hac hbc) := by
  have case_eq (heq : T.lca a b = T.lca a c) :
      T.DisplaysTriple (RootedTriple.mk' b c a hbc hab.symm hac.symm) ∨
        T.DisplaysFan (FanTriple.mk' a b c hab hac hbc) := by
    rcases isAncestor_linear_of_isAncestor T.isTree (T.lca_isAncestor_right a b)
        (T.lca_isAncestor_left b c) with hab_bc | hbc_ab
    · by_cases hbc_eq : T.lca a b = T.lca b c
      · exact Or.inr ((T.displaysFan_mk' a b c hab hac hbc).mpr ⟨heq, heq.symm.trans hbc_eq⟩)
      · rw [T.lca_comm a b] at hab_bc hbc_eq
        exact Or.inl (lca_lt_implies_displaysTriple T hbc hab.symm hac.symm hab_bc hbc_eq)
    · have hbc_ac : T.isTree.IsAncestor T.root (T.lca b c) (T.lca a c) :=
        (T.isAncestor_lca_iff_isAncestor).mpr
          ⟨T.isTree.isAncestor_trans hbc_ab (T.lca_isAncestor_left a b),
            T.lca_isAncestor_right b c⟩
      have hac_bc : T.isTree.IsAncestor T.root (T.lca a c) (T.lca b c) :=
        (T.isAncestor_lca_iff_isAncestor).mpr
          ⟨heq ▸ T.lca_isAncestor_right a b, T.lca_isAncestor_right a c⟩
      exact Or.inr ((T.displaysFan_mk' a b c hab hac hbc).mpr
        ⟨heq, T.isTree.isAncestor_antisymm hac_bc hbc_ac⟩)
  rcases isAncestor_linear_of_isAncestor T.isTree (T.lca_isAncestor_left a b)
      (T.lca_isAncestor_left a c) with hab_ac | hac_ab
  · by_cases heq : T.lca a b = T.lca a c
    · rcases case_eq heq with h | h <;> simp [h]
    · exact Or.inr (Or.inl (lca_lt_implies_displaysTriple T hac hab hbc.symm hab_ac heq))
  · by_cases heq : T.lca a c = T.lca a b
    · rcases case_eq heq.symm with h | h <;> simp [h]
    · exact Or.inl (lca_lt_implies_displaysTriple T hab hac hbc hac_ab heq)

theorem not_displaysTriple_swap_of_displaysTriple (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc)) :
    ¬ T.DisplaysTriple (RootedTriple.mk' a c b hac hab hbc.symm) := by
  rw [displaysTriple_mk'] at h ⊢
  rintro ⟨h1, _, _⟩
  exact h.2.1 (T.isTree.isAncestor_antisymm h.1 h1)

theorem not_displaysTriple_rot_of_displaysTriple (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc)) :
    ¬ T.DisplaysTriple (RootedTriple.mk' b c a hbc hab.symm hac.symm) := by
  rw [displaysTriple_mk'] at h ⊢
  rintro ⟨h1, _, _⟩
  rw [T.lca_comm b a, ← h.2.2] at h1
  exact h.2.1 (T.isTree.isAncestor_antisymm h.1 h1)

theorem not_displaysFan_of_displaysTriple (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc)) :
    ¬ T.DisplaysFan (FanTriple.mk' a b c hab hac hbc) := by
  rw [displaysTriple_mk'] at h
  rw [displaysFan_mk']
  rintro ⟨h1, _⟩
  exact h.2.1 h1.symm

theorem not_displaysTriple_of_displaysFan (T : PhylogeneticTreeGraph ι V)
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : T.DisplaysFan (FanTriple.mk' a b c hab hac hbc)) :
    ¬ T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) :=
  fun h' ↦ T.not_displaysFan_of_displaysTriple hab hac hbc h' h

end PhylogeneticTreeGraph

/-- A set `R` of rooted triples on `ι : Type u` is *consistent* if some rooted phylogenetic
`ι`-tree displays every triple in `R`. -/
def ConsistentTripleSet (R : Set (RootedTriple ι)) : Prop :=
  ∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), ∀ t ∈ R, T.DisplaysTriple t

theorem consistentTripleSet_def (R : Set (RootedTriple ι)) :
    ConsistentTripleSet R =
      (∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), ∀ t ∈ R, T.DisplaysTriple t) := by
  simp [ConsistentTripleSet]

@[simp]
theorem consistentTripleSet_iff {R : Set (RootedTriple ι)} :
    ConsistentTripleSet R ↔
      ∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), ∀ t ∈ R, T.DisplaysTriple t :=
  Iff.rfl

/-- A pair `(R, F)` of rooted triple sets on `ι : Type u` is *consistent* if some rooted
phylogenetic `ι`-tree agrees with `(R, F)`. -/
def ConsistentTriplePair (R F : Set (RootedTriple ι)) : Prop :=
  ∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), T.AgreesWith R F

theorem consistentTriplePair_def (R F : Set (RootedTriple ι)) :
    ConsistentTriplePair R F =
      (∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), T.AgreesWith R F) := by
  simp [ConsistentTriplePair]

@[simp]
theorem consistentTriplePair_iff {R F : Set (RootedTriple ι)} :
    ConsistentTriplePair R F ↔
      ∃ (V : Type u) (T : PhylogeneticTreeGraph ι V), T.AgreesWith R F :=
  Iff.rfl

theorem consistentTriplePair_empty_iff {R : Set (RootedTriple ι)} :
    ConsistentTriplePair R ∅ ↔ ConsistentTripleSet R := by
  simp [ConsistentTriplePair, ConsistentTripleSet]

namespace PlantedPhyloTree

/-- A planted phylogenetic tree `T` displays a rooted triple `t` if its unplanted reduction
`T.toPhylogeneticTreeGraph` displays `t`. -/
def DisplaysTriple (T : PlantedPhyloTree ι V) (t : RootedTriple ι) : Prop :=
  T.toPhylogeneticTreeGraph.DisplaysTriple t

theorem displaysTriple_def (T : PlantedPhyloTree ι V) (t : RootedTriple ι) :
    T.DisplaysTriple t = T.toPhylogeneticTreeGraph.DisplaysTriple t := by
  simp [DisplaysTriple]

@[simp]
theorem displaysTriple_mk' (T : PlantedPhyloTree ι V)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) ↔
      T.isTree.IsAncestor T.plantedRoot (T.lca a c) (T.lca a b) ∧
        T.lca a c ≠ T.lca a b ∧ T.lca a c = T.lca b c := by
  rw [displaysTriple_def, PhylogeneticTreeGraph.displaysTriple_mk',
    ← T.toPhylogeneticTreeGraph_lca a c, ← T.toPhylogeneticTreeGraph_lca a b,
    ← T.toPhylogeneticTreeGraph_lca b c, T.toPhylogeneticTreeGraph_isAncestor_iff]
  simp only [ne_eq, Subtype.ext_iff]

/-- A planted phylogenetic tree `T` displays a fan triple `f` if its unplanted reduction
`T.toPhylogeneticTreeGraph` displays `f`. -/
def DisplaysFan (T : PlantedPhyloTree ι V) (f : FanTriple ι) : Prop :=
  T.toPhylogeneticTreeGraph.DisplaysFan f

theorem displaysFan_def (T : PlantedPhyloTree ι V) (f : FanTriple ι) :
    T.DisplaysFan f = T.toPhylogeneticTreeGraph.DisplaysFan f := by
  simp [DisplaysFan]

@[simp]
theorem displaysFan_mk' (T : PlantedPhyloTree ι V)
    (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.DisplaysFan (FanTriple.mk' a b c hab hac hbc) ↔
      T.lca a b = T.lca a c ∧ T.lca a c = T.lca b c := by
  rw [displaysFan_def, PhylogeneticTreeGraph.displaysFan_mk',
    ← T.toPhylogeneticTreeGraph_lca a b, ← T.toPhylogeneticTreeGraph_lca a c,
    ← T.toPhylogeneticTreeGraph_lca b c, Subtype.ext_iff, Subtype.ext_iff]

/-- A planted phylogenetic tree `T` agrees with `(R, F)` if `T` displays all triples in `R`
and none in `F`. -/
def AgreesWith (T : PlantedPhyloTree ι V) (R F : Set (RootedTriple ι)) : Prop :=
  T.toPhylogeneticTreeGraph.AgreesWith R F

theorem agreesWith_def (T : PlantedPhyloTree ι V) (R F : Set (RootedTriple ι)) :
    T.AgreesWith R F = T.toPhylogeneticTreeGraph.AgreesWith R F := by
  simp [AgreesWith]

@[simp]
theorem agreesWith_iff (T : PlantedPhyloTree ι V) {R F : Set (RootedTriple ι)} :
    T.AgreesWith R F ↔ (∀ t ∈ R, T.DisplaysTriple t) ∧ (∀ t ∈ F, ¬ T.DisplaysTriple t) :=
  Iff.rfl

theorem ofPhylogeneticTreeGraph_displaysTriple_iff [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (t : RootedTriple ι) :
    (ofPhylogeneticTreeGraph T).DisplaysTriple t ↔ T.DisplaysTriple t := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := RootedTriple.exists_eq_mk' t
  rw [PlantedPhyloTree.displaysTriple_mk', PhylogeneticTreeGraph.displaysTriple_mk',
    ofPhylogeneticTreeGraph_lca, ofPhylogeneticTreeGraph_lca, ofPhylogeneticTreeGraph_lca,
    ofPhylogeneticTreeGraph_isAncestor_iff]
  simp

theorem ofPhylogeneticTreeGraph_agreesWith_iff [Nonempty ι] (T : PhylogeneticTreeGraph ι V)
    (R F : Set (RootedTriple ι)) :
    (ofPhylogeneticTreeGraph T).AgreesWith R F ↔ T.AgreesWith R F := by
  rw [PlantedPhyloTree.agreesWith_iff, PhylogeneticTreeGraph.agreesWith_iff]
  simp only [ofPhylogeneticTreeGraph_displaysTriple_iff]

end PlantedPhyloTree

theorem consistentTriplePair_iff_exists_plantedPhyloTree [Nonempty ι]
    (R F : Set (RootedTriple ι)) :
    ConsistentTriplePair R F ↔
      ∃ (V : Type u) (T : PlantedPhyloTree ι V), T.AgreesWith R F := by
  constructor
  · rintro ⟨V, T, h⟩
    exact ⟨Option V, PlantedPhyloTree.ofPhylogeneticTreeGraph T,
      (PlantedPhyloTree.ofPhylogeneticTreeGraph_agreesWith_iff T R F).mpr h⟩
  · rintro ⟨V, T, h⟩
    have := T.finite_verts
    have hV : Finite {v : V // v ≠ T.plantedRoot} := inferInstance
    let e : {v : V // v ≠ T.plantedRoot} ≃ Fin (Nat.card {v : V // v ≠ T.plantedRoot}) :=
      Finite.equivFin _
    let eU : {v : V // v ≠ T.plantedRoot} ≃
        ULift.{u} (Fin (Nat.card {v : V // v ≠ T.plantedRoot})) :=
      e.trans Equiv.ulift.symm
    let T' := T.toPhylogeneticTreeGraph.mapVerts eU
    refine ⟨ULift.{u} (Fin (Nat.card {v : V // v ≠ T.plantedRoot})), T', ?_⟩
    exact ((T.toPhylogeneticTreeGraph.isoMapVerts eU).agreesWith_iff R F).mp h

/-- Equivalence between combinatorial triple display on `T.toGraph` and metric triple display
`HasRootedTriple T.treeDist` on an equidistant tree `T`. -/
theorem EquidistantTree.displaysTriple_iff_hasRootedTriple {V : Type v}
    (T : EquidistantTree ι V) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.toGraph.DisplaysTriple (RootedTriple.mk' a b c hab hac hbc) ↔
      HasRootedTriple T.treeDist a b c := by
  rw [PhylogeneticTreeGraph.displaysTriple_mk', T.hasRootedTriple_treeDist_iff]
  refine ⟨fun ⟨hanc, hne, _⟩ ↦ ⟨hab, hac, hbc, ?_⟩, fun ⟨_, _, _, hlt⟩ ↦ ?_⟩
  · exact T.toGraph.isTree.vertexLength_lt_of_isAncestor_ne hanc hne
  · have hanc : T.toGraph.isTree.IsAncestor T.toGraph.root
        (T.toGraph.lca a c) (T.toGraph.lca a b) := by
      rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
          (T.toGraph.lca_isAncestor_left a b) (T.toGraph.lca_isAncestor_left a c) with h | h
      · have hle := T.toGraph.isTree.vertexLength_le_of_isAncestor h
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
        omega
      · exact h
    have hne : T.toGraph.lca a c ≠ T.toGraph.lca a b := fun heq ↦ by
      rw [heq] at hlt; exact lt_irrefl _ hlt
    exact (PhylogeneticTreeGraph.displaysTriple_mk' T.toGraph a b c hab hac hbc).mp
      (PhylogeneticTreeGraph.lca_lt_implies_displaysTriple T.toGraph hab hac hbc hanc hne)

end DisplayAndConsistency

/-! ### 3. Tree Restriction and Display -/

section TreeRestriction

variable {ι : Type u} {V : Type v} {κ : Type w} {κ' : Type*} {V' : Type*}

/-- Vertex subtype of the restriction `T|_{f(κ)}` after suppressing non-root degree-2 vertices:
precisely the vertices `T.lca (f a) (f b)` for `a, b : κ`. -/
abbrev RestrictVert (T : PhylogeneticTreeGraph ι V) (f : κ ↪ ι) : Type v :=
  { v : V // ∃ a b : κ, v = T.lca (f a) (f b) }

namespace PhylogeneticTreeGraph

private lemma exists_restrictRoot (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι) :
    ∃ r : RestrictVert T f, ∀ v : RestrictVert T f, T.isTree.IsAncestor T.root r.1 v.1 := by
  have := T.finite_verts
  have := T.finite_taxa
  have := Finite.of_injective f f.injective
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  let a₀ : κ := Classical.arbitrary κ
  let s : Finset V := Finset.univ.image fun b : κ ↦ T.lca (f a₀) (f b)
  have hs : s.Nonempty := ⟨T.lca (f a₀) (f a₀), Finset.mem_image_of_mem _ (Finset.mem_univ a₀)⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image s (fun v ↦ T.graph.dist T.root v) hs
  obtain ⟨b₀, -, rfl⟩ := Finset.mem_image.mp hr₀_mem
  refine ⟨⟨T.lca (f a₀) (f b₀), a₀, b₀, rfl⟩, fun v ↦ ?_⟩
  have hleaf : ∀ c : κ, T.isTree.IsAncestor T.root (T.lca (f a₀) (f b₀)) (T.leaf (f c)) := by
    intro c
    rcases isAncestor_linear_of_isAncestor T.isTree
        (T.lca_isAncestor_left (f a₀) (f b₀))
        (T.lca_isAncestor_left (f a₀) (f c)) with h | h
    · exact T.isTree.isAncestor_trans h (T.lca_isAncestor_right (f a₀) (f c))
    · have hmem : T.lca (f a₀) (f c) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ c)
      have hdist_le := hr₀_min _ hmem
      have heq : T.lca (f a₀) (f c) = T.lca (f a₀) (f b₀) := by
        by_contra hne
        have hlt := T.isTree.vertexLength_lt_of_isAncestor_ne h hne
        simp only [SimpleGraph.vertexLength_def] at hlt
        omega
      exact heq ▸ T.lca_isAncestor_right (f a₀) (f c)
  obtain ⟨a, b, hv⟩ := v.2
  rw [hv, T.isAncestor_lca_iff_isAncestor]
  exact ⟨hleaf a, hleaf b⟩

private noncomputable def restrictRoot (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) : RestrictVert T f :=
  Classical.choose (exists_restrictRoot T f)

private lemma restrictRoot_isAncestor (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) (v : RestrictVert T f) :
    T.isTree.IsAncestor T.root (restrictRoot T f).1 v.1 :=
  Classical.choose_spec (exists_restrictRoot T f) v

private lemma exists_restrictPar (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    (v : RestrictVert T f) (hv : v ≠ restrictRoot T f) :
    ∃ p : RestrictVert T f,
      p ≠ v ∧
      T.isTree.IsAncestor T.root p.1 v.1 ∧
      T.graph.dist T.root p.1 < T.graph.dist T.root v.1 ∧
      ∀ u : RestrictVert T f, u ≠ v ∧ T.isTree.IsAncestor T.root u.1 v.1 →
        T.isTree.IsAncestor T.root u.1 p.1 := by
  have := T.finite_verts
  let _ : Fintype (RestrictVert T f) := Fintype.ofFinite _
  classical
  let s : Finset (RestrictVert T f) := Finset.univ.filter fun u : RestrictVert T f ↦
    u ≠ v ∧ T.isTree.IsAncestor T.root u.1 v.1
  have hs : s.Nonempty := ⟨restrictRoot T f, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hv.symm, restrictRoot_isAncestor T f v⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image s (fun u ↦ T.graph.dist T.root u.1) hs
  obtain ⟨-, hne, hanc⟩ := Finset.mem_filter.mp hp_mem
  have hlt : T.graph.dist T.root p.1 < T.graph.dist T.root v.1 := by
    have h := T.isTree.vertexLength_lt_of_isAncestor_ne hanc (fun heq ↦ hne (Subtype.ext heq))
    simpa only [SimpleGraph.vertexLength_def] using h
  refine ⟨p, hne, hanc, hlt, fun u ⟨huv, huanc⟩ ↦ ?_⟩
  rcases isAncestor_linear_of_isAncestor T.isTree huanc hanc with h | h
  · exact h
  · have hmax : T.graph.dist T.root u.1 ≤ T.graph.dist T.root p.1 :=
      hp_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, huanc⟩)
    have heq : p.1 = u.1 := by
      by_contra hne_u
      have hlt' := T.isTree.vertexLength_lt_of_isAncestor_ne h hne_u
      simp only [SimpleGraph.vertexLength_def] at hlt'
      omega
    exact heq ▸ T.isTree.isAncestor_refl _ _

private noncomputable def restrictPar (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) (v : RestrictVert T f) : RestrictVert T f := by
  classical
  exact if hv : v = restrictRoot T f then restrictRoot T f else
    Classical.choose (exists_restrictPar T f v hv)

private lemma restrictPar_spec (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    {v : RestrictVert T f} (hv : v ≠ restrictRoot T f) :
    restrictPar T f v ≠ v ∧
    T.isTree.IsAncestor T.root (restrictPar T f v).1 v.1 ∧
    T.graph.dist T.root (restrictPar T f v).1 < T.graph.dist T.root v.1 ∧
    ∀ u : RestrictVert T f, u ≠ v ∧ T.isTree.IsAncestor T.root u.1 v.1 →
      T.isTree.IsAncestor T.root u.1 (restrictPar T f v).1 := by
  classical
  simpa only [restrictPar, hv, ↓reduceDIte] using
    Classical.choose_spec (exists_restrictPar T f v hv)

private noncomputable def restrictGraph (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) : SimpleGraph (RestrictVert T f) where
  Adj u v := (u ≠ restrictRoot T f ∧ v = restrictPar T f u) ∨
    (v ≠ restrictRoot T f ∧ u = restrictPar T f v)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun ⟨hu, heq⟩ ↦ (restrictPar_spec T f hu).1 heq.symm)
    (fun ⟨hv, heq⟩ ↦ (restrictPar_spec T f hv).1 heq.symm)⟩

private noncomputable def restrictEdgeEquiv (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) :
    {v : RestrictVert T f // v ≠ restrictRoot T f} ≃ (restrictGraph T f).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.1, restrictPar T f v.1), Or.inl ⟨v.2, rfl⟩⟩) ⟨fun v₁ v₂ heq ↦ by
    rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have := (restrictPar_spec T f v₁.2).2.2.1
      have := (restrictPar_spec T f v₂.2).2.2.1
      rw [h1, h2] at *
      omega,
    fun ⟨s, hs⟩ ↦ Sym2.ind (fun u w hs ↦ by
      have hs' : (restrictGraph T f).Adj u w := hs
      rcases hs' with ⟨hu, rfl⟩ | ⟨hw, rfl⟩
      · exact ⟨⟨u, hu⟩, rfl⟩
      · exact ⟨⟨w, hw⟩, Subtype.ext Sym2.eq_swap⟩) s hs⟩

private lemma restrictGraph_isTree (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι) :
    (restrictGraph T f).IsTree := by
  have := T.finite_verts
  let _ : Fintype (RestrictVert T f) := Fintype.ofFinite _
  let _ : Fintype (restrictGraph T f).edgeSet := Fintype.ofFinite _
  classical
  have hreach : ∀ v : RestrictVert T f, (restrictGraph T f).Reachable v (restrictRoot T f) :=
    fun v ↦ by
      obtain ⟨k, hk⟩ : ∃ k, T.graph.dist T.root v.1 = k := ⟨_, rfl⟩
      induction k using Nat.strong_induction_on generalizing v with
      | ind k ih =>
        rcases eq_or_ne v (restrictRoot T f) with rfl | hv
        · rfl
        · have hlt := (restrictPar_spec T f hv).2.2.1
          exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv, rfl⟩)).trans
            (ih (T.graph.dist T.root (restrictPar T f v).1) (hk ▸ hlt) (restrictPar T f v) rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun u v ↦ (hreach u).trans (hreach v).symm
            nonempty := ⟨restrictRoot T f⟩ }, ?_⟩
  rw [← Nat.card_congr (restrictEdgeEquiv T f), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have heq : Fintype.card {v : RestrictVert T f // v ≠ restrictRoot T f} =
      ((Finset.univ : Finset (RestrictVert T f)).erase (restrictRoot T f)).card := by
    rw [← Fintype.card_coe ((Finset.univ : Finset (RestrictVert T f)).erase (restrictRoot T f))]
    exact Fintype.card_congr
      ⟨fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩,
        fun v ↦ ⟨v.1, (Finset.mem_erase.mp v.2).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card (RestrictVert T f) := Fintype.card_pos_iff.mpr ⟨restrictRoot T f⟩
  omega

private lemma restrictGraph_child_and_isAncestor (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) (v : RestrictVert T f) :
    (v ≠ restrictRoot T f →
      (restrictGraph_isTree T f).IsChild (restrictRoot T f) (restrictPar T f v) v) ∧
    (∀ u : RestrictVert T f,
      (restrictGraph_isTree T f).IsAncestor (restrictRoot T f) u v ↔
        T.isTree.IsAncestor T.root u.1 v.1) := by
  obtain ⟨k, hk⟩ : ∃ k, T.graph.dist T.root v.1 = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases eq_or_ne v (restrictRoot T f) with rfl | hv
    · refine ⟨fun h ↦ absurd rfl h, fun u ↦ ?_⟩
      rw [(restrictGraph_isTree T f).isAncestor_root_iff]
      exact ⟨fun h ↦ h ▸ T.isTree.isAncestor_refl _ _, fun h ↦
        (Subtype.ext (T.isTree.isAncestor_antisymm (restrictRoot_isAncestor T f u) h)).symm⟩
    · have hspec := restrictPar_spec T f hv
      have ih_par := ih (T.graph.dist T.root (restrictPar T f v).1) (hk ▸ hspec.2.2.1)
        (restrictPar T f v) rfl
      have hchild : (restrictGraph_isTree T f).IsChild (restrictRoot T f) (restrictPar T f v) v :=
        (((restrictGraph_isTree T f).adj_iff_isChild_or_isChild (o := restrictRoot T f)).mp
          (Or.inr ⟨hv, rfl⟩)).resolve_right fun hvp ↦ by
            have h1 := (ih_par.2 v).mp hvp.isAncestor
            have h2 := T.isTree.isAncestor_antisymm h1 hspec.2.1
            exact hspec.1 (Subtype.ext h2.symm)
      refine ⟨fun _ ↦ hchild, fun u ↦ ?_⟩
      rw [(restrictGraph_isTree T f).isAncestor_iff_eq_or_isAncestor_treeParent hv,
        (restrictGraph_isTree T f).isAncestor_treeParent_of_isChild hchild, ih_par.2 u]
      refine ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ T.isTree.isAncestor_refl _ _)
        fun hp ↦ T.isTree.isAncestor_trans hp hspec.2.1, fun hu ↦ ?_⟩
      rcases eq_or_ne u v with rfl | huv
      · exact Or.inl rfl
      · exact Or.inr (hspec.2.2.2 u ⟨huv, hu⟩)

private noncomputable def restrictLeaf (T : PhylogeneticTreeGraph ι V) (f : κ ↪ ι) :
    κ ↪ RestrictVert T f :=
  ⟨fun i ↦ ⟨T.leaf (f i), i, i, by simp⟩,
    fun _ _ h ↦ f.injective (T.leaf.injective (congrArg Subtype.val h))⟩

private lemma restrictCard_le_ncard {T : PhylogeneticTreeGraph ι V} [Nonempty κ] {f : κ ↪ ι}
    {u : RestrictVert T f} {S : Finset (RestrictVert T f)}
    (h : ∀ x ∈ S, (restrictGraph T f).Adj u x) :
    S.card ≤ ((restrictGraph T f).neighborSet u).ncard := by
  have := T.finite_verts
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (s := (S : Set _))
    (t := (restrictGraph T f).neighborSet u) (fun x hx ↦ h x (Finset.mem_coe.mp hx))
    (Set.toFinite _)

private lemma restrictLeaf_ncard_le_one (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) (i : κ) :
    ((restrictGraph T f).neighborSet (restrictLeaf T f i)).ncard ≤ 1 := by
  have := T.finite_verts
  classical
  refine (Set.ncard_le_ncard (t := {restrictPar T f (restrictLeaf T f i)})
    (fun w hw ↦ ?_) (Set.finite_singleton _)).trans (by simp)
  rcases hw with ⟨_, rfl⟩ | ⟨hw_root, hpar⟩
  · rfl
  · exfalso
    have hspec := restrictPar_spec T f hw_root
    have hanc := hspec.2.1
    rw [← hpar] at hanc
    exact hspec.1 (hpar.symm.trans (Subtype.ext (T.leaf_not_isAncestor_ne (f i) hanc)).symm)

private lemma exists_two_children_restrictPar (T : PhylogeneticTreeGraph ι V) [Nonempty κ]
    (f : κ ↪ ι) {u : RestrictVert T f} (hu : u ∉ Set.range (restrictLeaf T f)) :
    ∃ w₁ w₂ : RestrictVert T f, w₁ ≠ w₂ ∧
      w₁ ≠ restrictRoot T f ∧ restrictPar T f w₁ = u ∧
      w₂ ≠ restrictRoot T f ∧ restrictPar T f w₂ = u := by
  have := T.finite_verts
  let _ : Fintype (RestrictVert T f) := Fintype.ofFinite _
  classical
  obtain ⟨a, b, hu_eq⟩ := u.2
  have ha_ne_u : u.1 ≠ T.leaf (f a) := fun h ↦ hu ⟨a, Subtype.ext h.symm⟩
  have hb_ne_u : u.1 ≠ T.leaf (f b) := fun h ↦ hu ⟨b, Subtype.ext h.symm⟩
  have hua : T.isTree.IsAncestor T.root u.1 (T.leaf (f a)) := by
    rw [hu_eq]; exact T.lca_isAncestor_left (f a) (f b)
  have hub : T.isTree.IsAncestor T.root u.1 (T.leaf (f b)) := by
    rw [hu_eq]; exact T.lca_isAncestor_right (f a) (f b)
  obtain ⟨c₁, hc₁, hc₁a⟩ := exists_child_of_isAncestor_ne T.isTree hua ha_ne_u
  obtain ⟨c₂, hc₂, hc₂b⟩ := exists_child_of_isAncestor_ne T.isTree hub hb_ne_u
  have hc₁₂ : c₁ ≠ c₂ := fun heq ↦ by
    subst heq
    have hanc : T.isTree.IsAncestor T.root c₁ u.1 := by
      rw [hu_eq, T.isAncestor_lca_iff_isAncestor]
      exact ⟨hc₁a, hc₂b⟩
    have h1 := hc₁.vertexLength_eq
    have h2 := T.isTree.vertexLength_le_of_isAncestor hanc
    simp only [SimpleGraph.vertexLength_def] at h1 h2
    omega
  let S₁ : Finset (RestrictVert T f) :=
    Finset.univ.filter fun w ↦ T.isTree.IsAncestor T.root c₁ w.1
  let S₂ : Finset (RestrictVert T f) :=
    Finset.univ.filter fun w ↦ T.isTree.IsAncestor T.root c₂ w.1
  have hS₁ : S₁.Nonempty := ⟨restrictLeaf T f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁a⟩⟩
  have hS₂ : S₂.Nonempty := ⟨restrictLeaf T f b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂b⟩⟩
  obtain ⟨w₁, hw₁_mem, hw₁_min⟩ :=
    Finset.exists_min_image S₁ (fun w ↦ T.graph.dist T.root w.1) hS₁
  obtain ⟨w₂, hw₂_mem, hw₂_min⟩ :=
    Finset.exists_min_image S₂ (fun w ↦ T.graph.dist T.root w.1) hS₂
  have hw₁c₁ : T.isTree.IsAncestor T.root c₁ w₁.1 := (Finset.mem_filter.mp hw₁_mem).2
  have hw₂c₂ : T.isTree.IsAncestor T.root c₂ w₂.1 := (Finset.mem_filter.mp hw₂_mem).2
  have mk_child : ∀ {c : V} {w : RestrictVert T f},
      T.isTree.IsChild T.root u.1 c → T.isTree.IsAncestor T.root c w.1 →
      (∀ z : RestrictVert T f, T.isTree.IsAncestor T.root c z.1 →
        T.graph.dist T.root w.1 ≤ T.graph.dist T.root z.1) →
      w ≠ restrictRoot T f ∧ restrictPar T f w = u := by
    intro c w hc hcw hmin
    have hlt_uw : T.graph.dist T.root u.1 < T.graph.dist T.root w.1 := by
      have h1 := hc.vertexLength_eq
      have h2 := T.isTree.vertexLength_le_of_isAncestor hcw
      simp only [SimpleGraph.vertexLength_def] at h1 h2
      omega
    have hw_root : w ≠ restrictRoot T f := fun hr ↦ by
      have hru := T.isTree.vertexLength_le_of_isAncestor (restrictRoot_isAncestor T f u)
      rw [← hr] at hru
      simp only [SimpleGraph.vertexLength_def] at hru
      omega
    have hspec := restrictPar_spec T f hw_root
    have hu_par : T.isTree.IsAncestor T.root u.1 (restrictPar T f w).1 :=
      hspec.2.2.2 u ⟨fun heq ↦ by rw [heq] at hlt_uw; omega,
        T.isTree.isAncestor_trans hc.isAncestor hcw⟩
    refine ⟨hw_root, by_contra fun hne ↦ ?_⟩
    obtain ⟨c', hc', hc'p⟩ := exists_child_of_isAncestor_ne T.isTree hu_par
      (fun heq ↦ hne (Subtype.ext heq.symm))
    have hc'_eq : c' = c := by
      by_contra hne_c
      exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hc' hc hne_c)
        (T.isTree.isAncestor_trans hc'p hspec.2.1) hcw
    have hdist_min := hmin (restrictPar T f w) (hc'_eq ▸ hc'p)
    have := hspec.2.2.1
    omega
  obtain ⟨hw₁r, hw₁p⟩ := mk_child hc₁ hw₁c₁ (fun z hz ↦
    hw₁_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
  obtain ⟨hw₂r, hw₂p⟩ := mk_child hc₂ hw₂c₂ (fun z hz ↦
    hw₂_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))
  have hw₁₂ : w₁ ≠ w₂ := fun heq ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc₁₂) hw₁c₁ (heq ▸ hw₂c₂)
  exact ⟨w₁, w₂, hw₁₂, hw₁r, hw₁p, hw₂r, hw₂p⟩

private lemma three_le_ncard_restrict (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    {u : RestrictVert T f} (hu_root : u ≠ restrictRoot T f)
    (hu_leaf : u ∉ Set.range (restrictLeaf T f)) :
    3 ≤ ((restrictGraph T f).neighborSet u).ncard := by
  obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ := exists_two_children_restrictPar T f hu_leaf
  have hpu_lt := (restrictPar_spec T f hu_root).2.2.1
  have := hw₁p ▸ (restrictPar_spec T f hw₁r).2.2.1
  have := hw₂p ▸ (restrictPar_spec T f hw₂r).2.2.1
  have hp1 : restrictPar T f u ≠ w₁ := fun h ↦ by rw [h] at hpu_lt; omega
  have hp2 : restrictPar T f u ≠ w₂ := fun h ↦ by rw [h] at hpu_lt; omega
  classical
  have hle := restrictCard_le_ncard (u := u) (S := {restrictPar T f u, w₁, w₂}) fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl ⟨hu_root, rfl⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
      · rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
  rwa [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_pair h12] at hle

/-- Canonical tree restriction `T|_{f(κ)}` obtained from the minimal subtree connecting `f(κ)` by
suppressing all non-root degree-2 vertices. -/
noncomputable def restrict (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι) :
    PhylogeneticTreeGraph κ (RestrictVert T f) where
  graph := restrictGraph T f
  isTree := restrictGraph_isTree T f
  finite_verts := let := T.finite_verts; inferInstance
  root := restrictRoot T f
  leaf := restrictLeaf T f
  leaf_ncard_le_one := restrictLeaf_ncard_le_one T f
  no_nonroot_ncard_two u hu := by
    classical
    rcases em (u ∈ Set.range (restrictLeaf T f)) with ⟨i, rfl⟩ | hu_leaf
    · have := restrictLeaf_ncard_le_one T f i; omega
    · have := three_le_ncard_restrict T f hu hu_leaf; omega
  leaves_cover_ncard_le_one u hu hle := by
    by_contra hu_leaf
    have := three_le_ncard_restrict T f hu hu_leaf; omega
  root_ncard_ne_one := by
    classical
    by_cases hleaf : restrictRoot T f ∈ Set.range (restrictLeaf T f)
    · obtain ⟨i, hi⟩ := hleaf
      have hanc_i : ∀ w : RestrictVert T f,
          T.isTree.IsAncestor T.root (T.leaf (f i)) w.1 := fun w ↦ by
        have h := restrictRoot_isAncestor T f w
        rw [← hi] at h
        exact h
      have heq : ∀ w : RestrictVert T f, w = restrictRoot T f := fun w ↦
        (Subtype.ext (T.leaf_not_isAncestor_ne (f i) (hanc_i w))).trans hi
      have hempty : (restrictGraph T f).neighborSet (restrictRoot T f) = ∅ := by
        ext w; simp [heq w]
      simp [hempty]
    · obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ := exists_two_children_restrictPar T f hleaf
      have hle := restrictCard_le_ncard (u := restrictRoot T f) (S := {w₁, w₂}) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
        · rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
      rw [Finset.card_pair h12] at hle; omega

/-- Restriction `T|_{L'}` to a nonempty subset `L' : Set ι` of taxa. -/
noncomputable def restrictSet (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L'] :
    PhylogeneticTreeGraph L' (RestrictVert T (Function.Embedding.subtype (· ∈ L'))) :=
  T.restrict (Function.Embedding.subtype (· ∈ L'))

theorem restrictSet_def (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L'] :
    T.restrictSet L' = T.restrict (Function.Embedding.subtype (· ∈ L')) := by
  simp [restrictSet]

@[simp]
theorem restrict_leaf (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι) (i : κ) :
    ((T.restrict f).leaf i).1 = T.leaf (f i) := by
  unfold restrict restrictLeaf
  rfl

theorem restrict_isAncestor_iff (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    {u v : RestrictVert T f} :
    (T.restrict f).isTree.IsAncestor (T.restrict f).root u v ↔
      T.isTree.IsAncestor T.root u.1 v.1 :=
  (restrictGraph_child_and_isAncestor T f v).2 u

theorem restrict_lca (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι) (a b : κ) :
    ((T.restrict f).lca a b).1 = T.lca (f a) (f b) := by
  let c : RestrictVert T f := ⟨T.lca (f a) (f b), a, b, rfl⟩
  have hc : (T.restrict f).lca a b = c := (T.restrict f).isTree.isAncestor_antisymm
    (by
      rw [restrict_isAncestor_iff, show c.1 = T.lca (f a) (f b) from rfl,
        T.isAncestor_lca_iff_isAncestor]
      exact ⟨(restrict_isAncestor_iff T f).mp ((T.restrict f).lca_isAncestor_left a b),
        (restrict_isAncestor_iff T f).mp ((T.restrict f).lca_isAncestor_right a b)⟩)
    (((T.restrict f).isAncestor_lca_iff_isAncestor).mpr
      ⟨(restrict_isAncestor_iff T f).mpr (by simpa [c] using T.lca_isAncestor_left (f a) (f b)),
       (restrict_isAncestor_iff T f).mpr (by simpa [c] using T.lca_isAncestor_right (f a) (f b))⟩)
  exact congrArg Subtype.val hc

@[simp]
theorem restrict_displaysTriple_iff (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    (t : RootedTriple κ) :
    (T.restrict f).DisplaysTriple t ↔ T.DisplaysTriple (t.map f) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := RootedTriple.exists_eq_mk' t
  rw [RootedTriple.map_mk', displaysTriple_mk', displaysTriple_mk']
  simp only [ne_eq, Subtype.ext_iff, restrict_isAncestor_iff, restrict_lca]

@[simp]
theorem restrict_displaysFan_iff (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    (g : FanTriple κ) :
    (T.restrict f).DisplaysFan g ↔ T.DisplaysFan (g.map f) := by
  rcases g with ⟨lv, hnd⟩
  have hex : ∃ a b c : κ, ∃ hab : a ≠ b, ∃ hac : a ≠ c, ∃ hbc : b ≠ c,
      (⟨lv, hnd⟩ : FanTriple κ) = FanTriple.mk' a b c hab hac hbc := by
    have hcard : lv.1.card = 3 := lv.2
    rcases Multiset.card_eq_three.mp hcard with ⟨a, b, c, hcons⟩
    have hnd' : Multiset.Nodup ({a, b, c} : Multiset κ) := hcons ▸ hnd
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true] at hnd'
    refine ⟨a, b, c, hnd'.1.1, hnd'.1.2, hnd'.2, FanTriple.ext (Sym.ext ?_)⟩
    change lv.1 = a ::ₘ b ::ₘ c ::ₘ (0 : Multiset κ)
    simpa [Multiset.insert_eq_cons] using hcons
  obtain ⟨a, b, c, hab, hac, hbc, hmk⟩ := hex
  rw [hmk, FanTriple.map_mk', displaysFan_mk', displaysFan_mk']
  simp only [Subtype.ext_iff, restrict_lca]

@[simp]
theorem restrictSet_leaf (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L'] (i : L') :
    ((T.restrictSet L').leaf i).1 = T.leaf i.1 := by
  simp [restrictSet_def]

theorem restrictSet_isAncestor_iff (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L']
    {u v : RestrictVert T (Function.Embedding.subtype (· ∈ L'))} :
    (T.restrictSet L').isTree.IsAncestor (T.restrictSet L').root u v ↔
      T.isTree.IsAncestor T.root u.1 v.1 := by
  simp [restrictSet_def, restrict_isAncestor_iff]

theorem restrictSet_lca (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L'] (a b : L') :
    ((T.restrictSet L').lca a b).1 = T.lca a.1 b.1 := by
  simp [restrictSet_def, restrict_lca]

@[simp]
theorem restrictSet_displaysTriple_iff (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L']
    (t : RootedTriple L') :
    (T.restrictSet L').DisplaysTriple t ↔
      T.DisplaysTriple (t.map (Function.Embedding.subtype (· ∈ L'))) := by
  simp [restrictSet_def]

@[simp]
theorem restrictSet_displaysFan_iff (T : PhylogeneticTreeGraph ι V) (L' : Set ι) [Nonempty L']
    (g : FanTriple L') :
    (T.restrictSet L').DisplaysFan g ↔
      T.DisplaysFan (g.map (Function.Embedding.subtype (· ∈ L'))) := by
  simp [restrictSet_def]

/-- Relabels the leaves of a rooted phylogenetic tree `T` along an equivalence `e : κ' ≃ κ`. -/
def relabelTaxa (T : PhylogeneticTreeGraph κ V) (e : κ' ≃ κ) : PhylogeneticTreeGraph κ' V where
  graph := T.graph
  isTree := T.isTree
  finite_verts := T.finite_verts
  root := T.root
  leaf := e.toEmbedding.trans T.leaf
  leaf_ncard_le_one i := T.leaf_ncard_le_one (e i)
  no_nonroot_ncard_two := T.no_nonroot_ncard_two
  leaves_cover_ncard_le_one v hv hle :=
    let ⟨i, hi⟩ := T.leaves_cover_ncard_le_one v hv hle
    ⟨e.symm i, by simp [hi]⟩
  root_ncard_ne_one := T.root_ncard_ne_one

@[simp] theorem relabelTaxa_graph (T : PhylogeneticTreeGraph κ V) (e : κ' ≃ κ) :
    (T.relabelTaxa e).graph = T.graph := by simp [relabelTaxa]

@[simp] theorem relabelTaxa_leaf (T : PhylogeneticTreeGraph κ V) (e : κ' ≃ κ) (i : κ') :
    (T.relabelTaxa e).leaf i = T.leaf (e i) := by simp [relabelTaxa]

@[simp] theorem relabelTaxa_root (T : PhylogeneticTreeGraph κ V) (e : κ' ≃ κ) :
    (T.relabelTaxa e).root = T.root := by simp [relabelTaxa]

@[simp] theorem relabelTaxa_lca (T : PhylogeneticTreeGraph κ V) (e : κ' ≃ κ) (i j : κ') :
    (T.relabelTaxa e).lca i j = T.lca (e i) (e j) := by
  simp only [lca_eq_isTree_lca, relabelTaxa_root, relabelTaxa_leaf]; rfl

/-- `T` displays `T'` along embedding `f : κ ↪ ι` if `T'` is isomorphic to `T.restrict f`. -/
def DisplaysTree (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    (T' : PhylogeneticTreeGraph κ V') : Prop :=
  Nonempty (T'.Iso (T.restrict f))

theorem displaysTree_def (T : PhylogeneticTreeGraph ι V) [Nonempty κ] (f : κ ↪ ι)
    (T' : PhylogeneticTreeGraph κ V') :
    T.DisplaysTree f T' = Nonempty (T'.Iso (T.restrict f)) := by
  simp [DisplaysTree]

theorem displaysTree_relabelTaxa_iff (T : PhylogeneticTreeGraph ι V) [Nonempty κ] [Nonempty κ']
    (f : κ ↪ ι) (e : κ' ≃ κ) (T' : PhylogeneticTreeGraph κ V') :
    T.DisplaysTree (e.toEmbedding.trans f) (T'.relabelTaxa e) ↔ T.DisplaysTree f T' := by
  have := T.finite_verts; have := T'.finite_verts
  have := T.finite_taxa; have := T'.finite_taxa
  have := Finite.of_injective f f.injective
  have := Finite.of_injective (e.toEmbedding.trans f) (e.toEmbedding.trans f).injective
  let _ : Fintype κ := Fintype.ofFinite κ
  let _ : Fintype κ' := Fintype.ofFinite κ'
  rw [displaysTree_def, displaysTree_def, nonempty_iso_iff_range_cladeOf_eq,
    nonempty_iso_iff_range_cladeOf_eq]
  have hcl₁ : ∀ v : V',
      (T'.relabelTaxa e).cladeOf v = (T'.cladeOf v).preimage e e.injective.injOn :=
    fun v ↦ Finset.ext fun i ↦ by
      simp only [mem_cladeOf_iff_isAncestor, relabelTaxa_root, relabelTaxa_leaf,
        Finset.mem_preimage]
      rfl
  have hcl₂ : ∀ u : RestrictVert T (e.toEmbedding.trans f),
      (T.restrict (e.toEmbedding.trans f)).cladeOf u =
        ((T.restrict f).cladeOf ⟨u.1, let ⟨a, b, h⟩ := u.2; ⟨e a, e b, h⟩⟩).preimage
          e e.injective.injOn := fun u ↦ Finset.ext fun i ↦ by
    simp only [mem_cladeOf_iff_isAncestor, Finset.mem_preimage]
    change (T.restrict (e.toEmbedding.trans f)).isTree.IsAncestor _ u
        ((T.restrict (e.toEmbedding.trans f)).leaf i) ↔
      (T.restrict f).isTree.IsAncestor (T.restrict f).root
        ⟨u.1, let ⟨a, b, h⟩ := u.2; ⟨e a, e b, h⟩⟩ ((T.restrict f).leaf (e i))
    rw [restrict_isAncestor_iff, restrict_isAncestor_iff]
    simp
  have hpre : Function.Injective (fun S : Finset κ ↦ S.preimage e e.injective.injOn) :=
    fun S₁ S₂ h ↦ Finset.ext fun x ↦ by
      have := congrArg (e.symm x ∈ ·) h
      simpa using this
  have hrange : Set.range (T.restrict (e.toEmbedding.trans f)).cladeOf =
      (fun S : Finset κ ↦ S.preimage e e.injective.injOn) '' Set.range (T.restrict f).cladeOf := by
    ext C; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(T.restrict f).cladeOf ⟨u.1, let ⟨a, b, h⟩ := u.2; ⟨e a, e b, h⟩⟩,
        ⟨_, rfl⟩, (hcl₂ u).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      let u : RestrictVert T (e.toEmbedding.trans f) :=
        ⟨v.1, let ⟨a, b, h⟩ := v.2; ⟨e.symm a, e.symm b, by simpa using h⟩⟩
      exact ⟨u, hcl₂ u⟩
  have hrange' : Set.range (T'.relabelTaxa e).cladeOf =
      (fun S : Finset κ ↦ S.preimage e e.injective.injOn) '' Set.range T'.cladeOf := by
    ext C; constructor
    · rintro ⟨v, rfl⟩; exact ⟨T'.cladeOf v, ⟨v, rfl⟩, (hcl₁ v).symm⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, hcl₁ v⟩
  rw [hrange', hrange]
  exact ⟨fun h ↦ Set.image_injective.mpr hpre h, fun h ↦ congrArg _ h⟩

/-- Embedding `Fin 4 ↪ ι` determined by four pairwise distinct taxa `a, b, c, d : ι`. -/
def fin4Emb (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Fin 4 ↪ ι where
  toFun := ![a, b, c, d]
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

@[simp] theorem fin4Emb_zero (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fin4Emb a b c d hab hac had hbc hbd hcd 0 = a := by unfold fin4Emb; rfl

@[simp] theorem fin4Emb_one (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fin4Emb a b c d hab hac had hbc hbd hcd 1 = b := by unfold fin4Emb; rfl

@[simp] theorem fin4Emb_two (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fin4Emb a b c d hab hac had hbc hbd hcd 2 = c := by unfold fin4Emb; rfl

@[simp] theorem fin4Emb_three (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    fin4Emb a b c d hab hac had hbc hbd hcd 3 = d := by unfold fin4Emb; rfl

end PhylogeneticTreeGraph

namespace PlantedPhyloTree

/-- A planted phylogenetic tree `T` displays `T'` along `f : κ ↪ ι` if `T.toPhylogeneticTreeGraph`
displays `T'`. -/
def DisplaysTree (T : PlantedPhyloTree ι V) [Nonempty κ] (f : κ ↪ ι)
    (T' : PhylogeneticTreeGraph κ V') : Prop :=
  T.toPhylogeneticTreeGraph.DisplaysTree f T'

theorem displaysTree_def (T : PlantedPhyloTree ι V) [Nonempty κ] (f : κ ↪ ι)
    (T' : PhylogeneticTreeGraph κ V') :
    T.DisplaysTree f T' = T.toPhylogeneticTreeGraph.DisplaysTree f T' := by
  simp [DisplaysTree]

theorem ofPhylogeneticTreeGraph_displaysTree_iff [Nonempty ι] [Nonempty κ]
    (T : PhylogeneticTreeGraph ι V) (f : κ ↪ ι) (T' : PhylogeneticTreeGraph κ V') :
    (ofPhylogeneticTreeGraph T).DisplaysTree f T' ↔ T.DisplaysTree f T' := by
  have := T.finite_verts; have := T'.finite_verts
  have := T.finite_taxa; have := T'.finite_taxa
  have := Finite.of_injective f f.injective
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [displaysTree_def, PhylogeneticTreeGraph.displaysTree_def,
    PhylogeneticTreeGraph.displaysTree_def,
    PhylogeneticTreeGraph.nonempty_iso_iff_range_cladeOf_eq,
    PhylogeneticTreeGraph.nonempty_iso_iff_range_cladeOf_eq]
  have hrange : Set.range ((ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph.restrict f).cladeOf =
      Set.range (T.restrict f).cladeOf := by
    have hcl₁ : ∀ v : RestrictVert (ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph f,
        ∃ w : RestrictVert T f,
          ((ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph.restrict f).cladeOf v =
            (T.restrict f).cladeOf w := by
      rintro ⟨v, a, b, hv⟩
      refine ⟨⟨T.lca (f a) (f b), a, b, rfl⟩, Finset.ext fun i ↦ ?_⟩
      simp only [PhylogeneticTreeGraph.mem_cladeOf_iff_isAncestor,
        PhylogeneticTreeGraph.restrict_isAncestor_iff,
        PhylogeneticTreeGraph.restrict_leaf,
        PlantedPhyloTree.toPhylogeneticTreeGraph_leaf,
        PlantedPhyloTree.toPhylogeneticTreeGraph_isAncestor_iff,
        PlantedPhyloTree.ofPhylogeneticTreeGraph_leaf]
      rw [hv, (ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph_lca (f a) (f b),
        PlantedPhyloTree.ofPhylogeneticTreeGraph_lca,
        PlantedPhyloTree.ofPhylogeneticTreeGraph_isAncestor_iff]
    have hcl₂ : ∀ w : RestrictVert T f,
        ∃ v : RestrictVert (ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph f,
          (T.restrict f).cladeOf w =
            ((ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph.restrict f).cladeOf v := by
      rintro ⟨w, a, b, hw⟩
      refine ⟨⟨((ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph.lca (f a) (f b)),
        a, b, rfl⟩, Finset.ext fun i ↦ ?_⟩
      simp only [PhylogeneticTreeGraph.mem_cladeOf_iff_isAncestor,
        PhylogeneticTreeGraph.restrict_isAncestor_iff,
        PhylogeneticTreeGraph.restrict_leaf,
        PlantedPhyloTree.toPhylogeneticTreeGraph_leaf,
        PlantedPhyloTree.toPhylogeneticTreeGraph_isAncestor_iff,
        PlantedPhyloTree.ofPhylogeneticTreeGraph_leaf,
        (ofPhylogeneticTreeGraph T).toPhylogeneticTreeGraph_lca,
        PlantedPhyloTree.ofPhylogeneticTreeGraph_lca,
        PlantedPhyloTree.ofPhylogeneticTreeGraph_isAncestor_iff, hw]
    ext C; constructor
    · rintro ⟨v, rfl⟩; obtain ⟨w, hw⟩ := hcl₁ v; exact ⟨w, hw.symm⟩
    · rintro ⟨w, rfl⟩; obtain ⟨v, hv⟩ := hcl₂ w; exact ⟨v, hv.symm⟩
  rw [hrange]

end PlantedPhyloTree

end TreeRestriction

end PhylogeneticTree
