module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic

/-!
# Looped-Graph Homomorphisms

This module develops adjacency-preserving homomorphisms (`LoopedGraph.Hom`) between graphs with
self-loops on top of `PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic`:

1. **Morphisms and functorial primitives**: `LoopedGraph.Hom L₁ L₂` as `RelHom L₁.Adj L₂.Adj`,
   identity `LoopedGraph.Hom.id`, composition `LoopedGraph.Hom.comp`, function coercion identities
   `LoopedGraph.Hom.coe_id` and `LoopedGraph.Hom.coe_comp`, adjacency preservation
   `LoopedGraph.Hom.map_adj`, and self-loop preservation `LoopedGraph.Hom.mem_loopSet_map` and
   `LoopedGraph.Hom.image_loopSet_subset`.
2. **Isomorphism forgetful maps**: coercion of looped-graph isomorphisms `LoopedGraph.Iso` to
   homomorphisms via `LoopedGraph.Iso.toHom`, coercion and evaluation API
   (`LoopedGraph.Iso.toHom_def`, `LoopedGraph.Iso.coe_toHom`, `LoopedGraph.Iso.toHom_apply`), and
   categorical coherence identities (`LoopedGraph.Iso.refl_toHom`, `LoopedGraph.Iso.trans_toHom`,
   `LoopedGraph.Iso.symm_toHom_comp`, `LoopedGraph.Iso.toHom_comp_symm`).
3. **Concrete finite witnesses**: non-injective path folding on `Fin 3 → Fin 2`, collapsing an
   edge onto a self-loop, morphism composition, isomorphism coercion, and non-existence of
   homomorphisms from a looped graph into a loopless graph.

## Main declarations

- **Homomorphisms**: `LoopedGraph.Hom`, `LoopedGraph.Hom.id`, `LoopedGraph.Hom.comp`,
  `LoopedGraph.Hom.coe_id`, `LoopedGraph.Hom.coe_comp`, `LoopedGraph.Hom.map_adj`,
  `LoopedGraph.Hom.mem_loopSet_map`, `LoopedGraph.Hom.image_loopSet_subset`.
- **Isomorphism forgetful maps**: `LoopedGraph.Iso.toHom`, `LoopedGraph.Iso.toHom_def`,
  `LoopedGraph.Iso.coe_toHom`, `LoopedGraph.Iso.toHom_apply`, `LoopedGraph.Iso.refl_toHom`,
  `LoopedGraph.Iso.trans_toHom`, `LoopedGraph.Iso.symm_toHom_comp`,
  `LoopedGraph.Iso.toHom_comp_symm`.
- **Concrete witnesses**: `LoopedGraph.exists_fold_path_fin_three_to_top_fin_two`,
  `LoopedGraph.exists_collapse_top_to_bot_fin_two`,
  `LoopedGraph.exists_comp_path_fin_three_to_bot_fin_two`,
  `LoopedGraph.exists_iso_toHom_fin_two`,
  `LoopedGraph.isEmpty_hom_withLoops_to_toLoopedGraph`.
-/

public section

namespace PaperLib.SimpleGraph

namespace LoopedGraph

section Morphisms

variable {U V W : Type*}

/-- A homomorphism between looped graphs `L₁ : LoopedGraph V` and `L₂ : LoopedGraph W` is an
adjacency-preserving map `RelHom L₁.Adj L₂.Adj`. -/
abbrev Hom (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) := RelHom L₁.Adj L₂.Adj

namespace Hom

/-- The identity homomorphism on a looped graph `L`. -/
protected abbrev id (L : LoopedGraph V) : L.Hom L := RelHom.id L.Adj

/-- Composition of looped-graph homomorphisms. -/
protected abbrev comp {L₁ : LoopedGraph U} {L₂ : LoopedGraph V} {L₃ : LoopedGraph W}
    (g : L₂.Hom L₃) (f : L₁.Hom L₂) : L₁.Hom L₃ := RelHom.comp g f

/-- Coercing the identity looped-graph homomorphism yields `id`. -/
theorem coe_id (L : LoopedGraph V) : ⇑(Hom.id L) = id := rfl

/-- Coercing a composite looped-graph homomorphism yields function composition. -/
theorem coe_comp {L₁ : LoopedGraph U} {L₂ : LoopedGraph V} {L₃ : LoopedGraph W}
    (g : L₂.Hom L₃) (f : L₁.Hom L₂) : ⇑(g.comp f) = g ∘ f := rfl

/-- A looped-graph homomorphism preserves adjacency. -/
theorem map_adj {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (f : L₁.Hom L₂) {u v : V}
    (h : L₁.Adj u v) : L₂.Adj (f u) (f v) := f.map_rel' h

/-- A looped-graph homomorphism maps vertices carrying self-loops to vertices carrying
self-loops. -/
theorem mem_loopSet_map {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (f : L₁.Hom L₂) {v : V}
    (hv : v ∈ L₁.loopSet) : f v ∈ L₂.loopSet :=
  (L₂.mem_loopSet (f v)).mpr (f.map_adj ((L₁.mem_loopSet v).mp hv))

/-- A looped-graph homomorphism sends `L₁.loopSet` into `L₂.loopSet`. -/
theorem image_loopSet_subset {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (f : L₁.Hom L₂) :
    f '' L₁.loopSet ⊆ L₂.loopSet := by
  rintro _ ⟨v, hv, rfl⟩
  exact f.mem_loopSet_map hv

end Hom

namespace Iso

/-- Forgetful map sending a looped-graph isomorphism `e : L₁.Iso L₂` to the underlying
looped-graph homomorphism `L₁.Hom L₂`. -/
def toHom {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) : L₁.Hom L₂ :=
  e.toRelEmbedding.toRelHom

/-- Definitional expansion of `LoopedGraph.Iso.toHom`. -/
theorem toHom_def {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e.toHom = e.toRelEmbedding.toRelHom := by rfl

/-- Coercing `e.toHom` to a function coincides with coercing the isomorphism `e`. -/
theorem coe_toHom {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    ⇑e.toHom = e := by rfl

/-- Pointwise evaluation of `e.toHom`. -/
@[simp]
theorem toHom_apply {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) (v : V) :
    e.toHom v = e v := by rfl

/-- The forgetful homomorphism of `LoopedGraph.Iso.refl` is `LoopedGraph.Hom.id`. -/
theorem refl_toHom (L : LoopedGraph V) : (Iso.refl : L.Iso L).toHom = Hom.id L := by rfl

/-- The forgetful homomorphism respects composition of looped-graph isomorphisms. -/
theorem trans_toHom {L₁ : LoopedGraph U} {L₂ : LoopedGraph V} {L₃ : LoopedGraph W}
    (e₁ : L₁.Iso L₂) (e₂ : L₂.Iso L₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := by rfl

/-- Composing `e.symm.toHom` with `e.toHom` gives the identity homomorphism on `L₁`. -/
theorem symm_toHom_comp {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e.symm.toHom.comp e.toHom = Hom.id L₁ :=
  RelHom.ext e.left_inv

/-- Composing `e.toHom` with `e.symm.toHom` gives the identity homomorphism on `L₂`. -/
theorem toHom_comp_symm {L₁ : LoopedGraph V} {L₂ : LoopedGraph W} (e : L₁.Iso L₂) :
    e.toHom.comp e.symm.toHom = Hom.id L₂ :=
  RelHom.ext e.right_inv

end Iso

end Morphisms

section Witnesses

/-- Folding the 3-vertex path with a self-loop at `0` onto the 2-vertex complete graph with a
self-loop at `0` via `0 ↦ 0, 1 ↦ 1, 2 ↦ 0` gives a non-injective looped-graph homomorphism
preserving both adjacencies and the self-loop at `0`. -/
theorem exists_fold_path_fin_three_to_top_fin_two :
    ∃ f : (withLoops (_root_.SimpleGraph.pathGraph 3) ({0} : Set (Fin 3))).Hom
        (withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))),
      f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0 ∧
        (withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).Adj (f 0) (f 1) ∧
        f 0 ∈ (withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).loopSet := by
  let L₃ : LoopedGraph (Fin 3) :=
    withLoops (_root_.SimpleGraph.pathGraph 3) ({0} : Set (Fin 3))
  let L₂ : LoopedGraph (Fin 2) := withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))
  let φ : Fin 3 → Fin 2 := fun v ↦ if v = 1 then 1 else 0
  have hmap : ∀ {u v : Fin 3}, L₃.Adj u v → L₂.Adj (φ u) (φ v) := by
    intro u v huv
    rw [withLoops_adj] at huv
    fin_cases u <;> fin_cases v <;>
      simp_all [L₂, φ, withLoops_adj, _root_.SimpleGraph.pathGraph_adj]
  let f : L₃.Hom L₂ := ⟨φ, hmap⟩
  have h01 : L₃.Adj 0 1 :=
    (withLoops_adj _ _ _ _).mpr (Or.inr (by simp [_root_.SimpleGraph.pathGraph_adj]))
  have h0_loop : (0 : Fin 3) ∈ L₃.loopSet := by simp [L₃]
  refine ⟨f, rfl, rfl, rfl, f.map_adj h01, f.mem_loopSet_map h0_loop⟩

/-- Unlike `SimpleGraph.Hom`, a `LoopedGraph.Hom` can collapse a non-loop edge onto a self-loop:
the constant map `fun _ ↦ 0` is a homomorphism from `withLoops (⊤ : SimpleGraph (Fin 2)) {0}` to
`withLoops (⊥ : SimpleGraph (Fin 2)) {0}`. -/
theorem exists_collapse_top_to_bot_fin_two :
    ∃ g : (withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).Hom
        (withLoops (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))),
      g 0 = 0 ∧ g 1 = 0 ∧
        (withLoops (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).Adj (g 0) (g 1) := by
  let L₂ : LoopedGraph (Fin 2) := withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))
  let B₂ : LoopedGraph (Fin 2) := withLoops (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))
  let g : L₂.Hom B₂ :=
    ⟨fun _ ↦ 0, fun _ ↦ (withLoops_adj _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  have h01 : L₂.Adj 0 1 := (withLoops_adj _ _ _ _).mpr (Or.inr (by decide))
  exact ⟨g, rfl, rfl, g.map_adj h01⟩

/-- Composing the path-folding homomorphism and edge-collapsing homomorphism produces a composite
homomorphism from `withLoops (_root_.SimpleGraph.pathGraph 3) {0}` to
`withLoops (⊥ : SimpleGraph (Fin 2)) {0}` mapping every vertex to the looped vertex `0`. -/
theorem exists_comp_path_fin_three_to_bot_fin_two :
    ∃ h : (withLoops (_root_.SimpleGraph.pathGraph 3) ({0} : Set (Fin 3))).Hom
        (withLoops (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))),
      (∀ v : Fin 3, h v = 0) ∧
        h 0 ∈ (withLoops (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).loopSet := by
  obtain ⟨f, _, _, _, _, _⟩ := exists_fold_path_fin_three_to_top_fin_two
  obtain ⟨g, hg0, hg1, _⟩ := exists_collapse_top_to_bot_fin_two
  refine ⟨g.comp f, fun v ↦ ?_, ?_⟩
  · have hcoe : (g.comp f) v = g (f v) := congrFun (Hom.coe_comp g f) v
    rw [hcoe]
    generalize f v = y
    fin_cases y
    · exact hg0
    · exact hg1
  · exact (g.comp f).mem_loopSet_map (by simp)

/-- Witnessing `LoopedGraph.Iso.toHom` and `LoopedGraph.Iso.coe_toHom` on the swap automorphism of
`withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ`. -/
theorem exists_iso_toHom_fin_two :
    ∃ e : (withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ).Iso
        (withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ),
      ⇑e.toHom = e ∧ e.toHom 0 = 1 ∧ e.toHom 1 = 0 ∧ e.toHom.comp e.toHom =
        Hom.id (withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ) := by
  let L : LoopedGraph (Fin 2) := withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ
  let e : L.Iso L :=
    { toEquiv := Equiv.swap (0 : Fin 2) 1
      map_rel_iff' := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp [L, withLoops_adj] }
  have hsymm : e.symm = e := RelIso.ext fun x ↦ by fin_cases x <;> rfl
  refine ⟨e, e.coe_toHom, rfl, rfl, ?_⟩
  simpa [hsymm] using e.symm_toHom_comp

/-- There is no looped-graph homomorphism from a looped edge
`withLoops (⊤ : SimpleGraph (Fin 2)) {0}` to the loopless edge
`toLoopedGraph (⊤ : SimpleGraph (Fin 2))`, since self-loop membership is preserved. -/
theorem isEmpty_hom_withLoops_to_toLoopedGraph :
    IsEmpty ((withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).Hom
      (toLoopedGraph (⊤ : SimpleGraph (Fin 2)))) := by
  refine ⟨fun f ↦ ?_⟩
  have hmem : (0 : Fin 2) ∈
      (withLoops (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2))).loopSet := by simp
  have himg := f.mem_loopSet_map hmem
  rw [loopSet_toLoopedGraph] at himg
  exact himg

end Witnesses

end LoopedGraph

end PaperLib.SimpleGraph
