module

public import PaperLib.Combinatorics.TreeSet.GraphCuts
public import PaperLib.Combinatorics.Graph.Tree

/-!
# Dicks–Dunwoody Structure Tree, Vertex Identification, and End Extension

This module constructs the canonical Dicks–Dunwoody structure tree $T(E)$ attached to a tree set
$E \subseteq (\mathbb{Z}/2\mathbb{Z})^V$, identifies its vertex set with the abstract vertex space
$V(\overline{E})$ when $E$ is oriented, constructs the structure map $\nu \colon V \to V(T(E))$
and its extension $\nu \colon V(Y) \oplus \Omega Y \to V(\overline{E}) \oplus \Omega T(E)$ to graph
ends, and proves naturality under bijections and group actions.

## Main declarations

- **Structure tree**: `TreeSet.structureSrc`, `TreeSet.structureTgt`,
  `TreeSet.structureTreeVertexSet`, `TreeSet.structureTree`, `TreeSet.structureTree_isLink_unique`,
  `TreeSet.IsTreeSet.isForest_structureTree`, `TreeSet.IsTreeSet.isTree_structureTree`.
- **Vertex bijection**: `TreeSet.extendOrientation`, `TreeSet.restrictOrientation`,
  `TreeSet.structureTreeVertexEquiv`, `TreeSet.structureTreeVertexEquiv_structureSrc`,
  `TreeSet.structureTreeVertexEquiv_structureTgt`.
- **Structure map & ends**: `TreeSet.structureMap`, `TreeSet.structureTreeMap`,
  `TreeSet.endOrientation`, `TreeSet.respectsNesting_endOrientation`,
  `TreeSet.extendedStructureMap`.
-/

@[expose] public section

open scoped Graph

namespace TreeSet

private lemma zmod_two_ne_one_iff {x : ZMod 2} : x ≠ 1 ↔ x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma zmod_two_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma one_sub_eq_one_iff {x : ZMod 2} : 1 - x = 1 ↔ x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma add_self_zmod_two (x : ZMod 2) : x + x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

private lemma eq_of_ne_of_ne_zmod_two {x y z : ZMod 2} (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> simp_all

private lemma cutLt_cutCompl_symm {V : Type*} {a b : V → ZMod 2} (h : CutLt a (cutCompl b)) :
    CutLt b (cutCompl a) := by simpa only [cutCompl_cutCompl] using h.cutCompl

private lemma cutCompl_cutLt_symm {V : Type*} {a b : V → ZMod 2} (h : CutLt (cutCompl a) b) :
    CutLt (cutCompl b) a := by simpa only [cutCompl_cutCompl] using h.cutCompl

private lemma vertex_compl_eq {V : Type*} {E : Set (V → ZMod 2)} (z : Vertex E) (a : E)
    (hc : cutCompl a.1 ∈ E) : z ⟨cutCompl a.1, hc⟩ = 1 - z a := z.respectsNesting.2 a hc

private lemma vertex_upward_of_isUndirected {V : Type*} {E : Set (V → ZMod 2)}
    (hE : IsUndirected E) (z : Vertex E) {a b : E} (hab : CutLe a.1 b.1) (hza : z a = 1) :
    z b = 1 := ((respectsNesting_iff_of_isUndirected hE).mp z.respectsNesting).1 a b hab hza

private lemma exists_minimal_of_total {α : Type*} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z)
    {F : Set α} (hF : F.Finite) (hne : F.Nonempty)
    (htot : ∀ x ∈ F, ∀ y ∈ F, R x y ∨ R y x) : ∃ m ∈ F, ∀ x ∈ F, R m x := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨a, Set.mem_insert a ∅, fun x hx ↦
        (Set.mem_insert_iff.mp hx).elim (· ▸ hrefl a) (absurd · (Set.notMem_empty x))⟩
    · obtain ⟨m, hm, hmin⟩ := ih hsne fun x hx y hy ↦
        htot x (Set.mem_insert_of_mem a hx) y (Set.mem_insert_of_mem a hy)
      rcases htot a (Set.mem_insert a s) m (Set.mem_insert_of_mem a hm) with ham | hma
      · exact ⟨a, Set.mem_insert a s, fun x hx ↦
          (Set.mem_insert_iff.mp hx).elim (· ▸ hrefl a) (htrans ham ∘ hmin x)⟩
      · exact ⟨m, Set.mem_insert_of_mem a hm, fun x hx ↦
          (Set.mem_insert_iff.mp hx).elim (· ▸ hma) (hmin x)⟩

/-! ### 1. Structure Tree Attaching Maps and Graph Realization -/

section StructureTreeGraph
variable {V : Type*}

/-- Source endpoint `structureSrc E e : E → ZMod 2` of an edge `e : E` in the Dicks–Dunwoody
structure tree, taking value `1` on cuts `f : E` strictly containing `e.1` or `cutCompl e.1` and
`0` otherwise. -/
noncomputable def structureSrc (E : Set (V → ZMod 2)) (e : E) : E → ZMod 2 :=
  fun f ↦ @ite _ (CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0

/-- Target endpoint `structureTgt E e : E → ZMod 2` of an edge `e : E` in the Dicks–Dunwoody
structure tree, obtained from `structureSrc E e` by flipping the coordinate at `e` from `0` to
`1`. -/
noncomputable def structureTgt (E : Set (V → ZMod 2)) (e : E) : E → ZMod 2 :=
  fun f ↦ @ite _ (CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `TreeSet.structureSrc`. -/
lemma structureSrc_def (E : Set (V → ZMod 2)) (e : E) : structureSrc E e = fun f ↦
    @ite _ (CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0 := rfl
/-- Definitional unfolding of `TreeSet.structureTgt`. -/
lemma structureTgt_def (E : Set (V → ZMod 2)) (e : E) : structureTgt E e = fun f ↦
    @ite _ (CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0 := rfl
lemma structureSrc_apply (E : Set (V → ZMod 2)) (e f : E) : structureSrc E e f =
    @ite _ (CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0 := rfl
lemma structureTgt_apply (E : Set (V → ZMod 2)) (e f : E) : structureTgt E e f =
    @ite _ (CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) (Classical.propDecidable _) 1 0 := rfl
lemma structureSrc_eq_one_iff {E : Set (V → ZMod 2)} {e f : E} :
    structureSrc E e f = 1 ↔ CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 := by
  rw [structureSrc_apply]; by_cases h : CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 <;> simp [h]
lemma structureSrc_eq_zero_iff {E : Set (V → ZMod 2)} {e f : E} :
    structureSrc E e f = 0 ↔ ¬ (CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) := by
  rw [structureSrc_apply]; by_cases h : CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 <;> simp [h]
lemma structureTgt_eq_one_iff {E : Set (V → ZMod 2)} {e f : E} :
    structureTgt E e f = 1 ↔ CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 := by
  rw [structureTgt_apply]; by_cases h : CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 <;> simp [h]
lemma structureTgt_eq_zero_iff {E : Set (V → ZMod 2)} {e f : E} :
    structureTgt E e f = 0 ↔ ¬ (CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) := by
  rw [structureTgt_apply]; by_cases h : CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1 <;> simp [h]
private lemma not_cutLt_cutCompl_self {a : V → ZMod 2} (ha : ¬ IsConstantCut a) :
    ¬ CutLt (cutCompl a) a := fun ⟨hle, _⟩ ↦ ha <| Or.inr <| funext fun v ↦
  (zmod_two_eq_zero_or_one (a v)).elim
    (fun hv ↦ absurd (cutLe_iff_forall.mp hle v (by simp [hv])) (by simp [hv])) id
private lemma not_cutLe_cutCompl_self' {a : V → ZMod 2} (ha : ¬ IsConstantCut a) :
    ¬ CutLe a (cutCompl a) := by
  rw [cutLe_cutCompl_right_iff, cut_mul_self]; exact (not_isConstantCut_iff.mp ha).1
private lemma not_cutCompl_cutLe_self' {a : V → ZMod 2} (ha : ¬ IsConstantCut a) :
    ¬ CutLe (cutCompl a) a := by
  simpa only [cutCompl_cutCompl] using
    not_cutLe_cutCompl_self' (isConstantCut_cutCompl_iff.not.mpr ha)

/-- On any non-constant cut `e : E`, `structureSrc E e e = 0`. -/
lemma structureSrc_self_of_not_isConstantCut {E : Set (V → ZMod 2)} {e : E}
    (he : ¬ IsConstantCut e.1) : structureSrc E e e = 0 :=
  structureSrc_eq_zero_iff.mpr (not_or.mpr ⟨not_cutLt_self e.1, not_cutLt_cutCompl_self he⟩)
/-- For any tree set `E` and `e : E`, `structureSrc E e e = 0`. -/
@[simp, grind =] lemma IsTreeSet.structureSrc_self {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (e : E) : structureSrc E e e = 0 :=
  structureSrc_self_of_not_isConstantCut (hE.not_isConstantCut e.2)
/-- For every cut `e : E`, `structureTgt E e e = 1`. -/
@[simp, grind =] lemma structureTgt_self (E : Set (V → ZMod 2)) (e : E) :
    structureTgt E e e = 1 := structureTgt_eq_one_iff.mpr (Or.inl (cutLe_self e.1))

/-- Away from `e`, `structureTgt E e` agrees identically with `structureSrc E e`. -/
theorem structureTgt_apply_of_ne (E : Set (V → ZMod 2)) {e f : E} (hfe : f ≠ e) :
    structureTgt E e f = structureSrc E e f := by
  have hiff : (CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) ↔
      (CutLt e.1 f.1 ∨ CutLt (cutCompl e.1) f.1) :=
    or_congr_left ⟨fun hle ↦ ⟨hle, Subtype.coe_ne_coe.mpr hfe.symm⟩, CutLt.cutLe⟩
  by_cases h1 : CutLe e.1 f.1 ∨ CutLt (cutCompl e.1) f.1
  · rw [structureTgt_eq_one_iff.mpr h1, structureSrc_eq_one_iff.mpr (hiff.mp h1)]
  · rw [structureTgt_eq_zero_iff.mpr h1, structureSrc_eq_zero_iff.mpr (fun h2 ↦ h1 (hiff.mpr h2))]

/-- On any non-constant cut `e : E`, the two endpoints `structureSrc E e` and `structureTgt E e`
are distinct. -/
lemma structureSrc_ne_structureTgt_of_not_isConstantCut {E : Set (V → ZMod 2)} {e : E}
    (he : ¬ IsConstantCut e.1) : structureSrc E e ≠ structureTgt E e := fun h ↦ by
  have heq := congr_fun h e
  rw [structureSrc_self_of_not_isConstantCut he, structureTgt_self] at heq
  exact absurd heq (by decide)
/-- In a tree set `E`, `structureSrc E e ≠ structureTgt E e` for every `e : E`. -/
theorem IsTreeSet.structureSrc_ne_structureTgt {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (e : E) :
    structureSrc E e ≠ structureTgt E e :=
  structureSrc_ne_structureTgt_of_not_isConstantCut (hE.not_isConstantCut e.2)
/-- When both `e.1` and `cutCompl e.1` belong to `E`, they share the same `structureSrc`
endpoint. -/
theorem structureSrc_eq_of_cutCompl {E : Set (V → ZMod 2)} (e : E) (he : cutCompl e.1 ∈ E) :
    structureSrc E ⟨cutCompl e.1, he⟩ = structureSrc E e := by
  ext f; dsimp only [structureSrc]; rw [cutCompl_cutCompl, or_comm]

/-- Vertex set `V(T(E))` of the Dicks–Dunwoody structure tree, defined as the union of the ranges
of `structureSrc E` and `structureTgt E` inside `E → ZMod 2`. -/
noncomputable def structureTreeVertexSet (E : Set (V → ZMod 2)) : Set (E → ZMod 2) :=
  Set.range (structureSrc E) ∪ Set.range (structureTgt E)
/-- Definitional unfolding of `TreeSet.structureTreeVertexSet`. -/
lemma structureTreeVertexSet_def (E : Set (V → ZMod 2)) :
    structureTreeVertexSet E = Set.range (structureSrc E) ∪ Set.range (structureTgt E) := rfl
lemma structureSrc_mem_structureTreeVertexSet (E : Set (V → ZMod 2)) (e : E) :
    structureSrc E e ∈ structureTreeVertexSet E := Or.inl ⟨e, rfl⟩
lemma structureTgt_mem_structureTreeVertexSet (E : Set (V → ZMod 2)) (e : E) :
    structureTgt E e ∈ structureTreeVertexSet E := Or.inr ⟨e, rfl⟩

/-- The Dicks–Dunwoody structure multigraph `structureTree E : Graph (E → ZMod 2) E`, with vertex
set `structureTreeVertexSet E`, edge set `Set.univ`, and each edge `e : E` linking
`structureSrc E e` and `structureTgt E e`. -/
noncomputable def structureTree (E : Set (V → ZMod 2)) : Graph (E → ZMod 2) E where
  vertexSet := structureTreeVertexSet E
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = s(structureSrc E e, structureTgt E e)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rw [Sym2.eq_iff] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      simp [h2a, h2b]
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨structureSrc E e, structureTgt E e, rfl⟩, fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink e x y h := (Sym2.eq_iff.mp h).elim
    (fun ⟨h1, _⟩ ↦ h1 ▸ structureSrc_mem_structureTreeVertexSet E e)
    fun ⟨h1, _⟩ ↦ h1 ▸ structureTgt_mem_structureTreeVertexSet E e

@[grind =] lemma vertexSet_structureTree (E : Set (V → ZMod 2)) :
    V(structureTree E) = structureTreeVertexSet E := rfl
@[grind =] lemma edgeSet_structureTree (E : Set (V → ZMod 2)) :
    E(structureTree E) = Set.univ := rfl
@[simp, grind =] lemma structureTree_isLink_iff (E : Set (V → ZMod 2)) (e : E)
    (x y : E → ZMod 2) :
    (structureTree E).IsLink e x y ↔ s(x, y) = s(structureSrc E e, structureTgt E e) := Iff.rfl
lemma structureTree_isLink_endpoints (E : Set (V → ZMod 2)) (e : E) :
    (structureTree E).IsLink e (structureSrc E e) (structureTgt E e) := rfl

/-- In `structureTree E` over a tree set `E`, at most one edge links any pair of vertices. -/
theorem structureTree_isLink_unique {E : Set (V → ZMod 2)} (hE : IsTreeSet E) {e₁ e₂ : E}
    {x y : E → ZMod 2} (h₁ : (structureTree E).IsLink e₁ x y)
    (h₂ : (structureTree E).IsLink e₂ x y) : e₁ = e₂ := by
  have h12 := Sym2.eq_iff.mp (((structureTree_isLink_iff E e₁ x y).mp h₁).symm.trans
    ((structureTree_isLink_iff E e₂ x y).mp h₂))
  by_contra hne
  rcases h12 with ⟨hsrc, htgt⟩ | ⟨h1, h2⟩
  · have he₁ := congr_fun htgt e₁
    rw [structureTgt_self, structureTgt_apply_of_ne E hne, ← congr_fun hsrc e₁,
      hE.structureSrc_self] at he₁; exact absurd he₁ (by decide)
  · have he₁ := congr_fun h2 e₁
    rw [structureTgt_self, ← structureTgt_apply_of_ne E hne, ← congr_fun h1 e₁,
      hE.structureSrc_self] at he₁; exact absurd he₁ (by decide)

/-- For any tree set `E`, `structureTree E` is loopless. -/
theorem IsTreeSet.loopless_structureTree {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    (structureTree E).Loopless where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, structureTree_isLink_iff, Sym2.eq_iff] at h
    exact h.elim (fun ⟨h1, h2⟩ ↦ hE.structureSrc_ne_structureTgt e (h1.symm.trans h2))
      fun ⟨h1, h2⟩ ↦ hE.structureSrc_ne_structureTgt e (h2.symm.trans h1)

/-- For any tree set `E`, `structureTree E` is a simple multigraph. -/
theorem IsTreeSet.simple_structureTree {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    (structureTree E).Simple where
  toLoopless := hE.loopless_structureTree
  eq_of_isLink _ _ _ _ he hf := structureTree_isLink_unique hE he hf

private lemma structureTree_isLink_add_eq {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {e : E} {x y : E → ZMod 2} (h : (structureTree E).IsLink e x y) (f : E) :
    x f + y f = @ite _ (f = e) (Classical.propDecidable _) 1 0 := by
  rw [structureTree_isLink_iff, Sym2.eq_iff] at h; by_cases hfe : f = e
  · subst hfe; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hE.structureSrc_self f]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [structureTgt_apply_of_ne E hfe] <;>
      rcases zmod_two_eq_zero_or_one (structureSrc E e f) with hs | hs <;>
      simp [hfe, hs, add_self_zmod_two]

private lemma nodup_countP_eq_one {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.Nodup → a ∈ l → p a = true →
      (∀ b ∈ l, p b = true → b = a) → l.countP p = 1
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, a, hnd, ha, hpa, huniq => by
    rw [List.nodup_cons] at hnd; rw [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | haxs
    · simp only [hpa, ↓reduceIte, Nat.add_eq_right, List.countP_eq_zero]
      exact fun b hb hpb ↦ hnd.1 (huniq b (List.mem_cons_of_mem _ hb) (by simpa using hpb) ▸ hb)
    · have hpx : p x = false := Bool.eq_false_iff.mpr fun hpx ↦
        hnd.1 ((huniq x List.mem_cons_self hpx) ▸ haxs)
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      exact nodup_countP_eq_one hnd.2 haxs hpa fun b hb hpb ↦
        huniq b (List.mem_cons_of_mem _ hb) hpb

private lemma structureTree_walk_add_eq {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {x y : E → ZMod 2} (p : (structureTree E).Walk x y) (f : E) : x f + y f =
      ((p.edges.countP (fun g ↦ @decide (g = f) (Classical.propDecidable _)) : ℕ) : ZMod 2) := by
  induction p with
  | nil => simp [add_self_zmod_two]
  | @cons x z y e h p ih =>
    rw [show x f + y f = (x f + z f) + (z f + y f) by
      rw [add_assoc, ← add_assoc (z f), add_self_zmod_two, zero_add],
      structureTree_isLink_add_eq hE h f, ih, Graph.Walk.edges_cons, List.countP_cons]
    by_cases hfe : f = e <;> simp [hfe, Ne.symm, add_comm]

/-- `structureTree E` is acyclic (a forest) for every tree set `E`, proved via the mod-`2`
parity of edge occurrences along closed trails. -/
theorem IsTreeSet.isForest_structureTree {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    (structureTree E).IsForest := by
  rw [Graph.isForest_def]; intro x c hc; cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ z _ f h p =>
    have hadd := structureTree_walk_add_eq hE (Graph.Walk.cons f h p) f
    rw [add_self_zmod_two, nodup_countP_eq_one ((Graph.Walk.isTrail_def _).mp hc.isTrail)
      (by rw [Graph.Walk.edges_cons]; exact List.mem_cons_self) (by simp)
      fun b _ hb ↦ by simpa using hb, Nat.cast_one] at hadd
    exact absurd hadd (by decide)

private noncomputable def cutSrc (E : Set (V → ZMod 2)) (u : V → ZMod 2) : E → ZMod 2 :=
  fun f ↦ @ite _ (CutLt u f.1 ∨ CutLt (cutCompl u) f.1) (Classical.propDecidable _) 1 0

private lemma cutSrc_cutCompl (E : Set (V → ZMod 2)) (u : V → ZMod 2) :
    cutSrc E (cutCompl u) = cutSrc E u := by
  ext f; dsimp only [cutSrc]; rw [cutCompl_cutCompl, or_comm]

private lemma cutSrc_eq_one_iff {E : Set (V → ZMod 2)} {u : V → ZMod 2} {f : E} :
    cutSrc E u f = 1 ↔ CutLt u f.1 ∨ CutLt (cutCompl u) f.1 := by
  dsimp only [cutSrc]; by_cases h : CutLt u f.1 ∨ CutLt (cutCompl u) f.1 <;> simp [h]

private lemma cutSrc_eq_zero_iff {E : Set (V → ZMod 2)} {u : V → ZMod 2} {f : E} :
    cutSrc E u f = 0 ↔ ¬ (CutLt u f.1 ∨ CutLt (cutCompl u) f.1) := by
  dsimp only [cutSrc]; by_cases h : CutLt u f.1 ∨ CutLt (cutCompl u) f.1 <;> simp [h]

/-- Every `structureSrc E e` in a tree set `E` is almost equal to every principal orientation
`principal E u`. -/
theorem IsTreeSet.almostEq_structureSrc_principal {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (e : E) (u : V) : AlmostEq (structureSrc E e) (principal E u) := by
  have hcase0 : ∀ {a : V → ZMod 2}, a ∈ TreeSet.symmClosure E → a u = 0 →
      AlmostEq (cutSrc E a) (principal E u) := fun {a} ha hau ↦ by
    obtain ⟨v0, hv0⟩ := cutSupport_nonempty_iff.mpr
      (not_isConstantCut_iff.mp (hE.symmClosure.not_isConstantCut ha)).1
    rw [mem_cutSupport_iff] at hv0
    refine ((hE.finite_sep u v0).union
      ((Set.finite_singleton (cutCompl a)).preimage Subtype.val_injective.injOn)).subset
      fun f (hf : cutSrc E a f ≠ f.1 u) ↦ ?_
    rcases zmod_two_eq_zero_or_one (f.1 u) with hfu | hfu
    · rcases cutSrc_eq_one_iff.mp
          (zmod_two_ne_zero_iff.mp (by rw [hfu] at hf; exact hf)) with hlt | hlt
      · exact Or.inl (by simp [hfu, cutLe_iff_forall.mp hlt.cutLe v0 hv0])
      · exact absurd (cutLe_iff_forall.mp hlt.cutLe u (by simp [hau])) (by simp [hfu])
    · obtain ⟨hn1, hn2⟩ := not_or.mp (cutSrc_eq_zero_iff.mp
        (zmod_two_ne_one_iff.mp (by rw [hfu] at hf; exact hf)))
      rcases (hE.symmClosure.isNested ha (subset_symmClosure E f.2)).six_cases with
        heq | heq | hlt | hlt | hlt | hlt
      · rw [heq, hfu] at hau; exact absurd hau (by decide)
      · exact Or.inr (cutCompl_eq_iff.mpr heq).symm
      · exact False.elim (hn1 hlt)
      · exact absurd (cutLe_iff_forall.mp hlt.cutLe u hfu) (by simp [hau])
      · exact False.elim (hn2 hlt)
      · exact Or.inl (by simp [hfu, one_sub_eq_one_iff.mp (cutLe_iff_forall.mp hlt.cutLe v0 hv0)])
  rcases zmod_two_eq_zero_or_one (e.1 u) with heu | heu
  · exact hcase0 (subset_symmClosure E e.2) heu
  · rw [show structureSrc E e = cutSrc E (cutCompl e.1) from (cutSrc_cutCompl E e.1).symm]
    exact hcase0 (isUndirected_symmClosure E e.1 (subset_symmClosure E e.2)) (by simp [heu])

private lemma cutSrc_self_eq_zero {E : Set (V → ZMod 2)} {u : V → ZMod 2}
    (hu : ¬ IsConstantCut u) (f : E) (hfu : f.1 = u) : cutSrc E u f = 0 := by
  rw [← hfu]; exact cutSrc_eq_zero_iff.mpr
    (not_or.mpr ⟨not_cutLt_self f.1, not_cutLt_cutCompl_self (hfu ▸ hu)⟩)

private lemma finite_diff_cutSrc {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {u v : V → ZMod 2} (hu : u ∈ symmClosure E) (hv : v ∈ symmClosure E) :
    {f : E | cutSrc E u f ≠ cutSrc E v f}.Finite := by
  obtain ⟨x₀, _, _⟩ := not_isConstantCut_iff_exists_ne.mp (hE.symmClosure.not_isConstantCut hu)
  have halm : ∀ w ∈ symmClosure E, AlmostEq (cutSrc E w) (principal E x₀) := fun w hw ↦
    (mem_symmClosure_iff.mp hw).elim (fun hwE ↦ hE.almostEq_structureSrc_principal ⟨w, hwE⟩ x₀)
      fun hcwE ↦ cutSrc_cutCompl E w ▸ hE.almostEq_structureSrc_principal ⟨cutCompl w, hcwE⟩ x₀
  exact (halm u hu).trans (halm v hv).symm

private lemma cutSrc_eq_of_cutLt_mem_diff {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {u v : V → ZMod 2} (hu : u ∈ symmClosure E) (hv : v ∈ symmClosure E) (huv : CutLt u v)
    {g : E} (hg : cutSrc E u g ≠ cutSrc E v g) :
    (cutSrc E u g = 1 ∧ cutSrc E v g = 0 ∧ CutLt u g.1 ∧ CutLe g.1 v) ∨
      (cutSrc E u g = 0 ∧ cutSrc E v g = 1 ∧ CutLt (cutCompl v) g.1 ∧
        (CutLe g.1 u ∨ CutLe g.1 (cutCompl u))) := by
  have hnc_u := hE.symmClosure.not_isConstantCut hu
  rcases zmod_two_eq_zero_or_one (cutSrc E u g) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (cutSrc E v g) with h2 | h2
  · exact False.elim (hg (h1.trans h2.symm))
  · refine Or.inr ⟨h1, h2, (cutSrc_eq_one_iff.mp h2).elim (fun hlt ↦
      False.elim (hg (by rw [cutSrc_eq_one_iff.mpr (Or.inl (huv.trans hlt)), h2]))) id, ?_⟩
    obtain ⟨hn1, hn2⟩ := not_or.mp (cutSrc_eq_zero_iff.mp h1)
    rcases (hE.symmClosure.isNested hu (subset_symmClosure E g.2)).six_cases with
      heq | heq | hlt | hlt | hlt | hlt
    · exact Or.inl (heq ▸ cutLe_self g.1)
    · exact Or.inr ((cutCompl_eq_iff.mpr heq).symm ▸ cutLe_self g.1)
    · exact False.elim (hn1 hlt)
    · exact Or.inl hlt.cutLe
    · exact False.elim (hn2 hlt)
    · exact Or.inr (by simpa only [cutCompl_cutCompl] using hlt.cutLe.cutCompl)
  · refine Or.inl ⟨h1, h2, (cutSrc_eq_one_iff.mp h1).elim id fun hlt ↦
      False.elim (hg (by rw [h1, cutSrc_eq_one_iff.mpr (Or.inr (huv.cutCompl.trans hlt))])), ?_⟩
    obtain ⟨hn1, hn2⟩ := not_or.mp (cutSrc_eq_zero_iff.mp h2)
    rcases (hE.symmClosure.isNested hv (subset_symmClosure E g.2)).six_cases with
      heq | heq | hlt | hlt | hlt | hlt
    · exact heq ▸ cutLe_self g.1
    · have hcv : cutCompl v = g.1 := cutCompl_eq_iff.mpr heq
      rcases cutSrc_eq_one_iff.mp h1 with h | h
      · exact False.elim
          (not_cutLe_cutCompl_self' hnc_u ((hcv.symm ▸ h.cutLe).trans huv.cutLe.cutCompl))
      · exact False.elim (((hcv ▸ huv.cutCompl).trans h).irrefl)
    · exact False.elim (hn1 hlt)
    · exact hlt.cutLe
    · exact False.elim (hn2 hlt)
    · have hlt' : CutLt g.1 (cutCompl v) := cutLt_cutCompl_symm hlt
      have hlt1 : CutLt u (cutCompl v) := (cutSrc_eq_one_iff.mp h1).elim (fun h ↦ h.trans hlt')
        fun h ↦ False.elim (((huv.cutCompl.trans h).trans hlt').irrefl)
      exact False.elim (not_cutLe_cutCompl_self' hnc_u (hlt1.cutLe.trans huv.cutLe.cutCompl))
  · exact False.elim (hg (h1.trans h2.symm))

private lemma diff_cutSrc_subset_left {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {u v w : V → ZMod 2} (hu : u ∈ symmClosure E) (hv : v ∈ symmClosure E)
    (hw : w ∈ symmClosure E) (huv : CutLt u v) (hvw : CutLt v w) :
    {g : E | cutSrc E u g ≠ cutSrc E v g} ⊆ {g : E | cutSrc E u g ≠ cutSrc E w g} := by
  have hnc_w := hE.symmClosure.not_isConstantCut hw; intro g hg h_uw
  rcases cutSrc_eq_of_cutLt_mem_diff hE hu hv huv hg with ⟨hu1, -, -, hgv⟩ | ⟨hu0, -, hvg, -⟩
  · have hw1 : cutSrc E w g = 1 := h_uw ▸ hu1
    have hgw : CutLt g.1 w := ⟨hgv.trans hvw.cutLe, fun heq ↦ by
      rw [cutSrc_self_eq_zero (E := E) hnc_w g heq] at hw1; exact absurd hw1 (by decide)⟩
    rcases cutSrc_eq_one_iff.mp hw1 with hwg | hcwg
    · exact hgw.asymm hwg
    · exact not_cutCompl_cutLe_self' hnc_w (hcwg.cutLe.trans hgw.cutLe)
  · have hw0 : cutSrc E w g = 0 := h_uw ▸ hu0
    rw [cutSrc_eq_one_iff.mpr (Or.inr (hvw.cutCompl.trans hvg))] at hw0
    exact absurd hw0 (by decide)

private lemma diff_cutSrc_subset_right {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {u v w : V → ZMod 2} (hu : u ∈ symmClosure E) (hv : v ∈ symmClosure E)
    (hw : w ∈ symmClosure E) (huv : CutLt u v) (hvw : CutLt v w) :
    {g : E | cutSrc E v g ≠ cutSrc E w g} ⊆ {g : E | cutSrc E u g ≠ cutSrc E w g} := by
  simpa only [cutSrc_cutCompl, ne_comm] using diff_cutSrc_subset_left hE
    (isUndirected_symmClosure E w hw) (isUndirected_symmClosure E v hv)
    (isUndirected_symmClosure E u hu) hvw.cutCompl huv.cutCompl

private lemma cutSrc_mem_vertexSet {E : Set (V → ZMod 2)} {w : V → ZMod 2}
    (hw : w ∈ symmClosure E) : cutSrc E w ∈ V(structureTree E) :=
  (mem_symmClosure_iff.mp hw).elim (fun hwE ↦ structureSrc_mem_structureTreeVertexSet E ⟨w, hwE⟩)
    fun hcwE ↦ cutSrc_cutCompl E w ▸ structureSrc_mem_structureTreeVertexSet E ⟨cutCompl w, hcwE⟩

private def diffCutSet (E : Set (V → ZMod 2)) (u v : V → ZMod 2) : Set E :=
  {g : E | cutSrc E u g ≠ cutSrc E v g}

private def midDiffCutSet (E : Set (V → ZMod 2)) (u v : V → ZMod 2) : Set E :=
  {g : E | cutSrc E u g ≠ cutSrc E v g ∧ g.1 ≠ u ∧ g.1 ≠ v ∧ g.1 ≠ cutCompl u ∧ g.1 ≠ cutCompl v}

private lemma ne_left_and_ne_cutCompl_right_of_mem_diffCutSet {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) {a b : V → ZMod 2} (ha : a ∈ symmClosure E) (hb : b ∈ symmClosure E)
    (hab : CutLt a b) {g : E} (hg : g ∈ diffCutSet E a b) : g.1 ≠ a ∧ g.1 ≠ cutCompl b := by
  refine ⟨fun hga ↦ hg ((cutSrc_self_eq_zero (hE.symmClosure.not_isConstantCut ha) g hga).trans ?_),
    fun hcb ↦ hg (Eq.symm ?_)⟩
  · refine (cutSrc_eq_zero_iff.mpr <| not_or.mpr ⟨hga ▸ hab.asymm, fun hcba ↦
      not_cutCompl_cutLe_self' (hE.symmClosure.not_isConstantCut hb)
        (hcba.cutLe.trans (hga ▸ hab.cutLe))⟩).symm
  · have h0 : cutSrc E b g = 0 := by
      rw [← cutSrc_cutCompl E b]
      exact cutSrc_self_eq_zero
        (isConstantCut_cutCompl_iff.not.mpr (hE.symmClosure.not_isConstantCut hb)) g hcb
    refine h0.trans (cutSrc_eq_zero_iff.mpr <| not_or.mpr ⟨fun hacb ↦ ?_, fun hcacb ↦ ?_⟩).symm
    · refine hE.symmClosure.not_isConstantCut ha (Or.inl (funext fun x ↦ ?_))
      have hle1 := cutLe_iff_forall.mp hab.cutLe x
      have hle2 := cutLe_iff_forall.mp (hcb ▸ hacb.cutLe) x
      rcases zmod_two_eq_zero_or_one (a x) with hx | hx
      · exact hx
      · rw [hx] at hle1 hle2
        rcases zmod_two_eq_zero_or_one (b x) with hb0 | hb1 <;> simp [*] at hle1 hle2
    · have h' := (hcb ▸ hcacb).cutCompl; rw [cutCompl_cutCompl, cutCompl_cutCompl] at h'
      exact hab.asymm h'

private lemma reachable_cutSrc_step {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {a b : V → ZMod 2} (ha : a ∈ symmClosure E) (hb : b ∈ symmClosure E) (hab : CutLt a b)
    (ih₁ : ∀ x y : V → ZMod 2, x ∈ symmClosure E → y ∈ symmClosure E →
      (diffCutSet E x y).ncard < (diffCutSet E a b).ncard →
      (structureTree E).Reachable (cutSrc E x) (cutSrc E y))
    (ih₂ : ∀ x y : V → ZMod 2, x ∈ symmClosure E → y ∈ symmClosure E →
      (diffCutSet E x y).ncard = (diffCutSet E a b).ncard →
      (midDiffCutSet E x y).ncard < (midDiffCutSet E a b).ncard →
      (structureTree E).Reachable (cutSrc E x) (cutSrc E y)) :
    (structureTree E).Reachable (cutSrc E a) (cutSrc E b) := by
  classical
  by_cases hex_mid : (midDiffCutSet E a b).Nonempty
  · obtain ⟨g, hgD, hga, hgb, hg_ca, hg_cb⟩ := hex_mid
    have hg_cases : (CutLt a g.1 ∧ CutLt g.1 b) ∨
        (CutLt a (cutCompl g.1) ∧ CutLt (cutCompl g.1) b) := by
      rcases cutSrc_eq_of_cutLt_mem_diff hE ha hb hab hgD with
        ⟨-, -, hag, hgb_le⟩ | ⟨-, -, hcbg, hga' | hg_ca_le⟩
      · exact Or.inl ⟨hag, ⟨hgb_le, hgb⟩⟩
      · exact absurd ((hcbg.cutLe.trans hga').trans hab.cutLe)
          (not_cutCompl_cutLe_self' (hE.symmClosure.not_isConstantCut hb))
      · exact Or.inr ⟨cutLt_cutCompl_symm ⟨hg_ca_le, hg_ca⟩, cutCompl_cutLt_symm hcbg⟩
    have hleft : ∀ {u v : V → ZMod 2} (hu : u ∈ symmClosure E) (hv : v ∈ symmClosure E)
        (huv : CutLt u v), (diffCutSet E u v).ncard = (diffCutSet E a b).ncard →
        (midDiffCutSet E u v).ncard = (midDiffCutSet E a b).ncard →
        g ∈ midDiffCutSet E u v →
        (CutLt u g.1 ∧ CutLt g.1 v) ∨ (CutLt u (cutCompl g.1) ∧ CutLt (cutCompl g.1) v) →
        (structureTree E).Reachable (cutSrc E u) (cutSrc E g.1) := by
      intro u v hu hv huv hnc1 hnc2 hgM huv_g
      have hg_symm : g.1 ∈ symmClosure E := subset_symmClosure E g.2
      have hsub : diffCutSet E u g.1 ⊆ diffCutSet E u v := huv_g.elim
        (fun ⟨hug, hgv⟩ ↦ diff_cutSrc_subset_left hE hu hg_symm hv hug hgv)
        fun ⟨hu_cg, hcg_v⟩ ↦ by
          rw [show diffCutSet E u g.1 = diffCutSet E u (cutCompl g.1) by
            simp only [diffCutSet, cutSrc_cutCompl]]
          exact diff_cutSrc_subset_left hE hu
            (isUndirected_symmClosure E g.1 hg_symm) hv hu_cg hcg_v
      by_cases hw : ∃ f ∈ diffCutSet E u v, cutSrc E u f = cutSrc E g.1 f
      · obtain ⟨f1, hf1D, hux⟩ := hw
        exact ih₁ u g.1 hu hg_symm (hnc1 ▸ Set.ncard_lt_ncard
          ⟨hsub, Set.not_subset.mpr ⟨f1, hf1D, fun hm ↦ hm hux⟩⟩ (finite_diff_cutSrc hE hu hv))
      · push Not at hw
        have hgv_eq : cutSrc E g.1 = cutSrc E v := funext fun f ↦
          if hfD : f ∈ diffCutSet E u v then eq_of_ne_of_ne_zmod_two (hw f hfD) hfD
          else (Classical.not_not.mp fun h ↦ hfD (hsub h)).symm.trans (Classical.not_not.mp hfD)
        refine ih₂ u g.1 hu hg_symm
          ((congr_arg Set.ncard (Set.ext fun f ↦
            by simp only [diffCutSet, Set.mem_ofPred_eq, hgv_eq])).trans hnc1)
          (hnc2 ▸ Set.ncard_lt_ncard ⟨fun f ⟨hfD, hfu, _, hfcu, _⟩ ↦ ?_,
            Set.not_subset.mpr ⟨g, hgM, fun hm ↦ hm.2.2.1 rfl⟩⟩
            ((finite_diff_cutSrc hE hu hv).subset fun _ h ↦ h.1))
        have hfD' : f ∈ diffCutSet E u v := by
          simpa only [diffCutSet, Set.mem_ofPred_eq, hgv_eq] using hfD
        refine ⟨hfD', hfu, fun hfv ↦ ?_, hfcu,
          (ne_left_and_ne_cutCompl_right_of_mem_diffCutSet hE hu hv huv hfD').2⟩
        have h1 : cutSrc E g.1 f = 1 := huv_g.elim
          (fun h ↦ cutSrc_eq_one_iff.mpr (Or.inl (hfv ▸ h.2)))
          (fun h ↦ cutSrc_eq_one_iff.mpr (Or.inr (hfv ▸ h.2)))
        rw [hgv_eq, cutSrc_self_eq_zero (E := E) (hE.symmClosure.not_isConstantCut hv) f hfv] at h1
        exact absurd h1 (by decide)
    have hdsym : diffCutSet E (cutCompl b) (cutCompl a) = diffCutSet E a b :=
      Set.ext fun _ ↦ by simp only [diffCutSet, Set.mem_ofPred_eq, cutSrc_cutCompl, ne_comm]
    have hmsym : midDiffCutSet E (cutCompl b) (cutCompl a) = midDiffCutSet E a b :=
      Set.ext fun _ ↦ by
        simp only [midDiffCutSet, Set.mem_ofPred_eq, cutSrc_cutCompl, cutCompl_cutCompl, ne_comm]
        tauto
    have hxb := hleft (isUndirected_symmClosure E b hb) (isUndirected_symmClosure E a ha)
      hab.cutCompl (congr_arg Set.ncard hdsym) (congr_arg Set.ncard hmsym) (hmsym.symm ▸ ⟨hgD,
        hga, hgb, hg_ca, hg_cb⟩) (hg_cases.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2.cutCompl, h1.cutCompl⟩)
        fun ⟨h1, h2⟩ ↦ Or.inl ⟨by simpa [cutCompl_cutCompl] using h2.cutCompl,
          by simpa [cutCompl_cutCompl] using h1.cutCompl⟩)
    rw [cutSrc_cutCompl] at hxb
    exact (hleft ha hb hab rfl rfl ⟨hgD, hga, hgb, hg_ca, hg_cb⟩ hg_cases).trans hxb.symm
  · rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hex_mid
    have hex_mid' : ∀ g ∈ diffCutSet E a b, g.1 ≠ b → g.1 = cutCompl a := fun g hg hgb ↦ by
      obtain ⟨hga, hgcb⟩ := ne_left_and_ne_cutCompl_right_of_mem_diffCutSet hE ha hb hab hg
      exact Classical.not_not.mp fun hgca ↦ hex_mid g ⟨hg, hga, hgb, hgca, hgcb⟩
    let w : E → ZMod 2 := @dite _ (b ∈ E) (Classical.propDecidable _)
      (fun hbE ↦ structureTgt E ⟨b, hbE⟩) (fun _ ↦ cutSrc E b)
    have hwb_reach : (structureTree E).Reachable w (cutSrc E b) := by
      dsimp only [w]; split_ifs with hbE
      · exact (structureTree_isLink_endpoints E ⟨b, hbE⟩).reachable.symm
      · exact Graph.Reachable.refl (cutSrc_mem_vertexSet hb)
    have haw_ne : ∀ g : E, cutSrc E a g ≠ w g → g.1 = cutCompl a := fun g hne ↦ by
      dsimp only [w] at hne; split_ifs at hne with hbE
      · by_cases hgeb : g = ⟨b, hbE⟩
        · subst hgeb; rw [structureTgt_self, cutSrc_eq_one_iff.mpr (Or.inl hab)] at hne
          exact absurd rfl hne
        · rw [structureTgt_apply_of_ne E hgeb] at hne
          exact hex_mid' g hne fun hgb ↦ hgeb (Subtype.ext hgb)
      · exact hex_mid' g hne fun hgb ↦ hbE (hgb ▸ g.2)
    by_cases hcaE : ∃ hcaE : cutCompl a ∈ E, cutSrc E a ⟨cutCompl a, hcaE⟩ ≠ w ⟨cutCompl a, hcaE⟩
    · obtain ⟨hcaE', hca_diff⟩ := hcaE; let eca : E := ⟨cutCompl a, hcaE'⟩
      have hsrc_ca : structureSrc E eca = cutSrc E a := cutSrc_cutCompl E a
      have hw_eq : w = structureTgt E eca := by
        ext g; by_cases hgca : g = eca
        · subst hgca; rw [structureTgt_self]
          exact zmod_two_ne_zero_iff.mp fun h0 ↦
            hca_diff ((hsrc_ca ▸ hE.structureSrc_self eca).trans h0.symm)
        · rw [structureTgt_apply_of_ne E hgca, hsrc_ca]; by_contra hne
          exact hgca (Subtype.ext (haw_ne g (Ne.symm hne)))
      rw [← hsrc_ca]
      exact (structureTree_isLink_endpoints E eca).reachable.trans (hw_eq ▸ hwb_reach)
    · have haw_eq : cutSrc E a = w := by
        ext g; by_contra hne; have hgca := haw_ne g hne
        have hg_eq : (⟨cutCompl a, hgca ▸ g.2⟩ : E) = g := Subtype.ext hgca.symm
        exact hcaE ⟨hgca ▸ g.2, by rw [hg_eq]; exact hne⟩
      rw [haw_eq]; exact hwb_reach

private lemma reachable_cutSrc {E : Set (V → ZMod 2)} (hE : IsTreeSet E) :
    ∀ (n₁ n₂ : ℕ) {u v : V → ZMod 2}, u ∈ symmClosure E → v ∈ symmClosure E →
      (diffCutSet E u v).ncard ≤ n₁ → (midDiffCutSet E u v).ncard ≤ n₂ →
      (structureTree E).Reachable (cutSrc E u) (cutSrc E v) := by
  intro n₁; induction n₁ using Nat.strong_induction_on with | ind n₁ ih₁ =>
  intro n₂; induction n₂ using Nat.strong_induction_on with | ind n₂ ih₂ =>
  intro u v hu hv hn₁ hn₂
  have hstep : ∀ {u' v' : V → ZMod 2}, u' ∈ symmClosure E → v' ∈ symmClosure E →
      CutLt u' v' → (diffCutSet E u' v').ncard ≤ n₁ → (midDiffCutSet E u' v').ncard ≤ n₂ →
      (structureTree E).Reachable (cutSrc E u') (cutSrc E v') := fun hu' hv' hlt' hn₁' hn₂' ↦
    reachable_cutSrc_step hE hu' hv' hlt'
      (fun x y hx hy hlt1 ↦ ih₁ _ (lt_of_lt_of_le hlt1 hn₁') _ hx hy le_rfl le_rfl)
      (fun x y hx hy heq1 hlt2 ↦ ih₂ _ (lt_of_lt_of_le hlt2 hn₂') hx hy (heq1.trans_le hn₁') le_rfl)
  have hdsym : diffCutSet E v u = diffCutSet E u v := Set.ext fun _ ↦ ne_comm
  have hdl : diffCutSet E (cutCompl u) v = diffCutSet E u v := by simp [diffCutSet, cutSrc_cutCompl]
  have hdr : diffCutSet E u (cutCompl v) = diffCutSet E u v := by simp [diffCutSet, cutSrc_cutCompl]
  have hmsym : midDiffCutSet E v u = midDiffCutSet E u v :=
    Set.ext fun _ ↦ by simp only [midDiffCutSet, Set.mem_ofPred_eq, ne_comm]; tauto
  have hml : midDiffCutSet E (cutCompl u) v = midDiffCutSet E u v := Set.ext fun _ ↦ by
    simp only [midDiffCutSet, Set.mem_ofPred_eq, cutSrc_cutCompl, cutCompl_cutCompl]; tauto
  have hmr : midDiffCutSet E u (cutCompl v) = midDiffCutSet E u v := Set.ext fun _ ↦ by
    simp only [midDiffCutSet, Set.mem_ofPred_eq, cutSrc_cutCompl, cutCompl_cutCompl]; tauto
  rcases (hE.symmClosure.isNested hu hv).six_cases with heq | heq | hlt | hlt | hlt | hlt
  · rw [heq]; exact Graph.Reachable.refl (cutSrc_mem_vertexSet hv)
  · rw [heq, cutSrc_cutCompl]; exact Graph.Reachable.refl (cutSrc_mem_vertexSet hv)
  · exact hstep hu hv hlt hn₁ hn₂
  · exact (hstep hv hu hlt (hdsym ▸ hn₁) (hmsym ▸ hn₂)).symm
  · rw [← cutSrc_cutCompl E u]
    exact hstep (isUndirected_symmClosure E u hu) hv hlt (hdl ▸ hn₁) (hml ▸ hn₂)
  · rw [← cutSrc_cutCompl E v]
    exact hstep hu (isUndirected_symmClosure E v hv) hlt (hdr ▸ hn₁) (hmr ▸ hn₂)

/-- For every nonempty tree set `E`, `structureTree E` is connected. -/
theorem IsTreeSet.connected_structureTree {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hne : E.Nonempty) : (structureTree E).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨a₀, ha₀⟩ := hne; let e₀ : E := ⟨a₀, ha₀⟩
  have hreach : ∀ x ∈ V(structureTree E), (structureTree E).Reachable (structureSrc E e₀) x := by
    rintro x (⟨e, rfl⟩ | ⟨e, rfl⟩)
    · exact reachable_cutSrc hE _ _ (subset_symmClosure E e₀.2) (subset_symmClosure E e.2)
        le_rfl le_rfl
    · exact (reachable_cutSrc hE _ _ (subset_symmClosure E e₀.2) (subset_symmClosure E e.2)
        le_rfl le_rfl).trans (structureTree_isLink_endpoints E e).reachable
  exact ⟨⟨structureSrc E e₀, structureSrc_mem_structureTreeVertexSet E e₀⟩,
    fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩

/-- **Structure Tree Theorem**: for every nonempty Dicks–Dunwoody tree set `E`, `structureTree E`
is a multigraph tree (`Graph.IsTree`). -/
theorem IsTreeSet.isTree_structureTree {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hne : E.Nonempty) : (structureTree E).IsTree :=
  (Graph.isTree_def _).mpr ⟨hE.connected_structureTree hne, hE.isForest_structureTree⟩

end StructureTreeGraph

/-! ### 2. Canonical Bijection `V(structureTree E) ≃ Vertex (symmClosure E)` -/

section OrientedVertexEquiv
variable {V : Type*}

lemma cutCompl_mem_of_notMem_symmClosure {E : Set (V → ZMod 2)} {a : V → ZMod 2}
    (ha : a ∈ symmClosure E) (hna : a ∉ E) : cutCompl a ∈ E :=
  (mem_symmClosure_iff.mp ha).resolve_left hna

/-- Canonical extension of an orientation `x : E → ZMod 2` on a cut set `E` to its symmetric
closure `symmClosure E`, defined by `x(cutCompl e) = 1 - x(e)` outside `E`. -/
noncomputable def extendOrientation {E : Set (V → ZMod 2)}
    (x : E → ZMod 2) (a : symmClosure E) : ZMod 2 :=
  @dite _ (a.1 ∈ E) (Classical.propDecidable _) (fun ha ↦ x ⟨a.1, ha⟩)
    (fun hna ↦ 1 - x ⟨cutCompl a.1, cutCompl_mem_of_notMem_symmClosure a.2 hna⟩)

/-- Restriction of an orientation `y : symmClosure E → ZMod 2` to `E`. -/
def restrictOrientation {E : Set (V → ZMod 2)} (y : symmClosure E → ZMod 2) : E → ZMod 2 :=
  fun e ↦ y ⟨e.1, subset_symmClosure E e.2⟩

@[simp, grind =] lemma restrictOrientation_apply {E : Set (V → ZMod 2)}
    (y : symmClosure E → ZMod 2) (e : E) :
    restrictOrientation y e = y ⟨e.1, subset_symmClosure E e.2⟩ := rfl

@[simp, grind =] lemma extendOrientation_of_mem {E : Set (V → ZMod 2)}
    (x : E → ZMod 2) {a : V → ZMod 2} (ha : a ∈ E) :
    extendOrientation x ⟨a, subset_symmClosure E ha⟩ = x ⟨a, ha⟩ := by
  simp [extendOrientation, ha]

lemma extendOrientation_of_notMem {E : Set (V → ZMod 2)}
    (x : E → ZMod 2) {a : symmClosure E} (ha : a.1 ∉ E) :
    extendOrientation x a =
      1 - x ⟨cutCompl a.1, cutCompl_mem_of_notMem_symmClosure a.2 ha⟩ := by
  simp [extendOrientation, ha]

@[simp, grind =] lemma extendOrientation_cutCompl_of_mem {E : Set (V → ZMod 2)}
    (hori : IsOriented E) (x : E → ZMod 2) {a : V → ZMod 2} (ha : a ∈ E) :
    extendOrientation x
        ⟨cutCompl a, mem_symmClosure_iff.mpr (Or.inr (by rwa [cutCompl_cutCompl]))⟩ =
      1 - x ⟨a, ha⟩ := by
  have hnot : cutCompl a ∉ E := isOriented_iff_forall_cutCompl_notMem.mp hori a ha
  simp [extendOrientation, hnot]

@[simp, grind =] lemma restrictOrientation_extendOrientation {E : Set (V → ZMod 2)}
    (x : E → ZMod 2) :
    restrictOrientation (extendOrientation x) = x := by ext e; simp

lemma extendOrientation_restrictOrientation {E : Set (V → ZMod 2)}
    {y : symmClosure E → ZMod 2} (hy : RespectsNesting (symmClosure E) y) :
    extendOrientation (restrictOrientation y) = y := by
  ext ⟨a, ha⟩; by_cases haE : a ∈ E
  · simp [haE]
  · have hca : cutCompl a ∈ E := cutCompl_mem_of_notMem_symmClosure ha haE
    simp only [extendOrientation, haE, ↓reduceDIte, restrictOrientation_apply]
    have hc := hy.2 ⟨cutCompl a, subset_symmClosure E hca⟩
      (by simpa only [cutCompl_cutCompl] using ha)
    rw [show (⟨cutCompl (cutCompl a), by simpa only [cutCompl_cutCompl] using ha⟩ : symmClosure E) =
      ⟨a, ha⟩ from Subtype.ext (cutCompl_cutCompl a)] at hc
    rcases zmod_two_eq_zero_or_one (y ⟨a, ha⟩) with h0 | h1 <;>
      rcases zmod_two_eq_zero_or_one (y ⟨cutCompl a, subset_symmClosure E hca⟩) with hc0 | hc1 <;>
      simp_all

private lemma extendOrientation_complement_law {E : Set (V → ZMod 2)} (hori : IsOriented E)
    (x : E → ZMod 2) (a : symmClosure E) (hc : cutCompl a.1 ∈ symmClosure E) :
    extendOrientation x ⟨cutCompl a.1, hc⟩ = 1 - extendOrientation x a := by
  by_cases haE : a.1 ∈ E
  · rw [extendOrientation_cutCompl_of_mem hori x haE, extendOrientation_of_mem x haE]
  · have hca : cutCompl a.1 ∈ E := cutCompl_mem_of_notMem_symmClosure a.2 haE
    rw [extendOrientation_of_mem x hca, extendOrientation_of_notMem x haE]
    rcases zmod_two_eq_zero_or_one (x ⟨cutCompl a.1, hca⟩) with h | h <;> simp [h]

lemma extendOrientation_almostEq_principal {E : Set (V → ZMod 2)}
    {x : E → ZMod 2} {u : V} (hx : AlmostEq x (principal E u)) :
    AlmostEq (extendOrientation x) (principal (symmClosure E) u) := by
  let ι₁ : E → symmClosure E := fun e ↦ ⟨e.1, subset_symmClosure E e.2⟩
  let ι₂ : E → symmClosure E := fun e ↦
    ⟨cutCompl e.1, mem_symmClosure_iff.mpr (Or.inr (by simpa only [cutCompl_cutCompl] using e.2))⟩
  refine ((hx.image ι₁).union (hx.image ι₂)).subset
    fun a (hne : extendOrientation x a ≠ a.1 u) ↦ ?_
  by_cases ha : a.1 ∈ E
  · exact Or.inl
      ⟨(⟨a.1, ha⟩ : E), fun heq ↦ hne ((extendOrientation_of_mem x ha).trans heq), rfl⟩
  · have hca : cutCompl a.1 ∈ E := cutCompl_mem_of_notMem_symmClosure a.2 ha
    refine Or.inr ⟨⟨cutCompl a.1, hca⟩, fun heq ↦ hne ?_, Subtype.ext (cutCompl_cutCompl a.1)⟩
    rw [extendOrientation_of_notMem x ha]
    have h1 : x ⟨cutCompl a.1, hca⟩ = 1 - a.1 u := by
      have heq' : x ⟨cutCompl a.1, hca⟩ = cutCompl a.1 u := heq; rwa [cutCompl_apply] at heq'
    rcases zmod_two_eq_zero_or_one (a.1 u) with h0 | h1' <;> simp_all

lemma extendOrientation_structureSrc_eq_one_iff {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (e : E) (a : symmClosure E) :
    extendOrientation (structureSrc E e) a = 1 ↔
      (a.1 ∈ E ∧ (CutLt e.1 a.1 ∨ CutLt (cutCompl e.1) a.1)) ∨
        (a.1 ∉ E ∧ (CutLe e.1 a.1 ∨ CutLe (cutCompl e.1) a.1)) := by
  by_cases haE : a.1 ∈ E
  · rw [show a = ⟨a.1, subset_symmClosure E haE⟩ from rfl,
      extendOrientation_of_mem _ haE, structureSrc_eq_one_iff]
    exact ⟨fun h ↦ Or.inl ⟨haE, h⟩, fun h ↦ h.elim And.right fun h' ↦ absurd haE h'.1⟩
  · have hca : cutCompl a.1 ∈ E := cutCompl_mem_of_notMem_symmClosure a.2 haE
    rw [extendOrientation_of_notMem _ haE]; simp only [haE, not_false_eq_true, true_and,
      false_and, false_or, one_sub_eq_one_iff, structureSrc_eq_zero_iff, not_or]
    refine ⟨fun ⟨hn1, hn2⟩ ↦ ?_, fun h ↦ h.elim
      (fun hle ↦ ⟨fun hlt ↦ not_cutLe_cutCompl_self' (hE.not_isConstantCut e.2)
          (hle.trans (by simpa only [cutCompl_cutCompl] using hlt.cutLe.cutCompl)),
        fun hlt ↦ hlt.ne.symm (hle.cutCompl.antisymm hlt.cutLe)⟩)
      fun hle ↦ ⟨fun hlt ↦ hlt.ne ((by simpa only [cutCompl_cutCompl] using hle.cutCompl :
          CutLe (cutCompl a.1) e.1).antisymm hlt.cutLe).symm,
        fun hlt ↦ not_cutCompl_cutLe_self' (hE.not_isConstantCut e.2)
          (hle.trans (by simpa only [cutCompl_cutCompl] using hlt.cutLe.cutCompl))⟩⟩
    rcases (hE.isNested e.2 hca).six_cases with heq | heq | hlt | hlt | hlt | hlt
    · exact Or.inr ((cutCompl_eq_iff.mpr heq) ▸ cutLe_self a.1)
    · rw [cutCompl_cutCompl] at heq; exact Or.inl (heq ▸ cutLe_self a.1)
    · exact False.elim (hn1 hlt)
    · exact Or.inr (by simpa only [cutCompl_cutCompl] using hlt.cutLe.cutCompl)
    · exact False.elim (hn2 hlt)
    · exact Or.inl (by simpa only [cutCompl_cutCompl] using hlt.cutLe)

lemma respectsNesting_extendOrientation_structureSrc {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (e : E) :
    RespectsNesting (symmClosure E) (extendOrientation (structureSrc E e)) := by
  rw [respectsNesting_iff_of_isUndirected (isUndirected_symmClosure E)]
  refine ⟨fun a b hab hya ↦ ?_, fun a hc ↦ extendOrientation_complement_law hori _ a hc⟩
  rw [extendOrientation_structureSrc_eq_one_iff hE e] at hya ⊢
  have hle : CutLe e.1 b.1 ∨ CutLe (cutCompl e.1) b.1 := by
    rcases hya with ⟨-, hlt | hlt⟩ | ⟨-, hle | hle⟩
    · exact Or.inl (hlt.cutLe.trans hab)
    · exact Or.inr (hlt.cutLe.trans hab)
    · exact Or.inl (hle.trans hab)
    · exact Or.inr (hle.trans hab)
  by_cases hbE : b.1 ∈ E
  · refine Or.inl ⟨hbE, ?_⟩; rcases hle with hle1 | hle2
    · refine Or.inl ⟨hle1, fun heq ↦ ?_⟩; have hab' : CutLe a.1 e.1 := heq ▸ hab
      rcases hya with ⟨-, hlt | hlt⟩ | ⟨hna, hle' | hle'⟩
      · exact hlt.ne (hab'.antisymm hlt.cutLe).symm
      · exact not_cutCompl_cutLe_self' (hE.not_isConstantCut e.2) (hlt.cutLe.trans hab')
      · exact hna ((hle'.antisymm hab') ▸ e.2)
      · exact not_cutCompl_cutLe_self' (hE.not_isConstantCut e.2) (hle'.trans hab')
    · exact Or.inr ⟨hle2, fun heq ↦
        isOriented_iff_forall_cutCompl_notMem.mp hori e.1 e.2 (heq ▸ hbE)⟩
  · exact Or.inr ⟨hbE, hle⟩

lemma respectsNesting_extendOrientation_structureTgt {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (e : E) :
    RespectsNesting (symmClosure E) (extendOrientation (structureTgt E e)) := by
  rw [respectsNesting_iff_of_isUndirected (isUndirected_symmClosure E)]
  refine ⟨fun a b hab hya ↦ ?_, fun a hc ↦ extendOrientation_complement_law hori _ a hc⟩
  have hdiff : ∀ c : symmClosure E, extendOrientation (structureTgt E e) c = 1 ↔
      c.1 = e.1 ∨ (c.1 ≠ cutCompl e.1 ∧ extendOrientation (structureSrc E e) c = 1) := by
    intro c; by_cases hcE : c.1 ∈ E
    · have hne_cc : c.1 ≠ cutCompl e.1 := fun h ↦
        isOriented_iff_forall_cutCompl_notMem.mp hori e.1 e.2 (h ▸ hcE)
      rw [show c = ⟨c.1, subset_symmClosure E hcE⟩ from rfl, extendOrientation_of_mem _ hcE,
        extendOrientation_of_mem _ hcE, structureTgt_eq_one_iff, structureSrc_eq_one_iff]
      by_cases hce : c.1 = e.1 <;> simp [hce, hne_cc, cutLt_iff, Ne.symm]
    · have hcc : cutCompl c.1 ∈ E := cutCompl_mem_of_notMem_symmClosure c.2 hcE
      have hce : c.1 ≠ e.1 := fun h ↦ hcE (h ▸ e.2)
      rw [extendOrientation_of_notMem _ hcE, extendOrientation_of_notMem _ hcE]
      by_cases hcc_e : c.1 = cutCompl e.1
      · rw [show (⟨cutCompl c.1, hcc⟩ : E) = e from Subtype.ext (cutCompl_eq_iff.mpr hcc_e),
          structureTgt_self, hE.structureSrc_self]
        simp only [hcc_e, ne_eq, not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim
          (not_cutLe_cutCompl_self' (hE.not_isConstantCut e.2) (h.symm ▸ cutLe_self e.1))⟩
      · rw [structureTgt_apply_of_ne E (fun heq : (⟨cutCompl c.1, hcc⟩ : E) = e ↦
          hcc_e (cutCompl_eq_iff.mp (Subtype.mk.inj heq)))]; simp [hce, hcc_e]
  have hsrc_mono := ((respectsNesting_iff_of_isUndirected (isUndirected_symmClosure E)).mp
    (respectsNesting_extendOrientation_structureSrc hE hori e)).1
  rw [hdiff] at hya ⊢; by_cases hbe : b.1 = e.1
  · exact Or.inl hbe
  · refine Or.inr ⟨fun hbcc ↦ ?_, ?_⟩
    · rcases hya with hae | ⟨hacc, hsrca⟩
      · exact not_cutLe_cutCompl_self' (hE.not_isConstantCut e.2) (by rwa [hae, hbcc] at hab)
      · have hab' : CutLe a.1 (cutCompl e.1) := hbcc ▸ hab
        rcases (extendOrientation_structureSrc_eq_one_iff hE e a).mp hsrca with
          ⟨-, hlt | hlt⟩ | ⟨-, hle | hle⟩
        · exact not_cutLe_cutCompl_self' (hE.not_isConstantCut e.2) (hlt.cutLe.trans hab')
        · exact hacc ((hlt.cutLe.antisymm hab').symm)
        · exact not_cutLe_cutCompl_self' (hE.not_isConstantCut e.2) (hle.trans hab')
        · exact hacc ((hle.antisymm hab').symm)
    · rcases hya with hae | ⟨-, hsrca⟩
      · refine (extendOrientation_structureSrc_eq_one_iff hE e b).mpr ?_
        by_cases hbE : b.1 ∈ E
        · exact Or.inl ⟨hbE, Or.inl ⟨hae ▸ hab, Ne.symm hbe⟩⟩
        · exact Or.inr ⟨hbE, Or.inl (hae ▸ hab)⟩
      · exact hsrc_mono a b hab hsrca

lemma restrictOrientation_mem_structureTreeVertexSet {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (z : Vertex (symmClosure E)) :
    restrictOrientation z ∈ structureTreeVertexSet E := by
  obtain ⟨a₀, ha₀⟩ := hne; let e₀ : E := ⟨a₀, ha₀⟩; let x₀ : E → ZMod 2 := restrictOrientation z
  by_cases hx₀ : x₀ = structureSrc E e₀
  · change x₀ ∈ structureTreeVertexSet E; rw [hx₀]
    exact structureSrc_mem_structureTreeVertexSet E e₀
  · let D : Set E := {f : E | x₀ f ≠ structureSrc E e₀ f}
    have hD_ne : D.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hx₀; ext f; by_contra hne'; have hfD : f ∈ D := hne'; rw [hempty] at hfD; exact hfD
    obtain ⟨u₀, _, _⟩ := not_isConstantCut_iff_exists_ne.mp (hE.not_isConstantCut e₀.2)
    have hD_fin : D.Finite := (((z.almostEq u₀).preimage
      (f := (fun e : E ↦ (⟨e.1, subset_symmClosure E e.2⟩ : symmClosure E)))
      fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).union
      (hE.almostEq_structureSrc_principal e₀ u₀).symm).subset fun f hf ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or,
        Classical.not_not] at hnot
      exact hf (hnot.1.trans hnot.2)
    let c : E → V → ZMod 2 := fun f ↦
      @ite _ (x₀ f = 1) (Classical.propDecidable _) f.1 (cutCompl f.1)
    have hc_mem : ∀ f : E, c f ∈ symmClosure E := fun f ↦ by
      dsimp only [c]; split_ifs
      · exact subset_symmClosure E f.2
      · exact mem_symmClosure_iff.mpr (Or.inr (by simpa only [cutCompl_cutCompl] using f.2))
    have hzc : ∀ f : E, z ⟨c f, hc_mem f⟩ = 1 := fun f ↦ by
      dsimp only [c]; split_ifs with h1
      · exact h1
      · rw [vertex_compl_eq z ⟨f.1, subset_symmClosure E f.2⟩ _, one_sub_eq_one_iff]
        exact zmod_two_ne_one_iff.mp h1
    let hy0 : Vertex (symmClosure E) := ⟨extendOrientation (structureSrc E e₀),
      respectsNesting_extendOrientation_structureSrc hE hori e₀,
      fun u ↦ extendOrientation_almostEq_principal (hE.almostEq_structureSrc_principal e₀ u)⟩
    have hy0c : ∀ f ∈ D, hy0 ⟨c f, hc_mem f⟩ = 0 := fun f hfD ↦ by
      dsimp only [c]; split_ifs with h1
      · change extendOrientation (structureSrc E e₀) ⟨f.1, subset_symmClosure E f.2⟩ = 0
        rw [extendOrientation_of_mem _ f.2]
        exact zmod_two_ne_one_iff.mp fun hs1 ↦ hfD (h1.trans hs1.symm)
      · change extendOrientation (structureSrc E e₀) ⟨cutCompl f.1, _⟩ = 0
        rw [extendOrientation_cutCompl_of_mem hori _ f.2,
          zmod_two_ne_zero_iff.mp fun hs0 ↦ hfD ((zmod_two_ne_one_iff.mp h1).trans hs0.symm)]; rfl
    have hlin : ∀ f ∈ D, ∀ g ∈ D, CutLe (c f) (c g) ∨ CutLe (c g) (c f) := fun f hf g hg ↦ by
      rcases isNested_iff_corner_eq_zero.mp (hE.symmClosure.isNested (hc_mem f) (hc_mem g)) with
        h0 | h0 | h0 | h0
      · have hmul := z.respectsNesting.1 ⟨c f, hc_mem f⟩ ⟨c g, hc_mem g⟩ h0
        change z ⟨c f, hc_mem f⟩ * z ⟨c g, hc_mem g⟩ = 0 at hmul
        rw [hzc f, hzc g] at hmul; exact absurd hmul (by decide)
      · exact Or.inr (cutLe_iff.mpr (by rw [mul_comm]; exact h0))
      · exact Or.inl (cutLe_iff.mpr h0)
      · have hc1 : ∀ u ∈ D, hy0 ⟨cutCompl (c u),
            isUndirected_symmClosure E (c u) (hc_mem u)⟩ = 1 := fun u hu ↦ by
          rw [vertex_compl_eq hy0 ⟨c u, hc_mem u⟩ _, hy0c u hu]; rfl
        have hmul := hy0.respectsNesting.1
          ⟨cutCompl (c f), isUndirected_symmClosure E (c f) (hc_mem f)⟩
          ⟨cutCompl (c g), isUndirected_symmClosure E (c g) (hc_mem g)⟩ h0
        change hy0 _ * hy0 _ = 0 at hmul; rw [hc1 f hf, hc1 g hg] at hmul
        exact absurd hmul (by decide)
    have hz_up {a b : symmClosure E} (hab : CutLe a.1 b.1) (hza : z a = 1) : z b = 1 :=
      vertex_upward_of_isUndirected (isUndirected_symmClosure E) z hab hza
    obtain ⟨f_min, hf_minD, hmin_le⟩ := exists_minimal_of_total
      (fun f : E ↦ cutLe_self (c f)) (fun h1 h2 ↦ h1.trans h2) hD_fin hD_ne hlin
    let u_min : V → ZMod 2 := c f_min
    have hu_mem : u_min ∈ symmClosure E := hc_mem f_min
    have hnc_umin : ¬ IsConstantCut u_min := hE.symmClosure.not_isConstantCut hu_mem
    have hy0_umin : ¬ (CutLt e₀.1 u_min ∨ CutLt (cutCompl e₀.1) u_min) := by
      have h0 : extendOrientation (structureSrc E e₀) ⟨u_min, hu_mem⟩ = 0 := hy0c f_min hf_minD
      by_cases huE : u_min ∈ E
      · rw [show (⟨u_min, hu_mem⟩ : symmClosure E) = ⟨u_min, subset_symmClosure E huE⟩ from rfl,
          extendOrientation_of_mem _ huE] at h0; exact structureSrc_eq_zero_iff.mp h0
      · rw [extendOrientation_of_notMem _ huE] at h0
        have hc_mem : cutCompl u_min ∈ E := cutCompl_mem_of_notMem_symmClosure hu_mem huE
        rcases zmod_two_eq_zero_or_one (structureSrc E e₀ ⟨cutCompl u_min, hc_mem⟩) with hs0 | hs1
        · rw [hs0] at h0; exact absurd h0 (by decide)
        · rcases structureSrc_eq_one_iff.mp hs1 with hlt1 | hlt2
          · rintro (h1 | h2)
            · exact not_cutLe_cutCompl_self' (hE.not_isConstantCut e₀.2)
                (h1.cutLe.trans (by simpa only [cutCompl_cutCompl] using hlt1.cutLe.cutCompl))
            · exact (show CutLt (cutCompl u_min) e₀.1 by
                simpa only [cutCompl_cutCompl] using h2.cutCompl).asymm hlt1
          · rintro (h1 | h2)
            · exact h1.cutCompl.asymm hlt2
            · exact not_cutLe_cutCompl_self'
                (isConstantCut_cutCompl_iff.not.mpr (hE.not_isConstantCut e₀.2))
                (h2.cutLe.trans (by simpa only [cutCompl_cutCompl] using hlt2.cutLe.cutCompl))
    have hu_ne_cut : ∀ g : E, g ≠ f_min → u_min ≠ g.1 ∧ u_min ≠ cutCompl g.1 := fun g hgf ↦ by
      dsimp only [u_min, c]; split_ifs
      · exact ⟨fun h ↦ hgf (Subtype.ext h.symm),
          fun h ↦ isOriented_iff_forall_cutCompl_notMem.mp hori g.1 g.2 (h ▸ f_min.2)⟩
      · exact ⟨fun h ↦ isOriented_iff_forall_cutCompl_notMem.mp hori f_min.1 f_min.2 (h ▸ g.2),
          fun h ↦ hgf (Subtype.ext (cutCompl_injective h.symm))⟩
    have h_away : ∀ g : E, g ≠ f_min → x₀ g = cutSrc E u_min g := fun g hgf ↦ by
      obtain ⟨hne_g, hne_cg⟩ := hu_ne_cut g hgf; by_cases hgD : g ∈ D
      · rcases zmod_two_eq_zero_or_one (x₀ g) with hxg0 | hxg1
        · have hle : CutLe u_min (cutCompl g.1) :=
            (by simp [c, hxg0] : c g = cutCompl g.1) ▸ hmin_le g hgD
          rw [hxg0]; exact (cutSrc_eq_zero_iff.mpr (not_or.mpr
            ⟨fun hlt ↦ not_cutLe_cutCompl_self' hnc_umin (hle.trans hlt.cutLe.cutCompl),
              fun hlt ↦ (cutCompl_cutLt_symm hlt).ne
                ((cutCompl_cutLt_symm hlt).cutLe.antisymm hle)⟩)).symm
        · rw [hxg1, cutSrc_eq_one_iff.mpr
            (Or.inl ⟨(by simp [c, hxg1] : c g = g.1) ▸ hmin_le g hgD, hne_g⟩)]
      · have hge0 : x₀ g = structureSrc E e₀ g := Classical.not_not.mp hgD
        rw [hge0]; rcases zmod_two_eq_zero_or_one (structureSrc E e₀ g) with hs0 | hs1
        · obtain ⟨hn1, hn2⟩ := not_or.mp (structureSrc_eq_zero_iff.mp hs0)
          rw [hs0]; refine (cutSrc_eq_zero_iff.mpr (not_or.mpr ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩)).symm
          · have hz1 : x₀ g = 1 := hz_up (a := ⟨u_min, hu_mem⟩)
              (b := ⟨g.1, subset_symmClosure E g.2⟩) hlt.cutLe (hzc f_min)
            rw [hge0, hs0] at hz1; exact absurd hz1 (by decide)
          · have hlt_cg : CutLt (cutCompl g.1) u_min := cutCompl_cutLt_symm hlt
            rcases (hE.isNested e₀.2 g.2).six_cases with heq | heq | hlt' | hlt' | hlt' | hlt'
            · exact hy0_umin (Or.inr (heq ▸ hlt_cg))
            · exact hy0_umin (Or.inl (heq ▸ hlt_cg))
            · exact hn1 hlt'
            · exact hy0_umin (Or.inr (hlt'.cutCompl.trans hlt_cg))
            · exact hn2 hlt'
            · exact hy0_umin (Or.inl (hlt'.trans hlt_cg))
        · rw [hs1]; refine (cutSrc_eq_one_iff.mpr ?_).symm
          rcases (hE.symmClosure.isNested hu_mem (subset_symmClosure E g.2)).six_cases with
            heq | heq | hlt | hlt | hlt | hlt
          · exact absurd heq hne_g
          · exact absurd heq hne_cg
          · exact Or.inl hlt
          · exact False.elim (hy0_umin ((structureSrc_eq_one_iff.mp hs1).elim
              (fun h ↦ Or.inl (h.trans hlt)) fun h ↦ Or.inr (h.trans hlt)))
          · exact Or.inr hlt
          · have hzg : z ⟨g.1, subset_symmClosure E g.2⟩ = 1 := hge0.trans hs1
            have hle_gu : CutLe g.1 (cutCompl u_min) := by
              simpa only [cutCompl_cutCompl] using hlt.cutCompl.cutLe
            have hzf := hz_up (a := ⟨g.1, subset_symmClosure E g.2⟩)
              (b := ⟨cutCompl u_min, isUndirected_symmClosure E u_min hu_mem⟩)
              hle_gu hzg
            rw [vertex_compl_eq z ⟨u_min, hu_mem⟩ _, hzc f_min] at hzf; exact absurd hzf (by decide)
    classical
    by_cases hx_min : x₀ f_min = 1
    · have hu_eq : cutSrc E u_min = structureSrc E f_min := by
        dsimp only [u_min, c]; split_ifs; ext f; simp [cutSrc, structureSrc]
      change x₀ ∈ structureTreeVertexSet E; rw [show x₀ = structureTgt E f_min from funext fun g ↦
        if hgf : g = f_min then by subst hgf; rw [structureTgt_self, hx_min]
        else by rw [structureTgt_apply_of_ne E hgf, h_away g hgf, hu_eq]]
      exact structureTgt_mem_structureTreeVertexSet E f_min
    · have hu_eq : cutSrc E u_min = structureSrc E f_min := by
        simp only [u_min, c, hx_min, ↓reduceIte]; exact cutSrc_cutCompl E f_min.1
      change x₀ ∈ structureTreeVertexSet E; rw [show x₀ = structureSrc E f_min from funext fun g ↦
        if hgf : g = f_min then by
          subst hgf; rw [hE.structureSrc_self, zmod_two_ne_one_iff.mp hx_min]
        else by rw [h_away g hgf, hu_eq]]
      exact structureSrc_mem_structureTreeVertexSet E f_min

/-- **Canonical Vertex Identification**: for every nonempty oriented tree set `E`, extending
orientations `x : E → ZMod 2` via `x(cutCompl e) = 1 - x(e)` identifies `V(structureTree E)`
bijectively with `Vertex (symmClosure E)`. -/
noncomputable def structureTreeVertexEquiv {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hori : IsOriented E) (hne : E.Nonempty) : V(structureTree E) ≃ Vertex (symmClosure E) where
  toFun x :=
    { toFun := extendOrientation x.1
      respectsNesting := x.2.elim
        (fun ⟨e, he⟩ ↦ he ▸ respectsNesting_extendOrientation_structureSrc hE hori e)
        fun ⟨e, he⟩ ↦ he ▸ respectsNesting_extendOrientation_structureTgt hE hori e
      almostEq u := x.2.elim
        (fun ⟨e, he⟩ ↦ he ▸ extendOrientation_almostEq_principal
          (hE.almostEq_structureSrc_principal e u))
        fun ⟨e, he⟩ ↦ he ▸ extendOrientation_almostEq_principal
          (((Set.finite_singleton e).union (hE.almostEq_structureSrc_principal e u)).subset
            fun f hf ↦ by
              simp only [Set.mem_ofPred_eq] at hf ⊢
              by_cases hfe : f = e
              · exact Or.inl hfe
              · exact Or.inr (by rwa [structureTgt_apply_of_ne E hfe] at hf)) }
  invFun z := ⟨restrictOrientation z, restrictOrientation_mem_structureTreeVertexSet hE hori hne z⟩
  left_inv x := Subtype.ext (restrictOrientation_extendOrientation x.1)
  right_inv z := Vertex.ext (extendOrientation_restrictOrientation z.respectsNesting)

@[simp, grind =] lemma structureTreeVertexEquiv_apply {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hori : IsOriented E) (hne : E.Nonempty) (x : V(structureTree E)) :
    ⇑(structureTreeVertexEquiv hE hori hne x) = extendOrientation x.1 := rfl

@[simp, grind =] lemma coe_structureTreeVertexEquiv_symm_apply {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (z : Vertex (symmClosure E)) :
    ((structureTreeVertexEquiv hE hori hne).symm z).1 = restrictOrientation z := rfl

@[simp, grind =] theorem structureTreeVertexEquiv_structureSrc {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (e : E) :
    ⇑(structureTreeVertexEquiv hE hori hne
        ⟨structureSrc E e, structureSrc_mem_structureTreeVertexSet E e⟩) =
      extendOrientation (structureSrc E e) := rfl

@[simp, grind =] theorem structureTreeVertexEquiv_structureTgt {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (e : E) :
    ⇑(structureTreeVertexEquiv hE hori hne
        ⟨structureTgt E e, structureTgt_mem_structureTreeVertexSet E e⟩) =
      extendOrientation (structureTgt E e) := rfl

end OrientedVertexEquiv

/-! ### 3. Structure Map $\nu \colon V \to V(T)$ and Extension to Ends -/

section StructureMapAndEnds
variable {V : Type*}

/-- Canonical structure map $\nu \colon V \to V(\overline{E})$ sending `u : V` to its principal
vertex in `Vertex (symmClosure E)`. -/
def structureMap {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) : Vertex (symmClosure E) :=
  principalVertex hE.symmClosure u

/-- Definitional unfolding of `TreeSet.structureMap`. -/
lemma structureMap_def {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) :
    structureMap hE u = principalVertex hE.symmClosure u := rfl

@[simp, grind =] lemma coe_structureMap {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V) :
    ⇑(structureMap hE u) = principal (symmClosure E) u := rfl

@[simp, grind =] lemma structureMap_apply {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (u : V)
    (a : symmClosure E) : structureMap hE u a = a.1 u := rfl

/-- Structure map $\nu \colon V \to V(T(E))$ into the vertex set of the structure tree for a
nonempty oriented tree set `E`. -/
noncomputable def structureTreeMap {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (hori : IsOriented E)
    (hne : E.Nonempty) (u : V) : V(structureTree E) :=
  (structureTreeVertexEquiv hE hori hne).symm (structureMap hE u)

/-- Definitional unfolding of `TreeSet.structureTreeMap`. -/
lemma structureTreeMap_def {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (hori : IsOriented E)
    (hne : E.Nonempty) (u : V) : structureTreeMap hE hori hne u =
      (structureTreeVertexEquiv hE hori hne).symm (structureMap hE u) := rfl

@[simp, grind =] lemma coe_structureTreeMap {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hori : IsOriented E) (hne : E.Nonempty) (u : V) :
    (structureTreeMap hE hori hne u).1 = principal E u := rfl

@[simp, grind =] lemma structureTreeMap_apply {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (hori : IsOriented E) (hne : E.Nonempty) (u : V) (e : E) :
    (structureTreeMap hE hori hne u).1 e = e.1 u := rfl

section GraphEndExtension
variable {α β : Type*}

lemma mem_booleanRing_of_mem_symmClosure {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_sub : E ⊆ booleanRing Y) {a : V(Y) → ZMod 2} (ha : a ∈ symmClosure E) :
    a ∈ booleanRing Y :=
  (mem_symmClosure_iff.mp ha).elim (fun h ↦ hE_sub h) fun h ↦
    cutCompl_mem_booleanRing_iff.mp (hE_sub h)

/-- Orientation `symmClosure E → ZMod 2` induced by evaluating cuts at an end `ω : Omega Y`. -/
noncomputable def endOrientation {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) : symmClosure E → ZMod 2 :=
  fun a ↦ endEval Y a.1 (mem_booleanRing_of_mem_symmClosure hE_sub a.2) ω

/-- Definitional unfolding of `TreeSet.endOrientation`. -/
lemma endOrientation_def {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) : endOrientation hE_sub ω =
      fun a ↦ endEval Y a.1 (mem_booleanRing_of_mem_symmClosure hE_sub a.2) ω := rfl

@[simp, grind =] lemma endOrientation_apply {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) (a : symmClosure E) :
    endOrientation hE_sub ω a = endEval Y a.1 (mem_booleanRing_of_mem_symmClosure hE_sub a.2) ω :=
  rfl

/-- For every end `ω : Omega Y`, `endOrientation hE_sub ω` respects nesting on `symmClosure E`. -/
theorem respectsNesting_endOrientation {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) :
    RespectsNesting (symmClosure E) (endOrientation hE_sub ω) := by
  refine ⟨fun a b hab ↦ ?_,
    fun a hc ↦ endEval_cutCompl Y (mem_booleanRing_of_mem_symmClosure hE_sub hc) ω⟩
  have ha := mem_booleanRing_of_mem_symmClosure hE_sub a.2
  have hb := mem_booleanRing_of_mem_symmClosure hE_sub b.2
  have hab_mem : a.1 * b.1 ∈ booleanRing Y := (booleanRing Y).mul_mem ha hb
  have h0 : (0 : V(Y) → ZMod 2) ∈ booleanRing Y := (booleanRing Y).zero_mem
  change endEval Y a.1 ha ω * endEval Y b.1 hb ω = 0; rw [← endEval_mul ha hb hab_mem]
  exact (show endEval Y (a.1 * b.1) hab_mem ω = endEval Y 0 h0 ω by congr 1).trans
    (endEval_zero Y h0 ω)

/-- Almost equality between `endOrientation hE_sub ω` and `principal (symmClosure E) u` is
independent of the base vertex `u : V(Y)`. -/
theorem almostEq_endOrientation_principal_iff {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) (u v : V(Y)) :
    AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u) ↔
      AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) v) :=
  ⟨fun h ↦ h.trans (hE.symmClosure.almostEq_principal u v),
    fun h ↦ h.trans (hE.symmClosure.almostEq_principal v u)⟩

/-- When `endOrientation hE_sub ω` is not almost equal to principal orientations, `structureTree E`
contains a `GraphRay` whose orientations eventually agree with `endOrientation hE_sub ω`. -/
theorem exists_endRay_compatible_of_not_almostEq {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (hE_sub : E ⊆ booleanRing Y)
    (ω : Omega Y) (hnot : ¬ ∀ u : V(Y),
      AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u)) :
    ∃ γ : GraphRay (structureTree E), ∀ a : symmClosure E, ∃ N : ℕ, ∀ k ≥ N,
      extendOrientation (γ.1 k).1 a = endOrientation hE_sub ω a := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne; have hne' : E.Nonempty := ⟨a₀, ha₀⟩
  obtain ⟨u₀, _, _⟩ := not_isConstantCut_iff_exists_ne.mp (hE.not_isConstantCut ha₀)
  have hnot_u0 : ¬ AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u₀) := fun h ↦
    hnot fun u ↦ (almostEq_endOrientation_principal_iff hE hE_sub ω u₀ u).mp h
  let φ_ω := endOrientation hE_sub ω; let φ₀ := principal (symmClosure E) u₀
  let S : Set (symmClosure E) := {a | φ_ω a = 1 ∧ φ₀ a = 0}
  have hS_inf : S.Infinite := fun hS_fin ↦ hnot_u0 <|
    (hS_fin.union (hS_fin.image fun a : symmClosure E ↦
      (⟨cutCompl a.1, isUndirected_symmClosure E a.1 a.2⟩ : symmClosure E))).subset
      fun a (ha : φ_ω a ≠ φ₀ a) ↦ by
        rcases zmod_two_eq_zero_or_one (φ_ω a) with h1 | h1 <;>
          rcases zmod_two_eq_zero_or_one (φ₀ a) with h0 | h0
        · exact False.elim (ha (h1.trans h0.symm))
        · refine Or.inr ⟨⟨cutCompl a.1, isUndirected_symmClosure E a.1 a.2⟩,
            ⟨?_, ?_⟩, Subtype.ext (cutCompl_cutCompl a.1)⟩
          · change endOrientation hE_sub ω ⟨cutCompl a.1, _⟩ = 1
            rw [endOrientation_apply, endEval_cutCompl]; simp [φ_ω, endOrientation_apply] at h1
            simp [h1]
          · change (cutCompl a.1) u₀ = 0; simp [φ₀] at h0; simp [h0]
        · exact Or.inl ⟨h1, h0⟩
        · exact False.elim (ha (h1.trans h0.symm))
  have hS_lin : ∀ a ∈ S, ∀ b ∈ S, CutLe a.1 b.1 ∨ CutLe b.1 a.1 := fun a ha b hb ↦ by
    rcases isNested_iff_corner_eq_zero.mp (hE.symmClosure.isNested a.2 b.2) with h0 | h0 | h0 | h0
    · have hmul := (respectsNesting_endOrientation hE_sub ω).1 a b h0
      change φ_ω a * φ_ω b = 0 at hmul; rw [ha.1, hb.1] at hmul; exact absurd hmul (by decide)
    · exact Or.inr (cutLe_iff.mpr (by rw [mul_comm]; exact h0))
    · exact Or.inl (cutLe_iff.mpr h0)
    · have h0u := congr_fun h0 u₀; have hau : a.1 u₀ = 0 := ha.2; have hbu : b.1 u₀ = 0 := hb.2
      simp [hau, hbu] at h0u
  have hS_above_fin : ∀ b ∈ S, {a ∈ S | CutLe b.1 a.1}.Finite := fun b _ ↦ by
    obtain ⟨v_b, hvb⟩ := cutSupport_nonempty_iff.mpr
      (not_isConstantCut_iff.mp (hE.symmClosure.not_isConstantCut b.2)).1
    refine (hE.symmClosure.finite_sep u₀ v_b).subset fun a ⟨haS, hle⟩ ↦ ?_
    change a.1 u₀ ≠ a.1 v_b; have hau : a.1 u₀ = 0 := haS.2
    rw [hau, cutLe_iff_forall.mp hle v_b (mem_cutSupport_iff.mp hvb)]; decide
  have hS_below_inf : ∀ b ∈ S, {a ∈ S | CutLt a.1 b.1}.Infinite := fun b hbS hfin ↦ hS_inf <|
    (hfin.union (hS_above_fin b hbS)).subset fun a haS ↦ (hS_lin a haS b hbS).elim
      (fun hle ↦ if hab : a.1 = b.1 then Or.inr ⟨haS, hab ▸ cutLe_self b.1⟩
        else Or.inl ⟨haS, hle, hab⟩) (fun hge ↦ Or.inr ⟨haS, hge⟩)
  obtain ⟨b₀, hb₀⟩ := hS_inf.nonempty
  obtain ⟨s₀, hs₀_ab, -⟩ := exists_minimal_of_total (R := fun a b : symmClosure E ↦ CutLe b.1 a.1)
    (fun a ↦ cutLe_self a.1) (fun h1 h2 ↦ h2.trans h1)
    (hS_above_fin b₀ hb₀) ⟨b₀, hb₀, cutLe_self b₀.1⟩ (fun a ha b hb ↦ hS_lin b hb.1 a ha.1)
  have hex_pred : ∀ b : S, ∃ p : S,
      CutLt p.1.1 b.1.1 ∧ ∀ a ∈ S, CutLt p.1.1 a.1 → CutLe b.1.1 a.1 := fun b ↦ by
    obtain ⟨b₁, hb₁S, hb₁_lt⟩ := (hS_below_inf b.1 b.2).nonempty
    obtain ⟨p, hpM, hp_max⟩ := exists_minimal_of_total
      (R := fun a c : symmClosure E ↦ CutLe c.1 a.1)
      (fun a ↦ cutLe_self a.1) (fun h1 h2 ↦ h2.trans h1)
      ((hS_above_fin b₁ hb₁S).subset fun a (haM : a ∈ {x ∈ S | CutLe b₁.1 x.1 ∧ CutLt x.1 b.1.1}) ↦
        ⟨haM.1, haM.2.1⟩) ⟨b₁, hb₁S, cutLe_self b₁.1, hb₁_lt⟩ (fun a ha c hc ↦ hS_lin c hc.1 a ha.1)
    refine ⟨⟨p, hpM.1⟩, hpM.2.2, fun a haS hpa ↦ ?_⟩; by_contra hnot_le
    have hlt_b : CutLt a.1 b.1.1 := (hS_lin a haS b.1 b.2).elim
      (fun hle ↦ ⟨hle, fun heq ↦ hnot_le (heq ▸ cutLe_self a.1)⟩) fun hge ↦ False.elim (hnot_le hge)
    exact hpa.ne ((hp_max a ⟨haS, hpM.2.1.trans hpa.cutLe, hlt_b⟩).antisymm hpa.cutLe).symm
  let step : S → S := fun b ↦ (hex_pred b).choose
  let s : ℕ → S := Nat.rec ⟨s₀, hs₀_ab.1⟩ fun _ prev ↦ step prev
  have hs_succ_lt : ∀ k : ℕ, CutLt (s (k + 1)).1.1 (s k).1.1 :=
    fun k ↦ (hex_pred (s k)).choose_spec.1
  have hs_lt_of_lt : ∀ {j k : ℕ}, j < k → CutLt (s k).1.1 (s j).1.1 := by
    intro j k hjk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; induction d with
    | zero => simpa using hs_succ_lt j
    | succ d ih =>
      rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega]
      exact (hs_succ_lt (j + 1 + d)).trans (ih (by omega))
  let e_k : ℕ → E := fun k ↦ @dite _ ((s k).1.1 ∈ E) (Classical.propDecidable _)
    (fun haE ↦ ⟨(s k).1.1, haE⟩)
    (fun hnaE ↦ ⟨cutCompl (s k).1.1, cutCompl_mem_of_notMem_symmClosure (s k).1.2 hnaE⟩)
  let v : ℕ → V(structureTree E) := fun k ↦ @dite _ ((s k).1.1 ∈ E) (Classical.propDecidable _)
    (fun _ ↦ ⟨structureSrc E (e_k k), structureSrc_mem_structureTreeVertexSet E _⟩)
    (fun _ ↦ ⟨structureTgt E (e_k k), structureTgt_mem_structureTreeVertexSet E _⟩)
  let z : ℕ → Vertex (symmClosure E) := fun k ↦ structureTreeVertexEquiv hE hori hne' (v k)
  have hz_self_zero : ∀ k : ℕ, z k (s k).1 = 0 := fun k ↦ by
    dsimp only [z, v, e_k]; split_ifs with haE
    · rw [structureTreeVertexEquiv_structureSrc, extendOrientation_of_mem _ haE,
        hE.structureSrc_self]
    · rw [structureTreeVertexEquiv_structureTgt, extendOrientation_of_notMem _ haE,
        structureTgt_self]; rfl
  have hz_away_iff : ∀ {m : ℕ} {b : symmClosure E},
      b.1 ≠ (s m).1.1 → b.1 ≠ cutCompl (s m).1.1 →
      (z m b = 1 ↔ CutLt (s m).1.1 b.1 ∨ CutLt (cutCompl (s m).1.1) b.1) := by
    intro m b hba hbca
    have haway : ∀ (u : V(Y) → ZMod 2) (hu : u ∈ E), b.1 ≠ u → b.1 ≠ cutCompl u →
        (extendOrientation (structureSrc E ⟨u, hu⟩) b = 1 ↔
          CutLt u b.1 ∨ CutLt (cutCompl u) b.1) := by
      intro u hu hbu hbcu
      rw [extendOrientation_structureSrc_eq_one_iff hE ⟨u, hu⟩ b]
      by_cases hbE : b.1 ∈ E <;> simp [hbE, cutLt_iff, hbu.symm, hbcu.symm]
    dsimp only [z, v, e_k]; split_ifs with haE
    · rw [structureTreeVertexEquiv_structureSrc]; exact haway _ haE hba hbca
    · have hca : cutCompl (s _).1.1 ∈ E := cutCompl_mem_of_notMem_symmClosure (s _).1.2 haE
      rw [structureTreeVertexEquiv_structureTgt]
      have heq_src : extendOrientation (structureTgt E ⟨cutCompl (s _).1.1, hca⟩) b =
          extendOrientation (structureSrc E ⟨cutCompl (s _).1.1, hca⟩) b := by
        by_cases hbE : b.1 ∈ E
        · rw [show b = ⟨b.1, subset_symmClosure E hbE⟩ from rfl,
            extendOrientation_of_mem _ hbE, extendOrientation_of_mem _ hbE,
            structureTgt_apply_of_ne E (fun h ↦ hbca (Subtype.mk.inj h))]
        · rw [extendOrientation_of_notMem _ hbE, extendOrientation_of_notMem _ hbE,
            structureTgt_apply_of_ne E (fun h ↦ hba (cutCompl_injective (Subtype.mk.inj h)))]
      rw [heq_src, haway _ hca hbca (by rwa [cutCompl_cutCompl]), cutCompl_cutCompl, or_comm]
  have hz_gt_one : ∀ {m : ℕ} {b : symmClosure E}, CutLt (s m).1.1 b.1 → z m b = 1 := fun hlt_b ↦
    (hz_away_iff hlt_b.ne.symm (fun h ↦ not_cutLe_cutCompl_self'
      (hE.symmClosure.not_isConstantCut (s _).1.2) (hlt_b.cutLe.trans (h ▸ cutLe_self _)))).mpr
      (Or.inl hlt_b)
  have hz_lt_one : ∀ {j k : ℕ}, j < k → z k (s j).1 = 1 := fun hjk ↦ hz_gt_one (hs_lt_of_lt hjk)
  have hz_eq_one_imp : ∀ (m : ℕ) (b : symmClosure E), z m b = 1 →
      CutLe (s m).1.1 b.1 ∨ CutLe (cutCompl (s m).1.1) b.1 := fun m b hzb1 ↦ by
    by_cases hba : b.1 = (s m).1.1
    · rw [show b = (s m).1 from Subtype.ext hba, hz_self_zero m] at hzb1
      exact absurd hzb1 (by decide)
    · by_cases hbca : b.1 = cutCompl (s m).1.1
      · exact Or.inr (hbca ▸ cutLe_self b.1)
      · exact ((hz_away_iff hba hbca).mp hzb1).elim (Or.inl ∘ CutLt.cutLe) (Or.inr ∘ CutLt.cutLe)
  suffices hray : IsGraphRay (structureTree E) v by
    have hinj_s : Function.Injective (fun k : ℕ ↦ (s k).1) := fun j k hjk ↦ by
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · exact absurd (congr_arg (fun x : symmClosure E ↦ x.1) hjk) (hs_lt_of_lt hlt).ne.symm
      · rfl
      · exact absurd (congr_arg (fun x : symmClosure E ↦ x.1) hjk) (hs_lt_of_lt hgt).ne
    have hcompat_one : ∀ b : symmClosure E, φ_ω b = 1 → ∃ N : ℕ, ∀ k ≥ N, z k b = 1 := by
      intro b hb1; by_cases hb0 : φ₀ b = 0
      · have hfin_k : {k : ℕ | CutLe b.1 (s k).1.1}.Finite :=
          ((hS_above_fin b ⟨hb1, hb0⟩).preimage hinj_s.injOn).subset fun k hk ↦ ⟨(s k).2, hk⟩
        refine ⟨hfin_k.toFinset.sup id + 1, fun k hk ↦ ?_⟩
        have hnle : ¬ CutLe b.1 (s k).1.1 := fun hmem ↦ by
          have := Finset.le_sup (f := id) (hfin_k.mem_toFinset.mpr hmem); dsimp at this; omega
        exact hz_gt_one ((hS_lin (s k).1 (s k).2 b ⟨hb1, hb0⟩).elim
          (fun hle ↦ ⟨hle, fun heq ↦ hnle (heq ▸ cutLe_self b.1)⟩) fun hge ↦ False.elim (hnle hge))
      · obtain ⟨v_b, hvb⟩ := cutSupport_nonempty_iff.mpr (cutCompl_eq_zero_iff.not.mpr
          (not_isConstantCut_iff.mp (hE.symmClosure.not_isConstantCut b.2)).2)
        have hvb0 : b.1 v_b = 0 := one_sub_eq_one_iff.mp hvb
        have hsep_fin : {k : ℕ | (s k).1.1 u₀ ≠ (s k).1.1 v_b}.Finite :=
          (hE.symmClosure.finite_sep u₀ v_b).preimage hinj_s.injOn
        refine ⟨hsep_fin.toFinset.sup id + 1, fun k hk ↦ ?_⟩
        have hsk_vb : (s k).1.1 v_b = 0 := by
          by_contra hne_vb
          have hmem : k ∈ {k : ℕ | (s k).1.1 u₀ ≠ (s k).1.1 v_b} := by
            change (s k).1.1 u₀ ≠ (s k).1.1 v_b
            rw [show (s k).1.1 u₀ = 0 from (s k).2.2]; exact Ne.symm hne_vb
          have := Finset.le_sup (f := id) (hsep_fin.mem_toFinset.mpr hmem); dsimp at this; omega
        rcases isNested_iff_corner_eq_zero.mp (hE.symmClosure.isNested (s k).1.2 b.2) with
          h0 | h0 | h0 | h0
        · have hmul := (respectsNesting_endOrientation hE_sub ω).1 (s k).1 b h0
          change φ_ω (s k).1 * φ_ω b = 0 at hmul
          rw [(s k).2.1, hb1] at hmul; exact absurd hmul (by decide)
        · have h0' := congr_fun h0 u₀; have hbu : b.1 u₀ = 1 := zmod_two_ne_zero_iff.mp hb0
          have hsk_u : (s k).1.1 u₀ = 0 := (s k).2.2; simp [hsk_u, hbu] at h0'
        · exact hz_gt_one ⟨cutLe_iff.mpr h0, fun heq ↦ hb0 (heq ▸ (s k).2.2 : b.1 u₀ = 0)⟩
        · have h0' := congr_fun h0 v_b; simp [hsk_vb, hvb0] at h0'
    refine ⟨⟨v, hray⟩, fun a ↦ ?_⟩
    rcases zmod_two_eq_zero_or_one (φ_ω a) with ha0 | ha1
    · let ca : symmClosure E := ⟨cutCompl a.1, isUndirected_symmClosure E _ a.2⟩
      have hca1 : φ_ω ca = 1 := by
        change endOrientation hE_sub ω ⟨cutCompl a.1, _⟩ = 1
        rw [endOrientation_apply, endEval_cutCompl]; change 1 - φ_ω a = 1; rw [ha0]; rfl
      obtain ⟨N, hN⟩ := hcompat_one ca hca1
      refine ⟨N, fun k hk ↦ ?_⟩; change z k a = φ_ω a
      have hzc := vertex_compl_eq (z k) a (isUndirected_symmClosure E _ a.2)
      change z k ca = 1 - z k a at hzc; rw [hN k hk] at hzc
      rcases zmod_two_eq_zero_or_one (z k a) with hz0 | hz1
      · exact hz0.trans ha0.symm
      · rw [hz1] at hzc; exact absurd hzc (by decide)
    · obtain ⟨N, hN⟩ := hcompat_one a ha1
      exact ⟨N, fun k hk ↦ (hN k hk).trans ha1.symm⟩
  refine ⟨fun j k hjk ↦ ?_, fun k ↦ ?_⟩
  · by_contra hne_jk
    have hzk : z j = z k :=
      congr_arg (fun x ↦ (structureTreeVertexEquiv hE hori hne' x : Vertex (symmClosure E))) hjk
    rcases lt_or_gt_of_ne hne_jk with hlt | hgt
    · have h1 := hz_lt_one hlt; rw [← hzk, hz_self_zero j] at h1; exact absurd h1 (by decide)
    · have h1 := hz_lt_one hgt; rw [hzk, hz_self_zero k] at h1; exact absurd h1 (by decide)
  · have hzk_s : z k (s k).1 = 0 := hz_self_zero k
    have hzk1_s : z (k + 1) (s k).1 = 1 := hz_lt_one (Nat.lt_succ_self k)
    let cs : symmClosure E := ⟨cutCompl (s k).1.1, isUndirected_symmClosure E _ (s k).1.2⟩
    have hdiff_only : ∀ a : symmClosure E, a ≠ (s k).1 → a ≠ cs → z k a = z (k + 1) a := by
      suffices hle_case : ∀ a : symmClosure E,
          a ≠ (s k).1 → a ≠ cs → z k a = 0 → z (k + 1) a = 1 → False by
        intro a ha1 ha2; rcases zmod_two_eq_zero_or_one (z k a) with hk0 | hk1 <;>
          rcases zmod_two_eq_zero_or_one (z (k + 1) a) with hk10 | hk11
        · exact hk0.trans hk10.symm
        · exact False.elim (hle_case a ha1 ha2 hk0 hk11)
        · exact False.elim (hle_case ⟨cutCompl a.1, isUndirected_symmClosure E _ a.2⟩
            (fun h ↦ ha2 (Subtype.ext (cutCompl_eq_iff.mp (congr_arg Subtype.val h))))
            (fun h ↦ ha1 (Subtype.ext (cutCompl_injective (congr_arg Subtype.val h))))
            (by rw [vertex_compl_eq (z k) a _, hk1]; rfl)
            (by rw [vertex_compl_eq (z (k + 1)) a _, hk10]; rfl))
        · exact hk1.trans hk11.symm
      intro a ha1 ha2 hk0 hk11
      have hzk_cs : z k cs = 1 := by rw [vertex_compl_eq (z k) (s k).1 _, hzk_s]; rfl
      have hsk1_lt_a : CutLt (s (k + 1)).1.1 a.1 := by
        rcases hz_eq_one_imp (k + 1) a hk11 with hle | hle
        · exact ⟨hle, fun heq ↦ by
            rw [show a = (s (k + 1)).1 from Subtype.ext heq.symm, hz_self_zero (k + 1)] at hk11
            exact absurd hk11 (by decide)⟩
        · have h1 := vertex_upward_of_isUndirected (isUndirected_symmClosure E) (z k)
            ((hs_succ_lt k).cutLe.cutCompl.trans hle) hzk_cs
          rw [hk0] at h1; exact absurd h1 (by decide)
      have ha_S : a ∈ S := by
        refine ⟨((respectsNesting_iff_of_isUndirected (isUndirected_symmClosure E)).mp
            (respectsNesting_endOrientation hE_sub ω)).1 (s (k + 1)).1 a hsk1_lt_a.cutLe
            (s (k + 1)).2.1, ?_⟩
        by_contra hau1; have hau1' : a.1 u₀ = 1 := zmod_two_ne_zero_iff.mp hau1
        rcases (hE.symmClosure.isNested (s k).1.2 a.2).six_cases with
          heq | heq | hlt | hlt | hlt | hlt
        · exact ha1 (Subtype.ext heq.symm)
        · exact ha2 (Subtype.ext (cutCompl_eq_iff.mpr heq).symm)
        · have h1 := hz_gt_one hlt; rw [hk0] at h1; exact absurd h1 (by decide)
        · have hsk_u : (s k).1.1 u₀ = 1 := cutLe_iff_forall.mp hlt.cutLe u₀ hau1'
          rw [show (s k).1.1 u₀ = 0 from (s k).2.2] at hsk_u; exact absurd hsk_u (by decide)
        · have h1 := vertex_upward_of_isUndirected (isUndirected_symmClosure E) (z k)
            hlt.cutLe hzk_cs; rw [hk0] at h1; exact absurd h1 (by decide)
        · have hmul := (z (k + 1)).respectsNesting.1 a (s k).1
            (by rw [mul_comm, ← cutLe_cutCompl_right_iff]; exact hlt.cutLe)
          change z (k + 1) a * z (k + 1) (s k).1 = 0 at hmul
          rw [hk11, hzk1_s] at hmul; exact absurd hmul (by decide)
      have h1 := hz_gt_one
        ⟨(hex_pred (s k)).choose_spec.2 a ha_S hsk1_lt_a, fun heq ↦ ha1 (Subtype.ext heq.symm)⟩
      rw [hk0] at h1; exact absurd h1 (by decide)
    have hv_val : ∀ (m : ℕ) (f : E), (v m).1 f = z m ⟨f.1, subset_symmClosure E f.2⟩ := fun m f ↦ by
      rw [((structureTreeVertexEquiv hE hori hne').symm_apply_apply (v m)).symm]; rfl
    have h_other : ∀ f ≠ e_k k, (v (k + 1)).1 f = (v k).1 f := fun f hfe ↦ by
      rw [hv_val (k + 1) f, hv_val k f]
      refine (hdiff_only ⟨f.1, subset_symmClosure E f.2⟩ ?_ ?_).symm
      · intro h; by_cases haE : (s k).1.1 ∈ E
        · exact hfe (Subtype.ext (by dsimp only [e_k]; simp [haE, Subtype.mk.inj h]))
        · exact haE ((Subtype.mk.inj h : f.1 = (s k).1.1) ▸ f.2)
      · intro h; by_cases haE : (s k).1.1 ∈ E
        · exact isOriented_iff_forall_cutCompl_notMem.mp hori (s k).1.1 haE
            ((Subtype.mk.inj h : f.1 = cutCompl (s k).1.1) ▸ f.2)
        · exact hfe (Subtype.ext (by dsimp only [e_k]; simp [haE, Subtype.mk.inj h]))
    refine ⟨e_k k, ?_⟩; rw [structureTree_isLink_iff, Sym2.eq_iff]; by_cases haE : (s k).1.1 ∈ E
    · left; have hvk : (v k).1 = structureSrc E (e_k k) := by dsimp only [v]; simp [haE]
      refine ⟨hvk, funext fun f ↦ ?_⟩; by_cases hfe : f = e_k k
      · subst hfe; rw [structureTgt_self, hv_val (k + 1) (e_k k),
          show (⟨(e_k k).1, subset_symmClosure E (e_k k).2⟩ : symmClosure E) = (s k).1 from
            Subtype.ext (by dsimp only [e_k]; simp [haE]), hzk1_s]
      · rw [structureTgt_apply_of_ne E hfe, ← hvk, h_other f hfe]
    · right; have hvk : (v k).1 = structureTgt E (e_k k) := by dsimp only [v]; simp [haE]
      refine ⟨hvk, funext fun f ↦ ?_⟩; by_cases hfe : f = e_k k
      · subst hfe; rw [hE.structureSrc_self, hv_val (k + 1) (e_k k),
          show (⟨(e_k k).1, subset_symmClosure E (e_k k).2⟩ : symmClosure E) = cs from
            Subtype.ext (by dsimp only [e_k]; simp [haE]; rfl),
          vertex_compl_eq (z (k + 1)) (s k).1 _, hzk1_s]; rfl
      · rw [← structureTgt_apply_of_ne E hfe, ← hvk, h_other f hfe]

/-- Existence of an associated graph ray `GraphRay (structureTree E)` when `endOrientation` is
not almost equal to principal orientations. -/
theorem exists_endRay_of_not_almostEq {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (hE_sub : E ⊆ booleanRing Y)
    (ω : Omega Y) (hnot : ¬ ∀ u : V(Y),
      AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u)) :
    Nonempty (GraphRay (structureTree E)) :=
  ⟨(exists_endRay_compatible_of_not_almostEq hE hori hne hE_sub ω hnot).choose⟩

/-- Extended structure map $\nu \colon V(Y) \oplus \Omega Y \to V(\overline{E}) \oplus
\Omega T(E)$ associated to a nonempty oriented tree set `E ⊆ booleanRing Y`:
- `Sum.inl u ↦ Sum.inl (structureMap hE u)`;
- `Sum.inr ω ↦ Sum.inl ⟨endOrientation hE_sub ω, ...⟩` if `endOrientation hE_sub ω` differs from
  principal orientations on only finitely many cuts;
- `Sum.inr ω ↦ Sum.inr ⟦γ⟧` for a ray `γ` in `structureTree E` when `endOrientation hE_sub ω`
  differs from principal orientations on infinitely many cuts. -/
noncomputable def extendedStructureMap {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (hE_sub : E ⊆ booleanRing Y) :
    V(Y) ⊕ Omega Y → Vertex (symmClosure E) ⊕ Omega (structureTree E)
  | Sum.inl u => Sum.inl (structureMap hE u)
  | Sum.inr ω =>
    @dite _ (∀ u : V(Y), AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u))
      (Classical.propDecidable _)
      (fun hfin ↦ Sum.inl ⟨endOrientation hE_sub ω, respectsNesting_endOrientation hE_sub ω, hfin⟩)
      (fun hnot ↦ Sum.inr (Quotient.mk (graphRaySetoid (structureTree E))
        (exists_endRay_compatible_of_not_almostEq hE hori hne hE_sub ω hnot).choose))

@[simp, grind =] lemma extendedStructureMap_inl {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty)
    (hE_sub : E ⊆ booleanRing Y) (u : V(Y)) :
    extendedStructureMap hE hori hne hE_sub (Sum.inl u) = Sum.inl (structureMap hE u) := rfl
lemma extendedStructureMap_inr_of_almostEq {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty)
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y)
    (hfin : ∀ u : V(Y), AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u)) :
    extendedStructureMap hE hori hne hE_sub (Sum.inr ω) =
      Sum.inl ⟨endOrientation hE_sub ω, respectsNesting_endOrientation hE_sub ω, hfin⟩ := by
  simp [extendedStructureMap, hfin]

/-- When `endOrientation hE_sub ω` is not almost equal to principal orientations,
`extendedStructureMap` maps `Sum.inr ω` to `Sum.inr ⟦γ⟧` for a ray `γ` in `structureTree E`
whose vertex orientations eventually agree with `endOrientation hE_sub ω`. -/
theorem extendedStructureMap_inr_of_not_almostEq {Y : Graph α β} {E : Set (V(Y) → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty)
    (hE_sub : E ⊆ booleanRing Y) (ω : Omega Y) (hnot : ¬ ∀ u : V(Y),
      AlmostEq (endOrientation hE_sub ω) (principal (symmClosure E) u)) :
    ∃ γ : GraphRay (structureTree E),
      extendedStructureMap hE hori hne hE_sub (Sum.inr ω) =
        Sum.inr (Quotient.mk (graphRaySetoid (structureTree E)) γ) ∧
      ∀ a : symmClosure E, ∃ N : ℕ, ∀ k ≥ N,
        extendOrientation (γ.1 k).1 a = endOrientation hE_sub ω a :=
  ⟨(exists_endRay_compatible_of_not_almostEq hE hori hne hE_sub ω hnot).choose,
    by simp only [extendedStructureMap]; exact dite_eq_right hnot,
    (exists_endRay_compatible_of_not_almostEq hE hori hne hE_sub ω hnot).choose_spec⟩

end GraphEndExtension

section StructureEdgeCuts
variable {V : Type*}

/-- Vertex bipartition `V(structureTree E) → ZMod 2` induced by edge `e : E`, `x ↦ x.1 e`. -/
noncomputable def structureEdgeCut (E : Set (V → ZMod 2)) (e : E) :
    V(structureTree E) → ZMod 2 := fun x ↦ x.1 e

lemma structureEdgeCut_def (E : Set (V → ZMod 2)) (e : E) :
    structureEdgeCut E e = fun x : V(structureTree E) ↦ x.1 e := rfl

@[simp, grind =] lemma structureEdgeCut_apply (E : Set (V → ZMod 2)) (e : E)
    (x : V(structureTree E)) : structureEdgeCut E e x = x.1 e := rfl

/-- The coboundary of `structureEdgeCut E e` in `structureTree E` is `{e}`. -/
theorem cutCoboundary_structureEdgeCut {E : Set (V → ZMod 2)} (hE : IsTreeSet E) (e : E) :
    cutCoboundary (structureTree E) (structureEdgeCut E e) = {e} := by
  ext f; rw [mem_cutCoboundary_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, y, hlink, hne⟩ ↦ ?_, fun hfe ↦ ?_⟩
  · by_contra hfe; have hadd := structureTree_isLink_add_eq hE hlink e
    split_ifs at hadd with hef
    · exact hfe hef.symm
    · rcases zmod_two_eq_zero_or_one (x.1 e) with hx | hx <;>
        rcases zmod_two_eq_zero_or_one (y.1 e) with hy | hy <;> simp_all [structureEdgeCut_apply]
  · rw [hfe]
    refine ⟨⟨structureSrc E e, structureSrc_mem_structureTreeVertexSet E e⟩,
      ⟨structureTgt E e, structureTgt_mem_structureTreeVertexSet E e⟩,
      structureTree_isLink_endpoints E e, ?_⟩
    change structureSrc E e e ≠ structureTgt E e e
    rw [hE.structureSrc_self e, structureTgt_self E e]; decide

lemma IsTreeSet.structureEdgeCut_mem_booleanRing {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (e : E) : structureEdgeCut E e ∈ booleanRing (structureTree E) :=
  mem_booleanRing_iff.mpr ((cutCoboundary_structureEdgeCut hE e).symm ▸ Set.finite_singleton e)

lemma IsTreeSet.structureEdgeCut_isGraphCut {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    (e : E) : IsGraphCut (structureTree E) (structureEdgeCut E e) := by
  refine ⟨hE.structureEdgeCut_mem_booleanRing e, not_isConstantCut_iff_exists_ne.mpr ?_⟩
  refine ⟨⟨structureSrc E e, structureSrc_mem_structureTreeVertexSet E e⟩,
    ⟨structureTgt E e, structureTgt_mem_structureTreeVertexSet E e⟩, ?_⟩
  change structureSrc E e e ≠ structureTgt E e e
  rw [hE.structureSrc_self e, structureTgt_self E e]; decide

@[grind =] lemma structureEdgeCut_comp_structureTreeMap {E : Set (V → ZMod 2)}
    (hE : IsTreeSet E) (hori : IsOriented E) (hne : E.Nonempty) (e : E) :
    structureEdgeCut E e ∘ structureTreeMap hE hori hne = e.1 := by
  ext u; simp

/-- Two ends of `structureTree E` coincide if they agree on all edge cuts `structureEdgeCut E e`.
-/
theorem IsTreeSet.eq_of_endEval_structureEdgeCut_eq {E : Set (V → ZMod 2)} (hE : IsTreeSet E)
    {ω₁ ω₂ : Omega (structureTree E)}
    (h : ∀ e : E, endEval (structureTree E) (structureEdgeCut E e)
        (hE.structureEdgeCut_mem_booleanRing e) ω₁ =
      endEval (structureTree E) (structureEdgeCut E e)
        (hE.structureEdgeCut_mem_booleanRing e) ω₂) : ω₁ = ω₂ := by
  classical
  induction ω₁ using Quotient.inductionOn with | _ γ₁ =>
  induction ω₂ using Quotient.inductionOn with | _ γ₂ =>
  apply Quotient.sound
  have hne : E.Nonempty := by rcases (γ₁.1 0).2 with ⟨e, _⟩ | ⟨e, _⟩ <;> exact ⟨e.1, e.2⟩
  have hconn := hE.connected_structureTree hne
  intro s hs; set S : Finset E := (mem_booleanRing_iff.mp hs).toFinset
  have hsum_mem : ∀ T : Finset E,
      (∑ e ∈ T, structureEdgeCut E e) ∈ booleanRing (structureTree E) := fun T ↦
    (booleanRing (structureTree E)).sum_mem fun e _ ↦ hE.structureEdgeCut_mem_booleanRing e
  have hsum_cob : ∀ T : Finset E,
      cutCoboundary (structureTree E) (∑ e ∈ T, structureEdgeCut E e) = (T : Set E) := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [cutCoboundary_zero]
    | @insert e T heT ih =>
      rw [Finset.sum_insert heT, cutCoboundary_add, cutCoboundary_structureEdgeCut hE e, ih,
        Finset.coe_insert]
      ext f; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Finset.mem_coe, Set.mem_insert_iff]
      by_cases hf : f = e
      · subst hf; simp [heT]
      · simp [hf]
  have hsum_eq_ray : ∀ T : Finset E,
      rayEval (structureTree E) (∑ e ∈ T, structureEdgeCut E e) γ₁ =
      rayEval (structureTree E) (∑ e ∈ T, structureEdgeCut E e) γ₂ := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | @insert e T heT ih =>
      rw [Finset.sum_insert heT,
        rayEval_add (hE.structureEdgeCut_mem_booleanRing e) (hsum_mem T),
        rayEval_add (hE.structureEdgeCut_mem_booleanRing e) (hsum_mem T), ih]
      have he_eq := h e; rw [endEval_mk, endEval_mk] at he_eq; rw [he_eq]
  have hcob_eq : cutCoboundary (structureTree E) s =
      cutCoboundary (structureTree E) (∑ e ∈ S, structureEdgeCut E e) := by
    rw [hsum_cob S]; ext f; simp [S]
  rcases eq_or_eq_cutCompl_of_cutCoboundary_eq hconn hcob_eq with heq | heq
  · rw [heq]; exact hsum_eq_ray S
  · rw [heq, rayEval_cutCompl (hsum_mem S), rayEval_cutCompl (hsum_mem S), hsum_eq_ray S]

end StructureEdgeCuts
end StructureMapAndEnds

end TreeSet
