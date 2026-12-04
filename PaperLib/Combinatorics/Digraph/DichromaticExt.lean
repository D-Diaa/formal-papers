module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.TournamentColoring

import Mathlib.Topology.Compactness.Compact

/-!
# Dichromatic Theory: Union Bounds, Compactness, SCCs, Distance Layers, and Long Cycles

Foundational dichromatic number theory (`Digraph.echromaticNumber`, `Digraph.chromaticNumber`):
1. Subset monotonicity, union/complement/difference, and single-vertex insertion bounds.
2. `SimpleGraph.toDigraph` correspondence with `SimpleGraph.Colorable` and `chromaticNumber`.
3. Directed cycle / `TauCeti.ArrowWalk.IsCycle` bridge and De Bruijn–Erdős compactness.
4. Strongly connected component (SCC) maximum formula and attainment.
5. BFS out- and in-distance-layer halving bounds for strongly connected digraphs.
6. Minimal critical induced subdigraphs and directed cycles of length at least `k ≥ 2`.
7. Non-vacuity and looplessness-sharpness witnesses on `Fin 3` and `Fin 2`.
-/

public section

open Function Relation

namespace Digraph

section Helpers
variable {V W : Type*}

private def induceUnivIso (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun x := x.1
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := induce_adj.symm

private def induceInduceIso (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩,
    (Subtype.ext y.2.choose_spec.2 :
      y.2.choose = ⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩) ▸ y.2.choose_spec.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := induce_adj.trans (induce_adj.trans induce_adj).symm

private lemma isAcyclic_induce_induce_of_map {D : Digraph V} {S₁ S₂ : Set V}
    {T₁ : Set S₁} {T₂ : Set S₂} (f : T₁ → T₂) (hf : ∀ x, (f x).1.1 = x.1.1)
    (h₂ : ((D.induce S₂).induce T₂).IsAcyclic) : ((D.induce S₁).induce T₁).IsAcyclic :=
  Digraph.Hom.isAcyclic_of_codomain ⟨f, fun {a b} hab ↦ by
    have hadj : D.Adj a.1.1 b.1.1 := induce_adj.mp (induce_adj.mp hab)
    rw [← hf a, ← hf b] at hadj; exact induce_adj.mpr (induce_adj.mpr hadj)⟩ h₂

private lemma false_of_closed_walk_lift {D : Digraph V} {α : Type*} {E : Digraph α}
    (val : α → V) (hval : ∀ {u v : α}, E.Adj u v → D.Adj (val u) (val v))
    {S : Set V} {T : Set S} (hacyc : ((D.induce S).induce T).IsAcyclic)
    {x : α} (hxx : TransGen E.Adj x x)
    (hclosed : ∀ y : α, ReflTransGen E.Adj x y → ReflTransGen E.Adj y x →
      ∃ hS : val y ∈ S, (⟨val y, hS⟩ : S) ∈ T) : False := by
  obtain ⟨hxS, hxT⟩ := hclosed x .refl .refl
  have hlift : ∀ {w : α}, TransGen E.Adj x w → ReflTransGen E.Adj w x →
      ∀ (hwS : val w ∈ S) (hwT : (⟨val w, hwS⟩ : S) ∈ T),
        TransGen ((D.induce S).induce T).Adj ⟨⟨val x, hxS⟩, hxT⟩ ⟨⟨val w, hwS⟩, hwT⟩ := by
    intro w hxw hwx hwS hwT; induction hxw with
    | single hadj => exact .single (induce_adj.mpr (induce_adj.mpr (hval hadj)))
    | tail hxy hyw ih =>
      obtain ⟨hyS, hyT⟩ := hclosed _ hxy.to_reflTransGen (ReflTransGen.head hyw hwx)
      exact (ih (ReflTransGen.head hyw hwx) hyS hyT).tail
        (induce_adj.mpr (induce_adj.mpr (hval hyw)))
  exact (isAcyclic_iff.mp hacyc) ⟨⟨val x, hxS⟩, hxT⟩ (hlift hxx .refl hxS hxT)

private lemma isStronglyConnected_of_iso {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (h : D.IsStronglyConnected) : E.IsStronglyConnected := by
  have hstep : ∀ {a b : V}, ReflTransGen D.Adj a b → ReflTransGen E.Adj (φ a) (φ b) := by
    intro a b hab; induction hab with
    | refl => exact .refl | tail _ hxy ih => exact ih.tail (φ.map_rel_iff.mpr hxy)
  intro u v; simpa using hstep (h (φ.symm u) (φ.symm v))

private lemma isAcyclic_induce_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    (D.induce ({v} : Set V)).IsAcyclic := by
  rw [isAcyclic_iff]; intro x hxx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
  have hadj : D.Adj x.1 y.1 := induce_adj.mp hxy
  rw [Set.mem_singleton_iff.mp x.2, Set.mem_singleton_iff.mp y.2] at hadj
  exact hD.not_adj_self v hadj

private lemma isDirectedCycle_lift_induce {D : Digraph V} {S : Set V} {C : List V}
    (hC : D.IsDirectedCycle C) (hS : ∀ v ∈ C, v ∈ S) :
    ∃ C' : List S, (D.induce S).IsDirectedCycle C' ∧ C'.map Subtype.val = C := by
  let C' : List S := C.attach.map fun v ↦ ⟨v.1, hS v.1 v.2⟩
  have hne : C' ≠ [] := fun h ↦
    hC.ne_nil (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
  have hmap : C'.map Subtype.val = C := by simp [C', List.map_map, Function.comp_def]
  have hchain : C'.IsChain (D.induce S).Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    have hi_len : i + 1 < C.length := by simpa [C'] using hi
    have hi0 : i < C.length := by omega
    rw [induce_adj, show (C'[i]'(by simpa [C'] using hi0)).1 = C[i] by simp [C'],
      show (C'[i + 1]'hi).1 = C[i + 1] by simp [C']]
    exact List.isChain_iff_getElem.mp hC.isChain i hi_len
  have hclose : (D.induce S).Adj (C'.getLast hne) (C'.head hne) := by
    rw [induce_adj]; have hne_map : C'.map Subtype.val ≠ [] := by simp [hmap, hC.ne_nil]
    rw [show (C'.getLast hne).1 = C.getLast hC.ne_nil by
        simpa [hmap] using (List.getLast_map hne_map (f := Subtype.val)).symm,
      show (C'.head hne).1 = C.head hC.ne_nil by
        simpa [hmap] using (List.head_map hne_map (f := Subtype.val)).symm]
    exact hC.adj_getLast_head
  exact ⟨C', ⟨hne, (hmap ▸ hC.nodup).of_map Subtype.val, hchain, hclose⟩, hmap⟩

private lemma chromaticNumber_le_of_echrom_add {V₁ V₂ V₃ : Type*} [Finite V₁] [Finite V₂]
    [Finite V₃] {D₁ : Digraph V₁} {D₂ : Digraph V₂} {D₃ : Digraph V₃} (h₁ : D₁.IsLoopless)
    (h₂ : D₂.IsLoopless) (h₃ : D₃.IsLoopless)
    (h : D₁.echromaticNumber ≤ D₂.echromaticNumber + D₃.echromaticNumber) :
    D₁.chromaticNumber ≤ D₂.chromaticNumber + D₃.chromaticNumber := by
  rwa [← natCast_chromaticNumber_eq_echromaticNumber h₁,
    ← natCast_chromaticNumber_eq_echromaticNumber h₂,
    ← natCast_chromaticNumber_eq_echromaticNumber h₃, ← Nat.cast_add, Nat.cast_le] at h

end Helpers

/-! ### 1. Monotonicity, Union, Difference, and Single-Vertex Insertion Bounds -/

section UnionAndInsertion
variable {V : Type*}

/-- Subset monotonicity of `n`-acyclic colorability for induced subdigraphs. -/
theorem AcyclicColorable.induce_mono_subset {D : Digraph V} {S T : Set V} {k : ℕ}
    (hT : (D.induce T).AcyclicColorable k) (hST : S ⊆ T) :
    (D.induce S).AcyclicColorable k := by
  rw [acyclicColorable_iff] at hT ⊢; obtain ⟨c, hc⟩ := hT
  exact ⟨fun x ↦ c ⟨x.1, hST x.2⟩, fun a ↦
    isAcyclic_induce_induce_of_map (fun x ↦ ⟨⟨x.1.1, hST x.1.2⟩, x.2⟩) (fun _ ↦ rfl) (hc a)⟩

/-- Subset monotonicity of `Digraph.echromaticNumber` for induced subdigraphs. -/
theorem echromaticNumber_induce_mono_subset {D : Digraph V} {S T : Set V} (hST : S ⊆ T) :
    (D.induce S).echromaticNumber ≤ (D.induce T).echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ hn ↦
    echromaticNumber_le_iff_acyclicColorable.mpr (hn.induce_mono_subset hST)

/-- Subset monotonicity of `Digraph.chromaticNumber` for finite loopless induced subdigraphs. -/
theorem chromaticNumber_induce_mono_subset [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S T : Set V} (hST : S ⊆ T) :
    (D.induce S).chromaticNumber ≤ (D.induce T).chromaticNumber := by
  have hle := echromaticNumber_induce_mono_subset (D := D) hST
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce S),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce T), Nat.cast_le] at hle

/-- Disjoint-palette union of acyclic colorings on `D.induce S` and `D.induce T`. -/
theorem AcyclicColorable.union_induce {D : Digraph V} {S T : Set V} {m n : ℕ}
    (hS : (D.induce S).AcyclicColorable m) (hT : (D.induce T).AcyclicColorable n) :
    (D.induce (S ∪ T)).AcyclicColorable (m + n) := by
  classical
  rw [acyclicColorable_iff] at hS hT ⊢; obtain ⟨c₁, hc₁⟩ := hS; obtain ⟨c₂, hc₂⟩ := hT
  let c : ↥(S ∪ T) → Fin (m + n) := fun x ↦
    if hx : x.1 ∈ S then Fin.castAdd n (c₁ ⟨x.1, hx⟩)
    else Fin.natAdd m (c₂ ⟨x.1, x.2.resolve_left hx⟩)
  refine ⟨c, fun k ↦ ?_⟩; by_cases hk : k.1 < m
  · have hsub : ∀ x : ↥(c ⁻¹' {k}), ∃ hx : x.1.1 ∈ S, (c₁ ⟨x.1.1, hx⟩).1 = k.1 := fun x ↦ by
      have hkx : c x.1 = k := x.2; dsimp only [c] at hkx; split_ifs at hkx with hx
      · exact ⟨hx, by simpa using congrArg Fin.val hkx⟩
      · have hval := congrArg Fin.val hkx; rw [Fin.val_natAdd] at hval; omega
    exact isAcyclic_induce_induce_of_map
      (fun x ↦ ⟨⟨x.1.1, (hsub x).1⟩, Fin.ext (hsub x).2⟩) (fun _ ↦ rfl) (hc₁ ⟨k.1, hk⟩)
  · have hsub : ∀ x : ↥(c ⁻¹' {k}), ∃ hx : x.1.1 ∉ S,
        (c₂ ⟨x.1.1, x.1.2.resolve_left hx⟩).1 = k.1 - m := fun x ↦ by
      have hkx : c x.1 = k := x.2; dsimp only [c] at hkx; split_ifs at hkx with hx
      · have := (c₁ ⟨x.1.1, hx⟩).isLt; have hval := congrArg Fin.val hkx; simp at hval; omega
      · exact ⟨hx, by have hval := congrArg Fin.val hkx; rw [Fin.val_natAdd] at hval; omega⟩
    exact isAcyclic_induce_induce_of_map
      (fun x ↦ ⟨⟨x.1.1, x.1.2.resolve_left (hsub x).1⟩, Fin.ext (hsub x).2⟩)
      (fun _ ↦ rfl) (hc₂ ⟨k.1 - m, by omega⟩)

/-- Combining acyclic colorings on `S` and `Sᶜ` yields an acyclic `(m + n)`-coloring of `D`. -/
theorem AcyclicColorable.of_induce_compl {D : Digraph V} {S : Set V} {m n : ℕ}
    (hS : (D.induce S).AcyclicColorable m) (hSc : (D.induce Sᶜ).AcyclicColorable n) :
    D.AcyclicColorable (m + n) :=
  ((induceUnivIso D).acyclicColorable_iff).mp (Set.union_compl_self S ▸ hS.union_induce hSc)

/-- Subadditivity of `Digraph.echromaticNumber` under vertex unions. -/
theorem echromaticNumber_induce_union_le_add (D : Digraph V) (S T : Set V) :
    (D.induce (S ∪ T)).echromaticNumber ≤
      (D.induce S).echromaticNumber + (D.induce T).echromaticNumber := by
  by_cases hS : (D.induce S).echromaticNumber = ⊤; · simp [hS]
  by_cases hT : (D.induce T).echromaticNumber = ⊤; · simp [hT]
  have hU := ((acyclicColorable_chromaticNumber_of_ne_top hS).union_induce
    (acyclicColorable_chromaticNumber_of_ne_top hT)).echromaticNumber_le
  rwa [Nat.cast_add, chromaticNumber_def, chromaticNumber_def, ENat.natCast_toNat hS,
    ENat.natCast_toNat hT] at hU

/-- Subadditivity of `Digraph.chromaticNumber` under vertex unions on finite loopless digraphs. -/
theorem chromaticNumber_induce_union_le_add [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (S T : Set V) :
    (D.induce (S ∪ T)).chromaticNumber ≤
      (D.induce S).chromaticNumber + (D.induce T).chromaticNumber :=
  chromaticNumber_le_of_echrom_add (hD.induce _) (hD.induce _) (hD.induce _)
    (echromaticNumber_induce_union_le_add D S T)

/-- Partition bound for `Digraph.echromaticNumber` across `S` and `Sᶜ`. -/
theorem echromaticNumber_le_add_echromaticNumber_induce (D : Digraph V) (S : Set V) :
    D.echromaticNumber ≤ (D.induce S).echromaticNumber + (D.induce Sᶜ).echromaticNumber := by
  have hle := echromaticNumber_induce_union_le_add D S Sᶜ
  rwa [Set.union_compl_self, (induceUnivIso D).echromaticNumber_eq] at hle

/-- Partition bound for `Digraph.chromaticNumber` across `S` and `Sᶜ` (finite loopless). -/
theorem chromaticNumber_le_add_chromaticNumber_induce [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (S : Set V) :
    D.chromaticNumber ≤ (D.induce S).chromaticNumber + (D.induce Sᶜ).chromaticNumber :=
  chromaticNumber_le_of_echrom_add hD (hD.induce _) (hD.induce _)
    (echromaticNumber_le_add_echromaticNumber_induce D S)

/-- Partition bound splitting `S` into `Z` and `S \ Z` for `echromaticNumber`. -/
theorem echromaticNumber_induce_le_add_sdiff (D : Digraph V) {Z S : Set V} (hZS : Z ⊆ S) :
    (D.induce S).echromaticNumber ≤
      (D.induce Z).echromaticNumber + (D.induce (S \ Z)).echromaticNumber := by
  have h := echromaticNumber_induce_union_le_add D Z (S \ Z)
  rwa [Set.union_sdiff_cancel hZS] at h

/-- Partition bound splitting `S` into `Z` and `S \ Z` for `chromaticNumber` (finite loopless). -/
theorem chromaticNumber_induce_le_add_sdiff [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {Z S : Set V} (hZS : Z ⊆ S) :
    (D.induce S).chromaticNumber ≤
      (D.induce Z).chromaticNumber + (D.induce (S \ Z)).chromaticNumber := by
  have h := chromaticNumber_induce_union_le_add hD Z (S \ Z)
  rwa [Set.union_sdiff_cancel hZS] at h

/-- Single-vertex insertion increases `echromaticNumber` by at most `1` when `D` is loopless. -/
theorem IsLoopless.echromaticNumber_induce_insert_le {D : Digraph V} (hD : D.IsLoopless)
    (v : V) (S : Set V) :
    (D.induce (insert v S)).echromaticNumber ≤ (D.induce S).echromaticNumber + 1 := by
  have hsing : (D.induce ({v} : Set V)).echromaticNumber ≤ 1 :=
    (acyclicColorable_one_iff.mpr (isAcyclic_induce_singleton hD v)).echromaticNumber_le
  have hle := echromaticNumber_induce_union_le_add D {v} S
  rw [Set.singleton_union] at hle
  exact hle.trans ((add_le_add hsing le_rfl).trans_eq (add_comm _ _))

/-- Single-vertex insertion increases `chromaticNumber` by at most `1` (finite loopless). -/
theorem IsLoopless.chromaticNumber_induce_insert_le [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) (v : V) (S : Set V) :
    (D.induce (insert v S)).chromaticNumber ≤ (D.induce S).chromaticNumber + 1 := by
  have hle := hD.echromaticNumber_induce_insert_le v S
  rwa [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce (insert v S)),
    ← natCast_chromaticNumber_eq_echromaticNumber (hD.induce S),
    ← Nat.cast_add_one, Nat.cast_le] at hle

end UnionAndInsertion
end Digraph

/-! ### 2. SimpleGraph.toDigraph Dichromatic Correspondence -/

namespace SimpleGraph
section DichromaticCorrespondence
variable {V : Type*}

/-- A map `c : V → α` is an acyclic coloring of `G.toDigraph` iff it is a proper coloring of `G`. -/
theorem toDigraph_isAcyclicColoring_iff {G : SimpleGraph V} {α : Type*} {c : V → α} :
    G.toDigraph.IsAcyclicColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [Digraph.isAcyclicColoring_iff]
  refine ⟨fun hc u v huv hcol ↦ (hc (c u)).isOriented.not_adj_symm
    (Digraph.induce_adj.mpr huv : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, hcol.symm⟩)
    (Digraph.induce_adj.mpr huv.symm), fun hc a ↦ ?_⟩
  rw [Digraph.isAcyclic_iff]; intro x hxx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
  exact hc (Digraph.induce_adj.mp hxy) (x.2.trans y.2.symm)

/-- `G.toDigraph` is `k`-acyclically colorable iff `G` is properly `k`-colorable. -/
theorem toDigraph_acyclicColorable_iff {G : SimpleGraph V} {k : ℕ} :
    G.toDigraph.AcyclicColorable k ↔ G.Colorable k := by
  rw [Digraph.acyclicColorable_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨SimpleGraph.Coloring.mk c fun h ↦ toDigraph_isAcyclicColoring_iff.mp hc h⟩,
    fun ⟨C⟩ ↦ ⟨C, toDigraph_isAcyclicColoring_iff.mpr fun _ _ h ↦ C.valid h⟩⟩

/-- Extended dichromatic number of `G.toDigraph` equals `G.chromaticNumber`. -/
@[simp] theorem toDigraph_echromaticNumber (G : SimpleGraph V) :
    G.toDigraph.echromaticNumber = G.chromaticNumber := by
  simp only [Digraph.echromaticNumber_def, SimpleGraph.chromaticNumber_eq_biInf,
    Set.mem_ofPred_eq, toDigraph_acyclicColorable_iff]

/-- Natural-number dichromatic number of `G.toDigraph` equals `G.chromaticNumber.toNat`. -/
@[simp] theorem toDigraph_chromaticNumber (G : SimpleGraph V) :
    G.toDigraph.chromaticNumber = G.chromaticNumber.toNat := by
  rw [Digraph.chromaticNumber_def, toDigraph_echromaticNumber]

/-- `G.toDigraph` is acyclic if and only if `G = ⊥`. -/
theorem toDigraph_isAcyclic_iff {G : SimpleGraph V} : G.toDigraph.IsAcyclic ↔ G = ⊥ := by
  rw [← Digraph.acyclicColorable_one_iff, toDigraph_acyclicColorable_iff,
    SimpleGraph.colorable_one_iff]

end DichromaticCorrespondence
end SimpleGraph

namespace Digraph

/-! ### 3. Directed Cycles and De Bruijn–Erdős Compactness -/

section CycleAndCompactness
variable {V : Type*}

/-- Every directed cycle `C : List V` in `D` yields an `ArrowWalk.IsCycle` of the same length. -/
theorem IsDirectedCycle.exists_arrowWalk_isCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = C.length := by
  let v := C.head hC.ne_nil; let u := C.getLast hC.ne_nil
  have hchain : C.IsChain fun x y ↦ Nonempty (D.AdjHom x y) := hC.isChain.imp fun _ _ h ↦ ⟨⟨h⟩⟩
  obtain ⟨p, hp⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain
    (List.head?_eq_some_head hC.ne_nil) (List.getLast?_eq_some_getLast hC.ne_nil)
  let e : D.AdjHom u v := ⟨hC.adj_getLast_head⟩
  refine ⟨v, TauCeti.ArrowWalk.cons p e,
    ((TauCeti.ArrowWalk.isPath_def p).mpr (by rw [hp]; exact hC.nodup)).isCycle_cons e, ?_⟩
  have hlen : (TauCeti.ArrowWalk.vertices p).length = TauCeti.ArrowWalk.length p + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  exact hlen.symm.trans (congrArg List.length hp)

/-- Every `ArrowWalk.IsCycle` in `D` yields a directed cycle `C : List V` of the same length. -/
theorem exists_isDirectedCycle_of_arrowWalk_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = c.length := by
  let _ : Quiver V := ⟨D.AdjHom⟩; cases c with
  | nil => have hpos := ((TauCeti.ArrowWalk.isCycle_def _).mp hc).1; simp at hpos
  | @cons u _ p e =>
    have hc' := (TauCeti.ArrowWalk.isCycle_def _).mp hc
    let Vp := TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p
    have hp_vert : Vp = v :: (TauCeti.ArrowWalk.arrows (Q := D.AdjHom) p).map (fun a ↦ a.2.1) :=
      TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows (Q := D.AdjHom) p
    have hp_ne : Vp ≠ [] := by rw [hp_vert]; exact List.cons_ne_nil _ _
    have htail : (TauCeti.ArrowWalk.vertices (Q := D.AdjHom)
        (TauCeti.ArrowWalk.cons (Q := D.AdjHom) p e)).tail = Vp.tail ++ [v] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hp_ne]
    have hnd_p : Vp.Nodup := by
      have htail_nd : (Vp.tail ++ [v]).Nodup := htail ▸ hc'.2
      rw [hp_vert, List.nodup_cons]; rw [hp_vert, List.tail_cons, List.nodup_append] at htail_nd
      exact ⟨fun hv ↦ htail_nd.2.2 v hv v (List.mem_singleton_self v) rfl, htail_nd.1⟩
    have hlast : Vp.getLast hp_ne = u := Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hp_ne]
      exact TauCeti.ArrowWalk.vertices_getLast? (Q := D.AdjHom) p
    have hclose : D.Adj (Vp.getLast hp_ne) (Vp.head hp_ne) := by
      rw [hlast, show Vp.head hp_ne = v by simp [hp_vert]]; exact e.down
    have hlen_p : Vp.length = TauCeti.ArrowWalk.length (Q := D.AdjHom) p + 1 := by
      rw [hp_vert, List.length_cons, List.length_map]
      exact congrArg (· + 1) (TauCeti.ArrowWalk.length_arrows (Q := D.AdjHom) p)
    exact ⟨Vp, ⟨hp_ne, hnd_p, (TauCeti.ArrowWalk.isChain_vertices (Q := D.AdjHom) p).imp
      fun _ _ ⟨h⟩ ↦ h.down, hclose⟩, hlen_p⟩

/-- A digraph is acyclic iff it contains no directed cycle (`Digraph.IsDirectedCycle`). -/
theorem isAcyclic_iff_not_exists_isDirectedCycle {D : Digraph V} :
    D.IsAcyclic ↔ ¬ ∃ C : List V, D.IsDirectedCycle C := by
  rw [isAcyclic_iff_not_exists_isCycle]
  exact ⟨fun h ⟨C, hC⟩ ↦ let ⟨v, c, hc, _⟩ := hC.exists_arrowWalk_isCycle; h ⟨v, c, hc⟩,
    fun h ⟨v, c, hc⟩ ↦ let ⟨C, hC, _⟩ := exists_isDirectedCycle_of_arrowWalk_isCycle hc; h ⟨C, hC⟩⟩

/-- **De Bruijn–Erdős compactness theorem for acyclic digraph colorings**: on an arbitrary vertex
type `V`, `D` is `k`-acyclically colorable iff every finite induced subdigraph is. -/
theorem acyclicColorable_iff_forall_finset_induce {D : Digraph V} {k : ℕ} :
    D.AcyclicColorable k ↔ ∀ S : Finset V, (D.induce (S : Set V)).AcyclicColorable k := by
  refine ⟨fun h S ↦ h.induce (S : Set V), fun hfin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [acyclicColorable_zero_iff]
    exact ⟨fun v ↦ (acyclicColorable_zero_iff.mp (hfin {v})).false ⟨v, by simp⟩⟩
  · classical
    let _instTop : TopologicalSpace (Fin k) := ⊥
    have : NeZero k := ⟨hk.ne'⟩; have : CompactSpace (Fin k) := Finite.compactSpace
    let K : Finset V → Set (V → Fin k) := fun S ↦
      {c : V → Fin k | (D.induce (S : Set V)).IsAcyclicColoring (fun x : S ↦ c x.1)}
    have hclosed : ∀ S : Finset V, IsClosed (K S) := fun S ↦ by
      let good := Finset.univ.filter fun f : S → Fin k ↦ (D.induce (S : Set V)).IsAcyclicColoring f
      have hEq : K S = ⋃ f ∈ good, ⋂ x : S, (fun c : V → Fin k ↦ c x.1) ⁻¹' {f x} := by
        ext c; simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hc ↦ ⟨_, hc, fun _ ↦ rfl⟩,
          fun ⟨f, hf, hcf⟩ ↦ (funext hcf : (fun x : S ↦ c x.1) = f) ▸ hf⟩
      rw [hEq]
      exact isClosed_biUnion_finset fun f _ ↦ isClosed_iInter fun x ↦
        (isOpen_compl_iff.mp trivial : IsClosed ({f x} : Set (Fin k))).preimage
          (continuous_apply x.1)
    have hfip : ∀ U : Finset (Finset V), (⋂ S ∈ U, K S).Nonempty := fun U ↦ by
      let S₀ : Finset V := U.biUnion id; obtain ⟨f, hf⟩ := acyclicColorable_iff.mp (hfin S₀)
      let c : V → Fin k := fun v ↦ if hv : v ∈ S₀ then f ⟨v, hv⟩ else 0
      refine ⟨c, Set.mem_iInter₂.mpr fun S hSU a ↦ ?_⟩
      have hSS₀ : (S : Set V) ⊆ (S₀ : Set V) :=
        Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem id hSU)
      exact isAcyclic_induce_induce_of_map (fun x ↦ ⟨⟨x.1.1, hSS₀ x.1.2⟩, by
        have hx : c x.1.1 = a := x.2; dsimp only [c] at hx
        split_ifs at hx with hv; · exact hx
        · exact absurd (hSS₀ x.1.2) hv⟩) (fun _ ↦ rfl) (hf a)
    obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfip
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff_not_exists_isDirectedCycle.mpr ?_⟩
    rintro ⟨C', hC'⟩
    let S : Finset V := (C'.map Subtype.val).toFinset
    obtain ⟨C_S, hCS_cyc, hmap_S⟩ :=
      isDirectedCycle_lift_induce hC'.map_subtypeVal (fun v hv ↦ List.mem_toFinset.mpr hv)
    have hcS := isAcyclic_iff_not_exists_isDirectedCycle.mp ((Set.mem_iInter.mp hc S) a)
    obtain ⟨C'', hC'', -⟩ := isDirectedCycle_lift_induce hCS_cyc
      (S := (fun x : S ↦ c x.1) ⁻¹' {a}) fun x hx ↦ by
      have hxC : x.1 ∈ C_S.map Subtype.val := List.mem_map_of_mem (f := Subtype.val) hx
      rw [hmap_S] at hxC; obtain ⟨y, _, hy⟩ := List.mem_map.mp hxC
      change c x.1 = a; rw [← hy]; exact y.2
    exact hcS ⟨C'', hC''⟩

/-- Compactness threshold for `Digraph.echromaticNumber` via finite induced subdigraphs. -/
theorem le_echromaticNumber_iff_exists_finset {D : Digraph V} {n : ℕ} :
    (n : ℕ∞) ≤ D.echromaticNumber ↔
      ∃ S : Finset V, (n : ℕ∞) ≤ (D.induce (S : Set V)).echromaticNumber := by
  refine ⟨fun hn ↦ ?_, fun ⟨S, hS⟩ ↦ hS.trans (echromaticNumber_induce_le D (S : Set V))⟩
  cases n with
  | zero => exact ⟨∅, by simp⟩
  | succ m =>
    have hnot : ¬ D.AcyclicColorable m := by
      rw [← echromaticNumber_le_iff_acyclicColorable, not_le]
      exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)).trans_le hn
    have hex : ∃ S : Finset V, ¬ (D.induce (S : Set V)).AcyclicColorable m := by
      by_contra hall; push Not at hall
      exact hnot (acyclicColorable_iff_forall_finset_induce.mpr hall)
    obtain ⟨S, hS⟩ := hex; rw [← echromaticNumber_le_iff_acyclicColorable, not_le] at hS
    exact ⟨S, by rwa [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top m)]⟩

/-- Compactness threshold via finite `chromaticNumber` for loopless digraphs. -/
theorem IsLoopless.le_echromaticNumber_iff_exists_finset_chromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {n : ℕ} :
    (n : ℕ∞) ≤ D.echromaticNumber ↔
      ∃ S : Finset V, n ≤ (D.induce (S : Set V)).chromaticNumber := by
  rw [le_echromaticNumber_iff_exists_finset]
  exact exists_congr fun S ↦ by
    rw [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce (S : Set V)), Nat.cast_le]

end CycleAndCompactness

/-! ### 4. Strongly Connected Component Maximum Formula -/

section SCCMaximum
variable {V : Type*}

/-- A digraph is `k`-acyclically colorable iff every SCC induces a `k`-acyclically colorable
subdigraph. -/
theorem acyclicColorable_iff_scc_induce {D : Digraph V} {k : ℕ} :
    D.AcyclicColorable k ↔ ∀ C : D.SCC, (D.induce C.carrier).AcyclicColorable k := by
  refine ⟨fun h C ↦ h.induce C.carrier, fun hscc ↦ ?_⟩
  classical
  choose f hf using fun C : D.SCC ↦ acyclicColorable_iff.mp (hscc C)
  let c : V → Fin k := fun v ↦ f (D.toSCC v) ⟨v, SCC.mem_carrier_self D v⟩
  have hagree : ∀ (C : D.SCC) (w : V) (hw : w ∈ C.carrier), c w = f C ⟨w, hw⟩ := fun C w hw ↦ by
    cases hw; rfl
  refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr fun x hxx ↦ ?_⟩
  let E := D.induce (c ⁻¹' {a}); let C₀ := D.toSCC x.1
  have hlift_rt : ∀ {y z : ↥(c ⁻¹' {a})},
      ReflTransGen E.Adj y z → ReflTransGen D.Adj y.1 z.1 := fun hyz ↦ by
    induction hyz with | refl => exact .refl | tail _ h ih => exact ih.tail (induce_adj.mp h)
  refine false_of_closed_walk_lift (D := D) Subtype.val (fun h ↦ induce_adj.mp h)
    (hf C₀ a) hxx fun y hxy hyx ↦ ?_
  have hy_mem : y.1 ∈ C₀.carrier := SCC.mem_carrier_of_reflTransGen_between
    (SCC.mem_carrier_self D x.1) (SCC.mem_carrier_self D x.1) (hlift_rt hxy) (hlift_rt hyx)
  refine ⟨hy_mem, ?_⟩; change f C₀ ⟨y.1, hy_mem⟩ = a; rw [← hagree C₀ y.1 hy_mem]; exact y.2

/-- Extended dichromatic number equals `⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber`. -/
theorem echromaticNumber_eq_iSup_scc_induce (D : Digraph V) :
    D.echromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber := by
  refine le_antisymm ?_ (iSup_le fun C ↦ echromaticNumber_induce_le D C.carrier)
  set s := ⨆ C : D.SCC, (D.induce C.carrier).echromaticNumber
  by_cases hs : s = ⊤; · simp [hs]
  have hs_le : ∀ C : D.SCC, (D.induce C.carrier).AcyclicColorable s.toNat := fun C ↦ by
    rw [← echromaticNumber_le_iff_acyclicColorable, ENat.natCast_toNat hs]
    exact le_iSup (fun C' : D.SCC ↦ (D.induce C'.carrier).echromaticNumber) C
  have hcol := (acyclicColorable_iff_scc_induce.mpr hs_le).echromaticNumber_le
  rwa [ENat.natCast_toNat hs] at hcol

/-- Finite loopless `chromaticNumber` equals the supremum over all SCCs `C : D.SCC`. -/
theorem chromaticNumber_eq_iSup_scc_induce [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber = ⨆ C : D.SCC, (D.induce C.carrier).chromaticNumber := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  by_cases hV : Nonempty V
  · have : Nonempty D.SCC := ⟨D.toSCC (Classical.arbitrary V)⟩
    refine le_antisymm ?_ (ciSup_le fun C ↦ chromaticNumber_induce_le hD C.carrier)
    refine (chromaticNumber_le_iff_acyclicColorable hD).mpr (acyclicColorable_iff_scc_induce.mpr
      fun C ↦ (chromaticNumber_le_iff_acyclicColorable (hD.induce C.carrier)).mp ?_)
    exact le_ciSup (Set.finite_range fun C' : D.SCC ↦
      (D.induce C'.carrier).chromaticNumber).bddAbove C
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have : IsEmpty D.SCC := ⟨fun C ↦ IsEmpty.false (D.toSCC_surjective C).choose⟩
    rw [chromaticNumber_of_isEmpty, ciSup_of_empty]; rfl

/-- Every finite nonempty loopless digraph has an SCC attaining its chromatic number. -/
theorem exists_scc_induce_chromaticNumber_eq [Finite V] [Nonempty V] {D : Digraph V}
    (hD : D.IsLoopless) :
    ∃ C : D.SCC, (D.induce C.carrier).chromaticNumber = D.chromaticNumber := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  have : Nonempty D.SCC := ⟨D.toSCC (Classical.arbitrary V)⟩
  obtain ⟨C, hC⟩ := exists_eq_ciSup_of_finite
    (f := fun C : D.SCC ↦ (D.induce C.carrier).chromaticNumber)
  exact ⟨C, hC.trans (chromaticNumber_eq_iSup_scc_induce hD).symm⟩

end SCCMaximum

/-! ### 5. BFS Distance-Layer Halving Bounds -/

section DistanceLayerHalving
variable {V : Type*}

/-- If every out-distance layer `D.distLayer v i` of a strongly connected digraph `D` is
`k`-acyclically colorable, then `D` is `(2 * k)`-acyclically colorable. -/
theorem IsStronglyConnected.acyclicColorable_two_mul_of_distLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) {k : ℕ}
    (hc : ∀ i : ℕ, (D.induce (D.distLayer v i)).AcyclicColorable k) :
    D.AcyclicColorable (2 * k) := by
  classical
  choose f hf using fun i : ℕ ↦ acyclicColorable_iff.mp (hc i)
  let cPair : V → Fin 2 × Fin k := fun w ↦
    (⟨D.dist v w % 2, Nat.mod_lt _ (by decide)⟩,
      f (D.dist v w) ⟨w, (hD.mem_distLayer_iff_dist).mpr rfl⟩)
  let c : V → Fin (2 * k) := finProdFinEquiv ∘ cPair
  refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr fun x hxx ↦ ?_⟩
  let E := D.induce (c ⁻¹' {a})
  have hdist_adj : ∀ {y z : ↥(c ⁻¹' {a})}, E.Adj y z → D.dist v z.1 ≤ D.dist v y.1 := by
    intro y z hyz; have htri := hD.dist_triangle v y.1 z.1
    have hstep := hD.dist_le_of_adj (induce_adj.mp hyz)
    have hmod : D.dist v y.1 % 2 = D.dist v z.1 % 2 :=
      congrArg (fun p ↦ p.1.1) (finProdFinEquiv.injective (y.2.trans z.2.symm))
    omega
  have hdist_mono : ∀ {y z : ↥(c ⁻¹' {a})},
      ReflTransGen E.Adj y z → D.dist v z.1 ≤ D.dist v y.1 := fun hyz ↦ by
    induction hyz with | refl => exact le_rfl | tail _ h ih => exact (hdist_adj h).trans ih
  let i := D.dist v x.1; let b : Fin k := (cPair x.1).2
  refine false_of_closed_walk_lift (D := D) Subtype.val (fun h ↦ induce_adj.mp h)
    (hf i b) hxx fun y hxy hyx ↦ ?_
  have hy_mem : y.1 ∈ D.distLayer v i :=
    (hD.mem_distLayer_iff_dist).mpr (le_antisymm (hdist_mono hxy) (hdist_mono hyx))
  have hagree : ∀ (j : ℕ) (w : V) (hw : w ∈ D.distLayer v j),
      D.dist v w = j → f j ⟨w, hw⟩ = (cPair w).2 := fun j w hw hj ↦ by cases hj; rfl
  refine ⟨hy_mem, ?_⟩; change f i ⟨y.1, hy_mem⟩ = b
  rw [hagree i y.1 hy_mem ((hD.mem_distLayer_iff_dist).mp hy_mem)]
  exact congrArg Prod.snd (finProdFinEquiv.injective (y.2.trans x.2.symm))

/-- `D.echromaticNumber` is at most twice the supremum over out-distance layers. -/
theorem IsStronglyConnected.echromaticNumber_le_two_mul_iSup_distLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) :
    D.echromaticNumber ≤ 2 * ⨆ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber := by
  set s := ⨆ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber
  by_cases hs : s = ⊤; · simp [hs]
  have hs_le : ∀ i : ℕ, (D.induce (D.distLayer v i)).AcyclicColorable s.toNat := fun i ↦ by
    rw [← echromaticNumber_le_iff_acyclicColorable, ENat.natCast_toNat hs]
    exact le_iSup (fun j : ℕ ↦ (D.induce (D.distLayer v j)).echromaticNumber) i
  have hcol := (hD.acyclicColorable_two_mul_of_distLayer v hs_le).echromaticNumber_le
  rwa [Nat.cast_mul, Nat.cast_ofNat, ENat.natCast_toNat hs] at hcol

/-- `D.echromaticNumber` is at most twice the supremum over in-distance layers. -/
theorem IsStronglyConnected.echromaticNumber_le_two_mul_iSup_inDistLayer {D : Digraph V}
    (hD : D.IsStronglyConnected) (v : V) :
    D.echromaticNumber ≤ 2 * ⨆ i : ℕ, (D.induce (D.reverse.distLayer v i)).echromaticNumber := by
  have hrev :=
    (isStronglyConnected_reverse_iff.mpr hD).echromaticNumber_le_two_mul_iSup_distLayer v
  simpa [echromaticNumber_reverse, ← reverse_induce] using hrev

/-- In a finite strongly connected loopless digraph, some out-distance layer satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber`. -/
theorem IsStronglyConnected.exists_distLayer_two_mul_chromaticNumber_ge [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.distLayer v i)).chromaticNumber := by
  let s : Finset ℕ := Finset.range (D.ecc v + 1)
  obtain ⟨i₀, _, hi₀⟩ := s.exists_mem_eq_sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun i ↦ (D.induce (D.distLayer v i)).chromaticNumber
  have hle_all : ∀ i : ℕ, (D.induce (D.distLayer v i)).echromaticNumber ≤
      ((D.induce (D.distLayer v i₀)).chromaticNumber : ℕ∞) := fun i ↦ by
    rw [← natCast_chromaticNumber_eq_echromaticNumber (hloop.induce _), Nat.cast_le]
    by_cases hi : i ≤ D.ecc v
    · rw [← hi₀]; exact Finset.le_sup' (fun j ↦ (D.induce (D.distLayer v j)).chromaticNumber)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · have : IsEmpty ↥(D.distLayer v i) := Set.isEmpty_coe_sort.mpr
        (Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hi (hD.mem_distLayer_le_ecc hw))
      simp [chromaticNumber_of_isEmpty]
  have hmul := (hD.echromaticNumber_le_two_mul_iSup_distLayer v).trans
    (mul_le_mul_right (iSup_le hle_all) 2)
  rw [← natCast_chromaticNumber_eq_echromaticNumber hloop, ← Nat.cast_ofNat (n := 2),
    ← Nat.cast_mul, Nat.cast_le] at hmul
  exact ⟨i₀, hmul⟩

/-- In a finite strongly connected loopless digraph, some in-distance layer satisfies
`D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber`. -/
theorem IsStronglyConnected.exists_inDistLayer_two_mul_chromaticNumber_ge [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (hloop : D.IsLoopless) (v : V) :
    ∃ i : ℕ, D.chromaticNumber ≤ 2 * (D.induce (D.reverse.distLayer v i)).chromaticNumber := by
  obtain ⟨i, hi⟩ :=
    (isStronglyConnected_reverse_iff.mpr hD).exists_distLayer_two_mul_chromaticNumber_ge
      (isLoopless_reverse_iff.mpr hloop) v
  exact ⟨i, by simpa [chromaticNumber_reverse, ← reverse_induce] using hi⟩

end DistanceLayerHalving

/-! ### 6. Minimal Critical Subdigraphs and Long Directed Cycles -/

section MinimalCriticalAndLongCycles
variable {V : Type*}

/-- Every finite subset `S` with `(D.induce S).chromaticNumber ≥ k ≥ 1` in a loopless digraph `D`
contains a minimal nonempty strongly connected `Z ⊆ S` with `(D.induce Z).chromaticNumber = k`. -/
theorem exists_minimal_set_chromaticNumber_ge [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {k : ℕ} (hk : 1 ≤ k) (hS : k ≤ (D.induce S).chromaticNumber) :
    ∃ Z ⊆ S, Z.Nonempty ∧ (D.induce Z).chromaticNumber = k ∧
      (D.induce Z).IsStronglyConnected ∧ ∀ T ⊂ Z, (D.induce T).chromaticNumber < k := by
  classical
  cases nonempty_fintype V; let S₀ : Finset V := S.toFinset
  let cands : Finset (Finset V) :=
    S₀.powerset.filter fun A ↦ k ≤ (D.induce (A : Set V)).chromaticNumber
  have hS₀_mem : S₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by dsimp only [S₀]; rwa [Set.coe_toFinset]⟩
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := cands.exists_min_image Finset.card ⟨S₀, hS₀_mem⟩
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hA₀_mem
  let Z : Set V := (A₀ : Set V)
  have hZ_ge : k ≤ (D.induce Z).chromaticNumber := hA₀_mem.2
  have hZS : Z ⊆ S := fun v hv ↦ by simpa [S₀] using hA₀_mem.1 hv
  have hZ_ne : Z.Nonempty := by
    by_contra hemp
    have : IsEmpty Z := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    have hzero := chromaticNumber_of_isEmpty (D.induce Z); omega
  have hZ_prop : ∀ T ⊂ Z, (D.induce T).chromaticNumber < k := fun T hTZ ↦ by
    by_contra hge; push Not at hge
    let B : Finset V := T.toFinset; have hBT : (B : Set V) = T := Set.coe_toFinset T
    have hBA₀ : B ⊂ A₀ := Finset.coe_ssubset.mp (hBT ▸ hTZ)
    have hle := hA₀_min B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      fun v hv ↦ hA₀_mem.1 (hBA₀.subset hv), hBT.symm ▸ hge⟩)
    have hlt := Finset.card_lt_card hBA₀; omega
  have hZ_eq : (D.induce Z).chromaticNumber = k := by
    obtain ⟨z, hz⟩ := hZ_ne; have hT_lt := hZ_prop (Z \ {z}) (Set.sdiff_singleton_ssubset.mpr hz)
    have hins := hD.chromaticNumber_induce_insert_le z (Z \ {z})
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hz] at hins; omega
  have hZ_sc : (D.induce Z).IsStronglyConnected := by
    have : Nonempty Z := hZ_ne.to_subtype
    obtain ⟨C, hC⟩ := exists_scc_induce_chromaticNumber_eq (hD.induce Z)
    have hTZ : Subtype.val '' C.carrier ⊆ Z := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    have hT_eq : (D.induce (Subtype.val '' C.carrier)).chromaticNumber = k := by
      rw [← hZ_eq, ← hC]; exact (induceInduceIso D Z C.carrier).chromaticNumber_eq.symm
    have hTZ_eq : Subtype.val '' C.carrier = Z := by
      by_contra hne; have hlt := hZ_prop _ (ssubset_iff_subset_ne.mpr ⟨hTZ, hne⟩); omega
    have hC_univ : C.carrier = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨v, hv⟩ ↦ by
      obtain ⟨⟨w, hw⟩, hwC, rfl⟩ := (hTZ_eq.symm ▸ hv : v ∈ Subtype.val '' C.carrier); exact hwC
    exact isStronglyConnected_of_iso (induceUnivIso (D.induce Z))
      (hC_univ ▸ isStronglyConnected_induce_scc C)
  exact ⟨Z, hZS, hZ_ne, hZ_eq, hZ_sc, hZ_prop⟩

private lemma card_outNeighbors_ge_of_minimal [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {Z : Set V} {k : ℕ} (hZ_ge : k ≤ (D.induce Z).chromaticNumber)
    (hZ_min : ∀ T ⊂ Z, (D.induce T).chromaticNumber < k) {z : V} (hz : z ∈ Z) :
    ∃ f : Fin (k - 1) → V, Injective f ∧ ∀ a : Fin (k - 1), f a ∈ Z ∧ D.Adj z (f a) := by
  classical
  have hT_lt := hZ_min (Z \ {z}) (Set.sdiff_singleton_ssubset.mpr hz)
  have hcol : (D.induce (Z \ {z})).AcyclicColorable (k - 1) := by
    rw [← chromaticNumber_le_iff_acyclicColorable (hD.induce _)]; omega
  obtain ⟨c, hc⟩ := acyclicColorable_iff.mp hcol
  have hex : ∀ a : Fin (k - 1), ∃ w ∈ Z \ {z}, ∃ hw : w ∈ Z \ {z},
      c ⟨w, hw⟩ = a ∧ D.Adj z w := fun a ↦ by
    by_contra hnone; push Not at hnone
    let c' : Z → Fin (k - 1) := fun x ↦ if hx : x.1 = z then a else c ⟨x.1, x.2, hx⟩
    have hc_of_ne : ∀ {b} (u : ↥(c' ⁻¹' {b})) (hu : u.1.1 ≠ z),
        c ⟨u.1.1, u.1.2, hu⟩ = b := fun {b} u hu ↦ by
      have hcu : c' u.1 = b := u.2; dsimp only [c'] at hcu
      split_ifs at hcu with huz; · exact absurd huz hu
      · exact hcu
    have hc' : (D.induce Z).IsAcyclicColoring c' := fun b ↦ by
      by_cases hba : b = a
      · subst hba; rw [isAcyclic_iff]; intro x hxx
        let E := (D.induce Z).induce (c' ⁻¹' {b})
        have hno_z : ∀ {u : ↥(c' ⁻¹' {b})}, (∃ w, E.Adj u w) → u.1.1 ≠ z := by
          rintro u ⟨w, huw⟩ huz
          have hadj : D.Adj u.1.1 w.1.1 := induce_adj.mp (induce_adj.mp huw)
          have hne : w.1.1 ≠ z := huz ▸ (hD.ne_of_adj hadj).symm
          exact hnone w.1.1 ⟨w.1.2, hne⟩ ⟨w.1.2, hne⟩ (hc_of_ne w hne) (huz ▸ hadj)
        refine false_of_closed_walk_lift (D := D) (fun u : ↥(c' ⁻¹' {b}) ↦ u.1.1)
          (fun h ↦ induce_adj.mp (induce_adj.mp h)) (hc b) hxx fun y _ hyx ↦ ?_
        have hex_edge : ∃ w, E.Adj y w := by
          rcases hyx.cases_head with rfl | ⟨w, hyw, _⟩
          · obtain ⟨w, hxw, _⟩ := TransGen.head'_iff.mp hxx; exact ⟨w, hxw⟩
          · exact ⟨w, hyw⟩
        have hy_mem : y.1.1 ∈ Z \ {z} := ⟨y.1.2, hno_z hex_edge⟩
        exact ⟨hy_mem, hc_of_ne y hy_mem.2⟩
      · have hne_z : ∀ u : ↥(c' ⁻¹' {b}), u.1.1 ≠ z := fun u hu ↦ by
          have hcu : c' u.1 = b := u.2; dsimp only [c'] at hcu
          split_ifs at hcu with huz; · exact hba hcu.symm
          · exact huz hu
        exact isAcyclic_induce_induce_of_map (S₂ := Z \ {z}) (T₂ := c ⁻¹' {b})
          (fun u ↦ ⟨⟨u.1.1, u.1.2, hne_z u⟩, hc_of_ne u (hne_z u)⟩) (fun _ ↦ rfl) (hc b)
    have hle : (D.induce Z).chromaticNumber ≤ k - 1 :=
      (chromaticNumber_le_iff_acyclicColorable (hD.induce Z)).mpr ⟨c', hc'⟩
    omega
  choose f hf_mem _ hf_col hf_adj using hex
  exact ⟨f, fun a b hab ↦ by rw [← hf_col a, ← hf_col b]; congr 1; exact Subtype.ext hab,
    fun a ↦ ⟨(hf_mem a).1, hf_adj a⟩⟩

/-- **Long directed cycle theorem (finite loopless case)**: every finite loopless digraph `D` with
`k ≤ D.chromaticNumber` (`2 ≤ k`) contains a directed cycle of length at least `k`. -/
theorem IsLoopless.exists_isDirectedCycle_length_ge_of_le_chromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : k ≤ D.chromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length := by
  classical
  cases nonempty_fintype V
  obtain ⟨Z, -, hZ_ne, hZ_eq, -, hZ_min⟩ := exists_minimal_set_chromaticNumber_ge hD
    (by omega : 1 ≤ k) ((induceUnivIso D).chromaticNumber_eq.symm ▸ hchi)
  obtain ⟨z₀, hz₀⟩ := hZ_ne; let Zfin : Finset V := Z.toFinset
  let lens : Finset ℕ := (Finset.range (Zfin.card + 1)).filter fun m ↦
    ∃ P : List V, D.IsDirectedPath P ∧ (∀ w ∈ P, w ∈ Z) ∧ P.length = m
  have h1_mem : 1 ∈ lens := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_pos.mpr ⟨z₀, Set.mem_toFinset.mpr hz₀⟩)),
      [z₀], isDirectedPath_singleton D z₀, fun _ hw ↦ (List.mem_singleton.mp hw) ▸ hz₀, rfl⟩
  obtain ⟨P, hP, hPZ, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1_mem⟩)).2
  let v := P.getLast hP.ne_nil
  have hmax_adj : ∀ w ∈ Z, D.Adj v w → w ∈ P := fun w hwZ hvw ↦ by
    by_contra hwP; let P' := P ++ [w]
    have hP' : D.IsDirectedPath P' := ⟨List.append_ne_nil_of_left_ne_nil hP.ne_nil [w],
      hP.nodup.append (List.nodup_singleton w) (List.disjoint_singleton.mpr hwP), by
        rw [List.isChain_append]; refine ⟨hP.isChain, List.isChain_singleton w, fun x hx y hy ↦ ?_⟩
        rw [show x = v by simpa [v, List.getLast?_eq_some_getLast hP.ne_nil] using hx.symm,
          show y = w by simpa using hy.symm]; exact hvw⟩
    have hP'Z : ∀ u ∈ P', u ∈ Z := fun u hu ↦
      (List.mem_append.mp hu).elim (hPZ u) fun h ↦ (List.mem_singleton.mp h) ▸ hwZ
    have hP'len_le : P'.length ≤ Zfin.card := by
      rw [← List.toFinset_card_of_nodup hP'.nodup]
      exact Finset.card_le_card fun u hu ↦ Set.mem_toFinset.mpr (hP'Z u (List.mem_toFinset.mp hu))
    have hle := Finset.le_max' lens P'.length <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hP'len_le), P', hP', hP'Z, rfl⟩
    simp only [P', List.length_append, List.length_singleton, hPlen] at hle; omega
  obtain ⟨f, hfinj, hfprop⟩ :=
    card_outNeighbors_ge_of_minimal hD hZ_eq.ge hZ_min (hPZ v (List.getLast_mem hP.ne_nil))
  let N : Finset V := P.toFinset.filter fun w ↦ D.Adj v w
  have hN_card : k - 1 ≤ N.card := by
    have hsub : Finset.univ.image f ⊆ N := fun w hw ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (hmax_adj (f a) (hfprop a).1 (hfprop a).2), (hfprop a).2⟩
    simpa [Finset.card_image_of_injective _ hfinj] using Finset.card_le_card hsub
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    N.exists_min_image (fun w ↦ P.idxOf w) (Finset.card_pos.mp (by omega))
  let j := P.idxOf w₀
  have hj_lt : j < P.length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hw₀_mem).1)
  let C := P.drop j
  have hC_path : D.IsDirectedPath C := hP.drop hj_lt; have hC_ne := hC_path.ne_nil
  have hC_head : C.head hC_ne = w₀ := by
    rw [List.head_eq_getElem_zero]; simp only [C, List.getElem_drop, Nat.add_zero]
    exact List.getElem_idxOf hj_lt
  have hC_last : C.getLast hC_ne = v := by
    rw [List.getLast_eq_getElem]; simp only [C, List.length_drop, List.getElem_drop,
      show j + (P.length - j - 1) = P.length - 1 by omega]
    exact (List.getLast_eq_getElem hP.ne_nil).symm
  have hN_sub : insert v N ⊆ C.toFinset := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact List.mem_toFinset.mpr (hC_last ▸ List.getLast_mem hC_ne)
    · have hwP : w ∈ P := List.mem_toFinset.mp (Finset.mem_filter.mp hwN).1
      have hw_idx_lt : P.idxOf w < P.length := List.idxOf_lt_length_of_mem hwP
      have hj_le : j ≤ P.idxOf w := hw₀_min w hwN
      rw [← List.getElem_idxOf hw_idx_lt, List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨P.idxOf w - j, by simp [C]; omega, ?_⟩
      simp only [C, List.getElem_drop]; congr 1; omega
  have hC_len : k ≤ C.length := by
    have h1 := Finset.card_insert_of_notMem
      (fun hvN ↦ hD.not_adj_self v (Finset.mem_filter.mp hvN).2 : v ∉ N)
    have h2 := Finset.card_le_card hN_sub; have h3 := List.toFinset_card_le C; omega
  exact ⟨C, ⟨hC_ne, hC_path.nodup, hC_path.isChain,
    by rw [hC_last, hC_head]; exact (Finset.mem_filter.mp hw₀_mem).2⟩, hC_len⟩

/-- **Long directed cycle theorem (arbitrary loopless digraphs)**: every loopless digraph `D` with
`(k : ℕ∞) ≤ D.echromaticNumber` (`2 ≤ k`) contains a directed cycle of length at least `k`. -/
theorem IsLoopless.exists_isDirectedCycle_length_ge_of_le_echromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : (k : ℕ∞) ≤ D.echromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length := by
  obtain ⟨S, hS⟩ := hD.le_echromaticNumber_iff_exists_finset_chromaticNumber.mp hchi
  obtain ⟨C, hC, hlen⟩ :=
    (hD.induce (S : Set V)).exists_isDirectedCycle_length_ge_of_le_chromaticNumber hk hS
  exact ⟨C.map Subtype.val, hC.map_subtypeVal, by simpa using hlen⟩

/-- `ArrowWalk.IsCycle` variant of the finite long directed cycle theorem. -/
theorem IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_chromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : k ≤ D.chromaticNumber) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ k ≤ c.length := by
  obtain ⟨C, hC, hlen⟩ := hD.exists_isDirectedCycle_length_ge_of_le_chromaticNumber hk hchi
  obtain ⟨v, c, hc, hceq⟩ := hC.exists_arrowWalk_isCycle; exact ⟨v, c, hc, hceq ▸ hlen⟩

/-- `ArrowWalk.IsCycle` variant of the arbitrary-vertex long directed cycle theorem. -/
theorem IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_echromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : (k : ℕ∞) ≤ D.echromaticNumber) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ k ≤ c.length := by
  obtain ⟨C, hC, hlen⟩ := hD.exists_isDirectedCycle_length_ge_of_le_echromaticNumber hk hchi
  obtain ⟨v, c, hc, hceq⟩ := hC.exists_arrowWalk_isCycle; exact ⟨v, c, hc, hceq ▸ hlen⟩

end MinimalCriticalAndLongCycles

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuous `Fin 3` witness on `cycleFinThree`: loopless, strongly connected, dichromatic
number `2`, layer chromatic numbers `≤ 1` (attaining `2 = 2 * 1`), and a `3`-cycle. -/
theorem cycleFinThree_dichromatic_witness :
    cycleFinThree.IsLoopless ∧ cycleFinThree.IsStronglyConnected ∧
      cycleFinThree.echromaticNumber = 2 ∧ cycleFinThree.chromaticNumber = 2 ∧
      (∀ i : ℕ, (cycleFinThree.induce (cycleFinThree.distLayer 0 i)).chromaticNumber ≤ 1) ∧
      cycleFinThree.IsDirectedCycle ([0, 1, 2] : List (Fin 3)) ∧
      2 ≤ ([0, 1, 2] : List (Fin 3)).length := by
  have hloop : cycleFinThree.IsLoopless := fun v hv ↦ by fin_cases v <;> simp at hv
  have hsc := isStronglyConnected_cycleFinThree
  have hnot1 : ¬ cycleFinThree.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, isAcyclic_iff]
    have h01 : cycleFinThree.Adj 0 1 := by simp
    have h12 : cycleFinThree.Adj 1 2 := by simp
    have h20 : cycleFinThree.Adj 2 0 := by simp
    exact fun h ↦ h 0 (((TransGen.single h01).tail h12).tail h20)
  have hcol2 : cycleFinThree.AcyclicColorable 2 := by
    let c : Fin 3 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr fun x hxx ↦ ?_⟩
    have hlt : ∀ {u v : ↥(c ⁻¹' {a})},
        (cycleFinThree.induce (c ⁻¹' {a})).Adj u v → u.1.1 < v.1.1 := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv; have hadj : cycleFinThree.Adj u v := induce_adj.mp huv
      have hu' : c u = a := hu; have hv' : c v = a := hv
      fin_cases a <;> fin_cases u <;> fin_cases v <;> simp_all [c]
    have htg : ∀ {u v : ↥(c ⁻¹' {a})},
        TransGen (cycleFinThree.induce (c ⁻¹' {a})).Adj u v → u.1.1 < v.1.1 := fun huv ↦ by
      induction huv with | single h => exact hlt h | tail _ h ih => exact ih.trans (hlt h)
    exact Nat.lt_irrefl x.1.1 (htg hxx)
  have hechi : cycleFinThree.echromaticNumber = 2 :=
    (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩
  have hlayer : ∀ i : ℕ,
      (cycleFinThree.induce (cycleFinThree.distLayer 0 i)).chromaticNumber ≤ 1 := fun i ↦ by
    rw [chromaticNumber_le_iff_acyclicColorable (hloop.induce _), acyclicColorable_one_iff,
      isAcyclic_iff]
    intro x hxx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : cycleFinThree.Adj x.1 y.1 := induce_adj.mp hxy
    have hd2 : cycleFinThree.dist 0 2 = 2 := by
      have h02 : cycleFinThree.dist 0 2 ≤ 2 := (hsc.dist_triangle 0 1 2).trans
        (add_le_add (hsc.dist_le_of_adj (by simp)) (hsc.dist_le_of_adj (by simp)))
      have hpos : 0 < cycleFinThree.dist 0 2 := hsc.dist_pos_of_ne (by decide)
      have hne1 : cycleFinThree.dist 0 2 ≠ 1 :=
        mt hsc.dist_eq_one_iff.mp (by simp)
      omega
    have hd : ∀ w : Fin 3, cycleFinThree.dist 0 w = w.1 := fun w ↦ by
      fin_cases w; · exact dist_self cycleFinThree 0
      · exact hsc.dist_eq_one_of_adj_of_ne (by simp) (by decide)
      · exact hd2
    exact hloop x.1 ((Fin.ext ((hd x.1).symm.trans (((hsc.mem_distLayer_iff_dist).mp x.2).trans
      (((hsc.mem_distLayer_iff_dist).mp y.2).symm.trans (hd y.1))))) ▸ hadj)
  exact ⟨hloop, hsc, hechi, by rw [chromaticNumber_def, hechi]; rfl, hlayer,
    ⟨by simp, by decide, by simp [List.isChain_cons_cons], by simp⟩, by simp⟩

/-- Non-vacuous `SimpleGraph.toDigraph` witness on `⊤ : SimpleGraph (Fin 3)`. -/
theorem completeSimpleGraph_fin_three_dichromatic_witness :
    ((⊤ : SimpleGraph (Fin 3)).toDigraph).chromaticNumber = 3 ∧
      ((⊤ : SimpleGraph (Fin 3)).toDigraph).IsLoopless ∧
      ∃ C : List (Fin 3),
        ((⊤ : SimpleGraph (Fin 3)).toDigraph).IsDirectedCycle C ∧ 3 ≤ C.length := by
  have hchi : ((⊤ : SimpleGraph (Fin 3)).toDigraph).chromaticNumber = 3 := by
    rw [SimpleGraph.toDigraph_chromaticNumber, SimpleGraph.chromaticNumber_top]; simp
  have hloop := SimpleGraph.isLoopless_toDigraph (⊤ : SimpleGraph (Fin 3))
  exact ⟨hchi, hloop, hloop.exists_isDirectedCycle_length_ge_of_le_chromaticNumber (k := 3)
    (by decide) hchi.ge⟩

/-- Non-strongly-connected witness on `twoCycleWithTailFinThree`. -/
theorem twoCycleWithTailFinThree_scc_chromatic_witness :
    ¬ twoCycleWithTailFinThree.IsStronglyConnected ∧ twoCycleWithTailFinThree.IsLoopless ∧
      twoCycleWithTailFinThree.chromaticNumber = 2 ∧
      (twoCycleWithTailFinThree.induce
        (twoCycleWithTailFinThree.toSCC 0).carrier).chromaticNumber = 2 := by
  have hloop : twoCycleWithTailFinThree.IsLoopless := fun v hv ↦ by fin_cases v <;> simp at hv
  have hnot_sc : ¬ twoCycleWithTailFinThree.IsStronglyConnected := fun hsc ↦ by
    have hinv : ∀ {u v : Fin 3}, ReflTransGen twoCycleWithTailFinThree.Adj u v →
        u = 0 ∨ u = 1 → v = 0 ∨ v = 1 := fun huv hu ↦ by
      induction huv with
      | refl => exact hu | tail _ hxy ih => rcases ih with rfl | rfl <;> simp_all
    rcases hinv (hsc 0 2) (.inl rfl) with h | h <;> exact absurd h (by decide)
  have hnot1 : ¬ twoCycleWithTailFinThree.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, isAcyclic_iff]
    have h01 : twoCycleWithTailFinThree.Adj 0 1 := by simp
    have h10 : twoCycleWithTailFinThree.Adj 1 0 := by simp
    exact fun h ↦ h 0 ((TransGen.single h01).tail h10)
  have hcol2 : twoCycleWithTailFinThree.AcyclicColorable 2 := by
    let c : Fin 3 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff.mpr ?_⟩
    rintro ⟨x, hx⟩ hxx; obtain ⟨⟨y, hy⟩, hxy, -⟩ := TransGen.head'_iff.mp hxx
    have hadj : twoCycleWithTailFinThree.Adj x y := induce_adj.mp hxy
    have hx' : c x = a := hx; have hy' : c y = a := hy
    fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all [c]
  have hchi : twoCycleWithTailFinThree.chromaticNumber = 2 := by
    rw [chromaticNumber_def, (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩]; rfl
  have h01_scc : (1 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 0).carrier := by
    rw [SCC.mem_carrier, toSCC_eq_iff]; exact ⟨.single (by simp), .single (by simp)⟩
  have hscc_ge : 2 ≤ (twoCycleWithTailFinThree.induce
      (twoCycleWithTailFinThree.toSCC 0).carrier).chromaticNumber := by
    by_contra hlt; push Not at hlt
    have h1 := (chromaticNumber_le_iff_acyclicColorable (n := 1)
      (hloop.induce (twoCycleWithTailFinThree.toSCC 0).carrier)).mp (by omega)
    rw [acyclicColorable_one_iff, isAcyclic_iff] at h1
    exact h1 ⟨0, SCC.mem_carrier_self _ 0⟩
      ((TransGen.single (induce_adj.mpr (by simp) : (twoCycleWithTailFinThree.induce
        (twoCycleWithTailFinThree.toSCC 0).carrier).Adj ⟨0, SCC.mem_carrier_self _ 0⟩
        ⟨1, h01_scc⟩)).tail (induce_adj.mpr (by simp)))
  exact ⟨hnot_sc, hloop, hchi, le_antisymm ((chromaticNumber_induce_le hloop
    (twoCycleWithTailFinThree.toSCC 0).carrier).trans hchi.le) hscc_ge⟩

/-- Sharpness witness for looplessness: `diagDigraph (Fin 2)` fails `IsLoopless` and has
`echromaticNumber = ⊤` (`chromaticNumber = 0`), yet no directed cycle of length `≥ 2`. -/
theorem diagDigraph_fin_two_loopless_sharpness :
    ¬ (diagDigraph (Fin 2)).IsLoopless ∧
      (2 : ℕ∞) ≤ (diagDigraph (Fin 2)).echromaticNumber ∧
      (diagDigraph (Fin 2)).chromaticNumber = 0 ∧
      ¬ ∃ C : List (Fin 2), (diagDigraph (Fin 2)).IsDirectedCycle C ∧ 2 ≤ C.length := by
  have hnloop : ¬ (diagDigraph (Fin 2)).IsLoopless := fun h ↦ h 0 rfl
  have hechi_top : (diagDigraph (Fin 2)).echromaticNumber = ⊤ := by
    by_contra hne; obtain ⟨n, hn⟩ := echromaticNumber_ne_top_iff.mp hne; exact hnloop hn.isLoopless
  have hnocyc : ¬ ∃ C : List (Fin 2), (diagDigraph (Fin 2)).IsDirectedCycle C ∧ 2 ≤ C.length := by
    rintro ⟨C, hC, hlen⟩
    have h0 : C[0]'(by omega) = C[1]'(by omega) :=
      List.isChain_iff_getElem.mp hC.isChain 0 (by omega)
    exact (by simp : (⟨0, by omega⟩ : Fin C.length) ≠ ⟨1, by omega⟩)
      (List.nodup_iff_injective_getElem.mp hC.nodup h0)
  exact ⟨hnloop, by rw [hechi_top]; exact le_top, by simp [chromaticNumber_def, hechi_top], hnocyc⟩

end Witnesses

end Digraph
