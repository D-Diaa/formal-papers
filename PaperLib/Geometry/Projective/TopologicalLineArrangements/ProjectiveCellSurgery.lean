module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.CellularDecomposition
public import TauCeti.Combinatorics.PolygonalComplex.FaceReindex
public import TauCeti.Combinatorics.PolygonalComplex.SplitFace.Link
public import TauCeti.Combinatorics.PolygonalComplex.Subdivide

/-!
# Combinatorial Surface Surgery for Projective Cellulations

This module provides elementary combinatorial surgery operations and invariant formulas on finite
polygonal surface models (`TauCeti.SurfaceModel`), including face boundary lists, edge addition,
edge subdivision, face splitting at arbitrary corner pairs, combined split-and-subdivide steps,
pocket peeling, nested chord peeling, and the subdivided single-face $\mathbb{RP}^2$ cycle.

## Main definitions

- `PaperLib.LineArrangement.faceSides`, `PaperLib.LineArrangement.faceCorners`: boundary dart
  and corner-vertex lists of a face.
- `PaperLib.LineArrangement.splitFaceAt`, `PaperLib.LineArrangement.splitAndRotate`,
  `PaperLib.LineArrangement.splitAndSubdivide`: splitting a face between two arbitrary corner
  indices, rotating the resulting faces, and subdividing the newly inserted chord.

## Main results

- `PaperLib.LineArrangement.vertexDegree_addEdge`,
  `PaperLib.LineArrangement.vertexDegree_subdivide_some`,
  `PaperLib.LineArrangement.vertexDegree_subdivide_none`: vertex degree updates under graph edge
  addition and edge subdivision.
- `PaperLib.LineArrangement.eulerChar_splitAndSubdivide`,
  `PaperLib.LineArrangement.isOrientable_splitAndSubdivide_iff`,
  `PaperLib.LineArrangement.boundaryDarts_splitAndSubdivide_of_empty`: topological invariance under
  split-and-subdivide surgery.
- `PaperLib.LineArrangement.peelPocket`, `PaperLib.LineArrangement.peelChords`: inductive
  chord-peeling lemmas preserving Euler characteristic, non-orientability, closedness, and
  face-size lower bounds.
- `PaperLib.LineArrangement.baseProjectiveCycle`: subdividing `TauCeti.SurfaceModel.projectivePlane`
  into a single `2 * m`-gon face with `m` degree-`2` vertices visited twice in cyclic order.

## References

- E. Melchior, *Über Vielseite der projektiven Ebene*, Deutsche Mathematik 5 (1941), 461–475.
- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
- B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, Baltimore, MD,
  2001, Chapter 3, ISBN 978-0-8018-6689-0.
-/

public section

namespace PaperLib.LineArrangement

open TauCeti

universe u v w

section FaceLists

/-- The cyclic list of boundary darts of a face `f` in a polygonal complex `C`. -/
def faceSides (C : PolygonalComplex.{u, v, w}) (f : C.Face) : List C.graph.E :=
  List.ofFn (C.side f)

/-- The cyclic list of corner vertices of a face `f` in a polygonal complex `C`. -/
def faceCorners (C : PolygonalComplex.{u, v, w}) (f : C.Face) : List C.graph.V :=
  List.ofFn fun i : Fin (C.sides f) ↦ C.cornerVertex ⟨f, i⟩

/-- Length of `PaperLib.LineArrangement.faceSides`. -/
@[simp]
lemma length_faceSides (C : PolygonalComplex.{u, v, w}) (f : C.Face) :
    (faceSides C f).length = C.sides f :=
  List.length_ofFn

/-- Length of `PaperLib.LineArrangement.faceCorners`. -/
@[simp]
lemma length_faceCorners (C : PolygonalComplex.{u, v, w}) (f : C.Face) :
    (faceCorners C f).length = C.sides f :=
  List.length_ofFn

/-- The corner-vertex list of a face is the image of its boundary-dart list under `src`. -/
lemma faceCorners_eq_map_src (C : PolygonalComplex.{u, v, w}) (f : C.Face) :
    faceCorners C f = (faceSides C f).map C.graph.src := by
  unfold faceCorners faceSides
  rw [List.map_ofFn]
  congr 1
  funext i
  change C.cornerVertex ⟨f, i⟩ = C.graph.src (C.side f i)
  rw [← C.outgoing_def ⟨f, i⟩, C.src_outgoing]

private lemma getElem_faceSides (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (i : ℕ) (hi : i < (faceSides C f).length) :
    (faceSides C f)[i] = C.side f ⟨i, (length_faceSides C f) ▸ hi⟩ := by
  simp [faceSides]

private lemma getElem_faceCorners (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (i : ℕ) (hi : i < (faceCorners C f).length) :
    (faceCorners C f)[i] = C.cornerVertex ⟨f, ⟨i, (length_faceCorners C f) ▸ hi⟩⟩ := by
  simp [faceCorners]

end FaceLists

section GraphDegrees

/-- Vertex degree after adding a single undirected edge between `x` and `y`. -/
lemma vertexDegree_addEdge (Γ : SerreGraph.{u, v}) [Finite Γ.E] [DecidableEq Γ.V]
    (x y v : Γ.V) :
    (Γ.addEdge x y).vertexDegree v =
      Γ.vertexDegree v + (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  classical
  rw [SerreGraph.vertexDegree_def, SerreGraph.vertexDegree_def]
  let eqv : {e : (Γ.addEdge x y).E // (Γ.addEdge x y).src e = v} ≃
      {e : Γ.E // Γ.src e = v} ⊕ {b : Bool // cond b x y = v} :=
    { toFun := fun ⟨e, he⟩ ↦ match e with
        | .inl d => .inl ⟨d, he⟩
        | .inr b => .inr ⟨b, he⟩
      invFun := fun
        | .inl ⟨d, hd⟩ => ⟨.inl d, hd⟩
        | .inr ⟨b, hb⟩ => ⟨.inr b, hb⟩
      left_inv := fun ⟨e, _⟩ ↦ by cases e <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨d, _⟩ | ⟨b, _⟩ <;> rfl }
  rw [Nat.card_congr eqv, Nat.card_sum]
  have hbool : Nat.card {b : Bool // cond b x y = v} =
      (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv]
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp only [hx, hy, ↓reduceIte, Finset.filter_insert, Bool.cond_true,
        Finset.filter_singleton, Bool.cond_false, Finset.card_insert_of_notMem,
        Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.card_singleton]
    · simp only [hx, hy, ↓reduceIte, Finset.filter_insert, Bool.cond_true,
        Finset.filter_singleton, Bool.cond_false, Finset.card_insert_of_notMem,
        Finset.notMem_empty, not_false_eq_true, Finset.card_empty, add_zero]
    · simp only [hx, hy, ↓reduceIte, Finset.filter_insert, Bool.cond_true,
        Finset.filter_singleton, Bool.cond_false, Finset.card_singleton, zero_add]
    · simp only [hx, hy, ↓reduceIte, Finset.filter_insert, Bool.cond_true,
        Finset.filter_singleton, Bool.cond_false, Finset.card_empty]
  omega

/-- Subdividing an edge preserves the degree of every original vertex. -/
lemma vertexDegree_subdivide_some (Γ : SerreGraph.{u, v}) [DecidableEq Γ.E]
    (a : Γ.E) (v : Γ.V) :
    (Γ.subdivide a).vertexDegree (some v) = Γ.vertexDegree v := by
  rw [SerreGraph.vertexDegree_def, SerreGraph.vertexDegree_def]
  let eqv : {e : (Γ.subdivide a).E // (Γ.subdivide a).src e = some v} ≃
      {e : Γ.E // Γ.src e = v} :=
    { toFun := fun ⟨e, he⟩ ↦ match e, he with
        | .inl d, hd => ⟨d, Option.some.inj hd⟩
        | .inr _, hd => nomatch hd
      invFun := fun ⟨d, hd⟩ ↦ ⟨.inl d, congrArg some hd⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        cases e with
        | inl d => rfl
        | inr _ => cases he
      right_inv := fun ⟨d, _⟩ ↦ rfl }
  exact Nat.card_congr eqv

/-- The new midpoint vertex created by edge subdivision has degree `2`. -/
lemma vertexDegree_subdivide_none (Γ : SerreGraph.{u, v}) [DecidableEq Γ.E] (a : Γ.E) :
    (Γ.subdivide a).vertexDegree none = 2 := by
  rw [SerreGraph.vertexDegree_def]
  let eqv : {e : (Γ.subdivide a).E // (Γ.subdivide a).src e = none} ≃ Bool :=
    { toFun := fun ⟨e, he⟩ ↦ match e, he with
        | .inl _, hd => nomatch hd
        | .inr b, _ => b
      invFun := fun b ↦ ⟨.inr b, rfl⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        cases e with
        | inl _ => cases he
        | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

end GraphDegrees

section FaceSurgery

private lemma faceSides_rotateFaces_eq (C : PolygonalComplex.{u, v, w}) (k : C.Face → ℕ)
    (f : C.Face) (hk : k f ≤ C.sides f) :
    faceSides (C.rotateFaces k) f = (faceSides C f).drop (k f) ++ (faceSides C f).take (k f) := by
  apply List.ext_getElem
  · rw [length_faceSides, List.length_append, List.length_drop, List.length_take,
      length_faceSides]
    change C.sides f = C.sides f - k f + min (k f) (C.sides f)
    omega
  · intro i hi₁ _
    have hi : i < C.sides f := by simpa [length_faceSides] using hi₁
    rw [getElem_faceSides, PolygonalComplex.rotateFaces_side]
    have hpow := Fin.coe_finRotate_pow (k f) ⟨i, hi⟩
    by_cases hlt : i + k f < C.sides f
    · have hmod : (i + k f) % C.sides f = i + k f := Nat.mod_eq_of_lt hlt
      have hidx : (finRotate (C.sides f) ^ k f) ⟨i, hi⟩ = ⟨i + k f, hlt⟩ :=
        Fin.ext (by simpa [hmod] using hpow)
      rw [hidx, List.getElem_append_left (by simp [length_faceSides]; omega),
        List.getElem_drop, getElem_faceSides]
      congr 1
      exact Fin.ext (by dsimp; omega)
    · have hmod : (i + k f) % C.sides f = i + k f - C.sides f := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hidx : (finRotate (C.sides f) ^ k f) ⟨i, hi⟩ = ⟨i + k f - C.sides f, by omega⟩ :=
        Fin.ext (by simpa [hmod] using hpow)
      rw [hidx, List.getElem_append_right (by simp [length_faceSides]; omega),
        List.getElem_take, getElem_faceSides]
      congr 1
      exact Fin.ext (by simp [length_faceSides]; omega)

private lemma faceSides_rotateFaces_zero (C : PolygonalComplex.{u, v, w}) (k : C.Face → ℕ)
    (f : C.Face) (hk : k f = 0) :
    faceSides (C.rotateFaces k) f = faceSides C f := by
  simpa [hk] using faceSides_rotateFaces_eq C k f (by omega)

private lemma faceCorners_rotateFaces_eq (C : PolygonalComplex.{u, v, w}) (k : C.Face → ℕ)
    (f : C.Face) (hk : k f ≤ C.sides f) :
    faceCorners (C.rotateFaces k) f =
      (faceCorners C f).drop (k f) ++ (faceCorners C f).take (k f) := by
  rw [faceCorners_eq_map_src, faceSides_rotateFaces_eq C k f hk, List.map_append,
    List.map_drop, List.map_take, faceCorners_eq_map_src]

private lemma faceCorners_rotateFaces_zero (C : PolygonalComplex.{u, v, w}) (k : C.Face → ℕ)
    (f : C.Face) (hk : k f = 0) :
    faceCorners (C.rotateFaces k) f = faceCorners C f := by
  simpa [hk] using faceCorners_rotateFaces_eq C k f (by omega)

private lemma faceSides_splitFace_inl (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) (g : {g : C.Face // g ≠ f}) :
    faceSides (C.splitFace f p) (.inl g) = (faceSides C g.1).map Sum.inl := by
  apply List.ext_getElem
  · rw [length_faceSides, List.length_map, length_faceSides]
  · intro i hi₁ _
    rw [getElem_faceSides, List.getElem_map, getElem_faceSides]
    change C.splitFaceSide f p (.inl g) _ = _
    rw [PolygonalComplex.splitFaceSide_def, PolygonalComplex.splitFaceCornerOrigin_inl,
      Sum.map_inl, PolygonalComplex.outgoing_def]

private lemma faceSides_splitFace_inr_true (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) :
    faceSides (C.splitFace f p) (.inr true) =
      ((faceSides C f).take p.val).map Sum.inl ++ [.inr true] := by
  apply List.ext_getElem
  · rw [length_faceSides, List.length_append, List.length_map, List.length_take,
      length_faceSides, List.length_singleton]
    change p.val + 1 = min p.val (C.sides f) + 1
    omega
  · intro i hi₁ _
    have hi : i < p.val + 1 := by
      rw [length_faceSides] at hi₁; exact hi₁
    rw [getElem_faceSides]
    change C.splitFaceSide f p (.inr true) ⟨i, hi⟩ = _
    by_cases hlt : i < p.val
    · rw [PolygonalComplex.splitFaceSide_def,
        PolygonalComplex.splitFaceCornerOrigin_inr_true_of_lt hlt, Sum.map_inl,
        PolygonalComplex.outgoing_def,
        List.getElem_append_left (by simp [length_faceSides, Nat.le_of_lt p.isLt]; omega),
        List.getElem_map, List.getElem_take, getElem_faceSides]
    · have heq : i = p.val := by omega
      rw [PolygonalComplex.splitFaceSide_def,
        PolygonalComplex.splitFaceCornerOrigin_inr_true_of_not_lt hlt, Sum.map_inr, id_eq,
        List.getElem_append_right (by simp [length_faceSides, Nat.le_of_lt p.isLt]; omega)]
      simp [length_faceSides, Nat.le_of_lt p.isLt, heq]

private lemma faceSides_splitFace_inr_false (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) :
    faceSides (C.splitFace f p) (.inr false) =
      [.inr false] ++ ((faceSides C f).drop p.val).map Sum.inl := by
  apply List.ext_getElem
  · rw [length_faceSides, List.length_append, List.length_singleton, List.length_map,
      List.length_drop, length_faceSides]
    change C.sides f - p.val + 1 = 1 + (C.sides f - p.val)
    omega
  · intro i hi₁ _
    have hi : i < C.sides f - p.val + 1 := by
      rw [length_faceSides] at hi₁; exact hi₁
    rw [getElem_faceSides]
    change C.splitFaceSide f p (.inr false) ⟨i, hi⟩ = _
    by_cases h0 : i = 0
    · rw [PolygonalComplex.splitFaceSide_def,
        PolygonalComplex.splitFaceCornerOrigin_inr_false_of_eq_zero h0, Sum.map_inr, id_eq]
      simp [h0]
    · rw [PolygonalComplex.splitFaceSide_def,
        PolygonalComplex.splitFaceCornerOrigin_inr_false_of_ne_zero h0, Sum.map_inl,
        PolygonalComplex.outgoing_def,
        List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_drop,
        getElem_faceSides]
      congr 2
      exact Fin.ext (by dsimp; omega)

private lemma faceCorners_splitFace_inl (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) (g : {g : C.Face // g ≠ f}) :
    faceCorners (C.splitFace f p) (.inl g) = faceCorners C g.1 := by
  rw [faceCorners_eq_map_src, faceSides_splitFace_inl, List.map_map, faceCorners_eq_map_src]
  rfl

private lemma faceCorners_splitFace_inr_true (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) :
    faceCorners (C.splitFace f p) (.inr true) = (faceCorners C f).take (p.val + 1) := by
  rw [faceCorners_eq_map_src, faceSides_splitFace_inr_true, List.map_append, List.map_map]
  have h1 : (List.take p.val (faceSides C f)).map
      ((C.splitFace f p).graph.src ∘ Sum.inl) = (faceCorners C f).take p.val := by
    rw [faceCorners_eq_map_src, List.map_take]
    rfl
  rw [h1]
  have h2 : [(C.splitFace f p).graph.src (.inr true)] =
      [(faceCorners C f)[p.val]'(by rw [length_faceCorners]; exact p.isLt)] := by
    rw [getElem_faceCorners]
    change [C.graph.src (C.side f p)] = _
    rw [← C.outgoing_def ⟨f, p⟩, C.src_outgoing]
  change (faceCorners C f).take p.val ++ [(C.splitFace f p).graph.src (.inr true)] = _
  rw [h2, List.take_succ_eq_append_getElem]

private lemma faceCorners_splitFace_inr_false (C : PolygonalComplex.{u, v, w}) (f : C.Face)
    (p : Fin (C.sides f)) :
    faceCorners (C.splitFace f p) (.inr false) =
      [(faceCorners C f)[0]'(by rw [length_faceCorners]; exact C.sides_pos f)] ++
        (faceCorners C f).drop p.val := by
  rw [faceCorners_eq_map_src, faceSides_splitFace_inr_false, List.map_append, List.map_map]
  have h1 : (List.drop p.val (faceSides C f)).map
      ((C.splitFace f p).graph.src ∘ Sum.inl) = (faceCorners C f).drop p.val := by
    rw [faceCorners_eq_map_src, List.map_drop]
    rfl
  rw [h1]
  have h0 : [(C.splitFace f p).graph.src (.inr false)] =
      [(faceCorners C f)[0]'(by rw [length_faceCorners]; exact C.sides_pos f)] := by
    rw [getElem_faceCorners]
    change [C.graph.src (C.side f ⟨0, C.sides_pos f⟩)] = _
    rw [← C.outgoing_def ⟨f, ⟨0, C.sides_pos f⟩⟩, C.src_outgoing]
  exact congrArg (· ++ (faceCorners C f).drop p.val) h0

private lemma faceCorners_subdivide (C : PolygonalComplex.{u, v, w}) [DecidableEq C.graph.E]
    (a : C.graph.E) (f : C.Face) :
    faceCorners (C.subdivide a) f =
      (faceSides C f).flatMap fun e ↦
        if e = a ∨ e = C.graph.rev a then [some (C.graph.src e), none]
        else [some (C.graph.src e)] := by
  rw [faceCorners_eq_map_src]
  change (List.ofFn (C.subdivideSide a f)).map (C.graph.subdivide a).src = _
  rw [C.ofFn_subdivideSide a f, List.map_flatMap]
  congr 1
  funext e
  by_cases h : e = a ∨ e = C.graph.rev a
  · simp [h, SerreGraph.subdivideLast_of_eq_or_eq h]
  · simp [h]

/-- Split face `f` of `S` along a chord joining corner `i` to corner `j` (`i < j < S.sides f`)
by rotating corner `i` to index `0` and calling `TauCeti.SurfaceModel.splitFace`. -/
noncomputable abbrev splitFaceAt (S : SurfaceModel.{u, v, w}) (f : S.Face)
    (i j : ℕ) (hij : i < j) (hj : j < S.sides f) : SurfaceModel.{u, v, w} :=
  (S.rotateFaces (@Function.update S.Face (fun _ ↦ ℕ) (Classical.decEq S.Face) 0 f i)).splitFace
    f ⟨j - i, by change j - i < S.sides f; omega⟩

private lemma eulerChar_splitFaceAt (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    (splitFaceAt S f i j hij hj).eulerChar = S.eulerChar := by
  unfold splitFaceAt
  rw [SurfaceModel.eulerChar_splitFace]
  exact PolygonalComplex.eulerChar_rotateFaces _ _

private lemma isOrientable_splitFaceAt_iff (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    (splitFaceAt S f i j hij hj).IsOrientable ↔ S.IsOrientable := by
  unfold splitFaceAt
  rw [SurfaceModel.isOrientable_splitFace_iff]
  exact PolygonalComplex.isOrientable_rotateFaces_iff _ _

private lemma boundaryDarts_splitFaceAt_of_empty (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (hb : S.boundaryDarts = ∅) :
    (splitFaceAt S f i j hij hj).boundaryDarts = ∅ := by
  unfold splitFaceAt
  rw [SurfaceModel.boundaryDarts_splitFace, SurfaceModel.boundaryDarts_rotateFaces, hb,
    Set.image_empty]

private lemma faceSides_splitFaceAt_inl (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (g : {g : S.Face // g ≠ f}) :
    faceSides (splitFaceAt S f i j hij hj).toPolygonalComplex (.inl g) =
      (faceSides S.toPolygonalComplex g.1).map Sum.inl := by
  unfold splitFaceAt
  rw [faceSides_splitFace_inl, faceSides_rotateFaces_zero]
  exact @Function.update_of_ne S.Face (fun _ ↦ ℕ) (Classical.decEq S.Face) g.1 f g.2 i 0

private lemma faceSides_splitFaceAt_inr_true (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceSides (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr true) =
      (((faceSides S.toPolygonalComplex f).drop i).take (j - i)).map Sum.inl ++ [.inr true] := by
  unfold splitFaceAt
  rw [faceSides_splitFace_inr_true, faceSides_rotateFaces_eq _ _ f (by simp; omega)]
  simp only [Function.update_self]
  rw [List.take_append_of_le_length (by simp [length_faceSides]; omega)]

private lemma faceSides_splitFaceAt_inr_false (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceSides (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr false) =
      [.inr false] ++ ((faceSides S.toPolygonalComplex f).drop j).map Sum.inl ++
        ((faceSides S.toPolygonalComplex f).take i).map Sum.inl := by
  unfold splitFaceAt
  rw [faceSides_splitFace_inr_false, faceSides_rotateFaces_eq _ _ f (by simp; omega)]
  simp only [Function.update_self]
  rw [List.drop_append_of_le_length (by simp [length_faceSides]; omega), List.drop_drop,
    Nat.add_sub_cancel' hij.le, List.map_append, List.append_assoc]

private lemma faceCorners_splitFaceAt_inl (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (g : {g : S.Face // g ≠ f}) :
    faceCorners (splitFaceAt S f i j hij hj).toPolygonalComplex (.inl g) =
      faceCorners S.toPolygonalComplex g.1 := by
  unfold splitFaceAt
  rw [faceCorners_splitFace_inl, faceCorners_rotateFaces_zero]
  exact @Function.update_of_ne S.Face (fun _ ↦ ℕ) (Classical.decEq S.Face) g.1 f g.2 i 0

private lemma faceCorners_splitFaceAt_inr_true (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceCorners (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr true) =
      ((faceCorners S.toPolygonalComplex f).drop i).take (j - i + 1) := by
  unfold splitFaceAt
  rw [faceCorners_splitFace_inr_true, faceCorners_rotateFaces_eq _ _ f (by simp; omega)]
  simp only [Function.update_self]
  rw [List.take_append_of_le_length (by simp [length_faceCorners]; omega)]

private lemma faceCorners_splitFaceAt_inr_false (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceCorners (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr false) =
      [(faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega)] ++
        (faceCorners S.toPolygonalComplex f).drop j ++
        (faceCorners S.toPolygonalComplex f).take i := by
  unfold splitFaceAt
  rw [faceCorners_splitFace_inr_false]
  let k : S.Face → ℕ := @Function.update S.Face (fun _ ↦ ℕ) (Classical.decEq S.Face) 0 f i
  have hrot : faceCorners (S.toPolygonalComplex.rotateFaces k) f =
      (faceCorners S.toPolygonalComplex f).drop i ++
        (faceCorners S.toPolygonalComplex f).take i := by
    simpa [k] using faceCorners_rotateFaces_eq S.toPolygonalComplex k f (by simp [k]; omega)
  have h0 : (faceCorners (S.toPolygonalComplex.rotateFaces k) f)[0]'
      (by rw [length_faceCorners]; exact S.sides_pos f) =
      (faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega) := by
    rw [List.getElem_of_eq hrot, List.getElem_append_left (by simp [length_faceCorners]; omega),
      List.getElem_drop]
    simp
  change [(faceCorners (S.toPolygonalComplex.rotateFaces k) f)[0]'_] ++
      (faceCorners (S.toPolygonalComplex.rotateFaces k) f).drop (j - i) = _
  rw [h0, hrot, List.drop_append_of_le_length (by simp [length_faceCorners]; omega),
    List.drop_drop, Nat.add_sub_cancel' hij.le, List.append_assoc]

private lemma vertexDegree_splitFaceAt (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V]
    (f : S.Face) {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (v : S.graph.V) :
    (splitFaceAt S f i j hij hj).graph.vertexDegree v =
      S.graph.vertexDegree v +
        (if (faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega) = v
          then 1 else 0) +
        (if (faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj) = v
          then 1 else 0) := by
  unfold splitFaceAt
  let k : S.Face → ℕ := @Function.update S.Face (fun _ ↦ ℕ) (Classical.decEq S.Face) 0 f i
  let S₁ := S.rotateFaces k
  have hdeg := vertexDegree_addEdge S₁.graph
    (S₁.graph.src (S₁.side f ⟨j - i, by change j - i < S.sides f; omega⟩))
    (S₁.graph.src (S₁.side f ⟨0, S.sides_pos f⟩)) v
  have hrot : faceCorners S₁.toPolygonalComplex f =
      (faceCorners S.toPolygonalComplex f).drop i ++
        (faceCorners S.toPolygonalComplex f).take i := by
    simpa [S₁, k] using faceCorners_rotateFaces_eq S.toPolygonalComplex k f (by simp [k]; omega)
  have hj_eq : S₁.graph.src (S₁.side f ⟨j - i, by change j - i < S.sides f; omega⟩) =
      (faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj) := by
    have h1 : S₁.graph.src (S₁.side f ⟨j - i, by change j - i < S.sides f; omega⟩) =
        (faceCorners S₁.toPolygonalComplex f)[j - i]'(by
          rw [length_faceCorners]; change j - i < S.sides f; omega) := by
      rw [getElem_faceCorners, ← S₁.src_outgoing, S₁.outgoing_def]
    rw [h1, List.getElem_of_eq hrot,
      List.getElem_append_left (by simp [length_faceCorners]; omega), List.getElem_drop]
    congr 1
    omega
  have hi_eq : S₁.graph.src (S₁.side f ⟨0, S.sides_pos f⟩) =
      (faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega) := by
    have h1 : S₁.graph.src (S₁.side f ⟨0, S.sides_pos f⟩) =
        (faceCorners S₁.toPolygonalComplex f)[0]'(by
          rw [length_faceCorners]; exact S.sides_pos f) := by
      rw [getElem_faceCorners, ← S₁.src_outgoing, S₁.outgoing_def]
    rw [h1, List.getElem_of_eq hrot,
      List.getElem_append_left (by simp [length_faceCorners]; omega), List.getElem_drop]
    simp
  have hS₁deg : S₁.graph.vertexDegree v = S.graph.vertexDegree v := rfl
  change (S₁.graph.addEdge (S₁.graph.src (S₁.side f ⟨j - i, by change j - i < S.sides f; omega⟩))
    (S₁.graph.src (S₁.side f ⟨0, S.sides_pos f⟩))).vertexDegree v = _
  rw [hdeg, hS₁deg, hj_eq, hi_eq]
  omega

/-- Auxiliary rotation of the outer face `.inr false` after `splitFaceAt` so that its corner list
starts with the original prefix up to `i`. -/
noncomputable abbrev splitAndRotate (S : SurfaceModel.{u, v, w}) (f : S.Face)
    (i j : ℕ) (hij : i < j) (hj : j < S.sides f) : SurfaceModel.{u, v, w} :=
  (splitFaceAt S f i j hij hj).rotateFaces
    (@Function.update (splitFaceAt S f i j hij hj).Face (fun _ ↦ ℕ) (Classical.decEq _) 0
      (.inr false) (S.sides f - j + 1))

/-- Split face `f` of `S` along a chord from corner `i` to corner `j`, rotate the outer face so
its prefix is preserved, and subdivide the new chord to insert a midpoint vertex `none`. -/
noncomputable abbrev splitAndSubdivide (S : SurfaceModel.{u, v, w}) (f : S.Face)
    (i j : ℕ) (hij : i < j) (hj : j < S.sides f) : SurfaceModel.{u, v, w} :=
  @SurfaceModel.subdivide (splitAndRotate S f i j hij hj) (Classical.decEq _) (.inr true)

/-- `PaperLib.LineArrangement.splitAndSubdivide` preserves the Euler characteristic. -/
lemma eulerChar_splitAndSubdivide (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    (splitAndSubdivide S f i j hij hj).eulerChar = S.eulerChar := by
  unfold splitAndSubdivide splitAndRotate
  rw [SurfaceModel.eulerChar_subdivide, PolygonalComplex.eulerChar_rotateFaces,
    eulerChar_splitFaceAt]

/-- `PaperLib.LineArrangement.splitAndSubdivide` preserves orientability. -/
lemma isOrientable_splitAndSubdivide_iff (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    (splitAndSubdivide S f i j hij hj).IsOrientable ↔ S.IsOrientable := by
  unfold splitAndSubdivide splitAndRotate
  rw [PolygonalComplex.isOrientable_subdivide_iff, PolygonalComplex.isOrientable_rotateFaces_iff,
    isOrientable_splitFaceAt_iff]

/-- `PaperLib.LineArrangement.splitAndSubdivide` preserves closedness (`boundaryDarts = ∅`). -/
lemma boundaryDarts_splitAndSubdivide_of_empty (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (hb : S.boundaryDarts = ∅) :
    (splitAndSubdivide S f i j hij hj).boundaryDarts = ∅ := by
  unfold splitAndSubdivide splitAndRotate
  rw [SurfaceModel.boundaryDarts_subdivide, SurfaceModel.boundaryDarts_rotateFaces,
    boundaryDarts_splitFaceAt_of_empty S f hij hj hb, Set.preimage_empty]

private lemma flatMap_inl_src (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f)
    [DecidableEq (splitAndRotate S f i j hij hj).graph.E] (l : List S.graph.E) :
    ((l.map Sum.inl).flatMap fun e : (splitAndRotate S f i j hij hj).graph.E ↦
        if e = .inr true ∨ e = (splitAndRotate S f i j hij hj).graph.rev (.inr true) then
          [some ((splitAndRotate S f i j hij hj).graph.src e), none]
        else [some ((splitAndRotate S f i j hij hj).graph.src e)]) =
      (l.map S.graph.src).map some := by
  have hrev : (splitAndRotate S f i j hij hj).graph.rev (.inr true) = .inr false := rfl
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    have hne : ¬ ((Sum.inl d : (splitAndRotate S f i j hij hj).graph.E) = .inr true ∨
        (Sum.inl d : (splitAndRotate S f i j hij hj).graph.E) =
          (splitAndRotate S f i j hij hj).graph.rev (.inr true)) := by
      rw [hrev]
      simp
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    rfl

/-- Corner list of any untouched face `.inl g` after
`PaperLib.LineArrangement.splitAndSubdivide`. -/
lemma faceCorners_splitAndSubdivide_inl (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (g : {g : S.Face // g ≠ f}) :
    faceCorners (splitAndSubdivide S f i j hij hj).toPolygonalComplex (.inl g) =
      (faceCorners S.toPolygonalComplex g.1).map some := by
  unfold splitAndSubdivide
  rw [faceCorners_subdivide]
  have hsides : faceSides (splitAndRotate S f i j hij hj).toPolygonalComplex (.inl g) =
      (faceSides S.toPolygonalComplex g.1).map Sum.inl := by
    unfold splitAndRotate
    rw [faceSides_rotateFaces_zero _ _ _ (by simp), faceSides_splitFaceAt_inl]
  rw [hsides, @flatMap_inl_src S f i j hij hj (Classical.decEq _), faceCorners_eq_map_src]

/-- Corner list of the pocket face `.inr true` after
`PaperLib.LineArrangement.splitAndSubdivide`. -/
lemma faceCorners_splitAndSubdivide_inr_true (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceCorners (splitAndSubdivide S f i j hij hj).toPolygonalComplex (.inr true) =
      (((faceCorners S.toPolygonalComplex f).drop i).take (j - i + 1)).map some ++ [none] := by
  unfold splitAndSubdivide
  rw [faceCorners_subdivide]
  have hsides : faceSides (splitAndRotate S f i j hij hj).toPolygonalComplex (.inr true) =
      (((faceSides S.toPolygonalComplex f).drop i).take (j - i)).map Sum.inl ++ [.inr true] := by
    unfold splitAndRotate
    rw [faceSides_rotateFaces_zero _ _ _ (by simp), faceSides_splitFaceAt_inr_true]
  rw [hsides, List.flatMap_append, @flatMap_inl_src S f i j hij hj (Classical.decEq _)]
  have hlast : ([Sum.inr true].flatMap fun e : (splitAndRotate S f i j hij hj).graph.E ↦
      @ite _ (e = .inr true ∨ e = (splitAndRotate S f i j hij hj).graph.rev (.inr true))
        (@instDecidableOr _ _ (Classical.decEq _ _ _) (Classical.decEq _ _ _))
        [some ((splitAndRotate S f i j hij hj).graph.src e), none]
        [some ((splitAndRotate S f i j hij hj).graph.src e)]) =
      [some ((faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj)),
        none] := by
    have hsrc : (splitAndRotate S f i j hij hj).graph.src (.inr true) =
        (faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj) := by
      have h1 : (splitFaceAt S f i j hij hj).graph.src (.inr true) =
          (faceCorners (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr true))[j - i]'(by
            rw [length_faceCorners]; change j - i < j - i + 1; omega) := by
        rw [getElem_faceCorners, ← PolygonalComplex.src_outgoing]
        congr 1
        exact (PolygonalComplex.outgoing_splitFace_inr_true_last _ _ _).symm
      change (splitFaceAt S f i j hij hj).graph.src (.inr true) = _
      rw [h1, List.getElem_of_eq (faceCorners_splitFaceAt_inr_true S f hij hj),
        List.getElem_take, List.getElem_drop]
      congr 1
      omega
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      (@ite_eq_left_iff _ _ (@instDecidableOr _ _ (Classical.decEq _ _ _) (Classical.decEq _ _ _))
        _ _).mpr (fun h ↦ False.elim (h (Or.inl rfl))), hsrc]
  rw [hlast]
  have htake : ((((faceSides S.toPolygonalComplex f).drop i).take (j - i)).map S.graph.src) =
      ((faceCorners S.toPolygonalComplex f).drop i).take (j - i) := by
    rw [faceCorners_eq_map_src, List.map_take, List.map_drop]
  rw [htake]
  have hstep : ((faceCorners S.toPolygonalComplex f).drop i).take (j - i + 1) =
      ((faceCorners S.toPolygonalComplex f).drop i).take (j - i) ++
        [(faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj)] := by
    rw [List.take_succ_eq_append_getElem (by simp [length_faceCorners]; omega), List.getElem_drop]
    have hidx : i + (j - i) = j := by omega
    simp only [hidx]
  rw [hstep, List.map_append, List.map_singleton, List.append_assoc]
  rfl

/-- Corner list of the outer face `.inr false` after
`PaperLib.LineArrangement.splitAndSubdivide`. -/
lemma faceCorners_splitAndSubdivide_inr_false (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    faceCorners (splitAndSubdivide S f i j hij hj).toPolygonalComplex (.inr false) =
      ((faceCorners S.toPolygonalComplex f).take (i + 1)).map some ++ [none] ++
        ((faceCorners S.toPolygonalComplex f).drop j).map some := by
  unfold splitAndSubdivide
  rw [faceCorners_subdivide]
  have hsides : faceSides (splitAndRotate S f i j hij hj).toPolygonalComplex (.inr false) =
      ((faceSides S.toPolygonalComplex f).take i).map Sum.inl ++ [.inr false] ++
        ((faceSides S.toPolygonalComplex f).drop j).map Sum.inl := by
    unfold splitAndRotate
    have hle : S.sides f - j + 1 ≤ (splitFaceAt S f i j hij hj).sides (.inr false) := by
      change S.sides f - j + 1 ≤ S.sides f - (j - i) + 1; omega
    rw [faceSides_rotateFaces_eq (splitFaceAt S f i j hij hj).toPolygonalComplex _ (Sum.inr false)
      (by simpa using hle)]
    simp only [Function.update_self]
    rw [faceSides_splitFaceAt_inr_false S f hij hj]
    let pref : List (splitFaceAt S f i j hij hj).graph.E :=
      [.inr false] ++ ((faceSides S.toPolygonalComplex f).drop j).map Sum.inl
    let suff : List (splitFaceAt S f i j hij hj).graph.E :=
      ((faceSides S.toPolygonalComplex f).take i).map Sum.inl
    have hlen : pref.length = S.sides f - j + 1 := by
      simp [pref, length_faceSides]
    have hassoc : [.inr false] ++ ((faceSides S.toPolygonalComplex f).drop j).map Sum.inl ++
        ((faceSides S.toPolygonalComplex f).take i).map Sum.inl = pref ++ suff := by
      simp [pref, suff]
    rw [hassoc, List.drop_append_of_le_length hlen.ge, List.drop_of_length_le hlen.le,
      List.nil_append, List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
    simp [pref, suff, List.append_assoc]
  rw [hsides, List.flatMap_append, List.flatMap_append,
    @flatMap_inl_src S f i j hij hj (Classical.decEq _),
    @flatMap_inl_src S f i j hij hj (Classical.decEq _)]
  have hmid : ([Sum.inr false].flatMap fun e : (splitAndRotate S f i j hij hj).graph.E ↦
      @ite _ (e = .inr true ∨ e = (splitAndRotate S f i j hij hj).graph.rev (.inr true))
        (@instDecidableOr _ _ (Classical.decEq _ _ _) (Classical.decEq _ _ _))
        [some ((splitAndRotate S f i j hij hj).graph.src e), none]
        [some ((splitAndRotate S f i j hij hj).graph.src e)]) =
      [some ((faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega)),
        none] := by
    have hrev : (splitAndRotate S f i j hij hj).graph.rev (.inr true) = .inr false := rfl
    have hsrc : (splitAndRotate S f i j hij hj).graph.src (.inr false) =
        (faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega) := by
      have h1' : (splitFaceAt S f i j hij hj).graph.src (.inr false) =
          (faceCorners (splitFaceAt S f i j hij hj).toPolygonalComplex (.inr false))[0]'(by
            rw [length_faceCorners]; exact (splitFaceAt S f i j hij hj).sides_pos _) := by
        rw [getElem_faceCorners, ← PolygonalComplex.src_outgoing]
        congr 1
        exact (PolygonalComplex.outgoing_splitFace_inr_false_zero _ _ _).symm
      change (splitFaceAt S f i j hij hj).graph.src (.inr false) = _
      rw [h1', List.getElem_of_eq (faceCorners_splitFaceAt_inr_false S f hij hj)]
      rfl
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      (@ite_eq_left_iff _ _ (@instDecidableOr _ _ (Classical.decEq _ _ _) (Classical.decEq _ _ _))
        _ _).mpr (fun h ↦ False.elim (h (Or.inr hrev.symm))), hsrc]
  rw [hmid]
  have htake : ((faceSides S.toPolygonalComplex f).take i).map S.graph.src =
      (faceCorners S.toPolygonalComplex f).take i := by
    rw [faceCorners_eq_map_src, List.map_take]
  have hdrop : ((faceSides S.toPolygonalComplex f).drop j).map S.graph.src =
      (faceCorners S.toPolygonalComplex f).drop j := by
    rw [faceCorners_eq_map_src, List.map_drop]
  rw [htake, hdrop]
  have hstep : (faceCorners S.toPolygonalComplex f).take (i + 1) =
      (faceCorners S.toPolygonalComplex f).take i ++
        [(faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega)] :=
    List.take_succ_eq_append_getElem (by rw [length_faceCorners]; omega)
  rw [hstep, List.map_append, List.map_singleton]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Degree of an original vertex `some v` after `PaperLib.LineArrangement.splitAndSubdivide`. -/
lemma vertexDegree_splitAndSubdivide_some (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V]
    (f : S.Face) {i j : ℕ} (hij : i < j) (hj : j < S.sides f) (v : S.graph.V) :
    (splitAndSubdivide S f i j hij hj).graph.vertexDegree (some v) =
      S.graph.vertexDegree v +
        (if (faceCorners S.toPolygonalComplex f)[i]'(by rw [length_faceCorners]; omega) = v
          then 1 else 0) +
        (if (faceCorners S.toPolygonalComplex f)[j]'(by rw [length_faceCorners]; exact hj) = v
          then 1 else 0) := by
  unfold splitAndSubdivide splitAndRotate
  rw [vertexDegree_subdivide_some]
  exact vertexDegree_splitFaceAt S f hij hj v

/-- Degree of the newly inserted midpoint vertex `none` after `splitAndSubdivide`. -/
lemma vertexDegree_splitAndSubdivide_none (S : SurfaceModel.{u, v, w}) (f : S.Face)
    {i j : ℕ} (hij : i < j) (hj : j < S.sides f) :
    (splitAndSubdivide S f i j hij hj).graph.vertexDegree none = 2 := by
  unfold splitAndSubdivide
  exact @vertexDegree_subdivide_none _ (Classical.decEq _) _

end FaceSurgery

section InductiveSurgery

private lemma peelPocketAux :
    ∀ (len : ℕ) (qs : List ℕ) (_hlen : qs.length = len)
      (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V] (R P : S.Face) (_hPR : P ≠ R) (M : ℕ),
      S.eulerChar = 1 → ¬ S.IsOrientable → S.boundaryDarts = ∅ →
      (∀ g : S.Face, g ≠ R → g ≠ P → 3 ≤ S.sides g) →
      1 ≤ M → S.sides P = M + 2 →
      qs.Pairwise (· < ·) → (∀ q ∈ qs, 0 < q ∧ q < M) →
      ∃ (S' : SurfaceModel.{u, v, w}) (eV : S.graph.V ≃ S'.graph.V) (R' : S'.Face),
        S'.eulerChar = 1 ∧ ¬ S'.IsOrientable ∧ S'.boundaryDarts = ∅ ∧
        faceCorners S'.toPolygonalComplex R' = (faceCorners S.toPolygonalComplex R).map eV ∧
        (∀ g : S'.Face, g ≠ R' → 3 ≤ S'.sides g) ∧
        ∀ v : S.graph.V,
          S'.graph.vertexDegree (eV v) =
            S.graph.vertexDegree v +
              qs.countP (fun q ↦ decide ((faceCorners S.toPolygonalComplex P)[q]? = some v)) +
              if (faceCorners S.toPolygonalComplex P)[M + 1]? = some v then qs.length else 0 := by
  intro len
  induction len with
  | zero =>
    intro qs hlen S _ R P _ M heu hori hb hother hM hP _ _
    have hnil : qs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    refine ⟨S, Equiv.refl _, R, heu, hori, hb, by simp, fun g hg ↦ ?_, fun v ↦ by simp⟩
    by_cases hgp : g = P
    · rw [hgp, hP]; omega
    · exact hother g hg hgp
  | succ len ih =>
    intro qs hlen S _ R P hPR M heu hori hb hother _ hP hpw hmem
    cases qs with
    | nil => simp at hlen
    | cons q rest =>
      have hrest_len : rest.length = len := by simpa using hlen
      have hq_bounds := hmem q (by simp)
      have hq_lt_M1 : q < M + 1 := Nat.lt_succ_of_lt hq_bounds.2
      have hM1_lt : M + 1 < S.sides P := by omega
      let S₁ := splitFaceAt S P q (M + 1) hq_lt_M1 hM1_lt
      let R₁ : S₁.Face := .inl ⟨R, hPR.symm⟩
      let P₁ : S₁.Face := .inr true
      have hP₁R₁ : P₁ ≠ R₁ := by simp [P₁, R₁]
      have hP₁_corners : faceCorners S₁.toPolygonalComplex P₁ =
          ((faceCorners S.toPolygonalComplex P).drop q).take (M + 1 - q + 1) :=
        faceCorners_splitFaceAt_inr_true S P hq_lt_M1 hM1_lt
      have hP₁_sides : S₁.sides P₁ = (M - q) + 2 := by
        rw [← length_faceCorners, hP₁_corners, List.length_take, List.length_drop,
          length_faceCorners, hP]
        omega
      have hother₁ : ∀ g : S₁.Face, g ≠ R₁ → g ≠ P₁ → 3 ≤ S₁.sides g := by
        intro g hgR hgP
        rcases g with ⟨g₀, hg₀⟩ | b
        · have hg₀R : g₀ ≠ R := fun h ↦ hgR (by simp [R₁, h])
          exact hother g₀ hg₀R hg₀
        · cases b with
          | true => exact False.elim (hgP rfl)
          | false =>
            rw [← length_faceCorners, faceCorners_splitFaceAt_inr_false S P hq_lt_M1 hM1_lt]
            simp only [List.length_append, List.length_singleton, List.length_drop,
              List.length_take, length_faceCorners, hP]
            omega
      have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hq_lt_rest : ∀ x ∈ rest, q < x := (List.pairwise_cons.mp hpw).1
      let rest' : List ℕ := rest.map (· - q)
      have hrest'_pw : rest'.Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine hrest_pw.imp_of_mem fun {a b} ha hb hab ↦ ?_
        have hqa := hq_lt_rest a ha
        have hqb := hq_lt_rest b hb
        omega
      have hrest'_mem : ∀ r ∈ rest', 0 < r ∧ r < M - q := by
        intro r hr
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        have hqx := hq_lt_rest x hx
        have hxm := (hmem x (by simp [hx])).2
        omega
      obtain ⟨S', eV', R', heu', hori', hb', hR', hother', hdeg'⟩ :=
        ih rest' (by simp [rest', hrest_len]) S₁ R₁ P₁ hP₁R₁ (M - q)
          (by rw [eulerChar_splitFaceAt]; exact heu)
          (by rw [isOrientable_splitFaceAt_iff]; exact hori)
          (boundaryDarts_splitFaceAt_of_empty S P hq_lt_M1 hM1_lt hb)
          hother₁ (by omega) hP₁_sides hrest'_pw hrest'_mem
      refine ⟨S', eV', R', heu', hori', hb', ?_, hother', fun v ↦ ?_⟩
      · rw [hR', faceCorners_splitFaceAt_inl]
      · rw [hdeg' v, vertexDegree_splitFaceAt S P hq_lt_M1 hM1_lt v]
        have hlast_eq : (faceCorners S₁.toPolygonalComplex P₁)[M - q + 1]? =
            (faceCorners S.toPolygonalComplex P)[M + 1]? := by
          rw [hP₁_corners, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          congr 1
          omega
        have hcount_eq :
            rest'.countP (fun r ↦ decide ((faceCorners S₁.toPolygonalComplex P₁)[r]? = some v)) =
            rest.countP (fun x ↦ decide ((faceCorners S.toPolygonalComplex P)[x]? = some v)) := by
          rw [List.countP_map]
          refine List.countP_congr fun x hx ↦ ?_
          have hqx := hq_lt_rest x hx
          have hxm := (hmem x (by simp [hx])).2
          dsimp only [Function.comp_apply]
          rw [hP₁_corners, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
            show q + (x - q) = x by omega]
        have hq_get : (faceCorners S.toPolygonalComplex P)[q]? =
            some ((faceCorners S.toPolygonalComplex P)[q]'(by rw [length_faceCorners]; omega)) :=
          List.getElem?_eq_getElem (by rw [length_faceCorners]; omega)
        have hM1_get : (faceCorners S.toPolygonalComplex P)[M + 1]? =
            some ((faceCorners S.toPolygonalComplex P)[M + 1]'(by
              rw [length_faceCorners]; omega)) :=
          List.getElem?_eq_getElem (by rw [length_faceCorners]; omega)
        rw [hlast_eq, hcount_eq, List.countP_cons, List.length_cons, List.length_map, hq_get,
          hM1_get]
        simp only [Option.some.injEq, decide_eq_true_eq]
        split_ifs <;> omega

/-- Peeling intermediate chords from a pocket face `P` (with last corner at index `M + 1`) to its
last corner, keeping a distinct active face `R` untouched and ensuring every other face has at
least `3` sides. -/
lemma peelPocket (qs : List ℕ) (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V]
    (R P : S.Face) (hPR : P ≠ R)
    (M : ℕ) (heu : S.eulerChar = 1) (hori : ¬ S.IsOrientable) (hb : S.boundaryDarts = ∅)
    (hother : ∀ g : S.Face, g ≠ R → g ≠ P → 3 ≤ S.sides g)
    (hM : 1 ≤ M) (hP : S.sides P = M + 2)
    (hpw : qs.Pairwise (· < ·)) (hmem : ∀ q ∈ qs, 0 < q ∧ q < M) :
    ∃ (S' : SurfaceModel.{u, v, w}) (eV : S.graph.V ≃ S'.graph.V) (R' : S'.Face),
      S'.eulerChar = 1 ∧ ¬ S'.IsOrientable ∧ S'.boundaryDarts = ∅ ∧
      faceCorners S'.toPolygonalComplex R' = (faceCorners S.toPolygonalComplex R).map eV ∧
      (∀ g : S'.Face, g ≠ R' → 3 ≤ S'.sides g) ∧
      ∀ v : S.graph.V,
        S'.graph.vertexDegree (eV v) =
          S.graph.vertexDegree v +
            qs.countP (fun q ↦ decide ((faceCorners S.toPolygonalComplex P)[q]? = some v)) +
            if (faceCorners S.toPolygonalComplex P)[M + 1]? = some v then qs.length else 0 :=
  peelPocketAux qs.length qs rfl S R P hPR M heu hori hb hother hM hP hpw hmem

private lemma peelChordsAux :
    ∀ (len : ℕ) (ps : List (ℕ × ℕ)) (_hlen : ps.length = len)
      (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V] (R : S.Face),
      S.eulerChar = 1 → ¬ S.IsOrientable → S.boundaryDarts = ∅ →
      (∀ g : S.Face, g ≠ R → 3 ≤ S.sides g) →
      (ps = [] → 3 ≤ S.sides R) →
      (∀ c d rest, ps = (c, d) :: rest → d < S.sides R ∧ 2 ≤ c + (S.sides R - d)) →
      (∀ p ∈ ps, p.1 + 2 ≤ p.2) →
      ps.Pairwise (fun p q ↦ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2)) →
      ∃ (S' : SurfaceModel.{u, v, w}) (eV : S.graph.V ≃ S'.graph.V),
        S'.eulerChar = 1 ∧ ¬ S'.IsOrientable ∧ S'.boundaryDarts = ∅ ∧
        (∀ g : S'.Face, 3 ≤ S'.sides g) ∧
        ∀ v : S.graph.V,
          S'.graph.vertexDegree (eV v) =
            S.graph.vertexDegree v +
              ps.countP (fun p ↦ decide ((faceCorners S.toPolygonalComplex R)[p.1]? = some v)) +
              ps.countP (fun p ↦ decide ((faceCorners S.toPolygonalComplex R)[p.2]? = some v)) := by
  intro len
  induction len with
  | zero =>
    intro ps hlen S _ R heu hori hb hother hnil _ _ _
    have hps : ps = [] := List.eq_nil_of_length_eq_zero hlen
    subst hps
    refine ⟨S, Equiv.refl _, heu, hori, hb, fun g ↦ ?_, fun v ↦ by simp⟩
    by_cases hg : g = R
    · exact hg ▸ hnil rfl
    · exact hother g hg
  | succ len ih =>
    intro ps hlen S _ R heu hori hb hother _ hhead hgap hpw
    cases ps with
    | nil => simp at hlen
    | cons p rest =>
      rcases p with ⟨c, d⟩
      have hrest_len : rest.length = len := by simpa using hlen
      have ⟨hd_lt, htop⟩ := hhead c d rest rfl
      have hcd_gap : c + 2 ≤ d := hgap (c, d) (by simp)
      have hcd : c < d := by omega
      let S₁ := splitFaceAt S R c d hcd hd_lt
      let R₁ : S₁.Face := .inr true
      have hR₁_corners : faceCorners S₁.toPolygonalComplex R₁ =
          ((faceCorners S.toPolygonalComplex R).drop c).take (d - c + 1) :=
        faceCorners_splitFaceAt_inr_true S R hcd hd_lt
      have hR₁_sides : S₁.sides R₁ = d - c + 1 := by
        rw [← length_faceCorners, hR₁_corners, List.length_take, List.length_drop,
          length_faceCorners]
        omega
      have hother₁ : ∀ g : S₁.Face, g ≠ R₁ → 3 ≤ S₁.sides g := by
        intro g hg
        rcases g with ⟨g₀, hg₀⟩ | b
        · exact hother g₀ hg₀
        · cases b with
          | true => exact False.elim (hg rfl)
          | false =>
            rw [← length_faceCorners, faceCorners_splitFaceAt_inr_false S R hcd hd_lt]
            simp only [List.length_append, List.length_singleton, List.length_drop,
              List.length_take, length_faceCorners]
            omega
      have hrest_rel : ∀ q ∈ rest, c ≤ q.1 ∧ q.2 ≤ d ∧ (c < q.1 ∨ q.2 < d) :=
        (List.pairwise_cons.mp hpw).1
      have hrest_pw :
          rest.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ b.2 ≤ a.2 ∧ (a.1 < b.1 ∨ b.2 < a.2)) :=
        (List.pairwise_cons.mp hpw).2
      let rest' : List (ℕ × ℕ) := rest.map fun q ↦ (q.1 - c, q.2 - c)
      have hhead' : ∀ c' d' tail', rest' = (c', d') :: tail' →
          d' < S₁.sides R₁ ∧ 2 ≤ c' + (S₁.sides R₁ - d') := by
        intro c' d' tail' hEq
        cases rest with
        | nil => simp [rest'] at hEq
        | cons q₀ rest₀ =>
          simp only [rest', List.map_cons, List.cons.injEq, Prod.mk.injEq] at hEq
          obtain ⟨⟨hc', hd'⟩, _⟩ := hEq
          have hstep := hrest_rel q₀ (by simp)
          rw [hR₁_sides]
          omega
      have hgap' : ∀ q' ∈ rest', q'.1 + 2 ≤ q'.2 := by
        intro q' hq'
        rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
        have hqb := hrest_rel q hq
        have hqg := hgap q (by simp [hq])
        dsimp only
        omega
      have hpw' : rest'.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ b.2 ≤ a.2 ∧ (a.1 < b.1 ∨ b.2 < a.2)) := by
        rw [List.pairwise_map]
        refine hrest_pw.imp_of_mem fun {a b} ha hb hab ↦ ?_
        have ha' := hrest_rel a ha
        have hb' := hrest_rel b hb
        have hgb := hgap b (by simp [hb])
        refine ⟨by omega, by omega, ?_⟩
        rcases hab.2.2 with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      obtain ⟨S', eV', heu', hori', hb', hfaces', hdeg'⟩ :=
        ih rest' (by simp [rest', hrest_len]) S₁ R₁
          (by rw [eulerChar_splitFaceAt]; exact heu)
          (by rw [isOrientable_splitFaceAt_iff]; exact hori)
          (boundaryDarts_splitFaceAt_of_empty S R hcd hd_lt hb)
          hother₁ (fun _ ↦ by rw [hR₁_sides]; omega) hhead' hgap' hpw'
      refine ⟨S', eV', heu', hori', hb', hfaces', fun v ↦ ?_⟩
      rw [hdeg' v, vertexDegree_splitFaceAt S R hcd hd_lt v]
      have hcnt1 :
          rest'.countP (fun q ↦ decide ((faceCorners S₁.toPolygonalComplex R₁)[q.1]? = some v)) =
          rest.countP (fun q ↦ decide ((faceCorners S.toPolygonalComplex R)[q.1]? = some v)) := by
        rw [List.countP_map]
        refine List.countP_congr fun q hq ↦ ?_
        have hqb := hrest_rel q hq
        have hqg := hgap q (by simp [hq])
        dsimp only [Function.comp_apply]
        rw [hR₁_corners, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show c + (q.1 - c) = q.1 by omega]
      have hcnt2 :
          rest'.countP (fun q ↦ decide ((faceCorners S₁.toPolygonalComplex R₁)[q.2]? = some v)) =
          rest.countP (fun q ↦ decide ((faceCorners S.toPolygonalComplex R)[q.2]? = some v)) := by
        rw [List.countP_map]
        refine List.countP_congr fun q hq ↦ ?_
        have hqb := hrest_rel q hq
        have hqg := hgap q (by simp [hq])
        dsimp only [Function.comp_apply]
        rw [hR₁_corners, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
          show c + (q.2 - c) = q.2 by omega]
      have hc_get : (faceCorners S.toPolygonalComplex R)[c]? =
          some ((faceCorners S.toPolygonalComplex R)[c]'(by rw [length_faceCorners]; omega)) :=
        List.getElem?_eq_getElem (by rw [length_faceCorners]; omega)
      have hd_get : (faceCorners S.toPolygonalComplex R)[d]? =
          some ((faceCorners S.toPolygonalComplex R)[d]'(by rw [length_faceCorners]; omega)) :=
        List.getElem?_eq_getElem (by rw [length_faceCorners]; omega)
      rw [hcnt1, hcnt2, List.countP_cons, List.countP_cons, hc_get, hd_get]
      simp only [Option.some.injEq, decide_eq_true_eq]
      split_ifs <;> omega

/-- Peeling a nested decreasing sequence of final chords `ps : List (ℕ × ℕ)` across the active face
`R` so that every face of the resulting closed surface model has at least `3` sides. -/
lemma peelChords (ps : List (ℕ × ℕ)) (S : SurfaceModel.{u, v, w}) [DecidableEq S.graph.V]
    (R : S.Face)
    (heu : S.eulerChar = 1) (hori : ¬ S.IsOrientable) (hb : S.boundaryDarts = ∅)
    (hother : ∀ g : S.Face, g ≠ R → 3 ≤ S.sides g)
    (hnil : ps = [] → 3 ≤ S.sides R)
    (hhead : ∀ c d rest, ps = (c, d) :: rest → d < S.sides R ∧ 2 ≤ c + (S.sides R - d))
    (hgap : ∀ p ∈ ps, p.1 + 2 ≤ p.2)
    (hpw : ps.Pairwise (fun p q ↦ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ (p.1 < q.1 ∨ q.2 < p.2))) :
    ∃ (S' : SurfaceModel.{u, v, w}) (eV : S.graph.V ≃ S'.graph.V),
      S'.eulerChar = 1 ∧ ¬ S'.IsOrientable ∧ S'.boundaryDarts = ∅ ∧
      (∀ g : S'.Face, 3 ≤ S'.sides g) ∧
      ∀ v : S.graph.V,
        S'.graph.vertexDegree (eV v) =
          S.graph.vertexDegree v +
            ps.countP (fun p ↦ decide ((faceCorners S.toPolygonalComplex R)[p.1]? = some v)) +
            ps.countP (fun p ↦ decide ((faceCorners S.toPolygonalComplex R)[p.2]? = some v)) :=
  peelChordsAux ps.length ps rfl S R heu hori hb hother hnil hhead hgap hpw

private lemma baseProjectiveCycle_one_of_eq (C : PolygonalComplex.{0, 0, 0})
    (hC : C = PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)) :
    ∃ (R : C.Face) (eV : Fin 1 ≃ C.graph.V) (L : List C.graph.E),
      (∀ g : C.Face, g = R) ∧
      (∀ v : C.graph.V, C.graph.vertexDegree v = 2) ∧
      L.length = 1 ∧ L.Nodup ∧ (∀ e ∈ L, C.graph.rev e ∉ L) ∧
      faceSides C R = L ++ L ∧
      L.map C.graph.src = (List.finRange 1).map eV := by
  subst hC
  let R : (PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)).Face := ()
  let eV : Fin 1 ≃
      (PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)).graph.V :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  let e₀ :
      (PolygonalComplex.polygon [((), true), ((), true)] (List.cons_ne_nil _ _)).graph.E :=
    ((), true)
  refine ⟨R, eV, [e₀], fun g ↦ Subsingleton.elim g R, fun v ↦ ?_, rfl, List.nodup_singleton _,
    ?_, ?_, ?_⟩
  · change (SerreGraph.rose Unit).vertexDegree v = 2
    rw [SerreGraph.vertexDegree_rose, Nat.card_unique]
  · intro e he
    simp only [List.mem_singleton] at he ⊢
    subst he
    exact fun h ↦ Bool.false_ne_true (congrArg Prod.snd h)
  · apply List.ext_getElem
    · rw [length_faceSides]; rfl
    · intro i hi₁ _
      have hi : i < 2 := by rw [length_faceSides] at hi₁; exact hi₁
      rw [getElem_faceSides]
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
  · simp [eV, e₀, List.finRange_succ, PolygonalComplex.polygon, PolygonalComplex.singleFace,
      SerreGraph.rose]

/-- Subdividing `TauCeti.SurfaceModel.projectivePlane` into a single `2 * m`-gon face whose
boundary visits `m` degree-`2` vertices twice in cyclic order. -/
lemma baseProjectiveCycle (m : ℕ) (hm : 1 ≤ m) :
    ∃ (S : SurfaceModel.{0, 0, 0}) (R : S.Face) (eV : Fin m ≃ S.graph.V) (L : List S.graph.E),
      S.eulerChar = 1 ∧ ¬ S.IsOrientable ∧ S.boundaryDarts = ∅ ∧
      (∀ g : S.Face, g = R) ∧
      (∀ v : S.graph.V, S.graph.vertexDegree v = 2) ∧
      L.length = m ∧ L.Nodup ∧ (∀ e ∈ L, S.graph.rev e ∉ L) ∧
      faceSides S.toPolygonalComplex R = L ++ L ∧
      L.map S.graph.src = (List.finRange m).map eV := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction k with
  | zero =>
    let S := SurfaceModel.projectivePlane
    obtain ⟨R, eV, L, huniq, hdeg, hlen, hnodup, hrev, hsides, hsrc⟩ :=
      baseProjectiveCycle_one_of_eq S.toPolygonalComplex
        SurfaceModel.projectivePlane_toPolygonalComplex
    exact ⟨S, R, eV, L, SurfaceModel.eulerChar_projectivePlane,
      SurfaceModel.not_isOrientable_projectivePlane,
      SurfaceModel.boundaryDarts_projectivePlane,
      huniq, hdeg, hlen, hnodup, hrev, hsides, hsrc⟩
  | succ k ih =>
    classical
    obtain ⟨S, R, eV, L, heu, hori, hb, huniq, hdeg, hlen, hnodup, hrev, hsides, hsrc⟩ := ih
    have hLne : L ≠ [] := by intro h; simp [h] at hlen
    let a : S.graph.E := L.getLast hLne
    let init : List S.graph.E := L.dropLast
    have hL_eq : L = init ++ [a] := (List.dropLast_append_getLast hLne).symm
    have hinit_ne : ∀ e ∈ init, e ≠ a ∧ e ≠ S.graph.rev a := by
      intro e he
      have ha_mem : a ∈ L := List.getLast_mem hLne
      have he_mem : e ∈ L := List.dropLast_subset L he
      refine ⟨fun hea ↦ ?_, fun her ↦ hrev a ha_mem (her ▸ he_mem)⟩
      rw [hL_eq, List.nodup_append] at hnodup
      exact hnodup.2.2 e he a (by simp) hea
    let S' := S.subdivide a
    let eV' : Fin (k + 2) ≃ S'.graph.V :=
      { toFun := Fin.lastCases none (fun i ↦ some (eV i))
        invFun := Option.elim' (Fin.last (k + 1)) (fun v ↦ (eV.symm v).castSucc)
        left_inv := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun v ↦ by
          cases v <;> simp }
    let L' : List S'.graph.E := init.map Sum.inl ++ [.inl a, .inr true]
    have hflat : ∀ l : List S.graph.E,
        (∀ e ∈ l, e ≠ a ∧ e ≠ S.graph.rev a) →
        (l.flatMap fun e ↦
          if e = a ∨ e = S.graph.rev a then [.inl e, S.graph.subdivideLast a e] else [.inl e]) =
        l.map Sum.inl := by
      intro l hl
      induction l with
      | nil => rfl
      | cons e es ihl =>
        have he := hl e (by simp)
        simp only [List.flatMap_cons, List.map_cons, he.1, he.2, or_self, ↓reduceIte,
          List.singleton_append, ihl (fun x hx ↦ hl x (by simp [hx]))]
    refine ⟨S', R, eV', L',
      by rw [SurfaceModel.eulerChar_subdivide]; exact heu,
      by rw [PolygonalComplex.isOrientable_subdivide_iff]; exact hori,
      by rw [SurfaceModel.boundaryDarts_subdivide, hb, Set.preimage_empty],
      huniq, fun v ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases v with
      | none => exact vertexDegree_subdivide_none S.graph a
      | some v₀ => rw [vertexDegree_subdivide_some]; exact hdeg v₀
    · simp only [L', init, List.length_append, List.length_map, List.length_dropLast,
        List.length_cons, List.length_nil, hlen]
      omega
    · have hinit_nodup : init.Nodup := by
        rw [hL_eq, List.nodup_append] at hnodup; exact hnodup.1
      rw [List.nodup_append]
      refine ⟨hinit_nodup.map Sum.inl_injective, by simp, fun x hx y hy hxy ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (hinit_ne e he).1 (Sum.inl.inj hxy)
      · exact absurd hxy (by simp)
    · intro x hx
      simp only [L', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with ⟨e, he, rfl⟩ | rfl | rfl
      · have hne := hinit_ne e he
        have hrev_e : S'.graph.rev (.inl e) = .inl (S.graph.rev e) :=
          SerreGraph.subdivideRev_inl_of_ne hne.1 hne.2
        rw [hrev_e]
        simp only [L', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq, not_or, not_exists, not_and]
        have he_mem : e ∈ L := List.dropLast_subset L he
        refine ⟨fun d hd hde ↦ hrev e he_mem (Sum.inl.inj hde ▸ List.dropLast_subset L hd),
          fun hda ↦ hrev e he_mem ((Sum.inl.inj hda).symm ▸ List.getLast_mem hLne)⟩
      · have hrev_a : S'.graph.rev (.inl a) = .inr false :=
          SerreGraph.subdivideRev_inl_self a
        rw [hrev_a]
        simp only [L', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq, not_or, not_exists, not_and]
        exact ⟨fun _ _ h ↦ h, fun h ↦ h,
          fun h ↦ Bool.false_ne_true (Sum.inr.inj h)⟩
      · have hrev_t : S'.graph.rev (.inr true) = .inl (S.graph.rev a) :=
          SerreGraph.subdivideRev_inr a true
        rw [hrev_t]
        simp only [L', List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
          reduceCtorEq, not_or, not_exists, not_and]
        have ha_mem : a ∈ L := List.getLast_mem hLne
        refine ⟨fun d hd hda ↦ hrev a ha_mem (Sum.inl.inj hda ▸ List.dropLast_subset L hd),
          fun hda ↦ hrev a ha_mem ((Sum.inl.inj hda).symm ▸ ha_mem)⟩
    · change List.ofFn (S.toPolygonalComplex.subdivideSide a R) = L' ++ L'
      rw [PolygonalComplex.ofFn_subdivideSide, ← faceSides, hsides, List.flatMap_append]
      have hLflat : (L.flatMap fun e ↦
          if e = a ∨ e = S.graph.rev a then [.inl e, S.graph.subdivideLast a e] else [.inl e]) =
          L' := by
        rw [hL_eq, List.flatMap_append, hflat init hinit_ne]
        simp [L']
      rw [hLflat]
    · have hsrc_split : (init.map S.graph.src).map some ++ [some (S.graph.src a)] =
          (L.map S.graph.src).map some := by
        rw [hL_eq, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
      have hsrc_inl : ∀ d : S.graph.E, S'.graph.src (.inl d) = some (S.graph.src d) :=
        fun _ ↦ rfl
      have hsrc_inr : S'.graph.src (.inr true) = none := rfl
      have hL'_src : L'.map S'.graph.src = (L.map S.graph.src).map some ++ [none] := by
        simp only [L', List.map_append, List.map_map, List.map_cons, List.map_nil, hsrc_inl,
          hsrc_inr]
        have hcomp : S'.graph.src ∘ Sum.inl = some ∘ S.graph.src := funext hsrc_inl
        rw [hcomp, ← List.map_map, show [some (S.graph.src a), none] =
            [some (S.graph.src a)] ++ [none] from rfl, ← List.append_assoc, hsrc_split,
          List.map_map]
      rw [hL'_src, hsrc, List.map_map]
      rw [List.finRange_succ_last (n := k + 1), List.map_append, List.map_map, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun i _ ↦ ?_
        simp [eV']
      · simp [eV']

end InductiveSurgery

end PaperLib.LineArrangement

end
