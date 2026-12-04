module

public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenFaceCycle
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenSplitGeometry

/-!
# Face Lifting and Contiguous Neighbor Arcs for Thomassen Uncontraction

Provides the computable quotient lift `SimpleGraph.contractLift`, cycle / strict-convexity /
directed-edge lifting lemmas for unchanged, `x`-lifted, `y`-lifted, split, and triangular faces
under `splitVertexPos`, and the Kuratowski contiguous neighbor-arc partition along a lifted face
cycle around a contracted vertex `z = contractProj s(x, y) x`.

## Main declarations

* `SimpleGraph.contractLift`: computable lift from `Quotient (edgeSetoid s(x, y))` to `V` sending
  `contractProj s(x, y) x` to `a` and every other vertex to itself.
* `SimpleGraph.hasDirEdge_map_iff`, `SimpleGraph.hasDirEdge_triangle_iff`,
  `SimpleGraph.isCycleList_triangle`.
* `SimpleGraph.liftFace_notMem_*`, `SimpleGraph.liftFace_x_*`, `SimpleGraph.liftFace_y_*`,
  `SimpleGraph.splitFace_yx_*`, `SimpleGraph.splitFace_xy_*`,
  `SimpleGraph.tri_yx_isStrictConvexPoly`, `SimpleGraph.tri_xy_isStrictConvexPoly`.
* `SimpleGraph.exists_neighbor_arc_of_cycle_fan`: contiguous-arc partition of `N_G(x) \ {y}` and
  `N_G(y) \ {x}` along a cycle in `G / s(x, y) - z`.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set

section ContractLift

variable {V : Type*}

/-- Lift vertices of `G.contractEdge s(x, y)` back to `V`, sending the contracted vertex
`contractProj s(x, y) x` to `a` and every vertex outside `{x, y}` to itself. -/
def contractLift [DecidableEq V] (x y a : V) : Quotient (edgeSetoid s(x, y)) → V :=
  Quotient.lift (fun v ↦ if v = x ∨ v = y then a else v) fun _ _ h ↦ by
    rcases h with rfl | hs
    · rfl
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma contractLift_proj [DecidableEq V] (x y a v : V) :
    contractLift x y a (contractProj s(x, y) v) = if v = x ∨ v = y then a else v := rfl

lemma contractLift_z [DecidableEq V] (x y a : V) :
    contractLift x y a (contractProj s(x, y) x) = a := by
  simp [contractLift_proj]

lemma contractLift_proj_of_ne [DecidableEq V] {x y a v : V} (hvx : v ≠ x) (hvy : v ≠ y) :
    contractLift x y a (contractProj s(x, y) v) = v := by
  simp [contractLift_proj, hvx, hvy]

lemma contractProj_eq_z_iff' {x y v : V} :
    contractProj s(x, y) v = contractProj s(x, y) x ↔ v = x ∨ v = y := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  constructor
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma contractProj_contractLift [DecidableEq V] {x y a : V} (ha : a = x ∨ a = y)
    (q : Quotient (edgeSetoid s(x, y))) :
    contractProj s(x, y) (contractLift x y a q) = q := by
  induction q using Quotient.inductionOn with
  | h v =>
    change contractProj s(x, y) (if v = x ∨ v = y then a else v) = contractProj s(x, y) v
    split_ifs with h
    · exact (contractProj_eq_z_iff'.mpr ha).trans (contractProj_eq_z_iff'.mpr h).symm
    · rfl

lemma contractLift_injective [DecidableEq V] {x y a : V} (ha : a = x ∨ a = y) :
    Injective (contractLift x y a) :=
  LeftInverse.injective (contractProj_contractLift ha)

lemma contractLift_x_ne_y [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (q : Quotient (edgeSetoid s(x, y))) : contractLift x y x q ≠ y := by
  induction q using Quotient.inductionOn with
  | h v =>
    change (if v = x ∨ v = y then x else v) ≠ y
    split_ifs with h
    · exact hxy
    · exact fun hvy ↦ h (Or.inr hvy)

lemma contractLift_y_ne_x [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (q : Quotient (edgeSetoid s(x, y))) : contractLift x y y q ≠ x := by
  induction q using Quotient.inductionOn with
  | h v =>
    change (if v = x ∨ v = y then y else v) ≠ x
    split_ifs with h
    · exact hxy.symm
    · exact fun hvx ↦ h (Or.inl hvx)

lemma contractLift_eq_of_ne_z [DecidableEq V] {x y a b : V}
    {q : Quotient (edgeSetoid s(x, y))} (hq : q ≠ contractProj s(x, y) x) :
    contractLift x y a q = contractLift x y b q := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hnot : ¬ (v = x ∨ v = y) := fun h ↦ hq (contractProj_eq_z_iff'.mpr h)
    change (if v = x ∨ v = y then a else v) = if v = x ∨ v = y then b else v
    simp [hnot]

lemma contractLift_ne_xy_of_ne_z [DecidableEq V] {x y a : V}
    {q : Quotient (edgeSetoid s(x, y))} (hq : q ≠ contractProj s(x, y) x) :
    contractLift x y a q ≠ x ∧ contractLift x y a q ≠ y := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hnot : ¬ (v = x ∨ v = y) := fun h ↦ hq (contractProj_eq_z_iff'.mpr h)
    push Not at hnot
    change contractLift x y a (contractProj s(x, y) v) ≠ x ∧
      contractLift x y a (contractProj s(x, y) v) ≠ y
    rw [contractLift_proj_of_ne hnot.1 hnot.2]
    exact hnot

lemma contractLift_proj_of_ne_y [DecidableEq V] {x y v : V} (hvy : v ≠ y) :
    contractLift x y x (contractProj s(x, y) v) = v := by
  rw [contractLift_proj]
  split_ifs with h
  · exact (h.resolve_right hvy).symm
  · rfl

lemma contractLift_proj_of_ne_x [DecidableEq V] {x y v : V} (hvx : v ≠ x) :
    contractLift x y y (contractProj s(x, y) v) = v := by
  rw [contractLift_proj]
  split_ifs with h
  · exact (h.resolve_left hvx).symm
  · rfl

lemma contractLift_adj_of_ne_z [DecidableEq V] {G : SimpleGraph V} {x y a : V}
    {q₁ q₂ : Quotient (edgeSetoid s(x, y))}
    (hq₁ : q₁ ≠ contractProj s(x, y) x) (hq₂ : q₂ ≠ contractProj s(x, y) x)
    (hadj : (G.contractEdge s(x, y)).Adj q₁ q₂) :
    G.Adj (contractLift x y a q₁) (contractLift x y a q₂) := by
  rw [contractEdge_adj_iff] at hadj
  rcases hadj with ⟨_, u, v, huv, rfl, rfl⟩
  have hu : u ≠ x ∧ u ≠ y := by
    have := mt contractProj_eq_z_iff'.mpr hq₁; push Not at this; exact this
  have hv : v ≠ x ∧ v ≠ y := by
    have := mt contractProj_eq_z_iff'.mpr hq₂; push Not at this; exact this
  rwa [contractLift_proj_of_ne hu.1 hu.2, contractLift_proj_of_ne hv.1 hv.2]

lemma contractLift_adj_z_iff [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {q : Quotient (edgeSetoid s(x, y))} (hq : q ≠ contractProj s(x, y) x) :
    (G.contractEdge s(x, y)).Adj (contractProj s(x, y) x) q ↔
      G.Adj x (contractLift x y x q) ∨ G.Adj y (contractLift x y x q) := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hv : v ≠ x ∧ v ≠ y := by
      have := mt contractProj_eq_z_iff'.mpr hq; push Not at this; exact this
    change (G.contractEdge s(x, y)).Adj (contractProj s(x, y) x) (contractProj s(x, y) v) ↔
      G.Adj x (contractLift x y x (contractProj s(x, y) v)) ∨
        G.Adj y (contractLift x y x (contractProj s(x, y) v))
    rw [contractLift_proj_of_ne hv.1 hv.2, contractEdge_adj_iff]
    constructor
    · rintro ⟨_, a, b, hab, ha, hb⟩
      have ha' : a = x ∨ a = y := contractProj_eq_z_iff'.mp ha
      have hb' : b = v := by
        rcases contractProj_eq_iff.mp hb with rfl | hs
        · rfl
        · exfalso
          rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hv.2 rfl
          · exact hv.1 rfl
      rw [hb'] at hab
      rcases ha' with rfl | rfl
      · exact Or.inl hab
      · exact Or.inr hab
    · rintro (hxv | hyv)
      · exact ⟨hq.symm, x, v, hxv, rfl, rfl⟩
      · exact ⟨hq.symm, y, v, hyv, contractProj_eq_z_iff'.mpr (Or.inr rfl), rfl⟩

lemma splitVertexPos_contractLift_x [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ)
    (q : Quotient (edgeSetoid s(x, y))) :
    splitVertexPos D u ε (contractLift x y x q) = D.ν q := by
  rw [splitVertexPos_of_ne D u ε (contractLift_x_ne_y hxy q),
    contractProj_contractLift (Or.inl rfl)]

lemma splitVertexPos_contractLift_y_of_ne [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ)
    {q : Quotient (edgeSetoid s(x, y))} (hq : q ≠ contractProj s(x, y) x) :
    splitVertexPos D u ε (contractLift x y y q) = D.ν q := by
  rw [splitVertexPos_of_ne D u ε (contractLift_ne_xy_of_ne_z hq).2,
    contractProj_contractLift (Or.inr rfl)]

lemma splitVertexPos_contractLift_y_z [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ) :
    splitVertexPos D u ε (contractLift x y y (contractProj s(x, y) x)) =
      D.ν (contractProj s(x, y) x) + ε • u := by
  rw [contractLift_z, splitVertexPos_y]

end ContractLift

section DirEdgeHelpers

variable {V W : Type*}

lemma hasDirEdge_map_iff {f : V → W} (hf : Injective f) (L : List V) (a b : V) :
    hasDirEdge (L.map f) (f a) (f b) ↔ hasDirEdge L a b := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    rw [List.length_map] at hi
    refine ⟨i, hi, hf ?_, hf ?_⟩
    · simpa only [List.getElem_map] using h1
    · simpa only [List.getElem_map, List.length_map] using h2
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨i, by rw [List.length_map]; exact hi, by simp, ?_⟩
    simp only [List.getElem_map, List.length_map]

lemma hasDirEdge_map_mem {f : V → W} {L : List V} {u v : W}
    (h : hasDirEdge (L.map f) u v) : (∃ a ∈ L, f a = u) ∧ (∃ b ∈ L, f b = v) := by
  rcases h with ⟨i, hi, rfl, rfl⟩
  exact ⟨List.mem_map.mp (List.getElem_mem hi), List.mem_map.mp (List.getElem_mem _)⟩

lemma hasDirEdge_triangle_iff (a b c u v : V) :
    hasDirEdge [a, b, c] u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a) := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi' with rfl | rfl | rfl
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
    · simp only [List.length_cons, List.length_nil] at h2
      exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp, rfl, rfl⟩
    · exact ⟨1, by simp, rfl, rfl⟩
    · exact ⟨2, by simp, rfl, by simp⟩

lemma isCycleList_triangle {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.IsCycleList [a, b, c] := by
  refine ⟨by simp, by simp [hab.ne, hbc.ne, hca.ne.symm], fun i ↦ ?_⟩
  match i with
  | ⟨0, _⟩ => exact hab
  | ⟨1, _⟩ => exact hbc
  | ⟨2, _⟩ => simpa using hca

lemma hasDirEdge_cons_cons_iff {a b c d : V} {mid : List V} {u v : V} :
    hasDirEdge (a :: b :: c :: (mid ++ [d])) u v ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = d ∧ v = a) ∨
        ∃ (k : ℕ) (hk : k + 1 < (c :: (mid ++ [d])).length),
          (c :: (mid ++ [d]))[k] = u ∧ (c :: (mid ++ [d]))[k + 1] = v := by
  set tail := c :: (mid ++ [d]) with htaildef
  set L := a :: b :: tail with hLdef
  have hlenT : tail.length = mid.length + 2 := by simp [htaildef]
  have hlenL : L.length = mid.length + 4 := by simp [hLdef, hlenT]
  have hL_tail : ∀ (m : ℕ) (hm : m + 2 < L.length), L[m + 2]'hm = tail[m]'(by omega) :=
    fun _ _ ↦ rfl
  have hT_last : tail[mid.length + 1]'(by omega) = d := by
    simp [htaildef, List.getElem_append_right]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1] at h2
      exact Or.inl ⟨h1.symm, h2.symm⟩
    · by_cases hi1 : i = 1
      · subst hi1
        have hmod2 : (1 + 1) % L.length = 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod2] at h2
        exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · by_cases hilast : i = mid.length + 3
        · subst hilast
          have hmod0 : (mid.length + 3 + 1) % L.length = 0 := by
            rw [show mid.length + 3 + 1 = L.length by omega, Nat.mod_self]
          simp only [hmod0] at h2
          have h1' : L[mid.length + 3]'hi = d :=
            (hL_tail (mid.length + 1) hi).trans hT_last
          exact Or.inr (Or.inr (Or.inl ⟨h1.symm.trans h1', h2.symm⟩))
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
          have hk : k + 1 < tail.length := by omega
          have hmod : (k + 2 + 1) % L.length = (k + 1) + 2 := Nat.mod_eq_of_lt (by omega)
          have hu : tail[k]'(by omega) = u := (hL_tail k hi).symm.trans h1
          have hv : tail[k + 1]'hk = v := by
            simp only [hmod] at h2
            exact (hL_tail (k + 1) (by omega)).symm.trans h2
          exact Or.inr (Or.inr (Or.inr ⟨k, hk, hu, hv⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · refine ⟨0, by omega, rfl, ?_⟩
      have hmod1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1]; rfl
    · refine ⟨1, by omega, rfl, ?_⟩
      have hmod2 : (1 + 1) % L.length = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod2]; rfl
    · refine ⟨mid.length + 3, by omega, (hL_tail (mid.length + 1) (by omega)).trans hT_last, ?_⟩
      have hmod0 : (mid.length + 3 + 1) % L.length = 0 := by
        rw [show mid.length + 3 + 1 = L.length by omega, Nat.mod_self]
      simp only [hmod0]; rfl
    · have hk' : k + 1 < tail.length := hk
      refine ⟨k + 2, by omega, hL_tail k (by omega), ?_⟩
      have hmod : (k + 2 + 1) % L.length = (k + 1) + 2 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      exact hL_tail (k + 1) (by omega)

lemma hasDirEdge_head_tail_iff {z c d : V} {mid : List V} {u v : V}
    (hu : u ≠ z) (hv : v ≠ z) :
    hasDirEdge (z :: c :: (mid ++ [d])) u v ↔
      ∃ (k : ℕ) (hk : k + 1 < (c :: (mid ++ [d])).length),
        (c :: (mid ++ [d]))[k] = u ∧ (c :: (mid ++ [d]))[k + 1] = v := by
  set tail := c :: (mid ++ [d]) with htaildef
  set L := z :: tail with hLdef
  have hlenT : tail.length = mid.length + 2 := by simp [htaildef]
  have hlenL : L.length = mid.length + 3 := by simp [hLdef, hlenT]
  have hL_tail : ∀ (m : ℕ) (hm : m + 1 < L.length), L[m + 1]'hm = tail[m]'(by omega) :=
    fun _ _ ↦ rfl
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have hi0 : i ≠ 0 := by
      rintro rfl; exact hu h1.symm
    have hilast : i ≠ mid.length + 2 := by
      rintro rfl
      have hmod0 : (mid.length + 2 + 1) % L.length = 0 := by
        rw [show mid.length + 2 + 1 = L.length by omega, Nat.mod_self]
      simp only [hmod0] at h2
      exact hv h2.symm
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk : k + 1 < tail.length := by omega
    have hmod : (k + 1 + 1) % L.length = (k + 1) + 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨k, hk, (hL_tail k hi).symm.trans h1, ?_⟩
    simp only [hmod] at h2
    exact (hL_tail (k + 1) (by omega)).symm.trans h2
  · rintro ⟨k, hk, rfl, rfl⟩
    have hk' : k + 1 < tail.length := hk
    refine ⟨k + 1, by omega, hL_tail k (by omega), ?_⟩
    have hmod : (k + 1 + 1) % L.length = (k + 1) + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    exact hL_tail (k + 1) (by omega)

end DirEdgeHelpers

section FaceLifting

variable {V : Type*}

/-- Lifting a cycle `L` avoiding `z` via `contractLift x y x` gives a cycle in `G`. -/
lemma liftFace_notMem_isCycleList [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {L : List (Quotient (edgeSetoid s(x, y)))}
    (hL : (G.contractEdge s(x, y)).IsCycleList L) (hz : contractProj s(x, y) x ∉ L) :
    G.IsCycleList (L.map (contractLift x y x)) := by
  refine ⟨by rw [List.length_map]; exact hL.1,
    hL.2.1.map (contractLift_injective (Or.inl rfl)), fun i ↦ ?_⟩
  have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
  have hmod : (i.val + 1) % (L.map (contractLift x y x)).length = (i.val + 1) % L.length := by
    simp only [List.length_map]
  simp only [List.getElem_map, hmod]
  exact contractLift_adj_of_ne_z
    (fun h ↦ hz (h ▸ List.getElem_mem hi))
    (fun h ↦ hz (h ▸ List.getElem_mem _))
    (hL.2.2 ⟨i.val, hi⟩)

/-- Lifting any strictly convex polygon `L` via `contractLift x y x` preserves strict convexity
for ALL `ε` under `splitVertexPos D u ε`. -/
lemma liftFace_x_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ)
    {L : List (Quotient (edgeSetoid s(x, y)))} (hL : IsStrictConvexPoly D.ν L) :
    IsStrictConvexPoly (splitVertexPos D u ε) (L.map (contractLift x y x)) := by
  refine ⟨by rw [List.length_map]; exact hL.1,
    hL.2.1.map (contractLift_injective (Or.inl rfl)), fun i j hji hjn ↦ ?_⟩
  have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
  have hj : j.val < L.length := by simpa only [List.length_map] using j.isLt
  have hmod : (i.val + 1) % (L.map (contractLift x y x)).length = (i.val + 1) % L.length := by
    simp only [List.length_map]
  simp only [List.getElem_map, hmod, splitVertexPos_contractLift_x hxy D u ε]
  exact hL.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
    (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)))
    (by simpa only [List.length_map] using hjn)

lemma liftFace_x_polyClosed [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ) (ε : ℝ)
    (L : List (Quotient (edgeSetoid s(x, y)))) :
    polyClosed (splitVertexPos D u ε) (L.map (contractLift x y x)) = polyClosed D.ν L := by
  ext p
  simp only [mem_polyClosed_iff]
  constructor
  · intro h i
    have hi : i.val < (L.map (contractLift x y x)).length := by rw [List.length_map]; exact i.isLt
    have hcr := h ⟨i.val, hi⟩
    have hmod : (i.val + 1) % (L.map (contractLift x y x)).length = (i.val + 1) % L.length := by
      simp only [List.length_map]
    simpa only [List.getElem_map, hmod, splitVertexPos_contractLift_x hxy D u ε] using hcr
  · intro h i
    have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
    have hmod : (i.val + 1) % (L.map (contractLift x y x)).length = (i.val + 1) % L.length := by
      simp only [List.length_map]
    simpa only [List.getElem_map, hmod, splitVertexPos_contractLift_x hxy D u ε] using h ⟨i.val, hi⟩

lemma liftFace_notMem_hasDirEdge [DecidableEq V] {x y : V}
    {L : List (Quotient (edgeSetoid s(x, y)))} (hz : contractProj s(x, y) x ∉ L) (a b : V) :
    hasDirEdge (L.map (contractLift x y x)) a b ↔
      a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
        hasDirEdge L (contractProj s(x, y) a) (contractProj s(x, y) b) := by
  constructor
  · intro h
    obtain ⟨⟨qa, hqa, rfl⟩, ⟨qb, hqb, rfl⟩⟩ := hasDirEdge_map_mem h
    have ha_ne : contractLift x y x qa ≠ x ∧ contractLift x y x qa ≠ y :=
      contractLift_ne_xy_of_ne_z (fun heq ↦ hz (heq ▸ hqa))
    have hb_ne : contractLift x y x qb ≠ x ∧ contractLift x y x qb ≠ y :=
      contractLift_ne_xy_of_ne_z (fun heq ↦ hz (heq ▸ hqb))
    refine ⟨ha_ne.1, ha_ne.2, hb_ne.1, hb_ne.2, ?_⟩
    rw [contractProj_contractLift (Or.inl rfl), contractProj_contractLift (Or.inl rfl)]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inl rfl)) L qa qb).mp h
  · rintro ⟨hax, hay, hbx, hby, hdir⟩
    rw [← contractLift_proj_of_ne hax hay (a := x), ← contractLift_proj_of_ne hbx hby (a := x)]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inl rfl)) L _ _).mpr hdir

lemma liftFace_x_hasDirEdge [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (L : List (Quotient (edgeSetoid s(x, y)))) (a b : V) :
    hasDirEdge (L.map (contractLift x y x)) a b ↔
      a ≠ y ∧ b ≠ y ∧ hasDirEdge L (contractProj s(x, y) a) (contractProj s(x, y) b) := by
  constructor
  · intro h
    obtain ⟨⟨qa, _, rfl⟩, ⟨qb, _, rfl⟩⟩ := hasDirEdge_map_mem h
    refine ⟨contractLift_x_ne_y hxy qa, contractLift_x_ne_y hxy qb, ?_⟩
    rw [contractProj_contractLift (Or.inl rfl), contractProj_contractLift (Or.inl rfl)]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inl rfl)) L qa qb).mp h
  · rintro ⟨hay, hby, hdir⟩
    rw [← contractLift_proj_of_ne_y hay, ← contractLift_proj_of_ne_y hby]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inl rfl)) L _ _).mpr hdir

lemma liftFace_y_hasDirEdge [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (L : List (Quotient (edgeSetoid s(x, y)))) (a b : V) :
    hasDirEdge (L.map (contractLift x y y)) a b ↔
      a ≠ x ∧ b ≠ x ∧ hasDirEdge L (contractProj s(x, y) a) (contractProj s(x, y) b) := by
  constructor
  · intro h
    obtain ⟨⟨qa, _, rfl⟩, ⟨qb, _, rfl⟩⟩ := hasDirEdge_map_mem h
    refine ⟨contractLift_y_ne_x hxy qa, contractLift_y_ne_x hxy qb, ?_⟩
    rw [contractProj_contractLift (Or.inr rfl), contractProj_contractLift (Or.inr rfl)]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inr rfl)) L qa qb).mp h
  · rintro ⟨hax, hbx, hdir⟩
    rw [← contractLift_proj_of_ne_x hax, ← contractLift_proj_of_ne_x hbx]
    exact (hasDirEdge_map_iff (contractLift_injective (Or.inr rfl)) L _ _).mpr hdir

/-- Lifting a cycle `L` containing `z` via `contractLift x y a` (`a = x` or `a = y`) produces a
cycle in `G` whenever `a` is adjacent to both cyclic neighbors of `z` in `L`. -/
lemma liftFace_mem_isCycleList [DecidableEq V] {G : SimpleGraph V} {x y a : V}
    (ha : a = x ∨ a = y) {L : List (Quotient (edgeSetoid s(x, y)))}
    (hL : (G.contractEdge s(x, y)).IsCycleList L)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂]))
    (hw₁ : G.Adj a (contractLift x y a w₁)) (hw₂ : G.Adj a (contractLift x y a w₂)) :
    G.IsCycleList (L.map (contractLift x y a)) := by
  let z := contractProj s(x, y) x
  have hL'_cyc : (G.contractEdge s(x, y)).IsCycleList (z :: w₁ :: (mid ++ [w₂])) := by
    rw [← hrot]; exact (isCycleList_rotate_iff k).mpr hL
  have hrot_map : (L.map (contractLift x y a)).rotate k =
      (z :: w₁ :: (mid ++ [w₂])).map (contractLift x y a) := by
    rw [← List.map_rotate, hrot]
  rw [← isCycleList_rotate_iff k, hrot_map]
  set R := z :: w₁ :: (mid ++ [w₂]) with hRdef
  have hnd : R.Nodup := hL'_cyc.2.1
  have hlenR : R.length = mid.length + 3 := by simp [hRdef]
  refine ⟨by rw [List.length_map]; exact hL'_cyc.1,
    hnd.map (contractLift_injective ha), fun i ↦ ?_⟩
  have hi : i.val < R.length := by simpa only [List.length_map] using i.isLt
  have hmod : (i.val + 1) % (R.map (contractLift x y a)).length = (i.val + 1) % R.length := by
    simp only [List.length_map]
  simp only [List.getElem_map, hmod]
  by_cases hi0 : i.val = 0
  · have hmod1 : (i.val + 1) % R.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    have hR0 : R[i.val] = z := by simp only [hi0]; rfl
    have hR1 : R[(i.val + 1) % R.length]'(Nat.mod_lt _ (by omega)) = w₁ := by
      simp only [hmod1]; rfl
    rw [hR0, hR1, contractLift_z]; exact hw₁
  · by_cases hilast : i.val = mid.length + 2
    · have hmod0 : (i.val + 1) % R.length = 0 := by
        rw [show i.val + 1 = R.length by omega, Nat.mod_self]
      have hRl : R[i.val] = w₂ := by simp [hRdef, hilast, List.getElem_append_right]
      have hR0 : R[(i.val + 1) % R.length]'(Nat.mod_lt _ (by omega)) = z := by
        simp only [hmod0]; rfl
      rw [hRl, hR0, contractLift_z]; exact hw₂.symm
    · have hlt1 : i.val + 1 < R.length := by omega
      have hmod' : (i.val + 1) % R.length = i.val + 1 := Nat.mod_eq_of_lt hlt1
      have hne1 : R[i.val] ≠ z := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans (show z = R[0]'(by omega) from rfl))
        omega
      have hne2 : R[(i.val + 1) % R.length]'(Nat.mod_lt _ (by omega)) ≠ z := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hnd).mp (h.trans (show z = R[0]'(by omega) from rfl))
        rw [hmod'] at this; omega
      exact contractLift_adj_of_ne_z hne1 hne2 (hL'_cyc.2.2 ⟨i.val, hi⟩)

/-- Lifting a strictly convex polygon `L` via `contractLift x y y` remains strictly convex under
`splitVertexPos D u ε` for all sufficiently small `ε > 0`. -/
lemma liftFace_y_eventually_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (D : ConvexDrawing (G.contractEdge s(x, y))) (u : ℂ)
    {L : List (Quotient (edgeSetoid s(x, y)))} (hL : IsStrictConvexPoly D.ν L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (splitVertexPos D u ε) (L.map (contractLift x y y)) := by
  let ν₀ : V → ℂ := fun v ↦ D.ν (contractProj s(x, y) v)
  have hL₀ : IsStrictConvexPoly ν₀ (L.map (contractLift x y y)) := by
    refine ⟨by rw [List.length_map]; exact hL.1,
      hL.2.1.map (contractLift_injective (Or.inr rfl)), fun i j hji hjn ↦ ?_⟩
    have hi : i.val < L.length := by simpa only [List.length_map] using i.isLt
    have hj : j.val < L.length := by simpa only [List.length_map] using j.isLt
    have hmod : (i.val + 1) % (L.map (contractLift x y y)).length = (i.val + 1) % L.length := by
      simp only [List.length_map]
    simp only [List.getElem_map, hmod, ν₀, contractProj_contractLift (Or.inr rfl)]
    exact hL.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)))
      (by simpa only [List.length_map] using hjn)
  obtain ⟨δ, hδ, hpert⟩ := hL₀.eventually_perturb_vertex y
  have hν₀y : ν₀ y = D.ν (contractProj s(x, y) x) := by
    dsimp only [ν₀]; rw [contractProj_eq_z_iff'.mpr (Or.inr rfl)]
  by_cases hu : u = 0
  · refine ⟨1, zero_lt_one, fun ε _ _ ↦ ?_⟩
    have hpos_eq : splitVertexPos D u ε = Function.update ν₀ y (ν₀ y) := by
      ext v
      by_cases hvy : v = y
      · subst hvy; rw [splitVertexPos_y, Function.update_self, hu, smul_zero, add_zero, hν₀y]
      · rw [splitVertexPos_of_ne D u ε hvy, Function.update_of_ne hvy]
    rw [hpos_eq]
    exact hpert (ν₀ y) (by simpa using hδ)
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine ⟨δ / ‖u‖, div_pos hδ hunorm, fun ε hε0 hε ↦ ?_⟩
    have hpos_eq : splitVertexPos D u ε = Function.update ν₀ y (ν₀ y + ε • u) := by
      ext v
      by_cases hvy : v = y
      · subst hvy; rw [splitVertexPos_y, Function.update_self, hν₀y]
      · rw [splitVertexPos_of_ne D u ε hvy, Function.update_of_ne hvy]
    rw [hpos_eq]
    refine hpert (ν₀ y + ε • u) ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
    exact (lt_div_iff₀ hunorm).mp hε

/-- Splitting a rotated face `z :: w₁ :: (mid ++ [w₂])` into
`y :: x :: (w₁ :: (mid ++ [w₂])).map liftX` gives a cycle list in `G` whenever
`x ~ y`, `x ~ liftX w₁`, and `y ~ liftX w₂`. -/
lemma splitFace_yx_isCycleList [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {L : List (Quotient (edgeSetoid s(x, y)))}
    (hL : (G.contractEdge s(x, y)).IsCycleList L)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂]))
    (hw₁ : G.Adj x (contractLift x y x w₁)) (hw₂ : G.Adj y (contractLift x y x w₂)) :
    G.IsCycleList (y :: x :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) := by
  let z := contractProj s(x, y) x
  have hR_cyc : (G.contractEdge s(x, y)).IsCycleList (z :: w₁ :: (mid ++ [w₂])) := by
    rw [← hrot]; exact (isCycleList_rotate_iff k).mpr hL
  set tailQ := w₁ :: (mid ++ [w₂]) with htailQdef
  set tail := tailQ.map (contractLift x y x) with htaildef
  have hz_not : z ∉ tailQ := (List.nodup_cons.mp hR_cyc.2.1).1
  have htail_nd : tail.Nodup :=
    (List.nodup_cons.mp hR_cyc.2.1).2.map (contractLift_injective (Or.inl rfl))
  have hx_not : x ∉ tail := by
    intro hx
    rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    exact (contractLift_ne_xy_of_ne_z (fun h ↦ hz_not (by dsimp only [z]; rwa [← h]))).1 hqx
  have hy_not : y ∉ tail := by
    intro hy
    rcases List.mem_map.mp hy with ⟨q, _, hqy⟩
    exact contractLift_x_ne_y hxy.ne q hqy
  have hnd : (y :: x :: tail).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hxy.ne.symm, hy_not], List.nodup_cons.mpr ⟨hx_not, htail_nd⟩⟩
  have hlenT : tail.length = mid.length + 2 := by simp [htaildef, htailQdef]
  have hlenL' : (y :: x :: tail).length = mid.length + 4 := by simp [hlenT]
  refine ⟨by omega, hnd, fun i ↦ ?_⟩
  set u := (y :: x :: tail)[i.val]
  set v := (y :: x :: tail)[(i.val + 1) % (y :: x :: tail).length]'(Nat.mod_lt _ (by omega))
  have hdir : hasDirEdge (y :: x :: tail) u v := ⟨i.val, i.isLt, rfl, rfl⟩
  have hT_eq : tail = contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
      [contractLift x y x w₂]) := by simp [htaildef, htailQdef]
  rw [hT_eq] at hdir
  rcases hasDirEdge_cons_cons_iff.mp hdir with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩
  · rw [h1, h2]; exact hxy.symm
  · rw [h1, h2]; exact hw₁
  · rw [h1, h2]; exact hw₂.symm
  · rw [← h1, ← h2]
    have hT_eq' : contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]) = tail := hT_eq.symm
    have hr' : r + 1 < tailQ.length := by
      have : r + 1 < tail.length := by simpa only [hT_eq'] using hr
      simpa only [htaildef, List.length_map] using this
    have h1' : (contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]))[r]'(by omega) = contractLift x y x (tailQ[r]'(by omega)) := by
      simp only [hT_eq', htaildef, List.getElem_map]
    have h2' : (contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]))[r + 1]'hr = contractLift x y x (tailQ[r + 1]'hr') := by
      simp only [hT_eq', htaildef, List.getElem_map]
    rw [h1', h2']
    have hq1 : tailQ[r]'(by omega) ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hq2 : tailQ[r + 1]'hr' ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hdirQ : hasDirEdge (z :: tailQ) (tailQ[r]'(by omega)) (tailQ[r + 1]'hr') :=
      (hasDirEdge_head_tail_iff hq1 hq2).mpr ⟨r, hr', rfl, rfl⟩
    exact contractLift_adj_of_ne_z hq1 hq2 (hR_cyc.adj_of_hasDirEdge hdirQ)

/-- Splitting a rotated face `z :: w₁ :: (mid ++ [w₂])` into
`x :: y :: (w₁ :: (mid ++ [w₂])).map liftX` gives a cycle list in `G` whenever
`x ~ y`, `y ~ liftX w₁`, and `x ~ liftX w₂`. -/
lemma splitFace_xy_isCycleList [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {L : List (Quotient (edgeSetoid s(x, y)))}
    (hL : (G.contractEdge s(x, y)).IsCycleList L)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂]))
    (hw₁ : G.Adj y (contractLift x y x w₁)) (hw₂ : G.Adj x (contractLift x y x w₂)) :
    G.IsCycleList (x :: y :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) := by
  let z := contractProj s(x, y) x
  have hR_cyc : (G.contractEdge s(x, y)).IsCycleList (z :: w₁ :: (mid ++ [w₂])) := by
    rw [← hrot]; exact (isCycleList_rotate_iff k).mpr hL
  set tailQ := w₁ :: (mid ++ [w₂]) with htailQdef
  set tail := tailQ.map (contractLift x y x) with htaildef
  have hz_not : z ∉ tailQ := (List.nodup_cons.mp hR_cyc.2.1).1
  have htail_nd : tail.Nodup :=
    (List.nodup_cons.mp hR_cyc.2.1).2.map (contractLift_injective (Or.inl rfl))
  have hx_not : x ∉ tail := by
    intro hx
    rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    exact (contractLift_ne_xy_of_ne_z (fun h ↦ hz_not (by dsimp only [z]; rwa [← h]))).1 hqx
  have hy_not : y ∉ tail := by
    intro hy
    rcases List.mem_map.mp hy with ⟨q, _, hqy⟩
    exact contractLift_x_ne_y hxy.ne q hqy
  have hnd : (x :: y :: tail).Nodup :=
    List.nodup_cons.mpr ⟨by simp [hxy.ne, hx_not], List.nodup_cons.mpr ⟨hy_not, htail_nd⟩⟩
  have hlenT : tail.length = mid.length + 2 := by simp [htaildef, htailQdef]
  have hlenL' : (x :: y :: tail).length = mid.length + 4 := by simp [hlenT]
  refine ⟨by omega, hnd, fun i ↦ ?_⟩
  set u := (x :: y :: tail)[i.val]
  set v := (x :: y :: tail)[(i.val + 1) % (x :: y :: tail).length]'(Nat.mod_lt _ (by omega))
  have hdir : hasDirEdge (x :: y :: tail) u v := ⟨i.val, i.isLt, rfl, rfl⟩
  have hT_eq : tail = contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
      [contractLift x y x w₂]) := by simp [htaildef, htailQdef]
  rw [hT_eq] at hdir
  rcases hasDirEdge_cons_cons_iff.mp hdir with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩
  · rw [h1, h2]; exact hxy
  · rw [h1, h2]; exact hw₁
  · rw [h1, h2]; exact hw₂.symm
  · rw [← h1, ← h2]
    have hT_eq' : contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]) = tail := hT_eq.symm
    have hr' : r + 1 < tailQ.length := by
      have : r + 1 < tail.length := by simpa only [hT_eq'] using hr
      simpa only [htaildef, List.length_map] using this
    have h1' : (contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]))[r]'(by omega) = contractLift x y x (tailQ[r]'(by omega)) := by
      simp only [hT_eq', htaildef, List.getElem_map]
    have h2' : (contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
        [contractLift x y x w₂]))[r + 1]'hr = contractLift x y x (tailQ[r + 1]'hr') := by
      simp only [hT_eq', htaildef, List.getElem_map]
    rw [h1', h2']
    have hq1 : tailQ[r]'(by omega) ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hq2 : tailQ[r + 1]'hr' ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hdirQ : hasDirEdge (z :: tailQ) (tailQ[r]'(by omega)) (tailQ[r + 1]'hr') :=
      (hasDirEdge_head_tail_iff hq1 hq2).mpr ⟨r, hr', rfl, rfl⟩
    exact contractLift_adj_of_ne_z hq1 hq2 (hR_cyc.adj_of_hasDirEdge hdirQ)

/-- Directed-edge characterization of a `yx`-split face. -/
lemma splitFace_yx_hasDirEdge [DecidableEq V] {x y : V}
    {L : List (Quotient (edgeSetoid s(x, y)))} (hndL : L.Nodup)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂])) (a b : V) :
    hasDirEdge (y :: x :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) a b ↔
      (a = y ∧ b = x) ∨
      (a = x ∧ b = contractLift x y x w₁) ∨
      (a = contractLift x y x w₂ ∧ b = y) ∨
      (a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
        hasDirEdge L (contractProj s(x, y) a) (contractProj s(x, y) b)) := by
  let z := contractProj s(x, y) x
  have hR_nd : (z :: w₁ :: (mid ++ [w₂])).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.mpr hndL
  set tailQ := w₁ :: (mid ++ [w₂]) with htailQdef
  set tail := tailQ.map (contractLift x y x) with htaildef
  have hz_not : z ∉ tailQ := (List.nodup_cons.mp hR_nd).1
  have hT_eq : tail = contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
      [contractLift x y x w₂]) := by simp [htaildef, htailQdef]
  change hasDirEdge (y :: x :: tail) a b ↔ _
  rw [hT_eq, hasDirEdge_cons_cons_iff]
  refine or_congr_right (or_congr_right (or_congr_right ?_))
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    have hr' : r + 1 < tailQ.length := by
      have : r + 1 < tail.length := by simpa only [← hT_eq] using hr
      simpa only [htaildef, List.length_map] using this
    have ha_eq : contractLift x y x (tailQ[r]'(by omega)) = a := by
      simpa only [← hT_eq, htaildef, List.getElem_map] using h1
    have hb_eq : contractLift x y x (tailQ[r + 1]'hr') = b := by
      simpa only [← hT_eq, htaildef, List.getElem_map] using h2
    have hq1 : tailQ[r]'(by omega) ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hq2 : tailQ[r + 1]'hr' ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have ha_ne := contractLift_ne_xy_of_ne_z (a := x) hq1
    have hb_ne := contractLift_ne_xy_of_ne_z (a := x) hq2
    refine ⟨ha_eq ▸ ha_ne.1, ha_eq ▸ ha_ne.2, hb_eq ▸ hb_ne.1, hb_eq ▸ hb_ne.2, ?_⟩
    rw [← hasDirEdge_rotate k, hrot, ← ha_eq, ← hb_eq,
      contractProj_contractLift (Or.inl rfl), contractProj_contractLift (Or.inl rfl)]
    exact (hasDirEdge_head_tail_iff hq1 hq2).mpr ⟨r, hr', rfl, rfl⟩
  · rintro ⟨hax, hay, hbx, hby, hdir⟩
    rw [← hasDirEdge_rotate k, hrot] at hdir
    have hqa : contractProj s(x, y) a ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
    have hqb : contractProj s(x, y) b ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
    obtain ⟨r, hr, h1, h2⟩ := (hasDirEdge_head_tail_iff hqa hqb).mp hdir
    refine ⟨r, by simpa only [← hT_eq, htaildef, List.length_map] using hr, ?_, ?_⟩
    · simp only [← hT_eq, htaildef, List.getElem_map]
      exact (congrArg (contractLift x y x) h1).trans (contractLift_proj_of_ne hax hay)
    · simp only [← hT_eq, htaildef, List.getElem_map]
      exact (congrArg (contractLift x y x) h2).trans (contractLift_proj_of_ne hbx hby)

/-- Directed-edge characterization of an `xy`-split face. -/
lemma splitFace_xy_hasDirEdge [DecidableEq V] {x y : V}
    {L : List (Quotient (edgeSetoid s(x, y)))} (hndL : L.Nodup)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂])) (a b : V) :
    hasDirEdge (x :: y :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) a b ↔
      (a = x ∧ b = y) ∨
      (a = y ∧ b = contractLift x y x w₁) ∨
      (a = contractLift x y x w₂ ∧ b = x) ∨
      (a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧
        hasDirEdge L (contractProj s(x, y) a) (contractProj s(x, y) b)) := by
  let z := contractProj s(x, y) x
  have hR_nd : (z :: w₁ :: (mid ++ [w₂])).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.mpr hndL
  set tailQ := w₁ :: (mid ++ [w₂]) with htailQdef
  set tail := tailQ.map (contractLift x y x) with htaildef
  have hz_not : z ∉ tailQ := (List.nodup_cons.mp hR_nd).1
  have hT_eq : tail = contractLift x y x w₁ :: (mid.map (contractLift x y x) ++
      [contractLift x y x w₂]) := by simp [htaildef, htailQdef]
  change hasDirEdge (x :: y :: tail) a b ↔ _
  rw [hT_eq, hasDirEdge_cons_cons_iff]
  refine or_congr_right (or_congr_right (or_congr_right ?_))
  constructor
  · rintro ⟨r, hr, h1, h2⟩
    have hr' : r + 1 < tailQ.length := by
      have : r + 1 < tail.length := by simpa only [← hT_eq] using hr
      simpa only [htaildef, List.length_map] using this
    have ha_eq : contractLift x y x (tailQ[r]'(by omega)) = a := by
      simpa only [← hT_eq, htaildef, List.getElem_map] using h1
    have hb_eq : contractLift x y x (tailQ[r + 1]'hr') = b := by
      simpa only [← hT_eq, htaildef, List.getElem_map] using h2
    have hq1 : tailQ[r]'(by omega) ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have hq2 : tailQ[r + 1]'hr' ≠ z := fun h ↦ hz_not (by rw [← h]; exact List.getElem_mem _)
    have ha_ne := contractLift_ne_xy_of_ne_z (a := x) hq1
    have hb_ne := contractLift_ne_xy_of_ne_z (a := x) hq2
    refine ⟨ha_eq ▸ ha_ne.1, ha_eq ▸ ha_ne.2, hb_eq ▸ hb_ne.1, hb_eq ▸ hb_ne.2, ?_⟩
    rw [← hasDirEdge_rotate k, hrot, ← ha_eq, ← hb_eq,
      contractProj_contractLift (Or.inl rfl), contractProj_contractLift (Or.inl rfl)]
    exact (hasDirEdge_head_tail_iff hq1 hq2).mpr ⟨r, hr', rfl, rfl⟩
  · rintro ⟨hax, hay, hbx, hby, hdir⟩
    rw [← hasDirEdge_rotate k, hrot] at hdir
    have hqa : contractProj s(x, y) a ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hax hay
    have hqb : contractProj s(x, y) b ≠ z := fun h ↦ (contractProj_eq_z_iff'.mp h).elim hbx hby
    obtain ⟨r, hr, h1, h2⟩ := (hasDirEdge_head_tail_iff hqa hqb).mp hdir
    refine ⟨r, by simpa only [← hT_eq, htaildef, List.length_map] using hr, ?_, ?_⟩
    · simp only [← hT_eq, htaildef, List.getElem_map]
      exact (congrArg (contractLift x y x) h1).trans (contractLift_proj_of_ne hax hay)
    · simp only [← hT_eq, htaildef, List.getElem_map]
      exact (congrArg (contractLift x y x) h2).trans (contractLift_proj_of_ne hbx hby)

/-- Strict convexity of a `yx`-split face for all sufficiently small `ε > 0`. -/
lemma splitFace_yx_eventually_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (D : ConvexDrawing (G.contractEdge s(x, y))) {u : ℂ}
    {L : List (Quotient (edgeSetoid s(x, y)))} (hL : IsStrictConvexPoly D.ν L)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂]))
    (hw₁ : 0 < cross2D (D.ν w₁ - D.ν (contractProj s(x, y) x)) u)
    (hw₂ : 0 < cross2D (D.ν w₂ - D.ν (contractProj s(x, y) x)) u) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (splitVertexPos D u ε)
        (y :: x :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) := by
  let z := contractProj s(x, y) x
  let liftX := contractLift x y x
  have hR_conv : IsStrictConvexPoly D.ν (z :: w₁ :: (mid ++ [w₂])) := by
    rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr hL
  let ν₀ : V → ℂ := fun v ↦ D.ν (contractProj s(x, y) v)
  have hmap_conv : IsStrictConvexPoly ν₀
      (x :: liftX w₁ :: (mid.map liftX ++ [liftX w₂])) := by
    have heq : (z :: w₁ :: (mid ++ [w₂])).map liftX =
        x :: liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
      simp [liftX, z, contractLift_z]
    rw [← heq]
    refine ⟨by rw [List.length_map]; exact hR_conv.1,
      hR_conv.2.1.map (contractLift_injective (Or.inl rfl)), fun i j hji hjn ↦ ?_⟩
    have hi : i.val < (z :: w₁ :: (mid ++ [w₂])).length := by
      simpa only [List.length_map] using i.isLt
    have hj : j.val < (z :: w₁ :: (mid ++ [w₂])).length := by
      simpa only [List.length_map] using j.isLt
    have hmod : (i.val + 1) % ((z :: w₁ :: (mid ++ [w₂])).map liftX).length =
        (i.val + 1) % (z :: w₁ :: (mid ++ [w₂])).length := by simp only [List.length_map]
    simp only [List.getElem_map, hmod, ν₀, liftX, contractProj_contractLift (Or.inl rfl)]
    exact hR_conv.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)))
      (by simpa only [List.length_map] using hjn)
  have hz_not : z ∉ w₁ :: (mid ++ [w₂]) := (List.nodup_cons.mp hR_conv.2.1).1
  have hx_not : x ∉ liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    have : liftX w₁ :: (mid.map liftX ++ [liftX w₂]) = (w₁ :: (mid ++ [w₂])).map liftX := by simp
    rw [this]; intro hx; rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    exact (contractLift_ne_xy_of_ne_z (fun h ↦ hz_not (by dsimp only [z]; rwa [← h]))).1 hqx
  have hy_not : y ∉ liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    have : liftX w₁ :: (mid.map liftX ++ [liftX w₂]) = (w₁ :: (mid ++ [w₂])).map liftX := by simp
    rw [this]; intro hy; rcases List.mem_map.mp hy with ⟨q, _, hqy⟩
    exact contractLift_x_ne_y hxy q hqy
  have hν₀_x : ν₀ x = D.ν z := rfl
  have hν₀_w₁ : ν₀ (liftX w₁) = D.ν w₁ := by
    dsimp only [ν₀, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
  have hν₀_w₂ : ν₀ (liftX w₂) = D.ν w₂ := by
    dsimp only [ν₀, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
  obtain ⟨ε₀, hε₀, hconv⟩ := IsStrictConvexPoly.eventually_split_head_yx (ν' := ν₀)
    hmap_conv hx_not hy_not hxy u (by rw [hν₀_w₂, hν₀_x]; exact hw₂)
    (by rw [hν₀_w₁, hν₀_x]; exact hw₁) (fun _ _ ↦ rfl)
  refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
  have hupd : Function.update (Function.update ν₀ x (ν₀ x)) y (ν₀ x + ε • u) =
      splitVertexPos D u ε := by
    rw [Function.update_eq_self]; rfl
  have hlist : (w₁ :: (mid ++ [w₂])).map liftX = liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    simp
  rw [← hupd, hlist]
  exact hconv ε h0 hlt

/-- Strict convexity of an `xy`-split face for all sufficiently small `ε > 0`. -/
lemma splitFace_xy_eventually_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (D : ConvexDrawing (G.contractEdge s(x, y))) {u : ℂ}
    {L : List (Quotient (edgeSetoid s(x, y)))} (hL : IsStrictConvexPoly D.ν L)
    {k : ℕ} {w₁ w₂ : Quotient (edgeSetoid s(x, y))} {mid : List (Quotient (edgeSetoid s(x, y)))}
    (hrot : L.rotate k = contractProj s(x, y) x :: w₁ :: (mid ++ [w₂]))
    (hw₁ : 0 < cross2D u (D.ν w₁ - D.ν (contractProj s(x, y) x)))
    (hw₂ : 0 < cross2D u (D.ν w₂ - D.ν (contractProj s(x, y) x))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsStrictConvexPoly (splitVertexPos D u ε)
        (x :: y :: (w₁ :: (mid ++ [w₂])).map (contractLift x y x)) := by
  let z := contractProj s(x, y) x
  let liftX := contractLift x y x
  have hR_conv : IsStrictConvexPoly D.ν (z :: w₁ :: (mid ++ [w₂])) := by
    rw [← hrot]; exact (isStrictConvexPoly_rotate_iff k).mpr hL
  let ν₀ : V → ℂ := fun v ↦ D.ν (contractProj s(x, y) v)
  have hmap_conv : IsStrictConvexPoly ν₀
      (x :: liftX w₁ :: (mid.map liftX ++ [liftX w₂])) := by
    have heq : (z :: w₁ :: (mid ++ [w₂])).map liftX =
        x :: liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
      simp [liftX, z, contractLift_z]
    rw [← heq]
    refine ⟨by rw [List.length_map]; exact hR_conv.1,
      hR_conv.2.1.map (contractLift_injective (Or.inl rfl)), fun i j hji hjn ↦ ?_⟩
    have hi : i.val < (z :: w₁ :: (mid ++ [w₂])).length := by
      simpa only [List.length_map] using i.isLt
    have hj : j.val < (z :: w₁ :: (mid ++ [w₂])).length := by
      simpa only [List.length_map] using j.isLt
    have hmod : (i.val + 1) % ((z :: w₁ :: (mid ++ [w₂])).map liftX).length =
        (i.val + 1) % (z :: w₁ :: (mid ++ [w₂])).length := by simp only [List.length_map]
    simp only [List.getElem_map, hmod, ν₀, liftX, contractProj_contractLift (Or.inl rfl)]
    exact hR_conv.2.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      (fun h ↦ hji (Fin.ext (by simpa using congrArg Fin.val h)))
      (by simpa only [List.length_map] using hjn)
  have hz_not : z ∉ w₁ :: (mid ++ [w₂]) := (List.nodup_cons.mp hR_conv.2.1).1
  have hx_not : x ∉ liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    have : liftX w₁ :: (mid.map liftX ++ [liftX w₂]) = (w₁ :: (mid ++ [w₂])).map liftX := by simp
    rw [this]; intro hx; rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    exact (contractLift_ne_xy_of_ne_z (fun h ↦ hz_not (by dsimp only [z]; rwa [← h]))).1 hqx
  have hy_not : y ∉ liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    have : liftX w₁ :: (mid.map liftX ++ [liftX w₂]) = (w₁ :: (mid ++ [w₂])).map liftX := by simp
    rw [this]; intro hy; rcases List.mem_map.mp hy with ⟨q, _, hqy⟩
    exact contractLift_x_ne_y hxy q hqy
  have hν₀_x : ν₀ x = D.ν z := rfl
  have hν₀_w₁ : ν₀ (liftX w₁) = D.ν w₁ := by
    dsimp only [ν₀, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
  have hν₀_w₂ : ν₀ (liftX w₂) = D.ν w₂ := by
    dsimp only [ν₀, liftX]; rw [contractProj_contractLift (Or.inl rfl)]
  obtain ⟨ε₀, hε₀, hconv⟩ := IsStrictConvexPoly.eventually_split_head_xy (ν' := ν₀)
    hmap_conv hx_not hy_not hxy u (by rw [hν₀_w₂, hν₀_x]; exact hw₂)
    (by rw [hν₀_w₁, hν₀_x]; exact hw₁) (fun _ _ ↦ rfl)
  refine ⟨ε₀, hε₀, fun ε h0 hlt ↦ ?_⟩
  have hupd : Function.update (Function.update ν₀ x (ν₀ x)) y (ν₀ x + ε • u) =
      splitVertexPos D u ε := by
    rw [Function.update_eq_self]; rfl
  have hlist : (w₁ :: (mid ++ [w₂])).map liftX = liftX w₁ :: (mid.map liftX ++ [liftX w₂]) := by
    simp
  rw [← hupd, hlist]
  exact hconv ε h0 hlt

/-- Strict convexity of the new CCW triangle `[y, x, contractLift x y x w]` for ALL `ε > 0`
whenever `0 < cross2D (D.ν w - D.ν z) u`. -/
lemma tri_yx_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (D : ConvexDrawing (G.contractEdge s(x, y))) {u : ℂ} {ε : ℝ} (hε : 0 < ε)
    {w : Quotient (edgeSetoid s(x, y))} (hw : w ≠ contractProj s(x, y) x)
    (hcr : 0 < cross2D (D.ν w - D.ν (contractProj s(x, y) x)) u) :
    IsStrictConvexPoly (splitVertexPos D u ε) [y, x, contractLift x y x w] := by
  have hne := contractLift_ne_xy_of_ne_z (a := x) hw
  refine isStrictConvexPoly_triangle hxy.symm hne.1.symm hne.2.symm ?_
  rw [splitVertexPos_y, splitVertexPos_of_ne D u ε hxy,
    splitVertexPos_contractLift_x hxy D u ε w]
  have h1 : D.ν (contractProj s(x, y) x) - (D.ν (contractProj s(x, y) x) + ε • u) =
      (-ε) • u := by rw [neg_smul]; abel
  have h2 : D.ν w - (D.ν (contractProj s(x, y) x) + ε • u) =
      (D.ν w - D.ν (contractProj s(x, y) x)) - ε • u := by abel
  rw [h1, h2, cross2D_sub_right, cross2D_smul_left, cross2D_smul_left, cross2D_smul_right,
    cross2D_self, mul_zero, mul_zero, sub_zero, cross2D_skew]
  have : -ε * -cross2D (D.ν w - D.ν (contractProj s(x, y) x)) u =
      ε * cross2D (D.ν w - D.ν (contractProj s(x, y) x)) u := by ring
  rw [this]
  exact mul_pos hε hcr

/-- Strict convexity of the new CCW triangle `[x, y, contractLift x y x w]` for ALL `ε > 0`
whenever `0 < cross2D u (D.ν w - D.ν z)`. -/
lemma tri_xy_isStrictConvexPoly [DecidableEq V] {G : SimpleGraph V} {x y : V} (hxy : x ≠ y)
    (D : ConvexDrawing (G.contractEdge s(x, y))) {u : ℂ} {ε : ℝ} (hε : 0 < ε)
    {w : Quotient (edgeSetoid s(x, y))} (hw : w ≠ contractProj s(x, y) x)
    (hcr : 0 < cross2D u (D.ν w - D.ν (contractProj s(x, y) x))) :
    IsStrictConvexPoly (splitVertexPos D u ε) [x, y, contractLift x y x w] := by
  have hne := contractLift_ne_xy_of_ne_z (a := x) hw
  refine isStrictConvexPoly_triangle hxy hne.2.symm hne.1.symm ?_
  rw [splitVertexPos_y, splitVertexPos_of_ne D u ε hxy,
    splitVertexPos_contractLift_x hxy D u ε w, add_sub_cancel_left, cross2D_smul_left]
  exact mul_pos hε hcr

end FaceLifting

section NeighborArc

variable {V : Type*}

/-- Applying `exists_contiguous_arc_partition_of_isKuratowskiPlanar` to the lifted fan cycle around
`z = contractProj s(x, y) x` in a `3`-connected Kuratowski-planar graph `G`. -/
theorem exists_neighbor_arc_of_cycle_fan [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hK : G.IsKuratowskiPlanar) {x y : V} (hxy : G.Adj x y)
    {d : ℕ} (w : Fin d → Quotient (edgeSetoid s(x, y)))
    (hadj_iff : ∀ v : Quotient (edgeSetoid s(x, y)),
      (G.contractEdge s(x, y)).Adj (contractProj s(x, y) x) v ↔ ∃ i : Fin d, w i = v)
    (cycle : List (Quotient (edgeSetoid s(x, y))))
    (hcycle : (G.contractEdge s(x, y)).IsCycleList cycle)
    (hz_not : contractProj s(x, y) x ∉ cycle)
    (idx : Fin d → Fin cycle.length) (hidx_mono : StrictMono idx)
    (hidx_get : ∀ i : Fin d, cycle[(idx i).val] = w i) :
    (∃ p q : Fin d, p < q ∧
      (∀ i : Fin d, G.Adj x (contractLift x y x (w i)) ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → ¬ G.Adj y (contractLift x y x (w i)))) ∨
    (∃ p q : Fin d, p < q ∧
      (∀ i : Fin d, G.Adj y (contractLift x y x (w i)) ↔ p ≤ i ∧ i ≤ q) ∧
      (∀ i : Fin d, p < i → i < q → ¬ G.Adj x (contractLift x y x (w i)))) := by
  classical
  let z := contractProj s(x, y) x
  let liftX := contractLift x y x
  let L : List V := cycle.map liftX
  have hL_cyc : G.IsCycleList L := liftFace_notMem_isCycleList hcycle hz_not
  have hxL : x ∉ L := by
    intro hx; rcases List.mem_map.mp hx with ⟨q, hq, hqx⟩
    exact (contractLift_ne_xy_of_ne_z (fun h ↦ hz_not (by rwa [← h]))).1 hqx
  have hyL : y ∉ L := by
    intro hy; rcases List.mem_map.mp hy with ⟨q, _, hqy⟩
    exact contractLift_x_ne_y hxy.ne q hqy
  let idx' : Fin d → Fin L.length := fun i ↦
    ⟨(idx i).val, by rw [List.length_map]; exact (idx i).isLt⟩
  have hidx'_mono : StrictMono idx' := fun i j hij ↦ hidx_mono hij
  have hL_get : ∀ i : Fin d, L[(idx' i).val] = liftX (w i) := fun i ↦ by
    dsimp only [L, idx']; rw [List.getElem_map, hidx_get i]
  have hw_ne_z : ∀ i : Fin d, w i ≠ z := fun i h ↦
    ((hadj_iff (w i)).mpr ⟨i, rfl⟩).ne h.symm
  have hcover : ∀ i : Fin d, G.Adj x L[(idx' i).val] ∨ G.Adj y L[(idx' i).val] := fun i ↦ by
    rw [hL_get i]
    exact (contractLift_adj_z_iff (hw_ne_z i)).mp ((hadj_iff (w i)).mpr ⟨i, rfl⟩)
  have hcard_nb : ∀ a b : V, (a = x ∧ b = y) ∨ (a = y ∧ b = x) →
      2 ≤ ({i : Fin d | G.Adj a L[(idx' i).val]} : Set (Fin d)).ncard := by
    intro a b hab
    have hdeg3 : 3 ≤ (G.neighborSet a).ncard := three_le_degree_of_isVertexConnected_three h3 a
    have hab_adj : G.Adj a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact hxy.symm
    have hsub : G.neighborSet a \ {b} ⊆ (fun i : Fin d ↦ liftX (w i)) ''
        {i : Fin d | G.Adj a L[(idx' i).val]} := by
      intro u hu
      have hau : G.Adj a u := hu.1
      have hub : u ≠ b := hu.2
      have hua : u ≠ a := hau.ne.symm
      have hux : u ≠ x := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have huy : u ≠ y := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hπu_ne : contractProj s(x, y) u ≠ z := fun h ↦
        (contractProj_eq_z_iff'.mp h).elim hux huy
      have hlift_u : contractLift x y x (contractProj s(x, y) u) = u :=
        contractLift_proj_of_ne hux huy
      have hadj_z : (G.contractEdge s(x, y)).Adj z (contractProj s(x, y) u) := by
        rw [contractLift_adj_z_iff hπu_ne, hlift_u]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hau
        · exact Or.inr hau
      obtain ⟨i, hi⟩ := (hadj_iff _).mp hadj_z
      refine ⟨i, ?_, by dsimp only [liftX]; rw [hi, hlift_u]⟩
      change G.Adj a L[(idx' i).val]
      rw [hL_get i]; dsimp only [liftX]; rw [hi, hlift_u]; exact hau
    have hdiff_ge : 2 ≤ (G.neighborSet a \ {b}).ncard := by
      have hb_in : b ∈ G.neighborSet a := hab_adj
      have h1 : (G.neighborSet a \ {b}).ncard + 1 = (G.neighborSet a).ncard := by
        rw [← Set.ncard_singleton b,
          ← Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite _) (Set.toFinite _),
          Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hb_in)]
      omega
    have hle1 : (G.neighborSet a \ {b}).ncard ≤
        ((fun i : Fin d ↦ liftX (w i)) '' {i : Fin d | G.Adj a L[(idx' i).val]}).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 : ((fun i : Fin d ↦ liftX (w i)) '' {i : Fin d | G.Adj a L[(idx' i).val]}).ncard ≤
        ({i : Fin d | G.Adj a L[(idx' i).val]} : Set (Fin d)).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    omega
  have hres := exists_contiguous_arc_partition_of_isKuratowskiPlanar hK hL_cyc hxy hxL hyL
    idx' hidx'_mono hcover (hcard_nb x y (Or.inl ⟨rfl, rfl⟩)) (hcard_nb y x (Or.inr ⟨rfl, rfl⟩))
  simpa only [hL_get] using hres

/-- Canonical graph isomorphism `G / s(x, y) ≃g G / s(y, x)` induced by `Sym2.eq_swap`. -/
def contractEdgeSwapIso {G : SimpleGraph V} (x y : V) :
    G.contractEdge s(x, y) ≃g G.contractEdge s(y, x) where
  toEquiv := Quotient.congr (Equiv.refl V) fun a b ↦ by
    change (a = b ∨ s(a, b) = s(x, y)) ↔ (a = b ∨ s(a, b) = s(y, x))
    rw [Sym2.eq_swap (a := x) (b := y)]
  map_rel_iff' := fun {a b} ↦ by
    induction a using Quotient.inductionOn with
    | h u =>
      induction b using Quotient.inductionOn with
      | h v =>
        change (G.contractEdge s(y, x)).Adj (contractProj s(y, x) u) (contractProj s(y, x) v) ↔
          (G.contractEdge s(x, y)).Adj (contractProj s(x, y) u) (contractProj s(x, y) v)
        simp only [contractEdge_adj_iff]
        have hswap : ∀ p q : V,
            (contractProj s(y, x) p = contractProj s(y, x) q) ↔
              (contractProj s(x, y) p = contractProj s(x, y) q) := fun p q ↦ by
          rw [contractProj_eq_iff, contractProj_eq_iff, Sym2.eq_swap (a := x) (b := y)]
        constructor
        · rintro ⟨hne, a', b', hab, ha, hb⟩
          exact ⟨fun h ↦ hne ((hswap u v).mpr h), a', b', hab,
            (hswap a' u).mp ha, (hswap b' v).mp hb⟩
        · rintro ⟨hne, a', b', hab, ha, hb⟩
          exact ⟨fun h ↦ hne ((hswap u v).mp h), a', b', hab,
            (hswap a' u).mpr ha, (hswap b' v).mpr hb⟩

lemma contractEdgeSwapIso_proj {G : SimpleGraph V} (x y v : V) :
    contractEdgeSwapIso (G := G) x y (contractProj s(x, y) v) = contractProj s(y, x) v := rfl

lemma contractEdgeSwapIso_z {G : SimpleGraph V} (x y : V) :
    contractEdgeSwapIso (G := G) x y (contractProj s(x, y) x) = contractProj s(y, x) y := by
  rw [contractEdgeSwapIso_proj]
  exact contractProj_eq_z_iff'.mpr (Or.inr rfl)

lemma contractLift_swap_of_ne_z [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {q : Quotient (edgeSetoid s(x, y))} (hq : q ≠ contractProj s(x, y) x) :
    contractLift y x y (contractEdgeSwapIso (G := G) x y q) = contractLift x y x q := by
  induction q using Quotient.inductionOn with
  | h v =>
    have hv : v ≠ x ∧ v ≠ y := by
      have := mt contractProj_eq_z_iff'.mpr hq; push Not at this; exact this
    change contractLift y x y (contractEdgeSwapIso (G := G) x y (contractProj s(x, y) v)) =
      contractLift x y x (contractProj s(x, y) v)
    rw [contractEdgeSwapIso_proj, contractLift_proj_of_ne hv.2 hv.1,
      contractLift_proj_of_ne hv.1 hv.2]

end NeighborArc

end SimpleGraph
