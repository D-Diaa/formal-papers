module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.Duality

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision

/-!
# Degree Sequences, Euler Degree Formulas, Colorability, and Toroidal Map Witnesses

This module develops vertex and face degree sequences, Euler's degree-sequence formulas, standard
regular-face and toroidal map classes, bipartiteness and alternating edge-bicolorability predicates,
and explicit finite toroidal ribbon-graph witnesses on `PaperLib.RibbonGraph`:

1. **Vertex and face degrees on `PaperLib.RibbonGraph`**: `vertexDegree`, `faceDegree`, positivity,
   handshake degree sums (`∑ v, vertexDegree v = card D = 2 * edgeCount` and
   `∑ f, faceDegree f = card D = 2 * edgeCount`), minimal-period characterizations, Poincaré duality
   exchange (`dualVertexEquivFace`, `dual_vertexDegree`, `dual_faceDegree`), isomorphism invariance
   (`Iso.vertexDegree_eq`, `Iso.faceDegree_eq`), and degree-count distributions
   (`vertexCountOfDeg`, `faceCountOfDeg`).
2. **Euler degree-sequence formulas**: for arbitrary Euler characteristic `χ = M.eulerChar`, the
   symmetric vertex-face formula
   `∑ v, (4 - deg v) + ∑ f, (4 - deg f) = 4χ`, its degree-count form
   `∑ k, (4 - k) * (v_k + f_k) = 4χ`, the `k`-angulation formula
   `∑ v, (2k - (k - 2) * deg v) = 2kχ` with specializations for triangulations (`k = 3`),
   quadrangulations (`k = 4`), and hexangulations (`k = 6`), and the degree-sum parity conditions
   (including the odd-degree and `k ≠ 4` parity laws).
3. **Map classes and colorability**: `IsRegularFaceMap`, `IsTriangulation`, `IsQuadrangulation`,
   `IsHexangulation`, `IsToroidal` (with `isToroidal_iff_genus_eq_one`), `IsVertexBipartite`
   (forcing even face degrees), `IsFaceBipartite` (dual to `IsVertexBipartite`, forcing even vertex
   degrees), and `IsAlternatingEdgeBicolorable` (alternating edge `2`-coloring around vertices and
   faces, equivalence of vertex-alternation and face-alternation, and even vertex/face degrees).
4. **Explicit toroidal witnesses**: `torusTriangulation1` (`6`), `torusQuadrangulation1` (`4`),
   `torusHexangulation2` (`3, 3`), `torusTriangulation48` (`4, 8`, non-face-bipartite),
   `torusTriangulation39` (`3, 9`), `torusQuadrangulation26` (`2, 6`, not
   alternating-edge-bicolorable), and `torusHexangulation24` (`2, 4`, non-vertex-bipartite),
   establishing non-vacuity and sharpness separation of all predicates on `[Nontrivial M.D]`.

## Main declarations

* `PaperLib.RibbonGraph.vertexDegree`, `PaperLib.RibbonGraph.faceDegree`,
  `PaperLib.RibbonGraph.sum_vertexDegree_eq_two_mul_edgeCount`,
  `PaperLib.RibbonGraph.sum_faceDegree_eq_two_mul_edgeCount`,
  `PaperLib.RibbonGraph.dualVertexEquivFace`, `PaperLib.RibbonGraph.dual_vertexDegree`,
  `PaperLib.RibbonGraph.dual_faceDegree`: vertex and face degrees, handshakes, and duality exchange.
* `PaperLib.RibbonGraph.vertexCountOfDeg`, `PaperLib.RibbonGraph.faceCountOfDeg`: degree-sequence
  multiplicity counts.
* `PaperLib.RibbonGraph.euler_degree_sum_general`,
  `PaperLib.RibbonGraph.euler_degree_count_general`,
  `PaperLib.RibbonGraph.euler_degree_sum_of_isRegularFaceMap`,
  `PaperLib.RibbonGraph.euler_degree_sum_of_isTriangulation`,
  `PaperLib.RibbonGraph.euler_degree_sum_of_isQuadrangulation`,
  `PaperLib.RibbonGraph.euler_degree_sum_of_isHexangulation`,
  `PaperLib.RibbonGraph.even_sum_vertexDegree`,
    `PaperLib.RibbonGraph.even_sum_mul_vertexCountOfDeg`,
  `PaperLib.RibbonGraph.even_sum_mul_vertexCountOfDeg_ne_four`: Euler degree formulas and parity.
* `PaperLib.RibbonGraph.IsRegularFaceMap`, `PaperLib.RibbonGraph.IsTriangulation`,
  `PaperLib.RibbonGraph.IsQuadrangulation`, `PaperLib.RibbonGraph.IsHexangulation`,
  `PaperLib.RibbonGraph.IsToroidal`, `PaperLib.RibbonGraph.isToroidal_iff_genus_eq_one`: standard
  map classes and toroidal maps.
* `PaperLib.RibbonGraph.IsVertexBipartite`, `PaperLib.RibbonGraph.IsFaceBipartite`,
  `PaperLib.RibbonGraph.IsAlternatingEdgeBicolorable`: map colorability predicates and parity
  consequences.
* `PaperLib.RibbonGraph.torusTriangulation1`, `PaperLib.RibbonGraph.torusQuadrangulation1`,
  `PaperLib.RibbonGraph.torusHexangulation2`, `PaperLib.RibbonGraph.torusTriangulation48`,
  `PaperLib.RibbonGraph.torusTriangulation39`, `PaperLib.RibbonGraph.torusQuadrangulation26`,
  `PaperLib.RibbonGraph.torusHexangulation24`: concrete toroidal map witnesses.
-/

public section

universe u

namespace PaperLib.RibbonGraph
open TauCeti

/-! ### Vertex and face degrees, handshakes, duality, and degree counts -/

section Degrees

variable (M : RibbonGraph.{u})

private theorem sum_filter_eq_card {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → ι) :
    ∑ i : ι, (Finset.univ.filter fun a : α ↦ p a = i).card = Fintype.card α := by
  classical
  rw [← Finset.card_biUnion]
  · convert Finset.card_univ
    ext a
    simp
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hi hj ↦
      hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

private theorem card_filter_eq_minimalPeriod {α ι : Type*} [Fintype α] [DecidableEq ι]
    (p : α → ι) (σ : Equiv.Perm α) (x : α) (hp : ∀ y, p y = p x ↔ σ.SameCycle y x) :
    (Finset.univ.filter fun y : α ↦ p y = p x).card = Function.minimalPeriod σ x := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (hp y).trans Equiv.Perm.sameCycle_comm),
    ← Set.ncard_ofPred, σ.ncard_setOf_sameCycle x]

private theorem card_filter_equiv {α β ι κ : Type*} [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq κ] (e : α ≃ β) (q : ι ≃ κ)
    (p : α → ι) (p' : β → κ) (hcomm : ∀ a, p' (e a) = q (p a)) (i : ι) :
    (Finset.univ.filter fun a : α ↦ p a = i).card =
      (Finset.univ.filter fun b : β ↦ p' b = q i).card := by
  refine Finset.card_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, by rw [hcomm, ha.2]⟩
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply b⟩
    apply q.injective
    rw [← hcomm, e.apply_symm_apply, hb.2]

private theorem sum_fiber_weight {α : Type*} [Fintype α] {β : Type*}
    [AddCommMonoid β] (deg : α → ℕ) (w : ℕ → β) (s : Finset ℕ) (hs : ∀ a : α, deg a ∈ s) :
    ∑ k ∈ s, (Finset.univ.filter fun a : α ↦ deg a = k).card • w k = ∑ a : α, w (deg a) := by
  classical
  calc
    ∑ k ∈ s, (Finset.univ.filter fun a : α ↦ deg a = k).card • w k
      = ∑ k ∈ s, ∑ a ∈ Finset.univ.filter (fun a : α ↦ deg a = k), w (deg a) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_const]
          exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    _ = ∑ a : α, w (deg a) := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext a; simp [hs a]
        · intro k₁ _ k₂ _ hk
          exact Finset.disjoint_left.mpr fun a h₁ h₂ ↦
            hk ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- The degree (valency) of a vertex `v` in a ribbon graph, counted as the number of darts
incident to `v`. -/
@[expose] def vertexDegree (v : M.Vertex) : ℕ :=
  (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v).card

/-- Definitional characterization of `RibbonGraph.vertexDegree`. -/
theorem vertexDegree_def (v : M.Vertex) :
    M.vertexDegree v = (Finset.univ.filter fun d : M.D ↦ M.vertexOf d = v).card := (rfl)

/-- Every vertex of a ribbon graph has positive degree. -/
theorem vertexDegree_pos (v : M.Vertex) : 0 < M.vertexDegree v := by
  obtain ⟨d, hd⟩ := M.vertexOf_surjective v
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

/-- Every vertex of a ribbon graph has degree at most the number of darts. -/
theorem vertexDegree_le_card_D (v : M.Vertex) : M.vertexDegree v ≤ Fintype.card M.D :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- The sum of all vertex degrees equals the number of darts. -/
theorem sum_vertexDegree : ∑ v : M.Vertex, M.vertexDegree v = Fintype.card M.D :=
  sum_filter_eq_card M.vertexOf

/-- **Vertex handshake lemma.** The sum of all vertex degrees equals twice the number of edges. -/
theorem sum_vertexDegree_eq_two_mul_edgeCount :
    ∑ v : M.Vertex, M.vertexDegree v = 2 * M.edgeCount := by
  rw [M.sum_vertexDegree, M.two_mul_edgeCount]

/-- The degree (number of sides) of a face `f` in a ribbon graph, counted as the number of darts
in its `facePerm`-cycle. -/
@[expose] def faceDegree (f : M.Face) : ℕ :=
  (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f).card

/-- Definitional characterization of `RibbonGraph.faceDegree`. -/
theorem faceDegree_def (f : M.Face) :
    M.faceDegree f = (Finset.univ.filter fun d : M.D ↦ M.faceOf d = f).card := (rfl)

/-- Every face of a ribbon graph has positive degree. -/
theorem faceDegree_pos (f : M.Face) : 0 < M.faceDegree f := by
  obtain ⟨d, hd⟩ := M.faceOf_surjective f
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

/-- Every face of a ribbon graph has degree at most the number of darts. -/
theorem faceDegree_le_card_D (f : M.Face) : M.faceDegree f ≤ Fintype.card M.D :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- The sum of all face degrees equals the number of darts. -/
theorem sum_faceDegree : ∑ f : M.Face, M.faceDegree f = Fintype.card M.D :=
  sum_filter_eq_card M.faceOf

/-- **Face handshake lemma.** The sum of all face degrees equals twice the number of edges. -/
theorem sum_faceDegree_eq_two_mul_edgeCount :
    ∑ f : M.Face, M.faceDegree f = 2 * M.edgeCount := by
  rw [M.sum_faceDegree, M.two_mul_edgeCount]

/-- The degree of `M.vertexOf d` equals the minimal positive period of `d` under `M.rot`. -/
theorem vertexDegree_vertexOf_eq_minimalPeriod (d : M.D) :
    M.vertexDegree (M.vertexOf d) = Function.minimalPeriod M.rot d :=
  card_filter_eq_minimalPeriod M.vertexOf M.rot d fun _ ↦ M.vertexOf_eq_vertexOf_iff

/-- The degree of `M.faceOf d` equals the minimal positive period of `d` under `M.facePerm`. -/
theorem faceDegree_faceOf_eq_minimalPeriod (d : M.D) :
    M.faceDegree (M.faceOf d) = Function.minimalPeriod M.facePerm d :=
  card_filter_eq_minimalPeriod M.faceOf M.facePerm d fun _ ↦ M.faceOf_eq_faceOf_iff

/-- Canonical equivalence between the vertices of `M.dual` and the faces of `M`. -/
def dualVertexEquivFace : M.dual.Vertex ≃ M.Face :=
  Equiv.refl _

/-- `dualVertexEquivFace` sends `M.dual.vertexOf d` to `M.faceOf d`. -/
@[simp, grind =]
theorem dualVertexEquivFace_vertexOf (d : M.D) :
    M.dualVertexEquivFace (M.dual.vertexOf d) = M.faceOf d := (rfl)

/-- `dualVertexEquivFace.symm` sends `M.faceOf d` to `M.dual.vertexOf d`. -/
@[simp, grind =]
theorem dualVertexEquivFace_symm_faceOf (d : M.D) :
    M.dualVertexEquivFace.symm (M.faceOf d) = M.dual.vertexOf d := (rfl)

/-- Vertex degrees in the Poincaré dual `M.dual` equal face degrees in `M`. -/
@[simp, grind =]
theorem dual_vertexDegree (v : M.dual.Vertex) :
    M.dual.vertexDegree v = M.faceDegree (M.dualVertexEquivFace v) := (rfl)

/-- Face degrees in the Poincaré dual `M.dual` equal vertex degrees in `M` along
`dualFaceEquivVertex`. -/
@[simp, grind =]
theorem dual_faceDegree (f : M.dual.Face) :
    M.dual.faceDegree f = M.vertexDegree (M.dualFaceEquivVertex f) :=
  card_filter_equiv (M.edgeRev : M.dual.D ≃ M.D) M.dualFaceEquivVertex
    M.dual.faceOf M.vertexOf (fun d ↦ (M.dualFaceEquivVertex_faceOf d).symm) f

/-- The number of vertices of degree `k` in a ribbon graph. -/
@[expose] def vertexCountOfDeg (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : M.Vertex ↦ M.vertexDegree v = k).card

/-- Definitional characterization of `RibbonGraph.vertexCountOfDeg`. -/
theorem vertexCountOfDeg_def (k : ℕ) :
    M.vertexCountOfDeg k = (Finset.univ.filter fun v : M.Vertex ↦ M.vertexDegree v = k).card :=
  (rfl)

/-- The number of faces of degree `k` in a ribbon graph. -/
@[expose] def faceCountOfDeg (k : ℕ) : ℕ :=
  (Finset.univ.filter fun f : M.Face ↦ M.faceDegree f = k).card

/-- Definitional characterization of `RibbonGraph.faceCountOfDeg`. -/
theorem faceCountOfDeg_def (k : ℕ) :
    M.faceCountOfDeg k = (Finset.univ.filter fun f : M.Face ↦ M.faceDegree f = k).card :=
  (rfl)

/-- No vertex has degree `0`. -/
@[simp]
theorem vertexCountOfDeg_zero : M.vertexCountOfDeg 0 = 0 := by
  rw [M.vertexCountOfDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ ↦ (M.vertexDegree_pos v).ne'

/-- No face has degree `0`. -/
@[simp]
theorem faceCountOfDeg_zero : M.faceCountOfDeg 0 = 0 := by
  rw [M.faceCountOfDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun f _ ↦ (M.faceDegree_pos f).ne'

/-- No vertex has degree strictly exceeding the number of darts. -/
theorem vertexCountOfDeg_eq_zero_of_gt {k : ℕ} (hk : Fintype.card M.D < k) :
    M.vertexCountOfDeg k = 0 := by
  rw [M.vertexCountOfDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun v _ ↦ (lt_of_le_of_lt (M.vertexDegree_le_card_D v) hk).ne

/-- No face has degree strictly exceeding the number of darts. -/
theorem faceCountOfDeg_eq_zero_of_gt {k : ℕ} (hk : Fintype.card M.D < k) :
    M.faceCountOfDeg k = 0 := by
  rw [M.faceCountOfDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun f _ ↦ (lt_of_le_of_lt (M.faceDegree_le_card_D f) hk).ne

/-- Grouping any vertex-degree weight over `Finset.range (card D + 1)` recovers the sum over
vertices. -/
theorem sum_vertexCountOfDeg_smul {β : Type*} [AddCommMonoid β] (w : ℕ → β) :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), M.vertexCountOfDeg k • w k =
      ∑ v : M.Vertex, w (M.vertexDegree v) :=
  sum_fiber_weight M.vertexDegree w _ fun v ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (M.vertexDegree_le_card_D v))

/-- Grouping any face-degree weight over `Finset.range (card D + 1)` recovers the sum over faces. -/
theorem sum_faceCountOfDeg_smul {β : Type*} [AddCommMonoid β] (w : ℕ → β) :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), M.faceCountOfDeg k • w k =
      ∑ f : M.Face, w (M.faceDegree f) :=
  sum_fiber_weight M.faceDegree w _ fun f ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (M.faceDegree_le_card_D f))

/-- Summing `vertexCountOfDeg k` over `k ≤ card D` recovers `M.vertexCount`. -/
theorem sum_vertexCountOfDeg :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), M.vertexCountOfDeg k = M.vertexCount := by
  simpa [M.vertexCount_def] using M.sum_vertexCountOfDeg_smul (fun _ ↦ (1 : ℕ))

/-- Summing `k * vertexCountOfDeg k` over `k ≤ card D` recovers `2 * M.edgeCount`. -/
theorem sum_mul_vertexCountOfDeg :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), k * M.vertexCountOfDeg k = 2 * M.edgeCount := by
  have h := M.sum_vertexCountOfDeg_smul (fun k ↦ k)
  rw [M.sum_vertexDegree_eq_two_mul_edgeCount] at h
  simpa [smul_eq_mul, mul_comm] using h

/-- Summing `faceCountOfDeg k` over `k ≤ card D` recovers `M.faceCount`. -/
theorem sum_faceCountOfDeg :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), M.faceCountOfDeg k = M.faceCount := by
  simpa [M.faceCount_def] using M.sum_faceCountOfDeg_smul (fun _ ↦ (1 : ℕ))

/-- Summing `k * faceCountOfDeg k` over `k ≤ card D` recovers `2 * M.edgeCount`. -/
theorem sum_mul_faceCountOfDeg :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1), k * M.faceCountOfDeg k = 2 * M.edgeCount := by
  have h := M.sum_faceCountOfDeg_smul (fun k ↦ k)
  rw [M.sum_faceDegree_eq_two_mul_edgeCount] at h
  simpa [smul_eq_mul, mul_comm] using h

/-- Poincaré duality turns face degree counts into dual vertex degree counts. -/
@[simp]
theorem dual_vertexCountOfDeg (k : ℕ) : M.dual.vertexCountOfDeg k = M.faceCountOfDeg k :=
  card_filter_equiv M.dualVertexEquivFace (Equiv.refl ℕ)
    M.dual.vertexDegree M.faceDegree (fun v ↦ (M.dual_vertexDegree v).symm) k

/-- Poincaré duality turns vertex degree counts into dual face degree counts. -/
@[simp]
theorem dual_faceCountOfDeg (k : ℕ) : M.dual.faceCountOfDeg k = M.vertexCountOfDeg k :=
  card_filter_equiv M.dualFaceEquivVertex (Equiv.refl ℕ)
    M.dual.faceDegree M.vertexDegree (fun f ↦ (M.dual_faceDegree f).symm) k

end Degrees

namespace Iso

variable {M N : RibbonGraph.{u}}

/-- A ribbon-graph isomorphism preserves every vertex degree. -/
@[simp]
theorem vertexDegree_eq (f : M.Iso N) (v : M.Vertex) :
    N.vertexDegree (f.vertexEquiv v) = M.vertexDegree v :=
  (card_filter_equiv f.dart f.vertexEquiv M.vertexOf N.vertexOf
    (fun d ↦ (f.vertexEquiv_vertexOf d).symm) v).symm

/-- A ribbon-graph isomorphism preserves every face degree. -/
@[simp]
theorem faceDegree_eq (f : M.Iso N) (q : M.Face) :
    N.faceDegree (f.faceEquiv q) = M.faceDegree q :=
  (card_filter_equiv f.dart f.faceEquiv M.faceOf N.faceOf
    (fun d ↦ (f.faceEquiv_faceOf d).symm) q).symm

/-- Isomorphic ribbon graphs have the same number of vertices of every degree `k`. -/
theorem vertexCountOfDeg_eq (f : M.Iso N) (k : ℕ) :
    M.vertexCountOfDeg k = N.vertexCountOfDeg k :=
  card_filter_equiv f.vertexEquiv (Equiv.refl ℕ) M.vertexDegree N.vertexDegree
    (fun v ↦ f.vertexDegree_eq v) k

/-- Isomorphic ribbon graphs have the same number of faces of every degree `k`. -/
theorem faceCountOfDeg_eq (f : M.Iso N) (k : ℕ) :
    M.faceCountOfDeg k = N.faceCountOfDeg k :=
  card_filter_equiv f.faceEquiv (Equiv.refl ℕ) M.faceDegree N.faceDegree
    (fun q ↦ f.faceDegree_eq q) k

end Iso

/-! ### Standard map classes, toroidal maps, and Euler degree-sequence formulas -/

section MapClassesAndEuler

variable (M : RibbonGraph.{u})

/-- A ribbon graph is a `k`-angulation (`IsRegularFaceMap k`) when every face has degree `k`. -/
def IsRegularFaceMap (k : ℕ) : Prop :=
  ∀ f : M.Face, M.faceDegree f = k

/-- Defining equivalence for `RibbonGraph.IsRegularFaceMap`. -/
@[grind =]
theorem isRegularFaceMap_iff (k : ℕ) : M.IsRegularFaceMap k ↔ ∀ f : M.Face, M.faceDegree f = k :=
  Iff.rfl

/-- A ribbon graph is a triangulation when every face has degree `3`. -/
def IsTriangulation : Prop :=
  M.IsRegularFaceMap 3

/-- Defining equivalence for `RibbonGraph.IsTriangulation`. -/
@[grind =]
theorem isTriangulation_iff : M.IsTriangulation ↔ ∀ f : M.Face, M.faceDegree f = 3 :=
  Iff.rfl

/-- A ribbon graph is a quadrangulation when every face has degree `4`. -/
def IsQuadrangulation : Prop :=
  M.IsRegularFaceMap 4

/-- Defining equivalence for `RibbonGraph.IsQuadrangulation`. -/
@[grind =]
theorem isQuadrangulation_iff : M.IsQuadrangulation ↔ ∀ f : M.Face, M.faceDegree f = 4 :=
  Iff.rfl

/-- A ribbon graph is a hexangulation when every face has degree `6`. -/
def IsHexangulation : Prop :=
  M.IsRegularFaceMap 6

/-- Defining equivalence for `RibbonGraph.IsHexangulation`. -/
@[grind =]
theorem isHexangulation_iff : M.IsHexangulation ↔ ∀ f : M.Face, M.faceDegree f = 6 :=
  Iff.rfl

/-- A ribbon graph is toroidal when it is connected and has Euler characteristic `0`. -/
def IsToroidal : Prop :=
  M.IsConnected ∧ M.eulerChar = 0

/-- Defining equivalence for `RibbonGraph.IsToroidal`. -/
@[grind =]
theorem isToroidal_iff : M.IsToroidal ↔ M.IsConnected ∧ M.eulerChar = 0 :=
  Iff.rfl

/-- A ribbon graph is toroidal if and only if it is connected and has combinatorial genus `1`. -/
theorem isToroidal_iff_genus_eq_one : M.IsToroidal ↔ M.IsConnected ∧ M.genus = 1 := by
  rw [M.isToroidal_iff]
  refine and_congr_right fun hconn ↦ ?_
  have hχ := hconn.two_sub_two_mul_genus
  omega

/-- Poincaré duality preserves toroidality. -/
@[simp]
theorem isToroidal_dual_iff : M.dual.IsToroidal ↔ M.IsToroidal := by
  rw [M.dual.isToroidal_iff, M.isToroidal_iff, M.isConnected_dual_iff, M.eulerChar_dual]

/-- Isomorphisms preserve `IsRegularFaceMap k`. -/
theorem Iso.isRegularFaceMap_iff {M N : RibbonGraph.{u}} (f : M.Iso N) (k : ℕ) :
    M.IsRegularFaceMap k ↔ N.IsRegularFaceMap k := by
  rw [M.isRegularFaceMap_iff, N.isRegularFaceMap_iff]
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · rw [← f.faceEquiv.apply_symm_apply q, f.faceDegree_eq]
    exact h (f.faceEquiv.symm q)
  · rw [← f.faceDegree_eq]
    exact h (f.faceEquiv q)

/-- Isomorphisms preserve toroidality. -/
theorem Iso.isToroidal_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.IsToroidal ↔ N.IsToroidal := by
  rw [M.isToroidal_iff, N.isToroidal_iff, f.isConnected_iff, f.eulerChar_eq]

/-- In any `k`-angulation, `k` times the number of faces equals twice the number of edges. -/
theorem IsRegularFaceMap.mul_faceCount_eq_two_mul_edgeCount {M : RibbonGraph.{u}} {k : ℕ}
    (hM : M.IsRegularFaceMap k) :
    k * M.faceCount = 2 * M.edgeCount := by
  have hsum := M.sum_faceDegree_eq_two_mul_edgeCount
  rw [Finset.sum_congr rfl fun f _ ↦ hM f, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← M.faceCount_def, mul_comm] at hsum
  exact hsum

/-- **Symmetric Euler degree-sum formula.** For any finite ribbon graph `M` of arbitrary Euler
characteristic `χ`, `∑ v, (4 - deg v) + ∑ f, (4 - deg f) = 4χ`. -/
theorem euler_degree_sum_general :
    (∑ v : M.Vertex, (4 - (M.vertexDegree v : ℤ))) +
      (∑ f : M.Face, (4 - (M.faceDegree f : ℤ))) = 4 * M.eulerChar := by
  have hv : ∑ v : M.Vertex, (M.vertexDegree v : ℤ) = 2 * (M.edgeCount : ℤ) := by
    exact_mod_cast M.sum_vertexDegree_eq_two_mul_edgeCount
  have hf : ∑ f : M.Face, (M.faceDegree f : ℤ) = 2 * (M.edgeCount : ℤ) := by
    exact_mod_cast M.sum_faceDegree_eq_two_mul_edgeCount
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, ← M.vertexCount_def, ← M.faceCount_def,
    nsmul_eq_mul, nsmul_eq_mul, hv, hf, M.eulerChar_def]
  ring

/-- **Symmetric Euler degree-count formula.** Grouping vertices and faces by degree `k ≤ card D`,
`∑ k, (4 - k) * (v_k + f_k) = 4χ`. -/
theorem euler_degree_count_general :
    ∑ k ∈ Finset.range (Fintype.card M.D + 1),
      (4 - (k : ℤ)) * ((M.vertexCountOfDeg k : ℤ) + (M.faceCountOfDeg k : ℤ)) =
      4 * M.eulerChar := by
  have hv := M.sum_vertexCountOfDeg_smul (fun k ↦ (4 - (k : ℤ)))
  have hf := M.sum_faceCountOfDeg_smul (fun k ↦ (4 - (k : ℤ)))
  have hsum := M.euler_degree_sum_general
  rw [← hv, ← hf, ← Finset.sum_add_distrib] at hsum
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum
  simp only [nsmul_eq_mul]
  ring

/-- **Euler degree-sum formula for `k`-angulations.** If every face of `M` has degree `k`, then
`∑ v, (2k - (k - 2) * deg v) = 2kχ`. -/
theorem euler_degree_sum_of_isRegularFaceMap {M : RibbonGraph.{u}} {k : ℕ}
    (hM : M.IsRegularFaceMap k) :
    ∑ v : M.Vertex, (2 * (k : ℤ) - ((k : ℤ) - 2) * (M.vertexDegree v : ℤ)) =
      2 * (k : ℤ) * M.eulerChar := by
  have hv : ∑ v : M.Vertex, (M.vertexDegree v : ℤ) = 2 * (M.edgeCount : ℤ) := by
    exact_mod_cast M.sum_vertexDegree_eq_two_mul_edgeCount
  have hf : (k : ℤ) * (M.faceCount : ℤ) = 2 * (M.edgeCount : ℤ) := by
    exact_mod_cast hM.mul_faceCount_eq_two_mul_edgeCount
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← M.vertexCount_def,
    nsmul_eq_mul, ← Finset.mul_sum, hv, M.eulerChar_def]
  calc
    (M.vertexCount : ℤ) * (2 * (k : ℤ)) - ((k : ℤ) - 2) * (2 * (M.edgeCount : ℤ))
      = 2 * (k : ℤ) * (M.vertexCount : ℤ) - 2 * (k : ℤ) * (M.edgeCount : ℤ) +
          2 * (2 * (M.edgeCount : ℤ)) := by ring
    _ = 2 * (k : ℤ) * (M.vertexCount : ℤ) - 2 * (k : ℤ) * (M.edgeCount : ℤ) +
          2 * ((k : ℤ) * (M.faceCount : ℤ)) := by rw [← hf]
    _ = 2 * (k : ℤ) * ((M.vertexCount : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ)) := by ring

/-- **Euler degree-count formula for `k`-angulations.** Grouping vertices by degree `d ≤ card D`,
`∑ d, (2k - (k - 2) * d) * v_d = 2kχ`. -/
theorem euler_degree_count_of_isRegularFaceMap {M : RibbonGraph.{u}} {k : ℕ}
    (hM : M.IsRegularFaceMap k) :
    ∑ d ∈ Finset.range (Fintype.card M.D + 1),
      (2 * (k : ℤ) - ((k : ℤ) - 2) * (d : ℤ)) * (M.vertexCountOfDeg d : ℤ) =
      2 * (k : ℤ) * M.eulerChar := by
  have h := M.sum_vertexCountOfDeg_smul (fun d ↦ 2 * (k : ℤ) - ((k : ℤ) - 2) * (d : ℤ))
  rw [euler_degree_sum_of_isRegularFaceMap hM] at h
  refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans h
  simp only [nsmul_eq_mul]
  ring

/-- **Euler degree formula for triangulations (`k = 3`).**
`∑ v, (6 - deg v) = 6χ`. -/
theorem euler_degree_sum_of_isTriangulation {M : RibbonGraph.{u}} (hM : M.IsTriangulation) :
    ∑ v : M.Vertex, (6 - (M.vertexDegree v : ℤ)) = 6 * M.eulerChar := by
  simpa using euler_degree_sum_of_isRegularFaceMap hM

/-- **Euler degree formula for quadrangulations (`k = 4`).**
`∑ v, (4 - deg v) = 4χ`. -/
theorem euler_degree_sum_of_isQuadrangulation {M : RibbonGraph.{u}} (hM : M.IsQuadrangulation) :
    ∑ v : M.Vertex, (4 - (M.vertexDegree v : ℤ)) = 4 * M.eulerChar := by
  have h := euler_degree_sum_of_isRegularFaceMap hM
  have h2 : 2 * (∑ v : M.Vertex, (4 - (M.vertexDegree v : ℤ))) = 2 * (4 * M.eulerChar) := by
    rw [Finset.mul_sum]
    convert h using 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  omega

/-- **Euler degree formula for hexangulations (`k = 6`).**
`∑ v, (3 - deg v) = 3χ`. -/
theorem euler_degree_sum_of_isHexangulation {M : RibbonGraph.{u}} (hM : M.IsHexangulation) :
    ∑ v : M.Vertex, (3 - (M.vertexDegree v : ℤ)) = 3 * M.eulerChar := by
  have h := euler_degree_sum_of_isRegularFaceMap hM
  have h4 : 4 * (∑ v : M.Vertex, (3 - (M.vertexDegree v : ℤ))) = 4 * (3 * M.eulerChar) := by
    rw [Finset.mul_sum]
    convert h using 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  omega

/-- The sum of vertex degrees of any finite ribbon graph is even. -/
theorem even_sum_vertexDegree : Even (∑ v : M.Vertex, M.vertexDegree v) := by
  rw [M.sum_vertexDegree_eq_two_mul_edgeCount]
  exact even_two_mul M.edgeCount

/-- The sum of face degrees of any finite ribbon graph is even. -/
theorem even_sum_faceDegree : Even (∑ f : M.Face, M.faceDegree f) := by
  rw [M.sum_faceDegree_eq_two_mul_edgeCount]
  exact even_two_mul M.edgeCount

/-- The degree-weighted vertex count sum `∑ k, k * v_k` is even. -/
theorem even_sum_mul_vertexCountOfDeg :
    Even (∑ k ∈ Finset.range (Fintype.card M.D + 1), k * M.vertexCountOfDeg k) := by
  rw [M.sum_mul_vertexCountOfDeg]
  exact even_two_mul M.edgeCount

/-- The degree-weighted face count sum `∑ k, k * f_k` is even. -/
theorem even_sum_mul_faceCountOfDeg :
    Even (∑ k ∈ Finset.range (Fintype.card M.D + 1), k * M.faceCountOfDeg k) := by
  rw [M.sum_mul_faceCountOfDeg]
  exact even_two_mul M.edgeCount

/-- The number of odd-degree vertices `∑ k, (k % 2) * v_k` is even. -/
theorem even_sum_mod_two_mul_vertexCountOfDeg :
    Even (∑ k ∈ Finset.range (Fintype.card M.D + 1), (k % 2) * M.vertexCountOfDeg k) := by
  have h :
      (∑ k ∈ Finset.range (Fintype.card M.D + 1), (k % 2) * M.vertexCountOfDeg k) +
        2 * (∑ k ∈ Finset.range (Fintype.card M.D + 1), (k / 2) * M.vertexCountOfDeg k) =
        ∑ k ∈ Finset.range (Fintype.card M.D + 1), k * M.vertexCountOfDeg k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiv := Nat.mod_add_div k 2
    calc
      (k % 2) * M.vertexCountOfDeg k + 2 * ((k / 2) * M.vertexCountOfDeg k)
        = (k % 2 + 2 * (k / 2)) * M.vertexCountOfDeg k := by ring
      _ = k * M.vertexCountOfDeg k := by rw [hdiv]
  obtain ⟨m, hm⟩ := M.even_sum_mul_vertexCountOfDeg
  rw [Nat.even_iff]
  omega

/-- The number of odd-degree faces `∑ k, (k % 2) * f_k` is even. -/
theorem even_sum_mod_two_mul_faceCountOfDeg :
    Even (∑ k ∈ Finset.range (Fintype.card M.D + 1), (k % 2) * M.faceCountOfDeg k) := by
  have h := M.dual.even_sum_mod_two_mul_vertexCountOfDeg
  change Even (∑ k ∈ Finset.range (Fintype.card M.D + 1), (k % 2) * M.dual.vertexCountOfDeg k) at h
  simpa only [M.dual_vertexCountOfDeg] using h

/-- **Evenness condition for non-4-valent vertices.** Removing degree-4 vertices preserves parity:
`∑_{k ≠ 4} k * v_k` is even. -/
theorem even_sum_mul_vertexCountOfDeg_ne_four :
    Even (∑ k ∈ (Finset.range (Fintype.card M.D + 1)).filter (· ≠ 4),
      k * M.vertexCountOfDeg k) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (Fintype.card M.D + 1))
    (fun k ↦ k ≠ 4) (fun k ↦ k * M.vertexCountOfDeg k)
  have heven_all := M.even_sum_mul_vertexCountOfDeg
  have heven_four :
      Even (∑ k ∈ (Finset.range (Fintype.card M.D + 1)).filter (fun k ↦ ¬ k ≠ 4),
        k * M.vertexCountOfDeg k) := by
    refine Finset.even_sum _ fun k hk ↦ ?_
    have hk4 : k = 4 := of_not_not (Finset.mem_filter.mp hk).2
    rw [hk4]
    exact ⟨2 * M.vertexCountOfDeg 4, by ring⟩
  rw [Nat.even_iff] at heven_all heven_four ⊢
  omega

/-- **Evenness condition for non-quadrilateral faces.** Removing degree-4 faces preserves parity:
`∑_{k ≠ 4} k * f_k` is even. -/
theorem even_sum_mul_faceCountOfDeg_ne_four :
    Even (∑ k ∈ (Finset.range (Fintype.card M.D + 1)).filter (· ≠ 4),
      k * M.faceCountOfDeg k) := by
  have h := M.dual.even_sum_mul_vertexCountOfDeg_ne_four
  change Even (∑ k ∈ (Finset.range (Fintype.card M.D + 1)).filter (· ≠ 4),
    k * M.dual.vertexCountOfDeg k) at h
  simpa only [M.dual_vertexCountOfDeg] using h

end MapClassesAndEuler

/-! ### Bipartiteness and alternating edge-bicolorability -/

section Colorability

variable (M : RibbonGraph.{u})

private theorem even_minimalPeriod_of_alternating {α : Type*} (σ : Equiv.Perm α)
    (c : α → Bool) (hc : ∀ x : α, c (σ x) ≠ c x) (x : α) :
    Even (Function.minimalPeriod σ x) := by
  have hstep : ∀ y : α, c (σ y) = !c y := fun y ↦ by
    have h := hc y
    cases hc1 : c (σ y) <;> cases hc2 : c y <;> simp_all
  have hiter : ∀ n : ℕ, c (σ^[n] x) = xor (c x) (decide (Odd n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
      have hodd : decide (Odd (n + 1)) = !decide (Odd n) := by
        cases h : decide (Odd n) with
        | false =>
          exact decide_eq_true (Nat.not_odd_iff_even.mp (of_decide_eq_false h)).add_one
        | true =>
          exact decide_eq_false (Nat.not_odd_iff_even.mpr (of_decide_eq_true h).add_one)
      rw [hodd]
      cases c x <;> cases decide (Odd n) <;> rfl
  have hceq := congrArg c (Function.iterate_minimalPeriod (f := σ) (x := x))
  rw [hiter] at hceq
  by_contra hnot
  rw [decide_eq_true (Nat.not_even_iff_odd.mp hnot)] at hceq
  cases c x <;> simp at hceq

/-- A ribbon graph is vertex-bipartite (its `1`-skeleton is bipartite) when its vertices admit a
`2`-coloring in which the two endpoints of every edge have opposite colors. -/
def IsVertexBipartite : Prop :=
  ∃ c : M.Vertex → Bool, ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d)

/-- Defining equivalence for `RibbonGraph.IsVertexBipartite`. -/
@[grind =]
theorem isVertexBipartite_iff :
    M.IsVertexBipartite ↔
      ∃ c : M.Vertex → Bool, ∀ d : M.D, c (M.vertexOf (M.edgeRev d)) ≠ c (M.vertexOf d) :=
  Iff.rfl

/-- Every face of a vertex-bipartite ribbon graph has even degree. -/
theorem IsVertexBipartite.even_faceDegree {M : RibbonGraph.{u}} (hM : M.IsVertexBipartite)
    (f : M.Face) : Even (M.faceDegree f) := by
  obtain ⟨c, hc⟩ := hM
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [M.faceDegree_faceOf_eq_minimalPeriod]
  refine even_minimalPeriod_of_alternating M.facePerm (fun x ↦ c (M.vertexOf x)) (fun x ↦ ?_) d
  have hstep : M.vertexOf (M.facePerm x) = M.vertexOf (M.edgeRev x) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev x))).symm
  rw [hstep]
  exact hc x

/-- Vertex bipartiteness is preserved by ribbon-graph isomorphisms. -/
theorem Iso.isVertexBipartite_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.IsVertexBipartite ↔ N.IsVertexBipartite := by
  rw [M.isVertexBipartite_iff, N.isVertexBipartite_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c (f.vertexEquiv.symm v), fun d ↦ ?_⟩
    dsimp only
    rw [f.vertexEquiv_symm_vertexOf, f.vertexEquiv_symm_vertexOf,
      ← f.symm_dart_apply, ← f.symm_dart_apply, f.symm.map_edgeRev, f.symm_dart_apply]
    exact hc (f.dart.symm d)
  · rintro ⟨c, hc⟩
    refine ⟨fun v ↦ c (f.vertexEquiv v), fun d ↦ ?_⟩
    dsimp only
    rw [f.vertexEquiv_vertexOf, f.vertexEquiv_vertexOf, f.map_edgeRev]
    exact hc (f.dart d)

/-- A ribbon graph is face-bipartite (its Poincaré dual is vertex-bipartite) when its faces admit a
`2`-coloring in which the two faces across every edge have opposite colors. -/
def IsFaceBipartite : Prop :=
  ∃ c : M.Face → Bool, ∀ d : M.D, c (M.faceOf (M.edgeRev d)) ≠ c (M.faceOf d)

/-- Defining equivalence for `RibbonGraph.IsFaceBipartite`. -/
@[grind =]
theorem isFaceBipartite_iff :
    M.IsFaceBipartite ↔
      ∃ c : M.Face → Bool, ∀ d : M.D, c (M.faceOf (M.edgeRev d)) ≠ c (M.faceOf d) :=
  Iff.rfl

/-- Face bipartiteness of `M` is equivalent to vertex bipartiteness of its Poincaré dual
`M.dual`. -/
theorem isFaceBipartite_iff_dual_isVertexBipartite :
    M.IsFaceBipartite ↔ M.dual.IsVertexBipartite := Iff.rfl

/-- Vertex bipartiteness of `M` is equivalent to face bipartiteness of its Poincaré dual
`M.dual`. -/
theorem isVertexBipartite_iff_dual_isFaceBipartite :
    M.IsVertexBipartite ↔ M.dual.IsFaceBipartite := by
  rw [M.dual.isFaceBipartite_iff_dual_isVertexBipartite]
  exact M.dualDualIso.isVertexBipartite_iff.symm

/-- Every vertex of a face-bipartite ribbon graph has even degree. -/
theorem IsFaceBipartite.even_vertexDegree {M : RibbonGraph.{u}} (hM : M.IsFaceBipartite)
    (v : M.Vertex) : Even (M.vertexDegree v) := by
  have hdual : M.dual.IsVertexBipartite := M.isFaceBipartite_iff_dual_isVertexBipartite.mp hM
  have hf := hdual.even_faceDegree (M.dualFaceEquivVertex.symm v)
  rw [M.dual_faceDegree, M.dualFaceEquivVertex.apply_symm_apply] at hf
  exact hf

/-- Face bipartiteness is preserved by ribbon-graph isomorphisms. -/
theorem Iso.isFaceBipartite_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.IsFaceBipartite ↔ N.IsFaceBipartite := by
  rw [M.isFaceBipartite_iff, N.isFaceBipartite_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun q ↦ c (f.faceEquiv.symm q), fun d ↦ ?_⟩
    dsimp only
    rw [f.faceEquiv_symm_faceOf, f.faceEquiv_symm_faceOf,
      ← f.symm_dart_apply, ← f.symm_dart_apply, f.symm.map_edgeRev, f.symm_dart_apply]
    exact hc (f.dart.symm d)
  · rintro ⟨c, hc⟩
    refine ⟨fun q ↦ c (f.faceEquiv q), fun d ↦ ?_⟩
    dsimp only
    rw [f.faceEquiv_faceOf, f.faceEquiv_faceOf, f.map_edgeRev]
    exact hc (f.dart d)

/-- A ribbon graph is alternating-edge-bicolorable when its unoriented edges admit a `2`-coloring
whose colors alternate both around every vertex (`rot`) and around every face (`facePerm`). -/
def IsAlternatingEdgeBicolorable : Prop :=
  ∃ c : M.Edge → Bool,
    (∀ d : M.D, c (M.edgeOf (M.rot d)) ≠ c (M.edgeOf d)) ∧
    (∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d))

/-- Defining equivalence for `RibbonGraph.IsAlternatingEdgeBicolorable`. -/
@[grind =]
theorem isAlternatingEdgeBicolorable_iff :
    M.IsAlternatingEdgeBicolorable ↔
      ∃ c : M.Edge → Bool,
        (∀ d : M.D, c (M.edgeOf (M.rot d)) ≠ c (M.edgeOf d)) ∧
        (∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d)) :=
  Iff.rfl

/-- An edge `2`-coloring alternates around every vertex if and only if it alternates around every
face. Indeed, `facePerm d = rot⁻¹ (edgeRev d)`, so `edgeOf (facePerm d)` and `edgeOf d` are
adjacent under `rot` at the vertex of `edgeRev d`. -/
theorem edge_alternating_rot_iff_facePerm (c : M.Edge → Bool) :
    (∀ d : M.D, c (M.edgeOf (M.rot d)) ≠ c (M.edgeOf d)) ↔
      (∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d)) := by
  constructor
  · intro h d
    have hrot := h (M.facePerm d)
    have hcancel : M.rot (M.facePerm d) = M.edgeRev d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        M.rot.apply_symm_apply]
    rw [hcancel, M.edgeOf_edgeRev] at hrot
    exact hrot.symm
  · intro h d
    have hfp := h (M.edgeRev (M.rot d))
    have hcancel : M.facePerm (M.edgeRev (M.rot d)) = d := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply, M.edgeRev_apply_apply,
        Equiv.Perm.inv_def, M.rot.symm_apply_apply]
    rw [hcancel, M.edgeOf_edgeRev] at hfp
    exact hfp.symm

/-- For any ribbon graph, alternating edge `2`-colorability is equivalent to admitting an edge
`2`-coloring alternating around every vertex. -/
theorem isAlternatingEdgeBicolorable_iff_vertexAlternating :
    M.IsAlternatingEdgeBicolorable ↔
      ∃ c : M.Edge → Bool, ∀ d : M.D, c (M.edgeOf (M.rot d)) ≠ c (M.edgeOf d) := by
  rw [M.isAlternatingEdgeBicolorable_iff]
  exact ⟨fun ⟨c, h, _⟩ ↦ ⟨c, h⟩,
    fun ⟨c, h⟩ ↦ ⟨c, h, (M.edge_alternating_rot_iff_facePerm c).mp h⟩⟩

/-- For any ribbon graph, alternating edge `2`-colorability is equivalent to admitting an edge
`2`-coloring alternating around every face. -/
theorem isAlternatingEdgeBicolorable_iff_faceAlternating :
    M.IsAlternatingEdgeBicolorable ↔
      ∃ c : M.Edge → Bool, ∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d) := by
  rw [M.isAlternatingEdgeBicolorable_iff]
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h⟩,
    fun ⟨c, h⟩ ↦ ⟨c, (M.edge_alternating_rot_iff_facePerm c).mpr h, h⟩⟩

/-- For a quadrangulation, alternating edge `2`-colorability is equivalent to vertex-alternating
edge `2`-colorability. -/
theorem IsQuadrangulation.isAlternatingEdgeBicolorable_iff_vertexAlternating
    {M : RibbonGraph.{u}} (hM : M.IsQuadrangulation) :
    M.IsAlternatingEdgeBicolorable ↔
      (∃ c : M.Edge → Bool, ∀ d : M.D, c (M.edgeOf (M.rot d)) ≠ c (M.edgeOf d)) ∧
        ∀ f : M.Face, M.faceDegree f = 4 := by
  rw [M.isAlternatingEdgeBicolorable_iff_vertexAlternating]
  exact ⟨fun h ↦ ⟨h, hM⟩, fun h ↦ h.1⟩

/-- For a quadrangulation, alternating edge `2`-colorability is equivalent to face-alternating
edge `2`-colorability. -/
theorem IsQuadrangulation.isAlternatingEdgeBicolorable_iff_faceAlternating
    {M : RibbonGraph.{u}} (hM : M.IsQuadrangulation) :
    M.IsAlternatingEdgeBicolorable ↔
      (∃ c : M.Edge → Bool, ∀ d : M.D, c (M.edgeOf (M.facePerm d)) ≠ c (M.edgeOf d)) ∧
        ∀ f : M.Face, M.faceDegree f = 4 := by
  rw [M.isAlternatingEdgeBicolorable_iff_faceAlternating]
  exact ⟨fun h ↦ ⟨h, hM⟩, fun h ↦ h.1⟩

/-- Every vertex of an alternating-edge-bicolorable ribbon graph has even degree. -/
theorem IsAlternatingEdgeBicolorable.even_vertexDegree {M : RibbonGraph.{u}}
    (hM : M.IsAlternatingEdgeBicolorable) (v : M.Vertex) : Even (M.vertexDegree v) := by
  obtain ⟨c, hrot, _⟩ := hM
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  rw [M.vertexDegree_vertexOf_eq_minimalPeriod]
  exact even_minimalPeriod_of_alternating M.rot (fun x ↦ c (M.edgeOf x)) hrot d

/-- Every face of an alternating-edge-bicolorable ribbon graph has even degree. -/
theorem IsAlternatingEdgeBicolorable.even_faceDegree {M : RibbonGraph.{u}}
    (hM : M.IsAlternatingEdgeBicolorable) (f : M.Face) : Even (M.faceDegree f) := by
  obtain ⟨c, _, hfp⟩ := hM
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  rw [M.faceDegree_faceOf_eq_minimalPeriod]
  exact even_minimalPeriod_of_alternating M.facePerm (fun x ↦ c (M.edgeOf x)) hfp d

/-- Poincaré duality preserves alternating edge `2`-colorability. -/
@[simp]
theorem isAlternatingEdgeBicolorable_dual_iff :
    M.dual.IsAlternatingEdgeBicolorable ↔ M.IsAlternatingEdgeBicolorable := by
  rw [M.dual.isAlternatingEdgeBicolorable_iff_vertexAlternating,
    M.isAlternatingEdgeBicolorable_iff_faceAlternating]
  rfl

/-- Isomorphisms preserve alternating edge `2`-colorability. -/
theorem Iso.isAlternatingEdgeBicolorable_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.IsAlternatingEdgeBicolorable ↔ N.IsAlternatingEdgeBicolorable := by
  rw [M.isAlternatingEdgeBicolorable_iff_vertexAlternating,
    N.isAlternatingEdgeBicolorable_iff_vertexAlternating]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e ↦ c (f.edgeEquiv.symm e), fun d ↦ ?_⟩
    dsimp only
    rw [f.edgeEquiv_symm_edgeOf, f.edgeEquiv_symm_edgeOf,
      ← f.symm_dart_apply, ← f.symm_dart_apply, f.symm.map_rot, f.symm_dart_apply]
    exact hc (f.dart.symm d)
  · rintro ⟨c, hc⟩
    refine ⟨fun e ↦ c (f.edgeEquiv e), fun d ↦ ?_⟩
    dsimp only
    rw [f.edgeEquiv_edgeOf, f.edgeEquiv_edgeOf, f.map_rot]
    exact hc (f.dart d)

end Colorability

/-! ### Explicit finite toroidal ribbon-graph witnesses -/

section ToroidalWitnesses

private theorem isConnected_of_fin_orbit {n : ℕ} [NeZero n]
    {rot edgeRev : Equiv.Perm (Fin n)} (hpm : IsPerfectMatching edgeRev)
    (steps : Fin n → List Bool)
    (hsteps : ∀ x : Fin n,
      (steps x).foldl (fun d b ↦ if b then rot d else edgeRev d) (0 : Fin n) = x) :
    ({ D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
       rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm } :
      RibbonGraph.{0}).IsConnected := by
  let M : RibbonGraph.{0} :=
    { D := Fin n, fintypeD := inferInstance, decidableEqD := inferInstance,
      rot := rot, edgeRev := edgeRev, isPerfectMatching_edgeRev := hpm }
  change M.IsConnected
  rw [M.isConnected_iff]
  have hfold : ∀ (l : List Bool) (d₀ : Fin n),
      ∃ g : M.monodromyGroup,
        g • d₀ = l.foldl (fun d b ↦ if b then rot d else edgeRev d) d₀ := by
    intro l
    induction l with
    | nil => intro d₀; exact ⟨1, one_smul _ _⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih (if b then rot d₀ else edgeRev d₀)
      let s : M.monodromyGroup :=
        if b then ⟨rot, M.rot_mem_monodromyGroup⟩ else ⟨edgeRev, M.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      rw [mul_smul]
      have hs : s • d₀ = if b then rot d₀ else edgeRev d₀ := by cases b <;> rfl
      rw [hs, hg]; rfl
  refine ⟨⟨(0 : Fin n)⟩, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨gx, hgx⟩ := hfold (steps x) 0
  obtain ⟨gy, hgy⟩ := hfold (steps y) 0
  refine ⟨gy * gx⁻¹, ?_⟩
  rw [mul_smul, ← hsteps x, ← hgx, inv_smul_smul, hgy, hsteps y]

private theorem vertexCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.vertexOf (reps i) = M.vertexOf x)
    (hdisj : ∀ i j : Fin k, M.vertexOf (reps i) = M.vertexOf (reps j) → i = j) :
    M.vertexCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.vertexOf (reps i)) := by
    refine ⟨hdisj, fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
    exact hcover x
  simpa [M.vertexCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem faceCount_eq_of_reps (M : RibbonGraph.{0}) {k : ℕ} (reps : Fin k → M.D)
    (hcover : ∀ x : M.D, ∃ i : Fin k, M.faceOf (reps i) = M.faceOf x)
    (hdisj : ∀ i j : Fin k, M.faceOf (reps i) = M.faceOf (reps j) → i = j) :
    M.faceCount = k := by
  have hbij : Function.Bijective (fun i : Fin k ↦ M.faceOf (reps i)) := by
    refine ⟨hdisj, fun f ↦ ?_⟩
    obtain ⟨x, rfl⟩ := M.faceOf_surjective f
    exact hcover x
  simpa [M.faceCount_def] using (Fintype.card_of_bijective hbij).symm

private theorem edgeCount_eq_of_card_D (M : RibbonGraph.{0}) {e : ℕ}
    (hD : Fintype.card M.D = 2 * e) : M.edgeCount = e := by
  have h := M.two_mul_edgeCount
  omega

private theorem bool_triangle_false (a b c : Bool) (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    False := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem eulerChar_eq_zero_of_counts {M : RibbonGraph.{0}} {v e f : ℕ}
    (hv : M.vertexCount = v) (he : M.edgeCount = e) (hf : M.faceCount = f) (h : v + f = e) :
    M.eulerChar = 0 := by
  rw [M.eulerChar_def, hv, he, hf]
  omega

private theorem isRegularFaceMap_of_forall_dart {M : RibbonGraph.{0}} {k : ℕ}
    (h : ∀ d : M.D, (Finset.univ.filter fun d' : M.D ↦ M.faceOf d' = M.faceOf d).card = k) :
    M.IsRegularFaceMap k := by
  intro f
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  exact h d

private theorem vertexDegree_const_of_forall_dart {M : RibbonGraph.{0}} {k : ℕ}
    (h : ∀ d : M.D, (Finset.univ.filter fun d' : M.D ↦ M.vertexOf d' = M.vertexOf d).card = k)
    (v : M.Vertex) : M.vertexDegree v = k := by
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  exact h d

/-- The minimal 1-vertex toroidal triangulation on `6` darts (`1` vertex of degree `6`, `3` edges,
`2` triangular faces). -/
@[expose] def torusTriangulation1 : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := finRotate 6
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusTriangulation1 : torusTriangulation1.vertexCount = 1 := by
  rw [torusTriangulation1.vertexCount_eq_orbitCount]
  exact (orbitCount_finRotate 6).trans rfl

@[simp]
theorem edgeCount_torusTriangulation1 : torusTriangulation1.edgeCount = 3 :=
  edgeCount_eq_of_card_D torusTriangulation1 (Fintype.card_fin 6)

@[simp]
theorem faceCount_torusTriangulation1 : torusTriangulation1.faceCount = 2 :=
  faceCount_eq_of_reps torusTriangulation1 (![0, 1] : Fin 2 → Fin 6) (by decide) (by decide)

@[simp]
theorem eulerChar_torusTriangulation1 : torusTriangulation1.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusTriangulation1 edgeCount_torusTriangulation1
    faceCount_torusTriangulation1 rfl

@[simp]
theorem isConnected_torusTriangulation1 : torusTriangulation1.IsConnected :=
  torusTriangulation1.isConnected_iff.mpr ⟨⟨(0 : Fin 6)⟩, isPretransitive_of_finRotate_mem
    (torusTriangulation1.rot_mem_monodromyGroup :
      finRotate 6 ∈ (torusTriangulation1.monodromyGroup : Subgroup (Equiv.Perm (Fin 6))))⟩

/-- `torusTriangulation1` is toroidal. -/
@[simp]
theorem isToroidal_torusTriangulation1 : torusTriangulation1.IsToroidal :=
  ⟨isConnected_torusTriangulation1, eulerChar_torusTriangulation1⟩

/-- `torusTriangulation1` is a triangulation. -/
@[simp]
theorem isTriangulation_torusTriangulation1 : torusTriangulation1.IsTriangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- Every vertex of `torusTriangulation1` has degree `6`. -/
@[simp]
theorem vertexDegree_torusTriangulation1 (v : torusTriangulation1.Vertex) :
    torusTriangulation1.vertexDegree v = 6 :=
  vertexDegree_const_of_forall_dart (by decide) v

/-- `torusTriangulation1` is face-bipartite. -/
@[simp]
theorem isFaceBipartite_torusTriangulation1 : torusTriangulation1.IsFaceBipartite :=
  ⟨fun f ↦ decide (f = torusTriangulation1.faceOf (0 : Fin 6)), by decide⟩

/-- The minimal 1-vertex toroidal quadrangulation on `4` darts (`torusBouquet`: `1` vertex of
degree `4`, `2` edges, `1` quadrilateral face). -/
@[expose] def torusQuadrangulation1 : RibbonGraph.{0} :=
  torusBouquet

/-- Definitional characterization of `torusQuadrangulation1`. -/
theorem torusQuadrangulation1_def : torusQuadrangulation1 = torusBouquet := (rfl)

/-- `torusQuadrangulation1` is toroidal. -/
@[simp]
theorem isToroidal_torusQuadrangulation1 : torusQuadrangulation1.IsToroidal :=
  ⟨isConnected_torusBouquet, eulerChar_torusBouquet⟩

/-- `torusQuadrangulation1` is a quadrangulation. -/
@[simp]
theorem isQuadrangulation_torusQuadrangulation1 : torusQuadrangulation1.IsQuadrangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- Every vertex of `torusQuadrangulation1` has degree `4`. -/
@[simp]
theorem vertexDegree_torusQuadrangulation1 (v : torusQuadrangulation1.Vertex) :
    torusQuadrangulation1.vertexDegree v = 4 :=
  vertexDegree_const_of_forall_dart (by decide) v

/-- `torusQuadrangulation1` is alternating-edge-bicolorable. -/
@[simp]
theorem isAlternatingEdgeBicolorable_torusQuadrangulation1 :
    torusQuadrangulation1.IsAlternatingEdgeBicolorable :=
  torusQuadrangulation1.isAlternatingEdgeBicolorable_iff_vertexAlternating.mpr
    ⟨fun e ↦ decide (e = torusQuadrangulation1.edgeOf (0 : Fin 4)), by decide⟩

/-- The minimal 2-vertex regular toroidal hexangulation on `6` darts (`2` vertices of degree `3`,
`3` edges, `1` hexagonal face, vertex-bipartite). -/
@[expose] def torusHexangulation2 : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) ![2, 0, 1, 5, 3, 4]
    (by decide) (by decide)
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusHexangulation2 : torusHexangulation2.vertexCount = 2 :=
  vertexCount_eq_of_reps torusHexangulation2 (![0, 3] : Fin 2 → Fin 6) (by decide) (by decide)

@[simp]
theorem edgeCount_torusHexangulation2 : torusHexangulation2.edgeCount = 3 :=
  edgeCount_eq_of_card_D torusHexangulation2 (Fintype.card_fin 6)

@[simp]
theorem faceCount_torusHexangulation2 : torusHexangulation2.faceCount = 1 :=
  faceCount_eq_of_reps torusHexangulation2 (![0] : Fin 1 → Fin 6) (by decide) (by decide)

@[simp]
theorem eulerChar_torusHexangulation2 : torusHexangulation2.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusHexangulation2 edgeCount_torusHexangulation2
    faceCount_torusHexangulation2 rfl

@[simp]
theorem isConnected_torusHexangulation2 : torusHexangulation2.IsConnected :=
  isConnected_of_fin_orbit torusHexangulation2.isPerfectMatching_edgeRev
    ![[], [true], [true, true], [false], [false, true], [false, true, true]] (by decide)

/-- `torusHexangulation2` is toroidal. -/
@[simp]
theorem isToroidal_torusHexangulation2 : torusHexangulation2.IsToroidal :=
  ⟨isConnected_torusHexangulation2, eulerChar_torusHexangulation2⟩

/-- `torusHexangulation2` is a hexangulation. -/
@[simp]
theorem isHexangulation_torusHexangulation2 : torusHexangulation2.IsHexangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- Every vertex of `torusHexangulation2` has degree `3`. -/
@[simp]
theorem vertexDegree_torusHexangulation2 (v : torusHexangulation2.Vertex) :
    torusHexangulation2.vertexDegree v = 3 :=
  vertexDegree_const_of_forall_dart (by decide) v

/-- `torusHexangulation2` is vertex-bipartite. -/
@[simp]
theorem isVertexBipartite_torusHexangulation2 : torusHexangulation2.IsVertexBipartite :=
  ⟨fun v ↦ decide (v = torusHexangulation2.vertexOf (0 : Fin 6)), by decide⟩

/-- Explicit 2-vertex toroidal `4,8`-triangulation on `12` darts (`2` vertices of degrees `4` and
`8`, `6` edges, `4` triangular faces, not face-bipartite). -/
@[expose] def torusTriangulation48 : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 3, 0, 5, 6, 7, 8, 9, 10, 11, 4] : Fin 12 → Fin 12)
    ![3, 0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide)
  edgeRev := Equiv.mk (![4, 6, 8, 10, 0, 9, 1, 11, 2, 5, 3, 7] : Fin 12 → Fin 12)
    ![4, 6, 8, 10, 0, 9, 1, 11, 2, 5, 3, 7] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusTriangulation48 : torusTriangulation48.vertexCount = 2 :=
  vertexCount_eq_of_reps torusTriangulation48 (![0, 4] : Fin 2 → Fin 12) (by decide) (by decide)

@[simp]
theorem edgeCount_torusTriangulation48 : torusTriangulation48.edgeCount = 6 :=
  edgeCount_eq_of_card_D torusTriangulation48 (Fintype.card_fin 12)

@[simp]
theorem faceCount_torusTriangulation48 : torusTriangulation48.faceCount = 4 :=
  faceCount_eq_of_reps torusTriangulation48 (![0, 1, 2, 3] : Fin 4 → Fin 12)
    (by decide) (by decide)

@[simp]
theorem eulerChar_torusTriangulation48 : torusTriangulation48.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusTriangulation48 edgeCount_torusTriangulation48
    faceCount_torusTriangulation48 rfl

@[simp]
theorem isConnected_torusTriangulation48 : torusTriangulation48.IsConnected :=
  isConnected_of_fin_orbit torusTriangulation48.isPerfectMatching_edgeRev
    ![[], [true], [true, true], [true, true, true],
      [false], [false, true], [false, true, true], [false, true, true, true],
      [true, true, false], [false, true, true, true, true, true],
      [true, true, true, false], [false, true, true, true, false]] (by decide)

/-- `torusTriangulation48` is toroidal. -/
@[simp]
theorem isToroidal_torusTriangulation48 : torusTriangulation48.IsToroidal :=
  ⟨isConnected_torusTriangulation48, eulerChar_torusTriangulation48⟩

/-- `torusTriangulation48` is a triangulation. -/
@[simp]
theorem isTriangulation_torusTriangulation48 : torusTriangulation48.IsTriangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- The two vertices of `torusTriangulation48` have degrees `4` and `8`. -/
theorem vertexDegrees_torusTriangulation48 :
    torusTriangulation48.vertexOf (0 : Fin 12) ≠ torusTriangulation48.vertexOf (4 : Fin 12) ∧
      torusTriangulation48.vertexDegree (torusTriangulation48.vertexOf (0 : Fin 12)) = 4 ∧
      torusTriangulation48.vertexDegree (torusTriangulation48.vertexOf (4 : Fin 12)) = 8 := by
  rw [torusTriangulation48.vertexDegree_def, torusTriangulation48.vertexDegree_def]; decide

/-- `torusTriangulation48` is not face-bipartite (its dual graph contains an odd triangle of faces:
edges `(0,4)`, `(1,6)`, `(5,9)` link the faces of `0`, `3`, and `1` into a `3`-cycle). -/
theorem not_isFaceBipartite_torusTriangulation48 : ¬ torusTriangulation48.IsFaceBipartite := by
  rintro ⟨c, hc⟩
  have h06 : torusTriangulation48.faceOf (0 : Fin 12) =
      torusTriangulation48.faceOf (6 : Fin 12) := by decide
  have h43 : torusTriangulation48.faceOf (4 : Fin 12) =
      torusTriangulation48.faceOf (3 : Fin 12) := by decide
  have h51 : torusTriangulation48.faceOf (5 : Fin 12) =
      torusTriangulation48.faceOf (1 : Fin 12) := by decide
  have h93 : torusTriangulation48.faceOf (9 : Fin 12) =
      torusTriangulation48.faceOf (3 : Fin 12) := by decide
  have h04 : c (torusTriangulation48.faceOf (4 : Fin 12)) ≠
      c (torusTriangulation48.faceOf (0 : Fin 12)) := hc (0 : Fin 12)
  have h16 : c (torusTriangulation48.faceOf (6 : Fin 12)) ≠
      c (torusTriangulation48.faceOf (1 : Fin 12)) := hc (1 : Fin 12)
  have h59 : c (torusTriangulation48.faceOf (9 : Fin 12)) ≠
      c (torusTriangulation48.faceOf (5 : Fin 12)) := hc (5 : Fin 12)
  rw [h43, h06] at h04
  rw [h93, h51] at h59
  exact bool_triangle_false _ _ _ h04 h16 h59

/-- Explicit 2-vertex toroidal `3,9`-triangulation on `12` darts (`2` vertices of degrees `3` and
`9`, `6` edges, `4` triangular faces). -/
@[expose] def torusTriangulation39 : RibbonGraph.{0} where
  D := Fin 12
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 0, 4, 5, 6, 7, 8, 9, 10, 11, 3] : Fin 12 → Fin 12)
    ![2, 0, 1, 11, 3, 4, 5, 6, 7, 8, 9, 10] (by decide) (by decide)
  edgeRev := Equiv.mk (![3, 6, 9, 0, 8, 10, 1, 11, 4, 2, 5, 7] : Fin 12 → Fin 12)
    ![3, 6, 9, 0, 8, 10, 1, 11, 4, 2, 5, 7] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusTriangulation39 : torusTriangulation39.vertexCount = 2 :=
  vertexCount_eq_of_reps torusTriangulation39 (![0, 3] : Fin 2 → Fin 12) (by decide) (by decide)

@[simp]
theorem edgeCount_torusTriangulation39 : torusTriangulation39.edgeCount = 6 :=
  edgeCount_eq_of_card_D torusTriangulation39 (Fintype.card_fin 12)

@[simp]
theorem faceCount_torusTriangulation39 : torusTriangulation39.faceCount = 4 :=
  faceCount_eq_of_reps torusTriangulation39 (![0, 1, 2, 4] : Fin 4 → Fin 12)
    (by decide) (by decide)

@[simp]
theorem eulerChar_torusTriangulation39 : torusTriangulation39.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusTriangulation39 edgeCount_torusTriangulation39
    faceCount_torusTriangulation39 rfl

@[simp]
theorem isConnected_torusTriangulation39 : torusTriangulation39.IsConnected :=
  isConnected_of_fin_orbit torusTriangulation39.isPerfectMatching_edgeRev
    ![[], [true], [true, true],
      [false], [false, true], [false, true, true],
      [true, false], [true, false, true], [false, true, false],
      [true, true, false], [false, true, true, false], [true, false, true, false]] (by decide)

/-- `torusTriangulation39` is toroidal. -/
@[simp]
theorem isToroidal_torusTriangulation39 : torusTriangulation39.IsToroidal :=
  ⟨isConnected_torusTriangulation39, eulerChar_torusTriangulation39⟩

/-- `torusTriangulation39` is a triangulation. -/
@[simp]
theorem isTriangulation_torusTriangulation39 : torusTriangulation39.IsTriangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- The two vertices of `torusTriangulation39` have degrees `3` and `9`. -/
theorem vertexDegrees_torusTriangulation39 :
    torusTriangulation39.vertexOf (0 : Fin 12) ≠ torusTriangulation39.vertexOf (3 : Fin 12) ∧
      torusTriangulation39.vertexDegree (torusTriangulation39.vertexOf (0 : Fin 12)) = 3 ∧
      torusTriangulation39.vertexDegree (torusTriangulation39.vertexOf (3 : Fin 12)) = 9 := by
  rw [torusTriangulation39.vertexDegree_def, torusTriangulation39.vertexDegree_def]; decide

/-- Explicit 2-vertex toroidal `2,6`-quadrangulation on `8` darts (`2` vertices of degrees `2` and
`6`, `4` edges, `2` quadrilateral faces, not alternating-edge-bicolorable). -/
@[expose] def torusQuadrangulation26 : RibbonGraph.{0} where
  D := Fin 8
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 0, 3, 4, 5, 6, 7, 2] : Fin 8 → Fin 8)
    ![1, 0, 7, 2, 3, 4, 5, 6] (by decide) (by decide)
  edgeRev := Equiv.mk (![2, 5, 0, 6, 7, 1, 3, 4] : Fin 8 → Fin 8)
    ![2, 5, 0, 6, 7, 1, 3, 4] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusQuadrangulation26 : torusQuadrangulation26.vertexCount = 2 :=
  vertexCount_eq_of_reps torusQuadrangulation26 (![0, 2] : Fin 2 → Fin 8) (by decide) (by decide)

@[simp]
theorem edgeCount_torusQuadrangulation26 : torusQuadrangulation26.edgeCount = 4 :=
  edgeCount_eq_of_card_D torusQuadrangulation26 (Fintype.card_fin 8)

@[simp]
theorem faceCount_torusQuadrangulation26 : torusQuadrangulation26.faceCount = 2 :=
  faceCount_eq_of_reps torusQuadrangulation26 (![0, 1] : Fin 2 → Fin 8) (by decide) (by decide)

@[simp]
theorem eulerChar_torusQuadrangulation26 : torusQuadrangulation26.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusQuadrangulation26 edgeCount_torusQuadrangulation26
    faceCount_torusQuadrangulation26 rfl

@[simp]
theorem isConnected_torusQuadrangulation26 : torusQuadrangulation26.IsConnected :=
  isConnected_of_fin_orbit torusQuadrangulation26.isPerfectMatching_edgeRev
    ![[], [true], [false], [false, true], [false, true, true],
      [true, false], [false, true, false], [false, true, true, false]] (by decide)

/-- `torusQuadrangulation26` is toroidal. -/
@[simp]
theorem isToroidal_torusQuadrangulation26 : torusQuadrangulation26.IsToroidal :=
  ⟨isConnected_torusQuadrangulation26, eulerChar_torusQuadrangulation26⟩

/-- `torusQuadrangulation26` is a quadrangulation. -/
@[simp]
theorem isQuadrangulation_torusQuadrangulation26 : torusQuadrangulation26.IsQuadrangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- The two vertices of `torusQuadrangulation26` have degrees `2` and `6`. -/
theorem vertexDegrees_torusQuadrangulation26 :
    torusQuadrangulation26.vertexOf (0 : Fin 8) ≠ torusQuadrangulation26.vertexOf (2 : Fin 8) ∧
      torusQuadrangulation26.vertexDegree (torusQuadrangulation26.vertexOf (0 : Fin 8)) = 2 ∧
      torusQuadrangulation26.vertexDegree (torusQuadrangulation26.vertexOf (2 : Fin 8)) = 6 := by
  rw [torusQuadrangulation26.vertexDegree_def, torusQuadrangulation26.vertexDegree_def]; decide

/-- `torusQuadrangulation26` is not alternating-edge-bicolorable: around its degree-`6` vertex the
edge `{3, 6}` appears three steps apart (`rot^3 3 = 6`), forcing opposite colors on one edge. -/
theorem not_isAlternatingEdgeBicolorable_torusQuadrangulation26 :
    ¬ torusQuadrangulation26.IsAlternatingEdgeBicolorable := by
  rw [torusQuadrangulation26.isAlternatingEdgeBicolorable_iff_vertexAlternating]
  rintro ⟨c, hc⟩
  have h34 : c (torusQuadrangulation26.edgeOf (4 : Fin 8)) ≠
      c (torusQuadrangulation26.edgeOf (3 : Fin 8)) := hc (3 : Fin 8)
  have h45 : c (torusQuadrangulation26.edgeOf (5 : Fin 8)) ≠
      c (torusQuadrangulation26.edgeOf (4 : Fin 8)) := hc (4 : Fin 8)
  have h56 : c (torusQuadrangulation26.edgeOf (6 : Fin 8)) ≠
      c (torusQuadrangulation26.edgeOf (5 : Fin 8)) := hc (5 : Fin 8)
  have h36 : torusQuadrangulation26.edgeOf (6 : Fin 8) =
      torusQuadrangulation26.edgeOf (3 : Fin 8) := by decide
  rw [h36] at h56
  exact bool_triangle_false _ _ _ h34.symm h45.symm h56

/-- Explicit 2-vertex toroidal `2,4`-hexangulation on `6` darts (`2` vertices of degrees `2` and
`4`, `3` edges, `1` hexagonal face, not vertex-bipartite because `{3, 5}` is a loop). -/
@[expose] def torusHexangulation24 : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 0, 3, 4, 5, 2] : Fin 6 → Fin 6)
    ![1, 0, 5, 2, 3, 4] (by decide) (by decide)
  edgeRev := Equiv.mk (![2, 4, 0, 5, 1, 3] : Fin 6 → Fin 6)
    ![2, 4, 0, 5, 1, 3] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp]
theorem vertexCount_torusHexangulation24 : torusHexangulation24.vertexCount = 2 :=
  vertexCount_eq_of_reps torusHexangulation24 (![0, 2] : Fin 2 → Fin 6) (by decide) (by decide)

@[simp]
theorem edgeCount_torusHexangulation24 : torusHexangulation24.edgeCount = 3 :=
  edgeCount_eq_of_card_D torusHexangulation24 (Fintype.card_fin 6)

@[simp]
theorem faceCount_torusHexangulation24 : torusHexangulation24.faceCount = 1 :=
  faceCount_eq_of_reps torusHexangulation24 (![0] : Fin 1 → Fin 6) (by decide) (by decide)

@[simp]
theorem eulerChar_torusHexangulation24 : torusHexangulation24.eulerChar = 0 :=
  eulerChar_eq_zero_of_counts vertexCount_torusHexangulation24 edgeCount_torusHexangulation24
    faceCount_torusHexangulation24 rfl

@[simp]
theorem isConnected_torusHexangulation24 : torusHexangulation24.IsConnected :=
  isConnected_of_fin_orbit torusHexangulation24.isPerfectMatching_edgeRev
    ![[], [true], [false], [false, true], [true, false], [false, true, false]] (by decide)

/-- `torusHexangulation24` is toroidal. -/
@[simp]
theorem isToroidal_torusHexangulation24 : torusHexangulation24.IsToroidal :=
  ⟨isConnected_torusHexangulation24, eulerChar_torusHexangulation24⟩

/-- `torusHexangulation24` is a hexangulation. -/
@[simp]
theorem isHexangulation_torusHexangulation24 : torusHexangulation24.IsHexangulation :=
  isRegularFaceMap_of_forall_dart (by decide)

/-- The two vertices of `torusHexangulation24` have degrees `2` and `4`. -/
theorem vertexDegrees_torusHexangulation24 :
    torusHexangulation24.vertexOf (0 : Fin 6) ≠ torusHexangulation24.vertexOf (2 : Fin 6) ∧
      torusHexangulation24.vertexDegree (torusHexangulation24.vertexOf (0 : Fin 6)) = 2 ∧
      torusHexangulation24.vertexDegree (torusHexangulation24.vertexOf (2 : Fin 6)) = 4 := by
  rw [torusHexangulation24.vertexDegree_def, torusHexangulation24.vertexDegree_def]; decide

/-- `torusHexangulation24` is not vertex-bipartite because `{3, 5}` is a loop at the degree-`4`
vertex. -/
theorem not_isVertexBipartite_torusHexangulation24 : ¬ torusHexangulation24.IsVertexBipartite := by
  rintro ⟨c, hc⟩
  have hloop : torusHexangulation24.vertexOf (torusHexangulation24.edgeRev (3 : Fin 6)) =
      torusHexangulation24.vertexOf (3 : Fin 6) := by decide
  exact hc (3 : Fin 6) (congrArg c hloop)

/-- Non-vacuity and separation of `IsToroidal` on `[Nontrivial M.D]` connected ribbon graphs. -/
theorem exists_nontrivial_isToroidal_and_not_isToroidal :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsConnected ∧ ¬ M.IsToroidal) :=
  ⟨⟨torusQuadrangulation1,
      Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [torusQuadrangulation1_def, card_D_torusBouquet]; decide),
      isToroidal_torusQuadrangulation1⟩,
    ⟨planarBouquet,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_planarBouquet]; decide),
      isConnected_planarBouquet, by
        rw [planarBouquet.isToroidal_iff, eulerChar_planarBouquet]
        intro h; omega⟩⟩

/-- Non-vacuity and separation of `IsVertexBipartite` on toroidal hexangulations with
`[Nontrivial M.D]`. -/
theorem exists_nontrivial_isVertexBipartite_and_not_isVertexBipartite :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsHexangulation ∧
        M.IsVertexBipartite) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsHexangulation ∧
        ¬ M.IsVertexBipartite) :=
  ⟨⟨torusHexangulation2,
      Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
      isToroidal_torusHexangulation2, isHexangulation_torusHexangulation2,
      isVertexBipartite_torusHexangulation2⟩,
    ⟨torusHexangulation24,
      Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
      isToroidal_torusHexangulation24, isHexangulation_torusHexangulation24,
      not_isVertexBipartite_torusHexangulation24⟩⟩

/-- Non-vacuity and separation of `IsFaceBipartite` on toroidal triangulations with
`[Nontrivial M.D]`. -/
theorem exists_nontrivial_isFaceBipartite_and_not_isFaceBipartite :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsTriangulation ∧
        M.IsFaceBipartite) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsTriangulation ∧
        ¬ M.IsFaceBipartite) :=
  ⟨⟨torusTriangulation1,
      Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
      isToroidal_torusTriangulation1, isTriangulation_torusTriangulation1,
      isFaceBipartite_torusTriangulation1⟩,
    ⟨torusTriangulation48,
      Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 12); decide),
      isToroidal_torusTriangulation48, isTriangulation_torusTriangulation48,
      not_isFaceBipartite_torusTriangulation48⟩⟩

/-- Non-vacuity and separation of `IsAlternatingEdgeBicolorable` on toroidal quadrangulations with
`[Nontrivial M.D]`. -/
theorem exists_nontrivial_isAlternatingEdgeBicolorable_and_not :
    (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsQuadrangulation ∧
        M.IsAlternatingEdgeBicolorable) ∧
      (∃ M : RibbonGraph.{0}, Nontrivial M.D ∧ M.IsToroidal ∧ M.IsQuadrangulation ∧
        ¬ M.IsAlternatingEdgeBicolorable) :=
  ⟨⟨torusQuadrangulation1,
      Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [torusQuadrangulation1_def, card_D_torusBouquet]; decide),
      isToroidal_torusQuadrangulation1, isQuadrangulation_torusQuadrangulation1,
      isAlternatingEdgeBicolorable_torusQuadrangulation1⟩,
    ⟨torusQuadrangulation26,
      Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 8); decide),
      isToroidal_torusQuadrangulation26, isQuadrangulation_torusQuadrangulation26,
      not_isAlternatingEdgeBicolorable_torusQuadrangulation26⟩⟩

end ToroidalWitnesses

end PaperLib.RibbonGraph
