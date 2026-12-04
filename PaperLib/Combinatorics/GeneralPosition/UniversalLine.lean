module

public import PaperLib.Combinatorics.GeneralPosition.LowerNumber

/-!
# Metric Lines and Universal Lines in Simple Graphs

This module develops *metric lines* and *universal lines* in simple graphs and proves their exact
characterization via two-element maximal general position sets on connected graphs:

1. **Metric lines (`SimpleGraph.metricLine`)**:
   the collinearity set of vertices mutually reachable from `x` and `y` satisfying one of the
   three shortest-path collinearity equations
   `d(x, y) = d(x, z) + d(z, y)`, `d(x, z) = d(x, y) + d(y, z)`, or
   `d(y, z) = d(y, x) + d(x, z)`, guarded by reachability so that the totalized `G.dist = 0`
   convention on disconnected pairs does not falsely populate `G.metricLine`. Includes symmetry,
   endpoint membership under reachability, emptiness for unreachable endpoints, the signed
   absolute-difference form `d(x, y) = |d(x, z) - d(z, y)|` on connected graphs, and graph
   isomorphism transport.
2. **Universal lines (`SimpleGraph.IsUniversalLine`)**:
   distinct vertices `x ≠ y` with `G.metricLine x y = Set.univ`, symmetry, implied connectedness
   (`SimpleGraph.IsUniversalLine.connected`), graph isomorphism invariance, the equivalence
   `z ∈ G.metricLine x y ↔ ¬ G.IsGeneralPositionSet {x, y, z}` for distinct `x, y, z` in a
   connected graph, the characterization
   `G.IsUniversalLine x y ↔ x ≠ y ∧ G.IsMaximalGeneralPositionSet {x, y}` on connected graphs,
   and the corollary `G.lowerGeneralPositionNumber = 2` for finite graphs admitting a universal
   line.
3. **Concrete witnesses**:
   a positive universal line `(pathGraph 4).IsUniversalLine 0 3`, a connected non-universal pair
   on `cycleGraph 5`, and a connectedness-sharpness witness on `⊥ : SimpleGraph (Fin 2)` showing
   that `{0, 1}` is a maximal general position set yet not a universal line.

## Main declarations

- **Metric lines**: `SimpleGraph.metricLine`, `SimpleGraph.metricLine_def`,
  `SimpleGraph.mem_metricLine_iff`, `SimpleGraph.metricLine_comm`,
  `SimpleGraph.left_mem_metricLine_of_reachable`, `SimpleGraph.right_mem_metricLine_of_reachable`,
  `SimpleGraph.metricLine_eq_empty_of_not_reachable`, `SimpleGraph.Connected.mem_metricLine_iff`,
  `SimpleGraph.Connected.mem_metricLine_iff_dist_abs`, `SimpleGraph.Iso.metricLine_image`.
- **Universal lines**: `SimpleGraph.IsUniversalLine`, `SimpleGraph.isUniversalLine_def`,
  `SimpleGraph.isUniversalLine_iff`, `SimpleGraph.IsUniversalLine.ne`,
  `SimpleGraph.IsUniversalLine.symm`, `SimpleGraph.IsUniversalLine.connected`,
  `SimpleGraph.Iso.isUniversalLine_iff`.
- **General position characterization**:
  `SimpleGraph.Connected.mem_metricLine_iff_not_isGeneralPositionSet`,
  `SimpleGraph.Connected.isUniversalLine_iff_isMaximalGeneralPositionSet_pair`,
  `SimpleGraph.Connected.isUniversalLine_iff_isMaximalGeneralPositionSet_of_ne`,
  `SimpleGraph.IsUniversalLine.isMaximalGeneralPositionSet_pair`,
  `SimpleGraph.IsUniversalLine.lowerGeneralPositionNumber_eq_two`.
- **Concrete witnesses**: `SimpleGraph.isUniversalLine_pathGraph_four`,
  `SimpleGraph.not_isUniversalLine_cycleGraph_five`,
  `SimpleGraph.isMaximalGeneralPositionSet_bot_fin_two`,
  `SimpleGraph.not_isUniversalLine_bot_fin_two`.
-/

public section

namespace SimpleGraph

/-! ### 1. Metric Lines -/

section MetricLines

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *metric line* `G.metricLine x y` of two vertices `x` and `y` in `G`: the set of vertices
`z` mutually reachable from `x` and `y` satisfying one of the three collinearity equations
`G.dist x y = G.dist x z + G.dist z y`, `G.dist x z = G.dist x y + G.dist y z`, or
`G.dist y z = G.dist y x + G.dist x z`. -/
def metricLine (G : SimpleGraph V) (x y : V) : Set V :=
  {z : V | G.Reachable x y ∧ G.Reachable x z ∧ G.Reachable y z ∧
    (G.dist x y = G.dist x z + G.dist z y ∨
      G.dist x z = G.dist x y + G.dist y z ∨
      G.dist y z = G.dist y x + G.dist x z)}

/-- Definitional expansion of `SimpleGraph.metricLine`. -/
lemma metricLine_def (G : SimpleGraph V) (x y : V) :
    G.metricLine x y =
      {z : V | G.Reachable x y ∧ G.Reachable x z ∧ G.Reachable y z ∧
        (G.dist x y = G.dist x z + G.dist z y ∨
          G.dist x z = G.dist x y + G.dist y z ∨
          G.dist y z = G.dist y x + G.dist x z)} := by
  rfl

/-- Membership characterization for `SimpleGraph.metricLine`. -/
@[simp, grind =]
theorem mem_metricLine_iff {x y z : V} :
    z ∈ G.metricLine x y ↔
      G.Reachable x y ∧ G.Reachable x z ∧ G.Reachable y z ∧
        (G.dist x y = G.dist x z + G.dist z y ∨
          G.dist x z = G.dist x y + G.dist y z ∨
          G.dist y z = G.dist y x + G.dist x z) := by
  rfl

private lemma mem_metricLine_symm {x y z : V} (hz : z ∈ G.metricLine x y) :
    z ∈ G.metricLine y x := by
  have hcxy : G.dist x y = G.dist y x := dist_comm (u := x) (v := y)
  have hcxz : G.dist x z = G.dist z x := dist_comm (u := x) (v := z)
  have hcyz : G.dist y z = G.dist z y := dist_comm (u := y) (v := z)
  rcases mem_metricLine_iff.mp hz with ⟨hxy, hxz, hyz, h | h | h⟩
  · exact mem_metricLine_iff.mpr ⟨hxy.symm, hyz, hxz, Or.inl (by omega)⟩
  · exact mem_metricLine_iff.mpr ⟨hxy.symm, hyz, hxz, Or.inr (Or.inr (by omega))⟩
  · exact mem_metricLine_iff.mpr ⟨hxy.symm, hyz, hxz, Or.inr (Or.inl (by omega))⟩

/-- The metric line `G.metricLine x y` is symmetric in `x` and `y`. -/
theorem metricLine_comm (G : SimpleGraph V) (x y : V) :
    G.metricLine x y = G.metricLine y x :=
  Set.ext fun _ ↦ ⟨mem_metricLine_symm, mem_metricLine_symm⟩

/-- If `x` and `y` are reachable in `G`, then `x ∈ G.metricLine x y`. -/
theorem left_mem_metricLine_of_reachable {x y : V} (h : G.Reachable x y) :
    x ∈ G.metricLine x y :=
  mem_metricLine_iff.mpr ⟨h, Reachable.refl x, h.symm, Or.inl (by simp [dist_self])⟩

/-- If `x` and `y` are reachable in `G`, then `y ∈ G.metricLine x y`. -/
theorem right_mem_metricLine_of_reachable {x y : V} (h : G.Reachable x y) :
    y ∈ G.metricLine x y :=
  (G.metricLine_comm x y) ▸ left_mem_metricLine_of_reachable h.symm

/-- If `x` and `y` are not reachable in `G`, then `G.metricLine x y = ∅`. -/
theorem metricLine_eq_empty_of_not_reachable {x y : V} (h : ¬ G.Reachable x y) :
    G.metricLine x y = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hz ↦ h (mem_metricLine_iff.mp hz).1

/-- In a connected graph, membership in `G.metricLine x y` reduces to the three collinearity
distance equations. -/
theorem Connected.mem_metricLine_iff (hG : G.Connected) {x y z : V} :
    z ∈ G.metricLine x y ↔
      G.dist x y = G.dist x z + G.dist z y ∨
        G.dist x z = G.dist x y + G.dist y z ∨
        G.dist y z = G.dist y x + G.dist x z := by
  simp only [SimpleGraph.mem_metricLine_iff, hG x y, hG x z, hG y z, true_and]

/-- In a connected graph, `z ∈ G.metricLine x y` if and only if either
`G.dist x y = G.dist x z + G.dist z y` or
`G.dist x y = Int.natAbs ((G.dist x z : ℤ) - (G.dist z y : ℤ))`. -/
theorem Connected.mem_metricLine_iff_dist_abs (hG : G.Connected) {x y z : V} :
    z ∈ G.metricLine x y ↔
      G.dist x y = G.dist x z + G.dist z y ∨
        G.dist x y = Int.natAbs ((G.dist x z : ℤ) - (G.dist z y : ℤ)) := by
  rw [hG.mem_metricLine_iff]
  have hcomm1 : G.dist y z = G.dist z y := dist_comm (u := y) (v := z)
  have hcomm2 : G.dist y x = G.dist x y := dist_comm (u := y) (v := x)
  rw [hcomm1, hcomm2]
  refine or_congr_right ?_
  omega

private lemma iso_reachable_iff (e : G ≃g H) {u v : V} :
    H.Reachable (e u) (e v) ↔ G.Reachable u v := by
  rw [← edist_ne_top_iff_reachable, e.edist_eq, edist_ne_top_iff_reachable]

/-- Graph isomorphisms map `G.metricLine x y` onto `H.metricLine (e x) (e y)`. -/
theorem Iso.metricLine_image (e : G ≃g H) (x y : V) :
    e '' G.metricLine x y = H.metricLine (e x) (e y) := by
  ext w
  obtain ⟨z, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image, mem_metricLine_iff, mem_metricLine_iff]
  simp only [iso_reachable_iff e, e.dist_eq]

end MetricLines

/-! ### 2. Universal Lines -/

section UniversalLines

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `x` and `y` of `G` form a *universal line* in `G` if `x ≠ y` and
`G.metricLine x y = Set.univ`. -/
def IsUniversalLine (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ G.metricLine x y = Set.univ

/-- Definitional expansion of `SimpleGraph.IsUniversalLine`. -/
lemma isUniversalLine_def (G : SimpleGraph V) (x y : V) :
    G.IsUniversalLine x y = (x ≠ y ∧ G.metricLine x y = Set.univ) := by
  rfl

/-- Characterization of `SimpleGraph.IsUniversalLine`. -/
@[simp, grind =]
theorem isUniversalLine_iff {x y : V} :
    G.IsUniversalLine x y ↔ x ≠ y ∧ G.metricLine x y = Set.univ := by
  rfl

/-- A universal line consists of two distinct vertices. -/
theorem IsUniversalLine.ne {x y : V} (h : G.IsUniversalLine x y) : x ≠ y :=
  (isUniversalLine_iff.mp h).1

/-- Being a universal line is symmetric in the two vertices. -/
@[symm]
theorem IsUniversalLine.symm {x y : V} (h : G.IsUniversalLine x y) : G.IsUniversalLine y x := by
  rw [isUniversalLine_iff] at h ⊢
  exact ⟨h.1.symm, (G.metricLine_comm x y).symm.trans h.2⟩

/-- Any graph admitting a universal line is connected. -/
theorem IsUniversalLine.connected {x y : V} (h : G.IsUniversalLine x y) : G.Connected := by
  have huniv : G.metricLine x y = Set.univ := (isUniversalLine_iff.mp h).2
  refine (connected_iff G).mpr ⟨fun u v ↦ ?_, ⟨x⟩⟩
  have hxu : G.Reachable x u := (mem_metricLine_iff.mp (huniv ▸ Set.mem_univ u)).2.1
  have hxv : G.Reachable x v := (mem_metricLine_iff.mp (huniv ▸ Set.mem_univ v)).2.1
  exact hxu.symm.trans hxv

/-- Graph isomorphisms preserve and reflect universal lines. -/
theorem Iso.isUniversalLine_iff (e : G ≃g H) {x y : V} :
    H.IsUniversalLine (e x) (e y) ↔ G.IsUniversalLine x y := by
  rw [SimpleGraph.isUniversalLine_iff, SimpleGraph.isUniversalLine_iff,
    e.injective.ne_iff, ← e.metricLine_image x y]
  refine and_congr_right' ?_
  constructor
  · intro himg
    ext z
    simp only [Set.mem_univ, iff_true]
    have hz : e z ∈ e '' G.metricLine x y := himg ▸ Set.mem_univ (e z)
    exact (e.injective.mem_set_image).mp hz
  · intro heq
    rw [heq, Set.image_univ, e.surjective.range_eq]

end UniversalLines

/-! ### 3. Characterization via Maximal General Position Pairs -/

section MetricLineAndGeneralPosition

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isPositionable_of_dist_eq_add (hG : G.Connected) {X : Set V} {u v w : V}
    (hwX : w ∈ X) (hwu : w ≠ u) (hwv : w ≠ v) (hdist : G.dist u v = G.dist u w + G.dist w v) :
    ¬ G.IsPositionable X u v := by
  obtain ⟨p₁, hp₁⟩ := (hG u w).exists_walk_length_eq_dist
  obtain ⟨p₂, hp₂⟩ := (hG w v).exists_walk_length_eq_dist
  let p : G.Walk u v := p₁.append p₂
  have hplen : (p.length : ℕ∞) = G.edist u v := by
    rw [← (hG u v).coe_dist_eq_edist, Walk.length_append, hp₁, hp₂, hdist]
  intro hpos
  have hwm : w ∈ p.support :=
    (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
  rcases (isPositionable_iff_walk.mp hpos) p hplen w hwm hwX with rfl | rfl
  · exact hwu rfl
  · exact hwv rfl

private lemma dist_eq_add_of_mem_support_shortest (hG : G.Connected) {u v w : V} {p : G.Walk u v}
    (hlen : (p.length : ℕ∞) = G.edist u v) (hw : w ∈ p.support) :
    G.dist u v = G.dist u w + G.dist w v := by
  obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hw
  have hplen : (p₁.append p₂).length = G.dist u v := by
    rw [dist, ← hlen, ENat.toNat_natCast]
  have hle₁ : G.dist u w ≤ p₁.length := G.dist_le p₁
  have hle₂ : G.dist w v ≤ p₂.length := G.dist_le p₂
  have htri : G.dist u v ≤ G.dist u w + G.dist w v := hG.dist_triangle
  rw [Walk.length_append] at hplen
  omega

/-- In a connected graph `G`, for distinct vertices `x ≠ y` and any third vertex `z` with
`z ≠ x` and `z ≠ y`, `z ∈ G.metricLine x y` if and only if `{x, y, z}` is not a general position
set in `G`. -/
theorem Connected.mem_metricLine_iff_not_isGeneralPositionSet (hG : G.Connected) {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ G.metricLine x y ↔ ¬ G.IsGeneralPositionSet {x, y, z} := by
  constructor
  · intro hz hgp
    rw [hG.mem_metricLine_iff] at hz
    rcases hz with h | h | h
    · exact not_isPositionable_of_dist_eq_add hG (by simp) hzx hzy h
        (hgp (by simp) (by simp))
    · exact not_isPositionable_of_dist_eq_add hG (by simp) hxy.symm hzy.symm h
        (hgp (by simp) (by simp))
    · exact not_isPositionable_of_dist_eq_add hG (by simp) hxy hzx.symm h
        (hgp (by simp) (by simp))
  · intro hnot
    rw [isGeneralPositionSet_iff] at hnot
    push Not at hnot
    obtain ⟨u, v, hu, hv, hnpos⟩ := hnot
    have huv : u ≠ v := by
      rintro rfl
      exact hnpos (G.isPositionable_self _ u)
    rw [isPositionable_iff_walk] at hnpos
    push Not at hnpos
    obtain ⟨p, hplen, w, hwp, hwmem, hwu, hwv⟩ := hnpos
    have hdist : G.dist u v = G.dist u w + G.dist w v :=
      dist_eq_add_of_mem_support_shortest hG hplen hwp
    have hcxy : G.dist x y = G.dist y x := dist_comm (u := x) (v := y)
    have hcxz : G.dist x z = G.dist z x := dist_comm (u := x) (v := z)
    have hcyz : G.dist y z = G.dist z y := dist_comm (u := y) (v := z)
    rw [hG.mem_metricLine_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hwmem
    rcases hwmem with rfl | rfl | rfl <;>
      rcases hu with rfl | rfl | rfl <;>
      rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | exact absurd rfl hwu
      | exact absurd rfl hwv
      | exact Or.inl (by omega)
      | exact Or.inr (Or.inl (by omega))
      | exact Or.inr (Or.inr (by omega))

/-- In a connected graph `G`, `x` and `y` form a universal line if and only if `x ≠ y` and
`{x, y}` is a maximal general position set of `G`. -/
theorem Connected.isUniversalLine_iff_isMaximalGeneralPositionSet_pair (hG : G.Connected)
    (x y : V) : G.IsUniversalLine x y ↔ x ≠ y ∧ G.IsMaximalGeneralPositionSet {x, y} := by
  rw [isUniversalLine_iff, isMaximalGeneralPositionSet_iff_not_insert]
  refine and_congr_right fun hxy ↦ ?_
  rw [Set.eq_univ_iff_forall]
  refine ⟨fun hall ↦ ⟨G.isGeneralPositionSet_pair x y, fun z hz hins ↦ ?_⟩,
    fun ⟨_, hno⟩ z ↦ ?_⟩
  · have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    have heq : insert z ({x, y} : Set V) = {x, y, z} := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [heq] at hins
    exact ((hG.mem_metricLine_iff_not_isGeneralPositionSet hxy hzx hzy).mp (hall z)) hins
  · by_cases hzx : z = x
    · rw [hzx]
      exact left_mem_metricLine_of_reachable (hG x y)
    · by_cases hzy : z = y
      · rw [hzy]
        exact right_mem_metricLine_of_reachable (hG x y)
      · have hz : z ∉ ({x, y} : Set V) := by simp [hzx, hzy]
        have heq : insert z ({x, y} : Set V) = {x, y, z} := by
          ext w
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have hnot : ¬ G.IsGeneralPositionSet {x, y, z} := by
          rw [← heq]
          exact hno z hz
        exact (hG.mem_metricLine_iff_not_isGeneralPositionSet hxy hzx hzy).mpr hnot

/-- For distinct vertices `x ≠ y` in a connected graph `G`, `G.IsUniversalLine x y` holds if and
only if `{x, y}` is a maximal general position set of `G`. -/
theorem Connected.isUniversalLine_iff_isMaximalGeneralPositionSet_of_ne (hG : G.Connected)
    {x y : V} (hxy : x ≠ y) :
    G.IsUniversalLine x y ↔ G.IsMaximalGeneralPositionSet {x, y} := by
  rw [hG.isUniversalLine_iff_isMaximalGeneralPositionSet_pair x y, and_iff_right hxy]

/-- If `x` and `y` form a universal line in `G`, then `{x, y}` is a maximal general position set
of `G`. -/
theorem IsUniversalLine.isMaximalGeneralPositionSet_pair {x y : V} (h : G.IsUniversalLine x y) :
    G.IsMaximalGeneralPositionSet {x, y} :=
  ((h.connected.isUniversalLine_iff_isMaximalGeneralPositionSet_pair x y).mp h).2

/-- Any finite graph admitting a universal line has lower general position number `2`. -/
theorem IsUniversalLine.lowerGeneralPositionNumber_eq_two [Finite V] {x y : V}
    (h : G.IsUniversalLine x y) : G.lowerGeneralPositionNumber = 2 := by
  have _ : Nontrivial V := ⟨⟨x, y, h.ne⟩⟩
  have hcard : 2 ≤ Nat.card V := Finite.one_lt_card
  have h2 : 2 ≤ G.lowerGeneralPositionNumber := G.two_le_lowerGeneralPositionNumber hcard
  have hle : G.lowerGeneralPositionNumber ≤ 2 := by
    simpa [Set.ncard_pair h.ne] using
      h.isMaximalGeneralPositionSet_pair.lowerGeneralPositionNumber_le
  omega

end MetricLineAndGeneralPosition

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- Positive universal line witness: the endpoints `0` and `3` form a universal line in
`pathGraph 4`. -/
theorem isUniversalLine_pathGraph_four : (pathGraph 4).IsUniversalLine 0 3 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  refine (hconn.isUniversalLine_iff_isMaximalGeneralPositionSet_of_ne (by decide)).mpr ?_
  refine isMaximalGeneralPositionSet_iff_not_insert.mpr
    ⟨(pathGraph 4).isGeneralPositionSet_pair 0 3, fun z hz hins ↦ ?_⟩
  have hle := hins.ncard_le_generalPositionNumber
  rw [generalPositionNumber_pathGraph_four, Set.ncard_insert_of_notMem hz,
    Set.ncard_pair (by decide : (0 : Fin 4) ≠ 3)] at hle
  omega

/-- Non-universal pair witness in a connected graph: `0` and `2` do not form a universal line in
`cycleGraph 5` (since `3 ∉ (cycleGraph 5).metricLine 0 2`). -/
theorem not_isUniversalLine_cycleGraph_five : ¬ (cycleGraph 5).IsUniversalLine 0 2 := by
  intro h
  have hmem : (3 : Fin 5) ∈ (cycleGraph 5).metricLine 0 2 :=
    (isUniversalLine_iff.mp h).2 ▸ Set.mem_univ 3
  have hd02 : (cycleGraph 5).dist 0 2 = 2 := by
    have hed : (cycleGraph 5).edist 0 2 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
    rw [dist, hed]; rfl
  have hd03 : (cycleGraph 5).dist 0 3 = 2 := by
    have hed : (cycleGraph 5).edist 0 3 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨4, by decide, by decide⟩⟩
    rw [dist, hed]; rfl
  have hd23 : (cycleGraph 5).dist 2 3 = 1 :=
    dist_eq_one_iff_adj.mpr (by decide)
  have hd32 : (cycleGraph 5).dist 3 2 = 1 := (dist_comm (u := 2) (v := 3)).symm.trans hd23
  have hd20 : (cycleGraph 5).dist 2 0 = 2 := (dist_comm (u := 0) (v := 2)).symm.trans hd02
  rcases (mem_metricLine_iff.mp hmem).2.2.2 with h1 | h2 | h3 <;> omega

/-- On the disconnected edgeless graph `⊥ : SimpleGraph (Fin 2)`, `{0, 1}` is a maximal general
position set. -/
theorem isMaximalGeneralPositionSet_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsMaximalGeneralPositionSet {0, 1} := by
  refine isMaximalGeneralPositionSet_iff_not_insert.mpr
    ⟨(⊥ : SimpleGraph (Fin 2)).isGeneralPositionSet_pair 0 1, fun z hz _ ↦ ?_⟩
  fin_cases z <;> simp at hz

/-- Connectedness sharpness witness: `0` and `1` do not form a universal line in
`⊥ : SimpleGraph (Fin 2)` even though `{0, 1}` is a maximal general position set (showing that
connectedness is sharp in `Connected.isUniversalLine_iff_isMaximalGeneralPositionSet_pair` and that
the reachability guard in `metricLine` is essential). -/
theorem not_isUniversalLine_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsUniversalLine 0 1 := by
  intro h
  have hreach : (⊥ : SimpleGraph (Fin 2)).Reachable 0 1 := h.connected 0 1
  exact edist_ne_top_iff_reachable.mpr hreach (edist_bot_of_ne (by decide : (0 : Fin 2) ≠ 1))

end ConcreteWitnesses

end SimpleGraph
