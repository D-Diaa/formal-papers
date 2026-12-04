module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.HalinGridStar
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.GridRouting
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

/-!
# Tile Frames, Concentric Rings, and Ray-Reversal Primitives

This module provides the geometric scaffolding shared by `GridTile` and `GridCliqueForcing`:

1. `SimpleGraph.TileStage`: the combinatorial interface of a single tile gadget in middle column
   `m` of a `(2 * m + 1) * W`-ray comb system, together with ray-reversal symmetries
   (`CombLayer.reverse` and `TileStage.reverse`).
2. `SimpleGraph.exists_nonPlanar_radius`: every connected, locally finite, vertex-transitive,
   non-Wagner-planar graph admits a uniform radius `R₀` such that every `R₀`-ball is
   non-Wagner-planar.
3. Walk-trimming, induced-subgraph connectivity, and `CombLayer.horizInterval` properties.
4. `SimpleGraph.exists_combLayer_chain`: constructs any finite chain of strictly ordered, pairwise
   vertex-disjoint `CombLayer`s avoiding a finite set `F` beyond cutoff `n₀`.
5. `SimpleGraph.tileRing` and the 5-line `U_F`-disjointness lemma for concentric tile frames.

## Main declarations

* `SimpleGraph.TileStage`, `SimpleGraph.CombLayer.reverse`, `SimpleGraph.TileStage.reverse`
* `SimpleGraph.exists_nonPlanar_radius`
* `SimpleGraph.exists_combLayer_chain`
* `SimpleGraph.tileRing`, `SimpleGraph.disjoint_tileInterior_of_mutual_inf`
-/

@[expose] public section

namespace SimpleGraph

universe u

section TileStageAndSymmetry

variable {V : Type u}

/-- Reverse index `i ↦ K - 1 - i` on `Fin K`. -/
def revFin {K : ℕ} (i : Fin K) : Fin K := ⟨K - 1 - i.1, by omega⟩

@[simp]
lemma revFin_val {K : ℕ} (i : Fin K) : (revFin i).1 = K - 1 - i.1 := rfl

@[simp]
lemma revFin_revFin {K : ℕ} (i : Fin K) : revFin (revFin i) = i := by
  ext; simp only [revFin_val]; omega

lemma revFin_injective {K : ℕ} : Function.Injective (@revFin K) :=
  Function.LeftInverse.injective revFin_revFin

/-- Reversed column-offset identity: reversing `colRay c o` in `Fin ((2 * m + 1) * W)` yields
`colRay (2 * m - c) (W - 1 - o)`. -/
lemma revFin_colRay {m W : ℕ} {c o : ℕ} (hc : c < 2 * m + 1) (ho : o < W) :
    revFin (colRay (m := m) c hc o ho) =
      colRay (m := m) (2 * m - c) (by omega) (W - 1 - o) (by omega) := by
  ext
  change (2 * m + 1) * W - 1 - (c * W + o) = (2 * m - c) * W + (W - 1 - o)
  have hmul : (2 * m - c) * W + c * W = 2 * m * W := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h1 : (2 * m + 1) * W = 2 * m * W + W := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Reversed ray family `i ↦ R (revFin i)`. -/
def revRays {G : SimpleGraph V} {K : ℕ} (R : Fin K → G.Ray) : Fin K → G.Ray :=
  fun i ↦ R (revFin i)

@[simp]
lemma revRays_apply {G : SimpleGraph V} {K : ℕ} (R : Fin K → G.Ray) (i : Fin K) :
    revRays R i = R (revFin i) := rfl

lemma revRays_pairwise_disj {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1))) :
    Pairwise (fun i j ↦ Disjoint (Set.range (revRays R i).1) (Set.range (revRays R j).1)) :=
  fun _ _ hij ↦ hR fun h ↦ hij (revFin_injective h)

/-- Reverse a `CombLayer G R` into a `CombLayer G (revRays R)` with identical `lo`, `hi`, and
`verts`. -/
def CombLayer.reverse {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) : CombLayer G (revRays R) where
  lo := L.lo
  hi := L.hi
  lo_le_hi := L.lo_le_hi
  node c := L.node (revFin c)
  node_fin c := L.node_fin (revFin c)
  node_conn c := L.node_conn (revFin c)
  raySeg_sub_node c := L.raySeg_sub_node (revFin c)
  node_disj_other_ray c₁ c₂ hne := L.node_disj_other_ray _ _ (fun h ↦ hne (revFin_injective h))
  node_inter_own_ray c n hn := L.node_inter_own_ray (revFin c) n hn
  node_pairwise_disj _ _ hne := L.node_pairwise_disj (fun h ↦ hne (revFin_injective h))
  bStart c hc := L.bEnd ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
  bEnd c hc := L.bStart ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
  bStart_mem c hc := by
    have hidx :
        (⟨(⟨K - 2 - c.1, by omega⟩ : Fin K).1 + 1, by dsimp; omega⟩ : Fin K) = revFin c := by
      ext; dsimp [revFin]; omega
    rw [← hidx]
    exact L.bEnd_mem ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
  bEnd_mem c hc := by
    have hidx : (⟨K - 2 - c.1, by omega⟩ : Fin K) = revFin ⟨c.1 + 1, hc⟩ := by
      ext; dsimp [revFin]; omega
    rw [← hidx]
    exact L.bStart_mem ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
  bridge c hc := (L.bridge ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)).reverse
  bridge_isPath c hc := (L.bridge_isPath ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)).reverse
  bridge_int_disj_node c hc c' v hv hne1 hne2 := by
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact L.bridge_int_disj_node ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
      (revFin c') v hv hne2 hne1
  bridge_int_disj_ray c hc c' v hv hne1 hne2 := by
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact L.bridge_int_disj_ray ⟨K - 2 - c.1, by omega⟩ (by dsimp; omega)
      (revFin c') v hv hne2 hne1
  bridge_int_pairwise_disj c₁ hc₁ c₂ hc₂ hne v hv₁ hv₂ := by
    rw [Walk.support_reverse, List.mem_reverse] at hv₁ hv₂
    have hne' : (⟨K - 2 - c₁.1, by omega⟩ : Fin K) ≠ ⟨K - 2 - c₂.1, by omega⟩ := by
      intro h
      have hv_eq : K - 2 - c₁.1 = K - 2 - c₂.1 := congrArg Fin.val h
      exact hne (Fin.ext (by omega))
    obtain ⟨h1, h2⟩ := L.bridge_int_pairwise_disj _ (by dsimp; omega) _ (by dsimp; omega)
      hne' v hv₁ hv₂
    exact ⟨h1.symm, h2.symm⟩

@[simp]
lemma CombLayer.reverse_lo {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray} (L : CombLayer G R) :
    L.reverse.lo = L.lo := rfl

@[simp]
lemma CombLayer.reverse_hi {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray} (L : CombLayer G R) :
    L.reverse.hi = L.hi := rfl

lemma CombLayer.reverse_verts {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray} (L : CombLayer G R) :
    L.reverse.verts = L.verts := by
  ext v
  simp only [CombLayer.verts_def, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    CombLayer.reverse]
  constructor
  · rintro (⟨c, hc⟩ | ⟨c, hc, hv⟩)
    · exact .inl ⟨revFin c, hc⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hv
      exact .inr ⟨⟨K - 2 - c.1, by omega⟩, by dsimp; omega, hv⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc, hv⟩)
    · refine .inl ⟨revFin c, ?_⟩
      simpa [revFin_revFin] using hc
    · refine .inr ⟨⟨K - 2 - c.1, by omega⟩, by dsimp; omega, ?_⟩
      rw [Walk.support_reverse, List.mem_reverse]
      have hsupp : ∀ (a b : Fin K) (ha : a.1 + 1 < K) (hb : b.1 + 1 < K),
          a = b → (L.bridge a ha).support = (L.bridge b hb).support := by
        rintro a _ ha hb rfl; rfl
      rw [hsupp _ c _ hc (Fin.ext (by dsimp; omega))]
      exact hv

/-- Entry ray of Track A in a `TileStage`: enters on `(m, oEast)` for a left jump (`c < m`), and
on `(m, oWest)` for a local cross (`none`) or right jump (`m < c`). -/
def tileEntryRay {m W : ℕ} (oWest oEast : Fin W)
    (exitSpec : Option (Fin (2 * m + 1) × Fin W)) : Fin ((2 * m + 1) * W) :=
  match exitSpec with
  | some (c, _) =>
    if c.1 < m then colRay (m := m) m (by omega) oEast.1 oEast.2
    else colRay (m := m) m (by omega) oWest.1 oWest.2
  | none => colRay (m := m) m (by omega) oWest.1 oWest.2

/-- Exit ray of Track A in a `TileStage`: exits on `(m, oEast)` for a local cross (`none`), and on
`(c, o)` for a column jump (`some (c, o)`). -/
def tileExitRay {m W : ℕ} (oEast : Fin W)
    (exitSpec : Option (Fin (2 * m + 1) × Fin W)) : Fin ((2 * m + 1) * W) :=
  match exitSpec with
  | some (c, o) => colRay (m := m) c.1 c.2 o.1 o.2
  | none => colRay (m := m) m (by omega) oEast.1 oEast.2

@[simp]
lemma tileEntryRay_none {m W : ℕ} (oWest oEast : Fin W) :
    tileEntryRay (m := m) oWest oEast none = colRay (m := m) m (by omega) oWest.1 oWest.2 := rfl

@[simp]
lemma tileExitRay_none {m W : ℕ} (oEast : Fin W) :
    tileExitRay (m := m) oEast none = colRay (m := m) m (by omega) oEast.1 oEast.2 := rfl

@[simp]
lemma tileExitRay_some {m W : ℕ} (oEast : Fin W) (c : Fin (2 * m + 1)) (o : Fin W) :
    tileExitRay (m := m) oEast (some (c, o)) = colRay (m := m) c.1 c.2 o.1 o.2 := rfl

/-- The combinatorial output of a single tile stage in middle column `m` beyond ray cutoff `n₀`
and avoiding finite barrier `F`. -/
structure TileStage (G : SimpleGraph V) {m W : ℕ}
    (R : Fin ((2 * m + 1) * W) → G.Ray)
    (oWest oMid oEast : Fin W) (F : Set V) (n₀ : ℕ) where
  /-- Upper ray index bound reached at the exit of this tile stage. -/
  hi : ℕ
  /-- Strictly progresses beyond `n₀`. -/
  n₀_lt_hi : n₀ < hi
  /-- `none` for local cross exiting on `(m, oEast)`; `some (c, o)` with `c ≠ m` for a jump. -/
  exitSpec : Option (Fin (2 * m + 1) × Fin W)
  /-- Any column jump lands in a column strictly different from `m`. -/
  exitCol_ne : ∀ c o, exitSpec = some (c, o) → c.1 ≠ m
  /-- Finite connected vertex set of Track A. -/
  trackA : Set V
  /-- Finite connected vertex set of Track B. -/
  trackB : Set V
  /-- `trackA` is finite. -/
  trackA_fin : trackA.Finite
  /-- `trackB` is finite. -/
  trackB_fin : trackB.Finite
  /-- `trackA` induces a connected subgraph. -/
  trackA_conn : (G.induce trackA).Connected
  /-- `trackB` induces a connected subgraph. -/
  trackB_conn : (G.induce trackB).Connected
  /-- Track A and Track B are vertex-disjoint. -/
  disjoint_AB : Disjoint trackA trackB
  /-- Track A and Track B are joined by an edge in `G`. -/
  adj_AB : ∃ a ∈ trackA, ∃ b ∈ trackB, G.Adj a b
  /-- Track A contains its entry vertex at index `n₀ + 1`. -/
  startA_mem : (R (tileEntryRay oWest oEast exitSpec)).1 (n₀ + 1) ∈ trackA
  /-- Track B contains its entry vertex on `(m, oMid)` at index `n₀ + 1`. -/
  startB_mem : (R (colRay (m := m) m (by omega) oMid.1 oMid.2)).1 (n₀ + 1) ∈ trackB
  /-- Track A contains its exit vertex at index `hi`. -/
  endA_mem : (R (tileExitRay oEast exitSpec)).1 hi ∈ trackA
  /-- Track B contains its exit vertex on `(m, oMid)` at index `hi`. -/
  endB_mem : (R (colRay (m := m) m (by omega) oMid.1 oMid.2)).1 hi ∈ trackB
  /-- Track A avoids `F`. -/
  trackA_disj_F : Disjoint trackA F
  /-- Track B avoids `F`. -/
  trackB_disj_F : Disjoint trackB F
  /-- Track A avoids all rays in columns outside `{m, exitCol}`. -/
  trackA_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin W),
    c.1 ≠ m → (∀ o', exitSpec ≠ some (c, o')) →
    Disjoint trackA (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1)
  /-- Track B avoids all rays in columns other than `m`. -/
  trackB_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin W),
    c.1 ≠ m →
    Disjoint trackB (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1)
  /-- Every ray vertex belonging to `trackA ∪ trackB` has ray index at most `hi`. -/
  ray_le_hi : ∀ i n, (R i).1 n ∈ trackA ∪ trackB → n ≤ hi

/-- Mirror a left-jumping `TileStage` (`exitSpec = some (c, o)` with `c < m`) across the reversed
ray family `revRays R` when `oWest, oMid, oEast` are symmetric (`W - 1 - oWest = oEast`,
`W - 1 - oMid = oMid`), giving a right-jumping `TileStage` at `(2 * m - c, W - 1 - o)`. -/
def TileStage.reverseLeftJump {G : SimpleGraph V} {m W : ℕ}
    {R : Fin ((2 * m + 1) * W) → G.Ray}
    {oWest oMid oEast : Fin W} {F : Set V} {n₀ : ℕ}
    (hWE : W - 1 - oWest.1 = oEast.1) (hM : W - 1 - oMid.1 = oMid.1)
    (T : TileStage G R oWest oMid oEast F n₀)
    {c : Fin (2 * m + 1)} {o : Fin W} (hspec : T.exitSpec = some (c, o)) (hc : c.1 < m) :
    TileStage G (revRays R) oWest oMid oEast F n₀ where
  hi := T.hi
  n₀_lt_hi := T.n₀_lt_hi
  exitSpec := some (⟨2 * m - c.1, by omega⟩, ⟨W - 1 - o.1, by omega⟩)
  exitCol_ne c' o' h := by
    have hc' : c' = ⟨2 * m - c.1, by omega⟩ := (congrArg Prod.fst (Option.some.inj h)).symm
    subst hc'; dsimp; omega
  trackA := T.trackA
  trackB := T.trackB
  trackA_fin := T.trackA_fin
  trackB_fin := T.trackB_fin
  trackA_conn := T.trackA_conn
  trackB_conn := T.trackB_conn
  disjoint_AB := T.disjoint_AB
  adj_AB := T.adj_AB
  startA_mem := by
    have hnotlt : ¬ (2 * m - c.1 < m) := by omega
    have hrev : revFin (tileEntryRay oWest oEast
        (some (⟨2 * m - c.1, by omega⟩, ⟨W - 1 - o.1, by omega⟩))) =
        tileEntryRay oWest oEast T.exitSpec := by
      rw [hspec]
      dsimp only [tileEntryRay]
      rw [ite_eq_right hnotlt, ite_eq_left hc, revFin_colRay]
      ext; change (2 * m - m) * W + (W - 1 - oWest.1) = m * W + oEast.1
      have hm_eq : 2 * m - m = m := by omega
      rw [hm_eq, hWE]
    rw [revRays_apply, hrev]
    exact T.startA_mem
  startB_mem := by
    have hrev : revFin (colRay (m := m) m (by omega) oMid.1 oMid.2) =
        colRay (m := m) m (by omega) oMid.1 oMid.2 := by
      rw [revFin_colRay]
      ext; change (2 * m - m) * W + (W - 1 - oMid.1) = m * W + oMid.1
      have hm_eq : 2 * m - m = m := by omega
      rw [hm_eq, hM]
    rw [revRays_apply, hrev]
    exact T.startB_mem
  endA_mem := by
    have hrev : revFin (tileExitRay oEast
        (some (⟨2 * m - c.1, by omega⟩, ⟨W - 1 - o.1, by omega⟩))) =
        tileExitRay oEast T.exitSpec := by
      rw [hspec, tileExitRay_some, tileExitRay_some, revFin_colRay]
      ext
      change (2 * m - (2 * m - c.1)) * W + (W - 1 - (W - 1 - o.1)) = c.1 * W + o.1
      have h1 : 2 * m - (2 * m - c.1) = c.1 := by omega
      have h2 : W - 1 - (W - 1 - o.1) = o.1 := by omega
      rw [h1, h2]
    rw [revRays_apply, hrev]
    exact T.endA_mem
  endB_mem := by
    have hrev : revFin (colRay (m := m) m (by omega) oMid.1 oMid.2) =
        colRay (m := m) m (by omega) oMid.1 oMid.2 := by
      rw [revFin_colRay]
      ext; change (2 * m - m) * W + (W - 1 - oMid.1) = m * W + oMid.1
      have hm_eq : 2 * m - m = m := by omega
      rw [hm_eq, hM]
    rw [revRays_apply, hrev]
    exact T.endB_mem
  trackA_disj_F := T.trackA_disj_F
  trackB_disj_F := T.trackB_disj_F
  trackA_disj_otherCol c' o' hc' hne := by
    rw [revRays_apply, revFin_colRay]
    refine T.trackA_disj_otherCol ⟨2 * m - c'.1, by omega⟩ ⟨W - 1 - o'.1, by omega⟩
      (by dsimp; omega) (fun o'' heq ↦ ?_)
    rw [hspec] at heq
    have hc_eq : c.1 = 2 * m - c'.1 := by
      have := congrArg (fun p ↦ p.1.1) (Option.some.inj heq)
      simpa using this
    have hc'_lt : c'.1 < 2 * m + 1 := c'.2
    have hc'_eq : c' = ⟨2 * m - c.1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hne ⟨W - 1 - o.1, by omega⟩ (congrArg some (Prod.ext hc'_eq.symm rfl))
  trackB_disj_otherCol c' o' hc' := by
    rw [revRays_apply, revFin_colRay]
    exact T.trackB_disj_otherCol ⟨2 * m - c'.1, by omega⟩ ⟨W - 1 - o'.1, by omega⟩
      (by dsimp; omega)
  ray_le_hi i n h := T.ray_le_hi (revFin i) n h

end TileStageAndSymmetry

/-! ### 2. Uniform Non-Planarity Radius -/

section NonPlanarRadius

variable {V : Type u}

/-- Any minor `H ≼ G` of a finite graph `H` is already a minor of a finite induced subgraph of
`G`. -/
private lemma exists_finite_induce_isMinor {W : Type*} [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} (hmin : IsMinor H G) :
    ∃ F : Set V, F.Finite ∧ IsMinor H (G.induce F) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨φ, hne, hconn, hdisj, hadj⟩ := hmin
  choose base hbase using hne
  have hedge : ∀ p : {p : W × W // H.Adj p.1 p.2},
      ∃ uv : V × V, uv.1 ∈ φ p.1.1 ∧ uv.2 ∈ φ p.1.2 ∧ G.Adj uv.1 uv.2 := fun p ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := hadj p.2
    exact ⟨(u, v), hu, hv, huv⟩
  choose endpt hendpt using hedge
  let pins (w : W) : Finset V :=
    ({base w} : Finset V) ∪
      (Finset.univ.attach.filter (fun p : {p : W × W // p ∈ (Finset.univ : Finset (W × W))} ↦
        H.Adj p.1.1 p.1.2 ∧ (p.1.1 = w ∨ p.1.2 = w))).biUnion fun p ↦
          if h : H.Adj p.1.1 p.1.2 then
            if p.1.1 = w then {(endpt ⟨p.1, h⟩).1} else {(endpt ⟨p.1, h⟩).2}
          else ∅
  have hpins_sub : ∀ w : W, (pins w : Set V) ⊆ φ w := by
    intro w x hx
    simp only [pins, Finset.coe_union, Finset.coe_singleton, Finset.coe_biUnion,
      Finset.mem_coe, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hx
    rcases hx with rfl | ⟨p, hp, hx'⟩
    · exact hbase w
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hp
      rw [dite_eq_left hp.1] at hx'
      split_ifs at hx' with h1
      · simp only [Finset.mem_singleton] at hx'
        subst hx'; subst h1; exact (hendpt ⟨p.1, hp.1⟩).1
      · simp only [Finset.mem_singleton] at hx'
        have h2 : p.1.2 = w := hp.2.resolve_left h1
        subst hx'; subst h2; exact (hendpt ⟨p.1, hp.1⟩).2.1
  have hwalk : ∀ (w : W) (x : {x : V // x ∈ pins w}),
      (G.induce (φ w)).Walk ⟨base w, hbase w⟩ ⟨x.1, hpins_sub w x.2⟩ := fun w x ↦
    Classical.choice ((hconn w).preconnected ⟨base w, hbase w⟩ ⟨x.1, hpins_sub w x.2⟩)
  let ψ (w : W) : Set V :=
    ⋃ x : {x : V // x ∈ pins w}, {v | ∃ h : v ∈ φ w, (⟨v, h⟩ : φ w) ∈ (hwalk w x).support}
  have hψ_sub : ∀ w : W, ψ w ⊆ φ w := by
    intro w v hv
    simp only [ψ, Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨_, h, _⟩ := hv
    exact h
  have hψ_fin : ∀ w : W, (ψ w).Finite := fun w ↦ by
    refine Set.finite_iUnion fun x ↦ ?_
    refine ((hwalk w x).support.finite_toSet.image Subtype.val).subset ?_
    rintro v ⟨hv, hmem⟩
    exact ⟨⟨v, hv⟩, hmem, rfl⟩
  have hpins_sub_ψ : ∀ w : W, (pins w : Set V) ⊆ ψ w := by
    intro w x hx
    simp only [ψ, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨⟨x, hx⟩, hpins_sub w hx, Walk.end_mem_support _⟩
  have hbase_mem_ψ : ∀ w : W, base w ∈ ψ w := fun w ↦
    hpins_sub_ψ w (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hψ_conn : ∀ w : W, (G.induce (ψ w)).Connected := by
    intro w
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨base w, hbase_mem_ψ w⟩⟩⟩
    have hto_base : ∀ v : ψ w, (G.induce (ψ w)).Reachable ⟨base w, hbase_mem_ψ w⟩ v := by
      rintro ⟨v, hv⟩
      simp only [ψ, Set.mem_iUnion, Set.mem_ofPred_eq] at hv
      obtain ⟨x, hvφ, hv_supp⟩ := hv
      have hsub_walk : ∀ z ∈ (hwalk w x).support, z.1 ∈ ψ w := fun z hz ↦ by
        simp only [ψ, Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨x, z.2, hz⟩
      have hreach_supp : ∀ {c d : φ w} (p : (G.induce (φ w)).Walk c d)
          (hall : ∀ z ∈ p.support, z.1 ∈ ψ w) (hc : c.1 ∈ ψ w) (z : φ w) (hz : z ∈ p.support),
            (G.induce (ψ w)).Reachable ⟨c.1, hc⟩ ⟨z.1, hall z hz⟩ := by
        intro c d p
        induction p with
        | nil =>
          intro _ hc z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz; rfl
        | @cons c e d hce tail ih =>
          intro hall hc z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · rfl
          · have he : e.1 ∈ ψ w := hall e (by simp)
            have hce' : (G.induce (ψ w)).Adj ⟨c.1, hc⟩ ⟨e.1, he⟩ := hce
            exact (Adj.reachable hce').trans
              (ih (fun y hy ↦ hall y (by simp [hy])) he z hz')
      exact hreach_supp (hwalk w x) hsub_walk (hbase_mem_ψ w) ⟨v, hvφ⟩ hv_supp
    exact (hto_base a).symm.trans (hto_base b)
  let F : Set V := ⋃ w : W, ψ w
  have hF_fin : F.Finite := Set.finite_iUnion hψ_fin
  have hψ_sub_F : ∀ w : W, ψ w ⊆ F := fun w ↦ Set.subset_iUnion ψ w
  refine ⟨F, hF_fin, fun w ↦ {x : F | x.1 ∈ ψ w}, fun w ↦ ⟨⟨base w, hψ_sub_F w (hbase_mem_ψ w)⟩,
    hbase_mem_ψ w⟩, fun w ↦ ?_, fun w₁ w₂ hne ↦ ?_, fun w₁ w₂ h12 ↦ ?_⟩
  · refine (connected_iff _).mpr ⟨fun a b ↦ ?_,
      ⟨⟨⟨base w, hψ_sub_F w (hbase_mem_ψ w)⟩, hbase_mem_ψ w⟩⟩⟩
    obtain ⟨p⟩ := (hψ_conn w).preconnected ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
    let hom : G.induce (ψ w) →g (G.induce F).induce {x : F | x.1 ∈ ψ w} :=
      { toFun := fun z ↦ ⟨⟨z.1, hψ_sub_F w z.2⟩, z.2⟩
        map_rel' := fun h ↦ h }
    exact ⟨p.map hom⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp (hdisj hne) (hψ_sub w₁ hx1) (hψ_sub w₂ hx2)
  · let p : {p : W × W // H.Adj p.1 p.2} := ⟨(w₁, w₂), h12⟩
    have hp1 : (endpt p).1 ∈ pins w₁ := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      refine ⟨⟨(w₁, w₂), Finset.mem_univ _⟩, ?_, ?_⟩
      · simp [h12]
      · simp only [h12, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]; rfl
    have hp2 : (endpt p).2 ∈ pins w₂ := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      refine ⟨⟨(w₁, w₂), Finset.mem_univ _⟩, ?_, ?_⟩
      · simp [h12]
      · have hne : w₁ ≠ w₂ := H.ne_of_adj h12
        simp only [h12, hne, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]; rfl
    exact ⟨⟨(endpt p).1, hψ_sub_F w₁ (hpins_sub_ψ w₁ hp1)⟩, hpins_sub_ψ w₁ hp1,
      ⟨(endpt p).2, hψ_sub_F w₂ (hpins_sub_ψ w₂ hp2)⟩, hpins_sub_ψ w₂ hp2, (hendpt p).2.2⟩

/-- An injective graph homomorphism witnesses a minor relation via singleton branch sets. -/
private lemma isMinor_of_hom_injective {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (f : G₁ →g G₂) (hf : Function.Injective f) : IsMinor G₁ G₂ := by
  refine ⟨fun a ↦ {f a}, fun a ↦ ⟨f a, rfl⟩, fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_,
    fun _ _ h ↦ ⟨_, rfl, _, rfl, f.map_rel h⟩⟩
  · refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨f a, rfl⟩⟩⟩
    have hxy : x = y := Subtype.ext (x.2.trans y.2.symm)
    subst hxy; rfl
  · exact Set.disjoint_singleton.mpr (fun h ↦ hne (hf h))

/-- In a connected, vertex-transitive, non-Wagner-planar graph, there exists a uniform radius `R₀`
such that every `R₀`-ball induces a non-Wagner-planar subgraph. -/
theorem exists_nonPlanar_radius (G : SimpleGraph V) (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (hnp : ¬ G.IsWagnerPlanar) :
    ∃ R₀ : ℕ, ∀ v : V, ¬ (G.induce (G.graphBall v R₀)).IsWagnerPlanar := by
  classical
  have hfin_np : ∃ F : Set V, F.Finite ∧ ¬ (G.induce F).IsWagnerPlanar := by
    by_cases h5 : IsMinor (completeGraph (Fin 5)) G
    · obtain ⟨F, hF, hmin⟩ := exists_finite_induce_isMinor h5
      exact ⟨F, hF, fun hwp ↦ hwp.1 hmin⟩
    · have h33 : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
        by_contra hnot
        exact hnp ⟨h5, hnot⟩
      obtain ⟨F, hF, hmin⟩ := exists_finite_induce_isMinor h33
      exact ⟨F, hF, fun hwp ↦ hwp.2 hmin⟩
  obtain ⟨F, hF_fin, hF_np⟩ := hfin_np
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨R₀, hF_sub⟩ := exists_subset_graphBall_of_finite hconn v₀ hF_fin
  refine ⟨R₀, fun v hwp_v ↦ ?_⟩
  obtain ⟨e, he⟩ := hvt v₀ v
  have hball_iso : G.induce (G.graphBall v₀ R₀) ≃g G.induce (G.graphBall v R₀) :=
    { toFun := fun x ↦ ⟨e x.1, by
        obtain ⟨p, hp⟩ := (mem_graphBall_iff).mp x.2
        rw [mem_graphBall_iff, ← he]
        exact ⟨p.map e.toHom, by simpa using hp⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨p, hp⟩ := (mem_graphBall_iff).mp y.2
        rw [mem_graphBall_iff]
        have hsymm : e.symm v = v₀ := by rw [← he]; simp
        rw [← hsymm]
        exact ⟨p.map e.symm.toHom, by simpa using hp⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ e.map_rel_iff }
  have hmin_v₀ : IsMinor (G.induce F) (G.induce (G.graphBall v₀ R₀)) :=
    isMinor_of_hom_injective (G.induceHomOfLE hF_sub).toHom (G.induceHomOfLE hF_sub).injective
  have hmin_v : IsMinor (G.induce (G.graphBall v₀ R₀)) (G.induce (G.graphBall v R₀)) :=
    isMinor_of_hom_injective hball_iso.toHom hball_iso.injective
  have hmin : IsMinor (G.induce F) (G.induce (G.graphBall v R₀)) := hmin_v₀.trans hmin_v
  exact hF_np ⟨fun hk5 ↦ hwp_v.1 (hk5.trans hmin), fun hk33 ↦ hwp_v.2 (hk33.trans hmin)⟩

end NonPlanarRadius

/-! ### 3. Connectivity, Walk Trimming, and `CombLayer` Helpers -/

section WalkAndCombHelpers

variable {V : Type u}

/-- Union of two connected induced subgraphs with nonempty intersection is connected. -/
theorem connected_induce_union_of_inter {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    (hinter : (S₁ ∩ S₂).Nonempty) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  obtain ⟨u, hu₁, hu₂⟩ := hinter
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_left).toHom
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_right).toHom
  have hreach_u : ∀ x : (S₁ ∪ S₂ : Set V), (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu₁⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact (h₁.preconnected ⟨u, hu₁⟩ ⟨x, hx⟩).map ι₁
    · exact (h₂.preconnected ⟨u, hu₂⟩ ⟨x, hx⟩).map ι₂
  refine (connected_iff _).mpr
    ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y), ⟨⟨u, .inl hu₁⟩⟩⟩

/-- Union of two connected induced subgraphs joined by an edge is connected. -/
theorem connected_induce_union_of_adj' {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u v : V} (hu : u ∈ S₁) (hv : v ∈ S₂) (huv : G.Adj u v) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_left).toHom
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_right).toHom
  have hedge : (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ ⟨v, .inr hv⟩ := Adj.reachable huv
  have hreach_u : ∀ x : (S₁ ∪ S₂ : Set V), (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact (h₁.preconnected ⟨u, hu⟩ ⟨x, hx⟩).map ι₁
    · exact hedge.trans ((h₂.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map ι₂)
  refine (connected_iff _).mpr
    ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y), ⟨⟨u, .inl hu⟩⟩⟩

/-- Any walk induces a connected subgraph on its support. -/
theorem connected_induce_walk_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    (G.induce {v | v ∈ p.support}).Connected := by
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨a, p.start_mem_support⟩⟩⟩
  have hreach_from : ∀ {c d : V} (q : G.Walk c d) (z : V) (hz : z ∈ q.support),
      (G.induce {v | v ∈ q.support}).Reachable ⟨c, q.start_mem_support⟩ ⟨z, hz⟩ := by
    intro c d q
    induction q with
    | nil =>
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz; rfl
    | @cons c e d hce tail ih =>
      intro z hz
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · rfl
      · have hsub : {v | v ∈ tail.support} ⊆ {v | v ∈ (Walk.cons hce tail).support} :=
          fun v hv ↦ by
            simp only [Set.mem_ofPred_eq, Walk.support_cons, List.mem_cons]
            exact .inr hv
        have hce' : (G.induce {v | v ∈ (Walk.cons hce tail).support}).Adj
            ⟨c, by simp⟩ ⟨e, by simp⟩ := hce
        exact (Adj.reachable hce').trans ((ih z hz').map (G.induceHomOfLE hsub).toHom)
  exact (hreach_from p x.1 x.2).symm.trans (hreach_from p y.1 y.2)

/-- Trim a walk `p : G.Walk a b` (with `b ∈ T`) to a simple path `q : G.Walk a w` ending at its
first hit `w ∈ T`, with all strictly earlier vertices outside `T`. -/
theorem walk_prefix_first_hit {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (T : Set V) (hb : b ∈ T) :
    ∃ (w : V) (q : G.Walk a w), w ∈ T ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ≠ w → z ∉ T) := by
  classical
  have hex : ∃ (w : V) (q : G.Walk a w), w ∈ T ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧
      (∀ z ∈ q.support, z ≠ w → z ∉ T) := by
    induction p with
    | nil =>
      exact ⟨_, .nil, hb, fun _ h ↦ h, fun z hz hne ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact (hne hz).elim⟩
    | @cons a x b hax tail ih =>
      by_cases haT : a ∈ T
      · exact ⟨a, .nil, haT, fun z hz ↦ by
          simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp,
          fun z hz hne ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at hz; exact (hne hz).elim⟩
      · obtain ⟨w, q', hwT, hq'_sub, hq'_avoid⟩ := ih hb
        refine ⟨w, .cons hax q', hwT, fun z hz ↦ ?_, fun z hz hne ↦ ?_⟩
        · simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · simp
          · exact List.mem_cons_of_mem a (hq'_sub z hz')
        · simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact haT
          · exact hq'_avoid z hz' hne
  obtain ⟨w, q, hwT, hq_sub, hq_avoid⟩ := hex
  exact ⟨w, q.bypass, hwT, q.bypass_isPath,
    fun z hz ↦ hq_sub z (Walk.support_bypass_subset_support q hz),
    fun z hz hne ↦ hq_avoid z (Walk.support_bypass_subset_support q hz) hne⟩

/-- Trim a walk `p : G.Walk a b` with `a ∉ T` and `b ∈ T` to a simple path `q : G.Walk a x`
completely avoiding `T` whose endpoint `x` is adjacent to some `w ∈ T ∩ p.support`. -/
theorem walk_prefix_before_hit {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (T : Set V) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ (x w : V) (q : G.Walk a x), w ∈ T ∧ w ∈ p.support ∧ G.Adj x w ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∉ T) := by
  classical
  obtain ⟨w, q, hwT, hq_path, hq_sub, hq_avoid⟩ := walk_prefix_first_hit p T hb
  have hne : a ≠ w := fun h ↦ ha (h ▸ hwT)
  cases hqr : q.reverse with
  | nil =>
    have : q.length = 0 := by
      have := congrArg Walk.length hqr
      simpa using this
    cases q with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at this
  | @cons _ x _ hwx tail =>
    have htail_sub : ∀ z ∈ tail.reverse.support, z ∈ q.support := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hmem : z ∈ q.reverse.support := by rw [hqr]; simp [hz]
      rwa [Walk.support_reverse, List.mem_reverse] at hmem
    have htail_ne_w : ∀ z ∈ tail.reverse.support, z ≠ w := fun z hz hzw ↦ by
      subst hzw
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hnodup : (Walk.cons hwx tail).support.Nodup := by
        rw [← hqr]; exact hq_path.reverse.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnodup
      exact hnodup.1 hz
    refine ⟨x, w, tail.reverse, hwT, hq_sub w q.end_mem_support, hwx.symm, ?_,
      fun z hz ↦ hq_sub z (htail_sub z hz),
      fun z hz ↦ hq_avoid z (htail_sub z hz) (htail_ne_w z hz)⟩
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_reverse, List.nodup_reverse]
    have hnodup : (Walk.cons hwx tail).support.Nodup := by
      rw [← hqr]; exact hq_path.reverse.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.2

/-- Every `CombLayer.horizInterval` is finite. -/
theorem CombLayer.horizInterval_finite {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) (i j : Fin K) : (L.horizInterval i j).Finite := by
  refine (Set.finite_iUnion fun c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 ≤ j.1} ↦ L.node_fin c.1).union
    (Set.finite_iUnion fun c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 < j.1} ↦
      (L.bridge c.1 (Nat.lt_of_le_of_lt c.2.2 j.2)).support.finite_toSet)

/-- Every `CombLayer.horizInterval` is contained in `L.verts`. -/
theorem CombLayer.horizInterval_subset_verts {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) (i j : Fin K) : L.horizInterval i j ⊆ L.verts := by
  rintro v (hv | hv)
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    exact .inl (Set.mem_iUnion.mpr ⟨c.1, hc⟩)
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc⟩ := hv
    exact .inr (Set.mem_iUnion.mpr ⟨c.1, Set.mem_iUnion.mpr ⟨Nat.lt_of_le_of_lt c.2.2 j.2, hc⟩⟩)

/-- Every `CombLayer.horizInterval i j` with `i ≤ j` induces a connected subgraph. -/
theorem CombLayer.horizInterval_connected {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i j : Fin K} (hij : i.1 ≤ j.1) :
    (G.induce (L.horizInterval i j)).Connected := by
  have hmem_node : ∀ (c : Fin K) (hc : i.1 ≤ c.1 ∧ c.1 ≤ j.1), L.node c ⊆ L.horizInterval i j :=
    fun c hc v hv ↦ .inl (Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hv⟩)
  have hu₀ : (R i).1 L.lo ∈ L.horizInterval i j :=
    hmem_node i ⟨le_rfl, hij⟩ (L.raySeg_sub_node i ⟨L.lo, le_rfl, L.lo_le_hi, rfl⟩)
  have hreach_node : ∀ (c : Fin K) (hc : i.1 ≤ c.1 ∧ c.1 ≤ j.1) (v : V) (hv : v ∈ L.node c),
      (G.induce (L.horizInterval i j)).Reachable ⟨(R i).1 L.lo, hu₀⟩
        ⟨v, hmem_node c hc hv⟩ := by
    intro c hc v hv
    obtain ⟨p, -, hp_sub⟩ := L.exists_horizPath hc.1
      (L.raySeg_sub_node i ⟨L.lo, le_rfl, L.lo_le_hi, rfl⟩) hv
    have hp_sub' : ∀ w ∈ p.support, w ∈ L.horizInterval i j := fun w hw ↦ by
      rcases hp_sub w hw with hw' | hw'
      · simp only [Set.mem_iUnion] at hw'
        obtain ⟨d, hd⟩ := hw'
        exact .inl (Set.mem_iUnion.mpr ⟨⟨d.1, d.2.1, d.2.2.trans hc.2⟩, hd⟩)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hw'
        obtain ⟨d, hd⟩ := hw'
        exact .inr (Set.mem_iUnion.mpr ⟨⟨d.1, d.2.1, lt_of_lt_of_le d.2.2 hc.2⟩, hd⟩)
    exact ⟨p.induce (L.horizInterval i j) hp_sub'⟩
  have hreach_all : ∀ x : L.horizInterval i j,
      (G.induce (L.horizInterval i j)).Reachable ⟨(R i).1 L.lo, hu₀⟩ x := by
    rintro ⟨v, hv | hv⟩
    · simp only [Set.mem_iUnion] at hv
      obtain ⟨c, hc⟩ := hv
      exact hreach_node c.1 c.2 v hc
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
      obtain ⟨c, hc⟩ := hv
      have hstart_reach := hreach_node c.1 ⟨c.2.1, le_of_lt c.2.2⟩
        (L.bStart c.1 (Nat.lt_of_le_of_lt c.2.2 j.2))
        (L.bStart_mem c.1 (Nat.lt_of_le_of_lt c.2.2 j.2))
      have hb_sub : {w | w ∈ (L.bridge c.1 (Nat.lt_of_le_of_lt c.2.2 j.2)).support} ⊆
          L.horizInterval i j := fun w hw ↦ .inr (Set.mem_iUnion.mpr ⟨c, hw⟩)
      have hb_conn := connected_induce_walk_support (L.bridge c.1 (Nat.lt_of_le_of_lt c.2.2 j.2))
      have hb_reach := (hb_conn.preconnected ⟨_, Walk.start_mem_support _⟩ ⟨v, hc⟩).map
        (G.induceHomOfLE hb_sub).toHom
      exact hstart_reach.trans hb_reach
  refine (connected_iff _).mpr ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y),
    ⟨⟨(R i).1 L.lo, hu₀⟩⟩⟩

/-- Any ray vertex lying in `L.horizInterval i j` belongs to a ray `k ∈ [i, j]` at an index
`n ∈ [L.lo, L.hi]`. -/
theorem CombLayer.horizInterval_inter_ray {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i j k : Fin K} {n : ℕ}
    (hmem : (R k).1 n ∈ L.horizInterval i j) :
    i.1 ≤ k.1 ∧ k.1 ≤ j.1 ∧ L.lo ≤ n ∧ n ≤ L.hi := by
  rcases hmem with hv | hv
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    have hck : c.1 = k := by
      by_contra hne
      exact Set.disjoint_left.mp (L.node_disj_other_ray c.1 k hne) hc ⟨n, rfl⟩
    subst hck
    exact ⟨c.2.1, c.2.2, L.node_inter_own_ray c.1 n hc⟩
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc⟩ := hv
    have hcK : c.1.1 + 1 < K := Nat.lt_of_le_of_lt c.2.2 j.2
    have hbd : (R k).1 n = L.bStart c.1 hcK ∨ (R k).1 n = L.bEnd c.1 hcK := by
      by_contra hnot
      push Not at hnot
      exact L.bridge_int_disj_ray c.1 hcK k _ hc hnot.1 hnot.2 ⟨n, rfl⟩
    rcases hbd with heq | heq
    · have hnode : (R k).1 n ∈ L.node c.1 := heq ▸ L.bStart_mem c.1 hcK
      have hck : c.1 = k := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray c.1 k hne) hnode ⟨n, rfl⟩
      subst hck
      exact ⟨c.2.1, le_of_lt c.2.2, L.node_inter_own_ray c.1 n hnode⟩
    · have hnode : (R k).1 n ∈ L.node ⟨c.1.1 + 1, hcK⟩ := heq ▸ L.bEnd_mem c.1 hcK
      have hck : (⟨c.1.1 + 1, hcK⟩ : Fin K) = k := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray _ k hne) hnode ⟨n, rfl⟩
      have hk_val : k.1 = c.1.1 + 1 := congrArg Fin.val hck.symm
      have hlo_hi := L.node_inter_own_ray k n (hck ▸ hnode)
      exact ⟨by omega, by omega, hlo_hi.1, hlo_hi.2⟩

/-- `L.horizInterval i j` is disjoint from every ray outside `[i, j]`. -/
theorem CombLayer.horizInterval_disj_ray {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i j k : Fin K} (hout : k.1 < i.1 ∨ j.1 < k.1) :
    Disjoint (L.horizInterval i j) (Set.range (R k).1) := by
  rw [Set.disjoint_left]
  rintro _ hv ⟨n, rfl⟩
  have h := L.horizInterval_inter_ray hv
  omega

/-- Any ray vertex lying in `L.verts` has index in `[L.lo, L.hi]`. -/
theorem CombLayer.verts_inter_ray {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {k : Fin K} {n : ℕ} (hmem : (R k).1 n ∈ L.verts) :
    L.lo ≤ n ∧ n ≤ L.hi := by
  rcases hmem with hv | hv
  · simp only [Set.mem_iUnion] at hv
    obtain ⟨c, hc⟩ := hv
    have hck : c = k := by
      by_contra hne
      exact Set.disjoint_left.mp (L.node_disj_other_ray c k hne) hc ⟨n, rfl⟩
    subst hck
    exact L.node_inter_own_ray c n hc
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hv
    obtain ⟨c, hc, hsupp⟩ := hv
    have hbd : (R k).1 n = L.bStart c hc ∨ (R k).1 n = L.bEnd c hc := by
      by_contra hnot
      push Not at hnot
      exact L.bridge_int_disj_ray c hc k _ hsupp hnot.1 hnot.2 ⟨n, rfl⟩
    rcases hbd with heq | heq
    · have hnode : (R k).1 n ∈ L.node c := heq ▸ L.bStart_mem c hc
      have hck : c = k := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray c k hne) hnode ⟨n, rfl⟩
      subst hck
      exact L.node_inter_own_ray c n hnode
    · have hnode : (R k).1 n ∈ L.node ⟨c.1 + 1, hc⟩ := heq ▸ L.bEnd_mem c hc
      have hck : (⟨c.1 + 1, hc⟩ : Fin K) = k := by
        by_contra hne
        exact Set.disjoint_left.mp (L.node_disj_other_ray _ k hne) hnode ⟨n, rfl⟩
      exact L.node_inter_own_ray k n (hck ▸ hnode)

/-- Construct any finite chain of `N` strictly ordered, pairwise vertex-disjoint `CombLayer`s
avoiding a finite set `F` and separated by strict gaps (`n₀ + 1 < (L t).lo` and
`(L t₁).hi + 1 < (L t₂).lo` for `t₁ < t₂`). -/
theorem exists_combLayer_chain {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (hcofinal : ∀ (F : Set V), F.Finite → ∀ n₀ : ℕ,
      ∃ L : CombLayer G R, n₀ ≤ L.lo ∧ Disjoint L.verts F)
    (F : Set V) (hF : F.Finite) (n₀ N : ℕ) :
    ∃ L : Fin N → CombLayer G R,
      (∀ t, n₀ + 1 < (L t).lo) ∧
      (∀ t, Disjoint (L t).verts F) ∧
      (∀ t₁ t₂, t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo) ∧
      Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts) := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | succ N ih =>
    obtain ⟨L₀, hlo₀, hdisj₀, hord₀, hpw₀⟩ := ih
    let F' : Set V := F ∪ ⋃ t : Fin N, (L₀ t).verts
    have hF' : F'.Finite := hF.union (Set.finite_iUnion fun t ↦ (L₀ t).verts_finite)
    let bound : ℕ := n₀ + 2 + ∑ t : Fin N, ((L₀ t).hi + 2)
    obtain ⟨Llast, hlast_lo, hlast_disj⟩ := hcofinal F' hF' bound
    have hlast_gt_prev : ∀ t : Fin N, (L₀ t).hi + 1 < Llast.lo := fun t ↦ by
      have hle : (L₀ t).hi + 2 ≤ ∑ s : Fin N, ((L₀ s).hi + 2) :=
        Finset.single_le_sum (f := fun s : Fin N ↦ (L₀ s).hi + 2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ t)
      omega
    let L : Fin (N + 1) → CombLayer G R := Fin.snoc L₀ Llast
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro t
      refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · simp only [L, Fin.snoc_last]; omega
      · simp only [L, Fin.snoc_castSucc]; exact hlo₀ i
    · intro t
      refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · simp only [L, Fin.snoc_last]
        exact hlast_disj.mono_right Set.subset_union_left
      · simp only [L, Fin.snoc_castSucc]; exact hdisj₀ i
    · intro t₁ t₂ hlt
      revert hlt
      refine Fin.lastCases ?_ (fun i₂ ↦ ?_) t₂
      · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun i₁ _ ↦ ?_) t₁
        simp only [L, Fin.snoc_last, Fin.snoc_castSucc]
        exact hlast_gt_prev i₁
      · refine Fin.lastCases (fun h ↦ by
          have hval : (Fin.last N).1 < i₂.castSucc.1 := h
          simp only [Fin.val_last, Fin.val_castSucc] at hval; omega)
          (fun i₁ h ↦ ?_) t₁
        simp only [L, Fin.snoc_castSucc]
        exact hord₀ i₁ i₂ (Fin.lt_def.mpr h)
    · intro t₁ t₂ hne
      have hdisj_lt : ∀ a b : Fin (N + 1), a < b → Disjoint (L a).verts (L b).verts := by
        intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun ib ↦ ?_) b
        · refine Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim) (fun ia _ ↦ ?_) a
          simp only [L, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hlast_disj.mono_right
            ((Set.subset_iUnion (fun t : Fin N ↦ (L₀ t).verts) ia).trans
              Set.subset_union_right)).symm
        · refine Fin.lastCases (fun h ↦ by
            have hval : (Fin.last N).1 < ib.castSucc.1 := h
            simp only [Fin.val_last, Fin.val_castSucc] at hval; omega)
            (fun ia h ↦ ?_) a
          simp only [L, Fin.snoc_castSucc]
          exact hpw₀ (Fin.ne_of_lt (Fin.lt_def.mpr h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt t₁ t₂ hlt
      · exact (hdisj_lt t₂ t₁ hgt).symm

end WalkAndCombHelpers

/-! ### 4. Concentric Tile Rings and `U_F`-Disjointness -/

section ConcentricRings

variable {V : Type u}

/-- Concentric ring `C_r` (`1 ≤ r ≤ S`) inside a `(2 * S + 3)`-layer tile in middle column `m` of
width `W = 2 * S + 3`: top and bottom horizontal intervals on layers `S + 1 - r` and `S + 1 + r`,
joined by vertical ray segments along offsets `S + 1 - r` and `S + 1 + r`. -/
def tileRing {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) : Set V :=
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tBot : Fin (2 * S + 3) := ⟨S + 1 + r, by omega⟩
  (L tTop).horizInterval oL oR ∪
    (L tBot).horizInterval oL oR ∪
    raySeg (R oL) (L tTop).lo (L tBot).hi ∪
    raySeg (R oR) (L tTop).lo (L tBot).hi

/-- Every concentric ring `tileRing` is finite. -/
theorem tileRing_finite {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R) (r : ℕ) (hr : r ≤ S) :
    (tileRing R L r hr).Finite :=
  (((L _).horizInterval_finite _ _).union ((L _).horizInterval_finite _ _)).union
    (raySeg_finite _ _ _) |>.union (raySeg_finite _ _ _)

/-- Every concentric ring `tileRing` with `1 ≤ r ≤ S` induces a connected subgraph when the layers
are strictly ordered (`L t₁.hi < L t₂.lo`). -/
theorem tileRing_connected {G : SimpleGraph V} {m S : ℕ}
    (R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi < (L t₂).lo)
    (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S) :
    (G.induce (tileRing R L r hrS)).Connected := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tBot : Fin (2 * S + 3) := ⟨S + 1 + r, by omega⟩
  have hoLR : oL.1 ≤ oR.1 := le_of_lt (colRay_lt_of_offset_lt _ _ _ (by omega))
  have htLT : tTop < tBot := Fin.lt_def.mpr (by dsimp [tTop, tBot]; omega)
  have hlo_hi : (L tTop).lo ≤ (L tBot).hi :=
    ((L tTop).lo_le_hi.trans (le_of_lt (hord tTop tBot htLT))).trans (L tBot).lo_le_hi
  have hTop_conn := (L tTop).horizInterval_connected hoLR
  have hBot_conn := (L tBot).horizInterval_connected hoLR
  have hLeft_conn := connected_induce_raySeg (R oL) hlo_hi
  have hRight_conn := connected_induce_raySeg (R oR) hlo_hi
  have hTL_inter : ((L tTop).horizInterval oL oR ∩
      raySeg (R oL) (L tTop).lo (L tBot).hi).Nonempty :=
    ⟨(R oL).1 (L tTop).lo,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hoLR⟩,
        (L tTop).raySeg_sub_node oL ⟨(L tTop).lo, le_rfl, (L tTop).lo_le_hi, rfl⟩⟩),
      ⟨(L tTop).lo, le_rfl, hlo_hi, rfl⟩⟩
  have hBL_inter : ((L tBot).horizInterval oL oR ∩
      raySeg (R oL) (L tTop).lo (L tBot).hi).Nonempty :=
    ⟨(R oL).1 (L tBot).hi,
      .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, hoLR⟩,
        (L tBot).raySeg_sub_node oL ⟨(L tBot).hi, (L tBot).lo_le_hi, le_rfl, rfl⟩⟩),
      ⟨(L tBot).hi, hlo_hi, le_rfl, rfl⟩⟩
  have hTR_inter : ((L tTop).horizInterval oL oR ∩
      raySeg (R oR) (L tTop).lo (L tBot).hi).Nonempty :=
    ⟨(R oR).1 (L tTop).lo,
      .inl (Set.mem_iUnion.mpr ⟨⟨oR, hoLR, le_rfl⟩,
        (L tTop).raySeg_sub_node oR ⟨(L tTop).lo, le_rfl, (L tTop).lo_le_hi, rfl⟩⟩),
      ⟨(L tTop).lo, le_rfl, hlo_hi, rfl⟩⟩
  have h1 : (G.induce ((L tTop).horizInterval oL oR ∪
      raySeg (R oL) (L tTop).lo (L tBot).hi)).Connected :=
    connected_induce_union_of_inter hTop_conn hLeft_conn hTL_inter
  have h2 : (G.induce (((L tTop).horizInterval oL oR ∪
      raySeg (R oL) (L tTop).lo (L tBot).hi) ∪ (L tBot).horizInterval oL oR)).Connected :=
    connected_induce_union_of_inter h1 hBot_conn
      (hBL_inter.imp fun _ ⟨hb, hl⟩ ↦ ⟨.inr hl, hb⟩)
  have h3 : (G.induce ((((L tTop).horizInterval oL oR ∪
      raySeg (R oL) (L tTop).lo (L tBot).hi) ∪ (L tBot).horizInterval oL oR) ∪
      raySeg (R oR) (L tTop).lo (L tBot).hi)).Connected :=
    connected_induce_union_of_inter h2 hRight_conn
      (hTR_inter.imp fun _ ⟨ht, hr⟩ ↦ ⟨.inl (.inl ht), hr⟩)
  have hset : tileRing R L r hrS =
      ((((L tTop).horizInterval oL oR ∪ raySeg (R oL) (L tTop).lo (L tBot).hi) ∪
        (L tBot).horizInterval oL oR) ∪ raySeg (R oR) (L tTop).lo (L tBot).hi) := by
    ext v; simp only [tileRing, Set.mem_union]; tauto
  rw [hset]
  exact h3

/-- Distinct concentric rings `tileRing R L r₁` and `tileRing R L r₂` (`1 ≤ r₁ < r₂ ≤ S`) are
vertex-disjoint. -/
theorem tileRing_disjoint_of_lt {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {L : Fin (2 * S + 3) → CombLayer G R}
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (hlt : r₁ < r₂) (h2 : r₂ ≤ S) :
    Disjoint (tileRing R L r₁ (le_of_lt (lt_of_lt_of_le hlt h2))) (tileRing R L r₂ h2) := by
  let oL₁ := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r₁) (by omega)
  let oR₁ := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r₁) (by omega)
  let oL₂ := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r₂) (by omega)
  let oR₂ := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r₂) (by omega)
  let tT₁ : Fin (2 * S + 3) := ⟨S + 1 - r₁, by omega⟩
  let tB₁ : Fin (2 * S + 3) := ⟨S + 1 + r₁, by omega⟩
  let tT₂ : Fin (2 * S + 3) := ⟨S + 1 - r₂, by omega⟩
  let tB₂ : Fin (2 * S + 3) := ⟨S + 1 + r₂, by omega⟩
  have hray_disj : ∀ a b : Fin ((2 * m + 1) * (2 * S + 3)), a.1 ≠ b.1 →
      ∀ lo₁ hi₁ lo₂ hi₂, Disjoint (raySeg (R a) lo₁ hi₁) (raySeg (R b) lo₂ hi₂) :=
    fun a b hne _ _ _ _ ↦
      (hR (fun h ↦ hne (congrArg Fin.val h))).mono (raySeg_subset_range _ _ _)
        (raySeg_subset_range _ _ _)
  have hH_H : ∀ t₁ t₂ : Fin (2 * S + 3), t₁.1 ≠ t₂.1 → ∀ a b c d,
      Disjoint ((L t₁).horizInterval a b) ((L t₂).horizInterval c d) := fun t₁ t₂ hne a b c d ↦
    (hpw (fun h ↦ hne (congrArg Fin.val h))).mono
      ((L t₁).horizInterval_subset_verts a b) ((L t₂).horizInterval_subset_verts c d)
  have hH₁_R₂ : ∀ (t₁ : Fin (2 * S + 3)) (k : Fin ((2 * m + 1) * (2 * S + 3)))
      (hout : k.1 < oL₁.1 ∨ oR₁.1 < k.1) (lo hi : ℕ),
      Disjoint ((L t₁).horizInterval oL₁ oR₁) (raySeg (R k) lo hi) := fun t₁ k hout lo hi ↦
    ((L t₁).horizInterval_disj_ray hout).mono_right (raySeg_subset_range _ _ _)
  have hR₁_H₂ : ∀ (k : Fin ((2 * m + 1) * (2 * S + 3))) (t₂ : Fin (2 * S + 3))
      (ht_out : (L t₂).hi < (L tT₁).lo ∨ (L tB₁).hi < (L t₂).lo),
      Disjoint (raySeg (R k) (L tT₁).lo (L tB₁).hi) ((L t₂).horizInterval oL₂ oR₂) := by
    intro k t₂ ht_out
    rw [Set.disjoint_left]
    rintro _ ⟨n, hlo, hhi, rfl⟩ hmem
    have h := (L t₂).horizInterval_inter_ray hmem
    omega
  have hoL₂_lt : oL₂.1 < oL₁.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hoR₁_lt : oR₁.1 < oR₂.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have htT₂_lt : (L tT₂).hi < (L tT₁).lo :=
    hord tT₂ tT₁ (Fin.lt_def.mpr (by dsimp [tT₂, tT₁]; omega))
  have htB₁_lt : (L tB₁).hi < (L tB₂).lo :=
    hord tB₁ tB₂ (Fin.lt_def.mpr (by dsimp [tB₁, tB₂]; omega))
  simp only [tileRing, Set.disjoint_union_left]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [Set.disjoint_union_right]
    exact ⟨⟨⟨hH_H tT₁ tT₂ (by dsimp [tT₁, tT₂]; omega) _ _ _ _,
      hH_H tT₁ tB₂ (by dsimp [tT₁, tB₂]; omega) _ _ _ _⟩,
      hH₁_R₂ tT₁ oL₂ (.inl hoL₂_lt) _ _⟩,
      hH₁_R₂ tT₁ oR₂ (.inr hoR₁_lt) _ _⟩
  · simp only [Set.disjoint_union_right]
    exact ⟨⟨⟨hH_H tB₁ tT₂ (by dsimp [tB₁, tT₂]; omega) _ _ _ _,
      hH_H tB₁ tB₂ (by dsimp [tB₁, tB₂]; omega) _ _ _ _⟩,
      hH₁_R₂ tB₁ oL₂ (.inl hoL₂_lt) _ _⟩,
      hH₁_R₂ tB₁ oR₂ (.inr hoR₁_lt) _ _⟩
  · simp only [Set.disjoint_union_right]
    refine ⟨⟨⟨hR₁_H₂ oL₁ tT₂ (.inl htT₂_lt), hR₁_H₂ oL₁ tB₂ (.inr htB₁_lt)⟩,
      hray_disj oL₁ oL₂ (by omega) _ _ _ _⟩,
      hray_disj oL₁ oR₂ ?_ _ _ _ _⟩
    have : oL₁.1 < oR₂.1 := colRay_lt_of_offset_lt _ _ _ (by omega); omega
  · simp only [Set.disjoint_union_right]
    refine ⟨⟨⟨hR₁_H₂ oR₁ tT₂ (.inl htT₂_lt), hR₁_H₂ oR₁ tB₂ (.inr htB₁_lt)⟩,
      hray_disj oR₁ oL₂ ?_ _ _ _ _⟩,
      hray_disj oR₁ oR₂ (by omega) _ _ _ _⟩
    have : oL₂.1 < oR₁.1 := colRay_lt_of_offset_lt _ _ _ (by omega); omega

/-- Every concentric ring `tileRing R L r` (`r ≤ S`) is disjoint from every ray outside
`[colRay m (S + 1 - r), colRay m (S + 1 + r)]` (in particular, from `(m, 0)`, `(m, 2*S+2)`, and
every ray in every column `c ≠ m`). -/
theorem tileRing_disjoint_ray {G : SimpleGraph V} {m S : ℕ}
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    (L : Fin (2 * S + 3) → CombLayer G R)
    {r : ℕ} (hr : r ≤ S)
    {k : Fin ((2 * m + 1) * (2 * S + 3))}
    (hout : k.1 < (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)).1 ∨
      (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)).1 < k.1) :
    Disjoint (tileRing R L r hr) (Set.range (R k).1) := by
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  have h1 : oL.1 ≤ oR.1 := by
    change m * (2 * S + 3) + (S + 1 - r) ≤ m * (2 * S + 3) + (S + 1 + r); omega
  simp only [tileRing, Set.disjoint_union_left]
  refine ⟨⟨⟨(L _).horizInterval_disj_ray hout, (L _).horizInterval_disj_ray hout⟩, ?_⟩, ?_⟩
  · exact (hR (fun h ↦ by have := congrArg Fin.val h; omega)).mono_left (raySeg_subset_range _ _ _)
  · exact (hR (fun h ↦ by have := congrArg Fin.val h; omega)).mono_left (raySeg_subset_range _ _ _)

/-- **5-Line `U_F`-Disjointness Lemma**: inside the unique infinite component `U_F = U(F)` of a
one-ended graph `G`, if two finite sets `C₁, C₂ ⊆ U_F` each lie inside the unique infinite
component of the other union `F`, then their `U_F`-interiors `D_i ∪ C_i` are vertex-disjoint. -/
theorem disjoint_tileInterior_of_mutual_inf {G : SimpleGraph V}
    (h1 : G.IsOneEnded) {F C₁ C₂ : Set V}
    (hF : F.Finite) (hC₁ : C₁.Finite) (hC₂ : C₂.Finite)
    (hC₁_in_U₂ : C₁ ⊆ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))
    (hC₂_in_U₁ : C₂ ⊆ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)) :
    let U_F := uniqueInfiniteComp G h1 F hF
    let D₁ := U_F \ (C₁ ∪ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF))
    let D₂ := U_F \ (C₂ ∪ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF))
    Disjoint (D₁ ∪ C₁) (D₂ ∪ C₂) := by
  intro U_F D₁ D₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hx_in_U₂ : x ∈ uniqueInfiniteComp G h1 (C₂ ∪ F) (hC₂.union hF) := by
    rcases hx₁ with hxD₁ | hxC₁
    · have hU₁_ne : (uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)).Nonempty :=
        (uniqueInfiniteComp_infinite h1 (hC₁.union hF)).nonempty
      obtain ⟨y, hyU₁⟩ := hU₁_ne
      have hyUF : y ∈ U_F := by
        have hdisjF : Disjoint (uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)) F :=
          ((uniqueInfiniteComp_disjoint h1 (hC₁.union hF)).mono_left Set.subset_union_right).symm
        have hrep : ∃ r : G.Ray, r.toEnd = (Classical.choice h1).default := by
          induction (Classical.choice h1).default using GraphEnd.ind with
          | h r => exact ⟨r, rfl⟩
        obtain ⟨r, hr⟩ := hrep
        obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent (hC₁.union hF)
        obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hF
        let N := max N₁ N₂
        have hr_in_U₁ : r.1 N ∈ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) := by
          rw [uniqueInfiniteComp_def, ← hr, GraphEnd.endComponent_toEnd]
          exact hN₁ N (le_max_left _ _)
        have hr_in_UF : r.1 N ∈ U_F := by
          dsimp only [U_F]
          rw [uniqueInfiniteComp_def, ← hr, GraphEnd.endComponent_toEnd]
          exact hN₂ N (le_max_right _ _)
        exact subset_uniqueInfiniteComp_of_connected h1 hF hdisjF
          (uniqueInfiniteComp_connected h1 (hC₁.union hF)) hr_in_U₁ hr_in_UF hyU₁
      obtain ⟨p_in⟩ := (uniqueInfiniteComp_connected h1 hF).preconnected ⟨x, hxD₁.1⟩ ⟨y, hyUF⟩
      let pG : G.Walk x y := p_in.map ⟨Subtype.val, fun h ↦ h⟩
      have hpG_UF : ∀ z ∈ pG.support, z ∈ U_F := fun z hz ↦ by
        simp only [pG, Walk.support_map, List.mem_map] at hz
        obtain ⟨w, -, rfl⟩ := hz; exact w.2
      have hpG_disj_F : ∀ z ∈ pG.support, z ∉ F := fun z hz ↦
        Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hF) (hpG_UF z hz)
      let T₁ : Set V := C₁ ∪ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF)
      obtain ⟨w, q, hwT₁, -, hq_sub, hq_avoid⟩ := walk_prefix_first_hit pG T₁ (.inr hyU₁)
      have hwC₁ : w ∈ C₁ := by
        rcases hwT₁ with hwC₁ | hwU₁
        · exact hwC₁
        · obtain ⟨u, v, _, hvT₁, hv_supp, huv, -, hu_sub, hu_avoid⟩ :=
            walk_prefix_before_hit q T₁ hxD₁.2 (.inr hwU₁)
          have hv_eq_w : v = w := by
            by_contra hne
            exact hq_avoid v hv_supp hne hvT₁
          subst hv_eq_w
          have hu_notC₁F : u ∉ C₁ ∪ F := fun h ↦
            h.elim (fun hC ↦ hu_avoid u (Walk.end_mem_support _) (.inl hC))
              (hpG_disj_F u (hq_sub u (hu_sub u (Walk.end_mem_support _))))
          have hu_notU₁ : u ∉ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) :=
            fun hU ↦ hu_avoid u (Walk.end_mem_support _) (.inr hU)
          exact (not_adj_uniqueInfiniteComp_compl h1 (hC₁.union hF)
            hwU₁ (fun h ↦ h.elim hu_notC₁F hu_notU₁) huv.symm).elim
      have hq_disj : Disjoint {z | z ∈ q.support} (C₂ ∪ F) := by
        rw [Set.disjoint_left]
        intro z hz_supp hzC₂F
        rcases hzC₂F with hzC₂ | hzF
        · have hzU₁ : z ∈ uniqueInfiniteComp G h1 (C₁ ∪ F) (hC₁.union hF) := hC₂_in_U₁ hzC₂
          by_cases hzw : z = w
          · subst hzw
            exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 (hC₁.union hF))
              (.inl hwC₁) hzU₁
          · exact hq_avoid z hz_supp hzw (.inr hzU₁)
        · exact hpG_disj_F z (hq_sub z hz_supp) hzF
      exact subset_uniqueInfiniteComp_of_connected h1 (hC₂.union hF) hq_disj
        (connected_induce_walk_support q) q.end_mem_support (hC₁_in_U₂ hwC₁) q.start_mem_support
    · exact hC₁_in_U₂ hxC₁
  rcases hx₂ with hxD₂ | hxC₂
  · exact hxD₂.2 (.inr hx_in_U₂)
  · exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 (hC₂.union hF)) (.inl hxC₂) hx_in_U₂

end ConcentricRings

end SimpleGraph
