module

public import PaperLib.Combinatorics.GraphMinor.ThomassenRayPacking

/-!
# Quotient-Tree Ramsey Dichotomy and Subdivided Brick Half-Walls

This module completes the infinite half-grid construction of Thomassen's (1992) dichotomy:

1. **`SimpleGraph.BrickWall`**: a clean subdivided hexagonal/brick half-wall in the octant
   $0 \le y \le x$ consisting of pairwise disjoint horizontal rays `ray y`, strictly monotone
   column attachment windows `[min (uDown x y) (uUp x y), max (uDown x y) (uUp x y)]`, and
   pairwise internally disjoint simple vertical paths `vert x y`.
2. **Dynamic ray-pool decomposition**: from countably many pairwise disjoint rays in a thick end
   $\omega$, extracts a subsequence of rays and pairwise disjoint finite connected sets $S_k$
   meeting the first $k+1$ rays in strictly increasing contiguous intervals and avoiding all later
   rays.
3. **3-Uniform Ramsey on Quotient-Tree Betweenness**
   (`SimpleGraph.hasInfiniteCliqueMinor_or_exists_brickWall_of_isThick`): contracts the intervals
   of $S_k$ into a finite connected quotient graph $Q_k$, takes a spanning tree $\tau_k$,
   diagonalizes tree betweenness across $k$, and applies 4-color 3-uniform infinite Ramsey to
   obtain either `G.HasInfiniteCliqueMinor` or `Nonempty (BrickWall G)`.

## Main declarations

* `SimpleGraph.BrickWall`, `SimpleGraph.BrickWall.window_lt_of_lt`
* `SimpleGraph.hasInfiniteCliqueMinor_or_exists_brickWall_of_isThick`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Subdivided Brick Half-Wall Structure -/

section BrickWallSection

variable {V : Type u}

/-- A clean subdivided hexagonal/brick half-wall in the octant $0 \le y \le x$ of a graph $G$:
* `ray y` ($y \in \mathbb{N}$) are pairwise vertex-disjoint horizontal rays;
* at each column $x \ge y$, the vertical connectors attaching to `ray y` from below and above sit
  at ray indices `uDown x y` and `uUp x y`, strictly separated across columns;
* `vert x y` ($y < x$) is a simple path from `ray y (uUp x y)` to `ray (y + 1) (uDown x (y + 1))`
  whose internal vertices avoid all horizontal rays and all other vertical paths. -/
structure BrickWall (G : SimpleGraph V) where
  /-- Pairwise disjoint horizontal rays indexed by row `y : ℕ`. -/
  ray : ℕ → G.Ray
  /-- Horizontal rays are pairwise vertex-disjoint. -/
  ray_disjoint : Pairwise (fun y₁ y₂ ↦ Disjoint (Set.range (ray y₁).1) (Set.range (ray y₂).1))
  /-- Attachment index on `ray y` from column `x` going upward (`y < x`). -/
  uUp : ℕ → ℕ → ℕ
  /-- Attachment index on `ray y` from column `x` arriving from below (`0 < y ≤ x`). -/
  uDown : ℕ → ℕ → ℕ
  /-- Column attachment windows on each ray are strictly increasing with `x`. -/
  window_strictMono : ∀ x y, y ≤ x →
    max (uDown x y) (uUp x y) < min (uDown (x + 1) y) (uUp (x + 1) y)
  /-- Simple vertical paths connecting `ray y (uUp x y)` to `ray (y + 1) (uDown x (y + 1))`. -/
  vert : ∀ (x y : ℕ), y < x → G.Walk ((ray y).1 (uUp x y)) ((ray (y + 1)).1 (uDown x (y + 1)))
  /-- Every vertical connector is a simple path. -/
  vert_isPath : ∀ (x y : ℕ) (h : y < x), (vert x y h).IsPath
  /-- Internal vertices of `vert x y` avoid every horizontal ray. -/
  vert_int_disjoint_ray : ∀ (x y : ℕ) (h : y < x) (z : V),
    z ∈ (vert x y h).support →
    z ≠ (ray y).1 (uUp x y) →
    z ≠ (ray (y + 1)).1 (uDown x (y + 1)) →
    ∀ w : ℕ, z ∉ Set.range (ray w).1
  /-- No internal vertex of `vert x y` lies anywhere on a distinct `vert x' y'`. -/
  vert_int_disjoint_vert : ∀ (x y x' y' : ℕ) (h : y < x) (h' : y' < x'),
    (x, y) ≠ (x', y') →
    ∀ z ∈ (vert x y h).support,
    z ≠ (ray y).1 (uUp x y) →
    z ≠ (ray (y + 1)).1 (uDown x (y + 1)) →
    z ∉ (vert x' y' h').support

/-- Transitive strict monotonicity of column attachment windows in a `BrickWall`. -/
theorem BrickWall.window_lt_of_lt {G : SimpleGraph V} (W : BrickWall G)
    {x₁ x₂ y : ℕ} (hy : y ≤ x₁) (hx : x₁ < x₂) :
    max (W.uDown x₁ y) (W.uUp x₁ y) < min (W.uDown x₂ y) (W.uUp x₂ y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hx
  induction d with
  | zero => exact W.window_strictMono x₁ y hy
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := W.window_strictMono (x₁ + d + 1) y (by omega)
    have hmid : min (W.uDown (x₁ + d + 1) y) (W.uUp (x₁ + d + 1) y) ≤
        max (W.uDown (x₁ + d + 1) y) (W.uUp (x₁ + d + 1) y) :=
      le_trans (min_le_left _ _) (le_max_left _ _)
    exact lt_of_lt_of_le h1 (hmid.trans (le_of_lt h2))

end BrickWallSection

/-! ### 2. Walk Lifting and Dynamic Ray-Pool Interval Decomposition -/

section HalfGridConstruction

variable {V : Type u} (G : SimpleGraph V)

/-- Lift a walk in a quotient graph with connected fibers back to the host graph, staying inside
the union of fibers along the walk's support. -/
private lemma liftWalk_of_connected_fibers {W : Type*} {S : Set V}
    (π : {v : V // v ∈ S} → W) (Q : SimpleGraph W)
    (hQ : ∀ x y, Q.Adj x y → ∃ (u v : {v : V // v ∈ S}), π u = x ∧ π v = y ∧ G.Adj u.1 v.1)
    (hfib : ∀ w : W, (G.induce {v : V | ∃ hv : v ∈ S, π ⟨v, hv⟩ = w}).Connected)
    {w₁ w₂ : W} (p : Q.Walk w₁ w₂)
    {u₁ u₂ : {v : V // v ∈ S}} (hu₁ : π u₁ = w₁) (hu₂ : π u₂ = w₂) :
    ∃ q : G.Walk u₁.1 u₂.1, ∀ z ∈ q.support,
      ∃ (hz : z ∈ S), π ⟨z, hz⟩ ∈ p.support := by
  induction p generalizing u₁ with
  | @nil w =>
    obtain ⟨q₀⟩ := (hfib w) ⟨u₁.1, u₁.2, hu₁⟩ ⟨u₂.1, u₂.2, hu₂⟩
    let ι : G.induce {v : V | ∃ hv : v ∈ S, π ⟨v, hv⟩ = w} →g G :=
      { toFun := Subtype.val, map_rel' := id }
    refine ⟨q₀.map ι, fun z hz ↦ ?_⟩
    rw [Walk.support_map] at hz
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨x.2.1, x.2.2.symm ▸ Walk.start_mem_support Walk.nil⟩
  | @cons w₁ w' w₂ hadj rest ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := hQ w₁ w' hadj
    obtain ⟨q₁⟩ := (hfib w₁) ⟨u₁.1, u₁.2, hu₁⟩ ⟨a.1, a.2, ha⟩
    let ι : G.induce {v : V | ∃ hv : v ∈ S, π ⟨v, hv⟩ = w₁} →g G :=
      { toFun := Subtype.val, map_rel' := id }
    obtain ⟨q₂, hq₂⟩ := ih hb hu₂
    refine ⟨(q₁.map ι).append (Walk.cons hab q₂), fun z hz ↦ ?_⟩
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · rw [Walk.support_map] at h1
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp h1
      exact ⟨x.2.1, x.2.2.symm ▸ Walk.start_mem_support _⟩
    · have h2' : z ∈ (Walk.cons hab q₂).support := List.mem_of_mem_tail h2
      rw [Walk.support_cons, List.mem_cons] at h2'
      rcases h2' with rfl | h2'
      · exact ⟨a.2, ha.symm ▸ Walk.start_mem_support _⟩
      · obtain ⟨hzS, hzw⟩ := hq₂ z h2'
        exact ⟨hzS, List.mem_cons_of_mem w₁ hzw⟩

/-- Decompose a nontrivial simple path into either a single edge or two end-edges plus a middle
subwalk whose support stays strictly inside the path's internal vertices. -/
private lemma walk_decompose_of_ne {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) (hp : p.IsPath) (huv : u ≠ v) :
    H.Adj u v ∨
      ∃ (w₁ w₂ : W) (mid : H.Walk w₁ w₂),
        H.Adj u w₁ ∧ H.Adj w₂ v ∧
        ∀ w ∈ mid.support, w ∈ p.support ∧ w ≠ u ∧ w ≠ v := by
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w₁ _ hadj₁ rest =>
    cases rest with
    | nil => exact .inl hadj₁
    | @cons _ w₂ _ hadj₂ rest₂ =>
      have hne_rev : (Walk.cons hadj₂ rest₂).reverse.length ≠ 0 := by simp
      have hdecomp : ∀ {a b : W} (q : H.Walk a b), q.IsPath → q.length ≠ 0 →
          ∃ (c : W) (q' : H.Walk c b), H.Adj a c ∧
            ∀ w ∈ q'.support, w ∈ q.support ∧ w ≠ a := by
        intro a b q hq hlen
        cases q with
        | nil => simp at hlen
        | @cons _ c _ hac q' =>
          have hnd := hq.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨c, q', hac, fun w hw ↦ ⟨List.mem_cons_of_mem _ hw, fun heq ↦ hnd.1 (heq ▸ hw)⟩⟩
      have hnd_p := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd_p
      have hrest_path : (Walk.cons hadj₂ rest₂).IsPath := by
        rw [Walk.isPath_def]; exact hnd_p.2
      obtain ⟨wlast, midRev, hadjLast, hmidRev⟩ :=
        hdecomp (Walk.cons hadj₂ rest₂).reverse hrest_path.reverse hne_rev
      refine .inr ⟨w₁, wlast, midRev.reverse, hadj₁, hadjLast.symm, fun w hw ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hw
      obtain ⟨hw_rev, hw_ne_v⟩ := hmidRev w hw
      rw [Walk.support_reverse, List.mem_reverse] at hw_rev
      exact ⟨List.mem_cons_of_mem _ hw_rev, fun heq ↦ hnd_p.1 (heq ▸ hw_rev), hw_ne_v⟩

/-- Finite prefix state for the dynamic ray-pool construction. -/
private structure PoolState (R : ℕ → G.Ray) (k : ℕ) where
  idx : Fin (k + 1) → ℕ
  S : Fin (k + 1) → Finset V
  lo : ∀ i j : Fin (k + 1), j ≤ i → ℕ
  hi : ∀ i j : Fin (k + 1), j ≤ i → ℕ
  Pool : Set ℕ
  hidx_inj : Function.Injective idx
  hS_conn : ∀ i, (G.induce (S i : Set V)).Connected
  hS_disj : Pairwise (fun i₁ i₂ ↦ Disjoint (S i₁ : Set V) (S i₂ : Set V))
  hS_int : ∀ i j (h : j ≤ i), lo i j h ≤ hi i j h ∧
    (S i : Set V) ∩ Set.range (R (idx j)).1 =
      (R (idx j)).1 '' Set.Icc (lo i j h) (hi i j h)
  hS_avoid : ∀ i j, i < j → Disjoint (S i : Set V) (Set.range (R (idx j)).1)
  hhi_lo : ∀ i₁ i₂ j (h₁ : j ≤ i₁) (h₂ : j ≤ i₂), i₁ < i₂ → hi i₁ j h₁ < lo i₂ j h₂
  hPool_inf : Pool.Infinite
  hPool_spec : ∀ m ∈ Pool, (∀ j, m ≠ idx j) ∧ ∀ i, Disjoint (Set.range (R m).1) (S i : Set V)

/-- Global ray-pool decomposition: pairwise disjoint rays `r j` and pairwise disjoint connected
finite sets `S i` intersecting `r j` (`j ≤ i`) in strictly increasing contiguous intervals and
avoiding `r j` (`j > i`). -/
private structure RayPoolDecomp where
  r : ℕ → G.Ray
  S : ℕ → Finset V
  lo : ∀ i j : ℕ, j ≤ i → ℕ
  hi : ∀ i j : ℕ, j ≤ i → ℕ
  hr_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (Set.range (r j₁).1) (Set.range (r j₂).1))
  hS_conn : ∀ i, (G.induce (S i : Set V)).Connected
  hS_disj : Pairwise (fun i₁ i₂ ↦ Disjoint (S i₁ : Set V) (S i₂ : Set V))
  hS_int : ∀ i j (h : j ≤ i), lo i j h ≤ hi i j h ∧
    (S i : Set V) ∩ Set.range (r j).1 = (r j).1 '' Set.Icc (lo i j h) (hi i j h)
  hS_avoid : ∀ i j, i < j → Disjoint (S i : Set V) (Set.range (r j).1)
  hhi_lo : ∀ {i₁ i₂ j} (h₁ : j ≤ i₁) (h₂ : j ≤ i₂), i₁ < i₂ → hi i₁ j h₁ < lo i₂ j h₂

private lemma exists_rayPoolDecomp {ω : G.GraphEnd} (R : ℕ → G.Ray)
    (hRω : ∀ i, (R i).toEnd = ω)
    (hRdisj : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1))) :
    Nonempty (RayPoolDecomp G) := by
  classical
  have hP0 : PoolState G R 0 :=
    { idx := fun _ ↦ 0
      S := fun _ ↦ {(R 0).1 0}
      lo := fun _ _ _ ↦ 0
      hi := fun _ _ _ ↦ 0
      Pool := {m : ℕ | m ≠ 0}
      hidx_inj := fun i j _ ↦ Fin.ext (by omega)
      hS_conn := fun _ ↦ by
        refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨(R 0).1 0, by simp⟩⟩⟩
        have hx : x.1 = (R 0).1 0 := by simpa using x.2
        have hy : y.1 = (R 0).1 0 := by simpa using y.2
        rw [Subtype.ext (hx.trans hy.symm)]
      hS_disj := fun i j h ↦ (h (Fin.ext (by omega))).elim
      hS_int := fun _ _ _ ↦ ⟨le_rfl, by
        ext v
        simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_range, Set.mem_image, Set.mem_Icc]
        constructor
        · rintro ⟨rfl, _⟩; exact ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
        · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
          have ht : t = 0 := by omega
          exact ⟨congrArg (R 0).1 ht, t, rfl⟩⟩
      hS_avoid := fun i j h ↦ absurd h (by omega)
      hhi_lo := fun i₁ i₂ _ _ _ h ↦ absurd h (by omega)
      hPool_inf := (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono
        (fun m hm ↦ by exact hm.2)
      hPool_spec := fun m hm ↦ ⟨fun _ ↦ hm, fun _ ↦ by
        rw [Finset.coe_singleton, Set.disjoint_singleton_right]
        exact fun hmem ↦ Set.disjoint_left.mp (hRdisj hm) hmem ⟨0, rfl⟩⟩ }
  have hPstep : ∀ k (st : PoolState G R k), ∃ st' : PoolState G R (k + 1),
      (∀ i : Fin (k + 1), st'.idx i.castSucc = st.idx i) ∧
      (∀ i : Fin (k + 1), st'.S i.castSucc = st.S i) ∧
      (∀ (i j : Fin (k + 1)) (h : j ≤ i),
        st'.lo i.castSucc j.castSucc (by simpa using h) = st.lo i j h ∧
        st'.hi i.castSucc j.castSucc (by simpa using h) = st.hi i j h) := by
    intro k st
    let idxNew := st.hPool_inf.nonempty.choose
    have hidxNew_mem : idxNew ∈ st.Pool := st.hPool_inf.nonempty.choose_spec
    let idx' : Fin (k + 2) → ℕ := Fin.snoc st.idx idxNew
    have hidx'_inj : Function.Injective idx' := by
      intro i j hij
      by_cases hi : i.1 = k + 1 <;> by_cases hj : j.1 = k + 1
      · exact Fin.ext (hi.trans hj.symm)
      · have hi_eq : i = Fin.last (k + 1) := Fin.ext hi
        have hj_lt : j.1 < k + 1 := by omega
        have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hi_eq, hj_eq] at hij
        simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact ((st.hPool_spec idxNew hidxNew_mem).1 ⟨j.1, hj_lt⟩ hij).elim
      · have hj_eq : j = Fin.last (k + 1) := Fin.ext hj
        have hi_lt : i.1 < k + 1 := by omega
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hi_eq, hj_eq] at hij
        simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact ((st.hPool_spec idxNew hidxNew_mem).1 ⟨i.1, hi_lt⟩ hij.symm).elim
      · have hi_lt : i.1 < k + 1 := by omega
        have hj_lt : j.1 < k + 1 := by omega
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        rw [hi_eq, hj_eq] at hij ⊢
        simp only [idx', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (st.hidx_inj hij)
    let K : Set V := (⋃ i : Fin (k + 1), (st.S i : Set V)) ∪
      (⋃ j : Fin (k + 1), (R (st.idx j)).1 '' Set.Iic (st.hi (Fin.last k) j (Fin.le_last j)))
    have hK_fin : K.Finite :=
      (Set.finite_iUnion fun i ↦ (st.S i).finite_toSet).union
        (Set.finite_iUnion fun j ↦ (Set.finite_le_nat _).image _)
    have hev : ∀ j : Fin (k + 2), ∃ N : ℕ, (R (idx' j)).1 N ∈ ω.endComponent hK_fin := by
      intro j
      obtain ⟨N, hN⟩ := (R (idx' j)).eventually_mem_endComponent hK_fin
      have hcomp : (R (idx' j)).endComponent hK_fin = ω.endComponent hK_fin := by
        rw [← hRω (idx' j)]; rfl
      exact ⟨N, hcomp ▸ hN N le_rfl⟩
    choose N hN using hev
    have hwalk : ∀ j : Fin (k + 2),
        ∃ p : G.Walk ((R (idx' j)).1 (N j))
            ((R (idx' (Fin.last (k + 1)))).1 (N (Fin.last (k + 1)))),
          ∀ z ∈ p.support, z ∉ K :=
      fun j ↦ exists_walk_avoiding_of_mem_componentCompl (hN j) (hN (Fin.last (k + 1)))
    choose wp hwp using hwalk
    let U₀ : Finset V := Finset.univ.biUnion (fun j : Fin (k + 2) ↦ (wp j).support.toFinset)
    have hU₀_avoid : ∀ v ∈ U₀, v ∉ K := fun v hv ↦ by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
      exact hwp j v (List.mem_toFinset.mp hj)
    have hU₀_hit : ∀ j : Fin (k + 2), (R (idx' j)).1 (N j) ∈ U₀ := fun j ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr (wp j).start_mem_support⟩
    let idxSet : Fin (k + 2) → Finset ℕ := fun j ↦
      (U₀.finite_toSet.preimage (R (idx' j)).injective.injOn).toFinset
    have hidxSet_ne : ∀ j, (idxSet j).Nonempty := fun j ↦
      ⟨N j, (Set.Finite.mem_toFinset _).mpr (Finset.mem_coe.mpr (hU₀_hit j))⟩
    let loNew : Fin (k + 2) → ℕ := fun j ↦ (idxSet j).min' (hidxSet_ne j)
    let hiNew : Fin (k + 2) → ℕ := fun j ↦ (idxSet j).max' (hidxSet_ne j)
    have hlo_le_hi : ∀ j, loNew j ≤ hiNew j := fun j ↦ Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hlo_mem_U₀ : ∀ j, (R (idx' j)).1 (loNew j) ∈ U₀ := fun j ↦ by
      have hmem : loNew j ∈ idxSet j := Finset.min'_mem _ (hidxSet_ne j)
      have hmem' : loNew j ∈ (R (idx' j)).1 ⁻¹' (U₀ : Set V) :=
        (Set.Finite.mem_toFinset _).mp hmem
      exact Finset.mem_coe.mp hmem'
    have hhi_lt_loNew : ∀ j : Fin (k + 1),
        st.hi (Fin.last k) j (Fin.le_last j) < loNew j.castSucc := by
      intro j
      by_contra hle
      push Not at hle
      have hmemK : (R (st.idx j)).1 (loNew j.castSucc) ∈ K :=
        Or.inr (Set.mem_iUnion.mpr ⟨j, loNew j.castSucc, hle, rfl⟩)
      exact hU₀_avoid _ (hlo_mem_U₀ j.castSucc) (by simpa [idx'] using hmemK)
    let SNew : Finset V := U₀ ∪ Finset.univ.biUnion (fun j : Fin (k + 2) ↦
      (Finset.Icc (loNew j) (hiNew j)).image (R (idx' j)).1)
    have hSNew_conn : (G.induce (SNew : Set V)).Connected := by
      let root : {v : V // v ∈ (SNew : Set V)} :=
        ⟨(R (idx' (Fin.last (k + 1)))).1 (N (Fin.last (k + 1))),
          Finset.mem_coe.mpr (Finset.mem_union_left _ (hU₀_hit (Fin.last (k + 1))))⟩
      have hU₀_reach : ∀ v (hv : v ∈ U₀),
          (G.induce (SNew : Set V)).Reachable ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hv)⟩
            root := by
        intro v hv
        obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
        have hvsup : v ∈ (wp j).support := List.mem_toFinset.mp hj
        let suf := (wp j).dropUntil v hvsup
        have hsuf_sub : ∀ z ∈ suf.support, z ∈ (SNew : Set V) := fun z hz ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr
              (Walk.support_dropUntil_subset_support (wp j) hvsup hz)⟩))
        exact ⟨liftWalkInduce suf hsuf_sub⟩
      refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨root⟩⟩
      have hreach_root : ∀ x : {v : V // v ∈ (SNew : Set V)},
          (G.induce (SNew : Set V)).Reachable x root := by
        intro x
        rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxU₀ | hxI
        · exact hU₀_reach x.1 hxU₀
        · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hxI
          obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxj
          obtain ⟨q⟩ := (R (idx' j)).connected_induce_Icc (hlo_le_hi j)
            ⟨x.1, t, Finset.mem_Icc.mp ht, htx⟩
            ⟨(R (idx' j)).1 (loNew j), loNew j, ⟨le_rfl, hlo_le_hi j⟩, rfl⟩
          have hI_sub : ∀ z ∈ (R (idx' j)).1 '' Set.Icc (loNew j) (hiNew j),
              z ∈ (SNew : Set V) := by
            rintro z ⟨s, hs, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
                Finset.mem_image.mpr ⟨s, Finset.mem_Icc.mpr hs, rfl⟩⟩))
          let ι : G.induce ((R (idx' j)).1 '' Set.Icc (loNew j) (hiNew j)) →g
              G.induce (SNew : Set V) :=
            { toFun := fun a ↦ ⟨a.1, hI_sub a.1 a.2⟩, map_rel' := id }
          exact Reachable.trans ⟨q.map ι⟩ (hU₀_reach _ (hlo_mem_U₀ j))
      exact (hreach_root x).trans (hreach_root y).symm
    have hSNew_disj : ∀ i : Fin (k + 1), Disjoint (st.S i : Set V) (SNew : Set V) := by
      intro i
      rw [Set.disjoint_left]
      intro v hvSi hvSNew
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hvSNew) with hvU₀ | hvI
      · exact hU₀_avoid v hvU₀ (Or.inl (Set.mem_iUnion.mpr ⟨i, hvSi⟩))
      · obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.mp hvI
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hvj
        have ht_ge : loNew j ≤ t := (Finset.mem_Icc.mp ht).1
        by_cases hj : j.1 = k + 1
        · have hj_eq : j = Fin.last (k + 1) := Fin.ext hj
          rw [hj_eq] at hvSi
          simp only [idx', Fin.snoc_last] at hvSi
          exact Set.disjoint_left.mp ((st.hPool_spec idxNew hidxNew_mem).2 i) ⟨t, rfl⟩ hvSi
        · have hj_lt : j.1 < k + 1 := by omega
          have hj_eq : j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          let j' : Fin (k + 1) := ⟨j.1, hj_lt⟩
          rw [hj_eq] at hvSi ht_ge
          simp only [idx', Fin.snoc_castSucc] at hvSi
          by_cases hji : j' ≤ i
          · have hvint : (R (st.idx j')).1 t ∈ (st.S i : Set V) ∩ Set.range (R (st.idx j')).1 :=
              ⟨hvSi, t, rfl⟩
            rw [(st.hS_int i j' hji).2] at hvint
            obtain ⟨t', ht', ht'eq⟩ := hvint
            have htt' : t' = t := (R (st.idx j')).injective ht'eq
            rw [htt'] at ht'
            have hle_last : st.hi i j' hji ≤ st.hi (Fin.last k) j' (Fin.le_last j') := by
              by_cases heq : i = Fin.last k
              · subst heq; exact le_rfl
              · have hlt : i < Fin.last k := lt_of_le_of_ne (Fin.le_last i) heq
                exact le_trans (le_of_lt (st.hhi_lo i (Fin.last k) j' hji (Fin.le_last j') hlt))
                  (st.hS_int (Fin.last k) j' (Fin.le_last j')).1
            have hstrict := hhi_lt_loNew j'
            have hge : loNew j'.castSucc ≤ t := ht_ge
            have ht_le : t ≤ st.hi i j' hji := ht'.2
            omega
          · exact Set.disjoint_left.mp (st.hS_avoid i j' (lt_of_not_ge hji)) hvSi ⟨t, rfl⟩
    have hSNew_int : ∀ j : Fin (k + 2),
        (SNew : Set V) ∩ Set.range (R (idx' j)).1 =
          (R (idx' j)).1 '' Set.Icc (loNew j) (hiNew j) := by
      intro j
      ext v
      constructor
      · rintro ⟨hvSNew, t, rfl⟩
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hvSNew) with hvU₀ | hvI
        · have ht_mem : t ∈ idxSet j := (Set.Finite.mem_toFinset _).mpr (Finset.mem_coe.mpr hvU₀)
          exact ⟨t, ⟨Finset.min'_le _ _ ht_mem, Finset.le_max' _ _ ht_mem⟩, rfl⟩
        · obtain ⟨j', -, hvj'⟩ := Finset.mem_biUnion.mp hvI
          obtain ⟨t', ht', ht'eq⟩ := Finset.mem_image.mp hvj'
          have hjj' : j' = j := by
            by_contra hne
            exact Set.disjoint_left.mp (hRdisj (fun h ↦ hne (hidx'_inj h))) ⟨t', ht'eq⟩ ⟨t, rfl⟩
          subst hjj'
          exact ⟨t', Finset.mem_Icc.mp ht', ht'eq⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ht, rfl⟩⟩)), t, rfl⟩
    let touched : Set ℕ := {m : ℕ | ∃ v ∈ (SNew : Set V), v ∈ Set.range (R m).1}
    have htouched_fin : touched.Finite := by
      have hsub : touched ⊆ ⋃ v ∈ (SNew : Set V), {m : ℕ | v ∈ Set.range (R m).1} :=
        fun m ⟨v, hv, hvr⟩ ↦ Set.mem_biUnion hv hvr
      refine (Set.Finite.biUnion SNew.finite_toSet (fun v _ ↦ ?_)).subset hsub
      exact Set.Subsingleton.finite (fun m₁ hm₁ m₂ hm₂ ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hRdisj hne) hm₁ hm₂)
    let Pool' : Set ℕ := st.Pool \ ({idxNew} ∪ touched)
    have hPool'_inf : Pool'.Infinite :=
      st.hPool_inf.sdiff ((Set.finite_singleton idxNew).union htouched_fin)
    let S' : Fin (k + 2) → Finset V := Fin.snoc st.S SNew
    have hS'_last : S' (Fin.last (k + 1)) = SNew := by simp [S']
    have hS'_cast : ∀ (a : Fin (k + 2)) (ha : a.1 < k + 1), S' a = st.S ⟨a.1, ha⟩ := by
      intro a ha
      let b : Fin (k + 1) := ⟨a.1, ha⟩
      have h : a = b.castSucc := Fin.ext rfl
      change S' a = st.S b
      rw [h]; simp [S']
    have hidx'_last : idx' (Fin.last (k + 1)) = idxNew := by simp [idx']
    have hidx'_cast : ∀ (a : Fin (k + 2)) (ha : a.1 < k + 1), idx' a = st.idx ⟨a.1, ha⟩ := by
      intro a ha
      let b : Fin (k + 1) := ⟨a.1, ha⟩
      have h : a = b.castSucc := Fin.ext rfl
      change idx' a = st.idx b
      rw [h]; simp [idx']
    let lo' : ∀ i j : Fin (k + 2), j ≤ i → ℕ := fun i j h ↦
      if hi : i = Fin.last (k + 1) then loNew j
      else st.lo ⟨i.1, by
          have := i.2; have : i.1 ≠ k + 1 := fun heq ↦ hi (Fin.ext heq); omega⟩
        ⟨j.1, by
          have := i.2; have : j.1 ≤ i.1 := h
          have : i.1 ≠ k + 1 := fun heq ↦ hi (Fin.ext heq); omega⟩
        (show (⟨j.1, _⟩ : Fin (k + 1)) ≤ ⟨i.1, _⟩ from h)
    let hi' : ∀ i j : Fin (k + 2), j ≤ i → ℕ := fun i j h ↦
      if hi : i = Fin.last (k + 1) then hiNew j
      else st.hi ⟨i.1, by
          have := i.2; have : i.1 ≠ k + 1 := fun heq ↦ hi (Fin.ext heq); omega⟩
        ⟨j.1, by
          have := i.2; have : j.1 ≤ i.1 := h
          have : i.1 ≠ k + 1 := fun heq ↦ hi (Fin.ext heq); omega⟩
        (show (⟨j.1, _⟩ : Fin (k + 1)) ≤ ⟨i.1, _⟩ from h)
    refine ⟨{
      idx := idx'
      S := S'
      lo := lo'
      hi := hi'
      Pool := Pool'
      hidx_inj := hidx'_inj
      hS_conn := fun i ↦ by
        by_cases hi : i.1 = k + 1
        · rw [show i = Fin.last (k + 1) from Fin.ext hi, hS'_last]
          exact hSNew_conn
        · have hi_lt : i.1 < k + 1 := by omega
          rw [hS'_cast i hi_lt]; exact st.hS_conn ⟨i.1, hi_lt⟩
      hS_disj := fun i₁ i₂ hne ↦ by
        dsimp only
        by_cases h1 : i₁.1 = k + 1 <;> by_cases h2 : i₂.1 = k + 1
        · exact (hne (Fin.ext (h1.trans h2.symm))).elim
        · have h2lt : i₂.1 < k + 1 := by omega
          rw [show i₁ = Fin.last (k + 1) from Fin.ext h1, hS'_last, hS'_cast i₂ h2lt]
          exact (hSNew_disj ⟨i₂.1, h2lt⟩).symm
        · have h1lt : i₁.1 < k + 1 := by omega
          rw [hS'_cast i₁ h1lt, show i₂ = Fin.last (k + 1) from Fin.ext h2, hS'_last]
          exact hSNew_disj ⟨i₁.1, h1lt⟩
        · have h1lt : i₁.1 < k + 1 := by omega
          have h2lt : i₂.1 < k + 1 := by omega
          rw [hS'_cast i₁ h1lt, hS'_cast i₂ h2lt]
          exact st.hS_disj (fun heq ↦ hne (Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) heq)))
      hS_int := fun i j h ↦ by
        by_cases hil : i = Fin.last (k + 1)
        · subst hil
          simp only [lo', hi', ↓reduceDIte, hS'_last]
          exact ⟨hlo_le_hi j, hSNew_int j⟩
        · have hi_lt : i.1 < k + 1 := by
            have := i.2; have : i.1 ≠ k + 1 := fun heq ↦ hil (Fin.ext heq); omega
          have hj_lt : j.1 < k + 1 := by have : j.1 ≤ i.1 := h; omega
          simp only [lo', hi', hil, ↓reduceDIte, hS'_cast i hi_lt, hidx'_cast j hj_lt]
          exact st.hS_int ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
            (show (⟨j.1, hj_lt⟩ : Fin (k + 1)) ≤ ⟨i.1, hi_lt⟩ from h)
      hS_avoid := fun i j hij ↦ by
        have hi_lt : i.1 < k + 1 := by omega
        rw [hS'_cast i hi_lt]
        by_cases hj : j.1 = k + 1
        · rw [show j = Fin.last (k + 1) from Fin.ext hj, hidx'_last]
          exact ((st.hPool_spec idxNew hidxNew_mem).2 ⟨i.1, hi_lt⟩).symm
        · have hj_lt : j.1 < k + 1 := by omega
          rw [hidx'_cast j hj_lt]
          exact st.hS_avoid ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩
            (show (⟨i.1, hi_lt⟩ : Fin (k + 1)) < ⟨j.1, hj_lt⟩ from hij)
      hhi_lo := fun i₁ i₂ j h₁ h₂ h12 ↦ by
        have hi₁_lt : i₁.1 < k + 1 := by omega
        have hi₁_ne : i₁ ≠ Fin.last (k + 1) := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        have hj_lt : j.1 < k + 1 := by have : j.1 ≤ i₁.1 := h₁; omega
        by_cases hi₂l : i₂ = Fin.last (k + 1)
        · subst hi₂l
          simp only [lo', hi', hi₁_ne, ↓reduceDIte]
          have hlo_eq : loNew j = loNew (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc :=
            congrArg loNew (Fin.ext rfl)
          rw [hlo_eq]
          have hle_last : st.hi ⟨i₁.1, hi₁_lt⟩ ⟨j.1, hj_lt⟩
              (show (⟨j.1, hj_lt⟩ : Fin (k + 1)) ≤ ⟨i₁.1, hi₁_lt⟩ from h₁) ≤
              st.hi (Fin.last k) ⟨j.1, hj_lt⟩ (Fin.le_last _) := by
            by_cases heq : (⟨i₁.1, hi₁_lt⟩ : Fin (k + 1)) = Fin.last k
            · simp only [heq]; exact le_rfl
            · have hlt : (⟨i₁.1, hi₁_lt⟩ : Fin (k + 1)) < Fin.last k :=
                lt_of_le_of_ne (Fin.le_last _) heq
              exact le_trans (le_of_lt (st.hhi_lo _ (Fin.last k) _ _ (Fin.le_last _) hlt))
                (st.hS_int (Fin.last k) _ (Fin.le_last _)).1
          exact lt_of_le_of_lt hle_last (hhi_lt_loNew ⟨j.1, hj_lt⟩)
        · simp only [lo', hi', hi₁_ne, hi₂l, ↓reduceDIte]
          have hi₂_lt : i₂.1 < k + 1 := by
            have := i₂.2; have : i₂.1 ≠ k + 1 := fun h ↦ hi₂l (Fin.ext h); omega
          exact st.hhi_lo ⟨i₁.1, hi₁_lt⟩ ⟨i₂.1, hi₂_lt⟩ ⟨j.1, hj_lt⟩
            (show (⟨j.1, hj_lt⟩ : Fin (k + 1)) ≤ ⟨i₁.1, hi₁_lt⟩ from h₁)
            (show (⟨j.1, hj_lt⟩ : Fin (k + 1)) ≤ ⟨i₂.1, hi₂_lt⟩ from h₂)
            (show (⟨i₁.1, hi₁_lt⟩ : Fin (k + 1)) < ⟨i₂.1, hi₂_lt⟩ from h12)
      hPool_inf := hPool'_inf
      hPool_spec := fun m hm ↦ ⟨fun j ↦ by
        by_cases hj : j.1 = k + 1
        · rw [show j = Fin.last (k + 1) from Fin.ext hj]; simp only [idx', Fin.snoc_last]
          exact fun h ↦ hm.2 (.inl h)
        · have hj_lt : j.1 < k + 1 := by omega
          rw [show j = (⟨j.1, hj_lt⟩ : Fin (k + 1)).castSucc from Fin.ext rfl]
          simp only [idx', Fin.snoc_castSucc]; exact (st.hPool_spec m hm.1).1 ⟨j.1, hj_lt⟩,
        fun i ↦ by
          by_cases hi : i.1 = k + 1
          · rw [show i = Fin.last (k + 1) from Fin.ext hi]; simp only [S', Fin.snoc_last]
            rw [Set.disjoint_left]
            exact fun v hvr hvS ↦ hm.2 (.inr ⟨v, hvS, hvr⟩)
          · have hi_lt : i.1 < k + 1 := by omega
            rw [show i = (⟨i.1, hi_lt⟩ : Fin (k + 1)).castSucc from Fin.ext rfl]
            simp only [S', Fin.snoc_castSucc]; exact (st.hPool_spec m hm.1).2 ⟨i.1, hi_lt⟩⟩
    }, fun i ↦ by simp [idx'], fun i ↦ by simp [S'],
      fun i j h ↦ by
        have hne : i.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last i
        simp [lo', hi', hne]⟩
  let pst : ∀ k, PoolState G R k := Nat.rec hP0 (fun k prev ↦ (hPstep k prev).choose)
  have hpst_idx : ∀ {j k} (h : j ≤ k), (pst k).idx ⟨j, by omega⟩ = (pst j).idx (Fin.last j) := by
    intro j k h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rfl
    | succ d ih =>
      exact ((hPstep (j + d) (pst (j + d))).choose_spec.1 ⟨j, by omega⟩).trans
        (ih (Nat.le_add_right j d))
  have hpst_S : ∀ {i k} (h : i ≤ k), (pst k).S ⟨i, by omega⟩ = (pst i).S (Fin.last i) := by
    intro i k h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => rfl
    | succ d ih =>
      exact ((hPstep (i + d) (pst (i + d))).choose_spec.2.1 ⟨i, by omega⟩).trans
        (ih (Nat.le_add_right i d))
  let lo : ∀ i j, j ≤ i → ℕ := fun i j h ↦
    (pst i).lo (Fin.last i) ⟨j, by omega⟩ (show (⟨j, by omega⟩ : Fin (i + 1)) ≤ Fin.last i from h)
  let hi : ∀ i j, j ≤ i → ℕ := fun i j h ↦
    (pst i).hi (Fin.last i) ⟨j, by omega⟩ (show (⟨j, by omega⟩ : Fin (i + 1)) ≤ Fin.last i from h)
  have hpst_lo_hi : ∀ {i j k} (hij : j ≤ i) (hik : i ≤ k),
      (pst k).lo ⟨i, by omega⟩ ⟨j, by omega⟩
          (show (⟨j, by omega⟩ : Fin (k + 1)) ≤ ⟨i, by omega⟩ from hij) = lo i j hij ∧
      (pst k).hi ⟨i, by omega⟩ ⟨j, by omega⟩
          (show (⟨j, by omega⟩ : Fin (k + 1)) ≤ ⟨i, by omega⟩ from hij) = hi i j hij := by
    intro i j k hij hik
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih =>
      have hst := (hPstep (i + d) (pst (i + d))).choose_spec.2.2
        ⟨i, by omega⟩ ⟨j, by omega⟩
        (show (⟨j, by omega⟩ : Fin (i + d + 1)) ≤ ⟨i, by omega⟩ from hij)
      have ih' := ih (Nat.le_add_right i d)
      exact ⟨hst.1.trans ih'.1, hst.2.trans ih'.2⟩
  refine ⟨{
    r := fun j ↦ R ((pst j).idx (Fin.last j))
    S := fun i ↦ (pst i).S (Fin.last i)
    lo := lo
    hi := hi
    hr_disj := fun j₁ j₂ hne ↦ by
      let k := max j₁ j₂
      apply hRdisj
      rw [← hpst_idx (le_max_left j₁ j₂), ← hpst_idx (le_max_right j₁ j₂)]
      exact fun h ↦ hne (congrArg Fin.val ((pst k).hidx_inj h))
    hS_conn := fun i ↦ (pst i).hS_conn (Fin.last i)
    hS_disj := fun i₁ i₂ hne ↦ by
      dsimp only
      let k := max i₁ i₂
      rw [← hpst_S (le_max_left i₁ i₂), ← hpst_S (le_max_right i₁ i₂)]
      exact (pst k).hS_disj (fun h ↦ hne (congrArg Fin.val h))
    hS_int := fun i j h ↦ by
      have h1 := (pst i).hS_int (Fin.last i) ⟨j, by omega⟩
        (show (⟨j, by omega⟩ : Fin (i + 1)) ≤ Fin.last i from h)
      rwa [hpst_idx h] at h1
    hS_avoid := fun i j hij ↦ by
      have h1 := (pst j).hS_avoid ⟨i, by omega⟩ (Fin.last j)
        (show (⟨i, by omega⟩ : Fin (j + 1)) < Fin.last j from hij)
      rwa [hpst_S (le_of_lt hij)] at h1
    hhi_lo := fun {i₁ i₂ j} h₁ h₂ h12 ↦ by
      have h1 := (pst i₂).hhi_lo ⟨i₁, by omega⟩ (Fin.last i₂) ⟨j, by omega⟩
        (show (⟨j, by omega⟩ : Fin (i₂ + 1)) ≤ ⟨i₁, by omega⟩ from h₁)
        (show (⟨j, by omega⟩ : Fin (i₂ + 1)) ≤ Fin.last i₂ from h₂)
        (show (⟨i₁, by omega⟩ : Fin (i₂ + 1)) < Fin.last i₂ from h12)
      rwa [(hpst_lo_hi h₁ (le_of_lt h12)).2] at h1
  }⟩

/-! ### 3. Quotient Tree Family and Color-0 / Color-2 Constructions -/

/-- Quotient graph and spanning tree at each level `k` of a `RayPoolDecomp`. -/
private structure QuotientTreeFamily (D : RayPoolDecomp G) where
  Vk : ℕ → Type u
  inl : ∀ k, Fin (k + 1) → Vk k
  inl_inj : ∀ k, Function.Injective (inl k)
  π : ∀ k, {v : V // v ∈ (D.S k : Set V)} → Vk k
  Q : ∀ k, SimpleGraph (Vk k)
  τ : ∀ k, SimpleGraph (Vk k)
  hπ_inl_iff : ∀ k (x : {v : V // v ∈ (D.S k : Set V)}) (j : Fin (k + 1)),
    π k x = inl k j ↔ x.1 ∈ Set.range (D.r j.1).1
  hπ_fib_conn : ∀ k (w : Vk k),
    (G.induce {v : V | ∃ hv : v ∈ (D.S k : Set V), π k ⟨v, hv⟩ = w}).Connected
  hQ_adj : ∀ k x y, (Q k).Adj x y →
    ∃ (u v : {w : V // w ∈ (D.S k : Set V)}), π k u = x ∧ π k v = y ∧ G.Adj u.1 v.1
  hτ_le : ∀ k, τ k ≤ Q k
  hτ_tree : ∀ k, (τ k).IsTree

private noncomputable def QuotientTreeFamily.tPath {G : SimpleGraph V} {D : RayPoolDecomp G}
    (F : QuotientTreeFamily G D) (k : ℕ) (x y : F.Vk k) : (F.τ k).Walk x y :=
  ((F.hτ_tree k).existsUnique_path x y).choose

private lemma QuotientTreeFamily.tPath_symm {G : SimpleGraph V} {D : RayPoolDecomp G}
    (F : QuotientTreeFamily G D) (k : ℕ) (x y : F.Vk k) :
    (F.tPath k x y).reverse = F.tPath k y x :=
  isTree_path_symm (F.hτ_tree k) x y

private lemma QuotientTreeFamily.tPath_dropUntil {G : SimpleGraph V} {D : RayPoolDecomp G}
    (F : QuotientTreeFamily G D) {k : ℕ} [DecidableEq (F.Vk k)] {x y z : F.Vk k}
    (hz : z ∈ (F.tPath k x y).support) :
    (F.tPath k x y).dropUntil z hz = F.tPath k z y :=
  isTree_path_dropUntil (F.hτ_tree k) hz

private noncomputable def buildQuotientTreeFamily (D : RayPoolDecomp G) :
    QuotientTreeFamily G D := by
  classical
  let Vk (k : ℕ) : Type u :=
    ULift (Fin (k + 1)) ⊕
      {v : V // v ∈ (D.S k : Set V) ∧ ∀ j : Fin (k + 1), v ∉ Set.range (D.r j.1).1}
  let inl (k : ℕ) (j : Fin (k + 1)) : Vk k := Sum.inl (ULift.up j)
  let π (k : ℕ) (x : {v : V // v ∈ (D.S k : Set V)}) : Vk k :=
    if h : ∃ j : Fin (k + 1), x.1 ∈ Set.range (D.r j.1).1 then inl k h.choose
    else Sum.inr ⟨x.1, x.2, fun j hj ↦ h ⟨j, hj⟩⟩
  have hπ_inl_iff : ∀ k (x : {v : V // v ∈ (D.S k : Set V)}) (j : Fin (k + 1)),
      π k x = inl k j ↔ x.1 ∈ Set.range (D.r j.1).1 := by
    intro k x j
    constructor
    · intro h
      by_cases hex : ∃ j' : Fin (k + 1), x.1 ∈ Set.range (D.r j'.1).1
      · simp only [π, hex, ↓reduceDIte] at h
        have hch : hex.choose = j := by cases h; rfl
        rw [← hch]; exact hex.choose_spec
      · simp only [π, inl, hex, ↓reduceDIte, reduceCtorEq] at h
    · intro hx
      have hex : ∃ j' : Fin (k + 1), x.1 ∈ Set.range (D.r j'.1).1 := ⟨j, hx⟩
      simp only [π, hex, ↓reduceDIte]
      refine congrArg (inl k) ?_
      by_contra hne
      exact Set.disjoint_left.mp (D.hr_disj (fun h ↦ hne (Fin.ext h))) hex.choose_spec hx
  have hπ_fib_conn : ∀ k (w : Vk k),
      (G.induce {v : V | ∃ hv : v ∈ (D.S k : Set V), π k ⟨v, hv⟩ = w}).Connected := by
    intro k w
    cases w with
    | inl j =>
      obtain ⟨j⟩ := j
      have hj : j.1 ≤ k := by omega
      have hset : {v : V | ∃ hv : v ∈ (D.S k : Set V), π k ⟨v, hv⟩ = inl k j} =
          (D.r j.1).1 '' Set.Icc (D.lo k j.1 hj) (D.hi k j.1 hj) := by
        rw [← (D.hS_int k j.1 hj).2]
        ext v
        exact ⟨fun ⟨hv, hπ⟩ ↦ ⟨hv, (hπ_inl_iff k ⟨v, hv⟩ j).mp hπ⟩,
          fun ⟨hv, hr⟩ ↦ ⟨hv, (hπ_inl_iff k ⟨v, hv⟩ j).mpr hr⟩⟩
      change (G.induce {v : V | ∃ hv : v ∈ (D.S k : Set V), π k ⟨v, hv⟩ = inl k j}).Connected
      rw [hset]
      exact (D.r j.1).connected_induce_Icc (D.hS_int k j.1 hj).1
    | inr u =>
      have hset : {v : V | ∃ hv : v ∈ (D.S k : Set V), π k ⟨v, hv⟩ = Sum.inr u} = {u.1} := by
        ext v
        constructor
        · rintro ⟨hv, hπ⟩
          by_cases hex : ∃ j : Fin (k + 1), v ∈ Set.range (D.r j.1).1
          · simp only [π, inl, hex, ↓reduceDIte, reduceCtorEq] at hπ
          · simp only [π, hex, ↓reduceDIte] at hπ
            cases hπ; rfl
        · rintro rfl
          refine ⟨u.2.1, ?_⟩
          have hnot : ¬ ∃ j : Fin (k + 1), u.1 ∈ Set.range (D.r j.1).1 :=
            fun ⟨j, hj⟩ ↦ u.2.2 j hj
          simp only [π, hnot, ↓reduceDIte]
      rw [hset]
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨u.1, rfl⟩⟩⟩
      rw [Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)]
  let Q (k : ℕ) : SimpleGraph (Vk k) :=
    { Adj := fun x y ↦ x ≠ y ∧ ∃ (u v : {w : V // w ∈ (D.S k : Set V)}),
        π k u = x ∧ π k v = y ∧ G.Adj u.1 v.1
      symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, huv⟩ ↦ ⟨hne.symm, v, u, hv, hu, huv.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hQ_conn : ∀ k, (Q k).Connected := by
    intro k
    have hπ_surj : Function.Surjective (π k) := fun w ↦ by
      obtain ⟨v, hvS, hvw⟩ := (hπ_fib_conn k w).nonempty
      exact ⟨⟨v, hvS⟩, hvw⟩
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨inl k ⟨0, Nat.zero_lt_succ k⟩⟩⟩
    obtain ⟨u, rfl⟩ := hπ_surj x
    obtain ⟨v, rfl⟩ := hπ_surj y
    obtain ⟨p⟩ := D.hS_conn k u v
    induction p with
    | nil => exact .refl _
    | @cons a b _ hadj _ ih =>
      by_cases hab : π k a = π k b
      · exact hab ▸ ih
      · have hq : (Q k).Adj (π k a) (π k b) := ⟨hab, a, b, rfl, rfl, hadj⟩
        exact hq.reachable.trans ih
  exact
    { Vk := Vk
      inl := inl
      inl_inj := fun _ _ _ h ↦ by cases h; rfl
      π := π
      Q := Q
      τ := fun k ↦ (hQ_conn k).exists_isTree_le.choose
      hπ_inl_iff := hπ_inl_iff
      hπ_fib_conn := hπ_fib_conn
      hQ_adj := fun _ _ _ h ↦ h.2
      hτ_le := fun k ↦ (hQ_conn k).exists_isTree_le.choose_spec.1
      hτ_tree := fun k ↦ (hQ_conn k).exists_isTree_le.choose_spec.2 }

/-- Sparse subsequence `g` and level sequence `kn` ensuring `h (g (n + 1)) > kn n`. -/
private def sparseIndex (seq h : ℕ → ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (0, seq (h 0 + 1)) (fun _ p ↦ (p.2 + 1, seq (h (p.2 + 1) + 1)))

private lemma sparseIndex_spec {seq h : ℕ → ℕ} (hseq : StrictMono seq) (hh : StrictMono h) :
    let g := fun n ↦ (sparseIndex seq h n).1
    let kn := fun n ↦ (sparseIndex seq h n).2
    (∀ n, kn n = seq (h (g n) + 1)) ∧
    StrictMono g ∧ StrictMono kn ∧
    (∀ n, h (g n) < kn n) ∧
    (∀ {n j}, n < j → kn n < h (g j)) := by
  let g := fun n ↦ (sparseIndex seq h n).1
  let kn := fun n ↦ (sparseIndex seq h n).2
  have hkn_eq : ∀ n, kn n = seq (h (g n) + 1) := fun n ↦ by cases n <;> rfl
  have hstep : ∀ n, g (n + 1) = kn n + 1 := fun _ ↦ rfl
  have hlt : ∀ n, h (g n) < kn n := fun n ↦ by
    have h1 : h (g n) + 1 ≤ seq (h (g n) + 1) := hseq.id_le _
    have h2 : kn n = seq (h (g n) + 1) := hkn_eq n
    omega
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ (fun n ↦ by
    have h1 : g n ≤ h (g n) := hh.id_le (g n)
    have h2 : h (g n) < kn n := hlt n
    have h3 : g (n + 1) = kn n + 1 := hstep n
    omega)
  have hkn_mono : StrictMono kn := strictMono_nat_of_lt_succ (fun n ↦ by
    rw [hkn_eq n, hkn_eq (n + 1)]
    have h1 : h (g n) < h (g (n + 1)) := hh (hg_mono (Nat.lt_succ_self n))
    exact hseq (by omega))
  refine ⟨hkn_eq, hg_mono, hkn_mono, hlt, fun {n j} hnj ↦ ?_⟩
  have h1 : g (n + 1) ≤ g j := hg_mono.monotone (by omega)
  have h2 : g (n + 1) ≤ h (g (n + 1)) := hh.id_le _
  have h3 : h (g (n + 1)) ≤ h (g j) := hh.monotone h1
  have h4 : g (n + 1) = kn n + 1 := hstep n
  change kn n < h (g j)
  omega

/-- Color 0 (star-like tree betweenness) yields a countably infinite clique minor. -/
private lemma hasInfiniteCliqueMinor_of_color0 {D : RayPoolDecomp G}
    (F : QuotientTreeFamily G D) {seq h : ℕ → ℕ} (hseq : StrictMono seq) (hh : StrictMono h)
    (havoid : ∀ n (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : h c < n),
      F.inl (seq n) ⟨h b, by
          have : n ≤ seq n := hseq.id_le n; have := hh hbc; omega⟩ ∉
        (F.tPath (seq n)
          (F.inl (seq n) ⟨h a, by
            have : n ≤ seq n := hseq.id_le n; have := hh (lt_trans hab hbc); omega⟩)
          (F.inl (seq n) ⟨h c, by
            have : n ≤ seq n := hseq.id_le n; omega⟩)).support ∧
      F.inl (seq n) ⟨h a, by
          have : n ≤ seq n := hseq.id_le n; have := hh (lt_trans hab hbc); omega⟩ ∉
        (F.tPath (seq n)
          (F.inl (seq n) ⟨h b, by
            have : n ≤ seq n := hseq.id_le n; have := hh hbc; omega⟩)
          (F.inl (seq n) ⟨h c, by
            have : n ≤ seq n := hseq.id_le n; omega⟩)).support) :
    G.HasInfiniteCliqueMinor := by
  classical
  let g := fun n ↦ (sparseIndex seq h n).1
  let kn := fun n ↦ (sparseIndex seq h n).2
  have hspec := sparseIndex_spec hseq hh
  have hkn_eq : ∀ n, kn n = seq (h (g n) + 1) := hspec.1
  have hg_mono : StrictMono g := hspec.2.1
  have hkn_mono : StrictMono kn := hspec.2.2.1
  have hhg_lt_kn : ∀ n, h (g n) < kn n := hspec.2.2.2.1
  have hhg_gt_kn : ∀ {n j}, n < j → kn n < h (g j) := hspec.2.2.2.2
  let vtx : ∀ n (i : ℕ), i ≤ n → F.Vk (kn n) := fun n i hi ↦
    F.inl (kn n) ⟨h (g i), by
      have := hh.monotone (hg_mono.monotone hi); have := hhg_lt_kn n; omega⟩
  have hvtx_ne : ∀ n {i j} (hi : i ≤ n) (hj : j ≤ n), i ≠ j → vtx n i hi ≠ vtx n j hj := by
    intro n i j hi hj hij heq
    have := F.inl_inj (kn n) heq
    exact hij (hg_mono.injective (hh.injective (congrArg Fin.val this)))
  have hpath_avoid : ∀ n (i j : ℕ) (hi : i < n) (hj : j < n), j ≠ i →
      vtx n j (le_of_lt hj) ∉
        (F.tPath (kn n) (vtx n n le_rfl) (vtx n i (le_of_lt hi))).support := by
    intro n i j hi hj hji hmem
    have hsymm : vtx n j (le_of_lt hj) ∈
        (F.tPath (kn n) (vtx n i (le_of_lt hi)) (vtx n n le_rfl)).support := by
      rw [← F.tPath_symm, Walk.support_reverse, List.mem_reverse]
      exact hmem
    have hM : kn n = seq (h (g n) + 1) := hkn_eq n
    have hgn : h (g n) < h (g n) + 1 := Nat.lt_succ_self _
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (a b c : ℕ)
        (ha : a ≤ k₁) (hb : b ≤ k₁) (hc : c ≤ k₁),
        F.inl k₁ ⟨b, by omega⟩ ∈
          (F.tPath k₁ (F.inl k₁ ⟨a, by omega⟩) (F.inl k₁ ⟨c, by omega⟩)).support →
        F.inl k₂ ⟨b, by omega⟩ ∈
          (F.tPath k₂ (F.inl k₂ ⟨a, by omega⟩) (F.inl k₂ ⟨c, by omega⟩)).support := by
      rintro k _ rfl _ _ _ _ _ _ hm; exact hm
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have h0 := (havoid (h (g n) + 1) (g j) (g i) (g n) (hg_mono hlt) (hg_mono hi) hgn).2
      exact h0 (hcast (kn n) (seq (h (g n) + 1)) hM (h (g i)) (h (g j)) (h (g n))
        (by have := hh (hg_mono hi); have := hhg_lt_kn n; omega)
        (by have := hh (hg_mono hj); have := hhg_lt_kn n; omega)
        (le_of_lt (hhg_lt_kn n)) hsymm)
    · have h0 := (havoid (h (g n) + 1) (g i) (g j) (g n) (hg_mono hgt) (hg_mono hj) hgn).1
      exact h0 (hcast (kn n) (seq (h (g n) + 1)) hM (h (g i)) (h (g j)) (h (g n))
        (by have := hh (hg_mono hi); have := hhg_lt_kn n; omega)
        (by have := hh (hg_mono hj); have := hhg_lt_kn n; omega)
        (le_of_lt (hhg_lt_kn n)) hsymm)
  let T (n : ℕ) : Set (F.Vk (kn n)) :=
    {w | (w = vtx n n le_rfl ∨ ∃ (i : ℕ) (hi : i < n),
        w ∈ (F.tPath (kn n) (vtx n n le_rfl) (vtx n i (le_of_lt hi))).support) ∧
      ∀ (i : ℕ) (hi : i < n), w ≠ vtx n i (le_of_lt hi)}
  have hvtx_n_mem : ∀ n, vtx n n le_rfl ∈ T n := fun n ↦
    ⟨.inl rfl, fun i hi ↦ hvtx_ne n le_rfl (le_of_lt hi) (by omega)⟩
  have hT_adj : ∀ n (i : ℕ) (hi : i < n),
      ∃ u ∈ T n, (F.Q (kn n)).Adj u (vtx n i (le_of_lt hi)) := by
    intro n i hi
    let p := F.tPath (kn n) (vtx n n le_rfl) (vtx n i (le_of_lt hi))
    have hne : vtx n n le_rfl ≠ vtx n i (le_of_lt hi) := hvtx_ne n le_rfl (le_of_lt hi) (by omega)
    have hfirst : ∀ {a b : F.Vk (kn n)} (q : (F.τ (kn n)).Walk a b), a ≠ b →
        ∃ u ∈ q.support, (F.τ (kn n)).Adj a u := by
      rintro a b (_ | ⟨hadj, rest⟩) hab
      · exact (hab rfl).elim
      · exact ⟨_, List.mem_cons_of_mem _ rest.start_mem_support, hadj⟩
    obtain ⟨u, hu_rev, hadj⟩ := hfirst p.reverse hne.symm
    have hu_mem : u ∈ p.support := by
      rw [Walk.support_reverse, List.mem_reverse] at hu_rev; exact hu_rev
    have hu_T : u ∈ T n := ⟨.inr ⟨i, hi, hu_mem⟩, fun j hj ↦ by
      by_cases hji : j = i
      · subst hji; exact hadj.ne.symm
      · exact fun heq ↦ hpath_avoid n i j hi hj hji (heq ▸ hu_mem)⟩
    exact ⟨u, hu_T, F.hτ_le (kn n) hadj.symm⟩
  let B' (n : ℕ) : Set V := {v : V | ∃ hv : v ∈ (D.S (kn n) : Set V), F.π (kn n) ⟨v, hv⟩ ∈ T n}
  have hlo_mem_B' : ∀ n,
      (D.r (h (g n))).1 (D.lo (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))) ∈ B' n := by
    intro n
    have hvS : (D.r (h (g n))).1 (D.lo (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))) ∈
        (D.S (kn n) : Set V) := by
      have hmem : (D.r (h (g n))).1 (D.lo (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))) ∈
          (D.r (h (g n))).1 '' Set.Icc (D.lo (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n)))
            (D.hi (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))) :=
        ⟨_, ⟨le_rfl, (D.hS_int (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))).1⟩, rfl⟩
      rw [← (D.hS_int (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))).2] at hmem
      exact hmem.1
    refine ⟨hvS, ?_⟩
    rw [(F.hπ_inl_iff (kn n) ⟨_, hvS⟩ ⟨h (g n), by have := hhg_lt_kn n; omega⟩).mpr ⟨_, rfl⟩]
    exact hvtx_n_mem n
  have hB'_conn : ∀ n, (G.induce (B' n)).Connected := by
    intro n
    let root : {v : V // v ∈ B' n} := ⟨_, hlo_mem_B' n⟩
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨root⟩⟩
    have hreach_root : ∀ x : {v : V // v ∈ B' n}, (G.induce (B' n)).Reachable x root := by
      intro x
      obtain ⟨hxS, hxT⟩ := x.2
      have hwalkQ : ∃ q : (F.Q (kn n)).Walk (F.π (kn n) ⟨x.1, hxS⟩) (vtx n n le_rfl),
          ∀ w ∈ q.support, w ∈ T n := by
        rcases hxT.1 with heq | ⟨i, hi, hmem⟩
        · exact ⟨Walk.copy Walk.nil heq.symm rfl, fun w hw ↦ by
            simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hw
            exact hw ▸ heq ▸ hxT⟩
        · let p := F.tPath (kn n) (vtx n n le_rfl) (vtx n i (le_of_lt hi))
          let pre := (p.takeUntil _ hmem).reverse
          refine ⟨pre.mapLe (F.hτ_le (kn n)), fun w hw ↦ ?_⟩
          rw [Walk.support_mapLe_eq_support] at hw
          have hw_pre : w ∈ (p.takeUntil _ hmem).support := by
            rw [Walk.support_reverse, List.mem_reverse] at hw; exact hw
          have hwp : w ∈ p.support := Walk.support_takeUntil_subset_support p hmem hw_pre
          refine ⟨.inr ⟨i, hi, hwp⟩, fun j hj heq ↦ ?_⟩
          by_cases hji : j = i
          · subst j
            have hp : p.IsPath := ((F.hτ_tree (kn n)).existsUnique_path _ _).choose_spec.1
            exact Walk.endpoint_notMem_support_takeUntil hp hmem (hxT.2 i hi).symm (heq ▸ hw_pre)
          · exact hpath_avoid n i j hi hj hji (heq ▸ hwp)
      obtain ⟨q, hqT⟩ := hwalkQ
      have hroot_π : F.π (kn n) ⟨root.1, root.2.1⟩ = vtx n n le_rfl :=
        (F.hπ_inl_iff (kn n) ⟨root.1, root.2.1⟩ ⟨h (g n), by have := hhg_lt_kn n; omega⟩).mpr
          ⟨_, rfl⟩
      obtain ⟨qG, hqG⟩ := liftWalk_of_connected_fibers G (F.π (kn n)) (F.Q (kn n))
        (F.hQ_adj (kn n)) (F.hπ_fib_conn (kn n)) q rfl hroot_π
      exact ⟨liftWalkInduce qG (fun z hz ↦ by
        obtain ⟨hzS, hzw⟩ := hqG z hz; exact ⟨hzS, hqT _ hzw⟩)⟩
    exact (hreach_root x).trans (hreach_root y).symm
  let Branch : ℕ → Set V := fun n ↦ Set.range (D.r (h (g n))).1 ∪ B' n
  refine ⟨Branch, fun n ↦ ⟨(D.r (h (g n))).1 0, .inl ⟨0, rfl⟩⟩, fun n ↦ ?_,
    fun n₁ n₂ hne ↦ ?_, fun n₁ n₂ hadj ↦ ?_⟩
  · let mid : {v : V // v ∈ Branch n} :=
      ⟨(D.r (h (g n))).1 (D.lo (kn n) (h (g n)) (le_of_lt (hhg_lt_kn n))), .inl ⟨_, rfl⟩⟩
    refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨mid⟩⟩
    have hreach_mid : ∀ x : {v : V // v ∈ Branch n}, (G.induce (Branch n)).Reachable x mid := by
      intro x
      rcases x.2 with hxR | hxB
      · obtain ⟨p⟩ := (D.r (h (g n))).connected_induce_range ⟨x.1, hxR⟩ ⟨mid.1, ⟨_, rfl⟩⟩
        let ι : G.induce (Set.range (D.r (h (g n))).1) →g G.induce (Branch n) :=
          { toFun := fun a ↦ ⟨a.1, .inl a.2⟩, map_rel' := id }
        exact ⟨p.map ι⟩
      · obtain ⟨p⟩ := hB'_conn n ⟨x.1, hxB⟩ ⟨mid.1, hlo_mem_B' n⟩
        let ι : G.induce (B' n) →g G.induce (Branch n) :=
          { toFun := fun a ↦ ⟨a.1, .inr a.2⟩, map_rel' := id }
        exact ⟨p.map ι⟩
    exact (hreach_mid x).trans (hreach_mid y).symm
  · have hB'_disj_ray : ∀ a b, a ≠ b → Disjoint (B' a) (Set.range (D.r (h (g b))).1) := by
      intro a b hab
      rw [Set.disjoint_left]
      rintro v ⟨hvS, hvT⟩ hvr
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Set.disjoint_left.mp (D.hS_avoid (kn a) (h (g b)) (hhg_gt_kn hlt)) hvS hvr
      · have hπ := (F.hπ_inl_iff (kn a) ⟨v, hvS⟩ ⟨h (g b), by
          have := hh (hg_mono hgt); have := hhg_lt_kn a; omega⟩).mpr hvr
        exact hvT.2 b hgt hπ
    dsimp only [Branch]
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨D.hr_disj (fun heq ↦ hne (hg_mono.injective (hh.injective heq))),
      (hB'_disj_ray n₂ n₁ hne.symm).symm⟩,
      ⟨hB'_disj_ray n₁ n₂ hne,
        (D.hS_disj (hkn_mono.injective.ne hne)).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)⟩⟩
  · have hex_lt : ∀ {a b}, a < b → ∃ x ∈ Branch a, ∃ y ∈ Branch b, G.Adj x y := by
      intro a b hab
      obtain ⟨u, huT, hadjQ⟩ := hT_adj b a hab
      obtain ⟨x', y', hx', hy', hxy⟩ := F.hQ_adj (kn b) _ _ hadjQ
      have hy_ray : y'.1 ∈ Set.range (D.r (h (g a))).1 :=
        (F.hπ_inl_iff (kn b) y' ⟨h (g a), by
          have := hh (hg_mono hab); have := hhg_lt_kn b; omega⟩).mp hy'
      exact ⟨y'.1, .inl hy_ray, x'.1, .inr ⟨x'.2, hx'.symm ▸ huT⟩, hxy.symm⟩
    rcases lt_or_gt_of_ne (hadj : n₁ ≠ n₂) with hlt | hgt
    · exact hex_lt hlt
    · obtain ⟨y, hy, x, hx, hyx⟩ := hex_lt hgt
      exact ⟨x, hx, y, hy, hyx.symm⟩

/-- Color 2 (linear tree betweenness) yields a clean subdivided `BrickWall G`. -/
private lemma exists_brickWall_of_color2 {D : RayPoolDecomp G}
    (F : QuotientTreeFamily G D) {seq h : ℕ → ℕ} (hseq : StrictMono seq) (hh : StrictMono h)
    (hbetw : ∀ n (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : h c < n),
      F.inl (seq n) ⟨h b, by
          have : n ≤ seq n := hseq.id_le n; have := hh hbc; omega⟩ ∈
        (F.tPath (seq n)
          (F.inl (seq n) ⟨h a, by
            have : n ≤ seq n := hseq.id_le n; have := hh (lt_trans hab hbc); omega⟩)
          (F.inl (seq n) ⟨h c, by
            have : n ≤ seq n := hseq.id_le n; omega⟩)).support) :
    Nonempty (BrickWall G) := by
  classical
  let g := fun n ↦ (sparseIndex seq h n).1
  let kn := fun n ↦ (sparseIndex seq h n).2
  have hspec := sparseIndex_spec hseq hh
  have hkn_eq : ∀ n, kn n = seq (h (g n) + 1) := hspec.1
  have hg_mono : StrictMono g := hspec.2.1
  have hkn_mono : StrictMono kn := hspec.2.2.1
  have hhg_lt_kn : ∀ n, h (g n) < kn n := hspec.2.2.2.1
  have hhg_gt_kn : ∀ {n j}, n < j → kn n < h (g j) := hspec.2.2.2.2
  let ray : ℕ → G.Ray := fun y ↦ D.r (h (g y))
  have hray_disj : Pairwise (fun y₁ y₂ ↦ Disjoint (Set.range (ray y₁).1) (Set.range (ray y₂).1)) :=
    fun y₁ y₂ hne ↦ D.hr_disj (fun heq ↦ hne (hg_mono.injective (hh.injective heq)))
  let vtx : ∀ x y : ℕ, y ≤ x → F.Vk (kn x) := fun x y hy ↦
    F.inl (kn x) ⟨h (g y), by
      have := hh.monotone (hg_mono.monotone hy); have := hhg_lt_kn x; omega⟩
  have hvtx_ne : ∀ x {y₁ y₂} (h₁ : y₁ ≤ x) (h₂ : y₂ ≤ x),
      y₁ ≠ y₂ → vtx x y₁ h₁ ≠ vtx x y₂ h₂ := by
    intro x y₁ y₂ h₁ h₂ hne heq
    exact hne (hg_mono.injective (hh.injective (congrArg Fin.val (F.inl_inj (kn x) heq))))
  have hbetw_x : ∀ {x a b c : ℕ} (ha : a < b) (hb : b < c) (hc : c ≤ x),
      vtx x b (by omega) ∈ (F.tPath (kn x) (vtx x a (by omega)) (vtx x c hc)).support := by
    intro x a b c ha hb hc
    have hM : kn x = seq (h (g x) + 1) := hkn_eq x
    have hgc : h (g c) < h (g x) + 1 := by
      have := hh.monotone (hg_mono.monotone hc); omega
    have h0 := hbetw (h (g x) + 1) (g a) (g b) (g c) (hg_mono ha) (hg_mono hb) hgc
    have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (u v w : ℕ)
        (hu : u ≤ k₁) (hv : v ≤ k₁) (hw : w ≤ k₁),
        F.inl k₁ ⟨v, by omega⟩ ∈
          (F.tPath k₁ (F.inl k₁ ⟨u, by omega⟩) (F.inl k₁ ⟨w, by omega⟩)).support →
        F.inl k₂ ⟨v, by omega⟩ ∈
          (F.tPath k₂ (F.inl k₂ ⟨u, by omega⟩) (F.inl k₂ ⟨w, by omega⟩)).support := by
      rintro k _ rfl _ _ _ _ _ _ hm; exact hm
    exact hcast (seq (h (g x) + 1)) (kn x) hM.symm (h (g a)) (h (g b)) (h (g c))
      (by have := hh.monotone (hg_mono.monotone (show a ≤ x by omega)); have := hhg_lt_kn x; omega)
      (by have := hh.monotone (hg_mono.monotone (show b ≤ x by omega)); have := hhg_lt_kn x; omega)
      (by have := hh.monotone (hg_mono.monotone hc); have := hhg_lt_kn x; omega) h0
  have hseg_int_avoid_vtx : ∀ {x y z : ℕ} (hy : y < x) (hz : z ≤ x), z ≠ y → z ≠ y + 1 →
      vtx x z hz ∉ (F.tPath (kn x) (vtx x y (le_of_lt hy)) (vtx x (y + 1) hy)).support := by
    intro x y z hy hz hzy hzy1
    by_cases hlt : z < y
    · exact isTree_not_mem_path_of_between (F.hτ_tree (kn x))
        (hbetw_x hlt (Nat.lt_succ_self y) hy) (hvtx_ne x hz (le_of_lt hy) hzy)
    · have hgt : y + 1 < z := by omega
      have hnot := isTree_not_mem_path_of_between (F.hτ_tree (kn x))
        (by rw [← isTree_path_symm (F.hτ_tree (kn x)), Walk.support_reverse, List.mem_reverse]
            exact hbetw_x (Nat.lt_succ_self y) hgt hz)
        (hvtx_ne x hz hy hzy1)
      rwa [← F.tPath_symm, Walk.support_reverse, List.mem_reverse]
  have hseg_int_disjoint : ∀ {x y₁ y₂ : ℕ} (h₁ : y₁ < x) (h₂ : y₂ < x), y₁ ≠ y₂ →
      ∀ w ∈ (F.tPath (kn x) (vtx x y₁ (le_of_lt h₁)) (vtx x (y₁ + 1) h₁)).support,
      w ≠ vtx x y₁ (le_of_lt h₁) → w ≠ vtx x (y₁ + 1) h₁ →
      w ∉ (F.tPath (kn x) (vtx x y₂ (le_of_lt h₂)) (vtx x (y₂ + 1) h₂)).support := by
    intro x y₁ y₂ h₁ h₂ hne w hw hw1 hw2 hw'
    have hdisj_lt : ∀ {a b : ℕ} (ha : a < x) (hb : b < x), a < b →
        ∀ u ∈ (F.tPath (kn x) (vtx x a (le_of_lt ha)) (vtx x (a + 1) ha)).support,
        u ∈ (F.tPath (kn x) (vtx x b (le_of_lt hb)) (vtx x (b + 1) hb)).support →
        u = vtx x (a + 1) ha ∧ b = a + 1 := by
      intro a b ha hb hab u hua hub
      have hm1 := hbetw_x (Nat.lt_succ_self a) (by omega : a + 1 < b + 1) hb
      have hub_drop : u ∈ (F.tPath (kn x) (vtx x (a + 1) ha) (vtx x (b + 1) hb)).support := by
        by_cases hba1 : b = a + 1
        · subst hba1; exact hub
        · have hm2 := hbetw_x (by omega : a + 1 < b) (Nat.lt_succ_self b) hb
          rw [← F.tPath_dropUntil hm2] at hub
          exact Walk.support_dropUntil_subset_support _ hm2 hub
      have hua_rev : u ∈
          (F.tPath (kn x) (vtx x (a + 1) ha) (vtx x a (le_of_lt ha))).support := by
        rw [← F.tPath_symm, Walk.support_reverse, List.mem_reverse]
        exact hua
      have hueq : u = vtx x (a + 1) ha :=
        isTree_eq_of_mem_both_branches (F.hτ_tree (kn x)) hm1 hua_rev hub_drop
      refine ⟨hueq, ?_⟩
      by_contra hba1
      exact hseg_int_avoid_vtx hb ha (by omega) (by omega) (hueq ▸ hub)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw2 (hdisj_lt h₁ h₂ hlt w hw hw').1
    · obtain ⟨heq, h12⟩ := hdisj_lt h₂ h₁ hgt w hw' hw
      subst h12; exact hw1 heq
  have hle_kn : ∀ {x y : ℕ}, y ≤ x → h (g y) ≤ kn x := fun hy ↦
    le_of_lt (lt_of_le_of_lt (hh.monotone (hg_mono.monotone hy)) (hhg_lt_kn _))
  have hlift_vert : ∀ (x y : ℕ) (hy : y < x),
      ∃ (a b : ℕ) (p : G.Walk ((ray y).1 a) ((ray (y + 1)).1 b)),
        a ∈ Set.Icc (D.lo (kn x) (h (g y)) (hle_kn (le_of_lt hy)))
                    (D.hi (kn x) (h (g y)) (hle_kn (le_of_lt hy))) ∧
        b ∈ Set.Icc (D.lo (kn x) (h (g (y + 1))) (hle_kn hy))
                    (D.hi (kn x) (h (g (y + 1))) (hle_kn hy)) ∧
        p.IsPath ∧
        ∀ z ∈ p.support, z ≠ (ray y).1 a → z ≠ (ray (y + 1)).1 b →
          ∃ (hz : z ∈ (D.S (kn x) : Set V)),
            F.π (kn x) ⟨z, hz⟩ ∈
              (F.tPath (kn x) (vtx x y (le_of_lt hy)) (vtx x (y + 1) hy)).support ∧
            F.π (kn x) ⟨z, hz⟩ ≠ vtx x y (le_of_lt hy) ∧
            F.π (kn x) ⟨z, hz⟩ ≠ vtx x (y + 1) hy := by
    intro x y hy
    let pT := F.tPath (kn x) (vtx x y (le_of_lt hy)) (vtx x (y + 1) hy)
    have hpT_path : pT.IsPath := ((F.hτ_tree (kn x)).existsUnique_path _ _).choose_spec.1
    have hne_end : vtx x y (le_of_lt hy) ≠ vtx x (y + 1) hy := hvtx_ne x (le_of_lt hy) hy (by omega)
    rcases walk_decompose_of_ne pT hpT_path hne_end with hadj | ⟨w₁, w₂, mid, hadj₁, hadj₂, hmid⟩
    · obtain ⟨u₀, v₁, hu₀, hv₁, huv₁⟩ := F.hQ_adj (kn x) _ _ (F.hτ_le (kn x) hadj)
      have hu₀_Icc : ∃ a ∈ Set.Icc (D.lo (kn x) (h (g y)) (hle_kn (le_of_lt hy)))
          (D.hi (kn x) (h (g y)) (hle_kn (le_of_lt hy))), (ray y).1 a = u₀.1 := by
        have hmem : u₀.1 ∈ (D.S (kn x) : Set V) ∩ Set.range (ray y).1 :=
          ⟨u₀.2, (F.hπ_inl_iff (kn x) u₀
            ⟨h (g y), by have := hle_kn (le_of_lt hy); omega⟩).mp hu₀⟩
        rwa [(D.hS_int (kn x) (h (g y)) (hle_kn (le_of_lt hy))).2] at hmem
      have hv₁_Icc : ∃ b ∈ Set.Icc (D.lo (kn x) (h (g (y + 1))) (hle_kn hy))
          (D.hi (kn x) (h (g (y + 1))) (hle_kn hy)), (ray (y + 1)).1 b = v₁.1 := by
        have hmem : v₁.1 ∈ (D.S (kn x) : Set V) ∩ Set.range (ray (y + 1)).1 :=
          ⟨v₁.2, (F.hπ_inl_iff (kn x) v₁
            ⟨h (g (y + 1)), by have hle : h (g (y + 1)) ≤ kn x := hle_kn hy; omega⟩).mp hv₁⟩
        rwa [(D.hS_int (kn x) (h (g (y + 1))) (hle_kn hy)).2] at hmem
      obtain ⟨a, ha_Icc, ha_eq⟩ := hu₀_Icc
      obtain ⟨b, hb_Icc, hb_eq⟩ := hv₁_Icc
      have hab : G.Adj ((ray y).1 a) ((ray (y + 1)).1 b) := by rw [ha_eq, hb_eq]; exact huv₁
      refine ⟨a, b, Walk.cons hab Walk.nil, ha_Icc, hb_Icc,
        by simp [Walk.cons_isPath_iff, hab.ne], fun z hz hza hzb ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact (hza rfl).elim
      · exact (hzb rfl).elim
    · obtain ⟨u₀, v₁, hu₀, hv₁, huv₁⟩ := F.hQ_adj (kn x) _ _ (F.hτ_le (kn x) hadj₁)
      obtain ⟨ulast, vlast, hulast, hvlast, huvLast⟩ :=
        F.hQ_adj (kn x) _ _ (F.hτ_le (kn x) hadj₂)
      have hu₀_Icc : ∃ a ∈ Set.Icc (D.lo (kn x) (h (g y)) (hle_kn (le_of_lt hy)))
          (D.hi (kn x) (h (g y)) (hle_kn (le_of_lt hy))), (ray y).1 a = u₀.1 := by
        have hmem : u₀.1 ∈ (D.S (kn x) : Set V) ∩ Set.range (ray y).1 :=
          ⟨u₀.2, (F.hπ_inl_iff (kn x) u₀
            ⟨h (g y), by have := hle_kn (le_of_lt hy); omega⟩).mp hu₀⟩
        rwa [(D.hS_int (kn x) (h (g y)) (hle_kn (le_of_lt hy))).2] at hmem
      have hvlast_Icc : ∃ b ∈ Set.Icc (D.lo (kn x) (h (g (y + 1))) (hle_kn hy))
          (D.hi (kn x) (h (g (y + 1))) (hle_kn hy)), (ray (y + 1)).1 b = vlast.1 := by
        have hmem : vlast.1 ∈ (D.S (kn x) : Set V) ∩ Set.range (ray (y + 1)).1 :=
          ⟨vlast.2, (F.hπ_inl_iff (kn x) vlast
            ⟨h (g (y + 1)), by have hle : h (g (y + 1)) ≤ kn x := hle_kn hy; omega⟩).mp hvlast⟩
        rwa [(D.hS_int (kn x) (h (g (y + 1))) (hle_kn hy)).2] at hmem
      obtain ⟨a, ha_Icc, ha_eq⟩ := hu₀_Icc
      obtain ⟨b, hb_Icc, hb_eq⟩ := hvlast_Icc
      let midQ : (F.Q (kn x)).Walk w₁ w₂ := mid.mapLe (F.hτ_le (kn x))
      obtain ⟨qMid, hqMid⟩ := liftWalk_of_connected_fibers G (F.π (kn x)) (F.Q (kn x))
        (F.hQ_adj (kn x)) (F.hπ_fib_conn (kn x)) midQ hv₁ hulast
      let qP := qMid.toPath
      have hqP_int : ∀ z ∈ qP.1.support, ∃ (hz : z ∈ (D.S (kn x) : Set V)),
          F.π (kn x) ⟨z, hz⟩ ∈ pT.support ∧
          F.π (kn x) ⟨z, hz⟩ ≠ vtx x y (le_of_lt hy) ∧
          F.π (kn x) ⟨z, hz⟩ ≠ vtx x (y + 1) hy := fun z hz ↦ by
        obtain ⟨hzS, hzw⟩ := hqMid z (Walk.support_toPath_subset_support qMid hz)
        rw [Walk.support_mapLe_eq_support] at hzw
        exact ⟨hzS, hmid _ hzw⟩
      have ha_not_qP : (ray y).1 a ∉ qP.1.support := fun hmem ↦ by
        obtain ⟨hzS, -, hne1, -⟩ := hqP_int _ hmem
        exact hne1 ((F.hπ_inl_iff (kn x) ⟨_, hzS⟩
          ⟨h (g y), by have := hle_kn (le_of_lt hy); omega⟩).mpr ⟨a, rfl⟩)
      have hb_not_qP : (ray (y + 1)).1 b ∉ qP.1.support := fun hmem ↦ by
        obtain ⟨hzS, -, -, hne2⟩ := hqP_int _ hmem
        exact hne2 ((F.hπ_inl_iff (kn x) ⟨_, hzS⟩
          ⟨h (g (y + 1)), by have hle : h (g (y + 1)) ≤ kn x := hle_kn hy; omega⟩).mpr ⟨b, rfl⟩)
      have hab_ne : (ray y).1 a ≠ (ray (y + 1)).1 b := fun heq ↦
        Set.disjoint_left.mp (hray_disj (by omega : y ≠ y + 1)) ⟨a, rfl⟩ ⟨b, heq.symm⟩
      have hadj_start : G.Adj ((ray y).1 a) v₁.1 := by rw [ha_eq]; exact huv₁
      have hadj_end : G.Adj ulast.1 ((ray (y + 1)).1 b) := by rw [hb_eq]; exact huvLast
      let fullWalk : G.Walk ((ray y).1 a) ((ray (y + 1)).1 b) :=
        Walk.cons hadj_start (qP.1.concat hadj_end)
      have hfull_path : fullWalk.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, Walk.support_concat, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton]
          rintro (h1 | h2)
          · exact ha_not_qP h1
          · exact hab_ne h2
        · rw [List.nodup_append]
          refine ⟨qP.2.support_nodup, List.nodup_singleton _, fun z hz₁ w hw₂ ↦ ?_⟩
          rw [List.mem_singleton] at hw₂
          exact fun heq ↦ hb_not_qP (hw₂ ▸ heq ▸ hz₁)
      refine ⟨a, b, fullWalk, ha_Icc, hb_Icc, hfull_path, fun z hz hza hzb ↦ ?_⟩
      simp only [fullWalk, Walk.support_cons, Walk.support_concat, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hmid' | rfl
      · exact (hza rfl).elim
      · exact hqP_int z hmid'
      · exact (hzb rfl).elim
  choose aIdx bIdx vertP haIcc hbIcc hvertPath hvertInt using hlift_vert
  let uUp : ℕ → ℕ → ℕ := fun x y ↦
    if hy : y < x then aIdx x y hy
    else if hy2 : y ≤ x then D.lo (kn x) (h (g y)) (hle_kn hy2)
    else 0
  let uDown : ℕ → ℕ → ℕ := fun x y ↦
    if hy : 0 < y ∧ y ≤ x then bIdx x (y - 1) (by omega)
    else if hy2 : y ≤ x then D.lo (kn x) (h (g y)) (hle_kn hy2)
    else 0
  have huUp_Icc : ∀ x y (hy : y ≤ x),
      uUp x y ∈ Set.Icc (D.lo (kn x) (h (g y)) (hle_kn hy))
        (D.hi (kn x) (h (g y)) (hle_kn hy)) := by
    intro x y hy
    by_cases hlt : y < x
    · simp only [uUp, hlt, ↓reduceDIte]; exact haIcc x y hlt
    · simp only [uUp, hlt, hy, ↓reduceDIte]; exact ⟨le_rfl, (D.hS_int (kn x) (h (g y)) _).1⟩
  have huDown_Icc : ∀ x y (hy : y ≤ x),
      uDown x y ∈ Set.Icc (D.lo (kn x) (h (g y)) (hle_kn hy))
        (D.hi (kn x) (h (g y)) (hle_kn hy)) := by
    intro x y hy
    dsimp only [uDown]
    split_ifs with h1
    · have heq : y - 1 + 1 = y := by omega
      have hb := hbIcc x (y - 1) (by omega)
      simpa only [heq] using hb
    · exact ⟨le_rfl, (D.hS_int (kn x) (h (g y)) _).1⟩
  have huUp_eq : ∀ x y (hy : y < x), uUp x y = aIdx x y hy := fun x y hy ↦ by simp [uUp, hy]
  have huDown_eq : ∀ x y (hy : y < x), uDown x (y + 1) = bIdx x y hy := fun x y hy ↦ by
    have hpos : 0 < y + 1 ∧ y + 1 ≤ x := ⟨Nat.succ_pos y, hy⟩
    simp [uDown, hpos]
  refine ⟨{
    ray := ray
    ray_disjoint := hray_disj
    uUp := uUp
    uDown := uDown
    window_strictMono := fun x y hy ↦ by
      have h1 := huUp_Icc x y hy
      have h2 := huDown_Icc x y hy
      have h3 := huUp_Icc (x + 1) y (by omega)
      have h4 := huDown_Icc (x + 1) y (by omega)
      have hstep := D.hhi_lo (hle_kn hy) (hle_kn (by omega : y ≤ x + 1))
        (hkn_mono (Nat.lt_succ_self x))
      exact lt_of_le_of_lt (max_le h2.2 h1.2) (lt_of_lt_of_le hstep (le_min h4.1 h3.1))
    vert := fun x y hy ↦ (vertP x y hy).copy
      (congrArg (ray y).1 (huUp_eq x y hy).symm)
      (congrArg (ray (y + 1)).1 (huDown_eq x y hy).symm)
    vert_isPath := fun x y hy ↦ (Walk.isPath_copy _ _ _).mpr (hvertPath x y hy)
    vert_int_disjoint_ray := fun x y hy z hz hza hzb w hw ↦ by
      have hz' : z ∈ (vertP x y hy).support := by simpa using hz
      obtain ⟨hzS, hπmem, hπne1, hπne2⟩ :=
        hvertInt x y hy z hz' (by rwa [← huUp_eq x y hy]) (by rwa [← huDown_eq x y hy])
      by_cases hwx : w ≤ x
      · have hπw : F.π (kn x) ⟨z, hzS⟩ = vtx x w hwx :=
          (F.hπ_inl_iff (kn x) ⟨z, hzS⟩ ⟨h (g w), by have := hle_kn hwx; omega⟩).mpr hw
        have hwy : w ≠ y := fun heq ↦ by subst heq; exact hπne1 hπw
        have hwy1 : w ≠ y + 1 := fun heq ↦ by subst heq; exact hπne2 hπw
        exact hseg_int_avoid_vtx hy hwx hwy hwy1 (hπw ▸ hπmem)
      · exact Set.disjoint_left.mp (D.hS_avoid (kn x) (h (g w)) (hhg_gt_kn (by omega))) hzS hw
    vert_int_disjoint_vert := fun x y x' y' hy hy' hne z hz hza hzb hz' ↦ by
      have hzP : z ∈ (vertP x y hy).support := by simpa using hz
      have hzP' : z ∈ (vertP x' y' hy').support := by simpa using hz'
      obtain ⟨hzS, hπmem, hπne1, hπne2⟩ :=
        hvertInt x y hy z hzP (by rwa [← huUp_eq x y hy]) (by rwa [← huDown_eq x y hy])
      have hzS' : z ∈ (D.S (kn x') : Set V) := by
        by_cases h1 : z = (ray y').1 (aIdx x' y' hy')
        · rw [h1]
          have hmem : (ray y').1 (aIdx x' y' hy') ∈
              (ray y').1 '' Set.Icc (D.lo (kn x') (h (g y')) (hle_kn (le_of_lt hy')))
                (D.hi (kn x') (h (g y')) (hle_kn (le_of_lt hy'))) :=
            ⟨aIdx x' y' hy', haIcc x' y' hy', rfl⟩
          rw [← (D.hS_int (kn x') (h (g y')) (hle_kn (le_of_lt hy'))).2] at hmem
          exact hmem.1
        · by_cases h2 : z = (ray (y' + 1)).1 (bIdx x' y' hy')
          · rw [h2]
            have hmem : (ray (y' + 1)).1 (bIdx x' y' hy') ∈
                (ray (y' + 1)).1 '' Set.Icc (D.lo (kn x') (h (g (y' + 1))) (hle_kn hy'))
                  (D.hi (kn x') (h (g (y' + 1))) (hle_kn hy')) :=
              ⟨bIdx x' y' hy', hbIcc x' y' hy', rfl⟩
            rw [← (D.hS_int (kn x') (h (g (y' + 1))) (hle_kn hy')).2] at hmem
            exact hmem.1
          · exact (hvertInt x' y' hy' z hzP' h1 h2).1
      by_cases hxx' : x = x'
      · subst hxx'
        have hyy' : y ≠ y' := fun heq ↦ hne (Prod.ext rfl heq)
        by_cases h1 : z = (ray y').1 (aIdx x y' hy')
        · have hπw : F.π (kn x) ⟨z, hzS⟩ = vtx x y' (le_of_lt hy') :=
            (F.hπ_inl_iff (kn x) ⟨z, hzS⟩
              ⟨h (g y'), by have := hle_kn (le_of_lt hy'); omega⟩).mpr ⟨aIdx x y' hy', h1.symm⟩
          by_cases h3 : y' = y + 1
          · subst h3; exact hπne2 hπw
          · exact hseg_int_avoid_vtx hy (le_of_lt hy') hyy'.symm h3 (hπw ▸ hπmem)
        · by_cases h2 : z = (ray (y' + 1)).1 (bIdx x y' hy')
          · have hπw : F.π (kn x) ⟨z, hzS⟩ = vtx x (y' + 1) hy' :=
              (F.hπ_inl_iff (kn x) ⟨z, hzS⟩
                ⟨h (g (y' + 1)), by have hle : h (g (y' + 1)) ≤ kn x := hle_kn hy'; omega⟩).mpr
                ⟨bIdx x y' hy', h2.symm⟩
            by_cases h3 : y' + 1 = y
            · subst h3; exact hπne1 hπw
            · exact hseg_int_avoid_vtx hy hy' h3 (by omega) (hπw ▸ hπmem)
          · obtain ⟨_, hπmem', -, -⟩ := hvertInt x y' hy' z hzP' h1 h2
            exact hseg_int_disjoint hy hy' hyy' _ hπmem hπne1 hπne2 hπmem'
      · exact Set.disjoint_left.mp (D.hS_disj (hkn_mono.injective.ne hxx')) hzS hzS'
  }⟩

/-- **Main Dichotomy of `ThomassenHalfGrid`**: In a connected locally finite graph $G$ with a
thick end $\omega$, either $G$ contains a countably infinite clique minor $K_\infty$, or $G$
contains a clean subdivided brick half-wall `BrickWall G`. -/
theorem hasInfiniteCliqueMinor_or_exists_brickWall_of_isThick [G.LocallyFinite]
    (hconn : G.Connected) {ω : G.GraphEnd} (hthick : ω.IsThick) :
    G.HasInfiniteCliqueMinor ∨ Nonempty (BrickWall G) := by
  classical
  obtain ⟨R, hRω, hRdisj⟩ := exists_pairwise_disjoint_rays_of_isThick G hconn hthick
  obtain ⟨D⟩ := exists_rayPoolDecomp G R hRω hRdisj
  let F := buildQuotientTreeFamily G D
  let Betw (k a b c : ℕ) : Prop :=
    ∃ (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k),
      F.inl k ⟨b, by omega⟩ ∈
        (F.tPath k (F.inl k ⟨a, by omega⟩) (F.inl k ⟨c, by omega⟩)).support
  obtain ⟨seq, BetwInf, hseq_mono, hBetw_agree⟩ := diagonalize_triples Betw
  let col3 (a b c : ℕ) : Fin 4 :=
    if BetwInf b a c then 1
    else if BetwInf a b c then 2
    else if BetwInf a c b then 3
    else 0
  obtain ⟨col, h, hh_mono, hh_const⟩ := ramsey_three col3
  have hBetw_tree : ∀ {a b c M : ℕ} (ha : a < M) (hb : b < M) (hc : c < M),
      (BetwInf a b c ↔
        F.inl (seq M) ⟨b, by have : M ≤ seq M := hseq_mono.id_le M; omega⟩ ∈
          (F.tPath (seq M) (F.inl (seq M) ⟨a, by have : M ≤ seq M := hseq_mono.id_le M; omega⟩)
            (F.inl (seq M) ⟨c, by have : M ≤ seq M := hseq_mono.id_le M; omega⟩)).support) := by
    intro a b c M ha hb hc
    rw [← hBetw_agree M a ha b hb c hc M le_rfl]
    have hMle : M ≤ seq M := hseq_mono.id_le M
    exact ⟨fun ⟨_, _, _, hm⟩ ↦ hm, fun hm ↦ ⟨by omega, by omega, by omega, hm⟩⟩
  fin_cases col
  · -- Color 0 -> `G.HasInfiniteCliqueMinor`.
    left
    refine hasInfiniteCliqueMinor_of_color0 G F hseq_mono hh_mono (fun n a b c hab hbc hcn ↦ ?_)
    have h0 := hh_const a b c hab hbc
    simp only [col3] at h0
    have ha : h a < n := lt_trans (hh_mono (lt_trans hab hbc)) hcn
    have hb : h b < n := lt_trans (hh_mono hbc) hcn
    split_ifs at h0 with h1 h2 h3
    · simp at h0
    · simp at h0
    · simp at h0
    · exact ⟨mt (hBetw_tree ha hb hcn).mpr h2, mt (hBetw_tree hb ha hcn).mpr h1⟩
  · -- Color 1 -> 4-vertex tree contradiction.
    exfalso
    have h1 : ∀ {a b c}, a < b → b < c → BetwInf (h b) (h a) (h c) := fun hab hbc ↦ by
      have hc := hh_const _ _ _ hab hbc
      simp only [col3] at hc
      split_ifs at hc with h1'
      · exact h1'
      all_goals simp at hc
    let M := h 3 + 1
    have hm : ∀ i ≤ 3, h i < M := fun i hi ↦ by have := hh_mono.monotone hi; omega
    have h012 := (hBetw_tree (hm 1 (by omega)) (hm 0 (by omega)) (hm 2 (by omega))).mp
      (h1 (by omega : 0 < 1) (by omega : 1 < 2))
    have h013 := (hBetw_tree (hm 1 (by omega)) (hm 0 (by omega)) (hm 3 (by omega))).mp
      (h1 (by omega : 0 < 1) (by omega : 1 < 3))
    have h123 := (hBetw_tree (hm 2 (by omega)) (hm 1 (by omega)) (hm 3 (by omega))).mp
      (h1 (by omega : 1 < 2) (by omega : 2 < 3))
    have heq := isTree_eq_of_mem_both_branches (F.hτ_tree (seq M)) h123 h012 h013
    exact absurd (hh_mono.injective (congrArg Fin.val (F.inl_inj (seq M) heq))) (by omega)
  · -- Color 2 -> `Nonempty (BrickWall G)`.
    right
    refine exists_brickWall_of_color2 G F hseq_mono hh_mono (fun n a b c hab hbc hcn ↦ ?_)
    have h2 : BetwInf (h a) (h b) (h c) := by
      have hc := hh_const a b c hab hbc
      simp only [col3] at hc
      split_ifs at hc with _ h2'
      · simp at hc
      · exact h2'
      all_goals simp at hc
    have ha : h a < n := lt_trans (hh_mono (lt_trans hab hbc)) hcn
    have hb : h b < n := lt_trans (hh_mono hbc) hcn
    exact (hBetw_tree ha hb hcn).mp h2
  · -- Color 3 -> 4-vertex tree contradiction.
    exfalso
    have h3 : ∀ {a b c}, a < b → b < c → BetwInf (h a) (h c) (h b) := fun hab hbc ↦ by
      have hc := hh_const _ _ _ hab hbc
      simp only [col3] at hc
      split_ifs at hc with _ _ h3'
      · simp at hc
      · simp at hc
      · exact h3'
      · simp at hc
    let M := h 3 + 1
    have hm : ∀ i ≤ 3, h i < M := fun i hi ↦ by have := hh_mono.monotone hi; omega
    have hMle : M ≤ seq M := hseq_mono.id_le M
    have h0m : h 0 < M := hm 0 (by omega)
    have h1m : h 1 < M := hm 1 (by omega)
    have h2m : h 2 < M := hm 2 (by omega)
    have h3m : h 3 < M := hm 3 le_rfl
    have h021 := (hBetw_tree h0m h2m h1m).mp (h3 (by omega : 0 < 1) (by omega : 1 < 2))
    have h032 := (hBetw_tree h0m h3m h2m).mp (h3 (by omega : 0 < 2) (by omega : 2 < 3))
    have h132 := (hBetw_tree h1m h3m h2m).mp (h3 (by omega : 1 < 2) (by omega : 2 < 3))
    have h230 : F.inl (seq M) ⟨h 3, by omega⟩ ∈
        (F.tPath (seq M) (F.inl (seq M) ⟨h 2, by omega⟩)
          (F.inl (seq M) ⟨h 0, by omega⟩)).support := by
      rw [← F.tPath_symm, Walk.support_reverse, List.mem_reverse]
      exact h032
    have h231 : F.inl (seq M) ⟨h 3, by omega⟩ ∈
        (F.tPath (seq M) (F.inl (seq M) ⟨h 2, by omega⟩)
          (F.inl (seq M) ⟨h 1, by omega⟩)).support := by
      rw [← F.tPath_symm, Walk.support_reverse, List.mem_reverse]
      exact h132
    have heq := isTree_eq_of_mem_both_branches (F.hτ_tree (seq M)) h021 h230 h231
    exact absurd (hh_mono.injective (congrArg Fin.val (F.inl_inj (seq M) heq))) (by omega)

end HalfGridConstruction

end SimpleGraph
