module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

/-!
# Locally Finite Rays, Separation Lattices, and Thomassen–Woess Finiteness

Under standard Lean axioms, separation and end infrastructure for locally finite connected graphs:

1. **Locally finite balls and rays**: finiteness of graph metric balls, König-style ray
   extraction in infinite connected graphs and infinite complement components, and realization of
   compatible `ComponentCompl` families as `SimpleGraph.GraphEnd`.
2. **Separation lattice, submodularity, and automorphism action**: partial order `HLe`,
   nesting/crossing predicates `HNest`/`SepCrosses`, meet/join operations `hInf`/`hSup`,
   submodularity of separator cardinality, crossing double-counting, and the automorphism action
   `hMap`.
3. **Thomassen–Woess finiteness of tight separations**: induction on separator order proving that
   only finitely many tight separations of order at most $k$ contain a given vertex $v$, yielding
   finitely many tight separations separating two vertices, finite crossing, and finite
   automorphism orbits under quasi-transitivity.
-/

@[expose] public section

namespace SimpleGraph

universe u

section BallsAndRays

variable {V : Type u} {G : SimpleGraph V}

/-- Every open ball of finite natural radius in a locally finite graph is finite. -/
theorem finite_ball [G.LocallyFinite] (v : V) (n : ℕ) : (G.ball v (n : ℕ∞)).Finite := by
  induction n with
  | zero =>
    change (G.ball v 0).Finite
    rw [ball_zero]; exact Set.finite_empty
  | succ n ih =>
    cases n with
    | zero =>
      change (G.ball v 1).Finite
      rw [ball_one]; exact Set.finite_singleton v
    | succ m =>
      have hsub : G.ball v ((m + 2 : ℕ) : ℕ∞) ⊆
          G.ball v ((m + 1 : ℕ) : ℕ∞) ∪
            ⋃ u ∈ G.ball v ((m + 1 : ℕ) : ℕ∞), G.neighborSet u := by
        intro x hx
        rw [mem_ball] at hx
        by_cases hle : G.edist x v < ((m + 1 : ℕ) : ℕ∞)
        · exact Or.inl hle
        · right
          have hne : G.edist x v ≠ ⊤ := ne_top_of_lt hx
          obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
          cases p with
          | nil =>
            simp only [Walk.length_nil, Nat.cast_zero] at hp
            exact (hle (by rw [← hp]; norm_cast; omega)).elim
          | @cons _ w _ hxw q =>
            refine Set.mem_iUnion₂.mpr ⟨w, ?_, hxw.symm⟩
            rw [mem_ball]
            have hq : G.edist w v ≤ (q.length : ℕ∞) := G.edist_le q
            simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one] at hp
            have hlt : (q.length : ℕ∞) + 1 < ((m + 2 : ℕ) : ℕ∞) := hp.symm ▸ hx
            have hqlt : q.length < m + 1 := by
              have : q.length + 1 < m + 2 := by exact_mod_cast hlt
              omega
            exact hq.trans_lt (by exact_mod_cast hqlt)
      exact (ih.union (ih.biUnion fun u _ ↦ Set.toFinite (G.neighborSet u))).subset hsub

/-- Every infinite walk that visits every vertex only finitely often contains a ray as a
subsequence. -/
theorem exists_ray_of_walk_eventually_notMem {w : ℕ → V} (hadj : ∀ n, G.Adj (w n) (w (n + 1)))
    (hfin : ∀ v : V, {n : ℕ | w n = v}.Finite) :
    ∃ r : G.Ray, ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ r.1 n = w m := by
  classical
  let lastOcc : ℕ → ℕ := fun k ↦ sSup {m : ℕ | w m = w k}
  have hlast_mem (k : ℕ) : w (lastOcc k) = w k :=
    Nat.sSup_mem ⟨k, rfl⟩ (hfin (w k)).bddAbove
  have hlast_ge (k : ℕ) : k ≤ lastOcc k :=
    le_csSup (hfin (w k)).bddAbove (rfl : w k = w k)
  have hlast_max (k m : ℕ) (hm : lastOcc k < m) : w m ≠ w k := fun heq ↦
    not_lt_of_ge (le_csSup (hfin (w k)).bddAbove heq) hm
  let idx : ℕ → ℕ := Nat.rec (lastOcc 0) fun _ prev ↦ lastOcc (prev + 1)
  have hidx_mono : ∀ n, idx n < idx (n + 1) := fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (idx n)) (hlast_ge (idx n + 1))
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ hidx_mono
  have hidx_ge : ∀ n, n ≤ idx n := fun n ↦ by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hidx_mono n))
  have hr_adj : ∀ n, G.Adj (w (idx n)) (w (idx (n + 1))) := fun n ↦ by
    change G.Adj (w (idx n)) (w (lastOcc (idx n + 1)))
    rw [hlast_mem]; exact hadj (idx n)
  have hr_inj : Function.Injective (fun n ↦ w (idx n)) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · rcases lt_or_eq_of_le (not_lt.mp hlt) with hba | rfl
      · exact (this hab.symm hba).symm
      · rfl
    have hgt : idx a < idx b := hidx_strict hlt
    cases a with
    | zero => exact (hlast_max 0 (idx b) hgt (hab.symm.trans (hlast_mem 0))).elim
    | succ a =>
      exact (hlast_max (idx a + 1) (idx b) hgt (hab.symm.trans (hlast_mem (idx a + 1)))).elim
  exact ⟨⟨fun n ↦ w (idx n), hr_inj, hr_adj⟩, fun n ↦ ⟨idx n, hidx_ge n, rfl⟩⟩

/-- In a locally finite preconnected graph, removing any finite set `K` leaves finitely many
connected components. -/
theorem hFinite_compCompl [G.LocallyFinite] (hpre : G.Preconnected)
    {K : Set V} (hK : K.Finite) : Finite (G.ComponentCompl K) := by
  have : Fact G.Preconnected := ⟨hpre⟩
  have hEq : (hK.toFinset : Set V) = K := hK.coe_toFinset
  rw [← hEq]
  exact G.componentCompl_finite hK.toFinset

/-- Every `ComponentCompl` induces a connected subgraph of `G`. -/
theorem ComponentCompl.connected_induce {K : Set V} (C : G.ComponentCompl K) :
    (G.induce (C : Set V)).Connected := by
  classical
  obtain ⟨v₀, hv₀, rfl⟩ := C.exists_eq_mk
  refine (connected_iff _).mpr ⟨?_, ⟨⟨v₀, G.componentComplMk_mem hv₀⟩⟩⟩
  rintro ⟨a, ha, haEq⟩ ⟨b, hb, hbEq⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (haEq.trans hbEq.symm)
  have hsupp : ∀ z ∈ p.support, z.1 ∈ G.componentComplMk hv₀ := by
    intro z hz
    refine ⟨z.2, ?_⟩
    rw [← haEq]
    exact (ConnectedComponent.eq.mpr (p.takeUntil z hz).reachable).symm
  let ι : (G.induce Kᶜ).induce {z : (Kᶜ : Set V) | z.1 ∈ G.componentComplMk hv₀} →g
      G.induce (G.componentComplMk hv₀ : Set V) :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := id }
  exact ⟨((p.induce _ hsupp).map ι)⟩

/-- Every induced subgraph of a locally finite graph is locally finite. -/
@[instance_reducible]
noncomputable def hLocFinInduce [G.LocallyFinite] (S : Set V) : (G.induce S).LocallyFinite :=
  fun v ↦ by
    classical
    have hfin : ((G.induce S).neighborSet v).Finite :=
      ((Set.toFinite (G.neighborSet v.1)).preimage Subtype.val_injective.injOn).subset
        fun _ hw ↦ hw
    exact hfin.fintype

private lemma exists_infinite_componentCompl_singleton [G.LocallyFinite]
    {C : Set V} (hCinf : C.Infinite) (hCconn : (G.induce C).Connected) {v : V} (hv : v ∈ C) :
    ∃ D : Set V, D ⊆ C \ {v} ∧ D.Infinite ∧ (G.induce D).Connected ∧ ∃ u ∈ D, G.Adj v u := by
  classical
  let H := G.induce C
  let _ : H.LocallyFinite := hLocFinInduce C
  have hfin : Finite (H.ComponentCompl ({⟨v, hv⟩} : Set C)) :=
    hFinite_compCompl hCconn.preconnected (Set.finite_singleton _)
  have hCsubInf : Infinite C := hCinf.to_subtype
  have hcov : ({⟨v, hv⟩}ᶜ : Set C) ⊆ ⋃ D : H.ComponentCompl ({⟨v, hv⟩} : Set C), (D : Set C) :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨H.componentComplMk hx, H.componentComplMk_mem hx⟩
  have hunionInf : (⋃ D : H.ComponentCompl ({⟨v, hv⟩} : Set C), (D : Set C)).Infinite :=
    ((Set.finite_singleton _).infinite_compl).mono hcov
  have hex : ∃ D : H.ComponentCompl ({⟨v, hv⟩} : Set C), (D : Set C).Infinite := by
    by_contra! hall; exact hunionInf (Set.finite_iUnion hall)
  obtain ⟨D, hDinf⟩ := hex
  obtain ⟨⟨u, w⟩, huD, hwS, huw⟩ := D.exists_adj_boundary_pair hCconn.preconnected
    (Set.singleton_nonempty _)
  have hweq : w = ⟨v, hv⟩ := Set.mem_singleton_iff.mp hwS
  subst hweq
  let D' : Set V := Subtype.val '' (D : Set C)
  have hDsub : D' ⊆ C \ {v} := by
    rintro _ ⟨x, hxD, rfl⟩
    refine ⟨x.2, fun hxv ↦ D.notMem_of_mem hxD (Set.mem_singleton_iff.mpr (Subtype.ext hxv))⟩
  have hD'inf : D'.Infinite := hDinf.image Subtype.val_injective.injOn
  have hD'conn : (G.induce D').Connected := by
    have hDc := D.connected_induce
    let e : H.induce (D : Set C) ≃g G.induce D' :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, (hDsub y.2).1⟩, by
          obtain ⟨x, hxD, hxEq⟩ := y.2
          have : (⟨y.1, (hDsub y.2).1⟩ : C) = x := Subtype.ext hxEq.symm
          exact this ▸ hxD⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp hDc
  exact ⟨D', hDsub, hD'inf, hD'conn, u.1, ⟨u, huD, rfl⟩, huw.symm⟩

/-- Every infinite connected locally finite graph contains a ray starting at any chosen vertex. -/
theorem exists_ray_of_infinite_connected [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    (v₀ : V) : ∃ r : G.Ray, r.1 0 = v₀ := by
  classical
  let State := {p : V × Set V // p.1 ∉ p.2 ∧ p.2.Infinite ∧ (G.induce p.2).Connected ∧
    ∃ u ∈ p.2, G.Adj p.1 u}
  have hinit_ex : ∃ D : Set V, D ⊆ Set.univ \ {v₀} ∧ D.Infinite ∧ (G.induce D).Connected ∧
      ∃ u ∈ D, G.Adj v₀ u :=
    exists_infinite_componentCompl_singleton Set.infinite_univ
      ((induceUnivIso G).connected_iff.mpr hconn) (Set.mem_univ v₀)
  let s₀ : State :=
    ⟨(v₀, hinit_ex.choose),
      fun hv ↦ (hinit_ex.choose_spec.1 hv).2 rfl,
      hinit_ex.choose_spec.2.1, hinit_ex.choose_spec.2.2.1, hinit_ex.choose_spec.2.2.2⟩
  let step : State → State := fun s ↦
    let u := s.2.2.2.2.choose
    have hu : u ∈ s.1.2 := s.2.2.2.2.choose_spec.1
    let hex := exists_infinite_componentCompl_singleton s.2.2.1 s.2.2.2.1 hu
    ⟨(u, hex.choose),
      fun h ↦ (hex.choose_spec.1 h).2 rfl,
      hex.choose_spec.2.1, hex.choose_spec.2.2.1, hex.choose_spec.2.2.2⟩
  let seq : ℕ → State := Nat.rec s₀ fun _ prev ↦ step prev
  have hsub : ∀ n, (seq (n + 1)).1.2 ⊆ (seq n).1.2 := fun n x hx ↦
    ((exists_infinite_componentCompl_singleton (seq n).2.2.1 (seq n).2.2.2.1
      (seq n).2.2.2.2.choose_spec.1).choose_spec.1 hx).1
  have hmem : ∀ n, (seq (n + 1)).1.1 ∈ (seq n).1.2 := fun n ↦
    (seq n).2.2.2.2.choose_spec.1
  have hadj : ∀ n, G.Adj (seq n).1.1 (seq (n + 1)).1.1 := fun n ↦
    (seq n).2.2.2.2.choose_spec.2
  have hsub_le : ∀ {m n}, m ≤ n → (seq n).1.2 ⊆ (seq m).1.2 := by
    intro m n hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih => exact (hsub (m + d)).trans (ih (Nat.le_add_right m d))
  have hinj : Function.Injective (fun n ↦ (seq n).1.1) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · rcases lt_or_eq_of_le (not_lt.mp hlt) with hba | rfl
      · exact (this hab.symm hba).symm
      · rfl
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : (seq (a + c + 1)).1.1 ∈ (seq a).1.2 := by
      rw [show a + c + 1 = (a + c) + 1 by omega]
      exact hsub_le (Nat.le_add_right a c) (hmem (a + c))
    have h2 : (seq a).1.1 ∈ (seq a).1.2 := by
      change (seq a).1.1 = (seq (a + c + 1)).1.1 at hab
      rw [hab]; exact h1
    exact ((seq a).2.1 h2).elim
  exact ⟨⟨fun n ↦ (seq n).1.1, hinj, hadj⟩, rfl⟩

/-- In a locally finite graph, every infinite connected component `C` outside a finite set `K`
contains a ray whose vertices all lie in `C`. -/
theorem exists_ray_of_infinite_componentCompl [G.LocallyFinite] {K : Set V} (hK : K.Finite)
    {C : G.ComponentCompl K} (hC : (C : Set V).Infinite) :
    ∃ r : G.Ray, (∀ n : ℕ, r.1 n ∈ C) ∧ r.toEnd.endComponent hK = C := by
  let _ : (G.induce (C : Set V)).LocallyFinite := hLocFinInduce (C : Set V)
  have : Infinite (C : Set V) := hC.to_subtype
  obtain ⟨v₀, hv₀⟩ := C.nonempty
  obtain ⟨rC, -⟩ := exists_ray_of_infinite_connected C.connected_induce ⟨v₀, hv₀⟩
  let r : G.Ray := ⟨fun n ↦ (rC.1 n).1, Subtype.val_injective.comp rC.injective, fun n ↦ rC.adj n⟩
  refine ⟨r, fun n ↦ (rC.1 n).2, ?_⟩
  change r.endComponent hK = C
  exact (r.endComponent_eq_iff hK).mpr ⟨0, fun n _ ↦ (rC.1 n).2⟩

private lemma edist_lt_of_reachable {u v : V} (hr : G.Reachable u v) :
    ∃ R : ℕ, G.edist u v < (R : ℕ∞) := by
  obtain ⟨p⟩ := hr
  exact ⟨p.length + 1, (G.edist_le p).trans_lt (by exact_mod_cast Nat.lt_succ_self p.length)⟩

/-- Realization of a compatible family of complement components in a locally finite connected graph
as a Halin–Diestel `GraphEnd`. -/
theorem exists_graphEnd_of_compatible [G.LocallyFinite] (hconn : G.Connected)
    (f : ∀ ⦃K : Set V⦄, K.Finite → G.ComponentCompl K)
    (hcompat : ∀ ⦃K₁ K₂ : Set V⦄ (h₁ : K₁.Finite) (h₂ : K₂.Finite),
      K₁ ⊆ K₂ → (f h₂ : Set V) ⊆ (f h₁ : Set V)) :
    ∃ ω : G.GraphEnd, ∀ ⦃K : Set V⦄ (hK : K.Finite), ω.endComponent hK = f hK := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let B : ℕ → Set V := fun n ↦ G.ball v₀ (n : ℕ∞)
  have hBfin (n : ℕ) : (B n).Finite := finite_ball v₀ n
  have hBmono {m n : ℕ} (h : m ≤ n) : B m ⊆ B n := G.ball_mono (by exact_mod_cast h)
  let x : ℕ → V := fun n ↦ (f (hBfin n)).nonempty.choose
  have hx (n : ℕ) : x n ∈ f (hBfin n) := (f (hBfin n)).nonempty.choose_spec
  have hex_pos (n : ℕ) : ∃ m > n, x m ≠ x n := by
    obtain ⟨R, hR⟩ := edist_lt_of_reachable (hconn.preconnected (x n) v₀)
    refine ⟨max R (n + 1), by omega, fun heq ↦ ?_⟩
    have hxB : x n ∈ B (max R (n + 1)) := by
      rw [mem_ball]
      exact hR.trans_le (by exact_mod_cast le_max_left R (n + 1))
    exact (f (hBfin (max R (n + 1)))).notMem_of_mem (heq ▸ hx (max R (n + 1))) hxB
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hex_pos prev).choose
  have hidx_lt (k : ℕ) : idx k < idx (k + 1) := (hex_pos (idx k)).choose_spec.1
  have hidx_ne (k : ℕ) : x (idx (k + 1)) ≠ x (idx k) := (hex_pos (idx k)).choose_spec.2
  have hidx_ge (k : ℕ) : k ≤ idx k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hidx_lt k))
  let pseg (k : ℕ) : (G.induce (f (hBfin (idx k)) : Set V)).Walk
      ⟨x (idx k), hx (idx k)⟩
      ⟨x (idx (k + 1)), hcompat (hBfin (idx k)) (hBfin (idx (k + 1)))
        (hBmono (le_of_lt (hidx_lt k))) (hx (idx (k + 1)))⟩ :=
    ((f (hBfin (idx k))).connected_induce.preconnected _ _).some
  have hlen_pos (k : ℕ) : 0 < (pseg k).length := by
    rcases Nat.eq_zero_or_pos (pseg k).length with h0 | hpos
    · exact (hidx_ne k (congrArg Subtype.val (Walk.eq_of_length_eq_zero h0)).symm).elim
    · exact hpos
  let cum : ℕ → ℕ := Nat.rec 0 fun k prev ↦ prev + (pseg k).length
  have hcum_strict : StrictMono cum := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_add_of_pos_right (hlen_pos k)
  have hcum_ge (k : ℕ) : k ≤ cum k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hlen_pos k; change k + 1 ≤ cum k + (pseg k).length; omega
  have hcum_ex (m : ℕ) : ∃ k, m < cum k := ⟨m + 1, by have := hcum_ge (m + 1); omega⟩
  let blk (m : ℕ) : ℕ := @Nat.find (fun k ↦ m < cum k) (fun k ↦ Nat.decLt m (cum k)) (hcum_ex m) - 1
  have hblk_range (m : ℕ) : cum (blk m) ≤ m ∧ m < cum (blk m + 1) := by
    let t := @Nat.find (fun k ↦ m < cum k) (fun k ↦ Nat.decLt m (cum k)) (hcum_ex m)
    have ht : m < cum t :=
      @Nat.find_spec (fun k ↦ m < cum k) (fun k ↦ Nat.decLt m (cum k)) (hcum_ex m)
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · change m < cum t at ht; rw [h0] at ht; change m < 0 at ht; omega
      · exact hpos
    have hprev : ¬ m < cum (t - 1) :=
      @Nat.find_min (fun k ↦ m < cum k) (fun k ↦ Nat.decLt m (cum k)) (hcum_ex m) (t - 1) (by omega)
    have hsucc : blk m + 1 = t := by dsimp [blk, t]; omega
    rw [hsucc]
    exact ⟨not_lt.mp hprev, ht⟩
  let w : ℕ → V := fun m ↦ ((pseg (blk m)).getVert (m - cum (blk m))).1
  have hw_mem (m : ℕ) : w m ∈ f (hBfin (idx (blk m))) :=
    ((pseg (blk m)).getVert (m - cum (blk m))).2
  have hw_adj (m : ℕ) : G.Adj (w m) (w (m + 1)) := by
    have ⟨hlo, hhi⟩ := hblk_range m
    have hlen : cum (blk m + 1) = cum (blk m) + (pseg (blk m)).length := rfl
    by_cases hlast : m + 1 = cum (blk m + 1)
    · have hblk1 : blk (m + 1) = blk m + 1 := by
        have ⟨h1, h2⟩ := hblk_range (m + 1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : cum (blk (m + 1) + 1) ≤ cum (blk m + 1) :=
            hcum_strict.monotone (show blk (m + 1) + 1 ≤ blk m + 1 by omega)
          omega
        · have : cum (blk m + 1) < cum (blk (m + 1)) := hcum_strict hgt
          omega
      have hstart : w (m + 1) = x (idx (blk m + 1)) := by
        dsimp only [w]; rw [hblk1, hlast, Nat.sub_self, Walk.getVert_zero]
      have hstep_adj := (pseg (blk m)).adj_getVert_succ (i := m - cum (blk m)) (by omega)
      have hend : ((pseg (blk m)).getVert (m - cum (blk m) + 1)).1 = x (idx (blk m + 1)) := by
        rw [show m - cum (blk m) + 1 = (pseg (blk m)).length by omega, Walk.getVert_length]
      rw [hstart, ← hend]; exact hstep_adj
    · have hblk1 : blk (m + 1) = blk m := by
        have ⟨h1, h2⟩ := hblk_range (m + 1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : cum (blk (m + 1) + 1) ≤ cum (blk m) :=
            hcum_strict.monotone (show blk (m + 1) + 1 ≤ blk m by omega)
          omega
        · have : cum (blk m + 1) ≤ cum (blk (m + 1)) :=
            hcum_strict.monotone (show blk m + 1 ≤ blk (m + 1) by omega)
          omega
      dsimp only [w]; rw [hblk1, show m + 1 - cum (blk m) = m - cum (blk m) + 1 by omega]
      exact (pseg (blk m)).adj_getVert_succ (by omega)
  have hw_ev : ∀ R : ℕ, ∃ M : ℕ, ∀ m ≥ M, w m ∈ f (hBfin R) := fun R ↦ by
    refine ⟨cum R, fun m hm ↦ ?_⟩
    have hRle : R ≤ blk m := by
      have ⟨_, h2⟩ := hblk_range m
      by_contra hlt
      have : cum (blk m + 1) ≤ cum R := hcum_strict.monotone (show blk m + 1 ≤ R by omega)
      omega
    exact hcompat (hBfin R) (hBfin (idx (blk m)))
      (hBmono (hRle.trans (hidx_ge (blk m)))) (hw_mem m)
  have hw_fin : ∀ v : V, {m : ℕ | w m = v}.Finite := fun v ↦ by
    obtain ⟨R, hR⟩ := edist_lt_of_reachable (hconn.preconnected v v₀)
    obtain ⟨M, hM⟩ := hw_ev R
    refine (Set.finite_lt_nat M).subset fun m hm ↦ ?_
    by_contra hge
    exact (f (hBfin R)).notMem_of_mem (hm ▸ hM m (not_lt.mp hge)) hR
  obtain ⟨r, hr⟩ := exists_ray_of_walk_eventually_notMem hw_adj hw_fin
  refine ⟨r.toEnd, fun K hK ↦ ?_⟩
  have hKball : ∃ R : ℕ, K ⊆ B R := by
    let rad : V → ℕ := fun v ↦ (edist_lt_of_reachable (hconn.preconnected v v₀)).choose
    have hrad : (rad '' K).Finite := hK.image rad
    obtain ⟨D, hD⟩ := hrad.bddAbove
    refine ⟨D, fun v hv ↦ ?_⟩
    rw [mem_ball]
    exact (edist_lt_of_reachable (hconn.preconnected v v₀)).choose_spec.trans_le
      (by exact_mod_cast hD ⟨v, hv, rfl⟩)
  obtain ⟨R, hKR⟩ := hKball
  obtain ⟨M, hM⟩ := hw_ev R
  change r.endComponent hK = f hK
  rw [r.endComponent_eq_iff hK]
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨m, hnm, hreq⟩ := hr n
  rw [hreq]
  exact hcompat hK (hBfin R) hKR (hM m (hn.trans hnm))

end BallsAndRays

/-! ### 2. Separation Partial Order, Lattice Operations, and Submodularity -/

section SeparationLattice

variable {V : Type u}

/-- Standard partial order on oriented separations: `(A, B) ≤ (C, D)` iff `A ⊆ C` and `D ⊆ B`. -/
def HLe (p q : Set V × Set V) : Prop := p.1 ⊆ q.1 ∧ q.2 ⊆ p.2

@[simp, grind =] lemma hLe_iff {p q : Set V × Set V} :
    HLe p q ↔ p.1 ⊆ q.1 ∧ q.2 ⊆ p.2 := Iff.rfl

theorem HLe.refl (p : Set V × Set V) : HLe p p := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

theorem HLe.trans {p q r : Set V × Set V} (h1 : HLe p q) (h2 : HLe q r) :
    HLe p r := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem HLe.antisymm {p q : Set V × Set V} (h1 : HLe p q) (h2 : HLe q p) : p = q :=
  Prod.ext (Set.Subset.antisymm h1.1 h2.1) (Set.Subset.antisymm h2.2 h1.2)

theorem HLe.swap {p q : Set V × Set V} (h : HLe p q) : HLe q.swap p.swap :=
  ⟨h.2, h.1⟩

lemma hLe_swap_iff {p q : Set V × Set V} : HLe p.swap q.swap ↔ HLe q p :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- Two separations `p, q` are *nested* if some orientation of `p` is `≤` some orientation
of `q`. -/
def HNest (p q : Set V × Set V) : Prop :=
  HLe p q ∨ HLe p q.swap ∨ HLe p.swap q ∨ HLe p.swap q.swap

/-- Two separations *cross* if they are not nested. -/
def SepCrosses (p q : Set V × Set V) : Prop := ¬ HNest p q

theorem HNest.symm {p q : Set V × Set V} (h : HNest p q) : HNest q p := by
  rcases h with h | h | h | h
  · exact .inr (.inr (.inr h.swap))
  · exact .inr (.inl h.swap)
  · exact .inr (.inr (.inl h.swap))
  · exact .inl h.swap

theorem HNest.swap_left {p q : Set V × Set V} (h : HNest p q) : HNest p.swap q := by
  rcases h with h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact .inl h
  · exact .inr (.inl h)

theorem HNest.swap_right {p q : Set V × Set V} (h : HNest p q) : HNest p q.swap :=
  (h.symm.swap_left).symm

theorem SepCrosses.symm {p q : Set V × Set V} (h : SepCrosses p q) : SepCrosses q p :=
  fun hn ↦ h hn.symm

theorem SepCrosses.swap_left {p q : Set V × Set V} (h : SepCrosses p q) : SepCrosses p.swap q :=
  fun hn ↦ h (by simpa using hn.swap_left)

theorem SepCrosses.swap_right {p q : Set V × Set V} (h : SepCrosses p q) : SepCrosses p q.swap :=
  fun hn ↦ h (by simpa using hn.swap_right)

/-- Meet (infimum) of two separations: `(A ∩ C, B ∪ D)`. -/
def hInf (p q : Set V × Set V) : Set V × Set V := (p.1 ∩ q.1, p.2 ∪ q.2)

/-- Join (supremum) of two separations: `(A ∪ C, B ∩ D)`. -/
def hSup (p q : Set V × Set V) : Set V × Set V := (p.1 ∪ q.1, p.2 ∩ q.2)

@[simp] lemma hInf_fst (p q : Set V × Set V) : (hInf p q).1 = p.1 ∩ q.1 := rfl

@[simp] lemma hInf_snd (p q : Set V × Set V) : (hInf p q).2 = p.2 ∪ q.2 := rfl

@[simp] lemma hSup_fst (p q : Set V × Set V) : (hSup p q).1 = p.1 ∪ q.1 := rfl

@[simp] lemma hSup_snd (p q : Set V × Set V) : (hSup p q).2 = p.2 ∩ q.2 := rfl

lemma hInf_swap (p q : Set V × Set V) : (hInf p q).swap = hSup p.swap q.swap := rfl

lemma hSup_swap (p q : Set V × Set V) : (hSup p q).swap = hInf p.swap q.swap := rfl

theorem hInf_le_left (p q : Set V × Set V) : HLe (hInf p q) p :=
  ⟨Set.inter_subset_left, Set.subset_union_left⟩

theorem hInf_le_right (p q : Set V × Set V) : HLe (hInf p q) q :=
  ⟨Set.inter_subset_right, Set.subset_union_right⟩

theorem le_hSup_left (p q : Set V × Set V) : HLe p (hSup p q) :=
  ⟨Set.subset_union_left, Set.inter_subset_left⟩

theorem le_hSup_right (p q : Set V × Set V) : HLe q (hSup p q) :=
  ⟨Set.subset_union_right, Set.inter_subset_right⟩

theorem le_sepInf_iff {r p q : Set V × Set V} :
    HLe r (hInf p q) ↔ HLe r p ∧ HLe r q := by
  simp only [HLe, hInf_fst, hInf_snd, Set.subset_inter_iff, Set.union_subset_iff]
  tauto

theorem sepSup_le_iff {r p q : Set V × Set V} :
    HLe (hSup p q) r ↔ HLe p r ∧ HLe q r := by
  simp only [HLe, hSup_fst, hSup_snd, Set.union_subset_iff, Set.subset_inter_iff]
  tauto

lemma IsSeparation.hMem_lr {G : SimpleGraph V} {A B : Set V}
    (h : G.IsSeparation A B) (x : V) : x ∈ A ∨ x ∈ B :=
  (Set.mem_union x A B).mp (h.1.symm ▸ Set.mem_univ x)

theorem IsSeparation.hInf {G : SimpleGraph V} {p q : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hq : G.IsSeparation q.1 q.2) :
    G.IsSeparation (hInf p q).1 (hInf p q).2 := by
  refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
  · ext x; simp only [hInf_fst, hInf_snd, Set.mem_union, Set.mem_inter_iff, Set.mem_univ,
      iff_true]
    have hpx := hp.hMem_lr x
    have hqx := hq.hMem_lr x
    tauto
  · simp only [hInf_fst, hInf_snd, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
      not_or, not_and] at hu hv
    rcases hv.1 with hv2 | hv2
    · exact hp.2 ⟨hu.1.1, hu.2.1⟩ ⟨hv2, fun hv1 ↦ hv.2 hv1 (by
        exact (hq.hMem_lr v).resolve_right fun hq2 ↦
          hq.2 ⟨hu.1.2, hu.2.2⟩ ⟨hq2, fun hq1 ↦ hv.2 hv1 hq1⟩ hadj)⟩ hadj
    · exact hq.2 ⟨hu.1.2, hu.2.2⟩ ⟨hv2, fun hv1 ↦
        hp.2 ⟨hu.1.1, hu.2.1⟩ ⟨(hp.hMem_lr v).resolve_left fun hp1 ↦ hv.2 hp1 hv1,
          fun hp1 ↦ hv.2 hp1 hv1⟩ hadj⟩ hadj

theorem IsSeparation.hSup {G : SimpleGraph V} {p q : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hq : G.IsSeparation q.1 q.2) :
    G.IsSeparation (hSup p q).1 (hSup p q).2 :=
  (IsSeparation.hInf (p := p.swap) (q := q.swap) hp.symm hq.symm).symm

/-- Submodularity of separator cardinality for graph separations. -/
theorem sepInf_add_sepSup_ncard_le {p q : Set V × Set V}
    (hp : (p.1 ∩ p.2).Finite) (hq : (q.1 ∩ q.2).Finite) :
    ((hInf p q).1 ∩ (hInf p q).2).Finite ∧
    ((hSup p q).1 ∩ (hSup p q).2).Finite ∧
    ((hInf p q).1 ∩ (hInf p q).2).ncard + ((hSup p q).1 ∩ (hSup p q).2).ncard ≤
      (p.1 ∩ p.2).ncard + (q.1 ∩ q.2).ncard := by
  let S₁ := (hInf p q).1 ∩ (hInf p q).2
  let S₂ := (hSup p q).1 ∩ (hSup p q).2
  have hsub_u : S₁ ∪ S₂ ⊆ (p.1 ∩ p.2) ∪ (q.1 ∩ q.2) := by
    intro x hx
    rcases hx with ⟨⟨h1, h2⟩, h3 | h4⟩ | ⟨h1 | h2, ⟨h3, h4⟩⟩
    · exact .inl ⟨h1, h3⟩
    · exact .inr ⟨h2, h4⟩
    · exact .inl ⟨h1, h3⟩
    · exact .inr ⟨h2, h4⟩
  have hsub_i : S₁ ∩ S₂ ⊆ (p.1 ∩ p.2) ∩ (q.1 ∩ q.2) := by
    intro x ⟨⟨⟨h1, h2⟩, _⟩, ⟨_, ⟨h3, h4⟩⟩⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
  have hfin_u : ((p.1 ∩ p.2) ∪ (q.1 ∩ q.2)).Finite := hp.union hq
  have hfin1 : S₁.Finite := hfin_u.subset (Set.subset_union_left.trans hsub_u)
  have hfin2 : S₂.Finite := hfin_u.subset (Set.subset_union_right.trans hsub_u)
  refine ⟨hfin1, hfin2, ?_⟩
  change S₁.ncard + S₂.ncard ≤ (p.1 ∩ p.2).ncard + (q.1 ∩ q.2).ncard
  have h1 := Set.ncard_union_add_ncard_inter S₁ S₂ hfin1 hfin2
  have h2 := Set.ncard_union_add_ncard_inter (p.1 ∩ p.2) (q.1 ∩ q.2) hp hq
  have hle_u := Set.ncard_le_ncard hsub_u hfin_u
  have hle_i := Set.ncard_le_ncard hsub_i (hp.subset Set.inter_subset_left)
  omega

/-- If `r` is nested with `p`, then `r` is nested with at least one of `hInf p q` and
`hSup p q`. -/
theorem sepNested_sepInf_or_sepSup_of_left {r p q : Set V × Set V} (h : HNest r p) :
    HNest r (hInf p q) ∨ HNest r (hSup p q) := by
  rcases h with h | h | h | h
  · exact .inr (.inl (h.trans (le_hSup_left p q)))
  · exact .inl (.inr (.inl (h.trans (hInf_le_left p q).swap)))
  · exact .inr (.inr (.inr (.inl (h.trans (le_hSup_left p q)))))
  · exact .inl (.inr (.inr (.inr (h.trans (hInf_le_left p q).swap))))

theorem sepNested_sepInf_or_sepSup_of_right {r p q : Set V × Set V} (h : HNest r q) :
    HNest r (hInf p q) ∨ HNest r (hSup p q) := by
  rcases h with h | h | h | h
  · exact .inr (.inl (h.trans (le_hSup_right p q)))
  · exact .inl (.inr (.inl (h.trans (hInf_le_right p q).swap)))
  · exact .inr (.inr (.inr (.inl (h.trans (le_hSup_right p q)))))
  · exact .inl (.inr (.inr (.inr (h.trans (hInf_le_right p q).swap))))

/-- If `p` and `q` cross and `r` is nested with both `p` and `q`, then `r` is nested with
`hInf p q`. -/
theorem sepNested_sepInf_of_nested {r p q : Set V × Set V} (hcross : SepCrosses p q)
    (hp : HNest r p) (hq : HNest r q) : HNest r (hInf p q) := by
  rcases hp with h1 | h1 | h1 | h1
  · rcases hq with h2 | h2 | h2 | h2
    · exact .inl (le_sepInf_iff.mpr ⟨h1, h2⟩)
    · exact .inr (.inl (h2.trans (hInf_le_right p q).swap))
    · exact (hcross (.inr (.inr (.inl ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩)))).elim
    · exact .inr (.inr (.inr (h2.trans (hInf_le_right p q).swap)))
  · exact .inr (.inl (h1.trans (hInf_le_left p q).swap))
  · rcases hq with h2 | h2 | h2 | h2
    · exact (hcross (.inr (.inr (.inl ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩)))).elim
    · exact .inr (.inl (h2.trans (hInf_le_right p q).swap))
    · exact .inr (.inr (.inl (le_sepInf_iff.mpr ⟨h1, h2⟩)))
    · exact .inr (.inr (.inr (h2.trans (hInf_le_right p q).swap)))
  · exact .inr (.inr (.inr (h1.trans (hInf_le_left p q).swap)))

/-- If `p` and `q` cross and `r` is nested with both `p` and `q`, then `r` is nested with
`hSup p q`. -/
theorem sepNested_sepSup_of_nested {r p q : Set V × Set V} (hcross : SepCrosses p q)
    (hp : HNest r p) (hq : HNest r q) : HNest r (hSup p q) := by
  have h := sepNested_sepInf_of_nested (hcross.swap_left.swap_right) hp.swap_right hq.swap_right
  simpa [hInf_swap] using h.swap_right

/-- Crossing double-counting: for any finite set `ℱ` containing crossing separations `p, q`,
the corners `hInf p q` and `hSup p q` strictly reduce total crossings in `ℱ`. -/
theorem ncard_cross_hInf_add_hSup_lt {ℱ : Set (Set V × Set V)} (hℱ : ℱ.Finite)
    {p q : Set V × Set V} (hq : q ∈ ℱ) (hcross : SepCrosses p q) :
    {r ∈ ℱ | SepCrosses r (hInf p q)}.ncard + {r ∈ ℱ | SepCrosses r (hSup p q)}.ncard <
      {r ∈ ℱ | SepCrosses r p}.ncard + {r ∈ ℱ | SepCrosses r q}.ncard := by
  let A := {r ∈ ℱ | SepCrosses r (hInf p q)}
  let B := {r ∈ ℱ | SepCrosses r (hSup p q)}
  let C := {r ∈ ℱ | SepCrosses r p}
  let D := {r ∈ ℱ | SepCrosses r q}
  change A.ncard + B.ncard < C.ncard + D.ncard
  have hfinA : A.Finite := hℱ.subset fun _ hr ↦ hr.1
  have hfinB : B.Finite := hℱ.subset fun _ hr ↦ hr.1
  have hfinC : C.Finite := hℱ.subset fun _ hr ↦ hr.1
  have hfinD : D.Finite := hℱ.subset fun _ hr ↦ hr.1
  have hsub_u : A ∪ B ⊆ C ∪ D := by
    intro r hr
    by_contra hnot
    have hnotC : r ∉ C := fun h ↦ hnot (.inl h)
    have hnotD : r ∉ D := fun h ↦ hnot (.inr h)
    rcases hr with ⟨hrℱ, hA⟩ | ⟨hrℱ, hB⟩
    · have hnp : HNest r p := by by_contra hc; exact hnotC ⟨hrℱ, hc⟩
      have hnq : HNest r q := by by_contra hc; exact hnotD ⟨hrℱ, hc⟩
      exact hA (sepNested_sepInf_of_nested hcross hnp hnq)
    · have hnp : HNest r p := by by_contra hc; exact hnotC ⟨hrℱ, hc⟩
      have hnq : HNest r q := by by_contra hc; exact hnotD ⟨hrℱ, hc⟩
      exact hB (sepNested_sepSup_of_nested hcross hnp hnq)
  have hsub_i : A ∩ B ⊆ C ∩ D := by
    intro r ⟨⟨hrℱ, hA⟩, ⟨_, hB⟩⟩
    refine ⟨⟨hrℱ, fun hnp ↦ ?_⟩, ⟨hrℱ, fun hnq ↦ ?_⟩⟩
    · exact (sepNested_sepInf_or_sepSup_of_left hnp).elim hA hB
    · exact (sepNested_sepInf_or_sepSup_of_right hnq).elim hA hB
  have hq_in : q ∈ C ∪ D := .inl ⟨hq, hcross.symm⟩
  have hq_notin : q ∉ A ∪ B := by
    rintro (⟨_, hA⟩ | ⟨_, hB⟩)
    · exact hA (.inr (.inr (.inr (hInf_le_right p q).swap)))
    · exact hB (.inl (le_hSup_right p q))
  have hlt_u : (A ∪ B).ncard < (C ∪ D).ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub_u, fun heq ↦ hq_notin (heq ▸ hq_in)⟩)
      (hfinC.union hfinD)
  have hle_i : (A ∩ B).ncard ≤ (C ∩ D).ncard :=
    Set.ncard_le_ncard hsub_i (hfinC.subset Set.inter_subset_left)
  have h1 := Set.ncard_union_add_ncard_inter A B hfinA hfinB
  have h2 := Set.ncard_union_add_ncard_inter C D hfinC hfinD
  omega

/-- Action of a graph automorphism `g : G ≃g G` on oriented separations. -/
def hMap {G : SimpleGraph V} (g : G ≃g G) (p : Set V × Set V) : Set V × Set V :=
  (g '' p.1, g '' p.2)

@[simp] lemma sepMap_one {G : SimpleGraph V} (p : Set V × Set V) : hMap (1 : G ≃g G) p = p :=
  Prod.ext (by simp [hMap]) (by simp [hMap])

lemma sepMap_mul {G : SimpleGraph V} (g h : G ≃g G) (p : Set V × Set V) :
    hMap (g * h) p = hMap g (hMap h p) :=
  Prod.ext (by simp [hMap, Set.image_image, RelIso.mul_apply])
    (by simp [hMap, Set.image_image, RelIso.mul_apply])

lemma hMap_swap {G : SimpleGraph V} (g : G ≃g G) (p : Set V × Set V) :
    hMap g p.swap = (hMap g p).swap := rfl

lemma hMap_inter {G : SimpleGraph V} (g : G ≃g G) (p : Set V × Set V) :
    (hMap g p).1 ∩ (hMap g p).2 = g '' (p.1 ∩ p.2) :=
  (Set.image_inter g.injective).symm

lemma sepMap_sepLe_iff {G : SimpleGraph V} (g : G ≃g G) {p q : Set V × Set V} :
    HLe (hMap g p) (hMap g q) ↔ HLe p q := by
  simp only [HLe, hMap, Set.image_subset_image_iff g.injective]

lemma sepMap_sepNested_iff {G : SimpleGraph V} (g : G ≃g G) {p q : Set V × Set V} :
    HNest (hMap g p) (hMap g q) ↔ HNest p q := by
  simp only [HNest, ← hMap_swap, sepMap_sepLe_iff]

lemma sepMap_sepCrosses_iff {G : SimpleGraph V} (g : G ≃g G) {p q : Set V × Set V} :
    SepCrosses (hMap g p) (hMap g q) ↔ SepCrosses p q :=
  not_congr (sepMap_sepNested_iff g)

lemma sepMap_isSeparation {G : SimpleGraph V} (g : G ≃g G) {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) : G.IsSeparation (hMap g p).1 (hMap g p).2 := by
  refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
  · change g '' p.1 ∪ g '' p.2 = Set.univ
    rw [← Set.image_union, hp.1, Set.image_univ, g.surjective.range_eq]
  · obtain ⟨u₀, hu₀, rfl⟩ := hu.1
    obtain ⟨v₀, hv₀, rfl⟩ := hv.1
    have hu₂ : u₀ ∉ p.2 := fun h ↦ hu.2 ⟨u₀, h, rfl⟩
    have hv₁ : v₀ ∉ p.1 := fun h ↦ hv.2 ⟨v₀, h, rfl⟩
    exact hp.2 ⟨hu₀, hu₂⟩ ⟨hv₀, hv₁⟩ (g.map_rel_iff.mp hadj)

lemma sepMap_isTightSeparation {G : SimpleGraph V} (g : G ≃g G) {p : Set V × Set V}
    (hp : G.IsTightSeparation p.1 p.2) :
    G.IsTightSeparation (hMap g p).1 (hMap g p).2 := by
  obtain ⟨hsep, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := hp
  refine ⟨sepMap_isSeparation g hsep, ?_⟩
  let S := p.1 ∩ p.2
  let S' := (hMap g p).1 ∩ (hMap g p).2
  have hS' : S' = g '' S := hMap_inter g p
  have hmemS' (x : V) : g x ∈ S' ↔ x ∈ S := by
    rw [hS']; exact g.injective.mem_set_image
  let e : G.induce Sᶜ ≃g G.induce S'ᶜ :=
    { toFun := fun x ↦ ⟨g x.1, fun h ↦ x.2 ((hmemS' x.1).mp h)⟩
      invFun := fun y ↦ ⟨g.symm y.1, fun h ↦ y.2 (by
        have := (hmemS' (g.symm y.1)).mpr h; simpa using this)⟩
      left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ g.map_rel_iff }
  let C₁' : G.ComponentCompl S' := C₁.map e.toHom
  let C₂' : G.ComponentCompl S' := C₂.map e.toHom
  have hmemC (C : G.ComponentCompl S) (y : V) :
      y ∈ (C.map e.toHom : G.ComponentCompl S') ↔ g.symm y ∈ C := by
    constructor
    · intro hy
      have hy' : y ∉ S' := ComponentCompl.notMem_of_mem hy
      obtain ⟨⟨x, hx⟩, hxeq⟩ := C.exists_rep
      rw [← hxeq] at hy ⊢
      have hreach : (G.induce S'ᶜ).Reachable (e ⟨x, hx⟩) ⟨y, hy'⟩ :=
        ConnectedComponent.exact hy.2.symm
      have hreach' : (G.induce Sᶜ).Reachable ⟨x, hx⟩ (e.symm ⟨y, hy'⟩) := by
        obtain ⟨w⟩ := hreach
        refine ⟨(w.map e.symm.toHom).copy (by simp) rfl⟩
      have hmk : (G.induce Sᶜ).connectedComponentMk ⟨x, hx⟩ =
          (G.induce Sᶜ).connectedComponentMk (e.symm ⟨y, hy'⟩) :=
        ConnectedComponent.sound hreach'
      exact ⟨(e.symm ⟨y, hy'⟩).2, hmk.symm⟩
    · intro hy
      have hyS : g.symm y ∉ S := C.notMem_of_mem hy
      have hyS' : y ∉ S' := fun h ↦ hyS ((hmemS' (g.symm y)).mp (by rwa [g.apply_symm_apply]))
      obtain ⟨⟨x, hx⟩, hxeq⟩ := C.exists_rep
      rw [← hxeq] at hy ⊢
      have hreach : (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨g.symm y, hyS⟩ :=
        ConnectedComponent.exact hy.2.symm
      have hreach' : (G.induce S'ᶜ).Reachable (e ⟨x, hx⟩) ⟨y, hyS'⟩ := by
        obtain ⟨w⟩ := hreach
        refine ⟨(w.map e.toHom).copy rfl (Subtype.ext (g.apply_symm_apply y))⟩
      exact ⟨hyS', (ConnectedComponent.sound hreach').symm⟩
  refine ⟨C₁', C₂', fun y hy ↦ ?_, fun y hy ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have h := hC₁ ((hmemC C₁ y).mp hy)
    exact ⟨⟨g.symm y, h.1, g.apply_symm_apply y⟩,
      fun ⟨z, hz2, hzeq⟩ ↦ h.2 (by rw [← hzeq, g.symm_apply_apply]; exact hz2)⟩
  · have h := hC₂ ((hmemC C₂ y).mp hy)
    exact ⟨⟨g.symm y, h.1, g.apply_symm_apply y⟩,
      fun ⟨z, hz1, hzeq⟩ ↦ h.2 (by rw [← hzeq, g.symm_apply_apply]; exact hz1)⟩
  · have hs₀ : g.symm s ∈ S :=
      (hmemS' (g.symm s)).mp (by rwa [g.apply_symm_apply])
    obtain ⟨u, hu, hadj⟩ := hn₁ (g.symm s) hs₀
    exact ⟨g u, (hmemC C₁ (g u)).mpr (by simpa using hu), by
      have := g.map_rel_iff.mpr hadj; simpa using this⟩
  · have hs₀ : g.symm s ∈ S :=
      (hmemS' (g.symm s)).mp (by rwa [g.apply_symm_apply])
    obtain ⟨v, hv, hadj⟩ := hn₂ (g.symm s) hs₀
    exact ⟨g v, (hmemC C₂ (g v)).mpr (by simpa using hv), by
      have := g.map_rel_iff.mpr hadj; simpa using this⟩

end SeparationLattice

/-! ### 3. Thomassen–Woess Finiteness of Tight Separations -/

section ThomassenWoessFiniteness

/-- A finite vertex set `S` is a *tight separator* of `G` if `G - S` has two distinct connected
components each adjacent to every vertex of `S`. -/
def IsTightSeparator {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Finite ∧ ∃ (C₁ C₂ : G.ComponentCompl S), C₁ ≠ C₂ ∧
    (∀ s ∈ S, ∃ u ∈ C₁, G.Adj s u) ∧ (∀ s ∈ S, ∃ v ∈ C₂, G.Adj s v)

/-- Every tight separation with finite separator has a tight separator. -/
theorem IsTightSeparation.isTightSeparator {V : Type u} {G : SimpleGraph V} {A B : Set V}
    (h : G.IsTightSeparation A B) (hfin : (A ∩ B).Finite) :
    G.IsTightSeparator (A ∩ B) := by
  obtain ⟨_, C₁, C₂, hC₁, hC₂, hn₁, hn₂⟩ := h
  refine ⟨hfin, C₁, C₂, fun heq ↦ ?_, hn₁, hn₂⟩
  obtain ⟨⟨u, hu⟩, hrep⟩ := C₁.exists_rep
  have hu1 : u ∈ C₁ := ⟨hu, hrep⟩
  have hu2 : u ∈ C₂ := heq ▸ hu1
  exact (hC₁ hu1).2 (hC₂ hu2).1

/-- **Thomassen–Woess (1993), Proposition 4.2**: in any locally finite graph `G`, for every vertex
`v` and integer `k`, only finitely many tight separators of size at most `k` contain `v`. -/
theorem finite_tight_separators_mem :
    ∀ (k : ℕ) {V : Type u} (G : SimpleGraph V) [G.LocallyFinite] (v : V),
      {S : Set V | G.IsTightSeparator S ∧ v ∈ S ∧ S.ncard ≤ k}.Finite := by
  intro k
  induction k with
  | zero =>
    intro V G _ v
    have hemp : {S : Set V | G.IsTightSeparator S ∧ v ∈ S ∧ S.ncard ≤ 0} = ∅ := by
      ext S; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hT hv hle
      have hpos : 0 < S.ncard := (Set.ncard_pos hT.1).mpr ⟨v, hv⟩
      omega
    rw [hemp]; exact Set.finite_empty
  | succ k ih =>
    intro V G _ v
    let ℱ : Set (Set V) := {S : Set V | G.IsTightSeparator S ∧ v ∈ S ∧ S.ncard ≤ k + 1}
    let N := G.neighborSet v
    have hNfin : N.Finite := Set.toFinite N
    let P (a b : V) : Set (Set V) :=
      {S ∈ ℱ | ∃ (C₁ C₂ : G.ComponentCompl S), C₁ ≠ C₂ ∧ a ∈ C₁ ∧ b ∈ C₂ ∧
        (∀ s ∈ S, ∃ u ∈ C₁, G.Adj s u) ∧ (∀ s ∈ S, ∃ w ∈ C₂, G.Adj s w)}
    have hcov : ℱ ⊆ ⋃ p ∈ (N ×ˢ N), P p.1 p.2 := by
      intro S hS
      rcases hS with ⟨⟨hSfin, C₁, C₂, hne, hn₁, hn₂⟩, hvS, hcard⟩
      obtain ⟨a, haC, hva⟩ := hn₁ v hvS
      obtain ⟨b, hbC, hvb⟩ := hn₂ v hvS
      exact Set.mem_biUnion (show (a, b) ∈ N ×ˢ N from ⟨hva, hvb⟩)
        ⟨⟨⟨hSfin, C₁, C₂, hne, hn₁, hn₂⟩, hvS, hcard⟩, C₁, C₂, hne, haC, hbC, hn₁, hn₂⟩
    refine ((hNfin.prod hNfin).biUnion fun p hp ↦ ?_).subset hcov
    rcases p with ⟨a, b⟩
    rcases hp with ⟨hva, hvb⟩
    have hav : a ≠ v := hva.ne.symm
    have hbv : b ≠ v := hvb.ne.symm
    let G' : SimpleGraph ({v}ᶜ : Set V) := G.induce ({v}ᶜ : Set V)
    have _ : G'.LocallyFinite := hLocFinInduce ({v}ᶜ : Set V)
    by_cases hreach : G'.Reachable ⟨a, hav⟩ ⟨b, hbv⟩
    · -- Fix one walk `q` from `a` to `b` in `G - {v}`; every `S ∈ P a b` must hit `q`.
      obtain ⟨q⟩ := hreach
      let Q : Set ({v}ᶜ : Set V) := {z | z ∈ q.support}
      have hQfin : Q.Finite := q.support.finite_toSet
      have hhit : P a b ⊆ ⋃ w ∈ Q, {S ∈ P a b | w.1 ∈ S} := by
        intro S hS
        rcases hS with ⟨hSℱ, C₁, C₂, hne, haC, hbC, hn₁, hn₂⟩
        have hex : ∃ w ∈ q.support, w.1 ∈ S := by
          by_contra hno
          push Not at hno
          have hlift : (G.induce Sᶜ).Reachable ⟨a, C₁.notMem_of_mem haC⟩
              ⟨b, C₂.notMem_of_mem hbC⟩ := by
            have aux : ∀ {x y : ({v}ᶜ : Set V)} (w : G'.Walk x y)
                (hw : ∀ z ∈ w.support, z.1 ∉ S),
                (G.induce Sᶜ).Reachable ⟨x.1, hw x (Walk.start_mem_support w)⟩
                  ⟨y.1, hw y (Walk.end_mem_support w)⟩ := by
              intro x y w
              induction w with
              | nil => intro _; exact .refl _
              | @cons x₁ x₂ x₃ hadj tl ihtl =>
                intro hw
                have hadjS : (G.induce Sᶜ).Adj ⟨x₁.1, hw x₁ (Walk.start_mem_support _)⟩
                    ⟨x₂.1, hw x₂ (List.mem_cons_of_mem _ (Walk.start_mem_support tl))⟩ := hadj
                exact hadjS.reachable.trans
                  (ihtl fun z hz ↦ hw z (List.mem_cons_of_mem _ hz))
            exact aux q hno
          have hmk : G.componentComplMk (C₁.notMem_of_mem haC) =
              G.componentComplMk (C₂.notMem_of_mem hbC) := ConnectedComponent.sound hlift
          have h1 : G.componentComplMk (C₁.notMem_of_mem haC) = C₁ := haC.2
          have h2 : G.componentComplMk (C₂.notMem_of_mem hbC) = C₂ := hbC.2
          exact hne (h1.symm.trans (hmk.trans h2))
        obtain ⟨w, hwq, hwS⟩ := hex
        exact Set.mem_biUnion hwq ⟨⟨hSℱ, C₁, C₂, hne, haC, hbC, hn₁, hn₂⟩, hwS⟩
      refine (hQfin.biUnion fun w _ ↦ ?_).subset hhit
      -- Map `S ↦ Subtype.val ⁻¹' S` injectively into tight separators of `G'` of size `≤ k` at `w`.
      let φ : Set V → Set ({v}ᶜ : Set V) := fun S ↦ Subtype.val ⁻¹' S
      have hinj : Set.InjOn φ {S ∈ P a b | w.1 ∈ S} := by
        intro S₁ hS₁ S₂ hS₂ heq
        ext x
        by_cases hxv : x = v
        · subst hxv; exact ⟨fun _ ↦ hS₂.1.1.2.1, fun _ ↦ hS₁.1.1.2.1⟩
        · have hx' : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈ φ S₁ ↔ ⟨x, hxv⟩ ∈ φ S₂ := by rw [heq]
          exact hx'
      refine ((ih G' w).subset fun S' hS' ↦ ?_).of_finite_image hinj
      obtain ⟨S, ⟨⟨⟨⟨hSfin, _⟩, hvS, hcard⟩, C₁, C₂, hne, _, _, hn₁, hn₂⟩, hwS⟩, rfl⟩ := hS'
      have hS'fin : (φ S).Finite := hSfin.preimage Subtype.val_injective.injOn
      have hval_img : Subtype.val '' (φ S) = S \ {v} := by
        ext x; simp only [φ, Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
          Subtype.exists, Set.mem_compl_iff]
        exact ⟨fun ⟨y, hy, hyS, hyx⟩ ↦ hyx ▸ ⟨hyS, hy⟩, fun ⟨hxS, hxv⟩ ↦ ⟨x, hxv, hxS, rfl⟩⟩
      have hcard' : (φ S).ncard ≤ k := by
        have h1 : (φ S).ncard = (S \ {v}).ncard := by
          rw [← hval_img, Set.ncard_image_of_injective _ Subtype.val_injective]
        have h2 := Set.ncard_sdiff_singleton_add_one hvS hSfin
        omega
      -- Graph isomorphism `G.induce Sᶜ ≃g G'.induce (φ S)ᶜ`.
      let e : G.induce Sᶜ ≃g G'.induce (φ S)ᶜ :=
        { toFun := fun x ↦ ⟨⟨x.1, fun h ↦ x.2 (h ▸ hvS)⟩, x.2⟩
          invFun := fun y ↦ ⟨y.1.1, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hmemC (C : G.ComponentCompl S) (y : ({v}ᶜ : Set V)) :
          y ∈ (C.map e.toHom : G'.ComponentCompl (φ S)) ↔ y.1 ∈ C := by
        constructor
        · intro hy
          have hy' : y ∉ φ S :=
            ComponentCompl.notMem_of_mem (C := (C.map e.toHom : G'.ComponentCompl (φ S))) hy
          obtain ⟨⟨x, hx⟩, hrep⟩ := C.exists_rep
          rw [← hrep] at hy ⊢
          have hreach : (G'.induce (φ S)ᶜ).Reachable (e ⟨x, hx⟩) ⟨y, hy'⟩ :=
            ConnectedComponent.exact hy.2.symm
          obtain ⟨p⟩ := hreach
          exact ⟨hy', (ConnectedComponent.sound ⟨p.map e.symm.toHom⟩).symm⟩
        · intro hy
          have hy' : y.1 ∉ S := C.notMem_of_mem hy
          obtain ⟨⟨x, hx⟩, hrep⟩ := C.exists_rep
          rw [← hrep] at hy ⊢
          have hreach : (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y.1, hy'⟩ :=
            ConnectedComponent.exact hy.2.symm
          obtain ⟨p⟩ := hreach
          exact ⟨hy', (ConnectedComponent.sound ⟨p.map e.toHom⟩).symm⟩
      refine ⟨⟨hS'fin, C₁.map e.toHom, C₂.map e.toHom, fun heq ↦ hne ?_, fun s hs ↦ ?_,
        fun s hs ↦ ?_⟩, hwS, hcard'⟩
      · obtain ⟨⟨x, hx⟩, hrep⟩ := C₁.exists_rep
        have hx1 : (⟨x, fun h ↦ hx (h ▸ hvS)⟩ : ({v}ᶜ : Set V)) ∈
            (C₁.map e.toHom : G'.ComponentCompl (φ S)) :=
          (hmemC C₁ _).mpr ⟨hx, hrep⟩
        have hx2 : x ∈ C₂ := (hmemC C₂ _).mp (heq ▸ hx1)
        exact hrep.symm.trans hx2.2
      · obtain ⟨u, hu, hadj⟩ := hn₁ s.1 hs
        have huv : u ≠ v := fun h ↦ C₁.notMem_of_mem hu (h ▸ hvS)
        exact ⟨⟨u, huv⟩, (hmemC C₁ ⟨u, huv⟩).mpr hu, hadj⟩
      · obtain ⟨u, hu, hadj⟩ := hn₂ s.1 hs
        have huv : u ≠ v := fun h ↦ C₂.notMem_of_mem hu (h ▸ hvS)
        exact ⟨⟨u, huv⟩, (hmemC C₂ ⟨u, huv⟩).mpr hu, hadj⟩
    · -- If `a` and `b` are unreachable in `G - {v}`, then every `S ∈ P a b` must equal `{v}`.
      refine (Set.finite_singleton ({v} : Set V)).subset fun S hS ↦ ?_
      obtain ⟨⟨_, hvS, _⟩, C₁, C₂, _, haC, hbC, hn₁, hn₂⟩ := hS
      rw [Set.mem_singleton_iff]
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hxS ↦ ?_, fun h ↦ h ▸ hvS⟩
      by_contra hxv
      obtain ⟨u₁, hu₁, hadj₁⟩ := hn₁ x hxS
      obtain ⟨u₂, hu₂, hadj₂⟩ := hn₂ x hxS
      have hsub1 : (G.induce Sᶜ).Reachable ⟨a, C₁.notMem_of_mem haC⟩
          ⟨u₁, C₁.notMem_of_mem hu₁⟩ :=
        ConnectedComponent.exact (haC.2.trans hu₁.2.symm)
      have hsub2 : (G.induce Sᶜ).Reachable ⟨u₂, C₂.notMem_of_mem hu₂⟩
          ⟨b, C₂.notMem_of_mem hbC⟩ :=
        ConnectedComponent.exact (hu₂.2.trans hbC.2.symm)
      let ι : G.induce Sᶜ →g G' :=
        { toFun := fun z ↦ ⟨z.1, fun h ↦ z.2 (h ▸ hvS)⟩
          map_rel' := id }
      have hr1 : G'.Reachable ⟨a, hav⟩ ⟨u₁, fun h ↦ C₁.notMem_of_mem hu₁ (h ▸ hvS)⟩ :=
        hsub1.map ι
      have hr2 : G'.Reachable ⟨u₂, fun h ↦ C₂.notMem_of_mem hu₂ (h ▸ hvS)⟩ ⟨b, hbv⟩ :=
        hsub2.map ι
      have hmid1 : G'.Adj ⟨u₁, fun h ↦ C₁.notMem_of_mem hu₁ (h ▸ hvS)⟩ ⟨x, hxv⟩ := hadj₁.symm
      have hmid2 : G'.Adj ⟨x, hxv⟩ ⟨u₂, fun h ↦ C₂.notMem_of_mem hu₂ (h ▸ hvS)⟩ := hadj₂
      exact hreach ((hr1.trans hmid1.reachable).trans (hmid2.reachable.trans hr2))

/-- Every component of `G - (A ∩ B)` lies entirely inside `A \ B` or entirely inside `B \ A`. -/
theorem IsSeparation.hCompCompl_subset_lr {V : Type u} {G : SimpleGraph V}
    {A B : Set V} (h : G.IsSeparation A B) (C : G.ComponentCompl (A ∩ B)) :
    (C : Set V) ⊆ A \ B ∨ (C : Set V) ⊆ B \ A := by
  obtain ⟨⟨u, hu⟩, hrep⟩ := C.exists_rep
  have huC : u ∈ C := ⟨hu, hrep⟩
  rcases h.hMem_lr u with huA | huB
  · left
    intro v hv
    have hvnot : v ∉ A ∩ B := C.notMem_of_mem hv
    have hreach : (G.induce (A ∩ B)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hvnot⟩ :=
      ConnectedComponent.exact (huC.2.trans hv.2.symm)
    obtain ⟨w⟩ := hreach
    have hwA : v ∈ A := by
      have aux : ∀ {x y : ((A ∩ B)ᶜ : Set V)},
          (G.induce (A ∩ B)ᶜ).Walk x y → x.1 ∈ A → y.1 ∈ A := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x₁ x₂ x₃ hadj tl ihtl =>
          intro hx1A
          have hx1B : x₁.1 ∉ B := fun hb ↦ x₁.2 ⟨hx1A, hb⟩
          have hx2A : x₂.1 ∈ A := by
            by_contra hx2A'
            exact (h.hMem_lr x₂.1).elim hx2A' fun hx2B ↦
              h.2 ⟨hx1A, hx1B⟩ ⟨hx2B, hx2A'⟩ hadj
          exact ihtl hx2A
      exact aux w huA
    exact ⟨hwA, fun hvB ↦ hvnot ⟨hwA, hvB⟩⟩
  · right
    intro v hv
    have hvnot : v ∉ A ∩ B := C.notMem_of_mem hv
    have hreach : (G.induce (A ∩ B)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hvnot⟩ :=
      ConnectedComponent.exact (huC.2.trans hv.2.symm)
    obtain ⟨w⟩ := hreach
    have hwB : v ∈ B := by
      have aux : ∀ {x y : ((A ∩ B)ᶜ : Set V)},
          (G.induce (A ∩ B)ᶜ).Walk x y → x.1 ∈ B → y.1 ∈ B := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x₁ x₂ x₃ hadj tl ihtl =>
          intro hx1B
          have hx1A : x₁.1 ∉ A := fun ha ↦ x₁.2 ⟨ha, hx1B⟩
          have hx2B : x₂.1 ∈ B := by
            by_contra hx2B'
            exact (h.hMem_lr x₂.1).elim
              (fun hx2A ↦ h.2 ⟨hx2A, hx2B'⟩ ⟨hx1B, hx1A⟩ hadj.symm) hx2B'
          exact ihtl hx2B
      exact aux w huB
    exact ⟨hwB, fun hvA ↦ hvnot ⟨hvA, hwB⟩⟩

/-- In a connected locally finite graph, only finitely many tight separations of order at most `k`
have a given vertex `v` in their separator. -/
theorem finite_tight_separations_mem {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) (v : V) :
    {p : Set V × Set V | G.IsTightSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite ∧
      (p.1 ∩ p.2).ncard ≤ k ∧ v ∈ p.1 ∩ p.2}.Finite := by
  let 𝒮 := {S : Set V | G.IsTightSeparator S ∧ v ∈ S ∧ S.ncard ≤ k}
  have h𝒮fin : 𝒮.Finite := finite_tight_separators_mem k G v
  have hcov : {p : Set V × Set V | G.IsTightSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite ∧
      (p.1 ∩ p.2).ncard ≤ k ∧ v ∈ p.1 ∩ p.2} ⊆
      ⋃ S ∈ 𝒮, {p : Set V × Set V | G.IsSeparation p.1 p.2 ∧ p.1 ∩ p.2 = S} := by
    intro p ⟨ht, hfin, hcard, hv⟩
    exact Set.mem_biUnion ⟨ht.isTightSeparator hfin, hv, hcard⟩ ⟨ht.1, rfl⟩
  refine (h𝒮fin.biUnion fun S hS ↦ ?_).subset hcov
  have _ : Finite (G.ComponentCompl S) :=
    hFinite_compCompl hconn.preconnected hS.1.1
  let ψ : Set V × Set V → Set (G.ComponentCompl S) := fun p ↦ {C | (C : Set V) ⊆ p.1 \ p.2}
  have hsplit : ∀ {p : Set V × Set V}, G.IsSeparation p.1 p.2 → ∀ {S' : Set V}, p.1 ∩ p.2 = S' →
      ∀ D : G.ComponentCompl S', (D : Set V) ⊆ p.1 \ p.2 ∨ (D : Set V) ⊆ p.2 \ p.1 := by
    rintro p hp _ rfl D; exact hp.hCompCompl_subset_lr D
  have hinj : Set.InjOn ψ {p : Set V × Set V | G.IsSeparation p.1 p.2 ∧ p.1 ∩ p.2 = S} := by
    intro p₁ ⟨hp₁, hS₁⟩ p₂ ⟨hp₂, hS₂⟩ hEq
    have hA : p₁.1 = p₂.1 := by
      ext x
      by_cases hxS : x ∈ S
      · exact ⟨fun _ ↦ (hS₂ ▸ hxS).1, fun _ ↦ (hS₁ ▸ hxS).1⟩
      · let C : G.ComponentCompl S := G.componentComplMk hxS
        have hxC : x ∈ C := G.componentComplMk_mem hxS
        have h1 : x ∈ p₁.1 ↔ C ∈ ψ p₁ := by
          constructor
          · intro hx1
            exact (hsplit hp₁ hS₁ C).resolve_right fun hR ↦ (hR hxC).2 hx1
          · intro hC; exact (hC hxC).1
        have h2 : x ∈ p₂.1 ↔ C ∈ ψ p₂ := by
          constructor
          · intro hx2
            exact (hsplit hp₂ hS₂ C).resolve_right fun hR ↦ (hR hxC).2 hx2
          · intro hC; exact (hC hxC).1
        rw [h1, h2, hEq]
    have hB : p₁.2 = p₂.2 := by
      ext x
      by_cases hxS : x ∈ S
      · exact ⟨fun _ ↦ (hS₂ ▸ hxS).2, fun _ ↦ (hS₁ ▸ hxS).2⟩
      · have hx1 : x ∈ p₁.2 ↔ x ∉ p₁.1 :=
          ⟨fun h2 h1 ↦ hxS (hS₁ ▸ ⟨h1, h2⟩), fun h1 ↦ (hp₁.hMem_lr x).resolve_left h1⟩
        have hx2 : x ∈ p₂.2 ↔ x ∉ p₂.1 :=
          ⟨fun h2 h1 ↦ hxS (hS₂ ▸ ⟨h1, h2⟩), fun h1 ↦ (hp₂.hMem_lr x).resolve_left h1⟩
        rw [hx1, hx2, hA]
    exact Prod.ext hA hB
  exact (Set.toFinite (Set.univ : Set (Set (G.ComponentCompl S)))).subset (Set.subset_univ _)
    |>.of_finite_image hinj

/-- Only finitely many tight separations of order at most `k` intersect a given finite vertex
set `F`. -/
theorem finite_tight_separations_inter {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) {F : Set V} (hF : F.Finite) :
    {p : Set V × Set V | G.IsTightSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite ∧
      (p.1 ∩ p.2).ncard ≤ k ∧ (F ∩ (p.1 ∩ p.2)).Nonempty}.Finite := by
  refine (hF.biUnion fun v _ ↦ finite_tight_separations_mem hconn k v).subset ?_
  rintro p ⟨ht, hfin, hcard, v, hvF, hvS⟩
  exact Set.mem_biUnion hvF ⟨ht, hfin, hcard, hvS⟩

/-- Only finitely many tight separations of order at most `k` separate `u` from `v`. -/
theorem finite_tight_separations_between {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) (u v : V) :
    {p : Set V × Set V | G.IsTightSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite ∧
      (p.1 ∩ p.2).ncard ≤ k ∧ u ∈ p.1 ∧ v ∈ p.2}.Finite := by
  obtain ⟨w⟩ := hconn.preconnected u v
  let F : Set V := {z | z ∈ w.support}
  have hF : F.Finite := w.support.finite_toSet
  refine (finite_tight_separations_inter hconn k hF).subset ?_
  rintro p ⟨ht, hfin, hcard, hu, hv⟩
  obtain ⟨z, hzw, hzS⟩ := ht.1.exists_mem_inter_of_walk hu hv w
  exact ⟨ht, hfin, hcard, z, hzw, hzS⟩

/-- In a connected graph, any tight separation has a nonempty separator. -/
theorem IsTightSeparation.inter_nonempty {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    {A B : Set V} (h : G.IsTightSeparation A B) : (A ∩ B).Nonempty := by
  obtain ⟨hsep, C₁, C₂, hC₁, hC₂, _, _⟩ := h
  obtain ⟨⟨u, hu⟩, hrep1⟩ := C₁.exists_rep
  obtain ⟨⟨v, hv⟩, hrep2⟩ := C₂.exists_rep
  obtain ⟨w⟩ := hconn.preconnected u v
  obtain ⟨z, _, hz⟩ := hsep.exists_mem_inter_of_walk (hC₁ ⟨hu, hrep1⟩).1 (hC₂ ⟨hv, hrep2⟩).1 w
  exact ⟨z, hz⟩

/-- In a connected locally finite graph, every tight separation `p₀` with finite separator crosses
only finitely many tight separations of order at most `k`. -/
theorem finite_tight_separations_crossing {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (k : ℕ) {p₀ : Set V × Set V}
    (hp₀ : G.IsTightSeparation p₀.1 p₀.2) (hfin₀ : (p₀.1 ∩ p₀.2).Finite) :
    {p : Set V × Set V | G.IsTightSeparation p.1 p.2 ∧ (p.1 ∩ p.2).Finite ∧
      (p.1 ∩ p.2).ncard ≤ k ∧ SepCrosses p₀ p}.Finite := by
  obtain ⟨s₀, hs₀⟩ := IsTightSeparation.inter_nonempty hconn hp₀
  let pathTo (x : V) : G.Walk s₀ x := (hconn.preconnected s₀ x).some
  let H₀ : Set V := ⋃ x ∈ p₀.1 ∩ p₀.2, {z | z ∈ (pathTo x).support}
  have hH₀_fin : H₀.Finite := hfin₀.biUnion fun x _ ↦ (pathTo x).support.finite_toSet
  refine (finite_tight_separations_inter hconn k hH₀_fin).subset ?_
  rintro p ⟨ht, hfin, hcard, hcross⟩
  refine ⟨ht, hfin, hcard, ?_⟩
  by_contra hdisj
  have hdisj' : ∀ z ∈ H₀, z ∉ p.1 ∩ p.2 := fun z hzH hzS ↦ hdisj ⟨z, hzH, hzS⟩
  have hs₀H : s₀ ∈ H₀ := Set.mem_biUnion hs₀ (Walk.start_mem_support (pathTo s₀))
  have hs₀notS : s₀ ∉ p.1 ∩ p.2 := hdisj' s₀ hs₀H
  -- Since `H₀` avoids `p.1 ∩ p.2`, all of `p₀.1 ∩ p₀.2` lies on the same strict side of `p`.
  have hall_side : (p₀.1 ∩ p₀.2 ⊆ p.1 \ p.2) ∨ (p₀.1 ∩ p₀.2 ⊆ p.2 \ p.1) := by
    have hside : ∀ {A B : Set V}, G.IsSeparation A B → s₀ ∈ A \ B →
        (∀ z ∈ H₀, z ∉ A ∩ B) → p₀.1 ∩ p₀.2 ⊆ A \ B := by
      intro A B hAB hs₀AB hno x hx
      have hwalk : ∀ {a b : V} (q : G.Walk a b), (∀ z ∈ q.support, z ∉ A ∩ B) →
          a ∈ A \ B → b ∈ A \ B := by
        intro a b q hq
        induction q with
        | nil => exact id
        | @cons u v w huv tl ihtl =>
          intro hu
          have hvnot : v ∉ A ∩ B := hq v (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          have hvA : v ∈ A := by
            by_contra hvA'
            exact (hAB.hMem_lr v).elim hvA' fun hvB ↦ hAB.2 hu ⟨hvB, hvA'⟩ huv
          exact ihtl (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) ⟨hvA, fun hvB ↦ hvnot ⟨hvA, hvB⟩⟩
      exact hwalk (pathTo x) (fun z hz ↦ hno z (Set.mem_biUnion hx hz)) hs₀AB
    rcases ht.1.hMem_lr s₀ with hs1 | hs2
    · exact .inl (hside ht.1 ⟨hs1, fun h2 ↦ hs₀notS ⟨hs1, h2⟩⟩ hdisj')
    · exact .inr (hside ht.1.symm ⟨hs2, fun h1 ↦ hs₀notS ⟨h1, hs2⟩⟩
        (fun z hz h ↦ hdisj' z hz ⟨h.2, h.1⟩))
  -- Helper: if `p₀.1 ∩ p₀.2 ⊆ A \ B` for a tight separation `(A, B)`, then `p₀` and `(A, B)` nest.
  have hnest_of_sub : ∀ {A B : Set V}, G.IsTightSeparation A B → p₀.1 ∩ p₀.2 ⊆ A \ B →
      HNest p₀ (A, B) := by
    intro A B hAB hsub
    have hSne : (A ∩ B).Nonempty := IsTightSeparation.inter_nonempty hconn hAB
    obtain ⟨hsep, D₁, D₂, hD₁, hD₂, _, hn₂⟩ := hAB
    -- First show `A ∩ B` cannot meet both `p₀.1 \ p₀.2` and `p₀.2 \ p₀.1`.
    have hS_one_side : A ∩ B ⊆ p₀.1 \ p₀.2 ∨ A ∩ B ⊆ p₀.2 \ p₀.1 := by
      have hSdisj : ∀ s ∈ A ∩ B, s ∉ p₀.1 ∩ p₀.2 := fun s hs hs0 ↦ (hsub hs0).2 hs.2
      by_contra hboth
      push Not at hboth
      obtain ⟨s₁, hs₁S, hs₁not1⟩ := Set.not_subset.mp hboth.1
      obtain ⟨s₂, hs₂S, hs₂not2⟩ := Set.not_subset.mp hboth.2
      have hs₁2 : s₁ ∈ p₀.2 \ p₀.1 := by
        exact ⟨(hp₀.1.hMem_lr s₁).resolve_left fun h1 ↦
            hs₁not1 ⟨h1, fun h2 ↦ hSdisj s₁ hs₁S ⟨h1, h2⟩⟩,
          fun h1 ↦ hs₁not1 ⟨h1, fun h2 ↦ hSdisj s₁ hs₁S ⟨h1, h2⟩⟩⟩
      have hs₂1 : s₂ ∈ p₀.1 \ p₀.2 := by
        exact ⟨(hp₀.1.hMem_lr s₂).resolve_right fun h2 ↦
            hs₂not2 ⟨h2, fun h1 ↦ hSdisj s₂ hs₂S ⟨h1, h2⟩⟩,
          fun h2 ↦ hs₂not2 ⟨h2, fun h1 ↦ hSdisj s₂ hs₂S ⟨h1, h2⟩⟩⟩
      obtain ⟨u₁, hu₁, hadj₁⟩ := hn₂ s₁ hs₁S
      obtain ⟨u₂, hu₂, hadj₂⟩ := hn₂ s₂ hs₂S
      have hreach : (G.induce (A ∩ B)ᶜ).Reachable ⟨u₁, D₂.notMem_of_mem hu₁⟩
          ⟨u₂, D₂.notMem_of_mem hu₂⟩ := ConnectedComponent.exact (hu₁.2.trans hu₂.2.symm)
      obtain ⟨wD⟩ := hreach
      let ι : G.induce (A ∩ B)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      let w : G.Walk s₁ s₂ := Walk.cons hadj₁ ((wD.map ι).concat hadj₂.symm)
      obtain ⟨z, hzw, hz0⟩ := hp₀.1.exists_mem_inter_of_walk hs₂1.1 hs₁2.1 w.reverse
      have hzw' : z ∈ w.support := by simpa using hzw
      have hzAB : z ∈ A \ B := hsub hz0
      rcases List.mem_cons.mp hzw' with rfl | htl
      · exact hzAB.2 hs₁S.2
      · rw [Walk.support_concat, List.mem_append] at htl
        rcases htl with hmid | hlast
        · rw [Walk.support_map, List.mem_map] at hmid
          obtain ⟨y, hyw, rfl⟩ := hmid
          have hyD2 : y.1 ∈ D₂ := by
            classical
            have hyr : (G.induce (A ∩ B)ᶜ).Reachable ⟨u₁, D₂.notMem_of_mem hu₁⟩ y :=
              ⟨wD.takeUntil y hyw⟩
            exact ⟨y.2, (ConnectedComponent.sound hyr).symm.trans hu₁.2⟩
          exact hzAB.2 (hD₂ hyD2).1
        · rcases List.mem_singleton.mp hlast with rfl
          exact hzAB.2 hs₂S.2
    -- Now if `A ∩ B ⊆ X \ Y` for a separation `(X, Y)` with `X ∩ Y ⊆ A \ B`, then `B ⊆ X ∧ Y ⊆ A`.
    have hfinish : ∀ {X Y : Set V}, G.IsSeparation X Y → X ∩ Y ⊆ A \ B → A ∩ B ⊆ X \ Y →
        HLe (B, A) (X, Y) := by
      intro X Y hXY hXYsub hABsub
      have hBsubX : B ⊆ X := by
        intro x hxB
        by_cases hxA : x ∈ A
        · exact (hABsub ⟨hxA, hxB⟩).1
        · obtain ⟨s, hs⟩ := hSne
          obtain ⟨q⟩ := hconn.preconnected x s
          have aux : ∀ {u v : V} (p : G.Walk u v), u ∈ B \ A → v ∈ A ∩ B →
              ∃ z ∈ A ∩ B, ∃ r : G.Walk u z, ∀ y ∈ r.support, y ∉ X ∩ Y := by
            intro u v p
            induction p with
            | nil => intro hu hv; exact (hu.2 hv.1).elim
            | @cons a b c hab tl ihtl =>
              intro ha hc
              by_cases hbA : b ∈ A
              · have hbB : b ∈ B := by
                  by_contra hbB'
                  exact hsep.2 ⟨hbA, hbB'⟩ ha hab.symm
                refine ⟨b, ⟨hbA, hbB⟩, Walk.cons hab .nil, fun y hy hyXY ↦ ?_⟩
                rcases List.mem_cons.mp hy with rfl | htl'
                · exact (hXYsub hyXY).2 ha.1
                · rcases List.mem_singleton.mp htl' with rfl
                  exact (hXYsub hyXY).2 hbB
              · have hbB : b ∈ B := (hsep.hMem_lr b).resolve_left hbA
                obtain ⟨z, hz, r, hr⟩ := ihtl ⟨hbB, hbA⟩ hc
                refine ⟨z, hz, Walk.cons hab r, fun y hy hyXY ↦ ?_⟩
                rcases List.mem_cons.mp hy with rfl | htl'
                · exact (hXYsub hyXY).2 ha.1
                · exact hr y htl' hyXY
          obtain ⟨z, hzAB, r, hr⟩ := aux q ⟨hxB, hxA⟩ hs
          by_contra hxX
          have hxY : x ∈ Y := (hXY.hMem_lr x).resolve_left hxX
          obtain ⟨w, hwr, hwXY⟩ := hXY.exists_mem_inter_of_walk (hABsub hzAB).1 hxY r.reverse
          exact hr w (by simpa using hwr) hwXY
      refine ⟨hBsubX, fun y hyY ↦ ?_⟩
      by_contra hyA
      have hyB : y ∈ B := (hsep.hMem_lr y).resolve_left hyA
      have hyX : y ∈ X := hBsubX hyB
      exact (hXYsub ⟨hyX, hyY⟩).2 hyB
    rcases hS_one_side with h1 | h2
    · exact .inr (.inr (.inl (hfinish hp₀.1 hsub h1).swap))
    · exact .inl (hfinish hp₀.1.symm (by simpa [Set.inter_comm] using hsub) h2).swap
  rcases hall_side with h1 | h2
  · exact hcross (hnest_of_sub ht h1)
  · exact hcross (hnest_of_sub ht.symm h2).swap_right

/-- Under quasi-transitivity, tight separations of order at most `k` fall into finitely many
`Aut(G)`-orbits (there is a finite set `ℱ` of tight separations such that every tight separation
of order at most `k` is an automorphism image of some element of `ℱ`). -/
theorem exists_finite_orbit_reps_tight_separations {V : Type u} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (k : ℕ) :
    ∃ ℱ : Set (Set V × Set V), ℱ.Finite ∧
      ∀ p : Set V × Set V, G.IsTightSeparation p.1 p.2 → (p.1 ∩ p.2).Finite →
        (p.1 ∩ p.2).ncard ≤ k → ∃ (g : G ≃g G) (q : Set V × Set V), q ∈ ℱ ∧ hMap g q = p := by
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let rep : MulAction.orbitRel.Quotient (G ≃g G) V → V := Quotient.out
  let F₀ : Set V := Set.range rep
  have hF₀ : F₀.Finite := Set.finite_range rep
  refine ⟨{q : Set V × Set V | G.IsTightSeparation q.1 q.2 ∧ (q.1 ∩ q.2).Finite ∧
    (q.1 ∩ q.2).ncard ≤ k ∧ (F₀ ∩ (q.1 ∩ q.2)).Nonempty},
    finite_tight_separations_inter hconn k hF₀, fun p hp hfin hcard ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsTightSeparation.inter_nonempty hconn hp
  let o : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ s
  have hrel : MulAction.orbitRel (G ≃g G) V (rep o) s := Quotient.exact (Quotient.out_eq o)
  obtain ⟨g, hg⟩ := hrel
  let q := hMap g p
  have hq_tight : G.IsTightSeparation q.1 q.2 := sepMap_isTightSeparation g hp
  have hq_inter : q.1 ∩ q.2 = g '' (p.1 ∩ p.2) := hMap_inter g p
  have hq_fin : (q.1 ∩ q.2).Finite := hq_inter ▸ hfin.image _
  have hq_card : (q.1 ∩ q.2).ncard ≤ k := by
    rw [hq_inter, Set.ncard_image_of_injective _ g.injective]; exact hcard
  have hmem : rep o ∈ q.1 ∩ q.2 := by
    rw [hq_inter]; exact ⟨s, hs, hg⟩
  refine ⟨g⁻¹, q, ⟨hq_tight, hq_fin, hq_card, rep o, ⟨o, rfl⟩, hmem⟩, ?_⟩
  simp only [q, ← sepMap_mul, inv_mul_cancel, sepMap_one]

end ThomassenWoessFiniteness

end SimpleGraph
