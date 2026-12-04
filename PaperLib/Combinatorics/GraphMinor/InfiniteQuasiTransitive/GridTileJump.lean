module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TileWings

/-!
# Tile Stage Construction in the Jump Case (Center Escaping to Infinity)

This module proves `SimpleGraph.tileStage_of_jump`: when the center vertex `vQ` of a concentric
tile ring `tileRing R L r hrS` (`1 ≤ r ≤ S`) lies in the unique infinite component `U` of
`G - (tileRing R L r hrS ∪ F)`, a first-hit escape path from `vQ` to the external wing /
other-column boundary `T = wingN ∪ wingSInf ∪ W.wingW ∪ W.wingEInf ∪ otherCols R` produces a
complete `TileStage` across all six landing subcases:

1. Escape to another column `c > m`: right-jump `TileStage` (`exitSpec = some (c, o)`).
2. Escape to another column `c < m`: left-jump `TileStage` (`exitSpec = some (c, o)`).
3. Escape to the East wing `W.wingEInf`: local-cross `TileStage` (`exitSpec = none`).
4. Escape to the West wing `W.wingW`: local-cross `TileStage` (`exitSpec = none`).
5. Escape to the North wing `wingN`: local-cross `TileStage` via `upperArchRing`.
6. Escape to the South ray tail `wingSInf`: local-cross `TileStage` via `lowerArchRing`.

## Main declarations

* `SimpleGraph.tileStage_of_jump`
-/

@[expose] public section

namespace SimpleGraph

universe u

section TileStageOfJump

variable {V : Type u}

/-- Helper: any vertex of a ray segment `raySeg (R i) a b` with `b ≤ hi` that lies on `R j` has
ray index at most `hi`. -/
private lemma raySeg_ray_le_hi {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {i : Fin K} {a b hi : ℕ} (hb : b ≤ hi)
    (j : Fin K) (n : ℕ) (hv : (R j).1 n ∈ raySeg (R i) a b) : n ≤ hi := by
  obtain ⟨n', -, hle, heq⟩ := hv
  by_cases hij : j = i
  · subst hij
    rw [(R j).injective heq.symm]
    exact hle.trans hb
  · exact (Set.disjoint_left.mp (hR hij) ⟨n, rfl⟩ ⟨n', heq⟩).elim

/-- Helper: a ray tail `{v | ∃ n, n₀ < n ∧ r.1 n = v}` is infinite. -/
private lemma rayTail_infinite {G : SimpleGraph V} (r : G.Ray) (n₀ : ℕ) :
    {v : V | ∃ n, n₀ < n ∧ r.1 n = v}.Infinite := by
  have heq : r.1 '' Set.Ioi n₀ = {v : V | ∃ n, n₀ < n ∧ r.1 n = v} := by
    ext v; simp [Set.mem_image, Set.mem_Ioi]
  rw [← heq]
  exact Set.Ioi_infinite n₀ |>.image r.injective.injOn

/-- Helper: a ray tail `{v | ∃ n, n₀ < n ∧ r.1 n = v}` induces a connected subgraph. -/
private lemma rayTail_connected {G : SimpleGraph V} (r : G.Ray) (n₀ : ℕ) :
    (G.induce {v : V | ∃ n, n₀ < n ∧ r.1 n = v}).Connected := by
  let A : Set V := {v : V | ∃ n, n₀ < n ∧ r.1 n = v}
  have hbase : r.1 (n₀ + 1) ∈ A := ⟨n₀ + 1, by omega, rfl⟩
  have hreach : ∀ x : A, (G.induce A).Reachable ⟨r.1 (n₀ + 1), hbase⟩ x := by
    rintro ⟨v, n, hn, rfl⟩
    have hsub : raySeg r (n₀ + 1) n ⊆ A := fun _ ⟨k, hk, _, hkv⟩ ↦ ⟨k, by omega, hkv⟩
    have hconn := connected_induce_raySeg r (lo := n₀ + 1) (hi := n) (by omega)
    exact (hconn.preconnected ⟨r.1 (n₀ + 1), ⟨n₀ + 1, le_rfl, by omega, rfl⟩⟩
      ⟨r.1 n, ⟨n, by omega, le_rfl, rfl⟩⟩).map (G.induceHomOfLE hsub).toHom
  exact (connected_iff _).mpr
    ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨_, hbase⟩⟩⟩

/-- **Jump-Case Tile Stage**: if the center vertex `(R (m, S + 1)).1 (L (S + 1)).lo` of concentric
ring `tileRing R L r hrS` lies in the unique infinite component of `G - (tileRing R L r hrS ∪ F)`,
then a valid `TileStage` exists in middle column `m` avoiding `F` beyond `n₀`. -/
theorem tileStage_of_jump
    {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (h1 : G.IsOneEnded) {m S : ℕ} (hm : 2 ≤ m) (hS : 1 ≤ S)
    {R : Fin ((2 * m + 1) * (2 * S + 3)) → G.Ray}
    (hR : Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)))
    {F : Set V} (hF : F.Finite) {n₀ : ℕ}
    (hF_init : ∀ i, raySeg (R i) 0 n₀ ⊆ F)
    (hF_tail : ∀ i n, n₀ < n → (R i).1 n ∉ F)
    (L : Fin (2 * S + 3) → CombLayer G R)
    (hlo : ∀ t, n₀ + 1 < (L t).lo)
    (hord : ∀ t₁ t₂ : Fin (2 * S + 3), t₁ < t₂ → (L t₁).hi + 1 < (L t₂).lo)
    (hpw : Pairwise (fun t₁ t₂ ↦ Disjoint (L t₁).verts (L t₂).verts))
    (hdisjF : ∀ t, Disjoint (L t).verts F)
    (r : ℕ) (hr1 : 1 ≤ r) (hrS : r ≤ S)
    (hvQ_inf : (R (colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega))).1
        (L ⟨S + 1, by omega⟩).lo ∈
      uniqueInfiniteComp G h1 (tileRing R L r hrS ∪ F) ((tileRing_finite R L r hrS).union hF)) :
    Nonempty (TileStage G R ⟨0, by omega⟩ ⟨S + 1, by omega⟩
      ⟨2 * S + 2, by omega⟩ F n₀) := by
  classical
  have hm_ge : 2 ≤ m := hm
  have hS_ge : 1 ≤ S := hS
  let oW := colRay (m := m) (W := 2 * S + 3) m (by omega) 0 (by omega)
  let oL := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 - r) (by omega)
  let oM := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1) (by omega)
  let oR := colRay (m := m) (W := 2 * S + 3) m (by omega) (S + 1 + r) (by omega)
  let oE := colRay (m := m) (W := 2 * S + 3) m (by omega) (2 * S + 2) (by omega)
  let t0 : Fin (2 * S + 3) := ⟨0, by omega⟩
  let tTop : Fin (2 * S + 3) := ⟨S + 1 - r, by omega⟩
  let tMid : Fin (2 * S + 3) := ⟨S + 1, by omega⟩
  let tBot : Fin (2 * S + 3) := ⟨S + 1 + r, by omega⟩
  let tLast : Fin (2 * S + 3) := ⟨2 * S + 2, by omega⟩
  have hlo0 := hlo t0
  have ht0_Top : (L t0).hi + 1 < (L tTop).lo :=
    hord t0 tTop (Fin.lt_def.mpr (by change 0 < S + 1 - r; omega))
  have htTop_Mid : (L tTop).hi + 1 < (L tMid).lo :=
    hord tTop tMid (Fin.lt_def.mpr (by change S + 1 - r < S + 1; omega))
  have htMid_Bot : (L tMid).hi + 1 < (L tBot).lo :=
    hord tMid tBot (Fin.lt_def.mpr (by change S + 1 < S + 1 + r; omega))
  have htBot_Last : (L tBot).hi + 1 < (L tLast).lo :=
    hord tBot tLast (Fin.lt_def.mpr (by change S + 1 + r < 2 * S + 2; omega))
  have hl0 := (L t0).lo_le_hi
  have hlTop := (L tTop).lo_le_hi
  have hlMid := (L tMid).lo_le_hi
  have hlBot := (L tBot).lo_le_hi
  have hlLast := (L tLast).lo_le_hi
  have hoLM : oL.1 < oM.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hoMR : oM.1 < oR.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hoRE : oR.1 < oE.1 := colRay_lt_of_offset_lt _ _ _ (by omega)
  have hcol_out : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      (colRay (m := m) c.1 c.2 o.1 o.2).1 < oL.1 ∨
        oR.1 < (colRay (m := m) c.1 c.2 o.1 o.2).1 := fun c o hc ↦ by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · exact .inl (colRay_lt_of_col_lt _ _ _ _ hlt)
    · exact .inr (colRay_lt_of_col_lt _ _ _ _ hgt)
  have hcol_ne_oM : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      colRay (m := m) c.1 c.2 o.1 o.2 ≠ oM := fun c o hc h ↦ by
    have := congrArg Fin.val h
    rcases hcol_out c o hc with hlt | hgt <;> omega
  let W : TileWings G R L r hrS F n₀ := buildTileWings hR hord hpw r hr1 hrS F n₀
  let hRF_fin : (tileRing R L r hrS ∪ F).Finite := (tileRing_finite R L r hrS).union hF
  let U : Set V := uniqueInfiniteComp G h1 (tileRing R L r hrS ∪ F) hRF_fin
  let vQ : V := (R oM).1 (L tMid).lo
  let vE_end : V := (R oE).1 (L tLast).hi
  -- Step 1: `vE_end ∈ U` via the infinite connected ray tail on `oE`:
  let tailE : Set V := {v : V | ∃ n, n₀ < n ∧ (R oE).1 n = v}
  have htailE_disj : Disjoint tailE (tileRing R L r hrS ∪ F) := by
    rw [Set.disjoint_union_right]
    refine ⟨(tileRing_disjoint_ray hR L hrS (k := oE) (.inr hoRE)).symm.mono_left
      (rayTail_subset_range _ _), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨n, hn, rfl⟩ hf
    exact hF_tail oE n hn hf
  have htailE_sub_U : tailE ⊆ U :=
    subset_uniqueInfiniteComp_of_infinite_connected h1 hRF_fin htailE_disj
      (rayTail_connected (R oE) n₀) (rayTail_infinite (R oE) n₀)
  have hvE_end_U : vE_end ∈ U := htailE_sub_U ⟨(L tLast).hi, by omega, rfl⟩
  -- Step 2: Walk in `U` from `vQ` to `vE_end`, trimmed to first hit on target boundary `T`:
  obtain ⟨q_in⟩ := (uniqueInfiniteComp_connected h1 hRF_fin).preconnected
    ⟨vQ, hvQ_inf⟩ ⟨vE_end, hvE_end_U⟩
  let q : G.Walk vQ vE_end := q_in.map ⟨Subtype.val, fun h ↦ h⟩
  have hq_U : ∀ z ∈ q.support, z ∈ U := fun z hz ↦ by
    simp only [q, Walk.support_map, List.mem_map] at hz
    obtain ⟨x, -, rfl⟩ := hz; exact x.2
  let T : Set V :=
    wingN R L r hrS n₀ ∪ wingSInf R L r hrS ∪ W.wingW ∪ W.wingEInf ∪ otherCols R
  have hvE_end_T : vE_end ∈ T :=
    .inl (.inr (.inl (.inl ⟨(L tLast).hi, by omega, rfl⟩)))
  obtain ⟨w, q', hwT, -, hq'_sub, hq'_avoid⟩ := walk_prefix_first_hit q T hvE_end_T
  let Q : Set V := {v | v ∈ q'.support}
  have hQ_fin : Q.Finite := q'.support.finite_toSet
  have hQ_conn : (G.induce Q).Connected := connected_induce_walk_support q'
  have hQ_U : ∀ z ∈ Q, z ∈ U := fun z hz ↦ hq_U z (hq'_sub z hz)
  have hQ_disj_ring : Disjoint Q (tileRing R L r hrS) := by
    rw [Set.disjoint_left]
    intro z hz hring
    exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hRF_fin) (.inl hring) (hQ_U z hz)
  have hQ_disj_F : Disjoint Q F := by
    rw [Set.disjoint_left]
    intro z hz hf
    exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hRF_fin) (.inr hf) (hQ_U z hz)
  have hvQ_Q : vQ ∈ Q := q'.start_mem_support
  have hw_Q : w ∈ Q := q'.end_mem_support
  -- Step 3: Uniform ray index bound `hi`:
  obtain ⟨Mq, hMq⟩ := exists_ray_index_bound R hQ_fin
  let hi : ℕ := max (L tLast).hi Mq + 1
  have hhi_last : (L tLast).hi ≤ hi := by dsimp [hi]; omega
  have hhi_last' : (L ⟨2 * S + 2, by omega⟩).hi ≤ hi := hhi_last
  have hhi_Mq : Mq ≤ hi := by dsimp [hi]; omega
  have hn₀_lt_hi : n₀ < hi := by omega
  have hQ_ray_le_hi : ∀ i n, (R i).1 n ∈ Q → n ≤ hi :=
    fun i n h ↦ (hMq i n h).trans hhi_Mq
  have hlo0' : n₀ + 1 < (L ⟨0, by omega⟩).lo := hlo0
  have ht0_Top' : (L ⟨0, by omega⟩).hi + 1 < (L ⟨S + 1 - r, by omega⟩).lo := ht0_Top
  have htTop_Mid' : (L ⟨S + 1 - r, by omega⟩).hi + 1 < (L ⟨S + 1, by omega⟩).lo := htTop_Mid
  have htMid_Bot' : (L ⟨S + 1, by omega⟩).hi + 1 < (L ⟨S + 1 + r, by omega⟩).lo := htMid_Bot
  have htBot_Last' : (L ⟨S + 1 + r, by omega⟩).hi + 1 < (L ⟨2 * S + 2, by omega⟩).lo :=
    htBot_Last
  have hl0' : (L ⟨0, by omega⟩).lo ≤ (L ⟨0, by omega⟩).hi := hl0
  have hlTop' : (L ⟨S + 1 - r, by omega⟩).lo ≤ (L ⟨S + 1 - r, by omega⟩).hi := hlTop
  have hlMid' : (L ⟨S + 1, by omega⟩).lo ≤ (L ⟨S + 1, by omega⟩).hi := hlMid
  have hlBot' : (L ⟨S + 1 + r, by omega⟩).lo ≤ (L ⟨S + 1 + r, by omega⟩).hi := hlBot
  have hlLast' : (L ⟨2 * S + 2, by omega⟩).lo ≤ (L ⟨2 * S + 2, by omega⟩).hi := hlLast
  have hloMid_eq : (L tMid).lo = (L ⟨S + 1, by omega⟩).lo := rfl
  have hhiMid_eq : (L tMid).hi = (L ⟨S + 1, by omega⟩).hi := rfl
  -- Step 4: Shared wing/ring/interval bundles reused across the 6 subcases:
  have hwingW_start : (R oW).1 (n₀ + 1) ∈ W.wingW :=
    .inl (.inl ⟨n₀ + 1, le_rfl, by omega, rfl⟩)
  have hwingE_start : (R oE).1 (n₀ + 1) ∈ W.wingEFin hi :=
    .inl (.inl ⟨n₀ + 1, le_rfl, by omega, rfl⟩)
  have hwingE_end : (R oE).1 hi ∈ W.wingEFin hi :=
    .inl (.inl ⟨hi, by omega, le_rfl, rfl⟩)
  have hwingN_start : (R oM).1 (n₀ + 1) ∈ wingN R L r hrS n₀ :=
    .inl ⟨n₀ + 1, le_rfl, by omega, rfl⟩
  have hwingS_end : (R oM).1 hi ∈ wingSFin R L r hrS hi :=
    ⟨hi, by omega, le_rfl, rfl⟩
  have hwingW_conn : (G.induce W.wingW).Connected := W.wingW_connected hlo hord
  have hwingE_conn : (G.induce (W.wingEFin hi)).Connected :=
    W.wingEFin_connected hlo hord (by omega)
  have hwingN_conn : (G.induce (wingN R L r hrS n₀)).Connected :=
    wingN_connected R L hlo hord r hrS
  have hwingS_conn : (G.induce (wingSFin R L r hrS hi)).Connected :=
    connected_induce_raySeg (R oM) (by omega)
  have hwingE_disj_F : Disjoint (W.wingEFin hi) F :=
    (W.wingEInf_disj_F hdisjF hF_tail).mono_left (W.wingEFin_subset_wingEInf hi)
  have hwingS_disj_F : Disjoint (wingSFin R L r hrS hi) F :=
    (wingSInf_disj_F hlo hF_tail r hrS).mono_left (wingSFin_subset_wingSInf hi)
  have hwingE_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint (W.wingEFin hi) (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) :=
    fun c o hc ↦
      (W.wingEInf_disj_otherCol hR hr1 c o hc).mono_left (W.wingEFin_subset_wingEInf hi)
  have hwingS_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint (wingSFin R L r hrS hi) (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) :=
    fun c o hc ↦
      (wingSInf_disj_otherCol hR L r hrS c o hc).mono_left (wingSFin_subset_wingSInf hi)
  have hring_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint (tileRing R L r hrS) (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) :=
    fun c o hc ↦ tileRing_disjoint_ray hR L hrS (hcol_out c o hc)
  -- Right and left Track-B vertical chains `BR` and `BL`:
  let BR : Set V := wingN R L r hrS n₀ ∪ rightHalfRing R L r hrS ∪ wingSFin R L r hrS hi
  let BL : Set V := wingN R L r hrS n₀ ∪ leftHalfRing R L r hrS ∪ wingSFin R L r hrS hi
  have hBR_fin : BR.Finite :=
    ((wingN_finite R L r hrS n₀).union
      ((tileRing_finite R L r hrS).subset (rightHalfRing_subset_tileRing R L r hrS))).union
      (wingSFin_finite R L r hrS hi)
  have hBL_fin : BL.Finite :=
    ((wingN_finite R L r hrS n₀).union
      ((tileRing_finite R L r hrS).subset (leftHalfRing_subset_tileRing R L r hrS))).union
      (wingSFin_finite R L r hrS hi)
  have hTop_lo_sub : (L tTop).lo - 1 + 1 = (L tTop).lo := by omega
  have hBR_conn : (G.induce BR).Connected := by
    have hu1 : (G.induce (wingN R L r hrS n₀ ∪ rightHalfRing R L r hrS)).Connected :=
      connected_induce_union_of_adj' hwingN_conn (rightHalfRing_connected R L hord r hr1 hrS)
        (.inl ⟨(L tTop).lo - 1, by omega, le_rfl, rfl⟩)
        (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, le_rfl, le_of_lt hoMR⟩,
          (L tTop).raySeg_sub_node oM ⟨(L tTop).lo, le_rfl, hlTop, rfl⟩⟩))))
        (hTop_lo_sub ▸ (R oM).adj ((L tTop).lo - 1))
    exact connected_induce_union_of_adj' hu1 hwingS_conn
      (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, le_rfl, le_of_lt hoMR⟩,
        (L tBot).raySeg_sub_node oM ⟨(L tBot).hi, hlBot, le_rfl, rfl⟩⟩))))
      ⟨(L tBot).hi + 1, le_rfl, by omega, rfl⟩
      ((R oM).adj (L tBot).hi)
  have hBL_conn : (G.induce BL).Connected := by
    have hu1 : (G.induce (wingN R L r hrS n₀ ∪ leftHalfRing R L r hrS)).Connected :=
      connected_induce_union_of_adj' hwingN_conn (leftHalfRing_connected R L hord r hr1 hrS)
        (.inl ⟨(L tTop).lo - 1, by omega, le_rfl, rfl⟩)
        (.inl (.inl (.inl (Set.mem_iUnion.mpr ⟨⟨oM, le_of_lt hoLM, le_rfl⟩,
          (L tTop).raySeg_sub_node oM ⟨(L tTop).lo, le_rfl, hlTop, rfl⟩⟩))))
        (hTop_lo_sub ▸ (R oM).adj ((L tTop).lo - 1))
    exact connected_induce_union_of_adj' hu1 hwingS_conn
      (.inr (.inr (.inl (Set.mem_iUnion.mpr ⟨⟨oM, le_of_lt hoLM, le_rfl⟩,
        (L tBot).raySeg_sub_node oM ⟨(L tBot).hi, hlBot, le_rfl, rfl⟩⟩))))
      ⟨(L tBot).hi + 1, le_rfl, by omega, rfl⟩
      ((R oM).adj (L tBot).hi)
  have hBR_disj_F : Disjoint BR F :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨wingN_disj_F hdisjF hF_tail r hrS,
        (tileRing_disj_F hlo hdisjF hF_tail r hrS).mono_left
          (rightHalfRing_subset_tileRing R L r hrS)⟩,
      hwingS_disj_F⟩
  have hBL_disj_F : Disjoint BL F :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨wingN_disj_F hdisjF hF_tail r hrS,
        (tileRing_disj_F hlo hdisjF hF_tail r hrS).mono_left
          (leftHalfRing_subset_tileRing R L r hrS)⟩,
      hwingS_disj_F⟩
  have hBR_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint BR (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := fun c o hc ↦
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨wingN_disj_otherCol hR L r hrS n₀ c o hc,
        (hring_disj_otherCol c o hc).mono_left (rightHalfRing_subset_tileRing R L r hrS)⟩,
      hwingS_disj_otherCol c o hc⟩
  have hBL_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint BL (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := fun c o hc ↦
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨wingN_disj_otherCol hR L r hrS n₀ c o hc,
        (hring_disj_otherCol c o hc).mono_left (leftHalfRing_subset_tileRing R L r hrS)⟩,
      hwingS_disj_otherCol c o hc⟩
  have hBR_ray_le_hi : ∀ i n, (R i).1 n ∈ BR → n ≤ hi := fun i n hv ↦ by
    rcases hv with (hN | hR') | hS'
    · exact (wingN_ray_le_last hR hord hrS i n hN).trans hhi_last
    · exact (tileRing_ray_le_last hR hord hrS i n
        (rightHalfRing_subset_tileRing R L r hrS hR')).trans hhi_last
    · exact wingSFin_ray_le_hi hR L hrS i n hS'
  have hBL_ray_le_hi : ∀ i n, (R i).1 n ∈ BL → n ≤ hi := fun i n hv ↦ by
    rcases hv with (hN | hL') | hS'
    · exact (wingN_ray_le_last hR hord hrS i n hN).trans hhi_last
    · exact (tileRing_ray_le_last hR hord hrS i n
        (leftHalfRing_subset_tileRing R L r hrS hL')).trans hhi_last
    · exact wingSFin_ray_le_hi hR L hrS i n hS'
  have hwingW_disj_BR : Disjoint W.wingW BR :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨W.wingW_disj_wingN hR hpw hr1,
        (W.wingW_disj_tileRing hR hord hpw hr1).mono_right
          (rightHalfRing_subset_tileRing R L r hrS)⟩,
      (W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _)⟩
  have hwingW_disj_BL : Disjoint W.wingW BL :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨W.wingW_disj_wingN hR hpw hr1,
        (W.wingW_disj_tileRing hR hord hpw hr1).mono_right
          (leftHalfRing_subset_tileRing R L r hrS)⟩,
      (W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _)⟩
  have hwingE_disj_BR : Disjoint (W.wingEFin hi) BR :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(W.wingEInf_disj_wingN hR hpw hr1).mono_left (W.wingEFin_subset_wingEInf hi),
        ((W.wingEInf_disj_tileRing hR hord hpw hr1).mono
          (W.wingEFin_subset_wingEInf hi) (rightHalfRing_subset_tileRing R L r hrS))⟩,
      ((W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono
        (W.wingEFin_subset_wingEInf hi) (raySeg_subset_range _ _ _))⟩
  have hwingE_disj_BL : Disjoint (W.wingEFin hi) BL :=
    Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
      ⟨(W.wingEInf_disj_wingN hR hpw hr1).mono_left (W.wingEFin_subset_wingEInf hi),
        ((W.wingEInf_disj_tileRing hR hord hpw hr1).mono
          (W.wingEFin_subset_wingEInf hi) (leftHalfRing_subset_tileRing R L r hrS))⟩,
      ((W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono
        (W.wingEFin_subset_wingEInf hi) (raySeg_subset_range _ _ _))⟩
  -- Middle-layer horizontal bridge segments `HL` and `HR`:
  let HL : Set V := (L tMid).horizInterval oL oM
  let HR : Set V := (L tMid).horizInterval oM oR
  have hHL_fin : HL.Finite := (L tMid).horizInterval_finite oL oM
  have hHR_fin : HR.Finite := (L tMid).horizInterval_finite oM oR
  have hHL_conn : (G.induce HL).Connected := (L tMid).horizInterval_connected (le_of_lt hoLM)
  have hHR_conn : (G.induce HR).Connected := (L tMid).horizInterval_connected (le_of_lt hoMR)
  have hvW_HL : W.vW ∈ HL := by
    rw [W.vW_eq]
    exact .inl (Set.mem_iUnion.mpr ⟨⟨oL, le_rfl, le_of_lt hoLM⟩,
      (L tMid).raySeg_sub_node oL ⟨W.nW, W.nW_lo, W.nW_hi, rfl⟩⟩)
  have hvQ_HL : vQ ∈ HL :=
    .inl (Set.mem_iUnion.mpr ⟨⟨oM, le_of_lt hoLM, le_rfl⟩,
      (L tMid).raySeg_sub_node oM ⟨(L tMid).lo, le_rfl, hlMid, rfl⟩⟩)
  have hvE_HR : W.vE ∈ HR := by
    rw [W.vE_eq]
    exact .inl (Set.mem_iUnion.mpr ⟨⟨oR, le_of_lt hoMR, le_rfl⟩,
      (L tMid).raySeg_sub_node oR ⟨W.nE, W.nE_lo, W.nE_hi, rfl⟩⟩)
  have hvQ_HR : vQ ∈ HR :=
    .inl (Set.mem_iUnion.mpr ⟨⟨oM, le_rfl, le_of_lt hoMR⟩,
      (L tMid).raySeg_sub_node oM ⟨(L tMid).lo, le_rfl, hlMid, rfl⟩⟩)
  have hHL_disj_F : Disjoint HL F :=
    (hdisjF tMid).mono_left ((L tMid).horizInterval_subset_verts oL oM)
  have hHR_disj_F : Disjoint HR F :=
    (hdisjF tMid).mono_left ((L tMid).horizInterval_subset_verts oM oR)
  have hHL_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint HL (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := fun c o hc ↦ by
    rcases hcol_out c o hc with hlt | hgt
    · exact (L tMid).horizInterval_disj_ray (.inl hlt)
    · exact (L tMid).horizInterval_disj_ray (.inr (lt_trans hoMR hgt))
  have hHR_disj_otherCol : ∀ (c : Fin (2 * m + 1)) (o : Fin (2 * S + 3)), c.1 ≠ m →
      Disjoint HR (Set.range (R (colRay (m := m) c.1 c.2 o.1 o.2)).1) := fun c o hc ↦ by
    rcases hcol_out c o hc with hlt | hgt
    · exact (L tMid).horizInterval_disj_ray (.inl (lt_trans hlt hoLM))
    · exact (L tMid).horizInterval_disj_ray (.inr hgt)
  have hHL_ray_le_hi : ∀ i n, (R i).1 n ∈ HL → n ≤ hi := fun i n hv ↦ by
    have h := ((L tMid).horizInterval_inter_ray hv).2.2.2; omega
  have hHR_ray_le_hi : ∀ i n, (R i).1 n ∈ HR → n ≤ hi := fun i n hv ↦ by
    have h := ((L tMid).horizInterval_inter_ray hv).2.2.2; omega
  have hHL_disj_wingN : Disjoint HL (wingN R L r hrS n₀) := by
    refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ hv ⟨n, -, hhi, rfl⟩
      have := ((L tMid).horizInterval_inter_ray hv).2.2.1; omega
    · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by change 0 < S + 1; omega)))).mono
        ((L tMid).horizInterval_subset_verts oL oM)
        (fun _ h ↦ Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, h⟩))
  have hHR_disj_wingN : Disjoint HR (wingN R L r hrS n₀) := by
    refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ hv ⟨n, -, hhi, rfl⟩
      have := ((L tMid).horizInterval_inter_ray hv).2.2.1; omega
    · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by change 0 < S + 1; omega)))).mono
        ((L tMid).horizInterval_subset_verts oM oR)
        (fun _ h ↦ Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨_, h⟩))
  have hHL_disj_BR : Disjoint HL BR := by
    refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hHL_disj_wingN, ?_⟩, ?_⟩
    · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by change S + 1 - r < S + 1; omega)))).mono
          ((L tMid).horizInterval_subset_verts _ _) ((L tTop).horizInterval_subset_verts _ _)
      · exact ((L tMid).horizInterval_disj_ray (.inr hoMR)).mono_right
          (raySeg_subset_range _ _ _)
      · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (by change S + 1 < S + 1 + r; omega)))).mono
          ((L tMid).horizInterval_subset_verts _ _) ((L tBot).horizInterval_subset_verts _ _)
    · rw [Set.disjoint_left]; rintro _ hv ⟨n, hlo_n, -, rfl⟩
      have := ((L tMid).horizInterval_inter_ray hv).2.2.2; omega
  have hHR_disj_BL : Disjoint HR BL := by
    refine Set.disjoint_union_right.mpr
      ⟨Set.disjoint_union_right.mpr ⟨hHR_disj_wingN, ?_⟩, ?_⟩
    · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hpw (Fin.ne_of_gt (Fin.lt_def.mpr (by change S + 1 - r < S + 1; omega)))).mono
          ((L tMid).horizInterval_subset_verts _ _) ((L tTop).horizInterval_subset_verts _ _)
      · exact ((L tMid).horizInterval_disj_ray (.inl hoLM)).mono_right
          (raySeg_subset_range _ _ _)
      · exact (hpw (Fin.ne_of_lt (Fin.lt_def.mpr (by change S + 1 < S + 1 + r; omega)))).mono
          ((L tMid).horizInterval_subset_verts _ _) ((L tBot).horizInterval_subset_verts _ _)
    · rw [Set.disjoint_left]; rintro _ hv ⟨n, hlo_n, -, rfl⟩
      have := ((L tMid).horizInterval_inter_ray hv).2.2.2; omega
  have hW_HL_Q_conn : (G.induce (W.wingW ∪ HL ∪ Q)).Connected :=
    connected_induce_union_of_inter
      (connected_induce_union_of_adj' hwingW_conn hHL_conn
        (.inr W.pArmW.end_mem_support) hvW_HL W.adj_xW_vW)
      hQ_conn ⟨vQ, .inr hvQ_HL, hvQ_Q⟩
  have hE_HR_Q_conn : (G.induce (W.wingEFin hi ∪ HR ∪ Q)).Connected :=
    connected_induce_union_of_inter
      (connected_induce_union_of_adj' hwingE_conn hHR_conn
        (.inr W.pArmE.end_mem_support) hvE_HR W.adj_xE_vE)
      hQ_conn ⟨vQ, .inr hvQ_HR, hvQ_Q⟩
  -- Step 5: Six-way case split on `w ∈ T`:
  rcases hwT with (((hwN | hwS) | hwW) | hwE) | hwOther
  · -- Subcase 5: `w ∈ wingN` → local cross via `upperArchRing`
    let trackA : Set V := W.wingW ∪ upperArchRing R L r hrS ∪ W.wingEFin hi
    let trackB : Set V := wingN R L r hrS n₀ ∪ Q ∪ raySeg (R oM) (L tMid).lo hi
    have hvW_arch : W.vW ∈ upperArchRing R L r hrS := by
      rw [W.vW_eq]
      exact .inl (.inl ⟨W.nW, by have := W.nW_lo; omega, W.nW_hi, rfl⟩)
    have hvE_arch : W.vE ∈ upperArchRing R L r hrS := by
      rw [W.vE_eq]
      exact .inr ⟨W.nE, by have := W.nE_lo; omega, W.nE_hi, rfl⟩
    have hA_conn : (G.induce trackA).Connected :=
      connected_induce_union_of_adj'
        (connected_induce_union_of_adj' hwingW_conn (upperArchRing_connected R L hord r hr1 hrS)
          (.inr W.pArmW.end_mem_support) hvW_arch W.adj_xW_vW)
        hwingE_conn (.inr hvE_arch) (.inr W.pArmE.end_mem_support) W.adj_xE_vE.symm
    have hB_conn : (G.induce trackB).Connected :=
      connected_induce_union_of_inter
        (connected_induce_union_of_inter hwingN_conn hQ_conn ⟨w, hwN, hw_Q⟩)
        (connected_induce_raySeg (R oM) (by omega))
        ⟨vQ, .inr hvQ_Q, ⟨(L tMid).lo, le_rfl, by omega, rfl⟩⟩
    have hQ_disj_W : Disjoint W.wingW Q := by
      rw [Set.disjoint_left]; intro z hzW hzQ
      by_cases hzw : z = w
      · subst hzw; exact Set.disjoint_left.mp (W.wingW_disj_wingN hR hpw hr1) hzW hwN
      · exact hq'_avoid z hzQ hzw (.inl (.inl (.inr hzW)))
    have hQ_disj_E : Disjoint (W.wingEFin hi) Q := by
      rw [Set.disjoint_left]; intro z hzE hzQ
      have hzE' := W.wingEFin_subset_wingEInf hi hzE
      by_cases hzw : z = w
      · subst hzw; exact Set.disjoint_left.mp (W.wingEInf_disj_wingN hR hpw hr1) hzE' hwN
      · exact hq'_avoid z hzQ hzw (.inl (.inr hzE'))
    have harch_disj_segM : Disjoint (upperArchRing R L r hrS) (raySeg (R oM) (L tMid).lo hi) := by
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hR (Fin.ne_of_lt hoLM)).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
      · rw [Set.disjoint_left]; rintro _ hv ⟨n, hlo_n, -, rfl⟩
        have := ((L tTop).horizInterval_inter_ray hv).2.2.2; omega
      · exact (hR (Fin.ne_of_gt hoMR)).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    refine ⟨{
      hi := hi
      n₀_lt_hi := hn₀_lt_hi
      exitSpec := none
      exitCol_ne := fun _ _ h ↦ by cases h
      trackA := trackA
      trackB := trackB
      trackA_fin := (W.wingW_finite.union
        ((tileRing_finite R L r hrS).subset
          (upperArchRing_subset_tileRing R L hord r hr1 hrS))).union
        (W.wingEFin_finite hi)
      trackB_fin := ((wingN_finite R L r hrS n₀).union hQ_fin).union (raySeg_finite _ _ _)
      trackA_conn := hA_conn
      trackB_conn := hB_conn
      disjoint_AB := by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨W.wingW_disj_wingN hR hpw hr1, hQ_disj_W⟩,
            (W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _)⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨(wingN_disj_tileRing hR hord hpw r hr1 hrS n₀).symm.mono_left
              (upperArchRing_subset_tileRing R L hord r hr1 hrS),
              hQ_disj_ring.symm.mono_left (upperArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
            harch_disj_segM⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨(W.wingEInf_disj_wingN hR hpw hr1).mono_left (W.wingEFin_subset_wingEInf hi),
              hQ_disj_E⟩,
            (W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono
              (W.wingEFin_subset_wingEInf hi) (raySeg_subset_range _ _ _)⟩
      adj_AB := ⟨W.xL, .inl (.inl (.inl (.inr W.pTouchL.end_mem_support))),
        W.wL, .inl (.inl (.inr W.wL_mem)), W.adj_xL_wL⟩
      startA_mem := .inl (.inl hwingW_start)
      startB_mem := .inl (.inl hwingN_start)
      endA_mem := .inr hwingE_end
      endB_mem := .inr ⟨hi, by omega, le_rfl, rfl⟩
      trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨W.wingW_disj_F hdisjF hF_tail,
          (tileRing_disj_F hlo hdisjF hF_tail r hrS).mono_left
            (upperArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
        hwingE_disj_F⟩
      trackB_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨wingN_disj_F hdisjF hF_tail r hrS, hQ_disj_F⟩,
        Set.disjoint_left.mpr (by
          rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail oM n (by omega) hf)⟩
      trackA_disj_otherCol := fun c o hc _ ↦
        Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨W.wingW_disj_otherCol hR hr1 c o hc,
            (hring_disj_otherCol c o hc).mono_left
              (upperArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
          hwingE_disj_otherCol c o hc⟩
      trackB_disj_otherCol := fun c o hc ↦ by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨wingN_disj_otherCol hR L r hrS n₀ c o hc, ?_⟩,
          (hR (hcol_ne_oM c o hc).symm).mono_left (raySeg_subset_range _ _ _)⟩
        rw [Set.disjoint_left]; intro z hzQ hzr
        by_cases hzw : z = w
        · subst hzw
          exact Set.disjoint_left.mp (wingN_disj_otherCol hR L r hrS n₀ c o hc) hwN hzr
        · exact hq'_avoid z hzQ hzw (.inr ⟨c, o, hc, hzr⟩)
      ray_le_hi := fun i n hv ↦ by
        rcases hv with ((hW | hA) | hE) | ((hN | hq) | hseg)
        · exact (W.wingW_ray_le_last hR hord i n hW).trans hhi_last
        · exact (tileRing_ray_le_last hR hord hrS i n
            (upperArchRing_subset_tileRing R L hord r hr1 hrS hA)).trans hhi_last
        · exact W.wingEFin_ray_le_hi hR hord hhi_last i n hE
        · exact (wingN_ray_le_last hR hord hrS i n hN).trans hhi_last
        · exact hQ_ray_le_hi i n hq
        · exact raySeg_ray_le_hi hR le_rfl i n hseg }⟩
  · -- Subcase 6: `w ∈ wingSInf` → local cross via `lowerArchRing`
    obtain ⟨nw, hnw_gt, hnw_eq⟩ := mem_wingSInf_iff.mp hwS
    have hnw_le_hi : nw ≤ hi := hQ_ray_le_hi oM nw (hnw_eq.symm ▸ hw_Q)
    let trackA : Set V := W.wingW ∪ lowerArchRing R L r hrS ∪ W.wingEFin hi
    let trackB : Set V :=
      wingN R L r hrS n₀ ∪ raySeg (R oM) (L tTop).lo (L tMid).lo ∪ Q ∪ raySeg (R oM) nw hi
    have hvW_arch : W.vW ∈ lowerArchRing R L r hrS := by
      rw [W.vW_eq]
      exact .inl (.inl ⟨W.nW, W.nW_lo, by have := W.nW_hi; omega, rfl⟩)
    have hvE_arch : W.vE ∈ lowerArchRing R L r hrS := by
      rw [W.vE_eq]
      exact .inr ⟨W.nE, W.nE_lo, by have := W.nE_hi; omega, rfl⟩
    have hA_conn : (G.induce trackA).Connected :=
      connected_induce_union_of_adj'
        (connected_induce_union_of_adj' hwingW_conn (lowerArchRing_connected R L hord r hr1 hrS)
          (.inr W.pArmW.end_mem_support) hvW_arch W.adj_xW_vW)
        hwingE_conn (.inr hvE_arch) (.inr W.pArmE.end_mem_support) W.adj_xE_vE.symm
    have hB_conn : (G.induce trackB).Connected := by
      have hu1 :
          (G.induce (wingN R L r hrS n₀ ∪ raySeg (R oM) (L tTop).lo (L tMid).lo)).Connected :=
        connected_induce_union_of_adj' hwingN_conn (connected_induce_raySeg (R oM) (by omega))
          (.inl ⟨(L tTop).lo - 1, by omega, le_rfl, rfl⟩)
          ⟨(L tTop).lo, le_rfl, by omega, rfl⟩
          (hTop_lo_sub ▸ (R oM).adj ((L tTop).lo - 1))
      have hu2 := connected_induce_union_of_inter hu1 hQ_conn
        ⟨vQ, .inr ⟨(L tMid).lo, by omega, le_rfl, rfl⟩, hvQ_Q⟩
      exact connected_induce_union_of_inter hu2 (connected_induce_raySeg (R oM) hnw_le_hi)
        ⟨w, .inr hw_Q, ⟨nw, le_rfl, hnw_le_hi, hnw_eq⟩⟩
    have hQ_disj_W : Disjoint W.wingW Q := by
      rw [Set.disjoint_left]; intro z hzW hzQ
      by_cases hzw : z = w
      · subst hzw
        exact Set.disjoint_left.mp (W.wingW_disj_ray_ge_oM hR hr1 le_rfl) hzW ⟨nw, hnw_eq⟩
      · exact hq'_avoid z hzQ hzw (.inl (.inl (.inr hzW)))
    have hQ_disj_E : Disjoint (W.wingEFin hi) Q := by
      rw [Set.disjoint_left]; intro z hzE hzQ
      have hzE' := W.wingEFin_subset_wingEInf hi hzE
      by_cases hzw : z = w
      · subst hzw
        exact Set.disjoint_left.mp (W.wingEInf_disj_ray_le_oM hR hr1 le_rfl) hzE' ⟨nw, hnw_eq⟩
      · exact hq'_avoid z hzQ hzw (.inl (.inr hzE'))
    have harch_disj_seg1 :
        Disjoint (lowerArchRing R L r hrS) (raySeg (R oM) (L tTop).lo (L tMid).lo) := by
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hR (Fin.ne_of_lt hoLM)).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
      · rw [Set.disjoint_left]; rintro _ hv ⟨n, -, hhi_n, rfl⟩
        have := ((L tBot).horizInterval_inter_ray hv).2.2.1; omega
      · exact (hR (Fin.ne_of_gt hoMR)).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _)
    have hseg2_sub_wingS : raySeg (R oM) nw hi ⊆ wingSInf R L r hrS := by
      rintro _ ⟨n, hn, -, rfl⟩; exact ⟨n, by omega, rfl⟩
    refine ⟨{
      hi := hi
      n₀_lt_hi := hn₀_lt_hi
      exitSpec := none
      exitCol_ne := fun _ _ h ↦ by cases h
      trackA := trackA
      trackB := trackB
      trackA_fin := (W.wingW_finite.union
        ((tileRing_finite R L r hrS).subset
          (lowerArchRing_subset_tileRing R L hord r hr1 hrS))).union
        (W.wingEFin_finite hi)
      trackB_fin := (((wingN_finite R L r hrS n₀).union (raySeg_finite _ _ _)).union hQ_fin).union
        (raySeg_finite _ _ _)
      trackA_conn := hA_conn
      trackB_conn := hB_conn
      disjoint_AB := by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨Set.disjoint_union_right.mpr ⟨W.wingW_disj_wingN hR hpw hr1,
              (W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _)⟩,
              hQ_disj_W⟩,
            (W.wingW_disj_ray_ge_oM hR hr1 le_rfl).mono_right (raySeg_subset_range _ _ _)⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨Set.disjoint_union_right.mpr
              ⟨(wingN_disj_tileRing hR hord hpw r hr1 hrS n₀).symm.mono_left
                (lowerArchRing_subset_tileRing R L hord r hr1 hrS), harch_disj_seg1⟩,
              hQ_disj_ring.symm.mono_left (lowerArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
            (wingSInf_disj_tileRing hR hord r hr1 hrS).symm.mono
              (lowerArchRing_subset_tileRing R L hord r hr1 hrS) hseg2_sub_wingS⟩
        · refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
            ⟨Set.disjoint_union_right.mpr
              ⟨(W.wingEInf_disj_wingN hR hpw hr1).mono_left (W.wingEFin_subset_wingEInf hi),
                (W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono
                  (W.wingEFin_subset_wingEInf hi) (raySeg_subset_range _ _ _)⟩,
              hQ_disj_E⟩,
            (W.wingEInf_disj_ray_le_oM hR hr1 le_rfl).mono
              (W.wingEFin_subset_wingEInf hi) (raySeg_subset_range _ _ _)⟩
      adj_AB := ⟨W.xL, .inl (.inl (.inl (.inr W.pTouchL.end_mem_support))),
        W.wL, .inl (.inl (.inl (.inr W.wL_mem))), W.adj_xL_wL⟩
      startA_mem := .inl (.inl hwingW_start)
      startB_mem := .inl (.inl (.inl hwingN_start))
      endA_mem := .inr hwingE_end
      endB_mem := .inr ⟨hi, hnw_le_hi, le_rfl, rfl⟩
      trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨W.wingW_disj_F hdisjF hF_tail,
          (tileRing_disj_F hlo hdisjF hF_tail r hrS).mono_left
            (lowerArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
        hwingE_disj_F⟩
      trackB_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨wingN_disj_F hdisjF hF_tail r hrS,
          Set.disjoint_left.mpr (by
            rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail oM n (by omega) hf)⟩,
          hQ_disj_F⟩,
        (wingSInf_disj_F hlo hF_tail r hrS).mono_left hseg2_sub_wingS⟩
      trackA_disj_otherCol := fun c o hc _ ↦
        Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨W.wingW_disj_otherCol hR hr1 c o hc,
            (hring_disj_otherCol c o hc).mono_left
              (lowerArchRing_subset_tileRing R L hord r hr1 hrS)⟩,
          hwingE_disj_otherCol c o hc⟩
      trackB_disj_otherCol := fun c o hc ↦ by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr ⟨wingN_disj_otherCol hR L r hrS n₀ c o hc,
            (hR (hcol_ne_oM c o hc).symm).mono_left (raySeg_subset_range _ _ _)⟩, ?_⟩,
          (hR (hcol_ne_oM c o hc).symm).mono_left (raySeg_subset_range _ _ _)⟩
        rw [Set.disjoint_left]; intro z hzQ hzr
        by_cases hzw : z = w
        · subst hzw
          exact Set.disjoint_left.mp (wingSInf_disj_otherCol hR L r hrS c o hc) hwS hzr
        · exact hq'_avoid z hzQ hzw (.inr ⟨c, o, hc, hzr⟩)
      ray_le_hi := fun i n hv ↦ by
        rcases hv with ((hW | hA) | hE) | (((hN | hseg1) | hq) | hseg2)
        · exact (W.wingW_ray_le_last hR hord i n hW).trans hhi_last
        · exact (tileRing_ray_le_last hR hord hrS i n
            (lowerArchRing_subset_tileRing R L hord r hr1 hrS hA)).trans hhi_last
        · exact W.wingEFin_ray_le_hi hR hord hhi_last i n hE
        · exact (wingN_ray_le_last hR hord hrS i n hN).trans hhi_last
        · exact raySeg_ray_le_hi hR (by omega) i n hseg1
        · exact hQ_ray_le_hi i n hq
        · exact raySeg_ray_le_hi hR le_rfl i n hseg2 }⟩
  · -- Subcase 4: `w ∈ W.wingW` → local cross using `W.wingW ∪ Q ∪ HR ∪ W.wingEFin hi`
    let trackA : Set V := W.wingW ∪ Q ∪ HR ∪ W.wingEFin hi
    have hA_conn : (G.induce trackA).Connected :=
      connected_induce_union_of_adj'
        (connected_induce_union_of_inter
          (connected_induce_union_of_inter hwingW_conn hQ_conn ⟨w, hwW, hw_Q⟩)
          hHR_conn ⟨vQ, .inr hvQ_Q, hvQ_HR⟩)
        hwingE_conn (.inr hvE_HR) (.inr W.pArmE.end_mem_support) W.adj_xE_vE.symm
    have hQ_disj_BL : Disjoint Q BL := by
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,
        hQ_disj_ring.mono_right (leftHalfRing_subset_tileRing R L r hrS)⟩, ?_⟩
      · rw [Set.disjoint_left]; intro z hzQ hzN
        by_cases hzw : z = w
        · subst hzw; exact Set.disjoint_left.mp (W.wingW_disj_wingN hR hpw hr1) hwW hzN
        · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inl hzN))))
      · rw [Set.disjoint_left]; intro z hzQ hzS
        have hzS' := wingSFin_subset_wingSInf hi hzS
        by_cases hzw : z = w
        · subst hzw
          exact Set.disjoint_left.mp (W.wingW_disj_ray_ge_oM hR hr1 le_rfl) hwW
            (rayTail_subset_range _ _ hzS')
        · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inr hzS'))))
    refine ⟨{
      hi := hi
      n₀_lt_hi := hn₀_lt_hi
      exitSpec := none
      exitCol_ne := fun _ _ h ↦ by cases h
      trackA := trackA
      trackB := BL
      trackA_fin := ((W.wingW_finite.union hQ_fin).union hHR_fin).union (W.wingEFin_finite hi)
      trackB_fin := hBL_fin
      trackA_conn := hA_conn
      trackB_conn := hBL_conn
      disjoint_AB := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hwingW_disj_BL, hQ_disj_BL⟩, hHR_disj_BL⟩,
        hwingE_disj_BL⟩
      adj_AB := ⟨W.xL, .inl (.inl (.inl (.inl (.inr W.pTouchL.end_mem_support)))),
        W.wL, .inl (.inl (.inr W.wL_mem)), W.adj_xL_wL⟩
      startA_mem := .inl (.inl (.inl hwingW_start))
      startB_mem := .inl (.inl hwingN_start)
      endA_mem := .inr hwingE_end
      endB_mem := .inr hwingS_end
      trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_F hdisjF hF_tail, hQ_disj_F⟩,
          hHR_disj_F⟩,
        hwingE_disj_F⟩
      trackB_disj_F := hBL_disj_F
      trackA_disj_otherCol := fun c o hc _ ↦ by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_otherCol hR hr1 c o hc, ?_⟩,
            hHR_disj_otherCol c o hc⟩,
          hwingE_disj_otherCol c o hc⟩
        rw [Set.disjoint_left]; intro z hzQ hzr
        by_cases hzw : z = w
        · subst hzw; exact Set.disjoint_left.mp (W.wingW_disj_otherCol hR hr1 c o hc) hwW hzr
        · exact hq'_avoid z hzQ hzw (.inr ⟨c, o, hc, hzr⟩)
      trackB_disj_otherCol := hBL_disj_otherCol
      ray_le_hi := fun i n hv ↦ by
        rcases hv with (((hW | hq) | hR') | hE) | hB
        · exact (W.wingW_ray_le_last hR hord i n hW).trans hhi_last
        · exact hQ_ray_le_hi i n hq
        · exact hHR_ray_le_hi i n hR'
        · exact W.wingEFin_ray_le_hi hR hord hhi_last i n hE
        · exact hBL_ray_le_hi i n hB }⟩
  · -- Subcase 3: `w ∈ W.wingEInf` → local cross using `W.wingW ∪ HL ∪ Q ∪ W.wingEFin hi`
    have hwE_fin : w ∈ W.wingEFin hi := by
      rcases hwE with (⟨nw, hnw, rfl⟩ | htr) | hae
      · exact .inl (.inl ⟨nw, by omega, hQ_ray_le_hi oE nw hw_Q, rfl⟩)
      · exact .inl (.inr htr)
      · exact .inr hae
    let trackA : Set V := W.wingW ∪ HL ∪ Q ∪ W.wingEFin hi
    have hA_conn : (G.induce trackA).Connected :=
      connected_induce_union_of_inter hW_HL_Q_conn hwingE_conn ⟨w, .inr hw_Q, hwE_fin⟩
    have hQ_disj_BR : Disjoint Q BR := by
      refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,
        hQ_disj_ring.mono_right (rightHalfRing_subset_tileRing R L r hrS)⟩, ?_⟩
      · rw [Set.disjoint_left]; intro z hzQ hzN
        by_cases hzw : z = w
        · subst hzw; exact Set.disjoint_left.mp (W.wingEInf_disj_wingN hR hpw hr1) hwE hzN
        · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inl hzN))))
      · rw [Set.disjoint_left]; intro z hzQ hzS
        have hzS' := wingSFin_subset_wingSInf hi hzS
        by_cases hzw : z = w
        · subst hzw
          exact Set.disjoint_left.mp (W.wingEInf_disj_ray_le_oM hR hr1 le_rfl) hwE
            (rayTail_subset_range _ _ hzS')
        · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inr hzS'))))
    refine ⟨{
      hi := hi
      n₀_lt_hi := hn₀_lt_hi
      exitSpec := none
      exitCol_ne := fun _ _ h ↦ by cases h
      trackA := trackA
      trackB := BR
      trackA_fin := ((W.wingW_finite.union hHL_fin).union hQ_fin).union (W.wingEFin_finite hi)
      trackB_fin := hBR_fin
      trackA_conn := hA_conn
      trackB_conn := hBR_conn
      disjoint_AB := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨hwingW_disj_BR, hHL_disj_BR⟩, hQ_disj_BR⟩,
        hwingE_disj_BR⟩
      adj_AB := ⟨W.xL, .inl (.inl (.inl (.inl (.inr W.pTouchL.end_mem_support)))),
        W.wL, .inl (.inl (.inr W.wL_mem)), W.adj_xL_wL⟩
      startA_mem := .inl (.inl (.inl hwingW_start))
      startB_mem := .inl (.inl hwingN_start)
      endA_mem := .inr hwingE_end
      endB_mem := .inr hwingS_end
      trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_F hdisjF hF_tail, hHL_disj_F⟩,
          hQ_disj_F⟩,
        hwingE_disj_F⟩
      trackB_disj_F := hBR_disj_F
      trackA_disj_otherCol := fun c o hc _ ↦ by
        refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_otherCol hR hr1 c o hc,
            hHL_disj_otherCol c o hc⟩, ?_⟩,
          hwingE_disj_otherCol c o hc⟩
        rw [Set.disjoint_left]; intro z hzQ hzr
        by_cases hzw : z = w
        · subst hzw; exact Set.disjoint_left.mp (W.wingEInf_disj_otherCol hR hr1 c o hc) hwE hzr
        · exact hq'_avoid z hzQ hzw (.inr ⟨c, o, hc, hzr⟩)
      trackB_disj_otherCol := hBR_disj_otherCol
      ray_le_hi := fun i n hv ↦ by
        rcases hv with (((hW | hL') | hq) | hE) | hB
        · exact (W.wingW_ray_le_last hR hord i n hW).trans hhi_last
        · exact hHL_ray_le_hi i n hL'
        · exact hQ_ray_le_hi i n hq
        · exact W.wingEFin_ray_le_hi hR hord hhi_last i n hE
        · exact hBR_ray_le_hi i n hB }⟩
  · -- Subcases 1 & 2: `w ∈ otherCols R`, say `w = (R (colRay c o)).1 nw` with `c.1 ≠ m`
    obtain ⟨c, o, hc_ne, nw, hnw_eq⟩ := mem_otherCols_iff.mp hwOther
    let kC := colRay (m := m) c.1 c.2 o.1 o.2
    have hnw_gt_n₀ : n₀ < nw := by
      by_contra hle
      exact Set.disjoint_left.mp hQ_disj_F hw_Q
        (hF_init kC ⟨nw, Nat.zero_le _, by omega, hnw_eq⟩)
    have hnw_le_hi : nw ≤ hi := hQ_ray_le_hi kC nw (hnw_eq.symm ▸ hw_Q)
    let segC : Set V := raySeg (R kC) nw hi
    have hsegC_conn : (G.induce segC).Connected := connected_induce_raySeg (R kC) hnw_le_hi
    have hsegC_disj_F : Disjoint segC F :=
      Set.disjoint_left.mpr (by rintro _ ⟨n, hn, -, rfl⟩ hf; exact hF_tail kC n (by omega) hf)
    have hQ_disj_wingN : Disjoint Q (wingN R L r hrS n₀) := by
      rw [Set.disjoint_left]; intro z hzQ hzN
      by_cases hzw : z = w
      · subst hzw
        exact Set.disjoint_left.mp
          (wingN_disj_otherCol hR L r hrS n₀ c o hc_ne) hzN ⟨nw, hnw_eq⟩
      · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inl hzN))))
    have hQ_disj_wingS : Disjoint Q (wingSFin R L r hrS hi) := by
      rw [Set.disjoint_left]; intro z hzQ hzS
      have hzS' := wingSFin_subset_wingSInf hi hzS
      by_cases hzw : z = w
      · subst hzw
        exact Set.disjoint_left.mp
          (wingSInf_disj_otherCol hR L r hrS c o hc_ne) hzS' ⟨nw, hnw_eq⟩
      · exact hq'_avoid z hzQ hzw (.inl (.inl (.inl (.inr hzS'))))
    have hQ_disj_otherCol_ne : ∀ (c' : Fin (2 * m + 1)) (o' : Fin (2 * S + 3)),
        c'.1 ≠ m → (∀ o'', some (c, o) ≠ some (c', o'')) →
        Disjoint Q (Set.range (R (colRay (m := m) c'.1 c'.2 o'.1 o'.2)).1) := by
      intro c' o' hc' hne
      have hc'_ne : c' ≠ c := fun h ↦ hne o (congrArg some (Prod.ext h.symm rfl))
      have hray_ne : kC ≠ colRay (m := m) c'.1 c'.2 o'.1 o'.2 := fun h ↦ by
        rcases lt_or_gt_of_ne (fun heq : c.1 = c'.1 ↦ hc'_ne (Fin.ext heq.symm)) with hlt | hgt
        · exact ne_of_lt (colRay_lt_of_col_lt _ _ _ _ hlt) h
        · exact ne_of_gt (colRay_lt_of_col_lt _ _ _ _ hgt) h
      rw [Set.disjoint_left]; intro z hzQ hzr
      by_cases hzw : z = w
      · subst hzw; exact Set.disjoint_left.mp (hR hray_ne) ⟨nw, hnw_eq⟩ hzr
      · exact hq'_avoid z hzQ hzw (.inr ⟨c', o', hc', hzr⟩)
    have hsegC_disj_otherCol_ne : ∀ (c' : Fin (2 * m + 1)) (o' : Fin (2 * S + 3)),
        (∀ o'', some (c, o) ≠ some (c', o'')) →
        Disjoint segC (Set.range (R (colRay (m := m) c'.1 c'.2 o'.1 o'.2)).1) := by
      intro c' o' hne
      have hc'_ne : c' ≠ c := fun h ↦ hne o (congrArg some (Prod.ext h.symm rfl))
      have hray_ne : kC ≠ colRay (m := m) c'.1 c'.2 o'.1 o'.2 := fun h ↦ by
        rcases lt_or_gt_of_ne (fun heq : c.1 = c'.1 ↦ hc'_ne (Fin.ext heq.symm)) with hlt | hgt
        · exact ne_of_lt (colRay_lt_of_col_lt _ _ _ _ hlt) h
        · exact ne_of_gt (colRay_lt_of_col_lt _ _ _ _ hgt) h
      exact (hR hray_ne).mono_left (raySeg_subset_range _ _ _)
    by_cases hcm : c.1 < m
    · -- Subcase 2: left jump (`c.1 < m`)
      let trackA : Set V := W.wingEFin hi ∪ HR ∪ Q ∪ segC
      have hA_conn : (G.induce trackA).Connected :=
        connected_induce_union_of_inter hE_HR_Q_conn hsegC_conn
          ⟨w, .inr hw_Q, ⟨nw, le_rfl, hnw_le_hi, hnw_eq⟩⟩
      refine ⟨{
        hi := hi
        n₀_lt_hi := hn₀_lt_hi
        exitSpec := some (c, o)
        exitCol_ne := fun c' _ h ↦ by
          have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * S + 3) ↦ p.1.1)
            (Option.some.inj h)
          dsimp at this; omega
        trackA := trackA
        trackB := BL
        trackA_fin := ((W.wingEFin_finite hi |>.union hHR_fin).union hQ_fin).union
          (raySeg_finite _ _ _)
        trackB_fin := hBL_fin
        trackA_conn := hA_conn
        trackB_conn := hBL_conn
        disjoint_AB := by
          refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_left.mpr ⟨hwingE_disj_BL, hHR_disj_BL⟩, ?_⟩, ?_⟩
          · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
              ⟨hQ_disj_wingN, hQ_disj_ring.mono_right (leftHalfRing_subset_tileRing R L r hrS)⟩,
              hQ_disj_wingS⟩
          · exact (hBL_disj_otherCol c o hc_ne).symm.mono_left (raySeg_subset_range _ _ _)
        adj_AB := ⟨W.xR, .inl (.inl (.inl (.inl (.inr W.pTouchR.end_mem_support)))),
          W.wR, .inl (.inl (.inr W.wR_mem)), W.adj_xR_wR⟩
        startA_mem := by
          have hent : tileEntryRay (⟨0, by omega⟩ : Fin (2 * S + 3)) ⟨2 * S + 2, by omega⟩
              (some (c, o)) = oE := by
            change (if c.1 < m then oE else oW) = oE
            rw [ite_eq_left hcm]
          rw [hent]
          exact .inl (.inl (.inl hwingE_start))
        startB_mem := .inl (.inl hwingN_start)
        endA_mem := by
          rw [tileExitRay_some]
          exact .inr ⟨hi, hnw_le_hi, le_rfl, rfl⟩
        endB_mem := .inr hwingS_end
        trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr ⟨hwingE_disj_F, hHR_disj_F⟩, hQ_disj_F⟩,
          hsegC_disj_F⟩
        trackB_disj_F := hBL_disj_F
        trackA_disj_otherCol := fun c' o' hc' hne ↦
          Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_left.mpr ⟨hwingE_disj_otherCol c' o' hc',
              hHR_disj_otherCol c' o' hc'⟩,
              hQ_disj_otherCol_ne c' o' hc' hne⟩,
            hsegC_disj_otherCol_ne c' o' hne⟩
        trackB_disj_otherCol := hBL_disj_otherCol
        ray_le_hi := fun i n hv ↦ by
          rcases hv with (((hE | hR') | hq) | hC) | hB
          · exact W.wingEFin_ray_le_hi hR hord hhi_last i n hE
          · exact hHR_ray_le_hi i n hR'
          · exact hQ_ray_le_hi i n hq
          · exact raySeg_ray_le_hi hR le_rfl i n hC
          · exact hBL_ray_le_hi i n hB }⟩
    · -- Subcase 1: right jump (`m < c.1`)
      let trackA : Set V := W.wingW ∪ HL ∪ Q ∪ segC
      have hA_conn : (G.induce trackA).Connected :=
        connected_induce_union_of_inter hW_HL_Q_conn hsegC_conn
          ⟨w, .inr hw_Q, ⟨nw, le_rfl, hnw_le_hi, hnw_eq⟩⟩
      refine ⟨{
        hi := hi
        n₀_lt_hi := hn₀_lt_hi
        exitSpec := some (c, o)
        exitCol_ne := fun c' _ h ↦ by
          have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * S + 3) ↦ p.1.1)
            (Option.some.inj h)
          dsimp at this; omega
        trackA := trackA
        trackB := BR
        trackA_fin := ((W.wingW_finite.union hHL_fin).union hQ_fin).union (raySeg_finite _ _ _)
        trackB_fin := hBR_fin
        trackA_conn := hA_conn
        trackB_conn := hBR_conn
        disjoint_AB := by
          refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_left.mpr ⟨hwingW_disj_BR, hHL_disj_BR⟩, ?_⟩, ?_⟩
          · exact Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr
              ⟨hQ_disj_wingN,
                hQ_disj_ring.mono_right (rightHalfRing_subset_tileRing R L r hrS)⟩,
              hQ_disj_wingS⟩
          · exact (hBR_disj_otherCol c o hc_ne).symm.mono_left (raySeg_subset_range _ _ _)
        adj_AB := ⟨W.xL, .inl (.inl (.inl (.inl (.inr W.pTouchL.end_mem_support)))),
          W.wL, .inl (.inl (.inr W.wL_mem)), W.adj_xL_wL⟩
        startA_mem := by
          have hent : tileEntryRay (⟨0, by omega⟩ : Fin (2 * S + 3)) ⟨2 * S + 2, by omega⟩
              (some (c, o)) = oW := by
            change (if c.1 < m then oE else oW) = oW
            rw [ite_eq_right hcm]
          rw [hent]
          exact .inl (.inl (.inl hwingW_start))
        startB_mem := .inl (.inl hwingN_start)
        endA_mem := by
          rw [tileExitRay_some]
          exact .inr ⟨hi, hnw_le_hi, le_rfl, rfl⟩
        endB_mem := .inr hwingS_end
        trackA_disj_F := Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
          ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_F hdisjF hF_tail, hHL_disj_F⟩,
            hQ_disj_F⟩,
          hsegC_disj_F⟩
        trackB_disj_F := hBR_disj_F
        trackA_disj_otherCol := fun c' o' hc' hne ↦
          Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
            ⟨Set.disjoint_union_left.mpr ⟨W.wingW_disj_otherCol hR hr1 c' o' hc',
              hHL_disj_otherCol c' o' hc'⟩,
              hQ_disj_otherCol_ne c' o' hc' hne⟩,
            hsegC_disj_otherCol_ne c' o' hne⟩
        trackB_disj_otherCol := hBR_disj_otherCol
        ray_le_hi := fun i n hv ↦ by
          rcases hv with (((hW | hL') | hq) | hC) | hB
          · exact (W.wingW_ray_le_last hR hord i n hW).trans hhi_last
          · exact hHL_ray_le_hi i n hL'
          · exact hQ_ray_le_hi i n hq
          · exact raySeg_ray_le_hi hR le_rfl i n hC
          · exact hBR_ray_le_hi i n hB }⟩

end TileStageOfJump

end SimpleGraph
