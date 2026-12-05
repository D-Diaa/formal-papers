module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexCrossing

/-!
# Hexagonal Exploration and Four-Arc Site-Percolation Duality

This module develops boundary-vertex-colored exploration on any finite set `D : Finset (ℤ × ℤ)`
of triangular-lattice sites (`exploreNext`, `explorePrev`, `exploreWalk`, `exploredFaces`),
proves edge-simplicity, termination, and locality (`exploreWalkAux_eq_of_eqOn_exploredFaces`),
and deduces exact four-arc site-percolation duality (`hex_four_arc_duality`) and the RSW
lowest-crossing upper-component disjointness theorem (`disjoint_upperComp_exploredFaces`).
-/

@[expose] public section

namespace ProbabilityTheory

open Set Finset

/-! ### Section 1: Boundary-Vertex-Colored Exploration Core -/

section ExploreCore

/-- The finite set of directed dual edges having at least one incident face in `D`. -/
def inDomEdges (D : Finset (ℤ × ℤ)) : Finset HexDirEdge :=
  (domDirEdges D).filter fun e ↦ hexLeft e ∈ D ∨ hexRight e ∈ D

@[simp]
theorem mem_inDomEdges_iff {D : Finset (ℤ × ℤ)} {e : HexDirEdge} :
    e ∈ inDomEdges D ↔ hexLeft e ∈ D ∨ hexRight e ∈ D := by
  simp only [inDomEdges, Finset.mem_filter, and_iff_right_iff_imp]
  rintro (hL | hR)
  · exact mem_domDirEdges_of_left hL
  · exact mem_domDirEdges_of_right hR

theorem hexRev_mem_inDomEdges_iff {D : Finset (ℤ × ℤ)} {e : HexDirEdge} :
    hexRev e ∈ inDomEdges D ↔ e ∈ inDomEdges D := by
  simp [or_comm]

/-- Effective site color of face `f` as viewed from dual vertex `z`: inside `D` it uses `σ f`,
and outside `D` it uses the boundary-vertex coloring `β z`. -/
def effColor (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (z : HexVertex) (f : ℤ × ℤ) : Bool :=
  if f ∈ D then σ f else β z

@[simp]
theorem effColor_of_mem {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {z : HexVertex} {f : ℤ × ℤ} (hf : f ∈ D) :
    effColor D β σ z f = σ f := by
  simp only [effColor, hf, ↓reduceIte]

@[simp]
theorem effColor_of_notMem {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {z : HexVertex} {f : ℤ × ℤ} (hf : f ∉ D) :
    effColor D β σ z f = β z := by
  simp only [effColor, hf, ↓reduceIte]

/-- Target-vertex bichromatic invariant: viewed from `hexTarget e`, `hexLeft e` is `true` and
`hexRight e` is `false`. -/
def invTgt (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : Bool :=
  effColor D β σ (hexTarget e) (hexLeft e) && !effColor D β σ (hexTarget e) (hexRight e)

/-- Source-vertex bichromatic invariant: viewed from `e.1`, `hexLeft e` is `true` and
`hexRight e` is `false`. -/
def invSrc (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : Bool :=
  effColor D β σ e.1 (hexLeft e) && !effColor D β σ e.1 (hexRight e)

@[simp]
theorem invTgt_eq_true {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} :
    invTgt D β σ e = true ↔
      effColor D β σ (hexTarget e) (hexLeft e) = true ∧
      effColor D β σ (hexTarget e) (hexRight e) = false := by
  simp [invTgt]

@[simp]
theorem invSrc_eq_true {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} :
    invSrc D β σ e = true ↔
      effColor D β σ e.1 (hexLeft e) = true ∧
      effColor D β σ e.1 (hexRight e) = false := by
  simp [invSrc]

theorem mem_inDomEdges_of_invTgt {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invTgt D β σ e = true) : e ∈ inDomEdges D := by
  rw [invTgt_eq_true] at h
  rw [mem_inDomEdges_iff]
  by_contra hnot
  push Not at hnot
  rw [effColor_of_notMem hnot.1, effColor_of_notMem hnot.2] at h
  exact Bool.noConfusion (h.1.symm.trans h.2)

theorem mem_inDomEdges_of_invSrc {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invSrc D β σ e = true) : e ∈ inDomEdges D := by
  rw [invSrc_eq_true] at h
  rw [mem_inDomEdges_iff]
  by_contra hnot
  push Not at hnot
  rw [effColor_of_notMem hnot.1, effColor_of_notMem hnot.2] at h
  exact Bool.noConfusion (h.1.symm.trans h.2)

theorem invSrc_eq_invTgt_of_mem {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (hL : hexLeft e ∈ D) (hR : hexRight e ∈ D) :
    invSrc D β σ e = invTgt D β σ e := by
  simp [invSrc, invTgt, hL, hR]

/-- One forward step of the boundary-vertex-colored hexagonal exploration. -/
def exploreNext (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : HexDirEdge :=
  let w := hexTarget e
  let r := hexRevIdx e.1 e.2
  if effColor D β σ w (hexFace w (r + 1)) then (w, r + 1) else (w, r + 2)

/-- One backward step of the boundary-vertex-colored hexagonal exploration. -/
def explorePrev (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : HexDirEdge :=
  if effColor D β σ e.1 (hexFace e.1 (e.2 + 1)) then hexRev (e.1, e.2 + 2)
  else hexRev (e.1, e.2 + 1)

@[simp]
theorem exploreNext_src (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : (exploreNext D β σ e).1 = hexTarget e := by
  dsimp only [exploreNext]; split_ifs <;> rfl

@[simp]
theorem explorePrev_target (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (e : HexDirEdge) : hexTarget (explorePrev D β σ e) = e.1 := by
  dsimp only [explorePrev]; split_ifs <;> simp

private lemma fin3_add1_add2 (r : Fin 3) : r + 1 + 2 = r := by fin_cases r <;> decide

private lemma fin3_add2_add2 (r : Fin 3) : r + 2 + 2 = r + 1 := by fin_cases r <;> decide

private lemma fin3_add1_add1 (r : Fin 3) : r + 1 + 1 = r + 2 := by fin_cases r <;> decide

private lemma fin3_add2_add1 (r : Fin 3) : r + 2 + 1 = r := by fin_cases r <;> decide

theorem exploreNext_invSrc {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invTgt D β σ e = true) :
    invSrc D β σ (exploreNext D β σ e) = true := by
  rw [invTgt_eq_true] at h
  rw [invSrc_eq_true]
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [exploreNext]
  split_ifs with hf
  · refine ⟨by simpa [hexLeft_def] using hf, ?_⟩
    rw [hexRight_def, fin3_add1_add2, hexTarget_def, hlr.1, ← hexRight_def, ← hexTarget_def]
    exact h.2
  · refine ⟨?_, by rw [hexRight_def, fin3_add2_add2]; exact Bool.eq_false_iff.mpr hf⟩
    rw [hexLeft_def, hexTarget_def, hlr.2, ← hexLeft_def, ← hexTarget_def]
    exact h.1

theorem explorePrev_invTgt {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invSrc D β σ e = true) :
    invTgt D β σ (explorePrev D β σ e) = true := by
  rw [invSrc_eq_true] at h
  rw [invTgt_eq_true]
  dsimp only [explorePrev]
  split_ifs with hf
  · rw [hexTarget_hexRev, hexLeft_hexRev, hexRight_hexRev, hexRight_def, fin3_add2_add2]
    exact ⟨hf, by simpa [hexLeft_def, hexRight_def] using h.2⟩
  · rw [hexTarget_hexRev, hexLeft_hexRev, hexRight_hexRev, hexRight_def, fin3_add1_add2]
    exact ⟨by simpa [hexLeft_def] using h.1, Bool.eq_false_iff.mpr hf⟩

theorem explorePrev_exploreNext {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invTgt D β σ e = true) :
    explorePrev D β σ (exploreNext D β σ e) = e := by
  rw [invTgt_eq_true] at h
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [exploreNext, explorePrev]
  split_ifs with h1 h2 h3
  · rw [fin3_add1_add2]; exact hexRev_hexRev e
  · exfalso; apply h2
    rw [fin3_add1_add1, hexTarget_def, hlr.2, ← hexLeft_def, ← hexTarget_def]
    exact h.1
  · exfalso
    rw [fin3_add2_add1, hexTarget_def, hlr.1, ← hexRight_def, ← hexTarget_def] at h3
    exact Bool.noConfusion (h3.symm.trans h.2)
  · rw [fin3_add2_add1]; exact hexRev_hexRev e

theorem exploreNext_explorePrev {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {e : HexDirEdge} (h : invSrc D β σ e = true) :
    exploreNext D β σ (explorePrev D β σ e) = e := by
  rw [invSrc_eq_true] at h
  have hrev_idx : ∀ (z : HexVertex) (j : Fin 3),
      hexRevIdx (hexRev (z, j)).1 (hexRev (z, j)).2 = j :=
    fun z j ↦ congrArg Prod.snd (hexRev_hexRev (z, j))
  dsimp only [explorePrev, exploreNext]
  split_ifs with h1 h2 h3
  · rw [hexTarget_hexRev, hrev_idx, fin3_add2_add1]
  · exfalso; apply h2
    rw [hexTarget_hexRev, hrev_idx, fin3_add2_add1]
    dsimp only; rw [← hexLeft_def]; exact h.1
  · exfalso
    rw [hexTarget_hexRev, hrev_idx, fin3_add1_add1] at h3
    dsimp only at h3; rw [← hexRight_def] at h3
    exact Bool.noConfusion (h3.symm.trans h.2)
  · rw [hexTarget_hexRev, hrev_idx, fin3_add1_add2]

theorem exploreNext_mem_inDomEdges {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {e : HexDirEdge} (h : invTgt D β σ e = true) :
    exploreNext D β σ e ∈ inDomEdges D :=
  mem_inDomEdges_of_invSrc (exploreNext_invSrc h)

theorem exploreNext_faces_adj {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    (e : HexDirEdge) :
    (hexLeft (exploreNext D β σ e) = hexLeft e ∨
      SimpleGraph.triangularLatticeGraph.Adj (hexLeft e) (hexLeft (exploreNext D β σ e))) ∧
    (hexRight (exploreNext D β σ e) = hexRight e ∨
      SimpleGraph.triangularLatticeGraph.Adj (hexRight e) (hexRight (exploreNext D β σ e))) := by
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [exploreNext]
  split_ifs with hf
  · refine ⟨Or.inr ?_, Or.inl ?_⟩
    · have hL : hexLeft e = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) := by
        rw [hexTarget_def, hlr.2, hexLeft_def]
      rw [hL, hexLeft_def]
      exact hexFace_adj_hexFace (hexTarget e)
        (by dsimp only; generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide)
    · rw [hexRight_def, fin3_add1_add2, hexTarget_def, hlr.1, hexRight_def]
  · refine ⟨Or.inl ?_, Or.inr ?_⟩
    · rw [hexLeft_def, hexTarget_def, hlr.2, hexLeft_def]
    · have hR : hexRight e = hexFace (hexTarget e) (hexRevIdx e.1 e.2) := by
        rw [hexTarget_def, hlr.1, hexRight_def]
      rw [hR, hexRight_def, fin3_add2_add2]
      exact hexFace_adj_hexFace (hexTarget e)
        (by generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide)

/-- Fuel-bounded exploration walk stopping when `stop e = true` or `invTgt D β σ e = false`. -/
def exploreWalkAux (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (stop : HexDirEdge → Bool) : ℕ → HexDirEdge → List HexDirEdge
  | 0, e => [e]
  | n + 1, e =>
    if stop e || !invTgt D β σ e then [e]
    else e :: exploreWalkAux D β σ stop n (exploreNext D β σ e)

/-- Full exploration walk on `D` with fuel `(inDomEdges D).card`. -/
def exploreWalk (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (stop : HexDirEdge → Bool) (e₀ : HexDirEdge) : List HexDirEdge :=
  exploreWalkAux D β σ stop (inDomEdges D).card e₀

@[simp]
theorem exploreWalkAux_ne_nil (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (stop : HexDirEdge → Bool) (n : ℕ) (e : HexDirEdge) :
    exploreWalkAux D β σ stop n e ≠ [] := by
  cases n with
  | zero => simp [exploreWalkAux]
  | succ k => dsimp only [exploreWalkAux]; split_ifs <;> simp

@[simp]
theorem exploreWalkAux_head (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (stop : HexDirEdge → Bool) (n : ℕ) (e : HexDirEdge) :
    (exploreWalkAux D β σ stop n e).head (exploreWalkAux_ne_nil D β σ stop n e) = e := by
  cases n with
  | zero => rfl
  | succ k => dsimp only [exploreWalkAux]; split_ifs <;> rfl

theorem exploreWalkAux_length_le (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool) (σ : (ℤ × ℤ) → Bool)
    (stop : HexDirEdge → Bool) (n : ℕ) (e : HexDirEdge) :
    (exploreWalkAux D β σ stop n e).length ≤ n + 1 := by
  induction n generalizing e with
  | zero => simp [exploreWalkAux]
  | succ k ih =>
    dsimp only [exploreWalkAux]
    split_ifs
    · simp
    · simp only [List.length_cons]; linarith [ih (exploreNext D β σ e)]

theorem exploreWalkAux_getElem_succ {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {n : ℕ} {e : HexDirEdge} :
    ∀ {i : ℕ} (hi : i + 1 < (exploreWalkAux D β σ stop n e).length),
      stop ((exploreWalkAux D β σ stop n e)[i]) = false ∧
      invTgt D β σ ((exploreWalkAux D β σ stop n e)[i]) = true ∧
      (exploreWalkAux D β σ stop n e)[i + 1] =
        exploreNext D β σ ((exploreWalkAux D β σ stop n e)[i]) := by
  induction n generalizing e with
  | zero =>
    intro i hi; simp [exploreWalkAux] at hi
  | succ k ih =>
    intro i hi
    dsimp only [exploreWalkAux] at hi ⊢
    split_ifs at hi ⊢ with hstop
    · simp at hi
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at hstop
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        refine ⟨hstop.1, hstop.2, ?_⟩
        rw [← List.head_eq_getElem_zero]
        exact exploreWalkAux_head D β σ stop k (exploreNext D β σ e)
      | succ j =>
        simp only [List.getElem_cons_succ]
        exact ih (Nat.lt_of_succ_lt_succ hi)

theorem exploreWalkAux_getElem_zero {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} (n : ℕ) (e : HexDirEdge) :
    (exploreWalkAux D β σ stop n e)[0]'(List.length_pos_iff.mpr
      (exploreWalkAux_ne_nil D β σ stop n e)) = e := by
  rw [← List.head_eq_getElem_zero]; exact exploreWalkAux_head D β σ stop n e

theorem exploreWalkAux_subset_inDomEdges {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {n : ℕ} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ inDomEdges D) :
    ∀ e ∈ exploreWalkAux D β σ stop n e₀, e ∈ inDomEdges D := by
  induction n generalizing e₀ with
  | zero => simpa [exploreWalkAux] using he₀
  | succ k ih =>
    intro e he
    dsimp only [exploreWalkAux] at he
    split_ifs at he with hstop
    · exact List.mem_singleton.mp he ▸ he₀
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at hstop
      rcases List.mem_cons.mp he with rfl | hmem
      · exact he₀
      · exact ih (exploreNext_mem_inDomEdges hstop.2) e hmem

theorem exploreWalkAux_nodup {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} (n : ℕ) {e₀ : HexDirEdge}
    (hsrc : invSrc D β σ e₀ = false) :
    (exploreWalkAux D β σ stop n e₀).Nodup := by
  set W := exploreWalkAux D β σ stop n e₀
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  suffices ∀ d, ∀ i j (hi : i < W.length) (hj : j < W.length),
      i < j → i ≤ d → W[i] ≠ W[j] by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (this i i j hi hj hlt le_rfl)
    · rfl
    · exact absurd hij.symm (this j j i hj hi hgt le_rfl)
  intro d
  induction d with
  | zero =>
    intro i j hi hj hlt hi0 heq
    have hi' : i = 0 := Nat.eq_zero_of_le_zero hi0
    subst hi'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hlt)
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := n) (e := e₀) (i := m) hj
    have h0 : W[0] = e₀ := exploreWalkAux_getElem_zero n e₀
    have hinv := exploreNext_invSrc hstep.2.1
    rw [← hstep.2.2, ← heq, h0] at hinv
    exact Bool.noConfusion (hinv.symm.trans hsrc)
  | succ k ih =>
    intro i j hi hj hlt hik heq
    by_cases hi0 : i = 0
    · exact ih 0 j (hi0 ▸ hi) hj (hi0 ▸ hlt) (Nat.zero_le k) (hi0 ▸ heq)
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hsi := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := n) (e := e₀) (i := i') hi
      have hsj := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := n) (e := e₀) (i := j') hj
      have hprev : W[i']'(Nat.lt_of_succ_lt hi) = W[j']'(Nat.lt_of_succ_lt hj) := by
        rw [← explorePrev_exploreNext hsi.2.1, ← explorePrev_exploreNext hsj.2.1,
          ← hsi.2.2, ← hsj.2.2, heq]
      exact ih i' j' (Nat.lt_of_succ_lt hi) (Nat.lt_of_succ_lt hj) (by omega) (by omega) hprev

theorem exploreWalkAux_getLast_of_length_lt {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {n : ℕ} {e₀ : HexDirEdge}
    (hlen : (exploreWalkAux D β σ stop n e₀).length ≤ n) :
    let e := (exploreWalkAux D β σ stop n e₀).getLast (exploreWalkAux_ne_nil D β σ stop n e₀)
    stop e = true ∨ invTgt D β σ e = false := by
  induction n generalizing e₀ with
  | zero =>
    have := List.length_pos_iff.mpr (exploreWalkAux_ne_nil D β σ stop 0 e₀)
    omega
  | succ k ih =>
    cases hstop : (stop e₀ || !invTgt D β σ e₀) with
    | true =>
      have hdef : exploreWalkAux D β σ stop (k + 1) e₀ = [e₀] := by
        simp only [exploreWalkAux, hstop, ↓reduceIte]
      have hlast : (exploreWalkAux D β σ stop (k + 1) e₀).getLast
          (exploreWalkAux_ne_nil D β σ stop (k + 1) e₀) = e₀ := by
        simp only [hdef, List.getLast_singleton]
      dsimp only
      rw [hlast]
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hstop
    | false =>
      have hdef : exploreWalkAux D β σ stop (k + 1) e₀ =
          e₀ :: exploreWalkAux D β σ stop k (exploreNext D β σ e₀) := by
        simp only [exploreWalkAux, hstop, Bool.false_eq_true, ↓reduceIte]
      have hlen' : (exploreWalkAux D β σ stop k (exploreNext D β σ e₀)).length ≤ k := by
        rw [hdef, List.length_cons] at hlen; omega
      have hne := exploreWalkAux_ne_nil D β σ stop k (exploreNext D β σ e₀)
      have hlast : (exploreWalkAux D β σ stop (k + 1) e₀).getLast
          (exploreWalkAux_ne_nil D β σ stop (k + 1) e₀) =
          (exploreWalkAux D β σ stop k (exploreNext D β σ e₀)).getLast hne := by
        simp only [hdef, List.getLast_cons hne]
      dsimp only
      rw [hlast]
      exact ih hlen'

/-- Every exploration walk starting in `inDomEdges D` with `invSrc = false` terminates at an edge
where `stop = true` or `invTgt = false`. -/
theorem exploreWalk_terminated {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {stop : HexDirEdge → Bool} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ inDomEdges D) (hsrc : invSrc D β σ e₀ = false) :
    let e := (exploreWalk D β σ stop e₀).getLast
      (exploreWalkAux_ne_nil D β σ stop (inDomEdges D).card e₀)
    stop e = true ∨ invTgt D β σ e = false := by
  have hnodup := exploreWalkAux_nodup (inDomEdges D).card (stop := stop) hsrc
  have hsub : (exploreWalk D β σ stop e₀).toFinset ⊆ inDomEdges D := by
    intro e he
    exact exploreWalkAux_subset_inDomEdges he₀ e (List.mem_toFinset.mp he)
  have hlen : (exploreWalk D β σ stop e₀).length ≤ (inDomEdges D).card := by
    dsimp only [exploreWalk]
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  exact exploreWalkAux_getLast_of_length_lt hlen

/-- Faces in `D` on the left of edges of a dual walk `W`. -/
def leftFaces (D : Finset (ℤ × ℤ)) (W : List HexDirEdge) : Finset (ℤ × ℤ) :=
  (W.toFinset.image hexLeft).filter (· ∈ D)

/-- Faces in `D` on the right of edges of a dual walk `W`. -/
def rightFaces (D : Finset (ℤ × ℤ)) (W : List HexDirEdge) : Finset (ℤ × ℤ) :=
  (W.toFinset.image hexRight).filter (· ∈ D)

/-- All faces in `D` revealed along either side of a dual walk `W`. -/
def exploredFaces (D : Finset (ℤ × ℤ)) (W : List HexDirEdge) : Finset (ℤ × ℤ) :=
  leftFaces D W ∪ rightFaces D W

@[simp]
theorem mem_leftFaces_iff {D : Finset (ℤ × ℤ)} {W : List HexDirEdge} {u : ℤ × ℤ} :
    u ∈ leftFaces D W ↔ (∃ e ∈ W, hexLeft e = u) ∧ u ∈ D := by
  simp [leftFaces]

@[simp]
theorem mem_rightFaces_iff {D : Finset (ℤ × ℤ)} {W : List HexDirEdge} {u : ℤ × ℤ} :
    u ∈ rightFaces D W ↔ (∃ e ∈ W, hexRight e = u) ∧ u ∈ D := by
  simp [rightFaces]

@[simp]
theorem mem_exploredFaces_iff {D : Finset (ℤ × ℤ)} {W : List HexDirEdge} {u : ℤ × ℤ} :
    u ∈ exploredFaces D W ↔ (∃ e ∈ W, hexLeft e = u ∨ hexRight e = u) ∧ u ∈ D := by
  simp only [exploredFaces, Finset.mem_union, mem_leftFaces_iff, mem_rightFaces_iff]
  constructor
  · rintro (⟨⟨e, he, hL⟩, hu⟩ | ⟨⟨e, he, hR⟩, hu⟩)
    · exact ⟨⟨e, he, Or.inl hL⟩, hu⟩
    · exact ⟨⟨e, he, Or.inr hR⟩, hu⟩
  · rintro ⟨⟨e, he, hL | hR⟩, hu⟩
    · exact Or.inl ⟨⟨e, he, hL⟩, hu⟩
    · exact Or.inr ⟨⟨e, he, hR⟩, hu⟩

theorem exploreWalkAux_left_true_right_false {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {n : ℕ} {e₀ : HexDirEdge}
    (h0 : invTgt D β σ e₀ = true) :
    (∀ u ∈ leftFaces D (exploreWalkAux D β σ stop n e₀), σ u = true) ∧
    (∀ u ∈ rightFaces D (exploreWalkAux D β σ stop n e₀), σ u = false) := by
  have hall : ∀ e ∈ exploreWalkAux D β σ stop n e₀,
      invTgt D β σ e = true ∨ invSrc D β σ e = true := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    cases i with
    | zero => left; rwa [exploreWalkAux_getElem_zero]
    | succ j =>
      right
      have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := n) (e := e₀) (i := j) hi
      rw [hstep.2.2]
      exact exploreNext_invSrc hstep.2.1
  constructor
  · intro u hu
    rw [mem_leftFaces_iff] at hu
    obtain ⟨⟨e, he, rfl⟩, hD⟩ := hu
    rcases hall e he with ht | hs
    · rw [invTgt_eq_true, effColor_of_mem hD] at ht; exact ht.1
    · rw [invSrc_eq_true, effColor_of_mem hD] at hs; exact hs.1
  · intro u hu
    rw [mem_rightFaces_iff] at hu
    obtain ⟨⟨e, he, rfl⟩, hD⟩ := hu
    rcases hall e he with ht | hs
    · rw [invTgt_eq_true, effColor_of_mem hD] at ht; exact ht.2
    · rw [invSrc_eq_true, effColor_of_mem hD] at hs; exact hs.2

/-- **Locality of Exploration**: `exploreWalkAux` depends on `σ` only through `exploredFaces`. -/
theorem exploreWalkAux_eq_of_eqOn_exploredFaces {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ σ' : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {n : ℕ} {e₀ : HexDirEdge}
    (heq : ∀ u ∈ exploredFaces D (exploreWalkAux D β σ stop n e₀), σ' u = σ u) :
    exploreWalkAux D β σ' stop n e₀ = exploreWalkAux D β σ stop n e₀ := by
  induction n generalizing e₀ with
  | zero => rfl
  | succ k ih =>
    have he₀_mem : e₀ ∈ exploreWalkAux D β σ stop (k + 1) e₀ := by
      have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ) (stop := stop) (k + 1) e₀
      have hmem := List.getElem_mem (l := exploreWalkAux D β σ stop (k + 1) e₀) (n := 0)
        (List.length_pos_iff.mpr (exploreWalkAux_ne_nil D β σ stop (k + 1) e₀))
      rwa [h0] at hmem
    have hinv_eq : invTgt D β σ' e₀ = invTgt D β σ e₀ := by
      simp only [invTgt, effColor]
      congr 1
      · split_ifs with hL
        · exact heq _ (mem_exploredFaces_iff.mpr ⟨⟨e₀, he₀_mem, Or.inl rfl⟩, hL⟩)
        · rfl
      · congr 1
        split_ifs with hR
        · exact heq _ (mem_exploredFaces_iff.mpr ⟨⟨e₀, he₀_mem, Or.inr rfl⟩, hR⟩)
        · rfl
    dsimp only [exploreWalkAux]
    rw [hinv_eq]
    split_ifs with hstop
    · rfl
    · have he1_mem : exploreNext D β σ e₀ ∈ exploreWalkAux D β σ stop (k + 1) e₀ := by
        simp only [exploreWalkAux, hstop]
        refine List.mem_cons_of_mem _ ?_
        have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ) (stop := stop) k
          (exploreNext D β σ e₀)
        have hmem := List.getElem_mem
          (l := exploreWalkAux D β σ stop k (exploreNext D β σ e₀)) (n := 0)
          (List.length_pos_iff.mpr (exploreWalkAux_ne_nil D β σ stop k (exploreNext D β σ e₀)))
        rwa [h0] at hmem
      have hnext_eq : exploreNext D β σ' e₀ = exploreNext D β σ e₀ := by
        set w := hexTarget e₀
        set r := hexRevIdx e₀.1 e₀.2
        have hf3 : effColor D β σ' w (hexFace w (r + 1)) =
            effColor D β σ w (hexFace w (r + 1)) := by
          by_cases hD : hexFace w (r + 1) ∈ D
          · rw [effColor_of_mem hD, effColor_of_mem hD]
            apply heq
            refine mem_exploredFaces_iff.mpr ⟨⟨exploreNext D β σ e₀, he1_mem, ?_⟩, hD⟩
            dsimp only [exploreNext]
            split_ifs
            · left; rfl
            · right; rw [hexRight_def, fin3_add2_add2]
          · rw [effColor_of_notMem hD, effColor_of_notMem hD]
        simp only [exploreNext, w, r, hf3]
      rw [hnext_eq]
      congr 1
      apply ih
      intro u hu
      apply heq
      rw [mem_exploredFaces_iff] at hu ⊢
      refine ⟨?_, hu.2⟩
      obtain ⟨e, he, hside⟩ := hu.1
      refine ⟨e, ?_, hside⟩
      simp only [exploreWalkAux, hstop]
      exact List.mem_cons_of_mem _ he

end ExploreCore

/-! ### Section 2: Two-Arc Boundary Coloring, Four-Arc Duality, and Upper Component -/

section FourArcDuality

/-- The finite set of boundary edges `(bdryNext D)^[k] e₀` for `k ∈ [a, b)`. -/
def bdryArc (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (a b : ℕ) : Finset HexDirEdge :=
  (Finset.Ico a b).image fun k ↦ (bdryNext D)^[k] e₀

@[simp]
theorem mem_bdryArc_iff {D : Finset (ℤ × ℤ)} {e₀ e : HexDirEdge} {a b : ℕ} :
    e ∈ bdryArc D e₀ a b ↔ ∃ k, a ≤ k ∧ k < b ∧ (bdryNext D)^[k] e₀ = e := by
  simp [bdryArc, and_assoc]

/-- Two-arc boundary-vertex coloring: `true` on the source vertices of `(bdryNext D)^[k] e₀`
for `k < M`, and `false` elsewhere. -/
def bdryBeta (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (M : ℕ) (z : HexVertex) : Bool :=
  decide (z ∈ (Finset.range M).image fun k ↦ ((bdryNext D)^[k] e₀).1)

theorem bdryNext_source_inj {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {i j : ℕ} (hi : i < bdryOrbitLen D e₀) (hj : j < bdryOrbitLen D e₀)
    (h : ((bdryNext D)^[i] e₀).1 = ((bdryNext D)^[j] e₀).1) : i = j := by
  have heq := bdryEdges_source_inj (bdryNext_iterate_mem he₀ i) (bdryNext_iterate_mem he₀ j) h
  exact bdryOrbit_injOn he₀ hi hj heq

theorem bdryBeta_bdryNext_source {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M k : ℕ} (hMN : M < bdryOrbitLen D e₀) (hk : k < bdryOrbitLen D e₀) :
    bdryBeta D e₀ M ((bdryNext D)^[k] e₀).1 = decide (k < M) := by
  simp only [bdryBeta, Finset.mem_image, Finset.mem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, heq⟩
    have := bdryNext_source_inj he₀ (lt_trans hj hMN) hk heq
    omega
  · intro hlt
    exact ⟨k, hlt, rfl⟩

theorem bdryNext_target_eq_source_succ {D : Finset (ℤ × ℤ)} (e₀ : HexDirEdge) (k : ℕ) :
    hexTarget ((bdryNext D)^[k] e₀) = ((bdryNext D)^[k + 1] e₀).1 := by
  rw [Function.iterate_succ_apply', bdryNext_source]

theorem bdryPrev_bdryNext_iterate {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (k : ℕ) :
    bdryPrev D ((bdryNext D)^[k + 1] e₀) = (bdryNext D)^[k] e₀ := by
  rw [Function.iterate_succ_apply', bdryPrev_bdryNext (bdryNext_iterate_mem he₀ k)]

theorem bdryPrev_base {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) :
    bdryPrev D e₀ = (bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀ := by
  have hpos := (bdryOrbitLen_spec he₀).1
  have hret := (bdryOrbitLen_spec he₀).2.1
  conv_lhs => rw [← hret, show bdryOrbitLen D e₀ = (bdryOrbitLen D e₀ - 1) + 1 by omega]
  exact bdryPrev_bdryNext_iterate he₀ (bdryOrbitLen D e₀ - 1)

/-- Starting directed dual edge for two-arc exploration with cut at `M`. -/
def startEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (M : ℕ) (σ : (ℤ × ℤ) → Bool) : HexDirEdge :=
  let e := (bdryNext D)^[M - 1] e₀
  if σ (hexLeft e) then e else hexRev e

/-- Unique terminating directed dual edge for two-arc exploration. -/
noncomputable def endEdge (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (σ : (ℤ × ℤ) → Bool) :
    HexDirEdge :=
  let e := (bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀
  if σ (hexLeft e) then e else hexRev e

theorem startEdge_mem_inDomEdges {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (M : ℕ) (σ : (ℤ × ℤ) → Bool) :
    startEdge D e₀ M σ ∈ inDomEdges D := by
  have hm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (M - 1))
  dsimp only [startEdge]
  split_ifs
  · exact mem_inDomEdges_iff.mpr (Or.inl hm.1)
  · exact mem_inDomEdges_iff.mpr (Or.inr (by rw [hexRight_hexRev]; exact hm.1))

theorem invSrc_bdryEdge_iff {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M k : ℕ} (hMN : M < bdryOrbitLen D e₀) (hk : k < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invSrc D (bdryBeta D e₀ M) σ ((bdryNext D)^[k] e₀) = true ↔
      σ (hexLeft ((bdryNext D)^[k] e₀)) = true ∧ M ≤ k := by
  have hm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
  rw [invSrc_eq_true, effColor_of_mem hm.1, effColor_of_notMem hm.2,
    bdryBeta_bdryNext_source he₀ hMN hk]
  simp [decide_eq_false_iff_not]

theorem invTgt_bdryEdge_iff {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M k : ℕ} (hMN : M < bdryOrbitLen D e₀) (_hk : k < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invTgt D (bdryBeta D e₀ M) σ ((bdryNext D)^[k] e₀) = true ↔
      σ (hexLeft ((bdryNext D)^[k] e₀)) = true ∧ M ≤ (k + 1) % bdryOrbitLen D e₀ := by
  have hm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
  rw [invTgt_eq_true, effColor_of_mem hm.1, effColor_of_notMem hm.2,
    bdryNext_target_eq_source_succ, ← bdryNext_iterate_mod he₀ (k + 1),
    bdryBeta_bdryNext_source he₀ hMN (Nat.mod_lt _ (bdryOrbitLen_spec he₀).1)]
  simp [decide_eq_false_iff_not]

theorem invSrc_rev_bdryEdge_iff {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M k : ℕ} (hMN : M < bdryOrbitLen D e₀) (_hk : k < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invSrc D (bdryBeta D e₀ M) σ (hexRev ((bdryNext D)^[k] e₀)) = true ↔
      (k + 1) % bdryOrbitLen D e₀ < M ∧ σ (hexLeft ((bdryNext D)^[k] e₀)) = false := by
  have hm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
  rw [invSrc_eq_true, hexLeft_hexRev, hexRight_hexRev, effColor_of_notMem hm.2,
    effColor_of_mem hm.1, hexRev_def]
  change bdryBeta D e₀ M (hexTarget ((bdryNext D)^[k] e₀)) = true ∧
    σ (hexLeft ((bdryNext D)^[k] e₀)) = false ↔ _
  rw [bdryNext_target_eq_source_succ, ← bdryNext_iterate_mod he₀ (k + 1),
    bdryBeta_bdryNext_source he₀ hMN (Nat.mod_lt _ (bdryOrbitLen_spec he₀).1)]
  simp

theorem invTgt_rev_bdryEdge_iff {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M k : ℕ} (hMN : M < bdryOrbitLen D e₀) (hk : k < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invTgt D (bdryBeta D e₀ M) σ (hexRev ((bdryNext D)^[k] e₀)) = true ↔
      k < M ∧ σ (hexLeft ((bdryNext D)^[k] e₀)) = false := by
  have hm := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
  rw [invTgt_eq_true, hexTarget_hexRev, hexLeft_hexRev, hexRight_hexRev, effColor_of_notMem hm.2,
    effColor_of_mem hm.1, bdryBeta_bdryNext_source he₀ hMN hk]
  simp

theorem invSrc_startEdge {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M : ℕ} (hM0 : 0 < M) (hMN : M < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invSrc D (bdryBeta D e₀ M) σ (startEdge D e₀ M σ) = false := by
  dsimp only [startEdge]
  split_ifs with hσ
  · rw [Bool.eq_false_iff, ne_eq, invSrc_bdryEdge_iff he₀ hMN (by omega)]
    omega
  · rw [Bool.eq_false_iff, ne_eq, invSrc_rev_bdryEdge_iff he₀ hMN (by omega)]
    rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt hMN]
    omega

theorem invTgt_startEdge {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {M : ℕ} (hM0 : 0 < M) (hMN : M < bdryOrbitLen D e₀) (σ : (ℤ × ℤ) → Bool) :
    invTgt D (bdryBeta D e₀ M) σ (startEdge D e₀ M σ) = true := by
  dsimp only [startEdge]
  split_ifs with hσ
  · rw [invTgt_bdryEdge_iff he₀ hMN (by omega)]
    rw [show M - 1 + 1 = M by omega, Nat.mod_eq_of_lt hMN]
    exact ⟨hσ, le_rfl⟩
  · rw [invTgt_rev_bdryEdge_iff he₀ hMN (by omega)]
    exact ⟨by omega, Bool.eq_false_iff.mpr hσ⟩

theorem eq_endEdge_of_invSrc_not_invTgt {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {M : ℕ} (_hM0 : 0 < M)
    (hMN : M < bdryOrbitLen D e₀) {σ : (ℤ × ℤ) → Bool} {e : HexDirEdge}
    (he : e ∈ inDomEdges D)
    (hs : invSrc D (bdryBeta D e₀ M) σ e = true)
    (ht : invTgt D (bdryBeta D e₀ M) σ e = false) :
    e = endEdge D e₀ σ := by
  set N := bdryOrbitLen D e₀
  obtain ⟨hsingle, -, -, -⟩ := bdryEdges_single_cycle hD he₀
  rcases mem_inDomEdges_iff.mp he with hL | hR
  · by_cases hR' : hexRight e ∈ D
    · exfalso
      have := invSrc_eq_invTgt_of_mem (β := bdryBeta D e₀ M) (σ := σ) hL hR'
      rw [hs, ht] at this; exact Bool.noConfusion this
    · obtain ⟨k, hk, rfl⟩ := hsingle e (mem_bdryEdges_iff.mpr ⟨hL, hR'⟩)
      rw [invSrc_bdryEdge_iff he₀ hMN hk] at hs
      rw [Bool.eq_false_iff, ne_eq, invTgt_bdryEdge_iff he₀ hMN hk] at ht
      have hmod : (k + 1) % N < M := by
        by_contra hge; exact ht ⟨hs.1, not_lt.mp hge⟩
      have hk_last : k = N - 1 := by
        by_cases hlt : k + 1 < N
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · omega
      subst hk_last
      simp only [endEdge, show bdryOrbitLen D e₀ = N from rfl, hs.1, ↓reduceIte]
  · by_cases hL' : hexLeft e ∈ D
    · exfalso
      have := invSrc_eq_invTgt_of_mem (β := bdryBeta D e₀ M) (σ := σ) hL' hR
      rw [hs, ht] at this; exact Bool.noConfusion this
    · have hrev : hexRev e ∈ bdryEdges D := by
        rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev]; exact ⟨hR, hL'⟩
      obtain ⟨k, hk, hkeq⟩ := hsingle (hexRev e) hrev
      have he_eq : e = hexRev ((bdryNext D)^[k] e₀) := by rw [hkeq, hexRev_hexRev]
      rw [he_eq] at hs ht ⊢
      rw [invSrc_rev_bdryEdge_iff he₀ hMN hk] at hs
      rw [Bool.eq_false_iff, ne_eq, invTgt_rev_bdryEdge_iff he₀ hMN hk] at ht
      have hge : M ≤ k := by
        by_contra hlt; exact ht ⟨not_le.mp hlt, hs.2⟩
      have hk_last : k = N - 1 := by
        by_cases hlt : k + 1 < N
        · rw [Nat.mod_eq_of_lt hlt] at hs; omega
        · omega
      subst hk_last
      simp only [endEdge, show bdryOrbitLen D e₀ = N from rfl, hs.2, Bool.false_eq_true, ↓reduceIte]

/-- Extract a primal walk through `leftFaces D W` along a contiguous block `W[a..b]`
where every edge has `hexLeft ∈ D`. -/
theorem exists_walk_leftFaces {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {stop : HexDirEdge → Bool} {n : ℕ} {e_start : HexDirEdge}
    {a b : ℕ} (hab : a ≤ b) (hb : b < (exploreWalkAux D β σ stop n e_start).length)
    (hD_block : ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b),
      hexLeft ((exploreWalkAux D β σ stop n e_start)[i]'(by omega)) ∈ D) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk
        (hexLeft ((exploreWalkAux D β σ stop n e_start)[a]'(by omega)))
        (hexLeft ((exploreWalkAux D β σ stop n e_start)[b]'hb)),
      ∀ p ∈ w.support, p ∈ leftFaces D (exploreWalkAux D β σ stop n e_start) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    subst hp
    exact mem_leftFaces_iff.mpr ⟨⟨(exploreWalkAux D β σ stop n e_start)[a]'(by omega),
      List.getElem_mem _, rfl⟩, hD_block a le_rfl (by omega)⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega) (by omega) (fun i hi1 hi2 ↦ hD_block i hi1 (by omega))
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := n) (e := e_start) (i := a + k) (by omega)
    have hadj := (exploreNext_faces_adj (D := D) (β := β) (σ := σ)
      ((exploreWalkAux D β σ stop n e_start)[a + k]'(by omega))).1
    rw [← hstep.2.2] at hadj
    have hmem_last : hexLeft ((exploreWalkAux D β σ stop n e_start)[a + (k + 1)]'hb) ∈
        leftFaces D (exploreWalkAux D β σ stop n e_start) :=
      mem_leftFaces_iff.mpr ⟨⟨(exploreWalkAux D β σ stop n e_start)[a + (k + 1)]'hb,
        List.getElem_mem _, rfl⟩, hD_block (a + (k + 1)) (by omega) le_rfl⟩
    rcases hadj with heq | hadj'
    · refine ⟨w.copy rfl heq.symm, fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hp
      exact hw p hp
    · refine ⟨w.append (.cons hadj' .nil), fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hw p h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact h2 ▸ hmem_last

/-- Extract a primal walk through `rightFaces D W` along a contiguous block `W[a..b]`
where every edge has `hexRight ∈ D`. -/
theorem exists_walk_rightFaces {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool} {σ : (ℤ × ℤ) → Bool}
    {stop : HexDirEdge → Bool} {n : ℕ} {e_start : HexDirEdge}
    {a b : ℕ} (hab : a ≤ b) (hb : b < (exploreWalkAux D β σ stop n e_start).length)
    (hD_block : ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b),
      hexRight ((exploreWalkAux D β σ stop n e_start)[i]'(by omega)) ∈ D) :
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk
        (hexRight ((exploreWalkAux D β σ stop n e_start)[a]'(by omega)))
        (hexRight ((exploreWalkAux D β σ stop n e_start)[b]'hb)),
      ∀ p ∈ w.support, p ∈ rightFaces D (exploreWalkAux D β σ stop n e_start) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨.nil, fun p hp ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hp
    subst hp
    exact mem_rightFaces_iff.mpr ⟨⟨(exploreWalkAux D β σ stop n e_start)[a]'(by omega),
      List.getElem_mem _, rfl⟩, hD_block a le_rfl (by omega)⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih (by omega) (by omega) (fun i hi1 hi2 ↦ hD_block i hi1 (by omega))
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := n) (e := e_start) (i := a + k) (by omega)
    have hadj := (exploreNext_faces_adj (D := D) (β := β) (σ := σ)
      ((exploreWalkAux D β σ stop n e_start)[a + k]'(by omega))).2
    rw [← hstep.2.2] at hadj
    have hmem_last : hexRight ((exploreWalkAux D β σ stop n e_start)[a + (k + 1)]'hb) ∈
        rightFaces D (exploreWalkAux D β σ stop n e_start) :=
      mem_rightFaces_iff.mpr ⟨⟨(exploreWalkAux D β σ stop n e_start)[a + (k + 1)]'hb,
        List.getElem_mem _, rfl⟩, hD_block (a + (k + 1)) (by omega) le_rfl⟩
    rcases hadj with heq | hadj'
    · refine ⟨w.copy rfl heq.symm, fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hp
      exact hw p hp
    · refine ⟨w.append (.cons hadj' .nil), fun p hp ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hw p h1
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_singleton] at h2
        exact h2 ▸ hmem_last

/-- When exploration enters `D` on the left from a reversed boundary edge `hexRev e`,
the new left face is `hexLeft (bdryPrev D e)`. -/
theorem hexLeft_exploreNext_of_rev_bdry {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {e : HexDirEdge} (he : e ∈ bdryEdges D)
    (hL : hexLeft (exploreNext D β σ (hexRev e)) ∈ D) :
    hexLeft (exploreNext D β σ (hexRev e)) = hexLeft (bdryPrev D e) := by
  have hm := mem_bdryEdges_iff.mp he
  have hrev_idx : hexRevIdx (hexRev e).1 (hexRev e).2 = e.2 := congrArg Prod.snd (hexRev_hexRev e)
  dsimp only [exploreNext] at hL ⊢
  rw [hexTarget_hexRev, hrev_idx] at hL ⊢
  split_ifs at hL ⊢ with h1
  · have hD : hexFace e.1 (e.2 + 1) ∈ D := by simpa [hexLeft_def] using hL
    simp only [bdryPrev_def, hD, ↓reduceIte]
    rw [hexLeft_hexRev, hexLeft_def, hexRight_def, fin3_add2_add2]
  · exfalso
    have hL' : hexFace e.1 (e.2 + 2) ∈ D := by simpa [hexLeft_def] using hL
    exact hm.2 (by simpa [hexRight_def] using hL')

/-- When exploration enters `D` on the right from a boundary edge `e`,
the new right face is `hexLeft (bdryNext D e)`. -/
theorem hexRight_exploreNext_of_bdry {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {e : HexDirEdge} (he : e ∈ bdryEdges D)
    (hR : hexRight (exploreNext D β σ e) ∈ D) :
    hexRight (exploreNext D β σ e) = hexLeft (bdryNext D e) := by
  have hm := mem_bdryEdges_iff.mp he
  have hlr := hexFace_rev_left_right e.1 e.2
  dsimp only [exploreNext] at hR ⊢
  split_ifs at hR ⊢ with h1
  · exfalso
    rw [hexRight_def, fin3_add1_add2, hexTarget_def, hlr.1, ← hexRight_def] at hR
    exact hm.2 hR
  · have hD : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D := by
      simpa [hexRight_def, fin3_add2_add2] using hR
    simp only [bdryNext_def, hD, ↓reduceIte, hexLeft_def, hexRight_def, fin3_add2_add2]

/-- When exploration exits `D` on the right onto a boundary edge `e'`,
the previous right face is `hexLeft (bdryPrev D e')`. -/
theorem hexRight_explorePrev_of_bdry {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ : (ℤ × ℤ) → Bool} {e e' : HexDirEdge} (he' : e' ∈ bdryEdges D)
    (ht : invTgt D β σ e = true) (hnext : exploreNext D β σ e = e') (hR : hexRight e ∈ D) :
    hexRight e = hexLeft (bdryPrev D e') := by
  have hm := mem_bdryEdges_iff.mp he'
  have hprev : e = explorePrev D β σ e' := by rw [← hnext, explorePrev_exploreNext ht]
  rw [hprev] at hR ⊢
  dsimp only [explorePrev] at hR ⊢
  split_ifs at hR ⊢ with h1
  · exfalso
    rw [hexRight_hexRev, hexLeft_def] at hR
    exact hm.2 (by simpa [hexRight_def] using hR)
  · have hD : hexFace e'.1 (e'.2 + 1) ∈ D := by simpa [hexRight_hexRev, hexLeft_def] using hR
    simp only [bdryPrev_def, hD, ↓reduceIte]
    rw [hexLeft_hexRev, hexRight_hexRev, hexLeft_def, hexRight_def, fin3_add2_add2]

/-- Existence of a monochromatic primal walk in `D` of color `c` from `S` to `T`. -/
def HasPrimalWalk (D : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) (c : Bool)
    (S T : Finset (ℤ × ℤ)) : Prop :=
  ∃ u ∈ S, ∃ v ∈ T, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
    ∀ p ∈ w.support, p ∈ D ∧ σ p = c

/-- Four strictly ordered boundary arc cutpoints `0 < k₂ < k₃ < k₄ < N` at convex corners
(where consecutive boundary edges share the same left face in `D`). -/
structure IsFourArcCorners (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₂ k₃ k₄ : ℕ) : Prop where
  k2_pos : 0 < k₂
  k2_lt_k3 : k₂ < k₃
  k3_lt_k4 : k₃ < k₄
  k4_lt_N : k₄ < bdryOrbitLen D e₀
  corner0 : hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) = hexLeft e₀
  corner2 : hexLeft ((bdryNext D)^[k₂ - 1] e₀) = hexLeft ((bdryNext D)^[k₂] e₀)
  corner3 : hexLeft ((bdryNext D)^[k₃ - 1] e₀) = hexLeft ((bdryNext D)^[k₃] e₀)
  corner4 : hexLeft ((bdryNext D)^[k₄ - 1] e₀) = hexLeft ((bdryNext D)^[k₄] e₀)

/-- Exclusivity: primal `true` crossing `A₁ ↔ A₂` and `false` crossing `B₁ ↔ B₂` are disjoint. -/
theorem not_both_crossings {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) {σ : (ℤ × ℤ) → Bool} :
    ¬ (HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄)) ∧
      HasPrimalWalk D σ false (edgeFaces (bdryArc D e₀ k₂ k₃))
        (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀)))) := by
  rintro ⟨⟨u₁, hu₁, v₁, hv₁, w₁, hw₁⟩, ⟨u₂, hu₂, v₂, hv₂, w₂, hw₂⟩⟩
  rw [mem_edgeFaces] at hu₁ hv₁ hu₂ hv₂
  obtain ⟨ea₁, hea₁, rfl⟩ := hu₁
  obtain ⟨ea₂, hea₂, rfl⟩ := hv₁
  obtain ⟨eb₁, heb₁, rfl⟩ := hu₂
  obtain ⟨eb₂, heb₂, rfl⟩ := hv₂
  rw [mem_bdryArc_iff] at hea₁ hea₂ heb₁ heb₂
  obtain ⟨a₁, ha₁0, ha₁2, rfl⟩ := hea₁
  obtain ⟨a₂, ha₂3, ha₂4, rfl⟩ := hea₂
  obtain ⟨b₁, hb₁2, hb₁3, rfl⟩ := heb₁
  obtain ⟨b₂, hb₂4, hb₂N, rfl⟩ := heb₂
  obtain ⟨p, hp1, hp2⟩ := primal_crossings_intersect hD he₀ hc.k2_pos hc.k2_lt_k3 hc.k3_lt_k4
    (le_of_lt hc.k4_lt_N) ⟨ha₁0, ha₁2⟩ ⟨ha₂3, ha₂4⟩ ⟨hb₁2, hb₁3⟩ ⟨hb₂4, by omega⟩
    w₁ (fun q hq ↦ (hw₁ q hq).1) w₂ (fun q hq ↦ (hw₂ q hq).1)
  exact Bool.noConfusion ((hw₁ p hp1).2.symm.trans (hw₂ p hp2).2)

/-- Lowest-crossing exploration walk starting at `v(k₂)` and stopping at `A₂ = [k₃, k₄)`. -/
def lowestCrossingWalk (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₂ k₃ k₄ : ℕ)
    (σ : (ℤ × ℤ) → Bool) : List HexDirEdge :=
  exploreWalk D (bdryBeta D e₀ k₂) σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
    (startEdge D e₀ k₂ σ)

theorem edgeFaces_bdryArc_succ_of_corner {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} {a b : ℕ}
    (hab : a < b) (hcor : hexLeft ((bdryNext D)^[b - 1] e₀) = hexLeft ((bdryNext D)^[b] e₀)) :
    edgeFaces (bdryArc D e₀ a (b + 1)) = edgeFaces (bdryArc D e₀ a b) := by
  ext u; simp only [mem_edgeFaces, mem_bdryArc_iff]
  constructor
  · rintro ⟨_, ⟨k, hak, hkb, rfl⟩, rfl⟩
    rcases (show k < b ∨ k = b by omega) with hlt | heq
    · exact ⟨_, ⟨k, hak, hlt, rfl⟩, rfl⟩
    · exact ⟨_, ⟨b - 1, by omega, by omega, rfl⟩, heq ▸ hcor⟩
  · rintro ⟨_, ⟨k, hak, hkb, rfl⟩, rfl⟩
    exact ⟨_, ⟨k, hak, by omega, rfl⟩, rfl⟩

/-- If `W` is an exploration walk under `bdryBeta D e₀ k₂` starting at `startEdge` and
`W[b]` has `hexLeft (W[b]) ∈ D`, then `leftFaces D W` contains a `true` walk from
`edgeFaces (bdryArc D e₀ 0 k₂)` to `hexLeft (W[b])`. -/
theorem exists_true_walk_in_leftFaces {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ : ℕ}
    (hk2 : 0 < k₂) (hMN : k₂ < bdryOrbitLen D e₀)
    (hcor0 : hexLeft ((bdryNext D)^[bdryOrbitLen D e₀ - 1] e₀) = hexLeft e₀)
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {b : ℕ}
    (hb : b < (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ)).length)
    (hbL : hexLeft ((exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ))[b]'hb) ∈ D) :
    ∃ u ∈ edgeFaces (bdryArc D e₀ 0 k₂),
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk u
        (hexLeft ((exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ))[b]'hb)),
        ∀ p ∈ w.support, p ∈ leftFaces D
          (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ)) := by
  dsimp only [exploreWalk] at hb hbL ⊢
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₂ σ
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  classical
  let P : ℕ → Prop := fun a ↦
    a ≤ b ∧ ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b), hexLeft (W[i]'(by omega)) ∈ D
  have hexP : ∃ a, P a := ⟨b, le_rfl, fun i hi1 hi2 ↦ by
    have : i = b := le_antisymm hi2 hi1; subst this; exact hbL⟩
  set a := Nat.find hexP
  have ha : P a := Nat.find_spec hexP
  obtain ⟨w, hw⟩ := exists_walk_leftFaces (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e_start := e_s) ha.1 hb ha.2
  refine ⟨hexLeft (W[a]'(by omega)), ?_, w, hw⟩
  rcases Nat.eq_zero_or_pos a with ha0 | hapos
  · have h0 : W[a]'(by omega) = e_s := by
      simp only [ha0]; exact exploreWalkAux_getElem_zero _ _
    rw [h0]
    have hL0 : hexLeft e_s ∈ D := h0 ▸ ha.2 a le_rfl ha.1
    dsimp only [e_s, startEdge] at hL0 ⊢
    split_ifs at hL0 ⊢ with hσ
    · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂ - 1, Nat.zero_le _, by omega, rfl⟩, rfl⟩
    · exfalso; rw [hexLeft_hexRev] at hL0
      exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).2 hL0
  · have hnot : hexLeft (W[a - 1]'(by omega)) ∉ D := by
      intro hmem
      exact Nat.find_min hexP (by omega : a - 1 < a) ⟨by omega, fun i hi1 hi2 ↦ by
        rcases (show i = a - 1 ∨ a ≤ i by omega) with rfl | hge
        · exact hmem
        · exact ha.2 i hge hi2⟩
    have hstep := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := a - 1) (by omega)
    have hWa_eq : W[a]'(by omega) = exploreNext D β σ (W[a - 1]'(by omega)) := by
      have hidx : a - 1 + 1 = a := by omega
      simpa [hidx] using hstep.2.2
    have hR : hexRight (W[a - 1]'(by omega)) ∈ D := by
      have hin := exploreWalkAux_subset_inDomEdges he_s_in _
        (List.getElem_mem (l := W) (n := a - 1) (by omega))
      rcases mem_inDomEdges_iff.mp hin with hL | hR
      · exact absurd hL hnot
      · exact hR
    have hrev_mem : hexRev (W[a - 1]'(by omega)) ∈ bdryEdges D := by
      rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev]; exact ⟨hR, hnot⟩
    obtain ⟨j, hjN, hjeq⟩ := hsingle _ hrev_mem
    have he_prev : W[a - 1]'(by omega) = hexRev ((bdryNext D)^[j] e₀) := by
      rw [hjeq, hexRev_hexRev]
    have hj_lt : j < k₂ := by
      have ht := hstep.2.1; rw [he_prev, invTgt_rev_bdryEdge_iff he₀ hMN hjN] at ht; exact ht.1
    have hLa : hexLeft (W[a]'(by omega)) = hexLeft (bdryPrev D ((bdryNext D)^[j] e₀)) := by
      rw [hWa_eq, he_prev]
      apply hexLeft_exploreNext_of_rev_bdry (bdryNext_iterate_mem he₀ j)
      rw [← he_prev, ← hWa_eq]; exact ha.2 a le_rfl ha.1
    rw [hLa]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [Function.iterate_zero_apply, bdryPrev_base he₀, hcor0]
      exact mem_edgeFaces.mpr ⟨e₀, mem_bdryArc_iff.mpr ⟨0, le_rfl, hk2, rfl⟩, rfl⟩
    · rw [show j = (j - 1) + 1 by omega, bdryPrev_bdryNext_iterate he₀ (j - 1)]
      exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j - 1, Nat.zero_le _, by omega, rfl⟩, rfl⟩

/-- If `W` reaches index `c₀` where `W[c₀] ∈ bdryArc D e₀ k₄ N ∨ W[c₀] = endEdge D e₀ σ` without
visiting `bdryArc D e₀ k₃ k₄` at any `i < c₀`, then `rightFaces D W` contains a `false` walk from
`edgeFaces (bdryArc D e₀ k₂ (k₃ + 1))` to `edgeFaces (bdryArc D e₀ k₄ N)`. Needs only `corner2`
and `corner4`. -/
theorem exists_false_walk_of_prefix_no_A2 {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hk2 : 0 < k₂) (hk23 : k₂ < k₃) (hk34 : k₃ < k₄) (hk4N : k₄ < bdryOrbitLen D e₀)
    (hcor2 : hexLeft ((bdryNext D)^[k₂ - 1] e₀) = hexLeft ((bdryNext D)^[k₂] e₀))
    (hcor4 : hexLeft ((bdryNext D)^[k₄ - 1] e₀) = hexLeft ((bdryNext D)^[k₄] e₀))
    {σ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {c₀ : ℕ}
    (hc₀_lt : c₀ < (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ)).length)
    (hc₀_hit : (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ))[c₀]'hc₀_lt ∈
        bdryArc D e₀ k₄ (bdryOrbitLen D e₀) ∨
      (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ))[c₀]'hc₀_lt =
        endEdge D e₀ σ)
    (hnoA2 : ∀ i (hi : i < c₀),
      (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ))[i]'(by omega) ∉
        bdryArc D e₀ k₃ k₄) :
    HasPrimalWalk D σ false
      (edgeFaces (bdryArc D e₀ k₂ (k₃ + 1)))
      (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀))) := by
  dsimp only [exploreWalk] at hc₀_lt hc₀_hit hnoA2
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have hMN : k₂ < N := by omega
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₂ σ
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hk2 hMN σ)
  classical
  let Q : ℕ → Prop := fun c ↦ ∃ (hc_le : c ≤ c₀),
    (W[c]'(lt_of_le_of_lt hc_le hc₀_lt)) ∈ bdryArc D e₀ k₄ N ∨
      (W[c]'(lt_of_le_of_lt hc_le hc₀_lt)) = endEdge D e₀ σ
  have hexQ : ∃ c, Q c := ⟨c₀, le_rfl, hc₀_hit⟩
  set c := Nat.find hexQ
  have hQc : Q c := Nat.find_spec hexQ
  have hc_lt : c < W.length := lt_of_le_of_lt hQc.1 hc₀_lt
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hW0 : W[c]'hc_lt = e_s := by simp only [hc0]; exact exploreWalkAux_getElem_zero _ _
    have hinv_t : invTgt D β σ (W[c]'hc_lt) = true := hW0 ▸ invTgt_startEdge he₀ hk2 hMN σ
    rcases hQc.2 with hB2 | hend
    · rw [hW0, mem_bdryArc_iff] at hB2
      obtain ⟨k, hk4, hkN, hkeq⟩ := hB2
      dsimp only [e_s, startEdge] at hkeq
      split_ifs at hkeq with hσ
      · have := bdryOrbit_injOn he₀ hkN (by omega : k₂ - 1 < N) hkeq; omega
      · have h1 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)
        have h2 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))
        rw [hkeq, hexLeft_hexRev] at h1; exact h2.2 h1.1
    · rw [hend] at hinv_t; dsimp only [endEdge] at hinv_t
      split_ifs at hinv_t with hσ
      · rw [invTgt_bdryEdge_iff he₀ hMN (by omega)] at hinv_t
        rw [show N - 1 + 1 = N by omega, Nat.mod_self] at hinv_t; omega
      · rw [invTgt_rev_bdryEdge_iff he₀ hMN (by omega)] at hinv_t; omega
  have hbdry_before_c : ∀ i (hi : i < c), hexRight (W[i]'(by omega)) ∉ D →
      ∃ j, k₂ - 1 ≤ j ∧ j < k₃ ∧ W[i]'(by omega) = (bdryNext D)^[j] e₀ := by
    intro i hi hRnot
    have hin := exploreWalkAux_subset_inDomEdges he_s_in _
      (List.getElem_mem (l := W) (n := i) (by omega))
    have hL : hexLeft (W[i]'(by omega)) ∈ D := by
      rcases mem_inDomEdges_iff.mp hin with hL | hR
      · exact hL
      · exact absurd hR hRnot
    obtain ⟨j, hjN, hjeq⟩ := hsingle _ (mem_bdryEdges_iff.mpr ⟨hL, hRnot⟩)
    have hge : k₂ - 1 ≤ j := by
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have hW0 : W[0]'(by omega) = e_s := exploreWalkAux_getElem_zero _ _
        rw [hW0] at hjeq; dsimp only [e_s, startEdge] at hjeq
        split_ifs at hjeq with hσ
        · have := bdryOrbit_injOn he₀ hjN (by omega : k₂ - 1 < N) hjeq; omega
        · exfalso
          have h1 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ j)
          have h2 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))
          rw [hjeq, hexLeft_hexRev] at h1; exact h2.2 h1.1
      · have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
          (n := (inDomEdges D).card) (e := e_s) (i := i - 1) (by omega)
        have hWi : W[i]'(by omega) = exploreNext D β σ (W[i - 1]'(by omega)) := by
          have : i - 1 + 1 = i := by omega
          simpa [this] using hst.2.2
        have hinv := exploreNext_invSrc hst.2.1
        rw [← hWi, ← hjeq, invSrc_bdryEdge_iff he₀ hMN hjN] at hinv; omega
    have hlt3 : j < k₃ := by
      by_contra hge3
      have hge3' : k₃ ≤ j := not_lt.mp hge3
      by_cases hlt4 : j < k₄
      · exact hnoA2 i (lt_of_lt_of_le hi hQc.1) (mem_bdryArc_iff.mpr ⟨j, hge3', hlt4, hjeq⟩)
      · exact Nat.find_min hexQ hi ⟨le_trans (le_of_lt hi) hQc.1,
          Or.inl (mem_bdryArc_iff.mpr ⟨j, not_lt.mp hlt4, hjN, hjeq⟩)⟩
    exact ⟨j, hge, hlt3, hjeq.symm⟩
  have hRc1 : hexRight (W[c - 1]'(by omega)) ∈ D := by
    by_contra hnot
    obtain ⟨j, hj1, hj3, hjeq⟩ := hbdry_before_c (c - 1) (by omega) hnot
    have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := c - 1) (by omega)
    have hWc : W[c]'hc_lt = exploreNext D β σ (W[c - 1]'(by omega)) := by
      have : c - 1 + 1 = c := by omega
      simpa [this] using hst.2.2
    have hsrc_c : (W[c]'hc_lt).1 = ((bdryNext D)^[j + 1] e₀).1 := by
      rw [hWc, exploreNext_src, hjeq, bdryNext_target_eq_source_succ]
    have hj1N : j + 1 < N := by omega
    rcases hQc.2 with hB2 | hend
    · rw [mem_bdryArc_iff] at hB2
      obtain ⟨k, hk4, hkN, hkeq⟩ := hB2
      rw [← hkeq] at hsrc_c
      have := bdryNext_source_inj he₀ hkN hj1N hsrc_c; omega
    · rw [hend] at hsrc_c; dsimp only [endEdge] at hsrc_c
      split_ifs at hsrc_c with hσ
      · have := bdryNext_source_inj he₀ (by omega : N - 1 < N) hj1N hsrc_c; omega
      · rw [hexRev_def] at hsrc_c
        change hexTarget ((bdryNext D)^[N - 1] e₀) = ((bdryNext D)^[j + 1] e₀).1 at hsrc_c
        rw [bdryNext_target_eq_source_succ, show N - 1 + 1 = N by omega,
          (bdryOrbitLen_spec he₀).2.1] at hsrc_c
        have := bdryNext_source_inj he₀ (bdryOrbitLen_spec he₀).1 hj1N hsrc_c; omega
  set b := if hexRight (W[c]'hc_lt) ∈ D then c else c - 1
  have hb_lt : b < W.length := by dsimp only [b]; split_ifs <;> omega
  have hb_ge : c - 1 ≤ b := by dsimp only [b]; split_ifs <;> omega
  have hb_le : b ≤ c := by dsimp only [b]; split_ifs <;> omega
  have hRb : hexRight (W[b]'hb_lt) ∈ D := by
    dsimp only [b]; split_ifs with hRc; exacts [hRc, hRc1]
  have hRb_B2 : hexRight (W[b]'hb_lt) ∈ edgeFaces (bdryArc D e₀ k₄ N) := by
    dsimp only [b]; split_ifs with hRc
    · rcases hQc.2 with hB2 | hend
      · exfalso; rw [mem_bdryArc_iff] at hB2; obtain ⟨k, _, _, hkeq⟩ := hB2
        exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).2 (hkeq ▸ hRc)
      · rw [hend] at hRc ⊢; dsimp only [endEdge] at hRc ⊢
        split_ifs at hRc ⊢ with hσ
        · exfalso; exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (N - 1))).2 hRc
        · rw [hexRight_hexRev]
          exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨N - 1, by omega,
            by have := (bdryOrbitLen_spec he₀).1; omega, rfl⟩, rfl⟩
    · have hWc_bdry : ∃ k, k₄ ≤ k ∧ k < N ∧ W[c]'hc_lt = (bdryNext D)^[k] e₀ := by
        rcases hQc.2 with hB2 | hend
        · rw [mem_bdryArc_iff] at hB2; obtain ⟨k, hk4, hkN, hkeq⟩ := hB2
          exact ⟨k, hk4, hkN, hkeq.symm⟩
        · rw [hend] at hRc ⊢; dsimp only [endEdge] at hRc ⊢
          split_ifs at hRc ⊢ with hσ
          · exact ⟨N - 1, by omega, by have := (bdryOrbitLen_spec he₀).1; omega, rfl⟩
          · exfalso; apply hRc; rw [hexRight_hexRev]
            exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (N - 1))).1
      obtain ⟨k, hk4, hkN, hkeq⟩ := hWc_bdry
      have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := (inDomEdges D).card) (e := e_s) (i := c - 1) (by omega)
      have hWc_next : exploreNext D β σ (W[c - 1]'(by omega)) = (bdryNext D)^[k] e₀ := by
        have : c - 1 + 1 = c := by omega
        rw [← hkeq]; exact (by simpa [this] using hst.2.2.symm)
      have hprev := hexRight_explorePrev_of_bdry (bdryNext_iterate_mem he₀ k)
        hst.2.1 hWc_next hRc1
      rw [hprev, show k = (k - 1) + 1 by omega, bdryPrev_bdryNext_iterate he₀ (k - 1)]
      rcases hk4.eq_or_lt with rfl | hk4lt
      · rw [hcor4]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₄, le_rfl, hk4N, rfl⟩, rfl⟩
      · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k - 1, by omega, by omega, rfl⟩, rfl⟩
  let P : ℕ → Prop := fun a ↦
    a ≤ b ∧ ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ b), hexRight (W[i]'(by omega)) ∈ D
  have hexP : ∃ a, P a := ⟨b, le_rfl, fun i hi1 hi2 ↦ by
    have : i = b := le_antisymm hi2 hi1; subst this; exact hRb⟩
  set a := Nat.find hexP
  have ha : P a := Nat.find_spec hexP
  obtain ⟨w, hw⟩ := exists_walk_rightFaces (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e_start := e_s) ha.1 hb_lt ha.2
  have hRa_B1 : hexRight (W[a]'(by omega)) ∈ edgeFaces (bdryArc D e₀ k₂ (k₃ + 1)) := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · have hW0 : W[a]'(by omega) = e_s := by
        simp only [ha0]; exact exploreWalkAux_getElem_zero _ _
      rw [hW0]
      have hR0 : hexRight e_s ∈ D := hW0 ▸ ha.2 a le_rfl ha.1
      dsimp only [e_s, startEdge] at hR0 ⊢
      split_ifs at hR0 ⊢ with hσ
      · exfalso; exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).2 hR0
      · rw [hexRight_hexRev, hcor2]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂, le_rfl, by omega, rfl⟩, rfl⟩
    · have hnot : hexRight (W[a - 1]'(by omega)) ∉ D := by
        intro hmem
        exact Nat.find_min hexP (by omega : a - 1 < a) ⟨by omega, fun i hi1 hi2 ↦ by
          rcases (show i = a - 1 ∨ a ≤ i by omega) with rfl | hge
          · exact hmem
          · exact ha.2 i hge hi2⟩
      obtain ⟨j, hj1, hj3, hjeq⟩ := hbdry_before_c (a - 1) (by omega) hnot
      have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := (inDomEdges D).card) (e := e_s) (i := a - 1) (by omega)
      have hWa : W[a]'(by omega) = exploreNext D β σ ((bdryNext D)^[j] e₀) := by
        have hidx : a - 1 + 1 = a := by omega
        rw [← hjeq]; simpa [hidx] using hst.2.2
      rw [hWa, hexRight_exploreNext_of_bdry (bdryNext_iterate_mem he₀ j) (hWa ▸ ha.2 a le_rfl ha.1),
        ← Function.iterate_succ_apply' (bdryNext D), Nat.succ_eq_add_one]
      exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j + 1, by omega, by omega, rfl⟩, rfl⟩
  exact ⟨_, hRa_B1, _, hRb_B2, w, fun p hp ↦ ⟨(mem_rightFaces_iff.mp (hw p hp)).2,
    hcolors.2 p (hw p hp)⟩⟩

private theorem lowestCrossingWalk_true_walk_in_leftFaces {D : Finset (ℤ × ℤ)}
    (hD : IsHexJordanDomain D) {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) {σ : (ℤ × ℤ) → Bool}
    (hhit : (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ bdryArc D e₀ k₃ k₄) :
    ∃ u ∈ edgeFaces (bdryArc D e₀ 0 k₂), ∃ v ∈ edgeFaces (bdryArc D e₀ k₃ k₄),
      ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
        ∀ p ∈ w.support, p ∈ leftFaces D (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ) := by
  dsimp only [lowestCrossingWalk] at hhit ⊢
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set W := exploreWalk D β σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)) e_s
  have hW_eq : W = exploreWalk D (bdryBeta D e₀ k₂) σ
      (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)) (startEdge D e₀ k₂ σ) := rfl
  have hMN : k₂ < bdryOrbitLen D e₀ := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hne := exploreWalkAux_ne_nil D β σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
    (inDomEdges D).card e_s
  have hlen : 0 < W.length := List.length_pos_iff.mpr hne
  have hlast_eq : W.getLast hne = W[W.length - 1]'(by omega) := List.getLast_eq_getElem hne
  rw [hlast_eq] at hhit
  have hL_in : hexLeft (W[W.length - 1]'(by omega)) ∈ D := by
    rw [mem_bdryArc_iff] at hhit; obtain ⟨k, _, _, hkeq⟩ := hhit
    exact hkeq ▸ (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1
  obtain ⟨u, hu, w, hw⟩ := exists_true_walk_in_leftFaces hD he₀ hc.k2_pos hMN hc.corner0
    (b := W.length - 1) (by rw [← hW_eq]; omega) hL_in
  exact ⟨u, hu, _, mem_edgeFaces.mpr ⟨_, hhit, rfl⟩, w, hw⟩

private theorem lowestCrossingWalk_false_walk_of_not_hit {D : Finset (ℤ × ℤ)}
    (hD : IsHexJordanDomain D) {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) {σ : (ℤ × ℤ) → Bool}
    (hnohit : (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∉ bdryArc D e₀ k₃ k₄) :
    HasPrimalWalk D σ false (edgeFaces (bdryArc D e₀ k₂ k₃))
      (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀))) := by
  dsimp only [lowestCrossingWalk, exploreWalk] at hnohit
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have hW_len' :
      W.length = (exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ)).length := rfl
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hne := exploreWalkAux_ne_nil D β σ stop (inDomEdges D).card e_s
  have hterm := exploreWalk_terminated (D := D) (β := β) (σ := σ) (stop := stop)
    (startEdge_mem_inDomEdges he₀ k₂ σ) (invSrc_startEdge he₀ hc.k2_pos hMN σ)
  have hinvF : invTgt D β σ (W.getLast hne) = false := by
    rcases hterm with hstop | hinvF
    · exfalso; exact hnohit (of_decide_eq_true hstop)
    · exact hinvF
  have hlen : 0 < W.length := List.length_pos_iff.mpr hne
  have hlast_eq : W.getLast hne = W[W.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hlen2 : 2 ≤ W.length := by
    by_contra hlt
    have hidx0 : W.length - 1 = 0 := by omega
    have hW0 : W.getLast hne = e_s := by
      rw [hlast_eq]; simp only [hidx0]; exact exploreWalkAux_getElem_zero _ _
    rw [hW0, invTgt_startEdge he₀ hc.k2_pos hMN σ] at hinvF
    exact Bool.noConfusion hinvF
  have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e := e_s) (i := W.length - 2) (by omega)
  have hlast_next : W[W.length - 1]'(by omega) =
      exploreNext D β σ (W[W.length - 2]'(by omega)) := by
    have hidx : W.length - 2 + 1 = W.length - 1 := by omega
    simpa [hidx] using hst.2.2
  have hend : W[W.length - 1]'(by omega) = endEdge D e₀ σ :=
    eq_endEdge_of_invSrc_not_invTgt hD he₀ hc.k2_pos hMN
      (exploreWalkAux_subset_inDomEdges (startEdge_mem_inDomEdges he₀ k₂ σ) _
        (List.getElem_mem (l := W) (n := W.length - 1) (by omega)))
      (hlast_next ▸ exploreNext_invSrc hst.2.1) (hlast_eq ▸ hinvF)
  rw [← edgeFaces_bdryArc_succ_of_corner hc.k2_lt_k3 hc.corner3]
  refine exists_false_walk_of_prefix_no_A2 hD he₀ hc.k2_pos hc.k2_lt_k3 hc.k3_lt_k4 hc.k4_lt_N
    hc.corner2 hc.corner4 (stop := stop) (c₀ := W.length - 1) (by omega) (Or.inr hend)
    (fun i hi hmem ↦ ?_)
  have hsi := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e := e_s) (i := i) (by omega)
  exact (of_decide_eq_false hsi.1) hmem

/-- The lowest-crossing exploration walk reaches `A₂ = [k₃, k₄)` iff a `true` crossing
`A₁ ↔ A₂` exists. -/
theorem lowestCrossingWalk_hits_A2_iff {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) (σ : (ℤ × ℤ) → Bool) :
    (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ bdryArc D e₀ k₃ k₄ ↔
      HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄)) := by
  have hMN : k₂ < bdryOrbitLen D e₀ := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := bdryBeta D e₀ k₂) (σ := σ)
    (stop := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄))
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k2_pos hMN σ)
  constructor
  · intro hhit
    obtain ⟨u, hu, v, hv, w, hw⟩ := lowestCrossingWalk_true_walk_in_leftFaces hD he₀ hc hhit
    exact ⟨u, hu, v, hv, w,
      fun p hp ↦ ⟨(mem_leftFaces_iff.mp (hw p hp)).2, hcolors.1 p (hw p hp)⟩⟩
  · intro hT
    by_contra hnohit
    exact not_both_crossings hD he₀ hc
      ⟨hT, lowestCrossingWalk_false_walk_of_not_hit hD he₀ hc hnohit⟩

/-- **Exact Four-Arc Duality on Hexagonal Jordan Domains** (convex corners):
for every configuration `σ`, there is a `true` crossing `A₁ ↔ A₂` if and only if there is
no `false` crossing `B₁ ↔ B₂`. -/
theorem hex_four_arc_duality {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) (σ : (ℤ × ℤ) → Bool) :
    HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄)) ↔
    ¬ HasPrimalWalk D σ false (edgeFaces (bdryArc D e₀ k₂ k₃))
        (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀))) := by
  constructor
  · intro hT hF; exact not_both_crossings hD he₀ hc ⟨hT, hF⟩
  · intro hnoF
    by_contra hnoT
    have hnohit : (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∉ bdryArc D e₀ k₃ k₄ :=
      fun h ↦ hnoT ((lowestCrossingWalk_hits_A2_iff hD he₀ hc σ).mp h)
    exact hnoF (lowestCrossingWalk_false_walk_of_not_hit hD he₀ hc hnohit)

/-- The upper region above a site set `L ⊆ D`: sites in `D \ L` that can reach `B₂faces`
inside `D \ L`. -/
noncomputable def upperComp (D B₂faces L : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := by
  classical
  exact (D \ L).filter fun u ↦
    ∃ v ∈ B₂faces, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ p ∈ w.support, p ∈ D \ L

theorem mem_upperComp_iff {D B₂faces L : Finset (ℤ × ℤ)} {u : ℤ × ℤ} :
    u ∈ upperComp D B₂faces L ↔
      u ∈ D \ L ∧ ∃ v ∈ B₂faces, ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
        ∀ p ∈ w.support, p ∈ D \ L := by
  classical simp [upperComp]

/-- **RSW Lowest-Crossing Disjointness**: when `W = lowestCrossingWalk D e₀ k₂ k₃ k₄ σ` hits `A₂`,
the upper region `upperComp D (edgeFaces B₂) (leftFaces D W)` is completely disjoint from
`exploredFaces D W` (so events inside `upperComp` are independent of the exploration walk `W`). -/
theorem disjoint_upperComp_exploredFaces {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) {σ : (ℤ × ℤ) → Bool}
    (hhit : (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ).getLast
        (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ bdryArc D e₀ k₃ k₄) :
    Disjoint (upperComp D (edgeFaces (bdryArc D e₀ k₄ (bdryOrbitLen D e₀)))
      (leftFaces D (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ)))
      (exploredFaces D (lowestCrossingWalk D e₀ k₂ k₃ k₄ σ)) := by
  obtain ⟨uA1, huA1, vA2, hvA2, wT, hwT⟩ := lowestCrossingWalk_true_walk_in_leftFaces hD he₀ hc hhit
  have hT_cross : HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂))
      (edgeFaces (bdryArc D e₀ k₃ k₄)) :=
    (lowestCrossingWalk_hits_A2_iff hD he₀ hc σ).mp hhit
  dsimp only [lowestCrossingWalk, exploreWalk] at hwT ⊢
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ k₄)
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have he_s_in : e_s ∈ inDomEdges D := startEdge_mem_inDomEdges he₀ k₂ σ
  have hsingle := (bdryEdges_single_cycle hD he₀).1
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k2_pos hMN σ)
  have hno_B2 : ∀ i (hi : i < W.length), W[i]'hi ∉ bdryArc D e₀ k₄ N := by
    intro i hi hmem
    have hF := exists_false_walk_of_prefix_no_A2 hD he₀ hc.k2_pos hc.k2_lt_k3 hc.k3_lt_k4 hc.k4_lt_N
      hc.corner2 hc.corner4 (stop := stop) (c₀ := i) hi (Or.inl hmem) (fun j hj hA2 ↦ by
        have hsj := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
          (n := (inDomEdges D).card) (e := e_s) (i := j) (by omega)
        exact (of_decide_eq_false hsj.1) hA2)
    rw [edgeFaces_bdryArc_succ_of_corner hc.k2_lt_k3 hc.corner3] at hF
    exact not_both_crossings hD he₀ hc ⟨hT_cross, hF⟩
  have hno_A2_lt : ∀ i (hi : i + 1 < W.length), W[i]'(by omega) ∉ bdryArc D e₀ k₃ k₄ := by
    intro i hi hA2
    have hsi := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
      (n := (inDomEdges D).card) (e := e_s) (i := i) (by omega)
    exact (of_decide_eq_false hsi.1) hA2
  rw [Finset.disjoint_left]
  intro u huU huExp
  obtain ⟨huDL, vB2, hvB2, wTop, hwTop⟩ := mem_upperComp_iff.mp huU
  have huNotL : u ∉ leftFaces D W := (Finset.mem_sdiff.mp huDL).2
  have huR : u ∈ rightFaces D W := by
    rcases Finset.mem_union.mp huExp with hL | hR
    · exact absurd hL huNotL
    · exact hR
  obtain ⟨⟨e, heW, rfl⟩, huD⟩ := mem_rightFaces_iff.mp huR
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heW
  classical
  let P : ℕ → Prop := fun a ↦
    a ≤ idx ∧ ∀ i (_hi1 : a ≤ i) (_hi2 : i ≤ idx), hexRight (W[i]'(by omega)) ∈ D
  have hexP : ∃ a, P a := ⟨idx, le_rfl, fun i hi1 hi2 ↦ by
    have : i = idx := le_antisymm hi2 hi1; subst this; exact huD⟩
  set a := Nat.find hexP
  have ha : P a := Nat.find_spec hexP
  obtain ⟨wR, hwR⟩ := exists_walk_rightFaces (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (e_start := e_s) ha.1 hidx ha.2
  have hRa_B1 : hexRight (W[a]'(by omega)) ∈ edgeFaces (bdryArc D e₀ k₂ k₃) := by
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · have hW0 : W[a]'(by omega) = e_s := by
        simp only [ha0]; exact exploreWalkAux_getElem_zero _ _
      rw [hW0]
      have hR0 : hexRight e_s ∈ D := hW0 ▸ ha.2 a le_rfl ha.1
      dsimp only [e_s, startEdge] at hR0 ⊢
      split_ifs at hR0 ⊢ with hσ
      · exfalso; exact (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))).2 hR0
      · rw [hexRight_hexRev, hc.corner2]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₂, le_rfl, hc.k2_lt_k3, rfl⟩, rfl⟩
    · have hnot : hexRight (W[a - 1]'(by omega)) ∉ D := by
        intro hmem
        exact Nat.find_min hexP (by omega : a - 1 < a) ⟨by omega, fun i hi1 hi2 ↦ by
          rcases (show i = a - 1 ∨ a ≤ i by omega) with rfl | hge
          · exact hmem
          · exact ha.2 i hge hi2⟩
      have hin := exploreWalkAux_subset_inDomEdges he_s_in _
        (List.getElem_mem (l := W) (n := a - 1) (by omega))
      have hL : hexLeft (W[a - 1]'(by omega)) ∈ D := by
        rcases mem_inDomEdges_iff.mp hin with hL | hR
        · exact hL
        · exact absurd hR hnot
      obtain ⟨j, hjN, hjeq⟩ := hsingle _ (mem_bdryEdges_iff.mpr ⟨hL, hnot⟩)
      have hj_ge : k₂ - 1 ≤ j := by
        rcases Nat.eq_zero_or_pos (a - 1) with ha1 | ha1pos
        · have hW0 : W[a - 1]'(by omega) = e_s := by
            simp only [ha1]; exact exploreWalkAux_getElem_zero _ _
          rw [hW0] at hjeq; dsimp only [e_s, startEdge] at hjeq
          split_ifs at hjeq with hσ
          · have := bdryOrbit_injOn he₀ hjN (by omega : k₂ - 1 < N) hjeq; omega
          · exfalso
            have h1 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ j)
            have h2 := mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (k₂ - 1))
            rw [hjeq, hexLeft_hexRev] at h1; exact h2.2 h1.1
        · have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
            (n := (inDomEdges D).card) (e := e_s) (i := a - 2) (by omega)
          have hWa1 : W[a - 1]'(by omega) = exploreNext D β σ (W[a - 2]'(by omega)) := by
            have hidx' : a - 2 + 1 = a - 1 := by omega
            simpa [hidx'] using hst.2.2
          have hinv := exploreNext_invSrc hst.2.1
          rw [← hWa1, ← hjeq, invSrc_bdryEdge_iff he₀ hMN hjN] at hinv; omega
      have hj_lt : j < k₃ := by
        by_contra hge3
        have hge3' : k₃ ≤ j := not_lt.mp hge3
        by_cases hlt4 : j < k₄
        · exact hno_A2_lt (a - 1) (by omega) (mem_bdryArc_iff.mpr ⟨j, hge3', hlt4, hjeq⟩)
        · exact hno_B2 (a - 1) (by omega) (mem_bdryArc_iff.mpr ⟨j, not_lt.mp hlt4, hjN, hjeq⟩)
      have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := (inDomEdges D).card) (e := e_s) (i := a - 1) (by omega)
      have hWa : W[a]'(by omega) = exploreNext D β σ ((bdryNext D)^[j] e₀) := by
        have hidx' : a - 1 + 1 = a := by omega
        rw [hjeq]; simpa [hidx'] using hst.2.2
      rw [hWa, hexRight_exploreNext_of_bdry (bdryNext_iterate_mem he₀ j) (hWa ▸ ha.2 a le_rfl ha.1),
        ← Function.iterate_succ_apply' (bdryNext D), Nat.succ_eq_add_one]
      rcases (show j + 1 < k₃ ∨ j + 1 = k₃ by omega) with hlt3 | heq3
      · exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨j + 1, by omega, hlt3, rfl⟩, rfl⟩
      · rw [heq3, ← hc.corner3]
        exact mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨k₃ - 1, by have := hc.k2_lt_k3; omega,
          by have := hc.k2_lt_k3; omega, rfl⟩, rfl⟩
  have hcombined : ∀ p ∈ (wR.append wTop).support, p ∈ D ∧ p ∉ leftFaces D W := by
    intro p hp
    rw [SimpleGraph.Walk.support_append] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · have hpR := hwR p h1
      exact ⟨(mem_rightFaces_iff.mp hpR).2, fun hpL ↦
        Bool.noConfusion ((hcolors.1 p hpL).symm.trans (hcolors.2 p hpR))⟩
    · exact Finset.mem_sdiff.mp (hwTop p (List.mem_of_mem_tail h2))
  rw [mem_edgeFaces] at huA1 hvA2 hRa_B1 hvB2
  obtain ⟨ea₁, hea₁, rfl⟩ := huA1; obtain ⟨ea₂, hea₂, rfl⟩ := hvA2
  obtain ⟨eb₁, heb₁, heb₁_eq⟩ := hRa_B1; obtain ⟨eb₂, heb₂, rfl⟩ := hvB2
  rw [mem_bdryArc_iff] at hea₁ hea₂ heb₁ heb₂
  obtain ⟨a₁, ha₁0, ha₁2, rfl⟩ := hea₁; obtain ⟨a₂, ha₂3, ha₂4, rfl⟩ := hea₂
  obtain ⟨b₁, hb₁2, hb₁3, rfl⟩ := heb₁; obtain ⟨b₂, hb₂4, hb₂N, rfl⟩ := heb₂
  obtain ⟨p, hp1, hp2⟩ := primal_crossings_intersect hD he₀ hc.k2_pos hc.k2_lt_k3 hc.k3_lt_k4
    (le_of_lt hc.k4_lt_N) ⟨ha₁0, ha₁2⟩ ⟨ha₂3, ha₂4⟩ ⟨hb₁2, hb₁3⟩ ⟨hb₂4, by omega⟩
    wT (fun q hq ↦ (mem_leftFaces_iff.mp (hwT q hq)).2)
    ((wR.append wTop).copy heb₁_eq.symm rfl)
    (fun q hq ↦ (hcombined q (SimpleGraph.Walk.support_copy _ _ _ ▸ hq)).1)
  have hpL : p ∈ leftFaces D W := hwT p hp1
  have hpNotL : p ∉ leftFaces D W := (hcombined p (SimpleGraph.Walk.support_copy _ _ _ ▸ hp2)).2
  exact hpNotL hpL

end FourArcDuality

end ProbabilityTheory
