module

public import PaperLib.Combinatorics.Grid.SnakeGraph

/-!
# Snake Graph Reflection Duality and Elementary Tile Maps

This module develops the reflection-duality involution on planar snake graphs and its
decomposition into elementary tile maps $\tau_i$:

- the dual step word `Combinatorics.Grid.dualWord` (dualizing every even-indexed step) and its
  identities on straight and zigzag snake words;
- elementary tile-map words `Combinatorics.Grid.tileMapWord`, prefix compositions
  `Combinatorics.Grid.tileMapWordPrefix`, and diagonal reflection `Combinatorics.Grid.reflectDiag`;
- vertex and edge bijections `Combinatorics.Grid.tileMapVertex`, `Combinatorics.Grid.tileMapEdge`,
  `Combinatorics.Grid.snakeDualVertex`, and `Combinatorics.Grid.snakeDualEdge`, together with
  their closed-form actions on tile corners and tile edges, involutivity, and alternating bipartite
  face-twist correspondence.

All results are proved under standard Lean axioms.
-/

public section

namespace Combinatorics.Grid

section DualWord

/-- The dual step word `dualWord w` obtained by dualizing every even-indexed step of `w`
(`0, 2, 4, ...`) while keeping every odd-indexed step unchanged. -/
def dualWord (w : List SnakeStep) : List SnakeStep :=
  w.mapIdx fun i s ↦ if Even i then s.dual else s

/-- Definitional unfolding of `Combinatorics.Grid.dualWord`. -/
theorem dualWord_def (w : List SnakeStep) :
    dualWord w = w.mapIdx fun i s ↦ if Even i then s.dual else s := by rfl

/-- The dual step word of the empty word is empty. -/
@[simp] theorem dualWord_nil : dualWord [] = [] := by rfl

/-- The length of `Combinatorics.Grid.dualWord` equals the length of `w`. -/
@[simp] theorem length_dualWord (w : List SnakeStep) : (dualWord w).length = w.length := by
  simp [dualWord_def]

/-- Elementwise formula for `Combinatorics.Grid.dualWord`. -/
@[simp] theorem getElem_dualWord (w : List SnakeStep) (i : ℕ)
    (hi : i < (dualWord w).length) :
    (dualWord w)[i] =
      if Even i then (w[i]'(length_dualWord w ▸ hi)).dual
      else w[i]'(length_dualWord w ▸ hi) := by
  simp [dualWord_def]

/-- Applying `Combinatorics.Grid.dualWord` twice recovers the original step word. -/
@[simp] theorem dualWord_dualWord (w : List SnakeStep) : dualWord (dualWord w) = w := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [getElem_dualWord, getElem_dualWord]
  by_cases hev : Even i <;> simp [hev]

/-- The dual of `Combinatorics.Grid.straightSnakeWord` $n$ is
`Combinatorics.Grid.zigzagSnakeWord` $n$. -/
theorem dualWord_straightSnakeWord (n : ℕ) :
    dualWord (straightSnakeWord n) = zigzagSnakeWord n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [getElem_dualWord, getElem_straightSnakeWord, getElem_zigzagSnakeWord]
  by_cases hev : Even i <;> simp [hev]

/-- The dual of `Combinatorics.Grid.zigzagSnakeWord` $n$ is
`Combinatorics.Grid.straightSnakeWord` $n$. -/
theorem dualWord_zigzagSnakeWord (n : ℕ) :
    dualWord (zigzagSnakeWord n) = straightSnakeWord n := by
  rw [← dualWord_straightSnakeWord n, dualWord_dualWord]

/-- The dual snake graph `dualSnakeGraph w` is the snake graph of `dualWord w`. -/
def dualSnakeGraph (w : List SnakeStep) : SimpleGraph (snakeVertices (dualWord w)) :=
  snakeGraph (dualWord w)

/-- Definitional unfolding of `Combinatorics.Grid.dualSnakeGraph`. -/
theorem dualSnakeGraph_def (w : List SnakeStep) :
    dualSnakeGraph w = snakeGraph (dualWord w) := by rfl

end DualWord

section TileMaps

/-- The elementary tile-map word `tileMapWord w i`, obtained by dualizing all steps from index `i`
onwards (`i ≤ j`). -/
def tileMapWord (w : List SnakeStep) (i : Fin (w.length + 1)) : List SnakeStep :=
  w.mapIdx fun j s ↦ if i.val ≤ j then s.dual else s

/-- Definitional unfolding of `Combinatorics.Grid.tileMapWord`. -/
theorem tileMapWord_def (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapWord w i = w.mapIdx fun j s ↦ if i.val ≤ j then s.dual else s := by rfl

/-- The length of `Combinatorics.Grid.tileMapWord` equals the length of `w`. -/
@[simp] theorem length_tileMapWord (w : List SnakeStep) (i : Fin (w.length + 1)) :
    (tileMapWord w i).length = w.length := by
  simp [tileMapWord_def]

/-- Elementwise formula for `Combinatorics.Grid.tileMapWord`. -/
@[simp] theorem getElem_tileMapWord (w : List SnakeStep) (i : Fin (w.length + 1)) (j : ℕ)
    (hj : j < (tileMapWord w i).length) :
    (tileMapWord w i)[j] =
      if i.val ≤ j then (w[j]'(length_tileMapWord w i ▸ hj)).dual
      else w[j]'(length_tileMapWord w i ▸ hj) := by
  simp [tileMapWord_def]

/-- Applying `Combinatorics.Grid.tileMapWord` twice at the same tile index `i` is the identity. -/
@[simp] theorem tileMapWord_tileMapWord (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapWord (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩ = w := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [getElem_tileMapWord, getElem_tileMapWord]
  by_cases hij : i.val ≤ j <;> simp [hij]

/-- The `r`-step prefix composition of elementary tile maps `i = 0, 1, ..., r - 1` on `w`. -/
def tileMapWordPrefix (w : List SnakeStep) (r : ℕ) : List SnakeStep :=
  w.mapIdx fun j s ↦ if Even (min (j + 1) r) then s else s.dual

/-- Definitional unfolding of `Combinatorics.Grid.tileMapWordPrefix`. -/
theorem tileMapWordPrefix_def (w : List SnakeStep) (r : ℕ) :
    tileMapWordPrefix w r = w.mapIdx fun j s ↦ if Even (min (j + 1) r) then s else s.dual := by
  rfl

/-- The length of `Combinatorics.Grid.tileMapWordPrefix` equals the length of `w`. -/
@[simp] theorem length_tileMapWordPrefix (w : List SnakeStep) (r : ℕ) :
    (tileMapWordPrefix w r).length = w.length := by
  simp [tileMapWordPrefix_def]

/-- Elementwise formula for `Combinatorics.Grid.tileMapWordPrefix`. -/
@[simp] theorem getElem_tileMapWordPrefix (w : List SnakeStep) (r j : ℕ)
    (hj : j < (tileMapWordPrefix w r).length) :
    (tileMapWordPrefix w r)[j] =
      if Even (min (j + 1) r) then w[j]'(length_tileMapWordPrefix w r ▸ hj)
      else (w[j]'(length_tileMapWordPrefix w r ▸ hj)).dual := by
  simp [tileMapWordPrefix_def]

/-- The `0`-step tile-map prefix is the identity on step words. -/
@[simp] theorem tileMapWordPrefix_zero (w : List SnakeStep) :
    tileMapWordPrefix w 0 = w := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp

private lemma not_even_succ {r : ℕ} (h : Even r) : ¬ Even (r + 1) := by
  obtain ⟨t, ht⟩ := h; exact fun ⟨m, hm⟩ ↦ by omega

private lemma even_succ {r : ℕ} (h : ¬ Even r) : Even (r + 1) := by
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp h; exact ⟨t + 1, by omega⟩

/-- Advancing the tile-map prefix from `r` to `r + 1` applies `tileMapWord` at index `r`. -/
theorem tileMapWordPrefix_succ (w : List SnakeStep) (r : ℕ) (hr : r < w.length + 1) :
    tileMapWordPrefix w (r + 1) =
      tileMapWord (tileMapWordPrefix w r) ⟨r, by rw [length_tileMapWordPrefix]; exact hr⟩ := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [getElem_tileMapWordPrefix, getElem_tileMapWord, getElem_tileMapWordPrefix]
  dsimp only
  by_cases hrj : r ≤ j
  · have hm1 : min (j + 1) r = r := Nat.min_eq_right (by omega)
    have hm2 : min (j + 1) (r + 1) = r + 1 := Nat.min_eq_right (by omega)
    rw [ite_eq_left hrj, hm1, hm2]
    by_cases hev : Even r
    · simp [hev, not_even_succ hev]
    · simp [hev, even_succ hev]
  · rw [ite_eq_right hrj, show min (j + 1) (r + 1) = min (j + 1) r by omega]

/-- Composing all `w.length + 1` elementary tile maps yields `Combinatorics.Grid.dualWord`. -/
theorem tileMapWordPrefix_full (w : List SnakeStep) :
    tileMapWordPrefix w (w.length + 1) = dualWord w := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hjw : j < w.length := by simpa using hj
  rw [getElem_tileMapWordPrefix, getElem_dualWord, Nat.min_eq_left (by omega)]
  by_cases hev : Even j
  · simp [hev, not_even_succ hev]
  · simp [hev, even_succ hev]

/-- Diagonal reflection `(p.1 + (v.2 - p.2), p.2 + (v.1 - p.1))` of `v` across the line
through `p` with slope `1`. -/
def reflectDiag (p v : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + (v.2 - p.2), p.2 + (v.1 - p.1))

/-- Definitional unfolding of `Combinatorics.Grid.reflectDiag`. -/
theorem reflectDiag_def (p v : ℤ × ℤ) :
    reflectDiag p v = (p.1 + (v.2 - p.2), p.2 + (v.1 - p.1)) := by rfl

/-- Diagonal reflection across `p` is an involution. -/
@[simp] theorem reflectDiag_reflectDiag (p v : ℤ × ℤ) :
    reflectDiag p (reflectDiag p v) = v := by
  simp only [reflectDiag_def]; apply Prod.ext <;> omega

/-- Diagonal reflection across `p` fixes `p`. -/
@[simp] theorem reflectDiag_self (p : ℤ × ℤ) : reflectDiag p p = p := by
  simp only [reflectDiag_def]; apply Prod.ext <;> omega

private lemma reflectDiag_add_coords (p v : ℤ × ℤ) :
    (reflectDiag p v).1 + (reflectDiag p v).2 = v.1 + v.2 := by
  simp only [reflectDiag_def]; omega

private lemma reflectDiag_mem_unitSquareVertices {p q v : ℤ × ℤ}
    (hv : v ∈ unitSquareVertices q) :
    reflectDiag p v ∈ unitSquareVertices (reflectDiag p q) := by
  rw [mem_unitSquareVertices] at hv ⊢
  simp only [reflectDiag_def]
  rcases hv with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl (Prod.ext (by omega) (by omega))))
  · exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext (by omega) (by omega))))

private lemma snakeTileOrigin_congr {w₁ w₂ : List SnakeStep} (hw : w₁ = w₂)
    (k₁ : Fin (w₁.length + 1)) (k₂ : Fin (w₂.length + 1)) (hk : k₁.val = k₂.val) :
    snakeTileOrigin w₁ k₁ = snakeTileOrigin w₂ k₂ := by
  subst hw; congr 1; exact Fin.ext hk

private lemma snakeTileOrigin_tileMapWord_of_le (w : List SnakeStep)
    {k i : Fin (w.length + 1)} (hki : k ≤ i) :
    snakeTileOrigin (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩ =
      snakeTileOrigin w k := by
  simp only [snakeTileOrigin_def]
  have htake : (tileMapWord w i).take k.val = w.take k.val := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    have hjk : j < k.val := by
      have : j < ((tileMapWord w i).take k.val).length := hj
      simp only [List.length_take, length_tileMapWord] at this; omega
    have hnot : ¬ (i.val ≤ j) := by have := Fin.le_def.mp hki; omega
    simp only [List.getElem_take]
    rw [getElem_tileMapWord, ite_eq_right hnot]
  rw [htake]

private lemma reflectDiag_add_step_dual (p q : ℤ × ℤ) (s : SnakeStep) :
    reflectDiag p q + s.dual.vec = reflectDiag p (q + s.vec) := by
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  cases s <;> simp only [SnakeStep.dual_right, SnakeStep.dual_up, SnakeStep.vec_right,
    SnakeStep.vec_up, reflectDiag_def, Prod.mk_add_mk] <;> apply Prod.ext <;> omega

private lemma snakeTileOrigin_tileMapWord_of_ge (w : List SnakeStep)
    {i k : Fin (w.length + 1)} (hik : i ≤ k) :
    snakeTileOrigin (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩ =
      reflectDiag (snakeTileOrigin w i) (snakeTileOrigin w k) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hik)
  induction d generalizing k with
  | zero =>
    have hki : k = i := Fin.ext (by omega)
    subst hki; rw [reflectDiag_self, snakeTileOrigin_tileMapWord_of_le w le_rfl]
  | succ d ih =>
    let k' : Fin w.length := ⟨k.val - 1, by omega⟩
    let k'' : Fin (tileMapWord w i).length := ⟨k.val - 1, by rw [length_tileMapWord]; omega⟩
    have hk_eq : k = k'.succ := Fin.ext (by simp [k']; omega)
    have hk_eq' : (⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩ :
        Fin ((tileMapWord w i).length + 1)) = k''.succ := Fin.ext (by simp [k'']; omega)
    have hih := ih (k := k'.castSucc) (Fin.le_def.mpr (by simp [k']; omega))
      (by simp only [Fin.val_castSucc, k']; omega)
    rw [hk_eq', snakeTileOrigin_succ]
    change snakeTileOrigin (tileMapWord w i) ⟨k'.castSucc.val, _⟩ +
      ((tileMapWord w i)[k''.val]).vec = _
    rw [hih, getElem_tileMapWord, ite_eq_left (by simp [k'']; omega)]
    change reflectDiag _ _ + (w[k'.val]).dual.vec = _
    rw [reflectDiag_add_step_dual]
    conv_rhs => rw [hk_eq, snakeTileOrigin_succ]

private lemma mem_unitSquareVertices_of_le_of_le (w : List SnakeStep)
    {k i : Fin (w.length + 1)} (hki : k.val ≤ i.val) {v : ℤ × ℤ}
    (hk : v ∈ unitSquareVertices (snakeTileOrigin w k))
    (hv1 : (snakeTileOrigin w i).1 ≤ v.1) (hv2 : (snakeTileOrigin w i).2 ≤ v.2) :
    v ∈ unitSquareVertices (snakeTileOrigin w i) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
  induction d generalizing k with
  | zero => rwa [← (Fin.ext (by omega) : k = i)]
  | succ d ih =>
    let k' : Fin w.length := ⟨k.val, by omega⟩
    have hk_cast : k'.castSucc = k := Fin.ext rfl
    have hksucc_le : k'.succ ≤ i := by change k.val + 1 ≤ i.val; omega
    have hm1 := (snakeTileOrigin_fst_mono w hksucc_le).trans hv1
    have hm2 := (snakeTileOrigin_snd_mono w hksucc_le).trans hv2
    have hnext : v ∈ unitSquareVertices (snakeTileOrigin w k'.succ) := by
      rw [snakeTileOrigin_succ, hk_cast] at hm1 hm2 ⊢
      obtain ⟨qx, qy, hq⟩ : ∃ qx qy, snakeTileOrigin w k = (qx, qy) := ⟨_, _, rfl⟩
      rw [hq] at hm1 hm2 hk ⊢; rw [mem_unitSquareVertices] at hk
      cases hstep : w[k'.val] <;> simp only [hstep, SnakeStep.vec_right, SnakeStep.vec_up,
        Prod.mk_add_mk, add_zero] at hm1 hm2 ⊢ <;> rw [mem_unitSquareVertices] <;>
        rcases hk with rfl | rfl | rfl | rfl
      · exfalso; omega
      · exact Or.inl (Prod.ext (by omega) (by omega))
      · exfalso; omega
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (by omega) (by omega))))
      · exfalso; omega
      · exfalso; omega
      · exact Or.inl (Prod.ext (by omega) (by omega))
      · exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
    exact ih (by change k.val + 1 ≤ i.val; omega) hnext (by change i.val = k.val + 1 + d; omega)

/-- For any vertex `v ∈ snakeVertices w` and tile `i` with origin `p = snakeTileOrigin w i`,
`v` belongs to some tile `k ≥ i` if and only if `p.1 ≤ v.1 ∧ p.2 ≤ v.2`. -/
theorem exists_ge_mem_unitSquareVertices_iff (w : List SnakeStep) (i : Fin (w.length + 1))
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices w) :
    (∃ k : Fin (w.length + 1), i ≤ k ∧ v ∈ unitSquareVertices (snakeTileOrigin w k)) ↔
      (snakeTileOrigin w i).1 ≤ v.1 ∧ (snakeTileOrigin w i).2 ≤ v.2 := by
  constructor
  · rintro ⟨k, hik, hk⟩
    have h1 := snakeTileOrigin_fst_mono w hik; have h2 := snakeTileOrigin_snd_mono w hik
    rw [mem_unitSquareVertices] at hk; rcases hk with rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨hv1, hv2⟩; obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
    by_cases hik : i ≤ k
    · exact ⟨k, hik, hk⟩
    · exact ⟨i, le_rfl, mem_unitSquareVertices_of_le_of_le w
        (by rw [Fin.le_def] at hik; omega) hk hv1 hv2⟩

private def tileMapVertexFun (p v : ℤ × ℤ) : ℤ × ℤ :=
  if p.1 ≤ v.1 ∧ p.2 ≤ v.2 then reflectDiag p v else v

private lemma tileMapVertexFun_invol (p v : ℤ × ℤ) :
    tileMapVertexFun p (tileMapVertexFun p v) = v := by
  dsimp only [tileMapVertexFun]
  by_cases h : p.1 ≤ v.1 ∧ p.2 ≤ v.2
  · rw [ite_eq_left h, ite_eq_left (by simp only [reflectDiag_def]; omega), reflectDiag_reflectDiag]
  · rw [ite_eq_right h, ite_eq_right h]

private lemma tileMapVertexFun_mem (w : List SnakeStep) (i : Fin (w.length + 1))
    {v : ℤ × ℤ} (hv : v ∈ snakeVertices w) :
    tileMapVertexFun (snakeTileOrigin w i) v ∈ snakeVertices (tileMapWord w i) := by
  dsimp only [tileMapVertexFun]
  by_cases h : (snakeTileOrigin w i).1 ≤ v.1 ∧ (snakeTileOrigin w i).2 ≤ v.2
  · rw [ite_eq_left h]
    obtain ⟨k, hik, hk⟩ := (exists_ge_mem_unitSquareVertices_iff w i hv).mpr h
    rw [mem_snakeVertices]
    refine ⟨⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩, ?_⟩
    rw [snakeTileOrigin_tileMapWord_of_ge w hik]
    exact reflectDiag_mem_unitSquareVertices hk
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := mem_snakeVertices.mp hv
    have hki : k ≤ i := by
      by_contra hnot
      exact h ((exists_ge_mem_unitSquareVertices_iff w i hv).mp
        ⟨k, Fin.le_def.mpr (by rw [Fin.le_def] at hnot; omega), hk⟩)
    rw [mem_snakeVertices]
    refine ⟨⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩, ?_⟩
    rwa [snakeTileOrigin_tileMapWord_of_le w hki]

/-- The vertex bijection `tileMapVertex w i : snakeVertices w ≃ snakeVertices (tileMapWord w i)`
reflecting all vertices `v ≥ snakeTileOrigin w i` across the diagonal through
`snakeTileOrigin w i`. -/
def tileMapVertex (w : List SnakeStep) (i : Fin (w.length + 1)) :
    snakeVertices w ≃ snakeVertices (tileMapWord w i) where
  toFun v := ⟨tileMapVertexFun (snakeTileOrigin w i) v.1, tileMapVertexFun_mem w i v.2⟩
  invFun u :=
    let i' : Fin ((tileMapWord w i).length + 1) :=
      ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩
    ⟨tileMapVertexFun (snakeTileOrigin (tileMapWord w i) i') u.1, by
      have hm := tileMapVertexFun_mem (tileMapWord w i) i' u.2
      rwa [tileMapWord_tileMapWord w i] at hm⟩
  left_inv v := by
    apply Subtype.ext
    have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
    change tileMapVertexFun (snakeTileOrigin (tileMapWord w i) _) _ = _
    rw [h0, tileMapVertexFun_invol]
  right_inv u := by
    apply Subtype.ext
    have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
    change tileMapVertexFun (snakeTileOrigin w i) (tileMapVertexFun _ u.1) = _
    rw [h0, tileMapVertexFun_invol]

/-- Definitional unfolding of `Combinatorics.Grid.tileMapVertex`. -/
theorem tileMapVertex_def (w : List SnakeStep) (i : Fin (w.length + 1)) (v : snakeVertices w) :
    (tileMapVertex w i v : ℤ × ℤ) =
      if (snakeTileOrigin w i).1 ≤ v.1.1 ∧ (snakeTileOrigin w i).2 ≤ v.1.2 then
        reflectDiag (snakeTileOrigin w i) v.1
      else v.1 := by rfl

/-- Coordinate evaluation of `Combinatorics.Grid.tileMapVertex`. -/
theorem tileMapVertex_val (w : List SnakeStep) (i : Fin (w.length + 1))
    (v : snakeVertices w) :
    (tileMapVertex w i v : ℤ × ℤ) =
      if (snakeTileOrigin w i).1 ≤ v.1.1 ∧ (snakeTileOrigin w i).2 ≤ v.1.2 then
        reflectDiag (snakeTileOrigin w i) v.1
      else v.1 := by rfl

/-- Applying `Combinatorics.Grid.tileMapVertex` twice at the same index `i` is the identity. -/
@[simp] theorem tileMapVertex_tileMapVertex (w : List SnakeStep) (i : Fin (w.length + 1))
    (v : snakeVertices w) :
    (tileMapVertex (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩
      (tileMapVertex w i v) : ℤ × ℤ) = (v : ℤ × ℤ) := by
  have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
  change tileMapVertexFun (snakeTileOrigin (tileMapWord w i) _)
    (tileMapVertexFun (snakeTileOrigin w i) v.1) = v.1
  rw [h0, tileMapVertexFun_invol]

/-- `Combinatorics.Grid.tileMapVertex` fixes the bottom-left corner of tile `i`. -/
@[simp] theorem tileMapVertex_BL (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapVertex w i (snakeTileBL w i) =
      snakeTileBL (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩ := by
  apply Subtype.ext; rw [tileMapVertex_val, snakeTileBL_val, snakeTileBL_val,
    snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl]; simp [reflectDiag_self]

/-- `Combinatorics.Grid.tileMapVertex` fixes the top-right corner of tile `i`. -/
@[simp] theorem tileMapVertex_TR (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapVertex w i (snakeTileTR w i) =
      snakeTileTR (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩ := by
  apply Subtype.ext; rw [tileMapVertex_val, snakeTileTR_val, snakeTileTR_val,
    snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl,
    ite_eq_left ⟨by omega, by omega⟩, reflectDiag_def]; apply Prod.ext <;> omega

/-- `Combinatorics.Grid.tileMapVertex` maps the top-left corner of tile `i` to its bottom-right
corner. -/
@[simp] theorem tileMapVertex_TL (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapVertex w i (snakeTileTL w i) =
      snakeTileBR (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩ := by
  apply Subtype.ext; rw [tileMapVertex_val, snakeTileTL_val, snakeTileBR_val,
    snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl,
    ite_eq_left ⟨le_rfl, by omega⟩, reflectDiag_def]; apply Prod.ext <;> omega

/-- `Combinatorics.Grid.tileMapVertex` maps the bottom-right corner of tile `i` to its top-left
corner. -/
@[simp] theorem tileMapVertex_BR (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapVertex w i (snakeTileBR w i) =
      snakeTileTL (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩ := by
  apply Subtype.ext; rw [tileMapVertex_val, snakeTileBR_val, snakeTileTL_val,
    snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl,
    ite_eq_left ⟨by omega, le_rfl⟩, reflectDiag_def]; apply Prod.ext <;> omega

private def tileMapEdgeSym2 (p : ℤ × ℤ) (i : ℕ) : Sym2 (ℤ × ℤ) → Sym2 (ℤ × ℤ) :=
  Sym2.lift ⟨fun u v ↦
    if min (u.1 + u.2) (v.1 + v.2) ≤ i then s(u, v) else s(reflectDiag p u, reflectDiag p v),
    fun u v ↦ by
      dsimp only; rw [min_comm (u.1 + u.2) (v.1 + v.2)]; split_ifs <;> simp [Sym2.eq_swap]⟩

private lemma tileMapEdgeSym2_mk (p : ℤ × ℤ) (i : ℕ) (u v : ℤ × ℤ) :
    tileMapEdgeSym2 p i s(u, v) =
      if min (u.1 + u.2) (v.1 + v.2) ≤ i then s(u, v)
      else s(reflectDiag p u, reflectDiag p v) := by rfl

private lemma tileMapEdgeSym2_invol (p : ℤ × ℤ) (i : ℕ) (e : Sym2 (ℤ × ℤ)) :
    tileMapEdgeSym2 p i (tileMapEdgeSym2 p i e) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [tileMapEdgeSym2_mk]; by_cases h : min (u.1 + u.2) (v.1 + v.2) ≤ i
    · rw [ite_eq_left h, tileMapEdgeSym2_mk, ite_eq_left h]
    · rw [ite_eq_right h, tileMapEdgeSym2_mk, reflectDiag_add_coords, reflectDiag_add_coords,
        ite_eq_right h, reflectDiag_reflectDiag, reflectDiag_reflectDiag]

private lemma snakeTileBottomEdge_map_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileBottomEdge w k).map Subtype.val =
      s(snakeTileOrigin w k, ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2)) := by
  rw [snakeTileBottomEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileBR_val]

private lemma snakeTileTopEdge_map_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileTopEdge w k).map Subtype.val =
      s(((snakeTileOrigin w k).1, (snakeTileOrigin w k).2 + 1),
        ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2 + 1)) := by
  rw [snakeTileTopEdge_def, Sym2.map_mk, snakeTileTL_val, snakeTileTR_val]

private lemma snakeTileLeftEdge_map_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileLeftEdge w k).map Subtype.val =
      s(snakeTileOrigin w k, ((snakeTileOrigin w k).1, (snakeTileOrigin w k).2 + 1)) := by
  rw [snakeTileLeftEdge_def, Sym2.map_mk, snakeTileBL_val, snakeTileTL_val]

private lemma snakeTileRightEdge_map_val (w : List SnakeStep) (k : Fin (w.length + 1)) :
    (snakeTileRightEdge w k).map Subtype.val =
      s(((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2),
        ((snakeTileOrigin w k).1 + 1, (snakeTileOrigin w k).2 + 1)) := by
  rw [snakeTileRightEdge_def, Sym2.map_mk, snakeTileBR_val, snakeTileTR_val]

private lemma tileMapEdgeSym2_offset (w : List SnakeStep) (i k : Fin (w.length + 1))
    (dx₁ dy₁ dx₂ dy₂ : ℤ) (h0 : 0 ≤ dx₁ + dy₁) (h1 : dx₁ + dy₁ ≤ 1)
    (h12 : dx₁ + dy₁ ≤ dx₂ + dy₂) :
    let q' := snakeTileOrigin (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩
    tileMapEdgeSym2 (snakeTileOrigin w i) i.val
      s(((snakeTileOrigin w k).1 + dx₁, (snakeTileOrigin w k).2 + dy₁),
        ((snakeTileOrigin w k).1 + dx₂, (snakeTileOrigin w k).2 + dy₂)) =
      if (k.val : ℤ) + (dx₁ + dy₁) ≤ i.val then
        s((q'.1 + dx₁, q'.2 + dy₁), (q'.1 + dx₂, q'.2 + dy₂))
      else
        s((q'.1 + dy₁, q'.2 + dx₁), (q'.1 + dy₂, q'.2 + dx₂)) := by
  intro q'; rw [tileMapEdgeSym2_mk]
  have hsum := fst_add_snd_snakeTileOrigin w k
  obtain ⟨qx, qy, hq⟩ : ∃ qx qy, snakeTileOrigin w k = (qx, qy) := ⟨_, _, rfl⟩
  obtain ⟨ix, iy, hi⟩ : ∃ ix iy, snakeTileOrigin w i = (ix, iy) := ⟨_, _, rfl⟩
  rw [hq] at hsum
  have hmin : min ((qx + dx₁) + (qy + dy₁)) ((qx + dx₂) + (qy + dy₂)) =
      (k.val : ℤ) + (dx₁ + dy₁) := by
    rw [min_eq_left (by omega)]; omega
  simp only [hq, hmin]
  by_cases hle : (k.val : ℤ) + (dx₁ + dy₁) ≤ i.val
  · rw [ite_eq_left hle, ite_eq_left hle]
    have horig := snakeTileOrigin_tileMapWord_of_le w (k := k) (i := i)
      (Fin.le_def.mpr (by zify; omega))
    change q' = snakeTileOrigin w k at horig; rw [horig, hq]
  · rw [ite_eq_right hle, ite_eq_right hle]
    have horig := snakeTileOrigin_tileMapWord_of_ge w (i := i) (k := k)
      (Fin.le_def.mpr (by zify; omega))
    change q' = reflectDiag (snakeTileOrigin w i) (snakeTileOrigin w k) at horig
    rw [horig, hq, hi]; simp only [reflectDiag_def]
    exact congrArg₂ Sym2.mk (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

private lemma tileMapEdgeSym2_bottom (w : List SnakeStep) (i k : Fin (w.length + 1)) :
    let k' : Fin ((tileMapWord w i).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩
    tileMapEdgeSym2 (snakeTileOrigin w i) i.val ((snakeTileBottomEdge w k).map Subtype.val) =
      if k.val ≤ i.val then (snakeTileBottomEdge (tileMapWord w i) k').map Subtype.val
      else (snakeTileLeftEdge (tileMapWord w i) k').map Subtype.val := by
  intro k'; rw [snakeTileBottomEdge_map_val]
  have h := tileMapEdgeSym2_offset w i k 0 0 1 0 (by omega) (by omega) (by omega)
  simp only [add_zero] at h; rw [h]; by_cases hki : k.val ≤ i.val
  · rw [ite_eq_left (Int.ofNat_le.mpr hki), ite_eq_left hki, snakeTileBottomEdge_map_val]
  · rw [ite_eq_right (by omega), ite_eq_right hki, snakeTileLeftEdge_map_val]

private lemma tileMapEdgeSym2_left (w : List SnakeStep) (i k : Fin (w.length + 1)) :
    let k' : Fin ((tileMapWord w i).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩
    tileMapEdgeSym2 (snakeTileOrigin w i) i.val ((snakeTileLeftEdge w k).map Subtype.val) =
      if k.val ≤ i.val then (snakeTileLeftEdge (tileMapWord w i) k').map Subtype.val
      else (snakeTileBottomEdge (tileMapWord w i) k').map Subtype.val := by
  intro k'; rw [snakeTileLeftEdge_map_val]
  have h := tileMapEdgeSym2_offset w i k 0 0 0 1 (by omega) (by omega) (by omega)
  simp only [add_zero] at h; rw [h]; by_cases hki : k.val ≤ i.val
  · rw [ite_eq_left (Int.ofNat_le.mpr hki), ite_eq_left hki, snakeTileLeftEdge_map_val]
  · rw [ite_eq_right (by omega), ite_eq_right hki, snakeTileBottomEdge_map_val]

private lemma tileMapEdgeSym2_top (w : List SnakeStep) (i k : Fin (w.length + 1)) :
    let k' : Fin ((tileMapWord w i).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩
    tileMapEdgeSym2 (snakeTileOrigin w i) i.val ((snakeTileTopEdge w k).map Subtype.val) =
      if k.val < i.val then (snakeTileTopEdge (tileMapWord w i) k').map Subtype.val
      else (snakeTileRightEdge (tileMapWord w i) k').map Subtype.val := by
  intro k'; rw [snakeTileTopEdge_map_val]
  have h := tileMapEdgeSym2_offset w i k 0 1 1 1 (by omega) (by omega) (by omega)
  simp only [add_zero, zero_add] at h; rw [h]; by_cases hki : k.val < i.val
  · rw [ite_eq_left (by omega), ite_eq_left hki, snakeTileTopEdge_map_val]
  · rw [ite_eq_right (by omega), ite_eq_right hki, snakeTileRightEdge_map_val]

private lemma tileMapEdgeSym2_right (w : List SnakeStep) (i k : Fin (w.length + 1)) :
    let k' : Fin ((tileMapWord w i).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩
    tileMapEdgeSym2 (snakeTileOrigin w i) i.val ((snakeTileRightEdge w k).map Subtype.val) =
      if k.val < i.val then (snakeTileRightEdge (tileMapWord w i) k').map Subtype.val
      else (snakeTileTopEdge (tileMapWord w i) k').map Subtype.val := by
  intro k'; rw [snakeTileRightEdge_map_val]
  have h := tileMapEdgeSym2_offset w i k 1 0 1 1 (by omega) (by omega) (by omega)
  simp only [add_zero] at h; rw [h]; by_cases hki : k.val < i.val
  · rw [ite_eq_left (by omega), ite_eq_left hki, snakeTileRightEdge_map_val]
  · rw [ite_eq_right (by omega), ite_eq_right hki, snakeTileTopEdge_map_val]

private lemma exists_edgeSet_tileMapEdgeSym2 (w : List SnakeStep) (i : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    ∃ e' : (snakeGraph (tileMapWord w i)).edgeSet,
      (e' : Sym2 (snakeVertices (tileMapWord w i))).map Subtype.val =
        tileMapEdgeSym2 (snakeTileOrigin w i) i.val
          ((e : Sym2 (snakeVertices w)).map Subtype.val) := by
  rcases e with ⟨x, hx⟩; induction x using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, snakeGraph_adj_iff_exists_tile] at hx
    obtain ⟨k, h | h | h | h⟩ := hx <;>
      have h1 := congrArg (Sym2.map (Subtype.val : snakeVertices w → ℤ × ℤ)) h <;>
      dsimp only at h1 ⊢
    · rw [h1, tileMapEdgeSym2_bottom]; split_ifs
      · exact ⟨⟨_, snakeTileBottomEdge_mem_edgeSet _ _⟩, rfl⟩
      · exact ⟨⟨_, snakeTileLeftEdge_mem_edgeSet _ _⟩, rfl⟩
    · rw [h1, tileMapEdgeSym2_top]; split_ifs
      · exact ⟨⟨_, snakeTileTopEdge_mem_edgeSet _ _⟩, rfl⟩
      · exact ⟨⟨_, snakeTileRightEdge_mem_edgeSet _ _⟩, rfl⟩
    · rw [h1, tileMapEdgeSym2_left]; split_ifs
      · exact ⟨⟨_, snakeTileLeftEdge_mem_edgeSet _ _⟩, rfl⟩
      · exact ⟨⟨_, snakeTileBottomEdge_mem_edgeSet _ _⟩, rfl⟩
    · rw [h1, tileMapEdgeSym2_right]; split_ifs
      · exact ⟨⟨_, snakeTileRightEdge_mem_edgeSet _ _⟩, rfl⟩
      · exact ⟨⟨_, snakeTileTopEdge_mem_edgeSet _ _⟩, rfl⟩

private lemma sym2_pmap_val {α : Type*} {P : α → Prop} (s : Sym2 α) (hs : ∀ a ∈ s, P a) :
    (Sym2.pmap (fun a ha ↦ (⟨a, ha⟩ : Subtype P)) s hs).map Subtype.val = s := by
  induction s using Sym2.ind with | _ a b => rfl

private lemma sym2_map_subtype_val_injective {α : Type*} {P : α → Prop} :
    Function.Injective (Sym2.map (Subtype.val : Subtype P → α)) := by
  intro x y h; induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]

private lemma snakeEdge_map_val_eq {w : List SnakeStep} {e₁ e₂ : (snakeGraph w).edgeSet}
    (h : (e₁ : Sym2 (snakeVertices w)).map Subtype.val =
      (e₂ : Sym2 (snakeVertices w)).map Subtype.val) : e₁ = e₂ :=
  Subtype.ext (sym2_map_subtype_val_injective h)

private def snakeVerticesCast {w₁ w₂ : List SnakeStep} (hw : w₁ = w₂) :
    snakeVertices w₁ ≃ snakeVertices w₂ where
  toFun v := ⟨v.1, hw ▸ v.2⟩
  invFun v := ⟨v.1, hw.symm ▸ v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def snakeEdgeCast {w₁ w₂ : List SnakeStep} (hw : w₁ = w₂) :
    (snakeGraph w₁).edgeSet ≃ (snakeGraph w₂).edgeSet where
  toFun e := ⟨e.1.map (snakeVerticesCast hw), by
    rcases e with ⟨x, hx⟩; induction x using Sym2.ind with
    | _ u v => simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx ⊢; exact hx⟩
  invFun e := ⟨e.1.map (snakeVerticesCast hw.symm), by
    rcases e with ⟨x, hx⟩; induction x using Sym2.ind with
    | _ u v => simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet, snakeGraph_adj] at hx ⊢; exact hx⟩
  left_inv e := by rcases e with ⟨x, hx⟩; ext; induction x using Sym2.ind with | _ u v => rfl
  right_inv e := by rcases e with ⟨x, hx⟩; ext; induction x using Sym2.ind with | _ u v => rfl

private lemma snakeEdgeCast_map_val {w₁ w₂ : List SnakeStep} (hw : w₁ = w₂)
    (e : (snakeGraph w₁).edgeSet) :
    ((snakeEdgeCast hw e : (snakeGraph w₂).edgeSet) : Sym2 (snakeVertices w₂)).map Subtype.val =
      (e : Sym2 (snakeVertices w₁)).map Subtype.val := by
  rcases e with ⟨x, hx⟩; induction x using Sym2.ind with | _ u v => rfl

private def tileMapEdgeFun (w : List SnakeStep) (i : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) : (snakeGraph (tileMapWord w i)).edgeSet :=
  let s := tileMapEdgeSym2 (snakeTileOrigin w i) i.val
    ((e : Sym2 (snakeVertices w)).map Subtype.val)
  have hs : ∀ z ∈ s, z ∈ snakeVertices (tileMapWord w i) := by
    obtain ⟨e', he'⟩ := exists_edgeSet_tileMapEdgeSym2 w i e
    dsimp only [s]; rw [← he']
    intro z hz; obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp hz; exact v.2
  ⟨Sym2.pmap (fun z hz ↦ ⟨z, hz⟩) s hs, by
    obtain ⟨e', he'⟩ := exists_edgeSet_tileMapEdgeSym2 w i e
    have hmap : (Sym2.pmap (fun z hz ↦ (⟨z, hz⟩ : snakeVertices (tileMapWord w i))) s hs).map
        Subtype.val = (e' : Sym2 (snakeVertices (tileMapWord w i))).map Subtype.val := by
      rw [sym2_pmap_val, he']
    rw [sym2_map_subtype_val_injective hmap]; exact e'.2⟩

private lemma tileMapEdgeFun_map_val (w : List SnakeStep) (i : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    ((tileMapEdgeFun w i e : (snakeGraph (tileMapWord w i)).edgeSet) :
      Sym2 (snakeVertices (tileMapWord w i))).map Subtype.val =
      tileMapEdgeSym2 (snakeTileOrigin w i) i.val
        ((e : Sym2 (snakeVertices w)).map Subtype.val) :=
  sym2_pmap_val _ _

/-- The edge bijection
`tileMapEdge w i : (snakeGraph w).edgeSet ≃ (snakeGraph (tileMapWord w i)).edgeSet`
which is the identity on tiles `k < i`, fixes `{B, L}` and swaps `T ↔ R` on tile `i`, and swaps
`B ↔ L` and `T ↔ R` on tiles `k > i`. -/
def tileMapEdge (w : List SnakeStep) (i : Fin (w.length + 1)) :
    (snakeGraph w).edgeSet ≃ (snakeGraph (tileMapWord w i)).edgeSet where
  toFun := tileMapEdgeFun w i
  invFun e :=
    let i' : Fin ((tileMapWord w i).length + 1) :=
      ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩
    snakeEdgeCast (tileMapWord_tileMapWord w i) (tileMapEdgeFun (tileMapWord w i) i' e)
  left_inv e := by
    apply snakeEdge_map_val_eq
    have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
    dsimp only; rw [snakeEdgeCast_map_val, tileMapEdgeFun_map_val, tileMapEdgeFun_map_val]
    dsimp only; rw [h0, tileMapEdgeSym2_invol]
  right_inv e := by
    apply snakeEdge_map_val_eq
    have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
    dsimp only; rw [tileMapEdgeFun_map_val, snakeEdgeCast_map_val, tileMapEdgeFun_map_val]
    dsimp only; rw [h0, tileMapEdgeSym2_invol]

private lemma tileMapEdge_map_val (w : List SnakeStep) (i : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    ((tileMapEdge w i e : (snakeGraph (tileMapWord w i)).edgeSet) :
      Sym2 (snakeVertices (tileMapWord w i))).map Subtype.val =
      tileMapEdgeSym2 (snakeTileOrigin w i) i.val
        ((e : Sym2 (snakeVertices w)).map Subtype.val) :=
  sym2_pmap_val _ _

/-- Coordinate unfolding of `Combinatorics.Grid.tileMapEdge` on an adjacent pair `{u, v}`. -/
theorem tileMapEdge_def (w : List SnakeStep) (i : Fin (w.length + 1))
    (u v : snakeVertices w) (huv : (snakeGraph w).Adj u v) :
    ((tileMapEdge w i ⟨s(u, v), huv⟩ : (snakeGraph (tileMapWord w i)).edgeSet) :
      Sym2 (snakeVertices (tileMapWord w i))).map Subtype.val =
      if min (u.1.1 + u.1.2) (v.1.1 + v.1.2) ≤ i.val then s(u.1, v.1)
      else s(reflectDiag (snakeTileOrigin w i) u.1, reflectDiag (snakeTileOrigin w i) v.1) := by
  rw [tileMapEdge_map_val]; rfl

/-- Applying `Combinatorics.Grid.tileMapEdge` twice at the same tile index `i` is the identity. -/
@[simp] theorem tileMapEdge_tileMapEdge (w : List SnakeStep) (i : Fin (w.length + 1))
    (e : (snakeGraph w).edgeSet) :
    ((tileMapEdge (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩
      (tileMapEdge w i e) : (snakeGraph (tileMapWord (tileMapWord w i)
        ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩)).edgeSet) :
      Sym2 (snakeVertices (tileMapWord (tileMapWord w i)
        ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩))).map Subtype.val =
      (e : Sym2 (snakeVertices w)).map Subtype.val := by
  have h0 := snakeTileOrigin_tileMapWord_of_le w (k := i) le_rfl
  rw [tileMapEdge_map_val, tileMapEdge_map_val]; dsimp only; rw [h0, tileMapEdgeSym2_invol]

/-- `Combinatorics.Grid.tileMapEdge` fixes the bottom edge of tile `k < i`. -/
theorem tileMapEdge_bottom_of_lt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : k < i) :
    tileMapEdge w i ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileBottomEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileBottomEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_bottom, ite_eq_left (Nat.le_of_lt hk)]

/-- `Combinatorics.Grid.tileMapEdge` fixes the top edge of tile `k < i`. -/
theorem tileMapEdge_top_of_lt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : k < i) :
    tileMapEdge w i ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileTopEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileTopEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_top, ite_eq_left (Fin.lt_def.mp hk)]

/-- `Combinatorics.Grid.tileMapEdge` fixes the left edge of tile `k < i`. -/
theorem tileMapEdge_left_of_lt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : k < i) :
    tileMapEdge w i ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileLeftEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileLeftEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_left, ite_eq_left (Nat.le_of_lt hk)]

/-- `Combinatorics.Grid.tileMapEdge` fixes the right edge of tile `k < i`. -/
theorem tileMapEdge_right_of_lt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : k < i) :
    tileMapEdge w i ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileRightEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileRightEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_right, ite_eq_left (Fin.lt_def.mp hk)]

/-- `Combinatorics.Grid.tileMapEdge` fixes the bottom edge of tile `i`. -/
theorem tileMapEdge_bottom_self (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapEdge w i ⟨snakeTileBottomEdge w i, snakeTileBottomEdge_mem_edgeSet w i⟩ =
      ⟨snakeTileBottomEdge (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩,
        snakeTileBottomEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_bottom, ite_eq_left le_rfl]

/-- `Combinatorics.Grid.tileMapEdge` fixes the left edge of tile `i`. -/
theorem tileMapEdge_left_self (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapEdge w i ⟨snakeTileLeftEdge w i, snakeTileLeftEdge_mem_edgeSet w i⟩ =
      ⟨snakeTileLeftEdge (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩,
        snakeTileLeftEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_left, ite_eq_left le_rfl]

/-- `Combinatorics.Grid.tileMapEdge` maps the top edge of tile `i` to its right edge. -/
theorem tileMapEdge_top_self (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapEdge w i ⟨snakeTileTopEdge w i, snakeTileTopEdge_mem_edgeSet w i⟩ =
      ⟨snakeTileRightEdge (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩,
        snakeTileRightEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_top, ite_eq_right (lt_irrefl i.val)]

/-- `Combinatorics.Grid.tileMapEdge` maps the right edge of tile `i` to its top edge. -/
theorem tileMapEdge_right_self (w : List SnakeStep) (i : Fin (w.length + 1)) :
    tileMapEdge w i ⟨snakeTileRightEdge w i, snakeTileRightEdge_mem_edgeSet w i⟩ =
      ⟨snakeTileTopEdge (tileMapWord w i) ⟨i.val, by rw [length_tileMapWord]; exact i.isLt⟩,
        snakeTileTopEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_right, ite_eq_right (lt_irrefl i.val)]

/-- `Combinatorics.Grid.tileMapEdge` maps the bottom edge of tile `k > i` to its left edge. -/
theorem tileMapEdge_bottom_of_gt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : i < k) :
    tileMapEdge w i ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileLeftEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileLeftEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_bottom, ite_eq_right (Nat.not_le_of_gt hk)]

/-- `Combinatorics.Grid.tileMapEdge` maps the left edge of tile `k > i` to its bottom edge. -/
theorem tileMapEdge_left_of_gt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : i < k) :
    tileMapEdge w i ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileBottomEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileBottomEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_left, ite_eq_right (Nat.not_le_of_gt hk)]

/-- `Combinatorics.Grid.tileMapEdge` maps the top edge of tile `k > i` to its right edge. -/
theorem tileMapEdge_top_of_gt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : i < k) :
    tileMapEdge w i ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileRightEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileRightEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_top, ite_eq_right (Nat.not_lt_of_gt hk)]

/-- `Combinatorics.Grid.tileMapEdge` maps the right edge of tile `k > i` to its top edge. -/
theorem tileMapEdge_right_of_gt (w : List SnakeStep) {i k : Fin (w.length + 1)} (hk : i < k) :
    tileMapEdge w i ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      ⟨snakeTileTopEdge (tileMapWord w i) ⟨k.val, by rw [length_tileMapWord]; exact k.isLt⟩,
        snakeTileTopEdge_mem_edgeSet _ _⟩ := by
  apply snakeEdge_map_val_eq
  rw [tileMapEdge_map_val, tileMapEdgeSym2_right, ite_eq_right (Nat.not_lt_of_gt hk)]

private def tileMapVertexPrefixEquiv (w : List SnakeStep) :
    ∀ r : ℕ, r ≤ w.length + 1 → snakeVertices w ≃ snakeVertices (tileMapWordPrefix w r)
  | 0, _ => snakeVerticesCast (tileMapWordPrefix_zero w).symm
  | r + 1, hr =>
    have hr_lt : r < w.length + 1 := Nat.lt_of_succ_le hr
    (tileMapVertexPrefixEquiv w r (Nat.le_of_lt hr_lt)).trans
      ((tileMapVertex (tileMapWordPrefix w r)
          ⟨r, by rw [length_tileMapWordPrefix]; exact hr_lt⟩).trans
        (snakeVerticesCast (tileMapWordPrefix_succ w r hr_lt).symm))

/-- The composite vertex duality bijection
`snakeDualVertex w : snakeVertices w ≃ snakeVertices (dualWord w)` obtained by composing
`tileMapVertex` across all tiles `i = 0, 1, ..., w.length`. -/
def snakeDualVertex (w : List SnakeStep) : snakeVertices w ≃ snakeVertices (dualWord w) :=
  (tileMapVertexPrefixEquiv w (w.length + 1) le_rfl).trans
    (snakeVerticesCast (tileMapWordPrefix_full w))

private lemma ite_even_swap {α : Type*} (c : ℕ) (P : Prop) [Decidable P]
    (f : α → α) (a b a' b' : α)
    (ha : f a = if P then b' else a') (hb : f b = if P then a' else b') :
    f (if Even c then a else b) = if Even (if P then c + 1 else c) then a' else b' := by
  by_cases hP : P <;> by_cases hc : Even c
  · simp [hP, hc, ha, not_even_succ hc]
  · simp [hP, hc, hb, even_succ hc]
  · simp [hP, hc, ha]
  · simp [hP, hc, hb]

private lemma min_succ_lt (r m : ℕ) :
    min (r + 1) m = if r < m then min r m + 1 else min r m := by
  simp only [Nat.min_def]; split_ifs <;> omega

private lemma min_succ_le (r m : ℕ) :
    min (r + 1) (m + 1) = if r ≤ m then min r (m + 1) + 1 else min r (m + 1) := by
  simp only [Nat.min_def]; split_ifs <;> omega

private lemma tileMapVertexFun_step_le1 (wr : List SnakeStep) (ir kr : Fin (wr.length + 1))
    (dx dy : ℤ) (hx0 : 0 ≤ dx) (hy0 : 0 ≤ dy) (hle1 : dx + dy ≤ 1) :
    let q' := snakeTileOrigin (tileMapWord wr ir) ⟨kr.val,
      by rw [length_tileMapWord]; exact kr.isLt⟩
    tileMapVertexFun (snakeTileOrigin wr ir) ((snakeTileOrigin wr kr).1 + dx,
        (snakeTileOrigin wr kr).2 + dy) =
      if ir.val ≤ kr.val then (q'.1 + dy, q'.2 + dx) else (q'.1 + dx, q'.2 + dy) := by
  intro q'
  have hir := fst_add_snd_snakeTileOrigin wr ir
  have hkr := fst_add_snd_snakeTileOrigin wr kr
  obtain ⟨px, py, hp⟩ : ∃ px py, snakeTileOrigin wr ir = (px, py) := ⟨_, _, rfl⟩
  obtain ⟨qx, qy, hq⟩ : ∃ qx qy, snakeTileOrigin wr kr = (qx, qy) := ⟨_, _, rfl⟩
  rw [hp] at hir; rw [hq] at hkr
  by_cases hik : ir.val ≤ kr.val
  · have h1 := snakeTileOrigin_fst_mono wr (Fin.le_def.mpr hik)
    have h2 := snakeTileOrigin_snd_mono wr (Fin.le_def.mpr hik)
    have horig := snakeTileOrigin_tileMapWord_of_ge wr (i := ir) (k := kr) (Fin.le_def.mpr hik)
    change q' = reflectDiag (snakeTileOrigin wr ir) (snakeTileOrigin wr kr) at horig
    rw [ite_eq_left hik, horig]
    rw [hp, hq] at h1 h2 ⊢
    simp only [tileMapVertexFun, reflectDiag_def]
    rw [ite_eq_left ⟨by omega, by omega⟩]; apply Prod.ext <;> omega
  · have horig := snakeTileOrigin_tileMapWord_of_le wr (k := kr) (i := ir)
      (Fin.le_def.mpr (by omega))
    change q' = snakeTileOrigin wr kr at horig
    rw [ite_eq_right hik, horig, hp, hq]; simp only [tileMapVertexFun, reflectDiag_def]
    split_ifs <;> apply Prod.ext <;> omega

private lemma tileMapVertexPrefixEquiv_corners (w : List SnakeStep) (k : Fin (w.length + 1)) :
    ∀ (r : ℕ) (hr : r ≤ w.length + 1),
      ((tileMapVertexPrefixEquiv w r hr (snakeTileBL w k) : _) : ℤ × ℤ) =
        snakeTileOrigin (tileMapWordPrefix w r)
          ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩ ∧
      ((tileMapVertexPrefixEquiv w r hr (snakeTileBR w k) : _) : ℤ × ℤ) =
        (let q := snakeTileOrigin (tileMapWordPrefix w r)
          ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
         if Even (min r (k.val + 1)) then (q.1 + 1, q.2) else (q.1, q.2 + 1)) ∧
      ((tileMapVertexPrefixEquiv w r hr (snakeTileTL w k) : _) : ℤ × ℤ) =
        (let q := snakeTileOrigin (tileMapWordPrefix w r)
          ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
         if Even (min r (k.val + 1)) then (q.1, q.2 + 1) else (q.1 + 1, q.2)) ∧
      (r ≤ k.val + 1 →
        ((tileMapVertexPrefixEquiv w r hr (snakeTileTR w k) : _) : ℤ × ℤ) =
          ((snakeTileOrigin (tileMapWordPrefix w r)
            ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩).1 + 1,
           (snakeTileOrigin (tileMapWordPrefix w r)
            ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩).2 + 1)) := by
  intro r; induction r with
  | zero =>
    intro hr
    have h0 := snakeTileOrigin_congr (tileMapWordPrefix_zero w)
      ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩ k rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h0]
    · exact snakeTileBL_val w k
    · simp only [Nat.zero_min, Even.zero, ↓reduceIte]; exact snakeTileBR_val w k
    · simp only [Nat.zero_min, Even.zero, ↓reduceIte]; exact snakeTileTL_val w k
    · intro _; exact snakeTileTR_val w k
  | succ r ih =>
    intro hr; have hr_lt : r < w.length + 1 := Nat.lt_of_succ_le hr
    obtain ⟨ihBL, ihBR, ihTL, ihTR⟩ := ih (Nat.le_of_lt hr_lt)
    let wr := tileMapWordPrefix w r
    let ir : Fin (wr.length + 1) := ⟨r, by rw [length_tileMapWordPrefix]; exact hr_lt⟩
    let kr : Fin (wr.length + 1) := ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    let kr' : Fin ((tileMapWord wr ir).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact kr.isLt⟩
    let kr1 : Fin ((tileMapWordPrefix w (r + 1)).length + 1) :=
      ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    have hqeq := snakeTileOrigin_congr (tileMapWordPrefix_succ w r hr_lt).symm kr' kr1 rfl
    have hstep : ∀ v : snakeVertices w,
        ((tileMapVertexPrefixEquiv w (r + 1) hr v : _) : ℤ × ℤ) =
          tileMapVertexFun (snakeTileOrigin wr ir)
            ((tileMapVertexPrefixEquiv w r (Nat.le_of_lt hr_lt) v : _) : ℤ × ℤ) := fun _ ↦ rfl
    have hBL := tileMapVertexFun_step_le1 wr ir kr 0 0 le_rfl le_rfl (by omega)
    have hBR := tileMapVertexFun_step_le1 wr ir kr 1 0 (by omega) le_rfl (by omega)
    have hTL := tileMapVertexFun_step_le1 wr ir kr 0 1 le_rfl (by omega) (by omega)
    simp only [add_zero] at hBL hBR hTL
    change tileMapVertexFun (snakeTileOrigin wr ir) (snakeTileOrigin wr kr) = _ at hBL
    rw [hqeq] at hBL hBR hTL
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hstep]
    · rw [ihBL, hBL]; split_ifs <;> rfl
    · rw [ihBR, min_succ_le]; exact ite_even_swap _ _ _ _ _ _ _ hBR hTL
    · rw [ihTL, min_succ_le]; exact ite_even_swap _ _ _ _ _ _ _ hTL hBR
    · intro hrk1
      have hrk : ir ≤ kr := Fin.le_def.mpr (by simp [ir, kr]; omega)
      rw [ihTR (by omega)]
      have h1 := snakeTileOrigin_fst_mono wr hrk
      have h2 := snakeTileOrigin_snd_mono wr hrk
      have horig := snakeTileOrigin_tileMapWord_of_ge wr hrk
      change snakeTileOrigin (tileMapWord wr ir) kr' =
        reflectDiag (snakeTileOrigin wr ir) (snakeTileOrigin wr kr) at horig
      change tileMapVertexFun (snakeTileOrigin wr ir)
        ((snakeTileOrigin wr kr).1 + 1, (snakeTileOrigin wr kr).2 + 1) = _
      rw [← hqeq, horig]
      obtain ⟨px, py, hp⟩ : ∃ px py, snakeTileOrigin wr ir = (px, py) := ⟨_, _, rfl⟩
      obtain ⟨qx, qy, hq⟩ : ∃ qx qy, snakeTileOrigin wr kr = (qx, qy) := ⟨_, _, rfl⟩
      rw [hp, hq] at h1 h2 ⊢; simp only [tileMapVertexFun, reflectDiag_def]
      rw [ite_eq_left ⟨by omega, by omega⟩]; apply Prod.ext <;> omega

/-- `Combinatorics.Grid.snakeDualVertex` maps the bottom-left corner of tile `k` to the
bottom-left corner of tile `k` in `dualWord w`. -/
@[simp] theorem snakeDualVertex_BL (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeDualVertex w (snakeTileBL w k) =
      snakeTileBL (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ := by
  apply Subtype.ext; rw [snakeTileBL_val]
  exact (tileMapVertexPrefixEquiv_corners w k (w.length + 1) le_rfl).1.trans
    (snakeTileOrigin_congr (tileMapWordPrefix_full w) _ _ rfl)

/-- `Combinatorics.Grid.snakeDualVertex` maps the bottom-right corner of tile `k` to `TL` when
`k` is even and to `BR` when `k` is odd. -/
@[simp] theorem snakeDualVertex_BR (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeDualVertex w (snakeTileBR w k) =
      if Even k.val then snakeTileTL (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
      else snakeTileBR (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ := by
  apply Subtype.ext
  have h0 := snakeTileOrigin_congr (tileMapWordPrefix_full w)
    ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ rfl
  change ((tileMapVertexPrefixEquiv w (w.length + 1) le_rfl (snakeTileBR w k) : _) : ℤ × ℤ) = _
  rw [(tileMapVertexPrefixEquiv_corners w k (w.length + 1) le_rfl).2.1]
  dsimp only; rw [Nat.min_eq_right k.isLt, h0]; by_cases hev : Even k.val
  · rw [ite_eq_right (not_even_succ hev), ite_eq_left hev, snakeTileTL_val]
  · rw [ite_eq_left (even_succ hev), ite_eq_right hev, snakeTileBR_val]

/-- `Combinatorics.Grid.snakeDualVertex` maps the top-left corner of tile `k` to `BR` when
`k` is even and to `TL` when `k` is odd. -/
@[simp] theorem snakeDualVertex_TL (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeDualVertex w (snakeTileTL w k) =
      if Even k.val then snakeTileBR (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
      else snakeTileTL (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ := by
  apply Subtype.ext
  have h0 := snakeTileOrigin_congr (tileMapWordPrefix_full w)
    ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ rfl
  change ((tileMapVertexPrefixEquiv w (w.length + 1) le_rfl (snakeTileTL w k) : _) : ℤ × ℤ) = _
  rw [(tileMapVertexPrefixEquiv_corners w k (w.length + 1) le_rfl).2.2.1]
  dsimp only; rw [Nat.min_eq_right k.isLt, h0]; by_cases hev : Even k.val
  · rw [ite_eq_right (not_even_succ hev), ite_eq_left hev, snakeTileBR_val]
  · rw [ite_eq_left (even_succ hev), ite_eq_right hev, snakeTileTL_val]

/-- `Combinatorics.Grid.snakeDualVertex` maps the top-right corner of the last tile to the
top-right corner of the last tile in `dualWord w`. -/
@[simp] theorem snakeDualVertex_TR_last (w : List SnakeStep) :
    snakeDualVertex w (snakeTileTR w (Fin.last w.length)) =
      snakeTileTR (dualWord w)
        ⟨(Fin.last w.length).val, by rw [length_dualWord]; exact (Fin.last w.length).isLt⟩ := by
  apply Subtype.ext
  have h0 := snakeTileOrigin_congr (tileMapWordPrefix_full w)
    ⟨(Fin.last w.length).val, by rw [length_tileMapWordPrefix]; exact (Fin.last w.length).isLt⟩
    ⟨(Fin.last w.length).val, by rw [length_dualWord]; exact (Fin.last w.length).isLt⟩ rfl
  change ((tileMapVertexPrefixEquiv w (w.length + 1) le_rfl
    (snakeTileTR w (Fin.last w.length)) : _) : ℤ × ℤ) = _
  rw [(tileMapVertexPrefixEquiv_corners w (Fin.last w.length) (w.length +
    1) le_rfl).2.2.2 (by simp),
    h0, snakeTileTR_val]

private lemma snakeVertices_cases (w : List SnakeStep) (v : snakeVertices w) :
    (∃ k : Fin (w.length + 1), v = snakeTileBL w k) ∨
    (∃ k : Fin (w.length + 1), v = snakeTileBR w k) ∨
    (∃ k : Fin (w.length + 1), v = snakeTileTL w k) ∨
    v = snakeTileTR w (Fin.last w.length) := by
  obtain ⟨k, hk⟩ := mem_snakeVertices.mp v.2; rw [mem_unitSquareVertices] at hk
  rcases hk with h | h | h | h
  · exact Or.inl ⟨k, Subtype.ext (h.trans (snakeTileBL_val w k).symm)⟩
  · exact Or.inr (Or.inl ⟨k, Subtype.ext (h.trans (snakeTileBR_val w k).symm)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, Subtype.ext (h.trans (snakeTileTL_val w k).symm)⟩))
  · by_cases hlast : k.val = w.length
    · have hk' : k = Fin.last w.length := Fin.ext hlast; subst hk'
      exact Or.inr (Or.inr (Or.inr (Subtype.ext (h.trans (snakeTileTR_val w _).symm))))
    · let k' : Fin w.length := ⟨k.val, by have := k.isLt; omega⟩
      have hsucc : snakeTileOrigin w k'.succ = snakeTileOrigin w k + (w[k.val]).vec := by
        rw [snakeTileOrigin_succ]; rfl
      cases hstep : w[k.val] with
      | right =>
        refine Or.inr (Or.inr (Or.inl ⟨k'.succ, Subtype.ext ?_⟩))
        rw [h, snakeTileTL_val, hsucc, hstep, SnakeStep.vec_right]; apply Prod.ext <;> simp
      | up =>
        refine Or.inr (Or.inl ⟨k'.succ, Subtype.ext ?_⟩)
        rw [h, snakeTileBR_val, hsucc, hstep, SnakeStep.vec_up]; apply Prod.ext <;> simp

/-- Applying `Combinatorics.Grid.snakeDualVertex` twice recovers the original lattice vertex. -/
@[simp] theorem snakeDualVertex_snakeDualVertex_val (w : List SnakeStep) (v : snakeVertices w) :
    (snakeDualVertex (dualWord w) (snakeDualVertex w v) : ℤ × ℤ) = (v : ℤ × ℤ) := by
  rcases snakeVertices_cases w v with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [snakeDualVertex_BL, snakeDualVertex_BL, snakeTileBL_val, snakeTileBL_val]
    exact snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl
  · rw [snakeDualVertex_BR]; by_cases hev : Even k.val
    · rw [ite_eq_left hev, snakeDualVertex_TL, ite_eq_left hev, snakeTileBR_val, snakeTileBR_val,
        snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl]
    · rw [ite_eq_right hev, snakeDualVertex_BR, ite_eq_right hev, snakeTileBR_val, snakeTileBR_val,
        snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl]
  · rw [snakeDualVertex_TL]; by_cases hev : Even k.val
    · rw [ite_eq_left hev, snakeDualVertex_BR, ite_eq_left hev, snakeTileTL_val, snakeTileTL_val,
        snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl]
    · rw [ite_eq_right hev, snakeDualVertex_TL, ite_eq_right hev, snakeTileTL_val, snakeTileTL_val,
        snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl]
  · rw [snakeDualVertex_TR_last]
    have hlast : (⟨(Fin.last w.length).val,
        by rw [length_dualWord]; exact (Fin.last w.length).isLt⟩ :
        Fin ((dualWord w).length + 1)) = Fin.last (dualWord w).length := Fin.ext (by simp)
    rw [hlast, snakeDualVertex_TR_last, snakeTileTR_val, snakeTileTR_val,
      snakeTileOrigin_congr (dualWord_dualWord w) _ (Fin.last w.length) (by simp)]

/-- `(snakeDualVertex w).symm` agrees with `snakeDualVertex (dualWord w)` on coordinates. -/
theorem snakeDualVertex_symm_eq (w : List SnakeStep) (v : snakeVertices (dualWord w)) :
    ((snakeDualVertex w).symm v : ℤ × ℤ) = (snakeDualVertex (dualWord w) v : ℤ × ℤ) := by
  obtain ⟨u, rfl⟩ := (snakeDualVertex w).surjective v
  rw [(snakeDualVertex w).symm_apply_apply u, snakeDualVertex_snakeDualVertex_val]

private def tileMapEdgePrefixEquiv (w : List SnakeStep) :
    ∀ r : ℕ, r ≤ w.length + 1 →
      (snakeGraph w).edgeSet ≃ (snakeGraph (tileMapWordPrefix w r)).edgeSet
  | 0, _ => snakeEdgeCast (tileMapWordPrefix_zero w).symm
  | r + 1, hr =>
    have hr_lt : r < w.length + 1 := Nat.lt_of_succ_le hr
    (tileMapEdgePrefixEquiv w r (Nat.le_of_lt hr_lt)).trans
      ((tileMapEdge (tileMapWordPrefix w r)
          ⟨r, by rw [length_tileMapWordPrefix]; exact hr_lt⟩).trans
        (snakeEdgeCast (tileMapWordPrefix_succ w r hr_lt).symm))

/-- The composite edge duality bijection
`snakeDualEdge w : (snakeGraph w).edgeSet ≃ (snakeGraph (dualWord w)).edgeSet`
obtained by composing `tileMapEdge` across all tiles `i = 0, 1, ..., w.length`. -/
def snakeDualEdge (w : List SnakeStep) :
    (snakeGraph w).edgeSet ≃ (snakeGraph (dualWord w)).edgeSet :=
  (tileMapEdgePrefixEquiv w (w.length + 1) le_rfl).trans
    (snakeEdgeCast (tileMapWordPrefix_full w))

private lemma tileMapEdgePrefixEquiv_tile (w : List SnakeStep) (k : Fin (w.length + 1)) :
    ∀ (r : ℕ) (hr : r ≤ w.length + 1),
      let kr : Fin ((tileMapWordPrefix w r).length + 1) :=
        ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
      ((tileMapEdgePrefixEquiv w r hr
          ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ : _) :
          Sym2 (snakeVertices (tileMapWordPrefix w r))).map Subtype.val =
        (if Even (min r k.val) then (snakeTileBottomEdge _ kr).map Subtype.val
         else (snakeTileLeftEdge _ kr).map Subtype.val) ∧
      ((tileMapEdgePrefixEquiv w r hr
          ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ : _) :
          Sym2 (snakeVertices (tileMapWordPrefix w r))).map Subtype.val =
        (if Even (min r k.val) then (snakeTileLeftEdge _ kr).map Subtype.val
         else (snakeTileBottomEdge _ kr).map Subtype.val) ∧
      ((tileMapEdgePrefixEquiv w r hr
          ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ : _) :
          Sym2 (snakeVertices (tileMapWordPrefix w r))).map Subtype.val =
        (if Even (min r (k.val + 1)) then (snakeTileTopEdge _ kr).map Subtype.val
         else (snakeTileRightEdge _ kr).map Subtype.val) ∧
      ((tileMapEdgePrefixEquiv w r hr
          ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ : _) :
          Sym2 (snakeVertices (tileMapWordPrefix w r))).map Subtype.val =
        (if Even (min r (k.val + 1)) then (snakeTileRightEdge _ kr).map Subtype.val
         else (snakeTileTopEdge _ kr).map Subtype.val) := by
  intro r; induction r with
  | zero =>
    intro hr
    have h0 := snakeTileOrigin_congr (tileMapWordPrefix_zero w)
      ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩ k rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [tileMapEdgePrefixEquiv] <;>
      rw [snakeEdgeCast_map_val, Nat.zero_min] <;> simp only [Even.zero, ↓reduceIte]
    · rw [snakeTileBottomEdge_map_val, snakeTileBottomEdge_map_val, h0]
    · rw [snakeTileLeftEdge_map_val, snakeTileLeftEdge_map_val, h0]
    · rw [snakeTileTopEdge_map_val, snakeTileTopEdge_map_val, h0]
    · rw [snakeTileRightEdge_map_val, snakeTileRightEdge_map_val, h0]
  | succ r ih =>
    intro hr; have hr_lt : r < w.length + 1 := Nat.lt_of_succ_le hr
    obtain ⟨ihB, ihL, ihT, ihR⟩ := ih (Nat.le_of_lt hr_lt)
    let wr := tileMapWordPrefix w r
    let ir : Fin (wr.length + 1) := ⟨r, by rw [length_tileMapWordPrefix]; exact hr_lt⟩
    let kr : Fin (wr.length + 1) := ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    let kr' : Fin ((tileMapWord wr ir).length + 1) :=
      ⟨k.val, by rw [length_tileMapWord]; exact kr.isLt⟩
    let kr1 : Fin ((tileMapWordPrefix w (r + 1)).length + 1) :=
      ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩
    have hqeq := snakeTileOrigin_congr (tileMapWordPrefix_succ w r hr_lt).symm kr' kr1 rfl
    have hstep_val : ∀ e : (snakeGraph w).edgeSet,
        ((tileMapEdgePrefixEquiv w (r + 1) hr e : _) :
          Sym2 (snakeVertices (tileMapWordPrefix w (r + 1)))).map Subtype.val =
          tileMapEdgeSym2 (snakeTileOrigin wr ir) r
            (((tileMapEdgePrefixEquiv w r (Nat.le_of_lt hr_lt) e : _) :
              Sym2 (snakeVertices wr)).map Subtype.val) := fun e ↦ by
      dsimp only [tileMapEdgePrefixEquiv, Equiv.trans_apply]
      rw [snakeEdgeCast_map_val, tileMapEdge_map_val]
    have hB : tileMapEdgeSym2 (snakeTileOrigin wr ir) r
        ((snakeTileBottomEdge wr kr).map Subtype.val) =
        if r < k.val then (snakeTileLeftEdge _ kr1).map Subtype.val
        else (snakeTileBottomEdge _ kr1).map Subtype.val := by
      rw [tileMapEdgeSym2_bottom]; by_cases hrk : r < k.val
      · rw [ite_eq_right (by change ¬ (k.val ≤ r); omega), ite_eq_left hrk,
          snakeTileLeftEdge_map_val, snakeTileLeftEdge_map_val, hqeq]
      · rw [ite_eq_left (by change k.val ≤ r; omega), ite_eq_right hrk,
          snakeTileBottomEdge_map_val, snakeTileBottomEdge_map_val, hqeq]
    have hL : tileMapEdgeSym2 (snakeTileOrigin wr ir) r
        ((snakeTileLeftEdge wr kr).map Subtype.val) =
        if r < k.val then (snakeTileBottomEdge _ kr1).map Subtype.val
        else (snakeTileLeftEdge _ kr1).map Subtype.val := by
      rw [tileMapEdgeSym2_left]; by_cases hrk : r < k.val
      · rw [ite_eq_right (by change ¬ (k.val ≤ r); omega), ite_eq_left hrk,
          snakeTileBottomEdge_map_val, snakeTileBottomEdge_map_val, hqeq]
      · rw [ite_eq_left (by change k.val ≤ r; omega), ite_eq_right hrk,
          snakeTileLeftEdge_map_val, snakeTileLeftEdge_map_val, hqeq]
    have hT : tileMapEdgeSym2 (snakeTileOrigin wr ir) r
        ((snakeTileTopEdge wr kr).map Subtype.val) =
        if r ≤ k.val then (snakeTileRightEdge _ kr1).map Subtype.val
        else (snakeTileTopEdge _ kr1).map Subtype.val := by
      rw [tileMapEdgeSym2_top]; by_cases hrk : r ≤ k.val
      · rw [ite_eq_right (by change ¬ (k.val < r); omega), ite_eq_left hrk,
          snakeTileRightEdge_map_val, snakeTileRightEdge_map_val, hqeq]
      · rw [ite_eq_left (by change k.val < r; omega), ite_eq_right hrk,
          snakeTileTopEdge_map_val, snakeTileTopEdge_map_val, hqeq]
    have hR : tileMapEdgeSym2 (snakeTileOrigin wr ir) r
        ((snakeTileRightEdge wr kr).map Subtype.val) =
        if r ≤ k.val then (snakeTileTopEdge _ kr1).map Subtype.val
        else (snakeTileRightEdge _ kr1).map Subtype.val := by
      rw [tileMapEdgeSym2_right]; by_cases hrk : r ≤ k.val
      · rw [ite_eq_right (by change ¬ (k.val < r); omega), ite_eq_left hrk,
          snakeTileTopEdge_map_val, snakeTileTopEdge_map_val, hqeq]
      · rw [ite_eq_left (by change k.val < r; omega), ite_eq_right hrk,
          snakeTileRightEdge_map_val, snakeTileRightEdge_map_val, hqeq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hstep_val]
    · rw [ihB, min_succ_lt]; exact ite_even_swap _ _ _ _ _ _ _ hB hL
    · rw [ihL, min_succ_lt]; exact ite_even_swap _ _ _ _ _ _ _ hL hB
    · rw [ihT, min_succ_le]; exact ite_even_swap _ _ _ _ _ _ _ hT hR
    · rw [ihR, min_succ_le]; exact ite_even_swap _ _ _ _ _ _ _ hR hT

private lemma snakeTileOrigin_prefix_full (w : List SnakeStep) (k : Fin (w.length + 1)) :
    snakeTileOrigin (tileMapWordPrefix w (w.length + 1))
        ⟨k.val, by rw [length_tileMapWordPrefix]; exact k.isLt⟩ =
      snakeTileOrigin (dualWord w) ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩ :=
  snakeTileOrigin_congr (tileMapWordPrefix_full w) _ _ rfl

/-- Closed-form action of `Combinatorics.Grid.snakeDualEdge` on the bottom edge of tile `k`:
maps to the bottom edge of tile `k` in `dualWord w` if `k` is even, and to its left edge if `k` is
odd. -/
theorem snakeDualEdge_bottom (w : List SnakeStep) (k : Fin (w.length + 1)) :
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    snakeDualEdge w ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ =
      if Even k.val then ⟨snakeTileBottomEdge (dualWord w) k', snakeTileBottomEdge_mem_edgeSet _ k'⟩
      else ⟨snakeTileLeftEdge (dualWord w) k', snakeTileLeftEdge_mem_edgeSet _ k'⟩ := by
  intro k'; apply snakeEdge_map_val_eq; dsimp only [snakeDualEdge, Equiv.trans_apply]
  rw [snakeEdgeCast_map_val, (tileMapEdgePrefixEquiv_tile w k (w.length + 1) le_rfl).1,
    Nat.min_eq_right (Nat.le_of_lt k.isLt)]
  split_ifs <;> simp only [snakeTileBottomEdge_map_val, snakeTileLeftEdge_map_val,
    snakeTileOrigin_prefix_full, k']

/-- Closed-form action of `Combinatorics.Grid.snakeDualEdge` on the left edge of tile `k`:
maps to the left edge of tile `k` in `dualWord w` if `k` is even, and to its bottom edge if `k` is
odd. -/
theorem snakeDualEdge_left (w : List SnakeStep) (k : Fin (w.length + 1)) :
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    snakeDualEdge w ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ =
      if Even k.val then ⟨snakeTileLeftEdge (dualWord w) k', snakeTileLeftEdge_mem_edgeSet _ k'⟩
      else ⟨snakeTileBottomEdge (dualWord w) k', snakeTileBottomEdge_mem_edgeSet _ k'⟩ := by
  intro k'; apply snakeEdge_map_val_eq; dsimp only [snakeDualEdge, Equiv.trans_apply]
  rw [snakeEdgeCast_map_val, (tileMapEdgePrefixEquiv_tile w k (w.length + 1) le_rfl).2.1,
    Nat.min_eq_right (Nat.le_of_lt k.isLt)]
  split_ifs <;> simp only [snakeTileBottomEdge_map_val, snakeTileLeftEdge_map_val,
    snakeTileOrigin_prefix_full, k']

/-- Closed-form action of `Combinatorics.Grid.snakeDualEdge` on the top edge of tile `k`:
maps to the right edge of tile `k` in `dualWord w` if `k` is even, and to its top edge if `k` is
odd. -/
theorem snakeDualEdge_top (w : List SnakeStep) (k : Fin (w.length + 1)) :
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    snakeDualEdge w ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ =
      if Even k.val then ⟨snakeTileRightEdge (dualWord w) k', snakeTileRightEdge_mem_edgeSet _ k'⟩
      else ⟨snakeTileTopEdge (dualWord w) k', snakeTileTopEdge_mem_edgeSet _ k'⟩ := by
  intro k'; apply snakeEdge_map_val_eq; dsimp only [snakeDualEdge, Equiv.trans_apply]
  rw [snakeEdgeCast_map_val, (tileMapEdgePrefixEquiv_tile w k (w.length + 1) le_rfl).2.2.1,
    Nat.min_eq_right k.isLt]
  by_cases hev : Even k.val
  · rw [ite_eq_right (not_even_succ hev), ite_eq_left hev]
    simp only [snakeTileRightEdge_map_val, snakeTileOrigin_prefix_full, k']
  · rw [ite_eq_left (even_succ hev), ite_eq_right hev]
    simp only [snakeTileTopEdge_map_val, snakeTileOrigin_prefix_full, k']

/-- Closed-form action of `Combinatorics.Grid.snakeDualEdge` on the right edge of tile `k`:
maps to the top edge of tile `k` in `dualWord w` if `k` is even, and to its right edge if `k` is
odd. -/
theorem snakeDualEdge_right (w : List SnakeStep) (k : Fin (w.length + 1)) :
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    snakeDualEdge w ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ =
      if Even k.val then ⟨snakeTileTopEdge (dualWord w) k', snakeTileTopEdge_mem_edgeSet _ k'⟩
      else ⟨snakeTileRightEdge (dualWord w) k', snakeTileRightEdge_mem_edgeSet _ k'⟩ := by
  intro k'; apply snakeEdge_map_val_eq; dsimp only [snakeDualEdge, Equiv.trans_apply]
  rw [snakeEdgeCast_map_val, (tileMapEdgePrefixEquiv_tile w k (w.length + 1) le_rfl).2.2.2,
    Nat.min_eq_right k.isLt]
  by_cases hev : Even k.val
  · rw [ite_eq_right (not_even_succ hev), ite_eq_left hev]
    simp only [snakeTileTopEdge_map_val, snakeTileOrigin_prefix_full, k']
  · rw [ite_eq_left (even_succ hev), ite_eq_right hev]
    simp only [snakeTileRightEdge_map_val, snakeTileOrigin_prefix_full, k']

/-- Applying `Combinatorics.Grid.snakeDualEdge` twice recovers the original edge. -/
@[simp] theorem snakeDualEdge_snakeDualEdge (w : List SnakeStep) (e : (snakeGraph w).edgeSet) :
    ((snakeDualEdge (dualWord w) (snakeDualEdge w e) :
        (snakeGraph (dualWord (dualWord w))).edgeSet) :
      Sym2 (snakeVertices (dualWord (dualWord w)))).map Subtype.val =
      (e : Sym2 (snakeVertices w)).map Subtype.val := by
  rcases e with ⟨x, hx⟩; induction x using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, snakeGraph_adj_iff_exists_tile] at hx
    have h0 : ∀ k : Fin (w.length + 1),
        snakeTileOrigin (dualWord (dualWord w))
          ⟨k.val, by rw [length_dualWord, length_dualWord]; exact k.isLt⟩ =
          snakeTileOrigin w k :=
      fun k ↦ snakeTileOrigin_congr (dualWord_dualWord w) _ k rfl
    obtain ⟨k, h | h | h | h⟩ := hx
    · rw [show (⟨s(u, v), hx⟩ : (snakeGraph w).edgeSet) =
          ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩ from Subtype.ext h,
        snakeDualEdge_bottom]
      by_cases hev : Even k.val <;>
        simp only [hev, ↓reduceIte, snakeDualEdge_bottom, snakeDualEdge_left,
          snakeTileBottomEdge_map_val, h0 k]
    · rw [show (⟨s(u, v), hx⟩ : (snakeGraph w).edgeSet) =
          ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩ from Subtype.ext h,
        snakeDualEdge_top]
      by_cases hev : Even k.val <;>
        simp only [hev, ↓reduceIte, snakeDualEdge_right, snakeDualEdge_top,
          snakeTileTopEdge_map_val, h0 k]
    · rw [show (⟨s(u, v), hx⟩ : (snakeGraph w).edgeSet) =
          ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩ from Subtype.ext h,
        snakeDualEdge_left]
      by_cases hev : Even k.val <;>
        simp only [hev, ↓reduceIte, snakeDualEdge_left, snakeDualEdge_bottom,
          snakeTileLeftEdge_map_val, h0 k]
    · rw [show (⟨s(u, v), hx⟩ : (snakeGraph w).edgeSet) =
          ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩ from Subtype.ext h,
        snakeDualEdge_right]
      by_cases hev : Even k.val <;>
        simp only [hev, ↓reduceIte, snakeDualEdge_top, snakeDualEdge_right,
          snakeTileRightEdge_map_val, h0 k]

/-- `(snakeDualEdge w).symm` agrees with `snakeDualEdge (dualWord w)` on lattice edge
coordinates. -/
theorem snakeDualEdge_symm_eq (w : List SnakeStep) (e : (snakeGraph (dualWord w)).edgeSet) :
    (((snakeDualEdge w).symm e : (snakeGraph w).edgeSet) :
      Sym2 (snakeVertices w)).map Subtype.val =
      ((snakeDualEdge (dualWord w) e :
        (snakeGraph (dualWord (dualWord w))).edgeSet) :
        Sym2 (snakeVertices (dualWord (dualWord w)))).map Subtype.val := by
  obtain ⟨e₀, rfl⟩ := (snakeDualEdge w).surjective e
  rw [(snakeDualEdge w).symm_apply_apply e₀, snakeDualEdge_snakeDualEdge]

/-- Closed-form action of `(snakeDualEdge w).symm` on the bottom edge of tile `k` in
`dualWord w`. -/
theorem snakeDualEdge_symm_bottom (w : List SnakeStep) (k : Fin ((dualWord w).length + 1)) :
    let k₀ : Fin (w.length + 1) := ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
    (snakeDualEdge w).symm ⟨snakeTileBottomEdge (dualWord w) k,
        snakeTileBottomEdge_mem_edgeSet _ k⟩ =
      if Even k.val then ⟨snakeTileBottomEdge w k₀, snakeTileBottomEdge_mem_edgeSet w k₀⟩
      else ⟨snakeTileLeftEdge w k₀, snakeTileLeftEdge_mem_edgeSet w k₀⟩ := by
  intro k₀; rw [(snakeDualEdge w).symm_apply_eq]; by_cases hev : Even k.val
  · rw [ite_eq_left hev, snakeDualEdge_bottom, ite_eq_left hev]
  · rw [ite_eq_right hev, snakeDualEdge_left, ite_eq_right hev]

/-- Closed-form action of `(snakeDualEdge w).symm` on the left edge of tile `k` in `dualWord w`. -/
theorem snakeDualEdge_symm_left (w : List SnakeStep) (k : Fin ((dualWord w).length + 1)) :
    let k₀ : Fin (w.length + 1) := ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
    (snakeDualEdge w).symm ⟨snakeTileLeftEdge (dualWord w) k,
        snakeTileLeftEdge_mem_edgeSet _ k⟩ =
      if Even k.val then ⟨snakeTileLeftEdge w k₀, snakeTileLeftEdge_mem_edgeSet w k₀⟩
      else ⟨snakeTileBottomEdge w k₀, snakeTileBottomEdge_mem_edgeSet w k₀⟩ := by
  intro k₀; rw [(snakeDualEdge w).symm_apply_eq]; by_cases hev : Even k.val
  · rw [ite_eq_left hev, snakeDualEdge_left, ite_eq_left hev]
  · rw [ite_eq_right hev, snakeDualEdge_bottom, ite_eq_right hev]

/-- Closed-form action of `(snakeDualEdge w).symm` on the top edge of tile `k` in `dualWord w`. -/
theorem snakeDualEdge_symm_top (w : List SnakeStep) (k : Fin ((dualWord w).length + 1)) :
    let k₀ : Fin (w.length + 1) := ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
    (snakeDualEdge w).symm ⟨snakeTileTopEdge (dualWord w) k,
        snakeTileTopEdge_mem_edgeSet _ k⟩ =
      if Even k.val then ⟨snakeTileRightEdge w k₀, snakeTileRightEdge_mem_edgeSet w k₀⟩
      else ⟨snakeTileTopEdge w k₀, snakeTileTopEdge_mem_edgeSet w k₀⟩ := by
  intro k₀; rw [(snakeDualEdge w).symm_apply_eq]; by_cases hev : Even k.val
  · rw [ite_eq_left hev, snakeDualEdge_right, ite_eq_left hev]
  · rw [ite_eq_right hev, snakeDualEdge_top, ite_eq_right hev]

/-- Closed-form action of `(snakeDualEdge w).symm` on the right edge of tile `k` in
`dualWord w`. -/
theorem snakeDualEdge_symm_right (w : List SnakeStep) (k : Fin ((dualWord w).length + 1)) :
    let k₀ : Fin (w.length + 1) := ⟨k.val, by rw [← length_dualWord w]; exact k.isLt⟩
    (snakeDualEdge w).symm ⟨snakeTileRightEdge (dualWord w) k,
        snakeTileRightEdge_mem_edgeSet _ k⟩ =
      if Even k.val then ⟨snakeTileTopEdge w k₀, snakeTileTopEdge_mem_edgeSet w k₀⟩
      else ⟨snakeTileRightEdge w k₀, snakeTileRightEdge_mem_edgeSet w k₀⟩ := by
  intro k₀; rw [(snakeDualEdge w).symm_apply_eq]; by_cases hev : Even k.val
  · rw [ite_eq_left hev, snakeDualEdge_top, ite_eq_left hev]
  · rw [ite_eq_right hev, snakeDualEdge_right, ite_eq_right hev]

/-- Alternating bipartite face-twist correspondence under `snakeDualEdge`: for every tile `k`, the
two edges decreased by a `false`-oriented bipartite face twist at tile `k` (`{B, T}` when `k` is
even, `{L, R}` when `k` is odd) map to `(B', R')` on tile `k` of `dualWord w`, and the two
increased edges (`{L, R}` when `k` is even, `{B, T}` when `k` is odd) map to `(L', T')` on tile
`k` of `dualWord w`. -/
theorem snakeDualEdge_bipartiteTwist_correspondence (w : List SnakeStep)
    (k : Fin (w.length + 1)) :
    let k' : Fin ((dualWord w).length + 1) := ⟨k.val, by rw [length_dualWord]; exact k.isLt⟩
    let eB : (snakeGraph w).edgeSet :=
      ⟨snakeTileBottomEdge w k, snakeTileBottomEdge_mem_edgeSet w k⟩
    let eT : (snakeGraph w).edgeSet := ⟨snakeTileTopEdge w k, snakeTileTopEdge_mem_edgeSet w k⟩
    let eL : (snakeGraph w).edgeSet := ⟨snakeTileLeftEdge w k, snakeTileLeftEdge_mem_edgeSet w k⟩
    let eR : (snakeGraph w).edgeSet := ⟨snakeTileRightEdge w k, snakeTileRightEdge_mem_edgeSet w k⟩
    let eB' : (snakeGraph (dualWord w)).edgeSet :=
      ⟨snakeTileBottomEdge (dualWord w) k', snakeTileBottomEdge_mem_edgeSet _ k'⟩
    let eT' : (snakeGraph (dualWord w)).edgeSet :=
      ⟨snakeTileTopEdge (dualWord w) k', snakeTileTopEdge_mem_edgeSet _ k'⟩
    let eL' : (snakeGraph (dualWord w)).edgeSet :=
      ⟨snakeTileLeftEdge (dualWord w) k', snakeTileLeftEdge_mem_edgeSet _ k'⟩
    let eR' : (snakeGraph (dualWord w)).edgeSet :=
      ⟨snakeTileRightEdge (dualWord w) k', snakeTileRightEdge_mem_edgeSet _ k'⟩
    let decPair := if xor false (decide (Odd k.val)) then (eL, eR) else (eB, eT)
    let incPair := if xor false (decide (Odd k.val)) then (eB, eT) else (eL, eR)
    (snakeDualEdge w decPair.1 = eB' ∧ snakeDualEdge w decPair.2 = eR') ∧
    (snakeDualEdge w incPair.1 = eL' ∧ snakeDualEdge w incPair.2 = eT') := by
  intro k' eB eT eL eR eB' eT' eL' eR' decPair incPair
  by_cases hev : Even k.val
  · have hnotOdd : ¬ Odd k.val := Nat.not_odd_iff_even.mpr hev
    simp only [decPair, incPair, Bool.false_xor, decide_eq_true_eq, hnotOdd, ↓reduceIte]
    exact ⟨⟨by rw [snakeDualEdge_bottom, ite_eq_left hev],
            by rw [snakeDualEdge_top, ite_eq_left hev]⟩,
           ⟨by rw [snakeDualEdge_left, ite_eq_left hev],
            by rw [snakeDualEdge_right, ite_eq_left hev]⟩⟩
  · have hodd : Odd k.val := Nat.not_even_iff_odd.mp hev
    simp only [decPair, incPair, Bool.false_xor, decide_eq_true_eq, hodd, ↓reduceIte]
    exact ⟨⟨by rw [snakeDualEdge_left, ite_eq_right hev],
            by rw [snakeDualEdge_right, ite_eq_right hev]⟩,
           ⟨by rw [snakeDualEdge_bottom, ite_eq_right hev],
            by rw [snakeDualEdge_top, ite_eq_right hev]⟩⟩

end TileMaps

section ConcreteWitnesses

/-- Concrete $1$-tile square witness (`w = []`): `snakeDualVertex []` fixes `(0, 0)` and `(1, 1)`
while swapping `(0, 1)` and `(1, 0)`, and `snakeDualEdge []` sends vertical `{L, R}` to
`{L, T}` and horizontal `{B, T}` to `{B, R}`. -/
theorem snakeDual_oneTile_witness :
    dualWord [] = [] ∧
    (snakeDualVertex [] (snakeTileBL [] 0) : ℤ × ℤ) = (0, 0) ∧
    (snakeDualVertex [] (snakeTileBR [] 0) : ℤ × ℤ) = (0, 1) ∧
    (snakeDualVertex [] (snakeTileTL [] 0) : ℤ × ℤ) = (1, 0) ∧
    (snakeDualVertex [] (snakeTileTR [] 0) : ℤ × ℤ) = (1, 1) ∧
    snakeDualEdge [] ⟨snakeTileBottomEdge [] 0, snakeTileBottomEdge_mem_edgeSet [] 0⟩ =
      ⟨snakeTileBottomEdge (dualWord []) 0, snakeTileBottomEdge_mem_edgeSet _ 0⟩ ∧
    snakeDualEdge [] ⟨snakeTileTopEdge [] 0, snakeTileTopEdge_mem_edgeSet [] 0⟩ =
      ⟨snakeTileRightEdge (dualWord []) 0, snakeTileRightEdge_mem_edgeSet _ 0⟩ ∧
    snakeDualEdge [] ⟨snakeTileLeftEdge [] 0, snakeTileLeftEdge_mem_edgeSet [] 0⟩ =
      ⟨snakeTileLeftEdge (dualWord []) 0, snakeTileLeftEdge_mem_edgeSet _ 0⟩ ∧
    snakeDualEdge [] ⟨snakeTileRightEdge [] 0, snakeTileRightEdge_mem_edgeSet [] 0⟩ =
      ⟨snakeTileTopEdge (dualWord []) 0, snakeTileTopEdge_mem_edgeSet _ 0⟩ := by
  have h0 : (⟨(0 : Fin (([] : List SnakeStep).length + 1)).val,
      by rw [length_dualWord]; exact (0 : Fin 1).isLt⟩ :
      Fin ((dualWord []).length + 1)) = 0 := Fin.ext rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [snakeDualVertex_BL, snakeTileBL_val, h0, snakeTileOrigin_zero]
  · rw [snakeDualVertex_BR, ite_eq_left (by simp : Even (0 : Fin 1).val), snakeTileTL_val,
      h0, snakeTileOrigin_zero]; rfl
  · rw [snakeDualVertex_TL, ite_eq_left (by simp : Even (0 : Fin 1).val), snakeTileBR_val,
      h0, snakeTileOrigin_zero]; rfl
  · change (snakeDualVertex [] (snakeTileTR [] (Fin.last ([] : List SnakeStep).length)) : ℤ × ℤ) =
      (1, 1)
    rw [snakeDualVertex_TR_last, snakeTileTR_val,
      show (⟨(Fin.last ([] : List SnakeStep).length).val, _⟩ : Fin ((dualWord []).length + 1)) =
        0 from Fin.ext rfl, snakeTileOrigin_zero]; rfl
  · rw [snakeDualEdge_bottom, ite_eq_left (by simp : Even (0 : Fin 1).val)]; congr 1
  · rw [snakeDualEdge_top, ite_eq_left (by simp : Even (0 : Fin 1).val)]; congr 1
  · rw [snakeDualEdge_left, ite_eq_left (by simp : Even (0 : Fin 1).val)]; congr 1
  · rw [snakeDualEdge_right, ite_eq_left (by simp : Even (0 : Fin 1).val)]; congr 1

/-- Concrete $3$-tile straight-to-zigzag tile-map witness for `w = [.right, .right]`:
`dualWord w = [.up, .right]`, matching `straightSnakeWord 2` and `zigzagSnakeWord 2`, and
`snakeDualEdge` fixes the bottom edge of tile `0` while swapping the bottom edge of tile `1` to
the left edge of tile `1`. -/
theorem snakeDual_threeTile_tileMap_witness :
    let w : List SnakeStep := [.right, .right]
    dualWord w = [.up, .right] ∧
    dualWord (straightSnakeWord 2) = zigzagSnakeWord 2 ∧
    snakeDualEdge w ⟨snakeTileBottomEdge w 0, snakeTileBottomEdge_mem_edgeSet w 0⟩ =
      ⟨snakeTileBottomEdge (dualWord w) 0, snakeTileBottomEdge_mem_edgeSet _ 0⟩ ∧
    snakeDualEdge w ⟨snakeTileBottomEdge w 1, snakeTileBottomEdge_mem_edgeSet w 1⟩ =
      ⟨snakeTileLeftEdge (dualWord w) 1, snakeTileLeftEdge_mem_edgeSet _ 1⟩ := by
  refine ⟨by simp [dualWord_def], dualWord_straightSnakeWord 2, ?_, ?_⟩
  · rw [snakeDualEdge_bottom, ite_eq_left (by simp : Even (0 : Fin 3).val)]; congr 1
  · rw [snakeDualEdge_bottom, ite_eq_right (by decide : ¬ Even (1 : Fin 3).val)]; congr 1

end ConcreteWitnesses

end Combinatorics.Grid
