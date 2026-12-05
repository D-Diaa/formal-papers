module

public import PaperLib.AlgebraicGeometry.SemiInfiniteFlag.DecoratedWalk

import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Deletion Reduction Map for Decorated Quantum Walks

Develops the combinatorial and geometric infrastructure for deletion invariance
 along an alcove path
`Γ = pre ++ [α, -α] ++ suf ∈ AP(λ)` with deletion `Ξ = pre ++ suf`:

1. Deletion-pair index embeddings `delIdx0`, `delIdx1`, `delVtx0`, `delVtx1`, `delVtx2`,
   `delEmbed`, and sum/product splitting formulas across `{delIdx0, delIdx1}` and `delEmbed`.
2. Opposite-wall level and colevel negation `getElem_alcoveStepLevels_deletion_pair`,
   `getElem_alcoveStepCoLevels_deletion_pair`, and embedded colevel preservation
   `getElem_alcoveStepCoLevels_deletion_embed`.
3. Per-step factorization helpers `qwtStepMap`, `walkSignFactor` (`walkSign_eq_prod`), and
   `walkDeg'Term` (`walkDeg'_eq_sum`).
4. The surviving subset `delGoodSet` (`mem_delGoodSet`), the bijection
   `delEquiv : delGoodSet ≃ DecoratedWalk P b (pre ++ suf) w`, and all six invariant-preservation
   identities.

## Main declarations

* `RootPairing.SemiInfiniteFlag.delIdx0`, `delIdx1`, `delVtx0`, `delVtx1`, `delVtx2`, `delEmbed`,
  `sum_del_eq`, `prod_del_eq`, `sum_eq_of_del_pair`, `prod_eq_neg_of_del_pair`
* `RootPairing.SemiInfiniteFlag.getElem_alcoveStepLevels_deletion_pair`,
  `getElem_alcoveStepCoLevels_deletion_pair`, `getElem_alcoveStepCoLevels_deletion_embed`
* `RootPairing.SemiInfiniteFlag.mem_support_of_qbgEdge_roundTrip`,
  `qbgEdge_of_mem_support`, `qwtStepMap`, `walkSignFactor`, `walkSign_eq_prod`, `walkDeg'Term`,
  `walkDeg'_eq_sum`
* `RootPairing.SemiInfiniteFlag.delGoodSet`, `delGoodSet_def`, `mem_delGoodSet`, `delEquiv`,
  `delEquiv_walkSign`, `delEquiv_walkEnd`, `delEquiv_qwt`, `delEquiv_qwtCoroot`,
  `delEquiv_walkWt`, `delEquiv_walkDeg`
-/

public section

namespace RootPairing.SemiInfiniteFlag

/-! ### Index maps and deletion-pair geometry -/

section DeletionGeometry

variable {ι : Type*} (pre suf : List ι) (α β : ι)

private lemma length_del : (pre ++ [α, β] ++ suf).length = (pre ++ suf).length + 2 := by
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- First step index `pre.length` of the deleted pair `[α, β]` in `pre ++ [α, β] ++ suf`. -/
def delIdx0 : Fin (pre ++ [α, β] ++ suf).length :=
  ⟨pre.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

/-- Second step index `pre.length + 1` of the deleted pair `[α, β]` in `pre ++ [α, β] ++ suf`. -/
def delIdx1 : Fin (pre ++ [α, β] ++ suf).length :=
  ⟨pre.length + 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

/-- Entry vertex index `pre.length` before `[α, β]` in `pre ++ [α, β] ++ suf`. -/
def delVtx0 : Fin ((pre ++ [α, β] ++ suf).length + 1) :=
  ⟨pre.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

/-- Middle vertex index `pre.length + 1` between `α` and `β` in `pre ++ [α, β] ++ suf`. -/
def delVtx1 : Fin ((pre ++ [α, β] ++ suf).length + 1) :=
  ⟨pre.length + 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

/-- Exit vertex index `pre.length + 2` after `[α, β]` in `pre ++ [α, β] ++ suf`. -/
def delVtx2 : Fin ((pre ++ [α, β] ++ suf).length + 1) :=
  ⟨pre.length + 2, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

@[simp] theorem delIdx0_val : (delIdx0 pre suf α β).1 = pre.length := (rfl)

@[simp] theorem delIdx1_val : (delIdx1 pre suf α β).1 = pre.length + 1 := (rfl)

@[simp] theorem delVtx0_val : (delVtx0 pre suf α β).1 = pre.length := (rfl)

@[simp] theorem delVtx1_val : (delVtx1 pre suf α β).1 = pre.length + 1 := (rfl)

@[simp] theorem delVtx2_val : (delVtx2 pre suf α β).1 = pre.length + 2 := (rfl)

@[simp] theorem delIdx0_castSucc : (delIdx0 pre suf α β).castSucc = delVtx0 pre suf α β := (rfl)

@[simp] theorem delIdx0_succ : (delIdx0 pre suf α β).succ = delVtx1 pre suf α β := (rfl)

@[simp] theorem delIdx1_castSucc : (delIdx1 pre suf α β).castSucc = delVtx1 pre suf α β := (rfl)

@[simp] theorem delIdx1_succ : (delIdx1 pre suf α β).succ = delVtx2 pre suf α β := (rfl)

/-- The root at `delIdx0` in `pre ++ [α, β] ++ suf` is `α` (`ℕ`-indexed form). -/
theorem getElem_delIdx0 : (pre ++ [α, β] ++ suf)[(delIdx0 pre suf α β).1] = α := by
  simp only [delIdx0, List.append_assoc, List.getElem_append_right (le_refl pre.length),
    Nat.sub_self, List.cons_append, List.getElem_cons_zero]

/-- The root at `delIdx1` in `pre ++ [α, β] ++ suf` is `β` (`ℕ`-indexed form). -/
theorem getElem_delIdx1 : (pre ++ [α, β] ++ suf)[(delIdx1 pre suf α β).1] = β := by
  have h1 : pre.length + 1 - pre.length = 1 := by omega
  simp only [delIdx1, List.append_assoc, List.getElem_append_right (Nat.le_succ pre.length),
    h1, List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]

theorem getElem_delIdx0_fin :
    (pre ++ [α, β] ++ suf)[delIdx0 pre suf α β] = α := getElem_delIdx0 pre suf α β

theorem getElem_delIdx1_fin :
    (pre ++ [α, β] ++ suf)[delIdx1 pre suf α β] = β := getElem_delIdx1 pre suf α β

/-- Order-preserving step-index embedding
`Fin (pre ++ suf).length → Fin (pre ++ [α, β] ++ suf).length` skipping `{delIdx0, delIdx1}`. -/
def delEmbed (t : Fin (pre ++ suf).length) : Fin (pre ++ [α, β] ++ suf).length :=
  if t.1 < pre.length then ⟨t.1, by have := t.2; rw [length_del]; omega⟩
  else ⟨t.1 + 2, by have := t.2; rw [length_del]; omega⟩

/-- Explicit underlying natural index of `delEmbed`. -/
theorem delEmbed_val (t : Fin (pre ++ suf).length) :
    (delEmbed pre suf α β t).1 = if t.1 < pre.length then t.1 else t.1 + 2 := by
  dsimp only [delEmbed]; split_ifs <;> rfl

/-- `delEmbed` is injective. -/
theorem delEmbed_injective : Function.Injective (delEmbed pre suf α β) := by
  intro t₁ t₂ h; have hval := congrArg Fin.val h
  rw [delEmbed_val, delEmbed_val] at hval; split_ifs at hval <;> exact Fin.ext (by omega)

/-- `delEmbed` avoids `delIdx0`. -/
theorem delEmbed_ne_idx0 (t : Fin (pre ++ suf).length) :
    delEmbed pre suf α β t ≠ delIdx0 pre suf α β := fun h ↦ by
  have hval := congrArg Fin.val h; rw [delEmbed_val, delIdx0_val] at hval
  split_ifs at hval <;> omega

/-- `delEmbed` avoids `delIdx1`. -/
theorem delEmbed_ne_idx1 (t : Fin (pre ++ suf).length) :
    delEmbed pre suf α β t ≠ delIdx1 pre suf α β := fun h ↦ by
  have hval := congrArg Fin.val h; rw [delEmbed_val, delIdx1_val] at hval
  split_ifs at hval <;> omega

/-- Every step index outside `{delIdx0, delIdx1}` lies in the image of `delEmbed`. -/
theorem exists_delEmbed_of_ne {u : Fin (pre ++ [α, β] ++ suf).length}
    (h0 : u ≠ delIdx0 pre suf α β) (h1 : u ≠ delIdx1 pre suf α β) :
    ∃ t, delEmbed pre suf α β t = u := by
  have hu0 : u.1 ≠ pre.length := fun h ↦ h0 (Fin.ext h)
  have hu1 : u.1 ≠ pre.length + 1 := fun h ↦ h1 (Fin.ext h)
  have hu := u.2; have hlen := length_del pre suf α β
  by_cases hlt : u.1 < pre.length
  · refine ⟨⟨u.1, by simp only [List.length_append]; omega⟩, Fin.ext ?_⟩
    rw [delEmbed_val]; simp [hlt]
  · refine ⟨⟨u.1 - 2, by omega⟩, Fin.ext ?_⟩
    rw [delEmbed_val]; dsimp only
    rw [ite_eq_right (by omega : ¬ (u.1 - 2 < pre.length))]; omega

theorem getElem_delEmbed (t : Fin (pre ++ suf).length) :
    (pre ++ [α, β] ++ suf)[delEmbed pre suf α β t] = (pre ++ suf)[t] := by
  simp only [Fin.getElem_fin]; dsimp only [delEmbed]; split_ifs with hlt
  · simp only [List.append_assoc, List.getElem_append_left hlt]
  · have hsub : t.1 + 2 - pre.length = (t.1 - pre.length) + 2 := by omega
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_of_not_lt hlt)]
    simp only [hsub, List.getElem_cons_succ]

private def delVtx (k : Fin ((pre ++ suf).length + 1)) :
    Fin ((pre ++ [α, β] ++ suf).length + 1) :=
  if k.1 ≤ pre.length then ⟨k.1, by have := k.2; rw [length_del]; omega⟩
  else ⟨k.1 + 2, by have := k.2; rw [length_del]; omega⟩

private lemma delVtx_val (k : Fin ((pre ++ suf).length + 1)) :
    (delVtx pre suf α β k).1 = if k.1 ≤ pre.length then k.1 else k.1 + 2 := by
  dsimp only [delVtx]; split_ifs <;> rfl

private lemma delVtx_zero : delVtx pre suf α β 0 = 0 := Fin.ext (by rw [delVtx_val]; simp)

private def insVtx {W : Type*} (vs : Fin ((pre ++ suf).length + 1) → W) :
    Fin ((pre ++ [α, β] ++ suf).length + 1) → W := fun k ↦
  if _ : k.1 ≤ pre.length then vs ⟨k.1, by simp only [List.length_append]; omega⟩
  else if _ : k.1 = pre.length + 1 then vs ⟨pre.length, by simp⟩
  else vs ⟨k.1 - 2, by have := k.2; have := length_del pre suf α β; omega⟩

private lemma insVtx_v1 {W : Type*} (vs : Fin ((pre ++ suf).length + 1) → W) :
    insVtx pre suf α β vs (delVtx1 pre suf α β) =
      insVtx pre suf α β vs (delVtx0 pre suf α β) := by
  simp only [insVtx, delVtx1, delVtx0, show ¬ (pre.length + 1 ≤ pre.length) by omega,
    le_refl, ↓reduceDIte]

private lemma insVtx_v2 {W : Type*} (vs : Fin ((pre ++ suf).length + 1) → W) :
    insVtx pre suf α β vs (delVtx2 pre suf α β) =
      insVtx pre suf α β vs (delVtx0 pre suf α β) := by
  simp only [insVtx, delVtx2, delVtx0, show ¬ (pre.length + 2 ≤ pre.length) by omega,
    show ¬ (pre.length + 2 = pre.length + 1) by omega, le_refl, ↓reduceDIte]
  exact congrArg vs (Fin.ext (by dsimp only; omega))

private lemma insVtx_delVtx {W : Type*} (vs : Fin ((pre ++ suf).length + 1) → W)
    (k : Fin ((pre ++ suf).length + 1)) :
    insVtx pre suf α β vs (delVtx pre suf α β k) = vs k := by
  dsimp only [insVtx]
  by_cases hle : k.1 ≤ pre.length
  · simp only [show (delVtx pre suf α β k).1 = k.1 by rw [delVtx_val, ite_eq_left hle],
      hle, ↓reduceDIte]
  · simp only [show (delVtx pre suf α β k).1 = k.1 + 2 by rw [delVtx_val, ite_eq_right hle],
      show ¬ (k.1 + 2 ≤ pre.length) by omega, show ¬ (k.1 + 2 = pre.length + 1) by omega,
      ↓reduceDIte]
    exact congrArg vs (Fin.ext (by dsimp only; omega))

private lemma delVtx_insVtx {W : Type*} (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → W)
    (h1 : ws (delVtx1 pre suf α β) = ws (delVtx0 pre suf α β))
    (h2 : ws (delVtx2 pre suf α β) = ws (delVtx0 pre suf α β))
    (k : Fin ((pre ++ [α, β] ++ suf).length + 1)) :
    insVtx pre suf α β (fun j ↦ ws (delVtx pre suf α β j)) k = ws k := by
  dsimp only [insVtx]
  by_cases hle : k.1 ≤ pre.length
  · simp only [hle, ↓reduceDIte]; exact congrArg ws (Fin.ext (by rw [delVtx_val]; simp [hle]))
  · simp only [hle, ↓reduceDIte]
    by_cases heq1 : k.1 = pre.length + 1
    · simp only [heq1, ↓reduceDIte]
      have hd : delVtx pre suf α β ⟨pre.length, by simp⟩ = delVtx0 pre suf α β :=
        Fin.ext (by rw [delVtx_val]; simp [delVtx0])
      rw [hd, show k = delVtx1 pre suf α β from Fin.ext heq1, h1]
    · simp only [heq1, ↓reduceDIte]
      by_cases heq2 : k.1 = pre.length + 2
      · have hd : delVtx pre suf α β
            ⟨k.1 - 2, by have := k.2; have := length_del pre suf α β; omega⟩ =
            delVtx0 pre suf α β := Fin.ext (by rw [delVtx_val]; simp [delVtx0, heq2])
        rw [hd, show k = delVtx2 pre suf α β from Fin.ext heq2, h2]
      · refine congrArg ws (Fin.ext ?_)
        rw [delVtx_val]; dsimp only
        rw [ite_eq_right (by omega : ¬ (k.1 - 2 ≤ pre.length))]; omega

private lemma ws_delVtx_castSucc {W : Type*} (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → W)
    (h2 : ws (delVtx2 pre suf α β) = ws (delVtx0 pre suf α β)) (t : Fin (pre ++ suf).length) :
    ws (delVtx pre suf α β t.castSucc) = ws (delEmbed pre suf α β t).castSucc := by
  by_cases hlt : t.1 < pre.length
  · exact congrArg ws (Fin.ext (by
      rw [delVtx_val, Fin.val_castSucc, Fin.val_castSucc, delEmbed_val]
      simp [hlt, Nat.le_of_lt hlt]))
  · by_cases heq : t.1 = pre.length
    · rw [show delVtx pre suf α β t.castSucc = delVtx0 pre suf α β from
          Fin.ext (by rw [delVtx_val, Fin.val_castSucc]; simp [delVtx0, heq]),
        show (delEmbed pre suf α β t).castSucc = delVtx2 pre suf α β from
          Fin.ext (by rw [Fin.val_castSucc, delEmbed_val]; simp [delVtx2, heq]), h2]
    · exact congrArg ws (Fin.ext (by
        rw [delVtx_val, Fin.val_castSucc, Fin.val_castSucc, delEmbed_val]
        simp [hlt, show ¬ (t.1 ≤ pre.length) by omega]))

private lemma ws_delVtx_succ {W : Type*} (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → W)
    (t : Fin (pre ++ suf).length) :
    ws (delVtx pre suf α β t.succ) = ws (delEmbed pre suf α β t).succ :=
  congrArg ws (Fin.ext (by
    rw [delVtx_val, Fin.val_succ, Fin.val_succ, delEmbed_val]
    by_cases hlt : t.1 < pre.length
    · simp [hlt, Nat.succ_le_of_lt hlt]
    · simp [hlt, show ¬ (t.1 + 1 ≤ pre.length) by omega]))

private lemma ws_delVtx_last {W : Type*} (ws : Fin ((pre ++ [α, β] ++ suf).length + 1) → W)
    (h2 : ws (delVtx2 pre suf α β) = ws (delVtx0 pre suf α β)) :
    ws (delVtx pre suf α β (Fin.last _)) = ws (Fin.last _) := by
  by_cases hsuf : suf.length = 0
  · rw [show delVtx pre suf α β (Fin.last _) = delVtx0 pre suf α β from Fin.ext (by
        rw [delVtx_val, Fin.val_last]
        simp only [delVtx0, List.length_append, hsuf, add_zero, le_refl, ↓reduceIte]),
      show Fin.last (pre ++ [α, β] ++ suf).length = delVtx2 pre suf α β from Fin.ext (by
        rw [Fin.val_last]; dsimp only [delVtx2]
        simp only [List.length_append, List.length_cons, List.length_nil, hsuf]), h2]
  · refine congrArg ws (Fin.ext ?_)
    have hgt : ¬ ((pre ++ suf).length ≤ pre.length) := by simp only [List.length_append]; omega
    rw [delVtx_val, Fin.val_last, Fin.val_last, ite_eq_right hgt]
    exact (length_del pre suf α β).symm

private def delBool (bb : Fin (pre ++ [α, β] ++ suf).length → Bool) :
    Fin (pre ++ suf).length → Bool := fun t ↦ bb (delEmbed pre suf α β t)

private def insBool (bc : Fin (pre ++ suf).length → Bool) :
    Fin (pre ++ [α, β] ++ suf).length → Bool := fun u ↦
  if _ : u.1 < pre.length then bc ⟨u.1, by simp only [List.length_append]; omega⟩
  else if _ : u.1 < pre.length + 2 then false
  else bc ⟨u.1 - 2, by have := u.2; have := length_del pre suf α β; omega⟩

private lemma insBool_i0 (bc : Fin (pre ++ suf).length → Bool) :
    insBool pre suf α β bc (delIdx0 pre suf α β) = false := by
  simp only [insBool, delIdx0, lt_irrefl, show pre.length < pre.length + 2 by omega, ↓reduceDIte]

private lemma insBool_i1 (bc : Fin (pre ++ suf).length → Bool) :
    insBool pre suf α β bc (delIdx1 pre suf α β) = false := by
  simp only [insBool, delIdx1, show ¬ (pre.length + 1 < pre.length) by omega,
    show pre.length + 1 < pre.length + 2 by omega, ↓reduceDIte]

private lemma delBool_insBool (bc : Fin (pre ++ suf).length → Bool) (t : Fin (pre ++ suf).length) :
    delBool pre suf α β (insBool pre suf α β bc) t = bc t := by
  dsimp only [delBool, insBool]
  by_cases hlt : t.1 < pre.length
  · simp only [show (delEmbed pre suf α β t).1 = t.1 by rw [delEmbed_val, ite_eq_left hlt],
      hlt, ↓reduceDIte]
  · simp only [show (delEmbed pre suf α β t).1 = t.1 + 2 by rw [delEmbed_val, ite_eq_right hlt],
      show ¬ (t.1 + 2 < pre.length) by omega, show ¬ (t.1 + 2 < pre.length + 2) by omega,
      ↓reduceDIte]
    exact congrArg bc (Fin.ext (by dsimp only; omega))

private lemma insBool_delBool (bb : Fin (pre ++ [α, β] ++ suf).length → Bool)
    (h0 : bb (delIdx0 pre suf α β) = false) (h1 : bb (delIdx1 pre suf α β) = false)
    (u : Fin (pre ++ [α, β] ++ suf).length) :
    insBool pre suf α β (delBool pre suf α β bb) u = bb u := by
  dsimp only [insBool, delBool]
  by_cases hlt : u.1 < pre.length
  · simp only [hlt, ↓reduceDIte]; exact congrArg bb (Fin.ext (by rw [delEmbed_val]; simp [hlt]))
  · simp only [hlt, ↓reduceDIte]
    by_cases hlt2 : u.1 < pre.length + 2
    · simp only [hlt2, ↓reduceDIte]
      by_cases hu : u.1 = pre.length
      · rw [← h0]; exact congrArg bb (Fin.ext hu.symm)
      · rw [← h1]; exact congrArg bb (Fin.ext (by dsimp only [delIdx1]; omega))
    · simp only [hlt2, ↓reduceDIte]; refine congrArg bb (Fin.ext ?_)
      rw [delEmbed_val]; dsimp only
      rw [ite_eq_right (by omega : ¬ (u.1 - 2 < pre.length))]; omega

/-- `delIdx0` and `delIdx1` are distinct step indices. -/
theorem delIdx0_ne_delIdx1 : delIdx0 pre suf α β ≠ delIdx1 pre suf α β := fun h ↦ by
  have := congrArg Fin.val h; rw [delIdx0_val, delIdx1_val] at this; omega

private lemma finset_univ_del :
    (Finset.univ : Finset (Fin (pre ++ [α, β] ++ suf).length)) =
      Finset.univ.image (delEmbed pre suf α β) ∪ {delIdx0 pre suf α β, delIdx1 pre suf α β} ∧
    Disjoint (Finset.univ.image (delEmbed pre suf α β))
      {delIdx0 pre suf α β, delIdx1 pre suf α β} := by
  classical
  refine ⟨?_, ?_⟩
  · ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, true_and, true_iff]
    by_cases h0 : u = delIdx0 pre suf α β
    · exact Or.inr (Or.inl h0)
    · by_cases h1 : u = delIdx1 pre suf α β
      · exact Or.inr (Or.inr h1)
      · exact Or.inl (exists_delEmbed_of_ne pre suf α β h0 h1)
  · rw [Finset.disjoint_right]; intro u hu hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨t, rfl⟩ := hmem
    rcases hu with h | h
    · exact delEmbed_ne_idx0 pre suf α β t h
    · exact delEmbed_ne_idx1 pre suf α β t h

/-- Splitting a finite sum over `pre ++ [α, β] ++ suf` into `delEmbed` steps plus the deleted
pair. -/
theorem sum_del_eq {A : Type*} [AddCommMonoid A]
    (f : Fin (pre ++ [α, β] ++ suf).length → A) :
    ∑ u : Fin (pre ++ [α, β] ++ suf).length, f u =
      (∑ t : Fin (pre ++ suf).length, f (delEmbed pre suf α β t)) +
        (f (delIdx0 pre suf α β) + f (delIdx1 pre suf α β)) := by
  obtain ⟨huniv, hdisj⟩ := finset_univ_del pre suf α β
  rw [huniv, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ delEmbed_injective _ _ _ _ h),
    Finset.sum_pair (delIdx0_ne_delIdx1 pre suf α β)]

/-- Splitting a finite product over `pre ++ [α, β] ++ suf` into `delEmbed` steps times the deleted
pair. -/
theorem prod_del_eq {A : Type*} [CommMonoid A]
    (f : Fin (pre ++ [α, β] ++ suf).length → A) :
    ∏ u : Fin (pre ++ [α, β] ++ suf).length, f u =
      (∏ t : Fin (pre ++ suf).length, f (delEmbed pre suf α β t)) *
        (f (delIdx0 pre suf α β) * f (delIdx1 pre suf α β)) := by
  obtain ⟨huniv, hdisj⟩ := finset_univ_del pre suf α β
  rw [huniv, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ delEmbed_injective _ _ _ _ h),
    Finset.prod_pair (delIdx0_ne_delIdx1 pre suf α β)]

/-- Two sums over `pre ++ [α, β] ++ suf` agree when they agree on `delEmbed` and have equal pair
sum. -/
theorem sum_eq_of_del_pair {A : Type*} [AddCommMonoid A]
    (f g : Fin (pre ++ [α, β] ++ suf).length → A)
    (hrest : ∀ t : Fin (pre ++ suf).length,
      f (delEmbed pre suf α β t) = g (delEmbed pre suf α β t))
    (hpair : f (delIdx0 pre suf α β) + f (delIdx1 pre suf α β) =
      g (delIdx0 pre suf α β) + g (delIdx1 pre suf α β)) : ∑ u, f u = ∑ u, g u := by
  rw [sum_del_eq pre suf α β f, sum_del_eq pre suf α β g,
    Finset.sum_congr rfl fun t _ ↦ hrest t, hpair]

/-- Two `ℤ`-valued products over `pre ++ [α, β] ++ suf` are negatives when they agree on `delEmbed`
and have opposite pair products. -/
theorem prod_eq_neg_of_del_pair (f g : Fin (pre ++ [α, β] ++ suf).length → ℤ)
    (hrest : ∀ t : Fin (pre ++ suf).length,
      f (delEmbed pre suf α β t) = g (delEmbed pre suf α β t))
    (hpair : f (delIdx0 pre suf α β) * f (delIdx1 pre suf α β) =
      -(g (delIdx0 pre suf α β) * g (delIdx1 pre suf α β))) : ∏ u, f u = -∏ u, g u := by
  rw [prod_del_eq pre suf α β f, prod_del_eq pre suf α β g,
    Finset.prod_congr rfl fun t _ ↦ hrest t, hpair, mul_neg]

end DeletionGeometry

section AlcoveLevels

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

private lemma alcoveStepLevels_deletion_split {lam : M} {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf)) :
    ∃ (l₀ : ℤ) (lp ls : List ℤ), lp.length = pre.length ∧ ls.length = suf.length ∧
      AlcovePath.alcoveStepLevels P b (pre ++ [α, negRoot P α] ++ suf) = lp ++ [l₀, -l₀] ++ ls ∧
      AlcovePath.alcoveStepLevels P b (pre ++ suf) = lp ++ ls := by
  rw [AlcovePath.isAlcovePath_def, List.append_assoc] at hΓ
  obtain ⟨A₁, hpre, hrest⟩ := (AlcovePath.isAlcovePathFrom_append_iff P b).mp hΓ
  simp only [List.cons_append, List.nil_append, AlcovePath.isAlcovePathFrom_cons] at hrest
  obtain ⟨A₂, l₀, hstep₀, A₃, l₁, hstep₁, _⟩ := hrest
  obtain ⟨hA₃, hl₁⟩ := AlcovePath.IsAlcoveStep.unique P b hstep₁ hstep₀.symm
  rw [hA₃, hl₁] at hstep₁
  refine ⟨l₀, AlcovePath.alcoveStepLevelsFrom P b (AlcovePath.weightAlcove P b) pre,
    AlcovePath.alcoveStepLevelsFrom P b A₁ suf,
    AlcovePath.length_alcoveStepLevelsFrom P b _ pre,
    AlcovePath.length_alcoveStepLevelsFrom P b _ suf, ?_,
    by rw [AlcovePath.alcoveStepLevels_def, AlcovePath.alcoveStepLevelsFrom_append P b hpre]⟩
  rw [AlcovePath.alcoveStepLevels_def, List.append_assoc,
    AlcovePath.alcoveStepLevelsFrom_append P b hpre, List.cons_append, List.cons_append,
    List.nil_append, AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hstep₀,
    AlcovePath.alcoveStepLevelsFrom_cons_of_step P b hstep₁, List.append_assoc]; rfl

/-- At a deletion pair `[α, -α]` inside an alcove path `Γ`, the two wall levels are negatives of
each other: `l_{s+1} = -l_s`. -/
theorem getElem_alcoveStepLevels_deletion_pair {lam : M} {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf)) :
    (AlcovePath.alcoveStepLevels P b (pre ++ [α, negRoot P α] ++ suf))[pre.length + 1]'(by
      simp only [AlcovePath.length_alcoveStepLevels, List.length_append, List.length_cons,
        List.length_nil]; omega) =
      -((AlcovePath.alcoveStepLevels P b (pre ++ [α, negRoot P α] ++ suf))[pre.length]'(by
        simp only [AlcovePath.length_alcoveStepLevels, List.length_append, List.length_cons,
          List.length_nil]; omega)) := by
  obtain ⟨l₀, lp, ls, hlp, _, hG, _⟩ := alcoveStepLevels_deletion_split P b hΓ
  simp only [hG]
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    List.getElem_append_right (by omega : lp.length ≤ pre.length + 1),
    List.getElem_append_right (by omega : lp.length ≤ pre.length),
    show pre.length + 1 - lp.length = 1 by omega, show pre.length - lp.length = 0 by omega,
    List.getElem_cons_succ, List.getElem_cons_zero]

private lemma getElem_alcoveStepLevels_deletion_embed {lam : M} {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (t : Fin (pre ++ suf).length) :
    let u := delEmbed pre suf α (negRoot P α) t
    (AlcovePath.alcoveStepLevels P b (pre ++ [α, negRoot P α] ++ suf))[u.1]'(by
      rw [AlcovePath.length_alcoveStepLevels]; exact u.2) =
      (AlcovePath.alcoveStepLevels P b (pre ++ suf))[t.1]'(by
        rw [AlcovePath.length_alcoveStepLevels]; exact t.2) := by
  intro u; obtain ⟨l₀, lp, ls, hlp, _, hG, hX⟩ := alcoveStepLevels_deletion_split P b hΓ
  have hu := delEmbed_val pre suf α (negRoot P α) t
  by_cases hlt : t.1 < pre.length
  · simp only [hG, hX, show u.1 = t.1 by rw [hu, ite_eq_left hlt]]
    simp only [List.append_assoc, List.getElem_append_left (by omega : t.1 < lp.length)]
  · simp only [hG, hX, show u.1 = t.1 + 2 by rw [hu, ite_eq_right hlt]]
    simp only [List.append_assoc, List.cons_append, List.nil_append,
      List.getElem_append_right (by omega : lp.length ≤ t.1 + 2),
      List.getElem_append_right (by omega : lp.length ≤ t.1),
      show t.1 + 2 - lp.length = (t.1 - lp.length) + 2 by omega, List.getElem_cons_succ]

/-- At a deletion pair `[α, -α]` inside an alcove path `Γ` for `λ ∈ P.weightLattice`, the two
colevels are negatives of each other: `l'_{s+1} = -l'_s`. -/
theorem getElem_alcoveStepCoLevels_deletion_pair {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf)) :
    (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[pre.length + 1]'(by
      simp only [AlcovePath.length_alcoveStepCoLevels, List.length_append, List.length_cons,
        List.length_nil]; omega) =
      -((AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[pre.length]'(by
        simp only [AlcovePath.length_alcoveStepCoLevels, List.length_append, List.length_cons,
          List.length_nil]; omega)) := by
  rw [AlcovePath.getElem_alcoveStepCoLevels, AlcovePath.getElem_alcoveStepCoLevels,
    getElem_alcoveStepLevels_deletion_pair P b hΓ]
  have h0 : (pre ++ [α, negRoot P α] ++ suf)[pre.length]'(by simp) = α :=
    getElem_delIdx0 pre suf α (negRoot P α)
  have h1 : (pre ++ [α, negRoot P α] ++ suf)[pre.length + 1]'(by simp) = negRoot P α :=
    getElem_delIdx1 pre suf α (negRoot P α)
  rw [h0, h1, AlcovePath.corootInt_reflectionPerm_self P hlam α]; ring

/-- Along an alcove path `pre ++ [α, -α] ++ suf ∈ AP(λ)`, colevels at `delEmbed` indices match
the colevels of the deleted alcove path `pre ++ suf`. -/
theorem getElem_alcoveStepCoLevels_deletion_embed {lam : M} {pre suf : List ι} {α : ι}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (t : Fin (pre ++ suf).length) :
    let u := delEmbed pre suf α (negRoot P α) t
    (AlcovePath.alcoveStepCoLevels P b lam (pre ++ [α, negRoot P α] ++ suf))[u.1]'(by
      rw [AlcovePath.length_alcoveStepCoLevels]; exact u.2) =
      (AlcovePath.alcoveStepCoLevels P b lam (pre ++ suf))[t.1]'(by
        rw [AlcovePath.length_alcoveStepCoLevels]; exact t.2) := by
  intro u; rw [AlcovePath.getElem_alcoveStepCoLevels, AlcovePath.getElem_alcoveStepCoLevels]
  have hroot : (pre ++ [α, negRoot P α] ++ suf)[u.1] = (pre ++ suf)[t.1] :=
    getElem_delEmbed pre suf α (negRoot P α) t
  rw [hroot, getElem_alcoveStepLevels_deletion_embed P b hΓ t]

end AlcoveLevels

/-! ### Local QBG round-trip lemmas, `delGoodSet`, and stationary-pair bijection -/

section DeletionBijection

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- If both `u → u s_β` and `u s_β → u` are directed edges in the quantum Bruhat graph, then `β` is
a simple root (`β ∈ b.support`). -/
theorem mem_support_of_qbgEdge_roundTrip {u : P.weylGroup} {β : ι}
    (h1 : TauCeti.QBGEdge P b u β)
    (h2 : TauCeti.QBGEdge P b (u * RootPairing.weylGroup.ofIdx P β) β) : β ∈ b.support := by
  have hcancel : u * RootPairing.weylGroup.ofIdx P β * RootPairing.weylGroup.ofIdx P β = u := by
    rw [mul_assoc, RootPairing.weylGroup.ofIdx_mul_self, mul_one]
  have hht : b.flip.height β = 1 := by
    rcases (TauCeti.qbgEdge_iff P b _ _).mp h1 with h1b | h1q <;>
      rcases (TauCeti.qbgEdge_iff P b _ _).mp h2 with h2b | h2q
    · have := h1b.length_eq; have := h2b.length_eq; rw [hcancel] at this; omega
    · have := h1b.length_eq; have := h2q.length_eq; rw [hcancel] at this; omega
    · have := h1q.length_eq; have := h2b.length_eq; rw [hcancel] at this; omega
    · have := h1q.length_lt; have := h2q.length_lt; rw [hcancel] at this; omega
  have hmem : β ∈ b.flip.support := (RootPairing.Base.height_eq_one_iff b.flip).mp hht
  rwa [RootPairing.Base.flip_support] at hmem

/-- Every simple root `β ∈ b.support` defines a directed QBG edge out of every `u ∈ P.weylGroup`. -/
theorem qbgEdge_of_mem_support (u : P.weylGroup) {β : ι} (hβ : β ∈ b.support) :
    TauCeti.QBGEdge P b u β := by
  rw [TauCeti.qbgEdge_iff]
  by_cases hp : b.IsPos (P.weylGroupToPerm u β)
  · exact Or.inl ((TauCeti.isBruhatEdge_of_mem_support_iff P b u hβ).mpr hp)
  · exact Or.inr ((TauCeti.isQuantumEdge_of_mem_support_iff P b u hβ).mpr hp)

/-- The surviving subset of decorated walks along `pre ++ [α, -α] ++ suf` that stay at
`w_{s-1} = w_s = w_{s+1}` with trivial decorations on both deleted steps `{s, s + 1}`. -/
def delGoodSet (pre suf : List ι) (α : ι) (w : P.weylGroup) :
    Set (DecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w) :=
  { d | d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
        d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
        d.1.2 ⟨pre.length, by simp⟩ = false ∧ d.1.2 ⟨pre.length + 1, by simp⟩ = false }

/-- Definitional unfolding of `delGoodSet`. -/
lemma delGoodSet_def (pre suf : List ι) (α : ι) (w : P.weylGroup) :
    delGoodSet P b pre suf α w =
      { d | d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
            d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
            d.1.2 ⟨pre.length, by simp⟩ = false ∧ d.1.2 ⟨pre.length + 1, by simp⟩ = false } :=
  (rfl)

@[simp, grind =] theorem mem_delGoodSet {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w} :
    d ∈ delGoodSet P b pre suf α w ↔
      d.1.1 ⟨pre.length + 1, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
      d.1.1 ⟨pre.length + 2, by simp⟩ = d.1.1 ⟨pre.length, by simp⟩ ∧
      d.1.2 ⟨pre.length, by simp⟩ = false ∧ d.1.2 ⟨pre.length + 1, by simp⟩ = false := (Iff.rfl)

/-- Characterization of `delGoodSet` in terms of `delVtx0`, `delVtx1`, `delVtx2`, `delIdx0`, and
`delIdx1`. -/
theorem mem_delGoodSet_del {pre suf : List ι} {α : ι} {w : P.weylGroup}
    {d : DecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w} :
    d ∈ delGoodSet P b pre suf α w ↔
      d.1.1 (delVtx1 pre suf α (negRoot P α)) = d.1.1 (delVtx0 pre suf α (negRoot P α)) ∧
      d.1.1 (delVtx2 pre suf α (negRoot P α)) = d.1.1 (delVtx0 pre suf α (negRoot P α)) ∧
      d.1.2 (delIdx0 pre suf α (negRoot P α)) = false ∧
      d.1.2 (delIdx1 pre suf α (negRoot P α)) = false := (Iff.rfl)

private lemma isDecoratedWalk_delForward {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    IsDecoratedWalk P b (pre ++ suf) w
      (fun k ↦ d.1.1.1 (delVtx pre suf α (negRoot P α) k))
      (delBool pre suf α (negRoot P α) d.1.1.2) := by
  have hd := (isDecoratedWalk_iff P b _ w _ _).mp d.1.2
  have hqw := (isQuantumWalk_iff P b _ w _).mp hd.1
  refine (isDecoratedWalk_iff P b _ w _ _).mpr
    ⟨(isQuantumWalk_iff P b _ w _).mpr ⟨by rw [delVtx_zero]; exact hqw.1, fun t ↦ ?_⟩,
      fun t ht ↦ ?_⟩
  · rw [ws_delVtx_castSucc pre suf α _ _ d.2.2.1, ws_delVtx_succ pre suf α _ d.1.1.1,
      ← getElem_delEmbed pre suf α _ t]
    exact hqw.2 (delEmbed pre suf α (negRoot P α) t)
  · apply hd.2 (delEmbed pre suf α (negRoot P α) t); intro hmem; apply ht
    rw [mem_staySimpleSet] at hmem ⊢
    rwa [ws_delVtx_castSucc pre suf α _ _ d.2.2.1, ws_delVtx_succ pre suf α _ d.1.1.1,
      ← getElem_delEmbed pre suf α _ t]

private lemma isDecoratedWalk_delBackward {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (e : DecoratedWalk P b (pre ++ suf) w) :
    IsDecoratedWalk P b (pre ++ [α, negRoot P α] ++ suf) w
      (insVtx pre suf α (negRoot P α) e.1.1) (insBool pre suf α (negRoot P α) e.1.2) := by
  have he := (isDecoratedWalk_iff P b _ w _ _).mp e.2
  have hqw := (isQuantumWalk_iff P b _ w _).mp he.1
  have h1 := insVtx_v1 pre suf α (negRoot P α) e.1.1
  have h2 := insVtx_v2 pre suf α (negRoot P α) e.1.1
  have hcs : ∀ t, insVtx pre suf α (negRoot P α) e.1.1 (delEmbed pre suf α (negRoot P α) t).castSucc
      = e.1.1 t.castSucc := fun t ↦ by
    rw [← ws_delVtx_castSucc pre suf α _ _ h2 t]; exact insVtx_delVtx pre suf α _ e.1.1 _
  have hsc : ∀ t, insVtx pre suf α (negRoot P α) e.1.1 (delEmbed pre suf α (negRoot P α) t).succ
      = e.1.1 t.succ := fun t ↦ by
    rw [← ws_delVtx_succ pre suf α _ (insVtx pre suf α (negRoot P α) e.1.1) t]
    exact insVtx_delVtx pre suf α _ e.1.1 _
  refine (isDecoratedWalk_iff P b _ w _ _).mpr
    ⟨(isQuantumWalk_iff P b _ w _).mpr ⟨?_, fun u ↦ ?_⟩, fun u hu ↦ ?_⟩
  · dsimp only [insVtx]; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hqw.1
  · by_cases h0 : u = delIdx0 pre suf α (negRoot P α)
    · subst h0; exact Or.inl h1
    · by_cases h1' : u = delIdx1 pre suf α (negRoot P α)
      · subst h1'; exact Or.inl (h2.trans h1.symm)
      · obtain ⟨t, rfl⟩ := exists_delEmbed_of_ne pre suf α (negRoot P α) h0 h1'
        rw [hcs t, hsc t, getElem_delEmbed]; exact hqw.2 t
  · by_cases h0 : u = delIdx0 pre suf α (negRoot P α)
    · subst h0; exact insBool_i0 pre suf α (negRoot P α) e.1.2
    · by_cases h1' : u = delIdx1 pre suf α (negRoot P α)
      · subst h1'; exact insBool_i1 pre suf α (negRoot P α) e.1.2
      · obtain ⟨t, rfl⟩ := exists_delEmbed_of_ne pre suf α (negRoot P α) h0 h1'
        change delBool pre suf α (negRoot P α) (insBool pre suf α (negRoot P α) e.1.2) t = false
        rw [delBool_insBool]; apply he.2 t; intro hmem; apply hu
        rw [mem_staySimpleSet] at hmem ⊢; rwa [hcs t, hsc t, getElem_delEmbed]

/-- Explicit bijection `delEquiv : delGoodSet ≃ DecoratedWalk P b (pre ++ suf) w` deleting the two
stationary undecorated steps `[α, -α]`. -/
noncomputable def delEquiv (pre suf : List ι) (α : ι) (w : P.weylGroup) :
    delGoodSet P b pre suf α w ≃ DecoratedWalk P b (pre ++ suf) w where
  toFun d := ⟨(fun k ↦ d.1.1.1 (delVtx pre suf α (negRoot P α) k),
    delBool pre suf α (negRoot P α) d.1.1.2), isDecoratedWalk_delForward P b d⟩
  invFun e := ⟨⟨(insVtx pre suf α (negRoot P α) e.1.1, insBool pre suf α (negRoot P α) e.1.2),
      isDecoratedWalk_delBackward P b e⟩,
    ⟨insVtx_v1 pre suf α _ e.1.1, insVtx_v2 pre suf α _ e.1.1,
     insBool_i0 pre suf α _ e.1.2, insBool_i1 pre suf α _ e.1.2⟩⟩
  left_inv d := Subtype.ext <| Subtype.ext <| Prod.ext
    (funext fun k ↦ delVtx_insVtx pre suf α _ d.1.1.1 d.2.1 d.2.2.1 k)
    (funext fun u ↦ insBool_delBool pre suf α _ d.1.1.2 d.2.2.2.1 d.2.2.2.2 u)
  right_inv e := Subtype.ext <| Prod.ext
    (funext fun k ↦ insVtx_delVtx pre suf α _ e.1.1 k)
    (funext fun t ↦ delBool_insBool pre suf α _ e.1.2 t)

/-- Unified per-step contribution map underlying both `qwtStep` (`f = P.root`) and `qwtCorootStep`
(`f = P.coroot`). -/
noncomputable def qwtStepMap {A : Type*} [Zero A] (f : ι → A) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (u : Fin Γ.length) : A :=
  @ite A (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
    (f (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
    (@ite A (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
      (f (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0)

/-- Definitional unfolding of `qwtStepMap`. -/
lemma qwtStepMap_def {A : Type*} [Zero A] (f : ι → A) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (u : Fin Γ.length) :
    qwtStepMap P b f Γ ws bb u =
      @ite A (u ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
        (f (TauCeti.posRootAbs P b (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u])))
        (@ite A (u ∈ staySimpleSet P b Γ ws ∧ bb u = true) (Classical.propDecidable _)
          (f (negRoot P (P.weylGroupToPerm (ws u.succ)⁻¹ Γ[u]))) 0) := (rfl)

/-- `qwtStep` is `qwtStepMap` specialized to `P.root`. -/
theorem qwtStep_eq_map (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (u : Fin Γ.length) :
    qwtStep P b Γ ws bb u = qwtStepMap P b P.root Γ ws bb u := by rw [qwtStep_def]; rfl

/-- `qwtCorootStep` is `qwtStepMap` specialized to `P.coroot`. -/
theorem qwtCorootStep_eq_map (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (u : Fin Γ.length) :
    qwtCorootStep P b Γ ws bb u = qwtStepMap P b P.coroot Γ ws bb u := by
  rw [qwtCorootStep_def]; rfl

/-- `delEquiv` preserves `walkEnd`. -/
theorem delEquiv_walkEnd {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    walkEnd P (delEquiv P b pre suf α w d).1.1 = walkEnd P d.1.1.1 := by
  rw [walkEnd_def, walkEnd_def]; exact ws_delVtx_last pre suf α (negRoot P α) d.1.1.1 d.2.2.1

private lemma delEquiv_stepSet_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) (t : Fin (pre ++ suf).length) :
    t ∈ stepSet P (pre ++ suf) (delEquiv P b pre suf α w d).1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈ stepSet P (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 := by
  simp only [mem_stepSet, delEquiv, Equiv.coe_fn_mk,
    ws_delVtx_castSucc pre suf α _ _ d.2.2.1, ws_delVtx_succ]

private lemma delEquiv_downStepSet_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) (t : Fin (pre ++ suf).length) :
    t ∈ downStepSet P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈
        downStepSet P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 := by
  simp only [mem_downStepSet, delEquiv, Equiv.coe_fn_mk,
    ws_delVtx_castSucc pre suf α _ _ d.2.2.1, ws_delVtx_succ]

private lemma delEquiv_staySimpleSet_iff {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) (t : Fin (pre ++ suf).length) :
    t ∈ staySimpleSet P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1 ↔
      delEmbed pre suf α (negRoot P α) t ∈
        staySimpleSet P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 := by
  rw [mem_staySimpleSet, mem_staySimpleSet, getElem_delEmbed]
  simp only [delEquiv, Equiv.coe_fn_mk, ws_delVtx_castSucc pre suf α _ _ d.2.2.1, ws_delVtx_succ]

private lemma delEquiv_not_mem_stepSet_pair {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    delIdx0 pre suf α (negRoot P α) ∉ stepSet P (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 ∧
    delIdx1 pre suf α (negRoot P α) ∉ stepSet P (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 := by
  refine ⟨?_, ?_⟩ <;> rw [mem_stepSet, not_not]
  · exact d.2.1
  · exact d.2.2.1.trans d.2.1.symm

private lemma delEquiv_qwtStepMap_embed {A : Type*} [Zero A] (f : ι → A)
    {pre suf : List ι} {α : ι} {w : P.weylGroup} (d : delGoodSet P b pre suf α w)
    (t : Fin (pre ++ suf).length) :
    qwtStepMap P b f (pre ++ suf) (delEquiv P b pre suf α w d).1.1
        (delEquiv P b pre suf α w d).1.2 t =
      qwtStepMap P b f (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2
        (delEmbed pre suf α (negRoot P α) t) := by
  dsimp only [qwtStepMap]
  rw [delEquiv_downStepSet_iff P b d t, delEquiv_staySimpleSet_iff P b d t,
    ← getElem_delEmbed pre suf α (negRoot P α) t]
  simp only [delEquiv, Equiv.coe_fn_mk, ws_delVtx_succ, delBool]; split_ifs <;> simp [*]

private lemma delEquiv_qwtStepMap_pair_zero {A : Type*} [Zero A] (f : ι → A)
    {pre suf : List ι} {α : ι} {w : P.weylGroup} (d : delGoodSet P b pre suf α w) :
    qwtStepMap P b f (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2
        (delIdx0 pre suf α (negRoot P α)) = 0 ∧
    qwtStepMap P b f (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2
        (delIdx1 pre suf α (negRoot P α)) = 0 := by
  have hns := delEquiv_not_mem_stepSet_pair P b d
  have hnd0 : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
    fun h ↦ hns.1 (downStepSet_subset_stepSet P b _ d.1.1.1 h)
  have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
    fun h ↦ hns.2 (downStepSet_subset_stepSet P b _ d.1.1.1 h)
  have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false := d.2.2.2.1
  have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false := d.2.2.2.2
  refine ⟨?_, ?_⟩ <;> simp [qwtStepMap, hnd0, hnd1, hb0, hb1]

/-- `delEquiv` preserves `qwt`. -/
theorem delEquiv_qwt {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    qwt P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1 (delEquiv P b pre suf α w d).1.2 =
      qwt P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2 := by
  rw [qwt_eq_sum, qwt_eq_sum, sum_del_eq pre suf α (negRoot P α)]
  simp only [qwtStep_eq_map, (delEquiv_qwtStepMap_pair_zero P b P.root d).1,
    (delEquiv_qwtStepMap_pair_zero P b P.root d).2, add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ delEquiv_qwtStepMap_embed P b P.root d t

/-- `delEquiv` preserves `qwtCoroot`. -/
theorem delEquiv_qwtCoroot {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    qwtCoroot P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1
        (delEquiv P b pre suf α w d).1.2 =
      qwtCoroot P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2 := by
  rw [qwtCoroot_eq_sum, qwtCoroot_eq_sum, sum_del_eq pre suf α (negRoot P α)]
  simp only [qwtCorootStep_eq_map, (delEquiv_qwtStepMap_pair_zero P b P.coroot d).1,
    (delEquiv_qwtStepMap_pair_zero P b P.coroot d).2, add_zero]
  exact Finset.sum_congr rfl fun t _ ↦ delEquiv_qwtStepMap_embed P b P.coroot d t

/-- Per-step multiplicative sign factor `±1` of a decorated walk at step `t`. -/
noncomputable def walkSignFactor (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  @ite ℤ (t ∈ stepSet P Γ ws ∧ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
    (Classical.propDecidable _) (-1)
    (@ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1) 1)

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- Definitional unfolding of `walkSignFactor`. -/
lemma walkSignFactor_def (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) (t : Fin Γ.length) :
    walkSignFactor P b Γ ws bb t =
      @ite ℤ (t ∈ stepSet P Γ ws ∧ b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
        (Classical.propDecidable _) (-1)
        (@ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _) (-1) 1) :=
  (rfl)

/-- On any quantum walk, `walkSign` factors as the product of `walkSignFactor` over all steps. -/
theorem walkSign_eq_prod {Γ : List ι} {w : P.weylGroup}
    {ws : Fin (Γ.length + 1) → P.weylGroup} (hws : IsQuantumWalk P b Γ w ws)
    (bb : Fin Γ.length → Bool) :
    walkSign P b Γ ws bb = ∏ t : Fin Γ.length, walkSignFactor P b Γ ws bb t := by
  classical
  rw [walkSign_eq_step_pos P b hws bb]
  have h1 : (∏ _t ∈ @Finset.filter _ (fun t : Fin Γ.length ↦
      b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]))
      (Classical.decPred _) (stepSet P Γ ws), (-1 : ℤ)) =
      ∏ t : Fin Γ.length, if t ∈ stepSet P Γ ws ∧
        b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) then (-1 : ℤ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext t; simp) fun _ _ ↦ rfl
  have h2 : (∏ t ∈ staySimpleSet P b Γ ws, if bb t then (-1 : ℤ) else 1) =
      ∏ t : Fin Γ.length, if t ∈ staySimpleSet P b Γ ws ∧ bb t = true then (-1 : ℤ) else 1 := by
    conv_lhs =>
      rw [show staySimpleSet P b Γ ws = Finset.univ.filter (fun t ↦ t ∈ staySimpleSet P b Γ ws) by
        ext; simp, Finset.prod_filter]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases hs : t ∈ staySimpleSet P b Γ ws <;> cases hb : bb t <;> simp [hs]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  dsimp only [walkSignFactor]
  by_cases hst : t ∈ stepSet P Γ ws
  · have hns : t ∉ staySimpleSet P b Γ ws :=
      Finset.disjoint_left.mp (disjoint_stepSet_staySimpleSet P b Γ ws) hst
    by_cases hp : b.IsPos (P.weylGroupToPerm (ws t.castSucc)⁻¹ Γ[t]) <;> simp [hst, hns]
  · by_cases hs : t ∈ staySimpleSet P b Γ ws ∧ bb t = true <;> simp [hst, hs]

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- Congruence of `walkSignFactor` across steps with matching step/stay memberships, entry vertex,
root, and decoration bit. -/
theorem walkSignFactor_congr {Γ₁ Γ₂ : List ι}
    {ws₁ : Fin (Γ₁.length + 1) → P.weylGroup} {bb₁ : Fin Γ₁.length → Bool} {t₁ : Fin Γ₁.length}
    {ws₂ : Fin (Γ₂.length + 1) → P.weylGroup} {bb₂ : Fin Γ₂.length → Bool} {t₂ : Fin Γ₂.length}
    (hstep : t₁ ∈ stepSet P Γ₁ ws₁ ↔ t₂ ∈ stepSet P Γ₂ ws₂)
    (hstay : t₁ ∈ staySimpleSet P b Γ₁ ws₁ ↔ t₂ ∈ staySimpleSet P b Γ₂ ws₂)
    (hcs : ws₁ t₁.castSucc = ws₂ t₂.castSucc) (hroot : Γ₁[t₁] = Γ₂[t₂]) (hb : bb₁ t₁ = bb₂ t₂) :
    walkSignFactor P b Γ₁ ws₁ bb₁ t₁ = walkSignFactor P b Γ₂ ws₂ bb₂ t₂ := by
  dsimp only [walkSignFactor]
  by_cases h1 : t₁ ∈ stepSet P Γ₁ ws₁ ∧ b.IsPos (P.weylGroupToPerm (ws₁ t₁.castSucc)⁻¹ Γ₁[t₁])
  · have h2 : t₂ ∈ stepSet P Γ₂ ws₂ ∧ b.IsPos (P.weylGroupToPerm (ws₂ t₂.castSucc)⁻¹ Γ₂[t₂]) :=
      ⟨hstep.mp h1.1, by rw [← hcs, ← hroot]; exact h1.2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ (t₂ ∈ stepSet P Γ₂ ws₂ ∧ b.IsPos (P.weylGroupToPerm (ws₂ t₂.castSucc)⁻¹ Γ₂[t₂])) :=
      fun h ↦ h1 ⟨hstep.mpr h.1, by rw [hcs, hroot]; exact h.2⟩
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases h3 : t₁ ∈ staySimpleSet P b Γ₁ ws₁ ∧ bb₁ t₁ = true
    · have h4 : t₂ ∈ staySimpleSet P b Γ₂ ws₂ ∧ bb₂ t₂ = true := ⟨hstay.mp h3.1, hb ▸ h3.2⟩
      rw [ite_eq_left h3, ite_eq_left h4]
    · have h4 : ¬ (t₂ ∈ staySimpleSet P b Γ₂ ws₂ ∧ bb₂ t₂ = true) :=
        fun h ↦ h3 ⟨hstay.mpr h.1, hb.symm ▸ h.2⟩
      rw [ite_eq_right h3, ite_eq_right h4]

/-- `delEquiv` preserves `walkSign`. -/
theorem delEquiv_walkSign {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) :
    walkSign P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1
        (delEquiv P b pre suf α w d).1.2 =
      walkSign P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2 := by
  have hd_qw := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have he_qw := ((isDecoratedWalk_iff P b _ w _ _).mp (delEquiv P b pre suf α w d).2).1
  rw [walkSign_eq_prod P b he_qw, walkSign_eq_prod P b hd_qw,
    prod_del_eq pre suf α (negRoot P α)]
  have hns := delEquiv_not_mem_stepSet_pair P b d
  have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false := d.2.2.2.1
  have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false := d.2.2.2.2
  simp only [show walkSignFactor P b _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = 1 by
      simp [walkSignFactor, hns.1, hb0],
    show walkSignFactor P b _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = 1 by
      simp [walkSignFactor, hns.2, hb1], mul_one]
  refine Finset.prod_congr rfl fun t _ ↦ walkSignFactor_congr P b
    (delEquiv_stepSet_iff P b d t) (delEquiv_staySimpleSet_iff P b d t)
    (ws_delVtx_castSucc pre suf α (negRoot P α) d.1.1.1 d.2.2.1 t)
    (getElem_delEmbed pre suf α (negRoot P α) t).symm rfl

private lemma delEquiv_qwtCorootPrefix_embed {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (d : delGoodSet P b pre suf α w) (t : Fin (pre ++ suf).length) :
    qwtCorootPrefix P b (pre ++ suf) (delEquiv P b pre suf α w d).1.1
        (delEquiv P b pre suf α w d).1.2 (t.1 + 1) =
      qwtCorootPrefix P b (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2
        ((delEmbed pre suf α (negRoot P α) t).1 + 1) := by
  classical
  rw [qwtCorootPrefix_def, qwtCorootPrefix_def, Finset.sum_filter, Finset.sum_filter,
    sum_del_eq pre suf α (negRoot P α)]
  have hpz := delEquiv_qwtStepMap_pair_zero P b P.coroot d
  simp only [qwtCorootStep_eq_map, hpz.1, hpz.2, ite_self, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt_iff : j.1 < t.1 + 1 ↔
      (delEmbed pre suf α (negRoot P α) j).1 < (delEmbed pre suf α (negRoot P α) t).1 + 1 := by
    rw [delEmbed_val, delEmbed_val]; split_ifs <;> omega
  simp only [hlt_iff, delEquiv_qwtStepMap_embed P b P.coroot d j]

end DeletionBijection

section DeletionBijectionWeightDeg

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Per-step additive summand of `walkDeg'` at step `t`. -/
noncomputable def walkDeg'Term (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (t : Fin Γ.length) : ℤ :=
  intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1)) -
    (@ite ℤ (t ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
      (rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0) -
    (@ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _)
      ((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0)

/-- Definitional unfolding of `walkDeg'Term`. -/
lemma walkDeg'Term_def (lam : M) (Γ : List ι)
    (ws : Fin (Γ.length + 1) → P.weylGroup) (bb : Fin Γ.length → Bool) (t : Fin Γ.length) :
    walkDeg'Term P b lam Γ ws bb t =
      intPairing P (wtStep P b lam Γ ws t) (qwtCorootPrefix P b Γ ws bb (t.1 + 1)) -
        (@ite ℤ (t ∈ downStepSet P b Γ ws) (Classical.propDecidable _)
          (rootSign P b Γ[t] * (AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0) -
        (@ite ℤ (t ∈ staySimpleSet P b Γ ws ∧ bb t = true) (Classical.propDecidable _)
          ((AlcovePath.alcoveStepCoLevels P b lam Γ)[t.1]'(by simp)) 0) := (rfl)

/-- Congruence of `walkDeg'Term` across steps with matching `wtStep`, `qwtCorootPrefix`,
`downStepSet`/`staySimpleSet` memberships, root, decoration bit, and colevel. -/
theorem walkDeg'Term_congr {lam : M} {Γ₁ Γ₂ : List ι}
    {ws₁ : Fin (Γ₁.length + 1) → P.weylGroup} {bb₁ : Fin Γ₁.length → Bool} {t₁ : Fin Γ₁.length}
    {ws₂ : Fin (Γ₂.length + 1) → P.weylGroup} {bb₂ : Fin Γ₂.length → Bool} {t₂ : Fin Γ₂.length}
    (hwt : wtStep P b lam Γ₁ ws₁ t₁ = wtStep P b lam Γ₂ ws₂ t₂)
    (hpref : qwtCorootPrefix P b Γ₁ ws₁ bb₁ (t₁.1 + 1) =
      qwtCorootPrefix P b Γ₂ ws₂ bb₂ (t₂.1 + 1))
    (hdown : t₁ ∈ downStepSet P b Γ₁ ws₁ ↔ t₂ ∈ downStepSet P b Γ₂ ws₂)
    (hstay : t₁ ∈ staySimpleSet P b Γ₁ ws₁ ↔ t₂ ∈ staySimpleSet P b Γ₂ ws₂)
    (hroot : Γ₁[t₁] = Γ₂[t₂]) (hb : bb₁ t₁ = bb₂ t₂)
    (hcol : (AlcovePath.alcoveStepCoLevels P b lam Γ₁)[t₁.1]'(by simp) =
      (AlcovePath.alcoveStepCoLevels P b lam Γ₂)[t₂.1]'(by simp)) :
    walkDeg'Term P b lam Γ₁ ws₁ bb₁ t₁ = walkDeg'Term P b lam Γ₂ ws₂ bb₂ t₂ := by
  dsimp only [walkDeg'Term]; rw [hwt, hpref]; congr 1
  · congr 1
    by_cases hd1 : t₁ ∈ downStepSet P b Γ₁ ws₁
    · simp only [hd1, hdown.mp hd1, ↓reduceIte, hroot, hcol]
    · simp only [hd1, mt hdown.mpr hd1, ↓reduceIte]
  · by_cases hs1 : t₁ ∈ staySimpleSet P b Γ₁ ws₁ ∧ bb₁ t₁ = true
    · have hs2 : t₂ ∈ staySimpleSet P b Γ₂ ws₂ ∧ bb₂ t₂ = true := ⟨hstay.mp hs1.1, hb ▸ hs1.2⟩
      rw [ite_eq_left hs1, ite_eq_left hs2, hcol]
    · have hs2 : ¬ (t₂ ∈ staySimpleSet P b Γ₂ ws₂ ∧ bb₂ t₂ = true) :=
        fun h ↦ hs1 ⟨hstay.mpr h.1, hb.symm ▸ h.2⟩
      rw [ite_eq_right hs1, ite_eq_right hs2]

/-- `walkDeg'` decomposes as the sum of `walkDeg'Term` over all steps. -/
theorem walkDeg'_eq_sum (lam : M) (Γ : List ι) (ws : Fin (Γ.length + 1) → P.weylGroup)
    (bb : Fin Γ.length → Bool) :
    walkDeg' P b lam Γ ws bb = ∑ t : Fin Γ.length, walkDeg'Term P b lam Γ ws bb t := by
  classical
  rw [walkDeg'_def]; simp only [walkDeg'Term, Finset.sum_sub_distrib]; congr 1
  · congr 1
    conv_lhs =>
      rw [show downStepSet P b Γ ws = Finset.univ.filter (fun t ↦ t ∈ downStepSet P b Γ ws) by
        ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hd : t ∈ downStepSet P b Γ ws <;> simp only [hd, ↓reduceIte]
  · conv_lhs =>
      rw [show staySimpleSet P b Γ ws = Finset.univ.filter (fun t ↦ t ∈ staySimpleSet P b Γ ws) by
        ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hs : t ∈ staySimpleSet P b Γ ws <;> cases hb : bb t <;> simp [hs]

private lemma delEquiv_wtStep_pair_zero {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup} (d : delGoodSet P b pre suf α w) :
    wtStep P b lam (pre ++ [α, negRoot P α] ++ suf) d.1.1.1
        (delIdx0 pre suf α (negRoot P α)) = 0 ∧
    wtStep P b lam (pre ++ [α, negRoot P α] ++ suf) d.1.1.1
        (delIdx1 pre suf α (negRoot P α)) = 0 := by
  have hd_qw := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have hns := delEquiv_not_mem_stepSet_pair P b d
  refine ⟨?_, ?_⟩ <;> rw [wtStep_eq P b hd_qw hlam] <;> simp [hns.1, hns.2]

variable [Archimedean R] [P.IsIrreducible]

private lemma delEquiv_wtStep_embed {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (d : delGoodSet P b pre suf α w) (t : Fin (pre ++ suf).length) :
    wtStep P b lam (pre ++ suf) (delEquiv P b pre suf α w d).1.1 t =
      wtStep P b lam (pre ++ [α, negRoot P α] ++ suf) d.1.1.1
        (delEmbed pre suf α (negRoot P α) t) := by
  have hd_qw := ((isDecoratedWalk_iff P b _ w _ _).mp d.1.2).1
  have he_qw := ((isDecoratedWalk_iff P b _ w _ _).mp (delEquiv P b pre suf α w d).2).1
  rw [wtStep_eq P b he_qw hlam t, wtStep_eq P b hd_qw hlam (delEmbed pre suf α (negRoot P α) t),
    delEquiv_stepSet_iff P b d t, ← getElem_delEmbed pre suf α (negRoot P α) t,
    getElem_alcoveStepCoLevels_deletion_embed P b hΓ t]
  simp only [delEquiv, Equiv.coe_fn_mk, ws_delVtx_castSucc pre suf α _ _ d.2.2.1]
  split_ifs <;> rfl

/-- `delEquiv` preserves `walkWt` along an alcove path `pre ++ [α, -α] ++ suf ∈ AP(λ)`. -/
theorem delEquiv_walkWt {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (d : delGoodSet P b pre suf α w) :
    walkWt P b lam (pre ++ suf) (delEquiv P b pre suf α w d).1.1 =
      walkWt P b lam (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 := by
  rw [walkWt_eq_sum, walkWt_eq_sum, sum_del_eq pre suf α (negRoot P α),
    (delEquiv_wtStep_pair_zero P b hlam d).1, (delEquiv_wtStep_pair_zero P b hlam d).2,
    add_zero, add_zero,
    show (delEquiv P b pre suf α w d).1.1 0 = d.1.1.1 0 by
      simp only [delEquiv, Equiv.coe_fn_mk, delVtx_zero]]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ delEquiv_wtStep_embed P b hlam hΓ d t

/-- `delEquiv` preserves `walkDeg` along an alcove path `pre ++ [α, -α] ++ suf ∈ AP(λ)`. -/
theorem delEquiv_walkDeg {lam : M} (hlam : lam ∈ P.weightLattice)
    {pre suf : List ι} {α : ι} {w : P.weylGroup}
    (hΓ : AlcovePath.IsAlcovePath P b lam (pre ++ [α, negRoot P α] ++ suf))
    (d : delGoodSet P b pre suf α w) :
    walkDeg P b lam (pre ++ suf) (delEquiv P b pre suf α w d).1.1
        (delEquiv P b pre suf α w d).1.2 =
      walkDeg P b lam (pre ++ [α, negRoot P α] ++ suf) d.1.1.1 d.1.1.2 := by
  rw [walkDeg_def, walkDeg_def, delEquiv_qwt P b d, delEquiv_qwtCoroot P b d]; congr 1
  rw [walkDeg'_eq_sum, walkDeg'_eq_sum, sum_del_eq pre suf α (negRoot P α)]
  have hns := delEquiv_not_mem_stepSet_pair P b d
  have hnd0 : delIdx0 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
    fun h ↦ hns.1 (downStepSet_subset_stepSet P b _ d.1.1.1 h)
  have hnd1 : delIdx1 pre suf α (negRoot P α) ∉ downStepSet P b _ d.1.1.1 :=
    fun h ↦ hns.2 (downStepSet_subset_stepSet P b _ d.1.1.1 h)
  have hwt0 := delEquiv_wtStep_pair_zero P b hlam d
  have hb0 : d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = false := d.2.2.2.1
  have hb1 : d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = false := d.2.2.2.2
  simp only [show walkDeg'Term P b lam _ d.1.1.1 d.1.1.2 (delIdx0 pre suf α (negRoot P α)) = 0 by
      simp [walkDeg'Term, hwt0.1, hnd0, hb0],
    show walkDeg'Term P b lam _ d.1.1.1 d.1.1.2 (delIdx1 pre suf α (negRoot P α)) = 0 by
      simp [walkDeg'Term, hwt0.2, hnd1, hb1], add_zero]
  refine Finset.sum_congr rfl fun t _ ↦ walkDeg'Term_congr P b
    (delEquiv_wtStep_embed P b hlam hΓ d t) (delEquiv_qwtCorootPrefix_embed P b d t)
    (delEquiv_downStepSet_iff P b d t) (delEquiv_staySimpleSet_iff P b d t)
    (getElem_delEmbed pre suf α (negRoot P α) t).symm rfl
    (getElem_alcoveStepCoLevels_deletion_embed P b hΓ t).symm

end DeletionBijectionWeightDeg

end RootPairing.SemiInfiniteFlag
