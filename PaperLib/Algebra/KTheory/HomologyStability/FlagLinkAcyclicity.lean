/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting

/-!
# Flag-Complex Bad-Vertex Join/Link Acyclicity Induction

Following W. van der Kallen (*Invent. Math.* **60** (1980), 269–295) and R. M. Charney
(*Invent. Math.* **56** (1980), 1–17), this module proves under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the chain-level bad-vertex join/link
induction theorem for ordered flag simplicial complexes (`FlagSimplex`, `FlagComplex`,
`SubFlagComplex`, `GoodLink`, and `flagComplex_isAugmentedAcyclic_of_goodLink`).
-/

public noncomputable section

open PaperLib.Algebra.KTheory.HomologyStability.DedekindTransversalSplitting
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.HomologyStability.FlagLinkAcyclicity

universe u

/-! ### 1. Ordered Flag Simplicial Complexes and Good Links -/

/-- Ordered `p`-simplex in a flag complex on vertex type `V` with compatibility relation `compat`
(`\label{def:hs-ofla-flag}`). -/
@[ext]
structure FlagSimplex (V : Type u) (compat : V → V → Prop) (p : ℕ) where
  /-- Ordered `(p + 1)`-tuple of vertices. -/
  verts : Fin (p + 1) → V
  /-- Pairwise compatibility of distinct slots. -/
  pairwise : ∀ a b : Fin (p + 1), a ≠ b → compat (verts a) (verts b)

/-- Ordered flag simplicial complex `FlagComplex V compat` (`\label{def:hs-ofla-flag}`). -/
@[expose] def FlagComplex (V : Type u) (compat : V → V → Prop) : OrderedSimplicialComplex.{u} where
  simplex p := FlagSimplex V compat p
  face i σ :=
    { verts := σ.verts ∘ i.succAbove
      pairwise := fun a b hab ↦
        σ.pairwise _ _ ((Fin.strictMono_succAbove i).injective.ne hab) }
  face_comp_succ {p i j} hij σ := by
    ext a; refine congrArg σ.verts (Fin.ext ?_)
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    have hij_val : (i : ℕ) ≤ (j : ℕ) := hij
    by_cases ha1 : (a : ℕ) < (i : ℕ)
    · simp [ha1, show (a : ℕ) < (j : ℕ) + 1 by omega, show (a : ℕ) < (j : ℕ) by omega]
    · by_cases ha3 : (a : ℕ) < (j : ℕ)
      · simp [ha1, ha3, show (a : ℕ) + 1 < (j : ℕ) + 1 by omega]
      · simp [ha1, ha3, show ¬ (a : ℕ) + 1 < (j : ℕ) + 1 by omega,
          show ¬ (a : ℕ) + 1 < (i : ℕ) by omega]

/-- Induced subcomplex of `FlagComplex V compat` on vertices satisfying `P`
(`\label{def:hs-ofla-flag}`). -/
@[expose] def SubFlagComplex (V : Type u) (compat : V → V → Prop) (P : V → Prop) :
    OrderedSimplicialComplex.{u} :=
  FlagComplex { v : V // P v } (fun x y ↦ compat x.1 y.1)

/-- Good link of a tuple `σ : Fin m → V` inside `FlagComplex V compat` with good predicate `G`
(`\label{def:hs-ofla-flag}`). -/
@[expose] def GoodLink (V : Type u) (compat : V → V → Prop) (G : V → Prop) {m : ℕ}
    (σ : Fin m → V) : OrderedSimplicialComplex.{u} :=
  SubFlagComplex V compat (fun v ↦ G v ∧ ∀ i : Fin m, compat v (σ i))

/-! ### 2. Bad-Vertex Weight Statistics and Join Combinatorics -/

private def badCount {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ ¬ G (f i)).card

private def firstBad {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun i : Fin n ↦ ¬ G (f i)).Nonempty then
    ((Finset.univ.filter fun i : Fin n ↦ ¬ G (f i)).min' h).val
  else n

private def tailGoodCount {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) : ℕ :=
  (n - firstBad G f) - badCount G f

private theorem firstBad_le {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) :
    firstBad G f ≤ n := by
  classical
  unfold firstBad; split_ifs with h
  · exact le_of_lt ((Finset.univ.filter fun i : Fin n ↦ ¬ G (f i)).min' h).isLt
  · exact le_rfl

private theorem good_of_lt_firstBad {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) {i : Fin n}
    (hi : i.val < firstBad G f) : G (f i) := by
  classical
  by_contra hng
  have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ ¬ G (f j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hng⟩
  have hle := Finset.min'_le _ i hmem
  have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ G (f j)).Nonempty := ⟨i, hmem⟩
  unfold firstBad at hi; simp only [hne, ↓reduceDIte] at hi; omega

private theorem not_good_firstBad {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V)
    (h : firstBad G f < n) : ¬ G (f ⟨firstBad G f, h⟩) := by
  classical
  unfold firstBad at h ⊢; split_ifs at h with hne
  · have hng := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have heq : (⟨((Finset.univ.filter fun j : Fin n ↦ ¬ G (f j)).min' hne).val, h⟩ : Fin n) =
        (Finset.univ.filter fun j : Fin n ↦ ¬ G (f j)).min' hne := Fin.ext rfl
    simp only [hne, ↓reduceDIte]; rwa [heq]
  · omega

private theorem firstBad_eq_zero_of_not_good {V : Type u} {n : ℕ} (G : V → Prop) (hn : 1 ≤ n)
    (f : Fin n → V) (h0 : ¬ G (f ⟨0, hn⟩)) : firstBad G f = 0 := by
  classical
  have hmem : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter fun j : Fin n ↦ ¬ G (f j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
  have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ G (f j)).Nonempty := ⟨⟨0, hn⟩, hmem⟩
  unfold firstBad; simp only [hne, ↓reduceDIte]
  exact Nat.le_zero.mp (Finset.min'_le _ (⟨0, hn⟩ : Fin n) hmem)

private theorem val_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp

private theorem badCount_le_sub_firstBad {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) :
    badCount G f ≤ n - firstBad G f := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬ G (f i)) ⊆
      Finset.univ.filter fun i : Fin n ↦ firstBad G f ≤ i.val := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      by_contra hlt
      exact (Finset.mem_filter.mp hi).2 (good_of_lt_firstBad G f (Nat.lt_of_not_ge hlt))⟩
  let fEmb : Fin (n - firstBad G f) → Fin n :=
    fun j ↦ ⟨firstBad G f + j.val, by have := firstBad_le G f; omega⟩
  have hfEmb : Function.Injective fEmb :=
    fun _ _ hab ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))
  let e : Fin (n - firstBad G f) ↪ Fin n := ⟨fEmb, hfEmb⟩
  have heq : (Finset.univ.filter fun i : Fin n ↦ firstBad G f ≤ i.val) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e,
      Function.Embedding.coeFn_mk, fEmb]
    exact ⟨fun hi ↦ ⟨⟨i.val - firstBad G f, by omega⟩, Fin.ext (by dsimp only; omega)⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_add_right _ _⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [heq, Finset.card_map, Finset.card_univ,
    Fintype.card_fin])

private theorem badCount_add_tailGoodCount {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) :
    badCount G f + tailGoodCount G f = n - firstBad G f := by
  unfold tailGoodCount; have := badCount_le_sub_firstBad G f; omega

private theorem firstBad_eq_sub {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin n → V) :
    firstBad G f = n - (badCount G f + tailGoodCount G f) := by
  have := firstBad_le G f; have := badCount_add_tailGoodCount G f; omega

private theorem badCount_succAbove_of_not_good {V : Type u} {n : ℕ} (G : V → Prop)
    (f : Fin (n + 1) → V) {i : Fin (n + 1)} (hi : ¬ G (f i)) :
    badCount G (f ∘ i.succAbove) + 1 = badCount G f := by
  classical
  unfold badCount
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ G (f j)
  let T := Finset.univ.filter fun j : Fin n ↦ ¬ G (f (i.succAbove j))
  have hmap : T.map ⟨i.succAbove, (Fin.strictMono_succAbove i).injective⟩ = S.erase i := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_erase, S, T]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ ⟨Fin.succAbove_ne i j, hj⟩,
      fun ⟨hxi, hx⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hxi; ⟨j, hj ▸ hx, hj⟩⟩
  change T.card + 1 = S.card
  rw [← Finset.card_map ⟨i.succAbove, (Fin.strictMono_succAbove i).injective⟩, hmap,
    Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]

private theorem badCount_succAbove_of_good {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin (n + 1) → V)
    {i : Fin (n + 1)} (hi : G (f i)) : badCount G (f ∘ i.succAbove) = badCount G f := by
  classical
  unfold badCount
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ ¬ G (f j)
  let T := Finset.univ.filter fun j : Fin n ↦ ¬ G (f (i.succAbove j))
  have hmap : T.map ⟨i.succAbove, (Fin.strictMono_succAbove i).injective⟩ = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, S, T]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ hj, fun hx ↦
      let ⟨j, hj⟩ := Fin.exists_succAbove_eq (show x ≠ i from fun h ↦ hx (h ▸ hi))
      ⟨j, hj ▸ hx, hj⟩⟩
  change T.card = S.card; rw [← hmap, Finset.card_map]

private theorem firstBad_succAbove_of_gt {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin (n + 1) → V)
    {i : Fin (n + 1)} (_hpos : 0 < badCount G f) (hi_gt : firstBad G f < i.val) :
    firstBad G (f ∘ i.succAbove) = firstBad G f := by
  classical
  have hlt : firstBad G f < n + 1 := by have := badCount_le_sub_firstBad G f; omega
  let j₀ : Fin n := ⟨firstBad G f, by omega⟩
  have hj₀_eq : i.succAbove j₀ = ⟨firstBad G f, hlt⟩ :=
    Fin.ext (by rw [val_succAbove]; dsimp only [j₀]; split_ifs; omega)
  have hmem : j₀ ∈ Finset.univ.filter fun j : Fin n ↦ ¬ G ((f ∘ i.succAbove) j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
      rw [Function.comp_apply, hj₀_eq]; exact not_good_firstBad G f hlt⟩
  have hle : firstBad G (f ∘ i.succAbove) ≤ firstBad G f := by
    have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ G ((f ∘ i.succAbove) j)).Nonempty := ⟨j₀, hmem⟩
    unfold firstBad; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ j₀ hmem
  have hge : firstBad G f ≤ firstBad G (f ∘ i.succAbove) := by
    by_contra hcontra
    exact not_good_firstBad G (f ∘ i.succAbove) (by omega) (good_of_lt_firstBad G f (by
      rw [val_succAbove]; dsimp only; split_ifs <;> omega))
  omega

private theorem firstBad_succAbove_of_lt {V : Type u} {n : ℕ} (G : V → Prop) (f : Fin (n + 1) → V)
    {i : Fin (n + 1)} (hpos : 0 < badCount G f) (hi_lt : i.val < firstBad G f) :
    firstBad G (f ∘ i.succAbove) + 1 = firstBad G f := by
  classical
  have hlt : firstBad G f < n + 1 := by have := badCount_le_sub_firstBad G f; omega
  let j₀ : Fin n := ⟨firstBad G f - 1, by omega⟩
  have hj₀_eq : i.succAbove j₀ = ⟨firstBad G f, hlt⟩ :=
    Fin.ext (by rw [val_succAbove]; dsimp only [j₀]; split_ifs <;> omega)
  have hmem : j₀ ∈ Finset.univ.filter fun j : Fin n ↦ ¬ G ((f ∘ i.succAbove) j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by
      rw [Function.comp_apply, hj₀_eq]; exact not_good_firstBad G f hlt⟩
  have hle : firstBad G (f ∘ i.succAbove) ≤ firstBad G f - 1 := by
    have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ G ((f ∘ i.succAbove) j)).Nonempty := ⟨j₀, hmem⟩
    unfold firstBad; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ j₀ hmem
  have hge : firstBad G f - 1 ≤ firstBad G (f ∘ i.succAbove) := by
    by_contra hcontra
    exact not_good_firstBad G (f ∘ i.succAbove) (by omega) (good_of_lt_firstBad G f (by
      rw [val_succAbove]; dsimp only; split_ifs <;> omega))
  omega

private theorem tailGoodCount_succAbove_of_good_gt {V : Type u} {n : ℕ} (G : V → Prop)
    (f : Fin (n + 1) → V) {i : Fin (n + 1)} (hi : G (f i)) (hpos : 0 < badCount G f)
    (hi_gt : firstBad G f < i.val) :
    tailGoodCount G (f ∘ i.succAbove) + 1 = tailGoodCount G f := by
  have := badCount_succAbove_of_good G f hi; have := firstBad_succAbove_of_gt G f hpos hi_gt
  have := badCount_add_tailGoodCount G f; have := badCount_add_tailGoodCount G (f ∘ i.succAbove)
  omega

private theorem tailGoodCount_succAbove_of_good_lt {V : Type u} {n : ℕ} (G : V → Prop)
    (f : Fin (n + 1) → V) {i : Fin (n + 1)} (hi : G (f i)) (hpos : 0 < badCount G f)
    (hi_lt : i.val < firstBad G f) :
    tailGoodCount G (f ∘ i.succAbove) = tailGoodCount G f := by
  have := badCount_succAbove_of_good G f hi; have := firstBad_succAbove_of_lt G f hpos hi_lt
  have := badCount_add_tailGoodCount G f; have := badCount_add_tailGoodCount G (f ∘ i.succAbove)
  omega

private def joinCast {V : Type u} {k m n : ℕ} (h : k + m = n) (α : Fin k → V) (β : Fin m → V) :
    Fin n → V :=
  fun i ↦ Fin.append α β (Fin.cast h.symm i)

private theorem joinCast_left {V : Type u} {k m n : ℕ} (h : k + m = n) (α : Fin k → V)
    (β : Fin m → V) (a : Fin k) : joinCast h α β ⟨a.val, by omega⟩ = α a := by
  unfold joinCast; rw [show Fin.cast h.symm ⟨a.val, by omega⟩ = Fin.castAdd m a from Fin.ext rfl,
    Fin.append_left]

private theorem joinCast_right {V : Type u} {k m n : ℕ} (h : k + m = n) (α : Fin k → V)
    (β : Fin m → V) (b : Fin m) : joinCast h α β ⟨k + b.val, by omega⟩ = β b := by
  unfold joinCast; rw [show Fin.cast h.symm ⟨k + b.val, by omega⟩ = Fin.natAdd k b from Fin.ext rfl,
    Fin.append_right]

private theorem joinCast_of_ge {V : Type u} {k m n : ℕ} (h : k + m = n) (α : Fin k → V)
    (β : Fin m → V) {i : Fin n} (hi : k ≤ i.val) :
    joinCast h α β i = β ⟨i.val - k, by omega⟩ :=
  (congrArg (joinCast h α β) (Fin.ext (by dsimp only; omega) :
    i = ⟨k + (i.val - k), by omega⟩)).trans (joinCast_right h α β ⟨i.val - k, by omega⟩)

private def joinLinkSimplex {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) (G : V → Prop) {d m n : ℕ}
    (h : (d + 1) + m = n + 1) (σ : Fin m → V)
    (hσ : ∀ a b : Fin m, a ≠ b → compat (σ a) (σ b))
    (ρ : (GoodLink V compat G σ).simplex d) : (FlagComplex V compat).simplex n where
  verts := joinCast h (fun a ↦ (ρ.verts a).1) σ
  pairwise a b hab := by
    by_cases ha : a.val < d + 1 <;> by_cases hb : b.val < d + 1
    · rw [joinCast_left h _ _ ⟨a.val, ha⟩, joinCast_left h _ _ ⟨b.val, hb⟩]
      exact ρ.pairwise _ _ (fun hne ↦ hab (Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) hne)))
    · rw [joinCast_left h _ _ ⟨a.val, ha⟩, joinCast_of_ge h _ _ (Nat.le_of_not_lt hb)]
      exact (ρ.verts ⟨a.val, ha⟩).2.2 _
    · rw [joinCast_of_ge h _ _ (Nat.le_of_not_lt ha), joinCast_left h _ _ ⟨b.val, hb⟩]
      exact hsymm _ _ ((ρ.verts ⟨b.val, hb⟩).2.2 _)
    · rw [joinCast_of_ge h _ _ (Nat.le_of_not_lt ha), joinCast_of_ge h _ _ (Nat.le_of_not_lt hb)]
      exact hσ _ _ (fun hne ↦ hab (Fin.ext (by
        have := congrArg Fin.val hne; dsimp only at this; omega)))

private theorem joinLinkSimplex_injective {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) (G : V → Prop) {d m n : ℕ}
    (h : (d + 1) + m = n + 1) (σ : Fin m → V)
    (hσ : ∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) :
    Function.Injective (joinLinkSimplex hsymm G h σ hσ) := fun ρ₁ ρ₂ heq ↦ by
  apply FlagSimplex.ext; funext a; apply Subtype.ext
  have h1 := congrArg (fun τ : (FlagComplex V compat).simplex n ↦ τ.verts ⟨a.val, by omega⟩) heq
  dsimp only [joinLinkSimplex] at h1
  rwa [joinCast_left h, joinCast_left h] at h1

private theorem firstBad_joinCast {V : Type u} {k m n : ℕ} (G : V → Prop) (h : k + m = n)
    (hm : 1 ≤ m) (α : Fin k → V) (β : Fin m → V) (hα : ∀ a : Fin k, G (α a))
    (hβ0 : ¬ G (β ⟨0, hm⟩)) : firstBad G (joinCast h α β) = k := by
  classical
  let j₀ : Fin n := ⟨k, by omega⟩
  have hng0 : ¬ G (joinCast h α β j₀) := by
    have : joinCast h α β j₀ = β ⟨0, hm⟩ := by simpa using joinCast_right h α β ⟨0, hm⟩
    rwa [this]
  have hmem : j₀ ∈ Finset.univ.filter fun j : Fin n ↦ ¬ G (joinCast h α β j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hng0⟩
  have hle : firstBad G (joinCast h α β) ≤ k := by
    have hne : (Finset.univ.filter fun j : Fin n ↦ ¬ G (joinCast h α β j)).Nonempty := ⟨j₀, hmem⟩
    unfold firstBad; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ j₀ hmem
  have hge : k ≤ firstBad G (joinCast h α β) := by
    by_contra hlt
    have hng' := not_good_firstBad G (joinCast h α β) (by omega)
    rw [joinCast_left h α β ⟨firstBad G (joinCast h α β), by omega⟩] at hng'
    exact hng' (hα _)
  omega

private theorem badCount_joinCast {V : Type u} {k m n : ℕ} (G : V → Prop) (h : k + m = n)
    (α : Fin k → V) (β : Fin m → V) (hα : ∀ a : Fin k, G (α a)) :
    badCount G (joinCast h α β) = badCount G β := by
  classical
  unfold badCount
  let fEmb : Fin m → Fin n := fun b ↦ ⟨k + b.val, by omega⟩
  have hfEmb : Function.Injective fEmb :=
    fun _ _ hb ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val hb))
  let emb : Fin m ↪ Fin n := ⟨fEmb, hfEmb⟩
  have hmap : (Finset.univ.filter fun b : Fin m ↦ ¬ G (β b)).map emb =
      Finset.univ.filter fun j : Fin n ↦ ¬ G (joinCast h α β j) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk, fEmb]
    refine ⟨fun ⟨b, hb, hbj⟩ ↦ by subst hbj; rwa [joinCast_right h α β b], fun hj ↦ ?_⟩
    by_cases hjk : j.val < k
    · exact absurd (joinCast_left h α β ⟨j.val, hjk⟩ ▸ hα ⟨j.val, hjk⟩) hj
    · refine ⟨⟨j.val - k, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      rwa [joinCast_of_ge h α β (Nat.le_of_not_lt hjk)] at hj
  rw [← hmap, Finset.card_map]

private theorem joinCast_succAbove_left {V : Type u} {k m n : ℕ} (h : (k + 1) + m = n + 1)
    (α : Fin (k + 1) → V) (β : Fin m → V) (i : Fin (k + 1)) :
    joinCast h α β ∘ (⟨i.val, by omega⟩ : Fin (n + 1)).succAbove =
      joinCast (by omega : k + m = n) (α ∘ i.succAbove) β := by
  ext x
  by_cases hxk : x.val < k
  · have hlhs : (⟨i.val, by omega⟩ : Fin (n + 1)).succAbove x =
        ⟨(i.succAbove ⟨x.val, hxk⟩).val, by omega⟩ := Fin.ext (by rw [val_succAbove, val_succAbove])
    rw [Function.comp_apply, hlhs, joinCast_left h α β (i.succAbove ⟨x.val, hxk⟩),
      joinCast_left (by omega : k + m = n) (α ∘ i.succAbove) β ⟨x.val, hxk⟩]; rfl
  · have hlhs : (⟨i.val, by omega⟩ : Fin (n + 1)).succAbove x =
        ⟨(k + 1) + (x.val - k), by omega⟩ :=
      Fin.ext (by rw [val_succAbove]; dsimp; split_ifs <;> omega)
    rw [Function.comp_apply, hlhs, joinCast_right h α β ⟨x.val - k, by omega⟩,
      joinCast_of_ge (by omega : k + m = n) (α ∘ i.succAbove) β (Nat.le_of_not_lt hxk)]

/-! ### 3. Unified Cycle Cone, Weight-Step Elimination, and Join/Link Induction -/

private theorem finsupp_finset_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s

private theorem boundary_apply_eq_sum {X : OrderedSimplicialComplex.{u}} (p : ℕ)
    (z : X.chain (p + 1)) (η : X.simplex p) :
    (X.boundary p z) η = ∑ τ ∈ z.support, ∑ i : Fin (p + 2),
      (-1 : ℤ) ^ (i : ℕ) * Finsupp.single (X.face i τ) (z τ) η := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [X.boundary_single, finsupp_finset_sum_apply]; simp only [Finsupp.smul_apply, smul_eq_mul]

private theorem augment_eq_sum {X : OrderedSimplicialComplex.{u}} (z : X.chain 0) :
    X.augment z = ∑ τ ∈ z.support, z τ := by
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum]; exact Finset.sum_congr rfl fun τ _ ↦ X.augment_single τ (z τ)

private theorem badCount_cast {V : Type u} {m n : ℕ} (G : V → Prop) (h : m = n) (f : Fin m → V) :
    badCount G (fun j : Fin n ↦ f (Fin.cast h.symm j)) = badCount G f := by subst h; rfl

private theorem face_eq_top_weight_props {V : Type u} {compat : V → V → Prop} {G : V → Prop}
    {q' r s : ℕ} {z : (FlagComplex V compat).chain (q' + 1)}
    (hle : ∀ τ ∈ z.support, badCount G τ.verts ≤ r + 1)
    (htail : ∀ τ ∈ z.support, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s)
    {τ : (FlagComplex V compat).simplex (q' + 1)} (hτ : τ ∈ z.support)
    {i : Fin (q' + 2)} {η : (FlagComplex V compat).simplex q'}
    (hfi : (FlagComplex V compat).face i τ = η)
    (hη_bc : badCount G η.verts = r + 1) (hη_tg : tailGoodCount G η.verts = s) :
    G (τ.verts i) ∧ badCount G τ.verts = r + 1 ∧ i.val < firstBad G τ.verts ∧
      firstBad G τ.verts = firstBad G η.verts + 1 := by
  have hbc_comp : badCount G (τ.verts ∘ i.succAbove) = r + 1 := by
    simpa [FlagComplex, hη_bc] using
      congrArg (fun u : (FlagComplex V compat).simplex q' ↦ badCount G u.verts) hfi
  have htg_comp : tailGoodCount G (τ.verts ∘ i.succAbove) = s := by
    simpa [FlagComplex, hη_tg] using
      congrArg (fun u : (FlagComplex V compat).simplex q' ↦ tailGoodCount G u.verts) hfi
  have hfb_comp : firstBad G (τ.verts ∘ i.succAbove) = firstBad G η.verts := by
    simpa [FlagComplex] using
      congrArg (fun u : (FlagComplex V compat).simplex q' ↦ firstBad G u.verts) hfi
  have hGi : G (τ.verts i) := by
    by_contra hng
    have := badCount_succAbove_of_not_good G τ.verts hng
    have := hle τ hτ; omega
  have hτ_bc : badCount G τ.verts = r + 1 := by
    have := badCount_succAbove_of_good G τ.verts hGi; omega
  have hi_lt : i.val < firstBad G τ.verts := by
    by_contra hge
    have hi_gt : firstBad G τ.verts < i.val := by
      by_cases heq : i.val = firstBad G τ.verts
      · exfalso
        have hlt : firstBad G τ.verts < q' + 2 := by
          have := badCount_le_sub_firstBad G τ.verts; omega
        exact not_good_firstBad G τ.verts hlt ((Fin.ext heq : i = ⟨firstBad G τ.verts, hlt⟩) ▸ hGi)
      · omega
    have := tailGoodCount_succAbove_of_good_gt G τ.verts hGi (by omega) hi_gt
    have := htail τ hτ hτ_bc; omega
  have hfb_drop := firstBad_succAbove_of_lt G τ.verts (by omega) hi_lt
  exact ⟨hGi, hτ_bc, hi_lt, by omega⟩

private def IsCycle {X : OrderedSimplicialComplex.{u}} : (q : ℕ) → X.chain q → Prop
  | 0, z => X.augment z = 0
  | p + 1, z => X.boundary p z = 0

private theorem isCycle_sub_boundary {X : OrderedSimplicialComplex.{u}} (q : ℕ) {z : X.chain q}
    (hz : IsCycle q z) (w : X.chain (q + 1)) : IsCycle q (z - X.boundary q w) := by
  cases q with
  | zero =>
    change X.augment (z - X.boundary 0 w) = 0
    rw [map_sub, hz, ← LinearMap.comp_apply, X.augment_comp_boundary]; simp
  | succ p =>
    change X.boundary p (z - X.boundary (p + 1) w) = 0
    rw [map_sub, hz, ← LinearMap.comp_apply, X.boundary_comp_boundary]; simp

private theorem mem_range_of_all_good {V : Type u} {compat : V → V → Prop} {G : V → Prop} {x₀ : V}
    (hcone : ∀ v, G v → compat x₀ v) (hsymm : ∀ x y, compat x y → compat y x) (q : ℕ)
    (z : (FlagComplex V compat).chain q) (hz : IsCycle q z)
    (hgood : ∀ τ ∈ z.support, badCount G τ.verts = 0) :
    z ∈ LinearMap.range ((FlagComplex V compat).boundary q) := by
  classical
  let X := FlagComplex V compat
  have hall_good : ∀ τ ∈ z.support, ∀ a : Fin (q + 1), G (τ.verts a) := fun τ hτ a ↦ by
    have h0 := hgood τ hτ
    unfold badCount at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact of_not_not fun hng ↦ h0 (Finset.mem_univ a) hng
  let consSimp : ∀ (k : ℕ) (τ : X.simplex k), (∀ a : Fin (k + 1), G (τ.verts a)) →
      X.simplex (k + 1) := fun k τ hτ ↦
    { verts := Fin.cons x₀ τ.verts
      pairwise := fun a b hab ↦
        Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun b' _ ↦ hcone _ (hτ b')) b)
          (fun a' ↦ Fin.cases (fun _ ↦ hsymm _ _ (hcone _ (hτ a')))
            (fun b' hab' ↦ τ.pairwise a' b' (fun h ↦ hab' (congrArg Fin.succ h))) b) a hab }
  let w : X.chain (q + 1) :=
    ∑ τ ∈ z.support.attach, Finsupp.single (consSimp q τ.1 (hall_good τ.1 τ.2)) (z τ.1)
  refine ⟨w, ?_⟩
  rw [map_sum]
  have hstep : ∀ τ : {τ // τ ∈ z.support},
      X.boundary q (Finsupp.single (consSimp q τ.1 (hall_good τ.1 τ.2)) (z τ.1)) =
        Finsupp.single τ.1 (z τ.1) +
          ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i.succ : ℕ) •
            Finsupp.single (X.face i.succ (consSimp q τ.1 (hall_good τ.1 τ.2))) (z τ.1) :=
    fun τ ↦ by rw [X.boundary_single, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]; rfl
  rw [Finset.sum_congr rfl fun τ _ ↦ hstep τ, Finset.sum_add_distrib,
    Finset.sum_attach (f := fun τ ↦ Finsupp.single τ (z τ)),
    show (∑ x ∈ z.support, Finsupp.single x (z x)) = z from Finsupp.sum_single z]
  suffices htail : (∑ τ ∈ z.support.attach, ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i.succ : ℕ) •
      Finsupp.single (X.face i.succ (consSimp q τ.1 (hall_good τ.1 τ.2))) (z τ.1)) = 0 by
    rw [htail, add_zero]
  cases q with
  | zero =>
    let x₀S : X.simplex 0 := ⟨fun _ ↦ x₀, fun a b hab ↦ absurd (Fin.ext (by omega)) hab⟩
    have hf1 : ∀ τ : {τ // τ ∈ z.support},
        X.face (0 : Fin 1).succ (consSimp 0 τ.1 (hall_good τ.1 τ.2)) = x₀S := fun τ ↦
      FlagSimplex.ext (funext fun a ↦ by rw [show a = 0 from Fin.ext (by omega)]; rfl)
    change (∑ τ ∈ z.support.attach, ∑ i : Fin 1, (-1 : ℤ) ^ (i.succ : ℕ) •
        Finsupp.single (X.face i.succ (consSimp 0 τ.1 (hall_good τ.1 τ.2))) (z τ.1)) = 0
    simp only [Fin.sum_univ_one, Fin.val_succ, Fin.val_zero, Nat.zero_add, pow_one, neg_one_smul,
      hf1, ← Finsupp.single_neg]
    change (∑ τ ∈ z.support.attach, Finsupp.singleAddHom x₀S (-z τ.1)) = 0
    rw [← map_sum]
    change Finsupp.single x₀S (∑ τ ∈ z.support.attach, -z τ.1) = 0
    rw [Finset.sum_neg_distrib, Finset.sum_attach (f := fun τ ↦ z τ), ← augment_eq_sum, hz,
      neg_zero, Finsupp.single_zero]
  | succ p =>
    have hcf : ∀ (τ : {τ // τ ∈ z.support}) (i : Fin (p + 2)),
        X.face i.succ (consSimp (p + 1) τ.1 (hall_good τ.1 τ.2)) =
          consSimp p (X.face i τ.1) (fun a ↦ hall_good τ.1 τ.2 (i.succAbove a)) := fun τ i ↦
      FlagSimplex.ext (funext fun a ↦ Fin.cases rfl (fun a' ↦ by
        change Fin.cons (α := fun _ ↦ V) x₀ τ.1.verts (i.succ.succAbove a'.succ) =
          τ.1.verts (i.succAbove a')
        rw [Fin.succ_succAbove_succ]; rfl) a)
    have hbound0 : ∀ η : X.simplex p, (X.boundary p z) η = 0 := fun η ↦ by rw [hz]; rfl
    refine Finsupp.ext fun ξ ↦ ?_
    rw [Finsupp.zero_apply, finsupp_finset_sum_apply]
    simp only [finsupp_finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, hcf]
    by_cases hξ : ξ.verts 0 = x₀ ∧ ∀ a : Fin (p + 1), G (ξ.verts a.succ)
    · let η : X.simplex p := X.face 0 ξ
      have hξ_eq : ξ = consSimp p η hξ.2 :=
        FlagSimplex.ext (funext fun a ↦ Fin.cases hξ.1 (fun _ ↦ rfl) a)
      have hiff : ∀ (τ : {τ // τ ∈ z.support}) (i : Fin (p + 2)),
          consSimp p (X.face i τ.1) (fun a ↦ hall_good τ.1 τ.2 (i.succAbove a)) = ξ ↔
            X.face i τ.1 = η := fun τ i ↦
        ⟨fun heq ↦ FlagSimplex.ext (funext fun a ↦
            congrArg (fun s : X.simplex (p + 1) ↦ s.verts a.succ) heq),
          fun heq ↦ hξ_eq.symm ▸ FlagSimplex.ext (funext fun a ↦
            Fin.cases rfl (fun a' ↦ congrArg (fun s : X.simplex p ↦ s.verts a') heq) a)⟩
      have hsum_eq :
          (∑ τ ∈ z.support.attach, ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i.succ : ℕ) *
              Finsupp.single (consSimp p (X.face i τ.1)
                (fun a ↦ hall_good τ.1 τ.2 (i.succAbove a))) (z τ.1) ξ) = -(X.boundary p z) η := by
        rw [boundary_apply_eq_sum p z η, ← Finset.sum_neg_distrib,
          ← Finset.sum_attach (s := z.support) (f := fun τ ↦ -∑ i : Fin (p + 2),
            (-1 : ℤ) ^ (i : ℕ) * Finsupp.single (X.face i τ) (z τ) η)]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ, mul_neg_one, neg_mul]
        congr 1
        by_cases hfeq : X.face i τ.1 = η
        · rw [(hiff τ i).mpr hfeq, hfeq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne (Ne.symm (mt (hiff τ i).mp hfeq)),
            Finsupp.single_eq_of_ne (Ne.symm hfeq)]
      rw [hsum_eq, hbound0 η, neg_zero]
    · refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : consSimp p (X.face i τ.1) (fun a ↦ hall_good τ.1 τ.2 (i.succAbove a)) ≠ ξ := by
        intro heq; apply hξ
        exact ⟨(congrArg (fun s : X.simplex (p + 1) ↦ s.verts 0) heq).symm, fun a ↦
          congrArg (fun s : X.simplex (p + 1) ↦ s.verts a.succ) heq ▸
            hall_good τ.1 τ.2 (i.succAbove a)⟩
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

private theorem extract_link_cycle {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) {G : V → Prop} {q' r s d m : ℕ}
    (hdm : (d + 1) + m = q' + 2) (hm1 : 1 ≤ m) {σ : Fin m → V}
    (hσ_pw : ∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) (hσ_ng0 : ¬ G (σ ⟨0, hm1⟩))
    (hσ_bc : badCount G σ = r + 1) (hσ_tg : tailGoodCount G σ = s)
    {z : (FlagComplex V compat).chain (q' + 1)} (hz : (FlagComplex V compat).boundary q' z = 0)
    (hle : ∀ τ ∈ z.support, badCount G τ.verts ≤ r + 1)
    (htail : ∀ τ ∈ z.support, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s) :
    IsCycle d (Finsupp.comapDomain (joinLinkSimplex hsymm G hdm σ hσ_pw) z
      (joinLinkSimplex_injective hsymm G hdm σ hσ_pw).injOn) := by
  classical
  let X := FlagComplex V compat; let L := GoodLink V compat G σ
  have hm_rs : m = (r + 1) + s := by
    have := badCount_add_tailGoodCount G σ; have := firstBad_eq_zero_of_not_good G hm1 σ hσ_ng0
    omega
  let embed : L.simplex d → X.simplex (q' + 1) := joinLinkSimplex hsymm G hdm σ hσ_pw
  have hembed_inj : Function.Injective embed := joinLinkSimplex_injective hsymm G hdm σ hσ_pw
  let α : L.chain d := Finsupp.comapDomain embed z hembed_inj.injOn
  have hα_apply : ∀ ρ : L.simplex d, α ρ = z (embed ρ) := fun _ ↦ rfl
  cases d with
  | zero =>
    change L.augment α = 0
    have hq'm : m = q' + 1 := by omega
    let σ' : X.simplex q' :=
      { verts := fun j ↦ σ (Fin.cast hq'm.symm j)
        pairwise := fun a b hab ↦
          hσ_pw _ _ (fun h ↦ hab (Fin.ext (by simpa [Fin.ext_iff] using h))) }
    have hσ'_bc : badCount G σ'.verts = r + 1 := (badCount_cast G hq'm σ).trans hσ_bc
    have hσ'_fb : firstBad G σ'.verts = 0 := firstBad_eq_zero_of_not_good G
      (Nat.succ_pos q') σ'.verts (by
        have : Fin.cast hq'm.symm (0 : Fin (q' + 1)) = ⟨0, hm1⟩ := Fin.ext rfl
        simpa [σ', this] using hσ_ng0)
    have hσ'_tg : tailGoodCount G σ'.verts = s := by
      have := badCount_add_tailGoodCount G σ'.verts; omega
    have h0 : (X.boundary q' z) σ' = 0 := by rw [hz]; rfl
    have honly0 : ∀ τ ∈ z.support, ∀ i : Fin (q' + 2), X.face i τ = σ' →
        i = 0 ∧ ∃ ρ : L.simplex 0, embed ρ = τ := fun τ hτ i hfi ↦ by
      obtain ⟨hGi, -, hi_lt, hfb_eq⟩ := face_eq_top_weight_props hle htail hτ hfi hσ'_bc hσ'_tg
      have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hi0
      have hv0_compat : ∀ j : Fin m, compat (τ.verts 0) (σ j) := fun j ↦ by
        have hfj := congrArg (fun u : X.simplex q' ↦ u.verts (Fin.cast hq'm j)) hfi
        dsimp only [X, FlagComplex, σ'] at hfj
        rw [show Fin.cast hq'm.symm (Fin.cast hq'm j) = j from Fin.ext rfl] at hfj
        rw [← hfj]; exact τ.pairwise 0 _ (Fin.succAbove_ne 0 _).symm
      let ρ : L.simplex 0 := ⟨fun _ ↦ ⟨τ.verts 0, hGi, hv0_compat⟩,
        fun a b hab ↦ absurd (Fin.ext (by omega)) hab⟩
      refine ⟨rfl, ρ, FlagSimplex.ext (funext fun x ↦ Fin.cases ?_ (fun x' ↦ ?_) x)⟩
      · simpa [embed, joinLinkSimplex, ρ] using joinCast_left hdm (fun _ : Fin 1 ↦ τ.verts 0) σ 0
      · have hfx : τ.verts x'.succ = σ'.verts x' :=
          congrArg (fun u : X.simplex q' ↦ u.verts x') hfi
        change joinCast hdm (fun _ : Fin 1 ↦ τ.verts 0) σ x'.succ = τ.verts x'.succ
        rw [joinCast_of_ge hdm _ _ (by simp), hfx]
        exact congrArg σ (Fin.ext (by simp))
    rw [augment_eq_sum α, ← h0, boundary_apply_eq_sum q' z σ']
    have hrew : (∑ τ ∈ z.support, ∑ i : Fin (q' + 2),
        (-1 : ℤ) ^ (i : ℕ) * Finsupp.single (X.face i τ) (z τ) σ') =
        ∑ τ ∈ z.support.filter (fun τ ↦ ∃ ρ : L.simplex 0, embed ρ = τ), z τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      by_cases hex : ∃ ρ : L.simplex 0, embed ρ = τ
      · simp only [hex, ↓reduceIte]; obtain ⟨ρ, rfl⟩ := hex
        rw [Finset.sum_eq_single (0 : Fin (q' + 2))]
        · have hf0 : X.face 0 (embed ρ) = σ' := FlagSimplex.ext (funext fun x ↦ by
            have hv : ((0 : Fin (q' + 2)).succAbove x).val = x.val + 1 := by
              rw [val_succAbove]; simp
            change joinCast hdm (fun a ↦ (ρ.verts a).1) σ ((0 : Fin (q' + 2)).succAbove x) = _
            rw [joinCast_of_ge hdm _ _ (by omega)]
            exact congrArg σ (Fin.ext (by dsimp only [Fin.val_cast]; omega)))
          rw [hf0, Fin.val_zero, pow_zero, one_mul, Finsupp.single_eq_same]
        · intro i _ hi0
          rw [Finsupp.single_eq_of_ne (fun h ↦ hi0 (honly0 _ hτ i h.symm).1), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finsupp.single_eq_of_ne (fun h ↦ hex (honly0 τ hτ i h.symm).2), mul_zero]
    rw [hrew]
    refine Finset.sum_bij (fun ρ _ ↦ embed ρ)
      (fun ρ hρ ↦ Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (by rw [← hα_apply]; exact Finsupp.mem_support_iff.mp hρ),
          ⟨ρ, rfl⟩⟩)
      (fun _ _ _ _ heq ↦ hembed_inj heq)
      (fun τ hτ ↦ let ⟨hτz, ρ, hρ⟩ := Finset.mem_filter.mp hτ
        ⟨ρ, Finsupp.mem_support_iff.mpr (by
          rw [hα_apply, hρ]; exact Finsupp.mem_support_iff.mp hτz), hρ⟩)
      (fun _ _ ↦ rfl)
  | succ d' =>
    change L.boundary d' α = 0
    refine Finsupp.ext fun ρ₀ ↦ ?_
    rw [Finsupp.zero_apply]
    have hq'm : (d' + 1) + m = q' + 1 := by omega
    let η : X.simplex q' := joinLinkSimplex hsymm G hq'm σ hσ_pw ρ₀
    have hη_bc : badCount G η.verts = r + 1 := by
      rw [← hσ_bc]; exact badCount_joinCast G hq'm _ _ fun a ↦ (ρ₀.verts a).2.1
    have hη_fb : firstBad G η.verts = d' + 1 :=
      firstBad_joinCast G hq'm hm1 _ _ (fun a ↦ (ρ₀.verts a).2.1) hσ_ng0
    have hη_tg : tailGoodCount G η.verts = s := by
      have := badCount_add_tailGoodCount G η.verts; omega
    have h0 : (X.boundary q' z) η = 0 := by rw [hz]; rfl
    have hface_embed : ∀ (ρ : L.simplex (d' + 1)) (i : Fin (d' + 2)),
        X.face ⟨i.val, by omega⟩ (embed ρ) =
          joinLinkSimplex hsymm G hq'm σ hσ_pw (L.face i ρ) := fun ρ i ↦
      FlagSimplex.ext (funext fun x ↦
        congrFun (joinCast_succAbove_left hdm (fun a ↦ (ρ.verts a).1) σ i) x)
    have honly : ∀ τ ∈ z.support, ∀ i : Fin (q' + 2), X.face i τ = η →
        i.val < d' + 2 ∧ ∃ ρ : L.simplex (d' + 1), embed ρ = τ := fun τ hτ i hfi ↦ by
      obtain ⟨-, -, hi_lt_fb, hfb_eq⟩ := face_eq_top_weight_props hle htail hτ hfi hη_bc hη_tg
      have hτ_fb : firstBad G τ.verts = d' + 2 := by omega
      refine ⟨by omega, ?_⟩
      have hτ_suff : ∀ j : Fin m, τ.verts ⟨(d' + 2) + j.val, by omega⟩ = σ j := fun j ↦ by
        have hfx := congrArg (fun u : X.simplex q' ↦ u.verts ⟨(d' + 1) + j.val, by omega⟩) hfi
        have hsucc_eq : i.succAbove ⟨(d' + 1) + j.val, by omega⟩ =
            ⟨(d' + 2) + j.val, by omega⟩ :=
          Fin.ext (by rw [val_succAbove]; dsimp; split_ifs <;> omega)
        rw [show (X.face i τ).verts ⟨(d' + 1) + j.val, by omega⟩ =
            τ.verts (i.succAbove ⟨(d' + 1) + j.val, by omega⟩) from rfl, hsucc_eq] at hfx
        exact hfx.trans (joinCast_right hq'm (fun a ↦ (ρ₀.verts a).1) σ j)
      let ρ : L.simplex (d' + 1) :=
        { verts := fun a ↦ ⟨τ.verts ⟨a.val, by omega⟩,
            good_of_lt_firstBad G τ.verts (by dsimp only; omega), fun j ↦ by
              rw [← hτ_suff j]
              exact τ.pairwise _ _ (Fin.ne_of_val_ne (by dsimp only; omega))⟩
          pairwise := fun a b hab ↦
            τ.pairwise _ _ (fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin (q' + 2) → ℕ) h))) }
      refine ⟨ρ, FlagSimplex.ext (funext fun x ↦ ?_)⟩
      by_cases hx : x.val < d' + 2
      · simpa [embed, joinLinkSimplex, ρ] using
          joinCast_left hdm (fun a ↦ (ρ.verts a).1) σ ⟨x.val, hx⟩
      · change joinCast hdm (fun a ↦ (ρ.verts a).1) σ x = τ.verts x
        rw [joinCast_of_ge hdm _ _ (Nat.le_of_not_lt hx), ← hτ_suff ⟨x.val - (d' + 2), by omega⟩]
        exact congrArg τ.verts (Fin.ext (by dsimp only; omega))
    rw [boundary_apply_eq_sum d' α ρ₀, ← h0, boundary_apply_eq_sum q' z η]
    have hX_split : (∑ τ ∈ z.support, ∑ i : Fin (q' + 2),
        (-1 : ℤ) ^ (i : ℕ) * Finsupp.single (X.face i τ) (z τ) η) =
        ∑ τ ∈ z.support.filter (fun τ ↦ ∃ ρ : L.simplex (d' + 1), embed ρ = τ),
          ∑ i : Fin (q' + 2), (-1 : ℤ) ^ (i : ℕ) * Finsupp.single (X.face i τ) (z τ) η := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      by_cases hex : ∃ ρ : L.simplex (d' + 1), embed ρ = τ
      · simp only [hex, ↓reduceIte]
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Finsupp.single_eq_of_ne (fun h ↦ hex (honly τ hτ i h.symm).2), mul_zero]
    rw [hX_split]
    refine Finset.sum_bij (fun ρ _ ↦ embed ρ)
      (fun ρ hρ ↦ Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (by rw [← hα_apply]; exact Finsupp.mem_support_iff.mp hρ),
          ⟨ρ, rfl⟩⟩)
      (fun _ _ _ _ heq ↦ hembed_inj heq)
      (fun τ hτ ↦ let ⟨hτz, ρ, hρ⟩ := Finset.mem_filter.mp hτ
        ⟨ρ, Finsupp.mem_support_iff.mpr (by
          rw [hα_apply, hρ]; exact Finsupp.mem_support_iff.mp hτz), hρ⟩)
      fun ρ hρ ↦ ?_
    have hρz : embed ρ ∈ z.support :=
      Finsupp.mem_support_iff.mpr (by rw [← hα_apply]; exact Finsupp.mem_support_iff.mp hρ)
    let embIdx : Fin (d' + 2) ↪ Fin (q' + 2) :=
      { toFun := fun i ↦ ⟨i.val, by omega⟩
        inj' := by intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab) }
    rw [← Finset.sum_subset (s₁ := Finset.univ.map embIdx) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_iff : X.face (embIdx i) (embed ρ) = η ↔ L.face i ρ = ρ₀ := by
        rw [show embIdx i = ⟨i.val, by omega⟩ from rfl, hface_embed ρ i]
        exact (joinLinkSimplex_injective hsymm G hq'm σ hσ_pw).eq_iff
      by_cases hf : L.face i ρ = ρ₀
      · rw [hf, heq_iff.mpr hf, Finsupp.single_eq_same, Finsupp.single_eq_same]; rfl
      · rw [Finsupp.single_eq_of_ne (Ne.symm hf),
          Finsupp.single_eq_of_ne (Ne.symm (mt heq_iff.mp hf)), mul_zero, mul_zero]
    · intro i _ hi_not
      have hge : d' + 2 ≤ i.val := by
        by_contra hlt
        exact hi_not (Finset.mem_map.mpr
          ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      rw [Finsupp.single_eq_of_ne (fun h ↦ by
        have := (honly (embed ρ) hρz i h.symm).1; omega), mul_zero]

private theorem eliminate_top_weight_zero {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) {G : V → Prop} {q r s m k : ℕ}
    (hk0 : k = 0) (hm_rs : m = (r + 1) + s) (hkm : k + m = q + 1) (hm1 : 1 ≤ m)
    (hnonempty : ∀ σ : Fin (q + 1) → V,
      (∀ a b : Fin (q + 1), a ≠ b → compat (σ a) (σ b)) → ¬ G (σ 0) →
      Nonempty { v : V // G v ∧ ∀ i : Fin (q + 1), compat v (σ i) })
    {z : (FlagComplex V compat).chain q} {σ : Fin m → V}
    (hσ_pw : ∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) (hσ_ng0 : ¬ G (σ ⟨0, hm1⟩))
    (hσ_bc : badCount G σ = r + 1) :
    ∃ wσ : (FlagComplex V compat).chain (q + 1),
      (∀ τ : (FlagComplex V compat).simplex q,
        badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
        (fun j : Fin m ↦ τ.verts ⟨k + j.val, by omega⟩) = σ → firstBad G τ.verts = k →
        ((FlagComplex V compat).boundary q wσ) τ = z τ) ∧
      (∀ τ : (FlagComplex V compat).simplex q,
        badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
        ¬ ((fun j : Fin m ↦ τ.verts ⟨k + j.val, by omega⟩) = σ ∧ firstBad G τ.verts = k) →
        ((FlagComplex V compat).boundary q wσ) τ = 0) ∧
      (∀ τ ∈ ((FlagComplex V compat).boundary q wσ).support, badCount G τ.verts ≤ r + 1 ∧
        (badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s)) := by
  classical
  let X := FlagComplex V compat; have hm_eq : m = q + 1 := by omega
  let σq : Fin (q + 1) → V := fun j ↦ σ (Fin.cast hm_eq.symm j)
  have hσq_pw : ∀ a b : Fin (q + 1), a ≠ b → compat (σq a) (σq b) := fun a b hab ↦
    hσ_pw _ _ (fun h ↦ hab (Fin.ext (by simpa [Fin.ext_iff] using h)))
  have hσq_ng0 : ¬ G (σq 0) := by
    have : Fin.cast hm_eq.symm (0 : Fin (q + 1)) = ⟨0, hm1⟩ := Fin.ext rfl
    simpa [σq, this] using hσ_ng0
  have hσq_bc : badCount G σq = r + 1 := (badCount_cast G hm_eq σ).trans hσ_bc
  obtain ⟨⟨g, hgG, hgc⟩⟩ := hnonempty σq hσq_pw hσq_ng0
  let σS : X.simplex q := ⟨σq, hσq_pw⟩
  let wSimp : X.simplex (q + 1) :=
    { verts := Fin.cons g σq
      pairwise := fun a b hab ↦
        Fin.cases (Fin.cases (fun h ↦ absurd rfl h) (fun b' _ ↦ hgc b') b)
          (fun a' ↦ Fin.cases (fun _ ↦ hsymm _ _ (hgc a'))
            (fun b' hab' ↦ hσq_pw a' b' (fun h ↦ hab' (congrArg Fin.succ h))) b) a hab }
  have hw_bc : badCount G wSimp.verts = r + 1 := by
    have hstep := badCount_succAbove_of_good G wSimp.verts (i := 0) hgG
    have hcomp : wSimp.verts ∘ (0 : Fin (q + 2)).succAbove = σq := by ext a; rfl
    rw [hcomp] at hstep; omega
  have hw_fb : firstBad G wSimp.verts = 1 := by
    have hmem : (1 : Fin (q + 2)) ∈
        Finset.univ.filter fun j : Fin (q + 2) ↦ ¬ G (wSimp.verts j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hσq_ng0⟩
    have hle1 : firstBad G wSimp.verts ≤ 1 := by
      have hne : (Finset.univ.filter fun j : Fin (q + 2) ↦ ¬ G (wSimp.verts j)).Nonempty :=
        ⟨1, hmem⟩
      unfold firstBad; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ 1 hmem
    have hne0 : firstBad G wSimp.verts ≠ 0 := fun h0 ↦
      not_good_firstBad G wSimp.verts (by omega) (by simpa [h0, wSimp] using hgG)
    omega
  have hw_tg : tailGoodCount G wSimp.verts = s := by
    have := badCount_add_tailGoodCount G wSimp.verts; omega
  have hdrop_i : ∀ i : Fin (q + 1),
      badCount G (X.face i.succ wSimp).verts < r + 1 ∨
      (badCount G (X.face i.succ wSimp).verts = r + 1 ∧
        tailGoodCount G (X.face i.succ wSimp).verts < s) := fun i ↦ by
    by_cases hgi : G (wSimp.verts i.succ)
    · right
      have hbc' := badCount_succAbove_of_good G wSimp.verts hgi
      have hi_gt : firstBad G wSimp.verts < i.succ.val := by
        by_cases hi0 : i.val = 0
        · exact absurd hgi (by
            have hi_eq : i = 0 := Fin.ext hi0; simpa [hi_eq, wSimp] using hσq_ng0)
        · simp only [Fin.val_succ]; omega
      have htg' := tailGoodCount_succAbove_of_good_gt G wSimp.verts hgi (by omega) hi_gt
      change badCount G (wSimp.verts ∘ i.succ.succAbove) = r + 1 ∧
        tailGoodCount G (wSimp.verts ∘ i.succ.succAbove) < s
      omega
    · left
      have hbc' := badCount_succAbove_of_not_good G wSimp.verts hgi
      change badCount G (wSimp.verts ∘ i.succ.succAbove) < r + 1; omega
  have heval : ∀ τ : X.simplex q, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
      (X.boundary q (Finsupp.single wSimp (z σS))) τ = Finsupp.single σS (z σS) τ :=
    fun τ hτ_bc hτ_tg ↦ by
      rw [X.boundary_single, finsupp_finset_sum_apply, Fin.sum_univ_succ]
      have hf0 : X.face 0 wSimp = σS := FlagSimplex.ext (funext fun _ ↦ rfl)
      have htail0 : ∀ i : Fin (q + 1),
          ((-1 : ℤ) ^ (i.succ : ℕ) • Finsupp.single (X.face i.succ wSimp) (z σS)) τ = 0 :=
        fun i ↦ by
          have hne : X.face i.succ wSimp ≠ τ := fun h ↦ by
            rcases hdrop_i i with hlt | ⟨_, hlt_s⟩ <;> (rw [h] at *; omega)
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm, smul_zero]
      rw [Finset.sum_eq_zero fun i _ ↦ htail0 i, add_zero, Fin.val_zero, pow_zero, one_smul, hf0]
  have hcond : ∀ τ : X.simplex q, ((fun j : Fin m ↦ τ.verts ⟨k + j.val, by omega⟩) = σ ∧
      firstBad G τ.verts = k) ↔ σS = τ := fun τ ↦ by
    constructor
    · rintro ⟨hsuff, _⟩
      refine FlagSimplex.ext (funext fun a ↦ ?_)
      have := congrFun hsuff (Fin.cast hm_eq.symm a)
      have ha_eq : (⟨k + a.val, by omega⟩ : Fin (q + 1)) = a := Fin.ext (by dsimp only; omega)
      simpa [σS, σq, ha_eq] using this.symm
    · rintro rfl
      refine ⟨funext fun j ↦ ?_, ?_⟩
      · have hj_eq : (Fin.cast hm_eq.symm ⟨k + j.val, by omega⟩ : Fin m) = j :=
          Fin.ext (by simp only [Fin.val_cast]; omega)
        simp [σS, σq, hj_eq]
      · have := firstBad_eq_zero_of_not_good G (Nat.succ_pos q) σS.verts hσq_ng0; omega
  refine ⟨Finsupp.single wSimp (z σS),
    fun τ hbc htg hsuff hfb ↦ by
      rw [heval τ hbc htg, (hcond τ).mp ⟨hsuff, hfb⟩, Finsupp.single_eq_same],
    fun τ hbc htg hne ↦ by
      rw [heval τ hbc htg, Finsupp.single_eq_of_ne (Ne.symm (mt (hcond τ).mpr hne))],
    fun τ hτ ↦ ?_⟩
  have hne0 := Finsupp.mem_support_iff.mp hτ
  rw [X.boundary_single, finsupp_finset_sum_apply] at hne0
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have heq : X.face i wSimp = τ := by
    by_contra hne
    exact hi (by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero])
  subst heq
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [show X.face 0 wSimp = σS from FlagSimplex.ext (funext fun _ ↦ rfl)]
    have hbc_σS : badCount G σS.verts = r + 1 := hσq_bc
    have hfb0 := firstBad_eq_zero_of_not_good G (Nat.succ_pos q) σS.verts hσq_ng0
    have := badCount_add_tailGoodCount G σS.verts
    exact ⟨by omega, fun _ ↦ by omega⟩
  · rcases hdrop_i i' with hlt | ⟨hbc', hlt_s⟩ <;> exact ⟨by omega, fun _ ↦ by omega⟩

private theorem eliminate_top_weight_succ {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) {G : V → Prop} {q' r s d m k : ℕ}
    (hd : k = d + 1) (hm_rs : m = (r + 1) + s) (hkm : k + m = q' + 2) (hm1 : 1 ≤ m) {σ : Fin m → V}
    (hσ_pw : ∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) (hσ_ng0 : ¬ G (σ ⟨0, hm1⟩))
    (hσ_bc : badCount G σ = r + 1) (hσ_tg : tailGoodCount G σ = s)
    (hL_acyc : (GoodLink V compat G σ).IsAugmentedAcyclic d)
    {z : (FlagComplex V compat).chain (q' + 1)} (hz : (FlagComplex V compat).boundary q' z = 0)
    (hle : ∀ τ ∈ z.support, badCount G τ.verts ≤ r + 1)
    (htail : ∀ τ ∈ z.support, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s) :
    ∃ wσ : (FlagComplex V compat).chain (q' + 2),
      (∀ τ : (FlagComplex V compat).simplex (q' + 1),
        badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
        (fun j : Fin m ↦ τ.verts ⟨k + j.val, by omega⟩) = σ → firstBad G τ.verts = k →
        ((FlagComplex V compat).boundary (q' + 1) wσ) τ = z τ) ∧
      (∀ τ : (FlagComplex V compat).simplex (q' + 1),
        badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
        ¬ ((fun j : Fin m ↦ τ.verts ⟨k + j.val, by omega⟩) = σ ∧ firstBad G τ.verts = k) →
        ((FlagComplex V compat).boundary (q' + 1) wσ) τ = 0) ∧
      (∀ τ ∈ ((FlagComplex V compat).boundary (q' + 1) wσ).support, badCount G τ.verts ≤ r + 1 ∧
        (badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s)) := by
  classical
  let X := FlagComplex V compat; let L := GoodLink V compat G σ
  have hdm : (d + 1) + m = q' + 2 := by omega
  let embed : L.simplex d → X.simplex (q' + 1) := joinLinkSimplex hsymm G hdm σ hσ_pw
  have hembed_inj : Function.Injective embed := joinLinkSimplex_injective hsymm G hdm σ hσ_pw
  let α : L.chain d := Finsupp.comapDomain embed z hembed_inj.injOn
  have hα_apply : ∀ ρ : L.simplex d, α ρ = z (embed ρ) := fun _ ↦ rfl
  have hα_cycle : IsCycle d α :=
    extract_link_cycle hsymm hdm hm1 hσ_pw hσ_ng0 hσ_bc hσ_tg hz hle htail
  have hα_mem : α ∈ LinearMap.range (L.boundary d) := by
    cases d with | zero => rw [← hL_acyc]; exact hα_cycle | succ _ => rw [← hL_acyc]; exact hα_cycle
  obtain ⟨γ, hγ⟩ := hα_mem
  have hdm3 : (d + 2) + m = q' + 3 := by omega
  let embedSucc : L.simplex (d + 1) → X.simplex (q' + 2) := joinLinkSimplex hsymm G hdm3 σ hσ_pw
  let wσ : X.chain (q' + 2) := Finsupp.lmapDomain ℤ ℤ embedSucc γ
  have hbc_es : ∀ ρ : L.simplex (d + 1), badCount G (embedSucc ρ).verts = r + 1 := fun ρ ↦ by
    rw [← hσ_bc]; exact badCount_joinCast G hdm3 (fun a ↦ (ρ.verts a).1) σ fun a ↦ (ρ.verts a).2.1
  have hfb_es : ∀ ρ : L.simplex (d + 1), firstBad G (embedSucc ρ).verts = d + 2 := fun ρ ↦
    firstBad_joinCast G hdm3 hm1 (fun a ↦ (ρ.verts a).1) σ (fun a ↦ (ρ.verts a).2.1) hσ_ng0
  have htg_es : ∀ ρ : L.simplex (d + 1), tailGoodCount G (embedSucc ρ).verts = s := fun ρ ↦ by
    have := badCount_add_tailGoodCount G (embedSucc ρ).verts
    have := hbc_es ρ; have := hfb_es ρ; omega
  have hface_left : ∀ (ρ : L.simplex (d + 1)) (i : Fin (d + 2)),
      X.face ⟨i.val, by omega⟩ (embedSucc ρ) = embed (L.face i ρ) := fun ρ i ↦
    FlagSimplex.ext (funext fun x ↦
      congrFun (joinCast_succAbove_left hdm3 (fun a ↦ (ρ.verts a).1) σ i) x)
  have hface_right_drop : ∀ (ρ : L.simplex (d + 1)) (j : Fin m),
      badCount G (X.face ⟨(d + 2) + j.val, by omega⟩ (embedSucc ρ)).verts < r + 1 ∨
      (badCount G (X.face ⟨(d + 2) + j.val, by omega⟩ (embedSucc ρ)).verts = r + 1 ∧
        tailGoodCount G (X.face ⟨(d + 2) + j.val, by omega⟩ (embedSucc ρ)).verts < s) :=
    fun ρ j ↦ by
      let idx : Fin (q' + 3) := ⟨(d + 2) + j.val, by omega⟩
      have hval_j : (embedSucc ρ).verts idx = σ j :=
        joinCast_right hdm3 (fun a ↦ (ρ.verts a).1) σ j
      by_cases hgj : G ((embedSucc ρ).verts idx)
      · right
        have hbc' := badCount_succAbove_of_good G (embedSucc ρ).verts hgj
        have hne0 : j.val ≠ 0 := fun h0 ↦ by
          have hj0 : j = ⟨0, hm1⟩ := Fin.ext h0; rw [hval_j, hj0] at hgj; exact hσ_ng0 hgj
        have hgt : firstBad G (embedSucc ρ).verts < idx.val := by rw [hfb_es ρ]; dsimp [idx]; omega
        have htg' := tailGoodCount_succAbove_of_good_gt G (embedSucc ρ).verts hgj
          (by rw [hbc_es ρ]; omega) hgt
        have := hbc_es ρ; have := htg_es ρ
        change badCount G ((embedSucc ρ).verts ∘ idx.succAbove) = r + 1 ∧
          tailGoodCount G ((embedSucc ρ).verts ∘ idx.succAbove) < s
        omega
      · left
        have hbc' := badCount_succAbove_of_not_good G (embedSucc ρ).verts hgj
        have := hbc_es ρ
        change badCount G ((embedSucc ρ).verts ∘ idx.succAbove) < r + 1; omega
  have hbd_w : ∀ τ : X.simplex (q' + 1),
      badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
      (X.boundary (q' + 1) wσ) τ = (Finsupp.mapDomain embed α) τ := fun τ hτ_bc hτ_tg ↦ by
    change (X.boundary (q' + 1) (Finsupp.lmapDomain ℤ ℤ embedSucc γ)) τ = _
    rw [← hγ, ← Finsupp.lmapDomain_apply (R := ℤ) (M := ℤ)]
    refine Finsupp.induction_linear γ (by simp)
      (fun a b ha hb ↦ by
        rw [map_add, map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb])
      fun ρ c ↦ ?_
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, X.boundary_single,
      L.boundary_single, map_sum, LinearMap.map_smul, finsupp_finset_sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    let embI : Fin (d + 2) ↪ Fin (q' + 3) :=
      { toFun := fun i ↦ ⟨i.val, by omega⟩
        inj' := by intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab) }
    rw [← Finset.sum_subset (s₁ := Finset.univ.map embI) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show embI i = ⟨i.val, by omega⟩ from rfl, hface_left ρ i]
    · intro i _ hi_not
      have hge : d + 2 ≤ i.val := by
        by_contra hlt
        exact hi_not (Finset.mem_map.mpr
          ⟨⟨i.val, Nat.lt_of_not_ge hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hi_eq : i = ⟨(d + 2) + (i.val - (d + 2)), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hne : X.face i (embedSucc ρ) ≠ τ := fun h ↦ by
        rcases hface_right_drop ρ ⟨i.val - (d + 2), by omega⟩ with hlt | ⟨_, hlt_s⟩ <;>
          (rw [← hi_eq, h] at *; omega)
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  refine ⟨wσ, ?_, ?_, ?_⟩
  · intro τ hτ_bc hτ_tg hsuff hfb
    rw [hbd_w τ hτ_bc hτ_tg]
    let ρ : L.simplex d :=
      { verts := fun a ↦ ⟨τ.verts ⟨a.val, by omega⟩,
          good_of_lt_firstBad G τ.verts (by dsimp only; omega), fun j ↦ by
            rw [← congrFun hsuff j]
            exact τ.pairwise _ _ (Fin.ne_of_val_ne (by dsimp only; omega))⟩
        pairwise := fun a b hab ↦
          τ.pairwise _ _ (fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin (q' + 2) → ℕ) h))) }
    have hem : embed ρ = τ := FlagSimplex.ext (funext fun x ↦ by
      by_cases hx : x.val < d + 1
      · simpa [embed, joinLinkSimplex, ρ] using
          joinCast_left hdm (fun a ↦ (ρ.verts a).1) σ ⟨x.val, hx⟩
      · change joinCast hdm (fun a ↦ (ρ.verts a).1) σ x = τ.verts x
        rw [joinCast_of_ge hdm _ _ (Nat.le_of_not_lt hx),
          ← congrFun hsuff ⟨x.val - (d + 1), by omega⟩]
        exact congrArg τ.verts (Fin.ext (by dsimp only; omega)))
    rw [← hem, Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hρs : ρ ∈ α.support
    · rw [Finset.sum_eq_single ρ (fun a _ ha ↦ Finsupp.single_eq_of_ne (hembed_inj.ne ha).symm)
        (fun h ↦ absurd hρs h), Finsupp.single_eq_same, hα_apply ρ]
    · rw [Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne
        (hembed_inj.ne (show a ≠ ρ from fun h ↦ hρs (h ▸ ha))).symm,
        ← Finsupp.notMem_support_iff.mp hρs, hα_apply ρ]
  · intro τ hτ_bc hτ_tg hc
    rw [hbd_w τ hτ_bc hτ_tg]; by_contra hne0
    obtain ⟨ρ, _, rfl⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hne0))
    refine hc ⟨funext fun j ↦ ?_, ?_⟩
    · have hidx : (⟨k + j.val, by omega⟩ : Fin (q' + 2)) = ⟨(d + 1) + j.val, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simpa [embed, joinLinkSimplex, hidx] using joinCast_right hdm (fun a ↦ (ρ.verts a).1) σ j
    · have hfb_j : firstBad G (embed ρ).verts = d + 1 :=
        firstBad_joinCast G hdm hm1 (fun a ↦ (ρ.verts a).1) σ (fun a ↦ (ρ.verts a).2.1) hσ_ng0
      omega
  · intro τ hτ
    have hle_face : ∀ (ρ : L.simplex (d + 1)) (i : Fin (q' + 3)),
        badCount G (X.face i (embedSucc ρ)).verts ≤ r + 1 ∧
        (badCount G (X.face i (embedSucc ρ)).verts = r + 1 →
          tailGoodCount G (X.face i (embedSucc ρ)).verts ≤ s) := fun ρ i ↦ by
      by_cases hilt : i.val < d + 2
      · have hgi : G ((embedSucc ρ).verts i) :=
          good_of_lt_firstBad G (embedSucc ρ).verts (by rw [hfb_es ρ]; exact hilt)
        have := badCount_succAbove_of_good G (embedSucc ρ).verts hgi
        have := tailGoodCount_succAbove_of_good_lt G (embedSucc ρ).verts hgi
          (by rw [hbc_es ρ]; omega) (by rw [hfb_es ρ]; exact hilt)
        have := hbc_es ρ; have := htg_es ρ
        exact ⟨by change badCount G ((embedSucc ρ).verts ∘ i.succAbove) ≤ r + 1; omega,
          fun _ ↦ by change tailGoodCount G ((embedSucc ρ).verts ∘ i.succAbove) ≤ s; omega⟩
      · have hi_eq : i = ⟨(d + 2) + (i.val - (d + 2)), by omega⟩ := Fin.ext (by dsimp; omega)
        rcases hface_right_drop ρ ⟨i.val - (d + 2), by omega⟩ with hlt | ⟨hbc', hlt_s⟩ <;>
          (rw [← hi_eq] at *; exact ⟨by omega, fun _ ↦ by omega⟩)
    by_contra hbad; refine Finsupp.mem_support_iff.mp hτ ?_
    change (X.boundary (q' + 1) (Finsupp.lmapDomain ℤ ℤ embedSucc γ)) τ = 0
    refine Finsupp.induction_linear γ (by simp) (fun _ _ ha hb ↦ by
      rw [map_add, map_add, Finsupp.add_apply, ha, hb, add_zero]) fun ρ c ↦ ?_
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, X.boundary_single,
      finsupp_finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Finsupp.single_eq_of_ne (fun h ↦ hbad (by rw [h]; exact hle_face ρ i)), mul_zero]

private theorem eliminate_top_weight {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ x y : V, compat x y → compat y x) {G : V → Prop} (q r s : ℕ)
    (hnonempty : ∀ σ : Fin (q + 1) → V,
      (∀ a b : Fin (q + 1), a ≠ b → compat (σ a) (σ b)) → ¬ G (σ 0) →
      Nonempty { v : V // G v ∧ ∀ i : Fin (q + 1), compat v (σ i) })
    (hlink : ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ q → ∀ (σ : Fin m → V),
      (∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) → ¬ G (σ ⟨0, hm1⟩) →
      (GoodLink V compat G σ).IsAugmentedAcyclic (q - m))
    (z : (FlagComplex V compat).chain q) (hz : IsCycle q z)
    (hle : ∀ τ ∈ z.support, badCount G τ.verts ≤ r + 1)
    (htail : ∀ τ ∈ z.support, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s) :
    ∃ W : (FlagComplex V compat).chain (q + 1),
      (∀ τ ∈ (z - (FlagComplex V compat).boundary q W).support, badCount G τ.verts ≤ r + 1) ∧
      (∀ τ ∈ (z - (FlagComplex V compat).boundary q W).support,
        badCount G τ.verts = r + 1 → tailGoodCount G τ.verts < s) := by
  classical
  let X := FlagComplex V compat; let m : ℕ := (r + 1) + s
  by_cases hm_gt : q + 1 < m
  · refine ⟨0, fun τ hτ ↦ by rw [map_zero, sub_zero] at hτ; exact hle τ hτ, fun τ hτ hbc ↦ by
      rw [map_zero, sub_zero] at hτ
      have := badCount_add_tailGoodCount G τ.verts; have := htail τ hτ hbc; omega⟩
  · have hm_le : m ≤ q + 1 := Nat.le_of_not_lt hm_gt
    let k : ℕ := (q + 1) - m
    have hkm : k + m = q + 1 := by omega
    let topSupp : Finset (X.simplex q) :=
      z.support.filter fun τ ↦ badCount G τ.verts = r + 1 ∧ tailGoodCount G τ.verts = s
    have htop_fb : ∀ τ ∈ topSupp, firstBad G τ.verts = k := fun τ hτ ↦ by
      obtain ⟨hbc, htg⟩ := (Finset.mem_filter.mp hτ).2; have := firstBad_eq_sub G τ.verts; omega
    let suffOf : X.simplex q → (Fin m → V) := fun τ j ↦ τ.verts ⟨k + j.val, by omega⟩
    let T : Finset (Fin m → V) := topSupp.image suffOf
    have hT_props : ∀ σ ∈ T, (∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) ∧
        ¬ G (σ ⟨0, by omega⟩) ∧ badCount G σ = r + 1 ∧ tailGoodCount G σ = s := fun σ hσ ↦ by
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hσ
      have hfb : firstBad G τ.verts = k := htop_fb τ hτ
      obtain ⟨hbc, htg⟩ := (Finset.mem_filter.mp hτ).2
      have hjoin : τ.verts = joinCast hkm (fun a : Fin k ↦ τ.verts ⟨a.val, by omega⟩)
          (suffOf τ) := by
        ext j
        by_cases hj : j.val < k
        · exact (joinCast_left hkm (fun a : Fin k ↦ τ.verts ⟨a.val, by omega⟩)
            (suffOf τ) ⟨j.val, hj⟩).symm
        · rw [joinCast_of_ge hkm _ (suffOf τ) (Nat.le_of_not_lt hj)]
          exact congrArg τ.verts (Fin.ext (by dsimp only; omega))
      have hα : ∀ a : Fin k, G (τ.verts ⟨a.val, by omega⟩) := fun a ↦
        good_of_lt_firstBad G τ.verts (by dsimp only; omega)
      have hng0 : ¬ G (suffOf τ ⟨0, by omega⟩) := by
        have hng := not_good_firstBad G τ.verts (by omega)
        have heq : (⟨k + (⟨0, by omega⟩ : Fin m).val, by omega⟩ : Fin (q + 1)) =
            ⟨firstBad G τ.verts, by omega⟩ := Fin.ext (by dsimp only; omega)
        simpa only [suffOf, heq] using hng
      have hbc_s : badCount G (suffOf τ) = r + 1 := by
        rw [← hbc, hjoin, badCount_joinCast G hkm _ _ hα]
      have hfb_s : firstBad G (suffOf τ) = 0 :=
        firstBad_eq_zero_of_not_good G (by omega) (suffOf τ) hng0
      refine ⟨fun a b hab ↦ τ.pairwise _ _ (fun h ↦
        hab (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))), hng0, hbc_s, ?_⟩
      have := badCount_add_tailGoodCount G (suffOf τ); omega
    have hex_w : ∀ σ ∈ T, ∃ wσ : X.chain (q + 1),
        (∀ τ : X.simplex q, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
          suffOf τ = σ → firstBad G τ.verts = k → (X.boundary q wσ) τ = z τ) ∧
        (∀ τ : X.simplex q, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts = s →
          ¬ (suffOf τ = σ ∧ firstBad G τ.verts = k) → (X.boundary q wσ) τ = 0) ∧
        (∀ τ ∈ (X.boundary q wσ).support, badCount G τ.verts ≤ r + 1 ∧
          (badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s)) := fun σ hσ ↦ by
      obtain ⟨hσ_pw, hσ_ng0, hσ_bc, hσ_tg⟩ := hT_props σ hσ
      by_cases hk0 : k = 0
      · exact eliminate_top_weight_zero hsymm hk0 rfl hkm (by omega) hnonempty hσ_pw hσ_ng0 hσ_bc
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, k = d + 1 := ⟨k - 1, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
        have hL_acyc : (GoodLink V compat G σ).IsAugmentedAcyclic d :=
          (by omega : d = (q' + 1) - m) ▸ hlink m (by omega) (by omega) σ hσ_pw hσ_ng0
        exact eliminate_top_weight_succ hsymm hd rfl hkm (by omega) hσ_pw hσ_ng0 hσ_bc hσ_tg
          hL_acyc hz hle htail
    choose wFn hw_eq hw_ne hw_le using fun σ : T ↦ hex_w σ.1 σ.2
    let W : X.chain (q + 1) := ∑ σ ∈ T.attach, wFn σ
    have hbdW_le : ∀ τ' ∈ (X.boundary q W).support,
        badCount G τ'.verts ≤ r + 1 ∧
        (badCount G τ'.verts = r + 1 → tailGoodCount G τ'.verts ≤ s) := fun τ' hτ' ↦ by
      have hne' : (∑ σ ∈ T.attach, (X.boundary q (wFn σ)) τ') ≠ 0 := by
        have := Finsupp.mem_support_iff.mp hτ'; rwa [map_sum, finsupp_finset_sum_apply] at this
      obtain ⟨σ, _, hσne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact hw_le σ τ' (Finsupp.mem_support_iff.mpr hσne)
    have hbd_of_notMem : ∀ τ ∈ (z - X.boundary q W).support, τ ∉ z.support →
        (X.boundary q W) τ ≠ 0 := fun τ hτ hτz h0 ↦ Finsupp.mem_support_iff.mp hτ (by
      change z τ - (X.boundary q W) τ = 0; rw [Finsupp.notMem_support_iff.mp hτz, h0, sub_zero])
    refine ⟨W, fun τ hτ ↦ ?_, fun τ hτ hbc ↦ ?_⟩
    · by_cases hτz : τ ∈ z.support
      · exact hle τ hτz
      · exact (hbdW_le τ (Finsupp.mem_support_iff.mpr (hbd_of_notMem τ hτ hτz))).1
    · have hτ_ne0 : (z - X.boundary q W) τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
      have htg_le : tailGoodCount G τ.verts ≤ s := by
        by_cases hτz : τ ∈ z.support
        · exact htail τ hτz hbc
        · exact (hbdW_le τ (Finsupp.mem_support_iff.mpr (hbd_of_notMem τ hτ hτz))).2 hbc
      by_contra hnot_lt
      have htg_eq : tailGoodCount G τ.verts = s := by omega
      have hbd_eval : (X.boundary q W) τ = z τ := by
        rw [map_sum, finsupp_finset_sum_apply]
        by_cases hτz : τ ∈ z.support
        · have hτtop : τ ∈ topSupp := Finset.mem_filter.mpr ⟨hτz, hbc, htg_eq⟩
          have hsT : suffOf τ ∈ T := Finset.mem_image.mpr ⟨τ, hτtop, rfl⟩
          rw [Finset.sum_eq_single (⟨suffOf τ, hsT⟩ : T)]
          · exact hw_eq ⟨suffOf τ, hsT⟩ τ hbc htg_eq rfl (htop_fb τ hτtop)
          · intro σ _ hne; exact hw_ne σ τ hbc htg_eq fun hc ↦ hne (Subtype.ext hc.1.symm)
          · intro h; exact absurd (Finset.mem_attach _ _) h
        · rw [Finsupp.notMem_support_iff.mp hτz]
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          by_cases hc : suffOf τ = σ.1 ∧ firstBad G τ.verts = k
          · rw [hw_eq σ τ hbc htg_eq hc.1 hc.2, Finsupp.notMem_support_iff.mp hτz]
          · exact hw_ne σ τ hbc htg_eq hc
      exact hτ_ne0 (by simp [hbd_eval])

/-- **Abstract Bad-Vertex Join/Link Induction**: for a symmetric compatibility relation `compat`
on `V` and a good vertex predicate `G`, if `G`-vertices are coneable by `x₀` inside
`FlagComplex V compat`, and for every `1 ≤ m ≤ q + 1` and every pairwise-compatible `m`-tuple `σ`
starting at a bad vertex (`¬ G (σ 0)`), `GoodLink V compat G σ` is nonempty (when `m = q + 1`) or
augmented-acyclic in degree `q - m` (when `m ≤ q`), then `FlagComplex V compat` is
augmented-acyclic in degree `q` (`\label{thm:hs-ofla-induction}`). -/
theorem flagComplex_isAugmentedAcyclic_of_goodLink {V : Type u} {compat : V → V → Prop}
    (hsymm : ∀ {x y : V}, compat x y → compat y x) {G : V → Prop} {x₀ : V}
    (hcone : ∀ v : V, G v → compat x₀ v) (q : ℕ)
    (hnonempty : ∀ σ : Fin (q + 1) → V,
      (∀ a b : Fin (q + 1), a ≠ b → compat (σ a) (σ b)) → ¬ G (σ 0) →
      Nonempty { v : V // G v ∧ ∀ i : Fin (q + 1), compat v (σ i) })
    (hlink : ∀ (m : ℕ) (hm1 : 1 ≤ m), m ≤ q → ∀ (σ : Fin m → V),
      (∀ a b : Fin m, a ≠ b → compat (σ a) (σ b)) → ¬ G (σ ⟨0, hm1⟩) →
      (GoodLink V compat G σ).IsAugmentedAcyclic (q - m)) :
    (FlagComplex V compat).IsAugmentedAcyclic q := by
  classical
  let X := FlagComplex V compat
  have hsymm' : ∀ x y : V, compat x y → compat y x := fun _ _ h ↦ hsymm h
  suffices hmain : ∀ r : ℕ, ∀ z : X.chain q, IsCycle q z →
      (∀ τ ∈ z.support, badCount G τ.verts ≤ r) → z ∈ LinearMap.range (X.boundary q) by
    cases q with
    | zero =>
      refine le_antisymm (fun z hz ↦ hmain 1 z hz fun τ _ ↦
        (Finset.card_filter_le _ _).trans_eq (by simp)) fun z ⟨w, hw⟩ ↦ by
        rw [LinearMap.mem_ker, ← hw, ← LinearMap.comp_apply, X.augment_comp_boundary]; rfl
    | succ p =>
      refine le_antisymm (fun z hz ↦ hmain (p + 2) z hz fun τ _ ↦
        (Finset.card_filter_le _ _).trans_eq (by simp)) fun z ⟨w, hw⟩ ↦ by
        rw [LinearMap.mem_ker, ← hw, ← LinearMap.comp_apply, X.boundary_comp_boundary]; rfl
  intro r; induction r with
  | zero => exact fun z hz hle0 ↦
      mem_range_of_all_good hcone hsymm' q z hz fun τ hτ ↦ Nat.le_zero.mp (hle0 τ hτ)
  | succ r ihr =>
    suffices hinner : ∀ s : ℕ, ∀ z : X.chain q, IsCycle q z →
        (∀ τ ∈ z.support, badCount G τ.verts ≤ r + 1) →
        (∀ τ ∈ z.support, badCount G τ.verts = r + 1 → tailGoodCount G τ.verts ≤ s) →
        z ∈ LinearMap.range (X.boundary q) from
      fun z hz hle ↦ hinner (q + 1) z hz hle fun τ _ _ ↦ by
        have := badCount_add_tailGoodCount G τ.verts; omega
    intro s; induction s with
    | zero =>
      intro z hz hle htail
      obtain ⟨W, hle', hlt'⟩ := eliminate_top_weight hsymm' q r 0 hnonempty hlink z hz hle htail
      obtain ⟨W', hW'⟩ := ihr (z - X.boundary q W) (isCycle_sub_boundary q hz W) fun τ hτ ↦ by
        have := hle' τ hτ; by_contra hgt; have := hlt' τ hτ (by omega); omega
      exact ⟨W' + W, by rw [map_add, hW']; abel⟩
    | succ s ihs =>
      intro z hz hle htail
      obtain ⟨W, hle', hlt'⟩ :=
        eliminate_top_weight hsymm' q r (s + 1) hnonempty hlink z hz hle htail
      obtain ⟨W', hW'⟩ := ihs (z - X.boundary q W) (isCycle_sub_boundary q hz W) hle'
        fun τ hτ hbc ↦ Nat.le_of_lt_succ (hlt' τ hτ hbc)
      exact ⟨W' + W, by rw [map_add, hW']; abel⟩

end PaperLib.Algebra.KTheory.HomologyStability.FlagLinkAcyclicity
