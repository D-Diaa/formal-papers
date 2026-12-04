module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Tutte's Bound for $s$-Arc-Transitive Cubic Graphs

Proves Tutte's theorem (1947, 1959) that every finite connected $3$-regular $(G, s)$-arc-transitive
simple graph satisfies $s \le 5$, and admits a maximal $t$ with $s \le t \le 5$ such that $\Gamma$
is $(G, t)$-arc-transitive with trivial $t$-arc stabilizers.

## Main declarations

- `SimpleGraph.tutte_cubic_stabilizer_eq_bot_of_max`: triviality of $t$-arc stabilizers at the
  maximal arc-transitivity index $t$ of a finite connected cubic graph.
- `SimpleGraph.tutte_cubic_semiregular_le_five`: Tutte's bound $t \le 5$ under semiregular
  $t$-arc transitivity on a finite connected cubic graph.
-/

@[expose] public section

namespace SimpleGraph

section TutteCubic

variable {V : Type*} {Γ : SimpleGraph V}

/-! ### 1. Local $3$-Regular Graph Helpers and Maximal-$t$ Stabilizer Triviality -/

private def IsArcTuple (Γ : SimpleGraph V) (s : ℕ) (γ : Fin (s + 1) → V) : Prop :=
  (∀ i : Fin s, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
    ∀ i j : Fin (s + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j

private lemma exists_three_neighbors [Γ.LocallyFinite] (hreg : Γ.IsRegularOfDegree 3) (u : V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x : V, Γ.Adj u x ↔ x = a ∨ x = b ∨ x = c := by
  classical
  have hcard : (Γ.neighborFinset u).card = 3 := by
    rw [Γ.card_neighborFinset_eq_degree, hreg u]
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  refine ⟨a, b, c, hab, hac, hbc, fun x ↦ ?_⟩
  rw [← Γ.mem_neighborFinset, hset]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma fix_adj_of_fix_two_adj [Γ.LocallyFinite] (hreg : Γ.IsRegularOfDegree 3)
    (φ : Γ ≃g Γ) {u w₁ w₂ z : V} (hw₁ : Γ.Adj u w₁) (hw₂ : Γ.Adj u w₂) (hne : w₁ ≠ w₂)
    (hz : Γ.Adj u z) (hφu : φ u = u) (hφ₁ : φ w₁ = w₁) (hφ₂ : φ w₂ = w₂) : φ z = z := by
  obtain ⟨a, b, c, hab, hac, hbc, hmem⟩ := exists_three_neighbors hreg u
  have hφz_adj : Γ.Adj u (φ z) := hφu ▸ φ.map_rel_iff.mpr hz
  have h1 := (hmem w₁).mp hw₁
  have h2 := (hmem w₂).mp hw₂
  have h3 := (hmem z).mp hz
  have h4 := (hmem (φ z)).mp hφz_adj
  have hφz_ne₁ : z ≠ w₁ → φ z ≠ w₁ := fun h heq ↦ h (φ.injective (heq.trans hφ₁.symm))
  have hφz_ne₂ : z ≠ w₂ → φ z ≠ w₂ := fun h heq ↦ h (φ.injective (heq.trans hφ₂.symm))
  by_cases hzw₁ : z = w₁
  · exact hzw₁ ▸ hφ₁
  · by_cases hzw₂ : z = w₂
    · exact hzw₂ ▸ hφ₂
    · have hn1 := hφz_ne₁ hzw₁
      have hn2 := hφz_ne₂ hzw₂
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        rcases h3 with rfl | rfl | rfl <;> rcases h4 with h4 | h4 | h4 <;>
        simp_all

private lemma exists_two_adj_ne [Γ.LocallyFinite] (hreg : Γ.IsRegularOfDegree 3)
    {u w : V} (hw : Γ.Adj u w) :
    ∃ z₁ z₂ : V, Γ.Adj u z₁ ∧ Γ.Adj u z₂ ∧ z₁ ≠ w ∧ z₂ ≠ w ∧ z₁ ≠ z₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, hmem⟩ := exists_three_neighbors hreg u
  rcases (hmem w).mp hw with rfl | rfl | rfl
  · exact ⟨b, c, (hmem b).mpr (Or.inr (Or.inl rfl)), (hmem c).mpr (Or.inr (Or.inr rfl)),
      hab.symm, hac.symm, hbc⟩
  · exact ⟨a, c, (hmem a).mpr (Or.inl rfl), (hmem c).mpr (Or.inr (Or.inr rfl)),
      hab, hbc.symm, hac⟩
  · exact ⟨a, b, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr (Or.inl rfl)),
      hac, hbc, hab⟩

private lemma eq_or_eq_of_adj_ne [Γ.LocallyFinite] (hreg : Γ.IsRegularOfDegree 3)
    {u w z₁ z₂ z : V} (hw : Γ.Adj u w) (hz₁ : Γ.Adj u z₁) (hz₂ : Γ.Adj u z₂)
    (h1w : z₁ ≠ w) (h2w : z₂ ≠ w) (h12 : z₁ ≠ z₂) (hz : Γ.Adj u z) (hzw : z ≠ w) :
    z = z₁ ∨ z = z₂ := by
  obtain ⟨a, b, c, hab, hac, hbc, hmem⟩ := exists_three_neighbors hreg u
  have h0 := (hmem w).mp hw
  have h1 := (hmem z₁).mp hz₁
  have h2 := (hmem z₂).mp hz₂
  have h3 := (hmem z).mp hz
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;> simp_all

private lemma map_eq_third_of_ne [Γ.LocallyFinite] (hreg : Γ.IsRegularOfDegree 3)
    (φ : Γ ≃g Γ) {u w z₁ z₂ : V} (hw : Γ.Adj u w) (hz₁ : Γ.Adj u z₁) (hz₂ : Γ.Adj u z₂)
    (h1w : z₁ ≠ w) (h2w : z₂ ≠ w) (h12 : z₁ ≠ z₂)
    (hφu : φ u = u) (hφw : φ w = w) (hne : φ z₁ ≠ z₁) : φ z₁ = z₂ := by
  have hadj : Γ.Adj u (φ z₁) := hφu ▸ φ.map_rel_iff.mpr hz₁
  have hnew : φ z₁ ≠ w := fun h ↦ h1w (φ.injective (h.trans hφw.symm))
  rcases eq_or_eq_of_adj_ne hreg hw hz₁ hz₂ h1w h2w h12 hadj hnew with h | h
  · exact absurd h hne
  · exact h

private lemma isArcTuple_rev {s : ℕ} {γ : Fin (s + 1) → V} (hγ : IsArcTuple Γ s γ) :
    IsArcTuple Γ s (fun i ↦ γ i.rev) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have h1 : i.rev.succ = i.castSucc.rev := by ext; simp [Fin.val_rev]; omega
    have h2 : i.rev.castSucc = i.succ.rev := by ext; simp [Fin.val_rev]
    have hadj := (hγ.1 i.rev).symm
    rwa [h1, h2] at hadj
  · exact (hγ.2 j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm

private lemma isArcTuple_snoc {s : ℕ} {γ : Fin (s + 1) → V} (hγ : IsArcTuple Γ s γ)
    {w : V} (hadj : Γ.Adj (γ (Fin.last s)) w)
    (hne : ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → γ i ≠ w) :
    IsArcTuple Γ (s + 1) (fun i ↦ if h : (i : ℕ) < s + 1 then γ ⟨i, h⟩ else w) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
    by_cases his : (i.succ : ℕ) < s + 1
    · simp only [his, ↓reduceDIte]
      exact hγ.1 ⟨i, by simp only [Fin.val_succ] at his; omega⟩
    · simp only [his, ↓reduceDIte]
      rwa [show (⟨i, i.isLt⟩ : Fin (s + 1)) = Fin.last s from
        Fin.ext (by simp only [Fin.val_last]; simp only [Fin.val_succ] at his; omega)]
  · have hi : (i : ℕ) < s + 1 := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hj : (j : ℕ) < s + 1
    · simp only [hj, ↓reduceDIte]; exact hγ.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    · simp only [hj, ↓reduceDIte]; exact hne ⟨i, hi⟩ (by dsimp only; omega)

private lemma isArcTuple_shift {s : ℕ} {γ : Fin (s + 2) → V} (hγ : IsArcTuple Γ (s + 1) γ) :
    IsArcTuple Γ s (fun i ↦ γ i.succ) :=
  ⟨fun i ↦ by simpa only [Fin.succ_castSucc] using hγ.1 i.succ,
    fun i j hij ↦ hγ.2 i.succ j.succ (by simp only [Fin.val_succ]; omega)⟩

private lemma exists_isArcTuple [Γ.LocallyFinite] (hconn : Γ.Connected)
    (hreg : Γ.IsRegularOfDegree 3) : ∀ t : ℕ, 1 ≤ t → ∃ γ : Fin (t + 1) → V, IsArcTuple Γ t γ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨u⟩ := hconn.nonempty
    have hcard : (Γ.neighborFinset u).card = 3 := by
      rw [Γ.card_neighborFinset_eq_degree, hreg u]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Γ.neighborFinset u).card)
    refine ⟨fun i ↦ if (i : ℕ) = 0 then u else w,
      ⟨fun i ↦ match i with | ⟨0, _⟩ => (Γ.mem_neighborFinset u w).mp hw,
       fun _ _ hij ↦ by omega⟩⟩
  | succ k hk ih =>
    obtain ⟨γ, hγ⟩ := ih
    have hadj_prev : Γ.Adj (γ (Fin.last k)) (γ ⟨k - 1, by omega⟩) := by
      have h := (hγ.1 ⟨k - 1, by omega⟩).symm
      rwa [show (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k from Fin.ext (by simp; omega)] at h
    obtain ⟨w, _, hw, _, hne, _, _⟩ := exists_two_adj_ne hreg hadj_prev
    exact ⟨_, isArcTuple_snoc hγ hw fun i hi ↦ by
      rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hne.symm⟩

/-- If `G` acts transitively on `t`-arcs (`t ≥ 1`) of a connected `3`-regular graph `Γ` and does
not act transitively on `(t + 1)`-arcs, then the pointwise stabilizer of every `t`-arc is trivial.
-/
theorem tutte_cubic_stabilizer_eq_bot_of_max [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)} {t : ℕ}
    (ht : 1 ≤ t) (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree 3)
    (htrans : ∀ γ₁ γ₂ : Fin (t + 1) → V,
      ((∀ i : Fin t, Γ.Adj (γ₁ i.castSucc) (γ₁ i.succ)) ∧
        ∀ i j : Fin (t + 1), (i : ℕ) + 2 = (j : ℕ) → γ₁ i ≠ γ₁ j) →
      ((∀ i : Fin t, Γ.Adj (γ₂ i.castSucc) (γ₂ i.succ)) ∧
        ∀ i j : Fin (t + 1), (i : ℕ) + 2 = (j : ℕ) → γ₂ i ≠ γ₂ j) →
      ∃ g : G, ∀ i : Fin (t + 1), g.1 (γ₁ i) = γ₂ i)
    (hnot : ¬ ∀ γ₁ γ₂ : Fin (t + 2) → V,
      ((∀ i : Fin (t + 1), Γ.Adj (γ₁ i.castSucc) (γ₁ i.succ)) ∧
        ∀ i j : Fin (t + 2), (i : ℕ) + 2 = (j : ℕ) → γ₁ i ≠ γ₁ j) →
      ((∀ i : Fin (t + 1), Γ.Adj (γ₂ i.castSucc) (γ₂ i.succ)) ∧
        ∀ i j : Fin (t + 2), (i : ℕ) + 2 = (j : ℕ) → γ₂ i ≠ γ₂ j) →
      ∃ g : G, ∀ i : Fin (t + 2), g.1 (γ₁ i) = γ₂ i)
    (γ : Fin (t + 1) → V)
    (hγ : (∀ i : Fin t, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
      ∀ i j : Fin (t + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j)
    (g : G) (hg : ∀ i : Fin (t + 1), g.1 (γ i) = γ i) : g = 1 := by
  have hfix_end : ∀ (δ : Fin (t + 1) → V), IsArcTuple Γ t δ →
      (∀ i : Fin (t + 1), g.1 (δ i) = δ i) →
      ∀ w : V, Γ.Adj (δ (Fin.last t)) w → g.1 w = w := by
    intro δ hδ hgδ w hw
    have hadj_prev : Γ.Adj (δ (Fin.last t)) (δ ⟨t - 1, by omega⟩) := by
      have h := (hδ.1 ⟨t - 1, by omega⟩).symm
      rwa [show (⟨t - 1, by omega⟩ : Fin t).succ = Fin.last t from Fin.ext (by simp; omega)] at h
    obtain ⟨z₁, z₂, hz₁, hz₂, h1p, h2p, h12⟩ := exists_two_adj_ne hreg hadj_prev
    by_contra hgw
    have hneq_prev : w ≠ δ ⟨t - 1, by omega⟩ := fun h ↦ hgw (h ▸ hgδ ⟨t - 1, by omega⟩)
    have hswap : g.1 z₁ = z₂ ∧ g.1 z₂ = z₁ := by
      rcases eq_or_eq_of_adj_ne hreg hadj_prev hz₁ hz₂ h1p h2p h12 hw hneq_prev with hw1 | hw2
      · rw [hw1] at hgw
        have h12' : g.1 z₁ = z₂ :=
          map_eq_third_of_ne hreg g.1 hadj_prev hz₁ hz₂ h1p h2p h12
            (hgδ (Fin.last t)) (hgδ ⟨t - 1, by omega⟩) hgw
        have h21' : g.1 z₂ = z₁ :=
          map_eq_third_of_ne hreg g.1 hadj_prev hz₂ hz₁ h2p h1p h12.symm
            (hgδ (Fin.last t)) (hgδ ⟨t - 1, by omega⟩)
            (fun h ↦ h12 (g.1.injective (h12'.trans h.symm)))
        exact ⟨h12', h21'⟩
      · rw [hw2] at hgw
        have h21' : g.1 z₂ = z₁ :=
          map_eq_third_of_ne hreg g.1 hadj_prev hz₂ hz₁ h2p h1p h12.symm
            (hgδ (Fin.last t)) (hgδ ⟨t - 1, by omega⟩) hgw
        have h12' : g.1 z₁ = z₂ :=
          map_eq_third_of_ne hreg g.1 hadj_prev hz₁ hz₂ h1p h2p h12
            (hgδ (Fin.last t)) (hgδ ⟨t - 1, by omega⟩)
            (fun h ↦ h12.symm (g.1.injective (h21'.trans h.symm)))
        exact ⟨h12', h21'⟩
    apply hnot
    intro α₁ α₂ hα₁ hα₂
    have hα₁t : IsArcTuple Γ t (fun i ↦ α₁ i.castSucc) :=
      ⟨fun i ↦ hα₁.1 i.castSucc, fun i j hij ↦ hα₁.2 i.castSucc j.castSucc hij⟩
    have hα₂t : IsArcTuple Γ t (fun i ↦ α₂ i.castSucc) :=
      ⟨fun i ↦ hα₂.1 i.castSucc, fun i j hij ↦ hα₂.2 i.castSucc j.castSucc hij⟩
    obtain ⟨k₁, hk₁⟩ := htrans (fun i ↦ α₁ i.castSucc) δ hα₁t hδ
    obtain ⟨k₂, hk₂⟩ := htrans (fun i ↦ α₂ i.castSucc) δ hα₂t hδ
    have hk_ext : ∀ (α : Fin (t + 2) → V) (hα : IsArcTuple Γ (t + 1) α) (k : G),
        (∀ i : Fin (t + 1), k.1 (α i.castSucc) = δ i) →
        k.1 (α (Fin.last (t + 1))) = z₁ ∨ k.1 (α (Fin.last (t + 1))) = z₂ := by
      intro α hα k hk
      have hadj_a : Γ.Adj (δ (Fin.last t)) (k.1 (α (Fin.last (t + 1)))) := by
        rw [← hk (Fin.last t)]
        exact k.1.map_rel_iff.mpr (hα.1 (Fin.last t))
      have hne_a : k.1 (α (Fin.last (t + 1))) ≠ δ ⟨t - 1, by omega⟩ := by
        rw [← hk ⟨t - 1, by omega⟩]
        exact (k.1.injective.ne (hα.2 (⟨t - 1, by omega⟩ : Fin (t + 1)).castSucc
          (Fin.last (t + 1)) (by simp; omega))).symm
      exact eq_or_eq_of_adj_ne hreg hadj_prev hz₁ hz₂ h1p h2p h12 hadj_a hne_a
    have h_step : ∃ m : G, (∀ i : Fin (t + 1), m.1 (δ i) = δ i) ∧
        m.1 (k₁.1 (α₁ (Fin.last (t + 1)))) = k₂.1 (α₂ (Fin.last (t + 1))) := by
      rcases hk_ext α₁ hα₁ k₁ hk₁ with h1 | h1 <;> rcases hk_ext α₂ hα₂ k₂ hk₂ with h2 | h2
      · exact ⟨1, fun _ ↦ rfl, h1.trans h2.symm⟩
      · exact ⟨g, hgδ, h1.symm ▸ h2.symm ▸ hswap.1⟩
      · exact ⟨g, hgδ, h1.symm ▸ h2.symm ▸ hswap.2⟩
      · exact ⟨1, fun _ ↦ rfl, h1.trans h2.symm⟩
    obtain ⟨m, hmδ, hmlast⟩ := h_step
    refine ⟨k₂⁻¹ * m * k₁, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change k₂.1.symm (m.1 (k₁.1 (α₁ (Fin.last (t + 1))))) = α₂ (Fin.last (t + 1))
      rw [hmlast, k₂.1.symm_apply_apply]
    · change k₂.1.symm (m.1 (k₁.1 (α₁ j.castSucc))) = α₂ j.castSucc
      rw [hk₁ j, hmδ j, ← hk₂ j, k₂.1.symm_apply_apply]
  let P : V → Prop := fun x ↦ ∃ δ : Fin (t + 1) → V, IsArcTuple Γ t δ ∧
    δ (Fin.last t) = x ∧ ∀ i : Fin (t + 1), g.1 (δ i) = δ i
  have hP_step : ∀ {x y : V}, P x → Γ.Adj x y → P y := by
    intro x y ⟨δ, hδ, hδlast, hgδ⟩ hxy
    by_cases hy : y = δ ⟨t - 1, by omega⟩
    · have hrev := isArcTuple_rev hδ
      have hgrev : ∀ i : Fin (t + 1), g.1 (δ i.rev) = δ i.rev := fun i ↦ hgδ i.rev
      have hadj0 : Γ.Adj (δ 0) (δ ⟨1, by omega⟩) := by
        have h := hδ.1 ⟨0, by omega⟩
        rwa [show (⟨0, by omega⟩ : Fin t).castSucc = 0 from Fin.ext rfl,
          show (⟨0, by omega⟩ : Fin t).succ = ⟨1, by omega⟩ from Fin.ext rfl] at h
      obtain ⟨u, _, huadj, _, hune, _, _⟩ := exists_two_adj_ne hreg hadj0
      have hgu : g.1 u = u :=
        hfix_end (fun i ↦ δ i.rev) hrev hgrev u (by simpa only [Fin.rev_last] using huadj)
      have hsnoc := isArcTuple_snoc hrev (by simpa only [Fin.rev_last] using huadj) (fun i hi ↦ by
        have hrev_eq : i.rev = ⟨1, by omega⟩ := Fin.ext (by simp [Fin.val_rev]; omega)
        rw [hrev_eq]; exact hune.symm)
      have hsh := isArcTuple_rev (isArcTuple_shift hsnoc)
      refine ⟨_, hsh, ?_, fun i ↦ ?_⟩
      · have hval : ((Fin.last t).rev.succ : ℕ) = 1 := by simp
        have hlt : ((Fin.last t).rev.succ : ℕ) < t + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨((Fin.last t).rev.succ : ℕ), hlt⟩ : Fin (t + 1)).rev = ⟨t - 1, by omega⟩ :=
          Fin.ext (by simp [Fin.val_rev])
        rw [heq, hy]
      · split_ifs with hlt
        · exact hgδ _
        · exact hgu
    · have hgy : g.1 y = y := hfix_end δ hδ hgδ y (hδlast.symm ▸ hxy)
      have hsnoc := isArcTuple_snoc hδ (hδlast.symm ▸ hxy) fun i hi ↦ by
        have : i = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [this]; exact Ne.symm hy
      refine ⟨_, isArcTuple_shift hsnoc, ?_, fun i ↦ ?_⟩
      · simp
      · split_ifs with hlt
        · exact hgδ _
        · exact hgy
  have hP_walk : ∀ {a b : V} (w : Γ.Walk a b), P a → P b := fun w ha ↦ by
    induction w with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hP_step ha hadj)
  have hP_all : ∀ v : V, P v := fun v ↦ by
    obtain ⟨w⟩ := hconn.preconnected (γ (Fin.last t)) v
    exact hP_walk w ⟨γ, hγ, rfl, hg⟩
  refine Subtype.ext (RelIso.ext fun v ↦ ?_)
  obtain ⟨δ, _, rfl, hgδ⟩ := hP_all v
  exact hgδ (Fin.last t)

/-! ### 2. Finite Subgroup, Elementary Abelian Involution Product, and Center Disjointness -/

private lemma subgroup_eq_of_le_of_natCard_eq {H : Type*} [Group H] [Finite H]
    {A B : Subgroup H} (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  classical
  cases nonempty_fintype H
  have hsub : (A : Set H).toFinset ⊆ (B : Set H).toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (hle (Set.mem_toFinset.mp hx))
  have hcA : (A : Set H).toFinset.card = Nat.card A := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  have hcB : (B : Set H).toFinset.card = Nat.card B := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  ext x
  simpa only [Set.mem_toFinset, SetLike.mem_coe] using Finset.ext_iff.mp heq x

private lemma eq_sup_of_index_two {H : Type*} [Group H] [Finite H]
    {A B : Subgroup H} {x : H} (hle : A ≤ B) (hxB : x ∈ B) (hxA : x ∉ A)
    (hcard : Nat.card B = 2 * Nat.card A) : A ⊔ Subgroup.closure {x} = B := by
  set M := A ⊔ Subgroup.closure {x}
  have hAM : A ≤ M := le_sup_left
  have hMB : M ≤ B :=
    sup_le hle (by rw [Subgroup.closure_le]; exact Set.singleton_subset_iff.mpr hxB)
  have hdvd1 : Nat.card A ∣ Nat.card M := Subgroup.card_dvd_of_le hAM
  have hdvd2 : Nat.card M ∣ Nat.card B := Subgroup.card_dvd_of_le hMB
  obtain ⟨d, hd⟩ := hdvd1
  have hposA : 0 < Nat.card A := Nat.card_pos
  have hd2 : d ∣ 2 := by
    rw [hd, hcard, mul_comm 2] at hdvd2
    exact (Nat.mul_dvd_mul_iff_left hposA).mp hdvd2
  have hdne1 : d ≠ 1 := fun h1 ↦ by
    have hEq : A = M := subgroup_eq_of_le_of_natCard_eq hAM (by rw [hd, h1, mul_one])
    have hxM : x ∈ M := (le_sup_right : Subgroup.closure {x} ≤ M)
      (Subgroup.subset_closure (Set.mem_singleton x))
    exact hxA (hEq ▸ hxM)
  have hd_eq : d = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h1 | h2
    · exact absurd h1 hdne1
    · exact h2
  exact subgroup_eq_of_le_of_natCard_eq hMB (by rw [hd, hd_eq, hcard, mul_comm])

private lemma eq_sup_of_two_subgroups_index_three {H : Type*} [Group H] [Finite H]
    {P A B : Subgroup H} (hAP : A ≤ P) (hBP : B ≤ P) (hne : A ≠ B) {n : ℕ}
    (hA : Nat.card A = n) (hB : Nat.card B = n) (hP : Nat.card P = 3 * n) : A ⊔ B = P := by
  set M := A ⊔ B
  have hAM : A ≤ M := le_sup_left
  have hMP : M ≤ P := sup_le hAP hBP
  have hdvd1 : Nat.card A ∣ Nat.card M := Subgroup.card_dvd_of_le hAM
  have hdvd2 : Nat.card M ∣ Nat.card P := Subgroup.card_dvd_of_le hMP
  obtain ⟨d, hd⟩ := hdvd1
  have hposA : 0 < Nat.card A := Nat.card_pos
  have hd3 : d ∣ 3 := by
    rw [hd, hA, hP, mul_comm 3] at hdvd2
    exact (Nat.mul_dvd_mul_iff_left (hA ▸ hposA)).mp hdvd2
  have hdne1 : d ≠ 1 := fun h1 ↦ by
    have hAMeq : A = M := subgroup_eq_of_le_of_natCard_eq hAM (by rw [hd, h1, mul_one])
    have hBA : B ≤ A := hAMeq ▸ le_sup_right
    exact hne (subgroup_eq_of_le_of_natCard_eq hBA (hB.trans hA.symm)).symm
  have hd_eq : d = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with h1 | h3
    · exact absurd h1 hdne1
    · exact h3
  exact subgroup_eq_of_le_of_natCard_eq hMP (by rw [hd, hd_eq, hA, hP, mul_comm])

private lemma exists_unique_involution_of_natCard_eq_two {H : Type*} [Group H] [Finite H]
    {A : Subgroup H} (hA : Nat.card A = 2) :
    ∃ x : H, x ∈ A ∧ x ≠ 1 ∧ x * x = 1 ∧ ∀ y ∈ A, y = 1 ∨ y = x := by
  have hnt : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨x, hxA⟩, hxne⟩ : ∃ a : A, a ≠ 1 := exists_ne 1
  have hx1 : x ≠ 1 := fun h ↦ hxne (Subtype.ext h)
  have hall : ∀ y ∈ A, y = 1 ∨ y = x := by
    classical
    cases nonempty_fintype A
    have hcard : Fintype.card A = 2 := by rwa [← Nat.card_eq_fintype_card]
    have hpair : ({1, ⟨x, hxA⟩} : Finset A).card = 2 := Finset.card_pair hxne.symm
    have huniv : ({1, ⟨x, hxA⟩} : Finset A) = Finset.univ :=
      Finset.eq_univ_of_card _ (hpair.trans hcard.symm)
    intro y hyA
    have hmem : (⟨y, hyA⟩ : A) ∈ ({1, ⟨x, hxA⟩} : Finset A) := by
      rw [huniv]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | hx'
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (congrArg Subtype.val hx')
  have hsq : x * x = 1 := by
    rcases hall (x * x) (A.mul_mem hxA hxA) with h1 | hx'
    · exact h1
    · exfalso; exact hx1 (mul_left_cancel (hx'.trans (mul_one x).symm))
  exact ⟨x, hxA, hx1, hsq, hall⟩

private def elemProd {H : Type*} [Monoid H] (f : ℤ → H) :
    (lo : ℤ) → (n : ℕ) → (Fin n → Bool) → H
  | _, 0, _ => 1
  | lo, n + 1, e => (if e 0 then f lo else 1) * elemProd f (lo + 1) n (fun i ↦ e i.succ)

private lemma elemProd_false {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ) :
    elemProd f lo n (fun _ ↦ false) = 1 := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [elemProd, Bool.false_eq_true, ↓reduceIte, one_mul, ih]

private lemma elemProd_comm_left {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (e : Fin n → Bool) {h : H}
    (hcomm : ∀ i : Fin n, e i = true → h * f (lo + i) = f (lo + i) * h) :
    h * elemProd f lo n e = elemProd f lo n e * h := by
  induction n generalizing lo with
  | zero => simp [elemProd]
  | succ n ih =>
    simp only [elemProd]
    have hhead : h * (if e 0 then f lo else 1) = (if e 0 then f lo else 1) * h := by
      cases h0 : e 0
      · simp
      · simpa using hcomm 0 h0
    have htail : h * elemProd f (lo + 1) n (fun i ↦ e i.succ) =
        elemProd f (lo + 1) n (fun i ↦ e i.succ) * h := by
      apply ih (lo + 1) (fun i ↦ e i.succ)
      intro i hi
      have hidx : lo + 1 + (i : ℤ) = lo + (i.succ : ℤ) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      rw [hidx]
      exact hcomm i.succ hi
    rw [← mul_assoc, hhead, mul_assoc, htail, ← mul_assoc]

private lemma elemProd_mul {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (hinv : ∀ j : ℤ, f j * f j = 1)
    (hcomm : ∀ i j : ℤ, lo ≤ i → i < lo + n → lo ≤ j → j < lo + n → f i * f j = f j * f i)
    (e₁ e₂ : Fin n → Bool) :
    elemProd f lo n e₁ * elemProd f lo n e₂ = elemProd f lo n (fun i ↦ xor (e₁ i) (e₂ i)) := by
  induction n generalizing lo with
  | zero => simp [elemProd]
  | succ n ih =>
    simp only [elemProd]
    have hcomm_tail : ∀ i j : ℤ, lo + 1 ≤ i → i < lo + 1 + n → lo + 1 ≤ j → j < lo + 1 + n →
        f i * f j = f j * f i := fun i j hi1 hi2 hj1 hj2 ↦
      hcomm i j (by omega) (by omega) (by omega) (by omega)
    have hcomm_head : elemProd f (lo + 1) n (fun i ↦ e₁ i.succ) * (if e₂ 0 then f lo else 1) =
        (if e₂ 0 then f lo else 1) * elemProd f (lo + 1) n (fun i ↦ e₁ i.succ) := by
      symm
      apply elemProd_comm_left
      intro i _
      cases e₂ 0
      · simp
      · exact hcomm lo (lo + 1 + i) (by omega) (by omega) (by omega) (by omega)
    calc (if e₁ 0 then f lo else 1) * elemProd f (lo + 1) n (fun i ↦ e₁ i.succ) *
          ((if e₂ 0 then f lo else 1) * elemProd f (lo + 1) n (fun i ↦ e₂ i.succ))
        = (if e₁ 0 then f lo else 1) *
            (elemProd f (lo + 1) n (fun i ↦ e₁ i.succ) * (if e₂ 0 then f lo else 1)) *
            elemProd f (lo + 1) n (fun i ↦ e₂ i.succ) := by simp only [mul_assoc]
      _ = ((if e₁ 0 then f lo else 1) * (if e₂ 0 then f lo else 1)) *
            (elemProd f (lo + 1) n (fun i ↦ e₁ i.succ) *
              elemProd f (lo + 1) n (fun i ↦ e₂ i.succ)) := by
          rw [hcomm_head]; simp only [mul_assoc]
      _ = (if xor (e₁ 0) (e₂ 0) then f lo else 1) *
            elemProd f (lo + 1) n (fun i ↦ xor (e₁ i.succ) (e₂ i.succ)) := by
          rw [ih (lo + 1) hcomm_tail]
          cases e₁ 0 <;> cases e₂ 0 <;> simp [hinv lo]

private lemma elemProd_single {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ) (k : Fin n) :
    elemProd f lo n (fun i ↦ decide (i = k)) = f (lo + k) := by
  induction n generalizing lo with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp only [elemProd, decide_true, ↓reduceIte, Fin.val_zero, Nat.cast_zero, add_zero]
      have htail : (fun i : Fin n ↦ decide (i.succ = 0)) = fun _ ↦ false := by
        ext i; simp [Fin.succ_ne_zero]
      rw [htail, elemProd_false, mul_one]
    · simp only [elemProd, (Fin.succ_ne_zero k').symm, decide_false, Bool.false_eq_true, ↓reduceIte,
        one_mul]
      have htail : (fun i : Fin n ↦ decide (i.succ = k'.succ)) = fun i ↦ decide (i = k') := by
        ext i; simp
      rw [htail, ih (lo + 1) k']
      congr 1; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

private lemma mem_closure_eq_elemProd {H : Type*} [Group H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (hinv : ∀ j : ℤ, f j * f j = 1)
    (hcomm : ∀ i j : ℤ, lo ≤ i → i < lo + n → lo ≤ j → j < lo + n → f i * f j = f j * f i)
    {g : H} (hg : g ∈ Subgroup.closure (f '' {j : ℤ | lo ≤ j ∧ j < lo + n})) :
    ∃ e : Fin n → Bool, g = elemProd f lo n e := by
  let S : Subgroup H :=
    { carrier := {h | ∃ e : Fin n → Bool, h = elemProd f lo n e}
      one_mem' := ⟨fun _ ↦ false, (elemProd_false f lo n).symm⟩
      mul_mem' := by
        rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
        exact ⟨fun i ↦ xor (e₁ i) (e₂ i), elemProd_mul f lo n hinv hcomm e₁ e₂⟩
      inv_mem' := by
        rintro _ ⟨e, rfl⟩
        refine ⟨e, (eq_inv_of_mul_eq_one_left ?_).symm⟩
        rw [elemProd_mul f lo n hinv hcomm e e]
        have hxor : (fun i ↦ xor (e i) (e i)) = fun _ ↦ false := by ext i; cases e i <;> rfl
        rw [hxor, elemProd_false] }
  have hle : Subgroup.closure (f '' {j : ℤ | lo ≤ j ∧ j < lo + n}) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
    let k : Fin n := ⟨(j - lo).toNat, by omega⟩
    refine ⟨fun i ↦ decide (i = k), ?_⟩
    rw [elemProd_single]
    congr 1; dsimp only [k]; omega
  exact hle hg

private lemma elemProd_eq_first_mul {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (e : Fin n → Bool) (r : Fin n) (hr : e r = true)
    (hmin : ∀ i : Fin n, i < r → e i = false) :
    ∃ w : H, elemProd f lo n e = f (lo + r) * w ∧
      ∀ h : H, (∀ j : Fin n, r < j → h * f (lo + j) = f (lo + j) * h) → h * w = w * h := by
  induction n generalizing lo with
  | zero => exact Fin.elim0 r
  | succ n ih =>
    refine Fin.cases ?_ (fun r' ↦ ?_) r hr hmin
    · intro hr0 _
      refine ⟨elemProd f (lo + 1) n (fun i ↦ e i.succ), ?_, fun h hcomm ↦ ?_⟩
      · simp [elemProd, hr0]
      · apply elemProd_comm_left
        intro i _
        have hidx : lo + 1 + (i : ℤ) = lo + (i.succ : ℤ) := by
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
        rw [hidx]
        exact hcomm i.succ (Fin.succ_pos i)
    · intro hrr' hmin'
      have h0 : e 0 = false := hmin' 0 (Fin.succ_pos r')
      obtain ⟨w, hw, hwcomm⟩ := ih (lo + 1) (fun i ↦ e i.succ) r' hrr'
        (fun i hi ↦ hmin' i.succ (Fin.succ_lt_succ_iff.mpr hi))
      refine ⟨w, ?_, fun h hcomm ↦ hwcomm h fun j hj ↦ ?_⟩
      · simp only [elemProd, h0, Bool.false_eq_true, ↓reduceIte, one_mul, hw]
        congr 2; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      · have hidx : lo + 1 + (j : ℤ) = lo + (j.succ : ℤ) := by
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
        rw [hidx]
        exact hcomm j.succ (Fin.succ_lt_succ_iff.mpr hj)

private lemma elemProd_eq_mul_last {H : Type*} [Monoid H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (e : Fin n → Bool) (s : Fin n) (hs : e s = true)
    (hmax : ∀ i : Fin n, s < i → e i = false) :
    ∃ w : H, elemProd f lo n e = w * f (lo + s) ∧
      ∀ h : H, (∀ j : Fin n, j < s → h * f (lo + j) = f (lo + j) * h) → h * w = w * h := by
  induction n generalizing lo with
  | zero => exact Fin.elim0 s
  | succ n ih =>
    refine Fin.cases ?_ (fun s' ↦ ?_) s hs hmax
    · intro hs0 hmax0
      have htail : (fun i : Fin n ↦ e i.succ) = fun _ ↦ false := by
        ext i; exact hmax0 i.succ (Fin.succ_pos i)
      refine ⟨1, ?_, fun _ _ ↦ by simp⟩
      simp [elemProd, hs0, htail, elemProd_false]
    · intro hss' hmax'
      obtain ⟨w, hw, hwcomm⟩ := ih (lo + 1) (fun i ↦ e i.succ) s' hss'
        (fun i hi ↦ hmax' i.succ (Fin.succ_lt_succ_iff.mpr hi))
      refine ⟨(if e 0 then f lo else 1) * w, ?_, fun h hcomm ↦ ?_⟩
      · simp only [elemProd, hw, ← mul_assoc]
        congr 2; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
      · have hhead : h * (if e 0 then f lo else 1) = (if e 0 then f lo else 1) * h := by
          cases e 0
          · simp
          · simpa using hcomm 0 (Fin.succ_pos s')
        have hw' : h * w = w * h := hwcomm h fun j hj ↦ by
          have hidx : lo + 1 + (j : ℤ) = lo + (j.succ : ℤ) := by
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
          rw [hidx]
          exact hcomm j.succ (Fin.succ_lt_succ_iff.mpr hj)
        rw [← mul_assoc, hhead, mul_assoc, hw', ← mul_assoc]

private lemma elemProd_conj_eq {H : Type*} [Group H] (f : ℤ → H) (lo : ℤ) (n : ℕ)
    (e : Fin n → Bool) (a : H) (k : ℤ) (hconj : ∀ j : ℤ, a * f j * a⁻¹ = f (k + j)) :
    a * elemProd f lo n e * a⁻¹ = elemProd f (k + lo) n e := by
  induction n generalizing lo with
  | zero => simp [elemProd]
  | succ n ih =>
    simp only [elemProd]
    have hhead : a * (if e 0 then f lo else 1) * a⁻¹ = (if e 0 then f (k + lo) else 1) := by
      cases e 0
      · simp
      · simpa using hconj lo
    have htail : a * elemProd f (lo + 1) n (fun i ↦ e i.succ) * a⁻¹ =
        elemProd f (k + lo + 1) n (fun i ↦ e i.succ) := by
      have := ih (lo + 1) (fun i ↦ e i.succ)
      rwa [show k + (lo + 1) = k + lo + 1 by ring] at this
    calc a * ((if e 0 then f lo else 1) * elemProd f (lo + 1) n (fun i ↦ e i.succ)) * a⁻¹
        = (a * (if e 0 then f lo else 1) * a⁻¹) *
            (a * elemProd f (lo + 1) n (fun i ↦ e i.succ) * a⁻¹) := by
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = (if e 0 then f (k + lo) else 1) * elemProd f (k + lo + 1) n (fun i ↦ e i.succ) := by
          rw [hhead, htail]

/-- Key algebraic identity for Lemmas A and B: if involutions `p, q, k` satisfy `k * q = q * k`
and `[p, k]` commutes with `q`, then `k` commutes with `[p, q]`. -/
private lemma involution_conj_comm_eq {H : Type*} [Group H] {p q k : H}
    (hp : p * p = 1) (hk : k * k = 1)
    (hkq : k * q = q * k) (hvq : (p * k * p * k) * q = q * (p * k * p * k)) :
    k * (p * q * p * q) * k = p * q * p * q := by
  set v := p * k * p * k
  have hkpk : k * p * k = p * v := by
    dsimp only [v]
    calc k * p * k = (p * p) * k * p * k := by rw [hp, one_mul]
      _ = p * (p * k * p * k) := by simp only [mul_assoc]
  have hvpv : v * p * v = p := by
    have hsq : (p * v) * (p * v) = 1 := by
      rw [← hkpk]
      calc (k * p * k) * (k * p * k) = k * p * (k * k) * p * k := by simp only [mul_assoc]
        _ = k * (p * p) * k := by rw [hk, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hp, mul_one, hk]
    calc v * p * v = (p * p) * v * p * v := by rw [hp, one_mul]
      _ = p * ((p * v) * (p * v)) := by simp only [mul_assoc]
      _ = p := by rw [hsq, mul_one]
  have hkq' : k * q * k = q := by rw [hkq, mul_assoc, hk, mul_one]
  calc k * (p * q * p * q) * k
      = (k * p * k) * (k * q * k) * (k * p * k) * (k * q * k) := by
        symm
        calc (k * p * k) * (k * q * k) * (k * p * k) * (k * q * k)
            = k * p * (k * k) * q * (k * k) * p * (k * k) * q * k := by simp only [mul_assoc]
          _ = k * (p * q * p * q) * k := by
              rw [hk, mul_one, mul_one, mul_one]; simp only [mul_assoc]
    _ = (p * v) * q * (p * v) * q := by rw [hkpk, hkq']
    _ = p * (v * q) * p * v * q := by simp only [mul_assoc]
    _ = p * (q * v) * p * v * q := by rw [hvq]
    _ = p * q * (v * p * v) * q := by simp only [mul_assoc]
    _ = p * q * p * q := by rw [hvpv]

/-- **Center Disjointness**: in a connected `1`-arc-transitive graph, any element lying in the
center of the vertex stabilizers of two adjacent vertices must be trivial. -/
private lemma center_stabilizer_inter_eq_one {G : Subgroup (Γ ≃g Γ)} (hconn : Γ.Connected)
    (htrans1 : ∀ u₁ v₁ u₂ v₂ : V, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ →
      ∃ g : G, g.1 u₁ = u₂ ∧ g.1 v₁ = v₂)
    {u v : V} (huv : Γ.Adj u v) {z : G}
    (hzu : z ∈ MulAction.stabilizer G u) (hzv : z ∈ MulAction.stabilizer G v)
    (hcu : ∀ h ∈ MulAction.stabilizer G u, z * h = h * z)
    (hcv : ∀ h ∈ MulAction.stabilizer G v, z * h = h * z) : z = 1 := by
  let P : V → Prop := fun x ↦
    z ∈ MulAction.stabilizer G x ∧ ∀ h ∈ MulAction.stabilizer G x, z * h = h * z
  have hstep : ∀ {x y w : V}, P x → P y → Γ.Adj x y → Γ.Adj x w → P w := by
    intro x y w ⟨hzx, hcx⟩ ⟨hzy, hcy⟩ hxy hxw
    obtain ⟨g, hgx, hgy⟩ := htrans1 x y x w hxy hxw
    have hg_stab : g ∈ MulAction.stabilizer G x := hgx
    have hgz : g * z = z * g := (hcx g hg_stab).symm
    have hgzg : g * z * g⁻¹ = z := by rw [hgz, mul_inv_cancel_right]
    refine ⟨?_, fun h hh ↦ ?_⟩
    · change z.1 w = w
      have h1 : (g * z * g⁻¹).1 w = g.1 (z.1 (g.1.symm w)) := rfl
      rw [← hgzg, h1, ← hgy, g.1.symm_apply_apply]
      exact congrArg g.1 hzy
    · have hh' : g⁻¹ * h * g ∈ MulAction.stabilizer G y := by
        change g.1.symm (h.1 (g.1 y)) = y
        rw [hgy, show h.1 w = w from hh, ← hgy, g.1.symm_apply_apply]
      have hcomm := hcy (g⁻¹ * h * g) hh'
      calc z * h = (g * z * g⁻¹) * h := by rw [hgzg]
        _ = g * (z * (g⁻¹ * h * g)) * g⁻¹ := by group
        _ = g * ((g⁻¹ * h * g) * z) * g⁻¹ := by rw [hcomm]
        _ = h * (g * z * g⁻¹) := by group
        _ = h * z := by rw [hgzg]
  let Q : V → Prop := fun x ↦ P x ∧ ∃ y : V, Γ.Adj x y ∧ P y
  have hQ_step : ∀ {x w : V}, Q x → Γ.Adj x w → Q w := by
    intro x w ⟨hPx, y, hxy, hPy⟩ hxw
    exact ⟨hstep hPx hPy hxy hxw, x, hxw.symm, hPx⟩
  have hQ_walk : ∀ {a b : V} (p : Γ.Walk a b), Q a → Q b := fun p ha ↦ by
    induction p with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hQ_step ha hadj)
  have hQ_all : ∀ x : V, Q x := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected u x
    exact hQ_walk p ⟨⟨hzu, hcu⟩, v, huv, ⟨hzv, hcv⟩⟩
  refine Subtype.ext (RelIso.ext fun x ↦ (hQ_all x).1.1)

/-! ### 3. Tutte's Bound $t \le 5$ under Semiregular $t$-Arc Transitivity -/

/-- **Tutte's Cubic Bound** ($t \le 5$): in a finite connected $3$-regular graph $\Gamma$, if
$G \le \mathrm{Aut}(\Gamma)$ acts $t$-arc-transitively with $|G_v| = 3 \cdot 2^{t - 1}$ and
$|G_\gamma| = 2^{t - k}$ for every $k$-arc ($1 \le k \le t$), then $t \le 5$. -/
theorem tutte_cubic_semiregular_le_five [Finite V] [Γ.LocallyFinite] {G : Subgroup (Γ ≃g Γ)}
    {t : ℕ} (hconn : Γ.Connected) (hreg : Γ.IsRegularOfDegree 3)
    (htrans : ∀ γ₁ γ₂ : Fin (t + 1) → V,
      ((∀ i : Fin t, Γ.Adj (γ₁ i.castSucc) (γ₁ i.succ)) ∧
        ∀ i j : Fin (t + 1), (i : ℕ) + 2 = (j : ℕ) → γ₁ i ≠ γ₁ j) →
      ((∀ i : Fin t, Γ.Adj (γ₂ i.castSucc) (γ₂ i.succ)) ∧
        ∀ i j : Fin (t + 1), (i : ℕ) + 2 = (j : ℕ) → γ₂ i ≠ γ₂ j) →
      ∃ g : G, ∀ i : Fin (t + 1), g.1 (γ₁ i) = γ₂ i)
    (htrans1 : ∀ u₁ v₁ u₂ v₂ : V, Γ.Adj u₁ v₁ → Γ.Adj u₂ v₂ →
      ∃ g : G, g.1 u₁ = u₂ ∧ g.1 v₁ = v₂)
    (hcard : ∀ k : ℕ, 1 ≤ k → k ≤ t → ∀ γ : Fin (k + 1) → V,
      ((∀ i : Fin k, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
        ∀ i j : Fin (k + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j) →
      Nat.card {g : G // ∀ i : Fin (k + 1), g.1 (γ i) = γ i} = 2 ^ (t - k))
    (hcard_v : ∀ v : V, Nat.card (MulAction.stabilizer G v) = 3 * 2 ^ (t - 1)) :
    t ≤ 5 := by
  by_contra ht5
  have ht6 : 6 ≤ t := by omega
  have : Finite (Γ ≃g Γ) :=
    Finite.of_injective (fun f : Γ ≃g Γ ↦ (f : V → V)) DFunLike.coe_injective
  have : Finite G := Subtype.finite
  -- Step 1: Construct a shunt `a : G` and bi-infinite path `v : ℤ → V`.
  obtain ⟨γ₀, hγ₀⟩ := exists_isArcTuple hconn hreg t (by omega)
  have hadj_prev0 : Γ.Adj (γ₀ (Fin.last t)) (γ₀ ⟨t - 1, by omega⟩) := by
    have h := (hγ₀.1 ⟨t - 1, by omega⟩).symm
    rwa [show (⟨t - 1, by omega⟩ : Fin t).succ = Fin.last t from Fin.ext (by simp; omega)] at h
  obtain ⟨w_next, _, hw_adj, _, hw_ne, _, _⟩ := exists_two_adj_ne hreg hadj_prev0
  let γ₁ : Fin (t + 1) → V :=
    fun i ↦ if h : (i.succ : ℕ) < t + 1 then γ₀ ⟨i.succ, h⟩ else w_next
  have hsnoc0 := isArcTuple_snoc hγ₀ hw_adj fun i hi ↦ by
    rw [show i = ⟨t - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hw_ne.symm
  have hγ₁ : IsArcTuple Γ t γ₁ := isArcTuple_shift hsnoc0
  obtain ⟨a, ha⟩ := htrans γ₀ γ₁ hγ₀ hγ₁
  let v : ℤ → V := fun n ↦ (a ^ n).1 (γ₀ 0)
  have hzpow_v : ∀ m n : ℤ, (a ^ m).1 (v n) = v (m + n) := fun m n ↦ by
    change (a ^ m * a ^ n).1 (γ₀ 0) = (a ^ (m + n)).1 (γ₀ 0)
    rw [zpow_add]
  have hv0 : v 0 = γ₀ 0 := by simp [v]
  have hv1 : v 1 = γ₀ ⟨1, by omega⟩ := by
    have h := ha 0
    simp only [v, zpow_one, h, γ₁]
    have hlt : ((0 : Fin (t + 1)).succ : ℕ) < t + 1 := by simp; omega
    simp only [hlt, ↓reduceDIte]
    congr 1
  have hv2 : v 2 = γ₀ ⟨2, by omega⟩ := by
    have h := ha ⟨1, by omega⟩
    have h2 : (2 : ℤ) = 1 + 1 := rfl
    calc v 2 = (a ^ (1 : ℤ)).1 (v 1) := by rw [hzpow_v, ← h2]
      _ = a.1 (γ₀ ⟨1, by omega⟩) := by rw [zpow_one, hv1]
      _ = γ₁ ⟨1, by omega⟩ := h
      _ = γ₀ ⟨2, by omega⟩ := by
        dsimp only [γ₁]
        have hlt : ((⟨1, by omega⟩ : Fin (t + 1)).succ : ℕ) < t + 1 := by simp; omega
        simp only [hlt, ↓reduceDIte]
        congr 1
  have hv_adj : ∀ n : ℤ, Γ.Adj (v n) (v (n + 1)) := fun n ↦ by
    have h01 : Γ.Adj (v 0) (v 1) := by
      rw [hv0, hv1]
      have h := hγ₀.1 ⟨0, by omega⟩
      rwa [show (⟨0, by omega⟩ : Fin t).castSucc = 0 from Fin.ext rfl,
        show (⟨0, by omega⟩ : Fin t).succ = ⟨1, by omega⟩ from Fin.ext rfl] at h
    have := (a ^ n).1.map_rel_iff.mpr h01
    rwa [hzpow_v, hzpow_v, add_zero] at this
  have hv_ne2 : ∀ n : ℤ, v n ≠ v (n + 2) := fun n ↦ by
    have h02 : v 0 ≠ v 2 := by
      rw [hv0, hv2]; exact hγ₀.2 0 ⟨2, by omega⟩ rfl
    have := (a ^ n).1.injective.ne h02
    rwa [hzpow_v, hzpow_v, add_zero] at this
  -- Step 2: Segment stabilizers `Stab lo hi` and their cardinalities.
  let seg (m : ℤ) (k : ℕ) : Fin (k + 1) → V := fun i ↦ v (m + i)
  have hseg : ∀ (m : ℤ) (k : ℕ), IsArcTuple Γ k (seg m k) := fun m k ↦
    ⟨fun i ↦ by
        simp only [seg, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact hv_adj (m + i),
      fun i j hij ↦ by
        simp only [seg]
        have : m + (j : ℤ) = (m + (i : ℤ)) + 2 := by omega
        rw [this]; exact hv_ne2 (m + i)⟩
  let Stab (lo hi : ℤ) : Subgroup G :=
    { carrier := {g | ∀ k : ℤ, lo ≤ k → k ≤ hi → g.1 (v k) = v k}
      one_mem' := fun _ _ _ ↦ rfl
      mul_mem' := fun {g₁ g₂} h₁ h₂ k hk1 hk2 ↦ by
        change g₁.1 (g₂.1 (v k)) = v k; rw [h₂ k hk1 hk2, h₁ k hk1 hk2]
      inv_mem' := fun {g} hg k hk1 hk2 ↦ by
        change g.1.symm (v k) = v k
        exact g.1.injective (by rw [g.1.apply_symm_apply, hg k hk1 hk2]) }
  have hStab_card : ∀ (m : ℤ) (k : ℕ), 1 ≤ k → k ≤ t →
      Nat.card (Stab m (m + k)) = 2 ^ (t - k) := fun m k hk1 hkt ↦ by
    let e : Stab m (m + k) ≃ {g : G // ∀ i : Fin (k + 1), g.1 (seg m k i) = seg m k i} :=
      Equiv.subtypeEquivRight fun g ↦
        ⟨fun hg i ↦ hg (m + i) (by omega) (by omega),
         fun hg j hj1 hj2 ↦ by
           have := hg ⟨(j - m).toNat, by omega⟩
           simpa only [seg, show m + ((j - m).toNat : ℤ) = j by omega] using this⟩
    rw [Nat.card_congr e]
    exact hcard k hk1 hkt (seg m k) (hseg m k)
  have hStab_bot : ∀ m : ℤ, Stab m (m + t) = ⊥ := fun m ↦ by
    have hc : Nat.card (Stab m (m + t)) = 1 := by
      rw [hStab_card m t (by omega) le_rfl, Nat.sub_self, pow_zero]
    exact (subgroup_eq_of_le_of_natCard_eq bot_le (by rw [hc, Nat.card_unique])).symm
  -- Step 3: Unique involutions `x m = a ^ m * x₀ * a ^ (-m)`.
  have hcard2 : Nat.card (Stab 0 (0 + (t - 1 : ℕ))) = 2 := by
    rw [hStab_card 0 (t - 1) (by omega) (by omega), show t - (t - 1) = 1 by omega, pow_one]
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_sq, _⟩ := exists_unique_involution_of_natCard_eq_two hcard2
  let x : ℤ → G := fun m ↦ a ^ m * x₀ * a ^ (-m)
  have hx_conj : ∀ k m : ℤ, a ^ k * x m * a ^ (-k) = x (k + m) := fun k m ↦ by
    dsimp only [x]
    rw [show a ^ k * (a ^ m * x₀ * a ^ (-m)) * a ^ (-k) =
      (a ^ k * a ^ m) * x₀ * (a ^ (-m) * a ^ (-k)) by group]
    rw [← zpow_add, ← zpow_add, show -m + -k = -(k + m) by ring]
  have hx_ne : ∀ m : ℤ, x m ≠ 1 := fun m h ↦ hx₀_ne <| by
    have := congrArg (fun g : G ↦ a ^ (-m) * g * a ^ m) h
    simpa [x, mul_assoc] using this
  have hx_sq : ∀ m : ℤ, x m * x m = 1 := fun m ↦ by
    dsimp only [x]
    calc a ^ m * x₀ * a ^ (-m) * (a ^ m * x₀ * a ^ (-m))
        = a ^ m * x₀ * (a ^ (-m) * a ^ m) * x₀ * a ^ (-m) := by simp only [mul_assoc]
      _ = a ^ m * (x₀ * x₀) * a ^ (-m) := by
          rw [zpow_neg, inv_mul_cancel, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hx₀_sq, mul_one, zpow_neg, mul_inv_cancel]
  have hx_fix : ∀ m k : ℤ, m ≤ k → k ≤ m + (t - 1 : ℕ) → (x m).1 (v k) = v k :=
    fun m k hk1 hk2 ↦ by
      change (a ^ m).1 (x₀.1 ((a ^ (-m)).1 (v k))) = v k
      rw [hzpow_v, hx₀_mem (-m + k) (by omega) (by omega), hzpow_v]
      congr 1; omega
  have hx_not_fix_right : ∀ m : ℤ, (x m).1 (v (m + t)) ≠ v (m + t) := fun m hfix ↦ hx_ne m <| by
    have hmem : x m ∈ Stab m (m + t) := fun k hk1 hk2 ↦ by
      by_cases hkt : k = m + t
      · exact hkt ▸ hfix
      · exact hx_fix m k hk1 (by omega)
    rw [hStab_bot m] at hmem
    exact Subgroup.mem_bot.mp hmem
  have hx_not_fix_left : ∀ m : ℤ, (x m).1 (v (m - 1)) ≠ v (m - 1) := fun m hfix ↦ hx_ne m <| by
    have hmem : x m ∈ Stab (m - 1) ((m - 1) + t) := fun k hk1 hk2 ↦ by
      by_cases hkm : k = m - 1
      · exact hkm ▸ hfix
      · exact hx_fix m k (by omega) (by omega)
    rw [hStab_bot (m - 1)] at hmem
    exact Subgroup.mem_bot.mp hmem
  -- Step 4: Subgroup generation `Stab m (m + k) = closure (x '' {j | m + k + 1 - t ≤ j ≤ m})`.
  have hStab_gen : ∀ (r : ℕ), r ≤ t - 1 → ∀ m : ℤ,
      Stab m (m + (t - r : ℕ)) =
        Subgroup.closure (x '' {j : ℤ | m + 1 - (r : ℤ) ≤ j ∧ j ≤ m}) := by
    intro r hr
    induction r with
    | zero =>
      intro m
      simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
      rw [hStab_bot m]
      have hemp : x '' {j : ℤ | m + 1 ≤ j ∧ j ≤ m} = ∅ := by
        ext g
        simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨j, ⟨h1, h2⟩, _⟩
        omega
      rw [hemp, Subgroup.closure_empty]
    | succ r ih =>
      intro m
      have hk1 : 1 ≤ t - (r + 1) := by omega
      have hle : Stab m (m + (t - r : ℕ)) ≤ Stab m (m + (t - (r + 1) : ℕ)) :=
        fun g hg j hj1 hj2 ↦ hg j hj1 (by omega)
      have hx_in : x (m - (r : ℤ)) ∈ Stab m (m + (t - (r + 1) : ℕ)) :=
        fun j hj1 hj2 ↦ hx_fix (m - r) j (by omega) (by omega)
      have hx_out : x (m - (r : ℤ)) ∉ Stab m (m + (t - r : ℕ)) := fun hmem ↦ by
        have hfix := hmem (m + (t - r : ℕ)) (by omega) le_rfl
        have hidx : (m - (r : ℤ)) + (t : ℤ) = m + ((t - r : ℕ) : ℤ) := by omega
        exact hx_not_fix_right (m - r) (hidx.symm ▸ hfix)
      have hcard_step : Nat.card (Stab m (m + (t - (r + 1) : ℕ))) =
          2 * Nat.card (Stab m (m + (t - r : ℕ))) := by
        rw [hStab_card m (t - (r + 1)) hk1 (by omega),
          hStab_card m (t - r) (by omega) (by omega)]
        rw [show t - (t - (r + 1)) = r + 1 by omega, show t - (t - r) = r by omega, pow_succ']
      have hsup := eq_sup_of_index_two hle hx_in hx_out hcard_step
      rw [ih (by omega) m, ← Subgroup.closure_union] at hsup
      rw [← hsup]
      congr 1
      ext g
      simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro (⟨j, ⟨h1, h2⟩, rfl⟩ | rfl)
        · exact ⟨j, ⟨by omega, h2⟩, rfl⟩
        · exact ⟨m - r, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
        by_cases hj : j = m - r
        · exact Or.inr (hj ▸ rfl)
        · exact Or.inl ⟨j, ⟨by omega, h2⟩, rfl⟩
  have hclosure_eq_Stab : ∀ i j : ℤ, i ≤ j → j - i ≤ (t : ℤ) - 2 →
      Subgroup.closure (x '' {l : ℤ | i ≤ l ∧ l ≤ j}) = Stab j (i + (t : ℤ) - 1) := by
    intro i j hij hji
    have hr : (j - i + 1).toNat ≤ t - 1 := by omega
    have hgen := hStab_gen (j - i + 1).toNat hr j
    have h1 : j + ((t - (j - i + 1).toNat : ℕ) : ℤ) = i + (t : ℤ) - 1 := by omega
    have h2 : j + 1 - ((j - i + 1).toNat : ℤ) = i := by omega
    rw [h1, h2] at hgen
    exact hgen.symm
  -- Step 5: Commutator inclusion `comm (x i) (x j) ∈ closure (x '' {l | i + 1 ≤ l ≤ j - 1})`.
  let comm : G → G → G := fun g h ↦ g * h * g * h
  have hcomm_conj : ∀ k i j : ℤ,
      a ^ k * comm (x i) (x j) * a ^ (-k) = comm (x (k + i)) (x (k + j)) := by
    intro k i j
    dsimp only [comm]
    rw [← hx_conj k i, ← hx_conj k j]
    group
  have hcomm_inv : ∀ i j : ℤ, comm (x i) (x j) = (comm (x j) (x i))⁻¹ := fun i j ↦
    eq_inv_of_mul_eq_one_left <| by
      dsimp only [comm]
      calc (x i * x j * x i * x j) * (x j * x i * x j * x i)
          = x i * x j * x i * (x j * x j) * x i * x j * x i := by simp only [mul_assoc]
        _ = x i * x j * (x i * x i) * x j * x i := by
            rw [hx_sq j, mul_one]; simp only [mul_assoc]
        _ = x i * (x j * x j) * x i := by
            rw [hx_sq i, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hx_sq j, mul_one, hx_sq i]
  have hcomm_eq_one_imp : ∀ i j : ℤ, comm (x i) (x j) = 1 → x i * x j = x j * x i :=
    fun i j hc ↦ by
      calc x i * x j = comm (x i) (x j) * (x j * x i) := by
            dsimp only [comm]
            calc x i * x j = x i * x j * (x i * (x j * x j) * x i) := by
                  rw [hx_sq j, mul_one, hx_sq i, mul_one]
              _ = (x i * x j * x i * x j) * (x j * x i) := by simp only [mul_assoc]
        _ = x j * x i := by rw [hc, one_mul]
  have hcomm_mem_Stab : ∀ i j : ℤ, i < j → j - i ≤ (t : ℤ) - 2 →
      comm (x i) (x j) ∈ Stab (j - 1) (i + t) := by
    intro i j hij hji k hk1 hk2
    by_cases hleft : k = j - 1
    · subst hleft
      have hxi_all : ∀ z : V, Γ.Adj (v j) z → (x i).1 z = z := fun z hz ↦
        fix_adj_of_fix_two_adj hreg (x i).1
          (by have := (hv_adj (j - 1)).symm; rwa [show j - 1 + 1 = j by ring] at this)
          (show Γ.Adj (v j) (v (j + 1)) from hv_adj j)
          (show v (j - 1) ≠ v (j + 1) by
            have := hv_ne2 (j - 1); rwa [show j - 1 + 2 = j + 1 by ring] at this)
          hz (hx_fix i j (by omega) (by omega))
          (hx_fix i (j - 1) (by omega) (by omega)) (hx_fix i (j + 1) (by omega) (by omega))
      have hadj_xj : Γ.Adj (v j) ((x j).1 (v (j - 1))) := by
        have h := (x j).1.map_rel_iff.mpr (hv_adj (j - 1)).symm
        rwa [show j - 1 + 1 = j by ring, hx_fix j j le_rfl (by omega)] at h
      have hfix1 : (x i).1 ((x j).1 (v (j - 1))) = (x j).1 (v (j - 1)) := hxi_all _ hadj_xj
      change (x i).1 ((x j).1 ((x i).1 ((x j).1 (v (j - 1))))) = v (j - 1)
      rw [hfix1]
      have hxj2 : (x j).1 ((x j).1 (v (j - 1))) = v (j - 1) := by
        change (x j * x j).1 (v (j - 1)) = v (j - 1); rw [hx_sq j]; rfl
      rw [hxj2, hx_fix i (j - 1) (by omega) (by omega)]
    · by_cases hright : k = i + t
      · subst hright
        have hxj_all : ∀ z : V, Γ.Adj (v (i + t - 1)) z → (x j).1 z = z := fun z hz ↦
          fix_adj_of_fix_two_adj hreg (x j).1
            (by have := (hv_adj (i + t - 2)).symm
                rwa [show i + t - 2 + 1 = i + t - 1 by ring] at this)
            (by have := hv_adj (i + t - 1)
                rwa [show i + t - 1 + 1 = i + t by ring] at this)
            (by have := hv_ne2 (i + t - 2)
                rwa [show i + t - 2 + 2 = i + t by ring] at this)
            hz (hx_fix j (i + t - 1) (by omega) (by omega))
            (hx_fix j (i + t - 2) (by omega) (by omega))
            (hx_fix j (i + t) (by omega) (by omega))
        have hadj_xi : Γ.Adj (v (i + t - 1)) ((x i).1 (v (i + t))) := by
          have h0 : Γ.Adj (v (i + t - 1)) (v (i + t)) := by
            have := hv_adj (i + t - 1); rwa [show i + t - 1 + 1 = i + t by ring] at this
          have h := (x i).1.map_rel_iff.mpr h0
          rwa [hx_fix i (i + t - 1) (by omega) (by omega)] at h
        change (x i).1 ((x j).1 ((x i).1 ((x j).1 (v (i + t))))) = v (i + t)
        rw [hx_fix j (i + t) (by omega) (by omega), hxj_all _ hadj_xi]
        change (x i * x i).1 (v (i + t)) = v (i + t); rw [hx_sq i]; rfl
      · change (x i).1 ((x j).1 ((x i).1 ((x j).1 (v k)))) = v k
        rw [hx_fix j k (by omega) (by omega), hx_fix i k (by omega) (by omega),
          hx_fix j k (by omega) (by omega), hx_fix i k (by omega) (by omega)]
  have hcomm_adj_one : ∀ i : ℤ, comm (x i) (x (i + 1)) = 1 := fun i ↦ by
    have hmem := hcomm_mem_Stab i (i + 1) (by omega) (by omega)
    rw [show i + 1 - 1 = i by ring, hStab_bot i] at hmem
    exact Subgroup.mem_bot.mp hmem
  have hcomm_mem_closure : ∀ i j : ℤ, i + 2 ≤ j → j - i ≤ (t : ℤ) - 2 →
      comm (x i) (x j) ∈ Subgroup.closure (x '' {l : ℤ | i + 1 ≤ l ∧ l ≤ j - 1}) :=
    fun i j hij hji ↦ by
      rw [hclosure_eq_Stab (i + 1) (j - 1) (by omega) (by omega),
        show i + 1 + (t : ℤ) - 1 = i + t by ring]
      exact hcomm_mem_Stab i j (by omega) hji
  -- Step 6: Vertex stabilizer = sup of two adjacent edge stabilizers, hence `∃ c ∈ [2, (t+1)/2]`.
  have hvert_sup : ∀ k : ℤ, Stab (k - 1) k ⊔ Stab k (k + 1) = MulAction.stabilizer G (v k) := by
    intro k
    have hle1 : Stab (k - 1) k ≤ MulAction.stabilizer G (v k) := fun g hg ↦ hg k (by omega) le_rfl
    have hle2 : Stab k (k + 1) ≤ MulAction.stabilizer G (v k) := fun g hg ↦ hg k le_rfl (by omega)
    have hne : Stab (k - 1) k ≠ Stab k (k + 1) := fun hEq ↦ by
      have hx_in : x k ∈ Stab k (k + 1) := fun j hj1 hj2 ↦ hx_fix k j hj1 (by omega)
      rw [← hEq] at hx_in
      exact hx_not_fix_left k (hx_in (k - 1) le_rfl (by omega))
    have hc1 : Nat.card (Stab (k - 1) k) = 2 ^ (t - 1) := by
      have := hStab_card (k - 1) 1 le_rfl (by omega)
      rwa [show k - 1 + (1 : ℕ) = k by omega] at this
    have hc2 : Nat.card (Stab k (k + 1)) = 2 ^ (t - 1) := by
      have := hStab_card k 1 le_rfl (by omega)
      simpa using this
    exact eq_sup_of_two_subgroups_index_three hle1 hle2 hne hc1 hc2 (hcard_v (v k))
  have hex_noncomm : ∃ d : ℕ, 1 ≤ d ∧ 2 * d ≤ t + 1 ∧ comm (x 0) (x d) ≠ 1 := by
    by_contra hall
    push Not at hall
    let m : ℤ := ((t - 2) / 2 : ℕ)
    have hcomm_m : ∀ j : ℤ, -1 ≤ j → j ≤ (t : ℤ) - 1 → x m * x j = x j * x m := by
      intro j hj1 hj2
      by_cases hjm : m = j
      · rw [hjm]
      · have hdist_pos : 1 ≤ (j - m).natAbs := by omega
        have hdist_le : 2 * (j - m).natAbs ≤ t + 1 := by omega
        have h0 := hall (j - m).natAbs hdist_pos hdist_le
        have hcomm_eq : comm (x m) (x j) = 1 := by
          by_cases hmj : m ≤ j
          · have h1 : a ^ m * comm (x 0) (x (j - m).natAbs) * a ^ (-m) = comm (x m) (x j) := by
              rw [hcomm_conj, add_zero, show m + ((j - m).natAbs : ℤ) = j by omega]
            rw [← h1, h0, mul_one, zpow_neg, mul_inv_cancel]
          · have h1 : a ^ j * comm (x 0) (x (j - m).natAbs) * a ^ (-j) = comm (x j) (x m) := by
              rw [hcomm_conj, add_zero, show j + ((j - m).natAbs : ℤ) = m by omega]
            have hjm1 : comm (x j) (x m) = 1 := by
              rw [← h1, h0, mul_one, zpow_neg, mul_inv_cancel]
            rw [hcomm_inv m j, hjm1, inv_one]
        exact hcomm_eq_one_imp m j hcomm_eq
    have hcomm_Stab : ∀ lo hi : ℤ, -1 ≤ lo → hi ≤ (t : ℤ) - 1 → lo ≤ hi → hi - lo ≤ (t : ℤ) - 2 →
        ∀ h ∈ Stab hi (lo + (t : ℤ) - 1), x m * h = h * x m := by
      intro lo hi hlo hhi hlohi hdiff h hh
      rw [← hclosure_eq_Stab lo hi hlohi hdiff] at hh
      refine Subgroup.closure_induction
        (p := fun h _ ↦ x m * h = h * x m)
        (fun y hy ↦ by rcases hy with ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact hcomm_m j (by omega) (by omega))
        (by simp)
        (fun a b _ _ ha hb ↦ by rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc])
        (fun a _ ha ↦ by
          calc x m * a⁻¹ = a⁻¹ * (a * x m) * a⁻¹ := by simp only [inv_mul_cancel_left]
            _ = a⁻¹ * (x m * a) * a⁻¹ := by rw [← ha]
            _ = a⁻¹ * x m := by simp only [mul_assoc, mul_inv_cancel, mul_one])
        hh
    have hc1 : ∀ h ∈ Stab ((t : ℤ) - 3) ((t : ℤ) - 2), x m * h = h * x m := by
      have := hcomm_Stab (-1) ((t : ℤ) - 3) le_rfl (by omega) (by omega) (by omega)
      rwa [show (-1 : ℤ) + (t : ℤ) - 1 = (t : ℤ) - 2 by ring] at this
    have hc2 : ∀ h ∈ Stab ((t : ℤ) - 2) ((t : ℤ) - 1), x m * h = h * x m := by
      have := hcomm_Stab 0 ((t : ℤ) - 2) (by omega) (by omega) (by omega) (by omega)
      rwa [show (0 : ℤ) + (t : ℤ) - 1 = (t : ℤ) - 1 by ring] at this
    have hc3 : ∀ h ∈ Stab ((t : ℤ) - 1) (t : ℤ), x m * h = h * x m := by
      have := hcomm_Stab 1 ((t : ℤ) - 1) (by omega) le_rfl (by omega) (by omega)
      rwa [show (1 : ℤ) + (t : ℤ) - 1 = (t : ℤ) by ring] at this
    have hcomm_sup : ∀ A B : Subgroup G, (∀ h ∈ A, x m * h = h * x m) →
        (∀ h ∈ B, x m * h = h * x m) → ∀ h ∈ A ⊔ B, x m * h = h * x m := fun A B hA hB h hh ↦ by
      let C : Subgroup G :=
        { carrier := {g | x m * g = g * x m}
          one_mem' := by simp
          mul_mem' := fun ha hb ↦ by
            change x m * (_ * _) = _ * _ * x m; rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
          inv_mem' := fun {a} ha ↦ by
            change x m * a⁻¹ = a⁻¹ * x m
            calc x m * a⁻¹ = a⁻¹ * (a * x m) * a⁻¹ := by simp only [inv_mul_cancel_left]
              _ = a⁻¹ * (x m * a) * a⁻¹ := by rw [← ha]
              _ = a⁻¹ * x m := by simp only [mul_assoc, mul_inv_cancel, mul_one] }
      exact (sup_le hA hB : A ⊔ B ≤ C) hh
    have hcv1 : ∀ h ∈ MulAction.stabilizer G (v ((t : ℤ) - 2)), x m * h = h * x m := by
      rw [← hvert_sup ((t : ℤ) - 2), show (t : ℤ) - 2 - 1 = (t : ℤ) - 3 by ring,
        show (t : ℤ) - 2 + 1 = (t : ℤ) - 1 by ring]
      exact hcomm_sup _ _ hc1 hc2
    have hcv2 : ∀ h ∈ MulAction.stabilizer G (v ((t : ℤ) - 1)), x m * h = h * x m := by
      rw [← hvert_sup ((t : ℤ) - 1), show (t : ℤ) - 1 - 1 = (t : ℤ) - 2 by ring,
        show (t : ℤ) - 1 + 1 = (t : ℤ) by ring]
      exact hcomm_sup _ _ hc2 hc3
    have hxm1 : x m = 1 := center_stabilizer_inter_eq_one hconn htrans1
      (by have := hv_adj ((t : ℤ) - 2); rwa [show (t : ℤ) - 2 + 1 = (t : ℤ) - 1 by ring] at this)
      (hx_fix m ((t : ℤ) - 2) (by omega) (by omega))
      (hx_fix m ((t : ℤ) - 1) (by omega) (by omega)) hcv1 hcv2
    exact hx_ne m hxm1
  classical
  let c : ℕ := Nat.find hex_noncomm
  have hc_spec := Nat.find_spec hex_noncomm
  have hc1 : 1 ≤ c := hc_spec.1
  have h2c : 2 * c ≤ t + 1 := hc_spec.2.1
  have hcomm_c_ne : comm (x 0) (x c) ≠ 1 := hc_spec.2.2
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc_eq1 : c = 1 := by omega
    rw [hc_eq1] at hcomm_c_ne
    exact hcomm_c_ne (by simpa using hcomm_adj_one 0)
  have hcomm_lt : ∀ i j : ℤ, (i - j).natAbs < c → x i * x j = x j * x i := by
    intro i j hij
    by_cases hEq : i = j
    · rw [hEq]
    · have hpos : 1 ≤ (i - j).natAbs := by omega
      have hle : 2 * (i - j).natAbs ≤ t + 1 := by omega
      have h0 : comm (x 0) (x (i - j).natAbs) = 1 := by
        by_contra hne
        exact Nat.find_min hex_noncomm hij ⟨hpos, hle, hne⟩
      have hcomm_ij : comm (x i) (x j) = 1 := by
        by_cases hle_ij : i ≤ j
        · have h1 : a ^ i * comm (x 0) (x (i - j).natAbs) * a ^ (-i) = comm (x i) (x j) := by
            rw [hcomm_conj, add_zero, show i + ((i - j).natAbs : ℤ) = j by omega]
          rw [← h1, h0, mul_one, zpow_neg, mul_inv_cancel]
        · have h1 : a ^ j * comm (x 0) (x (i - j).natAbs) * a ^ (-j) = comm (x j) (x i) := by
            rw [hcomm_conj, add_zero, show j + ((i - j).natAbs : ℤ) = i by omega]
          have hji : comm (x j) (x i) = 1 := by
            rw [← h1, h0, mul_one, zpow_neg, mul_inv_cancel]
          rw [hcomm_inv i j, hji, inv_one]
      exact hcomm_eq_one_imp i j hcomm_ij
  -- Step 7: Expand `comm (x 0) (x c)` in `closure (x '' {1, ..., c - 1})`.
  have hcomm_c_mem :
      comm (x 0) (x c) ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l < 1 + (c - 1 : ℕ)}) := by
    have h := hcomm_mem_closure 0 c (by omega) (by omega)
    convert h using 2
    ext g
    simp only [Set.mem_image]
    constructor <;> rintro ⟨l, ⟨h1, h2⟩, rfl⟩ <;> exact ⟨l, ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨e, he⟩ := mem_closure_eq_elemProd x 1 (c - 1) hx_sq
    (fun i j hi1 hi2 hj1 hj2 ↦ hcomm_lt i j (by omega)) hcomm_c_mem
  let S : Finset (Fin (c - 1)) := Finset.univ.filter (fun i ↦ e i = true)
  have hS : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hefalse : e = fun _ ↦ false := by
      ext i; cases hi : e i
      · rfl
      · exfalso
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hemp] at this; exact Finset.notMem_empty i this
    rw [hefalse, elemProd_false] at he
    exact hcomm_c_ne he
  let r₀ : Fin (c - 1) := S.min' hS
  let s₀ : Fin (c - 1) := S.max' hS
  have hr₀_true : e r₀ = true := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hs₀_true : e s₀ = true := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hr₀_min : ∀ i : Fin (c - 1), i < r₀ → e i = false := fun i hi ↦ by
    cases hei : e i
    · rfl
    · exfalso
      have hle : r₀ ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)
      exact not_lt.mpr hle hi
  have hs₀_max : ∀ i : Fin (c - 1), s₀ < i → e i = false := fun i hi ↦ by
    cases hei : e i
    · rfl
    · exfalso
      have hle : i ≤ s₀ := Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)
      exact not_lt.mpr hle hi
  have hr₀_le_s₀ : r₀ ≤ s₀ := Finset.min'_le S s₀ (Finset.max'_mem S hS)
  let r : ℕ := r₀.1 + 1
  let s : ℕ := s₀.1 + 1
  -- Step 8: Lemma A (`t - 1 ≤ r + c`) and Lemma B (`t - 1 ≤ 2 * c - s`).
  have hLemmaA : t - 1 ≤ r + c := by
    by_contra hlt
    have hk_le : (r + c : ℤ) ≤ (t : ℤ) - 2 := by omega
    let k : ℤ := (r + c : ℕ)
    have hvk_mem :
        comm (x 0) (x k) ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l ≤ k - 1}) :=
      hcomm_mem_closure 0 k (by omega) (by omega)
    have hvk_comm_xc : comm (x 0) (x k) * x c = x c * comm (x 0) (x k) := by
      refine Subgroup.closure_induction
        (p := fun v _ ↦ v * x c = x c * v)
        (fun y hy ↦ by
          rcases hy with ⟨l, ⟨hl1, hl2⟩, rfl⟩
          exact hcomm_lt l c (by omega))
        (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
        (fun a _ ha ↦ by
          calc a⁻¹ * x c = a⁻¹ * (x c * a) * a⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel, mul_one]
            _ = a⁻¹ * (a * x c) * a⁻¹ := by rw [← ha]
            _ = x c * a⁻¹ := by simp only [inv_mul_cancel_left])
        hvk_mem
    have hxk_comm_xc : x k * x c = x c * x k := hcomm_lt k c (by omega)
    have hconj_eq : x k * comm (x 0) (x c) * x k = comm (x 0) (x c) :=
      involution_conj_comm_eq (hx_sq 0) (hx_sq k) hxk_comm_xc hvk_comm_xc
    obtain ⟨w, hw, hwcomm⟩ := elemProd_eq_first_mul x 1 (c - 1) e r₀ hr₀_true hr₀_min
    have hxk_w : x k * w = w * x k := hwcomm (x k) fun j hj ↦ hcomm_lt k (1 + j) (by omega)
    have hr_idx : (1 : ℤ) + (r₀ : ℤ) = (r : ℤ) := by dsimp only [r]; omega
    rw [hr_idx] at hw
    have hcomm_rk : comm (x r) (x k) = 1 := by
      have h1 : x r * w = x r * comm (x r) (x k) * w := by
        calc x r * w = comm (x 0) (x c) := hw.symm.trans he.symm
          _ = x k * comm (x 0) (x c) * x k := hconj_eq.symm
          _ = x k * (x r * w) * x k := by rw [he, hw]
          _ = (x k * x r * x k) * (x k * w * x k) := by
            calc x k * (x r * w) * x k = x k * x r * (x k * x k) * w * x k := by
                  rw [hx_sq k, mul_one]; simp only [mul_assoc]
              _ = (x k * x r * x k) * (x k * w * x k) := by simp only [mul_assoc]
          _ = (x r * comm (x r) (x k)) * w := by
            rw [hxk_w, mul_assoc w, hx_sq k, mul_one]
            congr 1; dsimp only [comm]
            calc x k * x r * x k = (x r * x r) * (x k * x r * x k) := by rw [hx_sq r, one_mul]
              _ = x r * (x r * x k * x r * x k) := by simp only [mul_assoc]
      have h2 := mul_right_cancel h1
      exact mul_left_cancel (h2.symm.trans (mul_one (x r)).symm)
    have hne_rk : comm (x r) (x k) ≠ 1 := by
      have h1 : a ^ (r : ℤ) * comm (x 0) (x c) * a ^ (-(r : ℤ)) = comm (x r) (x k) := by
        rw [hcomm_conj, add_zero, show (r : ℤ) + (c : ℤ) = k by dsimp only [k]; omega]
      intro h0; rw [h0] at h1
      have h2 := congrArg (fun g : G ↦ a ^ (-(r : ℤ)) * g * a ^ (r : ℤ)) h1
      exact hcomm_c_ne (by simpa [mul_assoc] using h2)
    exact hne_rk hcomm_rk
  have hLemmaB : t - 1 ≤ 2 * c - s := by
    by_contra hlt
    let k : ℤ := (2 * c - s : ℕ)
    let p_idx : ℤ := (c - s : ℕ)
    have hk_le : k ≤ (t : ℤ) - 2 := by omega
    have hvk_mem :
        comm (x 0) (x k) ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l ≤ k - 1}) :=
      hcomm_mem_closure 0 k (by omega) (by omega)
    have hvk_comm_p : comm (x 0) (x k) * x p_idx = x p_idx * comm (x 0) (x k) := by
      refine Subgroup.closure_induction
        (p := fun v _ ↦ v * x p_idx = x p_idx * v)
        (fun y hy ↦ by
          rcases hy with ⟨l, ⟨hl1, hl2⟩, rfl⟩
          exact hcomm_lt l p_idx (by omega))
        (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
        (fun a _ ha ↦ by
          calc a⁻¹ * x p_idx = a⁻¹ * (x p_idx * a) * a⁻¹ := by
                simp only [mul_assoc, mul_inv_cancel, mul_one]
            _ = a⁻¹ * (a * x p_idx) * a⁻¹ := by rw [← ha]
            _ = x p_idx * a⁻¹ := by simp only [inv_mul_cancel_left])
        hvk_mem
    have hvk_rev : comm (x k) (x 0) * x p_idx = x p_idx * comm (x k) (x 0) := by
      rw [hcomm_inv k 0]
      calc (comm (x 0) (x k))⁻¹ * x p_idx
          = (comm (x 0) (x k))⁻¹ * (x p_idx * comm (x 0) (x k)) * (comm (x 0) (x k))⁻¹ := by
            simp only [mul_assoc, mul_inv_cancel, mul_one]
        _ = (comm (x 0) (x k))⁻¹ * (comm (x 0) (x k) * x p_idx) * (comm (x 0) (x k))⁻¹ := by
            rw [← hvk_comm_p]
        _ = x p_idx * (comm (x 0) (x k))⁻¹ := by simp only [inv_mul_cancel_left]
    have hx0_comm_p : x 0 * x p_idx = x p_idx * x 0 := hcomm_lt 0 p_idx (by omega)
    have hconj_eq_rev : x 0 * comm (x k) (x p_idx) * x 0 = comm (x k) (x p_idx) :=
      involution_conj_comm_eq (hx_sq k) (hx_sq 0) hx0_comm_p hvk_rev
    have hshift : comm (x p_idx) (x k) = elemProd x (p_idx + 1) (c - 1) e := by
      have h1 : a ^ p_idx * comm (x 0) (x c) * a ^ (-p_idx) = comm (x p_idx) (x k) := by
        rw [hcomm_conj, add_zero, show p_idx + (c : ℤ) = k by dsimp only [p_idx, k]; omega]
      rw [← h1, he, zpow_neg, elemProd_conj_eq x 1 (c - 1) e (a ^ p_idx) p_idx (fun j ↦ by
        rw [← zpow_neg]; exact hx_conj p_idx j)]
    have hcomm_pk_sq : comm (x p_idx) (x k) * comm (x p_idx) (x k) = 1 := by
      rw [hshift, elemProd_mul x (p_idx + 1) (c - 1) hx_sq
        (fun i j hi1 hi2 hj1 hj2 ↦ hcomm_lt i j (by omega))]
      have hxor : (fun i : Fin (c - 1) ↦ xor (e i) (e i)) = fun _ ↦ false := by
        ext i; cases e i <;> rfl
      rw [hxor, elemProd_false]
    have hcomm_pk_symm : comm (x k) (x p_idx) = comm (x p_idx) (x k) := by
      rw [hcomm_inv k p_idx, ← eq_inv_of_mul_eq_one_left hcomm_pk_sq]
    rw [hcomm_pk_symm] at hconj_eq_rev
    obtain ⟨w, hw, hwcomm⟩ := elemProd_eq_mul_last x (p_idx + 1) (c - 1) e s₀ hs₀_true hs₀_max
    have hx0_w : x 0 * w = w * x 0 :=
      hwcomm (x 0) fun j hj ↦ hcomm_lt 0 (p_idx + 1 + j) (by omega)
    have hs_idx : p_idx + 1 + (s₀ : ℤ) = (c : ℤ) := by dsimp only [p_idx, s]; omega
    rw [hs_idx] at hw
    have h1 : w * x c = w * comm (x 0) (x c) * x c := by
      calc w * x c = comm (x p_idx) (x k) := hw.symm.trans hshift.symm
        _ = x 0 * comm (x p_idx) (x k) * x 0 := hconj_eq_rev.symm
        _ = x 0 * (w * x c) * x 0 := by rw [hshift, hw]
        _ = (x 0 * w * x 0) * (x 0 * x c * x 0) := by
          calc x 0 * (w * x c) * x 0 = x 0 * w * (x 0 * x 0) * x c * x 0 := by
                rw [hx_sq 0, mul_one]; simp only [mul_assoc]
            _ = (x 0 * w * x 0) * (x 0 * x c * x 0) := by simp only [mul_assoc]
        _ = w * comm (x 0) (x c) * x c := by
          rw [hx0_w, mul_assoc w, hx_sq 0, mul_one, mul_assoc w]
          congr 1; dsimp only [comm]
          rw [mul_assoc (x 0 * x c * x 0), hx_sq c, mul_one]
    have h2 := mul_right_cancel h1
    exact hcomm_c_ne (mul_left_cancel (h2.symm.trans (mul_one w).symm))
  -- Step 9: Arithmetic pins t = 7, c = 4, r = s = 2, so comm (x k) (x (k + 4)) = x (k + 2).
  have ht7 : t = 7 := by omega
  have hc4 : c = 4 := by omega
  have hr2 : r = 2 := by omega
  have hs2 : s = 2 := by omega
  have hcomm_04 : comm (x 0) (x 4) = x 2 := by
    have he_eq : ∀ i : Fin (c - 1), e i = decide (i = r₀) := fun i ↦ by
      by_cases hi : i = r₀
      · subst hi; simp [hr₀_true]
      · simp only [hi, decide_false]
        by_cases hlt : i < r₀
        · exact hr₀_min i hlt
        · have hgt : s₀ < i := by
            have hr0val : r₀.1 = 1 := by omega
            have hs0val : s₀.1 = 1 := by omega
            exact Fin.lt_def.mpr (by omega)
          exact hs₀_max i hgt
    have he' : comm (x 0) (x c) = x (1 + r₀) := by
      rw [he, show e = fun i ↦ decide (i = r₀) from funext he_eq, elemProd_single]
    have h1r : (1 : ℤ) + (r₀ : ℤ) = 2 := by omega
    rw [h1r] at he'
    rw [hc4] at he'
    exact he'
  have hcomm_shift4 : ∀ k : ℤ, comm (x k) (x (k + 4)) = x (k + 2) := fun k ↦ by
    have h1 := hcomm_conj k 0 4
    rw [add_zero, hcomm_04, hx_conj] at h1
    exact h1.symm
  -- Step 10: Kill `t = 7` via `y = x 5 * x (-1)` and `g = y * x 4 * y⁻¹`.
  have hcomm_le3 : ∀ i j : ℤ, (i - j).natAbs ≤ 3 → x i * x j = x j * x i :=
    fun i j hij ↦ hcomm_lt i j (by omega)
  obtain ⟨z₁, z₂, hz₁, hz₂, h1p, h2p, h12⟩ := exists_two_adj_ne hreg (hv_adj 4).symm
  have hv6_eq : v 6 = z₁ ∨ v 6 = z₂ :=
    eq_or_eq_of_adj_ne hreg (hv_adj 4).symm hz₁ hz₂ h1p h2p h12 (hv_adj 5) (hv_ne2 4).symm
  let w5 : V := if v 6 = z₁ then z₂ else z₁
  have hw5_adj : Γ.Adj (v 5) w5 := by dsimp only [w5]; split_ifs <;> assumption
  have hw5_ne4 : w5 ≠ v 4 := by dsimp only [w5]; split_ifs <;> assumption
  have hw5_ne6 : w5 ≠ v 6 := by
    dsimp only [w5]; rcases hv6_eq with h | h <;> simp [h, h12, h12.symm]
  have hxm1_v6 : (x (-1)).1 (v 6) = w5 := by
    have hnot : (x (-1)).1 (v 6) ≠ v 6 := by
      have := hx_not_fix_right (-1); rwa [show (-1 : ℤ) + (t : ℤ) = 6 by omega] at this
    exact map_eq_third_of_ne hreg (x (-1)).1 (hv_adj 4).symm (hv_adj 5) hw5_adj
      (hv_ne2 4).symm hw5_ne4 hw5_ne6.symm
      (hx_fix (-1) 5 (by omega) (by omega)) (hx_fix (-1) 4 (by omega) (by omega)) hnot
  have hx5_w5 : (x 5).1 w5 = v 4 := by
    have hnot : (x 5).1 (v 4) ≠ v 4 := hx_not_fix_left 5
    have hx5_v4 : (x 5).1 (v 4) = w5 :=
      map_eq_third_of_ne hreg (x 5).1 (hv_adj 5) (hv_adj 4).symm hw5_adj
        (hv_ne2 4) hw5_ne6 hw5_ne4.symm
        (hx_fix 5 5 le_rfl (by omega)) (hx_fix 5 6 (by omega) (by omega)) hnot
    calc (x 5).1 w5 = (x 5 * x 5).1 (v 4) := by rw [← hx5_v4]; rfl
      _ = v 4 := by rw [hx_sq 5]; rfl
  let y : G := x 5 * x (-1)
  have hy_v5 : y.1 (v 5) = v 5 := by
    change (x 5).1 ((x (-1)).1 (v 5)) = v 5
    rw [hx_fix (-1) 5 (by omega) (by omega), hx_fix 5 5 le_rfl (by omega)]
  have hy_v6 : y.1 (v 6) = v 4 := by
    change (x 5).1 ((x (-1)).1 (v 6)) = v 4
    rw [hxm1_v6, hx5_w5]
  have hmul_app : ∀ (p q : G) (z : V), (p * q).1 z = p.1 (q.1 z) := fun _ _ _ ↦ rfl
  have hinv_app : ∀ (p : G) (z : V), (p⁻¹).1 z = p.1.symm z := fun _ _ ↦ rfl
  let g : G := y * x 4 * y⁻¹
  have hg_def : g = y * x 4 * y⁻¹ := rfl
  have hg_v3 : g.1 (v 3) = v 3 := by
    have hg_fix : ∀ z : V, (x 4).1 z = z → g.1 (y.1 z) = y.1 z := fun z hz ↦ by
      rw [hg_def, hmul_app, hmul_app, hinv_app, y.1.symm_apply_apply, hz]
    have hg_v4 : g.1 (v 4) = v 4 := by
      rw [← hy_v6]; exact hg_fix (v 6) (hx_fix 4 6 (by omega) (by omega))
    have hg_v5 : g.1 (v 5) = v 5 := by
      rw [← hy_v5]; exact hg_fix (v 5) (hx_fix 4 5 (by omega) (by omega))
    have hg_yv7 : g.1 (y.1 (v 7)) = y.1 (v 7) := hg_fix (v 7) (hx_fix 4 7 (by omega) (by omega))
    have hv45 : Γ.Adj (v 4) (v 5) := by
      have := hv_adj 4; rwa [show (4 : ℤ) + 1 = 5 by ring] at this
    have hv43 : Γ.Adj (v 4) (v 3) := by
      have := (hv_adj 3).symm; rwa [show (3 : ℤ) + 1 = 4 by ring] at this
    have hy7_adj : Γ.Adj (v 4) (y.1 (v 7)) := by
      rw [← hy_v6]; exact y.1.map_rel_iff.mpr (hv_adj 6)
    have hy7_ne : v 5 ≠ y.1 (v 7) := by
      rw [← hy_v5]; exact y.1.injective.ne (hv_ne2 5)
    exact fix_adj_of_fix_two_adj hreg g.1 hv45 hy7_adj hy7_ne hv43 hg_v4 hg_v5 hg_yv7
  -- Algebraic computation of `g`: `u = comm (x (-1)) (x 4) ∈ closure (x '' {1, 2, 3})`,
  -- so `x 5 * u * x 5 ∈ closure (x '' {1, 2, 3})` fixes `v 3`, forcing `x 4` to fix `v 3`.
  let u : G := comm (x (-1)) (x 4)
  have hu_mem : u ∈ Subgroup.closure (x '' {l : ℤ | (0 : ℤ) ≤ l ∧ l < 0 + (4 : ℕ)}) := by
    have h := hcomm_mem_closure (-1) 4 (by omega) (by omega)
    convert h using 2
    ext z
    simp only [Set.mem_image]
    constructor <;> rintro ⟨l, ⟨h1, h2⟩, rfl⟩ <;> exact ⟨l, ⟨by omega, by omega⟩, rfl⟩
  obtain ⟨eu, heu⟩ := mem_closure_eq_elemProd x 0 4 hx_sq
    (fun i j hi1 hi2 hj1 hj2 ↦ hcomm_le3 i j (by omega)) hu_mem
  let u' : G := elemProd x 1 3 (fun i ↦ eu i.succ)
  have hu_split : u = (if eu 0 then x 0 else 1) * u' := by
    rw [heu]
    change elemProd x 0 (3 + 1) eu = (if eu 0 then x 0 else 1) * elemProd x 1 3 (fun i ↦ eu i.succ)
    rw [elemProd, zero_add]
  have hu'_comm0 : x 0 * u' = u' * x 0 :=
    elemProd_comm_left x 1 3 (fun i ↦ eu i.succ) fun i _ ↦ hcomm_le3 0 (1 + i) (by omega)
  have hu'_comm4 : x 4 * u' = u' * x 4 :=
    elemProd_comm_left x 1 3 (fun i ↦ eu i.succ) fun i _ ↦ hcomm_le3 4 (1 + i) (by omega)
  have hu'_sq : u' * u' = 1 := by
    dsimp only [u']
    rw [elemProd_mul x 1 3 hx_sq (fun i j hi1 hi2 hj1 hj2 ↦ hcomm_le3 i j (by omega))]
    have hxor : (fun i : Fin 3 ↦ xor (eu i.succ) (eu i.succ)) = fun _ ↦ false := by
      ext i; cases eu i.succ <;> rfl
    rw [hxor, elemProd_false]
  have hxm1_x4 : x (-1) * x 4 * x (-1) = u * x 4 := by
    dsimp only [u, comm]; rw [mul_assoc (x (-1) * x 4 * x (-1)), hx_sq 4, mul_one]
  have hu4_sq : (u * x 4) * (u * x 4) = 1 := by
    rw [← hxm1_x4]
    calc (x (-1) * x 4 * x (-1)) * (x (-1) * x 4 * x (-1))
        = x (-1) * x 4 * (x (-1) * x (-1)) * x 4 * x (-1) := by simp only [mul_assoc]
      _ = x (-1) * (x 4 * x 4) * x (-1) := by rw [hx_sq (-1), mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hx_sq 4, mul_one, hx_sq (-1)]
  have heu0 : eu 0 = false := by
    cases h0 : eu 0
    · rfl
    · exfalso
      simp only [hu_split, h0, ↓reduceIte] at hu4_sq
      have hx04_sq : comm (x 0) (x 4) = 1 := by
        dsimp only [comm]
        calc x 0 * x 4 * x 0 * x 4
            = (x 0 * x 4 * x 0 * x 4) * (u' * u') := by rw [hu'_sq, mul_one]
          _ = x 0 * (x 4 * u') * x 0 * (x 4 * u') := by
            calc x 0 * x 4 * x 0 * x 4 * (u' * u')
                = x 0 * x 4 * (x 0 * (x 4 * u')) * u' := by simp only [mul_assoc]
              _ = x 0 * x 4 * (x 0 * (u' * x 4)) * u' := by rw [hu'_comm4]
              _ = x 0 * x 4 * ((x 0 * u') * x 4) * u' := by simp only [mul_assoc]
              _ = x 0 * x 4 * ((u' * x 0) * x 4) * u' := by rw [hu'_comm0]
              _ = x 0 * (x 4 * u') * x 0 * (x 4 * u') := by simp only [mul_assoc]
          _ = (x 0 * u' * x 4) * (x 0 * u' * x 4) := by
            rw [hu'_comm4]; simp only [mul_assoc]
          _ = 1 := hu4_sq
      rw [hcomm_04] at hx04_sq
      exact hx_ne 2 hx04_sq
  have hu_eq_u' : u = u' := by rw [hu_split, heu0]; simp
  have hx5_u'_fix3 : (x 5 * u' * x 5).1 (v 3) = v 3 := by
    have hmem : u' ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l ≤ 3}) := by
      dsimp only [u', elemProd]
      refine Subgroup.mul_mem _ ?_
        (Subgroup.mul_mem _ ?_ (Subgroup.mul_mem _ ?_ (Subgroup.one_mem _)))
      · split_ifs
        · exact Subgroup.subset_closure ⟨1, ⟨by omega, by omega⟩, rfl⟩
        · exact Subgroup.one_mem _
      · split_ifs
        · exact Subgroup.subset_closure ⟨1 + 1, ⟨by omega, by omega⟩, rfl⟩
        · exact Subgroup.one_mem _
      · split_ifs
        · exact Subgroup.subset_closure ⟨1 + 1 + 1, ⟨by omega, by omega⟩, rfl⟩
        · exact Subgroup.one_mem _
    have hconj_mem :
        x 5 * u' * x 5 ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l ≤ 3}) := by
      refine Subgroup.closure_induction
        (p := fun h _ ↦
          x 5 * h * x 5 ∈ Subgroup.closure (x '' {l : ℤ | (1 : ℤ) ≤ l ∧ l ≤ 3}))
        (fun z hz ↦ by
          rcases hz with ⟨l, ⟨hl1, hl2⟩, rfl⟩
          have hl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
          rcases hl with rfl | rfl | rfl
          · have h51 : x 5 * x 1 * x 5 = x 1 * x 3 := by
              have hc15 := hcomm_shift4 1
              rw [show (1 : ℤ) + 4 = 5 by ring, show (1 : ℤ) + 2 = 3 by ring] at hc15
              calc x 5 * x 1 * x 5 = (x 1 * x 1) * (x 5 * x 1 * x 5) := by rw [hx_sq 1, one_mul]
                _ = x 1 * comm (x 1) (x 5) := by dsimp only [comm]; simp only [mul_assoc]
                _ = x 1 * x 3 := by rw [hc15]
            rw [h51]
            exact Subgroup.mul_mem _
              (Subgroup.subset_closure ⟨1, ⟨by omega, by omega⟩, rfl⟩)
              (Subgroup.subset_closure ⟨3, ⟨by omega, by omega⟩, rfl⟩)
          · have h52 : x 5 * x 2 * x 5 = x 2 := by
              rw [hcomm_le3 5 2 (by omega), mul_assoc, hx_sq 5, mul_one]
            rw [h52]; exact Subgroup.subset_closure ⟨2, ⟨by omega, by omega⟩, rfl⟩
          · have h53 : x 5 * x 3 * x 5 = x 3 := by
              rw [hcomm_le3 5 3 (by omega), mul_assoc, hx_sq 5, mul_one]
            rw [h53]; exact Subgroup.subset_closure ⟨3, ⟨by omega, by omega⟩, rfl⟩)
        (by rw [mul_one, hx_sq 5]; exact Subgroup.one_mem _)
        (fun a b _ _ ha hb ↦ by
          have hmul : x 5 * (a * b) * x 5 = (x 5 * a * x 5) * (x 5 * b * x 5) := by
            calc x 5 * (a * b) * x 5 = x 5 * a * (x 5 * x 5) * b * x 5 := by
                  rw [hx_sq 5, mul_one]; simp only [mul_assoc]
              _ = (x 5 * a * x 5) * (x 5 * b * x 5) := by simp only [mul_assoc]
          rw [hmul]; exact Subgroup.mul_mem _ ha hb)
        (fun a _ ha ↦ by
          have hinv : x 5 * a⁻¹ * x 5 = (x 5 * a * x 5)⁻¹ :=
            eq_inv_of_mul_eq_one_left <| by
              calc (x 5 * a⁻¹ * x 5) * (x 5 * a * x 5)
                  = x 5 * a⁻¹ * (x 5 * x 5) * a * x 5 := by simp only [mul_assoc]
                _ = x 5 * (a⁻¹ * a) * x 5 := by rw [hx_sq 5, mul_one]; simp only [mul_assoc]
                _ = 1 := by rw [inv_mul_cancel, mul_one, hx_sq 5]
          rw [hinv]; exact Subgroup.inv_mem _ ha)
        hmem
    refine Subgroup.closure_induction
      (p := fun h _ ↦ h.1 (v 3) = v 3)
      (fun z hz ↦ by
        rcases hz with ⟨l, ⟨hl1, hl2⟩, rfl⟩
        exact hx_fix l 3 (by omega) (by omega))
      rfl
      (fun a b _ _ ha hb ↦ by rw [hmul_app, hb, ha])
      (fun a _ ha ↦ by
        rw [hinv_app]
        exact a.1.injective (by rw [a.1.apply_symm_apply, ha]))
      hconj_mem
  have hg_eq : g = (x 5 * u' * x 5) * x 4 := by
    have hyinv : y⁻¹ = x (-1) * x 5 :=
      (eq_inv_of_mul_eq_one_left <| by
        dsimp only [y]
        calc (x (-1) * x 5) * (x 5 * x (-1))
            = x (-1) * (x 5 * x 5) * x (-1) := by simp only [mul_assoc]
          _ = 1 := by rw [hx_sq 5, mul_one, hx_sq (-1)]).symm
    calc g = x 5 * (x (-1) * x 4 * x (-1)) * x 5 := by
          rw [hg_def, hyinv]; dsimp only [y]; simp only [mul_assoc]
      _ = x 5 * (u' * x 4) * x 5 := by rw [hxm1_x4, hu_eq_u']
      _ = x 5 * u' * (x 4 * x 5) := by simp only [mul_assoc]
      _ = x 5 * u' * (x 5 * x 4) := by rw [hcomm_le3 4 5 (by omega)]
      _ = (x 5 * u' * x 5) * x 4 := by simp only [mul_assoc]
  rw [hg_eq, hmul_app] at hg_v3
  have hx4_v3 : (x 4).1 (v 3) = v 3 :=
    (x 5 * u' * x 5).1.injective (hg_v3.trans hx5_u'_fix3.symm)
  exact hx_not_fix_left 4 hx4_v3

end TutteCubic

end SimpleGraph
