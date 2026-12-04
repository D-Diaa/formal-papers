module

public import PaperLib.Topology.SurfaceMappingClass.BrickGraph

import Mathlib.Analysis.Convex.Segment

/-!
# Brick-Wall Separation on the Unit Square

Combinatorial brick-wall separation theorem on `[0, 1] × [0, 1] ⊆ ℂ`:

- `TopologicalSpace.exists_simple_path_unitSquare_disjoint`: given compact sets
  `B, T, K ⊆ [0, 1]²` separating bottom from top inside the unit square, constructs an injective
  piecewise-linear path from `(0, yL)` to `(1, yR)` through `(0, 1)²` avoiding `B ∪ T ∪ K`.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Combinatorial Helpers -/

lemma bool_four_deg_zero_or_two (a b c d : Bool) (h : a = b ∨ c = d) :
    (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) +
    (if a ≠ b then 1 else 0) + (if c ≠ d then 1 else 0) = 0 ∨
    (if a ≠ c then 1 else 0) + (if b ≠ d then 1 else 0) +
    (if a ≠ b then 1 else 0) + (if c ≠ d then 1 else 0) = 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma card_filter_insert_of_notMem {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] {x : α} {s : Finset α} (hx : x ∉ s) :
    ((insert x s).filter P).card = (if P x then 1 else 0) + (s.filter P).card := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hx (Finset.mem_filter.mp hm).1)]; omega
  · omega

lemma card_filter_four_distinct {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (({a, b, c, d} : Finset α).filter P).card =
      (if P a then 1 else 0) + (if P b then 1 else 0) +
      (if P c then 1 else 0) + (if P d then 1 else 0) := by
  have ha : a ∉ ({b, c, d} : Finset α) := by simp [hab, hac, had]
  have hb : b ∉ ({c, d} : Finset α) := by simp [hbc, hbd]
  have hc : c ∉ ({d} : Finset α) := by simp [hcd]
  rw [card_filter_insert_of_notMem P ha, card_filter_insert_of_notMem P hb,
    card_filter_insert_of_notMem P hc]
  have hd : (({d} : Finset α).filter P).card = if P d then 1 else 0 := by
    rw [Finset.filter_singleton]; split_ifs <;> simp
  rw [hd]; omega

lemma card_flips_mod_two (m : ℕ) (b : ℕ → Bool) :
    ((Finset.range m).filter (fun r ↦ b r ≠ b (r + 1))).card % 2 =
      if b 0 = b m then 0 else 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : m ∉ (Finset.range m).filter (fun r ↦ b r ≠ b (r + 1)) := by simp
    cases h0 : b 0 <;> cases hm : b m <;> cases h1 : b (m + 1) <;>
      simp_all [Finset.card_insert_of_notMem hnot, Nat.add_mod]

/-! ### 2. Unit-Square Brick-Wall Separation -/

section UnitSquareBrickWall

private def sqCell (N M : ℕ) (j : Fin (2 * N)) (r : Fin (2 * M)) : Set ℂ :=
  {z : ℂ | z.re ∈ Icc ((j.val : ℝ) / (2 * N)) (((j.val : ℝ) + 1) / (2 * N)) ∧
           z.im ∈ Icc ((r.val : ℝ) / (2 * M)) (((r.val : ℝ) + 1) / (2 * M))}

private def sqBrickId (j r : ℕ) : ℕ :=
  if r % 2 = 0 then j / 2 else (j + 1) / 2

private lemma sqBrickId_interior_eq (k r : ℕ) (hk : 0 < k) (hr : 0 < r) :
    sqBrickId (k - 1) (r - 1) = sqBrickId k (r - 1) ∨ sqBrickId (k - 1) r = sqBrickId k r := by
  unfold sqBrickId
  by_cases hre : r % 2 = 0
  · have hr1 : (r - 1) % 2 ≠ 0 := by omega
    by_cases hke : k % 2 = 0
    · left; simp only [hr1, ↓reduceIte]; omega
    · right; simp only [hre, ↓reduceIte]; omega
  · have hr1 : (r - 1) % 2 = 0 := by omega
    by_cases hke : k % 2 = 0
    · right; simp only [hre, ↓reduceIte]; omega
    · left; simp only [hr1, ↓reduceIte]; omega

private def sqBrick (N M : ℕ) (j : Fin (2 * N)) (r : Fin (2 * M)) : Set ℂ :=
  ⋃ (j' : Fin (2 * N)) (_ : sqBrickId j'.val r.val = sqBrickId j.val r.val), sqCell N M j' r

private lemma sqCell_subset_sqBrick (N M : ℕ) (j : Fin (2 * N)) (r : Fin (2 * M)) :
    sqCell N M j r ⊆ sqBrick N M j r :=
  Set.subset_iUnion₂ (s := fun j' _ ↦ sqCell N M j' r) j rfl

private lemma dist_le_of_mem_sqBrick {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {j : Fin (2 * N)} {r : Fin (2 * M)} {z w : ℂ}
    (hz : z ∈ sqBrick N M j r) (hw : w ∈ sqBrick N M j r) :
    dist z w ≤ 1 / (N : ℝ) + 1 / (2 * M : ℝ) := by
  simp only [sqBrick, mem_iUnion] at hz hw
  obtain ⟨j₁, hj₁, hz₁⟩ := hz
  obtain ⟨j₂, hj₂, hw₂⟩ := hw
  have hj_diff : j₁.val ≤ j₂.val + 1 ∧ j₂.val ≤ j₁.val + 1 := by
    have heq : sqBrickId j₁.val r.val = sqBrickId j₂.val r.val := hj₁.trans hj₂.symm
    unfold sqBrickId at heq
    split_ifs at heq <;> omega
  have hNpos : (0 : ℝ) < 2 * N := by positivity
  have hMpos : (0 : ℝ) < 2 * M := by positivity
  have hre : |z.re - w.re| ≤ 1 / (N : ℝ) := by
    have hz1 := hz₁.1.1; have hz2 := hz₁.1.2
    have hw1 := hw₂.1.1; have hw2 := hw₂.1.2
    have h1 : (j₁.val : ℝ) ≤ (j₂.val : ℝ) + 1 := by exact_mod_cast hj_diff.1
    have h2 : (j₂.val : ℝ) ≤ (j₁.val : ℝ) + 1 := by exact_mod_cast hj_diff.2
    rw [abs_le]
    constructor
    · calc -(1 / (N : ℝ)) = (-2 : ℝ) / (2 * N) := by field_simp
        _ ≤ ((j₁.val : ℝ) - ((j₂.val : ℝ) + 1)) / (2 * N) :=
            div_le_div_of_nonneg_right (by linarith) hNpos.le
        _ = (j₁.val : ℝ) / (2 * N) - ((j₂.val : ℝ) + 1) / (2 * N) := sub_div _ _ _
        _ ≤ z.re - w.re := by linarith
    · calc z.re - w.re ≤ ((j₁.val : ℝ) + 1) / (2 * N) - (j₂.val : ℝ) / (2 * N) := by linarith
        _ = ((j₁.val : ℝ) + 1 - (j₂.val : ℝ)) / (2 * N) := (sub_div _ _ _).symm
        _ ≤ (2 : ℝ) / (2 * N) := div_le_div_of_nonneg_right (by linarith) hNpos.le
        _ = 1 / (N : ℝ) := by field_simp
  have him : |z.im - w.im| ≤ 1 / (2 * M : ℝ) := by
    have hz1 := hz₁.2.1; have hz2 := hz₁.2.2
    have hw1 := hw₂.2.1; have hw2 := hw₂.2.2
    rw [abs_le]
    constructor
    · calc -(1 / (2 * M : ℝ)) = ((r.val : ℝ) - ((r.val : ℝ) + 1)) / (2 * M) := by ring
        _ = (r.val : ℝ) / (2 * M) - ((r.val : ℝ) + 1) / (2 * M) := sub_div _ _ _
        _ ≤ z.im - w.im := by linarith
    · calc z.im - w.im ≤ ((r.val : ℝ) + 1) / (2 * M) - (r.val : ℝ) / (2 * M) := by linarith
        _ = ((r.val : ℝ) + 1 - (r.val : ℝ)) / (2 * M) := (sub_div _ _ _).symm
        _ = 1 / (2 * M : ℝ) := by ring
  calc dist z w = ‖z - w‖ := Complex.dist_eq z w
    _ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im (z - w)
    _ = |z.re - w.re| + |z.im - w.im| := by simp
    _ ≤ 1 / (N : ℝ) + 1 / (2 * M : ℝ) := by linarith

private def sqCellAdj {N M : ℕ} (p q : Fin (2 * N) × Fin (2 * M)) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

private lemma sqCellAdj_symm {N M : ℕ} {p q : Fin (2 * N) × Fin (2 * M)}
    (h : sqCellAdj p q) : sqCellAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private def sqBoundaryGraph (N : ℕ) (col : Fin (2 * N) → Fin (2 * N) → Bool) :
    SimpleGraph (Fin (2 * N + 1) × Fin (2 * N + 1)) where
  Adj p q :=
    (p.2 = q.2 ∧ ∃ (hr0 : 0 < p.2.val) (hrM : p.2.val < 2 * N),
      (∃ (hk : p.1.val < 2 * N), q.1.val = p.1.val + 1 ∧
        col ⟨p.1.val, hk⟩ ⟨p.2.val - 1, by omega⟩ ≠ col ⟨p.1.val, hk⟩ ⟨p.2.val, hrM⟩) ∨
      (∃ (hk : q.1.val < 2 * N), p.1.val = q.1.val + 1 ∧
        col ⟨q.1.val, hk⟩ ⟨p.2.val - 1, by omega⟩ ≠ col ⟨q.1.val, hk⟩ ⟨p.2.val, hrM⟩)) ∨
    (p.1 = q.1 ∧ ∃ (hk0 : 0 < p.1.val) (hkN : p.1.val < 2 * N),
      (∃ (hr : p.2.val < 2 * N), q.2.val = p.2.val + 1 ∧
        col ⟨p.1.val - 1, by omega⟩ ⟨p.2.val, hr⟩ ≠ col ⟨p.1.val, hkN⟩ ⟨p.2.val, hr⟩) ∨
      (∃ (hr : q.2.val < 2 * N), p.2.val = q.2.val + 1 ∧
        col ⟨p.1.val - 1, by omega⟩ ⟨q.2.val, hr⟩ ≠ col ⟨p.1.val, hkN⟩ ⟨q.2.val, hr⟩))
  symm := ⟨fun p q h ↦ by
    rcases h with ⟨hy, hr0, hrM, ⟨hk, hq, hc⟩ | ⟨hk, hp, hc⟩⟩ |
                  ⟨hx, hk0, hkN, ⟨hr, hq, hc⟩ | ⟨hr, hp, hc⟩⟩
    · exact Or.inl ⟨hy.symm, hy ▸ hr0, hy ▸ hrM, Or.inr ⟨hk, hq, by simpa [hy] using hc⟩⟩
    · exact Or.inl ⟨hy.symm, hy ▸ hr0, hy ▸ hrM, Or.inl ⟨hk, hp, by simpa [hy] using hc⟩⟩
    · exact Or.inr ⟨hx.symm, hx ▸ hk0, hx ▸ hkN, Or.inr ⟨hr, hq, by simpa [hx] using hc⟩⟩
    · exact Or.inr ⟨hx.symm, hx ▸ hk0, hx ▸ hkN, Or.inl ⟨hr, hp, by simpa [hx] using hc⟩⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, _, _, ⟨_, hq, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, _, ⟨_, hq, _⟩ | ⟨_, hp, _⟩⟩ <;>
      omega⟩

private lemma sqBoundaryGraph_deg_side {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (sqBoundaryGraph N col).Adj]
    (hlow : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → col j r = true)
    (hhigh : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → col j r = false)
    (k r : Fin (2 * N + 1)) (hk : k.val = 0 ∨ k.val = 2 * N) :
    (sqBoundaryGraph N col).degree (k, r) = if r.val = N then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hrN : r.val = N
  · simp only [hrN, ↓reduceIte]
    rcases hk with hk0 | hk2N
    · have hnb : (sqBoundaryGraph N col).neighborFinset (k, r) = {(⟨1, by omega⟩, r)} := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hq
          rcases hq with ⟨hy, _, _, ⟨_, hq1, _⟩ | ⟨_, hp1, _⟩⟩ | ⟨_, hk0', _, _⟩
          · dsimp at hq1; exact Prod.ext (Fin.ext (by dsimp; omega)) hy.symm
          · dsimp at hp1; omega
          · dsimp at hk0'; omega
        · rintro rfl
          left
          refine ⟨rfl, by dsimp; omega, by dsimp; omega,
            Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩⟩
          have hc1 := hlow ⟨k.val, by omega⟩ ⟨r.val - 1, by omega⟩ (Or.inl hk0) (by dsimp; omega)
          have hc2 := hhigh ⟨k.val, by omega⟩ ⟨r.val, by omega⟩ (Or.inl hk0) (by dsimp; omega)
          simp [hc1, hc2]
      rw [hnb, Finset.card_singleton]
    · have hnb : (sqBoundaryGraph N col).neighborFinset (k, r) = {(⟨2 * N - 1, by omega⟩, r)} := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro hq
          rcases hq with ⟨hy, _, _, ⟨hk', _, _⟩ | ⟨_, hp1, _⟩⟩ | ⟨_, _, hkN', _⟩
          · dsimp at hk'; omega
          · dsimp at hp1; exact Prod.ext (Fin.ext (by dsimp; omega)) hy.symm
          · dsimp at hkN'; omega
        · rintro rfl
          left
          refine ⟨rfl, by dsimp; omega, by dsimp; omega,
            Or.inr ⟨by dsimp; omega, by dsimp; omega, ?_⟩⟩
          have hc1 :=
            hlow ⟨2 * N - 1, by omega⟩ ⟨r.val - 1, by omega⟩ (Or.inr rfl) (by dsimp; omega)
          have hc2 := hhigh ⟨2 * N - 1, by omega⟩ ⟨r.val, by omega⟩ (Or.inr rfl) (by dsimp; omega)
          simp [hc1, hc2]
      rw [hnb, Finset.card_singleton]
  · simp only [hrN, ↓reduceIte]
    rw [Finset.card_eq_zero]
    ext q
    simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    intro hq
    rcases hq with ⟨_, hr0, hrM, ⟨hk', _, hc⟩ | ⟨hk', hp1, hc⟩⟩ | ⟨_, hk0', hkN', _⟩
    · dsimp at hr0 hrM hk' hc
      have hj0 : k.val = 0 := by omega
      by_cases hlt : r.val < N
      · exact hc ((hlow ⟨k.val, hk'⟩ ⟨r.val - 1, by omega⟩ (Or.inl hj0) (by dsimp; omega)).trans
          (hlow ⟨k.val, hk'⟩ ⟨r.val, hrM⟩ (Or.inl hj0) hlt).symm)
      · exact hc ((hhigh ⟨k.val, hk'⟩ ⟨r.val - 1, by omega⟩ (Or.inl hj0) (by dsimp; omega)).trans
          (hhigh ⟨k.val, hk'⟩ ⟨r.val, hrM⟩ (Or.inl hj0) (by dsimp; omega)).symm)
    · dsimp at hr0 hrM hk' hp1 hc
      have hj1 : q.1.val = 2 * N - 1 := by omega
      by_cases hlt : r.val < N
      · exact hc ((hlow ⟨q.1.val, hk'⟩ ⟨r.val - 1, by omega⟩ (Or.inr hj1) (by dsimp; omega)).trans
          (hlow ⟨q.1.val, hk'⟩ ⟨r.val, hrM⟩ (Or.inr hj1) hlt).symm)
      · exact hc ((hhigh ⟨q.1.val, hk'⟩ ⟨r.val - 1, by omega⟩ (Or.inr hj1) (by dsimp; omega)).trans
          (hhigh ⟨q.1.val, hk'⟩ ⟨r.val, hrM⟩ (Or.inr hj1) (by dsimp; omega)).symm)
    · dsimp at hk0' hkN'; omega

private lemma sqBoundaryGraph_deg_bot_top {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (sqBoundaryGraph N col).Adj]
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false)
    (k r : Fin (2 * N + 1)) (hr : r.val = 0 ∨ r.val = 2 * N) :
    (sqBoundaryGraph N col).degree (k, r) = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext q
  simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
  intro hq
  rcases hq with ⟨_, hr0, hrM, _⟩ | ⟨_, hk0, hkN, ⟨hr', _, hc⟩ | ⟨hr', hp1, hc⟩⟩
  · dsimp at hr0 hrM; omega
  · dsimp at hr' hc
    have hr0 : r.val = 0 := by omega
    have h1 : (⟨r.val, hr'⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := Fin.ext hr0
    rw [h1] at hc
    exact hc ((hbot _).trans (hbot _).symm)
  · dsimp at hr' hp1 hc
    have hq1 : q.2.val = 2 * N - 1 := by omega
    have h1 : (⟨q.2.val, hr'⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := Fin.ext hq1
    rw [h1] at hc
    exact hc ((htop _).trans (htop _).symm)

private lemma sqBoundaryGraph_deg_mid {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (sqBoundaryGraph N col).Adj]
    (hbrick : ∀ {j₁ j₂ r : Fin (2 * N)},
      sqBrickId j₁.val r.val = sqBrickId j₂.val r.val → col j₁ r = col j₂ r)
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false)
    (hlow : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → col j r = true)
    (hhigh : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → col j r = false)
    (v : Fin (2 * N + 1) × Fin (2 * N + 1))
    (hvu : v ≠ (⟨0, by omega⟩, ⟨N, by omega⟩))
    (hvw : v ≠ (⟨2 * N, by omega⟩, ⟨N, by omega⟩)) :
    (sqBoundaryGraph N col).degree v = 0 ∨ (sqBoundaryGraph N col).degree v = 2 := by
  rcases v with ⟨k, r⟩
  by_cases hk : k.val = 0 ∨ k.val = 2 * N
  · left
    rw [sqBoundaryGraph_deg_side hN col hlow hhigh k r hk]
    have hrN : r.val ≠ N := by
      intro hEq
      rcases hk with h0 | h2N
      · exact hvu (Prod.ext (Fin.ext h0) (Fin.ext hEq))
      · exact hvw (Prod.ext (Fin.ext h2N) (Fin.ext hEq))
    simp [hrN]
  · by_cases hr : r.val = 0 ∨ r.val = 2 * N
    · exact Or.inl (sqBoundaryGraph_deg_bot_top hN col hbot htop k r hr)
    · have hk0 : 0 < k.val := by omega
      have hkN : k.val < 2 * N := by omega
      have hr0 : 0 < r.val := by omega
      have hrM : r.val < 2 * N := by omega
      let pL : Fin (2 * N + 1) × Fin (2 * N + 1) := (⟨k.val - 1, by omega⟩, r)
      let pR : Fin (2 * N + 1) × Fin (2 * N + 1) := (⟨k.val + 1, by omega⟩, r)
      let pD : Fin (2 * N + 1) × Fin (2 * N + 1) := (k, ⟨r.val - 1, by omega⟩)
      let pU : Fin (2 * N + 1) × Fin (2 * N + 1) := (k, ⟨r.val + 1, by omega⟩)
      have hnb : (sqBoundaryGraph N col).neighborFinset (k, r) =
          ({pL, pR, pD, pU} : Finset _).filter ((sqBoundaryGraph N col).Adj (k, r)) := by
        ext q
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, iff_and_self]
        intro hq
        rcases hq with ⟨hy, _, _, ⟨_, hq1, _⟩ | ⟨_, hp1, _⟩⟩ |
            ⟨hx, _, _, ⟨_, hq2, _⟩ | ⟨_, hp2, _⟩⟩
        · dsimp at hy hq1; exact Or.inr (Or.inl (Prod.ext (Fin.ext hq1) hy.symm))
        · dsimp at hy hp1
          exact Or.inl (Prod.ext (Fin.ext (by dsimp [pL]; omega)) hy.symm)
        · dsimp at hx hq2; exact Or.inr (Or.inr (Or.inr (Prod.ext hx.symm (Fin.ext hq2))))
        · dsimp at hx hp2
          exact Or.inr (Or.inr (Or.inl (Prod.ext hx.symm (Fin.ext (by dsimp [pD]; omega)))))
      have hneLR : pL ≠ pR := fun h ↦ by
        have := congrArg (fun p ↦ p.1.val) h; dsimp [pL, pR] at this; omega
      have hneLD : pL ≠ pD := fun h ↦ by
        have := congrArg (fun p ↦ p.1.val) h; dsimp [pL, pD] at this; omega
      have hneLU : pL ≠ pU := fun h ↦ by
        have := congrArg (fun p ↦ p.1.val) h; dsimp [pL, pU] at this; omega
      have hneRD : pR ≠ pD := fun h ↦ by
        have := congrArg (fun p ↦ p.1.val) h; dsimp [pR, pD] at this; omega
      have hneRU : pR ≠ pU := fun h ↦ by
        have := congrArg (fun p ↦ p.1.val) h; dsimp [pR, pU] at this; omega
      have hneDU : pD ≠ pU := fun h ↦ by
        have := congrArg (fun p ↦ p.2.val) h; dsimp [pD, pU] at this; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        card_filter_four_distinct _ hneLR hneLD hneLU hneRD hneRU hneDU]
      let cBL := col ⟨k.val - 1, by omega⟩ ⟨r.val - 1, by omega⟩
      let cBR := col ⟨k.val, hkN⟩ ⟨r.val - 1, by omega⟩
      let cTL := col ⟨k.val - 1, by omega⟩ ⟨r.val, hrM⟩
      let cTR := col ⟨k.val, hkN⟩ ⟨r.val, hrM⟩
      have hL_iff : (sqBoundaryGraph N col).Adj (k, r) pL ↔ cBL ≠ cTL := by
        constructor
        · rintro (⟨_, _, _, ⟨_, hq1, _⟩ | ⟨_, _, hc⟩⟩ | ⟨hx, _, _, _⟩)
          · dsimp [pL] at hq1; omega
          · exact hc
          · dsimp [pL] at hx; have := congrArg Fin.val hx; dsimp at this; omega
        · intro hc
          exact Or.inl ⟨rfl, hr0, hrM, Or.inr ⟨by dsimp [pL]; omega, by dsimp [pL]; omega, hc⟩⟩
      have hR_iff : (sqBoundaryGraph N col).Adj (k, r) pR ↔ cBR ≠ cTR := by
        constructor
        · rintro (⟨_, _, _, ⟨_, _, hc⟩ | ⟨_, hp1, _⟩⟩ | ⟨hx, _, _, _⟩)
          · exact hc
          · dsimp [pR] at hp1; omega
          · dsimp [pR] at hx; have := congrArg Fin.val hx; dsimp at this; omega
        · intro hc; exact Or.inl ⟨rfl, hr0, hrM, Or.inl ⟨hkN, by dsimp [pR], hc⟩⟩
      have hD_iff : (sqBoundaryGraph N col).Adj (k, r) pD ↔ cBL ≠ cBR := by
        constructor
        · rintro (⟨hy, _, _, _⟩ | ⟨_, _, _, ⟨_, hq2, _⟩ | ⟨_, _, hc⟩⟩)
          · dsimp [pD] at hy; have := congrArg Fin.val hy; dsimp at this; omega
          · dsimp [pD] at hq2; omega
          · exact hc
        · intro hc
          exact Or.inr ⟨rfl, hk0, hkN, Or.inr ⟨by dsimp [pD]; omega, by dsimp [pD]; omega, hc⟩⟩
      have hU_iff : (sqBoundaryGraph N col).Adj (k, r) pU ↔ cTL ≠ cTR := by
        constructor
        · rintro (⟨hy, _, _, _⟩ | ⟨_, _, _, ⟨_, _, hc⟩ | ⟨_, hp2, _⟩⟩)
          · dsimp [pU] at hy; have := congrArg Fin.val hy; dsimp at this; omega
          · exact hc
          · dsimp [pU] at hp2; omega
        · intro hc; exact Or.inr ⟨rfl, hk0, hkN, Or.inl ⟨hrM, by dsimp [pU], hc⟩⟩
      simp only [hL_iff, hR_iff, hD_iff, hU_iff]
      have hbr : cBL = cBR ∨ cTL = cTR := by
        rcases sqBrickId_interior_eq k.val r.val hk0 hr0 with h1 | h2
        · exact Or.inl (hbrick h1)
        · exact Or.inr (hbrick h2)
      exact bool_four_deg_zero_or_two cBL cBR cTL cTR hbr

/-- Separating-cell witness along a single edge of `sqBoundaryGraph N col`. -/
private lemma sqEdge_sep {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    {p q : Fin (2 * N + 1) × Fin (2 * N + 1)}
    (hpq : (sqBoundaryGraph N col).Adj p q)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz_re : z.re = ((1 - θ) * (p.1.val : ℝ) + θ * (q.1.val : ℝ)) / (2 * N))
    (hz_im : z.im = ((1 - θ) * (p.2.val : ℝ) + θ * (q.2.val : ℝ)) / (2 * N)) :
    ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
      sqCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
      z ∈ sqCell N N c₁.1 c₁.2 ∧ z ∈ sqCell N N c₂.1 c₂.2 := by
  have hNposR : (0 : ℝ) < N := by positivity
  rcases hpq with ⟨hy, hr0, hrM, ⟨hk, hq1, hc⟩ | ⟨hk, hp1, hc⟩⟩ |
                  ⟨hx, hk0, hkN, ⟨hr, hq2, hc⟩ | ⟨hr, hp2, hc⟩⟩
  · have hre_in : z.re ∈ Icc ((p.1.val : ℝ) / (2 * N)) (((p.1.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_re, hq1]; push_cast
      exact ⟨div_le_div_of_nonneg_right (by nlinarith [hθ.1]) (by positivity),
             div_le_div_of_nonneg_right (by nlinarith [hθ.2]) (by positivity)⟩
    have him_eq : z.im = (p.2.val : ℝ) / (2 * N) := by rw [hz_im, ← hy]; ring
    have h1 : (((p.2.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.2.val : ℝ) / (2 * N) := by
      have h' : ((p.2.val - 1 : ℕ) : ℝ) + 1 = (p.2.val : ℝ) := by
        exact_mod_cast (by omega : p.2.val - 1 + 1 = p.2.val)
      rw [h']
    refine ⟨(⟨p.1.val, hk⟩, ⟨p.2.val - 1, by omega⟩), (⟨p.1.val, hk⟩, ⟨p.2.val, hrM⟩),
      Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨hre_in, by rw [him_eq, h1]; exact
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩⟩
    · exact ⟨hre_in, by rw [him_eq]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
  · have hre_in : z.re ∈ Icc ((q.1.val : ℝ) / (2 * N)) (((q.1.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_re, hp1]; push_cast
      exact ⟨div_le_div_of_nonneg_right (by nlinarith [hθ.2]) (by positivity),
             div_le_div_of_nonneg_right (by nlinarith [hθ.1]) (by positivity)⟩
    have him_eq : z.im = (p.2.val : ℝ) / (2 * N) := by rw [hz_im, ← hy]; ring
    have h1 : (((p.2.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.2.val : ℝ) / (2 * N) := by
      have h' : ((p.2.val - 1 : ℕ) : ℝ) + 1 = (p.2.val : ℝ) := by
        exact_mod_cast (by omega : p.2.val - 1 + 1 = p.2.val)
      rw [h']
    refine ⟨(⟨q.1.val, hk⟩, ⟨p.2.val - 1, by omega⟩), (⟨q.1.val, hk⟩, ⟨p.2.val, hrM⟩),
      Or.inl ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨hre_in, by rw [him_eq, h1]; exact
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩⟩
    · exact ⟨hre_in, by rw [him_eq]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
  · have him_in : z.im ∈ Icc ((p.2.val : ℝ) / (2 * N)) (((p.2.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_im, hq2]; push_cast
      exact ⟨div_le_div_of_nonneg_right (by nlinarith [hθ.1]) (by positivity),
             div_le_div_of_nonneg_right (by nlinarith [hθ.2]) (by positivity)⟩
    have hre_eq : z.re = (p.1.val : ℝ) / (2 * N) := by rw [hz_re, ← hx]; ring
    have h1 : (((p.1.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.1.val : ℝ) / (2 * N) := by
      have h' : ((p.1.val - 1 : ℕ) : ℝ) + 1 = (p.1.val : ℝ) := by
        exact_mod_cast (by omega : p.1.val - 1 + 1 = p.1.val)
      rw [h']
    refine ⟨(⟨p.1.val - 1, by omega⟩, ⟨p.2.val, hr⟩), (⟨p.1.val, hkN⟩, ⟨p.2.val, hr⟩),
      Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨by rw [hre_eq, h1]; exact
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩,
        him_in⟩
    · exact ⟨by rw [hre_eq]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩, him_in⟩
  · have him_in : z.im ∈ Icc ((q.2.val : ℝ) / (2 * N)) (((q.2.val : ℝ) + 1) / (2 * N)) := by
      rw [hz_im, hp2]; push_cast
      exact ⟨div_le_div_of_nonneg_right (by nlinarith [hθ.2]) (by positivity),
             div_le_div_of_nonneg_right (by nlinarith [hθ.1]) (by positivity)⟩
    have hre_eq : z.re = (p.1.val : ℝ) / (2 * N) := by rw [hz_re, ← hx]; ring
    have h1 : (((p.1.val - 1 : ℕ) : ℝ) + 1) / (2 * N) = (p.1.val : ℝ) / (2 * N) := by
      have h' : ((p.1.val - 1 : ℕ) : ℝ) + 1 = (p.1.val : ℝ) := by
        exact_mod_cast (by omega : p.1.val - 1 + 1 = p.1.val)
      rw [h']
    refine ⟨(⟨p.1.val - 1, by omega⟩, ⟨q.2.val, hr⟩), (⟨p.1.val, hkN⟩, ⟨q.2.val, hr⟩),
      Or.inr ⟨rfl, Or.inl (by dsimp; omega)⟩, hc, ?_, ?_⟩
    · exact ⟨by rw [hre_eq, h1]; exact
        ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) (by positivity), le_rfl⟩,
        him_in⟩
    · exact ⟨by rw [hre_eq]; exact
        ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (by positivity)⟩, him_in⟩

/-- Open-square membership along an edge of `sqBoundaryGraph N col` away from endpoints. -/
private lemma sqEdge_open {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    [DecidableRel (sqBoundaryGraph N col).Adj]
    (hlow : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → col j r = true)
    (hhigh : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → col j r = false)
    {p q : Fin (2 * N + 1) × Fin (2 * N + 1)}
    (hpq : (sqBoundaryGraph N col).Adj p q)
    (hp_deg : 0 < (sqBoundaryGraph N col).degree p)
    (hq_deg : 0 < (sqBoundaryGraph N col).degree q)
    (hp_im : 0 < p.2.val ∧ p.2.val < 2 * N) (hq_im : 0 < q.2.val ∧ q.2.val < 2 * N)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz_re : z.re = ((1 - θ) * (p.1.val : ℝ) + θ * (q.1.val : ℝ)) / (2 * N))
    (hz_im : z.im = ((1 - θ) * (p.2.val : ℝ) + θ * (q.2.val : ℝ)) / (2 * N))
    (hnot_u : ¬ ((θ = 0 ∧ p = (⟨0, by omega⟩, ⟨N, by omega⟩)) ∨
                 (θ = 1 ∧ q = (⟨0, by omega⟩, ⟨N, by omega⟩))))
    (hnot_w : ¬ ((θ = 0 ∧ p = (⟨2 * N, by omega⟩, ⟨N, by omega⟩)) ∨
                 (θ = 1 ∧ q = (⟨2 * N, by omega⟩, ⟨N, by omega⟩)))) :
    z ∈ openUnitSquare := by
  have hNposR : (0 : ℝ) < N := by positivity
  have hp1_nn : (0 : ℝ) ≤ (p.1.val : ℝ) := Nat.cast_nonneg _
  have hq1_nn : (0 : ℝ) ≤ (q.1.val : ℝ) := Nat.cast_nonneg _
  have hp1_le : (p.1.val : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : p.1.val ≤ 2 * N)
  have hq1_le : (q.1.val : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : q.1.val ≤ 2 * N)
  have hre_ge : 0 ≤ z.re := by
    rw [hz_re]; exact div_nonneg (by nlinarith [hθ.1, hθ.2]) (by positivity)
  have hre_le : z.re ≤ 1 := by
    rw [hz_re, div_le_one (by positivity)]; nlinarith [hθ.1, hθ.2]
  have hre_ne0 : z.re ≠ 0 := by
    intro h0
    rw [hz_re, div_eq_zero_iff] at h0
    have hsum0 : (1 - θ) * (p.1.val : ℝ) + θ * (q.1.val : ℝ) = 0 :=
      h0.resolve_right (by positivity)
    have hnotboth : ¬ (p.1.val = 0 ∧ q.1.val = 0) := by
      rintro ⟨hp0, hq0⟩
      rcases hpq with ⟨_, _, _, ⟨_, hq1, _⟩ | ⟨_, hp1, _⟩⟩ | ⟨_, hk0, _, _⟩ <;> omega
    have hcase : (θ = 0 ∧ p.1.val = 0) ∨ (θ = 1 ∧ q.1.val = 0) := by
      by_cases hθ0 : θ = 0
      · left; refine ⟨hθ0, ?_⟩
        rw [hθ0] at hsum0
        simp only [sub_zero, one_mul, zero_mul, add_zero] at hsum0
        exact_mod_cast hsum0
      · by_cases hθ1 : θ = 1
        · right; refine ⟨hθ1, ?_⟩
          rw [hθ1] at hsum0
          simp only [sub_self, zero_mul, one_mul, zero_add] at hsum0
          exact_mod_cast hsum0
        · exfalso
          have h1 : 0 < 1 - θ := by linarith [lt_of_le_of_ne hθ.2 hθ1]
          have h2 : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
          have hp0 : (p.1.val : ℝ) = 0 := by nlinarith
          have hq0 : (q.1.val : ℝ) = 0 := by nlinarith
          exact hnotboth ⟨by exact_mod_cast hp0, by exact_mod_cast hq0⟩
    apply hnot_u
    rcases hcase with ⟨rfl, hp0⟩ | ⟨rfl, hq0⟩
    · left; refine ⟨rfl, ?_⟩
      have hd : 0 < (sqBoundaryGraph N col).degree (p.1, p.2) := hp_deg
      rw [sqBoundaryGraph_deg_side hN col hlow hhigh p.1 p.2 (Or.inl hp0)] at hd
      have hrN : p.2.val = N := by by_contra h; simp [h] at hd
      exact Prod.ext (Fin.ext hp0) (Fin.ext hrN)
    · right; refine ⟨rfl, ?_⟩
      have hd : 0 < (sqBoundaryGraph N col).degree (q.1, q.2) := hq_deg
      rw [sqBoundaryGraph_deg_side hN col hlow hhigh q.1 q.2 (Or.inl hq0)] at hd
      have hrN : q.2.val = N := by by_contra h; simp [h] at hd
      exact Prod.ext (Fin.ext hq0) (Fin.ext hrN)
  have hre_ne1 : z.re ≠ 1 := by
    intro h1
    rw [hz_re, div_eq_one_iff_eq (by positivity)] at h1
    have hnotboth : ¬ (p.1.val = 2 * N ∧ q.1.val = 2 * N) := by
      rintro ⟨hp1, hq1⟩
      rcases hpq with ⟨_, _, _, ⟨hk', _, _⟩ | ⟨hk', _, _⟩⟩ | ⟨_, _, hkN, _⟩ <;> omega
    have hcase : (θ = 0 ∧ p.1.val = 2 * N) ∨ (θ = 1 ∧ q.1.val = 2 * N) := by
      by_cases hθ0 : θ = 0
      · left; refine ⟨hθ0, ?_⟩
        rw [hθ0] at h1
        simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
        exact_mod_cast h1
      · by_cases hθ1 : θ = 1
        · right; refine ⟨hθ1, ?_⟩
          rw [hθ1] at h1
          simp only [sub_self, zero_mul, one_mul, zero_add] at h1
          exact_mod_cast h1
        · exfalso
          have ha : 0 < 1 - θ := by linarith [lt_of_le_of_ne hθ.2 hθ1]
          have hb : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
          have hp2 : (p.1.val : ℝ) = 2 * N := by nlinarith
          have hq2 : (q.1.val : ℝ) = 2 * N := by nlinarith
          exact hnotboth ⟨by exact_mod_cast hp2, by exact_mod_cast hq2⟩
    apply hnot_w
    rcases hcase with ⟨rfl, hp2N⟩ | ⟨rfl, hq2N⟩
    · left; refine ⟨rfl, ?_⟩
      have hd : 0 < (sqBoundaryGraph N col).degree (p.1, p.2) := hp_deg
      rw [sqBoundaryGraph_deg_side hN col hlow hhigh p.1 p.2 (Or.inr hp2N)] at hd
      have hrN : p.2.val = N := by by_contra h; simp [h] at hd
      exact Prod.ext (Fin.ext hp2N) (Fin.ext hrN)
    · right; refine ⟨rfl, ?_⟩
      have hd : 0 < (sqBoundaryGraph N col).degree (q.1, q.2) := hq_deg
      rw [sqBoundaryGraph_deg_side hN col hlow hhigh q.1 q.2 (Or.inr hq2N)] at hd
      have hrN : q.2.val = N := by by_contra h; simp [h] at hd
      exact Prod.ext (Fin.ext hq2N) (Fin.ext hrN)
  refine ⟨⟨lt_of_le_of_ne hre_ge (Ne.symm hre_ne0), lt_of_le_of_ne hre_le hre_ne1⟩, ?_, ?_⟩
  · rw [hz_im]; apply div_pos _ (by positivity)
    have hp1 : (1 : ℝ) ≤ (p.2.val : ℝ) := by exact_mod_cast hp_im.1
    have hq1 : (1 : ℝ) ≤ (q.2.val : ℝ) := by exact_mod_cast hq_im.1
    nlinarith [hθ.1, hθ.2]
  · rw [hz_im, div_lt_one (by positivity)]
    have hp2 : (p.2.val : ℝ) ≤ 2 * N - 1 := by
      have h' : (p.2.val : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hp_im.2
      linarith
    have hq2 : (q.2.val : ℝ) ≤ 2 * N - 1 := by
      have h' : (q.2.val : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hq_im.2
      linarith
    nlinarith [hθ.1, hθ.2]

/-- Extract an injective path across the unit square from a brick-consistent `2`-coloring
whose boundary values match the bottom/top/side-split pattern. -/
private theorem sqPath_of_col {N : ℕ} (hN : 2 ≤ N)
    (col : Fin (2 * N) → Fin (2 * N) → Bool)
    (hbrick : ∀ {j₁ j₂ r : Fin (2 * N)},
      sqBrickId j₁.val r.val = sqBrickId j₂.val r.val → col j₁ r = col j₂ r)
    (hbot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true)
    (htop : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false)
    (hlow : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → col j r = true)
    (hhigh : ∀ (j r : Fin (2 * N)), (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → col j r = false) :
    ∃ γ : Path ((1 / 2 : ℝ) * Complex.I) (1 + (1 / 2 : ℝ) * Complex.I),
      Function.Injective γ ∧
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ openUnitSquare) ∧
      (∀ t : I, ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
        sqCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
        γ t ∈ sqCell N N c₁.1 c₁.2 ∧ γ t ∈ sqCell N N c₂.1 c₂.2) := by
  classical
  let G := sqBoundaryGraph N col
  let Vtx := Fin (2 * N + 1) × Fin (2 * N + 1)
  let uVtx : Vtx := (⟨0, by omega⟩, ⟨N, by omega⟩)
  let wVtx : Vtx := (⟨2 * N, by omega⟩, ⟨N, by omega⟩)
  have huw : uVtx ≠ wVtx := fun h ↦ by
    have := congrArg (fun p : Vtx ↦ p.1.val) h; dsimp [uVtx, wVtx] at this; omega
  have hu_deg : G.degree uVtx = 1 := by
    simpa [G, uVtx] using sqBoundaryGraph_deg_side hN col hlow hhigh ⟨0, by omega⟩ ⟨N, by omega⟩
      (Or.inl rfl)
  have hw_deg : G.degree wVtx = 1 := by
    simpa [G, wVtx] using sqBoundaryGraph_deg_side hN col hlow hhigh ⟨2 * N, by omega⟩ ⟨N, by omega⟩
      (Or.inr rfl)
  obtain ⟨L, hnd, hhead, hlast, hlen, hch⟩ :=
    exists_simple_path_of_unique_deg_one G huw hu_deg hw_deg
      (sqBoundaryGraph_deg_mid hN col hbrick hbot htop hlow hhigh)
  let toInt : Vtx → ℤ × ℤ := fun p ↦ ((p.1.val : ℤ), (p.2.val : ℤ))
  have htoInt_inj : Function.Injective toInt := fun p q h ↦ Prod.ext
    (Fin.ext (Int.ofNat.inj (congrArg Prod.fst h)))
    (Fin.ext (Int.ofNat.inj (congrArg Prod.snd h)))
  let Lℤ : List (ℤ × ℤ) := L.map toInt
  have hndℤ : Lℤ.Nodup := hnd.map htoInt_inj
  have hlenℤ : 2 ≤ Lℤ.length := by simpa [Lℤ] using hlen
  have hchℤ : Lℤ.IsChain IntGridAdj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [Lℤ, List.length_map] at hi ⊢
    simp only [List.getElem_map]
    rcases List.isChain_iff_getElem.mp hch i hi with
        ⟨hy, _, _, ⟨_, hq1, _⟩ | ⟨_, hp1, _⟩⟩ | ⟨hx, _, _, ⟨_, hq2, _⟩ | ⟨_, hp2, _⟩⟩
    · exact Or.inr ⟨by simp [toInt, hy], Or.inl (by dsimp [toInt]; omega)⟩
    · exact Or.inr ⟨by simp [toInt, hy], Or.inr (by dsimp [toInt]; omega)⟩
    · exact Or.inl ⟨by simp [toInt, hx], Or.inl (by dsimp [toInt]; omega)⟩
    · exact Or.inl ⟨by simp [toInt, hx], Or.inr (by dsimp [toInt]; omega)⟩
  obtain ⟨γ₀, hγ₀_inj, hγ₀_rng⟩ := exists_path_of_intGrid_chain Lℤ hndℤ hchℤ hlenℤ
  have hL0 : L[0]'(by omega) = uVtx := by
    cases L with
    | nil => simp at hlen
    | cons a tl => simpa using hhead
  have hLlast : L[L.length - 1]'(by omega) = wVtx := by
    have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hlast
    exact hlast
  have hNposR : (0 : ℝ) < N := by positivity
  let scale : ℂ → ℂ := fun z ↦ ((1 / (2 * N : ℝ) : ℝ) : ℂ) * z
  have hscale_inj : Function.Injective scale := fun a b h ↦
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)) h
  have hscale_u : scale (intGridPt (toInt uVtx)) = (1 / 2 : ℝ) * Complex.I := by
    apply Complex.ext
    · simp [scale, toInt, uVtx]
    · simp only [scale, mul_im, ofReal_re, intGridPt_im, ofReal_im, intGridPt_re, zero_mul,
        add_zero, toInt, uVtx, I_im, mul_one, I_re, mul_zero]
      push_cast; field_simp
  have hscale_w : scale (intGridPt (toInt wVtx)) = 1 + (1 / 2 : ℝ) * Complex.I := by
    apply Complex.ext
    · simp only [scale, mul_re, ofReal_re, intGridPt_re, ofReal_im, intGridPt_im, zero_mul,
        sub_zero, toInt, wVtx, add_re, one_re, I_re, mul_zero, add_zero]
      push_cast; field_simp
    · simp only [scale, mul_im, ofReal_re, intGridPt_im, ofReal_im, intGridPt_re, zero_mul,
        add_zero, toInt, wVtx, add_im, one_im, I_im, mul_one, I_re, mul_zero, zero_add]
      push_cast; field_simp
  have hscale_src : scale (intGridPt (Lℤ[0]'(by omega))) = (1 / 2 : ℝ) * Complex.I := by
    have : Lℤ[0]'(by omega) = toInt uVtx := by simp [Lℤ, hL0]
    rw [this]; exact hscale_u
  have hscale_tgt :
      scale (intGridPt (Lℤ[Lℤ.length - 1]'(by omega))) = 1 + (1 / 2 : ℝ) * Complex.I := by
    have : Lℤ[Lℤ.length - 1]'(by omega) = toInt wVtx := by simp [Lℤ, hLlast]
    rw [this]; exact hscale_w
  let γ : Path ((1 / 2 : ℝ) * Complex.I) (1 + (1 / 2 : ℝ) * Complex.I) :=
    (γ₀.map (by fun_prop : Continuous scale)).cast hscale_src.symm hscale_tgt.symm
  have hγ_apply : ∀ t, γ t = scale (γ₀ t) := fun _ ↦ rfl
  have hγ_inj : Function.Injective γ := fun s t h ↦ hγ₀_inj (hscale_inj h)
  have hL_deg_pos : ∀ i : Fin L.length, 0 < G.degree L[i] := by
    intro ⟨i, hi⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hi1 : i + 1 < L.length
    · exact Finset.card_pos.mpr ⟨L[i + 1], (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (List.isChain_iff_getElem.mp hch i hi1)⟩
    · have hi0 : 0 < i := by omega
      have hadj := List.isChain_iff_getElem.mp hch (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      exact Finset.card_pos.mpr ⟨L[i - 1], (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((G.adj_comm _ _).mp (by simpa [heq] using hadj))⟩
  have hL_im_open : ∀ i : Fin L.length, 0 < L[i].2.val ∧ L[i].2.val < 2 * N := by
    intro i
    have hpos : 0 < (sqBoundaryGraph N col).degree (L[i].1, L[i].2) := hL_deg_pos i
    have hne : ¬ (L[i].2.val = 0 ∨ L[i].2.val = 2 * N) := fun h ↦ by
      have := sqBoundaryGraph_deg_bot_top hN col hbot htop L[i].1 L[i].2 h; omega
    omega
  have hseg_of_t : ∀ t : I, ∃ (i : ℕ) (hiL : i + 1 < L.length) (θ : ℝ),
      θ ∈ Icc (0 : ℝ) 1 ∧
      (γ t).re = ((1 - θ) * (L[i].1.val : ℝ) + θ * (L[i + 1].1.val : ℝ)) / (2 * N) ∧
      (γ t).im = ((1 - θ) * (L[i].2.val : ℝ) + θ * (L[i + 1].2.val : ℝ)) / (2 * N) ∧
      γ₀ t = (1 - θ) • intGridPt (toInt (L[i]'(by omega))) +
             θ • intGridPt (toInt (L[i + 1]'hiL)) := by
    intro t
    have hmem : γ₀ t ∈ range γ₀ := mem_range_self t
    rw [hγ₀_rng, mem_iUnion] at hmem
    obtain ⟨⟨i, hi⟩, hseg⟩ := hmem
    rw [segment_eq_image] at hseg
    obtain ⟨θ, hθ, hθeq⟩ := hseg
    have hiL : i + 1 < L.length := by rw [List.length_map] at hi; omega
    have hγ₀_eq : γ₀ t = (1 - θ) • intGridPt (toInt (L[i]'(by omega))) +
        θ • intGridPt (toInt (L[i + 1]'hiL)) := by
      simpa [Lℤ] using hθeq.symm
    refine ⟨i, hiL, θ, hθ, ?_, ?_, hγ₀_eq⟩
    · rw [hγ_apply, hγ₀_eq]
      simp only [scale, toInt, Complex.real_smul, mul_re, add_re, ofReal_re, ofReal_im,
        intGridPt_re, intGridPt_im, zero_mul, sub_zero, Int.cast_natCast]
      ring
    · rw [hγ_apply, hγ₀_eq]
      simp only [scale, toInt, Complex.real_smul, mul_im, add_im, ofReal_re, ofReal_im,
        intGridPt_re, intGridPt_im, zero_mul, add_zero, Int.cast_natCast]
      ring
  have hγ_open : ∀ t ∈ Ioo (0 : I) 1, γ t ∈ openUnitSquare := by
    intro t ht
    obtain ⟨i, hiL, θ, hθ, hz_re, hz_im, hγ₀_eq⟩ := hseg_of_t t
    refine sqEdge_open hN col hlow hhigh (List.isChain_iff_getElem.mp hch i hiL)
      (hL_deg_pos ⟨i, by omega⟩) (hL_deg_pos ⟨i + 1, hiL⟩)
      (hL_im_open ⟨i, by omega⟩) (hL_im_open ⟨i + 1, hiL⟩) hθ hz_re hz_im ?_ ?_
    · rintro (⟨rfl, hpu⟩ | ⟨rfl, hqu⟩)
      · have hgt : γ t = γ 0 := by
          rw [γ.source, hγ_apply, hγ₀_eq]; simp only [sub_zero, one_smul, zero_smul, add_zero]
          change scale (intGridPt (toInt (L[i]'(by omega)))) = _; rw [hpu]; exact hscale_u
        exact ht.1.ne' (hγ_inj hgt)
      · have hgt : γ t = γ 0 := by
          rw [γ.source, hγ_apply, hγ₀_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [hqu]; exact hscale_u
        exact ht.1.ne' (hγ_inj hgt)
    · rintro (⟨rfl, hpw⟩ | ⟨rfl, hqw⟩)
      · have hgt : γ t = γ 1 := by
          rw [γ.target, hγ_apply, hγ₀_eq]; simp only [sub_zero, one_smul, zero_smul, add_zero]
          change scale (intGridPt (toInt (L[i]'(by omega)))) = _; rw [hpw]; exact hscale_w
        exact ht.2.ne (hγ_inj hgt)
      · have hgt : γ t = γ 1 := by
          rw [γ.target, hγ_apply, hγ₀_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [hqw]; exact hscale_w
        exact ht.2.ne (hγ_inj hgt)
  have hγ_sep : ∀ t : I, ∃ c₁ c₂ : Fin (2 * N) × Fin (2 * N),
      sqCellAdj c₁ c₂ ∧ col c₁.1 c₁.2 ≠ col c₂.1 c₂.2 ∧
      γ t ∈ sqCell N N c₁.1 c₁.2 ∧ γ t ∈ sqCell N N c₂.1 c₂.2 := by
    intro t
    obtain ⟨i, hiL, θ, hθ, hz_re, hz_im, -⟩ := hseg_of_t t
    exact sqEdge_sep hN col (List.isChain_iff_getElem.mp hch i hiL) hθ hz_re hz_im
  exact ⟨γ, hγ_inj, hγ_open, hγ_sep⟩

/-- Unit-square brick-wall separation for midpoint endpoints `(0, 1/2)` and `(1, 1/2)`. -/
private theorem exists_simple_path_unitSquare_half {B T K : Set ℂ}
    (hB_comp : IsCompact B) (hT_comp : IsCompact T) (hK_comp : IsCompact K)
    (hbot : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ B)
    (htop : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) + Complex.I ∈ T)
    (hB_side : ∀ z ∈ B, z.re = 0 ∨ z.re = 1 → z.im = 0)
    (hT_side : ∀ z ∈ T, z.re = 0 ∨ z.re = 1 → z.im = 1)
    (hK_side : ∀ z ∈ K, z.re ∈ Ioo (0 : ℝ) 1)
    (hdisj : Disjoint B (T ∪ K)) :
    ∃ γ : Path ((1 / 2 : ℝ) * Complex.I) (1 + (1 / 2 : ℝ) * Complex.I),
      Function.Injective γ ∧
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ openUnitSquare) ∧
      Disjoint (range γ) (B ∪ T ∪ K) := by
  classical
  let Slow : Set ℂ :=
    {z : ℂ | (z.re = 0 ∨ z.re = 1) ∧ z.im ∈ Icc (0 : ℝ) (1 / 2)}
  let Shigh : Set ℂ :=
    {z : ℂ | (z.re = 0 ∨ z.re = 1) ∧ z.im ∈ Icc (1 / 2 : ℝ) 1}
  have hSlow_comp : IsCompact Slow := by
    have hL : IsCompact ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2)) :=
      isCompact_Icc.image (by fun_prop)
    have hR : IsCompact ((fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2)) :=
      isCompact_Icc.image (by fun_prop)
    have heq : Slow = ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2)) ∪
        ((fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2)) := by
      ext z
      simp only [Slow, Set.mem_ofPred_eq, mem_union, mem_image]
      constructor
      · rintro ⟨h0 | h1, hy⟩
        · exact Or.inl ⟨z.im, hy, Complex.ext (by simp [h0]) (by simp)⟩
        · exact Or.inr ⟨z.im, hy, Complex.ext (by simp [h1]) (by simp)⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨Or.inl (by simp), by simpa using hy⟩
        · exact ⟨Or.inr (by simp), by simpa using hy⟩
    rw [heq]; exact hL.union hR
  have hShigh_comp : IsCompact Shigh := by
    have hL : IsCompact ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc (1 / 2 : ℝ) 1) :=
      isCompact_Icc.image (by fun_prop)
    have hR : IsCompact ((fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) '' Icc (1 / 2 : ℝ) 1) :=
      isCompact_Icc.image (by fun_prop)
    have heq : Shigh = ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc (1 / 2 : ℝ) 1) ∪
        ((fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) '' Icc (1 / 2 : ℝ) 1) := by
      ext z
      simp only [Shigh, Set.mem_ofPred_eq, mem_union, mem_image]
      constructor
      · rintro ⟨h0 | h1, hy⟩
        · exact Or.inl ⟨z.im, hy, Complex.ext (by simp [h0]) (by simp)⟩
        · exact Or.inr ⟨z.im, hy, Complex.ext (by simp [h1]) (by simp)⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨Or.inl (by simp), by simpa using hy⟩
        · exact ⟨Or.inr (by simp), by simpa using hy⟩
    rw [heq]; exact hL.union hR
  have hdisj₁ : Disjoint (B ∪ Slow) (T ∪ K) := by
    rw [disjoint_union_left]
    refine ⟨hdisj, Set.disjoint_left.mpr fun z hzS hzTK ↦ ?_⟩
    rcases hzTK with hzT | hzK
    · have := hT_side z hzT hzS.1; linarith [hzS.2.2]
    · have := hK_side z hzK
      rcases hzS.1 with h0 | h1 <;> linarith [this.1, this.2]
  have hdisj₂ : Disjoint B Shigh := Set.disjoint_left.mpr fun z hzB hzS ↦ by
    have := hB_side z hzB hzS.1; linarith [hzS.2.1]
  obtain ⟨δ₁, hδ₁, hdist₁⟩ := exists_pos_dist_of_isCompact_disjoint
    (hB_comp.union hSlow_comp) (hT_comp.union hK_comp) hdisj₁
  obtain ⟨δ₂, hδ₂, hdist₂⟩ := exists_pos_dist_of_isCompact_disjoint
    hB_comp hShigh_comp hdisj₂
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN_ge, hdiam_lt⟩ : ∃ N : ℕ, 2 ≤ N ∧ 1 / (N : ℝ) + 1 / (2 * N : ℝ) < δ := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ)
    refine ⟨max N0 2, le_max_right N0 2, ?_⟩
    have hN_pos : (0 : ℝ) < (max N0 2 : ℕ) := by
      have : 2 ≤ max N0 2 := le_max_right N0 2; positivity
    have hN_gt : 2 / δ < ((max N0 2 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 2)
    have h1 : 2 < ((max N0 2 : ℕ) : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
    have h2 : 1 / ((max N0 2 : ℕ) : ℝ) + 1 / (2 * ((max N0 2 : ℕ) : ℝ)) =
        3 / (2 * ((max N0 2 : ℕ) : ℝ)) := by field_simp; ring
    rw [h2, div_lt_iff₀ (by positivity)]
    linarith
  have hN_pos : 0 < N := by omega
  have hNposR : (0 : ℝ) < N := by positivity
  let B' : Set ℂ :=
    B ∪ ((fun y : ℝ ↦ (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2 - 1 / (4 * N : ℝ)))
      ∪ ((fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) '' Icc (0 : ℝ) (1 / 2 - 1 / (4 * N : ℝ)))
  have hB'_sub : B' ⊆ B ∪ Slow := by
    intro z hz
    rcases hz with (hzB | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact Or.inl hzB
    · exact Or.inr ⟨Or.inl (by simp), by
        have hpos : (0 : ℝ) < 1 / (4 * N : ℝ) := by positivity
        simpa using (⟨hy.1, by linarith [hy.2]⟩ : y ∈ Icc (0 : ℝ) (1 / 2))⟩
    · exact Or.inr ⟨Or.inr (by simp), by
        have hpos : (0 : ℝ) < 1 / (4 * N : ℝ) := by positivity
        simpa using (⟨hy.1, by linarith [hy.2]⟩ : y ∈ Icc (0 : ℝ) (1 / 2))⟩
  let Cell := Fin (2 * N) × Fin (2 * N)
  let UB : Set Cell := {q | (sqBrick N N q.1 q.2 ∩ B').Nonempty}
  have hUB_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      sqBrickId j₁.val r.val = sqBrickId j₂.val r.val → ((j₁, r) ∈ UB ↔ (j₂, r) ∈ UB) := by
    intro j₁ j₂ r hid
    have hbeq : sqBrick N N j₁ r = sqBrick N N j₂ r := by
      ext z; simp only [sqBrick, mem_iUnion, hid]
    change (sqBrick N N j₁ r ∩ B').Nonempty ↔ (sqBrick N N j₂ r ∩ B').Nonempty
    rw [hbeq]
  have hbot_UB : ∀ j : Fin (2 * N), (j, ⟨0, by omega⟩) ∈ UB := by
    intro j
    let x : ℝ := (j.val : ℝ) / (2 * N)
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
      exact_mod_cast j.isLt.le
    refine ⟨(x : ℂ), sqCell_subset_sqBrick N N j ⟨0, by omega⟩ ?_, Or.inl (Or.inl (hbot x hxIcc))⟩
    dsimp only [sqCell, Set.mem_ofPred_eq]
    refine ⟨⟨by rw [Complex.ofReal_re], by
        rw [Complex.ofReal_re]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩,
      ⟨by simp, by simp⟩⟩
  have htop_notUB : ∀ j : Fin (2 * N), (j, ⟨2 * N - 1, by omega⟩) ∉ UB := by
    intro j ⟨z, hzBrick, hzB'⟩
    let x : ℝ := (j.val : ℝ) / (2 * N)
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
      exact_mod_cast j.isLt.le
    have hwT : (x : ℂ) + Complex.I ∈ T := htop x hxIcc
    have hwCell : (x : ℂ) + Complex.I ∈ sqCell N N j ⟨2 * N - 1, by omega⟩ := by
      have h1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / (2 * N : ℝ) = 1 := by
        have : ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) := by
          exact_mod_cast (by omega : 2 * N - 1 + 1 = 2 * N)
        rw [this]; exact div_self (by positivity)
      have hlo : ((2 * N - 1 : ℕ) : ℝ) / (2 * N : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
        exact_mod_cast Nat.sub_le (2 * N) 1
      dsimp only [sqCell, Set.mem_ofPred_eq]
      refine ⟨⟨by simp only [add_re, ofReal_re, I_re, add_zero]; exact le_rfl, by
          simp only [add_re, ofReal_re, I_re, add_zero]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩,
        ⟨by simp [hlo], by simp [h1]⟩⟩
    have hd1 : δ₁ ≤ dist z ((x : ℂ) + Complex.I) := hdist₁ z (hB'_sub hzB') _ (Or.inl hwT)
    have hd2 : dist z ((x : ℂ) + Complex.I) ≤ 1 / (N : ℝ) + 1 / (2 * N : ℝ) :=
      dist_le_of_mem_sqBrick hN_pos hN_pos hzBrick (sqCell_subset_sqBrick N N _ _ hwCell)
    linarith [min_le_left δ₁ δ₂]
  let stepRel : Cell → Cell → Prop := fun p q ↦ sqCellAdj p q ∧ p ∉ UB ∧ q ∉ UB
  let Wtop : Set Cell :=
    {q | Relation.ReflTransGen stepRel (⟨0, by omega⟩, ⟨2 * N - 1, by omega⟩) q}
  have htop_Wtop : ∀ j : Fin (2 * N), (j, ⟨2 * N - 1, by omega⟩) ∈ Wtop := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨Or.inr ⟨rfl, Or.inl rfl⟩, htop_notUB ⟨j, by omega⟩, htop_notUB ⟨j + 1, hj⟩⟩
  have hside_low_UB : ∀ (j r : Fin (2 * N)),
      (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → (j, r) ∈ UB := by
    intro j r hj hr
    let y : ℝ := (r.val : ℝ) / (2 * N)
    have hr_le : y ≤ 1 / 2 - 1 / (4 * N : ℝ) := by
      have hr1 : (r.val : ℝ) ≤ (N : ℝ) - 1 := by
        have h' : (r.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : r.val + 1 ≤ N)
        linarith
      have h1 : y ≤ ((N : ℝ) - 1) / (2 * N) := div_le_div_of_nonneg_right hr1 (by positivity)
      have h2 : ((N : ℝ) - 1) / (2 * N) = 1 / 2 - 1 / (2 * N : ℝ) := by field_simp
      have h3 : 1 / (4 * N : ℝ) ≤ 1 / (2 * N : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hyIcc : y ∈ Icc (0 : ℝ) (1 / 2 - 1 / (4 * N : ℝ)) := ⟨by positivity, hr_le⟩
    rcases hj with hj0 | hj1
    · refine ⟨(y : ℂ) * Complex.I, sqCell_subset_sqBrick N N j r ?_,
        Or.inl (Or.inr ⟨y, hyIcc, rfl⟩)⟩
      dsimp only [sqCell, Set.mem_ofPred_eq]
      refine ⟨⟨by simp [hj0], by simp [hj0]⟩,
        ⟨by simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
            exact le_rfl, by
          simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
    · refine ⟨(1 : ℂ) + (y : ℂ) * Complex.I, sqCell_subset_sqBrick N N j r ?_,
        Or.inr ⟨y, hyIcc, rfl⟩⟩
      have h1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / (2 * N : ℝ) = 1 := by
        have h' : ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) := by
          exact_mod_cast (by omega : 2 * N - 1 + 1 = 2 * N)
        rw [h']; exact div_self (by positivity)
      have hlo : ((2 * N - 1 : ℕ) : ℝ) / (2 * N : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
        exact_mod_cast Nat.sub_le (2 * N) 1
      dsimp only [sqCell, Set.mem_ofPred_eq]
      refine ⟨⟨by simp [hj1, hlo], by simp [hj1, h1]⟩,
        ⟨by simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
              mul_zero, add_zero, zero_add]
            exact le_rfl, by
          simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
            add_zero, zero_add]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
  have hside_high_notUB : ∀ (j r : Fin (2 * N)),
      (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → (j, r) ∉ UB := by
    intro j r hj hr ⟨z, hzBrick, hzB'⟩
    have hz_im : 1 / 2 ≤ z.im := by
      simp only [sqBrick, mem_iUnion] at hzBrick
      obtain ⟨_, _, hzCell⟩ := hzBrick
      have h1 : (N : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr
      have h2 : (1 / 2 : ℝ) = (N : ℝ) / (2 * N) := by field_simp
      linarith [hzCell.2.1, div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * N)]
    rcases hzB' with (hzB | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    swap
    · simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at hz_im
      linarith [hy.2, (show (0 : ℝ) < 1 / (4 * N : ℝ) by positivity)]
    swap
    · simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add] at hz_im
      linarith [hy.2, (show (0 : ℝ) < 1 / (4 * N : ℝ) by positivity)]
    · let y : ℝ := (r.val : ℝ) / (2 * N)
      let w : ℂ := (if j.val = 0 then (0 : ℂ) else (1 : ℂ)) + (y : ℂ) * Complex.I
      have hy_ge : (1 / 2 : ℝ) ≤ y := by
        have : (N : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr
        have h2 : (1 / 2 : ℝ) = (N : ℝ) / (2 * N) := by field_simp
        linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * N)]
      have hy_le : y ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
        exact_mod_cast r.isLt.le
      have hwS : w ∈ Shigh := by
        dsimp only [Shigh, Set.mem_ofPred_eq, w]
        split_ifs
        · exact ⟨Or.inl (by simp),
            by rw [show ((0 : ℂ) + (y : ℂ) * Complex.I).im = y by simp]; exact ⟨hy_ge, hy_le⟩⟩
        · exact ⟨Or.inr (by simp),
            by rw [show ((1 : ℂ) + (y : ℂ) * Complex.I).im = y by simp]; exact ⟨hy_ge, hy_le⟩⟩
      have hwCell : w ∈ sqCell N N j r := by
        dsimp only [sqCell, Set.mem_ofPred_eq, w]
        rcases hj with hj0 | hj1
        · simp only [hj0, ↓reduceIte, zero_add]
          refine ⟨⟨by simp, by simp⟩,
            ⟨by simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
                exact le_rfl, by
              simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
        · have hne0 : j.val ≠ 0 := by omega
          simp only [hne0, ↓reduceIte]
          have h1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / (2 * N : ℝ) = 1 := by
            have h' : ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) := by
              exact_mod_cast (by omega : 2 * N - 1 + 1 = 2 * N)
            rw [h']; exact div_self (by positivity)
          have hlo : ((2 * N - 1 : ℕ) : ℝ) / (2 * N : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
            exact_mod_cast Nat.sub_le (2 * N) 1
          refine ⟨⟨by simp [hj1, hlo], by simp [hj1, h1]⟩,
            ⟨by simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
                  mul_zero, add_zero, zero_add]
                exact le_rfl, by
              simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
                mul_zero, add_zero, zero_add]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩⟩
      have hd1 := hdist₂ z hzB w hwS
      have hd2 :=
        dist_le_of_mem_sqBrick hN_pos hN_pos hzBrick (sqCell_subset_sqBrick N N _ _ hwCell)
      linarith [min_le_right δ₁ δ₂]
  have hside_high_Wtop : ∀ (j r : Fin (2 * N)),
      (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → (j, r) ∈ Wtop := by
    intro j ⟨r, hr⟩ hj hrN
    suffices hdesc : ∀ d, r + d = 2 * N - 1 → (j, ⟨r, hr⟩) ∈ Wtop from
      hdesc (2 * N - 1 - r) (by omega)
    intro d
    induction d generalizing r with
    | zero =>
      intro hd
      have hrEq : (⟨r, hr⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := Fin.ext (by omega)
      rw [hrEq]; exact htop_Wtop j
    | succ d ih =>
      intro hd
      have habove : (j, ⟨r + 1, by omega⟩) ∈ Wtop :=
        ih (r + 1) (by omega) (by dsimp at hrN ⊢; omega) (by omega)
      exact Relation.ReflTransGen.tail habove
        ⟨Or.inl ⟨rfl, Or.inr rfl⟩,
         hside_high_notUB j ⟨r + 1, by omega⟩ hj (by dsimp at hrN ⊢; omega),
         hside_high_notUB j ⟨r, hr⟩ hj hrN⟩
  have hWtop_notUB : ∀ {q}, q ∈ Wtop → q ∉ UB := by
    intro q hq
    induction hq with
    | refl => exact htop_notUB ⟨0, by omega⟩
    | tail _ hstep => exact hstep.2.2
  have hWtop_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      sqBrickId j₁.val r.val = sqBrickId j₂.val r.val → ((j₁, r) ∈ Wtop ↔ (j₂, r) ∈ Wtop) := by
    intro j₁ j₂ r hid
    by_cases heq : j₁ = j₂
    · subst heq; rfl
    · have hadj : sqCellAdj (j₁, r) (j₂, r) := by
        right; refine ⟨rfl, ?_⟩
        unfold sqBrickId at hid
        have hne : j₁.val ≠ j₂.val := fun h ↦ heq (Fin.ext h)
        dsimp
        split_ifs at hid <;> omega
      constructor
      · intro h1
        exact Relation.ReflTransGen.tail h1
          ⟨hadj, hWtop_notUB h1, by rw [← hUB_brick hid]; exact hWtop_notUB h1⟩
      · intro h2
        exact Relation.ReflTransGen.tail h2
          ⟨sqCellAdj_symm hadj, hWtop_notUB h2, by rw [hUB_brick hid]; exact hWtop_notUB h2⟩
  let col : Fin (2 * N) → Fin (2 * N) → Bool := fun j r ↦ decide ((j, r) ∉ Wtop)
  have hcol_brick : ∀ {j₁ j₂ r : Fin (2 * N)},
      sqBrickId j₁.val r.val = sqBrickId j₂.val r.val → col j₁ r = col j₂ r := by
    intro j₁ j₂ r hid
    simp only [col, hWtop_brick hid]
  have hcol_bot : ∀ j : Fin (2 * N), col j ⟨0, by omega⟩ = true := fun j ↦ by
    simp only [col, decide_eq_true_eq]
    intro hW; exact hWtop_notUB hW (hbot_UB j)
  have hcol_top : ∀ j : Fin (2 * N), col j ⟨2 * N - 1, by omega⟩ = false := fun j ↦ by
    simp only [col, decide_eq_false_iff_not, not_not]
    exact htop_Wtop j
  have hcol_side_low : ∀ (j r : Fin (2 * N)),
      (j.val = 0 ∨ j.val = 2 * N - 1) → r.val < N → col j r = true := fun j r hj hr ↦ by
    simp only [col, decide_eq_true_eq]
    intro hW; exact hWtop_notUB hW (hside_low_UB j r hj hr)
  have hcol_side_high : ∀ (j r : Fin (2 * N)),
      (j.val = 0 ∨ j.val = 2 * N - 1) → N ≤ r.val → col j r = false := fun j r hj hr ↦ by
    simp only [col, decide_eq_false_iff_not, not_not]
    exact hside_high_Wtop j r hj hr
  obtain ⟨γ, hγ_inj, hγ_open, hγ_sep⟩ :=
    sqPath_of_col hN_ge col hcol_brick hcol_bot hcol_top hcol_side_low hcol_side_high
  refine ⟨γ, hγ_inj, hγ_open, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨t, rfl⟩ hzBTK
  obtain ⟨c₁, c₂, hadj, hcol, h1, h2⟩ := hγ_sep t
  have hpair : (c₁ ∈ Wtop ∧ c₂ ∈ UB) ∨ (c₂ ∈ Wtop ∧ c₁ ∈ UB) := by
    by_cases hW1 : c₁ ∈ Wtop
    · left; refine ⟨hW1, ?_⟩
      have hW2 : c₂ ∉ Wtop := fun hW2 ↦ hcol (by simp [col, hW1, hW2])
      by_contra hnotUB2
      exact hW2 (Relation.ReflTransGen.tail hW1 ⟨hadj, hWtop_notUB hW1, hnotUB2⟩)
    · right
      have hW2 : c₂ ∈ Wtop := by by_contra hW2; exact hcol (by simp [col, hW1, hW2])
      refine ⟨hW2, ?_⟩
      by_contra hnotUB1
      exact hW1 (Relation.ReflTransGen.tail hW2 ⟨sqCellAdj_symm hadj, hWtop_notUB hW2, hnotUB1⟩)
  have hkill : ∀ cW cX : Cell, cW ∈ Wtop → cX ∈ UB →
      γ t ∈ sqCell N N cW.1 cW.2 → γ t ∈ sqCell N N cX.1 cX.2 → False := by
    intro cW cX hW hX hzW hzX
    rcases hzBTK with (hzB | hzT) | hzK
    · exact hWtop_notUB hW ⟨γ t, sqCell_subset_sqBrick N N _ _ hzW, Or.inl (Or.inl hzB)⟩
    · obtain ⟨w, hwBr, hwB'⟩ := hX
      have hd1 := hdist₁ w (hB'_sub hwB') (γ t) (Or.inl hzT)
      have hd2 := dist_le_of_mem_sqBrick hN_pos hN_pos hwBr (sqCell_subset_sqBrick N N _ _ hzX)
      linarith [min_le_left δ₁ δ₂]
    · obtain ⟨w, hwBr, hwB'⟩ := hX
      have hd1 := hdist₁ w (hB'_sub hwB') (γ t) (Or.inr hzK)
      have hd2 := dist_le_of_mem_sqBrick hN_pos hN_pos hwBr (sqCell_subset_sqBrick N N _ _ hzX)
      linarith [min_le_left δ₁ δ₂]
  rcases hpair with ⟨hW, hX⟩ | ⟨hW, hX⟩
  · exact hkill c₁ c₂ hW hX h1 h2
  · exact hkill c₂ c₁ hW hX h2 h1

private def shearMid (yL yR x : ℝ) : ℝ :=
  (1 - max 0 (min 1 x)) * yL + max 0 (min 1 x) * yR

private def shearFwdY (yL yR x y : ℝ) : ℝ :=
  if y ≤ 1 / 2 then 2 * shearMid yL yR x * y
  else 1 - 2 * (1 - shearMid yL yR x) * (1 - y)

private def shearInvY (yL yR x y : ℝ) : ℝ :=
  if y ≤ shearMid yL yR x then y / (2 * shearMid yL yR x)
  else 1 - (1 - y) / (2 * (1 - shearMid yL yR x))

/-- Global piecewise-linear vertical shear homeomorphism of `ℂ` fixing `y = 0` and `y = 1`
pointwise and mapping `(0, 1/2) ↦ (0, yL)` and `(1, 1/2) ↦ (1, yR)`. -/
private def verticalShearHomeo {yL yR : ℝ} (hyL : yL ∈ Ioo (0 : ℝ) 1) (hyR : yR ∈ Ioo (0 : ℝ) 1) :
    ℂ ≃ₜ ℂ := by
  have hm_pos : ∀ x, 0 < shearMid yL yR x := fun x ↦ by
    have h0 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left _ _
    have h1 : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hmin : min yL yR ≤ shearMid yL yR x := by
      dsimp [shearMid]; nlinarith [min_le_left yL yR, min_le_right yL yR]
    linarith [lt_min hyL.1 hyR.1]
  have hm_lt1 : ∀ x, shearMid yL yR x < 1 := fun x ↦ by
    have h0 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left _ _
    have h1 : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hmax : shearMid yL yR x ≤ max yL yR := by
      dsimp [shearMid]; nlinarith [le_max_left yL yR, le_max_right yL yR]
    linarith [max_lt hyL.2 hyR.2]
  have hm_cont : Continuous (shearMid yL yR) := by unfold shearMid; fun_prop
  have hfwd_cont :
      Continuous (fun z : ℂ ↦ (z.re : ℂ) + (shearFwdY yL yR z.re z.im : ℂ) * Complex.I) := by
    refine Complex.continuous_ofReal.comp Complex.continuous_re |>.add ?_
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    unfold shearFwdY
    refine Continuous.if_le (by fun_prop) (by fun_prop) Complex.continuous_im continuous_const ?_
    intro z hz; simp [hz]; ring
  have hinv_cont :
      Continuous (fun z : ℂ ↦ (z.re : ℂ) + (shearInvY yL yR z.re z.im : ℂ) * Complex.I) := by
    refine Complex.continuous_ofReal.comp Complex.continuous_re |>.add ?_
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
    unfold shearInvY
    refine Continuous.if_le ?_ ?_ Complex.continuous_im (hm_cont.comp Complex.continuous_re) ?_
    · exact Complex.continuous_im.div (continuous_const.mul (hm_cont.comp Complex.continuous_re))
        (fun z ↦ ne_of_gt (by linarith [hm_pos z.re]))
    · exact continuous_const.sub ((continuous_const.sub Complex.continuous_im).div
        (continuous_const.mul (continuous_const.sub (hm_cont.comp Complex.continuous_re)))
        (fun z ↦ ne_of_gt (by linarith [hm_lt1 z.re])))
    · intro z hz
      have hmp := hm_pos z.re
      have hm1 := hm_lt1 z.re
      rw [hz]; field_simp; ring
  exact
    { toFun := fun z ↦ (z.re : ℂ) + (shearFwdY yL yR z.re z.im : ℂ) * Complex.I
      invFun := fun z ↦ (z.re : ℂ) + (shearInvY yL yR z.re z.im : ℂ) * Complex.I
      left_inv := fun z ↦ by
        apply Complex.ext
        · simp
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          have hmp := hm_pos z.re; have hm1 := hm_lt1 z.re
          dsimp [shearFwdY, shearInvY]
          split_ifs with h1 h2 h2
          · field_simp
          · exfalso; exact h2 (by nlinarith)
          · exfalso
            linarith [show 1 - 2 * (1 - shearMid yL yR z.re) * (1 - z.im) > shearMid yL yR z.re by
              nlinarith]
          · field_simp; ring
      right_inv := fun z ↦ by
        apply Complex.ext
        · simp
        · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          have hmp := hm_pos z.re; have hm1 := hm_lt1 z.re
          dsimp [shearFwdY, shearInvY]
          split_ifs with h1 h2 h2
          · field_simp
          · exfalso
            have : z.im / (2 * shearMid yL yR z.re) ≤ 1 / 2 :=
              (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
            exact h2 this
          · exfalso
            have : (1 - z.im) / (2 * (1 - shearMid yL yR z.re)) < 1 / 2 :=
              (div_lt_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
            linarith
          · field_simp; ring
      continuous_toFun := hfwd_cont
      continuous_invFun := hinv_cont }

private lemma verticalShearHomeo_apply {yL yR : ℝ} (hyL : yL ∈ Ioo (0 : ℝ) 1)
    (hyR : yR ∈ Ioo (0 : ℝ) 1) (z : ℂ) :
    verticalShearHomeo hyL hyR z = (z.re : ℂ) + (shearFwdY yL yR z.re z.im : ℂ) * Complex.I :=
  rfl

/-- **Unit-square brick-wall separation**: given compact sets `B, T, K ⊆ ℂ` with bottom edge in
`B`, top edge in `T`, `B` meeting `{0, 1} × ℝ` only at `y = 0`, `T` meeting `{0, 1} × ℝ` only at
`y = 1`, `K` disjoint from `{0, 1} × ℝ`, and `Disjoint B (T ∪ K)`, for any `yL, yR ∈ (0, 1)`
there exists an injective path from `(0, yL)` to `(1, yR)` through `(0, 1)²` disjoint from
`B ∪ T ∪ K`. -/
theorem exists_simple_path_unitSquare_disjoint {B T K : Set ℂ}
    (hB_comp : IsCompact B) (hT_comp : IsCompact T) (hK_comp : IsCompact K)
    (hbot : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ B)
    (htop : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) + Complex.I ∈ T)
    (hB_side : ∀ z ∈ B, z.re = 0 ∨ z.re = 1 → z.im = 0)
    (hT_side : ∀ z ∈ T, z.re = 0 ∨ z.re = 1 → z.im = 1)
    (hK_side : ∀ z ∈ K, z.re ∈ Ioo (0 : ℝ) 1)
    (hdisj : Disjoint B (T ∪ K))
    {yL yR : ℝ} (hyL : yL ∈ Ioo (0 : ℝ) 1) (hyR : yR ∈ Ioo (0 : ℝ) 1) :
    ∃ γ : Path ((yL : ℂ) * Complex.I) (1 + (yR : ℂ) * Complex.I),
      Function.Injective γ ∧
      (∀ t ∈ Ioo (0 : I) 1, γ t ∈ openUnitSquare) ∧
      Disjoint (range γ) (B ∪ T ∪ K) := by
  let Φ := verticalShearHomeo hyL hyR
  have hΦ_re : ∀ z, (Φ z).re = z.re := fun z ↦ by
    rw [show Φ z = verticalShearHomeo hyL hyR z from rfl, verticalShearHomeo_apply]; simp
  have hΦ_im : ∀ z, (Φ z).im = shearFwdY yL yR z.re z.im := fun z ↦ by
    rw [show Φ z = verticalShearHomeo hyL hyR z from rfl, verticalShearHomeo_apply]; simp
  have hΦ_bot : ∀ x : ℝ, Φ (x : ℂ) = (x : ℂ) := fun x ↦ by
    apply Complex.ext
    · rw [hΦ_re]
    · rw [hΦ_im]; simp [shearFwdY]
  have hΦ_top : ∀ x : ℝ, Φ ((x : ℂ) + Complex.I) = (x : ℂ) + Complex.I := fun x ↦ by
    apply Complex.ext
    · rw [hΦ_re]
    · rw [hΦ_im]
      simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add,
        shearFwdY, show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, sub_self, mul_zero, sub_zero]
  have hΦ_symm_re : ∀ z, (Φ.symm z).re = z.re := fun z ↦ by
    have := hΦ_re (Φ.symm z); simpa using this.symm
  have hΦ_open : ∀ z ∈ openUnitSquare, Φ z ∈ openUnitSquare := by
    intro z hz
    rw [mem_openUnitSquare_iff] at hz ⊢
    refine ⟨by rw [hΦ_re]; exact hz.1, ?_⟩
    rw [hΦ_im]
    have hc : max (0 : ℝ) (min 1 z.re) = z.re := by
      rw [min_eq_right hz.1.2.le, max_eq_right hz.1.1.le]
    have hm0 : 0 < shearMid yL yR z.re := by
      have hmin : min yL yR ≤ shearMid yL yR z.re := by
        dsimp [shearMid]; rw [hc]; nlinarith [hz.1.1, hz.1.2, min_le_left yL yR, min_le_right yL yR]
      linarith [lt_min hyL.1 hyR.1]
    have hm1 : shearMid yL yR z.re < 1 := by
      have hmax : shearMid yL yR z.re ≤ max yL yR := by
        dsimp [shearMid]; rw [hc]; nlinarith [hz.1.1, hz.1.2, le_max_left yL yR, le_max_right yL yR]
      linarith [max_lt hyL.2 hyR.2]
    dsimp [shearFwdY]
    split_ifs with h
    · exact ⟨by nlinarith [hz.2.1], by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith [hz.2.2]⟩
  have hΦ_src : Φ ((1 / 2 : ℝ) * Complex.I) = (yL : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hΦ_re]; simp
    · rw [hΦ_im]; simp [shearFwdY, shearMid]; ring
  have hΦ_tgt : Φ (1 + (1 / 2 : ℝ) * Complex.I) = 1 + (yR : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hΦ_re]; simp
    · rw [hΦ_im]; simp [shearFwdY, shearMid]; ring
  have hB' : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ Φ.symm '' B := fun x hx ↦
    ⟨(x : ℂ), hbot x hx, by conv_lhs => rw [← hΦ_bot x]; exact Φ.symm_apply_apply _⟩
  have hT' : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) + Complex.I ∈ Φ.symm '' T := fun x hx ↦
    ⟨(x : ℂ) + Complex.I, htop x hx, by
      conv_lhs => rw [← hΦ_top x]
      exact Φ.symm_apply_apply _⟩
  have hB'_side : ∀ z ∈ Φ.symm '' B, z.re = 0 ∨ z.re = 1 → z.im = 0 := by
    rintro z ⟨w, hwB, rfl⟩ hzre
    have hwre : w.re = 0 ∨ w.re = 1 := by rwa [hΦ_symm_re] at hzre
    have hwim : w.im = 0 := hB_side w hwB hwre
    have hweq : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hwim])
    have : Φ.symm w = (w.re : ℂ) := by
      rw [← Φ.symm_apply_apply (w.re : ℂ), hΦ_bot w.re, ← hweq]
    rw [this]; simp
  have hT'_side : ∀ z ∈ Φ.symm '' T, z.re = 0 ∨ z.re = 1 → z.im = 1 := by
    rintro z ⟨w, hwT, rfl⟩ hzre
    have hwre : w.re = 0 ∨ w.re = 1 := by rwa [hΦ_symm_re] at hzre
    have hwim : w.im = 1 := hT_side w hwT hwre
    have hweq : w = (w.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [hwim])
    have : Φ.symm w = (w.re : ℂ) + Complex.I := by
      rw [← Φ.symm_apply_apply ((w.re : ℂ) + Complex.I), hΦ_top w.re, ← hweq]
    rw [this]; simp
  have hK'_side : ∀ z ∈ Φ.symm '' K, z.re ∈ Ioo (0 : ℝ) 1 := by
    rintro z ⟨w, hwK, rfl⟩; rw [hΦ_symm_re]; exact hK_side w hwK
  have hdisj' : Disjoint (Φ.symm '' B) (Φ.symm '' T ∪ Φ.symm '' K) := by
    rw [← Set.image_union]
    exact Set.disjoint_image_of_injective Φ.symm.injective hdisj
  obtain ⟨γ₀, hγ₀_inj, hγ₀_open, hγ₀_disj⟩ := exists_simple_path_unitSquare_half
    (hB_comp.image Φ.symm.continuous) (hT_comp.image Φ.symm.continuous)
    (hK_comp.image Φ.symm.continuous) hB' hT' hB'_side hT'_side hK'_side hdisj'
  let γ : Path ((yL : ℂ) * Complex.I) (1 + (yR : ℂ) * Complex.I) :=
    (γ₀.map Φ.continuous).cast hΦ_src.symm hΦ_tgt.symm
  refine ⟨γ, fun s t h ↦ hγ₀_inj (Φ.injective h),
    fun t ht ↦ hΦ_open _ (hγ₀_open t ht), ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨t, rfl⟩ hz
  have hmem : γ₀ t ∈ Φ.symm '' B ∪ Φ.symm '' T ∪ Φ.symm '' K := by
    rcases hz with (h | h) | h
    · exact Or.inl (Or.inl ⟨γ t, h, Φ.symm_apply_apply _⟩)
    · exact Or.inl (Or.inr ⟨γ t, h, Φ.symm_apply_apply _⟩)
    · exact Or.inr ⟨γ t, h, Φ.symm_apply_apply _⟩
  exact Set.disjoint_left.mp hγ₀_disj (mem_range_self t) hmem

end UnitSquareBrickWall

end TopologicalSpace
