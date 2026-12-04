/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.Automorphism
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Rank-2 Abstract Polytopes and Dihedral Automorphism Groups

This module develops the theory of rank-$2$ abstract polytopes (polygons and apeirogons) following
McMullen and Schulte (*Abstract Regular Polytopes*, Ch. 2A–2B).

Every rank-$2$ abstract polytope $Q$ is regular, and its automorphism group `Aut Q` is isomorphic
to `DihedralGroup (Nat.card {v : Q | rank Q v = 0})` (where `Nat.card = 0` corresponds to the
infinite dihedral group `DihedralGroup 0` for the apeirogon).

## Main definitions

- `PaperLib.AbstractPolytope.polygonOrder`: extended vertex count of a rank-$2$ polytope in `ℕ∞`.
- `PaperLib.AbstractPolytope.step01`, `PaperLib.AbstractPolytope.step10`,
  `PaperLib.AbstractPolytope.step01Equiv`, `PaperLib.AbstractPolytope.evenWalk`,
  `PaperLib.AbstractPolytope.oddWalk`: alternating flag walk along the polygon cycle.
- `PaperLib.AbstractPolytope.rankTwoRefl`: distinguished involutions fixing all faces of a flag
  except rank `i`.

## Main results

- `PaperLib.AbstractPolytope.two_le_polygonOrder`,
  `PaperLib.AbstractPolytope.encard_edges_eq_polygonOrder`: lower bound on vertex count and
  vertex-edge duality.
- `PaperLib.AbstractPolytope.rank2_walk_covers`,
  `PaperLib.AbstractPolytope.rank2_walk_disjoint_even_odd`: coverage and disjointness of even
  and odd alternating flag walks.
- `PaperLib.AbstractPolytope.exists_aut_of_rank_two`,
  `PaperLib.AbstractPolytope.isRegular_of_rank_two`: regularity of every rank-$2$ abstract
  polytope.
- `PaperLib.AbstractPolytope.orderOf_r₀_mul_r₁`,
  `PaperLib.AbstractPolytope.aut_rank_two_mulEquiv_dihedralGroup`: order of rotation `r₀ * r₁`
  and isomorphism `Aut Q ≃* DihedralGroup p`.
- `PaperLib.AbstractPolytope.even_polygonOrder_of_not_mem`,
  `PaperLib.AbstractPolytope.closure_eq_top_of_adj_zero_face_ne`: halving and generation lemmas
  for dihedral subgroups of rank-$2$ sections.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 2A–2B.
-/

public section

namespace PaperLib.AbstractPolytope

/-- The order (number of vertices, in `ℕ∞`) of a rank-2 abstract polytope. -/
noncomputable def polygonOrder (Q : Type*) [PartialOrder Q] [BoundedOrder Q]
    [IsAbstractPolytope Q 2] : ℕ∞ :=
  Set.encard {v : Q | rank Q v = 0}

theorem polygonOrder_def (Q : Type*) [PartialOrder Q] [BoundedOrder Q]
    [IsAbstractPolytope Q 2] :
    polygonOrder Q = Set.encard {v : Q | rank Q v = 0} := by
  unfold polygonOrder
  rfl

section RankTwoSteps

variable {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [IsAbstractPolytope Q 2]

/-- Every rank-2 abstract polytope has at least two vertices. -/
theorem two_le_polygonOrder : 2 ≤ polygonOrder Q := by
  obtain ⟨Φ⟩ := nonempty_flag (P := Q)
  let Ψ := Φ.adj 0
  have hne : Φ.face 0 ≠ Ψ.face 0 := (Φ.face_adj_self_ne 0).symm
  have hv1 : Φ.face 0 ∈ {v : Q | rank Q v = 0} := Φ.rank_face 0
  have hv2 : Ψ.face 0 ∈ {v : Q | rank Q v = 0} := Ψ.rank_face 0
  have hsub : ({Φ.face 0, Ψ.face 0} : Set Q) ⊆ {v : Q | rank Q v = 0} := by
    rintro x (rfl | rfl) <;> assumption
  have hcard : ({Φ.face 0, Ψ.face 0} : Set Q).encard = 2 := Set.encard_pair hne
  exact hcard ▸ Set.encard_le_encard hsub

/-- Alternating step `Λ ↦ (Λ.adj 0).adj 1` along the flag cycle of a rank-2 polytope. -/
@[expose]
noncomputable def step01 (Λ : Flag Q) : Flag Q :=
  (Λ.adj 0).adj 1

/-- The inverse alternating step `Λ ↦ (Λ.adj 1).adj 0`. -/
@[expose]
noncomputable def step10 (Λ : Flag Q) : Flag Q :=
  (Λ.adj 1).adj 0

@[simp]
theorem step10_step01 (Λ : Flag Q) : step10 (step01 Λ) = Λ := by
  simp [step10, step01]

@[simp]
theorem step01_step10 (Λ : Flag Q) : step01 (step10 Λ) = Λ := by
  simp [step10, step01]

end RankTwoSteps

/-- Equivalence `Equiv.Perm (Flag Q)` induced by `step01`. -/
@[expose]
noncomputable def step01Equiv (Q : Type*) [PartialOrder Q] [BoundedOrder Q]
    [IsAbstractPolytope Q 2] : Equiv.Perm (Flag Q) where
  toFun := step01
  invFun := step10
  left_inv := step10_step01
  right_inv := step01_step10

section RankTwo

variable {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [IsAbstractPolytope Q 2]

/-- The even alternating walk `(step01)^k Φ` from a base flag `Φ` in a rank-2 polytope. -/
@[expose]
noncomputable def evenWalk (Φ : Flag Q) (k : ℤ) : Flag Q :=
  ((step01Equiv Q) ^ k) Φ

/-- The odd alternating walk `(evenWalk Φ k).adj 0` in a rank-2 polytope. -/
@[expose]
noncomputable def oddWalk (Φ : Flag Q) (k : ℤ) : Flag Q :=
  (evenWalk Φ k).adj 0

@[simp]
theorem evenWalk_zero (Φ : Flag Q) : evenWalk Φ 0 = Φ :=
  rfl

theorem evenWalk_add (Φ : Flag Q) (a b : ℤ) :
    evenWalk Φ (a + b) = evenWalk (evenWalk Φ b) a := by
  simp only [evenWalk, zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]

@[simp]
theorem evenWalk_one (Φ : Flag Q) : evenWalk Φ 1 = (Φ.adj 0).adj 1 :=
  rfl

@[simp]
theorem evenWalk_neg_one (Φ : Flag Q) : evenWalk Φ (-1) = (Φ.adj 1).adj 0 :=
  rfl

@[simp]
theorem oddWalk_adj_zero (Φ : Flag Q) (k : ℤ) : (oddWalk Φ k).adj 0 = evenWalk Φ k := by
  simp [oddWalk]

@[simp]
theorem evenWalk_adj_zero (Φ : Flag Q) (k : ℤ) : (evenWalk Φ k).adj 0 = oddWalk Φ k :=
  rfl

@[simp]
theorem evenWalk_adj_one (Φ : Flag Q) (k : ℤ) : (evenWalk Φ k).adj 1 = oddWalk Φ (k - 1) := by
  rw [oddWalk, sub_eq_neg_add, evenWalk_add, evenWalk_neg_one, Flag.adj_adj]

@[simp]
theorem oddWalk_adj_one (Φ : Flag Q) (k : ℤ) : (oddWalk Φ k).adj 1 = evenWalk Φ (k + 1) := by
  rw [oddWalk, add_comm, evenWalk_add, evenWalk_one]

private lemma evenWalk_succ (Φ : Flag Q) (n : ℤ) :
    evenWalk Φ (n + 1) = step01 (evenWalk Φ n) := by
  rw [add_comm n 1, evenWalk_add, evenWalk_one]
  rfl

private lemma evenWalk_pred (Φ : Flag Q) (n : ℤ) :
    evenWalk Φ (n - 1) = step10 (evenWalk Φ n) := by
  rw [sub_eq_neg_add, evenWalk_add, evenWalk_neg_one]
  rfl

/-- Every flag of a rank-2 abstract polytope is an even or odd alternating walk from `Φ`. -/
theorem rank2_walk_covers (Φ Ψ : Flag Q) :
    ∃ k : ℤ, Ψ = evenWalk Φ k ∨ Ψ = oddWalk Φ k := by
  obtain ⟨w, hw, _, _⟩ := exists_adjWord_of_stronglyFlagConnected Φ Ψ
  rw [← hw]
  clear hw
  have hgen : ∀ l : List (Fin 2), ∃ k : ℤ,
      Φ.adjWord l = evenWalk Φ k ∨ Φ.adjWord l = oddWalk Φ k := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨0, Or.inl rfl⟩
    | append_singleton l i ih =>
      rcases ih with ⟨k, hk | hk⟩
      · rw [Flag.adjWord_append, Flag.adjWord_singleton, hk]
        fin_cases i
        · exact ⟨k, Or.inr rfl⟩
        · exact ⟨k - 1, Or.inr (evenWalk_adj_one Φ k)⟩
      · rw [Flag.adjWord_append, Flag.adjWord_singleton, hk]
        fin_cases i
        · exact ⟨k, Or.inl (oddWalk_adj_zero Φ k)⟩
        · exact ⟨k + 1, Or.inl (oddWalk_adj_one Φ k)⟩
  exact hgen w

theorem evenWalk_face_one (Φ : Flag Q) (k : ℤ) :
    (evenWalk Φ k).face 1 = (oddWalk Φ k).face 1 := by
  rw [oddWalk, Flag.face_adj_of_ne _ (by decide)]

theorem oddWalk_face_zero (Φ : Flag Q) (k : ℤ) :
    (oddWalk Φ k).face 0 = (evenWalk Φ (k + 1)).face 0 := by
  rw [← oddWalk_adj_one, Flag.face_adj_of_ne _ (by decide)]

/-- Every vertex of a rank-2 polytope occurs as `(evenWalk Φ k).face 0` for some `k : ℤ`. -/
theorem exists_evenWalk_face_zero (Φ : Flag Q) {v : Q} (hv : rank Q v = 0) :
    ∃ k : ℤ, (evenWalk Φ k).face 0 = v := by
  obtain ⟨Ψ, hvΨ⟩ := exists_flag_mem v
  have hΨv : Ψ.face 0 = v := Ψ.face_eq_of_mem hvΨ hv
  rcases rank2_walk_covers Φ Ψ with ⟨k, rfl | rfl⟩
  · exact ⟨k, hΨv⟩
  · exact ⟨k + 1, by rw [← oddWalk_face_zero, hΨv]⟩

/-- Every edge of a rank-2 polytope occurs as `(evenWalk Φ k).face 1` for some `k : ℤ`. -/
theorem exists_evenWalk_face_one (Φ : Flag Q) {e : Q} (he : rank Q e = 1) :
    ∃ k : ℤ, (evenWalk Φ k).face 1 = e := by
  obtain ⟨Ψ, heΨ⟩ := exists_flag_mem e
  have hΨe : Ψ.face 1 = e := Ψ.face_eq_of_mem heΨ he
  rcases rank2_walk_covers Φ Ψ with ⟨k, rfl | rfl⟩
  · exact ⟨k, hΨe⟩
  · exact ⟨k, by rw [evenWalk_face_one, hΨe]⟩

/-- Applying `step01` to `oddWalk Φ y` shifts the walk index back by `1`. -/
theorem step01_oddWalk (Φ : Flag Q) (y : ℤ) :
    step01 (oddWalk Φ y) = oddWalk Φ (y - 1) := by
  change ((oddWalk Φ y).adj 0).adj 1 = oddWalk Φ (y - 1)
  rw [oddWalk_adj_zero, evenWalk_adj_one]

private lemma step10_oddWalk (Φ : Flag Q) (y : ℤ) :
    step10 (oddWalk Φ y) = oddWalk Φ (y + 1) := by
  change ((oddWalk Φ y).adj 1).adj 0 = oddWalk Φ (y + 1)
  rw [oddWalk_adj_one, evenWalk_adj_zero]

private lemma zpow_step01Equiv_oddWalk (Φ : Flag Q) (b m : ℤ) :
    ((step01Equiv Q) ^ m) (oddWalk Φ b) = oddWalk Φ (b - m) := by
  have hnat : ∀ n : ℕ, ((step01Equiv Q) ^ (n : ℤ)) (oddWalk Φ b) = oddWalk Φ (b - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsucc : (n : ℤ) + 1 = 1 + n := by omega
      rw [Nat.cast_succ, hsucc, zpow_add, zpow_one, Equiv.Perm.coe_mul,
        Function.comp_apply, ihn]
      change step01 (oddWalk Φ (b - n)) = oddWalk Φ (b - (1 + n))
      rw [step01_oddWalk]
      congr 1; omega
  have hneg : ∀ n : ℕ, ((step01Equiv Q) ^ (-(n : ℤ))) (oddWalk Φ b) = oddWalk Φ (b + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsucc : -((n : ℤ) + 1) = -1 + -n := by omega
      rw [Nat.cast_succ, hsucc, zpow_add, zpow_neg, zpow_one, Equiv.Perm.coe_mul,
        Function.comp_apply, ihn]
      change step10 (oddWalk Φ (b + n)) = oddWalk Φ (b + (n + 1))
      rw [step10_oddWalk]
      congr 1; omega
  cases m with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [Int.negSucc_eq]
    have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [heq, hneg (n + 1)]
    rfl

/-- Even and odd alternating walks from `Φ` in a rank-2 abstract polytope are disjoint. -/
theorem rank2_walk_disjoint_even_odd (Φ : Flag Q) (a b : ℤ) :
    evenWalk Φ a ≠ oddWalk Φ b := by
  intro heq
  have hpow : ∀ m : ℤ, evenWalk Φ (m + a) = oddWalk Φ (b - m) := by
    intro m
    have h1 : ((step01Equiv Q) ^ m) (evenWalk Φ a) = ((step01Equiv Q) ^ m) (oddWalk Φ b) :=
      congrArg (fun Λ ↦ ((step01Equiv Q) ^ m) Λ) heq
    have hL : ((step01Equiv Q) ^ m) (evenWalk Φ a) = evenWalk Φ (m + a) :=
      (evenWalk_add Φ m a).symm
    rw [hL, zpow_step01Equiv_oddWalk] at h1
    exact h1
  rcases Int.even_or_odd (a + b) with ⟨c, _⟩ | ⟨c, _⟩
  · have h := hpow (c - a)
    have h1 : c - a + a = c := by omega
    have h2 : b - (c - a) = c := by omega
    rw [h1, h2] at h
    exact (evenWalk Φ c).adj_ne_self 0 h.symm
  · have h := hpow (c + 1 - a)
    have h1 : c + 1 - a + a = c + 1 := by omega
    have h2 : b - (c + 1 - a) = c := by omega
    rw [h1, h2, ← oddWalk_adj_one] at h
    exact (oddWalk Φ c).adj_ne_self 1 h

private lemma adjWord_const_one (Λ : Flag Q) (w : List (Fin 2)) (hw : ∀ i ∈ w, i = 1) :
    Λ.adjWord w = Λ ∨ Λ.adjWord w = Λ.adj 1 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w i ih =>
    have hi1 : i = 1 := hw i (List.mem_append_right w (List.mem_singleton_self i))
    have hww : ∀ j ∈ w, j = 1 := fun j hj ↦ hw j (List.mem_append_left [i] hj)
    rcases ih hww with h | h <;> rw [Flag.adjWord_append, Flag.adjWord_singleton, h, hi1]
    · exact Or.inr rfl
    · exact Or.inl (Λ.adj_adj 1)

private lemma adjWord_const_zero (Λ : Flag Q) (w : List (Fin 2)) (hw : ∀ i ∈ w, i = 0) :
    Λ.adjWord w = Λ ∨ Λ.adjWord w = Λ.adj 0 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton w i ih =>
    have hi0 : i = 0 := hw i (List.mem_append_right w (List.mem_singleton_self i))
    have hww : ∀ j ∈ w, j = 0 := fun j hj ↦ hw j (List.mem_append_left [i] hj)
    rcases ih hww with h | h <;> rw [Flag.adjWord_append, Flag.adjWord_singleton, h, hi0]
    · exact Or.inr rfl
    · exact Or.inl (Λ.adj_adj 0)

theorem evenWalk_face_zero_eq_iff (Φ : Flag Q) (a b : ℤ) :
    (evenWalk Φ a).face 0 = (evenWalk Φ b).face 0 ↔ evenWalk Φ a = evenWalk Φ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨w, hw, _, hw_mem⟩ :=
    exists_adjWord_of_stronglyFlagConnected (evenWalk Φ a) (evenWalk Φ b)
  have hall1 : ∀ i ∈ w, i = 1 := by
    intro i hi
    fin_cases i
    · exfalso
      exact hw_mem 0 hi (h ▸ (evenWalk Φ b).face_mem 0)
    · rfl
  rcases adjWord_const_one (evenWalk Φ a) w hall1 with h0 | h1
  · exact (hw ▸ h0).symm
  · exfalso
    rw [hw, evenWalk_adj_one] at h1
    exact rank2_walk_disjoint_even_odd Φ b (a - 1) h1

theorem evenWalk_face_one_eq_iff (Φ : Flag Q) (a b : ℤ) :
    (evenWalk Φ a).face 1 = (evenWalk Φ b).face 1 ↔ evenWalk Φ a = evenWalk Φ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨w, hw, _, hw_mem⟩ :=
    exists_adjWord_of_stronglyFlagConnected (evenWalk Φ a) (evenWalk Φ b)
  have hall0 : ∀ i ∈ w, i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · exfalso
      exact hw_mem 1 hi (h ▸ (evenWalk Φ b).face_mem 1)
  rcases adjWord_const_zero (evenWalk Φ a) w hall0 with h0 | h1
  · exact (hw ▸ h0).symm
  · exfalso
    rw [hw, evenWalk_adj_zero] at h1
    exact rank2_walk_disjoint_even_odd Φ b a h1

private lemma evenWalk_face_zero_le_face_one_iff (Φ : Flag Q) (a b : ℤ) :
    (evenWalk Φ a).face 0 ≤ (evenWalk Φ b).face 1 ↔
      evenWalk Φ a = evenWalk Φ b ∨ evenWalk Φ a = evenWalk Φ (b + 1) := by
  constructor
  · intro hle
    obtain ⟨Λ, haΛ, hbΛ⟩ := exists_flag_mem_pair hle
    have hΛ0 : Λ.face 0 = (evenWalk Φ a).face 0 :=
      Λ.face_eq_of_mem haΛ ((evenWalk Φ a).rank_face 0)
    have hΛ1 : Λ.face 1 = (evenWalk Φ b).face 1 :=
      Λ.face_eq_of_mem hbΛ ((evenWalk Φ b).rank_face 1)
    rcases rank2_walk_covers Φ Λ with ⟨m, rfl | rfl⟩
    · left
      have ha' := (evenWalk_face_zero_eq_iff Φ m a).mp hΛ0
      have hb' := (evenWalk_face_one_eq_iff Φ m b).mp hΛ1
      exact ha'.symm.trans hb'
    · right
      rw [oddWalk_face_zero] at hΛ0
      rw [← evenWalk_face_one] at hΛ1
      have ha' := (evenWalk_face_zero_eq_iff Φ (m + 1) a).mp hΛ0
      have hb' := (evenWalk_face_one_eq_iff Φ m b).mp hΛ1
      have hmb : evenWalk Φ (m + 1) = evenWalk Φ (b + 1) := by
        rw [add_comm m 1, evenWalk_add, hb', ← evenWalk_add, add_comm 1 b]
      exact ha'.symm.trans hmb
  · rintro (h | h)
    · rw [h]
      exact ((evenWalk Φ b).face_strictMono (by decide : (0 : Fin 2) < 1)).le
    · rw [h, ← oddWalk_face_zero, evenWalk_face_one]
      exact ((oddWalk Φ b).face_strictMono (by decide : (0 : Fin 2) < 1)).le

private lemma evenWalk_eq_evenWalk_iff_sub (Φ : Flag Q) (a b : ℤ) :
    evenWalk Φ a = evenWalk Φ b ↔ evenWalk Φ (a - b) = Φ := by
  constructor
  · intro h
    have h1 := congrArg (fun Λ ↦ ((step01Equiv Q) ^ (-b)) Λ) h
    change evenWalk (evenWalk Φ a) (-b) = evenWalk (evenWalk Φ b) (-b) at h1
    rw [← evenWalk_add, ← evenWalk_add] at h1
    simpa [sub_eq_neg_add] using h1
  · intro h
    have h1 := congrArg (fun Λ ↦ ((step01Equiv Q) ^ b) Λ) h
    change evenWalk (evenWalk Φ (a - b)) b = evenWalk Φ b at h1
    rw [← evenWalk_add] at h1
    simpa [sub_add_cancel] using h1

private lemma evenWalk_eq_iff_evenWalk_oddWalk (Φ : Flag Q) (m a b : ℤ) :
    evenWalk (oddWalk Φ m) a = evenWalk (oddWalk Φ m) b ↔ evenWalk Φ a = evenWalk Φ b := by
  have heq : ∀ x : ℤ, evenWalk (oddWalk Φ m) x = oddWalk Φ (m - x) := by
    intro x
    exact zpow_step01Equiv_oddWalk Φ m x
  rw [heq a, heq b]
  constructor
  · intro h
    have h0 := congrArg (fun Λ ↦ Λ.adj 0) h
    rw [oddWalk_adj_zero, oddWalk_adj_zero, evenWalk_eq_evenWalk_iff_sub] at h0
    rw [evenWalk_eq_evenWalk_iff_sub]
    have hinv := congrArg (fun Λ ↦ ((step01Equiv Q) ^ (a - b)) Λ) h0
    change evenWalk (evenWalk Φ (m - a - (m - b))) (a - b) = evenWalk Φ (a - b) at hinv
    rw [← evenWalk_add] at hinv
    have hzero : (a - b) + (m - a - (m - b)) = 0 := by omega
    rw [hzero, evenWalk_zero] at hinv
    exact hinv.symm
  · intro h
    rw [evenWalk_eq_evenWalk_iff_sub] at h
    have h1 : evenWalk Φ (m - a) = evenWalk Φ (m - b) := by
      rw [evenWalk_eq_evenWalk_iff_sub]
      have hinv := congrArg (fun Λ ↦ ((step01Equiv Q) ^ (-(a - b))) Λ) h
      change evenWalk (evenWalk Φ (a - b)) (-(a - b)) = evenWalk Φ (-(a - b)) at hinv
      rw [← evenWalk_add] at hinv
      have hzero : -(a - b) + (a - b) = 0 := by omega
      rw [hzero, evenWalk_zero] at hinv
      have hsub : m - a - (m - b) = -(a - b) := by omega
      rw [hsub]
      exact hinv.symm
    exact congrArg (fun Λ ↦ Λ.adj 0) h1

/-- Existence of an automorphism mapping `Φ` to `Ψ` in any rank-2 abstract polytope. -/
theorem exists_aut_of_rank_two (Φ Ψ : Flag Q) : ∃ g : Aut Q, actFlag Φ g = Ψ := by
  classical
  have hper : ∀ a b : ℤ, evenWalk Φ a = evenWalk Φ b ↔ evenWalk Ψ a = evenWalk Ψ b := by
    rcases rank2_walk_covers Φ Ψ with ⟨m, rfl | rfl⟩
    · intro a b
      rw [evenWalk_eq_evenWalk_iff_sub, evenWalk_eq_evenWalk_iff_sub (evenWalk Φ m)]
      have hm : ∀ k : ℤ, evenWalk (evenWalk Φ m) k = evenWalk Φ (k + m) :=
        fun k ↦ (evenWalk_add Φ k m).symm
      rw [hm (a - b), evenWalk_eq_evenWalk_iff_sub]
      have hsub : a - b + m - m = a - b := by omega
      rw [hsub]
    · intro a b
      exact (evenWalk_eq_iff_evenWalk_oddWalk Φ m a b).symm
  have hface_iff : ∀ x y : Q, x ≤ y ↔
      (x = ⊥ ∨ y = ⊤ ∨
        (rank Q x = 0 ∧ rank Q y = 0 ∧ x = y) ∨
        (rank Q x = 1 ∧ rank Q y = 1 ∧ x = y) ∨
        (rank Q x = 0 ∧ rank Q y = 1 ∧ x ≤ y)) := by
    intro x y
    constructor
    · intro hle
      have hx1 := neg_one_le_rank x
      have hx2 := rank_le x
      have hy1 := neg_one_le_rank y
      have hy2 := rank_le y
      by_cases hxb : rank Q x = -1
      · exact Or.inl (eq_bot_of_rank_eq_neg_one hxb)
      · by_cases hyt : rank Q y = 2
        · exact Or.inr (Or.inl (eq_top_of_rank_eq hyt))
        · have hxlt : rank Q x ≤ 1 := by
            by_contra h
            have hx2' : rank Q x = 2 := by omega
            have hxt : x = ⊤ := eq_top_of_rank_eq hx2'
            subst hxt
            have hyt' : y = ⊤ := eq_top_of_rank_eq (by have := rank_strictMono.monotone hle; omega)
            rw [hyt'] at hyt
            simp at hyt
          have hylt : 0 ≤ rank Q y := by
            by_contra h
            have hy1' : rank Q y = -1 := by omega
            have hyb : y = ⊥ := eq_bot_of_rank_eq_neg_one hy1'
            subst hyb
            have hxb' : x = ⊥ :=
              eq_bot_of_rank_eq_neg_one (by have := rank_strictMono.monotone hle; omega)
            rw [hxb'] at hxb
            simp at hxb
          by_cases hx0 : rank Q x = 0
          · by_cases hy0 : rank Q y = 0
            · refine Or.inr (Or.inr (Or.inl ⟨hx0, hy0, hle.eq_of_not_lt fun hlt ↦ ?_⟩))
              have := rank_strictMono hlt; omega
            · have hy1' : rank Q y = 1 := by omega
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0, hy1', hle⟩)))
          · have hx1' : rank Q x = 1 := by omega
            have hy1' : rank Q y = 1 := by have := rank_strictMono.monotone hle; omega
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hx1', hy1', hle.eq_of_not_lt fun hlt ↦ ?_⟩)))
            have := rank_strictMono hlt; omega
    · rintro (rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hle⟩)
      · exact bot_le
      · exact le_top
      · exact le_rfl
      · exact le_rfl
      · exact hle
  let mapF : Q → Q := fun x ↦
    if rank Q x = -1 then ⊥
    else if rank Q x = 2 then ⊤
    else if h0 : rank Q x = 0 then (evenWalk Ψ (exists_evenWalk_face_zero Φ h0).choose).face 0
    else if h1 : rank Q x = 1 then (evenWalk Ψ (exists_evenWalk_face_one Φ h1).choose).face 1
    else x
  have hmap_bot : mapF ⊥ = ⊥ := by simp [mapF]
  have hmap_top : mapF ⊤ = ⊤ := by simp [mapF]
  have hmap_v : ∀ k : ℤ, mapF ((evenWalk Φ k).face 0) = (evenWalk Ψ k).face 0 := by
    intro k
    have hr0 : rank Q ((evenWalk Φ k).face 0) = 0 := (evenWalk Φ k).rank_face 0
    dsimp only [mapF]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      dite_eq_left_of_eq_true (eq_true hr0)]
    let m := (exists_evenWalk_face_zero Φ hr0).choose
    have hm : (evenWalk Φ m).face 0 = (evenWalk Φ k).face 0 :=
      (exists_evenWalk_face_zero Φ hr0).choose_spec
    have heqΦ : evenWalk Φ m = evenWalk Φ k := (evenWalk_face_zero_eq_iff Φ m k).mp hm
    have heqΨ : evenWalk Ψ m = evenWalk Ψ k := (hper m k).mp heqΦ
    rw [heqΨ]
  have hmap_e : ∀ k : ℤ, mapF ((evenWalk Φ k).face 1) = (evenWalk Ψ k).face 1 := by
    intro k
    have hr1 : rank Q ((evenWalk Φ k).face 1) = 1 := (evenWalk Φ k).rank_face 1
    dsimp only [mapF]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      dite_eq_right_of_eq_false (by rw [hr1]; decide),
      dite_eq_left_of_eq_true (eq_true hr1)]
    let m := (exists_evenWalk_face_one Φ hr1).choose
    have hm : (evenWalk Φ m).face 1 = (evenWalk Φ k).face 1 :=
      (exists_evenWalk_face_one Φ hr1).choose_spec
    have heqΦ : evenWalk Φ m = evenWalk Φ k := (evenWalk_face_one_eq_iff Φ m k).mp hm
    have heqΨ : evenWalk Ψ m = evenWalk Ψ k := (hper m k).mp heqΦ
    rw [heqΨ]
  have hmap_rank : ∀ x : Q, rank Q (mapF x) = rank Q x := by
    intro x
    have hx1 := neg_one_le_rank x
    have hx2 := rank_le x
    by_cases hxb : rank Q x = -1
    · rw [eq_bot_of_rank_eq_neg_one hxb, hmap_bot]
    · by_cases hxt : rank Q x = 2
      · rw [eq_top_of_rank_eq hxt, hmap_top]
      · by_cases hx0 : rank Q x = 0
        · obtain ⟨k, hk⟩ := exists_evenWalk_face_zero Φ hx0
          rw [← hk, hmap_v k, Flag.rank_face, Flag.rank_face]
        · have hx1' : rank Q x = 1 := by omega
          obtain ⟨k, hk⟩ := exists_evenWalk_face_one Φ hx1'
          rw [← hk, hmap_e k, Flag.rank_face, Flag.rank_face]
  let invF : Q → Q := fun y ↦
    if rank Q y = -1 then ⊥
    else if rank Q y = 2 then ⊤
    else if h0 : rank Q y = 0 then (evenWalk Φ (exists_evenWalk_face_zero Ψ h0).choose).face 0
    else if h1 : rank Q y = 1 then (evenWalk Φ (exists_evenWalk_face_one Ψ h1).choose).face 1
    else y
  have hinv_bot : invF ⊥ = ⊥ := by simp [invF]
  have hinv_top : invF ⊤ = ⊤ := by simp [invF]
  have hinv_v : ∀ k : ℤ, invF ((evenWalk Ψ k).face 0) = (evenWalk Φ k).face 0 := by
    intro k
    have hr0 : rank Q ((evenWalk Ψ k).face 0) = 0 := (evenWalk Ψ k).rank_face 0
    dsimp only [invF]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      dite_eq_left_of_eq_true (eq_true hr0)]
    let m := (exists_evenWalk_face_zero Ψ hr0).choose
    have hm : (evenWalk Ψ m).face 0 = (evenWalk Ψ k).face 0 :=
      (exists_evenWalk_face_zero Ψ hr0).choose_spec
    have heqΨ : evenWalk Ψ m = evenWalk Ψ k := (evenWalk_face_zero_eq_iff Ψ m k).mp hm
    have heqΦ : evenWalk Φ m = evenWalk Φ k := (hper m k).mpr heqΨ
    rw [heqΦ]
  have hinv_e : ∀ k : ℤ, invF ((evenWalk Ψ k).face 1) = (evenWalk Φ k).face 1 := by
    intro k
    have hr1 : rank Q ((evenWalk Ψ k).face 1) = 1 := (evenWalk Ψ k).rank_face 1
    dsimp only [invF]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      dite_eq_right_of_eq_false (by rw [hr1]; decide),
      dite_eq_left_of_eq_true (eq_true hr1)]
    let m := (exists_evenWalk_face_one Ψ hr1).choose
    have hm : (evenWalk Ψ m).face 1 = (evenWalk Ψ k).face 1 :=
      (exists_evenWalk_face_one Ψ hr1).choose_spec
    have heqΨ : evenWalk Ψ m = evenWalk Ψ k := (evenWalk_face_one_eq_iff Ψ m k).mp hm
    have heqΦ : evenWalk Φ m = evenWalk Φ k := (hper m k).mpr heqΨ
    rw [heqΦ]
  have hleft : Function.LeftInverse invF mapF := by
    intro x
    have hx1 := neg_one_le_rank x
    have hx2 := rank_le x
    by_cases hxb : rank Q x = -1
    · rw [eq_bot_of_rank_eq_neg_one hxb, hmap_bot, hinv_bot]
    · by_cases hxt : rank Q x = 2
      · rw [eq_top_of_rank_eq hxt, hmap_top, hinv_top]
      · by_cases hx0 : rank Q x = 0
        · obtain ⟨k, hk⟩ := exists_evenWalk_face_zero Φ hx0
          rw [← hk, hmap_v k, hinv_v k]
        · have hx1' : rank Q x = 1 := by omega
          obtain ⟨k, hk⟩ := exists_evenWalk_face_one Φ hx1'
          rw [← hk, hmap_e k, hinv_e k]
  have hright : Function.RightInverse invF mapF := by
    intro y
    have hy1 := neg_one_le_rank y
    have hy2 := rank_le y
    by_cases hyb : rank Q y = -1
    · rw [eq_bot_of_rank_eq_neg_one hyb, hinv_bot, hmap_bot]
    · by_cases hyt : rank Q y = 2
      · rw [eq_top_of_rank_eq hyt, hinv_top, hmap_top]
      · by_cases hy0 : rank Q y = 0
        · obtain ⟨k, hk⟩ := exists_evenWalk_face_zero Ψ hy0
          rw [← hk, hinv_v k, hmap_v k]
        · have hy1' : rank Q y = 1 := by omega
          obtain ⟨k, hk⟩ := exists_evenWalk_face_one Ψ hy1'
          rw [← hk, hinv_e k, hmap_e k]
  have hle_iff : ∀ x y : Q, mapF x ≤ mapF y ↔ x ≤ y := by
    intro x y
    have hrx : rank Q (mapF x) = rank Q x := hmap_rank x
    have hry : rank Q (mapF y) = rank Q y := hmap_rank y
    have hx1 := neg_one_le_rank x
    have hx2 := rank_le x
    have hy1 := neg_one_le_rank y
    have hy2 := rank_le y
    constructor
    · intro hle
      by_cases hxb : rank Q x = -1
      · rw [eq_bot_of_rank_eq_neg_one hxb]; exact bot_le
      · by_cases hyt : rank Q y = 2
        · rw [eq_top_of_rank_eq hyt]; exact le_top
        · have hx_le_1 : rank Q x ≤ 1 := by
            by_contra h
            have hx2' : rank Q x = 2 := by omega
            have hmx : mapF x = ⊤ := by rw [eq_top_of_rank_eq hx2', hmap_top]
            have hmy : rank Q (mapF y) = 2 := by
              have := rank_strictMono.monotone (hmx ▸ hle)
              have := rank_le (mapF y)
              simp at *; omega
            omega
          have hy_ge_0 : 0 ≤ rank Q y := by
            by_contra h
            have hy1' : rank Q y = -1 := by omega
            have hmy : mapF y = ⊥ := by rw [eq_bot_of_rank_eq_neg_one hy1', hmap_bot]
            have hmx : rank Q (mapF x) = -1 := by
              have := rank_strictMono.monotone (hmy ▸ hle)
              have := neg_one_le_rank (mapF x)
              simp at *; omega
            omega
          by_cases hx0 : rank Q x = 0
          · obtain ⟨a, ha⟩ := exists_evenWalk_face_zero Φ hx0
            by_cases hy0 : rank Q y = 0
            · obtain ⟨b, hb⟩ := exists_evenWalk_face_zero Φ hy0
              rw [← ha, ← hb, hmap_v a, hmap_v b] at hle
              have heq_m : (evenWalk Ψ a).face 0 = (evenWalk Ψ b).face 0 :=
                hle.eq_of_not_lt fun hlt ↦ by have := rank_strictMono hlt; simp at this
              have heqΦ : evenWalk Φ a = evenWalk Φ b :=
                (hper a b).mpr ((evenWalk_face_zero_eq_iff Ψ a b).mp heq_m)
              rw [← ha, ← hb, heqΦ]
            · have hy1' : rank Q y = 1 := by omega
              obtain ⟨b, hb⟩ := exists_evenWalk_face_one Φ hy1'
              rw [← ha, ← hb, hmap_v a, hmap_e b] at hle
              rw [evenWalk_face_zero_le_face_one_iff Ψ a b] at hle
              rw [← ha, ← hb, evenWalk_face_zero_le_face_one_iff Φ a b]
              rcases hle with h1 | h2
              · exact Or.inl ((hper a b).mpr h1)
              · exact Or.inr ((hper a (b + 1)).mpr h2)
          · have hx1' : rank Q x = 1 := by omega
            have hy1' : rank Q y = 1 := by
              have := rank_strictMono.monotone hle
              omega
            obtain ⟨a, ha⟩ := exists_evenWalk_face_one Φ hx1'
            obtain ⟨b, hb⟩ := exists_evenWalk_face_one Φ hy1'
            rw [← ha, ← hb, hmap_e a, hmap_e b] at hle
            have heq_m : (evenWalk Ψ a).face 1 = (evenWalk Ψ b).face 1 :=
              hle.eq_of_not_lt fun hlt ↦ by have := rank_strictMono hlt; simp at this
            have heqΦ : evenWalk Φ a = evenWalk Φ b :=
              (hper a b).mpr ((evenWalk_face_one_eq_iff Ψ a b).mp heq_m)
            rw [← ha, ← hb, heqΦ]
    · intro hle
      rcases (hface_iff x y).mp hle with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hx0, hy1', hxy⟩
      · rw [hmap_bot]; exact bot_le
      · rw [hmap_top]; exact le_top
      · exact le_rfl
      · exact le_rfl
      · obtain ⟨a, ha⟩ := exists_evenWalk_face_zero Φ hx0
        obtain ⟨b, hb⟩ := exists_evenWalk_face_one Φ hy1'
        rw [← ha, ← hb] at hxy ⊢
        rw [hmap_v a, hmap_e b, evenWalk_face_zero_le_face_one_iff Ψ a b]
        rw [evenWalk_face_zero_le_face_one_iff Φ a b] at hxy
        rcases hxy with h1 | h2
        · exact Or.inl ((hper a b).mp h1)
        · exact Or.inr ((hper a (b + 1)).mp h2)
  let g : Aut Q := ⟨⟨⟨mapF, invF, hleft, hright⟩, @hle_iff⟩⟩
  refine ⟨g, ?_⟩
  rw [Flag.ext_iff_face]
  intro i
  rw [face_actFlag]
  fin_cases i
  · exact hmap_v 0
  · exact hmap_e 0

/-- Every rank-2 abstract polytope is regular. -/
theorem isRegular_of_rank_two : IsRegular Q := by
  intro Φ Ψ
  exact exists_aut_of_rank_two Φ Ψ

/-- Vertex-edge duality in a rank-2 polytope: the number of edges equals `polygonOrder Q`. -/
theorem encard_edges_eq_polygonOrder :
    Set.encard {e : Q | rank Q e = 1} = polygonOrder Q := by
  obtain ⟨Φ⟩ := nonempty_flag (P := Q)
  let V := {v : Q | rank Q v = 0}
  let E := {e : Q | rank Q e = 1}
  have heq : ∀ a b : ℤ,
      (evenWalk Φ a).face 0 = (evenWalk Φ b).face 0 ↔
        (evenWalk Φ a).face 1 = (evenWalk Φ b).face 1 := fun a b ↦
    (evenWalk_face_zero_eq_iff Φ a b).trans (evenWalk_face_one_eq_iff Φ a b).symm
  classical
  let f : V → E := fun ⟨v, hv⟩ ↦
    ⟨(evenWalk Φ (exists_evenWalk_face_zero Φ hv).choose).face 1, Flag.rank_face _ 1⟩
  let g : E → V := fun ⟨e, he⟩ ↦
    ⟨(evenWalk Φ (exists_evenWalk_face_one Φ he).choose).face 0, Flag.rank_face _ 0⟩
  have hfg : Function.LeftInverse g f := by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    dsimp [f, g]
    let k := (exists_evenWalk_face_zero Φ hv).choose
    have hk : (evenWalk Φ k).face 0 = v := (exists_evenWalk_face_zero Φ hv).choose_spec
    let m := (exists_evenWalk_face_one Φ ((evenWalk Φ k).rank_face 1)).choose
    have hm : (evenWalk Φ m).face 1 = (evenWalk Φ k).face 1 :=
      (exists_evenWalk_face_one Φ ((evenWalk Φ k).rank_face 1)).choose_spec
    have hm0 : (evenWalk Φ m).face 0 = (evenWalk Φ k).face 0 := (heq m k).mpr hm
    exact hm0.trans hk
  have hgf : Function.RightInverse g f := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    dsimp [f, g]
    let k := (exists_evenWalk_face_one Φ he).choose
    have hk : (evenWalk Φ k).face 1 = e := (exists_evenWalk_face_one Φ he).choose_spec
    let m := (exists_evenWalk_face_zero Φ ((evenWalk Φ k).rank_face 0)).choose
    have hm : (evenWalk Φ m).face 0 = (evenWalk Φ k).face 0 :=
      (exists_evenWalk_face_zero Φ ((evenWalk Φ k).rank_face 0)).choose_spec
    have hm1 : (evenWalk Φ m).face 1 = (evenWalk Φ k).face 1 := (heq m k).mp hm
    exact hm1.trans hk
  exact (Set.encard_congr ⟨f, g, hfg, hgf⟩).symm

/-- The distinguished involution `r₀` (or `r₁`) fixing all faces of `Φ` except rank `i` in a
rank-2 polytope. -/
noncomputable def rankTwoRefl (Φ : Flag Q) (i : Fin 2) : Aut Q :=
  (exists_aut_of_rank_two Φ (Φ.adj i)).choose

@[simp]
theorem actFlag_rankTwoRefl (Φ : Flag Q) (i : Fin 2) :
    actFlag Φ (rankTwoRefl Φ i) = Φ.adj i :=
  (exists_aut_of_rank_two Φ (Φ.adj i)).choose_spec

@[simp]
theorem rankTwoRefl_mul_self (Φ : Flag Q) (i : Fin 2) :
    rankTwoRefl Φ i * rankTwoRefl Φ i = 1 := by
  apply eq_of_actFlag_eq (n := 2) (Φ := Φ)
  rw [actFlag_mul, actFlag_rankTwoRefl, actFlag_adj, actFlag_rankTwoRefl,
    Flag.adj_adj, actFlag_one]

theorem rankTwoRefl_ne_one (Φ : Flag Q) (i : Fin 2) :
    rankTwoRefl Φ i ≠ 1 := by
  intro h
  have h1 := actFlag_rankTwoRefl Φ i
  rw [h, actFlag_one] at h1
  exact Φ.adj_ne_self i h1.symm

theorem actFlag_rankTwoRefl_one_mul_zero (Φ : Flag Q) :
    actFlag Φ (rankTwoRefl Φ 1 * rankTwoRefl Φ 0) = evenWalk Φ 1 := by
  rw [actFlag_mul, actFlag_rankTwoRefl, actFlag_adj, actFlag_rankTwoRefl, evenWalk_one]

theorem actFlag_rankTwoRefl_zero_mul_one (Φ : Flag Q) :
    actFlag Φ (rankTwoRefl Φ 0 * rankTwoRefl Φ 1) = evenWalk Φ (-1) := by
  rw [actFlag_mul, actFlag_rankTwoRefl, actFlag_adj, actFlag_rankTwoRefl, evenWalk_neg_one]

private lemma actFlag_evenWalk (Λ : Flag Q) (a : ℤ) (g : Aut Q) :
    actFlag (evenWalk Λ a) g = evenWalk (actFlag Λ g) a := by
  have hstep01 : ∀ Γ : Flag Q, actFlag (step01 Γ) g = step01 (actFlag Γ g) := fun Γ ↦ by
    simp [step01]
  have hstep10 : ∀ Γ : Flag Q, actFlag (step10 Γ) g = step10 (actFlag Γ g) := fun Γ ↦ by
    simp [step10]
  have hnat : ∀ n : ℕ, actFlag (evenWalk Λ (n : ℤ)) g = evenWalk (actFlag Λ g) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsucc : ((n : ℤ) + 1) = (n : ℤ) + 1 := rfl
      rw [Nat.cast_succ, evenWalk_succ, evenWalk_succ, hstep01, ihn]
  have hneg : ∀ n : ℕ, actFlag (evenWalk Λ (-(n : ℤ))) g = evenWalk (actFlag Λ g) (-n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have hsub : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      rw [hsub, evenWalk_pred, evenWalk_pred, hstep10, ihn]
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [Int.negSucc_eq]
    have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [heq]
    exact hneg (n + 1)

private lemma rankTwoRefl_one_mul_zero_inv (Φ : Flag Q) :
    (rankTwoRefl Φ 1 * rankTwoRefl Φ 0)⁻¹ = rankTwoRefl Φ 0 * rankTwoRefl Φ 1 := by
  rw [mul_inv_rev]
  have h0 : (rankTwoRefl Φ 0)⁻¹ = rankTwoRefl Φ 0 :=
    inv_eq_of_mul_eq_one_left (rankTwoRefl_mul_self Φ 0)
  have h1 : (rankTwoRefl Φ 1)⁻¹ = rankTwoRefl Φ 1 :=
    inv_eq_of_mul_eq_one_left (rankTwoRefl_mul_self Φ 1)
  rw [h0, h1]

theorem actFlag_rankTwoRefl_one_mul_zero_zpow (Φ : Flag Q) (k : ℤ) :
    actFlag Φ ((rankTwoRefl Φ 1 * rankTwoRefl Φ 0) ^ k) = evenWalk Φ k := by
  let r := rankTwoRefl Φ 1 * rankTwoRefl Φ 0
  have hinv : r⁻¹ = rankTwoRefl Φ 0 * rankTwoRefl Φ 1 := rankTwoRefl_one_mul_zero_inv Φ
  have hnat : ∀ n : ℕ, actFlag Φ (r ^ n) = evenWalk Φ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ', actFlag_mul, actFlag_rankTwoRefl_one_mul_zero, actFlag_evenWalk, ihn,
        ← evenWalk_add, Nat.cast_succ, add_comm]
  have hneg : ∀ n : ℕ, actFlag Φ (r⁻¹ ^ n) = evenWalk Φ (-n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ', actFlag_mul]
      have hfirst : actFlag Φ r⁻¹ = evenWalk Φ (-1) := by
        rw [hinv, actFlag_rankTwoRefl_zero_mul_one]
      rw [hfirst, actFlag_evenWalk, ihn, ← evenWalk_add, Nat.cast_succ]
      congr 1; omega
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    rw [Int.negSucc_eq]
    have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [heq, zpow_neg, zpow_natCast, ← inv_pow, hneg (n + 1)]

theorem actFlag_rankTwoRefl_zero_mul_one_zpow (Φ : Flag Q) (k : ℤ) :
    actFlag Φ ((rankTwoRefl Φ 0 * rankTwoRefl Φ 1) ^ k) = evenWalk Φ (-k) := by
  rw [← rankTwoRefl_one_mul_zero_inv Φ, inv_zpow, ← zpow_neg,
    actFlag_rankTwoRefl_one_mul_zero_zpow]

/-- The order of `r₀ * r₁` equals `Nat.card {v : Q | rank Q v = 0}` (`0` when infinite). -/
theorem orderOf_r₀_mul_r₁ (Φ : Flag Q) :
    orderOf (rankTwoRefl Φ 0 * rankTwoRefl Φ 1) = Nat.card {v : Q | rank Q v = 0} := by
  let h := rankTwoRefl Φ 1 * rankTwoRefl Φ 0
  have hord : orderOf (rankTwoRefl Φ 0 * rankTwoRefl Φ 1) = orderOf h := by
    rw [← rankTwoRefl_one_mul_zero_inv Φ, orderOf_inv]
  rw [hord]
  let V := {v : Q | rank Q v = 0}
  let f : Subgroup.zpowers h → V := fun ⟨x, hx⟩ ↦
    ⟨(actFlag Φ x).face 0, (actFlag Φ x).rank_face 0⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx₁
      obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx₂
      have hface : (actFlag Φ (h ^ k₁)).face 0 = (actFlag Φ (h ^ k₂)).face 0 :=
        congrArg Subtype.val hfeq
      rw [actFlag_rankTwoRefl_one_mul_zero_zpow, actFlag_rankTwoRefl_one_mul_zero_zpow,
        evenWalk_face_zero_eq_iff, ← actFlag_rankTwoRefl_one_mul_zero_zpow,
        ← actFlag_rankTwoRefl_one_mul_zero_zpow] at hface
      exact Subtype.ext (eq_of_actFlag_eq (n := 2) hface)
    · rintro ⟨v, hv⟩
      obtain ⟨k, hk⟩ := exists_evenWalk_face_zero Φ hv
      refine ⟨⟨h ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩, Subtype.ext ?_⟩
      dsimp [f]
      rw [actFlag_rankTwoRefl_one_mul_zero_zpow, hk]
  have hcard : Nat.card (Subgroup.zpowers h) = Nat.card V :=
    Nat.card_congr (Equiv.ofBijective f hf_bij)
  rw [← hcard, Nat.card_zpowers]

/-- The automorphism group of any rank-2 abstract polytope is isomorphic to
`DihedralGroup (Nat.card {v : Q | rank Q v = 0})`. -/
theorem aut_rank_two_mulEquiv_dihedralGroup :
    Nonempty (Aut Q ≃* DihedralGroup (Nat.card {v : Q | rank Q v = 0})) := by
  obtain ⟨Φ⟩ := nonempty_flag (P := Q)
  let r₀ := rankTwoRefl Φ 0
  let r₁ := rankTwoRefl Φ 1
  have hgen : Subgroup.closure ({r₀, r₁} : Set (Aut Q)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨w, hw, _, _⟩ := exists_adjWord_of_stronglyFlagConnected Φ (actFlag Φ g)
    have hρ : ∀ i ∈ w, actFlag Φ (rankTwoRefl Φ i) = Φ.adj i := fun i _ ↦ actFlag_rankTwoRefl Φ i
    have heq : actFlag Φ ((w.map (rankTwoRefl Φ)).reverse.prod) = actFlag Φ g := by
      rw [actFlag_prod_reverse Φ (rankTwoRefl Φ) w hρ, hw]
    have hg : g = (w.map (rankTwoRefl Φ)).reverse.prod :=
      (eq_of_actFlag_eq (n := 2) heq).symm
    rw [hg]
    apply Subgroup.list_prod_mem
    intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    apply Subgroup.subset_closure
    fin_cases i
    · exact Set.mem_insert r₀ {r₁}
    · exact Set.mem_insert_of_mem r₀ (Set.mem_singleton r₁)
  have he : DihedralGroup (Nat.card {v : Q | rank Q v = 0}) ≃* Aut Q :=
    TauCeti.dihedralGroupMulEquiv (rankTwoRefl_mul_self Φ 0) (rankTwoRefl_mul_self Φ 1)
      (rankTwoRefl_ne_one Φ 0) (rankTwoRefl_ne_one Φ 1)
      (orderOf_r₀_mul_r₁ Φ) hgen
  exact ⟨he.symm⟩

/-- If a subgroup of `Aut Q` contains `r₀` and `r₁ * r₀ * r₁` but not `r₁`, then
`Nat.card {v : Q | rank Q v = 0}` is even, and `Subgroup.closure {r₀, r₁ * r₀ * r₁}` is isomorphic
to `DihedralGroup (Nat.card {v : Q | rank Q v = 0} / 2)`. -/
theorem even_polygonOrder_of_not_mem (Φ : Flag Q) {H : Subgroup (Aut Q)}
    (hr₀ : rankTwoRefl Φ 0 ∈ H)
    (hconj : rankTwoRefl Φ 1 * rankTwoRefl Φ 0 * rankTwoRefl Φ 1 ∈ H)
    (hr₁_not : rankTwoRefl Φ 1 ∉ H) :
    Even (Nat.card {v : Q | rank Q v = 0}) ∧
      Nonempty (↥(Subgroup.closure ({rankTwoRefl Φ 0,
        rankTwoRefl Φ 1 * rankTwoRefl Φ 0 * rankTwoRefl Φ 1} : Set (Aut Q))) ≃*
        DihedralGroup (Nat.card {v : Q | rank Q v = 0} / 2)) := by
  let r₀ := rankTwoRefl Φ 0
  let r₁ := rankTwoRefl Φ 1
  let s := r₁ * r₀ * r₁
  let p := Nat.card {v : Q | rank Q v = 0}
  have hord : orderOf (r₀ * r₁) = p := orderOf_r₀_mul_r₁ Φ
  have hsq : r₀ * s = (r₀ * r₁) ^ 2 := by
    have hr1 : r₁ * r₁ = 1 := rankTwoRefl_mul_self Φ 1
    calc r₀ * (r₁ * r₀ * r₁) = r₀ * r₁ * (r₀ * (r₁ * r₁) * r₁) := by
          rw [hr1, mul_one]; simp only [mul_assoc]
      _ = (r₀ * r₁) ^ 2 := by
          rw [hr1, mul_one, sq, mul_assoc]
  have hs_mul : s * s = 1 := by
    have hr0 : r₀ * r₀ = 1 := rankTwoRefl_mul_self Φ 0
    have hr1 : r₁ * r₁ = 1 := rankTwoRefl_mul_self Φ 1
    calc (r₁ * r₀ * r₁) * (r₁ * r₀ * r₁)
        = r₁ * r₀ * (r₁ * r₁) * r₀ * r₁ := by simp only [mul_assoc]
      _ = r₁ * (r₀ * r₀) * r₁ := by rw [hr1, mul_one]; simp only [mul_assoc]
      _ = r₁ * r₁ := by rw [hr0, mul_one]
      _ = 1 := hr1
  have hs_ne : s ≠ 1 := by
    intro h
    have heq : r₀ = 1 := by
      have h1 : r₁ * s * r₁ = r₀ := by
        have hr1 : r₁ * r₁ = 1 := rankTwoRefl_mul_self Φ 1
        calc r₁ * (r₁ * r₀ * r₁) * r₁
            = (r₁ * r₁) * r₀ * (r₁ * r₁) := by simp only [mul_assoc]
          _ = r₀ := by rw [hr1, one_mul, mul_one]
      rw [h, mul_one, rankTwoRefl_mul_self] at h1
      exact h1.symm
    exact rankTwoRefl_ne_one Φ 0 heq
  have heven : Even p := by
    by_cases hp0 : p = 0
    · rw [hp0]; exact Even.zero
    · by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hcop : Nat.Coprime 2 p := by
        rw [Nat.coprime_comm]
        exact hodd.coprime_two_right
      have hsq_mem : (r₀ * r₁) ^ 2 ∈ H := by
        rw [← hsq]
        exact H.mul_mem hr₀ hconj
      have hpow_p : (r₀ * r₁) ^ p = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      have huv := Nat.gcd_eq_gcd_ab 2 p
      have hgcd : Nat.gcd 2 p = 1 := hcop
      have huv' : (1 : ℤ) = (2 : ℕ) * Nat.gcdA 2 p + p * Nat.gcdB 2 p := by
        rw [hgcd] at huv
        simpa using huv
      have hrot_mem : r₀ * r₁ ∈ H := by
        have h1 : r₀ * r₁ =
            ((r₀ * r₁) ^ 2) ^ (Nat.gcdA 2 p) * ((r₀ * r₁) ^ p) ^ (Nat.gcdB 2 p) := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← huv',
            zpow_one]
        rw [h1, hpow_p, one_zpow, mul_one]
        exact H.zpow_mem hsq_mem (Nat.gcdA 2 p)
      have hr₁_mem : r₁ ∈ H := by
        have h1 : r₁ = r₀ * (r₀ * r₁) := by
          rw [← mul_assoc, rankTwoRefl_mul_self, one_mul]
        rw [h1]
        exact H.mul_mem hr₀ hrot_mem
      exact hr₁_not hr₁_mem
  refine ⟨heven, ?_⟩
  let K := Subgroup.closure ({r₀, s} : Set (Aut Q))
  let r₀K : K := ⟨r₀, Subgroup.subset_closure (Set.mem_insert r₀ {s})⟩
  let sK : K := ⟨s, Subgroup.subset_closure (Set.mem_insert_of_mem r₀ (Set.mem_singleton s))⟩
  have hr₀K : r₀K * r₀K = 1 := Subtype.ext (rankTwoRefl_mul_self Φ 0)
  have hsK : sK * sK = 1 := Subtype.ext hs_mul
  have hr₀K_ne : r₀K ≠ 1 := fun h ↦ rankTwoRefl_ne_one Φ 0 (congrArg Subtype.val h)
  have hsK_ne : sK ≠ 1 := fun h ↦ hs_ne (congrArg Subtype.val h)
  have hordK : orderOf (r₀K * sK) = p / 2 := by
    have hval : (r₀K * sK : Aut Q) = (r₀ * r₁) ^ 2 := hsq
    have h1 : orderOf (r₀K * sK) = orderOf ((r₀ * r₁) ^ 2) := by
      rw [← hval]
      exact (orderOf_injective K.subtype Subtype.val_injective (r₀K * sK)).symm
    rw [h1, orderOf_pow' _ (by decide), hord]
    rcases heven with ⟨k, hk⟩
    have hpk : p = 2 * k := by omega
    rw [hpk]
    simp
  have hgenK : Subgroup.closure ({r₀K, sK} : Set K) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hsub : Subgroup.map K.subtype (Subgroup.closure ({r₀K, sK} : Set K)) = K := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    have hx' : x ∈ Subgroup.map K.subtype (Subgroup.closure ({r₀K, sK} : Set K)) :=
      hsub.symm ▸ hx
    rcases hx' with ⟨y, hy, hyx⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hy_eq]
  have he : DihedralGroup (p / 2) ≃* K :=
    TauCeti.dihedralGroupMulEquiv hr₀K hsK hr₀K_ne hsK_ne hordK hgenK
  exact ⟨he.symm⟩

/-- In a rank-2 polytope, if `g : Aut Q` maps `Φ.face 0` to `(Φ.adj 0).face 0` and
`g ≠ rankTwoRefl Φ 0`, then `Subgroup.closure {g, rankTwoRefl Φ 1} = ⊤`. -/
theorem closure_eq_top_of_adj_zero_face_ne (Φ : Flag Q) {g : Aut Q}
    (hface : actFace (Φ.face 0) g = (Φ.adj 0).face 0) (hne : g ≠ rankTwoRefl Φ 0) :
    Subgroup.closure ({g, rankTwoRefl Φ 1} : Set (Aut Q)) = ⊤ := by
  let r₀ := rankTwoRefl Φ 0
  let r₁ := rankTwoRefl Φ 1
  have h0_mem : (Φ.adj 0).face 0 ∈ (actFlag Φ g).1 := by
    rw [← hface]
    exact actFace_mem_actFlag (Φ.face_mem 0) g
  have h0_eq : (actFlag Φ g).face 0 = (Φ.adj 0).face 0 :=
    (actFlag Φ g).face_eq_of_mem h0_mem ((Φ.adj 0).rank_face 0)
  have h1_mem : (Φ.adj 0).face 0 = (evenWalk Φ 1).face 0 := by
    have : (Φ.adj 0).face 0 = (oddWalk Φ 0).face 0 := rfl
    rw [this, oddWalk_face_zero]
    rfl
  rcases rank2_walk_covers Φ (actFlag Φ g) with ⟨m, hm | hm⟩
  · have hm0 : (evenWalk Φ m).face 0 = (evenWalk Φ 1).face 0 := by
      rw [← hm, h0_eq, h1_mem]
    have heq : evenWalk Φ m = evenWalk Φ 1 := (evenWalk_face_zero_eq_iff Φ m 1).mp hm0
    have hact : actFlag Φ g = actFlag Φ (r₁ * r₀) := by
      rw [hm, heq, actFlag_rankTwoRefl_one_mul_zero]
    have hg : g = r₁ * r₀ := eq_of_actFlag_eq (n := 2) hact
    have hr₀_mem : r₀ ∈ Subgroup.closure ({g, r₁} : Set (Aut Q)) := by
      have hg_mem : g ∈ Subgroup.closure ({g, r₁} : Set (Aut Q)) :=
        Subgroup.subset_closure (Set.mem_insert g {r₁})
      have hr₁_mem : r₁ ∈ Subgroup.closure ({g, r₁} : Set (Aut Q)) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton r₁))
      have hmul : r₁ * g = r₀ := by
        rw [hg, ← mul_assoc, rankTwoRefl_mul_self, one_mul]
      rw [← hmul]
      exact Subgroup.mul_mem _ hr₁_mem hg_mem
    have hr₁_mem : r₁ ∈ Subgroup.closure ({g, r₁} : Set (Aut Q)) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem g (Set.mem_singleton r₁))
    rw [eq_top_iff]
    intro x _
    obtain ⟨w, hw, _, _⟩ := exists_adjWord_of_stronglyFlagConnected Φ (actFlag Φ x)
    have hρ : ∀ i ∈ w, actFlag Φ (rankTwoRefl Φ i) = Φ.adj i := fun i _ ↦ actFlag_rankTwoRefl Φ i
    have hx : x = (w.map (rankTwoRefl Φ)).reverse.prod :=
      (eq_of_actFlag_eq (n := 2) (by rw [actFlag_prod_reverse Φ (rankTwoRefl Φ) w hρ, hw])).symm
    rw [hx]
    apply Subgroup.list_prod_mem
    intro y hy
    rw [List.mem_reverse, List.mem_map] at hy
    rcases hy with ⟨i, _, rfl⟩
    fin_cases i
    · exact hr₀_mem
    · exact hr₁_mem
  · have hm0 : (oddWalk Φ m).face 0 = (evenWalk Φ 1).face 0 := by
      rw [← hm, h0_eq, h1_mem]
    rw [oddWalk_face_zero] at hm0
    have heq : evenWalk Φ (m + 1) = evenWalk Φ 1 := (evenWalk_face_zero_eq_iff Φ (m + 1) 1).mp hm0
    have heq0 : evenWalk Φ m = Φ := by
      have h1 := congrArg (fun Λ ↦ ((step01Equiv Q) ^ (-1 : ℤ)) Λ) heq
      change evenWalk (evenWalk Φ (m + 1)) (-1) = evenWalk (evenWalk Φ 1) (-1) at h1
      rw [← evenWalk_add, ← evenWalk_add] at h1
      simpa using h1
    have hodd : oddWalk Φ m = Φ.adj 0 := by
      rw [oddWalk, heq0]
    have hact : actFlag Φ g = actFlag Φ r₀ := by
      rw [hm, hodd, actFlag_rankTwoRefl]
    exact absurd (eq_of_actFlag_eq (n := 2) hact) hne

end RankTwo

end PaperLib.AbstractPolytope
