module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import PaperLib.Combinatorics.SimpleGraph.ForcingArcSet.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tailless, Backtrackless, Closed (TBC) Walks and Cycles Below Twice the Girth

This module develops tailless, backtrackless, closed (TBC) walks on arbitrary simple graphs:

1. **Backtrackless and TBC walks**: defines `SimpleGraph.Walk.IsBacktrackless` and
   `SimpleGraph.Walk.IsTBC`, characterizes backtrackless walks via vertex indexing
   (`SimpleGraph.Walk.isBacktrackless_iff_getVert`), proves every TBC walk has length at least `3`
   (`SimpleGraph.Walk.IsTBC.three_le_length`), proves every simple cycle is TBC
   (`SimpleGraph.Walk.IsCycle.isTBC`), and proves equivalence with dart-level non-backtracking
   closed walks (`SimpleGraph.Walk.isTBC_iff_isNonBacktracking`).
2. **Periodic sequence equivalence and girth bound**: proves `SimpleGraph.Walk.isTBC_iff_periodic`
   identifying TBC walks of length `t` with `t`-periodic `ℤ`-indexed non-backtracking walks, and
   deduces `SimpleGraph.Walk.IsTBC.egirth_le_length` and `SimpleGraph.IsAcyclic.not_isTBC`.
3. **Coincidence with simple cycles below `2 * G.egirth`**: proves
   `SimpleGraph.Walk.isTBC_iff_isCycle_of_lt_two_mul_egirth`, together with preservation under
   locally injective graph homomorphisms (`SimpleGraph.Walk.IsBacktrackless.map_iff`,
   `SimpleGraph.Walk.IsTBC.map_iff`).

## Main declarations

* `SimpleGraph.Walk.IsBacktrackless`, `SimpleGraph.Walk.isBacktrackless_nil`,
  `SimpleGraph.Walk.isBacktrackless_singleton`, `SimpleGraph.Walk.isBacktrackless_cons_cons`,
  `SimpleGraph.Walk.isBacktrackless_def`, `SimpleGraph.Walk.isBacktrackless_iff_getVert`,
  `SimpleGraph.Walk.isBacktrackless_iff_getVert'`, `SimpleGraph.Walk.IsBacktrackless.of_cons`.
* `SimpleGraph.Walk.IsTBC`, `SimpleGraph.Walk.isTBC_def`, `SimpleGraph.Walk.isTBC_iff`,
  `SimpleGraph.Walk.IsTBC.ne_nil`, `SimpleGraph.Walk.IsTBC.isBacktrackless`,
  `SimpleGraph.Walk.IsTBC.tailless`, `SimpleGraph.Walk.IsTBC.three_le_length`,
  `SimpleGraph.Walk.IsCycle.isTBC`, `SimpleGraph.Walk.isTBC_iff_periodic`,
  `SimpleGraph.Walk.IsTBC.egirth_le_length`, `SimpleGraph.IsAcyclic.not_isTBC`,
  `SimpleGraph.Walk.IsTBC.isCycle_of_lt_two_mul_egirth`,
  `SimpleGraph.Walk.isTBC_iff_isCycle_of_lt_two_mul_egirth`,
  `SimpleGraph.Walk.isTBC_iff_isNonBacktracking`.
* `SimpleGraph.Walk.IsBacktrackless.of_map`, `SimpleGraph.Walk.IsBacktrackless.map`,
  `SimpleGraph.Walk.IsBacktrackless.map_iff`, `SimpleGraph.Walk.IsTBC.of_map`,
  `SimpleGraph.Walk.IsTBC.map`, `SimpleGraph.Walk.IsTBC.map_iff`.

## Formalization notes

None.
-/

@[expose] public section

namespace SimpleGraph

namespace Walk

section TBC

variable {α : Type*} {G : SimpleGraph α}

/-- A walk `w` in `G` is *backtrackless* if no step immediately reverses the preceding step,
that is, consecutive triples of vertices along `w` have distinct endpoints. -/
def IsBacktrackless : ∀ {u v : α}, G.Walk u v → Prop
  | _, _, Walk.nil => True
  | _, _, Walk.cons _ Walk.nil => True
  | u, _, Walk.cons _ (Walk.cons (v := w) h₂ q) => u ≠ w ∧ IsBacktrackless (Walk.cons h₂ q)

/-- The nil walk is backtrackless. -/
@[simp]
lemma isBacktrackless_nil (u : α) : (Walk.nil : G.Walk u u).IsBacktrackless := trivial

/-- Every single-edge walk is backtrackless. -/
@[simp]
lemma isBacktrackless_singleton {u v : α} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).IsBacktrackless := trivial

/-- Unfolding `IsBacktrackless` on a walk of length at least `2`. -/
@[simp, grind =]
lemma isBacktrackless_cons_cons {u v w z : α} (h₁ : G.Adj u v) (h₂ : G.Adj v w) (q : G.Walk w z) :
    (Walk.cons h₁ (Walk.cons h₂ q)).IsBacktrackless ↔
      u ≠ w ∧ (Walk.cons h₂ q).IsBacktrackless := Iff.rfl

/-- Definitional characterization of `IsBacktrackless` via `getVert`. -/
lemma isBacktrackless_def :
    ∀ {u v : α} (w : G.Walk u v),
      w.IsBacktrackless ↔ ∀ r : ℕ, r + 2 ≤ w.length → w.getVert r ≠ w.getVert (r + 2)
  | u, _, Walk.nil => by simp
  | u, v, Walk.cons h Walk.nil => by simp
  | u, z, Walk.cons h₁ (Walk.cons (v := w) h₂ q) => by
    rw [isBacktrackless_cons_cons, isBacktrackless_def (Walk.cons h₂ q)]
    refine ⟨fun ⟨huw, hrest⟩ r hr ↦ ?_, fun hall ↦ ⟨?_, fun r hr ↦ ?_⟩⟩
    · cases r with
      | zero => simpa using huw
      | succ r' => exact hrest r' (by simp only [Walk.length_cons] at hr ⊢; omega)
    · simpa using hall 0 (by simp)
    · simpa [Walk.length_cons] using hall (r + 1) (by simp only [Walk.length_cons] at hr ⊢; omega)

/-- Characterization of `IsBacktrackless` via vertex indices `r` with `r + 2 ≤ w.length`. -/
theorem isBacktrackless_iff_getVert {u v : α} (w : G.Walk u v) :
    w.IsBacktrackless ↔ ∀ r : ℕ, r + 2 ≤ w.length → w.getVert r ≠ w.getVert (r + 2) :=
  isBacktrackless_def w

/-- Symmetric characterization of `IsBacktrackless` at interior indices `1 ≤ r ≤ w.length - 1`. -/
theorem isBacktrackless_iff_getVert' {u v : α} (w : G.Walk u v) :
    w.IsBacktrackless ↔
      ∀ r : ℕ, 1 ≤ r → r + 1 ≤ w.length → w.getVert (r - 1) ≠ w.getVert (r + 1) := by
  rw [isBacktrackless_iff_getVert]
  refine ⟨fun h r hr1 hr2 ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr1
    simpa [Nat.add_assoc] using h r' (by omega)
  · simpa [Nat.add_assoc] using h (r + 1) (by omega) (by omega)

/-- Subwalk tail of a backtrackless walk is backtrackless. -/
lemma IsBacktrackless.of_cons {u v z : α} {h : G.Adj u v} {w : G.Walk v z}
    (hw : (Walk.cons h w).IsBacktrackless) : w.IsBacktrackless := by
  cases w with
  | nil => exact isBacktrackless_nil _
  | cons h₂ q => exact (isBacktrackless_cons_cons h h₂ q).mp hw |>.2

/-- A closed walk `w : G.Walk u u` is *tailless, backtrackless, and closed* (TBC) if it is
non-nil, backtrackless, and satisfies `w.getVert 1 ≠ w.getVert (w.length - 1)`. -/
def IsTBC {u : α} (w : G.Walk u u) : Prop :=
  w ≠ Walk.nil ∧ w.IsBacktrackless ∧ w.getVert 1 ≠ w.getVert (w.length - 1)

/-- Definitional expansion of `SimpleGraph.Walk.IsTBC`. -/
lemma isTBC_def {u : α} (w : G.Walk u u) :
    w.IsTBC ↔ w ≠ Walk.nil ∧ w.IsBacktrackless ∧ w.getVert 1 ≠ w.getVert (w.length - 1) := Iff.rfl

/-- Characterization of `SimpleGraph.Walk.IsTBC`. -/
@[simp, grind =]
lemma isTBC_iff {u : α} (w : G.Walk u u) :
    w.IsTBC ↔ w ≠ Walk.nil ∧ w.IsBacktrackless ∧ w.getVert 1 ≠ w.getVert (w.length - 1) := Iff.rfl

/-- A TBC walk is non-nil. -/
lemma IsTBC.ne_nil {u : α} {w : G.Walk u u} (hw : w.IsTBC) : w ≠ Walk.nil := hw.1

/-- A TBC walk is backtrackless. -/
lemma IsTBC.isBacktrackless {u : α} {w : G.Walk u u} (hw : w.IsTBC) : w.IsBacktrackless := hw.2.1

/-- A TBC walk is tailless at its basepoint. -/
lemma IsTBC.tailless {u : α} {w : G.Walk u u} (hw : w.IsTBC) :
    w.getVert 1 ≠ w.getVert (w.length - 1) := hw.2.2

/-- Every TBC walk has length at least `3`. -/
theorem IsTBC.three_le_length {u : α} {w : G.Walk u u} (hw : w.IsTBC) : 3 ≤ w.length := by
  by_contra! hlt
  have hne0 : w.length ≠ 0 := Walk.length_eq_zero_iff.not.mpr (Walk.eq_nil_iff_nil.not.mp hw.ne_nil)
  rcases (by omega : w.length = 1 ∨ w.length = 2) with h1 | h2
  · cases w with
    | nil => simp at h1
    | @cons _ v _ hadj q =>
      simp only [Walk.length_cons] at h1
      obtain rfl := Walk.eq_of_length_eq_zero (by omega : q.length = 0)
      exact G.ne_of_adj hadj rfl
  · have htl := hw.tailless
    rw [h2] at htl
    exact htl rfl

/-- Every simple cycle is a TBC walk. -/
theorem IsCycle.isTBC {u : α} {w : G.Walk u u} (hw : w.IsCycle) : w.IsTBC := by
  refine ⟨hw.ne_nil, (isBacktrackless_iff_getVert w).mpr fun r hr ↦ ?_, hw.snd_ne_penultimate⟩
  simpa [Nat.add_assoc] using hw.getVert_sub_one_ne_getVert_add_one (i := r + 1) (by omega)

private structure PeriodicTBC {β : Type*} (H : SimpleGraph β) (t : ℕ) where
  pos : 0 < t
  seq : ℤ → β
  periodic : ∀ k : ℤ, seq (k + t) = seq k
  adj : ∀ k : ℤ, H.Adj (seq k) (seq (k + 1))
  no_backtrack : ∀ k : ℤ, seq (k + 1) ≠ seq (k - 1)

private def periodicTBC_of_segment {β : Type*} (H : SimpleGraph β) (m : ℕ) (hm : 3 ≤ m)
    (f : ℤ → β) (hper : f (m : ℤ) = f 0)
    (hadj : ∀ i : ℕ, i < m → H.Adj (f i) (f (i + 1)))
    (hnb : ∀ i : ℕ, 0 < i → i + 1 ≤ m → f (i + 1) ≠ f (i - 1))
    (htl : f 1 ≠ f ((m - 1 : ℕ) : ℤ)) : PeriodicTBC H m where
  pos := by omega
  seq k := f (k % (m : ℤ)).toNat
  periodic k := by rw [Int.add_emod_right]
  adj k := by
    have hm_z : (0 : ℤ) < m := by omega
    set q := k / (m : ℤ)
    set r := (k % (m : ℤ)).toNat
    have hr_lt : r < m := by have := Int.emod_lt_of_pos k hm_z; omega
    have hr_z : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hm_z.ne')
    have hk_eq : k + 1 = ((r + 1 : ℕ) : ℤ) + q * (m : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
      rw [← hr_z] at hdiv
      push_cast
      linarith
    rw [hk_eq, Int.add_mul_emod_self_right]
    by_cases hr1 : r + 1 < m
    · rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      simpa [Nat.cast_add, Nat.cast_one] using hadj r hr_lt
    · have hr_eq : r + 1 = m := by omega
      rw [hr_eq, Int.emod_self]
      change H.Adj (f r) (f 0)
      rw [← hper, ← hr_eq]
      simpa [Nat.cast_add, Nat.cast_one] using hadj r hr_lt
  no_backtrack k := by
    have hm_z : (0 : ℤ) < m := by omega
    set q := k / (m : ℤ)
    set r := (k % (m : ℤ)).toNat
    have hr_lt : r < m := by have := Int.emod_lt_of_pos k hm_z; omega
    have hr_z : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hm_z.ne')
    have hdiv := Int.emod_add_mul_ediv k (m : ℤ)
    have hk1 : (k + 1) % (m : ℤ) = ((r + 1 : ℕ) : ℤ) % (m : ℤ) := by
      have h : k + 1 = ((r + 1 : ℕ) : ℤ) + q * (m : ℤ) := by
        rw [← hr_z] at hdiv
        push_cast
        linarith
      rw [h, Int.add_mul_emod_self_right]
    by_cases hr0 : r = 0
    · have hk1' : ((k + 1) % (m : ℤ)).toNat = 1 := by
        rw [hk1, hr0, zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
        rfl
      have hkm1' : ((k - 1) % (m : ℤ)).toNat = m - 1 := by
        have hr_zero : k % (m : ℤ) = 0 := by rw [← hr_z, hr0, Nat.cast_zero]
        have h : k - 1 = ((m - 1 : ℕ) : ℤ) + (q - 1) * (m : ℤ) := by
          have hm1_z : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [hr_zero, zero_add] at hdiv
          linarith
        rw [h, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hk1', hkm1']
      exact htl
    · have hkm1' : ((k - 1) % (m : ℤ)).toNat = r - 1 := by
        have h : k - 1 = ((r - 1 : ℕ) : ℤ) + q * (m : ℤ) := by
          have hr1_z : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
          rw [← hr_z] at hdiv
          linarith
        rw [h, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      by_cases hr1 : r + 1 < m
      · have hk1' : ((k + 1) % (m : ℤ)).toNat = r + 1 := by
          rw [hk1, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
        rw [hk1', hkm1']
        have ha1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
        have ha2 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [ha1, ha2]
        exact hnb r (by omega) (by omega)
      · have hr_eq : r + 1 = m := by omega
        have hk1' : ((k + 1) % (m : ℤ)).toNat = 0 := by
          rw [hk1, hr_eq, Int.emod_self]
          rfl
        rw [hk1', hkm1', Nat.cast_zero, ← hper]
        have hm1 : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
        have hm2 : ((m - 2 : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) - 1 := by omega
        have hr_sub : r - 1 = m - 2 := by omega
        rw [hr_sub, hm1, hm2]
        exact hnb (m - 1) (by omega) (by clear hr_sub; omega)

private lemma periodicTBC_of_segment_apply {β : Type*} (H : SimpleGraph β) (m : ℕ) (hm : 3 ≤ m)
    (f : ℤ → β) (hper : f (m : ℤ) = f 0)
    (hadj : ∀ i : ℕ, i < m → H.Adj (f i) (f (i + 1)))
    (hnb : ∀ i : ℕ, 0 < i → i + 1 ≤ m → f (i + 1) ≠ f (i - 1))
    (htl : f 1 ≠ f ((m - 1 : ℕ) : ℤ)) {n : ℕ} (hn : n < m) :
    (periodicTBC_of_segment H m hm f hper hadj hnb htl).seq n = f n := by
  dsimp [periodicTBC_of_segment]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private lemma periodicTBC_three_le {β : Type*} {H : SimpleGraph β} {t : ℕ}
    (p : PeriodicTBC H t) : 3 ≤ t := by
  by_contra! hlt
  have hpos := p.pos
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
  · have hper : p.seq (0 + 1) = p.seq 0 := by simpa using p.periodic 0
    exact (p.adj 0).ne hper.symm
  · have hper : p.seq (1 + 1) = p.seq (1 - 1) := by
      have h2 : (1 + 1 : ℤ) = (1 - 1 : ℤ) + (2 : ℕ) := by ring
      rw [h2, p.periodic]
    exact p.no_backtrack 1 hper

private def walkOfSeq {β : Type*} (H : SimpleGraph β) (f : ℤ → β) :
    ∀ (n : ℕ) (k : ℤ), (∀ i < n, H.Adj (f (k + i)) (f (k + i + 1))) →
      H.Walk (f k) (f (k + n))
  | 0, k, _ => Walk.copy Walk.nil rfl (by simp)
  | n + 1, k, hadj =>
    Walk.cons (by simpa using hadj 0 (Nat.zero_lt_succ n))
      ((walkOfSeq H f n (k + 1) fun i hi ↦ by
        have h := hadj (i + 1) (Nat.succ_lt_succ hi)
        have h1 : k + 1 + (i : ℤ) = k + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : k + 1 + (i : ℤ) + 1 = k + ((i + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        exact h1 ▸ h2 ▸ h).copy rfl (by push_cast; ring_nf))

private lemma length_walkOfSeq {β : Type*} (H : SimpleGraph β) (f : ℤ → β)
    (n : ℕ) (k : ℤ) (hadj : ∀ i < n, H.Adj (f (k + i)) (f (k + i + 1))) :
    (walkOfSeq H f n k hadj).length = n := by
  induction n generalizing k with
  | zero => simp [walkOfSeq]
  | succ n ih => simp [walkOfSeq, ih]

private lemma support_walkOfSeq {β : Type*} (H : SimpleGraph β) (f : ℤ → β)
    (n : ℕ) (k : ℤ) (hadj : ∀ i < n, H.Adj (f (k + i)) (f (k + i + 1))) :
    (walkOfSeq H f n k hadj).support = (List.range (n + 1)).map fun i : ℕ ↦ f (k + i) := by
  induction n generalizing k with
  | zero => simp [walkOfSeq]
  | succ n ih =>
    rw [walkOfSeq, Walk.support_cons, Walk.support_copy, ih (k + 1),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.cast_zero, add_zero, Function.comp_def, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    push_cast
    ring_nf

private lemma isCycle_of_injOn_seq {β : Type*} (H : SimpleGraph β) (f : ℤ → β) {t : ℕ}
    (ht3 : 3 ≤ t) (hper : f (0 + t) = f 0)
    (hadj : ∀ i < t, H.Adj (f i) (f (i + 1)))
    (hinj : ∀ a b : ℕ, a < b → b < t → f a ≠ f b) :
    ∃ c : H.Walk (f 0) (f 0), c.IsCycle ∧ c.length = t := by
  have hadj0 : ∀ i < t, H.Adj (f ((0 : ℤ) + i)) (f ((0 : ℤ) + i + 1)) := fun i hi ↦ by
    simpa using hadj i hi
  refine ⟨(walkOfSeq H f t 0 hadj0).copy rfl (by simpa using hper), ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · have hnil : ¬ (walkOfSeq H f t 0 hadj0).Nil := by
        rw [← Walk.length_eq_zero_iff, length_walkOfSeq]
        omega
      have hnil' : ¬ ((walkOfSeq H f t 0 hadj0).copy rfl (by simpa using hper)).Nil := by
        simpa [Walk.Nil] using hnil
      rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil', Walk.support_copy,
        support_walkOfSeq, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj heq
      rw [List.mem_range] at hi hj
      simp only [Function.comp_def, zero_add, Nat.succ_eq_add_one] at heq
      have h0t : f ((t : ℕ) : ℤ) = f ((0 : ℕ) : ℤ) := by simpa using hper
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_cases hjt : j + 1 < t
        · exact absurd heq (hinj (i + 1) (j + 1) (by omega) hjt)
        · have hjt_eq : j + 1 = t := by omega
          rw [hjt_eq, h0t] at heq
          exact absurd heq.symm (hinj 0 (i + 1) (by omega) (by omega))
      · rfl
      · by_cases hit : i + 1 < t
        · exact absurd heq.symm (hinj (j + 1) (i + 1) (by omega) hit)
        · have hit_eq : i + 1 = t := by omega
          rw [hit_eq, h0t] at heq
          exact absurd heq (hinj 0 (j + 1) (by omega) (by omega))
    · simp [length_walkOfSeq, ht3]
  · simp [length_walkOfSeq]

private lemma periodicTBC_egirth_le_and_injOn {β : Type*} (H : SimpleGraph β) :
    ∀ (t : ℕ) (p : PeriodicTBC H t),
      H.egirth ≤ t ∧ ((t : ℕ∞) < 2 * H.egirth → ∀ a b : ℕ, a < b → b < t → p.seq a ≠ p.seq b) := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro p
    by_cases hinj : ∀ a b : ℕ, a < b → b < t → p.seq a ≠ p.seq b
    · refine ⟨?_, fun _ ↦ hinj⟩
      obtain ⟨c, hc, hlen⟩ := isCycle_of_injOn_seq H p.seq (periodicTBC_three_le p)
        (p.periodic 0) (fun i _ ↦ p.adj i) hinj
      exact hlen ▸ hc.egirth_le_length
    · push Not at hinj
      obtain ⟨a₀, b₀, hab₀, hbt₀, heq₀⟩ := hinj
      have hexL : ∃ L : ℕ, 1 ≤ L ∧ ∃ i : ℕ, i + L < t ∧ p.seq i = p.seq (i + L) :=
        ⟨b₀ - a₀, by omega, a₀, by omega, by
          have hba : (a₀ : ℤ) + ((b₀ - a₀ : ℕ) : ℤ) = (b₀ : ℤ) := by omega
          rw [hba, heq₀]⟩
      let L₁ := Nat.find hexL
      obtain ⟨hL₁_pos, i, hiL₁_lt, hiL₁_eq⟩ := Nat.find_spec hexL
      have hmin : ∀ a b : ℕ, a < b → b < L₁ → p.seq (i + a) ≠ p.seq (i + b) := by
        intro a b hab hbL heq_ab
        refine Nat.find_min hexL (by omega : b - a < L₁) ⟨by omega, i + a, by omega, ?_⟩
        have h1 : ((i + a : ℕ) : ℤ) = (i : ℤ) + (a : ℤ) := by push_cast; ring
        have h2 : ((i + a : ℕ) : ℤ) + ((b - a : ℕ) : ℤ) = (i : ℤ) + (b : ℤ) := by omega
        rw [h1, add_assoc]
        have h3 : (a : ℤ) + ((b - a : ℕ) : ℤ) = (b : ℤ) := by omega
        rw [h3]
        exact heq_ab
      have hL₁_ge3 : 3 ≤ L₁ := by
        by_contra! hlt
        rcases (by omega : L₁ = 1 ∨ L₁ = 2) with h1 | h2
        · have hi1 : p.seq i = p.seq (i + 1) := by simpa [L₁, h1] using hiL₁_eq
          exact (p.adj i).ne hi1
        · have hi2 : p.seq i = p.seq (i + 2) := by simpa [L₁, h2] using hiL₁_eq
          have hnb := p.no_backtrack ((i : ℤ) + 1)
          have ha1 : (i : ℤ) + 1 + 1 = (i : ℤ) + 2 := by ring
          have ha2 : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
          rw [ha1, ha2] at hnb
          exact hnb hi2.symm
      let p₁ := periodicTBC_of_segment H L₁ hL₁_ge3 (fun k ↦ p.seq (i + k))
        (by simpa using hiL₁_eq.symm)
        (fun s _ ↦ by
          have ha : (i : ℤ) + ((s : ℕ) : ℤ) + 1 = (i : ℤ) + ((s + 1 : ℕ) : ℤ) := by
            push_cast; ring
          exact ha ▸ p.adj (i + s))
        (fun s hs _ ↦ by
          have hnb := p.no_backtrack ((i : ℤ) + (s : ℤ))
          have ha1 : (i : ℤ) + (s : ℤ) + 1 = (i : ℤ) + ((s : ℤ) + 1) := by ring
          have ha2 : (i : ℤ) + (s : ℤ) - 1 = (i : ℤ) + ((s : ℤ) - 1) := by ring
          rwa [ha1, ha2] at hnb)
        (hmin 1 (L₁ - 1) (by omega) (by omega))
      have hinj₁ : ∀ a b : ℕ, a < b → b < L₁ → p₁.seq a ≠ p₁.seq b := fun a b hab hbL ↦ by
        rw [periodicTBC_of_segment_apply _ _ _ _ _ _ _ _ (hab.trans hbL),
          periodicTBC_of_segment_apply _ _ _ _ _ _ _ _ hbL]
        exact hmin a b hab hbL
      obtain ⟨c₁, hc₁, hlen₁⟩ := isCycle_of_injOn_seq H p₁.seq hL₁_ge3
        (p₁.periodic 0) (fun k _ ↦ p₁.adj k) hinj₁
      have hg_le_L₁ : H.egirth ≤ (L₁ : ℕ∞) := hlen₁ ▸ hc₁.egirth_le_length
      let L₂ := t - L₁
      have hL₂_pos : 1 ≤ L₂ := by omega
      let j : ℤ := (i : ℤ) + (L₁ : ℤ)
      have hjL₂ : p.seq (j + (L₂ : ℤ)) = p.seq j := by
        have hadd : j + (L₂ : ℤ) = (i : ℤ) + (t : ℕ) := by omega
        rw [hadd, p.periodic, ← hiL₁_eq]
      let S : Finset ℕ := (Finset.range (L₂ + 1)).filter fun s ↦
        2 * s ≤ L₂ ∧ ∀ m ≤ s, p.seq (j + m) = p.seq (j + ((L₂ - m : ℕ) : ℤ))
      have h0S : 0 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, fun m hm ↦ ?_⟩
        obtain rfl : m = 0 := by omega
        simpa using hjL₂.symm
      let r := S.max' ⟨0, h0S⟩
      obtain ⟨_, h2r_le, hr_pal⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
      have h2r2_le : 2 * r + 2 ≤ L₂ := by
        by_contra! hgt
        rcases (by omega : L₂ = 2 * r ∨ L₂ = 2 * r + 1) with hL₂_even | hL₂_odd
        · have hr1 : 1 ≤ r := by omega
          have hpal := hr_pal (r - 1) (by omega)
          have hnb := p.no_backtrack (j + (r : ℤ))
          have ha1 : j + (r : ℤ) + 1 = j + ((L₂ - (r - 1) : ℕ) : ℤ) := by omega
          have ha2 : j + (r : ℤ) - 1 = j + ((r - 1 : ℕ) : ℤ) := by omega
          rw [ha1, ha2] at hnb
          exact hnb hpal.symm
        · have hpal := hr_pal r le_rfl
          have hadj := p.adj (j + (r : ℤ))
          have ha1 : j + (r : ℤ) + 1 = j + ((L₂ - r : ℕ) : ℤ) := by omega
          rw [ha1] at hadj
          exact hadj.ne hpal
      have hr1_ne : p.seq (j + ((r + 1 : ℕ) : ℤ)) ≠ p.seq (j + ((L₂ - (r + 1) : ℕ) : ℤ)) := by
        intro heq
        have hmem : r + 1 ∈ S := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, by omega, fun m hm ↦ ?_⟩
          rcases eq_or_lt_of_le hm with rfl | hmlt
          · exact heq
          · exact hr_pal m (by omega)
        have hle := Finset.le_max' S (r + 1) hmem
        omega
      let t' := L₂ - 2 * r
      have ht'_ge3 : 3 ≤ t' := by
        by_contra! hlt
        have ht'_eq2 : t' = 2 := by omega
        have hidx : ((r + 1 : ℕ) : ℤ) = ((L₂ - (r + 1) : ℕ) : ℤ) := by omega
        exact hr1_ne (congrArg (fun z ↦ p.seq (j + z)) hidx)
      let j' : ℤ := j + (r : ℤ)
      have hj't' : p.seq (j' + (t' : ℤ)) = p.seq j' := by
        have ha : j' + (t' : ℤ) = j + ((L₂ - r : ℕ) : ℤ) := by omega
        exact ha ▸ (hr_pal r le_rfl).symm
      let p₂ := periodicTBC_of_segment H t' ht'_ge3 (fun k ↦ p.seq (j' + k))
        (by simpa using hj't')
        (fun s _ ↦ by
          have ha : j' + ((s : ℕ) : ℤ) + 1 = j' + ((s + 1 : ℕ) : ℤ) := by push_cast; ring
          exact ha ▸ p.adj (j' + s))
        (fun s hs _ ↦ by
          have hnb := p.no_backtrack (j' + (s : ℤ))
          have ha1 : j' + (s : ℤ) + 1 = j' + ((s : ℤ) + 1) := by ring
          have ha2 : j' + (s : ℤ) - 1 = j' + ((s : ℤ) - 1) := by ring
          rwa [ha1, ha2] at hnb)
        (by
          have ha1 : j' + ((1 : ℕ) : ℤ) = j + ((r + 1 : ℕ) : ℤ) := by omega
          have ha2 : j' + ((t' - 1 : ℕ) : ℤ) = j + ((L₂ - (r + 1) : ℕ) : ℤ) := by omega
          exact ha1 ▸ ha2 ▸ hr1_ne)
      have hg_le_t' : H.egirth ≤ (t' : ℕ∞) := (ih t' (by omega) p₂).1
      have h2g_le : 2 * H.egirth ≤ (t : ℕ∞) := by
        calc 2 * H.egirth
            = H.egirth + H.egirth := two_mul H.egirth
          _ ≤ (L₁ : ℕ∞) + (t' : ℕ∞) := add_le_add hg_le_L₁ hg_le_t'
          _ = ((L₁ + t' : ℕ) : ℕ∞) := by norm_cast
          _ ≤ (t : ℕ∞) := by exact_mod_cast (by omega : L₁ + t' ≤ t)
      have hg_le_t : H.egirth ≤ (t : ℕ∞) :=
        le_trans (le_mul_of_one_le_left (bot_le : (0 : ℕ∞) ≤ _) one_le_two) h2g_le
      exact ⟨hg_le_t, fun hlt ↦ absurd (lt_of_lt_of_le hlt h2g_le) (lt_irrefl _)⟩

private noncomputable def periodicSeqOfTBC {u : α} (w : G.Walk u u) (hw : w.IsTBC) :
    PeriodicTBC G w.length :=
  periodicTBC_of_segment G w.length hw.three_le_length (fun k ↦ w.getVert k.toNat)
    (by simp)
    (fun s hs ↦ by
      have ha : ((s : ℤ) + 1).toNat = s + 1 := by
        rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
      rw [Int.toNat_natCast, ha]
      exact w.adj_getVert_succ hs)
    (fun s hs0 hs1 ↦ by
      have ha1 : ((s : ℤ) + 1).toNat = s + 1 := by
        rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
      have ha2 : ((s : ℤ) - 1).toNat = s - 1 := by
        rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) from by omega, Int.toNat_natCast]
      rw [ha1, ha2]
      have hbl := (isBacktrackless_iff_getVert w).mp hw.isBacktrackless (s - 1) (by omega)
      have hadd : s - 1 + 2 = s + 1 := by omega
      exact (hadd ▸ hbl).symm)
    (by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.toNat_natCast, Int.toNat_natCast]
      exact hw.tailless)

/-- A closed walk `w : G.Walk u u` is TBC if and only if it is non-nil and its vertex sequence
extends to a `w.length`-periodic `ℤ`-sequence with adjacent consecutive vertices and no
backtracking. -/
theorem isTBC_iff_periodic {u : α} (w : G.Walk u u) :
    w.IsTBC ↔
      w ≠ Walk.nil ∧
        ∃ f : ℤ → α,
          (∀ i : ℕ, i ≤ w.length → f i = w.getVert i) ∧
          (∀ k : ℤ, f (k + w.length) = f k) ∧
          (∀ k : ℤ, G.Adj (f k) (f (k + 1))) ∧
          (∀ k : ℤ, f (k + 1) ≠ f (k - 1)) := by
  refine ⟨fun hw ↦ ⟨hw.ne_nil, ?_⟩, ?_⟩
  · let p := periodicSeqOfTBC w hw
    refine ⟨p.seq, fun i hi ↦ ?_, p.periodic, p.adj, p.no_backtrack⟩
    have ht3 := hw.three_le_length
    rcases eq_or_lt_of_le hi with rfl | hilt
    · rw [show (w.length : ℤ) = 0 + w.length from (zero_add _).symm, p.periodic 0, ← Nat.cast_zero]
      exact (periodicTBC_of_segment_apply G w.length ht3 _ _ _ _ _ (by omega : 0 < w.length)).trans
        (by simp)
    · exact (periodicTBC_of_segment_apply G w.length ht3 _ _ _ _ _ hilt).trans (by simp)
  · rintro ⟨hne, f, hagree, hper, hadj, hnb⟩
    have hne0 : w.length ≠ 0 := Walk.length_eq_zero_iff.not.mpr (Walk.eq_nil_iff_nil.not.mp hne)
    have ht3 : 3 ≤ w.length := by
      by_contra! hlt
      rcases (by omega : w.length = 1 ∨ w.length = 2) with h1 | h2
      · have hper0 : f (0 + 1) = f 0 := by simpa [h1] using hper 0
        exact (hadj 0).ne hper0.symm
      · have hper1 : f (1 + 1) = f (1 - 1) := by
          have h12 : (1 + 1 : ℤ) = (1 - 1 : ℤ) + (w.length : ℕ) := by omega
          rw [h12, hper]
        exact hnb 1 hper1
    refine ⟨hne, (isBacktrackless_iff_getVert w).mpr fun r hr ↦ ?_, ?_⟩
    · rw [← hagree r (by omega), ← hagree (r + 2) (by omega)]
      have h1 : ((r + 2 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have h2 : (r : ℤ) = ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h1, h2]
      exact (hnb (r + 1)).symm
    · rw [← hagree 1 (by omega), ← hagree (w.length - 1) (by omega)]
      have h1 : ((1 : ℕ) : ℤ) = (0 : ℤ) + 1 := rfl
      have h2 : ((w.length - 1 : ℕ) : ℤ) = ((0 : ℤ) - 1) + (w.length : ℕ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one]
        ring
      rw [h1, h2, hper]
      exact hnb 0

/-- Every TBC walk `w` has length at least `G.egirth`. -/
theorem IsTBC.egirth_le_length {u : α} {w : G.Walk u u} (hw : w.IsTBC) :
    G.egirth ≤ w.length :=
  (periodicTBC_egirth_le_and_injOn G w.length (periodicSeqOfTBC w hw)).1

/-- Every TBC walk of length strictly less than `2 * G.egirth` is a simple cycle. -/
theorem IsTBC.isCycle_of_lt_two_mul_egirth {u : α} {w : G.Walk u u} (hw : w.IsTBC)
    (hlt : (w.length : ℕ∞) < 2 * G.egirth) : w.IsCycle := by
  have hinj := (periodicTBC_egirth_le_and_injOn G w.length (periodicSeqOfTBC w hw)).2 hlt
  have ht3 := hw.three_le_length
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, ht3⟩
  have hnil : ¬ w.Nil := by rw [← Walk.length_eq_zero_iff]; omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil]
  have hsupp_tail : w.support.tail = (List.range w.length).map fun i : ℕ ↦ w.getVert (i + 1) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_tail, List.getElem_map, List.getElem_range]
    exact (w.getVert_eq_support_getElem (by simp at hi₁; omega)).symm
  rw [hsupp_tail]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  have hinj' : ∀ a b : ℕ, a < b → b < w.length → w.getVert a ≠ w.getVert b := by
    intro a b hab hbt
    have h1 := periodicTBC_of_segment_apply G w.length ht3
      (fun k ↦ w.getVert k.toNat) (by simp)
      (fun s hs ↦ by
        have ha : ((s : ℤ) + 1).toNat = s + 1 := by
          rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
        rw [Int.toNat_natCast, ha]
        exact w.adj_getVert_succ hs)
      (fun s hs0 hs1 ↦ by
        have ha1 : ((s : ℤ) + 1).toNat = s + 1 := by
          rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
        have ha2 : ((s : ℤ) - 1).toNat = s - 1 := by
          rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) from by omega, Int.toNat_natCast]
        rw [ha1, ha2]
        have hbl := (isBacktrackless_iff_getVert w).mp hw.isBacktrackless (s - 1) (by omega)
        have hadd : s - 1 + 2 = s + 1 := by omega
        exact (hadd ▸ hbl).symm)
      (by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.toNat_natCast, Int.toNat_natCast]
        exact hw.tailless)
      (hab.trans hbt)
    have h2 := periodicTBC_of_segment_apply G w.length ht3
      (fun k ↦ w.getVert k.toNat) (by simp)
      (fun s hs ↦ by
        have ha : ((s : ℤ) + 1).toNat = s + 1 := by
          rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
        rw [Int.toNat_natCast, ha]
        exact w.adj_getVert_succ hs)
      (fun s hs0 hs1 ↦ by
        have ha1 : ((s : ℤ) + 1).toNat = s + 1 := by
          rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) from by push_cast; rfl, Int.toNat_natCast]
        have ha2 : ((s : ℤ) - 1).toNat = s - 1 := by
          rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) from by omega, Int.toNat_natCast]
        rw [ha1, ha2]
        have hbl := (isBacktrackless_iff_getVert w).mp hw.isBacktrackless (s - 1) (by omega)
        have hadd : s - 1 + 2 = s + 1 := by omega
        exact (hadd ▸ hbl).symm)
      (by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.toNat_natCast, Int.toNat_natCast]
        exact hw.tailless)
      hbt
    have hseq := hinj a b hab hbt
    change (periodicSeqOfTBC w hw).seq a ≠ (periodicSeqOfTBC w hw).seq b at hseq
    dsimp [periodicSeqOfTBC] at hseq
    rw [h1, h2] at hseq
    simpa using hseq
  have h0 : u = w.getVert 0 := w.getVert_zero.symm
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hjt : j + 1 < w.length
    · exact absurd heq (hinj' (i + 1) (j + 1) (by omega) hjt)
    · have hjt_eq : j + 1 = w.length := by omega
      have hju : w.getVert (j + 1) = u := hjt_eq ▸ w.getVert_length
      exact absurd (heq.trans (hju.trans h0)).symm (hinj' 0 (i + 1) (by omega) (by omega))
  · rfl
  · by_cases hit : i + 1 < w.length
    · exact absurd heq.symm (hinj' (j + 1) (i + 1) (by omega) hit)
    · have hit_eq : i + 1 = w.length := by omega
      have hiu : w.getVert (i + 1) = u := hit_eq ▸ w.getVert_length
      exact absurd (heq.symm.trans (hiu.trans h0)).symm (hinj' 0 (j + 1) (by omega) (by omega))

/-- Below `2 * G.egirth`, closed TBC walks coincide with simple cycles. -/
theorem isTBC_iff_isCycle_of_lt_two_mul_egirth {u : α} (w : G.Walk u u)
    (hlt : (w.length : ℕ∞) < 2 * G.egirth) : w.IsTBC ↔ w.IsCycle :=
  ⟨fun hw ↦ hw.isCycle_of_lt_two_mul_egirth hlt, Walk.IsCycle.isTBC⟩

/-- If the image of a walk under a graph homomorphism is backtrackless, the walk itself is
backtrackless. -/
theorem IsBacktrackless.of_map {β : Type*} {H : SimpleGraph β} (f : G →g H) :
    ∀ {u v : α} {w : G.Walk u v}, (w.map f).IsBacktrackless → w.IsBacktrackless
  | _, _, Walk.nil, _ => isBacktrackless_nil _
  | _, _, Walk.cons _ Walk.nil, _ => isBacktrackless_singleton _
  | _, _, Walk.cons h₁ (Walk.cons h₂ q), hw => by
    rw [Walk.map_cons, Walk.map_cons, isBacktrackless_cons_cons] at hw
    exact (isBacktrackless_cons_cons h₁ h₂ q).mpr
      ⟨fun heq ↦ hw.1 (congrArg f heq), IsBacktrackless.of_map f hw.2⟩

/-- A locally injective graph homomorphism preserves backtrackless walks. -/
theorem IsBacktrackless.map {β : Type*} {H : SimpleGraph β} (f : G →g H)
    (hinj : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → f v₁ = f v₂ → v₁ = v₂) :
    ∀ {u v : α} {w : G.Walk u v}, w.IsBacktrackless → (w.map f).IsBacktrackless
  | _, _, Walk.nil, _ => isBacktrackless_nil _
  | _, _, Walk.cons _ Walk.nil, _ => isBacktrackless_singleton _
  | _, _, Walk.cons h₁ (Walk.cons h₂ q), hw => by
    rw [isBacktrackless_cons_cons] at hw
    rw [Walk.map_cons, Walk.map_cons, isBacktrackless_cons_cons]
    exact ⟨fun heq ↦ hw.1 (hinj _ _ _ h₁.symm h₂ heq), IsBacktrackless.map f hinj hw.2⟩

/-- Equivalence of `IsBacktrackless` under a locally injective graph homomorphism. -/
theorem IsBacktrackless.map_iff {β : Type*} {H : SimpleGraph β} (f : G →g H)
    (hinj : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → f v₁ = f v₂ → v₁ = v₂)
    {u v : α} (w : G.Walk u v) :
    (w.map f).IsBacktrackless ↔ w.IsBacktrackless :=
  ⟨IsBacktrackless.of_map f, IsBacktrackless.map f hinj⟩

/-- If the image of a closed walk under a graph homomorphism is TBC, the closed walk itself is TBC.
-/
theorem IsTBC.of_map {β : Type*} {H : SimpleGraph β} (f : G →g H)
    {u : α} {w : G.Walk u u} (hw : (w.map f).IsTBC) : w.IsTBC := by
  refine ⟨fun hnil ↦ hw.ne_nil (by subst hnil; rfl), IsBacktrackless.of_map f hw.isBacktrackless,
    ?_⟩
  intro heq
  apply hw.tailless
  simpa [Walk.length_map] using congrArg f heq

/-- A locally injective graph homomorphism preserves TBC walks. -/
theorem IsTBC.map {β : Type*} {H : SimpleGraph β} (f : G →g H)
    (hinj : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → f v₁ = f v₂ → v₁ = v₂)
    {u : α} {w : G.Walk u u} (hw : w.IsTBC) : (w.map f).IsTBC := by
  have h3 := hw.three_le_length
  refine ⟨by cases w with | nil => simp at h3 | cons _ _ => simp,
    IsBacktrackless.map f hinj hw.isBacktrackless, ?_⟩
  simp only [Walk.getVert_map, Walk.length_map]
  intro heq
  apply hw.tailless
  have hfirst : G.Adj u (w.getVert 1) := by simpa using w.adj_getVert_succ (by omega : 0 < w.length)
  have hlast : G.Adj (w.getVert (w.length - 1)) u := by
    have hadj := w.adj_getVert_succ (i := w.length - 1) (by omega)
    have hsub : w.length - 1 + 1 = w.length := by omega
    rwa [hsub, w.getVert_length] at hadj
  exact hinj u (w.getVert 1) (w.getVert (w.length - 1)) hfirst hlast.symm heq

/-- Equivalence of `IsTBC` under a locally injective graph homomorphism. -/
theorem IsTBC.map_iff {β : Type*} {H : SimpleGraph β} (f : G →g H)
    (hinj : ∀ u v₁ v₂, G.Adj u v₁ → G.Adj u v₂ → f v₁ = f v₂ → v₁ = v₂)
    {u : α} (w : G.Walk u u) :
    (w.map f).IsTBC ↔ w.IsTBC :=
  ⟨IsTBC.of_map f, IsTBC.map f hinj⟩

/-- A closed walk `w : G.Walk u u` is TBC if and only if it is non-backtracking in the sense of
`PaperLib.SimpleGraph.Walk.IsNonBacktracking`. -/
theorem isTBC_iff_isNonBacktracking {u : α} (w : G.Walk u u) :
    w.IsTBC ↔ PaperLib.SimpleGraph.Walk.IsNonBacktracking w := by
  rw [PaperLib.SimpleGraph.Walk.isNonBacktracking_iff]
  refine ⟨fun hw ↦ ⟨by rw [Walk.length_darts]; exact hw.three_le_length, fun i heq ↦ ?_⟩,
    fun ⟨h3, hnb⟩ ↦ ?_⟩
  · have hlen : w.darts.length = w.length := Walk.length_darts w
    have hi : i.1 < w.darts.length := i.2
    have hmod_lt : (i.1 + 1) % w.darts.length < w.darts.length := Nat.mod_lt _ i.pos
    have hprod := (Dart.ext_iff _ _).mp heq
    simp only [Fin.getElem_fin] at hprod
    rw [w.darts_getElem_eq_getVert _ hmod_lt, w.darts_getElem_eq_getVert _ hi] at hprod
    have h2 : w.getVert ((i.1 + 1) % w.darts.length + 1) = w.getVert i.1 := by
      simpa [Dart.toProd, Dart.symm] using congrArg Prod.snd hprod
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with hlt | heq_len
    · rw [Nat.mod_eq_of_lt hlt] at h2
      exact (isBacktrackless_iff_getVert w).mp hw.isBacktrackless i.1 (by omega) h2.symm
    · have hi_eq : i.1 = w.length - 1 := by omega
      have hmod0 : (i.1 + 1) % w.darts.length = 0 := by
        rw [← Nat.succ_eq_add_one, heq_len, Nat.mod_self]
      rw [hmod0, zero_add, hi_eq] at h2
      exact hw.tailless h2
  · rw [Walk.length_darts] at h3
    have hne : w ≠ Walk.nil := by
      intro hnil
      subst hnil
      simp at h3
    refine ⟨hne, (isBacktrackless_iff_getVert w).mpr fun r hr ↦ ?_, ?_⟩
    · have hr_lt : r < w.darts.length := by rw [Walk.length_darts]; omega
      have hr1_lt : r + 1 < w.darts.length := by rw [Walk.length_darts]; omega
      have hmod : (r + 1) % w.darts.length = r + 1 := Nat.mod_eq_of_lt hr1_lt
      intro heq
      apply hnb ⟨r, hr_lt⟩
      apply (Dart.ext_iff _ _).mpr
      simp only [Fin.getElem_fin, hmod]
      rw [w.darts_getElem_eq_getVert (r + 1) hr1_lt, w.darts_getElem_eq_getVert r hr_lt]
      refine Prod.ext rfl ?_
      simpa [Nat.add_assoc] using heq.symm
    · have hlen_pos : 0 < w.darts.length := by rw [Walk.length_darts]; omega
      have hm1_lt : w.darts.length - 1 < w.darts.length := Nat.sub_lt hlen_pos Nat.one_pos
      have hmod : (w.darts.length - 1 + 1) % w.darts.length = 0 := by
        rw [Nat.sub_add_cancel hlen_pos, Nat.mod_self]
      intro heq
      apply hnb ⟨w.darts.length - 1, hm1_lt⟩
      apply (Dart.ext_iff _ _).mpr
      simp only [Fin.getElem_fin, hmod]
      rw [w.darts_getElem_eq_getVert 0 hlen_pos,
        w.darts_getElem_eq_getVert (w.darts.length - 1) hm1_lt]
      refine Prod.ext ?_ ?_
      · dsimp [Dart.toProd, Dart.symm]
        rw [Nat.sub_add_cancel hlen_pos, Walk.length_darts, w.getVert_zero, w.getVert_length]
      · dsimp [Dart.toProd, Dart.symm]
        rw [Walk.length_darts]
        exact heq

end TBC

end Walk

/-- An acyclic graph admits no TBC walks. -/
theorem IsAcyclic.not_isTBC {α : Type*} {G : SimpleGraph α} (hG : G.IsAcyclic)
    {u : α} (w : G.Walk u u) : ¬ w.IsTBC := by
  intro hw
  have hle := hw.egirth_le_length
  rw [hG.egirth_eq_top, top_le_iff] at hle
  exact ENat.natCast_ne_top w.length hle

end SimpleGraph
