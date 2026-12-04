module

public import PaperLib.Combinatorics.IntegerTiling.Tijdeman

import Mathlib.Combinatorics.Pigeonhole

/-!
# Newman Periodicity and Integer Dilation for Translational Tilings

This module establishes Newman's periodicity theorem for translational tilings of $\mathbb{Z}$ by
finite nonempty tiles, lifts arbitrary modular tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$
(for sets $A \subset \mathbb{Z}$ injective modulo $M$) back to periodic integer tilings, and
proves Tijdeman's coprime dilation theorem directly on $\mathbb{Z}$.

## Main declarations

* `Int.exists_pos_periodic_of_isComplement_finset`: **Newman's Periodicity Theorem** — for any
  nonempty finite subset $D \subset \mathbb{Z}$ and $L \subseteq \mathbb{Z}$ with
  $D \oplus L = \mathbb{Z}$, there exists $M > 0$ such that $L + M = L$.
* `Int.isComplement_of_injOn_zmod_isTiling`, `Int.isComplement_periodicComplement_iff`: lifting an
  injective modular reduction $A \bmod M$ tiling $B \subseteq \mathbb{Z}/M\mathbb{Z}$ to an
  $M$-periodic translational tiling $A \oplus \mathrm{periodicComplement}(M, B) = \mathbb{Z}$.
* `Int.injOn_mul_of_isComplement_finset`, `Int.isComplement_image_mul_of_isComplement_finset`,
  `Int.isComplement_image_mul_of_zero_mem`: **Tijdeman's Dilation Theorem on $\mathbb{Z}$** — if
  $D \subset \mathbb{Z}$ is nonempty, $D \oplus L = \mathbb{Z}$, and $\gcd(\ell, |D|) = 1$, then
  $d \mapsto \ell d$ is injective on $D$ and $(\ell \cdot D) \oplus L = \mathbb{Z}$ (including the
  normalized specialization $0 \in D \cap L$).
* `Int.exists_not_isComplement_image_mul_of_not_coprime`: sharpness counterexample showing that
  the coprimality hypothesis in Tijdeman's dilation theorem cannot be dropped.
-/

open scoped Pointwise

namespace Int

section NewmanPeriodicity

private lemma isComplement_vadd_left_iff {D : Set ℤ} {L : Set ℤ} (c : ℤ) :
    AddSubgroup.IsComplement (c +ᵥ D) L ↔ AddSubgroup.IsComplement D L := by
  simp only [AddSubgroup.isComplement_iff_existsUnique]
  refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
  · obtain ⟨⟨⟨u, hu⟩, ⟨l, hl⟩⟩, hsum, huniq⟩ := h (g + c)
    rcases Set.mem_vadd_set.mp hu with ⟨d, hd, rfl⟩
    refine ⟨(⟨d, hd⟩, ⟨l, hl⟩), ?_, ?_⟩
    · dsimp only at hsum ⊢; rw [vadd_eq_add] at hsum; linarith
    · rintro ⟨⟨d', hd'⟩, ⟨l', hl'⟩⟩ hsum'
      have heq := huniq (⟨c +ᵥ d', Set.vadd_mem_vadd_set hd'⟩, ⟨l', hl'⟩) (by
        dsimp only at hsum' ⊢; rw [vadd_eq_add]; linarith)
      have hd_eq : d' = d := by
        have h1 : c +ᵥ d' = c +ᵥ d := congrArg Subtype.val (Prod.ext_iff.mp heq).1
        simpa [vadd_eq_add] using h1
      have hl_eq : l' = l := congrArg Subtype.val (Prod.ext_iff.mp heq).2
      exact Prod.ext (Subtype.ext hd_eq) (Subtype.ext hl_eq)
  · obtain ⟨⟨⟨d, hd⟩, ⟨l, hl⟩⟩, hsum, huniq⟩ := h (g - c)
    refine ⟨(⟨c +ᵥ d, Set.vadd_mem_vadd_set hd⟩, ⟨l, hl⟩), ?_, ?_⟩
    · dsimp only at hsum ⊢; rw [vadd_eq_add]; linarith
    · rintro ⟨⟨u', hu'⟩, ⟨l', hl'⟩⟩ hsum'
      rcases Set.mem_vadd_set.mp hu' with ⟨d', hd', rfl⟩
      have heq := huniq (⟨d', hd'⟩, ⟨l', hl'⟩) (by
        dsimp only at hsum' ⊢; rw [vadd_eq_add] at hsum'; linarith)
      have hd_eq : d' = d := congrArg Subtype.val (Prod.ext_iff.mp heq).1
      have hl_eq : l' = l := congrArg Subtype.val (Prod.ext_iff.mp heq).2
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hl_eq)
      simp [hd_eq]

private lemma isComplement_finset_vadd_iff {D : Finset ℤ} {L : Set ℤ} (c : ℤ) :
    AddSubgroup.IsComplement ((c +ᵥ D : Finset ℤ) : Set ℤ) L ↔
      AddSubgroup.IsComplement (D : Set ℤ) L := by
  rw [Finset.coe_vadd_finset]
  exact isComplement_vadd_left_iff c

private lemma exists_pos_periodic_of_singleton_zero {L : Set ℤ}
    (h : AddSubgroup.IsComplement (({0} : Finset ℤ) : Set ℤ) L) :
    ∀ t : ℤ, t + (1 : ℤ) ∈ L ↔ t ∈ L := by
  have hL : L = Set.univ := by
    rw [Finset.coe_singleton] at h
    exact AddSubgroup.isComplement_singleton_left.mp h
  intro t
  simp [hL]

private noncomputable def overlapWindow (D : Finset ℤ) (L : Set ℤ) (w : ℕ) (n : ℤ) :
    Finset ℕ := by
  classical
  exact (Finset.range w).filter fun r ↦ ∃ d ∈ D, ∃ l ∈ L, l < n ∧ d + l = n + (r : ℤ)

private lemma mem_overlapWindow_iff {D : Finset ℤ} {L : Set ℤ} {w : ℕ} {n : ℤ} {r : ℕ} :
    r ∈ overlapWindow D L w n ↔ r < w ∧ ∃ d ∈ D, ∃ l ∈ L, l < n ∧ d + l = n + (r : ℤ) := by
  classical
  simp [overlapWindow, Finset.mem_filter, Finset.mem_range]

private lemma zero_notMem_overlapWindow_iff_mem {D : Finset ℤ} {L : Set ℤ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) {w : ℕ} (hw : 0 < w) (n : ℤ) :
    0 ∉ overlapWindow D L w n ↔ n ∈ L := by
  rw [mem_overlapWindow_iff]
  refine ⟨fun hnot ↦ ?_, fun hn ⟨_, d, hd, l, hl, hl_lt, hsum⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨d, hd⟩, ⟨l, hl⟩⟩, hsum, _⟩ :=
      (AddSubgroup.isComplement_iff_existsUnique.mp hcomp) n
    have hd_mem : d ∈ D := Finset.mem_coe.mp hd
    have hdl : d + l = n := hsum
    rcases lt_or_eq_of_le (hnonneg d hd_mem) with hd_pos | hd0
    · have hl_lt : l < n := by linarith
      exact absurd ⟨hw, d, hd_mem, l, hl, hl_lt, by simpa using hdl⟩ hnot
    · have hl_eq : l = n := by linarith
      exact hl_eq ▸ hl
  · have hsum' : (0 : ℤ) + n = d + l := by simpa using hsum.symm
    have hpair := hcomp.1 (a₁ := (⟨0, Finset.mem_coe.mpr h0D⟩, ⟨n, hn⟩))
      (a₂ := (⟨d, Finset.mem_coe.mpr hd⟩, ⟨l, hl⟩)) hsum'
    have hl_eq : n = l := congrArg Subtype.val (Prod.ext_iff.mp hpair).2
    linarith

private lemma overlapWindow_succ_iff {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    (n : ℤ) {r : ℕ} (hr : r < w) :
    r ∈ overlapWindow D L w (n + 1) ↔
      (r + 1 < w ∧ r + 1 ∈ overlapWindow D L w n) ∨
        (0 ∉ overlapWindow D L w n ∧ (r + 1 : ℤ) ∈ D) := by
  rw [mem_overlapWindow_iff, mem_overlapWindow_iff,
    zero_notMem_overlapWindow_iff_mem hcomp h0D hnonneg hw n]
  refine ⟨fun ⟨_, d, hd, l, hl, hl_lt, hsum⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl_lt) with hl_lt_n | rfl
    · left
      have hd_le : d ≤ (w : ℤ) := hle d hd
      have hr1_lt : r + 1 < w := by
        have hpos : (r : ℤ) + 1 < (w : ℤ) := by linarith
        exact_mod_cast hpos
      refine ⟨hr1_lt, hr1_lt, d, hd, l, hl, hl_lt_n, ?_⟩
      push_cast; linarith
    · right
      refine ⟨hl, ?_⟩
      have hd_eq : d = (r + 1 : ℤ) := by linarith
      exact hd_eq ▸ hd
  · refine ⟨hr, ?_⟩
    rcases h with ⟨_, _, d, hd, l, hl, hl_lt, hsum⟩ | ⟨hnL, hrD⟩
    · refine ⟨d, hd, l, hl, by linarith, ?_⟩
      push_cast at hsum; linarith
    · exact ⟨(r + 1 : ℤ), hrD, n, hnL, lt_add_one n, by ring⟩

private lemma pred_mem_iff_max_mem_overlapWindow_succ {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    (hwD : (w : ℤ) ∈ D) (n : ℤ) :
    n ∈ L ↔ w - 1 ∈ overlapWindow D L w (n + 1) := by
  have hw_lt : w - 1 < w := Nat.sub_lt hw zero_lt_one
  rw [overlapWindow_succ_iff hcomp h0D hnonneg hle hw n hw_lt]
  have hnot_lt : ¬ (w - 1 + 1 < w) := by omega
  have hcast_eq : ((w - 1 : ℕ) : ℤ) + 1 = (w : ℤ) := by
    have : w - 1 + 1 = w := Nat.sub_add_cancel hw
    exact_mod_cast this
  rw [zero_notMem_overlapWindow_iff_mem hcomp h0D hnonneg hw n]
  simp [hnot_lt, hcast_eq, hwD]

private lemma overlapWindow_subset_of_succ_eq {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    (hwD : (w : ℤ) ∈ D) {m n : ℤ}
    (hsucc : overlapWindow D L w (m + 1) = overlapWindow D L w (n + 1)) :
    overlapWindow D L w m ⊆ overlapWindow D L w n := by
  have hm_iff_n : m ∈ L ↔ n ∈ L := by
    rw [pred_mem_iff_max_mem_overlapWindow_succ hcomp h0D hnonneg hle hw hwD m,
      pred_mem_iff_max_mem_overlapWindow_succ hcomp h0D hnonneg hle hw hwD n, hsucc]
  intro s hs
  have hs_lt : s < w := (mem_overlapWindow_iff.mp hs).1
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · by_contra hns
    have hnL : n ∈ L := (zero_notMem_overlapWindow_iff_mem hcomp h0D hnonneg hw n).mp hns
    have hm0 : 0 ∉ overlapWindow D L w m :=
      (zero_notMem_overlapWindow_iff_mem hcomp h0D hnonneg hw m).mpr (hm_iff_n.mpr hnL)
    exact hm0 hs
  · have hs1_lt : s - 1 < w := by omega
    have hs_eq : (s - 1) + 1 = s := Nat.sub_add_cancel hs_pos
    have hs_cast : ((s - 1 : ℕ) : ℤ) + 1 = (s : ℤ) := by exact_mod_cast hs_eq
    have hs1_succ_m : s - 1 ∈ overlapWindow D L w (m + 1) := by
      rw [overlapWindow_succ_iff hcomp h0D hnonneg hle hw m hs1_lt]
      left
      refine ⟨hs_eq.symm ▸ hs_lt, ?_⟩
      rwa [hs_eq]
    have hs1_succ_n : s - 1 ∈ overlapWindow D L w (n + 1) := hsucc ▸ hs1_succ_m
    rw [overlapWindow_succ_iff hcomp h0D hnonneg hle hw n hs1_lt] at hs1_succ_n
    rcases hs1_succ_n with ⟨_, hs_n⟩ | ⟨hn0, hsD⟩
    · rwa [hs_eq] at hs_n
    · have hnL : n ∈ L :=
        (zero_notMem_overlapWindow_iff_mem hcomp h0D hnonneg hw n).mp hn0
      have hmL : m ∈ L := hm_iff_n.mpr hnL
      rcases mem_overlapWindow_iff.mp hs with ⟨_, d, hd, l, hl, hl_lt, _⟩
      have hsD' : (s : ℤ) ∈ D := hs_cast ▸ hsD
      have hpair := hcomp.1 (a₁ := (⟨d, Finset.mem_coe.mpr hd⟩, ⟨l, hl⟩))
        (a₂ := (⟨(s : ℤ), Finset.mem_coe.mpr hsD'⟩, ⟨m, hmL⟩)) (by dsimp; linarith)
      have hl_eq : l = m := congrArg Subtype.val (Prod.ext_iff.mp hpair).2
      linarith

private lemma overlapWindow_eq_of_succ_eq {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    (hwD : (w : ℤ) ∈ D) {m n : ℤ}
    (hsucc : overlapWindow D L w (m + 1) = overlapWindow D L w (n + 1)) :
    overlapWindow D L w m = overlapWindow D L w n :=
  Finset.Subset.antisymm
    (overlapWindow_subset_of_succ_eq hcomp h0D hnonneg hle hw hwD hsucc)
    (overlapWindow_subset_of_succ_eq hcomp h0D hnonneg hle hw hwD hsucc.symm)

private lemma overlapWindow_eq_of_eq {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    {m n : ℤ} (hmn : overlapWindow D L w m = overlapWindow D L w n) :
    overlapWindow D L w (m + 1) = overlapWindow D L w (n + 1) := by
  ext r
  by_cases hr : r < w
  · rw [overlapWindow_succ_iff hcomp h0D hnonneg hle hw m hr,
      overlapWindow_succ_iff hcomp h0D hnonneg hle hw n hr, hmn]
  · simp [mem_overlapWindow_iff, hr]

private lemma overlapWindow_add_period_eq {D : Finset ℤ} {L : Set ℤ} {w : ℕ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) (h0D : (0 : ℤ) ∈ D)
    (hnonneg : ∀ d ∈ D, 0 ≤ d) (hle : ∀ d ∈ D, d ≤ (w : ℤ)) (hw : 0 < w)
    (hwD : (w : ℤ) ∈ D) {M : ℤ} {n₀ : ℤ}
    (hinit : overlapWindow D L w (n₀ + M) = overlapWindow D L w n₀) :
    ∀ n : ℤ, overlapWindow D L w (n + M) = overlapWindow D L w n := by
  have hup : ∀ k : ℕ, overlapWindow D L w ((n₀ + (k : ℤ)) + M) =
      overlapWindow D L w (n₀ + (k : ℤ)) := by
    intro k
    induction k with
    | zero => simpa using hinit
    | succ k ih =>
      have h1 : (n₀ + ((k + 1 : ℕ) : ℤ)) + M = (n₀ + (k : ℤ) + M) + 1 := by push_cast; ring
      have h2 : n₀ + ((k + 1 : ℕ) : ℤ) = (n₀ + (k : ℤ)) + 1 := by push_cast; ring
      rw [h1, h2]
      exact overlapWindow_eq_of_eq hcomp h0D hnonneg hle hw ih
  have hdown : ∀ k : ℕ, overlapWindow D L w ((n₀ - (k : ℤ)) + M) =
      overlapWindow D L w (n₀ - (k : ℤ)) := by
    intro k
    induction k with
    | zero => simpa using hinit
    | succ k ih =>
      have h1 : (n₀ - ((k + 1 : ℕ) : ℤ) + M) + 1 = (n₀ - (k : ℤ)) + M := by push_cast; ring
      have h2 : (n₀ - ((k + 1 : ℕ) : ℤ)) + 1 = n₀ - (k : ℤ) := by push_cast; ring
      exact overlapWindow_eq_of_succ_eq hcomp h0D hnonneg hle hw hwD (by rwa [h1, h2])
  intro n
  rcases Int.eq_nat_or_neg (n - n₀) with ⟨k, hk | hk⟩
  · have hn : n = n₀ + (k : ℤ) := by linarith
    rw [hn]; exact hup k
  · have hn : n = n₀ - (k : ℤ) := by linarith
    rw [hn]; exact hdown k

/-- **Newman's Periodicity Theorem**: if $D \subset \mathbb{Z}$ is a nonempty finite set and
$L \subseteq \mathbb{Z}$ is a complementary tile ($D \oplus L = \mathbb{Z}$), then $L$ is
periodic with some positive period $M > 0$. -/
public theorem exists_pos_periodic_of_isComplement_finset {D : Finset ℤ} (hD : D.Nonempty)
    {L : Set ℤ} (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) :
    ∃ M : ℕ, 0 < M ∧ ∀ t : ℤ, t + (M : ℤ) ∈ L ↔ t ∈ L := by
  classical
  set m : ℤ := D.min' hD
  set D' : Finset ℤ := (-m) +ᵥ D
  have hcomp' : AddSubgroup.IsComplement (D' : Set ℤ) L :=
    (isComplement_finset_vadd_iff (-m)).mpr hcomp
  have hmD : m ∈ D := D.min'_mem hD
  have h0D' : (0 : ℤ) ∈ D' := by
    rw [Finset.mem_vadd_finset]
    exact ⟨m, hmD, by simp [vadd_eq_add]⟩
  have hD'ne : D'.Nonempty := ⟨0, h0D'⟩
  have hnonneg : ∀ d ∈ D', 0 ≤ d := by
    intro d hd
    rcases Finset.mem_vadd_finset.mp hd with ⟨x, hx, rfl⟩
    have hx_ge : m ≤ x := D.min'_le x hx
    rw [vadd_eq_add]
    linarith
  set wZ : ℤ := D'.max' hD'ne
  have hwZ_nonneg : 0 ≤ wZ := hnonneg wZ (D'.max'_mem hD'ne)
  set w : ℕ := wZ.toNat
  have hw_cast : (w : ℤ) = wZ := Int.toNat_of_nonneg hwZ_nonneg
  have hle : ∀ d ∈ D', d ≤ (w : ℤ) := fun d hd ↦ hw_cast.symm ▸ D'.le_max' d hd
  rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
  · have hD'_eq : D' = {0} := by
      ext d
      simp only [Finset.mem_singleton]
      refine ⟨fun hd ↦ ?_, fun hd ↦ hd ▸ h0D'⟩
      have h0 : 0 ≤ d := hnonneg d hd
      have h1 : d ≤ 0 := by simpa [hw0] using hle d hd
      linarith
    rw [hD'_eq] at hcomp'
    exact ⟨1, zero_lt_one, exists_pos_periodic_of_singleton_zero hcomp'⟩
  · have hwD' : (w : ℤ) ∈ D' := hw_cast.symm ▸ D'.max'_mem hD'ne
    let f : Fin (2 ^ w + 1) → (Finset.range w).powerset := fun i ↦
      ⟨overlapWindow D' L w (i : ℤ), Finset.mem_powerset.mpr
        (Finset.filter_subset _ (Finset.range w))⟩
    have hcard : Fintype.card (Finset.range w).powerset < Fintype.card (Fin (2 ^ w + 1)) := by
      simp [Fintype.card_coe, Finset.card_powerset, Finset.card_range]
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hwin_eq : ∀ a b : Fin (2 ^ w + 1), a < b →
        overlapWindow D' L w (a : ℤ) = overlapWindow D' L w (b : ℤ) →
        ∃ M : ℕ, 0 < M ∧ ∀ t : ℤ, t + (M : ℤ) ∈ L ↔ t ∈ L := by
      intro a b hab hEq
      have hM_pos : 0 < (b : ℕ) - (a : ℕ) := Nat.sub_pos_of_lt hab
      set M : ℕ := (b : ℕ) - (a : ℕ)
      have hM_eq : (a : ℤ) + (M : ℤ) = (b : ℤ) := by
        have : (a : ℕ) + M = (b : ℕ) := Nat.add_sub_cancel' hab.le
        exact_mod_cast this
      have hinit : overlapWindow D' L w ((a : ℤ) + (M : ℤ)) = overlapWindow D' L w (a : ℤ) := by
        rw [hM_eq, hEq.symm]
      have hper_win := overlapWindow_add_period_eq hcomp' h0D' hnonneg hle hw_pos hwD' hinit
      refine ⟨M, hM_pos, fun t ↦ ?_⟩
      rw [← zero_notMem_overlapWindow_iff_mem hcomp' h0D' hnonneg hw_pos (t + (M : ℤ)),
        ← zero_notMem_overlapWindow_iff_mem hcomp' h0D' hnonneg hw_pos t, hper_win t]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hwin_eq i j hlt (congrArg Subtype.val hfeq)
    · exact hwin_eq j i hgt (congrArg Subtype.val hfeq.symm)

end NewmanPeriodicity

section PeriodicLiftAndTijdeman

/-- Lifting a cyclic tiling $(A \bmod M) \oplus B = \mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) from an
integer set $A \subset \mathbb{Z}$ on which reduction modulo $M$ is injective yields an
$M$-periodic translational tiling $A \oplus \mathrm{periodicComplement}(M, B) = \mathbb{Z}$. -/
public theorem isComplement_of_injOn_zmod_isTiling {M : ℕ} [NeZero M] {A : Finset ℤ}
    {B : Finset (ZMod M)} (hinj : Set.InjOn (Int.cast : ℤ → ZMod M) A)
    (htil : ZMod.IsTiling (A.image (Int.cast : ℤ → ZMod M)) B) :
    AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement M B) := by
  rw [AddSubgroup.isComplement_iff_existsUnique]
  intro n
  obtain ⟨⟨a₀, b₀⟩, ⟨hab₀, hsum₀⟩, huniq₀⟩ :=
    (ZMod.isTiling_iff_existsUnique.mp htil) (n : ZMod M)
  rcases Finset.mem_product.mp hab₀ with ⟨ha₀_img, hb₀⟩
  rcases Finset.mem_image.mp ha₀_img with ⟨a, haA, rfl⟩
  set l : ℤ := n - a
  have hl_mem : l ∈ ZMod.periodicComplement M B := by
    rw [ZMod.mem_periodicComplement_iff]
    have hl_cast : (l : ZMod M) = b₀ := by
      dsimp only [l]
      dsimp only at hsum₀
      rw [Int.cast_sub, ← hsum₀, add_sub_cancel_left]
    exact hl_cast ▸ hb₀
  refine ⟨(⟨a, Finset.mem_coe.mpr haA⟩, ⟨l, hl_mem⟩), add_sub_cancel a n, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨l', hl'⟩⟩ hsum'
  have ha'A : a' ∈ A := Finset.mem_coe.mp ha'
  have hb' : (l' : ZMod M) ∈ B := ZMod.mem_periodicComplement_iff.mp hl'
  have hsum_mod' : (a' : ZMod M) + (l' : ZMod M) = (n : ZMod M) := by
    have hc := congrArg (Int.cast : ℤ → ZMod M) hsum'
    simpa using hc
  have ha'_img : (a' : ZMod M) ∈ A.image (Int.cast : ℤ → ZMod M) :=
    Finset.mem_image_of_mem _ ha'A
  have heq := huniq₀ ((a' : ZMod M), (l' : ZMod M))
    ⟨Finset.mem_product.mpr ⟨ha'_img, hb'⟩, hsum_mod'⟩
  have ha_mod_eq : (a' : ZMod M) = (a : ZMod M) := (Prod.ext_iff.mp heq).1
  have ha_eq : a' = a := hinj ha' haA ha_mod_eq
  subst ha_eq
  have hl_eq : l' = l := by dsimp only [l]; linarith [hsum']
  exact Prod.ext rfl (Subtype.ext hl_eq)

/-- Equivalence characterizing $M$-periodic integer tilings $A \oplus
\mathrm{periodicComplement}(M, B) = \mathbb{Z}$ ($M \ne 0$) via modular injectivity and
cyclic tiling $(A \bmod M) \oplus B = \mathbb{Z}/M\mathbb{Z}$. -/
public theorem isComplement_periodicComplement_iff {M : ℕ} [NeZero M] {A : Finset ℤ}
    {B : Finset (ZMod M)} :
    AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement M B) ↔
      Set.InjOn (Int.cast : ℤ → ZMod M) A ∧
        ZMod.IsTiling (A.image (Int.cast : ℤ → ZMod M)) B := by
  refine ⟨fun hcomp ↦ ?_, fun ⟨hinj, htil⟩ ↦ isComplement_of_injOn_zmod_isTiling hinj htil⟩
  obtain ⟨hinj, B', hT_eq, htil'⟩ := ZMod.exists_isTiling_of_isComplement_periodic
    (ZMod.add_period_mem_periodicComplement_iff B) hcomp
  have hB_eq : B' = B := by
    ext b
    have hmem : ((b.val : ℤ) : ZMod M) ∈ B' ↔ ((b.val : ℤ) : ZMod M) ∈ B := by
      rw [← ZMod.mem_periodicComplement_iff (M := M),
        ← ZMod.mem_periodicComplement_iff (M := M), hT_eq]
    simpa using hmem
  exact ⟨hinj, hB_eq ▸ htil'⟩

private lemma exists_periodic_tiling_reduction {D : Finset ℤ} (hD : D.Nonempty)
    {L : Set ℤ} (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) :
    ∃ (M : ℕ) (_ : NeZero M) (B : Finset (ZMod M)),
      L = ZMod.periodicComplement M B ∧
      Set.InjOn (Int.cast : ℤ → ZMod M) D ∧
      ZMod.IsTiling (D.image (Int.cast : ℤ → ZMod M)) B ∧
      (D.image (Int.cast : ℤ → ZMod M)).card = D.card := by
  obtain ⟨M, hM_pos, hper⟩ := exists_pos_periodic_of_isComplement_finset hD hcomp
  have hNe : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨hinj, B, hL_eq, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper hcomp
  exact ⟨M, hNe, B, hL_eq, hinj, htil, Finset.card_image_of_injOn hinj⟩

/-- **Tijdeman's Dilation Theorem on $\mathbb{Z}$ (injectivity)**: if $D \subset \mathbb{Z}$ is
nonempty, $D \oplus L = \mathbb{Z}$, and $\ell \in \mathbb{Z}$ is coprime to $|D|$, then
multiplication by $\ell$ is injective on $D$. -/
public theorem injOn_mul_of_isComplement_finset {D : Finset ℤ} (hD : D.Nonempty) {L : Set ℤ}
    (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) {l : ℤ}
    (hl : IsCoprime l (D.card : ℤ)) :
    Set.InjOn (fun d : ℤ ↦ l * d) (D : Set ℤ) := by
  obtain ⟨M, hNe, B, _, hinj, htil, hcard⟩ := exists_periodic_tiling_reduction hD hcomp
  have hl_img : IsCoprime l ((D.image (Int.cast : ℤ → ZMod M)).card : ℤ) := by
    rwa [hcard]
  have hinj_zmod := htil.injOn_dilateSet_left hl_img
  intro d₁ hd₁ d₂ hd₂ heq
  have hcast : ((l : ZMod M) * (d₁ : ZMod M)) = ((l : ZMod M) * (d₂ : ZMod M)) := by
    have h := congrArg (Int.cast : ℤ → ZMod M) heq
    simpa [Int.cast_mul] using h
  have hmod_eq := hinj_zmod (Finset.mem_image_of_mem _ hd₁) (Finset.mem_image_of_mem _ hd₂) hcast
  exact hinj hd₁ hd₂ hmod_eq

/-- **Tijdeman's Dilation Theorem on $\mathbb{Z}$**: if $D \subset \mathbb{Z}$ is nonempty,
$D \oplus L = \mathbb{Z}$, and $\ell \in \mathbb{Z}$ is coprime to $|D|$, then
$(\ell \cdot D) \oplus L = \mathbb{Z}$. -/
public theorem isComplement_image_mul_of_isComplement_finset {D : Finset ℤ} (hD : D.Nonempty)
    {L : Set ℤ} (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) {l : ℤ}
    (hl : IsCoprime l (D.card : ℤ)) :
    AddSubgroup.IsComplement ((D.image (fun d : ℤ ↦ l * d) : Finset ℤ) : Set ℤ) L := by
  obtain ⟨M, hNe, B, hL_eq, hinj, htil, hcard⟩ := exists_periodic_tiling_reduction hD hcomp
  have hl_img : IsCoprime l ((D.image (Int.cast : ℤ → ZMod M)).card : ℤ) := by
    rwa [hcard]
  have hinj_zmod := htil.injOn_dilateSet_left hl_img
  have htil_dil : ZMod.IsTiling (ZMod.dilateSet l (D.image (Int.cast : ℤ → ZMod M))) B :=
    htil.dilateSet_left hl_img
  have himg_eq :
      (D.image (fun d : ℤ ↦ l * d)).image (Int.cast : ℤ → ZMod M) =
        ZMod.dilateSet l (D.image (Int.cast : ℤ → ZMod M)) := by
    ext x
    simp only [Finset.mem_image, ZMod.mem_dilateSet_iff]
    constructor
    · rintro ⟨y, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨(d : ZMod M), ⟨d, hd, rfl⟩, by simp [Int.cast_mul]⟩
    · rintro ⟨z, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨l * d, ⟨d, hd, rfl⟩, by simp [Int.cast_mul]⟩
  have hinj_dil : Set.InjOn (Int.cast : ℤ → ZMod M) (D.image (fun d : ℤ ↦ l * d)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    rcases Finset.mem_image.mp hy₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨d₂, hd₂, rfl⟩
    have hcast : ((l : ZMod M) * (d₁ : ZMod M)) = ((l : ZMod M) * (d₂ : ZMod M)) := by
      simpa [Int.cast_mul] using heq
    have hmod_eq := hinj_zmod (Finset.mem_image_of_mem _ hd₁) (Finset.mem_image_of_mem _ hd₂) hcast
    rw [hinj hd₁ hd₂ hmod_eq]
  rw [hL_eq]
  exact isComplement_of_injOn_zmod_isTiling hinj_dil (himg_eq ▸ htil_dil)

/-- Tijdeman's Dilation Theorem on $\mathbb{Z}$ under the normalization $0 \in D \cap L$: if
$D \oplus L = \mathbb{Z}$ with $0 \in D$, $0 \in L$, and $\gcd(\ell, |D|) = 1$, then
$(\ell \cdot D) \oplus L = \mathbb{Z}$ with $0 \in (\ell \cdot D) \cap L$. -/
public theorem isComplement_image_mul_of_zero_mem {D : Finset ℤ} {L : Set ℤ} (h0D : (0 : ℤ) ∈ D)
    (h0L : (0 : ℤ) ∈ L) (hcomp : AddSubgroup.IsComplement (D : Set ℤ) L) {l : ℤ}
    (hl : IsCoprime l (D.card : ℤ)) :
    (0 : ℤ) ∈ D.image (fun d : ℤ ↦ l * d) ∧ (0 : ℤ) ∈ L ∧
      AddSubgroup.IsComplement ((D.image (fun d : ℤ ↦ l * d) : Finset ℤ) : Set ℤ) L :=
  ⟨Finset.mem_image.mpr ⟨0, h0D, mul_zero l⟩, h0L,
    isComplement_image_mul_of_isComplement_finset ⟨0, h0D⟩ hcomp hl⟩

end PeriodicLiftAndTijdeman

section Sharpness

/-- Sharpness counterexample for Tijdeman's dilation theorem on $\mathbb{Z}$: for $D = \{0, 2\}$
and $L = \mathrm{periodicComplement}(12, \{0, 1, 4, 5, 8, 9\})$, $D \oplus L = \mathbb{Z}$, yet
the non-coprime dilation $\ell = 2$ ($\neg\,\mathrm{IsCoprime}\,2\,|D|$) produces
$2 \cdot D = \{0, 4\}$ with $\neg\,\mathrm{IsComplement}\,(2 \cdot D)\,L$. -/
public theorem exists_not_isComplement_image_mul_of_not_coprime :
    ∃ (D : Finset ℤ) (L : Set ℤ),
      D = {0, 2} ∧ AddSubgroup.IsComplement (D : Set ℤ) L ∧
      ¬ IsCoprime (2 : ℤ) (D.card : ℤ) ∧
      D.image (fun d : ℤ ↦ 2 * d) = ({0, 4} : Finset ℤ) ∧
      ¬ AddSubgroup.IsComplement ((D.image (fun d : ℤ ↦ 2 * d) : Finset ℤ) : Set ℤ) L := by
  let A : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  have htil : ZMod.IsTiling A B := by
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
  let D : Finset ℤ := ZMod.liftToInt A
  let L : Set ℤ := ZMod.periodicComplement 12 B
  have hD_eq : D = {0, 2} := by decide
  have hcomp : AddSubgroup.IsComplement (D : Set ℤ) L :=
    htil.isComplement_liftToInt_periodicComplement
  have hncop : ¬ IsCoprime (2 : ℤ) (D.card : ℤ) := by
    have hc : D.card = 2 := by rw [hD_eq]; decide
    rw [hc]
    rintro ⟨u, v, huv⟩
    lia
  have himg_eq : D.image (fun d : ℤ ↦ 2 * d) = ({0, 4} : Finset ℤ) := by
    rw [hD_eq]; decide
  have hnot_comp :
      ¬ AddSubgroup.IsComplement ((D.image (fun d : ℤ ↦ 2 * d) : Finset ℤ) : Set ℤ) L := by
    rw [himg_eq]
    intro hcomp'
    have hnot_til : ¬ ZMod.IsTiling ({0, 4} : Finset (ZMod 12)) B := by
      rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
    have hcomp_iff := isComplement_periodicComplement_iff.mp hcomp'
    have himg_mod :
        (({0, 4} : Finset ℤ).image (Int.cast : ℤ → ZMod 12)) = ({0, 4} : Finset (ZMod 12)) := by
      decide
    exact hnot_til (himg_mod ▸ hcomp_iff.2)
  exact ⟨D, L, hD_eq, hcomp, hncop, himg_eq, hnot_comp⟩

end Sharpness

end Int
