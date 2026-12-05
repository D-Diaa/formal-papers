module

public import PaperLib.Dynamics.Interval.Sharkovskii.Coppel

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import PaperLib.Dynamics.Interval.Covering

/-!
# Štefan Odd-Cycle Forcing and Sharkovskii Sharpness Realizations

Štefan odd-cycle periodic-orbit forcing on densely ordered conditionally complete linear orders
equipped with the order topology, together with concrete real-interval sharpness realizations for
the Sharkovskii hierarchy, building on `PaperLib.Dynamics.Interval.Sharkovskii.Coppel`:

1. **Štefan cycles and odd-cycle forcing**: the predicate `Dynamics.IsStefanCycle` encoding the
   canonical alternating orbit order
   $z_{2r} < z_{2r-2} < \dots < z_2 < z_0 < z_1 < z_3 < \dots < z_{2r-1}$ of an odd period
   $2r + 1$ ($r \ge 1$), and Štefan's forcing theorem
   (`Dynamics.IsStefanCycle.exists_minimalPeriod_of_sharkovskiiLe`), realizing every minimal period
   $n \ge 1$ with $2r + 1 \preceq_S n$ inside $[z_{2r}, z_{2r-1}]$ via interval covering cycles.
2. **Sharpness realizations and `[Nontrivial]` witnesses**: explicit continuous real-interval maps
   realizing exact minimal-period sets $\{1\}$ (`Dynamics.minimalPeriodSet_sq_Icc_zero_one`),
   $\{1, 2\}$ (`Dynamics.minimalPeriodSet_one_sub_Icc_zero_one`), and $\{1, 2, 4\}$
   (`Dynamics.periodFourSharpnessMap`,
   `Dynamics.minimalPeriodSet_periodFourSharpnessMap_Icc_zero_three`), together with positive and
   negative witnesses for `Dynamics.IsStefanCycle` on $\mathbb{R}$.

## Main declarations

- `Dynamics.IsStefanCycle`, `Dynamics.IsStefanCycle.exists_minimalPeriod_of_sharkovskiiLe`
- `Dynamics.minimalPeriodSet_sq_Icc_zero_one`, `Dynamics.minimalPeriodSet_one_sub_Icc_zero_one`
- `Dynamics.periodFourSharpnessMap`, `Dynamics.continuous_periodFourSharpnessMap`,
  `Dynamics.image_periodFourSharpnessMap_Icc_zero_three`,
  `Dynamics.minimalPeriodSet_periodFourSharpnessMap_Icc_zero_three`
- `Dynamics.exists_isStefanCycle_real`, `Dynamics.exists_not_isStefanCycle_real`
-/

@[expose] public section

namespace Dynamics

open Set Function

section StefanCycleDefs

variable {α : Type*} [Preorder α]

/-- A sequence $z : \mathbb{N} \to \alpha$ forms a **Štefan cycle** of odd period $2r + 1$
($r \ge 1$) for $f : \alpha \to \alpha$ if $f(z_m) = z_{m+1}$ for $0 \le m < 2r$, $f(z_{2r}) = z_0$,
and $z_{2r} < z_{2r-2} < \dots < z_2 < z_0 < z_1 < z_3 < \dots < z_{2r-1}$. -/
def IsStefanCycle (f : α → α) (r : ℕ) (z : ℕ → α) : Prop :=
  1 ≤ r ∧ (∀ m < 2 * r, f (z m) = z (m + 1)) ∧ f (z (2 * r)) = z 0 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k + 2) < z (2 * k)) ∧ z 2 < z 0 ∧ z 0 < z 1 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k - 1) < z (2 * k + 1))

lemma isStefanCycle_def (f : α → α) (r : ℕ) (z : ℕ → α) : IsStefanCycle f r z =
  (1 ≤ r ∧ (∀ m < 2 * r, f (z m) = z (m + 1)) ∧ f (z (2 * r)) = z 0 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k + 2) < z (2 * k)) ∧ z 2 < z 0 ∧ z 0 < z 1 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k - 1) < z (2 * k + 1))) := rfl

@[simp, grind =] lemma isStefanCycle_iff {f : α → α} {r : ℕ} {z : ℕ → α} : IsStefanCycle f r z ↔
  1 ≤ r ∧ (∀ m < 2 * r, f (z m) = z (m + 1)) ∧ f (z (2 * r)) = z 0 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k + 2) < z (2 * k)) ∧ z 2 < z 0 ∧ z 0 < z 1 ∧
  (∀ k, 1 ≤ k → k < r → z (2 * k - 1) < z (2 * k + 1)) := Iff.rfl

end StefanCycleDefs

section StefanCycleOrder

variable {α : Type*} [LinearOrder α]

private lemma stefan_even_le {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ r) :
    z (2 * j) ≤ z (2 * i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (h.2.2.2.1 j (by omega) (by omega)).le.trans (ih (Nat.lt_succ_iff.mp hlt) (by omega))

private lemma stefan_even_lt {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ r) :
    z (2 * j) < z (2 * i) :=
  (stefan_even_le h (by omega) hij hj).trans_lt (h.2.2.2.1 i hi (hij.trans_le hj))

private lemma stefan_odd_le {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {i j : ℕ} (hij : i ≤ j) (hj : j < r) :
    z (2 * i + 1) ≤ z (2 * j + 1) := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hstep : z (2 * j + 1) < z (2 * (j + 1) + 1) := by
        simpa [Nat.mul_add] using h.2.2.2.2.2.2 (j + 1) (by omega) hj
      exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans hstep.le

private lemma stefan_odd_lt {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {i j : ℕ} (hij : i < j) (hj : j < r) :
    z (2 * i + 1) < z (2 * j + 1) := by
  have hstep : z (2 * i + 1) < z (2 * (i + 1) + 1) := by
    simpa [Nat.mul_add] using h.2.2.2.2.2.2 (i + 1) (by omega) (by omega)
  exact hstep.trans_le (stefan_odd_le h hij hj)

private lemma stefan_mem_Icc {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {m : ℕ} (hm : m ≤ 2 * r) :
    z m ∈ Icc (z (2 * r)) (z (2 * r - 1)) := by
  have hr : 1 ≤ r := h.1
  have hz2r_le_z2 : z (2 * r) ≤ z 2 := by
    simpa using stefan_even_le h (i := 1) (j := r) le_rfl hr le_rfl
  have hz1_le_top : z 1 ≤ z (2 * r - 1) := by
    have h0 := stefan_odd_le h (i := 0) (j := r - 1) (Nat.zero_le _) (by omega)
    rwa [Nat.mul_zero, zero_add, show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at h0
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨hz2r_le_z2.trans h.2.2.2.2.1.le, h.2.2.2.2.2.1.le.trans hz1_le_top⟩
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact ⟨stefan_even_le h (by omega) (by omega) le_rfl,
        (stefan_even_le h le_rfl (by omega) (by omega)).trans
          (h.2.2.2.2.1.le.trans (h.2.2.2.2.2.1.le.trans hz1_le_top))⟩
    · have htop : z (2 * k + 1) ≤ z (2 * r - 1) := by
        have h0 := stefan_odd_le h (i := k) (j := r - 1) (by omega) (by omega)
        rwa [show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at h0
      exact ⟨hz2r_le_z2.trans (h.2.2.2.2.1.le.trans
        (h.2.2.2.2.2.1.le.trans (stefan_odd_le h (Nat.zero_le k) (by omega)))), htop⟩

private lemma stefan_minimalPeriod {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) {m : ℕ} (hm : m ≤ 2 * r) :
    minimalPeriod f (z m) = 2 * r + 1 := by
  have hiter0 : ∀ k ≤ 2 * r, f^[k] (z 0) = z k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih (by omega)]; exact h.2.1 k (by omega)
  have hper0 : IsPeriodicPt f (2 * r + 1) (z 0) := by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply', hiter0 (2 * r) le_rfl, h.2.2.1]
  have hinj : ∀ i ≤ 2 * r, ∀ j ≤ 2 * r, z i = z j → i = j := by
    intro i hi j hj hij
    wlog hle : i ≤ j generalizing i j
    · exact (this j hj i hi hij.symm (by omega)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    exfalso
    have hev_lt : ∀ k, 1 ≤ k → k ≤ r → z (2 * k) < z 0 := fun k hk1 hkr ↦
      (stefan_even_le h le_rfl hk1 hkr).trans_lt h.2.2.2.2.1
    have hodd_gt : ∀ k < r, z 0 < z (2 * k + 1) := fun k hkr ↦
      h.2.2.2.2.2.1.trans_le (stefan_odd_le h (Nat.zero_le k) hkr)
    rcases eq_or_ne i 0 with rfl | hi0
    · rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · exact (hev_lt k (by omega) (by omega)).ne' hij
      · exact (hodd_gt k (by omega)).ne hij
    · rcases Nat.even_or_odd' i with ⟨ki, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' j with ⟨kj, rfl | rfl⟩
      · exact (stefan_even_lt h (by omega) (by omega) (by omega)).ne' hij
      · exact ((hev_lt ki (by omega) (by omega)).trans (hodd_gt kj (by omega))).ne hij
      · exact ((hev_lt kj (by omega) (by omega)).trans (hodd_gt ki (by omega))).ne' hij
      · exact (stefan_odd_lt h (by omega) (by omega)).ne hij
  have hmp0 : minimalPeriod f (z 0) = 2 * r + 1 := by
    refine Nat.le_antisymm (hper0.minimalPeriod_le (by omega)) ?_
    by_contra! hlt
    have hpos : 0 < minimalPeriod f (z 0) := hper0.minimalPeriod_pos (by omega)
    have heq : f^[minimalPeriod f (z 0)] (z 0) = z 0 := iterate_minimalPeriod
    rw [hiter0 (minimalPeriod f (z 0)) (by omega)] at heq
    exact hpos.ne' (hinj _ (by omega) 0 (by omega) heq)
  rw [← hiter0 m hm, minimalPeriod_apply_iterate ⟨2 * r + 1, by omega, hper0⟩ m, hmp0]

private def stefanLeft {β : Type*} (z : ℕ → β) (m : ℕ) : β :=
  if m = 1 then z 0 else if m = 2 then z 2 else if m % 2 = 1 then z (m - 2) else z m

private def stefanRight {β : Type*} (z : ℕ → β) (m : ℕ) : β :=
  if m = 1 then z 1 else if m = 2 then z 0 else if m % 2 = 1 then z m else z (m - 2)

private lemma stefanLeft_odd {β : Type*} (z : ℕ → β) {k : ℕ} (hk : 1 ≤ k) :
    stefanLeft z (2 * k + 1) = z (2 * k - 1) := by
  unfold stefanLeft; split_ifs <;> first | omega | rfl

private lemma stefanRight_odd {β : Type*} (z : ℕ → β) {k : ℕ} (hk : 1 ≤ k) :
    stefanRight z (2 * k + 1) = z (2 * k + 1) := by
  unfold stefanRight; split_ifs <;> first | omega | rfl

private lemma stefanLeft_even {β : Type*} (z : ℕ → β) {k : ℕ} (hk : 2 ≤ k) :
    stefanLeft z (2 * k) = z (2 * k) := by
  unfold stefanLeft; split_ifs <;> first | omega | rfl

private lemma stefanRight_even {β : Type*} (z : ℕ → β) {k : ℕ} (hk : 2 ≤ k) :
    stefanRight z (2 * k) = z (2 * k - 2) := by
  unfold stefanRight; split_ifs <;> first | omega | rfl

private lemma stefan_interval_props {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r) {m : ℕ} (hm1 : 1 ≤ m) (hmr : m ≤ 2 * r) :
    stefanLeft z m < stefanRight z m ∧
    Icc (stefanLeft z m) (stefanRight z m) ⊆ Icc (z (2 * r)) (z (2 * r - 1)) ∧
    (m < 2 * r → Icc (stefanLeft z m) (stefanRight z m) ⊆ Icc (z (2 * r - 2)) (z (2 * r - 1))) := by
  have hev_r1 : z (2 * r - 2) ≤ z 2 := by
    have hev := stefan_even_le h (i := 1) (j := r - 1) le_rfl (by omega) (by omega)
    rwa [show 2 * (r - 1) = 2 * r - 2 by omega] at hev
  have hsub_all : ∀ {a b}, a ≤ m → a ≤ 2 * r → b ≤ 2 * r →
      Icc (z a) (z b) ⊆ Icc (z (2 * r)) (z (2 * r - 1)) := fun {_ _} _ ha hb ↦
    Icc_subset_Icc (stefan_mem_Icc h ha).1 (stefan_mem_Icc h hb).2
  unfold stefanLeft stefanRight; split_ifs with h1 h2 hodd
  · subst h1; exact ⟨h.2.2.2.2.2.1, hsub_all (by omega) (by omega) (by omega),
      fun _ ↦ Icc_subset_Icc (hev_r1.trans h.2.2.2.2.1.le) (stefan_mem_Icc h (by omega)).2⟩
  · subst h2; exact ⟨h.2.2.2.2.1, hsub_all le_rfl (by omega) (by omega),
      fun _ ↦ Icc_subset_Icc hev_r1 (stefan_mem_Icc h (by omega)).2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [show 2 * k + 1 - 2 = 2 * k - 1 by omega]
    have hodd_le := stefan_odd_le h (i := 0) (j := k - 1) (Nat.zero_le _) (by omega)
    rw [Nat.mul_zero, zero_add, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hodd_le
    exact ⟨h.2.2.2.2.2.2 k (by omega) (by omega), hsub_all (by omega) (by omega) hmr,
      fun _ ↦ Icc_subset_Icc (hev_r1.trans (h.2.2.2.2.1.le.trans (h.2.2.2.2.2.1.le.trans hodd_le)))
        (stefan_mem_Icc h hmr).2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have hlt : z (2 * k) < z (2 * k - 2) := by
      have hlt0 := h.2.2.2.1 (k - 1) (by omega) (by omega)
      rwa [show 2 * (k - 1) + 2 = 2 * k by omega, show 2 * (k - 1) = 2 * k - 2 by omega] at hlt0
    refine ⟨hlt, hsub_all le_rfl hmr (by omega),
      fun _ ↦ Icc_subset_Icc ?_ (stefan_mem_Icc h (by omega)).2⟩
    have hev := stefan_even_le h (i := k) (j := r - 1) (by omega) (by omega) (by omega)
    rwa [show 2 * (r - 1) = 2 * r - 2 by omega] at hev

end StefanCycleOrder

section StefanCycleForcing

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

private lemma stefan_covers_succ {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1))))
    {m : ℕ} (hm1 : 1 ≤ m) (hmr : m < 2 * r) :
    IntervalCovers f (stefanLeft z m) (stefanRight z m)
      (stefanLeft z (m + 1)) (stefanRight z (m + 1)) := by
  have hf_m := hf.mono (stefan_interval_props h hr2 hm1 hmr.le).2.1
  have hstep := h.2.1
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · change IntervalCovers f (z 0) (z 1) (z 2) (z 0)
    exact intervalCovers_of_ge_of_ge h.2.2.2.2.2.1.le h.2.2.2.2.1.le hf_m
      (hstep 1 (by omega)).le ((hstep 0 (by omega)).symm ▸ h.2.2.2.2.2.1.le)
  · rcases eq_or_ne m 2 with rfl | hm_ne2
    · rw [show (2 : ℕ) + 1 = 2 * 1 + 1 by rfl, stefanLeft_odd z le_rfl, stefanRight_odd z le_rfl]
      change IntervalCovers f (z 2) (z 0) (z 1) (z 3)
      exact intervalCovers_of_ge_of_ge h.2.2.2.2.1.le (h.2.2.2.2.2.2 1 le_rfl (by omega)).le hf_m
        (hstep 0 (by omega)).le (hstep 2 (by omega)).ge
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have hk2 : 2 ≤ k := by omega
        have hkr : k < r := by omega
        rw [stefanLeft_even z hk2, stefanRight_even z hk2] at hf_m ⊢
        rw [stefanLeft_odd z (by omega), stefanRight_odd z (by omega)]
        have hlt_src : z (2 * k) ≤ z (2 * k - 2) := by
          have hlt0 := (h.2.2.2.1 (k - 1) (by omega) (by omega)).le
          rwa [show 2 * (k - 1) + 2 = 2 * k by omega, show 2 * (k - 1) = 2 * k - 2 by omega] at hlt0
        refine intervalCovers_of_ge_of_ge hlt_src (h.2.2.2.2.2.2 k (by omega) hkr).le hf_m ?_
          (hstep (2 * k) (by omega)).ge
        rw [hstep (2 * k - 2) (by omega), show 2 * k - 2 + 1 = 2 * k - 1 by omega]
      · have hk1 : 1 ≤ k := by omega
        have hkr : k < r := by omega
        rw [stefanLeft_odd z hk1, stefanRight_odd z hk1] at hf_m ⊢
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
          stefanLeft_even z (by omega), stefanRight_even z (by omega),
          show 2 * (k + 1) - 2 = 2 * k by omega]
        have hlt_tgt : z (2 * (k + 1)) ≤ z (2 * k) := by
          simpa only [Nat.mul_add, Nat.mul_one] using (h.2.2.2.1 k hk1 hkr).le
        refine intervalCovers_of_ge_of_ge (h.2.2.2.2.2.2 k hk1 hkr).le hlt_tgt hf_m ?_ ?_
        · rw [hstep (2 * k + 1) (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        · rw [hstep (2 * k - 1) (by omega), show 2 * k - 1 + 1 = 2 * k by omega]

private lemma stefan_covers_one_one {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1)))) :
    IntervalCovers f (stefanLeft z 1) (stefanRight z 1) (stefanLeft z 1) (stefanRight z 1) := by
  change IntervalCovers f (z 0) (z 1) (z 0) (z 1)
  exact intervalCovers_of_ge_of_ge h.2.2.2.2.2.1.le h.2.2.2.2.2.1.le
    (hf.mono (stefan_interval_props h hr2 le_rfl (by omega)).2.1)
    ((h.2.1 1 (by omega)).symm ▸ h.2.2.2.2.1.le) (h.2.1 0 (by omega)).ge

private lemma stefan_covers_last_odd {f : α → α} {r : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1))))
    {k : ℕ} (hkr : k < r) :
    IntervalCovers f (stefanLeft z (2 * r)) (stefanRight z (2 * r))
      (stefanLeft z (2 * k + 1)) (stefanRight z (2 * k + 1)) := by
  have hp_last := stefan_interval_props h hr2 (by omega) le_rfl
  rw [stefanLeft_even z hr2, stefanRight_even z hr2] at hp_last ⊢
  have htop : z 0 ≤ z (2 * r - 1) := by
    have h0 := stefan_odd_le h (i := 0) (j := r - 1) (Nat.zero_le _) (by omega)
    rw [Nat.mul_zero, zero_add, show 2 * (r - 1) + 1 = 2 * r - 1 by omega] at h0
    exact h.2.2.2.2.2.1.le.trans h0
  have hcov_big : IntervalCovers f (z (2 * r)) (z (2 * r - 2)) (z 0) (z (2 * r - 1)) := by
    refine intervalCovers_of_le_of_le hp_last.1.le htop (hf.mono hp_last.2.1) h.2.2.1.le ?_
    rw [h.2.1 (2 * r - 2) (by omega), show 2 * r - 2 + 1 = 2 * r - 1 by omega]
  rcases eq_or_ne k 0 with rfl | hk0
  · exact hcov_big.mono_right le_rfl (stefan_mem_Icc h (by omega)).2 h.2.2.2.2.2.1.le
  · rw [stefanLeft_odd z (by omega), stefanRight_odd z (by omega)]
    have hbot_k : z 0 ≤ z (2 * k - 1) := by
      have h0 := stefan_odd_le h (i := 0) (j := k - 1) (Nat.zero_le _) (by omega)
      rw [Nat.mul_zero, zero_add, show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at h0
      exact h.2.2.2.2.2.1.le.trans h0
    exact hcov_big.mono_right hbot_k (stefan_mem_Icc h (by omega)).2
      (h.2.2.2.2.2.2 k (by omega) hkr).le

private lemma stefan_exists_from_cycle {f : α → α} {r m : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1)))) (hm2 : 2 ≤ m)
    {idx : ℕ → ℕ} (hidx_range : ∀ t ≤ m, 1 ≤ idx t ∧ idx t ≤ 2 * r)
    (hidx_cyc : idx m = idx 0) (hidx_last : idx (m - 1) = 2 * r)
    (hidx_init : ∀ t < m - 1, idx t < 2 * r)
    (hcov : ∀ t < m, IntervalCovers f (stefanLeft z (idx t)) (stefanRight z (idx t))
      (stefanLeft z (idx (t + 1))) (stefanRight z (idx (t + 1))))
    (hno_edge : ∀ x ∈ Icc (stefanLeft z (idx 0)) (stefanRight z (idx 0)),
      IsPeriodicPt f m x → f^[m - 1] x ≠ z (2 * r - 2)) :
    ∃ y ∈ Icc (z (2 * r)) (z (2 * r - 1)), minimalPeriod f y = m := by
  obtain ⟨x, hx0, hper, hitin⟩ := exists_periodic_orbit_of_cycle_intervalCovers (by omega : 1 ≤ m)
    (fun t ht ↦ hf.mono
      (stefan_interval_props h hr2 (hidx_range t ht.le).1 (hidx_range t ht.le).2).2.1)
    hcov (congr_arg (stefanLeft z) hidx_cyc) (congr_arg (stefanRight z) hidx_cyc)
  let y : α := f^[m - 1] x
  have hy_J2r : y ∈ Icc (z (2 * r)) (z (2 * r - 2)) := by
    have hmem := hitin (m - 1) (by omega)
    rwa [hidx_last, stefanLeft_even z hr2, stefanRight_even z hr2] at hmem
  have hy_in_big : y ∈ Icc (z (2 * r)) (z (2 * r - 1)) :=
    (stefan_interval_props h hr2 (by omega) le_rfl).2.1
      (by rwa [stefanLeft_even z hr2, stefanRight_even z hr2])
  have hy_lt_edge : y < z (2 * r - 2) := hy_J2r.2.lt_of_ne (hno_edge x hx0 hper)
  have hmp_x : minimalPeriod f x = m := by
    refine Nat.le_antisymm (hper.minimalPeriod_le (by omega)) ?_
    by_contra! hd_lt
    have hd_pos : 0 < minimalPeriod f x := hper.minimalPeriod_pos (by omega)
    let t : ℕ := m - 1 - minimalPeriod f x
    have hft_eq_y : f^[t] x = y := by
      dsimp only [y]
      rw [show m - 1 = t + minimalPeriod f x by omega, iterate_add_apply, iterate_minimalPeriod]
    have hidx_t_lt : idx t < 2 * r := hidx_init t (by omega)
    have hft_mem := (stefan_interval_props h hr2 (hidx_range t (by omega)).1 hidx_t_lt.le).2.2
      hidx_t_lt (hitin t (by omega))
    exact hy_lt_edge.not_ge (hft_eq_y ▸ hft_mem.1)
  exact ⟨y, hy_in_big, by rw [minimalPeriod_apply_iterate ⟨m, by omega, hper⟩ (m - 1), hmp_x]⟩

private def stefanIdxGt (u q t : ℕ) : ℕ :=
  if t ≤ u + 2 ∨ t = u + 2 * q + 6 then 1 else t - (u + 1)

private lemma stefanIdxGt_of_le {u q t : ℕ} (h : t ≤ u + 2) : stefanIdxGt u q t = 1 := by
  unfold stefanIdxGt; exact ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl h)).elim

private lemma stefanIdxGt_top (u q : ℕ) : stefanIdxGt u q (u + 2 * q + 6) = 1 := by
  unfold stefanIdxGt; simp

private lemma stefanIdxGt_of_mid {u q t : ℕ} (h1 : u + 3 ≤ t) (h2 : t < u + 2 * q + 6) :
    stefanIdxGt u q t = t - (u + 1) := by
  unfold stefanIdxGt
  exact ite_eq_right_iff.mpr fun hc ↦
    hc.elim (fun h ↦ (by linarith : False).elim) (fun h ↦ (h2.ne h).elim)

private lemma stefan_exists_gt {f : α → α} {r n : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1)))) (hn : 2 * r + 1 < n) :
    ∃ y ∈ Icc (z (2 * r)) (z (2 * r - 1)), minimalPeriod f y = n := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, r = q + 2 := ⟨r - 2, (Nat.sub_add_cancel hr2).symm⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, n = u + 2 * q + 6 :=
    ⟨n - (2 * q + 6), by
      have hsub := Nat.sub_add_cancel (show 2 * q + 6 ≤ n by linarith)
      linarith⟩
  have hpred : u + 2 * q + 6 - 1 = u + 2 * q + 5 := Nat.sub_eq_of_eq_add (by ring)
  have hidx0 : stefanIdxGt u q 0 = 1 := stefanIdxGt_of_le (Nat.zero_le _)
  have hidxn : stefanIdxGt u q (u + 2 * q + 6) = 1 := stefanIdxGt_top u q
  refine stefan_exists_from_cycle (m := u + 2 * q + 6) h hr2 hf (by linarith)
    (idx := stefanIdxGt u q)
    (fun t ht ↦ by
      unfold stefanIdxGt; split_ifs with hc
      · exact ⟨le_rfl, by linarith⟩
      · rw [not_or] at hc
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_iff.mpr (not_le.mp hc.1))
        subst hd
        have hlt : u + 2 + 1 + d < u + 2 * q + 6 := lt_of_le_of_ne ht hc.2
        have hsub : u + 2 + 1 + d - (u + 1) = d + 2 := by
          rw [show u + 2 + 1 + d = (u + 1) + (d + 2) by ring, Nat.add_sub_cancel_left]
        rw [hsub]; exact ⟨by linarith, by linarith⟩)
    (hidxn.trans hidx0.symm)
    (by
      rw [hpred, stefanIdxGt_of_mid (by linarith) (by linarith),
        show u + 2 * q + 5 = (u + 1) + 2 * (q + 2) by ring, Nat.add_sub_cancel_left])
    (fun t ht ↦ by
      rw [hpred] at ht
      unfold stefanIdxGt; split_ifs with hc
      · linarith
      · rw [not_or] at hc
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_iff.mpr (not_le.mp hc.1))
        subst hd
        have hsub : u + 2 + 1 + d - (u + 1) = d + 2 := by
          rw [show u + 2 + 1 + d = (u + 1) + (d + 2) by ring, Nat.add_sub_cancel_left]
        rw [hsub]; linarith)
    (fun t ht ↦ ?_) (fun x hx0 hper hy_eq ↦ ?_)
  · by_cases hts1 : t + 1 ≤ u + 2
    · rw [stefanIdxGt_of_le (by linarith : t ≤ u + 2), stefanIdxGt_of_le hts1]
      exact stefan_covers_one_one h hr2 hf
    · by_cases hts_eq : t = u + 2
      · subst hts_eq
        rw [stefanIdxGt_of_le le_rfl,
          stefanIdxGt_of_mid (by linarith : u + 3 ≤ u + 2 + 1)
            (by linarith : u + 2 + 1 < u + 2 * q + 6),
          show u + 2 + 1 = (u + 1) + 2 by ring, Nat.add_sub_cancel_left]
        exact stefan_covers_succ h hr2 hf le_rfl (by linarith)
      · by_cases ht1n : t + 1 = u + 2 * q + 6
        · have ht_eq : t = (u + 1) + 2 * (q + 2) := by linarith
          rw [stefanIdxGt_of_mid (by linarith) (by linarith), ht1n, stefanIdxGt_top,
            ht_eq, Nat.add_sub_cancel_left]
          simpa [Nat.mul_zero, zero_add] using
            stefan_covers_last_odd h hr2 hf (k := 0) (by linarith)
        · have hu_lt : u + 3 ≤ t := by
            have hge : u + 2 ≤ t := not_lt.mp fun hlt ↦ hts1 hlt
            exact Nat.add_one_le_iff.mpr (lt_of_le_of_ne hge (Ne.symm hts_eq))
          have ht1_lt : t + 1 < u + 2 * q + 6 := lt_of_le_of_ne ht ht1n
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hu_lt
          subst hd
          rw [stefanIdxGt_of_mid (by linarith) (by linarith),
            stefanIdxGt_of_mid (by linarith) ht1_lt,
            show u + 3 + d + 1 = (u + 1) + (d + 3) by ring,
            show u + 3 + d = (u + 1) + (d + 2) by ring,
            Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
            show d + 3 = (d + 2) + 1 by ring]
          exact stefan_covers_succ h hr2 hf (by linarith) (by linarith)
  · have hfy : f (f^[u + 2 * q + 6 - 1] x) = x := by
      rw [← iterate_succ_apply' f (u + 2 * q + 6 - 1) x, hpred,
        show (u + 2 * q + 5).succ = u + 2 * q + 6 from rfl, hper.eq]
    have h2r_m2 : 2 * (q + 2) - 2 = 2 * q + 2 := Nat.sub_eq_of_eq_add (by ring)
    have h2r_m1 : 2 * (q + 2) - 1 = 2 * q + 3 := Nat.sub_eq_of_eq_add (by ring)
    rw [hy_eq, h.2.1 (2 * (q + 2) - 2) (by rw [h2r_m2]; linarith),
      show 2 * (q + 2) - 2 + 1 = 2 * (q + 2) - 1 by rw [h2r_m2, h2r_m1]] at hfy
    have hx_J1 : x ∈ Icc (z 0) (z 1) := by rwa [hidx0] at hx0
    have hlt_top : z 1 < z (2 * (q + 2) - 1) := by
      have hlt := stefan_odd_lt h (i := 0) (j := q + 1) (by linarith) (by linarith)
      rwa [Nat.mul_zero, zero_add, show 2 * (q + 1) + 1 = 2 * q + 3 by ring, ← h2r_m1] at hlt
    exact hlt_top.not_ge (hfy ▸ hx_J1.2)

private lemma stefan_exists_even {f : α → α} {r k : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hr2 : 2 ≤ r)
    (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1)))) (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    ∃ y ∈ Icc (z (2 * r)) (z (2 * r - 1)), minimalPeriod f y = 2 * k := by
  let idx : ℕ → ℕ := fun t ↦ if t = 2 * k then 2 * r - 2 * k + 1 else 2 * r - 2 * k + 1 + t
  refine stefan_exists_from_cycle (m := 2 * k) h hr2 hf (by omega) (idx := idx)
    (fun t ht ↦ by dsimp only [idx]; split_ifs <;> omega) (by simp [idx])
    (by dsimp only [idx]; split_ifs <;> omega) (fun t ht ↦ by dsimp only [idx]; split_ifs <;> omega)
    (fun t ht ↦ ?_) (fun x _ hper hy_eq ↦ ?_)
  · dsimp only [idx]
    by_cases ht1 : t + 1 = 2 * k
    · simp only [show t ≠ 2 * k by omega, ht1, ↓reduceIte]
      rw [show 2 * r - 2 * k + 1 + t = 2 * r by omega,
        show 2 * r - 2 * k + 1 = 2 * (r - k) + 1 by omega]
      exact stefan_covers_last_odd h hr2 hf (k := r - k) (by omega)
    · simp only [show t ≠ 2 * k by omega, ht1, ↓reduceIte,
        show 2 * r - 2 * k + 1 + (t + 1) = (2 * r - 2 * k + 1 + t) + 1 by omega]
      exact stefan_covers_succ h hr2 hf (by omega) (by omega)
  · have hy_per : IsPeriodicPt f (2 * k) (f^[2 * k - 1] x) := hper.apply_iterate (2 * k - 1)
    have hmp_le : minimalPeriod f (f^[2 * k - 1] x) ≤ 2 * k := hy_per.minimalPeriod_le (by omega)
    rw [hy_eq, stefan_minimalPeriod h (by omega)] at hmp_le; omega

/-- **Štefan odd-cycle forcing theorem**: if $z$ is a Štefan cycle of odd period $2r + 1$
($r \ge 1$) for $f : \alpha \to \alpha$ and $f$ is continuous on $[z_{2r}, z_{2r-1}]$, then for
every $n \ge 1$ satisfying $2r + 1 \preceq_S n$, there exists $x \in [z_{2r}, z_{2r-1}]$ of minimal
period $n$ under $f$. -/
theorem IsStefanCycle.exists_minimalPeriod_of_sharkovskiiLe {f : α → α} {r n : ℕ} {z : ℕ → α}
    (h : IsStefanCycle f r z) (hf : ContinuousOn f (Icc (z (2 * r)) (z (2 * r - 1))))
    (hle : SharkovskiiLe (2 * r + 1) n) :
    ∃ x ∈ Icc (z (2 * r)) (z (2 * r - 1)), minimalPeriod f x = n := by
  have hn : 1 ≤ n := hle.2.1
  rcases eq_or_lt_of_le h.1 with rfl | hr2
  · have hf0 : f (z 0) = z 1 := h.2.1 0 (by omega)
    have hf1 : (f^[2]) (z 0) = z 2 := by
      change f (f (z 0)) = z 2; rw [hf0]; exact h.2.1 1 (by omega)
    exact PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three
      (stefan_mem_Icc h (m := 0) (by omega)) (hf0 ▸ stefan_mem_Icc h (m := 1) (by omega))
      (hf1 ▸ stefan_mem_Icc h (m := 2) (by omega))
      hf (stefan_minimalPeriod h (m := 0) (by omega)) hn
  · rcases eq_or_ne n 1 with rfl | hn_ne1
    · have hp1 := (stefan_interval_props h hr2 le_rfl (by omega)).2.1
      obtain ⟨x, hx, hfx⟩ := (stefan_covers_one_one h hr2 hf).exists_isFixedPt_mem_Icc (hf.mono hp1)
      exact ⟨x, hp1 hx, minimalPeriod_eq_one_iff_isFixedPt.mpr hfx⟩
    · rcases eq_or_ne n (2 * r + 1) with rfl | hn_ne_p
      · exact ⟨z 0, stefan_mem_Icc h (by omega), stefan_minimalPeriod h (by omega)⟩
      · rcases lt_or_gt_of_ne hn_ne_p with hn_lt | hn_gt
        · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · exact stefan_exists_even h hr2 hf (by omega) (by omega)
          · exfalso
            have hle_odd := (PaperLib.Dynamics.sharkovskiiLe_iff_le_of_odd ⟨r, rfl⟩ ⟨k, rfl⟩
              (by omega) (by omega : 3 ≤ 2 * k + 1)).mp hle
            omega
        · exact stefan_exists_gt h hr2 hf hn_gt

end StefanCycleForcing

section SharpnessAndWitnesses

/-- On $[0, 1] \subseteq \mathbb{R}$, $y \mapsto y^2$ has exact minimal-period set $\{1\}$. -/
theorem minimalPeriodSet_sq_Icc_zero_one :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (fun y : ℝ ↦ y ^ 2) x = n} = {1} := by
  let f : ℝ → ℝ := fun y ↦ y ^ 2
  ext n; simp only [mem_ofPred_eq, mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hn, x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact minimalPeriod_eq_one_iff_isFixedPt.mpr (by norm_num [IsFixedPt])
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
      · exact minimalPeriod_eq_one_iff_isFixedPt.mpr (by norm_num [IsFixedPt])
      · exfalso
        have hiter : ∀ k ≥ 1, f^[k] x ∈ Ioo (0 : ℝ) 1 ∧ f^[k] x < x := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_ne k 0 with rfl | hk0
            · rw [zero_add, iterate_one]; dsimp only [f]
              exact ⟨⟨sq_pos_of_pos hx_pos, by nlinarith⟩, by nlinarith⟩
            · obtain ⟨⟨hpos_k, hlt1_k⟩, hlt_x⟩ := ih (by omega)
              rw [iterate_succ_apply']; dsimp only [f]
              exact ⟨⟨sq_pos_of_pos hpos_k, by nlinarith⟩, by nlinarith⟩
        exact (hiter (minimalPeriod f x) hn).2.ne iterate_minimalPeriod
  · rintro rfl
    exact ⟨le_rfl, 0, ⟨by norm_num, by norm_num⟩,
      minimalPeriod_eq_one_iff_isFixedPt.mpr (by norm_num [IsFixedPt])⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, $y \mapsto 1 - y$ has exact minimal-period set $\{1, 2\}$. -/
theorem minimalPeriodSet_one_sub_Icc_zero_one :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 1, minimalPeriod (fun y : ℝ ↦ 1 - y) x = n} = {1, 2} := by
  have hf2 : ∀ x : ℝ, IsPeriodicPt (fun y : ℝ ↦ 1 - y) 2 x :=
    fun x ↦ by change 1 - (1 - x) = x; ring
  ext n; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hn, x, _, hmp⟩ ↦ ?_, ?_⟩
  · have hle := hmp ▸ Nat.le_of_dvd (by omega) (hf2 x).minimalPeriod_dvd; omega
  · rintro (rfl | rfl)
    · exact ⟨le_rfl, 1 / 2, ⟨by norm_num, by norm_num⟩,
        minimalPeriod_eq_one_iff_isFixedPt.mpr (by norm_num [IsFixedPt])⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨by omega, 0, ⟨by norm_num, by norm_num⟩,
        minimalPeriod_eq_prime (hf2 0) (by norm_num [IsFixedPt])⟩

/-- Continuous piecewise-affine map $f_4 : \mathbb{R} \to \mathbb{R}$ sending $x \le 1$ to $x + 2$,
$1 < x < 2$ to $5 - 2x$, and $x \ge 2$ to $3 - x$, realizing $\{1, 2, 4\}$ on $[0, 3]$. -/
noncomputable def periodFourSharpnessMap : ℝ → ℝ :=
  fun x ↦ if x ≤ 1 then x + 2 else if x < 2 then 5 - 2 * x else 3 - x

lemma periodFourSharpnessMap_def : periodFourSharpnessMap =
  fun x : ℝ ↦ if x ≤ 1 then x + 2 else if x < 2 then 5 - 2 * x else 3 - x := rfl

lemma periodFourSharpnessMap_apply (x : ℝ) :
    periodFourSharpnessMap x = if x ≤ 1 then x + 2 else if x < 2 then 5 - 2 * x else 3 - x := rfl

@[grind =] lemma periodFourSharpnessMap_of_le_one {x : ℝ} (hx : x ≤ 1) :
    periodFourSharpnessMap x = x + 2 := ite_eq_left_iff.mpr fun h ↦ (h hx).elim

@[grind =] lemma periodFourSharpnessMap_of_gt_one_of_lt_two {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    periodFourSharpnessMap x = 5 - 2 * x := by
  rw [periodFourSharpnessMap_apply, ite_eq_right_iff.mpr fun h ↦ (hx1.not_ge h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hx2).elim]

@[grind =] lemma periodFourSharpnessMap_of_ge_two {x : ℝ} (hx : 2 ≤ x) :
    periodFourSharpnessMap x = 3 - x := by
  have hnot1 : ¬ x ≤ 1 := by linarith
  rw [periodFourSharpnessMap_apply, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hx.not_gt h).elim]

@[simp, grind =] lemma periodFourSharpnessMap_zero : periodFourSharpnessMap 0 = 2 := by
  rw [periodFourSharpnessMap_of_le_one (by norm_num)]; norm_num

@[simp, grind =] lemma periodFourSharpnessMap_one : periodFourSharpnessMap 1 = 3 := by
  rw [periodFourSharpnessMap_of_le_one le_rfl]; norm_num

@[simp, grind =] lemma periodFourSharpnessMap_two : periodFourSharpnessMap 2 = 1 := by
  rw [periodFourSharpnessMap_of_ge_two le_rfl]; norm_num

@[simp, grind =] lemma periodFourSharpnessMap_three : periodFourSharpnessMap 3 = 0 := by
  rw [periodFourSharpnessMap_of_ge_two (by norm_num)]; norm_num

/-- `Dynamics.periodFourSharpnessMap` is globally continuous on $\mathbb{R}$. -/
theorem continuous_periodFourSharpnessMap : Continuous periodFourSharpnessMap := by
  have heq : periodFourSharpnessMap =
      fun x : ℝ ↦ if x ≤ 1 then x + 2 else if x ≤ 2 then 5 - 2 * x else 3 - x := by
    ext x; unfold periodFourSharpnessMap; split_ifs with h1 h2 h3 <;> linarith
  rw [heq]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const
    (fun _ hx ↦ by subst hx; norm_num)
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    (fun _ hx ↦ by subst hx; norm_num)

/-- `Dynamics.periodFourSharpnessMap` maps $[0, 3]$ onto $[0, 3]$. -/
theorem image_periodFourSharpnessMap_Icc_zero_three :
    periodFourSharpnessMap '' Icc (0 : ℝ) 3 = Icc (0 : ℝ) 3 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx0, hx3⟩, rfl⟩
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [periodFourSharpnessMap_of_le_one hx1]; exact ⟨by linarith, by linarith⟩
    · rcases lt_or_ge x 2 with hx2 | hx2
      · rw [periodFourSharpnessMap_of_gt_one_of_lt_two hx1 hx2]; exact ⟨by linarith, by linarith⟩
      · rw [periodFourSharpnessMap_of_ge_two hx2]; exact ⟨by linarith, by linarith⟩
  · have hcov : IntervalCovers periodFourSharpnessMap 1 2 1 3 := by
      refine intervalCovers_of_ge_of_ge (by norm_num) (by norm_num)
        continuous_periodFourSharpnessMap.continuousOn ?_ ?_
      · rw [periodFourSharpnessMap_two]
      · rw [periodFourSharpnessMap_one]
    intro y ⟨hy0, hy3⟩
    rcases le_or_gt y 1 with hy1 | hy1
    · refine ⟨3 - y, ⟨by linarith, by linarith⟩, ?_⟩
      rw [periodFourSharpnessMap_of_ge_two (by linarith)]; ring
    · exact image_mono (Icc_subset_Icc (by norm_num) (by norm_num))
        (hcov.subset_image ⟨hy1.le, hy3⟩)

/-- On $[0, 3] \subseteq \mathbb{R}$, `Dynamics.periodFourSharpnessMap` has exact minimal-period set
$\{1, 2, 4\}$. -/
theorem minimalPeriodSet_periodFourSharpnessMap_Icc_zero_three :
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ Icc (0 : ℝ) 3, minimalPeriod periodFourSharpnessMap x = n} =
      {1, 2, 4} := by
  let A : Set ℝ := Icc 0 1 ∪ Icc 2 3
  have hmaps_A : MapsTo periodFourSharpnessMap A A := by
    rintro x (⟨hx0, hx1⟩ | ⟨hx2, hx3⟩)
    · right; rw [periodFourSharpnessMap_of_le_one hx1]; exact ⟨by linarith, by linarith⟩
    · left; rw [periodFourSharpnessMap_of_ge_two hx2]; exact ⟨by linarith, by linarith⟩
  have hf2_01 : ∀ x ∈ Icc (0 : ℝ) 1, (periodFourSharpnessMap^[2]) x = 1 - x := fun x ⟨_, hx1⟩ ↦ by
    change periodFourSharpnessMap (periodFourSharpnessMap x) = 1 - x
    rw [periodFourSharpnessMap_of_le_one hx1, periodFourSharpnessMap_of_ge_two (by linarith)]; ring
  have hf2_23 : ∀ x ∈ Icc (2 : ℝ) 3, (periodFourSharpnessMap^[2]) x = 5 - x := fun x ⟨hx2, _⟩ ↦ by
    change periodFourSharpnessMap (periodFourSharpnessMap x) = 5 - x
    rw [periodFourSharpnessMap_of_ge_two hx2, periodFourSharpnessMap_of_le_one (by linarith)]; ring
  have hf4_A : ∀ x ∈ A, IsPeriodicPt periodFourSharpnessMap 4 x := by
    rintro x (hx | hx)
    · change (periodFourSharpnessMap^[2]) ((periodFourSharpnessMap^[2]) x) = x
      rw [hf2_01 x hx, hf2_01 (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]; ring
    · change (periodFourSharpnessMap^[2]) ((periodFourSharpnessMap^[2]) x) = x
      rw [hf2_23 x hx, hf2_23 (5 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]; ring
  have hnofix_A : ∀ x ∈ A, ¬ IsFixedPt periodFourSharpnessMap x := by
    rintro x (⟨_, hx1⟩ | ⟨hx2, _⟩) hfx
    · change periodFourSharpnessMap x = x at hfx
      rw [periodFourSharpnessMap_of_le_one hx1] at hfx; linarith
    · change periodFourSharpnessMap x = x at hfx
      rw [periodFourSharpnessMap_of_ge_two hx2] at hfx; linarith
  have hfix53 : IsFixedPt periodFourSharpnessMap (5 / 3) := by
    change periodFourSharpnessMap (5 / 3) = 5 / 3
    rw [periodFourSharpnessMap_of_gt_one_of_lt_two (by norm_num) (by norm_num)]; norm_num
  ext n; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hn, x, hx, rfl⟩
    by_cases hxA : x ∈ A
    · have hdvd : minimalPeriod periodFourSharpnessMap x ∣ 4 := (hf4_A x hxA).minimalPeriod_dvd
      have hne1 : minimalPeriod periodFourSharpnessMap x ≠ 1 :=
        fun h1 ↦ hnofix_A x hxA (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
      have hle4 : minimalPeriod periodFourSharpnessMap x ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      have hne3 : minimalPeriod periodFourSharpnessMap x ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; omega
      omega
    · left
      by_cases hx53 : x = 5 / 3
      · exact hx53 ▸ minimalPeriod_eq_one_iff_isFixedPt.mpr hfix53
      · exfalso
        have hmaps_03 : MapsTo periodFourSharpnessMap (Icc 0 3) (Icc 0 3) :=
          mapsTo_iff_image_subset.mpr image_periodFourSharpnessMap_Icc_zero_three.le
        by_cases hall : ∀ k < minimalPeriod periodFourSharpnessMap x,
            periodFourSharpnessMap^[k] x ∈ Ioo (1 : ℝ) 2
        · have hlin : ∀ k ≤ minimalPeriod periodFourSharpnessMap x,
              periodFourSharpnessMap^[k] x - 5 / 3 = (-2 : ℝ) ^ k * (x - 5 / 3) := fun k hk ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              have hmem := hall k (Nat.lt_of_succ_le hk)
              rw [iterate_succ_apply', periodFourSharpnessMap_of_gt_one_of_lt_two hmem.1 hmem.2]
              calc 5 - 2 * periodFourSharpnessMap^[k] x - 5 / 3
                _ = (-2) * ((-2 : ℝ) ^ k * (x - 5 / 3)) := by
                  rw [← ih (Nat.le_of_succ_le hk)]; ring
                _ = (-2 : ℝ) ^ (k + 1) * (x - 5 / 3) := by ring
          have heq := hlin (minimalPeriod periodFourSharpnessMap x) le_rfl
          rw [iterate_minimalPeriod] at heq
          have habs := congr_arg abs heq
          rw [abs_mul, abs_pow, show |(-2 : ℝ)| = 2 by norm_num] at habs
          have hdx : 0 < |x - 5 / 3| := abs_pos.mpr (sub_ne_zero.mpr hx53)
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ minimalPeriod periodFourSharpnessMap x := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
          nlinarith
        · push Not at hall; obtain ⟨k, hk_lt, hk_not⟩ := hall
          have hk_03 := hmaps_03.iterate k hx
          have hk_A : periodFourSharpnessMap^[k] x ∈ A := by
            rcases le_or_gt (periodFourSharpnessMap^[k] x) 1 with h1 | h1
            · exact Or.inl ⟨hk_03.1, h1⟩
            · exact Or.inr ⟨by by_contra! hlt2; exact hk_not ⟨h1, hlt2⟩, hk_03.2⟩
          have hret := hmaps_A.iterate (minimalPeriod periodFourSharpnessMap x - k) hk_A
          rw [← iterate_add_apply, Nat.sub_add_cancel hk_lt.le, iterate_minimalPeriod] at hret
          exact hxA hret
  · rintro (rfl | rfl | rfl)
    · exact ⟨le_rfl, 5 / 3, ⟨by norm_num, by norm_num⟩,
        minimalPeriod_eq_one_iff_isFixedPt.mpr hfix53⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine ⟨by omega, 1 / 2, ⟨by norm_num, by norm_num⟩,
        minimalPeriod_eq_prime ?_ (hnofix_A (1 / 2) (Or.inl ⟨by norm_num, by norm_num⟩))⟩
      change (periodFourSharpnessMap^[2]) (1 / 2) = 1 / 2
      rw [hf2_01 (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine ⟨by omega, 0, ⟨by norm_num, by norm_num⟩, minimalPeriod_eq_prime_pow (p := 2) (k := 1)
        ?_ (hf4_A 0 (Or.inl ⟨by norm_num, by norm_num⟩))⟩
      change (periodFourSharpnessMap^[2]) 0 ≠ 0
      rw [hf2_01 0 ⟨by norm_num, by norm_num⟩]; norm_num

/-- Non-degenerate `[Nontrivial]` positive witness for `Dynamics.IsStefanCycle` on $\mathbb{R}$. -/
theorem exists_isStefanCycle_real :
    ∃ (f : ℝ → ℝ) (r : ℕ) (z : ℕ → ℝ), Continuous f ∧ IsStefanCycle f r z := by
  let f : ℝ → ℝ := fun x ↦ 1 - (1 / 2) * x - (3 / 2) * x ^ 2
  let z : ℕ → ℝ := fun m ↦ if m = 0 then 0 else if m = 1 then 1 else -1
  refine ⟨f, 1, z, by fun_prop, le_rfl, ?_, by norm_num [f, z], ?_, by norm_num [z],
    by norm_num [z], ?_⟩
  · intro m hm; rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num [f, z]
  · intro k hk1 hkr; omega
  · intro k hk1 hkr; omega

/-- Non-degenerate `[Nontrivial]` negative witness for `Dynamics.IsStefanCycle` on $\mathbb{R}$. -/
theorem exists_not_isStefanCycle_real :
    ∃ (f : ℝ → ℝ) (r : ℕ) (z : ℕ → ℝ), 1 ≤ r ∧ ¬ IsStefanCycle f r z := by
  refine ⟨id, 1, fun m ↦ (m : ℝ), le_rfl, fun h ↦ ?_⟩
  have h01 := h.2.1 0 (by omega); norm_num at h01

end SharpnessAndWitnesses

end Dynamics
