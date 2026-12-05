module

public import PaperLib.Dynamics.Interval.Sharkovskii.StefanCycle

import Mathlib.Data.Finset.Sort
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import PaperLib.Dynamics.Interval.Covering

/-!
# Full Sharkovsky's Theorem via Štefan Odd-Cycle Realization

Complete topological realization of Sharkovsky's periodic-orbit hierarchy on densely ordered
conditionally complete linear orders equipped with the order topology, extending
`PaperLib.Dynamics.Interval.Sharkovskii.Coppel` and
`PaperLib.Dynamics.Interval.Sharkovskii.StefanCycle`:

1. **Minimal-odd-period Štefan cycle theorem**: if a continuous self-map $f$ of $[a, b]$ ($a \le b$)
   admits a point of minimal odd period $2r + 1 \ge 3$ ($r \ge 1$) that is minimal among all odd
   periods $\ge 3$ realized in $[a, b]$, then either $f$ or its order-dual map on
   $\alpha^{\mathrm{op}}$ admits a Štefan cycle (`Dynamics.IsStefanCycle`) of period $2r + 1$
   inside $[a, b]$ (`Dynamics.exists_isStefanCycle_or_dual_of_minimal_odd_period`).
2. **Odd-period Sharkovskii forcing**: every continuous self-map of $[a, b]$ ($a \le b$) admitting
   a point of odd minimal period $m \ge 3$ in $[a, b]$ realizes every minimal period $n \ge 1$
   with $m \preceq_S n$ (`Dynamics.exists_minimalPeriod_of_sharkovskiiLe_of_odd`).
3. **Full Sharkovsky's theorem**: if $a \le b$, $f$ is continuous on $[a, b]$,
   $f([a, b]) \subseteq [a, b]$, $x_0 \in [a, b]$ has minimal period $m \ge 1$ under $f$, and
   $m \preceq_S n$ ($n \ge 1$), then there exists $y \in [a, b]$ of minimal period $n$ under $f$
   (`Dynamics.exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn`), with unit-interval
   specialization (`Dynamics.exists_minimalPeriod_of_sharkovskiiLe_unitInterval`).
4. **Sharpness and `[Nontrivial]` witnesses**: full minimal-period spectrum $\{n \mid n \ge 1\}$
   of the tent map on $[0, 1]$, sharpness of `Dynamics.periodFourSharpnessMap` at level $4$, a
   generic `[Nontrivial]` sharpness witness at level $1$, and a discontinuous self-map of $[0, 1]$
   with minimal period $3$ and no fixed points.

## Main declarations

- `Dynamics.exists_isStefanCycle_or_dual_of_minimal_odd_period`
- `Dynamics.exists_minimalPeriod_of_sharkovskiiLe_of_odd`
- `Dynamics.exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn`
- `Dynamics.exists_minimalPeriod_of_sharkovskiiLe_unitInterval`
- `Dynamics.exists_minimalPeriod_tentMap_unitInterval`
- `Dynamics.periodFourSharpnessMap_sharpness`
- `Dynamics.exists_const_sharpness_of_nontrivial`
- `Dynamics.exists_discontinuous_minimalPeriod_three_and_not_one`
-/

@[expose] public section

namespace Dynamics

open Set Function OrderDual

section CombinatorialCoveringGraph

private def edge {σ : ℕ → ℕ} (i j : ℕ) : Prop :=
  (σ i ≤ j ∧ j + 1 ≤ σ (i + 1)) ∨ (σ (i + 1) ≤ j ∧ j + 1 ≤ σ i)

private def nextC (σ : ℕ → ℕ) (c d : ℕ) : ℕ :=
  if h : c ≤ d then (Finset.Icc c d).inf' (Finset.nonempty_Icc.mpr h) σ else c

private def nextD (σ : ℕ → ℕ) (c d : ℕ) : ℕ :=
  if h : c ≤ d then (Finset.Icc c d).sup' (Finset.nonempty_Icc.mpr h) σ else d

private def hullStep (σ : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (nextC σ p.1 p.2, nextD σ p.1 p.2)

private def cHull (σ : ℕ → ℕ) (j₀ k : ℕ) : ℕ := ((hullStep σ)^[k] (j₀, j₀ + 1)).1

private def dHull (σ : ℕ → ℕ) (j₀ k : ℕ) : ℕ := ((hullStep σ)^[k] (j₀, j₀ + 1)).2

private lemma cHull_zero (σ : ℕ → ℕ) (j₀ : ℕ) : cHull σ j₀ 0 = j₀ := rfl

private lemma dHull_zero (σ : ℕ → ℕ) (j₀ : ℕ) : dHull σ j₀ 0 = j₀ + 1 := rfl

private lemma cHull_succ (σ : ℕ → ℕ) (j₀ k : ℕ) :
    cHull σ j₀ (k + 1) = nextC σ (cHull σ j₀ k) (dHull σ j₀ k) := by
  simp [cHull, dHull, hullStep, iterate_succ_apply']

private lemma dHull_succ (σ : ℕ → ℕ) (j₀ k : ℕ) :
    dHull σ j₀ (k + 1) = nextD σ (cHull σ j₀ k) (dHull σ j₀ k) := by
  simp [cHull, dHull, hullStep, iterate_succ_apply']

private lemma le_nextC_iff {σ : ℕ → ℕ} {c d m : ℕ} (hcd : c ≤ d) :
    m ≤ nextC σ c d ↔ ∀ i ∈ Finset.Icc c d, m ≤ σ i := by
  dsimp only [nextC]; split_ifs; exact Finset.le_inf'_iff _ _

private lemma nextC_le_of_mem {σ : ℕ → ℕ} {c d i : ℕ} (hic : c ≤ i) (hid : i ≤ d) :
    nextC σ c d ≤ σ i := by
  have hcd : c ≤ d := hic.trans hid; dsimp only [nextC]; split_ifs
  exact Finset.inf'_le σ (Finset.mem_Icc.mpr ⟨hic, hid⟩)

private lemma nextD_le_iff {σ : ℕ → ℕ} {c d m : ℕ} (hcd : c ≤ d) :
    nextD σ c d ≤ m ↔ ∀ i ∈ Finset.Icc c d, σ i ≤ m := by
  dsimp only [nextD]; split_ifs; exact Finset.sup'_le_iff _ _

private lemma le_nextD_of_mem {σ : ℕ → ℕ} {c d i : ℕ} (hic : c ≤ i) (hid : i ≤ d) :
    σ i ≤ nextD σ c d := by
  have hcd : c ≤ d := hic.trans hid; dsimp only [nextD]; split_ifs
  exact Finset.le_sup' σ (Finset.mem_Icc.mpr ⟨hic, hid⟩)

private lemma exists_eq_nextC {σ : ℕ → ℕ} {c d : ℕ} (hcd : c ≤ d) :
    ∃ i ∈ Finset.Icc c d, σ i = nextC σ c d := by
  dsimp only [nextC]; split_ifs
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hcd) σ
  exact ⟨i, hi, heq.symm⟩

private lemma exists_eq_nextD {σ : ℕ → ℕ} {c d : ℕ} (hcd : c ≤ d) :
    ∃ i ∈ Finset.Icc c d, σ i = nextD σ c d := by
  dsimp only [nextD]; split_ifs
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hcd) σ
  exact ⟨i, hi, heq.symm⟩

private lemma hull_mono {σ : ℕ → ℕ} {r j₀ : ℕ} (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) :
    ∀ k : ℕ, cHull σ j₀ k < dHull σ j₀ k ∧ dHull σ j₀ k ≤ 2 * r ∧
      cHull σ j₀ (k + 1) ≤ cHull σ j₀ k ∧ dHull σ j₀ k ≤ dHull σ j₀ (k + 1) := fun k ↦ by
  induction k with
  | zero =>
    refine ⟨Nat.lt_succ_self j₀, hj₀, ?_, ?_⟩
    · rw [cHull_succ, cHull_zero, dHull_zero]
      exact (nextC_le_of_mem (Nat.le_succ _) le_rfl).trans hright
    · rw [dHull_succ, cHull_zero, dHull_zero]
      exact hleft.trans (le_nextD_of_mem le_rfl (Nat.le_succ _))
  | succ k ih =>
    obtain ⟨hcd, hd2r, hc_le, hd_le⟩ := ih
    refine ⟨hc_le.trans_lt (hcd.trans_le hd_le), ?_, ?_, ?_⟩
    · rw [dHull_succ]
      exact (nextD_le_iff hcd.le).mpr fun i hi ↦ hσ_mem i ((Finset.mem_Icc.mp hi).2.trans hd2r)
    · obtain ⟨i, hi, heq⟩ := exists_eq_nextC (σ := σ) hcd.le
      have hi1 := Finset.mem_Icc.mp (Finset.Icc_subset_Icc hc_le hd_le hi)
      have hc2 := nextC_le_of_mem (σ := σ) hi1.1 hi1.2
      rw [heq, ← cHull_succ, ← cHull_succ] at hc2; exact hc2
    · obtain ⟨i, hi, heq⟩ := exists_eq_nextD (σ := σ) hcd.le
      have hi1 := Finset.mem_Icc.mp (Finset.Icc_subset_Icc hc_le hd_le hi)
      have hd2 := le_nextD_of_mem (σ := σ) hi1.1 hi1.2
      rw [heq, ← dHull_succ, ← dHull_succ] at hd2; exact hd2

private lemma hull_strict_growth {σ : ℕ → ℕ} {r j₀ : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_cyc : ∀ i ≤ 2 * r, ∀ j ≤ 2 * r, ∃ m, σ^[m] i = j)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀)
    {k : ℕ} (hnot : ¬ (cHull σ j₀ k = 0 ∧ dHull σ j₀ k = 2 * r)) :
    dHull σ j₀ k - cHull σ j₀ k < dHull σ j₀ (k + 1) - cHull σ j₀ (k + 1) := by
  have hm := hull_mono hσ_mem hj₀ hleft hright k
  have hcd := hm.1; have hd2r := hm.2.1; have hcle := hm.2.2.1; have hdle := hm.2.2.2
  by_contra! hle
  have hceq : cHull σ j₀ (k + 1) = cHull σ j₀ k := by omega
  have hdeq : dHull σ j₀ (k + 1) = dHull σ j₀ k := by omega
  have hiter : ∀ m, cHull σ j₀ k ≤ σ^[m] (cHull σ j₀ k) ∧
      σ^[m] (cHull σ j₀ k) ≤ dHull σ j₀ k := fun m ↦ by
    induction m with
    | zero => exact ⟨le_rfl, hcd.le⟩
    | succ m ihm =>
      rw [iterate_succ_apply']
      have hc1 := nextC_le_of_mem (σ := σ) ihm.1 ihm.2; rw [← cHull_succ, hceq] at hc1
      have hd1 := le_nextD_of_mem (σ := σ) ihm.1 ihm.2; rw [← dHull_succ, hdeq] at hd1
      exact ⟨hc1, hd1⟩
  obtain ⟨m₀, hm₀⟩ := hσ_cyc (cHull σ j₀ k) (hcd.le.trans hd2r) 0 (Nat.zero_le _)
  obtain ⟨m₁, hm₁⟩ := hσ_cyc (cHull σ j₀ k) (hcd.le.trans hd2r) (2 * r) le_rfl
  exact hnot ⟨Nat.eq_zero_of_le_zero (hm₀ ▸ (hiter m₀).1), le_antisymm hd2r (hm₁ ▸ (hiter m₁).2)⟩

private lemma hull_reaches_all {σ : ℕ → ℕ} {r j₀ : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_cyc : ∀ i ≤ 2 * r, ∀ j ≤ 2 * r, ∃ m, σ^[m] i = j)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) :
    cHull σ j₀ (2 * r - 1) = 0 ∧ dHull σ j₀ (2 * r - 1) = 2 * r := by
  have hge : ∀ t ≤ 2 * r - 1, (cHull σ j₀ t = 0 ∧ dHull σ j₀ t = 2 * r) ∨
      t + 1 ≤ dHull σ j₀ t - cHull σ j₀ t := fun t ht ↦ by
    induction t with
    | zero => right; rw [cHull_zero, dHull_zero]; omega
    | succ t ih =>
      have hm := hull_mono hσ_mem hj₀ hleft hright t
      have hm1 := hull_mono hσ_mem hj₀ hleft hright (t + 1)
      rcases ih (by omega) with hfull | _
      · exact Or.inl ⟨Nat.eq_zero_of_le_zero (hfull.1 ▸ hm.2.2.1),
          le_antisymm hm1.2.1 (hfull.2 ▸ hm.2.2.2)⟩
      · by_cases hfull : cHull σ j₀ t = 0 ∧ dHull σ j₀ t = 2 * r
        · exact Or.inl ⟨Nat.eq_zero_of_le_zero (hfull.1 ▸ hm.2.2.1),
            le_antisymm hm1.2.1 (hfull.2 ▸ hm.2.2.2)⟩
        · right; have := hull_strict_growth hσ_mem hσ_cyc hj₀ hleft hright hfull; omega
  rcases hge (2 * r - 1) le_rfl with hfull | _
  · exact hfull
  · have := hull_mono hσ_mem hj₀ hleft hright (2 * r - 1); omega

private lemma exists_edge_pred_of_hull {σ : ℕ → ℕ} {r j₀ k j : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hj₀ : j₀ < 2 * r)
    (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀)
    (hc : cHull σ j₀ (k + 1) ≤ j) (hd : j < dHull σ j₀ (k + 1)) :
    ∃ i, cHull σ j₀ k ≤ i ∧ i < dHull σ j₀ k ∧ edge (σ := σ) i j := by
  have hcd := (hull_mono hσ_mem hj₀ hleft hright k).1
  obtain ⟨i₁, hi₁, hσi₁⟩ := exists_eq_nextC (σ := σ) hcd.le
  obtain ⟨i₂, hi₂, hσi₂⟩ := exists_eq_nextD (σ := σ) hcd.le
  have hi₁_m := Finset.mem_Icc.mp hi₁; have hi₂_m := Finset.mem_Icc.mp hi₂
  have hle1 : σ i₁ ≤ j := by rw [← cHull_succ] at hσi₁; omega
  have hle2 : j + 1 ≤ σ i₂ := by rw [← dHull_succ] at hσi₂; omega
  have hne : i₁ ≠ i₂ := fun hEq ↦ by rw [hEq] at hle1; omega
  rcases lt_or_gt_of_ne hne with h12 | h21
  · let S := (Finset.Icc i₁ i₂).filter (fun t ↦ σ t ≤ j)
    have hSne : S.Nonempty :=
      ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h12.le⟩, hle1⟩⟩
    have him := Finset.mem_filter.mp (S.max'_mem hSne); have hicc := Finset.mem_Icc.mp him.1
    have hilt : S.max' hSne < i₂ := hicc.2.lt_of_ne fun hEq ↦ by rw [hEq] at him; omega
    have hi1_gt : j < σ (S.max' hSne + 1) := by
      by_contra! hle; exact (Nat.lt_succ_self _).not_ge (Finset.le_max' S (S.max' hSne + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hicc.1.trans (Nat.le_succ _), hilt⟩, hle⟩))
    exact ⟨S.max' hSne, hi₁_m.1.trans hicc.1, hilt.trans_le hi₂_m.2, Or.inl ⟨him.2, hi1_gt⟩⟩
  · let S := (Finset.Icc i₂ i₁).filter (fun t ↦ j + 1 ≤ σ t)
    have hSne : S.Nonempty :=
      ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h21.le⟩, hle2⟩⟩
    have him := Finset.mem_filter.mp (S.max'_mem hSne); have hicc := Finset.mem_Icc.mp him.1
    have hilt : S.max' hSne < i₁ := hicc.2.lt_of_ne fun hEq ↦ by rw [hEq] at him; omega
    have hi1_lt : σ (S.max' hSne + 1) ≤ j := by
      by_contra! hgt; exact (Nat.lt_succ_self _).not_ge (Finset.le_max' S (S.max' hSne + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hicc.1.trans (Nat.le_succ _), hilt⟩, hgt⟩))
    exact ⟨S.max' hSne, hi₂_m.1.trans hicc.1, hilt.trans_le hi₁_m.2, Or.inr ⟨hi1_lt, him.2⟩⟩

private lemma hull_mem_of_edge {σ : ℕ → ℕ} {j₀ k i j : ℕ}
    (hic : cHull σ j₀ k ≤ i) (hid : i < dHull σ j₀ k) (hed : edge (σ := σ) i j) :
    cHull σ j₀ (k + 1) ≤ j ∧ j < dHull σ j₀ (k + 1) := by
  have hc1 := nextC_le_of_mem (σ := σ) hic (Nat.le_of_lt hid)
  have hc2 := nextC_le_of_mem (σ := σ) (hic.trans (by omega : i ≤ i + 1))
    (by omega : i + 1 ≤ dHull σ j₀ k)
  have hd1 := le_nextD_of_mem (σ := σ) hic (Nat.le_of_lt hid)
  have hd2 := le_nextD_of_mem (σ := σ) (hic.trans (by omega : i ≤ i + 1))
    (by omega : i + 1 ≤ dHull σ j₀ k)
  rw [cHull_succ, dHull_succ]; rcases hed with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩

private lemma exists_ne_edge_to_j0 {σ : ℕ → ℕ} {r j₀ : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) :
    ∃ j < 2 * r, j ≠ j₀ ∧ edge (σ := σ) j j₀ := by
  by_contra! hno
  have hge : ∀ i ≤ j₀, j₀ + 1 ≤ σ i := fun i hi ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi; clear hi
    induction d generalizing i with
    | zero => rw [show i = j₀ by omega]; exact hleft
    | succ d ih =>
      have h1 := ih (i + 1) (by omega)
      by_contra! hlt; exact hno i (by omega) (by omega) (Or.inl ⟨by omega, h1⟩)
  have hle : ∀ i, j₀ + 1 ≤ i → i ≤ 2 * r → σ i ≤ j₀ := fun i hi1 hi2 ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi1; subst hd; clear hi1
    induction d with
    | zero => simpa using hright
    | succ d ih =>
      have h1 := ih (by omega); by_contra! hgt
      rw [show j₀ + 1 + (d + 1) = j₀ + 1 + d + 1 by omega] at hgt
      exact hno (j₀ + 1 + d) (by omega) (by omega) (Or.inl ⟨h1, by omega⟩)
  have hcard1 : (Finset.Icc 0 j₀).card ≤ (Finset.Icc (j₀ + 1) (2 * r)).card :=
    Finset.card_le_card_of_injOn σ
      (fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; exact ⟨hge i hi.2, hσ_mem i (by omega)⟩)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        exact hσ_inj ⟨ha.1, ha.2.trans hj₀.le⟩ ⟨hb.1, hb.2.trans hj₀.le⟩ hab)
  have hcard2 : (Finset.Icc (j₀ + 1) (2 * r)).card ≤ (Finset.Icc 0 j₀).card :=
    Finset.card_le_card_of_injOn σ
      (fun i hi ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; exact ⟨Nat.zero_le _, hle i hi.1 hi.2⟩)
      (fun a ha b hb hab ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
        exact hσ_inj ⟨Nat.zero_le _, ha.2⟩ ⟨Nat.zero_le _, hb.2⟩ hab)
  simp only [Nat.card_Icc] at hcard1 hcard2; omega

private lemma exists_edge_path_of_hull {σ : ℕ → ℕ} {r j₀ k j : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hj₀ : j₀ < 2 * r)
    (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀)
    (hc : cHull σ j₀ k ≤ j) (hd : j < dHull σ j₀ k) :
    ∃ p : ℕ → ℕ, p 0 = j₀ ∧ p k = j ∧
      (∀ t ≤ k, cHull σ j₀ t ≤ p t ∧ p t < dHull σ j₀ t) ∧
      (∀ t < k, edge (σ := σ) (p t) (p (t + 1))) := by
  induction k generalizing j with
  | zero =>
    rw [dHull_zero] at hd; rw [cHull_zero] at hc
    have : j = j₀ := by omega
    subst j; refine ⟨fun _ ↦ j₀, rfl, rfl, fun t ht ↦ ?_, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    rcases Nat.le_zero.mp ht with rfl; rw [cHull_zero, dHull_zero]; dsimp only; omega
  | succ k ih =>
    obtain ⟨i, hic, hid, hed⟩ := exists_edge_pred_of_hull hσ_mem hj₀ hleft hright hc hd
    obtain ⟨p, hp0, hpk, hpb, hped⟩ := ih hic hid
    refine ⟨fun t ↦ if t ≤ k then p t else j, by simp [hp0], by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · by_cases htk : t ≤ k
      · simp only [htk, ↓reduceIte]; exact hpb t htk
      · obtain rfl : t = k + 1 := by omega
        simp only [htk, ↓reduceIte]; exact ⟨hc, hd⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htk | rfl
      · simp only [htk.le, ↓reduceIte, show t + 1 ≤ k by omega]; exact hped t htk
      · simp only [le_rfl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega, hpk]; exact hed

private lemma perm_range_mem_Icc {σ : ℕ → ℕ} {j₀ s₁ s₂ y : ℕ}
    (hfev : ∀ i ≤ s₁, σ (j₀ - i) = j₀ + i + 1) (hfod : ∀ i, 1 ≤ i → i ≤ s₂ → σ (j₀ + i) = j₀ - i)
    (hy1 : j₀ - s₁ ≤ y) (hy2 : y ≤ j₀ + s₂) : j₀ - s₂ ≤ σ y ∧ σ y ≤ j₀ + s₁ + 1 := by
  rcases le_or_gt y j₀ with hyj | hjy
  · rw [show y = j₀ - (j₀ - y) by omega, hfev (j₀ - y) (by omega)]; omega
  · rw [show y = j₀ + (y - j₀) by omega, hfod (y - j₀) (by omega) (by omega)]; omega

private lemma stefan_perm_step_odd {σ : ℕ → ℕ} {r j₀ s : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) (hs1 : 1 ≤ s)
    (hmin : ∀ j, cHull σ j₀ (2 * s - 1) ≤ j → j < dHull σ j₀ (2 * s - 1) →
      j ≠ j₀ → ¬ edge (σ := σ) j j₀)
    (hdiff : dHull σ j₀ (2 * s) - cHull σ j₀ (2 * s) = 2 * s + 1)
    (hcs : cHull σ j₀ (2 * s - 1) + s = j₀) (hds : dHull σ j₀ (2 * s - 1) = j₀ + s)
    (hfev : ∀ i < s, σ (j₀ - i) = j₀ + i + 1) (hfod : ∀ i, 1 ≤ i → i ≤ s → σ (j₀ + i) = j₀ - i) :
    cHull σ j₀ (2 * s) + s = j₀ ∧ dHull σ j₀ (2 * s) = j₀ + s + 1 ∧
      ∀ i ≤ s, σ (j₀ - i) = j₀ + i + 1 := by
  have hcd : cHull σ j₀ (2 * s - 1) < dHull σ j₀ (2 * s - 1) := by omega
  have hnot_ed := hmin _ le_rfl hcd (by omega)
  have hσ_ct1 : j₀ + 1 ≤ σ (cHull σ j₀ (2 * s - 1) + 1) := by
    rw [show cHull σ j₀ (2 * s - 1) + 1 = j₀ - (s - 1) by omega, hfev (s - 1) (by omega)]; omega
  have hσ_ct_gt : j₀ < σ (cHull σ j₀ (2 * s - 1)) := by
    by_contra! hle; exact hnot_ed (Or.inl ⟨hle, hσ_ct1⟩)
  have hσ_ct_gt_d : dHull σ j₀ (2 * s - 1) < σ (cHull σ j₀ (2 * s - 1)) := by
    by_contra! hle; let i := σ (cHull σ j₀ (2 * s - 1)) - j₀ - 1
    have heq : σ (j₀ - i) = σ (cHull σ j₀ (2 * s - 1)) := by rw [hfev i (by omega)]; omega
    have := hσ_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq; omega
  have hfev' : ∀ i ≤ s - 1, σ (j₀ - i) = j₀ + i + 1 := fun i hi ↦ hfev i (by omega)
  have hsucc : 2 * s = (2 * s - 1) + 1 := by omega
  have hc_eq : cHull σ j₀ (2 * s) = cHull σ j₀ (2 * s - 1) := by
    conv_lhs => rw [hsucc]
    refine le_antisymm (hull_mono hσ_mem hj₀ hleft hright (2 * s - 1)).2.2.1 ?_
    rw [cHull_succ, le_nextC_iff hcd.le]; intro y hy; rw [Finset.mem_Icc] at hy
    rcases eq_or_lt_of_le hy.1 with rfl | hylt
    · exact (hcd.trans hσ_ct_gt_d).le
    · exact (by omega : cHull σ j₀ (2 * s - 1) ≤ j₀ - s).trans
        (perm_range_mem_Icc hfev' hfod (by omega) (by omega)).1
  have hle_d : j₀ + (s - 1) + 1 ≤ dHull σ j₀ (2 * s - 1) := by omega
  have hd_eq : dHull σ j₀ (2 * s) = σ (cHull σ j₀ (2 * s - 1)) := by
    conv_lhs => rw [hsucc, dHull_succ]
    refine le_antisymm ((nextD_le_iff hcd.le).mpr fun y hy ↦ ?_) (le_nextD_of_mem le_rfl hcd.le)
    rw [Finset.mem_Icc] at hy; rcases eq_or_lt_of_le hy.1 with rfl | hylt
    · exact le_rfl
    · exact (perm_range_mem_Icc hfev' hfod (by omega) (by omega)).2.trans
        (hle_d.trans hσ_ct_gt_d.le)
  refine ⟨by omega, by omega, fun i hi ↦ ?_⟩
  rcases lt_or_eq_of_le hi with his | heq_s
  · exact hfev i his
  · rw [heq_s, show j₀ - s = cHull σ j₀ (2 * s - 1) by omega, ← hd_eq]; omega

private lemma stefan_perm_step_even {σ : ℕ → ℕ} {r j₀ s : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) (hs1 : 1 ≤ s)
    (hmin : ∀ j, cHull σ j₀ (2 * s) ≤ j → j < dHull σ j₀ (2 * s) →
      j ≠ j₀ → ¬ edge (σ := σ) j j₀)
    (hdiff : dHull σ j₀ (2 * s + 1) - cHull σ j₀ (2 * s + 1) = 2 * s + 2)
    (hcs : cHull σ j₀ (2 * s) + s = j₀) (hds : dHull σ j₀ (2 * s) = j₀ + s + 1)
    (hfev : ∀ i ≤ s, σ (j₀ - i) = j₀ + i + 1) (hfod : ∀ i, 1 ≤ i → i ≤ s → σ (j₀ + i) = j₀ - i) :
    cHull σ j₀ (2 * s + 1) + (s + 1) = j₀ ∧ dHull σ j₀ (2 * s + 1) = j₀ + (s + 1) ∧
      ∀ i, 1 ≤ i → i ≤ s + 1 → σ (j₀ + i) = j₀ - i := by
  have hcd : cHull σ j₀ (2 * s) < dHull σ j₀ (2 * s) := by omega
  have hd_le2r := (hull_mono hσ_mem hj₀ hleft hright (2 * s)).2.1
  have hnot_ed := hmin (j₀ + s) (by omega) (by omega) (by omega)
  have hσ_js : σ (j₀ + s) ≤ j₀ := by rw [hfod s hs1 le_rfl]; omega
  have hσ_js1_le : σ (j₀ + s + 1) ≤ j₀ := by by_contra! hgt; exact hnot_ed (Or.inl ⟨hσ_js, hgt⟩)
  have hiter_odd : ∀ m ≤ s, σ^[2 * m + 1] j₀ = j₀ + m + 1 := fun m hm ↦ by
    induction m with
    | zero => simpa [iterate_one] using hfev 0 (Nat.zero_le s)
    | succ m ihm =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, iterate_succ_apply',
        iterate_succ_apply', ihm (by omega), show j₀ + m + 1 = j₀ + (m + 1) by omega,
        hfod (m + 1) (by omega) hm, hfev (m + 1) hm]
  have hσ_js1_ne_j0 : σ (j₀ + s + 1) ≠ j₀ := by
    rw [show σ (j₀ + s + 1) = σ^[2 * s + 2] j₀ by
      rw [show 2 * s + 2 = (2 * s + 1) + 1 by omega, iterate_succ_apply', hiter_odd s le_rfl]]
    exact hσ_nofix j₀ hj₀.le (2 * s + 2) (by omega) (by omega)
  have hσ_js1_lt_c : σ (j₀ + s + 1) < cHull σ j₀ (2 * s) := by
    by_contra! hge; have hlt := lt_of_le_of_ne hσ_js1_le hσ_js1_ne_j0
    let i := j₀ - σ (j₀ + s + 1)
    have heq : σ (j₀ + i) = σ (j₀ + s + 1) := by rw [hfod i (by omega) (by omega)]; omega
    have := hσ_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq; omega
  have hd_next : dHull σ j₀ (2 * s + 1) = dHull σ j₀ (2 * s) := by
    rw [dHull_succ]
    refine le_antisymm ((nextD_le_iff hcd.le).mpr fun y hy ↦ ?_)
      (by rw [← dHull_succ]; exact (hull_mono hσ_mem hj₀ hleft hright (2 * s)).2.2.2)
    rw [Finset.mem_Icc] at hy; rcases lt_or_eq_of_le hy.2 with hylt | rfl
    · exact (perm_range_mem_Icc hfev hfod (by omega) (by omega)).2.trans (by omega)
    · rw [hds]; exact hσ_js1_lt_c.le.trans (hds ▸ hcd.le)
  have hc_next : cHull σ j₀ (2 * s + 1) = σ (j₀ + s + 1) := by
    rw [cHull_succ]
    refine le_antisymm (nextC_le_of_mem (by omega) (by omega))
      ((le_nextC_iff hcd.le).mpr fun y hy ↦ ?_)
    rw [Finset.mem_Icc] at hy; rcases lt_or_eq_of_le hy.2 with hylt | rfl
    · exact hσ_js1_lt_c.le.trans ((by omega : cHull σ j₀ (2 * s) ≤ j₀ - s).trans
        (perm_range_mem_Icc hfev hfod (by omega) (by omega)).1)
    · rw [hds]
  refine ⟨by omega, by omega, fun i hi1 his ↦ ?_⟩
  rcases lt_or_eq_of_le his with his' | rfl
  · exact hfod i hi1 (Nat.lt_succ_iff.mp his')
  · rw [show j₀ + (s + 1) = j₀ + s + 1 by omega]; omega

private lemma stefan_perm_of_caseA {σ : ℕ → ℕ} {r j₀ : ℕ} (hr : 1 ≤ r)
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀)
    (hmin_k : ∀ k, 1 ≤ k → k < 2 * r - 1 → ∀ j,
      cHull σ j₀ k ≤ j → j < dHull σ j₀ k → j ≠ j₀ → ¬ edge (σ := σ) j j₀)
    (hdiff : ∀ t ≤ 2 * r - 1, dHull σ j₀ t - cHull σ j₀ t = t + 1)
    (hc1 : cHull σ j₀ 1 + 1 = j₀) (hd1 : dHull σ j₀ 1 = j₀ + 1) :
    (∀ i < r, σ (r - i) = r + i + 1) ∧
      (∀ i, 1 ≤ i → i ≤ r → σ (r + i) = r - i) ∧ σ 0 = r := by
  have hstep1 : σ j₀ = j₀ + 1 ∧ σ (j₀ + 1) + 1 = j₀ := by
    have hc1_le : cHull σ j₀ 1 ≤ σ (j₀ + 1) := by
      rw [cHull_succ, cHull_zero, dHull_zero]; exact nextC_le_of_mem (Nat.le_succ j₀) le_rfl
    have hd1_ge : σ j₀ ≤ dHull σ j₀ 1 := by
      rw [dHull_succ, cHull_zero, dHull_zero]; exact le_nextD_of_mem le_rfl (Nat.le_succ j₀)
    have hσj0 : σ j₀ = j₀ + 1 := by omega
    have hne : σ (j₀ + 1) ≠ j₀ := fun heq ↦ hσ_nofix j₀ hj₀.le 2 (by omega) (by omega)
      (by rw [show (2 : ℕ) = 1 + 1 by rfl, iterate_succ_apply', iterate_one, hσj0, heq])
    exact ⟨hσj0, by omega⟩
  have hind : ∀ t, 1 ≤ t → t ≤ 2 * r - 1 →
      (t % 2 = 1 → ∃ s, t = 2 * s - 1 ∧ 1 ≤ s ∧ s ≤ r ∧
        cHull σ j₀ t + s = j₀ ∧ dHull σ j₀ t = j₀ + s ∧
        (∀ i < s, σ (j₀ - i) = j₀ + i + 1) ∧ (∀ i, 1 ≤ i → i ≤ s → σ (j₀ + i) = j₀ - i)) ∧
      (t % 2 = 0 → ∃ s, t = 2 * s ∧ 1 ≤ s ∧ s < r ∧
        cHull σ j₀ t + s = j₀ ∧ dHull σ j₀ t = j₀ + s + 1 ∧
        (∀ i ≤ s, σ (j₀ - i) = j₀ + i + 1) ∧ (∀ i, 1 ≤ i → i ≤ s → σ (j₀ + i) = j₀ - i)) := by
    intro t ht1 htr; induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht1) with rfl | ht_pos
      · refine ⟨fun _ ↦ ⟨1, rfl, le_rfl, hr, hc1, hd1, ?_, ?_⟩, fun h0 ↦ by simp at h0⟩
        · intro i hi; rw [show i = 0 by omega, Nat.sub_zero]; exact hstep1.1
        · intro i hi1 his; rw [show i = 1 by omega]; omega
      · obtain ⟨ih_odd, ih_even⟩ := ih ht_pos (by omega)
        rcases Nat.mod_two_eq_zero_or_one t with ht_ev | ht_od
        · obtain ⟨s, rfl, hs1, hsr, hcs, hds, hfev, hfod⟩ := ih_even ht_ev
          obtain ⟨hc', hd', hfod'⟩ := stefan_perm_step_even hσ_mem hσ_inj hσ_nofix hj₀
            hleft hright hs1 (hmin_k (2 * s) (by omega) (by omega)) (hdiff (2 * s + 1) htr)
            hcs hds hfev hfod
          refine ⟨fun _ ↦ ⟨s + 1, by omega, by omega, by omega, hc', hd', fun i hi ↦ ?_, hfod'⟩,
            fun h0 ↦ by omega⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with his | heq_s
          · exact hfev i his.le
          · rw [heq_s]; exact hfev s le_rfl
        · obtain ⟨s, ht_eq, hs1, hsr, hcs, hds, hfev, hfod⟩ := ih_odd ht_od
          have hsr_lt : s < r := by omega
          have ht_succ : t + 1 = 2 * s := by omega
          have hdiff_s : dHull σ j₀ (2 * s) - cHull σ j₀ (2 * s) = 2 * s + 1 := by
            simpa only [ht_succ] using hdiff (t + 1) htr
          rw [ht_eq] at hcs hds
          obtain ⟨hc', hd', hfev'⟩ := stefan_perm_step_odd hσ_mem hσ_inj hj₀ hleft hright
            hs1 (hmin_k (2 * s - 1) (by omega) (by omega)) hdiff_s hcs hds hfev hfod
          refine ⟨fun h1 ↦ by omega, fun _ ↦ ⟨s, by omega, hs1, hsr_lt, ?_, ?_, hfev', hfod⟩⟩
          · rwa [ht_succ]
          · rwa [ht_succ]
  obtain ⟨s, _, _, _, hcs, hds, hfev, hfod⟩ := (hind (2 * r - 1) (by omega) le_rfl).1 (by omega)
  have hs_eq : s = r := by omega
  rw [hs_eq] at hcs hds hfev hfod
  have hd_le := (hull_mono hσ_mem hj₀ hleft hright (2 * r - 1)).2.1
  have hj0_eq : j₀ = r := by omega
  rw [hj0_eq] at hfev hfod
  refine ⟨hfev, hfod, ?_⟩
  by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have heq : σ (r + (r - σ 0)) = σ 0 := by rw [hfod (r - σ 0) (by omega) (by omega)]; omega
    have := hσ_inj ⟨by omega, by omega⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩ heq; omega
  · have hσ0_le := hσ_mem 0 (Nat.zero_le _)
    have heq : σ (r - (σ 0 - r - 1)) = σ 0 := by rw [hfev (σ 0 - r - 1) (by omega)]; omega
    have := hσ_inj ⟨by omega, by omega⟩ ⟨Nat.zero_le _, Nat.zero_le _⟩ heq; omega

private def revPerm (σ : ℕ → ℕ) (r i : ℕ) : ℕ := 2 * r - σ (2 * r - i)

private lemma revPerm_hull {σ : ℕ → ℕ} {r j₀ : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hj₀ : j₀ < 2 * r)
    (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀) :
    ∀ t : ℕ, cHull (revPerm σ r) (2 * r - 1 - j₀) t = 2 * r - dHull σ j₀ t ∧
      dHull (revPerm σ r) (2 * r - 1 - j₀) t = 2 * r - cHull σ j₀ t := by
  have hnextC : ∀ c d, c ≤ d → d ≤ 2 * r →
      nextC (revPerm σ r) (2 * r - d) (2 * r - c) = 2 * r - nextD σ c d := fun c d hcd hd2r ↦ by
    have hcd' : 2 * r - d ≤ 2 * r - c := by omega
    dsimp only [nextC]; split_ifs
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy ↦ ?_)
    · obtain ⟨i, hi, heq⟩ := exists_eq_nextD (σ := σ) hcd
      have him := Finset.mem_Icc.mp hi
      have hle := Finset.inf'_le (revPerm σ r)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : 2 * r - i ∈ Finset.Icc (2 * r - d) (2 * r - c))
      have hrev : revPerm σ r (2 * r - i) = 2 * r - σ i := by
        dsimp [revPerm]; rw [Nat.sub_sub_self (him.2.trans hd2r)]
      rwa [hrev, heq] at hle
    · rw [Finset.mem_Icc] at hy
      exact Nat.sub_le_sub_left (le_nextD_of_mem (σ := σ) (by omega) (by omega)) (2 * r)
  have hnextD : ∀ c d, c ≤ d → d ≤ 2 * r →
      nextD (revPerm σ r) (2 * r - d) (2 * r - c) = 2 * r - nextC σ c d := fun c d hcd hd2r ↦ by
    have hcd' : 2 * r - d ≤ 2 * r - c := by omega
    dsimp only [nextD]; split_ifs
    refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) ?_
    · rw [Finset.mem_Icc] at hy
      exact Nat.sub_le_sub_left (nextC_le_of_mem (σ := σ) (by omega) (by omega)) (2 * r)
    · obtain ⟨i, hi, heq⟩ := exists_eq_nextC (σ := σ) hcd
      have him := Finset.mem_Icc.mp hi
      have hle := Finset.le_sup' (revPerm σ r)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : 2 * r - i ∈ Finset.Icc (2 * r - d) (2 * r - c))
      have hrev : revPerm σ r (2 * r - i) = 2 * r - σ i := by
        dsimp [revPerm]; rw [Nat.sub_sub_self (him.2.trans hd2r)]
      rwa [hrev, heq] at hle
  intro t; induction t with
  | zero => rw [cHull_zero, dHull_zero, cHull_zero, dHull_zero]; omega
  | succ t ih =>
    have hm := hull_mono hσ_mem hj₀ hleft hright t
    exact ⟨by rw [cHull_succ, ih.1, ih.2, hnextC _ _ hm.1.le hm.2.1, ← dHull_succ],
      by rw [dHull_succ, ih.1, ih.2, hnextD _ _ hm.1.le hm.2.1, ← cHull_succ]⟩

private lemma revPerm_props {σ : ℕ → ℕ} {r : ℕ}
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i) :
    (∀ i ≤ 2 * r, revPerm σ r i ≤ 2 * r) ∧ InjOn (revPerm σ r) (Icc 0 (2 * r)) ∧
    (∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → (revPerm σ r)^[m] i ≠ i) ∧
    (∀ i < 2 * r, ∀ j < 2 * r,
      edge (σ := revPerm σ r) i j ↔ edge (σ := σ) (2 * r - 1 - i) (2 * r - 1 - j)) := by
  have hmem : ∀ i ≤ 2 * r, revPerm σ r i ≤ 2 * r := fun i _ ↦ by dsimp [revPerm]; omega
  have hinj : InjOn (revPerm σ r) (Icc 0 (2 * r)) := fun a ha b hb hab ↦ by
    rcases ha with ⟨_, ha2⟩; rcases hb with ⟨_, hb2⟩; dsimp [revPerm] at hab
    have := hσ_mem (2 * r - a) (by omega); have := hσ_mem (2 * r - b) (by omega)
    have h2 := hσ_inj ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (by omega : σ (2 * r - a) = σ (2 * r - b))
    omega
  have hiter : ∀ m i, i ≤ 2 * r → (revPerm σ r)^[m] i = 2 * r - σ^[m] (2 * r - i) ∧
      σ^[m] (2 * r - i) ≤ 2 * r := fun m i hi ↦ by
    induction m with
    | zero => simp only [iterate_zero, id_eq]; exact ⟨by omega, by omega⟩
    | succ m ihm =>
      rw [iterate_succ_apply', iterate_succ_apply', ihm.1]
      exact ⟨by dsimp [revPerm]; rw [Nat.sub_sub_self ihm.2], hσ_mem _ ihm.2⟩
  have hnofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → (revPerm σ r)^[m] i ≠ i :=
    fun i hi m hm1 hmr heq ↦ by
      obtain ⟨hrev, _⟩ := hiter m i hi; rw [hrev] at heq
      exact hσ_nofix (2 * r - i) (by omega) m hm1 hmr (by omega)
  have hedge : ∀ i < 2 * r, ∀ j < 2 * r, edge (σ := revPerm σ r) i j ↔
      edge (σ := σ) (2 * r - 1 - i) (2 * r - 1 - j) := fun i hi j hj ↦ by
    have := hσ_mem (2 * r - i) (by omega); have := hσ_mem (2 * r - 1 - i) (by omega)
    dsimp [edge, revPerm]
    rw [show 2 * r - (i + 1) = 2 * r - 1 - i by omega, show 2 * r - 1 - i + 1 = 2 * r - i by omega]
    omega
  exact ⟨hmem, hinj, hnofix, hedge⟩

private lemma stefan_dual_perm_of_hull_full {σ : ℕ → ℕ} {r j₀ : ℕ} (hr : 1 ≤ r)
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i)
    (hj₀ : j₀ < 2 * r) (hleft : j₀ + 1 ≤ σ j₀) (hright : σ (j₀ + 1) ≤ j₀)
    (hmin_k : ∀ k, 1 ≤ k → k < 2 * r - 1 → ∀ j,
      cHull σ j₀ k ≤ j → j < dHull σ j₀ k → j ≠ j₀ → ¬ edge (σ := σ) j j₀)
    (hdiff : ∀ t ≤ 2 * r - 1, dHull σ j₀ t - cHull σ j₀ t = t + 1) (hc1_eq : cHull σ j₀ 1 = j₀) :
    (∀ i < r, revPerm σ r (r - i) = r + i + 1) ∧
      (∀ i, 1 ≤ i → i ≤ r → revPerm σ r (r + i) = r - i) ∧ revPerm σ r 0 = r := by
  obtain ⟨hmem', hinj', hnofix', hedge'⟩ := revPerm_props hσ_mem hσ_inj hσ_nofix
  have hhull' := revPerm_hull hσ_mem hj₀ hleft hright
  have hleft' : (2 * r - 1 - j₀) + 1 ≤ revPerm σ r (2 * r - 1 - j₀) := by
    have := hσ_mem (j₀ + 1) (by omega); dsimp [revPerm]
    rw [show 2 * r - (2 * r - 1 - j₀) = j₀ + 1 by omega]; omega
  have hright' : revPerm σ r ((2 * r - 1 - j₀) + 1) ≤ 2 * r - 1 - j₀ := by
    have := hσ_mem j₀ (by omega); dsimp [revPerm]
    rw [show 2 * r - (2 * r - 1 - j₀ + 1) = j₀ by omega]; omega
  have hmin_k' : ∀ k, 1 ≤ k → k < 2 * r - 1 → ∀ j, cHull (revPerm σ r) (2 * r - 1 - j₀) k ≤ j →
      j < dHull (revPerm σ r) (2 * r - 1 - j₀) k → j ≠ 2 * r - 1 - j₀ →
      ¬ edge (σ := revPerm σ r) j (2 * r - 1 - j₀) := fun k hk1 hkr j hc hd hne hed ↦ by
    have hc' := (hhull' k).1; have hd' := (hhull' k).2
    have := (hull_mono hσ_mem hj₀ hleft hright k).2.1
    rw [hedge' j (by omega) (2 * r - 1 - j₀) (by omega),
      show 2 * r - 1 - (2 * r - 1 - j₀) = j₀ by omega] at hed
    exact hmin_k k hk1 hkr (2 * r - 1 - j) (by omega) (by omega) (by omega) hed
  have hdiff' : ∀ t ≤ 2 * r - 1, dHull (revPerm σ r) (2 * r - 1 - j₀) t -
      cHull (revPerm σ r) (2 * r - 1 - j₀) t = t + 1 := fun t ht ↦ by
    have := (hull_mono hσ_mem hj₀ hleft hright t).2.1
    have := (hull_mono hσ_mem hj₀ hleft hright t).1
    rw [(hhull' t).1, (hhull' t).2]; have := hdiff t ht; omega
  have := (hull_mono hσ_mem hj₀ hleft hright 1).2.1; have := hdiff 1 (by omega)
  exact stefan_perm_of_caseA hr hmem' hinj' hnofix' (by omega) hleft' hright'
    hmin_k' hdiff' (by rw [(hhull' 1).1]; omega) (by rw [(hhull' 1).2]; omega)

private lemma combinatorial_stefan_or_shorter_odd_cycle {σ : ℕ → ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r) (hσ_inj : InjOn σ (Icc 0 (2 * r)))
    (hσ_cyc : ∀ i ≤ 2 * r, ∀ j ≤ 2 * r, ∃ m, σ^[m] i = j)
    (hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i) :
    (∃ m j₀, 3 ≤ m ∧ Odd m ∧ m < 2 * r + 1 ∧ ∃ q : ℕ → ℕ,
      (∀ t ≤ m, q t < 2 * r) ∧ q m = q 0 ∧ q 0 = j₀ ∧
      (∀ t < m, edge (σ := σ) (q t) (q (t + 1))) ∧
      ((∀ t, 0 < t → t < m → q t ≠ j₀) ∨ (q 1 = j₀ ∧ ∀ t, 2 ≤ t → t < m → q t ≠ j₀))) ∨
    ((∀ i < r, σ (r - i) = r + i + 1) ∧
      (∀ i, 1 ≤ i → i ≤ r → σ (r + i) = r - i) ∧ σ 0 = r) ∨
    ((∀ i < r, revPerm σ r (r - i) = r + i + 1) ∧
      (∀ i, 1 ≤ i → i ≤ r → revPerm σ r (r + i) = r - i) ∧ revPerm σ r 0 = r) := by
  classical
  have h0_lt : 0 < σ 0 := (Nat.zero_le _).lt_of_ne fun h0 ↦
    hσ_nofix 0 (Nat.zero_le _) 1 le_rfl (by omega) (by simpa [iterate_one] using h0.symm)
  let S := (Finset.Icc 0 (2 * r)).filter (fun i ↦ i < σ i)
  have hSne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h0_lt⟩⟩
  let j₀ := S.max' hSne; have hj0_mem := Finset.mem_filter.mp (S.max'_mem hSne)
  have hj0_le : j₀ ≤ 2 * r := (Finset.mem_Icc.mp hj0_mem.1).2
  have hleft : j₀ + 1 ≤ σ j₀ := hj0_mem.2
  have hj₀ : j₀ < 2 * r := hj0_le.lt_of_ne fun hEq ↦ by
    have := hσ_mem (2 * r) le_rfl; rw [hEq] at hleft; omega
  have hright : σ (j₀ + 1) ≤ j₀ := by
    have hnot : ¬ (j₀ + 1 < σ (j₀ + 1)) := fun hlt ↦ (Nat.lt_succ_self j₀).not_ge
      (Finset.le_max' S (j₀ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj₀⟩, hlt⟩))
    have hne : σ (j₀ + 1) ≠ j₀ + 1 := fun heq ↦
      hσ_nofix (j₀ + 1) hj₀ 1 le_rfl (by omega) (by simpa [iterate_one] using heq)
    omega
  obtain ⟨j_ex, hj_ex_lt, hj_ex_ne, hj_ex_ed⟩ := exists_ne_edge_to_j0 hσ_mem hσ_inj hj₀ hleft hright
  have hreach := hull_reaches_all hσ_mem hσ_cyc hj₀ hleft hright
  let P : ℕ → Prop := fun k ↦ 1 ≤ k ∧
    ∃ j, cHull σ j₀ k ≤ j ∧ j < dHull σ j₀ k ∧ j ≠ j₀ ∧ edge (σ := σ) j j₀
  have hP_ex : ∃ k, P k := ⟨2 * r - 1, by omega, j_ex,
    by rw [hreach.1]; exact Nat.zero_le _, by rw [hreach.2]; exact hj_ex_lt, hj_ex_ne, hj_ex_ed⟩
  let kstar := Nat.find hP_ex; have hkstar_spec : P kstar := Nat.find_spec hP_ex
  have hkstar_le : kstar ≤ 2 * r - 1 := Nat.find_min' hP_ex ⟨by omega, j_ex,
    by rw [hreach.1]; exact Nat.zero_le _, by rw [hreach.2]; exact hj_ex_lt, hj_ex_ne, hj_ex_ed⟩
  have hkstar_min : ∀ k < kstar, ¬ P k := fun k hk ↦ Nat.find_min hP_ex hk
  rcases lt_or_eq_of_le hkstar_le with hk_lt | hk_eq
  · left; obtain ⟨hk1, jstar, hj_c, hj_d, hj_ne, hj_ed⟩ := hkstar_spec
    obtain ⟨p, hp0, hpk, hpb, hped⟩ := exists_edge_path_of_hull hσ_mem hj₀ hleft hright hj_c hj_d
    have hp_ne : ∀ t, 0 < t → t ≤ kstar → p t ≠ j₀ := fun t ht0 htk hpeq ↦ by
      rcases eq_or_lt_of_le htk with rfl | htk_lt
      · exact hj_ne (hpk ▸ hpeq)
      · have hwalk : ∀ s ≤ kstar - t, cHull σ j₀ s ≤ p (t + s) ∧ p (t + s) < dHull σ j₀ s :=
          fun s hs ↦ by induction s with
          | zero => rw [add_zero, hpeq, cHull_zero, dHull_zero]; omega
          | succ s ihs =>
            rw [show t + (s + 1) = (t + s) + 1 by omega]
            exact hull_mem_of_edge (ihs (by omega)).1 (ihs (by omega)).2 (hped (t + s) (by omega))
        have hfin := hwalk (kstar - t) le_rfl; rw [Nat.add_sub_cancel' htk_lt.le, hpk] at hfin
        exact hkstar_min (kstar - t) (by omega) ⟨by omega, jstar, hfin.1, hfin.2, hj_ne, hj_ed⟩
    have hp_lt2r : ∀ t ≤ kstar, p t < 2 * r := fun t ht ↦
      (hpb t ht).2.trans_le (hull_mono hσ_mem hj₀ hleft hright t).2.1
    by_cases hodd : Odd (kstar + 1)
    · obtain ⟨u, hu⟩ := hodd
      refine ⟨kstar + 1, j₀, by omega, ⟨u, hu⟩, by omega,
        fun t ↦ if t = kstar + 1 then j₀ else p t, fun t ht ↦ ?_, by simp [hp0], by simp [hp0],
        fun t ht ↦ ?_, Or.inl fun t ht0 htL ↦ ?_⟩
      · dsimp only; split_ifs; exacts [hj₀, hp_lt2r t (by omega)]
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with htk | heq_k
        · simp only [show t ≠ kstar + 1 by omega, show t + 1 ≠ kstar + 1 by omega, ↓reduceIte]
          exact hped t htk
        · rw [heq_k]; simp only [show kstar ≠ kstar + 1 by omega, ↓reduceIte, hpk]; exact hj_ed
      · simp only [show t ≠ kstar + 1 by omega, ↓reduceIte]; exact hp_ne t ht0 (by omega)
    · obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp hodd
      refine ⟨kstar + 2, j₀, by omega, ⟨u, by omega⟩, by omega,
        fun t ↦ if t = 0 ∨ t = kstar + 2 then j₀ else p (t - 1),
        fun t ht ↦ ?_, by simp, by simp, fun t ht ↦ ?_,
        Or.inr ⟨by simp [hp0], fun t ht2 htL ↦ ?_⟩⟩
      · dsimp only; split_ifs; exacts [hj₀, hp_lt2r (t - 1) (by omega)]
      · rcases eq_or_ne t 0 with rfl | ht0
        · simp only [true_or, ↓reduceIte, show ¬ (1 = 0 ∨ 1 = kstar + 2) by omega,
            Nat.sub_self, hp0]; exact Or.inr ⟨hright, hleft⟩
        · rcases eq_or_ne (t + 1) (kstar + 2) with ht1 | ht1
          · simp only [show ¬ (t = 0 ∨ t = kstar + 2) by omega, ht1, or_true, ↓reduceIte,
              show t - 1 = kstar by omega, hpk]; exact hj_ed
          · simp only [show ¬ (t = 0 ∨ t = kstar + 2) by omega, ht1, or_false, ↓reduceIte,
              show t + 1 - 1 = (t - 1) + 1 by omega]; exact hped (t - 1) (by omega)
      · simp only [show ¬ (t = 0 ∨ t = kstar + 2) by omega, ↓reduceIte]
        exact hp_ne (t - 1) (by omega) (by omega)
  · right
    have hmin_k : ∀ k, 1 ≤ k → k < 2 * r - 1 → ∀ j,
        cHull σ j₀ k ≤ j → j < dHull σ j₀ k → j ≠ j₀ → ¬ edge (σ := σ) j j₀ :=
      fun k hk1 hkr j hc hd hne hed ↦ hkstar_min k (hk_eq ▸ hkr) ⟨hk1, j, hc, hd, hne, hed⟩
    have hgrowth : ∀ t < 2 * r - 1,
        dHull σ j₀ t - cHull σ j₀ t < dHull σ j₀ (t + 1) - cHull σ j₀ (t + 1) := fun t ht ↦
      hull_strict_growth hσ_mem hσ_cyc hj₀ hleft hright fun hfull ↦ by
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · rw [cHull_zero, dHull_zero] at hfull; omega
        · exact hmin_k t ht0 ht j_ex (by rw [hfull.1]; exact Nat.zero_le _)
            (by rw [hfull.2]; exact hj_ex_lt) hj_ex_ne hj_ex_ed
    have hdiff_ge : ∀ t ≤ 2 * r - 1, t + 1 ≤ dHull σ j₀ t - cHull σ j₀ t := fun t ht ↦ by
      induction t with
      | zero => rw [cHull_zero, dHull_zero]; omega
      | succ t ih => have := hgrowth t (by omega); have := ih (by omega); omega
    have hdiff_le : ∀ t ≤ 2 * r - 1,
        dHull σ j₀ t - cHull σ j₀ t + (2 * r - 1 - t) ≤ 2 * r := fun t ht ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht; induction d generalizing t with
      | zero => rw [show t = 2 * r - 1 by omega, hreach.1, hreach.2]; omega
      | succ d ih => have := ih (t + 1) (by omega) (by omega); have := hgrowth t (by omega); omega
    have hdiff : ∀ t ≤ 2 * r - 1, dHull σ j₀ t - cHull σ j₀ t = t + 1 := fun t ht ↦ by
      have := hdiff_ge t ht; have := hdiff_le t ht; omega
    have hdiff1 := hdiff 1 (by omega)
    have hc1_le : cHull σ j₀ 1 ≤ j₀ := (hull_mono hσ_mem hj₀ hleft hright 0).2.2.1
    have hd1_ge : j₀ + 1 ≤ dHull σ j₀ 1 := (hull_mono hσ_mem hj₀ hleft hright 0).2.2.2
    rcases eq_or_lt_of_le hc1_le with hc1_eq | hc1_lt
    · exact Or.inr (stefan_dual_perm_of_hull_full hr hσ_mem hσ_inj hσ_nofix hj₀ hleft hright
        hmin_k hdiff hc1_eq)
    · exact Or.inl (stefan_perm_of_caseA hr hσ_mem hσ_inj hσ_nofix hj₀ hleft hright hmin_k
        hdiff (by omega) (by omega))

end CombinatorialCoveringGraph

section MinimalOddPeriodStefan

private lemma stefan_of_perm_spec {α : Type*} [LinearOrder α] {f : α → α} {a b : α}
    {r : ℕ} (hr : 1 ≤ r) {x : ℕ → α} {σ : ℕ → ℕ}
    (hx_ab : ∀ i ≤ 2 * r, x i ∈ Icc a b) (hx_strict : ∀ i j, i < j → j ≤ 2 * r → x i < x j)
    (hf_x : ∀ i ≤ 2 * r, f (x i) = x (σ i)) (h1 : ∀ i < r, σ (r - i) = r + i + 1)
    (h2 : ∀ i, 1 ≤ i → i ≤ r → σ (r + i) = r - i) (h3 : σ 0 = r) :
    ∃ z : ℕ → α, (∀ m ≤ 2 * r, z m ∈ Icc a b) ∧ IsStefanCycle f r z := by
  let z : ℕ → α := fun m ↦
    if m = 0 then x r else if m % 2 = 1 then x (r + (m + 1) / 2) else x (r - m / 2)
  have hz_mem : ∀ m ≤ 2 * r, z m ∈ Icc a b := fun m hm ↦ by
    dsimp [z]; split_ifs <;> exact hx_ab _ (by omega)
  have hz_ev : ∀ k, 1 ≤ k → k ≤ r → z (2 * k) = x (r - k) := fun k hk1 _ ↦ by
    dsimp [z]; split_ifs <;> first | omega | rw [Nat.mul_div_right k (by omega)]
  have hz_od : ∀ k < r, z (2 * k + 1) = x (r + k + 1) := fun k _ ↦ by
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    dsimp [z]; simp only [hmod, ↓reduceIte]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mul_div_right (k + 1) (by omega), add_assoc]
  have hz0 : z 0 = x r := by simp [z]
  refine ⟨z, hz_mem, hr, fun m hm ↦ ?_, ?_, fun k hk1 hkr ↦ ?_, ?_, ?_, fun k hk1 hkr ↦ ?_⟩
  · rcases eq_or_ne m 0 with rfl | hm0
    · rw [hz0, show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, hz_od 0 hr, hf_x r (by omega),
        show r = r - 0 from (Nat.sub_zero r).symm, h1 0 hr]; rfl
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [hz_ev k (by omega) (by omega), hz_od k (by omega), hf_x (r - k) (by omega),
          h1 k (by omega)]
      · rw [hz_od k (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
          hz_ev (k + 1) (by omega) (by omega), hf_x (r + k + 1) (by omega),
          show r + k + 1 = r + (k + 1) by omega, h2 (k + 1) (by omega) (by omega)]
  · rw [hz_ev r hr le_rfl, Nat.sub_self, hz0, hf_x 0 (Nat.zero_le _), h3]
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega, hz_ev (k + 1) (by omega) hkr, hz_ev k hk1 hkr.le]
    exact hx_strict _ _ (by omega) (by omega)
  · rw [show (2 : ℕ) = 2 * 1 by rfl, hz_ev 1 le_rfl hr, hz0]
    exact hx_strict _ _ (by omega) (by omega)
  · rw [hz0, show (1 : ℕ) = 2 * 0 + 1 by rfl, hz_od 0 hr]
    exact hx_strict _ _ (by omega) (by omega)
  · rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, hz_od (k - 1) (by omega), hz_od k hkr]
    exact hx_strict _ _ (by omega) (by omega)

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

private lemma not_shorter_odd_cycle_of_min {f : α → α} {a b : α} {r m j₀ : ℕ}
    {x : ℕ → α} {σ q : ℕ → ℕ} (hf : ContinuousOn f (Icc a b))
    (hx_ab : ∀ i ≤ 2 * r, x i ∈ Icc a b) (hx_strict : ∀ i j, i < j → j ≤ 2 * r → x i < x j)
    (hf_x : ∀ i ≤ 2 * r, f (x i) = x (σ i)) (hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r)
    (hx_mp : ∀ i ≤ 2 * r, minimalPeriod f (x i) = 2 * r + 1)
    (hmin : ∀ y ∈ Icc a b, Odd (minimalPeriod f y) → 3 ≤ minimalPeriod f y →
      2 * r + 1 ≤ minimalPeriod f y)
    (hm3 : 3 ≤ m) (hmodd : Odd m) (hmr : m < 2 * r + 1)
    (hq_lt : ∀ t ≤ m, q t < 2 * r) (hqm : q m = q 0) (hq0 : q 0 = j₀)
    (hqed : ∀ t < m, edge (σ := σ) (q t) (q (t + 1)))
    (hq_disj : (∀ t, 0 < t → t < m → q t ≠ j₀) ∨ (q 1 = j₀ ∧ ∀ t, 2 ≤ t → t < m → q t ≠ j₀)) :
    False := by
  have hx_le : ∀ i j, i ≤ j → j ≤ 2 * r → x i ≤ x j := fun i j hij hj ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hx_strict i j h hj).le)
  have hcont : ∀ t < m, ContinuousOn f (Icc (x (q t)) (x (q t + 1))) := fun t ht ↦ by
    have hqt := hq_lt t ht.le
    exact hf.mono (Icc_subset_Icc (hx_ab _ hqt.le).1 (hx_ab _ (by omega)).2)
  have hcov : ∀ t < m, IntervalCovers f (x (q t)) (x (q t + 1))
      (x (q (t + 1))) (x (q (t + 1) + 1)) := fun t ht ↦ by
    have hqt := hq_lt t ht.le; have hqt1 := hq_lt (t + 1) (by omega)
    rcases hqed t ht with ⟨hle1, hle2⟩ | ⟨hle1, hle2⟩
    · exact intervalCovers_of_le_of_le (hx_strict _ _ (Nat.lt_succ_self _) hqt).le
        (hx_strict _ _ (Nat.lt_succ_self _) hqt1).le (hcont t ht)
        (by rw [hf_x _ hqt.le]; exact hx_le _ _ hle1 hqt1.le)
        (by rw [hf_x _ hqt]; exact hx_le _ _ hle2 (hσ_mem _ hqt))
    · exact intervalCovers_of_ge_of_ge (hx_strict _ _ (Nat.lt_succ_self _) hqt).le
        (hx_strict _ _ (Nat.lt_succ_self _) hqt1).le (hcont t ht)
        (by rw [hf_x _ hqt]; exact hx_le _ _ hle1 hqt1.le)
        (by rw [hf_x _ hqt.le]; exact hx_le _ _ hle2 (hσ_mem _ hqt.le))
  obtain ⟨y, hy0, hper, hitin⟩ := exists_periodic_orbit_of_cycle_intervalCovers
    (by omega : 1 ≤ m) hcont hcov (congr_arg x hqm) (congr_arg (fun k ↦ x (k + 1)) hqm)
  have hy_ab : y ∈ Icc a b := by
    have hq0_lt := hq_lt 0 (Nat.zero_le m)
    exact Icc_subset_Icc (hx_ab (q 0) hq0_lt.le).1 (hx_ab (q 0 + 1) hq0_lt).2 hy0
  have hy_mp : minimalPeriod f y = m := by
    refine Nat.le_antisymm (hper.minimalPeriod_le (by omega)) ?_
    by_contra! hd_lt
    have hd_pos := hper.minimalPeriod_pos (by omega); have hd_dvd := hper.minimalPeriod_dvd
    let t : ℕ := if minimalPeriod f y = 1 then 2 else minimalPeriod f y
    have ht_pos : 0 < t := by dsimp [t]; split_ifs <;> omega
    have ht_lt : t < m := by dsimp [t]; split_ifs <;> omega
    have hqt_ne : q t ≠ q 0 := by
      rw [hq0]; rcases hq_disj with hall | ⟨_, h2⟩
      · exact hall t ht_pos ht_lt
      · dsimp [t] at *; split_ifs with hd1
        · exact h2 2 le_rfl (by omega)
        · have hmp_lt : minimalPeriod f y < m := by simpa [hd1] using ht_lt
          exact h2 _ (by omega) hmp_lt
    have hft_eq : f^[t] y = y := by
      dsimp [t]; split_ifs with hd1
      · have hfx := minimalPeriod_eq_one_iff_isFixedPt.mp hd1; change f (f y) = y; rw [hfx, hfx]
      · exact iterate_minimalPeriod
    have hy_inter : y ∈ Icc (x (q 0)) (x (q 0 + 1)) ∩ Icc (x (q t)) (x (q t + 1)) :=
      ⟨hy0, hft_eq ▸ hitin t ht_lt⟩
    have hy_mp_2r1 : minimalPeriod f y = 2 * r + 1 := by
      rcases lt_or_gt_of_ne hqt_ne with hlt | hgt
      · exact (le_antisymm (hy_inter.2.2.trans (hx_le _ _ hlt (hq_lt 0 (Nat.zero_le m)).le))
          hy_inter.1.1) ▸ hx_mp _ (hq_lt 0 (Nat.zero_le m)).le
      · exact (le_antisymm (hy_inter.1.2.trans (hx_le _ _ hgt (hq_lt t ht_lt.le).le))
          hy_inter.2.1) ▸ hx_mp _ (hq_lt t ht_lt.le).le
    omega
  have := hmin y hy_ab (hy_mp ▸ hmodd) (hy_mp ▸ hm3); omega

/-- **Odd minimal-period Štefan cycle realization**: if $a \le b$, $f : \alpha \to \alpha$ is
continuous on $[a, b]$ with $f([a, b]) \subseteq [a, b]$, and $x_0 \in [a, b]$ has odd minimal
period $2r + 1 \ge 3$ ($r \ge 1$) that is minimal among all odd minimal periods $\ge 3$ realized
by $f$ in $[a, b]$, then either $f$ admits a Štefan cycle of period $2r + 1$ in $[a, b]$, or its
order-dual map `toDual ∘ f ∘ ofDual` admits a Štefan cycle of period $2r + 1$ in $[a, b]$. -/
theorem exists_isStefanCycle_or_dual_of_minimal_odd_period {f : α → α} {a b x₀ : α} {r : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hr : 1 ≤ r) (hmp : minimalPeriod f x₀ = 2 * r + 1)
    (hmin : ∀ y ∈ Icc a b, Odd (minimalPeriod f y) → 3 ≤ minimalPeriod f y →
      2 * r + 1 ≤ minimalPeriod f y) :
    (∃ z : ℕ → α, (∀ m ≤ 2 * r, z m ∈ Icc a b) ∧ IsStefanCycle f r z) ∨
    (∃ z : ℕ → αᵒᵈ, (∀ m ≤ 2 * r, ofDual (z m) ∈ Icc a b) ∧
      IsStefanCycle (toDual ∘ f ∘ ofDual) r z) := by
  have _ := hab
  have hx₀_per : x₀ ∈ periodicPts f :=
    minimalPeriod_pos_iff_mem_periodicPts.mp (hmp ▸ Nat.succ_pos _)
  let O := (Finset.range (2 * r + 1)).image (fun k ↦ f^[k] x₀)
  have hO_card : O.card = 2 * r + 1 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range (2 * r + 1)
    · intro i hi j hj heq; rw [Finset.coe_range, mem_Iio] at hi hj
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (hmp.symm ▸ hi) (hmp.symm ▸ hj)).mp heq
  have hO_sub : ∀ y ∈ O, y ∈ Icc a b := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hmaps.iterate k hx₀
  have hO_maps : ∀ y ∈ O, f y ∈ O := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(k + 1) % (2 * r + 1),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)), ?_⟩
    rw [← iterate_succ_apply' f k x₀, ← hmp, iterate_mod_minimalPeriod_eq]
  have hO_mp : ∀ y ∈ O, minimalPeriod f y = 2 * r + 1 := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; rw [minimalPeriod_apply_iterate hx₀_per k, hmp]
  let e : Fin (2 * r + 1) ≃o O := O.orderIsoOfFin hO_card
  let x : ℕ → α := fun i ↦
    if hi : i < 2 * r + 1 then (e ⟨i, hi⟩ : α) else (e ⟨0, Nat.succ_pos _⟩ : α)
  have hx_mem : ∀ i ≤ 2 * r, x i ∈ O := fun i hi ↦ by
    dsimp [x]; split_ifs with hlt; exacts [(e ⟨i, hlt⟩).2, by omega]
  have hx_strict : ∀ i j, i < j → j ≤ 2 * r → x i < x j := fun i j hij hj ↦ by
    dsimp [x]; split_ifs with hi1 hj1
    · exact Subtype.coe_lt_coe.mpr (e.strictMono (Fin.mk_lt_mk.mpr hij))
    all_goals omega
  have hx_inj : InjOn x (Icc 0 (2 * r)) := fun i hi j hj heq ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hx_strict i j hlt hj.2).ne heq).elim
    · rfl
    · exact ((hx_strict j i hgt hi.2).ne' heq).elim
  let σ : ℕ → ℕ := fun i ↦
    if hi : i < 2 * r + 1 then (e.symm ⟨f (x i), hO_maps _ (hx_mem i (by omega))⟩).1 else i
  have hσ_mem : ∀ i ≤ 2 * r, σ i ≤ 2 * r := fun i hi ↦ by
    dsimp [σ]; split_ifs with hlt
    · exact Nat.lt_succ_iff.mp (e.symm ⟨f (x i), hO_maps _ (hx_mem i hi)⟩).isLt
    · omega
  have hf_x : ∀ i ≤ 2 * r, f (x i) = x (σ i) := fun i hi ↦ by
    have hi_lt : i < 2 * r + 1 := by omega
    have hσ_eq : σ i = (e.symm ⟨f (x i), hO_maps _ (hx_mem i hi)⟩).1 := by
      dsimp [σ]; simp only [hi_lt, ↓reduceDIte]
    have hσi : σ i < 2 * r + 1 := Nat.lt_succ_of_le (hσ_mem i hi)
    conv_rhs => dsimp [x]; simp only [hσi, ↓reduceDIte]
    have heq := congr_arg Subtype.val (e.apply_symm_apply ⟨f (x i), hO_maps _ (hx_mem i hi)⟩)
    simpa only [hσ_eq, Fin.eta] using heq.symm
  have hσ_iter : ∀ m i, i ≤ 2 * r → σ^[m] i ≤ 2 * r ∧ f^[m] (x i) = x (σ^[m] i) := fun m i hi ↦ by
    induction m with
    | zero => simpa using hi
    | succ m ihm =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact ⟨hσ_mem _ ihm.1, by rw [ihm.2, hf_x _ ihm.1]⟩
  have hσ_inj : InjOn σ (Icc 0 (2 * r)) := fun i hi j hj heq ↦ by
    have hfeq : f (x i) = f (x j) := by rw [hf_x i hi.2, hf_x j hj.2, heq]
    have hpi : f^[2 * r + 1] (x i) = x i := by
      have h := iterate_minimalPeriod (f := f) (x := x i); rwa [hO_mp _ (hx_mem i hi.2)] at h
    have hpj : f^[2 * r + 1] (x j) = x j := by
      have h := iterate_minimalPeriod (f := f) (x := x j); rwa [hO_mp _ (hx_mem j hj.2)] at h
    exact hx_inj hi hj (by
      rw [← hpi, ← hpj, show 2 * r + 1 = 2 * r + 1 from rfl, iterate_succ_apply,
        iterate_succ_apply, hfeq])
  have hσ_cyc : ∀ i ≤ 2 * r, ∀ j ≤ 2 * r, ∃ m, σ^[m] i = j := fun i hi j hj ↦ by
    obtain ⟨ki, hki_m, hki⟩ := Finset.mem_image.mp (hx_mem i hi)
    obtain ⟨kj, _, hkj⟩ := Finset.mem_image.mp (hx_mem j hj)
    have hki_lt := Finset.mem_range.mp hki_m; let m := (2 * r + 1) - ki + kj
    have hfm : f^[m] (x i) = x j := by
      rw [← hki, ← hkj, ← iterate_add_apply, show m + ki = kj + (2 * r + 1) by omega,
        iterate_add_apply, show 2 * r + 1 = minimalPeriod f x₀ from hmp.symm, iterate_minimalPeriod]
    exact ⟨m, hx_inj ⟨Nat.zero_le _, (hσ_iter m i hi).1⟩ ⟨Nat.zero_le _, hj⟩
      (by rw [← (hσ_iter m i hi).2, hfm])⟩
  have hσ_nofix : ∀ i ≤ 2 * r, ∀ m, 1 ≤ m → m < 2 * r + 1 → σ^[m] i ≠ i :=
    fun i hi m hm1 hmr heq ↦ by
      have hfm : f^[m] (x i) = x i := by rw [(hσ_iter m i hi).2, heq]
      have hdvd := IsPeriodicPt.minimalPeriod_dvd hfm
      rw [hO_mp _ (hx_mem i hi)] at hdvd; have := Nat.le_of_dvd hm1 hdvd; omega
  rcases combinatorial_stefan_or_shorter_odd_cycle hr hσ_mem hσ_inj hσ_cyc hσ_nofix with
    ⟨m, j₀, hm3, hmodd, hmr, q, hq_lt, hqm, hq0, hqed, hq_disj⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact (not_shorter_odd_cycle_of_min hf (fun i hi ↦ hO_sub _ (hx_mem i hi)) hx_strict hf_x
      hσ_mem (fun i hi ↦ hO_mp _ (hx_mem i hi)) hmin hm3 hmodd hmr (q := q)
      hq_lt hqm hq0 hqed hq_disj).elim
  · exact Or.inl (stefan_of_perm_spec hr (fun i hi ↦ hO_sub _ (hx_mem i hi))
      hx_strict hf_x h1 h2 h3)
  · right
    let x' : ℕ → αᵒᵈ := fun i ↦ toDual (x (2 * r - i))
    have hx'_ab : ∀ i ≤ 2 * r, x' i ∈ Icc (toDual b) (toDual a) := fun i hi ↦ by
      rw [Icc_toDual]; exact hO_sub _ (hx_mem (2 * r - i) (by omega))
    have hx'_strict : ∀ i j, i < j → j ≤ 2 * r → x' i < x' j := fun i j hij hj ↦
      toDual_lt_toDual.mpr (hx_strict (2 * r - j) (2 * r - i) (by omega) (by omega))
    have hf_x' : ∀ i ≤ 2 * r, (toDual ∘ f ∘ ofDual) (x' i) = x' (revPerm σ r i) := fun i hi ↦ by
      dsimp only [Function.comp_apply, x', revPerm]
      rw [ofDual_toDual, hf_x (2 * r - i) (by omega),
        Nat.sub_sub_self (hσ_mem (2 * r - i) (by omega))]
    obtain ⟨z', hz'_mem, hstef⟩ :=
      stefan_of_perm_spec (f := toDual ∘ f ∘ ofDual) hr hx'_ab hx'_strict hf_x' h1 h2 h3
    exact ⟨z', fun m hm ↦ by have h := hz'_mem m hm; rwa [Icc_toDual] at h, hstef⟩

end MinimalOddPeriodStefan

section FullSharkovskiiTheorem

private lemma continuousOn_iterate {α : Type*} [Preorder α] [TopologicalSpace α]
    {f : α → α} {a b : α} (hf : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) : ∀ k : ℕ, ContinuousOn (f^[k]) (Icc a b)
  | 0 => continuousOn_id
  | k + 1 => iterate_succ' f k ▸ hf.comp (continuousOn_iterate hf hmaps k) (hmaps.iterate k)

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

private lemma exists_minimalPeriod_of_isStefanCycle_dual {f : α → α} {a b : α} {r n : ℕ}
    {z : ℕ → αᵒᵈ} (hf : ContinuousOn f (Icc a b))
    (hz_ab : ∀ m ≤ 2 * r, ofDual (z m) ∈ Icc a b)
    (hstef : IsStefanCycle (toDual ∘ f ∘ ofDual) r z) (hle : SharkovskiiLe (2 * r + 1) n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n := by
  let g : αᵒᵈ → αᵒᵈ := toDual ∘ f ∘ ofDual
  have hz_top : z (2 * r) ∈ Icc (toDual b) (toDual a) := by
    rw [Icc_toDual]; exact hz_ab (2 * r) le_rfl
  have hz_bot : z (2 * r - 1) ∈ Icc (toDual b) (toDual a) := by
    rw [Icc_toDual]; exact hz_ab (2 * r - 1) (by omega)
  have hsub := Icc_subset_Icc hz_top.1 hz_bot.2
  have hg_cont : ContinuousOn g (Icc (z (2 * r)) (z (2 * r - 1))) := by
    refine continuous_toDual.comp_continuousOn
      (hf.comp continuous_ofDual.continuousOn fun w hw ↦ ?_)
    have hw' := hsub hw; rwa [Icc_toDual] at hw'
  obtain ⟨y, hy, hy_mp⟩ := hstef.exists_minimalPeriod_of_sharkovskiiLe hg_cont hle
  refine ⟨ofDual y, by have hy' := hsub hy; rwa [Icc_toDual] at hy', ?_⟩
  rw [← hy_mp]; refine (minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_).symm
  have hgk : ∀ m, g^[m] y = toDual (f^[m] (ofDual y)) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
  rw [IsPeriodicPt, IsFixedPt, hgk k, IsPeriodicPt, IsFixedPt]
  exact ⟨fun h ↦ toDual.injective (h.symm ▸ rfl), fun h ↦ congr_arg toDual h⟩

/-- **Odd-period Sharkovskii forcing theorem**: if $a \le b$, $f : \alpha \to \alpha$ is continuous
on $[a, b]$ with $f([a, b]) \subseteq [a, b]$, $x_0 \in [a, b]$ has odd minimal period $m \ge 3$
under $f$, and $m \preceq_S n$, then there exists $y \in [a, b]$ of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_sharkovskiiLe_of_odd {f : α → α} {a b x₀ : α} {m n : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hmp : minimalPeriod f x₀ = m) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hle : SharkovskiiLe m n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n := by
  classical
  let P : ℕ → Prop := fun p ↦ 3 ≤ p ∧ Odd p ∧ ∃ x ∈ Icc a b, minimalPeriod f x = p
  have hex : ∃ p, P p := ⟨m, hm3, hm_odd, x₀, hx₀, hmp⟩
  set p := Nat.find hex
  obtain ⟨hp3, hp_odd, x₁, hx₁, hmp₁⟩ := Nat.find_spec hex
  have hp_le_m := Nat.find_min' hex ⟨hm3, hm_odd, x₀, hx₀, hmp⟩
  have hp_min : ∀ y ∈ Icc a b, Odd (minimalPeriod f y) → 3 ≤ minimalPeriod f y →
      p ≤ minimalPeriod f y := fun y hy hodd h3 ↦ Nat.find_min' hex ⟨h3, hodd, y, hy, rfl⟩
  have hp_odd' : Odd p := hp_odd; obtain ⟨r, hr_eq⟩ := hp_odd; have hr1 : 1 ≤ r := by omega
  have hle_p : SharkovskiiLe p n :=
    sharkovskiiLe_trans
      ((PaperLib.Dynamics.sharkovskiiLe_iff_le_of_odd hp_odd' hm_odd hp3 hm3).mpr hp_le_m) hle
  have hmp₁' : minimalPeriod f x₁ = 2 * r + 1 := hr_eq ▸ hmp₁
  have hp_min' : ∀ y ∈ Icc a b, Odd (minimalPeriod f y) → 3 ≤ minimalPeriod f y →
      2 * r + 1 ≤ minimalPeriod f y := fun y hy hodd h3 ↦ hr_eq ▸ hp_min y hy hodd h3
  have hle_p' : SharkovskiiLe (2 * r + 1) n := hr_eq ▸ hle_p
  rcases exists_isStefanCycle_or_dual_of_minimal_odd_period hab hf hmaps hx₁ hr1 hmp₁' hp_min' with
    ⟨z, hz_mem, hstef⟩ | ⟨z, hz_mem, hstef⟩
  · have hsub := Icc_subset_Icc (hz_mem (2 * r) le_rfl).1 (hz_mem (2 * r - 1) (by omega)).2
    obtain ⟨y, hy, hy_mp⟩ := hstef.exists_minimalPeriod_of_sharkovskiiLe (hf.mono hsub) hle_p'
    exact ⟨y, hsub hy, hy_mp⟩
  · exact exists_minimalPeriod_of_isStefanCycle_dual hf hz_mem hstef hle_p'

private lemma iterate_two_pow_minimalPeriod_eq_oddPart {X : Type*} {f : X → X} {x₀ : X} {m : ℕ}
    (hm : 1 ≤ m) (hmp : minimalPeriod f x₀ = m) :
    minimalPeriod (f^[2 ^ dyadicValuation m]) x₀ = oddPart m := by
  have hx₀_per := minimalPeriod_pos_iff_mem_periodicPts.mp (hmp ▸ hm)
  have hdiv := (PaperLib.Dynamics.mem_periodicPts_iterate_and_minimalPeriod hx₀_per
    (Nat.pow_pos (a := 2) (n := dyadicValuation m) (by omega))).2
  have hdvd : 2 ^ dyadicValuation m ∣ m := ⟨oddPart m, (two_pow_dyadicValuation_mul_oddPart m).symm⟩
  rw [hmp, Nat.gcd_eq_right hdvd] at hdiv
  rw [hdiv]; conv_lhs => arg 1; rw [← two_pow_dyadicValuation_mul_oddPart m]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (n := dyadicValuation m) Nat.two_pos)

private lemma sharkovskiiLe_odd_two_pow_mul {q q' r : ℕ} (hq : Odd q) (hq' : Odd q')
    (hq3 : 3 ≤ q) (hq'3 : 3 ≤ q') (hr : 1 ≤ r) : SharkovskiiLe q (2 ^ r * q') := by
  rw [sharkovskiiLe_iff, sharkovskiiLt_iff]
  refine ⟨by omega, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega),
    Or.inr ⟨by omega, Nat.mul_pos (Nat.pow_pos (by omega)) (by omega), Or.inl ⟨?_, ?_, Or.inl ?_⟩⟩⟩
  · have h := oddPart_two_pow_mul_of_odd 0 hq; rw [pow_zero, one_mul] at h; rw [h]; omega
  · rw [oddPart_two_pow_mul_of_odd r hq']; omega
  · have h := dyadicValuation_two_pow_mul_of_odd 0 hq; rw [pow_zero, one_mul] at h
    rw [h, dyadicValuation_two_pow_mul_of_odd r hq']; exact hr

private lemma minimalPeriod_of_minimalPeriod_iterate_two_pow_odd {X : Type*} {f : X → X}
    {y : X} {j q' : ℕ} (hq' : Odd q') (hq'1 : 1 ≤ q')
    (hmp : minimalPeriod (f^[2 ^ j]) y = q') :
    ∃ t ≤ j, minimalPeriod f y = 2 ^ t * q' := by
  obtain ⟨N, hN_pos, hN_per⟩ := minimalPeriod_pos_iff_mem_periodicPts.mp (hmp ▸ hq'1)
  have hy_per_f : y ∈ periodicPts f := ⟨2 ^ j * N, Nat.mul_pos (Nat.pow_pos (by omega)) hN_pos,
    by rw [IsPeriodicPt, iterate_mul]; exact hN_per⟩
  let d := minimalPeriod f y; have hd_pos := minimalPeriod_pos_of_mem_periodicPts hy_per_f
  let t := dyadicValuation d; let q'' := oddPart d
  have hd_eq : d = 2 ^ t * q'' := (two_pow_dyadicValuation_mul_oddPart d).symm
  have hq''_odd := odd_oddPart hd_pos.ne'
  have hdiv := minimalPeriod_iterate_eq_div_gcd (f := f) (x := y) (n := 2 ^ j)
    (pow_ne_zero j (by omega))
  have hcop : Nat.Coprime q'' (2 ^ j) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦
      (Nat.not_even_iff_odd.mpr hq''_odd) (even_iff_two_dvd.mpr hdvd)).symm).pow_right j
  have hpow_gcd : Nat.gcd (2 ^ t) (2 ^ j) = 2 ^ min t j := Nat.dvd_antisymm
    (by rcases le_total t j with htj | hjt
        · simpa [min_eq_left htj] using Nat.gcd_dvd_left (2 ^ t) (2 ^ j)
        · simpa [min_eq_right hjt] using Nat.gcd_dvd_right (2 ^ t) (2 ^ j))
    (Nat.dvd_gcd (Nat.pow_dvd_pow 2 (min_le_left t j)) (Nat.pow_dvd_pow 2 (min_le_right t j)))
  have hquot : (2 ^ t * q'') / 2 ^ min t j = 2 ^ (t - min t j) * q'' := by
    rw [show 2 ^ t = 2 ^ min t j * 2 ^ (t - min t j) by
          rw [← pow_add, Nat.add_sub_of_le (min_le_left t j)],
      mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (n := min t j) Nat.two_pos)]
  rw [hmp, show minimalPeriod f y = d by rfl, hd_eq, mul_comm (2 ^ t) q'',
    hcop.gcd_mul_left_cancel, hpow_gcd, mul_comm q'' (2 ^ t), hquot] at hdiv
  have ht_le_j : 0 = t - min t j := by
    have h := congr_arg dyadicValuation hdiv
    rwa [show dyadicValuation q' = 0 from by simpa using dyadicValuation_two_pow_mul_of_odd 0 hq',
      dyadicValuation_two_pow_mul_of_odd _ hq''_odd] at h
  have hq''_eq : q' = q'' := by
    have h := congr_arg oddPart hdiv
    rwa [show oddPart q' = q' from by simpa using oddPart_two_pow_mul_of_odd 0 hq',
      oddPart_two_pow_mul_of_odd _ hq''_odd] at h
  exact ⟨t, by omega, by rw [show minimalPeriod f y = d by rfl, hd_eq, ← hq''_eq]⟩

private lemma cascade_two_pow_mul_odd {f : α → α} {a b y : α} {t j q q' : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hy : y ∈ Icc a b) (hmp : minimalPeriod (f^[2 ^ t]) y = q) (hq : Odd q) (hq3 : 3 ≤ q)
    (hq' : Odd q') (hq'3 : 3 ≤ q') (htj : t < j) :
    ∃ z ∈ Icc a b, minimalPeriod f z = 2 ^ j * q' := by
  have hr1 : 1 ≤ j - t := Nat.sub_pos_of_lt htj
  obtain ⟨z, hz_ab, hz_mp⟩ := exists_minimalPeriod_of_sharkovskiiLe_of_odd hab
    (continuousOn_iterate hf hmaps (2 ^ t)) (hmaps.iterate (2 ^ t)) hy hmp hq hq3
    (sharkovskiiLe_odd_two_pow_mul hq hq' hq3 hq'3 hr1)
  have hz_f := PaperLib.Dynamics.minimalPeriod_eq_of_minimalPeriod_iterate_two_pow hr1 hq' hz_mp
  exact ⟨z, hz_ab, by rwa [Nat.add_sub_cancel' htj.le] at hz_f⟩

/-- **Full Sharkovsky's theorem**: if $\alpha$ is a densely ordered conditionally complete linear
order equipped with the order topology, $a \le b$ in $\alpha$, $f : \alpha \to \alpha$ is
continuous on $[a, b]$ with $f([a, b]) \subseteq [a, b]$, $x_0 \in [a, b]$ has minimal period
$m \ge 1$ under $f$, and $n \ge 1$ satisfies $m \preceq_S n$, then there exists $y \in [a, b]$
of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn {f : α → α} {a b x₀ : α} {m n : ℕ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hmp : minimalPeriod f x₀ = m) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hle : SharkovskiiLe m n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n := by
  set j := dyadicValuation m; set q := oddPart m
  have hq_odd := odd_oddPart (by omega : m ≠ 0)
  have hm_eq : m = 2 ^ j * q := (two_pow_dyadicValuation_mul_oddPart m).symm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (oddPart_pos (by omega : m ≠ 0))) with hq1 | hq_gt1
  · have hq1' : q = 1 := hq1.symm
    have hm_pow : minimalPeriod f x₀ = 2 ^ j := by rw [hmp, hm_eq, hq1', mul_one]
    have hm_eq' : m = 2 ^ j := by rw [hm_eq, hq1', mul_one]
    exact PaperLib.Dynamics.exists_minimalPeriod_of_sharkovskiiLe_two_pow
      hf hmaps hx₀ hm_pow (hm_eq' ▸ hle)
  · have hq3 : 3 ≤ q := by rcases hq_odd with ⟨u, _⟩; omega
    set k := dyadicValuation n; set q' := oddPart n
    have hq'_odd := odd_oddPart (by omega : n ≠ 0)
    have hn_eq : n = 2 ^ k * q' := (two_pow_dyadicValuation_mul_oddPart n).symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (oddPart_pos (by omega : n ≠ 0))) with hq'1 | hq'_gt1
    · have hq'1' : q' = 1 := hq'1.symm
      rw [show n = 2 ^ k by rw [hn_eq, hq'1', mul_one]]
      rcases le_or_gt k j with hkj | hjk
      · exact PaperLib.Dynamics.exists_minimalPeriod_two_pow_of_dvd hf hmaps hx₀ (hmp ▸ hm)
          (hmp ▸ hm_eq ▸ dvd_mul_of_dvd_left (dvd_refl _) q) hkj
      · have hr1 : 1 ≤ k - j := by omega
        have hq_odd1 : 1 < oddPart q := by
          have h := oddPart_two_pow_mul_of_odd 0 hq_odd; rw [pow_zero, one_mul] at h; rwa [h]
        have hle_g : SharkovskiiLe q (2 ^ (k - j)) :=
          ⟨by omega, Nat.pow_pos (by omega),
            Or.inr (PaperLib.Dynamics.sharkovskiiLt_two_pow_of_one_lt_oddPart hq_odd1 _)⟩
        obtain ⟨y, hy_ab, hy_mp⟩ := exists_minimalPeriod_of_sharkovskiiLe_of_odd hab
          (continuousOn_iterate hf hmaps (2 ^ j)) (hmaps.iterate (2 ^ j)) hx₀
          (iterate_two_pow_minimalPeriod_eq_oddPart hm hmp) hq_odd hq3 hle_g
        have hy_f := PaperLib.Dynamics.minimalPeriod_eq_of_minimalPeriod_iterate_two_pow
          hr1 (by decide : Odd 1) (by simpa [mul_one] using hy_mp)
        exact ⟨y, hy_ab, by rwa [mul_one, show j + (k - j) = k by omega] at hy_f⟩
    · have hq'3 : 3 ≤ q' := by rcases hq'_odd with ⟨u, _⟩; omega
      have hjk_or : j < k ∨ (j = k ∧ q ≤ q') := by
        rcases hle with ⟨_, _, heq | hlt⟩
        · subst heq; exact Or.inr ⟨rfl, le_rfl⟩
        · rw [sharkovskiiLt_iff] at hlt
          rcases hlt.2.2 with ⟨_, _, hjlt | ⟨hjeq, hqlt⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩
          · exact Or.inl hjlt
          · exact Or.inr ⟨hjeq, hqlt.le⟩
          all_goals omega
      rcases hjk_or with hjk | ⟨hjk_eq, hqq'⟩
      · obtain ⟨z, hz, hz_mp⟩ := cascade_two_pow_mul_odd hab hf hmaps hx₀
          (iterate_two_pow_minimalPeriod_eq_oddPart hm hmp) hq_odd hq3 hq'_odd hq'3 hjk
        exact ⟨z, hz, hz_mp.trans hn_eq.symm⟩
      · obtain ⟨y, hy_ab, hy_mp⟩ := exists_minimalPeriod_of_sharkovskiiLe_of_odd hab
          (continuousOn_iterate hf hmaps (2 ^ j)) (hmaps.iterate (2 ^ j)) hx₀
          (iterate_two_pow_minimalPeriod_eq_oddPart hm hmp) hq_odd hq3
          ((PaperLib.Dynamics.sharkovskiiLe_iff_le_of_odd hq_odd hq'_odd hq3 hq'3).mpr hqq')
        obtain ⟨t, ht_le, hy_mp_f⟩ :=
          minimalPeriod_of_minimalPeriod_iterate_two_pow_odd hq'_odd (by omega) hy_mp
        rcases eq_or_lt_of_le ht_le with rfl | htj
        · exact ⟨y, hy_ab, by rw [hy_mp_f, hjk_eq, ← hn_eq]⟩
        · have hh_mp : minimalPeriod (f^[2 ^ t]) y = q' := by
            have h1 := iterate_two_pow_minimalPeriod_eq_oddPart
              (hy_mp_f ▸ Nat.mul_pos (Nat.pow_pos (n := t) Nat.two_pos) hq'_odd.pos) hy_mp_f
            rwa [dyadicValuation_two_pow_mul_of_odd t hq'_odd,
              oddPart_two_pow_mul_of_odd t hq'_odd] at h1
          obtain ⟨z, hz, hz_mp⟩ := cascade_two_pow_mul_odd hab hf hmaps hy_ab
            hh_mp hq'_odd hq'3 hq'_odd hq'3 htj
          exact ⟨z, hz, hz_mp.trans (by rw [hjk_eq, ← hn_eq])⟩

/-- **Full Sharkovsky's theorem on the unit interval** $[0, 1] \subseteq \mathbb{R}$: if $f :
\mathbb{R} \to \mathbb{R}$ is continuous on $[0, 1]$ with $f([0, 1]) \subseteq [0, 1]$,
$x_0 \in [0, 1]$ has minimal period $m \ge 1$ under $f$, and $n \ge 1$ satisfies $m \preceq_S n$,
then there exists $y \in [0, 1]$ of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_sharkovskiiLe_unitInterval {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {m n : ℕ} (hmp : minimalPeriod f x₀ = m)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hle : SharkovskiiLe m n) :
    ∃ y ∈ Icc (0 : ℝ) 1, minimalPeriod f y = n :=
  exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn zero_le_one hf hmaps hx₀ hmp hm hn hle

end FullSharkovskiiTheorem

section WitnessesAndSharpness

/-- Positive Sharkovskii witness on $[0, 1] \subseteq \mathbb{R}$: the tent map
$T(x) = 2 \min(x, 1 - x)$ admits the period-$3$ point $2/7 \in [0, 1]$ and hence, by full
Sharkovsky's theorem on $[0, 1]$, realizes every minimal period $n \ge 1$ in $[0, 1]$. -/
theorem exists_minimalPeriod_tentMap_unitInterval {n : ℕ} (hn : 1 ≤ n) :
    ∃ y ∈ Icc (0 : ℝ) 1, minimalPeriod (fun x : ℝ ↦ 2 * min x (1 - x)) y = n := by
  let f : ℝ → ℝ := fun x ↦ 2 * min x (1 - x)
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
  have hmaps : MapsTo f (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x hx ↦ by
    dsimp [f]; refine ⟨mul_nonneg (by norm_num) (le_min hx.1 (sub_nonneg.mpr hx.2)), ?_⟩
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hx.1]
  have hf1 : f (2 / 7) = 4 / 7 := by dsimp [f]; rw [min_eq_left (by norm_num)]; norm_num
  have hf2 : f (4 / 7) = 6 / 7 := by dsimp [f]; rw [min_eq_right (by norm_num)]; norm_num
  have hf3 : f (6 / 7) = 2 / 7 := by dsimp [f]; rw [min_eq_right (by norm_num)]; norm_num
  have hper3 : IsPeriodicPt f 3 (2 / 7) := by change f (f (f (2 / 7))) = 2 / 7; rw [hf1, hf2, hf3]
  have hnot1 : ¬ IsFixedPt f (2 / 7) := by rw [IsFixedPt, hf1]; norm_num
  have hmp3 : minimalPeriod f (2 / 7) = 3 := by
    have hdvd := hper3.minimalPeriod_dvd; have := hper3.minimalPeriod_pos (by decide)
    have := hper3.minimalPeriod_le (by decide)
    have hne1 : minimalPeriod f (2 / 7) ≠ 1 := by rwa [Ne, minimalPeriod_eq_one_iff_isFixedPt]
    have hne2 : minimalPeriod f (2 / 7) ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; omega
    omega
  exact exists_minimalPeriod_of_sharkovskiiLe_unitInterval hf hmaps
    ⟨by norm_num, by norm_num⟩ hmp3 (by decide) hn (sharkovskiiLe_of_three hn)

/-- Sharpness witness for Sharkovsky's theorem at period $4$: on $[0, 3] \subseteq \mathbb{R}$,
`Dynamics.periodFourSharpnessMap` realizes every minimal period $n$ with $4 \preceq_S n$ (namely
$\{1, 2, 4\}$) and realizes no period $m \ge 1$ with $m \prec_S 4$ (e.g. $m = 3$ or $m = 8$). -/
theorem periodFourSharpnessMap_sharpness :
    (∀ n : ℕ, SharkovskiiLe 4 n →
      ∃ y ∈ Icc (0 : ℝ) 3, minimalPeriod periodFourSharpnessMap y = n) ∧
    (∀ m : ℕ, SharkovskiiLt m 4 →
      ¬ ∃ y ∈ Icc (0 : ℝ) 3, minimalPeriod periodFourSharpnessMap y = m) := by
  have hmaps : MapsTo periodFourSharpnessMap (Icc (0 : ℝ) 3) (Icc (0 : ℝ) 3) :=
    mapsTo_iff_image_subset.mpr image_periodFourSharpnessMap_Icc_zero_three.le
  have hmp0 : minimalPeriod periodFourSharpnessMap 0 = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) ?_ ?_
    · change periodFourSharpnessMap (periodFourSharpnessMap 0) ≠ 0
      rw [periodFourSharpnessMap_zero, periodFourSharpnessMap_two]; norm_num
    · change periodFourSharpnessMap (periodFourSharpnessMap
        (periodFourSharpnessMap (periodFourSharpnessMap 0))) = 0
      rw [periodFourSharpnessMap_zero, periodFourSharpnessMap_two,
        periodFourSharpnessMap_one, periodFourSharpnessMap_three]
  refine ⟨fun n hle ↦ exists_minimalPeriod_of_sharkovskiiLe_of_continuousOn (by norm_num)
    continuous_periodFourSharpnessMap.continuousOn hmaps ⟨by norm_num, by norm_num⟩
    hmp0 (by decide) hle.2.1 hle, fun m hlt ⟨y, hy, hymp⟩ ↦ ?_⟩
  have hmem : m ∈ ({1, 2, 4} : Set ℕ) := by
    rw [← minimalPeriodSet_periodFourSharpnessMap_Icc_zero_three]; exact ⟨hlt.1, y, hy, hymp⟩
  rcases hmem with rfl | rfl | rfl
  · have hlt' : SharkovskiiLt (2 ^ 0) (2 ^ 2) := hlt
    exact sharkovskiiLt_asymm (sharkovskiiLt_two_pow_of_gt (k₁ := 2) (k₂ := 0) (by decide)) hlt'
  · have hlt' : SharkovskiiLt (2 ^ 1) (2 ^ 2) := hlt
    exact sharkovskiiLt_asymm (sharkovskiiLt_two_pow_of_gt (k₁ := 2) (k₂ := 1) (by decide)) hlt'
  · exact sharkovskiiLt_irrefl 4 hlt

/-- Generic `[Nontrivial]` sharpness witness at Sharkovsky's bottom element $1$: on any nontrivial
conditionally complete linear order $\alpha$ with a topological space structure, there exist
$a < b$ and a continuous self-map of $[a, b]$ realizing every minimal period $n$ with
$1 \preceq_S n$ (namely $\{1\}$) and no minimal period $m$ with $m \prec_S 1$. -/
theorem exists_const_sharpness_of_nontrivial (α : Type*)
    [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [Nontrivial α] :
    ∃ a b : α, a < b ∧ ∃ f : α → α, ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc a b) ∧
      (∀ n : ℕ, SharkovskiiLe 1 n → ∃ y ∈ Icc a b, minimalPeriod f y = n) ∧
      (∀ m : ℕ, SharkovskiiLt m 1 → ¬ ∃ y ∈ Icc a b, minimalPeriod f y = m) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨a, b, hab⟩ : ∃ a b : α, a < b :=
    (lt_or_gt_of_ne huv).elim (fun h ↦ ⟨u, v, h⟩) (fun h ↦ ⟨v, u, h⟩)
  let f : α → α := fun _ ↦ a
  have hmp_a : minimalPeriod f a = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr rfl
  refine ⟨a, b, hab, f, continuousOn_const, fun _ _ ↦ left_mem_Icc.mpr hab.le,
    fun n hle ↦ ⟨a, left_mem_Icc.mpr hab.le, by rw [one_sharkovskiiLe_iff.mp hle, hmp_a]⟩,
    fun m hlt ⟨y, _, hymp⟩ ↦ ?_⟩
  rcases eq_or_ne y a with rfl | hya
  · rw [hmp_a] at hymp; subst hymp; exact sharkovskiiLt_irrefl 1 hlt
  · have hnot : y ∉ periodicPts f := fun ⟨k, hk_pos, hk_per⟩ ↦ by
      rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨k', rfl⟩
      have hfk : f^[k' + 1] y = a := by
        rw [iterate_succ_apply']
      exact hya (hk_per.symm.trans hfk)
    have h0 : minimalPeriod f y = 0 := by
      by_contra hne0
      exact hnot (minimalPeriod_pos_iff_mem_periodicPts.mp (Nat.pos_of_ne_zero hne0))
    rw [h0] at hymp; subst hymp; exact hlt.1.false

/-- Negative `[Nontrivial]` / continuity-necessity witness on $[0, 1] \subseteq \mathbb{R}$:
there exists a self-map $g$ of $[0, 1]$ possessing a point of minimal period $3$ in $[0, 1]$
yet possessing no fixed point (nor any point of minimal period $2$) in $[0, 1]$, demonstrating that
continuity in Sharkovsky's theorem cannot be dropped. -/
theorem exists_discontinuous_minimalPeriod_three_and_not_one :
    ∃ g : ℝ → ℝ, MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      (∃ x₀ ∈ Icc (0 : ℝ) 1, minimalPeriod g x₀ = 3) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, minimalPeriod g y ≠ 1) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, minimalPeriod g y ≠ 2) := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 2 else if x = 1 / 2 then 1 else 0
  have hmaps : MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun x _ ↦ by
    dsimp [g]; split_ifs <;> norm_num
  have hg0 : g 0 = 1 / 2 := by simp [g]
  have hg_half : g (1 / 2) = 1 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hper0 : IsPeriodicPt g 3 0 := by change g (g (g 0)) = 0; rw [hg0, hg_half, hg1]
  have hmp0 : minimalPeriod g 0 = 3 := by
    have hdvd := hper0.minimalPeriod_dvd; have := hper0.minimalPeriod_pos (by decide)
    have := hper0.minimalPeriod_le (by decide)
    have hne1 : minimalPeriod g 0 ≠ 1 := fun h1 ↦ by
      have hf := minimalPeriod_eq_one_iff_isFixedPt.mp h1; rw [IsFixedPt, hg0] at hf; norm_num at hf
    have hne2 : minimalPeriod g 0 ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; omega
    omega
  have hg_vals : ∀ z : ℝ, g z = 1 / 2 ∨ g z = 1 ∨ g z = 0 := fun z ↦ by
    dsimp [g]; split_ifs <;> simp
  have hg2_ne : ∀ y : ℝ, g (g y) ≠ y := fun y hgp ↦ by
    rcases hg_vals y with h | h | h
    · rw [h, hg_half] at hgp; subst hgp; rw [hg1] at h; norm_num at h
    · rw [h, hg1] at hgp; subst hgp; rw [hg0] at h; norm_num at h
    · rw [h, hg0] at hgp; subst hgp; rw [hg_half] at h; norm_num at h
  refine ⟨g, hmaps, ⟨0, ⟨le_rfl, zero_le_one⟩, hmp0⟩, fun y _ hy1 ↦ ?_, fun y _ hy2 ↦ ?_⟩
  · have hf : g y = y := minimalPeriod_eq_one_iff_isFixedPt.mp hy1
    rcases hg_vals y with h | h | h <;> (rw [h] at hf; subst hf)
    · rw [hg_half] at h; norm_num at h
    · rw [hg1] at h; norm_num at h
    · rw [hg0] at h; norm_num at h
  · have hp2 : g (g y) = y := by have h := iterate_minimalPeriod (f := g) (x := y); rwa [hy2] at h
    exact hg2_ne y hp2

end WitnessesAndSharpness

end Dynamics
