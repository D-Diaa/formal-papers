module

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Basic

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Admissible Multi-Index Sequences and Truncated Kernel Bases

Over commutative rings and fields, this module develops the combinatorics of forward and backward
admissible multi-index sequences, paths, and frames, together with the linear-independence and
truncated-kernel basis theorems for canonical normalized Type I and Type II multiple orthogonal
polynomials:

1. **Forward admissible sequences, paths, and frames**
   (`PaperLib.Polynomial.IsForwardAdmissibleSeq`,
   `PaperLib.Polynomial.IsForwardPath`, `PaperLib.Polynomial.forwardFrameSet`,
   `PaperLib.Polynomial.IsForwardFrame`):
   strict pivot-coordinate progression, injectivity, path cardinality `|u| - |m|`, and
   existence of both forward paths (`PaperLib.Polynomial.exists_isForwardPath`) and forward frames
   (`PaperLib.Polynomial.exists_isForwardFrame`) whenever `m ≤ u`.
2. **Backward admissible sequences, paths, and frames**
   (`PaperLib.Polynomial.IsBackwardAdmissibleSeq`,
   `PaperLib.Polynomial.IsBackwardPath`, `PaperLib.Polynomial.backwardFrameSet`,
   `PaperLib.Polynomial.IsBackwardFrame`):
   dual multi-index descent from `m` toward `u`, bounds `m - s l.succ + Pi.single (k l) 1 ≤ m`,
   path and frame embeddings into backward admissible sequences, and existence when `u ≤ m`.
3. **Type I linear independence and truncated kernel bases**
   (`PaperLib.Polynomial.linearIndependent_normTypeI_succ_of_isForwardAdmissibleSeq`,
   `PaperLib.Polynomial.linearIndependent_normTypeI_of_isForwardAdmissibleSeq`,
   `PaperLib.Polynomial.span_range_normTypeI_succ_eq_typeIKernel`): triangular degree separation
   along pivot coordinates proves linear independence of the tail `Fin d` unconditionally on `m`
   and of the full `Fin (d + 1)` family when `m ≠ 0` (sharpness at `m = 0` witnessed by
   `PaperLib.Polynomial.not_linearIndependent_normTypeI_at_zero` and
   `PaperLib.Polynomial.not_linearIndependent_normTypeI_jacobiPineiro_zero`), and dimension
   counting spans `PaperLib.Polynomial.typeIKernel`.
4. **Type II linear independence and truncated kernel bases**
   (`PaperLib.Polynomial.linearIndependent_normTypeII_of_isBackwardAdmissibleSeq`,
   `PaperLib.Polynomial.linearIndependent_normTypeII_succ_of_isBackwardAdmissibleSeq`,
   `PaperLib.Polynomial.span_range_normTypeII_succ_eq_typeIIKernel`): orthogonal-moment
   elimination along pivot coordinates proves linear independence for all `m` (including `m = 0`)
   and spans `PaperLib.Polynomial.typeIIKernel`.

## Main declarations

* `PaperLib.Polynomial.IsForwardAdmissibleSeq`, `PaperLib.Polynomial.IsForwardPath`,
  `PaperLib.Polynomial.forwardFrameSet`,
  `PaperLib.Polynomial.IsForwardFrame`, `PaperLib.Polynomial.exists_isForwardPath`,
  `PaperLib.Polynomial.exists_isForwardFrame`.
* `PaperLib.Polynomial.IsBackwardAdmissibleSeq`, `PaperLib.Polynomial.IsBackwardPath`,
  `PaperLib.Polynomial.backwardFrameSet`, `PaperLib.Polynomial.IsBackwardFrame`,
  `PaperLib.Polynomial.exists_isBackwardPath`,
  `PaperLib.Polynomial.exists_isBackwardFrame`.
* `PaperLib.Polynomial.linearIndependent_normTypeI_succ_of_isForwardAdmissibleSeq`,
  `PaperLib.Polynomial.linearIndependent_normTypeI_of_isForwardAdmissibleSeq`,
  `PaperLib.Polynomial.not_linearIndependent_normTypeI_at_zero`,
  `PaperLib.Polynomial.not_linearIndependent_normTypeI_jacobiPineiro_zero`,
  `PaperLib.Polynomial.normTypeI_succ_mem_typeIKernel`,
  `PaperLib.Polynomial.span_range_normTypeI_succ_eq_typeIKernel`.
* `PaperLib.Polynomial.linearIndependent_normTypeII_of_isBackwardAdmissibleSeq`,
  `PaperLib.Polynomial.linearIndependent_normTypeII_succ_of_isBackwardAdmissibleSeq`,
  `PaperLib.Polynomial.normTypeII_succ_mem_typeIIKernel`,
  `PaperLib.Polynomial.span_range_normTypeII_succ_eq_typeIIKernel`.
-/

public section

noncomputable section

open Polynomial
namespace PaperLib.Polynomial

/-! ### 1. Forward Admissible Sequences, Paths, and Frames -/

section Forward
variable {r d : ℕ}

/-- A multi-index increment sequence `s : Fin (d + 1) → Fin r → ℕ` is *forward admissible* from
`m` to `u` if `s 0 = 0`, `m + s i ≤ u` for all `i`, and at each step `l : Fin d` there is a pivot
coordinate `k l` strictly advancing past all earlier steps `i ≤ l`. -/
def IsForwardAdmissibleSeq (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ (∀ i : Fin (d + 1), m + s i ≤ u) ∧
    ∃ k : Fin d → Fin r,
      ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)

theorem isForwardAdmissibleSeq_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsForwardAdmissibleSeq m u s =
      (s 0 = 0 ∧ (∀ i : Fin (d + 1), m + s i ≤ u) ∧
        ∃ k : Fin d → Fin r,
          ∀ (i : Fin (d + 1)) (l : Fin d),
            (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) := by rfl

theorem isForwardAdmissibleSeq_iff {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} :
    IsForwardAdmissibleSeq m u s ↔
      s 0 = 0 ∧ (∀ i : Fin (d + 1), m + s i ≤ u) ∧
        ∃ k : Fin d → Fin r,
          ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l) :=
  Iff.rfl

theorem IsForwardAdmissibleSeq.zero_apply {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) : s 0 = 0 := hs.1

theorem IsForwardAdmissibleSeq.add_le {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (i : Fin (d + 1)) : m + s i ≤ u := hs.2.1 i

theorem IsForwardAdmissibleSeq.le_bound {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) : m ≤ u := by
  simpa [hs.zero_apply] using hs.add_le 0

theorem IsForwardAdmissibleSeq.le_sub {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (i : Fin (d + 1)) : s i ≤ u - m := fun j ↦ by
  have h := hs.add_le i j
  change m j + s i j ≤ u j at h
  change s i j ≤ u j - m j
  omega

theorem IsForwardAdmissibleSeq.exists_step {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) :
    ∃ k : Fin d → Fin r,
      ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l) := hs.2.2

theorem IsForwardAdmissibleSeq.injective {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) : Function.Injective s := by
  obtain ⟨k, hk⟩ := hs.exists_step
  have hlt : ∀ {i j : Fin (d + 1)}, i < j → s i ≠ s j := fun {i j} hij hEq ↦ by
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hj0 : (j : ℕ) ≠ 0 := by omega
    let l : Fin d := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
    have hl : l.succ = j := Fin.ext (by simp [l]; omega)
    have hil : (i : ℕ) ≤ (l : ℕ) := by dsimp [l]; omega
    have hstep := hk i l hil
    rw [hl, hEq] at hstep
    exact lt_irrefl _ hstep
  intro i j hEq
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hlt hij hEq).elim
  · rfl
  · exact (hlt hij hEq.symm).elim

theorem IsForwardAdmissibleSeq.succ_ne_zero {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (l : Fin d) : s l.succ ≠ 0 := by
  obtain ⟨k, hk⟩ := hs.exists_step
  have hstep := hk 0 l (Nat.zero_le _)
  rw [hs.zero_apply] at hstep
  intro h0
  rw [h0] at hstep
  exact lt_irrefl 0 hstep

theorem IsForwardAdmissibleSeq.add_succ_ne_zero {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (l : Fin d) : m + s l.succ ≠ 0 := by
  obtain ⟨k, hk⟩ := hs.exists_step
  have hstep := hk 0 l (Nat.zero_le _)
  rw [hs.zero_apply] at hstep
  intro h0
  have hk0 := congrFun h0 (k l)
  simp only [Pi.add_apply, Pi.zero_apply] at hk0
  omega

theorem IsForwardAdmissibleSeq.sum_succ_pos {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (l : Fin d) : 0 < ∑ j : Fin r, s l.succ j := by
  obtain ⟨k, hk⟩ := hs.exists_step
  have hstep := hk 0 l (Nat.zero_le _)
  rw [hs.zero_apply] at hstep
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k l, Finset.mem_univ _, hstep⟩

/-- A *forward path* from `m` to `u` starts at `0`, increases by one coordinate unit step
`Pi.single (k l) 1` at each stage `l : Fin d`, and terminates at `m + s (Fin.last d) = u`. -/
def IsForwardPath (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ m + s (Fin.last d) = u ∧
    ∃ k : Fin d → Fin r, ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1

theorem isForwardPath_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsForwardPath m u s =
      (s 0 = 0 ∧ m + s (Fin.last d) = u ∧
        ∃ k : Fin d → Fin r,
          ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1) := by rfl

theorem isForwardPath_iff {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} :
    IsForwardPath m u s ↔
      s 0 = 0 ∧ m + s (Fin.last d) = u ∧
        ∃ k : Fin d → Fin r, ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1 :=
  Iff.rfl

theorem IsForwardPath.zero_apply {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : s 0 = 0 := hs.1

theorem IsForwardPath.add_last_eq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : m + s (Fin.last d) = u := hs.2.1

theorem IsForwardPath.le {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : m ≤ u := by
  intro j
  have h : m j + s (Fin.last d) j = u j := congrFun hs.add_last_eq j
  change m j ≤ u j
  omega

theorem IsForwardPath.monotone {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : Monotone s := by
  obtain ⟨k, hk⟩ := hs.2.2
  have hstep : ∀ l : Fin d, s l.castSucc ≤ s l.succ := fun l ↦ by
    rw [hk l]; exact fun j ↦ Nat.le_add_right _ _
  have hnat : ∀ (a b : ℕ) (ha : a < d + 1) (hb : b < d + 1), a ≤ b →
      s ⟨a, ha⟩ ≤ s ⟨b, hb⟩ := by
    intro a b ha hb hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      have hmid : a + t < d + 1 := by omega
      have hlt : a + t < d := by omega
      let l : Fin d := ⟨a + t, hlt⟩
      have hl1 : l.castSucc = ⟨a + t, hmid⟩ := rfl
      have hl2 : l.succ = ⟨a + (t + 1), hb⟩ := Fin.ext (by simp [l]; omega)
      exact (ih hmid (Nat.le_add_right a t)).trans (by simpa [hl1, hl2] using hstep l)
  intro i j hij
  exact hnat i.1 j.1 i.isLt j.isLt hij

theorem IsForwardPath.sum_apply {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) (i : Fin (d + 1)) : ∑ j : Fin r, s i j = i := by
  obtain ⟨k, hk⟩ := hs.2.2
  have hnat : ∀ (n : ℕ) (hn : n < d + 1), ∑ j : Fin r, s ⟨n, hn⟩ j = n := by
    intro n hn
    induction n with
    | zero =>
      change ∑ j : Fin r, s 0 j = 0
      simp [hs.zero_apply]
    | succ n ih =>
      let l : Fin d := ⟨n, by omega⟩
      have hl1 : l.castSucc = ⟨n, by omega⟩ := rfl
      have hl2 : l.succ = ⟨n + 1, hn⟩ := rfl
      rw [← hl2, hk l, hl1]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]
      rw [ih (by omega)]
  exact hnat i.1 i.isLt

theorem IsForwardPath.card_eq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : d = ∑ j : Fin r, u j - ∑ j : Fin r, m j := by
  have hsum : ∑ j : Fin r, (m + s (Fin.last d)) j = ∑ j : Fin r, u j :=
    congrArg (fun v : Fin r → ℕ ↦ ∑ j : Fin r, v j) hs.add_last_eq
  simp only [Pi.add_apply, Finset.sum_add_distrib, hs.sum_apply (Fin.last d), Fin.val_last] at hsum
  omega

theorem IsForwardPath.isForwardAdmissibleSeq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardPath m u s) : IsForwardAdmissibleSeq m u s := by
  refine ⟨hs.zero_apply, fun i j ↦ ?_, ?_⟩
  · have hle : s i j ≤ s (Fin.last d) j := hs.monotone (Fin.le_last i) j
    have hlast : m j + s (Fin.last d) j = u j := congrFun hs.add_last_eq j
    change m j + s i j ≤ u j
    omega
  · obtain ⟨k, hk⟩ := hs.2.2
    refine ⟨k, fun i l hil ↦ ?_⟩
    have h1 : s i (k l) ≤ s l.castSucc (k l) := hs.monotone (Fin.le_iff_val_le_val.mpr hil) (k l)
    have h2 : s l.succ (k l) = s l.castSucc (k l) + 1 := by
      rw [hk l, Pi.add_apply, Pi.single_eq_same]
    omega

/-- The set of coordinate-axis increments from `m` up to `u`: `0` together with `t • e_k` for
`1 ≤ t ≤ u k - m k`. -/
def forwardFrameSet (m u : Fin r → ℕ) : Set (Fin r → ℕ) :=
  { v | v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ u k - m k ∧ v = t • Pi.single k 1 }

theorem forwardFrameSet_def (m u : Fin r → ℕ) :
    forwardFrameSet m u =
      { v | v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ u k - m k ∧ v = t • Pi.single k 1 } := by
  rfl

theorem mem_forwardFrameSet {m u v : Fin r → ℕ} :
    v ∈ forwardFrameSet m u ↔
      v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ u k - m k ∧ v = t • Pi.single k 1 :=
  Iff.rfl

/-- A *forward frame* from `m` to `u` enumerates `forwardFrameSet m u` bijectively starting at
`s 0 = 0` in nondecreasing total-degree order. -/
def IsForwardFrame (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ Set.BijOn s Set.univ (forwardFrameSet m u) ∧
    Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j)

theorem isForwardFrame_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsForwardFrame m u s =
      (s 0 = 0 ∧ Set.BijOn s Set.univ (forwardFrameSet m u) ∧
        Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j)) := by rfl

theorem isForwardFrame_iff {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} :
    IsForwardFrame m u s ↔
      s 0 = 0 ∧ Set.BijOn s Set.univ (forwardFrameSet m u) ∧
        Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j) := Iff.rfl

private lemma frame_step_of_bijOn_mono {r d : ℕ} {b : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs0 : s 0 = 0)
    (hmem : ∀ i : Fin (d + 1),
      s i = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ b k ∧ s i = t • Pi.single k 1)
    (hinj : Function.Injective s)
    (hmono : Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j)) :
    (∀ i : Fin (d + 1), s i ≤ b) ∧
      ∃ k : Fin d → Fin r,
        ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l) := by
  have hle : ∀ i : Fin (d + 1), s i ≤ b := fun i j ↦ by
    rcases hmem i with h0 | ⟨k, t, _, htb, hEq⟩
    · simp [h0]
    · rw [hEq, Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simp [htb]
      · simp [Pi.single_eq_of_ne hjk]
  have hne0 : ∀ l : Fin d, s l.succ ≠ 0 := fun l h0 ↦ by
    have h := hinj (h0.trans hs0.symm)
    have hval := congrArg Fin.val h
    simp at hval
  have hrep : ∀ l : Fin d, ∃ k : Fin r, ∃ t : ℕ, 1 ≤ t ∧ t ≤ b k ∧ s l.succ = t • Pi.single k 1 :=
    fun l ↦ (hmem l.succ).resolve_left (hne0 l)
  choose k t ht1 _ hsk using hrep
  refine ⟨hle, k, fun i l hil ↦ ?_⟩
  have hil' : i ≤ l.succ := Fin.le_iff_val_le_val.mpr (Nat.le_succ_of_le hil)
  have hine : i ≠ l.succ := fun hEq ↦ by
    have hval := congrArg Fin.val hEq
    simp only [Fin.val_succ] at hval
    omega
  have hsum_succ : ∑ j : Fin r, s l.succ j = t l := by
    rw [hsk l]
    simp [← Finset.mul_sum]
  rcases hmem i with h0 | ⟨k', t', ht'1, _, hsi⟩
  · rw [h0, hsk l]
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    exact ht1 l
  · by_cases hkk : k' = k l
    · subst hkk
      have hsm := hmono hil'
      dsimp only at hsm
      have hsum_i : ∑ j : Fin r, s i j = t' := by
        rw [hsi]
        simp [← Finset.mul_sum]
      rw [hsum_i, hsum_succ] at hsm
      have htne : t' ≠ t l := fun hteq ↦ hine (hinj (by rw [hsi, hsk l, hteq]))
      have hlt : t' < t l := lt_of_le_of_ne hsm htne
      rw [hsi, hsk l]
      simpa using hlt
    · rw [hsi, hsk l]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hkk), mul_zero,
        Pi.single_eq_same, mul_one]
      exact ht1 l

theorem IsForwardFrame.isForwardAdmissibleSeq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hmu : m ≤ u) (hs : IsForwardFrame m u s) : IsForwardAdmissibleSeq m u s := by
  have hmem : ∀ i : Fin (d + 1),
      s i = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ u k - m k ∧ s i = t • Pi.single k 1 :=
    fun i ↦ hs.2.1.mapsTo (Set.mem_univ i)
  have hinj : Function.Injective s := fun _ _ h ↦
    hs.2.1.injOn (Set.mem_univ _) (Set.mem_univ _) h
  obtain ⟨hle, hstep⟩ := frame_step_of_bijOn_mono hs.1 hmem hinj hs.2.2
  refine ⟨hs.1, fun i j ↦ ?_, hstep⟩
  have hij : s i j ≤ u j - m j := hle i j
  have hm : m j ≤ u j := hmu j
  change m j + s i j ≤ u j
  omega

/-- Existence of a forward path from `m` to `u` of length `d = ∑ j, u j - ∑ j, m j` whenever
`m ≤ u`. -/
theorem exists_isForwardPath {m u : Fin r → ℕ} (hmu : m ≤ u)
    (hd : d = ∑ j : Fin r, u j - ∑ j : Fin r, m j) :
    ∃ s : Fin (d + 1) → Fin r → ℕ, IsForwardPath m u s := by
  have hsum : ∑ j : Fin r, (u j - m j) = d := by
    have hadd : ∑ j : Fin r, (u j - m j) + ∑ j : Fin r, m j = ∑ j : Fin r, u j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hmu j)
    omega
  let e : (j : Fin r) × Fin (u j - m j) ≃ Fin d :=
    (finSigmaFinEquiv (n := u - m)).trans (finCongr hsum)
  let k : Fin d → Fin r := fun l ↦ (e.symm l).1
  let s : Fin (d + 1) → Fin r → ℕ :=
    fun i j ↦ ∑ l : Fin d, if (l : ℕ) < (i : ℕ) ∧ k l = j then 1 else 0
  refine ⟨s, ?_, ?_, k, ?_⟩
  · ext j; simp [s]
  · ext j
    simp only [Pi.add_apply, s, Fin.val_last]
    have hlast : (∑ l : Fin d, if (l : ℕ) < d ∧ k l = j then 1 else 0) =
        ∑ l : Fin d, if k l = j then 1 else 0 :=
      Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]
    rw [hlast]
    have hcomp : (∑ l : Fin d, if k l = j then 1 else 0) =
        ∑ x : (a : Fin r) × Fin (u a - m a), if x.1 = j then 1 else 0 := by
      rw [← e.sum_comp (fun l ↦ if k l = j then 1 else 0)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [k]
    rw [hcomp, Fintype.sum_sigma]
    have hinner : (∑ a : Fin r, ∑ _p : Fin (u a - m a), if a = j then (1 : ℕ) else 0) =
        ∑ a : Fin r, if a = j then u a - m a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases haj : a = j <;> simp [haj]
    rw [hinner, Finset.sum_ite_eq' Finset.univ j (fun a ↦ u a - m a)]
    simpa using Nat.add_sub_of_le (hmu j)
  · intro l₀
    ext j
    simp only [s, Pi.add_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
    have h0 : (if (l₀ : ℕ) < (l₀.castSucc : ℕ) ∧ k l₀ = j then 1 else 0) = 0 := by
      simp
    have h1 : (if (l₀ : ℕ) < (l₀.succ : ℕ) ∧ k l₀ = j then 1 else 0) =
        (Pi.single (k l₀) 1 : Fin r → ℕ) j := by
      by_cases hkj : k l₀ = j
      · subst hkj; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hkj h.2).elim), Pi.single_eq_of_ne (Ne.symm hkj)]
    have hrest : (∑ l ∈ Finset.univ.erase l₀, if (l : ℕ) < (l₀.succ : ℕ) ∧ k l = j then 1 else 0) =
        ∑ l ∈ Finset.univ.erase l₀, if (l : ℕ) < (l₀.castSucc : ℕ) ∧ k l = j then 1 else 0 := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hne : (l : ℕ) ≠ (l₀ : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hl).1
      have hlt : ((l : ℕ) < (l₀.succ : ℕ)) ↔ ((l : ℕ) < (l₀.castSucc : ℕ)) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      exact if_congr (and_congr_left' hlt) rfl rfl
    rw [h0, h1, hrest]; omega

private lemma exists_frame_of_bound {r d : ℕ} (b : Fin r → ℕ) (hd : ∑ j : Fin r, b j = d) :
    ∃ s : Fin (d + 1) → Fin r → ℕ,
      s 0 = 0 ∧
        Set.BijOn s Set.univ
          { v | v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ b k ∧ v = t • Pi.single k 1 } ∧
        Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j) := by
  let Idx := Option ((k : Fin r) × Fin (b k))
  let key : Idx → Lex (ℕ × ℕ) := fun x ↦ match x with
    | none => toLex (0, 0)
    | some ⟨k, t⟩ => toLex ((t : ℕ) + 1, (k : ℕ))
  let toVec : Idx → Fin r → ℕ := fun x ↦ match x with
    | none => 0
    | some ⟨k, t⟩ => ((t : ℕ) + 1) • Pi.single k 1
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some p => simp [key] at hxy
    | some p =>
      cases y with
      | none => simp [key] at hxy
      | some q =>
        simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at hxy
        have hk : p.1 = q.1 := Fin.ext hxy.2
        have ht : p.2 ≍ q.2 := (Fin.heq_ext_iff (congrArg b hk)).mpr (by omega)
        exact congrArg some (Sigma.ext hk ht)
  have htoVec_inj : Function.Injective toVec := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some q =>
        have hq := congrFun hxy q.1
        simp [toVec] at hq
    | some p =>
      cases y with
      | none =>
        have hp := congrFun hxy p.1
        simp [toVec] at hp
      | some q =>
        have hp := congrFun hxy p.1
        simp only [toVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hp
        have hpk : p.1 = q.1 := by
          by_contra hne
          rw [Pi.single_eq_of_ne hne, mul_zero] at hp
          omega
        have h1 : (Pi.single q.1 (1 : ℕ) : Fin r → ℕ) p.1 = 1 := by
          rw [hpk, Pi.single_eq_same]
        have hpt : (p.2 : ℕ) = (q.2 : ℕ) := by
          rw [h1, mul_one] at hp
          omega
        exact congrArg some (Sigma.ext hpk ((Fin.heq_ext_iff (congrArg b hpk)).mpr hpt))
  let K : Finset (Lex (ℕ × ℕ)) := Finset.univ.image key
  have hcard : K.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_sigma]
    simp_rw [Fintype.card_fin, hd]
  let e : Fin (d + 1) ≃o K := K.orderIsoOfFin hcard
  let decode : Lex (ℕ × ℕ) → Fin r → ℕ := fun p ↦
    if (ofLex p).1 = 0 then 0
    else if hk : (ofLex p).2 < r then (ofLex p).1 • Pi.single ⟨(ofLex p).2, hk⟩ 1 else 0
  have hdecode : ∀ x : Idx, decode (key x) = toVec x := fun x ↦ by
    cases x with
    | none => simp [decode, key, toVec]
    | some p => simp [decode, key, toVec, p.1.isLt]
  have hsum_decode : ∀ x : Idx, ∑ j : Fin r, decode (key x) j = (ofLex (key x)).1 := fun x ↦ by
    rw [hdecode x]
    cases x with
    | none => simp [toVec, key]
    | some p => simp [toVec, key, ← Finset.mul_sum]
  let s : Fin (d + 1) → Fin r → ℕ := fun i ↦ decode (e i).1
  have hs0_key : (e 0).1 = toLex (0, 0) := by
    have hmem : toLex (0, 0) ∈ K := Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩
    have hle : e 0 ≤ e (e.symm ⟨toLex (0, 0), hmem⟩) := e.monotone (Fin.zero_le _)
    rw [e.apply_symm_apply] at hle
    change (e 0).1 ≤ toLex (0, 0) at hle
    refine le_antisymm hle ?_
    rw [Prod.Lex.le_iff]
    rcases Nat.eq_zero_or_pos (ofLex (e 0).1).1 with h0 | hpos
    · exact Or.inr ⟨h0.symm, Nat.zero_le _⟩
    · exact Or.inl hpos
  refine ⟨s, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [s, hs0_key, decode]
  · intro i _
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e i).2
    change s i = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ b k ∧ s i = t • Pi.single k 1
    rw [show s i = toVec x by simp [s, ← hx, hdecode]]
    cases x with
    | none => exact Or.inl rfl
    | some p =>
      exact Or.inr ⟨p.1, (p.2 : ℕ) + 1, Nat.succ_pos _, p.2.isLt, rfl⟩
  · intro i _ j _ hij
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e i).2
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (e j).2
    have hvec : toVec x = toVec y := by
      simpa [s, ← hx, ← hy, hdecode] using hij
    have hxy : x = y := htoVec_inj hvec
    have heij : e i = e j := Subtype.ext (by rw [← hx, ← hy, hxy])
    exact e.injective heij
  · intro v hv
    rcases hv with rfl | ⟨k, t, ht1, htb, rfl⟩
    · have hmem : key none ∈ K := Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩
      refine ⟨e.symm ⟨key none, hmem⟩, Set.mem_univ _, ?_⟩
      simp [s, hdecode, toVec]
    · have hmem : key (some ⟨k, ⟨t - 1, by omega⟩⟩) ∈ K :=
        Finset.mem_image.mpr ⟨some ⟨k, ⟨t - 1, by omega⟩⟩, Finset.mem_univ _, rfl⟩
      refine ⟨e.symm ⟨key (some ⟨k, ⟨t - 1, by omega⟩⟩), hmem⟩, Set.mem_univ _, ?_⟩
      have ht : t - 1 + 1 = t := by omega
      simp only [s, OrderIso.apply_symm_apply, hdecode, toVec, ht]
  · intro i j hij
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e i).2
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (e j).2
    have hle : (e i).1 ≤ (e j).1 := e.monotone hij
    have hfst : (ofLex (e i).1).1 ≤ (ofLex (e j).1).1 := by
      rcases Prod.Lex.le_iff.mp hle with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hsi : ∑ l : Fin r, s i l = (ofLex (e i).1).1 := by
      rw [show s i = decode (key x) by simp [s, hx], hsum_decode x, hx]
    have hsj : ∑ l : Fin r, s j l = (ofLex (e j).1).1 := by
      rw [show s j = decode (key y) by simp [s, hy], hsum_decode y, hy]
    change ∑ l : Fin r, s i l ≤ ∑ l : Fin r, s j l
    rw [hsi, hsj]
    exact hfst

/-- Existence of a forward frame from `m` to `u` of length `d = ∑ j, u j - ∑ j, m j` whenever
`m ≤ u`. -/
theorem exists_isForwardFrame {m u : Fin r → ℕ} (hmu : m ≤ u)
    (hd : d = ∑ j : Fin r, u j - ∑ j : Fin r, m j) :
    ∃ s : Fin (d + 1) → Fin r → ℕ, IsForwardFrame m u s := by
  have hsum : ∑ j : Fin r, (u j - m j) = d := by
    have hadd : ∑ j : Fin r, (u j - m j) + ∑ j : Fin r, m j = ∑ j : Fin r, u j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hmu j)
    omega
  exact exists_frame_of_bound (fun j ↦ u j - m j) hsum

end Forward

/-! ### 2. Backward Admissible Sequences, Paths, and Frames -/

section Backward
variable {r d : ℕ}

/-- A multi-index decrement sequence `s : Fin (d + 1) → Fin r → ℕ` is *backward admissible* from
`m` to `u` if `s 0 = 0`, `s i ≤ m - u` for all `i`, and at each step `l : Fin d` there is a pivot
coordinate `k l` strictly advancing past all earlier steps `i ≤ l`. -/
def IsBackwardAdmissibleSeq (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ (∀ i : Fin (d + 1), s i ≤ m - u) ∧
    ∃ k : Fin d → Fin r,
      ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)

theorem isBackwardAdmissibleSeq_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsBackwardAdmissibleSeq m u s =
      (s 0 = 0 ∧ (∀ i : Fin (d + 1), s i ≤ m - u) ∧
        ∃ k : Fin d → Fin r,
          ∀ (i : Fin (d + 1)) (l : Fin d),
            (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) := by rfl

theorem isBackwardAdmissibleSeq_iff {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} :
    IsBackwardAdmissibleSeq m u s ↔
      s 0 = 0 ∧ (∀ i : Fin (d + 1), s i ≤ m - u) ∧
        ∃ k : Fin d → Fin r,
          ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l) :=
  Iff.rfl

theorem isBackwardAdmissibleSeq_iff_isForwardAdmissibleSeq {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} (hum : u ≤ m) :
    IsBackwardAdmissibleSeq m u s ↔ IsForwardAdmissibleSeq u m s := by
  simp only [isBackwardAdmissibleSeq_iff, isForwardAdmissibleSeq_iff]
  refine ⟨fun ⟨h0, hle, hk⟩ ↦ ⟨h0, fun i j ↦ ?_, hk⟩,
    fun ⟨h0, hle, hk⟩ ↦ ⟨h0, fun i j ↦ ?_, hk⟩⟩
  · have h1 : s i j ≤ m j - u j := hle i j
    have h2 : u j ≤ m j := hum j
    change u j + s i j ≤ m j
    omega
  · have h1 : u j + s i j ≤ m j := hle i j
    change s i j ≤ m j - u j
    omega

theorem IsBackwardAdmissibleSeq.zero_apply {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) : s 0 = 0 := hs.1

theorem IsBackwardAdmissibleSeq.le_sub {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) (i : Fin (d + 1)) : s i ≤ m - u := hs.2.1 i

theorem IsBackwardAdmissibleSeq.le {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) (i : Fin (d + 1)) : s i ≤ m := fun j ↦ by
  have h1 : s i j ≤ m j - u j := hs.le_sub i j
  change s i j ≤ m j
  omega

theorem IsBackwardAdmissibleSeq.le_sub_of_le {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hum : u ≤ m) (hs : IsBackwardAdmissibleSeq m u s) (i : Fin (d + 1)) : u ≤ m - s i :=
  fun j ↦ by
    have h1 : s i j ≤ m j - u j := hs.le_sub i j
    have h2 : u j ≤ m j := hum j
    change u j ≤ m j - s i j
    omega

theorem IsBackwardAdmissibleSeq.exists_step {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) :
    ∃ k : Fin d → Fin r,
      ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l) := hs.2.2

theorem IsBackwardAdmissibleSeq.injective {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) : Function.Injective s :=
  IsForwardAdmissibleSeq.injective ⟨hs.1, fun i j ↦ by
    have h1 : s i j ≤ m j - u j := hs.le_sub i j
    change 0 + s i j ≤ m j - u j
    omega, hs.2.2⟩

theorem IsBackwardAdmissibleSeq.sub_add_single_le {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s) {k : Fin d → Fin r}
    (hk : ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l))
    (l : Fin d) : m - s l.succ + Pi.single (k l) 1 ≤ m := by
  have hpos : 0 < s l.succ (k l) := by
    have h := hk 0 l (Nat.zero_le _)
    rw [hs.zero_apply] at h
    exact h
  have hle : s l.succ (k l) ≤ m (k l) := hs.le l.succ (k l)
  intro j
  by_cases hj : j = k l
  · subst hj; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
  · simp [Pi.single_eq_of_ne hj]

theorem IsBackwardAdmissibleSeq.sum_sub_succ_lt {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s) (l : Fin d) :
    ∑ j : Fin r, (m - s l.succ) j < ∑ j : Fin r, m j := by
  obtain ⟨k, hk⟩ := hs.exists_step
  have hpos : 0 < s l.succ (k l) := by
    have h := hk 0 l (Nat.zero_le _)
    rw [hs.zero_apply] at h
    exact h
  have hle : s l.succ (k l) ≤ m (k l) := hs.le l.succ (k l)
  exact Finset.sum_lt_sum (fun j _ ↦ Nat.sub_le _ _)
    ⟨k l, Finset.mem_univ _, by change m (k l) - s l.succ (k l) < m (k l); omega⟩

/-- A *backward path* from `m` to `u` starts at `0`, increases by one coordinate unit step
`Pi.single (k l) 1` at each stage `l : Fin d`, and terminates at `s (Fin.last d) = m - u`. -/
def IsBackwardPath (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ s (Fin.last d) = m - u ∧
    ∃ k : Fin d → Fin r, ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1

theorem isBackwardPath_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsBackwardPath m u s =
      (s 0 = 0 ∧ s (Fin.last d) = m - u ∧
        ∃ k : Fin d → Fin r,
          ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1) := by rfl

theorem isBackwardPath_iff {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} :
    IsBackwardPath m u s ↔
      s 0 = 0 ∧ s (Fin.last d) = m - u ∧
        ∃ k : Fin d → Fin r, ∀ l : Fin d, s l.succ = s l.castSucc + Pi.single (k l) 1 :=
  Iff.rfl

theorem isBackwardPath_iff_isForwardPath {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hum : u ≤ m) : IsBackwardPath m u s ↔ IsForwardPath u m s := by
  simp only [isBackwardPath_iff, isForwardPath_iff]
  refine ⟨fun ⟨h0, hlast, hk⟩ ↦ ⟨h0, ?_, hk⟩, fun ⟨h0, hlast, hk⟩ ↦ ⟨h0, ?_, hk⟩⟩
  · ext j; have := congrFun hlast j; have := hum j; simp only [Pi.add_apply, Pi.sub_apply] at *;
    omega
  · ext j; have := congrFun hlast j; simp only [Pi.add_apply, Pi.sub_apply] at *; omega

theorem IsBackwardPath.sub_last_eq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hum : u ≤ m) (hs : IsBackwardPath m u s) : m - s (Fin.last d) = u := by
  ext j
  have := congrFun hs.2.1 j
  have := hum j
  simp only [Pi.sub_apply] at *
  omega

theorem IsBackwardPath.isBackwardAdmissibleSeq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardPath m u s) : IsBackwardAdmissibleSeq m u s := by
  have hfp : IsForwardPath 0 (m - u) s :=
    ⟨hs.1, by simpa [zero_add] using hs.2.1, hs.2.2⟩
  have hadm := hfp.isForwardAdmissibleSeq
  exact ⟨hadm.1, fun i ↦ by simpa [zero_add] using hadm.2.1 i, hadm.2.2⟩

theorem IsBackwardPath.card_eq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hum : u ≤ m) (hs : IsBackwardPath m u s) : d = ∑ j : Fin r, m j - ∑ j : Fin r, u j :=
  ((isBackwardPath_iff_isForwardPath hum).mp hs).card_eq

/-- The set of coordinate-axis decrements from `m` toward `u`: `0` together with `t • e_k` for
`1 ≤ t ≤ m k - u k`. -/
def backwardFrameSet (m u : Fin r → ℕ) : Set (Fin r → ℕ) :=
  { v | v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ m k - u k ∧ v = t • Pi.single k 1 }

theorem backwardFrameSet_def (m u : Fin r → ℕ) :
    backwardFrameSet m u =
      { v | v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ m k - u k ∧ v = t • Pi.single k 1 } := by
  rfl

theorem mem_backwardFrameSet {m u v : Fin r → ℕ} :
    v ∈ backwardFrameSet m u ↔
      v = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ m k - u k ∧ v = t • Pi.single k 1 :=
  Iff.rfl

theorem backwardFrameSet_eq_forwardFrameSet (m u : Fin r → ℕ) :
    backwardFrameSet m u = forwardFrameSet u m := by
  rw [backwardFrameSet_def, forwardFrameSet_def]

/-- A *backward frame* from `m` to `u` enumerates `backwardFrameSet m u` bijectively starting at
`s 0 = 0` in nondecreasing total-degree order. -/
def IsBackwardFrame (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) : Prop :=
  s 0 = 0 ∧ Set.BijOn s Set.univ (backwardFrameSet m u) ∧
    Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j)

theorem isBackwardFrame_def (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsBackwardFrame m u s =
      (s 0 = 0 ∧ Set.BijOn s Set.univ (backwardFrameSet m u) ∧
        Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j)) := by rfl

theorem isBackwardFrame_iff {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} :
    IsBackwardFrame m u s ↔
      s 0 = 0 ∧ Set.BijOn s Set.univ (backwardFrameSet m u) ∧
        Monotone (fun i : Fin (d + 1) ↦ ∑ j : Fin r, s i j) := Iff.rfl

theorem isBackwardFrame_eq_isForwardFrame (m u : Fin r → ℕ) (s : Fin (d + 1) → Fin r → ℕ) :
    IsBackwardFrame m u s = IsForwardFrame u m s := by
  rw [isBackwardFrame_def, isForwardFrame_def, backwardFrameSet_eq_forwardFrameSet]

theorem IsBackwardFrame.isBackwardAdmissibleSeq {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardFrame m u s) : IsBackwardAdmissibleSeq m u s := by
  have hmem : ∀ i : Fin (d + 1),
      s i = 0 ∨ ∃ (k : Fin r) (t : ℕ), 1 ≤ t ∧ t ≤ m k - u k ∧ s i = t • Pi.single k 1 :=
    fun i ↦ hs.2.1.mapsTo (Set.mem_univ i)
  have hinj : Function.Injective s := fun _ _ h ↦
    hs.2.1.injOn (Set.mem_univ _) (Set.mem_univ _) h
  obtain ⟨hle, hstep⟩ := frame_step_of_bijOn_mono hs.1 hmem hinj hs.2.2
  exact ⟨hs.1, hle, hstep⟩

/-- Existence of a backward path from `m` to `u` of length `d = ∑ j, m j - ∑ j, u j` whenever
`u ≤ m`. -/
theorem exists_isBackwardPath {m u : Fin r → ℕ} (hum : u ≤ m)
    (hd : d = ∑ j : Fin r, m j - ∑ j : Fin r, u j) :
    ∃ s : Fin (d + 1) → Fin r → ℕ, IsBackwardPath m u s := by
  obtain ⟨s, hs⟩ := exists_isForwardPath hum hd
  exact ⟨s, (isBackwardPath_iff_isForwardPath hum).mpr hs⟩

/-- Existence of a backward frame from `m` to `u` of length `d = ∑ j, m j - ∑ j, u j` whenever
`u ≤ m`. -/
theorem exists_isBackwardFrame {m u : Fin r → ℕ} (hum : u ≤ m)
    (hd : d = ∑ j : Fin r, m j - ∑ j : Fin r, u j) :
    ∃ s : Fin (d + 1) → Fin r → ℕ, IsBackwardFrame m u s := by
  simpa only [isBackwardFrame_eq_isForwardFrame] using exists_isForwardFrame hum hd

end Backward

/-! ### 3. Type I Linear Independence and Truncated Kernel Bases -/

section TypeIBasis
variable {r d : ℕ} {K : Type*} [Field K]

private lemma coeff_normTypeI_lt_eq_zero (μ : Fin r → K[X] →ₗ[K] K) {n₁ n₂ : Fin r → ℕ}
    {j : Fin r} (hlt : n₁ j < n₂ j) :
    (normTypeI μ n₁ j).coeff (n₂ j - 1) = 0 := by
  have hle : n₁ j ≤ n₂ j - 1 := by omega
  refine coeff_eq_zero_of_degree_lt ?_
  exact (degree_normTypeI_lt μ n₁ j).trans_le (WithBot.coe_le_coe.mpr hle)

private lemma coeff_normTypeI_step_ne_zero (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ}
    {j : Fin r} (hpos : 0 < n j) (hn : IsNormalIndex μ n)
    (hprev : IsNormalIndex μ (n - Pi.single j 1)) :
    (normTypeI μ n j).coeff (n j - 1) ≠ 0 := by
  have heq : n - Pi.single j 1 + Pi.single j 1 = n := by
    ext i
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hij]
  have hdeg := degree_normTypeI_single_eq hprev j (by rwa [heq])
  have hval : (n - Pi.single j 1 : Fin r → ℕ) j = n j - 1 := by simp
  rw [heq, hval] at hdeg
  have hne : normTypeI μ n j ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hnat : (normTypeI μ n j).natDegree = n j - 1 := by
    rw [degree_eq_natDegree hne] at hdeg
    exact WithBot.coe_injective hdeg
  rw [← hnat]
  exact leadingCoeff_ne_zero.mpr hne

private lemma eq_zero_of_add_sum_normTypeI_succ (μ : Fin r → K[X] →ₗ[K] K) (m : Fin r → ℕ)
    {s : Fin (d + 1) → Fin r → ℕ} {k : Fin d → Fin r}
    (hk : ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l))
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ))
    (hprev : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ - Pi.single (k l) 1))
    {R₀ : Fin r → K[X]}
    (hR₀ : ∀ l : Fin d, (R₀ (k l)).coeff ((m + s l.succ) (k l) - 1) = 0)
    {c : Fin d → K} (hc : R₀ + ∑ l : Fin d, c l • normTypeI μ (m + s l.succ) = 0) :
    ∀ l : Fin d, c l = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin d) := Finset.univ.filter (fun l ↦ c l ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨l, hl⟩ := hne; exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  let l₀ : Fin d := S.max' hS
  have hl₀ : c l₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hpos : 0 < (m + s l₀.succ) (k l₀) := by
    have hstep := hk l₀.castSucc l₀ le_rfl
    change 0 < m (k l₀) + s l₀.succ (k l₀); omega
  let deg₀ := (m + s l₀.succ) (k l₀) - 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)] at hc
  have hcoeff := congrArg (fun f : Fin r → K[X] ↦ (f (k l₀)).coeff deg₀) hc
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, coeff_add,
    coeff_C_mul, finsetSum_coeff, Pi.zero_apply, coeff_zero] at hcoeff
  rw [hR₀ l₀, zero_add] at hcoeff
  have hrest :
      ∑ l ∈ Finset.univ.erase l₀, c l * (normTypeI μ (m + s l.succ) (k l₀)).coeff deg₀ = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlne := (Finset.mem_erase.mp hl).1
    rcases lt_or_gt_of_ne hlne with hlt | hgt
    · have hstep := hk l.succ l₀ (Nat.succ_le_of_lt hlt)
      have hm_lt : (m + s l.succ) (k l₀) < (m + s l₀.succ) (k l₀) := by
        change m (k l₀) + s l.succ (k l₀) < m (k l₀) + s l₀.succ (k l₀); omega
      rw [coeff_normTypeI_lt_eq_zero μ hm_lt, mul_zero]
    · have hnot : l ∉ S := fun hmem ↦ (S.le_max' l hmem).not_gt hgt
      have hc0 : c l = 0 := by simpa [S] using hnot
      rw [hc0, zero_mul]
  rw [hrest, add_zero, mul_eq_zero] at hcoeff
  rcases hcoeff with hc0 | hlead0
  · exact hl₀ hc0
  · exact coeff_normTypeI_step_ne_zero μ hpos (hnorm l₀) (hprev l₀) hlead0

/-- Step-witnessed linear independence for the tail `(normTypeI μ (m + s l.succ))_{l : Fin d}`. -/
theorem linearIndependent_normTypeI_succ_of_step (μ : Fin r → K[X] →ₗ[K] K) (m : Fin r → ℕ)
    {s : Fin (d + 1) → Fin r → ℕ} {k : Fin d → Fin r}
    (hk : ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l))
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ))
    (hprev : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ - Pi.single (k l) 1)) :
    LinearIndependent K (fun l : Fin d ↦ normTypeI μ (m + s l.succ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact eq_zero_of_add_sum_normTypeI_succ μ m hk hnorm hprev (R₀ := 0) (fun _ ↦ by simp)
    (by simpa using hc)

/-- Linear independence of the tail `(normTypeI μ (m + s l.succ))_{l : Fin d}` along any forward
admissible sequence whose steps and pivot predecessors are normal. -/
theorem linearIndependent_normTypeI_succ_of_isForwardAdmissibleSeq (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsForwardAdmissibleSeq m u s)
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ))
    (hprev : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m + s l.succ - Pi.single (k l) 1)) :
    LinearIndependent K (fun l : Fin d ↦ normTypeI μ (m + s l.succ)) := by
  obtain ⟨k, hk⟩ := hs.exists_step
  exact linearIndependent_normTypeI_succ_of_step μ m hk hnorm (hprev k hk)

/-- Linear independence of the tail `(normTypeI μ (m + s l.succ))_{l : Fin d}` for a perfect
system along any forward admissible sequence. -/
theorem IsForwardAdmissibleSeq.linearIndependent_normTypeI_succ {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) :
    LinearIndependent K (fun l : Fin d ↦ normTypeI μ (m + s l.succ)) :=
  linearIndependent_normTypeI_succ_of_isForwardAdmissibleSeq μ hs
    (fun l ↦ hμ (m + s l.succ)) (fun k _ l ↦ hμ (m + s l.succ - Pi.single (k l) 1))

/-- Full linear independence of `(normTypeI μ (m + s i))_{i : Fin (d + 1)}` along a forward
admissible sequence starting from a nonzero normal multi-index `m ≠ 0`. -/
theorem linearIndependent_normTypeI_of_isForwardAdmissibleSeq (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsForwardAdmissibleSeq m u s)
    (hm0 : m ≠ 0) (hm : IsNormalIndex μ m) (hnorm : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ))
    (hprev : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m + s l.succ - Pi.single (k l) 1)) :
    LinearIndependent K (fun i : Fin (d + 1) ↦ normTypeI μ (m + s i)) := by
  obtain ⟨k, hk⟩ := hs.exists_step
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  have hR₀ : ∀ l : Fin d, ((c 0 • normTypeI μ (m + s 0)) (k l)).coeff
      ((m + s l.succ) (k l) - 1) = 0 := fun l ↦ by
    have hstep := hk 0 l (Nat.zero_le _)
    have hm_lt : (m + s 0) (k l) < (m + s l.succ) (k l) := by
      change m (k l) + s 0 (k l) < m (k l) + s l.succ (k l); omega
    rw [Pi.smul_apply, smul_eq_C_mul, coeff_C_mul, coeff_normTypeI_lt_eq_zero μ hm_lt, mul_zero]
  have htail := eq_zero_of_add_sum_normTypeI_succ μ m hk hnorm (hprev k hk) hR₀ hc
  have hc0 : c 0 = 0 := by
    have hsum0 : ∑ l : Fin d, c l.succ • normTypeI μ (m + s l.succ) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [htail l, zero_smul]
    rw [hsum0, add_zero, hs.zero_apply, add_zero, smul_eq_zero] at hc
    exact hc.resolve_right (normTypeI_ne_zero hm0 hm)
  intro i
  cases i using Fin.cases with
  | zero => exact hc0
  | succ l => exact htail l

/-- Full linear independence of `(normTypeI μ (m + s i))_{i : Fin (d + 1)}` for a perfect system
along any forward admissible sequence starting from `m ≠ 0`. -/
theorem IsForwardAdmissibleSeq.linearIndependent_normTypeI {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (hm0 : m ≠ 0) :
    LinearIndependent K (fun i : Fin (d + 1) ↦ normTypeI μ (m + s i)) :=
  linearIndependent_normTypeI_of_isForwardAdmissibleSeq μ hs hm0 (hμ m)
    (fun l ↦ hμ (m + s l.succ)) (fun k _ l ↦ hμ (m + s l.succ - Pi.single (k l) 1))

/-- Sharpness at `m = 0`: including `i = 0` breaks Type I linear independence whenever `s 0 = 0`,
since `normTypeI μ 0 = 0`. -/
theorem not_linearIndependent_normTypeI_at_zero (μ : Fin r → K[X] →ₗ[K] K)
    {s : Fin (d + 1) → Fin r → ℕ} (hs0 : s 0 = 0) :
    ¬ LinearIndependent K (fun i : Fin (d + 1) ↦ normTypeI μ (0 + s i)) := fun hli ↦ by
  have hne := hli.ne_zero (0 : Fin (d + 1))
  simp [hs0] at hne

/-- Concrete sharpness witness on `jacobiPineiroFunctional ℚ 2`: along the forward path from `0` to
`![1, 1]`, the tail of length `2` is linearly independent while the full `3`-element family fails
linear independence because `normTypeI _ 0 = 0`. -/
theorem not_linearIndependent_normTypeI_jacobiPineiro_zero :
    let s : Fin 3 → Fin 2 → ℕ := ![0, ![1, 0], ![1, 1]]
    IsForwardPath (0 : Fin 2 → ℕ) ![1, 1] s ∧
      LinearIndependent ℚ
        (fun l : Fin 2 ↦ normTypeI (jacobiPineiroFunctional ℚ 2) (0 + s l.succ)) ∧
      ¬ LinearIndependent ℚ
        (fun i : Fin 3 ↦ normTypeI (jacobiPineiroFunctional ℚ 2) (0 + s i)) := by
  intro s
  have hpath : IsForwardPath (0 : Fin 2 → ℕ) ![1, 1] s :=
    ⟨rfl, by ext j; fin_cases j <;> rfl, ![0, 1], fun l ↦ by
      fin_cases l <;> ext j <;> fin_cases j <;> rfl⟩
  refine ⟨hpath, hpath.isForwardAdmissibleSeq.linearIndependent_normTypeI_succ
    (isPerfect_jacobiPineiro ℚ 2), not_linearIndependent_normTypeI_at_zero _ hpath.zero_apply⟩

/-- Every tail normalized Type I vector `normTypeI μ (m + s l.succ)` along a forward admissible
sequence lies in the truncated moment kernel `typeIKernel μ m u`. -/
theorem normTypeI_succ_mem_typeIKernel (μ : Fin r → K[X] →ₗ[K] K) {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} (hs : IsForwardAdmissibleSeq m u s) (l : Fin d) :
    normTypeI μ (m + s l.succ) ∈ typeIKernel μ m u := by
  have hmem := normTypeI_mem_typeISubmodule μ (m + s l.succ)
  have hpos := hs.sum_succ_pos l
  refine ⟨fun j ↦ (hmem.1 j).trans_le (WithBot.coe_le_coe.mpr (hs.add_le l.succ j)),
    fun p hp ↦ hmem.2 p ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

/-- Truncated Type I kernel basis theorem: for any forward admissible sequence `s` of full length
`d = ∑ j, u j - ∑ j, m j` with normal start `m`, normal tail indices, and normal backward
step-predecessors, the tail `{normTypeI μ (m + s l.succ) | l : Fin d}` spans `typeIKernel μ m u`. -/
theorem span_range_normTypeI_succ_eq_typeIKernel (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsForwardAdmissibleSeq m u s)
    (hd : d = ∑ j : Fin r, u j - ∑ j : Fin r, m j) (hm : IsNormalIndex μ m)
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m + s l.succ))
    (hprev : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m + s l.succ - Pi.single (k l) 1)) :
    Submodule.span K (Set.range fun l : Fin d ↦ normTypeI μ (m + s l.succ)) =
      typeIKernel μ m u := by
  let emb : typeIKernel μ m u →ₗ[K] ((j : Fin r) → degreeLT K (u j)) :=
    { toFun := fun ⟨A, hA⟩ j ↦ ⟨A j, mem_degreeLT.mpr (hA.1 j)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hemb_inj : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (_root_.funext fun j ↦ by simpa [emb] using congrArg Subtype.val (congrFun h j))
  have hfin_coord : ∀ j : Fin r, Module.Finite K (degreeLT K (u j)) := fun j ↦
    (degreeLTEquiv K (u j)).symm.finiteDimensional
  have hfin : Module.Finite K ↥(typeIKernel μ m u) := Module.Finite.of_injective emb hemb_inj
  let b : Fin d → ↥(typeIKernel μ m u) :=
    fun l ↦ ⟨normTypeI μ (m + s l.succ), normTypeI_succ_mem_typeIKernel μ hs l⟩
  have hli_amb : LinearIndependent K (fun l : Fin d ↦ normTypeI μ (m + s l.succ)) :=
    linearIndependent_normTypeI_succ_of_isForwardAdmissibleSeq μ hs hnorm hprev
  have hcomp : ⇑(typeIKernel μ m u).subtype ∘ b =
      fun l : Fin d ↦ normTypeI μ (m + s l.succ) := rfl
  have hli : LinearIndependent K b :=
    LinearIndependent.of_comp (typeIKernel μ m u).subtype (by rw [hcomp]; exact hli_amb)
  have hcard : Fintype.card (Fin d) = Module.finrank K ↥(typeIKernel μ m u) := by
    rw [Fintype.card_fin, finrank_typeIKernel μ hm hs.le_bound, hd]
  have htop : Submodule.span K (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' hcard
  have hrange : (typeIKernel μ m u).subtype '' Set.range b =
      Set.range fun l : Fin d ↦ normTypeI μ (m + s l.succ) := by
    ext x; simp [b]
  have hmap := congrArg (Submodule.map (typeIKernel μ m u).subtype) htop
  rw [Submodule.map_span, hrange, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap

/-- Perfect-system corollary: along any forward admissible sequence `s` of full length
`d = ∑ j, u j - ∑ j, m j`, the tail `{normTypeI μ (m + s l.succ) | l : Fin d}` spans
`typeIKernel μ m u`. -/
theorem IsForwardAdmissibleSeq.span_normTypeI_succ_eq_typeIKernel {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsForwardAdmissibleSeq m u s) (hd : d = ∑ j : Fin r, u j - ∑ j : Fin r, m j) :
    Submodule.span K (Set.range fun l : Fin d ↦ normTypeI μ (m + s l.succ)) = typeIKernel μ m u :=
  span_range_normTypeI_succ_eq_typeIKernel μ hs hd (hμ m) (fun l ↦ hμ (m + s l.succ))
    (fun k _ l ↦ hμ (m + s l.succ - Pi.single (k l) 1))

end TypeIBasis

/-! ### 4. Type II Linear Independence and Truncated Kernel Bases -/

section TypeIIBasis
variable {r d : ℕ} {K : Type*} [Field K]

private lemma apply_normTypeII_step_ne_zero (μ : Fin r → K[X] →ₗ[K] K)
    {m : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} {k : Fin d → Fin r}
    (l : Fin d) (hnorm : IsNormalIndex μ (m - s l.succ))
    (hnext : IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1)) :
    μ (k l) (normTypeII μ (m - s l.succ) * X ^ (m (k l) - s l.succ (k l))) ≠ 0 := by
  let n : Fin r → ℕ := m - s l.succ + Pi.single (k l) 1
  have hpos : 0 < n (k l) := by simp [n]
  have hsub : n - Pi.single (k l) 1 = m - s l.succ := by
    ext j
    by_cases hj : j = k l
    · subst hj; simp [n]
    · simp [n, Pi.single_eq_of_ne hj]
  have hres := apply_normTypeII_sub_single_mul_X_pow_ne_zero hnext hpos (by rwa [hsub])
  have hn1 : n (k l) - 1 = m (k l) - s l.succ (k l) := by simp [n]
  rwa [hsub, hn1] at hres

private lemma eq_zero_of_add_sum_normTypeII_succ (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s)
    {k : Fin d → Fin r}
    (hk : ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l))
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ))
    (hnext : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1))
    {P₀ : K[X]}
    (hP₀ : ∀ l : Fin d, μ (k l) (P₀ * X ^ (m (k l) - s l.succ (k l))) = 0)
    {c : Fin d → K} (hc : P₀ + ∑ l : Fin d, c l • normTypeII μ (m - s l.succ) = 0) :
    ∀ l : Fin d, c l = 0 := by
  classical
  by_contra hne
  push Not at hne
  let S : Finset (Fin d) := Finset.univ.filter (fun l ↦ c l ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨l, hl⟩ := hne; exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  let l₀ : Fin d := S.max' hS
  have hl₀ : c l₀ ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  let p₀ : ℕ := m (k l₀) - s l₀.succ (k l₀)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)] at hc
  have happly := congrArg (fun P : K[X] ↦ μ (k l₀) (P * X ^ p₀)) hc
  simp only [add_mul, Finset.sum_mul, map_add, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
    zero_mul, map_zero] at happly
  rw [hP₀ l₀, zero_add] at happly
  have hrest :
      ∑ l ∈ Finset.univ.erase l₀, c l * μ (k l₀) (normTypeII μ (m - s l.succ) * X ^ p₀) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlne := (Finset.mem_erase.mp hl).1
    rcases lt_or_gt_of_ne hlne with hlt | hgt
    · have hstep := hk l.succ l₀ (Nat.succ_le_of_lt hlt)
      have hle : s l₀.succ (k l₀) ≤ m (k l₀) := hs.le l₀.succ (k l₀)
      have hp_lt : p₀ < (m - s l.succ) (k l₀) := by
        change m (k l₀) - s l₀.succ (k l₀) < m (k l₀) - s l.succ (k l₀); omega
      rw [apply_normTypeII_mul_X_pow_eq_zero (hnorm l) (k l₀) hp_lt, mul_zero]
    · have hnot : l ∉ S := fun hmem ↦ (S.le_max' l hmem).not_gt hgt
      have hc0 : c l = 0 := by simpa [S] using hnot
      rw [hc0, zero_mul]
  rw [hrest, add_zero, mul_eq_zero] at happly
  rcases happly with hc0 | hne0
  · exact hl₀ hc0
  · exact apply_normTypeII_step_ne_zero μ l₀ (hnorm l₀) (hnext l₀) hne0

/-- Step-witnessed linear independence for the tail `(normTypeII μ (m - s l.succ))_{l : Fin d}`. -/
theorem linearIndependent_normTypeII_succ_of_step (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s)
    {k : Fin d → Fin r}
    (hk : ∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l))
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ))
    (hnext : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1)) :
    LinearIndependent K (fun l : Fin d ↦ normTypeII μ (m - s l.succ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact eq_zero_of_add_sum_normTypeII_succ μ hs hk hnorm hnext (P₀ := 0) (fun _ ↦ by simp)
    (by simpa using hc)

/-- Linear independence of the tail `(normTypeII μ (m - s l.succ))_{l : Fin d}` along any backward
admissible sequence whose steps and pivot successors are normal. -/
theorem linearIndependent_normTypeII_succ_of_isBackwardAdmissibleSeq (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s)
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ))
    (hnext : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1)) :
    LinearIndependent K (fun l : Fin d ↦ normTypeII μ (m - s l.succ)) := by
  obtain ⟨k, hk⟩ := hs.exists_step
  exact linearIndependent_normTypeII_succ_of_step μ hs hk hnorm (hnext k hk)

/-- Linear independence of the tail `(normTypeII μ (m - s l.succ))_{l : Fin d}` for a perfect
system along any backward admissible sequence. -/
theorem IsBackwardAdmissibleSeq.linearIndependent_normTypeII_succ {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) :
    LinearIndependent K (fun l : Fin d ↦ normTypeII μ (m - s l.succ)) :=
  linearIndependent_normTypeII_succ_of_isBackwardAdmissibleSeq μ hs
    (fun l ↦ hμ (m - s l.succ)) (fun k _ l ↦ hμ (m - s l.succ + Pi.single (k l) 1))

/-- Full linear independence of `(normTypeII μ (m - s i))_{i : Fin (d + 1)}` along any backward
admissible sequence (for all `m`, including `m = 0`), provided every visited multi-index and pivot
successor is normal. -/
theorem linearIndependent_normTypeII_of_isBackwardAdmissibleSeq (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hs : IsBackwardAdmissibleSeq m u s)
    (hnorm : ∀ i : Fin (d + 1), IsNormalIndex μ (m - s i))
    (hnext : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1)) :
    LinearIndependent K (fun i : Fin (d + 1) ↦ normTypeII μ (m - s i)) := by
  obtain ⟨k, hk⟩ := hs.exists_step
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_succ] at hc
  have hP₀ : ∀ l : Fin d,
      μ (k l) (c 0 • normTypeII μ (m - s 0) * X ^ (m (k l) - s l.succ (k l))) = 0 := fun l ↦ by
    have hstep := hk 0 l (Nat.zero_le _)
    have hle : s l.succ (k l) ≤ m (k l) := hs.le l.succ (k l)
    have hp_lt : m (k l) - s l.succ (k l) < (m - s 0) (k l) := by
      change m (k l) - s l.succ (k l) < m (k l) - s 0 (k l); omega
    rw [smul_mul_assoc, map_smul, apply_normTypeII_mul_X_pow_eq_zero (hnorm 0) (k l) hp_lt,
      smul_zero]
  have htail := eq_zero_of_add_sum_normTypeII_succ μ hs hk (fun l ↦ hnorm l.succ) (hnext k hk)
    hP₀ hc
  have hc0 : c 0 = 0 := by
    have hsum0 : ∑ l : Fin d, c l.succ • normTypeII μ (m - s l.succ) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [htail l, zero_smul]
    rw [hsum0, add_zero, smul_eq_zero] at hc
    exact hc.resolve_right (normTypeII_ne_zero μ _)
  intro i
  cases i using Fin.cases with
  | zero => exact hc0
  | succ l => exact htail l

/-- Full linear independence of `(normTypeII μ (m - s i))_{i : Fin (d + 1)}` for a perfect system
along any backward admissible sequence (valid for all `m`, including `m = 0`). -/
theorem IsBackwardAdmissibleSeq.linearIndependent_normTypeII {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ}
    (hs : IsBackwardAdmissibleSeq m u s) :
    LinearIndependent K (fun i : Fin (d + 1) ↦ normTypeII μ (m - s i)) :=
  linearIndependent_normTypeII_of_isBackwardAdmissibleSeq μ hs (fun i ↦ hμ (m - s i))
    (fun k _ l ↦ hμ (m - s l.succ + Pi.single (k l) 1))

/-- Every tail monic Type II polynomial `normTypeII μ (m - s l.succ)` along a backward admissible
sequence lies in the truncated moment kernel `typeIIKernel μ u m` whenever `u ≤ m` and
`m - s l.succ` is normal. -/
theorem normTypeII_succ_mem_typeIIKernel (μ : Fin r → K[X] →ₗ[K] K) {m u : Fin r → ℕ}
    {s : Fin (d + 1) → Fin r → ℕ} (hum : u ≤ m) (hs : IsBackwardAdmissibleSeq m u s)
    (l : Fin d) (hnorm : IsNormalIndex μ (m - s l.succ)) :
    normTypeII μ (m - s l.succ) ∈ typeIIKernel μ u m := by
  have hmem := normTypeII_mem_typeIISubmodule hnorm
  have hlt := hs.sum_sub_succ_lt l
  have hule := hs.le_sub_of_le hum l.succ
  exact ⟨hmem.1.trans_lt (WithBot.coe_lt_coe.mpr hlt),
    fun j p hp ↦ hmem.2 j p (hp.trans_le (hule j))⟩

/-- Truncated Type II kernel basis theorem: for `u ≤ m` and any backward admissible sequence `s` of
full length `d = ∑ j, m j - ∑ j, u j` with normal `m`, normal tail indices `m - s l.succ`, and
normal pivot successors, the tail `{normTypeII μ (m - s l.succ) | l : Fin d}` spans
`typeIIKernel μ u m`. -/
theorem span_range_normTypeII_succ_eq_typeIIKernel (μ : Fin r → K[X] →ₗ[K] K)
    {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hum : u ≤ m)
    (hs : IsBackwardAdmissibleSeq m u s)
    (hd : d = ∑ j : Fin r, m j - ∑ j : Fin r, u j) (hm : IsNormalIndex μ m)
    (hnorm : ∀ l : Fin d, IsNormalIndex μ (m - s l.succ))
    (hnext : ∀ k : Fin d → Fin r,
      (∀ (i : Fin (d + 1)) (l : Fin d), (i : ℕ) ≤ (l : ℕ) → s i (k l) < s l.succ (k l)) →
      ∀ l : Fin d, IsNormalIndex μ (m - s l.succ + Pi.single (k l) 1)) :
    Submodule.span K (Set.range fun l : Fin d ↦ normTypeII μ (m - s l.succ)) =
      typeIIKernel μ u m := by
  let emb : typeIIKernel μ u m →ₗ[K] degreeLT K (∑ j : Fin r, m j) :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨P, mem_degreeLT.mpr hP.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hemb_inj : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
  have hfin_deg : Module.Finite K (degreeLT K (∑ j : Fin r, m j)) :=
    (degreeLTEquiv K (∑ j : Fin r, m j)).symm.finiteDimensional
  have hfin : Module.Finite K ↥(typeIIKernel μ u m) := Module.Finite.of_injective emb hemb_inj
  let b : Fin d → ↥(typeIIKernel μ u m) :=
    fun l ↦ ⟨normTypeII μ (m - s l.succ), normTypeII_succ_mem_typeIIKernel μ hum hs l (hnorm l)⟩
  have hli_amb : LinearIndependent K (fun l : Fin d ↦ normTypeII μ (m - s l.succ)) :=
    linearIndependent_normTypeII_succ_of_isBackwardAdmissibleSeq μ hs hnorm hnext
  have hcomp : ⇑(typeIIKernel μ u m).subtype ∘ b =
      fun l : Fin d ↦ normTypeII μ (m - s l.succ) := rfl
  have hli : LinearIndependent K b :=
    LinearIndependent.of_comp (typeIIKernel μ u m).subtype (by rw [hcomp]; exact hli_amb)
  have hcard : Fintype.card (Fin d) = Module.finrank K ↥(typeIIKernel μ u m) := by
    rw [Fintype.card_fin, finrank_typeIIKernel μ hm hum, hd]
  have htop : Submodule.span K (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' hcard
  have hrange : (typeIIKernel μ u m).subtype '' Set.range b =
      Set.range fun l : Fin d ↦ normTypeII μ (m - s l.succ) := by
    ext x; simp [b]
  have hmap := congrArg (Submodule.map (typeIIKernel μ u m).subtype) htop
  rw [Submodule.map_span, hrange, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap

/-- Perfect-system corollary: for `u ≤ m` and any backward admissible sequence `s` of full length
`d = ∑ j, m j - ∑ j, u j`, the tail `{normTypeII μ (m - s l.succ) | l : Fin d}` spans
`typeIIKernel μ u m`. -/
theorem IsBackwardAdmissibleSeq.span_normTypeII_succ_eq_typeIIKernel {μ : Fin r → K[X] →ₗ[K] K}
    (hμ : IsPerfect μ) {m u : Fin r → ℕ} {s : Fin (d + 1) → Fin r → ℕ} (hum : u ≤ m)
    (hs : IsBackwardAdmissibleSeq m u s) (hd : d = ∑ j : Fin r, m j - ∑ j : Fin r, u j) :
    Submodule.span K (Set.range fun l : Fin d ↦ normTypeII μ (m - s l.succ)) = typeIIKernel μ u m :=
  span_range_normTypeII_succ_eq_typeIIKernel μ hum hs hd (hμ m) (fun l ↦ hμ (m - s l.succ))
    (fun k _ l ↦ hμ (m - s l.succ + Pi.single (k l) 1))

end TypeIIBasis

end PaperLib.Polynomial

end
