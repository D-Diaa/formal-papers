/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.StieltjesMoment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.NNReal.Basic

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Positive Definite, Conditionally Positive Definite, and Stieltjes Moment Sequences

Foundational scalar sequence theory for positive definiteness (`IsPDSeq`), conditional positive
definiteness (`IsCPDSeq`), Stieltjes moment sequences on `ℝ≥0` (`IsStieltjesMomentSeq`),
compact-support moment determinacy, exponential-growth support bounds, and the Lévy–Khintchine
polynomials `Q_n` (`cpdPolyQ`).

## Main declarations

- `MomentSequence.IsPDSeq`, `MomentSequence.IsCPDSeq`: positive definite and conditionally positive
  definite real sequences on `ℕ`, with real-scalar equivalences (`isPDSeq_iff_real`,
  `isCPDSeq_iff_real`).
- `MomentSequence.secondDiff`: second forward difference `γ (n + 2) - 2 * γ (n + 1) + γ n`, with
  the exact characterization `isCPDSeq_iff_isPDSeq_secondDiff`.
- `MomentSequence.isPDSeq_of_forall_isCPDSeq_mul_pow`: scaling criterion showing that if
  `n ↦ α ^ (2 * n) * γ n` is CPD for all `α > 0`, then `γ` is PD.
- `MomentSequence.IsStieltjesMomentSeq`: representation `γ n = ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ` by a
  finite Borel measure on `ℝ≥0`, Stieltjes's theorem `isStieltjesMomentSeq_iff_isPDSeq`,
  exponential-growth compact-support bound `measure_Ioi_eq_zero_of_integral_pow_le`, and compact
  determinacy `MeasureTheory.Measure.ext_of_forall_integral_pow_eq_of_support_nnreal`.
- `MomentSequence.cpdPolyQ`, `MomentSequence.mul_sq_sub_one_cpdPolyQ`,
  `MomentSequence.cpdPolyQ_eval_eq_div`, `MomentSequence.secondDiff_cpdPolyQ`,
  `MomentSequence.eq_add_mul_add_sum_cpdPolyQ_secondDiff`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set Filter
open scoped NNReal Topology

namespace MomentSequence

/-! ### Positive definite and conditionally positive definite sequences -/

section PDAndCPD

/-- A real sequence `γ : ℕ → ℝ` is **positive definite** (`PD`) on the additive semigroup `ℕ` if
`Re (∑ i j, γ (i + j) * c i * conj (c j)) ≥ 0` for every finite complex tuple `c : Fin N → ℂ`. -/
def IsPDSeq (γ : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℂ),
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re

theorem isPDSeq_def (γ : ℕ → ℝ) :
    IsPDSeq γ = ∀ (N : ℕ) (c : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re := by
  rfl

@[simp, grind =]
theorem isPDSeq_iff (γ : ℕ → ℝ) :
    IsPDSeq γ ↔ ∀ (N : ℕ) (c : Fin N → ℂ),
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re :=
  Iff.rfl

/-- A real sequence `γ : ℕ → ℝ` is **conditionally positive definite** (`CPD`) on `ℕ` if the
Hankel quadratic form is nonnegative on all finite complex tuples summing to zero. -/
def IsCPDSeq (γ : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℂ), ∑ i : Fin N, c i = 0 →
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re

theorem isCPDSeq_def (γ : ℕ → ℝ) :
    IsCPDSeq γ = ∀ (N : ℕ) (c : Fin N → ℂ), ∑ i : Fin N, c i = 0 →
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re := by
  rfl

@[simp, grind =]
theorem isCPDSeq_iff (γ : ℕ → ℝ) :
    IsCPDSeq γ ↔ ∀ (N : ℕ) (c : Fin N → ℂ), ∑ i : Fin N, c i = 0 →
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re :=
  Iff.rfl

private lemma re_hankel_complex_eq_real_add (γ : ℕ → ℝ) {N : ℕ} (c : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, (γ (i.1 + j.1) : ℂ) * c i * star (c j)).re =
      (∑ i : Fin N, ∑ j : Fin N, γ (i.1 + j.1) * (c i).re * (c j).re) +
        (∑ i : Fin N, ∑ j : Fin N, γ (i.1 + j.1) * (c i).im * (c j).im) := by
  have hterm : ∀ i j : Fin N,
      ((γ (i.1 + j.1) : ℂ) * c i * star (c j)).re =
        γ (i.1 + j.1) * (c i).re * (c j).re + γ (i.1 + j.1) * (c i).im * (c j).im := by
    intro i j
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add]
  simp_rw [Complex.re_sum, hterm, Finset.sum_add_distrib]

/-- For a real sequence `γ`, complex positive definiteness is equivalent to real positive
definiteness. -/
theorem isPDSeq_iff_real (γ : ℕ → ℝ) :
    IsPDSeq γ ↔ ∀ (N : ℕ) (c : Fin N → ℝ),
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, γ (i.1 + j.1) * c i * c j := by
  refine ⟨fun h N c ↦ ?_, fun h N c ↦ ?_⟩
  · have hc := h N (fun i ↦ (c i : ℂ))
    simpa [re_hankel_complex_eq_real_add] using hc
  · rw [re_hankel_complex_eq_real_add]
    exact add_nonneg (h N fun i ↦ (c i).re) (h N fun i ↦ (c i).im)

/-- For a real sequence `γ`, complex conditional positive definiteness is equivalent to real
conditional positive definiteness. -/
theorem isCPDSeq_iff_real (γ : ℕ → ℝ) :
    IsCPDSeq γ ↔ ∀ (N : ℕ) (c : Fin N → ℝ), ∑ i : Fin N, c i = 0 →
      0 ≤ ∑ i : Fin N, ∑ j : Fin N, γ (i.1 + j.1) * c i * c j := by
  refine ⟨fun h N c hc ↦ ?_, fun h N c hc ↦ ?_⟩
  · have hcc : ∑ i : Fin N, (c i : ℂ) = 0 := by
      rw [← Complex.ofReal_sum]; simp [hc]
    have hres := h N (fun i ↦ (c i : ℂ)) hcc
    simpa [re_hankel_complex_eq_real_add] using hres
  · rw [re_hankel_complex_eq_real_add]
    have hre : ∑ i : Fin N, (c i).re = 0 := by
      have := congrArg Complex.re hc; simpa [Complex.re_sum] using this
    have him : ∑ i : Fin N, (c i).im = 0 := by
      have := congrArg Complex.im hc; simpa [Complex.im_sum] using this
    exact add_nonneg (h N (fun i ↦ (c i).re) hre) (h N (fun i ↦ (c i).im) him)

/-- Every positive definite sequence is conditionally positive definite. -/
theorem IsPDSeq.isCPDSeq {γ : ℕ → ℝ} (h : IsPDSeq γ) : IsCPDSeq γ :=
  fun N c _ ↦ h N c

/-- Even-indexed entries of a positive definite sequence are nonnegative. -/
theorem IsPDSeq.nonneg_two_mul {γ : ℕ → ℝ} (h : IsPDSeq γ) (n : ℕ) : 0 ≤ γ (2 * n) := by
  have h1 := ((isPDSeq_iff_real γ).mp h) (n + 1) (fun i ↦ if i.1 = n then 1 else 0)
  have hsum : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      γ (i.1 + j.1) * (if i.1 = n then (1 : ℝ) else 0) *
        (if j.1 = n then (1 : ℝ) else 0)) = γ (n + n) := by
    rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
    · rw [Finset.sum_eq_single ⟨n, Nat.lt_succ_self n⟩]
      · simp
      · intro j _ hj; have : j.1 ≠ n := fun h' ↦ hj (Fin.ext h'); simp [this]
      · intro hn; exact False.elim (hn (Finset.mem_univ _))
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _
      have : i.1 ≠ n := fun h' ↦ hi (Fin.ext h'); simp [this]
    · intro hn; exact False.elim (hn (Finset.mem_univ _))
  rw [hsum, ← two_mul] at h1
  exact h1

/-- Shifting a positive definite sequence by `2` preserves positive definiteness. -/
theorem IsPDSeq.shift_two {γ : ℕ → ℝ} (h : IsPDSeq γ) : IsPDSeq (fun n ↦ γ (n + 2)) := by
  rw [isPDSeq_iff_real]
  intro N c
  let d : Fin (N + 1) → ℝ := Fin.cons 0 c
  have hd := ((isPDSeq_iff_real γ).mp h) (N + 1) d
  have hsum : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), γ (i.1 + j.1) * d i * d j) =
      ∑ i : Fin N, ∑ j : Fin N, γ (i.1 + j.1 + 2) * c i * c j := by
    rw [Fin.sum_univ_succ]
    simp only [d, Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (i.1 + 1) + (j.1 + 1) = i.1 + j.1 + 2 by omega]
  rwa [hsum] at hd

/-- Resampling a positive definite sequence along `k ↦ n * k` preserves positive definiteness. -/
theorem IsPDSeq.comp_mul {γ : ℕ → ℝ} (h : IsPDSeq γ) (n : ℕ) :
    IsPDSeq (fun k ↦ γ (n * k)) := by
  rw [isPDSeq_iff_real]
  intro N c
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zero_mul]
    have h0 : 0 ≤ γ 0 := h.nonneg_two_mul 0
    have hsum : (∑ i : Fin N, ∑ j : Fin N, γ 0 * c i * c j) = γ 0 * (∑ i : Fin N, c i) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hsum]
    exact mul_nonneg h0 (sq_nonneg _)
  · let M : ℕ := n * N + 1
    let d : Fin M → ℝ := fun p ↦ if hdiv : n ∣ p.1 then
      if hlt : p.1 / n < N then c ⟨p.1 / n, hlt⟩ else 0 else 0
    have hid : ∀ i : Fin N, n * i.1 < M := fun i ↦
      Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.le_of_lt i.2))
    let f : Fin N → Fin M := fun i ↦ ⟨n * i.1, hid i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h' ↦
      Fin.ext (Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) (congrArg Fin.val h'))
    have hd_of_mem : ∀ i : Fin N, d (f i) = c i := fun i ↦ by
      dsimp [d, f]
      have h1 : n ∣ n * i.1 := dvd_mul_right n i.1
      have h2 : (n * i.1) / n = i.1 := Nat.mul_div_right i.1 (Nat.pos_of_ne_zero hn)
      simp [h1, h2, i.2]
    have hd_eq_zero : ∀ p : Fin M, p ∉ Set.range f → d p = 0 := fun p hp ↦ by
      dsimp [d]
      split_ifs with hdiv hlt
      · exfalso; apply hp
        exact ⟨⟨p.1 / n, hlt⟩, Fin.ext (Nat.mul_div_cancel' hdiv)⟩
      · rfl
      · rfl
    have hsum : (∑ p : Fin M, ∑ q : Fin M, γ (p.1 + q.1) * d p * d q) =
        ∑ i : Fin N, ∑ j : Fin N, γ (n * (i.1 + j.1)) * c i * c j := by
      have houter : (∑ p : Fin M, ∑ q : Fin M, γ (p.1 + q.1) * d p * d q) =
          ∑ i : Fin N, ∑ q : Fin M, γ (n * i.1 + q.1) * c i * d q := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun p _ hp ↦ ?_]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [f, hd_of_mem]
        · apply Finset.sum_eq_zero; intro q _
          simp [hd_eq_zero p (by simpa using hp)]
      rw [houter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun q _ hq ↦ ?_]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, hd_of_mem, mul_add]
      · simp [hd_eq_zero q (by simpa using hq)]
    rw [← hsum]
    exact ((isPDSeq_iff_real γ).mp h) M d

/-- Resampling a conditionally positive definite sequence along `k ↦ n * k` preserves
conditional positive definiteness. -/
theorem IsCPDSeq.comp_mul {γ : ℕ → ℝ} (h : IsCPDSeq γ) (n : ℕ) :
    IsCPDSeq (fun k ↦ γ (n * k)) := by
  rw [isCPDSeq_iff_real]
  intro N c hc
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zero_mul]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, γ 0 * c i * c j) = γ 0 * (∑ i : Fin N, c i) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hsum, hc]
    norm_num
  · let M : ℕ := n * N + 1
    let d : Fin M → ℝ := fun p ↦ if hdiv : n ∣ p.1 then
      if hlt : p.1 / n < N then c ⟨p.1 / n, hlt⟩ else 0 else 0
    have hid : ∀ i : Fin N, n * i.1 < M := fun i ↦
      Nat.lt_succ_of_le (Nat.mul_le_mul_left n (Nat.le_of_lt i.2))
    let f : Fin N → Fin M := fun i ↦ ⟨n * i.1, hid i⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h' ↦
      Fin.ext (Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) (congrArg Fin.val h'))
    have hd_of_mem : ∀ i : Fin N, d (f i) = c i := fun i ↦ by
      dsimp [d, f]
      have h1 : n ∣ n * i.1 := dvd_mul_right n i.1
      have h2 : (n * i.1) / n = i.1 := Nat.mul_div_right i.1 (Nat.pos_of_ne_zero hn)
      simp [h1, h2, i.2]
    have hd_eq_zero : ∀ p : Fin M, p ∉ Set.range f → d p = 0 := fun p hp ↦ by
      dsimp [d]
      split_ifs with hdiv hlt
      · exfalso; apply hp
        exact ⟨⟨p.1 / n, hlt⟩, Fin.ext (Nat.mul_div_cancel' hdiv)⟩
      · rfl
      · rfl
    have hd_sum : ∑ p : Fin M, d p = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun p _ hp ↦
        hd_eq_zero p (by simpa using hp)]
      rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
      simp_rw [hd_of_mem]
      exact hc
    have hsum : (∑ p : Fin M, ∑ q : Fin M, γ (p.1 + q.1) * d p * d q) =
        ∑ i : Fin N, ∑ j : Fin N, γ (n * (i.1 + j.1)) * c i * c j := by
      have houter : (∑ p : Fin M, ∑ q : Fin M, γ (p.1 + q.1) * d p * d q) =
          ∑ i : Fin N, ∑ q : Fin M, γ (n * i.1 + q.1) * c i * d q := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun p _ hp ↦ ?_]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [f, hd_of_mem]
        · apply Finset.sum_eq_zero; intro q _
          simp [hd_eq_zero p (by simpa using hp)]
      rw [houter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun q _ hq ↦ ?_]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ hf_inj hab)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, hd_of_mem, mul_add]
      · simp [hd_eq_zero q (by simpa using hq)]
    rw [← hsum]
    exact ((isCPDSeq_iff_real γ).mp h) M d hd_sum

/-- Second forward difference `γ (n + 2) - 2 * γ (n + 1) + γ n`. -/
def secondDiff (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  γ (n + 2) - 2 * γ (n + 1) + γ n

theorem secondDiff_def (γ : ℕ → ℝ) (n : ℕ) :
    secondDiff γ n = γ (n + 2) - 2 * γ (n + 1) + γ n := by rfl

@[simp, grind =]
theorem secondDiff_apply (γ : ℕ → ℝ) (n : ℕ) :
    secondDiff γ n = γ (n + 2) - 2 * γ (n + 1) + γ n := by rfl

private lemma hankel_secondDiff_eq_hankel_ext (γ : ℕ → ℝ) (M : ℕ) (d : Fin M → ℝ) :
    let d' : ℕ → ℝ := fun k ↦ if hk : k < M then d ⟨k, hk⟩ else 0
    ∑ r : Fin M, ∑ s : Fin M, secondDiff γ (r.1 + s.1) * d r * d s =
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
        γ (i.1 + j.1) * ((if 0 < i.1 then d' (i.1 - 1) else 0) - d' i.1) *
          ((if 0 < j.1 then d' (j.1 - 1) else 0) - d' j.1) := by
  dsimp only
  let d' : ℕ → ℝ := fun k ↦ if hk : k < M then d ⟨k, hk⟩ else 0
  let c : Fin (M + 1) → ℝ := fun i ↦ (if 0 < i.1 then d' (i.1 - 1) else 0) - d' i.1
  have h1 : ∀ j : Fin (M + 1),
      (∑ i : Fin (M + 1), γ (i.1 + j.1) * c i) =
        ∑ r : Fin M, (γ (r.1 + 1 + j.1) - γ (r.1 + j.1)) * d r := fun j ↦ by
    have ha : (∑ i : Fin (M + 1), γ (i.1 + j.1) * (if 0 < i.1 then d' (i.1 - 1) else 0)) =
        ∑ r : Fin M, γ (r.1 + 1 + j.1) * d r := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, mul_zero, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [d', r.2]
    have hb : (∑ i : Fin (M + 1), γ (i.1 + j.1) * d' i.1) =
        ∑ r : Fin M, γ (r.1 + j.1) * d r := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, d', lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
        Fin.val_castSucc]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
    have hc_split : (∑ i : Fin (M + 1), γ (i.1 + j.1) * c i) =
        (∑ i : Fin (M + 1), γ (i.1 + j.1) * (if 0 < i.1 then d' (i.1 - 1) else 0)) -
          ∑ i : Fin (M + 1), γ (i.1 + j.1) * d' i.1 := by
      simp_rw [c, mul_sub, Finset.sum_sub_distrib]
    rw [hc_split, ha, hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), γ (i.1 + j.1) * c i * c j) =
      ∑ r : Fin M, ∑ j : Fin (M + 1), (γ (r.1 + 1 + j.1) - γ (r.1 + j.1)) * d r * c j := by
    calc (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), γ (i.1 + j.1) * c i * c j)
        = ∑ j : Fin (M + 1), (∑ i : Fin (M + 1), γ (i.1 + j.1) * c i) * c j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin (M + 1), (∑ r : Fin M, (γ (r.1 + 1 + j.1) - γ (r.1 + j.1)) * d r) * c j := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]
      _ = ∑ r : Fin M, ∑ j : Fin (M + 1), (γ (r.1 + 1 + j.1) - γ (r.1 + j.1)) * d r * c j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [show (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), γ (i.1 + j.1) * c i * c j) =
      ∑ r : Fin M, ∑ s : Fin M, secondDiff γ (r.1 + s.1) * d r * d s from ?_]
  rw [h2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let η : ℕ → ℝ := fun k ↦ γ (r.1 + 1 + k) - γ (r.1 + k)
  have hcol : (∑ j : Fin (M + 1), η j.1 * c j) =
      ∑ s : Fin M, (η (s.1 + 1) - η s.1) * d s := by
    have ha : (∑ j : Fin (M + 1), η j.1 * (if 0 < j.1 then d' (j.1 - 1) else 0)) =
        ∑ s : Fin M, η (s.1 + 1) * d s := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, mul_zero, zero_add,
        Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [d', s.2]
    have hb : (∑ j : Fin (M + 1), η j.1 * d' j.1) = ∑ s : Fin M, η s.1 * d s := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, d', lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero,
        Fin.val_castSucc]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [s.2]
    have hsplit : (∑ j : Fin (M + 1), η j.1 * c j) =
        (∑ j : Fin (M + 1), η j.1 * (if 0 < j.1 then d' (j.1 - 1) else 0)) -
          ∑ j : Fin (M + 1), η j.1 * d' j.1 := by
      simp_rw [c, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, ha, hb, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hinner : (∑ j : Fin (M + 1), (γ (r.1 + 1 + j.1) - γ (r.1 + j.1)) * d r * c j) =
      d r * ∑ j : Fin (M + 1), η j.1 * c j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [η]; ring
  rw [hinner, hcol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp [η, secondDiff]
  rw [show r.1 + 1 + (s.1 + 1) = r.1 + s.1 + 2 by omega,
    show r.1 + (s.1 + 1) = r.1 + s.1 + 1 by omega,
    show r.1 + 1 + s.1 = r.1 + s.1 + 1 by omega]
  ring

/-- A real sequence `γ` is conditionally positive definite if and only if its second forward
difference `secondDiff γ` is positive definite. -/
theorem isCPDSeq_iff_isPDSeq_secondDiff (γ : ℕ → ℝ) :
    IsCPDSeq γ ↔ IsPDSeq (secondDiff γ) := by
  rw [isCPDSeq_iff_real, isPDSeq_iff_real]
  refine ⟨fun h M d ↦ ?_, fun h N c hc ↦ ?_⟩
  · let d' : ℕ → ℝ := fun k ↦ if hk : k < M then d ⟨k, hk⟩ else 0
    let c : Fin (M + 1) → ℝ := fun i ↦ (if 0 < i.1 then d' (i.1 - 1) else 0) - d' i.1
    have hsum_c : ∑ i : Fin (M + 1), c i = 0 := by
      simp_rw [c, Finset.sum_sub_distrib]
      have ha : (∑ i : Fin (M + 1), if 0 < i.1 then d' (i.1 - 1) else 0) =
          ∑ r : Fin M, d r := by
        rw [Fin.sum_univ_succ]; simp [d']
      have hb : (∑ i : Fin (M + 1), d' i.1) = ∑ r : Fin M, d r := by
        rw [Fin.sum_univ_castSucc]; simp [d']
      rw [ha, hb, sub_self]
    rw [hankel_secondDiff_eq_hankel_ext]
    exact h (M + 1) c hsum_c
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hN)
      let c' : ℕ → ℝ := fun k ↦ if hk : k < M + 1 then c ⟨k, hk⟩ else 0
      let d : Fin M → ℝ := fun r ↦ -∑ k ∈ Finset.range (r.1 + 1), c' k
      let d' : ℕ → ℝ := fun k ↦ if hk : k < M then d ⟨k, hk⟩ else 0
      have hc_eq : ∀ k (hk : k < M + 1), c' k = c ⟨k, hk⟩ := fun k hk ↦ by
        dsimp [c']; split_ifs; rfl
      have hc_diff : ∀ i : Fin (M + 1), c i =
          (if 0 < i.1 then d' (i.1 - 1) else 0) - d' i.1 := by
        intro i
        rcases eq_or_ne i.1 0 with hi0 | hi_pos
        · have hi_zero : i = 0 := Fin.ext hi0
          subst hi_zero
          by_cases hM : 0 < M
          · simp [d', d, c', hM]
          · have hM0 : M = 0 := by omega
            subst hM0
            simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, d', ↓reduceDIte, sub_self]
            simpa using hc
        · have hi_gt : 0 < i.1 := Nat.pos_of_ne_zero hi_pos
          have hi_pred : i.1 - 1 < M := by omega
          by_cases hiM : i.1 < M
          · simp only [hi_gt, ↓reduceIte, d', hi_pred, ↓reduceDIte, hiM, d]
            rw [show i.1 - 1 + 1 = i.1 by omega, Finset.sum_range_succ, hc_eq i.1 i.2]
            have hfc : c ⟨i.1, i.2⟩ = c i := rfl
            rw [hfc]; ring
          · have hi_last : i.1 = M := by omega
            simp only [hi_gt, ↓reduceIte, d', hi_pred, ↓reduceDIte, hiM, sub_zero, d]
            rw [show i.1 - 1 + 1 = M by omega]
            have htot : (∑ k ∈ Finset.range M, c' k) + c i = 0 := by
              rw [← hc, Fin.sum_univ_castSucc]
              have hlast : (Fin.last M : Fin (M + 1)) = i := Fin.ext hi_last.symm
              rw [hlast]
              congr 1
              rw [Finset.sum_range]
              exact Finset.sum_congr rfl fun k _ ↦ hc_eq k.1 (Nat.lt_succ_of_lt k.2)
            linarith
      have hrew : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), γ (i.1 + j.1) * c i * c j) =
          ∑ r : Fin M, ∑ s : Fin M, secondDiff γ (r.1 + s.1) * d r * d s := by
        rw [hankel_secondDiff_eq_hankel_ext]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hc_diff i, hc_diff j]
      rw [hrew]
      exact h M d

/-- Scaling criterion for positive definiteness: if `n ↦ α ^ (2 * n) * γ n` is conditionally
positive definite for every `α > 0`, then `γ` is positive definite. -/
theorem isPDSeq_of_forall_isCPDSeq_mul_pow {γ : ℕ → ℝ}
    (h : ∀ α : ℝ, 0 < α → IsCPDSeq (fun n ↦ α ^ (2 * n) * γ n)) : IsPDSeq γ := by
  rw [isPDSeq_iff_real]
  intro N c
  let p : ℝ → ℝ := fun α ↦
    ∑ i : Fin N, ∑ j : Fin N,
      (α ^ 4 * γ (i.1 + j.1 + 2) - 2 * α ^ 2 * γ (i.1 + j.1 + 1) + γ (i.1 + j.1)) * c i * c j
  have hp_nonneg : ∀ α : ℝ, 0 < α → 0 ≤ p α := fun α hα ↦ by
    have hpd := (isPDSeq_iff_real _).mp ((isCPDSeq_iff_isPDSeq_secondDiff _).mp (h α hα)) N
      (fun i ↦ α⁻¹ ^ (2 * i.1) * c i)
    refine hpd.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [secondDiff_apply]
    have hpow_base : α ^ (2 * i.1) * α ^ (2 * j.1) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) = 1 := by
      calc α ^ (2 * i.1) * α ^ (2 * j.1) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))
          = (α ^ (2 * i.1) * α⁻¹ ^ (2 * i.1)) * (α ^ (2 * j.1) * α⁻¹ ^ (2 * j.1)) := by ring
        _ = (α * α⁻¹) ^ (2 * i.1) * (α * α⁻¹) ^ (2 * j.1) := by rw [← mul_pow, ← mul_pow]
        _ = 1 := by simp [mul_inv_cancel₀ hα.ne']
    have hpow2 : α ^ (2 * (i.1 + j.1 + 2)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) = α ^ 4 := by
      rw [show 2 * (i.1 + j.1 + 2) = (2 * i.1 + 2 * j.1) + 4 by omega, pow_add, pow_add]
      calc α ^ (2 * i.1) * α ^ (2 * j.1) * α ^ 4 * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))
          = (α ^ (2 * i.1) * α ^ (2 * j.1) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))) * α ^ 4 := by
              ring
        _ = α ^ 4 := by rw [hpow_base, one_mul]
    have hpow1 : α ^ (2 * (i.1 + j.1 + 1)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) = α ^ 2 := by
      rw [show 2 * (i.1 + j.1 + 1) = (2 * i.1 + 2 * j.1) + 2 by omega, pow_add, pow_add]
      calc α ^ (2 * i.1) * α ^ (2 * j.1) * α ^ 2 * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))
          = (α ^ (2 * i.1) * α ^ (2 * j.1) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))) * α ^ 2 := by
              ring
        _ = α ^ 2 := by rw [hpow_base, one_mul]
    have hpow0 : α ^ (2 * (i.1 + j.1)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) = 1 := by
      rw [mul_add, pow_add]; exact hpow_base
    calc (α ^ (2 * (i.1 + j.1 + 2)) * γ (i.1 + j.1 + 2) -
            2 * (α ^ (2 * (i.1 + j.1 + 1)) * γ (i.1 + j.1 + 1)) +
            α ^ (2 * (i.1 + j.1)) * γ (i.1 + j.1)) * (α⁻¹ ^ (2 * i.1) * c i) *
          (α⁻¹ ^ (2 * j.1) * c j)
        = (α ^ (2 * (i.1 + j.1 + 2)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) * γ (i.1 + j.1 + 2) -
            2 * (α ^ (2 * (i.1 + j.1 + 1)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1))) *
              γ (i.1 + j.1 + 1) +
            α ^ (2 * (i.1 + j.1)) * (α⁻¹ ^ (2 * i.1) * α⁻¹ ^ (2 * j.1)) * γ (i.1 + j.1)) *
          c i * c j := by ring
      _ = (α ^ 4 * γ (i.1 + j.1 + 2) - 2 * α ^ 2 * γ (i.1 + j.1 + 1) + γ (i.1 + j.1)) *
            c i * c j := by rw [hpow2, hpow1, hpow0, one_mul]
  have hp_cont : Continuous p := by fun_prop
  have hp0 : 0 ≤ p 0 :=
    ge_of_tendsto (hp_cont.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun n ↦ hp_nonneg (1 / ((n : ℝ) + 1)) (by positivity))
  simpa [p] using hp0

end PDAndCPD

/-! ### Stieltjes moment sequences on `ℝ≥0` and compact determinacy -/

section StieltjesMomentNNReal

/-- A real sequence `γ : ℕ → ℝ` is a **Stieltjes moment sequence** if there exists a finite Borel
measure `μ` on `ℝ≥0` such that `(x : ℝ) ^ n` is `μ`-integrable and `∫ x, (x : ℝ) ^ n ∂μ = γ n`
for all `n : ℕ`. -/
def IsStieltjesMomentSeq (γ : ℕ → ℝ) : Prop :=
  ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧
    ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ ∧ ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ = γ n

theorem isStieltjesMomentSeq_def (γ : ℕ → ℝ) :
    IsStieltjesMomentSeq γ =
      (∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧
        ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ ∧ ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ = γ n) := by
  rfl

@[simp, grind =]
theorem isStieltjesMomentSeq_iff (γ : ℕ → ℝ) :
    IsStieltjesMomentSeq γ ↔
      ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧
        ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ ∧ ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ = γ n :=
  Iff.rfl

/-- **Stieltjes's moment theorem on `ℝ≥0`**: a sequence `γ : ℕ → ℝ` is a Stieltjes moment sequence
if and only if both `γ` and `n ↦ γ (n + 1)` are positive definite. -/
theorem isStieltjesMomentSeq_iff_isPDSeq (γ : ℕ → ℝ) :
    IsStieltjesMomentSeq γ ↔ IsPDSeq γ ∧ IsPDSeq (fun n ↦ γ (n + 1)) := by
  rw [isPDSeq_iff_real, isPDSeq_iff_real, isStieltjesMomentSeq_iff]
  have hR : (∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ σ (Set.Iio 0) = 0 ∧
      ∀ m : ℕ, Integrable (fun u : ℝ ↦ u ^ m) σ ∧ ∫ u : ℝ, u ^ m ∂σ = γ m) ↔
      (∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ j : Fin N, ∑ k : Fin N, γ (j.1 + k.1) * c j * c k) ∧
      (∀ (N : ℕ) (c : Fin N → ℝ),
        0 ≤ ∑ j : Fin N, ∑ k : Fin N, γ (j.1 + k.1 + 1) * c j * c k) := by
    convert exists_measure_Ici_stieltjes_moments_iff (s := γ) using 4
  rw [← hR]
  constructor
  · rintro ⟨μ, hμfin, hμmom⟩
    refine ⟨μ.map ((↑) : ℝ≥0 → ℝ), inferInstance, ?_, fun m ↦ ?_⟩
    · rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio]
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Iio 0 = ∅ := by
        ext x; simp
      simp [hpre]
    · have hae : AEMeasurable ((↑) : ℝ≥0 → ℝ) μ := NNReal.continuous_coe.measurable.aemeasurable
      refine ⟨(integrable_map_measure (continuous_pow m).aestronglyMeasurable hae).mpr
        (hμmom m).1, ?_⟩
      rw [integral_map hae (continuous_pow m).aestronglyMeasurable]
      exact (hμmom m).2
  · rintro ⟨σ, hσfin, hσneg, hσmom⟩
    refine ⟨σ.map Real.toNNReal, inferInstance, fun m ↦ ?_⟩
    have hae : AEMeasurable Real.toNNReal σ := continuous_real_toNNReal.measurable.aemeasurable
    have hae_eq : (fun u : ℝ ↦ (u.toNNReal : ℝ) ^ m) =ᵐ[σ] fun u : ℝ ↦ u ^ m := by
      have hae0 : ∀ᵐ u ∂σ, 0 ≤ u := by
        rw [ae_iff]
        rwa [show {u : ℝ | ¬ 0 ≤ u} = Set.Iio 0 by ext u; simp]
      filter_upwards [hae0] with u hu
      rw [Real.coe_toNNReal u hu]
    have hint : Integrable (fun u : ℝ ↦ (u.toNNReal : ℝ) ^ m) σ := (hσmom m).1.congr hae_eq.symm
    have hcomp_eq : (fun x : ℝ≥0 ↦ (x : ℝ) ^ m) = (fun y : ℝ≥0 ↦ ((y : ℝ) ^ m)) := rfl
    refine ⟨(integrable_map_measure
      ((continuous_pow m).comp NNReal.continuous_coe).aestronglyMeasurable hae).mpr hint, ?_⟩
    rw [show (fun x : ℝ≥0 ↦ (x : ℝ) ^ m) = (fun u : ℝ ↦ u ^ m) ∘ ((↑) : ℝ≥0 → ℝ) from rfl,
      integral_map hae ((continuous_pow m).comp NNReal.continuous_coe).aestronglyMeasurable]
    change ∫ a : ℝ, (a.toNNReal : ℝ) ^ m ∂σ = γ m
    rw [integral_congr_ae hae_eq]
    exact (hσmom m).2

/-- Exponential-growth moment bound forces a finite Borel measure on `ℝ≥0` to be supported in
`[0, R]`. -/
theorem measure_Ioi_eq_zero_of_integral_pow_le {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {C : ℝ} {R : ℝ≥0} (hR : ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ ∧
      ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ ≤ C * (R : ℝ) ^ n) :
    μ (Set.Ioi R) = 0 := by
  have hstep : ∀ k : ℕ, μ (Set.Ici (R + (1 / ((k : ℝ≥0) + 1)))) = 0 := fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set S : Set ℝ≥0 := Set.Ici (R + (1 / ((k : ℝ≥0) + 1)))
    have hSm : MeasurableSet S := measurableSet_Ici
    have hle : ∀ n : ℕ, ((R : ℝ) + ε) ^ n * μ.real S ≤ C * (R : ℝ) ^ n := fun n ↦ by
      have hmark : ((R : ℝ) + ε) ^ n * μ.real S ≤ ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ := by
        have h1 : ∀ x ∈ S, ((R : ℝ) + ε) ^ n ≤ (x : ℝ) ^ n := fun x hx ↦ by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have hx' : R + 1 / ((k : ℝ≥0) + 1) ≤ x := hx
          have hx'' : (R : ℝ) + 1 / ((k : ℝ) + 1) ≤ (x : ℝ) := by exact_mod_cast hx'
          exact hx''
        have hset : ((R : ℝ) + ε) ^ n * μ.real S ≤ ∫ x in S, (x : ℝ) ^ n ∂μ := by
          simpa [Measure.real, smul_eq_mul, mul_comm] using
            setIntegral_ge_of_const_le hSm (measure_ne_top μ S) h1 (hR n).1.integrableOn
        exact hset.trans (setIntegral_le_integral (hR n).1 (ae_of_all _ fun x ↦ pow_nonneg x.2 n))
      exact hmark.trans (hR n).2
    have hdiv_tend : Tendsto (fun n : ℕ ↦ ((R : ℝ) / ((R : ℝ) + ε)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg R.2 (by positivity))
        ((div_lt_one (by positivity)).mpr (by linarith))
    have hmul_tend : Tendsto (fun n : ℕ ↦ C * ((R : ℝ) / ((R : ℝ) + ε)) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdiv_tend.const_mul C
    have hreal_le : ∀ n : ℕ, μ.real S ≤ C * ((R : ℝ) / ((R : ℝ) + ε)) ^ n := fun n ↦ by
      have hpos : 0 < ((R : ℝ) + ε) ^ n := pow_pos (by positivity) n
      calc μ.real S = (((R : ℝ) + ε) ^ n * μ.real S) / ((R : ℝ) + ε) ^ n := by
            field_simp [hpos.ne']
        _ ≤ (C * (R : ℝ) ^ n) / ((R : ℝ) + ε) ^ n :=
            div_le_div_of_nonneg_right (hle n) hpos.le
        _ = C * ((R : ℝ) / ((R : ℝ) + ε)) ^ n := by rw [div_pow, mul_div_assoc]
    have hreal0 : μ.real S ≤ 0 := ge_of_tendsto' hmul_tend hreal_le
    have hreal_eq : μ.real S = 0 := le_antisymm hreal0 measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ S)).mp hreal_eq
  have hcov : Set.Ioi R ⊆ ⋃ k : ℕ, Set.Ici (R + (1 / ((k : ℝ≥0) + 1))) := fun x hx ↦ by
    have hxR : (R : ℝ) < (x : ℝ) := hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hxR)
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change (R : ℝ) + 1 / ((k : ℝ) + 1) ≤ (x : ℝ)
    linarith
  exact measure_mono_null hcov (measure_iUnion_null hstep)

/-- Consequently, a finite Borel measure on `ℝ≥0` satisfying `∫ x^n ≤ C R^n` is supported in
`Set.Icc 0 R`. -/
theorem measure_Icc_compl_eq_zero_of_integral_pow_le {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {C : ℝ} {R : ℝ≥0} (hR : ∀ n : ℕ, Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) μ ∧
      ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ ≤ C * (R : ℝ) ^ n) :
    μ (Set.Icc 0 R)ᶜ = 0 := by
  have heq : (Set.Icc (0 : ℝ≥0) R)ᶜ = Set.Ioi R := by
    ext x; simp [Set.mem_Icc, not_le]
  rw [heq]
  exact measure_Ioi_eq_zero_of_integral_pow_le hR

end StieltjesMomentNNReal

end MomentSequence

namespace MeasureTheory.Measure

/-- **Compact moment determinacy on `ℝ≥0`**: two finite Borel measures on `ℝ≥0` supported on a
common compact set `K` and sharing all moments `∫ (x : ℝ) ^ n` are equal. -/
theorem ext_of_forall_integral_pow_eq_of_support_nnreal {K : Set ℝ≥0} (hK : IsCompact K)
    {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (hmom : ∀ n : ℕ, ∫ x : ℝ≥0, (x : ℝ) ^ n ∂μ = ∫ x : ℝ≥0, (x : ℝ) ^ n ∂ν) :
    μ = ν := by
  let coeR : ℝ≥0 → ℝ := (↑)
  have hcoe_inj : Function.Injective coeR := NNReal.coe_injective
  have hcoe_emb : MeasurableEmbedding coeR :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hK' : IsCompact (coeR '' K) := hK.image NNReal.continuous_coe
  have hpre : coeR ⁻¹' (coeR '' K)ᶜ = Kᶜ := by
    ext x; simp [hcoe_inj.mem_set_image]
  have hμ' : (μ.map coeR) (coeR '' K)ᶜ = 0 := by
    rw [Measure.map_apply hcoe_emb.measurable hK'.isClosed.measurableSet.compl, hpre, hμ]
  have hν' : (ν.map coeR) (coeR '' K)ᶜ = 0 := by
    rw [Measure.map_apply hcoe_emb.measurable hK'.isClosed.measurableSet.compl, hpre, hν]
  have hmom' : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂(μ.map coeR) = ∫ x : ℝ, x ^ n ∂(ν.map coeR) := fun n ↦ by
    rw [hcoe_emb.integral_map, hcoe_emb.integral_map]
    exact hmom n
  have hmap_eq : μ.map coeR = ν.map coeR :=
    TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support hK' hμ' hν' hmom'
  exact hcoe_emb.map_injective hmap_eq

end MeasureTheory.Measure

namespace MomentSequence

/-! ### The Lévy–Khintchine polynomials `Q_n` and second-difference telescoping -/

section CPDPolyQ

/-- The Lévy–Khintchine polynomial `Q_n ∈ ℝ[X]`, given by `0` for `n = 0, 1` and
`∑_{j=0}^{n-2} (n - j - 1) X^j` for `n ≥ 2`. -/
def cpdPolyQ (n : ℕ) : ℝ[X] :=
  if n < 2 then 0 else ∑ j ∈ Finset.range (n - 1), C ((n - j - 1 : ℕ) : ℝ) * X ^ j

theorem cpdPolyQ_def (n : ℕ) :
    cpdPolyQ n =
      if n < 2 then 0 else ∑ j ∈ Finset.range (n - 1), C ((n - j - 1 : ℕ) : ℝ) * X ^ j := by
  rfl

@[simp] theorem cpdPolyQ_zero : cpdPolyQ 0 = 0 := by simp [cpdPolyQ_def]

@[simp] theorem cpdPolyQ_one : cpdPolyQ 1 = 0 := by simp [cpdPolyQ_def]

theorem cpdPolyQ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    cpdPolyQ n = ∑ j ∈ Finset.range (n - 1), C ((n - j - 1 : ℕ) : ℝ) * X ^ j := by
  simp [cpdPolyQ_def, not_lt.mpr hn]

@[simp]
theorem cpdPolyQ_two : cpdPolyQ 2 = 1 := by
  simp [cpdPolyQ_of_two_le (le_refl 2)]

theorem cpdPolyQ_eval_nonneg {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (cpdPolyQ n).eval x := by
  rw [cpdPolyQ_def]
  split_ifs
  · simp
  · rw [← coe_evalRingHom, map_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx j)

/-- Exact polynomial identity `(X - 1)^2 * Q_n = X^n - 1 - n (X - 1)` for every `n : ℕ`. -/
theorem mul_sq_sub_one_cpdPolyQ (n : ℕ) :
    (X - 1) ^ 2 * cpdPolyQ n = X ^ n - 1 - (n : ℝ[X]) * (X - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · have hrec : cpdPolyQ (n + 2) - cpdPolyQ (n + 1) = ∑ j ∈ Finset.range (n + 1), X ^ j := by
        rw [cpdPolyQ_of_two_le (by omega)]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [cpdPolyQ_of_two_le (by omega), show n + 2 - 1 = (n + 1 - 1) + 1 by omega,
            Finset.sum_range_succ, show n + 1 - 1 = n by omega,
            show n + 2 - n - 1 = 1 by omega, Nat.cast_one, map_one, one_mul]
          rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
          have hsub : ∀ j ∈ Finset.range n,
              C (((n + 2 - j - 1 : ℕ) : ℝ)) * X ^ j - C (((n + 1 - j - 1 : ℕ) : ℝ)) * X ^ j =
                X ^ j := fun j hj ↦ by
            have hj' : j < n := Finset.mem_range.mp hj
            have hcast : ((n + 2 - j - 1 : ℕ) : ℝ) - ((n + 1 - j - 1 : ℕ) : ℝ) = 1 := by
              have h1 : n + 2 - j - 1 = (n + 1 - j - 1) + 1 := by omega
              rw [h1, Nat.cast_succ]; ring
            calc C (((n + 2 - j - 1 : ℕ) : ℝ)) * X ^ j -
                  C (((n + 1 - j - 1 : ℕ) : ℝ)) * X ^ j
                = C (((n + 2 - j - 1 : ℕ) : ℝ) - ((n + 1 - j - 1 : ℕ) : ℝ)) * X ^ j := by
                    rw [map_sub, sub_mul]
              _ = X ^ j := by rw [hcast, map_one, one_mul]
          rw [Finset.sum_congr rfl hsub, Finset.sum_range_succ]
      have hgeom : (X - 1 : ℝ[X]) * ∑ j ∈ Finset.range (n + 1), X ^ j = X ^ (n + 1) - 1 := by
        rw [mul_comm]; exact geom_sum_mul X (n + 1)
      have h1 : ((n + 1 : ℕ) : ℝ[X]) = (n : ℝ[X]) + 1 := by push_cast; rfl
      have h2 : ((n + 2 : ℕ) : ℝ[X]) = (n : ℝ[X]) + 2 := by push_cast; rfl
      calc (X - 1) ^ 2 * cpdPolyQ (n + 2)
          = (X - 1) ^ 2 * cpdPolyQ (n + 1) +
              (X - 1) ^ 2 * (cpdPolyQ (n + 2) - cpdPolyQ (n + 1)) := by ring
        _ = (X ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℝ[X]) * (X - 1)) +
              (X - 1) * ((X - 1) * ∑ j ∈ Finset.range (n + 1), X ^ j) := by
              rw [ih, hrec, sq, mul_assoc]
        _ = (X ^ (n + 1) - 1 - ((n : ℝ[X]) + 1) * (X - 1)) +
              (X - 1) * (X ^ (n + 1) - 1) := by rw [hgeom, h1]
        _ = X ^ (n + 2) - 1 - ((n + 2 : ℕ) : ℝ[X]) * (X - 1) := by
              rw [h2, pow_succ]; ring

/-- Closed-form formula `(Q_n)(x) = (x^n - 1 - n(x - 1)) / (x - 1)^2` for `x ≠ 1`. -/
theorem cpdPolyQ_eval_eq_div (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (cpdPolyQ n).eval x = (x ^ n - 1 - (n : ℝ) * (x - 1)) / (x - 1) ^ 2 := by
  have hsq : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval x) (mul_sq_sub_one_cpdPolyQ n)
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_natCast] at hev
  exact (eq_div_iff hsq).mpr (by rw [mul_comm]; exact hev)

/-- Second forward difference of `n ↦ (Q_n)(x)` equals `x ^ n`. -/
theorem secondDiff_cpdPolyQ (n : ℕ) (x : ℝ) :
    (cpdPolyQ (n + 2)).eval x - 2 * (cpdPolyQ (n + 1)).eval x + (cpdPolyQ n).eval x = x ^ n := by
  have hpoly : cpdPolyQ (n + 2) - 2 * cpdPolyQ (n + 1) + cpdPolyQ n = X ^ n := by
    have hmul : (X - 1) ^ 2 * (cpdPolyQ (n + 2) - 2 * cpdPolyQ (n + 1) + cpdPolyQ n) =
        (X - 1) ^ 2 * X ^ n := by
      calc (X - 1) ^ 2 * (cpdPolyQ (n + 2) - 2 * cpdPolyQ (n + 1) + cpdPolyQ n)
          = (X - 1) ^ 2 * cpdPolyQ (n + 2) - 2 * ((X - 1) ^ 2 * cpdPolyQ (n + 1)) +
              (X - 1) ^ 2 * cpdPolyQ n := by ring
        _ = (X ^ (n + 2) - 1 - ((n + 2 : ℕ) : ℝ[X]) * (X - 1)) -
              2 * (X ^ (n + 1) - 1 - ((n + 1 : ℕ) : ℝ[X]) * (X - 1)) +
              (X ^ n - 1 - (n : ℝ[X]) * (X - 1)) := by
              rw [mul_sq_sub_one_cpdPolyQ, mul_sq_sub_one_cpdPolyQ, mul_sq_sub_one_cpdPolyQ]
        _ = (X - 1) ^ 2 * X ^ n := by
              push_cast; rw [pow_succ, pow_succ]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero (1 : ℝ))) hmul
  simpa using congrArg (fun p : ℝ[X] ↦ p.eval x) hpoly

/-- Discrete Taylor / Lévy–Khintchine telescoping identity for an arbitrary sequence `γ : ℕ → ℝ`. -/
theorem eq_add_mul_add_sum_cpdPolyQ_secondDiff (γ : ℕ → ℝ) :
    ∀ n : ℕ, γ n = γ 0 + (n : ℝ) * (γ 1 - γ 0) +
      if n < 2 then 0 else ∑ j ∈ Finset.range (n - 1), ((n - j - 1 : ℕ) : ℝ) * secondDiff γ j := by
  intro n
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hsec : γ (n + 2) = 2 * γ (n + 1) - γ n + secondDiff γ n := by
        simp [secondDiff_apply]
      rw [hsec, ih1, ih0]
      rcases n with _ | n
      · simp; ring
      · simp only [show ¬ (n + 1 + 2 < 2) by omega, show ¬ (n + 1 + 1 < 2) by omega, ↓reduceIte]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [Finset.sum_range_succ]; ring
        · simp only [show ¬ (n + 1 < 2) by omega, ↓reduceIte]
          rw [show n + 1 + 2 - 1 = (n + 1) + 1 by omega, show n + 1 + 1 - 1 = n + 1 by omega,
            show n + 1 - 1 = n by omega, Finset.sum_range_succ (fun j ↦
              ((n + 1 + 2 - j - 1 : ℕ) : ℝ) * secondDiff γ j) (n + 1),
            show n + 1 + 2 - (n + 1) - 1 = 1 by omega, Nat.cast_one, one_mul]
          have hsum_comb :
              2 * ∑ j ∈ Finset.range (n + 1), ((n + 1 + 1 - j - 1 : ℕ) : ℝ) * secondDiff γ j -
                ∑ j ∈ Finset.range n, ((n + 1 - j - 1 : ℕ) : ℝ) * secondDiff γ j =
              ∑ j ∈ Finset.range (n + 1), ((n + 1 + 2 - j - 1 : ℕ) : ℝ) * secondDiff γ j := by
            rw [Finset.sum_range_succ (fun j ↦ ((n + 1 + 1 - j - 1 : ℕ) : ℝ) * secondDiff γ j) n,
              Finset.sum_range_succ (fun j ↦ ((n + 1 + 2 - j - 1 : ℕ) : ℝ) * secondDiff γ j) n,
              mul_add, Finset.mul_sum, add_sub_right_comm, ← Finset.sum_sub_distrib]
            have hpt : ∀ j ∈ Finset.range n,
                2 * (((n + 1 + 1 - j - 1 : ℕ) : ℝ) * secondDiff γ j) -
                  ((n + 1 - j - 1 : ℕ) : ℝ) * secondDiff γ j =
                ((n + 1 + 2 - j - 1 : ℕ) : ℝ) * secondDiff γ j := fun j hj ↦ by
              have hj' : j < n := Finset.mem_range.mp hj
              have hcast : 2 * ((n + 1 + 1 - j - 1 : ℕ) : ℝ) - ((n + 1 - j - 1 : ℕ) : ℝ) =
                  ((n + 1 + 2 - j - 1 : ℕ) : ℝ) := by
                have h1 : n + 1 + 1 - j - 1 = n - j + 1 := by omega
                have h2 : n + 1 - j - 1 = n - j := by omega
                have h3 : n + 1 + 2 - j - 1 = n - j + 2 := by omega
                rw [h1, h2, h3]; push_cast; ring
              rw [← mul_assoc, ← sub_mul, hcast]
            rw [Finset.sum_congr rfl hpt]
            have ha : n + 1 + 1 - n - 1 = 1 := by omega
            have hb : n + 1 + 2 - n - 1 = 2 := by omega
            rw [ha, hb]; push_cast; ring
          have hlin : 2 * (γ 0 + ((n + 1 + 1 : ℕ) : ℝ) * (γ 1 - γ 0)) -
              (γ 0 + ((n + 1 : ℕ) : ℝ) * (γ 1 - γ 0)) =
              γ 0 + ((n + 1 + 2 : ℕ) : ℝ) * (γ 1 - γ 0) := by
            push_cast; ring
          linarith

end CPDPolyQ

end MomentSequence
