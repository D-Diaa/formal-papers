module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Non-Increasing Piecewise-Affine Breakpoints

This module establishes the finite breakpoint decomposition and complete nonnegative minimizer
characterization for upper envelopes of finite families of non-increasing affine functions on
$[0, \infty)$ that are bounded below by a horizontal line (Gal's one-dimensional parametric
right-hand-side breakpoint structure).

## Main declarations

* `LinearProgramming.minimizer_iff_of_nonincreasing_pwl_breakpoints`: characterization of
  nonnegative minimizers of $x \mapsto f(x) + q x$ on $[0, \infty)$ across all four slope
  regimes ($q \in (q_{k-1}, q_k)$, $q > q_K$, $q = q_k$, and $q = 0$) from a threshold-slope
  and breakpoint representation.
* `LinearProgramming.exists_nonincreasing_pwl_breakpoints`: constructive strong-induction
  existence of finitely many strictly increasing threshold slopes $0 = q_0 < q_1 < \dots < q_K$,
  strictly decreasing breakpoints $x_0 > x_1 > \dots > x_K = 0$, and intercepts $s_0, \dots, s_K$
  representing $f(x) = \max_{(a, b) \in J} (a x + b)$ on $[0, \infty)$ whenever $a \le 0$ for
  all $(a, b) \in J$ and $a = 0$ for at least one $(a, b) \in J$.
* `LinearProgramming.nonincreasing_pwl_oneBreakpoint_witness` and
  `LinearProgramming.not_bddBelow_strictly_decreasing_pwl`: concrete non-vacuity and sharpness
  witnesses.
-/

public section

namespace LinearProgramming

/-! ### 1D Non-increasing Bounded-Below Piecewise-Affine Minimization (Gal's Breakpoints) -/

section GalOneDimBreakpoints

private lemma tilted_xTh_le_of_qTh_le
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hqMono : StrictMono qTh) (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    {q : ℝ} {i j : Fin (K + 1)} (hij : i ≤ j) (hqj : qTh j ≤ q) :
    f (xTh j) + q * xTh j ≤ f (xTh i) + q * xTh i := by
  induction j using Fin.induction with
  | zero =>
    have hi0 : i = 0 := Fin.le_zero_iff.mp hij
    subst hi0
    exact le_rfl
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hqk : qTh k.castSucc ≤ q := (hqMono Fin.castSucc_lt_succ).le.trans hqj
      have hstep : f (xTh k.succ) + q * xTh k.succ ≤
          f (xTh k.castSucc) + q * xTh k.castSucc := by
        have hxle : xTh k.succ ≤ xTh k.castSucc := (hxAnti Fin.castSucc_lt_succ).le
        have h1 : f (xTh k.succ) = -qTh k.succ * xTh k.succ + sTh k.succ :=
          hseg k (xTh k.succ) ⟨le_rfl, hxle⟩
        have h2 : f (xTh k.castSucc) = -qTh k.succ * xTh k.castSucc + sTh k.succ :=
          hseg k (xTh k.castSucc) ⟨hxle, le_rfl⟩
        rw [h1, h2]
        have hslope : 0 ≤ q - qTh k.succ := sub_nonneg.mpr hqj
        nlinarith
      exact hstep.trans (ih hik hqk)

private lemma tilted_xTh_le_of_le_qTh
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    {q : ℝ} {i j : Fin (K + 1)} (hij : i ≤ j)
    (hqi : ∀ k : Fin K, i ≤ k.castSucc → k.succ ≤ j → q ≤ qTh k.succ) :
    f (xTh i) + q * xTh i ≤ f (xTh j) + q * xTh j := by
  induction j using Fin.induction with
  | zero =>
    have hi0 : i = 0 := Fin.le_zero_iff.mp hij
    subst hi0
    exact le_rfl
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hqk : q ≤ qTh k.succ := hqi k hik le_rfl
      have hstep : f (xTh k.castSucc) + q * xTh k.castSucc ≤
          f (xTh k.succ) + q * xTh k.succ := by
        have hxle : xTh k.succ ≤ xTh k.castSucc := (hxAnti Fin.castSucc_lt_succ).le
        have h1 : f (xTh k.succ) = -qTh k.succ * xTh k.succ + sTh k.succ :=
          hseg k (xTh k.succ) ⟨le_rfl, hxle⟩
        have h2 : f (xTh k.castSucc) = -qTh k.succ * xTh k.castSucc + sTh k.succ :=
          hseg k (xTh k.castSucc) ⟨hxle, le_rfl⟩
        rw [h1, h2]
        have hslope : q - qTh k.succ ≤ 0 := sub_nonpos.mpr hqk
        nlinarith
      exact (ih hik fun m hm1 hm2 ↦ hqi m hm1 (hm2.trans (Fin.castSucc_lt_succ (i := k)).le)).trans
        hstep

private lemma tilted_xTh_lt_of_qTh_lt
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hqMono : StrictMono qTh) (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    {q : ℝ} {i j : Fin (K + 1)} (hij : i < j) (hqj : qTh j < q) :
    f (xTh j) + q * xTh j < f (xTh i) + q * xTh i := by
  have hj_pos : 0 < j.1 := by
    rw [Fin.lt_def] at hij
    omega
  let k : Fin K := ⟨j.1 - 1, by omega⟩
  have hk_succ : k.succ = j := Fin.ext (by simp [k]; omega)
  have hik : i ≤ k.castSucc := Fin.le_def.mpr (by rw [Fin.lt_def] at hij; simp [k]; omega)
  have hqk : qTh k.castSucc ≤ q := (hqMono Fin.castSucc_lt_succ).le.trans (hk_succ ▸ hqj.le)
  have hstep : f (xTh j) + q * xTh j < f (xTh k.castSucc) + q * xTh k.castSucc := by
    rw [← hk_succ]
    have hxle : xTh k.succ ≤ xTh k.castSucc := (hxAnti Fin.castSucc_lt_succ).le
    have hxlt : xTh k.succ < xTh k.castSucc := hxAnti Fin.castSucc_lt_succ
    have h1 : f (xTh k.succ) = -qTh k.succ * xTh k.succ + sTh k.succ :=
      hseg k (xTh k.succ) ⟨le_rfl, hxle⟩
    have h2 : f (xTh k.castSucc) = -qTh k.succ * xTh k.castSucc + sTh k.succ :=
      hseg k (xTh k.castSucc) ⟨hxle, le_rfl⟩
    rw [h1, h2]
    have hslope : 0 < q - qTh k.succ := sub_pos.mpr (hk_succ ▸ hqj)
    nlinarith
  exact hstep.trans_le (tilted_xTh_le_of_qTh_le hqMono hxAnti hseg hik hqk)

private lemma tilted_xTh_lt_of_lt_qTh
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    {q : ℝ} {i j : Fin (K + 1)} (hij : i < j)
    (hqi : ∀ k : Fin K, i ≤ k.castSucc → k.succ ≤ j → q < qTh k.succ) :
    f (xTh i) + q * xTh i < f (xTh j) + q * xTh j := by
  have hj_pos : 0 < j.1 := by
    rw [Fin.lt_def] at hij
    omega
  let k : Fin K := ⟨j.1 - 1, by omega⟩
  have hk_succ : k.succ = j := Fin.ext (by simp [k]; omega)
  have hik : i ≤ k.castSucc := Fin.le_def.mpr (by rw [Fin.lt_def] at hij; simp [k]; omega)
  have hqk : q < qTh k.succ := hqi k hik (hk_succ ▸ le_rfl)
  have hstep : f (xTh k.castSucc) + q * xTh k.castSucc < f (xTh j) + q * xTh j := by
    rw [← hk_succ]
    have hxle : xTh k.succ ≤ xTh k.castSucc := (hxAnti Fin.castSucc_lt_succ).le
    have hxlt : xTh k.succ < xTh k.castSucc := hxAnti Fin.castSucc_lt_succ
    have h1 : f (xTh k.succ) = -qTh k.succ * xTh k.succ + sTh k.succ :=
      hseg k (xTh k.succ) ⟨le_rfl, hxle⟩
    have h2 : f (xTh k.castSucc) = -qTh k.succ * xTh k.castSucc + sTh k.succ :=
      hseg k (xTh k.castSucc) ⟨hxle, le_rfl⟩
    rw [h1, h2]
    have hslope : q - qTh k.succ < 0 := sub_neg.mpr hqk
    nlinarith
  exact (tilted_xTh_le_of_le_qTh hxAnti hseg hik fun m hm1 hm2 ↦
    (hqi m hm1 (hm2.trans (hk_succ ▸ (Fin.castSucc_lt_succ (i := k)).le))).le).trans_lt hstep

private lemma exists_mem_Icc_of_lt_xTh_zero
    {K : ℕ} {xTh : Fin (K + 1) → ℝ}
    (hxLast : xTh (Fin.last K) = 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hylt : y < xTh 0) :
    ∃ k : Fin K, y ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) := by
  have haux : ∀ (m : ℕ) (hm : m ≤ K), xTh ⟨m, Nat.lt_succ_of_le hm⟩ ≤ y →
      ∃ k : Fin K, y ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) := by
    intro m
    induction m with
    | zero =>
      intro _ hle
      exact False.elim (hylt.not_ge hle)
    | succ m ih =>
      intro hm hle
      let k : Fin K := ⟨m, Nat.lt_of_succ_le hm⟩
      by_cases hyk : y ≤ xTh k.castSucc
      · exact ⟨k, hle, hyk⟩
      · push Not at hyk
        exact ih (Nat.le_of_succ_le hm) hyk.le
  have hxK : xTh ⟨K, Nat.lt_succ_of_le le_rfl⟩ = 0 := hxLast
  exact haux K le_rfl (by rwa [hxK])

private lemma forall_ge_zero_le_iff_mem_of_eq_and_lt
    {g : ℝ → ℝ} {S : Set ℝ} {z₀ : ℝ} {v : ℝ}
    (hz₀ : z₀ ∈ S) (hS_nonneg : ∀ z ∈ S, 0 ≤ z)
    (heq : ∀ z ∈ S, g z = v) (hlt : ∀ z : ℝ, 0 ≤ z → z ∉ S → v < g z)
    {x : ℝ} (hx : 0 ≤ x) :
    (∀ y : ℝ, 0 ≤ y → g x ≤ g y) ↔ x ∈ S := by
  refine ⟨fun hmin ↦ ?_, fun hxS y hy ↦ ?_⟩
  · by_contra hxS
    have h1 : g x ≤ g z₀ := hmin z₀ (hS_nonneg z₀ hz₀)
    have h2 : v < g x := hlt x hx hxS
    linarith [heq z₀ hz₀]
  · rw [heq x hxS]
    by_cases hyS : y ∈ S
    · exact (heq y hyS).ge
    · exact (hlt y hy hyS).le

private lemma tilted_xTh_lt_of_tail
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hq0 : qTh 0 = 0) (hqMono : StrictMono qTh) (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    (htail : ∀ x ∈ Set.Ici (xTh 0), f x = -qTh 0 * x + sTh 0)
    {q y : ℝ} {idx : Fin (K + 1)} (hidx_pos : 0 < idx) (hq_idx : qTh idx ≤ q)
    (hq1_lt : ∀ hK : 0 < K, qTh (⟨0, hK⟩ : Fin K).succ < q)
    (hy0top : xTh 0 ≤ y) :
    f (xTh idx) + q * xTh idx < f y + q * y := by
  have hK_pos : 0 < K := by
    have hlt := idx.2
    rw [Fin.lt_def, Fin.val_zero] at hidx_pos
    omega
  let k0 : Fin K := ⟨0, hK_pos⟩
  have hk0_cast : k0.castSucc = 0 := rfl
  have h1_le_idx : k0.succ ≤ idx := Fin.le_def.mpr (by
    rw [Fin.lt_def, Fin.val_zero] at hidx_pos
    simp [k0]; omega)
  have hq1 : qTh k0.succ < q := hq1_lt hK_pos
  have hq_pos : 0 < q := (hq0 ▸ hqMono (Fin.succ_pos k0)).trans hq1
  have hchain : f (xTh idx) + q * xTh idx ≤ f (xTh k0.succ) + q * xTh k0.succ :=
    tilted_xTh_le_of_qTh_le hqMono hxAnti hseg h1_le_idx hq_idx
  have hxle0 : xTh k0.succ ≤ xTh 0 := hk0_cast ▸ (hxAnti Fin.castSucc_lt_succ).le
  have hxlt0 : xTh k0.succ < xTh 0 := hk0_cast ▸ hxAnti Fin.castSucc_lt_succ
  have h1 : f (xTh k0.succ) = -qTh k0.succ * xTh k0.succ + sTh k0.succ :=
    hseg k0 (xTh k0.succ) ⟨le_rfl, hxle0⟩
  have h2 : f (xTh 0) = -qTh k0.succ * xTh 0 + sTh k0.succ :=
    hseg k0 (xTh 0) ⟨hxle0, le_rfl⟩
  have hstrict1 : f (xTh k0.succ) + q * xTh k0.succ < f (xTh 0) + q * xTh 0 := by
    rw [h1, h2]
    have hslope : 0 < q - qTh k0.succ := sub_pos.mpr hq1
    nlinarith
  have htail_y : f y = -qTh 0 * y + sTh 0 := htail y hy0top
  have htail_0 : f (xTh 0) = -qTh 0 * xTh 0 + sTh 0 := htail (xTh 0) le_rfl
  have hstep2 : f (xTh 0) + q * xTh 0 ≤ f y + q * y := by
    rw [htail_y, htail_0, hq0]
    nlinarith
  exact (hchain.trans_lt hstrict1).trans_le hstep2

/-- Complete characterization of nonnegative minimizers of $x \mapsto f(x) + q x$ on $[0, \infty)$
for any function `f : ℝ → ℝ` represented by non-increasing affine segments on
$[0 = x_K, x_{K-1}], \dots, [x_1, x_0]$ and flat tail $[x_0, \infty)$. -/
theorem minimizer_iff_of_nonincreasing_pwl_breakpoints
    {f : ℝ → ℝ} {K : ℕ} {qTh xTh sTh : Fin (K + 1) → ℝ}
    (hq0 : qTh 0 = 0) (hqMono : StrictMono qTh)
    (hxLast : xTh (Fin.last K) = 0) (hxAnti : StrictAnti xTh)
    (hseg : ∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ)
    (htail : ∀ x ∈ Set.Ici (xTh 0), f x = -qTh 0 * x + sTh 0) :
    ∀ (q : ℝ) (x : ℝ), 0 ≤ q → 0 ≤ x →
      (∀ k : Fin K, q ∈ Set.Ioo (qTh k.castSucc) (qTh k.succ) →
        ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x = xTh k.castSucc)) ∧
      (q ∈ Set.Ioi (qTh (Fin.last K)) →
        ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x = xTh (Fin.last K))) ∧
      (∀ k : Fin K, q = qTh k.succ →
        ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔
          x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc))) ∧
      (q = 0 →
        ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x ∈ Set.Ici (xTh 0))) := by
  intro q x _ hx
  have hx_nonneg : ∀ i : Fin (K + 1), 0 ≤ xTh i := fun i ↦
    hxLast ▸ hxAnti.antitone (Fin.le_last i)
  have hq_nonneg : ∀ i : Fin (K + 1), 0 ≤ qTh i := fun i ↦
    hq0 ▸ hqMono.monotone (Fin.zero_le i)
  refine ⟨fun k hq ↦ ?_, fun hq ↦ ?_, fun k hq ↦ ?_, fun hq ↦ ?_⟩
  · -- Case 1: q ∈ (qTh k.castSucc, qTh k.succ)
    rw [← Set.mem_singleton_iff]
    refine forall_ge_zero_le_iff_mem_of_eq_and_lt
      (g := fun y ↦ f y + q * y) (S := {xTh k.castSucc})
      (z₀ := xTh k.castSucc) (v := f (xTh k.castSucc) + q * xTh k.castSucc)
      rfl (fun _ hz ↦ by rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hx_nonneg k.castSucc)
      (fun _ hz ↦ by rw [Set.mem_singleton_iff] at hz; rw [hz])
      (fun y hy0 hyne ↦ ?_) hx
    rw [Set.mem_singleton_iff] at hyne
    rcases lt_or_gt_of_ne hyne with hylt | hygt
    · have hylt0 : y < xTh 0 := hylt.trans_le (hxAnti.antitone (Fin.zero_le k.castSucc))
      obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hylt0
      have hkj : k ≤ j := by
        by_contra hjk
        push Not at hjk
        have hle : j.succ ≤ k.castSucc := Fin.le_def.mpr (by
          rw [Fin.lt_def] at hjk; simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have hxle : xTh k.castSucc ≤ y := (hxAnti.antitone hle).trans hj_mem.1
        linarith
      rw [Fin.le_def] at hkj
      have hq_lt : q < qTh j.succ :=
        hq.2.trans_le (hqMono.monotone (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)))
      rcases hj_mem.2.eq_or_lt with hyeq | hy_lt
      · have hne_idx : k.castSucc ≠ j.castSucc := fun heq ↦
          hyne (hyeq.trans (congrArg xTh heq.symm))
        have hlt_idx : k.castSucc < j.castSucc :=
          lt_of_le_of_ne (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)) hne_idx
        rw [hyeq]
        exact tilted_xTh_lt_of_lt_qTh hxAnti hseg hlt_idx
          fun m hm _ ↦ hq.2.trans_le (hqMono.monotone
            (Fin.le_def.mpr (by
              rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at hm
              simp only [Fin.val_succ]; omega)))
      · have hchain : f (xTh k.castSucc) + q * xTh k.castSucc ≤
            f (xTh j.castSucc) + q * xTh j.castSucc :=
          tilted_xTh_le_of_le_qTh hxAnti hseg
            (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega))
            fun m hm _ ↦ (hq.2.trans_le (hqMono.monotone
              (Fin.le_def.mpr (by
                rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc] at hm
                simp only [Fin.val_succ]; omega)))).le
        have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
        have hseg_hi : f (xTh j.castSucc) = -qTh j.succ * xTh j.castSucc + sTh j.succ :=
          hseg j (xTh j.castSucc) ⟨(hxAnti Fin.castSucc_lt_succ).le, le_rfl⟩
        have hslope : q - qTh j.succ < 0 := sub_neg.mpr hq_lt
        have hstrict : f (xTh j.castSucc) + q * xTh j.castSucc < f y + q * y := by
          rw [hseg_y, hseg_hi]
          nlinarith
        exact hchain.trans_lt hstrict
    · by_cases hy0top : xTh 0 ≤ y
      · rcases (Fin.zero_le k.castSucc).eq_or_lt with hk0 | hkpos
        · have hqpos : 0 < q := (hq_nonneg k.castSucc).trans_lt hq.1
          have hylt0 : xTh 0 < y := by rwa [hk0]
          have htail_y : f y = -qTh 0 * y + sTh 0 := htail y hy0top
          have htail_0 : f (xTh 0) = -qTh 0 * xTh 0 + sTh 0 := htail (xTh 0) le_rfl
          rw [← hk0, htail_y, htail_0, hq0]
          nlinarith
        · exact tilted_xTh_lt_of_tail hq0 hqMono hxAnti hseg htail hkpos hq.1.le
            (fun hK ↦ (hqMono.monotone
              (Fin.le_def.mpr (by
                rw [Fin.lt_def, Fin.val_zero] at hkpos
                simp only [Fin.val_castSucc, Fin.val_succ] at hkpos ⊢; omega))).trans_lt
              hq.1)
            hy0top
      · push Not at hy0top
        obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hy0top
        have hjk : j < k := by
          by_contra hkj
          push Not at hkj
          have hxle : y ≤ xTh k.castSucc :=
            hj_mem.2.trans (hxAnti.antitone
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)))
          linarith
        have hj_le_k : j.succ ≤ k.castSucc :=
          Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have hq_gt : qTh j.succ < q := (hqMono.monotone hj_le_k).trans_lt hq.1
        rcases hj_mem.1.eq_or_lt with hyeq | hy_gt
        · have hne_idx : j.succ ≠ k.castSucc := fun heq ↦ hyne (hyeq.symm.trans (congrArg xTh heq))
          have hlt_idx : j.succ < k.castSucc := lt_of_le_of_ne hj_le_k hne_idx
          rw [← hyeq]
          exact tilted_xTh_lt_of_qTh_lt hqMono hxAnti hseg hlt_idx hq.1
        · have hchain : f (xTh k.castSucc) + q * xTh k.castSucc ≤
              f (xTh j.succ) + q * xTh j.succ :=
            tilted_xTh_le_of_qTh_le hqMono hxAnti hseg hj_le_k hq.1.le
          have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
          have hseg_lo : f (xTh j.succ) = -qTh j.succ * xTh j.succ + sTh j.succ :=
            hseg j (xTh j.succ) ⟨le_rfl, (hxAnti Fin.castSucc_lt_succ).le⟩
          have hslope : 0 < q - qTh j.succ := sub_pos.mpr hq_gt
          have hstrict : f (xTh j.succ) + q * xTh j.succ < f y + q * y := by
            rw [hseg_y, hseg_lo]
            nlinarith
          exact hchain.trans_lt hstrict
  · -- Case 2: q ∈ Set.Ioi (qTh (Fin.last K))
    rw [← Set.mem_singleton_iff]
    refine forall_ge_zero_le_iff_mem_of_eq_and_lt
      (g := fun y ↦ f y + q * y) (S := {xTh (Fin.last K)})
      (z₀ := xTh (Fin.last K)) (v := f (xTh (Fin.last K)) + q * xTh (Fin.last K))
      rfl (fun _ hz ↦ by rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hx_nonneg (Fin.last K))
      (fun _ hz ↦ by rw [Set.mem_singleton_iff] at hz; rw [hz])
      (fun y hy0 hyne ↦ ?_) hx
    rw [Set.mem_singleton_iff, hxLast] at hyne
    have hypos : 0 < y := hy0.lt_of_ne' hyne
    by_cases hy0top : xTh 0 ≤ y
    · rcases (Fin.zero_le (Fin.last K)).eq_or_lt with hK0 | hKpos
      · have hqpos : 0 < q := (hq_nonneg (Fin.last K)).trans_lt hq
        have htail_y : f y = -qTh 0 * y + sTh 0 := htail y hy0top
        have htail_0 : f (xTh 0) = -qTh 0 * xTh 0 + sTh 0 := htail (xTh 0) le_rfl
        rw [← hK0, htail_y, htail_0, hq0]
        have hx0_zero : xTh 0 = 0 := by rw [hK0]; exact hxLast
        nlinarith
      · exact tilted_xTh_lt_of_tail hq0 hqMono hxAnti hseg htail hKpos hq.le
          (fun hK ↦ (hqMono.monotone (Fin.le_last _)).trans_lt hq) hy0top
    · push Not at hy0top
      obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hy0top
      have hq_gt : qTh j.succ < q :=
        (hqMono.monotone (Fin.le_last j.succ)).trans_lt hq
      rcases hj_mem.1.eq_or_lt with hyeq | hy_gt
      · have hne_idx : j.succ ≠ Fin.last K := fun heq ↦
          hyne (hyeq.symm.trans ((congrArg xTh heq).trans hxLast))
        have hlt_idx : j.succ < Fin.last K := lt_of_le_of_ne (Fin.le_last j.succ) hne_idx
        rw [← hyeq]
        exact tilted_xTh_lt_of_qTh_lt hqMono hxAnti hseg hlt_idx hq
      · have hchain : f (xTh (Fin.last K)) + q * xTh (Fin.last K) ≤
            f (xTh j.succ) + q * xTh j.succ :=
          tilted_xTh_le_of_qTh_le hqMono hxAnti hseg (Fin.le_last j.succ) hq.le
        have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
        have hseg_lo : f (xTh j.succ) = -qTh j.succ * xTh j.succ + sTh j.succ :=
          hseg j (xTh j.succ) ⟨le_rfl, (hxAnti Fin.castSucc_lt_succ).le⟩
        have hslope : 0 < q - qTh j.succ := sub_pos.mpr hq_gt
        have hstrict : f (xTh j.succ) + q * xTh j.succ < f y + q * y := by
          rw [hseg_y, hseg_lo]
          nlinarith
        exact hchain.trans_lt hstrict
  · -- Case 3: q = qTh k.succ
    have hxle_k : xTh k.succ ≤ xTh k.castSucc := (hxAnti Fin.castSucc_lt_succ).le
    refine forall_ge_zero_le_iff_mem_of_eq_and_lt
      (g := fun y ↦ f y + q * y) (S := Set.Icc (xTh k.succ) (xTh k.castSucc))
      (z₀ := xTh k.succ) (v := sTh k.succ)
      ⟨le_rfl, hxle_k⟩
      (fun z hz ↦ (hx_nonneg k.succ).trans hz.1)
      (fun z hz ↦ by rw [hseg k z hz, hq]; ring)
      (fun y hy0 hy_not ↦ ?_) hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_not
    rcases hy_not with hylt | hygt
    · have hylt0 : y < xTh 0 :=
        hylt.trans_le (hxAnti.antitone (Fin.zero_le k.succ))
      obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hylt0
      have hkj : k < j := by
        by_contra hjk
        push Not at hjk
        have hxle : xTh k.succ ≤ y :=
          (hxAnti.antitone (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega))).trans hj_mem.1
        linarith
      rw [Fin.lt_def] at hkj
      have hq_lt : q < qTh j.succ :=
        hq ▸ hqMono (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
      have hv : f (xTh k.succ) + q * xTh k.succ = sTh k.succ := by
        rw [hseg k (xTh k.succ) ⟨le_rfl, hxle_k⟩, hq]; ring
      rcases hj_mem.2.eq_or_lt with hyeq | hy_lt
      · have hne_idx : k.succ ≠ j.castSucc := fun heq ↦ hylt.ne (hyeq.trans (congrArg xTh heq.symm))
        have hlt_idx : k.succ < j.castSucc :=
          lt_of_le_of_ne (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
            hne_idx
        rw [← hv, hyeq]
        exact tilted_xTh_lt_of_lt_qTh hxAnti hseg hlt_idx
          fun m hm _ ↦ hq ▸ hqMono
            (Fin.lt_def.mpr (by
              rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hm
              simp only [Fin.val_succ]; omega))
      · have hchain : sTh k.succ ≤ f (xTh j.castSucc) + q * xTh j.castSucc := by
          rw [← hv]
          exact tilted_xTh_le_of_le_qTh hxAnti hseg
            (Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
            fun m hm _ ↦ hq ▸ hqMono.monotone
              (Fin.le_def.mpr (by
                rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at hm
                simp only [Fin.val_succ]; omega))
        have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
        have hseg_hi : f (xTh j.castSucc) = -qTh j.succ * xTh j.castSucc + sTh j.succ :=
          hseg j (xTh j.castSucc) ⟨(hxAnti Fin.castSucc_lt_succ).le, le_rfl⟩
        have hslope : q - qTh j.succ < 0 := sub_neg.mpr hq_lt
        have hstrict : f (xTh j.castSucc) + q * xTh j.castSucc < f y + q * y := by
          rw [hseg_y, hseg_hi]
          nlinarith
        exact hchain.trans_lt hstrict
    · have hv_hi : f (xTh k.castSucc) + q * xTh k.castSucc = sTh k.succ := by
        rw [hseg k (xTh k.castSucc) ⟨hxle_k, le_rfl⟩, hq]; ring
      by_cases hy0top : xTh 0 ≤ y
      · rw [← hv_hi]
        rcases (Fin.zero_le k.castSucc).eq_or_lt with hk0 | hkpos
        · have hqpos : 0 < q := hq ▸ hq0 ▸ hqMono (Fin.succ_pos k)
          have hylt0 : xTh 0 < y := by rwa [hk0]
          have htail_y : f y = -qTh 0 * y + sTh 0 := htail y hy0top
          have htail_0 : f (xTh 0) = -qTh 0 * xTh 0 + sTh 0 := htail (xTh 0) le_rfl
          rw [← hk0, htail_y, htail_0, hq0]
          nlinarith
        · exact tilted_xTh_lt_of_tail hq0 hqMono hxAnti hseg htail hkpos
            (hq ▸ (hqMono Fin.castSucc_lt_succ).le)
            (fun hK ↦ hq ▸ hqMono
              (Fin.lt_def.mpr (by
                rw [Fin.lt_def, Fin.val_zero] at hkpos
                simp only [Fin.val_castSucc, Fin.val_succ] at hkpos ⊢; omega))) hy0top
      · push Not at hy0top
        obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hy0top
        have hjk : j < k := by
          by_contra hkj
          push Not at hkj
          have hxle : y ≤ xTh k.castSucc :=
            hj_mem.2.trans (hxAnti.antitone
              (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)))
          linarith
        have hj_le_k : j.succ ≤ k.castSucc :=
          Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        have hq_gt : qTh j.succ < q :=
          hq ▸ hqMono (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
        rcases hj_mem.1.eq_or_lt with hyeq | hy_gt
        · have hlt_idx : j.succ < k.castSucc :=
            lt_of_le_of_ne hj_le_k fun heq ↦ hygt.ne ((congrArg xTh heq.symm).trans hyeq)
          rw [← hv_hi, ← hyeq]
          exact tilted_xTh_lt_of_qTh_lt hqMono hxAnti hseg hlt_idx
            (hq ▸ hqMono Fin.castSucc_lt_succ)
        · have hchain : sTh k.succ ≤ f (xTh j.succ) + q * xTh j.succ := by
            rw [← hv_hi]
            exact tilted_xTh_le_of_qTh_le hqMono hxAnti hseg hj_le_k
              (hq ▸ (hqMono Fin.castSucc_lt_succ).le)
          have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
          have hseg_lo : f (xTh j.succ) = -qTh j.succ * xTh j.succ + sTh j.succ :=
            hseg j (xTh j.succ) ⟨le_rfl, (hxAnti Fin.castSucc_lt_succ).le⟩
          have hslope : 0 < q - qTh j.succ := sub_pos.mpr hq_gt
          have hstrict : f (xTh j.succ) + q * xTh j.succ < f y + q * y := by
            rw [hseg_y, hseg_lo]
            nlinarith
          exact hchain.trans_lt hstrict
  · -- Case 4: q = 0
    refine forall_ge_zero_le_iff_mem_of_eq_and_lt
      (g := fun y ↦ f y + q * y) (S := Set.Ici (xTh 0))
      (z₀ := xTh 0) (v := sTh 0)
      le_rfl (fun _ hz ↦ (hx_nonneg 0).trans hz)
      (fun z hz ↦ by rw [htail z hz, hq0, hq]; ring)
      (fun y hy0 hy_not ↦ ?_) hx
    rw [Set.mem_Ici, not_le] at hy_not
    obtain ⟨j, hj_mem⟩ := exists_mem_Icc_of_lt_xTh_zero hxLast hy0 hy_not
    have hq_gt : 0 < qTh j.succ := hq0 ▸ hqMono (Fin.succ_pos j)
    have hv0 : f (xTh 0) + q * xTh 0 = sTh 0 := by rw [htail (xTh 0) le_rfl, hq0, hq]; ring
    rcases hj_mem.2.eq_or_lt with hyeq | hy_lt
    · have hne_idx : (0 : Fin (K + 1)) ≠ j.castSucc := fun heq ↦
        hy_not.ne (hyeq.trans (congrArg xTh heq.symm))
      have hlt_idx : (0 : Fin (K + 1)) < j.castSucc :=
        lt_of_le_of_ne (Fin.zero_le j.castSucc) hne_idx
      rw [← hv0, hyeq]
      exact tilted_xTh_lt_of_lt_qTh hxAnti hseg hlt_idx
        fun m _ _ ↦ hq ▸ (hq0 ▸ hqMono (Fin.succ_pos m))
    · have hchain : sTh 0 ≤ f (xTh j.castSucc) + q * xTh j.castSucc := by
        rw [← hv0]
        exact tilted_xTh_le_of_le_qTh hxAnti hseg (Fin.zero_le j.castSucc)
          fun m _ _ ↦ hq ▸ (hq_nonneg m.succ)
      have hseg_y : f y = -qTh j.succ * y + sTh j.succ := hseg j y hj_mem
      have hseg_hi : f (xTh j.castSucc) = -qTh j.succ * xTh j.castSucc + sTh j.succ :=
        hseg j (xTh j.castSucc) ⟨(hxAnti Fin.castSucc_lt_succ).le, le_rfl⟩
      have hslope : q - qTh j.succ < 0 := by linarith
      have hstrict : f (xTh j.castSucc) + q * xTh j.castSucc < f y + q * y := by
        rw [hseg_y, hseg_hi]
        nlinarith
      exact hchain.trans_lt hstrict

private lemma exists_nonincreasing_pwl_from
    (J : Finset (ℝ × ℝ)) (hJ : J.Nonempty)
    (hslope : ∀ ab ∈ J, ab.1 ≤ 0) (hzero : ∃ ab ∈ J, ab.1 = 0) :
    ∀ (n : ℕ) (x₀ : ℝ) (ab₀ : ℝ × ℝ),
      0 ≤ x₀ → ab₀ ∈ J → ab₀.1 * x₀ + ab₀.2 = Finset.sup' J hJ (fun ab ↦ ab.1 * x₀ + ab.2) →
      (∀ ab ∈ J, ab.1 * x₀ + ab.2 = Finset.sup' J hJ (fun ab ↦ ab.1 * x₀ + ab.2) →
        ab.1 ≤ ab₀.1) →
      (J.filter (fun ab ↦ ab₀.1 < ab.1)).card = n →
      ∃ (K : ℕ) (qTh : Fin (K + 1) → ℝ) (xTh : Fin (K + 1) → ℝ) (sTh : Fin (K + 1) → ℝ),
        ((J.filter (fun ab ↦ ab₀.1 < ab.1)).Nonempty → 0 < K) ∧
        qTh 0 = 0 ∧ StrictMono qTh ∧
        xTh (Fin.last K) = x₀ ∧ StrictAnti xTh ∧
        (∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
          Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) = -qTh k.succ * x + sTh k.succ) ∧
        (∀ x ∈ Set.Ici (xTh 0),
          Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) = -qTh 0 * x + sTh 0) := by
  classical
  let f : ℝ → ℝ := fun x ↦ Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x₀ ab₀ hx₀ hab₀ hact₀ hmax₀ hcard
    let Jnext : Finset (ℝ × ℝ) := J.filter (fun ab ↦ ab₀.1 < ab.1)
    by_cases hJnext : Jnext.Nonempty
    · -- Recursive step: there exist lines with strictly larger slope (> ab₀.1)
      have hab₀_lt_zero : ab₀.1 < 0 := by
        obtain ⟨ab₁, hab₁⟩ := hJnext
        have h1 : ab₀.1 < ab₁.1 := (Finset.mem_filter.mp hab₁).2
        exact h1.trans_le (hslope ab₁ (Finset.mem_filter.mp hab₁).1)
      let xInt (ab : ℝ × ℝ) : ℝ := (ab₀.2 - ab.2) / (ab.1 - ab₀.1)
      have hxInt_gt : ∀ ab ∈ Jnext, x₀ < xInt ab := by
        intro ab hab
        obtain ⟨habJ, hlt_slope⟩ := Finset.mem_filter.mp hab
        have hden : 0 < ab.1 - ab₀.1 := sub_pos.mpr hlt_slope
        have hle0 : ab.1 * x₀ + ab.2 ≤ f x₀ :=
          Finset.le_sup' (fun p : ℝ × ℝ ↦ p.1 * x₀ + p.2) habJ
        have hne0 : ab.1 * x₀ + ab.2 ≠ f x₀ := fun heq ↦
          hlt_slope.not_ge (hmax₀ ab habJ heq)
        have hlt0 : ab.1 * x₀ + ab.2 < ab₀.1 * x₀ + ab₀.2 :=
          hact₀ ▸ hle0.lt_of_ne hne0
        dsimp only [xInt]
        rw [lt_div_iff₀ hden]
        linarith
      let x₁ : ℝ := Jnext.inf' hJnext xInt
      have hx₁_gt : x₀ < x₁ := (Finset.lt_inf'_iff hJnext).mpr hxInt_gt
      have hx₁_nn : 0 ≤ x₁ := hx₀.trans hx₁_gt.le
      have hf_on_seg : ∀ x ∈ Set.Icc x₀ x₁, f x = ab₀.1 * x + ab₀.2 := by
        intro x hx
        refine le_antisymm (Finset.sup'_le hJ _ fun ab habJ ↦ ?_)
          (Finset.le_sup' (fun p : ℝ × ℝ ↦ p.1 * x + p.2) hab₀)
        by_cases hle_slope : ab.1 ≤ ab₀.1
        · have hle0 : ab.1 * x₀ + ab.2 ≤ ab₀.1 * x₀ + ab₀.2 :=
            hact₀ ▸ Finset.le_sup' (fun p : ℝ × ℝ ↦ p.1 * x₀ + p.2) habJ
          have hdx : 0 ≤ x - x₀ := sub_nonneg.mpr hx.1
          nlinarith
        · push Not at hle_slope
          have hab_next : ab ∈ Jnext := Finset.mem_filter.mpr ⟨habJ, hle_slope⟩
          have hden : 0 < ab.1 - ab₀.1 := sub_pos.mpr hle_slope
          have hx_le_int : x ≤ xInt ab := hx.2.trans (Finset.inf'_le xInt hab_next)
          dsimp only [xInt] at hx_le_int
          rw [le_div_iff₀ hden] at hx_le_int
          linarith
      -- Find an active line at x₁ with maximal slope
      let A₁ : Finset (ℝ × ℝ) := J.filter (fun ab ↦ ab.1 * x₁ + ab.2 = f x₁)
      have hA₁_ne : A₁.Nonempty := by
        obtain ⟨ab', hab'J, hab'eq⟩ := Finset.exists_mem_eq_sup' hJ (fun ab ↦ ab.1 * x₁ + ab.2)
        exact ⟨ab', Finset.mem_filter.mpr ⟨hab'J, hab'eq.symm⟩⟩
      obtain ⟨ab₁, hab₁A, hmax₁⟩ := Finset.exists_max_image A₁ Prod.fst hA₁_ne
      obtain ⟨hab₁J, hact₁⟩ := Finset.mem_filter.mp hab₁A
      have hmax₁' : ∀ ab ∈ J, ab.1 * x₁ + ab.2 = f x₁ → ab.1 ≤ ab₁.1 := fun ab habJ heq ↦
        hmax₁ ab (Finset.mem_filter.mpr ⟨habJ, heq⟩)
      -- Show ab₀.1 < ab₁.1 strictly
      obtain ⟨ab_hit, hab_hit_next, hab_hit_eq⟩ := Finset.exists_mem_eq_inf' hJnext xInt
      obtain ⟨hab_hitJ, hhit_slope⟩ := Finset.mem_filter.mp hab_hit_next
      have hab_hit_act : ab_hit.1 * x₁ + ab_hit.2 = f x₁ := by
        have hx1_eq : (ab₀.2 - ab_hit.2) / (ab_hit.1 - ab₀.1) = x₁ := hab_hit_eq.symm
        have hden : ab_hit.1 - ab₀.1 ≠ 0 := (sub_pos.mpr hhit_slope).ne'
        rw [div_eq_iff hden] at hx1_eq
        rw [hf_on_seg x₁ ⟨hx₁_gt.le, le_rfl⟩]
        linarith
      have hhit_le_ab₁ : ab_hit.1 ≤ ab₁.1 := hmax₁' ab_hit hab_hitJ hab_hit_act
      have hab₀_lt_ab₁ : ab₀.1 < ab₁.1 := hhit_slope.trans_le hhit_le_ab₁
      -- Strictly smaller filtered Finset cardinality
      let Jnext' : Finset (ℝ × ℝ) := J.filter (fun ab ↦ ab₁.1 < ab.1)
      have hssub : Jnext' ⊂ Jnext := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun ab hab ↦ ?_, fun heq ↦ ?_⟩
        · obtain ⟨habJ, hgt⟩ := Finset.mem_filter.mp hab
          exact Finset.mem_filter.mpr ⟨habJ, hab₀_lt_ab₁.trans hgt⟩
        · have hab₁_in : ab₁ ∈ Jnext := Finset.mem_filter.mpr ⟨hab₁J, hab₀_lt_ab₁⟩
          rw [← heq] at hab₁_in
          exact (lt_irrefl ab₁.1) (Finset.mem_filter.mp hab₁_in).2
      obtain ⟨K', qTh', xTh', sTh', hK'pos, hq'0, hq'Mono, hx'Last, hx'Anti, hseg', htail'⟩ :=
        ih Jnext'.card (hcard ▸ Finset.card_lt_card hssub) x₁ ab₁ hx₁_nn hab₁J hact₁ hmax₁' rfl
      let qTh : Fin (K' + 2) → ℝ := Fin.lastCases (-ab₀.1) qTh'
      let xTh : Fin (K' + 2) → ℝ := Fin.lastCases x₀ xTh'
      let sTh : Fin (K' + 2) → ℝ := Fin.lastCases ab₀.2 sTh'
      refine ⟨K' + 1, qTh, xTh, sTh, fun _ ↦ Nat.succ_pos K', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change qTh (0 : Fin (K' + 1)).castSucc = 0
        simp only [qTh, Fin.lastCases_castSucc]
        exact hq'0
      · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        refine Fin.lastCases (motive := fun idx : Fin (K' + 1) ↦
          qTh idx.castSucc < qTh idx.succ) ?_ (fun j ↦ ?_) i
        · simp only [qTh, Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last]
          have hqLast_eq : qTh' (Fin.last K') = -ab₁.1 := by
            rcases K' with _ | K''
            · obtain ⟨abz, habzJ, habz0⟩ := hzero
              have hab₁_zero : ab₁.1 = 0 := by
                refine le_antisymm (hslope ab₁ hab₁J) ?_
                by_contra hltz
                push Not at hltz
                have hne : (J.filter (fun ab ↦ ab₁.1 < ab.1)).Nonempty :=
                  ⟨abz, Finset.mem_filter.mpr ⟨habzJ, habz0.symm ▸ hltz⟩⟩
                exact Nat.not_lt_zero 0 (hK'pos hne)
              simp [hq'0, hab₁_zero]
            · let jLast : Fin (K'' + 1) := Fin.last K''
              have hle_j : xTh' jLast.succ ≤ xTh' jLast.castSucc :=
                (hx'Anti Fin.castSucc_lt_succ).le
              have hseg_last := hseg' jLast (xTh' jLast.succ) ⟨le_rfl, hle_j⟩
              have hseg_mid := hseg' jLast ((xTh' jLast.succ + xTh' jLast.castSucc) / 2)
                ⟨by linarith, by linarith⟩
              have hx_diff_pos : 0 < xTh' jLast.castSucc - x₁ := by
                have h1 : xTh' jLast.succ = x₁ := hx'Last
                have h2 := hx'Anti (Fin.castSucc_lt_succ (i := jLast))
                linarith
              have h_ab1_le := Finset.le_sup'
                (fun p : ℝ × ℝ ↦
                  p.1 * ((xTh' jLast.succ + xTh' jLast.castSucc) / 2) + p.2) hab₁J
              have h1 : xTh' jLast.succ = x₁ := hx'Last
              rw [h1] at hseg_last hseg_mid h_ab1_le
              have hle_slope : ab₁.1 ≤ -qTh' jLast.succ := by
                rw [hseg_mid] at h_ab1_le
                have h_eq1 : ab₁.1 * x₁ + ab₁.2 = -qTh' jLast.succ * x₁ + sTh' jLast.succ :=
                  hact₁.trans hseg_last
                nlinarith
              have hge_slope : -qTh' jLast.succ ≤ ab₁.1 := by
                let pt (m : Fin (J.card + 1)) : ℝ :=
                  x₁ + (xTh' jLast.castSucc - x₁) / ((m.1 : ℝ) + 2)
                have hpt_mem : ∀ m : Fin (J.card + 1),
                    pt m ∈ Set.Icc (xTh' jLast.succ) (xTh' jLast.castSucc) := by
                  intro m
                  rw [h1]
                  have hm_pos : (0 : ℝ) < (m.1 : ℝ) + 2 := by positivity
                  have hm_ge2 : (2 : ℝ) ≤ (m.1 : ℝ) + 2 := by
                    linarith [(Nat.cast_nonneg m.1 : (0 : ℝ) ≤ m.1)]
                  have hdiv_pos : 0 < (xTh' jLast.castSucc - x₁) / ((m.1 : ℝ) + 2) :=
                    div_pos hx_diff_pos hm_pos
                  have hdiv_le : (xTh' jLast.castSucc - x₁) / ((m.1 : ℝ) + 2) ≤
                      xTh' jLast.castSucc - x₁ :=
                    div_le_self hx_diff_pos.le (by linarith)
                  exact ⟨by dsimp [pt]; linarith, by dsimp [pt]; linarith⟩
                let pick (m : Fin (J.card + 1)) : {ab : ℝ × ℝ // ab ∈ J} :=
                  ⟨Classical.choose (Finset.exists_mem_eq_sup' hJ
                    (fun p : ℝ × ℝ ↦ p.1 * pt m + p.2)),
                   (Classical.choose_spec (Finset.exists_mem_eq_sup' hJ
                    (fun p : ℝ × ℝ ↦ p.1 * pt m + p.2))).1⟩
                have hcard_lt : Fintype.card {ab : ℝ × ℝ // ab ∈ J} <
                    Fintype.card (Fin (J.card + 1)) := by
                  simp
                obtain ⟨m₁, m₂, hm_ne, hm_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard_lt
                let abm : ℝ × ℝ := (pick m₁).1
                have habmJ : abm ∈ J := (pick m₁).2
                have heq₁ : abm.1 * pt m₁ + abm.2 =
                    -qTh' jLast.succ * pt m₁ + sTh' jLast.succ := by
                  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_sup' hJ
                    (fun p : ℝ × ℝ ↦ p.1 * pt m₁ + p.2))).2
                  exact hspec.symm.trans (hseg' jLast (pt m₁) (hpt_mem m₁))
                have heq₂ : abm.1 * pt m₂ + abm.2 =
                    -qTh' jLast.succ * pt m₂ + sTh' jLast.succ := by
                  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_sup' hJ
                    (fun p : ℝ × ℝ ↦ p.1 * pt m₂ + p.2))).2
                  have hspec' : (pick m₂).1.1 * pt m₂ + (pick m₂).1.2 =
                      -qTh' jLast.succ * pt m₂ + sTh' jLast.succ :=
                    hspec.symm.trans (hseg' jLast (pt m₂) (hpt_mem m₂))
                  rw [← hm_eq] at hspec'
                  exact hspec'
                have hpt_ne : pt m₁ ≠ pt m₂ := by
                  intro hpt_eq
                  dsimp [pt] at hpt_eq
                  have hdiv_eq : (xTh' jLast.castSucc - x₁) / ((m₁.1 : ℝ) + 2) =
                      (xTh' jLast.castSucc - x₁) / ((m₂.1 : ℝ) + 2) := by linarith
                  rw [div_eq_div_iff (by positivity) (by positivity)] at hdiv_eq
                  have hden_eq : (m₂.1 : ℝ) + 2 = (m₁.1 : ℝ) + 2 :=
                    mul_left_cancel₀ hx_diff_pos.ne' hdiv_eq
                  have hm12 : (m₁ : ℕ) = (m₂ : ℕ) :=
                    Nat.cast_injective (by change (m₁.1 : ℝ) = (m₂.1 : ℝ); linarith)
                  exact hm_ne (Fin.ext hm12)
                have hslope_eq : abm.1 = -qTh' jLast.succ := by
                  have hdiff : (abm.1 + qTh' jLast.succ) * (pt m₁ - pt m₂) = 0 := by
                    linear_combination heq₁ - heq₂
                  rcases mul_eq_zero.mp hdiff with hs | hp
                  · linarith
                  · exact False.elim (hpt_ne (sub_eq_zero.mp hp))
                have hinter_eq : abm.2 = sTh' jLast.succ := by
                  rw [hslope_eq] at heq₁
                  linarith
                have habm_act : abm.1 * x₁ + abm.2 = f x₁ := by
                  rw [hslope_eq, hinter_eq]
                  exact hseg_last.symm
                have hmax := hmax₁' abm habmJ habm_act
                rw [hslope_eq] at hmax
                exact hmax
              rw [← Fin.succ_last K'']
              change qTh' jLast.succ = -ab₁.1
              linarith
          rw [hqLast_eq]
          linarith
        · simp only [qTh, ← Fin.castSucc_succ, Fin.lastCases_castSucc]
          exact hq'Mono Fin.castSucc_lt_succ
      · simp only [xTh, Fin.lastCases_last]
      · refine Fin.strictAnti_iff_succ_lt.mpr fun i ↦ ?_
        refine Fin.lastCases (motive := fun idx : Fin (K' + 1) ↦
          xTh idx.succ < xTh idx.castSucc) ?_ (fun j ↦ ?_) i
        · simp only [xTh, Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc, hx'Last]
          exact hx₁_gt
        · simp only [xTh, ← Fin.castSucc_succ, Fin.lastCases_castSucc]
          exact hx'Anti Fin.castSucc_lt_succ
      · intro k
        refine Fin.lastCases (motive := fun idx : Fin (K' + 1) ↦
          ∀ x ∈ Set.Icc (xTh idx.succ) (xTh idx.castSucc),
            f x = -qTh idx.succ * x + sTh idx.succ) ?_ (fun j ↦ ?_) k
        · intro x hx
          simp only [xTh, qTh, sTh, Fin.succ_last, Fin.lastCases_last,
            Fin.lastCases_castSucc, hx'Last] at hx ⊢
          have := hf_on_seg x hx
          linarith
        · intro x hx
          simp only [xTh, qTh, sTh, ← Fin.castSucc_succ, Fin.lastCases_castSucc] at hx ⊢
          exact hseg' j x hx
      · intro x hx
        rw [← Fin.castSucc_zero] at hx ⊢
        simp only [xTh, qTh, sTh, Fin.lastCases_castSucc] at hx ⊢
        exact htail' x hx
    · -- Base case: Jnext = ∅, so no line has slope > ab₀.1; hence ab₀.1 = 0 and K = 0
      rw [Finset.not_nonempty_iff_eq_empty] at hJnext
      have hab₀_eq_zero : ab₀.1 = 0 := by
        obtain ⟨abz, habzJ, habz0⟩ := hzero
        refine le_antisymm (hslope ab₀ hab₀) ?_
        by_contra hltz
        push Not at hltz
        have hmem : abz ∈ Jnext := Finset.mem_filter.mpr ⟨habzJ, habz0.symm ▸ hltz⟩
        rw [hJnext] at hmem
        exact Finset.notMem_empty abz hmem
      refine ⟨0, fun _ ↦ 0, fun _ ↦ x₀, fun _ ↦ ab₀.2,
        fun hne ↦ absurd hne
          (by change ¬ Jnext.Nonempty; rw [hJnext]; exact Finset.not_nonempty_empty),
        rfl, fun i j hij ↦ absurd hij (by omega), rfl,
        fun i j hij ↦ absurd hij (by omega),
        fun k ↦ Fin.elim0 k, fun x hx ↦ ?_⟩
      have hge_base : ab₀.2 ≤ f x := by
        have h1 := Finset.le_sup' (fun p : ℝ × ℝ ↦ p.1 * x + p.2) hab₀
        rwa [hab₀_eq_zero, zero_mul, zero_add] at h1
      simp only [neg_zero, zero_mul, zero_add]
      refine le_antisymm (Finset.sup'_le hJ _ fun ab habJ ↦ ?_) hge_base
      have hab_le_zero : ab.1 ≤ 0 := hslope ab habJ
      have hle0 : ab.1 * x₀ + ab.2 ≤ ab₀.2 := by
        have h1 := Finset.le_sup' (fun p : ℝ × ℝ ↦ p.1 * x₀ + p.2) habJ
        rw [← hact₀, hab₀_eq_zero, zero_mul, zero_add] at h1
        exact h1
      have hdx : 0 ≤ x - x₀ := sub_nonneg.mpr hx
      nlinarith

/-- **Gal's 1D parametric RHS breakpoint theorem**: for any nonempty finite family
`J : Finset (ℝ × ℝ)` of non-increasing affine functions (`ab.1 ≤ 0`) containing at least one
constant function (`ab.1 = 0`), the upper envelope
$f(x) = \max_{(a, b) \in J} (a x + b)$ on $[0, \infty)$ is represented by finitely many
threshold slopes $0 = q_0 < q_1 < \dots < q_K$, breakpoints $x_0 > x_1 > \dots > x_K = 0$,
and intercepts $s_0, \dots, s_K$, and the nonnegative minimizers of $f(x) + q x$ on $[0, \infty)$
are characterized across all four slope regimes. -/
theorem exists_nonincreasing_pwl_breakpoints
    (J : Finset (ℝ × ℝ)) (hJ : J.Nonempty)
    (hslope : ∀ ab ∈ J, ab.1 ≤ 0) (hzero : ∃ ab ∈ J, ab.1 = 0) :
    ∃ (K : ℕ) (qTh : Fin (K + 1) → ℝ) (xTh : Fin (K + 1) → ℝ) (sTh : Fin (K + 1) → ℝ),
      qTh 0 = 0 ∧ StrictMono qTh ∧
      xTh (Fin.last K) = 0 ∧ StrictAnti xTh ∧
      (∀ (k : Fin K) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
        Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) = -qTh k.succ * x + sTh k.succ) ∧
      (∀ x ∈ Set.Ici (xTh 0),
        Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) = -qTh 0 * x + sTh 0) ∧
      (∀ (q : ℝ) (x : ℝ), 0 ≤ q → 0 ≤ x →
        (∀ k : Fin K, q ∈ Set.Ioo (qTh k.castSucc) (qTh k.succ) →
          ((∀ y : ℝ, 0 ≤ y →
            Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) + q * x ≤
              Finset.sup' J hJ (fun ab ↦ ab.1 * y + ab.2) + q * y) ↔
            x = xTh k.castSucc)) ∧
        (q ∈ Set.Ioi (qTh (Fin.last K)) →
          ((∀ y : ℝ, 0 ≤ y →
            Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) + q * x ≤
              Finset.sup' J hJ (fun ab ↦ ab.1 * y + ab.2) + q * y) ↔
            x = xTh (Fin.last K))) ∧
        (∀ k : Fin K, q = qTh k.succ →
          ((∀ y : ℝ, 0 ≤ y →
            Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) + q * x ≤
              Finset.sup' J hJ (fun ab ↦ ab.1 * y + ab.2) + q * y) ↔
            x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc))) ∧
        (q = 0 →
          ((∀ y : ℝ, 0 ≤ y →
            Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) + q * x ≤
              Finset.sup' J hJ (fun ab ↦ ab.1 * y + ab.2) + q * y) ↔
            x ∈ Set.Ici (xTh 0)))) := by
  classical
  let f : ℝ → ℝ := fun x ↦ Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2)
  let A₀ : Finset (ℝ × ℝ) := J.filter (fun ab ↦ ab.1 * 0 + ab.2 = f 0)
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨ab', hab'J, hab'eq⟩ := Finset.exists_mem_eq_sup' hJ (fun ab ↦ ab.1 * 0 + ab.2)
    exact ⟨ab', Finset.mem_filter.mpr ⟨hab'J, hab'eq.symm⟩⟩
  obtain ⟨ab₀, hab₀A, hmax₀⟩ := Finset.exists_max_image A₀ Prod.fst hA₀_ne
  obtain ⟨hab₀J, hact₀⟩ := Finset.mem_filter.mp hab₀A
  have hmax₀' : ∀ ab ∈ J, ab.1 * 0 + ab.2 = f 0 → ab.1 ≤ ab₀.1 := fun ab habJ heq ↦
    hmax₀ ab (Finset.mem_filter.mpr ⟨habJ, heq⟩)
  obtain ⟨K, qTh, xTh, sTh, _, hq0, hqMono, hxLast, hxAnti, hseg, htail⟩ :=
    exists_nonincreasing_pwl_from J hJ hslope hzero _ 0 ab₀ le_rfl hab₀J hact₀ hmax₀' rfl
  exact ⟨K, qTh, xTh, sTh, hq0, hqMono, hxLast, hxAnti, hseg, htail,
    minimizer_iff_of_nonincreasing_pwl_breakpoints hq0 hqMono hxLast hxAnti hseg htail⟩

end GalOneDimBreakpoints

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section GalOneDimWitnesses

/-- Concrete 1-breakpoint non-increasing piecewise-affine witness on `[0, ∞)`:
for $f(x) = \max(-x + 1, 0)$, the hypotheses and full breakpoint/minimizer conclusions of
`exists_nonincreasing_pwl_breakpoints` hold with $K = 1$, $q_{\mathrm{th}} = (0, 1)$,
$x_{\mathrm{th}} = (1, 0)$, and $s_{\mathrm{th}} = (0, 1)$. -/
theorem nonincreasing_pwl_oneBreakpoint_witness :
    let J : Finset (ℝ × ℝ) := {(-1, 1), (0, 0)}
    have hJ : J.Nonempty := ⟨(-1, 1), by simp [J]⟩
    let f : ℝ → ℝ := fun x ↦ Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2)
    let qTh : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let xTh : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let sTh : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    (∀ ab ∈ J, ab.1 ≤ 0) ∧ (∃ ab ∈ J, ab.1 = 0) ∧
      (∀ x : ℝ, 0 ≤ x → f x = max (-x + 1) 0) ∧
      qTh 0 = 0 ∧ StrictMono qTh ∧
      xTh (Fin.last 1) = 0 ∧ StrictAnti xTh ∧
      (∀ (k : Fin 1) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
        f x = -qTh k.succ * x + sTh k.succ) ∧
      (∀ x ∈ Set.Ici (xTh 0), f x = -qTh 0 * x + sTh 0) ∧
      (∀ (q : ℝ) (x : ℝ), 0 ≤ q → 0 ≤ x →
        (∀ k : Fin 1, q ∈ Set.Ioo (qTh k.castSucc) (qTh k.succ) →
          ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x = xTh k.castSucc)) ∧
        (q ∈ Set.Ioi (qTh (Fin.last 1)) →
          ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x = xTh (Fin.last 1))) ∧
        (∀ k : Fin 1, q = qTh k.succ →
          ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔
            x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc))) ∧
        (q = 0 →
          ((∀ y : ℝ, 0 ≤ y → f x + q * x ≤ f y + q * y) ↔ x ∈ Set.Ici (xTh 0)))) := by
  intro J hJ f qTh xTh sTh
  have hslope : ∀ ab ∈ J, ab.1 ≤ 0 := by
    intro ab hab
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with rfl | rfl <;> norm_num
  have hzero : ∃ ab ∈ J, ab.1 = 0 := ⟨(0, 0), by simp [J], rfl⟩
  have hf_eq : ∀ x : ℝ, f x = max (-x + 1) 0 := by
    intro x
    refine le_antisymm (Finset.sup'_le hJ _ fun ab hab ↦ ?_) (max_le ?_ ?_)
    · simp only [J, Finset.mem_insert, Finset.mem_singleton] at hab
      rcases hab with rfl | rfl <;> simp
    · simpa using Finset.le_sup' (fun ab : ℝ × ℝ ↦ ab.1 * x + ab.2)
        (by simp [J] : (-1, 1) ∈ J)
    · simpa using Finset.le_sup' (fun ab : ℝ × ℝ ↦ ab.1 * x + ab.2)
        (by simp [J] : (0, 0) ∈ J)
  have hq0 : qTh 0 = 0 := rfl
  have hqMono : StrictMono qTh :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      norm_num [qTh]
  have hxLast : xTh (Fin.last 1) = 0 := rfl
  have hxAnti : StrictAnti xTh :=
    Fin.strictAnti_iff_succ_lt.mpr fun k ↦ by
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      norm_num [xTh]
  have hseg : ∀ (k : Fin 1) (x : ℝ), x ∈ Set.Icc (xTh k.succ) (xTh k.castSucc) →
      f x = -qTh k.succ * x + sTh k.succ := by
    intro k x hx
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    have hx1 : x ≤ 1 := by simpa [xTh] using hx.2
    rw [hf_eq, max_eq_left (by linarith)]
    norm_num [qTh, sTh]
  have htail : ∀ x ∈ Set.Ici (xTh 0), f x = -qTh 0 * x + sTh 0 := by
    intro x hx
    simp only [Set.mem_Ici, xTh, ↓reduceIte] at hx
    rw [hf_eq, max_eq_right (by linarith)]
    simp [qTh, sTh]
  exact ⟨hslope, hzero, fun x _ ↦ hf_eq x, hq0, hqMono, hxLast, hxAnti, hseg, htail,
    minimizer_iff_of_nonincreasing_pwl_breakpoints hq0 hqMono hxLast hxAnti hseg htail⟩

/-- Sharpness witness for boundedness below on `[0, ∞)`: without a zero-slope line (`ab.1 = 0`),
the upper envelope of `{(-1, 0)}` is $x \mapsto -x$, which is not bounded below on `Set.Ici 0`. -/
theorem not_bddBelow_strictly_decreasing_pwl :
    let J : Finset (ℝ × ℝ) := {(-1, 0)}
    have hJ : J.Nonempty := Finset.singleton_nonempty _
    ¬ BddBelow ((fun x ↦ Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2)) '' Set.Ici (0 : ℝ)) := by
  intro J hJ
  rintro ⟨b, hb⟩
  let x : ℝ := max 0 (1 - b)
  have hx : x ∈ Set.Ici (0 : ℝ) := le_max_left 0 (1 - b)
  have hmem : Finset.sup' J hJ (fun ab ↦ ab.1 * x + ab.2) ∈
      ((fun y ↦ Finset.sup' J hJ (fun ab ↦ ab.1 * y + ab.2)) '' Set.Ici (0 : ℝ)) :=
    ⟨x, hx, rfl⟩
  have hle := hb hmem
  simp only [J, Finset.sup'_singleton, neg_mul, one_mul, add_zero] at hle
  have hge : 1 - b ≤ x := le_max_right 0 (1 - b)
  linarith

end GalOneDimWitnesses

end LinearProgramming
