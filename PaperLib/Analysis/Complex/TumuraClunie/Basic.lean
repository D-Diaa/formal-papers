/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.TumuraClunie.Clunie
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# The Tumura--Clunie Theorem, the Pólya--Saxer Theorem, and Sharpness Witnesses

This module establishes the Tumura--Clunie theorem for zero-free entire functions with zero-free
`n`-th derivative (`n ≥ 2`), deduces the Pólya--Saxer theorem and all-order derivative
characterizations of non-constant affine exponentials, and provides sharpness witnesses showing that
non-vanishing of `F` and `F'` alone is insufficient.

## Main declarations

* `Complex.exists_eq_exp_affine_of_iteratedDeriv_ne_zero`: **Tumura--Clunie theorem**: if `F` is
  entire, `2 ≤ n`, and both `F` and `iteratedDeriv n F` are nowhere vanishing on `ℂ`, then there
  exist `α β : ℂ` with `α ≠ 0` such that `∀ z, F z = Complex.exp (α * z + β)`.
* `Complex.ne_zero_and_deriv_and_iteratedDeriv_two_ne_zero_iff_exists_eq_exp_affine`:
  **Pólya--Saxer theorem**: for entire `F : ℂ → ℂ`, `F`, `F'`, and `F''` are all nowhere
  vanishing on `ℂ` if and only if `F z = Complex.exp (α * z + β)` for some `α ≠ 0` and `β`.
* `Complex.ne_zero_and_iteratedDeriv_two_ne_zero_iff_exists_eq_exp_affine` and
  `Complex.forall_iteratedDeriv_ne_zero_iff_exists_eq_exp_affine`: `n = 2` and all-order
  characterizations of non-constant affine exponentials.
* `Complex.exists_entire_ne_zero_deriv_ne_zero_not_exp_affine`: sharpness witness showing that
  non-vanishing of `F` and `F'` alone is insufficient (`z ↦ exp (exp z - 1)`).
* `Complex.exists_entire_ne_zero_not_exp_affine_exp_sq`: sharpness witness `z ↦ exp (z ^ 2)`
  showing non-vanishing of `F` alone is insufficient (`F''(0) = 2 ≠ 0` yet `F''` has zeros).
-/

open Filter Function Set Topology ValueDistribution

namespace Complex

/-! ### Private Differential-Polynomial Elimination Helpers -/

private lemma hasDerivAt_pow_entire {u : ℂ → ℂ} (hu : Differentiable ℂ u) (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w ↦ u w ^ k) ((k : ℂ) * u z ^ (k - 1) * deriv u z) z := by
  have hd : HasDerivAt (u ^ k) ((k : ℂ) * u z ^ (k - 1) * deriv u z) z := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hu z).hasDerivAt.pow k
  exact hd

private lemma differentiable_iteratedDeriv_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ∀ j : ℕ, Differentiable ℂ (iteratedDeriv j h)
  | 0 => by simpa using hh
  | j + 1 => by simpa [iteratedDeriv_succ] using (differentiable_iteratedDeriv_entire hh j).deriv

private lemma le_foldr_max_zero {tl : List ℕ} {j : ℕ} (hj : j ∈ tl) : j ≤ tl.foldr max 0 := by
  induction tl with
  | nil => simp at hj
  | cons b bs ihb =>
    exact (List.mem_cons.mp hj).elim (· ▸ le_max_left _ _) fun h ↦ (ihb h).trans (le_max_right _ _)

private lemma exists_differentiable_exp_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h0 : ∀ z : ℂ, F z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z : ℂ, Complex.exp (g z) = F z) := by
  have : ContractibleSpace (univ : Set ℂ) := Convex.contractibleSpace convex_univ univ_nonempty
  obtain ⟨g, hgd, hgeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (SimplyConnectedSpace.ofContractible _) isOpen_univ hF.differentiableOn
    (by rintro ⟨z, -, hz⟩; exact h0 z hz)
  exact ⟨g, differentiableOn_univ.mp hgd, fun z ↦ hgeq (mem_univ z)⟩

private noncomputable def evalDiffPoly (v : ℂ → ℂ) (T : List ((ℂ → ℂ) × List ℕ)) (z : ℂ) : ℂ :=
  (T.map fun t ↦ t.1 z * diffMonomial v t.2 z).sum

private def IsSmallDiffPoly (Q v h : ℂ → ℂ) (d : ℕ) : Prop :=
  ∃ T : List ((ℂ → ℂ) × List ℕ),
    (∀ t ∈ T, IsLogSmallEntire t.1 h ∧ t.2.length ≤ d) ∧ ∀ z : ℂ, Q z = evalDiffPoly v T z

private lemma differentiable_evalDiffPoly {v h : ℂ → ℂ} (hv : Differentiable ℂ v) :
    ∀ {T : List ((ℂ → ℂ) × List ℕ)}, (∀ t ∈ T, IsLogSmallEntire t.1 h) →
      Differentiable ℂ (evalDiffPoly v T)
  | [], _ => differentiable_const 0
  | t :: _, hT =>
    ((hT t (List.mem_cons_self ..)).differentiable.mul (differentiable_diffMonomial hv t.2)).add
      (differentiable_evalDiffPoly hv fun s hs ↦ hT s (List.mem_cons_of_mem _ hs))

private lemma differentiable_of_isSmallDiffPoly {Q v h : ℂ → ℂ} {d : ℕ}
    (hv : Differentiable ℂ v) (hQ : IsSmallDiffPoly Q v h d) : Differentiable ℂ Q := by
  obtain ⟨T, hT, heq⟩ := hQ
  exact funext heq ▸ differentiable_evalDiffPoly (h := h) hv fun t ht ↦ (hT t ht).1

private lemma isSmallDiffPoly_mono {Q v h : ℂ → ℂ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hQ : IsSmallDiffPoly Q v h d₁) : IsSmallDiffPoly Q v h d₂ := by
  obtain ⟨T, hT, heq⟩ := hQ; exact ⟨T, fun t ht ↦ ⟨(hT t ht).1, (hT t ht).2.trans hd⟩, heq⟩

private lemma isSmallDiffPoly_of_isLogSmallEntire {a : ℂ → ℂ} (v : ℂ → ℂ) {h : ℂ → ℂ}
    (ha : IsLogSmallEntire a h) (d : ℕ) : IsSmallDiffPoly a v h d :=
  ⟨[(a, [])], by simp [ha], fun _ ↦ by simp [evalDiffPoly]⟩

private lemma isSmallDiffPoly_add {Q₁ Q₂ v h : ℂ → ℂ} {d : ℕ}
    (h₁ : IsSmallDiffPoly Q₁ v h d) (h₂ : IsSmallDiffPoly Q₂ v h d) :
    IsSmallDiffPoly (Q₁ + Q₂) v h d := by
  obtain ⟨T₁, hT₁, heq₁⟩ := h₁; obtain ⟨T₂, hT₂, heq₂⟩ := h₂
  exact ⟨T₁ ++ T₂, fun t ht ↦ (List.mem_append.mp ht).elim (hT₁ t) (hT₂ t),
    fun z ↦ by simp [evalDiffPoly, heq₁ z, heq₂ z]⟩

private lemma isSmallDiffPoly_mul_small {a Q v h : ℂ → ℂ} {d : ℕ}
    (ha : IsLogSmallEntire a h) (hQ : IsSmallDiffPoly Q v h d) :
    IsSmallDiffPoly (a * Q) v h d := by
  obtain ⟨T, hT, heq⟩ := hQ
  refine ⟨T.map fun t ↦ (a * t.1, t.2), fun t ht ↦ ?_, fun z ↦ ?_⟩
  · rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
    exact ⟨isLogSmallEntire_mul ha (hT s hs).1, (hT s hs).2⟩
  · change a z * Q z = _; rw [heq z]; unfold evalDiffPoly; clear hT heq
    induction T with
    | nil => simp
    | cons s ts ih => simp only [List.map_cons, List.sum_cons, Pi.mul_apply, mul_add, mul_assoc, ih]

private lemma isSmallDiffPoly_sub {Q₁ Q₂ v h : ℂ → ℂ} {d : ℕ}
    (h₁ : IsSmallDiffPoly Q₁ v h d) (h₂ : IsSmallDiffPoly Q₂ v h d) :
    IsSmallDiffPoly (Q₁ - Q₂) v h d := by
  rw [show Q₁ - Q₂ = Q₁ + (fun _ ↦ (-1 : ℂ)) * Q₂ by ext z; simp [sub_eq_add_neg]]
  exact isSmallDiffPoly_add h₁ (isSmallDiffPoly_mul_small (isLogSmallEntire_const (-1) h) h₂)

private lemma isSmallDiffPoly_diffMonomial (v h : ℂ → ℂ) (l : List ℕ) :
    IsSmallDiffPoly (diffMonomial v l) v h l.length :=
  ⟨[(fun _ ↦ 1, l)], by simp [isLogSmallEntire_const 1 h], fun _ ↦ by simp [evalDiffPoly]⟩

private lemma isSmallDiffPoly_pow (v h : ℂ → ℂ) (k : ℕ) :
    IsSmallDiffPoly (fun z ↦ v z ^ k) v h k :=
  ⟨[(fun _ ↦ 1, List.replicate k 0)], by simp [isLogSmallEntire_const 1 h], fun _ ↦ by
    simp [evalDiffPoly, diffMonomial_def, iteratedDeriv_zero, List.map_replicate,
      List.prod_replicate]⟩

private lemma isSmallDiffPoly_mul_iteratedDeriv {Q v h : ℂ → ℂ} {d : ℕ} (j : ℕ)
    (hQ : IsSmallDiffPoly Q v h d) :
    IsSmallDiffPoly (iteratedDeriv j v * Q) v h (d + 1) := by
  obtain ⟨T, hT, heq⟩ := hQ
  refine ⟨T.map fun t ↦ (t.1, j :: t.2), fun t ht ↦ ?_, fun z ↦ ?_⟩
  · rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩; exact ⟨(hT s hs).1, Nat.succ_le_succ (hT s hs).2⟩
  · change iteratedDeriv j v z * Q z = _; rw [heq z]; unfold evalDiffPoly; clear hT heq
    induction T with
    | nil => simp
    | cons s ts ih =>
      rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.map_cons, List.sum_cons]
      simp only [diffMonomial_cons]; ring

private lemma isSmallDiffPoly_deriv_evalDiffPoly {v h : ℂ → ℂ} {d : ℕ} (hv : Differentiable ℂ v) :
    ∀ {T : List ((ℂ → ℂ) × List ℕ)}, (∀ t ∈ T, IsLogSmallEntire t.1 h ∧ t.2.length ≤ d) →
      IsSmallDiffPoly (deriv (evalDiffPoly v T)) v h d
  | [], _ => by
    rw [show evalDiffPoly v [] = fun _ ↦ 0 from rfl,
      show deriv (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 from funext fun z ↦ deriv_const z 0]
    exact isSmallDiffPoly_of_isLogSmallEntire v (isLogSmallEntire_const 0 h) d
  | t :: ts, hT => by
    obtain ⟨ht_sm, ht_len⟩ := hT t (List.mem_cons_self ..)
    obtain ⟨L, hL_len, _, hL_deriv⟩ := exists_deriv_diffMonomial hv t.2
    have hts_diff := differentiable_evalDiffPoly (h := h) hv
      fun s hs ↦ (hT s (List.mem_cons_of_mem _ hs)).1
    rw [show deriv (evalDiffPoly v (t :: ts)) =
        (deriv t.1 * diffMonomial v t.2 +
          t.1 * fun z ↦ (L.map fun l' ↦ diffMonomial v l' z).sum) +
          deriv (evalDiffPoly v ts) by
      ext z
      rw [show evalDiffPoly v (t :: ts) = t.1 * diffMonomial v t.2 + evalDiffPoly v ts by
        ext w; simp [evalDiffPoly],
        (((ht_sm.differentiable.mul (differentiable_diffMonomial hv t.2)) z).hasDerivAt.add
          (hts_diff z).hasDerivAt).deriv,
        ((ht_sm.differentiable z).hasDerivAt.mul
          (differentiable_diffMonomial hv t.2 z).hasDerivAt).deriv,
        hL_deriv z]
      simp [Pi.add_apply, Pi.mul_apply]]
    refine isSmallDiffPoly_add (isSmallDiffPoly_add
      (isSmallDiffPoly_mono ht_len (isSmallDiffPoly_mul_small (isLogSmallEntire_deriv ht_sm)
        (isSmallDiffPoly_diffMonomial v h t.2)))
      (isSmallDiffPoly_mul_small ht_sm ⟨L.map fun l' ↦ (fun _ ↦ 1, l'), fun s hs ↦ ?_, fun _ ↦ ?_⟩))
      (isSmallDiffPoly_deriv_evalDiffPoly hv fun s hs ↦ hT s (List.mem_cons_of_mem _ hs))
    · rcases List.mem_map.mp hs with ⟨l', hl', rfl⟩
      exact ⟨isLogSmallEntire_const 1 h, (hL_len l' hl').trans_le ht_len⟩
    · simp [evalDiffPoly, List.map_map, Function.comp_def]

private lemma isSmallDiffPoly_deriv {Q v h : ℂ → ℂ} {d : ℕ} (hv : Differentiable ℂ v)
    (hQ : IsSmallDiffPoly Q v h d) : IsSmallDiffPoly (deriv Q) v h d := by
  obtain ⟨T, hT, heq⟩ := hQ; exact funext heq ▸ isSmallDiffPoly_deriv_evalDiffPoly hv hT

private lemma isLogSmallEntire_of_mul_eq_isSmallDiffPoly {v P Q : ℂ → ℂ} {m dP : ℕ}
    (hv : Differentiable ℂ v) (hv_ne : ∃ z₀ : ℂ, v z₀ ≠ 0)
    (heq : ∀ z : ℂ, v z ^ m * P z = Q z)
    (hP : IsSmallDiffPoly P v v dP) (hQ : IsSmallDiffPoly Q v v m) :
    IsLogSmallEntire P v := by
  obtain ⟨TP, hTP, heqP⟩ := hP; obtain ⟨TQ, hTQ, heqQ⟩ := hQ
  have hP_diff := differentiable_of_isSmallDiffPoly hv ⟨TP, hTP, heqP⟩
  let K : ℕ := ((TP.flatMap Prod.snd) ++ (TQ.flatMap Prod.snd)).foldr max 0 + 1
  let D : ℕ := max dP m
  have hord_TP : ∀ t ∈ TP, ∀ j ∈ t.2, j < K := fun t ht j hj ↦ Nat.lt_succ_of_le
    (le_foldr_max_zero (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hj⟩)))
  have hord_TQ : ∀ t ∈ TQ, ∀ j ∈ t.2, j < K := fun t ht j hj ↦ Nat.lt_succ_of_le
    (le_foldr_max_zero (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, hj⟩)))
  let S : ℂ → ℝ := fun w ↦ 1 + ∑ j ∈ Finset.range K, ‖iteratedDeriv j v w / v w‖
  have hS1 : ∀ w : ℂ, 1 ≤ S w :=
    fun w ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let A : List (ℂ → ℂ) := (fun _ ↦ (1 : ℂ)) :: ((TP.map Prod.fst) ++ (TQ.map Prod.fst))
  have hA_sm : ∀ i : Fin A.length, IsLogSmallEntire (A.get i) v := fun i ↦ by
    rcases List.mem_cons.mp (List.get_mem A i) with h1 | hrest
    · rw [h1]; exact isLogSmallEntire_const 1 v
    · rcases List.mem_append.mp hrest with hp | hq
      · rcases List.mem_map.mp hp with ⟨t, ht, heqt⟩; rw [← heqt]; exact (hTP t ht).1
      · rcases List.mem_map.mp hq with ⟨t, ht, heqt⟩; rw [← heqt]; exact (hTQ t ht).1
  have hlist_norm : ∀ (M : List ((ℂ → ℂ) × List ℕ)) (w : ℂ) (B_v : ℝ), 0 ≤ B_v →
      (∀ t ∈ M, t.1 ∈ A ∧ ‖diffMonomial v t.2 w‖ ≤ B_v) →
      ‖evalDiffPoly v M w‖ ≤ (M.length : ℝ) * (∑ i : Fin A.length, ‖A.get i w‖) * B_v := by
    intro M w B_v hBv hM; induction M with
    | nil => simp [evalDiffPoly]
    | cons t ts ih =>
      simp only [evalDiffPoly, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have ht := hM t (List.mem_cons_self ..)
      have hts := ih fun s hs ↦ hM s (List.mem_cons_of_mem _ hs)
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht.1
      have hsum_A : ‖t.1 w‖ ≤ ∑ j : Fin A.length, ‖A.get j w‖ := hi ▸ Finset.single_le_sum
        (f := fun j : Fin A.length ↦ ‖A.get j w‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hhead : ‖t.1 w * diffMonomial v t.2 w‖ ≤ (∑ j : Fin A.length, ‖A.get j w‖) * B_v := by
        rw [norm_mul]; exact mul_le_mul hsum_A ht.2 (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have htri := norm_add_le (t.1 w * diffMonomial v t.2 w) (evalDiffPoly v ts w)
      unfold evalDiffPoly at hts htri; nlinarith
  let N_len : ℝ := (TP.length : ℝ) + (TQ.length : ℝ) + 1
  have hN_pos : 1 ≤ N_len := by
    dsimp only [N_len]
    linarith [Nat.cast_nonneg (α := ℝ) TP.length, Nat.cast_nonneg (α := ℝ) TQ.length]
  refine isLogSmallEntire_of_pointwise_logDeriv_sum_bound A.get K D hP_diff hv hv_ne hN_pos hA_sm
    fun w hw ↦ ?_
  rcases le_or_gt ‖v w‖ 1 with hle | hgt
  · rw [heqP w]
    have hb := hlist_norm TP w (S w ^ D) (by positivity) fun t ht ↦
      ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem ht)),
        (norm_diffMonomial_le w hw t.2 (hord_TP t ht)).trans
          ((mul_le_mul (pow_le_one₀ (norm_nonneg _) hle)
            (pow_le_pow_right₀ (hS1 w) ((hTP t ht).2.trans (le_max_left dP m)))
            (by positivity) zero_le_one).trans_eq (one_mul _))⟩
    have := mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (A.get i w))
      (by positivity : 0 ≤ S w ^ D)
    dsimp only [N_len] at *; nlinarith
  · have hb := hlist_norm TQ w (‖v w‖ ^ m * S w ^ D) (by positivity) fun t ht ↦
      ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ht)),
        (norm_diffMonomial_le w hw t.2 (hord_TQ t ht)).trans
          (mul_le_mul (pow_le_pow_right₀ hgt.le (hTQ t ht).2)
            (pow_le_pow_right₀ (hS1 w) ((hTQ t ht).2.trans (le_max_right dP m)))
            (by positivity) (by positivity))⟩
    refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans hgt) m)
    have := mul_nonneg (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (A.get i w))
      (by positivity : 0 ≤ ‖v w‖ ^ m * S w ^ D)
    calc ‖P w‖ * ‖v w‖ ^ m = ‖evalDiffPoly v TQ w‖ := by
          rw [← heqQ w, ← heq w, norm_mul, norm_pow, mul_comm]
      _ ≤ N_len * (∑ i : Fin A.length, ‖A.get i w‖) * (‖v w‖ ^ m * S w ^ D) := by
          dsimp only [N_len] at *; nlinarith
      _ = ((N_len * ∑ i : Fin A.length, ‖A.get i w‖) * S w ^ D) * ‖v w‖ ^ m := by ring

/-! ### Tumura--Clunie Reduction and Bell-Polynomial Elimination -/

private lemma isSmallDiffPoly_bell_tschirnhaus {g ψ : ℂ → ℂ} {n : ℕ} (hg : Differentiable ℂ g)
    (hψ_sm : IsLogSmallEntire (deriv ψ) (deriv g))
    (hH_sm : IsLogSmallEntire (fun z ↦ deriv ψ z * deriv g z - (n : ℂ) * deriv (deriv g) z)
      (deriv g))
    (hn : 2 ≤ n) :
    let h : ℂ → ℂ := deriv g
    let α : ℂ → ℂ := fun z ↦ ((n - 1 : ℕ) : ℂ) * (2 * (n : ℂ))⁻¹ * deriv ψ z
    let u : ℂ → ℂ := h + α
    ∃ Q₂ : ℂ → ℂ, IsSmallDiffPoly Q₂ u h (n - 2) ∧
      ∀ z : ℂ, diffBell n g z = u z ^ n + Q₂ z := by
  intro h α u
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_sm : IsLogSmallEntire α h := isLogSmallEntire_const_mul _ hψ_sm
  have hu_diff : Differentiable ℂ u := hg.deriv.add hα_sm.differentiable
  let H : ℂ → ℂ := fun z ↦ deriv ψ z * h z - (n : ℂ) * deriv h z
  have hHu_sm : IsLogSmallEntire (fun z ↦ deriv ψ z * u z - (n : ℂ) * deriv u z) h := by
    rw [show (fun z ↦ deriv ψ z * u z - (n : ℂ) * deriv u z) =
        H + (deriv ψ * α - fun z ↦ (n : ℂ) * deriv α z) by
      ext z
      have hd_u : deriv u z = deriv h z + deriv α z :=
        ((hg.deriv z).hasDerivAt.add (hα_sm.differentiable z).hasDerivAt).deriv
      dsimp only [H, u, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; rw [hd_u]; ring]
    exact isLogSmallEntire_add hH_sm (isLogSmallEntire_sub (isLogSmallEntire_mul hψ_sm hα_sm)
      (isLogSmallEntire_const_mul _ (isLogSmallEntire_deriv hα_sm)))
  let a₀ : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * deriv ψ z
  let b₀ : ℂ → ℂ := fun z ↦ -(n : ℂ)⁻¹ * (deriv ψ z * u z - (n : ℂ) * deriv u z)
  have ha₀_sm : IsLogSmallEntire a₀ h := isLogSmallEntire_const_mul _ hψ_sm
  have hb₀_sm : IsLogSmallEntire b₀ h := isLogSmallEntire_const_mul _ hHu_sm
  have hdu : ∀ z : ℂ, deriv u z = a₀ z * u z + b₀ z := fun z ↦ by
    dsimp only [a₀, b₀]; field_simp [hn_ne]; ring
  let b1 : ℕ → ℂ := fun k ↦ (k : ℂ) * ((k : ℂ) - (n : ℂ)) / 2
  have hrep : ∀ k : ℕ, 2 ≤ k → ∃ Q_k : ℂ → ℂ, IsSmallDiffPoly Q_k u h (k - 2) ∧
      ∀ z : ℂ, diffBell k g z = u z ^ k + (b1 k * a₀ z) * u z ^ (k - 1) + Q_k z := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk with h2 | hgt2
      · have hm1 : m = 1 := by omega
        subst hm1
        let Q_base : ℂ → ℂ := b₀ - deriv α + α * α
        have hQb_sm : IsLogSmallEntire Q_base h :=
          isLogSmallEntire_add (isLogSmallEntire_sub hb₀_sm (isLogSmallEntire_deriv hα_sm))
            (isLogSmallEntire_mul hα_sm hα_sm)
        refine ⟨Q_base, isSmallDiffPoly_of_isLogSmallEntire u hQb_sm 0, fun z ↦ ?_⟩
        have hB1 : diffBell 1 g = h := funext fun w ↦ by
          rw [diffBell_succ, show deriv (diffBell 0 g) w = 0 from deriv_const w 1, diffBell_zero]
          ring
        have hd_h : deriv h z = a₀ z * u z + b₀ z - deriv α z := by
          rw [show h = u - α by ext w; simp [u],
            ((hu_diff z).hasDerivAt.sub (hα_sm.differentiable z).hasDerivAt).deriv, hdu z]
        have hα_a0 : α z = ((n - 1 : ℕ) : ℂ) / 2 * a₀ z := by dsimp only [α, a₀]; ring
        rw [diffBell_succ, hB1, hd_h, show h z = u z - α z from by simp [u],
          show deriv g z = u z - α z from by simp [u, h]]
        dsimp only [Q_base, b1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        rw [hα_a0]; push_cast [show 1 ≤ n by omega]; norm_num; ring
      · obtain ⟨Q_m, hQm_poly, hQm_eq⟩ := ih (by omega)
        have hQm_diff := differentiable_of_isSmallDiffPoly hu_diff hQm_poly
        let c1_m : ℂ → ℂ := fun z ↦ b1 m * a₀ z
        have hc1_sm : IsLogSmallEntire c1_m h := isLogSmallEntire_const_mul _ ha₀_sm
        let d2 : ℂ → ℂ := fun z ↦ (m : ℂ) * b₀ z + deriv c1_m z +
          ((m - 1 : ℕ) : ℂ) * c1_m z * a₀ z - α z * c1_m z
        have hd2_sm : IsLogSmallEntire d2 h := isLogSmallEntire_sub (isLogSmallEntire_add
          (isLogSmallEntire_add
            (isLogSmallEntire_const_mul _ hb₀_sm) (isLogSmallEntire_deriv hc1_sm))
          (isLogSmallEntire_mul (isLogSmallEntire_const_mul _ hc1_sm) ha₀_sm))
          (isLogSmallEntire_mul hα_sm hc1_sm)
        let d3 : ℂ → ℂ := fun z ↦ ((m - 1 : ℕ) : ℂ) * c1_m z * b₀ z
        have hd3_sm : IsLogSmallEntire d3 h :=
          isLogSmallEntire_mul (isLogSmallEntire_const_mul _ hc1_sm) hb₀_sm
        let Q_next : ℂ → ℂ := deriv Q_m + iteratedDeriv 0 u * Q_m - α * Q_m +
          d2 * (fun z ↦ u z ^ (m - 1)) + d3 * (fun z ↦ u z ^ (m - 2))
        refine ⟨Q_next, ?_, fun z ↦ ?_⟩
        · have h1 : IsSmallDiffPoly (iteratedDeriv 0 u * Q_m) u h (m - 1) := by
            rw [show m - 1 = (m - 2) + 1 by omega]
            exact isSmallDiffPoly_mul_iteratedDeriv 0 hQm_poly
          rw [show m + 1 - 2 = m - 1 by omega]
          exact isSmallDiffPoly_add (isSmallDiffPoly_add (isSmallDiffPoly_sub
            (isSmallDiffPoly_add (isSmallDiffPoly_mono (by omega : m - 2 ≤ m - 1)
              (isSmallDiffPoly_deriv hu_diff hQm_poly)) h1)
            (isSmallDiffPoly_mono (by omega : m - 2 ≤ m - 1)
              (isSmallDiffPoly_mul_small hα_sm hQm_poly)))
            (isSmallDiffPoly_mul_small hd2_sm (isSmallDiffPoly_pow u h (m - 1))))
            (isSmallDiffPoly_mono (by omega : m - 2 ≤ m - 1)
              (isSmallDiffPoly_mul_small hd3_sm (isSmallDiffPoly_pow u h (m - 2))))
        · have hBm_fun : diffBell m g =
              ((fun w ↦ u w ^ m) + fun w ↦ c1_m w * u w ^ (m - 1)) + Q_m := by
            ext w; simp [hQm_eq w, c1_m, add_assoc]
          have hdu_pow : ∀ k : ℕ, HasDerivAt (fun w ↦ u w ^ k)
              ((k : ℂ) * u z ^ (k - 1) * (a₀ z * u z + b₀ z)) z := fun k ↦ by
            rw [← hdu z]; exact hasDerivAt_pow_entire hu_diff k z
          have hd_c1 : HasDerivAt (fun w ↦ c1_m w * u w ^ (m - 1))
              (deriv c1_m z * u z ^ (m - 1) +
                c1_m z * ((m - 1 : ℕ) : ℂ) * u z ^ (m - 2) * (a₀ z * u z + b₀ z)) z := by
            simpa [show m - 1 - 1 = m - 2 by omega] using
              (by convert (hc1_sm.differentiable z).hasDerivAt.mul (hdu_pow (m - 1)) using 1; ring :
                HasDerivAt (fun w ↦ c1_m w * u w ^ (m - 1))
                  (deriv c1_m z * u z ^ (m - 1) +
                    c1_m z * ((m - 1 : ℕ) : ℂ) * u z ^ (m - 1 - 1) * (a₀ z * u z + b₀ z)) z)
          have hum1 : u z ^ m = u z * u z ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
          have hum2 : u z ^ (m - 1) = u z * u z ^ (m - 2) := by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          have hd_Bm : deriv (diffBell m g) z =
              ((m : ℂ) * a₀ z * u z ^ m + (m : ℂ) * b₀ z * u z ^ (m - 1) +
                deriv c1_m z * u z ^ (m - 1) +
                c1_m z * ((m - 1 : ℕ) : ℂ) * a₀ z * u z ^ (m - 1) +
                c1_m z * ((m - 1 : ℕ) : ℂ) * b₀ z * u z ^ (m - 2)) + deriv Q_m z := by
            rw [hBm_fun, (((hdu_pow m).add hd_c1).add (hQm_diff z).hasDerivAt).deriv]
            linear_combination -((m : ℂ) * a₀ z) * hum1 -
              (c1_m z * ((m - 1 : ℕ) : ℂ) * a₀ z) * hum2
          have hα_a0 : α z = ((n - 1 : ℕ) : ℂ) / 2 * a₀ z := by dsimp only [α, a₀]; ring
          rw [diffBell_succ, hd_Bm, hQm_eq z, show deriv g z = u z - α z from by simp [u, h],
            Nat.add_sub_cancel]
          dsimp only [Q_next, d2, d3, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          rw [iteratedDeriv_zero, ((ha₀_sm.differentiable z).hasDerivAt.const_mul (b1 m)).deriv,
            pow_succ' (u z) m, hum1, hα_a0]
          dsimp only [c1_m, b1]; push_cast [show 1 ≤ n by omega, show 1 ≤ m by omega]; ring
  obtain ⟨Q_n, hQn_poly, hQn_eq⟩ := hrep n hn
  exact ⟨Q_n, hQn_poly, fun z ↦ by
    rw [hQn_eq z, show b1 n = 0 by dsimp only [b1]; simp, zero_mul, zero_mul, add_zero]⟩

private lemma isLogSmallEntire_evalDiffPoly_sub {u h a b : ℂ → ℂ} (hu : Differentiable ℂ u)
    (ha : IsLogSmallEntire a h) (hb : IsLogSmallEntire b h)
    (hderiv : ∀ z : ℂ, deriv u z = a z * u z + b z) :
    ∀ {Q : ℂ → ℂ} {d : ℕ}, IsSmallDiffPoly Q u h d →
      ∃ c : List (ℂ → ℂ), c.length ≤ d + 1 ∧ (∀ c₀ ∈ c, IsLogSmallEntire c₀ h) ∧
        ∀ z : ℂ, Q z = (c.zipIdx.map fun p ↦ p.1 z * u z ^ p.2).sum := by
  have hlin : ∀ j : ℕ, ∃ p q : ℂ → ℂ, IsLogSmallEntire p h ∧ IsLogSmallEntire q h ∧
      ∀ z : ℂ, iteratedDeriv j u z = p z * u z + q z := by
    intro j; induction j with
    | zero => exact ⟨fun _ ↦ 1, fun _ ↦ 0, isLogSmallEntire_const 1 h, isLogSmallEntire_const 0 h,
        fun _ ↦ by simp⟩
    | succ j ih =>
      obtain ⟨p, q, hp, hq, heq⟩ := ih
      refine ⟨deriv p + p * a, p * b + deriv q,
        isLogSmallEntire_add (isLogSmallEntire_deriv hp) (isLogSmallEntire_mul hp ha),
        isLogSmallEntire_add (isLogSmallEntire_mul hp hb) (isLogSmallEntire_deriv hq), fun z ↦ ?_⟩
      rw [iteratedDeriv_succ, show iteratedDeriv j u = p * u + q from funext heq,
        (((hp.differentiable z).hasDerivAt.mul (hu z).hasDerivAt).add
          (hq.differentiable z).hasDerivAt).deriv, hderiv z]
      simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hadd_poly : ∀ (k : ℕ) (A B : List (ℂ → ℂ)),
      ∃ L : List (ℂ → ℂ), L.length = max A.length B.length ∧
        ((∀ c ∈ A, IsLogSmallEntire c h) → (∀ c ∈ B, IsLogSmallEntire c h) →
          ∀ c ∈ L, IsLogSmallEntire c h) ∧
        ∀ z : ℂ, ((L.zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum =
          ((A.zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum +
          ((B.zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum := by
    intro k A B; induction A generalizing k B with
    | nil => exact ⟨B, by simp, fun _ hB ↦ hB, fun _ ↦ by simp⟩
    | cons x xs ih =>
      cases B with
      | nil => exact ⟨x :: xs, by simp, fun hA _ ↦ hA, fun _ ↦ by simp⟩
      | cons y ys =>
        obtain ⟨L', hL'len, hL'sm, hL'eq⟩ := ih (k + 1) ys
        refine ⟨(x + y) :: L', by simp [hL'len], fun hA hB c hc ↦ ?_, fun z ↦ ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact isLogSmallEntire_add (hA x (List.mem_cons_self ..)) (hB y (List.mem_cons_self ..))
          · exact hL'sm (fun s hs ↦ hA s (List.mem_cons_of_mem _ hs))
              (fun s hs ↦ hB s (List.mem_cons_of_mem _ hs)) c hc
        · simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, Pi.add_apply]
          rw [hL'eq z]; ring
  have hscale_poly : ∀ (k : ℕ) (a₀ : ℂ → ℂ) (L : List (ℂ → ℂ)) (z : ℂ),
      (((L.map (a₀ * ·)).zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum =
        a₀ z * ((L.zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum := fun k a₀ L z ↦ by
    induction L generalizing k with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.zipIdx_cons, List.sum_cons, Pi.mul_apply, ih (k + 1)]; ring
  have hmono : ∀ l : List ℕ, ∃ c : List (ℂ → ℂ), c.length ≤ l.length + 1 ∧
      (∀ c₀ ∈ c, IsLogSmallEntire c₀ h) ∧
      ∀ z : ℂ, diffMonomial u l z = (c.zipIdx.map fun p ↦ p.1 z * u z ^ p.2).sum := fun l ↦ by
    induction l with
    | nil => exact ⟨[fun _ ↦ 1], by simp, by simp [isLogSmallEntire_const 1 h],
        fun _ ↦ by simp⟩
    | cons j tl ih =>
      obtain ⟨p, q, hp, hq, heq_j⟩ := hlin j; obtain ⟨c, hclen, hcsm, hceq⟩ := ih
      have hshift_eq : ∀ z : ℂ,
          (((fun _ ↦ (0 : ℂ)) :: c.map (p * ·)).zipIdx.map fun t ↦ t.1 z * u z ^ t.2).sum =
            p z * u z * (c.zipIdx.map fun t ↦ t.1 z * u z ^ t.2).sum := fun z ↦ by
        have hgen : ∀ (k : ℕ) (L : List (ℂ → ℂ)),
            ((L.zipIdx (k + 1)).map fun t ↦ t.1 z * u z ^ t.2).sum =
              u z * ((L.zipIdx k).map fun t ↦ t.1 z * u z ^ t.2).sum := fun k L ↦ by
          induction L generalizing k with
          | nil => simp
          | cons s ss ihs =>
            simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ihs (k + 1), pow_succ']; ring
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, zero_mul, zero_add]
        rw [hgen 0 (c.map (p * ·)), hscale_poly 0 p c z]; ring
      obtain ⟨L, hLlen, hLsm, hLeq⟩ := hadd_poly 0 ((fun _ ↦ 0) :: c.map (p * ·)) (c.map (q * ·))
      refine ⟨L, by simp at hLlen ⊢; omega, hLsm ?_ ?_, fun z ↦ ?_⟩
      · intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · exact isLogSmallEntire_const 0 h
        · rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩; exact isLogSmallEntire_mul hp (hcsm s₀ hs₀)
      · intro s hs; rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
        exact isLogSmallEntire_mul hq (hcsm s₀ hs₀)
      · rw [diffMonomial_cons, heq_j z, hceq z, hLeq z, hshift_eq z, hscale_poly 0 q c z]; ring
  intro Q d ⟨T, hT, heqQ⟩
  have hlist : ∀ M : List ((ℂ → ℂ) × List ℕ), (∀ t ∈ M, IsLogSmallEntire t.1 h ∧ t.2.length ≤ d) →
      ∃ c : List (ℂ → ℂ), c.length ≤ d + 1 ∧ (∀ c₀ ∈ c, IsLogSmallEntire c₀ h) ∧
        ∀ z : ℂ, evalDiffPoly u M z = (c.zipIdx.map fun p ↦ p.1 z * u z ^ p.2).sum := fun M hM ↦ by
    induction M with
    | nil => exact ⟨[], by simp, by simp, fun _ ↦ by simp [evalDiffPoly]⟩
    | cons t ts ih =>
      obtain ⟨ht_sm, ht_len⟩ := hM t (List.mem_cons_self ..)
      obtain ⟨c₁, hc₁_len, hc₁_sm, hc₁_eq⟩ := hmono t.2
      obtain ⟨c₂, hc₂_len, hc₂_sm, hc₂_eq⟩ := ih fun s hs ↦ hM s (List.mem_cons_of_mem _ hs)
      obtain ⟨L, hLlen, hLsm, hLeq⟩ := hadd_poly 0 (c₁.map (t.1 * ·)) c₂
      refine ⟨L, by simp at hLlen ⊢; omega, hLsm ?_ hc₂_sm, fun z ↦ ?_⟩
      · intro s hs; rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
        exact isLogSmallEntire_mul ht_sm (hc₁_sm s₀ hs₀)
      · change t.1 z * diffMonomial u t.2 z + evalDiffPoly u ts z = _
        rw [hc₁_eq z, hc₂_eq z, hLeq z, hscale_poly 0 t.1 c₁ z]
  obtain ⟨c, hclen, hcsm, hce⟩ := hlist T hT
  exact ⟨c, hclen, hcsm, fun z ↦ (heqQ z).trans (hce z)⟩

private lemma isLogSmallEntire_of_mul_pow_eq_isSmallDiffPoly {u h a b c_lead Q : ℂ → ℂ} {m : ℕ}
    (hu : Differentiable ℂ u) (hh : Differentiable ℂ h) (hh_ne : ∃ z₀ : ℂ, h z₀ ≠ 0)
    (ha : IsLogSmallEntire a h) (hb : IsLogSmallEntire b h)
    (hc : IsLogSmallEntire c_lead h) (hc_ne : ∃ z₁ : ℂ, c_lead z₁ ≠ 0)
    (hderiv : ∀ z : ℂ, deriv u z = a z * u z + b z)
    (hQ : IsSmallDiffPoly Q u h m) (heq : ∀ z : ℂ, c_lead z * u z ^ (m + 1) = Q z) :
    IsLogSmallEntire u h := by
  obtain ⟨d, hd_len, hd_sm, hd_eq⟩ := isLogSmallEntire_evalDiffPoly_sub hu ha hb hderiv hQ
  have hnorm_sum : ∀ z : ℂ, 1 < ‖u z‖ →
      ‖(d.zipIdx.map fun p ↦ p.1 z * u z ^ p.2).sum‖ ≤
        (d.map fun c ↦ ‖c z‖).sum * ‖u z‖ ^ m := fun z hgt ↦ by
    have hgen : ∀ (k : ℕ) (L : List (ℂ → ℂ)), k + L.length ≤ m + 1 →
        ‖((L.zipIdx k).map fun p ↦ p.1 z * u z ^ p.2).sum‖ ≤
          (L.map fun c ↦ ‖c z‖).sum * ‖u z‖ ^ m := fun k L hk ↦ by
      induction L generalizing k with
      | nil => simp
      | cons c cs ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, add_mul]
        have hk_le : k ≤ m := by simp at hk; omega
        have hhead : ‖c z * u z ^ k‖ ≤ ‖c z‖ * ‖u z‖ ^ m := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hgt.le hk_le) (norm_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add hhead (ih (k + 1) (by simp at hk ⊢; omega)))
    exact hgen 0 d (by simpa using hd_len)
  let A : List (ℂ → ℂ) := c_lead :: d
  have hA_sm : ∀ i : Fin A.length, IsLogSmallEntire (A.get i) h := fun i ↦ by
    rcases List.mem_cons.mp (List.get_mem A i) with h1 | hm <;> [exact h1 ▸ hc; exact hd_sm _ hm]
  have hsum_eq : ∀ (L : List (ℂ → ℂ)) (w : ℂ),
      (L.map fun c ↦ ‖c w‖).sum = ∑ i : Fin L.length, ‖L.get i w‖ := fun L w ↦ by
    induction L with
    | nil => simp
    | cons x xs ihx =>
      rw [List.map_cons, List.sum_cons, ihx]
      exact (Fin.sum_univ_succ fun i : Fin (x :: xs).length ↦ ‖(x :: xs).get i w‖).symm
  have hcu : IsLogSmallEntire (c_lead * u) h :=
    isLogSmallEntire_of_pointwise_logDeriv_sum_bound A.get 0 0 (hc.differentiable.mul hu)
      hh hh_ne le_rfl hA_sm fun z _ ↦ by
        rw [pow_zero, mul_one, one_mul, ← hsum_eq A z]
        simp only [A, List.map_cons, List.sum_cons]
        rcases le_or_gt ‖u z‖ 1 with hle | hgt
        · rw [Pi.mul_apply, norm_mul]
          have hsnn : 0 ≤ (d.map fun c ↦ ‖c z‖).sum := List.sum_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact norm_nonneg _
          linarith [mul_le_of_le_one_right (norm_nonneg (c_lead z)) hle]
        · have hum_pos : 0 < ‖u z‖ ^ m := pow_pos (zero_lt_one.trans hgt) m
          refine le_of_mul_le_mul_right ?_ hum_pos
          calc ‖(c_lead * u) z‖ * ‖u z‖ ^ m
              = ‖c_lead z * u z ^ (m + 1)‖ := by
                rw [Pi.mul_apply, norm_mul, norm_mul, pow_succ, norm_mul, norm_pow]; ring
            _ = ‖(d.zipIdx.map fun p ↦ p.1 z * u z ^ p.2).sum‖ := by rw [heq z, hd_eq z]
            _ ≤ (d.map fun c ↦ ‖c z‖).sum * ‖u z‖ ^ m := hnorm_sum z hgt
            _ ≤ (‖c_lead z‖ + (d.map fun c ↦ ‖c z‖).sum) * ‖u z‖ ^ m :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hum_pos.le
  rw [mul_comm] at hcu
  exact isLogSmallEntire_of_mul_small hu hc hcu hc_ne

private lemma eq_zero_of_deriv_eq_half_sq {a : ℂ → ℂ} (ha : Differentiable ℂ a)
    (hricc : ∀ z : ℂ, deriv a z = 2⁻¹ * a z ^ 2) : ∀ z : ℂ, a z = 0 := by
  by_contra hne; push Not at hne; obtain ⟨z₀, hz₀⟩ := hne
  have ha_sm : IsLogSmallEntire a a := by
    refine isLogSmallEntire_of_pointwise_logDeriv_sum_bound (fun _ : Fin 1 ↦ fun _ ↦ 1) 2 1
      ha ha ⟨z₀, hz₀⟩ (by norm_num : (1 : ℝ) ≤ 2) (fun _ ↦ isLogSmallEntire_const 1 a)
      fun w hw ↦ ?_
    have ha_eq : ‖a w‖ = 2 * ‖iteratedDeriv 1 a w / a w‖ := by
      have heq : a w = 2 * (iteratedDeriv 1 a w / a w) := by
        rw [iteratedDeriv_one, hricc w]; field_simp [hw]
      conv_lhs => rw [heq, norm_mul, norm_ofNat]
    have hle : ‖iteratedDeriv 1 a w / a w‖ ≤
        1 + ∑ j ∈ Finset.range 2, ‖iteratedDeriv j a w / a w‖ :=
      (Finset.single_le_sum (f := fun j ↦ ‖iteratedDeriv j a w / a w‖) (fun _ _ ↦ norm_nonneg _)
        (by simp)).trans (le_add_of_nonneg_left zero_le_one)
    rw [Finset.univ_unique, Finset.sum_singleton, norm_one, mul_one, pow_one, ha_eq]; linarith
  obtain ⟨P, hP⟩ := exists_polynomial_of_isLogSmallEntire_self ha_sm
  have hP_eq : ∀ z : ℂ,
      (Polynomial.derivative P).eval z = (Polynomial.C (2⁻¹ : ℂ) * P ^ 2).eval z := fun z ↦ by
    have hd : deriv (fun w ↦ P.eval w) z = deriv a z :=
      congrFun (congrArg deriv (funext hP).symm) z
    rw [← Polynomial.deriv (p := P) (x := z), hd, hricc z, hP z]; simp [pow_two]
  rcases eq_or_ne P 0 with rfl | hP0
  · exact hz₀ (by simpa using hP z₀)
  · have hdeg := congrArg Polynomial.natDegree (Polynomial.funext hP_eq)
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_pow] at hdeg
    have hdeg0 : P.natDegree = 0 := by have := Polynomial.natDegree_derivative_le P; omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have hc2 : (2⁻¹ : ℂ) * c ^ 2 = 0 := by simpa using (hP_eq 0).symm
    exact hz₀ (by simp [hP z₀, sq_eq_zero_iff.mp ((mul_eq_zero.mp hc2).resolve_left (by norm_num))])

private lemma exists_small_of_diffBell_eq_pow_const_deriv {g a : ℂ → ℂ} {n : ℕ}
    (hg : Differentiable ℂ g) (hh_ne : ∃ z₀ : ℂ, deriv g z₀ ≠ 0)
    (ha_sm : IsLogSmallEntire a (deriv g))
    (hderiv : ∀ z : ℂ, deriv (fun w ↦ deriv g w + ((n - 1 : ℕ) : ℂ) / 2 * a w) z =
      a z * (deriv g z + ((n - 1 : ℕ) : ℂ) / 2 * a z))
    (hn : 2 ≤ n)
    (hB_eq : ∀ z : ℂ, diffBell n g z = (deriv g z + ((n - 1 : ℕ) : ℂ) / 2 * a z) ^ n) :
    IsLogSmallEntire (deriv g) (deriv g) := by
  let h : ℂ → ℂ := deriv g
  let α : ℂ → ℂ := fun z ↦ ((n - 1 : ℕ) : ℂ) / 2 * a z
  let u : ℂ → ℂ := h + α
  have hu_diff : Differentiable ℂ u := hg.deriv.add (ha_sm.differentiable.const_mul _)
  have hα_sm : IsLogSmallEntire α h := isLogSmallEntire_const_mul _ ha_sm
  have hderiv_u : ∀ z : ℂ, deriv u z = a z * u z := hderiv
  let b1 : ℕ → ℂ := fun k ↦ (k : ℂ) * ((k : ℂ) - (n : ℂ)) / 2
  let ba : ℕ → ℂ := fun k ↦ (k : ℂ) * ((k : ℂ) - 1) *
    (3 * (k : ℂ) ^ 2 - 6 * (k : ℂ) * (n : ℂ) - 5 * (k : ℂ) + 3 * (n : ℂ) ^ 2 + 6 * (n : ℂ) + 1) / 24
  let bda : ℕ → ℂ := fun k ↦ (k : ℂ) * ((k : ℂ) - 1) * (2 * (k : ℂ) - 1 - 3 * (n : ℂ)) / 12
  have hrep : ∀ k : ℕ, 2 ≤ k → ∃ Q_k : ℂ → ℂ, (k = 2 → ∀ z : ℂ, Q_k z = 0) ∧
      IsSmallDiffPoly Q_k u h (k - 3) ∧
      ∀ z : ℂ, diffBell k g z =
        u z ^ k + (b1 k * a z) * u z ^ (k - 1) +
          (ba k * a z ^ 2 + bda k * deriv a z) * u z ^ (k - 2) + Q_k z := by
    intro k hk; induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk with h2 | hgt2
      · have hm1 : m = 1 := by omega
        subst hm1
        refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl,
          isSmallDiffPoly_of_isLogSmallEntire u (isLogSmallEntire_const 0 h) 0, fun z ↦ ?_⟩
        have hB1 : diffBell 1 g = h := funext fun w ↦ by
          rw [diffBell_succ, show deriv (diffBell 0 g) w = 0 from deriv_const w 1, diffBell_zero]
          ring
        have hd_h : deriv h z = a z * u z - ((n - 1 : ℕ) : ℂ) / 2 * deriv a z := by
          have hsub : h = u - fun w ↦ ((n - 1 : ℕ) : ℂ) / 2 * a w := by
            ext w; dsimp only [u, α, h, Pi.sub_apply, Pi.add_apply]; ring
          rw [hsub, ((hu_diff z).hasDerivAt.sub
              ((ha_sm.differentiable.const_mul _ z).hasDerivAt)).deriv,
            hderiv_u z, ((ha_sm.differentiable z).hasDerivAt.const_mul _).deriv]
        rw [diffBell_succ, hB1, hd_h, show h z = u z - α z from by simp [u],
          show deriv g z = u z - α z from by simp [u, h]]
        dsimp only [b1, ba, bda, α]; push_cast [show 1 ≤ n by omega]; norm_num; ring
      · obtain ⟨Q_m, hQm_2, hQm_poly, hQm_eq⟩ := ih (by omega)
        have hQm_diff := differentiable_of_isSmallDiffPoly hu_diff hQm_poly
        let c1_m : ℂ → ℂ := fun z ↦ b1 m * a z
        let c2_m : ℂ → ℂ := fun z ↦ ba m * a z ^ 2 + bda m * deriv a z
        have hc1_sm : IsLogSmallEntire c1_m h := isLogSmallEntire_const_mul _ ha_sm
        have hc2_sm : IsLogSmallEntire c2_m h := isLogSmallEntire_add
          (isLogSmallEntire_const_mul _ (isLogSmallEntire_sq ha_sm))
          (isLogSmallEntire_const_mul _ (isLogSmallEntire_deriv ha_sm))
        let d2 : ℂ → ℂ := fun z ↦ deriv c2_m z + ((m - 2 : ℕ) : ℂ) * a z * c2_m z - α z * c2_m z
        have hd2_sm : IsLogSmallEntire d2 h := isLogSmallEntire_sub
          (isLogSmallEntire_add (isLogSmallEntire_deriv hc2_sm)
            (isLogSmallEntire_mul (isLogSmallEntire_const_mul _ ha_sm) hc2_sm))
          (isLogSmallEntire_mul hα_sm hc2_sm)
        let Q_next : ℂ → ℂ :=
          deriv Q_m + iteratedDeriv 0 u * Q_m - α * Q_m + d2 * (fun z ↦ u z ^ (m - 2))
        refine ⟨Q_next, fun h2 ↦ by omega, ?_, fun z ↦ ?_⟩
        · have h1 := isSmallDiffPoly_mono (by omega : m - 3 ≤ m - 2)
            (isSmallDiffPoly_deriv hu_diff hQm_poly)
          have h2 : IsSmallDiffPoly (iteratedDeriv 0 u * Q_m) u h (m - 2) := by
            rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm2
            · rw [show Q_m = fun _ ↦ 0 from funext (hQm_2 rfl),
                show iteratedDeriv 0 u * (fun _ : ℂ ↦ (0 : ℂ)) = fun _ ↦ 0 by ext; simp]
              exact isSmallDiffPoly_of_isLogSmallEntire u (isLogSmallEntire_const 0 h) 0
            · rw [show m - 2 = (m - 3) + 1 by omega]
              exact isSmallDiffPoly_mul_iteratedDeriv 0 hQm_poly
          rw [show m + 1 - 3 = m - 2 by omega]
          exact isSmallDiffPoly_add (isSmallDiffPoly_sub (isSmallDiffPoly_add h1 h2)
            (isSmallDiffPoly_mono (by omega : m - 3 ≤ m - 2)
              (isSmallDiffPoly_mul_small hα_sm hQm_poly)))
            (isSmallDiffPoly_mul_small hd2_sm (isSmallDiffPoly_pow u h (m - 2)))
        · have hBm_fun : diffBell m g =
              ((fun w ↦ u w ^ m) + fun w ↦ c1_m w * u w ^ (m - 1)) +
                ((fun w ↦ c2_m w * u w ^ (m - 2)) + Q_m) := by
            ext w; simp [hQm_eq w, c1_m, c2_m, add_assoc]
          have hdu_pow : ∀ k : ℕ, HasDerivAt (fun w ↦ u w ^ k)
              ((k : ℂ) * u z ^ (k - 1) * (a z * u z)) z := fun k ↦ by
            rw [← hderiv_u z]; exact hasDerivAt_pow_entire hu_diff k z
          have hd_c1 : HasDerivAt (fun w ↦ c1_m w * u w ^ (m - 1))
              (deriv c1_m z * u z ^ (m - 1) +
                c1_m z * ((m - 1 : ℕ) : ℂ) * u z ^ (m - 2) * (a z * u z)) z := by
            simpa [show m - 1 - 1 = m - 2 by omega] using
              (by convert (hc1_sm.differentiable z).hasDerivAt.mul (hdu_pow (m - 1)) using 1; ring :
                HasDerivAt (fun w ↦ c1_m w * u w ^ (m - 1))
                  (deriv c1_m z * u z ^ (m - 1) +
                    c1_m z * ((m - 1 : ℕ) : ℂ) * u z ^ (m - 1 - 1) * (a z * u z)) z)
          have hd_c2 : HasDerivAt (fun w ↦ c2_m w * u w ^ (m - 2))
              (deriv c2_m z * u z ^ (m - 2) +
                c2_m z * ((m - 2 : ℕ) : ℂ) * u z ^ (m - 3) * (a z * u z)) z := by
            simpa [show m - 2 - 1 = m - 3 by omega] using
              (by convert (hc2_sm.differentiable z).hasDerivAt.mul (hdu_pow (m - 2)) using 1; ring :
                HasDerivAt (fun w ↦ c2_m w * u w ^ (m - 2))
                  (deriv c2_m z * u z ^ (m - 2) +
                    c2_m z * ((m - 2 : ℕ) : ℂ) * u z ^ (m - 2 - 1) * (a z * u z)) z)
          have hum1 : u z ^ m = u z * u z ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
          have hum2 : u z ^ (m - 1) = u z * u z ^ (m - 2) := by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          have hd_Bm : deriv (diffBell m g) z =
              ((m : ℂ) * a z * u z ^ m +
                (deriv c1_m z * u z ^ (m - 1) + c1_m z * ((m - 1 : ℕ) : ℂ) * a z * u z ^ (m - 1)) +
                (deriv c2_m z * u z ^ (m - 2) + c2_m z * ((m - 2 : ℕ) : ℂ) * a z * u z ^ (m - 2))) +
                deriv Q_m z := by
            rw [hBm_fun, ((((hdu_pow m).add hd_c1).add
              (hd_c2.add (hQm_diff z).hasDerivAt))).deriv]
            have hm3 : ((m - 2 : ℕ) : ℂ) * (u z ^ (m - 3) * u z) =
                ((m - 2 : ℕ) : ℂ) * u z ^ (m - 2) := by
              rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm2'
              · simp
              · congr 1
                conv_rhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
            linear_combination -((m : ℂ) * a z) * hum1 -
              (c1_m z * ((m - 1 : ℕ) : ℂ) * a z) * hum2 + (c2_m z * a z) * hm3
          rw [diffBell_succ, hd_Bm, hQm_eq z, show deriv g z = u z - α z from by simp [u, h],
            Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
          dsimp only [Q_next, d2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          rw [iteratedDeriv_zero, ((ha_sm.differentiable z).hasDerivAt.const_mul (b1 m)).deriv,
            pow_succ' (u z) m, hum1, hum2]
          dsimp only [c1_m, c2_m, b1, ba, bda, α]
          push_cast [show 1 ≤ n by omega, show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
  obtain ⟨Q_n, hQn_0, hQn_poly, hQn_eq⟩ := hrep n hn
  let c_lead : ℂ → ℂ := fun z ↦ ba n * a z ^ 2 + bda n * deriv a z
  have hc_sm : IsLogSmallEntire c_lead h := isLogSmallEntire_add
    (isLogSmallEntire_const_mul _ (isLogSmallEntire_sq ha_sm))
    (isLogSmallEntire_const_mul _ (isLogSmallEntire_deriv ha_sm))
  have hzero_rel : ∀ z : ℂ, c_lead z * u z ^ (n - 2) = (-Q_n) z := fun z ↦ by
    have := hQn_eq z
    rw [hB_eq z, show b1 n = 0 by dsimp only [b1]; simp, zero_mul, zero_mul, add_zero] at this
    have hu_z : deriv g z + ((n - 1 : ℕ) : ℂ) / 2 * a z = u z := rfl
    rw [hu_z] at this; dsimp only [c_lead, Pi.neg_apply]; linear_combination -this
  have h_of_u_sm : IsLogSmallEntire u h → IsLogSmallEntire h h := fun hu_sm ↦ by
    have hsub := isLogSmallEntire_sub hu_sm hα_sm; rwa [show u - α = h by ext z; simp [u]] at hsub
  by_cases hc_zero : ∀ z : ℂ, c_lead z = 0
  · have hricc : ∀ z : ℂ, deriv a z = 2⁻¹ * a z ^ 2 := fun z ↦ by
      have hc_z : ba n * a z ^ 2 + bda n * deriv a z = 0 := hc_zero z
      have hfac_ne : (n : ℂ) * ((n : ℂ) ^ 2 - 1) ≠ 0 := by
        rw [show (n : ℂ) ^ 2 - 1 = ((n : ℂ) - 1) * ((n : ℂ) + 1) by ring]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1)))
            (by exact_mod_cast (by omega : n + 1 ≠ 0)))
      have h12 : ((n : ℂ) * ((n : ℂ) ^ 2 - 1)) * (deriv a z - 2⁻¹ * a z ^ 2) = 0 := by
        dsimp only [ba, bda] at hc_z; linear_combination -12 * hc_z
      exact sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hfac_ne)
    have hcu := is_const_of_deriv_eq_zero hu_diff fun z ↦ by
      rw [hderiv_u z, eq_zero_of_deriv_eq_half_sq ha_sm.differentiable hricc z, zero_mul]
    refine h_of_u_sm ?_
    rw [show u = fun _ ↦ u 0 from funext fun z ↦ hcu z 0]; exact isLogSmallEntire_const (u 0) h
  · push Not at hc_zero; obtain ⟨z₁, hz₁⟩ := hc_zero
    rcases eq_or_lt_of_le hn with rfl | hgt2
    · exact False.elim (hz₁ (by simpa [hQn_0 rfl z₁] using hzero_rel z₁))
    · have hnegQ : IsSmallDiffPoly (-Q_n) u h (n - 3) := by
        rw [show -Q_n = (fun _ ↦ (-1 : ℂ)) * Q_n by ext z; simp]
        exact isSmallDiffPoly_mul_small (isLogSmallEntire_const (-1) h) hQn_poly
      exact h_of_u_sm (isLogSmallEntire_of_mul_pow_eq_isSmallDiffPoly hu_diff hg.deriv hh_ne ha_sm
        (isLogSmallEntire_const 0 h) hc_sm ⟨z₁, hz₁⟩ (fun z ↦ by simpa using hderiv_u z)
        hnegQ fun z ↦ by rw [show (n - 3) + 1 = n - 2 by omega]; exact hzero_rel z)

private lemma exists_const_deriv_of_diffBell_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {n : ℕ} (hn : 2 ≤ n) (hBn : ∀ z : ℂ, diffBell n g z ≠ 0) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ z : ℂ, deriv g z = α := by
  by_cases hh_zero : ∀ z : ℂ, deriv g z = 0
  · exfalso
    obtain ⟨α, hα0, hα⟩ := exists_const_deriv_of_polynomial_diffBell_ne_zero hg
      (P := 0) (fun z ↦ by simp [hh_zero z]) hn hBn
    exact hα0 (by simpa [hh_zero 0] using (hα 0).symm)
  push Not at hh_zero; obtain ⟨z₀, hz₀⟩ := hh_zero
  have hB_diff := differentiable_diffBell hg n
  obtain ⟨ψ, hψ_diff, hψ_exp⟩ := exists_differentiable_exp_eq hB_diff hBn
  have hd_B : ∀ z : ℂ, deriv (diffBell n g) z = diffBell n g z * deriv ψ z := fun z ↦ by
    rw [show diffBell n g = fun w ↦ Complex.exp (ψ w) from funext fun w ↦ (hψ_exp w).symm]
    exact ((Complex.hasDerivAt_exp (ψ z)).comp z (hψ_diff z).hasDerivAt).deriv
  let h : ℂ → ℂ := deriv g
  have hψ_sm := isLogSmallEntire_logDeriv_diffBell hg hψ_diff hψ_exp ⟨z₀, hz₀⟩
  obtain ⟨L, hL_len, _, hL_sum⟩ := exists_diffBellTail_eq_sum_diffMonomial hg n
  have hR_poly : IsSmallDiffPoly (diffBellTail n g) h h (n - 1) := by
    refine ⟨L.map fun l ↦ (fun _ ↦ (1 : ℂ), l), fun t ht ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_map.mp ht with ⟨l, hl, rfl⟩
      exact ⟨isLogSmallEntire_const 1 h, Nat.le_sub_one_of_lt (hL_len l hl)⟩
    · simp only [evalDiffPoly, List.map_map, Function.comp_def, one_mul]; exact hL_sum z
  let H : ℂ → ℂ := fun z ↦ deriv ψ z * h z - (n : ℂ) * deriv h z
  have hH_rel : ∀ z : ℂ, h z ^ (n - 1) * H z =
      deriv (diffBellTail n g) z - deriv ψ z * diffBellTail n g z := fun z ↦ by
    have hd_sum : deriv (diffBell n g) z =
        (n : ℂ) * h z ^ (n - 1) * deriv h z + deriv (diffBellTail n g) z := by
      rw [show diffBell n g = (fun w ↦ h w ^ n) + diffBellTail n g from
        funext fun w ↦ diffBell_eq_pow_add_tail n g w]
      exact ((hasDerivAt_pow_entire hg.deriv n z).add
        (differentiable_diffBellTail hg n z).hasDerivAt).deriv
    have h_eq : h z ^ n * deriv ψ z + deriv ψ z * diffBellTail n g z =
        (n : ℂ) * h z ^ (n - 1) * deriv h z + deriv (diffBellTail n g) z := by
      rw [← hd_sum, hd_B z, diffBell_eq_pow_add_tail]; ring
    have hpow_n : h z ^ n = h z ^ (n - 1) * h z := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    dsimp only [H]; linear_combination h_eq - deriv ψ z * hpow_n
  have hH_poly : IsSmallDiffPoly H h h 1 := by
    have h1 : IsSmallDiffPoly (deriv ψ * h) h h 1 := by
      rw [show deriv ψ * h = deriv ψ * diffMonomial h [0] by ext z; simp [diffMonomial_def]]
      exact isSmallDiffPoly_mul_small hψ_sm (isSmallDiffPoly_diffMonomial h h [0])
    have h2 : IsSmallDiffPoly (fun z ↦ (n : ℂ) * deriv h z) h h 1 := by
      rw [show (fun z ↦ (n : ℂ) * deriv h z) = (fun _ ↦ (n : ℂ)) * diffMonomial h [1] by
        ext z; simp [diffMonomial_def, iteratedDeriv_one]]
      exact isSmallDiffPoly_mul_small (isLogSmallEntire_const n h)
        (isSmallDiffPoly_diffMonomial h h [1])
    exact isSmallDiffPoly_sub h1 h2
  have hH_sm : IsLogSmallEntire H h :=
    isLogSmallEntire_of_mul_eq_isSmallDiffPoly hg.deriv ⟨z₀, hz₀⟩ hH_rel hH_poly
      (isSmallDiffPoly_sub (isSmallDiffPoly_deriv hg.deriv hR_poly)
        (isSmallDiffPoly_mul_small hψ_sm hR_poly))
  let α : ℂ → ℂ := fun z ↦ ((n - 1 : ℕ) : ℂ) * (2 * (n : ℂ))⁻¹ * deriv ψ z
  have hα_sm : IsLogSmallEntire α h := isLogSmallEntire_const_mul _ hψ_sm
  let u : ℂ → ℂ := h + α
  have hu_diff : Differentiable ℂ u := hg.deriv.add hα_sm.differentiable
  let H_u : ℂ → ℂ := fun z ↦ deriv ψ z * u z - (n : ℂ) * deriv u z
  have hHu_sm : IsLogSmallEntire H_u h := by
    rw [show H_u = H + (deriv ψ * α - fun z ↦ (n : ℂ) * deriv α z) by
      ext z
      have hd_u : deriv u z = deriv h z + deriv α z :=
        ((hg.deriv z).hasDerivAt.add (hα_sm.differentiable z).hasDerivAt).deriv
      dsimp only [H_u, H, u, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; rw [hd_u]; ring]
    exact isLogSmallEntire_add hH_sm (isLogSmallEntire_sub (isLogSmallEntire_mul hψ_sm hα_sm)
      (isLogSmallEntire_const_mul _ (isLogSmallEntire_deriv hα_sm)))
  obtain ⟨Q₂, hQ₂_poly, hQ₂_eq⟩ := isSmallDiffPoly_bell_tschirnhaus hg hψ_sm hH_sm hn
  have hQ₂_diff := differentiable_of_isSmallDiffPoly hu_diff hQ₂_poly
  have hfinish : IsLogSmallEntire h h → ∃ α : ℂ, α ≠ 0 ∧ ∀ z : ℂ, deriv g z = α := fun h_sm ↦ by
    obtain ⟨P, hP⟩ := exists_polynomial_of_isLogSmallEntire_self h_sm
    exact exists_const_deriv_of_polynomial_diffBell_ne_zero hg hP hn hBn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_of_u_sm : IsLogSmallEntire u h → IsLogSmallEntire h h := fun hu_sm ↦ by
    have hsub := isLogSmallEntire_sub hu_sm hα_sm; rwa [show u - α = h by ext z; simp [u]] at hsub
  by_cases hHu_zero : ∀ z : ℂ, H_u z = 0
  · have hderiv_u : ∀ z : ℂ, deriv u z = ((n : ℂ)⁻¹ * deriv ψ z) * u z + 0 := fun z ↦ by
      have := sub_eq_zero.mp (hHu_zero z); field_simp [hn_ne]; linear_combination -this
    have hd_quot : ∀ z : ℂ, deriv (fun w ↦ u w ^ n / diffBell n g w) z = 0 := fun z ↦ by
      have hd1 := hasDerivAt_pow_entire hu_diff n z
      have hd2 : HasDerivAt (diffBell n g) (diffBell n g z * deriv ψ z) z := by
        rw [← hd_B z]; exact (hB_diff z).hasDerivAt
      rw [show (fun w ↦ u w ^ n / diffBell n g w) = (fun w ↦ u w ^ n) / diffBell n g from rfl,
        (hd1.div hd2 (hBn z)).deriv, div_eq_zero_iff]; left
      have hHu_z : deriv ψ z * u z = (n : ℂ) * deriv u z := sub_eq_zero.mp (hHu_zero z)
      have hpow_n : u z ^ n = u z ^ (n - 1) * u z := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
      linear_combination -(u z ^ (n - 1) * diffBell n g z) * hHu_z -
        (deriv ψ z * diffBell n g z) * hpow_n
    have hconst := is_const_of_deriv_eq_zero ((hu_diff.pow n).div hB_diff hBn) hd_quot
    set c : ℂ := u 0 ^ n / diffBell n g 0
    have hc : ∀ z : ℂ, u z ^ n / diffBell n g z = c := fun z ↦ hconst z 0
    by_cases hc0 : c = 0
    · refine hfinish (h_of_u_sm ?_)
      have hu0 : u = fun _ ↦ 0 := funext fun z ↦ by
        have := hc z; rw [hc0, div_eq_zero_iff] at this
        exact eq_zero_of_pow_eq_zero (this.resolve_right (hBn z))
      rw [hu0]; exact isLogSmallEntire_const 0 h
    by_cases hc1 : c = 1
    · refine hfinish (exists_small_of_diffBell_eq_pow_const_deriv hg ⟨z₀, hz₀⟩
        (a := fun z ↦ (n : ℂ)⁻¹ * deriv ψ z) (isLogSmallEntire_const_mul _ hψ_sm) ?_ hn ?_)
      · intro z
        have hα_z : ∀ w : ℂ, ((n - 1 : ℕ) : ℂ) / 2 * ((n : ℂ)⁻¹ * deriv ψ w) = α w := fun w ↦ by
          dsimp only [α]; rw [mul_inv]; ring
        have hfun : (fun w ↦ deriv g w + ((n - 1 : ℕ) : ℂ) / 2 * ((n : ℂ)⁻¹ * deriv ψ w)) = u :=
          funext fun w ↦ by rw [hα_z w]; rfl
        rw [hfun, hderiv_u z, add_zero, hα_z z]; rfl
      · intro z
        have hα_eq : ((n - 1 : ℕ) : ℂ) / 2 * ((n : ℂ)⁻¹ * deriv ψ z) = α z := by
          dsimp only [α]; rw [mul_inv]; ring
        have hu_eq : u z ^ n = diffBell n g z := by
          have := hc z; rwa [hc1, div_eq_one_iff_eq (hBn z)] at this
        simpa [u, h, hα_eq] using hu_eq.symm
    · refine hfinish (h_of_u_sm (isLogSmallEntire_of_mul_pow_eq_isSmallDiffPoly (m := n - 1) hu_diff
        hg.deriv ⟨z₀, hz₀⟩ (isLogSmallEntire_const_mul _ hψ_sm) (isLogSmallEntire_const 0 h)
        (isLogSmallEntire_const (1 - c) h) ⟨0, sub_ne_zero.mpr (Ne.symm hc1)⟩ hderiv_u
        (isSmallDiffPoly_mono (by omega : n - 2 ≤ n - 1)
          (isSmallDiffPoly_mul_small (isLogSmallEntire_const c h) hQ₂_poly))
        fun z ↦ by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
          have hu_eq : u z ^ n = c * diffBell n g z := (div_eq_iff (hBn z)).mp (hc z)
          rw [hQ₂_eq z] at hu_eq; dsimp only [Pi.mul_apply]; linear_combination hu_eq))
  · push Not at hHu_zero; obtain ⟨z₁, hz₁⟩ := hHu_zero
    refine hfinish (h_of_u_sm ?_)
    have hHu_rel : ∀ z : ℂ, H_u z * u z ^ (n - 1) = deriv Q₂ z - deriv ψ z * Q₂ z := fun z ↦ by
      have hd_B_u : deriv (diffBell n g) z =
          (n : ℂ) * u z ^ (n - 1) * deriv u z + deriv Q₂ z := by
        rw [show diffBell n g = (fun w ↦ u w ^ n) + Q₂ from funext hQ₂_eq]
        exact ((hasDerivAt_pow_entire hu_diff n z).add (hQ₂_diff z).hasDerivAt).deriv
      have h_eq : (u z ^ n + Q₂ z) * deriv ψ z =
          (n : ℂ) * u z ^ (n - 1) * deriv u z + deriv Q₂ z := by
        rw [← hQ₂_eq z, ← hd_B z, hd_B_u]
      have hpow_n : u z ^ n = u z ^ (n - 1) * u z := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
      dsimp only [H_u]; linear_combination h_eq - deriv ψ z * hpow_n
    exact isLogSmallEntire_of_mul_pow_eq_isSmallDiffPoly (m := n - 2) hu_diff hg.deriv ⟨z₀, hz₀⟩
      (isLogSmallEntire_const_mul ((n : ℂ)⁻¹) hψ_sm)
      (isLogSmallEntire_const_mul (-(n : ℂ)⁻¹) hHu_sm)
      hHu_sm ⟨z₁, hz₁⟩ (fun z ↦ by dsimp only [H_u]; field_simp [hn_ne]; ring)
      (isSmallDiffPoly_sub (isSmallDiffPoly_deriv hu_diff hQ₂_poly)
        (isSmallDiffPoly_mul_small hψ_sm hQ₂_poly))
      fun z ↦ by rw [show (n - 2) + 1 = n - 1 by omega]; exact hHu_rel z

end Complex

public section

namespace Complex

/-! ### Public Tumura--Clunie, Pólya--Saxer, and Sharpness Theorems -/

/-- **Tumura--Clunie theorem**: if `F : ℂ → ℂ` is entire (`Differentiable ℂ F`), `2 ≤ n`, and both
`F` and `iteratedDeriv n F` are nowhere vanishing on `ℂ`, then there exist `α β : ℂ` with `α ≠ 0`
such that `∀ z, F z = Complex.exp (α * z + β)`. -/
theorem exists_eq_exp_affine_of_iteratedDeriv_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {n : ℕ} (hn : 2 ≤ n) (hF0 : ∀ z : ℂ, F z ≠ 0) (hFn : ∀ z : ℂ, iteratedDeriv n F z ≠ 0) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, F z = Complex.exp (α * z + β) := by
  obtain ⟨g, hg, hg_exp⟩ := exists_differentiable_exp_eq hF hF0
  have hBn : ∀ z : ℂ, diffBell n g z ≠ 0 := fun z h0 ↦ hFn z (by
    have heq := iteratedDeriv_cexp_comp hg n z
    rw [show (fun w ↦ Complex.exp (g w)) = F from funext hg_exp, h0, mul_zero] at heq; exact heq)
  obtain ⟨α, hα0, hα⟩ := exists_const_deriv_of_diffBell_ne_zero hg hn hBn
  have hd_sub : ∀ z : ℂ, deriv (fun w ↦ g w - α * w) z = 0 := fun z ↦ by
    have hd1 : HasDerivAt g α z := by rw [← hα z]; exact (hg z).hasDerivAt
    have hd2 : HasDerivAt (fun w : ℂ ↦ α * w) α z := by simpa using (hasDerivAt_id z).const_mul α
    rw [show (fun w ↦ g w - α * w) = g - fun w ↦ α * w from rfl, (hd1.sub hd2).deriv, sub_self]
  have hconst := is_const_of_deriv_eq_zero (hg.sub (differentiable_id.const_mul α)) hd_sub
  refine ⟨α, g 0, hα0, fun z ↦ ?_⟩
  have hgz : g z = α * z + g 0 := by
    have h0 : g z - α * z = g 0 - α * 0 := hconst z 0
    rw [mul_zero, sub_zero] at h0; linear_combination h0
  rw [← hg_exp z, hgz]

private lemma deriv_exp_affine (α β z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (α * w + β)) (α * Complex.exp (α * z + β)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ α * w + β) α z := by
    simpa using ((hasDerivAt_id z).const_mul α).add_const β
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp (α * z + β)).comp z hd

private lemma forall_iteratedDeriv_ne_zero_of_eq_exp_affine {F : ℂ → ℂ} {α β : ℂ} (hα0 : α ≠ 0)
    (hF_eq : ∀ z : ℂ, F z = Complex.exp (α * z + β)) :
    ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k F z ≠ 0 := by
  have hk_eq : ∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k F z = α ^ k * Complex.exp (α * z + β) := by
    intro k; induction k with
    | zero => intro z; simp [hF_eq z]
    | succ k ih =>
      intro z
      rw [iteratedDeriv_succ, show iteratedDeriv k F = fun w ↦ α ^ k * Complex.exp (α * w + β)
        from funext ih, ((deriv_exp_affine α β z).const_mul (α ^ k)).deriv, pow_succ]; ring
  intro k z; rw [hk_eq k z]
  exact mul_ne_zero (pow_ne_zero k hα0) (Complex.exp_ne_zero _)

/-- **Pólya--Saxer theorem** (`n = 2`, full `iff` characterization): an entire function `F : ℂ → ℂ`
satisfies that `F`, `deriv F`, and `iteratedDeriv 2 F` are all nowhere vanishing on `ℂ` if and only
if `F z = Complex.exp (α * z + β)` for some `α β : ℂ` with `α ≠ 0`. -/
theorem ne_zero_and_deriv_and_iteratedDeriv_two_ne_zero_iff_exists_eq_exp_affine
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ((∀ z : ℂ, F z ≠ 0) ∧ (∀ z : ℂ, deriv F z ≠ 0) ∧ (∀ z : ℂ, iteratedDeriv 2 F z ≠ 0)) ↔
      ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, F z = Complex.exp (α * z + β) :=
  ⟨fun ⟨hF0, _, hF2⟩ ↦ exists_eq_exp_affine_of_iteratedDeriv_ne_zero hF (le_refl 2) hF0 hF2,
    fun ⟨_, _, hα0, hF_eq⟩ ↦
      let hall := forall_iteratedDeriv_ne_zero_of_eq_exp_affine hα0 hF_eq
      ⟨fun z ↦ by simpa using hall 0 z,
        fun z ↦ by simpa [iteratedDeriv_one] using hall 1 z, hall 2⟩⟩

/-- Second-order Tumura--Clunie `iff` characterization: an entire function `F : ℂ → ℂ` satisfies
that `F` and `iteratedDeriv 2 F` are nowhere vanishing on `ℂ` if and only if
`F z = Complex.exp (α * z + β)` for some `α β : ℂ` with `α ≠ 0`. -/
theorem ne_zero_and_iteratedDeriv_two_ne_zero_iff_exists_eq_exp_affine
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ((∀ z : ℂ, F z ≠ 0) ∧ (∀ z : ℂ, iteratedDeriv 2 F z ≠ 0)) ↔
      ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, F z = Complex.exp (α * z + β) :=
  ⟨fun ⟨hF0, hF2⟩ ↦ exists_eq_exp_affine_of_iteratedDeriv_ne_zero hF (le_refl 2) hF0 hF2,
    fun ⟨_, _, hα0, hF_eq⟩ ↦
      let hall := forall_iteratedDeriv_ne_zero_of_eq_exp_affine hα0 hF_eq
      ⟨fun z ↦ by simpa using hall 0 z, hall 2⟩⟩

/-- All-orders characterization: an entire function `F : ℂ → ℂ` has all iterated derivatives
nowhere vanishing on `ℂ` if and only if `F z = Complex.exp (α * z + β)` for some `α ≠ 0`. -/
theorem forall_iteratedDeriv_ne_zero_iff_exists_eq_exp_affine
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∀ k : ℕ, ∀ z : ℂ, iteratedDeriv k F z ≠ 0) ↔
      ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, F z = Complex.exp (α * z + β) :=
  ⟨fun hall ↦ exists_eq_exp_affine_of_iteratedDeriv_ne_zero hF (le_refl 2)
      (fun z ↦ by simpa using hall 0 z) (hall 2),
    fun ⟨_, _, hα0, hF_eq⟩ ↦ forall_iteratedDeriv_ne_zero_of_eq_exp_affine hα0 hF_eq⟩

/-- Sharpness of the Tumura--Clunie second-order hypothesis: `F z = exp (exp z - 1)` is entire
with `F 0 = 1`, `∀ z, F z ≠ 0`, `∀ z, deriv F z ≠ 0`, `iteratedDeriv 2 F (Real.pi * Complex.I) = 0`,
and `F` is not of the form `z ↦ exp (α * z + β)`. -/
theorem exists_entire_ne_zero_deriv_ne_zero_not_exp_affine :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 1 ∧ (∀ z : ℂ, F z ≠ 0) ∧
      (∀ z : ℂ, deriv F z ≠ 0) ∧ iteratedDeriv 2 F (Real.pi * Complex.I) = 0 ∧
      ¬ ∃ α β : ℂ, ∀ z : ℂ, F z = Complex.exp (α * z + β) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (Complex.exp z - 1)
  have hF : Differentiable ℂ F := (Complex.differentiable_exp.sub_const 1).cexp
  have hdF : ∀ z : ℂ, deriv F z = Complex.exp z * F z := fun z ↦ by
    have hd : HasDerivAt F (Complex.exp (Complex.exp z - 1) * Complex.exp z) z :=
      (Complex.hasDerivAt_exp _).comp z ((Complex.hasDerivAt_exp z).sub_const 1)
    rw [hd.deriv, mul_comm]
  have hd2F : ∀ z : ℂ, iteratedDeriv 2 F z = (Complex.exp z + 1) * Complex.exp z * F z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv F = Complex.exp * F from funext hdF]
    have h2 : HasDerivAt F (Complex.exp z * F z) z := by rw [← hdF z]; exact (hF z).hasDerivAt
    rw [((Complex.hasDerivAt_exp z).mul h2).deriv]; ring
  refine ⟨F, hF, by simp [F], fun _ ↦ Complex.exp_ne_zero _,
    fun z ↦ by rw [hdF z]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
    by rw [hd2F (Real.pi * Complex.I), Complex.exp_pi_mul_I]; ring, ?_⟩
  rintro ⟨α, β, h_eq⟩
  have hd_const : ∀ z : ℂ, Complex.exp z = α := fun z ↦ by
    have hd2 : deriv F z = α * F z := by
      conv_lhs => rw [show F = fun w ↦ Complex.exp (α * w + β) from funext h_eq]
      rw [(deriv_exp_affine α β z).deriv, ← h_eq z]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) ((hdF z).symm.trans hd2)
  have h0 := hd_const 0; have hpi := hd_const (Real.pi * Complex.I)
  rw [Complex.exp_zero] at h0; rw [Complex.exp_pi_mul_I] at hpi; norm_num [← h0] at hpi

/-- Sharpness showing zero-freeness of `F` alone is insufficient: `F z = exp (z ^ 2)` is entire
with `F 0 = 1`, `∀ z, F z ≠ 0`, `iteratedDeriv 2 F 0 = 2`, `∃ z, iteratedDeriv 2 F z = 0`, and
`F` is not of the form `z ↦ exp (α * z + β)`. -/
theorem exists_entire_ne_zero_not_exp_affine_exp_sq :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 1 ∧ (∀ z : ℂ, F z ≠ 0) ∧
      iteratedDeriv 2 F 0 = 2 ∧ (∃ z : ℂ, iteratedDeriv 2 F z = 0) ∧
      ¬ ∃ α β : ℂ, ∀ z : ℂ, F z = Complex.exp (α * z + β) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  have hF : Differentiable ℂ F := (differentiable_pow 2).cexp
  have hdF : ∀ z : ℂ, deriv F z = (2 * z) * F z := fun z ↦ by
    have hd : HasDerivAt F (Complex.exp (z ^ 2) * (2 * z)) z :=
      (Complex.hasDerivAt_exp (z ^ 2)).comp z (by simpa using hasDerivAt_pow 2 z)
    rw [hd.deriv, mul_comm]
  have hd2F : ∀ z : ℂ, iteratedDeriv 2 F z = (4 * z ^ 2 + 2) * F z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv F = (fun w ↦ 2 * w) * F from funext hdF]
    have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by
      simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
    have h2 : HasDerivAt F ((2 * z) * F z) z := by rw [← hdF z]; exact (hF z).hasDerivAt
    rw [(h1.mul h2).deriv]; ring
  refine ⟨F, hF, by simp [F], fun _ ↦ Complex.exp_ne_zero _, by rw [hd2F 0]; simp [F],
    ⟨Complex.I / (Real.sqrt 2 : ℂ), by
      rw [hd2F, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; ring⟩, ?_⟩
  rintro ⟨α, β, h_eq⟩
  have hd_line : ∀ z : ℂ, 2 * z = α := fun z ↦ by
    have hd2 : deriv F z = α * F z := by
      conv_lhs => rw [show F = fun w ↦ Complex.exp (α * w + β) from funext h_eq]
      rw [(deriv_exp_affine α β z).deriv, ← h_eq z]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) ((hdF z).symm.trans hd2)
  have h0 := hd_line 0; have h1 := hd_line 1; norm_num [← h0] at h1

end Complex
