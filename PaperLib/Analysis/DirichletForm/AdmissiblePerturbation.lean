/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.MeasurePerturbation

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Admissible Measure Perturbations and Closability

Hilbert-space Banach--Saks theorem (`hilbert_banach_saks`), weak-compactness closure criterion
(`mem_topologicalClosure_of_bounded_tendsto_Lp`), and the characterization of admissibility by
closability of $Q^c_{O,\mu}$ (`[Sto92, Thm 1.2]`,
`isAdmissiblePair_iff_isClosableForm_prePerturbForm`).

## Main declarations

* `Analysis.hilbert_banach_saks`: every bounded sequence in a real Hilbert space admits a
  subsequence whose Cesaro means converge in norm.
* `Analysis.DirichletForm.mem_topologicalClosure_of_bounded_tendsto_Lp`: weak-to-strong closure
  criterion in `ClosedMarkovForm.FormHilbert`.
* `Analysis.DirichletForm.isAdmissiblePair_iff_isClosableForm_prePerturbForm`: characterization of
  admissibility by closability of `prePerturbForm Q O μ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open TopologicalSpace (Opens)
open scoped CompactlySupported ENNReal InnerProductSpace

namespace Analysis

/-! ### Section 1: Hilbert-Space Banach-Saks Theorem -/

section HilbertBanachSaks

private lemma tendsto_cesaro_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {l : E} (ha : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, a k) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := ha (ε / 2) (by positivity)
  let M : ℝ := ∑ k ∈ Finset.range K, ‖a k - l‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max (max K 1) N₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N := (le_max_left K 1 |>.trans (le_max_left _ _)).trans hN
  have h1N : 1 ≤ N := (le_max_right K 1 |>.trans (le_max_left _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1N)
  have hsplit : (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, a k) - l =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (a k - l) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ N l, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
  rw [dist_eq_norm, hsplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  have hsum_le : ‖∑ k ∈ Finset.range N, (a k - l)‖ ≤ M + (N : ℝ) * (ε / 2) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ‖a k - l‖) hKN]
    refine add_le_add le_rfl ?_
    have hIco : ∑ k ∈ Finset.Ico K N, ‖a k - l‖ ≤ ∑ _k ∈ Finset.Ico K N, (ε / 2) :=
      Finset.sum_le_sum fun k hk ↦ (hK k (Finset.mem_Ico.mp hk).1).le.trans_eq' (dist_eq_norm _ _)
    refine hIco.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N K)) (by positivity)
  have hM_lt : (N : ℝ)⁻¹ * M < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have hN₀' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
    have hlt : 2 * M / ε < (N : ℝ) := hN₀.trans_le hN₀'
    linarith [(div_lt_iff₀ hε).mp hlt]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (a k - l)‖
      ≤ (N : ℝ)⁻¹ * (M + (N : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)
    _ = (N : ℝ)⁻¹ * M + ε / 2 := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma exists_subseq_inner_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : ℕ → H) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, ‖f n‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ∃ L : ℝ,
      Tendsto (fun n ↦ inner ℝ (f (φ k)) (f (φ n))) atTop (𝓝 L) := by
  have hcompact : IsCompact (Icc (-(B ^ 2)) (B ^ 2)) := isCompact_Icc
  have hmem (x y : H) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
      inner ℝ x y ∈ Icc (-(B ^ 2)) (B ^ 2) := by
    have hab : |inner ℝ x y| ≤ B ^ 2 :=
      (abs_real_inner_le_norm x y).trans
        ((mul_le_mul hx hy (norm_nonneg y) hB).trans_eq (sq B).symm)
    exact abs_le.mp hab
  let Next (k : ℕ) (s : {φ : ℕ → ℕ // StrictMono φ}) :
      {s' : {ψ : ℕ → ℕ // StrictMono ψ} //
        (∀ j ≤ k, s'.1 j = s.1 j) ∧
        (∀ j, ∃ m ≥ j, s'.1 j = s.1 m) ∧
        ∃ L : ℝ, Tendsto (fun n ↦ inner ℝ (f (s.1 k)) (f (s'.1 n))) atTop (𝓝 L)} := by
    have hsub : ∃ L ∈ Icc (-(B ^ 2)) (B ^ 2), ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (fun n ↦ inner ℝ (f (s.1 k)) (f (s.1 (k + 1 + τ n)))) atTop (𝓝 L) :=
      hcompact.tendsto_subseq (x := fun n ↦ inner ℝ (f (s.1 k)) (f (s.1 (k + 1 + n))))
        fun n ↦ hmem _ _ (hf _) (hf _)
    let L : ℝ := Classical.choose hsub
    have hL : ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (fun n ↦ inner ℝ (f (s.1 k)) (f (s.1 (k + 1 + τ n)))) atTop (𝓝 L) :=
      (Classical.choose_spec hsub).2
    let τ : ℕ → ℕ := Classical.choose hL
    have hτ : StrictMono τ := (Classical.choose_spec hL).1
    have hlim : Tendsto (fun n ↦ inner ℝ (f (s.1 k)) (f (s.1 (k + 1 + τ n)))) atTop (𝓝 L) :=
      (Classical.choose_spec hL).2
    let ρ : ℕ → ℕ := fun n ↦ if n ≤ k then n else k + 1 + τ (n - (k + 1))
    have hρ : StrictMono ρ := strictMono_nat_of_lt_succ fun n ↦ by
      dsimp only [ρ]
      split_ifs with h1 h2 h2
      · exact Nat.lt_succ_self n
      · have hn : n = k := by omega
        subst hn; omega
      · exact absurd (Nat.le_of_succ_le h2) h1
      · have hlt : n - (k + 1) < n + 1 - (k + 1) := by omega
        have := hτ hlt; omega
    refine ⟨⟨s.1 ∘ ρ, s.2.comp hρ⟩, fun j hj ↦ ?_, fun j ↦ ⟨ρ j, ?_, rfl⟩, L, ?_⟩
    · dsimp only [Function.comp_apply, ρ]; simp [hj]
    · dsimp only [ρ]; split_ifs with hjk
      · exact le_rfl
      · have hle : j - (k + 1) ≤ τ (j - (k + 1)) := hτ.id_le (j - (k + 1))
        omega
    · refine (tendsto_add_atTop_iff_nat (k + 1)).mp ?_
      refine hlim.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, ρ]
      have hnot : ¬ n + (k + 1) ≤ k := by omega
      simp [hnot, show n + (k + 1) - (k + 1) = n by omega]
  let S : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun k s ↦ (Next k s).1
  have hS_agree : ∀ k m, k ≤ m → (S (m + 1)).1 k = (S k).1 k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact (Next k (S k)).2.1 k le_rfl
    | succ m hm ih => exact ((Next (m + 1) (S (m + 1))).2.1 k (by omega)).trans ih
  have hS_sub : ∀ k m, k ≤ m → ∀ j, ∃ r ≥ j, (S m).1 j = (S k).1 r := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ m _ ih =>
      intro j
      obtain ⟨r₁, hr₁, h1⟩ := (Next m (S m)).2.2.1 j
      obtain ⟨r₂, hr₂, h2⟩ := ih r₁
      exact ⟨r₂, hr₁.trans hr₂, h1.trans h2⟩
  let diag : ℕ → ℕ := fun k ↦ (S k).1 k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [diag]
    rw [← hS_agree k k le_rfl]
    exact (S (k + 1)).2 (Nat.lt_succ_self k)
  refine ⟨diag, hdiag_mono, fun k ↦ ?_⟩
  obtain ⟨L, hL⟩ := (Next k (S k)).2.2.2
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max N (k + 1), fun n hn ↦ ?_⟩
  have hkn : k + 1 ≤ n := (le_max_right N (k + 1)).trans hn
  obtain ⟨r, hr, hr_eq⟩ := hS_sub (k + 1) n hkn n
  have hrN : N ≤ r := (le_max_left N (k + 1)).trans (hn.trans hr)
  have hdk : diag k = (S k).1 k := rfl
  have hdn : diag n = (S (k + 1)).1 r := hr_eq
  rw [hdk, hdn]
  exact hN r hrN

/-- **Hilbert-space Banach--Saks theorem**: every bounded sequence in a real Hilbert space admits
a subsequence whose Cesaro means converge in norm. -/
theorem hilbert_banach_saks {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : ℕ → H) {B : ℝ} (hf : ∀ n, ‖f n‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (φ k)) atTop (𝓝 w) := by
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hf 0)
  obtain ⟨φ₀, hφ₀_mono, hφ₀_lim⟩ := exists_subseq_inner_tendsto f hB hf
  let g : ℕ → H := f ∘ φ₀
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range g)).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hg_mem (k : ℕ) : g k ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hspan_conv : ∀ z ∈ Submodule.span ℝ (Set.range g),
      ∃ L : ℝ, Tendsto (fun n ↦ inner ℝ z (g n)) atTop (𝓝 L) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact hφ₀_lim k
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨Lx, hx⟩ := ihx; obtain ⟨Ly, hy⟩ := ihy
      refine ⟨Lx + Ly, (hx.add hy).congr fun n ↦ by rw [inner_add_left]⟩
    | smul c x _ ihx =>
      obtain ⟨Lx, hx⟩ := ihx
      refine ⟨c * Lx, (tendsto_const_nhds.mul hx).congr fun n ↦ by rw [real_inner_smul_left]⟩
  have hS_conv : ∀ z ∈ S, ∃ L : ℝ, Tendsto (fun n ↦ inner ℝ z (g n)) atTop (𝓝 L) := by
    intro z hz
    have hcauchy : CauchySeq (fun n ↦ inner ℝ z (g n)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨z', hz', hz'd⟩ := Metric.mem_closure_iff.mp hz (ε / (3 * (B + 1))) (by positivity)
      obtain ⟨L, hL⟩ := hspan_conv z' hz'
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 6) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : |inner ℝ (z - z') (g m)| < ε / 3 := by
        rw [dist_eq_norm] at hz'd
        have hgm : ‖g m‖ ≤ B := hf (φ₀ m)
        calc |inner ℝ (z - z') (g m)| ≤ ‖z - z'‖ * ‖g m‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z - z'‖ * B := mul_le_mul_of_nonneg_left hgm (norm_nonneg _)
          _ < (ε / (3 * (B + 1))) * (B + 1) := by
              nlinarith [norm_nonneg (z - z'), div_pos hε (by positivity : (0 : ℝ) < 3 * (B + 1))]
          _ = ε / 3 := by field_simp
      have h2 : |inner ℝ (z - z') (g n)| < ε / 3 := by
        rw [dist_eq_norm] at hz'd
        have hgn : ‖g n‖ ≤ B := hf (φ₀ n)
        calc |inner ℝ (z - z') (g n)| ≤ ‖z - z'‖ * ‖g n‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z - z'‖ * B := mul_le_mul_of_nonneg_left hgn (norm_nonneg _)
          _ < (ε / (3 * (B + 1))) * (B + 1) := by
              nlinarith [norm_nonneg (z - z'), div_pos hε (by positivity : (0 : ℝ) < 3 * (B + 1))]
          _ = ε / 3 := by field_simp
      have h3 : |inner ℝ z' (g m) - inner ℝ z' (g n)| < ε / 3 := by
        have hm' := hN m hm; have hn' := hN n hn; rw [Real.dist_eq] at hm' hn'
        calc |inner ℝ z' (g m) - inner ℝ z' (g n)|
            = |(inner ℝ z' (g m) - L) - (inner ℝ z' (g n) - L)| := by ring_nf
          _ ≤ |inner ℝ z' (g m) - L| + |inner ℝ z' (g n) - L| := abs_sub _ _
          _ < ε / 6 + ε / 6 := add_lt_add hm' hn'
          _ = ε / 3 := by ring
      have hid : inner ℝ z (g m) - inner ℝ z (g n) =
          inner ℝ (z - z') (g m) - inner ℝ (z - z') (g n) +
            (inner ℝ z' (g m) - inner ℝ z' (g n)) := by
        rw [inner_sub_left, inner_sub_left]; ring
      rw [hid]
      have htr : |inner ℝ (z - z') (g m) - inner ℝ (z - z') (g n) +
          (inner ℝ z' (g m) - inner ℝ z' (g n))| ≤
          |inner ℝ (z - z') (g m)| + |inner ℝ (z - z') (g n)| +
            |inner ℝ z' (g m) - inner ℝ z' (g n)| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  let limVal (z : S) : ℝ := Classical.choose (hS_conv z.1 z.2)
  have hlimVal (z : S) : Tendsto (fun n ↦ inner ℝ (z : H) (g n)) atTop (𝓝 (limVal z)) :=
    Classical.choose_spec (hS_conv z.1 z.2)
  let Φ : S →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := limVal
      map_add' := fun x y ↦ tendsto_nhds_unique (hlimVal (x + y))
        (((hlimVal x).add (hlimVal y)).congr fun n ↦ by
          rw [Submodule.coe_add, inner_add_left])
      map_smul' := fun c x ↦ tendsto_nhds_unique (hlimVal (c • x))
        ((tendsto_const_nhds.mul (hlimVal x)).congr fun n ↦ by
          change c * inner ℝ (x : H) (g n) = inner ℝ ((c • x : S) : H) (g n)
          rw [Submodule.coe_smul, real_inner_smul_left]) }
    B fun x ↦ by
      have hle : ∀ n, |inner ℝ (x : H) (g n)| ≤ B * ‖x‖ := fun n ↦
        (abs_real_inner_le_norm (x : H) (g n)).trans
          ((mul_le_mul_of_nonneg_left (hf (φ₀ n)) (norm_nonneg _)).trans_eq (mul_comm _ _))
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hlimVal x))
        (Eventually.of_forall hle)
  let wS : S := (InnerProductSpace.toDual ℝ S).symm Φ
  let w : H := wS.1
  have hw_inner (z : S) :
      Tendsto (fun n ↦ inner ℝ (z : H) (g n)) atTop (𝓝 (inner ℝ (z : H) w)) := by
    have hdual : inner ℝ wS z = Φ z := by
      have happ := ContinuousLinearMap.ext_iff.mp
        ((InnerProductSpace.toDual ℝ S).apply_symm_apply Φ) z
      change (InnerProductSpace.toDualMap ℝ S wS z) = Φ z at happ
      rwa [InnerProductSpace.toDualMap_apply_apply] at happ
    have heq : inner ℝ (z : H) w = Φ z := by
      rw [real_inner_comm]
      exact hdual
    rw [heq]
    exact hlimVal z
  let u : ℕ → H := fun n ↦ g n - w
  have hu_mem (k : ℕ) : u k ∈ S := S.sub_mem (hg_mem k) wS.2
  have hu_tend (k : ℕ) : Tendsto (fun n ↦ inner ℝ (u k) (u n)) atTop (𝓝 0) := by
    have h1 := hw_inner ⟨u k, hu_mem k⟩
    have h2 : Tendsto (fun n ↦ inner ℝ (u k) (g n) - inner ℝ (u k) w) atTop (𝓝 0) := by
      simpa only [sub_self] using h1.sub (tendsto_const_nhds (x := inner ℝ (u k) w))
    exact h2.congr fun n ↦ by dsimp only [u]; rw [inner_sub_right]
  have hnext : ∀ (j : ℕ) (acc : ℕ → ℕ),
      ∃ N > acc j, ∀ i ≤ j, |inner ℝ (u (acc i)) (u N)| ≤ 1 / ((j : ℝ) + 1) := by
    intro j acc
    have ht : ∀ i ∈ Finset.range (j + 1),
        ∀ᶠ n in atTop, |inner ℝ (u (acc i)) (u n)| ≤ 1 / ((j : ℝ) + 1) :=
      fun i _ ↦ (hu_tend (acc i)).eventually (Metric.closedBall_mem_nhds (0 : ℝ)
        (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)) |>.mono
          fun n hn ↦ by simpa [Real.dist_eq] using hn
    obtain ⟨N, hN⟩ := ((Filter.eventually_all_finset (Finset.range (j + 1))).mpr ht |>.and
      (eventually_gt_atTop (acc j))).exists
    exact ⟨N, hN.2, fun i hi ↦ hN.1 i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
  let seq : ℕ → (ℕ → ℕ) :=
    Nat.rec (fun _ ↦ 0) fun j acc n ↦ if n ≤ j then acc n else Classical.choose (hnext j acc)
  let ψ : ℕ → ℕ := fun n ↦ seq n n
  have hseq_agree : ∀ j i, i ≤ j → seq j i = ψ i := by
    intro j
    induction j with
    | zero =>
      intro i hi
      rcases Nat.eq_zero_of_le_zero hi with rfl
      rfl
    | succ j ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hij
      · rfl
      · have hij' : i ≤ j := Nat.lt_succ_iff.mp hij
        change (if i ≤ j then seq j i else _) = ψ i
        split_ifs
        exact ih i hij'
  have hψ_succ (j : ℕ) : ψ (j + 1) = Classical.choose (hnext j (seq j)) := by
    change seq (j + 1) (j + 1) = _; dsimp only [seq]
    have hnot : ¬ j + 1 ≤ j := by omega
    split_ifs
    rfl
  have hψ_gt (j : ℕ) : ψ j < ψ (j + 1) := by
    rw [hψ_succ]
    exact (Classical.choose_spec (hnext j (seq j))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_gt
  have hψ_inner (i j : ℕ) (hij : i < j) : |inner ℝ (u (ψ i)) (u (ψ j))| ≤ 1 / (j : ℝ) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨k, rfl⟩
    have hik : i ≤ k := Nat.lt_succ_iff.mp hij
    have hspec := (Classical.choose_spec (hnext k (seq k))).2 i hik
    rw [hseq_agree k i hik, ← hψ_succ] at hspec
    simpa only [Nat.cast_succ] using hspec
  let C : ℝ := B + ‖w‖
  have hu_bd (n : ℕ) : ‖u n‖ ≤ C :=
    (norm_sub_le _ _).trans (add_le_add (hf (φ₀ n)) le_rfl)
  have hu_cesaro : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (ψ k))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hsq_le (N : ℕ) (hN : 1 ≤ N) :
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (ψ k)‖ ^ 2 ≤ (C ^ 2 + 2) / (N : ℝ) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
      have hsplit : ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, inner ℝ (u (ψ x)) (u (ψ y)) =
          (∑ x ∈ Finset.range N, ‖u (ψ x)‖ ^ 2) +
            2 * ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y)) := by
        have hdiag (y : ℕ) (hy : y ∈ Finset.range N) :
            ∑ x ∈ Finset.range N, inner ℝ (u (ψ x)) (u (ψ y)) =
              (∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y))) + ‖u (ψ y)‖ ^ 2 +
                ∑ x ∈ Finset.Ioo y N, inner ℝ (u (ψ x)) (u (ψ y)) := by
          have hyN : y < N := Finset.mem_range.mp hy
          rw [← Finset.sum_range_add_sum_Ico _ hyN.le, Finset.sum_eq_sum_Ico_succ_bot hyN,
            real_inner_self_eq_norm_sq, show Finset.Ico (y + 1) N = Finset.Ioo y N from rfl]
          ring
        have hupper : ∑ y ∈ Finset.range N, ∑ x ∈ Finset.Ioo y N, inner ℝ (u (ψ x)) (u (ψ y)) =
            ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y)) := by
          have hfil (y : ℕ) :
              Finset.Ioo y N = (Finset.range N).filter (fun x ↦ y < x) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_range]; omega
          have hfil2 (x : ℕ) (hx : x ∈ Finset.range N) :
              (Finset.range N).filter (fun y ↦ y < x) = Finset.range x := by
            ext y; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
          simp_rw [hfil, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.sum_filter, hfil2 x hx]
          exact Finset.sum_congr rfl fun y _ ↦ real_inner_comm _ _
        rw [Finset.sum_comm]
        calc ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range N, inner ℝ (u (ψ x)) (u (ψ y))
            = ∑ y ∈ Finset.range N, ((∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y))) +
                ‖u (ψ y)‖ ^ 2 + ∑ x ∈ Finset.Ioo y N, inner ℝ (u (ψ x)) (u (ψ y))) :=
              Finset.sum_congr rfl hdiag
          _ = (∑ x ∈ Finset.range N, ‖u (ψ x)‖ ^ 2) +
                (∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y))) +
                ∑ y ∈ Finset.range N, ∑ x ∈ Finset.Ioo y N, inner ℝ (u (ψ x)) (u (ψ y)) := by
              simp_rw [Finset.sum_add_distrib]; ring
          _ = _ := by rw [hupper]; ring
      have hdiag_bd : ∑ x ∈ Finset.range N, ‖u (ψ x)‖ ^ 2 ≤ (N : ℝ) * C ^ 2 := by
        calc ∑ x ∈ Finset.range N, ‖u (ψ x)‖ ^ 2
            ≤ ∑ _x ∈ Finset.range N, C ^ 2 :=
              Finset.sum_le_sum fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hu_bd _) 2
          _ = (N : ℝ) * C ^ 2 := by simp [nsmul_eq_mul]
      have hoff_bd : ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y)) ≤
          (N : ℝ) := by
        calc ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, inner ℝ (u (ψ x)) (u (ψ y))
            ≤ ∑ y ∈ Finset.range N, ∑ x ∈ Finset.range y, |inner ℝ (u (ψ x)) (u (ψ y))| :=
              Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x _ ↦ le_abs_self _
          _ ≤ ∑ y ∈ Finset.range N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              rcases eq_or_ne y 0 with rfl | hy0
              · simp
              · have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0)
                calc ∑ x ∈ Finset.range y, |inner ℝ (u (ψ x)) (u (ψ y))|
                    ≤ ∑ _x ∈ Finset.range y, (1 / (y : ℝ)) :=
                      Finset.sum_le_sum fun x hx ↦ hψ_inner x y (Finset.mem_range.mp hx)
                  _ = (y : ℝ) * (1 / (y : ℝ)) := by simp [nsmul_eq_mul]
                  _ = 1 := mul_one_div_cancel hy_pos.ne'
          _ = (N : ℝ) := by simp [nsmul_eq_mul]
      have hsum_bd : ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
          inner ℝ (u (ψ x)) (u (ψ y)) ≤ (N : ℝ) * (C ^ 2 + 2) := by
        rw [hsplit]; linarith
      calc (N : ℝ)⁻¹ ^ 2 *
          ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, inner ℝ (u (ψ x)) (u (ψ y))
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (C ^ 2 + 2)) :=
            mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg _)
        _ = (C ^ 2 + 2) / (N : ℝ) := by field_simp [hN_pos.ne']
    have hsq_tend : Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (ψ k)‖ ^ 2)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ ↦ (C ^ 2 + 2) * (N : ℝ)⁻¹) atTop (𝓝 ((C ^ 2 + 2) * 0)) :=
        (tendsto_const_nhds (x := C ^ 2 + 2)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at ht
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_atTop.mpr ⟨1, fun N hN ↦ hsq_le N hN⟩)
        (ht.congr fun N ↦ (div_eq_mul_inv _ _).symm)
    have hnorm_tend : Tendsto (fun N : ℕ ↦ ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (ψ k)‖)
        atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_tend.sqrt
    exact hnorm_tend
  refine ⟨φ₀ ∘ ψ, w, hφ₀_mono.comp hψ_mono, ?_⟩
  have heq : ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f ((φ₀ ∘ ψ) k) =
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (ψ k)) + w := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum_u : ∑ k ∈ Finset.range N, u (ψ k) =
        (∑ k ∈ Finset.range N, g (ψ k)) - (N : ℝ) • w := by
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ N w]
    rw [hsum_u, smul_sub, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul, sub_add_cancel]
    rfl
  simpa only [zero_add] using
    (hu_cesaro.add (tendsto_const_nhds (x := w))).congr' (heq.mono fun _ h ↦ h.symm)

end HilbertBanachSaks

namespace DirichletForm

section WeakClosureAndAdmissibility

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- **Weak-to-strong closure criterion in `FormHilbert`**: if `(s n)` in a closed subspace
`S ≤ P.FormHilbert` is bounded in `FormHilbert` and converges to `u.val.1` in `Lp ℝ 2 m`, then
`u ∈ S.topologicalClosure`. -/
theorem mem_topologicalClosure_of_bounded_tendsto_Lp (P : ClosedMarkovForm m)
    (S : Submodule ℝ P.FormHilbert) (s : ℕ → P.FormHilbert) (hs : ∀ n, s n ∈ S)
    {u : P.FormHilbert} (hu_Lp : Tendsto (fun n ↦ (s n).val.1) atTop (𝓝 u.val.1))
    {B : ℝ} (hs_bd : ∀ n, ‖s n‖ ≤ B) : u ∈ S.topologicalClosure := by
  obtain ⟨φ, w, hφ, hw⟩ := hilbert_banach_saks s hs_bd
  have hw_mem : w ∈ S.topologicalClosure := by
    refine S.isClosed_topologicalClosure.mem_of_tendsto hw (Eventually.of_forall fun N ↦ ?_)
    exact S.le_topologicalClosure (S.smul_mem _ (S.sum_mem fun k _ ↦ hs (φ k)))
  have hces_Lp : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, s (φ k)).val.1)
      atTop (𝓝 u.val.1) := by
    have h1 := tendsto_cesaro_of_tendsto (hu_Lp.comp hφ.tendsto_atTop)
    refine h1.congr fun N ↦ ?_
    change ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ((s (φ k)).val : Lp ℝ 2 m)) = _
    rw [ClosedMarkovForm.FormHilbert.val_smul, Submodule.coe_smul]
    congr 1
    induction Finset.range N using Finset.induction_on with
    | empty => simp [ClosedMarkovForm.FormHilbert.val_zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ClosedMarkovForm.FormHilbert.val_add,
        Submodule.coe_add, ih]
  have hw_Lp : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, s (φ k)).val.1)
      atTop (𝓝 w.val.1) :=
    (ClosedMarkovForm.FormHilbert.toLp P).continuous.continuousAt.tendsto.comp hw
  have hwu : w = u :=
    ClosedMarkovForm.FormHilbert.ext (Subtype.ext (tendsto_nhds_unique hw_Lp hces_Lp))
  rwa [← hwu]

end WeakClosureAndAdmissibility

section PropositionThreeOne

private lemma prePerturbForm_isClosable_of_isAdmissiblePair {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {m : Measure X} [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] (hadm : IsAdmissiblePair Q O μ) :
    IsClosableForm (prePerturbForm Q O μ) := by
  intro s hs_cauchy hs_Lp
  let P := measurePerturbClosedForm Q hreg O μ hadm
  let toPD (u : prePerturbDomain Q O) : P.domain :=
    ⟨u.1, (measurePerturbClosedForm_domain Q hreg O μ hadm).symm ▸
      prePerturbDomain_le_measurePerturbDomain Q O μ u.2⟩
  let sP : ℕ → P.FormHilbert := fun n ↦ ⟨toPD (s n)⟩
  have hsP_cauchy : CauchySeq sP := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hs_cauchy (ε ^ 2 / 2) (by positivity)
    have hs_Lp_cauchy : CauchySeq (fun n ↦ (s n : Lp ℝ 2 m)) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hs_Lp (δ / 2) (by positivity)
      refine ⟨N₂, fun m₁ hm n₁ hn ↦ ?_⟩
      have h1 := hN₂ m₁ hm; have h2 := hN₂ n₁ hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 h2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hs_Lp_cauchy (ε / Real.sqrt 2) (by positivity)
    refine ⟨max N₁ N₂, fun m₁ hm n₁ hn ↦ ?_⟩
    have hm1 : N₁ ≤ m₁ := (le_max_left N₁ N₂).trans hm
    have hn1 : N₁ ≤ n₁ := (le_max_left N₁ N₂).trans hn
    have hm2 : N₂ ≤ m₁ := (le_max_right N₁ N₂).trans hm
    have hn2 : N₂ ≤ n₁ := (le_max_right N₁ N₂).trans hn
    have hQ : P.form (sP m₁ - sP n₁).val (sP m₁ - sP n₁).val < ε ^ 2 / 2 := by
      have hsub : (sP m₁ - sP n₁).val = toPD (s m₁ - s n₁) := by
        apply Subtype.ext; rfl
      rw [hsub]
      dsimp only [toPD]
      rw [← prePerturbForm_eq_measurePerturbClosedForm Q hreg O μ hadm (s m₁ - s n₁) (s m₁ - s n₁)]
      exact hN₁ m₁ hm1 n₁ hn1
    have hL : ‖(s m₁ : Lp ℝ 2 m) - (s n₁ : Lp ℝ 2 m)‖ ^ 2 < ε ^ 2 / 2 := by
      have hd := hN₂ m₁ hm2 n₁ hn2
      rw [dist_eq_norm] at hd
      have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
      exact hsq
    rw [dist_eq_norm]
    have hnorm_sq : ‖sP m₁ - sP n₁‖ ^ 2 < ε ^ 2 := by
      rw [ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def]
      exact (add_lt_add hQ hL).trans_eq (add_halves (ε ^ 2))
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hsP_cauchy
  have hu_Lp : Tendsto (fun n ↦ (sP n).val.1) atTop (𝓝 u.val.1) := by
    have hcomp := (ClosedMarkovForm.FormHilbert.toLp P).continuous.continuousAt.tendsto.comp hu
    simpa only [ClosedMarkovForm.FormHilbert.toLp_apply, Function.comp_def] using hcomp
  have hu0_Lp : Tendsto (fun n ↦ ‖(sP n).val.1‖) atTop (𝓝 0) := hs_Lp
  have hu_norm0 : ‖u.val.1‖ = 0 :=
    tendsto_nhds_unique ((continuous_norm.continuousAt.tendsto).comp hu_Lp) hu0_Lp
  have hu0 : u = 0 := ClosedMarkovForm.FormHilbert.ext (Subtype.ext (norm_eq_zero.mp hu_norm0))
  rw [hu0] at hu
  have hnorm_sq0 : Tendsto (fun n ↦ ‖sP n‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ dist (sP n) 0) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hu
    simpa only [dist_zero_right, zero_pow two_ne_zero] using h0.pow 2
  refine squeeze_zero (fun n ↦ prePerturbForm_nonneg Q O μ (s n)) (fun n ↦ ?_) hnorm_sq0
  rw [prePerturbForm_eq_measurePerturbClosedForm Q hreg O μ hadm (s n) (s n),
    ClosedMarkovForm.FormHilbert.norm_sq_eq_formNormSq, ClosedMarkovForm.formNormSq_def]
  exact le_add_of_nonneg_right (sq_nonneg _)

private structure PrePerturbHilbert {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] {m : Measure X} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (Q : DirichletForm m) (O : Opens X) (μ : Measure O) [IsFiniteMeasureOnCompacts μ] where
  val : prePerturbDomain Q O

section PrePerturbHilbertInst

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {m : Measure X} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
  {Q : DirichletForm m} {O : Opens X} {μ : Measure O} [IsFiniteMeasureOnCompacts μ]

private instance : AddCommGroup (PrePerturbHilbert Q O μ) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := congrArg PrePerturbHilbert.mk (add_assoc _ _ _)
  zero_add _ := congrArg PrePerturbHilbert.mk (zero_add _)
  add_zero _ := congrArg PrePerturbHilbert.mk (add_zero _)
  add_comm _ _ := congrArg PrePerturbHilbert.mk (add_comm _ _)
  neg_add_cancel _ := congrArg PrePerturbHilbert.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg PrePerturbHilbert.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg PrePerturbHilbert.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg PrePerturbHilbert.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg PrePerturbHilbert.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg PrePerturbHilbert.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg PrePerturbHilbert.mk (SubNegMonoid.zsmul_neg' _ _)

private instance : Module ℝ (PrePerturbHilbert Q O μ) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := congrArg PrePerturbHilbert.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg PrePerturbHilbert.mk (mul_smul _ _ _)
  smul_zero _ := congrArg PrePerturbHilbert.mk (smul_zero _)
  smul_add _ _ _ := congrArg PrePerturbHilbert.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg PrePerturbHilbert.mk (add_smul _ _ _)
  zero_smul _ := congrArg PrePerturbHilbert.mk (zero_smul _ _)

private lemma prePerturbHilbert_val_add (u v : PrePerturbHilbert Q O μ) :
    (u + v).val = u.val + v.val := rfl

private lemma prePerturbHilbert_val_smul (c : ℝ) (u : PrePerturbHilbert Q O μ) :
    (c • u).val = c • u.val := rfl

private lemma prePerturbHilbert_val_zero : (0 : PrePerturbHilbert Q O μ).val = 0 := rfl

private def prePerturbInner (u v : PrePerturbHilbert Q O μ) : ℝ :=
  prePerturbForm Q O μ u.val v.val + inner ℝ (u.val : Lp ℝ 2 m) (v.val : Lp ℝ 2 m)

@[instance_reducible]
private def prePerturbCore :
    InnerProductSpace.Core ℝ (PrePerturbHilbert Q O μ) where
  inner := prePerturbInner
  conj_inner_symm u v := by
    simp only [prePerturbInner, starRingEnd_apply, star_trivial,
      prePerturbForm_symm Q O μ v.val u.val, real_inner_comm (v.val : Lp ℝ 2 m)]
  re_inner_nonneg u := by
    rw [RCLike.re_to_real]
    exact add_nonneg (prePerturbForm_nonneg Q O μ u.val) real_inner_self_nonneg
  add_left u v w := by
    simp only [prePerturbInner, prePerturbHilbert_val_add, map_add, LinearMap.add_apply,
      Submodule.coe_add, inner_add_left]
    ring
  smul_left u v c := by
    simp only [prePerturbInner, prePerturbHilbert_val_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, Submodule.coe_smul, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  definite u hu := by
    dsimp only [prePerturbInner] at hu
    rw [real_inner_self_eq_norm_sq] at hu
    have hle : ‖(u.val : Lp ℝ 2 m)‖ ≤ 0 := by
      nlinarith [prePerturbForm_nonneg Q O μ u.val, norm_nonneg (u.val : Lp ℝ 2 m)]
    have hn : ‖(u.val : Lp ℝ 2 m)‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact congrArg PrePerturbHilbert.mk (Subtype.ext (norm_eq_zero.mp hn))

private instance instNormedAddCommGroupPrePerturb :
    NormedAddCommGroup (PrePerturbHilbert Q O μ) :=
  (prePerturbCore (Q := Q) (O := O) (μ := μ)).toNormedAddCommGroup

private instance instInnerProductSpacePrePerturb :
    InnerProductSpace ℝ (PrePerturbHilbert Q O μ) :=
  let _ := prePerturbCore (Q := Q) (O := O) (μ := μ)
  { toInner := (prePerturbCore (Q := Q) (O := O) (μ := μ)).toInner
    norm_smul_le := (InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)).norm_smul_le
    norm_sq_eq_re_inner u := by
      change (Real.sqrt (prePerturbInner u u)) ^ 2 = prePerturbInner u u
      exact Real.sq_sqrt (add_nonneg (prePerturbForm_nonneg Q O μ u.val) real_inner_self_nonneg)
    conj_inner_symm := (prePerturbCore (Q := Q) (O := O) (μ := μ)).conj_inner_symm
    add_left := (prePerturbCore (Q := Q) (O := O) (μ := μ)).add_left
    smul_left := (prePerturbCore (Q := Q) (O := O) (μ := μ)).smul_left }

private lemma prePerturbHilbert_norm_sq (u : PrePerturbHilbert Q O μ) :
    ‖u‖ ^ 2 = prePerturbForm Q O μ u.val u.val + ‖(u.val : Lp ℝ 2 m)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change prePerturbInner u u = _
  rw [prePerturbInner, real_inner_self_eq_norm_sq]

end PrePerturbHilbertInst

private lemma toLpOfCc_sum_finset {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m] {ι : Type*} (s : Finset ι)
    (f : ι → C_c(X, ℝ)) :
    toLpOfCc m (∑ i ∈ s, f i) = ∑ i ∈ s, toLpOfCc m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toLpOfCc_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toLpOfCc_add, ih]

private lemma cc_sum_finset_apply {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → C_c(X, ℝ)) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CompactlySupportedContinuousMap.coe_add,
      Pi.add_apply, ih]

private lemma tsupport_cc_mul_subset_left {X : Type*} [TopologicalSpace X] (f g : C_c(X, ℝ)) :
    tsupport ((f * g : C_c(X, ℝ)) : X → ℝ) ⊆ tsupport (f : X → ℝ) :=
  closure_minimal (fun _ hx ↦ subset_tsupport _ fun h0 ↦ hx
    (by rw [CompactlySupportedContinuousMap.mul_apply, h0, zero_mul])) isClosed_closure

private lemma memLp_top_toLpOfCc_of_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [IsFiniteMeasureOnCompacts m] (f : C_c(X, ℝ)) {B : ℝ}
    (hfB : ∀ x, |f x| ≤ B) : MemLp ((toLpOfCc m f : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) B
    ((toLpOfCc_coeFn m f).mono fun x hx ↦ by rw [Real.norm_eq_abs, hx]; exact hfB x)

private lemma eLpNorm_top_toReal_le_of_bound {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f : Lp ℝ 2 m} {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ᵐ x ∂m, |(f : X → ℝ) x| ≤ B) :
    (eLpNorm (f : X → ℝ) ⊤ m).toReal ≤ B := by
  have hle : eLpNorm (f : X → ℝ) ⊤ m ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact essSup_le_of_ae_le _ (hfB.mono fun x hx ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

private lemma measure_preimage_eq_zero_of_isClosable_isCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {m : Measure X} [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O)
    [IsFiniteMeasureOnCompacts μ] (hclos : IsClosableForm (prePerturbForm Q O μ)) {K : Set X}
    (hK : IsCompact K) (hKO : K ⊆ (O : Set X)) (hKp : IsPolar Q K) :
    μ (Subtype.val ⁻¹' K) = 0 := by
  have hcapK : cap Q K = 0 := (isPolar_iff Q).mp hKp
  have hex : ∀ n : ℕ, ∃ u : C_c(X, ℝ), ∃ hu : toLpOfCc m u ∈ Q.domain,
      (∀ x ∈ K, 1 ≤ u x) ∧ Q.formNormSq ⟨toLpOfCc m u, hu⟩ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : cap Q K < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [hcapK]; exact ENNReal.ofReal_pos.mpr (by positivity)
    rw [cap_isCompact_eq_iInf_cc Q hreg hK] at hlt
    obtain ⟨u, h1⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hu, h2⟩ := iInf_lt_iff.mp h1
    obtain ⟨huK, h3⟩ := iInf_lt_iff.mp h2
    exact ⟨u, hu, huK, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h3⟩
  choose u huD huK hu_norm using hex
  let T : C(ℝ, ℝ) := ⟨unitCutoff, continuous_unitCutoff⟩
  let φ : ℕ → C_c(X, ℝ) := fun n ↦ (u n).compLeft T
  have hφ_dom (n : ℕ) : ∃ hmem : toLpOfCc m (φ n) ∈ Q.domain,
      Q.form ⟨toLpOfCc m (φ n), hmem⟩ ⟨toLpOfCc m (φ n), hmem⟩ ≤
        Q.form ⟨toLpOfCc m (u n), huD n⟩ ⟨toLpOfCc m (u n), huD n⟩ :=
    toLpOfCc_compLeft_mem_domain Q (huD n) unitCutoff_zero abs_unitCutoff_sub_le
  have hφ_Icc (n : ℕ) (x : X) : φ n x ∈ Icc (0 : ℝ) 1 := by
    rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]
    exact unitCutoff_mem_Icc _
  have hφ_K (n : ℕ) : EqOn (φ n) 1 K := fun x hxK ↦ by
    rw [CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero, Pi.one_apply]
    exact unitCutoff_of_one_le (huK n x hxK)
  obtain ⟨ψ, hψD, hψ_Icc, hψK, hψO⟩ := exists_cc_cutoff_between Q hreg hK O.isOpen hKO
  let f : ℕ → C_c(X, ℝ) := fun n ↦ ψ * φ n
  have hf_ae (n : ℕ) : (toLpOfCc m (f n) : X → ℝ) =ᵐ[m]
      fun x ↦ (toLpOfCc m ψ : X → ℝ) x * (toLpOfCc m (φ n) : X → ℝ) x := by
    filter_upwards [toLpOfCc_coeFn m (f n), toLpOfCc_coeFn m ψ,
      toLpOfCc_coeFn m (φ n)] with x h1 h2 h3
    rw [h1, CompactlySupportedContinuousMap.mul_apply, h2, h3]
  have hψ_top : MemLp ((toLpOfCc m ψ : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
    memLp_top_toLpOfCc_of_bound m ψ (fun x ↦ by
      rw [abs_of_nonneg (hψ_Icc x).1]; exact (hψ_Icc x).2)
  have hφ_top (n : ℕ) : MemLp ((toLpOfCc m (φ n) : Lp ℝ 2 m) : X → ℝ) ⊤ m :=
    memLp_top_toLpOfCc_of_bound m (φ n) (fun x ↦ by
      rw [abs_of_nonneg (hφ_Icc n x).1]; exact (hφ_Icc n x).2)
  have hf_Qdom (n : ℕ) : toLpOfCc m (f n) ∈ Q.domain :=
    Q.mul_mem_of_memLp_top hψD (hφ_dom n).1 hψ_top (hφ_top n) (hf_ae n)
  have hf_tsup (n : ℕ) : tsupport (f n : X → ℝ) ⊆ (O : Set X) :=
    (tsupport_cc_mul_subset_left ψ (φ n)).trans hψO
  let v : ℕ → prePerturbDomain Q O :=
    fun n ↦ ⟨toLpOfCc m (f n), ⟨f n, hf_Qdom n, hf_tsup n, rfl⟩⟩
  have hK_pre_comp : IsCompact (Subtype.val ⁻¹' K : Set O) := by
    have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' K) = K :=
      Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hKO hx⟩, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ hK)
  have hv_Lp_le (n : ℕ) : ‖(v n : Lp ℝ 2 m)‖ ≤ ‖toLpOfCc m (φ n)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [toLpOfCc_coeFn m (f n), toLpOfCc_coeFn m (φ n)] with x h1 h2
    change |(toLpOfCc m (f n) : X → ℝ) x| ≤ |(toLpOfCc m (φ n) : X → ℝ) x|
    rw [h1, h2, CompactlySupportedContinuousMap.mul_apply,
      abs_of_nonneg (mul_nonneg (hψ_Icc x).1 (hφ_Icc n x).1),
      abs_of_nonneg (hφ_Icc n x).1]
    exact mul_le_of_le_one_left (hφ_Icc n x).1 (hψ_Icc x).2
  have hφ_Lp_sq : ∀ n, ‖toLpOfCc m (φ n)‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hL2 : ‖toLpOfCc m (φ n)‖ ^ 2 ≤ Q.formNormSq ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩ := by
      rw [ClosedMarkovForm.formNormSq_def]
      exact le_add_of_nonneg_left (Q.nonneg _)
    have hQ1 : Q.formNormSq ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩ ≤
        Q.form ⟨toLpOfCc m (u n), huD n⟩ ⟨toLpOfCc m (u n), huD n⟩ +
          ‖toLpOfCc m (u n)‖ ^ 2 := by
      rw [ClosedMarkovForm.formNormSq_def]
      have hL2u : ‖toLpOfCc m (φ n)‖ ^ 2 ≤ ‖toLpOfCc m (u n)‖ ^ 2 := by
        have hnorm : ‖toLpOfCc m (φ n)‖ ≤ ‖toLpOfCc m (u n)‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
            (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
          filter_upwards [toLpOfCc_coeFn m (φ n), toLpOfCc_coeFn m (u n)] with x h1 h2
          rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
            CompactlySupportedContinuousMap.compLeft_apply unitCutoff_zero]
          dsimp only [T]
          simpa [unitCutoff_zero] using abs_unitCutoff_sub_le (u n x) 0
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      exact add_le_add (hφ_dom n).2 hL2u
    rw [← ClosedMarkovForm.formNormSq_def] at hQ1
    exact hL2.trans (hQ1.trans (hu_norm n).le)
  have hv_Lp_tend : Tendsto (fun n ↦ ‖(v n : Lp ℝ 2 m)‖) atTop (𝓝 0) := by
    have hv_bd (n : ℕ) : ‖(v n : Lp ℝ 2 m)‖ ≤ Real.sqrt (1 / ((n : ℝ) + 1)) :=
      (hv_Lp_le n).trans (Real.le_sqrt_of_sq_le (hφ_Lp_sq n))
    have ht : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [Real.sqrt_zero] using h0
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hv_bd ht
  let Mψ := ∫ x : O, ψ x.1 ^ 2 ∂μ
  have hψ_int : Integrable (fun x : O ↦ ψ x.1 ^ 2) μ := by
    have hK_ψ : IsCompact (Subtype.val ⁻¹' tsupport (ψ : X → ℝ) : Set O) := by
      have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' tsupport (ψ : X → ℝ)) =
          tsupport (ψ : X → ℝ) :=
        Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hψO hx⟩, rfl⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (heq.symm ▸ ψ.hasCompactSupport)
    refine ((ψ.continuous.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (hK_ψ.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_)
        hK_ψ.isClosed))
    rw [Function.mem_support, Pi.pow_apply, Function.comp_apply, ne_eq, sq_eq_zero_iff] at hx
    exact subset_tsupport _ hx
  have hv_form_bd (n : ℕ) : prePerturbForm Q O μ (v n) (v n) ≤
      (Real.sqrt (Q.form ⟨toLpOfCc m ψ, hψD⟩ ⟨toLpOfCc m ψ, hψD⟩) + 1) ^ 2 + Mψ := by
    rw [prePerturbForm_apply Q O μ (v n).2 (v n).2]
    have hQ_sq : Q.form ⟨toLpOfCc m (f n), hf_Qdom n⟩ ⟨toLpOfCc m (f n), hf_Qdom n⟩ ≤
        (Real.sqrt (Q.form ⟨toLpOfCc m ψ, hψD⟩ ⟨toLpOfCc m ψ, hψD⟩) + 1) ^ 2 := by
      have hsqrt := Q.sqrt_form_mul_le hψD (hφ_dom n).1 hψ_top (hφ_top n) (hf_ae n) (hf_Qdom n)
      have hn1 : (eLpNorm ((toLpOfCc m ψ : Lp ℝ 2 m) : X → ℝ) ⊤ m).toReal ≤ 1 :=
        eLpNorm_top_toReal_le_of_bound zero_le_one ((toLpOfCc_coeFn m ψ).mono fun x hx ↦ by
          rw [hx, abs_of_nonneg (hψ_Icc x).1]; exact (hψ_Icc x).2)
      have hn2 : (eLpNorm ((toLpOfCc m (φ n) : Lp ℝ 2 m) : X → ℝ) ⊤ m).toReal ≤ 1 :=
        eLpNorm_top_toReal_le_of_bound zero_le_one ((toLpOfCc_coeFn m (φ n)).mono fun x hx ↦ by
          rw [hx, abs_of_nonneg (hφ_Icc n x).1]; exact (hφ_Icc n x).2)
      have hqφ : Q.form ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩ ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩ ≤ 1 := by
        have h1 : Q.form ⟨toLpOfCc m (u n), huD n⟩ ⟨toLpOfCc m (u n), huD n⟩ ≤
            Q.formNormSq ⟨toLpOfCc m (u n), huD n⟩ := by
          rw [ClosedMarkovForm.formNormSq_def]; exact le_add_of_nonneg_right (sq_nonneg _)
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
        exact (hφ_dom n).2.trans (h1.trans ((hu_norm n).le.trans h2))
      have hsqφ : Real.sqrt (Q.form ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩
          ⟨toLpOfCc m (φ n), (hφ_dom n).1⟩) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by simpa using hqφ⟩
      have hle : Real.sqrt (Q.form ⟨toLpOfCc m (f n), hf_Qdom n⟩
            ⟨toLpOfCc m (f n), hf_Qdom n⟩) ≤
          1 * Real.sqrt (Q.form ⟨toLpOfCc m ψ, hψD⟩ ⟨toLpOfCc m ψ, hψD⟩) + 1 * 1 :=
        hsqrt.trans (add_le_add
          (mul_le_mul hn2 le_rfl (Real.sqrt_nonneg _) zero_le_one)
          (mul_le_mul hn1 hsqφ (Real.sqrt_nonneg _) zero_le_one))
      have hnonneg : 0 ≤ Real.sqrt (Q.form ⟨toLpOfCc m (f n), hf_Qdom n⟩
          ⟨toLpOfCc m (f n), hf_Qdom n⟩) := Real.sqrt_nonneg _
      have hrhs : Real.sqrt (Q.form ⟨toLpOfCc m (f n), hf_Qdom n⟩
          ⟨toLpOfCc m (f n), hf_Qdom n⟩) ≤
          Real.sqrt (Q.form ⟨toLpOfCc m ψ, hψD⟩ ⟨toLpOfCc m ψ, hψD⟩) + 1 := by
        linarith
      simpa only [Real.sq_sqrt (Q.nonneg _)] using pow_le_pow_left₀ hnonneg hrhs 2
    have hpt_le (x : O) : f n x.1 * f n x.1 ≤ ψ x.1 ^ 2 := by
      have hfx : f n x.1 = ψ x.1 * φ n x.1 := by
        change (ψ * φ n) x.1 = ψ x.1 * φ n x.1
        rw [CompactlySupportedContinuousMap.mul_apply]
      have hsq1 : φ n x.1 ^ 2 ≤ 1 := by nlinarith [(hφ_Icc n x.1).1, (hφ_Icc n x.1).2]
      calc f n x.1 * f n x.1 = ψ x.1 ^ 2 * φ n x.1 ^ 2 := by rw [hfx]; ring
        _ ≤ ψ x.1 ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
        _ = ψ x.1 ^ 2 := mul_one _
    have hμ_le : ∫ x : O, f n x.1 * f n x.1 ∂μ ≤ Mψ := by
      have hf_int : Integrable (fun x : O ↦ f n x.1 * f n x.1) μ := by
        refine hψ_int.mono' (((((ψ.continuous.mul (φ n).continuous).comp
          continuous_subtype_val).mul ((ψ.continuous.mul (φ n).continuous).comp
            continuous_subtype_val))).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_self_nonneg _)]
        exact hpt_le x
      exact integral_mono hf_int hψ_int hpt_le
    exact add_le_add hQ_sq hμ_le
  let H₀ := PrePerturbHilbert Q O μ
  let ι : H₀ →ₗᵢ[ℝ] UniformSpace.Completion H₀ := UniformSpace.Completion.toComplₗᵢ
  let B : ℝ := Real.sqrt
    ((Real.sqrt (Q.form ⟨toLpOfCc m ψ, hψD⟩ ⟨toLpOfCc m ψ, hψD⟩) + 1) ^ 2 + Mψ + 1)
  have hB_bd (n : ℕ) : ‖ι ⟨v n⟩‖ ≤ B := by
    rw [ι.norm_map]
    refine Real.le_sqrt_of_sq_le ?_
    rw [prePerturbHilbert_norm_sq ⟨v n⟩]
    have hL1 : ‖(v n : Lp ℝ 2 m)‖ ^ 2 ≤ 1 := by
      have hsq : ‖(v n : Lp ℝ 2 m)‖ ^ 2 ≤ ‖toLpOfCc m (φ n)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_Lp_le n) 2
      have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
      exact hsq.trans ((hφ_Lp_sq n).trans hle1)
    linarith [hv_form_bd n]
  obtain ⟨η, w, hη_mono, hw⟩ := hilbert_banach_saks (fun n ↦ ι ⟨v n⟩) hB_bd
  let g : ℕ → prePerturbDomain Q O := fun N ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, v (η k)
  let G : ℕ → C_c(X, ℝ) := fun N ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (η k)
  have hg_Lp_eq (N : ℕ) : (g N).1 = toLpOfCc m (G N) := by
    dsimp only [g, G]
    rw [Submodule.coe_smul, Submodule.coe_sum, toLpOfCc_smul, toLpOfCc_sum_finset]
  have hι_g (N : ℕ) : ι ⟨g N⟩ = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, ι ⟨v (η k)⟩ := by
    rw [← map_sum ι _ _, ← map_smul ι _ _]
    congr 1
    have hsum : (PrePerturbHilbert.mk (∑ k ∈ Finset.range N, v (η k)) : H₀) =
        ∑ k ∈ Finset.range N, ⟨v (η k)⟩ := by
      induction Finset.range N using Finset.induction_on with
      | empty => rfl
      | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    change PrePerturbHilbert.mk ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, v (η k)) = _
    rw [← hsum]; rfl
  have hg_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m₁ ≥ N, ∀ n₁ ≥ N,
      prePerturbForm Q O μ (g m₁ - g n₁) (g m₁ - g n₁) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m₁ hm n₁ hn ↦ ?_⟩
    have hd : dist (ι ⟨g m₁⟩) (ι ⟨g n₁⟩) < Real.sqrt ε := by
      simpa only [hι_g] using hN m₁ hm n₁ hn
    rw [dist_eq_norm, ← map_sub, ι.norm_map] at hd
    have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero
    rw [Real.sq_sqrt hε.le] at hsq
    have hsub : (⟨g m₁⟩ - ⟨g n₁⟩ : H₀) = ⟨g m₁ - g n₁⟩ := rfl
    rw [hsub, prePerturbHilbert_norm_sq ⟨g m₁ - g n₁⟩] at hsq
    linarith [sq_nonneg ‖((g m₁ - g n₁ : prePerturbDomain Q O) : Lp ℝ 2 m)‖]
  have hg_Lp : Tendsto (fun N ↦ ‖(g N : Lp ℝ 2 m)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_cesaro_of_tendsto (hv_Lp_tend.comp hη_mono.tendsto_atTop))
    have hval : (g N : Lp ℝ 2 m) = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (v (η k) : Lp ℝ 2 m) := by
      change ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, v (η k) : prePerturbDomain Q O).1 = _
      rw [Submodule.coe_smul, Submodule.coe_sum]
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hg_form_tend := hclos g hg_cauchy hg_Lp
  have hK_le (N : ℕ) (hN : 1 ≤ N) :
      (μ (Subtype.val ⁻¹' K)).toReal ≤ prePerturbForm Q O μ (g N) (g N) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hg_G_mem : toLpOfCc m (G N) ∈ prePerturbDomain Q O := by
      rw [← hg_Lp_eq N]; exact (g N).2
    have hg_sub : g N = ⟨toLpOfCc m (G N), hg_G_mem⟩ := Subtype.ext (hg_Lp_eq N)
    rw [hg_sub, prePerturbForm_apply Q O μ hg_G_mem hg_G_mem]
    have hGN_tsup : tsupport (G N : X → ℝ) ⊆ (O : Set X) := by
      refine (closure_minimal (fun x hx ↦ ?_) isClosed_closure).trans hψO
      rw [Function.mem_support] at hx
      change (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, f (η k)) x ≠ 0 at hx
      have hsum_ne : (∑ k ∈ Finset.range N, f (η k)) x ≠ 0 := right_ne_zero_of_mul hx
      rw [cc_sum_finset_apply] at hsum_ne
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      exact tsupport_cc_mul_subset_left ψ (φ (η k)) (subset_tsupport _ hk)
    have hG_int : Integrable (fun x : O ↦ G N x.1 * G N x.1) μ := by
      have hK_G : IsCompact (Subtype.val ⁻¹' tsupport (G N : X → ℝ) : Set O) := by
        have heq : (Subtype.val : O → X) '' (Subtype.val ⁻¹' tsupport (G N : X → ℝ)) =
            tsupport (G N : X → ℝ) :=
          Set.image_preimage_eq_iff.mpr fun x hx ↦ ⟨⟨x, hGN_tsup hx⟩, rfl⟩
        exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (heq.symm ▸ (G N).hasCompactSupport)
      refine ((G N).continuous.comp continuous_subtype_val |>.mul
        ((G N).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
          (hK_G.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx ↦ ?_)
            hK_G.isClosed))
      rw [Function.mem_support] at hx; exact subset_tsupport _ (left_ne_zero_of_mul hx)
    have hK_eq_1 : ∀ x ∈ (Subtype.val ⁻¹' K : Set O), 1 ≤ G N x.1 * G N x.1 := fun x hxK ↦ by
      have hG1 : G N x.1 = 1 := by
        change (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, f (η k)) x.1 = 1
        rw [cc_sum_finset_apply]
        have hf1 : ∀ k ∈ Finset.range N, f (η k) x.1 = 1 := fun k _ ↦ by
          dsimp only [f]
          rw [CompactlySupportedContinuousMap.mul_apply, hψK hxK, hφ_K (η k) hxK, Pi.one_apply,
            mul_one]
        rw [Finset.sum_congr rfl hf1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hN_pos.ne']
      rw [hG1, mul_one]
    have hint_le : (μ (Subtype.val ⁻¹' K)).toReal ≤ ∫ x : O, G N x.1 * G N x.1 ∂μ := by
      have h1 : (μ (Subtype.val ⁻¹' K)).toReal =
          ∫ _ in (Subtype.val ⁻¹' K : Set O), (1 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
      rw [h1]
      refine (setIntegral_mono_on (integrableOn_const hK_pre_comp.measure_lt_top.ne)
        hG_int.integrableOn hK_pre_comp.measurableSet hK_eq_1).trans
        (setIntegral_le_integral hG_int (ae_of_all _ fun x ↦ mul_self_nonneg _))
    exact hint_le.trans (le_add_of_nonneg_left (Q.nonneg _))
  have hreal_le : (μ (Subtype.val ⁻¹' K)).toReal ≤ 0 :=
    ge_of_tendsto hg_form_tend (eventually_atTop.mpr ⟨1, hK_le⟩)
  have hreal_zero : (μ (Subtype.val ⁻¹' K)).toReal = 0 :=
    le_antisymm hreal_le ENNReal.toReal_nonneg
  rw [ENNReal.toReal_eq_zero_iff] at hreal_zero
  exact hreal_zero.resolve_right hK_pre_comp.measure_lt_top.ne

private lemma isAdmissiblePair_of_isClosableForm_prePerturbForm {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {m : Measure X} [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O) [μ.Regular]
    (hclos : IsClosableForm (prePerturbForm Q O μ)) : IsAdmissiblePair Q O μ := by
  intro A hA hAp
  have : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  let K_ex : CompactExhaustion O := CompactExhaustion.choice O
  have hAK_zero (n : ℕ) : μ (A ∩ K_ex n) = 0 := by
    have hAm : MeasurableSet (A ∩ K_ex n) := hA.inter (K_ex.isClosed n).measurableSet
    have hne : μ (A ∩ K_ex n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (K_ex.isCompact n).measure_lt_top).ne
    rw [hAm.measure_eq_iSup_isCompact_of_ne_top hne]
    refine le_antisymm (iSup₂_le fun C hC ↦ iSup_le fun hCc ↦ ?_) bot_le
    have hC_comp : IsCompact (Subtype.val '' C) := hCc.image continuous_subtype_val
    have hC_O : Subtype.val '' C ⊆ (O : Set X) := Subtype.coe_image_subset (O : Set X) C
    have hC_pol : IsPolar Q (Subtype.val '' C) :=
      hAp.subset (Set.image_mono (hC.trans inter_subset_left))
    have h0 := measure_preimage_eq_zero_of_isClosable_isCompact Q hreg O μ hclos hC_comp hC_O hC_pol
    rw [Subtype.val_injective.preimage_image C] at h0
    exact le_of_eq h0
  have hA_eq : A = ⋃ n : ℕ, A ∩ K_ex n := by
    rw [← Set.inter_iUnion, K_ex.iUnion_eq, Set.inter_univ]
  rw [hA_eq]
  exact measure_iUnion_null hAK_zero

/-- **Proposition 3.1**: for a regular Dirichlet form `Q`, an open set `O ⊆ X`, and a Radon
measure `μ` on `O`, `(O, μ)` is an admissible pair for `Q` if and only if `prePerturbForm Q O μ`
is closable on `Lp ℝ 2 m`. -/
theorem isAdmissiblePair_iff_isClosableForm_prePerturbForm {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {m : Measure X} [m.Regular] [m.IsOpenPosMeasure] (Q : DirichletForm m)
    (hreg : IsRegularDirichletForm Q) (O : Opens X) (μ : Measure O) [μ.Regular] :
    IsAdmissiblePair Q O μ ↔ IsClosableForm (prePerturbForm Q O μ) :=
  ⟨fun h ↦ prePerturbForm_isClosable_of_isAdmissiblePair Q hreg O μ h,
    fun h ↦ isAdmissiblePair_of_isClosableForm_prePerturbForm Q hreg O μ h⟩

end PropositionThreeOne

end DirichletForm

end Analysis
