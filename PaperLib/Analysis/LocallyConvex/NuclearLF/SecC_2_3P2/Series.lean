/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.Bounded
public import TauCeti.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Metrizability, Converse Convergence, and Grothendieck's Series Representation

This module establishes first-countability and Fréchet permanence for locally convex projective
tensor products of metrizable polynormable spaces, converse convergence of tensor series with
summable scalar coefficients and bounded (or null) factor sequences, and Grothendieck's series
representation theorem for elements of the completed projective tensor product
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F`.

## Main declarations

- `LocallyConvex.ProjectiveTensor.firstCountableTopology`: the projective tensor product of two
  first-countable polynormable spaces is first-countable.
- `IsFrechetSpace.completedProjectiveTensor_of_firstCountable`: the completed projective tensor
  product of two first-countable polynormable spaces is a Fréchet space (without completeness or
  Hausdorff assumptions on the factors).
- `LocallyConvex.CompletedProjectiveTensor.summable_smul_tmul_of_isVonNBounded`: if `‖c k‖` is
  summable and the factor sequences `x` and `y` have von Neumann bounded ranges, then
  `k ↦ c k • CompletedProjectiveTensor.tmul 𝕜 E F (x k) (y k)` is summable.
- `LocallyConvex.CompletedProjectiveTensor.summable_smul_tmul_of_tendsto_zero`: specialization
  to null factor sequences `x k → 0` and `y k → 0`.
- `Seminorm.exists_fin_pos_sum_tmul_of_projectiveTensor_lt`: weighted finite pure-tensor
  decomposition of elements strictly inside `(p.projectiveTensor q).ball 0 (c * r₁ * r₂)`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_smul_tmul_tendsto_zero_of_firstCountable`:
  Grothendieck's series representation theorem for first-countable polynormable spaces over
  `[RCLike 𝕜]`.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_smul_tmul_tendsto_zero`: Fréchet-space
  specialization of Grothendieck's series representation theorem.
- `LocallyConvex.CompletedProjectiveTensor.exists_hasSum_smul_tmul_tendsto_zero_tsum_le_one`:
  sharpened Fréchet-space representation with `∑' k, ‖c k‖ ≤ 1`.

## Source correspondence

- Schaefer, *Topological Vector Spaces*, Ch. III, 6.4 (Grothendieck's series representation in
  completed projective tensor products of metrizable locally convex spaces).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped NNReal TensorProduct

/-! ### First-countability and Fréchet permanence -/

section FirstCountableAndFrechet

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- The locally convex projective tensor product of two first-countable polynormable spaces is
first-countable. -/
theorem LocallyConvex.ProjectiveTensor.firstCountableTopology
    [PolynormableSpace 𝕜 E] [FirstCountableTopology E]
    [PolynormableSpace 𝕜 F] [FirstCountableTopology F] :
    FirstCountableTopology (ProjectiveTensor 𝕜 E F) := by
  obtain ⟨p, hp_mono, hp⟩ := WithSeminorms.exists_monotone_nat 𝕜 E
  obtain ⟨q, hq_mono, hq⟩ := WithSeminorms.exists_monotone_nat 𝕜 F
  exact (hp.projectiveTensor_monotone hq hp_mono hq_mono).firstCountableTopology

/-- The completed projective tensor product of two first-countable polynormable spaces is a
Fréchet space (without assuming completeness or separation on the factors). -/
theorem IsFrechetSpace.completedProjectiveTensor_of_firstCountable
    [PolynormableSpace 𝕜 E] [FirstCountableTopology E]
    [PolynormableSpace 𝕜 F] [FirstCountableTopology F] :
    IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := by
  obtain ⟨p, hp_mono, hp⟩ := WithSeminorms.exists_monotone_nat 𝕜 E
  obtain ⟨q, hq_mono, hq⟩ := WithSeminorms.exists_monotone_nat 𝕜 F
  exact IsFrechetSpace.of_withSeminorms
    (hp.completedProjectiveTensor_monotone hq hp_mono hq_mono)

end FirstCountableAndFrechet

/-! ### Converse convergence of projective tensor series -/

section ConverseConvergence

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

namespace LocallyConvex.CompletedProjectiveTensor

/-- If `c : ℕ → 𝕜` is absolutely summable and `x : ℕ → E`, `y : ℕ → F` have von Neumann bounded
ranges in polynormable spaces `E` and `F`, then `k ↦ c k • tmul 𝕜 E F (x k) (y k)` is summable in
`CompletedProjectiveTensor 𝕜 E F`. -/
theorem summable_smul_tmul_of_isVonNBounded
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    {c : ℕ → 𝕜} {x : ℕ → E} {y : ℕ → F}
    (hc : Summable fun k ↦ ‖c k‖)
    (hx : Bornology.IsVonNBounded 𝕜 (Set.range x))
    (hy : Bornology.IsVonNBounded 𝕜 (Set.range y)) :
    Summable fun k ↦ c k • tmul 𝕜 E F (x k) (y k) := by
  have hws : WithSeminorms (fun pq :
      {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q} ↦
      seminorm pq.1.2 pq.2.2) :=
    (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion
  refine hws.summable_of_summable_seminorm fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_
  obtain ⟨rx, hrx_pos, hrx⟩ :=
    (PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.mp hx ⟨p, hp⟩
  obtain ⟨ry, hry_pos, hry⟩ :=
    (PolynormableSpace.withSeminorms 𝕜 F).isVonNBounded_iff_seminorm_bounded.mp hy ⟨q, hq⟩
  refine Summable.of_nonneg_of_le (fun k ↦ apply_nonneg _ _) (fun k ↦ ?_)
    (hc.mul_left (rx * ry))
  calc seminorm hp hq (c k • tmul 𝕜 E F (x k) (y k))
      = ‖c k‖ * seminorm hp hq (tmul 𝕜 E F (x k) (y k)) := map_smul_eq_mul _ _ _
    _ ≤ ‖c k‖ * (p (x k) * q (y k)) :=
        mul_le_mul_of_nonneg_left (seminorm_tmul_le hp hq (x k) (y k)) (norm_nonneg _)
    _ ≤ ‖c k‖ * (rx * ry) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (hrx (x k) ⟨k, rfl⟩).le (hry (y k) ⟨k, rfl⟩).le
          (apply_nonneg q _) hrx_pos.le
    _ = rx * ry * ‖c k‖ := by ring

/-- If `c : ℕ → 𝕜` is absolutely summable and `x : ℕ → E`, `y : ℕ → F` converge to `0` in
polynormable spaces `E` and `F`, then `k ↦ c k • tmul 𝕜 E F (x k) (y k)` is summable in
`CompletedProjectiveTensor 𝕜 E F`. -/
theorem summable_smul_tmul_of_tendsto_zero
    [PolynormableSpace 𝕜 E] [PolynormableSpace 𝕜 F]
    {c : ℕ → 𝕜} {x : ℕ → E} {y : ℕ → F}
    (hc : Summable fun k ↦ ‖c k‖)
    (hx : Tendsto x atTop (𝓝 0))
    (hy : Tendsto y atTop (𝓝 0)) :
    Summable fun k ↦ c k • tmul 𝕜 E F (x k) (y k) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  exact summable_smul_tmul_of_isVonNBounded hc (hx.isVonNBounded_range 𝕜)
    (hy.isVonNBounded_range 𝕜)

end LocallyConvex.CompletedProjectiveTensor

end ConverseConvergence

/-! ### Weighted finite pure-tensor decompositions -/

section WeightedDecomposition

namespace Seminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Over `[RCLike 𝕜]`, if `(p.projectiveTensor q) z < c * r₁ * r₂` with `0 < c`, `0 < r₁`,
`0 < r₂`, then `z` decomposes as a nonempty finite weighted sum `∑ i, (w i : 𝕜) • (x i ⊗ₜ y i)`
with nonnegative real weights summing to `c` and factors satisfying `p (x i) < r₁`,
`q (y i) < r₂`. -/
theorem exists_fin_pos_sum_tmul_of_projectiveTensor_lt {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {z : E ⊗[𝕜] F} {c r₁ r₂ : ℝ} (hc : 0 < c) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hz : (p.projectiveTensor q) z < c * r₁ * r₂) :
    ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (x : Fin n → E) (y : Fin n → F),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = c) ∧ (∀ i, p (x i) < r₁) ∧ (∀ i, q (y i) < r₂) ∧
        ∑ i, (w i : 𝕜) • (x i ⊗ₜ[𝕜] y i) = z := by
  obtain ⟨n, a, b, rfl, hsum⟩ := exists_sum_tmul_eq_of_projectiveTensor_lt hz
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, Nat.one_pos, fun _ ↦ c, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ hc.le, by simp,
      fun _ ↦ by simpa using hr₁, fun _ ↦ by simpa using hr₂, by simp⟩
  · set R := r₁ * r₂
    have hR : 0 < R := mul_pos hr₁ hr₂
    have hcR : c * r₁ * r₂ = c * R := by ring
    rw [hcR] at hsum
    set gap := c * R - ∑ i : Fin n, p (a i) * q (b i)
    have hgap : 0 < gap := sub_pos.mpr hsum
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set w : Fin n → ℝ := fun i ↦ (p (a i) * q (b i) + gap / n) / R
    have hw_pos : ∀ i, 0 < w i := fun i ↦
      div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (apply_nonneg p _) (apply_nonneg q _))
        (div_pos hgap hnR)) hR
    have hw_sum : ∑ i : Fin n, w i = c := by
      simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ gap hnR.ne', add_sub_cancel, mul_div_cancel_right₀ c hR.ne']
    have hterm : ∀ i : Fin n, ∃ x : E, ∃ y : F,
        p x < r₁ ∧ q y < r₂ ∧ (w i : 𝕜) • (x ⊗ₜ[𝕜] y) = a i ⊗ₜ[𝕜] b i := fun i ↦ by
      have hwi_pos : 0 < w i := hw_pos i
      have hwi_ne : (w i : 𝕜) ≠ 0 := by exact_mod_cast hwi_pos.ne'
      set u := ((w i : 𝕜)⁻¹) • a i
      have hpu_qv : p u * q (b i) < R := by
        have hpu : p u = (w i)⁻¹ * p (a i) := by
          rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwi_pos]
        have hlt : p (a i) * q (b i) < w i * R := by
          rw [div_mul_cancel₀ _ hR.ne']; linarith [div_pos hgap hnR]
        rw [hpu, mul_assoc]
        exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hwi_pos)).trans_eq
          (inv_mul_cancel_left₀ hwi_pos.ne' R)
      have hs_ex : ∃ s : ℝ, 0 < s ∧ s * p u < r₁ ∧ s⁻¹ * q (b i) < r₂ := by
        by_cases hpu0 : p u = 0
        · have hs_pos : 0 < q (b i) / r₂ + 1 := by positivity
          refine ⟨q (b i) / r₂ + 1, hs_pos, by simpa [hpu0] using hr₁, ?_⟩
          rw [inv_mul_lt_iff₀ hs_pos]
          have hq := mul_lt_mul_of_pos_right (lt_add_one (q (b i) / r₂)) hr₂
          rw [div_mul_cancel₀ _ hr₂.ne'] at hq; linarith
        · have hpu_pos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hpu0)
          have hlt : q (b i) / r₂ < r₁ / p u := by
            rw [div_lt_div_iff₀ hr₂ hpu_pos]
            simpa only [mul_comm (q (b i)) (p u)] using hpu_qv
          obtain ⟨s, hs1, hs2⟩ := exists_between hlt
          have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (apply_nonneg q _) hr₂.le) hs1
          refine ⟨s, hs_pos, (lt_div_iff₀ hpu_pos).mp hs2, ?_⟩
          rw [inv_mul_lt_iff₀ hs_pos]; linarith [(div_lt_iff₀ hr₂).mp hs1]
      obtain ⟨s, hs_pos, hsu, hsv⟩ := hs_ex
      have hs_ne : (s : 𝕜) ≠ 0 := by exact_mod_cast hs_pos.ne'
      refine ⟨(s : 𝕜) • u, (s : 𝕜)⁻¹ • b i, ?_, ?_, ?_⟩
      · simpa [map_smul_eq_mul, abs_of_pos hs_pos] using hsu
      · simpa [map_smul_eq_mul, abs_of_pos hs_pos] using hsv
      · rw [TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
          TensorProduct.smul_tmul', smul_smul, mul_inv_cancel₀ hwi_ne, one_smul]
    choose x y hx hy hxy using hterm
    exact ⟨n, hn, w, x, y, fun i ↦ (hw_pos i).le, hw_sum, hx, hy, by simp only [hxy]⟩

end Seminorm

end WeightedDecomposition

/-! ### Block-flattening utilities for Grothendieck's series representation -/

section BlockFlattening

private def blockOffset (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, m i

private lemma blockOffset_zero (m : ℕ → ℕ) : blockOffset m 0 = 0 := rfl

private lemma blockOffset_succ (m : ℕ → ℕ) (n : ℕ) :
    blockOffset m (n + 1) = blockOffset m n + m n :=
  Finset.sum_range_succ m n

private lemma blockOffset_strictMono {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) :
    StrictMono (blockOffset m) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [blockOffset_succ]; exact Nat.lt_add_of_pos_right (hm n)

private lemma blockOffset_le_self {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (n : ℕ) :
    n ≤ blockOffset m n :=
  (blockOffset_strictMono hm).id_le n

private lemma exists_blockIndex {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (k : ℕ) :
    ∃ n : ℕ, blockOffset m n ≤ k ∧ k < blockOffset m (n + 1) := by
  have hlt : ∃ n, k < blockOffset m n :=
    ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (blockOffset_le_self hm (k + 1))⟩
  let j := Nat.find hlt
  have hj_lt : k < blockOffset m j := Nat.find_spec hlt
  have hj_pos : 0 < j := by
    by_contra hj0
    have hj_eq : j = 0 := Nat.eq_zero_of_not_pos hj0
    rw [hj_eq, blockOffset_zero] at hj_lt
    exact Nat.not_lt_zero k hj_lt
  refine ⟨j - 1, ?_, by rwa [Nat.sub_add_cancel hj_pos]⟩
  have hnot := Nat.find_min hlt (Nat.sub_lt hj_pos Nat.one_pos)
  exact Nat.le_of_not_lt hnot

private noncomputable def blockOf {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (k : ℕ) : ℕ :=
  Classical.choose (exists_blockIndex hm k)

private lemma blockOffset_blockOf_le {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (k : ℕ) :
    blockOffset m (blockOf hm k) ≤ k :=
  (Classical.choose_spec (exists_blockIndex hm k)).1

private lemma lt_blockOffset_blockOf_succ {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (k : ℕ) :
    k < blockOffset m (blockOf hm k + 1) :=
  (Classical.choose_spec (exists_blockIndex hm k)).2

private lemma blockOf_eq_of_mem {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) {n k : ℕ}
    (h1 : blockOffset m n ≤ k) (h2 : k < blockOffset m (n + 1)) :
    blockOf hm k = n := by
  have hmono := blockOffset_strictMono hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockOffset m (blockOf hm k + 1) ≤ blockOffset m n :=
      hmono.monotone (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge (hle.trans h1) (lt_blockOffset_blockOf_succ hm k)
  · have hle : blockOffset m (n + 1) ≤ blockOffset m (blockOf hm k) :=
      hmono.monotone (Nat.succ_le_of_lt hgt)
    exact not_lt_of_ge (hle.trans (blockOffset_blockOf_le hm k)) h2

private lemma blockOf_ge_of_ge {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) {N k : ℕ}
    (hk : blockOffset m N ≤ k) : N ≤ blockOf hm k := by
  by_contra hlt
  have hle : blockOffset m (blockOf hm k + 1) ≤ blockOffset m N :=
    (blockOffset_strictMono hm).monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
  exact not_lt_of_ge (hle.trans hk) (lt_blockOffset_blockOf_succ hm k)

private noncomputable def posInBlock {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (k : ℕ) :
    Fin (m (blockOf hm k)) :=
  ⟨k - blockOffset m (blockOf hm k), by
    have hlt := lt_blockOffset_blockOf_succ hm k
    rw [blockOffset_succ] at hlt
    exact Nat.sub_lt_left_of_lt_add (blockOffset_blockOf_le hm k) hlt⟩

private noncomputable def flatten {α : Type*} {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (g : ∀ n, Fin (m n) → α) (k : ℕ) : α :=
  g (blockOf hm k) (posInBlock hm k)

private lemma flatten_apply {α : Type*} {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (g : ∀ n, Fin (m n) → α) (n : ℕ) (i : Fin (m n)) :
    flatten hm g (blockOffset m n + i.1) = g n i := by
  have hb : blockOf hm (blockOffset m n + i.1) = n := by
    refine blockOf_eq_of_mem hm (Nat.le_add_right _ _) ?_
    rw [blockOffset_succ]
    exact Nat.add_lt_add_left i.2 _
  have hval : (posInBlock hm (blockOffset m n + i.1)).1 = i.1 := by
    change blockOffset m n + i.1 - blockOffset m (blockOf hm (blockOffset m n + i.1)) = i.1
    rw [hb, Nat.add_sub_cancel_left]
  have haux : ∀ (n' : ℕ) (h : n' = n) (j : Fin (m n')), j.1 = i.1 → g n' j = g n i := by
    rintro n' rfl j hj
    exact congrArg (g n') (Fin.ext hj)
  exact haux (blockOf hm (blockOffset m n + i.1)) hb (posInBlock hm (blockOffset m n + i.1)) hval

private lemma sum_range_blockOffset {M : Type*} [AddCommMonoid M] {m : ℕ → ℕ}
    (hm : ∀ n, 0 < m n) (g : ∀ n, Fin (m n) → M) (N : ℕ) :
    ∑ k ∈ Finset.range (blockOffset m N), flatten hm g k =
      ∑ n ∈ Finset.range N, ∑ i : Fin (m n), g n i := by
  induction N with
  | zero => simp [blockOffset_zero]
  | succ N ih =>
    rw [blockOffset_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact flatten_apply hm g N i

private lemma tendsto_zero_flatten_of_monotone {𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {p : ℕ → Seminorm 𝕜 E} (hp : WithSeminorms p) (hp_mono : Monotone p)
    {m : ℕ → ℕ} (hm : ∀ n, 0 < m n) (xs : ∀ n, Fin (m n) → E)
    (hxs : ∀ n i, 1 ≤ n → p n (xs n i) < (1 / 2 : ℝ) ^ n) :
    Tendsto (flatten hm xs) atTop (𝓝 0) := by
  rw [hp.tendsto_nhds]
  intro M ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let N := max (max M N₀) 1
  rw [Filter.eventually_atTop]
  refine ⟨blockOffset m N, fun k hk ↦ ?_⟩
  have hn_ge : N ≤ blockOf hm k := blockOf_ge_of_ge hm hk
  have hM_le : M ≤ blockOf hm k := le_trans (le_trans (le_max_left M N₀) (le_max_left _ 1)) hn_ge
  have hN₀_le : N₀ ≤ blockOf hm k :=
    le_trans (le_trans (le_max_right M N₀) (le_max_left _ 1)) hn_ge
  have hpos : 1 ≤ blockOf hm k := le_trans (le_max_right _ 1) hn_ge
  rw [sub_zero]
  calc p M (flatten hm xs k) ≤ p (blockOf hm k) (flatten hm xs k) := hp_mono hM_le _
    _ < (1 / 2 : ℝ) ^ (blockOf hm k) := hxs (blockOf hm k) (posInBlock hm k) hpos
    _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by positivity) (by norm_num) hN₀_le
    _ < ε := hN₀

end BlockFlattening

/-! ### Grothendieck's series representation theorem -/

section GrothendieckSeries

namespace LocallyConvex.CompletedProjectiveTensor

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- **Grothendieck's series representation theorem** (first-countable polynormable generality):
for first-countable polynormable spaces `E` and `F` over `[RCLike 𝕜]`, every element
`u : CompletedProjectiveTensor 𝕜 E F` is the sum of an absolutely convergent series
`∑' k, c k • tmul 𝕜 E F (x k) (y k)` with `Summable (fun k ↦ ‖c k‖)`, `x k → 0`, and `y k → 0`.
-/
theorem exists_hasSum_smul_tmul_tendsto_zero_of_firstCountable
    [PolynormableSpace 𝕜 E] [FirstCountableTopology E]
    [PolynormableSpace 𝕜 F] [FirstCountableTopology F]
    (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      (Summable fun k ↦ ‖c k‖) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        HasSum (fun k ↦ c k • tmul 𝕜 E F (x k) (y k)) u := by
  obtain ⟨p, hp_mono, hp⟩ := WithSeminorms.exists_monotone_nat 𝕜 E
  obtain ⟨q, hq_mono, hq⟩ := WithSeminorms.exists_monotone_nat 𝕜 F
  let r : ℕ → Seminorm 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
    fun k ↦ seminorm (hp.continuous_seminorm k) (hq.continuous_seminorm k)
  have hr : WithSeminorms r := hp.completedProjectiveTensor_monotone hq hp_mono hq_mono
  have hr_mono : Monotone r := fun i j hij ↦
    Seminorm.completion_le_of_le _ _ fun z ↦
      Seminorm.projectiveTensor_mono (hp_mono hij) (hq_mono hij) z.toTensorProduct
  have happrox : ∀ n : ℕ, ∃ v : ProjectiveTensor 𝕜 E F,
      r (n + 1) (u - (v : CompletedProjectiveTensor 𝕜 E F)) <
        (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (n + 1) := fun n ↦ by
    have hopen : IsOpen {z : CompletedProjectiveTensor 𝕜 E F |
        r (n + 1) (u - z) < (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (n + 1)} :=
      isOpen_lt ((hr.continuous_seminorm (n + 1)).comp (continuous_const.sub continuous_id))
        continuous_const
    have hne : {z : CompletedProjectiveTensor 𝕜 E F |
        r (n + 1) (u - z) < (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (n + 1)}.Nonempty :=
      ⟨u, by simp⟩
    exact (UniformSpace.Completion.denseRange_coe
      (α := ProjectiveTensor 𝕜 E F)).exists_mem_open hopen hne
  choose v hv using happrox
  let w : ℕ → ProjectiveTensor 𝕜 E F := fun n ↦ match n with
    | 0 => v 0
    | n + 1 => v (n + 1) - v n
  have hw_sum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), w n = v N := by
    intro N
    induction N with
    | zero => simp [w]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [w]
  let cBlock : ℕ → ℝ := fun n ↦ match n with
    | 0 => (p 0).projectiveTensor (q 0) (w 0).toTensorProduct + 1
    | n + 1 => (1 / 2 : ℝ) ^ (n + 1)
  let rad : ℕ → ℝ := fun n ↦ match n with
    | 0 => 1
    | n + 1 => (1 / 2 : ℝ) ^ (n + 1)
  have hcBlock_pos : ∀ n, 0 < cBlock n := by
    rintro (_ | n)
    · have h0 : 0 ≤ (p 0).projectiveTensor (q 0) (w 0).toTensorProduct := apply_nonneg _ _
      dsimp [cBlock]; linarith
    · dsimp [cBlock]; positivity
  have hrad_pos : ∀ n, 0 < rad n := by
    rintro (_ | n)
    · exact zero_lt_one
    · dsimp [rad]; positivity
  have hw_lt : ∀ n, (p n).projectiveTensor (q n) (w n).toTensorProduct <
      cBlock n * rad n * rad n := by
    rintro (_ | n)
    · dsimp [cBlock, rad]; linarith
    · have h1 : r (n + 1) ((v (n + 1) - v n : ProjectiveTensor 𝕜 E F) :
          CompletedProjectiveTensor 𝕜 E F) =
          (p (n + 1)).projectiveTensor (q (n + 1)) (w (n + 1)).toTensorProduct := by
        simp [r, w]
      rw [← h1]
      have hdiff : ((v (n + 1) - v n : ProjectiveTensor 𝕜 E F) :
            CompletedProjectiveTensor 𝕜 E F) =
          (u - (v n : CompletedProjectiveTensor 𝕜 E F)) -
            (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F)) := by
        rw [UniformSpace.Completion.coe_sub]; abel
      rw [hdiff]
      have htri : r (n + 1)
          ((u - (v n : CompletedProjectiveTensor 𝕜 E F)) -
            (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F))) ≤
          r (n + 1) (u - (v n : CompletedProjectiveTensor 𝕜 E F)) +
            r (n + 1) (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F)) :=
        map_sub_le_add _ _ _
      have hv_next : r (n + 1) (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F)) <
          (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (n + 1) := by
        have hle1 : r (n + 1) (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F)) ≤
            r (n + 2) (u - (v (n + 1) : CompletedProjectiveTensor 𝕜 E F)) :=
          hr_mono (Nat.le_succ (n + 1)) _
        have hlt2 := hv (n + 1)
        have hpow : (1 / 8 : ℝ) ^ (n + 2) ≤ (1 / 8 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ (n + 1))
        linarith
      have hpow_eq : cBlock (n + 1) * rad (n + 1) * rad (n + 1) = (1 / 8 : ℝ) ^ (n + 1) := by
        dsimp [cBlock, rad]
        rw [← mul_pow, ← mul_pow]
        norm_num
      linarith [hv n, htri, hv_next, hpow_eq]
  have hdecomp : ∀ n : ℕ, ∃ (m : ℕ) (_ : 0 < m) (a : Fin m → ℝ) (xs : Fin m → E) (ys : Fin m → F),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i = cBlock n) ∧ (∀ i, p n (xs i) < rad n) ∧
        (∀ i, q n (ys i) < rad n) ∧
        ∑ i, (a i : 𝕜) • (xs i ⊗ₜ[𝕜] ys i) = (w n).toTensorProduct := fun n ↦
    Seminorm.exists_fin_pos_sum_tmul_of_projectiveTensor_lt (hcBlock_pos n) (hrad_pos n)
      (hrad_pos n) (hw_lt n)
  choose m hm a xs ys ha_nonneg ha_sum hxs hys hsum_eq using hdecomp
  let c : ℕ → 𝕜 := flatten hm fun n i ↦ (a n i : 𝕜)
  let x : ℕ → E := flatten hm xs
  let y : ℕ → F := flatten hm ys
  have hc_nonneg : ∀ k, 0 ≤ ‖c k‖ := fun _ ↦ norm_nonneg _
  have hc_norm_eq : ∀ k, ‖c k‖ = flatten hm a k := fun k ↦ by
    change ‖(a (blockOf hm k) (posInBlock hm k) : 𝕜)‖ = a (blockOf hm k) (posInBlock hm k)
    rw [RCLike.norm_ofReal, abs_of_nonneg (ha_nonneg _ _)]
  have hc_summable : Summable fun k ↦ ‖c k‖ := by
    refine summable_of_sum_range_le hc_nonneg (c := cBlock 0 + 1) fun K ↦ ?_
    have hK_le : K ≤ blockOffset m (K + 1) :=
      le_trans (Nat.le_succ K) (blockOffset_le_self hm (K + 1))
    calc ∑ k ∈ Finset.range K, ‖c k‖
        ≤ ∑ k ∈ Finset.range (blockOffset m (K + 1)), ‖c k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_le) fun _ _ _ ↦ hc_nonneg _
      _ = ∑ k ∈ Finset.range (blockOffset m (K + 1)), flatten hm a k :=
          Finset.sum_congr rfl fun k _ ↦ hc_norm_eq k
      _ = ∑ n ∈ Finset.range (K + 1), ∑ i : Fin (m n), a n i := sum_range_blockOffset hm a (K + 1)
      _ = ∑ n ∈ Finset.range (K + 1), cBlock n :=
          Finset.sum_congr rfl fun n _ ↦ ha_sum n
      _ = cBlock 0 + ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ (n + 1) := by
          rw [Finset.sum_range_succ']
          simp [cBlock, add_comm]
      _ ≤ cBlock 0 + 1 := by
          have hgeom : ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
            have h1 : ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ (n + 1) =
                (1 / 2 : ℝ) * ∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ by ring
            have h2 : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1)) =
                1 - (1 / 2 : ℝ) ^ K := by ring
            rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1), h2]
            have hpow : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
            linarith
          linarith
  have hx_zero : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_flatten_of_monotone hp hp_mono hm xs fun n i hn ↦ by
      cases n with
      | zero => omega
      | succ j => exact hxs (j + 1) i
  have hy_zero : Tendsto y atTop (𝓝 0) :=
    tendsto_zero_flatten_of_monotone hq hq_mono hm ys fun n i hn ↦ by
      cases n with
      | zero => omega
      | succ j => exact hys (j + 1) i
  have hsumm : Summable fun k ↦ c k • tmul 𝕜 E F (x k) (y k) :=
    summable_smul_tmul_of_tendsto_zero hc_summable hx_zero hy_zero
  have hpart : ∀ N : ℕ,
      ∑ k ∈ Finset.range (blockOffset m (N + 1)), c k • tmul 𝕜 E F (x k) (y k) =
        (v N : CompletedProjectiveTensor 𝕜 E F) := fun N ↦ by
    have hflat : (fun k ↦ c k • tmul 𝕜 E F (x k) (y k)) =
        flatten hm (fun n i ↦ (a n i : 𝕜) • tmul 𝕜 E F (xs n i) (ys n i)) := by
      funext k; rfl
    rw [hflat, sum_range_blockOffset hm]
    have hblock : ∀ n, ∑ i : Fin (m n), (a n i : 𝕜) • tmul 𝕜 E F (xs n i) (ys n i) =
        (w n : CompletedProjectiveTensor 𝕜 E F) := fun n ↦ by
      let toC : ProjectiveTensor 𝕜 E F →ₗ[𝕜] CompletedProjectiveTensor 𝕜 E F :=
        (UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)).toLinearMap
      have hterm_eq : ∀ i : Fin (m n), (a n i : 𝕜) • tmul 𝕜 E F (xs n i) (ys n i) =
          toC ((a n i : 𝕜) • ProjectiveTensor.tmul 𝕜 E F (xs n i) (ys n i)) := fun i ↦ by
        simp [toC, tmul_apply]
      simp_rw [hterm_eq, ← map_sum]
      have hw_eq : ∑ i : Fin (m n),
          (a n i : 𝕜) • ProjectiveTensor.tmul 𝕜 E F (xs n i) (ys n i) = w n := by
        apply ProjectiveTensor.ext
        have hlin : (∑ i : Fin (m n),
              (a n i : 𝕜) • ProjectiveTensor.tmul 𝕜 E F (xs n i) (ys n i)).toTensorProduct =
            ∑ i : Fin (m n), (a n i : 𝕜) • (xs n i ⊗ₜ[𝕜] ys n i) := by
          change ProjectiveTensor.equiv 𝕜 E F
              (∑ i : Fin (m n), (a n i : 𝕜) • ProjectiveTensor.tmul 𝕜 E F (xs n i) (ys n i)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ rfl
        rw [hlin, hsum_eq n]
      rw [hw_eq]
      rfl
    simp_rw [hblock]
    have hcoe_sum : ∑ n ∈ Finset.range (N + 1), (w n : CompletedProjectiveTensor 𝕜 E F) =
        ((∑ n ∈ Finset.range (N + 1), w n : ProjectiveTensor 𝕜 E F) :
          CompletedProjectiveTensor 𝕜 E F) := by
      let toC : ProjectiveTensor 𝕜 E F →ₗ[𝕜] CompletedProjectiveTensor 𝕜 E F :=
        (UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)).toLinearMap
      exact (map_sum toC w (Finset.range (N + 1))).symm
    rw [hcoe_sum, hw_sum N]
  have hv_tendsto : Tendsto (fun N ↦ (v N : CompletedProjectiveTensor 𝕜 E F)) atTop (𝓝 u) := by
    rw [hr.tendsto_nhds]
    intro M ε hε
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 8 : ℝ) < 1)
    rw [Filter.eventually_atTop]
    refine ⟨max M N₀, fun N hN ↦ ?_⟩
    have hM_le : M ≤ N + 1 := le_trans (le_max_left M N₀) (le_trans hN (Nat.le_succ N))
    have hN₀_le : N₀ ≤ N + 1 := le_trans (le_max_right M N₀) (le_trans hN (Nat.le_succ N))
    calc r M ((v N : CompletedProjectiveTensor 𝕜 E F) - u)
        = r M (u - (v N : CompletedProjectiveTensor 𝕜 E F)) := map_sub_rev _ _ _
      _ ≤ r (N + 1) (u - (v N : CompletedProjectiveTensor 𝕜 E F)) := hr_mono hM_le _
      _ < (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (N + 1) := hv N
      _ ≤ (1 / 8 : ℝ) ^ (N + 1) := by
          have hpow : 0 ≤ (1 / 8 : ℝ) ^ (N + 1) := by positivity
          linarith
      _ ≤ (1 / 8 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by positivity) (by norm_num) hN₀_le
      _ < ε := hN₀
  have hsubseq_tendsto : Tendsto
      (fun N ↦ ∑ k ∈ Finset.range (blockOffset m (N + 1)), c k • tmul 𝕜 E F (x k) (y k))
      atTop (𝓝 (∑' k, c k • tmul 𝕜 E F (x k) (y k))) := by
    have hnat : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k • tmul 𝕜 E F (x k) (y k))
        atTop (𝓝 (∑' k, c k • tmul 𝕜 E F (x k) (y k))) :=
      hsumm.hasSum.tendsto_sum_nat
    have hoff : Tendsto (fun N ↦ blockOffset m (N + 1)) atTop atTop :=
      ((blockOffset_strictMono hm).comp (fun _ _ h ↦ Nat.add_lt_add_right h 1)).tendsto_atTop
    exact hnat.comp hoff
  have htsum_eq : ∑' k, c k • tmul 𝕜 E F (x k) (y k) = u := by
    have hsubseq_v : Tendsto
        (fun N ↦ ∑ k ∈ Finset.range (blockOffset m (N + 1)), c k • tmul 𝕜 E F (x k) (y k))
        atTop (𝓝 u) := by
      simpa only [hpart] using hv_tendsto
    exact tendsto_nhds_unique hsubseq_tendsto hsubseq_v
  exact ⟨c, x, y, hc_summable, hx_zero, hy_zero, htsum_eq ▸ hsumm.hasSum⟩

end LocallyConvex.CompletedProjectiveTensor

section FrechetSpecializations

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]

namespace LocallyConvex.CompletedProjectiveTensor

/-- **Grothendieck's series representation theorem** for Fréchet spaces `E` and `F` over
`[RCLike 𝕜]`. -/
theorem exists_hasSum_smul_tmul_tendsto_zero
    [hE : IsFrechetSpace 𝕜 E] [hF : IsFrechetSpace 𝕜 F]
    (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      (Summable fun k ↦ ‖c k‖) ∧ Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        HasSum (fun k ↦ c k • tmul 𝕜 E F (x k) (y k)) u := by
  have := hE.firstCountableTopology
  have := hF.firstCountableTopology
  exact exists_hasSum_smul_tmul_tendsto_zero_of_firstCountable u

/-- Sharpened **Grothendieck series representation theorem** for Fréchet spaces `E` and `F` over
`[RCLike 𝕜]`, normalizing the scalar sequence so that `∑' k, ‖c k‖ ≤ 1`. -/
theorem exists_hasSum_smul_tmul_tendsto_zero_tsum_le_one
    [hE : IsFrechetSpace 𝕜 E] [hF : IsFrechetSpace 𝕜 F]
    (u : CompletedProjectiveTensor 𝕜 E F) :
    ∃ (c : ℕ → 𝕜) (x : ℕ → E) (y : ℕ → F),
      (Summable fun k ↦ ‖c k‖) ∧ (∑' k, ‖c k‖ ≤ 1) ∧
        Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
        HasSum (fun k ↦ c k • tmul 𝕜 E F (x k) (y k)) u := by
  obtain ⟨c, x, y, hc, hx, hy, hsum⟩ := exists_hasSum_smul_tmul_tendsto_zero u
  set S : ℝ := ∑' k, ‖c k‖
  by_cases hS : S ≤ 1
  · exact ⟨c, x, y, hc, hS, hx, hy, hsum⟩
  · have hS_pos : 0 < S := lt_trans zero_lt_one (lt_of_not_ge hS)
    have hS_ne : (S : 𝕜) ≠ 0 := by exact_mod_cast hS_pos.ne'
    let c' : ℕ → 𝕜 := fun k ↦ (S : 𝕜)⁻¹ * c k
    let x' : ℕ → E := fun k ↦ (S : 𝕜) • x k
    have hc'_norm : ∀ k, ‖c' k‖ = S⁻¹ * ‖c k‖ := fun k ↦ by
      simp [c', norm_mul, norm_inv, abs_of_pos hS_pos]
    have hc'_summ : Summable fun k ↦ ‖c' k‖ := by
      simpa only [hc'_norm] using hc.mul_left S⁻¹
    have hc'_tsum : ∑' k, ‖c' k‖ ≤ 1 := by
      simp_rw [hc'_norm]
      rw [tsum_mul_left, inv_mul_cancel₀ hS_pos.ne']
    have hx'_zero : Tendsto x' atTop (𝓝 0) := by
      have hcont : Tendsto (fun v : E ↦ (S : 𝕜) • v) (𝓝 0) (𝓝 0) := by
        simpa only [smul_zero] using (continuous_const_smul (S : 𝕜)).tendsto (0 : E)
      exact hcont.comp hx
    have hterm : ∀ k, c' k • tmul 𝕜 E F (x' k) (y k) = c k • tmul 𝕜 E F (x k) (y k) := fun k ↦ by
      simp only [c', x', LinearMap.map_smul, LinearMap.smul_apply, smul_smul]
      rw [mul_assoc, mul_comm (c k) (S : 𝕜), ← mul_assoc, inv_mul_cancel₀ hS_ne, one_mul]
    exact ⟨c', x', y, hc'_summ, hc'_tsum, hx'_zero, hy, by simpa only [hterm] using hsum⟩

end LocallyConvex.CompletedProjectiveTensor

end FrechetSpecializations

end GrothendieckSeries
